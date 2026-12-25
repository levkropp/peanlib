-- Self-contained Peanis certificate. Use Lean 4.33.1. See exported at the end.
import Lean.Elab.Command
import Lean.Util.CollectAxioms

/- Two independent de Bruijn indices. Index 0 names the nearest binder
   of the same sort. Free indices stand for parameters in subderivations. -/
namespace Peanis
-- The default constructor .injEq helpers use propositional extensionality.
set_option genInjectivity false

inductive Term where
  | var (i : Nat)
  | zero
  | succ (a : Term)
  | add (a b : Term)
  | mul (a b : Term)
  deriving DecidableEq, Repr

inductive Form where
  | bot
  | eq (a b : Term)
  | mem (a : Term) (i : Nat)
  | imp (a b : Form)
  | allN (body : Form)
  | allS (body : Form)
  deriving DecidableEq, Repr

def push {α : Type} (x : α) (xs : Nat → α) : Nat → α
  | 0 => x
  | n+1 => xs n

def Term.sub (σ : Nat → Term) : Term → Term
  | .var i => σ i
  | .zero => .zero
  | .succ t => .succ (t.sub σ)
  | .add t u => .add (t.sub σ) (u.sub σ)
  | .mul t u => .mul (t.sub σ) (u.sub σ)

def Term.up (t : Term) := t.sub (fun i => .var (i+1))

structure Sub where
  num : Nat → Term := Term.var
  set : Nat → Nat := id

def Sub.liftN (σ : Sub) : Sub :=
  { σ with num := push (.var 0) (fun i => (σ.num i).up) }

def Sub.liftS (σ : Sub) : Sub :=
  { σ with set := push 0 (fun i => σ.set i + 1) }

def Form.sub (σ : Sub) : Form → Form
  | .bot => .bot
  | .eq a b => .eq (a.sub σ.num) (b.sub σ.num)
  | .mem a i => .mem (a.sub σ.num) (σ.set i)
  | .imp a b => .imp (a.sub σ) (b.sub σ)
  | .allN p => .allN (p.sub σ.liftN)
  | .allS p => .allS (p.sub σ.liftS)

namespace Form
def upN (p : Form) := p.sub { num := fun i => .var (i+1) }
def upS (p : Form) := p.sub { set := Nat.succ }
def atN (p : Form) (t : Term) := p.sub { num := push t Term.var }
def atS (p : Form) (i : Nat) := p.sub { set := push i id }
def step (p : Form) := p.sub { num := push (.succ (.var 0)) (fun i => .var (i+1)) }

def neg (a : Form) := imp a bot
def conj (a b : Form) := (imp a b.neg).neg
def iff (a b : Form) := conj (imp a b) (imp b a)
def exN (p : Form) := (allN p.neg).neg
def exS (p : Form) := (allS p.neg).neg

/-- Set parameters are legal. Bound set variables are not. -/
def arith : Form → Bool
  | .imp a b => a.arith && b.arith
  | .allN p => p.arith
  | .allS _ => false
  | .eq .. | .bot | .mem .. => true

/-- The smaller signature of first-order PA also excludes membership. -/
def firstOrder : Form → Bool
  | .imp a b => a.firstOrder && b.firstOrder
  | .allN p => p.firstOrder
  | .allS _ | .mem .. => false
  | .eq .. | .bot => true

def inductionAx (p : Form) :=
  imp (p.atN .zero) (imp (allN (imp p p.step)) (allN p))

/-- The new set cannot occur in its defining formula. -/
def comprehension (p : Form) :=
  exS (allN (iff (mem (.var 0) 0) p.upS))
end Form

def Term.scoped (n : Nat) : Term → Bool
  | .var i => decide (i < n)
  | .zero => true
  | .succ a => a.scoped n
  | .add a b | .mul a b => a.scoped n && b.scoped n

def Form.scoped (n s : Nat) : Form → Bool
  | .bot => true
  | .eq a b => a.scoped n && b.scoped n
  | .mem a i => a.scoped n && decide (i < s)
  | .imp a b => a.scoped n s && b.scoped n s
  | .allN p => p.scoped (n+1) s
  | .allS p => p.scoped n (s+1)

end Peanis



namespace Peanis
set_option genInjectivity false

inductive Theory where
  | pa
  | aca0
  deriving DecidableEq, Repr

def Theory.permits (m : Theory) (p : Form) : Bool :=
  match m with
  | .pa => p.firstOrder
  | .aca0 => true

inductive Law where
  | refl (t : Term)
  | injective (a b : Term)
  | nonzero (a : Term)
  | addZero (a : Term)
  | addSucc (a b : Term)
  | mulZero (a : Term)
  | mulSucc (a b : Term)
  deriving Repr

def Law.claim : Law → Form
  | .refl a => .eq a a
  | .injective a b => .imp (.eq a.succ b.succ) (.eq a b)
  | .nonzero a => .neg (.eq a.succ .zero)
  | .addZero a => .eq (.add a .zero) a
  | .addSucc a b => .eq (.add a b.succ) (.succ (.add a b))
  | .mulZero a => .eq (.mul a .zero) .zero
  | .mulSucc a b => .eq (.mul a b.succ) (.add (.mul a b) a)

/-- Declarative calculus. A fresh variable is introduced by shifting all
    hypotheses. The extra slot in a rewrite motive is a number variable. -/
inductive Derives (m : Theory) : List Form → Form → Prop where
  | hyp : p ∈ Γ → Derives m Γ p
  | law (l : Law) : Derives m Γ l.claim
  | intro : m.permits a → Derives m (a :: Γ) b → Derives m Γ (.imp a b)
  | app : m.permits a → Derives m Γ (.imp a b) → Derives m Γ a → Derives m Γ b
  | dne : Derives m Γ p.neg.neg → Derives m Γ p
  | genN : Derives m (Γ.map Form.upN) p → Derives m Γ (.allN p)
  | genS : m = .aca0 → Derives m (Γ.map Form.upS) p → Derives m Γ (.allS p)
  | specN (t : Term) : m.permits p → Derives m Γ (.allN p) → Derives m Γ (p.atN t)
  | specS (i : Nat) : m = .aca0 → Derives m Γ (.allS p) → Derives m Γ (p.atS i)
  | subst (p : Form) : m.permits p → Derives m Γ (.eq a b) →
      Derives m Γ (p.atN a) → Derives m Γ (p.atN b)
  | ind (p : Form) : m.permits p → p.arith → Derives m Γ p.inductionAx
  | comp (p : Form) : m = .aca0 → p.arith → Derives m Γ p.comprehension

/-- Finite certificates with no embedded Lean proofs, functions or oracles. -/
inductive Proof where
  | hole
  | hyp
  | law (l : Law)
  | intro (body : Proof)
  | app (a : Form) (f x : Proof)
  | dne (d : Proof)
  | genN (d : Proof)
  | genS (d : Proof)
  | specN (p : Form) (t : Term) (d : Proof)
  | specS (p : Form) (i : Nat) (d : Proof)
  | subst (p : Form) (a b : Term) (e d : Proof)
  | ind (p : Form)
  | comp (p : Form)
  deriving Repr

/-- Keep membership computational without the axioms of the generic instance. -/
def decHyp (p : Form) : (l : List Form) → Decidable (p ∈ l)
  | [] => isFalse (fun h => nomatch h)
  | q :: qs =>
    if e : p = q then isTrue (e.symm ▸ List.Mem.head _)
    else match decHyp p qs with
      | isTrue h => isTrue (.tail _ h)
      | isFalse h => isFalse (fun mem => by
          cases mem with
          | head => exact e rfl
          | tail _ ht => exact h ht)

def check (m : Theory) (Γ : List Form) (goal : Form) : Proof → Bool
  | .hole => false
  | .hyp => @decide _ (decHyp goal Γ)
  | .law l => decide (goal = l.claim)
  | .intro d => match goal with
    | .imp a b => m.permits a && check m (a :: Γ) b d
    | .bot | .eq .. | .mem .. | .allN .. | .allS .. => false
  | .app a f x => m.permits a && check m Γ (.imp a goal) f && check m Γ a x
  | .dne d => check m Γ goal.neg.neg d
  | .genN d => match goal with
    | .allN p => check m (Γ.map Form.upN) p d
    | .bot | .eq .. | .mem .. | .imp .. | .allS .. => false
  | .genS d => match goal with
    | .allS p => decide (m = .aca0) && check m (Γ.map Form.upS) p d
    | .bot | .eq .. | .mem .. | .imp .. | .allN .. => false
  | .specN p t d => m.permits p && decide (goal = p.atN t) && check m Γ (.allN p) d
  | .specS p i d => decide (m = .aca0) && decide (goal = p.atS i) && check m Γ (.allS p) d
  | .subst p a b e d => m.permits p && decide (goal = p.atN b) &&
      check m Γ (.eq a b) e && check m Γ (p.atN a) d
  | .ind p => m.permits p && p.arith && decide (goal = p.inductionAx)
  | .comp p => decide (m = .aca0) && p.arith && decide (goal = p.comprehension)

/-- Only closed sentences with no outstanding hypotheses are theorems. -/
def accept (m : Theory) (goal : Form) (d : Proof) : Bool :=
  goal.scoped 0 0 && m.permits goal && check m [] goal d

end Peanis



namespace Peanis
set_option genInjectivity false

structure Env where
  num : Nat → Nat
  set : Nat → Nat → Prop

def Env.withN (ρ : Env) (n : Nat) : Env := { ρ with num := push n ρ.num }
def Env.withS (ρ : Env) (X : Nat → Prop) : Env := { ρ with set := push X ρ.set }

def Term.eval (ρ : Env) : Term → Nat
  | .var i => ρ.num i
  | .zero => 0
  | .succ a => (a.eval ρ).succ
  | .add a b => a.eval ρ + b.eval ρ
  | .mul a b => a.eval ρ * b.eval ρ

/-- Negative interpretation of classical logic. Equality on naturals is
    decidable. Membership in an arbitrary Lean predicate need not be. -/
def Holds (ρ : Env) : Form → Prop
  | .bot => False
  | .eq a b => a.eval ρ = b.eval ρ
  | .mem a i => ¬¬ρ.set i (a.eval ρ)
  | .imp a b => Holds ρ a → Holds ρ b
  | .allN p => ∀ n, Holds (ρ.withN n) p
  | .allS p => ∀ X, Holds (ρ.withS X) p

theorem stable (ρ : Env) (p : Form) : (¬¬Holds ρ p) → Holds ρ p := by
  induction p generalizing ρ with
  | bot => exact fun h => h id
  | eq a b => unfold Holds; exact fun h => Decidable.byContradiction h
  | mem a i => exact fun h k => h (fun m => m k)
  | imp a b _ ih => exact fun h x => ih ρ (fun k => h (fun f => k (f x)))
  | allN a ih => exact fun h n => ih _ (fun k => h (fun f => k (f n)))
  | allS a ih => exact fun h X => ih _ (fun k => h (fun f => k (f X)))

theorem Term.eval_sub (t : Term) (σ : Nat → Term) (ρ δ : Env)
    (h : ∀ i, (σ i).eval ρ = δ.num i) : (t.sub σ).eval ρ = t.eval δ := by
  induction t with
  | var i => exact h i
  | zero => rfl
  | succ a ih => exact congrArg Nat.succ ih
  | add a b ih ik => exact (congr (congrArg Nat.add ih) ik : Nat.add _ _ = Nat.add _ _)
  | mul a b ih ik => exact (congr (congrArg Nat.mul ih) ik : Nat.mul _ _ = Nat.mul _ _)

theorem Term.eval_withS (t : Term) (ρ : Env) (X : Nat → Prop) :
    t.eval (ρ.withS X) = t.eval ρ := by
  induction t with
  | var | zero => rfl
  | succ a ih => exact congrArg Nat.succ ih
  | add a b ih ik => exact (congr (congrArg Nat.add ih) ik : Nat.add _ _ = Nat.add _ _)
  | mul a b ih ik => exact (congr (congrArg Nat.mul ih) ik : Nat.mul _ _ = Nat.mul _ _)

/-- Pointwise agreement avoids any need to identify environments as functions. -/
theorem holds_sub (p : Form) (σ : Sub) (ρ δ : Env)
    (hn : ∀ i, (σ.num i).eval ρ = δ.num i)
    (hs : ∀ i, ρ.set (σ.set i) = δ.set i) :
    Holds ρ (p.sub σ) ↔ Holds δ p := by
  induction p generalizing σ ρ δ with
  | bot => exact Iff.rfl
  | eq a b =>
    change ((a.sub _).eval _ = (b.sub _).eval _) ↔ (a.eval _ = b.eval _)
    rw [a.eval_sub σ.num ρ δ hn, b.eval_sub σ.num ρ δ hn]
  | mem a i =>
    change (¬¬ρ.set _ ((a.sub _).eval _)) ↔ (¬¬δ.set _ (a.eval _))
    rw [a.eval_sub σ.num ρ δ hn, hs i]
  | imp a b ia ib =>
    exact imp_congr (ia σ ρ δ hn hs) (ib σ ρ δ hn hs)
  | allN p ih =>
    apply forall_congr'
    intro n
    apply ih σ.liftN (ρ.withN n) (δ.withN n) _ hs
    intro i
    cases i with
    | zero => rfl
    | succ j =>
      exact ((σ.num j).eval_sub (fun k => .var (k+1)) (ρ.withN n) ρ
        (fun _ => rfl)).trans (hn j)
  | allS p ih =>
    apply forall_congr'
    intro X
    apply ih σ.liftS (ρ.withS X) (δ.withS X)
    · exact fun i => ((σ.num i).eval_withS ρ X).trans (hn i)
    · intro i
      cases i with
      | zero => rfl
      | succ j => exact hs j

theorem holds_upN (ρ : Env) (n : Nat) (p : Form) :
    Holds (ρ.withN n) p.upN ↔ Holds ρ p :=
  holds_sub p { num := fun i => .var (i+1) } _ _ (fun _ => rfl) (fun _ => rfl)

theorem holds_upS (ρ : Env) (X : Nat → Prop) (p : Form) :
    Holds (ρ.withS X) p.upS ↔ Holds ρ p :=
  holds_sub p { set := Nat.succ } _ _ (fun _ => rfl) (fun _ => rfl)

theorem holds_atN (ρ : Env) (t : Term) (p : Form) :
    Holds ρ (p.atN t) ↔ Holds (ρ.withN (t.eval ρ)) p := by
  apply holds_sub p { num := push t Term.var } ρ (ρ.withN (t.eval ρ)) _ (fun _ => rfl)
  intro i
  cases i <;> rfl

theorem holds_atS (ρ : Env) (j : Nat) (p : Form) :
    Holds ρ (p.atS j) ↔ Holds (ρ.withS (ρ.set j)) p := by
  apply holds_sub p { set := push j id } ρ (ρ.withS (ρ.set j)) (fun _ => rfl)
  intro i
  cases i <;> rfl

theorem holds_step (ρ : Env) (n : Nat) (p : Form) :
    Holds (ρ.withN n) p.step ↔ Holds (ρ.withN (n+1)) p := by
  apply holds_sub p { num := push (.succ (.var 0)) (fun i => .var (i+1)) }
    (ρ.withN n) (ρ.withN (n+1)) _ (fun _ => rfl)
  intro i
  cases i <;> rfl

theorem induction_valid (ρ : Env) (p : Form) : Holds ρ p.inductionAx := by
  intro base step n
  induction n with
  | zero => exact (holds_atN ρ .zero p).mp base
  | succ n ih => exact (holds_step ρ n p).mp (step n ih)

theorem comprehension_valid (ρ : Env) (p : Form) : Holds ρ p.comprehension := by
  let X := fun n => Holds (ρ.withN n) p
  intro reject
  apply reject X
  intro n k
  have h := holds_upS (ρ.withN n) X p
  exact k (fun m => h.mpr (stable _ _ m)) (fun b c => c (h.mp b))

end Peanis



namespace Peanis

variable {m : Theory} {Γ : List Form} {p : Form} {d : Proof}

private theorem splitAnd {a b : Bool} (h : (a && b) = true) : a ∧ b := by
  cases a <;> cases b <;> first | exact ⟨rfl, rfl⟩ | contradiction

private theorem joinAnd {a b : Bool} (ha : a) (hb : b) : (a && b) = true :=
  ha.symm ▸ hb.symm ▸ (show (true && true) = true from rfl)

theorem check_correct (h : check m Γ p d) : Derives m Γ p := by
  induction d generalizing Γ p with
  | hole => exact nomatch h
  | hyp => exact .hyp (@of_decide_eq_true _ (decHyp p Γ) h)
  | law l =>
    have e : p = l.claim := of_decide_eq_true h
    exact e.symm ▸ Derives.law l
  | intro d ih =>
    cases p <;> try (change false = true at h; contradiction)
    obtain ⟨ha, hb⟩ := splitAnd h
    exact .intro ha (ih hb)
  | app a f x ih ik =>
    obtain ⟨hfx, hx⟩ := splitAnd h
    obtain ⟨ha, hf⟩ := splitAnd hfx
    exact .app ha (ih hf) (ik hx)
  | dne d ih => exact .dne (ih h)
  | genN d ih =>
    cases p <;> try (change false = true at h; contradiction)
    exact .genN (ih h)
  | genS d ih =>
    cases p <;> try (change false = true at h; contradiction)
    obtain ⟨ok, hd⟩ := splitAnd h
    exact .genS (of_decide_eq_true ok) (ih hd)
  | specN a t d ih =>
    obtain ⟨guard, hd⟩ := splitAnd h
    obtain ⟨ok, eq⟩ := splitAnd guard
    rw [of_decide_eq_true eq]
    exact .specN t ok (ih hd)
  | specS a i d ih =>
    obtain ⟨guard, hd⟩ := splitAnd h
    obtain ⟨ok, eq⟩ := splitAnd guard
    rw [of_decide_eq_true eq]
    exact .specS i (of_decide_eq_true ok) (ih hd)
  | subst a t u e d ih ik =>
    obtain ⟨guard, hd⟩ := splitAnd h
    obtain ⟨okEq, he⟩ := splitAnd guard
    obtain ⟨ok, eq⟩ := splitAnd okEq
    rw [of_decide_eq_true eq]
    exact .subst a ok (ih he) (ik hd)
  | ind a =>
    obtain ⟨guard, eq⟩ := splitAnd h
    obtain ⟨ok, ar⟩ := splitAnd guard
    rw [of_decide_eq_true eq]
    exact .ind a ok ar
  | comp a =>
    obtain ⟨guard, eq⟩ := splitAnd h
    obtain ⟨ok, ar⟩ := splitAnd guard
    rw [of_decide_eq_true eq]
    exact .comp a (of_decide_eq_true ok) ar

theorem check_complete (h : Derives m Γ p) : ∃ d, check m Γ p d := by
  induction h with
  | hyp h => exact ⟨.hyp, @decide_eq_true _ (decHyp _ _) h⟩
  | law l => exact ⟨.law l, decide_eq_true rfl⟩
  | intro ok _ ih =>
    obtain ⟨d, h⟩ := ih
    exact ⟨.intro d, joinAnd ok h⟩
  | @app a b Γ ok _ _ ih ik =>
    obtain ⟨f, hf⟩ := ih
    obtain ⟨x, hx⟩ := ik
    exact ⟨.app a f x, joinAnd (joinAnd ok hf) hx⟩
  | dne _ ih =>
    obtain ⟨d, h⟩ := ih
    exact ⟨.dne d, h⟩
  | genN _ ih =>
    obtain ⟨d, h⟩ := ih
    exact ⟨.genN d, h⟩
  | genS ok _ ih =>
    obtain ⟨d, h⟩ := ih
    exact ⟨.genS d, joinAnd (decide_eq_true ok) h⟩
  | @specN a Γ t ok _ ih =>
    obtain ⟨d, h⟩ := ih
    exact ⟨.specN a t d, joinAnd (joinAnd ok (decide_eq_true rfl)) h⟩
  | @specS Γ a i ok _ ih =>
    obtain ⟨d, h⟩ := ih
    exact ⟨.specS a i d, joinAnd (joinAnd (decide_eq_true ok) (decide_eq_true rfl)) h⟩
  | @subst Γ t u a ok _ _ ih ik =>
    obtain ⟨e, he⟩ := ih
    obtain ⟨d, hd⟩ := ik
    exact ⟨.subst a t u e d, joinAnd (joinAnd (joinAnd ok (decide_eq_true rfl)) he) hd⟩
  | ind a ok ar => exact ⟨.ind a, joinAnd (joinAnd ok ar) (decide_eq_true rfl)⟩
  | comp a ok ar => exact ⟨.comp a, joinAnd (joinAnd (decide_eq_true ok) ar) (decide_eq_true rfl)⟩

theorem accept_iff :
    (∃ d, accept m p d) ↔ p.scoped 0 0 ∧ m.permits p ∧ Derives m [] p := by
  constructor
  · rintro ⟨d, h⟩
    obtain ⟨guard, hd⟩ := splitAnd h
    obtain ⟨sc, ok⟩ := splitAnd guard
    exact ⟨sc, ok, check_correct hd⟩
  · rintro ⟨sc, ok, der⟩
    obtain ⟨d, h⟩ := check_complete der
    exact ⟨d, joinAnd (joinAnd sc ok) h⟩

theorem Law.valid (ρ : Env) (l : Law) : Holds ρ l.claim := by
  cases l with
  | injective a b => exact fun e => Nat.succ.inj e
  | nonzero a => exact fun e => nomatch e
  | _ => rfl

private theorem mapOrigin {a : Form} {f : Form → Form} (h : a ∈ Γ.map f) :
    ∃ b ∈ Γ, f b = a := by
  induction Γ with
  | nil => exact nomatch h
  | cons x xs ih =>
    change a ∈ f x :: xs.map f at h
    cases h with
    | head => exact ⟨x, .head _, rfl⟩
    | tail _ ht =>
      obtain ⟨b, hb, eq⟩ := ih ht
      exact ⟨b, .tail _ hb, eq⟩

theorem sound (h : Derives m Γ p) (ρ : Env)
    (ctx : ∀ a ∈ Γ, Holds ρ a) : Holds ρ p := by
  induction h generalizing ρ with
  | hyp h => exact ctx _ h
  | law l => exact l.valid ρ
  | intro _ _ ih =>
    intro ha
    apply ih
    intro c hc
    cases hc with
    | head => exact ha
    | tail _ mem => exact ctx _ mem
  | app _ _ _ ih ik => exact ih ρ ctx (ik ρ ctx)
  | dne _ ih => exact stable _ _ (ih ρ ctx)
  | genN _ ih =>
    intro n
    apply ih
    intro c hc
    obtain ⟨a, ha, rfl⟩ := mapOrigin hc
    exact (holds_upN ρ n a).mpr (ctx _ ha)
  | genS _ _ ih =>
    intro X
    apply ih
    intro c hc
    obtain ⟨a, ha, rfl⟩ := mapOrigin hc
    exact (holds_upS ρ X a).mpr (ctx _ ha)
  | specN t _ _ ih => exact (holds_atN ρ t _).mpr (ih ρ ctx (t.eval ρ))
  | specS i _ _ ih => exact (holds_atS ρ i _).mpr (ih ρ ctx (ρ.set i))
  | @subst Γ a b q _ _ _ ih ik =>
    have eq : a.eval ρ = b.eval ρ := ih ρ ctx
    apply (holds_atN ρ b q).mpr
    rw [← eq]
    exact (holds_atN ρ a q).mp (ik ρ ctx)
  | ind a _ _ => exact induction_valid ρ a
  | comp a _ _ => exact comprehension_valid ρ a

theorem accept_sound (h : accept m p d) (ρ : Env) : Holds ρ p :=
  sound (accept_iff.mp ⟨d, h⟩).2.2 ρ (fun _ mem => nomatch mem)

def emptyEnv : Env := ⟨fun _ => 0, fun _ _ => False⟩

theorem consistent (m : Theory) : ¬ Derives m [] .bot :=
  fun h => sound h emptyEnv (fun _ mem => nomatch mem)

theorem rejectsFalse (m : Theory) (d : Proof) : ¬ accept m .bot d :=
  fun h => accept_sound h emptyEnv

end Peanis



namespace Peanis
set_option genInjectivity false

-- Avoid axiom dependencies introduced by optimized sparse matchers.
set_option backward.match.sparseCases false

/-- Readable connectives for Lean. The core stores conjunction and existence
    via negation, so a proof of the recovered statement uses classical logic. -/
inductive Surface where
  | bot
  | eq (a b : Term)
  | mem (a : Term) (i : Nat)
  | imp (a b : Surface)
  | allN (p : Surface)
  | allS (p : Surface)
  | conj (a b : Surface)
  | exN (p : Surface)
  | exS (p : Surface)

def Surface.lower : Surface → Form
  | .bot => .bot
  | .eq a b => .eq a b
  | .mem t i => .mem t i
  | .imp a b => .imp a.lower b.lower
  | .allN p => .allN p.lower
  | .allS p => .allS p.lower
  | .conj a b => .conj a.lower b.lower
  | .exN p => .exN p.lower
  | .exS p => .exS p.lower

/-- Recover connectives only when they encode exactly the same core syntax. -/
def Surface.arrow : Surface → Surface → Surface
  | .allN (.imp a .bot), .bot => .exN a
  | .allS (.imp a .bot), .bot => .exS a
  | .imp a (.imp b .bot), .bot => .conj a b
  | a, b => .imp a b

def translate : Form → Surface
  | .bot => .bot
  | .eq a b => .eq a b
  | .mem t i => .mem t i
  | .imp a b => .arrow (translate a) (translate b)
  | .allN p => .allN (translate p)
  | .allS p => .allS (translate p)

theorem roundtrip (p : Form) : (translate p).lower = p := by
  induction p with
  | bot | eq | mem => rfl
  | imp a b ha hb =>
    have arrow (x y : Surface) : (x.arrow y).lower = .imp x.lower y.lower := by
      unfold Surface.arrow
      split <;> rfl
    exact (arrow (translate a) (translate b)).trans
      (congr (congrArg Form.imp ha) hb)
  | allN p h => exact congrArg Form.allN h
  | allS p h => exact congrArg Form.allS h

def Surface.denote (ρ : Env) : Surface → Prop
  | .bot => False
  | .eq a b => a.eval ρ = b.eval ρ
  | .mem t i => ρ.set i (t.eval ρ)
  | .imp a b => a.denote ρ → b.denote ρ
  | .allN p => ∀ n, p.denote (ρ.withN n)
  | .allS p => ∀ X, p.denote (ρ.withS X)
  | .conj a b => a.denote ρ ∧ b.denote ρ
  | .exN p => ∃ n, p.denote (ρ.withN n)
  | .exS p => ∃ X, p.denote (ρ.withS X)

/-- The unconditional export preserves the negative interpretation of
    membership. This translation is also used by the standalone printer. -/
def negative : Form → Surface
  | .bot => .bot
  | .eq a b => .eq a b
  | .mem t i => .imp (.imp (.mem t i) .bot) .bot
  | .imp a b => .imp (negative a) (negative b)
  | .allN p => .allN (negative p)
  | .allS p => .allS (negative p)

theorem negative_iff (p : Form) (ρ : Env) :
    Holds ρ p ↔ (negative p).denote ρ := by
  induction p generalizing ρ with
  | bot | eq | mem => exact Iff.rfl
  | imp a b ha hb => exact imp_congr (ha ρ) (hb ρ)
  | allN p h => exact forall_congr' (fun n => h (ρ.withN n))
  | allS p h => exact forall_congr' (fun X => h (ρ.withS X))

theorem export_negative {m : Theory} {p : Form} {d : Proof}
    (accepted : accept m p d) (ρ : Env) : (negative p).denote ρ :=
  (negative_iff p ρ).mp (accept_sound accepted ρ)

private theorem recover {P : Prop} (em : ∀ Q : Prop, Q ∨ ¬Q) (h : ¬¬P) : P :=
  (em P).elim id (fun no => False.elim (h no))

theorem Surface.equivalent (em : ∀ Q : Prop, Q ∨ ¬Q) (p : Surface) (ρ : Env) :
    Holds ρ p.lower ↔ p.denote ρ := by
  induction p generalizing ρ with
  | bot | eq => exact Iff.rfl
  | mem t i => exact ⟨recover em, fun h k => k h⟩
  | imp a b ha hb => exact imp_congr (ha ρ) (hb ρ)
  | allN p h => exact forall_congr' (fun n => h (ρ.withN n))
  | allS p h => exact forall_congr' (fun X => h (ρ.withS X))
  | conj a b ha hb =>
    constructor
    · intro hyp
      exact recover em (fun k => hyp (fun x y => k ⟨(ha ρ).mp x, (hb ρ).mp y⟩))
    · intro h k
      exact k ((ha ρ).mpr h.1) ((hb ρ).mpr h.2)
  | exN p h =>
    constructor
    · intro hyp
      exact recover em (fun k => hyp (fun n hn => k ⟨n, (h _).mp hn⟩))
    · rintro ⟨n, hn⟩ k
      exact k n ((h _).mpr hn)
  | exS p h =>
    constructor
    · intro hyp
      exact recover em (fun k => hyp (fun X hx => k ⟨X, (h _).mp hx⟩))
    · rintro ⟨X, hx⟩ k
      exact k X ((h _).mpr hx)

theorem translation_iff (em : ∀ Q : Prop, Q ∨ ¬Q) (p : Form) (ρ : Env) :
    Holds ρ p ↔ (translate p).denote ρ := by
  have h := (translate p).equivalent em ρ
  rw [roundtrip] at h
  exact h

theorem export_correct {m : Theory} {p : Form} {d : Proof}
    (accepted : accept m p d) (ρ : Env) (em : ∀ Q : Prop, Q ∨ ¬Q) :
    (translate p).denote ρ :=
  (translation_iff em p ρ).mp (accept_sound accepted ρ)

end Peanis



/- A table of shared subexpressions for replaying large certificates.
   Each line contains a constructor and indices into earlier lines, or
   a decimal natural prefixed with n. This elaborator only builds syntax.
   The kernel checks the declaration and computes accept independently. -/
namespace Peanis.Export
open Lean

private def constructorName : String → Option Name
  | "v" => some ``Peanis.Term.var
  | "z" => some ``Peanis.Term.zero
  | "s" => some ``Peanis.Term.succ
  | "+" => some ``Peanis.Term.add
  | "*" => some ``Peanis.Term.mul
  | "bot" => some ``Peanis.Form.bot
  | "=" => some ``Peanis.Form.eq
  | "in" => some ``Peanis.Form.mem
  | "imp" => some ``Peanis.Form.imp
  | "all" => some ``Peanis.Form.allN
  | "allS" => some ``Peanis.Form.allS
  | "refl" => some ``Peanis.Law.refl
  | "inj" => some ``Peanis.Law.injective
  | "nz" => some ``Peanis.Law.nonzero
  | "add0" => some ``Peanis.Law.addZero
  | "addS" => some ``Peanis.Law.addSucc
  | "mul0" => some ``Peanis.Law.mulZero
  | "mulS" => some ``Peanis.Law.mulSucc
  | "?" => some ``Peanis.Proof.hole
  | "hyp" => some ``Peanis.Proof.hyp
  | "law" => some ``Peanis.Proof.law
  | "intro" => some ``Peanis.Proof.intro
  | "mp" => some ``Peanis.Proof.app
  | "dne" => some ``Peanis.Proof.dne
  | "gen" => some ``Peanis.Proof.genN
  | "genS" => some ``Peanis.Proof.genS
  | "spec" => some ``Peanis.Proof.specN
  | "specS" => some ``Peanis.Proof.specS
  | "subst" => some ``Peanis.Proof.subst
  | "ind" => some ``Peanis.Proof.ind
  | "comp" => some ``Peanis.Proof.comp
  | _ => none

def readTable (resolve : String → Option Name) (table : String) : Elab.Term.TermElabM Expr := do
  let mut nodes : Array Expr := #[]
  for line in table.splitOn "\n" do
    let op :: args := line.splitOn " " | throwError "missing constructor"
    let some name := resolve op | throwError "unknown constructor {op}"
    let mut e := mkConst name
    for arg in args do
      if arg.startsWith "n" then
        let some n := (arg.drop 1).toString.toNat? | throwError "bad index literal"
        e := mkApp e (mkRawNatLit n)
      else
        let some i := arg.toNat? | throwError "bad reference"
        let some a := nodes[i]? | throwError "forward reference"
        e := mkApp e a
    nodes := nodes.push e
  let some result := nodes.back? | throwError "empty table"
  return result

elab "peanis_table% " table:str : term => readTable constructorName table.getString

end Peanis.Export



/- Reduce memory during independent replay. Each block discharges only
   ordinary cuts in the given proof, in order. A non-cut leaves the whole
   remaining proof for the original checker. -/
namespace Peanis.ReplayBlock
set_option genInjectivity false
set_option backward.match.sparseCases false

structure State where
  ctx : List Form
  cert : Proof

structure Block where
  rest : State
  passed : Bool

def start (d : Proof) : State := ⟨[],d⟩
def done (m : Theory) (p : Form) (s : State) : Bool := check m s.ctx p s.cert
def allowed (m : Theory) (p : Form) : Bool := p.scoped 0 0 && m.permits p

def take (m : Theory) (s : State) : Nat → Block
  | 0 => ⟨s,true⟩
  | k+1 => match s.cert with
    | .app q (.intro body) arg =>
      let next := take m ⟨q :: s.ctx,body⟩ k
      ⟨next.rest, m.permits q && check m s.ctx q arg && next.passed⟩
    | _ => ⟨s,true⟩

private theorem both {a b : Bool} (h : a) (g : b) : (a && b) = true :=
  h.symm ▸ g.symm ▸ (show (true && true) = true from rfl)

private theorem parts {a b : Bool} (e : (a && b) = true) : a ∧ b := by
  cases a <;> cases b <;> first | exact ⟨rfl,rfl⟩ | contradiction

/-- Exact for every theory, context, proof, target and block length. -/
theorem exactness (m : Theory) (p : Form) (s : State) (k : Nat) :
    done m p s ↔ (take m s k).passed ∧ done m p (take m s k).rest := by
  induction k generalizing s with
  | zero => exact ⟨fun h => ⟨rfl,h⟩,fun h => h.2⟩
  | succ k ih =>
    obtain ⟨Γ,d⟩ := s
    cases d <;> try exact ⟨fun h => ⟨rfl,h⟩,fun h => h.2⟩
    case app q f arg =>
      cases f <;> try exact ⟨fun h => ⟨rfl,h⟩,fun h => h.2⟩
      case intro body =>
        let next : State := ⟨q :: Γ,body⟩
        constructor
        · intro h
          have h₁ := parts (parts h).1
          have h₂ := (ih next).mp (parts h₁.2).2
          exact ⟨both (both h₁.1 (parts h).2) h₂.1,h₂.2⟩
        · intro h
          have hs := parts h.1
          obtain ⟨permitted,argOk⟩ := parts hs.1
          have bodyOk := (ih next).mpr ⟨hs.2,h.2⟩
          exact both (both permitted (both permitted bodyOk)) argOk

theorem link (m : Theory) (p : Form) (s : State) (k : Nat)
    (h : (take m s k).passed) (tail : done m p (take m s k).rest) : done m p s :=
  (exactness m p s k).mpr ⟨h,tail⟩

theorem finish (m : Theory) (p : Form) (d : Proof)
    (goal : allowed m p) (last : done m p (start d)) : accept m p d :=
  both goal last

end Peanis.ReplayBlock


namespace Replay
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "z
s 0
= 1 0
v n0
= 3 0
imp 2 4
bot
imp 2 6
s 1
+ 8 3
= 9 1
imp 10 6
all 11
imp 12 6
imp 13 4
= 9 8
imp 15 6
all 16
imp 17 6
+ 1 3
= 19 1
imp 20 6
all 21
imp 22 6
v n1
* 1 24
s 25
= 9 26
imp 27 6
all 28
imp 29 6
v n2
* 3 26
+ 32 1
= 31 33
imp 34 6
all 35
imp 36 6
imp 37 6
imp 30 38
imp 39 6
s 31
+ 41 3
v n6
= 42 43
imp 44 6
all 45
imp 46 6
s 24
+ 48 3
v n3
* 41 50
s 51
= 49 52
imp 53 6
all 54
imp 55 6
v n4
* 3 52
+ 58 24
= 57 59
imp 60 6
all 61
imp 62 6
imp 63 6
imp 56 64
imp 65 6
* 24 8
s 67
+ 68 3
s 41
* 70 50
s 71
= 69 72
imp 73 6
all 74
imp 75 6
* 3 72
+ 77 67
= 57 78
imp 79 6
all 80
imp 81 6
imp 82 6
imp 76 83
imp 84 6
imp 66 85
imp 47 86
all 87
all 88
s 50
+ 90 3
s 57
* 92 24
s 93
= 91 94
imp 95 6
all 96
imp 97 6
* 3 94
+ 99 50
= 31 100
imp 101 6
all 102
imp 103 6
imp 104 6
imp 98 105
imp 106 6
imp 107 6
imp 89 108
imp 109 6
imp 110 6
imp 40 111
imp 112 6
imp 113 6
all 114
imp 115 6
imp 116 6
all 117
imp 118 6
+ 24 3
= 120 1
imp 121 6
all 122
imp 123 6
= 9 67
imp 125 6
all 126
imp 127 6
imp 128 6
imp 124 129
imp 130 6
imp 131 6
imp 119 132
imp 133 6
imp 134 6
all 135
imp 136 6
imp 23 137
imp 18 138
imp 139 6
imp 5 140
imp 141 6
imp 142 6
imp 14 143
imp 144 6
s 3
= 24 146
imp 145 147
all 148
imp 7 149
imp 150 6
imp 5 151
imp 152 6
= 3 1
imp 153 154
all 155"
noncomputable def certificate : Peanis.Proof :=
  peanis_table% "z
v n0
+ 0 1
= 2 1
all 3
v n1
s 5
+ 6 1
+ 5 1
s 8
= 7 9
all 10
all 11
+ 1 5
= 8 13
all 14
all 15
v n2
+ 17 5
+ 18 1
+ 17 8
= 19 20
all 21
all 22
all 23
+ 17 1
+ 25 5
= 19 26
all 27
all 28
all 29
+ 5 25
= 20 31
all 32
all 33
all 34
= 25 8
= 17 5
imp 36 37
all 38
all 39
all 40
+ 1 17
= 42 13
imp 43 37
all 44
all 45
all 46
* 0 1
= 48 0
all 49
s 0
* 1 51
= 52 1
all 53
* 51 1
= 55 1
all 56
* 6 1
* 5 1
+ 59 1
= 58 60
all 61
all 62
* 1 5
= 59 64
all 65
all 66
* 17 8
* 17 5
* 17 1
+ 69 70
= 68 71
all 72
all 73
all 74
* 18 1
+ 70 59
= 76 77
all 78
all 79
all 80
* 69 1
* 17 59
= 82 83
all 84
all 85
all 86
= 8 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 2 5
imp 94 89
all 95
imp 96 89
all 97
= 8 6
imp 99 89
all 100
imp 101 89
all 102
= 5 1
= 25 5
imp 105 89
all 106
imp 107 89
imp 104 108
all 109
all 110
v n3
+ 112 1
= 113 17
imp 114 89
all 115
imp 116 89
= 113 5
imp 118 89
all 119
imp 120 89
imp 108 121
imp 117 122
all 123
all 124
all 125
v n4
+ 127 1
= 128 112
imp 129 89
all 130
imp 131 89
+ 127 17
+ 133 1
+ 112 5
= 134 135
imp 136 89
all 137
imp 138 89
imp 108 139
imp 132 140
all 141
all 142
all 143
all 144
* 127 17
+ 146 1
* 112 5
= 147 148
imp 149 89
all 150
imp 151 89
imp 108 152
imp 132 153
all 154
all 155
all 156
all 157
+ 135 1
= 159 18
imp 160 89
all 161
imp 162 89
imp 163 117
all 164
all 165
all 166
s 17
+ 168 1
= 169 6
imp 170 89
all 171
imp 172 89
imp 108 173
all 174
all 175
= 7 5
imp 177 89
all 178
imp 179 89
imp 180 89
all 181
= 169 5
imp 183 89
all 184
imp 185 89
imp 104 89
imp 186 187
all 188
all 189
= 1 0
imp 191 89
s 1
= 5 193
imp 194 89
all 195
imp 196 89
imp 192 197
all 198
imp 108 89
= 8 17
imp 201 89
all 202
imp 203 89
imp 200 204
all 205
all 206
imp 187 186
imp 108 208
all 209
all 210
imp 204 104
imp 108 212
all 213
all 214
s 51
+ 216 1
* 51 5
s 218
= 217 219
imp 220 89
all 221
imp 222 89
* 1 219
+ 224 51
= 17 225
imp 226 89
all 227
imp 228 89
imp 229 89
imp 223 230
imp 231 89
= 169 0
imp 233 89
all 234
imp 235 89
* 168 112
s 237
= 7 238
imp 239 89
all 240
imp 241 89
* 1 238
+ 243 5
= 127 244
imp 245 89
all 246
imp 247 89
imp 248 89
imp 242 249
imp 250 89
v n5
* 5 252
s 253
+ 254 1
s 168
* 256 112
s 257
= 255 258
imp 259 89
all 260
imp 261 89
* 1 258
+ 263 253
= 127 264
imp 265 89
all 266
imp 267 89
imp 268 89
imp 262 269
imp 270 89
imp 251 271
imp 236 272
all 273
all 274
imp 232 89
imp 275 276
imp 277 89
imp 278 89
imp 232 279
imp 280 89
imp 281 89
all 282
imp 283 89
imp 284 89
all 285
imp 286 89
all 287
= 7 17
imp 289 89
all 290
imp 291 89
= 25 51
imp 293 89
all 294
imp 295 89
= 0 0
imp 296 297
imp 191 297
= 217 17
imp 300 89
all 301
imp 302 89
+ 51 1
= 304 5
imp 305 89
all 306
imp 307 89
v n7
* 5 309
s 310
+ 311 1
= 312 258
imp 313 89
all 314
imp 315 89
+ 263 310
= 127 317
imp 318 89
all 319
imp 320 89
imp 321 89
imp 316 322
imp 323 89
imp 251 324
imp 236 325
all 326
all 327
s 112
+ 329 1
= 330 219
imp 331 89
all 332
imp 333 89
+ 224 112
= 17 335
imp 336 89
all 337
imp 338 89
imp 339 89
imp 334 340
imp 341 89
imp 342 89
imp 328 343
imp 344 89
imp 345 89
imp 232 346
imp 347 89
imp 348 89
all 349
imp 350 89
imp 351 89
all 352
imp 353 89
* 5 112
= 169 355
imp 356 89
all 357
imp 358 89
imp 359 89
imp 204 360
imp 361 89
imp 362 89
imp 354 363
imp 364 89
imp 365 89
all 366
imp 367 89
imp 308 368
imp 303 369
imp 370 89
imp 299 371
imp 372 89
imp 373 89
imp 298 374
imp 375 89
imp 292 376
all 377
all 378
= 217 112
imp 380 89
all 381
imp 382 89
= 304 17
imp 384 89
all 385
imp 386 89
= 113 51
imp 388 89
all 389
imp 390 89
imp 391 191
= 5 0
imp 393 191
v n6
= 169 395
imp 396 89
all 397
imp 398 89
v n8
* 5 400
s 401
+ 402 1
= 403 258
imp 404 89
all 405
imp 406 89
+ 263 401
= 127 408
imp 409 89
all 410
imp 411 89
imp 412 89
imp 407 413
imp 414 89
imp 251 415
imp 399 416
all 417
all 418
s 127
* 420 5
s 421
= 330 422
imp 423 89
all 424
imp 425 89
* 1 422
+ 427 112
= 17 428
imp 429 89
all 430
imp 431 89
imp 432 89
imp 426 433
imp 434 89
imp 435 89
imp 419 436
imp 437 89
imp 438 89
imp 232 439
imp 440 89
imp 441 89
all 442
imp 443 89
imp 444 89
all 445
imp 446 89
= 8 112
imp 448 89
all 449
imp 450 89
* 5 127
= 330 452
imp 453 89
all 454
imp 455 89
imp 456 89
imp 451 457
imp 458 89
imp 459 89
imp 447 460
imp 461 89
imp 462 89
all 463
imp 464 89
imp 387 465
imp 383 466
imp 467 89
imp 394 468
imp 469 89
imp 470 89
imp 392 471
imp 472 89
imp 473 465
imp 387 474
imp 383 475
all 476
all 477
all 478
= 304 6
imp 480 89
all 481
imp 482 89
all 483
imp 200 292
all 485
all 486
imp 186 89
imp 488 204
all 489
all 490
= 217 127
imp 492 89
all 493
imp 494 89
= 304 112
imp 496 89
all 497
imp 498 89
= 128 51
imp 500 89
all 501
imp 502 89
imp 503 393
= 17 0
imp 505 393
= 169 309
imp 507 89
all 508
imp 509 89
v n9
* 5 511
s 512
+ 513 1
= 514 258
imp 515 89
all 516
imp 517 89
+ 263 512
= 127 519
imp 520 89
all 521
imp 522 89
imp 523 89
imp 518 524
imp 525 89
imp 251 526
imp 510 527
all 528
all 529
s 252
* 531 5
s 532
= 330 533
imp 534 89
all 535
imp 536 89
* 1 533
+ 538 112
= 17 539
imp 540 89
all 541
imp 542 89
imp 543 89
imp 537 544
imp 545 89
imp 546 89
imp 530 547
imp 548 89
imp 549 89
imp 232 550
imp 551 89
imp 552 89
all 553
imp 554 89
imp 555 89
all 556
imp 557 89
= 8 127
imp 559 89
all 560
imp 561 89
+ 420 1
= 563 253
imp 564 89
all 565
imp 566 89
imp 567 89
imp 562 568
imp 569 89
imp 570 89
imp 558 571
imp 572 89
imp 573 89
all 574
imp 575 89
imp 499 576
imp 495 577
imp 578 89
imp 506 579
imp 580 89
imp 581 89
imp 504 582
imp 583 89
imp 456 584
imp 451 585
imp 447 586
imp 499 587
imp 495 588
all 589
all 590
all 591
all 592
= 563 531
imp 594 89
all 595
imp 596 89
+ 421 112
= 598 252
* 420 1
+ 600 17
= 601 252
imp 602 204
imp 599 603
imp 597 604
all 605
all 606
all 607
all 608
all 609
all 610
= 169 329
imp 612 89
all 613
imp 614 89
* 329 1
+ 616 17
= 617 127
imp 618 89
all 619
imp 620 89
imp 621 89
imp 615 622
imp 623 89
= 7 329
imp 625 89
all 626
imp 627 89
+ 616 5
= 629 127
imp 630 89
all 631
imp 632 89
imp 633 89
imp 628 634
imp 635 89
imp 636 104
imp 624 637
all 638
all 639
all 640
all 641
* 238 1
+ 643 5
= 644 127
imp 645 89
all 646
imp 647 89
imp 648 89
imp 242 649
imp 650 89
imp 251 651
all 652
all 653
all 654
all 655
* 329 127
s 657
= 169 658
imp 659 89
all 660
imp 661 89
* 1 658
+ 663 17
= 252 664
imp 665 89
all 666
imp 667 89
imp 668 89
imp 662 669
imp 670 89
= 7 658
imp 672 89
all 673
imp 674 89
+ 663 5
= 252 676
imp 677 89
all 678
imp 679 89
imp 680 89
imp 675 681
imp 682 89
imp 683 104
imp 671 684
all 685
all 686
all 687
all 688
all 689
* 5 395
s 691
+ 692 1
= 693 258
imp 694 89
all 695
imp 696 89
+ 263 691
= 127 698
imp 699 89
all 700
imp 701 89
imp 702 89
imp 697 703
imp 704 89
imp 251 705
imp 236 706
all 707
all 708
imp 709 343
imp 710 89
imp 711 89
imp 232 712
imp 713 89
imp 714 89
all 715
imp 716 89
imp 717 89
all 718
imp 719 89
= 1 51
imp 720 721
all 722
all 723
= 629 17
imp 725 89
all 726
imp 727 89
imp 728 89
imp 628 729
imp 730 89
imp 731 89
all 732
imp 733 89
all 734
all 735
imp 651 251
all 737
all 738
all 739
all 740
imp 251 89
all 742
imp 743 89
all 744
all 745
all 746
s 395
= 169 748
imp 749 89
all 750
imp 751 89
imp 752 325
all 753
all 754
s 420
* 756 5
s 757
= 330 758
imp 759 89
all 760
imp 761 89
* 1 758
+ 763 112
= 17 764
imp 765 89
all 766
imp 767 89
imp 768 89
imp 762 769
imp 770 89
imp 771 89
imp 755 772
imp 773 89
imp 774 89
imp 232 775
imp 776 89
imp 777 89
all 778
imp 779 89
imp 780 89
all 781
imp 782 89
imp 510 416
all 784
all 785
imp 786 547
imp 787 89
imp 788 89
imp 232 789
imp 790 89
imp 791 89
all 792
imp 793 89
imp 794 89
all 795
imp 796 89
* 1 112
= 5 798
imp 799 89
imp 797 800
imp 801 89
imp 802 89
all 803
imp 804 89
imp 783 805
all 806
all 807
all 808
= 304 69
imp 810 89
all 811
imp 812 89
imp 308 813
imp 387 814
all 815
all 816
imp 399 325
all 818
all 819
imp 820 436
imp 821 89
imp 822 89
imp 232 823
imp 824 89
imp 825 89
all 826
imp 827 89
imp 828 89
all 829
imp 830 89
imp 831 308
all 832
all 833
imp 308 834
all 835
= 563 112
imp 837 89
all 838
imp 839 89
s 146
+ 841 1
= 842 148
imp 843 89
all 844
imp 845 89
imp 108 846
imp 387 847
imp 840 848
all 849
all 850
all 851
all 852
imp 391 393
imp 191 393
= 169 452
imp 856 89
all 857
imp 858 89
imp 859 89
imp 204 860
imp 861 89
imp 862 89
imp 797 863
imp 864 89
imp 865 89
all 866
imp 867 89
imp 308 868
imp 383 869
imp 870 89
imp 855 871
imp 872 89
imp 873 89
imp 854 874
imp 875 89
imp 831 876
imp 383 877
all 878
all 879
all 880
* 112 1
= 882 17
imp 883 89
all 884
imp 885 89
= 882 69
imp 887 89
all 888
imp 889 89
imp 886 890
all 891
all 892
all 893
imp 173 108
all 895
all 896
= 25 69
imp 898 89
all 899
imp 900 89
imp 308 901
all 902
all 903
= 59 17
imp 905 89
all 906
imp 907 89
imp 451 908
imp 308 909
all 910
imp 121 89
imp 911 912
imp 913 89
imp 914 89
imp 308 915
imp 916 89
imp 917 89
all 918
imp 919 89
all 920
all 921
imp 308 197
all 923
* 5 5
* 5 925
s 926
= 58 927
imp 928 89
all 929
imp 930 89
imp 308 931
all 932
* 112 17
* 934 59
* 148 70
= 935 936
all 937
all 938
all 939
all 940
= 304 127
imp 942 89
all 943
imp 944 89
= 59 252
imp 946 89
all 947
imp 948 89
imp 562 949
imp 308 950
all 951
= 25 112
imp 953 89
all 954
imp 955 89
* 168 252
s 957
* 958 5
* 329 252
s 960
* 961 1
s 962
= 959 963
imp 964 89
all 965
imp 966 89
imp 967 89
all 968
imp 969 89
imp 292 970
imp 956 971
imp 952 972
imp 945 973
all 974
all 975
all 976
all 977
s 70
* 5 979
+ 980 1
* 17 981
s 982
s 69
* 984 979
= 983 985
all 986
all 987
all 988
= 59 112
imp 990 89
all 991
imp 992 89
imp 204 993
imp 308 994
all 995
= 7 112
imp 997 89
all 998
imp 999 89
* 6 127
s 1001
* 1002 1
* 658 17
s 1004
= 1003 1005
imp 1006 89
all 1007
imp 1008 89
imp 1000 1009
all 1010
imp 1011 89
all 1012
imp 1013 89
imp 996 1014
imp 387 1015
all 1016
all 1017
s 616
+ 934 5
* 1019 1020
+ 17 1021
* 1 1020
+ 1023 17
* 1024 329
+ 1025 5
= 1022 1026
all 1027
all 1028
all 1029
all 1030
* 658 1
= 1032 5
imp 1033 89
all 1034
imp 1035 89
+ 252 5
= 1037 664
imp 1038 89
all 1039
imp 1040 89
imp 1041 89
imp 662 1042
imp 1043 89
imp 1036 1044
imp 671 1045
all 1046
all 1047
all 1048
all 1049
all 1050
= 59 127
imp 1052 89
all 1053
imp 1054 89
imp 451 1055
imp 308 1056
all 1057
= 5 664
imp 1059 89
all 1060
imp 1061 89
imp 1062 89
imp 662 1063
imp 1064 89
= 169 252
imp 1066 89
all 1067
imp 1068 89
* 168 395
s 1070
= 7 1071
imp 1072 89
all 1073
imp 1074 89
* 1 1071
+ 1076 5
= 309 1077
imp 1078 89
all 1079
imp 1080 89
imp 1081 89
imp 1075 1082
imp 1083 89
= 112 1077
imp 1085 89
all 1086
imp 1087 89
imp 1088 89
imp 1075 1089
imp 1090 89
imp 1084 1091
imp 1069 1092
all 1093
all 1094
imp 1095 89
imp 1065 1096
imp 1097 89
imp 1098 89
all 1099
imp 1100 89
imp 451 1101
imp 1058 1102
imp 499 1103
all 1104
all 1105
all 1106
all 1107
imp 251 562
all 1109
all 1110
all 1111
all 1112
= 128 5
imp 1114 89
all 1115
imp 1116 89
* 168 127
s 1118
= 7 1119
imp 1120 89
all 1121
imp 1122 89
* 1 1119
+ 1124 5
= 112 1125
imp 1126 89
all 1127
imp 1128 89
imp 1129 89
imp 1123 1130
imp 1131 89
imp 1084 1132
imp 1069 1133
all 1134
all 1135
imp 1136 89
all 1137
imp 1138 89
imp 1117 1139
imp 911 1140
imp 308 1141
all 1142
all 1143
all 1144
all 1145
* 168 309
s 1147
= 7 1148
imp 1149 89
all 1150
imp 1151 89
* 1 1148
+ 1153 5
= 400 1154
imp 1155 89
all 1156
imp 1157 89
imp 1158 89
imp 1152 1159
imp 1160 89
imp 1161 251
imp 399 1162
all 1163
all 1164
imp 1165 89
imp 435 1166
imp 1167 89
imp 1168 89
all 1169
imp 1170 89
imp 1171 89
all 1172
imp 1173 89
all 1174
all 1175
all 1176
all 1177
* 168 400
s 1179
= 7 1180
imp 1181 89
all 1182
imp 1183 89
* 1 1180
+ 1185 5
= 511 1186
imp 1187 89
all 1188
imp 1189 89
imp 1190 89
imp 1184 1191
imp 1192 89
imp 1193 1084
imp 1069 1194
all 1195
all 1196
= 169 112
imp 1198 89
all 1199
imp 1200 89
= 252 1125
imp 1202 89
all 1203
imp 1204 89
imp 1205 89
imp 1123 1206
imp 1207 89
imp 1208 1084
imp 1201 1209
imp 1197 1210
all 1211
all 1212
all 1213
all 1214
all 1215
all 1216
all 1217
* 112 252
s 1219
+ 1220 1
= 1221 758
imp 1222 89
all 1223
imp 1224 89
+ 763 1219
= 17 1226
imp 1227 89
all 1228
imp 1229 89
imp 1230 89
imp 1225 1231
imp 1232 89
imp 1233 89
imp 755 1234
imp 1235 89
imp 1236 89
imp 232 1237
imp 1238 89
imp 1239 89
all 1240
imp 1241 89
imp 1242 89
all 1243
imp 1244 89
imp 831 1245
all 1246
all 1247
all 1248
= 217 5
imp 1250 89
all 1251
imp 1252 89
= 6 0
imp 1254 191
= 304 168
imp 1256 89
all 1257
imp 1258 89
= 8 329
imp 1260 89
all 1261
imp 1262 89
s 329
+ 1264 1
= 1265 452
imp 1266 89
all 1267
imp 1268 89
imp 1269 89
imp 1263 1270
imp 1271 89
imp 1272 89
imp 447 1273
imp 1274 89
imp 1275 89
all 1276
imp 1277 89
imp 1259 1278
imp 383 1279
imp 1280 89
imp 1255 1281
imp 1282 89
imp 1283 89
imp 392 1284
imp 1285 89
imp 1286 89
all 1287
imp 1288 89
all 1289
imp 1253 1290
all 1291
= 8 51
imp 1293 89
all 1294
imp 1295 89
imp 1296 297
imp 297 297
= 304 0
imp 1299 89
all 1300
imp 1301 89
= 8 0
imp 1303 89
all 1304
imp 1305 89
* 5 17
= 304 1307
imp 1308 89
all 1309
imp 1310 89
imp 1311 89
imp 1306 1312
imp 1313 89
imp 1314 89
imp 720 1315
imp 1316 89
imp 1317 89
all 1318
imp 1319 89
imp 1302 1320
imp 1253 1321
imp 1322 89
imp 1298 1323
imp 1324 89
imp 1325 89
imp 1297 1326
imp 1327 89
all 1328
imp 296 376
all 1330
all 1331
imp 473 89
all 1333
imp 1334 89
all 1335
all 1336
= 70 5
imp 1338 89
all 1339
imp 1340 89
imp 192 108
imp 1341 1342
all 1343
all 1344
imp 831 89
all 1346
imp 1347 89
all 1348
all 1349
= 563 533
imp 1351 89
all 1352
imp 1353 89
+ 538 127
= 17 1355
imp 1356 89
all 1357
imp 1358 89
imp 1359 89
imp 1354 1360
imp 1361 89
imp 1362 89
imp 786 1363
imp 1364 89
imp 1365 89
imp 232 1366
imp 1367 89
imp 1368 89
all 1369
imp 1370 89
imp 1371 89
all 1372
imp 1373 89
imp 797 104
imp 1374 1375
all 1376
all 1377
all 1378
all 1379
imp 399 527
all 1381
all 1382
imp 1383 436
imp 1384 89
imp 1385 89
imp 232 1386
imp 1387 89
imp 1388 89
all 1389
imp 1390 89
imp 1391 89
all 1392
imp 1393 89
+ 400 395
= 169 1395
imp 1396 89
all 1397
imp 1398 89
imp 1399 527
all 1400
all 1401
* 252 112
s 1403
+ 1404 1
+ 395 127
s 1406
* 1407 5
s 1408
= 1405 1409
imp 1410 89
all 1411
imp 1412 89
* 1 1409
+ 1414 1403
= 17 1415
imp 1416 89
all 1417
imp 1418 89
imp 1419 89
imp 1413 1420
imp 1421 89
imp 1422 89
imp 1402 1423
imp 1424 89
imp 1425 89
imp 232 1426
imp 1427 89
imp 1428 89
all 1429
imp 1430 89
imp 1431 89
all 1432
imp 1433 89
imp 1394 1434
all 1435
all 1436
imp 831 1437
all 1438
all 1439
all 1440
= 169 400
imp 1442 89
all 1443
imp 1444 89
imp 1445 527
all 1446
all 1447
* 748 5
s 1449
= 563 1450
imp 1451 89
all 1452
imp 1453 89
* 1 1450
+ 1455 127
= 17 1456
imp 1457 89
all 1458
imp 1459 89
imp 1460 89
imp 1454 1461
imp 1462 89
imp 1463 89
imp 1448 1464
imp 1465 89
imp 1466 89
imp 232 1467
imp 1468 89
imp 1469 89
all 1470
imp 1471 89
imp 1472 89
all 1473
imp 1474 89
imp 558 1341
imp 1475 1476
imp 132 1477
all 1478
all 1479
all 1480
all 1481
all 1482
= 304 252
imp 1484 89
all 1485
imp 1486 89
imp 558 108
imp 1475 1488
imp 132 1489
imp 1487 1490
all 1491
all 1492
all 1493
all 1494
all 1495
= 217 252
imp 1497 89
all 1498
imp 1499 89
+ 252 1
= 1501 51
imp 1502 89
all 1503
imp 1504 89
imp 1505 505
= 112 0
imp 1507 505
v n10
* 5 1509
s 1510
+ 1511 1
= 1512 258
imp 1513 89
all 1514
imp 1515 89
+ 263 1510
= 127 1517
imp 1518 89
all 1519
imp 1520 89
imp 1521 89
imp 1516 1522
imp 1523 89
imp 251 1524
imp 1445 1525
all 1526
all 1527
= 330 1450
imp 1529 89
all 1530
imp 1531 89
+ 1455 112
= 17 1533
imp 1534 89
all 1535
imp 1536 89
imp 1537 89
imp 1532 1538
imp 1539 89
imp 1540 89
imp 1528 1541
imp 1542 89
imp 1543 89
imp 232 1544
imp 1545 89
imp 1546 89
all 1547
imp 1548 89
imp 1549 89
all 1550
imp 1551 89
= 8 252
imp 1553 89
all 1554
imp 1555 89
+ 531 1
= 1557 691
imp 1558 89
all 1559
imp 1560 89
imp 1561 89
imp 1556 1562
imp 1563 89
imp 1564 89
imp 1552 1565
imp 1566 89
imp 1567 89
all 1568
imp 1569 89
imp 945 1570
imp 1500 1571
imp 1572 89
imp 1508 1573
imp 1574 89
imp 1575 89
imp 1506 1576
imp 1577 89
= 330 17
imp 1579 89
all 1580
imp 1581 89
= 563 5
imp 1583 89
all 1584
imp 1585 89
imp 1394 1586
imp 1582 1587
imp 1578 1588
imp 945 1589
imp 1500 1590
all 1591
all 1592
all 1593
all 1594
all 1595
imp 296 191
imp 297 191
= 304 355
imp 1599 89
all 1600
imp 1601 89
imp 1602 89
imp 1306 1603
imp 1604 89
imp 1605 89
imp 831 1606
imp 1607 89
imp 1608 89
all 1609
imp 1610 89
imp 1302 1611
imp 303 1612
imp 1613 89
imp 1598 1614
imp 1615 89
imp 1616 89
imp 1597 1617
imp 1618 89
imp 1619 191
all 1620
all 1621
imp 473 191
imp 391 1623
all 1624
all 1625
all 1626
imp 503 191
imp 505 191
imp 1394 571
imp 1630 89
imp 1631 89
all 1632
imp 1633 89
imp 499 1634
imp 495 1635
imp 1636 89
imp 1629 1637
imp 1638 89
imp 1639 89
imp 1628 1640
imp 1641 89
imp 1642 104
imp 584 1643
all 1644
all 1645
all 1646
all 1647
= 217 51
imp 1649 89
all 1650
imp 1651 89
imp 1652 191
= 51 0
imp 1654 191
= 217 216
imp 1656 89
all 1657
imp 1658 89
= 304 51
imp 1660 89
all 1661
imp 1662 89
* 5 216
s 1664
+ 1665 1
= 1666 258
imp 1667 89
all 1668
imp 1669 89
+ 263 1664
= 127 1671
imp 1672 89
all 1673
imp 1674 89
imp 1675 89
imp 1670 1676
imp 1677 89
imp 251 1678
imp 399 1679
all 1680
all 1681
imp 1682 436
imp 1683 89
imp 1684 89
imp 232 1685
imp 1686 89
imp 1687 89
all 1688
imp 1689 89
imp 1690 89
all 1691
imp 1692 89
= 217 1664
imp 1694 89
all 1695
imp 1696 89
imp 1697 89
imp 1296 1698
imp 1699 89
imp 1700 89
imp 1693 1701
imp 1702 89
imp 1703 89
all 1704
imp 1705 89
imp 1663 1706
imp 1659 1707
imp 1708 89
imp 1655 1709
imp 1710 89
imp 1711 89
imp 1653 1712
imp 1713 89
imp 1714 89
all 1715
= 330 1664
imp 1717 89
all 1718
imp 1719 89
imp 1720 89
imp 451 1721
imp 1722 89
imp 1723 89
imp 1693 1724
imp 1725 89
imp 1726 89
all 1727
imp 1728 89
imp 387 1729
imp 1659 1730
imp 1731 89
imp 394 1732
imp 1733 89
imp 1734 89
imp 1653 1735
imp 1736 89
imp 1737 89
all 1738
imp 1739 89
hyp
spec 1336 216 1741
spec 1740 51 1742
= 5 51
= 17 1
= 6 193
imp 1652 297
imp 1654 297
imp 236 1679
all 1749
all 1750
imp 1751 343
imp 1752 89
imp 1753 89
imp 232 1754
imp 1755 89
imp 1756 89
all 1757
imp 1758 89
imp 1759 89
all 1760
imp 1761 89
imp 1762 1701
imp 1763 89
imp 1764 89
all 1765
imp 1766 89
imp 1663 1767
imp 1659 1768
imp 1769 89
imp 1748 1770
imp 1771 89
imp 1772 89
imp 1747 1773
imp 1774 89
imp 1652 393
imp 1654 393
imp 510 1679
all 1778
all 1779
imp 1780 547
imp 1781 89
imp 1782 89
imp 232 1783
imp 1784 89
imp 1785 89
all 1786
imp 1787 89
imp 1788 89
all 1789
imp 1790 89
imp 1791 1701
imp 1792 89
imp 1793 89
all 1794
imp 1795 89
imp 1663 1796
imp 1659 1797
imp 1798 89
imp 1777 1799
imp 1800 89
imp 1801 89
imp 1776 1802
imp 1803 89
imp 1714 104
imp 1804 1805
all 1806
= 563 1664
imp 1808 89
all 1809
imp 1810 89
imp 1811 89
imp 562 1812
imp 1813 89
imp 1814 89
imp 1791 1815
imp 1816 89
imp 1817 89
all 1818
imp 1819 89
imp 499 1820
imp 1659 1821
imp 1822 89
imp 506 1823
imp 1824 89
imp 1825 89
imp 1776 1826
imp 1827 89
imp 1693 1815
imp 1829 89
imp 1830 89
all 1831
imp 1832 89
imp 499 1833
imp 1659 1834
imp 1835 89
imp 1629 1836
imp 1837 89
imp 1838 89
imp 1653 1839
imp 1840 89
imp 1841 104
imp 1828 1842
all 1843
all 1844
spec 1647 216 1741
spec 1845 51 1846
spec 1807 1 1847
spec 1806 0 1848
mp 1714 1849 1741
= 7 216
imp 1851 89
all 1852
imp 1853 89
= 169 1664
imp 1855 89
all 1856
imp 1857 89
imp 1858 89
imp 204 1859
imp 1860 89
imp 1861 89
imp 1762 1862
imp 1863 89
imp 1864 89
all 1865
imp 1866 89
imp 308 1867
imp 1659 1868
imp 1869 89
imp 299 1870
imp 1871 89
imp 1872 89
imp 1747 1873
imp 1874 89
imp 1854 1875
spec 378 216 1741
spec 1876 51 1877
spec 92 216 1741
mp 1659 1878 1879
mp 1775 1850 1880
refl 193
law 1882
subst 1746 1 0 1881 1883
= 17 193
imp 1714 1885
imp 1654 89
all 1886
imp 1887 1888
imp 1889 89
imp 1777 1890
mp 1889 1741 1741
intro 1892
intro 1893
mp 1891 1741 1894
intro 1895
dne 1896
= 0 51
= 0 1
imp 1899 89
imp 308 1900
spec 189 0 1741
spec 1901 51 1902
spec 483 0 1741
mp 1663 1903 1904
refl 51
law 1906
subst 721 51 0 1741 1907
mp 1898 1905 1908
intro 1909
mp 1887 1897 1910
spec 1886 1 1911
mp 1714 1912 1741
subst 1745 193 51 1884 1913
mp 1744 1741 1914
intro 1915
gen 1916
mp 1716 1743 1917
intro 1918
dne 1919
intro 1920
gen 1921
intro 1922
imp 503 89
imp 505 89
imp 451 1745
imp 121 1926
spec 214 5 1741
spec 1927 1 1928
imp 292 89
spec 490 1 1741
spec 489 5 1931
imp 1505 191
imp 1507 191
imp 399 1525
all 1935
all 1936
imp 1937 436
imp 1938 89
imp 1939 89
imp 232 1940
imp 1941 89
imp 1942 89
all 1943
imp 1944 89
imp 1945 89
all 1946
imp 1947 89
imp 1948 1565
imp 1949 89
imp 1950 89
all 1951
imp 1952 89
imp 945 1953
imp 1500 1954
imp 1955 89
imp 1934 1956
imp 1957 89
imp 1958 89
imp 1933 1959
imp 1960 89
imp 1961 1953
imp 945 1962
imp 1500 1963
= 217 395
imp 1965 89
all 1966
imp 1967 89
+ 395 1
= 1969 51
imp 1970 89
all 1971
imp 1972 89
imp 1973 191
v n11
* 5 1975
s 1976
+ 1977 1
= 1978 258
imp 1979 89
all 1980
imp 1981 89
+ 263 1976
= 127 1983
imp 1984 89
all 1985
imp 1986 89
imp 1987 89
imp 1982 1988
imp 1989 89
imp 251 1990
imp 399 1991
all 1992
all 1993
imp 1994 436
imp 1995 89
imp 1996 89
imp 232 1997
imp 1998 89
imp 1999 89
all 2000
imp 2001 89
imp 2002 89
all 2003
imp 2004 89
= 330 310
imp 2006 89
all 2007
imp 2008 89
imp 2009 89
imp 451 2010
imp 2011 89
imp 2012 89
imp 2005 2013
imp 2014 89
imp 2015 89
all 2016
imp 2017 89
imp 387 2018
imp 1968 2019
imp 2020 89
imp 394 2021
imp 2022 89
imp 2023 89
imp 1974 2024
imp 2025 89
imp 2026 2018
imp 387 2027
imp 1968 2028
all 2029
spec 478 112 1741
spec 2030 17 2031
spec 1964 5 2032
mp 495 2033 1741
mp 499 2034 1741
mp 584 2035 1741
= 563 127
imp 2037 89
all 2038
imp 2039 89
spec 181 112 1741
= 1557 17
imp 2042 89
all 2043
imp 2044 89
= 1557 5
imp 2046 89
all 2047
imp 2048 89
imp 108 2049
imp 2045 2050
+ 748 1
= 2052 17
imp 2053 89
all 2054
imp 2055 89
= 2052 5
imp 2057 89
all 2058
imp 2059 89
imp 108 2060
imp 2056 2061
all 2062
spec 125 329 1741
spec 2063 1 2064
spec 2051 112 2065
imp 1505 393
imp 1507 393
imp 510 1525
all 2069
all 2070
imp 2071 547
imp 2072 89
imp 2073 89
imp 232 2074
imp 2075 89
imp 2076 89
all 2077
imp 2078 89
imp 2079 89
all 2080
imp 2081 89
imp 2082 1565
imp 2083 89
imp 2084 89
all 2085
imp 2086 89
imp 945 2087
imp 1500 2088
imp 2089 89
imp 2068 2090
imp 2091 89
imp 2092 89
imp 2067 2093
imp 2094 89
imp 1973 505
= 127 0
imp 2097 505
imp 1445 1991
all 2099
all 2100
imp 2101 1541
imp 2102 89
imp 2103 89
imp 232 2104
imp 2105 89
imp 2106 89
all 2107
imp 2108 89
imp 2109 89
all 2110
imp 2111 89
= 8 395
imp 2113 89
all 2114
imp 2115 89
= 2052 310
imp 2117 89
all 2118
imp 2119 89
imp 2120 89
imp 2116 2121
imp 2122 89
imp 2123 89
imp 2112 2124
imp 2125 89
imp 2126 89
all 2127
imp 2128 89
imp 1487 2129
imp 1968 2130
imp 2131 89
imp 2098 2132
imp 2133 89
imp 2134 89
imp 2096 2135
imp 2136 89
= 330 127
imp 2138 89
all 2139
imp 2140 89
imp 1552 2049
imp 2141 2142
imp 2137 2143
imp 1487 2144
imp 1968 2145
= 217 309
imp 2147 89
all 2148
imp 2149 89
= 304 395
imp 2151 89
all 2152
imp 2153 89
+ 309 1
= 2155 51
imp 2156 89
all 2157
imp 2158 89
imp 2159 1507
= 252 0
imp 2161 1507
= 169 511
imp 2163 89
all 2164
imp 2165 89
v n12
* 5 2167
s 2168
+ 2169 1
= 2170 258
imp 2171 89
all 2172
imp 2173 89
+ 263 2168
= 127 2175
imp 2176 89
all 2177
imp 2178 89
imp 2179 89
imp 2174 2180
imp 2181 89
imp 251 2182
imp 2166 2183
all 2184
all 2185
s 309
* 2187 5
s 2188
= 330 2189
imp 2190 89
all 2191
imp 2192 89
* 1 2189
+ 2194 112
= 17 2195
imp 2196 89
all 2197
imp 2198 89
imp 2199 89
imp 2193 2200
imp 2201 89
imp 2202 89
imp 2186 2203
imp 2204 89
imp 2205 89
imp 232 2206
imp 2207 89
imp 2208 89
all 2209
imp 2210 89
imp 2211 89
all 2212
imp 2213 89
= 8 309
imp 2215 89
all 2216
imp 2217 89
+ 2187 1
= 2219 401
imp 2220 89
all 2221
imp 2222 89
imp 2223 89
imp 2218 2224
imp 2225 89
imp 2226 89
imp 2214 2227
imp 2228 89
imp 2229 89
all 2230
imp 2231 89
imp 2154 2232
imp 2150 2233
imp 2234 89
imp 2162 2235
imp 2236 89
imp 2237 89
imp 2160 2238
imp 2239 89
= 563 17
imp 2241 89
all 2242
imp 2243 89
imp 2005 2060
imp 2244 2245
imp 2240 2246
imp 2154 2247
imp 2150 2248
all 2249
= 217 400
imp 2251 89
all 2252
imp 2253 89
= 304 309
imp 2255 89
all 2256
imp 2257 89
+ 400 1
= 2259 51
imp 2260 89
all 2261
imp 2262 89
imp 2263 505
= 395 0
imp 2265 505
v n13
* 5 2267
s 2268
+ 2269 1
= 2270 258
imp 2271 89
all 2272
imp 2273 89
+ 263 2268
= 127 2275
imp 2276 89
all 2277
imp 2278 89
imp 2279 89
imp 2274 2280
imp 2281 89
imp 251 2282
imp 1445 2283
all 2284
all 2285
imp 2286 1541
imp 2287 89
imp 2288 89
imp 232 2289
imp 2290 89
imp 2291 89
all 2292
imp 2293 89
imp 2294 89
all 2295
imp 2296 89
= 8 400
imp 2298 89
all 2299
imp 2300 89
s 400
+ 2302 1
= 2303 512
imp 2304 89
all 2305
imp 2306 89
imp 2307 89
imp 2301 2308
imp 2309 89
imp 2310 89
imp 2297 2311
imp 2312 89
imp 2313 89
all 2314
imp 2315 89
imp 2258 2316
imp 2254 2317
imp 2318 89
imp 2266 2319
imp 2320 89
imp 2321 89
imp 2264 2322
imp 2323 89
imp 399 2183
all 2325
all 2326
imp 2327 436
imp 2328 89
imp 2329 89
imp 232 2330
imp 2331 89
imp 2332 89
all 2333
imp 2334 89
imp 2335 89
all 2336
imp 2337 89
= 2219 5
imp 2339 89
all 2340
imp 2341 89
imp 2338 2342
imp 1582 2343
imp 2324 2344
imp 2258 2345
imp 2254 2346
all 2347
all 2348
= 217 511
imp 2350 89
all 2351
imp 2352 89
+ 511 1
= 2354 51
imp 2355 89
all 2356
imp 2357 89
imp 2358 505
v n14
* 5 2360
s 2361
+ 2362 1
= 2363 258
imp 2364 89
all 2365
imp 2366 89
+ 263 2361
= 127 2368
imp 2369 89
all 2370
imp 2371 89
imp 2372 89
imp 2367 2373
imp 2374 89
imp 251 2375
imp 1445 2376
all 2377
all 2378
imp 2379 1541
imp 2380 89
imp 2381 89
imp 232 2382
imp 2383 89
imp 2384 89
all 2385
imp 2386 89
imp 2387 89
all 2388
imp 2389 89
= 1557 1510
imp 2391 89
all 2392
imp 2393 89
imp 2394 89
imp 1556 2395
imp 2396 89
imp 2397 89
imp 2390 2398
imp 2399 89
imp 2400 89
all 2401
imp 2402 89
imp 945 2403
imp 2353 2404
imp 2405 89
imp 1508 2406
imp 2407 89
imp 2408 89
imp 2359 2409
imp 2410 89
imp 399 2283
all 2412
all 2413
imp 2414 436
imp 2415 89
imp 2416 89
imp 232 2417
imp 2418 89
imp 2419 89
all 2420
imp 2421 89
imp 2422 89
all 2423
imp 2424 89
imp 2425 1586
imp 1582 2426
imp 2411 2427
imp 945 2428
imp 2353 2429
all 2430
all 2431
all 2432
spec 1595 127 1741
spec 2433 112 2434
spec 2349 5 2435
spec 2250 17 2436
spec 2146 1 2437
mp 1500 2438 1741
mp 945 2439 1741
mp 2095 2440 1741
mp 1201 2441 1741
mp 558 2442 1741
mp 1586 2066 2443
mp 562 2444 1741
mp 2040 2041 2445
intro 2446
mp 567 1741 1741
intro 2448
intro 2449
mp 569 1741 2450
intro 2451
dne 2452
mp 567 2447 2453
intro 2454
mp 562 1741 1741
intro 2456
intro 2457
mp 569 1741 2458
intro 2459
dne 2460
mp 562 2455 2461
intro 2462
mp 570 1741 1741
intro 2464
intro 2465
mp 572 1741 2466
intro 2467
dne 2468
mp 570 2463 2469
intro 2470
mp 558 1741 1741
intro 2472
intro 2473
mp 572 1741 2474
intro 2475
dne 2476
mp 558 2471 2477
intro 2478
mp 573 2479 1741
mp 89 1741 2480
intro 2481
gen 2482
mp 575 2036 2483
intro 2484
dne 2485
intro 2486
mp 1930 1932 2487
mp 108 1929 2488
= 330 5
imp 2490 89
all 2491
imp 2492 89
imp 2493 89
imp 2494 451
spec 490 5 1741
spec 2495 1 2496
spec 1964 1 2032
mp 495 2498 1741
mp 499 2499 1741
mp 1642 2500 1741
imp 1973 1507
imp 2097 1507
imp 2166 1991
all 2504
all 2505
imp 2506 2203
imp 2507 89
imp 2508 89
imp 232 2509
imp 2510 89
imp 2511 89
all 2512
imp 2513 89
imp 2514 89
all 2515
imp 2516 89
imp 2517 2124
imp 2518 89
imp 2519 89
all 2520
imp 2521 89
imp 1487 2522
imp 1968 2523
imp 2524 89
imp 2503 2525
imp 2526 89
imp 2527 89
imp 2502 2528
imp 2529 89
imp 2082 2049
imp 840 2531
imp 2530 2532
imp 1487 2533
imp 1968 2534
imp 2159 2097
imp 2161 2097
= 169 1509
imp 2538 89
all 2539
imp 2540 89
imp 2541 2183
all 2542
all 2543
* 2302 5
s 2545
= 330 2546
imp 2547 89
all 2548
imp 2549 89
* 1 2546
+ 2551 112
= 17 2552
imp 2553 89
all 2554
imp 2555 89
imp 2556 89
imp 2550 2557
imp 2558 89
imp 2559 89
imp 2544 2560
imp 2561 89
imp 2562 89
imp 232 2563
imp 2564 89
imp 2565 89
all 2566
imp 2567 89
imp 2568 89
all 2569
imp 2570 89
imp 2571 2227
imp 2572 89
imp 2573 89
all 2574
imp 2575 89
imp 2154 2576
imp 2150 2577
imp 2578 89
imp 2537 2579
imp 2580 89
imp 2581 89
imp 2536 2582
imp 2583 89
imp 2045 2245
imp 2584 2585
imp 2154 2586
imp 2150 2587
all 2588
spec 2349 17 2435
spec 2589 5 2590
spec 2535 1 2591
mp 1500 2592 1741
mp 945 2593 1741
mp 1578 2594 1741
mp 1582 2595 1741
mp 1394 2596 1741
mp 1586 2066 2597
mp 562 2598 1741
mp 2040 2041 2599
intro 2600
mp 567 2601 2453
intro 2602
mp 562 2603 2461
intro 2604
mp 1630 1741 2466
intro 2606
dne 2607
mp 570 2605 2608
intro 2609
mp 1394 1741 1741
intro 2611
intro 2612
mp 1630 1741 2613
intro 2614
dne 2615
mp 1394 2610 2616
intro 2617
mp 1631 2618 1741
mp 89 1741 2619
intro 2620
gen 2621
mp 1633 2501 2622
intro 2623
dne 2624
intro 2625
mp 488 2497 2626
mp 204 2489 2627
intro 2628
= 0 17
imp 2630 89
= 2 112
imp 2632 89
all 2633
imp 2634 89
imp 1900 308
imp 97 2636
spec 210 0 1741
spec 2637 17 2638
spec 97 17 1741
mp 2635 2639 2640
refl 0
law 2642
subst 191 0 17 1741 2643
mp 505 1741 2644
intro 2645
mp 2631 2641 2646
mp 499 2629 2647
intro 2648
= 1501 5
imp 2650 89
all 2651
imp 2652 89
imp 2653 89
= 7 252
imp 2655 89
all 2656
imp 2657 89
imp 2654 2658
spec 486 112 1741
spec 2659 51 2660
mp 1924 2661 1741
mp 495 2649 2662
mp 104 1741 2663
intro 2664
= 1 5
= 304 253
imp 2667 89
all 2668
imp 2669 89
imp 2670 89
imp 1306 2671
imp 2672 89
imp 2673 89
imp 1394 2674
imp 2675 89
imp 2676 89
all 2677
imp 2678 89
imp 1302 2679
imp 495 2680
imp 2681 89
imp 1598 2682
imp 2683 89
imp 2684 89
imp 1628 2685
imp 2686 89
= 304 691
imp 2688 89
all 2689
imp 2690 89
imp 2691 89
imp 1306 2692
imp 2693 89
imp 2694 89
imp 1948 2695
imp 2696 89
imp 2697 89
all 2698
imp 2699 89
imp 1302 2700
imp 1500 2701
imp 2702 89
imp 1598 2703
imp 2704 89
imp 2705 89
imp 1933 2706
imp 2707 89
imp 2708 191
spec 1621 112 1741
spec 2709 1 2710
= 169 691
imp 2712 89
all 2713
imp 2714 89
imp 2715 89
imp 204 2716
imp 2717 89
imp 2718 89
imp 2082 2719
imp 2720 89
imp 2721 89
all 2722
imp 2723 89
imp 308 2724
imp 1500 2725
imp 2726 89
imp 855 2727
imp 2728 89
imp 2729 89
imp 2067 2730
imp 2731 89
subst 2732 17 0 1741 1741
mp 2687 2711 2733
refl 1
law 2735
subst 2666 1 0 2734 2736
imp 297 393
imp 558 2674
imp 2739 89
imp 2740 89
all 2741
imp 2742 89
imp 1302 2743
imp 495 2744
imp 2745 89
imp 2738 2746
imp 2747 89
imp 2748 89
imp 504 2749
imp 2750 89
spec 2709 5 2710
imp 191 505
imp 1552 2719
imp 2754 89
imp 2755 89
all 2756
imp 2757 89
imp 308 2758
imp 1500 2759
imp 2760 89
imp 2753 2761
imp 2762 89
imp 2763 89
imp 1506 2764
imp 2765 89
subst 2766 17 0 1741 1741
mp 2751 2752 2767
subst 1745 0 1 2737 2768
mp 104 1741 2769
intro 2770
mp 1925 2665 2771
intro 2772
dne 2773
mp 104 1741 2774
intro 2775
imp 1961 191
imp 1505 2777
imp 2026 191
imp 1973 2779
all 2780
spec 1626 112 1741
spec 2781 17 2782
spec 2778 1 2783
mp 503 2784 1741
mp 1642 2785 1741
subst 2666 1 0 2786 2736
spec 2778 5 2783
mp 503 2788 1741
mp 584 2789 1741
subst 1745 0 1 2787 2790
mp 104 1741 2791
intro 2792
mp 1924 2776 2793
intro 2794
dne 2795
intro 2796
intro 2797
gen 2798
gen 2799
gen 2800
gen 2801
mp 1648 1923 2802
intro 2803
mp 392 1741 1741
intro 2805
intro 2806
mp 472 1741 2807
intro 2808
dne 2809
mp 391 2810 1741
intro 2811
intro 2812
gen 2813
gen 2814
gen 2815
mp 1627 2804 2816
intro 2817
mp 1616 1741 1741
intro 2819
intro 2820
mp 1618 1741 2821
intro 2822
dne 2823
mp 1598 1741 1741
intro 2825
intro 2826
mp 1615 2824 2827
intro 2828
dne 2829
mp 297 2830 2643
intro 2831
gen 2832
gen 2833
mp 1622 2818 2834
intro 2835
imp 2097 191
imp 2005 2124
imp 2838 89
imp 2839 89
all 2840
imp 2841 89
imp 1487 2842
imp 1968 2843
imp 2844 89
imp 2837 2845
imp 2846 89
imp 2847 89
imp 1974 2848
imp 2849 89
imp 2850 2842
imp 1487 2851
imp 1968 2852
imp 2159 191
= 330 401
imp 2855 89
all 2856
imp 2857 89
imp 2858 89
imp 451 2859
imp 2860 89
imp 2861 89
imp 2338 2862
imp 2863 89
imp 2864 89
all 2865
imp 2866 89
imp 387 2867
imp 2150 2868
imp 2869 89
imp 394 2870
imp 2871 89
imp 2872 89
imp 2854 2873
imp 2874 89
imp 2875 2867
imp 387 2876
imp 2150 2877
all 2878
spec 478 127 1741
spec 2879 112 2880
spec 2853 17 2881
mp 1500 2882 1741
mp 945 2883 1741
mp 1578 2884 1741
+ 691 1
= 2886 17
imp 2887 89
all 2888
imp 2889 89
* 17 309
= 2052 2891
imp 2892 89
all 2893
imp 2894 89
+ 2891 1
= 2896 5
imp 2897 89
all 2898
imp 2899 89
imp 2900 2060
imp 2895 2901
= 2219 17
imp 2903 89
all 2904
imp 2905 89
imp 108 2342
imp 2906 2907
all 2908
* 1 252
spec 125 420 1741
spec 2909 2910 2911
spec 2902 5 2912
mp 1561 2913 1741
imp 2071 1363
imp 2915 89
imp 2916 89
imp 232 2917
imp 2918 89
imp 2919 89
all 2920
imp 2921 89
imp 2922 89
all 2923
imp 2924 89
= 169 2302
imp 2926 89
all 2927
imp 2928 89
imp 2929 1525
all 2930
all 2931
* 112 400
s 2933
+ 2934 1
s 748
* 2936 5
s 2937
= 2935 2938
imp 2939 89
all 2940
imp 2941 89
* 1 2938
+ 2943 2933
= 17 2944
imp 2945 89
all 2946
imp 2947 89
imp 2948 89
imp 2942 2949
imp 2950 89
imp 2951 89
imp 2932 2952
imp 2953 89
imp 2954 89
imp 232 2955
imp 2956 89
imp 2957 89
all 2958
imp 2959 89
imp 2960 89
all 2961
imp 2962 89
= 1557 127
imp 2964 89
all 2965
imp 2966 89
s 511
= 169 2968
imp 2969 89
all 2970
imp 2971 89
imp 2972 1991
all 2973
all 2974
* 127 511
s 2976
+ 2977 1
s 2187
* 2979 5
s 2980
= 2978 2981
imp 2982 89
all 2983
imp 2984 89
* 1 2981
+ 2986 2976
= 17 2987
imp 2988 89
all 2989
imp 2990 89
imp 2991 89
imp 2985 2992
imp 2993 89
imp 2994 89
imp 2975 2995
imp 2996 89
imp 2997 89
imp 232 2998
imp 2999 89
imp 3000 89
all 3001
imp 3002 89
imp 3003 89
all 3004
imp 3005 89
imp 2112 2900
imp 3006 3007
imp 2967 3008
imp 2258 3009
= 304 400
imp 3011 89
all 3012
imp 3013 89
= 2052 252
imp 3015 89
all 3016
imp 3017 89
s 1509
= 169 3019
imp 3020 89
all 3021
imp 3022 89
imp 3023 2183
all 3024
all 3025
s 2302
* 3027 5
s 3028
= 563 3029
imp 3030 89
all 3031
imp 3032 89
* 1 3029
+ 3034 127
= 17 3035
imp 3036 89
all 3037
imp 3038 89
imp 3039 89
imp 3033 3040
imp 3041 89
imp 3042 89
imp 3026 3043
imp 3044 89
imp 3045 89
imp 232 3046
imp 3047 89
imp 3048 89
all 3049
imp 3050 89
imp 3051 89
all 3052
imp 3053 89
imp 2214 108
imp 3054 3055
imp 3018 3056
imp 3014 3057
all 3058
= 304 511
imp 3060 89
all 3061
imp 3062 89
= 2219 112
imp 3064 89
all 3065
imp 3066 89
s 1975
= 169 3068
imp 3069 89
all 3070
imp 3071 89
imp 3072 2283
all 3073
all 3074
s 2968
* 3076 5
s 3077
= 563 3078
imp 3079 89
all 3080
imp 3081 89
* 1 3078
+ 3083 127
= 17 3084
imp 3085 89
all 3086
imp 3087 89
imp 3088 89
imp 3082 3089
imp 3090 89
imp 3091 89
imp 3075 3092
imp 3093 89
imp 3094 89
imp 232 3095
imp 3096 89
imp 3097 89
all 3098
imp 3099 89
imp 3100 89
all 3101
imp 3102 89
imp 510 2283
all 3104
all 3105
imp 3106 547
imp 3107 89
imp 3108 89
imp 232 3109
imp 3110 89
imp 3111 89
all 3112
imp 3113 89
imp 3114 89
all 3115
imp 3116 89
imp 3117 108
imp 3103 3118
imp 3067 3119
imp 3063 3120
all 3121
all 3122
= 304 1509
imp 3124 89
all 3125
imp 3126 89
imp 2379 1464
imp 3128 89
imp 3129 89
imp 232 3130
imp 3131 89
imp 3132 89
all 3133
imp 3134 89
imp 3135 89
all 3136
imp 3137 89
imp 510 2376
all 3139
all 3140
imp 3141 547
imp 3142 89
imp 3143 89
imp 232 3144
imp 3145 89
imp 3146 89
all 3147
imp 3148 89
imp 3149 89
all 3150
imp 3151 89
imp 3152 108
imp 3138 3153
imp 132 3154
imp 3127 3155
all 3156
all 3157
all 3158
spec 1495 252 1741
spec 3159 329 3160
spec 3123 17 3161
spec 3059 2910 3162
spec 3010 5 3163
= 304 216
imp 3165 89
all 3166
imp 3167 89
imp 1253 308
imp 3168 3169
imp 108 308
imp 387 3171
all 3172
spec 125 51 1741
spec 3173 216 3174
spec 3170 252 3175
spec 102 51 1741
mp 3168 3176 3177
mp 1968 3178 1741
mp 2154 3164 3179
mp 840 3180 1741
* 112 511
s 3182
+ 3183 1
= 3184 2981
imp 3185 89
all 3186
imp 3187 89
+ 2986 3182
= 17 3189
imp 3190 89
all 3191
imp 3192 89
imp 3193 89
imp 3188 3194
imp 3195 89
imp 3196 89
imp 2975 3197
imp 3198 89
imp 3199 89
imp 232 3200
imp 3201 89
imp 3202 89
all 3203
imp 3204 89
imp 3205 89
all 3206
imp 3207 89
imp 2517 3208
imp 752 2183
all 3210
all 3211
* 112 1509
s 3213
+ 3214 1
= 3215 758
imp 3216 89
all 3217
imp 3218 89
+ 763 3213
= 17 3220
imp 3221 89
all 3222
imp 3223 89
imp 3224 89
imp 3219 3225
imp 3226 89
imp 3227 89
imp 3212 3228
imp 3229 89
imp 3230 89
imp 232 3231
imp 3232 89
imp 3233 89
all 3234
imp 3235 89
imp 3236 89
all 3237
imp 3238 89
imp 2338 3239
all 3240
spec 1248 252 1741
spec 3241 112 3242
spec 3209 1 3243
mp 1552 3244 1741
mp 2963 3181 3245
mp 2925 3246 1741
mp 2890 2914 3247
intro 3248
mp 1561 1741 1741
intro 3250
intro 3251
mp 1563 1741 3252
intro 3253
dne 3254
mp 1561 3249 3255
intro 3256
mp 1556 1741 1741
intro 3258
intro 3259
mp 1563 1741 3260
intro 3261
dne 3262
mp 1556 3257 3263
intro 3264
mp 1564 1741 1741
intro 3266
intro 3267
mp 1566 1741 3268
intro 3269
dne 3270
mp 1564 3265 3271
intro 3272
mp 1552 1741 1741
intro 3274
intro 3275
mp 1566 1741 3276
intro 3277
dne 3278
mp 1552 3273 3279
intro 3280
mp 1567 3281 1741
mp 2045 1741 3282
intro 3283
gen 3284
mp 1569 2885 3285
intro 3286
dne 3287
intro 3288
intro 3289
intro 3290
intro 3291
intro 3292
gen 3293
gen 3294
gen 3295
gen 3296
gen 3297
mp 1596 2836 3298
intro 3299
= 882 5
imp 3301 89
all 3302
imp 3303 89
imp 192 121
imp 3304 3305
spec 1344 5 1741
spec 3306 1 3307
= 1501 127
imp 3309 89
all 3310
imp 3311 89
imp 2166 1525
all 3313
all 3314
= 1557 2189
imp 3316 89
all 3317
imp 3318 89
+ 2194 252
= 17 3320
imp 3321 89
all 3322
imp 3323 89
imp 3324 89
imp 3319 3325
imp 3326 89
imp 3327 89
imp 3315 3328
imp 3329 89
imp 3330 89
imp 232 3331
imp 3332 89
imp 3333 89
all 3334
imp 3335 89
imp 3336 89
all 3337
imp 3338 89
imp 1552 3304
imp 3339 3340
imp 3312 3341
= 1969 252
imp 3343 89
all 3344
imp 3345 89
imp 2541 1991
all 3347
all 3348
= 563 2546
imp 3350 89
all 3351
imp 3352 89
+ 2551 127
= 17 3354
imp 3355 89
all 3356
imp 3357 89
imp 3358 89
imp 3353 3359
imp 3360 89
imp 3361 89
imp 3349 3362
imp 3363 89
imp 3364 89
imp 232 3365
imp 3366 89
imp 3367 89
all 3368
imp 3369 89
imp 3370 89
all 3371
imp 3372 89
imp 2517 1341
imp 3373 3374
imp 3346 3375
all 3376
= 2155 112
imp 3378 89
all 3379
imp 3380 89
= 169 1975
imp 3382 89
all 3383
imp 3384 89
imp 3385 2183
all 3386
all 3387
* 2968 5
s 3389
= 563 3390
imp 3391 89
all 3392
imp 3393 89
* 1 3390
+ 3395 127
= 17 3396
imp 3397 89
all 3398
imp 3399 89
imp 3400 89
imp 3394 3401
imp 3402 89
imp 3403 89
imp 3388 3404
imp 3405 89
imp 3406 89
imp 232 3407
imp 3408 89
imp 3409 89
all 3410
imp 3411 89
imp 3412 89
all 3413
imp 3414 89
imp 510 2183
all 3416
all 3417
imp 3418 547
imp 3419 89
imp 3420 89
imp 232 3421
imp 3422 89
imp 3423 89
all 3424
imp 3425 89
imp 3426 89
all 3427
imp 3428 89
imp 3429 1341
imp 3415 3430
imp 3381 3431
all 3432
all 3433
imp 2286 1464
imp 3435 89
imp 3436 89
imp 232 3437
imp 3438 89
imp 3439 89
all 3440
imp 3441 89
imp 3442 89
all 3443
imp 3444 89
imp 3117 1341
imp 3445 3446
imp 132 3447
all 3448
all 3449
all 3450
spec 1482 127 1741
spec 3451 112 3452
spec 3434 17 3453
spec 3377 5 3454
spec 3342 1 3455
mp 132 3456 1741
mp 1475 3457 1741
mp 558 3458 1741
mp 1341 3308 3459
spec 1901 1 1902
imp 1552 308
imp 2005 308
all 3463
spec 835 127 1741
mp 1487 3465 1741
spec 3464 17 3466
spec 3462 1 3467
mp 558 3468 1741
mp 308 3461 3469
subst 2666 1 0 1741 2736
mp 1899 3470 3471
intro 3472
mp 192 3460 3473
intro 3474
intro 3475
intro 3476
intro 3477
gen 3478
gen 3479
gen 3480
gen 3481
gen 3482
mp 1496 3300 3483
intro 3484
imp 2005 89
all 3486
imp 2338 89
all 3488
imp 3489 89
spec 1349 252 1741
spec 3490 1 3491
* 127 1
= 3493 112
imp 3494 89
all 3495
imp 3496 89
* 252 1
= 3498 5
imp 3499 89
all 3500
imp 3501 89
imp 2506 3328
imp 3503 89
imp 3504 89
imp 232 3505
imp 3506 89
imp 3507 89
all 3508
imp 3509 89
imp 3510 89
all 3511
imp 3512 89
* 395 112
s 3514
+ 3515 1
= 3516 2189
imp 3517 89
all 3518
imp 3519 89
+ 2194 3514
= 17 3521
imp 3522 89
all 3523
imp 3524 89
imp 3525 89
imp 3520 3526
imp 3527 89
imp 3528 89
imp 2506 3529
imp 3530 89
imp 3531 89
imp 232 3532
imp 3533 89
imp 3534 89
all 3535
imp 3536 89
imp 3537 89
all 3538
imp 3539 89
* 309 127
s 3541
+ 3542 1
= 3543 2546
imp 3544 89
all 3545
imp 3546 89
+ 2551 3541
= 17 3548
imp 3549 89
all 3550
imp 3551 89
imp 3552 89
imp 3547 3553
imp 3554 89
imp 3555 89
imp 2544 3556
imp 3557 89
imp 3558 89
imp 232 3559
imp 3560 89
imp 3561 89
all 3562
imp 3563 89
imp 3564 89
all 3565
imp 3566 89
* 127 5
= 3568 1
imp 2571 3569
imp 3567 3570
imp 3385 2283
all 3572
all 3573
imp 3574 3404
imp 3575 89
imp 3576 89
imp 232 3577
imp 3578 89
imp 3579 89
all 3580
imp 3581 89
imp 3582 89
all 3583
imp 3584 89
= 330 3390
imp 3586 89
all 3587
imp 3588 89
+ 3395 112
= 17 3590
imp 3591 89
all 3592
imp 3593 89
imp 3594 89
imp 3589 3595
imp 3596 89
imp 3597 89
imp 3574 3598
imp 3599 89
imp 3600 89
imp 232 3601
imp 3602 89
imp 3603 89
all 3604
imp 3605 89
imp 3606 89
all 3607
imp 3608 89
imp 3609 104
imp 3585 3610
all 3611
imp 3141 1363
imp 3613 89
imp 3614 89
imp 232 3615
imp 3616 89
imp 3617 89
all 3618
imp 3619 89
imp 3620 89
all 3621
imp 3622 89
imp 3152 104
imp 3623 3624
all 3625
all 3626
spec 1379 395 1741
spec 3627 127 3628
spec 3612 882 3629
spec 3571 17 3630
imp 1069 2183
all 3632
all 3633
* 329 5
s 3635
= 3543 3636
imp 3637 89
all 3638
imp 3639 89
* 1 3636
+ 3641 3541
= 17 3642
imp 3643 89
all 3644
imp 3645 89
imp 3646 89
imp 3640 3647
imp 3648 89
imp 3649 89
imp 3634 3650
imp 3651 89
imp 3652 89
imp 232 3653
imp 3654 89
imp 3655 89
all 3656
imp 3657 89
imp 3658 89
all 3659
imp 3660 89
+ 1975 309
= 169 3662
imp 3663 89
all 3664
imp 3665 89
imp 3666 2183
all 3667
all 3668
* 309 112
s 3670
+ 3671 1
+ 511 252
s 3673
* 3674 5
s 3675
= 3672 3676
imp 3677 89
all 3678
imp 3679 89
* 1 3676
+ 3681 3670
= 17 3682
imp 3683 89
all 3684
imp 3685 89
imp 3686 89
imp 3680 3687
imp 3688 89
imp 3689 89
imp 3669 3690
imp 3691 89
imp 3692 89
imp 232 3693
imp 3694 89
imp 3695 89
all 3696
imp 3697 89
imp 3698 89
all 3699
imp 3700 89
imp 3429 3701
+ 2167 395
= 169 3703
imp 3704 89
all 3705
imp 3706 89
imp 3707 2283
all 3708
all 3709
* 400 112
s 3711
+ 3712 1
+ 1509 127
s 3714
* 3715 5
s 3716
= 3713 3717
imp 3718 89
all 3719
imp 3720 89
* 1 3717
+ 3722 3711
= 17 3723
imp 3724 89
all 3725
imp 3726 89
imp 3727 89
imp 3721 3728
imp 3729 89
imp 3730 89
imp 3710 3731
imp 3732 89
imp 3733 89
imp 232 3734
imp 3735 89
imp 3736 89
all 3737
imp 3738 89
imp 3739 89
all 3740
imp 3741 89
imp 2425 3742
all 3743
= 2052 2546
imp 3745 89
all 3746
imp 3747 89
+ 2551 395
= 17 3749
imp 3750 89
all 3751
imp 3752 89
imp 3753 89
imp 3748 3754
imp 3755 89
imp 3756 89
imp 3349 3757
imp 3758 89
imp 3759 89
imp 232 3760
imp 3761 89
imp 3762 89
all 3763
imp 3764 89
imp 3765 89
all 3766
imp 3767 89
imp 3388 3598
imp 3769 89
imp 3770 89
imp 232 3771
imp 3772 89
imp 3773 89
all 3774
imp 3775 89
imp 3776 89
all 3777
imp 3778 89
imp 399 2376
all 3780
all 3781
imp 3782 436
imp 3783 89
imp 3784 89
imp 232 3785
imp 3786 89
imp 3787 89
all 3788
imp 3789 89
imp 3790 89
all 3791
imp 3792 89
+ 2267 395
= 169 3794
imp 3795 89
all 3796
imp 3797 89
imp 3798 2376
all 3799
all 3800
+ 1975 127
s 3802
* 3803 5
s 3804
= 1405 3805
imp 3806 89
all 3807
imp 3808 89
* 1 3805
+ 3810 1403
= 17 3811
imp 3812 89
all 3813
imp 3814 89
imp 3815 89
imp 3809 3816
imp 3817 89
imp 3818 89
imp 3801 3819
imp 3820 89
imp 3821 89
imp 232 3822
imp 3823 89
imp 3824 89
all 3825
imp 3826 89
imp 3827 89
all 3828
imp 3829 89
imp 3793 3830
all 3831
all 3832
imp 3779 3833
v n15
* 5 3835
s 3836
+ 3837 1
= 3838 258
imp 3839 89
all 3840
imp 3841 89
+ 263 3836
= 127 3843
imp 3844 89
all 3845
imp 3846 89
imp 3847 89
imp 3842 3848
imp 3849 89
imp 251 3850
imp 399 3851
all 3852
all 3853
imp 3854 436
imp 3855 89
imp 3856 89
imp 232 3857
imp 3858 89
imp 3859 89
all 3860
imp 3861 89
imp 3862 89
all 3863
imp 3864 89
imp 1399 3851
all 3866
all 3867
imp 3868 1423
imp 3869 89
imp 3870 89
imp 232 3871
imp 3872 89
imp 3873 89
all 3874
imp 3875 89
imp 3876 89
all 3877
imp 3878 89
imp 3865 3879
all 3880
all 3881
imp 2425 3882
all 3883
spec 1440 395 1741
spec 3884 252 3885
spec 3834 112 3886
mp 3768 3887 1741
spec 3744 5 3888
spec 3702 1 3889
mp 2005 3890 1741
subst 3661 1037 127 1741 3891
mp 3540 3631 3892
mp 3513 3893 1741
= 882 882
= 3493 3568
imp 3896 89
spec 3897 1 1741
refl 882
law 3899
mp 3895 3898 3900
intro 3901
subst 3502 882 17 3894 3902
mp 3497 1741 3903
intro 3904
gen 3905
mp 3487 3492 3906
intro 3907
dne 3908
mp 886 1741 3909
intro 3910
gen 3911
mp 131 1741 3912
intro 3913
dne 3914
intro 3915
intro 3916
intro 3917
gen 3918
gen 3919
gen 3920
gen 3921
gen 3922
mp 1483 3485 3923
intro 3924
imp 752 527
all 3926
all 3927
imp 3928 772
imp 3929 89
imp 3930 89
imp 232 3931
imp 3932 89
imp 3933 89
all 3934
imp 3935 89
imp 3936 89
all 3937
imp 3938 89
+ 400 748
= 169 3940
imp 3941 89
all 3942
imp 3943 89
imp 3944 527
all 3945
all 3946
+ 395 420
s 3948
* 3949 5
s 3950
= 1405 3951
imp 3952 89
all 3953
imp 3954 89
* 1 3951
+ 3956 1403
= 17 3957
imp 3958 89
all 3959
imp 3960 89
imp 3961 89
imp 3955 3962
imp 3963 89
imp 3964 89
imp 3947 3965
imp 3966 89
imp 3967 89
imp 232 3968
imp 3969 89
imp 3970 89
all 3971
imp 3972 89
imp 3973 89
all 3974
imp 3975 89
imp 3939 3976
all 3977
imp 1436 3978
all 3979
imp 236 416
all 3981
all 3982
imp 3983 343
imp 3984 89
imp 3985 89
imp 232 3986
imp 3987 89
imp 3988 89
all 3989
imp 3990 89
imp 3991 89
all 3992
imp 3993 89
+ 309 0
= 169 3995
imp 3996 89
all 3997
imp 3998 89
imp 3999 416
all 4000
all 4001
* 127 112
s 4003
+ 4004 1
+ 252 0
s 4006
* 4007 5
s 4008
= 4005 4009
imp 4010 89
all 4011
imp 4012 89
* 1 4009
+ 4014 4003
= 17 4015
imp 4016 89
all 4017
imp 4018 89
imp 4019 89
imp 4013 4020
imp 4021 89
imp 4022 89
imp 4002 4023
imp 4024 89
imp 4025 89
imp 232 4026
imp 4027 89
imp 4028 89
all 4029
imp 4030 89
imp 4031 89
all 4032
imp 4033 89
imp 3994 4034
all 4035
ind 1436
+ 400 0
= 169 4038
imp 4039 89
all 4040
imp 4041 89
imp 4042 527
all 4043
all 4044
+ 395 0
s 4046
* 4047 5
s 4048
= 330 4049
imp 4050 89
all 4051
imp 4052 89
* 1 4049
+ 4054 112
= 17 4055
imp 4056 89
all 4057
imp 4058 89
imp 4059 89
imp 4053 4060
imp 4061 89
imp 4062 89
imp 4045 4063
imp 4064 89
imp 4065 89
imp 232 4066
imp 4067 89
imp 4068 89
all 4069
imp 4070 89
imp 4071 89
all 4072
imp 4073 89
= 1 69
= 70 17
imp 236 527
all 4077
all 4078
imp 4079 343
imp 4080 89
imp 4081 89
imp 232 4082
imp 4083 89
imp 4084 89
all 4085
imp 4086 89
imp 4087 89
all 4088
imp 4089 89
imp 4090 721
spec 723 112 1741
spec 4091 1 4092
mp 3994 4093 1741
subst 2666 1 51 4094 2736
spec 53 5 1741
subst 4076 51 1 4095 4096
refl 59
law 4098
subst 4075 59 5 4097 4099
imp 1069 527
all 4101
all 4102
= 1557 3636
imp 4104 89
all 4105
imp 4106 89
+ 3641 252
= 17 4108
imp 4109 89
all 4110
imp 4111 89
imp 4112 89
imp 4107 4113
imp 4114 89
imp 4115 89
imp 4103 4116
imp 4117 89
imp 4118 89
imp 232 4119
imp 4120 89
imp 4121 89
all 4122
imp 4123 89
imp 4124 89
all 4125
imp 4126 89
+ 17 0
+ 112 0
= 1 4129
add0 17
law 4131
refl 4128
law 4133
subst 4130 4128 17 4132 4134
subst 4127 17 4128 4135 1741
subst 4074 5 59 4100 4136
intro 4137
gen 4138
mp 4036 4037 4139
= 5 2910
imp 4141 89
imp 2082 4142
imp 4143 89
imp 4144 89
all 4145
= 169 2187
imp 4147 89
all 4148
imp 4149 89
imp 4150 1525
all 4151
all 4152
s 531
* 4154 5
s 4155
= 330 4156
imp 4157 89
all 4158
imp 4159 89
* 1 4156
+ 4161 112
= 17 4162
imp 4163 89
all 4164
imp 4165 89
imp 4166 89
imp 4160 4167
imp 4168 89
imp 4169 89
imp 4153 4170
imp 4171 89
imp 4172 89
imp 232 4173
imp 4174 89
imp 4175 89
all 4176
imp 4177 89
imp 4178 89
all 4179
imp 4180 89
* 1 395
= 5 4182
imp 4183 89
imp 2112 4184
imp 4185 89
imp 4186 89
all 4187
imp 4188 89
imp 4181 4189
imp 752 1991
all 4191
all 4192
imp 4193 772
imp 4194 89
imp 4195 89
imp 232 4196
imp 4197 89
imp 4198 89
all 4199
imp 4200 89
imp 4201 89
all 4202
imp 4203 89
* 1 309
= 5 4205
imp 4206 89
imp 3429 4207
imp 4208 89
imp 4209 89
all 4210
imp 4211 89
imp 4204 4212
all 4213
spec 808 127 1741
spec 4214 5 4215
spec 4190 1 4216
mp 3939 4217 1741
+ 511 2187
= 169 4219
imp 4220 89
all 4221
imp 4222 89
imp 4223 1525
all 4224
all 4225
* 395 127
s 4227
+ 4228 1
+ 309 531
s 4230
* 4231 5
s 4232
= 4229 4233
imp 4234 89
all 4235
imp 4236 89
* 1 4233
+ 4238 4227
= 17 4239
imp 4240 89
all 4241
imp 4242 89
imp 4243 89
imp 4237 4244
imp 4245 89
imp 4246 89
imp 4226 4247
imp 4248 89
imp 4249 89
imp 232 4250
imp 4251 89
imp 4252 89
all 4253
imp 4254 89
imp 4255 89
all 4256
imp 4257 89
+ 1509 2302
= 169 4259
imp 4260 89
all 4261
imp 4262 89
imp 4263 1991
all 4264
all 4265
s 3940
* 4267 5
s 4268
= 330 4269
imp 4270 89
all 4271
imp 4272 89
* 1 4269
+ 4274 112
= 17 4275
imp 4276 89
all 4277
imp 4278 89
imp 4279 89
imp 4273 4280
imp 4281 89
imp 4282 89
imp 4266 4283
imp 4284 89
imp 4285 89
imp 232 4286
imp 4287 89
imp 4288 89
all 4289
imp 4290 89
imp 4291 89
all 4292
imp 4293 89
* 882 252
* 3568 395
= 4296 1
* 112 2910
* 127 691
= 4299 3493
= 1 17
refl 5
law 4302
subst 4301 5 2910 1741 4303
refl 4298
law 4305
subst 4300 2910 5 4304 4306
* 1 1219
= 1 4299
= 4299 1
* 798 252
* 452 1
* 5 3493
= 4312 4313
spec 86 1 1741
spec 85 112 4315
spec 4314 252 4316
= 4296 4182
* 1 127
= 3493 4319
spec 66 112 1741
spec 4320 1 4321
refl 4295
law 4323
subst 4318 882 798 4322 4324
= 1 4296
* 3568 1
* 127 59
= 4327 4328
* 252 5
* 4330 1
* 252 59
= 4331 4332
all 4333
spec 86 112 1741
spec 4334 1 4335
spec 4329 252 4336
subst 4326 4295 4298 4337 4324
subst 4310 4295 4311 4325 4338
subst 4310 4311 4308 4317 4339
subst 4309 4298 4308 4340 4306
subst 4297 4311 4308 4317 4325
subst 4297 4308 4298 4341 4342
subst 4297 4298 148 4307 4343
imp 1069 1991
all 4345
all 4346
* 3541 511
s 4348
+ 4349 1
= 4350 3636
imp 4351 89
all 4352
imp 4353 89
+ 3641 4348
= 17 4355
imp 4356 89
all 4357
imp 4358 89
imp 4359 89
imp 4354 4360
imp 4361 89
imp 4362 89
imp 4347 4363
imp 4364 89
imp 4365 89
imp 232 4366
imp 4367 89
imp 4368 89
all 4369
imp 4370 89
imp 4371 89
all 4372
imp 4373 89
s 133
+ 127 168
+ 252 112
s 4377
= 4378 1
+ 17 127
+ 51 4380
+ 252 329
= 1 4382
= 4382 1
+ 51 17
+ 127 4385
+ 51 112
+ 252 4387
= 4388 1
+ 51 133
+ 51 4377
= 4391 304
+ 1 252
= 1501 4393
spec 15 127 1741
spec 4394 17 4395
refl 4390
law 4397
subst 4392 133 4380 4396 4398
+ 252 304
+ 51 1501
= 4400 4401
+ 395 8
+ 5 1969
= 4403 4404
all 4405
spec 34 127 1741
spec 4406 51 4407
spec 4402 17 4408
subst 4389 4390 4381 4399 4409
= 4382 1501
= 329 1
+ 17 51
+ 1 112
= 113 4414
spec 15 17 1741
spec 4415 51 4416
+ 112 51
= 1 4418
= 4418 1
s 4128
s 4129
= 4422 193
refl 4421
law 4424
subst 4423 4128 17 4132 4425
addS 17 0
law 4427
subst 4420 4421 168 4426 4428
refl 4413
law 4430
subst 4419 4413 168 4429 4431
subst 4412 4413 4385 4417 4432
refl 4376
law 4434
subst 4411 168 4385 4433 4435
subst 4384 4386 4381 4410 4436
subst 4383 4376 4381 4437 4435
+ 4380 51
+ 112 252
+ 4440 51
= 4441 1
+ 51 127
+ 17 4443
+ 112 304
+ 51 113
= 4445 4446
+ 127 8
+ 5 128
= 4448 4449
all 4450
spec 34 17 1741
spec 4451 51 4452
spec 4447 127 4453
+ 127 51
+ 17 4455
+ 252 51
+ 112 4457
= 4458 113
spec 4394 51 4395
refl 4456
law 4461
subst 4459 4455 4443 4460 4462
+ 4440 1
+ 112 1501
= 4464 4465
+ 127 5
+ 4467 1
= 4468 4448
all 4469
spec 23 17 1741
spec 4470 127 4471
spec 4466 51 4472
subst 4442 4456 4444 4463 4473
subst 4442 4444 4381 4454 4474
s 4380
= 1 4441
+ 4380 0
s 4478
+ 4440 0
s 4480
= 4481 193
add0 4380
law 4483
refl 4479
law 4485
subst 4482 4478 4380 4484 4486
addS 4380 0
law 4488
subst 4442 4479 4476 4487 4489
refl 4439
law 4491
subst 4477 4439 4476 4490 4492
= 4378 193
refl 4375
law 4495
subst 4494 133 4380 4396 4496
subst 4379 4476 4439 4493 4497
subst 4379 4439 4381 4475 4498
subst 4379 4381 4376 4438 4499
+ 511 309
= 169 4501
imp 4502 89
all 4503
imp 4504 89
imp 4505 1525
all 4506
all 4507
+ 309 252
s 4509
* 4510 5
s 4511
= 3516 4512
imp 4513 89
all 4514
imp 4515 89
* 1 4512
+ 4517 3514
= 17 4518
imp 4519 89
all 4520
imp 4521 89
imp 4522 89
imp 4516 4523
imp 4524 89
imp 4525 89
imp 4508 4526
imp 4527 89
imp 4528 89
imp 232 4529
imp 4530 89
imp 4531 89
all 4532
imp 4533 89
imp 4534 89
all 4535
imp 4536 89
+ 1509 400
= 169 4538
imp 4539 89
all 4540
imp 4541 89
imp 4542 1991
all 4543
all 4544
s 1395
* 4546 5
s 4547
= 330 4548
imp 4549 89
all 4550
imp 4551 89
* 1 4548
+ 4553 112
= 17 4554
imp 4555 89
all 4556
imp 4557 89
imp 4558 89
imp 4552 4559
imp 4560 89
imp 4561 89
imp 4545 4562
imp 4563 89
imp 4564 89
imp 232 4565
imp 4566 89
imp 4567 89
all 4568
imp 4569 89
imp 4570 89
all 4571
imp 4572 89
s 4538
= 169 4574
imp 4575 89
all 4576
imp 4577 89
imp 4578 1991
all 4579
all 4580
s 4546
* 4582 5
s 4583
= 3184 4584
imp 4585 89
all 4586
imp 4587 89
* 1 4584
+ 4589 3182
= 17 4590
imp 4591 89
all 4592
imp 4593 89
imp 4594 89
imp 4588 4595
imp 4596 89
imp 4597 89
imp 4581 4598
imp 4599 89
imp 4600 89
imp 232 4601
imp 4602 89
imp 4603 89
all 4604
imp 4605 89
imp 4606 89
all 4607
imp 4608 89
imp 4573 4609
spec 3241 133 3242
spec 4610 882 4611
= 3672 4548
imp 4613 89
all 4614
imp 4615 89
+ 4553 3670
= 17 4617
imp 4618 89
all 4619
imp 4620 89
imp 4621 89
imp 4616 4622
imp 4623 89
imp 4624 89
imp 4545 4625
imp 4626 89
imp 4627 89
imp 232 4628
imp 4629 89
imp 4630 89
all 4631
imp 4632 89
imp 4633 89
all 4634
imp 4635 89
imp 2112 4636
spec 4637 1 1741
mp 2082 4638 1741
mp 4537 4612 4639
subst 4374 4375 4376 4500 4640
subst 4294 4295 148 4344 4641
intro 4642
mp 4141 1741 1741
intro 4644
intro 4645
mp 4143 1741 4646
intro 4647
dne 4648
mp 4141 4643 4649
intro 4650
mp 2082 1741 1741
intro 4652
intro 4653
mp 4143 1741 4654
intro 4655
dne 4656
mp 2082 4651 4657
intro 4658
mp 4144 4659 1741
mp 4258 1741 4660
intro 4661
gen 4662
mp 4146 4218 4663
intro 4664
dne 4665
intro 4666
gen 4667
intro 4668
gen 4669
mp 3980 4140 4670
intro 4671
gen 4672
gen 4673
gen 4674
mp 1441 3925 4675
intro 4676
imp 4150 416
all 4678
all 4679
= 563 4156
imp 4681 89
all 4682
imp 4683 89
+ 4161 127
= 17 4685
imp 4686 89
all 4687
imp 4688 89
imp 4689 89
imp 4684 4690
imp 4691 89
imp 4692 89
imp 4680 4693
imp 4694 89
imp 4695 89
imp 232 4696
imp 4697 89
imp 4698 89
all 4699
imp 4700 89
imp 4701 89
all 4702
imp 4703 89
imp 4680 4170
imp 4705 89
imp 4706 89
imp 232 4707
imp 4708 89
imp 4709 89
all 4710
imp 4711 89
imp 4712 89
all 4713
imp 4714 89
imp 4715 104
imp 4704 4716
all 4717
all 4718
imp 1378 4719
all 4720
= 563 219
imp 4722 89
all 4723
imp 4724 89
+ 224 127
= 17 4726
imp 4727 89
all 4728
imp 4729 89
imp 4730 89
imp 4725 4731
imp 4732 89
imp 4733 89
imp 328 4734
imp 4735 89
imp 4736 89
imp 232 4737
imp 4738 89
imp 4739 89
all 4740
imp 4741 89
imp 4742 89
all 4743
imp 4744 89
imp 354 104
imp 4745 4746
all 4747
all 4748
ind 1378
imp 3994 721
spec 723 17 1741
spec 4751 1 4752
mp 354 4753 1741
subst 2666 1 51 4754 2736
spec 4751 5 4752
mp 4745 4756 1741
subst 1745 51 1 4755 4757
intro 4758
intro 4759
gen 4760
gen 4761
mp 4749 4750 4762
imp 1448 1541
imp 4764 89
imp 4765 89
imp 232 4766
imp 4767 89
imp 4768 89
all 4769
imp 4770 89
imp 4771 89
all 4772
imp 4773 89
= 17 4319
imp 4775 89
imp 4774 4776
imp 4777 89
imp 4778 89
all 4779
imp 2929 527
all 4781
all 4782
= 330 2938
imp 4784 89
all 4785
imp 4786 89
+ 2943 112
= 17 4788
imp 4789 89
all 4790
imp 4791 89
imp 4792 89
imp 4787 4793
imp 4794 89
imp 4795 89
imp 4783 4796
imp 4797 89
imp 4798 89
imp 232 4799
imp 4800 89
imp 4801 89
all 4802
imp 4803 89
imp 4804 89
all 4805
imp 4806 89
imp 3315 2203
imp 4808 89
imp 4809 89
imp 232 4810
imp 4811 89
imp 4812 89
all 4813
imp 4814 89
imp 4815 89
all 4816
imp 4817 89
imp 4818 4142
imp 4819 89
imp 4820 89
all 4821
imp 4822 89
imp 4807 4823
imp 752 1525
all 4825
all 4826
imp 4827 772
imp 4828 89
imp 4829 89
imp 232 4830
imp 4831 89
imp 4832 89
all 4833
imp 4834 89
imp 4835 89
all 4836
imp 4837 89
imp 510 1991
all 4839
all 4840
imp 4841 547
imp 4842 89
imp 4843 89
imp 232 4844
imp 4845 89
imp 4846 89
all 4847
imp 4848 89
imp 4849 89
all 4850
imp 4851 89
imp 4852 4184
imp 4853 89
imp 4854 89
all 4855
imp 4856 89
imp 4838 4857
all 4858
spec 808 112 1741
spec 4859 17 4860
spec 4824 5 4861
mp 4704 4862 1741
= 17 2910
imp 4864 89
imp 4818 4865
imp 4866 89
imp 4867 89
all 4868
= 563 2938
imp 4870 89
all 4871
imp 4872 89
+ 2943 127
= 17 4874
imp 4875 89
all 4876
imp 4877 89
imp 4878 89
imp 4873 4879
imp 4880 89
imp 4881 89
imp 4783 4882
imp 4883 89
imp 4884 89
imp 232 4885
imp 4886 89
imp 4887 89
all 4888
imp 4889 89
imp 4890 89
all 4891
imp 4892 89
imp 2972 1525
all 4894
all 4895
= 330 2981
imp 4897 89
all 4898
imp 4899 89
+ 2986 112
= 17 4901
imp 4902 89
all 4903
imp 4904 89
imp 4905 89
imp 4900 4906
imp 4907 89
imp 4908 89
imp 4896 4909
imp 4910 89
imp 4911 89
imp 232 4912
imp 4913 89
imp 4914 89
all 4915
imp 4916 89
imp 4917 89
all 4918
imp 4919 89
imp 3349 2560
imp 4921 89
imp 4922 89
imp 232 4923
imp 4924 89
imp 4925 89
all 4926
imp 4927 89
imp 4928 89
all 4929
imp 4930 89
imp 4931 4184
imp 4932 89
imp 4933 89
all 4934
imp 4935 89
imp 4920 4936
spec 4214 112 4215
spec 4937 5 4938
mp 4893 4939 1741
= 112 17
= 127 1
* 17 395
= 4943 1
= 1 112
mp 4864 1741 1741
intro 4946
intro 4947
mp 4866 1741 4948
intro 4949
dne 4950
refl 17
law 4952
subst 4945 17 2910 4951 4953
= 4943 4182
= 563 2189
imp 4956 89
all 4957
imp 4958 89
+ 2194 127
= 17 4960
imp 4961 89
all 4962
imp 4963 89
imp 4964 89
imp 4959 4965
imp 4966 89
imp 4967 89
imp 3315 4968
imp 4969 89
imp 4970 89
imp 232 4971
imp 4972 89
imp 4973 89
all 4974
imp 4975 89
imp 4976 89
all 4977
imp 4978 89
= 1557 2546
imp 4980 89
all 4981
imp 4982 89
+ 2551 252
= 17 4984
imp 4985 89
all 4986
imp 4987 89
imp 4988 89
imp 4983 4989
imp 4990 89
imp 4991 89
imp 3349 4992
imp 4993 89
imp 4994 89
imp 232 4995
imp 4996 89
imp 4997 89
all 4998
imp 4999 89
imp 5000 89
all 5001
imp 5002 89
imp 4931 1745
imp 5003 5004
imp 3779 104
imp 3415 5006
all 5007
spec 5008 5 1741
spec 5005 1 5009
= 112 253
imp 5011 89
imp 4979 5012
mp 4979 1741 1741
intro 5014
intro 5015
mp 5013 1741 5016
intro 5017
dne 5018
mp 4979 5010 5019
mp 4818 1741 1741
intro 5021
intro 5022
mp 4866 1741 5023
intro 5024
dne 5025
mp 4818 5020 5026
refl 253
law 5028
subst 4955 5 1 5027 5029
subst 4944 2910 17 4954 5030
mp 5011 1741 1741
intro 5032
intro 5033
mp 5013 1741 5034
intro 5035
dne 5036
subst 4942 253 17 5031 5037
mp 4941 1741 5038
intro 5039
gen 5040
mp 4869 4940 5041
intro 5042
dne 5043
mp 37 1741 5044
intro 5045
gen 5046
mp 4780 4863 5047
intro 5048
dne 5049
intro 5050
intro 5051
gen 5052
gen 5053
intro 5054
gen 5055
mp 4721 4763 5056
gen 5057
mp 1380 4677 5058
intro 5059
imp 783 89
all 5061
imp 5062 89
imp 1348 5063
all 5064
imp 720 89
all 5066
imp 5067 89
ind 1348
spec 5066 51 1741
spec 287 1 1741
mp 287 5070 5071
intro 5072
mp 5068 5069 5073
imp 4715 89
all 5075
imp 5076 89
* 1 17
spec 5075 5078 1741
* 112 395
s 5080
+ 5081 1
= 5082 4156
imp 5083 89
all 5084
imp 5085 89
+ 4161 5080
= 17 5087
imp 5088 89
all 5089
imp 5090 89
imp 5091 89
imp 5086 5092
imp 5093 89
imp 5094 89
imp 4680 5095
imp 5096 89
imp 5097 89
imp 232 5098
imp 5099 89
imp 5100 89
all 5101
imp 5102 89
imp 5103 89
all 5104
imp 5105 89
imp 797 5106
* 112 309
s 5108
+ 5109 1
= 5110 758
imp 5111 89
all 5112
imp 5113 89
+ 763 5108
= 17 5115
imp 5116 89
all 5117
imp 5118 89
imp 5119 89
imp 5114 5120
imp 5121 89
imp 5122 89
imp 3928 5123
imp 5124 89
imp 5125 89
imp 232 5126
imp 5127 89
imp 5128 89
all 5129
imp 5130 89
imp 5131 89
all 5132
imp 5133 89
imp 1394 5134
all 5135
spec 1248 17 1741
spec 5136 5 5137
spec 5107 1 5138
mp 831 5139 1741
mp 1245 5079 5140
intro 5141
mp 5077 1741 5142
intro 5143
gen 5144
mp 1347 1741 5145
intro 5146
dne 5147
intro 5148
gen 5149
mp 5065 5074 5150
gen 5151
mp 1350 5060 5152
intro 5153
+ 148 1
= 5155 17
imp 5156 89
all 5157
imp 5158 89
= 113 148
imp 5160 89
all 5161
imp 5162 89
= 128 146
imp 5164 89
all 5165
imp 5166 89
= 147 5
imp 5168 89
all 5169
imp 5170 89
imp 5171 1117
imp 5167 5172
= 1501 17
imp 5174 89
all 5175
imp 5176 89
imp 108 2653
imp 5177 5178
all 5179
spec 125 17 1741
spec 5180 70 5181
spec 5173 5 5182
= 128 3568
imp 5184 89
all 5185
imp 5186 89
imp 308 5187
spec 903 17 1741
spec 5188 1 5189
spec 2637 1 2638
spec 97 1 1741
mp 97 5191 5192
subst 191 0 1 1741 2643
mp 191 1741 5194
intro 5195
mp 1900 5193 5196
mp 308 5190 5197
mp 5163 5183 5198
= 148 1
imp 5200 5171
spec 110 70 1741
spec 5201 5 5202
mp 1338 5203 1741
mp 5159 5199 5204
intro 5205
* 17 0
mul0 17
law 5208
= 148 882
refl 70
law 5211
subst 5210 1 0 1741 5212
subst 5200 5207 0 5209 5213
= 1 148
subst 5215 70 5 1741 5212
subst 1745 70 0 5214 5216
mp 393 1741 5217
intro 5218
mp 192 5206 5219
mp 117 1741 5220
intro 5221
gen 5222
mp 1340 1741 5223
intro 5224
dne 5225
intro 5226
intro 5227
gen 5228
gen 5229
mp 1345 5154 5230
intro 5231
imp 296 89
spec 198 1 1741
mp 192 5234 1741
imp 1642 89
all 5236
imp 5237 89
= 330 691
imp 5239 89
all 5240
imp 5241 89
imp 5242 89
imp 451 5243
imp 5244 89
imp 5245 89
imp 1948 5246
imp 5247 89
imp 5248 89
all 5249
imp 5250 89
imp 387 5251
imp 1500 5252
imp 5253 89
imp 394 5254
imp 5255 89
imp 5256 89
imp 1933 5257
imp 5258 89
imp 5259 89
all 5260
imp 5261 89
subst 4301 5 193 1741 4303
= 1265 691
imp 5264 89
all 5265
imp 5266 89
imp 5267 89
imp 1263 5268
imp 5269 89
imp 5270 89
imp 1948 5271
imp 5272 89
imp 5273 89
all 5274
imp 5275 89
imp 1259 5276
imp 1500 5277
imp 5278 89
imp 1255 5279
imp 5280 89
imp 5281 89
imp 1933 5282
imp 5283 89
imp 5284 89
all 5285
imp 5286 89
spec 1291 17 1741
imp 391 89
imp 1117 89
= 7 127
imp 5291 89
all 5292
imp 5293 89
imp 5290 5294
spec 486 17 1741
spec 5295 51 5296
mp 5289 5297 1741
mp 383 5288 5298
spec 5287 1 5299
subst 5262 193 5 5263 5300
mp 5238 1741 5301
intro 5302
gen 5303
mp 196 5235 5304
intro 5305
dne 5306
mp 1335 1741 5307
intro 5308
spec 1333 0 1741
imp 391 297
imp 3994 863
imp 5312 89
imp 5313 89
all 5314
imp 5315 89
imp 308 5316
imp 383 5317
imp 5318 89
imp 299 5319
imp 5320 89
imp 5321 89
imp 5311 5322
imp 5323 89
spec 1328 5 1741
subst 5324 0 1 3471 5325
mp 376 5310 5326
intro 5327
mp 1335 1741 5328
intro 5329
mp 192 5309 5330
intro 5331
dne 5332
mp 1335 1741 5333
intro 5334
imp 391 5324
spec 1331 5 1741
spec 5336 1 5337
mp 296 5338 1741
mp 376 5310 5339
intro 5340
mp 1335 1741 5341
intro 5342
mp 5233 5335 5343
intro 5344
dne 5345
gen 5346
gen 5347
mp 1337 5232 5348
intro 5349
intro 2643
mp 298 1741 5351
mp 299 1741 5351
spec 181 51 1741
imp 121 1253
imp 383 5355
imp 108 1253
imp 303 5357
all 5358
spec 125 216 1741
spec 5359 5 5360
spec 5356 51 5361
mp 303 5362 1741
mp 296 5363 1741
mp 1652 5354 5364
intro 5365
dne 5366
intro 5367
intro 5368
mp 370 5353 5369
intro 5370
mp 373 5352 5371
intro 5372
intro 5373
gen 5374
gen 5375
mp 1332 5350 5376
intro 5377
mp 1297 1741 5351
mp 1298 1741 5351
spec 181 0 1741
= 2 0
imp 5382 89
all 5383
imp 5384 89
imp 97 308
imp 1302 5386
spec 3173 0 3174
spec 5387 0 5388
mp 1302 5389 1741
spec 92 0 1741
mp 5385 5390 5391
mp 1302 5381 5392
intro 5393
dne 5394
intro 5395
intro 5396
mp 1322 5380 5397
intro 5398
mp 1325 5379 5399
intro 5400
gen 5401
mp 1329 5378 5402
intro 5403
s 6
= 5405 0
imp 5406 191
= 304 256
imp 5408 89
all 5409
imp 5410 89
= 8 1264
imp 5412 89
all 5413
imp 5414 89
s 1264
+ 5416 1
= 5417 452
imp 5418 89
all 5419
imp 5420 89
imp 5421 89
imp 5415 5422
imp 5423 89
imp 5424 89
imp 447 5425
imp 5426 89
imp 5427 89
all 5428
imp 5429 89
imp 5411 5430
imp 383 5431
imp 5432 89
imp 5407 5433
imp 5434 89
imp 5435 89
imp 392 5436
imp 5437 89
imp 5438 89
all 5439
imp 5440 89
imp 1289 5441
all 5442
= 217 355
imp 5444 89
all 5445
imp 5446 89
imp 5447 89
imp 1296 5448
imp 5449 89
imp 5450 89
imp 831 5451
imp 5452 89
imp 5453 89
all 5454
imp 5455 89
imp 1663 5456
imp 303 5457
imp 5458 89
imp 1655 5459
imp 5460 89
imp 5461 89
imp 1597 5462
imp 5463 89
imp 5464 89
all 5465
imp 5466 89
ind 1289
= 217 1307
imp 5469 89
all 5470
imp 5471 89
imp 5472 89
imp 1296 5473
imp 5474 89
imp 5475 89
imp 720 5476
imp 5477 89
imp 5478 89
all 5479
imp 5480 89
imp 1663 5481
imp 1253 5482
imp 5483 89
imp 1748 5484
imp 5485 89
imp 5486 89
imp 1297 5487
imp 5488 89
spec 5465 0 1741
spec 378 1 1741
spec 377 51 5491
mp 1253 5492 1741
mp 5489 5490 5493
intro 5494
mp 5467 5468 5495
= 256 0
imp 5497 191
= 304 1264
imp 5499 89
all 5500
imp 5501 89
= 8 756
imp 5503 89
all 5504
imp 5505 89
s 756
+ 5507 1
= 5508 253
imp 5509 89
all 5510
imp 5511 89
imp 5512 89
imp 5506 5513
imp 5514 89
imp 5515 89
imp 1394 5516
imp 5517 89
imp 5518 89
all 5519
imp 5520 89
imp 5502 5521
imp 495 5522
imp 5523 89
imp 5498 5524
imp 5525 89
imp 5526 89
imp 1628 5527
imp 5528 89
imp 5529 89
all 5530
imp 5531 89
= 304 329
imp 5533 89
all 5534
imp 5535 89
= 168 0
imp 5537 191
= 8 420
imp 5539 89
all 5540
imp 5541 89
+ 756 1
= 5543 253
imp 5544 89
all 5545
imp 5546 89
imp 5547 89
imp 5542 5548
imp 5549 89
imp 5550 89
imp 1394 5551
imp 5552 89
imp 5553 89
all 5554
imp 5555 89
imp 5536 5556
imp 495 5557
imp 5558 89
imp 5538 5559
imp 5560 89
imp 5561 89
imp 1628 5562
imp 5563 89
imp 5564 5556
imp 5536 5565
imp 495 5566
imp 5259 5251
imp 387 5568
imp 1500 5569
all 5570
spec 478 17 1741
spec 5571 6 5572
spec 5567 1 5573
mp 383 5574 1741
spec 483 5 1741
mp 1259 5575 5576
mp 1286 5577 1741
= 1264 0
imp 5579 191
= 304 756
imp 5581 89
all 5582
imp 5583 89
= 8 4154
imp 5585 89
all 5586
imp 5587 89
s 4154
+ 5589 1
= 5590 691
imp 5591 89
all 5592
imp 5593 89
imp 5594 89
imp 5588 5595
imp 5596 89
imp 5597 89
imp 1948 5598
imp 5599 89
imp 5600 89
all 5601
imp 5602 89
imp 5584 5603
imp 1500 5604
imp 5605 89
imp 5580 5606
imp 5607 89
imp 5608 89
imp 1933 5609
imp 5610 89
imp 5611 89
all 5612
imp 5613 89
imp 503 1254
imp 5497 1254
imp 4150 527
all 5617
all 5618
imp 5619 4170
imp 5620 89
imp 5621 89
imp 232 5622
imp 5623 89
imp 5624 89
all 5625
imp 5626 89
imp 5627 89
all 5628
imp 5629 89
imp 5630 5516
imp 5631 89
imp 5632 89
all 5633
imp 5634 89
imp 5502 5635
imp 495 5636
imp 5637 89
imp 5616 5638
imp 5639 89
imp 5640 89
imp 5615 5641
imp 5642 89
spec 5612 6 1741
imp 1505 5537
imp 191 5537
imp 2932 4796
imp 5647 89
imp 5648 89
imp 232 5649
imp 5650 89
imp 5651 89
all 5652
imp 5653 89
imp 5654 89
all 5655
imp 5656 89
imp 5657 2719
imp 5658 89
imp 5659 89
all 5660
imp 5661 89
imp 308 5662
imp 1500 5663
imp 5664 89
imp 5646 5665
imp 5666 89
imp 5667 89
imp 5645 5668
imp 5669 89
+ 452 1
= 5671 1264
imp 5672 89
all 5673
imp 5674 89
* 17 252
+ 5676 1
= 5677 5
imp 5678 89
all 5679
imp 5680 89
= 8 5676
imp 5682 89
all 5683
imp 5684 89
= 452 1
imp 5685 5686
imp 5681 5687
spec 214 798 1741
spec 5688 256 5689
= 5508 5
imp 5691 89
all 5692
imp 5693 89
imp 5694 89
imp 5695 5506
spec 490 256 1741
spec 5696 798 5697
mp 5422 5698 1741
mp 5675 5690 5699
mp 1269 5700 1741
imp 752 416
all 5702
all 5703
= 5082 758
imp 5705 89
all 5706
imp 5707 89
+ 763 5080
= 17 5709
imp 5710 89
all 5711
imp 5712 89
imp 5713 89
imp 5708 5714
imp 5715 89
imp 5716 89
imp 5704 5717
imp 5718 89
imp 5719 89
imp 232 5720
imp 5721 89
imp 5722 89
all 5723
imp 5724 89
imp 5725 89
all 5726
imp 5727 89
imp 5630 5670
imp 1500 5729
imp 1973 393
= 169 310
imp 5732 89
all 5733
imp 5734 89
imp 5735 89
imp 204 5736
imp 5737 89
imp 5738 89
imp 4852 5739
imp 5740 89
imp 5741 89
all 5742
imp 5743 89
imp 308 5744
imp 1968 5745
imp 5746 89
imp 855 5747
imp 5748 89
imp 5749 89
imp 5731 5750
imp 5751 89
imp 1948 5752
imp 1968 5753
all 5754
spec 880 112 1741
spec 5755 6 5756
spec 5730 798 5757
mp 495 5758 1741
= 5110 4156
imp 5760 89
all 5761
imp 5762 89
+ 4161 5108
= 17 5764
imp 5765 89
all 5766
imp 5767 89
imp 5768 89
imp 5763 5769
imp 5770 89
imp 5771 89
imp 5619 5772
imp 5773 89
imp 5774 89
imp 232 5775
imp 5776 89
imp 5777 89
all 5778
imp 5779 89
imp 5780 89
all 5781
imp 5782 89
imp 558 5783
= 2935 758
imp 5785 89
all 5786
imp 5787 89
+ 763 2933
= 17 5789
imp 5790 89
all 5791
imp 5792 89
imp 5793 89
imp 5788 5794
imp 5795 89
imp 5796 89
imp 4827 5797
imp 5798 89
imp 5799 89
imp 232 5800
imp 5801 89
imp 5802 89
all 5803
imp 5804 89
imp 5805 89
all 5806
imp 5807 89
imp 1948 5808
all 5809
spec 1248 112 1741
spec 5810 5 5811
spec 5784 1 5812
mp 447 5813 1741
mp 5728 5759 5814
subst 5670 798 256 5701 5815
mp 5643 5644 5816
intro 5817
mp 5614 1741 5818
intro 5819
imp 5497 393
imp 558 5516
imp 5822 89
imp 5823 89
all 5824
imp 5825 89
imp 5502 5826
imp 495 5827
imp 5828 89
imp 5821 5829
imp 5830 89
imp 5831 89
imp 504 5832
imp 5833 89
spec 5612 5 1741
imp 5579 505
imp 1552 5598
imp 5837 89
imp 5838 89
all 5839
imp 5840 89
imp 5584 5841
imp 1500 5842
imp 5843 89
imp 5836 5844
imp 5845 89
imp 5846 89
imp 1506 5847
imp 5848 89
imp 5512 5849
imp 5506 5850
imp 558 5851
imp 5584 5852
imp 1500 5853
= 304 4154
imp 5855 89
all 5856
imp 5857 89
= 756 0
imp 5859 393
= 8 2936
imp 5861 89
all 5862
imp 5863 89
s 2936
+ 5865 1
= 5866 310
imp 5867 89
all 5868
imp 5869 89
imp 5870 89
imp 5864 5871
imp 5872 89
imp 5873 89
imp 4852 5874
imp 5875 89
imp 5876 89
all 5877
imp 5878 89
imp 5858 5879
imp 1968 5880
imp 5881 89
imp 5860 5882
imp 5883 89
imp 5884 89
imp 5731 5885
imp 5886 89
imp 5594 5887
imp 5588 5888
imp 1948 5889
imp 5858 5890
imp 1968 5891
all 5892
imp 2159 393
= 563 401
imp 5895 89
all 5896
imp 5897 89
imp 5898 89
imp 562 5899
imp 5900 89
imp 5901 89
imp 3429 5902
imp 5903 89
imp 5904 89
all 5905
imp 5906 89
imp 499 5907
imp 2150 5908
imp 5909 89
imp 506 5910
imp 5911 89
imp 5912 89
imp 5894 5913
imp 5914 89
imp 2009 5915
imp 451 5916
imp 2005 5917
imp 499 5918
imp 2150 5919
all 5920
all 5921
spec 592 112 1741
spec 5922 256 5923
spec 5893 5 5924
spec 5854 1 5925
mp 495 5926 1741
spec 483 168 1741
mp 5502 5927 5928
mp 447 5929 1741
= 330 1264
imp 5931 89
all 5932
imp 5933 89
= 25 420
imp 5935 89
all 5936
imp 5937 89
imp 1586 108
imp 5938 5939
spec 125 1 1741
spec 124 168 5941
spec 5940 256 5942
mp 1263 5943 1741
spec 102 168 1741
mp 5934 5944 5945
mp 5415 5930 5946
mp 5421 5947 1741
mp 5834 5835 5948
intro 5949
mp 5614 1741 5950
intro 5951
mp 5422 5820 5952
intro 5953
dne 5954
intro 5955
mp 1269 1741 1741
intro 5957
intro 5958
mp 1271 1741 5959
intro 5960
dne 5961
mp 1269 5956 5962
intro 5963
mp 1263 1741 1741
intro 5965
intro 5966
mp 1271 1741 5967
intro 5968
dne 5969
mp 1263 5964 5970
intro 5971
mp 1272 1741 1741
intro 5973
intro 5974
mp 1274 1741 5975
intro 5976
dne 5977
mp 1272 5972 5978
intro 5979
mp 447 1741 1741
intro 5981
intro 5982
mp 1274 1741 5983
intro 5984
dne 5985
mp 447 5980 5986
intro 5987
mp 1275 5988 1741
mp 5614 1741 5989
intro 5990
gen 5991
mp 1277 5578 5992
intro 5993
dne 5994
mp 5532 1741 5995
intro 5996
gen 5997
mp 1288 1741 5998
intro 5999
dne 6000
intro 6001
gen 6002
mp 5443 5496 6003
intro 6004
gen 6005
mp 1292 5404 6006
intro 6007
* 127 395
s 6009
+ 6010 1
= 6011 4156
imp 6012 89
all 6013
imp 6014 89
+ 4161 6009
= 17 6016
imp 6017 89
all 6018
imp 6019 89
imp 6020 89
imp 6015 6021
imp 6022 89
imp 6023 89
imp 4680 6024
imp 6025 89
imp 6026 89
imp 232 6027
imp 6028 89
imp 6029 89
all 6030
imp 6031 89
imp 6032 89
all 6033
imp 6034 89
* 252 309
s 6036
+ 6037 1
= 6038 2938
imp 6039 89
all 6040
imp 6041 89
+ 2943 6036
= 17 6043
imp 6044 89
all 6045
imp 6046 89
imp 6047 89
imp 6042 6048
imp 6049 89
imp 6050 89
imp 4783 6051
imp 6052 89
imp 6053 89
imp 232 6054
imp 6055 89
imp 6056 89
all 6057
imp 6058 89
imp 6059 89
all 6060
imp 6061 89
= 7 958
imp 6063 89
all 6064
imp 6065 89
* 1 958
+ 6067 5
= 395 6068
imp 6069 89
all 6070
imp 6071 89
imp 6072 89
imp 6066 6073
imp 6074 89
imp 6075 251
imp 2929 6076
all 6077
all 6078
imp 6079 89
imp 6050 6080
imp 6081 89
imp 6082 89
all 6083
imp 6084 89
imp 6085 89
all 6086
imp 1084 251
imp 2972 6088
all 6089
all 6090
imp 6091 89
imp 4908 6092
imp 6093 89
imp 6094 89
all 6095
imp 6096 89
imp 6097 89
all 6098
imp 6099 89
* 17 127
= 511 1154
imp 6102 89
all 6103
imp 6104 89
imp 6105 89
imp 1152 6106
imp 6107 89
imp 6108 251
imp 399 6109
all 6110
all 6111
imp 6112 89
imp 435 6113
imp 6114 89
imp 6115 89
all 6116
imp 6117 89
imp 6118 89
all 6119
imp 6120 89
all 6121
all 6122
spec 1177 5 1741
spec 6123 1 6124
spec 1175 329 6125
spec 6100 6101 6126
* 395 400
s 6128
+ 6129 1
= 6130 2981
imp 6131 89
all 6132
imp 6133 89
+ 2986 6128
= 17 6135
imp 6136 89
all 6137
imp 6138 89
imp 6139 89
imp 6134 6140
imp 6141 89
imp 6142 89
imp 4896 6143
imp 6144 89
imp 6145 89
imp 232 6146
imp 6147 89
imp 6148 89
all 6149
imp 6150 89
imp 6151 89
all 6152
imp 6153 89
imp 3023 1991
all 6155
all 6156
* 309 511
s 6158
+ 6159 1
= 6160 3029
imp 6161 89
all 6162
imp 6163 89
+ 3034 6158
= 17 6165
imp 6166 89
all 6167
imp 6168 89
imp 6169 89
imp 6164 6170
imp 6171 89
imp 6172 89
imp 6157 6173
imp 6174 89
imp 6175 89
imp 232 6176
imp 6177 89
imp 6178 89
all 6179
imp 6180 89
imp 6181 89
all 6182
imp 6183 89
= 112 225
imp 6185 89
all 6186
imp 6187 89
imp 6188 89
imp 223 6189
imp 6190 89
= 252 244
imp 6192 89
all 6193
imp 6194 89
imp 6195 89
imp 242 6196
imp 6197 89
= 252 1517
imp 6199 89
all 6200
imp 6201 89
imp 6202 89
imp 1516 6203
imp 6204 89
imp 6198 6205
imp 2972 6206
all 6207
all 6208
= 112 6135
imp 6210 89
all 6211
imp 6212 89
imp 6213 89
imp 6134 6214
imp 6215 89
imp 6216 89
imp 6209 6217
imp 6218 89
imp 6219 89
imp 6191 6220
imp 6221 89
imp 6222 89
all 6223
imp 6224 89
spec 6182 5 1741
spec 6223 1 1741
* 51 112
s 6228
= 217 6229
imp 6230 89
all 6231
imp 6232 89
* 1 6229
+ 6234 51
= 127 6235
imp 6236 89
all 6237
imp 6238 89
imp 6239 89
imp 6233 6240
imp 6241 89
= 304 748
imp 6243 89
all 6244
imp 6245 89
= 304 2187
imp 6247 89
all 6248
imp 6249 89
* 51 127
s 6251
= 7 6252
imp 6253 89
all 6254
imp 6255 89
* 1 6252
+ 6257 5
= 252 6258
imp 6259 89
all 6260
imp 6261 89
imp 6262 89
imp 6256 6263
imp 6264 89
* 51 17
s 6266
= 7 6267
imp 6268 89
all 6269
imp 6270 89
* 1 6267
+ 6272 5
= 112 6273
imp 6274 89
all 6275
imp 6276 89
imp 6277 89
imp 6271 6278
imp 6279 89
imp 6265 6280
imp 6250 6281
spec 6078 0 1741
spec 6282 51 6283
spec 483 252 1741
mp 6246 6284 6285
mp 6242 6286 1741
mp 232 1741 6287
= 5 309
imp 6289 89
* 256 252
s 6291
= 514 6292
imp 6293 89
all 6294
imp 6295 89
* 1 6292
+ 6297 512
= 395 6298
imp 6299 89
all 6300
imp 6301 89
imp 6302 89
imp 6296 6303
imp 6304 89
+ 256 1
= 6306 2302
imp 6307 89
all 6308
imp 6309 89
= 1265 2968
imp 6311 89
all 6312
imp 6313 89
* 1264 395
s 6315
= 7 6316
imp 6317 89
all 6318
imp 6319 89
* 1 6316
+ 6321 5
= 309 6322
imp 6323 89
all 6324
imp 6325 89
imp 6326 89
imp 6320 6327
imp 6328 89
* 1264 127
s 6330
= 7 6331
imp 6332 89
all 6333
imp 6334 89
* 1 6331
+ 6336 5
= 252 6337
imp 6338 89
all 6339
imp 6340 89
imp 6341 89
imp 6335 6342
imp 6343 89
imp 6329 6344
imp 6314 6345
* 1 400
imp 1161 6075
imp 3023 6348
all 6349
spec 6350 6 1741
spec 6346 6347 6351
= 1265 6
imp 6353 89
all 6354
imp 6355 89
imp 2493 6356
spec 175 6 1741
spec 6357 309 6358
mp 1445 6359 1741
mp 6310 6352 6360
= 330 511
imp 6362 89
all 6363
imp 6364 89
* 329 395
s 6366
= 7 6367
imp 6368 89
all 6369
imp 6370 89
* 1 6367
+ 6372 5
= 309 6373
imp 6374 89
all 6375
imp 6376 89
imp 6377 89
imp 6371 6378
imp 6379 89
= 1512 6316
imp 6381 89
all 6382
imp 6383 89
+ 6321 1510
= 309 6385
imp 6386 89
all 6387
imp 6388 89
imp 6389 89
imp 6384 6390
imp 6391 89
imp 6380 6392
imp 6365 6393
* 256 309
s 6395
= 1978 6396
imp 6397 89
all 6398
imp 6399 89
* 1 6396
+ 6401 1976
= 400 6402
imp 6403 89
all 6404
imp 6405 89
imp 6406 89
imp 6400 6407
imp 6408 89
imp 1161 6409
imp 2541 6410
all 6411
spec 6412 5 1741
spec 6394 1 6413
mp 1445 6414 1741
all 6350
imp 3072 1194
all 6417
all 6418
= 330 2968
imp 6420 89
all 6421
imp 6422 89
imp 683 6380
imp 6423 6424
imp 6419 6425
s 2167
= 169 6427
imp 6428 89
all 6429
imp 6430 89
* 168 511
s 6432
= 7 6433
imp 6434 89
all 6435
imp 6436 89
* 1 6433
+ 6438 5
= 1509 6439
imp 6440 89
all 6441
imp 6442 89
imp 6443 89
imp 6437 6444
imp 6445 89
imp 6446 1161
imp 6431 6447
all 6448
all 6449
imp 6075 1161
imp 3023 6451
imp 6450 6452
all 6453
* 168 1509
s 6455
= 7 6456
imp 6457 89
all 6458
imp 6459 89
* 1 6456
+ 6461 5
= 1975 6462
imp 6463 89
all 6464
imp 6465 89
imp 6466 89
imp 6460 6467
imp 6468 89
imp 6469 1193
imp 1069 6470
all 6471
all 6472
imp 1084 1193
imp 1201 6474
imp 6473 6475
all 6476
all 6477
* 168 1975
s 6479
= 7 6480
imp 6481 89
all 6482
imp 6483 89
* 1 6480
+ 6485 5
= 2167 6486
imp 6487 89
all 6488
imp 6489 89
imp 6490 89
imp 6484 6491
imp 6492 89
= 1509 1077
imp 6494 89
all 6495
imp 6496 89
imp 6497 89
imp 1075 6498
imp 6499 89
imp 6493 6500
imp 1069 6501
all 6502
all 6503
= 400 1125
imp 6505 89
all 6506
imp 6507 89
imp 6508 89
imp 1123 6509
imp 6510 89
imp 6511 6446
imp 1201 6512
imp 6504 6513
all 6514
all 6515
all 6516
* 168 2167
s 6518
= 7 6519
imp 6520 89
all 6521
imp 6522 89
* 1 6519
+ 6524 5
= 2267 6525
imp 6526 89
all 6527
imp 6528 89
imp 6529 89
imp 6523 6530
imp 6531 89
imp 6532 1084
imp 1069 6533
all 6534
all 6535
imp 1208 6469
imp 1201 6537
imp 6536 6538
all 6539
all 6540
all 6541
all 6542
= 2360 1186
imp 6544 89
all 6545
imp 6546 89
imp 6547 89
imp 1184 6548
imp 6549 89
imp 6550 1084
imp 1069 6551
all 6552
all 6553
= 2167 1077
imp 6555 89
all 6556
imp 6557 89
imp 6558 89
imp 1075 6559
imp 6560 89
imp 1208 6561
imp 1201 6562
imp 6554 6563
all 6564
all 6565
all 6566
all 6567
all 6568
spec 1217 252 1741
spec 6569 127 6570
spec 6543 112 6571
spec 6517 17 6572
spec 6478 2187 6573
spec 6454 5 6574
spec 6426 1 6575
mp 6416 6576 1741
mp 2929 6577 1741
mp 251 6578 1741
mp 6075 6415 6579
mp 6305 6361 6580
intro 6581
= 25 400
imp 6583 89
all 6584
imp 6585 89
imp 1745 89
imp 6587 2493
imp 121 6588
spec 210 5 1741
spec 6589 309 6590
= 330 6
imp 6592 89
all 6593
imp 6594 89
imp 6595 121
spec 896 5 1741
spec 6596 309 6597
mp 2929 6598 1741
mp 6586 6591 6599
mp 6290 6600 1741
mp 1445 6582 6601
mp 526 1741 6602
intro 6603
* 17 1509
s 6605
+ 6606 1
* 5405 127
s 6608
= 6607 6609
imp 6610 89
all 6611
imp 6612 89
* 1 6609
+ 6614 6605
= 252 6615
imp 6616 89
all 6617
imp 6618 89
imp 6619 89
imp 6613 6620
imp 6621 89
subst 4301 5 309 1741 4303
* 3076 127
s 6624
= 1512 6625
imp 6626 89
all 6627
imp 6628 89
* 1 6625
+ 6630 1510
= 252 6631
imp 6632 89
all 6633
imp 6634 89
imp 6635 89
imp 6629 6636
imp 6637 89
* 2302 112
s 6639
= 7 6640
imp 6641 89
all 6642
imp 6643 89
* 1 6640
+ 6645 5
= 127 6646
imp 6647 89
all 6648
imp 6649 89
imp 6650 89
imp 6644 6651
imp 6652 89
= 2219 6640
imp 6654 89
all 6655
imp 6656 89
+ 6645 309
= 127 6658
imp 6659 89
all 6660
imp 6661 89
imp 6662 89
imp 6657 6663
imp 6664 89
* 2968 127
s 6666
= 2303 6667
imp 6668 89
all 6669
imp 6670 89
* 1 6667
+ 6672 400
= 252 6673
imp 6674 89
all 6675
imp 6676 89
imp 6677 89
imp 6671 6678
imp 6679 89
= 7 6667
imp 6681 89
all 6682
imp 6683 89
+ 6672 5
= 252 6685
imp 6686 89
all 6687
imp 6688 89
imp 6689 89
imp 6684 6690
imp 6691 89
= 309 1
imp 6692 6693
imp 6680 6694
* 3019 252
s 6696
= 169 6697
imp 6698 89
all 6699
imp 6700 89
* 1 6697
+ 6702 17
= 395 6703
imp 6704 89
all 6705
imp 6706 89
imp 6707 89
imp 6701 6708
imp 6709 89
= 7 6697
imp 6711 89
all 6712
imp 6713 89
+ 6702 5
= 395 6715
imp 6716 89
all 6717
imp 6718 89
imp 6719 89
imp 6714 6720
imp 6721 89
imp 6722 104
imp 6710 6723
all 6724
= 169 6367
imp 6726 89
all 6727
imp 6728 89
+ 6372 17
= 309 6730
imp 6731 89
all 6732
imp 6733 89
imp 6734 89
imp 6729 6735
imp 6736 89
imp 6380 104
imp 6737 6738
all 6739
all 6740
= 400 664
imp 6742 89
all 6743
imp 6744 89
imp 6745 89
imp 662 6746
imp 6747 89
= 400 676
imp 6749 89
all 6750
imp 6751 89
imp 6752 89
imp 675 6753
imp 6754 89
imp 6755 104
imp 6748 6756
all 6757
all 6758
all 6759
spec 689 112 1741
spec 6760 17 6761
spec 6741 309 6762
spec 6725 395 6763
spec 6695 1 6764
* 2302 252
s 6766
= 2219 6767
imp 6768 89
all 6769
imp 6770 89
* 1 6767
+ 6772 309
= 395 6773
imp 6774 89
all 6775
imp 6776 89
imp 6777 89
imp 6771 6778
imp 6779 89
= 2303 2302
imp 6781 89
all 6782
imp 6783 89
+ 2968 1
= 6785 2968
imp 6786 89
all 6787
imp 6788 89
* 2968 395
s 6790
= 7 6791
imp 6792 89
all 6793
imp 6794 89
* 1 6791
+ 6796 5
= 309 6797
imp 6798 89
all 6799
imp 6800 89
imp 6801 89
imp 6795 6802
imp 6803 89
imp 6804 6692
imp 6789 6805
spec 6350 309 1741
spec 6806 395 6807
spec 92 2187 1741
mp 6784 6808 6809
mp 6780 6810 1741
mp 6665 6765 6811
= 169 1002
imp 6813 89
all 6814
imp 6815 89
* 1 1002
+ 6817 17
= 252 6818
imp 6819 89
all 6820
imp 6821 89
imp 6822 89
imp 6816 6823
imp 6824 89
subst 6825 5 309 1741 1741
mp 6653 6812 6826
subst 6638 395 1 6827 1741
subst 6622 309 5 6623 6828
mp 526 1741 6829
intro 6830
mp 6290 6604 6831
intro 6832
dne 6833
intro 6834
intro 6835
gen 6836
gen 6837
mp 4783 1741 6838
mp 6050 6839 1741
intro 6840
mp 6053 6288 6841
intro 6842
mp 6056 6227 6843
intro 6844
mp 6225 6226 6845
intro 6846
intro 6847
mp 6079 1741 1741
intro 6849
intro 6850
mp 6081 1741 6851
intro 6852
dne 6853
mp 6079 6848 6854
intro 6855
mp 6050 1741 1741
intro 6857
intro 6858
mp 6081 1741 6859
intro 6860
dne 6861
mp 6050 6856 6862
intro 6863
mp 6082 6864 1741
mp 6184 1741 6865
intro 6866
gen 6867
mp 6084 1741 6868
intro 6869
dne 6870
mp 6154 1741 6871
intro 6872
gen 6873
mp 6087 6127 6874
intro 6875
dne 6876
intro 6877
mp 435 1741 1741
intro 6879
intro 6880
mp 821 1741 6881
intro 6882
dne 6883
mp 435 6878 6884
intro 6885
mp 820 1741 1741
intro 6887
intro 6888
mp 821 1741 6889
intro 6890
dne 6891
mp 820 6886 6892
intro 6893
mp 822 1741 1741
intro 6895
intro 6896
mp 824 1741 6897
intro 6898
dne 6899
mp 822 6894 6900
intro 6901
mp 232 1741 1741
intro 6903
intro 6904
mp 824 1741 6905
intro 6906
dne 6907
mp 232 6902 6908
intro 6909
mp 825 6910 1741
mp 6062 1741 6911
intro 6912
gen 6913
mp 827 1741 6914
intro 6915
dne 6916
mp 6035 1741 6917
intro 6918
gen 6919
mp 830 1741 6920
intro 6921
dne 6922
intro 6923
gen 6924
gen 6925
gen 6926
mp 1249 6008 6927
intro 6928
* 329 309
s 6930
= 7 6931
imp 6932 89
all 6933
imp 6934 89
* 1 6931
+ 6936 5
= 400 6937
imp 6938 89
all 6939
imp 6940 89
imp 6941 89
imp 6935 6942
imp 6943 89
imp 6944 89
all 6945
imp 1193 89
all 6947
imp 6948 89
= 1509 244
imp 6950 89
all 6951
imp 6952 89
imp 6953 89
imp 242 6954
imp 6955 89
imp 6956 89
all 6957
imp 6958 89
all 6959
spec 746 395 1741
spec 6960 252 6961
spec 6949 5 6962
= 169 6931
imp 6964 89
all 6965
imp 6966 89
+ 6936 17
= 400 6968
imp 6969 89
all 6970
imp 6971 89
imp 6972 89
imp 6967 6973
imp 6974 89
* 420 400
s 6976
= 7 6977
imp 6978 89
all 6979
imp 6980 89
* 1 6977
+ 6982 5
= 511 6983
imp 6984 89
all 6985
imp 6986 89
imp 6987 89
imp 6981 6988
imp 6989 89
= 169 961
imp 6991 89
all 6992
imp 6993 89
* 1 961
+ 6995 17
= 395 6996
imp 6997 89
all 6998
imp 6999 89
imp 7000 89
imp 6994 7001
imp 7002 89
= 7 961
imp 7004 89
all 7005
imp 7006 89
+ 6995 5
= 395 7008
imp 7009 89
all 7010
imp 7011 89
imp 7012 89
imp 7007 7013
imp 7014 89
* 420 395
s 7016
= 169 7017
imp 7018 89
all 7019
imp 7020 89
* 1 7017
+ 7022 17
= 309 7023
imp 7024 89
all 7025
imp 7026 89
imp 7027 89
imp 7021 7028
imp 7029 89
= 7 7017
imp 7031 89
all 7032
imp 7033 89
+ 7022 5
= 309 7035
imp 7036 89
all 7037
imp 7038 89
imp 7039 89
imp 7034 7040
imp 7041 89
imp 7042 104
imp 7030 7043
* 531 309
s 7045
= 169 7046
imp 7047 89
all 7048
imp 7049 89
* 1 7046
+ 7051 17
= 400 7052
imp 7053 89
all 7054
imp 7055 89
imp 7056 89
imp 7050 7057
imp 7058 89
= 7 7046
imp 7060 89
all 7061
imp 7062 89
+ 7051 5
= 400 7064
imp 7065 89
all 7066
imp 7067 89
imp 7068 89
imp 7063 7069
imp 7070 89
imp 7071 104
imp 7059 7072
all 7073
* 329 400
s 7075
= 169 7076
imp 7077 89
all 7078
imp 7079 89
* 1 7076
+ 7081 17
= 511 7082
imp 7083 89
all 7084
imp 7085 89
imp 7086 89
imp 7080 7087
imp 7088 89
= 7 7076
imp 7090 89
all 7091
imp 7092 89
+ 7081 5
= 511 7094
imp 7095 89
all 7096
imp 7097 89
imp 7098 89
imp 7093 7099
imp 7100 89
imp 7101 104
imp 7089 7102
all 7103
all 7104
= 1509 664
imp 7106 89
all 7107
imp 7108 89
imp 7109 89
imp 662 7110
imp 7111 89
= 1509 676
imp 7113 89
all 7114
imp 7115 89
imp 7116 89
imp 675 7117
imp 7118 89
imp 7119 104
imp 7112 7120
all 7121
all 7122
all 7123
spec 689 252 1741
spec 7124 127 7125
spec 7105 17 7126
spec 7074 1 7127
spec 7044 5 7128
= 563 252
imp 7130 89
all 7131
imp 7132 89
imp 6990 7042
imp 7133 7134
imp 399 6447
all 7136
spec 7137 17 1741
spec 7135 1 7138
mp 2141 7139 1741
mp 6944 7140 1741
mp 7015 7129 7141
mp 7003 7142 1741
subst 6990 1 5 7143 1741
mp 6975 1741 7144
intro 7145
gen 7146
mp 6946 6963 7147
intro 7148
dne 7149
intro 7150
intro 7151
intro 7152
gen 7153
gen 7154
gen 7155
gen 7156
gen 7157
gen 7158
gen 7159
mp 1218 6929 7160
intro 7161
imp 562 908
imp 308 7163
all 7164
+ 252 17
+ 7166 1
= 7167 5
imp 7168 89
all 7169
imp 7170 89
imp 7171 89
imp 7165 7172
imp 7173 89
imp 7174 89
imp 308 7175
imp 7176 89
imp 7177 89
all 7178
+ 395 112
+ 7180 1
= 7181 5
imp 7182 89
all 7183
imp 7184 89
imp 7185 89
imp 911 7186
imp 7187 89
imp 7188 89
imp 308 7189
imp 7190 89
imp 7191 89
all 7192
imp 7193 89
spec 921 113 1741
spec 7194 5 7195
imp 1193 251
imp 510 7197
all 7198
all 7199
imp 7200 89
imp 1362 7201
imp 7202 89
imp 7203 89
all 7204
imp 7205 89
imp 7206 89
all 7207
imp 7208 89
imp 1161 1132
imp 399 7210
all 7211
all 7212
imp 7213 89
all 7214
imp 1556 908
imp 308 7216
all 7217
= 1969 5
imp 7219 89
all 7220
imp 7221 89
imp 1193 1132
imp 510 7223
all 7224
all 7225
imp 7226 89
all 7227
imp 7228 89
imp 7222 7229
imp 7218 7230
imp 308 7231
= 2155 5
imp 7233 89
all 7234
imp 7235 89
imp 6446 1132
imp 1069 7237
all 7238
all 7239
imp 7240 89
all 7241
imp 7242 89
imp 7236 7243
imp 911 7244
imp 308 7245
all 7246
= 2259 5
imp 7248 89
all 7249
imp 7250 89
= 1975 1077
imp 7252 89
all 7253
imp 7254 89
imp 7255 89
imp 1075 7256
imp 7257 89
imp 7258 1132
imp 1069 7259
all 7260
all 7261
imp 7262 89
all 7263
imp 7264 89
imp 7251 7265
imp 911 7266
imp 308 7267
all 7268
all 7269
spec 1145 127 1741
spec 7270 112 7271
spec 7247 17 7272
spec 7232 1 7273
mp 308 7274 1741
mp 7165 7275 1741
= 1501 7166
imp 7277 89
all 7278
imp 7279 89
= 1969 7180
imp 7281 89
all 7282
imp 7283 89
imp 7185 7222
imp 7284 7285
= 2155 17
imp 7287 89
all 7288
imp 7289 89
imp 108 7236
imp 7290 7291
all 7292
spec 125 127 1741
spec 7293 4467 7294
spec 7286 1 7295
= 4467 4467
spec 7278 5 1741
refl 4467
law 7299
mp 7297 7298 7300
intro 7301
mp 7280 7296 7302
mp 7171 7303 1741
mp 2653 7276 7304
= 1557 1450
imp 7306 89
all 7307
imp 7308 89
+ 1455 252
= 17 7310
imp 7311 89
all 7312
imp 7313 89
imp 7314 89
imp 7309 7315
imp 7316 89
imp 6446 251
imp 1445 7318
all 7319
all 7320
imp 7321 89
imp 7317 7322
imp 7323 89
imp 7324 89
all 7325
imp 7326 89
imp 7327 89
all 7328
imp 7329 89
* 531 112
s 7331
= 563 7332
imp 7333 89
all 7334
imp 7335 89
* 1 7332
+ 7337 127
= 5 7338
imp 7339 89
all 7340
imp 7341 89
imp 7342 89
imp 7336 7343
imp 7344 89
= 127 6068
imp 7346 89
all 7347
imp 7348 89
imp 7349 89
imp 6066 7350
imp 7351 89
= 112 6068
imp 7353 89
all 7354
imp 7355 89
imp 7356 89
imp 6066 7357
imp 7358 89
imp 7352 7359
imp 510 7360
all 7361
all 7362
imp 7363 89
imp 7345 7364
imp 7365 89
imp 7366 89
all 7367
imp 1556 993
imp 308 7369
all 7370
imp 2116 1055
imp 308 7372
all 7373
* 748 127
s 7375
= 169 7376
imp 7377 89
all 7378
imp 7379 89
* 1 7376
+ 7381 17
= 5 7382
imp 7383 89
all 7384
imp 7385 89
imp 7386 89
imp 7380 7387
imp 7388 89
= 252 1077
imp 7390 89
all 7391
imp 7392 89
imp 7393 89
imp 1075 7394
imp 7395 89
imp 7396 1091
imp 1445 7397
all 7398
all 7399
imp 7400 89
imp 7389 7401
imp 7402 89
imp 7403 89
all 7404
imp 7405 89
imp 451 7406
imp 7374 7407
imp 499 7408
imp 451 949
imp 308 7410
all 7411
= 5 6996
imp 7413 89
all 7414
imp 7415 89
imp 7416 89
imp 6994 7417
imp 7418 89
= 395 1154
imp 7420 89
all 7421
imp 7422 89
imp 7423 89
imp 1152 7424
imp 7425 89
= 112 1154
imp 7427 89
all 7428
imp 7429 89
imp 7430 89
imp 1152 7431
imp 7432 89
imp 7426 7433
imp 1069 7434
all 7435
all 7436
imp 7437 89
imp 7419 7438
imp 7439 89
imp 7440 89
all 7441
imp 7442 89
imp 562 7443
imp 7412 7444
imp 945 7445
all 7446
spec 1107 1 1741
spec 1106 5 7448
spec 7447 112 7449
spec 7409 17 7450
mp 387 7451 1741
mp 7371 7452 1741
= 7181 17
imp 7454 89
all 7455
imp 7456 89
= 113 7180
imp 7458 89
all 7459
imp 7460 89
+ 309 127
= 128 7462
imp 7463 89
all 7464
imp 7465 89
+ 7462 1
= 7467 5
imp 7468 89
all 7469
imp 7470 89
imp 7471 1117
imp 7466 7472
spec 5180 7166 5181
spec 7473 5 7474
+ 17 252
= 7476 7166
spec 7459 252 1741
spec 4415 252 4416
mp 7477 7478 7479
intro 7480
mp 7461 7475 7481
mp 7457 7482 1741
mp 117 7453 7483
= 2052 2189
imp 7485 89
all 7486
imp 7487 89
+ 2194 395
= 17 7489
imp 7490 89
all 7491
imp 7492 89
imp 7493 89
imp 7488 7494
imp 7495 89
imp 6469 251
imp 2166 7497
all 7498
all 7499
imp 7500 89
imp 7496 7501
imp 7502 89
imp 7503 89
all 7504
imp 7505 89
imp 7506 89
all 7507
imp 7508 89
spec 7507 1 1741
imp 1193 7359
imp 510 7511
all 7512
all 7513
imp 7514 89
imp 7345 7515
imp 7516 89
spec 7325 17 1741
mp 7345 1741 1741
= 330 400
imp 7520 89
all 7521
imp 7522 89
= 252 6373
imp 7524 89
all 7525
imp 7526 89
imp 7527 89
imp 6371 7528
imp 7529 89
= 127 6373
imp 7531 89
all 7532
imp 7533 89
imp 7534 89
imp 6371 7535
imp 7536 89
imp 7530 7537
imp 7523 7538
= 252 1154
imp 7540 89
all 7541
imp 7542 89
imp 7543 89
imp 1152 7544
imp 7545 89
imp 7426 7546
imp 2166 7547
all 7548
spec 7549 5 1741
spec 7539 1 7550
mp 510 7551 1741
* 329 511
s 7553
= 7 7554
imp 7555 89
all 7556
imp 7557 89
* 1 7554
+ 7559 5
= 1509 7560
imp 7561 89
all 7562
imp 7563 89
imp 7564 89
imp 7558 7565
imp 7566 89
imp 7567 7530
imp 7523 7568
imp 6469 7426
imp 2166 7570
all 7571
spec 7572 5 1741
spec 7569 1 7573
mp 510 7574 1741
mp 1193 7575 1741
mp 7352 7552 7576
intro 7577
intro 7578
gen 7579
gen 7580
mp 7514 7519 7581
intro 7582
mp 7517 7518 7583
intro 7584
mp 7327 7510 7585
intro 7586
intro 7587
mp 7363 1741 1741
intro 7589
intro 7590
mp 7365 1741 7591
intro 7592
dne 7593
mp 7363 7588 7594
intro 7595
intro 7519
intro 7597
mp 7365 1741 7598
intro 7599
dne 7600
mp 7345 7596 7601
intro 7602
mp 7366 7603 1741
mp 7509 1741 7604
intro 7605
gen 7606
mp 7368 7484 7607
intro 7608
dne 7609
mp 7330 1741 7610
intro 7611
gen 7612
mp 7215 7305 7613
intro 7614
dne 7615
intro 7616
mp 7171 1741 1741
intro 7618
intro 7619
mp 7173 1741 7620
intro 7621
dne 7622
mp 7171 7617 7623
intro 7624
mp 7165 1741 1741
intro 7626
intro 7627
mp 7173 1741 7628
intro 7629
dne 7630
mp 7165 7625 7631
intro 7632
mp 7174 1741 1741
intro 7634
intro 7635
mp 7176 1741 7636
intro 7637
dne 7638
mp 7174 7633 7639
intro 7640
mp 308 1741 1741
intro 7642
intro 7643
mp 7176 1741 7644
intro 7645
dne 7646
mp 308 7641 7647
intro 7648
mp 7177 7649 1741
mp 7209 1741 7650
intro 7651
gen 7652
mp 7179 7196 7653
intro 7654
dne 7655
gen 7656
gen 7657
gen 7658
gen 7659
mp 1178 7162 7660
intro 7661
= 169 127
imp 7663 89
all 7664
imp 7665 89
imp 1161 7359
imp 7666 7667
all 7668
all 7669
imp 7670 89
all 7671
imp 7672 89
imp 451 7673
all 7674
= 25 17
imp 7676 89
all 7677
imp 7678 89
spec 7674 5 1741
spec 92 5 1741
mp 7679 7680 7681
intro 7682
= 169 420
imp 7684 89
all 7685
imp 7686 89
imp 7687 7667
all 7688
all 7689
imp 7690 89
all 7691
imp 7692 89
imp 1000 7693
imp 7674 7694
all 7695
= 2 17
imp 7697 89
all 7698
imp 7699 89
imp 236 1133
all 7701
all 7702
imp 7703 89
all 7704
imp 7705 89
imp 7700 7706
ind 7674
= 0 244
imp 7709 89
all 7710
imp 7711 89
imp 7712 89
imp 242 7713
imp 7714 89
imp 6075 7715
imp 236 7716
all 7717
all 7718
spec 7704 0 1741
= 169 17
imp 7721 89
all 7722
imp 7723 89
spec 181 5 1741
= 330 0
imp 7726 89
all 7727
imp 7728 89
imp 97 2493
imp 7729 7730
imp 108 1586
imp 2244 7732
all 7733
spec 125 6 1741
spec 7734 0 7735
spec 7731 5 7736
mp 236 7737 1741
spec 97 5 1741
mp 7700 7738 7739
mp 7724 7725 7740
intro 7741
dne 7742
intro 7743
intro 7744
gen 7745
gen 7746
mp 7719 7720 7747
intro 7748
intro 7749
mp 7707 7708 7750
mp 451 1741 1741
= 169 531
imp 7753 89
all 7754
imp 7755 89
imp 1193 1091
imp 7756 7757
all 7758
all 7759
imp 7760 89
all 7761
imp 7762 89
imp 6380 89
all 7764
imp 1161 89
all 7766
imp 7767 89
= 511 244
imp 7769 89
all 7770
imp 7771 89
imp 7772 89
imp 242 7773
imp 7774 89
imp 7775 89
all 7776
imp 7777 89
all 7778
spec 746 252 1741
spec 7779 127 7780
spec 7768 5 7781
imp 6446 7433
imp 752 7783
all 7784
all 7785
imp 7786 89
all 7787
imp 7788 89
* 420 252
s 7790
= 169 7791
imp 7792 89
all 7793
imp 7794 89
* 1 7791
+ 7796 17
= 5 7797
imp 7798 89
all 7799
imp 7800 89
imp 7801 89
imp 7795 7802
imp 7803 89
imp 7546 7433
imp 399 7805
all 7806
all 7807
imp 7808 89
imp 7804 7809
imp 7810 89
imp 7811 89
all 7812
= 59 395
imp 7814 89
all 7815
imp 7816 89
imp 1556 7817
imp 308 7818
all 7819
* 531 395
s 7821
= 169 7822
imp 7823 89
all 7824
imp 7825 89
* 1 7822
+ 7827 17
= 5 7828
imp 7829 89
all 7830
imp 7831 89
imp 7832 89
imp 7826 7833
imp 7834 89
= 395 1186
imp 7836 89
all 7837
imp 7838 89
imp 7839 89
imp 1184 7840
imp 7841 89
= 112 1186
imp 7843 89
all 7844
imp 7845 89
imp 7846 89
imp 1184 7847
imp 7848 89
imp 7842 7849
imp 510 7850
all 7851
all 7852
imp 7853 89
imp 7835 7854
imp 7855 89
imp 7856 89
all 7857
imp 7858 89
imp 1556 7859
imp 7820 7860
imp 1487 7861
= 59 309
imp 7863 89
all 7864
imp 7865 89
imp 451 7866
imp 308 7867
all 7868
= 5 6968
imp 7870 89
all 7871
imp 7872 89
imp 7873 89
imp 6967 7874
imp 7875 89
= 309 6439
imp 7877 89
all 7878
imp 7879 89
imp 7880 89
imp 6437 7881
imp 7882 89
= 112 6439
imp 7884 89
all 7885
imp 7886 89
imp 7887 89
imp 6437 7888
imp 7889 89
imp 7883 7890
imp 1069 7891
all 7892
all 7893
imp 7894 89
imp 7876 7895
imp 7896 89
imp 7897 89
all 7898
imp 7899 89
imp 2116 7900
imp 7869 7901
imp 2154 7902
all 7903
= 400 1077
imp 7905 89
all 7906
imp 7907 89
imp 7908 89
imp 1075 7909
imp 7910 89
imp 7911 1091
imp 1069 7912
all 7913
all 7914
imp 7915 89
imp 1065 7916
imp 7917 89
imp 7918 89
all 7919
imp 7920 89
imp 451 7921
imp 1058 7922
imp 499 7923
all 7924
all 7925
spec 1107 5 1741
spec 7926 112 7927
spec 7904 17 7928
spec 7862 1 7929
mp 945 7930 1741
imp 2218 7817
imp 308 7932
spec 7933 1 1741
mp 308 7934 1741
= 128 395
imp 7936 89
all 7937
imp 7938 89
= 25 252
imp 7940 89
all 7941
imp 7942 89
imp 2653 108
imp 7943 7944
spec 124 112 5941
spec 7945 252 7946
mp 562 7947 1741
mp 7939 7948 1741
mp 2116 7935 7949
intro 7950
intro 7951
gen 7952
mp 952 7931 7953
= 2155 127
imp 7955 89
all 7956
imp 7957 89
imp 7251 108
imp 6586 7959
spec 124 395 5941
spec 7960 112 7961
* 420 309
s 7963
= 7 7964
imp 7965 89
all 7966
imp 7967 89
* 1 7964
+ 7969 5
= 400 7970
imp 7971 89
all 7972
imp 7973 89
imp 7974 89
imp 7968 7975
imp 7976 89
imp 7977 2301
= 8 511
imp 7979 89
all 7980
imp 7981 89
imp 1193 7982
all 7983
= 8 1509
imp 7985 89
all 7986
imp 7987 89
imp 6956 7988
all 7989
all 7990
spec 1112 395 1741
spec 7991 252 7992
spec 7984 17 7993
spec 7978 1 7994
mp 6380 7995 1741
mp 2218 7962 7996
mp 7958 7997 1741
mp 562 7954 7998
imp 6469 7849
imp 4150 8000
all 8001
all 8002
imp 8003 89
all 8004
imp 8005 89
spec 8004 1 1741
= 5 252
imp 8008 89
= 330 309
imp 8010 89
all 8011
imp 8012 89
= 395 7094
imp 8014 89
all 8015
imp 8016 89
imp 8017 89
imp 7093 8018
imp 8019 89
= 127 7094
imp 8021 89
all 8022
imp 8023 89
imp 8024 89
imp 7093 8025
imp 8026 89
imp 8020 8027
imp 8013 8028
= 252 6439
imp 8030 89
all 8031
imp 8032 89
imp 8033 89
imp 6437 8034
imp 8035 89
imp 7883 8036
imp 1445 8037
all 8038
spec 8039 5 1741
spec 8029 1 8040
mp 399 8041 1741
* 329 1509
s 8043
= 7 8044
imp 8045 89
all 8046
imp 8047 89
* 1 8044
+ 8049 5
= 1975 8050
imp 8051 89
all 8052
imp 8053 89
imp 8054 89
imp 8048 8055
imp 8056 89
imp 8057 8020
imp 8013 8058
imp 6493 7883
imp 1445 8060
all 8061
spec 8062 5 1741
spec 8059 1 8063
mp 399 8064 1741
mp 6446 8065 1741
mp 7546 8042 8066
intro 8067
= 25 395
imp 8069 89
all 8070
imp 8071 89
spec 6589 252 6590
spec 6596 252 6597
mp 752 8074 1741
mp 8072 8073 8075
mp 8009 8076 1741
mp 399 8068 8077
mp 7433 1741 8078
intro 8079
* 6 400
s 8081
= 169 8082
imp 8083 89
all 8084
imp 8085 89
* 1 8082
+ 8087 17
= 127 8088
imp 8089 89
all 8090
imp 8091 89
imp 8092 89
imp 8086 8093
imp 8094 89
subst 4301 5 252 1741 4303
* 748 511
s 8097
= 7 8098
imp 8099 89
all 8100
imp 8101 89
* 1 8098
+ 8103 5
= 1509 8104
imp 8105 89
all 8106
imp 8107 89
imp 8108 89
imp 8102 8109
imp 8110 89
* 2187 400
s 8112
= 7 8113
imp 8114 89
all 8115
imp 8116 89
* 1 8113
+ 8118 5
= 127 8119
imp 8120 89
all 8121
imp 8122 89
imp 8123 89
imp 8117 8124
imp 8125 89
= 563 8098
imp 8127 89
all 8128
imp 8129 89
+ 8103 127
= 1509 8131
imp 8132 89
all 8133
imp 8134 89
imp 8135 89
imp 8130 8136
imp 8137 89
* 2187 1509
s 8139
= 1557 8140
imp 8141 89
all 8142
imp 8143 89
* 1 8140
+ 8145 252
= 1975 8146
imp 8147 89
all 8148
imp 8149 89
imp 8150 89
imp 8144 8151
imp 8152 89
= 7 8140
imp 8154 89
all 8155
imp 8156 89
+ 8145 5
= 1975 8158
imp 8159 89
all 8160
imp 8161 89
imp 8162 89
imp 8157 8163
imp 8164 89
imp 8165 4942
imp 8153 8166
* 2302 1975
s 8168
= 169 8169
imp 8170 89
all 8171
imp 8172 89
* 1 8169
+ 8174 17
= 2167 8175
imp 8176 89
all 8177
imp 8178 89
imp 8179 89
imp 8173 8180
imp 8181 89
= 7 8169
imp 8183 89
all 8184
imp 8185 89
+ 8174 5
= 2167 8187
imp 8188 89
all 8189
imp 8190 89
imp 8191 89
imp 8186 8192
imp 8193 89
imp 8194 104
imp 8182 8195
all 8196
* 329 2167
s 8198
= 169 8199
imp 8200 89
all 8201
imp 8202 89
* 1 8199
+ 8204 17
= 2267 8205
imp 8206 89
all 8207
imp 8208 89
imp 8209 89
imp 8203 8210
imp 8211 89
= 7 8199
imp 8213 89
all 8214
imp 8215 89
+ 8204 5
= 2267 8217
imp 8218 89
all 8219
imp 8220 89
imp 8221 89
imp 8216 8222
imp 8223 89
imp 8224 104
imp 8212 8225
all 8226
all 8227
= 2360 664
imp 8229 89
all 8230
imp 8231 89
imp 8232 89
imp 662 8233
imp 8234 89
= 2360 676
imp 8236 89
all 8237
imp 8238 89
imp 8239 89
imp 675 8240
imp 8241 89
imp 8242 104
imp 8235 8243
all 8244
all 8245
all 8246
spec 689 511 1741
spec 8247 400 8248
spec 8228 252 8249
spec 8197 112 8250
spec 8167 1 8251
mp 8138 8252 1741
mp 8111 8253 1741
subst 8126 112 1 8254 1741
intro 8255
* 6 1509
s 8257
= 169 8258
imp 8259 89
all 8260
imp 8261 89
* 1 8258
+ 8263 17
= 1975 8264
imp 8265 89
all 8266
imp 8267 89
imp 8268 89
imp 8262 8269
imp 8270 89
= 1 395
refl 252
law 8273
subst 8272 252 5 8096 8274
subst 8271 5 252 8275 1741
mp 8111 8256 8276
subst 8095 252 5 8096 8277
mp 7433 1741 8278
intro 8279
mp 8009 8080 8280
intro 8281
dne 8282
intro 8283
intro 8284
gen 8285
gen 8286
mp 7786 8007 8287
intro 8288
intro 8289
mp 7808 1741 1741
intro 8291
intro 8292
mp 7810 1741 8293
intro 8294
dne 8295
mp 7808 8290 8296
intro 8297
mp 7804 1741 1741
intro 8299
intro 8300
mp 7810 1741 8301
intro 8302
dne 8303
mp 7804 8298 8304
intro 8305
mp 7811 8306 1741
mp 8006 1741 8307
intro 8308
gen 8309
mp 7813 7999 8310
intro 8311
dne 8312
mp 7789 1741 8313
intro 8314
gen 8315
mp 7765 7782 8316
intro 8317
dne 8318
mp 7763 1741 8319
intro 8320
gen 8321
mp 7672 7752 8322
intro 8323
dne 8324
intro 8325
= 25 168
imp 8327 89
all 8328
imp 8329 89
imp 186 108
imp 8330 8331
spec 124 193 5941
spec 8332 17 8333
spec 102 1 1741
mp 102 8334 8335
mp 1000 8336 1741
mp 451 8326 8337
intro 8338
intro 8339
gen 8340
mp 7696 7751 8341
mp 7675 7683 8342
intro 8343
intro 8344
intro 8345
gen 8346
gen 8347
gen 8348
gen 8349
mp 1146 7662 8350
intro 8351
mp 248 1741 1741
intro 8353
intro 8354
mp 250 1741 8355
intro 8356
dne 8357
+ 5 243
= 8359 127
spec 7941 243 1741
* 5 658
+ 17 8362
= 8363 1
= 1 252
refl 127
law 8366
subst 8365 127 244 1741 8367
= 25 42
spec 15 5 1741
spec 8369 243 8370
subst 8364 244 127 8368 8371
mp 8360 8361 8372
intro 8373
mp 7943 1741 8374
intro 8375
gen 8376
mp 247 8358 8377
intro 8378
dne 8379
intro 8380
gen 8381
gen 8382
gen 8383
gen 8384
mp 1113 8352 8385
intro 8386
* 6 252
s 8388
* 8389 1
* 7791 17
s 8391
= 8390 8392
imp 8393 89
all 8394
imp 8395 89
imp 5294 8396
all 8397
imp 8398 89
all 8399
imp 204 949
imp 308 8401
all 8402
* 6 395
s 8404
* 8405 1
* 6367 17
s 8407
= 8406 8408
imp 8409 89
all 8410
imp 8411 89
imp 1000 8412
all 8413
imp 8414 89
all 8415
imp 8416 89
imp 8403 8417
imp 945 8418
spec 1017 17 1741
spec 8419 5 8420
mp 499 8421 1741
mp 1058 8422 1741
= 330 7791
imp 8424 89
all 8425
imp 8426 89
+ 7796 112
= 5 8428
imp 8429 89
all 8430
imp 8431 89
imp 8432 89
imp 8427 8433
imp 8434 89
imp 1161 7433
imp 399 8436
all 8437
all 8438
imp 8439 89
imp 8435 8440
imp 8441 89
imp 8442 89
all 8443
imp 8444 89
* 658 5
s 8446
* 657 252
+ 8448 17
* 8447 8449
+ 252 8450
= 8451 664
imp 8452 89
all 8453
imp 8454 89
imp 8455 89
imp 662 8456
imp 8457 89
* 7822 112
s 8459
* 7821 309
+ 8461 127
* 8460 8462
+ 309 8463
= 8464 1077
imp 8465 89
all 8466
imp 8467 89
imp 8468 89
imp 1075 8469
imp 8470 89
imp 1084 8471
imp 1069 8472
all 8473
all 8474
imp 8475 89
imp 8458 8476
imp 8477 89
s 643
* 237 127
+ 8480 5
* 8479 8481
+ 127 8482
spec 8443 8483 1741
= 25 657
imp 8485 89
all 8486
imp 8487 89
imp 121 6595
spec 175 5 1741
spec 8489 237 8490
= 128 657
imp 8492 89
all 8493
imp 8494 89
= 25 127
imp 8496 89
all 8497
imp 8498 89
= 113 252
imp 8500 89
all 8501
imp 8502 89
imp 2653 121
imp 8503 8504
= 128 17
imp 8506 89
all 8507
imp 8508 89
imp 108 1117
imp 8509 8510
all 8511
spec 125 5 1741
spec 8512 112 8513
spec 8505 237 8514
mp 8499 8515 1741
+ 6251 1
= 8517 657
imp 8518 89
all 8519
imp 8520 89
= 128 6251
imp 8522 89
all 8523
imp 8524 89
* 51 252
= 1501 8526
imp 8527 89
all 8528
imp 8529 89
+ 8526 1
= 8531 5
imp 8532 89
all 8533
imp 8534 89
imp 8535 2653
imp 8530 8536
= 1969 17
imp 8538 89
all 8539
imp 8540 89
imp 108 7222
imp 8541 8542
all 8543
spec 125 112 1741
spec 8544 6228 8545
spec 8537 237 8546
= 112 6228
imp 4942 2653
spec 110 112 1741
spec 8549 6228 8550
= 1 6251
spec 56 112 1741
refl 6228
law 8554
subst 8552 6228 112 8553 8555
mp 8548 8551 8556
mp 8525 8547 8557
= 128 127
imp 8559 89
all 8560
imp 8561 89
= 304 420
imp 8563 89
all 8564
imp 8565 89
= 8531 421
imp 8567 89
all 8568
imp 8569 89
imp 2653 8570
imp 8566 8571
= 304 531
imp 8573 89
all 8574
imp 8575 89
+ 6266 1
= 8577 532
imp 8578 89
all 8579
imp 8580 89
imp 108 8581
imp 8576 8582
all 8583
= 8577 148
imp 8585 89
all 8586
imp 8587 89
imp 108 8588
imp 499 8589
all 8590
all 8591
spec 157 51 1741
spec 8592 168 8593
spec 8584 112 8594
spec 8572 112 8595
spec 483 17 1741
mp 5536 8596 8597
spec 92 112 1741
mp 8562 8598 8599
mp 8521 8558 8600
mp 8495 8516 8601
mp 8488 8491 8602
mp 662 1741 8603
* 1 8481
+ 8605 127
* 8606 238
+ 8607 5
= 8483 8608
spec 8453 8606 1741
s 1032
* 8611 8449
+ 252 8612
* 1 8449
+ 8614 252
* 8615 658
+ 8616 17
= 8613 8617
* 7791 1
s 8619
* 7790 395
+ 8621 5
* 8620 8622
+ 395 8623
* 1 8622
+ 8625 395
* 8626 7791
+ 8627 5
= 8624 8628
all 8629
* 7822 1
s 8631
* 7821 17
+ 8633 5
* 8632 8634
+ 17 8635
* 1 8634
+ 8637 17
* 8638 7822
+ 8639 5
= 8636 8640
all 8641
all 8642
spec 1030 237 1741
spec 8643 127 8644
spec 8630 5 8645
spec 8618 1 8646
mp 8609 8610 8647
intro 8648
mp 8455 8604 8649
intro 8650
mp 8458 1741 8651
* 1071 1
= 8653 8463
imp 8654 89
all 8655
imp 8656 89
* 6931 1
= 8658 5
imp 8659 89
all 8660
imp 8661 89
+ 400 5
= 8663 6968
imp 8664 89
all 8665
imp 8666 89
imp 8667 89
imp 6967 8668
imp 8669 89
imp 8662 8670
imp 6975 8671
+ 8621 112
* 8392 8673
= 169 6977
imp 8675 89
all 8676
imp 8677 89
+ 6982 17
= 511 8679
imp 8680 89
all 8681
imp 8682 89
imp 8683 89
imp 8678 8684
imp 8685 89
* 6977 1
= 8687 5
imp 8688 89
all 8689
imp 8690 89
+ 511 5
= 8692 8679
imp 8693 89
all 8694
imp 8695 89
imp 8696 89
imp 8678 8697
imp 8698 89
imp 8691 8699
imp 8686 8700
all 8701
= 169 7554
imp 8703 89
all 8704
imp 8705 89
+ 7559 17
= 1509 8707
imp 8708 89
all 8709
imp 8710 89
imp 8711 89
imp 8706 8712
imp 8713 89
* 7554 1
= 8715 5
imp 8716 89
all 8717
imp 8718 89
+ 1509 5
= 8720 8707
imp 8721 89
all 8722
imp 8723 89
imp 8724 89
imp 8706 8725
imp 8726 89
imp 8719 8727
imp 8714 8728
all 8729
all 8730
= 1975 664
imp 8732 89
all 8733
imp 8734 89
imp 8735 89
imp 662 8736
imp 8737 89
+ 1975 5
= 8739 664
imp 8740 89
all 8741
imp 8742 89
imp 8743 89
imp 662 8744
imp 8745 89
imp 1036 8746
imp 8738 8747
all 8748
all 8749
all 8750
spec 1050 395 1741
spec 8751 252 8752
spec 8731 5 8753
spec 8702 1 8754
spec 8672 8674 8755
mp 1084 8756 1741
= 8653 8460
imp 8758 89
all 8759
imp 8760 89
* 748 309
s 8762
* 8763 127
s 8764
= 8658 8765
imp 8766 89
all 8767
imp 8768 89
* 8765 5
= 8658 8770
imp 8771 89
all 8772
imp 8773 89
imp 8769 8774
= 8687 17
imp 8776 89
all 8777
imp 8778 89
= 8687 69
imp 8780 89
all 8781
imp 8782 89
imp 8779 8783
all 8784
spec 893 8389 1741
spec 8785 8392 8786
spec 8775 8673 8787
= 7 395
imp 8789 89
all 8790
imp 8791 89
* 6 309
s 8793
* 8794 1
= 8795 8765
imp 8796 89
all 8797
imp 8798 89
imp 8792 8799
spec 8800 5 1741
mp 1069 8801 1741
mp 8761 8788 8802
mp 8657 8757 8803
intro 8804
intro 8805
gen 8806
gen 8807
mp 8475 8652 8808
intro 8809
mp 8478 8484 8810
intro 8811
mp 8445 1741 8812
intro 8813
gen 8814
mp 8400 8423 8815
intro 8816
dne 8817
intro 8818
intro 8819
intro 8820
gen 8821
gen 8822
gen 8823
gen 8824
mp 1108 8387 8825
intro 8826
mp 662 1741 1741
intro 8828
intro 8829
mp 670 1741 8830
intro 8831
dne 8832
mp 662 1741 8833
mp 668 1741 1741
intro 8835
intro 8836
mp 670 1741 8837
intro 8838
dne 8839
+ 395 17
= 8841 8428
imp 8842 89
all 8843
imp 8844 89
= 8619 17
imp 8846 89
all 8847
+ 309 112
+ 7827 127
= 8849 8850
imp 8851 89
all 8852
imp 8853 89
* 8 7791
+ 8855 112
= 8841 8856
spec 8852 8 1741
* 18 7822
+ 8859 127
= 4414 8860
* 5 7791
+ 8862 112
= 1 309
refl 395
law 8865
subst 8864 395 8863 1741 8866
* 17 7822
+ 8868 127
+ 8869 1
= 8870 8860
* 7822 5
= 1 8872
refl 8619
law 8874
subst 8873 8619 17 1741 8875
subst 4945 17 8619 8876 4953
+ 8869 8872
= 8878 1
* 127 252
* 1 8880
* 5 8880
+ 253 112
+ 8882 8883
+ 5 8884
+ 2910 8885
+ 8881 8886
+ 1 8887
= 1 8860
= 8860 1
+ 8882 253
+ 5 8891
+ 2910 8892
+ 8881 8893
+ 1 8894
+ 8895 112
* 252 395
* 5 8897
* 17 8897
+ 8899 4943
+ 17 8900
+ 691 8901
+ 8898 8902
+ 5 8903
+ 8904 127
= 8905 1
+ 8894 112
+ 1 8907
+ 8903 127
+ 5 8909
= 8910 8
= 8909 1
+ 8893 112
+ 8881 8913
+ 8902 127
+ 8898 8915
+ 8898 1
= 8916 8917
= 8915 1
+ 8892 112
+ 2910 8920
+ 8901 127
+ 691 8922
= 8923 2886
= 8922 1
+ 8891 112
+ 5 8926
+ 8900 127
+ 17 8928
= 8929 25
+ 8900 1
+ 4943 1
+ 8899 8932
= 8931 8933
* 395 309
* 112 8935
+ 8936 5
+ 8937 1
+ 8936 8
= 8938 8939
all 8940
spec 23 8882 1741
spec 8941 253 8942
spec 8934 112 8943
refl 8927
law 8945
subst 8930 8926 8884 8944 8946
+ 8901 1
+ 17 8931
= 8948 8949
+ 112 8
= 159 8951
all 8952
spec 23 5 1741
spec 8953 8891 8954
spec 8950 112 8955
subst 8925 8927 8885 8947 8956
refl 8921
law 8958
subst 8924 8920 8885 8957 8959
+ 8902 1
+ 691 8948
= 8961 8962
+ 2891 5
+ 8964 1
+ 2891 8
= 8965 8966
all 8967
spec 23 2910 1741
spec 8968 8892 8969
spec 8963 112 8970
subst 8919 8921 8886 8960 8971
refl 8914
law 8973
subst 8918 8913 8886 8972 8974
+ 8903 1
+ 8898 8961
= 8976 8977
* 17 8935
+ 8979 5
+ 8980 1
+ 8979 8
= 8981 8982
all 8983
spec 23 8881 1741
spec 8984 8893 8985
spec 8978 112 8986
subst 8912 8914 8887 8975 8987
refl 8908
law 8989
subst 8911 8907 8887 8988 8990
+ 8904 1
+ 5 8976
= 8992 8993
spec 23 1 1741
spec 22 8894 8995
spec 8994 112 8996
subst 8906 8908 8888 8991 8997
+ 1 127
= 8860 8999
= 8859 1
+ 8880 252
+ 51 9002
* 13 9003
+ 5 17
+ 8897 395
+ 51 9006
* 9005 9007
= 9008 1
+ 8881 2910
+ 1 9010
+ 9011 8892
+ 8898 691
+ 5 9013
+ 9014 8901
= 9015 1
+ 9010 8892
+ 1 9017
+ 9013 8901
+ 5 9019
= 9020 8
+ 9013 1
+ 8898 2886
= 9022 9023
spec 8984 2910 8985
spec 9024 8892 9025
refl 9018
law 9027
subst 9021 9017 8894 9026 9028
+ 9014 1
+ 5 9022
= 9030 9031
spec 22 9010 8995
spec 9032 8892 9033
subst 9016 9018 8895 9029 9034
* 1 9003
* 5 9003
+ 9036 9037
* 5 9007
* 17 9007
+ 9039 9040
= 9041 1
+ 9011 9037
+ 9014 9040
= 9044 9030
= 9040 1
* 5 51
* 5 9002
+ 9047 9048
* 17 51
* 17 9006
+ 9050 9051
= 9052 1
+ 5 9048
+ 17 9051
= 9055 25
+ 8897 1
* 17 9057
+ 8899 70
= 9058 9059
* 112 8
+ 148 882
= 9061 9062
all 9063
spec 74 5 1741
spec 9064 8880 9065
spec 9060 252 9066
refl 9054
law 9068
subst 9056 9048 8891 9067 9069
+ 1 9051
= 9052 9071
refl 9049
law 9073
subst 9072 9047 5 4096 9074
subst 9053 9054 8892 9070 9075
* 17 304
+ 9050 70
= 9077 9078
spec 9064 51 9065
spec 9079 9002 9080
subst 9046 9049 8892 9076 9081
refl 9043
law 9083
subst 9045 9037 8892 9082 9084
+ 1 9040
= 9041 9086
= 9039 1
* 1 9002
+ 52 9089
* 5 9006
+ 9047 9091
= 9092 1
+ 1 9089
+ 5 9091
= 9095 8
* 5 9057
+ 8898 59
= 9097 9098
spec 74 1 1741
spec 73 8880 9100
spec 9099 252 9101
refl 9094
law 9103
subst 9096 9089 9010 9102 9104
+ 1 9091
= 9092 9106
spec 53 1 1741
refl 9090
law 9109
subst 9107 52 1 9108 9110
subst 9093 9094 9011 9105 9111
* 5 304
+ 9047 59
= 9113 9114
spec 73 51 9100
spec 9115 9002 9116
subst 9088 9090 9011 9112 9117
refl 9038
law 9119
subst 9087 9036 9011 9118 9120
subst 9042 9043 9012 9085 9121
* 9005 1
+ 59 70
= 9123 9124
spec 80 1 1741
spec 79 5 9126
spec 9125 9003 9127
subst 9009 9038 9012 9122 9128
subst 9009 9012 8895 9035 9129
* 13 7791
* 9005 7822
= 9132 9123
= 7822 1
+ 9002 51
+ 9006 51
= 9136 1
+ 51 252
+ 8880 9138
+ 8897 304
+ 51 9057
= 9140 9141
+ 8935 8
+ 8935 1
+ 5 9144
= 9143 9145
all 9146
spec 34 8880 1741
spec 9147 51 9148
spec 9142 252 9149
+ 8880 4457
+ 395 51
+ 8897 9152
= 9153 9057
+ 1 395
= 1969 9155
spec 15 252 1741
spec 9156 51 9157
refl 9151
law 9159
subst 9154 4457 9138 9158 9160
+ 9006 1
+ 8897 1969
= 9162 9163
+ 8935 5
+ 9165 1
= 9166 9143
all 9167
spec 23 8880 1741
spec 9168 252 9169
spec 9164 51 9170
subst 9137 9151 9139 9161 9171
subst 9137 9139 9003 9150 9172
s 9002
= 1 9136
+ 9002 0
s 9176
+ 9006 0
s 9178
= 9179 193
add0 9002
law 9181
refl 9177
law 9183
subst 9180 9176 9002 9182 9184
addS 9002 0
law 9186
subst 9137 9177 9174 9185 9187
refl 9135
law 9189
subst 9175 9135 9174 9188 9190
= 7822 193
= 7821 1
* 4443 252
* 9138 395
= 9195 1
+ 252 8880
spec 9156 8880 9157
+ 8526 8880
* 51 395
+ 9200 8897
+ 1 8897
= 9201 9202
spec 56 252 1741
refl 9199
law 9205
subst 9203 8526 252 9204 9206
* 9138 1
+ 55 3498
= 9208 9209
+ 51 5
* 9211 1
+ 55 59
= 9212 9213
all 9214
spec 80 51 1741
spec 9215 127 9216
spec 9210 252 9217
subst 9196 9199 9197 9207 9218
subst 9196 9197 9002 9198 9219
= 7821 4182
= 531 1
= 1 4457
= 4457 1
+ 127 0
s 9225
= 4007 193
add0 127
law 9228
refl 9226
law 9230
subst 9227 9225 127 9229 9231
addS 127 0
law 9233
subst 9224 9226 420 9232 9234
refl 4455
law 9236
subst 9223 4455 420 9235 9237
subst 9222 4455 4443 4460 9238
refl 7790
law 9240
subst 9221 420 4443 9239 9241
subst 9193 9194 9002 9220 9242
refl 7791
law 9244
subst 9192 7790 9002 9243 9245
subst 9134 9174 9135 9191 9246
subst 9134 9135 9003 9173 9247
refl 9131
law 9249
subst 9133 7791 9003 9248 9250
= 8859 7827
spec 8369 1 8370
refl 8855
law 9254
subst 9252 8 13 9253 9255
subst 9001 9131 9004 9251 9256
subst 9001 9004 8895 9130 9257
refl 8856
law 9259
subst 9000 8855 8895 9258 9260
subst 8890 8896 8888 8998 9261
subst 8889 8856 8888 9262 9260
+ 8885 9011
+ 4943 127
+ 8899 9265
+ 17 9266
+ 9267 9014
= 9268 1
+ 2910 8884
+ 8881 9270
+ 1 9271
+ 5 9272
+ 691 9266
+ 8898 9274
+ 5 9275
+ 17 9276
= 9277 1
+ 5 9271
+ 1 9279
+ 17 9275
+ 5 9281
= 9282 8
= 9281 1
+ 5 9270
+ 8881 9285
+ 17 9274
+ 8898 9287
= 9288 8917
+ 17 2886
+ 691 25
= 9290 9291
+ 5 113
= 8951 9293
all 9294
spec 34 5 1741
spec 9295 2910 9296
spec 9292 8884 9297
refl 9286
law 9299
subst 9289 9285 8886 9298 9300
+ 17 8917
+ 8898 25
= 9302 9303
spec 9295 8881 9296
spec 9304 9270 9305
subst 9284 9286 8887 9301 9306
refl 9280
law 9308
subst 9283 9279 8887 9307 9309
spec 9295 1 9296
spec 32 9271 9311
subst 9278 9280 8888 9310 9312
+ 8884 9011
+ 5 9314
+ 9266 9014
+ 17 9316
= 9317 25
= 9316 1
+ 2910 8883
+ 8881 9320
+ 1 9321
+ 8882 9322
+ 691 9265
+ 8898 9324
+ 5 9325
+ 8899 9326
= 9327 1
+ 8882 9321
+ 1 9329
+ 8899 9325
+ 5 9331
= 9332 8
= 9331 1
+ 8882 9320
+ 8881 9335
+ 8899 9324
+ 8898 9337
= 9338 8917
+ 8899 2886
+ 8899 1
+ 691 9341
= 9340 9342
+ 8936 1
+ 5 9344
= 8939 9345
all 9346
spec 34 8882 1741
spec 9347 2910 9348
spec 9343 8883 9349
refl 9336
law 9351
subst 9339 9335 9270 9350 9352
+ 8899 8917
+ 8898 9341
= 9354 9355
spec 9347 8881 9348
spec 9356 9320 9357
subst 9334 9336 9271 9353 9358
refl 9330
law 9360
subst 9333 9329 9271 9359 9361
+ 8899 8
+ 5 9341
= 9363 9364
spec 9347 1 9348
spec 9365 9321 9366
subst 9328 9330 9272 9362 9367
+ 8883 9011
+ 8882 9369
+ 9265 9014
+ 8899 9371
= 9372 9341
= 9371 1
+ 2910 112
+ 8881 9375
+ 1 9376
+ 253 9377
+ 691 127
+ 8898 9379
+ 5 9380
+ 4943 9381
= 9382 1
+ 253 9376
+ 1 9384
+ 4943 9380
+ 5 9386
= 9387 8
= 9386 1
+ 253 9375
+ 8881 9390
+ 4943 9379
+ 8898 9392
= 9393 8917
+ 4943 2886
+ 691 8932
= 9395 9396
+ 5108 8
+ 5108 1
+ 5 9399
= 9398 9400
all 9401
spec 34 253 1741
spec 9402 2910 9403
spec 9397 112 9404
refl 9391
law 9406
subst 9394 9390 9320 9405 9407
+ 4943 8917
+ 8898 8932
= 9409 9410
spec 9402 8881 9403
spec 9411 9375 9412
subst 9389 9391 9321 9408 9413
refl 9385
law 9415
subst 9388 9384 9321 9414 9416
+ 4943 8
+ 5 8932
= 9418 9419
spec 9402 1 9403
spec 9420 9376 9421
subst 9383 9385 9322 9417 9422
+ 112 9011
+ 253 9424
+ 127 9014
+ 4943 9426
= 9427 8932
= 9426 1
+ 112 9010
+ 1 9430
+ 127 9013
+ 5 9432
= 9433 8
= 9432 1
+ 112 2910
+ 8881 9436
+ 127 691
+ 8898 9438
= 9439 8917
= 128 8999
spec 15 112 1741
spec 9441 2910 9442
refl 9437
law 9444
subst 9440 9436 9375 9443 9445
+ 127 8917
+ 8898 128
= 9447 9448
+ 252 8
+ 5 1501
= 9450 9451
all 9452
spec 34 112 1741
spec 9453 8881 9454
spec 9449 2910 9455
subst 9435 9437 9376 9446 9456
refl 9431
law 9458
subst 9434 9430 9376 9457 9459
spec 9453 1 9454
spec 4450 9010 9461
subst 9429 9431 9377 9460 9462
refl 9425
law 9464
subst 9428 9424 9377 9463 9465
+ 9265 1
+ 4943 128
= 9467 9468
+ 5108 5
+ 9470 1
= 9471 9398
all 9472
spec 23 253 1741
spec 9473 112 9474
spec 9469 9011 9475
subst 9374 9425 9378 9466 9476
subst 9374 9378 9322 9423 9477
refl 9370
law 9479
subst 9373 9369 9322 9478 9480
+ 9266 1
+ 8899 9467
= 9482 9483
spec 8941 8883 8942
spec 9484 9011 9485
subst 9319 9370 9323 9481 9486
subst 9319 9323 9272 9368 9487
refl 9315
law 9489
subst 9318 9314 9272 9488 9490
+ 9267 1
+ 17 9482
= 9492 9493
spec 8953 8884 8954
spec 9494 9011 9495
subst 9269 9315 9273 9491 9496
subst 9269 9273 8888 9313 9497
+ 8885 8619
+ 9267 8872
= 9500 9492
= 8872 1
* 9003 1
* 9007 5
= 9504 1
* 9002 1
+ 55 9506
* 9006 5
+ 218 9508
= 9509 1
+ 1 9506
+ 5 9508
= 9512 8
= 9508 1
* 8880 1
+ 9515 3498
* 8897 5
* 395 5
+ 9517 9518
= 9519 1
+ 8881 3498
+ 8898 9518
= 9522 8917
* 395 1
= 9524 4182
spec 66 252 1741
spec 9525 1 9526
refl 9521
law 9528
subst 9523 3498 2910 9527 9529
+ 1 9518
= 9519 9531
= 9517 1
* 127 2910
* 252 691
= 9535 1
* 4319 252
* 253 1
* 5 3498
= 9538 9539
spec 85 127 4315
spec 9540 252 9541
* 3493 252
* 4330 395
= 9544 4182
= 3498 2910
spec 66 127 1741
spec 9546 1 9547
refl 9543
law 9549
subst 9545 3493 4319 9548 9550
= 1 9544
* 9518 1
* 395 59
= 9553 9554
all 9555
spec 86 127 1741
spec 9556 1 9557
spec 4333 252 9558
subst 9552 9543 9534 9559 9550
subst 9536 9543 9537 9551 9560
subst 9536 9537 8881 9542 9561
* 127 3498
* 252 9518
= 9564 3498
refl 9563
law 9566
subst 9565 3498 2910 9527 9567
* 8897 1
* 252 9524
= 9569 9570
spec 9556 252 9557
spec 9571 1 9572
subst 9533 9563 9534 9568 9573
subst 9533 9534 8881 9562 9574
refl 9516
law 9576
subst 9532 9515 8881 9575 9577
subst 9520 9521 9010 9530 9578
* 9006 1
+ 9569 9524
= 9580 9581
* 9165 1
* 8935 1
+ 9584 59
= 9583 9585
all 9586
spec 80 8880 1741
spec 9587 252 9588
spec 9582 1 9589
subst 9514 9516 9010 9579 9590
refl 9511
law 9592
subst 9513 9506 9010 9591 9593
+ 1 9508
= 9509 9595
spec 56 1 1741
refl 9507
law 9598
subst 9596 55 1 9597 9599
subst 9510 9511 9011 9594 9600
* 9007 1
+ 55 9580
= 9602 9603
spec 9215 9002 9216
spec 9604 1 9605
subst 9505 9507 9011 9601 9606
= 8872 64
subst 9608 7791 9003 9248 8875
subst 9502 9503 9011 9607 9609
refl 9499
law 9611
subst 9501 8619 9011 9610 9612
+ 1 8872
= 8878 9614
= 8869 1
= 8869 8999
= 8868 1
= 8868 70
refl 8862
law 9620
subst 9619 7791 9003 9248 9621
subst 9618 9037 8892 9082 9622
refl 8863
law 9624
subst 9617 8862 8892 9623 9625
subst 9616 8920 8885 8957 9626
+ 8863 8619
refl 9628
law 9629
subst 9615 8863 8885 9627 9630
subst 8879 9499 9264 9613 9631
subst 8879 9264 8888 9498 9632
subst 8879 8888 8856 9263 9633
subst 8871 8619 17 8877 9634
subst 8861 8863 395 8867 9635
mp 8857 8858 9636
intro 9637
mp 8854 1741 9638
intro 9639
gen 9640
mp 8848 1741 9641
intro 9642
dne 9643
mp 8845 1741 9644
intro 9645
gen 9646
mp 667 8840 9647
intro 9648
dne 9649
mp 1041 8834 9650
intro 9651
intro 9652
intro 9653
gen 9654
gen 9655
gen 9656
gen 9657
gen 9658
mp 1051 8827 9659
intro 9660
+ 4003 17
* 422 9662
+ 112 9663
= 9664 1
* 1 355
* 17 112
* 1 9667
* 112 112
* 17 9669
* 1 9670
+ 17 9667
+ 5 9672
+ 9671 9673
+ 9668 9674
+ 9666 9675
+ 64 9676
* 5 9662
+ 9678 112
* 9679 420
+ 9680 17
= 1 9681
= 9681 1
+ 9671 9672
+ 9668 9684
+ 9666 9685
+ 64 9686
+ 9687 5
* 5 6101
* 112 127
* 5 9690
* 127 127
* 112 9692
* 5 9693
+ 112 9690
+ 9694 9695
+ 9691 9696
+ 9689 9697
+ 1307 9698
+ 9699 17
= 9700 1
+ 9686 5
+ 64 9702
+ 9698 17
+ 1307 9704
+ 1307 1
= 9705 9706
= 9704 1
+ 9685 5
+ 9666 9709
+ 9697 17
+ 9689 9711
+ 9689 1
= 9712 9713
= 9711 1
+ 9684 5
+ 9668 9716
+ 9696 17
+ 9691 9718
+ 9691 1
= 9719 9720
= 9718 1
+ 9672 5
+ 9671 9723
+ 9695 17
+ 9694 9725
+ 9694 1
= 9726 9727
= 9725 1
+ 5 9667
+ 17 9730
+ 112 25
+ 17 113
= 9732 9733
spec 4451 5 4452
spec 9734 9667 9735
+ 9667 5
+ 17 9737
+ 9690 17
+ 112 9739
= 9740 113
+ 9690 1
+ 1 9690
= 9742 9743
spec 15 9667 1741
spec 9744 5 9745
refl 9738
law 9747
subst 9741 9737 9730 9746 9748
+ 9695 1
+ 112 9742
= 9750 9751
spec 4470 9667 4471
spec 9752 5 9753
subst 9729 9738 9731 9749 9754
subst 9729 9731 9673 9736 9755
refl 9724
law 9757
subst 9728 9723 9673 9756 9758
+ 9696 1
+ 9694 9750
= 9760 9761
* 252 252
* 127 9763
* 17 9764
+ 9765 5
+ 9766 1
+ 9765 8
= 9767 9768
all 9769
spec 23 9671 1741
spec 9770 9672 9771
spec 9762 5 9772
subst 9722 9724 9674 9759 9773
refl 9717
law 9775
subst 9721 9716 9674 9774 9776
+ 9697 1
+ 9691 9760
= 9778 9779
* 17 8880
+ 9781 5
+ 9782 1
+ 9781 8
= 9783 9784
all 9785
spec 23 9668 1741
spec 9786 9684 9787
spec 9780 5 9788
subst 9715 9717 9675 9777 9789
refl 9710
law 9791
subst 9714 9709 9675 9790 9792
+ 9698 1
+ 9689 9778
= 9794 9795
* 17 1219
+ 9797 5
+ 9798 1
+ 9797 8
= 9799 9800
all 9801
spec 23 9666 1741
spec 9802 9685 9803
spec 9796 5 9804
subst 9708 9710 9676 9793 9805
refl 9703
law 9807
subst 9707 9702 9676 9806 9808
+ 9699 1
+ 1307 9794
= 9810 9811
+ 9737 1
+ 9667 8
= 9813 9814
all 9815
spec 23 64 1741
spec 9816 9686 9817
spec 9812 5 9818
subst 9701 9703 9677 9809 9819
= 9681 42
= 9680 1
+ 9668 17
+ 64 9823
* 9824 4387
+ 9691 112
+ 1307 9826
* 9827 4443
= 9828 1
+ 64 9666
+ 9830 9685
+ 1307 9689
+ 9832 1
+ 1307 9713
= 9833 9834
spec 9816 9666 9817
spec 9835 9685 9836
* 64 4387
* 9823 4387
+ 9838 9839
* 1307 4443
* 9826 4443
+ 9841 9842
= 9843 1
+ 9830 9839
+ 9832 9842
= 9846 9833
= 9842 1
+ 9668 9671
+ 9849 9672
+ 9691 9694
+ 9851 1
+ 9691 9727
= 9852 9853
spec 9786 9671 9787
spec 9854 9672 9855
* 9668 4387
* 17 4387
+ 9857 9858
* 9691 4443
* 112 4443
+ 9860 9861
= 9862 1
+ 9849 9858
+ 9851 9861
= 9865 9852
= 9861 1
+ 9050 9667
* 112 51
+ 9869 9690
= 9870 9743
spec 53 17 1741
refl 9868
law 9873
subst 9871 9050 17 9872 9874
* 112 304
+ 9869 882
= 9876 9877
* 127 8
+ 3568 3493
= 9879 9880
all 9881
spec 74 17 1741
spec 9882 51 9883
spec 9878 112 9884
subst 9867 9868 9672 9875 9885
refl 9864
law 9887
subst 9866 9858 9672 9886 9888
+ 1 9861
= 9862 9890
= 9860 1
* 9668 51
* 9668 112
+ 9893 9894
* 9691 51
* 9691 127
+ 9896 9897
= 9898 1
+ 9668 9894
+ 9691 9897
= 9901 9720
= 9897 1
* 9667 112
* 1 9904
* 9690 127
* 5 9906
= 9907 59
* 9690 1
* 112 3493
= 9909 9910
all 4329
spec 86 17 1741
spec 9912 112 9913
spec 9911 112 9914
refl 9905
law 9916
subst 9908 9904 9670 9915 9917
* 9691 1
* 5 9909
= 9919 9920
spec 85 9667 4315
spec 9921 112 9922
subst 9903 9905 9671 9918 9923
refl 9900
law 9925
subst 9902 9894 9671 9924 9926
+ 1 9897
= 9898 9928
spec 53 9668 1741
refl 9895
law 9931
subst 9929 9893 9668 9930 9932
subst 9899 9900 9849 9927 9933
* 9691 304
+ 9896 9919
= 9935 9936
* 9781 8
* 9781 5
* 9781 1
+ 9939 9940
= 9938 9941
all 9942
spec 74 9668 1741
spec 9943 51 9944
spec 9937 112 9945
subst 9892 9895 9849 9934 9946
refl 9859
law 9948
subst 9891 9857 9849 9947 9949
subst 9863 9864 9850 9889 9950
* 9826 1
+ 9919 882
= 9952 9953
* 9782 1
+ 9940 59
= 9955 9956
all 9957
spec 80 9668 1741
spec 9958 17 9959
spec 9954 4387 9960
subst 9848 9859 9850 9951 9961
subst 9848 9850 9685 9856 9962
refl 9845
law 9964
subst 9847 9839 9685 9963 9965
+ 1 9842
= 9843 9967
= 9841 1
* 64 51
* 64 112
+ 9970 9971
* 1307 51
* 1307 127
+ 9973 9974
= 9975 1
+ 64 9971
+ 1307 9974
= 9978 9706
* 1307 1
* 5 70
= 9980 9981
spec 85 5 4315
spec 9982 112 9983
refl 9977
law 9985
subst 9979 9971 9666 9984 9986
+ 1 9974
= 9975 9988
spec 53 64 1741
refl 9972
law 9991
subst 9989 9970 64 9990 9992
subst 9976 9977 9830 9987 9993
* 1307 304
+ 9973 9980
= 9995 9996
* 9667 8
* 9667 5
* 9667 1
+ 9999 10000
= 9998 10001
all 10002
spec 74 64 1741
spec 10003 51 10004
spec 9997 112 10005
subst 9969 9972 9830 9994 10006
refl 9840
law 10008
subst 9968 9838 9830 10007 10009
subst 9844 9845 9831 9966 10010
* 9827 1
+ 9980 9952
= 10012 10013
* 9737 1
+ 10000 59
= 10015 10016
all 10017
spec 80 64 1741
spec 10018 9823 10019
spec 10014 4387 10020
subst 9829 9840 9831 10011 10021
subst 9829 9831 9687 9837 10022
* 9824 329
* 9827 420
= 10025 10012
= 420 1
spec 9441 51 9442
= 1 4455
= 4455 1
= 9226 193
add0 112
law 10032
refl 4422
law 10034
subst 10031 4129 112 10033 10035
addS 112 0
law 10037
subst 10030 4422 329 10036 10038
refl 4418
law 10040
subst 10029 4418 329 10039 10041
subst 10027 4418 4387 10028 10042
refl 10024
law 10044
subst 10026 329 4387 10043 10045
* 1 420
= 9680 10047
= 9679 1
+ 64 9668
+ 10050 17
+ 1307 9691
+ 10052 1
+ 1307 9720
= 10053 10054
spec 9816 9668 9817
spec 10055 17 10056
= 9679 4414
= 9678 1
* 1 9730
* 5 25
+ 1307 59
= 10061 10062
spec 73 5 9100
spec 10063 9667 10064
= 9678 59
= 9662 1
= 9662 42
spec 4320 17 4321
refl 1020
law 10070
subst 10068 934 9667 10069 10071
subst 10067 9737 9730 9746 10072
refl 1023
law 10074
subst 10066 1020 9730 10073 10075
subst 10059 10060 10050 10065 10076
refl 1024
law 10078
subst 10058 1023 10050 10077 10079
subst 10049 10051 9824 10057 10080
refl 1025
law 10082
subst 10048 1024 9824 10081 10083
subst 9822 10024 9825 10046 10084
subst 9822 9825 9687 10023 10085
refl 1026
law 10087
subst 9821 1025 9687 10086 10088
subst 9683 9688 9677 9820 10089
subst 9682 1026 9677 10090 10088
+ 9671 9730
+ 9668 10092
+ 9666 10093
+ 64 10094
+ 17 10095
+ 17 9690
+ 9694 10097
+ 9691 10098
+ 9689 10099
+ 1307 10100
+ 112 10101
= 10102 1
+ 17 10094
+ 64 10104
+ 112 10100
+ 1307 10106
= 10107 9706
= 10106 1
+ 17 10093
+ 9666 10110
+ 112 10099
+ 9689 10112
= 10113 9713
= 10112 1
+ 17 10092
+ 9668 10116
+ 112 10098
+ 9691 10118
= 10119 9720
= 10118 1
+ 9671 9731
+ 112 10097
+ 9694 10123
= 10124 9727
refl 10122
law 10126
subst 10125 9731 9673 9736 10127
+ 112 9727
+ 9694 113
= 10129 10130
spec 4451 9671 4452
spec 10131 9730 10132
subst 10121 10122 9674 10128 10133
refl 10117
law 10135
subst 10120 10116 9674 10134 10136
+ 112 9720
+ 9691 113
= 10138 10139
spec 4451 9668 4452
spec 10140 10092 10141
subst 10115 10117 9675 10137 10142
refl 10111
law 10144
subst 10114 10110 9675 10143 10145
+ 112 9713
+ 9689 113
= 10147 10148
spec 4451 9666 4452
spec 10149 10093 10150
subst 10109 10111 9676 10146 10151
refl 10105
law 10153
subst 10108 10104 9676 10152 10154
+ 112 9706
+ 1307 113
= 10156 10157
spec 4451 64 4452
spec 10158 10094 10159
subst 10103 10105 9677 10155 10160
= 9664 113
= 9663 1
+ 1 798
+ 51 10164
* 10165 9730
+ 5 452
+ 51 10167
* 10168 10097
= 10169 1
+ 9666 9849
+ 64 10171
+ 9730 10172
+ 9689 9851
+ 1307 10174
+ 10097 10175
= 10176 1
+ 9671 9667
+ 9668 10178
+ 9666 10179
+ 64 10180
+ 5 10181
+ 9694 9690
+ 9691 10183
+ 9689 10184
+ 1307 10185
+ 17 10186
= 10187 1
+ 5 10180
+ 64 10189
+ 17 10185
+ 1307 10191
= 10192 9706
= 10191 1
+ 5 10179
+ 9666 10195
+ 17 10184
+ 9689 10197
= 10198 9713
= 10197 1
+ 5 10178
+ 9668 10201
+ 17 10183
+ 9691 10203
= 10204 9720
+ 17 9727
+ 9694 25
= 10206 10207
spec 9295 9671 9296
spec 10208 9667 10209
refl 10202
law 10211
subst 10205 10201 10092 10210 10212
+ 17 9720
+ 9691 25
= 10214 10215
spec 9295 9668 9296
spec 10216 10178 10217
subst 10200 10202 10093 10213 10218
refl 10196
law 10220
subst 10199 10195 10093 10219 10221
+ 17 9713
+ 9689 25
= 10223 10224
spec 9295 9666 9296
spec 10225 10179 10226
subst 10194 10196 10094 10222 10227
refl 10190
law 10229
subst 10193 10189 10094 10228 10230
+ 17 9706
+ 1307 25
= 10232 10233
spec 9295 64 9296
spec 10234 10180 10235
subst 10188 10190 10095 10231 10236
+ 9667 10172
+ 5 10238
+ 9690 10175
+ 17 10240
= 10241 25
= 10240 1
+ 9667 10171
+ 64 10244
+ 9690 10174
+ 1307 10246
= 10247 9706
= 10246 1
+ 9667 9849
+ 9666 10250
+ 9690 9851
+ 9689 10252
= 10253 9713
= 10252 1
+ 9667 9671
+ 9668 10256
+ 9690 9694
+ 9691 10258
= 10259 9720
spec 9744 9671 9745
refl 10257
law 10262
subst 10260 10256 10178 10261 10263
+ 9690 9720
+ 9691 9742
= 10265 10266
+ 8880 8
+ 8880 1
+ 5 10269
= 10268 10270
all 10271
spec 34 9667 1741
spec 10272 9668 10273
spec 10267 9671 10274
subst 10255 10257 10179 10264 10275
refl 10251
law 10277
subst 10254 10250 10179 10276 10278
+ 9690 9713
+ 9689 9742
= 10280 10281
spec 10272 9666 10273
spec 10282 9849 10283
subst 10249 10251 10180 10279 10284
refl 10245
law 10286
subst 10248 10244 10180 10285 10287
+ 9690 9706
+ 1307 9742
= 10289 10290
spec 10272 64 10273
spec 10291 10171 10292
subst 10243 10245 10181 10288 10293
refl 10239
law 10295
subst 10242 10238 10181 10294 10296
+ 10097 1
+ 17 9742
= 10298 10299
spec 8953 9667 8954
spec 10300 10172 10301
subst 10177 10239 10182 10297 10302
subst 10177 10182 10095 10237 10303
* 51 9730
* 10164 9730
+ 10305 10306
* 51 10097
* 10167 10097
+ 10308 10309
= 10310 1
+ 9730 10306
+ 10097 10309
= 10313 10298
= 10309 1
+ 9666 9671
+ 10050 10316
+ 9689 9694
+ 10052 10318
= 10319 1
+ 9668 10316
+ 64 10321
+ 9691 10318
+ 1307 10323
= 10324 9706
+ 9691 9713
+ 9689 9720
= 10326 10327
+ 9781 1
+ 5 10329
= 9784 10330
all 10331
spec 34 9668 1741
spec 10332 9666 10333
spec 10328 9671 10334
refl 10322
law 10336
subst 10325 10321 10171 10335 10337
spec 10055 10316 10056
subst 10320 10322 10172 10338 10339
* 798 9730
+ 10060 10341
* 5 10097
* 452 10097
+ 10343 10344
= 10345 1
+ 10050 10341
+ 10052 10344
= 10348 10053
= 10344 1
* 798 5
* 798 9667
+ 10351 10352
* 452 17
* 452 9690
+ 10354 10355
= 10356 1
+ 9666 10352
+ 9689 10355
= 10359 9713
= 10355 1
* 112 9667
* 1 10362
* 127 9690
* 5 10364
= 10365 59
= 10364 1
* 934 112
* 4003 127
= 10369 4319
refl 10368
law 10371
subst 10370 934 9667 10069 10372
= 1 10369
* 4003 1
* 127 882
= 10375 10376
spec 4334 17 4335
spec 10377 112 10378
subst 10374 10368 10362 10379 10372
subst 10367 10368 9904 10373 10380
subst 10367 9904 9670 9915 10381
refl 10363
law 10383
subst 10366 10362 9670 10382 10384
spec 4314 9667 4316
subst 10361 10363 9671 10385 10386
refl 10358
law 10388
subst 10360 10352 9671 10387 10389
+ 1 10355
= 10356 10391
= 10354 1
* 1 148
* 5 146
= 10395 59
spec 4320 5 4321
refl 10394
law 10398
subst 10396 148 355 10397 10399
spec 4314 5 4316
subst 10393 10394 9666 10400 10401
refl 10353
law 10403
subst 10392 10351 9666 10402 10404
subst 10357 10358 10316 10390 10405
* 452 25
+ 10354 4312
= 10407 10408
* 5676 8
* 5676 5
* 5676 1
+ 10411 10412
= 10410 10413
all 10414
spec 74 798 1741
spec 10415 5 10416
spec 10409 9667 10417
subst 10350 10353 10316 10406 10418
refl 10347
law 10420
subst 10349 10341 10316 10419 10421
+ 1 10344
= 10345 10423
refl 10342
law 10425
subst 10424 10060 10050 10065 10426
subst 10346 10347 10317 10422 10427
* 10167 1
+ 59 4312
= 10429 10430
spec 79 798 9126
spec 10431 9730 10432
subst 10315 10342 10317 10428 10433
subst 10315 10317 10172 10340 10434
refl 10312
law 10436
subst 10314 10306 10172 10435 10437
+ 1 10309
= 10310 10439
= 10308 1
* 51 9667
+ 218 10442
* 51 9690
+ 6266 10444
= 10445 1
+ 5 10442
+ 17 10444
= 10448 25
spec 56 9667 1741
refl 10447
law 10451
subst 10449 10442 9667 10450 10452
+ 1 10444
= 10445 10454
spec 56 5 1741
refl 10443
law 10457
subst 10455 218 5 10456 10458
subst 10446 10447 9730 10453 10459
* 51 25
+ 6266 55
= 10461 10462
* 51 8
+ 218 55
= 10464 10465
all 10466
spec 74 51 1741
spec 10467 5 10468
spec 10463 9667 10469
subst 10441 10443 9730 10460 10470
refl 10307
law 10472
subst 10440 10305 9730 10471 10473
subst 10311 10312 10173 10438 10474
* 10168 1
+ 55 10429
= 10476 10477
spec 9215 10164 9216
spec 10478 9730 10479
subst 10170 10307 10173 10475 10480
subst 10170 10173 10095 10304 10481
* 10165 1020
* 10168 9662
= 10484 10476
refl 10483
law 10486
subst 10485 1020 9730 10073 10487
* 1 9662
= 9663 10489
= 422 1
+ 10164 51
+ 10167 51
= 10493 1
+ 51 798
+ 1 10495
+ 5 304
+ 51 8
= 10497 10498
spec 34 1 1741
spec 33 51 10500
spec 10499 798 10501
+ 798 51
+ 1 10503
+ 452 51
+ 5 10505
= 10506 8
+ 1 452
= 5671 10508
spec 15 798 1741
spec 10509 51 10510
refl 10504
law 10512
subst 10507 10503 10495 10511 10513
+ 10167 1
+ 5 5671
= 10515 10516
spec 22 798 8995
spec 10517 51 10518
subst 10494 10504 10496 10514 10519
subst 10494 10496 10165 10502 10520
s 10164
= 1 10493
+ 10164 0
s 10524
+ 10167 0
s 10526
= 10527 193
add0 10164
law 10529
refl 10525
law 10531
subst 10528 10524 10164 10530 10532
addS 10164 0
law 10534
subst 10494 10525 10522 10533 10535
refl 10492
law 10537
subst 10523 10492 10522 10536 10538
= 422 193
= 421 1
* 4387 1
* 4443 5
= 10543 1
+ 55 882
+ 218 3568
= 10546 1
+ 1 882
+ 5 3568
= 10549 8
refl 10548
law 10551
subst 10550 882 798 4322 10552
+ 1 3568
= 10546 10554
refl 10545
law 10556
subst 10555 55 1 9597 10557
subst 10547 10548 10164 10553 10558
* 4443 1
+ 55 3493
= 10560 10561
spec 9215 112 9216
spec 10562 1 10563
subst 10544 10545 10164 10559 10564
= 421 64
refl 616
law 10567
subst 10566 329 4387 10043 10568
subst 10541 10542 10164 10565 10569
refl 1019
law 10571
subst 10540 616 10164 10570 10572
subst 10491 10522 10492 10539 10573
subst 10491 10492 10165 10521 10574
refl 1021
law 10576
subst 10490 1019 10165 10575 10577
subst 10163 10483 10166 10488 10578
subst 10163 10166 10095 10482 10579
refl 1022
law 10581
subst 10162 1021 10095 10580 10582
subst 9665 10096 9677 10161 10583
subst 9665 9677 1026 10091 10584
gen 10585
gen 10586
gen 10587
gen 10588
mp 1031 9661 10589
intro 10590
imp 1000 8396
all 10592
imp 10593 89
all 10594
imp 10595 89
imp 204 10596
all 10597
spec 10597 1 1741
spec 92 1 1741
mp 92 10599 10600
intro 10601
imp 628 8396
all 10603
imp 10604 89
all 10605
imp 10606 89
imp 292 10607
imp 10597 10608
all 10609
= 7 0
imp 10611 89
all 10612
imp 10613 89
imp 10614 1009
all 10615
imp 10616 89
all 10617
imp 10618 89
imp 97 10619
ind 10597
* 6 112
s 10622
* 10623 1
* 238 0
s 10625
= 10624 10626
imp 10627 89
all 10628
imp 10629 89
imp 10614 10630
all 10631
spec 10617 0 1741
spec 181 1 1741
imp 97 186
imp 236 10635
imp 108 2493
imp 1582 10637
all 10638
spec 125 193 1741
spec 10639 0 10640
spec 10636 1 10641
mp 10614 10642 1741
mp 97 10643 5192
mp 180 10634 10644
intro 10645
dne 10646
intro 10647
gen 10648
mp 10632 10633 10649
intro 10650
intro 10651
mp 10620 10621 10652
spec 8332 5 8333
mp 102 10654 8335
mp 292 10655 1741
mp 204 1741 10656
= 7 420
imp 10658 89
all 10659
imp 10660 89
* 7822 17
s 10662
= 8406 10663
imp 10664 89
all 10665
imp 10666 89
imp 10661 10667
all 10668
imp 10669 89
all 10670
imp 10671 89
* 961 5
= 10673 8620
imp 10674 89
all 10675
imp 10676 89
imp 10677 89
all 10678
= 113 112
imp 10680 89
all 10681
imp 10682 89
* 1071 5
= 10684 8632
imp 10685 89
all 10686
imp 10687 89
imp 10688 89
all 10689
imp 10690 89
imp 5294 10691
imp 8562 10692
imp 7820 10693
imp 1487 10694
imp 2116 7866
imp 308 10696
all 10697
* 1148 5
s 8658
= 10699 10700
imp 10701 89
all 10702
imp 10703 89
imp 10704 89
all 10705
imp 10706 89
imp 292 10707
imp 7943 10708
imp 10698 10709
imp 2154 10710
all 10711
= 59 400
imp 10713 89
all 10714
imp 10715 89
imp 562 10716
imp 308 10717
all 10718
* 1180 5
* 7076 1
s 10721
= 10720 10722
imp 10723 89
all 10724
imp 10725 89
imp 10726 89
all 10727
imp 10728 89
imp 292 10729
imp 956 10730
imp 10719 10731
imp 2258 10732
all 10733
all 10734
spec 977 112 1741
spec 10735 17 10736
spec 10712 17 10737
spec 10695 5 10738
mp 945 10739 1741
mp 952 10740 1741
spec 92 17 1741
mp 10683 10741 10742
mp 1201 10743 1741
= 7 531
imp 10745 89
all 10746
imp 10747 89
* 8763 17
s 10749
= 8795 10750
imp 10751 89
all 10752
imp 10753 89
imp 10748 10754
all 10755
imp 10756 89
all 10757
imp 10758 89
= 7 748
imp 10760 89
all 10761
imp 10762 89
* 8082 1
* 8113 17
s 10765
= 10764 10766
imp 10767 89
all 10768
imp 10769 89
imp 10763 10770
all 10771
imp 10772 89
all 10773
imp 10774 89
* 127 10750
+ 10776 17
* 8763 10777
s 10778
= 8795 10779
imp 10780 89
all 10781
imp 10782 89
imp 10748 10783
all 10784
* 17 8620
+ 10786 1
spec 10773 10787 1741
* 1180 1
= 10789 5
imp 10790 89
all 10791
imp 10792 89
s 8872
* 8460 10794
* 112 10794
+ 10796 5
* 7822 10797
s 10798
= 1 10779
* 8763 1
s 10801
* 127 10802
+ 10803 1
* 8763 10804
s 10805
* 8765 10802
= 10806 10807
* 8113 1
s 10809
* 5 10810
+ 10811 1
* 8113 10812
s 10813
* 8113 5
s 10815
* 10816 10810
= 10814 10817
all 10818
spec 988 7822 1741
spec 10819 112 10820
spec 10808 5 10821
refl 10799
law 10823
subst 10800 10799 10795 10822 10824
= 1 127
imp 10826 89
* 8765 10750
= 8795 10828
imp 10829 89
all 10830
imp 10831 89
* 8113 252
s 10833
= 10789 10834
imp 10835 89
all 10836
imp 10837 89
* 10834 5
= 10789 10839
imp 10840 89
all 10841
imp 10842 89
imp 10838 10843
= 8715 17
imp 10845 89
all 10846
imp 10847 89
= 8715 69
imp 10849 89
all 10850
imp 10851 89
imp 10848 10852
all 10853
* 193 395
s 10855
spec 893 10856 1741
spec 10854 8460 10857
spec 10844 10794 10858
= 10764 10834
imp 10860 89
all 10861
imp 10862 89
imp 8792 10863
spec 10864 1 1741
spec 210 1 1741
spec 209 127 10866
spec 896 1 1741
spec 895 127 10868
mp 10748 10869 1741
mp 1556 10867 10870
mp 10827 10871 1741
mp 2658 10865 10872
mp 8799 10859 10873
mp 10832 1741 10874
intro 10875
* 8113 112
s 10877
* 10834 10878
= 10764 10879
imp 10880 89
all 10881
imp 10882 89
subst 2666 1 127 1741 2736
* 748 400
s 10885
* 10886 1
= 10887 5
imp 10888 89
all 10889
imp 10890 89
* 10794 8460
= 1 10828
* 8765 1
* 1 8765
= 10894 10895
spec 66 8460 1741
spec 10896 10794 10897
refl 10795
law 10899
subst 10893 10795 10892 10898 10900
* 7046 1
= 10902 10750
imp 10903 89
all 10904
imp 10905 89
= 10887 10878
imp 10907 89
all 10908
imp 10909 89
* 10878 5
= 10887 10911
imp 10912 89
all 10913
imp 10914 89
imp 10910 10915
* 2187 511
s 10917
* 10918 1
= 10919 17
imp 10920 89
all 10921
imp 10922 89
= 10919 69
imp 10924 89
all 10925
imp 10926 89
imp 10923 10927
all 10928
spec 893 7017 1741
spec 10929 10794 10930
spec 10916 8460 10931
* 7017 17
= 10933 10794
spec 10904 17 1741
mp 10934 10935 1741
intro 10936
mp 10906 10932 10937
subst 10891 10892 10795 10901 10938
subst 10883 127 1 10884 10939
mp 10832 1741 10940
intro 10941
mp 10827 10876 10942
intro 10943
dne 10944
subst 10793 10795 10799 10825 10945
intro 10946
gen 10947
mp 10785 10788 10948
intro 10949
mp 10775 1741 10950
intro 10951
gen 10952
mp 10676 1741 10953
intro 10954
dne 10955
mp 10759 1741 10956
intro 10957
gen 10958
mp 10679 10744 10959
intro 10960
dne 10961
mp 10672 1741 10962
intro 10963
gen 10964
mp 10595 10657 10965
intro 10966
dne 10967
intro 10968
intro 10969
gen 10970
mp 10610 10653 10971
mp 10598 10602 10972
intro 10973
intro 10974
gen 10975
gen 10976
mp 1018 10591 10977
intro 10978
s 148
* 17 10980
+ 10981 5
* 112 10982
s 10983
= 10984 1
* 17 17
* 5 10986
* 1 10987
+ 5078 1307
+ 10988 10989
+ 51 10990
s 934
* 10992 10980
= 1 10993
= 10993 1
+ 51 1307
+ 51 5078
* 10996 10997
+ 51 9667
+ 51 355
* 10999 11000
= 11001 1
+ 10988 1307
+ 10997 11003
* 5 9670
+ 11005 9667
+ 11000 11006
= 11007 1
+ 5078 11003
+ 51 11009
+ 355 11006
+ 51 11011
= 11012 304
+ 11005 1
+ 355 11014
+ 355 1
+ 11005 11016
= 11015 11017
+ 6101 8
+ 6101 1
+ 5 11020
= 11019 11021
all 11022
spec 34 5078 1741
spec 11023 10988 11024
spec 11018 1307 11025
refl 11010
law 11027
subst 11013 11009 10990 11026 11028
+ 11000 1
+ 51 11016
= 11030 11031
+ 9211 1
= 11033 10498
all 11034
spec 23 51 1741
spec 11035 5078 11036
spec 11032 11003 11037
subst 11008 11010 10991 11029 11038
* 51 10997
* 1307 10997
+ 11040 11041
* 51 11000
* 9667 11000
+ 11043 11044
= 11045 1
+ 10997 11041
+ 11000 11044
= 11048 11030
= 11044 1
+ 1307 10988
+ 9667 1
+ 1 9667
= 11052 11053
spec 15 1307 1741
spec 11054 10988 11055
* 1307 5078
+ 9973 11057
* 9667 51
* 9667 355
+ 11059 11060
= 11061 1
+ 1307 11057
+ 9667 11060
= 11064 11052
= 11060 1
* 1 10986
* 5 11067
* 5 9669
* 17 11069
= 11070 1
* 64 10986
spec 9982 10986 9983
* 59 10986
* 69 9669
* 1 9669
= 11075 11076
= 70 5078
spec 66 5 1741
spec 11078 1 11079
refl 11074
law 11081
subst 11077 59 64 11080 11082
= 1 11075
* 148 1
* 112 59
= 11085 11086
all 11087
spec 86 5 1741
spec 11088 1 11089
spec 84 10986 11090
subst 11084 11074 11068 11091 11082
subst 11071 11074 11072 11083 11092
subst 11071 11072 10988 11073 11093
* 17 5078
* 5 11095
* 112 355
* 17 11097
= 11098 70
= 11097 1
* 5078 17
* 355 1
* 5 882
= 11102 11103
spec 85 17 4315
spec 11104 17 11105
* 70 17
* 148 112
= 11108 798
= 882 798
spec 66 17 1741
spec 11110 1 11111
refl 11107
law 11113
subst 11109 70 5078 11112 11114
= 1 11108
spec 9912 1 9913
spec 11087 17 11117
subst 11116 11107 11095 11118 11114
subst 11100 11107 11101 11115 11119
subst 11100 11101 11067 11106 11120
refl 11096
law 11122
subst 11099 11095 11067 11121 11123
* 17 882
= 10000 11125
spec 11088 17 11089
spec 11126 5078 11127
subst 11066 11096 11068 11124 11128
subst 11066 11068 10988 11094 11129
refl 11063
law 11131
subst 11065 11057 10988 11130 11132
+ 1 11060
= 11061 11134
spec 53 1307 1741
refl 11058
law 11137
subst 11135 9973 1307 11136 11138
subst 11062 11063 11051 11133 11139
* 9667 304
+ 11059 10000
= 11141 11142
* 9690 8
* 9690 5
+ 11145 9909
= 11144 11146
all 11147
spec 74 1307 1741
spec 11148 51 11149
spec 11143 5078 11150
subst 11050 11058 11051 11140 11151
subst 11050 11051 11003 11056 11152
refl 11047
law 11154
subst 11049 11041 11003 11153 11155
+ 1 11044
= 11045 11157
= 11043 1
* 51 51
* 51 5078
+ 11160 11161
* 51 355
+ 11160 11163
= 11164 1
+ 51 11161
+ 51 11163
= 11167 304
spec 56 5078 1741
refl 11166
law 11170
subst 11168 11161 5078 11169 11171
+ 1 11163
= 11164 11173
spec 56 51 1741
refl 11162
law 11176
subst 11174 11160 51 11175 11177
subst 11165 11166 10997 11172 11178
* 51 304
+ 11160 55
= 11180 11181
spec 10467 51 10468
spec 11182 5078 11183
subst 11159 11162 10997 11179 11184
refl 11042
law 11186
subst 11158 11040 10997 11185 11187
subst 11046 11047 11004 11156 11188
* 10999 1
+ 55 10000
= 11190 11191
spec 9215 1307 9216
spec 11192 10997 11193
subst 11002 11042 11004 11189 11194
subst 11002 11004 10991 11039 11195
* 10996 979
* 10999 10980
= 11198 11190
= 10980 1
+ 5078 51
+ 1 355
= 11016 11202
spec 15 5078 1741
spec 11203 51 11204
s 5078
+ 355 51
= 1 11207
= 11207 1
+ 5078 0
s 11210
+ 355 0
s 11212
= 11213 193
add0 5078
law 11215
refl 11211
law 11217
subst 11214 11210 5078 11216 11218
addS 5078 0
law 11220
subst 11209 11211 11206 11219 11221
refl 11201
law 11223
subst 11208 11201 11206 11222 11224
= 10980 193
refl 979
law 11227
subst 11226 70 5078 11112 11228
subst 11200 11206 11201 11225 11229
subst 11200 11201 10997 11205 11230
refl 11197
law 11232
subst 11199 979 10997 11231 11233
* 1 10980
= 10993 11235
= 10992 1
+ 1307 51
spec 11054 51 11055
s 1307
+ 9667 51
= 1 11241
= 11241 1
+ 1307 0
s 11244
+ 9667 0
s 11246
= 11247 193
add0 1307
law 11249
refl 11245
law 11251
subst 11248 11244 1307 11250 11252
addS 1307 0
law 11254
subst 11243 11245 11240 11253 11255
refl 11238
law 11257
subst 11242 11238 11240 11256 11258
= 10992 193
spec 11110 5 11111
refl 984
law 11262
subst 11260 69 1307 11261 11263
subst 11237 11240 11238 11259 11264
subst 11237 11238 10996 11239 11265
refl 985
law 11267
subst 11236 984 10996 11266 11268
subst 10995 11197 10998 11234 11269
subst 10995 10998 10991 11196 11270
subst 10994 985 10991 11271 11268
+ 10990 51
+ 355 9667
+ 11005 11274
+ 11275 51
= 11276 1
+ 51 10989
+ 10988 11278
+ 11005 304
+ 51 11014
= 11280 11281
* 17 9693
+ 11283 8
+ 11283 1
+ 5 11285
= 11284 11286
all 11287
spec 34 10988 1741
spec 11288 51 11289
spec 11282 10989 11290
+ 10989 51
+ 10988 11292
+ 11274 51
+ 11005 11294
= 11295 11014
= 11294 1
+ 5078 10996
+ 355 304
= 11299 11031
spec 11023 51 11024
spec 11300 1307 11301
+ 5078 11238
+ 355 11241
= 11304 11016
refl 11303
law 11306
subst 11305 11238 10996 11239 11307
+ 11274 1
+ 355 11052
= 11309 11310
+ 6101 5
+ 11312 1
= 11313 11019
all 11314
spec 23 5078 1741
spec 11315 1307 11316
spec 11311 51 11317
subst 11297 11303 11298 11308 11318
subst 11297 11298 11278 11302 11319
refl 11293
law 11321
subst 11296 11292 11278 11320 11322
+ 11275 1
+ 11005 11309
= 11324 11325
+ 11283 5
+ 11327 1
= 11328 11284
all 11329
spec 23 10988 1741
spec 11330 10989 11331
spec 11326 51 11332
subst 11277 11293 11279 11323 11333
subst 11277 11279 10991 11291 11334
s 10990
= 1 11276
+ 10990 0
s 11338
+ 11275 0
s 11340
= 11341 193
add0 10990
law 11343
refl 11339
law 11345
subst 11342 11338 10990 11344 11346
addS 10990 0
law 11348
subst 11277 11339 11336 11347 11349
refl 11273
law 11351
subst 11337 11273 11336 11350 11352
= 10984 193
= 10983 1
* 1 1307
+ 11356 5
+ 1 11357
* 17 11358
* 5 9667
+ 11360 17
+ 5 11361
* 112 11362
= 11363 1
* 17 11357
+ 70 11365
* 112 11361
+ 148 11367
= 11368 1
+ 5078 11365
+ 355 11367
= 11371 11016
= 11367 1
* 17 11356
+ 11374 69
* 112 11360
+ 11376 934
= 11377 1
+ 10988 69
+ 11005 934
= 11380 11014
refl 11379
law 11382
subst 11381 69 1307 11261 11383
+ 1 934
= 11377 11385
= 11376 1
* 17 1307
* 1 11388
* 5 10362
= 11390 59
= 10362 1
* 1307 17
spec 11126 17 11127
* 69 17
= 10368 798
refl 11395
law 11397
subst 11396 69 1307 11261 11398
= 1 10368
* 934 1
* 112 70
= 11401 11402
spec 9912 5 9913
spec 11403 17 11404
subst 11400 11395 11388 11405 11398
subst 11392 11395 11393 11399 11406
subst 11392 11393 10987 11394 11407
refl 11389
law 11409
subst 11391 11388 10987 11408 11410
* 5078 1307
spec 11104 1307 11105
* 70 1307
* 148 9667
= 11415 9668
refl 11414
law 11417
subst 11416 70 5078 11112 11418
= 1 11415
spec 11087 1307 11117
subst 11420 11414 11374 11421 11418
subst 11387 11414 11412 11419 11422
subst 11387 11412 11389 11413 11423
subst 11387 11389 10988 11411 11424
refl 11375
law 11426
subst 11386 11374 10988 11425 11427
subst 11378 11379 11003 11384 11428
+ 11360 1
* 112 11430
+ 11376 882
= 11431 11432
spec 9882 11356 9883
spec 11433 5 11434
subst 11373 11375 11003 11429 11435
refl 11370
law 11437
subst 11372 11365 11003 11436 11438
+ 1 11367
= 11368 11440
refl 11366
law 11442
subst 11441 70 5078 11112 11443
subst 11369 11370 11009 11439 11444
spec 9882 1 9883
spec 9063 11357 11446
subst 11364 11366 11009 11445 11447
subst 11364 11009 10990 11026 11448
= 10983 882
= 10982 1
+ 11357 1
+ 11361 5
= 11453 1
+ 11356 13
+ 11360 8
+ 5 11430
= 11456 11457
* 17 9690
+ 11459 8
+ 11459 1
+ 5 11461
= 11460 11462
all 11463
spec 34 11356 1741
spec 11464 1 11465
spec 11458 5 11466
+ 11356 8
+ 11360 18
= 11469 11430
refl 11468
law 11471
subst 11470 8 13 9253 11472
+ 11361 1
+ 11360 25
= 11474 11475
+ 11459 5
+ 11477 1
= 11478 11460
all 11479
spec 23 11356 1741
spec 11480 5 11481
spec 11476 1 11482
subst 11454 11468 11455 11473 11483
subst 11454 11455 11358 11467 11484
= 10982 13
= 10981 1
* 5 10997
* 17 11000
= 11489 1
+ 5 11356
spec 8369 11356 8370
* 5 5078
+ 9047 11493
* 17 355
+ 9050 11495
= 11496 1
+ 5 11493
+ 17 11495
= 11499 25
= 11495 1
* 64 17
spec 9982 17 9983
* 59 17
* 69 112
= 11505 798
refl 11504
law 11507
subst 11506 59 64 11080 11508
= 1 11505
spec 84 17 11090
subst 11510 11504 11493 11511 11508
subst 11501 11504 11502 11509 11512
subst 11501 11502 11356 11503 11513
refl 11498
law 11515
subst 11500 11493 11356 11514 11516
+ 1 11495
= 11496 11518
refl 11494
law 11520
subst 11519 9047 5 4096 11521
subst 11497 11498 11491 11517 11522
spec 9079 5078 9080
subst 11490 11494 11491 11523 11524
subst 11490 11491 11357 11492 11525
= 10981 70
refl 980
law 11528
subst 11527 979 10997 11231 11529
subst 11487 11488 11357 11526 11530
refl 981
law 11532
subst 11486 980 11357 11531 11533
subst 11451 11452 11358 11485 11534
refl 982
law 11536
subst 11450 981 11358 11535 11537
subst 11355 11359 10990 11449 11538
refl 983
law 11540
subst 11354 982 10990 11539 11541
subst 10985 11336 11273 11353 11542
subst 10985 11273 10991 11335 11543
subst 10985 10991 985 11272 11544
gen 11545
gen 11546
gen 11547
mp 989 10979 11548
intro 11549
* 6367 5
* 7017 1
s 11552
= 11551 11553
imp 11554 89
all 11555
imp 11556 89
imp 11557 89
all 11558
imp 11559 89
= 58 252
imp 11561 89
all 11562
spec 7819 193 1741
spec 483 1 1741
mp 483 11564 11565
= 113 127
imp 11567 89
all 11568
imp 11569 89
imp 1117 186
imp 7666 11571
spec 10639 17 10640
spec 11572 112 11573
+ 193 5
= 11575 17
spec 998 5 1741
+ 6 17
= 11578 1
+ 51 13
+ 168 5
= 1 11581
= 11581 1
+ 4385 5
= 11584 1
+ 51 18
= 11586 304
refl 10498
law 11588
subst 11587 8 13 9253 11589
+ 4385 1
+ 51 25
= 11591 11592
spec 11035 5 11036
spec 11593 1 11594
subst 11585 10498 11580 11590 11595
= 11581 13
= 168 1
+ 5 51
spec 8369 51 8370
= 1 4413
= 4413 1
+ 5 0
s 11603
= 4421 193
add0 5
law 11606
refl 11604
law 11608
subst 11605 11603 5 11607 11609
addS 5 0
law 11611
subst 11602 11604 6 11610 11612
refl 11599
law 11614
subst 11601 11599 6 11613 11615
subst 11598 11599 9211 11600 11616
refl 7
law 11618
subst 11597 6 9211 11617 11619
subst 11583 11033 11580 11596 11620
subst 11582 7 11580 11621 11619
+ 304 5
spec 11035 1 11036
spec 11034 5 11624
= 11578 42
= 6 1
+ 1 51
spec 15 1 1741
spec 14 51 11629
= 1 11599
= 11599 1
+ 1 0
s 11633
= 11604 193
add0 1
law 11636
refl 11634
law 11638
subst 11635 11633 1 11637 11639
addS 1 0
law 11641
subst 11632 11634 193 11640 11642
refl 11628
law 11644
subst 11631 11628 193 11643 11645
subst 11627 11628 304 11630 11646
refl 11575
law 11648
subst 11626 193 304 11647 11649
subst 11579 11623 11580 11625 11650
subst 11579 11580 7 11622 11651
subst 11579 7 17 1741 11652
mp 11576 11577 11653
intro 11654
mp 1000 11574 11655
mp 11570 11656 1741
mp 5294 11566 11657
* 7964 5
s 10902
= 11659 11660
imp 11661 89
all 11662
imp 11663 89
imp 11664 89
all 11665
imp 11666 89
* 6367 1
* 6366 6366
* 6366 11669
s 11670
= 11668 11671
imp 11672 89
all 11673
= 304 6366
imp 11675 89
all 11676
imp 11677 89
spec 932 957 1741
= 304 421
imp 11680 89
all 11681
imp 11682 89
imp 308 11683
imp 8566 11684
spec 816 168 1741
spec 11685 252 11686
mp 5536 11687 8597
mp 2154 11688 1741
mp 11678 11679 11689
* 531 400
s 11691
* 11692 5
s 10887
= 11693 11694
imp 11695 89
all 11696
imp 11697 89
imp 11698 89
all 11699
imp 11700 89
* 420 17
* 420 7963
* 11702 11703
+ 11704 5
* 7964 11705
= 11706 11660
imp 11707 89
all 11708
imp 11709 89
* 329 6366
* 3635 11711
+ 11712 1
spec 11699 11713 1741
* 6367 11713
* 7017 11712
s 11716
= 11715 11717
spec 11708 11712 1741
= 11706 1
* 6367 11712
+ 11721 11668
* 7964 11704
+ 11723 11659
= 11724 1
+ 11721 11671
* 7963 7963
* 7963 11727
s 11728
+ 11723 11729
= 11730 1
* 1070 11712
s 11732
+ 11721 11733
* 6930 11704
s 11735
+ 11723 11736
= 11737 1
+ 6367 1070
* 11739 11712
s 11740
+ 7964 6930
* 11742 11704
s 11743
* 1 11704
s 11745
= 11744 11746
= 1 7046
= 7046 1
+ 329 168
* 11750 395
s 11751
+ 420 329
* 11753 309
s 11754
= 11755 1
+ 6366 1070
s 11757
= 1 11742
+ 7964 1
+ 7963 1
s 11761
= 11760 11762
spec 11 6366 1741
spec 11763 1070 11764
refl 11739
law 11766
subst 11759 11739 11758 11765 11767
= 11755 193
* 11753 1
+ 600 616
= 11770 11771
+ 531 5
* 11773 1
* 531 1
+ 11775 59
= 11774 11776
all 11777
spec 80 329 1741
spec 11778 168 11779
spec 11772 395 11780
refl 11752
law 11782
subst 11769 11751 11757 11781 11783
subst 11756 11758 11739 11768 11784
s 4205
= 7046 11786
+ 329 17
s 11788
= 1 11753
addS 329 17
law 11791
refl 11750
law 11793
subst 11790 11750 11789 11792 11794
= 531 193
+ 420 112
= 1 11797
refl 11788
law 11799
subst 11798 11788 127 1741 11800
refl 420
law 11802
subst 11796 127 11788 11801 11803
subst 9222 11789 11750 11795 11804
refl 7017
law 11806
subst 11787 420 11750 11805 11807
subst 11749 11752 11739 11785 11808
subst 11748 7017 11739 11809 11807
refl 11741
law 11811
subst 11747 11739 7017 11810 11812
+ 11721 11732
s 11814
+ 11723 11735
s 11816
= 11817 193
= 1 11743
* 11742 1
* 7964 1
* 6930 1
+ 11821 11822
= 11820 11823
+ 11692 5
* 11825 1
* 11692 1
+ 11827 59
= 11826 11828
all 11829
spec 80 6367 1741
spec 11830 1070 11831
spec 11824 11712 11832
refl 11740
law 11834
subst 11819 11740 11814 11833 11835
refl 11815
law 11837
subst 11818 11814 11740 11836 11838
addS 11721 11732
law 11840
subst 11738 11815 11741 11839 11841
subst 11738 11741 11717 11813 11842
+ 11723 193
= 11730 11844
= 1 11735
= 11735 1
* 168 3635
* 395 11711
* 11848 11849
* 309 11703
* 1 11851
= 11852 11728
* 329 11702
= 1 11854
= 11854 1
* 168 5
* 329 11857
* 329 17
* 420 11859
= 11860 600
refl 11858
law 11862
subst 11861 11857 395 1741 11863
+ 11360 355
+ 1307 11865
+ 5 11866
= 1 11860
= 11860 1
+ 5 1307
* 4387 11870
* 4443 9672
= 11872 1
+ 11870 11865
+ 9672 1
+ 17 11052
= 11875 11876
spec 8953 1307 8954
spec 11877 11865 11878
* 51 11870
* 112 11870
+ 11880 11881
* 51 9672
* 127 9672
+ 11883 11884
= 11885 1
+ 11870 11881
+ 9672 11884
= 11888 11875
= 11884 1
+ 355 11360
+ 1 6101
= 11020 11892
spec 15 355 1741
spec 11893 11360 11894
* 112 1307
+ 148 11896
* 127 9667
+ 146 11898
= 11899 1
+ 355 11896
+ 6101 11898
= 11902 11020
= 11898 1
* 5 934
* 17 4003
= 11906 70
refl 11905
law 11908
subst 11907 934 9667 10069 11909
* 355 17
* 6101 1
* 17 3493
= 11912 11913
spec 11088 112 11089
spec 11914 17 11915
* 148 17
* 146 112
= 11918 798
refl 11917
law 11920
subst 11919 148 355 10397 11921
= 1 11918
* 146 1
* 127 70
= 11924 11925
spec 4334 5 4335
spec 11926 17 11927
subst 11923 11917 11896 11928 11921
subst 11904 11917 11911 11922 11929
subst 11904 11911 11905 11916 11930
subst 11904 11905 11360 11910 11931
refl 11901
law 11933
subst 11903 11896 11360 11932 11934
+ 1 11898
= 11899 11936
refl 11897
law 11938
subst 11937 148 355 10397 11939
subst 11900 11901 11891 11935 11940
* 127 25
+ 146 3493
= 11942 11943
* 252 8
+ 4330 3498
= 11945 11946
all 11947
spec 74 112 1741
spec 11948 5 11949
spec 11944 1307 11950
subst 11890 11897 11891 11941 11951
subst 11890 11891 11865 11895 11952
refl 11887
law 11954
subst 11889 11881 11865 11953 11955
+ 1 11884
= 11885 11957
= 11883 1
* 51 1307
+ 218 11960
+ 6266 10442
= 11962 1
+ 5 11960
+ 17 10442
= 11965 25
spec 56 1307 1741
refl 11964
law 11968
subst 11966 11960 1307 11967 11969
+ 1 10442
= 11962 11971
refl 11961
law 11973
subst 11972 218 5 10456 11974
subst 11963 11964 11870 11970 11975
spec 10463 1307 10469
subst 11959 11961 11870 11976 11977
refl 11882
law 11979
subst 11958 11880 11870 11978 11980
subst 11886 11887 11874 11956 11981
spec 10562 11870 10563
subst 11873 11882 11874 11982 11983
subst 11873 11874 11867 11879 11984
* 4387 11857
* 4443 11859
= 11987 10560
= 11859 1
* 4385 5
* 4387 17
= 11991 1
+ 218 69
+ 6266 934
= 11994 1
+ 5 69
+ 17 934
= 11997 25
refl 11996
law 11999
subst 11998 69 1307 11261 12000
= 11994 11385
refl 11993
law 12003
subst 12002 218 5 10456 12004
subst 11995 11996 11870 12001 12005
= 10542 10545
spec 9215 17 9216
spec 12007 5 12008
subst 11992 11993 11870 12006 12009
= 11859 5078
refl 11857
law 12012
subst 12011 168 4385 4433 12013
subst 11989 11990 11870 12010 12014
refl 11986
law 12016
subst 11988 11857 11870 12015 12017
* 1 11859
= 11860 12019
subst 12020 329 4387 10043 11863
subst 11869 11986 11871 12018 12021
subst 11869 11871 11867 11985 12022
subst 11868 11858 11867 12023 11863
+ 5 355
* 4385 12025
+ 17 6101
* 4387 12027
= 12028 1
+ 1307 11360
+ 12025 12030
+ 9667 11459
+ 12027 12032
= 12033 1
+ 355 12030
+ 5 12035
+ 6101 12032
+ 17 12037
= 12038 25
= 12037 1
+ 1307 11891
+ 6101 11459
+ 9667 12042
= 12043 11052
refl 12041
law 12045
subst 12044 11891 11865 11895 12046
+ 6101 11052
+ 9667 11020
= 12048 12049
+ 1219 8
+ 1219 1
+ 5 12052
= 12051 12053
all 12054
spec 34 355 1741
spec 12055 1307 12056
spec 12050 11360 12057
subst 12040 12041 11866 12047 12058
refl 12036
law 12060
subst 12039 12035 11866 12059 12061
+ 12027 1
+ 17 11020
= 12063 12064
spec 8953 355 8954
spec 12065 12030 12066
subst 12034 12036 11867 12062 12067
* 51 12025
* 17 12025
+ 12069 12070
* 51 12027
* 112 12027
+ 12072 12073
= 12074 1
+ 12025 12070
+ 12027 12073
= 12077 12063
= 12073 1
+ 69 11495
* 112 6101
+ 934 12081
= 12082 1
+ 1307 11495
+ 9667 12081
= 12085 11052
= 12081 1
* 1307 112
spec 11126 112 11127
* 934 127
= 12090 4319
refl 11505
law 12092
subst 12091 69 1307 11261 12093
= 1 12090
spec 11403 112 11404
subst 12095 11505 11495 12096 12093
subst 12087 11505 12088 12094 12097
subst 12087 12088 11360 12089 12098
refl 12084
law 12100
subst 12086 11495 11360 12099 12101
+ 1 12081
= 12082 12103
refl 12080
law 12105
subst 12104 69 1307 11261 12106
subst 12083 12084 12030 12102 12107
* 112 25
+ 934 882
= 12109 12110
spec 9882 5 9883
spec 12111 355 12112
subst 12079 12080 12030 12108 12113
refl 12076
law 12115
subst 12078 12070 12030 12114 12116
+ 1 12073
= 12074 12118
= 12072 1
+ 218 11163
* 51 6101
+ 6266 12122
= 12123 1
+ 5 11163
+ 17 12122
= 12126 25
spec 56 355 1741
refl 12125
law 12129
subst 12127 11163 355 12128 12130
+ 1 12122
= 12123 12132
refl 12121
law 12134
subst 12133 218 5 10456 12135
subst 12124 12125 12025 12131 12136
spec 10463 355 10469
subst 12120 12121 12025 12137 12138
refl 12071
law 12140
subst 12119 12069 12025 12139 12141
subst 12075 12076 12031 12117 12142
spec 12007 12025 12008
subst 12029 12071 12031 12143 12144
subst 12029 12031 11867 12068 12145
* 4385 3635
* 4387 11702
= 12148 10542
= 11702 1
* 4387 5
* 4443 17
= 12152 1
+ 218 148
+ 6266 146
= 12155 1
+ 5 148
+ 17 146
= 12158 25
refl 12157
law 12160
subst 12159 148 355 10397 12161
+ 1 146
= 12155 12163
refl 12154
law 12165
subst 12164 218 5 10456 12166
subst 12156 12157 12025 12162 12167
spec 10562 5 10563
subst 12153 12154 12025 12168 12169
= 11702 5078
refl 3635
law 12172
subst 12171 329 4387 10043 12173
subst 12150 12151 12025 12170 12174
refl 12147
law 12176
subst 12149 3635 12025 12175 12177
* 1 11702
= 11854 12179
refl 11848
law 12181
subst 12180 168 4385 4433 12182
subst 11856 12147 12026 12178 12183
subst 11856 12026 11867 12146 12184
subst 11856 11867 11858 12024 12185
subst 11856 11858 6366 11864 12186
subst 11855 11848 6366 12187 12182
* 7963 1
= 12189 11728
= 1 11851
= 11851 1
* 395 329
* 12193 6366
* 309 420
* 12195 7963
* 1 7963
= 12196 12197
* 309 1
= 12199 4205
spec 66 395 1741
spec 12200 329 12201
refl 12194
law 12203
subst 12198 12193 6366 12202 12204
= 1 12196
* 12195 1
* 309 600
= 12207 12208
* 400 5
* 12210 1
* 400 59
= 12211 12212
all 12213
spec 86 395 1741
spec 12214 329 12215
spec 12209 6366 12216
subst 12206 12194 11849 12217 12204
subst 12192 12194 11669 12205 12218
refl 11849
law 12220
subst 12191 11849 11669 12219 12221
refl 11670
law 12223
subst 12190 11669 11849 12222 12224
subst 11853 6366 11848 12188 12225
* 11702 1
* 6930 12227
* 11854 12199
= 12228 12229
* 6976 59
* 400 1
* 421 12232
= 12231 12233
all 12234
* 531 17
* 12236 59
* 532 70
= 12237 12238
all 12239
all 12240
spec 940 168 1741
spec 12241 395 12242
spec 12235 3635 12243
spec 12230 11711 12244
subst 11847 11850 11670 12226 12245
refl 11732
law 12247
subst 11846 11732 11670 12246 12248
refl 11726
law 12250
subst 11845 11670 11732 12249 12251
subst 11731 11734 11717 11843 12252
+ 11723 1
= 11724 12254
refl 11722
law 12256
subst 12255 11668 11671 1741 12257
subst 11725 11726 11717 12253 12258
+ 11704 1
* 7964 12260
+ 11723 11821
= 12261 12262
* 11692 8
+ 11693 11827
= 12264 12265
all 12266
spec 74 6367 1741
spec 12267 11712 12268
spec 12263 1 12269
subst 11720 11722 11717 12259 12270
mp 11718 11719 12271
intro 12272
mp 11710 11714 12273
intro 12274
mp 11701 1741 12275
intro 12276
gen 12277
mp 11674 11690 12278
intro 12279
dne 12280
mp 11667 1741 12281
intro 12282
gen 12283
mp 11563 11658 12284
intro 12285
dne 12286
mp 11560 1741 12287
intro 12288
gen 12289
mp 291 1741 12290
intro 12291
dne 12292
intro 12293
intro 12294
intro 12295
intro 12296
gen 12297
gen 12298
gen 12299
gen 12300
mp 978 11550 12301
intro 12302
* 4003 69
= 12304 1
* 112 83
* 112 69
* 127 12307
= 12308 1
* 112 9981
* 146 148
= 1 12311
spec 11926 70 11927
refl 936
law 12314
subst 12312 936 12310 12313 12315
= 12308 3493
= 12307 1
* 17 148
= 1 12319
= 12319 1
= 12319 70
refl 9981
law 12323
subst 12322 70 5078 11112 12324
subst 12321 11493 11356 11514 12325
subst 12320 9981 11356 12326 12324
* 17 64
= 11896 1
* 1 69
= 11905 59
refl 12330
law 12332
subst 12331 69 1307 11261 12333
* 5078 5
spec 11104 5 11105
* 70 5
= 11917 5078
refl 12337
law 12339
subst 12338 70 5078 11112 12340
= 1 11917
spec 11087 5 11117
subst 12342 12337 12328 12343 12340
subst 12329 12337 12335 12341 12344
subst 12329 12335 12330 12336 12345
subst 12329 12330 11356 12334 12346
= 12307 882
refl 83
law 12349
subst 12348 59 64 11080 12350
subst 12318 12328 11356 12347 12351
subst 12318 11356 9981 12327 12352
refl 12306
law 12354
subst 12317 83 9981 12353 12355
subst 12309 12310 936 12316 12356
spec 10377 59 10378
subst 12305 12306 936 12357 12358
gen 12359
gen 12360
gen 12361
gen 12362
mp 941 12303 12363
intro 12364
spec 923 1 1741
mp 308 12366 1741
* 168 1
* 17 10986
s 12369
= 12368 12370
imp 12371 89
all 12372
imp 12373 89
s 59
* 6 12375
= 12376 927
spec 12372 12375 1741
s 64
* 193 12379
* 1 1
* 1 12381
s 12382
= 12380 12383
* 6 5
s 12385
* 5405 12386
= 12387 1
+ 12381 12382
+ 12381 12389
+ 12381 12390
+ 1 12391
+ 1 12392
+ 1 12393
+ 51 12394
+ 51 12395
* 193 193
* 193 12397
s 12398
* 6 6
* 6 12400
s 12401
= 1 12402
= 12402 1
+ 12395 51
+ 925 926
+ 925 12406
+ 925 12407
+ 5 12408
+ 5 12409
+ 5 12410
+ 51 12411
+ 12412 51
= 12413 1
+ 12394 51
+ 51 12415
+ 12411 51
+ 51 12417
= 12418 304
= 12417 1
+ 51 12393
+ 1 12421
spec 10499 12393 10501
+ 12393 51
+ 1 12424
+ 12410 51
+ 5 12426
= 12427 8
= 12426 1
+ 51 12392
+ 1 12430
spec 10499 12392 10501
+ 12392 51
+ 1 12433
+ 12409 51
+ 5 12435
= 12436 8
= 12435 1
+ 51 12391
+ 1 12439
spec 10499 12391 10501
+ 12391 51
+ 1 12442
+ 12408 51
+ 5 12444
= 12445 8
= 12444 1
+ 51 12390
+ 12381 12448
+ 925 304
+ 925 1
+ 51 12451
= 12450 12452
+ 10986 8
+ 10986 1
+ 5 12455
= 12454 12456
all 12457
spec 34 12381 1741
spec 12458 51 12459
spec 12453 12390 12460
+ 12390 51
+ 12381 12462
+ 12407 51
+ 925 12464
= 12465 12451
= 12464 1
+ 51 12389
+ 12381 12468
spec 12453 12389 12460
+ 12389 51
+ 12381 12471
+ 12406 51
+ 925 12473
= 12474 12451
= 12473 1
+ 51 12382
+ 12381 12477
spec 12453 12382 12460
+ 12382 51
+ 12381 12480
+ 926 51
+ 925 12482
= 12483 12451
+ 926 1
+ 1 926
= 12485 12486
spec 15 12382 1741
spec 12487 51 12488
refl 12481
law 12490
subst 12484 12480 12477 12489 12491
+ 12406 1
+ 925 12485
= 12493 12494
+ 10986 5
+ 12496 1
= 12497 12454
all 12498
spec 23 12381 1741
spec 12499 12382 12500
spec 12495 51 12501
subst 12476 12481 12478 12492 12502
subst 12476 12478 12468 12479 12503
refl 12472
law 12505
subst 12475 12471 12468 12504 12506
+ 12407 1
+ 925 12493
= 12508 12509
spec 12499 12389 12500
spec 12510 51 12511
subst 12467 12472 12469 12507 12512
subst 12467 12469 12448 12470 12513
refl 12463
law 12515
subst 12466 12462 12448 12514 12516
+ 12408 1
+ 925 12508
= 12518 12519
spec 12499 12390 12500
spec 12520 51 12521
subst 12447 12463 12449 12517 12522
subst 12447 12449 12439 12461 12523
refl 12443
law 12525
subst 12446 12442 12439 12524 12526
+ 12409 1
+ 5 12518
= 12528 12529
spec 22 12391 8995
spec 12530 51 12531
subst 12438 12443 12440 12527 12532
subst 12438 12440 12430 12441 12533
refl 12434
law 12535
subst 12437 12433 12430 12534 12536
+ 12410 1
+ 5 12528
= 12538 12539
spec 22 12392 8995
spec 12540 51 12541
subst 12429 12434 12431 12537 12542
subst 12429 12431 12421 12432 12543
refl 12425
law 12545
subst 12428 12424 12421 12544 12546
+ 12411 1
+ 5 12538
= 12548 12549
spec 22 12393 8995
spec 12550 51 12551
subst 12420 12425 12422 12547 12552
subst 12420 12422 12395 12423 12553
refl 12416
law 12555
subst 12419 12415 12395 12554 12556
+ 12412 1
+ 51 12548
= 12558 12559
spec 11035 12394 11036
spec 12560 51 12561
subst 12414 12416 12396 12557 12562
s 12395
= 1 12413
+ 12395 0
s 12566
+ 12412 0
s 12568
= 12569 193
add0 12395
law 12571
refl 12567
law 12573
subst 12570 12566 12395 12572 12574
addS 12395 0
law 12576
subst 12414 12567 12564 12575 12577
refl 12405
law 12579
subst 12565 12405 12564 12578 12580
= 12402 193
= 12401 1
+ 1 12381
+ 1 12584
+ 51 12585
* 304 12586
+ 5 925
+ 5 12588
+ 51 12589
* 9211 12590
= 12591 1
+ 1 12390
+ 12586 12593
+ 5 12407
+ 12590 12595
= 12596 1
+ 12585 12593
+ 51 12598
+ 12589 12595
+ 51 12600
= 12601 304
= 12600 1
+ 12584 12593
+ 1 12604
+ 12588 12595
+ 5 12606
= 12607 8
= 12606 1
+ 12381 12593
+ 1 12610
+ 925 12595
+ 5 12612
= 12613 8
+ 925 8
+ 5 12451
= 12615 12616
spec 12458 1 12459
spec 12617 12390 12618
refl 12611
law 12620
subst 12614 12610 12392 12619 12621
+ 12588 1
= 12623 12616
spec 22 12381 8995
spec 12624 12593 12625
subst 12609 12611 12393 12622 12626
refl 12605
law 12628
subst 12608 12604 12393 12627 12629
+ 12589 1
+ 5 12623
= 12631 12632
spec 22 12584 8995
spec 12633 12593 12634
subst 12603 12605 12394 12630 12635
refl 12599
law 12637
subst 12602 12598 12394 12636 12638
+ 12590 1
+ 51 12631
= 12640 12641
spec 11035 12585 11036
spec 12642 12593 12643
subst 12597 12599 12395 12639 12644
* 51 12586
* 1 12586
+ 12646 12647
* 51 12590
* 5 12590
+ 12649 12650
= 12651 1
+ 12586 12647
+ 12590 12650
= 12654 12640
= 12650 1
* 1 12585
+ 52 12657
* 5 12589
+ 9047 12659
= 12660 1
+ 1 12657
+ 5 12659
= 12663 8
= 12659 1
* 1 12584
+ 12381 12666
* 5 12588
+ 925 12668
= 12669 12451
* 5 8
+ 925 59
= 12671 12672
spec 73 1 9100
spec 12673 12381 12674
refl 12667
law 12676
subst 12670 12666 12389 12675 12677
spec 12673 12584 12674
subst 12665 12667 12390 12678 12679
refl 12662
law 12681
subst 12664 12657 12390 12680 12682
+ 1 12659
= 12660 12684
refl 12658
law 12686
subst 12685 52 1 9108 12687
subst 12661 12662 12593 12683 12688
spec 9115 12585 9116
subst 12656 12658 12593 12689 12690
refl 12653
law 12692
subst 12655 12647 12593 12691 12693
+ 1 12650
= 12651 12695
= 12649 1
* 51 12585
+ 11160 12698
* 51 12589
+ 11160 12700
= 12701 1
+ 51 12698
+ 51 12700
= 12704 304
= 12700 1
* 51 12584
+ 55 12707
* 51 12588
+ 218 12709
= 12710 1
+ 1 12707
+ 5 12709
= 12713 8
= 12709 1
* 51 12381
+ 55 12716
* 51 925
+ 218 12718
= 12719 1
+ 1 12716
+ 5 12718
= 12722 8
spec 56 12381 1741
refl 12721
law 12725
subst 12723 12716 12381 12724 12726
+ 1 12718
= 12719 12728
refl 12717
law 12730
subst 12729 55 1 9597 12731
subst 12720 12721 12584 12727 12732
spec 10467 1 10468
spec 10466 12381 12734
subst 12715 12717 12584 12733 12735
refl 12712
law 12737
subst 12714 12707 12584 12736 12738
+ 1 12709
= 12710 12740
refl 12708
law 12742
subst 12741 55 1 9597 12743
subst 12711 12712 12585 12739 12744
spec 10466 12584 12734
subst 12706 12708 12585 12745 12746
refl 12703
law 12748
subst 12705 12698 12585 12747 12749
+ 1 12700
= 12701 12751
refl 12699
law 12753
subst 12752 11160 51 11175 12754
subst 12702 12703 12586 12750 12755
spec 11182 12585 11183
subst 12697 12699 12586 12756 12757
refl 12648
law 12759
subst 12696 12646 12586 12758 12760
subst 12652 12653 12594 12694 12761
spec 9215 1 9216
spec 9214 12586 12763
subst 12592 12648 12594 12762 12764
subst 12592 12594 12395 12645 12765
* 304 12397
* 9211 12400
= 12768 9212
= 12400 1
* 304 304
* 9211 9211
= 12772 1
+ 304 12584
spec 11034 12584 11624
* 1 304
+ 11180 12776
* 51 9211
* 5 9211
+ 12778 12779
= 12780 1
+ 304 12776
+ 9211 12779
= 12783 11033
= 12779 1
+ 52 12381
+ 9047 925
+ 1 925
= 12787 12788
refl 12786
law 12790
subst 12789 52 1 9108 12791
spec 9115 1 9116
subst 12785 12786 12584 12792 12793
refl 12782
law 12795
subst 12784 12776 12584 12794 12796
+ 1 12779
= 12780 12798
= 12778 1
+ 11160 218
= 12801 1
+ 51 55
+ 51 218
= 12804 304
refl 12803
law 12806
subst 12805 55 1 9597 12807
+ 1 218
= 12801 12809
refl 11181
law 12811
subst 12810 11160 51 11175 12812
subst 12802 12803 304 12808 12813
spec 11182 1 11183
subst 12800 11181 304 12814 12815
refl 12777
law 12817
subst 12799 11180 304 12816 12818
subst 12781 12782 12774 12797 12819
spec 9214 304 12763
subst 12773 12777 12774 12820 12821
subst 12773 12774 12586 12775 12822
* 304 193
* 9211 6
= 12825 9212
refl 12824
law 12827
subst 12826 193 304 11647 12828
* 1 6
= 12400 12830
refl 12397
law 12832
subst 12831 193 304 11647 12833
subst 12770 12824 12771 12829 12834
subst 12770 12771 12586 12823 12835
refl 12767
law 12837
subst 12769 12397 12586 12836 12838
* 1 12400
= 12401 12840
refl 12398
law 12842
subst 12841 193 304 11647 12843
subst 12583 12767 12587 12839 12844
subst 12583 12587 12395 12766 12845
refl 12399
law 12847
subst 12582 12398 12395 12846 12848
subst 12404 12564 12405 12581 12849
subst 12404 12405 12396 12563 12850
subst 12403 12399 12396 12851 12848
+ 51 304
+ 51 12584
* 12853 12854
+ 51 9211
+ 51 12588
* 12856 12857
= 12858 1
+ 1 12593
+ 51 12860
+ 12854 12861
+ 5 12595
+ 51 12863
+ 12857 12864
= 12865 1
+ 12584 12861
+ 51 12867
+ 12588 12864
+ 51 12869
= 12870 304
= 12869 1
+ 12381 12861
+ 1 12873
+ 925 12864
+ 5 12875
= 12876 8
= 12875 1
+ 12381 12860
+ 51 12879
+ 925 12863
+ 51 12881
= 12882 304
= 12881 1
spec 12617 12593 12618
subst 12884 12611 12393 12622 12885
refl 12880
law 12887
subst 12883 12879 12393 12886 12888
spec 12453 12860 12460
subst 12878 12880 12421 12889 12890
refl 12874
law 12892
subst 12877 12873 12421 12891 12893
spec 12624 12861 12625
subst 12872 12874 12422 12894 12895
subst 12872 12422 12395 12423 12896
refl 12868
law 12898
subst 12871 12867 12395 12897 12899
+ 12857 1
+ 51 12623
= 12901 12902
spec 11035 12584 11036
spec 12903 12861 12904
subst 12866 12868 12396 12900 12905
* 51 12854
* 304 12854
+ 12907 12908
* 51 12857
* 9211 12857
+ 12910 12911
= 12912 1
+ 12854 12908
+ 12857 12911
= 12915 12901
= 12911 1
+ 1 12389
+ 12854 12918
+ 5 12406
+ 12857 12920
= 12921 1
+ 12584 12918
+ 51 12923
+ 12588 12920
+ 51 12925
= 12926 304
= 12925 1
+ 12381 12918
+ 1 12929
+ 925 12920
+ 5 12931
= 12932 8
spec 12617 12389 12618
refl 12930
law 12935
subst 12933 12929 12593 12934 12936
spec 12624 12918 12625
subst 12928 12930 12860 12937 12938
refl 12924
law 12940
subst 12927 12923 12860 12939 12941
spec 12903 12918 12904
subst 12922 12924 12861 12942 12943
* 1 12854
+ 12907 12945
* 5 12857
+ 12910 12947
= 12948 1
+ 12854 12945
+ 12857 12947
= 12951 12901
= 12947 1
+ 52 12666
+ 9047 12668
= 12955 1
+ 1 12666
+ 5 12668
= 12958 8
refl 12957
law 12960
subst 12959 12666 12389 12675 12961
+ 1 12668
= 12955 12963
refl 12954
law 12965
subst 12964 52 1 9108 12966
subst 12956 12957 12918 12962 12967
spec 9115 12584 9116
subst 12953 12954 12918 12968 12969
refl 12950
law 12971
subst 12952 12945 12918 12970 12972
+ 1 12947
= 12948 12974
= 12910 1
+ 11160 12707
+ 11160 12709
= 12978 1
+ 51 12707
+ 51 12709
= 12981 304
refl 12980
law 12983
subst 12982 12707 12584 12736 12984
= 12978 12740
refl 12977
law 12987
subst 12986 11160 51 11175 12988
subst 12979 12980 12854 12985 12989
spec 11182 12584 11183
subst 12976 12977 12854 12990 12991
refl 12946
law 12993
subst 12975 12907 12854 12992 12994
subst 12949 12950 12919 12973 12995
spec 9214 12854 12763
subst 12917 12946 12919 12996 12997
subst 12917 12919 12861 12944 12998
refl 12914
law 13000
subst 12916 12908 12861 12999 13001
+ 1 12911
= 12912 13003
refl 12909
law 13005
subst 13004 12907 12854 12992 13006
subst 12913 12914 12862 13002 13007
* 12856 1
+ 55 9212
= 13009 13010
spec 9215 304 9216
spec 13011 12854 13012
subst 12859 12909 12862 13008 13013
subst 12859 12862 12396 12906 13014
* 193 1
s 13016
* 12853 13017
* 12856 12386
= 13019 13009
= 12386 1
+ 12584 51
+ 12588 51
= 13023 1
+ 51 12381
+ 1 13025
spec 10499 12381 10501
+ 12381 51
+ 1 13028
+ 925 51
+ 5 13030
= 13031 8
= 12451 12788
spec 15 12381 1741
spec 13033 51 13034
refl 13029
law 13036
subst 13032 13028 13025 13035 13037
spec 12624 51 12625
subst 13024 13029 13026 13038 13039
subst 13024 13026 12854 13027 13040
s 12584
= 1 13023
+ 12584 0
s 13044
+ 12588 0
s 13046
= 13047 193
add0 12584
law 13049
refl 13045
law 13051
subst 13048 13044 12584 13050 13052
addS 12584 0
law 13054
subst 13024 13045 13042 13053 13055
refl 13022
law 13057
subst 13043 13022 13042 13056 13058
= 12386 193
= 12385 1
* 304 1
* 9211 5
= 13063 1
+ 55 12381
+ 218 925
= 13066 12788
refl 13065
law 13068
subst 13067 55 1 9597 13069
spec 9214 1 12763
subst 13064 13065 12584 13070 13071
= 12385 64
refl 13016
law 13074
subst 13073 193 304 11647 13075
subst 13061 13062 12584 13072 13076
refl 13017
law 13078
subst 13060 13016 12584 13077 13079
subst 13021 13042 13022 13059 13080
subst 13021 13022 12854 13041 13081
refl 13018
law 13083
subst 13020 13017 12854 13082 13084
* 1 12386
= 12387 13086
s 193
= 5405 1
+ 304 51
+ 9211 51
= 13091 1
+ 51 11628
+ 51 11599
= 13094 304
refl 13093
law 13096
subst 13095 11628 304 11630 13097
spec 11034 51 11624
subst 13092 13093 12853 13098 13099
s 304
= 1 13091
+ 304 0
s 13103
+ 9211 0
s 13105
= 13106 193
add0 304
law 13108
refl 13104
law 13110
subst 13107 13103 304 13109 13111
addS 304 0
law 13113
subst 13092 13104 13101 13112 13114
refl 13090
law 13116
subst 13102 13090 13101 13115 13117
= 5405 193
refl 13088
law 13120
subst 13119 193 304 11647 13121
subst 13089 13101 13090 13118 13122
subst 13089 13090 12853 13100 13123
* 13088 13017
refl 13125
law 13126
subst 13087 13088 12853 13124 13127
subst 12388 13018 12855 13085 13128
subst 12388 12855 12396 13015 13129
subst 12388 12396 12399 12852 13130
subst 12384 193 5 5263 13131
mp 12377 12378 13132
intro 13133
mp 12374 1741 13134
intro 13135
gen 13136
mp 196 12367 13137
intro 13138
dne 13139
intro 13140
gen 13141
mp 933 12365 13142
intro 13143
mp 308 3461 1741
mp 1899 13145 3471
intro 13146
mp 192 5234 13147
intro 13148
gen 13149
mp 924 13144 13150
intro 13151
imp 1263 908
imp 308 13153
all 13154
imp 13155 912
imp 13156 89
imp 13157 89
imp 308 13158
imp 13159 89
imp 13160 89
all 13161
imp 13162 89
imp 920 13163
all 13164
imp 1306 908
imp 308 13166
all 13167
imp 13168 200
imp 13169 89
imp 13170 89
imp 308 13171
imp 13172 89
imp 13173 89
all 13174
imp 13175 89
ind 920
= 59 168
imp 13178 89
all 13179
imp 13180 89
imp 1306 13181
imp 308 13182
all 13183
imp 102 89
imp 13184 13185
imp 13186 89
imp 13187 89
imp 483 13188
imp 13189 89
spec 13174 193 1741
mp 483 1741 11565
spec 3173 1 3174
spec 3172 0 13193
mp 308 13194 1741
mp 1306 13195 1741
mp 1302 5381 13196
intro 13197
dne 13198
intro 13199
intro 13200
gen 13201
mp 13184 1741 13202
mp 102 13203 8335
intro 13204
mp 13187 13192 13205
intro 13206
mp 13190 13191 13207
intro 13208
mp 13176 13177 13209
imp 5542 908
imp 308 13211
all 13212
imp 13213 5290
imp 13214 89
imp 13215 89
imp 308 13216
imp 13217 89
imp 13218 89
all 13219
imp 13220 89
* 5 168
= 304 13222
imp 13223 89
all 13224
imp 13225 89
* 17 329
= 59 13227
imp 13228 89
all 13229
imp 13230 89
imp 1263 13231
imp 308 13232
all 13233
= 113 13222
imp 13235 89
all 13236
imp 13237 89
imp 13238 89
imp 13234 13239
imp 13240 89
imp 13241 89
imp 13226 13242
imp 13243 89
spec 13219 12830 1741
spec 816 1 1741
spec 815 6 13246
mp 308 13247 1741
mp 1259 13248 5576
mp 13226 1741 13249
= 1 168
imp 13251 89
= 70 112
imp 13253 89
all 13254
imp 13255 89
= 70 148
imp 13257 89
all 13258
imp 13259 89
imp 13256 13260
spec 893 1 1741
spec 892 5 13262
spec 13261 168 13263
imp 562 993
imp 308 13265
spec 13266 1 1741
mp 308 13267 1741
spec 895 17 10868
spec 209 168 10866
mp 1263 13270 1741
mp 13252 13271 1741
mp 628 13269 13272
mp 451 13268 13273
mp 908 13264 13274
mp 13231 1741 13275
intro 13276
= 64 13222
spec 13229 5 1741
= 5078 13227
subst 2666 1 168 1741 2736
* 1 329
= 616 13282
spec 66 168 1741
spec 13283 5 13284
subst 13280 168 1 13281 13285
mp 13278 13279 13286
intro 13287
mp 13231 1741 13288
intro 13289
mp 13252 13277 13290
intro 13291
dne 13292
intro 13293
intro 13294
gen 13295
mp 13234 1741 13296
= 8 13222
imp 13298 89
all 13299
imp 13300 89
spec 5180 1 5181
spec 8511 12830 13302
mp 121 13303 1741
spec 903 1 1741
spec 902 6 13305
mp 1259 13306 5576
mp 13301 13304 13307
mp 13238 13297 13308
intro 13309
mp 13241 13250 13310
intro 13311
mp 13244 13245 13312
intro 13313
intro 13314
mp 121 1741 1741
intro 13316
intro 13317
mp 913 1741 13318
intro 13319
dne 13320
mp 121 13315 13321
intro 13322
mp 911 1741 1741
intro 13324
intro 13325
mp 913 1741 13326
intro 13327
dne 13328
mp 911 13323 13329
intro 13330
mp 914 1741 1741
intro 13332
intro 13333
mp 916 1741 13334
intro 13335
dne 13336
mp 914 13331 13337
intro 13338
mp 916 1741 7644
intro 13340
dne 13341
mp 308 13339 13342
intro 13343
mp 917 13344 1741
mp 13221 1741 13345
intro 13346
gen 13347
mp 919 1741 13348
intro 13349
dne 13350
intro 13351
gen 13352
mp 13165 13210 13353
gen 13354
mp 922 13152 13355
intro 13356
+ 9050 1
= 13358 69
imp 13359 89
all 13360
imp 13361 89
= 25 9050
imp 13363 89
all 13364
imp 13365 89
= 113 9869
imp 13367 89
all 13368
imp 13369 89
+ 9869 1
= 13371 5
imp 13372 89
all 13373
imp 13374 89
imp 13375 121
imp 13370 13376
spec 8512 9047 8513
spec 13377 59 13378
= 5 9047
imp 1745 121
spec 110 5 1741
spec 13381 9047 13382
= 1 9050
refl 9047
law 13385
subst 13384 9047 5 4096 13386
mp 13380 13383 13387
mp 13366 13379 13388
= 13371 148
imp 13390 89
all 13391
imp 13392 89
imp 308 13393
imp 10683 13394
= 147 3568
imp 13396 89
all 13397
imp 13398 89
imp 108 13399
imp 8562 13400
all 13401
= 1501 112
imp 13403 89
all 13404
imp 13405 89
* 252 17
+ 13407 1
= 13408 148
imp 13409 89
all 13410
imp 13411 89
imp 108 13412
imp 13406 13413
all 13414
all 13415
spec 157 5 1741
spec 13416 5 13417
spec 13402 51 13418
spec 13395 1 13419
mp 7679 13420 7681
mp 308 13421 1741
mp 13362 13389 13422
intro 13423
gen 13424
gen 13425
mp 904 13357 13426
intro 13427
+ 4413 1
= 13429 11599
imp 13430 89
all 13431
imp 13432 89
= 4468 18
imp 13434 89
all 13435
imp 13436 89
imp 13437 8509
all 13438
spec 166 5 1741
spec 13439 1 13440
spec 164 51 13441
= 169 11599
imp 13443 89
all 13444
imp 13445 89
= 13429 168
imp 13447 89
all 13448
imp 13449 89
+ 4418 1
= 13451 329
imp 13452 89
all 13453
imp 13454 89
= 13451 5
imp 13456 89
all 13457
imp 13458 89
imp 2493 13459
imp 13455 13460
+ 4455 1
= 13462 17
imp 13463 89
all 13464
imp 13465 89
= 13462 5
imp 13467 89
all 13468
imp 13469 89
imp 108 13470
imp 13466 13471
all 13472
spec 125 11599 1741
spec 13473 6 13474
spec 13461 11628 13475
= 11599 6
imp 11602 13459
spec 110 11599 1741
spec 13478 6 13479
refl 6
law 13481
subst 13251 6 9211 11617 13482
subst 11602 9211 6 13483 11600
mp 13477 13480 13484
mp 13450 13476 13485
= 7 11599
imp 13487 89
all 13488
imp 13489 89
= 330 168
imp 13491 89
all 13492
imp 13493 89
imp 186 2493
imp 13494 13495
spec 7734 193 7735
spec 13496 11628 13497
mp 173 13498 1741
= 193 11628
imp 11627 186
spec 110 193 1741
spec 13501 11628 13502
subst 11631 11628 304 11630 11645
subst 11627 304 11628 13504 11647
mp 13500 13503 13505
mp 13490 13499 13506
mp 13446 13486 13507
mp 13433 13442 13508
intro 13509
gen 13510
gen 13511
mp 897 13428 13512
intro 13513
= 3493 934
imp 13515 89
all 13516
imp 13517 89
* 112 64
= 13519 69
spec 13516 64 1741
* 127 1307
= 13522 1
* 882 5
* 3568 17
= 13525 5078
refl 13524
law 13527
subst 13526 882 17 1741 13528
= 1 13525
spec 4329 5 4336
subst 13530 13524 13519 13531 13528
subst 13523 13524 69 13529 13532
mp 13520 13521 13533
intro 13534
mp 13518 1741 13535
intro 13536
gen 13537
mp 885 1741 13538
intro 13539
dne 13540
intro 13541
gen 13542
gen 13543
gen 13544
mp 894 13514 13545
intro 13546
= 7 355
imp 13548 89
all 13549
imp 13550 89
imp 503 505
imp 393 505
= 330 253
imp 13554 89
all 13555
imp 13556 89
imp 13557 89
imp 451 13558
imp 13559 89
imp 13560 89
imp 4774 13561
imp 13562 89
imp 13563 89
all 13564
imp 13565 89
imp 387 13566
imp 495 13567
imp 13568 89
imp 13553 13569
imp 13570 89
imp 13571 89
imp 13552 13572
imp 13573 89
imp 859 13574
imp 204 13575
imp 797 13576
imp 387 13577
imp 495 13578
= 563 691
imp 13580 89
all 13581
imp 13582 89
imp 13583 89
imp 562 13584
imp 13585 89
imp 13586 89
imp 2082 13587
imp 13588 89
imp 13589 89
all 13590
imp 13591 89
imp 499 13592
imp 1500 13593
imp 13594 89
imp 506 13595
imp 13596 89
imp 13597 89
imp 2067 13598
imp 13599 89
imp 13557 13600
imp 451 13601
imp 1394 13602
imp 499 13603
imp 1500 13604
all 13605
= 563 310
imp 13607 89
all 13608
imp 13609 89
imp 13610 89
imp 562 13611
imp 13612 89
imp 13613 89
imp 4852 13614
imp 13615 89
imp 13616 89
all 13617
imp 13618 89
imp 499 13619
imp 1968 13620
imp 13621 89
imp 506 13622
imp 13623 89
imp 13624 89
imp 5731 13625
imp 13626 89
imp 5242 13627
imp 451 13628
imp 1948 13629
imp 499 13630
imp 1968 13631
all 13632
all 13633
spec 592 17 1741
spec 13634 1 13635
spec 13606 5 13636
spec 13579 1 13637
mp 383 13638 1741
imp 797 308
imp 1394 308
all 13641
spec 835 17 1741
spec 3170 17 3175
mp 3168 13644 3177
mp 383 13645 1741
mp 499 13643 13646
spec 13642 5 13647
spec 13640 1 13648
mp 831 13649 1741
mp 308 13639 13650
mp 831 13651 1741
mp 92 13652 10600
+ 219 1
= 13654 355
imp 13655 89
all 13656
imp 13657 89
= 7 219
imp 13659 89
all 13660
imp 13661 89
= 169 6267
imp 13663 89
all 13664
imp 13665 89
+ 6267 1
= 13667 5
imp 13668 89
all 13669
imp 13670 89
imp 13671 186
imp 13666 13672
s 55
spec 10639 13674 10640
spec 13673 5078 13675
= 193 13674
spec 13501 13674 13502
= 1 219
= 219 1
= 219 193
refl 13674
law 13682
subst 13681 55 1 9597 13683
subst 13680 193 11628 11646 13684
subst 13680 11628 304 11630 13685
subst 13679 13674 304 13686 13683
subst 11627 304 13674 13687 11647
mp 13677 13678 13688
mp 13662 13676 13689
= 5155 355
imp 13691 89
all 13692
imp 13693 89
= 13654 148
imp 13695 89
all 13696
imp 13697 89
= 13667 146
imp 13699 89
all 13700
imp 13701 89
imp 5171 13671
imp 13702 13703
+ 6229 1
= 13705 17
imp 13706 89
all 13707
imp 13708 89
= 13705 5
imp 13710 89
all 13711
imp 13712 89
imp 108 13713
imp 13709 13714
all 13715
spec 125 13674 1741
spec 13716 70 13717
spec 13704 5078 13718
= 13667 3568
imp 13720 89
all 13721
imp 13722 89
imp 108 13723
imp 387 13724
imp 495 13725
= 13667 4330
imp 13727 89
all 13728
imp 13729 89
imp 108 13730
imp 387 13731
imp 1500 13732
all 13733
= 13667 148
imp 13735 89
all 13736
imp 13737 89
imp 108 13738
imp 387 13739
imp 383 13740
all 13741
all 13742
spec 852 51 1741
spec 13743 17 13744
spec 13734 1 13745
spec 13726 1 13746
mp 383 13747 1741
mp 308 13748 13650
mp 92 13749 10600
mp 13698 13719 13750
spec 5201 5078 5202
mp 11078 13752 11112
mp 13694 13751 13753
mp 13658 13690 13754
mp 13551 13653 13755
intro 13756
intro 13757
gen 13758
gen 13759
gen 13760
mp 881 13547 13761
intro 13762
+ 11702 1
= 13764 148
imp 13765 89
all 13766
imp 13767 89
= 842 11702
imp 13769 89
all 13770
imp 13771 89
= 1405 7331
imp 13773 89
all 13774
imp 13775 89
+ 7331 1
= 13777 5
imp 13778 89
all 13779
imp 13780 89
= 1405 5
imp 13782 89
all 13783
imp 13784 89
imp 13781 13785
imp 13776 13786
= 4229 17
imp 13788 89
all 13789
imp 13790 89
= 4229 5
imp 13792 89
all 13793
imp 13794 89
imp 108 13795
imp 13791 13796
all 13797
spec 125 10980 1741
spec 13798 3635 13799
spec 13787 70 13800
+ 146 51
+ 13802 1
= 13803 11702
imp 13804 89
all 13805
imp 13806 89
= 842 13802
imp 13808 89
all 13809
imp 13810 89
+ 1403 51
= 1405 13812
imp 13813 89
all 13814
imp 13815 89
+ 13812 1
= 13817 5
imp 13818 89
all 13819
imp 13820 89
imp 13821 13785
imp 13816 13822
+ 148 51
spec 13798 13824 13799
spec 13823 3635 13825
= 10980 13824
= 841 1
imp 13828 13785
spec 110 10980 1741
spec 13829 13824 13830
= 1 13802
= 13802 1
spec 11893 51 11894
= 13802 11628
refl 13824
law 13836
subst 13835 148 355 10397 13837
subst 13833 11207 11000 13834 13838
subst 13832 13824 11000 13839 13837
s 355
+ 6101 51
= 1 13842
= 13842 1
+ 6101 0
s 13845
= 13846 193
add0 355
law 13848
refl 11213
law 13850
subst 13847 11212 355 13849 13851
addS 355 0
law 13853
subst 13844 11213 13841 13852 13854
refl 11207
law 13856
subst 13843 11207 13841 13855 13857
= 841 193
refl 10980
law 13860
subst 13859 148 355 10397 13861
subst 13828 13841 11207 13858 13862
subst 13828 11207 11000 13834 13863
subst 13828 11000 13824 13840 13864
mp 13827 13831 13865
mp 13811 13826 13866
+ 146 17
+ 13868 1
= 13869 11702
imp 13870 89
all 13871
imp 13872 89
= 13803 13868
imp 13874 89
all 13875
imp 13876 89
+ 1403 112
= 13817 13878
imp 13879 89
all 13880
imp 13881 89
+ 13878 1
= 13883 5
imp 13884 89
all 13885
imp 13886 89
imp 13887 13821
imp 13882 13888
+ 4227 51
+ 13890 1
= 13891 17
imp 13892 89
all 13893
imp 13894 89
= 13891 5
imp 13896 89
all 13897
imp 13898 89
imp 108 13899
imp 13895 13900
all 13901
+ 148 5
spec 125 13824 1741
spec 13902 13903 13904
spec 13889 3635 13905
= 147 146
imp 13907 89
all 13908
imp 13909 89
+ 1403 1
= 13911 1403
imp 13912 89
all 13913
imp 13914 89
+ 1403 5
= 13817 13916
imp 13917 89
all 13918
imp 13919 89
imp 308 13920
imp 13915 13921
+ 4227 1
= 13923 4227
imp 13924 89
all 13925
imp 13926 89
+ 4227 17
+ 13928 1
+ 4227 5
= 13929 13930
imp 13931 89
all 13932
imp 13933 89
imp 108 13934
imp 13927 13935
all 13936
* 309 252
+ 13938 1
= 13939 112
imp 13940 89
all 13941
imp 13942 89
+ 13938 17
+ 13944 1
= 13945 135
imp 13946 89
all 13947
imp 13948 89
imp 108 13949
imp 13943 13950
all 13951
all 13952
spec 144 148 1741
spec 13953 148 13954
spec 13937 51 13955
spec 13922 5 13956
spec 92 148 1741
mp 13910 13957 13958
mp 387 13959 1741
mp 13877 13906 13960
= 13903 3635
= 13868 1
imp 13963 13887
spec 110 13903 1741
spec 13964 3635 13965
= 1 11702
subst 13967 3635 12025 12175 12173
+ 355 5
spec 11893 5 11894
= 13868 42
refl 13903
law 13972
subst 13971 148 355 10397 13973
subst 13963 13969 12025 13970 13974
subst 13963 12025 3635 13968 13975
mp 13962 13966 13976
mp 13873 13961 13977
mp 13807 13867 13978
mp 13772 13801 13979
= 13777 3568
imp 13981 89
all 13982
imp 13983 89
imp 121 13984
imp 2967 13985
* 748 17
+ 13987 1
= 13988 4330
imp 13989 89
all 13990
imp 13991 89
imp 108 13992
imp 3018 13993
all 13994
* 2187 17
+ 13996 1
= 13997 148
imp 13998 89
all 13999
imp 14000 89
imp 108 14001
imp 3067 14002
all 14003
all 14004
spec 157 329 1741
spec 14005 17 14006
spec 13995 5 14007
spec 13986 1 14008
mp 840 14009 1741
mp 108 14010 1741
mp 13768 13980 14011
intro 14012
intro 14013
intro 14014
gen 14015
gen 14016
gen 14017
gen 14018
mp 853 13763 14019
intro 14020
imp 783 308
all 14022
imp 833 14023
all 14024
imp 720 308
all 14026
ind 833
imp 354 721
spec 723 5 1741
spec 14029 1 14030
mp 720 14031 1741
subst 2666 1 51 14032 2736
spec 92 51 1741
subst 308 51 1 14033 14034
intro 14035
gen 14036
mp 14027 14028 14037
= 5 4319
imp 14039 89
imp 4774 14040
imp 14041 89
imp 14042 89
all 14043
imp 14044 89
imp 4715 14045
imp 4146 89
imp 3939 14047
all 14048
spec 808 17 1741
spec 14049 5 14050
spec 14046 1 14051
mp 783 14052 1741
mp 799 1741 1741
intro 14054
intro 14055
mp 801 1741 14056
intro 14057
dne 14058
subst 4301 5 798 14059 4303
spec 815 112 13246
imp 4774 308
spec 14062 1 1741
mp 797 1741 1741
intro 14064
intro 14065
mp 801 1741 14066
intro 14067
dne 14068
mp 797 14063 14069
mp 308 14061 14070
mp 945 14071 1741
subst 308 798 5 14060 14072
mp 387 1741 14073
intro 14074
gen 14075
mp 804 14053 14076
intro 14077
dne 14078
intro 14079
gen 14080
intro 14081
gen 14082
mp 14025 14038 14083
intro 14084
gen 14085
mp 836 14021 14086
intro 14087
+ 11160 1
= 14089 69
imp 14090 89
all 14091
imp 14092 89
= 304 11160
imp 14094 89
all 14095
imp 14096 89
= 14089 5
imp 14098 89
all 14099
imp 14100 89
imp 14101 308
imp 14097 14102
spec 3173 11160 3174
spec 14103 59 14104
= 51 11160
= 51 1
imp 14107 308
spec 110 51 1741
spec 14108 11160 14109
= 1 11160
refl 11160
law 14112
subst 14111 11160 51 11175 14113
mp 14106 14110 14114
mp 14097 14105 14115
= 14089 148
imp 14117 89
all 14118
imp 14119 89
imp 308 14120
imp 499 14121
= 8577 3568
imp 14123 89
all 14124
imp 14125 89
imp 108 14126
imp 945 14127
all 14128
spec 8592 5 8593
spec 14129 51 14130
spec 14122 1 14131
mp 387 14132 1741
mp 308 14133 1741
mp 14093 14116 14134
intro 14135
intro 14136
gen 14137
gen 14138
mp 817 14088 14139
intro 14140
imp 4780 89
= 112 2910
imp 14143 89
imp 4818 14144
imp 14145 89
imp 14146 89
all 14147
imp 14148 89
s 12236
= 7 14150
imp 14151 89
all 14152
imp 14153 89
* 1 14150
+ 14155 5
= 112 14156
imp 14157 89
all 14158
imp 14159 89
imp 14160 89
imp 14154 14161
imp 14162 89
imp 14163 89
all 14164
imp 6198 89
all 14166
imp 14167 89
all 14168
spec 746 5 1741
spec 14169 1 14170
spec 744 112 14171
= 127 4182
imp 14173 89
imp 4931 14174
imp 14175 89
imp 14176 89
all 14177
imp 14178 89
spec 14177 1 1741
= 127 225
imp 14181 89
all 14182
imp 14183 89
imp 14184 89
imp 223 14185
imp 14186 89
= 395 244
imp 14188 89
all 14189
imp 14190 89
imp 14191 89
imp 242 14192
imp 14193 89
= 395 519
imp 14195 89
all 14196
imp 14197 89
imp 14198 89
imp 518 14199
imp 14200 89
imp 14194 14201
imp 1445 14202
all 14203
all 14204
= 169 1450
imp 14206 89
all 14207
imp 14208 89
+ 1455 17
= 127 14210
imp 14211 89
all 14212
imp 14213 89
imp 14214 89
imp 14209 14215
imp 14216 89
imp 14217 89
imp 14205 14218
imp 14219 89
imp 14220 89
imp 14187 14221
imp 14222 89
imp 14223 89
all 14224
imp 14225 89
spec 4816 17 1741
= 217 6267
imp 14228 89
all 14229
imp 14230 89
+ 6272 51
= 112 14232
imp 14233 89
all 14234
imp 14235 89
imp 14236 89
imp 14231 14237
imp 14238 89
* 256 127
s 14240
= 403 14241
imp 14242 89
all 14243
imp 14244 89
* 1 14241
+ 14246 401
= 252 14247
imp 14248 89
all 14249
imp 14250 89
imp 14251 89
imp 14245 14252
imp 14253 89
imp 1208 14254
imp 510 14255
all 14256
all 14257
imp 14258 14164
imp 14259 89
imp 14260 89
imp 14239 14261
imp 14262 89
spec 14224 5 1741
mp 14239 1741 1741
= 330 2302
imp 14266 89
all 14267
imp 14268 89
* 1264 252
s 14270
= 514 14271
imp 14272 89
all 14273
imp 14274 89
* 1 14271
+ 14276 512
= 395 14277
imp 14278 89
all 14279
imp 14280 89
imp 14281 89
imp 14275 14282
imp 14283 89
imp 7015 14284
imp 14269 14285
* 256 395
s 14287
= 1512 14288
imp 14289 89
all 14290
imp 14291 89
* 1 14288
+ 14293 1510
= 309 14294
imp 14295 89
all 14296
imp 14297 89
imp 14298 89
imp 14292 14299
imp 14300 89
imp 1084 14301
imp 2972 14302
all 14303
spec 14304 5 1741
spec 14286 1 14305
= 2155 2187
imp 14307 89
all 14308
imp 14309 89
imp 7251 2493
imp 7523 14311
spec 7734 395 7735
spec 14312 748 14313
mp 510 14314 1741
spec 102 395 1741
mp 14310 14315 14316
mp 4150 14306 14317
mp 1208 14318 1741
intro 14319
intro 14320
gen 14321
gen 14322
mp 14258 1741 14323
mp 14163 14324 1741
intro 14325
mp 14260 14265 14326
intro 14327
mp 14263 14264 14328
intro 14329
mp 14226 14227 14330
intro 14331
mp 4818 1741 14332
* 4154 17
s 14334
= 693 14335
imp 14336 89
all 14337
imp 14338 89
* 1 14335
+ 14340 691
= 112 14341
imp 14342 89
all 14343
imp 14344 89
imp 14345 89
imp 14339 14346
imp 14347 89
= 563 14335
imp 14349 89
all 14350
imp 14351 89
+ 14340 127
= 112 14353
imp 14354 89
all 14355
imp 14356 89
imp 14357 89
imp 14352 14358
imp 14359 89
* 2936 112
s 14361
= 1557 14362
imp 14363 89
all 14364
imp 14365 89
* 1 14362
+ 14367 252
= 127 14368
imp 14369 89
all 14370
imp 14371 89
imp 14372 89
imp 14366 14373
imp 14374 89
= 7 14362
imp 14376 89
all 14377
imp 14378 89
+ 14367 5
= 127 14380
imp 14381 89
all 14382
imp 14383 89
imp 14384 89
imp 14379 14385
imp 14386 89
imp 14387 4942
imp 14375 14388
* 2979 127
s 14390
= 169 14391
imp 14392 89
all 14393
imp 14394 89
* 1 14391
+ 14396 17
= 252 14397
imp 14398 89
all 14399
imp 14400 89
imp 14401 89
imp 14395 14402
imp 14403 89
= 7 14391
imp 14405 89
all 14406
imp 14407 89
+ 14396 5
= 252 14409
imp 14410 89
all 14411
imp 14412 89
imp 14413 89
imp 14408 14414
imp 14415 89
imp 14416 104
imp 14404 14417
all 14418
imp 7015 104
imp 7003 14420
all 14421
all 14422
= 309 664
imp 14424 89
all 14425
imp 14426 89
imp 14427 89
imp 662 14428
imp 14429 89
= 309 676
imp 14431 89
all 14432
imp 14433 89
imp 14434 89
imp 675 14435
imp 14436 89
imp 14437 104
imp 14430 14438
all 14439
all 14440
all 14441
spec 689 17 1741
spec 14442 5 14443
spec 14423 420 14444
spec 14419 112 14445
spec 14389 2910 14446
mp 14360 14447 1741
= 1557 531
imp 14449 89
all 14450
imp 14451 89
= 2052 748
imp 14453 89
all 14454
imp 14455 89
* 748 112
s 14457
= 7 14458
imp 14459 89
all 14460
imp 14461 89
* 1 14458
+ 14463 5
= 127 14464
imp 14465 89
all 14466
imp 14467 89
imp 14468 89
imp 14462 14469
imp 14470 89
= 312 14362
imp 14472 89
all 14473
imp 14474 89
+ 14367 310
= 127 14476
imp 14477 89
all 14478
imp 14479 89
imp 14480 89
imp 14475 14481
imp 14482 89
imp 14471 14483
imp 14456 14484
imp 4150 14255
all 14486
spec 14487 127 1741
spec 14485 1 14488
spec 92 420 1741
mp 14452 14489 14490
mp 14163 14491 1741
mp 14348 14448 14492
mp 14143 14333 14493
intro 14494
mp 14146 14180 14495
intro 14496
mp 14179 1741 14497
intro 14498
gen 14499
mp 14165 14172 14500
intro 14501
dne 14502
intro 14503
mp 771 1741 1741
intro 14505
intro 14506
mp 773 1741 14507
intro 14508
dne 14509
mp 771 14504 14510
intro 14511
mp 755 1741 1741
intro 14513
intro 14514
mp 773 1741 14515
intro 14516
dne 14517
mp 755 14512 14518
intro 14519
mp 774 1741 1741
intro 14521
intro 14522
mp 776 1741 14523
intro 14524
dne 14525
mp 774 14520 14526
intro 14527
mp 776 1741 6905
intro 14529
dne 14530
mp 232 14528 14531
intro 14532
mp 777 14533 1741
mp 14149 1741 14534
intro 14535
gen 14536
mp 779 1741 14537
intro 14538
dne 14539
mp 14142 1741 14540
intro 14541
gen 14542
mp 782 1741 14543
intro 14544
dne 14545
intro 14546
gen 14547
gen 14548
gen 14549
mp 809 14141 14550
intro 14551
imp 651 89
all 14553
+ 1032 5
= 14555 17
imp 14556 89
all 14557
imp 14558 89
imp 14559 89
imp 675 14560
imp 14561 89
imp 14562 89
all 14563
imp 14564 89
* 193 5
spec 735 14566 1741
spec 14565 17 14567
imp 683 89
all 14569
imp 14570 89
spec 14569 1 1741
= 14555 252
imp 14573 89
all 14574
imp 14575 89
imp 14576 89
imp 675 14577
imp 14578 89
imp 14579 683
* 958 1
+ 14581 5
= 14582 395
imp 14583 89
all 14584
imp 14585 89
imp 14586 89
imp 6066 14587
imp 14588 89
imp 14589 6075
all 14590
= 644 309
imp 14592 89
all 14593
imp 14594 89
imp 14595 89
imp 242 14596
imp 14597 89
= 309 244
imp 14599 89
all 14600
imp 14601 89
imp 14602 89
imp 242 14603
imp 14604 89
imp 14598 14605
all 14606
all 14607
spec 740 112 1741
spec 14608 17 14609
spec 14591 5 14610
spec 14580 1 14611
mp 651 14612 1741
mp 251 14572 14613
intro 14614
mp 14571 1741 14615
intro 14616
gen 14617
mp 14554 14568 14618
intro 14619
dne 14620
gen 14621
gen 14622
gen 14623
mp 747 14552 14624
intro 14625
mp 242 1741 1741
intro 14627
intro 14628
mp 650 1741 14629
intro 14630
dne 14631
mp 242 1741 14632
mp 648 1741 1741
intro 14634
intro 14635
mp 650 1741 14636
intro 14637
dne 14638
spec 666 1 1741
= 252 1
+ 8446 17
= 14642 42
= 1032 663
spec 66 238 1741
spec 14644 1 14645
refl 644
law 14647
subst 14643 643 243 14646 14648
= 1 14642
subst 14650 644 127 1741 14648
subst 14641 644 244 14649 14651
mp 245 14640 14652
intro 14653
mp 668 1741 14654
intro 14655
gen 14656
mp 647 14639 14657
intro 14658
dne 14659
mp 248 14633 14660
intro 14661
intro 14662
gen 14663
gen 14664
gen 14665
gen 14666
mp 741 14626 14667
intro 14668
= 629 168
imp 14670 89
all 14671
imp 14672 89
imp 14673 89
imp 628 14674
imp 14675 89
imp 14676 89
all 14677
imp 14678 89
imp 734 14679
all 14680
= 7 168
imp 14682 89
all 14683
imp 14684 89
+ 12368 5
= 14686 0
imp 14687 89
all 14688
imp 14689 89
imp 14690 89
imp 14685 14691
imp 14692 89
imp 14693 89
all 14694
imp 14695 89
ind 734
+ 58 0
= 14698 0
imp 14699 89
all 14700
imp 14701 89
imp 14702 89
imp 483 14703
imp 14704 89
spec 14694 0 1741
* 193 0
+ 14707 0
= 14708 0
spec 14700 0 1741
* 6 0
+ 14711 0
= 14712 1
mul0 193
law 14714
add0 14707
law 14716
subst 14713 14707 0 14715 14717
mp 14709 14710 14718
intro 14719
mp 14702 13192 14720
intro 14721
mp 14705 14706 14722
intro 14723
mp 14696 14697 14724
+ 600 5
= 14726 329
imp 14727 89
all 14728
imp 14729 89
imp 14730 89
imp 10661 14731
imp 14732 89
imp 14733 89
all 14734
imp 14735 89
mp 728 1741 1741
intro 14737
intro 14738
mp 730 1741 14739
intro 14740
dne 14741
+ 11775 5
= 14743 420
imp 14744 89
all 14745
imp 14746 89
imp 14747 89
imp 10748 14748
imp 14749 89
imp 14750 89
all 14751
imp 14752 89
= 6 329
imp 14754 89
= 6306 420
imp 14756 89
all 14757
imp 14758 89
+ 600 168
= 14760 329
imp 14761 89
all 14762
imp 14763 89
imp 14764 89
imp 14759 14765
imp 14766 89
spec 14751 6 1741
imp 11598 89
= 1265 5
imp 14770 89
all 14771
imp 14772 89
imp 14769 14773
imp 2493 14774
spec 210 6 1741
spec 14775 329 14776
mp 7687 14777 1741
mp 14755 14778 1741
mp 14759 1741 14779
+ 616 6
= 14781 168
spec 14762 1 1741
+ 421 168
= 14784 1
s 629
+ 421 17
s 14787
= 14788 193
refl 14786
law 14790
subst 14789 629 17 1741 14791
addS 616 5
law 14793
subst 14785 14786 168 14792 14794
mp 14782 14783 14795
intro 14796
mp 14764 14780 14797
intro 14798
mp 14767 14768 14799
intro 14800
mp 14753 1741 14801
intro 14802
+ 600 0
= 14804 329
imp 14805 89
all 14806
imp 14807 89
imp 14808 89
imp 8566 14809
imp 14810 89
spec 14751 0 1741
spec 483 112 1741
mp 8566 1741 14813
* 329 193
+ 14815 0
= 14816 168
spec 14806 193 1741
* 420 6
+ 14819 0
= 14820 1
+ 616 329
+ 421 420
= 14823 1
+ 64 1
+ 64 168
= 14825 14826
= 1 420
subst 13251 6 329 1741 13482
refl 329
law 14830
subst 14828 329 6 14829 14831
+ 58 6
refl 14833
law 14834
subst 14827 6 329 14832 14835
subst 14824 14781 168 14795 14836
mulS 329 1
law 14838
add0 14815
law 14840
subst 14821 14815 14822 14839 14841
subst 14821 14822 168 14837 14842
mp 14817 14818 14843
intro 14844
mp 14808 14814 14845
intro 14846
mp 14811 14812 14847
intro 14848
mp 14753 1741 14849
intro 14850
mp 14755 14803 14851
intro 14852
dne 14853
mp 14753 1741 14854
intro 14855
gen 14856
mp 727 14742 14857
intro 14858
dne 14859
intro 14860
mp 628 1741 1741
intro 14862
intro 14863
mp 730 1741 14864
intro 14865
dne 14866
mp 628 14861 14867
mp 14736 1741 14868
intro 14869
gen 14870
mp 733 1741 14871
intro 14872
dne 14873
intro 14874
gen 14875
mp 14681 14725 14876
gen 14877
mp 736 14669 14878
intro 14879
= 17 51
= 563 6267
imp 14882 89
all 14883
imp 14884 89
+ 6272 127
= 112 14886
imp 14887 89
all 14888
imp 14889 89
imp 14890 89
imp 14885 14891
imp 14892 89
= 112 1
imp 6280 14894
imp 14893 14895
= 169 6229
imp 14897 89
all 14898
imp 14899 89
+ 6234 17
= 127 14901
imp 14902 89
all 14903
imp 14904 89
imp 14905 89
imp 14900 14906
imp 14907 89
= 7 6229
imp 14909 89
all 14910
imp 14911 89
+ 6234 5
= 127 14913
imp 14914 89
all 14915
imp 14916 89
imp 14917 89
imp 14912 14918
imp 14919 89
imp 14920 104
imp 14908 14921
all 14922
= 395 664
imp 14924 89
all 14925
imp 14926 89
imp 14927 89
imp 662 14928
imp 14929 89
= 395 676
imp 14931 89
all 14932
imp 14933 89
imp 14934 89
imp 675 14935
imp 14936 89
imp 14937 104
imp 14930 14938
all 14939
all 14940
all 14941
spec 689 5 1741
spec 14942 1 14943
spec 687 0 14944
spec 14923 17 14945
spec 14896 51 14946
mp 342 14947 1741
mp 232 14948 1741
intro 14949
mp 342 1741 1741
intro 14951
intro 14952
mp 710 1741 14953
intro 14954
dne 14955
mp 342 14950 14956
intro 14957
mp 709 1741 1741
intro 14959
intro 14960
mp 710 1741 14961
intro 14962
dne 14963
mp 709 14958 14964
intro 14965
mp 711 1741 1741
intro 14967
intro 14968
mp 713 1741 14969
intro 14970
dne 14971
mp 711 14966 14972
intro 14973
mp 713 1741 6905
intro 14975
dne 14976
mp 232 14974 14977
intro 14978
mp 714 14979 1741
mp 14881 1741 14980
intro 14981
gen 14982
mp 716 1741 14983
intro 14984
dne 14985
mp 1744 1741 14986
intro 14987
gen 14988
mp 719 1741 14989
intro 14990
dne 14991
intro 14992
gen 14993
gen 14994
mp 724 14880 14995
intro 14996
+ 1032 17
= 14998 252
imp 14999 89
all 15000
imp 15001 89
imp 15002 89
imp 662 15003
imp 15004 89
+ 8619 112
= 15006 395
imp 15007 89
all 15008
imp 15009 89
imp 15010 89
imp 8427 15011
imp 15012 89
= 7 7791
imp 15014 89
all 15015
imp 15016 89
+ 8619 5
= 15018 395
imp 15019 89
all 15020
imp 15021 89
imp 15022 89
imp 15017 15023
imp 15024 89
imp 15025 1745
imp 15013 15026
+ 8631 17
= 15028 309
imp 15029 89
all 15030
imp 15031 89
imp 15032 89
imp 7826 15033
imp 15034 89
= 7 7822
imp 15036 89
all 15037
imp 15038 89
+ 8631 5
= 15040 309
imp 15041 89
all 15042
imp 15043 89
imp 15044 89
imp 15039 15045
imp 15046 89
imp 15047 104
imp 15035 15048
all 15049
= 617 400
imp 15051 89
all 15052
imp 15053 89
imp 15054 89
imp 615 15055
imp 15056 89
= 629 400
imp 15058 89
all 15059
imp 15060 89
imp 15061 89
imp 628 15062
imp 15063 89
imp 15064 104
imp 15057 15065
all 15066
all 15067
spec 641 127 1741
spec 15068 237 15069
spec 15050 5 15070
spec 15027 1 15071
+ 7796 5
= 395 15073
imp 15074 89
all 15075
imp 15076 89
imp 15077 89
imp 15017 15078
imp 15079 89
imp 15080 15025
+ 8653 5
= 15082 309
imp 15083 89
all 15084
imp 15085 89
imp 15086 89
imp 1075 15087
imp 15088 89
imp 1084 15089
all 15090
= 400 244
imp 15092 89
all 15093
imp 15094 89
imp 15095 89
imp 242 15096
imp 15097 89
= 644 400
imp 15099 89
all 15100
imp 15101 89
imp 15102 89
imp 242 15103
imp 15104 89
imp 15098 15105
all 15106
all 15107
spec 655 127 1741
spec 15108 112 15109
spec 15091 17 15110
spec 15081 5 15111
mp 671 15112 1741
mp 15005 15072 15113
spec 15081 1 15111
mp 683 15115 1741
mp 14579 15114 15116
intro 15117
intro 15118
gen 15119
gen 15120
gen 15121
gen 15122
gen 15123
mp 690 14997 15124
intro 15125
mp 250 1741 14629
intro 15127
dne 15128
mp 242 1741 15129
spec 15000 1 1741
= 14642 1
subst 15132 244 127 8368 14649
mp 645 15131 15133
intro 15134
mp 15002 1741 15135
intro 15136
gen 15137
mp 247 8358 15138
intro 15139
dne 15140
mp 648 15130 15141
intro 15142
intro 15143
gen 15144
gen 15145
gen 15146
gen 15147
mp 656 15126 15148
intro 15149
imp 602 89
all 15151
= 598 14787
= 8999 4414
= 127 112
imp 15154 15155
= 4393 13
= 252 5
imp 15157 15158
all 15159
spec 46 112 1741
spec 15160 17 15161
spec 15156 421 15162
+ 12236 127
= 15164 1
= 395 1
+ 11775 112
+ 12236 112
= 15167 15168
= 330 531
imp 15170 89
all 15171
imp 15172 89
= 563 748
imp 15174 89
all 15175
imp 15176 89
+ 532 112
= 15178 395
+ 11775 127
= 15180 395
imp 15181 204
imp 15179 15182
imp 15177 15183
= 1557 2187
imp 15185 89
all 15186
imp 15187 89
+ 1449 127
= 15189 309
* 748 1
+ 15191 252
= 15192 309
imp 15193 204
imp 15190 15194
imp 15188 15195
all 15196
= 2052 2302
imp 15198 89
all 15199
imp 15200 89
+ 2188 252
= 15202 400
* 2187 1
+ 15204 17
= 15205 400
imp 15206 204
imp 15203 15207
imp 15201 15208
all 15209
all 15210
= 563 2968
imp 15212 89
all 15213
imp 15214 89
+ 2545 112
= 15216 511
* 2302 1
+ 15218 17
= 15219 511
imp 15220 204
imp 15217 15221
imp 15215 15222
all 15223
all 15224
all 15225
= 598 1509
= 601 1509
imp 15228 204
imp 15227 15229
imp 597 15230
all 15231
all 15232
all 15233
all 15234
spec 610 252 1741
spec 15235 127 15236
spec 15226 17 15237
spec 15211 112 15238
spec 15197 1 15239
spec 15184 5 15240
mp 15173 15241 1741
mp 602 15242 1741
mp 599 15243 1741
mp 108 1929 15244
= 1557 748
imp 15246 89
all 15247
imp 15248 89
= 15164 395
= 15167 395
imp 15251 451
imp 15250 15252
imp 15249 15253
= 2052 2187
imp 15255 89
all 15256
imp 15257 89
+ 1449 252
= 15259 309
+ 15191 127
= 15261 309
imp 15262 204
imp 15260 15263
imp 15258 15264
all 15265
= 2219 2302
imp 15267 89
all 15268
imp 15269 89
+ 2188 395
= 15271 400
imp 15272 15207
imp 15270 15273
all 15274
all 15275
spec 15226 112 15237
spec 15276 17 15277
spec 15266 5 15278
spec 15254 1 15279
mp 597 15280 1741
mp 599 15281 1741
mp 602 15282 1741
mp 204 15245 15283
subst 4301 5 1 15284 4303
subst 2666 1 5 15285 2736
refl 14787
law 15287
subst 15169 5 1 15286 15288
= 1 15178
refl 601
law 15291
subst 15290 601 252 1741 15292
subst 15166 601 14787 15289 15293
subst 15165 252 14787 15294 1741
mp 15153 15163 15295
mp 4941 1741 15296
intro 15297
gen 15298
mp 15152 1741 15299
intro 15300
dne 15301
mp 37 1741 15302
intro 15303
gen 15304
mp 620 1741 15305
intro 15306
dne 15307
intro 15308
mp 633 1741 1741
intro 15310
intro 15311
mp 635 1741 15312
intro 15313
dne 15314
mp 633 15309 15315
intro 15316
mp 635 1741 14864
intro 15318
dne 15319
mp 628 15317 15320
intro 15321
mp 636 15322 1741
intro 15323
mp 621 1741 1741
intro 15325
intro 15326
mp 623 1741 15327
intro 15328
dne 15329
mp 621 15324 15330
intro 15331
mp 615 1741 1741
intro 15333
intro 15334
mp 623 1741 15335
intro 15336
dne 15337
mp 615 15332 15338
intro 15339
mp 624 15340 1741
intro 15341
intro 15342
gen 15343
gen 15344
gen 15345
gen 15346
mp 642 15150 15347
intro 15348
s 15164
+ 15350 1
= 15351 15164
imp 15352 89
all 15353
imp 15354 89
spec 181 598 1741
+ 15178 1
= 15357 15164
imp 15358 89
all 15359
imp 15360 89
= 15351 15178
imp 15362 89
all 15363
imp 15364 89
+ 14457 252
s 15366
+ 15367 1
+ 13987 127
= 15368 15369
imp 15370 89
all 15371
imp 15372 89
+ 15369 1
= 15374 5
imp 15375 89
all 15376
imp 15377 89
= 15368 5
imp 15379 89
all 15380
imp 15381 89
imp 15378 15382
imp 15373 15383
* 2187 127
+ 15385 395
s 15386
+ 15387 1
= 15388 17
imp 15389 89
all 15390
imp 15391 89
= 15388 5
imp 15393 89
all 15394
imp 15395 89
imp 108 15396
imp 15392 15397
all 15398
s 598
spec 125 15400 1741
spec 15399 601 15401
spec 15384 598 15402
+ 12236 531
+ 15404 1
= 15405 15178
imp 15406 89
all 15407
imp 15408 89
= 15351 15404
imp 15410 89
all 15411
imp 15412 89
+ 14457 748
= 15368 15414
imp 15415 89
all 15416
imp 15417 89
+ 15414 1
= 15419 5
imp 15420 89
all 15421
imp 15422 89
imp 15423 15382
imp 15418 15424
spec 15399 14823 15401
spec 15425 601 15426
+ 12236 420
+ 15428 1
= 15429 15404
imp 15430 89
all 15431
imp 15432 89
= 15351 15428
imp 15434 89
all 15435
imp 15436 89
+ 14457 531
= 15368 15438
imp 15439 89
all 15440
imp 15441 89
+ 15438 1
= 15443 5
imp 15444 89
all 15445
imp 15446 89
imp 15447 15382
imp 15442 15448
+ 421 329
spec 15399 15450 15401
spec 15449 14823 15451
= 15400 15450
= 15350 1
imp 15454 15382
spec 110 15400 1741
spec 15455 15450 15456
= 1 15428
addS 421 112
law 15459
refl 15450
law 15461
subst 15458 15450 15400 15460 15462
mp 15453 15457 15463
mp 15437 15452 15464
+ 12236 1
= 15466 12236
imp 15467 89
all 15468
imp 15469 89
+ 14457 1
= 15471 14457
imp 15472 89
all 15473
imp 15474 89
+ 14457 5
= 15443 15476
imp 15477 89
all 15478
imp 15479 89
imp 2049 15480
imp 15475 15481
+ 15385 1
= 15483 15385
imp 15484 89
all 15485
imp 15486 89
+ 15385 17
+ 15488 1
+ 15385 5
= 15489 15490
imp 15491 89
all 15492
imp 15493 89
imp 108 15494
imp 15487 15495
all 15496
+ 6766 1
= 15498 112
imp 15499 89
all 15500
imp 15501 89
+ 6766 17
+ 15503 1
= 15504 135
imp 15505 89
all 15506
imp 15507 89
imp 108 15508
imp 15502 15509
all 15510
all 15511
spec 144 421 1741
spec 15512 421 15513
spec 15497 329 15514
spec 15482 420 15515
spec 92 421 1741
mp 15470 15516 15517
mp 597 15518 1741
mp 15433 15465 15519
mp 15413 15427 15520
+ 532 1
= 15522 15178
imp 15523 89
all 15524
imp 15525 89
= 15405 532
imp 15527 89
all 15528
imp 15529 89
= 15419 13987
imp 15531 89
all 15532
imp 15533 89
= 13988 5
imp 15535 89
all 15536
imp 15537 89
imp 15538 15423
imp 15534 15539
+ 15385 2187
+ 15541 1
= 15542 17
imp 15543 89
all 15544
imp 15545 89
= 15542 5
imp 15547 89
all 15548
imp 15549 89
imp 108 15550
imp 15546 15551
all 15552
spec 125 14823 1741
spec 15553 600 15554
spec 15540 601 15555
* 531 168
+ 15557 1
= 15558 532
imp 15559 89
all 15560
imp 15561 89
= 15405 15557
imp 15563 89
all 15564
imp 15565 89
* 748 329
= 15419 15567
imp 15568 89
all 15569
imp 15570 89
+ 15567 1
= 15572 5
imp 15573 89
all 15574
imp 15575 89
imp 15576 15423
imp 15571 15577
spec 15553 14819 15554
spec 15578 600 15579
= 14823 14819
= 15404 1
imp 15582 15423
spec 110 14823 1741
spec 15583 14819 15584
= 1 15557
mulS 420 5
law 15587
refl 14819
law 15589
subst 15586 14819 14823 15588 15590
mp 15581 15585 15591
mp 15566 15580 15592
= 15572 1449
imp 15594 89
all 15595
imp 15596 89
imp 2493 15597
imp 14456 15598
= 2219 2187
imp 15600 89
all 15601
imp 15602 89
= 13997 2188
imp 15604 89
all 15605
imp 15606 89
imp 108 15607
imp 15603 15608
all 15609
= 2303 112
imp 15611 89
all 15612
imp 15613 89
* 2302 17
+ 15615 1
= 15616 148
imp 15617 89
all 15618
imp 15619 89
imp 108 15620
imp 15614 15621
all 15622
all 15623
spec 157 420 1741
spec 15624 420 15625
spec 15610 6 15626
spec 15599 1 15627
mp 14452 15628 14490
mp 186 15629 1741
mp 15562 15593 15630
mp 15530 15556 15631
= 601 601
spec 15524 17 1741
mp 15633 15634 15292
intro 15635
mp 15526 15632 15636
mp 15409 15521 15637
mp 15365 15403 15638
= 601 598
= 15178 1
imp 15641 15378
spec 110 601 1741
spec 15642 598 15643
= 1 15164
refl 598
law 15646
subst 15645 598 252 1741 15647
subst 15641 252 598 15648 1741
mp 15640 15644 15649
mp 15361 15639 15650
mp 15355 15356 15651
intro 15652
imp 204 89
spec 486 1 1741
spec 485 5 15655
mp 15654 15656 1741
mp 186 15653 15657
intro 15658
dne 15659
intro 15660
intro 15661
intro 15662
gen 15663
gen 15664
gen 15665
gen 15666
gen 15667
gen 15668
mp 611 15349 15669
intro 15670
imp 2653 1253
imp 1500 15672
spec 5359 112 5360
spec 15673 51 15674
mp 495 15675 1741
mp 503 15676 1741
mp 1652 5354 15677
intro 15678
dne 15679
intro 15680
mp 504 1741 15681
= 113 0
imp 15683 89
all 15684
imp 15685 89
imp 1117 308
imp 945 15687
spec 3173 17 3174
spec 15688 0 15689
mp 499 15690 1741
imp 14894 1117
spec 110 17 1741
spec 15692 0 15693
mp 505 15694 1741
mp 15686 15691 15695
mp 1302 5381 15696
intro 15697
dne 15698
intro 15699
mp 506 1741 15700
spec 574 1 1741
mp 456 7752 1741
intro 15703
mp 459 5981 15704
intro 15705
mp 462 15702 15706
intro 15707
intro 15708
intro 15709
mp 578 15701 15710
intro 15711
mp 581 15682 15712
intro 15713
intro 15714
intro 15715
intro 15716
intro 15717
intro 15718
gen 15719
gen 15720
gen 15721
gen 15722
mp 593 15671 15723
intro 15724
mp 186 1741 15657
intro 15726
dne 15727
intro 15728
gen 15729
gen 15730
mp 491 15725 15731
intro 15732
imp 2666 89
spec 209 5 10866
imp 912 451
spec 206 5 1741
spec 15736 1 15737
mp 200 15738 1741
mp 204 15735 15739
spec 13381 1 13382
subst 2666 1 5 1741 2736
mp 104 15741 15742
mp 108 1741 15743
intro 15744
mp 15734 15740 15745
intro 15746
gen 15747
gen 15748
mp 487 15733 15749
intro 15750
imp 97 483
spec 175 0 1741
spec 15752 1 15753
mp 97 15754 5192
gen 15755
mp 484 15751 15756
intro 15757
mp 470 1741 1741
intro 15759
intro 15760
mp 472 1741 15761
intro 15762
dne 15763
mp 467 1741 1741
intro 15765
intro 15766
mp 469 15764 15767
intro 15768
dne 15769
mp 383 15770 1741
mp 387 15771 1741
intro 15772
intro 15773
intro 15774
gen 15775
gen 15776
gen 15777
mp 479 15758 15778
intro 15779
imp 709 276
imp 15781 89
imp 15782 89
imp 232 15783
imp 15784 89
imp 15785 89
all 15786
imp 15787 89
imp 15788 89
all 15789
imp 15790 89
= 7 6266
imp 15792 89
all 15793
imp 15794 89
imp 15795 89
imp 308 15796
imp 15797 89
imp 15798 89
imp 15791 15799
imp 15800 89
spec 366 51 1741
spec 287 5 1741
mp 15791 1741 15803
= 1 6266
refl 218
law 15806
subst 15805 218 5 10456 15807
subst 186 5 218 15808 1741
mp 15795 7642 15809
intro 15810
mp 15798 15804 15811
intro 15812
mp 15801 15802 15813
intro 15814
intro 15815
intro 15816
mp 370 5353 15817
intro 15818
mp 373 5352 15819
intro 15820
intro 15821
gen 15822
gen 15823
mp 379 15780 15824
intro 15825
= 51 225
imp 15827 89
all 15828
imp 15829 89
imp 15830 89
imp 223 15831
imp 15832 89
= 51 244
imp 15834 89
all 15835
imp 15836 89
imp 15837 89
imp 242 15838
imp 15839 89
s 452
+ 15841 1
= 15842 258
imp 15843 89
all 15844
imp 15845 89
+ 263 452
= 51 15847
imp 15848 89
all 15849
imp 15850 89
imp 15851 89
imp 15846 15852
imp 15853 89
imp 15840 15854
imp 236 15855
all 15856
all 15857
imp 15833 89
imp 15858 15859
imp 15860 89
imp 15861 89
imp 15833 15862
imp 15863 89
imp 15864 89
all 15865
imp 15866 89
spec 285 51 1741
s 11160
= 217 15869
imp 15870 89
all 15871
imp 15872 89
* 1 15869
+ 15874 51
= 51 15875
imp 15876 89
all 15877
imp 15878 89
imp 15879 89
imp 15873 15880
imp 15881 89
* 168 51
s 15883
= 7 15884
imp 15885 89
all 15886
imp 15887 89
* 1 15884
+ 15889 5
= 51 15890
imp 15891 89
all 15892
imp 15893 89
imp 15894 89
imp 15888 15895
imp 15896 89
+ 13841 1
* 256 51
s 15899
= 15898 15900
imp 15901 89
all 15902
imp 15903 89
* 1 15900
+ 15905 355
= 51 15906
imp 15907 89
all 15908
imp 15909 89
imp 15910 89
imp 15904 15911
imp 15912 89
imp 15897 15913
imp 236 15914
all 15915
all 15916
imp 15882 89
imp 15917 15918
imp 15919 89
imp 15920 89
imp 15882 15921
imp 15922 89
spec 15865 51 1741
+ 216 0
= 15925 15869
spec 15871 0 1741
= 15925 1
+ 51 51
= 1 15869
= 15869 1
= 1 15929
= 15929 1
+ 51 0
s 15934
= 15935 193
add0 51
law 15937
refl 15935
law 15939
subst 15936 15934 51 15938 15940
addS 51 0
law 15942
subst 15933 15935 216 15941 15943
refl 15929
law 15945
subst 15932 15929 216 15944 15946
= 15869 193
refl 15869
law 15949
subst 15948 11160 51 11175 15950
subst 15931 216 15929 15947 15951
subst 15930 15869 15929 15952 15950
+ 15929 0
add0 15929
law 15955
= 15925 11633
refl 15925
law 15958
subst 15957 216 15929 15947 15959
subst 15928 15954 15929 15956 15960
subst 15928 15929 15869 15953 15961
mp 15926 15927 15962
intro 15963
mp 15873 1741 15964
* 0 15869
+ 15966 51
= 51 15967
spec 15877 0 1741
= 1 15967
= 15967 1
+ 0 51
spec 3 51 1741
= 15967 11628
= 15966 1
* 0 15929
spec 49 15929 1741
= 15966 48
refl 15966
law 15979
subst 15978 15869 15929 15952 15980
subst 15975 15976 0 15977 15981
refl 15967
law 15983
subst 15974 15966 0 15982 15984
subst 15971 15972 51 15973 15985
subst 15970 15967 51 15986 15984
mp 15968 15969 15987
intro 15988
mp 15879 15965 15989
intro 15990
mp 15882 1741 15991
mp 15917 1741 7747
mp 15882 15993 15991
intro 15994
mp 15920 15992 15995
intro 15996
mp 15923 15924 15997
intro 15998
mp 15867 15868 15999
intro 16000
gen 16001
mp 288 15826 16002
intro 16003
spec 7734 1 7735
spec 10638 5 16005
spec 6589 1 6590
mp 108 16007 1741
mp 187 16008 1741
mp 186 16006 16009
mp 204 16010 1741
mp 7724 7725 16011
intro 16012
dne 16013
intro 16014
intro 16015
gen 16016
gen 16017
mp 215 16004 16018
intro 16019
spec 838 1 1741
+ 420 5
= 16022 1
= 1 133
refl 135
law 16025
subst 16024 135 17 1741 16026
subst 4945 17 135 16027 4953
= 16022 128
+ 51 4414
+ 112 193
+ 127 6
= 1 16032
= 16032 1
+ 127 9211
= 16035 1
+ 51 4467
= 16037 304
spec 9441 1 9442
refl 4446
law 16040
subst 16038 113 4414 16039 16041
+ 127 304
+ 51 128
= 16043 16044
spec 9453 51 9454
spec 16045 1 16046
subst 16036 4446 16030 16042 16047
= 16032 128
refl 16031
law 16050
subst 16049 193 304 11647 16051
subst 16034 4445 16030 16048 16052
subst 16033 16031 16030 16053 16051
+ 4387 1
+ 4443 5
= 16056 1
+ 4443 1
= 16058 16044
spec 11035 112 11036
spec 16059 1 16060
subst 16057 4446 16030 16042 16061
= 16022 13
refl 330
law 16064
subst 16063 329 4387 10043 16065
subst 16023 16055 16030 16062 16066
subst 16023 16030 16031 16054 16067
subst 16029 193 5 5263 16068
subst 16023 135 17 16028 16069
mp 1579 16021 16070
intro 16071
mp 840 1741 16072
intro 16073
gen 16074
mp 196 5235 16075
intro 16076
dne 16077
mp 1582 1741 16078
intro 16079
= 112 113
subst 16081 0 1 3471 4135
subst 14894 25 5 1741 16082
mp 37 1741 16083
intro 16084
dne 16085
mp 1582 1741 16086
intro 16087
mp 192 16080 16088
intro 16089
dne 16090
mp 1582 1741 16091
intro 16092
gen 16093
mp 107 1741 16094
intro 16095
dne 16096
intro 16097
intro 16098
gen 16099
gen 16100
mp 211 16020 16101
intro 16102
= 8 168
imp 16104 89
all 16105
imp 16106 89
imp 488 16107
all 16108
imp 206 16109
all 16110
imp 97 89
imp 16112 1306
all 16113
ind 206
mp 97 1741 5192
intro 16116
dne 16117
intro 16118
gen 16119
mp 16114 16115 16120
= 25 329
imp 16122 89
all 16123
imp 16124 89
spec 175 1 1741
spec 174 17 16126
imp 5290 562
spec 16128 1 1741
= 563 6
imp 16130 89
all 16131
imp 16132 89
imp 1117 16133
spec 175 17 1741
spec 16134 1 16135
mp 121 16136 1741
subst 1586 193 5 5263 16137
mp 1582 1741 16138
intro 16139
mp 912 16129 16140
mp 451 16127 16141
subst 5542 193 5 5263 16142
mp 16125 1741 16143
intro 16144
gen 16145
mp 196 5235 16146
intro 16147
dne 16148
mp 16107 1741 16149
intro 16150
spec 97 6 1741
subst 1263 0 1 3471 16152
mp 16107 1741 16153
intro 16154
mp 192 16151 16155
intro 16156
dne 16157
intro 16158
gen 16159
intro 16160
gen 16161
mp 16111 16121 16162
mp 207 16103 16163
intro 16164
= 193 0
imp 16166 89
imp 1746 89
all 16168
imp 16169 89
imp 16167 16170
imp 198 16171
all 16172
imp 297 89
= 0 193
imp 16175 89
all 16176
imp 16177 89
imp 16174 16178
ind 198
mp 297 1741 2643
intro 16181
dne 16182
intro 16183
mp 16179 16180 16184
= 193 193
spec 16168 1 1741
mp 16186 16187 1883
intro 16188
intro 16189
intro 16190
gen 16191
mp 16173 16185 16192
mp 199 16165 16193
intro 16194
mp 186 16006 1741
spec 110 1 1741
spec 109 5 16197
subst 4301 5 1 1741 4303
mp 2666 16198 16199
mp 204 16196 16200
mp 7724 7725 16201
intro 16202
intro 16203
gen 16204
gen 16205
mp 190 16195 16206
intro 16207
nz 1
law 16209
+ 5 193
= 16211 11603
+ 1 6
= 16213 11633
imp 16214 1254
+ 1 168
= 16216 13
= 168 5
imp 16217 16218
all 16219
spec 46 193 1741
spec 16220 0 16221
spec 16215 5 16222
+ 17 6
= 16224 1
= 1 4128
refl 11603
law 16227
subst 16226 11603 5 11607 16228
subst 11583 5 11603 16229 1741
+ 17 9211
= 16231 1
+ 17 304
= 16233 11592
spec 9295 51 9296
spec 16234 1 16235
subst 16232 10498 11580 11590 16236
= 16224 25
refl 16211
law 16239
subst 16238 193 304 11647 16240
subst 16225 10497 11580 16237 16241
subst 16225 11580 7 11622 16242
subst 16225 7 11603 16230 16243
mp 16212 16223 16244
mp 16166 16210 16245
mp 89 1741 16246
intro 16247
gen 16248
mp 179 1741 16249
intro 16250
dne 16251
intro 16252
gen 16253
mp 182 16208 16254
intro 16255
spec 13492 1 1741
+ 329 5
= 16258 193
= 1 135
refl 25
law 16261
subst 16260 25 5 1741 16262
subst 4301 5 25 16263 4303
= 16258 1
+ 51 42
s 25
s 135
= 1 16268
= 16268 1
+ 42 51
+ 5 112
+ 16272 51
= 16273 1
+ 1 4385
spec 10499 17 10501
+ 1 4413
+ 5 4418
= 16278 8
refl 16277
law 16280
subst 16279 4413 4385 4417 16281
+ 16272 1
= 16283 9293
spec 22 17 8995
spec 16284 51 16285
subst 16274 16277 16275 16282 16286
subst 16274 16275 16266 16276 16287
s 42
= 1 16273
+ 42 0
s 16291
+ 16272 0
s 16293
= 16294 193
add0 42
law 16296
refl 16292
law 16298
subst 16295 16291 42 16297 16299
addS 42 0
law 16301
subst 16274 16292 16289 16300 16302
refl 16271
law 16304
subst 16290 16271 16289 16303 16305
= 16268 193
spec 4415 1 4416
refl 16267
law 16309
subst 16307 25 42 16308 16310
subst 16270 16289 16271 16306 16311
subst 16270 16271 16266 16288 16312
subst 16269 16267 16266 16313 16310
+ 4387 5
= 16315 1
+ 51 135
= 16317 304
refl 11592
law 16319
subst 16318 25 42 16308 16320
= 16055 4446
spec 11035 17 11036
spec 16322 1 16323
subst 16316 11592 16266 16321 16324
= 16258 13
refl 169
law 16327
subst 16326 168 4385 4433 16328
subst 16265 11591 16266 16325 16329
subst 16265 16266 16267 16314 16330
subst 16259 25 5 16264 16331
mp 170 16257 16332
intro 16333
mp 13494 1741 16334
intro 16335
gen 16336
mp 107 1741 16337
intro 16338
dne 16339
intro 16340
gen 16341
gen 16342
mp 176 16256 16343
intro 16344
spec 130 1 1741
+ 113 5
= 16347 18
= 4468 113
= 4467 112
imp 16349 16350
= 7167 8
= 7166 5
imp 16352 16353
all 16354
spec 40 113 1741
spec 16355 17 16356
spec 16351 5 16357
+ 4467 17
= 16359 1
+ 1 16272
+ 133 5
= 1 16362
= 16362 1
+ 4380 5
= 16365 1
+ 5 4414
spec 32 112 9311
+ 17 4467
= 16369 25
refl 9293
law 16371
subst 16370 113 4414 16039 16372
+ 4380 1
+ 17 128
= 16374 16375
spec 8953 112 8954
spec 16376 1 16377
subst 16366 9293 16367 16373 16378
subst 16366 16367 16361 16368 16379
= 16362 13
spec 9441 5 9442
refl 159
law 16383
subst 16381 135 16272 16382 16384
subst 16364 16283 16361 16380 16385
subst 16363 159 16361 16386 16384
+ 4414 5
+ 5 127
+ 16389 17
= 16390 1
+ 1 135
+ 5 133
= 16393 8
refl 16392
law 16395
subst 16394 135 16272 16382 16396
+ 16389 1
= 16398 4449
spec 22 112 8995
spec 16399 5 16400
subst 16391 16392 16361 16397 16401
= 16359 42
refl 16347
law 16404
subst 16403 113 4414 16039 16405
subst 16360 16388 16361 16402 16406
subst 16360 16361 159 16387 16407
subst 16360 159 18 1741 16408
mp 16348 16358 16409
mp 114 16346 16410
intro 16411
mp 132 1741 16412
intro 16413
gen 16414
mp 162 1741 16415
intro 16416
dne 16417
intro 16418
gen 16419
gen 16420
gen 16421
mp 167 16345 16422
intro 16423
= 13911 146
imp 16425 89
all 16426
imp 16427 89
= 13923 1403
imp 16429 89
all 16430
imp 16431 89
+ 355 3493
+ 1403 16433
= 16434 146
spec 16430 16433 1741
+ 6101 64
+ 4227 16437
= 16438 798
= 1 8841
refl 1037
law 16441
subst 16440 1037 127 1741 16442
subst 8365 127 1037 16443 8367
* 8841 5
+ 6101 16445
+ 4227 16446
* 8841 1
= 16447 16448
= 1 4467
refl 113
law 16451
subst 16450 113 17 1741 16452
subst 4945 17 113 16453 4953
= 16447 1
+ 355 1219
+ 2910 16456
+ 64 16457
* 1037 113
* 8841 4467
= 1 16460
= 16460 1
+ 5 252
* 16463 4414
+ 17 395
* 16465 16389
= 16466 1
+ 64 355
+ 2910 1219
+ 16468 16469
+ 1307 6101
+ 691 6009
+ 16471 16472
= 16473 1
+ 355 16469
+ 64 16475
+ 6101 16472
+ 1307 16477
= 16478 9706
+ 6101 2886
+ 691 11020
= 16480 16481
spec 12055 2910 12056
spec 16482 1219 16483
refl 16476
law 16485
subst 16479 16475 16457 16484 16486
+ 16471 1
+ 1307 11020
= 16488 16489
spec 9816 355 9817
spec 16490 16469 16491
subst 16474 16476 16458 16487 16492
* 5 4414
* 252 4414
+ 16494 16495
* 17 16389
* 395 16389
+ 16497 16498
= 16499 1
+ 16468 16495
+ 16471 16498
= 16502 16488
= 16498 1
+ 3498 1403
+ 9518 4227
= 16506 1
+ 2910 1403
+ 691 4227
= 16509 2886
spec 9525 112 9526
refl 16508
law 16512
subst 16510 1403 1219 16511 16513
+ 1 4227
= 16506 16515
refl 16505
law 16517
subst 16516 3498 2910 9527 16518
subst 16507 16508 16469 16514 16519
* 395 8
+ 9518 9524
= 16521 16522
* 309 8
* 309 5
+ 16525 12199
= 16524 16526
all 16527
spec 74 252 1741
spec 16528 1 16529
spec 16523 112 16530
subst 16504 16505 16469 16520 16531
refl 16501
law 16533
subst 16503 16495 16469 16532 16534
+ 1 16498
= 16499 16536
= 16497 1
+ 59 355
+ 69 6101
= 16540 11892
refl 16539
law 16542
subst 16541 59 64 11080 16543
spec 9064 1 9065
spec 72 112 16545
subst 16538 16539 16468 16544 16546
refl 16496
law 16548
subst 16537 16494 16468 16547 16549
subst 16500 16501 16470 16535 16550
* 16465 1
+ 70 9524
= 16552 16553
* 135 1
+ 882 59
= 16555 16556
all 16557
spec 80 5 1741
spec 16558 252 16559
spec 16554 4414 16560
subst 16467 16496 16470 16551 16561
subst 16467 16470 16458 16493 16562
* 16463 113
* 16465 4467
= 16565 16552
refl 16564
law 16567
subst 16566 113 4414 16039 16568
* 1 4467
= 16460 16570
spec 9156 5 9157
refl 16459
law 16573
subst 16571 1037 16463 16572 16574
subst 16462 16564 16464 16569 16575
subst 16462 16464 16458 16563 16576
subst 16461 16459 16458 16577 16574
+ 2910 355
+ 64 16579
+ 1219 16580
+ 691 6101
+ 1307 16582
+ 6009 16583
= 16584 1
+ 1219 16579
+ 64 16586
+ 6009 16582
+ 1307 16588
= 16589 9706
= 16588 1
+ 1219 355
+ 2910 16592
+ 6009 6101
+ 691 16594
= 16595 2886
+ 6009 1
+ 1 6009
= 16597 16598
spec 15 1219 1741
spec 16599 355 16600
refl 16593
law 16602
subst 16596 16592 16456 16601 16603
+ 6009 2886
+ 691 16597
= 16605 16606
+ 6036 8
+ 6036 1
+ 5 16609
= 16608 16610
all 16611
spec 34 1219 1741
spec 16612 2910 16613
spec 16607 355 16614
subst 16591 16593 16457 16604 16615
refl 16587
law 16617
subst 16590 16586 16457 16616 16618
+ 6009 9706
+ 1307 16597
= 16620 16621
spec 16612 64 16613
spec 16622 16579 16623
subst 16585 16587 16458 16619 16624
* 1037 1
+ 355 16626
+ 1219 16627
+ 6009 16446
= 16629 16597
= 16446 1
+ 64 2910
+ 355 16632
+ 1307 691
+ 6101 16634
= 16635 1
+ 355 2910
+ 64 16637
+ 6101 691
+ 1307 16639
= 16640 9706
spec 11893 2910 11894
refl 16638
law 16643
subst 16641 16637 16579 16642 16644
+ 6101 9706
= 16646 16489
spec 12055 64 12056
spec 16647 2910 16648
subst 16636 16638 16580 16645 16649
= 16446 11020
= 16445 1
* 16463 1
* 16465 5
= 16654 1
+ 59 3498
+ 69 9518
= 16657 1
+ 64 3498
+ 1307 9518
= 16660 9706
refl 16659
law 16662
subst 16661 3498 2910 9527 16663
= 16657 9531
refl 16656
law 16666
subst 16665 59 64 11080 16667
subst 16658 16659 16632 16664 16668
spec 16554 1 16560
subst 16655 16656 16632 16669 16670
= 16445 64
refl 16626
law 16673
subst 16672 1037 16463 16572 16674
subst 16652 16653 16632 16671 16675
refl 16627
law 16677
subst 16651 16626 16632 16676 16678
subst 16631 16633 16580 16650 16679
refl 16628
law 16681
subst 16630 16627 16580 16680 16682
+ 1 16446
= 16447 16684
+ 1403 16627
refl 16686
law 16687
subst 16685 1403 1219 16511 16688
subst 16455 16628 16581 16683 16689
subst 16455 16581 16458 16625 16690
subst 16455 16458 16459 16578 16691
subst 16449 113 17 16454 16692
subst 16439 1037 127 16444 16693
mp 16435 16436 16694
intro 16695
mp 16432 1741 16696
intro 16697
gen 16698
mp 116 1741 16699
intro 16700
dne 16701
mp 16428 1741 16702
intro 16703
gen 16704
mp 131 1741 16705
intro 16706
dne 16707
intro 16708
intro 16709
gen 16710
gen 16711
gen 16712
gen 16713
mp 158 16424 16714
intro 16715
+ 4377 1
= 16717 133
imp 16718 89
all 16719
imp 16720 89
+ 1406 1
= 16722 4377
imp 16723 89
all 16724
imp 16725 89
+ 4377 8
= 16727 133
spec 16724 8 1741
+ 1406 18
= 16730 4414
+ 8841 1
= 16730 16732
= 16730 1
+ 5 4440
+ 1 16735
+ 1037 113
+ 8841 4467
= 1 16738
= 16738 1
+ 16463 4414
+ 16465 16389
= 16742 1
+ 1 4440
+ 5 16744
spec 32 4440 9311
+ 252 4414
+ 5 16747
+ 395 16389
+ 17 16749
= 16750 25
= 16749 1
+ 1 4377
+ 5 1406
= 16754 8
spec 9156 112 9157
refl 16753
law 16757
subst 16755 4377 4440 16756 16758
+ 309 8
+ 5 2155
= 16760 16761
all 16762
spec 34 252 1741
spec 16763 1 16764
spec 4405 112 16765
subst 16752 16753 16744 16759 16766
refl 16748
law 16768
subst 16751 16747 16744 16767 16769
+ 16465 1
+ 17 1969
= 16771 16772
spec 8953 252 8954
spec 16773 4414 16774
subst 16743 16748 16745 16770 16775
subst 16743 16745 16736 16746 16776
+ 16463 113
+ 16465 4467
= 16779 16771
refl 16778
law 16781
subst 16780 113 4414 16039 16782
+ 1 4467
= 16738 16784
refl 16737
law 16786
subst 16785 1037 16463 16572 16787
subst 16740 16778 16741 16783 16788
subst 16740 16741 16736 16777 16789
subst 16739 16737 16736 16790 16787
+ 4440 13
+ 127 395
+ 16793 9005
= 16794 1
+ 1 16463
+ 112 16796
+ 5 16465
+ 127 16798
= 16799 1
+ 112 16463
+ 1 16801
+ 127 16465
+ 5 16803
= 16804 8
+ 127 25
= 16806 16375
spec 9453 5 9454
spec 16807 252 16808
refl 16802
law 16810
subst 16805 16801 16735 16809 16811
spec 4450 16463 9461
subst 16800 16802 16736 16812 16813
+ 252 13
+ 112 16815
+ 395 9005
+ 127 16817
= 16818 128
= 16817 1
+ 1 1037
+ 5 8841
= 16822 8
refl 16821
law 16824
subst 16823 1037 16463 16572 16825
spec 4405 5 16765
subst 16820 16821 16796 16826 16827
refl 16816
law 16829
subst 16819 16815 16796 16828 16830
+ 16793 1
+ 127 1969
= 16832 16833
+ 1037 1
= 16835 9450
all 16836
spec 23 112 1741
spec 16837 252 16838
spec 16834 13 16839
subst 16795 16816 16797 16831 16840
subst 16795 16797 16736 16814 16841
+ 4440 8
+ 16793 18
= 16844 16832
refl 16843
law 16846
subst 16845 8 13 9253 16847
+ 1 18
= 16730 16849
refl 16727
law 16851
subst 16850 4377 4440 16756 16852
subst 16734 16843 16792 16848 16853
subst 16734 16792 16736 16842 16854
subst 16734 16736 16737 16791 16855
subst 16733 113 17 16454 16856
subst 16731 1037 127 16444 16857
mp 16728 16729 16858
intro 16859
mp 16726 1741 16860
intro 16861
gen 16862
mp 116 1741 16863
intro 16864
dne 16865
mp 16721 1741 16866
intro 16867
gen 16868
mp 131 1741 16869
intro 16870
dne 16871
intro 16872
intro 16873
gen 16874
gen 16875
gen 16876
gen 16877
mp 145 16716 16878
intro 16879
= 4448 17
spec 13404 8 1741
+ 252 18
= 16883 1
= 16883 13
= 1 7166
subst 16886 4467 112 1741 7300
refl 112
law 16888
subst 10826 112 4467 16887 16889
+ 1 16389
+ 7166 5
= 1 16892
= 16892 1
+ 7476 5
= 16895 1
+ 5 8999
spec 32 127 9311
+ 17 1037
= 16899 25
spec 4394 1 4395
refl 4449
law 16902
subst 16900 128 8999 16901 16903
+ 7476 1
+ 17 1501
= 16905 16906
spec 8953 127 8954
spec 16907 1 16908
subst 16896 4449 16897 16904 16909
subst 16896 16897 16891 16898 16910
= 16892 13
spec 4394 5 4395
refl 4468
law 16914
subst 16912 4467 16389 16913 16915
subst 16894 16398 16891 16911 16916
subst 16893 4468 16891 16917 16915
+ 127 13
+ 252 9005
= 16920 1
+ 5 7166
= 16922 8
refl 16784
law 16924
subst 16923 4467 16389 16913 16925
spec 4406 1 4407
spec 9452 5 16927
subst 16921 16784 16891 16926 16928
= 16883 1501
refl 4448
law 16931
subst 16930 8 13 9253 16932
subst 16884 16919 16891 16929 16933
subst 16884 16891 4468 16918 16934
subst 16885 4467 112 16890 16935
subst 16884 113 17 16454 16936
mp 16881 16882 16937
intro 16938
mp 13406 1741 16939
intro 16940
gen 16941
mp 116 1741 16942
intro 16943
dne 16944
mp 8509 1741 16945
intro 16946
gen 16947
mp 116 1741 16948
intro 16949
dne 16950
intro 16951
intro 16952
gen 16953
gen 16954
gen 16955
mp 126 16880 16956
intro 16957
= 11603 1
spec 106 0 1741
= 4128 1
subst 16961 5 1 1741 11607
mp 16959 16960 16962
intro 16963
intro 16964
gen 16965
gen 16966
mp 111 16958 16967
intro 16968
= 11628 193
spec 100 51 1741
= 1 6
subst 16972 193 304 11647 1883
subst 11632 304 193 16973 11630
mp 16970 16971 16974
intro 16975
gen 16976
mp 103 16969 16977
intro 16978
spec 95 1 1741
spec 3 1 1741
mp 3 16980 16981
intro 16982
gen 16983
mp 98 16979 16984
intro 16985
= 11633 1
spec 90 0 1741
mp 16987 16988 11637
intro 16989
gen 16990
mp 93 16986 16991
intro 16992
* 69 193
* 5 193
* 17 16995
= 16994 16996
imp 84 16997
all 16998
* 59 0
* 1 0
* 5 17001
= 17000 17002
ind 84
* 69 0
= 17005 1
* 5 0
= 5207 70
= 1 17007
mul0 1
law 17010
refl 17001
law 17012
subst 17009 17001 0 17011 17013
refl 17007
law 17015
subst 17008 0 17001 17014 17016
= 1 5207
mul0 5
law 17019
subst 17018 17007 0 17020 17016
subst 1899 17007 17002 17017 17021
mul0 59
law 17023
subst 17006 0 17002 17022 17024
mp 17003 17004 17025
* 934 6
= 17027 1
+ 82 69
* 934 5
+ 17030 934
= 17031 1
+ 83 69
+ 12307 934
= 17034 1
+ 59 5
* 17 17036
+ 69 17
* 112 17038
= 17039 882
* 17 6
= 1 17041
mulS 5 1
law 17043
refl 16995
law 17045
subst 17042 16995 17036 17044 17046
refl 17037
law 17048
subst 17040 17036 16995 17047 17049
= 1 17039
+ 69 1
* 112 17052
+ 12307 882
= 17053 17054
spec 9882 59 9883
spec 17055 5 17056
subst 17051 17037 17033 17057 17049
subst 17035 17037 16996 17050 17058
= 17031 11385
refl 17029
law 17061
subst 17060 82 83 1741 17062
subst 17032 17033 16996 17059 17063
mulS 69 1
law 17065
subst 17028 17029 16996 17064 17066
intro 17067
gen 17068
mp 16999 17026 17069
gen 17070
gen 17071
mp 87 16993 17072
intro 17073
+ 112 17
* 17075 5
= 17076 1
* 1 18
* 5 17075
= 17079 1
+ 5078 64
+ 355 1307
= 17082 1
+ 70 64
+ 148 1307
= 17085 5155
spec 66 1 1741
spec 65 5 17087
refl 17084
law 17089
subst 17086 64 59 17088 17090
+ 1 1307
= 17082 17092
spec 65 17 17087
refl 17081
law 17095
subst 17093 5078 70 17094 17096
subst 17083 17084 77 17091 17097
* 5 113
+ 355 59
= 17099 17100
spec 73 17 9100
spec 17101 5 17102
subst 17080 17081 77 17098 17103
* 17075 1
* 1 17075
= 17105 17106
spec 66 18 1741
spec 17107 1 17108
subst 17077 17078 77 17104 17109
gen 17110
gen 17111
gen 17112
mp 81 17074 17113
intro 17114
* 17 16211
* 17 193
+ 69 17117
= 17116 17118
imp 72 17119
all 17120
* 5 11633
+ 59 17007
= 17122 17123
ind 72
* 17 11603
= 17126 1
= 69 1
+ 59 0
+ 69 0
= 17130 17052
refl 17129
law 17132
subst 17131 0 17007 17021 17133
= 1 17130
add0 59
law 17136
subst 17135 17129 59 17137 17133
subst 17128 17129 17123 17134 17138
= 17126 70
refl 17122
law 17141
subst 17140 11633 1 11637 17142
subst 17127 59 17123 17139 17143
mp 17124 17125 17144
* 112 16224
= 17146 1
* 17 9
s 18
* 112 17149
= 17150 1
+ 68 17
* 112 18
+ 17153 112
= 17154 1
+ 71 17
+ 934 148
+ 17157 112
= 17158 1
+ 70 17
+ 69 17160
+ 148 112
+ 934 17162
+ 934 1
= 17163 17164
* 112 6
= 1 17166
mulS 17 1
law 17168
refl 17117
law 17170
subst 17167 17117 17160 17169 17171
refl 17161
law 17173
subst 17165 17160 17117 17172 17174
+ 17157 1
+ 934 5155
= 17176 17177
+ 4003 5
+ 17179 1
+ 4003 8
= 17180 17181
all 17182
spec 23 69 1741
spec 17183 70 17184
spec 17178 17 17185
subst 17159 17161 17118 17175 17186
= 17154 4414
refl 17152
law 17189
subst 17188 68 71 1741 17190
subst 17155 17156 17118 17187 17191
mulS 17 8
law 17193
subst 17151 17152 17118 17192 17194
= 17146 882
addS 5 1
law 17197
refl 17116
law 17199
subst 17196 16211 9 17198 17200
subst 17147 17148 17118 17195 17201
intro 17202
gen 17203
mp 17121 17145 17204
gen 17205
gen 17206
mp 75 17115 17207
intro 17208
= 16995 14566
imp 65 17210
all 17211
= 17001 48
ind 65
= 17007 1
* 0 5
= 1 17216
spec 49 1 1741
refl 48
law 17219
subst 17217 48 0 17218 17220
subst 17215 0 48 17221 17011
mp 17213 17214 17222
= 17041 1
= 17038 1
+ 64 5
* 6 17
= 1 17227
spec 62 1 1741
spec 61 5 17229
refl 14566
law 17231
subst 17228 14566 17226 17230 17232
= 17038 42
refl 17036
law 17235
subst 17234 59 64 1741 17236
subst 17225 17226 14566 17233 17237
subst 17224 17036 14566 17238 17044
intro 17239
gen 17240
mp 17212 17223 17241
gen 17242
mp 67 17209 17243
intro 17244
* 6 193
+ 16995 193
= 17246 17247
imp 61 17248
all 17249
+ 17001 0
= 14707 17251
ind 61
= 14711 1
+ 17007 0
= 1 17255
add0 17001
law 17257
refl 17251
law 17259
subst 17256 17251 17001 17258 17260
subst 1899 17001 17251 17261 17014
subst 17254 0 17251 17262 14715
mp 17252 17253 17263
* 168 6
= 17265 1
+ 11857 168
= 17267 1
+ 60 6
+ 69 5
+ 17270 168
= 17271 1
+ 60 5
s 17273
+ 17270 17
s 17275
= 17276 1
+ 17036 1
s 17278
+ 17038 5
s 17280
= 17281 1
+ 17036 193
+ 17038 6
= 17284 16213
refl 17283
law 17286
subst 17285 17036 16995 17047 17287
= 1 17284
addS 17036 1
law 17290
subst 17289 17283 17279 17291 17287
subst 17282 17283 17247 17288 17292
= 17276 193
+ 17270 1
+ 17052 5
= 17295 17296
+ 1020 1
+ 17164 5
= 17298 17299
all 17300
spec 29 59 1741
spec 17301 1 17302
spec 17297 5 17303
refl 17274
law 17305
subst 17294 17273 17278 17304 17306
subst 17277 17279 17247 17293 17307
addS 60 5
law 17309
subst 17272 17274 17247 17308 17310
= 17267 16216
subst 17312 58 60 1741 14835
subst 17268 17269 17247 17311 17313
mulS 6 1
law 17315
subst 17266 14833 17247 17314 17316
intro 17317
gen 17318
mp 17250 17264 17319
gen 17320
mp 63 17245 17321
intro 17322
* 51 193
= 17324 193
imp 56 17325
all 17326
* 51 0
= 17328 0
ind 56
mul0 51
law 17331
mp 17329 17330 17332
* 51 6
= 17334 1
+ 55 51
+ 218 51
= 17337 1
+ 55 0
s 17339
+ 218 0
s 17341
= 17342 1
subst 13681 55 1 1741 13683
= 17342 193
add0 55
law 17346
refl 17340
law 17348
subst 17345 17339 55 17347 17349
subst 17343 13674 193 17344 17350
addS 55 0
law 17352
subst 17338 17340 193 17351 17353
mulS 51 1
law 17355
subst 17335 17336 193 17354 17356
intro 17357
gen 17358
mp 17327 17333 17359
mp 57 17323 17360
intro 17361
= 9047 1
+ 17001 1
+ 17007 5
= 17365 1
= 17365 13
refl 17364
law 17368
subst 17367 17001 0 17011 17369
subst 17366 2 1 16981 17370
mulS 1 0
law 17372
subst 17363 17364 1 17371 17373
gen 17374
mp 54 17362 17375
intro 17376
* 0 193
= 17378 0
imp 49 17379
all 17380
* 0 0
= 17382 0
ind 49
mul0 0
law 17385
mp 17383 17384 17386
* 0 6
= 17388 1
+ 48 0
+ 17216 0
= 17391 1
add0 48
law 17393
subst 17392 48 0 1741 17394
mulS 0 1
law 17396
subst 17389 17390 0 17395 17397
intro 17398
gen 17399
mp 17381 17387 17400
mp 50 17377 17401
intro 17402
= 113 25
imp 17404 4941
= 128 8
= 127 5
imp 17406 17407
all 17408
spec 40 17 1741
spec 17409 5 17410
spec 17405 1 17411
= 135 1
= 16272 1
spec 14 5 11629
subst 17414 13 8 17415 1741
subst 17413 42 8 17416 16308
mp 36 17412 17417
intro 17418
gen 17419
gen 17420
gen 17421
mp 47 17403 17422
intro 17423
+ 17 193
= 17425 16211
imp 17426 37
imp 38 17427
all 17428
= 11603 11633
imp 17430 104
ind 38
subst 16961 11633 1 11637 1741
subst 1745 11603 1 17433 16229
intro 17434
mp 17431 17432 17435
= 16267 9
inj 25 8
law 17438
+ 112 6
= 17440 1
subst 17441 16211 9 17198 1741
= 1 17440
addS 17 1
law 17444
refl 17425
law 17446
subst 17443 17425 16267 17445 17447
subst 16270 17425 9 17442 17448
mp 17437 17439 17449
mp 36 1741 17450
intro 17451
intro 17452
gen 17453
mp 17429 17436 17454
gen 17455
gen 17456
mp 41 17424 17457
intro 17458
+ 112 18
= 17460 1
+ 17075 5
= 17462 1
+ 9005 1
+ 17 112
+ 17465 1
= 17466 9733
spec 8953 17 8954
spec 17467 1 17468
= 17462 13
spec 4415 5 4416
refl 19
law 17472
subst 17470 18 9005 17471 17473
subst 17463 17464 31 17469 17474
= 1 17462
+ 17075 1
= 17477 9732
spec 4470 5 4471
spec 17478 1 17479
subst 17476 19 20 17480 17473
subst 17461 19 31 17475 17481
gen 17482
gen 17483
gen 17484
mp 35 17459 17485
intro 17486
+ 17 13
+ 135 17
= 1 17489
spec 4470 1 4471
spec 8952 5 17491
refl 26
law 17493
subst 17490 26 17488 17492 17494
= 17460 113
refl 20
law 17497
subst 17496 8 13 9253 17498
subst 17461 17488 26 17495 17499
subst 17463 20 26 17500 17480
gen 17501
gen 17502
gen 17503
mp 30 17487 17504
intro 17505
+ 18 193
+ 17 16211
= 17507 17508
imp 21 17509
all 17510
+ 8 0
+ 5 11633
= 17512 17513
ind 21
+ 18 0
= 17516 1
= 18 25
= 1 11603
refl 11633
law 17520
subst 17519 11633 1 11637 17521
refl 8
law 17523
subst 17518 1 11633 17522 17524
add0 8
law 17526
subst 17517 8 17513 17525 17527
mp 17514 17515 17528
+ 17075 6
= 17530 1
s 19
s 17462
= 17533 1
s 20
s 17460
= 17536 1
+ 17 9
+ 112 17149
= 17539 113
= 1 16224
subst 17541 16211 9 17198 16240
refl 17538
law 17543
subst 17540 9 16211 17542 17544
= 1 17539
addS 17 8
law 17547
subst 17546 17538 17535 17548 17544
subst 17537 17538 17508 17545 17549
= 17533 193
refl 17532
law 17552
subst 17551 19 20 1741 17553
subst 17534 17535 17508 17550 17554
addS 18 1
law 17556
subst 17531 17532 17508 17555 17557
intro 17558
gen 17559
mp 17511 17529 17560
gen 17561
gen 17562
mp 24 17506 17563
intro 17564
= 16211 11575
imp 14 17566
all 17567
= 11633 2
ind 14
+ 0 5
= 1 17571
refl 2
law 17573
subst 17572 2 1 16981 17574
subst 16959 1 2 17575 11637
mp 17569 17570 17576
= 17149 1
s 13
= 1 11578
spec 11 1 1741
spec 10 5 17581
subst 17580 11575 17579 17582 11649
= 17149 193
refl 9
law 17585
subst 17584 8 13 1741 17586
subst 17578 17579 11575 17583 17587
subst 16225 9 11575 17588 17198
intro 17589
gen 17590
mp 17568 17577 17591
gen 17592
mp 16 17565 17593
intro 17594
+ 6 193
s 16211
= 17596 17597
imp 10 17598
all 17599
+ 193 0
= 17601 11634
ind 10
+ 6 0
= 17604 1
subst 1746 1 11633 17522 1883
add0 193
law 17607
subst 17605 193 11634 17606 17608
mp 17602 17603 17609
+ 168 6
= 17611 1
s 7
s 11581
= 17614 1
s 9
s 17149
= 17617 193
refl 17616
law 17619
subst 17618 9 16211 17542 17620
= 17614 193
refl 17613
law 17623
subst 17622 7 9 1741 17624
subst 17615 17616 17597 17621 17625
addS 6 1
law 17627
subst 17612 17613 17597 17626 17628
intro 17629
gen 17630
mp 17600 17610 17631
gen 17632
mp 12 17595 17633
intro 17634
+ 0 193
= 17636 193
imp 3 17637
all 17638
+ 0 0
= 17640 0
ind 3
add0 0
law 17643
mp 17641 17642 17644
+ 0 6
= 17646 1
s 2
s 17571
= 17649 193
refl 17648
law 17651
subst 17650 2 1 1741 17652
addS 0 1
law 17654
subst 17647 17648 193 17653 17655
intro 17656
gen 17657
mp 17639 17645 17658
mp 4 17635 17659"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 15
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 11
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 7
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 2
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 3
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 4
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 10
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 4
theorem result10 : part10.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part10.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 15 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 7 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 2 result6
    (link Peanis.Theory.pa target part6.rest 3 result7
    (link Peanis.Theory.pa target part7.rest 4 result8
    (link Peanis.Theory.pa target part8.rest 10 result9
    (link Peanis.Theory.pa target part9.rest 4 result10 bodyOk)))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, ((((((Nat.succ 0) = 0) → (n0 = 0)) → (((((Nat.succ 0) = 0) → False) → (∀ n1 : Nat, ((((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = (Nat.succ 0)) → False)) → False) → (n1 = 0)) → ((((((Nat.succ 0) = 0) → (n1 = 0)) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ 0) + n2) = (Nat.succ 0)) → False)) → False) → ((∀ n2 : Nat, (((((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * (Nat.succ (Nat.succ 0)))) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n3 : Nat, (((n2 + n3) = (Nat.succ 0)) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = (n2 * (Nat.succ (Nat.succ 0)))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → (n0 = (Nat.succ n1))))) → False)) → False) → (n0 = (Nat.succ 0)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (((((Nat.succ 0) = 0) → (n0 = 0)) ∧ ((((Nat.succ 0) = 0) → False) → (∀ n1 : Nat, ((((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = (Nat.succ 0))) → (n1 = 0)) ∧ ((((Nat.succ 0) = 0) → (n1 = 0)) ∧ ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = (Nat.succ (Nat.succ 0)))) → ((∃ n2 : Nat, (((Nat.succ 0) + n2) = (Nat.succ 0))) → (∃ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * (Nat.succ (Nat.succ 0)))) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)))))))) ∧ ((∃ n3 : Nat, ((n2 + n3) = (Nat.succ 0))) ∧ (∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = (n2 * (Nat.succ (Nat.succ 0)))))))))))) → (n0 = (Nat.succ n1)))))) → (n0 = (Nat.succ 0)))) :=
  Peanis.export_correct verified Peanis.emptyEnv em

#print axioms exportedNegative
#print axioms exported
open Lean in
run_cmd do
  for n in [``exportedNegative, ``exported] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"
end Replay

-- Peanlib's external checks, appended verbatim after the released emitter.
-- These conclusions use only the accepted PA certificate and the definitions
-- and theorems in its standalone Lean source.
namespace Replay
open Peanis

theorem paProof :
    target.scoped 0 0 ∧ target.firstOrder ∧ Derives .pa [] target :=
  (accept_iff (m := .pa) (p := target)).mp ⟨certificate, verified⟩

theorem paSound (ρ : Env) : Holds ρ target :=
  accept_sound verified ρ

theorem paConsistent : ¬ Derives .pa [] .bot :=
  consistent .pa

#print axioms verified
#print axioms paProof
#print axioms paSound
#print axioms paConsistent

open Lean in
run_cmd do
  for n in [``verified, ``paProof, ``paSound, ``paConsistent] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"

end Replay
