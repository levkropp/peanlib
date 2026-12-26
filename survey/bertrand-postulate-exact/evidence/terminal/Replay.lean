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
s 1
v n0
+ 2 3
v n1
* 1 5
s 6
= 4 7
bot
imp 8 9
all 10
imp 11 9
v n2
* 3 7
+ 14 1
= 13 15
imp 16 9
all 17
imp 18 9
imp 19 9
imp 12 20
imp 21 9
v n3
s 23
+ 24 3
v n4
s 26
* 27 5
s 28
= 25 29
imp 30 9
all 31
imp 32 9
* 3 29
+ 34 23
= 13 35
imp 36 9
all 37
imp 38 9
imp 39 9
imp 33 40
imp 41 9
s 13
+ 43 3
v n6
= 44 45
imp 46 9
all 47
imp 48 9
s 5
+ 50 3
* 43 23
s 52
= 51 53
imp 54 9
all 55
imp 56 9
* 3 53
+ 58 5
= 26 59
imp 60 9
all 61
imp 62 9
imp 63 9
imp 57 64
imp 65 9
= 4 26
imp 67 9
all 68
imp 69 9
* 5 3
v n5
= 71 72
imp 73 9
all 74
imp 75 9
= 3 1
imp 77 9
= 3 26
imp 78 79
imp 76 80
all 81
imp 82 9
imp 70 83
imp 84 9
+ 72 3
= 86 1
imp 87 9
all 88
imp 89 9
= 13 0
imp 90 91
v n9
= 93 0
imp 94 91
v n8
= 44 96
imp 97 9
all 98
imp 99 9
v n10
* 5 101
s 102
+ 103 3
s 43
* 105 23
s 106
= 104 107
imp 108 9
all 109
imp 110 9
* 3 107
+ 112 102
= 26 113
imp 114 9
all 115
imp 116 9
imp 117 9
imp 111 118
imp 119 9
imp 66 120
imp 100 121
all 122
all 123
s 45
* 125 5
s 126
= 25 127
imp 128 9
all 129
imp 130 9
* 3 127
+ 132 23
= 13 133
imp 134 9
all 135
imp 136 9
imp 137 9
imp 131 138
imp 139 9
imp 140 9
imp 124 141
imp 142 9
imp 143 9
imp 22 144
imp 145 9
imp 146 9
all 147
imp 148 9
imp 149 9
all 150
imp 151 9
* 3 5
= 153 101
imp 154 9
imp 152 155
imp 156 9
imp 157 9
all 158
imp 159 9
= 4 72
imp 161 9
all 162
imp 163 9
imp 94 9
* 72 3
= 166 5
imp 167 9
all 168
imp 169 9
imp 170 9
imp 165 171
imp 164 172
imp 173 9
imp 160 174
imp 175 9
imp 176 9
imp 95 177
imp 178 9
imp 179 9
imp 92 180
imp 181 9
imp 182 9
all 183
imp 184 9
imp 85 185
imp 85 9
= 5 0
imp 187 188
imp 189 9
imp 186 190
imp 191 9
* 5 96
s 193
+ 194 3
= 195 107
imp 196 9
all 197
imp 198 9
+ 112 193
= 26 200
imp 201 9
all 202
imp 203 9
imp 204 9
imp 199 205
imp 206 9
imp 66 207
imp 49 208
all 209
all 210
imp 42 9
imp 211 212
imp 213 9
imp 214 9
imp 22 215
imp 216 9
imp 217 9
all 218
imp 219 9
imp 220 9
all 221
imp 222 9
* 23 5
s 224
+ 225 3
s 27
* 227 72
s 228
= 226 229
imp 230 9
all 231
imp 232 9
* 3 229
+ 234 224
= 45 235
imp 236 9
all 237
imp 238 9
imp 239 9
imp 233 240
imp 241 9
imp 242 9
imp 223 243
imp 244 9
imp 245 9
imp 192 246
imp 247 9
imp 248 9
all 249
imp 250 9
imp 251 9
all 252
imp 253 9
imp 66 254
imp 49 255
all 256
all 257
imp 258 9
imp 42 259
imp 260 9
imp 261 9
imp 22 262
imp 263 9
imp 264 9
all 265
imp 266 9
imp 267 9
all 268
imp 269 9
imp 270 9
all 271
imp 272 9
all 273
all 274
v n7
= 25 276
imp 277 9
all 278
imp 279 9
* 24 26
s 281
= 44 282
imp 283 9
all 284
imp 285 9
* 3 282
+ 287 13
= 72 288
imp 289 9
all 290
imp 291 9
imp 292 9
imp 286 293
imp 294 9
s 24
* 296 26
s 297
= 51 298
imp 299 9
all 300
imp 301 9
* 3 298
+ 303 5
= 72 304
imp 305 9
all 306
imp 307 9
imp 308 9
imp 302 309
imp 310 9
+ 96 23
s 312
= 4 313
imp 314 9
all 315
imp 316 9
+ 93 26
s 318
= 71 319
imp 320 9
all 321
imp 322 9
= 3 313
imp 78 324
imp 323 325
all 326
imp 327 9
imp 317 328
imp 329 9
+ 276 13
s 331
* 5 332
= 3 333
imp 330 334
imp 330 9
= 3 5
imp 336 337
imp 338 9
imp 335 339
imp 340 9
imp 311 341
imp 295 342
imp 280 343
all 344
all 345
all 346
imp 347 9
imp 42 348
imp 349 9
imp 350 9
imp 22 351
imp 352 9
imp 353 9
all 354
imp 355 9
imp 356 9
all 357
imp 358 9
imp 359 9
all 360
imp 361 9
all 362
all 363
= 4 24
imp 365 9
all 366
imp 367 9
= 71 27
imp 369 9
all 370
imp 371 9
= 3 24
imp 78 373
imp 372 374
all 375
imp 376 9
imp 368 377
imp 378 9
* 5 43
= 3 380
imp 379 381
imp 379 9
imp 383 337
imp 384 9
imp 382 385
imp 386 9
imp 311 387
imp 295 388
imp 280 389
all 390
all 391
all 392
imp 393 9
imp 42 394
imp 395 9
imp 396 9
imp 22 397
imp 398 9
imp 399 9
all 400
imp 401 9
imp 402 9
all 403
imp 404 9
imp 405 9
all 406
imp 407 9
all 408
imp 409 9
imp 364 410
imp 411 9
imp 412 9
imp 275 413
imp 414 9
s 2
+ 416 3
= 417 26
imp 418 9
all 419
imp 420 9
= 4 5
imp 422 9
all 423
imp 424 9
= 71 13
imp 426 9
all 427
imp 428 9
imp 78 337
imp 429 430
all 431
imp 432 9
imp 425 433
imp 434 9
s 72
+ 436 3
= 437 5
imp 438 9
all 439
imp 440 9
* 2 72
s 442
+ 443 3
= 444 5
imp 445 9
all 446
imp 447 9
imp 441 448
imp 435 449
all 450
= 416 0
imp 452 91
+ 1 3
= 454 416
imp 455 9
all 456
imp 457 9
= 51 416
imp 459 9
all 460
imp 461 9
* 416 23
+ 463 3
* 2 26
= 464 465
imp 466 9
imp 462 467
imp 468 9
imp 469 9
all 470
imp 471 9
imp 458 472
imp 473 9
imp 453 474
imp 475 9
s 465
+ 477 3
= 478 26
imp 479 9
all 480
imp 481 9
imp 482 188
+ 26 3
= 484 465
imp 485 9
all 486
imp 487 9
+ 276 23
* 2 276
= 489 490
v n12
* 2 492
= 44 493
imp 494 9
all 495
imp 496 9
* 43 5
s 498
+ 499 3
= 500 107
imp 501 9
all 502
imp 503 9
+ 112 498
= 26 505
imp 506 9
all 507
imp 508 9
imp 509 9
imp 504 510
imp 511 9
imp 66 512
imp 497 513
all 514
all 515
* 2 101
s 517
* 518 5
s 519
= 437 520
imp 521 9
all 522
imp 523 9
* 3 520
+ 525 72
= 13 526
imp 527 9
all 528
imp 529 9
imp 530 9
imp 524 531
imp 532 9
imp 533 9
imp 516 534
imp 535 9
imp 536 9
imp 22 537
imp 538 9
imp 539 9
all 540
imp 541 9
imp 542 9
all 543
imp 544 9
= 44 492
imp 546 9
all 547
imp 548 9
imp 549 513
all 550
all 551
+ 27 3
s 101
* 554 5
s 555
= 553 556
imp 557 9
all 558
imp 559 9
* 3 556
+ 561 26
= 13 562
imp 563 9
all 564
imp 565 9
imp 566 9
imp 560 567
imp 568 9
imp 569 9
imp 552 570
imp 571 9
imp 572 9
imp 22 573
imp 574 9
imp 575 9
all 576
imp 577 9
imp 578 9
all 579
imp 580 9
imp 100 513
all 582
all 583
imp 584 141
imp 585 9
imp 586 9
imp 22 587
imp 588 9
imp 589 9
all 590
imp 591 9
imp 592 9
all 593
imp 594 9
* 71 72
= 596 13
imp 597 9
imp 595 598
imp 599 9
imp 600 9
imp 581 601
imp 602 9
imp 603 9
imp 545 604
imp 605 9
imp 606 9
imp 491 607
imp 608 9
imp 609 9
all 610
imp 611 9
imp 612 9
all 613
imp 614 9
imp 615 9
all 616
imp 617 9
imp 618 9
all 619
imp 620 9
imp 488 621
imp 622 9
imp 483 623
imp 624 9
s 436
* 626 5
s 627
= 25 628
imp 629 9
all 630
imp 631 9
* 3 628
+ 633 23
= 13 634
imp 635 9
all 636
imp 637 9
imp 638 9
imp 632 639
imp 640 9
s 276
= 44 642
imp 643 9
all 644
imp 645 9
= 96 0
imp 647 91
= 153 93
imp 649 9
imp 152 650
imp 651 9
imp 652 9
all 653
imp 654 9
imp 647 9
imp 656 171
imp 164 657
imp 658 9
imp 655 659
imp 660 9
imp 661 9
imp 648 662
imp 663 9
imp 664 9
imp 92 665
imp 666 9
imp 667 9
all 668
imp 669 9
imp 85 670
imp 671 190
imp 672 9
imp 673 246
imp 674 9
imp 675 9
all 676
imp 677 9
imp 678 9
all 679
imp 680 9
imp 66 681
imp 646 682
all 683
all 684
imp 685 9
imp 641 686
imp 687 9
imp 688 9
imp 22 689
imp 690 9
imp 691 9
all 692
imp 693 9
imp 694 9
all 695
imp 696 9
= 5 3
imp 697 698
imp 625 699
imp 476 700
imp 451 701
imp 421 702
all 703
all 704
all 705
all 706
v n11
= 454 708
imp 709 9
all 710
imp 711 9
* 101 101
+ 713 3
* 2 708
= 714 715
imp 716 9
all 717
imp 718 9
s 715
+ 720 3
* 554 554
= 721 722
imp 723 9
all 724
imp 725 9
imp 726 9
imp 719 727
imp 728 9
= 721 708
imp 730 9
all 731
imp 732 9
= 276 0
imp 733 734
+ 708 3
= 736 715
imp 737 9
all 738
imp 739 9
v n14
+ 741 23
* 2 741
= 742 743
v n19
* 2 745
= 44 746
imp 747 9
all 748
imp 749 9
imp 750 513
all 751
all 752
v n17
* 2 754
s 755
* 756 5
s 757
= 437 758
imp 759 9
all 760
imp 761 9
* 3 758
+ 763 72
= 13 764
imp 765 9
all 766
imp 767 9
imp 768 9
imp 762 769
imp 770 9
imp 771 9
imp 753 772
imp 773 9
imp 774 9
imp 22 775
imp 776 9
imp 777 9
all 778
imp 779 9
imp 780 9
all 781
imp 782 9
= 44 745
imp 784 9
all 785
imp 786 9
imp 787 513
all 788
all 789
s 754
* 791 5
s 792
= 553 793
imp 794 9
all 795
imp 796 9
* 3 793
+ 798 26
= 13 799
imp 800 9
all 801
imp 802 9
imp 803 9
imp 797 804
imp 805 9
imp 806 9
imp 790 807
imp 808 9
imp 809 9
imp 22 810
imp 811 9
imp 812 9
all 813
imp 814 9
imp 815 9
all 816
imp 817 9
* 71 708
= 819 13
imp 820 9
imp 595 821
imp 822 9
imp 823 9
imp 818 824
imp 825 9
imp 826 9
imp 783 827
imp 828 9
imp 829 9
imp 744 830
imp 831 9
imp 832 9
all 833
imp 834 9
imp 835 9
all 836
imp 837 9
imp 838 9
all 839
imp 840 9
imp 841 9
all 842
imp 843 9
imp 740 844
imp 845 9
imp 735 846
imp 847 9
= 44 741
imp 849 9
all 850
imp 851 9
v n15
* 2 853
* 5 854
s 855
+ 856 3
= 857 107
imp 858 9
all 859
imp 860 9
+ 112 855
= 26 862
imp 863 9
all 864
imp 865 9
imp 866 9
imp 861 867
imp 868 9
imp 66 869
imp 852 870
all 871
all 872
s 93
+ 874 3
s 492
* 876 5
s 877
= 875 878
imp 879 9
all 880
imp 881 9
* 3 878
+ 883 93
= 13 884
imp 885 9
all 886
imp 887 9
imp 888 9
imp 882 889
imp 890 9
imp 891 9
imp 873 892
imp 893 9
imp 894 9
imp 22 895
imp 896 9
imp 897 9
all 898
imp 899 9
imp 900 9
all 901
imp 902 9
* 1 72
s 904
= 4 905
imp 906 9
all 907
imp 908 9
* 3 905
+ 910 1
= 45 911
imp 912 9
all 913
imp 914 9
imp 915 9
imp 909 916
imp 917 9
s 874
* 919 72
s 920
= 553 921
imp 922 9
all 923
imp 924 9
* 3 921
+ 926 26
= 45 927
imp 928 9
all 929
imp 930 9
imp 931 9
imp 925 932
imp 933 9
s 708
= 44 935
imp 936 9
all 937
imp 938 9
* 43 276
s 940
= 51 941
imp 942 9
all 943
imp 944 9
* 3 941
+ 946 5
= 96 947
imp 948 9
all 949
imp 950 9
imp 951 9
imp 945 952
imp 953 9
= 492 0
imp 955 91
v n13
= 153 957
imp 958 9
imp 152 959
imp 960 9
imp 961 9
all 962
imp 963 9
imp 955 9
imp 965 171
imp 164 966
imp 967 9
imp 964 968
imp 969 9
imp 970 9
imp 956 971
imp 972 9
imp 973 9
imp 92 974
imp 975 9
imp 976 9
all 977
imp 978 9
imp 85 979
imp 980 190
imp 981 9
* 227 93
s 983
= 226 984
imp 985 9
all 986
imp 987 9
* 3 984
+ 989 224
= 101 990
imp 991 9
all 992
imp 993 9
imp 994 9
imp 988 995
imp 996 9
imp 997 9
imp 223 998
imp 999 9
imp 1000 9
imp 982 1001
imp 1002 9
imp 1003 9
all 1004
imp 1005 9
imp 1006 9
all 1007
imp 1008 9
imp 954 1009
imp 939 1010
all 1011
all 1012
* 1 13
s 1014
= 4 1015
imp 1016 9
all 1017
imp 1018 9
* 3 1015
+ 1020 1
= 23 1021
imp 1022 9
all 1023
imp 1024 9
imp 1025 9
imp 1019 1026
imp 1027 9
* 874 13
s 1029
= 51 1030
imp 1031 9
all 1032
imp 1033 9
* 3 1030
+ 1035 5
= 23 1036
imp 1037 9
all 1038
imp 1039 9
imp 1040 9
imp 1034 1041
imp 1042 9
= 25 492
imp 1044 9
all 1045
imp 1046 9
* 24 72
s 1048
= 44 1049
imp 1050 9
all 1051
imp 1052 9
* 3 1049
+ 1054 13
= 45 1055
imp 1056 9
all 1057
imp 1058 9
imp 1059 9
imp 1053 1060
imp 1061 9
* 296 72
s 1063
= 51 1064
imp 1065 9
all 1066
imp 1067 9
* 3 1064
+ 1069 5
= 45 1070
imp 1071 9
all 1072
imp 1073 9
imp 1074 9
imp 1068 1075
imp 1076 9
imp 1077 387
imp 1062 1078
imp 1047 1079
all 1080
all 1081
all 1082
* 276 5
= 484 1084
imp 1085 9
all 1086
imp 1087 9
imp 1083 1088
imp 1043 1089
imp 1028 1090
imp 1013 1091
imp 934 1092
imp 918 1093
imp 903 1094
imp 848 1095
imp 729 1096
imp 712 1097
all 1098
all 1099
all 1100
all 1101
all 1102
all 1103
all 1104
all 1105
all 1106
all 1107
all 1108
= 4 23
imp 1110 9
all 1111
imp 1112 9
* 1 26
s 1114
= 4 1115
imp 1116 9
all 1117
imp 1118 9
* 3 1115
+ 1120 1
= 72 1121
imp 1122 9
all 1123
imp 1124 9
imp 1125 9
imp 1119 1126
imp 1127 9
= 25 45
imp 1129 9
all 1130
imp 1131 9
* 24 276
s 1133
= 44 1134
imp 1135 9
all 1136
imp 1137 9
* 3 1134
+ 1139 13
= 96 1140
imp 1141 9
all 1142
imp 1143 9
imp 1144 9
imp 1138 1145
imp 1146 9
* 296 276
s 1148
= 51 1149
imp 1150 9
all 1151
imp 1152 9
* 3 1149
+ 1154 5
= 96 1155
imp 1156 9
all 1157
imp 1158 9
imp 1159 9
imp 1153 1160
imp 1161 9
imp 1162 387
imp 1147 1163
imp 1132 1164
all 1165
all 1166
all 1167
= 44 276
imp 1169 9
all 1170
imp 1171 9
s 416
* 5 1173
s 1174
+ 1175 3
= 1176 107
imp 1177 9
all 1178
imp 1179 9
+ 112 1174
= 26 1181
imp 1182 9
all 1183
imp 1184 9
imp 1185 9
imp 1180 1186
imp 1187 9
imp 66 1188
imp 1172 1189
all 1190
all 1191
* 436 5
s 1193
= 25 1194
imp 1195 9
all 1196
imp 1197 9
* 3 1194
+ 1199 23
= 13 1200
imp 1201 9
all 1202
imp 1203 9
imp 1204 9
imp 1198 1205
imp 1206 9
imp 1207 9
imp 1192 1208
imp 1209 9
imp 1210 9
imp 22 1211
imp 1212 9
imp 1213 9
all 1214
imp 1215 9
imp 1216 9
all 1217
imp 1218 9
+ 13 3
= 1220 5
imp 1221 9
all 1222
imp 1223 9
imp 1219 1224
imp 1168 1225
imp 295 1226
imp 1128 1227
imp 1113 1228
all 1229
all 1230
all 1231
all 1232
all 1233
* 2 1
+ 1235 0
* 2 1236
+ 1237 0
* 2 1238
+ 1239 0
* 2 1240
+ 1241 0
* 2 1242
+ 1243 0
* 2 1244
+ 1245 0
* 2 1246
+ 1247 0
* 2 1248
+ 1249 0
* 2 1250
+ 1251 0
+ 1252 3
= 1253 45
imp 1254 9
all 1255
imp 1256 9
* 72 72
+ 1258 3
* 2 45
= 1259 1260
imp 1261 9
all 1262
imp 1263 9
s 1260
+ 1265 3
* 436 436
= 1266 1267
imp 1268 9
all 1269
imp 1270 9
imp 1271 9
imp 1264 1272
imp 1273 9
= 23 0
imp 452 1275
* 416 26
+ 1277 3
= 1278 1260
imp 1279 9
imp 462 1280
imp 1281 9
imp 1282 9
all 1283
imp 1284 9
imp 458 1285
imp 1286 9
imp 1276 1287
imp 1288 9
= 44 93
imp 1290 9
all 1291
imp 1292 9
* 5 517
s 1294
+ 1295 3
= 1296 107
imp 1297 9
all 1298
imp 1299 9
+ 112 1294
= 26 1301
imp 1302 9
all 1303
imp 1304 9
imp 1305 9
imp 1300 1306
imp 1307 9
imp 66 1308
imp 1293 1309
all 1310
all 1311
* 642 5
s 1313
= 437 1314
imp 1315 9
all 1316
imp 1317 9
* 3 1314
+ 1319 72
= 13 1320
imp 1321 9
all 1322
imp 1323 9
imp 1324 9
imp 1318 1325
imp 1326 9
imp 1327 9
imp 1312 1328
imp 1329 9
imp 1330 9
imp 22 1331
imp 1332 9
imp 1333 9
all 1334
imp 1335 9
imp 1336 9
all 1337
imp 1338 9
imp 100 1189
all 1340
all 1341
= 553 127
imp 1343 9
all 1344
imp 1345 9
+ 132 26
= 13 1347
imp 1348 9
all 1349
imp 1350 9
imp 1351 9
imp 1346 1352
imp 1353 9
imp 1354 9
imp 1342 1355
imp 1356 9
imp 1357 9
imp 22 1358
imp 1359 9
imp 1360 9
all 1361
imp 1362 9
imp 1363 9
all 1364
imp 1365 9
= 44 101
imp 1367 9
all 1368
imp 1369 9
imp 1370 1189
all 1371
all 1372
s 96
* 1374 5
s 1375
= 25 1376
imp 1377 9
all 1378
imp 1379 9
* 3 1376
+ 1381 23
= 13 1382
imp 1383 9
all 1384
imp 1385 9
imp 1386 9
imp 1380 1387
imp 1388 9
imp 1389 9
imp 1373 1390
imp 1391 9
imp 1392 9
imp 22 1393
imp 1394 9
imp 1395 9
all 1396
imp 1397 9
imp 1398 9
all 1399
imp 1400 9
* 45 23
* 1402 13
+ 1403 3
= 1404 5
imp 1405 9
all 1406
imp 1407 9
imp 1401 1408
imp 1366 1409
imp 1339 1410
imp 1289 1411
imp 1274 1412
imp 1257 1413
all 1414
all 1415
all 1416
all 1417
all 1418
all 1419
= 454 5
imp 1421 9
all 1422
imp 1423 9
+ 1245 1
* 2 1425
+ 1426 0
* 2 1427
+ 1428 0
* 2 1429
+ 1430 1
= 51 1431
imp 1432 9
all 1433
imp 1434 9
= 44 5
imp 1436 9
all 1437
imp 1438 9
+ 5 3
* 2 13
= 1440 1441
imp 1442 9
all 1443
imp 1444 9
imp 1445 9
imp 1439 1446
imp 1447 9
imp 1448 9
imp 435 1449
imp 1450 9
imp 1451 9
all 1452
imp 1453 9
imp 1435 1454
imp 1424 1455
all 1456
+ 1173 3
= 1458 23
imp 1459 9
all 1460
imp 1461 9
= 553 1194
imp 1463 9
all 1464
imp 1465 9
+ 1199 26
= 13 1467
imp 1468 9
all 1469
imp 1470 9
imp 1471 9
imp 1466 1472
imp 1473 9
imp 1474 9
imp 1192 1475
imp 1476 9
imp 1477 9
imp 22 1478
imp 1479 9
imp 1480 9
all 1481
imp 1482 9
imp 1483 9
all 1484
imp 1485 9
* 2 23
s 1487
+ 1488 3
= 1489 23
imp 1490 9
all 1491
imp 1492 9
= 3 0
imp 1493 1494
+ 23 3
= 1496 1487
imp 1497 9
all 1498
imp 1499 9
+ 45 23
= 1501 1260
= 44 715
imp 1503 9
all 1504
imp 1505 9
imp 1506 513
all 1507
all 1508
* 2 93
s 1510
* 1511 5
s 1512
= 437 1513
imp 1514 9
all 1515
imp 1516 9
* 3 1513
+ 1518 72
= 13 1519
imp 1520 9
all 1521
imp 1522 9
imp 1523 9
imp 1517 1524
imp 1525 9
imp 1526 9
imp 1509 1527
imp 1528 9
imp 1529 9
imp 22 1530
imp 1531 9
imp 1532 9
all 1533
imp 1534 9
imp 1535 9
all 1536
imp 1537 9
= 44 708
imp 1539 9
all 1540
imp 1541 9
imp 1542 513
all 1543
all 1544
* 874 5
s 1546
= 553 1547
imp 1548 9
all 1549
imp 1550 9
* 3 1547
+ 1552 26
= 13 1553
imp 1554 9
all 1555
imp 1556 9
imp 1557 9
imp 1551 1558
imp 1559 9
imp 1560 9
imp 1545 1561
imp 1562 9
imp 1563 9
imp 22 1564
imp 1565 9
imp 1566 9
all 1567
imp 1568 9
imp 1569 9
all 1570
imp 1571 9
* 71 26
= 1573 13
imp 1574 9
imp 595 1575
imp 1576 9
imp 1577 9
imp 1572 1578
imp 1579 9
imp 1580 9
imp 1538 1581
imp 1582 9
imp 1583 9
imp 1502 1584
imp 1585 9
imp 1586 9
all 1587
imp 1588 9
imp 1589 9
all 1590
imp 1591 9
imp 1592 9
all 1593
imp 1594 9
imp 1595 9
all 1596
imp 1597 9
imp 1500 1598
imp 1599 9
imp 1495 1600
imp 1601 9
= 44 224
imp 1603 9
all 1604
imp 1605 9
imp 1602 1606
imp 1486 1607
imp 1462 1608
all 1609
all 1610
all 1611
= 454 23
imp 1613 9
all 1614
imp 1615 9
* 1487 5
= 1220 1617
imp 1618 9
all 1619
imp 1620 9
imp 1602 1621
imp 1486 1622
imp 1616 1623
all 1624
all 1625
all 1626
imp 1627 9
imp 1612 1628
imp 1629 9
imp 1494 9
imp 1631 1454
all 1632
imp 1630 1633
imp 1457 1634
imp 1420 1635
imp 1234 1636
imp 1109 1637
imp 707 1638
imp 415 1639"
noncomputable def certificate : Peanis.Proof :=
  peanis_table% "v n0
z
+ 0 1
= 2 0
all 3
+ 1 0
= 5 0
all 6
v n1
s 8
+ 9 0
+ 8 0
s 11
= 10 12
all 13
all 14
+ 0 8
= 11 16
all 17
all 18
v n2
+ 20 8
+ 21 0
+ 20 11
= 22 23
all 24
all 25
all 26
+ 20 0
+ 28 8
= 22 29
all 30
all 31
all 32
+ 8 28
= 23 34
all 35
all 36
all 37
= 28 11
= 20 8
imp 39 40
all 41
all 42
all 43
+ 0 20
= 45 16
imp 46 40
all 47
all 48
all 49
* 0 1
= 51 1
all 52
* 1 0
= 54 1
all 55
s 1
* 0 57
= 58 0
all 59
* 57 0
= 61 0
all 62
* 9 0
* 8 0
+ 65 0
= 64 66
all 67
all 68
* 0 8
= 65 70
all 71
all 72
* 20 11
* 20 8
* 20 0
+ 75 76
= 74 77
all 78
all 79
all 80
* 21 0
+ 76 65
= 82 83
all 84
all 85
all 86
* 75 0
* 20 65
= 88 89
all 90
all 91
all 92
= 11 8
bot
imp 94 95
all 96
imp 97 95
all 98
= 5 8
imp 100 95
all 101
imp 102 95
all 103
= 11 9
imp 105 95
all 106
imp 107 95
all 108
= 8 0
= 28 8
imp 111 95
all 112
imp 113 95
imp 110 114
all 115
all 116
v n3
+ 118 0
= 119 20
imp 120 95
all 121
imp 122 95
= 119 8
imp 124 95
all 125
imp 126 95
imp 114 127
imp 123 128
all 129
all 130
all 131
v n4
+ 133 0
= 134 118
imp 135 95
all 136
imp 137 95
+ 133 20
+ 139 0
+ 118 8
= 140 141
imp 142 95
all 143
imp 144 95
imp 114 145
imp 138 146
all 147
all 148
all 149
all 150
* 133 20
+ 152 0
* 118 8
= 153 154
imp 155 95
all 156
imp 157 95
imp 114 158
imp 138 159
all 160
all 161
all 162
all 163
+ 141 0
= 165 21
imp 166 95
all 167
imp 168 95
imp 169 123
all 170
all 171
all 172
s 20
+ 174 0
= 175 9
imp 176 95
all 177
imp 178 95
imp 114 179
all 180
all 181
= 10 8
imp 183 95
all 184
imp 185 95
imp 186 95
all 187
= 175 8
imp 189 95
all 190
imp 191 95
imp 110 95
imp 192 193
all 194
all 195
= 0 1
imp 197 95
s 0
= 8 199
imp 200 95
all 201
imp 202 95
imp 198 203
all 204
imp 114 95
= 11 20
imp 207 95
all 208
imp 209 95
imp 206 210
all 211
all 212
imp 193 192
imp 114 214
all 215
all 216
imp 210 110
imp 114 218
all 219
all 220
= 11 1
imp 222 197
all 223
all 224
* 20 199
* 8 199
= 226 227
imp 228 40
imp 123 229
all 230
all 231
all 232
all 229
all 234
all 235
= 10 20
imp 237 95
all 238
imp 239 95
imp 206 240
all 241
all 242
imp 192 95
imp 244 210
all 245
all 246
* 1 1
+ 248 0
= 249 1
imp 250 95
all 251
imp 252 95
+ 57 0
* 57 57
= 254 255
imp 256 95
all 257
imp 258 95
imp 259 95
imp 253 260
imp 261 95
* 8 8
s 263
+ 264 0
* 9 9
= 265 266
imp 267 95
all 268
imp 269 95
all 270
+ 263 0
= 272 263
imp 273 95
all 274
imp 275 95
imp 270 95
imp 276 277
imp 278 95
all 279
= 272 20
imp 281 95
all 282
imp 283 95
= 175 266
imp 285 95
all 286
imp 287 95
imp 288 95
imp 284 289
imp 290 95
s 118
= 272 292
imp 293 95
all 294
imp 295 95
s 292
+ 297 0
= 298 266
imp 299 95
all 300
imp 301 95
imp 302 95
imp 296 303
imp 304 95
imp 305 95
all 306
imp 307 95
imp 291 308
all 309
all 310
imp 291 95
all 312
imp 313 95
all 314
= 254 8
imp 316 95
all 317
imp 318 95
imp 319 203
all 320
= 254 9
imp 322 95
all 323
imp 324 95
all 325
= 10 292
imp 327 95
all 328
imp 329 95
* 292 0
+ 331 8
= 332 20
imp 333 95
all 334
imp 335 95
imp 336 95
imp 330 337
imp 338 95
imp 339 95
all 340
imp 341 95
all 342
all 343
= 10 118
imp 345 95
all 346
imp 347 95
+ 75 0
= 349 118
imp 350 95
imp 348 351
imp 352 95
imp 353 95
all 354
imp 355 95
imp 356 95
all 357
imp 358 95
imp 319 359
all 360
all 361
= 20 1
= 8 1
imp 363 364
= 254 118
imp 366 95
all 367
imp 368 95
= 10 133
imp 370 95
all 371
imp 372 95
* 118 20
+ 374 0
= 375 133
imp 376 95
imp 373 377
imp 378 95
imp 379 95
all 380
imp 381 95
imp 369 382
imp 383 95
imp 365 384
imp 385 95
imp 353 386
all 387
all 388
all 389
all 390
imp 364 197
= 254 20
imp 393 95
all 394
imp 395 95
imp 396 356
imp 397 95
imp 392 398
imp 399 95
imp 400 95
all 401
imp 402 95
all 403
all 404
= 1 1
imp 192 406
+ 133 118
v n5
= 408 409
s 57
+ 411 0
* 57 8
s 413
= 412 414
imp 415 95
all 416
imp 417 95
* 0 414
+ 419 57
= 20 420
imp 421 95
all 422
imp 423 95
imp 424 95
imp 418 425
imp 426 95
v n10
= 175 428
imp 429 95
all 430
imp 431 95
* 174 118
s 433
= 10 434
imp 435 95
all 436
imp 437 95
* 0 434
+ 439 8
= 133 440
imp 441 95
all 442
imp 443 95
imp 444 95
imp 438 445
imp 446 95
* 174 8
s 448
+ 449 0
s 174
* 451 118
s 452
= 450 453
imp 454 95
all 455
imp 456 95
* 0 453
+ 458 448
= 133 459
imp 460 95
all 461
imp 462 95
imp 463 95
imp 457 464
imp 465 95
imp 447 466
imp 432 467
all 468
all 469
s 409
+ 471 0
v n8
s 473
* 474 8
s 475
= 472 476
imp 477 95
all 478
imp 479 95
* 0 476
+ 481 409
= 20 482
imp 483 95
all 484
imp 485 95
imp 486 95
imp 480 487
imp 488 95
imp 489 95
imp 470 490
imp 491 95
imp 492 95
imp 427 493
imp 494 95
imp 495 95
all 496
imp 497 95
imp 498 95
all 499
imp 500 95
v n9
= 175 502
imp 503 95
all 504
imp 505 95
imp 506 467
all 507
all 508
s 133
+ 510 0
v n7
s 512
* 513 8
s 514
= 511 515
imp 516 95
all 517
imp 518 95
* 0 515
+ 520 133
= 20 521
imp 522 95
all 523
imp 524 95
imp 525 95
imp 519 526
imp 527 95
imp 528 95
imp 509 529
imp 530 95
imp 531 95
imp 427 532
imp 533 95
imp 534 95
all 535
imp 536 95
imp 537 95
all 538
imp 539 95
= 175 473
imp 541 95
all 542
imp 543 95
imp 544 467
all 545
all 546
+ 292 0
v n6
s 549
* 550 8
s 551
= 548 552
imp 553 95
all 554
imp 555 95
* 0 552
+ 557 118
= 20 558
imp 559 95
all 560
imp 561 95
imp 562 95
imp 556 563
imp 564 95
imp 565 95
imp 547 566
imp 567 95
imp 568 95
imp 427 569
imp 570 95
imp 571 95
all 572
imp 573 95
imp 574 95
all 575
imp 576 95
* 65 1
= 578 20
imp 579 95
imp 577 580
imp 581 95
imp 582 95
imp 540 583
imp 584 95
imp 585 95
imp 501 586
imp 587 95
imp 588 95
imp 410 589
imp 590 95
imp 591 95
all 592
imp 593 95
imp 594 95
all 595
imp 596 95
imp 597 95
all 598
imp 599 95
imp 600 95
all 601
imp 602 95
imp 210 603
imp 604 95
imp 407 605
imp 606 95
imp 192 607
all 608
all 609
= 175 1
imp 611 95
all 612
imp 613 95
imp 614 467
all 615
all 616
imp 427 95
imp 617 618
imp 619 95
imp 620 95
imp 427 621
imp 622 95
imp 623 95
all 624
imp 625 95
imp 626 95
all 627
imp 628 95
= 254 75
imp 630 95
all 631
imp 632 95
imp 319 633
imp 396 634
all 635
all 636
* 118 0
= 638 20
imp 639 95
all 640
imp 641 95
= 638 75
imp 643 95
all 644
imp 645 95
imp 642 646
all 647
all 648
all 649
imp 179 114
all 651
all 652
= 28 75
imp 654 95
all 655
imp 656 95
imp 319 657
all 658
all 659
= 11 118
imp 661 95
all 662
imp 663 95
= 65 20
imp 665 95
all 666
imp 667 95
imp 664 668
imp 319 669
all 670
imp 127 95
imp 671 672
imp 673 95
imp 674 95
imp 319 675
imp 676 95
imp 677 95
all 678
imp 679 95
all 680
all 681
* 434 0
+ 683 8
= 684 133
imp 685 95
all 686
imp 687 95
imp 688 95
imp 438 689
imp 690 95
imp 691 447
all 692
all 693
all 694
all 695
imp 447 95
all 697
imp 698 95
all 699
all 700
all 701
* 8 263
s 703
= 64 704
imp 705 95
all 706
imp 707 95
imp 319 708
all 709
* 374 65
* 154 76
= 711 712
all 713
all 714
all 715
all 716
= 254 133
imp 718 95
all 719
imp 720 95
= 11 133
imp 722 95
all 723
imp 724 95
= 65 409
imp 726 95
all 727
imp 728 95
imp 725 729
imp 319 730
all 731
= 28 118
imp 733 95
all 734
imp 735 95
* 174 409
s 737
* 738 8
* 292 409
s 740
* 741 0
s 742
= 739 743
imp 744 95
all 745
imp 746 95
imp 747 95
all 748
imp 749 95
imp 240 750
imp 736 751
imp 732 752
imp 721 753
all 754
all 755
all 756
all 757
s 76
* 8 759
+ 760 0
* 20 761
s 762
s 75
* 764 759
= 763 765
all 766
all 767
all 768
= 65 118
imp 770 95
all 771
imp 772 95
imp 210 773
imp 319 774
all 775
* 9 133
s 777
* 778 0
* 292 133
s 780
* 781 20
s 782
= 779 783
imp 784 95
all 785
imp 786 95
imp 348 787
all 788
imp 789 95
all 790
imp 791 95
imp 776 792
imp 396 793
all 794
all 795
s 331
+ 374 8
* 797 798
+ 20 799
* 0 798
+ 801 20
* 802 292
+ 803 8
= 800 804
all 805
all 806
all 807
all 808
= 175 781
imp 810 95
all 811
imp 812 95
* 0 781
+ 814 20
= 409 815
imp 816 95
all 817
imp 818 95
imp 819 95
imp 813 820
imp 821 95
* 781 0
= 823 8
imp 824 95
all 825
imp 826 95
+ 409 8
= 828 815
imp 829 95
all 830
imp 831 95
imp 832 95
imp 813 833
imp 834 95
imp 827 835
imp 822 836
all 837
all 838
all 839
all 840
all 841
= 65 133
imp 843 95
all 844
imp 845 95
imp 664 846
imp 319 847
all 848
= 8 815
imp 850 95
all 851
imp 852 95
imp 853 95
imp 813 854
imp 855 95
= 175 409
imp 857 95
all 858
imp 859 95
* 174 549
s 861
= 10 862
imp 863 95
all 864
imp 865 95
* 0 862
+ 867 8
= 512 868
imp 869 95
all 870
imp 871 95
imp 872 95
imp 866 873
imp 874 95
= 118 868
imp 876 95
all 877
imp 878 95
imp 879 95
imp 866 880
imp 881 95
imp 875 882
imp 860 883
all 884
all 885
imp 886 95
imp 856 887
imp 888 95
imp 889 95
all 890
imp 891 95
imp 664 892
imp 849 893
imp 369 894
all 895
all 896
all 897
all 898
imp 447 725
all 900
all 901
all 902
all 903
= 511 471
imp 905 95
all 906
imp 907 95
* 510 8
+ 909 118
= 910 409
* 510 0
+ 912 20
= 913 409
imp 914 210
imp 911 915
imp 908 916
all 917
all 918
all 919
all 920
all 921
all 922
= 175 292
imp 924 95
all 925
imp 926 95
+ 331 20
= 928 133
imp 929 95
all 930
imp 931 95
imp 932 95
imp 927 933
imp 934 95
= 332 133
imp 936 95
all 937
imp 938 95
imp 939 95
imp 330 940
imp 941 95
imp 942 110
imp 935 943
all 944
all 945
all 946
all 947
imp 447 691
all 949
all 950
all 951
all 952
= 10 781
imp 954 95
all 955
imp 956 95
+ 814 8
= 409 958
imp 959 95
all 960
imp 961 95
imp 962 95
imp 957 963
imp 964 95
imp 965 110
imp 822 966
all 967
all 968
all 969
all 970
all 971
= 134 8
imp 973 95
all 974
imp 975 95
* 174 133
s 977
= 10 978
imp 979 95
all 980
imp 981 95
* 0 978
+ 983 8
= 118 984
imp 985 95
all 986
imp 987 95
imp 988 95
imp 982 989
imp 990 95
imp 875 991
imp 860 992
all 993
all 994
imp 995 95
all 996
imp 997 95
imp 976 998
imp 671 999
imp 319 1000
all 1001
all 1002
all 1003
all 1004
s 909
= 548 1006
imp 1007 95
all 1008
imp 1009 95
* 0 1006
+ 1011 118
= 20 1012
imp 1013 95
all 1014
imp 1015 95
imp 1016 95
imp 1010 1017
imp 1018 95
= 175 549
imp 1020 95
all 1021
imp 1022 95
* 174 512
s 1024
= 10 1025
imp 1026 95
all 1027
imp 1028 95
* 0 1025
+ 1030 8
= 473 1031
imp 1032 95
all 1033
imp 1034 95
imp 1035 95
imp 1029 1036
imp 1037 95
imp 1038 447
imp 1023 1039
all 1040
all 1041
imp 1042 95
imp 1019 1043
imp 1044 95
imp 1045 95
all 1046
imp 1047 95
imp 1048 95
all 1049
imp 1050 95
all 1051
all 1052
all 1053
all 1054
* 174 473
s 1056
= 10 1057
imp 1058 95
all 1059
imp 1060 95
* 0 1057
+ 1062 8
= 502 1063
imp 1064 95
all 1065
imp 1066 95
imp 1067 95
imp 1061 1068
imp 1069 95
imp 1070 875
imp 860 1071
all 1072
all 1073
= 175 118
imp 1075 95
all 1076
imp 1077 95
= 409 984
imp 1079 95
all 1080
imp 1081 95
imp 1082 95
imp 982 1083
imp 1084 95
imp 1085 875
imp 1078 1086
imp 1074 1087
all 1088
all 1089
all 1090
all 1091
all 1092
all 1093
all 1094
imp 1023 467
all 1096
all 1097
imp 1019 95
imp 1098 1099
imp 1100 95
imp 1101 95
imp 427 1102
imp 1103 95
imp 1104 95
all 1105
imp 1106 95
imp 1107 95
all 1108
imp 1109 95
= 175 550
imp 1111 95
all 1112
imp 1113 95
imp 1114 467
all 1115
all 1116
* 510 118
s 1118
+ 1119 0
s 510
* 1121 8
s 1122
= 1120 1123
imp 1124 95
all 1125
imp 1126 95
* 0 1123
+ 1128 1118
= 20 1129
imp 1130 95
all 1131
imp 1132 95
imp 1133 95
imp 1127 1134
imp 1135 95
imp 1136 95
imp 1117 1137
imp 1138 95
imp 1139 95
imp 427 1140
imp 1141 95
imp 1142 95
all 1143
imp 1144 95
imp 1145 95
all 1146
imp 1147 95
imp 1110 1148
all 1149
all 1150
imp 1110 95
all 1152
imp 1153 95
all 1154
+ 409 118
= 1156 549
v n11
= 175 1158
imp 1159 95
all 1160
imp 1161 95
imp 1162 467
all 1163
all 1164
s 502
* 1166 8
s 1167
= 472 1168
imp 1169 95
all 1170
imp 1171 95
* 0 1168
+ 1173 409
= 20 1174
imp 1175 95
all 1176
imp 1177 95
imp 1178 95
imp 1172 1179
imp 1180 95
imp 1181 95
imp 1165 1182
imp 1183 95
imp 1184 95
imp 427 1185
imp 1186 95
imp 1187 95
all 1188
imp 1189 95
imp 1190 95
all 1191
imp 1192 95
= 511 476
imp 1194 95
all 1195
imp 1196 95
+ 481 133
= 20 1198
imp 1199 95
all 1200
imp 1201 95
imp 1202 95
imp 1197 1203
imp 1204 95
imp 1205 95
imp 470 1206
imp 1207 95
imp 1208 95
imp 427 1209
imp 1210 95
imp 1211 95
all 1212
imp 1213 95
imp 1214 95
all 1215
imp 1216 95
* 65 133
= 1218 20
+ 513 0
= 1220 549
imp 1221 95
all 1222
imp 1223 95
= 133 1
imp 1224 1225
+ 549 0
= 1227 512
imp 1228 95
all 1229
imp 1230 95
+ 502 118
= 1232 428
v n15
= 175 1234
imp 1235 95
all 1236
imp 1237 95
imp 1238 467
all 1239
all 1240
v n13
s 1242
* 1243 8
s 1244
= 472 1245
imp 1246 95
all 1247
imp 1248 95
* 0 1245
+ 1250 409
= 20 1251
imp 1252 95
all 1253
imp 1254 95
imp 1255 95
imp 1249 1256
imp 1257 95
imp 1258 95
imp 1241 1259
imp 1260 95
imp 1261 95
imp 427 1262
imp 1263 95
imp 1264 95
all 1265
imp 1266 95
imp 1267 95
all 1268
imp 1269 95
v n14
= 175 1271
imp 1272 95
all 1273
imp 1274 95
imp 1275 467
all 1276
all 1277
v n12
s 1279
* 1280 8
s 1281
= 511 1282
imp 1283 95
all 1284
imp 1285 95
* 0 1282
+ 1287 133
= 20 1288
imp 1289 95
all 1290
imp 1291 95
imp 1292 95
imp 1286 1293
imp 1294 95
imp 1295 95
imp 1278 1296
imp 1297 95
imp 1298 95
imp 427 1299
imp 1300 95
imp 1301 95
all 1302
imp 1303 95
imp 1304 95
all 1305
imp 1306 95
* 65 473
= 1308 20
imp 1309 95
imp 577 1310
imp 1311 95
imp 1312 95
imp 1307 1313
imp 1314 95
imp 1315 95
imp 1270 1316
imp 1317 95
imp 1318 95
imp 1233 1319
imp 1320 95
imp 1321 95
all 1322
imp 1323 95
imp 1324 95
all 1325
imp 1326 95
imp 1327 95
all 1328
imp 1329 95
imp 1330 95
all 1331
imp 1332 95
imp 1231 1333
imp 1334 95
imp 1226 1335
imp 1336 95
imp 1219 1337
imp 577 1338
imp 1217 1339
imp 1193 1340
imp 1157 1341
all 1342
all 1343
all 1344
all 1345
all 1346
all 1347
all 1348
= 10 1
imp 1350 95
all 1351
imp 1352 95
= 57 1
imp 1353 1354
+ 1 118
= 1356 133
= 472 515
imp 1358 95
all 1359
imp 1360 95
+ 520 409
= 20 1362
imp 1363 95
all 1364
imp 1365 95
imp 1366 95
imp 1361 1367
imp 1368 95
imp 1369 95
imp 509 1370
imp 1371 95
imp 1372 95
imp 427 1373
imp 1374 95
imp 1375 95
all 1376
imp 1377 95
imp 1378 95
all 1379
imp 1380 95
= 511 414
imp 1382 95
all 1383
imp 1384 95
+ 419 133
= 20 1386
imp 1387 95
all 1388
imp 1389 95
imp 1390 95
imp 1385 1391
imp 1392 95
imp 1393 95
imp 617 1394
imp 1395 95
imp 1396 95
imp 427 1397
imp 1398 95
imp 1399 95
all 1400
imp 1401 95
imp 1402 95
all 1403
imp 1404 95
* 65 57
= 1406 20
imp 1407 95
imp 577 1408
imp 1409 95
imp 1410 95
imp 1405 1411
imp 1412 95
imp 1413 95
imp 1381 1414
imp 1415 95
imp 1416 95
imp 1357 1417
imp 1418 95
imp 1419 95
all 1420
imp 1421 95
imp 1422 95
all 1423
imp 1424 95
imp 1425 95
all 1426
imp 1427 95
imp 1428 95
all 1429
imp 1430 95
imp 103 1431
imp 1432 95
imp 1355 1433
imp 1434 95
all 1435
= 548 414
imp 1437 95
all 1438
imp 1439 95
+ 419 118
= 20 1441
imp 1442 95
all 1443
imp 1444 95
imp 1445 95
imp 1440 1446
imp 1447 95
imp 1448 95
imp 617 1449
imp 1450 95
imp 1451 95
imp 427 1452
imp 1453 95
imp 1454 95
all 1455
imp 1456 95
imp 1457 95
all 1458
imp 1459 95
= 0 57
imp 1460 1461
all 1462
= 548 1123
imp 1464 95
all 1465
imp 1466 95
+ 1128 118
= 20 1468
imp 1469 95
all 1470
imp 1471 95
imp 1472 95
imp 1467 1473
imp 1474 95
imp 1475 95
imp 1117 1476
imp 1477 95
imp 1478 95
imp 427 1479
imp 1480 95
imp 1481 95
all 1482
imp 1483 95
imp 1484 95
all 1485
imp 1486 95
= 175 512
imp 1488 95
all 1489
imp 1490 95
imp 1491 467
all 1492
all 1493
* 471 8
s 1495
= 548 1496
imp 1497 95
all 1498
imp 1499 95
* 0 1496
+ 1501 118
= 20 1502
imp 1503 95
all 1504
imp 1505 95
imp 1506 95
imp 1500 1507
imp 1508 95
imp 1509 95
imp 1494 1510
imp 1511 95
imp 1512 95
imp 427 1513
imp 1514 95
imp 1515 95
all 1516
imp 1517 95
imp 1518 95
all 1519
imp 1520 95
* 174 0
= 8 1522
imp 1523 95
imp 1521 1524
imp 1525 95
imp 1526 95
all 1527
imp 1528 95
imp 1487 1529
all 1530
all 1531
= 511 1496
imp 1533 95
all 1534
imp 1535 95
+ 1501 133
= 20 1537
imp 1538 95
all 1539
imp 1540 95
imp 1541 95
imp 1536 1542
imp 1543 95
imp 1544 95
imp 1494 1545
imp 1546 95
imp 1547 95
imp 427 1548
imp 1549 95
imp 1550 95
all 1551
imp 1552 95
imp 1553 95
all 1554
imp 1555 95
imp 1521 110
imp 1556 1557
all 1558
all 1559
all 1560
imp 577 1219
imp 1217 1562
imp 1193 1563
imp 1157 1564
imp 1337 1565
all 1566
all 1567
all 1568
all 1569
all 1570
all 1571
all 1572
+ 292 20
= 1574 133
= 472 133
imp 1576 95
all 1577
imp 1578 95
imp 1579 364
= 134 409
imp 1581 95
all 1582
imp 1583 95
+ 512 118
= 1585 473
= 175 1242
imp 1587 95
all 1588
imp 1589 95
imp 1590 467
all 1591
all 1592
s 1158
* 1594 8
s 1595
= 472 1596
imp 1597 95
all 1598
imp 1599 95
* 0 1596
+ 1601 409
= 20 1602
imp 1603 95
all 1604
imp 1605 95
imp 1606 95
imp 1600 1607
imp 1608 95
imp 1609 95
imp 1593 1610
imp 1611 95
imp 1612 95
imp 427 1613
imp 1614 95
imp 1615 95
all 1616
imp 1617 95
imp 1618 95
all 1619
imp 1620 95
= 175 1279
imp 1622 95
all 1623
imp 1624 95
imp 1625 467
all 1626
all 1627
s 428
* 1629 8
s 1630
= 511 1631
imp 1632 95
all 1633
imp 1634 95
* 0 1631
+ 1636 133
= 20 1637
imp 1638 95
all 1639
imp 1640 95
imp 1641 95
imp 1635 1642
imp 1643 95
imp 1644 95
imp 1628 1645
imp 1646 95
imp 1647 95
imp 427 1648
imp 1649 95
imp 1650 95
all 1651
imp 1652 95
imp 1653 95
all 1654
imp 1655 95
* 65 409
= 1657 20
imp 1658 95
imp 577 1659
imp 1660 95
imp 1661 95
imp 1656 1662
imp 1663 95
imp 1664 95
imp 1621 1665
imp 1666 95
imp 1667 95
imp 1586 1668
imp 1669 95
imp 1670 95
all 1671
imp 1672 95
imp 1673 95
all 1674
imp 1675 95
imp 1676 95
all 1677
imp 1678 95
imp 1679 95
all 1680
imp 1681 95
imp 1584 1682
imp 1683 95
imp 1580 1684
imp 1685 95
= 472 510
imp 1687 95
all 1688
imp 1689 95
imp 1690 197
= 511 409
imp 1692 95
all 1693
imp 1694 95
+ 513 118
= 1696 473
= 175 1280
imp 1698 95
all 1699
imp 1700 95
imp 1701 467
all 1702
all 1703
s 1629
* 1705 8
s 1706
= 511 1707
imp 1708 95
all 1709
imp 1710 95
* 0 1707
+ 1712 133
= 20 1713
imp 1714 95
all 1715
imp 1716 95
imp 1717 95
imp 1711 1718
imp 1719 95
imp 1720 95
imp 1704 1721
imp 1722 95
imp 1723 95
imp 427 1724
imp 1725 95
imp 1726 95
all 1727
imp 1728 95
imp 1729 95
all 1730
imp 1731 95
imp 1219 95
imp 577 1733
imp 1734 95
imp 1735 95
imp 1732 1736
imp 1737 95
imp 1738 95
imp 1621 1739
imp 1740 95
imp 1741 95
imp 1697 1742
imp 1743 95
imp 1744 95
all 1745
imp 1746 95
imp 1747 95
all 1748
imp 1749 95
imp 1750 95
all 1751
imp 1752 95
imp 1753 95
all 1754
imp 1755 95
imp 1695 1756
imp 1757 95
imp 1691 1758
imp 1759 95
s 471
+ 1761 0
= 1762 510
imp 1763 95
all 1764
imp 1765 95
imp 1766 222
= 1696 474
= 175 1243
imp 1769 95
all 1770
imp 1771 95
imp 1772 467
all 1773
all 1774
s 1594
* 1776 8
s 1777
= 472 1778
imp 1779 95
all 1780
imp 1781 95
* 0 1778
+ 1783 409
= 20 1784
imp 1785 95
all 1786
imp 1787 95
imp 1788 95
imp 1782 1789
imp 1790 95
imp 1791 95
imp 1775 1792
imp 1793 95
imp 1794 95
imp 427 1795
imp 1796 95
imp 1797 95
all 1798
imp 1799 95
imp 1800 95
all 1801
imp 1802 95
+ 409 133
* 65 1804
= 1805 20
imp 1806 95
imp 577 1807
imp 1808 95
imp 1809 95
imp 1732 1810
imp 1811 95
imp 1812 95
imp 1803 1813
imp 1814 95
imp 1815 95
imp 1768 1816
imp 1817 95
imp 1818 95
all 1819
imp 1820 95
imp 1821 95
all 1822
imp 1823 95
imp 1824 95
all 1825
imp 1826 95
imp 1827 95
all 1828
imp 1829 95
imp 908 1830
imp 1831 95
imp 1767 1832
imp 1833 95
imp 1760 1834
imp 1686 1835
imp 1575 1836
all 1837
all 1838
all 1839
all 1840
all 1841
imp 1110 319
all 1843
all 1844
= 548 20
imp 1846 95
all 1847
imp 1848 95
imp 1849 197
imp 1217 1736
imp 1851 95
imp 1852 95
imp 1193 1853
imp 1854 95
imp 1855 95
imp 1157 1856
imp 1857 95
imp 1858 95
all 1859
imp 1860 95
imp 1861 95
all 1862
imp 1863 95
imp 1864 95
all 1865
imp 1866 95
imp 1867 95
all 1868
imp 1869 95
imp 736 1870
imp 1871 95
imp 1850 1872
imp 1873 95
imp 1874 197
imp 1849 1875
all 1876
all 1877
all 1878
= 511 118
imp 1880 95
all 1881
imp 1882 95
imp 1883 364
= 119 133
imp 1885 95
all 1886
imp 1887 95
+ 549 118
= 1889 512
= 472 1631
imp 1891 95
all 1892
imp 1893 95
+ 1636 409
= 20 1895
imp 1896 95
all 1897
imp 1898 95
imp 1899 95
imp 1894 1900
imp 1901 95
imp 1902 95
imp 1628 1903
imp 1904 95
imp 1905 95
imp 427 1906
imp 1907 95
imp 1908 95
all 1909
imp 1910 95
imp 1911 95
all 1912
imp 1913 95
= 511 1168
imp 1915 95
all 1916
imp 1917 95
+ 1173 133
= 20 1919
imp 1920 95
all 1921
imp 1922 95
imp 1923 95
imp 1918 1924
imp 1925 95
imp 1926 95
imp 1165 1927
imp 1928 95
imp 1929 95
imp 427 1930
imp 1931 95
imp 1932 95
all 1933
imp 1934 95
imp 1935 95
all 1936
imp 1937 95
imp 1938 1662
imp 1939 95
imp 1940 95
imp 1914 1941
imp 1942 95
imp 1943 95
imp 1890 1944
imp 1945 95
imp 1946 95
all 1947
imp 1948 95
imp 1949 95
all 1950
imp 1951 95
imp 1952 95
all 1953
imp 1954 95
imp 1955 95
all 1956
imp 1957 95
imp 1888 1958
imp 1959 95
imp 1884 1960
imp 1961 95
imp 1883 197
imp 1938 1736
imp 1964 95
imp 1965 95
imp 1914 1966
imp 1967 95
imp 1968 95
imp 1890 1969
imp 1970 95
imp 1971 95
all 1972
imp 1973 95
imp 1974 95
all 1975
imp 1976 95
imp 1977 95
all 1978
imp 1979 95
imp 1980 95
all 1981
imp 1982 95
imp 1888 1983
imp 1984 95
imp 1963 1985
imp 1986 95
imp 1987 110
imp 1962 1988
all 1989
all 1990
all 1991
all 1992
imp 186 1354
= 408 133
imp 540 1411
imp 1996 95
imp 1997 95
imp 1381 1998
imp 1999 95
imp 2000 95
imp 1995 2001
imp 2002 95
imp 2003 95
all 2004
imp 2005 95
imp 2006 95
all 2007
imp 2008 95
imp 2009 95
all 2010
imp 2011 95
imp 2012 95
all 2013
imp 2014 95
imp 98 2015
imp 2016 95
imp 1994 2017
imp 2018 95
all 2019
= 511 292
imp 2021 95
all 2022
imp 2023 95
imp 2024 197
= 548 133
imp 2026 95
all 2027
imp 2028 95
+ 550 118
= 2030 512
= 175 1594
imp 2032 95
all 2033
imp 2034 95
imp 2035 467
all 2036
all 2037
s 1166
* 2039 8
s 2040
= 511 2041
imp 2042 95
all 2043
imp 2044 95
* 0 2041
+ 2046 133
= 20 2047
imp 2048 95
all 2049
imp 2050 95
imp 2051 95
imp 2045 2052
imp 2053 95
imp 2054 95
imp 2038 2055
imp 2056 95
imp 2057 95
imp 427 2058
imp 2059 95
imp 2060 95
all 2061
imp 2062 95
imp 2063 95
all 2064
imp 2065 95
imp 2066 1736
imp 2067 95
imp 2068 95
imp 1914 2069
imp 2070 95
imp 2071 95
imp 2031 2072
imp 2073 95
imp 2074 95
all 2075
imp 2076 95
imp 2077 95
all 2078
imp 2079 95
imp 2080 95
all 2081
imp 2082 95
imp 2083 95
all 2084
imp 2085 95
imp 2029 2086
imp 2087 95
imp 2025 2088
imp 2089 95
+ 1121 0
= 2091 292
imp 2092 95
all 2093
imp 2094 95
imp 2095 222
= 548 510
imp 2097 95
all 2098
imp 2099 95
= 2030 513
= 472 1707
imp 2102 95
all 2103
imp 2104 95
+ 1712 409
= 20 2106
imp 2107 95
all 2108
imp 2109 95
imp 2110 95
imp 2105 2111
imp 2112 95
imp 2113 95
imp 1704 2114
imp 2115 95
imp 2116 95
imp 427 2117
imp 2118 95
imp 2119 95
all 2120
imp 2121 95
imp 2122 95
all 2123
imp 2124 95
imp 2066 1810
imp 2126 95
imp 2127 95
imp 2125 2128
imp 2129 95
imp 2130 95
imp 2101 2131
imp 2132 95
imp 2133 95
all 2134
imp 2135 95
imp 2136 95
all 2137
imp 2138 95
imp 2139 95
all 2140
imp 2141 95
imp 2142 95
all 2143
imp 2144 95
imp 2100 2145
imp 2146 95
imp 2096 2147
imp 2148 95
imp 2090 2149
imp 1962 2150
all 2151
all 2152
all 2153
all 2154
imp 1874 95
all 2156
imp 2157 95
all 2158
all 2159
* 8 409
s 2161
+ 2162 0
= 2163 453
imp 2164 95
all 2165
imp 2166 95
+ 458 2161
= 133 2168
imp 2169 95
all 2170
imp 2171 95
imp 2172 95
imp 2167 2173
imp 2174 95
imp 447 2175
imp 614 2176
all 2177
all 2178
imp 2179 618
imp 2180 95
imp 2181 95
imp 427 2182
imp 2183 95
imp 2184 95
all 2185
imp 2186 95
imp 2187 95
all 2188
imp 2189 95
all 2190
* 8 512
s 2192
+ 2193 0
= 2194 453
imp 2195 95
all 2196
imp 2197 95
+ 458 2192
= 133 2199
imp 2200 95
all 2201
imp 2202 95
imp 2203 95
imp 2198 2204
imp 2205 95
imp 447 2206
imp 1023 2207
all 2208
all 2209
imp 2210 1099
imp 2211 95
imp 2212 95
imp 427 2213
imp 2214 95
imp 2215 95
all 2216
imp 2217 95
imp 2218 95
all 2219
imp 2220 95
imp 1114 2207
all 2222
all 2223
* 118 409
s 2225
+ 2226 0
= 2227 1123
imp 2228 95
all 2229
imp 2230 95
+ 1128 2225
= 20 2232
imp 2233 95
all 2234
imp 2235 95
imp 2236 95
imp 2231 2237
imp 2238 95
imp 2239 95
imp 2224 2240
imp 2241 95
imp 2242 95
imp 427 2243
imp 2244 95
imp 2245 95
all 2246
imp 2247 95
imp 2248 95
all 2249
imp 2250 95
imp 2221 2251
all 2252
all 2253
all 2254
imp 2221 95
all 2256
imp 2257 95
all 2258
all 2259
+ 0 57
= 199 2261
all 2262
* 411 118
+ 2264 8
* 411 20
+ 2266 0
+ 2265 2267
+ 118 20
* 411 2269
+ 2270 11
= 2268 2271
all 2272
all 2273
all 2274
all 2275
* 411 0
+ 2277 411
* 411 2261
+ 2279 1
= 2278 2280
all 2281
+ 57 57
* 411 57
+ 2284 1
= 2283 2285
= 411 2285
+ 2285 57
+ 2284 57
= 2288 2289
s 411
= 2291 2289
+ 2289 57
* 411 2285
+ 2294 1
= 2293 2295
s 2291
= 2297 2295
* 411 8
+ 2299 0
* 20 2300
* 411 75
+ 2302 76
= 2301 2303
all 2304
all 2305
all 2306
+ 2295 2285
* 411 2289
+ 2309 1
= 2308 2310
* 2285 2289
= 2312 2310
+ 2310 57
+ 2309 57
= 2314 2315
* 411 2310
+ 2317 1
+ 2318 2285
* 411 2315
+ 2320 1
= 2319 2321
* 2285 2315
= 2323 2321
+ 2321 57
+ 2320 57
= 2325 2326
* 411 2321
+ 2328 1
+ 2329 2285
* 411 2326
+ 2331 1
= 2330 2332
* 2285 2326
= 2334 2332
+ 2332 57
+ 2331 57
= 2336 2337
* 411 2332
+ 2339 1
+ 2340 2285
* 411 2337
+ 2342 1
= 2341 2343
* 2285 2337
= 2345 2343
+ 2343 57
+ 2342 57
= 2347 2348
* 411 2343
+ 2350 1
+ 2351 2285
* 411 2348
+ 2353 1
= 2352 2354
* 2285 2348
= 2356 2354
+ 2354 57
+ 2353 57
= 2358 2359
* 411 2354
+ 2361 1
+ 2362 2285
* 411 2359
+ 2364 1
= 2363 2365
* 2285 2359
= 2367 2365
* 2285 2365
* 411 2365
+ 2370 1
= 2369 2371
+ 2315 57
* 411 2295
+ 2374 1
= 2373 2375
+ 2326 57
* 411 2375
+ 2378 1
= 2377 2379
+ 2337 57
* 411 2379
+ 2382 1
= 2381 2383
+ 2348 57
* 411 2383
+ 2386 1
= 2385 2387
+ 57 2359
* 411 2387
+ 2390 1
= 2389 2391
+ 2285 2365
* 411 2391
+ 2394 1
= 2393 2395
+ 2295 2371
* 411 2395
+ 2398 1
= 2397 2399
* 2285 2285
= 2401 2295
* 2285 2295
= 2403 2375
* 2285 2375
= 2405 2379
* 2285 2379
= 2407 2383
* 2285 2383
= 2409 2387
* 2285 2387
= 2411 2391
* 2285 2391
= 2413 2395
* 2285 2395
= 2415 2399
= 0 118
imp 363 2417
+ 638 8
= 2419 133
imp 2420 95
all 2421
imp 2422 95
imp 2423 95
imp 348 2424
imp 2425 95
imp 369 2426
imp 2427 95
imp 2418 2428
imp 2429 95
imp 353 2430
all 2431
all 2432
all 2433
all 2434
= 0 20
imp 364 2436
+ 76 8
= 2438 118
imp 2439 95
all 2440
imp 2441 95
imp 2442 95
imp 240 2443
imp 2444 95
imp 396 2445
imp 2446 95
imp 2437 2447
imp 2448 95
imp 2449 95
all 2450
imp 2451 95
all 2452
all 2453
= 548 409
imp 2455 95
all 2456
imp 2457 95
* 133 118
+ 2459 20
= 2460 409
imp 2461 95
imp 2458 2462
imp 2463 95
= 10 409
imp 2465 95
all 2466
imp 2467 95
* 133 8
+ 2469 0
= 2470 409
imp 2471 95
imp 2468 2472
imp 2473 95
= 118 8
= 20 0
imp 2476 95
imp 2475 2477
imp 2478 95
imp 2474 2479
imp 2464 2480
all 2481
all 2482
all 2483
all 2484
all 2485
all 2486
imp 2430 353
imp 386 2488
imp 369 2489
all 2490
all 2491
all 2492
all 2493
imp 2430 350
imp 386 2495
all 2496
all 2497
all 2498
all 2499
all 351
imp 2501 95
imp 400 2502
all 2503
all 2504
all 2505
s 139
+ 2507 0
= 2508 141
imp 2509 95
all 2510
imp 2511 95
imp 114 2512
imp 1883 2513
all 2514
all 2515
all 2516
all 2517
* 20 9
= 548 2519
imp 2520 95
all 2521
imp 2522 95
imp 400 2523
imp 396 2524
all 2525
all 2526
all 2527
+ 154 0
= 2529 133
imp 2530 95
all 2531
imp 2532 95
imp 210 2533
imp 2533 210
imp 2535 95
imp 2534 2536
imp 2537 95
imp 386 2538
imp 369 2539
all 2540
all 2541
all 2542
all 2543
= 412 133
imp 2545 95
all 2546
imp 2547 95
imp 1461 95
= 0 133
imp 2549 2550
imp 729 2551
all 2552
imp 2553 95
imp 2548 2554
imp 2555 95
+ 409 0
= 2557 57
imp 2558 95
all 2559
imp 2560 95
imp 2561 363
= 502 1
imp 2563 363
* 8 428
s 2565
+ 2566 0
= 2567 453
imp 2568 95
all 2569
imp 2570 95
+ 458 2565
= 133 2572
imp 2573 95
all 2574
imp 2575 95
imp 2576 95
imp 2571 2577
imp 2578 95
imp 447 2579
imp 544 2580
all 2581
all 2582
imp 2583 566
imp 2584 95
imp 2585 95
imp 427 2586
imp 2587 95
imp 2588 95
all 2589
imp 2590 95
imp 2591 95
all 2592
imp 2593 95
= 70 428
imp 2595 95
imp 2594 2596
imp 2597 95
imp 2598 95
all 2599
imp 2600 95
= 412 409
imp 2602 95
all 2603
imp 2604 95
imp 2563 95
* 409 0
= 2607 8
imp 2608 95
all 2609
imp 2610 95
imp 2611 95
imp 2606 2612
imp 2605 2613
imp 2614 95
imp 2601 2615
imp 2616 95
imp 2617 95
imp 2564 2618
imp 2619 95
imp 2620 95
imp 2562 2621
imp 2622 95
imp 2623 95
all 2624
imp 2625 95
imp 2556 2626
imp 2556 95
imp 2628 364
imp 2629 95
imp 2627 2630
imp 2631 95
* 8 473
s 2633
+ 2634 0
= 2635 453
imp 2636 95
all 2637
imp 2638 95
+ 458 2633
= 133 2640
imp 2641 95
all 2642
imp 2643 95
imp 2644 95
imp 2639 2645
imp 2646 95
imp 447 2647
imp 1023 2648
all 2649
all 2650
imp 2651 1099
imp 2652 95
imp 2653 95
imp 427 2654
imp 2655 95
imp 2656 95
all 2657
imp 2658 95
imp 2659 95
all 2660
imp 2661 95
s 154
+ 2663 0
* 1121 409
s 2665
= 2664 2666
imp 2667 95
all 2668
imp 2669 95
* 0 2666
+ 2671 154
= 549 2672
imp 2673 95
all 2674
imp 2675 95
imp 2676 95
imp 2670 2677
imp 2678 95
imp 2679 95
imp 2662 2680
imp 2681 95
imp 2682 95
imp 2632 2683
imp 2684 95
imp 2685 95
all 2686
imp 2687 95
imp 2688 95
all 2689
imp 2690 95
imp 447 2691
imp 1023 2692
all 2693
all 2694
imp 2695 95
imp 1019 2696
imp 2697 95
imp 2698 95
imp 427 2699
imp 2700 95
imp 2701 95
all 2702
imp 2703 95
imp 2704 95
all 2705
imp 2706 95
imp 2707 95
all 2708
imp 2709 95
all 2710
all 2711
= 548 512
imp 2713 95
all 2714
imp 2715 95
* 297 133
s 2717
= 10 2718
imp 2719 95
all 2720
imp 2721 95
* 0 2718
+ 2723 8
= 409 2724
imp 2725 95
all 2726
imp 2727 95
imp 2728 95
imp 2722 2729
imp 2730 95
+ 473 118
s 2732
= 412 2733
imp 2734 95
all 2735
imp 2736 95
+ 502 133
s 2738
= 65 2739
imp 2740 95
all 2741
imp 2742 95
= 0 2733
imp 2549 2744
imp 2743 2745
all 2746
imp 2747 95
imp 2737 2748
imp 2749 95
+ 512 20
s 2751
* 8 2752
= 0 2753
imp 2750 2754
imp 2750 95
= 0 8
imp 2756 2757
imp 2758 95
imp 2755 2759
imp 2760 95
imp 2731 2761
imp 822 2762
imp 2716 2763
all 2764
all 2765
all 2766
imp 2767 95
imp 1019 2768
imp 2769 95
imp 2770 95
imp 427 2771
imp 2772 95
imp 2773 95
all 2774
imp 2775 95
imp 2776 95
all 2777
imp 2778 95
imp 2779 95
all 2780
imp 2781 95
all 2782
all 2783
= 412 292
imp 2785 95
all 2786
imp 2787 95
= 65 510
imp 2789 95
all 2790
imp 2791 95
= 0 292
imp 2549 2793
imp 2792 2794
all 2795
imp 2796 95
imp 2788 2797
imp 2798 95
* 8 174
= 0 2800
imp 2799 2801
imp 2799 95
imp 2803 2757
imp 2804 95
imp 2802 2805
imp 2806 95
imp 2731 2807
imp 822 2808
imp 2716 2809
all 2810
all 2811
all 2812
imp 2813 95
imp 1019 2814
imp 2815 95
imp 2816 95
imp 427 2817
imp 2818 95
imp 2819 95
all 2820
imp 2821 95
imp 2822 95
all 2823
imp 2824 95
imp 2825 95
all 2826
imp 2827 95
all 2828
imp 2829 95
imp 2784 2830
imp 2831 95
imp 2832 95
imp 2712 2833
imp 2834 95
+ 2291 0
= 2836 133
imp 2837 95
all 2838
imp 2839 95
= 412 8
imp 2841 95
all 2842
imp 2843 95
imp 2549 2757
imp 668 2845
all 2846
imp 2847 95
imp 2844 2848
imp 2849 95
= 472 8
imp 2851 95
all 2852
imp 2853 95
* 411 409
s 2855
+ 2856 0
= 2857 8
imp 2858 95
all 2859
imp 2860 95
imp 2854 2861
imp 2850 2862
all 2863
= 2291 1
imp 2865 363
= 254 2291
imp 2867 95
all 2868
imp 2869 95
= 10 2291
imp 2871 95
all 2872
imp 2873 95
* 2291 118
+ 2875 0
* 411 133
= 2876 2877
imp 2878 95
imp 2874 2879
imp 2880 95
imp 2881 95
all 2882
imp 2883 95
imp 2870 2884
imp 2885 95
imp 2866 2886
imp 2887 95
s 2877
+ 2889 0
= 2890 133
imp 2891 95
all 2892
imp 2893 95
imp 2894 364
= 134 2877
imp 2896 95
all 2897
imp 2898 95
* 411 512
= 1585 2900
* 411 1279
= 175 2902
imp 2903 95
all 2904
imp 2905 95
imp 2906 467
all 2907
all 2908
* 411 428
s 2910
* 2911 8
s 2912
= 472 2913
imp 2914 95
all 2915
imp 2916 95
* 0 2913
+ 2918 409
= 20 2919
imp 2920 95
all 2921
imp 2922 95
imp 2923 95
imp 2917 2924
imp 2925 95
imp 2926 95
imp 2909 2927
imp 2928 95
imp 2929 95
imp 427 2930
imp 2931 95
imp 2932 95
all 2933
imp 2934 95
imp 2935 95
all 2936
imp 2937 95
imp 2938 1665
imp 2939 95
imp 2940 95
imp 2901 2941
imp 2942 95
imp 2943 95
all 2944
imp 2945 95
imp 2946 95
all 2947
imp 2948 95
imp 2949 95
all 2950
imp 2951 95
imp 2952 95
all 2953
imp 2954 95
imp 2899 2955
imp 2956 95
imp 2895 2957
imp 2958 95
* 1761 8
s 2960
= 548 2961
imp 2962 95
all 2963
imp 2964 95
* 0 2961
+ 2966 118
= 20 2967
imp 2968 95
all 2969
imp 2970 95
imp 2971 95
imp 2965 2972
imp 2973 95
= 175 513
imp 2975 95
all 2976
imp 2977 95
= 473 1
imp 2979 363
= 70 502
imp 2981 95
imp 2594 2982
imp 2983 95
imp 2984 95
all 2985
imp 2986 95
imp 2979 95
imp 2988 2612
imp 2605 2989
imp 2990 95
imp 2987 2991
imp 2992 95
imp 2993 95
imp 2980 2994
imp 2995 95
imp 2996 95
imp 2562 2997
imp 2998 95
imp 2999 95
all 3000
imp 3001 95
imp 2556 3002
imp 3003 2630
imp 3004 95
imp 3005 2683
imp 3006 95
imp 3007 95
all 3008
imp 3009 95
imp 3010 95
all 3011
imp 3012 95
imp 447 3013
imp 2978 3014
all 3015
all 3016
imp 3017 95
imp 2974 3018
imp 3019 95
imp 3020 95
imp 427 3021
imp 3022 95
imp 3023 95
all 3024
imp 3025 95
imp 3026 95
all 3027
imp 3028 95
imp 3029 110
imp 2959 3030
imp 2888 3031
imp 2864 3032
imp 2840 3033
all 3034
all 3035
all 3036
all 3037
= 254 1158
imp 3039 95
all 3040
imp 3041 95
* 428 428
+ 3043 0
* 411 1158
= 3044 3045
imp 3046 95
all 3047
imp 3048 95
s 3045
+ 3050 0
* 1629 1629
= 3051 3052
imp 3053 95
all 3054
imp 3055 95
imp 3056 95
imp 3049 3057
imp 3058 95
= 3051 1158
imp 3060 95
all 3061
imp 3062 95
= 512 1
imp 3063 3064
+ 1158 0
= 3066 3045
imp 3067 95
all 3068
imp 3069 95
+ 1271 118
* 411 1271
= 3071 3072
v n19
* 411 3074
= 175 3075
imp 3076 95
all 3077
imp 3078 95
imp 3079 467
all 3080
all 3081
v n17
* 411 3083
s 3084
* 3085 8
s 3086
= 472 3087
imp 3088 95
all 3089
imp 3090 95
* 0 3087
+ 3092 409
= 20 3093
imp 3094 95
all 3095
imp 3096 95
imp 3097 95
imp 3091 3098
imp 3099 95
imp 3100 95
imp 3082 3101
imp 3102 95
imp 3103 95
imp 427 3104
imp 3105 95
imp 3106 95
all 3107
imp 3108 95
imp 3109 95
all 3110
imp 3111 95
= 175 3074
imp 3113 95
all 3114
imp 3115 95
imp 3116 467
all 3117
all 3118
s 3083
* 3120 8
s 3121
= 511 3122
imp 3123 95
all 3124
imp 3125 95
* 0 3122
+ 3127 133
= 20 3128
imp 3129 95
all 3130
imp 3131 95
imp 3132 95
imp 3126 3133
imp 3134 95
imp 3135 95
imp 3119 3136
imp 3137 95
imp 3138 95
imp 427 3139
imp 3140 95
imp 3141 95
all 3142
imp 3143 95
imp 3144 95
all 3145
imp 3146 95
* 65 1158
= 3148 20
imp 3149 95
imp 577 3150
imp 3151 95
imp 3152 95
imp 3147 3153
imp 3154 95
imp 3155 95
imp 3112 3156
imp 3157 95
imp 3158 95
imp 3073 3159
imp 3160 95
imp 3161 95
all 3162
imp 3163 95
imp 3164 95
all 3165
imp 3166 95
imp 3167 95
all 3168
imp 3169 95
imp 3170 95
all 3171
imp 3172 95
imp 3070 3173
imp 3174 95
imp 3065 3175
imp 3176 95
* 411 1234
* 8 3178
s 3179
+ 3180 0
= 3181 453
imp 3182 95
all 3183
imp 3184 95
+ 458 3179
= 133 3186
imp 3187 95
all 3188
imp 3189 95
imp 3190 95
imp 3185 3191
imp 3192 95
imp 447 3193
imp 1275 3194
all 3195
all 3196
+ 1166 0
= 3198 1282
imp 3199 95
all 3200
imp 3201 95
+ 1287 502
= 20 3203
imp 3204 95
all 3205
imp 3206 95
imp 3207 95
imp 3202 3208
imp 3209 95
imp 3210 95
imp 3197 3211
imp 3212 95
imp 3213 95
imp 427 3214
imp 3215 95
imp 3216 95
all 3217
imp 3218 95
imp 3219 95
all 3220
imp 3221 95
* 57 409
s 3223
= 412 3224
imp 3225 95
all 3226
imp 3227 95
* 0 3224
+ 3229 57
= 549 3230
imp 3231 95
all 3232
imp 3233 95
imp 3234 95
imp 3228 3235
imp 3236 95
* 2039 409
s 3238
= 511 3239
imp 3240 95
all 3241
imp 3242 95
* 0 3239
+ 3244 133
= 549 3245
imp 3246 95
all 3247
imp 3248 95
imp 3249 95
imp 3243 3250
imp 3251 95
= 1279 1
imp 3253 363
= 70 1242
imp 3255 95
imp 2594 3256
imp 3257 95
imp 3258 95
all 3259
imp 3260 95
imp 3253 95
imp 3262 2612
imp 2605 3263
imp 3264 95
imp 3261 3265
imp 3266 95
imp 3267 95
imp 3254 3268
imp 3269 95
imp 3270 95
imp 2562 3271
imp 3272 95
imp 3273 95
all 3274
imp 3275 95
imp 2556 3276
imp 3277 2630
imp 3278 95
* 1121 502
s 3280
= 2664 3281
imp 3282 95
all 3283
imp 3284 95
* 0 3281
+ 3286 154
= 428 3287
imp 3288 95
all 3289
imp 3290 95
imp 3291 95
imp 3285 3292
imp 3293 95
imp 3294 95
imp 2662 3295
imp 3296 95
imp 3297 95
imp 3279 3298
imp 3299 95
imp 3300 95
all 3301
imp 3302 95
imp 3303 95
all 3304
imp 3305 95
imp 1038 3306
imp 2035 3307
all 3308
all 3309
* 57 20
s 3311
= 412 3312
imp 3313 95
all 3314
imp 3315 95
* 0 3312
+ 3317 57
= 118 3318
imp 3319 95
all 3320
imp 3321 95
imp 3322 95
imp 3316 3323
imp 3324 95
* 1166 20
s 3326
= 10 3327
imp 3328 95
all 3329
imp 3330 95
* 0 3327
+ 3332 8
= 118 3333
imp 3334 95
all 3335
imp 3336 95
imp 3337 95
imp 3331 3338
imp 3339 95
= 548 1279
imp 3341 95
all 3342
imp 3343 95
= 175 741
imp 3345 95
all 3346
imp 3347 95
* 0 741
+ 3349 20
= 549 3350
imp 3351 95
all 3352
imp 3353 95
imp 3354 95
imp 3348 3355
imp 3356 95
* 297 409
s 3358
= 10 3359
imp 3360 95
all 3361
imp 3362 95
* 0 3359
+ 3364 8
= 549 3365
imp 3366 95
all 3367
imp 3368 95
imp 3369 95
imp 3363 3370
imp 3371 95
imp 3372 2807
imp 3357 3373
imp 3344 3374
all 3375
all 3376
all 3377
* 512 8
= 134 3379
imp 3380 95
all 3381
imp 3382 95
imp 3378 3383
imp 3340 3384
imp 3325 3385
imp 3310 3386
imp 3252 3387
imp 3237 3388
imp 3222 3389
imp 3177 3390
imp 3059 3391
imp 3042 3392
all 3393
all 3394
all 3395
all 3396
all 3397
all 3398
all 3399
all 3400
all 3401
all 3402
all 3403
= 412 118
imp 3405 95
all 3406
imp 3407 95
* 57 133
s 3409
= 412 3410
imp 3411 95
all 3412
imp 3413 95
* 0 3410
+ 3415 57
= 409 3416
imp 3417 95
all 3418
imp 3419 95
imp 3420 95
imp 3414 3421
imp 3422 95
= 548 549
imp 3424 95
all 3425
imp 3426 95
* 292 512
s 3428
= 175 3429
imp 3430 95
all 3431
imp 3432 95
* 0 3429
+ 3434 20
= 473 3435
imp 3436 95
all 3437
imp 3438 95
imp 3439 95
imp 3433 3440
imp 3441 95
* 297 512
s 3443
= 10 3444
imp 3445 95
all 3446
imp 3447 95
* 0 3444
+ 3449 8
= 473 3450
imp 3451 95
all 3452
imp 3453 95
imp 3454 95
imp 3448 3455
imp 3456 95
imp 3457 2807
imp 3442 3458
imp 3427 3459
all 3460
all 3461
all 3462
* 8 2297
s 3464
+ 3465 0
= 3466 453
imp 3467 95
all 3468
imp 3469 95
+ 458 3464
= 133 3471
imp 3472 95
all 3473
imp 3474 95
imp 3475 95
imp 3470 3476
imp 3477 95
imp 447 3478
imp 1491 3479
all 3480
all 3481
imp 3482 1510
imp 3483 95
imp 3484 95
imp 427 3485
imp 3486 95
imp 3487 95
all 3488
imp 3489 95
imp 3490 95
all 3491
imp 3492 95
imp 3493 114
imp 3463 3494
imp 822 3495
imp 3423 3496
imp 3408 3497
all 3498
all 3499
all 3500
all 3501
all 3502
= 2836 549
imp 3504 95
all 3505
imp 3506 95
= 1220 8
imp 3508 95
all 3509
imp 3510 95
s 2900
+ 3512 0
= 3513 8
imp 3514 95
all 3515
imp 3516 95
imp 3511 3517
imp 2850 3518
all 3519
* 409 409
+ 3521 0
* 411 549
= 3522 3523
imp 3524 95
all 3525
imp 3526 95
s 3523
+ 3528 0
* 471 471
= 3529 3530
imp 3531 95
all 3532
imp 3533 95
imp 3534 95
imp 3527 3535
imp 3536 95
= 118 1
imp 2865 3538
* 2291 133
+ 3540 0
= 3541 3523
imp 3542 95
imp 2874 3543
imp 3544 95
imp 3545 95
all 3546
imp 3547 95
imp 2870 3548
imp 3549 95
imp 3539 3550
imp 3551 95
= 3529 549
imp 3553 95
all 3554
imp 3555 95
imp 3556 363
= 1227 3523
imp 3558 95
all 3559
imp 3560 95
* 411 502
= 1232 3562
= 175 3072
imp 3564 95
all 3565
imp 3566 95
imp 3567 467
all 3568
all 3569
s 2902
* 3571 8
s 3572
= 472 3573
imp 3574 95
all 3575
imp 3576 95
* 0 3573
+ 3578 409
= 20 3579
imp 3580 95
all 3581
imp 3582 95
imp 3583 95
imp 3577 3584
imp 3585 95
imp 3586 95
imp 3570 3587
imp 3588 95
imp 3589 95
imp 427 3590
imp 3591 95
imp 3592 95
all 3593
imp 3594 95
imp 3595 95
all 3596
imp 3597 95
* 65 549
= 3599 20
imp 3600 95
imp 577 3601
imp 3602 95
imp 3603 95
imp 1307 3604
imp 3605 95
imp 3606 95
imp 3598 3607
imp 3608 95
imp 3609 95
imp 3563 3610
imp 3611 95
imp 3612 95
all 3613
imp 3614 95
imp 3615 95
all 3616
imp 3617 95
imp 3618 95
all 3619
imp 3620 95
imp 3621 95
all 3622
imp 3623 95
imp 3561 3624
imp 3625 95
imp 3557 3626
imp 3627 95
* 8 2910
s 3629
+ 3630 0
= 3631 453
imp 3632 95
all 3633
imp 3634 95
+ 458 3629
= 133 3636
imp 3637 95
all 3638
imp 3639 95
imp 3640 95
imp 3635 3641
imp 3642 95
imp 447 3643
imp 506 3644
all 3645
all 3646
imp 3647 529
imp 3648 95
imp 3649 95
imp 427 3650
imp 3651 95
imp 3652 95
all 3653
imp 3654 95
imp 3655 95
all 3656
imp 3657 95
imp 544 3479
all 3659
all 3660
imp 3661 566
imp 3662 95
imp 3663 95
imp 427 3664
imp 3665 95
imp 3666 95
all 3667
imp 3668 95
imp 3669 95
all 3670
imp 3671 95
= 119 75
imp 3673 95
all 3674
imp 3675 95
imp 3672 3676
imp 3658 3677
imp 3628 3678
imp 3552 3679
imp 3537 3680
imp 3520 3681
imp 3507 3682
imp 3503 3683
imp 3404 3684
imp 3038 3685
imp 2835 3686
all 3687
all 3688
all 3689
all 3690
all 3691
all 3692
+ 2375 57
+ 2374 57
= 3694 3695
+ 2387 57
+ 2386 57
= 3697 3698
+ 2391 2285
* 411 3698
+ 3701 1
= 3700 3702
+ 2395 2295
* 411 3702
+ 3705 1
= 3704 3706
+ 2399 3695
* 411 3706
+ 3709 57
= 3708 3710
* 2285 3698
= 3712 3702
* 2285 3702
= 3714 3706
* 2285 3706
+ 3709 1
= 3716 3717
+ 3717 57
= 3719 3710
= 10 2399
imp 3721 95
all 3722
imp 3723 95
imp 3724 95
= 11 2266
imp 3726 95
all 3727
imp 3728 95
imp 3729 95
imp 192 3730
imp 3731 95
imp 3732 95
imp 2850 3733
imp 3734 95
imp 3735 95
all 3736
imp 3737 95
hyp
+ 2399 0
= 3740 8
imp 3741 95
all 3742
imp 3743 95
s 2266
+ 3745 0
= 3746 8
imp 3747 95
all 3748
imp 3749 95
imp 192 3750
imp 2850 3751
all 3752
= 272 2266
imp 3754 95
all 3755
imp 3756 95
= 3746 266
imp 3758 95
all 3759
imp 3760 95
imp 3761 95
imp 3757 3762
imp 3763 95
imp 3764 95
all 3765
spec 314 2277 3739
imp 2865 197
* 2291 8
+ 3769 0
= 3770 2264
imp 3771 95
imp 2874 3772
imp 3773 95
imp 3774 95
all 3775
imp 3776 95
imp 2870 3777
imp 3778 95
imp 3768 3779
imp 3780 95
imp 3781 95
all 3782
= 349 2877
imp 3784 95
imp 348 3785
imp 3786 95
imp 3787 95
all 3788
imp 3789 95
imp 396 3790
imp 3791 95
imp 392 3792
imp 3793 95
imp 3794 95
all 3795
imp 3796 95
spec 404 2299 3739
spec 3797 2291 3798
imp 2894 197
imp 1656 1736
imp 3801 95
imp 3802 95
imp 2938 3803
imp 3804 95
imp 3805 95
imp 2901 3806
imp 3807 95
imp 3808 95
all 3809
imp 3810 95
imp 3811 95
all 3812
imp 3813 95
imp 3814 95
all 3815
imp 3816 95
imp 3817 95
all 3818
imp 3819 95
imp 2899 3820
imp 3821 95
imp 3800 3822
imp 3823 95
imp 3824 95
all 3825
= 2857 20
imp 3827 95
all 3828
imp 3829 95
imp 3830 197
= 28 2855
imp 3832 95
all 3833
imp 3834 95
* 411 473
= 1156 3836
* 411 1242
= 175 3838
imp 3839 95
all 3840
imp 3841 95
imp 3842 467
all 3843
all 3844
* 3050 8
s 3846
= 472 3847
imp 3848 95
all 3849
imp 3850 95
* 0 3847
+ 3852 409
= 20 3853
imp 3854 95
all 3855
imp 3856 95
imp 3857 95
imp 3851 3858
imp 3859 95
imp 3860 95
imp 3845 3861
imp 3862 95
imp 3863 95
imp 427 3864
imp 3865 95
imp 3866 95
all 3867
imp 3868 95
imp 3869 95
all 3870
imp 3871 95
imp 3872 1853
imp 3873 95
imp 3874 95
imp 3837 3875
imp 3876 95
imp 3877 95
all 3878
imp 3879 95
imp 3880 95
all 3881
imp 3882 95
imp 3883 95
all 3884
imp 3885 95
imp 3886 95
all 3887
imp 3888 95
imp 3835 3889
imp 3890 95
imp 3831 3891
imp 3892 95
imp 3893 95
all 3894
imp 3895 95
spec 2159 2266 3739
spec 3896 20 3897
* 8 3562
s 3899
+ 3900 0
= 3901 453
imp 3902 95
all 3903
imp 3904 95
+ 458 3899
= 133 3906
imp 3907 95
all 3908
imp 3909 95
imp 3910 95
imp 3905 3911
imp 3912 95
imp 447 3913
imp 544 3914
all 3915
all 3916
imp 3917 566
imp 3918 95
imp 3919 95
imp 427 3920
imp 3921 95
imp 3922 95
all 3923
imp 3924 95
imp 3925 95
all 3926
imp 3927 95
imp 3928 95
all 3929
imp 1023 3644
all 3931
all 3932
imp 3933 1099
imp 3934 95
imp 3935 95
imp 427 3936
imp 3937 95
imp 3938 95
all 3939
imp 3940 95
imp 3941 95
all 3942
imp 3943 95
imp 3944 95
all 3945
imp 3946 95
spec 2259 2264 3739
spec 3947 20 3948
imp 3672 95
all 3950
imp 1023 3479
all 3952
all 3953
imp 3954 1099
imp 3955 95
imp 3956 95
imp 427 3957
imp 3958 95
imp 3959 95
all 3960
imp 3961 95
imp 3962 95
all 3963
imp 3964 95
imp 3965 95
all 3966
imp 3967 95
spec 2259 2297 3739
spec 3968 20 3969
imp 1162 3479
all 3971
all 3972
= 548 1168
imp 3974 95
all 3975
imp 3976 95
+ 1173 118
= 20 3978
imp 3979 95
all 3980
imp 3981 95
imp 3982 95
imp 3977 3983
imp 3984 95
imp 3985 95
imp 3973 3986
imp 3987 95
imp 3988 95
imp 427 3989
imp 3990 95
imp 3991 95
all 3992
imp 3993 95
imp 3994 95
all 3995
imp 3996 95
imp 3997 95
all 3998
spec 3968 409 3969
spec 187 0 3739
* 512 133
+ 4002 0
= 4003 8
imp 4004 95
all 4005
imp 4006 95
= 10 4002
imp 4008 95
all 4009
imp 4010 95
* 473 409
= 175 4012
imp 4013 95
all 4014
imp 4015 95
+ 4012 0
= 4017 8
imp 4018 95
all 4019
imp 4020 95
imp 4021 192
imp 4016 4022
= 548 8
imp 4024 95
all 4025
imp 4026 95
imp 114 4027
imp 1849 4028
all 4029
* 549 118
spec 131 199 3739
spec 4030 4031 4032
spec 4023 0 4033
= 3513 512
imp 4035 95
all 4036
imp 4037 95
imp 4038 3538
+ 512 0
= 4040 2900
imp 4041 95
all 4042
imp 4043 95
+ 428 118
= 4045 2910
= 175 3178
imp 4047 95
all 4048
imp 4049 95
imp 4050 467
all 4051
all 4052
s 3838
* 4054 8
s 4055
= 472 4056
imp 4057 95
all 4058
imp 4059 95
* 0 4056
+ 4061 409
= 20 4062
imp 4063 95
all 4064
imp 4065 95
imp 4066 95
imp 4060 4067
imp 4068 95
imp 4069 95
imp 4053 4070
imp 4071 95
imp 4072 95
imp 427 4073
imp 4074 95
imp 4075 95
all 4076
imp 4077 95
imp 4078 95
all 4079
imp 4080 95
= 511 1245
imp 4082 95
all 4083
imp 4084 95
+ 1250 133
= 20 4086
imp 4087 95
all 4088
imp 4089 95
imp 4090 95
imp 4085 4091
imp 4092 95
imp 4093 95
imp 1241 4094
imp 4095 95
imp 4096 95
imp 427 4097
imp 4098 95
imp 4099 95
all 4100
imp 4101 95
imp 4102 95
all 4103
imp 4104 95
* 65 512
= 4106 20
imp 4107 95
imp 577 4108
imp 4109 95
imp 4110 95
imp 4105 4111
imp 4112 95
imp 4113 95
imp 4081 4114
imp 4115 95
imp 4116 95
imp 4046 4117
imp 4118 95
imp 4119 95
all 4120
imp 4121 95
imp 4122 95
all 4123
imp 4124 95
imp 4125 95
all 4126
imp 4127 95
imp 4128 95
all 4129
imp 4130 95
imp 4044 4131
imp 4132 95
imp 4039 4133
imp 4134 95
+ 2297 0
= 4136 512
imp 4137 95
all 4138
imp 4139 95
= 4136 473
imp 4141 95
all 4142
imp 4143 95
imp 1625 3479
all 4145
all 4146
imp 4147 1645
imp 4148 95
imp 4149 95
imp 427 4150
imp 4151 95
imp 4152 95
all 4153
imp 4154 95
imp 4155 95
all 4156
imp 4157 95
s 3836
+ 4159 0
= 4160 473
imp 4161 95
all 4162
imp 4163 95
imp 4164 197
+ 473 0
= 4166 3836
imp 4167 95
all 4168
imp 4169 95
+ 1158 118
= 4171 3045
v n16
* 411 4173
= 175 4174
imp 4175 95
all 4176
imp 4177 95
imp 4178 467
all 4179
all 4180
s 3072
* 4182 8
s 4183
= 472 4184
imp 4185 95
all 4186
imp 4187 95
* 0 4184
+ 4189 409
= 20 4190
imp 4191 95
all 4192
imp 4193 95
imp 4194 95
imp 4188 4195
imp 4196 95
imp 4197 95
imp 4181 4198
imp 4199 95
imp 4200 95
imp 427 4201
imp 4202 95
imp 4203 95
all 4204
imp 4205 95
imp 4206 95
all 4207
imp 4208 95
= 175 4173
imp 4210 95
all 4211
imp 4212 95
imp 4213 467
all 4214
all 4215
s 1271
* 4217 8
s 4218
= 511 4219
imp 4220 95
all 4221
imp 4222 95
* 0 4219
+ 4224 133
= 20 4225
imp 4226 95
all 4227
imp 4228 95
imp 4229 95
imp 4223 4230
imp 4231 95
imp 4232 95
imp 4216 4233
imp 4234 95
imp 4235 95
imp 427 4236
imp 4237 95
imp 4238 95
all 4239
imp 4240 95
imp 4241 95
all 4242
imp 4243 95
imp 4244 1736
imp 4245 95
imp 4246 95
imp 4209 4247
imp 4248 95
imp 4249 95
imp 4172 4250
imp 4251 95
imp 4252 95
all 4253
imp 4254 95
imp 4255 95
all 4256
imp 4257 95
imp 4258 95
all 4259
imp 4260 95
imp 4261 95
all 4262
imp 4263 95
imp 4170 4264
imp 4265 95
imp 4165 4266
imp 4267 95
* 473 8
= 175 4269
imp 4270 95
all 4271
imp 4272 95
imp 4268 4273
imp 4158 4274
imp 4144 4275
= 4136 502
imp 4277 95
all 4278
imp 4279 95
imp 1590 3479
all 4281
all 4282
= 511 1596
imp 4284 95
all 4285
imp 4286 95
+ 1601 133
= 20 4288
imp 4289 95
all 4290
imp 4291 95
imp 4292 95
imp 4287 4293
imp 4294 95
imp 4295 95
imp 4283 4296
imp 4297 95
imp 4298 95
imp 427 4299
imp 4300 95
imp 4301 95
all 4302
imp 4303 95
imp 4304 95
all 4305
imp 4306 95
s 3562
+ 4308 0
= 4309 502
imp 4310 95
all 4311
imp 4312 95
imp 4313 197
+ 502 0
= 4315 3562
imp 4316 95
all 4317
imp 4318 95
+ 1279 118
= 4320 2902
= 175 3084
imp 4322 95
all 4323
imp 4324 95
imp 4325 467
all 4326
all 4327
s 3178
* 4329 8
s 4330
= 472 4331
imp 4332 95
all 4333
imp 4334 95
* 0 4331
+ 4336 409
= 20 4337
imp 4338 95
all 4339
imp 4340 95
imp 4341 95
imp 4335 4342
imp 4343 95
imp 4344 95
imp 4328 4345
imp 4346 95
imp 4347 95
imp 427 4348
imp 4349 95
imp 4350 95
all 4351
imp 4352 95
imp 4353 95
all 4354
imp 4355 95
= 175 3083
imp 4357 95
all 4358
imp 4359 95
imp 4360 467
all 4361
all 4362
s 1234
* 4364 8
s 4365
= 511 4366
imp 4367 95
all 4368
imp 4369 95
* 0 4366
+ 4371 133
= 20 4372
imp 4373 95
all 4374
imp 4375 95
imp 4376 95
imp 4370 4377
imp 4378 95
imp 4379 95
imp 4363 4380
imp 4381 95
imp 4382 95
imp 427 4383
imp 4384 95
imp 4385 95
all 4386
imp 4387 95
imp 4388 95
all 4389
imp 4390 95
imp 4391 1736
imp 4392 95
imp 4393 95
imp 4356 4394
imp 4395 95
imp 4396 95
imp 4321 4397
imp 4398 95
imp 4399 95
all 4400
imp 4401 95
imp 4402 95
all 4403
imp 4404 95
imp 4405 95
all 4406
imp 4407 95
imp 4408 95
all 4409
imp 4410 95
imp 4319 4411
imp 4412 95
imp 4314 4413
imp 4414 95
* 502 8
= 175 4416
imp 4417 95
all 4418
imp 4419 95
imp 4415 4420
imp 4307 4421
imp 4280 4422
all 4423
= 4136 118
imp 4425 95
all 4426
imp 4427 95
imp 3482 1545
imp 4429 95
imp 4430 95
imp 427 4431
imp 4432 95
imp 4433 95
all 4434
imp 4435 95
imp 4436 95
all 4437
imp 4438 95
s 2264
+ 4440 0
= 4441 118
imp 4442 95
all 4443
imp 4444 95
imp 4445 197
= 119 2264
imp 4447 95
all 4448
imp 4449 95
= 1889 3523
= 175 3045
imp 4452 95
all 4453
imp 4454 95
imp 4455 467
all 4456
all 4457
* 4308 8
s 4459
= 472 4460
imp 4461 95
all 4462
imp 4463 95
* 0 4460
+ 4465 409
= 20 4466
imp 4467 95
all 4468
imp 4469 95
imp 4470 95
imp 4464 4471
imp 4472 95
imp 4473 95
imp 4458 4474
imp 4475 95
imp 4476 95
imp 427 4477
imp 4478 95
imp 4479 95
all 4480
imp 4481 95
imp 4482 95
all 4483
imp 4484 95
imp 4485 1966
imp 4486 95
imp 4487 95
imp 4451 4488
imp 4489 95
imp 4490 95
all 4491
imp 4492 95
imp 4493 95
all 4494
imp 4495 95
imp 4496 95
all 4497
imp 4498 95
imp 4499 95
all 4500
imp 4501 95
imp 4450 4502
imp 4503 95
imp 4446 4504
imp 4505 95
= 175 154
imp 4507 95
all 4508
imp 4509 95
imp 4506 4510
imp 4439 4511
imp 4428 4512
all 4513
all 4514
all 4515
* 2264 8
= 28 4517
imp 4518 95
all 4519
imp 4520 95
imp 4506 4521
imp 4439 4522
imp 369 4523
all 4524
all 4525
all 4526
imp 4527 95
imp 4516 4528
mp 4516 3739 3739
intro 4530
intro 4531
mp 4529 3739 4532
intro 4533
dne 4534
spec 4515 549 4535
spec 4424 0 4536
spec 4276 118 4537
= 3740 512
imp 4539 95
all 4540
imp 4541 95
= 4136 2399
imp 4543 95
all 4544
imp 4545 95
= 4136 8
imp 4547 95
all 4548
imp 4549 95
imp 3744 4550
imp 4546 4551
= 4136 20
imp 4553 95
all 4554
imp 4555 95
imp 114 4550
imp 4556 4557
all 4558
spec 131 2297 3739
spec 4559 2399 4560
spec 4552 549 4561
+ 2297 2371
= 4563 2399
spec 4544 2371 3739
= 4563 0
= 0 2399
= 2399 0
+ 2399 1
spec 3 2399 3739
= 4569 3740
refl 1
law 4572
refl 4569
law 4574
subst 4571 1 1 4573 4575
= 2399 2
= 2398 0
* 2285 0
= 2415 4579
= 2395 0
+ 2395 1
spec 3 2395 3739
+ 2395 0
= 4582 4584
refl 4582
law 4586
subst 4585 1 1 4573 4587
= 2395 2
= 2394 0
= 2413 4579
= 2391 0
+ 2391 1
spec 3 2391 3739
+ 2391 0
= 4593 4595
refl 4593
law 4597
subst 4596 1 1 4573 4598
= 2391 2
= 2390 0
= 2411 4579
= 2387 0
+ 2387 1
spec 3 2387 3739
+ 2387 0
= 4604 4606
refl 4604
law 4608
subst 4607 1 1 4573 4609
= 2387 2
= 2386 0
= 2409 4579
= 2383 0
+ 2383 1
spec 3 2383 3739
+ 2383 0
= 4615 4617
refl 4615
law 4619
subst 4618 1 1 4573 4620
= 2383 2
= 2382 0
= 2407 4579
= 2379 0
+ 2379 1
spec 3 2379 3739
+ 2379 0
= 4626 4628
refl 4626
law 4630
subst 4629 1 1 4573 4631
= 2379 2
= 2378 0
= 2405 4579
= 2375 0
+ 2375 1
spec 3 2375 3739
+ 2375 0
= 4637 4639
refl 4637
law 4641
subst 4640 1 1 4573 4642
= 2375 2
= 2374 0
= 2403 4579
= 2295 0
+ 2295 1
spec 3 2295 3739
+ 2295 0
= 4648 4650
refl 4648
law 4652
subst 4651 1 1 4573 4653
= 2295 2
= 2294 0
= 2401 4579
= 2285 0
+ 2285 1
spec 3 2285 3739
+ 2285 0
= 4659 4661
refl 4659
law 4663
subst 4662 1 1 4573 4664
= 2285 2
= 2284 0
* 2285 57
spec 59 2285 3739
= 4668 4579
refl 57
law 4671
refl 4668
law 4673
subst 4670 57 57 4672 4674
= 2284 58
refl 2284
law 4677
subst 4676 411 2285 3739 4678
subst 4667 4668 4668 4675 4679
subst 4667 4668 2285 4669 4680
refl 2285
law 4682
subst 4666 2284 2285 4681 4683
subst 4658 4659 4659 4665 4684
subst 4658 4659 2285 4660 4685
refl 2401
law 4687
subst 4657 2285 2285 4686 4688
* 0 2285
= 2294 4690
refl 2294
law 4692
subst 4691 411 2285 3739 4693
subst 4656 2401 2401 4689 4694
subst 4656 2401 2295 3739 4695
refl 2295
law 4697
subst 4655 2294 2295 4696 4698
subst 4647 4648 4648 4654 4699
subst 4647 4648 2295 4649 4700
refl 2403
law 4702
subst 4646 2295 2295 4701 4703
* 0 2295
= 2374 4705
refl 2374
law 4707
subst 4706 411 2285 3739 4708
subst 4645 2403 2403 4704 4709
subst 4645 2403 2375 3739 4710
refl 2375
law 4712
subst 4644 2374 2375 4711 4713
subst 4636 4637 4637 4643 4714
subst 4636 4637 2375 4638 4715
refl 2405
law 4717
subst 4635 2375 2375 4716 4718
* 0 2375
= 2378 4720
refl 2378
law 4722
subst 4721 411 2285 3739 4723
subst 4634 2405 2405 4719 4724
subst 4634 2405 2379 3739 4725
refl 2379
law 4727
subst 4633 2378 2379 4726 4728
subst 4625 4626 4626 4632 4729
subst 4625 4626 2379 4627 4730
refl 2407
law 4732
subst 4624 2379 2379 4731 4733
* 0 2379
= 2382 4735
refl 2382
law 4737
subst 4736 411 2285 3739 4738
subst 4623 2407 2407 4734 4739
subst 4623 2407 2383 3739 4740
refl 2383
law 4742
subst 4622 2382 2383 4741 4743
subst 4614 4615 4615 4621 4744
subst 4614 4615 2383 4616 4745
refl 2409
law 4747
subst 4613 2383 2383 4746 4748
* 0 2383
= 2386 4750
refl 2386
law 4752
subst 4751 411 2285 3739 4753
subst 4612 2409 2409 4749 4754
subst 4612 2409 2387 3739 4755
refl 2387
law 4757
subst 4611 2386 2387 4756 4758
subst 4603 4604 4604 4610 4759
subst 4603 4604 2387 4605 4760
refl 2411
law 4762
subst 4602 2387 2387 4761 4763
* 0 2387
= 2390 4765
refl 2390
law 4767
subst 4766 411 2285 3739 4768
subst 4601 2411 2411 4764 4769
subst 4601 2411 2391 3739 4770
refl 2391
law 4772
subst 4600 2390 2391 4771 4773
subst 4592 4593 4593 4599 4774
subst 4592 4593 2391 4594 4775
refl 2413
law 4777
subst 4591 2391 2391 4776 4778
* 0 2391
= 2394 4780
refl 2394
law 4782
subst 4781 411 2285 3739 4783
subst 4590 2413 2413 4779 4784
subst 4590 2413 2395 3739 4785
refl 2395
law 4787
subst 4589 2394 2395 4786 4788
subst 4581 4582 4582 4588 4789
subst 4581 4582 2395 4583 4790
refl 2415
law 4792
subst 4580 2395 2395 4791 4793
* 0 2395
= 2398 4795
refl 2398
law 4797
subst 4796 411 2285 3739 4798
subst 4578 2415 2415 4794 4799
subst 4578 2415 2399 3739 4800
refl 2399
law 4802
subst 4577 2398 2399 4801 4803
subst 4568 4569 4569 4576 4804
subst 4568 4569 2399 4570 4805
subst 4567 2399 2399 4806 4803
= 2397 4650
= 2371 0
+ 2371 1
spec 3 2371 3739
+ 2371 0
= 4810 4812
refl 4810
law 4814
subst 4813 1 1 4573 4815
= 2371 2
= 2370 0
= 2369 4579
= 2365 0
+ 2365 1
spec 3 2365 3739
+ 2365 0
= 4821 4823
refl 4821
law 4825
subst 4824 1 1 4573 4826
= 2365 2
= 2364 0
= 2367 4579
= 2359 0
+ 2354 0
= 2358 4832
refl 2358
law 4834
subst 4833 57 57 4672 4835
= 2359 2261
= 2353 0
= 2356 4579
= 2348 0
+ 2343 0
= 2347 4841
refl 2347
law 4843
subst 4842 57 57 4672 4844
= 2348 2261
= 2342 0
= 2345 4579
= 2337 0
+ 2332 0
= 2336 4850
refl 2336
law 4852
subst 4851 57 57 4672 4853
= 2337 2261
= 2331 0
= 2334 4579
= 2326 0
+ 2321 0
= 2325 4859
refl 2325
law 4861
subst 4860 57 57 4672 4862
= 2326 2261
= 2320 0
= 2323 4579
= 2315 0
+ 2310 0
= 2314 4868
refl 2314
law 4870
subst 4869 57 57 4672 4871
= 2315 2261
= 2309 0
= 2312 4579
= 2289 0
= 2288 4661
refl 2288
law 4878
subst 4877 57 57 4672 4879
= 2289 2261
refl 2289
law 4882
subst 4881 2284 2285 4681 4883
subst 4876 2288 2288 4880 4884
subst 4876 2288 2289 3739 4885
refl 2312
law 4887
subst 4875 2289 2289 4886 4888
* 0 2289
= 2309 4890
refl 2309
law 4892
subst 4891 411 2285 3739 4893
subst 4874 2312 2312 4889 4894
subst 4874 2312 2310 3739 4895
refl 2315
law 4897
subst 4873 2309 2310 4896 4898
subst 4867 2314 2314 4872 4899
subst 4867 2314 2315 3739 4900
refl 2323
law 4902
subst 4866 2315 2315 4901 4903
* 0 2315
= 2320 4905
refl 2320
law 4907
subst 4906 411 2285 3739 4908
subst 4865 2323 2323 4904 4909
subst 4865 2323 2321 3739 4910
refl 2326
law 4912
subst 4864 2320 2321 4911 4913
subst 4858 2325 2325 4863 4914
subst 4858 2325 2326 3739 4915
refl 2334
law 4917
subst 4857 2326 2326 4916 4918
* 0 2326
= 2331 4920
refl 2331
law 4922
subst 4921 411 2285 3739 4923
subst 4856 2334 2334 4919 4924
subst 4856 2334 2332 3739 4925
refl 2337
law 4927
subst 4855 2331 2332 4926 4928
subst 4849 2336 2336 4854 4929
subst 4849 2336 2337 3739 4930
refl 2345
law 4932
subst 4848 2337 2337 4931 4933
* 0 2337
= 2342 4935
refl 2342
law 4937
subst 4936 411 2285 3739 4938
subst 4847 2345 2345 4934 4939
subst 4847 2345 2343 3739 4940
refl 2348
law 4942
subst 4846 2342 2343 4941 4943
subst 4840 2347 2347 4845 4944
subst 4840 2347 2348 3739 4945
refl 2356
law 4947
subst 4839 2348 2348 4946 4948
* 0 2348
= 2353 4950
refl 2353
law 4952
subst 4951 411 2285 3739 4953
subst 4838 2356 2356 4949 4954
subst 4838 2356 2354 3739 4955
refl 2359
law 4957
subst 4837 2353 2354 4956 4958
subst 4831 2358 2358 4836 4959
subst 4831 2358 2359 3739 4960
refl 2367
law 4962
subst 4830 2359 2359 4961 4963
* 0 2359
= 2364 4965
refl 2364
law 4967
subst 4966 411 2285 3739 4968
subst 4829 2367 2367 4964 4969
subst 4829 2367 2365 3739 4970
refl 2365
law 4972
subst 4828 2364 2365 4971 4973
subst 4820 4821 4821 4827 4974
subst 4820 4821 2365 4822 4975
refl 2369
law 4977
subst 4819 2365 2365 4976 4978
* 0 2365
= 2370 4980
refl 2370
law 4982
subst 4981 411 2285 3739 4983
subst 4818 2369 2369 4979 4984
subst 4818 2369 2371 3739 4985
refl 2371
law 4987
subst 4817 2370 2371 4986 4988
subst 4809 4810 4810 4816 4989
subst 4809 4810 2371 4811 4990
refl 2397
law 4992
subst 4808 2371 2371 4991 4993
+ 0 2371
= 4563 4995
refl 4563
law 4997
subst 4996 2297 2295 3739 4998
subst 4566 2397 2397 4994 4999
subst 4566 2397 2399 3739 5000
subst 4566 2399 2399 4807 5001
mp 4564 4565 5002
intro 5003
mp 4546 4562 5004
mp 4542 5005 3739
mp 4140 4538 5006
mp 3997 5007 3739
mp 4135 5008 3739
mp 4011 4034 5009
* 512 118
* 5011 20
+ 5012 0
= 5013 8
imp 5014 95
all 5015
imp 5016 95
= 4003 5012
imp 5018 95
all 5019
imp 5020 95
* 473 133
* 5022 118
= 4017 5023
imp 5024 95
all 5025
imp 5026 95
+ 5023 0
= 5028 8
imp 5029 95
all 5030
imp 5031 95
imp 5032 4021
imp 5027 5033
* 502 549
+ 5035 0
= 5036 20
imp 5037 95
all 5038
imp 5039 95
= 5036 8
imp 5041 95
all 5042
imp 5043 95
imp 114 5044
imp 5040 5045
all 5046
* 549 20
* 5048 8
spec 131 4031 3739
spec 5047 5049 5050
spec 5034 0 5051
= 4003 4002
imp 5053 95
all 5054
imp 5055 95
= 4017 4012
imp 5057 95
all 5058
imp 5059 95
imp 4021 4021
imp 5060 5061
spec 5047 4031 5050
spec 5062 5049 5063
= 4031 4031
= 4002 0
imp 5066 4021
spec 116 4031 3739
spec 5067 4031 5068
refl 4031
law 5070
mp 5065 5069 5071
mp 5056 5064 5072
* 512 374
+ 5074 0
= 5075 5012
imp 5076 95
all 5077
imp 5078 95
= 4003 5074
imp 5080 95
all 5081
imp 5082 95
* 473 2459
= 4017 5084
imp 5085 95
all 5086
imp 5087 95
+ 5084 0
= 5089 8
imp 5090 95
all 5091
imp 5092 95
imp 5093 4021
imp 5088 5094
* 549 75
spec 5047 5096 5050
spec 5095 5049 5097
= 134 374
imp 5099 95
all 5100
imp 5101 95
= 4040 512
imp 5103 95
all 5104
imp 5105 95
= 4166 473
imp 5107 95
all 5108
imp 5109 95
= 2557 8
imp 5111 95
all 5112
imp 5113 95
= 4017 4269
imp 5115 95
all 5116
imp 5117 95
imp 5114 5118
imp 5110 5119
= 4315 502
imp 5121 95
all 5122
imp 5123 95
* 502 20
+ 5125 0
= 5126 4416
imp 5127 95
all 5128
imp 5129 95
imp 114 5130
imp 5124 5131
all 5132
+ 428 0
= 5134 118
imp 5135 95
all 5136
imp 5137 95
* 428 20
+ 5139 0
= 5140 154
imp 5141 95
all 5142
imp 5143 95
imp 114 5144
imp 5138 5145
all 5146
all 5147
spec 163 549 3739
spec 5148 549 5149
spec 5133 118 5150
spec 5120 75 5151
spec 98 549 3739
mp 5106 5152 5153
imp 506 3479
all 5155
all 5156
imp 5157 529
imp 5158 95
imp 5159 95
imp 427 5160
imp 5161 95
imp 5162 95
all 5163
imp 5164 95
imp 5165 95
all 5166
imp 5167 95
* 8 3045
s 5169
+ 5170 0
= 5171 453
imp 5172 95
all 5173
imp 5174 95
+ 458 5169
= 133 5176
imp 5177 95
all 5178
imp 5179 95
imp 5180 95
imp 5175 5181
imp 5182 95
imp 447 5183
imp 432 5184
all 5185
all 5186
imp 5187 490
imp 5188 95
imp 5189 95
imp 427 5190
imp 5191 95
imp 5192 95
all 5193
imp 5194 95
imp 5195 95
all 5196
imp 5197 95
imp 2865 1225
* 2291 409
+ 5200 0
= 5201 2900
imp 5202 95
imp 2874 5203
imp 5204 95
imp 5205 95
all 5206
imp 5207 95
imp 2870 5208
imp 5209 95
imp 5199 5210
imp 5211 95
* 549 549
+ 5213 0
= 5214 2900
imp 5215 95
all 5216
imp 5217 95
* 550 550
= 3513 5219
imp 5220 95
all 5221
imp 5222 95
imp 5223 95
imp 5218 5224
imp 5225 95
+ 474 0
= 5227 8
imp 5228 95
all 5229
imp 5230 95
= 4160 8
imp 5232 95
all 5233
imp 5234 95
imp 5231 5235
imp 2850 5236
all 5237
= 2836 512
imp 5239 95
all 5240
imp 5241 95
= 2836 473
imp 5243 95
all 5244
imp 5245 95
= 3198 8
imp 5247 95
all 5248
imp 5249 95
= 4309 8
imp 5251 95
all 5252
imp 5253 95
imp 5250 5254
imp 2850 5255
all 5256
* 512 512
+ 5258 0
= 5259 3836
imp 5260 95
all 5261
imp 5262 95
* 513 513
= 4160 5264
imp 5265 95
all 5266
imp 5267 95
imp 5268 95
imp 5263 5269
imp 5270 95
= 409 1
imp 2865 5272
* 2291 549
+ 5274 0
= 5275 3836
imp 5276 95
imp 2874 5277
imp 5278 95
imp 5279 95
all 5280
imp 5281 95
imp 2870 5282
imp 5283 95
imp 5273 5284
imp 5285 95
imp 4164 1225
imp 4244 1313
imp 5288 95
imp 5289 95
imp 4209 5290
imp 5291 95
imp 5292 95
imp 4172 5293
imp 5294 95
imp 5295 95
all 5296
imp 5297 95
imp 5298 95
all 5299
imp 5300 95
imp 5301 95
all 5302
imp 5303 95
imp 5304 95
all 5305
imp 5306 95
imp 4170 5307
imp 5308 95
imp 5287 5309
imp 5310 95
* 8 2902
s 5312
+ 5313 0
= 5314 453
imp 5315 95
all 5316
imp 5317 95
+ 458 5312
= 133 5319
imp 5320 95
all 5321
imp 5322 95
imp 5323 95
imp 5318 5324
imp 5325 95
imp 447 5326
imp 1162 5327
all 5328
all 5329
+ 550 0
= 5331 1168
imp 5332 95
all 5333
imp 5334 95
+ 1173 549
= 20 5336
imp 5337 95
all 5338
imp 5339 95
imp 5340 95
imp 5335 5341
imp 5342 95
imp 5343 95
imp 5330 5344
imp 5345 95
imp 5346 95
imp 427 5347
imp 5348 95
imp 5349 95
all 5350
imp 5351 95
imp 5352 95
all 5353
imp 5354 95
imp 432 3479
all 5356
all 5357
= 548 476
imp 5359 95
all 5360
imp 5361 95
+ 481 118
= 20 5363
imp 5364 95
all 5365
imp 5366 95
imp 5367 95
imp 5362 5368
imp 5369 95
imp 5370 95
imp 5358 5371
imp 5372 95
imp 5373 95
imp 427 5374
imp 5375 95
imp 5376 95
all 5377
imp 5378 95
imp 5379 95
all 5380
imp 5381 95
= 2557 2469
imp 5383 95
all 5384
imp 5385 95
imp 5382 5386
imp 5355 5387
imp 5311 5388
imp 5286 5389
imp 5271 5390
imp 5257 5391
imp 5246 5392
imp 3503 5393
imp 3404 5394
imp 3038 5395
imp 2835 5396
= 2836 502
imp 5398 95
all 5399
imp 5400 95
+ 1629 0
= 5402 8
imp 5403 95
all 5404
imp 5405 95
+ 2911 0
= 5407 8
imp 5408 95
all 5409
imp 5410 95
imp 5406 5411
imp 2850 5412
all 5413
* 473 473
+ 5415 0
= 5416 3562
imp 5417 95
all 5418
imp 5419 95
* 474 474
= 4309 5421
imp 5422 95
all 5423
imp 5424 95
imp 5425 95
imp 5420 5426
imp 5427 95
= 549 1
imp 2865 5429
* 2291 512
+ 5431 0
= 5432 3562
imp 5433 95
imp 2874 5434
imp 5435 95
imp 5436 95
all 5437
imp 5438 95
imp 2870 5439
imp 5440 95
imp 5430 5441
imp 5442 95
imp 4313 5272
* 65 502
= 5445 20
imp 5446 95
imp 577 5447
imp 5448 95
imp 5449 95
imp 4391 5450
imp 5451 95
imp 5452 95
imp 4356 5453
imp 5454 95
imp 5455 95
imp 4321 5456
imp 5457 95
imp 5458 95
all 5459
imp 5460 95
imp 5461 95
all 5462
imp 5463 95
imp 5464 95
all 5465
imp 5466 95
imp 5467 95
all 5468
imp 5469 95
imp 4319 5470
imp 5471 95
imp 5444 5472
imp 5473 95
* 8 3838
s 5475
+ 5476 0
= 5477 453
imp 5478 95
all 5479
imp 5480 95
+ 458 5475
= 133 5482
imp 5483 95
all 5484
imp 5485 95
imp 5486 95
imp 5481 5487
imp 5488 95
imp 447 5489
imp 1625 5490
all 5491
all 5492
imp 5493 1645
imp 5494 95
imp 5495 95
imp 427 5496
imp 5497 95
imp 5498 95
all 5499
imp 5500 95
imp 5501 95
all 5502
imp 5503 95
= 1227 75
imp 5505 95
all 5506
imp 5507 95
imp 3997 5508
imp 5504 5509
imp 5474 5510
imp 5443 5511
imp 5428 5512
imp 5414 5513
imp 5401 5514
imp 3503 5515
imp 3404 5516
imp 3038 5517
imp 2835 5518
all 5519
= 2836 428
imp 5521 95
all 5522
imp 5523 95
+ 1594 0
= 5525 8
imp 5526 95
all 5527
imp 5528 95
= 3051 8
imp 5530 95
all 5531
imp 5532 95
imp 5529 5533
imp 2850 5534
all 5535
* 502 502
+ 5537 0
= 5538 2910
imp 5539 95
all 5540
imp 5541 95
* 1166 1166
= 5407 5543
imp 5544 95
all 5545
imp 5546 95
imp 5547 95
imp 5542 5548
imp 5549 95
imp 2865 3064
* 2291 473
+ 5552 0
= 5553 2910
imp 5554 95
imp 2874 5555
imp 5556 95
imp 5557 95
all 5558
imp 5559 95
imp 2870 5560
imp 5561 95
imp 5551 5562
imp 5563 95
= 5407 428
imp 5565 95
all 5566
imp 5567 95
imp 5568 363
= 5134 2910
imp 5570 95
all 5571
imp 5572 95
+ 1242 118
= 5574 3838
v n18
* 411 5576
= 175 5577
imp 5578 95
all 5579
imp 5580 95
imp 5581 467
all 5582
all 5583
s 4174
* 5585 8
s 5586
= 472 5587
imp 5588 95
all 5589
imp 5590 95
* 0 5587
+ 5592 409
= 20 5593
imp 5594 95
all 5595
imp 5596 95
imp 5597 95
imp 5591 5598
imp 5599 95
imp 5600 95
imp 5584 5601
imp 5602 95
imp 5603 95
imp 427 5604
imp 5605 95
imp 5606 95
all 5607
imp 5608 95
imp 5609 95
all 5610
imp 5611 95
= 175 5576
imp 5613 95
all 5614
imp 5615 95
imp 5616 467
all 5617
all 5618
s 4173
* 5620 8
s 5621
= 511 5622
imp 5623 95
all 5624
imp 5625 95
* 0 5622
+ 5627 133
= 20 5628
imp 5629 95
all 5630
imp 5631 95
imp 5632 95
imp 5626 5633
imp 5634 95
imp 5635 95
imp 5619 5636
imp 5637 95
imp 5638 95
imp 427 5639
imp 5640 95
imp 5641 95
all 5642
imp 5643 95
imp 5644 95
all 5645
imp 5646 95
imp 5647 3604
imp 5648 95
imp 5649 95
imp 5612 5650
imp 5651 95
imp 5652 95
imp 5575 5653
imp 5654 95
imp 5655 95
all 5656
imp 5657 95
imp 5658 95
all 5659
imp 5660 95
imp 5661 95
all 5662
imp 5663 95
imp 5664 95
all 5665
imp 5666 95
imp 5573 5667
imp 5668 95
imp 5569 5669
imp 5670 95
* 8 3072
s 5672
+ 5673 0
= 5674 453
imp 5675 95
all 5676
imp 5677 95
+ 458 5672
= 133 5679
imp 5680 95
all 5681
imp 5682 95
imp 5683 95
imp 5678 5684
imp 5685 95
imp 447 5686
imp 1590 5687
all 5688
all 5689
imp 5690 4296
imp 5691 95
imp 5692 95
imp 427 5693
imp 5694 95
imp 5695 95
all 5696
imp 5697 95
imp 5698 95
all 5699
imp 5700 95
= 548 1631
imp 5702 95
all 5703
imp 5704 95
+ 1636 118
= 20 5706
imp 5707 95
all 5708
imp 5709 95
imp 5710 95
imp 5705 5711
imp 5712 95
imp 5713 95
imp 4147 5714
imp 5715 95
imp 5716 95
imp 427 5717
imp 5718 95
imp 5719 95
all 5720
imp 5721 95
imp 5722 95
all 5723
imp 5724 95
imp 5725 3676
imp 5701 5726
imp 5671 5727
imp 5564 5728
imp 5550 5729
imp 5536 5730
imp 5524 5731
imp 3503 5732
imp 3404 5733
imp 3038 5734
imp 2835 5735
all 5736
all 5737
= 2836 1158
imp 5739 95
all 5740
imp 5741 95
+ 1280 0
= 5743 8
imp 5744 95
all 5745
imp 5746 95
+ 3571 0
= 5748 8
imp 5749 95
all 5750
imp 5751 95
imp 5747 5752
imp 2850 5753
all 5754
= 3541 3045
imp 5756 95
imp 2874 5757
imp 5758 95
imp 5759 95
all 5760
imp 5761 95
imp 2870 5762
imp 5763 95
imp 3539 5764
imp 5765 95
imp 3063 363
imp 3147 3604
imp 5768 95
imp 5769 95
imp 3112 5770
imp 5771 95
imp 5772 95
imp 3073 5773
imp 5774 95
imp 5775 95
all 5776
imp 5777 95
imp 5778 95
all 5779
imp 5780 95
imp 5781 95
all 5782
imp 5783 95
imp 5784 95
all 5785
imp 5786 95
imp 3070 5787
imp 5788 95
imp 5767 5789
imp 5790 95
imp 3197 1296
imp 5792 95
imp 5793 95
imp 427 5794
imp 5795 95
imp 5796 95
all 5797
imp 5798 95
imp 5799 95
all 5800
imp 5801 95
imp 5802 3677
imp 5791 5803
imp 5766 5804
imp 3059 5805
imp 5755 5806
imp 5742 5807
imp 3503 5808
imp 3404 5809
imp 3038 5810
imp 2835 5811
all 5812
all 5813
all 5814
= 2836 1279
imp 5816 95
all 5817
imp 5818 95
+ 1243 0
= 5820 8
imp 5821 95
all 5822
imp 5823 95
+ 4054 0
= 5825 8
imp 5826 95
all 5827
imp 5828 95
imp 5824 5829
imp 2850 5830
all 5831
= 3522 2902
imp 5833 95
all 5834
imp 5835 95
= 5748 3530
imp 5837 95
all 5838
imp 5839 95
imp 5840 95
imp 5836 5841
imp 5842 95
= 3541 2902
imp 5844 95
imp 2874 5845
imp 5846 95
imp 5847 95
all 5848
imp 5849 95
imp 2870 5850
imp 5851 95
imp 3539 5852
imp 5853 95
= 5748 1279
imp 5855 95
all 5856
imp 5857 95
imp 5858 363
+ 1279 0
= 5860 2902
imp 5861 95
all 5862
imp 5863 95
+ 1234 118
= 5865 3178
v n20
* 411 5867
= 175 5868
imp 5869 95
all 5870
imp 5871 95
imp 5872 467
all 5873
all 5874
s 5577
* 5876 8
s 5877
= 472 5878
imp 5879 95
all 5880
imp 5881 95
* 0 5878
+ 5883 409
= 20 5884
imp 5885 95
all 5886
imp 5887 95
imp 5888 95
imp 5882 5889
imp 5890 95
imp 5891 95
imp 5875 5892
imp 5893 95
imp 5894 95
imp 427 5895
imp 5896 95
imp 5897 95
all 5898
imp 5899 95
imp 5900 95
all 5901
imp 5902 95
= 175 5867
imp 5904 95
all 5905
imp 5906 95
imp 5907 467
all 5908
all 5909
s 5576
* 5911 8
s 5912
= 511 5913
imp 5914 95
all 5915
imp 5916 95
* 0 5913
+ 5918 133
= 20 5919
imp 5920 95
all 5921
imp 5922 95
imp 5923 95
imp 5917 5924
imp 5925 95
imp 5926 95
imp 5910 5927
imp 5928 95
imp 5929 95
imp 427 5930
imp 5931 95
imp 5932 95
all 5933
imp 5934 95
imp 5935 95
all 5936
imp 5937 95
imp 5938 3604
imp 5939 95
imp 5940 95
imp 5903 5941
imp 5942 95
imp 5943 95
imp 5866 5944
imp 5945 95
imp 5946 95
all 5947
imp 5948 95
imp 5949 95
all 5950
imp 5951 95
imp 5952 95
all 5953
imp 5954 95
imp 5955 95
all 5956
imp 5957 95
imp 5864 5958
imp 5959 95
imp 5859 5960
imp 5961 95
* 8 4174
s 5963
+ 5964 0
= 5965 453
imp 5966 95
all 5967
imp 5968 95
+ 458 5963
= 133 5970
imp 5971 95
all 5972
imp 5973 95
imp 5974 95
imp 5969 5975
imp 5976 95
imp 447 5977
imp 506 5978
all 5979
all 5980
imp 5981 529
imp 5982 95
imp 5983 95
imp 427 5984
imp 5985 95
imp 5986 95
all 5987
imp 5988 95
imp 5989 95
all 5990
imp 5991 95
imp 5992 3677
imp 5962 5993
imp 5854 5994
imp 5843 5995
imp 5832 5996
imp 5819 5997
imp 3503 5998
imp 3404 5999
imp 3038 6000
imp 2835 6001
all 6002
all 6003
all 6004
all 6005
spec 3692 549 3739
spec 6006 409 6007
spec 5815 133 6008
spec 5738 118 6009
spec 5520 20 6010
spec 5397 8 6011
mp 2835 6012 3739
mp 3038 6013 3739
mp 3404 6014 3739
mp 3503 6015 3739
= 2836 2297
imp 6017 95
all 6018
imp 6019 95
= 2836 8
imp 6021 95
all 6022
imp 6023 95
imp 4550 6024
imp 6020 6025
= 2836 20
imp 6027 95
all 6028
imp 6029 95
imp 114 6024
imp 6030 6031
all 6032
spec 131 2291 3739
spec 6033 2297 6034
spec 6026 549 6035
spec 108 2291 3739
mp 6020 6036 6037
mp 4140 6038 5006
mp 5242 6016 6039
mp 5238 6040 3739
mp 5226 6041 3739
mp 5212 6042 3739
mp 4135 6043 3739
mp 5198 6044 3739
mp 5168 6045 3739
mp 5102 5154 6046
mp 5083 5098 6047
= 5096 5049
= 5074 0
imp 6050 5093
spec 116 5096 3739
spec 6051 5049 6052
* 20 549
* 8 6054
= 0 5012
= 5012 0
* 6054 8
* 118 512
* 6059 20
= 6060 0
* 8 549
* 20 6062
* 20 512
* 118 6064
= 6065 0
* 8 20
* 6067 549
* 20 118
* 6069 0
* 20 638
= 6070 6071
* 154 0
* 118 65
= 6073 6074
all 6075
spec 92 8 3739
spec 6076 20 6077
spec 6072 549 6078
* 75 549
* 374 512
* 0 512
= 6081 6082
* 0 118
= 638 6084
spec 72 20 3739
spec 6085 8 6086
refl 6080
law 6088
subst 6083 75 6067 6087 6089
= 0 6081
* 374 0
* 118 76
= 6092 6093
* 2469 0
* 133 65
= 6095 6096
all 6097
spec 92 20 3739
spec 6098 8 6099
spec 6094 549 6100
subst 6091 6080 6063 6101 6089
subst 6066 6080 6068 6090 6102
subst 6066 6068 6055 6079 6103
* 549 8
* 20 6105
* 512 20
* 118 6107
= 6108 638
* 512 0
= 6110 6082
spec 72 549 3739
spec 6111 8 6112
refl 6106
law 6114
subst 6109 6105 6062 6113 6115
* 6059 0
* 118 6110
= 6117 6118
spec 6098 549 6099
spec 6119 8 6120
subst 6061 6106 6063 6116 6121
subst 6061 6063 6055 6104 6122
* 0 20
= 5012 6124
spec 6111 20 6112
refl 5049
law 6127
subst 6125 5048 6054 6126 6128
subst 6057 6058 6055 6123 6129
subst 6056 5049 6055 6130 6128
* 549 6067
* 512 6069
= 6133 0
* 8 5048
* 20 5011
= 6136 76
refl 6135
law 6138
subst 6137 5048 6054 6126 6139
* 6062 20
* 6064 0
* 20 6110
= 6142 6143
spec 6076 549 6077
spec 6144 20 6145
* 6105 20
* 6107 118
= 6148 6084
refl 6147
law 6150
subst 6149 6105 6062 6113 6151
= 0 6148
* 6107 0
* 512 76
= 6154 6155
* 4269 0
* 473 65
= 6157 6158
all 6159
spec 92 549 3739
spec 6160 8 6161
spec 6156 20 6162
subst 6153 6147 6132 6163 6151
subst 6134 6147 6141 6152 6164
subst 6134 6141 6135 6146 6165
subst 6134 6135 6055 6140 6166
= 5074 6110
refl 5096
law 6169
subst 6168 75 6067 6087 6170
subst 6050 6132 6055 6167 6171
subst 6050 6055 5049 6131 6172
mp 6049 6053 6173
mp 5079 6048 6174
mp 5021 5073 6175
mp 5021 5052 6176
= 3740 473
imp 6178 95
all 6179
imp 6180 95
imp 5358 490
imp 6182 95
imp 6183 95
imp 427 6184
imp 6185 95
imp 6186 95
all 6187
imp 6188 95
imp 6189 95
all 6190
imp 6191 95
imp 5725 5032
imp 6192 6193
imp 5355 6194
imp 5286 6195
imp 5271 6196
imp 6181 6197
= 3740 502
imp 6199 95
all 6200
imp 6201 95
= 1220 1631
imp 6203 95
all 6204
imp 6205 95
+ 1636 512
= 20 6207
imp 6208 95
all 6209
imp 6210 95
imp 6211 95
imp 6206 6212
imp 6213 95
imp 6214 95
imp 5493 6215
imp 6216 95
imp 6217 95
imp 427 6218
imp 6219 95
imp 6220 95
all 6221
imp 6222 95
imp 6223 95
all 6224
imp 6225 95
imp 3973 1927
imp 6227 95
imp 6228 95
imp 427 6229
imp 6230 95
imp 6231 95
all 6232
imp 6233 95
imp 6234 95
all 6235
imp 6236 95
= 548 1596
imp 6238 95
all 6239
imp 6240 95
+ 1601 118
= 20 6242
imp 6243 95
all 6244
imp 6245 95
imp 6246 95
imp 6241 6247
imp 6248 95
imp 6249 95
imp 4283 6250
imp 6251 95
imp 6252 95
imp 427 6253
imp 6254 95
imp 6255 95
all 6256
imp 6257 95
imp 6258 95
all 6259
imp 6260 95
* 502 409
* 6262 20
+ 6263 0
= 6264 8
imp 6265 95
all 6266
imp 6267 95
imp 6261 6268
imp 6237 6269
imp 6226 6270
imp 5443 6271
imp 5428 6272
imp 6202 6273
all 6274
= 3740 428
imp 6276 95
all 6277
imp 6278 95
imp 5690 1610
imp 6280 95
imp 6281 95
imp 427 6282
imp 6283 95
imp 6284 95
all 6285
imp 6286 95
imp 6287 95
all 6288
imp 6289 95
imp 1275 3479
all 6291
all 6292
= 548 1282
imp 6294 95
all 6295
imp 6296 95
+ 1287 118
= 20 6298
imp 6299 95
all 6300
imp 6301 95
imp 6302 95
imp 6297 6303
imp 6304 95
imp 6305 95
imp 6293 6306
imp 6307 95
imp 6308 95
imp 427 6309
imp 6310 95
imp 6311 95
all 6312
imp 6313 95
imp 6314 95
all 6315
imp 6316 95
* 428 118
* 6318 20
+ 6319 0
= 6320 8
imp 6321 95
all 6322
imp 6323 95
imp 6317 6324
imp 4158 6325
imp 6290 6326
imp 5564 6327
imp 5550 6328
imp 6279 6329
all 6330
all 6331
= 3740 1158
imp 6333 95
all 6334
imp 6335 95
= 472 1282
imp 6337 95
all 6338
imp 6339 95
+ 1287 409
= 20 6341
imp 6342 95
all 6343
imp 6344 95
imp 6345 95
imp 6340 6346
imp 6347 95
imp 6348 95
imp 3197 6349
imp 6350 95
imp 6351 95
imp 427 6352
imp 6353 95
imp 6354 95
all 6355
imp 6356 95
imp 6357 95
all 6358
imp 6359 95
= 511 552
imp 6361 95
all 6362
imp 6363 95
+ 557 133
= 20 6365
imp 6366 95
all 6367
imp 6368 95
imp 6369 95
imp 6364 6370
imp 6371 95
imp 6372 95
imp 3661 6373
imp 6374 95
imp 6375 95
imp 427 6376
imp 6377 95
imp 6378 95
all 6379
imp 6380 95
imp 6381 95
all 6382
imp 6383 95
imp 1238 3479
all 6385
all 6386
= 548 1245
imp 6388 95
all 6389
imp 6390 95
+ 1250 118
= 20 6392
imp 6393 95
all 6394
imp 6395 95
imp 6396 95
imp 6391 6397
imp 6398 95
imp 6399 95
imp 6387 6400
imp 6401 95
imp 6402 95
imp 427 6403
imp 6404 95
imp 6405 95
all 6406
imp 6407 95
imp 6408 95
all 6409
imp 6410 95
* 1158 118
* 6412 20
+ 6413 0
= 6414 8
imp 6415 95
all 6416
imp 6417 95
imp 6411 6418
imp 6384 6419
imp 6360 6420
imp 5766 6421
imp 3059 6422
imp 6336 6423
all 6424
all 6425
all 6426
= 3740 1279
imp 6428 95
all 6429
imp 6430 95
imp 5981 1370
imp 6432 95
imp 6433 95
imp 427 6434
imp 6435 95
imp 6436 95
all 6437
imp 6438 95
imp 6439 95
all 6440
imp 6441 95
imp 4213 3479
all 6443
all 6444
= 548 4219
imp 6446 95
all 6447
imp 6448 95
+ 4224 118
= 20 6450
imp 6451 95
all 6452
imp 6453 95
imp 6454 95
imp 6449 6455
imp 6456 95
imp 6457 95
imp 6445 6458
imp 6459 95
imp 6460 95
imp 427 6461
imp 6462 95
imp 6463 95
all 6464
imp 6465 95
imp 6466 95
all 6467
imp 6468 95
* 1279 118
* 6470 20
+ 6471 0
= 6472 8
imp 6473 95
all 6474
imp 6475 95
imp 6469 6476
imp 6384 6477
imp 6442 6478
imp 5854 6479
imp 5843 6480
imp 6431 6481
all 6482
all 6483
all 6484
all 6485
= 3740 549
imp 6487 95
all 6488
imp 6489 95
imp 3647 1370
imp 6491 95
imp 6492 95
imp 427 6493
imp 6494 95
imp 6495 95
all 6496
imp 6497 95
imp 6498 95
all 6499
imp 6500 95
* 4031 20
+ 6502 0
= 6503 8
imp 6504 95
all 6505
imp 6506 95
imp 5382 6507
imp 6384 6508
imp 6501 6509
imp 3552 6510
imp 3537 6511
imp 6490 6512
all 6513
all 6514
all 6515
all 6516
all 6517
spec 6518 549 3739
spec 6486 409 6519
spec 6427 133 6520
spec 6332 20 6521
spec 6275 8 6522
spec 6198 0 6523
mp 4542 6524 3739
mp 5226 6525 3739
mp 5212 6526 3739
mp 5198 6527 3739
mp 5168 6528 3739
mp 3997 6529 3739
mp 5017 6177 6530
mp 4007 5010 6531
mp 186 4001 6532
mp 95 3739 6533
intro 6534
gen 6535
mp 3999 4000 6536
intro 6537
dne 6538
mp 95 3739 6539
intro 6540
gen 6541
mp 3951 3970 6542
intro 6543
dne 6544
mp 95 3739 6545
intro 6546
gen 6547
mp 3930 3949 6548
intro 6549
dne 6550
mp 95 3739 6551
intro 6552
gen 6553
mp 3826 3898 6554
intro 6555
dne 6556
mp 95 3739 6557
intro 6558
gen 6559
mp 3783 3799 6560
intro 6561
dne 6562
mp 95 3739 6563
intro 6564
gen 6565
mp 3766 3767 6566
intro 6567
dne 6568
intro 6569
spec 242 0 3739
spec 241 2299 6571
= 11 2264
imp 6573 95
all 6574
imp 6575 95
imp 6576 95
imp 4027 6577
imp 6578 95
imp 6579 95
imp 2850 6580
imp 6581 95
imp 6582 95
all 6583
imp 6584 95
spec 6583 0 3739
mp 2850 3739 3739
mp 192 3739 3739
mp 3729 6588 3739
intro 6589
mp 3732 6587 6590
intro 6591
mp 3735 6586 6592
intro 6593
mp 6585 3739 6594
intro 6595
mp 3730 6572 6596
intro 6597
intro 6598
gen 6599
mp 3753 6570 6600
intro 6601
dne 6602
intro 6603
spec 246 0 3739
spec 245 2399 6605
mp 3725 6606 3739
mp 3744 6604 6607
mp 3738 3739 6608
intro 6609
= 10 3710
imp 6611 95
all 6612
imp 6613 95
imp 6614 3738
imp 319 6615
spec 6616 0 3739
= 1 0
imp 6618 95
imp 6619 319
imp 103 6620
spec 216 1 3739
spec 6621 0 6622
spec 103 0 3739
mp 103 6623 6624
subst 197 1 0 3739 4573
mp 197 3739 6626
intro 6627
mp 6619 6625 6628
mp 319 6617 6629
= 3740 3710
imp 6631 95
all 6632
imp 6633 95
= 175 2399
imp 6635 95
all 6636
imp 6637 95
imp 3744 192
imp 6638 6639
spec 4030 2399 4032
spec 6640 3710 6641
mp 3724 6642 3739
spec 6632 3695 3739
= 3708 0
= 0 3710
= 3710 0
+ 3717 0
= 3719 6648
refl 3719
law 6650
subst 6649 57 57 4672 6651
= 3710 2261
= 3709 0
= 3716 4579
= 3706 0
+ 3706 1
spec 3 3706 3739
+ 3706 0
= 6657 6659
refl 6657
law 6661
subst 6660 1 1 4573 6662
= 3706 2
= 3705 0
= 3714 4579
= 3702 0
+ 3702 1
spec 3 3702 3739
+ 3702 0
= 6668 6670
refl 6668
law 6672
subst 6671 1 1 4573 6673
= 3702 2
= 3701 0
= 3712 4579
= 3698 0
= 3697 4606
refl 3697
law 6680
subst 6679 57 57 4672 6681
= 3698 2261
refl 3698
law 6684
subst 6683 2386 2387 4756 6685
subst 6678 3697 3697 6682 6686
subst 6678 3697 3698 3739 6687
refl 3712
law 6689
subst 6677 3698 3698 6688 6690
* 0 3698
= 3701 6692
refl 3701
law 6694
subst 6693 411 2285 3739 6695
subst 6676 3712 3712 6691 6696
subst 6676 3712 3702 3739 6697
refl 3702
law 6699
subst 6675 3701 3702 6698 6700
subst 6667 6668 6668 6674 6701
subst 6667 6668 3702 6669 6702
refl 3714
law 6704
subst 6666 3702 3702 6703 6705
* 0 3702
= 3705 6707
refl 3705
law 6709
subst 6708 411 2285 3739 6710
subst 6665 3714 3714 6706 6711
subst 6665 3714 3706 3739 6712
refl 3706
law 6714
subst 6664 3705 3706 6713 6715
subst 6656 6657 6657 6663 6716
subst 6656 6657 3706 6658 6717
refl 3716
law 6719
subst 6655 3706 3706 6718 6720
* 0 3706
= 3709 6722
refl 3709
law 6724
subst 6723 411 2285 3739 6725
subst 6654 3716 3716 6721 6726
subst 6654 3716 3717 3739 6727
refl 3710
law 6729
subst 6653 3709 3717 6728 6730
subst 6647 3719 3719 6652 6731
subst 6647 3719 3710 3739 6732
subst 6646 3710 3710 6733 6730
= 3708 3740
= 3695 0
= 3694 4639
refl 3694
law 6738
subst 6737 57 57 4672 6739
= 3695 2261
refl 3695
law 6742
subst 6741 2374 2375 4711 6743
subst 6736 3694 3694 6740 6744
subst 6736 3694 3695 3739 6745
refl 3708
law 6747
subst 6735 3695 3695 6746 6748
+ 0 3695
= 3708 6750
subst 6751 2399 2399 4806 6748
subst 6645 3708 3708 6749 6752
subst 6645 3708 3710 3739 6753
subst 6645 3710 3710 6734 6754
mp 3711 6644 6755
intro 6756
mp 6634 6643 6757
mp 6614 6630 6758
mp 3738 3739 6759
intro 6760
mp 3725 6610 6761
intro 6762
dne 6763
intro 6764
gen 6765
intro 6766
intro 6767
intro 6768
intro 6769
intro 6770
intro 6771
intro 6772
intro 6773
= 3719 0
* 411 1
+ 6776 57
+ 3717 6777
= 6778 0
* 411 6657
+ 1 57
+ 6780 6781
= 6782 0
subst 6646 3710 3710 6730 6730
+ 3709 6781
+ 3709 0
= 6785 6786
spec 6 57 3739
refl 6785
law 6789
subst 6787 6781 57 6788 6790
+ 0 6781
= 6782 6792
= 6780 2277
refl 6780
law 6795
subst 6794 6657 3706 6658 6796
refl 6782
law 6798
subst 6793 6780 3709 6797 6799
subst 6783 6785 3710 6791 6800
subst 6783 3710 3710 6784 6801
+ 6776 0
+ 3717 6803
+ 6780 5
= 6804 6805
+ 3709 8
+ 6807 6803
+ 6780 11
= 6808 6809
all 6810
+ 6807 2267
+ 3706 20
* 411 6813
+ 6814 11
= 6812 6815
all 6816
all 6817
spec 2275 3706 3739
spec 6818 1 6819
spec 6811 1 6820
spec 6806 57 6821
subst 6779 6782 3710 6802 6822
= 0 6777
= 6777 0
= 6777 2261
= 6776 0
* 2283 1
mul0 2283
law 6829
= 6776 51
= 0 2283
= 2283 0
+ 57 1
s 6834
= 6835 199
add0 57
law 6837
refl 6835
law 6839
subst 6836 6834 57 6838 6840
addS 57 1
law 6842
subst 6833 6835 411 6841 6843
refl 2283
law 6845
subst 6832 2283 411 6844 6846
refl 6776
law 6848
subst 6831 411 2283 6847 6849
subst 6827 6828 1 6830 6850
refl 6777
law 6852
subst 6826 6776 1 6851 6853
subst 6825 6781 57 6788 6854
subst 6824 6777 57 6855 6853
subst 6649 57 6777 6856 6651
= 3719 2261
refl 3717
law 6859
subst 6858 3717 3717 6860 6651
subst 6775 3719 6778 6857 6861
subst 6775 6778 3710 6823 6862
mp 3720 6774 6863
intro 6864
= 3716 0
* 411 3714
* 2285 1
+ 6867 6868
= 6869 0
= 3717 0
+ 3717 1
spec 3 3717 3739
= 6872 6648
refl 6872
law 6875
subst 6874 1 1 4573 6876
= 3717 2
= 0 3717
spec 3 3709 3739
subst 6879 3717 3709 6880 6860
subst 6878 3709 3717 6881 6860
subst 6871 6872 6872 6877 6882
subst 6871 6872 3717 6873 6883
+ 3709 6868
= 6885 6786
spec 52 2285 3739
refl 6885
law 6888
subst 6886 6868 1 6887 6889
+ 0 6868
= 6869 6891
= 6867 2277
refl 6867
law 6894
subst 6893 3714 3706 3739 6895
refl 6869
law 6897
subst 6892 6867 3709 6896 6898
subst 6870 6885 3717 6890 6899
subst 6870 3717 3717 6884 6900
+ 3705 0
* 2285 6902
+ 6867 4579
= 6903 6904
* 2285 2300
* 2285 8
* 411 6907
+ 6908 4579
= 6906 6909
all 6910
spec 2306 2285 3739
spec 6911 3702 6912
spec 6905 1 6913
subst 6866 6869 3717 6901 6914
subst 6655 3706 3706 6715 6720
subst 6866 3716 3717 6915 6916
mp 3718 6865 6917
intro 6918
= 3714 0
* 411 3712
+ 6921 6868
= 6922 0
= 0 3706
spec 3 3705 3739
subst 6924 3706 3705 6925 6715
subst 6664 3705 3706 6926 6715
subst 6656 6657 6657 6663 6927
subst 6656 6657 3706 6658 6928
+ 3705 6868
= 6930 6902
refl 6930
law 6932
subst 6931 6868 1 6887 6933
= 6922 6891
= 6921 2277
refl 6921
law 6937
subst 6936 3712 3702 3739 6938
refl 6922
law 6940
subst 6935 6921 3705 6939 6941
subst 6923 6930 3706 6934 6942
subst 6923 3706 3706 6929 6943
+ 3701 0
* 2285 6945
+ 6921 4579
= 6946 6947
spec 6911 3698 6912
spec 6948 1 6949
subst 6920 6922 3706 6944 6950
subst 6666 3702 3702 6700 6705
subst 6920 3714 3706 6951 6952
mp 3715 6919 6953
intro 6954
= 3712 0
* 411 2409
+ 6957 4668
= 6958 0
+ 2390 2285
= 6960 0
= 3700 4595
refl 3700
law 6963
subst 6962 2285 2285 4683 6964
+ 0 2285
= 6960 6966
= 0 2391
spec 3 2390 3739
subst 6968 2391 2390 6969 4773
refl 6960
law 6971
subst 6967 2390 2391 6970 6972
subst 6961 3700 3700 6965 6973
subst 6961 3700 3702 3739 6974
+ 2390 4668
+ 2390 0
= 6976 6977
refl 6976
law 6979
subst 6978 4668 2285 4669 6980
+ 0 4668
= 6958 6982
= 6957 2277
refl 6957
law 6985
subst 6984 2409 2387 3739 6986
refl 6958
law 6988
subst 6983 6957 2390 6987 6989
subst 6959 6976 6960 6981 6990
subst 6959 6960 3702 6975 6991
+ 2386 0
* 2285 6993
+ 6957 4579
= 6994 6995
spec 6911 2383 6912
spec 6996 57 6997
subst 6956 6958 3702 6992 6998
subst 6677 3698 3698 6685 6690
subst 6956 3712 3702 6999 7000
mp 3713 6955 7001
intro 7002
* 411 3704
+ 7004 6781
= 7005 0
= 7005 6792
= 7004 2277
refl 7004
law 7009
subst 7008 3704 3706 3739 7010
refl 7005
law 7012
subst 7007 7004 3709 7011 7013
subst 7006 6785 3710 6791 7014
subst 7006 3710 3710 6784 7015
+ 2374 0
+ 2399 7017
+ 7004 5
= 7018 7019
+ 2398 8
+ 7021 7017
+ 7004 11
= 7022 7023
all 7024
+ 7021 2267
+ 2395 20
* 411 7027
+ 7028 11
= 7026 7029
all 7030
all 7031
spec 2275 2395 3739
spec 7032 2295 7033
spec 7025 1 7034
spec 7020 57 7035
subst 6645 7005 3710 7016 7036
subst 6735 3695 3695 6743 6748
subst 6751 2399 2399 4803 6748
subst 6645 3708 3708 7038 7039
subst 6645 3708 3710 7037 7040
mp 3711 7003 7041
intro 7042
= 3704 0
* 411 3700
+ 1 1
+ 7045 7046
= 7047 0
subst 6924 3706 3706 6715 6715
+ 3705 7046
= 7050 6902
add0 1
law 7052
refl 7050
law 7054
subst 7051 7046 1 7053 7055
+ 0 7046
= 7047 7057
= 7045 2277
refl 7045
law 7060
subst 7059 3700 3702 3739 7061
refl 7047
law 7063
subst 7058 7045 3705 7062 7064
subst 7048 7050 3706 7056 7065
subst 7048 3706 3706 7049 7066
+ 2294 0
+ 2395 7068
+ 7045 5
= 7069 7070
+ 2394 8
+ 7072 7068
+ 7045 11
= 7073 7074
all 7075
+ 7072 2267
+ 2391 20
* 411 7078
+ 7079 11
= 7077 7080
all 7081
all 7082
spec 2275 2391 3739
spec 7083 2285 7084
spec 7076 1 7085
spec 7071 1 7086
subst 7044 7047 3706 7067 7087
= 3704 4584
refl 3704
law 7090
subst 7089 2295 2295 4698 7091
+ 0 2295
= 3704 7093
subst 7094 2395 2395 4788 7091
subst 7044 3704 3704 7092 7095
subst 7044 3704 3706 7088 7096
mp 3707 7043 7097
intro 7098
= 3700 0
* 411 3697
+ 7101 7046
= 7102 0
= 0 3702
subst 7104 3702 3702 6700 6700
+ 3701 7046
= 7106 6945
refl 7106
law 7108
subst 7107 7046 1 7053 7109
= 7102 7057
= 7101 2277
refl 7101
law 7113
subst 7112 3697 3698 3739 7114
refl 7102
law 7116
subst 7111 7101 3701 7115 7117
subst 7103 7106 3702 7110 7118
subst 7103 3702 3702 7105 7119
+ 2284 0
+ 2391 7121
+ 7101 5
= 7122 7123
+ 2390 8
+ 7125 7121
+ 7101 11
= 7126 7127
all 7128
+ 7125 2267
+ 2387 20
* 411 7131
+ 7132 11
= 7130 7133
all 7134
all 7135
spec 2275 2387 3739
spec 7136 57 7137
spec 7129 1 7138
spec 7124 1 7139
subst 7100 7102 3702 7120 7140
= 3700 6966
subst 7142 2391 2391 4773 6964
subst 7100 3700 3700 6965 7143
subst 7100 3700 3702 7141 7144
mp 3703 7099 7145
intro 7146
= 3697 0
+ 2387 6777
= 7149 0
* 411 4615
+ 7151 6781
= 7152 0
= 0 3698
subst 7154 3698 3698 6685 6685
+ 2386 6781
= 7156 6993
refl 7156
law 7158
subst 7157 6781 57 6788 7159
= 7152 6792
= 7151 2277
refl 7151
law 7163
subst 7162 4615 2383 4616 7164
refl 7152
law 7166
subst 7161 7151 2386 7165 7167
subst 7153 7156 3698 7160 7168
subst 7153 3698 3698 7155 7169
+ 2387 6803
+ 7151 5
= 7171 7172
+ 2386 8
+ 7174 6803
+ 7151 11
= 7175 7176
all 7177
+ 7174 2267
+ 2383 20
* 411 7180
+ 7181 11
= 7179 7182
all 7183
all 7184
spec 2275 2383 3739
spec 7185 1 7186
spec 7178 1 7187
spec 7173 57 7188
subst 7150 7152 3698 7170 7189
subst 6679 57 6777 6856 6681
= 3697 2261
subst 7192 2387 2387 4758 6681
subst 7148 3697 7149 7191 7193
subst 7148 7149 3698 7190 7194
mp 3699 7147 7195
intro 7196
= 3694 0
+ 2375 6777
= 7199 0
* 411 4648
+ 7201 6781
= 7202 0
= 0 3695
subst 7204 3695 3695 6743 6743
+ 2374 6781
= 7206 7017
refl 7206
law 7208
subst 7207 6781 57 6788 7209
= 7202 6792
= 7201 2277
refl 7201
law 7213
subst 7212 4648 2295 4649 7214
refl 7202
law 7216
subst 7211 7201 2374 7215 7217
subst 7203 7206 3695 7210 7218
subst 7203 3695 3695 7205 7219
+ 2375 6803
+ 7201 5
= 7221 7222
+ 2374 8
+ 7224 6803
+ 7201 11
= 7225 7226
all 7227
+ 7224 2267
+ 2295 20
* 411 7230
+ 7231 11
= 7229 7232
all 7233
all 7234
spec 2275 2295 3739
spec 7235 1 7236
spec 7228 1 7237
spec 7223 57 7238
subst 7200 7202 3695 7220 7239
subst 6737 57 6777 6856 6739
= 3694 2261
subst 7242 2375 2375 4713 6739
subst 7198 3694 7199 7241 7243
subst 7198 7199 3695 7240 7244
mp 3696 7197 7245
intro 7246
s 513
* 7248 8
s 7249
= 548 7250
imp 7251 95
all 7252
imp 7253 95
* 0 7250
+ 7255 118
= 20 7256
imp 7257 95
all 7258
imp 7259 95
imp 7260 95
imp 7254 7261
imp 7262 95
= 175 1166
imp 7264 95
all 7265
imp 7266 95
= 428 1
imp 7268 363
= 70 1158
imp 7270 95
imp 2594 7271
imp 7272 95
imp 7273 95
all 7274
imp 7275 95
imp 7268 95
imp 7277 2612
imp 2605 7278
imp 7279 95
imp 7276 7280
imp 7281 95
imp 7282 95
imp 7269 7283
imp 7284 95
imp 7285 95
imp 2562 7286
imp 7287 95
imp 7288 95
all 7289
imp 7290 95
imp 2556 7291
imp 7292 2630
imp 7293 95
imp 7294 2683
imp 7295 95
imp 7296 95
all 7297
imp 7298 95
imp 7299 95
all 7300
imp 7301 95
imp 447 7302
imp 7267 7303
all 7304
all 7305
imp 7306 95
imp 7263 7307
imp 7308 95
imp 7309 95
imp 427 7310
imp 7311 95
imp 7312 95
all 7313
imp 7314 95
imp 7315 95
all 7316
imp 7317 95
imp 7318 95
all 7319
= 1158 1
imp 7321 363
= 70 1279
imp 7323 95
imp 2594 7324
imp 7325 95
imp 7326 95
all 7327
imp 7328 95
imp 7321 95
imp 7330 2612
imp 2605 7331
imp 7332 95
imp 7329 7333
imp 7334 95
imp 7335 95
imp 7322 7336
imp 7337 95
imp 7338 95
imp 2562 7339
imp 7340 95
imp 7341 95
all 7342
imp 7343 95
imp 2556 7344
imp 7345 2630
imp 7346 95
imp 7347 2683
imp 7348 95
imp 7349 95
all 7350
imp 7351 95
imp 7352 95
all 7353
imp 7354 95
imp 447 7355
imp 1023 7356
all 7357
all 7358
imp 7359 95
imp 1019 7360
imp 7361 95
imp 7362 95
imp 427 7363
imp 7364 95
imp 7365 95
all 7366
imp 7367 95
imp 7368 95
all 7369
imp 7370 95
imp 7371 95
all 7372
imp 7373 95
mp 2712 3739 3739
intro 7375
intro 7376
mp 2834 3739 7377
intro 7378
dne 7379
spec 2711 20 7380
spec 7374 292 7381
= 2557 2459
imp 7383 95
all 7384
imp 7385 95
* 409 133
= 1227 7387
imp 7388 95
all 7389
imp 7390 95
= 548 1242
imp 7392 95
all 7393
imp 7394 95
imp 7395 2809
all 7396
all 7397
all 7398
imp 7399 95
imp 5713 7400
imp 7401 95
imp 7402 95
imp 427 7403
imp 7404 95
imp 7405 95
all 7406
imp 7407 95
imp 7408 95
all 7409
imp 7410 95
imp 7411 95
all 7412
mp 2832 3739 3739
intro 7414
intro 7415
mp 2834 3739 7416
intro 7417
dne 7418
mp 2829 3739 3739
intro 7420
intro 7421
mp 2831 7419 7422
intro 7423
dne 7424
spec 2828 549 7425
* 549 409
= 4040 7427
imp 7428 95
all 7429
imp 7430 95
* 512 549
= 4166 7432
imp 7433 95
all 7434
imp 7435 95
* 473 512
= 4315 7437
imp 7438 95
all 7439
imp 7440 95
* 502 473
= 11 7442
imp 7443 95
all 7444
imp 7445 95
= 0 502
s 1280
* 7448 8
s 7449
= 5227 7450
imp 7451 95
all 7452
imp 7453 95
* 0 7450
+ 7455 473
= 20 7456
imp 7457 95
all 7458
imp 7459 95
imp 7460 95
imp 7454 7461
imp 7462 95
= 175 4217
imp 7464 95
all 7465
imp 7466 95
= 1234 1
imp 7468 363
= 70 4173
imp 7470 95
imp 2594 7471
imp 7472 95
imp 7473 95
all 7474
imp 7475 95
imp 7468 95
imp 7477 2612
imp 2605 7478
imp 7479 95
imp 7476 7480
imp 7481 95
imp 7482 95
imp 7469 7483
imp 7484 95
imp 7485 95
imp 2562 7486
imp 7487 95
imp 7488 95
all 7489
imp 7490 95
imp 2556 7491
imp 7492 2630
imp 7493 95
imp 7494 2683
imp 7495 95
imp 7496 95
all 7497
imp 7498 95
imp 7499 95
all 7500
imp 7501 95
imp 447 7502
imp 7467 7503
all 7504
all 7505
imp 7506 95
imp 7463 7507
imp 7508 95
imp 7509 95
imp 427 7510
imp 7511 95
imp 7512 95
all 7513
imp 7514 95
imp 7515 95
all 7516
imp 7517 95
imp 5858 2979
* 65 1279
= 7520 20
imp 7521 95
imp 577 7522
imp 7523 95
imp 7524 95
imp 5938 7525
imp 7526 95
imp 7527 95
imp 5903 7528
imp 7529 95
imp 7530 95
imp 5866 7531
imp 7532 95
imp 7533 95
all 7534
imp 7535 95
imp 7536 95
all 7537
imp 7538 95
imp 7539 95
all 7540
imp 7541 95
imp 7542 95
all 7543
imp 7544 95
imp 5864 7545
imp 7546 95
imp 7519 7547
imp 7548 95
imp 2865 2563
* 2291 428
+ 7551 0
= 7552 2902
imp 7553 95
imp 2874 7554
imp 7555 95
imp 7556 95
all 7557
imp 7558 95
imp 2870 7559
imp 7560 95
imp 7550 7561
imp 7562 95
= 2836 1242
imp 7564 95
all 7565
imp 7566 95
+ 4217 0
= 7568 8
imp 7569 95
all 7570
imp 7571 95
+ 4182 0
= 7573 8
imp 7574 95
all 7575
imp 7576 95
imp 7572 7577
imp 2850 7578
all 7579
imp 2865 7268
* 2291 1158
+ 7582 0
= 7583 3838
imp 7584 95
imp 2874 7585
imp 7586 95
imp 7587 95
all 7588
imp 7589 95
imp 2870 7590
imp 7591 95
imp 7581 7592
imp 7593 95
= 5825 1242
imp 7595 95
all 7596
imp 7597 95
imp 7598 2563
+ 1242 0
= 7600 3838
imp 7601 95
all 7602
imp 7603 95
+ 4173 118
= 7605 4174
v n21
* 411 7607
= 175 7608
imp 7609 95
all 7610
imp 7611 95
imp 7612 467
all 7613
all 7614
s 3075
* 7616 8
s 7617
= 472 7618
imp 7619 95
all 7620
imp 7621 95
* 0 7618
+ 7623 409
= 20 7624
imp 7625 95
all 7626
imp 7627 95
imp 7628 95
imp 7622 7629
imp 7630 95
imp 7631 95
imp 7615 7632
imp 7633 95
imp 7634 95
imp 427 7635
imp 7636 95
imp 7637 95
all 7638
imp 7639 95
imp 7640 95
all 7641
imp 7642 95
= 175 7607
imp 7644 95
all 7645
imp 7646 95
imp 7647 467
all 7648
all 7649
s 3074
* 7651 8
s 7652
= 511 7653
imp 7654 95
all 7655
imp 7656 95
* 0 7653
+ 7658 133
= 20 7659
imp 7660 95
all 7661
imp 7662 95
imp 7663 95
imp 7657 7664
imp 7665 95
imp 7666 95
imp 7650 7667
imp 7668 95
imp 7669 95
imp 427 7670
imp 7671 95
imp 7672 95
all 7673
imp 7674 95
imp 7675 95
all 7676
imp 7677 95
* 65 1242
= 7679 20
imp 7680 95
imp 577 7681
imp 7682 95
imp 7683 95
imp 7678 7684
imp 7685 95
imp 7686 95
imp 7643 7687
imp 7688 95
imp 7689 95
imp 7606 7690
imp 7691 95
imp 7692 95
all 7693
imp 7694 95
imp 7695 95
all 7696
imp 7697 95
imp 7698 95
all 7699
imp 7700 95
imp 7701 95
all 7702
imp 7703 95
imp 7604 7704
imp 7705 95
imp 7599 7706
imp 7707 95
s 1243
* 7709 8
s 7710
= 548 7711
imp 7712 95
all 7713
imp 7714 95
* 0 7711
+ 7716 118
= 20 7717
imp 7718 95
all 7719
imp 7720 95
imp 7721 95
imp 7715 7722
imp 7723 95
= 175 4364
imp 7725 95
all 7726
imp 7727 95
= 4173 1
imp 7729 363
= 70 3083
imp 7731 95
imp 2594 7732
imp 7733 95
imp 7734 95
all 7735
imp 7736 95
imp 7729 95
imp 7738 2612
imp 2605 7739
imp 7740 95
imp 7737 7741
imp 7742 95
imp 7743 95
imp 7730 7744
imp 7745 95
imp 7746 95
imp 2562 7747
imp 7748 95
imp 7749 95
all 7750
imp 7751 95
imp 2556 7752
imp 7753 2630
imp 7754 95
imp 7755 2683
imp 7756 95
imp 7757 95
all 7758
imp 7759 95
imp 7760 95
all 7761
imp 7762 95
imp 447 7763
imp 7728 7764
all 7765
all 7766
imp 7767 95
imp 7724 7768
imp 7769 95
imp 7770 95
imp 427 7771
imp 7772 95
imp 7773 95
all 7774
imp 7775 95
imp 7776 95
all 7777
imp 7778 95
= 502 0
imp 7779 7780
imp 7708 7781
imp 7594 7782
imp 7580 7783
imp 7567 7784
= 2836 1271
imp 7786 95
all 7787
imp 7788 95
+ 4364 0
= 7790 8
imp 7791 95
all 7792
imp 7793 95
+ 4329 0
= 7795 8
imp 7796 95
all 7797
imp 7798 95
imp 7794 7799
imp 2850 7800
all 7801
imp 2865 7321
* 2291 1279
+ 7804 0
= 7805 3072
imp 7806 95
imp 2874 7807
imp 7808 95
imp 7809 95
all 7810
imp 7811 95
imp 2870 7812
imp 7813 95
imp 7803 7814
imp 7815 95
= 7573 1271
imp 7817 95
all 7818
imp 7819 95
imp 7820 364
+ 1271 0
= 7822 3072
imp 7823 95
all 7824
imp 7825 95
+ 3083 118
= 7827 3084
v n22
* 411 7829
= 175 7830
imp 7831 95
all 7832
imp 7833 95
imp 7834 467
all 7835
all 7836
s 5868
* 7838 8
s 7839
= 472 7840
imp 7841 95
all 7842
imp 7843 95
* 0 7840
+ 7845 409
= 20 7846
imp 7847 95
all 7848
imp 7849 95
imp 7850 95
imp 7844 7851
imp 7852 95
imp 7853 95
imp 7837 7854
imp 7855 95
imp 7856 95
imp 427 7857
imp 7858 95
imp 7859 95
all 7860
imp 7861 95
imp 7862 95
all 7863
imp 7864 95
= 175 7829
imp 7866 95
all 7867
imp 7868 95
imp 7869 467
all 7870
all 7871
s 5867
* 7873 8
s 7874
= 511 7875
imp 7876 95
all 7877
imp 7878 95
* 0 7875
+ 7880 133
= 20 7881
imp 7882 95
all 7883
imp 7884 95
imp 7885 95
imp 7879 7886
imp 7887 95
imp 7888 95
imp 7872 7889
imp 7890 95
imp 7891 95
imp 427 7892
imp 7893 95
imp 7894 95
all 7895
imp 7896 95
imp 7897 95
all 7898
imp 7899 95
imp 7900 1662
imp 7901 95
imp 7902 95
imp 7865 7903
imp 7904 95
imp 7905 95
imp 7828 7906
imp 7907 95
imp 7908 95
all 7909
imp 7910 95
imp 7911 95
all 7912
imp 7913 95
imp 7914 95
all 7915
imp 7916 95
imp 7917 95
all 7918
imp 7919 95
imp 7826 7920
imp 7921 95
imp 7821 7922
imp 7923 95
s 4217
* 7925 8
s 7926
= 548 7927
imp 7928 95
all 7929
imp 7930 95
* 0 7927
+ 7932 118
= 20 7933
imp 7934 95
all 7935
imp 7936 95
imp 7937 95
imp 7931 7938
imp 7939 95
= 175 5620
imp 7941 95
all 7942
imp 7943 95
imp 7944 3014
all 7945
all 7946
imp 7947 95
imp 7940 7948
imp 7949 95
imp 7950 95
imp 427 7951
imp 7952 95
imp 7953 95
all 7954
imp 7955 95
imp 7956 95
all 7957
imp 7958 95
imp 7959 110
imp 7924 7960
imp 7816 7961
imp 7802 7962
imp 7789 7963
all 7964
= 2836 1234
imp 7966 95
all 7967
imp 7968 95
+ 5620 0
= 7970 8
imp 7971 95
all 7972
imp 7973 95
+ 5585 0
= 7975 8
imp 7976 95
all 7977
imp 7978 95
imp 7974 7979
imp 2850 7980
all 7981
= 2876 3178
imp 7983 95
imp 2874 7984
imp 7985 95
imp 7986 95
all 7987
imp 7988 95
imp 2870 7989
imp 7990 95
imp 2866 7991
imp 7992 95
= 7795 1234
imp 7994 95
all 7995
imp 7996 95
imp 7997 364
+ 1234 0
= 7999 3178
imp 8000 95
all 8001
imp 8002 95
+ 5576 118
= 8004 5577
v n23
* 411 8006
= 175 8007
imp 8008 95
all 8009
imp 8010 95
imp 8011 467
all 8012
all 8013
s 7608
* 8015 8
s 8016
= 472 8017
imp 8018 95
all 8019
imp 8020 95
* 0 8017
+ 8022 409
= 20 8023
imp 8024 95
all 8025
imp 8026 95
imp 8027 95
imp 8021 8028
imp 8029 95
imp 8030 95
imp 8014 8031
imp 8032 95
imp 8033 95
imp 427 8034
imp 8035 95
imp 8036 95
all 8037
imp 8038 95
imp 8039 95
all 8040
imp 8041 95
= 175 8006
imp 8043 95
all 8044
imp 8045 95
imp 8046 467
all 8047
all 8048
s 7607
* 8050 8
s 8051
= 511 8052
imp 8053 95
all 8054
imp 8055 95
* 0 8052
+ 8057 133
= 20 8058
imp 8059 95
all 8060
imp 8061 95
imp 8062 95
imp 8056 8063
imp 8064 95
imp 8065 95
imp 8049 8066
imp 8067 95
imp 8068 95
imp 427 8069
imp 8070 95
imp 8071 95
all 8072
imp 8073 95
imp 8074 95
all 8075
imp 8076 95
imp 8077 1662
imp 8078 95
imp 8079 95
imp 8042 8080
imp 8081 95
imp 8082 95
imp 8005 8083
imp 8084 95
imp 8085 95
all 8086
imp 8087 95
imp 8088 95
all 8089
imp 8090 95
imp 8091 95
all 8092
imp 8093 95
imp 8094 95
all 8095
imp 8096 95
imp 8003 8097
imp 8098 95
imp 7998 8099
imp 8100 95
imp 8101 3030
imp 7993 8102
imp 7982 8103
imp 7969 8104
all 8105
all 8106
spec 3037 1158 3739
spec 8107 502 8108
spec 7965 473 8109
spec 7785 409 8110
mp 5819 8111 3739
mp 5832 8112 3739
mp 7563 8113 3739
mp 7549 8114 3739
mp 7518 8115 3739
refl 473
law 8117
subst 7447 473 409 8116 8118
* 473 118
+ 8120 0
= 8121 7437
imp 8122 95
all 8123
imp 8124 95
= 1227 8120
imp 8126 95
all 8127
imp 8128 95
* 502 133
= 4040 8130
imp 8131 95
all 8132
imp 8133 95
+ 8130 0
= 8135 8
imp 8136 95
all 8137
imp 8138 95
= 4040 8
imp 8140 95
all 8141
imp 8142 95
imp 8139 8143
imp 8134 8144
= 4166 20
imp 8146 95
all 8147
imp 8148 95
= 4166 8
imp 8150 95
all 8151
imp 8152 95
imp 114 8153
imp 8149 8154
all 8155
spec 131 409 3739
spec 8156 6107 8157
spec 8145 7432 8158
= 1242 1
imp 8160 363
= 70 1271
imp 8162 95
imp 2594 8163
imp 8164 95
imp 8165 95
all 8166
imp 8167 95
imp 8160 95
imp 8169 2612
imp 2605 8170
imp 8171 95
imp 8168 8172
imp 8173 95
imp 8174 95
imp 8161 8175
imp 8176 95
imp 8177 95
imp 2562 8178
imp 8179 95
imp 8180 95
all 8181
imp 8182 95
imp 2556 8183
imp 8184 2630
imp 8185 95
* 1121 473
s 8187
= 2664 8188
imp 8189 95
all 8190
imp 8191 95
* 0 8188
+ 8193 154
= 502 8194
imp 8195 95
all 8196
imp 8197 95
imp 8198 95
imp 8192 8199
imp 8200 95
imp 8201 95
imp 2662 8202
imp 8203 95
imp 8204 95
imp 8186 8205
imp 8206 95
imp 8207 95
all 8208
imp 8209 95
imp 8210 95
all 8211
imp 8212 95
imp 875 8213
imp 1701 8214
all 8215
all 8216
* 1705 133
s 8218
= 5331 8219
imp 8220 95
all 8221
imp 8222 95
* 0 8219
+ 8224 549
= 409 8225
imp 8226 95
all 8227
imp 8228 95
imp 8229 95
imp 8223 8230
imp 8231 95
imp 1238 5978
all 8233
all 8234
= 5402 1245
imp 8236 95
all 8237
imp 8238 95
+ 1250 428
= 20 8240
imp 8241 95
all 8242
imp 8243 95
imp 8244 95
imp 8239 8245
imp 8246 95
imp 8247 95
imp 8235 8248
imp 8249 95
imp 8250 95
imp 427 8251
imp 8252 95
imp 8253 95
all 8254
imp 8255 95
imp 8256 95
all 8257
imp 8258 95
* 1158 1158
+ 8260 0
= 8261 2902
imp 8262 95
all 8263
imp 8264 95
* 1594 1594
= 5748 8266
imp 8267 95
all 8268
imp 8269 95
imp 8270 95
imp 8265 8271
imp 8272 95
= 254 1279
imp 8274 95
all 8275
imp 8276 95
= 254 1242
imp 8278 95
all 8279
imp 8280 95
* 1279 1279
+ 8282 0
= 8283 3838
imp 8284 95
all 8285
imp 8286 95
* 1280 1280
= 5825 8288
imp 8289 95
all 8290
imp 8291 95
imp 8292 95
imp 8287 8293
imp 8294 95
* 8 3084
s 8296
+ 8297 0
= 8298 453
imp 8299 95
all 8300
imp 8301 95
+ 458 8296
= 133 8303
imp 8304 95
all 8305
imp 8306 95
imp 8307 95
imp 8302 8308
imp 8309 95
imp 447 8310
imp 4213 8311
all 8312
all 8313
= 5525 4219
imp 8315 95
all 8316
imp 8317 95
+ 4224 1158
= 20 8319
imp 8320 95
all 8321
imp 8322 95
imp 8323 95
imp 8318 8324
imp 8325 95
imp 8326 95
imp 8314 8327
imp 8328 95
imp 8329 95
imp 427 8330
imp 8331 95
imp 8332 95
all 8333
imp 8334 95
imp 8335 95
all 8336
imp 8337 95
* 1776 409
s 8339
= 1220 8340
imp 8341 95
all 8342
imp 8343 95
* 0 8340
+ 8345 512
= 549 8346
imp 8347 95
all 8348
imp 8349 95
imp 8350 95
imp 8344 8351
imp 8352 95
= 1271 1
imp 8354 363
= 70 1234
imp 8356 95
imp 2594 8357
imp 8358 95
imp 8359 95
all 8360
imp 8361 95
imp 8354 95
imp 8363 2612
imp 2605 8364
imp 8365 95
imp 8362 8366
imp 8367 95
imp 8368 95
imp 8355 8369
imp 8370 95
imp 8371 95
imp 2562 8372
imp 8373 95
imp 8374 95
all 8375
imp 8376 95
imp 2556 8377
imp 8378 2630
imp 8379 95
imp 8380 3298
imp 8381 95
imp 8382 95
all 8383
imp 8384 95
imp 8385 95
all 8386
imp 8387 95
imp 1038 8388
imp 1772 8389
all 8390
all 8391
* 1594 20
s 8393
= 10 8394
imp 8395 95
all 8396
imp 8397 95
* 0 8394
+ 8399 8
= 118 8400
imp 8401 95
all 8402
imp 8403 95
imp 8404 95
imp 8398 8405
imp 8406 95
= 548 1271
imp 8408 95
all 8409
imp 8410 95
imp 8411 3374
all 8412
all 8413
all 8414
= 4040 4416
imp 8416 95
all 8417
imp 8418 95
imp 8415 8419
imp 8407 8420
imp 3325 8421
imp 8392 8422
imp 8353 8423
imp 3237 8424
imp 8338 8425
imp 7708 8426
imp 8295 8427
imp 8281 8428
= 254 1271
imp 8430 95
all 8431
imp 8432 95
* 1242 1242
+ 8434 0
= 8435 3072
imp 8436 95
all 8437
imp 8438 95
* 1243 1243
= 7573 8440
imp 8441 95
all 8442
imp 8443 95
imp 8444 95
imp 8439 8445
imp 8446 95
imp 7820 7268
* 65 1271
= 8449 20
imp 8450 95
imp 577 8451
imp 8452 95
imp 8453 95
imp 7900 8454
imp 8455 95
imp 8456 95
imp 7865 8457
imp 8458 95
imp 8459 95
imp 7828 8460
imp 8461 95
imp 8462 95
all 8463
imp 8464 95
imp 8465 95
all 8466
imp 8467 95
imp 8468 95
all 8469
imp 8470 95
imp 8471 95
all 8472
imp 8473 95
imp 7826 8474
imp 8475 95
imp 8448 8476
imp 8477 95
* 8 5577
s 8479
+ 8480 0
= 8481 453
imp 8482 95
all 8483
imp 8484 95
+ 458 8479
= 133 8486
imp 8487 95
all 8488
imp 8489 95
imp 8490 95
imp 8485 8491
imp 8492 95
imp 447 8493
imp 4360 8494
all 8495
all 8496
= 5743 4366
imp 8498 95
all 8499
imp 8500 95
+ 4371 1279
= 20 8502
imp 8503 95
all 8504
imp 8505 95
imp 8506 95
imp 8501 8507
imp 8508 95
imp 8509 95
imp 8497 8510
imp 8511 95
imp 8512 95
imp 427 8513
imp 8514 95
imp 8515 95
all 8516
imp 8517 95
imp 8518 95
all 8519
imp 8520 95
* 57 549
s 8522
= 412 8523
imp 8524 95
all 8525
imp 8526 95
* 0 8523
+ 8528 57
= 512 8529
imp 8530 95
all 8531
imp 8532 95
imp 8533 95
imp 8527 8534
imp 8535 95
* 7448 549
s 8537
= 5227 8538
imp 8539 95
all 8540
imp 8541 95
* 0 8538
+ 8543 473
= 512 8544
imp 8545 95
all 8546
imp 8547 95
imp 8548 95
imp 8542 8549
imp 8550 95
* 1121 428
s 8552
= 2664 8553
imp 8554 95
all 8555
imp 8556 95
* 0 8553
+ 8558 154
= 1158 8559
imp 8560 95
all 8561
imp 8562 95
imp 8563 95
imp 8557 8564
imp 8565 95
imp 8566 95
imp 2662 8567
imp 8568 95
imp 8569 95
imp 7494 8570
imp 8571 95
imp 8572 95
all 8573
imp 8574 95
imp 8575 95
all 8576
imp 8577 95
imp 1070 8578
imp 7467 8579
all 8580
all 8581
= 133 3318
imp 8583 95
all 8584
imp 8585 95
imp 8586 95
imp 3316 8587
imp 8588 95
* 1280 20
s 8590
= 10 8591
imp 8592 95
all 8593
imp 8594 95
* 0 8591
+ 8596 8
= 133 8597
imp 8598 95
all 8599
imp 8600 95
imp 8601 95
imp 8595 8602
imp 8603 95
= 548 1234
imp 8605 95
all 8606
imp 8607 95
= 512 3350
imp 8609 95
all 8610
imp 8611 95
imp 8612 95
imp 3348 8613
imp 8614 95
= 512 3365
imp 8616 95
all 8617
imp 8618 95
imp 8619 95
imp 3363 8620
imp 8621 95
imp 8622 2807
imp 8615 8623
imp 8608 8624
all 8625
all 8626
all 8627
* 428 8
= 4166 8629
imp 8630 95
all 8631
imp 8632 95
imp 8628 8633
imp 8604 8634
imp 8589 8635
imp 8582 8636
imp 8551 8637
imp 8536 8638
imp 8521 8639
imp 8478 8640
imp 8447 8641
imp 8433 8642
all 8643
= 254 1234
imp 8645 95
all 8646
imp 8647 95
* 1271 1271
+ 8649 0
= 8650 3178
imp 8651 95
all 8652
imp 8653 95
* 4217 4217
= 7795 8655
imp 8656 95
all 8657
imp 8658 95
imp 8659 95
imp 8654 8660
imp 8661 95
imp 7997 7321
* 65 1234
= 8664 20
imp 8665 95
imp 577 8666
imp 8667 95
imp 8668 95
imp 8077 8669
imp 8670 95
imp 8671 95
imp 8042 8672
imp 8673 95
imp 8674 95
imp 8005 8675
imp 8676 95
imp 8677 95
all 8678
imp 8679 95
imp 8680 95
all 8681
imp 8682 95
imp 8683 95
all 8684
imp 8685 95
imp 8686 95
all 8687
imp 8688 95
imp 8003 8689
imp 8690 95
imp 8663 8691
imp 8692 95
* 8 3075
s 8694
+ 8695 0
= 8696 453
imp 8697 95
all 8698
imp 8699 95
+ 458 8694
= 133 8701
imp 8702 95
all 8703
imp 8704 95
imp 8705 95
imp 8700 8706
imp 8707 95
imp 447 8708
imp 5616 8709
all 8710
all 8711
= 5820 5622
imp 8713 95
all 8714
imp 8715 95
+ 5627 1242
= 20 8717
imp 8718 95
all 8719
imp 8720 95
imp 8721 95
imp 8716 8722
imp 8723 95
imp 8724 95
imp 8712 8725
imp 8726 95
imp 8727 95
imp 427 8728
imp 8729 95
imp 8730 95
all 8731
imp 8732 95
imp 8733 95
all 8734
imp 8735 95
* 57 512
s 8737
= 412 8738
imp 8739 95
all 8740
imp 8741 95
* 0 8738
+ 8743 57
= 473 8744
imp 8745 95
all 8746
imp 8747 95
imp 8748 95
imp 8742 8749
imp 8750 95
* 7709 512
s 8752
= 3198 8753
imp 8754 95
all 8755
imp 8756 95
* 0 8753
+ 8758 502
= 473 8759
imp 8760 95
all 8761
imp 8762 95
imp 8763 95
imp 8757 8764
imp 8765 95
* 174 502
s 8767
= 10 8768
imp 8769 95
all 8770
imp 8771 95
* 0 8768
+ 8773 8
= 428 8774
imp 8775 95
all 8776
imp 8777 95
imp 8778 95
imp 8772 8779
imp 8780 95
* 1121 1158
s 8782
= 2664 8783
imp 8784 95
all 8785
imp 8786 95
* 0 8783
+ 8788 154
= 1279 8789
imp 8790 95
all 8791
imp 8792 95
imp 8793 95
imp 8787 8794
imp 8795 95
imp 8796 95
imp 2662 8797
imp 8798 95
imp 8799 95
imp 7755 8800
imp 8801 95
imp 8802 95
all 8803
imp 8804 95
imp 8805 95
all 8806
imp 8807 95
imp 8781 8808
imp 7728 8809
all 8810
all 8811
* 1243 20
s 8813
= 10 8814
imp 8815 95
all 8816
imp 8817 95
* 0 8814
+ 8819 8
= 118 8820
imp 8821 95
all 8822
imp 8823 95
imp 8824 95
imp 8818 8825
imp 8826 95
= 548 4173
imp 8828 95
all 8829
imp 8830 95
imp 8831 3374
all 8832
all 8833
all 8834
* 1158 8
= 4315 8836
imp 8837 95
all 8838
imp 8839 95
imp 8835 8840
imp 8827 8841
imp 3325 8842
imp 8812 8843
imp 8766 8844
imp 8751 8845
imp 8736 8846
imp 8693 8847
imp 8662 8848
imp 8648 8849
all 8850
all 8851
= 254 4173
imp 8853 95
all 8854
imp 8855 95
* 1234 1234
+ 8857 0
= 8858 4174
imp 8859 95
all 8860
imp 8861 95
* 4364 4364
= 7975 8863
imp 8864 95
all 8865
imp 8866 95
imp 8867 95
imp 8862 8868
imp 8869 95
= 7975 4173
imp 8871 95
all 8872
imp 8873 95
imp 8874 3253
+ 4173 0
= 8876 4174
imp 8877 95
all 8878
imp 8879 95
+ 3074 118
= 8881 3075
v n24
* 411 8883
= 175 8884
imp 8885 95
all 8886
imp 8887 95
imp 8888 467
all 8889
all 8890
s 7830
* 8892 8
s 8893
= 472 8894
imp 8895 95
all 8896
imp 8897 95
* 0 8894
+ 8899 409
= 20 8900
imp 8901 95
all 8902
imp 8903 95
imp 8904 95
imp 8898 8905
imp 8906 95
imp 8907 95
imp 8891 8908
imp 8909 95
imp 8910 95
imp 427 8911
imp 8912 95
imp 8913 95
all 8914
imp 8915 95
imp 8916 95
all 8917
imp 8918 95
= 175 8883
imp 8920 95
all 8921
imp 8922 95
imp 8923 467
all 8924
all 8925
s 7829
* 8927 8
s 8928
= 511 8929
imp 8930 95
all 8931
imp 8932 95
* 0 8929
+ 8934 133
= 20 8935
imp 8936 95
all 8937
imp 8938 95
imp 8939 95
imp 8933 8940
imp 8941 95
imp 8942 95
imp 8926 8943
imp 8944 95
imp 8945 95
imp 427 8946
imp 8947 95
imp 8948 95
all 8949
imp 8950 95
imp 8951 95
all 8952
imp 8953 95
* 65 4173
= 8955 20
imp 8956 95
imp 577 8957
imp 8958 95
imp 8959 95
imp 8954 8960
imp 8961 95
imp 8962 95
imp 8919 8963
imp 8964 95
imp 8965 95
imp 8882 8966
imp 8967 95
imp 8968 95
all 8969
imp 8970 95
imp 8971 95
all 8972
imp 8973 95
imp 8974 95
all 8975
imp 8976 95
imp 8977 95
all 8978
imp 8979 95
imp 8880 8980
imp 8981 95
imp 8875 8982
imp 8983 95
* 8 5868
s 8985
+ 8986 0
= 8987 453
imp 8988 95
all 8989
imp 8990 95
+ 458 8985
= 133 8992
imp 8993 95
all 8994
imp 8995 95
imp 8996 95
imp 8991 8997
imp 8998 95
imp 447 8999
imp 3116 9000
all 9001
all 9002
= 7568 3122
imp 9004 95
all 9005
imp 9006 95
+ 3127 1271
= 20 9008
imp 9009 95
all 9010
imp 9011 95
imp 9012 95
imp 9007 9013
imp 9014 95
imp 9015 95
imp 9003 9016
imp 9017 95
imp 9018 95
imp 427 9019
imp 9020 95
imp 9021 95
all 9022
imp 9023 95
imp 9024 95
all 9025
imp 9026 95
* 57 473
s 9028
= 412 9029
imp 9030 95
all 9031
imp 9032 95
* 0 9029
+ 9034 57
= 502 9035
imp 9036 95
all 9037
imp 9038 95
imp 9039 95
imp 9033 9040
imp 9041 95
* 7925 473
s 9043
= 511 9044
imp 9045 95
all 9046
imp 9047 95
* 0 9044
+ 9049 133
= 502 9050
imp 9051 95
all 9052
imp 9053 95
imp 9054 95
imp 9048 9055
imp 9056 95
* 174 428
s 9058
= 10 9059
imp 9060 95
all 9061
imp 9062 95
* 0 9059
+ 9064 8
= 1158 9065
imp 9066 95
all 9067
imp 9068 95
imp 9069 95
imp 9063 9070
imp 9071 95
= 3083 1
imp 9073 363
= 70 5576
imp 9075 95
imp 2594 9076
imp 9077 95
imp 9078 95
all 9079
imp 9080 95
imp 9073 95
imp 9082 2612
imp 2605 9083
imp 9084 95
imp 9081 9085
imp 9086 95
imp 9087 95
imp 9074 9088
imp 9089 95
imp 9090 95
imp 2562 9091
imp 9092 95
imp 9093 95
all 9094
imp 9095 95
imp 2556 9096
imp 9097 2630
imp 9098 95
* 1121 1279
s 9100
= 2664 9101
imp 9102 95
all 9103
imp 9104 95
* 0 9101
+ 9106 154
= 1242 9107
imp 9108 95
all 9109
imp 9110 95
imp 9111 95
imp 9105 9112
imp 9113 95
imp 9114 95
imp 2662 9115
imp 9116 95
imp 9117 95
imp 9099 9118
imp 9119 95
imp 9120 95
all 9121
imp 9122 95
imp 9123 95
all 9124
imp 9125 95
imp 9072 9126
imp 7944 9127
all 9128
all 9129
* 4217 20
s 9131
= 10 9132
imp 9133 95
all 9134
imp 9135 95
* 0 9132
+ 9137 8
= 118 9138
imp 9139 95
all 9140
imp 9141 95
imp 9142 95
imp 9136 9143
imp 9144 95
= 548 3083
imp 9146 95
all 9147
imp 9148 95
imp 9149 3374
all 9150
all 9151
all 9152
* 1279 8
= 134 9154
imp 9155 95
all 9156
imp 9157 95
imp 9153 9158
imp 9145 9159
imp 3325 9160
imp 9130 9161
imp 9057 9162
imp 9042 9163
imp 9027 9164
imp 8984 9165
imp 8870 9166
imp 8856 9167
all 9168
all 9169
all 9170
= 254 3083
imp 9172 95
all 9173
imp 9174 95
* 4173 4173
+ 9176 0
= 9177 3084
imp 9178 95
all 9179
imp 9180 95
+ 3085 0
* 5620 5620
= 9182 9183
imp 9184 95
all 9185
imp 9186 95
imp 9187 95
imp 9181 9188
imp 9189 95
= 9182 3083
imp 9191 95
all 9192
imp 9193 95
imp 9194 8160
+ 3083 0
= 9196 3084
imp 9197 95
all 9198
imp 9199 95
+ 5867 118
= 9201 5868
v n25
* 411 9203
= 175 9204
imp 9205 95
all 9206
imp 9207 95
imp 9208 467
all 9209
all 9210
s 8007
* 9212 8
s 9213
= 472 9214
imp 9215 95
all 9216
imp 9217 95
* 0 9214
+ 9219 409
= 20 9220
imp 9221 95
all 9222
imp 9223 95
imp 9224 95
imp 9218 9225
imp 9226 95
imp 9227 95
imp 9211 9228
imp 9229 95
imp 9230 95
imp 427 9231
imp 9232 95
imp 9233 95
all 9234
imp 9235 95
imp 9236 95
all 9237
imp 9238 95
= 175 9203
imp 9240 95
all 9241
imp 9242 95
imp 9243 467
all 9244
all 9245
s 8006
* 9247 8
s 9248
= 511 9249
imp 9250 95
all 9251
imp 9252 95
* 0 9249
+ 9254 133
= 20 9255
imp 9256 95
all 9257
imp 9258 95
imp 9259 95
imp 9253 9260
imp 9261 95
imp 9262 95
imp 9246 9263
imp 9264 95
imp 9265 95
imp 427 9266
imp 9267 95
imp 9268 95
all 9269
imp 9270 95
imp 9271 95
all 9272
imp 9273 95
* 65 3083
= 9275 20
imp 9276 95
imp 577 9277
imp 9278 95
imp 9279 95
imp 9274 9280
imp 9281 95
imp 9282 95
imp 9239 9283
imp 9284 95
imp 9285 95
imp 9202 9286
imp 9287 95
imp 9288 95
all 9289
imp 9290 95
imp 9291 95
all 9292
imp 9293 95
imp 9294 95
all 9295
imp 9296 95
imp 9297 95
all 9298
imp 9299 95
imp 9200 9300
imp 9301 95
imp 9195 9302
imp 9303 95
* 8 7608
s 9305
+ 9306 0
= 9307 453
imp 9308 95
all 9309
imp 9310 95
+ 458 9305
= 133 9312
imp 9313 95
all 9314
imp 9315 95
imp 9316 95
imp 9311 9317
imp 9318 95
imp 447 9319
imp 5907 9320
all 9321
all 9322
= 7790 5913
imp 9324 95
all 9325
imp 9326 95
+ 5918 1234
= 20 9328
imp 9329 95
all 9330
imp 9331 95
imp 9332 95
imp 9327 9333
imp 9334 95
imp 9335 95
imp 9323 9336
imp 9337 95
imp 9338 95
imp 427 9339
imp 9340 95
imp 9341 95
all 9342
imp 9343 95
imp 9344 95
all 9345
imp 9346 95
= 428 3230
imp 9348 95
all 9349
imp 9350 95
imp 9351 95
imp 3228 9352
imp 9353 95
s 4364
* 9355 409
s 9356
= 511 9357
imp 9358 95
all 9359
imp 9360 95
* 0 9357
+ 9362 133
= 428 9363
imp 9364 95
all 9365
imp 9366 95
imp 9367 95
imp 9361 9368
imp 9369 95
= 175 3120
imp 9371 95
all 9372
imp 9373 95
= 1279 1031
imp 9375 95
all 9376
imp 9377 95
imp 9378 95
imp 1029 9379
imp 9380 95
= 5576 1
imp 9382 363
= 70 3074
imp 9384 95
imp 2594 9385
imp 9386 95
imp 9387 95
all 9388
imp 9389 95
imp 9382 95
imp 9391 2612
imp 2605 9392
imp 9393 95
imp 9390 9394
imp 9395 95
imp 9396 95
imp 9383 9397
imp 9398 95
imp 9399 95
imp 2562 9400
imp 9401 95
imp 9402 95
all 9403
imp 9404 95
imp 2556 9405
imp 9406 2630
imp 9407 95
= 1271 3287
imp 9409 95
all 9410
imp 9411 95
imp 9412 95
imp 3285 9413
imp 9414 95
imp 9415 95
imp 2662 9416
imp 9417 95
imp 9418 95
imp 9408 9419
imp 9420 95
imp 9421 95
all 9422
imp 9423 95
imp 9424 95
all 9425
imp 9426 95
imp 9381 9427
imp 9374 9428
all 9429
all 9430
* 4364 20
s 9432
= 10 9433
imp 9434 95
all 9435
imp 9436 95
* 0 9433
+ 9438 8
= 118 9439
imp 9440 95
all 9441
imp 9442 95
imp 9443 95
imp 9437 9444
imp 9445 95
= 548 5576
imp 9447 95
all 9448
imp 9449 95
imp 9450 3374
all 9451
all 9452
all 9453
* 1242 8
= 134 9455
imp 9456 95
all 9457
imp 9458 95
imp 9454 9459
imp 9446 9460
imp 3325 9461
imp 9431 9462
imp 9370 9463
imp 9354 9464
imp 9347 9465
imp 9304 9466
imp 9190 9467
imp 9175 9468
all 9469
all 9470
all 9471
all 9472
= 254 5576
imp 9474 95
all 9475
imp 9476 95
* 3083 3083
+ 9478 0
= 9479 5577
imp 9480 95
all 9481
imp 9482 95
+ 5876 0
* 3120 3120
= 9484 9485
imp 9486 95
all 9487
imp 9488 95
imp 9489 95
imp 9483 9490
imp 9491 95
= 9484 5576
imp 9493 95
all 9494
imp 9495 95
imp 9496 8354
+ 5576 0
= 9498 5577
imp 9499 95
all 9500
imp 9501 95
+ 7607 118
= 9503 7608
v n26
* 411 9505
= 175 9506
imp 9507 95
all 9508
imp 9509 95
imp 9510 467
all 9511
all 9512
s 8884
* 9514 8
s 9515
= 472 9516
imp 9517 95
all 9518
imp 9519 95
* 0 9516
+ 9521 409
= 20 9522
imp 9523 95
all 9524
imp 9525 95
imp 9526 95
imp 9520 9527
imp 9528 95
imp 9529 95
imp 9513 9530
imp 9531 95
imp 9532 95
imp 427 9533
imp 9534 95
imp 9535 95
all 9536
imp 9537 95
imp 9538 95
all 9539
imp 9540 95
= 175 9505
imp 9542 95
all 9543
imp 9544 95
imp 9545 467
all 9546
all 9547
s 8883
* 9549 8
s 9550
= 511 9551
imp 9552 95
all 9553
imp 9554 95
* 0 9551
+ 9556 133
= 20 9557
imp 9558 95
all 9559
imp 9560 95
imp 9561 95
imp 9555 9562
imp 9563 95
imp 9564 95
imp 9548 9565
imp 9566 95
imp 9567 95
imp 427 9568
imp 9569 95
imp 9570 95
all 9571
imp 9572 95
imp 9573 95
all 9574
imp 9575 95
* 65 5576
= 9577 20
imp 9578 95
imp 577 9579
imp 9580 95
imp 9581 95
imp 9576 9582
imp 9583 95
imp 9584 95
imp 9541 9585
imp 9586 95
imp 9587 95
imp 9504 9588
imp 9589 95
imp 9590 95
all 9591
imp 9592 95
imp 9593 95
all 9594
imp 9595 95
imp 9596 95
all 9597
imp 9598 95
imp 9599 95
all 9600
imp 9601 95
imp 9502 9602
imp 9603 95
imp 9497 9604
imp 9605 95
* 8 7830
s 9607
+ 9608 0
= 9609 453
imp 9610 95
all 9611
imp 9612 95
+ 458 9607
= 133 9614
imp 9615 95
all 9616
imp 9617 95
imp 9618 95
imp 9613 9619
imp 9620 95
imp 447 9621
imp 7647 9622
all 9623
all 9624
= 7970 7653
imp 9626 95
all 9627
imp 9628 95
+ 7658 4173
= 20 9630
imp 9631 95
all 9632
imp 9633 95
imp 9634 95
imp 9629 9635
imp 9636 95
imp 9637 95
imp 9625 9638
imp 9639 95
imp 9640 95
imp 427 9641
imp 9642 95
imp 9643 95
all 9644
imp 9645 95
imp 9646 95
all 9647
imp 9648 95
s 5620
* 9650 409
s 9651
= 511 9652
imp 9653 95
all 9654
imp 9655 95
* 0 9652
+ 9657 133
= 549 9658
imp 9659 95
all 9660
imp 9661 95
imp 9662 95
imp 9656 9663
imp 9664 95
= 175 5911
imp 9666 95
all 9667
imp 9668 95
= 3074 1
imp 9670 363
= 70 5867
imp 9672 95
imp 2594 9673
imp 9674 95
imp 9675 95
all 9676
imp 9677 95
imp 9670 95
imp 9679 2612
imp 2605 9680
imp 9681 95
imp 9678 9682
imp 9683 95
imp 9684 95
imp 9671 9685
imp 9686 95
imp 9687 95
imp 2562 9688
imp 9689 95
imp 9690 95
all 9691
imp 9692 95
imp 2556 9693
imp 9694 2630
imp 9695 95
imp 9696 3298
imp 9697 95
imp 9698 95
all 9699
imp 9700 95
imp 9701 95
all 9702
imp 9703 95
imp 1038 9704
imp 9669 9705
all 9706
all 9707
* 5620 20
s 9709
= 10 9710
imp 9711 95
all 9712
imp 9713 95
* 0 9710
+ 9715 8
= 118 9716
imp 9717 95
all 9718
imp 9719 95
imp 9720 95
imp 9714 9721
imp 9722 95
= 548 3074
imp 9724 95
all 9725
imp 9726 95
imp 9727 3374
all 9728
all 9729
all 9730
* 1271 8
= 134 9732
imp 9733 95
all 9734
imp 9735 95
imp 9731 9736
imp 9723 9737
imp 3325 9738
imp 9708 9739
imp 9665 9740
imp 3237 9741
imp 9649 9742
imp 9606 9743
imp 9492 9744
imp 9477 9745
all 9746
all 9747
all 9748
all 9749
all 9750
= 254 3074
imp 9752 95
all 9753
imp 9754 95
* 5576 5576
+ 9756 0
= 9757 3075
imp 9758 95
all 9759
imp 9760 95
+ 7616 0
* 5911 5911
= 9762 9763
imp 9764 95
all 9765
imp 9766 95
imp 9767 95
imp 9761 9768
imp 9769 95
= 9762 3074
imp 9771 95
all 9772
imp 9773 95
imp 9774 7468
+ 3074 0
= 9776 3075
imp 9777 95
all 9778
imp 9779 95
+ 7829 118
= 9781 7830
v n27
* 411 9783
= 175 9784
imp 9785 95
all 9786
imp 9787 95
imp 9788 467
all 9789
all 9790
s 9204
* 9792 8
s 9793
= 472 9794
imp 9795 95
all 9796
imp 9797 95
* 0 9794
+ 9799 409
= 20 9800
imp 9801 95
all 9802
imp 9803 95
imp 9804 95
imp 9798 9805
imp 9806 95
imp 9807 95
imp 9791 9808
imp 9809 95
imp 9810 95
imp 427 9811
imp 9812 95
imp 9813 95
all 9814
imp 9815 95
imp 9816 95
all 9817
imp 9818 95
= 175 9783
imp 9820 95
all 9821
imp 9822 95
imp 9823 467
all 9824
all 9825
s 9203
* 9827 8
s 9828
= 511 9829
imp 9830 95
all 9831
imp 9832 95
* 0 9829
+ 9834 133
= 20 9835
imp 9836 95
all 9837
imp 9838 95
imp 9839 95
imp 9833 9840
imp 9841 95
imp 9842 95
imp 9826 9843
imp 9844 95
imp 9845 95
imp 427 9846
imp 9847 95
imp 9848 95
all 9849
imp 9850 95
imp 9851 95
all 9852
imp 9853 95
* 65 3074
= 9855 20
imp 9856 95
imp 577 9857
imp 9858 95
imp 9859 95
imp 9854 9860
imp 9861 95
imp 9862 95
imp 9819 9863
imp 9864 95
imp 9865 95
imp 9782 9866
imp 9867 95
imp 9868 95
all 9869
imp 9870 95
imp 9871 95
all 9872
imp 9873 95
imp 9874 95
all 9875
imp 9876 95
imp 9877 95
all 9878
imp 9879 95
imp 9780 9880
imp 9881 95
imp 9775 9882
imp 9883 95
* 8 8007
s 9885
+ 9886 0
= 9887 453
imp 9888 95
all 9889
imp 9890 95
+ 458 9885
= 133 9892
imp 9893 95
all 9894
imp 9895 95
imp 9896 95
imp 9891 9897
imp 9898 95
imp 447 9899
imp 7869 9900
all 9901
all 9902
= 3198 7875
imp 9904 95
all 9905
imp 9906 95
+ 7880 502
= 20 9908
imp 9909 95
all 9910
imp 9911 95
imp 9912 95
imp 9907 9913
imp 9914 95
imp 9915 95
imp 9903 9916
imp 9917 95
imp 9918 95
imp 427 9919
imp 9920 95
imp 9921 95
all 9922
imp 9923 95
imp 9924 95
all 9925
imp 9926 95
s 3120
* 9928 409
s 9929
= 511 9930
imp 9931 95
all 9932
imp 9933 95
* 0 9930
+ 9935 133
= 549 9936
imp 9937 95
all 9938
imp 9939 95
imp 9940 95
imp 9934 9941
imp 9942 95
= 175 7651
imp 9944 95
all 9945
imp 9946 95
= 5867 1
imp 9948 363
= 70 7607
imp 9950 95
imp 2594 9951
imp 9952 95
imp 9953 95
all 9954
imp 9955 95
imp 9948 95
imp 9957 2612
imp 2605 9958
imp 9959 95
imp 9956 9960
imp 9961 95
imp 9962 95
imp 9949 9963
imp 9964 95
imp 9965 95
imp 2562 9966
imp 9967 95
imp 9968 95
all 9969
imp 9970 95
imp 2556 9971
imp 9972 2630
imp 9973 95
imp 9974 3298
imp 9975 95
imp 9976 95
all 9977
imp 9978 95
imp 9979 95
all 9980
imp 9981 95
imp 1038 9982
imp 9947 9983
all 9984
all 9985
* 3120 20
s 9987
= 10 9988
imp 9989 95
all 9990
imp 9991 95
* 0 9988
+ 9993 8
= 118 9994
imp 9995 95
all 9996
imp 9997 95
imp 9998 95
imp 9992 9999
imp 10000 95
= 548 5867
imp 10002 95
all 10003
imp 10004 95
imp 10005 3374
all 10006
all 10007
all 10008
imp 10009 3383
imp 10001 10010
imp 3325 10011
imp 9986 10012
imp 9943 10013
imp 3237 10014
imp 9927 10015
imp 9884 10016
imp 9770 10017
imp 9755 10018
all 10019
all 10020
all 10021
all 10022
all 10023
all 10024
= 254 5867
imp 10026 95
all 10027
imp 10028 95
* 3074 3074
+ 10030 0
= 10031 5868
imp 10032 95
all 10033
imp 10034 95
+ 7838 0
* 7651 7651
= 10036 10037
imp 10038 95
all 10039
imp 10040 95
imp 10041 95
imp 10035 10042
imp 10043 95
= 10036 5867
imp 10045 95
all 10046
imp 10047 95
imp 10048 3064
+ 5867 0
= 10050 5868
imp 10051 95
all 10052
imp 10053 95
+ 8006 118
= 10055 8007
v n28
* 411 10057
= 175 10058
imp 10059 95
all 10060
imp 10061 95
imp 10062 467
all 10063
all 10064
s 9506
* 10066 8
s 10067
= 472 10068
imp 10069 95
all 10070
imp 10071 95
* 0 10068
+ 10073 409
= 20 10074
imp 10075 95
all 10076
imp 10077 95
imp 10078 95
imp 10072 10079
imp 10080 95
imp 10081 95
imp 10065 10082
imp 10083 95
imp 10084 95
imp 427 10085
imp 10086 95
imp 10087 95
all 10088
imp 10089 95
imp 10090 95
all 10091
imp 10092 95
= 175 10057
imp 10094 95
all 10095
imp 10096 95
imp 10097 467
all 10098
all 10099
s 9505
* 10101 8
s 10102
= 511 10103
imp 10104 95
all 10105
imp 10106 95
* 0 10103
+ 10108 133
= 20 10109
imp 10110 95
all 10111
imp 10112 95
imp 10113 95
imp 10107 10114
imp 10115 95
imp 10116 95
imp 10100 10117
imp 10118 95
imp 10119 95
imp 427 10120
imp 10121 95
imp 10122 95
all 10123
imp 10124 95
imp 10125 95
all 10126
imp 10127 95
imp 10128 3153
imp 10129 95
imp 10130 95
imp 10093 10131
imp 10132 95
imp 10133 95
imp 10056 10134
imp 10135 95
imp 10136 95
all 10137
imp 10138 95
imp 10139 95
all 10140
imp 10141 95
imp 10142 95
all 10143
imp 10144 95
imp 10145 95
all 10146
imp 10147 95
imp 10054 10148
imp 10149 95
imp 10049 10150
imp 10151 95
* 8 8884
s 10153
+ 10154 0
= 10155 453
imp 10156 95
all 10157
imp 10158 95
+ 458 10153
= 133 10160
imp 10161 95
all 10162
imp 10163 95
imp 10164 95
imp 10159 10165
imp 10166 95
imp 447 10167
imp 8046 10168
all 10169
all 10170
= 3198 8052
imp 10172 95
all 10173
imp 10174 95
+ 8057 502
= 20 10176
imp 10177 95
all 10178
imp 10179 95
imp 10180 95
imp 10175 10181
imp 10182 95
imp 10183 95
imp 10171 10184
imp 10185 95
imp 10186 95
imp 427 10187
imp 10188 95
imp 10189 95
all 10190
imp 10191 95
imp 10192 95
all 10193
imp 10194 95
s 5911
* 10196 409
s 10197
= 511 10198
imp 10199 95
all 10200
imp 10201 95
* 0 10198
+ 10203 133
= 549 10204
imp 10205 95
all 10206
imp 10207 95
imp 10208 95
imp 10202 10209
imp 10210 95
= 175 7873
imp 10212 95
all 10213
imp 10214 95
imp 10215 3307
all 10216
all 10217
* 5911 20
s 10219
= 10 10220
imp 10221 95
all 10222
imp 10223 95
* 0 10220
+ 10225 8
= 118 10226
imp 10227 95
all 10228
imp 10229 95
imp 10230 95
imp 10224 10231
imp 10232 95
= 548 7607
imp 10234 95
all 10235
imp 10236 95
imp 10237 3374
all 10238
all 10239
all 10240
imp 10241 3383
imp 10233 10242
imp 3325 10243
imp 10218 10244
imp 10211 10245
imp 3237 10246
imp 10195 10247
imp 10152 10248
imp 10044 10249
imp 10029 10250
all 10251
all 10252
all 10253
all 10254
all 10255
all 10256
all 10257
= 254 7607
imp 10259 95
all 10260
imp 10261 95
* 5867 5867
+ 10263 0
= 10264 7608
imp 10265 95
all 10266
imp 10267 95
+ 8015 0
* 7873 7873
= 10269 10270
imp 10271 95
all 10272
imp 10273 95
imp 10274 95
imp 10268 10275
imp 10276 95
= 10269 7607
imp 10278 95
all 10279
imp 10280 95
imp 10281 3064
+ 7607 0
= 10283 7608
imp 10284 95
all 10285
imp 10286 95
+ 8883 118
= 10288 8884
v n29
* 411 10290
= 175 10291
imp 10292 95
all 10293
imp 10294 95
imp 10295 467
all 10296
all 10297
s 9784
* 10299 8
s 10300
= 472 10301
imp 10302 95
all 10303
imp 10304 95
* 0 10301
+ 10306 409
= 20 10307
imp 10308 95
all 10309
imp 10310 95
imp 10311 95
imp 10305 10312
imp 10313 95
imp 10314 95
imp 10298 10315
imp 10316 95
imp 10317 95
imp 427 10318
imp 10319 95
imp 10320 95
all 10321
imp 10322 95
imp 10323 95
all 10324
imp 10325 95
= 175 10290
imp 10327 95
all 10328
imp 10329 95
imp 10330 467
all 10331
all 10332
s 9783
* 10334 8
s 10335
= 511 10336
imp 10337 95
all 10338
imp 10339 95
* 0 10336
+ 10341 133
= 20 10342
imp 10343 95
all 10344
imp 10345 95
imp 10346 95
imp 10340 10347
imp 10348 95
imp 10349 95
imp 10333 10350
imp 10351 95
imp 10352 95
imp 427 10353
imp 10354 95
imp 10355 95
all 10356
imp 10357 95
imp 10358 95
all 10359
imp 10360 95
imp 10361 3153
imp 10362 95
imp 10363 95
imp 10326 10364
imp 10365 95
imp 10366 95
imp 10289 10367
imp 10368 95
imp 10369 95
all 10370
imp 10371 95
imp 10372 95
all 10373
imp 10374 95
imp 10375 95
all 10376
imp 10377 95
imp 10378 95
all 10379
imp 10380 95
imp 10287 10381
imp 10382 95
imp 10282 10383
imp 10384 95
* 8 9204
s 10386
+ 10387 0
= 10388 453
imp 10389 95
all 10390
imp 10391 95
+ 458 10386
= 133 10393
imp 10394 95
all 10395
imp 10396 95
imp 10397 95
imp 10392 10398
imp 10399 95
imp 447 10400
imp 8923 10401
all 10402
all 10403
= 3198 8929
imp 10405 95
all 10406
imp 10407 95
+ 8934 502
= 20 10409
imp 10410 95
all 10411
imp 10412 95
imp 10413 95
imp 10408 10414
imp 10415 95
imp 10416 95
imp 10404 10417
imp 10418 95
imp 10419 95
imp 427 10420
imp 10421 95
imp 10422 95
all 10423
imp 10424 95
imp 10425 95
all 10426
imp 10427 95
imp 10428 3389
imp 10385 10429
imp 10277 10430
imp 10262 10431
all 10432
all 10433
all 10434
all 10435
all 10436
all 10437
all 10438
all 10439
= 254 7829
imp 10441 95
all 10442
imp 10443 95
= 3044 7830
imp 10445 95
all 10446
imp 10447 95
+ 8892 0
= 10449 3052
imp 10450 95
all 10451
imp 10452 95
imp 10453 95
imp 10448 10454
imp 10455 95
= 10449 7829
imp 10457 95
all 10458
imp 10459 95
imp 10460 3064
+ 7829 0
= 10462 7830
imp 10463 95
all 10464
imp 10465 95
+ 9203 118
= 10467 9204
v n30
* 411 10469
= 175 10470
imp 10471 95
all 10472
imp 10473 95
imp 10474 467
all 10475
all 10476
s 10058
* 10478 8
s 10479
= 472 10480
imp 10481 95
all 10482
imp 10483 95
* 0 10480
+ 10485 409
= 20 10486
imp 10487 95
all 10488
imp 10489 95
imp 10490 95
imp 10484 10491
imp 10492 95
imp 10493 95
imp 10477 10494
imp 10495 95
imp 10496 95
imp 427 10497
imp 10498 95
imp 10499 95
all 10500
imp 10501 95
imp 10502 95
all 10503
imp 10504 95
= 175 10469
imp 10506 95
all 10507
imp 10508 95
imp 10509 467
all 10510
all 10511
s 10057
* 10513 8
s 10514
= 511 10515
imp 10516 95
all 10517
imp 10518 95
* 0 10515
+ 10520 133
= 20 10521
imp 10522 95
all 10523
imp 10524 95
imp 10525 95
imp 10519 10526
imp 10527 95
imp 10528 95
imp 10512 10529
imp 10530 95
imp 10531 95
imp 427 10532
imp 10533 95
imp 10534 95
all 10535
imp 10536 95
imp 10537 95
all 10538
imp 10539 95
imp 10540 3153
imp 10541 95
imp 10542 95
imp 10505 10543
imp 10544 95
imp 10545 95
imp 10468 10546
imp 10547 95
imp 10548 95
all 10549
imp 10550 95
imp 10551 95
all 10552
imp 10553 95
imp 10554 95
all 10555
imp 10556 95
imp 10557 95
all 10558
imp 10559 95
imp 10466 10560
imp 10561 95
imp 10461 10562
imp 10563 95
* 8 9506
s 10565
+ 10566 0
= 10567 453
imp 10568 95
all 10569
imp 10570 95
+ 458 10565
= 133 10572
imp 10573 95
all 10574
imp 10575 95
imp 10576 95
imp 10571 10577
imp 10578 95
imp 447 10579
imp 1275 10580
all 10581
all 10582
imp 10583 3211
imp 10584 95
imp 10585 95
imp 427 10586
imp 10587 95
imp 10588 95
all 10589
imp 10590 95
imp 10591 95
all 10592
imp 10593 95
imp 10594 3389
imp 10564 10595
imp 10456 10596
imp 10444 10597
all 10598
all 10599
all 10600
all 10601
all 10602
all 10603
all 10604
all 10605
all 10606
spec 3403 1158 3739
spec 10607 428 10608
spec 10440 502 10609
spec 10258 473 10610
spec 10025 512 10611
spec 9751 133 10612
spec 9473 118 10613
spec 9171 409 10614
spec 8852 8 10615
spec 8644 0 10616
spec 8429 20 10617
imp 6024 319
imp 2870 10619
imp 114 319
imp 396 10621
all 10622
spec 131 57 3739
spec 10623 2291 10624
spec 10620 1158 10625
+ 57 411
= 10627 2291
spec 2868 411 3739
= 10627 0
+ 57 2283
= 0 2291
= 2291 0
+ 2283 57
+ 2283 0
+ 57 254
= 10635 10636
+ 57 8
+ 10638 0
+ 57 11
= 10639 10640
all 10641
spec 26 57 3739
spec 10642 57 10643
spec 10637 57 10644
s 2283
= 0 10634
= 10634 0
+ 2283 1
s 10649
= 10650 199
add0 2283
law 10652
refl 10650
law 10654
subst 10651 10649 2283 10653 10655
addS 2283 1
law 10657
subst 10648 10650 10646 10656 10658
refl 10634
law 10660
subst 10647 10634 10646 10659 10661
= 2291 199
refl 2291
law 10664
subst 10663 411 2283 6847 10665
subst 10633 10646 10634 10662 10666
subst 10633 10634 10631 10645 10667
subst 10632 2291 10631 10668 10665
= 10627 254
refl 10627
law 10671
subst 10670 411 2283 6847 10672
subst 10630 10631 2291 10669 10673
mp 10628 10629 10674
intro 10675
mp 2870 10626 10676
mp 5819 10677 3739
mp 8277 10618 10678
mp 8273 10679 3739
mp 7549 10680 3739
mp 8259 10681 3739
mp 3423 10682 3739
mp 8232 10683 3739
mp 8217 10684 3739
mp 427 10685 3739
mp 5713 10686 3739
mp 7399 10687 3739
mp 8129 8159 10688
= 119 512
imp 10690 95
all 10691
imp 10692 95
= 8135 4416
imp 10694 95
all 10695
imp 10696 95
imp 976 10697
imp 5124 10698
= 5134 428
imp 10700 95
all 10701
imp 10702 95
= 5140 8629
imp 10704 95
all 10705
imp 10706 95
imp 114 10707
imp 10703 10708
all 10709
= 3066 118
imp 10711 95
all 10712
imp 10713 95
* 1158 20
+ 10715 0
= 10716 154
imp 10717 95
all 10718
imp 10719 95
imp 114 10720
imp 10714 10721
all 10722
all 10723
spec 163 512 3739
spec 10724 512 10725
spec 10710 20 10726
spec 10699 549 10727
spec 98 512 3739
mp 5110 10728 10729
imp 6293 3211
imp 10731 95
imp 10732 95
imp 427 10733
imp 10734 95
imp 10735 95
all 10736
imp 10737 95
imp 10738 95
all 10739
imp 10740 95
= 412 428
imp 10742 95
all 10743
imp 10744 95
= 412 1158
imp 10746 95
all 10747
imp 10748 95
= 511 8394
imp 10750 95
all 10751
imp 10752 95
+ 8399 133
= 118 10754
imp 10755 95
all 10756
imp 10757 95
imp 10758 95
imp 10753 10759
imp 10760 95
imp 6411 976
imp 8415 10762
imp 10761 10763
imp 3325 10764
imp 10749 10765
= 412 1279
imp 10767 95
all 10768
imp 10769 95
* 57 118
s 10771
= 412 10772
imp 10773 95
all 10774
imp 10775 95
* 0 10772
+ 10777 57
= 133 10778
imp 10779 95
all 10780
imp 10781 95
imp 10782 95
imp 10776 10783
imp 10784 95
* 1280 118
s 10786
= 175 10787
imp 10788 95
all 10789
imp 10790 95
* 0 10787
+ 10792 20
= 133 10793
imp 10794 95
all 10795
imp 10796 95
imp 10797 95
imp 10791 10798
imp 10799 95
* 292 549
s 10801
= 175 10802
imp 10803 95
all 10804
imp 10805 95
* 0 10802
+ 10807 20
= 512 10808
imp 10809 95
all 10810
imp 10811 95
imp 10812 95
imp 10806 10813
imp 10814 95
* 297 549
s 10816
= 10 10817
imp 10818 95
all 10819
imp 10820 95
* 0 10817
+ 10822 8
= 512 10823
imp 10824 95
all 10825
imp 10826 95
imp 10827 95
imp 10821 10828
imp 10829 95
imp 10830 2807
imp 10815 10831
imp 8608 10832
all 10833
all 10834
all 10835
imp 6469 114
imp 10836 10837
imp 10800 10838
imp 10785 10839
imp 10770 10840
all 10841
= 549 3416
imp 10843 95
all 10844
imp 10845 95
imp 10846 95
imp 3414 10847
imp 10848 95
= 549 815
imp 10850 95
all 10851
imp 10852 95
imp 10853 95
imp 813 10854
imp 10855 95
= 502 3435
imp 10857 95
all 10858
imp 10859 95
imp 10860 95
imp 3433 10861
imp 10862 95
= 502 3450
imp 10864 95
all 10865
imp 10866 95
imp 10867 95
imp 3448 10868
imp 10869 95
imp 10870 2807
imp 10863 10871
imp 3427 10872
all 10873
all 10874
all 10875
imp 10876 3494
imp 10856 10877
imp 10849 10878
imp 3408 10879
all 10880
all 10881
all 10882
spec 3502 8 3739
spec 10883 0 10884
spec 3500 502 10885
spec 10842 20 10886
spec 10766 549 10887
* 2291 411
+ 10889 0
= 10890 2902
imp 10891 95
all 10892
imp 10893 95
imp 10745 10894
imp 10894 10745
imp 10896 95
imp 10895 10897
= 11 1158
imp 10899 95
all 10900
imp 10901 95
= 3770 3838
imp 10903 95
all 10904
imp 10905 95
imp 10902 10906
imp 10906 10902
imp 10908 95
imp 10907 10909
imp 10910 95
imp 7594 10911
imp 2870 10912
imp 2865 364
* 2291 20
+ 10915 0
= 10916 3072
imp 10917 95
imp 2874 10918
imp 10919 95
imp 10920 95
all 10921
imp 10922 95
imp 2870 10923
imp 10924 95
imp 10914 10925
imp 10926 95
= 3770 3072
imp 10928 95
all 10929
imp 10930 95
imp 210 10931
imp 10931 210
imp 10933 95
imp 10932 10934
imp 10935 95
imp 10927 10936
imp 2870 10937
all 10938
= 375 3178
imp 10940 95
imp 373 10941
imp 10942 95
imp 10943 95
all 10944
imp 10945 95
imp 369 10946
imp 10947 95
imp 365 10948
imp 10949 95
= 2529 3178
imp 10951 95
all 10952
imp 10953 95
imp 210 10954
imp 10954 210
imp 10956 95
imp 10955 10957
imp 10958 95
imp 10950 10959
imp 369 10960
all 10961
all 10962
spec 2543 3045 3739
spec 10963 2291 10964
spec 10939 502 10965
spec 10913 411 10966
spec 325 411 3739
mp 2870 10967 10968
mp 7563 10969 3739
mp 10896 3739 3739
intro 10971
intro 10972
mp 10898 10970 10973
intro 10974
dne 10975
* 411 2291
+ 10977 0
= 10978 2902
imp 10979 95
all 10980
imp 10981 95
= 10890 10977
imp 10983 95
all 10984
imp 10985 95
= 10978 8
imp 10987 95
all 10988
imp 10989 95
= 10890 8
imp 10991 95
all 10992
imp 10993 95
imp 10990 10994
imp 10986 10995
= 10890 20
imp 10997 95
all 10998
imp 10999 95
imp 114 10994
imp 11000 11001
all 11002
spec 131 10889 3739
spec 11003 10977 11004
spec 10996 3045 11005
= 10889 10977
= 10889 0
imp 11008 10994
spec 116 10889 3739
spec 11009 10977 11010
+ 57 10631
+ 57 11012
+ 57 11013
= 0 10977
= 10977 0
* 2283 10631
= 11017 0
+ 10631 10631
= 11019 0
+ 2283 10631
+ 57 11021
= 11022 254
spec 10637 10631 10644
refl 11022
law 11025
subst 11023 11021 11013 11024 11026
+ 10631 0
+ 57 10635
= 11028 11029
spec 10642 2283 10643
spec 11030 10631 11031
subst 11020 11022 11014 11027 11032
* 57 10631
+ 11034 11034
= 11035 0
+ 10631 11034
= 11037 11028
= 11034 0
* 57 2283
+ 255 11040
= 11041 0
+ 57 11040
= 11043 254
= 11040 0
+ 255 255
= 11046 0
+ 57 255
= 11048 254
spec 62 57 3739
refl 11048
law 11051
subst 11049 255 57 11050 11052
+ 0 255
= 11046 11054
refl 11046
law 11056
subst 11055 255 57 11050 11057
subst 11047 11048 2283 11053 11058
* 57 254
+ 255 61
= 11060 11061
* 57 11
+ 413 61
= 11063 11064
all 11065
spec 80 57 3739
spec 11066 57 11067
spec 11062 57 11068
subst 11045 11046 2283 11059 11069
refl 11043
law 11071
subst 11044 11040 2283 11070 11072
+ 0 11040
= 11041 11074
refl 11041
law 11076
subst 11075 255 57 11050 11077
subst 11042 11043 10631 11073 11078
spec 11062 2283 11068
subst 11039 11041 10631 11079 11080
refl 11037
law 11082
subst 11038 11034 10631 11081 11083
+ 0 11034
= 11035 11085
refl 11035
law 11087
subst 11086 11034 10631 11081 11088
subst 11036 11037 11019 11084 11089
* 2283 0
+ 61 61
= 11091 11092
* 10638 0
+ 61 65
= 11094 11095
all 11096
spec 86 57 3739
spec 11097 57 11098
spec 11093 10631 11099
subst 11018 11035 11019 11090 11100
subst 11018 11019 11014 11033 11101
* 2283 2291
= 11103 11091
refl 11103
law 11105
subst 11104 2291 10631 10668 11106
* 0 2291
= 10977 11108
refl 10977
law 11110
subst 11109 411 2283 6847 11111
subst 11016 11103 11017 11107 11112
subst 11016 11017 11014 11102 11113
subst 11015 10977 11014 11114 11111
* 10631 2283
= 11116 0
+ 2283 11012
spec 10637 11012 10644
* 2283 2283
+ 11040 11120
= 11121 0
+ 2283 11120
= 11123 10635
= 11120 0
+ 2283 2283
spec 10637 2283 10644
+ 11040 11040
= 11128 0
+ 2283 11040
= 11130 10635
refl 11130
law 11132
subst 11131 11040 2283 11070 11133
= 11128 11074
refl 11128
law 11136
subst 11135 11040 2283 11070 11137
subst 11129 11130 11126 11134 11138
spec 11093 2283 11099
subst 11125 11128 11126 11139 11140
subst 11125 11126 11012 11127 11141
refl 11123
law 11143
subst 11124 11120 11012 11142 11144
+ 0 11120
= 11121 11146
refl 11121
law 11148
subst 11147 11040 2283 11070 11149
subst 11122 11123 11118 11145 11150
* 10631 0
+ 61 11091
= 11152 11153
spec 11097 2283 11098
spec 11154 2283 11155
subst 11117 11121 11118 11151 11156
subst 11117 11118 11014 11119 11157
* 10631 411
= 11159 11152
refl 11159
law 11161
subst 11160 411 2283 6847 11162
* 0 411
= 10889 11164
refl 10889
law 11166
subst 11165 2291 10631 10668 11167
subst 11008 11159 11116 11163 11168
subst 11008 11116 11014 11158 11169
subst 11008 11014 10977 11115 11170
mp 11007 11011 11171
mp 10986 11006 11172
+ 2902 0
= 11174 2902
imp 11175 95
all 11176
imp 11177 95
= 10978 3838
imp 11179 95
all 11180
imp 11181 95
+ 3838 0
= 11183 8
imp 11184 95
all 11185
imp 11186 95
imp 11187 10990
imp 11182 11188
= 10978 20
imp 11190 95
all 11191
imp 11192 95
imp 114 10990
imp 11193 11194
all 11195
spec 131 10977 3739
spec 11196 3045 11197
spec 11189 3045 11198
= 412 411
imp 11200 95
all 11201
imp 11202 95
= 10978 2299
imp 11204 95
all 11205
imp 11206 95
imp 6024 11207
imp 11203 11208
= 2267 2299
imp 11210 95
all 11211
imp 11212 95
imp 114 11213
imp 11203 11214
all 11215
= 2267 154
imp 11217 95
all 11218
imp 11219 95
imp 114 11220
imp 3408 11221
all 11222
all 11223
spec 163 411 3739
spec 11224 411 11225
spec 11216 2291 11226
spec 11209 1158 11227
spec 98 411 3739
mp 11203 11228 11229
mp 5819 11230 3739
mp 10982 11199 11231
= 3045 3045
= 2902 0
imp 11234 11187
spec 116 3045 3739
spec 11235 3045 11236
refl 3045
law 11238
mp 11233 11237 11239
mp 11178 11232 11240
mp 10982 11173 11241
mp 10894 10976 11242
mp 10745 10888 11243
mp 427 11244 3739
mp 5713 11245 3739
mp 7399 11246 3739
mp 10741 11247 3739
mp 10693 10730 11248
mp 8125 10689 11249
subst 7446 409 473 8119 11250
intro 11251
mp 7399 3739 3739
intro 11253
intro 11254
mp 7401 3739 11255
intro 11256
dne 11257
mp 7399 11252 11258
intro 11259
mp 5713 3739 3739
intro 11261
intro 11262
mp 7401 3739 11263
intro 11264
dne 11265
mp 5713 11260 11266
intro 11267
mp 7402 3739 3739
intro 11269
intro 11270
mp 7404 3739 11271
intro 11272
dne 11273
mp 7402 11268 11274
intro 11275
mp 427 3739 3739
intro 11277
intro 11278
mp 7404 3739 11279
intro 11280
dne 11281
mp 427 11276 11282
intro 11283
mp 7405 11284 3739
mp 7441 3739 11285
intro 11286
gen 11287
mp 7407 3739 11288
intro 11289
dne 11290
mp 7436 3739 11291
intro 11292
gen 11293
mp 7410 3739 11294
intro 11295
dne 11296
mp 7431 3739 11297
intro 11298
gen 11299
mp 7413 7426 11300
intro 11301
dne 11302
intro 11303
mp 7306 3739 3739
intro 11305
intro 11306
mp 7308 3739 11307
intro 11308
dne 11309
mp 7306 11304 11310
intro 11311
mp 7263 3739 3739
intro 11313
intro 11314
mp 7308 3739 11315
intro 11316
dne 11317
mp 7263 11312 11318
intro 11319
mp 7309 3739 3739
intro 11321
intro 11322
mp 7311 3739 11323
intro 11324
dne 11325
mp 7309 11320 11326
intro 11327
mp 7311 3739 11279
intro 11329
dne 11330
mp 427 11328 11331
intro 11332
mp 7312 11333 3739
mp 7391 3739 11334
intro 11335
gen 11336
mp 7314 3739 11337
intro 11338
dne 11339
mp 7386 3739 11340
intro 11341
gen 11342
mp 7317 3739 11343
intro 11344
dne 11345
mp 5102 3739 11346
intro 11347
gen 11348
mp 7320 7382 11349
intro 11350
dne 11351
intro 11352
intro 11353
intro 11354
intro 11355
intro 11356
intro 11357
intro 11358
intro 11359
intro 11360
intro 11361
intro 11362
gen 11363
gen 11364
gen 11365
gen 11366
gen 11367
gen 11368
mp 3693 7247 11369
intro 11370
all 377
imp 11372 95
= 2529 374
imp 11374 95
all 11375
imp 11376 95
= 153 2459
imp 11378 95
all 11379
imp 11380 95
+ 2459 0
= 11382 8
imp 11383 95
all 11384
imp 11385 95
= 153 8
imp 11387 95
all 11388
imp 11389 95
imp 11386 11390
imp 11381 11391
* 409 118
+ 11393 0
= 11394 20
imp 11395 95
all 11396
imp 11397 95
= 11394 8
imp 11399 95
all 11400
imp 11401 95
imp 114 11402
imp 11398 11403
all 11404
spec 131 76 3739
spec 11405 75 11406
spec 11392 118 11407
= 119 118
imp 11409 95
all 11410
imp 11411 95
= 134 133
imp 11413 95
all 11414
imp 11415 95
= 153 2469
imp 11417 95
all 11418
imp 11419 95
imp 114 11420
imp 11416 11421
= 2557 409
imp 11423 95
all 11424
imp 11425 95
* 409 20
+ 11427 0
* 409 8
= 11428 11429
imp 11430 95
all 11431
imp 11432 95
imp 114 11433
imp 11426 11434
all 11435
= 1227 118
imp 11437 95
all 11438
imp 11439 95
+ 5048 0
= 11441 154
imp 11442 95
all 11443
imp 11444 95
imp 114 11445
imp 11440 11446
all 11447
all 11448
spec 163 20 3739
spec 11449 20 11450
spec 11436 0 11451
spec 11422 8 11452
spec 98 20 3739
mp 11412 11453 11454
mp 210 11455 3739
mp 11377 11408 11456
imp 3538 197
imp 2474 95
all 11459
imp 11460 95
imp 721 11461
imp 11462 95
imp 11458 11463
imp 11464 95
all 2472
imp 11466 95
imp 11465 11467
= 349 549
imp 11469 95
imp 348 11470
imp 11471 95
imp 11472 95
all 11473
imp 11474 95
imp 396 11475
imp 11476 95
imp 392 11477
imp 11478 95
all 11470
imp 11480 95
imp 11479 11481
all 11482
spec 2505 118 3739
spec 11483 20 11484
spec 11468 8 11485
mp 386 11486 3739
mp 11373 11457 11487
intro 11488
mp 2534 3739 11489
= 511 133
imp 11491 95
all 11492
imp 11493 95
spec 187 118 3739
= 511 154
imp 11496 95
all 11497
imp 11498 95
= 472 152
imp 11500 95
all 11501
imp 11502 95
imp 11390 2854
imp 11503 11504
= 5331 20
imp 11506 95
all 11507
imp 11508 95
= 5331 8
imp 11510 95
all 11511
imp 11512 95
imp 114 11513
imp 11509 11514
all 11515
spec 131 292 3739
spec 11516 76 11517
spec 11505 118 11518
* 118 174
+ 11520 0
= 11521 154
imp 11522 95
all 11523
imp 11524 95
= 511 11520
imp 11526 95
all 11527
imp 11528 95
* 133 292
= 472 11530
imp 11531 95
all 11532
imp 11533 95
+ 11530 0
= 11535 8
imp 11536 95
all 11537
imp 11538 95
imp 11539 2854
imp 11534 11540
spec 11516 2519 11517
spec 11541 76 11542
* 133 9
= 472 11544
imp 11545 95
all 11546
imp 11547 95
imp 11465 11548
imp 721 11549
= 5331 2519
imp 11551 95
all 11552
imp 11553 95
imp 11479 11554
imp 396 11555
all 11556
spec 2527 118 3739
spec 11557 20 11558
spec 11550 8 11559
mp 369 11560 3739
mp 386 11561 3739
mp 11529 11543 11562
= 11535 2469
imp 11564 95
all 11565
imp 11566 95
imp 4027 11567
imp 11416 11568
spec 11436 9 11451
spec 11569 0 11570
mp 11412 11571 11454
imp 210 95
spec 241 8 6571
mp 11573 11574 3739
mp 192 11572 11575
mp 11525 11563 11576
mp 11499 11519 11577
mp 2533 11578 3739
mp 11494 11495 11579
intro 11580
dne 11581
intro 11582
mp 2535 11490 11583
intro 11584
intro 11585
intro 11586
gen 11587
gen 11588
gen 11589
gen 11590
mp 2544 11371 11591
intro 11592
mp 397 3739 3739
intro 11594
intro 11595
mp 399 3739 11596
intro 11597
dne 11598
mp 396 11599 3739
+ 8 374
s 11601
+ 11602 0
= 11603 11520
imp 11604 95
all 11605
imp 11606 95
= 511 11602
imp 11608 95
all 11609
imp 11610 95
+ 20 2459
s 11612
= 472 11613
imp 11614 95
all 11615
imp 11616 95
+ 11613 0
= 11618 8
imp 11619 95
all 11620
imp 11621 95
imp 11622 2854
imp 11617 11623
+ 0 75
s 11625
spec 11516 11626 11517
spec 11624 2519 11627
= 292 11626
= 510 0
imp 11630 2854
spec 116 292 3739
spec 11631 11626 11632
= 510 199
= 133 0
= 798 0
+ 0 6067
= 0 11601
= 11601 11
refl 11625
law 11640
subst 11639 75 6067 6087 11641
subst 11638 11625 11637 11642 11641
+ 6067 0
+ 6069 0
+ 0 6069
= 11645 11646
spec 18 6067 3739
spec 11647 0 11648
= 798 16
refl 349
law 11651
subst 11650 75 6067 6087 11652
subst 11636 11644 11637 11649 11653
subst 11636 11637 11625 11643 11654
= 0 798
subst 11656 349 118 3739 11652
subst 11635 349 11625 11655 11657
refl 292
law 11659
subst 11634 118 11625 11658 11660
mp 11629 11633 11661
mp 11611 11628 11662
+ 118 374
+ 11664 0
= 11665 11520
imp 11666 95
all 11667
imp 11668 95
= 11603 11664
imp 11670 95
all 11671
imp 11672 95
+ 133 2459
= 11618 11674
imp 11675 95
all 11676
imp 11677 95
+ 11674 0
= 11679 8
imp 11680 95
all 11681
imp 11682 95
imp 11683 11622
imp 11678 11684
+ 118 7387
s 11686
+ 11687 0
= 11688 20
imp 11689 95
all 11690
imp 11691 95
= 11688 8
imp 11693 95
all 11694
imp 11695 95
imp 114 11696
imp 11692 11697
all 11698
+ 20 75
spec 131 11626 3739
spec 11699 11700 11701
spec 11685 2519 11702
= 375 374
imp 11704 95
all 11705
imp 11706 95
= 175 133
imp 11708 95
all 11709
imp 11710 95
+ 133 8
= 11618 11712
imp 11713 95
all 11714
imp 11715 95
imp 11386 11716
imp 11711 11717
s 2269
+ 11719 0
= 11720 828
imp 11721 95
all 11722
imp 11723 95
imp 114 11724
imp 2458 11725
all 11726
spec 2517 0 3739
spec 2516 20 11728
spec 11727 75 11729
spec 11718 75 11730
mp 348 11731 3739
spec 98 75 3739
mp 11707 11732 11733
mp 11673 11703 11734
= 11700 2519
= 11664 0
imp 11737 11683
spec 116 11700 3739
spec 11738 2519 11739
+ 6067 20
= 0 11520
= 11520 0
* 20 10638
+ 57 20
* 118 11745
= 11746 0
+ 20 6067
+ 0 118
= 119 11749
spec 18 20 3739
spec 11750 6067 11751
* 20 57
+ 11753 75
* 118 57
+ 11755 374
= 11756 0
= 11664 119
refl 11700
law 11759
subst 11758 75 6067 6087 11760
+ 0 374
= 11756 11762
spec 59 20 3739
refl 11754
law 11765
subst 11763 11753 20 11764 11766
subst 11757 11700 11748 11761 11767
* 118 254
+ 11755 638
= 11769 11770
* 133 11
* 133 0
+ 2469 11773
= 11772 11774
all 11775
spec 80 20 3739
spec 11776 57 11777
spec 11771 8 11778
subst 11747 11754 11748 11768 11779
subst 11747 11748 11741 11752 11780
= 11520 638
= 174 0
+ 8 57
= 28 45
spec 18 8 3739
spec 11785 57 11786
+ 20 57
= 0 11788
= 11788 0
+ 8 1
s 11791
+ 20 1
s 11793
= 11794 199
add0 8
law 11796
refl 11792
law 11798
subst 11795 11791 8 11797 11799
addS 8 1
law 11801
subst 11790 11792 9 11800 11802
refl 11784
law 11804
subst 11789 11784 9 11803 11805
subst 11783 11784 10638 11787 11806
refl 2519
law 11808
subst 11782 9 10638 11807 11809
subst 11743 11744 11741 11781 11810
subst 11742 2519 11741 11811 11809
subst 11737 11748 11741 11752 11761
subst 11737 11741 2519 11812 11813
mp 11736 11740 11814
mp 11669 11735 11815
mp 11607 11663 11816
intro 11817
mp 350 3739 3739
intro 11819
intro 11820
mp 352 3739 11821
intro 11822
dne 11823
mp 350 11818 11824
intro 11825
mp 348 3739 3739
intro 11827
intro 11828
mp 352 3739 11829
intro 11830
dne 11831
mp 348 11826 11832
intro 11833
mp 353 11834 3739
mp 11529 3739 11835
intro 11836
gen 11837
mp 355 11600 11838
intro 11839
dne 11840
intro 11841
intro 11842
gen 11843
gen 11844
gen 11845
mp 2528 11593 11846
intro 11847
+ 510 20
+ 11849 0
= 11850 141
imp 11851 95
all 11852
imp 11853 95
= 2508 11849
imp 11855 95
all 11856
imp 11857 95
s 1156
+ 11859 0
+ 471 118
= 11860 11861
imp 11862 95
all 11863
imp 11864 95
+ 11861 0
= 11866 8
imp 11867 95
all 11868
imp 11869 95
= 11860 8
imp 11871 95
all 11872
imp 11873 95
imp 11870 11874
imp 11865 11875
+ 549 133
s 11877
+ 11878 0
= 11879 20
imp 11880 95
all 11881
imp 11882 95
= 11879 8
imp 11884 95
all 11885
imp 11886 95
imp 114 11887
imp 11883 11888
all 11889
+ 292 8
s 141
spec 131 11892 3739
spec 11890 11891 11893
spec 11876 28 11894
= 11892 11891
= 2507 0
imp 11897 11874
spec 116 11892 3739
spec 11898 11891 11899
= 0 11849
s 134
= 511 11902
spec 14 118 3739
spec 11903 8 11904
refl 11891
law 11906
subst 11901 11891 11892 11905 11907
mp 11896 11900 11908
mp 11858 11895 11909
= 11866 11712
imp 11911 95
all 11912
imp 11913 95
imp 127 11914
imp 1579 11915
= 5331 409
imp 11917 95
all 11918
imp 11919 95
+ 550 20
+ 11921 0
= 11922 828
imp 11923 95
all 11924
imp 11925 95
imp 114 11926
imp 11920 11927
all 11928
= 1220 118
imp 11930 95
all 11931
imp 11932 95
+ 513 20
+ 11934 0
= 11935 141
imp 11936 95
all 11937
imp 11938 95
imp 114 11939
imp 11933 11940
all 11941
all 11942
spec 150 292 3739
spec 11943 20 11944
spec 11929 8 11945
spec 11916 0 11946
mp 1883 11947 3739
mp 114 11948 3739
mp 11854 11910 11949
intro 11950
intro 11951
gen 11952
gen 11953
gen 11954
gen 11955
mp 2518 11848 11956
intro 11957
imp 2430 95
all 11959
imp 364 2550
= 2438 409
imp 11962 95
all 11963
imp 11964 95
imp 11965 95
imp 240 11966
imp 11967 95
imp 396 11968
imp 11969 95
imp 11961 11970
imp 11971 95
imp 11972 95
all 11973
imp 11974 95
spec 2453 20 3739
spec 11975 8 11976
spec 377 0 3739
imp 3538 363
= 11382 409
imp 11980 95
imp 2468 11981
imp 11982 95
imp 11983 95
all 11984
imp 11985 95
imp 721 11986
imp 11987 95
imp 11979 11988
imp 11989 95
imp 3538 2550
+ 11773 8
= 11992 409
imp 11993 95
all 11994
imp 11995 95
imp 11996 95
imp 373 11997
imp 11998 95
imp 721 11999
imp 12000 95
imp 11991 12001
imp 12002 95
imp 12003 376
imp 11990 12004
imp 1225 364
= 254 409
imp 12007 95
all 12008
imp 12009 95
= 10 549
imp 12011 95
all 12012
imp 12013 95
= 11428 549
imp 12015 95
imp 12014 12016
imp 12017 95
imp 12018 95
all 12019
imp 12020 95
imp 12010 12021
imp 12022 95
imp 12006 12023
imp 12024 95
= 0 409
imp 1225 12026
+ 2607 8
= 12028 549
imp 12029 95
all 12030
imp 12031 95
imp 12032 95
imp 2468 12033
imp 12034 95
imp 12010 12035
imp 12036 95
imp 12027 12037
imp 12038 95
imp 12039 2471
imp 12025 12040
all 12041
= 375 512
imp 12043 95
imp 373 12044
imp 12045 95
imp 12046 95
all 12047
imp 12048 95
imp 369 12049
imp 12050 95
imp 365 12051
imp 12052 95
= 0 549
imp 363 12054
= 2419 512
imp 12056 95
all 12057
imp 12058 95
imp 12059 95
imp 348 12060
imp 12061 95
imp 369 12062
imp 12063 95
imp 12055 12064
imp 12065 95
imp 12066 11469
imp 12053 12067
all 12068
all 12069
spec 2499 118 3739
spec 12070 20 12071
spec 12042 8 12072
spec 12005 0 12073
mp 386 12074 3739
mp 2430 12075 3739
mp 350 11978 12076
intro 12077
mp 11373 3739 12078
intro 12079
gen 12080
mp 11960 11977 12081
intro 12082
dne 12083
intro 12084
gen 12085
gen 12086
gen 12087
mp 2506 11958 12088
intro 12089
imp 363 95
imp 12003 379
imp 11990 12092
imp 721 12093
imp 12039 2474
imp 12025 12095
imp 12010 12096
all 12097
imp 12066 11472
imp 12053 12099
imp 369 12100
all 12101
all 12102
spec 2493 118 3739
spec 12103 20 12104
spec 12098 8 12105
spec 12094 0 12106
= 1 20
imp 12108 95
= 5 118
imp 12110 95
all 12111
imp 12112 95
spec 6621 20 6622
spec 103 20 3739
mp 12113 12114 12115
subst 197 1 20 3739 4573
mp 363 3739 12117
intro 12118
mp 12109 12116 12119
mp 369 12107 12120
mp 386 12121 3739
mp 2430 12122 3739
mp 352 12123 11821
intro 12124
dne 12125
mp 350 3739 12126
intro 12127
mp 2418 3739 3739
intro 12129
intro 12130
mp 2429 3739 12131
intro 12132
dne 12133
mp 363 12134 3739
spec 6 0 3739
= 374 0
* 1 8
spec 55 8 3739
= 374 6124
refl 75
law 12141
subst 12140 20 1 3739 12142
subst 12137 12138 1 12139 12143
subst 11650 75 1 12144 11652
subst 11636 5 0 12136 12145
subst 11636 0 118 12135 12146
mp 350 3739 12147
intro 12148
mp 12091 12128 12149
intro 12150
dne 12151
intro 12152
intro 12153
gen 12154
gen 12155
gen 12156
gen 12157
mp 2500 12090 12158
intro 12159
mp 383 3739 3739
intro 12161
intro 12162
mp 385 3739 12163
intro 12164
dne 12165
mp 369 12166 3739
= 798 133
imp 12168 95
imp 11711 12169
imp 12170 95
+ 11773 20
= 12172 409
imp 12173 95
all 12174
imp 12175 95
imp 12176 95
imp 11711 12177
imp 12178 95
imp 2458 12174
imp 12180 95
+ 7387 0
= 12182 549
imp 12183 95
imp 12014 12184
imp 12185 95
= 118 0
= 8 20
imp 12188 95
imp 12187 12189
+ 2459 8
= 12191 409
imp 12192 95
imp 860 12193
imp 12194 95
+ 7387 20
= 12196 549
imp 12197 95
imp 3427 12198
imp 12199 95
+ 11429 0
= 12201 549
imp 12202 95
imp 12014 12203
imp 12204 95
= 133 8
imp 12206 2477
imp 12207 95
imp 12205 12208
imp 12200 12209
= 511 512
imp 12211 95
all 12212
imp 12213 95
+ 7427 118
= 12215 512
imp 12216 95
imp 12214 12217
imp 12218 95
= 10 512
imp 12220 95
all 12221
imp 12222 95
+ 6105 0
= 12224 512
imp 12225 95
imp 12223 12226
imp 12227 95
= 409 8
imp 12187 95
imp 12229 12230
imp 12231 95
imp 12228 12232
imp 12219 12233
all 12234
= 548 473
imp 12236 95
all 12237
imp 12238 95
+ 7432 20
= 12240 473
imp 12241 95
imp 12239 12242
imp 12243 95
= 10 473
imp 12245 95
all 12246
imp 12247 95
+ 3379 0
= 12249 473
imp 12250 95
imp 12248 12251
imp 12252 95
= 549 8
imp 12254 2477
imp 12255 95
imp 12253 12256
imp 12244 12257
all 12258
all 12259
= 548 502
imp 12261 95
all 12262
imp 12263 95
+ 8120 20
= 12265 502
imp 12266 95
imp 12264 12267
imp 12268 95
= 10 502
imp 12270 95
all 12271
imp 12272 95
+ 4269 0
= 12274 502
imp 12275 95
imp 12273 12276
imp 12277 95
imp 12278 2479
imp 12269 12279
all 12280
all 12281
all 12282
= 2460 428
imp 12284 95
imp 2458 12285
imp 12286 95
= 2470 428
imp 12288 95
imp 2468 12289
imp 12290 95
imp 12291 2479
imp 12287 12292
all 12293
all 12294
all 12295
all 12296
spec 2486 409 3739
spec 12297 133 12298
spec 12283 118 12299
spec 12260 8 12300
spec 12235 0 12301
spec 12210 20 12302
mp 12195 12303 3739
mp 12181 12304 3739
mp 12188 3739 3739
intro 12306
intro 12307
mp 12190 12305 12308
intro 12309
dne 12310
subst 12186 8 20 12311 3739
intro 12312
mp 2458 3739 3739
mp 12173 12314 3739
intro 12315
mp 12181 12313 12316
mp 2464 3739 12317
intro 12318
gen 12319
mp 12175 3739 12320
intro 12321
dne 12322
intro 12323
mp 12176 3739 3739
intro 12325
intro 12326
mp 12178 3739 12327
intro 12328
dne 12329
mp 12176 12324 12330
intro 12331
mp 11711 3739 3739
intro 12333
intro 12334
mp 12178 3739 12335
intro 12336
dne 12337
mp 11711 12332 12338
intro 12339
= 8 133
imp 3538 12341
imp 721 12179
imp 12343 95
imp 12342 12344
mp 12343 3739 3739
intro 12346
intro 12347
mp 12345 3739 12348
intro 12349
dne 12350
mp 721 12351 3739
mp 12179 12340 12352
intro 12353
mp 376 3739 3739
intro 12355
intro 12356
mp 378 3739 12357
intro 12358
dne 12359
mp 376 12354 12360
intro 12361
mp 373 3739 3739
intro 12363
intro 12364
mp 378 3739 12365
intro 12366
dne 12367
mp 373 12362 12368
intro 12369
mp 379 12370 3739
mp 12171 3739 12371
intro 12372
gen 12373
mp 381 12167 12374
intro 12375
dne 12376
intro 12377
intro 12378
intro 12379
gen 12380
gen 12381
gen 12382
gen 12383
mp 2494 12160 12384
intro 12385
= 409 199
imp 12387 95
all 12388
spec 320 133 3739
= 254 292
imp 12391 95
all 12392
imp 12393 95
= 254 510
imp 12395 95
all 12396
imp 12397 95
= 511 8
imp 12399 95
all 12400
imp 12401 95
imp 12402 319
imp 12398 12403
spec 10623 174 10624
spec 12404 133 12405
imp 103 325
spec 181 1 3739
spec 12407 20 12408
mp 12113 12409 12115
mp 12394 12406 12410
intro 12314
intro 12412
mp 2463 3739 12413
intro 12414
dne 12415
mp 2458 12411 12416
mp 12010 12390 12417
= 133 20
imp 2475 95
imp 12419 12420
imp 12421 95
= 511 9
imp 12423 95
all 12424
imp 12425 95
* 199 133
+ 12427 118
= 12428 549
imp 12429 95
imp 12426 12430
imp 12431 95
* 199 20
+ 12433 8
= 12434 549
imp 12435 95
imp 179 12436
imp 12437 95
= 119 409
imp 12439 95
all 12440
imp 12441 95
= 2557 118
imp 12443 95
all 12444
imp 12445 95
= 1227 8
imp 12447 95
all 12448
imp 12449 95
= 11 549
imp 12451 95
all 12452
imp 12453 95
= 409 0
imp 12454 12455
imp 12450 12456
spec 220 133 3739
spec 12457 20 12458
= 548 174
imp 12460 95
all 12461
imp 12462 95
* 9 118
+ 12464 20
= 12465 512
+ 64 133
= 12467 512
imp 12468 725
imp 12466 12469
imp 12463 12470
+ 448 118
= 12472 473
+ 1522 409
= 12474 473
imp 12475 210
imp 12473 12476
imp 2024 12477
all 12478
* 292 8
+ 12480 133
= 12481 502
= 928 502
imp 12483 210
imp 12482 12484
imp 1690 12485
all 12486
all 12487
= 910 428
= 913 428
imp 12490 210
imp 12489 12491
imp 908 12492
all 12493
all 12494
all 12495
= 910 1158
= 913 1158
imp 12498 210
imp 12497 12499
imp 908 12500
all 12501
all 12502
all 12503
all 12504
spec 922 549 3739
spec 12505 0 12506
spec 12496 8 12507
spec 12488 118 12508
spec 12479 20 12509
spec 12471 133 12510
mp 179 12511 3739
mp 12435 12512 3739
mp 12429 12513 3739
mp 12446 12459 12514
= 472 174
imp 12516 95
all 12517
imp 12518 95
* 9 409
+ 12520 133
= 12521 512
+ 64 20
= 12523 512
imp 12524 12454
imp 12522 12525
imp 12519 12526
= 5331 292
imp 12528 95
all 12529
imp 12530 95
+ 448 409
= 12532 473
+ 1522 118
= 12534 473
imp 12535 210
imp 12533 12536
imp 12531 12537
all 12538
= 1220 510
imp 12540 95
all 12541
imp 12542 95
+ 12480 549
= 12544 502
imp 12545 12484
imp 12543 12546
all 12547
all 12548
spec 12496 118 12507
spec 12549 8 12550
spec 12539 133 12551
spec 12527 20 12552
mp 12426 12553 3739
mp 12429 12554 3739
mp 12435 12555 3739
mp 12442 12515 12556
mp 12419 3739 12557
+ 12427 8
= 12428 12559
+ 0 133
= 12561 45
imp 12562 12419
+ 0 409
= 12564 16
imp 12565 12229
all 12566
spec 49 118 3739
spec 12567 8 12568
spec 12563 12427 12569
= 12521 0
= 512 0
= 12465 12523
refl 133
law 12574
subst 12026 133 20 12557 12575
refl 12434
law 12577
subst 12573 20 133 12576 12578
= 0 12465
subst 12580 12434 549 3739 12578
subst 12572 12434 12559 12579 12581
subst 12571 549 12559 12582 3739
mp 12560 12570 12583
mp 2475 12558 12584
intro 12585
intro 12586
mp 12435 3739 3739
intro 12588
intro 12589
mp 12437 3739 12590
intro 12591
dne 12592
mp 12435 12587 12593
intro 12594
mp 179 3739 3739
intro 12596
intro 12597
mp 12437 3739 12598
intro 12599
dne 12600
mp 179 12595 12601
intro 12602
+ 6084 20
= 12604 512
imp 12605 95
imp 4027 12606
imp 12607 95
subst 12608 409 199 3739 3739
mp 12438 12603 12609
intro 12610
mp 12429 3739 3739
intro 12612
intro 12613
mp 12431 3739 12614
intro 12615
dne 12616
mp 12429 12611 12617
intro 12618
mp 12426 3739 3739
intro 12620
intro 12621
mp 12431 3739 12622
intro 12623
dne 12624
mp 12426 12619 12625
intro 12626
* 0 409
+ 12628 133
= 12629 512
imp 12630 95
imp 2854 12631
imp 12632 95
subst 12633 409 199 3739 3739
mp 12432 12627 12634
mp 12422 3739 12635
intro 12636
gen 12637
mp 12389 12418 12638
intro 12639
dne 12640
intro 12641
intro 12642
gen 12643
gen 12644
gen 12645
gen 12646
gen 12647
gen 12648
mp 2487 12386 12649
intro 12650
= 349 133
imp 12652 95
imp 348 12653
imp 12654 95
imp 12655 95
all 12656
imp 12657 95
imp 12658 95
all 12659
imp 12660 95
imp 319 12661
spec 361 8 3739
spec 12662 0 12663
mp 319 12664 6629
imp 11960 95
imp 12003 95
all 12667
imp 12668 95
spec 12667 0 3739
imp 379 12003
imp 2474 12039
all 12672
imp 11472 12066
all 12674
all 12675
spec 2434 118 3739
spec 12676 20 12677
spec 12673 8 12678
spec 12671 0 12679
mp 353 12680 3739
mp 2430 12670 12681
intro 12682
mp 12669 3739 12683
intro 12684
gen 12685
mp 355 3739 12686
intro 12687
dne 12688
mp 12666 3739 12689
intro 12690
gen 12691
mp 358 12665 12692
intro 12693
dne 12694
mp 2452 3739 12695
intro 12696
= 8 8
imp 197 12698
+ 65 20
= 12700 20
imp 12701 95
all 12702
imp 12703 95
imp 12704 95
imp 192 12705
imp 12706 95
imp 319 12707
imp 12708 95
imp 12699 12709
imp 12710 95
spec 2450 8 3739
refl 8
law 12713
intro 12714
mp 12699 3739 12715
imp 319 6619
spec 195 1 3739
spec 12717 0 12718
mp 319 12719 3739
refl 0
law 12721
subst 2757 0 1 3739 12722
mp 6618 12720 12723
intro 12724
dne 12725
intro 12726
mp 12708 12716 12727
intro 12728
mp 12711 12712 12729
intro 12730
mp 2452 3739 12731
intro 12732
mp 198 12697 12733
intro 12734
dne 12735
gen 12736
gen 12737
mp 2454 12651 12738
intro 12739
spec 12717 20 12718
= 254 174
imp 12742 95
all 12743
imp 12744 95
imp 192 319
imp 12745 12746
spec 10623 199 10624
spec 12747 20 12748
spec 12407 0 12408
mp 103 12750 6624
mp 325 12749 12751
mp 348 12752 11832
mp 369 12741 12753
refl 20
law 12755
subst 2417 20 1 3739 12756
mp 12108 12754 12757
intro 12758
dne 12759
intro 12760
mp 2418 3739 12761
mp 348 3739 11832
spec 2421 8 3739
mp 350 12764 11824
intro 12765
mp 2423 12763 12766
intro 12767
intro 12768
mp 2427 12762 12769
intro 12770
intro 12771
gen 12772
gen 12773
gen 12774
gen 12775
mp 2435 12740 12776
intro 12777
= 2415 0
* 411 2413
+ 12780 6868
= 12781 0
spec 3 2398 3739
subst 4567 2399 2398 12783 4803
subst 4577 2398 2399 12784 4803
subst 4568 4569 4569 4576 12785
subst 4568 4569 2399 4570 12786
+ 2398 6868
+ 2398 0
= 12788 12789
refl 12788
law 12791
subst 12790 6868 1 6887 12792
= 12781 6891
= 12780 2277
refl 12780
law 12796
subst 12795 2413 2395 3739 12797
refl 12781
law 12799
subst 12794 12780 2398 12798 12800
subst 12782 12788 2399 12793 12801
subst 12782 2399 2399 12787 12802
+ 2394 0
* 2285 12804
+ 12780 4579
= 12805 12806
spec 6911 2391 6912
spec 12807 1 12808
subst 12779 12781 2399 12803 12809
subst 4580 2395 2395 4788 4793
subst 12779 2415 2399 12810 12811
mp 2416 12778 12812
intro 12813
= 2413 0
* 411 2411
+ 12816 6868
= 12817 0
= 0 2395
spec 3 2394 3739
subst 12819 2395 2394 12820 4788
subst 4589 2394 2395 12821 4788
subst 4581 4582 4582 4588 12822
subst 4581 4582 2395 4583 12823
+ 2394 6868
= 12825 12804
refl 12825
law 12827
subst 12826 6868 1 6887 12828
= 12817 6891
= 12816 2277
refl 12816
law 12832
subst 12831 2411 2391 3739 12833
refl 12817
law 12835
subst 12830 12816 2394 12834 12836
subst 12818 12825 2395 12829 12837
subst 12818 2395 2395 12824 12838
* 2285 6977
+ 12816 4579
= 12840 12841
spec 6911 2387 6912
spec 12842 1 12843
subst 12815 12817 2395 12839 12844
subst 4591 2391 2391 4773 4778
subst 12815 2413 2395 12845 12846
mp 2414 12814 12847
intro 12848
= 2411 0
+ 6957 6868
= 12851 0
subst 4600 2390 2391 6970 4773
subst 4592 4593 4593 4599 12853
subst 4592 4593 2391 4594 12854
+ 2390 6868
= 12856 6977
refl 12856
law 12858
subst 12857 6868 1 6887 12859
= 12851 6891
refl 12851
law 12862
subst 12861 6957 2390 6987 12863
subst 12852 12856 2391 12860 12864
subst 12852 2391 2391 12855 12865
spec 6996 1 6997
subst 12850 12851 2391 12866 12867
subst 4602 2387 2387 4758 4763
subst 12850 2411 2391 12868 12869
mp 2412 12849 12870
intro 12871
= 2409 0
* 411 2407
+ 12874 6868
= 12875 0
= 0 2387
spec 3 2386 3739
subst 12877 2387 2386 12878 4758
subst 4611 2386 2387 12879 4758
subst 4603 4604 4604 4610 12880
subst 4603 4604 2387 4605 12881
+ 2386 6868
= 12883 6993
refl 12883
law 12885
subst 12884 6868 1 6887 12886
= 12875 6891
= 12874 2277
refl 12874
law 12890
subst 12889 2407 2383 3739 12891
refl 12875
law 12893
subst 12888 12874 2386 12892 12894
subst 12876 12883 2387 12887 12895
subst 12876 2387 2387 12882 12896
+ 2382 0
* 2285 12898
+ 12874 4579
= 12899 12900
spec 6911 2379 6912
spec 12901 1 12902
subst 12873 12875 2387 12897 12903
subst 4613 2383 2383 4743 4748
subst 12873 2409 2387 12904 12905
mp 2410 12872 12906
intro 12907
= 2407 0
* 411 2405
+ 12910 6868
= 12911 0
= 0 2383
spec 3 2382 3739
subst 12913 2383 2382 12914 4743
subst 4622 2382 2383 12915 4743
subst 4614 4615 4615 4621 12916
subst 4614 4615 2383 4616 12917
+ 2382 6868
= 12919 12898
refl 12919
law 12921
subst 12920 6868 1 6887 12922
= 12911 6891
= 12910 2277
refl 12910
law 12926
subst 12925 2405 2379 3739 12927
refl 12911
law 12929
subst 12924 12910 2382 12928 12930
subst 12912 12919 2383 12923 12931
subst 12912 2383 2383 12918 12932
+ 2378 0
* 2285 12934
+ 12910 4579
= 12935 12936
spec 6911 2375 6912
spec 12937 1 12938
subst 12909 12911 2383 12933 12939
subst 4624 2379 2379 4728 4733
subst 12909 2407 2383 12940 12941
mp 2408 12908 12942
intro 12943
= 2405 0
* 411 2403
+ 12946 6868
= 12947 0
= 0 2379
spec 3 2378 3739
subst 12949 2379 2378 12950 4728
subst 4633 2378 2379 12951 4728
subst 4625 4626 4626 4632 12952
subst 4625 4626 2379 4627 12953
+ 2378 6868
= 12955 12934
refl 12955
law 12957
subst 12956 6868 1 6887 12958
= 12947 6891
= 12946 2277
refl 12946
law 12962
subst 12961 2403 2375 3739 12963
refl 12947
law 12965
subst 12960 12946 2378 12964 12966
subst 12948 12955 2379 12959 12967
subst 12948 2379 2379 12954 12968
* 2285 7017
+ 12946 4579
= 12970 12971
spec 6911 2295 6912
spec 12972 1 12973
subst 12945 12947 2379 12969 12974
subst 4635 2375 2375 4713 4718
subst 12945 2405 2379 12975 12976
mp 2406 12944 12977
intro 12978
= 2403 0
* 411 2401
+ 12981 6868
= 12982 0
= 0 2375
spec 3 2374 3739
subst 12984 2375 2374 12985 4713
subst 4644 2374 2375 12986 4713
subst 4636 4637 4637 4643 12987
subst 4636 4637 2375 4638 12988
+ 2374 6868
= 12990 7017
refl 12990
law 12992
subst 12991 6868 1 6887 12993
= 12982 6891
= 12981 2277
refl 12981
law 12997
subst 12996 2401 2295 3739 12998
refl 12982
law 13000
subst 12995 12981 2374 12999 13001
subst 12983 12990 2375 12994 13002
subst 12983 2375 2375 12989 13003
* 2285 7068
+ 12981 4579
= 13005 13006
spec 6911 2285 6912
spec 13007 1 13008
subst 12980 12982 2375 13004 13009
subst 4646 2295 2295 4698 4703
subst 12980 2403 2375 13010 13011
mp 2404 12979 13012
intro 13013
= 2401 0
* 411 4668
+ 13016 6868
= 13017 0
= 0 2295
spec 3 2294 3739
subst 13019 2295 2294 13020 4698
subst 4655 2294 2295 13021 4698
subst 4647 4648 4648 4654 13022
subst 4647 4648 2295 4649 13023
+ 2294 6868
= 13025 7068
refl 13025
law 13027
subst 13026 6868 1 6887 13028
= 13017 6891
= 13016 2277
refl 13016
law 13032
subst 13031 4668 2285 4669 13033
refl 13017
law 13035
subst 13030 13016 2294 13034 13036
subst 13018 13025 2295 13029 13037
subst 13018 2295 2295 13024 13038
* 2285 7121
+ 13016 4579
= 13040 13041
spec 6911 57 6912
spec 13042 1 13043
subst 13015 13017 2295 13039 13044
subst 4657 2285 2285 4683 4688
subst 13015 2401 2295 13045 13046
mp 2402 13014 13047
intro 13048
= 2397 0
* 411 2393
+ 13051 7046
= 13052 0
subst 4567 2399 2399 4803 4803
+ 2398 7046
= 13055 12789
refl 13055
law 13057
subst 13056 7046 1 7053 13058
= 13052 7057
= 13051 2277
refl 13051
law 13062
subst 13061 2393 2395 3739 13063
refl 13052
law 13065
subst 13060 13051 2398 13064 13066
subst 13053 13055 2399 13059 13067
subst 13053 2399 2399 13054 13068
+ 2370 0
+ 2295 13070
+ 13051 5
= 13071 13072
+ 2294 8
+ 13074 13070
+ 13051 11
= 13075 13076
all 13077
+ 13074 2267
+ 2285 20
* 411 13080
+ 13081 11
= 13079 13082
all 13083
all 13084
spec 2275 2285 3739
spec 13085 2365 13086
spec 13078 1 13087
spec 13073 1 13088
subst 13050 13052 2399 13069 13089
subst 4808 2371 2371 4988 4993
= 2397 4995
subst 13092 2295 2295 4698 4993
subst 13050 2397 2397 13091 13093
subst 13050 2397 2399 13090 13094
mp 2400 13049 13095
intro 13096
= 2393 0
* 411 2389
+ 13099 7046
= 13100 0
subst 12819 2395 2395 4788 4788
+ 2394 7046
= 13103 12804
refl 13103
law 13105
subst 13104 7046 1 7053 13106
= 13100 7057
= 13099 2277
refl 13099
law 13110
subst 13109 2389 2391 3739 13111
refl 13100
law 13113
subst 13108 13099 2394 13112 13114
subst 13101 13103 2395 13107 13115
subst 13101 2395 2395 13102 13116
+ 2364 0
+ 2285 13118
+ 13099 5
= 13119 13120
+ 2284 8
+ 13122 13118
+ 13099 11
= 13123 13124
all 13125
+ 13122 2267
* 411 11745
+ 13128 11
= 13127 13129
all 13130
all 13131
spec 2275 57 3739
spec 13132 2359 13133
spec 13126 1 13134
spec 13121 1 13135
subst 13098 13100 2395 13117 13136
= 2393 4661
refl 2393
law 13139
subst 13138 2365 2365 4973 13140
+ 0 2365
= 2393 13142
subst 13143 2285 2285 4683 13140
subst 13098 2393 2393 13141 13144
subst 13098 2393 2395 13137 13145
mp 2396 13097 13146
intro 13147
= 2389 0
+ 6777 2359
= 13150 0
+ 1 2348
* 411 13152
+ 13153 2283
= 13154 0
+ 2353 411
= 13156 0
* 411 2385
+ 13158 1
= 13159 0
subst 6968 2391 2391 4773 4773
= 2391 6977
subst 13162 1 1 4573 4773
= 13159 2
= 13158 2277
refl 13158
law 13166
subst 13165 2385 2387 3739 13167
refl 13159
law 13169
subst 13164 13158 2390 13168 13170
subst 13160 2391 2391 13163 13171
subst 13160 2391 2391 13161 13172
spec 2281 2348 3739
subst 13157 13159 2391 13173 13174
+ 2353 2283
+ 2353 0
= 13176 13177
= 0 411
refl 411
law 13180
subst 13179 411 2283 6847 13181
refl 13176
law 13183
subst 13178 2283 411 13182 13184
+ 0 2283
= 13154 13186
= 13153 2277
spec 6 2348 3739
refl 13153
law 13190
subst 13188 13152 2348 13189 13191
refl 13154
law 13193
subst 13187 13153 2353 13192 13194
subst 13155 13176 13156 13185 13195
subst 13155 13156 2391 13175 13196
+ 6777 13177
+ 13153 254
= 13198 13199
+ 6776 8
+ 13201 13177
+ 13153 11
= 13202 13203
all 13204
+ 13201 2267
+ 1 20
* 411 13207
+ 13208 11
= 13206 13209
all 13210
all 13211
spec 2275 1 3739
spec 13212 2348 13213
spec 13205 57 13214
spec 13200 57 13215
subst 13151 13154 2391 13197 13216
+ 6777 0
= 13150 13218
refl 13150
law 13220
subst 13219 2359 2359 4958 13221
+ 0 2359
= 2389 13223
refl 2389
law 13225
subst 13224 57 6777 6856 13226
subst 13149 13150 13150 13222 13227
subst 13149 13150 2391 13217 13228
mp 2392 13148 13229
intro 13230
= 2385 0
+ 2348 6777
= 13233 0
+ 2337 1
* 411 13235
+ 13236 2283
= 13237 0
+ 2342 411
= 13239 0
* 411 2381
+ 13241 1
= 13242 0
subst 12877 2387 2387 4758 4758
= 2387 6993
subst 13245 1 1 4573 4758
= 13242 2
= 13241 2277
refl 13241
law 13249
subst 13248 2381 2383 3739 13250
refl 13242
law 13252
subst 13247 13241 2386 13251 13253
subst 13243 2387 2387 13246 13254
subst 13243 2387 2387 13244 13255
spec 2281 2337 3739
subst 13240 13242 2387 13256 13257
+ 2342 2283
+ 2342 0
= 13259 13260
refl 13259
law 13262
subst 13261 2283 411 13182 13263
= 13237 13186
= 13236 2277
spec 3 2337 3739
refl 13236
law 13268
subst 13266 13235 2337 13267 13269
refl 13237
law 13271
subst 13265 13236 2342 13270 13272
subst 13238 13259 13239 13264 13273
subst 13238 13239 2387 13258 13274
+ 2348 6803
+ 13236 254
= 13276 13277
+ 2342 8
+ 13279 6803
+ 13236 11
= 13280 13281
all 13282
+ 13279 2267
+ 2337 20
* 411 13285
+ 13286 11
= 13284 13287
all 13288
all 13289
spec 2275 2337 3739
spec 13290 1 13291
spec 13283 57 13292
spec 13278 57 13293
subst 13234 13237 2387 13275 13294
+ 2348 0
= 2385 13296
refl 2385
law 13298
subst 13297 57 6777 6856 13299
= 2385 2261
subst 13301 2348 2348 4943 13299
subst 13232 2385 13233 13300 13302
subst 13232 13233 2387 13295 13303
mp 2388 13231 13304
intro 13305
= 2381 0
+ 2337 6777
= 13308 0
+ 2326 1
* 411 13310
+ 13311 2283
= 13312 0
+ 2331 411
= 13314 0
* 411 2377
+ 13316 1
= 13317 0
subst 12913 2383 2383 4743 4743
= 2383 12898
subst 13320 1 1 4573 4743
= 13317 2
= 13316 2277
refl 13316
law 13324
subst 13323 2377 2379 3739 13325
refl 13317
law 13327
subst 13322 13316 2382 13326 13328
subst 13318 2383 2383 13321 13329
subst 13318 2383 2383 13319 13330
spec 2281 2326 3739
subst 13315 13317 2383 13331 13332
+ 2331 2283
+ 2331 0
= 13334 13335
refl 13334
law 13337
subst 13336 2283 411 13182 13338
= 13312 13186
= 13311 2277
spec 3 2326 3739
refl 13311
law 13343
subst 13341 13310 2326 13342 13344
refl 13312
law 13346
subst 13340 13311 2331 13345 13347
subst 13313 13334 13314 13339 13348
subst 13313 13314 2383 13333 13349
+ 2337 6803
+ 13311 254
= 13351 13352
+ 2331 8
+ 13354 6803
+ 13311 11
= 13355 13356
all 13357
+ 13354 2267
+ 2326 20
* 411 13360
+ 13361 11
= 13359 13362
all 13363
all 13364
spec 2275 2326 3739
spec 13365 1 13366
spec 13358 57 13367
spec 13353 57 13368
subst 13309 13312 2383 13350 13369
+ 2337 0
= 2381 13371
refl 2381
law 13373
subst 13372 57 6777 6856 13374
= 2381 2261
subst 13376 2337 2337 4928 13374
subst 13307 2381 13308 13375 13377
subst 13307 13308 2383 13370 13378
mp 2384 13306 13379
intro 13380
= 2377 0
+ 2326 6777
= 13383 0
+ 2315 1
* 411 13385
+ 13386 2283
= 13387 0
+ 2320 411
= 13389 0
* 411 2373
+ 13391 1
= 13392 0
subst 12949 2379 2379 4728 4728
= 2379 12934
subst 13395 1 1 4573 4728
= 13392 2
= 13391 2277
refl 13391
law 13399
subst 13398 2373 2375 3739 13400
refl 13392
law 13402
subst 13397 13391 2378 13401 13403
subst 13393 2379 2379 13396 13404
subst 13393 2379 2379 13394 13405
spec 2281 2315 3739
subst 13390 13392 2379 13406 13407
+ 2320 2283
+ 2320 0
= 13409 13410
refl 13409
law 13412
subst 13411 2283 411 13182 13413
= 13387 13186
= 13386 2277
spec 3 2315 3739
refl 13386
law 13418
subst 13416 13385 2315 13417 13419
refl 13387
law 13421
subst 13415 13386 2320 13420 13422
subst 13388 13409 13389 13414 13423
subst 13388 13389 2379 13408 13424
+ 2326 6803
+ 13386 254
= 13426 13427
+ 2320 8
+ 13429 6803
+ 13386 11
= 13430 13431
all 13432
+ 13429 2267
+ 2315 20
* 411 13435
+ 13436 11
= 13434 13437
all 13438
all 13439
spec 2275 2315 3739
spec 13440 1 13441
spec 13433 57 13442
spec 13428 57 13443
subst 13384 13387 2379 13425 13444
+ 2326 0
= 2377 13446
refl 2377
law 13448
subst 13447 57 6777 6856 13449
= 2377 2261
subst 13451 2326 2326 4913 13449
subst 13382 2377 13383 13450 13452
subst 13382 13383 2379 13445 13453
mp 2380 13381 13454
intro 13455
= 2373 0
+ 2315 6777
= 13458 0
+ 2289 1
* 411 13460
+ 13461 2283
= 13462 0
+ 2309 411
= 13464 0
* 411 2293
+ 13466 1
= 13467 0
subst 12984 2375 2375 4713 4713
= 2375 7017
subst 13470 1 1 4573 4713
= 13467 2
= 13466 2277
refl 13466
law 13474
subst 13473 2293 2295 3739 13475
refl 13467
law 13477
subst 13472 13466 2374 13476 13478
subst 13468 2375 2375 13471 13479
subst 13468 2375 2375 13469 13480
spec 2281 2289 3739
subst 13465 13467 2375 13481 13482
+ 2309 2283
+ 2309 0
= 13484 13485
refl 13484
law 13487
subst 13486 2283 411 13182 13488
= 13462 13186
= 13461 2277
spec 3 2289 3739
refl 13461
law 13493
subst 13491 13460 2289 13492 13494
refl 13462
law 13496
subst 13490 13461 2309 13495 13497
subst 13463 13484 13464 13489 13498
subst 13463 13464 2375 13483 13499
+ 2315 6803
+ 13461 254
= 13501 13502
+ 2309 8
+ 13504 6803
+ 13461 11
= 13505 13506
all 13507
+ 13504 2267
+ 2289 20
* 411 13510
+ 13511 11
= 13509 13512
all 13513
all 13514
spec 2275 2289 3739
spec 13515 1 13516
spec 13508 57 13517
spec 13503 57 13518
subst 13459 13462 2375 13500 13519
+ 2315 0
= 2373 13521
refl 2373
law 13523
subst 13522 57 6777 6856 13524
= 2373 2261
subst 13526 2315 2315 4898 13524
subst 13457 2373 13458 13525 13527
subst 13457 13458 2375 13520 13528
mp 2376 13456 13529
intro 13530
= 2369 0
* 411 2367
+ 13533 6868
= 13534 0
= 0 2371
spec 3 2370 3739
subst 13536 2371 2370 13537 4988
subst 4817 2370 2371 13538 4988
subst 4809 4810 4810 4816 13539
subst 4809 4810 2371 4811 13540
+ 2370 6868
= 13542 13070
refl 13542
law 13544
subst 13543 6868 1 6887 13545
= 13534 6891
= 13533 2277
refl 13533
law 13549
subst 13548 2367 2365 3739 13550
refl 13534
law 13552
subst 13547 13533 2370 13551 13553
subst 13535 13542 2371 13546 13554
subst 13535 2371 2371 13541 13555
* 2285 13118
+ 13533 4579
= 13557 13558
spec 6911 2359 6912
spec 13559 1 13560
subst 13532 13534 2371 13556 13561
subst 4819 2365 2365 4973 4978
subst 13532 2369 2371 13562 13563
mp 2372 13531 13564
intro 13565
= 2367 0
* 411 2356
+ 13568 4668
= 13569 0
+ 2361 2285
= 13571 0
+ 2362 0
= 2363 13573
refl 2363
law 13575
subst 13574 2285 2285 4683 13576
= 13571 6966
= 0 2362
spec 3 2361 3739
refl 2362
law 13581
subst 13579 2362 2361 13580 13582
refl 13571
law 13584
subst 13578 2361 2362 13583 13585
subst 13572 2363 2363 13577 13586
subst 13572 2363 2365 3739 13587
+ 2361 4668
+ 2361 0
= 13589 13590
refl 13589
law 13592
subst 13591 4668 2285 4669 13593
= 13569 6982
= 13568 2277
refl 13568
law 13597
subst 13596 2356 2354 3739 13598
refl 13569
law 13600
subst 13595 13568 2361 13599 13601
subst 13570 13589 13571 13594 13602
subst 13570 13571 2365 13588 13603
* 2285 13177
+ 13568 4579
= 13605 13606
spec 6911 2348 6912
spec 13607 57 13608
subst 13567 13569 2365 13604 13609
subst 4830 2359 2359 4958 4963
subst 13567 2367 2365 13610 13611
mp 2368 13566 13612
intro 13613
= 2363 0
* 411 2358
+ 13616 7046
= 13617 0
= 0 2365
subst 13619 2365 2365 4973 4973
+ 2364 7046
= 13621 13118
refl 13621
law 13623
subst 13622 7046 1 7053 13624
= 13617 7057
= 13616 2277
refl 13616
law 13628
subst 13627 2358 2359 3739 13629
refl 13617
law 13631
subst 13626 13616 2364 13630 13632
subst 13618 13621 2365 13625 13633
subst 13618 2365 2365 13620 13634
+ 2362 7121
+ 13616 5
= 13636 13637
+ 2361 8
+ 13639 7121
+ 13616 11
= 13640 13641
all 13642
+ 13639 2267
+ 2354 20
* 411 13645
+ 13646 11
= 13644 13647
all 13648
all 13649
spec 2275 2354 3739
spec 13650 57 13651
spec 13643 1 13652
spec 13638 1 13653
subst 13615 13617 2365 13635 13654
= 2363 6966
subst 13656 2362 2362 13582 13576
subst 13615 2363 2363 13577 13657
subst 13615 2363 2365 13655 13658
mp 2366 13614 13659
intro 13660
= 2358 0
+ 2354 6777
= 13663 0
+ 2348 1
* 411 13665
+ 13666 6781
= 13667 0
= 0 2359
subst 13669 2359 2359 4958 4958
+ 2353 6781
= 13671 13177
refl 13671
law 13673
subst 13672 6781 57 6788 13674
= 13667 6792
= 13666 2277
spec 3 2348 3739
refl 13666
law 13679
subst 13677 13665 2348 13678 13680
refl 13667
law 13682
subst 13676 13666 2353 13681 13683
subst 13668 13671 2359 13675 13684
subst 13668 2359 2359 13670 13685
+ 2354 6803
+ 13666 5
= 13687 13688
+ 2353 8
+ 13690 6803
+ 13666 11
= 13691 13692
all 13693
+ 13690 2267
+ 2348 20
* 411 13696
+ 13697 11
= 13695 13698
all 13699
all 13700
spec 2275 2348 3739
spec 13701 1 13702
spec 13694 1 13703
spec 13689 57 13704
subst 13664 13667 2359 13686 13705
subst 4833 57 6777 6856 4835
= 2358 2261
refl 2354
law 13709
subst 13708 2354 2354 13710 4835
subst 13662 2358 13663 13707 13711
subst 13662 13663 2359 13706 13712
mp 2360 13661 13713
intro 13714
= 2356 0
* 411 2345
+ 13717 4668
= 13718 0
+ 2350 2285
= 13720 0
+ 2351 0
= 2352 13722
refl 2352
law 13724
subst 13723 2285 2285 4683 13725
= 13720 6966
= 0 2351
spec 3 2350 3739
refl 2351
law 13730
subst 13728 2351 2350 13729 13731
refl 13720
law 13733
subst 13727 2350 2351 13732 13734
subst 13721 2352 2352 13726 13735
subst 13721 2352 2354 3739 13736
+ 2350 4668
+ 2350 0
= 13738 13739
refl 13738
law 13741
subst 13740 4668 2285 4669 13742
= 13718 6982
= 13717 2277
refl 13717
law 13746
subst 13745 2345 2343 3739 13747
refl 13718
law 13749
subst 13744 13717 2350 13748 13750
subst 13719 13738 13720 13743 13751
subst 13719 13720 2354 13737 13752
* 2285 13260
+ 13717 4579
= 13754 13755
spec 6911 2337 6912
spec 13756 57 13757
subst 13716 13718 2354 13753 13758
subst 4839 2348 2348 4943 4948
subst 13716 2356 2354 13759 13760
mp 2357 13715 13761
intro 13762
= 2352 0
* 411 2347
+ 13765 7046
= 13766 0
= 0 2354
subst 13768 2354 2354 13710 13710
+ 2353 7046
= 13770 13177
refl 13770
law 13772
subst 13771 7046 1 7053 13773
= 13766 7057
= 13765 2277
refl 13765
law 13777
subst 13776 2347 2348 3739 13778
refl 13766
law 13780
subst 13775 13765 2353 13779 13781
subst 13767 13770 2354 13774 13782
subst 13767 2354 2354 13769 13783
+ 2351 7121
+ 13765 5
= 13785 13786
+ 2350 8
+ 13788 7121
+ 13765 11
= 13789 13790
all 13791
+ 13788 2267
+ 2343 20
* 411 13794
+ 13795 11
= 13793 13796
all 13797
all 13798
spec 2275 2343 3739
spec 13799 57 13800
spec 13792 1 13801
spec 13787 1 13802
subst 13764 13766 2354 13784 13803
= 2352 6966
subst 13805 2351 2351 13731 13725
subst 13764 2352 2352 13726 13806
subst 13764 2352 2354 13804 13807
mp 2355 13763 13808
intro 13809
= 2347 0
+ 2343 6777
= 13812 0
+ 13236 6781
= 13814 0
= 0 2348
subst 13816 2348 2348 4943 4943
+ 2342 6781
= 13818 13260
refl 13818
law 13820
subst 13819 6781 57 6788 13821
= 13814 6792
refl 13814
law 13824
subst 13823 13236 2342 13270 13825
subst 13815 13818 2348 13822 13826
subst 13815 2348 2348 13817 13827
+ 2343 6803
+ 13236 5
= 13829 13830
spec 13283 1 13292
spec 13831 57 13832
subst 13813 13814 2348 13828 13833
subst 4842 57 6777 6856 4844
= 2347 2261
refl 2343
law 13837
subst 13836 2343 2343 13838 4844
subst 13811 2347 13812 13835 13839
subst 13811 13812 2348 13834 13840
mp 2349 13810 13841
intro 13842
= 2345 0
* 411 2334
+ 13845 4668
= 13846 0
+ 2339 2285
= 13848 0
+ 2340 0
= 2341 13850
refl 2341
law 13852
subst 13851 2285 2285 4683 13853
= 13848 6966
= 0 2340
spec 3 2339 3739
refl 2340
law 13858
subst 13856 2340 2339 13857 13859
refl 13848
law 13861
subst 13855 2339 2340 13860 13862
subst 13849 2341 2341 13854 13863
subst 13849 2341 2343 3739 13864
+ 2339 4668
+ 2339 0
= 13866 13867
refl 13866
law 13869
subst 13868 4668 2285 4669 13870
= 13846 6982
= 13845 2277
refl 13845
law 13874
subst 13873 2334 2332 3739 13875
refl 13846
law 13877
subst 13872 13845 2339 13876 13878
subst 13847 13866 13848 13871 13879
subst 13847 13848 2343 13865 13880
* 2285 13335
+ 13845 4579
= 13882 13883
spec 6911 2326 6912
spec 13884 57 13885
subst 13844 13846 2343 13881 13886
subst 4848 2337 2337 4928 4933
subst 13844 2345 2343 13887 13888
mp 2346 13843 13889
intro 13890
= 2341 0
* 411 2336
+ 13893 7046
= 13894 0
= 0 2343
subst 13896 2343 2343 13838 13838
+ 2342 7046
= 13898 13260
refl 13898
law 13900
subst 13899 7046 1 7053 13901
= 13894 7057
= 13893 2277
refl 13893
law 13905
subst 13904 2336 2337 3739 13906
refl 13894
law 13908
subst 13903 13893 2342 13907 13909
subst 13895 13898 2343 13902 13910
subst 13895 2343 2343 13897 13911
+ 2340 7121
+ 13893 5
= 13913 13914
+ 2339 8
+ 13916 7121
+ 13893 11
= 13917 13918
all 13919
+ 13916 2267
+ 2332 20
* 411 13922
+ 13923 11
= 13921 13924
all 13925
all 13926
spec 2275 2332 3739
spec 13927 57 13928
spec 13920 1 13929
spec 13915 1 13930
subst 13892 13894 2343 13912 13931
= 2341 6966
subst 13933 2340 2340 13859 13853
subst 13892 2341 2341 13854 13934
subst 13892 2341 2343 13932 13935
mp 2344 13891 13936
intro 13937
= 2336 0
+ 2332 6777
= 13940 0
+ 13311 6781
= 13942 0
= 0 2337
subst 13944 2337 2337 4928 4928
+ 2331 6781
= 13946 13335
refl 13946
law 13948
subst 13947 6781 57 6788 13949
= 13942 6792
refl 13942
law 13952
subst 13951 13311 2331 13345 13953
subst 13943 13946 2337 13950 13954
subst 13943 2337 2337 13945 13955
+ 2332 6803
+ 13311 5
= 13957 13958
spec 13358 1 13367
spec 13959 57 13960
subst 13941 13942 2337 13956 13961
subst 4851 57 6777 6856 4853
= 2336 2261
refl 2332
law 13965
subst 13964 2332 2332 13966 4853
subst 13939 2336 13940 13963 13967
subst 13939 13940 2337 13962 13968
mp 2338 13938 13969
intro 13970
= 2334 0
* 411 2323
+ 13973 4668
= 13974 0
+ 2328 2285
= 13976 0
+ 2329 0
= 2330 13978
refl 2330
law 13980
subst 13979 2285 2285 4683 13981
= 13976 6966
= 0 2329
spec 3 2328 3739
refl 2329
law 13986
subst 13984 2329 2328 13985 13987
refl 13976
law 13989
subst 13983 2328 2329 13988 13990
subst 13977 2330 2330 13982 13991
subst 13977 2330 2332 3739 13992
+ 2328 4668
+ 2328 0
= 13994 13995
refl 13994
law 13997
subst 13996 4668 2285 4669 13998
= 13974 6982
= 13973 2277
refl 13973
law 14002
subst 14001 2323 2321 3739 14003
refl 13974
law 14005
subst 14000 13973 2328 14004 14006
subst 13975 13994 13976 13999 14007
subst 13975 13976 2332 13993 14008
* 2285 13410
+ 13973 4579
= 14010 14011
spec 6911 2315 6912
spec 14012 57 14013
subst 13972 13974 2332 14009 14014
subst 4857 2326 2326 4913 4918
subst 13972 2334 2332 14015 14016
mp 2335 13971 14017
intro 14018
= 2330 0
* 411 2325
+ 14021 7046
= 14022 0
= 0 2332
subst 14024 2332 2332 13966 13966
+ 2331 7046
= 14026 13335
refl 14026
law 14028
subst 14027 7046 1 7053 14029
= 14022 7057
= 14021 2277
refl 14021
law 14033
subst 14032 2325 2326 3739 14034
refl 14022
law 14036
subst 14031 14021 2331 14035 14037
subst 14023 14026 2332 14030 14038
subst 14023 2332 2332 14025 14039
+ 2329 7121
+ 14021 5
= 14041 14042
+ 2328 8
+ 14044 7121
+ 14021 11
= 14045 14046
all 14047
+ 14044 2267
+ 2321 20
* 411 14050
+ 14051 11
= 14049 14052
all 14053
all 14054
spec 2275 2321 3739
spec 14055 57 14056
spec 14048 1 14057
spec 14043 1 14058
subst 14020 14022 2332 14040 14059
= 2330 6966
subst 14061 2329 2329 13987 13981
subst 14020 2330 2330 13982 14062
subst 14020 2330 2332 14060 14063
mp 2333 14019 14064
intro 14065
= 2325 0
+ 2321 6777
= 14068 0
+ 13386 6781
= 14070 0
= 0 2326
subst 14072 2326 2326 4913 4913
+ 2320 6781
= 14074 13410
refl 14074
law 14076
subst 14075 6781 57 6788 14077
= 14070 6792
refl 14070
law 14080
subst 14079 13386 2320 13420 14081
subst 14071 14074 2326 14078 14082
subst 14071 2326 2326 14073 14083
+ 2321 6803
+ 13386 5
= 14085 14086
spec 13433 1 13442
spec 14087 57 14088
subst 14069 14070 2326 14084 14089
subst 4860 57 6777 6856 4862
= 2325 2261
refl 2321
law 14093
subst 14092 2321 2321 14094 4862
subst 14067 2325 14068 14091 14095
subst 14067 14068 2326 14090 14096
mp 2327 14066 14097
intro 14098
= 2323 0
* 411 2312
+ 14101 4668
= 14102 0
+ 2317 2285
= 14104 0
+ 2318 0
= 2319 14106
refl 2319
law 14108
subst 14107 2285 2285 4683 14109
= 14104 6966
= 0 2318
spec 3 2317 3739
refl 2318
law 14114
subst 14112 2318 2317 14113 14115
refl 14104
law 14117
subst 14111 2317 2318 14116 14118
subst 14105 2319 2319 14110 14119
subst 14105 2319 2321 3739 14120
+ 2317 4668
+ 2317 0
= 14122 14123
refl 14122
law 14125
subst 14124 4668 2285 4669 14126
= 14102 6982
= 14101 2277
refl 14101
law 14130
subst 14129 2312 2310 3739 14131
refl 14102
law 14133
subst 14128 14101 2317 14132 14134
subst 14103 14122 14104 14127 14135
subst 14103 14104 2321 14121 14136
* 2285 13485
+ 14101 4579
= 14138 14139
spec 6911 2289 6912
spec 14140 57 14141
subst 14100 14102 2321 14137 14142
subst 4866 2315 2315 4898 4903
subst 14100 2323 2321 14143 14144
mp 2324 14099 14145
intro 14146
= 2319 0
* 411 2314
+ 14149 7046
= 14150 0
= 0 2321
subst 14152 2321 2321 14094 14094
+ 2320 7046
= 14154 13410
refl 14154
law 14156
subst 14155 7046 1 7053 14157
= 14150 7057
= 14149 2277
refl 14149
law 14161
subst 14160 2314 2315 3739 14162
refl 14150
law 14164
subst 14159 14149 2320 14163 14165
subst 14151 14154 2321 14158 14166
subst 14151 2321 2321 14153 14167
+ 2318 7121
+ 14149 5
= 14169 14170
+ 2317 8
+ 14172 7121
+ 14149 11
= 14173 14174
all 14175
+ 14172 2267
+ 2310 20
* 411 14178
+ 14179 11
= 14177 14180
all 14181
all 14182
spec 2275 2310 3739
spec 14183 57 14184
spec 14176 1 14185
spec 14171 1 14186
subst 14148 14150 2321 14168 14187
= 2319 6966
subst 14189 2318 2318 14115 14109
subst 14148 2319 2319 14110 14190
subst 14148 2319 2321 14188 14191
mp 2322 14147 14192
intro 14193
= 2314 0
+ 2310 6777
= 14196 0
+ 13461 6781
= 14198 0
= 0 2315
subst 14200 2315 2315 4898 4898
+ 2309 6781
= 14202 13485
refl 14202
law 14204
subst 14203 6781 57 6788 14205
= 14198 6792
refl 14198
law 14208
subst 14207 13461 2309 13495 14209
subst 14199 14202 2315 14206 14210
subst 14199 2315 2315 14201 14211
+ 2310 6803
+ 13461 5
= 14213 14214
spec 13508 1 13517
spec 14215 57 14216
subst 14197 14198 2315 14212 14217
subst 4869 57 6777 6856 4871
= 2314 2261
refl 2310
law 14221
subst 14220 2310 2310 14222 4871
subst 14195 2314 14196 14219 14223
subst 14195 14196 2315 14218 14224
mp 2316 14194 14225
intro 14226
= 2312 0
+ 13016 4668
= 14229 0
+ 2294 2285
= 14231 0
= 2308 4650
refl 2308
law 14234
subst 14233 2285 2285 4683 14235
= 14231 6966
refl 14231
law 14238
subst 14237 2294 2295 13021 14239
subst 14232 2308 2308 14236 14240
subst 14232 2308 2310 3739 14241
+ 2294 4668
= 14243 7068
refl 14243
law 14245
subst 14244 4668 2285 4669 14246
= 14229 6982
refl 14229
law 14249
subst 14248 13016 2294 13034 14250
subst 14230 14243 14231 14247 14251
subst 14230 14231 2310 14242 14252
spec 13042 57 13043
subst 14228 14229 2310 14253 14254
subst 4875 2289 2289 4883 4888
subst 14228 2312 2310 14255 14256
mp 2313 14227 14257
intro 14258
= 2308 0
* 411 2288
+ 14261 7046
= 14262 0
= 0 2310
subst 14264 2310 2310 14222 14222
+ 2309 7046
= 14266 13485
refl 14266
law 14268
subst 14267 7046 1 7053 14269
= 14262 7057
= 14261 2277
refl 14261
law 14273
subst 14272 2288 2289 3739 14274
refl 14262
law 14276
subst 14271 14261 2309 14275 14277
subst 14263 14266 2310 14270 14278
subst 14263 2310 2310 14265 14279
+ 2295 7121
+ 14261 5
= 14281 14282
+ 13074 7121
+ 14261 11
= 14284 14285
all 14286
spec 13085 57 13086
spec 14287 1 14288
spec 14283 1 14289
subst 14260 14262 2310 14280 14290
= 2308 6966
subst 14292 2295 2295 4698 14235
subst 14260 2308 2308 14236 14293
subst 14260 2308 2310 14291 14294
mp 2311 14259 14295
intro 14296
+ 2266 8
* 118 14298
= 14299 0
+ 6067 6067
+ 6124 14301
* 411 374
+ 14303 154
= 0 14304
= 14304 0
+ 14301 6124
+ 6069 6069
* 8 118
+ 14308 14309
= 14310 0
+ 6124 6067
+ 6067 14312
+ 14309 0
+ 6069 14314
+ 14309 11645
= 14315 14316
* 118 133
+ 14318 11
+ 14318 0
+ 8 14320
= 14319 14321
all 14322
spec 37 6067 3739
spec 14323 6124 14324
spec 14317 6067 14325
+ 6067 6124
+ 6067 14327
+ 6069 14309
+ 6069 14329
= 14330 11645
spec 11647 6124 11648
refl 14328
law 14333
subst 14331 14327 14312 14332 14334
+ 14308 0
+ 6069 11645
= 14336 14337
+ 14318 8
+ 14339 0
= 14340 14319
all 14341
spec 26 6067 3739
spec 14342 6067 14343
spec 14338 6124 14344
subst 14311 14328 14313 14335 14345
subst 14311 14313 14302 14326 14346
+ 14301 76
+ 14308 154
= 14349 14336
spec 6085 0 6086
refl 14348
law 14352
subst 14350 76 6124 14351 14353
+ 0 154
= 14304 14355
= 14303 0
* 2283 6067
* 2283 6069
= 14359 0
* 57 6067
+ 14361 14361
* 57 6069
+ 14363 14363
= 14364 0
+ 6067 14361
+ 6069 14363
= 14367 11645
spec 62 6067 3739
refl 14366
law 14370
subst 14368 14361 6067 14369 14371
+ 0 14363
= 14364 14373
refl 14362
law 14375
subst 14374 14361 6067 14369 14376
subst 14365 14366 14301 14372 14377
spec 11093 6067 11099
subst 14360 14362 14301 14378 14379
* 2283 75
* 2283 374
= 14382 11091
refl 14381
law 14384
subst 14383 75 6067 6087 14385
* 0 374
= 14303 14387
refl 2302
law 14389
subst 14388 411 2283 6847 14390
subst 14357 14381 14358 14386 14391
subst 14357 14358 14301 14380 14392
refl 2303
law 14394
subst 14356 2302 14301 14393 14395
subst 14306 14348 14307 14354 14396
subst 14306 14307 14302 14347 14397
subst 14305 2303 14302 14398 14395
+ 8 8
+ 0 14400
* 20 14401
+ 20 20
+ 8 14403
* 118 14404
= 14405 0
* 20 14400
+ 76 14407
* 118 14403
+ 154 14409
= 14410 0
+ 6124 14407
+ 14309 14409
= 14413 14314
= 14409 0
+ 75 75
+ 374 374
= 14417 0
+ 6067 75
+ 6069 374
= 14420 11645
refl 14419
law 14422
subst 14421 75 6067 6087 14423
= 14417 11762
refl 14416
law 14426
subst 14425 75 6067 6087 14427
subst 14418 14419 14301 14424 14428
* 118 28
+ 374 638
= 14430 14431
spec 11776 8 11777
spec 14432 8 14433
subst 14415 14416 14301 14429 14434
refl 14412
law 14436
subst 14414 14407 14301 14435 14437
+ 0 14409
= 14410 14439
refl 14408
law 14441
subst 14440 76 6124 14351 14442
subst 14411 14412 14302 14438 14443
* 118 11
+ 154 638
= 14445 14446
spec 11776 0 11777
spec 14447 14400 14448
subst 14406 14408 14302 14444 14449
= 14299 638
= 14298 0
+ 14400 0
+ 14403 8
= 14454 0
+ 8 16
+ 118 11
+ 8 119
= 14457 14458
all 14459
spec 37 8 3739
spec 14460 0 14461
spec 35 8 14462
+ 8 11
+ 20 21
= 14465 28
spec 11785 0 11786
refl 14464
law 14468
subst 14466 11 16 14467 14469
+ 14403 0
+ 20 28
= 14471 14472
= 165 14457
all 14474
spec 26 8 3739
spec 14475 8 14476
spec 14473 0 14477
subst 14455 14464 14456 14470 14478
subst 14455 14456 14401 14463 14479
= 14298 16
= 2266 0
* 2283 8
* 2283 20
= 14484 0
+ 413 413
+ 3311 3311
= 14487 0
+ 8 413
+ 20 3311
= 14490 28
spec 62 8 3739
refl 14489
law 14493
subst 14491 413 8 14492 14494
+ 0 3311
= 14487 14496
refl 14486
law 14498
subst 14497 413 8 14492 14499
subst 14488 14489 14400 14495 14500
spec 11093 8 11099
subst 14485 14486 14400 14501 14502
= 2266 6124
refl 2299
law 14505
subst 14504 411 2283 6847 14506
subst 14482 14483 14400 14503 14507
refl 2300
law 14509
subst 14481 2299 14400 14508 14510
subst 14452 14453 14401 14480 14511
refl 2301
law 14513
subst 14451 2300 14401 14512 14514
subst 14300 14402 14302 14450 14515
subst 14300 14302 2303 14399 14516
gen 14517
gen 14518
gen 14519
mp 2307 14297 14520
intro 14521
= 2297 0
s 2289
= 14524 0
spec 2262 2289 3739
subst 14525 2293 2295 3739 14526
= 2297 199
refl 2297
law 14529
subst 14528 2291 2289 3739 14530
subst 14523 14524 2295 14527 14531
mp 2298 14522 14532
intro 14533
= 2293 0
+ 2289 6777
= 14536 0
* 411 6834
+ 14538 2283
= 14539 0
+ 2284 411
= 14541 0
* 411 2283
+ 14543 1
= 14544 0
subst 13019 2295 2295 4698 4698
= 2295 7068
subst 14547 1 1 4573 4698
= 14544 2
= 14543 2277
refl 14543
law 14551
subst 14550 2283 2285 3739 14552
refl 14544
law 14554
subst 14549 14543 2294 14553 14555
subst 14545 2295 2295 14548 14556
subst 14545 2295 2295 14546 14557
spec 2281 57 3739
subst 14542 14544 2295 14558 14559
+ 2284 2283
= 14561 7121
refl 14561
law 14563
subst 14562 2283 411 13182 14564
= 14539 13186
= 14538 2277
spec 3 57 3739
refl 14538
law 14569
subst 14567 6834 57 14568 14570
refl 14539
law 14572
subst 14566 14538 2284 14571 14573
subst 14540 14561 14541 14565 14574
subst 14540 14541 2295 14560 14575
+ 2289 6803
+ 14538 254
= 14577 14578
+ 13122 6803
+ 14538 11
= 14580 14581
all 14582
spec 13132 1 13133
spec 14583 57 14584
spec 14579 57 14585
subst 14537 14539 2295 14576 14586
+ 2289 0
= 2293 14588
refl 2293
law 14590
subst 14589 57 6777 6856 14591
= 2293 2261
subst 14593 2289 2289 4883 14591
subst 14535 2293 14536 14592 14594
subst 14535 14536 2295 14587 14595
mp 2296 14534 14596
intro 14597
s 2285
= 14599 0
spec 2262 2285 3739
subst 14600 2288 2289 3739 14601
subst 10663 411 2285 3739 10665
subst 10633 14599 2289 14602 14603
mp 2292 14598 14604
intro 14605
= 2288 0
+ 2285 6777
= 14608 0
+ 14538 6781
= 14610 0
= 0 2289
subst 14612 2289 2289 4883 4883
+ 2284 6781
= 14614 7121
refl 14614
law 14616
subst 14615 6781 57 6788 14617
= 14610 6792
refl 14610
law 14620
subst 14619 14538 2284 14571 14621
subst 14611 14614 2289 14618 14622
subst 14611 2289 2289 14613 14623
+ 2285 6803
+ 14538 5
= 14625 14626
spec 14583 1 14584
spec 14627 57 14628
subst 14609 14610 2289 14624 14629
subst 4877 57 6777 6856 4879
= 2288 2261
subst 14632 2285 2285 4683 4879
subst 14607 2288 14608 14631 14633
subst 14607 14608 2289 14630 14634
mp 2290 14606 14635
intro 14636
= 411 0
spec 2262 57 3739
subst 14638 2283 2285 3739 14639
= 411 199
subst 14641 57 57 4672 13181
subst 14638 411 2285 14640 14642
mp 2287 14637 14643
intro 14644
+ 6777 6777
= 14646 0
* 411 7046
+ 14648 2283
= 14649 0
+ 6776 411
= 14651 0
* 411 6781
+ 14653 1
= 14654 0
= 0 2285
subst 14656 2285 2285 4683 4683
= 2285 7121
subst 14658 1 1 4573 4683
= 14654 2
= 14653 2277
refl 14653
law 14662
subst 14661 6781 57 6788 14663
refl 14654
law 14665
subst 14660 14653 2284 14664 14666
subst 14655 2285 2285 14659 14667
subst 14655 2285 2285 14657 14668
spec 2281 1 3739
subst 14652 14654 2285 14669 14670
+ 6776 2283
= 14672 6803
refl 14672
law 14674
subst 14673 2283 411 13182 14675
= 14649 13186
= 14648 2277
spec 6 1 3739
refl 14648
law 14680
subst 14678 7046 1 14679 14681
refl 14649
law 14683
subst 14677 14648 6776 14682 14684
subst 14650 14672 14651 14676 14685
subst 14650 14651 2285 14671 14686
+ 6777 6803
+ 14648 254
= 14688 14689
+ 13201 6803
+ 14648 11
= 14691 14692
all 14693
spec 13212 1 13213
spec 14694 57 14695
spec 14690 57 14696
subst 14647 14649 2285 14687 14697
+ 6777 57
= 14699 13218
refl 14699
law 14701
subst 14700 57 6777 6856 14702
= 2283 2261
subst 14704 57 6777 6856 6846
subst 6833 14699 14646 14703 14705
subst 6833 14646 2285 14698 14706
mp 2286 14645 14707
intro 14708
+ 2299 411
= 14710 0
+ 0 0
+ 57 14712
+ 57 14713
* 411 11784
+ 14715 1
= 0 14716
= 14716 0
+ 14714 1
add0 14714
law 14720
= 14716 2
= 14715 0
* 2283 254
* 2283 10638
= 14725 0
+ 254 254
+ 10638 10638
= 14728 0
+ 0 254
+ 57 14730
+ 8 10638
+ 57 14732
= 14733 254
+ 8 254
= 14735 10640
spec 37 0 3739
spec 36 57 14737
spec 14736 0 14738
refl 14731
law 14740
subst 14734 14730 14713 14739 14741
spec 10642 0 10643
spec 10641 254 14743
subst 14729 14731 14714 14742 14744
+ 11060 11060
* 57 10638
+ 14747 14747
= 14748 0
+ 254 11060
+ 10638 14747
= 14751 10639
= 14747 0
+ 255 413
= 14754 0
+ 57 61
+ 57 413
= 14757 254
spec 62 0 3739
refl 14756
law 14760
subst 14758 61 0 14759 14761
+ 0 413
= 14754 14763
refl 11061
law 14765
subst 14764 255 57 11050 14766
subst 14755 14756 254 14762 14767
spec 11062 0 11068
subst 14753 11061 254 14768 14769
refl 14750
law 14771
subst 14752 11060 254 14770 14772
+ 0 14747
= 14748 14774
refl 14746
law 14776
subst 14775 11060 254 14770 14777
subst 14749 14750 14727 14773 14778
spec 11093 254 11099
subst 14726 14746 14727 14779 14780
subst 14726 14727 14714 14745 14781
* 2283 2261
* 2283 11784
= 14784 11091
spec 18 0 3739
spec 17 57 14786
refl 14783
law 14788
subst 14785 2261 254 14787 14789
* 0 11784
= 14715 14791
refl 2279
law 14793
subst 14792 411 2283 6847 14794
subst 14723 14783 14724 14790 14795
subst 14723 14724 14714 14782 14796
refl 2280
law 14798
subst 14722 2279 14714 14797 14799
subst 14718 14719 14714 14721 14800
subst 14717 2280 14714 14801 14799
+ 14712 2283
+ 14400 2283
= 14804 0
+ 0 10636
+ 57 10638
+ 8 14807
= 14808 0
spec 14736 254 14738
subst 14809 14731 14714 14742 14810
+ 0 13186
+ 8 2283
+ 8 14813
= 14814 11
= 14813 0
+ 57 2261
+ 57 11784
= 14818 254
refl 14817
law 14820
subst 14819 2261 254 14787 14821
spec 14736 57 14738
subst 14816 14817 10636 14822 14823
refl 14812
law 14825
subst 14815 13186 10636 14824 14826
= 14453 14464
spec 26 0 3739
spec 25 0 14829
spec 14828 2283 14830
subst 14805 14812 14806 14827 14831
subst 14805 14806 14714 14811 14832
+ 14712 411
+ 14400 411
= 14835 14453
refl 14834
law 14837
subst 14836 411 2283 6847 14838
+ 0 411
= 14710 14840
= 2299 0
= 14483 0
= 14486 0
+ 0 61
= 14489 11
refl 14845
law 14847
subst 14846 61 0 14759 14848
= 14486 14763
refl 11092
law 14851
subst 14850 61 0 14759 14852
subst 14844 14845 14712 14849 14853
spec 11093 0 11099
subst 14843 11092 14712 14854 14855
= 2299 70
refl 2277
law 14858
subst 14857 411 2283 6847 14859
subst 14842 11091 14712 14856 14860
refl 2278
law 14862
subst 14841 2277 14712 14861 14863
subst 14711 14834 14803 14839 14864
subst 14711 14803 14714 14833 14865
subst 14711 14714 2280 14802 14866
gen 14867
mp 2282 14709 14868
intro 14869
+ 2877 20
+ 14871 2265
= 14872 0
+ 118 118
+ 20 14874
+ 20 14875
+ 8 14876
+ 0 14877
* 411 408
+ 14879 21
= 0 14880
= 14880 0
+ 14876 16
+ 133 133
+ 118 14884
+ 118 14885
+ 8 20
+ 14886 14887
= 14888 0
+ 8 14875
+ 0 14890
+ 20 14891
+ 20 14885
+ 8 14893
+ 118 14894
= 14895 0
+ 20 14890
+ 0 14897
+ 118 14893
+ 8 14899
= 14900 11
+ 118 28
+ 20 119
= 14902 14903
+ 133 11
+ 8 134
= 14905 14906
all 14907
spec 37 20 3739
spec 14908 8 14909
spec 14904 14875 14910
refl 14898
law 14912
subst 14901 14897 14877 14911 14913
spec 14908 0 14909
spec 14459 14890 14915
subst 14896 14898 14878 14914 14916
+ 14875 16
+ 20 14918
+ 14885 14887
+ 118 14920
= 14921 119
= 14920 0
+ 8 14874
+ 0 14924
+ 20 14925
+ 20 14884
+ 8 14927
+ 118 14928
= 14929 0
+ 20 14924
+ 0 14931
+ 118 14927
+ 8 14933
= 14934 11
spec 14904 14874 14910
refl 14932
law 14937
subst 14935 14931 14890 14936 14938
spec 14459 14924 14915
subst 14930 14932 14891 14939 14940
+ 14874 16
+ 20 14942
+ 14884 14887
+ 118 14944
= 14945 119
= 14944 0
+ 8 118
+ 0 14948
+ 118 14949
+ 20 133
+ 8 14951
+ 133 14952
= 14953 0
+ 118 14948
+ 0 14955
+ 133 14951
+ 8 14957
= 14958 11
+ 133 28
+ 20 134
= 14960 14961
+ 409 11
+ 8 2557
= 14963 14964
all 14965
spec 37 118 3739
spec 14966 8 14967
spec 14962 118 14968
refl 14956
law 14970
subst 14959 14955 14924 14969 14971
spec 14966 0 14967
spec 14907 14948 14973
subst 14954 14956 14925 14972 14974
+ 118 16
+ 118 14976
+ 133 14887
+ 133 14978
= 14979 134
= 14978 0
+ 0 141
+ 8 139
= 14983 11
= 134 12561
spec 18 118 3739
spec 14985 8 14986
refl 14982
law 14988
subst 14984 141 14948 14987 14989
spec 14907 8 14973
subst 14981 14982 14949 14990 14991
refl 14977
law 14993
subst 14980 14976 14949 14992 14994
+ 14884 0
+ 133 134
= 14996 14997
+ 828 0
= 14999 14963
all 15000
spec 26 118 3739
spec 15001 118 15002
spec 14998 16 15003
subst 14947 14977 14950 14995 15004
subst 14947 14950 14925 14975 15005
refl 14943
law 15007
subst 14946 14942 14925 15006 15008
+ 14885 0
+ 118 14996
= 15010 15011
+ 11712 0
= 15013 14905
all 15014
spec 26 20 3739
spec 15015 14874 15016
spec 15012 16 15017
subst 14923 14943 14926 15009 15018
subst 14923 14926 14891 14941 15019
refl 14919
law 15021
subst 14922 14918 14891 15020 15022
+ 14886 0
+ 118 15010
= 15024 15025
spec 15015 14875 15016
spec 15026 16 15027
subst 14889 14919 14892 15023 15028
subst 14889 14892 14878 14917 15029
+ 14876 11
+ 14886 21
= 15032 15024
refl 15031
law 15034
subst 15033 11 16 14467 15035
+ 0 21
= 14880 15037
= 14879 0
+ 20 118
* 2283 15040
+ 118 133
* 2283 15042
= 15043 0
+ 15040 15040
+ 15042 15042
= 15046 0
+ 118 15040
+ 20 15048
+ 133 15042
+ 118 15050
= 15051 119
+ 133 119
+ 118 134
= 15053 15054
spec 14966 20 14967
spec 15055 118 15056
refl 15049
law 15058
subst 15052 15048 14875 15057 15059
+ 15042 0
= 15061 15054
spec 15015 118 15016
spec 15062 15040 15063
subst 15047 15049 14876 15060 15064
* 57 15040
+ 15066 15066
* 57 15042
+ 15068 15068
= 15069 0
+ 15040 15066
+ 15042 15068
= 15072 15061
= 15068 0
+ 3311 10771
+ 10771 3409
= 15076 0
+ 20 10771
+ 118 3409
= 15079 119
spec 62 118 3739
refl 15078
law 15082
subst 15080 10771 118 15081 15083
+ 0 3409
= 15076 15085
spec 62 20 3739
refl 15075
law 15088
subst 15086 3311 20 15087 15089
subst 15077 15078 15040 15084 15090
* 57 119
+ 10771 61
= 15092 15093
spec 11066 20 11067
spec 15094 118 15095
subst 15074 15075 15040 15091 15096
refl 15071
law 15098
subst 15073 15066 15040 15097 15099
+ 0 15068
= 15069 15101
refl 15067
law 15103
subst 15102 15066 15040 15097 15104
subst 15070 15071 15045 15100 15105
spec 11093 15040 11099
subst 15044 15067 15045 15106 15107
subst 15044 15045 14876 15065 15108
* 2283 2269
* 2283 408
= 15111 11091
spec 14985 20 14986
refl 15110
law 15114
subst 15112 2269 15040 15113 15115
* 0 408
= 14879 15117
refl 2270
law 15119
subst 15118 411 2283 6847 15120
subst 15039 15110 15041 15116 15121
subst 15039 15041 14876 15109 15122
refl 2271
law 15124
subst 15038 2270 14876 15123 15125
subst 14882 15031 14883 15036 15126
subst 14882 14883 14878 15030 15127
subst 14881 2271 14878 15128 15125
+ 0 14403
+ 14924 15130
+ 14927 14924
= 15132 0
+ 0 14876
+ 8 15134
spec 35 14876 14462
+ 14874 15130
+ 8 15137
+ 14884 14924
+ 20 15139
= 15140 28
= 15139 0
+ 20 15040
+ 0 15143
+ 118 15144
+ 118 15042
+ 8 15146
+ 133 15147
= 15148 0
+ 118 15143
+ 0 15150
+ 133 15146
+ 8 15152
= 15153 11
= 15152 0
spec 15055 15040 15056
subst 15155 15049 14876 15060 15156
refl 15151
law 15158
subst 15154 15150 14876 15157 15159
spec 14907 15143 14973
subst 15149 15151 15134 15160 15161
+ 118 15130
+ 118 15163
+ 133 14924
+ 133 15165
= 15166 134
= 15165 0
+ 118 14403
+ 0 15169
+ 133 14874
+ 8 15171
= 15172 11
= 15171 0
+ 20 2269
+ 118 408
= 15176 119
refl 15175
law 15178
subst 15177 2269 15040 15113 15179
spec 15055 20 15056
subst 15174 15175 15143 15180 15181
refl 15170
law 15183
subst 15173 15169 15143 15182 15184
spec 14907 14403 14973
subst 15168 15170 15144 15185 15186
refl 15164
law 15188
subst 15167 15163 15144 15187 15189
spec 14998 15130 15003
subst 15142 15164 15145 15190 15191
subst 15142 15145 15134 15162 15192
refl 15138
law 15194
subst 15141 15137 15134 15193 15195
+ 14927 0
+ 20 14996
= 15197 15198
spec 14475 14874 14476
spec 15199 15130 15200
subst 15133 15138 15135 15196 15201
subst 15133 15135 14878 15136 15202
+ 14924 2267
+ 14927 2265
= 15205 15197
= 2265 0
+ 14874 8
= 15208 0
+ 20 45
spec 14459 20 14915
+ 118 141
= 15212 119
spec 11750 0 11751
refl 14472
law 15215
subst 15213 28 45 15214 15216
+ 14874 0
+ 118 119
= 15218 15219
spec 15015 20 15016
spec 15220 0 15221
subst 15209 14472 15210 15217 15222
subst 15209 15210 15130 15211 15223
= 2265 16
= 2264 0
* 2283 118
= 15227 0
+ 10771 10771
= 15229 0
+ 118 10771
= 15231 119
refl 14490
law 15233
subst 15232 3311 20 15087 15234
+ 0 10771
= 15229 15236
refl 14487
law 15238
subst 15237 3311 20 15087 15239
subst 15230 14490 14403 15235 15240
spec 11093 20 11099
subst 15228 14487 14403 15241 15242
= 2264 6084
refl 2266
law 15245
subst 15244 411 2283 6847 15246
subst 15226 14484 14403 15243 15247
refl 2267
law 15249
subst 15225 2266 14403 15248 15250
subst 15207 14471 15130 15224 15251
refl 15204
law 15253
subst 15206 2267 15130 15252 15254
+ 0 2265
= 14872 15256
= 14871 0
+ 14884 20
= 15259 0
+ 133 139
= 15261 134
refl 15212
law 15263
subst 15262 141 14948 14987 15264
spec 14998 8 15003
subst 15260 15212 14955 15265 15266
subst 15260 14955 14924 14969 15267
= 14871 45
= 2877 0
* 2283 133
= 15271 0
+ 3409 3409
= 15273 0
+ 133 3409
= 15275 134
refl 15231
law 15277
subst 15276 10771 118 15081 15278
= 15273 15085
refl 15229
law 15281
subst 15280 10771 118 15081 15282
subst 15274 15231 14874 15279 15283
spec 11093 118 11099
subst 15272 15229 14874 15284 15285
* 0 133
= 2877 15287
refl 2264
law 15289
subst 15288 411 2283 6847 15290
subst 15270 15227 14874 15286 15291
refl 2265
law 15293
subst 15269 2264 14874 15292 15294
subst 15258 15208 14924 15268 15295
refl 2268
law 15297
subst 15257 2265 14924 15296 15298
subst 14873 15204 15131 15255 15299
subst 14873 15131 14878 15203 15300
subst 14873 14878 2271 15129 15301
gen 15302
gen 15303
gen 15304
gen 15305
mp 2276 14870 15306
intro 15307
= 9 0
= 0 11784
refl 2261
law 15311
subst 15310 2261 254 14787 15312
= 11784 0
s 2
= 11792 199
add0 0
law 15317
refl 15315
law 15319
subst 15316 2 0 15318 15320
addS 0 1
law 15322
subst 15314 15315 199 15321 15323
subst 15310 2261 199 15324 15312
subst 15309 2261 254 14787 15325
subst 15309 254 2261 15313 15326
gen 15327
mp 2263 15308 15328
intro 15329
imp 2224 1476
imp 15331 95
imp 15332 95
imp 427 15333
imp 15334 95
imp 15335 95
all 15336
imp 15337 95
imp 15338 95
all 15339
imp 15340 95
imp 15341 95
all 15342
imp 15343 95
imp 2258 15344
all 15345
s 6062
+ 15347 0
= 15348 453
imp 15349 95
all 15350
imp 15351 95
+ 458 6062
= 133 15353
imp 15354 95
all 15355
imp 15356 95
imp 15357 95
imp 15352 15358
imp 15359 95
imp 447 15360
imp 614 15361
all 15362
all 15363
imp 15364 1449
imp 15365 95
imp 15366 95
imp 427 15367
imp 15368 95
imp 15369 95
all 15370
imp 15371 95
imp 15372 95
all 15373
imp 15374 95
imp 15375 95
all 15376
imp 15377 95
ind 2258
spec 15376 57 3739
spec 2190 0 3739
mp 2190 15380 15381
intro 15382
mp 15378 15379 15383
imp 2978 2648
all 15385
all 15386
imp 2974 95
imp 15387 15388
imp 15389 95
imp 15390 95
imp 427 15391
imp 15392 95
imp 15393 95
all 15394
imp 15395 95
imp 15396 95
all 15397
imp 15398 95
imp 15399 95
all 15400
imp 15401 95
spec 15400 6124 3739
imp 1491 2648
all 15404
all 15405
imp 15406 1510
imp 15407 95
imp 15408 95
imp 427 15409
imp 15410 95
imp 15411 95
all 15412
imp 15413 95
imp 15414 95
all 15415
imp 15416 95
* 118 549
s 15418
+ 15419 0
= 15420 2961
imp 15421 95
all 15422
imp 15423 95
+ 2966 15418
= 20 15425
imp 15426 95
all 15427
imp 15428 95
imp 15429 95
imp 15424 15430
imp 15431 95
imp 15432 95
imp 15387 15433
imp 15434 95
imp 15435 95
imp 427 15436
imp 15437 95
imp 15438 95
all 15439
imp 15440 95
imp 15441 95
all 15442
imp 15443 95
imp 15417 15444
* 8 502
s 15446
+ 15447 0
= 15448 453
imp 15449 95
all 15450
imp 15451 95
+ 458 15446
= 133 15453
imp 15454 95
all 15455
imp 15456 95
imp 15457 95
imp 15452 15458
imp 15459 95
imp 447 15460
imp 1023 15461
all 15462
all 15463
imp 15464 1099
imp 15465 95
imp 15466 95
imp 427 15467
imp 15468 95
imp 15469 95
all 15470
imp 15471 95
imp 15472 95
all 15473
imp 15474 95
imp 1114 15461
all 15476
all 15477
s 6059
+ 15479 0
= 15480 1123
imp 15481 95
all 15482
imp 15483 95
+ 1128 6059
= 20 15485
imp 15486 95
all 15487
imp 15488 95
imp 15489 95
imp 15484 15490
imp 15491 95
imp 15492 95
imp 15478 15493
imp 15494 95
imp 15495 95
imp 427 15496
imp 15497 95
imp 15498 95
all 15499
imp 15500 95
imp 15501 95
all 15502
imp 15503 95
imp 15475 15504
all 15505
spec 2254 20 3739
spec 15506 8 15507
spec 15445 0 15508
mp 2221 15509 3739
mp 2251 15403 15510
intro 15511
mp 15402 3739 15512
intro 15513
gen 15514
mp 2257 3739 15515
intro 15516
dne 15517
intro 15518
gen 15519
mp 15346 15384 15520
gen 15521
mp 2260 15330 15522
intro 15523
* 133 549
s 15525
+ 15526 0
= 15527 2961
imp 15528 95
all 15529
imp 15530 95
+ 2966 15525
= 20 15532
imp 15533 95
all 15534
imp 15535 95
imp 15536 95
imp 15531 15537
imp 15538 95
imp 15539 95
imp 15387 15540
imp 15541 95
imp 15542 95
imp 427 15543
imp 15544 95
imp 15545 95
all 15546
imp 15547 95
imp 15548 95
all 15549
imp 15550 95
= 175 474
imp 15552 95
all 15553
imp 15554 95
imp 15555 15461
all 15556
all 15557
* 409 512
s 15559
+ 15560 0
s 550
* 15562 8
s 15563
= 15561 15564
imp 15565 95
all 15566
imp 15567 95
* 0 15564
+ 15569 15559
= 20 15570
imp 15571 95
all 15572
imp 15573 95
imp 15574 95
imp 15568 15575
imp 15576 95
imp 15577 95
imp 15558 15578
imp 15579 95
imp 15580 95
imp 427 15581
imp 15582 95
imp 15583 95
all 15584
imp 15585 95
imp 15586 95
all 15587
imp 15588 95
= 10 738
imp 15590 95
all 15591
imp 15592 95
* 0 738
+ 15594 8
= 549 15595
imp 15596 95
all 15597
imp 15598 95
imp 15599 95
imp 15593 15600
imp 15601 95
imp 15602 447
imp 15555 15603
all 15604
all 15605
imp 15606 95
imp 15577 15607
imp 15608 95
imp 15609 95
all 15610
imp 15611 95
imp 15612 95
all 15613
imp 875 447
imp 7267 15615
all 15616
all 15617
imp 15618 95
imp 7263 15619
imp 15620 95
imp 15621 95
all 15622
imp 15623 95
imp 15624 95
all 15625
imp 15626 95
* 20 133
= 502 1031
imp 15629 95
all 15630
imp 15631 95
imp 15632 95
imp 1029 15633
imp 15634 95
imp 15635 447
imp 1023 15636
all 15637
all 15638
imp 15639 95
imp 1019 15640
imp 15641 95
imp 15642 95
all 15643
imp 15644 95
imp 15645 95
all 15646
imp 15647 95
all 15648
all 15649
spec 1054 8 3739
spec 15650 0 15651
spec 1052 292 15652
spec 15627 15628 15653
imp 7267 2580
all 15655
all 15656
* 549 473
s 15658
+ 15659 0
= 15660 7250
imp 15661 95
all 15662
imp 15663 95
+ 7255 15658
= 20 15665
imp 15666 95
all 15667
imp 15668 95
imp 15669 95
imp 15664 15670
imp 15671 95
imp 15672 95
imp 15657 15673
imp 15674 95
imp 15675 95
imp 427 15676
imp 15677 95
imp 15678 95
all 15679
imp 15680 95
imp 15681 95
all 15682
imp 15683 95
= 175 1629
imp 15685 95
all 15686
imp 15687 95
* 8 1158
s 15689
+ 15690 0
= 15691 453
imp 15692 95
all 15693
imp 15694 95
+ 458 15689
= 133 15696
imp 15697 95
all 15698
imp 15699 95
imp 15700 95
imp 15695 15701
imp 15702 95
imp 447 15703
imp 15688 15704
all 15705
all 15706
* 512 502
s 15708
+ 15709 0
s 474
* 15711 8
s 15712
= 15710 15713
imp 15714 95
all 15715
imp 15716 95
* 0 15713
+ 15718 15708
= 20 15719
imp 15720 95
all 15721
imp 15722 95
imp 15723 95
imp 15717 15724
imp 15725 95
imp 15726 95
imp 15707 15727
imp 15728 95
imp 15729 95
imp 427 15730
imp 15731 95
imp 15732 95
all 15733
imp 15734 95
imp 15735 95
all 15736
imp 15737 95
= 118 420
imp 15739 95
all 15740
imp 15741 95
imp 15742 95
imp 418 15743
imp 15744 95
= 409 440
imp 15746 95
all 15747
imp 15748 95
imp 15749 95
imp 438 15750
imp 15751 95
= 409 2572
imp 15753 95
all 15754
imp 15755 95
imp 15756 95
imp 2571 15757
imp 15758 95
imp 15752 15759
imp 7267 15760
all 15761
all 15762
= 118 15665
imp 15764 95
all 15765
imp 15766 95
imp 15767 95
imp 15664 15768
imp 15769 95
imp 15770 95
imp 15763 15771
imp 15772 95
imp 15773 95
imp 15745 15774
imp 15775 95
imp 15776 95
all 15777
imp 15778 95
spec 15736 8 3739
spec 15777 0 3739
= 254 550
imp 15782 95
all 15783
imp 15784 95
= 254 513
imp 15786 95
all 15787
imp 15788 95
= 10 3410
imp 15790 95
all 15791
imp 15792 95
+ 3415 8
= 409 15794
imp 15795 95
all 15796
imp 15797 95
imp 15798 95
imp 15793 15799
imp 15800 95
= 10 3312
imp 15802 95
all 15803
imp 15804 95
+ 3317 8
= 118 15806
imp 15807 95
all 15808
imp 15809 95
imp 15810 95
imp 15805 15811
imp 15812 95
imp 15801 15813
imp 15789 15814
spec 15605 1 3739
spec 15815 57 15816
spec 325 409 3739
mp 15785 15817 15818
mp 10785 15819 3739
mp 427 3739 15820
= 8 512
imp 15822 95
* 451 409
s 15824
= 15448 15825
imp 15826 95
all 15827
imp 15828 95
* 0 15825
+ 15830 15446
= 549 15831
imp 15832 95
all 15833
imp 15834 95
imp 15835 95
imp 15829 15836
imp 15837 95
+ 451 0
= 15839 474
imp 15840 95
all 15841
imp 15842 95
= 298 1166
imp 15844 95
all 15845
imp 15846 95
imp 10830 2731
imp 15847 15848
* 0 473
imp 1038 15602
imp 15688 15851
all 15852
spec 15853 9 3739
spec 15849 15850 15854
= 298 9
imp 15856 95
all 15857
imp 15858 95
imp 4027 15859
spec 181 9 3739
spec 15860 512 15861
mp 544 15862 3739
mp 15843 15855 15863
= 10 10802
imp 15865 95
all 15866
imp 15867 95
+ 10807 8
= 512 15869
imp 15870 95
all 15871
imp 15872 95
imp 15873 95
imp 15868 15874
imp 15875 95
= 2567 10817
imp 15877 95
all 15878
imp 15879 95
+ 10822 2565
= 512 15881
imp 15882 95
all 15883
imp 15884 95
imp 15885 95
imp 15880 15886
imp 15887 95
imp 15876 15888
imp 12264 15889
* 451 512
s 15891
= 15691 15892
imp 15893 95
all 15894
imp 15895 95
* 0 15892
+ 15897 15689
= 473 15898
imp 15899 95
all 15900
imp 15901 95
imp 15902 95
imp 15896 15903
imp 15904 95
imp 1038 15905
imp 432 15906
all 15907
spec 15908 8 3739
spec 15890 0 15909
mp 544 15910 3739
all 15853
imp 2035 1071
all 15913
all 15914
= 548 1166
imp 15916 95
all 15917
imp 15918 95
imp 965 15876
imp 15919 15920
imp 15915 15921
imp 8781 1038
imp 1701 15923
all 15924
all 15925
imp 15602 1038
imp 15688 15927
imp 15926 15928
all 15929
imp 9072 1070
imp 860 15931
all 15932
all 15933
imp 875 1070
imp 1078 15935
imp 15934 15936
all 15937
all 15938
* 174 1158
s 15940
= 10 15941
imp 15942 95
all 15943
imp 15944 95
* 0 15941
+ 15946 8
= 1279 15947
imp 15948 95
all 15949
imp 15950 95
imp 15951 95
imp 15945 15952
imp 15953 95
= 428 868
imp 15955 95
all 15956
imp 15957 95
imp 15958 95
imp 866 15959
imp 15960 95
imp 15954 15961
imp 860 15962
all 15963
all 15964
= 473 984
imp 15966 95
all 15967
imp 15968 95
imp 15969 95
imp 982 15970
imp 15971 95
imp 15972 8781
imp 1078 15973
imp 15965 15974
all 15975
all 15976
all 15977
* 174 1279
s 15979
= 10 15980
imp 15981 95
all 15982
imp 15983 95
* 0 15980
+ 15985 8
= 1242 15986
imp 15987 95
all 15988
imp 15989 95
imp 15990 95
imp 15984 15991
imp 15992 95
imp 15993 875
imp 860 15994
all 15995
all 15996
imp 1085 9072
imp 1078 15998
imp 15997 15999
all 16000
all 16001
all 16002
all 16003
= 1271 1063
imp 16005 95
all 16006
imp 16007 95
imp 16008 95
imp 1061 16009
imp 16010 95
imp 16011 875
imp 860 16012
all 16013
all 16014
= 1279 868
imp 16016 95
all 16017
imp 16018 95
imp 16019 95
imp 866 16020
imp 16021 95
imp 1085 16022
imp 1078 16023
imp 16015 16024
all 16025
all 16026
all 16027
all 16028
all 16029
spec 1094 409 3739
spec 16030 133 16031
spec 16004 118 16032
spec 15978 20 16033
spec 15939 513 16034
spec 15930 8 16035
spec 15922 0 16036
mp 15912 16037 3739
mp 15555 16038 3739
mp 447 16039 3739
mp 15602 15911 16040
mp 15838 15864 16041
intro 16042
= 28 473
imp 16044 95
all 16045
imp 16046 95
imp 2477 4027
imp 127 16048
spec 216 8 3739
spec 16049 512 16050
= 548 9
imp 16052 95
all 16053
imp 16054 95
imp 16055 127
spec 652 8 3739
spec 16056 512 16057
mp 15555 16058 3739
mp 16047 16051 16059
mp 15823 16060 3739
mp 544 16043 16061
mp 15460 3739 16062
intro 16063
* 20 428
s 16065
+ 16066 0
s 9
* 16068 133
s 16069
= 16067 16070
imp 16071 95
all 16072
imp 16073 95
* 0 16070
+ 16075 16065
= 409 16076
imp 16077 95
all 16078
imp 16079 95
imp 16080 95
imp 16074 16081
imp 16082 95
subst 2436 8 512 3739 12714
* 2039 133
s 16085
= 2567 16086
imp 16087 95
all 16088
imp 16089 95
* 0 16086
+ 16091 2565
= 409 16092
imp 16093 95
all 16094
imp 16095 95
imp 16096 95
imp 16090 16097
imp 16098 95
* 474 118
s 16100
= 10 16101
imp 16102 95
all 16103
imp 16104 95
* 0 16101
+ 16106 8
= 133 16107
imp 16108 95
all 16109
imp 16110 95
imp 16111 95
imp 16105 16112
imp 16113 95
= 1220 16101
imp 16115 95
all 16116
imp 16117 95
+ 16106 512
= 133 16119
imp 16120 95
all 16121
imp 16122 95
imp 16123 95
imp 16118 16124
imp 16125 95
* 1166 133
s 16127
= 5227 16128
imp 16129 95
all 16130
imp 16131 95
* 0 16128
+ 16133 473
= 409 16134
imp 16135 95
all 16136
imp 16137 95
imp 16138 95
imp 16132 16139
imp 16140 95
= 10 16128
imp 16142 95
all 16143
imp 16144 95
+ 16133 8
= 409 16146
imp 16147 95
all 16148
imp 16149 95
imp 16150 95
imp 16145 16151
imp 16152 95
imp 16153 12572
imp 16141 16154
* 1629 409
s 16156
= 175 16157
imp 16158 95
all 16159
imp 16160 95
* 0 16157
+ 16162 20
= 549 16163
imp 16164 95
all 16165
imp 16166 95
imp 16167 95
imp 16161 16168
imp 16169 95
= 10 16157
imp 16171 95
all 16172
imp 16173 95
+ 16162 8
= 549 16175
imp 16176 95
all 16177
imp 16178 95
imp 16179 95
imp 16174 16180
imp 16181 95
imp 16182 110
imp 16170 16183
all 16184
imp 15876 110
imp 10815 16186
all 16187
all 16188
= 473 815
imp 16190 95
all 16191
imp 16192 95
imp 16193 95
imp 813 16194
imp 16195 95
= 473 958
imp 16197 95
all 16198
imp 16199 95
imp 16200 95
imp 957 16201
imp 16202 95
imp 16203 110
imp 16196 16204
all 16205
all 16206
all 16207
spec 971 118 3739
spec 16208 20 16209
spec 16189 512 16210
spec 16185 549 16211
spec 16155 0 16212
* 474 409
s 16214
= 1220 16215
imp 16216 95
all 16217
imp 16218 95
* 0 16215
+ 16220 512
= 549 16221
imp 16222 95
all 16223
imp 16224 95
imp 16225 95
imp 16219 16226
imp 16227 95
= 5227 474
imp 16229 95
all 16230
imp 16231 95
= 3198 1166
imp 16233 95
all 16234
imp 16235 95
* 1166 549
s 16237
= 10 16238
imp 16239 95
all 16240
imp 16241 95
* 0 16238
+ 16243 8
= 512 16244
imp 16245 95
all 16246
imp 16247 95
imp 16248 95
imp 16242 16249
imp 16250 95
imp 16251 16153
imp 16236 16252
spec 15853 512 3739
spec 16253 549 16254
spec 98 513 3739
mp 16232 16255 16256
mp 16228 16257 3739
mp 16126 16213 16258
= 175 778
imp 16260 95
all 16261
imp 16262 95
* 0 778
+ 16264 20
= 409 16265
imp 16266 95
all 16267
imp 16268 95
imp 16269 95
imp 16263 16270
imp 16271 95
subst 16272 8 512 3739 3739
mp 16114 16259 16273
subst 16099 549 0 16274 3739
subst 16083 512 8 16084 16275
mp 15460 3739 16276
intro 16277
mp 15823 16064 16278
intro 16279
dne 16280
intro 16281
intro 16282
gen 16283
gen 16284
mp 15558 3739 16285
mp 15577 16286 3739
intro 16287
mp 15580 15821 16288
intro 16289
mp 15583 15781 16290
intro 16291
mp 15779 15780 16292
intro 16293
intro 16294
mp 15606 3739 3739
intro 16296
intro 16297
mp 15608 3739 16298
intro 16299
dne 16300
mp 15606 16295 16301
intro 16302
mp 15577 3739 3739
intro 16304
intro 16305
mp 15608 3739 16306
intro 16307
dne 16308
mp 15577 16303 16309
intro 16310
mp 15609 16311 3739
mp 15738 3739 16312
intro 16313
gen 16314
mp 15611 3739 16315
intro 16316
dne 16317
mp 15684 3739 16318
intro 16319
gen 16320
mp 15614 15654 16321
intro 16322
dne 16323
intro 16324
mp 1019 3739 3739
intro 16326
intro 16327
mp 2211 3739 16328
intro 16329
dne 16330
mp 1019 16325 16331
intro 16332
mp 2210 3739 3739
intro 16334
intro 16335
mp 2211 3739 16336
intro 16337
dne 16338
mp 2210 16333 16339
intro 16340
mp 2212 3739 3739
intro 16342
intro 16343
mp 2214 3739 16344
intro 16345
dne 16346
mp 2212 16341 16347
intro 16348
mp 2214 3739 11279
intro 16350
dne 16351
mp 427 16349 16352
intro 16353
mp 2215 16354 3739
mp 15589 3739 16355
intro 16356
gen 16357
mp 2217 3739 16358
intro 16359
dne 16360
mp 15551 3739 16361
intro 16362
gen 16363
mp 2220 3739 16364
intro 16365
dne 16366
intro 16367
gen 16368
gen 16369
gen 16370
mp 2255 15524 16371
intro 16372
= 57 420
imp 16374 95
all 16375
imp 16376 95
imp 16377 95
imp 418 16378
imp 16379 95
= 57 440
imp 16381 95
all 16382
imp 16383 95
imp 16384 95
imp 438 16385
imp 16386 95
* 8 133
s 16388
+ 16389 0
= 16390 453
imp 16391 95
all 16392
imp 16393 95
+ 458 16388
= 57 16395
imp 16396 95
all 16397
imp 16398 95
imp 16399 95
imp 16394 16400
imp 16401 95
imp 16387 16402
imp 614 16403
all 16404
all 16405
imp 16380 95
imp 16406 16407
imp 16408 95
imp 16409 95
imp 16380 16410
imp 16411 95
imp 16412 95
all 16413
imp 16414 95
spec 2188 57 3739
s 255
= 412 16417
imp 16418 95
all 16419
imp 16420 95
* 0 16417
+ 16422 57
= 57 16423
imp 16424 95
all 16425
imp 16426 95
imp 16427 95
imp 16421 16428
imp 16429 95
* 174 57
s 16431
= 10 16432
imp 16433 95
all 16434
imp 16435 95
* 0 16432
+ 16437 8
= 57 16438
imp 16439 95
all 16440
imp 16441 95
imp 16442 95
imp 16436 16443
imp 16444 95
s 14309
+ 16446 0
* 451 57
s 16448
= 16447 16449
imp 16450 95
all 16451
imp 16452 95
* 0 16449
+ 16454 14309
= 57 16455
imp 16456 95
all 16457
imp 16458 95
imp 16459 95
imp 16453 16460
imp 16461 95
imp 16445 16462
imp 614 16463
all 16464
all 16465
imp 16430 95
imp 16466 16467
imp 16468 95
imp 16469 95
imp 16430 16470
imp 16471 95
spec 16413 57 3739
+ 411 1
= 16474 16417
spec 16419 1 3739
= 16474 0
= 0 16417
= 16417 0
= 16417 199
refl 16417
law 16481
subst 16480 255 57 11050 16482
subst 16479 411 2283 6847 16483
subst 16478 16417 2283 16484 16482
= 16474 2
refl 16474
law 16487
subst 16486 411 2283 6847 16488
subst 16477 10649 2283 10653 16489
subst 16477 2283 16417 16485 16490
mp 16475 16476 16491
intro 16492
mp 16421 3739 16493
* 1 16417
+ 16495 57
= 57 16496
spec 16425 1 3739
= 0 16496
= 16496 0
= 16496 2261
= 16495 0
* 1 2283
spec 55 2283 3739
= 16495 54
refl 16495
law 16506
subst 16505 16417 2283 16484 16507
subst 16502 16503 1 16504 16508
refl 16496
law 16510
subst 16501 16495 1 16509 16511
subst 16500 6781 57 6788 16512
subst 16499 16496 57 16513 16511
mp 16497 16498 16514
intro 16515
mp 16427 16494 16516
intro 16517
mp 16430 3739 16518
= 175 20
imp 16520 95
all 16521
imp 16522 95
spec 187 8 3739
= 5 20
imp 16525 95
all 16526
imp 16527 95
= 548 1
imp 16529 95
all 16530
imp 16531 95
imp 103 4027
imp 16532 16533
= 511 20
imp 16535 95
all 16536
imp 16537 95
imp 114 12402
imp 16538 16539
all 16540
spec 131 9 3739
spec 16541 1 16542
spec 16534 8 16543
mp 614 16544 3739
spec 103 8 3739
mp 16528 16545 16546
mp 16523 16524 16547
intro 16548
dne 16549
intro 16550
intro 16551
gen 16552
gen 16553
mp 16466 3739 16554
mp 16430 16555 16518
intro 16556
mp 16469 16519 16557
intro 16558
mp 16472 16473 16559
intro 16560
mp 16415 16416 16561
intro 16562
gen 16563
mp 2191 16373 16564
intro 16565
= 298 20
imp 16567 95
all 16568
imp 16569 95
imp 16570 197
= 28 292
imp 16572 95
all 16573
imp 16574 95
= 1156 550
= 472 2041
imp 16577 95
all 16578
imp 16579 95
+ 2046 409
= 20 16581
imp 16582 95
all 16583
imp 16584 95
imp 16585 95
imp 16580 16586
imp 16587 95
imp 16588 95
imp 2038 16589
imp 16590 95
imp 16591 95
imp 427 16592
imp 16593 95
imp 16594 95
all 16595
imp 16596 95
imp 16597 95
all 16598
imp 16599 95
imp 16600 1853
imp 16601 95
imp 16602 95
imp 16576 16603
imp 16604 95
imp 16605 95
all 16606
imp 16607 95
imp 16608 95
all 16609
imp 16610 95
imp 16611 95
all 16612
imp 16613 95
imp 16614 95
all 16615
imp 16616 95
imp 16575 16617
imp 16618 95
imp 16571 16619
imp 16620 95
imp 16621 95
all 16622
imp 16623 95
all 16624
imp 2159 16625
all 16626
imp 396 197
= 28 1
imp 16629 95
all 16630
imp 16631 95
= 1156 1
= 472 414
imp 16634 95
all 16635
imp 16636 95
+ 419 409
= 20 16638
imp 16639 95
all 16640
imp 16641 95
imp 16642 95
imp 16637 16643
imp 16644 95
imp 16645 95
imp 617 16646
imp 16647 95
imp 16648 95
imp 427 16649
imp 16650 95
imp 16651 95
all 16652
imp 16653 95
imp 16654 95
all 16655
imp 16656 95
imp 16657 1853
imp 16658 95
imp 16659 95
imp 16633 16660
imp 16661 95
imp 16662 95
all 16663
imp 16664 95
imp 16665 95
all 16666
imp 16667 95
imp 16668 95
all 16669
imp 16670 95
imp 16671 95
all 16672
imp 16673 95
imp 16632 16674
imp 16675 95
imp 16628 16676
imp 16677 95
imp 16678 95
all 16679
imp 16680 95
all 16681
ind 2159
imp 319 406
imp 222 95
all 16685
imp 16686 95
= 408 1
imp 16657 586
imp 16689 95
imp 16690 95
imp 16688 16691
imp 16692 95
imp 16693 95
all 16694
imp 16695 95
imp 16696 95
all 16697
imp 16698 95
imp 16699 95
all 16700
imp 16701 95
imp 16702 95
all 16703
imp 16704 95
imp 16687 16705
imp 16706 95
imp 16684 16707
imp 16708 95
spec 16679 1 3739
imp 319 16709
spec 609 1 3739
spec 16711 0 16712
mp 319 16713 6629
mp 16709 16710 16714
intro 16715
mp 16681 3739 16716
intro 16717
imp 319 1354
imp 16657 1998
imp 16720 95
imp 16721 95
imp 16688 16722
imp 16723 95
imp 16724 95
all 16725
imp 16726 95
imp 16727 95
all 16728
imp 16729 95
imp 16730 95
all 16731
imp 16732 95
imp 16733 95
all 16734
imp 16735 95
imp 16687 16736
imp 16737 95
imp 16719 16738
imp 16739 95
spec 16679 57 3739
spec 1435 1 3739
subst 16740 1 0 12723 16742
mp 16740 16741 16743
intro 16744
mp 16681 3739 16745
intro 16746
mp 198 16718 16747
intro 16748
dne 16749
gen 16750
mp 16682 16683 16751
spec 204 0 3739
mp 198 16753 3739
= 2091 118
imp 16755 95
all 16756
imp 16757 95
imp 16758 197
= 119 510
imp 16760 95
all 16761
imp 16762 95
= 1889 513
imp 2125 1966
imp 16765 95
imp 16766 95
imp 16764 16767
imp 16768 95
imp 16769 95
all 16770
imp 16771 95
imp 16772 95
all 16773
imp 16774 95
imp 16775 95
all 16776
imp 16777 95
imp 16778 95
all 16779
imp 16780 95
imp 16763 16781
imp 16782 95
imp 16759 16783
imp 16784 95
imp 16785 95
all 16786
imp 16787 95
imp 16538 197
= 28 133
imp 16790 95
all 16791
imp 16792 95
= 1156 512
imp 1914 1853
imp 16795 95
imp 16796 95
imp 16794 16797
imp 16798 95
imp 16799 95
all 16800
imp 16801 95
imp 16802 95
all 16803
imp 16804 95
imp 16805 95
all 16806
imp 16807 95
imp 16808 95
all 16809
imp 16810 95
imp 16793 16811
imp 16812 95
imp 16789 16813
imp 16814 95
imp 16815 95
all 16816
= 472 20
imp 16818 95
all 16819
imp 16820 95
imp 16821 197
= 28 409
imp 16823 95
all 16824
imp 16825 95
= 1156 473
imp 1621 1853
imp 16828 95
imp 16829 95
imp 16827 16830
imp 16831 95
imp 16832 95
all 16833
imp 16834 95
imp 16835 95
all 16836
imp 16837 95
imp 16838 95
all 16839
imp 16840 95
imp 16841 95
all 16842
imp 16843 95
imp 16826 16844
imp 16845 95
imp 16822 16846
imp 16847 95
imp 16848 95
all 16849
imp 16850 95
spec 16851 0 3739
= 1762 133
imp 16853 95
all 16854
imp 16855 95
imp 16856 197
= 134 471
imp 16858 95
all 16859
imp 16860 95
= 1585 474
imp 1803 3803
imp 16863 95
imp 16864 95
imp 16862 16865
imp 16866 95
imp 16867 95
all 16868
imp 16869 95
imp 16870 95
all 16871
imp 16872 95
imp 16873 95
all 16874
imp 16875 95
imp 16876 95
all 16877
imp 16878 95
imp 16861 16879
imp 16880 95
imp 16857 16881
imp 16882 95
imp 16883 95
all 16884
imp 16885 95
= 472 292
imp 16887 95
all 16888
imp 16889 95
imp 16890 197
= 2030 473
imp 1621 2069
imp 16893 95
imp 16894 95
imp 16892 16895
imp 16896 95
imp 16897 95
all 16898
imp 16899 95
imp 16900 95
all 16901
imp 16902 95
imp 16903 95
all 16904
imp 16905 95
imp 16906 95
all 16907
imp 16908 95
imp 2458 16909
imp 16910 95
imp 16891 16911
imp 16912 95
imp 16913 95
all 16914
imp 11509 197
= 28 549
imp 16917 95
all 16918
imp 16919 95
= 1156 502
imp 1278 6349
imp 16922 95
imp 16923 95
imp 427 16924
imp 16925 95
imp 16926 95
all 16927
imp 16928 95
imp 16929 95
all 16930
imp 16931 95
imp 16932 1853
imp 16933 95
imp 16934 95
imp 16921 16935
imp 16936 95
imp 16937 95
all 16938
imp 16939 95
imp 16940 95
all 16941
imp 16942 95
imp 16943 95
all 16944
imp 16945 95
imp 16946 95
all 16947
imp 16948 95
imp 16920 16949
imp 16950 95
imp 16916 16951
imp 16952 95
imp 16953 95
all 16954
imp 16955 95
spec 16956 9 3739
+ 15562 0
= 16958 409
imp 16959 95
all 16960
imp 16961 95
imp 16962 197
= 2557 550
imp 16964 95
all 16965
imp 16966 95
= 2732 1166
imp 7467 467
all 16969
all 16970
= 472 7450
imp 16972 95
all 16973
imp 16974 95
+ 7455 409
= 20 16976
imp 16977 95
all 16978
imp 16979 95
imp 16980 95
imp 16975 16981
imp 16982 95
imp 16983 95
imp 16971 16984
imp 16985 95
imp 16986 95
imp 427 16987
imp 16988 95
imp 16989 95
all 16990
imp 16991 95
imp 16992 95
all 16993
imp 16994 95
imp 1593 4296
imp 16996 95
imp 16997 95
imp 427 16998
imp 16999 95
imp 17000 95
all 17001
imp 17002 95
imp 17003 95
all 17004
imp 17005 95
imp 17006 1736
imp 17007 95
imp 17008 95
imp 16995 17009
imp 17010 95
imp 17011 95
imp 16968 17012
imp 17013 95
imp 17014 95
all 17015
imp 17016 95
imp 17017 95
all 17018
imp 17019 95
imp 17020 95
all 17021
imp 17022 95
imp 17023 95
all 17024
imp 17025 95
imp 16967 17026
imp 17027 95
imp 16963 17028
imp 17029 95
imp 17030 95
all 17031
imp 17032 95
imp 16856 222
imp 1656 1810
imp 17035 95
imp 17036 95
imp 1803 17037
imp 17038 95
imp 17039 95
imp 16862 17040
imp 17041 95
imp 17042 95
all 17043
imp 17044 95
imp 17045 95
all 17046
imp 17047 95
imp 17048 95
all 17049
imp 17050 95
imp 17051 95
all 17052
imp 17053 95
imp 16861 17054
imp 17055 95
imp 17034 17056
imp 17057 95
spec 17031 11 3739
= 16958 8
imp 17060 95
all 17061
imp 17062 95
= 21 1
imp 17063 17064
= 11 550
imp 17066 95
all 17067
imp 17068 95
= 408 1166
+ 549 409
* 65 17071
= 17072 20
imp 17073 95
imp 577 17074
imp 17075 95
imp 17076 95
imp 540 17077
imp 17078 95
imp 17079 95
imp 16995 17080
imp 17081 95
imp 17082 95
imp 17070 17083
imp 17084 95
imp 17085 95
all 17086
imp 17087 95
imp 17088 95
all 17089
imp 17090 95
imp 17091 95
all 17092
imp 17093 95
imp 17094 95
all 17095
imp 17096 95
imp 17069 17097
imp 17098 95
imp 17065 17099
imp 17100 95
refl 118
law 17102
subst 2550 118 174 3739 17103
= 472 118
imp 17105 95
all 17106
imp 17107 95
imp 17108 364
= 1889 473
imp 1621 1941
imp 17111 95
imp 17112 95
imp 17110 17113
imp 17114 95
imp 17115 95
all 17116
imp 17117 95
imp 17118 95
all 17119
imp 17120 95
imp 17121 95
all 17122
imp 17123 95
imp 17124 95
all 17125
imp 17126 95
imp 12442 17127
imp 17128 95
imp 17109 17129
imp 17130 95
= 5331 133
imp 17132 95
all 17133
imp 17134 95
imp 17135 363
= 134 549
imp 17137 95
all 17138
imp 17139 95
= 1585 502
imp 1656 3604
imp 17142 95
imp 17143 95
imp 16932 17144
imp 17145 95
imp 17146 95
imp 17141 17147
imp 17148 95
imp 17149 95
all 17150
imp 17151 95
imp 17152 95
all 17153
imp 17154 95
imp 17155 95
all 17156
imp 17157 95
imp 17158 95
all 17159
imp 17160 95
imp 17140 17161
imp 17162 95
imp 17136 17163
imp 17164 95
= 5331 510
imp 17166 95
all 17167
imp 17168 95
imp 17169 197
= 511 549
imp 17171 95
all 17172
imp 17173 95
= 1696 502
imp 16932 1739
imp 17176 95
imp 17177 95
imp 17175 17178
imp 17179 95
imp 17180 95
all 17181
imp 17182 95
imp 17183 95
all 17184
imp 17185 95
imp 17186 95
all 17187
imp 17188 95
imp 17189 95
all 17190
imp 17191 95
imp 17174 17192
imp 17193 95
imp 17170 17194
imp 17195 95
= 16958 510
imp 17197 95
all 17198
imp 17199 95
imp 17200 16629
= 511 550
imp 17202 95
all 17203
imp 17204 95
= 1696 1166
* 65 11877
= 17207 20
imp 17208 95
imp 577 17209
imp 17210 95
imp 17211 95
imp 1732 17212
imp 17213 95
imp 17214 95
imp 16995 17215
imp 17216 95
imp 17217 95
imp 17206 17218
imp 17219 95
imp 17220 95
all 17221
imp 17222 95
imp 17223 95
all 17224
imp 17225 95
imp 17226 95
all 17227
imp 17228 95
imp 17229 95
all 17230
imp 17231 95
imp 17205 17232
imp 17233 95
imp 17201 17234
imp 17235 95
imp 17196 17236
imp 17165 17237
= 1220 409
imp 17239 95
all 17240
imp 17241 95
imp 17242 364
= 2557 512
imp 17244 95
all 17245
imp 17246 95
= 2732 428
imp 17006 1662
imp 17249 95
imp 17250 95
imp 1270 17251
imp 17252 95
imp 17253 95
imp 17248 17254
imp 17255 95
imp 17256 95
all 17257
imp 17258 95
imp 17259 95
all 17260
imp 17261 95
imp 17262 95
all 17263
imp 17264 95
imp 17265 95
all 17266
imp 17267 95
imp 17247 17268
imp 17269 95
imp 17243 17270
imp 17271 95
= 1220 471
imp 17273 95
all 17274
imp 17275 95
imp 17276 197
= 472 512
imp 17278 95
all 17279
imp 17280 95
+ 474 118
= 17282 428
= 511 1778
imp 17284 95
all 17285
imp 17286 95
+ 1783 133
= 20 17288
imp 17289 95
all 17290
imp 17291 95
imp 17292 95
imp 17287 17293
imp 17294 95
imp 17295 95
imp 1775 17296
imp 17297 95
imp 17298 95
imp 427 17299
imp 17300 95
imp 17301 95
all 17302
imp 17303 95
imp 17304 95
all 17305
imp 17306 95
imp 17307 1736
imp 17308 95
imp 17309 95
imp 1270 17310
imp 17311 95
imp 17312 95
imp 17283 17313
imp 17314 95
imp 17315 95
all 17316
imp 17317 95
imp 17318 95
all 17319
imp 17320 95
imp 17321 95
all 17322
imp 17323 95
imp 17324 95
all 17325
imp 17326 95
imp 17281 17327
imp 17328 95
imp 17277 17329
imp 17330 95
+ 7248 0
= 17332 471
imp 17333 95
all 17334
imp 17335 95
imp 17336 222
= 472 513
imp 17338 95
all 17339
imp 17340 95
= 17282 1629
imp 7728 467
all 17343
all 17344
= 472 7711
imp 17346 95
all 17347
imp 17348 95
+ 7716 409
= 20 17350
imp 17351 95
all 17352
imp 17353 95
imp 17354 95
imp 17349 17355
imp 17356 95
imp 17357 95
imp 17345 17358
imp 17359 95
imp 17360 95
imp 427 17361
imp 17362 95
imp 17363 95
all 17364
imp 17365 95
imp 17366 95
all 17367
imp 17368 95
imp 17307 1810
imp 17370 95
imp 17371 95
imp 17369 17372
imp 17373 95
imp 17374 95
imp 17342 17375
imp 17376 95
imp 17377 95
all 17378
imp 17379 95
imp 17380 95
all 17381
imp 17382 95
imp 17383 95
all 17384
imp 17385 95
imp 17386 95
all 17387
imp 17388 95
imp 17341 17389
imp 17390 95
imp 17337 17391
imp 17392 95
imp 17331 17393
imp 17272 17394
all 17395
= 5227 118
imp 17397 95
all 17398
imp 17399 95
imp 17400 364
= 119 473
imp 17402 95
all 17403
imp 17404 95
= 1889 1158
= 472 4219
imp 17407 95
all 17408
imp 17409 95
+ 4224 409
= 20 17411
imp 17412 95
all 17413
imp 17414 95
imp 17415 95
imp 17410 17416
imp 17417 95
imp 17418 95
imp 4216 17419
imp 17420 95
imp 17421 95
imp 427 17422
imp 17423 95
imp 17424 95
all 17425
imp 17426 95
imp 17427 95
all 17428
imp 17429 95
imp 17430 1941
imp 17431 95
imp 17432 95
imp 17406 17433
imp 17434 95
imp 17435 95
all 17436
imp 17437 95
imp 17438 95
all 17439
imp 17440 95
imp 17441 95
all 17442
imp 17443 95
imp 17444 95
all 17445
imp 17446 95
imp 17405 17447
imp 17448 95
imp 17401 17449
imp 17450 95
= 5227 292
imp 17452 95
all 17453
imp 17454 95
imp 17455 197
= 2030 1158
imp 17430 2069
imp 17458 95
imp 17459 95
imp 17457 17460
imp 17461 95
imp 17462 95
all 17463
imp 17464 95
imp 17465 95
all 17466
imp 17467 95
imp 17468 95
all 17469
imp 17470 95
imp 17471 95
all 17472
imp 17473 95
imp 12239 17474
imp 17475 95
imp 17456 17476
imp 17477 95
+ 15711 0
= 17479 292
imp 17480 95
all 17481
imp 17482 95
imp 17483 222
= 548 474
imp 17485 95
all 17486
imp 17487 95
= 2030 1594
imp 7944 467
all 17490
all 17491
= 472 7927
imp 17493 95
all 17494
imp 17495 95
+ 7932 409
= 20 17497
imp 17498 95
all 17499
imp 17500 95
imp 17501 95
imp 17496 17502
imp 17503 95
imp 17504 95
imp 17492 17505
imp 17506 95
imp 17507 95
imp 427 17508
imp 17509 95
imp 17510 95
all 17511
imp 17512 95
imp 17513 95
all 17514
imp 17515 95
imp 17516 2128
imp 17517 95
imp 17518 95
imp 17489 17519
imp 17520 95
imp 17521 95
all 17522
imp 17523 95
imp 17524 95
all 17525
imp 17526 95
imp 17527 95
all 17528
imp 17529 95
imp 17530 95
all 17531
imp 17532 95
imp 17488 17533
imp 17534 95
imp 17484 17535
imp 17536 95
imp 17478 17537
imp 17451 17538
all 17539
all 17540
spec 2154 133 3739
spec 17541 20 17542
spec 17396 8 17543
spec 17238 0 17544
mp 17131 17545 3739
mp 16913 17546 3739
subst 17101 174 118 17104 17547
mp 17058 17059 17548
intro 17549
mp 17033 3739 17550
intro 17551
gen 17552
mp 16915 16957 17553
intro 17554
dne 17555
mp 16886 3739 17556
intro 17557
gen 17558
mp 16817 16852 17559
intro 17560
dne 17561
mp 16788 3739 17562
intro 17563
gen 17564
mp 202 16754 17565
intro 17566
dne 17567
mp 16624 3739 17568
intro 17569
= 15839 8
imp 17571 95
all 17572
imp 17573 95
imp 17574 1354
= 11 174
imp 17576 95
all 17577
imp 17578 95
= 408 471
imp 15688 467
all 17581
all 17582
= 472 15713
imp 17584 95
all 17585
imp 17586 95
+ 15718 409
= 20 17588
imp 17589 95
all 17590
imp 17591 95
imp 17592 95
imp 17587 17593
imp 17594 95
imp 17595 95
imp 17583 17596
imp 17597 95
imp 17598 95
imp 427 17599
imp 17600 95
imp 17601 95
all 17602
imp 17603 95
imp 17604 95
all 17605
imp 17606 95
imp 17607 1998
imp 17608 95
imp 17609 95
imp 17580 17610
imp 17611 95
imp 17612 95
all 17613
imp 17614 95
imp 17615 95
all 17616
imp 17617 95
imp 17618 95
all 17619
imp 17620 95
imp 17621 95
all 17622
imp 17623 95
imp 17579 17624
imp 17625 95
imp 17575 17626
imp 17627 95
spec 16622 57 3739
= 298 8
imp 17630 95
all 17631
imp 17632 95
imp 17633 1354
= 11 292
imp 17635 95
all 17636
imp 17637 95
= 408 550
imp 16600 1998
imp 17640 95
imp 17641 95
imp 17639 17642
imp 17643 95
imp 17644 95
all 17645
imp 17646 95
imp 17647 95
all 17648
imp 17649 95
imp 17650 95
all 17651
imp 17652 95
imp 17653 95
all 17654
imp 17655 95
imp 17638 17656
imp 17657 95
imp 17634 17658
imp 17659 95
spec 1435 9 3739
subst 17660 1 0 12723 17661
mp 17628 17629 17662
intro 17663
mp 16624 3739 17664
intro 17665
mp 198 17570 17666
intro 17667
dne 17668
gen 17669
intro 17670
gen 17671
mp 16627 16752 17672
mp 2160 16566 17673
intro 17674
imp 1883 95
= 118 20
imp 17677 95
= 20 118
imp 17679 95
imp 12230 12402
imp 976 17681
spec 216 20 3739
spec 17682 118 17683
imp 2854 95
= 11 409
imp 17686 95
all 17687
imp 17688 95
imp 17685 17689
spec 246 118 3739
spec 17690 20 17691
mp 17676 17692 3739
mp 1888 17684 17693
subst 2417 20 118 3739 12756
mp 17677 3739 17695
intro 17696
mp 17680 17694 17697
imp 1766 17064
imp 1732 17077
imp 17700 95
imp 17701 95
imp 1803 17702
imp 17703 95
imp 17704 95
imp 1768 17705
imp 17706 95
imp 17707 95
all 17708
imp 17709 95
imp 17710 95
all 17711
imp 17712 95
imp 17713 95
all 17714
imp 17715 95
imp 17716 95
all 17717
imp 17718 95
imp 908 17719
imp 17720 95
imp 17699 17721
imp 17722 95
imp 1690 364
imp 1732 1662
imp 17725 95
imp 17726 95
imp 1621 17727
imp 17728 95
imp 17729 95
imp 1697 17730
imp 17731 95
imp 17732 95
all 17733
imp 17734 95
imp 17735 95
all 17736
imp 17737 95
imp 17738 95
all 17739
imp 17740 95
imp 17741 95
all 17742
imp 17743 95
imp 1695 17744
imp 17745 95
imp 17724 17746
imp 17747 95
imp 1579 363
imp 1621 17144
imp 17750 95
imp 17751 95
imp 1586 17752
imp 17753 95
imp 17754 95
all 17755
imp 17756 95
imp 17757 95
all 17758
imp 17759 95
imp 17760 95
all 17761
imp 17762 95
imp 17763 95
all 17764
imp 17765 95
imp 1584 17766
imp 17767 95
imp 17749 17768
imp 17769 95
+ 510 8
= 17771 409
imp 11920 3538
= 2557 549
imp 17774 95
all 17775
imp 17776 95
= 2732 502
imp 17006 4111
imp 17779 95
imp 17780 95
imp 16932 17781
imp 17782 95
imp 17783 95
imp 17778 17784
imp 17785 95
imp 17786 95
all 17787
imp 17788 95
imp 17789 95
all 17790
imp 17791 95
imp 17792 95
all 17793
imp 17794 95
imp 17795 95
all 17796
imp 17797 95
imp 17777 17798
imp 17799 95
imp 17773 17800
imp 17801 95
= 5331 471
imp 17803 95
all 17804
imp 17805 95
imp 17806 197
= 472 549
imp 17808 95
all 17809
imp 17810 95
= 17282 502
imp 16932 17310
imp 17813 95
imp 17814 95
imp 17812 17815
imp 17816 95
imp 17817 95
all 17818
imp 17819 95
imp 17820 95
all 17821
imp 17822 95
imp 17823 95
all 17824
imp 17825 95
imp 17826 95
all 17827
imp 17828 95
imp 17811 17829
imp 17830 95
imp 17807 17831
imp 17832 95
= 16958 471
imp 17834 95
all 17835
imp 17836 95
= 119 1
imp 17837 17838
= 472 550
imp 17840 95
all 17841
imp 17842 95
= 17282 1166
+ 512 133
* 65 17845
= 17846 20
imp 17847 95
imp 577 17848
imp 17849 95
imp 17850 95
imp 17307 17851
imp 17852 95
imp 17853 95
imp 16995 17854
imp 17855 95
imp 17856 95
imp 17844 17857
imp 17858 95
imp 17859 95
all 17860
imp 17861 95
imp 17862 95
all 17863
imp 17864 95
imp 17865 95
all 17866
imp 17867 95
imp 17868 95
all 17869
imp 17870 95
imp 17843 17871
imp 17872 95
imp 17839 17873
imp 17874 95
imp 17833 17875
imp 17802 17876
imp 17772 17877
+ 471 20
= 17879 549
imp 1224 364
imp 1307 1662
imp 17882 95
imp 17883 95
imp 1270 17884
imp 17885 95
imp 17886 95
imp 1233 17887
imp 17888 95
imp 17889 95
all 17890
imp 17891 95
imp 17892 95
all 17893
imp 17894 95
imp 17895 95
all 17896
imp 17897 95
imp 17898 95
all 17899
imp 17900 95
imp 1231 17901
imp 17902 95
imp 17881 17903
imp 17904 95
= 1220 550
imp 17906 95
all 17907
imp 17908 95
imp 17909 197
= 5331 512
imp 17911 95
all 17912
imp 17913 95
+ 1166 118
= 17915 428
= 511 7450
imp 17917 95
all 17918
imp 17919 95
+ 7455 133
= 20 17921
imp 17922 95
all 17923
imp 17924 95
imp 17925 95
imp 17920 17926
imp 17927 95
imp 17928 95
imp 16971 17929
imp 17930 95
imp 17931 95
imp 427 17932
imp 17933 95
imp 17934 95
all 17935
imp 17936 95
imp 17937 95
all 17938
imp 17939 95
imp 17940 1736
imp 17941 95
imp 17942 95
imp 1270 17943
imp 17944 95
imp 17945 95
imp 17916 17946
imp 17947 95
imp 17948 95
all 17949
imp 17950 95
imp 17951 95
all 17952
imp 17953 95
imp 17954 95
all 17955
imp 17956 95
imp 17957 95
all 17958
imp 17959 95
imp 17914 17960
imp 17961 95
imp 17910 17962
imp 17963 95
= 17332 550
imp 17965 95
all 17966
imp 17967 95
imp 17968 222
= 5331 513
imp 17970 95
all 17971
imp 17972 95
= 17915 1629
imp 17940 1810
imp 17975 95
imp 17976 95
imp 17369 17977
imp 17978 95
imp 17979 95
imp 17974 17980
imp 17981 95
imp 17982 95
all 17983
imp 17984 95
imp 17985 95
all 17986
imp 17987 95
imp 17988 95
all 17989
imp 17990 95
imp 17991 95
all 17992
imp 17993 95
imp 17973 17994
imp 17995 95
imp 17969 17996
imp 17997 95
imp 17964 17998
imp 17905 17999
imp 17880 18000
all 18001
= 11921 512
= 5227 512
imp 18004 95
all 18005
imp 18006 95
imp 18007 364
= 4040 473
imp 18009 95
all 18010
imp 18011 95
= 4045 1158
imp 4105 1662
imp 18014 95
imp 18015 95
imp 17430 18016
imp 18017 95
imp 18018 95
imp 18013 18019
imp 18020 95
imp 18021 95
all 18022
imp 18023 95
imp 18024 95
all 18025
imp 18026 95
imp 18027 95
all 18028
imp 18029 95
imp 18030 95
all 18031
imp 18032 95
imp 18012 18033
imp 18034 95
imp 18008 18035
imp 18036 95
= 5227 513
imp 18038 95
all 18039
imp 18040 95
imp 18041 197
= 1220 473
imp 18043 95
all 18044
imp 18045 95
+ 1629 118
= 18047 1158
= 511 7711
imp 18049 95
all 18050
imp 18051 95
+ 7716 133
= 20 18053
imp 18054 95
all 18055
imp 18056 95
imp 18057 95
imp 18052 18058
imp 18059 95
imp 18060 95
imp 17345 18061
imp 18062 95
imp 18063 95
imp 427 18064
imp 18065 95
imp 18066 95
all 18067
imp 18068 95
imp 18069 95
all 18070
imp 18071 95
imp 18072 1736
imp 18073 95
imp 18074 95
imp 17430 18075
imp 18076 95
imp 18077 95
imp 18048 18078
imp 18079 95
imp 18080 95
all 18081
imp 18082 95
imp 18083 95
all 18084
imp 18085 95
imp 18086 95
all 18087
imp 18088 95
imp 18089 95
all 18090
imp 18091 95
imp 18046 18092
imp 18093 95
imp 18042 18094
imp 18095 95
= 17479 513
imp 18097 95
all 18098
imp 18099 95
imp 18100 222
= 1220 474
imp 18102 95
all 18103
imp 18104 95
= 18047 1594
imp 18072 1810
imp 18107 95
imp 18108 95
imp 17516 18109
imp 18110 95
imp 18111 95
imp 18106 18112
imp 18113 95
imp 18114 95
all 18115
imp 18116 95
imp 18117 95
all 18118
imp 18119 95
imp 18120 95
all 18121
imp 18122 95
imp 18123 95
all 18124
imp 18125 95
imp 18105 18126
imp 18127 95
imp 18101 18128
imp 18129 95
imp 18096 18130
imp 18037 18131
imp 18003 18132
all 18133
all 18134
= 1574 473
= 3198 133
imp 18137 95
all 18138
imp 18139 95
imp 18140 364
= 134 502
imp 18142 95
all 18143
imp 18144 95
= 1585 1279
= 472 4366
imp 18147 95
all 18148
imp 18149 95
+ 4371 409
= 20 18151
imp 18152 95
all 18153
imp 18154 95
imp 18155 95
imp 18150 18156
imp 18157 95
imp 18158 95
imp 4363 18159
imp 18160 95
imp 18161 95
imp 427 18162
imp 18163 95
imp 18164 95
all 18165
imp 18166 95
imp 18167 95
all 18168
imp 18169 95
imp 18170 1665
imp 18171 95
imp 18172 95
imp 18146 18173
imp 18174 95
imp 18175 95
all 18176
imp 18177 95
imp 18178 95
all 18179
imp 18180 95
imp 18181 95
all 18182
imp 18183 95
imp 18184 95
all 18185
imp 18186 95
imp 18145 18187
imp 18188 95
imp 18141 18189
imp 18190 95
= 3198 510
imp 18192 95
all 18193
imp 18194 95
imp 18195 197
= 511 502
imp 18197 95
all 18198
imp 18199 95
= 1696 1279
imp 18170 1739
imp 18202 95
imp 18203 95
imp 18201 18204
imp 18205 95
imp 18206 95
all 18207
imp 18208 95
imp 18209 95
all 18210
imp 18211 95
imp 18212 95
all 18213
imp 18214 95
imp 18215 95
all 18216
imp 18217 95
imp 18200 18218
imp 18219 95
imp 18196 18220
imp 18221 95
+ 2039 0
= 18223 510
imp 18224 95
all 18225
imp 18226 95
imp 18227 222
= 511 1166
imp 18229 95
all 18230
imp 18231 95
= 1696 1280
imp 9374 467
all 18234
all 18235
* 9355 8
s 18237
= 472 18238
imp 18239 95
all 18240
imp 18241 95
* 0 18238
+ 18243 409
= 20 18244
imp 18245 95
all 18246
imp 18247 95
imp 18248 95
imp 18242 18249
imp 18250 95
imp 18251 95
imp 18236 18252
imp 18253 95
imp 18254 95
imp 427 18255
imp 18256 95
imp 18257 95
all 18258
imp 18259 95
imp 18260 95
all 18261
imp 18262 95
imp 18263 1813
imp 18264 95
imp 18265 95
imp 18233 18266
imp 18267 95
imp 18268 95
all 18269
imp 18270 95
imp 18271 95
all 18272
imp 18273 95
imp 18274 95
all 18275
imp 18276 95
imp 18277 95
all 18278
imp 18279 95
imp 18232 18280
imp 18281 95
imp 18228 18282
imp 18283 95
imp 18222 18284
imp 18191 18285
imp 18136 18286
all 18287
all 18288
all 18289
spec 1841 133 3739
spec 18290 118 18291
spec 18135 0 18292
spec 18002 20 18293
spec 17878 8 18294
mp 2026 18295 3739
mp 17770 18296 3739
mp 17748 18297 3739
mp 17723 3739 18298
intro 18299
gen 18300
mp 2028 17698 18301
intro 18302
dne 18303
mp 2149 3739 18304
intro 18305
imp 1766 197
imp 1803 1739
imp 18308 95
imp 18309 95
imp 1768 18310
imp 18311 95
imp 18312 95
all 18313
imp 18314 95
imp 18315 95
all 18316
imp 18317 95
imp 18318 95
all 18319
imp 18320 95
imp 18321 95
all 18322
imp 18323 95
imp 908 18324
imp 18325 95
imp 18307 18326
imp 18327 95
= 0 21
= 16 57
= 548 118
imp 18331 95
all 18332
imp 18333 95
imp 18334 1354
= 1889 549
imp 1938 1411
imp 18337 95
imp 18338 95
imp 1193 18339
imp 18340 95
imp 18341 95
imp 18336 18342
imp 18343 95
imp 18344 95
all 18345
imp 18346 95
imp 18347 95
all 18348
imp 18349 95
imp 18350 95
all 18351
imp 18352 95
imp 18353 95
all 18354
imp 18355 95
imp 11412 18356
imp 18357 95
imp 18335 18358
imp 18359 95
imp 18334 364
imp 1193 1941
imp 18362 95
imp 18363 95
imp 18336 18364
imp 18365 95
imp 18366 95
all 18367
imp 18368 95
imp 18369 95
all 18370
imp 18371 95
imp 18372 95
all 18373
imp 18374 95
imp 18375 95
all 18376
imp 18377 95
imp 11412 18378
imp 18379 95
imp 18361 18380
imp 18381 95
imp 11494 363
= 1585 512
imp 1914 17144
imp 18385 95
imp 18386 95
imp 18384 18387
imp 18388 95
imp 18389 95
all 18390
imp 18391 95
imp 18392 95
all 18393
imp 18394 95
imp 18395 95
all 18396
imp 18397 95
imp 18398 95
all 18399
imp 18400 95
imp 11416 18401
imp 18402 95
imp 18383 18403
imp 18404 95
imp 11494 197
imp 1914 3803
imp 18407 95
imp 18408 95
imp 18384 18409
imp 18410 95
imp 18411 95
all 18412
imp 18413 95
imp 18414 95
all 18415
imp 18416 95
imp 18417 95
all 18418
imp 18419 95
imp 18420 95
all 18421
imp 18422 95
imp 11416 18423
imp 18424 95
imp 18406 18425
imp 18426 95
imp 18427 2476
imp 18405 18428
= 472 409
imp 18430 95
all 18431
imp 18432 95
imp 18433 364
= 2732 473
imp 1621 17251
imp 18436 95
imp 18437 95
imp 18435 18438
imp 18439 95
imp 18440 95
all 18441
imp 18442 95
imp 18443 95
all 18444
imp 18445 95
imp 18446 95
all 18447
imp 18448 95
imp 18449 95
all 18450
imp 18451 95
imp 11426 18452
imp 18453 95
imp 18434 18454
imp 18455 95
imp 18433 197
imp 1621 17009
imp 18458 95
imp 18459 95
imp 18435 18460
imp 18461 95
imp 18462 95
all 18463
imp 18464 95
imp 18465 95
all 18466
imp 18467 95
imp 18468 95
all 18469
imp 18470 95
imp 18471 95
all 18472
imp 18473 95
imp 11426 18474
imp 18475 95
imp 18457 18476
imp 18477 95
imp 18478 110
imp 18456 18479
all 18480
= 5331 118
imp 18482 95
all 18483
imp 18484 95
imp 18485 364
= 119 549
imp 18487 95
all 18488
imp 18489 95
= 1889 502
imp 16932 1941
imp 18492 95
imp 18493 95
imp 18491 18494
imp 18495 95
imp 18496 95
all 18497
imp 18498 95
imp 18499 95
all 18500
imp 18501 95
imp 18502 95
all 18503
imp 18504 95
imp 18505 95
all 18506
imp 18507 95
imp 18490 18508
imp 18509 95
imp 18486 18510
imp 18511 95
imp 18485 197
imp 16932 1966
imp 18514 95
imp 18515 95
imp 18491 18516
imp 18517 95
imp 18518 95
all 18519
imp 18520 95
imp 18521 95
all 18522
imp 18523 95
imp 18524 95
all 18525
imp 18526 95
imp 18527 95
all 18528
imp 18529 95
imp 18490 18530
imp 18531 95
imp 18513 18532
imp 18533 95
imp 18534 110
imp 18512 18535
all 18536
all 18537
spec 1992 20 3739
spec 18538 20 18539
spec 18481 8 18540
spec 18429 57 18541
imp 373 363
= 1585 133
imp 1381 17144
imp 18545 95
imp 18546 95
imp 18544 18547
imp 18548 95
imp 18549 95
all 18550
imp 18551 95
imp 18552 95
all 18553
imp 18554 95
imp 18555 95
all 18556
imp 18557 95
imp 18558 95
all 18559
imp 18560 95
imp 976 18561
imp 18562 95
imp 18543 18563
imp 18564 95
subst 18565 118 20 3739 3739
mp 18382 18542 18566
spec 2019 20 3739
mp 18360 18567 18568
subst 2436 8 57 18569 12714
= 254 57
imp 1760 197
imp 1690 18572
imp 16953 197
imp 11509 18574
all 18575
spec 1878 118 3739
spec 18576 174 18577
spec 18573 0 18578
= 10 510
imp 18580 95
all 18581
imp 18582 95
subst 2550 118 20 3739 17103
spec 98 174 3739
subst 18583 20 118 18584 18585
mp 2024 18579 18586
mp 2090 18587 3739
subst 2757 0 1 18588 12722
subst 18571 1 0 18589 6838
subst 18330 57 8 18570 18590
refl 11
law 18592
subst 18329 11 57 18591 18593
imp 18583 1354
= 1696 133
imp 1732 1411
imp 18597 95
imp 18598 95
imp 1381 18599
imp 18600 95
imp 18601 95
imp 18596 18602
imp 18603 95
imp 18604 95
all 18605
imp 18606 95
imp 18607 95
all 18608
imp 18609 95
imp 18610 95
all 18611
imp 18612 95
imp 18613 95
all 18614
imp 18615 95
imp 12402 18616
imp 18617 95
imp 18595 18618
imp 18619 95
= 292 199
refl 174
law 18622
subst 18621 20 118 18584 18623
spec 2019 174 3739
subst 18620 174 292 18624 18625
subst 18328 57 11 18594 18626
mp 2149 3739 18627
intro 18628
mp 17678 18306 18629
intro 18630
dne 18631
mp 2149 3739 18632
intro 18633
= 16 1
imp 1579 197
imp 1621 3803
imp 18637 95
imp 18638 95
imp 1586 18639
imp 18640 95
imp 18641 95
all 18642
imp 18643 95
imp 18644 95
all 18645
imp 18646 95
imp 18647 95
all 18648
imp 18649 95
imp 18650 95
all 18651
imp 18652 95
imp 1584 18653
imp 18654 95
imp 18636 18655
imp 18656 95
imp 18657 197
imp 1579 18658
spec 18576 20 18577
spec 18659 8 18660
mp 1883 18661 3739
mp 1962 18662 3739
subst 2436 8 1 18663 12714
= 5 1
= 119 292
imp 18666 95
all 18667
imp 18668 95
imp 976 2854
imp 1579 18670
spec 11516 20 11517
spec 18671 174 18672
mp 1883 18673 3739
spec 108 20 3739
mp 18669 18674 18675
mp 2024 18579 18676
mp 2090 18677 3739
subst 2757 0 1 18678 12722
subst 18665 1 0 18679 7053
subst 18635 1 8 18664 18680
subst 18329 11 1 18681 18593
= 1762 8
imp 18683 95
all 18684
imp 18685 95
imp 18686 406
= 11 471
imp 18688 95
all 18689
imp 18690 95
= 408 474
imp 1803 586
imp 18693 95
imp 18694 95
imp 18692 18695
imp 18696 95
imp 18697 95
all 18698
imp 18699 95
imp 18700 95
all 18701
imp 18702 95
imp 18703 95
all 18704
imp 18705 95
imp 18706 95
all 18707
imp 18708 95
imp 18691 18709
imp 18710 95
imp 18687 18711
imp 18712 95
imp 18686 18713
spec 609 292 3739
spec 18714 174 18715
= 1762 9
imp 18717 95
all 18718
imp 18719 95
imp 2854 18720
spec 181 292 3739
spec 18721 20 18722
mp 1883 18723 3739
mp 2095 18716 18724
subst 18328 1 11 18682 18725
mp 2149 3739 18726
intro 18727
mp 17676 18634 18728
intro 18729
dne 18730
intro 18731
intro 18732
gen 18733
gen 18734
gen 18735
gen 18736
mp 2155 17675 18737
intro 18738
spec 1154 0 3739
imp 16523 1354
= 28 20
imp 18742 95
all 18743
imp 18744 95
= 1156 409
imp 1217 1411
imp 18747 95
imp 18748 95
imp 501 18749
imp 18750 95
imp 18751 95
imp 18746 18752
imp 18753 95
imp 18754 95
all 18755
imp 18756 95
imp 18757 95
all 18758
imp 18759 95
imp 18760 95
all 18761
imp 18762 95
imp 18763 95
all 18764
imp 18765 95
imp 18745 18766
imp 18767 95
imp 18741 18768
imp 18769 95
* 58 57
= 18771 0
= 11791 8
= 11793 20
= 1406 8
imp 18775 18360
imp 1460 18776
imp 1556 18777
imp 1556 18778
imp 18774 18779
+ 118 1
= 18781 118
= 472 552
imp 18783 95
all 18784
imp 18785 95
+ 557 409
= 20 18787
imp 18788 95
all 18789
imp 18790 95
imp 18791 95
imp 18786 18792
imp 18793 95
imp 18794 95
imp 547 18795
imp 18796 95
imp 18797 95
imp 427 18798
imp 18799 95
imp 18800 95
all 18801
imp 18802 95
imp 18803 95
all 18804
imp 18805 95
imp 547 6373
imp 18807 95
imp 18808 95
imp 427 18809
imp 18810 95
imp 18811 95
all 18812
imp 18813 95
imp 18814 95
all 18815
imp 18816 95
imp 11494 1354
imp 1656 1411
imp 18819 95
imp 18820 95
imp 1914 18821
imp 18822 95
imp 18823 95
imp 18384 18824
imp 18825 95
imp 18826 95
all 18827
imp 18828 95
imp 18829 95
all 18830
imp 18831 95
imp 18832 95
all 18833
imp 18834 95
imp 18835 95
all 18836
imp 18837 95
imp 11416 18838
imp 18839 95
imp 18818 18840
imp 18841 95
imp 1407 18842
imp 1460 18843
imp 18817 18844
imp 18806 18845
imp 18782 18846
all 18847
+ 133 1
= 18849 133
imp 18433 1354
imp 17006 1411
imp 18852 95
imp 18853 95
imp 1621 18854
imp 18855 95
imp 18856 95
imp 18435 18857
imp 18858 95
imp 18859 95
all 18860
imp 18861 95
imp 18862 95
all 18863
imp 18864 95
imp 18865 95
all 18866
imp 18867 95
imp 18868 95
all 18869
imp 18870 95
imp 11426 18871
imp 18872 95
imp 18851 18873
imp 18874 95
imp 1407 18875
imp 1460 18876
imp 540 18877
imp 1381 18878
imp 18850 18879
all 18880
all 18881
= 5331 549
imp 18883 95
all 18884
imp 18885 95
imp 18886 1354
= 1227 549
imp 18888 95
all 18889
imp 18890 95
= 1232 502
imp 1307 1411
imp 18893 95
imp 18894 95
imp 16932 18895
imp 18896 95
imp 18897 95
imp 18892 18898
imp 18899 95
imp 18900 95
all 18901
imp 18902 95
imp 18903 95
all 18904
imp 18905 95
imp 18906 95
all 18907
imp 18908 95
imp 18909 95
all 18910
imp 18911 95
imp 18891 18912
imp 18913 95
imp 18887 18914
imp 18915 95
imp 1407 18916
imp 577 18917
imp 1217 18918
imp 501 18919
imp 18746 18920
all 18921
all 18922
all 18923
= 1220 512
imp 18925 95
all 18926
imp 18927 95
imp 18928 1225
= 4045 428
imp 4105 1313
imp 18931 95
imp 18932 95
imp 1270 18933
imp 18934 95
imp 18935 95
imp 18930 18936
imp 18937 95
imp 18938 95
all 18939
imp 18940 95
imp 18941 95
all 18942
imp 18943 95
imp 18944 95
all 18945
imp 18946 95
imp 18947 95
all 18948
imp 18949 95
imp 5106 18950
imp 18951 95
imp 18929 18952
imp 18953 95
imp 1219 18954
imp 577 18955
imp 1938 18956
imp 1193 18957
imp 18336 18958
all 18959
all 18960
all 18961
all 18962
= 5227 549
imp 18964 95
all 18965
imp 18966 95
imp 18967 1225
= 1227 473
imp 18969 95
all 18970
imp 18971 95
= 1232 1158
imp 17430 1316
imp 18974 95
imp 18975 95
imp 18973 18976
imp 18977 95
imp 18978 95
all 18979
imp 18980 95
imp 18981 95
all 18982
imp 18983 95
imp 18984 95
all 18985
imp 18986 95
imp 18987 95
all 18988
imp 18989 95
imp 18972 18990
imp 18991 95
imp 18968 18992
imp 18993 95
imp 1219 18994
imp 577 18995
imp 1217 18996
imp 1914 18997
imp 16794 18998
all 18999
all 19000
all 19001
all 19002
all 19003
spec 1348 8 3739
spec 19004 8 19005
spec 18963 57 19006
spec 18924 1 19007
spec 18882 0 19008
spec 18848 0 19009
spec 18780 57 19010
mp 18773 19011 11797
mp 1110 19012 3739
mp 1110 19013 3739
mp 629 19014 3739
* 8 57
* 19016 57
= 19017 0
spec 59 0 3739
= 19017 58
refl 18771
law 19021
subst 19020 58 0 19019 19022
subst 19018 58 0 19019 19023
mp 18772 19015 19024
mp 18770 3739 19025
intro 19026
gen 19027
mp 1153 18740 19028
intro 19029
dne 19030
gen 19031
mp 2020 18739 19032
intro 19033
imp 470 5371
imp 19035 95
imp 19036 95
imp 427 19037
imp 19038 95
imp 19039 95
all 19040
imp 19041 95
imp 19042 95
all 19043
imp 19044 95
imp 19045 95
all 19046
spec 1154 133 3739
= 133 118
imp 577 95
all 19050
spec 1154 20 3739
= 409 133
= 75 199
imp 19054 95
all 19055
= 65 1
imp 19057 95
spec 204 65 3739
= 1 65
spec 12717 65 12718
= 254 154
imp 19062 95
all 19063
imp 19064 95
imp 319 19065
imp 369 19066
spec 636 8 3739
spec 19067 0 19068
imp 1628 5714
imp 19070 95
imp 19071 95
imp 427 19072
imp 19073 95
imp 19074 95
all 19075
imp 19076 95
imp 19077 95
all 19078
imp 19079 95
imp 19080 319
spec 1844 549 3739
spec 19081 8 19082
mp 1938 19083 3739
mp 396 19069 19084
= 548 515
imp 19086 95
all 19087
imp 19088 95
+ 520 118
= 20 19090
imp 19091 95
all 19092
imp 19093 95
imp 19094 95
imp 19089 19095
imp 19096 95
imp 19097 95
imp 509 19098
imp 19099 95
imp 19100 95
imp 427 19101
imp 19102 95
imp 19103 95
all 19104
imp 19105 95
imp 19106 95
all 19107
imp 19108 95
imp 19109 319
spec 1844 118 3739
spec 19110 0 19111
mp 577 19112 3739
mp 319 19085 19113
mp 633 19061 19114
= 0 75
refl 65
law 19117
subst 19116 65 1 3739 19118
mp 19060 19115 19119
intro 19120
mp 19058 19059 19121
= 549 409
* 549 199
* 409 199
= 19124 19125
* 512 199
= 19127 19124
= 512 549
imp 19128 19129
* 473 199
= 19131 227
= 473 8
imp 19132 19133
all 19134
spec 235 549 3739
spec 19135 409 19136
spec 19130 0 19137
* 549 0
= 6110 19139
* 409 75
= 6081 0
* 75 409
* 374 549
= 19144 0
* 20 409
* 8 19146
* 549 374
= 0 19148
= 19148 0
* 409 6067
* 549 6069
= 19152 0
* 8 11427
* 20 4031
= 19155 76
* 0 549
= 19139 19157
spec 72 409 3739
spec 19158 20 19159
refl 19154
law 19161
subst 19156 11427 19146 19160 19162
* 2161 20
* 6054 0
* 20 19139
= 19165 19166
spec 6076 409 6077
spec 19167 20 19168
* 11429 20
* 5048 118
= 19171 6084
spec 19158 8 19159
refl 19170
law 19174
subst 19172 11429 2161 19173 19175
= 0 19171
* 5048 0
* 549 76
= 19178 19179
* 3379 0
* 512 65
= 19181 19182
all 19183
spec 92 409 3739
spec 19184 8 19185
spec 19180 20 19186
subst 19177 19170 19151 19187 19175
subst 19153 19170 19164 19176 19188
subst 19153 19164 19154 19169 19189
subst 19153 19154 19147 19163 19190
= 19148 19139
refl 19141
law 19193
subst 19192 75 6067 6087 19194
subst 19150 19151 19147 19191 19195
subst 19149 19141 19147 19196 19194
* 6067 409
spec 6072 409 6078
= 19144 19157
refl 19143
law 19201
subst 19200 75 6067 6087 19202
subst 19145 19198 19147 19199 19203
subst 19145 19147 19141 19197 19204
= 0 19144
= 5331 1596
imp 19207 95
all 19208
imp 19209 95
+ 1601 549
= 20 19211
imp 19212 95
all 19213
imp 19214 95
imp 19215 95
imp 19210 19216
imp 19217 95
imp 19218 95
imp 1593 19219
imp 19220 95
imp 19221 95
imp 427 19222
imp 19223 95
imp 19224 95
all 19225
imp 19226 95
imp 19227 95
all 19228
imp 19229 95
= 17845 473
= 3198 473
imp 19232 95
all 19233
imp 19234 95
imp 19235 5272
= 4166 502
imp 19237 95
all 19238
imp 19239 95
= 4171 1279
imp 4244 5450
imp 19242 95
imp 19243 95
imp 18170 19244
imp 19245 95
imp 19246 95
imp 19241 19247
imp 19248 95
imp 19249 95
all 19250
imp 19251 95
imp 19252 95
all 19253
imp 19254 95
imp 19255 95
all 19256
imp 19257 95
imp 19258 95
all 19259
imp 19260 95
imp 19240 19261
imp 19262 95
imp 19236 19263
imp 19264 95
= 5402 502
imp 19266 95
all 19267
imp 19268 95
imp 19269 5429
= 4315 428
imp 19271 95
all 19272
imp 19273 95
= 4320 1242
= 472 5622
imp 19276 95
all 19277
imp 19278 95
+ 5627 409
= 20 19280
imp 19281 95
all 19282
imp 19283 95
imp 19284 95
imp 19279 19285
imp 19286 95
imp 19287 95
imp 5619 19288
imp 19289 95
imp 19290 95
imp 427 19291
imp 19292 95
imp 19293 95
all 19294
imp 19295 95
imp 19296 95
all 19297
imp 19298 95
* 65 428
= 19300 20
imp 19301 95
imp 577 19302
imp 19303 95
imp 19304 95
imp 4391 19305
imp 19306 95
imp 19307 95
imp 19299 19308
imp 19309 95
imp 19310 95
imp 19275 19311
imp 19312 95
imp 19313 95
all 19314
imp 19315 95
imp 19316 95
all 19317
imp 19318 95
imp 19319 95
all 19320
imp 19321 95
imp 19322 95
all 19323
imp 19324 95
imp 19274 19325
imp 19326 95
imp 19270 19327
imp 19328 95
+ 473 409
= 19330 502
= 1220 1282
imp 19332 95
all 19333
imp 19334 95
+ 1287 512
= 20 19336
imp 19337 95
all 19338
imp 19339 95
imp 19340 95
imp 19335 19341
imp 19342 95
imp 19343 95
imp 1278 19344
imp 19345 95
imp 19346 95
imp 427 19347
imp 19348 95
imp 19349 95
all 19350
imp 19351 95
imp 19352 95
all 19353
imp 19354 95
* 638 549
= 19356 133
imp 19045 19357
imp 19230 19358
imp 19355 19359
imp 19331 19360
imp 19329 19361
= 5525 428
imp 19363 95
all 19364
imp 19365 95
imp 19366 3064
= 5134 1158
imp 19368 95
all 19369
imp 19370 95
= 5574 1271
= 472 3122
imp 19373 95
all 19374
imp 19375 95
+ 3127 409
= 20 19377
imp 19378 95
all 19379
imp 19380 95
imp 19381 95
imp 19376 19382
imp 19383 95
imp 19384 95
imp 3119 19385
imp 19386 95
imp 19387 95
imp 427 19388
imp 19389 95
imp 19390 95
all 19391
imp 19392 95
imp 19393 95
all 19394
imp 19395 95
imp 5647 3153
imp 19397 95
imp 19398 95
imp 19396 19399
imp 19400 95
imp 19401 95
imp 19372 19402
imp 19403 95
imp 19404 95
all 19405
imp 19406 95
imp 19407 95
all 19408
imp 19409 95
imp 19410 95
all 19411
imp 19412 95
imp 19413 95
all 19414
imp 19415 95
imp 19371 19416
imp 19417 95
imp 19367 19418
imp 19419 95
+ 502 549
= 19421 428
= 5227 1245
imp 19423 95
all 19424
imp 19425 95
+ 1250 473
= 20 19427
imp 19428 95
all 19429
imp 19430 95
imp 19431 95
imp 19426 19432
imp 19433 95
imp 19434 95
imp 1241 19435
imp 19436 95
imp 19437 95
imp 427 19438
imp 19439 95
imp 19440 95
all 19441
imp 19442 95
imp 19443 95
all 19444
imp 19445 95
imp 1165 3986
imp 19447 95
imp 19448 95
imp 427 19449
imp 19450 95
imp 19451 95
all 19452
imp 19453 95
imp 19454 95
all 19455
imp 19456 95
= 4106 409
imp 19457 19458
imp 1307 19459
imp 19446 19460
imp 19422 19461
imp 19420 19462
all 19463
= 5743 1158
imp 19465 95
all 19466
imp 19467 95
imp 19468 2979
= 3066 1279
imp 19470 95
all 19471
imp 19472 95
= 3071 1234
= 472 5913
imp 19475 95
all 19476
imp 19477 95
+ 5918 409
= 20 19479
imp 19480 95
all 19481
imp 19482 95
imp 19483 95
imp 19478 19484
imp 19485 95
imp 19486 95
imp 5910 19487
imp 19488 95
imp 19489 95
imp 427 19490
imp 19491 95
imp 19492 95
all 19493
imp 19494 95
imp 19495 95
all 19496
imp 19497 95
imp 3147 7525
imp 19499 95
imp 19500 95
imp 19498 19501
imp 19502 95
imp 19503 95
imp 19474 19504
imp 19505 95
imp 19506 95
all 19507
imp 19508 95
imp 19509 95
all 19510
imp 19511 95
imp 19512 95
all 19513
imp 19514 95
imp 19515 95
all 19516
imp 19517 95
imp 19473 19518
imp 19519 95
imp 19469 19520
imp 19521 95
+ 428 512
= 19523 1158
imp 19080 1309
imp 4105 19525
imp 17430 19526
imp 19524 19527
imp 19522 19528
all 19529
all 19530
= 5820 1279
imp 19532 95
all 19533
imp 19534 95
imp 19535 2563
= 5860 1242
imp 19537 95
all 19538
imp 19539 95
= 5865 4173
= 472 7653
imp 19542 95
all 19543
imp 19544 95
+ 7658 409
= 20 19546
imp 19547 95
all 19548
imp 19549 95
imp 19550 95
imp 19545 19551
imp 19552 95
imp 19553 95
imp 7650 19554
imp 19555 95
imp 19556 95
imp 427 19557
imp 19558 95
imp 19559 95
all 19560
imp 19561 95
imp 19562 95
all 19563
imp 19564 95
imp 5938 7684
imp 19566 95
imp 19567 95
imp 19565 19568
imp 19569 95
imp 19570 95
imp 19541 19571
imp 19572 95
imp 19573 95
all 19574
imp 19575 95
imp 19576 95
all 19577
imp 19578 95
imp 19579 95
all 19580
imp 19581 95
imp 19582 95
all 19583
imp 19584 95
imp 19540 19585
imp 19586 95
imp 19536 19587
imp 19588 95
imp 577 5446
imp 4244 19590
imp 18170 19591
imp 19241 19592
imp 19589 19593
all 19594
all 19595
all 19596
= 7568 1242
imp 19598 95
all 19599
imp 19600 95
imp 19601 1225
= 7600 1271
imp 19603 95
all 19604
imp 19605 95
= 7605 3083
= 472 7875
imp 19608 95
all 19609
imp 19610 95
+ 7880 409
= 20 19612
imp 19613 95
all 19614
imp 19615 95
imp 19616 95
imp 19611 19617
imp 19618 95
imp 19619 95
imp 7872 19620
imp 19621 95
imp 19622 95
imp 427 19623
imp 19624 95
imp 19625 95
all 19626
imp 19627 95
imp 19628 95
all 19629
imp 19630 95
imp 7678 1313
imp 19632 95
imp 19633 95
imp 19631 19634
imp 19635 95
imp 19636 95
imp 19607 19637
imp 19638 95
imp 19639 95
all 19640
imp 19641 95
imp 19642 95
all 19643
imp 19644 95
imp 19645 95
all 19646
imp 19647 95
imp 19648 95
all 19649
imp 19650 95
imp 19606 19651
imp 19652 95
imp 19602 19653
imp 19654 95
imp 4391 1562
imp 19299 19656
imp 19275 19657
imp 19655 19658
all 19659
all 19660
all 19661
all 19662
= 7790 549
imp 19664 95
all 19665
imp 19666 95
imp 19667 1225
= 1227 1234
imp 19669 95
all 19670
imp 19671 95
= 1232 5576
= 472 8052
imp 19674 95
all 19675
imp 19676 95
+ 8057 409
= 20 19678
imp 19679 95
all 19680
imp 19681 95
imp 19682 95
imp 19677 19683
imp 19684 95
imp 19685 95
imp 8049 19686
imp 19687 95
imp 19688 95
imp 427 19689
imp 19690 95
imp 19691 95
all 19692
imp 19693 95
imp 19694 95
all 19695
imp 19696 95
imp 19697 1316
imp 19698 95
imp 19699 95
imp 19673 19700
imp 19701 95
imp 19702 95
all 19703
imp 19704 95
imp 19705 95
all 19706
imp 19707 95
imp 19708 95
all 19709
imp 19710 95
imp 19711 95
all 19712
imp 19713 95
imp 19672 19714
imp 19715 95
imp 19668 19716
imp 19717 95
= 1156 1271
imp 19396 1563
imp 19719 19720
imp 19718 19721
all 19722
all 19723
all 19724
all 19725
all 19726
spec 1572 473 3739
spec 19727 512 19728
spec 19663 409 19729
spec 19597 133 19730
spec 19531 118 19731
spec 19464 20 19732
spec 19362 8 19733
mp 19265 19734 3739
mp 19231 19735 3739
mp 19230 19736 3739
mp 1914 19737 3739
mp 540 19738 3739
subst 19206 19143 118 19739 19202
subst 11635 19143 19141 19205 19740
imp 19235 5429
imp 4244 19305
imp 19743 95
imp 19744 95
imp 18170 19745
imp 19746 95
imp 19747 95
imp 19241 19748
imp 19749 95
imp 19750 95
all 19751
imp 19752 95
imp 19753 95
all 19754
imp 19755 95
imp 19756 95
all 19757
imp 19758 95
imp 19759 95
all 19760
imp 19761 95
imp 19240 19762
imp 19763 95
imp 19742 19764
imp 19765 95
imp 19269 3064
imp 4391 3153
imp 19768 95
imp 19769 95
imp 19299 19770
imp 19771 95
imp 19772 95
imp 19275 19773
imp 19774 95
imp 19775 95
all 19776
imp 19777 95
imp 19778 95
all 19779
imp 19780 95
imp 19781 95
all 19782
imp 19783 95
imp 19784 95
all 19785
imp 19786 95
imp 19274 19787
imp 19788 95
imp 19767 19789
imp 19790 95
* 638 512
= 19792 133
imp 19045 19793
imp 19230 19794
imp 19355 19795
imp 19331 19796
imp 19791 19797
imp 19366 2979
imp 5647 7525
imp 19800 95
imp 19801 95
imp 19396 19802
imp 19803 95
imp 19804 95
imp 19372 19805
imp 19806 95
imp 19807 95
all 19808
imp 19809 95
imp 19810 95
all 19811
imp 19812 95
imp 19813 95
all 19814
imp 19815 95
imp 19816 95
all 19817
imp 19818 95
imp 19371 19819
imp 19820 95
imp 19799 19821
imp 19822 95
= 1308 409
imp 19457 19824
imp 1307 19825
imp 19446 19826
imp 19422 19827
imp 19823 19828
all 19829
imp 19468 2563
imp 3147 7684
imp 19832 95
imp 19833 95
imp 19498 19834
imp 19835 95
imp 19836 95
imp 19474 19837
imp 19838 95
imp 19839 95
all 19840
imp 19841 95
imp 19842 95
all 19843
imp 19844 95
imp 19845 95
all 19846
imp 19847 95
imp 19848 95
all 19849
imp 19850 95
imp 19473 19851
imp 19852 95
imp 19831 19853
imp 19854 95
imp 19080 5446
imp 4105 19856
imp 17430 19857
imp 19524 19858
imp 19855 19859
all 19860
all 19861
imp 19535 7268
imp 5938 8454
imp 19864 95
imp 19865 95
imp 19565 19866
imp 19867 95
imp 19868 95
imp 19541 19869
imp 19870 95
imp 19871 95
all 19872
imp 19873 95
imp 19874 95
all 19875
imp 19876 95
imp 19877 95
all 19878
imp 19879 95
imp 19880 95
all 19881
imp 19882 95
imp 19540 19883
imp 19884 95
imp 19863 19885
imp 19886 95
imp 577 19301
imp 4244 19888
imp 18170 19889
imp 19241 19890
imp 19887 19891
all 19892
all 19893
all 19894
spec 19663 549 19729
spec 19895 133 19896
spec 19862 118 19897
spec 19830 20 19898
spec 19798 8 19899
mp 19766 19900 3739
mp 19231 19901 3739
mp 19230 19902 3739
mp 1914 19903 3739
mp 540 19904 3739
subst 19142 118 19141 19741 19905
subst 19142 6068 6055 6079 6090
subst 6091 6080 6055 19907 6089
subst 6050 6055 6080 19908 6172
subst 6050 6080 19141 19906 19909
subst 19140 75 199 3739 19910
mp 19126 19138 19911
mp 19123 3739 19912
intro 19913
gen 19914
mp 19056 19122 19915
intro 19916
dne 19917
mp 19053 3739 19918
intro 19919
gen 19920
mp 19051 19052 19921
intro 19922
dne 19923
mp 19049 3739 19924
intro 19925
gen 19926
mp 19047 19048 19927
intro 19928
dne 19929
mp 17677 3739 19930
intro 19931
gen 19932
mp 19047 19048 19933
intro 19934
dne 19935
mp 40 3739 19936
intro 19937
gen 19938
mp 1887 17693 19939
intro 19940
dne 19941
mp 110 3739 19942
intro 19943
spec 18659 0 18660
mp 1883 19945 3739
mp 1987 19946 3739
subst 2757 0 1 19947 12722
subst 2476 1 0 19948 18663
mp 110 3739 19949
intro 19950
mp 17676 19944 19951
intro 19952
dne 19953
intro 19954
intro 19955
gen 19956
gen 19957
gen 19958
gen 19959
mp 1993 19034 19960
intro 19961
mp 1850 3739 3739
intro 19963
intro 19964
mp 1873 3739 19965
intro 19966
dne 19967
mp 1849 19968 3739
intro 19969
intro 19970
gen 19971
gen 19972
gen 19973
mp 1879 19962 19974
intro 19975
imp 1487 319
all 19977
imp 1844 19978
all 19979
imp 1460 319
all 19981
ind 1844
spec 1462 0 3739
mp 1460 19984 3739
subst 2757 0 57 19985 12722
spec 325 1 3739
subst 319 57 0 19986 19987
intro 19988
gen 19989
mp 19982 19983 19990
imp 2978 467
all 19992
all 19993
imp 19994 15388
imp 19995 95
imp 19996 95
imp 427 19997
imp 19998 95
imp 19999 95
all 20000
imp 20001 95
imp 20002 95
all 20003
imp 20004 95
= 8 331
imp 20006 95
imp 577 20007
imp 20008 95
imp 20009 95
all 20010
imp 20011 95
imp 20005 20012
spec 1531 8 3739
spec 20013 0 20014
mp 1487 20015 3739
subst 2436 8 1522 3739 12714
= 254 909
imp 20018 95
all 20019
imp 20020 95
imp 319 20021
imp 12398 20022
spec 636 174 3739
spec 20023 0 20024
spec 325 20 3739
mp 12394 20025 20026
imp 577 319
spec 20028 0 3739
mp 1521 20029 3739
mp 319 20027 20030
subst 319 1522 8 20017 20031
intro 20032
mp 1523 3739 3739
intro 20034
intro 20035
mp 1525 3739 20036
intro 20037
dne 20038
mp 1523 20033 20039
intro 20040
mp 1521 3739 3739
intro 20042
intro 20043
mp 1525 3739 20044
intro 20045
dne 20046
mp 1521 20041 20047
intro 20048
mp 1526 20049 3739
mp 396 3739 20050
intro 20051
gen 20052
mp 1528 20016 20053
intro 20054
dne 20055
intro 20056
gen 20057
intro 20058
gen 20059
mp 19980 19991 20060
mp 1845 19976 20061
intro 20062
imp 17837 17064
imp 17307 17077
imp 20065 95
imp 20066 95
imp 16995 20067
imp 20068 95
imp 20069 95
imp 17844 20070
imp 20071 95
imp 20072 95
all 20073
imp 20074 95
imp 20075 95
all 20076
imp 20077 95
imp 20078 95
all 20079
imp 20080 95
imp 20081 95
all 20082
imp 20083 95
imp 17843 20084
imp 20085 95
imp 20064 20086
imp 20087 95
= 2269 1
imp 17968 20089
+ 512 549
* 65 20091
= 20092 20
imp 20093 95
imp 577 20094
imp 20095 95
imp 20096 95
imp 17940 20097
imp 20098 95
imp 20099 95
imp 17369 20100
imp 20101 95
imp 20102 95
imp 17974 20103
imp 20104 95
imp 20105 95
all 20106
imp 20107 95
imp 20108 95
all 20109
imp 20110 95
imp 20111 95
all 20112
imp 20113 95
imp 20114 95
all 20115
imp 20116 95
imp 17973 20117
imp 20118 95
imp 20090 20119
imp 20120 95
imp 18100 16688
+ 473 512
* 65 20123
= 20124 20
imp 20125 95
imp 577 20126
imp 20127 95
imp 20128 95
imp 18072 20129
imp 20130 95
imp 20131 95
imp 17516 20132
imp 20133 95
imp 20134 95
imp 18106 20135
imp 20136 95
imp 20137 95
all 20138
imp 20139 95
imp 20140 95
all 20141
imp 20142 95
imp 20143 95
all 20144
imp 20145 95
imp 20146 95
all 20147
imp 20148 95
imp 18105 20149
imp 20150 95
imp 20122 20151
imp 20152 95
* 471 0
* 551 20154
* 20155 408
* 513 20
= 20156 20157
+ 16101 0
= 20159 15713
imp 20160 95
all 20161
imp 20162 95
+ 15718 16100
= 20 20164
imp 20165 95
all 20166
imp 20167 95
imp 20168 95
imp 20163 20169
imp 20170 95
imp 20171 95
imp 17583 20172
imp 20173 95
imp 20174 95
imp 427 20175
imp 20176 95
imp 20177 95
all 20178
imp 20179 95
imp 20180 95
all 20181
imp 20182 95
+ 16128 0
= 20184 2041
imp 20185 95
all 20186
imp 20187 95
+ 2046 16127
= 20 20189
imp 20190 95
all 20191
imp 20192 95
imp 20193 95
imp 20188 20194
imp 20195 95
imp 20196 95
imp 2038 20197
imp 20198 95
imp 20199 95
imp 427 20200
imp 20201 95
imp 20202 95
all 20203
imp 20204 95
imp 20205 95
all 20206
imp 20207 95
+ 16157 0
= 20209 1707
imp 20210 95
all 20211
imp 20212 95
+ 1712 16156
= 20 20214
imp 20215 95
all 20216
imp 20217 95
imp 20218 95
imp 20213 20219
imp 20220 95
imp 20221 95
imp 1704 20222
imp 20223 95
imp 20224 95
imp 427 20225
imp 20226 95
imp 20227 95
all 20228
imp 20229 95
imp 20230 95
all 20231
imp 20232 95
+ 550 471
= 20234 513
+ 513 550
= 20236 474
* 1594 549
s 20238
+ 20239 0
= 20240 1778
imp 20241 95
all 20242
imp 20243 95
+ 1783 20238
= 20 20245
imp 20246 95
all 20247
imp 20248 95
imp 20249 95
imp 20244 20250
imp 20251 95
imp 20252 95
imp 1775 20253
imp 20254 95
imp 20255 95
imp 427 20256
imp 20257 95
imp 20258 95
all 20259
imp 20260 95
imp 20261 95
all 20262
imp 20263 95
= 548 2041
imp 20265 95
all 20266
imp 20267 95
+ 2046 118
= 20 20269
imp 20270 95
all 20271
imp 20272 95
imp 20273 95
imp 20268 20274
imp 20275 95
imp 20276 95
imp 2038 20277
imp 20278 95
imp 20279 95
imp 427 20280
imp 20281 95
imp 20282 95
all 20283
imp 20284 95
imp 20285 95
all 20286
imp 20287 95
* 20157 0
* 20289 1804
= 20290 16100
= 18223 474
imp 20292 95
all 20293
imp 20294 95
= 1804 1
imp 20295 20296
= 5227 1166
imp 20298 95
all 20299
imp 20300 95
+ 1594 118
= 20302 1280
= 511 7927
imp 20304 95
all 20305
imp 20306 95
+ 7932 133
= 20 20308
imp 20309 95
all 20310
imp 20311 95
imp 20312 95
imp 20307 20313
imp 20314 95
imp 20315 95
imp 17492 20316
imp 20317 95
imp 20318 95
imp 427 20319
imp 20320 95
imp 20321 95
all 20322
imp 20323 95
imp 20324 95
all 20325
imp 20326 95
+ 502 473
* 65 20328
= 20329 20
imp 20330 95
imp 577 20331
imp 20332 95
imp 20333 95
imp 20327 20334
imp 20335 95
imp 20336 95
imp 18263 20337
imp 20338 95
imp 20339 95
imp 20303 20340
imp 20341 95
imp 20342 95
all 20343
imp 20344 95
imp 20345 95
all 20346
imp 20347 95
imp 20348 95
all 20349
imp 20350 95
imp 20351 95
all 20352
imp 20353 95
imp 20301 20354
imp 20355 95
imp 20297 20356
imp 20357 95
imp 20291 20358
imp 20288 20359
imp 20233 20360
imp 20264 20361
imp 20237 20362
+ 474 513
= 20364 1166
* 1280 512
s 20366
+ 20367 0
= 20368 7450
imp 20369 95
all 20370
imp 20371 95
+ 7455 20366
= 20 20373
imp 20374 95
all 20375
imp 20376 95
imp 20377 95
imp 20372 20378
imp 20379 95
imp 20380 95
imp 16971 20381
imp 20382 95
imp 20383 95
imp 427 20384
imp 20385 95
imp 20386 95
all 20387
imp 20388 95
imp 20389 95
all 20390
imp 20391 95
= 548 1707
imp 20393 95
all 20394
imp 20395 95
+ 1712 118
= 20 20397
imp 20398 95
all 20399
imp 20400 95
imp 20401 95
imp 20396 20402
imp 20403 95
imp 20404 95
imp 1704 20405
imp 20406 95
imp 20407 95
imp 427 20408
imp 20409 95
imp 20410 95
all 20411
imp 20412 95
imp 20413 95
all 20414
imp 20415 95
= 17072 16127
+ 1705 0
= 20418 1166
imp 20419 95
all 20420
imp 20421 95
= 17071 1
imp 20422 20423
= 3198 1629
imp 20425 95
all 20426
imp 20427 95
+ 1280 118
= 20429 1243
imp 9669 467
all 20431
all 20432
* 9650 8
s 20434
= 472 20435
imp 20436 95
all 20437
imp 20438 95
* 0 20435
+ 20440 409
= 20 20441
imp 20442 95
all 20443
imp 20444 95
imp 20445 95
imp 20439 20446
imp 20447 95
imp 20448 95
imp 20433 20449
imp 20450 95
imp 20451 95
imp 427 20452
imp 20453 95
imp 20454 95
all 20455
imp 20456 95
imp 20457 95
all 20458
imp 20459 95
= 511 18238
imp 20461 95
all 20462
imp 20463 95
+ 18243 133
= 20 20465
imp 20466 95
all 20467
imp 20468 95
imp 20469 95
imp 20464 20470
imp 20471 95
imp 20472 95
imp 18236 20473
imp 20474 95
imp 20475 95
imp 427 20476
imp 20477 95
imp 20478 95
all 20479
imp 20480 95
imp 20481 95
all 20482
imp 20483 95
+ 428 502
* 65 20485
= 20486 20
imp 20487 95
imp 577 20488
imp 20489 95
imp 20490 95
imp 20484 20491
imp 20492 95
imp 20493 95
imp 20460 20494
imp 20495 95
imp 20496 95
imp 20430 20497
imp 20498 95
imp 20499 95
all 20500
imp 20501 95
imp 20502 95
all 20503
imp 20504 95
imp 20505 95
all 20506
imp 20507 95
imp 20508 95
all 20509
imp 20510 95
imp 20428 20511
imp 20512 95
imp 20424 20513
imp 20514 95
imp 20417 20515
imp 20416 20516
imp 17307 20517
imp 20392 20518
imp 20365 20519
all 20520
+ 1166 474
= 20522 1629
= 548 1778
imp 20524 95
all 20525
imp 20526 95
+ 1783 118
= 20 20528
imp 20529 95
all 20530
imp 20531 95
imp 20532 95
imp 20527 20533
imp 20534 95
imp 20535 95
imp 1775 20536
imp 20537 95
imp 20538 95
imp 427 20539
imp 20540 95
imp 20541 95
all 20542
imp 20543 95
imp 20544 95
all 20545
imp 20546 95
+ 1776 0
= 20548 1629
imp 20549 95
all 20550
imp 20551 95
= 20091 1
imp 20552 20553
= 5402 1594
imp 20555 95
all 20556
imp 20557 95
+ 1243 118
= 20559 4217
imp 9947 467
all 20561
all 20562
* 9928 8
s 20564
= 472 20565
imp 20566 95
all 20567
imp 20568 95
* 0 20565
+ 20570 409
= 20 20571
imp 20572 95
all 20573
imp 20574 95
imp 20575 95
imp 20569 20576
imp 20577 95
imp 20578 95
imp 20563 20579
imp 20580 95
imp 20581 95
imp 427 20582
imp 20583 95
imp 20584 95
all 20585
imp 20586 95
imp 20587 95
all 20588
imp 20589 95
= 511 20435
imp 20591 95
all 20592
imp 20593 95
+ 20440 133
= 20 20595
imp 20596 95
all 20597
imp 20598 95
imp 20599 95
imp 20594 20600
imp 20601 95
imp 20602 95
imp 20433 20603
imp 20604 95
imp 20605 95
imp 427 20606
imp 20607 95
imp 20608 95
all 20609
imp 20610 95
imp 20611 95
all 20612
imp 20613 95
+ 1158 428
* 65 20615
= 20616 20
imp 20617 95
imp 577 20618
imp 20619 95
imp 20620 95
imp 20614 20621
imp 20622 95
imp 20623 95
imp 20590 20624
imp 20625 95
imp 20626 95
imp 20560 20627
imp 20628 95
imp 20629 95
all 20630
imp 20631 95
imp 20632 95
all 20633
imp 20634 95
imp 20635 95
all 20636
imp 20637 95
imp 20638 95
all 20639
imp 20640 95
imp 20558 20641
imp 20642 95
imp 20554 20643
imp 20644 95
imp 20093 20645
imp 20547 20646
imp 17940 20647
imp 17369 20648
imp 20523 20649
all 20650
all 20651
+ 7448 0
= 20653 1594
imp 20654 95
all 20655
imp 20656 95
= 20123 1
imp 20657 20658
= 5525 1280
imp 20660 95
all 20661
imp 20662 95
+ 4217 118
= 20664 4364
imp 10215 467
all 20666
all 20667
* 10196 8
s 20669
= 472 20670
imp 20671 95
all 20672
imp 20673 95
* 0 20670
+ 20675 409
= 20 20676
imp 20677 95
all 20678
imp 20679 95
imp 20680 95
imp 20674 20681
imp 20682 95
imp 20683 95
imp 20668 20684
imp 20685 95
imp 20686 95
imp 427 20687
imp 20688 95
imp 20689 95
all 20690
imp 20691 95
imp 20692 95
all 20693
imp 20694 95
= 511 20565
imp 20696 95
all 20697
imp 20698 95
+ 20570 133
= 20 20700
imp 20701 95
all 20702
imp 20703 95
imp 20704 95
imp 20699 20705
imp 20706 95
imp 20707 95
imp 20563 20708
imp 20709 95
imp 20710 95
imp 427 20711
imp 20712 95
imp 20713 95
all 20714
imp 20715 95
imp 20716 95
all 20717
imp 20718 95
+ 1279 1158
* 65 20720
= 20721 20
imp 20722 95
imp 577 20723
imp 20724 95
imp 20725 95
imp 20719 20726
imp 20727 95
imp 20728 95
imp 20695 20729
imp 20730 95
imp 20731 95
imp 20665 20732
imp 20733 95
imp 20734 95
all 20735
imp 20736 95
imp 20737 95
all 20738
imp 20739 95
imp 20740 95
all 20741
imp 20742 95
imp 20743 95
all 20744
imp 20745 95
imp 20663 20746
imp 20747 95
imp 20659 20748
imp 20749 95
imp 20125 20750
imp 577 20751
imp 18072 20752
imp 17516 20753
imp 18106 20754
all 20755
all 20756
all 20757
+ 7709 0
= 20759 1280
imp 20760 95
all 20761
imp 20762 95
imp 20763 1225
= 5743 1243
imp 20765 95
all 20766
imp 20767 95
+ 4364 118
= 20769 5620
= 175 8050
imp 20771 95
all 20772
imp 20773 95
imp 20774 467
all 20775
all 20776
s 7651
* 20778 8
s 20779
= 472 20780
imp 20781 95
all 20782
imp 20783 95
* 0 20780
+ 20785 409
= 20 20786
imp 20787 95
all 20788
imp 20789 95
imp 20790 95
imp 20784 20791
imp 20792 95
imp 20793 95
imp 20777 20794
imp 20795 95
imp 20796 95
imp 427 20797
imp 20798 95
imp 20799 95
all 20800
imp 20801 95
imp 20802 95
all 20803
imp 20804 95
= 511 20670
imp 20806 95
all 20807
imp 20808 95
+ 20675 133
= 20 20810
imp 20811 95
all 20812
imp 20813 95
imp 20814 95
imp 20809 20815
imp 20816 95
imp 20817 95
imp 20668 20818
imp 20819 95
imp 20820 95
imp 427 20821
imp 20822 95
imp 20823 95
all 20824
imp 20825 95
imp 20826 95
all 20827
imp 20828 95
imp 20829 1313
imp 20830 95
imp 20831 95
imp 20805 20832
imp 20833 95
imp 20834 95
imp 20770 20835
imp 20836 95
imp 20837 95
all 20838
imp 20839 95
imp 20840 95
all 20841
imp 20842 95
imp 20843 95
all 20844
imp 20845 95
imp 20846 95
all 20847
imp 20848 95
imp 20768 20849
imp 20850 95
imp 20764 20851
imp 20852 95
imp 1219 20853
imp 577 20854
imp 20327 20855
imp 18263 20856
imp 20303 20857
all 20858
all 20859
all 20860
all 20861
= 1156 1243
+ 7925 0
= 20864 549
imp 20865 95
all 20866
imp 20867 95
imp 20868 1225
= 1227 4217
imp 20870 95
all 20871
imp 20872 95
= 1232 3120
= 175 8927
imp 20875 95
all 20876
imp 20877 95
imp 20878 467
all 20879
all 20880
s 7873
* 20882 8
s 20883
= 472 20884
imp 20885 95
all 20886
imp 20887 95
* 0 20884
+ 20889 409
= 20 20890
imp 20891 95
all 20892
imp 20893 95
imp 20894 95
imp 20888 20895
imp 20896 95
imp 20897 95
imp 20881 20898
imp 20899 95
imp 20900 95
imp 427 20901
imp 20902 95
imp 20903 95
all 20904
imp 20905 95
imp 20906 95
all 20907
imp 20908 95
imp 20909 1316
imp 20910 95
imp 20911 95
imp 20874 20912
imp 20913 95
imp 20914 95
all 20915
imp 20916 95
imp 20917 95
all 20918
imp 20919 95
imp 20920 95
all 20921
imp 20922 95
imp 20923 95
all 20924
imp 20925 95
imp 20873 20926
imp 20927 95
imp 20869 20928
imp 20929 95
imp 1219 20930
imp 577 20931
imp 1217 20932
imp 20460 20933
imp 20863 20934
all 20935
all 20936
all 20937
all 20938
all 20939
spec 1348 513 3739
spec 20940 550 20941
spec 20862 408 20942
spec 20758 471 20943
spec 20652 20157 20944
spec 20521 551 20945
spec 20363 20154 20946
= 20236 0
+ 550 409
s 20949
+ 513 549
s 20951
= 20952 199
refl 20950
law 20954
subst 20953 20949 512 3739 20955
+ 409 549
+ 57 20957
+ 57 20958
= 0 20952
= 20952 0
+ 20958 57
+ 549 512
+ 57 20963
+ 20964 57
= 20965 0
+ 20957 57
+ 57 20967
+ 20963 57
+ 57 20969
= 20970 254
= 20969 0
+ 57 549
+ 409 20973
+ 549 254
+ 57 1227
= 20975 20976
+ 512 11
+ 8 4040
= 20978 20979
all 20980
spec 37 409 3739
spec 20981 57 20982
spec 20977 549 20983
+ 549 57
+ 409 20985
+ 512 57
+ 549 20987
= 20988 1227
+ 0 512
= 4040 20990
spec 18 549 3739
spec 20991 57 20992
refl 20986
law 20994
subst 20989 20985 20973 20993 20995
+ 20963 0
+ 549 4040
= 20997 20998
+ 512 8
+ 21000 0
= 21001 20978
all 21002
spec 26 409 3739
spec 21003 549 21004
spec 20999 57 21005
subst 20972 20986 20974 20996 21006
subst 20972 20974 20958 20984 21007
refl 20968
law 21009
subst 20971 20967 20958 21008 21010
+ 20964 0
+ 57 20997
= 21012 21013
spec 10642 20957 10643
spec 21014 57 21015
subst 20966 20968 20959 21011 21016
s 20958
= 0 20965
+ 20958 1
s 21020
+ 20964 1
s 21022
= 21023 199
add0 20958
law 21025
refl 21021
law 21027
subst 21024 21020 20958 21026 21028
addS 20958 1
law 21030
subst 20966 21021 21018 21029 21031
refl 20962
law 21033
subst 21019 20962 21018 21032 21034
= 20951 0
+ 20973 409
+ 57 512
+ 21038 549
= 21039 0
+ 57 17071
+ 57 20091
= 21042 254
spec 20991 409 20992
refl 21041
law 21045
subst 21043 17071 20957 21044 21046
+ 21038 0
+ 57 4040
= 21048 21049
spec 10642 549 10643
spec 21050 409 21051
subst 21040 21041 20958 21047 21052
+ 0 549
= 20951 21054
= 513 0
= 0 20987
= 20987 0
+ 549 1
s 21059
+ 512 1
s 21061
= 21062 199
add0 549
law 21064
refl 21060
law 21066
subst 21063 21059 549 21065 21067
addS 549 1
law 21069
subst 21058 21060 550 21068 21070
refl 20985
law 21072
subst 21057 20985 550 21071 21073
subst 21056 20985 20973 20993 21074
refl 20949
law 21076
subst 21055 550 20973 21075 21077
subst 21036 21037 20958 21053 21078
subst 20953 20949 20958 21079 20955
subst 20961 21018 20962 21035 21080
subst 20961 20962 20959 21017 21081
subst 20960 20950 20959 21082 20955
+ 57 409
+ 20973 21084
+ 21038 20973
= 21086 0
+ 549 21084
+ 57 21088
+ 512 20973
+ 57 21090
= 21091 254
= 21090 0
+ 512 254
= 21094 21049
+ 473 11
+ 8 4166
= 21096 21097
all 21098
spec 37 549 3739
spec 21099 57 21100
spec 21095 409 21101
subst 21093 21041 20958 21047 21102
refl 21089
law 21104
subst 21092 21088 20958 21103 21105
spec 21050 21084 21051
subst 21087 21089 20959 21106 21107
+ 20973 471
+ 21038 550
= 21110 21048
= 550 0
+ 409 57
= 1227 21054
spec 18 409 3739
spec 21114 57 21115
= 0 20985
= 20985 0
+ 409 1
s 21119
= 21060 199
add0 409
law 21122
refl 21120
law 21124
subst 21121 21119 409 21123 21125
addS 409 1
law 21127
subst 21118 21120 471 21126 21128
refl 21113
law 21130
subst 21117 21113 471 21129 21131
subst 21112 21113 21084 21116 21132
refl 21109
law 21134
subst 21111 471 21084 21133 21135
+ 0 550
= 20236 21137
refl 20234
law 21139
subst 21138 550 20973 21075 21140
subst 20948 21109 21085 21136 21141
subst 20948 21085 20959 21108 21142
subst 20948 20959 20950 21083 21143
subst 20948 20950 513 20956 21144
mp 20235 20947 21145
imp 1593 6250
imp 21147 95
imp 21148 95
imp 427 21149
imp 21150 95
imp 21151 95
all 21152
imp 21153 95
imp 21154 95
all 21155
imp 21156 95
* 1594 118
s 21158
+ 21159 0
= 21160 1778
imp 21161 95
all 21162
imp 21163 95
+ 1783 21158
= 20 21165
imp 21166 95
all 21167
imp 21168 95
imp 21169 95
imp 21164 21170
imp 21171 95
imp 21172 95
imp 1775 21173
imp 21174 95
imp 21175 95
imp 427 21176
imp 21177 95
imp 21178 95
all 21179
imp 21180 95
imp 21181 95
all 21182
imp 21183 95
imp 21157 21184
spec 1150 512 3739
spec 21185 20 21186
mp 1914 21187 3739
mp 20233 21146 21188
* 1629 118
s 21190
+ 21191 0
= 21192 1707
imp 21193 95
all 21194
imp 21195 95
+ 1712 21190
= 20 21197
imp 21198 95
all 21199
imp 21200 95
imp 21201 95
imp 21196 21202
imp 21203 95
imp 21204 95
imp 1704 21205
imp 21206 95
imp 21207 95
imp 427 21208
imp 21209 95
imp 21210 95
all 21211
imp 21212 95
imp 21213 95
all 21214
imp 21215 95
imp 19080 21216
spec 1150 549 3739
spec 21217 8 21218
mp 1938 21219 3739
mp 20208 21189 21220
* 1166 118
s 21222
+ 21223 0
= 21224 2041
imp 21225 95
all 21226
imp 21227 95
+ 2046 21222
= 20 21229
imp 21230 95
all 21231
imp 21232 95
imp 21233 95
imp 21228 21234
imp 21235 95
imp 21236 95
imp 2038 21237
imp 21238 95
imp 21239 95
imp 427 21240
imp 21241 95
imp 21242 95
all 21243
imp 21244 95
imp 21245 95
all 21246
imp 21247 95
imp 19457 21248
spec 1150 409 3739
spec 21249 0 21250
mp 19045 21251 3739
mp 20183 21221 21252
* 20157 551
* 21254 1804
= 21255 0
* 8 20154
* 21257 133
* 550 21258
* 551 0
* 21260 118
* 471 21261
+ 21259 21262
* 20 551
* 21264 409
* 513 21265
* 20157 8
* 21267 133
* 550 21268
+ 21266 21269
= 21270 0
* 550 20
* 471 20
+ 21272 21273
* 513 118
* 550 118
+ 21275 21276
* 199 118
= 21277 21278
= 0 473
= 0 20951
subst 21281 20949 512 3739 21077
refl 512
law 21283
subst 21280 512 20949 21282 21284
= 21277 0
+ 19146 6054
+ 20 21287
+ 20 21288
* 20950 20
* 20952 118
= 0 21291
= 21291 0
* 20959 20
+ 57 20964
* 21295 118
= 21296 0
* 20958 20
+ 3311 21298
* 20964 118
+ 10771 21300
= 21301 0
+ 20 21298
+ 118 21300
= 21304 119
= 21300 0
* 20957 20
+ 3311 21307
* 20963 118
+ 10771 21309
= 21310 0
+ 20 21307
+ 118 21309
= 21313 119
= 21309 0
+ 11427 5048
+ 4031 5011
= 21317 0
+ 19146 5048
+ 15418 5011
+ 15418 0
= 21320 21321
refl 21319
law 21323
subst 21322 5048 6054 6126 21324
+ 0 5011
= 21317 21326
refl 21316
law 21328
subst 21327 11427 19146 19160 21329
subst 21318 21319 21287 21325 21330
* 20963 0
+ 19139 6110
= 21332 21333
* 21000 0
+ 6110 65
= 21335 21336
all 21337
spec 86 409 3739
spec 21338 549 21339
spec 21334 20 21340
subst 21315 21316 21287 21331 21341
refl 21312
law 21343
subst 21314 21307 21287 21342 21344
+ 0 21309
= 21310 21346
refl 21308
law 21348
subst 21347 3311 20 15087 21349
subst 21311 21312 21288 21345 21350
* 20964 0
+ 61 21332
= 21352 21353
spec 11097 20957 11098
spec 21354 20 21355
subst 21306 21308 21288 21351 21356
refl 21303
law 21358
subst 21305 21298 21288 21357 21359
+ 0 21300
= 21301 21361
refl 21299
law 21363
subst 21362 3311 20 15087 21364
subst 21302 21303 21289 21360 21365
* 21295 0
+ 61 21352
= 21367 21368
spec 11097 20958 11098
spec 21369 20 21370
subst 21297 21299 21289 21366 21371
= 21291 6084
refl 21290
law 21374
subst 21373 20950 20959 21082 21375
subst 21293 21294 21289 21372 21376
subst 21292 21290 21289 21377 21375
+ 20 6054
+ 20 19146
+ 21379 21380
+ 118 6059
+ 118 15418
+ 21382 21383
= 21384 0
+ 6054 21380
+ 20 21386
+ 6059 21383
+ 118 21388
= 21389 119
= 21388 0
+ 6054 19146
+ 20 21392
+ 6059 15418
+ 118 21394
= 21395 119
+ 6059 0
+ 0 6059
= 21397 21398
spec 18 6054 3739
spec 21399 19146 21400
refl 21393
law 21402
subst 21396 21392 21287 21401 21403
+ 6059 119
+ 118 21397
= 21405 21406
* 133 473
+ 21408 11
+ 21408 0
+ 8 21410
= 21409 21411
all 21412
spec 37 6054 3739
spec 21413 20 21414
spec 21407 19146 21415
subst 21391 21393 21288 21404 21416
refl 21387
law 21418
subst 21390 21386 21288 21417 21419
+ 21382 0
= 21421 21406
spec 15015 6054 15016
spec 21422 21380 21423
subst 21385 21387 21289 21420 21424
+ 21379 21273
+ 21382 21276
= 21427 21421
= 21276 0
* 21084 20
* 20973 118
= 21431 0
+ 3311 11427
+ 10771 4031
= 21434 0
+ 20 11427
+ 118 4031
= 21437 119
refl 21436
law 21439
subst 21438 11427 19146 19160 21440
+ 0 4031
= 21434 21442
refl 21433
law 21444
subst 21443 3311 20 15087 21445
subst 21435 21436 21380 21441 21446
* 20973 0
+ 61 19139
= 21448 21449
spec 11097 409 11098
spec 21450 20 21451
subst 21432 21433 21380 21447 21452
= 21276 6084
refl 21273
law 21455
subst 21454 471 21084 21133 21456
subst 21429 21430 21380 21453 21457
refl 21426
law 21459
subst 21428 21273 21380 21458 21460
+ 0 21276
= 21277 21462
= 21275 0
* 20973 20
* 21038 118
= 21466 0
+ 3311 5048
+ 10771 5011
= 21469 0
+ 20 5048
+ 118 5011
= 21472 119
refl 21471
law 21474
subst 21473 5048 6054 6126 21475
= 21469 21326
refl 21468
law 21478
subst 21477 3311 20 15087 21479
subst 21470 21471 21379 21476 21480
* 21038 0
+ 61 6110
= 21482 21483
spec 11097 549 11098
spec 21484 20 21485
subst 21467 21468 21379 21481 21486
= 21275 6084
refl 21272
law 21489
subst 21488 550 20973 21075 21490
subst 21464 21465 21379 21487 21491
refl 21274
law 21493
subst 21463 21272 21379 21492 21494
subst 21286 21426 21381 21461 21495
subst 21286 21381 21289 21425 21496
subst 21286 21289 21290 21378 21497
subst 21279 20949 512 21285 21498
* 513 0
+ 21500 21269
= 21501 21277
= 0 21265
+ 549 471
= 21504 512
imp 18007 1225
imp 17430 18933
imp 21507 95
imp 21508 95
imp 18013 21509
imp 21510 95
imp 21511 95
all 21512
imp 21513 95
imp 21514 95
all 21515
imp 21516 95
imp 21517 95
all 21518
imp 21519 95
imp 21520 95
all 21521
imp 21522 95
imp 18012 21523
imp 21524 95
imp 21506 21525
imp 21526 95
+ 512 550
= 21528 473
* 76 409
= 21530 118
imp 20288 21531
imp 1914 21532
imp 19230 21533
imp 21529 21534
imp 19265 21535
+ 473 513
= 21537 502
= 3599 133
imp 20416 21539
imp 17006 21540
imp 19355 21541
imp 21538 21542
imp 19329 21543
all 21544
+ 502 474
= 21546 428
imp 20547 4107
imp 1307 21548
imp 1270 21549
imp 21547 21550
imp 19420 21551
all 21552
all 21553
imp 577 1309
imp 4105 21555
imp 17430 21556
imp 18013 21557
imp 19522 21558
all 21559
all 21560
all 21561
imp 19535 1225
imp 5938 1313
imp 21564 95
imp 21565 95
imp 19565 21566
imp 21567 95
imp 21568 95
imp 19541 21569
imp 21570 95
imp 21571 95
all 21572
imp 21573 95
imp 21574 95
all 21575
imp 21576 95
imp 21577 95
all 21578
imp 21579 95
imp 21580 95
all 21581
imp 21582 95
imp 19540 21583
imp 21584 95
imp 21563 21585
imp 21586 95
imp 4244 1562
imp 18170 21588
imp 19241 21589
imp 21587 21590
all 21591
all 21592
all 21593
all 21594
= 7568 549
imp 21596 95
all 21597
imp 21598 95
imp 21599 1225
= 1227 1271
imp 21601 95
all 21602
imp 21603 95
= 1232 3083
imp 19631 1316
imp 21606 95
imp 21607 95
imp 21605 21608
imp 21609 95
imp 21610 95
all 21611
imp 21612 95
imp 21613 95
all 21614
imp 21615 95
imp 21616 95
all 21617
imp 21618 95
imp 21619 95
all 21620
imp 21621 95
imp 21604 21622
imp 21623 95
imp 21600 21624
imp 21625 95
= 1156 1242
imp 19299 1563
imp 21627 21628
imp 21626 21629
all 21630
all 21631
all 21632
all 21633
all 21634
spec 1572 512 3739
spec 21635 549 21636
spec 21595 133 21637
spec 21562 471 21638
spec 21554 20 21639
spec 21545 8 21640
spec 21536 20154 21641
mp 21527 21642 3739
= 21528 0
subst 21281 20949 20958 21079 21077
= 21528 4040
refl 21504
law 21647
subst 21646 471 21084 21133 21648
subst 21644 21088 20958 21103 21649
subst 21644 20958 20949 21645 21650
subst 21644 20949 512 3739 21651
mp 21505 21643 21652
mp 1914 21653 3739
mp 1938 21654 3739
mp 20183 21655 21252
refl 21258
law 21657
subst 21503 21258 20 21656 21658
* 550 0
+ 21275 21660
= 21661 21277
= 0 21268
= 20949 512
imp 18041 3538
imp 18072 4111
imp 21666 95
imp 21667 95
imp 17430 21668
imp 21669 95
imp 21670 95
imp 18048 21671
imp 21672 95
imp 21673 95
all 21674
imp 21675 95
imp 21676 95
all 21677
imp 21678 95
imp 21679 95
all 21680
imp 21681 95
imp 21682 95
all 21683
imp 21684 95
imp 18046 21685
imp 21686 95
imp 21665 21687
imp 21688 95
= 3198 474
imp 21690 95
all 21691
imp 21692 95
imp 21693 1225
= 5227 502
imp 21695 95
all 21696
imp 21697 95
= 20302 1279
imp 20327 1313
imp 21700 95
imp 21701 95
imp 18170 21702
imp 21703 95
imp 21704 95
imp 21699 21705
imp 21706 95
imp 21707 95
all 21708
imp 21709 95
imp 21710 95
all 21711
imp 21712 95
imp 21713 95
all 21714
imp 21715 95
imp 21716 95
all 21717
imp 21718 95
imp 21698 21719
imp 21720 95
imp 21694 21721
imp 21722 95
= 20951 473
* 20289 133
= 21725 118
imp 19457 21726
imp 20233 21727
imp 19230 21728
imp 21724 21729
imp 21723 21730
= 5402 1166
imp 21732 95
all 21733
imp 21734 95
imp 21735 5272
= 3198 428
imp 21737 95
all 21738
imp 21739 95
= 20429 1242
imp 20484 5450
imp 21742 95
imp 21743 95
imp 19299 21744
imp 21745 95
imp 21746 95
imp 21741 21747
imp 21748 95
imp 21749 95
all 21750
imp 21751 95
imp 21752 95
all 21753
imp 21754 95
imp 21755 95
all 21756
imp 21757 95
imp 21758 95
all 21759
imp 21760 95
imp 21740 21761
imp 21762 95
imp 21736 21763
imp 21764 95
+ 474 512
= 21766 502
= 1657 133
imp 19080 21768
imp 17307 21769
imp 19355 21770
imp 21767 21771
imp 21765 21772
all 21773
= 5525 1629
imp 21775 95
all 21776
imp 21777 95
imp 21778 5429
= 5402 1158
imp 21780 95
all 21781
imp 21782 95
= 20559 1271
imp 20614 19305
imp 21785 95
imp 21786 95
imp 19396 21787
imp 21788 95
imp 21789 95
imp 21784 21790
imp 21791 95
imp 21792 95
all 21793
imp 21794 95
imp 21795 95
all 21796
imp 21797 95
imp 21798 95
all 21799
imp 21800 95
imp 21801 95
all 21802
imp 21803 95
imp 21783 21804
imp 21805 95
imp 21779 21806
imp 21807 95
+ 1166 473
= 21809 428
imp 21157 3600
imp 17940 21811
imp 1270 21812
imp 21810 21813
imp 21808 21814
all 21815
all 21816
= 5743 1594
imp 21818 95
all 21819
imp 21820 95
imp 21821 3064
= 5525 1279
imp 21823 95
all 21824
imp 21825 95
= 20664 1234
imp 20719 3153
imp 21828 95
imp 21829 95
imp 19498 21830
imp 21831 95
imp 21832 95
imp 21827 21833
imp 21834 95
imp 21835 95
all 21836
imp 21837 95
imp 21838 95
all 21839
imp 21840 95
imp 21841 95
all 21842
imp 21843 95
imp 21844 95
all 21845
imp 21846 95
imp 21826 21847
imp 21848 95
imp 21822 21849
imp 21850 95
imp 577 4107
imp 18072 21852
imp 17430 21853
imp 18048 21854
imp 21851 21855
all 21856
all 21857
all 21858
= 5820 1280
imp 21860 95
all 21861
imp 21862 95
imp 21863 1225
= 5743 1242
imp 21865 95
all 21866
imp 21867 95
= 20769 4173
imp 19565 20832
imp 21870 95
imp 21871 95
imp 21869 21872
imp 21873 95
imp 21874 95
all 21875
imp 21876 95
imp 21877 95
all 21878
imp 21879 95
imp 21880 95
all 21881
imp 21882 95
imp 21883 95
all 21884
imp 21885 95
imp 21868 21886
imp 21887 95
imp 21864 21888
imp 21889 95
imp 20327 1562
imp 18170 21891
imp 21699 21892
imp 21890 21893
all 21894
all 21895
all 21896
all 21897
spec 21635 550 21636
spec 21898 118 21899
spec 21859 409 21900
spec 21817 20 21901
spec 21774 551 21902
spec 21731 0 21903
mp 21689 21904 3739
mp 21664 21905 3739
mp 1914 21906 3739
mp 20208 21907 21220
mp 19045 21908 3739
refl 21261
law 21910
subst 21663 21261 20 21909 21911
subst 21662 20 21261 21912 21494
subst 21502 20 21258 21659 21913
subst 21271 21274 20157 21499 21914
* 0 14309
* 8 2225
* 0 21917
* 409 549
* 118 21919
* 8 21920
* 0 21921
* 8 15418
* 0 21923
* 0 16388
* 133 409
* 8 21926
* 0 21927
* 133 21919
* 8 21929
* 0 21930
* 8 15525
* 0 21932
+ 21931 21933
+ 21928 21934
+ 21925 21935
+ 21924 21936
+ 21922 21937
+ 21918 21938
+ 21916 21939
= 0 21270
+ 21922 21924
+ 21918 21942
+ 21916 21943
+ 21936 21944
* 20 21919
* 8 21946
* 549 512
* 409 21948
* 20 21949
* 8 21950
* 20 15559
* 8 21952
+ 21951 21953
+ 21947 21954
+ 19147 21955
* 8 15628
* 20 15525
* 8 21958
* 133 21948
* 20 21960
* 8 21961
* 133 512
* 20 21963
* 8 21964
+ 21962 21965
+ 21959 21966
+ 21957 21967
+ 21956 21968
= 21969 0
+ 21924 21935
+ 21922 21971
+ 21918 21972
+ 21916 21973
+ 21925 21974
+ 21965 21955
+ 21962 21976
+ 21959 21977
+ 21957 21978
+ 19147 21979
= 21980 0
+ 21925 21973
+ 21916 21982
+ 19147 21978
+ 21957 21984
+ 21957 0
= 21985 21986
= 21984 0
+ 21925 21972
+ 21918 21989
+ 19147 21977
+ 21959 21991
+ 21959 0
= 21992 21993
= 21991 0
+ 21925 21971
+ 21922 21996
+ 19147 21976
+ 21962 21998
+ 21962 0
= 21999 22000
+ 21965 0
+ 19147 22002
+ 19147 0
+ 21965 22004
= 22003 22005
* 20 15418
+ 22007 11
+ 22007 0
+ 8 22009
= 22008 22010
all 22011
spec 37 21925 3739
spec 22012 21924 22013
spec 22006 21935 22014
refl 21997
law 22016
subst 22001 21996 21937 22015 22017
+ 19147 22000
+ 21962 22004
= 22019 22020
spec 22012 21922 22013
spec 22021 21971 22022
subst 21995 21997 21938 22018 22023
refl 21990
law 22025
subst 21994 21989 21938 22024 22026
+ 19147 21993
+ 21959 22004
= 22028 22029
spec 22012 21918 22013
spec 22030 21972 22031
subst 21988 21990 21939 22027 22032
refl 21983
law 22034
subst 21987 21982 21939 22033 22035
+ 19147 21986
+ 21957 22004
= 22037 22038
spec 22012 21916 22013
spec 22039 21973 22040
subst 21981 21983 21940 22036 22041
+ 21935 21944
+ 21925 22043
+ 21955 21968
+ 19147 22045
= 22046 22004
= 22045 0
+ 21924 21934
+ 21922 22049
+ 21918 22050
+ 21916 22051
+ 21928 22052
+ 21965 21954
+ 21962 22054
+ 21959 22055
+ 21957 22056
+ 21947 22057
= 22058 0
+ 21928 22051
+ 21916 22060
+ 21947 22056
+ 21957 22062
= 22063 21986
= 22062 0
+ 21928 22050
+ 21918 22066
+ 21947 22055
+ 21959 22068
= 22069 21993
= 22068 0
+ 21928 22049
+ 21922 22072
+ 21947 22054
+ 21962 22074
= 22075 22000
+ 21947 22002
+ 21947 0
+ 21965 22078
= 22077 22079
* 118 21948
* 20 22081
+ 22082 11
+ 22082 0
+ 8 22084
= 22083 22085
all 22086
spec 37 21928 3739
spec 22087 21924 22088
spec 22080 21934 22089
refl 22073
law 22091
subst 22076 22072 21971 22090 22092
+ 21947 22000
+ 21962 22078
= 22094 22095
spec 22087 21922 22088
spec 22096 22049 22097
subst 22071 22073 21972 22093 22098
refl 22067
law 22100
subst 22070 22066 21972 22099 22101
+ 21947 21993
+ 21959 22078
= 22103 22104
spec 22087 21918 22088
spec 22105 22050 22106
subst 22065 22067 21973 22102 22107
refl 22061
law 22109
subst 22064 22060 21973 22108 22110
+ 21947 21986
+ 21957 22078
= 22112 22113
spec 22087 21916 22088
spec 22114 22051 22115
subst 22059 22061 21974 22111 22116
+ 21934 21944
+ 21928 22118
+ 21954 21968
+ 21947 22120
= 22121 22078
= 22120 0
+ 21924 21933
+ 21922 22124
+ 21918 22125
+ 21916 22126
+ 21931 22127
+ 21965 21953
+ 21962 22129
+ 21959 22130
+ 21957 22131
+ 21951 22132
= 22133 0
+ 21931 22126
+ 21916 22135
+ 21951 22131
+ 21957 22137
= 22138 21986
= 22137 0
+ 21931 22125
+ 21918 22141
+ 21951 22130
+ 21959 22143
= 22144 21993
= 22143 0
+ 21931 22124
+ 21922 22147
+ 21951 22129
+ 21962 22149
= 22150 22000
+ 21951 22002
+ 21951 0
+ 21965 22153
= 22152 22154
* 512 473
* 549 22156
* 118 22157
* 20 22158
+ 22159 11
+ 22159 0
+ 8 22161
= 22160 22162
all 22163
spec 37 21931 3739
spec 22164 21924 22165
spec 22155 21933 22166
refl 22148
law 22168
subst 22151 22147 22049 22167 22169
+ 21951 22000
+ 21962 22153
= 22171 22172
spec 22164 21922 22165
spec 22173 22124 22174
subst 22146 22148 22050 22170 22175
refl 22142
law 22177
subst 22145 22141 22050 22176 22178
+ 21951 21993
+ 21959 22153
= 22180 22181
spec 22164 21918 22165
spec 22182 22125 22183
subst 22140 22142 22051 22179 22184
refl 22136
law 22186
subst 22139 22135 22051 22185 22187
+ 21951 21986
+ 21957 22153
= 22189 22190
spec 22164 21916 22165
spec 22191 22126 22192
subst 22134 22136 22052 22188 22193
+ 21933 21944
+ 21931 22195
+ 21953 21968
+ 21951 22197
= 22198 22153
= 22197 0
+ 21933 21943
+ 21916 22201
+ 21953 21967
+ 21957 22203
= 22204 21986
= 22203 0
+ 21933 21942
+ 21918 22207
+ 21953 21966
+ 21959 22209
= 22210 21993
= 22209 0
+ 21933 21924
+ 21922 22213
+ 21953 21965
+ 21962 22215
= 22216 22000
+ 21953 0
+ 0 21953
= 22218 22219
spec 18 21933 3739
spec 22220 21924 22221
refl 22214
law 22223
subst 22217 22213 22124 22222 22224
+ 21953 22000
+ 21962 22218
= 22226 22227
* 118 15658
* 20 22229
+ 22230 11
+ 22230 0
+ 8 22232
= 22231 22233
all 22234
spec 37 21933 3739
spec 22235 21922 22236
spec 22228 21924 22237
subst 22212 22214 22125 22225 22238
refl 22208
law 22240
subst 22211 22207 22125 22239 22241
+ 21953 21993
+ 21959 22218
= 22243 22244
spec 22235 21918 22236
spec 22245 21942 22246
subst 22206 22208 22126 22242 22247
refl 22202
law 22249
subst 22205 22201 22126 22248 22250
+ 21953 21986
+ 21957 22218
= 22252 22253
spec 22235 21916 22236
spec 22254 21943 22255
subst 22200 22202 22127 22251 22256
refl 22196
law 22258
subst 22199 22195 22127 22257 22259
+ 21954 0
+ 21951 22218
= 22261 22262
+ 22159 8
+ 22264 0
= 22265 22160
all 22266
spec 26 21931 3739
spec 22267 21933 22268
spec 22263 21944 22269
subst 22123 22196 22128 22260 22270
subst 22123 22128 22052 22194 22271
refl 22119
law 22273
subst 22122 22118 22052 22272 22274
+ 21955 0
+ 21947 22261
= 22276 22277
+ 22082 8
+ 22279 0
= 22280 22083
all 22281
spec 26 21928 3739
spec 22282 21934 22283
spec 22278 21944 22284
subst 22048 22119 22053 22275 22285
subst 22048 22053 21974 22117 22286
refl 22044
law 22288
subst 22047 22043 21974 22287 22289
+ 21956 0
+ 19147 22276
= 22291 22292
+ 22007 8
+ 22294 0
= 22295 22008
all 22296
spec 26 21925 3739
spec 22297 21935 22298
spec 22293 21944 22299
subst 21970 22044 21975 22290 22300
subst 21970 21975 21940 22042 22301
+ 21936 21262
+ 21956 21269
= 22304 22291
= 21269 0
+ 21916 21924
* 21084 22307
+ 21957 21965
* 20973 22309
= 22310 0
+ 21918 21922
+ 22307 22312
+ 21959 21962
+ 22309 22314
= 22315 0
+ 21924 22312
+ 21916 22317
+ 21965 22314
+ 21957 22319
= 22320 21986
= 22319 0
+ 21924 21922
+ 21918 22323
+ 21965 21962
+ 21959 22325
= 22326 21993
+ 0 21965
= 22002 22328
spec 18 21924 3739
spec 22329 21922 22330
refl 22324
law 22332
subst 22327 22323 21942 22331 22333
+ 21965 21993
+ 21959 22002
= 22335 22336
* 409 473
* 118 22338
* 20 22339
+ 22340 11
+ 22340 0
+ 8 22342
= 22341 22343
all 22344
spec 37 21924 3739
spec 22345 21918 22346
spec 22337 21922 22347
subst 22322 22324 21943 22334 22348
refl 22318
law 22350
subst 22321 22317 21943 22349 22351
+ 22309 0
+ 21957 22002
= 22353 22354
* 20 2225
+ 22356 8
+ 22357 0
+ 22356 11
= 22358 22359
all 22360
spec 26 21916 3739
spec 22361 21924 22362
spec 22355 22312 22363
subst 22316 22318 21944 22352 22364
* 57 22307
* 409 22307
+ 22366 22367
* 57 22309
* 549 22309
+ 22369 22370
= 22371 0
+ 22307 22367
+ 22309 22370
= 22374 22353
= 22370 0
* 409 21916
* 409 21924
+ 22377 22378
* 549 21957
* 549 21965
+ 22380 22381
= 22382 0
+ 21918 22378
+ 21959 22381
= 22385 21993
= 22381 0
* 409 21923
* 0 22388
* 549 21964
* 8 22390
= 22391 65
= 22390 0
* 409 15418
* 8 22394
* 549 21963
* 20 22396
= 22397 76
= 22396 0
* 2225 549
* 15525 0
* 133 19139
= 22401 22402
* 11429 0
* 409 65
= 22404 22405
all 22406
spec 92 118 3739
spec 22407 409 22408
spec 22403 549 22409
* 11393 549
* 549 133
* 22412 512
= 22413 6082
spec 19158 118 19159
refl 22411
law 22416
subst 22414 11393 2225 22415 22417
= 0 22413
* 22412 0
* 549 11773
= 22420 22421
spec 19184 118 19185
spec 22422 549 22423
subst 22419 22411 22394 22424 22417
subst 22399 22411 22400 22418 22425
subst 22399 22400 21920 22410 22426
refl 22395
law 22428
subst 22398 22394 21920 22427 22429
* 2161 15418
spec 19167 15418 19168
* 11429 15418
* 5048 21963
* 0 21963
= 22434 22435
refl 22433
law 22437
subst 22436 11429 2161 19173 22438
= 0 22434
spec 19180 15418 19186
subst 22440 22433 22388 22441 22438
subst 22393 22433 22431 22439 22442
subst 22393 22431 22395 22432 22443
subst 22393 22395 21921 22430 22444
refl 22389
law 22446
subst 22392 22388 21921 22445 22447
* 12628 21923
* 6062 0
* 8 19139
= 22450 22451
spec 92 0 3739
spec 91 409 22453
spec 22452 21923 22454
* 2607 21923
* 6105 21964
* 0 21964
= 22457 22458
spec 19158 0 19159
refl 22456
law 22461
subst 22459 2607 12628 22460 22462
= 0 22457
* 6105 0
* 549 65
= 22465 22466
spec 19184 0 19185
spec 22467 21923 22468
subst 22464 22456 22378 22469 22462
subst 22387 22456 22449 22463 22470
subst 22387 22449 22389 22455 22471
subst 22387 22389 21922 22448 22472
refl 22384
law 22474
subst 22386 22378 21922 22473 22475
+ 0 22381
= 22382 22477
= 22380 0
* 409 14309
* 0 22480
* 549 15628
* 8 22482
= 22483 65
= 22482 0
* 8 11393
* 20 22412
= 22487 76
refl 22486
law 22489
subst 22488 11393 2225 22415 22490
* 2161 118
spec 19167 118 19168
* 11429 118
* 5048 133
= 22495 15287
refl 22494
law 22497
subst 22496 11429 2161 19173 22498
= 0 22495
spec 19180 118 19186
subst 22500 22494 22480 22501 22498
subst 22485 22494 22492 22499 22502
subst 22485 22492 22486 22493 22503
subst 22485 22486 21917 22491 22504
refl 22481
law 22506
subst 22484 22480 21917 22505 22507
* 12628 14309
spec 22452 14309 22454
* 2607 14309
* 6105 15628
* 0 15628
= 22512 22513
refl 22511
law 22515
subst 22514 2607 12628 22460 22516
= 0 22512
spec 22467 14309 22468
subst 22518 22511 22377 22519 22516
subst 22479 22511 22509 22517 22520
subst 22479 22509 22481 22510 22521
subst 22479 22481 21918 22508 22522
refl 22379
law 22524
subst 22478 22377 21918 22523 22525
subst 22383 22384 22312 22476 22526
* 549 21986
+ 22380 19139
= 22528 22529
* 512 11
+ 3379 6110
= 22531 22532
all 22533
spec 80 409 3739
spec 22534 21916 22535
spec 22530 21924 22536
subst 22376 22379 22312 22527 22537
refl 22373
law 22539
subst 22375 22367 22312 22538 22540
+ 0 22370
= 22371 22542
= 22369 0
* 57 21916
* 57 21924
+ 22545 22546
* 57 21957
* 57 21965
+ 22548 22549
= 22550 0
+ 21916 22546
+ 21957 22549
= 22553 21986
spec 62 21924 3739
refl 22552
law 22556
subst 22554 22546 21924 22555 22557
+ 0 22549
= 22550 22559
spec 62 21916 3739
refl 22547
law 22562
subst 22560 22545 21916 22561 22563
subst 22551 22552 22307 22558 22564
* 57 21986
+ 22548 61
= 22566 22567
spec 11066 21916 11067
spec 22568 21924 22569
subst 22544 22547 22307 22565 22570
refl 22368
law 22572
subst 22543 22366 22307 22571 22573
subst 22372 22373 22313 22541 22574
spec 21450 22307 21451
subst 22311 22368 22313 22575 22576
subst 22311 22313 21944 22365 22577
* 21084 21261
* 20973 21268
= 22580 21448
= 21268 0
* 0 6062
+ 70 22583
* 22584 118
* 8 6064
+ 6067 22586
* 22587 133
= 22588 0
* 70 118
* 22583 118
+ 22590 22591
* 6067 133
* 22586 133
+ 22593 22594
= 22595 0
+ 21916 22591
+ 21957 22594
= 22598 21986
= 22594 0
* 6062 118
* 0 22601
* 6064 133
* 8 22603
= 22604 65
= 22603 0
* 8 4031
* 20 4002
= 22608 76
spec 6111 118 6112
refl 22607
law 22611
subst 22609 4031 15418 22610 22612
spec 6144 118 6145
subst 22606 22607 21923 22613 22614
refl 22602
law 22616
subst 22605 22601 21923 22615 22617
* 22586 0
* 8 6142
= 22619 22620
spec 91 6062 22453
spec 22621 118 22622
subst 22600 22602 21924 22618 22623
refl 22597
law 22625
subst 22599 22591 21924 22624 22626
+ 0 22594
= 22595 22628
* 6067 0
* 8 76
= 22630 22631
spec 91 8 22453
spec 22632 118 22633
refl 22592
law 22635
subst 22629 22590 21916 22634 22636
subst 22596 22597 22307 22627 22637
* 22587 0
+ 22630 22619
= 22639 22640
+ 6069 8
* 22642 0
+ 6070 65
= 22643 22644
all 22645
spec 86 70 3739
spec 22646 22583 22647
spec 22641 118 22648
subst 22589 22592 22307 22638 22649
= 21268 15287
= 21267 0
+ 8 6062
* 22653 0
+ 20 6064
* 22655 8
= 22656 0
+ 65 22450
* 6064 8
+ 75 22659
= 22660 0
+ 70 22450
+ 6067 22659
= 22663 11644
= 22659 0
* 8 19157
* 20 2192
= 22667 0
* 70 549
spec 22632 549 22633
* 75 512
= 22671 6082
= 76 6124
spec 72 8 3739
spec 22673 0 22674
refl 3599
law 22676
subst 22672 65 70 22675 22677
= 0 22671
spec 6076 0 6077
spec 90 549 22680
subst 22679 3599 22666 22681 22677
subst 22668 3599 22669 22678 22682
subst 22668 22669 22583 22670 22683
* 20 3379
= 22685 76
spec 6111 0 6112
refl 22451
law 22688
subst 22686 19139 19157 22687 22689
spec 6144 0 6145
subst 22665 22451 22666 22690 22691
subst 22665 22666 22583 22684 22692
refl 22662
law 22694
subst 22664 22450 22583 22693 22695
+ 0 22659
= 22660 22697
refl 22658
law 22699
subst 22698 65 70 22675 22700
subst 22661 22662 22584 22696 22701
* 22655 0
+ 76 6142
= 22703 22704
* 141 0
+ 638 65
= 22706 22707
all 22708
spec 86 8 3739
spec 22709 6062 22710
spec 22705 0 22711
subst 22657 22658 22584 22702 22712
= 21267 70
= 20157 0
* 20973 8
* 21038 20
= 22717 0
+ 413 6105
+ 3311 6107
= 22720 0
+ 8 6105
+ 20 6107
= 22723 28
refl 22722
law 22725
subst 22724 6105 6062 6113 22726
+ 0 6107
= 22720 22728
refl 22719
law 22730
subst 22729 413 8 14492 22731
subst 22721 22722 22653 22727 22732
spec 21484 8 21485
subst 22718 22719 22653 22733 22734
= 20157 6124
refl 551
law 22737
subst 22736 550 20973 21075 22738
subst 22715 22716 22653 22735 22739
refl 21260
law 22741
subst 22714 551 22653 22740 22742
subst 22652 22654 22584 22713 22743
subst 22651 21260 22584 22744 21911
subst 22582 22585 22307 22650 22745
refl 22579
law 22747
subst 22581 21261 22307 22746 22748
* 0 21268
= 21269 22750
refl 21262
law 22752
subst 22751 471 21084 21133 22753
subst 22306 22579 22308 22749 22754
subst 22306 22308 21944 22578 22755
refl 22303
law 22757
subst 22305 21262 21944 22756 22758
+ 0 21269
= 21270 22760
= 21266 0
+ 21925 21928
* 20973 22763
+ 19147 21947
* 21038 22765
= 22766 0
+ 22763 21934
+ 22765 0
+ 19147 22078
= 22769 22770
spec 22297 21928 22298
spec 22771 21934 22772
* 57 22763
* 549 22763
+ 22774 22775
* 57 22765
* 512 22765
+ 22777 22778
= 22779 0
+ 22763 22775
+ 22765 22778
= 22782 22769
= 22778 0
+ 21933 21931
spec 22220 21931 22221
* 549 21925
* 549 21928
+ 22787 22788
* 512 19147
* 512 21947
+ 22790 22791
= 22792 0
+ 21933 22788
+ 21953 22791
= 22795 22218
= 22791 0
* 549 21927
* 0 22798
* 512 21946
* 8 22800
= 22801 65
= 22800 0
* 549 21926
* 8 22804
* 512 21919
* 20 22806
= 22807 76
= 22806 0
* 133 7427
* 409 7432
= 22811 2607
spec 6111 409 6112
refl 22810
law 22814
subst 22812 7427 21919 22813 22815
* 15525 409
* 15559 0
* 409 6110
= 22818 22819
all 22467
spec 92 133 3739
spec 22821 549 22822
spec 22820 409 22823
* 22412 409
* 512 409
* 22826 549
= 22827 19157
spec 6111 133 6112
refl 22825
law 22830
subst 22828 22412 15525 22829 22831
= 0 22827
* 22826 0
* 512 2607
= 22834 22835
spec 6160 133 6161
spec 22836 409 22837
subst 22833 22825 22804 22838 22831
subst 22809 22825 22817 22832 22839
subst 22809 22817 22810 22824 22840
subst 22809 22810 21929 22816 22841
refl 22805
law 22843
subst 22808 22804 21929 22842 22844
* 6062 21926
spec 6144 21926 6145
* 6105 21926
* 6107 21919
* 0 21919
= 22849 22850
refl 22848
law 22852
subst 22851 6105 6062 6113 22853
= 0 22849
spec 6156 21926 6162
subst 22855 22848 22798 22856 22853
subst 22803 22848 22846 22854 22857
subst 22803 22846 22805 22847 22858
subst 22803 22805 21930 22845 22859
refl 22799
law 22861
subst 22802 22798 21930 22860 22862
* 19157 21927
* 2192 0
* 8 6110
= 22865 22866
spec 91 549 22453
spec 22867 21927 22868
* 19139 21927
* 3379 21946
* 0 21946
= 22871 22872
refl 22870
law 22874
subst 22873 19139 19157 22687 22875
= 0 22871
spec 6160 0 6161
spec 19183 21927 22878
subst 22877 22870 22788 22879 22875
subst 22797 22870 22864 22876 22880
subst 22797 22864 22799 22869 22881
subst 22797 22799 21931 22863 22882
refl 22794
law 22884
subst 22796 22788 21931 22883 22885
+ 0 22791
= 22792 22887
= 22790 0
* 549 16388
* 0 22890
* 512 19146
* 8 22892
= 22893 65
= 22892 0
* 8 22412
* 20 22826
= 22897 76
refl 22896
law 22899
subst 22898 22412 15525 22829 22900
* 6062 133
spec 6144 133 6145
* 6105 133
* 6107 409
= 22905 12628
refl 22904
law 22907
subst 22906 6105 6062 6113 22908
= 0 22905
spec 6156 133 6162
subst 22910 22904 22890 22911 22908
subst 22895 22904 22902 22909 22912
subst 22895 22902 22896 22903 22913
subst 22895 22896 21932 22901 22914
refl 22891
law 22916
subst 22894 22890 21932 22915 22917
* 19157 16388
spec 22867 16388 22868
* 19139 16388
* 3379 19146
* 0 19146
= 22922 22923
refl 22921
law 22925
subst 22924 19139 19157 22687 22926
= 0 22922
spec 19183 16388 22878
subst 22928 22921 22787 22929 22926
subst 22889 22921 22919 22927 22930
subst 22889 22919 22891 22920 22931
subst 22889 22891 21933 22918 22932
refl 22789
law 22934
subst 22888 22787 21933 22933 22935
subst 22793 22794 22785 22886 22936
* 512 22004
+ 22790 6110
= 22938 22939
* 473 11
* 473 0
+ 4269 22942
= 22941 22943
all 22944
spec 80 549 3739
spec 22945 21925 22946
spec 22940 21928 22947
subst 22784 22789 22785 22937 22948
subst 22784 22785 21934 22786 22949
refl 22781
law 22951
subst 22783 22775 21934 22950 22952
+ 0 22778
= 22779 22954
= 22777 0
* 57 21925
* 57 21928
+ 22957 22958
* 57 19147
* 57 21947
+ 22960 22961
= 22962 0
+ 21925 22958
+ 19147 22961
= 22965 22004
spec 62 21928 3739
refl 22964
law 22968
subst 22966 22958 21928 22967 22969
+ 0 22961
= 22962 22971
spec 62 21925 3739
refl 22959
law 22974
subst 22972 22957 21925 22973 22975
subst 22963 22964 22763 22970 22976
* 57 22004
+ 22960 61
= 22978 22979
spec 11066 21925 11067
spec 22980 21928 22981
subst 22956 22959 22763 22977 22982
refl 22776
law 22984
subst 22955 22774 22763 22983 22985
subst 22780 22781 22768 22953 22986
spec 21484 22763 21485
subst 22767 22776 22768 22987 22988
subst 22767 22768 21936 22773 22989
* 20973 21258
* 21038 21265
= 22992 21482
= 21265 0
* 0 2161
+ 70 22995
* 22996 133
+ 6067 6055
* 22998 409
= 22999 0
* 70 133
* 22995 133
+ 23001 23002
* 6055 409
+ 19198 23004
= 23005 0
+ 21925 23002
+ 19147 23004
= 23008 22004
= 23004 0
* 2161 133
* 0 23011
* 6054 409
* 8 23013
= 23014 65
= 23013 0
* 8 7387
* 20 7427
= 23018 76
spec 19158 133 19159
refl 23017
law 23021
subst 23019 7387 21926 23020 23022
spec 19167 133 19168
subst 23016 23017 21927 23023 23024
refl 23012
law 23026
subst 23015 23011 21927 23025 23027
* 6055 0
* 8 19165
= 23029 23030
spec 91 2161 22453
spec 23031 133 23032
subst 23010 23012 21928 23028 23033
refl 23007
law 23035
subst 23009 23002 21928 23034 23036
+ 0 23004
= 23005 23038
spec 22632 133 22633
refl 23003
law 23041
subst 23039 23001 21925 23040 23042
subst 23006 23007 22763 23037 23043
* 22998 0
+ 22630 23029
= 23045 23046
spec 22646 22995 22647
spec 23047 133 23048
subst 23000 23003 22763 23044 23049
= 21265 12628
= 21264 0
+ 0 12628
* 8 23053
* 20 22653
= 23055 0
* 8 12628
+ 65 23057
+ 75 6063
= 23059 0
+ 70 23057
+ 6067 6063
= 23062 11644
= 6063 0
* 70 409
spec 22632 409 22633
= 6080 19157
refl 1657
law 23068
subst 23067 65 70 22675 23069
= 0 6080
spec 90 409 22680
subst 23071 1657 23057 23072 23069
subst 23064 1657 23065 23070 23073
subst 23064 23065 22995 23066 23074
refl 23061
law 23076
subst 23063 23057 22995 23075 23077
+ 0 6063
= 23059 23079
refl 23058
law 23081
subst 23080 65 70 22675 23082
subst 23060 23061 22996 23078 23083
all 14447
spec 80 8 3739
spec 23085 0 23086
spec 78 12628 23087
subst 23056 23058 22996 23084 23088
= 21264 76
= 551 0
* 21084 0
= 22716 0
+ 61 2607
= 22719 0
+ 0 2607
= 22722 11
refl 23096
law 23098
subst 23097 2607 12628 22460 23099
+ 0 6105
= 22719 23101
refl 23094
law 23103
subst 23102 61 0 14759 23104
subst 23095 23096 23053 23100 23105
spec 21450 0 21451
subst 23093 23094 23053 23106 23107
= 551 70
refl 20154
law 23110
subst 23109 471 21084 21133 23111
subst 23091 23092 23053 23108 23112
refl 21257
law 23114
subst 23090 20154 23053 23113 23115
subst 23052 23054 22996 23089 23116
subst 23051 21257 22996 23117 21658
subst 22994 22997 22763 23050 23118
refl 22991
law 23120
subst 22993 21258 22763 23119 23121
* 0 21265
= 21266 23123
refl 21259
law 23125
subst 23124 550 20973 21075 23126
subst 22762 22991 22764 23122 23127
subst 22762 22764 21936 22990 23128
refl 21263
law 23130
subst 22761 21259 21936 23129 23131
subst 21271 22303 21945 22759 23132
subst 21271 21945 21940 22302 23133
subst 21941 21263 21940 23134 23131
* 8 21919
* 0 23136
+ 23137 22583
+ 22995 23138
+ 70 23139
* 23140 15042
* 20 21948
* 8 23142
+ 23143 22586
+ 6055 23144
+ 6067 23145
+ 133 409
* 23146 23147
= 23148 0
+ 21916 21925
+ 23150 21973
+ 21957 19147
+ 23152 21978
= 23153 0
+ 23152 0
= 23155 22038
spec 22361 21925 22362
spec 23156 21973 23157
subst 23154 21983 21940 22036 23158
* 70 15042
* 23139 15042
+ 23160 23161
* 6067 23147
* 23145 23147
+ 23163 23164
= 23165 0
+ 23150 23161
+ 23152 23164
= 23168 23155
= 23164 0
+ 21918 21928
+ 23171 22050
+ 21959 21947
+ 23173 22055
= 23174 0
+ 23173 0
= 23176 22104
* 118 15559
* 20 23178
+ 23179 8
+ 23180 0
+ 23179 11
= 23181 23182
all 23183
spec 26 21918 3739
spec 23184 21928 23185
spec 23177 22050 23186
subst 23175 22067 21973 22102 23187
* 22995 15042
* 23138 15042
+ 23189 23190
* 6055 23147
* 23144 23147
+ 23192 23193
= 23194 0
+ 23171 23190
+ 23173 23193
= 23197 23176
= 23193 0
+ 21922 21931
+ 23200 22124
+ 21962 21951
+ 23202 22129
= 23203 0
+ 23202 0
= 23205 22172
* 409 22156
* 118 23207
* 20 23208
+ 23209 8
+ 23210 0
+ 23209 11
= 23211 23212
all 23213
spec 26 21922 3739
spec 23214 21931 23215
spec 23206 22124 23216
subst 23204 22148 22050 22170 23217
* 23137 15042
* 22583 15042
+ 23219 23220
* 23143 23147
* 22586 23147
+ 23222 23223
= 23224 0
+ 23200 23220
+ 23202 23223
= 23227 23205
= 23223 0
* 22583 133
+ 22591 23230
* 22586 409
+ 22594 23232
= 23233 0
+ 21924 23230
+ 21965 23232
= 23236 22002
= 23232 0
* 0 22902
* 6064 409
* 8 23240
= 23241 65
= 23240 0
subst 23243 22896 21932 22901 22903
refl 23239
law 23245
subst 23242 22902 21932 23244 23246
spec 22621 133 22622
subst 23238 23239 21933 23247 23248
refl 23235
law 23250
subst 23237 23230 21933 23249 23251
+ 0 23232
= 23233 23253
refl 23231
law 23255
subst 23254 22591 21924 22624 23256
subst 23234 23235 22124 23252 23257
* 22586 134
+ 22594 22619
= 23259 23260
* 118 473
* 20 23262
* 23263 11
* 23263 8
* 23263 0
+ 23265 23266
= 23264 23267
all 23268
spec 80 22583 3739
spec 23269 118 23270
spec 23261 133 23271
subst 23229 23231 22124 23258 23272
refl 23226
law 23274
subst 23228 23220 22124 23273 23275
+ 0 23223
= 23224 23277
= 23222 0
* 23137 118
* 23137 133
+ 23280 23281
* 23143 133
* 23143 409
+ 23283 23284
= 23285 0
+ 21922 23281
+ 21962 23284
= 23288 22000
= 23284 0
* 23136 133
* 0 23291
* 23142 409
* 8 23293
= 23294 65
= 23293 0
* 21919 133
* 8 23297
* 21948 409
* 20 23299
= 23300 76
= 23299 0
* 409 15525
* 549 15559
= 23304 0
* 21926 549
* 21919 0
* 409 19139
= 23307 23308
spec 22821 409 22822
spec 23309 549 23310
* 7387 549
* 7427 512
= 23313 6082
refl 23312
law 23315
subst 23314 7387 21926 23020 23316
= 0 23313
* 7427 0
* 549 2607
= 23319 23320
spec 19184 133 19185
spec 23321 549 23322
subst 23318 23312 23303 23323 23316
subst 23305 23312 23306 23317 23324
subst 23305 23306 21929 23311 23325
* 409 22412
* 549 22826
= 23328 19139
refl 23327
law 23330
subst 23329 22412 15525 22829 23331
* 21948 0
* 549 6110
= 23333 23334
spec 19184 549 19185
spec 23335 133 23336
subst 23302 23327 23303 23332 23337
subst 23302 23303 21929 23326 23338
refl 23298
law 23340
subst 23301 23297 21929 23339 23341
* 23142 0
* 20 23333
= 23343 23344
spec 6076 21919 6077
spec 23345 133 23346
subst 23296 23298 21930 23342 23347
refl 23292
law 23349
subst 23295 23291 21930 23348 23350
* 23143 0
* 8 23343
= 23352 23353
spec 91 23136 22453
spec 23354 133 23355
subst 23290 23292 21931 23351 23356
refl 23287
law 23358
subst 23289 23281 21931 23357 23359
+ 0 23284
= 23285 23361
= 23283 0
* 23136 118
* 0 23364
* 23142 133
* 8 23366
= 23367 65
= 23366 0
* 21919 118
* 8 23370
* 21948 133
* 20 23372
= 23373 76
= 23372 0
* 409 4031
* 549 4002
= 23377 19139
refl 23376
law 23379
subst 23378 4031 15418 22610 23380
spec 23335 118 23336
subst 23375 23376 22394 23381 23382
subst 23375 22394 21920 22427 23383
refl 23371
law 23385
subst 23374 23370 21920 23384 23386
spec 23345 118 23346
subst 23369 23371 21921 23387 23388
refl 23365
law 23390
subst 23368 23364 21921 23389 23391
spec 23354 118 23355
subst 23363 23365 21922 23392 23393
refl 23282
law 23395
subst 23362 23280 21922 23394 23396
subst 23286 23287 23200 23360 23397
* 23143 134
+ 23283 23352
= 23399 23400
* 118 22156
* 20 23402
* 23403 11
* 23403 8
* 23403 0
+ 23405 23406
= 23404 23407
all 23408
spec 80 23137 3739
spec 23409 118 23410
spec 23401 133 23411
subst 23279 23282 23200 23398 23412
refl 23221
law 23414
subst 23278 23219 23200 23413 23415
subst 23225 23226 23201 23276 23416
* 23144 0
+ 23352 22619
= 23418 23419
+ 23403 8
* 23421 0
+ 23406 65
= 23422 23423
all 23424
spec 86 23137 3739
spec 23425 22583 23426
spec 23420 15042 23427
subst 23199 23221 23201 23417 23428
subst 23199 23201 22050 23218 23429
refl 23196
law 23431
subst 23198 23190 22050 23430 23432
+ 0 23193
= 23194 23434
= 23192 0
* 22995 118
+ 23437 23002
* 6055 133
+ 23439 23004
= 23440 0
+ 21918 23002
+ 21959 23004
= 23443 21993
refl 23442
law 23445
subst 23444 23002 21928 23034 23446
= 23440 23038
= 23439 0
* 0 22492
* 6054 133
* 8 23451
= 23452 65
= 23451 0
subst 23454 22486 21917 22491 22493
refl 23450
law 23456
subst 23453 22492 21917 23455 23457
spec 23031 118 23032
subst 23449 23450 21918 23458 23459
refl 23438
law 23461
subst 23448 23437 21918 23460 23462
subst 23441 23442 23171 23447 23463
* 6055 134
+ 23439 23029
= 23465 23466
* 20 6059
* 23468 11
* 23468 8
* 23468 0
+ 23470 23471
= 23469 23472
all 23473
spec 80 22995 3739
spec 23474 118 23475
spec 23467 133 23476
subst 23436 23438 23171 23464 23477
refl 23191
law 23479
subst 23435 23189 23171 23478 23480
subst 23195 23196 23172 23433 23481
* 23145 0
+ 23029 23418
= 23483 23484
+ 23468 8
* 23486 0
+ 23471 65
= 23487 23488
all 23489
spec 86 22995 3739
spec 23490 23138 23491
spec 23485 15042 23492
subst 23170 23191 23172 23482 23493
subst 23170 23172 21973 23188 23494
refl 23167
law 23496
subst 23169 23161 21973 23495 23497
+ 0 23164
= 23165 23499
= 23163 0
+ 22590 23001
+ 22593 19198
= 23503 0
+ 21916 23001
+ 21957 19198
= 23506 21986
refl 23505
law 23508
subst 23507 23001 21925 23040 23509
+ 0 19198
= 23503 23511
refl 23502
law 23513
subst 23512 22590 21916 22634 23514
subst 23504 23505 23150 23510 23515
* 6067 134
+ 22593 22630
= 23517 23518
* 6069 11
* 6069 8
+ 23521 6070
= 23520 23522
all 23523
spec 80 70 3739
spec 23524 118 23525
spec 23519 133 23526
subst 23501 23502 23150 23516 23527
refl 23162
law 23529
subst 23500 23160 23150 23528 23530
subst 23166 23167 23151 23498 23531
* 23146 0
+ 22630 23483
= 23533 23534
spec 22646 23139 22647
spec 23535 15042 23536
subst 23149 23162 23151 23532 23537
subst 23149 23151 21940 23159 23538
* 23140 408
* 23146 1804
= 23541 23533
= 2557 12564
spec 18 133 3739
spec 23543 118 23544
refl 23540
law 23546
subst 23542 408 15042 23545 23547
* 0 1804
= 21255 23549
= 21254 0
* 22653 23053
* 22655 22653
= 23553 0
+ 22996 23138
+ 22998 0
+ 6055 0
+ 6067 23557
= 23556 23558
+ 22642 0
+ 6069 11
= 23560 23561
all 23562
spec 26 70 3739
spec 23563 22995 23564
spec 23559 23138 23565
* 6062 23053
+ 23054 23567
* 6064 22653
+ 23055 23569
= 23570 0
+ 22996 23567
+ 22998 23569
= 23573 23556
= 23569 0
+ 22583 23137
+ 22586 0
+ 0 22586
= 23577 23578
spec 18 22583 3739
spec 23579 23137 23580
* 6062 12628
+ 22450 23582
* 6064 6062
+ 22659 23584
= 23585 0
+ 22583 23582
+ 22586 23584
= 23588 23577
= 23584 0
* 8 22850
* 8 21948
* 20 23592
= 23593 0
* 70 21919
spec 22632 21919 22633
* 65 21919
* 75 21948
* 0 21948
= 23598 23599
refl 23597
law 23601
subst 23600 65 70 22675 23602
= 0 23598
spec 90 21919 22680
subst 23604 23597 23591 23605 23602
subst 23594 23597 23595 23603 23606
subst 23594 23595 23137 23596 23607
* 549 12628
* 8 23609
* 512 6062
* 20 23611
= 23612 76
= 23611 0
* 0 7427
* 8 7432
= 23616 65
refl 23615
law 23618
subst 23617 7427 21919 22813 23619
* 19157 409
spec 22867 409 22868
* 19139 409
* 3379 549
= 23624 19157
refl 23623
law 23626
subst 23625 19139 19157 22687 23627
= 0 23624
spec 19183 409 22878
subst 23629 23623 23609 23630 23627
subst 23614 23623 23621 23628 23631
subst 23614 23621 23615 23622 23632
subst 23614 23615 22850 23620 23633
refl 23610
law 23635
subst 23613 23609 22850 23634 23636
spec 6144 12628 6145
subst 23590 23610 23591 23637 23638
subst 23590 23591 23137 23608 23639
refl 23587
law 23641
subst 23589 23582 23137 23640 23642
+ 0 23584
= 23585 23644
refl 23583
law 23646
subst 23645 22450 22583 22693 23647
subst 23586 23587 23576 23643 23648
* 6064 11
+ 22659 6142
= 23650 23651
* 23262 11
* 23262 8
* 23262 0
+ 23654 23655
= 23653 23656
all 23657
spec 80 6062 3739
spec 23658 0 23659
spec 23652 12628 23660
subst 23575 23583 23576 23649 23661
subst 23575 23576 23138 23581 23662
refl 23572
law 23664
subst 23574 23567 23138 23663 23665
+ 0 23569
= 23570 23667
refl 23568
law 23669
subst 23668 23054 22996 23089 23670
subst 23571 23572 23555 23666 23671
spec 22705 23053 22711
subst 23554 23568 23555 23672 23673
subst 23554 23555 23140 23566 23674
* 22653 20154
* 22655 551
= 23677 22703
refl 23676
law 23679
subst 23678 20154 23053 23113 23680
* 0 551
= 21254 23682
refl 20155
law 23684
subst 23683 551 22653 22740 23685
subst 23551 23676 23552 23681 23686
subst 23551 23552 23140 23675 23687
refl 20156
law 23689
subst 23550 20155 23140 23688 23690
subst 21256 23540 23141 23548 23691
subst 21256 23141 21940 23539 23692
subst 21256 21940 21263 23135 23693
subst 21256 21263 20157 21915 23694
mp 20158 21253 23695
mp 20153 3739 23696
intro 23697
gen 23698
mp 19047 19048 23699
intro 23700
dne 23701
mp 20121 3739 23702
intro 23703
gen 23704
mp 19047 19048 23705
intro 23706
dne 23707
mp 20088 3739 23708
intro 23709
gen 23710
mp 19047 19048 23711
intro 23712
dne 23713
intro 23714
intro 23715
intro 23716
gen 23717
gen 23718
gen 23719
gen 23720
gen 23721
mp 1842 20063 23722
intro 23723
mp 1334 3739 3739
intro 23725
intro 23726
mp 1336 3739 23727
intro 23728
dne 23729
spec 1229 118 3739
mp 1157 23731 3739
intro 23732
mp 1231 23730 23733
= 19143 118
= 19144 133
* 2459 512
= 23737 409
* 7387 473
= 23739 549
* 7427 502
= 23741 0
= 0 512
= 3198 1245
imp 23744 95
all 23745
imp 23746 95
+ 1250 502
= 20 23748
imp 23749 95
all 23750
imp 23751 95
imp 23752 95
imp 23747 23753
imp 23754 95
imp 23755 95
imp 1241 23756
imp 23757 95
imp 23758 95
imp 427 23759
imp 23760 95
imp 23761 95
all 23762
imp 23763 95
imp 23764 95
all 23765
imp 23766 95
= 5402 4219
imp 23768 95
all 23769
imp 23770 95
+ 4224 428
= 20 23772
imp 23773 95
all 23774
imp 23775 95
imp 23776 95
imp 23771 23777
imp 23778 95
imp 23779 95
imp 4216 23780
imp 23781 95
imp 23782 95
imp 427 23783
imp 23784 95
imp 23785 95
all 23786
imp 23787 95
imp 23788 95
all 23789
imp 23790 95
imp 4216 6458
imp 23792 95
imp 23793 95
imp 427 23794
imp 23795 95
imp 23796 95
all 23797
imp 23798 95
imp 23799 95
all 23800
imp 23801 95
imp 23802 12572
imp 23791 23803
= 548 4366
imp 23805 95
all 23806
imp 23807 95
+ 4371 118
= 20 23809
imp 23810 95
all 23811
imp 23812 95
imp 23813 95
imp 23808 23814
imp 23815 95
imp 23816 95
imp 4363 23817
imp 23818 95
imp 23819 95
imp 427 23820
imp 23821 95
imp 23822 95
all 23823
imp 23824 95
imp 23825 95
all 23826
imp 23827 95
imp 23828 110
imp 4391 23829
all 23830
spec 1560 428 3739
spec 23831 549 23832
spec 23804 20 23833
mp 23767 23834 3739
mp 1270 23835 3739
refl 549
law 23837
subst 23743 549 20 23836 23838
* 12628 502
= 23840 118
= 5227 1282
imp 23842 95
all 23843
imp 23844 95
+ 1287 473
= 20 23846
imp 23847 95
all 23848
imp 23849 95
imp 23850 95
imp 23845 23851
imp 23852 95
imp 23853 95
imp 1278 23854
imp 23855 95
imp 23856 95
imp 427 23857
imp 23858 95
imp 23859 95
all 23860
imp 23861 95
imp 23862 95
all 23863
imp 23864 95
imp 1241 6400
imp 23866 95
imp 23867 95
imp 427 23868
imp 23869 95
imp 23870 95
all 23871
imp 23872 95
imp 23873 95
all 23874
imp 23875 95
= 549 0
imp 23876 23877
imp 23767 23878
imp 23802 110
imp 4244 23880
all 23881
spec 1560 502 3739
spec 23882 409 23883
spec 23879 8 23884
mp 23865 23885 3739
mp 1307 23886 3739
refl 409
law 23888
subst 12054 409 8 23887 23889
* 76 502
= 23891 118
imp 1628 6215
imp 23893 95
imp 23894 95
imp 427 23895
imp 23896 95
imp 23897 95
all 23898
imp 23899 95
imp 23900 95
all 23901
imp 23902 95
= 5227 1596
imp 23904 95
all 23905
imp 23906 95
+ 1601 473
= 20 23908
imp 23909 95
all 23910
imp 23911 95
imp 23912 95
imp 23907 23913
imp 23914 95
imp 23915 95
imp 1593 23916
imp 23917 95
imp 23918 95
imp 427 23919
imp 23920 95
imp 23921 95
all 23922
imp 23923 95
imp 23924 95
all 23925
imp 23926 95
imp 21157 12455
imp 23927 23928
imp 1278 6306
imp 23930 95
imp 23931 95
imp 427 23932
imp 23933 95
imp 23934 95
all 23935
imp 23936 95
imp 23937 95
all 23938
imp 23939 95
imp 23940 110
imp 1307 23941
all 23942
spec 1560 512 3739
spec 23943 133 23944
spec 23929 0 23945
mp 23903 23946 3739
imp 860 467
all 23948
all 23949
s 12480
= 511 23951
imp 23952 95
all 23953
imp 23954 95
* 0 23951
+ 23956 133
= 20 23957
imp 23958 95
all 23959
imp 23960 95
imp 23961 95
imp 23955 23962
imp 23963 95
imp 23964 95
imp 23950 23965
imp 23966 95
imp 23967 95
imp 427 23968
imp 23969 95
imp 23970 95
all 23971
imp 23972 95
imp 23973 95
all 23974
imp 23975 95
+ 502 512
= 1232 23977
+ 0 473
= 12561 23979
= 133 473
imp 23980 23981
spec 12567 512 12568
spec 23982 502 23983
+ 428 133
= 23985 0
+ 428 473
= 0 23987
refl 23977
law 23989
subst 23988 23977 428 3739 23990
subst 23986 428 23977 23991 3739
mp 23978 23984 23992
subst 23976 118 512 23993 3739
mp 19080 23947 23994
subst 12026 133 0 23995 12575
subst 23892 0 133 23996 3739
subst 23841 8 409 23890 23997
subst 23742 20 549 23839 23998
intro 23999
mp 1309 3739 3739
intro 24001
intro 24002
mp 1311 3739 24003
intro 24004
dne 24005
mp 1309 24000 24006
intro 24007
mp 577 3739 3739
intro 24009
intro 24010
mp 1311 3739 24011
intro 24012
dne 24013
mp 577 24008 24014
intro 24015
mp 1312 3739 3739
intro 24017
intro 24018
mp 1314 3739 24019
intro 24020
dne 24021
mp 1312 24016 24022
intro 24023
mp 1307 3739 3739
intro 24025
intro 24026
mp 1314 3739 24027
intro 24028
dne 24029
mp 1307 24024 24030
intro 24031
mp 1315 3739 3739
intro 24033
intro 24034
mp 1317 3739 24035
intro 24036
dne 24037
mp 1315 24032 24038
intro 24039
mp 1270 3739 3739
intro 24041
intro 24042
mp 1317 3739 24043
intro 24044
dne 24045
mp 1270 24040 24046
intro 24047
mp 1318 3739 3739
intro 24049
intro 24050
mp 1320 3739 24051
intro 24052
dne 24053
mp 1318 24048 24054
intro 24055
mp 1233 3739 3739
intro 24057
intro 24058
mp 1320 3739 24059
intro 24060
dne 24061
mp 1233 24056 24062
intro 24063
mp 1321 24064 3739
mp 23740 3739 24065
intro 24066
gen 24067
mp 1323 3739 24068
intro 24069
dne 24070
mp 23738 3739 24071
intro 24072
gen 24073
mp 1326 3739 24074
intro 24075
dne 24076
mp 23736 3739 24077
intro 24078
gen 24079
mp 1329 3739 24080
intro 24081
dne 24082
mp 23735 3739 24083
intro 24084
gen 24085
mp 1332 23734 24086
intro 24087
dne 24088
intro 24089
intro 24090
intro 24091
intro 24092
intro 24093
gen 24094
gen 24095
gen 24096
gen 24097
gen 24098
gen 24099
gen 24100
mp 1573 23724 24101
intro 24102
= 511 2961
imp 24104 95
all 24105
imp 24106 95
+ 2966 133
= 20 24108
imp 24109 95
all 24110
imp 24111 95
imp 24112 95
imp 24107 24113
imp 24114 95
imp 24115 95
imp 19994 24116
imp 24117 95
imp 24118 95
imp 427 24119
imp 24120 95
imp 24121 95
all 24122
imp 24123 95
imp 24124 95
all 24125
imp 24126 95
imp 20005 110
imp 24127 24128
all 24129
all 24130
imp 1560 24131
all 24132
imp 1460 110
imp 1405 24134
all 24135
all 24136
ind 1560
spec 1462 8 3739
mp 1405 24139 3739
subst 2476 57 0 19986 24140
intro 24141
intro 24142
gen 24143
gen 24144
mp 24137 24138 24145
= 20 331
imp 24147 95
imp 577 24148
imp 24149 95
imp 24150 95
all 24151
imp 15555 467
all 24153
all 24154
= 548 15564
imp 24156 95
all 24157
imp 24158 95
+ 15569 118
= 20 24160
imp 24161 95
all 24162
imp 24163 95
imp 24164 95
imp 24159 24165
imp 24166 95
imp 24167 95
imp 24155 24168
imp 24169 95
imp 24170 95
imp 427 24171
imp 24172 95
imp 24173 95
all 24174
imp 24175 95
imp 24176 95
all 24177
imp 24178 95
= 8 912
imp 24180 95
imp 19109 24181
imp 24182 95
imp 24183 95
all 24184
imp 24185 95
imp 24179 24186
spec 1531 20 3739
spec 24187 8 24188
mp 24127 24189 3739
= 20 912
imp 24191 95
imp 19109 24192
imp 24193 95
imp 24194 95
all 24195
= 511 15564
imp 24197 95
all 24198
imp 24199 95
+ 15569 133
= 20 24201
imp 24202 95
all 24203
imp 24204 95
imp 24205 95
imp 24200 24206
imp 24207 95
imp 24208 95
imp 24155 24209
imp 24210 95
imp 24211 95
imp 427 24212
imp 24213 95
imp 24214 95
all 24215
imp 24216 95
imp 24217 95
all 24218
imp 24219 95
imp 7267 467
all 24221
all 24222
imp 7263 95
imp 24223 24224
imp 24225 95
imp 24226 95
imp 427 24227
imp 24228 95
imp 24229 95
all 24230
imp 24231 95
imp 24232 95
all 24233
imp 24234 95
= 8 20154
imp 24236 95
imp 19045 24237
imp 24238 95
imp 24239 95
all 24240
imp 24241 95
imp 24235 24242
spec 1531 118 3739
spec 24243 8 24244
mp 24220 24245 3739
= 21273 0
mp 24191 3739 3739
intro 24248
intro 24249
mp 24193 3739 24250
intro 24251
dne 24252
subst 2417 20 912 24253 12756
= 21273 20154
imp 19045 2476
imp 501 24256
imp 19457 110
imp 1938 24258
all 24259
spec 24260 8 3739
spec 24257 0 24261
= 118 909
imp 24263 95
imp 540 24264
mp 540 3739 3739
intro 24266
intro 24267
mp 24265 3739 24268
intro 24269
dne 24270
mp 540 24262 24271
mp 19109 3739 3739
intro 24273
intro 24274
mp 24193 3739 24275
intro 24276
dne 24277
mp 19109 24272 24278
refl 909
law 24280
subst 24255 8 0 24279 24281
subst 24247 912 20 24254 24282
mp 24263 3739 3739
intro 24284
intro 24285
mp 24265 3739 24286
intro 24287
dne 24288
subst 11635 909 20 24283 24289
mp 17677 3739 24290
intro 24291
gen 24292
mp 24196 24246 24293
intro 24294
dne 24295
mp 40 3739 24296
intro 24297
gen 24298
mp 24152 24190 24299
intro 24300
dne 24301
intro 24302
intro 24303
gen 24304
gen 24305
intro 24306
gen 24307
mp 24133 24146 24308
mp 1561 24103 24309
intro 24310
imp 24152 95
= 118 912
imp 24313 95
imp 19109 24314
imp 24315 95
imp 24316 95
all 24317
imp 24318 95
s 21273
= 10 24320
imp 24321 95
all 24322
imp 24323 95
* 0 24320
+ 24325 8
= 118 24326
imp 24327 95
all 24328
imp 24329 95
imp 24330 95
imp 24324 24331
imp 24332 95
imp 24333 95
all 24334
imp 15752 95
all 24336
imp 24337 95
all 24338
spec 701 8 3739
spec 24339 0 24340
spec 699 118 24341
= 133 20154
imp 24343 95
imp 19045 24344
imp 24345 95
imp 24346 95
all 24347
imp 24348 95
spec 24347 0 3739
= 133 420
imp 24351 95
all 24352
imp 24353 95
imp 24354 95
imp 418 24355
imp 24356 95
= 549 440
imp 24358 95
all 24359
imp 24360 95
imp 24361 95
imp 438 24362
imp 24363 95
= 549 459
imp 24365 95
all 24366
imp 24367 95
imp 24368 95
imp 457 24369
imp 24370 95
imp 24364 24371
imp 544 24372
all 24373
all 24374
= 175 552
imp 24376 95
all 24377
imp 24378 95
+ 557 20
= 133 24380
imp 24381 95
all 24382
imp 24383 95
imp 24384 95
imp 24379 24385
imp 24386 95
imp 24387 95
imp 24375 24388
imp 24389 95
imp 24390 95
imp 24357 24391
imp 24392 95
imp 24393 95
all 24394
imp 24395 95
spec 19107 20 3739
* 451 133
s 24398
= 450 24399
imp 24400 95
all 24401
imp 24402 95
* 0 24399
+ 24404 448
= 409 24405
imp 24406 95
all 24407
imp 24408 95
imp 24409 95
imp 24403 24410
imp 24411 95
imp 1085 24412
imp 1491 24413
all 24414
all 24415
imp 24416 24334
imp 24417 95
imp 24418 95
imp 3325 24419
imp 24420 95
spec 24394 8 3739
mp 3325 3739 3739
= 10 741
imp 24424 95
all 24425
imp 24426 95
+ 3349 8
= 549 24428
imp 24429 95
all 24430
imp 24431 95
imp 24432 95
imp 24427 24433
imp 24434 95
+ 23951 0
= 24436 3359
imp 24437 95
all 24438
imp 24439 95
+ 3364 12480
= 549 24441
imp 24442 95
all 24443
imp 24444 95
imp 24445 95
imp 24440 24446
imp 24447 95
imp 24435 24448
imp 17488 24449
* 451 549
s 24451
= 450 24452
imp 24453 95
all 24454
imp 24455 95
* 0 24452
+ 24457 448
= 512 24458
imp 24459 95
all 24460
imp 24461 95
imp 24462 95
imp 24456 24463
imp 24464 95
imp 875 24465
imp 7267 24466
all 24467
spec 24468 8 3739
spec 24450 0 24469
= 4040 513
imp 24471 95
all 24472
imp 24473 95
imp 8153 4027
imp 12239 24475
spec 16541 549 16542
spec 24476 550 24477
mp 1491 24478 3739
spec 108 549 3739
mp 24474 24479 24480
mp 2978 24470 24481
mp 1085 24482 3739
intro 24483
intro 24484
gen 24485
gen 24486
mp 24416 3739 24487
mp 24333 24488 3739
intro 24489
mp 24418 24423 24490
intro 24491
mp 24421 24422 24492
intro 24493
mp 24396 24397 24494
intro 24495
mp 19109 3739 24496
+ 1496 0
* 1761 20
s 24499
= 24498 24500
imp 24501 95
all 24502
imp 24503 95
* 0 24500
+ 24505 1495
= 118 24506
imp 24507 95
all 24508
imp 24509 95
imp 24510 95
imp 24504 24511
imp 24512 95
= 511 24500
imp 24514 95
all 24515
imp 24516 95
+ 24505 133
= 118 24518
imp 24519 95
all 24520
imp 24521 95
imp 24522 95
imp 24517 24523
imp 24524 95
* 15562 118
s 24526
= 472 24527
imp 24528 95
all 24529
imp 24530 95
* 0 24527
+ 24532 409
= 133 24533
imp 24534 95
all 24535
imp 24536 95
imp 24537 95
imp 24531 24538
imp 24539 95
= 10 24527
imp 24541 95
all 24542
imp 24543 95
+ 24532 8
= 133 24545
imp 24546 95
all 24547
imp 24548 95
imp 24549 95
imp 24544 24550
imp 24551 95
imp 24552 11635
imp 24540 24553
* 7248 133
s 24555
= 175 24556
imp 24557 95
all 24558
imp 24559 95
* 0 24556
+ 24561 20
= 409 24562
imp 24563 95
all 24564
imp 24565 95
imp 24566 95
imp 24560 24567
imp 24568 95
= 10 24556
imp 24570 95
all 24571
imp 24572 95
+ 24561 8
= 409 24574
imp 24575 95
all 24576
imp 24577 95
imp 24578 95
imp 24573 24579
imp 24580 95
imp 24581 110
imp 24569 24582
all 24583
imp 24435 110
imp 3357 24585
all 24586
all 24587
= 512 815
imp 24589 95
all 24590
imp 24591 95
imp 24592 95
imp 813 24593
imp 24594 95
= 512 958
imp 24596 95
all 24597
imp 24598 95
imp 24599 95
imp 957 24600
imp 24601 95
imp 24602 110
imp 24595 24603
all 24604
all 24605
all 24606
spec 971 20 3739
spec 24607 8 24608
spec 24588 510 24609
spec 24584 118 24610
spec 24554 912 24611
mp 24525 24612 3739
= 472 471
imp 24614 95
all 24615
imp 24616 95
= 5331 550
imp 24618 95
all 24619
imp 24620 95
s 21276
= 10 24622
imp 24623 95
all 24624
imp 24625 95
* 0 24622
+ 24627 8
= 133 24628
imp 24629 95
all 24630
imp 24631 95
imp 24632 95
imp 24626 24633
imp 24634 95
+ 552 0
= 24636 24527
imp 24637 95
all 24638
imp 24639 95
+ 24532 551
= 133 24641
imp 24642 95
all 24643
imp 24644 95
imp 24645 95
imp 24640 24646
imp 24647 95
imp 24635 24648
imp 24621 24649
imp 2978 24413
all 24651
spec 24652 133 3739
spec 24650 0 24653
spec 98 510 3739
mp 24617 24654 24655
mp 24333 24656 3739
mp 24513 24613 24657
mp 24313 24497 24658
intro 24659
mp 24316 24350 24660
intro 24661
mp 24349 3739 24662
intro 24663
gen 24664
mp 24335 24342 24665
intro 24666
dne 24667
intro 24668
mp 1475 3739 3739
intro 24670
intro 24671
mp 1477 3739 24672
intro 24673
dne 24674
mp 1475 24669 24675
intro 24676
mp 1117 3739 3739
intro 24678
intro 24679
mp 1477 3739 24680
intro 24681
dne 24682
mp 1117 24677 24683
intro 24684
mp 1478 3739 3739
intro 24686
intro 24687
mp 1480 3739 24688
intro 24689
dne 24690
mp 1478 24685 24691
intro 24692
mp 1480 3739 11279
intro 24694
dne 24695
mp 427 24693 24696
intro 24697
mp 1481 24698 3739
mp 24319 3739 24699
intro 24700
gen 24701
mp 1483 3739 24702
intro 24703
dne 24704
mp 24312 3739 24705
intro 24706
gen 24707
mp 1486 3739 24708
intro 24709
dne 24710
intro 24711
gen 24712
gen 24713
mp 1532 24311 24714
intro 24715
= 8 57
= 20 57
= 511 3312
imp 24719 95
all 24720
imp 24721 95
+ 3317 133
= 118 24723
imp 24724 95
all 24725
imp 24726 95
imp 24727 95
imp 24722 24728
imp 24729 95
imp 15813 12187
imp 24730 24731
= 175 10772
imp 24733 95
all 24734
imp 24735 95
+ 10777 20
= 133 24737
imp 24738 95
all 24739
imp 24740 95
imp 24741 95
imp 24736 24742
imp 24743 95
= 10 10772
imp 24745 95
all 24746
imp 24747 95
+ 10777 8
= 133 24749
imp 24750 95
all 24751
imp 24752 95
imp 24753 95
imp 24748 24754
imp 24755 95
imp 24756 110
imp 24744 24757
all 24758
= 549 958
imp 24760 95
all 24761
imp 24762 95
imp 24763 95
imp 957 24764
imp 24765 95
imp 24766 110
imp 10856 24767
all 24768
all 24769
all 24770
spec 971 8 3739
spec 24771 0 24772
spec 969 1 24773
spec 24759 20 24774
spec 24732 57 24775
mp 1448 24776 3739
mp 427 24777 3739
intro 24778
mp 1448 3739 3739
intro 24780
intro 24781
mp 1450 3739 24782
intro 24783
dne 24784
mp 1448 24779 24785
intro 24786
mp 617 3739 3739
intro 24788
intro 24789
mp 1450 3739 24790
intro 24791
dne 24792
mp 617 24787 24793
intro 24794
mp 1451 3739 3739
intro 24796
intro 24797
mp 1453 3739 24798
intro 24799
dne 24800
mp 1451 24795 24801
intro 24802
mp 1453 3739 11279
intro 24804
dne 24805
mp 427 24803 24806
intro 24807
mp 1454 24808 3739
mp 24718 3739 24809
intro 24810
gen 24811
mp 1456 3739 24812
intro 24813
dne 24814
mp 24717 3739 24815
intro 24816
gen 24817
mp 1459 3739 24818
intro 24819
dne 24820
intro 24821
gen 24822
mp 1463 24716 24823
intro 24824
imp 614 1354
= 1356 409
imp 501 1414
imp 24828 95
imp 24829 95
imp 24827 24830
imp 24831 95
imp 24832 95
all 24833
imp 24834 95
imp 24835 95
all 24836
imp 24837 95
imp 24838 95
all 24839
imp 24840 95
imp 24841 95
all 24842
imp 24843 95
imp 16528 24844
imp 24845 95
imp 24826 24846
imp 24847 95
* 61 57
= 24849 0
+ 1 8
= 24851 8
= 13207 20
= 24849 8
imp 16532 1354
= 1356 549
imp 1193 1414
imp 24857 95
imp 24858 95
imp 24856 24859
imp 24860 95
imp 24861 95
all 24862
imp 24863 95
imp 24864 95
all 24865
imp 24866 95
imp 24867 95
all 24868
imp 24869 95
imp 24870 95
all 24871
imp 24872 95
imp 12113 24873
imp 24874 95
imp 24855 24875
imp 24876 95
imp 24854 24877
imp 1521 24878
imp 629 24879
imp 1556 24880
imp 24853 24881
= 1356 118
= 511 1
imp 24884 95
all 24885
imp 24886 95
imp 24887 1354
= 5 133
imp 24889 95
all 24890
imp 24891 95
= 1356 512
imp 1914 1414
imp 24894 95
imp 24895 95
imp 24893 24896
imp 24897 95
imp 24898 95
all 24899
imp 24900 95
imp 24901 95
all 24902
imp 24903 95
imp 24904 95
all 24905
imp 24906 95
imp 24907 95
all 24908
imp 24909 95
imp 24892 24910
imp 24911 95
imp 24888 24912
imp 24913 95
imp 1407 24914
imp 577 24915
imp 1405 24916
imp 18806 24917
imp 24883 24918
all 24919
+ 1 133
= 24921 133
= 472 1
imp 24923 95
all 24924
imp 24925 95
imp 24926 1354
= 5 409
imp 24928 95
all 24929
imp 24930 95
= 1356 473
imp 1621 1414
imp 24933 95
imp 24934 95
imp 24932 24935
imp 24936 95
imp 24937 95
all 24938
imp 24939 95
imp 24940 95
all 24941
imp 24942 95
imp 24943 95
all 24944
imp 24945 95
imp 24946 95
all 24947
imp 24948 95
imp 24931 24949
imp 24950 95
imp 24927 24951
imp 24952 95
imp 1407 24953
imp 19109 24954
imp 1405 24955
imp 1381 24956
imp 24922 24957
all 24958
all 24959
= 5331 1
imp 24961 95
all 24962
imp 24963 95
imp 24964 1354
= 5 549
imp 24966 95
all 24967
imp 24968 95
= 1356 502
imp 16932 1414
imp 24971 95
imp 24972 95
imp 24970 24973
imp 24974 95
imp 24975 95
all 24976
imp 24977 95
imp 24978 95
all 24979
imp 24980 95
imp 24981 95
all 24982
imp 24983 95
imp 24984 95
all 24985
imp 24986 95
imp 24969 24987
imp 24988 95
imp 24965 24989
imp 24990 95
imp 1407 24991
imp 577 24992
imp 1405 24993
imp 501 24994
imp 24827 24995
all 24996
all 24997
all 24998
= 1220 1
imp 25000 95
all 25001
imp 25002 95
imp 25003 1225
= 5 512
imp 25005 95
all 25006
imp 25007 95
= 1356 428
imp 1405 1313
imp 25010 95
imp 25011 95
imp 1270 25012
imp 25013 95
imp 25014 95
imp 25009 25015
imp 25016 95
imp 25017 95
all 25018
imp 25019 95
imp 25020 95
all 25021
imp 25022 95
imp 25023 95
all 25024
imp 25025 95
imp 25026 95
all 25027
imp 25028 95
imp 25008 25029
imp 25030 95
imp 25004 25031
imp 25032 95
imp 1219 25033
imp 577 25034
imp 1405 25035
imp 1193 25036
imp 24856 25037
all 25038
all 25039
all 25040
all 25041
spec 19004 1 19005
spec 25042 57 25043
spec 24999 8 25044
spec 24960 0 25045
spec 24920 57 25046
spec 24882 0 25047
spec 6 8 3739
mp 24852 25048 25049
mp 1110 25050 3739
mp 629 25051 3739
mp 1110 25052 3739
* 413 57
= 25054 0
= 25054 58
refl 24849
law 25057
subst 25056 61 0 14759 25058
subst 25055 58 0 19019 25059
mp 24850 25053 25060
mp 24848 3739 25061
intro 25062
gen 25063
mp 1153 18740 25064
intro 25065
dne 25066
gen 25067
mp 1436 24825 25068
intro 25069
spec 187 549 3739
imp 8143 5231
imp 18007 25072
= 3198 20
imp 25074 95
all 25075
imp 25076 95
imp 114 5250
imp 25077 25078
all 25079
spec 131 550 3739
spec 25080 409 25081
spec 25073 549 25082
mp 1224 25083 3739
mp 1231 25084 23733
mp 18928 25071 25085
intro 25086
dne 25087
intro 25088
mp 1226 3739 25089
+ 473 549
= 25091 502
imp 19457 4108
imp 25093 95
imp 25094 95
imp 17006 25095
imp 25096 95
imp 25097 95
imp 16932 25098
imp 25099 95
imp 25100 95
imp 25092 25101
imp 25102 95
imp 25103 95
all 25104
imp 25105 95
imp 25106 95
all 25107
imp 25108 95
imp 25109 95
all 25110
imp 25111 95
spec 1331 118 3739
+ 512 409
= 25114 473
= 1220 1596
imp 25116 95
all 25117
imp 25118 95
+ 1601 512
= 20 25120
imp 25121 95
all 25122
imp 25123 95
imp 25124 95
imp 25119 25125
imp 25126 95
imp 25127 95
imp 1593 25128
imp 25129 95
imp 25130 95
imp 427 25131
imp 25132 95
imp 25133 95
all 25134
imp 25135 95
imp 25136 95
all 25137
imp 25138 95
imp 21539 95
imp 19045 25140
imp 25141 95
imp 25142 95
imp 1656 25143
imp 25144 95
imp 25145 95
imp 25139 25146
imp 25147 95
imp 25148 95
imp 25115 25149
imp 25150 95
imp 25151 95
all 25152
imp 25153 95
imp 25154 95
all 25155
imp 25156 95
spec 25110 20 3739
= 11877 512
= 5331 1631
imp 25160 95
all 25161
imp 25162 95
+ 1636 549
= 20 25164
imp 25165 95
all 25166
imp 25167 95
imp 25168 95
imp 25163 25169
imp 25170 95
imp 25171 95
imp 1628 25172
imp 25173 95
imp 25174 95
imp 427 25175
imp 25176 95
imp 25177 95
all 25178
imp 25179 95
imp 25180 95
all 25181
imp 25182 95
imp 21531 95
imp 19109 25184
imp 25185 95
imp 25186 95
imp 1193 25187
imp 25188 95
imp 25189 95
imp 25183 25190
imp 25191 95
imp 25192 95
imp 25159 25193
imp 25194 95
imp 25195 95
all 25196
imp 25197 95
spec 25155 8 3739
spec 25196 0 3739
mp 1157 3739 3739
mp 1193 3739 3739
mp 1217 3739 3739
mp 1219 24009 3739
intro 25204
mp 1735 25203 25205
intro 25206
mp 1852 25202 25207
intro 25208
mp 1855 25201 25209
intro 25210
mp 1858 25200 25211
intro 25212
mp 25198 25199 25213
intro 25214
mp 25157 25158 25215
intro 25216
mp 25112 25113 25217
intro 25218
intro 25219
mp 1334 25090 25220
intro 25221
intro 25222
intro 25223
intro 25224
intro 25225
intro 25226
gen 25227
gen 25228
gen 25229
gen 25230
gen 25231
gen 25232
gen 25233
mp 1349 25070 25234
intro 25235
imp 1487 95
all 25237
imp 25238 95
imp 1154 25239
all 25240
imp 1460 95
all 25242
imp 25243 95
ind 1154
spec 25242 57 3739
mp 629 25246 3739
intro 25247
mp 25244 25245 25248
imp 20005 95
all 25250
imp 25251 95
spec 25250 64 3739
* 471 118
s 25254
+ 25255 0
= 25256 2961
imp 25257 95
all 25258
imp 25259 95
+ 2966 25254
= 20 25261
imp 25262 95
all 25263
imp 25264 95
imp 25265 95
imp 25260 25266
imp 25267 95
imp 25268 95
imp 19994 25269
imp 25270 95
imp 25271 95
imp 427 25272
imp 25273 95
imp 25274 95
all 25275
imp 25276 95
imp 25277 95
all 25278
imp 25279 95
imp 1521 25280
spec 1150 8 3739
spec 25281 0 25282
mp 1110 25283 3739
mp 1148 25253 25284
intro 25285
mp 25252 3739 25286
intro 25287
gen 25288
mp 1153 3739 25289
intro 25290
dne 25291
intro 25292
gen 25293
mp 25241 25249 25294
mp 1155 25236 25295
intro 25296
* 471 133
s 25298
+ 25299 0
= 25300 2961
imp 25301 95
all 25302
imp 25303 95
+ 2966 25298
= 20 25305
imp 25306 95
all 25307
imp 25308 95
imp 25309 95
imp 25304 25310
imp 25311 95
imp 25312 95
imp 19994 25313
imp 25314 95
imp 25315 95
imp 427 25316
imp 25317 95
imp 25318 95
all 25319
imp 25320 95
imp 25321 95
all 25322
imp 25323 95
* 550 409
s 25325
+ 25326 0
= 25327 15564
imp 25328 95
all 25329
imp 25330 95
+ 15569 25325
= 20 25332
imp 25333 95
all 25334
imp 25335 95
imp 25336 95
imp 25331 25337
imp 25338 95
imp 25339 95
imp 24155 25340
imp 25341 95
imp 25342 95
imp 427 25343
imp 25344 95
imp 25345 95
all 25346
imp 25347 95
imp 25348 95
all 25349
imp 25350 95
imp 25339 15607
imp 25352 95
imp 25353 95
all 25354
imp 25355 95
imp 25356 95
all 25357
* 292 20
spec 15627 25359 15653
* 513 549
s 25361
+ 25362 0
= 25363 7250
imp 25364 95
all 25365
imp 25366 95
+ 7255 25361
= 20 25368
imp 25369 95
all 25370
imp 25371 95
imp 25372 95
imp 25367 25373
imp 25374 95
imp 25375 95
imp 24223 25376
imp 25377 95
imp 25378 95
imp 427 25379
imp 25380 95
imp 25381 95
all 25382
imp 25383 95
imp 25384 95
all 25385
imp 25386 95
* 474 512
s 25388
+ 25389 0
= 25390 15713
imp 25391 95
all 25392
imp 25393 95
+ 15718 25388
= 20 25395
imp 25396 95
all 25397
imp 25398 95
imp 25399 95
imp 25394 25400
imp 25401 95
imp 25402 95
imp 17583 25403
imp 25404 95
imp 25405 95
imp 427 25406
imp 25407 95
imp 25408 95
all 25409
imp 25410 95
imp 25411 95
all 25412
imp 25413 95
= 409 459
imp 25415 95
all 25416
imp 25417 95
imp 25418 95
imp 457 25419
imp 25420 95
imp 15752 25421
imp 7267 25422
all 25423
all 25424
= 118 25368
imp 25426 95
all 25427
imp 25428 95
imp 25429 95
imp 25367 25430
imp 25431 95
imp 25432 95
imp 25425 25433
imp 25434 95
imp 25435 95
imp 15745 25436
imp 25437 95
imp 25438 95
all 25439
imp 25440 95
spec 25412 8 3739
spec 25439 0 3739
= 450 15825
imp 25444 95
all 25445
imp 25446 95
+ 15830 448
= 549 25448
imp 25449 95
all 25450
imp 25451 95
imp 25452 95
imp 25447 25453
imp 25454 95
spec 15849 64 15854
mp 15843 25456 15863
= 24436 10817
imp 25458 95
all 25459
imp 25460 95
+ 10822 12480
= 512 25462
imp 25463 95
all 25464
imp 25465 95
imp 25466 95
imp 25461 25467
imp 25468 95
imp 15876 25469
imp 12264 25470
= 450 15892
imp 25472 95
all 25473
imp 25474 95
+ 15897 448
= 473 25476
imp 25477 95
all 25478
imp 25479 95
imp 25480 95
imp 25475 25481
imp 25482 95
imp 1038 25483
imp 432 25484
all 25485
spec 25486 8 3739
spec 25471 0 25487
mp 544 25488 3739
mp 15602 25489 16040
mp 25455 25457 25490
intro 25491
mp 544 25492 16061
mp 466 3739 25493
intro 25494
* 9 20
s 25496
+ 25497 0
= 25498 16070
imp 25499 95
all 25500
imp 25501 95
+ 16075 25496
= 409 25503
imp 25504 95
all 25505
imp 25506 95
imp 25507 95
imp 25502 25508
imp 25509 95
+ 1168 0
= 25511 16086
imp 25512 95
all 25513
imp 25514 95
+ 16091 1167
= 409 25516
imp 25517 95
all 25518
imp 25519 95
imp 25520 95
imp 25515 25521
imp 25522 95
subst 25523 549 0 16274 3739
subst 25510 512 8 16084 25524
mp 466 3739 25525
intro 25526
mp 15823 25495 25527
intro 25528
dne 25529
intro 25530
intro 25531
gen 25532
gen 25533
mp 24155 3739 25534
mp 25339 25535 3739
intro 25536
mp 25342 15821 25537
intro 25538
mp 25345 25443 25539
intro 25540
mp 25441 25442 25541
intro 25542
intro 25543
mp 25352 3739 16298
intro 25545
dne 25546
mp 15606 25544 25547
intro 25548
mp 25339 3739 3739
intro 25550
intro 25551
mp 25352 3739 25552
intro 25553
dne 25554
mp 25339 25549 25555
intro 25556
mp 25353 25557 3739
mp 25414 3739 25558
intro 25559
gen 25560
mp 25355 3739 25561
intro 25562
dne 25563
mp 25387 3739 25564
intro 25565
gen 25566
mp 25358 25360 25567
intro 25568
dne 25569
intro 25570
mp 1100 3739 16328
intro 25572
dne 25573
mp 1019 25571 25574
intro 25575
mp 1098 3739 3739
intro 25577
intro 25578
mp 1100 3739 25579
intro 25580
dne 25581
mp 1098 25576 25582
intro 25583
mp 1101 3739 3739
intro 25585
intro 25586
mp 1103 3739 25587
intro 25588
dne 25589
mp 1101 25584 25590
intro 25591
mp 1103 3739 11279
intro 25593
dne 25594
mp 427 25592 25595
intro 25596
mp 1104 25597 3739
mp 25351 3739 25598
intro 25599
gen 25600
mp 1106 3739 25601
intro 25602
dne 25603
mp 25324 3739 25604
intro 25605
gen 25606
mp 1109 3739 25607
intro 25608
dne 25609
intro 25610
gen 25611
gen 25612
mp 1151 25297 25613
intro 25614
= 10 3429
imp 25616 95
all 25617
imp 25618 95
+ 3434 8
= 473 25620
imp 25621 95
all 25622
imp 25623 95
imp 25624 95
imp 25619 25625
imp 25626 95
imp 25627 95
all 25628
imp 1070 95
all 25630
imp 25631 95
= 428 440
imp 25633 95
all 25634
imp 25635 95
imp 25636 95
imp 438 25637
imp 25638 95
imp 25639 95
all 25640
imp 25641 95
all 25642
spec 701 549 3739
spec 25643 409 25644
spec 25632 8 25645
* 510 473
s 25647
= 10 25648
imp 25649 95
all 25650
imp 25651 95
* 0 25648
+ 25653 8
= 502 25654
imp 25655 95
all 25656
imp 25657 95
imp 25658 95
imp 25652 25659
imp 25660 95
* 510 549
s 25662
= 175 25663
imp 25664 95
all 25665
imp 25666 95
* 0 25663
+ 25668 20
= 512 25669
imp 25670 95
all 25671
imp 25672 95
imp 25673 95
imp 25667 25674
imp 25675 95
= 10 25663
imp 25677 95
all 25678
imp 25679 95
+ 25668 8
= 512 25681
imp 25682 95
all 25683
imp 25684 95
imp 25685 95
imp 25680 25686
imp 25687 95
imp 25688 110
imp 25676 25689
* 471 512
s 25691
= 175 25692
imp 25693 95
all 25694
imp 25695 95
* 0 25692
+ 25697 20
= 473 25698
imp 25699 95
all 25700
imp 25701 95
imp 25702 95
imp 25696 25703
imp 25704 95
= 10 25692
imp 25706 95
all 25707
imp 25708 95
+ 25697 8
= 473 25710
imp 25711 95
all 25712
imp 25713 95
imp 25714 95
imp 25709 25715
imp 25716 95
imp 25717 110
imp 25705 25718
all 25719
* 292 473
s 25721
= 175 25722
imp 25723 95
all 25724
imp 25725 95
* 0 25722
+ 25727 20
= 502 25728
imp 25729 95
all 25730
imp 25731 95
imp 25732 95
imp 25726 25733
imp 25734 95
= 10 25722
imp 25736 95
all 25737
imp 25738 95
+ 25727 8
= 502 25740
imp 25741 95
all 25742
imp 25743 95
imp 25744 95
imp 25739 25745
imp 25746 95
imp 25747 110
imp 25735 25748
all 25749
all 25750
= 428 815
imp 25752 95
all 25753
imp 25754 95
imp 25755 95
imp 813 25756
imp 25757 95
= 428 958
imp 25759 95
all 25760
imp 25761 95
imp 25762 95
imp 957 25763
imp 25764 95
imp 25765 110
imp 25758 25766
all 25767
all 25768
all 25769
spec 971 409 3739
spec 25770 133 25771
spec 25751 20 25772
spec 25720 0 25773
spec 25690 8 25774
imp 25661 25688
imp 1695 25776
imp 1023 15923
all 25778
spec 25779 20 3739
spec 25777 0 25780
mp 2029 25781 3739
mp 25627 25782 3739
mp 24435 25775 25783
mp 3357 25784 3739
subst 25661 0 8 25785 3739
mp 3442 3739 25786
intro 25787
gen 25788
mp 25629 25646 25789
intro 25790
dne 25791
intro 25792
intro 25793
intro 25794
gen 25795
gen 25796
gen 25797
gen 25798
gen 25799
gen 25800
gen 25801
mp 1095 25615 25802
intro 25803
imp 725 668
imp 319 25805
all 25806
+ 409 20
+ 25808 0
= 25809 8
imp 25810 95
all 25811
imp 25812 95
imp 25813 95
imp 25807 25814
imp 25815 95
imp 25816 95
imp 319 25817
imp 25818 95
imp 25819 95
all 25820
+ 1889 0
= 25822 8
imp 25823 95
all 25824
imp 25825 95
imp 25826 95
imp 671 25827
imp 25828 95
imp 25829 95
imp 319 25830
imp 25831 95
imp 25832 95
all 25833
imp 25834 95
spec 681 119 3739
spec 25835 8 25836
imp 1070 447
imp 1491 25838
all 25839
all 25840
imp 25841 95
imp 1544 25842
imp 25843 95
imp 25844 95
all 25845
imp 25846 95
imp 25847 95
all 25848
imp 25849 95
imp 1038 991
imp 1023 25851
all 25852
all 25853
imp 25854 95
all 25855
imp 17689 668
imp 319 25857
all 25858
imp 1070 991
imp 1491 25860
all 25861
all 25862
imp 25863 95
all 25864
imp 25865 95
imp 12450 25866
imp 25859 25867
imp 319 25868
imp 8781 991
imp 860 25870
all 25871
all 25872
imp 25873 95
all 25874
imp 25875 95
imp 8143 25876
imp 671 25877
imp 319 25878
all 25879
= 1158 868
imp 25881 95
all 25882
imp 25883 95
imp 25884 95
imp 866 25885
imp 25886 95
imp 25887 991
imp 860 25888
all 25889
all 25890
imp 25891 95
all 25892
imp 25893 95
imp 8153 25894
imp 671 25895
imp 319 25896
all 25897
all 25898
spec 1004 133 3739
spec 25899 118 25900
spec 25880 20 25901
spec 25869 0 25902
mp 319 25903 3739
mp 25807 25904 3739
= 2557 25808
imp 25906 95
all 25907
imp 25908 95
= 1227 1889
imp 25910 95
all 25911
imp 25912 95
imp 25826 12450
imp 25913 25914
= 4040 20
imp 25916 95
all 25917
imp 25918 95
imp 114 8143
imp 25919 25920
all 25921
spec 131 133 3739
spec 25922 11712 25923
spec 25915 0 25924
= 11712 11712
spec 25907 8 3739
refl 11712
law 25928
mp 25926 25927 25929
intro 25930
mp 25909 25925 25931
mp 25813 25932 3739
mp 5114 25905 25933
imp 8781 447
imp 544 25935
all 25936
all 25937
imp 25938 95
imp 18794 25939
imp 25940 95
imp 25941 95
all 25942
imp 25943 95
imp 25944 95
all 25945
imp 25946 95
= 511 25255
imp 25948 95
all 25949
imp 25950 95
* 0 25255
+ 25952 133
= 8 25953
imp 25954 95
all 25955
imp 25956 95
imp 25957 95
imp 25951 25958
imp 25959 95
= 133 15595
imp 25961 95
all 25962
imp 25963 95
imp 25964 95
imp 15593 25965
imp 25966 95
= 118 15595
imp 25968 95
all 25969
imp 25970 95
imp 25971 95
imp 15593 25972
imp 25973 95
imp 25967 25974
imp 1491 25975
all 25976
all 25977
imp 25978 95
imp 25960 25979
imp 25980 95
imp 25981 95
all 25982
imp 17689 773
imp 319 25984
all 25985
imp 12454 846
imp 319 25987
all 25988
* 550 133
s 25990
= 175 25991
imp 25992 95
all 25993
imp 25994 95
* 0 25991
+ 25996 20
= 8 25997
imp 25998 95
all 25999
imp 26000 95
imp 26001 95
imp 25995 26002
imp 26003 95
= 409 868
imp 26005 95
all 26006
imp 26007 95
imp 26008 95
imp 866 26009
imp 26010 95
imp 26011 882
imp 544 26012
all 26013
all 26014
imp 26015 95
imp 26004 26016
imp 26017 95
imp 26018 95
all 26019
imp 26020 95
imp 664 26021
imp 25989 26022
imp 369 26023
imp 664 729
imp 319 26025
all 26026
= 8 3350
imp 26028 95
all 26029
imp 26030 95
imp 26031 95
imp 3348 26032
imp 26033 95
= 549 1031
imp 26035 95
all 26036
imp 26037 95
imp 26038 95
imp 1029 26039
imp 26040 95
= 118 1031
imp 26042 95
all 26043
imp 26044 95
imp 26045 95
imp 1029 26046
imp 26047 95
imp 26041 26048
imp 860 26049
all 26050
all 26051
imp 26052 95
imp 26034 26053
imp 26054 95
imp 26055 95
all 26056
imp 26057 95
imp 725 26058
imp 26027 26059
imp 721 26060
all 26061
spec 898 0 3739
spec 897 8 26063
spec 26062 118 26064
spec 26024 20 26065
mp 396 26066 3739
mp 25986 26067 3739
= 25822 20
imp 26069 95
all 26070
imp 26071 95
= 119 1889
imp 26073 95
all 26074
imp 26075 95
= 134 17845
imp 26077 95
all 26078
imp 26079 95
+ 17845 0
= 26081 8
imp 26082 95
all 26083
imp 26084 95
imp 26085 976
imp 26080 26086
= 2557 20
imp 26088 95
all 26089
imp 26090 95
imp 114 5114
imp 26091 26092
all 26093
spec 131 20 3739
spec 26094 25808 26095
spec 26087 8 26096
+ 20 409
= 26098 25808
spec 26074 409 3739
spec 11750 409 11751
mp 26099 26100 26101
intro 26102
mp 26076 26097 26103
mp 26072 26104 3739
mp 123 26068 26105
= 5331 515
imp 26107 95
all 26108
imp 26109 95
+ 520 549
= 20 26111
imp 26112 95
all 26113
imp 26114 95
imp 26115 95
imp 26110 26116
imp 26117 95
imp 9072 447
imp 506 26119
all 26120
all 26121
imp 26122 95
imp 26118 26123
imp 26124 95
imp 26125 95
all 26126
imp 26127 95
imp 26128 95
all 26129
imp 26130 95
spec 26129 0 3739
imp 1070 25974
imp 1491 26133
all 26134
all 26135
imp 26136 95
imp 25960 26137
imp 26138 95
spec 25942 20 3739
mp 25960 3739 3739
= 409 15869
imp 26142 95
all 26143
imp 26144 95
imp 26145 95
imp 15868 26146
imp 26147 95
= 133 15869
imp 26149 95
all 26150
imp 26151 95
imp 26152 95
imp 15868 26153
imp 26154 95
imp 26148 26155
imp 12239 26156
= 409 1031
imp 26158 95
all 26159
imp 26160 95
imp 26161 95
imp 1029 26162
imp 26163 95
imp 26041 26164
imp 506 26165
all 26166
spec 26167 8 3739
spec 26157 0 26168
mp 1491 26169 3739
* 292 502
s 26171
= 10 26172
imp 26173 95
all 26174
imp 26175 95
* 0 26172
+ 26177 8
= 428 26178
imp 26179 95
all 26180
imp 26181 95
imp 26182 95
imp 26176 26183
imp 26184 95
imp 26185 26148
imp 12239 26186
imp 9072 26041
imp 506 26188
all 26189
spec 26190 8 3739
spec 26187 0 26191
mp 1491 26192 3739
mp 1070 26193 3739
mp 25967 26170 26194
intro 26195
intro 26196
gen 26197
gen 26198
mp 26136 26141 26199
intro 26200
mp 26139 26140 26201
intro 26202
mp 25944 26132 26203
intro 26204
intro 26205
mp 25978 3739 3739
intro 26207
intro 26208
mp 25980 3739 26209
intro 26210
dne 26211
mp 25978 26206 26212
intro 26213
intro 26141
intro 26215
mp 25980 3739 26216
intro 26217
dne 26218
mp 25960 26214 26219
intro 26220
mp 25981 26221 3739
mp 26131 3739 26222
intro 26223
gen 26224
mp 25983 26106 26225
intro 26226
dne 26227
mp 25947 3739 26228
intro 26229
gen 26230
mp 25856 25934 26231
intro 26232
dne 26233
intro 26234
mp 25813 3739 3739
intro 26236
intro 26237
mp 25815 3739 26238
intro 26239
dne 26240
mp 25813 26235 26241
intro 26242
mp 25807 3739 3739
intro 26244
intro 26245
mp 25815 3739 26246
intro 26247
dne 26248
mp 25807 26243 26249
intro 26250
mp 25816 3739 3739
intro 26252
intro 26253
mp 25818 3739 26254
intro 26255
dne 26256
mp 25816 26251 26257
intro 26258
mp 319 3739 3739
intro 26260
intro 26261
mp 25818 3739 26262
intro 26263
dne 26264
mp 319 26259 26265
intro 26266
mp 25819 26267 3739
mp 25850 3739 26268
intro 26269
gen 26270
mp 25821 25837 26271
intro 26272
dne 26273
gen 26274
gen 26275
gen 26276
gen 26277
mp 1055 25804 26278
intro 26279
imp 1038 25974
imp 11711 26281
all 26282
all 26283
imp 26284 95
all 26285
imp 26286 95
imp 664 26287
all 26288
spec 26288 8 3739
spec 98 8 3739
mp 18745 26290 26291
intro 26292
= 175 510
imp 26294 95
all 26295
imp 26296 95
imp 26297 26281
all 26298
all 26299
imp 26300 95
all 26301
imp 26302 95
imp 348 26303
imp 26288 26304
all 26305
imp 614 992
all 26307
all 26308
imp 26309 95
all 26310
imp 26311 95
imp 16528 26312
ind 26288
= 1 440
imp 26315 95
all 26316
imp 26317 95
imp 26318 95
imp 438 26319
imp 26320 95
imp 15602 26321
imp 614 26322
all 26323
all 26324
spec 26310 1 3739
mp 26325 26326 16554
intro 26327
intro 26328
mp 26313 26314 26329
mp 664 3739 3739
= 175 471
imp 26332 95
all 26333
imp 26334 95
imp 1070 882
imp 26335 26336
all 26337
all 26338
imp 26339 95
all 26340
imp 26341 95
imp 15876 95
all 26343
imp 1038 95
all 26345
imp 26346 95
= 502 440
imp 26348 95
all 26349
imp 26350 95
imp 26351 95
imp 438 26352
imp 26353 95
imp 26354 95
all 26355
imp 26356 95
all 26357
spec 701 409 3739
spec 26358 133 26359
spec 26347 8 26360
imp 8781 26048
imp 1114 26362
all 26363
all 26364
imp 26365 95
all 26366
imp 26367 95
* 510 409
s 26369
= 175 26370
imp 26371 95
all 26372
imp 26373 95
* 0 26370
+ 26375 20
= 8 26376
imp 26377 95
all 26378
imp 26379 95
imp 26380 95
imp 26374 26381
imp 26382 95
imp 26164 26048
imp 1023 26384
all 26385
all 26386
imp 26387 95
imp 26383 26388
imp 26389 95
imp 26390 95
all 26391
= 65 549
imp 26393 95
all 26394
imp 26395 95
imp 17689 26396
imp 319 26397
all 26398
* 471 549
s 26400
= 175 26401
imp 26402 95
all 26403
imp 26404 95
* 0 26401
+ 26406 20
= 8 26407
imp 26408 95
all 26409
imp 26410 95
imp 26411 95
imp 26405 26412
imp 26413 95
= 549 1063
imp 26415 95
all 26416
imp 26417 95
imp 26418 95
imp 1061 26419
imp 26420 95
= 118 1063
imp 26422 95
all 26423
imp 26424 95
imp 26425 95
imp 1061 26426
imp 26427 95
imp 26421 26428
imp 1491 26429
all 26430
all 26431
imp 26432 95
imp 26414 26433
imp 26434 95
imp 26435 95
all 26436
imp 26437 95
imp 17689 26438
imp 26399 26439
imp 12010 26440
= 254 549
imp 26442 95
all 26443
imp 26444 95
= 65 512
imp 26446 95
all 26447
imp 26448 95
imp 664 26449
imp 319 26450
all 26451
= 8 3435
imp 26453 95
all 26454
imp 26455 95
imp 26456 95
imp 3433 26457
imp 26458 95
= 512 8774
imp 26460 95
all 26461
imp 26462 95
imp 26463 95
imp 8772 26464
imp 26465 95
= 118 8774
imp 26467 95
all 26468
imp 26469 95
imp 26470 95
imp 8772 26471
imp 26472 95
imp 26466 26473
imp 860 26474
all 26475
all 26476
imp 26477 95
imp 26459 26478
imp 26479 95
imp 26480 95
all 26481
imp 26482 95
imp 12454 26483
imp 26452 26484
imp 26445 26485
all 26486
= 473 868
imp 26488 95
all 26489
imp 26490 95
imp 26491 95
imp 866 26492
imp 26493 95
imp 26494 882
imp 860 26495
all 26496
all 26497
imp 26498 95
imp 856 26499
imp 26500 95
imp 26501 95
all 26502
imp 26503 95
imp 664 26504
imp 849 26505
imp 369 26506
all 26507
all 26508
spec 898 8 3739
spec 26509 118 26510
spec 26487 20 26511
spec 26441 0 26512
mp 721 26513 3739
= 11 512
imp 26515 95
all 26516
imp 26517 95
imp 26518 26396
imp 319 26519
spec 26520 0 3739
mp 319 26521 3739
imp 5114 114
imp 16826 26523
spec 131 0 3739
spec 130 118 26525
spec 26524 409 26526
mp 725 26527 3739
mp 17140 26528 3739
mp 12454 26522 26529
intro 26530
intro 26531
gen 26532
mp 732 26514 26533
= 4040 133
imp 26535 95
all 26536
imp 26537 95
imp 8153 114
imp 16047 26539
spec 130 549 26525
spec 26540 118 26541
* 510 512
s 26543
= 10 26544
imp 26545 95
all 26546
imp 26547 95
* 0 26544
+ 26549 8
= 473 26550
imp 26551 95
all 26552
imp 26553 95
imp 26554 95
imp 26548 26555
imp 26556 95
= 11 473
imp 26558 95
all 26559
imp 26560 95
imp 26557 26561
= 11 502
imp 26563 95
all 26564
imp 26565 95
imp 1070 26566
all 26567
= 11 428
imp 26569 95
all 26570
imp 26571 95
imp 25639 26572
all 26573
all 26574
spec 903 549 3739
spec 26575 409 26576
spec 26568 20 26577
spec 26562 0 26578
mp 15876 26579 3739
mp 26518 26542 26580
mp 26538 26581 3739
mp 725 26534 26582
imp 9072 26428
imp 2978 26584
all 26585
all 26586
imp 26587 95
all 26588
imp 26589 95
spec 26588 0 3739
= 8 409
imp 26592 95
= 549 25740
imp 26594 95
all 26595
imp 26596 95
imp 26597 95
imp 25739 26598
imp 26599 95
= 133 25740
imp 26601 95
all 26602
imp 26603 95
imp 26604 95
imp 25739 26605
imp 26606 95
imp 26600 26607
imp 2716 26608
= 409 8774
imp 26610 95
all 26611
imp 26612 95
imp 26613 95
imp 8772 26614
imp 26615 95
imp 26466 26616
imp 544 26617
all 26618
spec 26619 8 3739
spec 26609 0 26620
mp 1023 26621 3739
* 292 428
s 26623
= 10 26624
imp 26625 95
all 26626
imp 26627 95
* 0 26624
+ 26629 8
= 1158 26630
imp 26631 95
all 26632
imp 26633 95
imp 26634 95
imp 26628 26635
imp 26636 95
imp 26637 26600
imp 2716 26638
imp 15954 26466
imp 544 26640
all 26641
spec 26642 8 3739
spec 26639 0 26643
mp 1023 26644 3739
mp 8781 26645 3739
mp 26164 26622 26646
intro 26647
spec 16049 409 16050
spec 16056 409 16057
mp 1114 26650 3739
mp 16920 26649 26651
mp 26593 26652 3739
mp 1023 26648 26653
mp 26048 3739 26654
intro 26655
* 9 473
s 26657
= 175 26658
imp 26659 95
all 26660
imp 26661 95
* 0 26658
+ 26663 20
= 133 26664
imp 26665 95
all 26666
imp 26667 95
imp 26668 95
imp 26662 26669
imp 26670 95
subst 2436 8 409 3739 12714
* 550 502
s 26673
= 10 26674
imp 26675 95
all 26676
imp 26677 95
* 0 26674
+ 26679 8
= 428 26680
imp 26681 95
all 26682
imp 26683 95
imp 26684 95
imp 26678 26685
imp 26686 95
* 513 473
s 26688
= 10 26689
imp 26690 95
all 26691
imp 26692 95
* 0 26689
+ 26694 8
= 133 26695
imp 26696 95
all 26697
imp 26698 95
imp 26699 95
imp 26693 26700
imp 26701 95
= 511 26674
imp 26703 95
all 26704
imp 26705 95
+ 26679 133
= 428 26707
imp 26708 95
all 26709
imp 26710 95
imp 26711 95
imp 26706 26712
imp 26713 95
* 513 428
s 26715
= 472 26716
imp 26717 95
all 26718
imp 26719 95
* 0 26716
+ 26721 409
= 1158 26722
imp 26723 95
all 26724
imp 26725 95
imp 26726 95
imp 26720 26727
imp 26728 95
= 10 26716
imp 26730 95
all 26731
imp 26732 95
+ 26721 8
= 1158 26734
imp 26735 95
all 26736
imp 26737 95
imp 26738 95
imp 26733 26739
imp 26740 95
imp 26741 11635
imp 26729 26742
* 474 1158
s 26744
= 175 26745
imp 26746 95
all 26747
imp 26748 95
* 0 26745
+ 26750 20
= 1279 26751
imp 26752 95
all 26753
imp 26754 95
imp 26755 95
imp 26749 26756
imp 26757 95
= 10 26745
imp 26759 95
all 26760
imp 26761 95
+ 26750 8
= 1279 26763
imp 26764 95
all 26765
imp 26766 95
imp 26767 95
imp 26762 26768
imp 26769 95
imp 26770 110
imp 26758 26771
all 26772
* 292 1279
s 26774
= 175 26775
imp 26776 95
all 26777
imp 26778 95
* 0 26775
+ 26780 20
= 1242 26781
imp 26782 95
all 26783
imp 26784 95
imp 26785 95
imp 26779 26786
imp 26787 95
= 10 26775
imp 26789 95
all 26790
imp 26791 95
+ 26780 8
= 1242 26793
imp 26794 95
all 26795
imp 26796 95
imp 26797 95
imp 26792 26798
imp 26799 95
imp 26800 110
imp 26788 26801
all 26802
all 26803
= 1271 815
imp 26805 95
all 26806
imp 26807 95
imp 26808 95
imp 813 26809
imp 26810 95
= 1271 958
imp 26812 95
all 26813
imp 26814 95
imp 26815 95
imp 957 26816
imp 26817 95
imp 26818 110
imp 26811 26819
all 26820
all 26821
all 26822
spec 971 502 3739
spec 26823 473 26824
spec 26804 409 26825
spec 26773 118 26826
spec 26743 0 26827
mp 26714 26828 3739
mp 26687 26829 3739
subst 26702 118 0 26830 3739
intro 26831
* 9 428
s 26833
= 175 26834
imp 26835 95
all 26836
imp 26837 95
* 0 26834
+ 26839 20
= 1158 26840
imp 26841 95
all 26842
imp 26843 95
imp 26844 95
imp 26838 26845
imp 26846 95
subst 12054 409 8 26672 23889
subst 26847 8 409 26848 3739
mp 26687 26832 26849
subst 26671 409 8 26672 26850
mp 26048 3739 26851
intro 26852
mp 26593 26656 26853
intro 26854
dne 26855
intro 26856
intro 26857
gen 26858
gen 26859
mp 26365 26591 26860
intro 26861
intro 26862
mp 26387 3739 3739
intro 26864
intro 26865
mp 26389 3739 26866
intro 26867
dne 26868
mp 26387 26863 26869
intro 26870
mp 26383 3739 3739
intro 26872
intro 26873
mp 26389 3739 26874
intro 26875
dne 26876
mp 26383 26871 26877
intro 26878
mp 26390 26879 3739
mp 26590 3739 26880
intro 26881
gen 26882
mp 26392 26583 26883
intro 26884
dne 26885
mp 26368 3739 26886
intro 26887
gen 26888
mp 26344 26361 26889
intro 26890
dne 26891
mp 26342 3739 26892
intro 26893
gen 26894
mp 26286 26331 26895
intro 26896
dne 26897
intro 26898
= 28 174
imp 26900 95
all 26901
imp 26902 95
imp 192 114
imp 26903 26904
spec 130 199 26525
spec 26905 20 26906
spec 108 0 3739
mp 108 26907 26908
mp 348 26909 3739
mp 664 26899 26910
intro 26911
intro 26912
gen 26913
mp 26306 26330 26914
mp 26289 26293 26915
intro 26916
intro 26917
intro 26918
gen 26919
gen 26920
gen 26921
gen 26922
mp 1005 26280 26923
intro 26924
+ 823 8
= 26926 409
imp 26927 95
all 26928
imp 26929 95
imp 26930 95
imp 957 26931
imp 26932 95
+ 823 20
= 26934 409
imp 26935 95
all 26936
imp 26937 95
imp 26938 95
imp 813 26939
imp 26940 95
= 548 26370
imp 26942 95
all 26943
imp 26944 95
* 26370 0
+ 26946 118
= 26947 549
imp 26948 95
all 26949
imp 26950 95
imp 26951 95
imp 26945 26952
imp 26953 95
= 10 26370
imp 26955 95
all 26956
imp 26957 95
+ 26946 8
= 26959 549
imp 26960 95
all 26961
imp 26962 95
imp 26963 95
imp 26958 26964
imp 26965 95
imp 26966 2476
imp 26954 26967
* 26401 0
+ 26969 20
= 26970 512
imp 26971 95
all 26972
imp 26973 95
imp 26974 95
imp 26405 26975
imp 26976 95
= 10 26401
imp 26978 95
all 26979
imp 26980 95
+ 26969 8
= 26982 512
imp 26983 95
all 26984
imp 26985 95
imp 26986 95
imp 26981 26987
imp 26988 95
imp 26989 110
imp 26977 26990
all 26991
= 928 473
imp 26993 95
all 26994
imp 26995 95
imp 26996 95
imp 927 26997
imp 26998 95
= 332 473
imp 27000 95
all 27001
imp 27002 95
imp 27003 95
imp 330 27004
imp 27005 95
imp 27006 110
imp 26999 27007
all 27008
all 27009
spec 947 133 3739
spec 27010 433 27011
spec 26992 8 27012
spec 26968 0 27013
+ 26375 8
= 549 27015
imp 27016 95
all 27017
imp 27018 95
imp 27019 95
imp 26958 27020
imp 27021 95
imp 27022 26966
* 862 0
+ 27024 8
= 27025 512
imp 27026 95
all 27027
imp 27028 95
imp 27029 95
imp 866 27030
imp 27031 95
imp 875 27032
all 27033
= 473 440
imp 27035 95
all 27036
imp 27037 95
imp 27038 95
imp 438 27039
imp 27040 95
= 684 473
imp 27042 95
all 27043
imp 27044 95
imp 27045 95
imp 438 27046
imp 27047 95
imp 27041 27048
all 27049
all 27050
spec 952 133 3739
spec 27051 118 27052
spec 27034 20 27053
spec 27023 8 27054
mp 822 27055 3739
mp 26941 27014 27056
spec 27023 0 27054
mp 965 27058 3739
mp 26933 27057 27059
intro 27060
intro 27061
gen 27062
gen 27063
gen 27064
gen 27065
gen 27066
mp 972 26925 27067
intro 27068
mp 438 3739 3739
intro 27070
intro 27071
mp 446 3739 27072
intro 27073
dne 27074
mp 438 3739 27075
mp 444 3739 3739
intro 27077
intro 27078
mp 446 3739 27079
intro 27080
dne 27081
spec 26936 0 3739
* 781 8
+ 27084 20
= 27085 0
subst 12026 133 440 3739 12575
= 27085 45
= 823 814
spec 72 434 3739
spec 27089 0 27090
refl 684
law 27092
subst 27088 683 439 27091 27093
subst 27086 440 133 27087 27094
mp 685 27083 27095
intro 27096
mp 26938 3739 27097
intro 27098
gen 27099
mp 443 27082 27100
intro 27101
dne 27102
mp 688 27076 27103
intro 27104
intro 27105
gen 27106
gen 27107
gen 27108
gen 27109
mp 953 27069 27110
intro 27111
imp 914 95
all 27113
+ 909 20
= 910 27115
= 12561 11749
imp 27117 19049
spec 12567 20 12568
spec 27118 909 27119
+ 21273 133
= 27121 0
+ 20154 118
+ 21273 118
= 27123 27124
imp 664 2476
imp 127 27126
spec 220 8 3739
spec 27127 0 27128
= 548 471
imp 27130 95
all 27131
imp 27132 95
+ 1495 118
= 27134 549
+ 20154 133
= 27136 549
imp 27137 210
imp 27135 27138
imp 17205 27139
+ 551 133
= 27141 512
+ 21660 409
= 27143 512
imp 27144 210
imp 27142 27145
imp 17341 27146
all 27147
= 5331 474
imp 27149 95
all 27150
imp 27151 95
+ 514 409
= 27153 473
+ 21500 20
= 27155 473
imp 27156 210
imp 27154 27157
imp 27152 27158
all 27159
all 27160
+ 475 118
= 27162 502
* 474 0
+ 27164 20
= 27165 502
imp 27166 210
imp 27163 27167
imp 18232 27168
all 27169
all 27170
all 27171
all 12496
spec 922 409 3739
spec 27173 133 27174
spec 27172 20 27175
spec 27161 118 27176
spec 27148 0 27177
spec 27140 8 27178
mp 27133 27179 3739
mp 914 27180 3739
mp 911 27181 3739
mp 114 27129 27182
= 27121 549
= 27123 549
imp 27185 664
imp 27184 27186
imp 17843 27187
+ 551 409
= 27189 512
+ 21660 133
= 27191 512
imp 27192 210
imp 27190 27193
imp 17973 27194
all 27195
+ 514 549
= 27197 473
imp 27198 27157
imp 18105 27199
all 27200
all 27201
spec 27172 118 27175
spec 27202 20 27203
spec 27196 8 27204
spec 27188 0 27205
mp 908 27206 3739
mp 911 27207 3739
mp 914 27208 3739
mp 210 27183 27209
subst 2436 8 0 27210 12714
subst 2757 0 8 27211 12722
refl 27115
law 27213
subst 27125 8 0 27212 27214
= 0 27134
refl 913
law 27217
subst 27216 913 409 3739 27218
subst 23877 913 27115 27215 27219
subst 27122 409 27115 27220 3739
mp 27116 27120 27221
mp 17677 3739 27222
intro 27223
gen 27224
mp 27114 3739 27225
intro 27226
dne 27227
mp 40 3739 27228
intro 27229
gen 27230
mp 931 3739 27231
intro 27232
dne 27233
intro 27234
mp 939 3739 3739
intro 27236
intro 27237
mp 941 3739 27238
intro 27239
dne 27240
mp 939 27235 27241
intro 27242
mp 330 3739 3739
intro 27244
intro 27245
mp 941 3739 27246
intro 27247
dne 27248
mp 330 27243 27249
intro 27250
mp 942 27251 3739
intro 27252
mp 932 3739 3739
intro 27254
intro 27255
mp 934 3739 27256
intro 27257
dne 27258
mp 932 27253 27259
intro 27260
mp 927 3739 3739
intro 27262
intro 27263
mp 934 3739 27264
intro 27265
dne 27266
mp 927 27261 27267
intro 27268
mp 935 27269 3739
intro 27270
intro 27271
gen 27272
gen 27273
gen 27274
gen 27275
mp 948 27112 27276
intro 27277
s 27121
+ 27279 0
= 27280 27121
imp 27281 95
all 27282
imp 27283 95
spec 187 910 3739
+ 27134 0
= 27286 27121
imp 27287 95
all 27288
imp 27289 95
= 27280 27134
imp 27291 95
all 27292
imp 27293 95
+ 21276 409
s 27295
+ 27296 0
+ 21272 133
= 27297 27298
imp 27299 95
all 27300
imp 27301 95
+ 27298 0
= 27303 8
imp 27304 95
all 27305
imp 27306 95
= 27297 8
imp 27308 95
all 27309
imp 27310 95
imp 27307 27311
imp 27302 27312
* 513 133
+ 27314 549
s 27315
+ 27316 0
= 27317 20
imp 27318 95
all 27319
imp 27320 95
= 27317 8
imp 27322 95
all 27323
imp 27324 95
imp 114 27325
imp 27321 27326
all 27327
s 910
spec 131 27329 3739
spec 27328 913 27330
spec 27313 910 27331
+ 21273 471
+ 27333 0
= 27334 27134
imp 27335 95
all 27336
imp 27337 95
= 27280 27333
imp 27339 95
all 27340
imp 27341 95
+ 21276 550
= 27297 27343
imp 27344 95
all 27345
imp 27346 95
+ 27343 0
= 27348 8
imp 27349 95
all 27350
imp 27351 95
imp 27352 27311
imp 27347 27353
+ 909 510
spec 27328 27355 27330
spec 27354 913 27356
+ 21273 510
+ 27358 0
= 27359 27333
imp 27360 95
all 27361
imp 27362 95
= 27280 27358
imp 27364 95
all 27365
imp 27366 95
+ 21276 471
= 27297 27368
imp 27369 95
all 27370
imp 27371 95
+ 27368 0
= 27373 8
imp 27374 95
all 27375
imp 27376 95
imp 27377 27311
imp 27372 27378
+ 909 292
spec 27328 27380 27330
spec 27379 27355 27381
= 27329 27380
= 27279 0
imp 27384 27311
spec 116 27329 3739
spec 27385 27380 27386
= 0 27358
addS 909 118
law 27389
refl 27380
law 27391
subst 27388 27380 27329 27390 27392
mp 27383 27387 27393
mp 27367 27382 27394
+ 21273 0
= 27396 21273
imp 27397 95
all 27398
imp 27399 95
+ 21276 0
= 27401 21276
imp 27402 95
all 27403
imp 27404 95
+ 21276 8
= 27373 27406
imp 27407 95
all 27408
imp 27409 95
imp 2854 27410
imp 27405 27411
+ 27314 0
= 27413 27314
imp 27414 95
all 27415
imp 27416 95
+ 27314 20
+ 27418 0
+ 27314 8
= 27419 27420
imp 27421 95
all 27422
imp 27423 95
imp 114 27424
imp 27417 27425
all 27426
+ 16214 0
= 27428 118
imp 27429 95
all 27430
imp 27431 95
+ 16214 20
+ 27433 0
= 27434 141
imp 27435 95
all 27436
imp 27437 95
imp 114 27438
imp 27432 27439
all 27440
all 27441
spec 150 909 3739
spec 27442 909 27443
spec 27427 292 27444
spec 27412 510 27445
spec 98 909 3739
mp 27400 27446 27447
mp 908 27448 3739
mp 27363 27395 27449
mp 27342 27357 27450
+ 1495 0
= 27452 27134
imp 27453 95
all 27454
imp 27455 95
= 27334 1495
imp 27457 95
all 27458
imp 27459 95
= 27348 21272
imp 27461 95
all 27462
imp 27463 95
+ 21272 0
= 27465 8
imp 27466 95
all 27467
imp 27468 95
imp 27469 27352
imp 27464 27470
+ 27314 513
+ 27472 0
= 27473 20
imp 27474 95
all 27475
imp 27476 95
= 27473 8
imp 27478 95
all 27479
imp 27480 95
imp 114 27481
imp 27477 27482
all 27483
spec 131 27355 3739
spec 27484 912 27485
spec 27471 913 27486
* 471 174
+ 27488 0
= 27489 1495
imp 27490 95
all 27491
imp 27492 95
= 27334 27488
imp 27494 95
all 27495
imp 27496 95
* 550 292
= 27348 27498
imp 27499 95
all 27500
imp 27501 95
+ 27498 0
= 27503 8
imp 27504 95
all 27505
imp 27506 95
imp 27507 27352
imp 27502 27508
* 510 9
spec 27484 27510 27485
spec 27509 912 27511
= 27355 27510
= 27333 0
imp 27514 27352
spec 116 27355 3739
spec 27515 27510 27516
= 0 27488
mulS 510 8
law 27519
refl 27510
law 27521
subst 27518 27510 27355 27520 27522
mp 27513 27517 27523
mp 27497 27512 27524
= 27503 551
imp 27526 95
all 27527
imp 27528 95
imp 4027 27529
imp 24621 27530
= 1220 513
imp 27532 95
all 27533
imp 27534 95
+ 20157 0
= 27536 514
imp 27537 95
all 27538
imp 27539 95
imp 114 27540
imp 27535 27541
all 27542
* 474 20
+ 27544 0
= 27545 154
imp 27546 95
all 27547
imp 27548 95
imp 114 27549
imp 17400 27550
all 27551
all 27552
spec 163 510 3739
spec 27553 510 27554
spec 27543 9 27555
spec 27531 0 27556
mp 24617 27557 24655
mp 192 27558 3739
mp 27493 27525 27559
mp 27460 27487 27560
= 913 913
spec 27454 20 3739
mp 27562 27563 27218
intro 27564
mp 27456 27561 27565
mp 27338 27451 27566
mp 27294 27332 27567
= 913 910
= 27134 0
imp 27570 27307
spec 116 913 3739
spec 27571 910 27572
= 0 27121
refl 910
law 27575
subst 27574 910 409 3739 27576
subst 27570 409 910 27577 3739
mp 27569 27573 27578
mp 27290 27568 27579
mp 27284 27285 27580
intro 27581
mp 192 27582 11575
intro 27583
dne 27584
intro 27585
intro 27586
intro 27587
gen 27588
gen 27589
gen 27590
gen 27591
gen 27592
gen 27593
mp 923 27278 27594
intro 27595
+ 8 439
= 27597 133
spec 16824 439 3739
* 8 781
+ 20 27600
= 27601 0
spec 11785 439 11786
subst 27602 440 133 27087 27603
mp 27598 27599 27604
intro 27605
mp 16826 3739 27606
intro 27607
gen 27608
mp 443 27082 27609
intro 27610
dne 27611
intro 27612
gen 27613
gen 27614
gen 27615
gen 27616
mp 904 27596 27617
intro 27618
s 12520
* 27620 0
* 26370 20
s 27622
= 27621 27623
imp 27624 95
all 27625
imp 27626 95
imp 373 27627
all 27628
imp 27629 95
all 27630
imp 210 729
imp 319 27632
all 27633
* 9 549
s 27635
* 27636 0
* 10802 20
s 27638
= 27637 27639
imp 27640 95
all 27641
imp 27642 95
imp 348 27643
all 27644
imp 27645 95
all 27646
imp 27647 95
imp 27634 27648
imp 721 27649
spec 795 20 3739
spec 27650 8 27651
mp 369 27652 3739
mp 849 27653 3739
+ 26375 118
= 8 27655
imp 27656 95
all 27657
imp 27658 95
imp 27659 95
imp 26945 27660
imp 27661 95
imp 1038 26048
imp 1023 27663
all 27664
all 27665
imp 27666 95
imp 27662 27667
imp 27668 95
imp 27669 95
all 27670
imp 27671 95
s 27084
* 780 409
+ 27674 20
* 27673 27675
+ 409 27676
= 27677 815
imp 27678 95
all 27679
imp 27680 95
imp 27681 95
imp 813 27682
imp 27683 95
* 26401 118
s 27685
* 26400 512
+ 27687 133
* 27686 27688
+ 512 27689
= 27690 868
imp 27691 95
all 27692
imp 27693 95
imp 27694 95
imp 866 27695
imp 27696 95
imp 875 27697
imp 860 27698
all 27699
all 27700
imp 27701 95
imp 27684 27702
imp 27703 95
s 683
* 433 133
+ 27706 8
* 27705 27707
+ 133 27708
spec 27670 27709 3739
= 28 780
imp 27711 95
all 27712
imp 27713 95
imp 127 16055
spec 181 8 3739
spec 27715 433 27716
= 134 780
imp 27718 95
all 27719
imp 27720 95
imp 5114 127
imp 12442 27722
= 134 20
imp 27724 95
all 27725
imp 27726 95
imp 114 976
imp 27727 27728
all 27729
spec 131 8 3739
spec 27730 118 27731
spec 27723 433 27732
mp 16793 27733 3739
+ 3409 0
= 27735 780
imp 27736 95
all 27737
imp 27738 95
= 134 3409
imp 27740 95
all 27741
imp 27742 95
= 2557 3223
imp 27744 95
all 27745
imp 27746 95
+ 3223 0
= 27748 8
imp 27749 95
all 27750
imp 27751 95
imp 27752 5114
imp 27747 27753
= 1227 20
imp 27755 95
all 27756
imp 27757 95
imp 114 12450
imp 27758 27759
all 27760
spec 131 118 3739
spec 27761 10771 27762
spec 27754 433 27763
= 118 10771
imp 11635 5114
spec 116 118 3739
spec 27766 10771 27767
= 0 3409
refl 10771
law 27770
subst 27769 10771 118 15081 27771
mp 27765 27768 27772
mp 27743 27764 27773
= 27748 909
imp 27775 95
all 27776
imp 27777 95
imp 5114 27778
imp 12398 27779
= 254 471
imp 27781 95
all 27782
imp 27783 95
+ 3311 0
= 27785 1495
imp 27786 95
all 27787
imp 27788 95
imp 114 27789
imp 27784 27790
all 27791
= 27785 154
imp 27793 95
all 27794
imp 27795 95
imp 114 27796
imp 369 27797
all 27798
all 27799
spec 163 57 3739
spec 27800 174 27801
spec 27792 118 27802
spec 27780 118 27803
mp 12394 27804 20026
spec 98 118 3739
mp 11416 27805 27806
mp 27739 27774 27807
mp 27721 27734 27808
mp 27714 27717 27809
mp 813 3739 27810
* 0 27707
+ 27812 133
* 27813 434
+ 27814 8
= 27709 27815
spec 27679 27813 3739
s 823
* 27818 27675
+ 409 27819
* 0 27675
+ 27821 409
* 27822 781
+ 27823 20
= 27820 27824
s 26946
* 26369 549
+ 27827 8
* 27826 27828
+ 549 27829
* 0 27828
+ 27831 549
* 27832 26370
+ 27833 8
= 27830 27834
all 27835
s 26969
* 26400 20
+ 27838 8
* 27837 27839
+ 20 27840
* 0 27839
+ 27842 20
* 27843 26401
+ 27844 8
= 27841 27845
all 27846
all 27847
spec 808 433 3739
spec 27848 133 27849
spec 27836 8 27850
spec 27825 0 27851
mp 27816 27817 27852
intro 27853
mp 27681 27811 27854
intro 27855
mp 27684 3739 27856
= 27024 27689
imp 27858 95
all 27859
imp 27860 95
* 3429 0
= 27862 8
imp 27863 95
all 27864
imp 27865 95
+ 473 8
= 27867 3435
imp 27868 95
all 27869
imp 27870 95
imp 27871 95
imp 3433 27872
imp 27873 95
imp 27866 27874
imp 3442 27875
+ 27827 118
* 27623 27877
= 175 25648
imp 27879 95
all 27880
imp 27881 95
+ 25653 20
= 502 27883
imp 27884 95
all 27885
imp 27886 95
imp 27887 95
imp 27882 27888
imp 27889 95
* 25648 0
= 27891 8
imp 27892 95
all 27893
imp 27894 95
+ 502 8
= 27896 27883
imp 27897 95
all 27898
imp 27899 95
imp 27900 95
imp 27882 27901
imp 27902 95
imp 27895 27903
imp 27890 27904
all 27905
= 175 26172
imp 27907 95
all 27908
imp 27909 95
+ 26177 20
= 428 27911
imp 27912 95
all 27913
imp 27914 95
imp 27915 95
imp 27910 27916
imp 27917 95
* 26172 0
= 27919 8
imp 27920 95
all 27921
imp 27922 95
+ 428 8
= 27924 27911
imp 27925 95
all 27926
imp 27927 95
imp 27928 95
imp 27910 27929
imp 27930 95
imp 27923 27931
imp 27918 27932
all 27933
all 27934
= 1158 815
imp 27936 95
all 27937
imp 27938 95
imp 27939 95
imp 813 27940
imp 27941 95
+ 1158 8
= 27943 815
imp 27944 95
all 27945
imp 27946 95
imp 27947 95
imp 813 27948
imp 27949 95
imp 827 27950
imp 27942 27951
all 27952
all 27953
all 27954
spec 841 549 3739
spec 27955 409 27956
spec 27935 8 27957
spec 27906 0 27958
spec 27876 27878 27959
mp 875 27960 3739
= 27024 27686
imp 27962 95
all 27963
imp 27964 95
* 550 512
s 27966
* 27967 133
s 27968
= 27862 27969
imp 27970 95
all 27971
imp 27972 95
* 27969 8
= 27862 27974
imp 27975 95
all 27976
imp 27977 95
imp 27973 27978
= 27891 20
imp 27980 95
all 27981
imp 27982 95
= 27891 75
imp 27984 95
all 27985
imp 27986 95
imp 27983 27987
all 27988
spec 649 27620 3739
spec 27989 27623 27990
spec 27979 27877 27991
* 9 512
s 27993
* 27994 0
= 27995 27969
imp 27996 95
all 27997
imp 27998 95
imp 12014 27999
spec 28000 8 3739
mp 860 28001 3739
mp 27965 27992 28002
mp 27861 27961 28003
intro 28004
intro 28005
gen 28006
gen 28007
mp 27701 27857 28008
intro 28009
mp 27704 27710 28010
intro 28011
mp 27672 3739 28012
intro 28013
gen 28014
mp 27631 27654 28015
intro 28016
dne 28017
intro 28018
intro 28019
intro 28020
gen 28021
gen 28022
gen 28023
gen 28024
mp 899 27619 28025
intro 28026
mp 813 3739 3739
intro 28028
intro 28029
mp 821 3739 28030
intro 28031
dne 28032
mp 813 3739 28033
mp 819 3739 3739
intro 28035
intro 28036
mp 821 3739 28037
intro 28038
dne 28039
+ 549 20
= 28041 27655
imp 28042 95
all 28043
imp 28044 95
= 26946 20
imp 28046 95
all 28047
+ 26406 133
= 1585 28049
imp 28050 95
all 28051
imp 28052 95
* 11 26370
+ 28054 118
= 28041 28055
spec 28051 11 3739
* 21 26401
+ 28058 133
= 11749 28059
* 8 26370
+ 28061 118
subst 23743 549 28062 3739 23838
* 20 26401
+ 28064 133
+ 28065 0
= 28066 28059
* 26401 8
= 0 28068
refl 26946
law 28070
subst 28069 26946 20 3739 28071
subst 2417 20 26946 28072 12756
+ 28065 28068
= 28074 0
* 0 21926
+ 2161 118
+ 21927 28077
+ 8 28078
+ 12628 28079
+ 28076 28080
+ 0 28081
= 0 28059
= 28059 0
+ 21927 2161
+ 8 28085
+ 12628 28086
+ 28076 28087
+ 0 28088
+ 28089 118
+ 21946 6054
+ 20 28091
+ 6062 28092
+ 23136 28093
+ 8 28094
+ 28095 133
= 28096 0
+ 28088 118
+ 0 28098
+ 28094 133
+ 8 28100
= 28101 11
= 28100 0
+ 28087 118
+ 28076 28104
+ 28093 133
+ 23136 28106
+ 23136 0
= 28107 28108
= 28106 0
+ 28086 118
+ 12628 28111
+ 28092 133
+ 6062 28113
+ 6062 0
= 28114 28115
= 28113 0
+ 28085 118
+ 8 28118
+ 28091 133
+ 20 28120
= 28121 28
+ 28091 0
+ 6054 0
+ 21946 28124
= 28123 28125
+ 22081 8
+ 28127 0
+ 22081 11
= 28128 28129
all 28130
spec 26 21927 3739
spec 28131 2161 28132
spec 28126 118 28133
refl 28119
law 28135
subst 28122 28118 28078 28134 28136
+ 28092 0
+ 20 28123
= 28138 28139
spec 14475 28085 14476
spec 28140 118 28141
subst 28117 28119 28079 28137 28142
refl 28112
law 28144
subst 28116 28111 28079 28143 28145
+ 28093 0
+ 6062 28138
= 28147 28148
+ 6064 8
+ 28150 0
+ 6064 11
= 28151 28152
all 28153
spec 26 12628 3739
spec 28154 28086 28155
spec 28149 118 28156
subst 28110 28112 28080 28146 28157
refl 28105
law 28159
subst 28109 28104 28080 28158 28160
+ 28094 0
+ 23136 28147
= 28162 28163
+ 23142 8
+ 28165 0
+ 23142 11
= 28166 28167
all 28168
spec 26 28076 3739
spec 28169 28087 28170
spec 28164 118 28171
subst 28103 28105 28081 28161 28172
refl 28099
law 28174
subst 28102 28098 28081 28173 28175
+ 28095 0
+ 8 28162
= 28177 28178
spec 25 28088 14829
spec 28179 118 28180
subst 28097 28099 28082 28176 28181
= 28059 12561
= 28058 0
+ 21926 409
+ 57 28185
* 16 28186
+ 21919 549
+ 57 28188
* 14887 28189
= 28190 0
+ 28076 12628
+ 0 28192
+ 28193 28086
+ 23136 6062
+ 8 28195
+ 28196 28092
= 28197 0
+ 28192 28086
+ 0 28199
+ 28195 28092
+ 8 28201
= 28202 11
+ 28195 0
+ 23136 28115
= 28204 28205
spec 28169 12628 28170
spec 28206 28086 28207
refl 28200
law 28209
subst 28203 28199 28088 28208 28210
+ 28196 0
+ 8 28204
= 28212 28213
spec 25 28192 14829
spec 28214 28086 28215
subst 28198 28200 28089 28211 28216
* 0 28186
* 8 28186
+ 28218 28219
* 8 28189
* 20 28189
+ 28221 28222
= 28223 0
+ 28193 28219
+ 28196 28222
= 28226 28212
= 28222 0
* 8 28185
+ 19016 28229
* 20 28188
+ 11753 28231
= 28232 0
+ 8 28229
+ 20 28231
= 28235 28
+ 21919 0
* 20 28237
+ 21946 76
= 28238 28239
spec 23085 21926 23086
spec 28240 409 28241
refl 28234
law 28243
subst 28236 28229 28085 28242 28244
+ 0 28231
= 28232 28246
spec 59 8 3739
refl 28230
law 28249
subst 28247 19016 8 28248 28250
subst 28233 28234 28086 28245 28251
* 20 254
+ 11753 76
= 28253 28254
spec 23085 57 23086
spec 28255 28185 28256
subst 28228 28230 28086 28252 28257
refl 28225
law 28259
subst 28227 28219 28086 28258 28260
+ 0 28222
= 28223 28262
= 28221 0
* 0 28185
+ 58 28265
* 8 28188
+ 19016 28267
= 28268 0
+ 0 28265
+ 8 28267
= 28271 11
* 8 28237
+ 23136 65
= 28273 28274
spec 80 0 3739
spec 79 21926 28276
spec 28275 409 28277
refl 28270
law 28279
subst 28272 28265 28192 28278 28280
+ 0 28267
= 28268 28282
refl 28266
law 28284
subst 28283 58 0 19019 28285
subst 28269 28270 28193 28281 28286
* 8 254
+ 19016 65
= 28288 28289
spec 79 57 28276
spec 28290 28185 28291
subst 28264 28266 28193 28287 28292
refl 28220
law 28294
subst 28263 28218 28193 28293 28295
subst 28224 28225 28194 28261 28296
* 14887 0
+ 65 76
= 28298 28299
spec 86 0 3739
spec 85 8 28301
spec 28300 28186 28302
subst 28191 28220 28194 28297 28303
subst 28191 28194 28089 28217 28304
* 16 26370
* 14887 26401
= 28307 28298
= 26401 0
+ 28185 57
+ 28188 57
= 28311 0
+ 21926 21084
+ 21919 254
+ 57 28237
= 28314 28315
+ 21948 11
+ 21948 0
+ 8 28318
= 28317 28319
all 28320
spec 37 21926 3739
spec 28321 57 28322
spec 28316 409 28323
+ 21926 21113
+ 21919 20985
= 28326 28237
refl 28325
law 28328
subst 28327 21113 21084 21116 28329
+ 28188 0
+ 21919 1227
= 28331 28332
+ 21948 8
+ 28334 0
= 28335 28317
all 28336
spec 26 21926 3739
spec 28337 409 28338
spec 28333 57 28339
subst 28312 28325 28313 28330 28340
subst 28312 28313 28186 28324 28341
s 28185
= 0 28311
+ 28185 1
s 28345
+ 28188 1
s 28347
= 28348 199
add0 28185
law 28350
refl 28346
law 28352
subst 28349 28345 28185 28351 28353
addS 28185 1
law 28355
subst 28312 28346 28343 28354 28356
refl 28310
law 28358
subst 28344 28310 28343 28357 28359
= 26401 199
= 26400 0
+ 57 133
* 28363 409
* 21084 549
= 28365 0
+ 409 21926
spec 21114 21926 21115
+ 3223 21926
+ 8522 21919
+ 0 21919
= 28370 28371
spec 62 409 3739
refl 28369
law 28374
subst 28372 3223 409 28373 28375
= 23092 23094
spec 11097 133 11098
spec 28377 409 28378
subst 28366 28369 28367 28376 28379
subst 28366 28367 28185 28368 28380
= 26400 19157
= 471 0
+ 133 57
spec 23543 57 23544
= 0 21113
= 21113 0
s 18849
= 21120 199
add0 133
law 28390
refl 28388
law 28392
subst 28389 18849 133 28391 28393
addS 133 1
law 28395
subst 28387 28388 510 28394 28396
refl 28384
law 28398
subst 28386 28384 510 28397 28399
subst 28383 28384 28363 28385 28400
refl 26369
law 28402
subst 28382 510 28363 28401 28403
subst 28362 28364 28185 28381 28404
refl 26370
law 28406
subst 28361 26369 28185 28405 28407
subst 28309 28343 28310 28360 28408
subst 28309 28310 28186 28342 28409
refl 28306
law 28411
subst 28308 26370 28186 28410 28412
= 28058 26406
refl 28054
law 28415
subst 28414 11 16 14467 28416
subst 28184 28306 28187 28413 28417
subst 28184 28187 28089 28305 28418
refl 28055
law 28420
subst 28183 28054 28089 28419 28421
subst 28084 28090 28082 28182 28422
subst 28083 28055 28082 28423 28421
+ 28079 28193
+ 6054 133
+ 21946 28426
+ 20 28427
+ 28428 28196
= 28429 0
+ 12628 28078
+ 28076 28431
+ 0 28432
+ 8 28433
+ 6062 28427
+ 23136 28435
+ 8 28436
+ 20 28437
= 28438 0
+ 8 28432
+ 0 28440
+ 20 28436
+ 8 28442
= 28443 11
= 28442 0
+ 8 28431
+ 28076 28446
+ 20 28435
+ 23136 28448
= 28449 28108
+ 20 28115
+ 6062 28
= 28451 28452
spec 14460 12628 14461
spec 28453 28078 28454
refl 28447
law 28456
subst 28450 28446 28080 28455 28457
+ 20 28108
+ 23136 28
= 28459 28460
spec 14460 28076 14461
spec 28461 28431 28462
subst 28445 28447 28081 28458 28463
refl 28441
law 28465
subst 28444 28440 28081 28464 28466
spec 35 28432 14462
subst 28439 28441 28082 28467 28468
+ 28078 28193
+ 8 28470
+ 28427 28196
+ 20 28472
= 28473 28
= 28472 0
+ 12628 28077
+ 28076 28476
+ 0 28477
+ 21927 28478
+ 6062 28426
+ 23136 28480
+ 8 28481
+ 21946 28482
= 28483 0
+ 21927 28477
+ 0 28485
+ 21946 28481
+ 8 28487
= 28488 11
= 28487 0
+ 21927 28476
+ 28076 28491
+ 21946 28480
+ 23136 28493
= 28494 28108
+ 21946 28115
+ 21946 0
+ 6062 28497
= 28496 28498
+ 22081 0
+ 8 28500
= 28129 28501
all 28502
spec 37 21927 3739
spec 28503 12628 28504
spec 28499 28077 28505
refl 28492
law 28507
subst 28495 28491 28431 28506 28508
+ 21946 28108
+ 23136 28497
= 28510 28511
spec 28503 28076 28504
spec 28512 28476 28513
subst 28490 28492 28432 28509 28514
refl 28486
law 28516
subst 28489 28485 28432 28515 28517
+ 21946 11
+ 8 28497
= 28519 28520
spec 28503 0 28504
spec 28521 28477 28522
subst 28484 28486 28433 28518 28523
+ 28077 28193
+ 21927 28525
+ 28426 28196
+ 21946 28527
= 28528 28497
= 28527 0
+ 12628 118
+ 28076 28531
+ 0 28532
+ 2161 28533
+ 6062 133
+ 23136 28535
+ 8 28536
+ 6054 28537
= 28538 0
+ 2161 28532
+ 0 28540
+ 6054 28536
+ 8 28542
= 28543 11
= 28542 0
+ 2161 28531
+ 28076 28546
+ 6054 28535
+ 23136 28548
= 28549 28108
+ 6054 28115
+ 6062 28124
= 28551 28552
+ 6059 11
+ 8 21397
= 28554 28555
all 28556
spec 37 2161 3739
spec 28557 12628 28558
spec 28553 118 28559
refl 28547
law 28561
subst 28550 28546 28476 28560 28562
+ 6054 28108
+ 23136 28124
= 28564 28565
spec 28557 28076 28558
spec 28566 28531 28567
subst 28545 28547 28477 28563 28568
refl 28541
law 28570
subst 28544 28540 28477 28569 28571
+ 6054 11
+ 8 28124
= 28573 28574
spec 28557 0 28558
spec 28575 28532 28576
subst 28539 28541 28478 28572 28577
+ 118 28193
+ 2161 28579
+ 133 28196
+ 6054 28581
= 28582 28124
= 28581 0
+ 118 28192
+ 0 28585
+ 133 28195
+ 8 28587
= 28588 11
= 28587 0
+ 118 12628
+ 28076 28591
+ 133 6062
+ 23136 28593
= 28594 28108
spec 14985 12628 14986
refl 28592
law 28597
subst 28595 28591 28531 28596 28598
+ 133 28108
+ 23136 134
= 28600 28601
spec 14966 28076 14967
spec 28602 12628 28603
subst 28590 28592 28532 28599 28604
refl 28586
law 28606
subst 28589 28585 28532 28605 28607
spec 14907 28192 14973
subst 28584 28586 28533 28608 28609
refl 28580
law 28611
subst 28583 28579 28533 28610 28612
+ 28426 0
+ 6054 134
= 28614 28615
+ 6059 8
+ 28617 0
= 28618 28554
all 28619
spec 26 2161 3739
spec 28620 118 28621
spec 28616 28193 28622
subst 28530 28580 28534 28613 28623
subst 28530 28534 28478 28578 28624
refl 28526
law 28626
subst 28529 28525 28478 28625 28627
+ 28427 0
+ 21946 28614
= 28629 28630
spec 28131 28077 28132
spec 28631 28193 28632
subst 28475 28526 28479 28628 28633
subst 28475 28479 28433 28524 28634
refl 28471
law 28636
subst 28474 28470 28433 28635 28637
+ 28428 0
+ 20 28629
= 28639 28640
spec 14475 28078 14476
spec 28641 28193 28642
subst 28430 28471 28434 28638 28643
subst 28430 28434 28082 28469 28644
+ 28079 26946
+ 28428 28068
= 28647 28639
= 28068 0
* 28186 0
* 28189 8
= 28651 0
* 28185 0
+ 61 28653
* 28188 8
+ 413 28655
= 28656 0
+ 0 28653
+ 8 28655
= 28659 11
= 28655 0
* 21926 0
+ 28662 2607
* 21919 8
+ 28664 6105
= 28665 0
+ 28076 2607
+ 23136 6105
= 28668 28108
refl 28667
law 28670
subst 28669 2607 12628 22460 28671
= 28665 23101
= 28664 0
* 133 12628
* 409 6062
= 28676 0
* 15287 409
* 2161 0
* 8 2607
= 28679 28680
spec 91 133 22453
spec 28681 409 28682
* 11773 409
* 11429 549
= 28685 19157
= 2607 12628
spec 72 133 3739
spec 28687 0 28688
refl 28684
law 28690
subst 28686 11773 15287 28689 28691
= 0 28685
spec 22821 0 22822
spec 22406 409 28694
subst 28693 28684 28675 28695 28691
subst 28677 28684 28678 28692 28696
subst 28677 28678 28076 28683 28697
* 133 2607
* 409 6105
= 28700 2607
refl 28699
law 28702
subst 28701 2607 12628 22460 28703
spec 23309 0 23310
subst 28674 28699 28675 28704 28705
subst 28674 28675 28076 28698 28706
refl 28663
law 28708
subst 28673 28662 28076 28707 28709
subst 28666 28667 28192 28672 28710
* 28188 0
+ 23307 19139
= 28712 28713
* 28334 0
+ 23333 65
= 28715 28716
all 28717
spec 86 21926 3739
spec 28718 409 28719
spec 28714 0 28720
subst 28661 28663 28192 28711 28721
refl 28658
law 28723
subst 28660 28653 28192 28722 28724
+ 0 28655
= 28656 28726
refl 28654
law 28728
subst 28727 61 0 14759 28729
subst 28657 28658 28193 28725 28730
* 28189 0
+ 61 28712
= 28732 28733
spec 11097 28185 11098
spec 28734 0 28735
subst 28652 28654 28193 28731 28736
= 28068 70
subst 28738 26370 28186 28410 28071
subst 28649 28650 28193 28737 28739
refl 28646
law 28741
subst 28648 26946 28193 28740 28742
+ 0 28068
= 28074 28744
= 28065 0
= 28065 12561
= 28064 0
= 28064 76
refl 28061
law 28750
subst 28749 26370 28186 28410 28751
subst 28748 28219 28086 28258 28752
refl 28062
law 28754
subst 28747 28061 28086 28753 28755
subst 28746 28111 28079 28143 28756
+ 28062 26946
refl 28758
law 28759
subst 28745 28062 28079 28757 28760
subst 28075 28646 28425 28743 28761
subst 28075 28425 28082 28645 28762
subst 28075 28082 28055 28424 28763
subst 28067 26946 20 28073 28764
subst 28060 28062 549 28063 28765
mp 28056 28057 28766
intro 28767
mp 28053 3739 28768
intro 28769
gen 28770
mp 28048 3739 28771
intro 28772
dne 28773
mp 28045 3739 28774
intro 28775
gen 28776
mp 818 28040 28777
intro 28778
dne 28779
mp 832 28034 28780
intro 28781
intro 28782
intro 28783
gen 28784
gen 28785
gen 28786
gen 28787
gen 28788
mp 842 28027 28789
intro 28790
* 1006 2460
+ 118 28792
= 28793 0
* 0 6069
* 118 118
* 20 28796
* 0 28797
+ 20 6069
+ 8 28799
+ 28798 28800
+ 28795 28801
+ 21916 28802
+ 70 28803
* 8 2460
+ 28805 118
* 28806 510
+ 28807 20
= 0 28808
= 28808 0
+ 28798 28799
+ 28795 28811
+ 21916 28812
+ 70 28813
+ 28814 8
* 8 14318
* 133 133
* 118 28817
* 8 28818
+ 118 14318
+ 28819 28820
+ 28816 28821
+ 21957 28822
+ 6067 28823
+ 28824 20
= 28825 0
+ 28813 8
+ 70 28827
+ 28823 20
+ 6067 28829
= 28830 11644
= 28829 0
+ 28812 8
+ 21916 28833
+ 28822 20
+ 21957 28835
= 28836 21986
= 28835 0
+ 28811 8
+ 28795 28839
+ 28821 20
+ 28816 28841
+ 28816 0
= 28842 28843
= 28841 0
+ 28799 8
+ 28798 28846
+ 28820 20
+ 28819 28848
+ 28819 0
= 28849 28850
= 28848 0
+ 8 6069
+ 20 28853
spec 14904 6069 14910
+ 20 22642
+ 14318 20
+ 118 28857
= 28858 119
+ 0 14318
= 14320 28860
spec 18 6069 3739
spec 28861 8 28862
refl 28856
law 28864
subst 28859 22642 28853 28863 28865
+ 28820 0
+ 118 14320
= 28867 28868
spec 15015 6069 15016
spec 28869 8 28870
subst 28852 28856 28854 28866 28871
subst 28852 28854 28800 28855 28872
refl 28847
law 28874
subst 28851 28846 28800 28873 28875
+ 28821 0
+ 28819 28867
= 28877 28878
* 133 3521
* 20 28880
+ 28881 8
+ 28882 0
+ 28881 11
= 28883 28884
all 28885
spec 26 28798 3739
spec 28886 28799 28887
spec 28879 8 28888
subst 28845 28847 28801 28876 28889
refl 28840
law 28891
subst 28844 28839 28801 28890 28892
+ 28822 0
+ 28816 28877
= 28894 28895
* 20 21926
+ 28897 8
+ 28898 0
+ 28897 11
= 28899 28900
all 28901
spec 26 28795 3739
spec 28902 28811 28903
spec 28896 8 28904
subst 28838 28840 28802 28893 28905
refl 28834
law 28907
subst 28837 28833 28802 28906 28908
+ 28823 0
+ 21957 28894
= 28910 28911
spec 22361 28812 22362
spec 28912 8 28913
subst 28832 28834 28803 28909 28914
refl 28828
law 28916
subst 28831 28827 28803 28915 28917
+ 28824 0
+ 6067 28910
= 28919 28920
spec 23563 28813 23564
spec 28921 8 28922
subst 28826 28828 28804 28918 28923
= 28808 45
= 28807 0
+ 28795 20
+ 70 28927
+ 57 118
* 28928 28929
+ 28816 118
+ 6067 28931
* 28932 28363
= 28933 0
+ 70 21916
+ 28935 28812
+ 6067 21957
+ 28937 0
+ 6067 21986
= 28938 28939
spec 23563 21916 23564
spec 28940 28812 28941
* 70 28929
* 28927 28929
+ 28943 28944
* 6067 28363
* 28931 28363
+ 28946 28947
= 28948 0
+ 28935 28944
+ 28937 28947
= 28951 28938
= 28947 0
+ 28795 28798
+ 28954 28799
+ 28816 28819
+ 28956 0
+ 28816 28850
= 28957 28958
spec 28902 28798 28903
spec 28959 28799 28960
* 28795 28929
* 20 28929
+ 28962 28963
* 28816 28363
* 118 28363
+ 28965 28966
= 28967 0
+ 28954 28963
+ 28956 28966
= 28970 28957
= 28966 0
+ 11753 6069
+ 11755 14318
= 28974 28860
refl 28973
law 28976
subst 28975 11753 20 11764 28977
spec 11771 118 11778
subst 28972 28973 28799 28978 28979
refl 28969
law 28981
subst 28971 28963 28799 28980 28982
+ 0 28966
= 28967 28984
= 28965 0
* 28795 57
* 28795 118
+ 28987 28988
* 28816 57
* 28816 133
+ 28990 28991
= 28992 0
+ 28795 28988
+ 28816 28991
= 28995 28843
= 28991 0
* 6069 118
* 0 28998
* 14318 133
* 8 29000
= 29001 65
* 14318 0
* 118 11773
= 29003 29004
spec 6098 118 6099
spec 29005 118 29006
refl 28999
law 29008
subst 29002 28998 28797 29007 29009
* 28816 0
* 8 29003
= 29011 29012
spec 91 6069 22453
spec 29013 118 29014
subst 28997 28999 28798 29010 29015
refl 28994
law 29017
subst 28996 28988 28798 29016 29018
+ 0 28991
= 28992 29020
spec 59 28795 3739
refl 28989
law 29023
subst 29021 28987 28795 29022 29024
subst 28993 28994 28954 29019 29025
* 28816 254
+ 28990 29011
= 29027 29028
* 28897 11
* 28897 8
* 28897 0
+ 29031 29032
= 29030 29033
all 29034
spec 80 28795 3739
spec 29035 57 29036
spec 29029 118 29037
subst 28986 28989 28954 29026 29038
refl 28964
law 29040
subst 28985 28962 28954 29039 29041
subst 28968 28969 28955 28983 29042
* 28931 0
+ 29011 638
= 29044 29045
* 28898 0
+ 29032 65
= 29047 29048
all 29049
spec 86 28795 3739
spec 29050 20 29051
spec 29046 28929 29052
subst 28953 28964 28955 29043 29053
subst 28953 28955 28812 28961 29054
refl 28950
law 29056
subst 28952 28944 28812 29055 29057
+ 0 28947
= 28948 29059
= 28946 0
* 70 57
+ 29062 22590
* 6067 57
+ 29064 22593
= 29065 0
+ 70 22590
+ 6067 22593
= 29068 11644
refl 29067
law 29070
subst 29069 22590 21916 22634 29071
+ 0 22593
= 29065 29073
spec 59 70 3739
refl 29063
law 29076
subst 29074 29062 70 29075 29077
subst 29066 29067 28935 29072 29078
* 6067 254
+ 29064 22630
= 29080 29081
spec 23524 57 23525
spec 29082 118 29083
subst 29061 29063 28935 29079 29084
refl 28945
law 29086
subst 29060 28943 28935 29085 29087
subst 28949 28950 28936 29058 29088
* 28932 0
+ 22630 29044
= 29090 29091
spec 22646 28927 22647
spec 29092 28929 29093
subst 28934 28945 28936 29089 29094
subst 28934 28936 28814 28942 29095
* 28928 292
* 28932 510
= 29098 29090
+ 118 57
spec 14985 57 14986
= 0 28384
= 28384 0
s 18781
= 28388 199
add0 118
law 29106
refl 29104
law 29108
subst 29105 18781 118 29107 29109
addS 118 1
law 29111
subst 29103 29104 292 29110 29112
refl 29100
law 29114
subst 29102 29100 292 29113 29115
subst 11630 29100 28929 29101 29116
refl 29097
law 29118
subst 29099 292 28929 29117 29119
* 0 510
= 28807 29121
= 28806 0
+ 70 28795
+ 29124 20
+ 6067 28816
+ 29126 0
+ 6067 28843
= 29127 29128
spec 23563 28795 23564
spec 29129 20 29130
= 28806 11749
= 28805 0
* 0 28853
* 8 28
+ 6067 65
= 29135 29136
spec 79 8 28276
spec 29137 6069 29138
= 28805 65
= 2460 0
= 2460 45
= 11773 15287
spec 72 118 3739
spec 29143 20 29144
refl 798
law 29146
subst 29142 374 6069 29145 29147
subst 29141 22642 28853 28863 29148
refl 801
law 29150
subst 29140 798 28853 29149 29151
subst 29133 29134 29124 29139 29152
refl 802
law 29154
subst 29132 801 29124 29153 29155
subst 29123 29125 28928 29131 29156
refl 803
law 29158
subst 29122 802 28928 29157 29159
subst 28926 29097 28930 29120 29160
subst 28926 28930 28814 29096 29161
refl 804
law 29163
subst 28925 803 28814 29162 29164
subst 28810 28815 28804 28924 29165
subst 28809 804 28804 29166 29164
+ 28798 28853
+ 28795 29168
+ 21916 29169
+ 70 29170
+ 20 29171
+ 20 14318
+ 28819 29173
+ 28816 29174
+ 21957 29175
+ 6067 29176
+ 118 29177
= 29178 0
+ 20 29170
+ 70 29180
+ 118 29176
+ 6067 29182
= 29183 11644
= 29182 0
+ 20 29169
+ 21916 29186
+ 118 29175
+ 21957 29188
= 29189 21986
= 29188 0
+ 20 29168
+ 28795 29192
+ 118 29174
+ 28816 29194
= 29195 28843
= 29194 0
+ 28798 28854
+ 118 29173
+ 28819 29199
= 29200 28850
refl 29198
law 29202
subst 29201 28854 28800 28855 29203
+ 118 28850
+ 28819 119
= 29205 29206
spec 14908 28798 14909
spec 29207 28853 29208
subst 29197 29198 28801 29204 29209
refl 29193
law 29211
subst 29196 29192 28801 29210 29212
+ 118 28843
+ 28816 119
= 29214 29215
spec 14908 28795 14909
spec 29216 29168 29217
subst 29191 29193 28802 29213 29218
refl 29187
law 29220
subst 29190 29186 28802 29219 29221
+ 118 21986
+ 21957 119
= 29223 29224
spec 14908 21916 14909
spec 29225 29169 29226
subst 29185 29187 28803 29222 29227
refl 29181
law 29229
subst 29184 29180 28803 29228 29230
+ 118 11644
+ 6067 119
= 29232 29233
spec 14908 70 14909
spec 29234 29170 29235
subst 29179 29181 28804 29231 29236
= 28793 119
= 28792 0
+ 0 6084
+ 57 29240
* 29241 28853
+ 8 16388
+ 57 29243
* 29244 29173
= 29245 0
+ 21916 28954
+ 70 29247
+ 28853 29248
+ 21957 28956
+ 6067 29250
+ 29173 29251
= 29252 0
+ 28798 6069
+ 28795 29254
+ 21916 29255
+ 70 29256
+ 8 29257
+ 28819 14318
+ 28816 29259
+ 21957 29260
+ 6067 29261
+ 20 29262
= 29263 0
+ 8 29256
+ 70 29265
+ 20 29261
+ 6067 29267
= 29268 11644
= 29267 0
+ 8 29255
+ 21916 29271
+ 20 29260
+ 21957 29273
= 29274 21986
= 29273 0
+ 8 29254
+ 28795 29277
+ 20 29259
+ 28816 29279
= 29280 28843
+ 20 28850
+ 28819 28
= 29282 29283
spec 14460 28798 14461
spec 29284 6069 29285
refl 29278
law 29287
subst 29281 29277 29168 29286 29288
+ 20 28843
+ 28816 28
= 29290 29291
spec 14460 28795 14461
spec 29292 29254 29293
subst 29276 29278 29169 29289 29294
refl 29272
law 29296
subst 29275 29271 29169 29295 29297
+ 20 21986
+ 21957 28
= 29299 29300
spec 14460 21916 14461
spec 29301 29255 29302
subst 29270 29272 29170 29298 29303
refl 29266
law 29305
subst 29269 29265 29170 29304 29306
+ 20 11644
+ 6067 28
= 29308 29309
spec 14460 70 14461
spec 29310 29256 29311
subst 29264 29266 29171 29307 29312
+ 6069 29248
+ 8 29314
+ 14318 29251
+ 20 29316
= 29317 28
= 29316 0
+ 6069 29247
+ 70 29320
+ 14318 29250
+ 6067 29322
= 29323 11644
= 29322 0
+ 6069 28954
+ 21916 29326
+ 14318 28956
+ 21957 29328
= 29329 21986
= 29328 0
+ 6069 28798
+ 28795 29332
+ 14318 28819
+ 28816 29334
= 29335 28843
spec 28861 28798 28862
refl 29333
law 29338
subst 29336 29332 29254 29337 29339
+ 14318 28843
+ 28816 14320
= 29341 29342
+ 21926 11
+ 21926 0
+ 8 29345
= 29344 29346
all 29347
spec 37 6069 3739
spec 29348 28795 29349
spec 29343 28798 29350
subst 29331 29333 29255 29340 29351
refl 29327
law 29353
subst 29330 29326 29255 29352 29354
+ 14318 21986
+ 21957 14320
= 29356 29357
spec 29348 21916 29349
spec 29358 28954 29359
subst 29325 29327 29256 29355 29360
refl 29321
law 29362
subst 29324 29320 29256 29361 29363
+ 14318 11644
+ 6067 14320
= 29365 29366
spec 29348 70 29349
spec 29367 29247 29368
subst 29319 29321 29257 29364 29369
refl 29315
law 29371
subst 29318 29314 29257 29370 29372
+ 29173 0
+ 20 14320
= 29374 29375
spec 14475 6069 14476
spec 29376 29248 29377
subst 29253 29315 29258 29373 29378
subst 29253 29258 29171 29313 29379
* 57 28853
* 29240 28853
+ 29381 29382
* 57 29173
* 29243 29173
+ 29384 29385
= 29386 0
+ 28853 29382
+ 29173 29385
= 29389 29374
= 29385 0
+ 21916 28798
+ 29124 29392
+ 21957 28819
+ 29126 29394
= 29395 0
+ 28795 29392
+ 70 29397
+ 28816 29394
+ 6067 29399
= 29400 11644
+ 28816 21986
+ 21957 28843
= 29402 29403
+ 28897 0
+ 8 29405
= 28900 29406
all 29407
spec 37 28795 3739
spec 29408 21916 29409
spec 29404 28798 29410
refl 29398
law 29412
subst 29401 29397 29247 29411 29413
spec 29129 29392 29130
subst 29396 29398 29248 29414 29415
* 6084 28853
+ 29134 29417
* 8 29173
* 16388 29173
+ 29419 29420
= 29421 0
+ 29124 29417
+ 29126 29420
= 29424 29127
= 29420 0
* 6084 8
* 6084 6069
+ 29427 29428
* 16388 20
* 16388 14318
+ 29430 29431
= 29432 0
+ 21916 29428
+ 21957 29431
= 29435 21986
= 29431 0
* 118 6069
* 0 29438
* 133 14318
* 8 29440
= 29441 65
= 29440 0
* 374 118
* 2459 133
= 29445 15287
refl 29444
law 29447
subst 29446 374 6069 29145 29448
= 0 29445
* 2459 0
* 133 638
= 29451 29452
spec 22407 20 22408
spec 29453 118 29454
subst 29450 29444 29438 29455 29448
subst 29443 29444 28998 29449 29456
subst 29443 28998 28797 29007 29457
refl 29439
law 29459
subst 29442 29438 28797 29458 29460
* 16388 0
* 8 11773
= 29462 29463
spec 91 118 22453
spec 29464 6069 29465
subst 29437 29439 28798 29461 29466
refl 29434
law 29468
subst 29436 29428 28798 29467 29469
+ 0 29431
= 29432 29471
= 29430 0
* 0 154
* 8 152
= 29475 65
spec 29143 8 29144
refl 29474
law 29478
subst 29476 154 14309 29477 29479
spec 29464 8 29465
subst 29473 29474 21916 29480 29481
refl 29429
law 29483
subst 29472 29427 21916 29482 29484
subst 29433 29434 29392 29470 29485
* 16388 28
+ 29430 29462
= 29487 29488
* 19146 11
* 19146 8
* 19146 0
+ 29491 29492
= 29490 29493
all 29494
spec 80 6084 3739
spec 29495 8 29496
spec 29489 6069 29497
subst 29426 29429 29392 29486 29498
refl 29423
law 29500
subst 29425 29417 29392 29499 29501
+ 0 29420
= 29421 29503
refl 29418
law 29505
subst 29504 29134 29124 29139 29506
subst 29422 29423 29393 29502 29507
* 29243 0
+ 65 29462
= 29509 29510
spec 85 6084 28301
spec 29511 28853 29512
subst 29391 29418 29393 29508 29513
subst 29391 29393 29248 29416 29514
refl 29388
law 29516
subst 29390 29382 29248 29515 29517
+ 0 29385
= 29386 29519
= 29384 0
+ 413 14363
* 57 14318
+ 3311 29523
= 29524 0
+ 8 14363
+ 20 29523
= 29527 28
spec 62 6069 3739
refl 29526
law 29530
subst 29528 14363 6069 29529 29531
+ 0 29523
= 29524 29533
refl 29522
law 29535
subst 29534 413 8 14492 29536
subst 29525 29526 28853 29532 29537
* 57 28
+ 3311 61
= 29539 29540
spec 11066 8 11067
spec 29541 6069 29542
subst 29521 29522 28853 29538 29543
refl 29383
law 29545
subst 29520 29381 28853 29544 29546
subst 29387 29388 29249 29518 29547
* 29244 0
+ 61 29509
= 29549 29550
spec 11097 29240 11098
spec 29551 28853 29552
subst 29246 29383 29249 29548 29553
subst 29246 29249 29171 29380 29554
* 29241 798
* 29244 2460
= 29557 29549
refl 29556
law 29559
subst 29558 798 28853 29149 29560
* 0 2460
= 28792 29562
= 1006 0
+ 29240 57
+ 29243 57
= 29566 0
+ 57 6084
+ 0 29568
spec 14736 6084 14738
+ 6084 57
+ 0 29571
+ 16388 57
+ 8 29573
= 29574 11
+ 16388 0
+ 0 16388
= 29576 29577
spec 18 6084 3739
spec 29578 57 29579
refl 29572
law 29581
subst 29575 29571 29568 29580 29582
+ 29243 0
+ 8 29576
= 29584 29585
spec 25 6084 14829
spec 29586 57 29587
subst 29567 29572 29569 29583 29588
subst 29567 29569 29241 29570 29589
s 29240
= 0 29566
+ 29240 1
s 29593
+ 29243 1
s 29595
= 29596 199
add0 29240
law 29598
refl 29594
law 29600
subst 29597 29593 29240 29599 29601
addS 29240 1
law 29603
subst 29567 29594 29591 29602 29604
refl 29565
law 29606
subst 29592 29565 29591 29605 29607
= 1006 199
= 909 0
* 28929 0
* 28363 8
= 29612 0
+ 61 638
+ 413 2469
= 29615 0
+ 0 638
+ 8 2469
= 29618 11
spec 29143 0 29144
refl 29617
law 29621
subst 29619 638 6084 29620 29622
+ 0 2469
= 29615 29624
refl 29614
law 29626
subst 29625 61 0 14759 29627
subst 29616 29617 29240 29623 29628
* 28363 0
+ 61 11773
= 29630 29631
spec 11097 118 11098
spec 29632 0 29633
subst 29613 29614 29240 29629 29634
= 909 70
refl 331
law 29637
subst 29636 292 28929 29117 29638
subst 29610 29611 29240 29635 29639
refl 797
law 29641
subst 29609 331 29240 29640 29642
subst 29564 29591 29565 29608 29643
subst 29564 29565 29241 29590 29644
refl 799
law 29646
subst 29563 797 29241 29645 29647
subst 29239 29556 29242 29561 29648
subst 29239 29242 29171 29555 29649
refl 800
law 29651
subst 29238 799 29171 29650 29652
subst 28794 29172 28804 29237 29653
subst 28794 28804 804 29167 29654
gen 29655
gen 29656
gen 29657
gen 29658
mp 809 28791 29659
intro 29660
imp 348 27627
all 29662
imp 29663 95
all 29664
imp 29665 95
imp 210 29666
all 29667
spec 29667 0 3739
spec 98 0 3739
mp 98 29669 29670
intro 29671
imp 330 27627
all 29673
imp 29674 95
all 29675
imp 29676 95
imp 240 29677
imp 29667 29678
all 29679
imp 1353 787
all 29681
imp 29682 95
all 29683
imp 29684 95
imp 103 29685
ind 29667
s 12464
* 29688 0
* 434 1
s 29690
= 29689 29691
imp 29692 95
all 29693
imp 29694 95
imp 1353 29695
all 29696
spec 29683 1 3739
imp 103 192
imp 614 29699
spec 4030 1 4032
spec 29700 0 29701
mp 1353 29702 3739
mp 103 29703 6624
mp 186 4001 29704
intro 29705
dne 29706
intro 29707
gen 29708
mp 29697 29698 29709
intro 29710
intro 29711
mp 29686 29687 29712
spec 26905 8 26906
mp 108 29714 26908
mp 240 29715 3739
mp 210 3739 29716
* 26401 20
s 29718
= 27637 29719
imp 29720 95
all 29721
imp 29722 95
imp 18583 29723
all 29724
imp 29725 95
all 29726
imp 29727 95
* 741 8
= 29729 27826
imp 29730 95
all 29731
imp 29732 95
imp 29733 95
all 29734
* 862 8
= 29736 27837
imp 29737 95
all 29738
imp 29739 95
imp 29740 95
all 29741
imp 29742 95
imp 373 29743
imp 11416 29744
imp 26399 29745
imp 12010 29746
imp 12454 26449
imp 319 29748
all 29749
* 1025 8
s 27862
= 29751 29752
imp 29753 95
all 29754
imp 29755 95
imp 29756 95
all 29757
imp 29758 95
imp 240 29759
imp 16826 29760
imp 29750 29761
imp 26445 29762
all 29763
= 254 512
imp 29765 95
all 29766
imp 29767 95
= 65 473
imp 29769 95
all 29770
imp 29771 95
imp 725 29772
imp 319 29773
all 29774
* 1057 8
* 25722 0
s 29777
= 29776 29778
imp 29779 95
all 29780
imp 29781 95
imp 29782 95
all 29783
imp 29784 95
imp 240 29785
imp 736 29786
imp 29775 29787
imp 29768 29788
all 29789
all 29790
spec 757 118 3739
spec 29791 20 29792
spec 29764 20 29793
spec 29747 8 29794
mp 721 29795 3739
mp 732 29796 3739
mp 11412 29797 11454
mp 1078 29798 3739
= 10 471
imp 29800 95
all 29801
imp 29802 95
* 27967 20
s 29804
= 27995 29805
imp 29806 95
all 29807
imp 29808 95
imp 29803 29809
all 29810
imp 29811 95
all 29812
imp 29813 95
= 10 550
imp 29815 95
all 29816
imp 29817 95
* 26658 0
* 26689 20
s 29820
= 29819 29821
imp 29822 95
all 29823
imp 29824 95
imp 29818 29825
all 29826
imp 29827 95
all 29828
imp 29829 95
* 133 29805
+ 29831 20
* 27967 29832
s 29833
= 27995 29834
imp 29835 95
all 29836
imp 29837 95
imp 29803 29838
all 29839
* 20 27826
+ 29841 0
spec 29828 29842 3739
* 1057 0
= 29844 8
imp 29845 95
all 29846
imp 29847 95
s 28068
* 27686 29849
* 118 29849
+ 29851 8
* 26401 29852
s 29853
= 0 29834
* 27967 0
s 29856
* 133 29857
+ 29858 0
* 27967 29859
s 29860
* 27969 29857
= 29861 29862
* 26689 0
s 29864
* 8 29865
+ 29866 0
* 26689 29867
s 29868
* 26689 8
s 29870
* 29871 29865
= 29869 29872
all 29873
spec 768 26401 3739
spec 29874 118 29875
spec 29863 8 29876
refl 29854
law 29878
subst 29855 29854 29850 29877 29879
imp 2550 95
* 27969 29805
= 27995 29882
imp 29883 95
all 29884
imp 29885 95
* 26689 409
s 29887
= 29844 29888
imp 29889 95
all 29890
imp 29891 95
* 29888 8
= 29844 29893
imp 29894 95
all 29895
imp 29896 95
imp 29892 29897
= 27919 20
imp 29899 95
all 29900
imp 29901 95
= 27919 75
imp 29903 95
all 29904
imp 29905 95
imp 29902 29906
all 29907
* 199 549
s 29909
spec 649 29910 3739
spec 29908 27686 29911
spec 29898 29849 29912
= 29819 29888
imp 29914 95
all 29915
imp 29916 95
imp 12014 29917
spec 29918 0 3739
spec 216 0 3739
spec 215 133 29920
spec 652 0 3739
spec 651 133 29922
mp 29803 29923 3739
mp 17689 29921 29924
mp 29881 29925 3739
mp 2468 29919 29926
mp 27999 29913 29927
mp 29886 3739 29928
intro 29929
* 26689 118
s 29931
* 29888 29932
= 29819 29933
imp 29934 95
all 29935
imp 29936 95
subst 2757 0 133 3739 12722
* 550 473
s 29939
* 29940 0
= 29941 8
imp 29942 95
all 29943
imp 29944 95
* 29849 27686
= 0 29882
* 27969 0
* 0 27969
= 29948 29949
spec 72 27686 3739
spec 29950 29849 29951
refl 29850
law 29953
subst 29947 29850 29946 29952 29954
* 25692 0
= 29956 29805
imp 29957 95
all 29958
imp 29959 95
= 29941 29932
imp 29961 95
all 29962
imp 29963 95
* 29932 8
= 29941 29965
imp 29966 95
all 29967
imp 29968 95
imp 29964 29969
* 513 502
s 29971
* 29972 0
= 29973 20
imp 29974 95
all 29975
imp 29976 95
= 29973 75
imp 29978 95
all 29979
imp 29980 95
imp 29977 29981
all 29982
spec 649 25663 3739
spec 29983 29849 29984
spec 29970 27686 29985
* 25663 20
= 29987 29849
spec 29958 20 3739
mp 29988 29989 3739
intro 29990
mp 29960 29986 29991
subst 29945 29946 29850 29955 29992
subst 29937 133 0 29938 29993
mp 29886 3739 29994
intro 29995
mp 29881 29930 29996
intro 29997
dne 29998
subst 29848 29850 29854 29880 29999
intro 30000
gen 30001
mp 29840 29843 30002
intro 30003
mp 29830 3739 30004
intro 30005
gen 30006
mp 29732 3739 30007
intro 30008
dne 30009
mp 29814 3739 30010
intro 30011
gen 30012
mp 29735 29799 30013
intro 30014
dne 30015
mp 29728 3739 30016
intro 30017
gen 30018
mp 29665 29717 30019
intro 30020
dne 30021
intro 30022
intro 30023
gen 30024
mp 29680 29713 30025
mp 29668 29672 30026
intro 30027
intro 30028
gen 30029
gen 30030
mp 796 29661 30031
intro 30032
* 20 2663
+ 30034 8
* 118 30035
s 30036
= 30037 0
* 20 20
* 8 30039
* 0 30040
+ 30041 14312
+ 57 30042
s 374
* 30044 2663
= 0 30045
= 30045 0
+ 57 6067
+ 57 6124
* 30048 30049
+ 57 6069
+ 57 14309
* 30051 30052
= 30053 0
+ 30041 6067
+ 30049 30055
* 8 28797
+ 30057 6069
+ 30052 30058
= 30059 0
+ 6124 30055
+ 57 30061
+ 14309 30058
+ 57 30063
= 30064 254
+ 30057 0
+ 14309 30066
+ 30057 14314
= 30067 30068
+ 15628 11
+ 15628 0
+ 8 30071
= 30070 30072
all 30073
spec 37 6124 3739
spec 30074 30041 30075
spec 30069 6067 30076
refl 30062
law 30078
subst 30065 30061 30042 30077 30079
+ 30052 0
+ 57 14314
= 30081 30082
spec 10642 6124 10643
spec 30083 30055 30084
subst 30060 30062 30043 30080 30085
* 57 30049
* 6067 30049
+ 30087 30088
* 57 30052
* 6069 30052
+ 30090 30091
= 30092 0
+ 30049 30088
+ 30052 30091
= 30095 30081
= 30091 0
+ 6067 30041
spec 11647 30041 11648
* 6067 6124
+ 29064 30100
* 6069 57
* 6069 14309
+ 30102 30103
= 30104 0
+ 6067 30100
+ 6069 30103
= 30107 11645
= 30103 0
* 0 30039
* 8 30110
* 8 28796
* 20 30112
= 30113 0
* 70 30039
spec 22632 30039 22633
* 65 30039
* 75 28796
* 0 28796
= 30118 30119
refl 30117
law 30121
subst 30120 65 70 22675 30122
= 0 30118
spec 90 30039 22680
subst 30124 30117 30111 30125 30122
subst 30114 30117 30115 30123 30126
subst 30114 30115 30041 30116 30127
* 20 6124
* 8 30129
* 118 14309
* 20 30131
= 30132 76
= 30131 0
* 6124 20
* 14309 0
* 8 638
= 30136 30137
spec 91 20 22453
spec 30138 20 30139
* 76 20
* 154 118
= 30142 6084
refl 30141
law 30144
subst 30143 76 6124 14351 30145
= 0 30142
spec 6098 0 6099
spec 6075 20 30148
subst 30147 30141 30129 30149 30145
subst 30134 30141 30135 30146 30150
subst 30134 30135 30110 30140 30151
refl 30130
law 30153
subst 30133 30129 30110 30152 30154
spec 6072 6124 6078
subst 30109 30130 30111 30155 30156
subst 30109 30111 30041 30128 30157
refl 30106
law 30159
subst 30108 30100 30041 30158 30160
+ 0 30103
= 30104 30162
spec 59 6067 3739
refl 30101
law 30165
subst 30163 29064 6067 30164 30166
subst 30105 30106 30098 30161 30167
* 6069 254
+ 30102 6070
= 30169 30170
* 14318 11
* 14318 8
+ 30173 29003
= 30172 30174
all 30175
spec 80 6067 3739
spec 30176 57 30177
spec 30171 6124 30178
subst 30097 30101 30098 30168 30179
subst 30097 30098 30055 30099 30180
refl 30094
law 30182
subst 30096 30088 30055 30181 30183
+ 0 30091
= 30092 30185
= 30090 0
* 57 6124
+ 255 30188
* 57 14309
+ 255 30190
= 30191 0
+ 57 30188
+ 57 30190
= 30194 254
spec 62 6124 3739
refl 30193
law 30197
subst 30195 30188 6124 30196 30198
+ 0 30190
= 30191 30200
refl 30189
law 30202
subst 30201 255 57 11050 30203
subst 30192 30193 30049 30199 30204
spec 11062 6124 11068
subst 30187 30189 30049 30205 30206
refl 30089
law 30208
subst 30186 30087 30049 30207 30209
subst 30093 30094 30056 30184 30210
* 30051 0
+ 61 6070
= 30212 30213
spec 11097 6067 11098
spec 30214 30049 30215
subst 30054 30089 30056 30211 30216
subst 30054 30056 30043 30086 30217
* 30048 759
* 30051 2663
= 30220 30212
= 2663 0
+ 6124 57
+ 0 14309
= 14314 30224
spec 18 6124 3739
spec 30225 57 30226
s 6124
+ 14309 57
= 0 30229
= 30229 0
+ 6124 1
s 30232
+ 14309 1
s 30234
= 30235 199
add0 6124
law 30237
refl 30233
law 30239
subst 30236 30232 6124 30238 30240
addS 6124 1
law 30242
subst 30231 30233 30228 30241 30243
refl 30223
law 30245
subst 30230 30223 30228 30244 30246
= 2663 199
refl 759
law 30249
subst 30248 76 6124 14351 30250
subst 30222 30228 30223 30247 30251
subst 30222 30223 30049 30227 30252
refl 30219
law 30254
subst 30221 759 30049 30253 30255
* 0 2663
= 30045 30257
= 30044 0
+ 6067 57
spec 11647 57 11648
s 6067
+ 6069 57
= 0 30263
= 30263 0
+ 6067 1
s 30266
+ 6069 1
s 30268
= 30269 199
add0 6067
law 30271
refl 30267
law 30273
subst 30270 30266 6067 30272 30274
addS 6067 1
law 30276
subst 30265 30267 30262 30275 30277
refl 30260
law 30279
subst 30264 30260 30262 30278 30280
= 30044 199
refl 764
law 30283
subst 30282 75 6067 6087 30284
subst 30259 30262 30260 30281 30285
subst 30259 30260 30048 30261 30286
refl 765
law 30288
subst 30258 764 30048 30287 30289
subst 30047 30219 30050 30256 30290
subst 30047 30050 30043 30218 30291
subst 30046 765 30043 30292 30289
+ 30042 57
+ 14309 6069
+ 30057 30295
+ 30296 57
= 30297 0
+ 57 14312
+ 30041 30299
+ 30057 254
+ 57 30066
= 30301 30302
* 20 28818
+ 30304 11
+ 30304 0
+ 8 30306
= 30305 30307
all 30308
spec 37 30041 3739
spec 30309 57 30310
spec 30303 14312 30311
+ 14312 57
+ 30041 30313
+ 30295 57
+ 30057 30315
= 30316 30066
= 30315 0
+ 6124 30048
+ 14309 254
= 30320 30082
spec 30074 57 30075
spec 30321 6067 30322
+ 6124 30260
+ 14309 30263
= 30325 14314
refl 30324
law 30327
subst 30326 30260 30048 30261 30328
+ 30295 0
= 30330 14316
+ 15628 8
+ 30332 0
= 30333 30070
all 30334
spec 26 6124 3739
spec 30335 6067 30336
spec 30331 57 30337
subst 30318 30324 30319 30329 30338
subst 30318 30319 30299 30323 30339
refl 30314
law 30341
subst 30317 30313 30299 30340 30342
+ 30296 0
+ 30057 30330
= 30344 30345
+ 30304 8
+ 30347 0
= 30348 30305
all 30349
spec 26 30041 3739
spec 30350 14312 30351
spec 30346 57 30352
subst 30298 30314 30300 30343 30353
subst 30298 30300 30043 30312 30354
s 30042
= 0 30297
+ 30042 1
s 30358
+ 30296 1
s 30360
= 30361 199
add0 30042
law 30363
refl 30359
law 30365
subst 30362 30358 30042 30364 30366
addS 30042 1
law 30368
subst 30298 30359 30356 30367 30369
refl 30294
law 30371
subst 30357 30294 30356 30370 30372
= 30037 199
= 30036 0
* 0 6067
+ 30376 8
+ 0 30377
* 20 30378
* 8 6069
+ 30380 20
+ 8 30381
* 118 30382
= 30383 0
* 20 30377
+ 76 30385
* 118 30381
+ 154 30387
= 30388 0
+ 6124 30385
+ 14309 30387
= 30391 14314
= 30387 0
* 20 30376
+ 30394 75
* 118 30380
+ 30396 374
= 30397 0
+ 30041 75
+ 30057 374
= 30400 30066
refl 30399
law 30402
subst 30401 75 6067 6087 30403
= 30397 11762
= 30396 0
* 20 6067
* 0 30407
* 8 29438
= 30409 65
= 29438 0
* 6067 20
spec 6072 20 6078
* 75 20
= 29444 6084
refl 30414
law 30416
subst 30415 75 6067 6087 30417
= 0 29444
spec 6094 20 6100
subst 30419 30414 30407 30420 30417
subst 30411 30414 30412 30418 30421
subst 30411 30412 30040 30413 30422
refl 30408
law 30424
subst 30410 30407 30040 30423 30425
* 6124 6067
spec 30138 6067 30139
* 76 6067
* 154 6069
= 30430 28795
refl 30429
law 30432
subst 30431 76 6124 14351 30433
= 0 30430
spec 6075 6067 30148
subst 30435 30429 30394 30436 30433
subst 30406 30429 30427 30434 30437
subst 30406 30427 30408 30428 30438
subst 30406 30408 30041 30426 30439
refl 30395
law 30441
subst 30405 30394 30041 30440 30442
subst 30398 30399 30055 30404 30443
+ 30380 0
* 118 30445
+ 30396 638
= 30446 30447
spec 11776 30376 11777
spec 30448 8 30449
subst 30393 30395 30055 30444 30450
refl 30390
law 30452
subst 30392 30385 30055 30451 30453
+ 0 30387
= 30388 30455
refl 30386
law 30457
subst 30456 76 6124 14351 30458
subst 30389 30390 30061 30454 30459
spec 14447 30377 14448
subst 30384 30386 30061 30460 30461
subst 30384 30061 30042 30077 30462
= 30036 638
= 30035 0
+ 30377 0
+ 30381 8
= 30467 0
+ 30376 16
+ 30380 11
+ 8 30445
= 30470 30471
* 20 14318
+ 30473 11
+ 30473 0
+ 8 30475
= 30474 30476
all 30477
spec 37 30376 3739
spec 30478 0 30479
spec 30472 8 30480
+ 30376 11
+ 30380 21
= 30483 30445
refl 30482
law 30485
subst 30484 11 16 14467 30486
+ 30381 0
+ 30380 28
= 30488 30489
+ 30473 8
+ 30491 0
= 30492 30474
all 30493
spec 26 30376 3739
spec 30494 8 30495
spec 30490 0 30496
subst 30468 30482 30469 30487 30497
subst 30468 30469 30378 30481 30498
= 30035 16
= 30034 0
* 8 30049
* 20 30052
= 30503 0
+ 8 30376
spec 11785 30376 11786
* 8 6124
+ 19016 30507
* 20 14309
+ 11753 30509
= 30510 0
+ 8 30507
+ 20 30509
= 30513 28
= 30509 0
* 70 20
spec 22632 20 22633
* 65 20
* 75 118
= 30519 6084
refl 30518
law 30521
subst 30520 65 70 22675 30522
= 0 30519
spec 90 20 22680
subst 30524 30518 30507 30525 30522
subst 30515 30518 30516 30523 30526
subst 30515 30516 30376 30517 30527
refl 30512
law 30529
subst 30514 30507 30376 30528 30530
+ 0 30509
= 30510 30532
refl 30508
law 30534
subst 30533 19016 8 28248 30535
subst 30511 30512 30505 30531 30536
spec 28255 6124 28256
subst 30504 30508 30505 30537 30538
subst 30504 30505 30377 30506 30539
= 30034 76
refl 760
law 30542
subst 30541 759 30049 30253 30543
subst 30501 30502 30377 30540 30544
refl 761
law 30546
subst 30500 760 30377 30545 30547
subst 30465 30466 30378 30499 30548
refl 762
law 30550
subst 30464 761 30378 30549 30551
subst 30375 30379 30042 30463 30552
refl 763
law 30554
subst 30374 762 30042 30553 30555
subst 30038 30356 30294 30373 30556
subst 30038 30294 30043 30355 30557
subst 30038 30043 765 30293 30558
gen 30559
gen 30560
gen 30561
mp 769 30033 30562
intro 30563
* 10802 8
* 25663 0
s 30566
= 30565 30567
imp 30568 95
all 30569
imp 30570 95
imp 30571 95
all 30572
imp 30573 95
= 64 409
imp 30575 95
all 30576
spec 26398 199 3739
spec 325 0 3739
mp 325 30578 30579
imp 976 192
imp 11711 30581
spec 4030 20 4032
spec 30582 118 30583
+ 199 8
= 30585 20
spec 346 8 3739
+ 9 20
= 30588 0
+ 57 16
+ 174 8
= 0 30591
= 30591 0
+ 11745 8
= 30594 0
+ 57 21
= 30596 254
refl 10640
law 30598
subst 30597 11 16 14467 30599
+ 11745 0
+ 57 28
= 30601 30602
spec 10642 8 10643
spec 30603 0 30604
subst 30595 10640 30590 30600 30605
= 30591 16
refl 10
law 30608
subst 30607 9 10638 11807 30609
subst 30593 10639 30590 30606 30610
subst 30592 10 30590 30611 30609
+ 254 8
spec 10641 8 14743
= 30588 45
refl 30585
law 30616
subst 30615 199 254 15326 30617
subst 30589 30613 30590 30614 30618
subst 30589 30590 10 30612 30619
subst 30589 10 20 3739 30620
mp 30586 30587 30621
intro 30622
mp 348 30584 30623
mp 1888 30624 3739
mp 373 30580 30625
* 26544 8
s 29956
= 30627 30628
imp 30629 95
all 30630
imp 30631 95
imp 30632 95
all 30633
imp 30634 95
* 10802 0
* 10801 10801
* 10801 30637
s 30638
= 30636 30639
imp 30640 95
all 30641
= 254 10801
imp 30643 95
all 30644
imp 30645 95
spec 709 737 3739
spec 20023 409 20024
mp 12394 30648 20026
mp 26445 30649 3739
mp 30646 30647 30650
* 471 473
s 30652
* 30653 8
s 29941
= 30654 30655
imp 30656 95
all 30657
imp 30658 95
imp 30659 95
all 30660
imp 30661 95
* 510 20
* 510 26543
* 30663 30664
+ 30665 8
* 26544 30666
= 30667 30628
imp 30668 95
all 30669
imp 30670 95
* 292 10801
* 12480 30672
+ 30673 0
spec 30660 30674 3739
* 10802 30674
* 25663 30673
s 30677
= 30676 30678
spec 30669 30673 3739
= 30667 0
* 10802 30673
+ 30682 30636
* 26544 30665
+ 30684 30627
= 30685 0
+ 30682 30639
* 26543 26543
* 26543 30688
s 30689
+ 30684 30690
= 30691 0
* 861 30673
s 30693
+ 30682 30694
* 3428 30665
s 30696
+ 30684 30697
= 30698 0
+ 10802 861
* 30700 30673
s 30701
+ 26544 3428
* 30703 30665
s 30704
* 0 30665
s 30706
= 30705 30707
= 0 25692
= 25692 0
+ 292 174
* 30711 549
s 30712
+ 510 292
* 30714 512
s 30715
= 30716 0
+ 10801 861
s 30718
= 0 30703
+ 26544 0
+ 26543 0
s 30722
= 30721 30723
spec 14 10801 3739
spec 30724 861 30725
refl 30700
law 30727
subst 30720 30700 30719 30726 30728
= 30716 199
* 30714 0
+ 912 331
= 30731 30732
+ 471 8
* 30734 0
+ 20154 65
= 30735 30736
all 30737
spec 86 292 3739
spec 30738 174 30739
spec 30733 549 30740
refl 30713
law 30742
subst 30730 30712 30718 30741 30743
subst 30717 30719 30700 30729 30744
s 6082
= 25692 30746
s 1574
= 0 30714
addS 292 20
law 30750
refl 30711
law 30752
subst 30749 30711 30748 30751 30753
= 471 199
+ 510 118
= 0 30756
refl 1574
law 30758
subst 30757 1574 133 3739 30759
refl 510
law 30761
subst 30755 133 1574 30760 30762
subst 28383 30748 30711 30754 30763
refl 25663
law 30765
subst 30747 510 30711 30764 30766
subst 30710 30713 30700 30745 30767
subst 30709 25663 30700 30768 30766
refl 30702
law 30770
subst 30708 30700 25663 30769 30771
+ 30682 30693
s 30773
+ 30684 30696
s 30775
= 30776 199
= 0 30704
* 30703 0
* 26544 0
* 3428 0
+ 30780 30781
= 30779 30782
+ 30653 8
* 30784 0
* 30653 0
+ 30786 65
= 30785 30787
all 30788
spec 86 10802 3739
spec 30789 861 30790
spec 30783 30673 30791
refl 30701
law 30793
subst 30778 30701 30773 30792 30794
refl 30774
law 30796
subst 30777 30773 30701 30795 30797
addS 30682 30693
law 30799
subst 30699 30774 30702 30798 30800
subst 30699 30702 30678 30772 30801
+ 30684 199
= 30691 30803
= 0 30696
= 30696 0
* 174 12480
* 549 30672
* 30807 30808
* 512 30664
* 0 30810
= 30811 30689
* 292 30663
= 0 30813
= 30813 0
* 292 448
* 510 25359
= 30817 912
refl 30816
law 30819
subst 30818 448 549 3739 30820
+ 30380 14309
+ 6067 30822
+ 8 30823
= 0 30817
= 30817 0
+ 8 6067
* 28929 30827
* 28363 28799
= 30829 0
+ 30827 30822
+ 28799 0
+ 20 11645
= 30832 30833
spec 14475 6067 14476
spec 30834 30822 30835
* 57 30827
* 118 30827
+ 30837 30838
* 57 28799
* 133 28799
+ 30840 30841
= 30842 0
+ 30827 30838
+ 28799 30841
= 30845 30832
= 30841 0
+ 14309 30380
+ 0 15628
= 30071 30849
spec 18 14309 3739
spec 30850 30380 30851
* 118 6067
+ 154 30853
* 133 6069
+ 152 30855
= 30856 0
+ 14309 30853
+ 15628 30855
= 30859 30071
= 30855 0
* 8 374
* 20 2459
= 30863 76
refl 30862
law 30865
subst 30864 374 6069 29145 30866
* 14309 20
* 15628 0
* 20 11773
= 30869 30870
spec 6076 118 6077
spec 30871 20 30872
* 154 20
* 152 118
= 30875 6084
refl 30874
law 30877
subst 30876 154 14309 29477 30878
= 0 30875
* 152 0
* 133 76
= 30881 30882
spec 22407 8 22408
spec 30883 20 30884
subst 30880 30874 30853 30885 30878
subst 30861 30874 30868 30879 30886
subst 30861 30868 30862 30873 30887
subst 30861 30862 30380 30867 30888
refl 30858
law 30890
subst 30860 30853 30380 30889 30891
+ 0 30855
= 30856 30893
refl 30854
law 30895
subst 30894 154 14309 29477 30896
subst 30857 30858 30848 30892 30897
* 133 28
+ 152 11773
= 30899 30900
* 409 11
+ 11429 2607
= 30902 30903
all 30904
spec 80 118 3739
spec 30905 8 30906
spec 30901 6067 30907
subst 30847 30854 30848 30898 30908
subst 30847 30848 30822 30852 30909
refl 30844
law 30911
subst 30846 30838 30822 30910 30912
+ 0 30841
= 30842 30914
= 30840 0
+ 413 14361
+ 3311 14363
= 30918 0
+ 8 14361
+ 20 14363
= 30921 28
refl 30920
law 30923
subst 30922 14361 6067 14369 30924
= 30918 14373
refl 30917
law 30927
subst 30926 413 8 14492 30928
subst 30919 30920 30827 30925 30929
spec 29541 6067 29542
subst 30916 30917 30827 30930 30931
refl 30839
law 30933
subst 30915 30837 30827 30932 30934
subst 30843 30844 30831 30913 30935
spec 29632 30827 29633
subst 30830 30839 30831 30936 30937
subst 30830 30831 30824 30836 30938
* 28929 448
* 28363 25359
= 30941 29630
= 25359 0
* 11745 8
* 28929 20
= 30945 0
+ 413 75
+ 3311 374
= 30948 0
+ 8 75
+ 20 374
= 30951 28
refl 30950
law 30953
subst 30952 75 6067 6087 30954
= 30948 11762
refl 30947
law 30957
subst 30956 413 8 14492 30958
subst 30949 30950 30827 30955 30959
= 29611 29614
spec 11097 20 11098
spec 30961 8 30962
subst 30946 30947 30827 30960 30963
= 25359 6124
= 292 0
spec 11750 57 11751
= 0 29100
= 29100 0
= 29104 199
add0 20
law 30971
refl 11794
law 30973
subst 30970 11793 20 30972 30974
addS 20 1
law 30976
subst 30969 11794 174 30975 30977
refl 11788
law 30979
subst 30968 11788 174 30978 30980
subst 30966 11788 11745 30967 30981
refl 448
law 30983
subst 30965 174 11745 30982 30984
subst 30943 30944 30827 30964 30985
refl 30940
law 30987
subst 30942 448 30827 30986 30988
* 0 25359
= 30817 30990
subst 30991 292 28929 29117 30820
subst 30826 30940 30828 30989 30992
subst 30826 30828 30824 30939 30993
subst 30825 30816 30824 30994 30820
+ 8 14309
* 11745 30996
+ 20 15628
* 28929 30998
= 30999 0
+ 6067 30380
+ 30996 31001
+ 6069 30473
+ 30998 31003
= 31004 0
+ 14309 31001
+ 8 31006
+ 15628 31003
+ 20 31008
= 31009 28
= 31008 0
+ 6067 30848
+ 15628 30473
+ 6069 31013
= 31014 11645
refl 31012
law 31016
subst 31015 30848 30822 30852 31017
+ 15628 11645
+ 6069 30071
= 31019 31020
+ 2225 11
+ 2225 0
+ 8 31023
= 31022 31024
all 31025
spec 37 14309 3739
spec 31026 6067 31027
spec 31021 30380 31028
subst 31011 31012 30823 31018 31029
refl 31007
law 31031
subst 31010 31006 30823 31030 31032
+ 30998 0
+ 20 30071
= 31034 31035
spec 14475 14309 14476
spec 31036 31001 31037
subst 31005 31007 30824 31033 31038
* 57 30996
* 20 30996
+ 31040 31041
* 57 30998
* 118 30998
+ 31043 31044
= 31045 0
+ 30996 31041
+ 30998 31044
= 31048 31034
= 31044 0
+ 75 30509
* 118 15628
+ 374 31052
= 31053 0
+ 6067 30509
+ 6069 31052
= 31056 11645
= 31052 0
* 6067 118
spec 6072 118 6078
* 374 133
= 31061 15287
refl 30519
law 31063
subst 31062 75 6067 6087 31064
= 0 31061
spec 6094 118 6100
subst 31066 30519 30509 31067 31064
subst 31058 30519 31059 31065 31068
subst 31058 31059 30380 31060 31069
refl 31055
law 31071
subst 31057 30509 30380 31070 31072
+ 0 31052
= 31053 31074
refl 31051
law 31076
subst 31075 75 6067 6087 31077
subst 31054 31055 31001 31073 31078
spec 14432 14309 14433
subst 31050 31051 31001 31079 31080
refl 31047
law 31082
subst 31049 31041 31001 31081 31083
+ 0 31044
= 31045 31085
= 31043 0
+ 413 30190
* 57 15628
+ 3311 31089
= 31090 0
+ 8 30190
+ 20 31089
= 31093 28
spec 62 14309 3739
refl 31092
law 31096
subst 31094 30190 14309 31095 31097
+ 0 31089
= 31090 31099
refl 31088
law 31101
subst 31100 413 8 14492 31102
subst 31091 31092 30996 31098 31103
spec 29541 14309 29542
subst 31087 31088 30996 31104 31105
refl 31042
law 31107
subst 31086 31040 30996 31106 31108
subst 31046 31047 31002 31084 31109
spec 30961 30996 30962
subst 31000 31042 31002 31110 31111
subst 31000 31002 30824 31039 31112
* 11745 12480
* 28929 30663
= 31115 29611
= 30663 0
* 28929 8
* 28363 20
= 31119 0
+ 413 154
+ 3311 152
= 31122 0
+ 8 154
+ 20 152
= 31125 28
refl 31124
law 31127
subst 31126 154 14309 29477 31128
+ 0 152
= 31122 31130
refl 31121
law 31132
subst 31131 413 8 14492 31133
subst 31123 31124 30996 31129 31134
spec 29632 8 29633
subst 31120 31121 30996 31135 31136
= 30663 6124
refl 12480
law 31139
subst 31138 292 28929 29117 31140
subst 31117 31118 30996 31137 31141
refl 31114
law 31143
subst 31116 12480 30996 31142 31144
* 0 30663
= 30813 31146
refl 30807
law 31148
subst 31147 174 11745 30982 31149
subst 30815 31114 30997 31145 31150
subst 30815 30997 30824 31113 31151
subst 30815 30824 30816 30995 31152
subst 30815 30816 10801 30821 31153
subst 30814 30807 10801 31154 31149
* 26543 0
= 31156 30689
= 0 30810
= 30810 0
* 549 292
* 31160 10801
* 512 510
* 31162 26543
* 0 26543
= 31163 31164
spec 6111 292 6112
refl 31161
law 31167
subst 31165 31160 10801 31166 31168
= 0 31163
* 31162 0
* 512 912
= 31171 31172
spec 6160 292 6161
spec 31173 10801 31174
subst 31170 31161 30808 31175 31168
subst 31159 31161 30637 31169 31176
refl 30808
law 31178
subst 31158 30808 30637 31177 31179
refl 30638
law 31181
subst 31157 30637 30808 31180 31182
subst 30812 10801 30807 31155 31183
* 30663 0
* 3428 31185
* 30813 6110
= 31186 31187
* 25647 65
* 909 22942
= 31189 31190
all 31191
* 21273 65
* 1495 76
= 31193 31194
all 31195
all 31196
spec 716 174 3739
spec 31197 549 31198
spec 31192 12480 31199
spec 31188 30672 31200
subst 30806 30809 30638 31184 31201
refl 30693
law 31203
subst 30805 30693 30638 31202 31204
refl 30687
law 31206
subst 30804 30638 30693 31205 31207
subst 30692 30695 30678 30802 31208
+ 30684 0
= 30685 31210
refl 30683
law 31212
subst 31211 30636 30639 3739 31213
subst 30686 30687 30678 31209 31214
+ 30665 0
* 26544 31216
+ 30684 30780
= 31217 31218
* 30653 11
+ 30654 30786
= 31220 31221
all 31222
spec 80 10802 3739
spec 31223 30673 31224
spec 31219 0 31225
subst 30681 30683 30678 31215 31226
mp 30679 30680 31227
intro 31228
mp 30671 30675 31229
intro 31230
mp 30662 3739 31231
intro 31232
gen 31233
mp 30642 30651 31234
intro 31235
dne 31236
mp 30635 3739 31237
intro 31238
gen 31239
mp 30577 30626 31240
intro 31241
dne 31242
mp 30574 3739 31243
intro 31244
gen 31245
mp 239 3739 31246
intro 31247
dne 31248
intro 31249
intro 31250
intro 31251
intro 31252
gen 31253
gen 31254
gen 31255
gen 31256
mp 758 30564 31257
intro 31258
* 2459 75
= 31260 0
* 118 89
* 118 75
* 133 31263
= 31264 0
* 118 22631
* 152 154
= 0 31267
spec 30883 76 30884
refl 712
law 31270
subst 31268 712 31266 31269 31271
= 31264 11773
= 31263 0
* 20 154
= 0 31275
= 31275 0
= 31275 76
refl 22631
law 31279
subst 31278 76 6124 14351 31280
subst 31277 30507 30376 30528 31281
subst 31276 22631 30376 31282 31280
* 20 70
= 30853 0
* 0 75
= 30862 65
refl 31286
law 31288
subst 31287 75 6067 6087 31289
* 6124 8
spec 30138 8 30139
* 76 8
= 30874 6124
refl 31293
law 31295
subst 31294 76 6124 14351 31296
= 0 30874
spec 6075 8 30148
subst 31298 31293 31284 31299 31296
subst 31285 31293 31291 31297 31300
subst 31285 31291 31286 31292 31301
subst 31285 31286 30376 31290 31302
= 31263 638
refl 89
law 31305
subst 31304 65 70 22675 31306
subst 31274 31284 30376 31303 31307
subst 31274 30376 22631 31283 31308
refl 31262
law 31310
subst 31273 89 22631 31309 31311
subst 31265 31266 712 31272 31312
spec 29453 65 29454
subst 31261 31262 712 31313 31314
gen 31315
gen 31316
gen 31317
gen 31318
mp 717 31259 31319
intro 31320
spec 320 0 3739
mp 319 31322 3739
* 20 30039
s 31324
= 1522 31325
imp 31326 95
all 31327
imp 31328 95
s 65
* 9 31330
= 31331 704
spec 31327 31330 3739
s 70
* 199 31334
* 0 0
* 0 31336
s 31337
= 31335 31338
subst 2436 8 199 3739 12714
* 9 8
s 31341
* 16068 31342
= 31343 0
+ 31336 31337
+ 31336 31345
+ 31336 31346
+ 0 31347
+ 0 31348
+ 0 31349
+ 57 31350
+ 57 31351
* 199 199
* 199 31353
s 31354
* 9 266
s 31356
= 0 31357
= 31357 0
+ 31351 57
+ 263 703
+ 263 31361
+ 263 31362
+ 8 31363
+ 8 31364
+ 8 31365
+ 57 31366
+ 31367 57
= 31368 0
+ 31350 57
+ 57 31370
+ 31366 57
+ 57 31372
= 31373 254
= 31372 0
+ 57 31349
+ 0 31376
spec 14736 31349 14738
+ 31349 57
+ 0 31379
+ 31365 57
+ 8 31381
= 31382 11
= 31381 0
+ 57 31348
+ 0 31385
spec 14736 31348 14738
+ 31348 57
+ 0 31388
+ 31364 57
+ 8 31390
= 31391 11
= 31390 0
+ 57 31347
+ 0 31394
spec 14736 31347 14738
+ 31347 57
+ 0 31397
+ 31363 57
+ 8 31399
= 31400 11
= 31399 0
+ 57 31346
+ 31336 31403
+ 263 254
+ 57 272
= 31405 31406
+ 30039 11
+ 30039 0
+ 8 31409
= 31408 31410
all 31411
spec 37 31336 3739
spec 31412 57 31413
spec 31407 31346 31414
+ 31346 57
+ 31336 31416
+ 31362 57
+ 263 31418
= 31419 272
= 31418 0
+ 57 31345
+ 31336 31422
spec 31407 31345 31414
+ 31345 57
+ 31336 31425
+ 31361 57
+ 263 31427
= 31428 272
= 31427 0
+ 57 31337
+ 31336 31431
spec 31407 31337 31414
+ 31337 57
+ 31336 31434
+ 703 57
+ 263 31436
= 31437 272
+ 703 0
+ 0 703
= 31439 31440
spec 18 31337 3739
spec 31441 57 31442
refl 31435
law 31444
subst 31438 31434 31431 31443 31445
+ 31361 0
+ 263 31439
= 31447 31448
+ 30039 8
+ 31450 0
= 31451 31408
all 31452
spec 26 31336 3739
spec 31453 31337 31454
spec 31449 57 31455
subst 31430 31435 31432 31446 31456
subst 31430 31432 31422 31433 31457
refl 31426
law 31459
subst 31429 31425 31422 31458 31460
+ 31362 0
+ 263 31447
= 31462 31463
spec 31453 31345 31454
spec 31464 57 31465
subst 31421 31426 31423 31461 31466
subst 31421 31423 31403 31424 31467
refl 31417
law 31469
subst 31420 31416 31403 31468 31470
+ 31363 0
+ 263 31462
= 31472 31473
spec 31453 31346 31454
spec 31474 57 31475
subst 31402 31417 31404 31471 31476
subst 31402 31404 31394 31415 31477
refl 31398
law 31479
subst 31401 31397 31394 31478 31480
+ 31364 0
+ 8 31472
= 31482 31483
spec 25 31347 14829
spec 31484 57 31485
subst 31393 31398 31395 31481 31486
subst 31393 31395 31385 31396 31487
refl 31389
law 31489
subst 31392 31388 31385 31488 31490
+ 31365 0
+ 8 31482
= 31492 31493
spec 25 31348 14829
spec 31494 57 31495
subst 31384 31389 31386 31491 31496
subst 31384 31386 31376 31387 31497
refl 31380
law 31499
subst 31383 31379 31376 31498 31500
+ 31366 0
+ 8 31492
= 31502 31503
spec 25 31349 14829
spec 31504 57 31505
subst 31375 31380 31377 31501 31506
subst 31375 31377 31351 31378 31507
refl 31371
law 31509
subst 31374 31370 31351 31508 31510
+ 31367 0
+ 57 31502
= 31512 31513
spec 10642 31350 10643
spec 31514 57 31515
subst 31369 31371 31352 31511 31516
s 31351
= 0 31368
+ 31351 1
s 31520
+ 31367 1
s 31522
= 31523 199
add0 31351
law 31525
refl 31521
law 31527
subst 31524 31520 31351 31526 31528
addS 31351 1
law 31530
subst 31369 31521 31518 31529 31531
refl 31360
law 31533
subst 31519 31360 31518 31532 31534
= 31357 199
= 31356 0
+ 0 31336
+ 0 31538
+ 57 31539
* 254 31540
+ 8 263
+ 8 31542
+ 57 31543
* 10638 31544
= 31545 0
+ 0 31346
+ 31540 31547
+ 8 31362
+ 31544 31549
= 31550 0
+ 31539 31547
+ 57 31552
+ 31543 31549
+ 57 31554
= 31555 254
= 31554 0
+ 31538 31547
+ 0 31558
+ 31542 31549
+ 8 31560
= 31561 11
= 31560 0
+ 31336 31547
+ 0 31564
+ 263 31549
+ 8 31566
= 31567 11
+ 263 11
+ 8 272
= 31569 31570
spec 31412 0 31413
spec 31571 31346 31572
refl 31565
law 31574
subst 31568 31564 31348 31573 31575
+ 31542 0
= 31577 31570
spec 25 31336 14829
spec 31578 31547 31579
subst 31563 31565 31349 31576 31580
refl 31559
law 31582
subst 31562 31558 31349 31581 31583
+ 31543 0
+ 8 31577
= 31585 31586
spec 25 31538 14829
spec 31587 31547 31588
subst 31557 31559 31350 31584 31589
refl 31553
law 31591
subst 31556 31552 31350 31590 31592
+ 31544 0
+ 57 31585
= 31594 31595
spec 10642 31539 10643
spec 31596 31547 31597
subst 31551 31553 31351 31593 31598
* 57 31540
* 0 31540
+ 31600 31601
* 57 31544
* 8 31544
+ 31603 31604
= 31605 0
+ 31540 31601
+ 31544 31604
= 31608 31594
= 31604 0
* 0 31539
+ 58 31611
* 8 31543
+ 19016 31613
= 31614 0
+ 0 31611
+ 8 31613
= 31617 11
= 31613 0
* 0 31538
+ 31336 31620
* 8 31542
+ 263 31622
= 31623 272
* 8 11
+ 263 65
= 31625 31626
spec 79 0 28276
spec 31627 31336 31628
refl 31621
law 31630
subst 31624 31620 31345 31629 31631
spec 31627 31538 31628
subst 31619 31621 31346 31632 31633
refl 31616
law 31635
subst 31618 31611 31346 31634 31636
+ 0 31613
= 31614 31638
refl 31612
law 31640
subst 31639 58 0 19019 31641
subst 31615 31616 31547 31637 31642
spec 28290 31539 28291
subst 31610 31612 31547 31643 31644
refl 31607
law 31646
subst 31609 31601 31547 31645 31647
+ 0 31604
= 31605 31649
= 31603 0
* 57 31539
+ 255 31652
* 57 31543
+ 255 31654
= 31655 0
+ 57 31652
+ 57 31654
= 31658 254
= 31654 0
* 57 31538
+ 61 31661
* 57 31542
+ 413 31663
= 31664 0
+ 0 31661
+ 8 31663
= 31667 11
= 31663 0
* 57 31336
+ 61 31670
* 57 263
+ 413 31672
= 31673 0
+ 0 31670
+ 8 31672
= 31676 11
spec 62 31336 3739
refl 31675
law 31679
subst 31677 31670 31336 31678 31680
+ 0 31672
= 31673 31682
refl 31671
law 31684
subst 31683 61 0 14759 31685
subst 31674 31675 31538 31681 31686
spec 11066 0 11067
spec 11065 31336 31688
subst 31669 31671 31538 31687 31689
refl 31666
law 31691
subst 31668 31661 31538 31690 31692
+ 0 31663
= 31664 31694
refl 31662
law 31696
subst 31695 61 0 14759 31697
subst 31665 31666 31539 31693 31698
spec 11065 31538 31688
subst 31660 31662 31539 31699 31700
refl 31657
law 31702
subst 31659 31652 31539 31701 31703
+ 0 31654
= 31655 31705
refl 31653
law 31707
subst 31706 255 57 11050 31708
subst 31656 31657 31540 31704 31709
spec 11062 31539 11068
subst 31651 31653 31540 31710 31711
refl 31602
law 31713
subst 31650 31600 31540 31712 31714
subst 31606 31607 31548 31648 31715
spec 11097 0 11098
spec 11096 31540 31717
subst 31546 31602 31548 31716 31718
subst 31546 31548 31351 31599 31719
* 254 31353
* 10638 266
= 31722 11094
= 266 0
* 254 254
* 10638 10638
= 31726 0
+ 254 31538
spec 10641 31538 14743
* 0 254
+ 11060 31730
* 8 10638
+ 14747 31732
= 31733 0
+ 254 31730
+ 10638 31732
= 31736 10639
= 31732 0
+ 58 31336
+ 19016 263
+ 0 263
= 31740 31741
refl 31739
law 31743
subst 31742 58 0 19019 31744
spec 28290 0 28291
subst 31738 31739 31538 31745 31746
refl 31735
law 31748
subst 31737 31730 31538 31747 31749
+ 0 31732
= 31733 31751
refl 31731
law 31753
subst 31752 11060 254 14770 31754
subst 31734 31735 31728 31750 31755
spec 11096 254 31717
subst 31727 31731 31728 31756 31757
subst 31727 31728 31540 31729 31758
* 254 199
* 10638 9
= 31761 11094
refl 31760
law 31763
subst 31762 199 254 15326 31764
* 0 9
= 266 31766
refl 31353
law 31768
subst 31767 199 254 15326 31769
subst 31724 31760 31725 31765 31770
subst 31724 31725 31540 31759 31771
refl 31721
law 31773
subst 31723 31353 31540 31772 31774
* 0 266
= 31356 31776
refl 31354
law 31778
subst 31777 199 254 15326 31779
subst 31537 31721 31541 31775 31780
subst 31537 31541 31351 31720 31781
refl 31355
law 31783
subst 31536 31354 31351 31782 31784
subst 31359 31518 31360 31535 31785
subst 31359 31360 31352 31517 31786
subst 31358 31355 31352 31787 31784
+ 57 31538
* 10636 31789
+ 57 31542
* 14807 31791
= 31792 0
+ 0 31547
+ 57 31794
+ 31789 31795
+ 8 31549
+ 57 31797
+ 31791 31798
= 31799 0
+ 31538 31795
+ 57 31801
+ 31542 31798
+ 57 31803
= 31804 254
= 31803 0
+ 31336 31795
+ 0 31807
+ 263 31798
+ 8 31809
= 31810 11
= 31809 0
+ 31336 31794
+ 57 31813
+ 263 31797
+ 57 31815
= 31816 254
= 31815 0
spec 31571 31547 31572
subst 31818 31565 31349 31576 31819
refl 31814
law 31821
subst 31817 31813 31349 31820 31822
spec 31407 31794 31414
subst 31812 31814 31376 31823 31824
refl 31808
law 31826
subst 31811 31807 31376 31825 31827
spec 31578 31795 31579
subst 31806 31808 31377 31828 31829
subst 31806 31377 31351 31378 31830
refl 31802
law 31832
subst 31805 31801 31351 31831 31833
+ 31791 0
+ 57 31577
= 31835 31836
spec 10642 31538 10643
spec 31837 31795 31838
subst 31800 31802 31352 31834 31839
* 57 31789
* 254 31789
+ 31841 31842
* 57 31791
* 10638 31791
+ 31844 31845
= 31846 0
+ 31789 31842
+ 31791 31845
= 31849 31835
= 31845 0
+ 0 31345
+ 31789 31852
+ 8 31361
+ 31791 31854
= 31855 0
+ 31538 31852
+ 57 31857
+ 31542 31854
+ 57 31859
= 31860 254
= 31859 0
+ 31336 31852
+ 0 31863
+ 263 31854
+ 8 31865
= 31866 11
spec 31571 31345 31572
refl 31864
law 31869
subst 31867 31863 31547 31868 31870
spec 31578 31852 31579
subst 31862 31864 31794 31871 31872
refl 31858
law 31874
subst 31861 31857 31794 31873 31875
spec 31837 31852 31838
subst 31856 31858 31795 31876 31877
* 0 31789
+ 31841 31879
* 8 31791
+ 31844 31881
= 31882 0
+ 31789 31879
+ 31791 31881
= 31885 31835
= 31881 0
+ 58 31620
+ 19016 31622
= 31889 0
+ 0 31620
+ 8 31622
= 31892 11
refl 31891
law 31894
subst 31893 31620 31345 31629 31895
+ 0 31622
= 31889 31897
refl 31888
law 31899
subst 31898 58 0 19019 31900
subst 31890 31891 31852 31896 31901
spec 28290 31538 28291
subst 31887 31888 31852 31902 31903
refl 31884
law 31905
subst 31886 31879 31852 31904 31906
+ 0 31881
= 31882 31908
= 31844 0
+ 255 31661
+ 255 31663
= 31912 0
+ 57 31661
+ 57 31663
= 31915 254
refl 31914
law 31917
subst 31916 31661 31538 31690 31918
= 31912 31694
refl 31911
law 31921
subst 31920 255 57 11050 31922
subst 31913 31914 31789 31919 31923
spec 11062 31538 11068
subst 31910 31911 31789 31924 31925
refl 31880
law 31927
subst 31909 31841 31789 31926 31928
subst 31883 31884 31853 31907 31929
spec 11096 31789 31717
subst 31851 31880 31853 31930 31931
subst 31851 31853 31795 31878 31932
refl 31848
law 31934
subst 31850 31842 31795 31933 31935
+ 0 31845
= 31846 31937
refl 31843
law 31939
subst 31938 31841 31789 31926 31940
subst 31847 31848 31796 31936 31941
* 14807 0
+ 61 11094
= 31943 31944
spec 11097 254 11098
spec 31945 31789 31946
subst 31793 31843 31796 31942 31947
subst 31793 31796 31352 31840 31948
* 199 0
s 31950
* 10636 31951
* 14807 31342
= 31953 31943
= 31342 0
+ 31538 57
+ 31542 57
= 31957 0
+ 57 31336
+ 0 31959
spec 14736 31336 14738
+ 31336 57
+ 0 31962
+ 263 57
+ 8 31964
= 31965 11
= 272 31741
spec 18 31336 3739
spec 31967 57 31968
refl 31963
law 31970
subst 31966 31962 31959 31969 31971
spec 31578 57 31579
subst 31958 31963 31960 31972 31973
subst 31958 31960 31789 31961 31974
s 31538
= 0 31957
+ 31538 1
s 31978
+ 31542 1
s 31980
= 31981 199
add0 31538
law 31983
refl 31979
law 31985
subst 31982 31978 31538 31984 31986
addS 31538 1
law 31988
subst 31958 31979 31976 31987 31989
refl 31956
law 31991
subst 31977 31956 31976 31990 31992
= 31342 199
= 31341 0
* 254 0
* 10638 8
= 31997 0
+ 61 31336
+ 413 263
= 32000 31741
refl 31999
law 32002
subst 32001 61 0 14759 32003
spec 11096 0 31717
subst 31998 31999 31538 32004 32005
= 31341 70
refl 31950
law 32008
subst 32007 199 254 15326 32009
subst 31995 31996 31538 32006 32010
refl 31951
law 32012
subst 31994 31950 31538 32011 32013
subst 31955 31976 31956 31993 32014
subst 31955 31956 31789 31975 32015
refl 31952
law 32017
subst 31954 31951 31789 32016 32018
* 0 31342
= 31343 32020
s 199
= 16068 0
+ 254 57
+ 10638 57
= 32025 0
spec 10641 57 14743
subst 32026 14817 10636 14822 32027
s 254
= 0 32025
+ 254 1
s 32031
+ 10638 1
s 32033
= 32034 199
add0 254
law 32036
refl 32032
law 32038
subst 32035 32031 254 32037 32039
addS 254 1
law 32041
subst 32026 32032 32029 32040 32042
refl 32024
law 32044
subst 32030 32024 32029 32043 32045
= 16068 199
refl 32022
law 32048
subst 32047 199 254 15326 32049
subst 32023 32029 32024 32046 32050
subst 32023 32024 10636 32028 32051
* 32022 31951
refl 32053
law 32054
subst 32021 32022 10636 32052 32055
subst 31344 31952 31790 32019 32056
subst 31344 31790 31352 31949 32057
subst 31344 31352 31355 31788 32058
subst 31339 199 8 31340 32059
mp 31332 31333 32060
intro 32061
mp 31329 3739 32062
intro 32063
gen 32064
mp 202 31323 32065
intro 32066
dne 32067
intro 32068
gen 32069
mp 710 31321 32070
intro 32071
imp 691 95
all 32073
= 26926 20
imp 32075 95
all 32076
imp 32077 95
imp 32078 95
imp 957 32079
imp 32080 95
imp 32081 95
all 32082
imp 32083 95
* 199 8
spec 343 32085 3739
spec 32084 20 32086
imp 965 95
all 32088
imp 32089 95
spec 32088 0 3739
imp 26933 965
* 738 0
+ 32093 8
= 32094 549
imp 32095 95
all 32096
imp 32097 95
imp 32098 95
imp 15593 32099
imp 32100 95
imp 32101 15602
all 32102
= 684 512
imp 32104 95
all 32105
imp 32106 95
imp 32107 95
imp 438 32108
imp 32109 95
= 512 440
imp 32111 95
all 32112
imp 32113 95
imp 32114 95
imp 438 32115
imp 32116 95
imp 32110 32117
all 32118
all 32119
spec 695 118 3739
spec 32120 20 32121
spec 32103 8 32122
spec 32092 0 32123
mp 691 32124 3739
mp 447 32091 32125
intro 32126
mp 32090 3739 32127
intro 32128
gen 32129
mp 32074 32087 32130
intro 32131
dne 32132
gen 32133
gen 32134
gen 32135
mp 702 32072 32136
intro 32137
mp 690 3739 27072
intro 32139
dne 32140
mp 438 3739 32141
mp 688 3739 3739
intro 32143
intro 32144
mp 690 3739 32145
intro 32146
dne 32147
spec 817 0 3739
= 0 27085
subst 32150 684 133 3739 27093
subst 12455 684 440 27094 32151
mp 441 32149 32152
intro 32153
mp 819 3739 32154
intro 32155
gen 32156
mp 687 32148 32157
intro 32158
dne 32159
mp 444 32142 32160
intro 32161
intro 32162
gen 32163
gen 32164
gen 32165
gen 32166
mp 696 32138 32167
intro 32168
imp 17638 668
imp 319 32170
all 32171
imp 32172 672
imp 32173 95
imp 32174 95
imp 319 32175
imp 32176 95
imp 32177 95
all 32178
imp 32179 95
imp 680 32180
all 32181
imp 16687 668
imp 319 32183
all 32184
imp 32185 206
imp 32186 95
imp 32187 95
imp 319 32188
imp 32189 95
imp 32190 95
all 32191
imp 32192 95
ind 680
= 65 174
imp 32195 95
all 32196
imp 32197 95
imp 16687 32198
imp 319 32199
all 32200
imp 108 95
imp 32201 32202
imp 32203 95
imp 32204 95
imp 325 32205
imp 32206 95
spec 32191 199 3739
mp 325 3739 30579
= 254 1
imp 32210 95
all 32211
imp 32212 95
spec 187 1 3739
spec 10623 0 10624
spec 10622 1 32215
mp 319 32216 3739
mp 16687 32217 3739
mp 32213 32214 32218
intro 32219
dne 32220
intro 32221
intro 32222
gen 32223
mp 32201 3739 32224
mp 108 32225 26908
intro 32226
mp 32204 32209 32227
intro 32228
mp 32207 32208 32229
intro 32230
mp 32193 32194 32231
= 11 510
imp 32233 95
all 32234
imp 32235 95
imp 32236 668
imp 319 32237
all 32238
imp 976 95
imp 32239 32240
imp 32241 95
imp 32242 95
imp 319 32243
imp 32244 95
imp 32245 95
all 32246
imp 32247 95
= 254 2800
imp 32249 95
all 32250
imp 32251 95
* 20 292
= 65 32253
imp 32254 95
all 32255
imp 32256 95
imp 17638 32257
imp 319 32258
all 32259
= 119 2800
imp 32261 95
all 32262
imp 32263 95
imp 32264 95
imp 32260 32265
imp 32266 95
imp 32267 95
imp 32252 32268
imp 32269 95
spec 32246 31766 3739
spec 636 0 3739
spec 635 9 32272
mp 319 32273 3739
spec 325 8 3739
mp 12745 32274 32275
mp 32252 3739 32276
= 0 174
imp 32278 95
= 76 118
imp 32280 95
all 32281
imp 32282 95
= 76 154
imp 32284 95
all 32285
imp 32286 95
imp 32283 32287
spec 649 0 3739
spec 648 8 32289
spec 32288 174 32290
imp 725 773
imp 319 32292
spec 32293 0 3739
mp 319 32294 3739
spec 651 20 29922
spec 215 174 29920
mp 17638 32297 3739
mp 32279 32298 3739
mp 330 32296 32299
mp 664 32295 32300
mp 668 32291 32301
mp 32257 3739 32302
intro 32303
= 70 2800
spec 32255 8 3739
= 6124 32253
subst 2757 0 174 3739 12722
* 0 292
= 331 32309
spec 72 174 3739
spec 32310 8 32311
subst 32307 174 0 32308 32312
mp 32305 32306 32313
intro 32314
mp 32257 3739 32315
intro 32316
mp 32279 32304 32317
intro 32318
dne 32319
intro 32320
intro 32321
gen 32322
mp 32260 3739 32323
= 11 2800
imp 32325 95
all 32326
imp 32327 95
spec 26094 0 26095
spec 27729 31766 32329
mp 127 32330 3739
spec 659 0 3739
spec 658 9 32332
mp 12745 32333 32275
mp 32328 32331 32334
mp 32264 32324 32335
intro 32336
mp 32267 32277 32337
intro 32338
mp 32270 32271 32339
intro 32340
intro 32341
mp 127 3739 3739
intro 32343
intro 32344
mp 673 3739 32345
intro 32346
dne 32347
mp 127 32342 32348
intro 32349
mp 671 3739 3739
intro 32351
intro 32352
mp 673 3739 32353
intro 32354
dne 32355
mp 671 32350 32356
intro 32357
mp 674 3739 3739
intro 32359
intro 32360
mp 676 3739 32361
intro 32362
dne 32363
mp 674 32358 32364
intro 32365
mp 676 3739 26262
intro 32367
dne 32368
mp 319 32366 32369
intro 32370
mp 677 32371 3739
mp 32248 3739 32372
intro 32373
gen 32374
mp 679 3739 32375
intro 32376
dne 32377
intro 32378
gen 32379
mp 32182 32232 32380
gen 32381
mp 682 32169 32382
intro 32383
+ 11753 0
= 32385 75
imp 32386 95
all 32387
imp 32388 95
= 28 11753
imp 32390 95
all 32391
imp 32392 95
= 119 11755
imp 32394 95
all 32395
imp 32396 95
+ 11755 0
= 32398 8
imp 32399 95
all 32400
imp 32401 95
imp 32402 127
imp 32397 32403
spec 27730 19016 27731
spec 32404 65 32405
= 8 19016
imp 2476 127
spec 116 8 3739
spec 32408 19016 32409
= 0 11753
refl 19016
law 32412
subst 32411 19016 8 28248 32413
mp 32407 32410 32414
mp 32393 32406 32415
= 32398 154
imp 32417 95
all 32418
imp 32419 95
imp 319 32420
imp 11412 32421
all 11422
= 11428 154
imp 32424 95
all 32425
imp 32426 95
imp 114 32427
imp 12446 32428
all 32429
all 32430
spec 163 8 3739
spec 32431 8 32432
spec 32423 57 32433
spec 32422 0 32434
mp 18745 32435 26291
mp 319 32436 3739
mp 32389 32416 32437
intro 32438
gen 32439
gen 32440
mp 660 32384 32441
intro 32442
+ 11788 0
= 32444 11784
imp 32445 95
all 32446
imp 32447 95
= 15013 21
imp 32449 95
all 32450
imp 32451 95
imp 32452 27727
all 32453
spec 172 8 3739
spec 32454 0 32455
spec 170 57 32456
= 175 11784
imp 32458 95
all 32459
imp 32460 95
= 32444 174
imp 32462 95
all 32463
imp 32464 95
+ 29100 0
= 32466 292
imp 32467 95
all 32468
imp 32469 95
= 32466 8
imp 32471 95
all 32472
imp 32473 95
imp 4027 32474
imp 32470 32475
+ 28384 0
= 32477 20
imp 32478 95
all 32479
imp 32480 95
= 32477 8
imp 32482 95
all 32483
imp 32484 95
imp 114 32485
imp 32481 32486
all 32487
spec 131 11784 3739
spec 32488 9 32489
spec 32476 2261 32490
= 11784 9
imp 11790 32474
spec 116 11784 3739
spec 32493 9 32494
refl 9
law 32496
subst 32278 9 10638 11807 32497
subst 11790 10638 9 32498 11787
mp 32492 32495 32499
mp 32465 32491 32500
= 10 11784
imp 32502 95
all 32503
imp 32504 95
imp 192 4027
imp 12463 32506
spec 16541 199 16542
spec 32507 2261 32508
mp 179 32509 3739
imp 15309 192
spec 116 199 3739
spec 32511 2261 32512
mp 2262 32513 15327
mp 32505 32510 32514
mp 32461 32501 32515
mp 32448 32457 32516
intro 32517
gen 32518
gen 32519
mp 653 32443 32520
intro 32521
= 11773 374
imp 32523 95
all 32524
imp 32525 95
* 118 70
= 32527 75
spec 32524 70 3739
* 133 6067
= 32530 0
* 638 8
* 2469 20
= 32533 6124
refl 32532
law 32535
subst 32534 638 20 3739 32536
= 0 32533
spec 22407 0 22408
spec 6097 8 32539
subst 32538 32532 32527 32540 32536
subst 32531 32532 75 32537 32541
mp 32528 32529 32542
intro 32543
mp 32526 3739 32544
intro 32545
gen 32546
mp 641 3739 32547
intro 32548
dne 32549
intro 32550
gen 32551
gen 32552
gen 32553
mp 650 32522 32554
intro 32555
+ 255 0
= 32557 75
imp 32558 95
all 32559
imp 32560 95
= 32557 8
imp 32562 95
all 32563
imp 32564 95
imp 32565 319
imp 259 32566
spec 10623 255 10624
spec 32567 65 32568
= 57 255
= 57 0
imp 32571 319
spec 116 57 3739
spec 32572 255 32573
= 0 255
refl 255
law 32576
subst 32575 255 57 11050 32577
mp 32570 32574 32578
mp 259 32569 32579
= 32557 154
imp 32581 95
all 32582
imp 32583 95
imp 319 32584
imp 369 32585
= 27785 2469
imp 32587 95
all 32588
imp 32589 95
imp 114 32590
imp 721 32591
all 32592
spec 27800 8 27801
spec 32593 57 32594
spec 32586 0 32595
mp 396 32596 3739
mp 319 32597 3739
mp 32561 32580 32598
intro 32599
intro 32600
gen 32601
gen 32602
mp 637 32556 32603
intro 32604
= 57 459
imp 32606 95
all 32607
imp 32608 95
imp 32609 95
imp 457 32610
imp 32611 95
imp 16387 32612
imp 614 32613
all 32614
all 32615
imp 32616 16407
imp 32617 95
imp 32618 95
imp 16380 32619
imp 32620 95
imp 32621 95
all 32622
imp 32623 95
spec 627 57 3739
= 450 16449
imp 32626 95
all 32627
imp 32628 95
+ 16454 448
= 57 32630
imp 32631 95
all 32632
imp 32633 95
imp 32634 95
imp 32629 32635
imp 32636 95
imp 16445 32637
imp 614 32638
all 32639
all 32640
imp 32641 16467
imp 32642 95
imp 32643 95
imp 16430 32644
imp 32645 95
spec 32622 57 3739
mp 32641 3739 16554
mp 16430 32648 16518
intro 32649
mp 32643 16519 32650
intro 32651
mp 32646 32647 32652
intro 32653
mp 32624 32625 32654
intro 32655
mp 629 32605 32656
intro 32657
intro 4573
mp 407 3739 32659
spec 16541 0 16542
spec 4029 8 32661
mp 192 32662 3739
mp 210 32663 3739
mp 16523 16524 32664
intro 32665
dne 32666
intro 32667
mp 604 32660 32668
intro 32669
intro 32670
gen 32671
gen 32672
mp 610 32658 32673
intro 32674
imp 363 197
imp 373 2531
imp 32677 95
imp 32678 95
all 32679
imp 32680 95
imp 369 32681
imp 32682 95
imp 32676 32683
imp 32684 95
imp 32685 95
all 32686
imp 32687 95
imp 11465 95
all 32689
imp 32690 95
spec 32689 8 3739
imp 379 11990
imp 2474 12025
all 32694
imp 11472 12053
all 32696
all 32697
spec 390 118 3739
spec 32698 20 32699
spec 32695 8 32700
spec 32693 0 32701
mp 353 32702 3739
mp 386 32692 32703
intro 32704
mp 32691 3739 32705
intro 32706
gen 32707
mp 355 3739 32708
intro 32709
dne 32710
mp 32688 3739 32711
intro 32712
gen 32713
mp 358 12665 32714
intro 32715
dne 32716
mp 403 3739 32717
intro 32718
imp 197 406
* 8 1
+ 32721 0
= 32722 20
imp 32723 95
imp 240 32724
imp 32725 95
imp 32726 95
all 32727
imp 32728 95
imp 319 32729
imp 32730 95
imp 32720 32731
imp 32732 95
spec 401 1 3739
mp 32720 3739 32659
mp 32730 32735 12727
intro 32736
mp 32733 32734 32737
intro 32738
mp 403 3739 32739
intro 32740
mp 198 32719 32741
intro 32742
dne 32743
gen 32744
gen 32745
mp 405 32675 32746
intro 32747
mp 365 3739 12761
spec 380 0 3739
mp 353 32750 3739
intro 32751
intro 32752
mp 383 32749 32753
intro 32754
intro 32755
gen 32756
gen 32757
gen 32758
gen 32759
mp 391 32748 32760
intro 32761
imp 32681 95
all 32763
imp 32764 95
= 349 409
imp 32766 95
imp 348 32767
imp 32768 95
imp 32769 95
all 32770
imp 32771 95
imp 32772 95
all 32773
imp 32774 95
= 10 174
imp 32776 95
all 32777
imp 32778 95
+ 1522 8
= 32780 133
imp 32781 95
all 32782
imp 32783 95
imp 32784 95
imp 32779 32785
imp 32786 95
imp 32787 95
all 32788
spec 343 0 3739
spec 342 20 32790
+ 12480 0
= 32792 409
imp 32793 95
imp 18583 32794
imp 32795 95
imp 32796 95
all 32797
imp 32798 95
imp 32799 95
all 32800
imp 32801 95
+ 909 0
= 32803 549
imp 32804 95
imp 29803 32805
imp 32806 95
imp 32807 95
all 32808
imp 32809 95
imp 32810 95
all 32811
imp 32812 95
spec 32811 0 3739
imp 927 32782
imp 32815 95
spec 32797 8 3739
mp 32781 27262 3739
intro 32818
mp 32816 32817 32819
intro 32820
mp 32799 32814 32821
intro 32822
mp 32813 3739 32823
intro 32824
gen 32825
mp 32783 3739 32826
intro 32827
dne 32828
intro 32829
mp 32784 3739 3739
intro 32831
intro 32832
mp 32786 3739 32833
intro 32834
dne 32835
mp 32784 32830 32836
intro 32837
mp 32779 3739 3739
intro 32839
intro 32840
mp 32786 3739 32841
intro 32842
dne 32843
mp 32779 32838 32844
intro 32845
mp 32787 32846 3739
mp 32802 3739 32847
intro 32848
gen 32849
mp 32789 32791 32850
intro 32851
dne 32852
subst 32775 199 8 31340 32853
mp 32765 3739 32854
intro 32855
gen 32856
mp 202 31323 32857
intro 32858
dne 32859
intro 32860
gen 32861
gen 32862
mp 362 32762 32863
intro 32864
= 332 174
imp 32866 95
all 32867
imp 32868 95
imp 32869 95
imp 330 32870
imp 32871 95
imp 32872 95
all 32873
imp 32874 95
imp 342 32875
all 32876
= 32780 1
imp 32878 95
all 32879
imp 32880 95
imp 32881 95
imp 32779 32882
imp 32883 95
imp 32884 95
all 32885
imp 32886 95
ind 342
+ 64 1
= 32889 1
imp 32890 95
all 32891
imp 32892 95
imp 32893 95
imp 325 32894
imp 32895 95
spec 32885 1 3739
* 199 1
+ 32898 1
= 32899 1
spec 32891 1 3739
* 9 1
+ 32902 1
= 32903 0
mul0 199
law 32905
add0 32898
law 32907
subst 32904 32898 1 32906 32908
mp 32900 32901 32909
intro 32910
mp 32893 32209 32911
intro 32912
mp 32896 32897 32913
intro 32914
mp 32887 32888 32915
+ 912 8
= 32917 292
imp 32918 95
all 32919
imp 32920 95
imp 32921 95
imp 18583 32922
imp 32923 95
imp 32924 95
all 32925
imp 32926 95
mp 336 3739 3739
intro 32928
intro 32929
mp 338 3739 32930
intro 32931
dne 32932
+ 20154 8
= 32934 510
imp 32935 95
all 32936
imp 32937 95
imp 32938 95
imp 29803 32939
imp 32940 95
imp 32941 95
all 32942
imp 32943 95
= 9 292
imp 32945 95
= 15839 510
imp 32947 95
all 32948
imp 32949 95
+ 912 174
= 32951 292
imp 32952 95
all 32953
imp 32954 95
imp 32955 95
imp 32950 32956
imp 32957 95
spec 32942 9 3739
imp 11783 95
imp 32960 17633
imp 4027 32961
spec 216 9 3739
spec 32962 292 32963
mp 26297 32964 3739
mp 32946 32965 3739
mp 32950 3739 32966
+ 331 9
= 32968 174
spec 32953 0 3739
+ 909 174
= 32971 0
s 332
s 27115
= 32974 199
refl 32973
law 32976
subst 32975 332 20 3739 32977
addS 331 8
law 32979
subst 32972 32973 174 32978 32980
mp 32969 32970 32981
intro 32982
mp 32955 32967 32983
intro 32984
mp 32958 32959 32985
intro 32986
mp 32944 3739 32987
intro 32988
+ 912 1
= 32990 292
imp 32991 95
all 32992
imp 32993 95
imp 32994 95
imp 12398 32995
imp 32996 95
spec 32942 1 3739
spec 325 118 3739
mp 12398 3739 32999
* 292 199
+ 33001 1
= 33002 174
spec 32992 199 3739
+ 27510 1
= 33005 0
+ 331 292
= 27355 0
+ 70 0
+ 70 174
= 33009 33010
= 0 510
subst 32278 9 292 3739 32497
subst 33012 292 9 33013 11660
+ 64 9
refl 33015
law 33016
subst 33011 9 292 33014 33017
subst 33008 32968 174 32981 33018
mulS 292 0
law 33020
add0 33001
law 33022
subst 33006 33001 33007 33021 33023
subst 33006 33007 174 33019 33024
mp 33003 33004 33025
intro 33026
mp 32994 33000 33027
intro 33028
mp 32997 32998 33029
intro 33030
mp 32944 3739 33031
intro 33032
mp 32946 32989 33033
intro 33034
dne 33035
mp 32944 3739 33036
intro 33037
gen 33038
mp 335 32933 33039
intro 33040
dne 33041
intro 33042
mp 338 3739 27246
intro 33044
dne 33045
mp 330 33043 33046
mp 32927 3739 33047
intro 33048
gen 33049
mp 341 3739 33050
intro 33051
dne 33052
intro 33053
gen 33054
mp 32877 32916 33055
gen 33056
mp 344 32865 33057
intro 33058
gen 12751
mp 326 33059 33060
intro 33061
mp 198 16753 12725
intro 33063
gen 33064
mp 321 33062 33065
intro 33066
= 272 174
imp 33068 95
all 33069
imp 33070 95
= 15839 266
imp 33072 95
all 33073
imp 33074 95
imp 33075 95
imp 33071 33076
imp 33077 95
imp 33078 95
all 33079
imp 33080 95
imp 314 33081
all 33082
= 272 1
imp 33084 95
all 33085
imp 33086 95
= 254 266
imp 33088 95
all 33089
imp 33090 95
imp 33091 95
imp 33087 33092
imp 33093 95
imp 33094 95
all 33095
imp 33096 95
ind 314
spec 33095 1 3739
mp 262 33099 3739
intro 33100
mp 33097 33098 33101
= 272 118
imp 33103 95
all 33104
imp 33105 95
= 548 266
imp 33107 95
all 33108
imp 33109 95
imp 33110 95
imp 33106 33111
imp 33112 95
= 272 510
imp 33114 95
all 33115
imp 33116 95
= 2091 266
imp 33118 95
all 33119
imp 33120 95
imp 33121 95
imp 33117 33122
imp 33123 95
imp 33124 95
all 33125
imp 33126 95
imp 33113 33127
spec 310 8 3739
spec 33128 0 33129
mp 291 33130 3739
mp 308 3739 33131
intro 33132
gen 33133
mp 313 3739 33134
intro 33135
dne 33136
intro 33137
gen 33138
mp 33083 33102 33139
mp 315 33067 33140
intro 33141
+ 266 0
= 33143 174
imp 33144 95
all 33145
imp 33146 95
* 16068 16068
= 15839 33148
imp 33149 95
all 33150
imp 33151 95
imp 33152 95
imp 33147 33153
imp 33154 95
spec 306 199 3739
* 174 174
+ 33157 0
= 33158 8
imp 33159 95
all 33160
imp 33161 95
* 451 451
= 10 33163
imp 33164 95
all 33165
imp 33166 95
imp 33167 95
imp 33162 33168
imp 33169 95
= 11 33157
imp 33171 95
all 33172
imp 33173 95
imp 33174 31724
imp 33162 33175
spec 220 31353 3739
spec 33176 9 33177
imp 17633 95
imp 33179 17638
spec 246 9 3739
spec 33180 31353 33181
mp 33076 33182 3739
mp 33147 33178 33183
mp 288 3739 3739
intro 33185
intro 33186
mp 290 3739 33187
intro 33188
dne 33189
mp 288 33184 33190
spec 279 199 3739
subst 33170 31353 9 33191 33192
mp 33155 33156 33193
intro 33194
mp 308 3739 33195
intro 33196
spec 306 0 3739
= 31409 118
imp 33199 95
all 33200
imp 33201 95
= 31409 8
imp 33203 95
all 33204
imp 33205 95
imp 127 33206
imp 33202 33207
+ 28796 0
= 33209 20
imp 33210 95
all 33211
imp 33212 95
= 33209 8
imp 33214 95
all 33215
imp 33216 95
imp 114 33217
imp 33213 33218
all 33219
spec 131 31336 3739
spec 33220 8 33221
spec 33208 9 33222
mp 284 3739 3739
intro 33224
intro 33225
mp 290 3739 33226
intro 33227
dne 33228
mp 284 33223 33229
spec 108 8 3739
mp 26903 33230 33231
mp 33071 3739 33232
mp 33075 33233 3739
intro 33234
mp 33078 33198 33235
intro 33236
mp 308 3739 33237
intro 33238
mp 33076 33197 33239
intro 33240
dne 33241
intro 33242
gen 33243
gen 33244
mp 311 33142 33245
intro 33246
spec 98 31336 3739
mp 276 3739 33248
spec 270 0 3739
mp 270 33249 33250
intro 33251
gen 33252
mp 280 33247 33253
intro 33254
s 31336
+ 33256 14712
= 33257 31353
spec 268 14712 3739
+ 264 14400
= 33260 0
= 0 266
subst 33262 31353 31540 31772 31769
+ 31959 14712
+ 57 263
+ 33265 14400
= 33266 0
+ 31336 14712
+ 57 33268
+ 263 14400
+ 57 33270
= 33271 254
= 33270 0
+ 31336 0
+ 0 33274
+ 263 8
+ 8 33276
= 33277 11
spec 31967 0 31968
refl 33275
law 33280
subst 33278 33274 31538 33279 33281
spec 31571 0 31572
subst 33273 33275 31539 33282 33283
refl 33269
law 33285
subst 33272 33268 31539 33284 33286
+ 33265 0
= 33288 31406
spec 10642 31336 10643
spec 33289 14712 33290
subst 33267 33269 31540 33287 33291
= 33260 14401
= 264 0
= 0 31964
= 31964 0
+ 31336 1
s 33297
+ 263 1
s 33299
= 33300 199
add0 31336
law 33302
refl 33298
law 33304
subst 33301 33297 31336 33303 33305
addS 31336 1
law 33307
subst 33296 33298 33256 33306 33308
refl 31962
law 33310
subst 33295 31962 33256 33309 33311
subst 33294 31962 31959 31969 33312
refl 33257
law 33314
subst 33293 33256 31959 33313 33315
subst 33261 33264 31540 33292 33316
subst 33261 31540 31353 33263 33317
mp 33258 33259 33318
intro 33319
gen 33320
mp 271 33255 33321
intro 33322
+ 248 1
= 33324 1
spec 251 1 3739
= 33324 0
= 33324 2
mul0 1
law 33329
refl 33324
law 33331
subst 33328 248 1 33330 33332
subst 33327 7046 1 7053 33333
mp 33325 33326 33334
intro 33335
mp 253 3739 33336
= 6834 255
spec 257 1 3739
= 6834 0
subst 33340 57 255 32578 6838
mp 33338 33339 33341
intro 33342
mp 259 33337 33343
intro 33344
mp 262 33323 33345
intro 33346
mp 192 3739 11575
intro 33348
dne 33349
intro 33350
gen 33351
gen 33352
mp 247 33347 33353
intro 33354
imp 2757 95
spec 215 8 29920
imp 672 664
spec 212 8 3739
spec 33358 0 33359
mp 206 33360 3739
mp 210 33357 33361
spec 32408 0 32409
subst 2757 0 8 3739 12722
mp 110 33363 33364
mp 114 3739 33365
intro 33366
mp 33356 33362 33367
intro 33368
gen 33369
gen 33370
mp 243 33355 33371
intro 33372
imp 123 95
= 227 226
* 118 199
= 226 33376
imp 33377 17679
imp 1888 33378
= 33376 227
imp 33380 2475
imp 27727 33381
all 33382
spec 232 8 3739
spec 33383 20 33384
spec 33379 0 33385
imp 32240 725
spec 212 20 3739
spec 33387 8 33388
mp 33374 33389 3739
mp 736 33386 33390
* 118 9
= 0 33392
refl 226
law 33394
subst 33393 226 227 3739 33395
mp 33375 33391 33396
subst 2436 8 20 33397 12714
mp 40 3739 33398
intro 33399
= 33376 226
imp 33401 17677
imp 138 33402
* 133 199
= 33404 227
imp 33405 12206
imp 26091 33406
all 33407
spec 232 20 3739
spec 33408 8 33409
spec 33403 0 33410
mp 123 33411 3739
mp 228 33412 3739
mp 40 3739 33413
intro 33414
mp 33374 33400 33415
intro 33416
dne 33417
intro 33418
gen 33419
gen 33420
gen 33421
mp 236 33373 33422
intro 33423
= 31766 1
= 133 134
= 0 18849
refl 18781
law 33428
subst 33427 18781 118 29107 33429
subst 33426 1 0 12723 33430
subst 11635 119 20 3739 33431
intro 33432
= 33009 1
= 11644 1
imp 33435 197
spec 224 70 3739
spec 33436 0 33437
+ 6067 8
= 33439 0
mulS 0 8
law 33441
refl 31766
law 33443
subst 2801 31766 33009 33442 33444
subst 33440 31766 1 3739 33445
mp 33434 33438 33446
mp 197 33433 33447
intro 33448
+ 33392 31766
+ 33392 1
= 33450 33451
+ 0 2800
= 33453 2
= 2800 1
imp 33454 33455
+ 0 32253
= 33457 16
= 32253 8
imp 33458 33459
all 33460
spec 49 31766 3739
spec 33461 1 33462
spec 33456 33392 33463
* 133 174
+ 33465 2800
= 33466 0
* 119 9
* 11712 174
= 33469 0
+ 33465 1
= 0 33471
add0 33392
law 33473
refl 33451
law 33475
subst 33472 33451 33392 33474 33476
= 0 33465
refl 33392
law 33479
subst 33478 33392 2519 3739 33480
subst 11743 33392 33451 33477 33481
* 0 174
= 33469 33483
refl 33468
law 33485
subst 33484 119 20 3739 33486
subst 33470 2519 33451 33482 33487
+ 14309 118
+ 70 33489
+ 0 33490
= 0 33469
* 11749 10638
+ 8 133
* 33494 11745
= 33495 0
+ 0 70
+ 33497 33489
+ 30827 0
+ 8 11644
= 33499 33500
spec 25 70 14829
spec 33501 33489 33502
* 0 10638
* 118 10638
+ 33504 33505
* 8 11745
* 133 11745
+ 33507 33508
= 33509 0
+ 33497 33505
+ 30827 33508
= 33512 33499
= 33508 0
+ 118 14309
spec 14985 14309 14986
+ 11755 154
* 133 57
+ 33518 152
= 33519 0
+ 118 154
+ 133 152
= 33522 134
refl 33521
law 33524
subst 33523 154 14309 29477 33525
= 33519 31130
spec 59 118 3739
refl 33517
law 33529
subst 33527 11755 118 33528 33530
subst 33520 33521 33515 33526 33531
* 133 254
+ 33518 11773
= 33533 33534
spec 30905 57 30906
spec 33535 8 33536
subst 33514 33517 33515 33532 33537
subst 33514 33515 33489 33516 33538
refl 33511
law 33540
subst 33513 33505 33489 33539 33541
+ 0 33508
= 33509 33543
= 33507 0
+ 58 70
+ 19016 6067
= 33547 11637
refl 33546
law 33549
subst 33548 58 0 19019 33550
spec 28290 8 28291
subst 33545 33546 33497 33551 33552
refl 33506
law 33554
subst 33544 33504 33497 33553 33555
subst 33510 33511 33498 33542 33556
* 33494 0
+ 65 11773
= 33558 33559
spec 85 118 28301
spec 33560 10638 33561
subst 33496 33506 33498 33557 33562
subst 33496 33498 33491 33503 33563
* 11749 9
* 33494 174
= 33566 33558
refl 33565
law 33568
subst 33567 9 10638 11807 33569
spec 14985 0 14986
subst 33484 119 11749 33571 33486
subst 33470 33565 33493 33570 33572
subst 33470 33493 33491 33564 33573
subst 33492 33468 33491 33574 33486
+ 33489 33497
+ 15628 133
+ 33577 30827
= 33578 0
+ 70 118
+ 0 33580
+ 14309 33581
+ 6067 133
+ 8 33583
+ 15628 33584
= 33585 0
+ 14309 33580
+ 0 33587
+ 15628 33583
+ 8 33589
= 33590 11
+ 15628 11644
+ 6067 30071
= 33592 33593
spec 31026 70 31027
spec 33594 118 33595
refl 33588
law 33597
subst 33591 33587 33490 33596 33598
spec 31026 0 31027
spec 30073 33580 33600
subst 33586 33588 33491 33599 33601
+ 118 33497
+ 14309 33603
+ 133 30827
+ 15628 33605
= 33606 30071
= 33605 0
+ 118 70
+ 0 33609
+ 133 6067
+ 8 33611
= 33612 11
spec 14985 70 14986
refl 33610
law 33615
subst 33613 33609 33580 33614 33616
spec 14907 70 14973
subst 33608 33610 33581 33617 33618
refl 33604
law 33620
subst 33607 33603 33581 33619 33621
+ 33577 0
+ 15628 134
= 33623 33624
+ 2225 8
+ 33626 0
= 33627 31022
all 33628
spec 26 14309 3739
spec 33629 118 33630
spec 33625 33497 33631
subst 33579 33604 33582 33622 33632
subst 33579 33582 33491 33602 33633
+ 33489 31766
+ 33577 2800
= 33636 33623
= 2800 0
= 2800 65
subst 33639 9 10638 11807 33444
subst 33638 33504 33497 33553 33640
refl 33635
law 33642
subst 33637 31766 33497 33641 33643
= 33466 33453
= 33465 0
= 33465 11773
subst 33647 9 10638 11807 33480
subst 33646 33505 33489 33539 33648
refl 33450
law 33650
subst 33645 33392 33489 33649 33651
subst 33467 33635 33576 33644 33652
subst 33467 33576 33491 33634 33653
subst 33467 33491 33468 33575 33654
subst 33467 33468 33451 33488 33655
mp 33452 33464 33656
mp 33425 33449 33657
mp 17677 3739 33658
intro 33659
gen 33660
mp 122 3739 33661
intro 33662
dne 33663
intro 33664
intro 33665
gen 33666
gen 33667
gen 33668
mp 233 33424 33669
intro 33670
+ 8 199
= 33672 1
= 199 1
imp 33673 33674
imp 223 33675
all 33676
= 2 1
imp 33678 406
ind 223
mp 33679 33680 32659
= 12 1
nz 11
law 33683
s 21
= 33685 0
+ 20 9
= 0 33687
addS 8 0
law 33689
refl 33672
law 33691
subst 33688 33672 12 33690 33692
subst 33686 33672 1 3739 33693
mp 33682 33684 33694
intro 33695
dne 33696
intro 33697
intro 33698
gen 33699
mp 33677 33681 33700
gen 33701
mp 225 33671 33702
intro 33703
spec 16049 0 16050
mp 114 33705 3739
mp 193 33706 3739
mp 192 32662 33707
mp 210 33708 3739
mp 16523 16524 33709
intro 33710
dne 33711
intro 33712
intro 33713
gen 33714
gen 33715
mp 221 33704 33716
intro 33717
spec 1881 0 3739
= 17771 0
= 0 139
refl 141
law 33722
subst 33721 141 20 3739 33723
subst 2417 20 141 33724 12756
= 17771 134
+ 57 11749
+ 118 199
+ 133 9
= 0 33729
= 33729 0
+ 118 254
+ 133 10638
= 33733 0
+ 57 119
+ 57 11712
= 33736 254
refl 33735
law 33738
subst 33737 119 11749 33571 33739
+ 133 254
+ 57 134
= 33741 33742
spec 14966 57 14967
spec 33743 0 33744
subst 33734 33735 33727 33740 33745
= 33729 134
refl 33728
law 33748
subst 33747 199 254 15326 33749
subst 33731 33732 33727 33746 33750
subst 33730 33728 33727 33751 33749
+ 28929 0
+ 28363 8
= 33754 0
+ 28363 0
= 33756 33742
spec 10642 118 10643
spec 33757 0 33758
subst 33755 33735 33727 33740 33759
= 17771 16
refl 548
law 33762
subst 33761 292 28929 29117 33763
subst 33720 33753 33727 33760 33764
subst 33720 33727 33728 33752 33765
subst 33726 199 8 31340 33766
subst 33720 141 20 33725 33767
mp 1846 33719 33768
intro 33769
mp 1883 3739 33770
intro 33771
gen 33772
mp 202 16754 33773
intro 33774
dne 33775
mp 1849 3739 33776
intro 33777
= 118 119
= 0 18781
refl 11793
law 33781
subst 33780 11793 20 30972 33782
subst 33779 1 0 12723 33783
subst 12187 28 8 3739 33784
mp 40 3739 33785
intro 33786
dne 33787
mp 1849 3739 33788
intro 33789
mp 198 33778 33790
intro 33791
dne 33792
mp 1849 3739 33793
intro 33794
gen 33795
mp 113 3739 33796
intro 33797
dne 33798
intro 33799
intro 33800
gen 33801
gen 33802
mp 217 33718 33803
intro 33804
imp 244 17579
all 33806
imp 212 33807
all 33808
imp 103 95
imp 33810 16687
all 33811
ind 212
mp 103 3739 6624
intro 33814
dne 33815
intro 33816
gen 33817
mp 33812 33813 33818
spec 181 0 3739
spec 180 20 33820
spec 33387 0 3739
imp 976 12426
spec 181 20 3739
spec 33823 0 33824
mp 127 33825 3739
subst 12402 199 8 31340 33826
mp 1849 3739 33827
intro 33828
mp 672 33822 33829
mp 664 33821 33830
subst 32236 199 8 31340 33831
mp 16575 3739 33832
intro 33833
gen 33834
mp 202 16754 33835
intro 33836
dne 33837
mp 17579 3739 33838
intro 33839
spec 103 9 3739
subst 17638 1 0 12723 33841
mp 17579 3739 33842
intro 33843
mp 198 33840 33844
intro 33845
dne 33846
intro 33847
gen 33848
intro 33849
gen 33850
mp 33809 33819 33851
mp 213 33805 33852
intro 33853
imp 33674 95
= 9 199
imp 33856 95
all 33857
imp 33858 95
imp 33855 33859
imp 204 33860
all 33861
imp 406 95
= 1 199
imp 33864 95
all 33865
imp 33866 95
imp 33863 33867
ind 204
mp 406 3739 4573
intro 33870
dne 33871
intro 33872
mp 33868 33869 33873
= 199 199
spec 33857 0 3739
refl 199
law 33877
mp 33875 33876 33878
intro 33879
intro 33880
intro 33881
gen 33882
mp 33862 33874 33883
mp 205 33854 33884
intro 33885
spec 116 0 3739
spec 115 8 33887
subst 2436 8 0 3739 12714
mp 2757 33888 33889
mp 210 32663 33890
mp 16523 16524 33891
intro 33892
intro 33893
gen 33894
gen 33895
mp 196 33886 33896
intro 33897
nz 0
law 33899
= 33672 11791
+ 0 9
= 33902 2
= 9 1
imp 33903 33904
+ 0 174
= 33906 16
= 174 8
imp 33907 33908
all 33909
spec 49 199 3739
spec 33910 1 33911
spec 33905 8 33912
= 33687 0
= 0 11793
refl 11791
law 33916
subst 33915 11791 8 11797 33917
subst 30593 8 11791 33918 3739
+ 20 10638
= 33920 0
+ 20 254
= 33922 30602
spec 14460 57 14461
spec 33923 0 33924
subst 33921 10640 30590 30600 33925
= 33687 28
subst 33927 199 254 15326 33692
subst 33914 14735 30590 33926 33928
subst 33914 30590 10 30612 33929
subst 33914 10 11791 33919 33930
mp 33901 33913 33931
mp 33674 33900 33932
mp 95 3739 33933
intro 33934
gen 33935
mp 185 3739 33936
intro 33937
dne 33938
intro 33939
gen 33940
mp 188 33898 33941
intro 33942
spec 12461 0 3739
= 11891 199
= 0 141
refl 28
law 33947
subst 33946 28 8 3739 33948
subst 2436 8 28 33949 12714
= 11891 0
+ 57 45
s 28
= 0 11892
= 11892 0
+ 45 57
+ 14948 57
= 33957 0
+ 0 11745
spec 14736 20 14738
+ 0 11788
+ 8 29100
= 33962 11
refl 33961
law 33964
subst 33963 11788 11745 30967 33965
+ 14948 0
= 33967 14458
spec 25 20 14829
spec 33968 57 33969
subst 33958 33961 33959 33966 33970
subst 33958 33959 33952 33960 33971
s 45
= 0 33957
+ 45 1
s 33975
+ 14948 1
s 33977
= 33978 199
add0 45
law 33980
refl 33976
law 33982
subst 33979 33975 45 33981 33983
addS 45 1
law 33985
subst 33958 33976 33973 33984 33986
refl 33956
law 33988
subst 33974 33956 33973 33987 33989
= 11892 199
refl 33953
law 33992
subst 33991 28 45 15214 33993
subst 33955 33973 33956 33990 33994
subst 33955 33956 33952 33972 33995
subst 33954 33953 33952 33996 33993
+ 28929 8
= 33998 0
+ 57 141
= 34000 254
refl 30602
law 34002
subst 34001 28 45 15214 34003
= 33753 33735
spec 10642 20 10643
spec 34005 0 34006
subst 33999 30602 33952 34004 34007
= 11891 16
refl 175
law 34010
subst 34009 174 11745 30982 34011
subst 33951 30601 33952 34008 34012
subst 33951 33952 33953 33997 34013
subst 33945 28 8 33950 34014
mp 176 33944 34015
intro 34016
mp 12463 3739 34017
intro 34018
gen 34019
mp 113 3739 34020
intro 34021
dne 34022
intro 34023
gen 34024
gen 34025
mp 182 33943 34026
intro 34027
spec 136 0 3739
+ 119 8
= 34030 21
= 15013 119
= 11712 118
imp 34032 34033
= 25809 11
= 25808 8
imp 34035 34036
all 34037
spec 43 119 3739
spec 34038 20 34039
spec 34034 8 34040
+ 11712 20
= 34042 0
+ 139 8
= 0 34044
= 34044 0
+ 14951 8
= 34047 0
+ 8 11749
spec 35 118 14462
+ 20 11712
= 34051 28
refl 14458
law 34053
subst 34052 119 11749 33571 34054
+ 14951 0
= 34056 14961
spec 14475 118 14476
spec 34057 0 34058
subst 34048 14458 34049 34055 34059
subst 34048 34049 14949 34050 34060
= 34044 16
refl 165
law 34063
subst 34062 141 14948 14987 34064
subst 34046 33967 14949 34061 34065
subst 34045 165 14949 34066 34064
+ 11749 8
+ 33494 20
= 34069 0
+ 33494 0
= 34071 14906
spec 25 118 14829
spec 34072 8 34073
subst 34070 14982 14949 14990 34074
= 34042 45
refl 34030
law 34077
subst 34076 119 11749 33571 34078
subst 34043 34068 14949 34075 34079
subst 34043 14949 165 34067 34080
subst 34043 165 21 3739 34081
mp 34031 34041 34082
mp 120 34029 34083
intro 34084
mp 138 3739 34085
intro 34086
gen 34087
mp 168 3739 34088
intro 34089
dne 34090
intro 34091
gen 34092
gen 34093
gen 34094
mp 173 34028 34095
intro 34096
= 11394 152
imp 34098 95
all 34099
imp 34100 95
+ 22412 0
= 34102 11393
imp 34103 95
all 34104
imp 34105 95
+ 14309 11773
+ 11393 34107
= 34108 152
spec 34104 34107 3739
+ 15628 70
+ 22412 34111
= 34112 6084
= 0 28041
refl 828
law 34115
subst 34114 828 133 3739 34116
subst 12026 133 828 34117 12575
* 28041 8
+ 15628 34119
+ 22412 34120
* 28041 0
= 34121 34122
= 0 11712
refl 119
law 34125
subst 34124 119 20 3739 34126
subst 2417 20 119 34127 12756
= 34121 0
+ 14309 2225
+ 12628 34130
+ 70 34131
* 828 119
* 28041 11712
= 0 34134
= 34134 0
+ 8 409
* 34137 11749
+ 20 549
* 34139 33494
= 34140 0
+ 70 14309
+ 12628 2225
+ 34142 34143
+ 6067 15628
+ 6062 15525
+ 34145 34146
= 34147 0
+ 14309 34143
+ 70 34149
+ 15628 34146
+ 6067 34151
= 34152 11644
+ 15628 28115
+ 6062 30071
= 34154 34155
spec 31026 12628 31027
spec 34156 2225 34157
refl 34150
law 34159
subst 34153 34149 34131 34158 34160
+ 34145 0
= 34162 33593
spec 23563 14309 23564
spec 34163 34143 34164
subst 34148 34150 34132 34161 34165
* 8 11749
* 409 11749
+ 34167 34168
* 20 33494
* 549 33494
+ 34170 34171
= 34172 0
+ 34142 34168
+ 34145 34171
= 34175 34162
= 34171 0
+ 2607 11393
+ 6105 22412
= 34179 0
+ 12628 11393
+ 6062 22412
= 34182 28115
refl 34181
law 34184
subst 34183 11393 2225 22415 34185
+ 0 22412
= 34179 34187
refl 34178
law 34189
subst 34188 2607 12628 22460 34190
subst 34180 34181 34143 34186 34191
* 549 11
+ 6105 19139
= 34193 34194
spec 22534 0 22535
spec 34195 118 34196
subst 34177 34178 34143 34192 34197
refl 34174
law 34199
subst 34176 34168 34143 34198 34200
+ 0 34171
= 34172 34202
= 34170 0
+ 65 14309
+ 75 15628
= 34206 30849
refl 34205
law 34208
subst 34207 65 70 22675 34209
spec 78 118 23087
subst 34204 34205 34142 34210 34211
refl 34169
law 34213
subst 34203 34167 34142 34212 34214
subst 34173 34174 34144 34201 34215
* 34139 0
+ 76 19139
= 34217 34218
spec 22709 409 22710
spec 34219 11749 34220
subst 34141 34169 34144 34216 34221
subst 34141 34144 34132 34166 34222
* 34137 119
* 34139 11712
= 34225 34217
refl 34224
law 34227
subst 34226 119 11749 33571 34228
* 0 11712
= 34134 34230
spec 21114 8 21115
refl 34133
law 34233
subst 34231 828 34137 34232 34234
subst 34136 34224 34138 34229 34235
subst 34136 34138 34132 34223 34236
subst 34135 34133 34132 34237 34234
+ 12628 14309
+ 70 34239
+ 2225 34240
+ 6062 15628
+ 6067 34242
+ 15525 34243
= 34244 0
+ 2225 34239
+ 70 34246
+ 15525 34242
+ 6067 34248
= 34249 11644
= 34248 0
+ 2225 14309
+ 12628 34252
+ 15525 15628
+ 6062 34254
= 34255 28115
+ 15525 0
+ 0 15525
= 34257 34258
spec 18 2225 3739
spec 34259 14309 34260
refl 34253
law 34262
subst 34256 34252 34130 34261 34263
+ 15525 28115
+ 6062 34257
= 34265 34266
+ 15559 11
+ 15559 0
+ 8 34269
= 34268 34270
all 34271
spec 37 2225 3739
spec 34272 12628 34273
spec 34267 14309 34274
subst 34251 34253 34131 34264 34275
refl 34247
law 34277
subst 34250 34246 34131 34276 34278
+ 15525 11644
+ 6067 34257
= 34280 34281
spec 34272 70 34273
spec 34282 34239 34283
subst 34245 34247 34132 34279 34284
* 828 0
+ 14309 34286
+ 2225 34287
+ 15525 34120
= 34289 34257
= 34120 0
+ 70 12628
+ 14309 34292
+ 6067 6062
+ 15628 34294
= 34295 0
+ 14309 12628
+ 70 34297
+ 15628 6062
+ 6067 34299
= 34300 11644
spec 30850 12628 30851
refl 34298
law 34303
subst 34301 34297 34239 34302 34304
spec 33594 12628 33595
subst 34296 34298 34240 34305 34306
= 34120 30071
= 34119 0
* 34137 0
* 34139 8
= 34311 0
+ 65 2607
+ 75 6105
= 34314 0
+ 70 2607
+ 6067 6105
= 34317 11644
refl 34316
law 34319
subst 34318 2607 12628 22460 34320
= 34314 23101
refl 34313
law 34323
subst 34322 65 70 22675 34324
subst 34315 34316 34292 34321 34325
spec 34219 0 34220
subst 34312 34313 34292 34326 34327
= 34119 70
refl 34286
law 34330
subst 34329 828 34137 34232 34331
subst 34309 34310 34292 34328 34332
refl 34287
law 34334
subst 34308 34286 34292 34333 34335
subst 34291 34293 34240 34307 34336
refl 34288
law 34338
subst 34290 34287 34240 34337 34339
+ 0 34120
= 34121 34341
+ 11393 34287
refl 34343
law 34344
subst 34342 11393 2225 22415 34345
subst 34129 34288 34241 34340 34346
subst 34129 34241 34132 34285 34347
subst 34129 34132 34133 34238 34348
subst 34123 119 20 34128 34349
subst 34113 828 133 34118 34350
mp 34109 34110 34351
intro 34352
mp 34106 3739 34353
intro 34354
gen 34355
mp 122 3739 34356
intro 34357
dne 34358
mp 34101 3739 34359
intro 34360
gen 34361
mp 137 3739 34362
intro 34363
dne 34364
intro 34365
intro 34366
gen 34367
gen 34368
gen 34369
gen 34370
mp 164 34097 34371
intro 34372
+ 1156 0
= 34374 139
imp 34375 95
all 34376
imp 34377 95
+ 11877 0
= 34379 1156
imp 34380 95
all 34381
imp 34382 95
+ 1156 11
= 34384 139
spec 34381 11 3739
+ 11877 21
= 34387 11749
+ 28041 0
= 34387 34389
= 34387 0
+ 118 409
+ 8 34392
+ 0 34393
+ 828 119
+ 28041 11712
= 0 34396
= 34396 0
+ 34137 11749
+ 34139 33494
= 34400 0
+ 0 34392
+ 8 34402
spec 35 34392 14462
+ 409 11749
+ 8 34405
+ 549 33494
+ 20 34407
= 34408 28
= 34407 0
+ 0 1156
+ 8 11877
= 34412 11
spec 21114 118 21115
refl 34411
law 34415
subst 34413 1156 34392 34414 34416
+ 549 11
+ 8 1227
= 34418 34419
spec 20981 0 20982
spec 34420 118 34421
subst 34410 34411 34402 34417 34422
refl 34406
law 34424
subst 34409 34405 34402 34423 34425
+ 34139 0
+ 20 1227
= 34427 34428
spec 14475 409 14476
spec 34429 11749 34430
subst 34401 34406 34403 34426 34431
subst 34401 34403 34394 34404 34432
+ 34137 119
+ 34139 11712
= 34435 34427
refl 34434
law 34437
subst 34436 119 11749 33571 34438
+ 0 11712
= 34396 34440
refl 34395
law 34442
subst 34441 828 34137 34232 34443
subst 34398 34434 34399 34439 34444
subst 34398 34399 34394 34433 34445
subst 34397 34395 34394 34446 34443
+ 34392 16
+ 133 549
+ 34449 14887
= 34450 0
+ 0 34137
+ 118 34452
+ 8 34139
+ 133 34454
= 34455 0
+ 118 34137
+ 0 34457
+ 133 34139
+ 8 34459
= 34460 11
spec 14962 409 14968
refl 34458
law 34463
subst 34461 34457 34393 34462 34464
spec 14907 34137 14973
subst 34456 34458 34394 34465 34466
+ 409 16
+ 118 34468
+ 549 14887
+ 133 34470
= 34471 134
= 34470 0
+ 0 828
+ 8 28041
= 34475 11
refl 34474
law 34477
subst 34476 828 34137 34232 34478
spec 34420 8 34421
subst 34473 34474 34452 34479 34480
refl 34469
law 34482
subst 34472 34468 34452 34481 34483
+ 34449 0
+ 133 1227
= 34485 34486
spec 15001 409 15002
spec 34487 16 34488
subst 34451 34469 34453 34484 34489
subst 34451 34453 34394 34467 34490
+ 34392 11
+ 34449 21
= 34493 34485
refl 34492
law 34495
subst 34494 11 16 14467 34496
= 34387 15037
refl 34384
law 34499
subst 34498 1156 34392 34414 34500
subst 34391 34492 34448 34497 34501
subst 34391 34448 34394 34491 34502
subst 34391 34394 34395 34447 34503
subst 34390 119 20 34128 34504
subst 34388 828 133 34118 34505
mp 34385 34386 34506
intro 34507
mp 34383 3739 34508
intro 34509
gen 34510
mp 122 3739 34511
intro 34512
dne 34513
mp 34378 3739 34514
intro 34515
gen 34516
mp 137 3739 34517
intro 34518
dne 34519
intro 34520
intro 34521
gen 34522
gen 34523
gen 34524
gen 34525
mp 151 34373 34526
intro 34527
= 14905 20
spec 12444 11 3739
+ 409 21
= 34531 0
= 34531 16
= 0 25808
subst 34534 11712 118 3739 25929
subst 2550 118 11712 34535 17103
+ 0 33494
+ 25808 8
= 0 34538
= 34538 0
+ 26098 8
= 34541 0
+ 8 12561
spec 35 133 14462
+ 20 828
= 34545 28
spec 23543 0 23544
refl 14906
law 34548
subst 34546 134 12561 34547 34549
+ 26098 0
+ 20 2557
= 34551 34552
spec 14475 133 14476
spec 34553 0 34554
subst 34542 14906 34543 34550 34555
subst 34542 34543 34537 34544 34556
= 34538 16
spec 23543 8 23544
refl 15013
law 34560
subst 34558 11712 33494 34559 34561
subst 34540 34071 34537 34557 34562
subst 34539 15013 34537 34563 34561
+ 133 16
+ 409 14887
= 34566 0
+ 8 25808
= 34568 11
refl 34440
law 34570
subst 34569 11712 33494 34559 34571
all 34420
spec 37 133 3739
spec 34573 0 34574
spec 14965 8 34575
subst 34567 34440 34537 34572 34576
= 34531 2557
refl 14905
law 34579
subst 34578 11 16 14467 34580
subst 34532 34565 34537 34577 34581
subst 34532 34537 15013 34564 34582
subst 34533 11712 118 34536 34583
subst 34532 119 20 34128 34584
mp 34529 34530 34585
intro 34586
mp 12446 3739 34587
intro 34588
gen 34589
mp 122 3739 34590
intro 34591
dne 34592
mp 27727 3739 34593
intro 34594
gen 34595
mp 122 3739 34596
intro 34597
dne 34598
intro 34599
intro 34600
gen 34601
gen 34602
gen 34603
mp 132 34528 34604
intro 34605
= 11791 0
spec 112 1 3739
= 11793 0
subst 34609 8 0 3739 11797
mp 34607 34608 34610
intro 34611
intro 34612
gen 34613
gen 34614
mp 117 34606 34615
intro 34616
= 2261 199
spec 106 57 3739
= 0 9
subst 34620 199 254 15326 33878
subst 15314 254 199 34621 14787
mp 34618 34619 34622
intro 34623
gen 34624
mp 109 34617 34625
intro 34626
spec 101 0 3739
mp 6 34628 12136
intro 34629
gen 34630
mp 104 34627 34631
intro 34632
spec 96 1 3739
mp 3 34634 15318
intro 34635
gen 34636
mp 99 34633 34637
intro 34638
* 75 199
* 20 227
= 34640 34641
imp 90 34642
all 34643
* 8 51
= 578 34645
ind 90
* 75 1
= 34648 0
* 20 1
= 34650 76
= 0 32721
mul0 0
law 34653
refl 51
law 34655
subst 34652 51 1 34654 34656
refl 32721
law 34658
subst 34651 1 51 34657 34659
= 0 34650
mul0 8
law 34662
subst 34661 32721 1 34663 34659
subst 6618 32721 34645 34660 34664
mul0 65
law 34666
subst 34649 1 34645 34665 34667
mp 34646 34647 34668
* 374 9
= 34670 0
+ 88 75
* 374 8
+ 34673 374
= 34674 0
+ 89 75
+ 31263 374
= 34677 0
+ 65 8
* 20 34679
+ 75 20
* 118 34681
= 34682 638
= 0 2519
mulS 8 0
law 34685
refl 227
law 34687
subst 34684 227 34679 34686 34688
refl 34680
law 34690
subst 34683 34679 227 34689 34691
= 0 34682
* 118 349
+ 31263 638
= 34694 34695
spec 11776 65 11777
spec 34696 8 34697
subst 34693 34680 34676 34698 34691
subst 34678 34680 34641 34692 34699
= 34674 11762
refl 34672
law 34702
subst 34701 88 89 3739 34703
subst 34675 34676 34641 34700 34704
mulS 75 0
law 34706
subst 34671 34672 34641 34705 34707
intro 34708
gen 34709
mp 34644 34669 34710
gen 34711
gen 34712
mp 93 34639 34713
intro 34714
* 2269 8
= 34716 0
* 0 21
* 8 2269
= 34719 0
+ 6124 70
+ 14309 6067
= 34722 0
+ 76 70
+ 154 6067
= 34725 2529
spec 72 0 3739
spec 71 8 34727
refl 34724
law 34729
subst 34726 70 65 34728 34730
= 34722 11637
spec 71 20 34727
refl 34721
law 34734
subst 34732 6124 76 34733 34735
subst 34723 34724 83 34731 34736
* 8 119
+ 14309 65
= 34738 34739
spec 79 20 28276
spec 34740 8 34741
subst 34720 34721 83 34737 34742
* 2269 0
* 0 2269
= 34744 34745
spec 72 21 3739
spec 34746 0 34747
subst 34717 34718 83 34743 34748
gen 34749
gen 34750
gen 34751
mp 87 34715 34752
intro 34753
* 20 33672
+ 75 226
= 34755 34756
imp 78 34757
all 34758
* 8 2
+ 65 32721
= 34760 34761
ind 78
* 20 11791
= 34764 0
= 75 0
+ 65 1
+ 75 1
= 34768 349
refl 34767
law 34770
subst 34769 1 32721 34664 34771
= 0 34768
add0 65
law 34774
subst 34773 34767 65 34775 34771
subst 34766 34767 34761 34772 34776
= 34764 76
refl 34760
law 34779
subst 34778 2 0 15318 34780
subst 34765 65 34761 34777 34781
mp 34762 34763 34782
* 118 33687
= 34784 0
* 20 12
* 118 33685
= 34787 0
+ 74 20
* 118 21
+ 34790 118
= 34791 0
+ 77 20
+ 374 154
+ 34794 118
= 34795 0
+ 76 20
+ 75 34797
+ 154 118
+ 374 34799
= 34800 375
mulS 20 0
law 34802
subst 33393 226 34797 34803 33395
refl 34798
law 34805
subst 34801 34797 226 34804 34806
+ 34794 0
+ 374 2529
= 34808 34809
+ 12191 0
+ 2459 11
= 34811 34812
all 34813
spec 26 75 3739
spec 34814 76 34815
spec 34810 20 34816
subst 34796 34798 34756 34807 34817
= 34791 11749
refl 34789
law 34820
subst 34819 74 77 3739 34821
subst 34792 34793 34756 34818 34822
mulS 20 11
law 34824
subst 34788 34789 34756 34823 34825
= 34784 638
refl 34755
law 34828
subst 34827 33672 12 33690 34829
subst 34785 34786 34756 34826 34830
intro 34831
gen 34832
mp 34759 34783 34833
gen 34834
gen 34835
mp 81 34754 34836
intro 34837
= 227 32085
imp 71 34839
all 34840
= 51 54
ind 71
= 32721 0
= 0 12138
spec 55 0 3739
refl 54
law 34847
subst 34845 54 1 34846 34848
subst 34844 1 54 34849 34654
mp 34842 34843 34850
= 2519 0
= 34681 0
+ 70 8
= 0 25496
spec 68 0 3739
spec 67 8 34856
refl 32085
law 34858
subst 34855 32085 34854 34857 34859
= 34681 45
refl 34679
law 34862
subst 34861 65 70 3739 34863
subst 34853 34854 32085 34860 34864
subst 34852 34679 32085 34865 34686
intro 34866
gen 34867
mp 34841 34851 34868
gen 34869
mp 73 34838 34870
intro 34871
* 9 199
+ 227 199
= 34873 34874
imp 67 34875
all 34876
+ 51 1
= 32898 34878
ind 67
= 32902 0
+ 32721 1
= 0 34882
add0 51
law 34884
refl 34878
law 34886
subst 34883 34878 51 34885 34887
subst 6618 51 34878 34888 34657
subst 34881 1 34878 34889 32906
mp 34879 34880 34890
* 174 9
= 34892 0
+ 448 174
= 34894 0
+ 66 9
+ 75 8
+ 34897 174
= 34898 0
+ 66 8
s 34900
+ 34897 20
s 34902
= 34903 0
+ 34679 0
s 34905
+ 34681 8
s 34907
= 34908 0
+ 34679 199
+ 34681 9
= 34911 33902
refl 34910
law 34913
subst 34912 34679 227 34689 34914
= 0 34911
addS 34679 0
law 34917
subst 34916 34910 34906 34918 34914
subst 34909 34910 34874 34915 34919
= 34903 199
+ 34897 0
+ 349 8
= 34922 34923
+ 798 0
+ 375 8
= 34925 34926
all 34927
spec 32 65 3739
spec 34928 0 34929
spec 34924 8 34930
refl 34901
law 34932
subst 34921 34900 34905 34931 34933
subst 34904 34906 34874 34920 34934
addS 66 8
law 34936
subst 34899 34901 34874 34935 34937
= 34894 33906
subst 34939 64 66 3739 33017
subst 34895 34896 34874 34938 34940
mulS 9 0
law 34942
subst 34893 33015 34874 34941 34943
intro 34944
gen 34945
mp 34877 34891 34946
gen 34947
mp 69 34872 34948
intro 34949
* 57 199
= 34951 199
imp 62 34952
all 34953
* 57 1
= 34955 1
ind 62
mul0 57
law 34958
mp 34956 34957 34959
* 57 9
= 34961 0
+ 61 57
+ 413 57
= 34964 0
+ 61 1
s 34966
+ 413 1
s 34968
= 34969 0
s 61
= 414 199
refl 34971
law 34973
subst 34972 61 0 3739 34974
= 34969 199
add0 61
law 34977
refl 34967
law 34979
subst 34976 34966 61 34978 34980
subst 34970 34971 199 34975 34981
addS 61 1
law 34983
subst 34965 34967 199 34982 34984
mulS 57 0
law 34986
subst 34962 34963 199 34985 34987
intro 34988
gen 34989
mp 34954 34960 34990
mp 63 34950 34991
intro 34992
= 19016 0
+ 51 0
+ 32721 8
= 34996 0
= 34996 16
refl 34995
law 34999
subst 34998 51 1 34654 35000
subst 34997 5 0 12136 35001
mulS 0 1
law 35003
subst 34994 34995 0 35002 35004
gen 35005
mp 60 34993 35006
intro 35007
* 1 199
= 35009 1
imp 55 35010
all 35011
= 248 1
ind 55
mp 35013 35014 33330
* 1 9
= 35016 0
+ 54 1
+ 12138 1
= 35019 0
add0 54
law 35021
subst 35020 54 1 3739 35022
mulS 1 0
law 35024
subst 35017 35018 1 35023 35025
intro 35026
gen 35027
mp 35012 35015 35028
mp 56 35008 35029
intro 35030
gen 34654
mp 53 35031 35032
intro 35033
= 119 28
imp 35035 17677
= 134 11
imp 35037 12206
all 35038
spec 43 20 3739
spec 35039 8 35040
spec 35036 0 35041
= 141 0
= 14948 0
spec 17 8 14786
subst 35044 16 11 35045 3739
subst 35043 45 11 35046 15214
mp 39 35042 35047
intro 35048
gen 35049
gen 35050
gen 35051
mp 50 35034 35052
intro 35053
+ 20 199
= 35055 33672
imp 35056 40
imp 41 35057
all 35058
= 11791 2
imp 35060 110
ind 41
subst 34609 2 0 15318 3739
subst 2476 11791 0 35063 33918
intro 35064
mp 35061 35062 35065
= 33953 12
inj 28 11
law 35068
+ 118 9
= 35070 0
subst 35071 33672 12 33690 3739
= 0 35070
addS 20 0
law 35074
refl 35055
law 35076
subst 35073 35055 33953 35075 35077
subst 33955 35055 12 35072 35078
mp 35067 35069 35079
mp 39 3739 35080
intro 35081
intro 35082
gen 35083
mp 35059 35066 35084
gen 35085
gen 35086
mp 44 35054 35087
intro 35088
+ 118 21
= 35090 0
+ 2269 8
= 35092 0
+ 14887 0
+ 15040 0
= 35095 14903
spec 14475 20 14476
spec 35096 0 35097
= 35092 16
spec 11750 8 11751
refl 22
law 35101
subst 35099 21 14887 35100 35102
subst 35093 35094 34 35098 35103
= 0 35092
+ 2269 0
= 35106 14902
spec 15015 8 15016
spec 35107 0 35108
subst 35105 22 23 35109 35102
subst 35091 22 34 35104 35110
gen 35111
gen 35112
gen 35113
mp 38 35089 35114
intro 35115
+ 20 16
+ 141 20
= 0 35118
spec 15015 0 15016
spec 14474 8 35120
refl 29
law 35122
subst 35119 29 35117 35121 35123
= 35090 119
refl 23
law 35126
subst 35125 11 16 14467 35127
subst 35091 35117 29 35124 35128
subst 35093 23 29 35129 35109
gen 35130
gen 35131
gen 35132
mp 33 35116 35133
intro 35134
+ 21 199
+ 20 33672
= 35136 35137
imp 24 35138
all 35139
+ 11 1
+ 8 2
= 35141 35142
ind 24
+ 21 1
= 35145 0
= 21 28
= 0 11791
refl 2
law 35149
subst 35148 2 0 15318 35150
subst 35147 0 2 35151 18593
add0 11
law 35153
subst 35146 11 35142 35152 35154
mp 35143 35144 35155
+ 2269 9
= 35157 0
s 22
s 35092
= 35160 0
s 23
s 35090
= 35163 0
+ 20 12
+ 118 33685
= 35166 119
refl 35165
law 35168
subst 35167 12 33672 33693 35169
= 0 35166
addS 20 11
law 35172
subst 35171 35165 35162 35173 35169
subst 35164 35165 35137 35170 35174
= 35160 199
refl 35159
law 35177
subst 35176 22 23 3739 35178
subst 35161 35162 35137 35175 35179
addS 21 0
law 35181
subst 35158 35159 35137 35180 35182
intro 35183
gen 35184
mp 35140 35156 35185
gen 35186
gen 35187
mp 27 35135 35188
intro 35189
= 33672 30585
imp 17 35191
all 35192
= 2 5
ind 17
= 0 24851
refl 5
law 35197
subst 35196 5 0 12136 35198
subst 34607 0 5 35199 15318
mp 35194 35195 35200
s 16
= 0 30588
spec 14 0 3739
spec 13 8 35204
subst 35203 30585 35202 35205 30617
= 33685 199
refl 12
law 35208
subst 35207 11 16 3739 35209
subst 33686 35202 30585 35206 35210
subst 33914 12 30585 35211 33690
intro 35212
gen 35213
mp 35193 35201 35214
gen 35215
mp 19 35190 35216
intro 35217
+ 9 199
s 33672
= 35219 35220
imp 13 35221
all 35222
+ 199 1
= 35224 15315
ind 13
+ 9 1
= 35227 0
subst 33856 0 2 35151 33878
add0 199
law 35230
subst 35228 199 15315 35229 35231
mp 35225 35226 35232
+ 174 9
= 35234 0
s 10
s 30591
= 35237 0
s 12
s 33685
= 35240 199
refl 35239
law 35242
subst 35241 12 33672 33693 35243
= 35237 199
refl 35236
law 35246
subst 35245 10 12 3739 35247
subst 35238 35239 35220 35244 35248
addS 9 0
law 35250
subst 35235 35236 35220 35249 35251
intro 35252
gen 35253
mp 35223 35233 35254
gen 35255
mp 15 35218 35256
intro 35257
+ 1 199
= 35259 199
imp 6 35260
all 35261
= 7046 1
ind 6
mp 35263 35264 7053
+ 1 9
= 35266 0
s 5
s 24851
= 35269 199
refl 35268
law 35271
subst 35270 5 0 3739 35272
addS 1 0
law 35274
subst 35267 35268 199 35273 35275
intro 35276
gen 35277
mp 35262 35265 35278
mp 7 35258 35279
intro 35280
gen 15318
mp 4 35281 35282"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 10
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 14
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 10
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 2
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 4
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 6
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 7
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 1
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 1
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 7
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 7
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 20
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take Peanis.Theory.pa part14.rest 18
theorem result15 : part15.passed := by decide +kernel
noncomputable def part16 := take Peanis.Theory.pa part15.rest 9
theorem result16 : part16.passed := by decide +kernel
noncomputable def part17 := take Peanis.Theory.pa part16.rest 7
theorem result17 : part17.passed := by decide +kernel
noncomputable def part18 := take Peanis.Theory.pa part17.rest 3
theorem result18 : part18.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part18.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 10 result1
    (link Peanis.Theory.pa target part1.rest 14 result2
    (link Peanis.Theory.pa target part2.rest 10 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 2 result6
    (link Peanis.Theory.pa target part6.rest 4 result7
    (link Peanis.Theory.pa target part7.rest 6 result8
    (link Peanis.Theory.pa target part8.rest 7 result9
    (link Peanis.Theory.pa target part9.rest 1 result10
    (link Peanis.Theory.pa target part10.rest 1 result11
    (link Peanis.Theory.pa target part11.rest 7 result12
    (link Peanis.Theory.pa target part12.rest 7 result13
    (link Peanis.Theory.pa target part13.rest 20 result14
    (link Peanis.Theory.pa target part14.rest 18 result15
    (link Peanis.Theory.pa target part15.rest 9 result16
    (link Peanis.Theory.pa target part16.rest 7 result17
    (link Peanis.Theory.pa target part17.rest 3 result18 bodyOk)))))))))))))))))))
theorem exportedNegative :
    ((((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, ((((((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = n5) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((n9 * n10) = n5) → False)) → False) → (((n9 = (Nat.succ 0)) → False) → (n9 = n5)))) → False)) → False) → ((∀ n9 : Nat, ((((((∀ n10 : Nat, (((n5 + n10) = (Nat.succ 0)) → False)) → False) → (n7 = 0)) → (((((n0 = 0) → (n7 = 0)) → (((((∀ n10 : Nat, (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n7) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ (n14 * n5)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 * n5))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n10 * n9) = n0) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = n5) → False)) → False) → (((n0 = 0) → False) → (((∀ n10 : Nat, (((n5 * n10) = n9) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = n5) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((n9 * n10) = n5) → False)) → False) → (((n9 = (Nat.succ 0)) → False) → (n9 = n5)))) → False)) → False) → False) → (n7 = 0)) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n7) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ (n12 * n5)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * n5))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n7) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n7) * n10))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ (n6 * n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n9 : Nat, ((n3 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n8))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n5) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n7)) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ (n0 + n5))) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = (Nat.succ (n0 + n5))) → False)) → False) → (((n8 = (Nat.succ 0)) → False) → (n8 = (Nat.succ (n0 + n5)))))) → False)) → False) → (n7 = (n6 * (Nat.succ (n0 + n5))))) → (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ (n0 + n5))) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = (Nat.succ (n0 + n5))) → False)) → False) → (((n8 = (Nat.succ 0)) → False) → (n8 = (Nat.succ (n0 + n5)))))) → False)) → False) → False) → (n7 = n6)) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → ((∀ n0 : Nat, ((∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n4) + n7) = n0) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n6)) → False)) → False) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ n4)) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = (Nat.succ n4)) → False)) → False) → (((n7 = (Nat.succ 0)) → False) → (n7 = (Nat.succ n4))))) → False)) → False) → (n6 = (n5 * (Nat.succ n4)))) → (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ n4)) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = (Nat.succ n4)) → False)) → False) → (((n7 = (Nat.succ 0)) → False) → (n7 = (Nat.succ n4))))) → False)) → False) → False) → (n6 = n5)) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → False)) → False) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ (Nat.succ (Nat.succ 0))) + n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n4) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n4) → False)) → False) → (((n5 = (Nat.succ 0)) → False) → (n5 = n4)))) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n0) + n5) = n4) → False)) → False) → ((∀ n5 : Nat, ((((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) + n5) = n4) → False)) → False)))) → ((((((Nat.succ (Nat.succ (Nat.succ 0))) = 0) → (n1 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ (Nat.succ (Nat.succ 0)))) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (Nat.succ (Nat.succ (Nat.succ 0)))) → False)) → False) → (((((Nat.succ (Nat.succ (Nat.succ 0))) * n1) + n4) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n4 : Nat, ((((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) + n4) = n0) → False)) → False) → (n2 = 0)) → ((((∀ n4 : Nat, (((n0 + n4) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((n0 + n4) = ((Nat.succ (Nat.succ 0)) * n0)) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n9))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n0) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n6 * n7) * n2) = n5) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ n1)) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, ((((((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = n6) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((n10 * n11) = n6) → False)) → False) → (((n10 = (Nat.succ 0)) → False) → (n10 = n6)))) → False)) → False) → ((∀ n10 : Nat, ((((((∀ n11 : Nat, (((n6 + n11) = (Nat.succ 0)) → False)) → False) → (n8 = 0)) → (((((n2 = 0) → (n8 = 0)) → (((((∀ n11 : Nat, (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n8) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ (n15 * n6)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 * n6))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n8) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n8) * n13))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n11 * n10) = n2) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = n6) → False)) → False) → (((n2 = 0) → False) → (((∀ n11 : Nat, (((n6 * n11) = n10) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = n6) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((n10 * n11) = n6) → False)) → False) → (((n10 = (Nat.succ 0)) → False) → (n10 = n6)))) → False)) → False) → False) → (n8 = 0)) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n8) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ (n13 * n6)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * n6))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n8) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n8) * n11))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ (n7 * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n10 : Nat, ((n4 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n9))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n2 = n3)))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ 0) + n11) = n0) → False)) → False) → (((((∀ n11 : Nat, ((((n1 * n1) + n11) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → (((∀ n11 : Nat, ((((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) + n11) = ((Nat.succ n1) * (Nat.succ n1))) → False)) → False) → False)) → False) → ((((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) + n11) = n0) → False)) → False) → (n3 = 0)) → ((((∀ n11 : Nat, (((n0 + n11) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → ((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((((n0 + n11) = ((Nat.succ (Nat.succ 0)) * n0)) → (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n12) + n17) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n16))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = n0) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n13) + n17) = (Nat.succ ((Nat.succ n0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n0) * n16))) + n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = n11) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n14) + n17) = (Nat.succ ((Nat.succ n11) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n11) * n16))) + n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n13 * n14) * n3) = n12) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n1) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ (n14 * ((Nat.succ (Nat.succ 0)) * n0))) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 * ((Nat.succ (Nat.succ 0)) * n0)))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n4) + n13) = (Nat.succ ((Nat.succ n1) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n1) * n12))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n11 : Nat, ((n5 = ((n11 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n6))) → False)) → False) → (((∀ n11 : Nat, ((n5 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n6))) + n7)) → False)) → False) → False)) → False) → ((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ n2)) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n6))) → False)) → False) → (((∀ n13 : Nat, ((n5 = ((n13 * (Nat.succ ((Nat.succ n11) * n6))) + n12)) → False)) → False) → False)) → False) → ((∀ n13 : Nat, (((∀ n14 : Nat, ((((((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = n11) → False)) → False) → ((∀ n15 : Nat, (((∀ n16 : Nat, (((n15 * n16) = n11) → False)) → False) → (((n15 = (Nat.succ 0)) → False) → (n15 = n11)))) → False)) → False) → ((∀ n15 : Nat, ((((((∀ n16 : Nat, (((n11 + n16) = (Nat.succ 0)) → False)) → False) → (n13 = 0)) → (((((n3 = 0) → (n13 = 0)) → (((((∀ n16 : Nat, (((((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n19) + n21) = n13) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, ((((Nat.succ (n20 * n11)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + (n20 * n11))) → False)) → False) → False)) → False))))) → (((((∀ n19 : Nat, ((((Nat.succ n16) + n19) = (Nat.succ ((Nat.succ n13) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ n13) * n18))) + n16)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n16 * n15) = n3) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = n11) → False)) → False) → (((n3 = 0) → False) → (((∀ n16 : Nat, (((n11 * n16) = n15) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = n11) → False)) → False) → ((∀ n15 : Nat, (((∀ n16 : Nat, (((n15 * n16) = n11) → False)) → False) → (((n15 = (Nat.succ 0)) → False) → (n15 = n11)))) → False)) → False) → False) → (n13 = 0)) → False)) → False) → (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = n13) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ (n18 * n11)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + (n18 * n11))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n14) + n17) = (Nat.succ ((Nat.succ n13) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n13) * n16))) + n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ (n12 * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n6))) → False)) → False) → (((∀ n15 : Nat, ((n5 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n6))) + (n12 * n14))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n11 : Nat, ((n8 = ((n11 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n2) * n9))) → False)) → False) → (((∀ n11 : Nat, ((n8 = ((n11 * (Nat.succ ((Nat.succ n2) * n9))) + n10)) → False)) → False) → False)) → False) → ((∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n11) + n14) = n2) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n11) * n9))) → False)) → False) → (((∀ n14 : Nat, ((n8 = ((n14 * (Nat.succ ((Nat.succ n11) * n9))) + n12)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n9))) → False)) → False) → (((∀ n14 : Nat, ((n8 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n9))) + n13)) → False)) → False) → False)) → False) → (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ n11)) → False)) → False) → ((∀ n14 : Nat, (((∀ n15 : Nat, (((n14 * n15) = (Nat.succ n11)) → False)) → False) → (((n14 = (Nat.succ 0)) → False) → (n14 = (Nat.succ n11))))) → False)) → False) → (n13 = (n12 * (Nat.succ n11)))) → (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ n11)) → False)) → False) → ((∀ n14 : Nat, (((∀ n15 : Nat, (((n14 * n15) = (Nat.succ n11)) → False)) → False) → (((n14 = (Nat.succ 0)) → False) → (n14 = (Nat.succ n11))))) → False)) → False) → False) → (n13 = n12)) → False)) → False))))))) → ((∀ n11 : Nat, (((n7 + n11) = (n4 * n10)) → False)) → False)))))))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n2) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n5 : Nat, ((n0 = ((n5 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n3) + n5) = (Nat.succ ((Nat.succ n2) * n1))) → False)) → False) → (((∀ n5 : Nat, ((n0 = ((n5 * (Nat.succ ((Nat.succ n2) * n1))) + n3)) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n5) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n5) * n1))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n1))) + n7)) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ n5)) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = (Nat.succ n5)) → False)) → False) → (((n8 = (Nat.succ 0)) → False) → (n8 = (Nat.succ n5))))) → False)) → False) → (n7 = (n6 * (Nat.succ n5)))) → (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ n5)) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = (Nat.succ n5)) → False)) → False) → (((n8 = (Nat.succ 0)) → False) → (n8 = (Nat.succ n5))))) → False)) → False) → False) → (n7 = n6)) → False)) → False))))))) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((n3 + n5) = n4) → False)) → False))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (Nat.succ 0)) + 0)) + 0)) + 0)) + 0)) + 0)) + 0)) + 0)) + 0)) + 0) + n6) = n0) → False)) → False) → (((((∀ n6 : Nat, ((((n1 * n1) + n6) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) + n6) = ((Nat.succ n1) * (Nat.succ n1))) → False)) → False) → False)) → False) → ((((((Nat.succ (Nat.succ (Nat.succ 0))) = 0) → (n2 = 0)) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ (Nat.succ (Nat.succ 0)))) → False)) → False) → ((∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ (Nat.succ (Nat.succ 0)))) → False)) → False) → (((((Nat.succ (Nat.succ (Nat.succ 0))) * n2) + n6) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n1) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * ((Nat.succ (Nat.succ 0)) * n0))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * ((Nat.succ (Nat.succ 0)) * n0)))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ n1) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n2) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n2) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n0) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n0) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (((((n0 * n3) * n4) + n6) = n5) → False)) → False))))))))))))) → ((∀ n0 : Nat, (((∀ n1 : Nat, ((((Nat.succ 0) + n1) = n0) → False)) → False) → (((∀ n1 : Nat, ((((Nat.succ n0) + n1) = (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (Nat.succ 0)) + 0)) + 0)) + 0)) + 0)) + 0)) + (Nat.succ 0))) + 0)) + 0)) + (Nat.succ 0))) → False)) → False) → ((∀ n1 : Nat, (((((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))) → False)) → False) → (((((∀ n2 : Nat, ((((Nat.succ n0) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, (((n1 + n2) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n0) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n1) + n5) = (Nat.succ ((Nat.succ n0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((∀ n3 : Nat, ((((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) + n3) = n0) → False)) → False) → (n2 = 0)) → ((((∀ n3 : Nat, (((n0 + n3) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((n0 + n3) = ((Nat.succ (Nat.succ 0)) * n0)) → (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n8))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n0) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n3) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n3) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n5 * n6) * n2) = n4) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ n1) + n3) = (n0 * n2)) → False)) → False))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n0) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n1) + n5) = (Nat.succ ((Nat.succ n0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((∀ n3 : Nat, ((((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) + n3) = n0) → False)) → False) → (n2 = 0)) → ((((∀ n3 : Nat, (((n0 + n3) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((n0 + n3) = ((Nat.succ (Nat.succ 0)) * n0)) → (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n8))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n0) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n3) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n3) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n5 * n6) * n2) = n4) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n3 : Nat, (((n1 + n3) = (((Nat.succ (Nat.succ 0)) * n0) * n2)) → False)) → False))))))) → False)) → False) → (∀ n0 : Nat, (((n0 = 0) → False) → ((∀ n1 : Nat, (((((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))) → False)) → False) → (((((∀ n2 : Nat, ((((Nat.succ n0) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, (((n1 + n2) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ (((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)))) ∧ (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → (∃ n7 : Nat, (∃ n8 : Nat, (((((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = n5)) ∧ (∀ n9 : Nat, ((∃ n10 : Nat, ((n9 * n10) = n5)) → (((n9 = (Nat.succ 0)) → False) → (n9 = n5))))) → (∃ n9 : Nat, (((∃ n10 : Nat, ((n5 + n10) = (Nat.succ 0))) → (n7 = 0)) ∧ (((n0 = 0) → (n7 = 0)) ∧ ((∃ n10 : Nat, ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n7)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ (n14 * n5)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 * n5))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)))))))) ∧ ((n10 * n9) = n0))) ∧ ((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = n5)) → (((n0 = 0) → False) → ((∃ n10 : Nat, ((n5 * n10) = n9)) → False)))))))) ∧ ((((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = n5)) ∧ (∀ n9 : Nat, ((∃ n10 : Nat, ((n9 * n10) = n5)) → (((n9 = (Nat.succ 0)) → False) → (n9 = n5))))) → False) → (n7 = 0))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n7)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ (n12 * n5)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * n5))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n7) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n7) * n10))) + n8)))))))) ∧ ((∃ n9 : Nat, (((Nat.succ (n6 * n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n9 : Nat, (n3 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n8)))))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ (((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)))) ∧ (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n5) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n7)))) → ((((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ (n0 + n5)))) ∧ (∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = (Nat.succ (n0 + n5)))) → (((n8 = (Nat.succ 0)) → False) → (n8 = (Nat.succ (n0 + n5))))))) → (n7 = (n6 * (Nat.succ (n0 + n5))))) ∧ ((((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ (n0 + n5)))) ∧ (∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = (Nat.succ (n0 + n5)))) → (((n8 = (Nat.succ 0)) → False) → (n8 = (Nat.succ (n0 + n5))))))) → False) → (n7 = n6)))))))))))))))) ∧ (∀ n0 : Nat, (∃ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))))) ∧ (((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)))) ∧ (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n4) + n7) = n0)) → (((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n6)))) → ((((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ n4))) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = (Nat.succ n4))) → (((n7 = (Nat.succ 0)) → False) → (n7 = (Nat.succ n4)))))) → (n6 = (n5 * (Nat.succ n4)))) ∧ ((((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ n4))) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = (Nat.succ n4))) → (((n7 = (Nat.succ 0)) → False) → (n7 = (Nat.succ n4)))))) → False) → (n6 = n5))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ (Nat.succ (Nat.succ 0))) + n4) = n0)) → ((∀ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n4)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n4)) → (((n5 = (Nat.succ 0)) → False) → (n5 = n4))))) → ((∃ n5 : Nat, (((Nat.succ n0) + n5) = n4)) → (∃ n5 : Nat, (((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) + n5) = n4))))) → (((((Nat.succ (Nat.succ (Nat.succ 0))) = 0) → (n1 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ (Nat.succ (Nat.succ 0))))) → (∃ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n4) + n5) = (Nat.succ (Nat.succ (Nat.succ 0))))) ∧ ((((Nat.succ (Nat.succ (Nat.succ 0))) * n1) + n4) = ((Nat.succ (Nat.succ 0)) * n0)))))) → ((((∃ n4 : Nat, (((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) + n4) = n0)) → (n2 = 0)) ∧ ((∃ n4 : Nat, ((n0 + n4) = ((Nat.succ (Nat.succ 0)) * n0))) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (((n0 + n4) = ((Nat.succ (Nat.succ 0)) * n0)) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = ((Nat.succ (Nat.succ 0)) * n0))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n9))) + n5)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n0)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n6)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)))))))) ∧ (((n6 * n7) * n2) = n5))))))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ n1))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → (∃ n8 : Nat, (∃ n9 : Nat, (((((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = n6)) ∧ (∀ n10 : Nat, ((∃ n11 : Nat, ((n10 * n11) = n6)) → (((n10 = (Nat.succ 0)) → False) → (n10 = n6))))) → (∃ n10 : Nat, (((∃ n11 : Nat, ((n6 + n11) = (Nat.succ 0))) → (n8 = 0)) ∧ (((n2 = 0) → (n8 = 0)) ∧ ((∃ n11 : Nat, ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n8)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ (n15 * n6)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 * n6))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n8) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n8) * n13))) + n11)))))))) ∧ ((n11 * n10) = n2))) ∧ ((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = n6)) → (((n2 = 0) → False) → ((∃ n11 : Nat, ((n6 * n11) = n10)) → False)))))))) ∧ ((((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = n6)) ∧ (∀ n10 : Nat, ((∃ n11 : Nat, ((n10 * n11) = n6)) → (((n10 = (Nat.succ 0)) → False) → (n10 = n6))))) → False) → (n8 = 0))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n8)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ (n13 * n6)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * n6))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n8) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n8) * n11))) + n9)))))))) ∧ ((∃ n10 : Nat, (((Nat.succ (n7 * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n10 : Nat, (n4 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n9))))))))))))))))) → (n2 = n3)))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ 0) + n11) = n0)) → (((∃ n11 : Nat, (((n1 * n1) + n11) = ((Nat.succ (Nat.succ 0)) * n0))) ∧ (∃ n11 : Nat, (((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) + n11) = ((Nat.succ n1) * (Nat.succ n1))))) → ((((∃ n11 : Nat, (((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) + n11) = n0)) → (n3 = 0)) ∧ ((∃ n11 : Nat, ((n0 + n11) = ((Nat.succ (Nat.succ 0)) * n0))) → (∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, (((n0 + n11) = ((Nat.succ (Nat.succ 0)) * n0)) ∧ ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = ((Nat.succ (Nat.succ 0)) * n0))) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n12) + n17) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n16))) + n12)))))))) ∧ ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = n0)) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n13) + n17) = (Nat.succ ((Nat.succ n0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n0) * n16))) + n13)))))))) ∧ ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = n11)) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n14) + n17) = (Nat.succ ((Nat.succ n11) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n11) * n16))) + n14)))))))) ∧ (((n13 * n14) * n3) = n12))))))))))) → ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n1)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ (n14 * ((Nat.succ (Nat.succ 0)) * n0))) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 * ((Nat.succ (Nat.succ 0)) * n0)))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n4) + n13) = (Nat.succ ((Nat.succ n1) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n1) * n12))) + n4)))))))) → (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n11 : Nat, (n5 = ((n11 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) → (((∃ n11 : Nat, (((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n6)))) ∧ (∃ n11 : Nat, (n5 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n6))) + n7)))) → ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ n2))) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n6)))) ∧ (∃ n13 : Nat, (n5 = ((n13 * (Nat.succ ((Nat.succ n11) * n6))) + n12)))) → (∃ n13 : Nat, (∃ n14 : Nat, (((((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = n11)) ∧ (∀ n15 : Nat, ((∃ n16 : Nat, ((n15 * n16) = n11)) → (((n15 = (Nat.succ 0)) → False) → (n15 = n11))))) → (∃ n15 : Nat, (((∃ n16 : Nat, ((n11 + n16) = (Nat.succ 0))) → (n13 = 0)) ∧ (((n3 = 0) → (n13 = 0)) ∧ ((∃ n16 : Nat, ((∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))))) ∧ ((∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n19) + n21) = n13)) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)))) → ((∃ n21 : Nat, (((Nat.succ (n20 * n11)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + (n20 * n11))))))))) ∧ ((∃ n19 : Nat, (((Nat.succ n16) + n19) = (Nat.succ ((Nat.succ n13) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ n13) * n18))) + n16)))))))) ∧ ((n16 * n15) = n3))) ∧ ((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = n11)) → (((n3 = 0) → False) → ((∃ n16 : Nat, ((n11 * n16) = n15)) → False)))))))) ∧ ((((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = n11)) ∧ (∀ n15 : Nat, ((∃ n16 : Nat, ((n15 * n16) = n11)) → (((n15 = (Nat.succ 0)) → False) → (n15 = n11))))) → False) → (n13 = 0))) ∧ ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = n13)) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ (n18 * n11)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + (n18 * n11))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n14) + n17) = (Nat.succ ((Nat.succ n13) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n13) * n16))) + n14)))))))) ∧ ((∃ n15 : Nat, (((Nat.succ (n12 * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n6)))) ∧ (∃ n15 : Nat, (n5 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n6))) + (n12 * n14))))))))))))) → (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n11 : Nat, (n8 = ((n11 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n2) * n9)))) ∧ (∃ n11 : Nat, (n8 = ((n11 * (Nat.succ ((Nat.succ n2) * n9))) + n10)))) → ((∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n11) + n14) = n2)) → (((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n11) * n9)))) ∧ (∃ n14 : Nat, (n8 = ((n14 * (Nat.succ ((Nat.succ n11) * n9))) + n12)))) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n9)))) ∧ (∃ n14 : Nat, (n8 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n9))) + n13)))) → ((((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ n11))) ∧ (∀ n14 : Nat, ((∃ n15 : Nat, ((n14 * n15) = (Nat.succ n11))) → (((n14 = (Nat.succ 0)) → False) → (n14 = (Nat.succ n11)))))) → (n13 = (n12 * (Nat.succ n11)))) ∧ ((((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ n11))) ∧ (∀ n14 : Nat, ((∃ n15 : Nat, ((n14 * n15) = (Nat.succ n11))) → (((n14 = (Nat.succ 0)) → False) → (n14 = (Nat.succ n11)))))) → False) → (n13 = n12))))))))) → (∃ n11 : Nat, ((n7 + n11) = (n4 * n10)))))))))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n2)) → (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n5 : Nat, (n0 = ((n5 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))))) → (((∃ n5 : Nat, (((Nat.succ n3) + n5) = (Nat.succ ((Nat.succ n2) * n1)))) ∧ (∃ n5 : Nat, (n0 = ((n5 * (Nat.succ ((Nat.succ n2) * n1))) + n3)))) → ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n5) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n5) * n1))) + n6)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n1))) + n7)))) → ((((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ n5))) ∧ (∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = (Nat.succ n5))) → (((n8 = (Nat.succ 0)) → False) → (n8 = (Nat.succ n5)))))) → (n7 = (n6 * (Nat.succ n5)))) ∧ ((((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ n5))) ∧ (∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = (Nat.succ n5))) → (((n8 = (Nat.succ 0)) → False) → (n8 = (Nat.succ n5)))))) → False) → (n7 = n6))))))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)))))))) → (∃ n5 : Nat, ((n3 + n5) = n4)))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (Nat.succ 0)) + 0)) + 0)) + 0)) + 0)) + 0)) + 0)) + 0)) + 0)) + 0) + n6) = n0)) → (((∃ n6 : Nat, (((n1 * n1) + n6) = ((Nat.succ (Nat.succ 0)) * n0))) ∧ (∃ n6 : Nat, (((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) + n6) = ((Nat.succ n1) * (Nat.succ n1))))) → (((((Nat.succ (Nat.succ (Nat.succ 0))) = 0) → (n2 = 0)) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ (Nat.succ (Nat.succ 0))))) → (∃ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ (Nat.succ (Nat.succ 0))))) ∧ ((((Nat.succ (Nat.succ (Nat.succ 0))) * n2) + n6) = ((Nat.succ (Nat.succ 0)) * n0)))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n1)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * ((Nat.succ (Nat.succ 0)) * n0))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * ((Nat.succ (Nat.succ 0)) * n0)))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ n1) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n3)))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n2)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n2) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n4)))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n0)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n0) * n7))) + n5)))))))) → (∃ n6 : Nat, ((((n0 * n3) * n4) + n6) = n5)))))))))))))) → ((∀ n0 : Nat, ((∃ n1 : Nat, (((Nat.succ 0) + n1) = n0)) → ((∃ n1 : Nat, (((Nat.succ n0) + n1) = (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (Nat.succ 0)) + 0)) + 0)) + 0)) + 0)) + 0)) + (Nat.succ 0))) + 0)) + 0)) + (Nat.succ 0)))) → (∃ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n1)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1))))) ∧ ((∃ n2 : Nat, (((Nat.succ n0) + n2) = n1)) ∧ (∃ n2 : Nat, ((n1 + n2) = ((Nat.succ (Nat.succ 0)) * n0))))))))) → (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) + n3) = n0)) → ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n0)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n1) + n5) = (Nat.succ ((Nat.succ n0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n1)))))))) → ((((∃ n3 : Nat, (((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) + n3) = n0)) → (n2 = 0)) ∧ ((∃ n3 : Nat, ((n0 + n3) = ((Nat.succ (Nat.succ 0)) * n0))) → (∃ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (((n0 + n3) = ((Nat.succ (Nat.succ 0)) * n0)) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = ((Nat.succ (Nat.succ 0)) * n0))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n8))) + n4)))))))) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n0)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n5)))))))) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n3)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n3) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n6)))))))) ∧ (((n5 * n6) * n2) = n4))))))))))) → (∃ n3 : Nat, (((Nat.succ n1) + n3) = (n0 * n2))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n0)) → ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n0)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n1) + n5) = (Nat.succ ((Nat.succ n0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n1)))))))) → ((((∃ n3 : Nat, (((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) + n3) = n0)) → (n2 = 0)) ∧ ((∃ n3 : Nat, ((n0 + n3) = ((Nat.succ (Nat.succ 0)) * n0))) → (∃ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (((n0 + n3) = ((Nat.succ (Nat.succ 0)) * n0)) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = ((Nat.succ (Nat.succ 0)) * n0))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n8))) + n4)))))))) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n0)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n5)))))))) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n3)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n3) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n6)))))))) ∧ (((n5 * n6) * n2) = n4))))))))))) → (∃ n3 : Nat, ((n1 + n3) = (((Nat.succ (Nat.succ 0)) * n0) * n2)))))))))) → (∀ n0 : Nat, (((n0 = 0) → False) → (∃ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n1)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1))))) ∧ ((∃ n2 : Nat, (((Nat.succ n0) + n2) = n1)) ∧ (∃ n2 : Nat, ((n1 + n2) = ((Nat.succ (Nat.succ 0)) * n0))))))))))))))) :=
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
