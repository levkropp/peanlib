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
imp 414 9"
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
s 112
+ 233 1
= 234 0
imp 235 89
all 236
imp 237 89
* 233 127
s 239
= 169 240
imp 241 89
all 242
imp 243 89
v n5
* 1 240
+ 246 17
= 245 247
imp 248 89
all 249
imp 250 89
imp 251 89
imp 244 252
imp 253 89
s 233
* 255 127
s 256
= 7 257
imp 258 89
all 259
imp 260 89
* 1 257
+ 262 5
= 245 263
imp 264 89
all 265
imp 266 89
imp 267 89
imp 261 268
imp 269 89
= 217 245
imp 271 89
all 272
imp 273 89
v n6
= 59 275
imp 276 89
all 277
imp 278 89
= 1 51
imp 280 89
= 1 245
imp 281 282
imp 279 283
all 284
imp 285 89
imp 274 286
imp 287 89
+ 275 1
= 289 51
imp 290 89
all 291
imp 292 89
= 17 0
imp 293 294
v n8
= 296 0
imp 297 294
= 169 296
imp 299 89
all 300
imp 301 89
* 168 112
s 303
= 7 304
imp 305 89
all 306
imp 307 89
* 1 304
+ 309 5
= 127 310
imp 311 89
all 312
imp 313 89
imp 314 89
imp 308 315
imp 316 89
v n11
* 5 318
s 319
+ 320 1
s 168
* 322 112
s 323
= 321 324
imp 325 89
all 326
imp 327 89
* 1 324
+ 329 319
= 127 330
imp 331 89
all 332
imp 333 89
imp 334 89
imp 328 335
imp 336 89
imp 317 337
imp 302 338
all 339
all 340
s 275
* 342 5
s 343
= 234 344
imp 345 89
all 346
imp 347 89
* 1 344
+ 349 112
= 17 350
imp 351 89
all 352
imp 353 89
imp 354 89
imp 348 355
imp 356 89
imp 357 89
imp 341 358
imp 359 89
imp 360 89
imp 232 361
imp 362 89
imp 363 89
all 364
imp 365 89
imp 366 89
all 367
imp 368 89
v n9
= 64 370
imp 371 89
imp 369 372
imp 373 89
imp 374 89
all 375
imp 376 89
= 217 275
imp 378 89
all 379
imp 380 89
imp 297 89
* 275 1
= 383 5
imp 384 89
all 385
imp 386 89
imp 387 89
imp 382 388
imp 381 389
imp 390 89
imp 377 391
imp 392 89
imp 393 89
imp 298 394
imp 395 89
imp 396 89
imp 295 397
imp 398 89
imp 399 89
all 400
imp 401 89
imp 288 402
imp 288 89
= 5 0
imp 404 405
imp 406 89
imp 403 407
imp 408 89
= 169 275
imp 410 89
all 411
imp 412 89
* 5 370
s 414
+ 415 1
= 416 324
imp 417 89
all 418
imp 419 89
+ 329 414
= 127 421
imp 422 89
all 423
imp 424 89
imp 425 89
imp 420 426
imp 427 89
imp 317 428
imp 413 429
all 430
all 431
s 127
* 433 5
s 434
= 234 435
imp 436 89
all 437
imp 438 89
* 1 435
+ 440 112
= 17 441
imp 442 89
all 443
imp 444 89
imp 445 89
imp 439 446
imp 447 89
imp 448 89
imp 432 449
imp 450 89
imp 451 89
imp 232 452
imp 453 89
imp 454 89
all 455
imp 456 89
imp 457 89
all 458
imp 459 89
* 112 1
= 17 461
imp 462 89
imp 460 463
imp 464 89
imp 465 89
imp 409 466
imp 467 89
imp 468 89
all 469
imp 470 89
imp 471 89
all 472
imp 473 89
imp 270 474
imp 254 475
imp 238 476
all 477
all 478
all 479
imp 480 89
imp 232 481
imp 482 89
imp 483 89
imp 232 484
imp 485 89
imp 486 89
all 487
imp 488 89
imp 489 89
all 490
imp 491 89
all 492
imp 173 108
all 494
all 495
= 169 0
imp 497 89
all 498
imp 499 89
* 5 245
s 501
+ 502 1
= 503 324
imp 504 89
all 505
imp 506 89
+ 329 501
= 127 508
imp 509 89
all 510
imp 511 89
imp 512 89
imp 507 513
imp 514 89
imp 317 515
imp 500 516
all 517
all 518
imp 232 89
imp 519 520
imp 521 89
imp 522 89
imp 232 523
imp 524 89
imp 525 89
all 526
imp 527 89
imp 528 89
all 529
imp 530 89
all 531
+ 433 1
= 533 112
imp 534 89
all 535
imp 536 89
+ 51 1
= 538 17
imp 539 89
all 540
imp 541 89
s 146
+ 543 1
= 544 148
imp 545 89
all 546
imp 547 89
imp 108 548
imp 542 549
imp 537 550
all 551
all 552
all 553
all 554
= 7 17
imp 556 89
all 557
imp 558 89
imp 200 559
all 560
all 561
= 538 6
imp 563 89
all 564
imp 565 89
all 566
= 538 5
imp 568 89
all 569
imp 570 89
= 538 69
imp 572 89
all 573
imp 574 89
imp 571 575
imp 542 576
all 577
all 578
= 461 17
imp 580 89
all 581
imp 582 89
= 461 69
imp 584 89
all 585
imp 586 89
imp 583 587
all 588
all 589
all 590
= 25 69
imp 592 89
all 593
imp 594 89
imp 571 595
all 596
all 597
= 8 112
imp 599 89
all 600
imp 601 89
= 59 17
imp 603 89
all 604
imp 605 89
imp 602 606
imp 571 607
all 608
imp 121 89
imp 609 610
imp 611 89
imp 612 89
imp 571 613
imp 614 89
imp 615 89
all 616
imp 617 89
all 618
all 619
= 7 233
imp 621 89
all 622
imp 623 89
* 233 1
+ 625 5
= 626 17
imp 627 89
all 628
imp 629 89
imp 630 89
imp 624 631
imp 632 89
imp 633 89
all 634
imp 635 89
all 636
all 637
* 304 1
+ 639 5
= 640 127
imp 641 89
all 642
imp 643 89
imp 644 89
imp 308 645
imp 646 89
imp 647 317
all 648
all 649
all 650
all 651
imp 317 89
all 653
imp 654 89
all 655
all 656
all 657
imp 571 197
all 659
* 5 5
* 5 661
s 662
= 58 663
imp 664 89
all 665
imp 666 89
imp 571 667
all 668
* 112 17
* 670 59
* 148 70
= 671 672
all 673
all 674
all 675
all 676
= 538 127
imp 678 89
all 679
imp 680 89
= 8 127
imp 682 89
all 683
imp 684 89
= 59 245
imp 686 89
all 687
imp 688 89
imp 685 689
imp 571 690
all 691
= 25 112
imp 693 89
all 694
imp 695 89
* 168 245
s 697
* 698 5
* 233 245
s 700
* 701 1
s 702
= 699 703
imp 704 89
all 705
imp 706 89
imp 707 89
all 708
imp 709 89
imp 559 710
imp 696 711
imp 692 712
imp 681 713
all 714
all 715
all 716
all 717
s 70
* 5 719
+ 720 1
* 17 721
s 722
s 69
* 724 719
= 723 725
all 726
all 727
all 728
= 59 112
imp 730 89
all 731
imp 732 89
imp 204 733
imp 571 734
all 735
= 7 112
imp 737 89
all 738
imp 739 89
* 6 127
s 741
* 742 1
* 240 17
s 744
= 743 745
imp 746 89
all 747
imp 748 89
imp 740 749
all 750
imp 751 89
all 752
imp 753 89
imp 736 754
imp 542 755
all 756
all 757
s 625
+ 670 5
* 759 760
+ 17 761
* 1 760
+ 763 17
* 764 233
+ 765 5
= 762 766
all 767
all 768
all 769
all 770
* 240 1
= 772 5
imp 773 89
all 774
imp 775 89
+ 245 5
= 777 247
imp 778 89
all 779
imp 780 89
imp 781 89
imp 244 782
imp 783 89
imp 776 784
imp 254 785
all 786
all 787
all 788
all 789
all 790
= 538 112
imp 792 89
all 793
imp 794 89
= 59 127
imp 796 89
all 797
imp 798 89
imp 602 799
imp 571 800
all 801
= 5 247
imp 803 89
all 804
imp 805 89
imp 806 89
imp 244 807
imp 808 89
= 169 245
imp 810 89
all 811
imp 812 89
* 168 275
s 814
= 7 815
imp 816 89
all 817
imp 818 89
v n7
* 1 815
+ 821 5
= 820 822
imp 823 89
all 824
imp 825 89
imp 826 89
imp 819 827
imp 828 89
= 112 822
imp 830 89
all 831
imp 832 89
imp 833 89
imp 819 834
imp 835 89
imp 829 836
imp 813 837
all 838
all 839
imp 840 89
imp 809 841
imp 842 89
imp 843 89
all 844
imp 845 89
imp 602 846
imp 802 847
imp 795 848
all 849
all 850
all 851
all 852
imp 317 685
all 854
all 855
all 856
all 857
s 245
= 533 859
imp 860 89
all 861
imp 862 89
+ 434 112
= 864 245
* 433 1
+ 866 17
= 867 245
imp 868 204
imp 865 869
imp 863 870
all 871
all 872
all 873
all 874
all 875
all 876
= 169 233
imp 878 89
all 879
imp 880 89
+ 625 17
= 882 127
imp 883 89
all 884
imp 885 89
imp 886 89
imp 881 887
imp 888 89
= 626 127
imp 890 89
all 891
imp 892 89
imp 893 89
imp 624 894
imp 895 89
imp 896 104
imp 889 897
all 898
all 899
all 900
all 901
imp 317 647
all 903
all 904
all 905
all 906
= 7 240
imp 908 89
all 909
imp 910 89
+ 246 5
= 245 912
imp 913 89
all 914
imp 915 89
imp 916 89
imp 911 917
imp 918 89
imp 919 104
imp 254 920
all 921
all 922
all 923
all 924
all 925
= 128 5
imp 927 89
all 928
imp 929 89
* 168 127
s 931
= 7 932
imp 933 89
all 934
imp 935 89
* 1 932
+ 937 5
= 112 938
imp 939 89
all 940
imp 941 89
imp 942 89
imp 936 943
imp 944 89
imp 829 945
imp 813 946
all 947
all 948
imp 949 89
all 950
imp 951 89
imp 930 952
imp 609 953
imp 571 954
all 955
all 956
all 957
all 958
* 168 820
s 960
= 7 961
imp 962 89
all 963
imp 964 89
* 1 961
+ 966 5
= 296 967
imp 968 89
all 969
imp 970 89
imp 971 89
imp 965 972
imp 973 89
imp 974 317
imp 413 975
all 976
all 977
imp 978 89
imp 448 979
imp 980 89
imp 981 89
all 982
imp 983 89
imp 984 89
all 985
imp 986 89
all 987
all 988
all 989
all 990
* 168 296
s 992
= 7 993
imp 994 89
all 995
imp 996 89
* 1 993
+ 998 5
= 370 999
imp 1000 89
all 1001
imp 1002 89
imp 1003 89
imp 997 1004
imp 1005 89
imp 1006 829
imp 813 1007
all 1008
all 1009
= 169 112
imp 1011 89
all 1012
imp 1013 89
= 245 938
imp 1015 89
all 1016
imp 1017 89
imp 1018 89
imp 936 1019
imp 1020 89
imp 1021 829
imp 1014 1022
imp 1010 1023
all 1024
all 1025
all 1026
all 1027
all 1028
all 1029
all 1030
* 5 820
s 1032
+ 1033 1
= 1034 324
imp 1035 89
all 1036
imp 1037 89
+ 329 1032
= 127 1039
imp 1040 89
all 1041
imp 1042 89
imp 1043 89
imp 1038 1044
imp 1045 89
imp 317 1046
imp 413 1047
all 1048
all 1049
imp 1050 449
imp 1051 89
imp 1052 89
imp 232 1053
imp 1054 89
imp 1055 89
all 1056
imp 1057 89
imp 1058 89
all 1059
imp 1060 89
= 169 342
imp 1062 89
all 1063
imp 1064 89
imp 1065 1047
all 1066
all 1067
* 112 245
s 1069
+ 1070 1
s 433
* 1072 5
s 1073
= 1071 1074
imp 1075 89
all 1076
imp 1077 89
* 1 1074
+ 1079 1069
= 17 1080
imp 1081 89
all 1082
imp 1083 89
imp 1084 89
imp 1078 1085
imp 1086 89
imp 1087 89
imp 1068 1088
imp 1089 89
imp 1090 89
imp 232 1091
imp 1092 89
imp 1093 89
all 1094
imp 1095 89
imp 1096 89
all 1097
imp 1098 89
imp 1061 1099
all 1100
all 1101
all 1102
= 128 51
imp 1104 89
all 1105
imp 1106 89
imp 1107 405
imp 294 405
= 169 820
imp 1110 89
all 1111
imp 1112 89
imp 1113 429
all 1114
all 1115
* 859 5
s 1117
= 234 1118
imp 1119 89
all 1120
imp 1121 89
* 1 1118
+ 1123 112
= 17 1124
imp 1125 89
all 1126
imp 1127 89
imp 1128 89
imp 1122 1129
imp 1130 89
imp 1131 89
imp 1116 1132
imp 1133 89
imp 1134 89
imp 232 1135
imp 1136 89
imp 1137 89
all 1138
imp 1139 89
imp 1140 89
all 1141
imp 1142 89
= 64 112
imp 1144 89
imp 1143 1145
imp 1146 89
imp 1147 89
all 1148
imp 1149 89
= 217 127
imp 1151 89
all 1152
imp 1153 89
imp 294 89
* 127 1
= 1156 5
imp 1157 89
all 1158
imp 1159 89
imp 1160 89
imp 1155 1161
imp 1154 1162
imp 1163 89
imp 1150 1164
imp 1165 89
imp 1166 89
imp 1109 1167
imp 1168 89
imp 1169 89
imp 1108 1170
imp 1171 89
imp 1172 89
all 1173
imp 1174 89
imp 1175 89
all 1176
imp 1177 89
all 1178
all 1179
= 217 17
imp 1181 89
all 1182
imp 1183 89
= 1 17
imp 281 1185
imp 733 1186
all 1187
imp 1188 89
imp 1184 1189
imp 1190 89
= 113 51
imp 1192 89
all 1193
imp 1194 89
imp 1195 405
= 112 0
imp 1197 405
* 5 296
s 1199
+ 1200 1
= 1201 324
imp 1202 89
all 1203
imp 1204 89
+ 329 1199
= 127 1206
imp 1207 89
all 1208
imp 1209 89
imp 1210 89
imp 1205 1211
imp 1212 89
imp 317 1213
imp 1113 1214
all 1215
all 1216
imp 1217 1132
imp 1218 89
imp 1219 89
imp 232 1220
imp 1221 89
imp 1222 89
all 1223
imp 1224 89
imp 1225 89
all 1226
imp 1227 89
= 64 127
imp 1229 89
imp 1228 1230
imp 1231 89
imp 1232 89
all 1233
imp 1234 89
= 217 112
imp 1236 89
all 1237
imp 1238 89
imp 1197 89
= 461 5
imp 1241 89
all 1242
imp 1243 89
imp 1244 89
imp 1240 1245
imp 1239 1246
imp 1247 89
imp 1235 1248
imp 1249 89
imp 1250 89
imp 1198 1251
imp 1252 89
imp 1253 89
imp 1196 1254
imp 1255 89
imp 1256 89
all 1257
imp 1258 89
imp 1191 1259
imp 1191 89
imp 1261 191
imp 1262 89
imp 1260 1263
imp 1264 89
imp 1265 89
all 1266
imp 1267 89
all 1268
all 1269
imp 1061 89
all 1271
imp 1272 89
all 1273
all 1274
= 533 1118
imp 1276 89
all 1277
imp 1278 89
+ 1123 127
= 17 1280
imp 1281 89
all 1282
imp 1283 89
imp 1284 89
imp 1279 1285
imp 1286 89
= 234 296
imp 1288 89
all 1289
imp 1290 89
= 318 0
imp 1292 294
v n12
= 64 1294
imp 1295 89
imp 369 1296
imp 1297 89
imp 1298 89
all 1299
imp 1300 89
imp 1292 89
imp 1302 388
imp 381 1303
imp 1304 89
imp 1301 1305
imp 1306 89
imp 1307 89
imp 1293 1308
imp 1309 89
imp 1310 89
imp 295 1311
imp 1312 89
imp 1313 89
all 1314
imp 1315 89
imp 288 1316
imp 1317 407
imp 1318 89
imp 1319 466
imp 1320 89
imp 1321 89
all 1322
imp 1323 89
imp 1324 89
all 1325
imp 1326 89
imp 270 1327
imp 254 1328
imp 1291 1329
all 1330
all 1331
all 1332
imp 1333 89
imp 1287 1334
imp 1335 89
imp 1336 89
imp 232 1337
imp 1338 89
imp 1339 89
all 1340
imp 1341 89
imp 1342 89
all 1343
imp 1344 89
= 275 0
imp 1346 294
= 64 820
imp 1348 89
imp 369 1349
imp 1350 89
imp 1351 89
all 1352
imp 1353 89
imp 1346 89
imp 1355 388
imp 381 1356
imp 1357 89
imp 1354 1358
imp 1359 89
imp 1360 89
imp 1347 1361
imp 1362 89
imp 1363 89
imp 295 1364
imp 1365 89
imp 1366 89
all 1367
imp 1368 89
imp 288 1369
imp 1370 407
imp 1371 89
imp 1372 466
imp 1373 89
imp 1374 89
all 1375
imp 1376 89
imp 1377 89
all 1378
imp 1379 89
s 859
* 1381 5
s 1382
= 234 1383
imp 1384 89
all 1385
imp 1386 89
* 1 1383
+ 1388 112
= 17 1389
imp 1390 89
all 1391
imp 1392 89
imp 1393 89
imp 1387 1394
imp 1395 89
s 296
= 234 1397
imp 1398 89
all 1399
imp 1400 89
imp 1401 1329
all 1402
all 1403
all 1404
imp 1405 89
imp 1396 1406
imp 1407 89
imp 1408 89
imp 232 1409
imp 1410 89
imp 1411 89
all 1412
imp 1413 89
imp 1414 89
all 1415
imp 1416 89
imp 1380 1417
imp 1345 1418
all 1419
all 1420
all 1421
all 1422
= 234 820
imp 1424 89
all 1425
imp 1426 89
v n10
= 1428 0
imp 1429 294
= 64 318
imp 1431 89
imp 369 1432
imp 1433 89
imp 1434 89
all 1435
imp 1436 89
imp 1429 89
imp 1438 388
imp 381 1439
imp 1440 89
imp 1437 1441
imp 1442 89
imp 1443 89
imp 1430 1444
imp 1445 89
imp 1446 89
imp 295 1447
imp 1448 89
imp 1449 89
all 1450
imp 1451 89
imp 288 1452
imp 1453 407
imp 1454 89
imp 1455 466
imp 1456 89
imp 1457 89
all 1458
imp 1459 89
imp 1460 89
all 1461
imp 1462 89
imp 270 1463
imp 254 1464
imp 1427 1465
all 1466
all 1467
all 1468
imp 1469 89
imp 448 1470
imp 1471 89
imp 1472 89
imp 232 1473
imp 1474 89
imp 1475 89
all 1476
imp 1477 89
imp 1478 89
all 1479
imp 1480 89
imp 1481 89
all 1482
imp 1483 89
all 1484
all 1485
= 1 127
imp 281 1487
imp 689 1488
all 1489
imp 1490 89
imp 1154 1491
imp 1492 89
+ 245 1
= 1494 51
imp 1495 89
all 1496
imp 1497 89
imp 1498 294
= 370 0
imp 1500 294
* 5 1428
s 1502
+ 1503 1
= 1504 324
imp 1505 89
all 1506
imp 1507 89
+ 329 1502
= 127 1509
imp 1510 89
all 1511
imp 1512 89
imp 1513 89
imp 1508 1514
imp 1515 89
imp 317 1516
imp 302 1517
all 1518
all 1519
imp 1520 358
imp 1521 89
imp 1522 89
imp 232 1523
imp 1524 89
imp 1525 89
all 1526
imp 1527 89
imp 1528 89
all 1529
imp 1530 89
= 64 1428
imp 1532 89
imp 1531 1533
imp 1534 89
imp 1535 89
all 1536
imp 1537 89
imp 1500 89
* 245 1
= 1540 5
imp 1541 89
all 1542
imp 1543 89
imp 1544 89
imp 1539 1545
imp 274 1546
imp 1547 89
imp 1538 1548
imp 1549 89
imp 1550 89
imp 1501 1551
imp 1552 89
imp 1553 89
imp 1499 1554
imp 1555 89
imp 1556 89
all 1557
imp 1558 89
imp 1493 1559
imp 1493 89
imp 1561 405
imp 1562 89
imp 1560 1563
imp 1564 89
imp 413 1214
all 1566
all 1567
imp 1568 449
imp 1569 89
imp 1570 89
imp 232 1571
imp 1572 89
imp 1573 89
all 1574
imp 1575 89
imp 1576 89
all 1577
imp 1578 89
s 148
+ 1580 1
* 1072 245
s 1582
= 1581 1583
imp 1584 89
all 1585
imp 1586 89
* 1 1583
+ 1588 148
= 275 1589
imp 1590 89
all 1591
imp 1592 89
imp 1593 89
imp 1587 1594
imp 1595 89
imp 1596 89
imp 1579 1597
imp 1598 89
imp 1599 89
imp 1565 1600
imp 1601 89
imp 1602 89
all 1603
imp 1604 89
imp 1605 89
all 1606
imp 1607 89
imp 317 1608
imp 413 1609
all 1610
all 1611
imp 1612 89
imp 448 1613
imp 1614 89
imp 1615 89
imp 232 1616
imp 1617 89
imp 1618 89
all 1619
imp 1620 89
imp 1621 89
all 1622
imp 1623 89
imp 1481 1624
all 1625
all 1626
all 1627
imp 1624 89
all 1629
imp 1630 89
all 1631
all 1632
+ 275 112
s 1634
= 217 1635
imp 1636 89
all 1637
imp 1638 89
+ 820 127
s 1640
= 59 1641
imp 1642 89
all 1643
imp 1644 89
= 1 1635
imp 281 1646
imp 1645 1647
all 1648
imp 1649 89
imp 1639 1650
imp 1651 89
+ 245 17
s 1653
* 5 1654
= 1 1655
imp 1652 1656
imp 1652 89
= 1 5
imp 1658 1659
imp 1660 89
imp 1657 1661
imp 1662 89
imp 270 1663
imp 254 1664
imp 238 1665
all 1666
all 1667
all 1668
imp 1669 89
imp 232 1670
imp 1671 89
imp 1672 89
imp 232 1673
imp 1674 89
imp 1675 89
all 1676
imp 1677 89
imp 1678 89
all 1679
imp 1680 89
all 1681
+ 370 112
s 1683
= 217 1684
imp 1685 89
all 1686
imp 1687 89
+ 1428 127
s 1689
= 59 1690
imp 1691 89
all 1692
imp 1693 89
= 1 1684
imp 281 1695
imp 1694 1696
all 1697
imp 1698 89
imp 1688 1699
imp 1700 89
+ 296 17
s 1702
* 5 1703
= 1 1704
imp 1701 1705
imp 1701 89
imp 1707 1659
imp 1708 89
imp 1706 1709
imp 1710 89
imp 270 1711
imp 254 1712
imp 1291 1713
all 1714
all 1715
all 1716
imp 1717 89
imp 1287 1718
imp 1719 89
imp 1720 89
imp 232 1721
imp 1722 89
imp 1723 89
all 1724
imp 1725 89
imp 1726 89
all 1727
imp 1728 89
+ 127 112
s 1730
= 217 1731
imp 1732 89
all 1733
imp 1734 89
+ 245 127
s 1736
= 59 1737
imp 1738 89
all 1739
imp 1740 89
= 1 1731
imp 281 1742
imp 1741 1743
all 1744
imp 1745 89
imp 1735 1746
imp 1747 89
+ 112 17
s 1749
* 5 1750
= 1 1751
imp 1748 1752
imp 1748 89
imp 1754 1659
imp 1755 89
imp 1753 1756
imp 1757 89
imp 1401 1713
all 1759
all 1760
all 1761
imp 1762 89
imp 1396 1763
imp 1764 89
imp 1765 89
imp 232 1766
imp 1767 89
imp 1768 89
all 1769
imp 1770 89
imp 1771 89
all 1772
imp 1773 89
imp 1758 1774
imp 1729 1775
all 1776
all 1777
all 1778
all 1779
+ 296 112
s 1781
= 217 1782
imp 1783 89
all 1784
imp 1785 89
+ 370 127
s 1787
= 59 1788
imp 1789 89
all 1790
imp 1791 89
= 1 1782
imp 281 1793
imp 1792 1794
all 1795
imp 1796 89
imp 1786 1797
imp 1798 89
+ 820 17
s 1800
* 5 1801
= 1 1802
imp 1799 1803
imp 1799 89
imp 1805 1659
imp 1806 89
imp 1804 1807
imp 1808 89
imp 270 1809
imp 254 1810
imp 1427 1811
all 1812
all 1813
all 1814
imp 1815 89
imp 448 1816
imp 1817 89
imp 1818 89
imp 232 1819
imp 1820 89
imp 1821 89
all 1822
imp 1823 89
imp 1824 89
all 1825
imp 1826 89
imp 1827 89
all 1828
imp 1829 89
all 1830
all 1831
= 217 233
imp 1833 89
all 1834
imp 1835 89
= 59 433
imp 1837 89
all 1838
imp 1839 89
= 1 233
imp 281 1841
imp 1840 1842
all 1843
imp 1844 89
imp 1836 1845
imp 1846 89
* 5 168
= 1 1848
imp 1847 1849
imp 1847 89
imp 1851 1659
imp 1852 89
imp 1850 1853
imp 1854 89
imp 270 1855
imp 254 1856
imp 1427 1857
all 1858
all 1859
all 1860
imp 1861 89
imp 448 1862
imp 1863 89
imp 1864 89
imp 232 1865
imp 1866 89
imp 1867 89
all 1868
imp 1869 89
imp 1870 89
all 1871
imp 1872 89
imp 1873 89
all 1874
imp 1875 89
all 1876
imp 1877 89
imp 1832 1878
imp 1879 89
hyp
mp 1633 1881 1881
mp 1832 1881 1881
mp 1877 1883 1881
intro 1884
mp 1880 1882 1885
intro 1886
intro 1887
+ 0 112
s 1889
= 217 1890
imp 1891 89
all 1892
imp 1893 89
+ 0 127
s 1895
= 59 1896
imp 1897 89
all 1898
imp 1899 89
= 1 1890
imp 281 1901
imp 1900 1902
all 1903
imp 1904 89
imp 1894 1905
imp 1906 89
+ 0 17
s 1908
* 5 1909
= 1 1910
imp 1907 1911
imp 1907 89
imp 1913 1659
imp 1914 89
imp 1912 1915
imp 1916 89
imp 270 1917
imp 254 1918
imp 1427 1919
all 1920
all 1921
all 1922
imp 1923 89
imp 448 1924
imp 1925 89
imp 1926 89
imp 232 1927
imp 1928 89
imp 1929 89
all 1930
imp 1931 89
imp 1932 89
all 1933
imp 1934 89
imp 1935 89
all 1936
imp 1937 89
spec 1831 0 1881
spec 1938 1 1939
imp 1291 1857
all 1941
all 1942
all 1943
imp 1944 89
imp 1131 1945
imp 1946 89
imp 1947 89
imp 232 1948
imp 1949 89
imp 1950 89
all 1951
imp 1952 89
imp 1953 89
all 1954
imp 1955 89
imp 1956 89
all 1957
imp 1958 89
= 234 370
imp 1960 89
all 1961
imp 1962 89
imp 1963 1857
all 1964
all 1965
all 1966
imp 1967 89
imp 357 1968
imp 1969 89
imp 1970 89
imp 232 1971
imp 1972 89
imp 1973 89
all 1974
imp 1975 89
imp 1976 89
all 1977
imp 1978 89
imp 1979 89
all 1980
imp 1981 89
s 820
* 1983 5
s 1984
= 234 1985
imp 1986 89
all 1987
imp 1988 89
* 1 1985
+ 1990 112
= 17 1991
imp 1992 89
all 1993
imp 1994 89
imp 1995 89
imp 1989 1996
imp 1997 89
= 234 1428
imp 1999 89
all 2000
imp 2001 89
imp 2002 1857
all 2003
all 2004
all 2005
imp 2006 89
imp 1998 2007
imp 2008 89
imp 2009 89
imp 232 2010
imp 2011 89
imp 2012 89
all 2013
imp 2014 89
imp 2015 89
all 2016
imp 2017 89
imp 2018 89
all 2019
imp 2020 89
+ 859 1
= 2022 344
imp 2023 89
all 2024
imp 2025 89
+ 349 245
= 17 2027
imp 2028 89
all 2029
imp 2030 89
imp 2031 89
imp 2026 2032
imp 2033 89
imp 2034 1968
imp 2035 89
imp 2036 89
imp 232 2037
imp 2038 89
imp 2039 89
all 2040
imp 2041 89
imp 2042 89
all 2043
imp 2044 89
spec 2019 17 1881
= 112 225
imp 2047 89
all 2048
imp 2049 89
imp 2050 89
imp 223 2051
imp 2052 89
= 112 1280
imp 2054 89
all 2055
imp 2056 89
imp 2057 89
imp 1279 2058
imp 2059 89
= 275 247
imp 2061 89
all 2062
imp 2063 89
imp 2064 89
imp 244 2065
imp 2066 89
= 275 263
imp 2068 89
all 2069
imp 2070 89
imp 2071 89
imp 261 2072
imp 2073 89
imp 2074 1855
imp 2067 2075
imp 1291 2076
all 2077
all 2078
all 2079
imp 2080 89
imp 2060 2081
imp 2082 89
imp 2083 89
imp 2053 2084
imp 2085 89
imp 2086 89
all 2087
imp 2088 89
spec 2043 5 1881
spec 2087 1 1881
mp 232 1881 1881
mp 448 1881 1881
= 217 5
imp 2094 89
all 2095
imp 2096 89
imp 281 1659
imp 606 2098
all 2099
imp 2100 89
imp 2097 2101
imp 2102 89
= 5 70
imp 2103 2104
imp 2103 89
= 5 17
imp 2106 2107
imp 2108 89
imp 2105 2109
imp 2110 89
= 1890 193
spec 3 17 1881
refl 1909
law 2114
subst 2112 1908 17 2113 2115
= 533 296
imp 2117 89
all 2118
imp 2119 89
* 433 245
s 2121
= 234 2122
imp 2123 89
all 2124
imp 2125 89
* 1 2122
+ 2127 112
= 275 2128
imp 2129 89
all 2130
imp 2131 89
imp 2132 89
imp 2126 2133
imp 2134 89
= 7 1583
imp 2136 89
all 2137
imp 2138 89
+ 1588 5
= 275 2140
imp 2141 89
all 2142
imp 2143 89
imp 2144 89
imp 2139 2145
imp 2146 89
= 217 1896
imp 2148 89
all 2149
imp 2150 89
+ 0 245
s 2152
= 59 2153
imp 2154 89
all 2155
imp 2156 89
= 1 1896
imp 281 2158
imp 2157 2159
all 2160
imp 2161 89
imp 2151 2162
imp 2163 89
* 17 1890
= 1 2165
imp 2164 2166
imp 2164 89
imp 2168 1185
imp 2169 89
imp 2167 2170
imp 2171 89
imp 2147 2172
imp 2135 2173
imp 2120 2174
= 2022 370
imp 2176 89
all 2177
imp 2178 89
* 859 275
s 2180
= 169 2181
imp 2182 89
all 2183
imp 2184 89
* 1 2181
+ 2186 17
= 820 2187
imp 2188 89
all 2189
imp 2190 89
imp 2191 89
imp 2185 2192
imp 2193 89
* 1381 275
s 2195
= 7 2196
imp 2197 89
all 2198
imp 2199 89
* 1 2196
+ 2201 5
= 820 2202
imp 2203 89
all 2204
imp 2205 89
imp 2206 89
imp 2200 2207
imp 2208 89
= 217 2153
imp 2210 89
all 2211
imp 2212 89
+ 0 275
s 2214
= 59 2215
imp 2216 89
all 2217
imp 2218 89
= 1 2153
imp 281 2220
imp 2219 2221
all 2222
imp 2223 89
imp 2213 2224
imp 2225 89
* 5 1896
= 1 2227
imp 2226 2228
imp 2226 89
imp 2230 1659
imp 2231 89
imp 2229 2232
imp 2233 89
imp 2209 2234
imp 2194 2235
imp 2179 2236
all 2237
* 233 820
s 2239
= 169 2240
imp 2241 89
all 2242
imp 2243 89
* 1 2240
+ 2245 17
= 296 2246
imp 2247 89
all 2248
imp 2249 89
imp 2250 89
imp 2244 2251
imp 2252 89
* 255 820
s 2254
= 7 2255
imp 2256 89
all 2257
imp 2258 89
* 1 2255
+ 2260 5
= 296 2261
imp 2262 89
all 2263
imp 2264 89
imp 2265 89
imp 2259 2266
imp 2267 89
imp 2268 1917
imp 2253 2269
imp 2002 2270
all 2271
all 2272
spec 2273 17 1881
spec 2238 5 2274
spec 2175 1 2275
mp 1427 2276 1881
mp 254 2277 1881
mp 270 2278 1881
subst 2111 1909 168 2116 2279
intro 2280
intro 2281
intro 2282
gen 2283
gen 2284
gen 2285
mp 1861 2093 2286
intro 2287
mp 1864 2092 2288
intro 2289
mp 1867 2091 2290
intro 2291
mp 2089 2090 2292
intro 2293
mp 2045 2046 2294
intro 2295
intro 2296
mp 1923 1881 1881
intro 2298
intro 2299
mp 1925 1881 2300
intro 2301
dne 2302
mp 1923 2297 2303
intro 2304
intro 2093
intro 2306
mp 1925 1881 2307
intro 2308
dne 2309
mp 448 2305 2310
intro 2311
mp 1926 1881 1881
intro 2313
intro 2314
mp 1928 1881 2315
intro 2316
dne 2317
mp 1926 2312 2318
intro 2319
intro 2092
intro 2321
mp 1928 1881 2322
intro 2323
dne 2324
mp 232 2320 2325
intro 2326
mp 1929 2327 1881
mp 2021 1881 2328
intro 2329
gen 2330
mp 1931 1881 2331
intro 2332
dne 2333
mp 1982 1881 2334
intro 2335
gen 2336
mp 1934 1881 2337
intro 2338
dne 2339
mp 1959 1881 2340
intro 2341
gen 2342
mp 1937 1940 2343
intro 2344
dne 2345
gen 2346
mp 1877 1888 2347
intro 2348
= 234 1074
imp 2350 89
all 2351
imp 2352 89
+ 1079 112
= 17 2354
imp 2355 89
all 2356
imp 2357 89
imp 2358 89
imp 2353 2359
imp 2360 89
= 234 1983
imp 2362 89
all 2363
imp 2364 89
imp 2365 1811
all 2366
all 2367
all 2368
imp 2369 89
imp 2361 2370
imp 2371 89
imp 2372 89
imp 232 2373
imp 2374 89
imp 2375 89
all 2376
imp 2377 89
imp 2378 89
all 2379
imp 2380 89
imp 2381 89
all 2382
imp 2383 89
imp 1830 2384
all 2385
= 234 219
imp 2387 89
all 2388
imp 2389 89
+ 224 112
= 17 2391
imp 2392 89
all 2393
imp 2394 89
imp 2395 89
imp 2390 2396
imp 2397 89
+ 820 112
s 2399
= 217 2400
imp 2401 89
all 2402
imp 2403 89
+ 296 127
s 2405
= 59 2406
imp 2407 89
all 2408
imp 2409 89
= 1 2400
imp 281 2411
imp 2410 2412
all 2413
imp 2414 89
imp 2404 2415
imp 2416 89
+ 275 17
s 2418
* 5 2419
= 1 2420
imp 2417 2421
imp 2417 89
imp 2423 1659
imp 2424 89
imp 2422 2425
imp 2426 89
imp 270 2427
imp 254 2428
imp 238 2429
all 2430
all 2431
all 2432
imp 2433 89
imp 2398 2434
imp 2435 89
imp 2436 89
imp 232 2437
imp 2438 89
imp 2439 89
all 2440
imp 2441 89
imp 2442 89
all 2443
imp 2444 89
imp 2445 89
all 2446
imp 2447 89
ind 1830
spec 2446 51 1881
spec 1681 1 1881
mp 1681 2450 2451
intro 2452
mp 2448 2449 2453
imp 1774 89
all 2455
imp 2456 89
imp 1758 89
all 2458
= 217 1750
imp 2460 89
all 2461
imp 2462 89
= 59 1731
imp 2464 89
all 2465
imp 2466 89
= 1 1750
imp 281 2468
imp 2467 2469
all 2470
imp 2471 89
imp 2463 2472
imp 2473 89
imp 2474 89
imp 2459 89
s 18
* 1 2477
= 1 2478
imp 2474 2479
= 1 1
imp 2475 2481
imp 2482 89
imp 2480 2483
imp 2484 89
spec 2458 1 1881
mp 2474 1881 1881
intro 2487
dne 2488
intro 2489
mp 2480 1881 2490
refl 1
law 2492
intro 2493
mp 2482 2491 2494
intro 2495
mp 2485 2486 2496
intro 2497
mp 2476 1881 2498
intro 2499
= 2478 2478
imp 2474 2501
= 2478 1
imp 2475 2503
imp 2504 89
imp 2502 2505
imp 2506 89
spec 2458 2478 1881
refl 2478
law 2509
intro 2510
mp 2502 1881 2511
mp 2504 2512 2490
intro 2513
mp 2507 2508 2514
intro 2515
mp 2476 1881 2516
intro 2517
mp 2475 2500 2518
intro 2519
dne 2520
s 342
* 2522 5
s 2523
= 234 2524
imp 2525 89
all 2526
imp 2527 89
* 1 2524
+ 2529 112
= 17 2530
imp 2531 89
all 2532
imp 2533 89
imp 2534 89
imp 2528 2535
imp 2536 89
s 370
= 234 2538
imp 2539 89
all 2540
imp 2541 89
+ 1428 112
s 2543
= 217 2544
imp 2545 89
all 2546
imp 2547 89
+ 318 127
s 2549
= 59 2550
imp 2551 89
all 2552
imp 2553 89
= 1 2544
imp 281 2555
imp 2554 2556
all 2557
imp 2558 89
imp 2548 2559
imp 2560 89
+ 370 17
s 2562
* 5 2563
= 1 2564
imp 2561 2565
imp 2561 89
imp 2567 1659
imp 2568 89
imp 2566 2569
imp 2570 89
imp 270 2571
imp 254 2572
imp 2542 2573
all 2574
all 2575
all 2576
imp 2577 89
imp 2537 2578
imp 2579 89
imp 2580 89
imp 232 2581
imp 2582 89
imp 2583 89
all 2584
imp 2585 89
imp 2586 89
all 2587
imp 2588 89
imp 2589 89
all 2590
imp 2591 89
spec 2590 1 1881
imp 1963 2573
all 2594
all 2595
all 2596
imp 2597 89
imp 2034 2598
imp 2599 89
imp 2600 89
imp 232 2601
imp 2602 89
imp 2603 89
all 2604
imp 2605 89
imp 2606 89
all 2607
imp 2608 89
= 217 1737
imp 2610 89
all 2611
imp 2612 89
+ 275 245
s 2614
= 59 2615
imp 2616 89
all 2617
imp 2618 89
= 1 1737
imp 281 2620
imp 2619 2621
all 2622
imp 2623 89
imp 2613 2624
imp 2625 89
* 17 1731
= 1 2627
imp 2626 2628
imp 2626 89
imp 2630 1185
imp 2631 89
imp 2629 2632
imp 2633 89
imp 2634 2589
imp 2609 2635
= 533 1985
imp 2637 89
all 2638
imp 2639 89
+ 1990 127
= 17 2641
imp 2642 89
all 2643
imp 2644 89
imp 2645 89
imp 2640 2646
imp 2647 89
+ 318 112
s 2649
= 217 2650
imp 2651 89
all 2652
imp 2653 89
+ 1294 127
s 2655
= 59 2656
imp 2657 89
all 2658
imp 2659 89
= 1 2650
imp 281 2661
imp 2660 2662
all 2663
imp 2664 89
imp 2654 2665
imp 2666 89
+ 1428 17
s 2668
* 5 2669
= 1 2670
imp 2667 2671
imp 2667 89
imp 2673 1659
imp 2674 89
imp 2672 2675
imp 2676 89
imp 270 2677
imp 254 2678
imp 2002 2679
all 2680
all 2681
all 2682
imp 2683 89
imp 2648 2684
imp 2685 89
imp 2686 89
imp 232 2687
imp 2688 89
imp 2689 89
all 2690
imp 2691 89
imp 2692 89
all 2693
imp 2694 89
= 217 2615
imp 2696 89
all 2697
imp 2698 89
+ 820 275
s 2700
= 59 2701
imp 2702 89
all 2703
imp 2704 89
= 1 2615
imp 281 2706
imp 2705 2707
all 2708
imp 2709 89
imp 2699 2710
imp 2711 89
* 5 1737
= 1 2713
imp 2712 2714
imp 2712 89
imp 2716 1659
imp 2717 89
imp 2715 2718
imp 2719 89
s 1983
* 2721 5
s 2722
= 234 2723
imp 2724 89
all 2725
imp 2726 89
* 1 2723
+ 2728 112
= 17 2729
imp 2730 89
all 2731
imp 2732 89
imp 2733 89
imp 2727 2734
imp 2735 89
s 1428
= 234 2737
imp 2738 89
all 2739
imp 2740 89
imp 2741 2679
all 2742
all 2743
all 2744
imp 2745 89
imp 2736 2746
imp 2747 89
imp 2748 89
imp 232 2749
imp 2750 89
imp 2751 89
all 2752
imp 2753 89
imp 2754 89
all 2755
imp 2756 89
imp 2720 2757
imp 2695 2758
all 2759
+ 1294 112
s 2761
= 217 2762
imp 2763 89
all 2764
imp 2765 89
v n13
+ 2767 127
s 2768
= 59 2769
imp 2770 89
all 2771
imp 2772 89
= 1 2762
imp 281 2774
imp 2773 2775
all 2776
imp 2777 89
imp 2766 2778
imp 2779 89
+ 318 17
s 2781
* 5 2782
= 1 2783
imp 2780 2784
imp 2780 89
imp 2786 1659
imp 2787 89
imp 2785 2788
imp 2789 89
imp 270 2790
imp 254 2791
imp 1291 2792
all 2793
all 2794
all 2795
imp 2796 89
imp 1287 2797
imp 2798 89
imp 2799 89
imp 232 2800
imp 2801 89
imp 2802 89
all 2803
imp 2804 89
imp 2805 89
all 2806
imp 2807 89
imp 1401 2792
all 2809
all 2810
all 2811
imp 2812 89
imp 1396 2813
imp 2814 89
imp 2815 89
imp 232 2816
imp 2817 89
imp 2818 89
all 2819
imp 2820 89
imp 2821 89
all 2822
imp 2823 89
imp 2427 2824
imp 2808 2825
all 2826
all 2827
spec 1779 112 1881
spec 2828 17 2829
spec 2760 5 2830
spec 2636 1 2831
mp 1729 2832 1881
mp 1758 2833 1881
mp 1774 2593 2834
intro 2835
mp 2592 1881 2836
intro 2837
gen 2838
mp 2459 2521 2839
intro 2840
dne 2841
mp 2457 1881 2842
intro 2843
gen 2844
mp 1829 1881 2845
intro 2846
dne 2847
intro 2848
gen 2849
mp 2386 2454 2850
gen 2851
mp 1832 2349 2852
intro 2853
= 533 2524
imp 2855 89
all 2856
imp 2857 89
+ 2529 127
= 17 2859
imp 2860 89
all 2861
imp 2862 89
imp 2863 89
imp 2858 2864
imp 2865 89
imp 2866 2578
imp 2867 89
imp 2868 89
imp 232 2869
imp 2870 89
imp 2871 89
all 2872
imp 2873 89
imp 2874 89
all 2875
imp 2876 89
= 2022 2723
imp 2878 89
all 2879
imp 2880 89
+ 2728 245
= 17 2882
imp 2883 89
all 2884
imp 2885 89
imp 2886 89
imp 2881 2887
imp 2888 89
imp 2889 2746
imp 2890 89
imp 2891 89
imp 232 2892
imp 2893 89
imp 2894 89
all 2895
imp 2896 89
imp 2897 89
all 2898
imp 2899 89
= 169 2538
imp 2901 89
all 2902
imp 2903 89
= 7 698
imp 2905 89
all 2906
imp 2907 89
* 1 698
+ 2909 5
= 275 2910
imp 2911 89
all 2912
imp 2913 89
imp 2914 89
imp 2908 2915
imp 2916 89
imp 2917 317
imp 2904 2918
all 2919
all 2920
imp 2921 89
imp 2889 2922
imp 2923 89
imp 2924 89
all 2925
imp 2926 89
imp 2927 89
all 2928
s 1397
* 2930 5
s 2931
= 234 2932
imp 2933 89
all 2934
imp 2935 89
* 1 2932
+ 2937 112
= 17 2938
imp 2939 89
all 2940
imp 2941 89
imp 2942 89
imp 2936 2943
imp 2944 89
= 169 2737
imp 2946 89
all 2947
imp 2948 89
imp 829 317
imp 2949 2950
all 2951
all 2952
imp 2953 89
imp 2945 2954
imp 2955 89
imp 2956 89
all 2957
imp 2958 89
imp 2959 89
all 2960
imp 2961 89
= 370 967
imp 2963 89
all 2964
imp 2965 89
imp 2966 89
imp 965 2967
imp 2968 89
imp 2969 317
imp 413 2970
all 2971
all 2972
imp 2973 89
imp 448 2974
imp 2975 89
imp 2976 89
all 2977
imp 2978 89
imp 2979 89
all 2980
imp 2981 89
all 2982
all 2983
spec 990 5 1881
spec 2984 1 2985
spec 988 433 2986
spec 2962 17 2987
+ 342 1
= 2989 2932
imp 2990 89
all 2991
imp 2992 89
+ 2937 275
= 17 2994
imp 2995 89
all 2996
imp 2997 89
imp 2998 89
imp 2993 2999
imp 3000 89
s 318
= 234 3002
imp 3003 89
all 3004
imp 3005 89
imp 3006 2792
all 3007
all 3008
all 3009
imp 3010 89
imp 3001 3011
imp 3012 89
imp 3013 89
imp 232 3014
imp 3015 89
imp 3016 89
all 3017
imp 3018 89
imp 3019 89
all 3020
imp 3021 89
+ 1983 1
s 2538
* 3024 5
s 3025
= 3023 3026
imp 3027 89
all 3028
imp 3029 89
* 1 3026
+ 3031 820
= 17 3032
imp 3033 89
all 3034
imp 3035 89
imp 3036 89
imp 3030 3037
imp 3038 89
s 1294
= 234 3040
imp 3041 89
all 3042
imp 3043 89
+ 2767 112
s 3045
= 217 3046
imp 3047 89
all 3048
imp 3049 89
v n14
+ 3051 127
s 3052
= 59 3053
imp 3054 89
all 3055
imp 3056 89
= 1 3046
imp 281 3058
imp 3057 3059
all 3060
imp 3061 89
imp 3050 3062
imp 3063 89
+ 1294 17
s 3065
* 5 3066
= 1 3067
imp 3064 3068
imp 3064 89
imp 3070 1659
imp 3071 89
imp 3069 3072
imp 3073 89
imp 270 3074
imp 254 3075
imp 3044 3076
all 3077
all 3078
all 3079
imp 3080 89
imp 3039 3081
imp 3082 89
imp 3083 89
imp 232 3084
imp 3085 89
imp 3086 89
all 3087
imp 3088 89
imp 3089 89
all 3090
imp 3091 89
= 112 2994
imp 3093 89
all 3094
imp 3095 89
imp 3096 89
imp 2993 3097
imp 3098 89
imp 2074 2790
imp 2067 3100
imp 3006 3101
all 3102
all 3103
all 3104
imp 3105 89
imp 3099 3106
imp 3107 89
imp 3108 89
imp 2053 3109
imp 3110 89
imp 3111 89
all 3112
imp 3113 89
spec 3090 5 1881
spec 3112 1 1881
* 51 112
s 3117
= 217 3118
imp 3119 89
all 3120
imp 3121 89
* 1 3118
+ 3123 51
= 127 3124
imp 3125 89
all 3126
imp 3127 89
imp 3128 89
imp 3122 3129
imp 3130 89
= 538 1983
imp 3132 89
all 3133
imp 3134 89
= 538 1397
imp 3136 89
all 3137
imp 3138 89
* 51 127
s 3140
= 7 3141
imp 3142 89
all 3143
imp 3144 89
* 1 3141
+ 3146 5
= 245 3147
imp 3148 89
all 3149
imp 3150 89
imp 3151 89
imp 3145 3152
imp 3153 89
* 51 17
s 3155
= 7 3156
imp 3157 89
all 3158
imp 3159 89
* 1 3156
+ 3161 5
= 112 3162
imp 3163 89
all 3164
imp 3165 89
imp 3166 89
imp 3160 3167
imp 3168 89
imp 3154 3169
imp 3139 3170
spec 2920 0 1881
spec 3171 51 3172
spec 566 275 1881
mp 3135 3173 3174
mp 3131 3175 1881
mp 232 1881 3176
mp 2889 1881 1881
= 17 370
imp 3179 89
* 255 275
s 3181
= 7 3182
imp 3183 89
all 3184
imp 3185 89
* 1 3182
+ 3187 5
= 820 3188
imp 3189 89
all 3190
imp 3191 89
imp 3192 89
imp 3186 3193
imp 3194 89
* 233 275
s 3196
= 169 3197
imp 3198 89
all 3199
imp 3200 89
* 1 3197
+ 3202 17
= 820 3203
imp 3204 89
all 3205
imp 3206 89
imp 3207 89
imp 3201 3208
imp 3209 89
= 533 318
imp 3211 89
all 3212
imp 3213 89
* 433 820
s 3215
= 234 3216
imp 3217 89
all 3218
imp 3219 89
* 1 3216
+ 3221 112
= 296 3222
imp 3223 89
all 3224
imp 3225 89
imp 3226 89
imp 3220 3227
imp 3228 89
* 1072 820
s 3230
= 7 3231
imp 3232 89
all 3233
imp 3234 89
* 1 3231
+ 3236 5
= 296 3237
imp 3238 89
all 3239
imp 3240 89
imp 3241 89
imp 3235 3242
imp 3243 89
= 217 2656
imp 3245 89
all 3246
imp 3247 89
+ 2767 245
s 3249
= 59 3250
imp 3251 89
all 3252
imp 3253 89
= 1 2656
imp 281 3255
imp 3254 3256
all 3257
imp 3258 89
imp 3248 3259
imp 3260 89
* 17 2650
= 1 3262
imp 3261 3263
imp 3261 89
imp 3265 1185
imp 3266 89
imp 3264 3267
imp 3268 89
imp 3244 3269
imp 3229 3270
imp 3214 3271
= 2022 1294
imp 3273 89
all 3274
imp 3275 89
* 859 296
s 3277
= 169 3278
imp 3279 89
all 3280
imp 3281 89
* 1 3278
+ 3283 17
= 370 3284
imp 3285 89
all 3286
imp 3287 89
imp 3288 89
imp 3282 3289
imp 3290 89
* 1381 296
s 3292
= 7 3293
imp 3294 89
all 3295
imp 3296 89
* 1 3293
+ 3298 5
= 370 3299
imp 3300 89
all 3301
imp 3302 89
imp 3303 89
imp 3297 3304
imp 3305 89
= 217 3250
imp 3307 89
all 3308
imp 3309 89
+ 3051 275
s 3311
= 59 3312
imp 3313 89
all 3314
imp 3315 89
= 1 3250
imp 281 3317
imp 3316 3318
all 3319
imp 3320 89
imp 3310 3321
imp 3322 89
* 5 2656
= 1 3324
imp 3323 3325
imp 3323 89
imp 3327 1659
imp 3328 89
imp 3326 3329
imp 3330 89
imp 3306 3331
imp 3291 3332
imp 3276 3333
all 3334
= 234 2767
imp 3336 89
all 3337
imp 3338 89
* 233 370
s 3340
= 169 3341
imp 3342 89
all 3343
imp 3344 89
* 1 3341
+ 3346 17
= 1428 3347
imp 3348 89
all 3349
imp 3350 89
imp 3351 89
imp 3345 3352
imp 3353 89
* 255 370
s 3355
= 7 3356
imp 3357 89
all 3358
imp 3359 89
* 1 3356
+ 3361 5
= 1428 3362
imp 3363 89
all 3364
imp 3365 89
imp 3366 89
imp 3360 3367
imp 3368 89
+ 3051 112
s 3370
= 217 3371
imp 3372 89
all 3373
imp 3374 89
v n15
+ 3376 127
s 3377
= 59 3378
imp 3379 89
all 3380
imp 3381 89
= 1 3371
imp 281 3383
imp 3382 3384
all 3385
imp 3386 89
imp 3375 3387
imp 3388 89
+ 2767 17
s 3390
* 5 3391
= 1 3392
imp 3389 3393
imp 3389 89
imp 3395 1659
imp 3396 89
imp 3394 3397
imp 3398 89
imp 3369 3399
imp 3354 3400
imp 3339 3401
all 3402
all 3403
spec 3404 17 1881
spec 3335 5 3405
spec 3272 1 3406
mp 2002 3407 1881
= 169 3040
imp 3409 89
all 3410
imp 3411 89
imp 3412 1007
all 3413
all 3414
s 2767
= 169 3416
imp 3417 89
all 3418
imp 3419 89
* 168 370
s 3421
= 7 3422
imp 3423 89
all 3424
imp 3425 89
* 1 3422
+ 3427 5
= 1428 3428
imp 3429 89
all 3430
imp 3431 89
imp 3432 89
imp 3426 3433
imp 3434 89
imp 3435 974
imp 3420 3436
all 3437
all 3438
= 533 3002
imp 3440 89
all 3441
imp 3442 89
= 7 2122
imp 3444 89
all 3445
imp 3446 89
+ 2127 5
= 275 3448
imp 3449 89
all 3450
imp 3451 89
imp 3452 89
imp 3447 3453
imp 3454 89
= 7 3216
imp 3456 89
all 3457
imp 3458 89
+ 3221 5
= 296 3460
imp 3461 89
all 3462
imp 3463 89
imp 3464 89
imp 3459 3465
imp 3466 89
imp 3455 3467
imp 3443 3468
imp 3439 3469
s 3051
= 169 3471
imp 3472 89
all 3473
imp 3474 89
* 168 1428
s 3476
= 7 3477
imp 3478 89
all 3479
imp 3480 89
* 1 3477
+ 3482 5
= 318 3483
imp 3484 89
all 3485
imp 3486 89
imp 3487 89
imp 3481 3488
imp 3489 89
imp 3490 1006
imp 3475 3491
all 3492
all 3493
imp 829 1006
imp 3412 3495
imp 3494 3496
all 3497
* 168 318
s 3499
= 7 3500
imp 3501 89
all 3502
imp 3503 89
* 1 3500
+ 3505 5
= 1294 3506
imp 3507 89
all 3508
imp 3509 89
imp 3510 89
imp 3504 3511
imp 3512 89
imp 3513 3435
imp 813 3514
all 3515
all 3516
imp 974 3435
imp 1014 3518
imp 3517 3519
all 3520
all 3521
* 168 1294
s 3523
= 7 3524
imp 3525 89
all 3526
imp 3527 89
* 1 3524
+ 3529 5
= 2767 3530
imp 3531 89
all 3532
imp 3533 89
imp 3534 89
imp 3528 3535
imp 3536 89
= 318 822
imp 3538 89
all 3539
imp 3540 89
imp 3541 89
imp 819 3542
imp 3543 89
imp 3537 3544
imp 813 3545
all 3546
all 3547
= 370 938
imp 3549 89
all 3550
imp 3551 89
imp 3552 89
imp 936 3553
imp 3554 89
imp 3555 3490
imp 1014 3556
imp 3548 3557
all 3558
all 3559
all 3560
* 168 2767
s 3562
= 7 3563
imp 3564 89
all 3565
imp 3566 89
* 1 3563
+ 3568 5
= 3051 3569
imp 3570 89
all 3571
imp 3572 89
imp 3573 89
imp 3567 3574
imp 3575 89
imp 3576 829
imp 813 3577
all 3578
all 3579
imp 1021 3513
imp 1014 3581
imp 3580 3582
all 3583
all 3584
all 3585
all 3586
= 3376 999
imp 3588 89
all 3589
imp 3590 89
imp 3591 89
imp 997 3592
imp 3593 89
imp 3594 829
imp 813 3595
all 3596
all 3597
= 2767 822
imp 3599 89
all 3600
imp 3601 89
imp 3602 89
imp 819 3603
imp 3604 89
imp 1021 3605
imp 1014 3606
imp 3598 3607
all 3608
all 3609
all 3610
all 3611
all 3612
spec 1030 275 1881
spec 3613 245 3614
spec 3587 127 3615
spec 3561 112 3616
spec 3522 2538 3617
spec 3498 17 3618
spec 3470 5 3619
mp 3415 3620 1881
+ 1428 1
= 3622 2737
imp 3623 89
all 3624
imp 3625 89
+ 318 1
= 3627 5
imp 3628 89
all 3629
imp 3630 89
= 533 5
imp 3632 89
all 3633
imp 3634 89
imp 3631 3635
imp 3214 3636
= 2022 17
imp 3638 89
all 3639
imp 3640 89
= 2022 5
imp 3642 89
all 3643
imp 3644 89
imp 108 3645
imp 3641 3646
all 3647
spec 125 168 1881
spec 3648 370 3649
spec 3637 2538 3650
mp 2002 3651 1881
spec 102 370 1881
mp 3626 3652 3653
mp 2741 3621 3654
mp 254 3655 1881
mp 3210 3408 3656
+ 255 1
= 3658 2737
imp 3659 89
all 3660
imp 3661 89
+ 1072 1
= 3663 3002
imp 3664 89
all 3665
imp 3666 89
imp 2147 3244
imp 3667 3668
imp 3439 3669
spec 3498 168 3618
spec 3670 1 3671
mp 3415 3672 1881
= 3663 6
imp 3674 89
all 3675
imp 3676 89
imp 3635 3677
spec 175 168 1881
spec 3678 370 3679
mp 2002 3680 1881
mp 3662 3673 3681
mp 270 3682 1881
mp 3195 3657 3683
intro 3684
= 113 1428
imp 3686 89
all 3687
imp 3688 89
= 112 1
imp 3690 89
imp 3691 3635
imp 930 3692
spec 210 17 1881
spec 3693 370 3694
= 533 6
imp 3696 89
all 3697
imp 3698 89
imp 3699 930
spec 495 17 1881
spec 3700 370 3701
mp 2741 3702 1881
mp 3689 3695 3703
mp 3180 3704 1881
mp 2002 3685 3705
mp 2677 1881 3706
intro 3707
* 2737 127
s 3709
= 169 3710
imp 3711 89
all 3712
imp 3713 89
* 1 3710
+ 3715 17
= 245 3716
imp 3717 89
all 3718
imp 3719 89
imp 3720 89
imp 3714 3721
imp 3722 89
+ 1294 5
s 3724
= 217 3725
imp 3726 89
all 3727
imp 3728 89
= 59 3391
imp 3730 89
all 3731
imp 3732 89
= 1 3725
imp 281 3734
imp 3733 3735
all 3736
imp 3737 89
imp 3729 3738
imp 3739 89
s 3627
* 17 3741
= 5 3742
imp 3740 3743
imp 3740 89
imp 3745 2107
imp 3746 89
imp 3744 3747
imp 3748 89
= 1 112
refl 17
law 3751
subst 3750 17 370 1881 3752
+ 1294 318
s 3754
= 217 3755
imp 3756 89
all 3757
imp 3758 89
+ 2767 1294
s 3760
= 59 3761
imp 3762 89
all 3763
imp 3764 89
= 1 3755
imp 281 3766
imp 3765 3767
all 3768
imp 3769 89
imp 3759 3770
imp 3771 89
+ 318 1428
s 3773
* 17 3774
= 1 3775
imp 3772 3776
imp 3772 89
imp 3778 1185
imp 3779 89
imp 3777 3780
imp 3781 89
s 2737
* 3783 127
s 3784
= 7 3785
imp 3786 89
all 3787
imp 3788 89
* 1 3785
+ 3790 5
= 245 3791
imp 3792 89
all 3793
imp 3794 89
imp 3795 89
imp 3789 3796
imp 3797 89
+ 1397 1
= 3799 3785
imp 3800 89
all 3801
imp 3802 89
+ 3790 296
= 245 3804
imp 3805 89
all 3806
imp 3807 89
imp 3808 89
imp 3803 3809
imp 3810 89
+ 2538 1
s 3002
* 3813 245
s 3814
= 3812 3815
imp 3816 89
all 3817
imp 3818 89
* 1 3815
+ 3820 370
= 275 3821
imp 3822 89
all 3823
imp 3824 89
imp 3825 89
imp 3819 3826
imp 3827 89
= 7 3815
imp 3829 89
all 3830
imp 3831 89
+ 3820 5
= 275 3833
imp 3834 89
all 3835
imp 3836 89
imp 3837 89
imp 3832 3838
imp 3839 89
= 296 1
imp 3840 3841
imp 3828 3842
s 3040
* 3844 275
s 3845
= 169 3846
imp 3847 89
all 3848
imp 3849 89
* 1 3846
+ 3851 17
= 820 3852
imp 3853 89
all 3854
imp 3855 89
imp 3856 89
imp 3850 3857
imp 3858 89
= 7 3846
imp 3860 89
all 3861
imp 3862 89
+ 3851 5
= 820 3864
imp 3865 89
all 3866
imp 3867 89
imp 3868 89
imp 3863 3869
imp 3870 89
imp 3871 104
imp 3859 3872
all 3873
= 7 2240
imp 3875 89
all 3876
imp 3877 89
+ 2245 5
= 296 3879
imp 3880 89
all 3881
imp 3882 89
imp 3883 89
imp 3878 3884
imp 3885 89
imp 3886 104
imp 2253 3887
all 3888
all 3889
= 370 247
imp 3891 89
all 3892
imp 3893 89
imp 3894 89
imp 244 3895
imp 3896 89
= 370 912
imp 3898 89
all 3899
imp 3900 89
imp 3901 89
imp 911 3902
imp 3903 89
imp 3904 104
imp 3897 3905
all 3906
all 3907
all 3908
spec 925 127 1881
spec 3909 112 3910
spec 3890 2538 3911
spec 3874 820 3912
spec 3843 1 3913
mp 3811 3914 1881
s 6
* 3916 245
s 3917
= 169 3918
imp 3919 89
all 3920
imp 3921 89
* 1 3918
+ 3923 17
= 275 3924
imp 3925 89
all 3926
imp 3927 89
imp 3928 89
imp 3922 3929
imp 3930 89
subst 3931 17 370 1881 1881
mp 3798 3915 3932
* 1 3774
= 296 3934
imp 3772 3935
imp 3778 3841
imp 3937 89
imp 3936 3938
imp 3939 89
= 3812 3710
imp 3941 89
all 3942
imp 3943 89
+ 3715 370
= 245 3945
imp 3946 89
all 3947
imp 3948 89
imp 3949 89
imp 3944 3950
imp 3951 89
+ 2737 1
* 3002 245
s 3954
= 3953 3955
imp 3956 89
all 3957
imp 3958 89
* 1 3955
+ 3960 1428
= 275 3961
imp 3962 89
all 3963
imp 3964 89
imp 3965 89
imp 3959 3966
imp 3967 89
= 7 3955
imp 3969 89
all 3970
imp 3971 89
+ 3960 5
= 275 3973
imp 3974 89
all 3975
imp 3976 89
imp 3977 89
imp 3972 3978
imp 3979 89
= 370 1
imp 3980 3981
imp 3968 3982
* 3040 275
s 3984
= 169 3985
imp 3986 89
all 3987
imp 3988 89
* 1 3985
+ 3990 17
= 820 3991
imp 3992 89
all 3993
imp 3994 89
imp 3995 89
imp 3989 3996
imp 3997 89
= 7 3985
imp 3999 89
all 4000
imp 4001 89
+ 3990 5
= 820 4003
imp 4004 89
all 4005
imp 4006 89
imp 4007 89
imp 4002 4008
imp 4009 89
imp 4010 104
imp 3998 4011
all 4012
spec 3890 370 3911
spec 4013 296 4014
spec 3983 5 4015
* 2737 275
s 4017
= 3812 4018
imp 4019 89
all 4020
imp 4021 89
* 1 4018
+ 4023 370
= 820 4024
imp 4025 89
all 4026
imp 4027 89
imp 4028 89
imp 4022 4029
imp 4030 89
= 3953 2737
imp 4032 89
all 4033
imp 4034 89
+ 3002 1
= 4036 3002
imp 4037 89
all 4038
imp 4039 89
* 3002 820
s 4041
= 7 4042
imp 4043 89
all 4044
imp 4045 89
* 1 4042
+ 4047 5
= 296 4048
imp 4049 89
all 4050
imp 4051 89
imp 4052 89
imp 4046 4053
imp 4054 89
imp 4055 3980
imp 4040 4056
spec 3414 370 1881
spec 4057 296 4058
spec 92 2538 1881
mp 4035 4059 4060
mp 4031 4061 1881
mp 3952 4016 4062
mp 3723 4063 1881
subst 3940 296 5 4064 1881
subst 3782 820 1 3933 4065
subst 3749 370 17 3753 4066
intro 4067
* 6 245
s 4069
= 234 4070
imp 4071 89
all 4072
imp 4073 89
* 1 4070
+ 4075 112
= 275 4076
imp 4077 89
all 4078
imp 4079 89
imp 4080 89
imp 4074 4081
imp 4082 89
subst 4083 17 370 1881 1881
mp 3723 4068 4084
mp 2677 1881 4085
intro 4086
mp 3180 3708 4087
intro 4088
dne 4089
intro 4090
intro 4091
intro 4092
gen 4093
gen 4094
gen 4095
mp 2745 3178 4096
intro 4097
mp 2891 3177 4098
intro 4099
mp 2894 3116 4100
intro 4101
mp 3114 3115 4102
intro 4103
intro 4104
mp 2921 1881 1881
intro 4106
intro 4107
mp 2923 1881 4108
intro 4109
dne 4110
mp 2921 4105 4111
intro 4112
intro 3178
intro 4114
mp 2923 1881 4115
intro 4116
dne 4117
mp 2889 4113 4118
intro 4119
mp 2924 4120 1881
mp 3092 1881 4121
intro 4122
gen 4123
mp 2926 1881 4124
intro 4125
dne 4126
mp 3022 1881 4127
intro 4128
gen 4129
mp 2929 2988 4130
intro 4131
dne 4132
intro 4133
mp 1717 1881 1881
intro 4135
intro 4136
mp 1719 1881 4137
intro 4138
dne 4139
mp 1717 4134 4140
intro 4141
mp 1287 1881 1881
intro 4143
intro 4144
mp 1719 1881 4145
intro 4146
dne 4147
mp 1287 4142 4148
intro 4149
mp 1720 1881 1881
intro 4151
intro 4152
mp 1722 1881 4153
intro 4154
dne 4155
mp 1720 4150 4156
intro 4157
mp 1722 1881 2322
intro 4159
dne 4160
mp 232 4158 4161
intro 4162
mp 1723 4163 1881
mp 2900 1881 4164
intro 4165
gen 4166
mp 1725 1881 4167
intro 4168
dne 4169
mp 2877 1881 4170
intro 4171
gen 4172
mp 1728 1881 4173
intro 4174
dne 4175
intro 4176
intro 4177
gen 4178
gen 4179
gen 4180
gen 4181
mp 1780 2854 4182
intro 4183
= 51 225
imp 4185 89
all 4186
imp 4187 89
imp 4188 89
imp 223 4189
imp 4190 89
= 51 247
imp 4192 89
all 4193
imp 4194 89
imp 4195 89
imp 244 4196
imp 4197 89
= 51 263
imp 4199 89
all 4200
imp 4201 89
imp 4202 89
imp 261 4203
imp 4204 89
+ 245 112
s 4206
= 217 4207
imp 4208 89
all 4209
imp 4210 89
+ 275 127
s 4212
= 59 4213
imp 4214 89
all 4215
imp 4216 89
= 1 4207
imp 281 4218
imp 4217 4219
all 4220
imp 4221 89
imp 4211 4222
imp 4223 89
s 133
* 5 4225
= 1 4226
imp 4224 4227
imp 4224 89
imp 4229 1659
imp 4230 89
imp 4228 4231
imp 4232 89
imp 4205 4233
imp 4198 4234
imp 238 4235
all 4236
all 4237
all 4238
imp 4239 89
imp 4191 4240
imp 4241 89
imp 4242 89
imp 4191 4243
imp 4244 89
imp 4245 89
all 4246
imp 4247 89
spec 1679 51 1881
* 51 51
s 4250
= 217 4251
imp 4252 89
all 4253
imp 4254 89
* 1 4251
+ 4256 51
= 51 4257
imp 4258 89
all 4259
imp 4260 89
imp 4261 89
imp 4255 4262
imp 4263 89
* 233 51
s 4265
= 169 4266
imp 4267 89
all 4268
imp 4269 89
* 1 4266
+ 4271 17
= 51 4272
imp 4273 89
all 4274
imp 4275 89
imp 4276 89
imp 4270 4277
imp 4278 89
* 255 51
s 4280
= 7 4281
imp 4282 89
all 4283
imp 4284 89
* 1 4281
+ 4286 5
= 51 4287
imp 4288 89
all 4289
imp 4290 89
imp 4291 89
imp 4285 4292
imp 4293 89
imp 4294 1758
imp 4279 4295
imp 238 4296
all 4297
all 4298
all 4299
imp 4300 89
imp 4264 4301
imp 4302 89
imp 4303 89
imp 4264 4304
imp 4305 89
spec 4246 51 1881
+ 216 0
= 4308 4251
spec 4253 0 1881
= 4308 1
+ 51 51
= 1 4251
= 4251 1
= 1 4312
= 4312 1
+ 51 0
s 4317
= 4318 193
add0 51
law 4320
refl 4318
law 4322
subst 4319 4317 51 4321 4323
addS 51 0
law 4325
subst 4316 4318 216 4324 4326
refl 4312
law 4328
subst 4315 4312 216 4327 4329
= 4251 193
spec 56 51 1881
refl 4251
law 4333
subst 4331 4250 51 4332 4334
subst 4314 216 4312 4330 4335
subst 4313 4251 4312 4336 4334
+ 4312 0
add0 4312
law 4339
+ 1 0
= 4308 4341
refl 4308
law 4343
subst 4342 216 4312 4330 4344
subst 4311 4338 4312 4340 4345
subst 4311 4312 4251 4337 4346
mp 4309 4310 4347
intro 4348
mp 4255 1881 4349
* 0 4251
+ 4351 51
= 51 4352
spec 4259 0 1881
= 1 4352
= 4352 1
+ 0 51
spec 3 51 1881
+ 1 51
= 4352 4359
= 4351 1
* 0 4312
spec 49 4312 1881
= 4351 48
refl 4351
law 4365
subst 4364 4251 4312 4336 4366
subst 4361 4362 0 4363 4367
refl 4352
law 4369
subst 4360 4351 0 4368 4370
subst 4356 4357 51 4358 4371
subst 4355 4352 51 4372 4370
mp 4353 4354 4373
intro 4374
mp 4261 4350 4375
intro 4376
mp 4264 1881 4377
= 234 112
imp 4379 89
all 4380
imp 4381 89
spec 181 17 1881
= 2 112
imp 4384 89
all 4385
imp 4386 89
= 533 0
imp 4388 89
all 4389
imp 4390 89
imp 97 3635
imp 4391 4392
spec 3648 0 3649
spec 4393 17 4394
mp 238 4395 1881
spec 97 17 1881
mp 4387 4396 4397
mp 4382 4383 4398
intro 4399
dne 4400
intro 4401
intro 4402
intro 4403
gen 4404
gen 4405
gen 4406
mp 4300 4378 4407
intro 4408
mp 4303 4378 4409
intro 4410
mp 4306 4307 4411
intro 4412
mp 4248 4249 4413
intro 4414
gen 4415
mp 1682 4184 4416
intro 4417
imp 1427 1329
all 4419
all 4420
all 4421
imp 4422 89
imp 448 4423
imp 4424 89
imp 4425 89
imp 232 4426
imp 4427 89
imp 4428 89
all 4429
imp 4430 89
imp 4431 89
all 4432
imp 4433 89
imp 4434 89
all 4435
imp 4436 89
spec 1485 5 1881
spec 4437 1 4438
imp 1531 1432
imp 4440 89
imp 4441 89
all 4442
imp 4443 89
imp 1438 1545
imp 274 4445
imp 4446 89
imp 4444 4447
imp 4448 89
imp 4449 89
imp 1430 4450
imp 4451 89
imp 4452 89
imp 1499 4453
imp 4454 89
imp 4455 89
all 4456
imp 4457 89
imp 1493 4458
imp 4459 1563
imp 4460 89
imp 4461 1600
imp 4462 89
imp 4463 89
all 4464
imp 4465 89
imp 4466 89
all 4467
imp 4468 89
imp 317 4469
imp 1113 4470
all 4471
all 4472
imp 4473 89
imp 1131 4474
imp 4475 89
imp 4476 89
imp 232 4477
imp 4478 89
imp 4479 89
all 4480
imp 4481 89
imp 4482 89
all 4483
imp 4484 89
imp 4485 89
all 4486
imp 4487 89
spec 4486 1 1881
imp 1131 1334
imp 4490 89
imp 4491 89
imp 232 4492
imp 4493 89
imp 4494 89
all 4495
imp 4496 89
imp 4497 89
all 4498
imp 4499 89
imp 4500 4485
= 1294 0
imp 4502 294
= 64 2767
imp 4504 89
imp 369 4505
imp 4506 89
imp 4507 89
all 4508
imp 4509 89
imp 4502 89
imp 4511 388
imp 381 4512
imp 4513 89
imp 4510 4514
imp 4515 89
imp 4516 89
imp 4503 4517
imp 4518 89
imp 4519 89
imp 295 4520
imp 4521 89
imp 4522 89
all 4523
imp 4524 89
imp 288 4525
imp 4526 407
imp 4527 89
imp 4528 466
imp 4529 89
imp 4530 89
all 4531
imp 4532 89
imp 4533 89
all 4534
imp 4535 89
imp 270 4536
imp 254 4537
imp 1427 4538
all 4539
all 4540
all 4541
imp 4542 89
imp 448 4543
imp 4544 89
imp 4545 89
imp 232 4546
imp 4547 89
imp 4548 89
all 4549
imp 4550 89
imp 4551 89
all 4552
imp 4553 89
imp 1531 1296
imp 4555 89
imp 4556 89
all 4557
imp 4558 89
imp 1302 1545
imp 274 4560
imp 4561 89
imp 4559 4562
imp 4563 89
imp 4564 89
imp 1293 4565
imp 4566 89
imp 4567 89
imp 1499 4568
imp 4569 89
imp 4570 89
all 4571
imp 4572 89
imp 1493 4573
imp 4574 1563
imp 4575 89
imp 4576 1600
imp 4577 89
imp 4578 89
all 4579
imp 4580 89
imp 4581 89
all 4582
imp 4583 89
imp 317 4584
imp 413 4585
all 4586
all 4587
imp 4588 89
imp 448 4589
imp 4590 89
imp 4591 89
imp 232 4592
imp 4593 89
imp 4594 89
all 4595
imp 4596 89
imp 4597 89
all 4598
imp 4599 89
imp 4554 4600
all 4601
spec 1627 17 1881
spec 4602 5 4603
spec 4501 1 4604
mp 1481 4605 1881
mp 1624 4489 4606
intro 4607
mp 4488 1881 4608
intro 4609
gen 4610
mp 1483 4439 4611
intro 4612
dne 4613
gen 4614
gen 4615
mp 1633 4418 4616
intro 4617
imp 1287 4474
imp 4619 89
imp 4620 89
imp 232 4621
imp 4622 89
imp 4623 89
all 4624
imp 4625 89
imp 4626 89
all 4627
imp 4628 89
imp 302 4585
all 4630
all 4631
imp 4632 89
imp 2034 4633
imp 4634 89
imp 4635 89
imp 232 4636
imp 4637 89
imp 4638 89
all 4639
imp 4640 89
imp 4641 89
all 4642
imp 4643 89
= 245 310
imp 4645 89
all 4646
imp 4647 89
imp 4648 89
imp 308 4649
imp 4650 89
= 820 1589
imp 4652 89
all 4653
imp 4654 89
imp 4655 89
imp 1587 4656
imp 4657 89
imp 4658 89
imp 1579 4659
imp 4660 89
imp 4661 89
imp 4461 4662
imp 4663 89
imp 4664 89
all 4665
imp 4666 89
imp 4667 89
all 4668
imp 4669 89
imp 4651 4670
imp 1113 4671
all 4672
all 4673
imp 4674 89
imp 2060 4675
imp 4676 89
imp 4677 89
imp 2053 4678
imp 4679 89
imp 4680 89
all 4681
imp 4682 89
spec 4642 5 1881
spec 4681 1 1881
imp 270 89
all 4686
imp 2917 89
all 4688
imp 4689 89
= 820 310
imp 4691 89
all 4692
imp 4693 89
imp 4694 89
imp 308 4695
imp 4696 89
imp 4697 89
all 4698
imp 4699 89
all 4700
spec 657 112 1881
spec 4701 17 4702
spec 4690 6 4703
* 127 5
s 4705
+ 4706 1
= 4707 2196
imp 4708 89
all 4709
imp 4710 89
+ 2201 4705
= 820 4712
imp 4713 89
all 4714
imp 4715 89
imp 4716 89
imp 4711 4717
imp 4718 89
imp 4719 89
imp 460 4720
imp 4721 89
imp 4722 89
imp 1455 4723
imp 4724 89
imp 4725 89
all 4726
imp 4727 89
imp 4728 89
all 4729
imp 4730 89
= 59 820
imp 4732 89
all 4733
imp 4734 89
= 1 275
imp 281 4736
imp 4735 4737
all 4738
imp 4739 89
imp 381 4740
imp 4741 89
+ 820 1
= 4743 51
imp 4744 89
all 4745
imp 4746 89
imp 4747 294
* 5 1294
s 4749
+ 4750 1
= 4751 324
imp 4752 89
all 4753
imp 4754 89
+ 329 4749
= 127 4756
imp 4757 89
all 4758
imp 4759 89
imp 4760 89
imp 4755 4761
imp 4762 89
imp 317 4763
imp 302 4764
all 4765
all 4766
imp 4767 358
imp 4768 89
imp 4769 89
imp 232 4770
imp 4771 89
imp 4772 89
all 4773
imp 4774 89
imp 4775 89
all 4776
imp 4777 89
imp 4778 1296
imp 4779 89
imp 4780 89
all 4781
imp 4782 89
= 217 820
imp 4784 89
all 4785
imp 4786 89
* 820 1
= 4788 5
imp 4789 89
all 4790
imp 4791 89
imp 4792 89
imp 1302 4793
imp 4787 4794
imp 4795 89
imp 4783 4796
imp 4797 89
imp 4798 89
imp 1293 4799
imp 4800 89
imp 4801 89
imp 4748 4802
imp 4803 89
imp 4804 89
all 4805
imp 4806 89
imp 4742 4807
imp 4742 89
imp 4809 405
imp 4810 89
imp 4808 4811
imp 4812 89
imp 413 1517
all 4814
all 4815
imp 4816 449
imp 4817 89
imp 4818 89
imp 232 4819
imp 4820 89
imp 4821 89
all 4822
imp 4823 89
imp 4824 89
all 4825
imp 4826 89
= 17 1156
imp 4828 89
imp 4827 4829
imp 4830 89
imp 4831 89
imp 4813 4832
imp 4833 89
imp 4834 89
all 4835
imp 4836 89
imp 4837 89
all 4838
imp 4839 89
imp 2147 4840
imp 2135 4841
imp 2120 4842
= 59 296
imp 4844 89
all 4845
imp 4846 89
= 1 820
imp 281 4848
imp 4847 4849
all 4850
imp 4851 89
imp 4787 4852
imp 4853 89
+ 296 1
= 4855 51
imp 4856 89
all 4857
imp 4858 89
imp 4859 294
* 5 2767
s 4861
+ 4862 1
= 4863 324
imp 4864 89
all 4865
imp 4866 89
+ 329 4861
= 127 4868
imp 4869 89
all 4870
imp 4871 89
imp 4872 89
imp 4867 4873
imp 4874 89
imp 317 4875
imp 302 4876
all 4877
all 4878
imp 4879 358
imp 4880 89
imp 4881 89
imp 232 4882
imp 4883 89
imp 4884 89
all 4885
imp 4886 89
imp 4887 89
all 4888
imp 4889 89
imp 4890 4505
imp 4891 89
imp 4892 89
all 4893
imp 4894 89
= 217 296
imp 4896 89
all 4897
imp 4898 89
* 296 1
= 4900 5
imp 4901 89
all 4902
imp 4903 89
imp 4904 89
imp 4511 4905
imp 4899 4906
imp 4907 89
imp 4895 4908
imp 4909 89
imp 4910 89
imp 4503 4911
imp 4912 89
imp 4913 89
imp 4860 4914
imp 4915 89
imp 4916 89
all 4917
imp 4918 89
imp 4854 4919
imp 4854 89
imp 4921 405
imp 4922 89
imp 4920 4923
imp 4924 89
imp 413 338
all 4926
all 4927
imp 4928 449
imp 4929 89
imp 4930 89
imp 232 4931
imp 4932 89
imp 4933 89
all 4934
imp 4935 89
imp 4936 89
all 4937
imp 4938 89
imp 4939 463
imp 4940 89
imp 4941 89
imp 4925 4942
imp 4943 89
imp 4944 89
all 4945
imp 4946 89
imp 4947 89
all 4948
imp 4949 89
imp 2209 4950
imp 2194 4951
imp 2179 4952
all 4953
= 2767 0
imp 4955 294
= 64 3051
imp 4957 89
imp 369 4958
imp 4959 89
imp 4960 89
all 4961
imp 4962 89
imp 4955 89
imp 4964 388
imp 381 4965
imp 4966 89
imp 4963 4967
imp 4968 89
imp 4969 89
imp 4956 4970
imp 4971 89
imp 4972 89
imp 295 4973
imp 4974 89
imp 4975 89
all 4976
imp 4977 89
imp 288 4978
imp 4979 407
imp 4980 89
imp 4981 466
imp 4982 89
imp 4983 89
all 4984
imp 4985 89
imp 4986 89
all 4987
imp 4988 89
imp 2268 4989
imp 2253 4990
imp 2002 4991
all 4992
all 4993
spec 4994 17 1881
spec 4954 5 4995
spec 4843 1 4996
mp 1427 4997 1881
mp 254 4998 1881
mp 270 4999 1881
* 245 5
s 5001
+ 5002 1
* 2522 820
s 5004
= 5003 5005
imp 5006 89
all 5007
imp 5008 89
* 1 5005
+ 5010 5001
= 296 5011
imp 5012 89
all 5013
imp 5014 89
imp 5015 89
imp 5009 5016
imp 5017 89
imp 5018 89
imp 4827 5019
imp 5020 89
imp 5021 89
imp 4813 5022
imp 5023 89
imp 5024 89
all 5025
imp 5026 89
imp 5027 89
all 5028
imp 5029 89
* 275 5
s 5031
+ 5032 1
* 2721 296
s 5034
= 5033 5035
imp 5036 89
all 5037
imp 5038 89
* 1 5035
+ 5040 5031
= 370 5041
imp 5042 89
all 5043
imp 5044 89
imp 5045 89
imp 5039 5046
imp 5047 89
imp 5048 89
imp 4939 5049
imp 5050 89
imp 5051 89
imp 4925 5052
imp 5053 89
imp 5054 89
all 5055
imp 5056 89
imp 5057 89
all 5058
imp 5059 89
imp 4747 1197
imp 1292 1197
= 169 370
imp 5063 89
all 5064
imp 5065 89
imp 5066 4764
all 5067
all 5068
imp 1998 89
imp 5069 5070
imp 5071 89
imp 5072 89
imp 232 5073
imp 5074 89
imp 5075 89
all 5076
imp 5077 89
imp 5078 89
all 5079
imp 5080 89
imp 5081 1296
imp 5082 89
imp 5083 89
all 5084
imp 5085 89
imp 5086 4796
imp 5087 89
imp 5088 89
imp 5062 5089
imp 5090 89
imp 5091 89
imp 5061 5092
imp 5093 89
imp 5094 89
all 5095
imp 5096 89
imp 4742 5097
imp 4809 294
imp 5099 89
imp 5098 5100
imp 5101 89
imp 1113 1517
all 5103
all 5104
imp 5105 1132
imp 5106 89
imp 5107 89
imp 232 5108
imp 5109 89
imp 5110 89
all 5111
imp 5112 89
imp 5113 89
all 5114
imp 5115 89
imp 5116 5019
imp 5117 89
imp 5118 89
imp 5102 5119
imp 5120 89
imp 5121 89
all 5122
imp 5123 89
spec 5058 5 1881
spec 5122 1 1881
mp 1455 1881 1881
mp 460 1881 1881
= 7 5005
imp 5129 89
all 5130
imp 5131 89
+ 5010 5
= 296 5133
imp 5134 89
all 5135
imp 5136 89
imp 5137 89
imp 5132 5138
imp 5139 89
subst 5140 17 461 1881 1881
mp 4719 5128 5141
intro 5142
mp 4722 5127 5143
intro 5144
mp 4725 5126 5145
intro 5146
mp 5124 5125 5147
intro 5148
intro 5149
mp 462 1881 1881
intro 5151
intro 5152
mp 464 1881 5153
intro 5154
dne 5155
mp 462 5150 5156
intro 5157
intro 5128
intro 5159
mp 464 1881 5160
intro 5161
dne 5162
mp 460 5158 5163
intro 5164
mp 465 1881 1881
intro 5166
intro 5167
mp 1456 1881 5168
intro 5169
dne 5170
mp 465 5165 5171
intro 5172
intro 5127
intro 5174
mp 1456 1881 5175
intro 5176
dne 5177
mp 1455 5173 5178
intro 5179
mp 1457 5180 1881
mp 5060 1881 5181
intro 5182
gen 5183
mp 1459 1881 5184
intro 5185
dne 5186
mp 5030 1881 5187
intro 5188
gen 5189
mp 1462 5000 5190
intro 5191
dne 5192
mp 4731 1881 5193
intro 5194
gen 5195
mp 4687 4704 5196
intro 5197
dne 5198
intro 5199
intro 5200
gen 5201
gen 5202
mp 1612 2093 5203
intro 5204
mp 1615 2092 5205
intro 5206
mp 1618 4685 5207
intro 5208
mp 4683 4684 5209
intro 5210
intro 5211
mp 1469 1881 1881
intro 5213
intro 5214
mp 1471 1881 5215
intro 5216
dne 5217
mp 1469 5212 5218
intro 5219
mp 1471 1881 2307
intro 5221
dne 5222
mp 448 5220 5223
intro 5224
mp 1472 1881 1881
intro 5226
intro 5227
mp 1474 1881 5228
intro 5229
dne 5230
mp 1472 5225 5231
intro 5232
mp 1474 1881 2322
intro 5234
dne 5235
mp 232 5233 5236
intro 5237
mp 1475 5238 1881
mp 4644 1881 5239
intro 5240
gen 5241
mp 1477 1881 5242
intro 5243
dne 5244
mp 4629 1881 5245
intro 5246
gen 5247
mp 1480 1881 5248
intro 5249
dne 5250
intro 5251
gen 5252
gen 5253
gen 5254
mp 1628 4618 5255
intro 5256
imp 2365 1465
all 5258
all 5259
all 5260
imp 5261 89
imp 2361 5262
imp 5263 89
imp 5264 89
imp 232 5265
imp 5266 89
imp 5267 89
all 5268
imp 5269 89
imp 5270 89
all 5271
imp 5272 89
imp 5273 89
all 5274
imp 5275 89
imp 1484 5276
all 5277
imp 369 1533
imp 5279 89
imp 5280 89
all 5281
imp 5282 89
imp 1539 388
imp 381 5284
imp 5285 89
imp 5283 5286
imp 5287 89
imp 5288 89
imp 1501 5289
imp 5290 89
imp 5291 89
imp 295 5292
imp 5293 89
imp 5294 89
all 5295
imp 5296 89
imp 288 5297
imp 5298 407
imp 5299 89
imp 5300 466
imp 5301 89
imp 5302 89
all 5303
imp 5304 89
imp 5305 89
all 5306
imp 5307 89
imp 270 5308
imp 254 5309
imp 238 5310
all 5311
all 5312
all 5313
imp 5314 89
imp 2398 5315
imp 5316 89
imp 5317 89
imp 232 5318
imp 5319 89
imp 5320 89
all 5321
imp 5322 89
imp 5323 89
all 5324
imp 5325 89
imp 5326 89
all 5327
imp 5328 89
ind 1484
spec 5327 51 1881
spec 492 1 1881
mp 492 5331 5332
intro 5333
mp 5329 5330 5334
imp 1417 89
all 5336
imp 5337 89
imp 1380 89
all 5339
imp 281 3750
imp 799 5341
all 5342
imp 5343 89
imp 1239 5344
imp 5345 89
= 127 0
imp 5347 405
= 64 245
imp 5349 89
imp 1143 5350
imp 5351 89
imp 5352 89
all 5353
imp 5354 89
imp 5347 89
imp 5356 1161
imp 1154 5357
imp 5358 89
imp 5355 5359
imp 5360 89
imp 5361 89
imp 5348 5362
imp 5363 89
imp 5364 89
imp 1108 5365
imp 5366 89
imp 5367 89
all 5368
imp 5369 89
imp 5346 5370
imp 5346 89
imp 5372 191
imp 5373 89
imp 5371 5374
imp 5375 89
imp 5376 89
all 5377
= 245 0
imp 5379 405
= 64 275
imp 5381 89
imp 1228 5382
imp 5383 89
imp 5384 89
all 5385
imp 5386 89
imp 5379 89
imp 5388 1245
imp 1239 5389
imp 5390 89
imp 5387 5391
imp 5392 89
imp 5393 89
imp 5380 5394
imp 5395 89
imp 5396 89
imp 1196 5397
imp 5398 89
imp 5399 89
all 5400
imp 5401 89
imp 1191 5402
imp 5403 1263
imp 5404 89
imp 5405 89
all 5406
imp 5407 89
spec 1269 17 1881
spec 5408 5 5409
= 820 0
imp 5411 294
= 64 296
imp 5413 89
imp 4778 5414
imp 5415 89
imp 5416 89
all 5417
imp 5418 89
imp 5411 89
imp 5420 4793
imp 4787 5421
imp 5422 89
imp 5419 5423
imp 5424 89
imp 5425 89
imp 5412 5426
imp 5427 89
imp 5428 89
imp 4748 5429
imp 5430 89
imp 5431 89
all 5432
imp 5433 89
imp 4742 5434
imp 5435 4811
imp 5436 89
imp 5437 4832
imp 5438 89
imp 5439 89
all 5440
imp 5441 89
imp 5442 89
all 5443
imp 5444 89
imp 5445 89
all 5446
imp 5447 89
imp 1579 89
all 5449
imp 460 89
all 5451
imp 5452 89
spec 1274 17 1881
spec 5453 1 5454
imp 4890 372
imp 5456 89
imp 5457 89
all 5458
imp 5459 89
imp 382 4905
imp 4899 5461
imp 5462 89
imp 5460 5463
imp 5464 89
imp 5465 89
imp 298 5466
imp 5467 89
imp 5468 89
imp 4860 5469
imp 5470 89
imp 5471 89
all 5472
imp 5473 89
imp 4854 5474
imp 5475 4923
imp 5476 89
= 17 1540
imp 5478 89
imp 4939 5479
imp 5480 89
imp 5481 89
imp 5477 5482
imp 5483 89
imp 5484 89
all 5485
imp 5486 89
imp 5487 89
all 5488
imp 5489 89
imp 5490 89
all 5491
imp 5492 89
= 146 1156
imp 5494 89
imp 4827 5495
imp 5496 89
imp 5497 89
imp 5437 5498
imp 5499 89
imp 5500 89
all 5501
imp 5502 89
imp 5503 89
all 5504
imp 5505 89
spec 5491 70 1881
imp 293 1197
imp 1346 1197
imp 5066 338
all 5510
all 5511
imp 5512 5070
imp 5513 89
imp 5514 89
imp 232 5515
imp 5516 89
imp 5517 89
all 5518
imp 5519 89
imp 5520 89
all 5521
imp 5522 89
imp 5523 1349
imp 5524 89
imp 5525 89
all 5526
imp 5527 89
imp 5528 1358
imp 5529 89
imp 5530 89
imp 5509 5531
imp 5532 89
imp 5533 89
imp 5508 5534
imp 5535 89
imp 5536 89
all 5537
imp 5538 89
imp 288 5539
imp 404 294
imp 5541 89
imp 5540 5542
imp 5543 89
= 148 461
imp 5545 89
imp 1143 5546
imp 5547 89
imp 5548 89
imp 5544 5549
imp 5550 89
imp 5551 89
all 5552
imp 5553 89
spec 5504 5 1881
imp 5379 294
imp 1531 5382
imp 5557 89
imp 5558 89
all 5559
imp 5560 89
imp 5388 1545
imp 274 5562
imp 5563 89
imp 5561 5564
imp 5565 89
imp 5566 89
imp 5556 5567
imp 5568 89
imp 5569 89
imp 1499 5570
imp 5571 89
imp 5572 89
all 5573
imp 5574 89
imp 1493 5575
imp 5576 1563
imp 5577 89
= 70 70
imp 5579 89
imp 1579 5580
imp 5581 89
imp 5582 89
imp 5578 5583
imp 5584 89
spec 5552 1 1881
mp 5578 1881 1881
mp 1579 1881 1881
refl 70
law 5589
mp 5579 5588 5590
intro 5591
mp 5582 5587 5592
intro 5593
mp 5585 5586 5594
intro 5595
mp 5554 5555 5596
intro 5597
mp 5506 5507 5598
intro 5599
mp 5493 1881 5600
intro 5601
gen 5602
mp 5450 5455 5603
intro 5604
dne 5605
mp 5448 1881 5606
intro 5607
gen 5608
mp 5378 5410 5609
intro 5610
dne 5611
imp 2542 4538
all 5613
all 5614
all 5615
imp 5616 89
imp 2537 5617
imp 5618 89
imp 5619 89
imp 232 5620
imp 5621 89
imp 5622 89
all 5623
imp 5624 89
imp 5625 89
all 5626
imp 5627 89
imp 5628 89
all 5629
imp 5630 89
spec 5629 1 1881
imp 1963 4538
all 5633
all 5634
all 5635
imp 5636 89
imp 2034 5637
imp 5638 89
imp 5639 89
imp 232 5640
imp 5641 89
imp 5642 89
all 5643
imp 5644 89
imp 5645 89
all 5646
imp 5647 89
imp 5445 5628
imp 5648 5649
imp 270 4989
imp 254 5651
imp 2002 5652
all 5653
all 5654
all 5655
imp 5656 89
imp 2648 5657
imp 5658 89
imp 5659 89
imp 232 5660
imp 5661 89
imp 5662 89
all 5663
imp 5664 89
imp 5665 89
all 5666
imp 5667 89
imp 5477 4942
imp 5669 89
imp 5670 89
all 5671
imp 5672 89
imp 5673 89
all 5674
imp 5675 89
imp 2741 5652
all 5677
all 5678
all 5679
imp 5680 89
imp 2736 5681
imp 5682 89
imp 5683 89
imp 232 5684
imp 5685 89
imp 5686 89
all 5687
imp 5688 89
imp 5689 89
all 5690
imp 5691 89
imp 5676 5692
imp 5668 5693
all 5694
= 3051 0
imp 5696 294
= 64 3376
imp 5698 89
imp 369 5699
imp 5700 89
imp 5701 89
all 5702
imp 5703 89
imp 5696 89
imp 5705 388
imp 381 5706
imp 5707 89
imp 5704 5708
imp 5709 89
imp 5710 89
imp 5697 5711
imp 5712 89
imp 5713 89
imp 295 5714
imp 5715 89
imp 5716 89
all 5717
imp 5718 89
imp 288 5719
imp 5720 407
imp 5721 89
imp 5722 466
imp 5723 89
imp 5724 89
all 5725
imp 5726 89
imp 5727 89
all 5728
imp 5729 89
imp 270 5730
imp 254 5731
imp 1291 5732
all 5733
all 5734
all 5735
imp 5736 89
imp 1287 5737
imp 5738 89
imp 5739 89
imp 232 5740
imp 5741 89
imp 5742 89
all 5743
imp 5744 89
imp 5745 89
all 5746
imp 5747 89
imp 1401 5732
all 5749
all 5750
all 5751
imp 5752 89
imp 1396 5753
imp 5754 89
imp 5755 89
imp 232 5756
imp 5757 89
imp 5758 89
all 5759
imp 5760 89
imp 5761 89
all 5762
imp 5763 89
imp 5308 5764
imp 5748 5765
all 5766
all 5767
spec 1422 112 1881
spec 5768 17 5769
spec 5695 5 5770
spec 5650 1 5771
mp 1345 5772 1881
mp 1380 5773 1881
mp 1417 5632 5774
intro 5775
mp 5631 1881 5776
intro 5777
gen 5778
mp 5340 5612 5779
intro 5780
dne 5781
mp 5338 1881 5782
intro 5783
gen 5784
mp 1483 1881 5785
intro 5786
dne 5787
intro 5788
gen 5789
mp 5278 5335 5790
gen 5791
mp 1486 5257 5792
intro 5793
imp 2866 5617
imp 5795 89
imp 5796 89
imp 232 5797
imp 5798 89
imp 5799 89
all 5800
imp 5801 89
imp 5802 89
all 5803
imp 5804 89
imp 2889 5681
imp 5806 89
imp 5807 89
imp 232 5808
imp 5809 89
imp 5810 89
all 5811
imp 5812 89
imp 5813 89
all 5814
imp 5815 89
imp 3006 5732
all 5817
all 5818
all 5819
imp 5820 89
imp 3001 5821
imp 5822 89
imp 5823 89
imp 232 5824
imp 5825 89
imp 5826 89
all 5827
imp 5828 89
imp 5829 89
all 5830
imp 5831 89
= 3376 0
imp 5833 294
v n16
= 64 5835
imp 5836 89
imp 369 5837
imp 5838 89
imp 5839 89
all 5840
imp 5841 89
imp 5833 89
imp 5843 388
imp 381 5844
imp 5845 89
imp 5842 5846
imp 5847 89
imp 5848 89
imp 5834 5849
imp 5850 89
imp 5851 89
imp 295 5852
imp 5853 89
imp 5854 89
all 5855
imp 5856 89
imp 288 5857
imp 5858 407
imp 5859 89
imp 5860 466
imp 5861 89
imp 5862 89
all 5863
imp 5864 89
imp 5865 89
all 5866
imp 5867 89
imp 270 5868
imp 254 5869
imp 3044 5870
all 5871
all 5872
all 5873
imp 5874 89
imp 3039 5875
imp 5876 89
imp 5877 89
imp 232 5878
imp 5879 89
imp 5880 89
all 5881
imp 5882 89
imp 5883 89
all 5884
imp 5885 89
imp 2074 5730
imp 2067 5887
imp 3006 5888
all 5889
all 5890
all 5891
imp 5892 89
imp 3099 5893
imp 5894 89
imp 5895 89
imp 2053 5896
imp 5897 89
imp 5898 89
all 5899
imp 5900 89
spec 5884 5 1881
spec 5899 1 1881
imp 4778 5699
imp 5904 89
imp 5905 89
all 5906
imp 5907 89
imp 5705 4793
imp 4787 5909
imp 5910 89
imp 5908 5911
imp 5912 89
imp 5913 89
imp 5697 5914
imp 5915 89
imp 5916 89
imp 4748 5917
imp 5918 89
imp 5919 89
all 5920
imp 5921 89
imp 4742 5922
imp 5923 4811
imp 5924 89
imp 5925 4832
imp 5926 89
imp 5927 89
all 5928
imp 5929 89
imp 5930 89
all 5931
imp 5932 89
imp 3244 5933
imp 3229 5934
imp 3214 5935
imp 4890 5837
imp 5937 89
imp 5938 89
all 5939
imp 5940 89
imp 5843 4905
imp 4899 5942
imp 5943 89
imp 5941 5944
imp 5945 89
imp 5946 89
imp 5834 5947
imp 5948 89
imp 5949 89
imp 4860 5950
imp 5951 89
imp 5952 89
all 5953
imp 5954 89
imp 4854 5955
imp 5956 4923
imp 5957 89
imp 5958 4942
imp 5959 89
imp 5960 89
all 5961
imp 5962 89
imp 5963 89
all 5964
imp 5965 89
imp 3306 5966
imp 3291 5967
imp 3276 5968
all 5969
= 5835 0
imp 5971 294
v n17
= 64 5973
imp 5974 89
imp 369 5975
imp 5976 89
imp 5977 89
all 5978
imp 5979 89
imp 5971 89
imp 5981 388
imp 381 5982
imp 5983 89
imp 5980 5984
imp 5985 89
imp 5986 89
imp 5972 5987
imp 5988 89
imp 5989 89
imp 295 5990
imp 5991 89
imp 5992 89
all 5993
imp 5994 89
imp 288 5995
imp 5996 407
imp 5997 89
imp 5998 466
imp 5999 89
imp 6000 89
all 6001
imp 6002 89
imp 6003 89
all 6004
imp 6005 89
imp 3369 6006
imp 3354 6007
imp 3339 6008
all 6009
all 6010
spec 6011 17 1881
spec 5970 5 6012
spec 5936 1 6013
mp 2002 6014 1881
mp 3210 6015 3656
mp 3195 6016 3683
intro 6017
mp 2002 6018 3705
mp 4989 1881 6019
intro 6020
imp 1107 294
imp 302 429
all 6023
all 6024
imp 6025 358
imp 6026 89
imp 6027 89
imp 232 6028
imp 6029 89
imp 6030 89
all 6031
imp 6032 89
imp 6033 89
all 6034
imp 6035 89
imp 6036 5699
imp 6037 89
imp 6038 89
all 6039
imp 6040 89
imp 5705 1161
imp 1154 6042
imp 6043 89
imp 6041 6044
imp 6045 89
imp 6046 89
imp 5697 6047
imp 6048 89
imp 6049 89
imp 6022 6050
imp 6051 89
imp 6052 89
all 6053
imp 6054 89
imp 5346 6055
imp 5372 405
imp 6057 89
imp 6056 6058
imp 6059 89
= 112 1156
imp 6061 89
imp 1061 6062
imp 6063 89
imp 6064 89
imp 6060 6065
imp 6066 89
imp 6067 89
all 6068
imp 6069 89
imp 6070 89
all 6071
imp 6072 89
= 217 2767
imp 6074 89
all 6075
imp 6076 89
= 59 3051
imp 6078 89
all 6079
imp 6080 89
= 1 2767
imp 281 6082
imp 6081 6083
all 6084
imp 6085 89
imp 6077 6086
imp 6087 89
+ 3051 1
= 6089 51
imp 6090 89
all 6091
imp 6092 89
imp 6093 294
v n19
* 5 6095
s 6096
+ 6097 1
= 6098 324
imp 6099 89
all 6100
imp 6101 89
+ 329 6096
= 127 6103
imp 6104 89
all 6105
imp 6106 89
imp 6107 89
imp 6102 6108
imp 6109 89
imp 317 6110
imp 302 6111
all 6112
all 6113
imp 6114 358
imp 6115 89
imp 6116 89
imp 232 6117
imp 6118 89
imp 6119 89
all 6120
imp 6121 89
imp 6122 89
all 6123
imp 6124 89
imp 6125 5699
imp 6126 89
imp 6127 89
all 6128
imp 6129 89
= 217 3051
imp 6131 89
all 6132
imp 6133 89
* 3051 1
= 6135 5
imp 6136 89
all 6137
imp 6138 89
imp 6139 89
imp 5705 6140
imp 6134 6141
imp 6142 89
imp 6130 6143
imp 6144 89
imp 6145 89
imp 5697 6146
imp 6147 89
imp 6148 89
imp 6094 6149
imp 6150 89
imp 6151 89
all 6152
imp 6153 89
imp 6088 6154
imp 6088 89
imp 6156 405
imp 6157 89
imp 6155 6158
imp 6159 89
* 5 5973
s 6161
+ 6162 1
= 6163 324
imp 6164 89
all 6165
imp 6166 89
+ 329 6161
= 127 6168
imp 6169 89
all 6170
imp 6171 89
imp 6172 89
imp 6167 6173
imp 6174 89
imp 317 6175
imp 413 6176
all 6177
all 6178
imp 6179 449
imp 6180 89
imp 6181 89
imp 232 6182
imp 6183 89
imp 6184 89
all 6185
imp 6186 89
imp 6187 89
all 6188
imp 6189 89
imp 6190 4829
imp 6191 89
imp 6192 89
imp 6160 6193
imp 6194 89
imp 6195 89
all 6196
imp 6197 89
imp 6198 89
all 6199
imp 6200 89
= 1428 70
imp 6202 89
imp 6190 6203
imp 6204 89
imp 6205 89
imp 6160 6206
imp 6207 89
imp 6208 89
all 6209
imp 6210 89
imp 6211 89
all 6212
imp 6213 89
subst 6214 296 5 4064 1881
subst 6201 820 1 3933 6215
subst 6073 370 17 3753 6216
intro 6217
mp 3723 6218 4084
mp 4989 1881 6219
intro 6220
mp 3180 6021 6221
intro 6222
dne 6223
intro 6224
intro 6225
intro 6226
gen 6227
gen 6228
gen 6229
mp 5680 3178 6230
intro 6231
mp 5807 3177 6232
intro 6233
mp 5810 5903 6234
intro 6235
mp 5901 5902 6236
intro 6237
intro 6238
mp 2921 6239 4111
intro 6240
mp 2889 6241 4118
intro 6242
mp 2924 6243 1881
mp 5886 1881 6244
intro 6245
gen 6246
mp 2926 1881 6247
intro 6248
dne 6249
mp 5832 1881 6250
intro 6251
gen 6252
mp 2929 2988 6253
intro 6254
dne 6255
intro 6256
mp 1333 1881 1881
intro 6258
intro 6259
mp 1335 1881 6260
intro 6261
dne 6262
mp 1333 6257 6263
intro 6264
mp 1335 1881 4145
intro 6266
dne 6267
mp 1287 6265 6268
intro 6269
mp 1336 1881 1881
intro 6271
intro 6272
mp 1338 1881 6273
intro 6274
dne 6275
mp 1336 6270 6276
intro 6277
mp 1338 1881 2322
intro 6279
dne 6280
mp 232 6278 6281
intro 6282
mp 1339 6283 1881
mp 5816 1881 6284
intro 6285
gen 6286
mp 1341 1881 6287
intro 6288
dne 6289
mp 5805 1881 6290
intro 6291
gen 6292
mp 1344 1881 6293
intro 6294
dne 6295
intro 6296
intro 6297
gen 6298
gen 6299
gen 6300
gen 6301
mp 1423 5794 6302
intro 6303
imp 2361 89
imp 1068 6305
imp 6306 89
imp 6307 89
imp 232 6308
imp 6309 89
imp 6310 89
all 6311
imp 6312 89
imp 6313 89
all 6314
imp 6315 89
imp 6316 89
all 6317
imp 6318 89
imp 1273 6319
all 6320
* 5 275
s 6322
+ 6323 1
= 6324 324
imp 6325 89
all 6326
imp 6327 89
+ 329 6322
= 127 6329
imp 6330 89
all 6331
imp 6332 89
imp 6333 89
imp 6328 6334
imp 6335 89
imp 317 6336
imp 500 6337
all 6338
all 6339
imp 2398 89
imp 6340 6341
imp 6342 89
imp 6343 89
imp 232 6344
imp 6345 89
imp 6346 89
all 6347
imp 6348 89
imp 6349 89
all 6350
imp 6351 89
imp 6352 89
all 6353
imp 6354 89
ind 1273
spec 6353 51 1881
spec 531 1 1881
mp 531 6357 6358
intro 6359
mp 6355 6356 6360
= 169 1983
imp 6362 89
all 6363
imp 6364 89
imp 6365 1214
all 6366
all 6367
imp 1396 89
imp 6368 6369
imp 6370 89
imp 6371 89
imp 232 6372
imp 6373 89
imp 6374 89
all 6375
imp 6376 89
imp 6377 89
all 6378
imp 6379 89
imp 6380 89
all 6381
imp 6382 89
* 1 17
spec 6381 6384 1881
* 112 275
s 6386
+ 6387 1
= 6388 1383
imp 6389 89
all 6390
imp 6391 89
+ 1388 6386
= 17 6393
imp 6394 89
all 6395
imp 6396 89
imp 6397 89
imp 6392 6398
imp 6399 89
imp 6400 89
imp 6368 6401
imp 6402 89
imp 6403 89
imp 232 6404
imp 6405 89
imp 6406 89
all 6407
imp 6408 89
imp 6409 89
all 6410
imp 6411 89
imp 1228 6412
imp 1065 429
all 6414
all 6415
* 112 820
s 6417
+ 6418 1
= 6419 1074
imp 6420 89
all 6421
imp 6422 89
+ 1079 6417
= 17 6424
imp 6425 89
all 6426
imp 6427 89
imp 6428 89
imp 6423 6429
imp 6430 89
imp 6431 89
imp 6416 6432
imp 6433 89
imp 6434 89
imp 232 6435
imp 6436 89
imp 6437 89
all 6438
imp 6439 89
imp 6440 89
all 6441
imp 6442 89
imp 460 6443
all 6444
spec 1102 17 1881
spec 6445 5 6446
spec 6413 1 6447
mp 1061 6448 1881
mp 1099 6385 6449
intro 6450
mp 6383 1881 6451
intro 6452
gen 6453
mp 1272 1881 6454
intro 6455
dne 6456
intro 6457
gen 6458
mp 6321 6361 6459
gen 6460
mp 1275 6304 6461
intro 6462
= 25 51
imp 6464 89
all 6465
imp 6466 89
= 0 0
imp 6467 6468
imp 294 6468
imp 500 1047
all 6471
all 6472
imp 6473 6341
imp 6474 89
imp 6475 89
imp 232 6476
imp 6477 89
imp 6478 89
all 6479
imp 6480 89
imp 6481 89
all 6482
imp 6483 89
imp 6484 1145
imp 6485 89
imp 6486 89
all 6487
imp 6488 89
= 70 5
imp 6490 89
all 6491
imp 6492 89
imp 6493 89
imp 1155 6494
imp 1184 6495
imp 6496 89
imp 6489 6497
imp 6498 89
imp 6499 89
imp 6470 6500
imp 6501 89
imp 6502 89
imp 6469 6503
imp 6504 89
imp 6505 89
all 6506
imp 6507 89
imp 2103 6508
imp 2106 6468
imp 6510 89
imp 6509 6511
imp 6512 89
spec 1266 0 1881
mp 2103 1881 1881
intro 6515
dne 6516
intro 6517
mp 6509 1881 6518
refl 0
law 6520
intro 6521
mp 6510 6519 6522
intro 6523
mp 6513 6514 6524
intro 6525
mp 1268 1881 6526
intro 6527
imp 1259 89
all 6529
spec 1179 1 1881
spec 1178 5 6531
imp 5378 89
spec 5377 1 1881
intro 1881
mp 1260 1881 6535
mp 1191 1881 1881
intro 6537
dne 6538
intro 6539
mp 1262 6536 6540
intro 6541
mp 1265 6534 6542
intro 6543
mp 6533 1881 6544
intro 6545
gen 6546
mp 6530 6532 6547
intro 6548
dne 6549
mp 1268 1881 6550
intro 6551
mp 2106 6528 6552
intro 6553
dne 6554
gen 6555
gen 6556
mp 1270 6463 6557
intro 6558
imp 1498 405
imp 5116 1145
imp 6561 89
imp 6562 89
all 6563
imp 6564 89
imp 1155 1545
imp 274 6566
imp 6567 89
imp 6565 6568
imp 6569 89
imp 6570 89
imp 1109 6571
imp 6572 89
imp 6573 89
imp 6560 6574
imp 6575 89
imp 6576 89
all 6577
imp 6578 89
imp 6579 89
all 6580
imp 6581 89
spec 1179 5 1881
spec 6582 1 6583
imp 5116 1230
imp 6585 89
imp 6586 89
all 6587
imp 6588 89
imp 1240 1545
imp 274 6590
imp 6591 89
imp 6589 6592
imp 6593 89
imp 6594 89
imp 1198 6595
imp 6596 89
imp 6597 89
imp 6560 6598
imp 6599 89
imp 6600 89
all 6601
imp 6602 89
imp 6603 89
all 6604
imp 6605 89
imp 293 405
imp 1113 338
all 6608
all 6609
imp 6610 1132
imp 6611 89
imp 6612 89
imp 232 6613
imp 6614 89
imp 6615 89
all 6616
imp 6617 89
imp 6618 89
all 6619
imp 6620 89
imp 6621 5350
imp 6622 89
imp 6623 89
all 6624
imp 6625 89
imp 5356 388
imp 381 6627
imp 6628 89
imp 6626 6629
imp 6630 89
imp 6631 89
imp 5348 6632
imp 6633 89
imp 6634 89
imp 6607 6635
imp 6636 89
imp 6637 89
all 6638
imp 6639 89
imp 6640 89
all 6641
imp 6642 89
imp 1197 294
imp 1531 1230
imp 6645 89
imp 6646 89
all 6647
imp 6648 89
imp 6649 6592
imp 6650 89
imp 6651 89
imp 6644 6652
imp 6653 89
imp 6654 89
imp 1499 6655
imp 6656 89
imp 6657 89
all 6658
imp 6659 89
spec 6641 5 1881
spec 6658 1 1881
mp 1172 6662 1881
intro 6663
mp 6660 6661 6664
intro 6665
mp 6643 1881 6666
intro 6667
gen 6668
mp 1174 1881 6669
intro 6670
dne 6671
mp 6606 1881 6672
intro 6673
gen 6674
mp 1177 6584 6675
intro 6676
dne 6677
gen 6678
gen 6679
mp 1180 6559 6680
intro 6681
imp 559 6582
all 6683
all 6684
= 7 6
imp 6686 89
all 6687
imp 6688 89
= 7 168
imp 6690 89
all 6691
imp 6692 89
imp 6693 6582
imp 6621 1145
imp 6695 89
imp 6696 89
all 6697
imp 6698 89
imp 1155 388
imp 381 6700
imp 6701 89
imp 6699 6702
imp 6703 89
imp 6704 89
imp 1109 6705
imp 6706 89
imp 6707 89
imp 6607 6708
imp 6709 89
imp 6710 89
all 6711
imp 6712 89
imp 6713 89
all 6714
imp 6715 89
imp 559 6716
all 6717
spec 6718 193 1881
spec 6694 1 6719
spec 92 193 1881
mp 6689 6720 6721
gen 6722
intro 6723
all 6694
imp 6684 6725
all 6726
= 7 0
imp 6728 89
all 6729
imp 6730 89
imp 6731 1178
all 6732
ind 6684
spec 181 1 1881
imp 97 186
imp 500 6736
= 234 17
imp 6738 89
all 6739
imp 6740 89
= 234 5
imp 6742 89
all 6743
imp 6744 89
imp 108 6745
imp 6741 6746
all 6747
spec 125 193 1881
spec 6748 0 6749
spec 6737 1 6750
mp 6731 6751 1881
spec 97 1 1881
mp 97 6752 6753
mp 180 6735 6754
intro 6755
dne 6756
intro 6757
gen 6758
mp 6733 6734 6759
imp 1195 89
imp 1107 6468
imp 405 6468
imp 500 429
all 6764
all 6765
imp 6766 6341
imp 6767 89
imp 6768 89
imp 232 6769
imp 6770 89
imp 6771 89
all 6772
imp 6773 89
imp 6774 89
all 6775
imp 6776 89
= 64 17
imp 6778 89
imp 6777 6779
imp 6780 89
imp 6781 89
all 6782
imp 6783 89
imp 405 89
imp 6785 1161
imp 1154 6786
imp 6787 89
imp 6784 6788
imp 6789 89
imp 6790 89
imp 6763 6791
imp 6792 89
imp 6793 89
imp 6762 6794
imp 6795 89
imp 6796 89
all 6797
imp 6798 89
spec 6580 0 1881
imp 1195 6468
imp 191 6468
imp 500 1214
all 6803
all 6804
imp 6805 6341
imp 6806 89
imp 6807 89
imp 232 6808
imp 6809 89
imp 6810 89
all 6811
imp 6812 89
imp 6813 89
all 6814
imp 6815 89
= 64 5
imp 6817 89
imp 6816 6818
imp 6819 89
imp 6820 89
all 6821
imp 6822 89
imp 192 1245
imp 1239 6824
imp 6825 89
imp 6823 6826
imp 6827 89
imp 6828 89
imp 6802 6829
imp 6830 89
imp 6831 89
imp 6801 6832
imp 6833 89
spec 6797 1 1881
mp 6801 1881 6522
mp 6802 1881 6522
imp 6473 520
imp 6838 89
imp 6839 89
imp 232 6840
imp 6841 89
imp 6842 89
all 6843
imp 6844 89
imp 6845 89
all 6846
imp 6847 89
imp 56 89
imp 6848 6849
imp 6850 89
spec 6821 51 1881
spec 531 17 1881
mp 6848 1881 6853
spec 56 1 1881
mp 56 6854 6855
intro 6856
mp 6851 6852 6857
intro 6858
mp 6823 1881 6859
intro 6535
mp 6825 6860 6861
intro 6862
mp 6828 6837 6863
intro 6864
mp 6831 6836 6865
intro 6866
mp 6834 6835 6867
intro 6868
mp 6799 6800 6869
intro 6870
mp 6582 1881 6871
intro 6872
imp 6621 1230
imp 6874 89
imp 6875 89
all 6876
imp 6877 89
imp 1240 388
imp 381 6879
imp 6880 89
imp 6878 6881
imp 6882 89
imp 6883 89
imp 1198 6884
imp 6885 89
imp 6886 89
imp 6607 6887
imp 6888 89
imp 6889 89
all 6890
imp 6891 89
imp 6892 89
all 6893
imp 6894 89
imp 4747 405
imp 1113 4764
all 6897
all 6898
imp 6899 1132
imp 6900 89
imp 6901 89
imp 232 6902
imp 6903 89
imp 6904 89
all 6905
imp 6906 89
imp 6907 89
all 6908
imp 6909 89
imp 6910 1145
imp 6911 89
imp 6912 89
all 6913
imp 6914 89
imp 1155 4793
imp 4787 6916
imp 6917 89
imp 6915 6918
imp 6919 89
imp 6920 89
imp 1109 6921
imp 6922 89
imp 6923 89
imp 6896 6924
imp 6925 89
imp 6926 89
all 6927
imp 6928 89
imp 6929 89
all 6930
imp 6931 89
imp 740 6932
spec 6933 1 1881
+ 219 1
= 6935 17
imp 6936 89
all 6937
imp 6938 89
= 7 219
imp 6940 89
all 6941
imp 6942 89
= 169 3156
imp 6944 89
all 6945
imp 6946 89
+ 3156 1
= 6948 5
imp 6949 89
all 6950
imp 6951 89
imp 6952 186
imp 6947 6953
s 55
spec 6748 6955 6749
spec 6954 5 6956
= 193 6955
= 6 1
imp 6959 186
spec 110 193 1881
spec 6960 6955 6961
= 1 219
= 219 1
spec 15 1 1881
spec 14 51 6965
+ 5 51
= 1 6967
= 6967 1
s 4341
+ 5 0
s 6971
= 6972 193
add0 1
law 6974
refl 6970
law 6976
subst 6973 4341 1 6975 6977
addS 1 0
law 6979
subst 6969 6970 193 6978 6980
refl 4359
law 6982
subst 6968 4359 193 6981 6983
= 219 193
refl 6955
law 6986
subst 6985 55 1 6855 6987
subst 6964 193 4359 6984 6988
subst 6964 4359 538 6966 6989
subst 6963 6955 538 6990 6987
subst 6959 4359 538 6966 6984
subst 6959 538 6955 6991 6992
mp 6958 6962 6993
mp 6943 6957 6994
+ 4705 1
= 6996 17
imp 6997 89
all 6998
imp 6999 89
= 6935 4705
imp 7001 89
all 7002
imp 7003 89
* 245 17
= 6948 7005
imp 7006 89
all 7007
imp 7008 89
+ 7005 1
= 7010 5
imp 7011 89
all 7012
imp 7013 89
imp 7014 6952
imp 7009 7015
+ 3118 1
= 7017 17
imp 7018 89
all 7019
imp 7020 89
= 7017 5
imp 7022 89
all 7023
imp 7024 89
imp 108 7025
imp 7021 7026
all 7027
spec 125 6955 1881
spec 7028 461 7029
spec 7016 5 7030
= 6948 5001
imp 7032 89
all 7033
imp 7034 89
imp 108 7035
imp 542 7036
imp 274 7037
= 6948 5031
imp 7039 89
all 7040
imp 7041 89
imp 108 7042
imp 542 7043
imp 381 7044
all 7045
= 6948 148
imp 7047 89
all 7048
imp 7049 89
imp 108 7050
imp 542 7051
imp 1239 7052
all 7053
all 7054
spec 554 51 1881
spec 7055 112 7056
spec 7046 1 7057
spec 7038 1 7058
imp 1107 89
= 1494 5
imp 7061 89
all 7062
imp 7063 89
imp 7064 89
= 7 245
imp 7066 89
all 7067
imp 7068 89
imp 7065 7069
spec 561 112 1881
spec 7070 51 7071
mp 7060 7072 1881
mp 1154 7059 7073
= 0 1
imp 7075 89
imp 7076 571
imp 97 7077
spec 210 0 1881
spec 7078 1 7079
mp 97 7080 6753
= 17 1
= 1156 0
subst 1659 1 0 1881 2493
mul0 112
law 7085
subst 7083 0 1 7084 7086
= 1 4705
refl 461
law 7089
subst 7088 461 5 1881 7090
subst 7082 461 0 7087 7091
mp 405 1881 7092
intro 7093
subst 191 0 1 1881 6521
mp 191 7094 7095
intro 7096
mp 7076 7081 7097
mp 571 7074 7098
spec 92 1 1881
mp 92 7099 7100
mp 7004 7031 7101
= 4705 1
imp 7103 7014
spec 110 461 1881
spec 7104 5 7105
mp 1241 7106 1881
mp 7000 7102 7107
mp 6939 6995 7108
mp 559 6934 7109
imp 6910 5350
imp 7111 89
imp 7112 89
all 7113
imp 7114 89
imp 5356 4793
imp 4787 7116
imp 7117 89
imp 7115 7118
imp 7119 89
imp 7120 89
imp 5348 7121
imp 7122 89
imp 7123 89
imp 6896 7124
imp 7125 89
imp 7126 89
all 7127
imp 7128 89
imp 7129 89
all 7130
imp 7131 89
imp 4859 405
imp 1113 4876
all 7134
all 7135
imp 7136 1132
imp 7137 89
imp 7138 89
imp 232 7139
imp 7140 89
imp 7141 89
all 7142
imp 7143 89
imp 7144 89
all 7145
imp 7146 89
imp 7147 5382
imp 7148 89
imp 7149 89
all 7150
imp 7151 89
imp 5388 4905
imp 4899 7153
imp 7154 89
imp 7152 7155
imp 7156 89
imp 7157 89
imp 5380 7158
imp 7159 89
imp 7160 89
imp 7133 7161
imp 7162 89
imp 7163 89
all 7164
imp 7165 89
imp 7166 89
all 7167
imp 7168 89
+ 370 1
= 7170 51
imp 7171 89
all 7172
imp 7173 89
imp 7174 405
imp 1346 405
* 5 3051
s 7177
+ 7178 1
= 7179 324
imp 7180 89
all 7181
imp 7182 89
+ 329 7177
= 127 7184
imp 7185 89
all 7186
imp 7187 89
imp 7188 89
imp 7183 7189
imp 7190 89
imp 317 7191
imp 1113 7192
all 7193
all 7194
imp 7195 1132
imp 7196 89
imp 7197 89
imp 232 7198
imp 7199 89
imp 7200 89
all 7201
imp 7202 89
imp 7203 89
all 7204
imp 7205 89
imp 7206 1349
imp 7207 89
imp 7208 89
all 7209
imp 7210 89
= 217 370
imp 7212 89
all 7213
imp 7214 89
* 370 1
= 7216 5
imp 7217 89
all 7218
imp 7219 89
imp 7220 89
imp 1355 7221
imp 7215 7222
imp 7223 89
imp 7211 7224
imp 7225 89
imp 7226 89
imp 7176 7227
imp 7228 89
imp 7229 89
imp 7175 7230
imp 7231 89
imp 7232 89
all 7233
imp 7234 89
imp 7235 89
all 7236
imp 7237 89
= 233 0
imp 4859 7239
imp 5379 7239
imp 2904 4876
all 7242
all 7243
imp 2736 89
imp 7244 7245
imp 7246 89
imp 7247 89
imp 232 7248
imp 7249 89
imp 7250 89
all 7251
imp 7252 89
imp 7253 89
all 7254
imp 7255 89
imp 7256 5382
imp 7257 89
imp 7258 89
all 7259
imp 7260 89
imp 7261 7155
imp 7262 89
imp 7263 89
imp 7241 7264
imp 7265 89
imp 7266 89
imp 7240 7267
imp 7268 89
imp 7269 89
all 7270
imp 7271 89
spec 7236 168 1881
= 168 0
imp 4747 7274
imp 5347 7274
= 169 1397
imp 7277 89
all 7278
imp 7279 89
imp 7280 4764
all 7281
all 7282
imp 2537 89
imp 7283 7284
imp 7285 89
imp 7286 89
imp 232 7287
imp 7288 89
imp 7289 89
all 7290
imp 7291 89
imp 7292 89
all 7293
imp 7294 89
= 6384 245
imp 7296 89
imp 7295 7297
imp 7298 89
imp 7299 89
all 7300
imp 7301 89
= 4788 17
imp 7303 89
all 7304
imp 7305 89
imp 7306 89
imp 5356 7307
imp 4787 7308
imp 7309 89
imp 7302 7310
imp 7311 89
imp 7312 89
imp 7276 7313
imp 7314 89
imp 7315 89
imp 7275 7316
imp 7317 89
spec 7270 5 1881
mp 4747 1881 1881
intro 7320
dne 7321
intro 7322
mp 7275 1881 7323
mp 5347 1881 1881
intro 7325
dne 7326
intro 7327
mp 7276 1881 7328
imp 6365 338
all 7330
all 7331
* 112 370
s 7333
+ 7334 1
= 7335 1383
imp 7336 89
all 7337
imp 7338 89
+ 1388 7333
= 17 7340
imp 7341 89
all 7342
imp 7343 89
imp 7344 89
imp 7339 7345
imp 7346 89
imp 7347 89
imp 7332 7348
imp 7349 89
imp 7350 89
imp 232 7351
imp 7352 89
imp 7353 89
all 7354
imp 7355 89
imp 7356 89
all 7357
imp 7358 89
* 1 275
* 7360 5
= 7361 127
imp 7362 89
imp 7359 7363
imp 7364 89
spec 7300 7360 1881
* 112 1428
s 7367
+ 7368 1
= 7369 2524
imp 7370 89
all 7371
imp 7372 89
+ 2529 7367
= 17 7374
imp 7375 89
all 7376
imp 7377 89
imp 7378 89
imp 7373 7379
imp 7380 89
imp 7381 89
imp 7283 7382
imp 7383 89
imp 7384 89
imp 232 7385
imp 7386 89
imp 7387 89
all 7388
imp 7389 89
imp 7390 89
all 7391
imp 7392 89
imp 4778 7393
imp 413 4876
all 7395
all 7396
imp 7397 449
imp 7398 89
imp 7399 89
imp 232 7400
imp 7401 89
imp 7402 89
all 7403
imp 7404 89
imp 7405 89
all 7406
imp 7407 89
imp 1065 4876
all 7409
all 7410
* 112 318
s 7412
+ 7413 1
= 7414 1074
imp 7415 89
all 7416
imp 7417 89
+ 1079 7412
= 17 7419
imp 7420 89
all 7421
imp 7422 89
imp 7423 89
imp 7418 7424
imp 7425 89
imp 7426 89
imp 7411 7427
imp 7428 89
imp 7429 89
imp 232 7430
imp 7431 89
imp 7432 89
all 7433
imp 7434 89
imp 7435 89
all 7436
imp 7437 89
imp 7408 7438
all 7439
spec 1102 275 1881
spec 7440 17 7441
spec 7394 1 7442
mp 6621 7443 1881
mp 7359 1881 7444
* 1032 17
= 7446 1
* 275 64
* 5 17
* 820 7449
= 7450 1
* 275 112
= 7450 4788
refl 7448
law 7454
subst 7453 64 112 1881 7455
subst 7451 7452 127 1881 7456
* 1 6322
= 1 7450
* 1 5031
* 820 17
* 5 7461
= 7462 59
* 1 820
= 4788 7464
spec 66 275 1881
spec 7465 5 7466
refl 7460
law 7468
subst 7463 5031 6322 7467 7469
* 1032 1
* 5 4788
= 7471 7472
spec 86 1 1881
spec 85 275 7474
spec 7473 5 7475
* 383 5
* 820 5
* 7478 17
= 7479 6384
spec 7465 1 7466
refl 7477
law 7482
subst 7480 383 7360 7481 7483
= 1 7479
* 7478 1
* 820 59
= 7486 7487
* 296 5
* 7489 1
* 296 59
= 7490 7491
all 7492
spec 86 275 1881
spec 7493 1 7494
spec 7488 5 7495
subst 7485 7477 7448 7496 7483
subst 7451 7477 7361 7484 7497
subst 7451 7361 7460 7476 7498
subst 7451 7460 7458 7470 7499
subst 7459 7448 7458 7500 7455
subst 7447 7460 7458 7470 7476
subst 7447 7458 7448 7501 7502
subst 7447 7448 127 7457 7503
mp 7362 7445 7504
intro 7505
mp 7365 7366 7506
intro 7507
mp 7302 1881 7508
mp 4787 1881 1881
= 245 1
= 4788 0
refl 112
law 7513
subst 1487 112 0 1881 7514
mul0 275
law 7516
subst 7512 0 112 7515 7517
* 820 127
= 1 7519
refl 7452
law 7521
subst 7520 7452 127 1881 7522
subst 7511 7452 0 7518 7523
mp 5347 1881 7524
intro 7525
mp 1240 7510 7526
intro 7527
intro 7528
mp 7309 7509 7529
intro 7530
mp 7312 7329 7531
intro 7532
mp 7315 7324 7533
intro 7534
mp 7318 7319 7535
intro 7536
mp 7272 7273 7537
intro 7538
intro 7539
mp 1144 1881 1881
intro 7541
intro 7542
mp 6695 1881 7543
intro 7544
dne 7545
mp 1144 7540 7546
intro 7547
mp 6621 1881 1881
intro 7549
intro 7550
mp 6695 1881 7551
intro 7552
dne 7553
mp 6621 7548 7554
intro 7555
mp 6696 7556 1881
mp 7238 1881 7557
intro 7558
gen 7559
mp 6698 1881 7560
intro 7561
dne 7562
intro 7563
mp 6701 1881 1881
intro 7565
intro 7566
mp 6703 1881 7567
intro 7568
dne 7569
mp 6701 7564 7570
intro 7571
mp 6699 1881 1881
intro 7573
intro 7574
mp 6703 1881 7575
intro 7576
dne 7577
mp 6699 7572 7578
intro 7579
mp 6704 1881 1881
intro 7581
intro 7582
mp 6706 1881 7583
intro 7584
dne 7585
mp 6704 7580 7586
intro 7587
mp 1109 1881 1881
intro 7589
intro 7590
mp 6706 1881 7591
intro 7592
dne 7593
mp 1109 7588 7594
intro 7595
mp 6707 1881 1881
intro 7597
intro 7598
mp 6709 1881 7599
intro 7600
dne 7601
mp 6707 7596 7602
intro 7603
mp 6607 1881 1881
intro 7605
intro 7606
mp 6709 1881 7607
intro 7608
dne 7609
mp 6607 7604 7610
intro 7611
mp 6710 7612 1881
mp 7169 1881 7613
intro 7614
gen 7615
mp 6712 1881 7616
intro 7617
dne 7618
mp 7132 1881 7619
intro 7620
gen 7621
mp 6715 7110 7622
intro 7623
dne 7624
mp 6895 1881 7625
intro 7626
gen 7627
mp 1243 1881 7628
intro 7629
dne 7630
mp 6582 1881 7631
intro 7632
mp 1245 6873 7633
intro 7634
dne 7635
mp 6582 1881 7636
intro 7637
mp 191 1881 1881
intro 7639
dne 7640
intro 7641
intro 7642
mp 6825 6860 7643
intro 7644
mp 6828 6837 7645
intro 7646
mp 6831 6836 7647
intro 7648
mp 6834 6835 7649
intro 7650
mp 6799 6800 7651
intro 7652
mp 6582 1881 7653
intro 7654
mp 192 7638 7655
intro 7656
dne 7657
mp 6582 1881 7658
intro 7659
= 217 51
imp 7661 89
all 7662
imp 7663 89
spec 181 51 1881
imp 930 2097
imp 1154 7666
imp 108 2097
imp 1184 7668
all 7669
spec 125 216 1881
spec 7670 17 7671
spec 7667 51 7672
mp 1239 7673 1881
mp 1195 7674 1881
mp 7664 7665 7675
intro 7676
dne 7677
intro 7678
intro 7679
mp 6825 6860 7680
intro 7681
mp 6828 6837 7682
intro 7683
mp 6831 6836 7684
intro 7685
mp 6834 6835 7686
intro 7687
mp 6799 6800 7688
intro 7689
mp 6582 1881 7690
intro 7691
mp 6761 7660 7692
intro 7693
dne 7694
intro 7695
= 7 127
imp 7697 89
all 7698
imp 7699 89
imp 7700 6932
spec 7701 1 1881
imp 121 186
imp 1014 7703
spec 6748 5 6749
spec 7704 17 7705
mp 559 7706 1881
= 234 6
imp 7708 89
all 7709
imp 7710 89
imp 7711 121
spec 495 5 1881
spec 7712 17 7713
mp 881 7714 1881
mp 696 7707 7715
mp 740 7702 7716
intro 7717
gen 7718
mp 6718 7696 7719
intro 7720
gen 7721
intro 7722
gen 7723
mp 6727 6760 7724
mp 6685 6724 7725
gen 7726
mp 1180 6682 7727
intro 7728
* 127 275
s 7730
+ 7731 1
= 7732 1383
imp 7733 89
all 7734
imp 7735 89
+ 1388 7730
= 17 7737
imp 7738 89
all 7739
imp 7740 89
imp 7741 89
imp 7736 7742
imp 7743 89
imp 7744 89
imp 6368 7745
imp 7746 89
imp 7747 89
imp 232 7748
imp 7749 89
imp 7750 89
all 7751
imp 7752 89
imp 7753 89
all 7754
imp 7755 89
imp 7280 429
all 7757
all 7758
* 245 820
s 7760
+ 7761 1
= 7762 2524
imp 7763 89
all 7764
imp 7765 89
+ 2529 7760
= 17 7767
imp 7768 89
all 7769
imp 7770 89
imp 7771 89
imp 7766 7772
imp 7773 89
imp 7774 89
imp 7759 7775
imp 7776 89
imp 7777 89
imp 232 7778
imp 7779 89
imp 7780 89
all 7781
imp 7782 89
imp 7783 89
all 7784
imp 7785 89
imp 7280 2918
all 7787
all 7788
imp 7789 89
imp 7774 7790
imp 7791 89
imp 7792 89
all 7793
imp 7794 89
imp 7795 89
all 7796
imp 2904 2950
all 7798
all 7799
imp 7800 89
imp 2736 7801
imp 7802 89
imp 7803 89
all 7804
imp 7805 89
imp 7806 89
all 7807
imp 7808 89
* 17 127
spec 988 233 2986
spec 7809 7810 7811
imp 2904 1517
all 7813
all 7814
* 275 296
s 7816
+ 7817 1
= 7818 2723
imp 7819 89
all 7820
imp 7821 89
+ 2728 7816
= 17 7823
imp 7824 89
all 7825
imp 7826 89
imp 7827 89
imp 7822 7828
imp 7829 89
imp 7830 89
imp 7815 7831
imp 7832 89
imp 7833 89
imp 232 7834
imp 7835 89
imp 7836 89
all 7837
imp 7838 89
imp 7839 89
all 7840
imp 7841 89
imp 2949 338
all 7843
all 7844
* 820 370
s 7846
+ 7847 1
= 7848 2932
imp 7849 89
all 7850
imp 7851 89
+ 2937 7846
= 17 7853
imp 7854 89
all 7855
imp 7856 89
imp 7857 89
imp 7852 7858
imp 7859 89
imp 7860 89
imp 7845 7861
imp 7862 89
imp 7863 89
imp 232 7864
imp 7865 89
imp 7866 89
all 7867
imp 7868 89
imp 7869 89
all 7870
imp 7871 89
= 245 1509
imp 7873 89
all 7874
imp 7875 89
imp 7876 89
imp 1508 7877
imp 7878 89
imp 4651 7879
imp 2904 7880
all 7881
all 7882
= 112 7823
imp 7884 89
all 7885
imp 7886 89
imp 7887 89
imp 7822 7888
imp 7889 89
imp 7890 89
imp 7883 7891
imp 7892 89
imp 7893 89
imp 2053 7894
imp 7895 89
imp 7896 89
all 7897
imp 7898 89
spec 7870 5 1881
spec 7897 1 1881
= 538 342
imp 7902 89
all 7903
imp 7904 89
imp 3135 3170
spec 7788 0 1881
spec 7906 51 7907
spec 566 245 1881
mp 7905 7908 7909
mp 3131 7910 1881
mp 232 1881 7911
= 5 820
imp 7913 89
* 322 245
s 7915
= 416 7916
imp 7917 89
all 7918
imp 7919 89
* 1 7916
+ 7921 414
= 275 7922
imp 7923 89
all 7924
imp 7925 89
imp 7926 89
imp 7920 7927
imp 7928 89
+ 322 1
= 7930 1397
imp 7931 89
all 7932
imp 7933 89
= 3658 2538
imp 7935 89
all 7936
imp 7937 89
imp 3195 270
imp 7938 7939
* 1 296
imp 974 2917
imp 2949 7942
all 7943
spec 7944 6 1881
spec 7940 7941 7945
= 3658 6
imp 7947 89
all 7948
imp 7949 89
imp 6745 7950
spec 175 6 1881
spec 7951 820 7952
mp 302 7953 1881
mp 7934 7946 7954
= 7 3197
imp 7956 89
all 7957
imp 7958 89
+ 3202 5
= 820 7960
imp 7961 89
all 7962
imp 7963 89
imp 7964 89
imp 7959 7965
imp 7966 89
= 1504 3182
imp 7968 89
all 7969
imp 7970 89
+ 3187 1502
= 820 7972
imp 7973 89
all 7974
imp 7975 89
imp 7976 89
imp 7971 7977
imp 7978 89
imp 7967 7979
imp 1963 7980
= 169 1428
imp 7982 89
all 7983
imp 7984 89
* 322 820
s 7986
= 321 7987
imp 7988 89
all 7989
imp 7990 89
* 1 7987
+ 7992 319
= 296 7993
imp 7994 89
all 7995
imp 7996 89
imp 7997 89
imp 7991 7998
imp 7999 89
imp 974 8000
imp 7985 8001
all 8002
spec 8003 5 1881
spec 7981 1 8004
mp 302 8005 1881
all 7944
= 169 3002
imp 8008 89
all 8009
imp 8010 89
imp 8011 1007
all 8012
all 8013
imp 919 7967
imp 2542 8015
imp 8014 8016
imp 3412 3436
all 8018
all 8019
imp 2917 974
imp 2949 8021
imp 8020 8022
all 8023
imp 813 3491
all 8025
all 8026
imp 1014 3495
imp 8027 8028
all 8029
all 8030
= 1428 822
imp 8032 89
all 8033
imp 8034 89
imp 8035 89
imp 819 8036
imp 8037 89
imp 3513 8038
imp 813 8039
all 8040
all 8041
= 296 938
imp 8043 89
all 8044
imp 8045 89
imp 8046 89
imp 936 8047
imp 8048 89
imp 8049 3435
imp 1014 8050
imp 8042 8051
all 8052
all 8053
all 8054
imp 3537 829
imp 813 8056
all 8057
all 8058
imp 1021 3490
imp 1014 8060
imp 8059 8061
all 8062
all 8063
all 8064
all 8065
= 3051 999
imp 8067 89
all 8068
imp 8069 89
imp 8070 89
imp 997 8071
imp 8072 89
imp 8073 829
imp 813 8074
all 8075
all 8076
= 1294 822
imp 8078 89
all 8079
imp 8080 89
imp 8081 89
imp 819 8082
imp 8083 89
imp 1021 8084
imp 1014 8085
imp 8077 8086
all 8087
all 8088
all 8089
all 8090
all 8091
spec 1030 245 1881
spec 8092 127 8093
spec 8066 112 8094
spec 8055 17 8095
spec 8031 1983 8096
spec 8024 5 8097
spec 8017 1 8098
mp 8007 8099 1881
mp 7280 8100 1881
mp 317 8101 1881
mp 2917 8006 8102
mp 7929 7955 8103
intro 8104
= 25 296
imp 8106 89
all 8107
imp 8108 89
imp 7082 89
imp 8110 6745
imp 121 8111
spec 210 5 1881
spec 8112 820 8113
spec 7712 820 7713
mp 7280 8115 1881
mp 8109 8114 8116
mp 7914 8117 1881
mp 302 8105 8118
mp 428 1881 8119
intro 8120
* 17 1428
s 8122
+ 8123 1
* 3916 127
s 8125
= 8124 8126
imp 8127 89
all 8128
imp 8129 89
* 1 8126
+ 8131 8122
= 245 8132
imp 8133 89
all 8134
imp 8135 89
imp 8136 89
imp 8130 8137
imp 8138 89
refl 5
law 8140
subst 1185 5 820 1881 8141
* 3024 127
s 8143
= 1504 8144
imp 8145 89
all 8146
imp 8147 89
* 1 8144
+ 8149 1502
= 245 8150
imp 8151 89
all 8152
imp 8153 89
imp 8154 89
imp 8148 8155
imp 8156 89
* 1397 112
s 8158
= 7 8159
imp 8160 89
all 8161
imp 8162 89
* 1 8159
+ 8164 5
= 127 8165
imp 8166 89
all 8167
imp 8168 89
imp 8169 89
imp 8163 8170
imp 8171 89
= 3023 8159
imp 8173 89
all 8174
imp 8175 89
+ 8164 820
= 127 8177
imp 8178 89
all 8179
imp 8180 89
imp 8181 89
imp 8176 8182
imp 8183 89
* 2538 127
s 8185
= 3799 8186
imp 8187 89
all 8188
imp 8189 89
* 1 8186
+ 8191 296
= 245 8192
imp 8193 89
all 8194
imp 8195 89
imp 8196 89
imp 8190 8197
imp 8198 89
= 7 8186
imp 8200 89
all 8201
imp 8202 89
+ 8191 5
= 245 8204
imp 8205 89
all 8206
imp 8207 89
imp 8208 89
imp 8203 8209
imp 8210 89
= 820 1
imp 8211 8212
imp 8199 8213
* 2737 245
s 8215
= 169 8216
imp 8217 89
all 8218
imp 8219 89
* 1 8216
+ 8221 17
= 275 8222
imp 8223 89
all 8224
imp 8225 89
imp 8226 89
imp 8220 8227
imp 8228 89
= 7 8216
imp 8230 89
all 8231
imp 8232 89
+ 8221 5
= 275 8234
imp 8235 89
all 8236
imp 8237 89
imp 8238 89
imp 8233 8239
imp 8240 89
imp 8241 104
imp 8229 8242
all 8243
imp 7967 104
imp 3210 8245
all 8246
all 8247
= 296 247
imp 8249 89
all 8250
imp 8251 89
imp 8252 89
imp 244 8253
imp 8254 89
= 296 912
imp 8256 89
all 8257
imp 8258 89
imp 8259 89
imp 911 8260
imp 8261 89
imp 8262 104
imp 8255 8263
all 8264
all 8265
all 8266
spec 925 112 1881
spec 8267 17 8268
spec 8248 820 8269
spec 8244 275 8270
spec 8214 1 8271
* 1397 245
s 8273
= 3023 8274
imp 8275 89
all 8276
imp 8277 89
* 1 8274
+ 8279 820
= 275 8280
imp 8281 89
all 8282
imp 8283 89
imp 8284 89
imp 8278 8285
imp 8286 89
= 3799 1397
imp 8288 89
all 8289
imp 8290 89
= 3812 2538
imp 8292 89
all 8293
imp 8294 89
* 2538 275
s 8296
= 7 8297
imp 8298 89
all 8299
imp 8300 89
* 1 8297
+ 8302 5
= 820 8303
imp 8304 89
all 8305
imp 8306 89
imp 8307 89
imp 8301 8308
imp 8309 89
imp 8310 8211
imp 8295 8311
spec 7944 820 1881
spec 8312 275 8313
spec 92 1983 1881
mp 8291 8314 8315
mp 8287 8316 1881
mp 8184 8272 8317
= 169 742
imp 8319 89
all 8320
imp 8321 89
* 1 742
+ 8323 17
= 245 8324
imp 8325 89
all 8326
imp 8327 89
imp 8328 89
imp 8322 8329
imp 8330 89
subst 8331 5 820 1881 1881
mp 8172 8318 8332
subst 8157 275 1 8333 1881
subst 8139 820 5 8142 8334
mp 428 1881 8335
intro 8336
mp 7914 8121 8337
intro 8338
dne 8339
intro 8340
intro 8341
gen 8342
gen 8343
mp 7759 1881 8344
mp 7774 8345 1881
intro 8346
mp 7777 7912 8347
intro 8348
mp 7780 7901 8349
intro 8350
mp 7899 7900 8351
intro 8352
intro 8353
mp 7789 1881 1881
intro 8355
intro 8356
mp 7791 1881 8357
intro 8358
dne 8359
mp 7789 8354 8360
intro 8361
mp 7774 1881 1881
intro 8363
intro 8364
mp 7791 1881 8365
intro 8366
dne 8367
mp 7774 8362 8368
intro 8369
mp 7792 8370 1881
mp 7872 1881 8371
intro 8372
gen 8373
mp 7794 1881 8374
intro 8375
dne 8376
mp 7842 1881 8377
intro 8378
gen 8379
mp 7797 7812 8380
intro 8381
dne 8382
intro 8383
mp 1051 1881 2307
intro 8385
dne 8386
mp 448 8384 8387
intro 8388
mp 1050 1881 1881
intro 8390
intro 8391
mp 1051 1881 8392
intro 8393
dne 8394
mp 1050 8389 8395
intro 8396
mp 1052 1881 1881
intro 8398
intro 8399
mp 1054 1881 8400
intro 8401
dne 8402
mp 1052 8397 8403
intro 8404
mp 1054 1881 2322
intro 8406
dne 8407
mp 232 8405 8408
intro 8409
mp 1055 8410 1881
mp 7786 1881 8411
intro 8412
gen 8413
mp 1057 1881 8414
intro 8415
dne 8416
mp 7756 1881 8417
intro 8418
gen 8419
mp 1060 1881 8420
intro 8421
dne 8422
intro 8423
gen 8424
gen 8425
gen 8426
mp 1103 7729 8427
intro 8428
imp 3886 89
all 8430
imp 1006 89
all 8432
imp 8433 89
= 1428 310
imp 8435 89
all 8436
imp 8437 89
imp 8438 89
imp 308 8439
imp 8440 89
imp 8441 89
all 8442
imp 8443 89
all 8444
spec 657 275 1881
spec 8445 245 8446
spec 8434 5 8447
* 433 296
s 8449
= 7 8450
imp 8451 89
all 8452
imp 8453 89
* 1 8450
+ 8455 5
= 370 8456
imp 8457 89
all 8458
imp 8459 89
imp 8460 89
imp 8454 8461
imp 8462 89
= 169 701
imp 8464 89
all 8465
imp 8466 89
* 1 701
+ 8468 17
= 275 8469
imp 8470 89
all 8471
imp 8472 89
imp 8473 89
imp 8467 8474
imp 8475 89
= 7 701
imp 8477 89
all 8478
imp 8479 89
+ 8468 5
= 275 8481
imp 8482 89
all 8483
imp 8484 89
imp 8485 89
imp 8480 8486
imp 8487 89
* 433 275
s 8489
= 169 8490
imp 8491 89
all 8492
imp 8493 89
* 1 8490
+ 8495 17
= 820 8496
imp 8497 89
all 8498
imp 8499 89
imp 8500 89
imp 8494 8501
imp 8502 89
= 7 8490
imp 8504 89
all 8505
imp 8506 89
+ 8495 5
= 820 8508
imp 8509 89
all 8510
imp 8511 89
imp 8512 89
imp 8507 8513
imp 8514 89
imp 8515 104
imp 8503 8516
* 859 820
s 8518
= 169 8519
imp 8520 89
all 8521
imp 8522 89
* 1 8519
+ 8524 17
= 296 8525
imp 8526 89
all 8527
imp 8528 89
imp 8529 89
imp 8523 8530
imp 8531 89
= 7 8519
imp 8533 89
all 8534
imp 8535 89
+ 8524 5
= 296 8537
imp 8538 89
all 8539
imp 8540 89
imp 8541 89
imp 8536 8542
imp 8543 89
imp 8544 104
imp 8532 8545
all 8546
* 233 296
s 8548
= 169 8549
imp 8550 89
all 8551
imp 8552 89
* 1 8549
+ 8554 17
= 370 8555
imp 8556 89
all 8557
imp 8558 89
imp 8559 89
imp 8553 8560
imp 8561 89
= 7 8549
imp 8563 89
all 8564
imp 8565 89
+ 8554 5
= 370 8567
imp 8568 89
all 8569
imp 8570 89
imp 8571 89
imp 8566 8572
imp 8573 89
imp 8574 104
imp 8562 8575
all 8576
all 8577
= 1428 247
imp 8579 89
all 8580
imp 8581 89
imp 8582 89
imp 244 8583
imp 8584 89
= 1428 912
imp 8586 89
all 8587
imp 8588 89
imp 8589 89
imp 911 8590
imp 8591 89
imp 8592 104
imp 8585 8593
all 8594
all 8595
all 8596
spec 925 245 1881
spec 8597 127 8598
spec 8578 17 8599
spec 8547 1 8600
spec 8517 5 8601
= 234 127
imp 8603 89
all 8604
imp 8605 89
= 533 245
imp 8607 89
all 8608
imp 8609 89
imp 8463 8515
imp 8610 8611
imp 413 3436
all 8613
spec 8614 17 1881
spec 8612 1 8615
mp 8606 8616 1881
mp 3886 8617 1881
mp 8488 8602 8618
mp 8476 8619 1881
subst 8463 1 5 8620 1881
mp 2253 1881 8621
intro 8622
gen 8623
mp 8431 8448 8624
intro 8625
dne 8626
intro 8627
intro 8628
intro 8629
gen 8630
gen 8631
gen 8632
gen 8633
gen 8634
gen 8635
gen 8636
mp 1031 8429 8637
intro 8638
imp 685 606
imp 571 8640
all 8641
+ 1653 1
= 8643 5
imp 8644 89
all 8645
imp 8646 89
imp 8647 89
imp 8642 8648
imp 8649 89
imp 8650 89
imp 571 8651
imp 8652 89
imp 8653 89
all 8654
+ 1634 1
= 8656 5
imp 8657 89
all 8658
imp 8659 89
imp 8660 89
imp 609 8661
imp 8662 89
imp 8663 89
imp 571 8664
imp 8665 89
imp 8666 89
all 8667
imp 8668 89
spec 619 113 1881
spec 8669 5 8670
imp 1006 317
imp 1113 8672
all 8673
all 8674
imp 8675 89
imp 1287 8676
imp 8677 89
imp 8678 89
all 8679
imp 8680 89
imp 8681 89
all 8682
imp 8683 89
imp 974 945
imp 413 8685
all 8686
all 8687
imp 8688 89
all 8689
= 8 245
imp 8691 89
all 8692
imp 8693 89
imp 8694 606
imp 571 8695
all 8696
= 289 5
imp 8698 89
all 8699
imp 8700 89
imp 1006 945
imp 1113 8702
all 8703
all 8704
imp 8705 89
all 8706
imp 8707 89
imp 8701 8708
imp 8697 8709
imp 571 8710
= 4743 5
imp 8712 89
all 8713
imp 8714 89
imp 3435 945
imp 813 8716
all 8717
all 8718
imp 8719 89
all 8720
imp 8721 89
imp 8715 8722
imp 609 8723
imp 571 8724
all 8725
= 4855 5
imp 8727 89
all 8728
imp 8729 89
imp 3544 945
imp 813 8731
all 8732
all 8733
imp 8734 89
all 8735
imp 8736 89
imp 8730 8737
imp 609 8738
imp 571 8739
all 8740
all 8741
spec 958 127 1881
spec 8742 112 8743
spec 8726 17 8744
spec 8711 1 8745
mp 571 8746 1881
mp 8642 8747 1881
= 1494 1653
imp 8749 89
all 8750
imp 8751 89
= 289 1634
imp 8753 89
all 8754
imp 8755 89
imp 8660 8701
imp 8756 8757
= 4743 17
imp 8759 89
all 8760
imp 8761 89
imp 108 8715
imp 8762 8763
all 8764
+ 127 5
spec 125 127 1881
spec 8765 8766 8767
spec 8758 1 8768
= 8766 8766
spec 8750 5 1881
refl 8766
law 8772
mp 8770 8771 8773
intro 8774
mp 8752 8769 8775
mp 8647 8776 1881
mp 7064 8748 8777
imp 3435 317
imp 302 8779
all 8780
all 8781
imp 8782 89
imp 2034 8783
imp 8784 89
imp 8785 89
all 8786
imp 8787 89
imp 8788 89
all 8789
imp 8790 89
* 859 112
s 8792
= 533 8793
imp 8794 89
all 8795
imp 8796 89
* 1 8793
+ 8798 127
= 5 8799
imp 8800 89
all 8801
imp 8802 89
imp 8803 89
imp 8797 8804
imp 8805 89
= 127 2910
imp 8807 89
all 8808
imp 8809 89
imp 8810 89
imp 2908 8811
imp 8812 89
= 112 2910
imp 8814 89
all 8815
imp 8816 89
imp 8817 89
imp 2908 8818
imp 8819 89
imp 8813 8820
imp 1113 8821
all 8822
all 8823
imp 8824 89
imp 8806 8825
imp 8826 89
imp 8827 89
all 8828
imp 8694 733
imp 571 8830
all 8831
= 8 275
imp 8833 89
all 8834
imp 8835 89
imp 8836 799
imp 571 8837
all 8838
* 342 127
s 8840
= 169 8841
imp 8842 89
all 8843
imp 8844 89
* 1 8841
+ 8846 17
= 5 8847
imp 8848 89
all 8849
imp 8850 89
imp 8851 89
imp 8845 8852
imp 8853 89
= 245 822
imp 8855 89
all 8856
imp 8857 89
imp 8858 89
imp 819 8859
imp 8860 89
imp 8861 836
imp 302 8862
all 8863
all 8864
imp 8865 89
imp 8854 8866
imp 8867 89
imp 8868 89
all 8869
imp 8870 89
imp 602 8871
imp 8839 8872
imp 795 8873
imp 602 689
imp 571 8875
all 8876
= 5 8469
imp 8878 89
all 8879
imp 8880 89
imp 8881 89
imp 8467 8882
imp 8883 89
= 275 967
imp 8885 89
all 8886
imp 8887 89
imp 8888 89
imp 965 8889
imp 8890 89
= 112 967
imp 8892 89
all 8893
imp 8894 89
imp 8895 89
imp 965 8896
imp 8897 89
imp 8891 8898
imp 813 8899
all 8900
all 8901
imp 8902 89
imp 8884 8903
imp 8904 89
imp 8905 89
all 8906
imp 8907 89
imp 685 8908
imp 8877 8909
imp 681 8910
all 8911
spec 852 1 1881
spec 851 5 8913
spec 8912 112 8914
spec 8874 17 8915
mp 542 8916 1881
mp 8832 8917 1881
= 8656 17
imp 8919 89
all 8920
imp 8921 89
= 113 1634
imp 8923 89
all 8924
imp 8925 89
= 128 1640
imp 8927 89
all 8928
imp 8929 89
+ 1640 1
= 8931 5
imp 8932 89
all 8933
imp 8934 89
imp 8935 930
imp 8930 8936
= 1494 17
imp 8938 89
all 8939
imp 8940 89
imp 108 7064
imp 8941 8942
all 8943
spec 125 17 1881
spec 8944 1653 8945
spec 8937 5 8946
+ 17 245
= 8948 1653
spec 8924 245 1881
+ 1 112
= 113 8951
spec 15 17 1881
spec 8952 245 8953
mp 8949 8950 8954
intro 8955
mp 8926 8947 8956
mp 8922 8957 1881
mp 117 8918 8958
= 2989 1985
imp 8960 89
all 8961
imp 8962 89
+ 1990 275
= 17 8964
imp 8965 89
all 8966
imp 8967 89
imp 8968 89
imp 8963 8969
imp 8970 89
imp 3490 317
imp 5066 8972
all 8973
all 8974
imp 8975 89
imp 8971 8976
imp 8977 89
imp 8978 89
all 8979
imp 8980 89
imp 8981 89
all 8982
imp 8983 89
spec 8982 1 1881
imp 1006 8820
imp 1113 8986
all 8987
all 8988
imp 8989 89
imp 8806 8990
imp 8991 89
spec 8786 17 1881
mp 8806 1881 1881
= 245 7960
imp 8995 89
all 8996
imp 8997 89
imp 8998 89
imp 7959 8999
imp 9000 89
= 127 7960
imp 9002 89
all 9003
imp 9004 89
imp 9005 89
imp 7959 9006
imp 9007 89
imp 9001 9008
imp 1291 9009
= 245 967
imp 9011 89
all 9012
imp 9013 89
imp 9014 89
imp 965 9015
imp 9016 89
imp 8891 9017
imp 5066 9018
all 9019
spec 9020 5 1881
spec 9010 1 9021
mp 1113 9022 1881
= 7 3341
imp 9024 89
all 9025
imp 9026 89
+ 3346 5
= 1428 9028
imp 9029 89
all 9030
imp 9031 89
imp 9032 89
imp 9027 9033
imp 9034 89
imp 9035 9001
imp 1291 9036
imp 3490 8891
imp 5066 9038
all 9039
spec 9040 5 1881
spec 9037 1 9041
mp 1113 9042 1881
mp 1006 9043 1881
mp 8813 9023 9044
intro 9045
intro 9046
gen 9047
gen 9048
mp 8989 8994 9049
intro 9050
mp 8992 8993 9051
intro 9052
mp 8788 8985 9053
intro 9054
intro 9055
mp 8824 1881 1881
intro 9057
intro 9058
mp 8826 1881 9059
intro 9060
dne 9061
mp 8824 9056 9062
intro 9063
intro 8994
intro 9065
mp 8826 1881 9066
intro 9067
dne 9068
mp 8806 9064 9069
intro 9070
mp 8827 9071 1881
mp 8984 1881 9072
intro 9073
gen 9074
mp 8829 8959 9075
intro 9076
dne 9077
mp 8791 1881 9078
intro 9079
gen 9080
mp 8690 8778 9081
intro 9082
dne 9083
intro 9084
mp 8647 1881 1881
intro 9086
intro 9087
mp 8649 1881 9088
intro 9089
dne 9090
mp 8647 9085 9091
intro 9092
mp 8642 1881 1881
intro 9094
intro 9095
mp 8649 1881 9096
intro 9097
dne 9098
mp 8642 9093 9099
intro 9100
mp 8650 1881 1881
intro 9102
intro 9103
mp 8652 1881 9104
intro 9105
dne 9106
mp 8650 9101 9107
intro 9108
mp 571 1881 1881
intro 9110
intro 9111
mp 8652 1881 9112
intro 9113
dne 9114
mp 571 9109 9115
intro 9116
mp 8653 9117 1881
mp 8684 1881 9118
intro 9119
gen 9120
mp 8655 8671 9121
intro 9122
dne 9123
gen 9124
gen 9125
gen 9126
gen 9127
mp 991 8639 9128
intro 9129
= 169 127
imp 9131 89
all 9132
imp 9133 89
imp 974 8820
imp 9134 9135
all 9136
all 9137
imp 9138 89
all 9139
imp 9140 89
imp 602 9141
all 9142
= 25 17
imp 9144 89
all 9145
imp 9146 89
spec 9142 5 1881
spec 92 5 1881
mp 9147 9148 9149
intro 9150
= 169 433
imp 9152 89
all 9153
imp 9154 89
imp 9155 9135
all 9156
all 9157
imp 9158 89
all 9159
imp 9160 89
imp 740 9161
imp 9142 9162
all 9163
= 2 17
imp 9165 89
all 9166
imp 9167 89
imp 500 946
all 9169
all 9170
imp 9171 89
all 9172
imp 9173 89
imp 9168 9174
ind 9142
= 0 310
imp 9177 89
all 9178
imp 9179 89
imp 9180 89
imp 308 9181
imp 9182 89
imp 2917 9183
imp 500 9184
all 9185
all 9186
spec 9172 0 1881
= 169 17
imp 9189 89
all 9190
imp 9191 89
spec 181 5 1881
imp 97 6745
imp 238 9194
= 533 17
imp 9196 89
all 9197
imp 9198 89
imp 108 3635
imp 9199 9200
all 9201
spec 125 6 1881
spec 9202 0 9203
spec 9195 5 9204
mp 500 9205 1881
spec 97 5 1881
mp 9168 9206 9207
mp 9192 9193 9208
intro 9209
dne 9210
intro 9211
intro 9212
gen 9213
gen 9214
mp 9187 9188 9215
intro 9216
intro 9217
mp 9175 9176 9218
mp 602 1881 1881
= 169 859
imp 9221 89
all 9222
imp 9223 89
imp 1006 836
imp 9224 9225
all 9226
all 9227
imp 9228 89
all 9229
imp 9230 89
imp 7967 89
all 9232
imp 974 89
all 9234
imp 9235 89
= 370 310
imp 9237 89
all 9238
imp 9239 89
imp 9240 89
imp 308 9241
imp 9242 89
imp 9243 89
all 9244
imp 9245 89
all 9246
spec 657 245 1881
spec 9247 127 9248
spec 9236 5 9249
imp 3435 8898
imp 1065 9251
all 9252
all 9253
imp 9254 89
all 9255
imp 9256 89
= 169 2122
imp 9258 89
all 9259
imp 9260 89
+ 2127 17
= 5 9262
imp 9263 89
all 9264
imp 9265 89
imp 9266 89
imp 9261 9267
imp 9268 89
imp 9017 8898
imp 413 9270
all 9271
all 9272
imp 9273 89
imp 9269 9274
imp 9275 89
imp 9276 89
all 9277
= 538 245
imp 9279 89
all 9280
imp 9281 89
imp 8694 279
imp 571 9283
all 9284
= 5 2187
imp 9286 89
all 9287
imp 9288 89
imp 9289 89
imp 2185 9290
imp 9291 89
= 275 999
imp 9293 89
all 9294
imp 9295 89
imp 9296 89
imp 997 9297
imp 9298 89
= 112 999
imp 9300 89
all 9301
imp 9302 89
imp 9303 89
imp 997 9304
imp 9305 89
imp 9299 9306
imp 1113 9307
all 9308
all 9309
imp 9310 89
imp 9292 9311
imp 9312 89
imp 9313 89
all 9314
imp 9315 89
imp 8694 9316
imp 9285 9317
imp 9282 9318
= 538 275
imp 9320 89
all 9321
imp 9322 89
imp 602 4735
imp 571 9324
all 9325
= 5 2246
imp 9327 89
all 9328
imp 9329 89
imp 9330 89
imp 2244 9331
imp 9332 89
= 820 3428
imp 9334 89
all 9335
imp 9336 89
imp 9337 89
imp 3426 9338
imp 9339 89
= 112 3428
imp 9341 89
all 9342
imp 9343 89
imp 9344 89
imp 3426 9345
imp 9346 89
imp 9340 9347
imp 813 9348
all 9349
all 9350
imp 9351 89
imp 9333 9352
imp 9353 89
imp 9354 89
all 9355
imp 9356 89
imp 8836 9357
imp 9326 9358
imp 9323 9359
all 9360
= 296 822
imp 9362 89
all 9363
imp 9364 89
imp 9365 89
imp 819 9366
imp 9367 89
imp 9368 836
imp 813 9369
all 9370
all 9371
imp 9372 89
imp 809 9373
imp 9374 89
imp 9375 89
all 9376
imp 9377 89
imp 602 9378
imp 802 9379
imp 795 9380
all 9381
all 9382
spec 852 5 1881
spec 9383 112 9384
spec 9361 17 9385
spec 9319 1 9386
mp 681 9387 1881
= 8 820
imp 9389 89
all 9390
imp 9391 89
imp 9392 279
imp 571 9393
spec 9394 1 1881
mp 571 9395 1881
= 128 275
imp 9397 89
all 9398
imp 9399 89
= 25 245
imp 9401 89
all 9402
imp 9403 89
imp 7064 108
imp 9404 9405
spec 125 1 1881
spec 124 112 9407
spec 9406 245 9408
mp 685 9409 1881
mp 9400 9410 1881
mp 8836 9396 9411
intro 9412
intro 9413
gen 9414
mp 692 9388 9415
= 4743 127
imp 9417 89
all 9418
imp 9419 89
imp 8730 108
imp 8109 9421
spec 124 275 9407
spec 9422 112 9423
= 8 296
imp 9425 89
all 9426
imp 9427 89
imp 3467 9428
= 8 370
imp 9430 89
all 9431
imp 9432 89
imp 1006 9433
all 9434
= 8 1428
imp 9436 89
all 9437
imp 9438 89
imp 8441 9439
all 9440
all 9441
spec 857 275 1881
spec 9442 245 9443
spec 9435 17 9444
spec 9429 1 9445
mp 7967 9446 1881
mp 9392 9424 9447
mp 9420 9448 1881
mp 685 9416 9449
imp 3490 9306
imp 6365 9451
all 9452
all 9453
imp 9454 89
all 9455
imp 9456 89
spec 9455 1 1881
= 5 245
imp 9459 89
= 275 8567
imp 9461 89
all 9462
imp 9463 89
imp 9464 89
imp 8566 9465
imp 9466 89
= 127 8567
imp 9468 89
all 9469
imp 9470 89
imp 9471 89
imp 8566 9472
imp 9473 89
imp 9467 9474
imp 1427 9475
= 245 3428
imp 9477 89
all 9478
imp 9479 89
imp 9480 89
imp 3426 9481
imp 9482 89
imp 9340 9483
imp 302 9484
all 9485
spec 9486 5 1881
spec 9476 1 9487
mp 413 9488 1881
* 233 1428
s 9490
= 7 9491
imp 9492 89
all 9493
imp 9494 89
* 1 9491
+ 9496 5
= 318 9497
imp 9498 89
all 9499
imp 9500 89
imp 9501 89
imp 9495 9502
imp 9503 89
imp 9504 9467
imp 1427 9505
imp 3513 9340
imp 302 9507
all 9508
spec 9509 5 1881
spec 9506 1 9510
mp 413 9511 1881
mp 3435 9512 1881
mp 9017 9489 9513
intro 9514
= 25 275
imp 9516 89
all 9517
imp 9518 89
spec 8112 245 8113
spec 7712 245 7713
mp 1065 9521 1881
mp 9519 9520 9522
mp 9460 9523 1881
mp 413 9515 9524
mp 8898 1881 9525
intro 9526
* 6 296
s 9528
= 169 9529
imp 9530 89
all 9531
imp 9532 89
* 1 9529
+ 9534 17
= 127 9535
imp 9536 89
all 9537
imp 9538 89
imp 9539 89
imp 9533 9540
imp 9541 89
subst 1185 5 245 1881 8141
* 342 370
s 9544
= 7 9545
imp 9546 89
all 9547
imp 9548 89
* 1 9545
+ 9550 5
= 1428 9551
imp 9552 89
all 9553
imp 9554 89
imp 9555 89
imp 9549 9556
imp 9557 89
* 1983 296
s 9559
= 7 9560
imp 9561 89
all 9562
imp 9563 89
* 1 9560
+ 9565 5
= 127 9566
imp 9567 89
all 9568
imp 9569 89
imp 9570 89
imp 9564 9571
imp 9572 89
= 533 9545
imp 9574 89
all 9575
imp 9576 89
+ 9550 127
= 1428 9578
imp 9579 89
all 9580
imp 9581 89
imp 9582 89
imp 9577 9583
imp 9584 89
* 1983 1428
s 9586
= 2022 9587
imp 9588 89
all 9589
imp 9590 89
* 1 9587
+ 9592 245
= 318 9593
imp 9594 89
all 9595
imp 9596 89
imp 9597 89
imp 9591 9598
imp 9599 89
= 7 9587
imp 9601 89
all 9602
imp 9603 89
+ 9592 5
= 318 9605
imp 9606 89
all 9607
imp 9608 89
imp 9609 89
imp 9604 9610
imp 9611 89
= 127 1
imp 9612 9613
imp 9600 9614
* 1397 318
s 9616
= 169 9617
imp 9618 89
all 9619
imp 9620 89
* 1 9617
+ 9622 17
= 1294 9623
imp 9624 89
all 9625
imp 9626 89
imp 9627 89
imp 9621 9628
imp 9629 89
= 7 9617
imp 9631 89
all 9632
imp 9633 89
+ 9622 5
= 1294 9635
imp 9636 89
all 9637
imp 9638 89
imp 9639 89
imp 9634 9640
imp 9641 89
imp 9642 104
imp 9630 9643
all 9644
* 233 1294
s 9646
= 169 9647
imp 9648 89
all 9649
imp 9650 89
* 1 9647
+ 9652 17
= 2767 9653
imp 9654 89
all 9655
imp 9656 89
imp 9657 89
imp 9651 9658
imp 9659 89
= 7 9647
imp 9661 89
all 9662
imp 9663 89
+ 9652 5
= 2767 9665
imp 9666 89
all 9667
imp 9668 89
imp 9669 89
imp 9664 9670
imp 9671 89
imp 9672 104
imp 9660 9673
all 9674
all 9675
= 3051 247
imp 9677 89
all 9678
imp 9679 89
imp 9680 89
imp 244 9681
imp 9682 89
= 3051 912
imp 9684 89
all 9685
imp 9686 89
imp 9687 89
imp 911 9688
imp 9689 89
imp 9690 104
imp 9683 9691
all 9692
all 9693
all 9694
spec 925 370 1881
spec 9695 296 9696
spec 9676 245 9697
spec 9645 112 9698
spec 9615 1 9699
mp 9585 9700 1881
mp 9558 9701 1881
subst 9573 112 1 9702 1881
intro 9703
* 6 1428
s 9705
= 169 9706
imp 9707 89
all 9708
imp 9709 89
* 1 9706
+ 9711 17
= 318 9712
imp 9713 89
all 9714
imp 9715 89
imp 9716 89
imp 9710 9717
imp 9718 89
refl 245
law 9720
subst 4736 245 5 9543 9721
subst 9719 5 245 9722 1881
mp 9558 9704 9723
subst 9542 245 5 9543 9724
mp 8898 1881 9725
intro 9726
mp 9460 9527 9727
intro 9728
dne 9729
intro 9730
intro 9731
gen 9732
gen 9733
mp 9254 9458 9734
intro 9735
intro 9736
mp 9273 1881 1881
intro 9738
intro 9739
mp 9275 1881 9740
intro 9741
dne 9742
mp 9273 9737 9743
intro 9744
mp 9269 1881 1881
intro 9746
intro 9747
mp 9275 1881 9748
intro 9749
dne 9750
mp 9269 9745 9751
intro 9752
mp 9276 9753 1881
mp 9457 1881 9754
intro 9755
gen 9756
mp 9278 9450 9757
intro 9758
dne 9759
mp 9257 1881 9760
intro 9761
gen 9762
mp 9233 9250 9763
intro 9764
dne 9765
mp 9231 1881 9766
intro 9767
gen 9768
mp 9140 9220 9769
intro 9770
dne 9771
intro 9772
= 25 168
imp 9774 89
all 9775
imp 9776 89
imp 186 108
imp 9777 9778
spec 124 193 9407
spec 9779 17 9780
spec 102 1 1881
mp 102 9781 9782
mp 740 9783 1881
mp 602 9773 9784
intro 9785
intro 9786
gen 9787
mp 9164 9219 9788
mp 9143 9151 9789
intro 9790
intro 9791
intro 9792
gen 9793
gen 9794
gen 9795
gen 9796
mp 959 9130 9797
intro 9798
+ 772 5
= 9800 245
imp 9801 89
all 9802
imp 9803 89
imp 9804 89
imp 911 9805
imp 9806 89
+ 772 17
= 9808 245
imp 9809 89
all 9810
imp 9811 89
imp 9812 89
imp 244 9813
imp 9814 89
* 2122 1
+ 9816 112
= 9817 275
imp 9818 89
all 9819
imp 9820 89
imp 9821 89
imp 2126 9822
imp 9823 89
+ 9816 5
= 9825 275
imp 9826 89
all 9827
imp 9828 89
imp 9829 89
imp 3447 9830
imp 9831 89
imp 9832 7082
imp 9824 9833
* 2181 1
+ 9835 17
= 9836 820
imp 9837 89
all 9838
imp 9839 89
imp 9840 89
imp 2185 9841
imp 9842 89
= 7 2181
imp 9844 89
all 9845
imp 9846 89
+ 9835 5
= 9848 820
imp 9849 89
all 9850
imp 9851 89
imp 9852 89
imp 9847 9853
imp 9854 89
imp 9855 104
imp 9843 9856
all 9857
= 882 296
imp 9859 89
all 9860
imp 9861 89
imp 9862 89
imp 881 9863
imp 9864 89
= 626 296
imp 9866 89
all 9867
imp 9868 89
imp 9869 89
imp 624 9870
imp 9871 89
imp 9872 104
imp 9865 9873
all 9874
all 9875
spec 901 127 1881
spec 9876 303 9877
spec 9858 5 9878
spec 9834 1 9879
imp 3455 9832
* 815 1
+ 9882 5
= 9883 820
imp 9884 89
all 9885
imp 9886 89
imp 9887 89
imp 819 9888
imp 9889 89
imp 829 9890
all 9891
= 296 310
imp 9893 89
all 9894
imp 9895 89
imp 9896 89
imp 308 9897
imp 9898 89
= 640 296
imp 9900 89
all 9901
imp 9902 89
imp 9903 89
imp 308 9904
imp 9905 89
imp 9899 9906
all 9907
all 9908
spec 906 127 1881
spec 9909 112 9910
spec 9892 17 9911
spec 9881 5 9912
mp 254 9913 1881
mp 9815 9880 9914
spec 9881 1 9912
mp 919 9916 1881
mp 9807 9915 9917
intro 9918
intro 9919
gen 9920
gen 9921
gen 9922
gen 9923
gen 9924
mp 926 9799 9925
intro 9926
mp 308 1881 1881
intro 9928
intro 9929
mp 316 1881 9930
intro 9931
dne 9932
mp 308 1881 9933
mp 314 1881 1881
intro 9935
intro 9936
mp 316 1881 9937
intro 9938
dne 9939
spec 9810 1 1881
* 240 5
+ 9942 17
= 9943 1
refl 127
law 9945
subst 282 127 310 1881 9946
= 9943 42
= 772 246
spec 66 304 1881
spec 9949 1 9950
refl 640
law 9952
subst 9948 639 309 9951 9953
subst 9944 310 127 9947 9954
mp 641 9941 9955
intro 9956
mp 9812 1881 9957
intro 9958
gen 9959
mp 313 9940 9960
intro 9961
dne 9962
mp 644 9934 9963
intro 9964
intro 9965
gen 9966
gen 9967
gen 9968
gen 9969
mp 907 9927 9970
intro 9971
imp 868 89
all 9973
= 112 17
+ 434 17
= 864 9976
+ 1 127
= 9978 8951
= 127 112
imp 9979 9980
+ 1 245
= 9982 13
= 245 5
imp 9983 9984
all 9985
spec 46 112 1881
spec 9986 17 9987
spec 9981 434 9988
* 859 17
+ 9990 127
= 9991 1
= 275 1
* 859 1
+ 9994 112
+ 9990 112
= 9995 9996
imp 602 7082
imp 121 9998
spec 214 5 1881
spec 9999 1 10000
= 234 859
imp 10002 89
all 10003
imp 10004 89
= 533 342
imp 10006 89
all 10007
imp 10008 89
+ 1117 112
= 10010 275
+ 9994 127
= 10012 275
imp 10013 204
imp 10011 10014
imp 10009 10015
= 2022 1983
imp 10017 89
all 10018
imp 10019 89
+ 343 127
= 10021 820
* 342 1
+ 10023 245
= 10024 820
imp 10025 204
imp 10022 10026
imp 10020 10027
all 10028
= 2989 1397
imp 10030 89
all 10031
imp 10032 89
+ 1984 245
= 10034 296
* 1983 1
+ 10036 17
= 10037 296
imp 10038 204
imp 10035 10039
imp 10033 10040
all 10041
all 10042
= 533 2538
imp 10044 89
all 10045
imp 10046 89
* 1397 5
+ 10048 112
= 10049 370
* 1397 1
+ 10051 17
= 10052 370
imp 10053 204
imp 10050 10054
imp 10047 10055
all 10056
all 10057
all 10058
= 864 1428
= 867 1428
imp 10061 204
imp 10060 10062
imp 863 10063
all 10064
all 10065
all 10066
all 10067
spec 876 245 1881
spec 10068 127 10069
spec 10059 17 10070
spec 10043 112 10071
spec 10029 1 10072
spec 10016 5 10073
mp 10005 10074 1881
mp 868 10075 1881
mp 865 10076 1881
mp 108 10001 10077
= 2022 342
imp 10079 89
all 10080
imp 10081 89
= 9991 275
= 9995 275
imp 10084 602
imp 10083 10085
imp 10082 10086
= 2989 1983
imp 10088 89
all 10089
imp 10090 89
+ 343 245
= 10092 820
+ 10023 127
= 10094 820
imp 10095 204
imp 10093 10096
imp 10091 10097
all 10098
= 3023 1397
imp 10100 89
all 10101
imp 10102 89
+ 1984 275
= 10104 296
imp 10105 10039
imp 10103 10106
all 10107
all 10108
spec 10059 112 10070
spec 10109 17 10110
spec 10099 5 10111
spec 10087 1 10112
mp 863 10113 1881
mp 865 10114 1881
mp 868 10115 1881
mp 204 10078 10116
subst 1185 5 1 10117 8141
subst 1659 1 5 10118 2493
refl 9976
law 10120
subst 9997 5 1 10119 10121
= 1 10010
refl 867
law 10124
subst 10123 867 245 1881 10125
subst 9993 867 9976 10122 10126
subst 9992 245 9976 10127 1881
mp 9977 9989 10128
mp 9975 1881 10129
intro 10130
gen 10131
mp 9974 1881 10132
intro 10133
dne 10134
mp 37 1881 10135
intro 10136
gen 10137
mp 885 1881 10138
intro 10139
dne 10140
intro 10141
mp 893 1881 1881
intro 10143
intro 10144
mp 895 1881 10145
intro 10146
dne 10147
mp 893 10142 10148
intro 10149
mp 624 1881 1881
intro 10151
intro 10152
mp 895 1881 10153
intro 10154
dne 10155
mp 624 10150 10156
intro 10157
mp 896 10158 1881
intro 10159
mp 886 1881 1881
intro 10161
intro 10162
mp 888 1881 10163
intro 10164
dne 10165
mp 886 10160 10166
intro 10167
mp 881 1881 1881
intro 10169
intro 10170
mp 888 1881 10171
intro 10172
dne 10173
mp 881 10168 10174
intro 10175
mp 889 10176 1881
intro 10177
intro 10178
gen 10179
gen 10180
gen 10181
gen 10182
mp 902 9972 10183
intro 10184
s 9991
+ 10186 1
= 10187 9991
imp 10188 89
all 10189
imp 10190 89
spec 181 864 1881
+ 10010 1
= 10193 9991
imp 10194 89
all 10195
imp 10196 89
= 10187 10010
imp 10198 89
all 10199
imp 10200 89
* 342 112
+ 10202 245
s 10203
+ 10204 1
* 342 17
+ 10206 127
= 10205 10207
imp 10208 89
all 10209
imp 10210 89
+ 10207 1
= 10212 5
imp 10213 89
all 10214
imp 10215 89
= 10205 5
imp 10217 89
all 10218
imp 10219 89
imp 10216 10220
imp 10211 10221
* 1983 127
+ 10223 275
s 10224
+ 10225 1
= 10226 17
imp 10227 89
all 10228
imp 10229 89
= 10226 5
imp 10231 89
all 10232
imp 10233 89
imp 108 10234
imp 10230 10235
all 10236
s 864
spec 125 10238 1881
spec 10237 867 10239
spec 10222 864 10240
+ 9990 859
+ 10242 1
= 10243 10010
imp 10244 89
all 10245
imp 10246 89
= 10187 10242
imp 10248 89
all 10249
imp 10250 89
+ 10202 342
= 10205 10252
imp 10253 89
all 10254
imp 10255 89
+ 10252 1
= 10257 5
imp 10258 89
all 10259
imp 10260 89
imp 10261 10220
imp 10256 10262
+ 434 433
spec 10237 10264 10239
spec 10263 867 10265
+ 9990 433
+ 10267 1
= 10268 10242
imp 10269 89
all 10270
imp 10271 89
= 10187 10267
imp 10273 89
all 10274
imp 10275 89
+ 10202 859
= 10205 10277
imp 10278 89
all 10279
imp 10280 89
+ 10277 1
= 10282 5
imp 10283 89
all 10284
imp 10285 89
imp 10286 10220
imp 10281 10287
+ 434 233
spec 10237 10289 10239
spec 10288 10264 10290
= 10238 10289
= 10186 1
imp 10293 10220
spec 110 10238 1881
spec 10294 10289 10295
= 1 10267
addS 434 112
law 10298
refl 10289
law 10300
subst 10297 10289 10238 10299 10301
mp 10292 10296 10302
mp 10276 10291 10303
+ 9990 1
= 10305 9990
imp 10306 89
all 10307
imp 10308 89
+ 10202 1
= 10310 10202
imp 10311 89
all 10312
imp 10313 89
+ 10202 5
= 10282 10315
imp 10316 89
all 10317
imp 10318 89
imp 3645 10319
imp 10314 10320
+ 10223 1
= 10322 10223
imp 10323 89
all 10324
imp 10325 89
+ 10223 17
+ 10327 1
+ 10223 5
= 10328 10329
imp 10330 89
all 10331
imp 10332 89
imp 108 10333
imp 10326 10334
all 10335
+ 8273 1
= 10337 112
imp 10338 89
all 10339
imp 10340 89
+ 8273 17
+ 10342 1
= 10343 135
imp 10344 89
all 10345
imp 10346 89
imp 108 10347
imp 10341 10348
all 10349
all 10350
spec 144 434 1881
spec 10351 434 10352
spec 10336 233 10353
spec 10321 433 10354
spec 92 434 1881
mp 10309 10355 10356
mp 863 10357 1881
mp 10272 10304 10358
mp 10251 10266 10359
+ 1117 1
= 10361 10010
imp 10362 89
all 10363
imp 10364 89
= 10243 1117
imp 10366 89
all 10367
imp 10368 89
= 10257 10206
imp 10370 89
all 10371
imp 10372 89
+ 10206 1
= 10374 5
imp 10375 89
all 10376
imp 10377 89
imp 10378 10261
imp 10373 10379
+ 10223 1983
+ 10381 1
= 10382 17
imp 10383 89
all 10384
imp 10385 89
= 10382 5
imp 10387 89
all 10388
imp 10389 89
imp 108 10390
imp 10386 10391
all 10392
spec 125 10264 1881
spec 10393 866 10394
spec 10380 867 10395
* 859 168
+ 10397 1
= 10398 1117
imp 10399 89
all 10400
imp 10401 89
= 10243 10397
imp 10403 89
all 10404
imp 10405 89
* 342 233
= 10257 10407
imp 10408 89
all 10409
imp 10410 89
+ 10407 1
= 10412 5
imp 10413 89
all 10414
imp 10415 89
imp 10416 10261
imp 10411 10417
* 433 6
spec 10393 10419 10394
spec 10418 866 10420
= 10264 10419
= 10242 1
imp 10423 10261
spec 110 10264 1881
spec 10424 10419 10425
= 1 10397
mulS 433 5
law 10428
refl 10419
law 10430
subst 10427 10419 10264 10429 10431
mp 10422 10426 10432
mp 10406 10421 10433
= 2022 859
imp 10435 89
all 10436
imp 10437 89
= 2989 342
imp 10439 89
all 10440
imp 10441 89
= 10412 343
imp 10443 89
all 10444
imp 10445 89
imp 6745 10446
imp 10442 10447
= 3023 1983
imp 10449 89
all 10450
imp 10451 89
* 1983 17
+ 10453 1
= 10454 1984
imp 10455 89
all 10456
imp 10457 89
imp 108 10458
imp 10452 10459
all 10460
= 3799 112
imp 10462 89
all 10463
imp 10464 89
* 1397 17
+ 10466 1
= 10467 148
imp 10468 89
all 10469
imp 10470 89
imp 108 10471
imp 10465 10472
all 10473
all 10474
spec 157 433 1881
spec 10475 433 10476
spec 10461 6 10477
spec 10448 1 10478
spec 92 433 1881
mp 10438 10479 10480
mp 186 10481 1881
mp 10402 10434 10482
mp 10369 10396 10483
= 867 867
spec 10363 17 1881
mp 10485 10486 10125
intro 10487
mp 10365 10484 10488
mp 10247 10360 10489
mp 10201 10241 10490
= 867 864
= 10010 1
imp 10493 10216
spec 110 867 1881
spec 10494 864 10495
= 1 9991
refl 864
law 10498
subst 10497 864 245 1881 10499
subst 10493 245 864 10500 1881
mp 10492 10496 10501
mp 10197 10491 10502
mp 10191 10192 10503
intro 10504
imp 204 89
spec 561 1 1881
spec 560 5 10507
mp 10506 10508 1881
mp 186 10505 10509
intro 10510
dne 10511
intro 10512
intro 10513
intro 10514
gen 10515
gen 10516
gen 10517
gen 10518
gen 10519
gen 10520
mp 877 10185 10521
intro 10522
+ 5 309
= 10524 127
spec 9402 309 1881
* 5 240
+ 17 10527
= 10528 1
= 25 42
spec 15 5 1881
spec 10530 309 10531
subst 10529 310 127 9947 10532
mp 10525 10526 10533
intro 10534
mp 9404 1881 10535
intro 10536
gen 10537
mp 313 9940 10538
intro 10539
dne 10540
intro 10541
gen 10542
gen 10543
gen 10544
gen 10545
mp 858 10523 10546
intro 10547
* 4070 1
* 2122 17
s 10550
= 10549 10551
imp 10552 89
all 10553
imp 10554 89
imp 7700 10555
all 10556
imp 10557 89
all 10558
imp 204 689
imp 571 10560
all 10561
* 6 275
s 10563
* 10564 1
* 3197 17
s 10566
= 10565 10567
imp 10568 89
all 10569
imp 10570 89
imp 740 10571
all 10572
imp 10573 89
all 10574
imp 10575 89
imp 10562 10576
imp 681 10577
spec 757 17 1881
spec 10578 5 10579
mp 795 10580 1881
mp 802 10581 1881
= 5 2128
imp 10583 89
all 10584
imp 10585 89
imp 10586 89
imp 2126 10587
imp 10588 89
imp 974 8898
imp 413 10590
all 10591
all 10592
imp 10593 89
imp 10589 10594
imp 10595 89
imp 10596 89
all 10597
imp 10598 89
s 9942
* 239 245
+ 10601 17
* 10600 10602
+ 245 10603
= 10604 247
imp 10605 89
all 10606
imp 10607 89
imp 10608 89
imp 244 10609
imp 10610 89
* 2181 112
s 10612
* 2180 820
+ 10614 127
* 10613 10615
+ 820 10616
= 10617 822
imp 10618 89
all 10619
imp 10620 89
imp 10621 89
imp 819 10622
imp 10623 89
imp 829 10624
imp 813 10625
all 10626
all 10627
imp 10628 89
imp 10611 10629
imp 10630 89
s 639
* 303 127
+ 10633 5
* 10632 10634
+ 127 10635
spec 10597 10636 1881
= 25 239
imp 10638 89
all 10639
imp 10640 89
imp 121 7711
spec 175 5 1881
spec 10642 303 10643
= 128 239
imp 10645 89
all 10646
imp 10647 89
= 25 127
imp 10649 89
all 10650
imp 10651 89
= 113 245
imp 10653 89
all 10654
imp 10655 89
imp 7064 121
imp 10656 10657
= 128 17
imp 10659 89
all 10660
imp 10661 89
imp 108 930
imp 10662 10663
all 10664
spec 125 5 1881
spec 10665 112 10666
spec 10658 303 10667
mp 10652 10668 1881
+ 3140 1
= 10670 239
imp 10671 89
all 10672
imp 10673 89
= 128 3140
imp 10675 89
all 10676
imp 10677 89
* 51 245
= 1494 10679
imp 10680 89
all 10681
imp 10682 89
+ 10679 1
= 10684 5
imp 10685 89
all 10686
imp 10687 89
imp 10688 7064
imp 10683 10689
= 289 17
imp 10691 89
all 10692
imp 10693 89
imp 108 8701
imp 10694 10695
all 10696
spec 125 112 1881
spec 10697 3117 10698
spec 10690 303 10699
= 112 3117
imp 9613 7064
spec 110 112 1881
spec 10702 3117 10703
= 1 3140
spec 56 112 1881
refl 3117
law 10707
subst 10705 3117 112 10706 10708
mp 10701 10704 10709
mp 10678 10700 10710
= 128 127
imp 10712 89
all 10713
imp 10714 89
= 538 233
imp 10716 89
all 10717
imp 10718 89
= 538 433
imp 10720 89
all 10721
imp 10722 89
= 10684 434
imp 10724 89
all 10725
imp 10726 89
imp 7064 10727
imp 10723 10728
= 538 859
imp 10730 89
all 10731
imp 10732 89
+ 3155 1
= 10734 1117
imp 10735 89
all 10736
imp 10737 89
imp 108 10738
imp 10733 10739
all 10740
= 10734 148
imp 10742 89
all 10743
imp 10744 89
imp 108 10745
imp 795 10746
all 10747
all 10748
spec 157 51 1881
spec 10749 168 10750
spec 10741 112 10751
spec 10729 112 10752
spec 566 17 1881
mp 10719 10753 10754
spec 92 112 1881
mp 10715 10755 10756
mp 10674 10711 10757
mp 10648 10669 10758
mp 10641 10644 10759
mp 244 1881 10760
* 1 10634
+ 10762 127
* 10763 304
+ 10764 5
= 10636 10765
spec 10606 10763 1881
s 772
* 10768 10602
+ 245 10769
* 1 10602
+ 10771 245
* 10772 240
+ 10773 17
= 10770 10774
s 9816
* 2121 275
+ 10777 5
* 10776 10778
+ 275 10779
* 1 10778
+ 10781 275
* 10782 2122
+ 10783 5
= 10780 10784
all 10785
s 9835
* 2180 17
+ 10788 5
* 10787 10789
+ 17 10790
* 1 10789
+ 10792 17
* 10793 2181
+ 10794 5
= 10791 10795
all 10796
all 10797
spec 770 303 1881
spec 10798 127 10799
spec 10786 5 10800
spec 10775 1 10801
mp 10766 10767 10802
intro 10803
mp 10608 10761 10804
intro 10805
mp 10611 1881 10806
= 9882 10616
imp 10808 89
all 10809
imp 10810 89
* 2240 1
= 10812 5
imp 10813 89
all 10814
imp 10815 89
+ 296 5
= 10817 2246
imp 10818 89
all 10819
imp 10820 89
imp 10821 89
imp 2244 10822
imp 10823 89
imp 10816 10824
imp 2253 10825
+ 10777 112
* 10551 10827
= 169 8450
imp 10829 89
all 10830
imp 10831 89
+ 8455 17
= 370 10833
imp 10834 89
all 10835
imp 10836 89
imp 10837 89
imp 10832 10838
imp 10839 89
* 8450 1
= 10841 5
imp 10842 89
all 10843
imp 10844 89
+ 370 5
= 10846 10833
imp 10847 89
all 10848
imp 10849 89
imp 10850 89
imp 10832 10851
imp 10852 89
imp 10845 10853
imp 10840 10854
all 10855
* 3341 1
= 10857 5
imp 10858 89
all 10859
imp 10860 89
+ 1428 5
= 10862 3347
imp 10863 89
all 10864
imp 10865 89
imp 10866 89
imp 3345 10867
imp 10868 89
imp 10861 10869
imp 3354 10870
all 10871
all 10872
= 318 247
imp 10874 89
all 10875
imp 10876 89
imp 10877 89
imp 244 10878
imp 10879 89
+ 318 5
= 10881 247
imp 10882 89
all 10883
imp 10884 89
imp 10885 89
imp 244 10886
imp 10887 89
imp 776 10888
imp 10880 10889
all 10890
all 10891
all 10892
spec 790 275 1881
spec 10893 245 10894
spec 10873 5 10895
spec 10856 1 10896
spec 10826 10828 10897
mp 829 10898 1881
= 9882 10613
imp 10900 89
all 10901
imp 10902 89
* 342 820
s 10904
* 10905 127
s 10906
= 10812 10907
imp 10908 89
all 10909
imp 10910 89
* 10907 5
= 10812 10912
imp 10913 89
all 10914
imp 10915 89
imp 10911 10916
= 10841 17
imp 10918 89
all 10919
imp 10920 89
= 10841 69
imp 10922 89
all 10923
imp 10924 89
imp 10921 10925
all 10926
spec 590 4070 1881
spec 10927 10551 10928
spec 10917 10827 10929
= 7 275
imp 10931 89
all 10932
imp 10933 89
* 6 820
s 10935
* 10936 1
= 10937 10907
imp 10938 89
all 10939
imp 10940 89
imp 10934 10941
spec 10942 5 1881
mp 813 10943 1881
mp 10903 10930 10944
mp 10811 10899 10945
intro 10946
intro 10947
gen 10948
gen 10949
mp 10628 10807 10950
intro 10951
mp 10631 10637 10952
intro 10953
mp 10599 1881 10954
intro 10955
gen 10956
mp 10559 10582 10957
intro 10958
dne 10959
intro 10960
intro 10961
intro 10962
gen 10963
gen 10964
gen 10965
gen 10966
mp 853 10548 10967
intro 10968
mp 244 1881 1881
intro 10970
intro 10971
mp 253 1881 10972
intro 10973
dne 10974
mp 244 1881 10975
mp 251 1881 1881
intro 10977
intro 10978
mp 253 1881 10979
intro 10980
dne 10981
= 2418 2128
imp 10983 89
all 10984
imp 10985 89
= 9816 17
imp 10987 89
all 10988
+ 2186 127
= 2399 10990
imp 10991 89
all 10992
imp 10993 89
* 8 2122
+ 10995 112
= 2418 10996
spec 10992 8 1881
* 18 2181
+ 10999 127
= 8951 11000
* 5 2122
+ 11002 112
refl 275
law 11004
subst 4848 275 11003 1881 11005
* 17 2181
+ 11007 127
+ 11008 1
= 11009 11000
* 2181 5
= 1 11011
refl 9816
law 11013
subst 11012 9816 17 1881 11014
subst 3750 17 9816 11015 3752
+ 11008 11011
= 11017 1
* 127 245
* 1 11019
* 1 245
* 5 11019
+ 501 112
+ 11022 11023
+ 5 11024
+ 11021 11025
+ 11020 11026
+ 1 11027
= 1 11000
= 11000 1
+ 11022 501
+ 5 11031
+ 11021 11032
+ 11020 11033
+ 1 11034
+ 11035 112
* 245 275
* 5 11037
* 17 11037
* 17 275
+ 11039 11040
+ 17 11041
+ 6322 11042
+ 11038 11043
+ 5 11044
+ 11045 127
= 11046 1
+ 11034 112
+ 1 11048
+ 11044 127
+ 5 11050
= 11051 8
= 11050 1
+ 11033 112
+ 11020 11054
+ 11043 127
+ 11038 11056
+ 11038 1
= 11057 11058
= 11056 1
+ 11032 112
+ 11021 11061
+ 11042 127
+ 6322 11063
+ 6322 1
= 11064 11065
= 11063 1
+ 11031 112
+ 5 11068
+ 11041 127
+ 17 11070
= 11071 25
+ 11041 1
+ 11040 1
+ 11039 11074
= 11073 11075
* 275 820
* 112 11077
+ 11078 5
+ 11079 1
+ 11078 8
= 11080 11081
all 11082
spec 23 11022 1881
spec 11083 501 11084
spec 11076 112 11085
refl 11069
law 11087
subst 11072 11068 11024 11086 11088
+ 11042 1
+ 17 11073
= 11090 11091
+ 112 8
= 159 11093
all 11094
spec 23 5 1881
spec 11095 11031 11096
spec 11092 112 11097
subst 11067 11069 11025 11089 11098
refl 11062
law 11100
subst 11066 11061 11025 11099 11101
+ 11043 1
+ 6322 11090
= 11103 11104
* 17 820
+ 11106 5
+ 11107 1
+ 11106 8
= 11108 11109
all 11110
spec 23 11021 1881
spec 11111 11032 11112
spec 11105 112 11113
subst 11060 11062 11026 11102 11114
refl 11055
law 11116
subst 11059 11054 11026 11115 11117
+ 11044 1
+ 11038 11103
= 11119 11120
* 17 11077
+ 11122 5
+ 11123 1
+ 11122 8
= 11124 11125
all 11126
spec 23 11020 1881
spec 11127 11033 11128
spec 11121 112 11129
subst 11053 11055 11027 11118 11130
refl 11049
law 11132
subst 11052 11048 11027 11131 11133
+ 11045 1
+ 5 11119
= 11135 11136
spec 23 1 1881
spec 22 11034 11138
spec 11137 112 11139
subst 11047 11049 11028 11134 11140
= 11000 9978
= 10999 1
+ 11019 245
+ 51 11144
* 13 11145
+ 5 17
+ 11037 275
+ 51 11148
* 11147 11149
= 11150 1
+ 11020 11021
+ 1 11152
+ 11153 11032
+ 11038 6322
+ 5 11155
+ 11156 11042
= 11157 1
+ 11152 11032
+ 1 11159
+ 11155 11042
+ 5 11161
= 11162 8
+ 11155 1
+ 11038 11065
= 11164 11165
spec 11127 11021 11128
spec 11166 11032 11167
refl 11160
law 11169
subst 11163 11159 11034 11168 11170
+ 11156 1
+ 5 11164
= 11172 11173
spec 22 11152 11138
spec 11174 11032 11175
subst 11158 11160 11035 11171 11176
* 1 11145
* 5 11145
+ 11178 11179
* 5 11149
* 17 11149
+ 11181 11182
= 11183 1
+ 11153 11179
+ 11156 11182
= 11186 11172
= 11182 1
* 5 51
* 5 11144
+ 11189 11190
* 17 51
* 17 11148
+ 11192 11193
= 11194 1
+ 5 11190
+ 17 11193
= 11197 25
+ 11037 1
* 17 11199
+ 11039 70
= 11200 11201
* 112 8
+ 148 461
= 11203 11204
all 11205
spec 74 5 1881
spec 11206 11019 11207
spec 11202 245 11208
refl 11196
law 11210
subst 11198 11190 11031 11209 11211
+ 1 11193
= 11194 11213
spec 53 5 1881
refl 11191
law 11216
subst 11214 11189 5 11215 11217
subst 11195 11196 11032 11212 11218
* 17 538
+ 11192 70
= 11220 11221
spec 11206 51 11207
spec 11222 11144 11223
subst 11188 11191 11032 11219 11224
refl 11185
law 11226
subst 11187 11179 11032 11225 11227
+ 1 11182
= 11183 11229
= 11181 1
* 1 11144
+ 52 11232
* 5 11148
+ 11189 11234
= 11235 1
+ 1 11232
+ 5 11234
= 11238 8
* 5 11199
+ 11038 59
= 11240 11241
spec 74 1 1881
spec 73 11019 11243
spec 11242 245 11244
refl 11237
law 11246
subst 11239 11232 11152 11245 11247
+ 1 11234
= 11235 11249
spec 53 1 1881
refl 11233
law 11252
subst 11250 52 1 11251 11253
subst 11236 11237 11153 11248 11254
* 5 538
+ 11189 59
= 11256 11257
spec 73 51 11243
spec 11258 11144 11259
subst 11231 11233 11153 11255 11260
refl 11180
law 11262
subst 11230 11178 11153 11261 11263
subst 11184 11185 11154 11228 11264
* 11147 1
+ 59 70
= 11266 11267
spec 80 1 1881
spec 79 5 11269
spec 11268 11145 11270
subst 11151 11180 11154 11265 11271
subst 11151 11154 11035 11177 11272
* 13 2122
* 11147 2181
= 11275 11266
= 2181 1
+ 11144 51
+ 11148 51
= 11279 1
+ 51 245
+ 11019 11281
+ 11037 538
+ 51 11199
= 11283 11284
+ 11077 8
+ 11077 1
+ 5 11287
= 11286 11288
all 11289
spec 34 11019 1881
spec 11290 51 11291
spec 11285 245 11292
+ 245 51
+ 11019 11294
+ 275 51
+ 11037 11296
= 11297 11199
+ 1 275
= 289 11299
spec 15 245 1881
spec 11300 51 11301
refl 11295
law 11303
subst 11298 11294 11281 11302 11304
+ 11148 1
+ 11037 289
= 11306 11307
+ 11077 5
+ 11309 1
= 11310 11286
all 11311
spec 23 11019 1881
spec 11312 245 11313
spec 11308 51 11314
subst 11280 11295 11282 11305 11315
subst 11280 11282 11145 11293 11316
s 11144
= 1 11279
+ 11144 0
s 11320
+ 11148 0
s 11322
= 11323 193
add0 11144
law 11325
refl 11321
law 11327
subst 11324 11320 11144 11326 11328
addS 11144 0
law 11330
subst 11280 11321 11318 11329 11331
refl 11278
law 11333
subst 11319 11278 11318 11332 11334
= 2181 193
= 2180 1
+ 51 127
* 11338 245
* 11281 275
= 11340 1
+ 245 11019
spec 11300 11019 11301
+ 10679 11019
* 51 275
+ 11345 11037
+ 1 11037
= 11346 11347
spec 56 245 1881
refl 11344
law 11350
subst 11348 10679 245 11349 11351
* 11281 1
+ 55 1540
= 11353 11354
+ 51 5
* 11356 1
+ 55 59
= 11357 11358
all 11359
spec 80 51 1881
spec 11360 127 11361
spec 11355 245 11362
subst 11341 11344 11342 11352 11363
subst 11341 11342 11144 11343 11364
= 2180 7360
= 859 1
+ 127 51
= 1494 9982
spec 15 127 1881
spec 11369 51 11370
= 1 11294
= 11294 1
+ 127 0
s 11374
+ 245 0
s 11376
= 11377 193
add0 127
law 11379
refl 11375
law 11381
subst 11378 11374 127 11380 11382
addS 127 0
law 11384
subst 11373 11375 433 11383 11385
refl 11368
law 11387
subst 11372 11368 433 11386 11388
subst 11367 11368 11338 11371 11389
refl 2121
law 11391
subst 11366 433 11338 11390 11392
subst 11337 11339 11144 11365 11393
refl 2122
law 11395
subst 11336 2121 11144 11394 11396
subst 11277 11318 11278 11335 11397
subst 11277 11278 11145 11317 11398
refl 11274
law 11400
subst 11276 2122 11145 11399 11401
= 10999 2186
spec 10530 1 10531
refl 10995
law 11405
subst 11403 8 13 11404 11406
subst 11143 11274 11146 11402 11407
subst 11143 11146 11035 11273 11408
refl 10996
law 11410
subst 11142 10995 11035 11409 11411
subst 11030 11036 11028 11141 11412
subst 11029 10996 11028 11413 11411
+ 11025 11153
+ 11040 127
+ 11039 11416
+ 17 11417
+ 11418 11156
= 11419 1
+ 11021 11024
+ 11020 11421
+ 1 11422
+ 5 11423
+ 6322 11417
+ 11038 11425
+ 5 11426
+ 17 11427
= 11428 1
+ 5 11422
+ 1 11430
+ 17 11426
+ 5 11432
= 11433 8
= 11432 1
+ 5 11421
+ 11020 11436
+ 17 11425
+ 11038 11438
= 11439 11058
+ 17 11065
+ 6322 25
= 11441 11442
+ 5 113
= 11093 11444
all 11445
spec 34 5 1881
spec 11446 11021 11447
spec 11443 11024 11448
refl 11437
law 11450
subst 11440 11436 11026 11449 11451
+ 17 11058
+ 11038 25
= 11453 11454
spec 11446 11020 11447
spec 11455 11421 11456
subst 11435 11437 11027 11452 11457
refl 11431
law 11459
subst 11434 11430 11027 11458 11460
spec 11446 1 11447
spec 32 11422 11462
subst 11429 11431 11028 11461 11463
+ 11024 11153
+ 5 11465
+ 11417 11156
+ 17 11467
= 11468 25
= 11467 1
+ 11021 11023
+ 11020 11471
+ 1 11472
+ 11022 11473
+ 6322 11416
+ 11038 11475
+ 5 11476
+ 11039 11477
= 11478 1
+ 11022 11472
+ 1 11480
+ 11039 11476
+ 5 11482
= 11483 8
= 11482 1
+ 11022 11471
+ 11020 11486
+ 11039 11475
+ 11038 11488
= 11489 11058
+ 11039 11065
+ 11039 1
+ 6322 11492
= 11491 11493
+ 11078 1
+ 5 11495
= 11081 11496
all 11497
spec 34 11022 1881
spec 11498 11021 11499
spec 11494 11023 11500
refl 11487
law 11502
subst 11490 11486 11421 11501 11503
+ 11039 11058
+ 11038 11492
= 11505 11506
spec 11498 11020 11499
spec 11507 11471 11508
subst 11485 11487 11422 11504 11509
refl 11481
law 11511
subst 11484 11480 11422 11510 11512
+ 11039 8
+ 5 11492
= 11514 11515
spec 11498 1 11499
spec 11516 11472 11517
subst 11479 11481 11423 11513 11518
+ 11023 11153
+ 11022 11520
+ 11416 11156
+ 11039 11522
= 11523 11492
= 11522 1
+ 11021 112
+ 11020 11526
+ 1 11527
+ 501 11528
+ 6322 127
+ 11038 11530
+ 5 11531
+ 11040 11532
= 11533 1
+ 501 11527
+ 1 11535
+ 11040 11531
+ 5 11537
= 11538 8
= 11537 1
+ 501 11526
+ 11020 11541
+ 11040 11530
+ 11038 11543
= 11544 11058
+ 11040 11065
+ 6322 11074
= 11546 11547
+ 6417 8
+ 6417 1
+ 5 11550
= 11549 11551
all 11552
spec 34 501 1881
spec 11553 11021 11554
spec 11548 112 11555
refl 11542
law 11557
subst 11545 11541 11471 11556 11558
+ 11040 11058
+ 11038 11074
= 11560 11561
spec 11553 11020 11554
spec 11562 11526 11563
subst 11540 11542 11472 11559 11564
refl 11536
law 11566
subst 11539 11535 11472 11565 11567
+ 11040 8
+ 5 11074
= 11569 11570
spec 11553 1 11554
spec 11571 11527 11572
subst 11534 11536 11473 11568 11573
+ 112 11153
+ 501 11575
+ 127 11156
+ 11040 11577
= 11578 11074
= 11577 1
+ 112 11152
+ 1 11581
+ 127 11155
+ 5 11583
= 11584 8
= 11583 1
+ 112 11021
+ 11020 11587
+ 127 6322
+ 11038 11589
= 11590 11058
= 128 9978
spec 15 112 1881
spec 11592 11021 11593
refl 11588
law 11595
subst 11591 11587 11526 11594 11596
+ 127 11058
+ 11038 128
= 11598 11599
+ 245 8
+ 5 1494
= 11601 11602
all 11603
spec 34 112 1881
spec 11604 11020 11605
spec 11600 11021 11606
subst 11586 11588 11527 11597 11607
refl 11582
law 11609
subst 11585 11581 11527 11608 11610
+ 127 8
+ 5 128
= 11612 11613
spec 11604 1 11605
spec 11614 11152 11615
subst 11580 11582 11528 11611 11616
refl 11576
law 11618
subst 11579 11575 11528 11617 11619
+ 11416 1
+ 11040 128
= 11621 11622
+ 6417 5
+ 11624 1
= 11625 11549
all 11626
spec 23 501 1881
spec 11627 112 11628
spec 11623 11153 11629
subst 11525 11576 11529 11620 11630
subst 11525 11529 11473 11574 11631
refl 11521
law 11633
subst 11524 11520 11473 11632 11634
+ 11417 1
+ 11039 11621
= 11636 11637
spec 11083 11023 11084
spec 11638 11153 11639
subst 11470 11521 11474 11635 11640
subst 11470 11474 11423 11519 11641
refl 11466
law 11643
subst 11469 11465 11423 11642 11644
+ 11418 1
+ 17 11636
= 11646 11647
spec 11095 11024 11096
spec 11648 11153 11649
subst 11420 11466 11424 11645 11650
subst 11420 11424 11028 11464 11651
+ 11025 9816
+ 11418 11011
= 11654 11646
= 11011 1
* 11145 1
* 11149 5
= 11658 1
* 11144 1
+ 55 11660
* 11148 5
+ 218 11662
= 11663 1
+ 1 11660
+ 5 11662
= 11666 8
= 11662 1
* 11019 1
+ 11669 1540
* 11037 5
+ 11671 5031
= 11672 1
+ 11020 1540
+ 11038 5031
= 11675 11058
= 383 7360
spec 66 245 1881
spec 11677 1 11678
refl 11674
law 11680
subst 11676 1540 11021 11679 11681
+ 1 5031
= 11672 11683
= 11671 1
* 127 11021
* 245 6322
= 11687 1
* 1 127
* 11689 245
* 501 1
* 5 1540
= 11691 11692
spec 85 127 7474
spec 11693 245 11694
* 1156 245
* 5001 275
= 11697 7360
= 1540 11021
spec 66 127 1881
spec 11699 1 11700
refl 11696
law 11702
subst 11698 1156 11689 11701 11703
= 1 11697
* 5001 1
* 245 59
= 11706 11707
* 5031 1
* 275 59
= 11709 11710
all 11711
spec 86 127 1881
spec 11712 1 11713
spec 11708 245 11714
subst 11705 11696 11686 11715 11703
subst 11688 11696 11690 11704 11716
subst 11688 11690 11020 11695 11717
* 127 1540
* 245 5031
= 11720 1540
refl 11719
law 11722
subst 11721 1540 11021 11679 11723
* 11037 1
* 245 383
= 11725 11726
spec 11712 245 11713
spec 11727 1 11728
subst 11685 11719 11686 11724 11729
subst 11685 11686 11020 11718 11730
refl 11670
law 11732
subst 11684 11669 11020 11731 11733
subst 11673 11674 11152 11682 11734
* 11148 1
+ 11725 383
= 11736 11737
* 11309 1
* 11077 1
+ 11740 59
= 11739 11741
all 11742
spec 80 11019 1881
spec 11743 245 11744
spec 11738 1 11745
subst 11668 11670 11152 11735 11746
refl 11665
law 11748
subst 11667 11660 11152 11747 11749
+ 1 11662
= 11663 11751
refl 11661
law 11753
subst 11752 55 1 6855 11754
subst 11664 11665 11153 11750 11755
* 11149 1
+ 55 11736
= 11757 11758
spec 11360 11144 11361
spec 11759 1 11760
subst 11659 11661 11153 11756 11761
= 11011 64
subst 11763 2122 11145 11399 11014
subst 11656 11657 11153 11762 11764
refl 11653
law 11766
subst 11655 9816 11153 11765 11767
+ 1 11011
= 11017 11769
= 11008 1
= 11008 9978
= 11007 1
= 11007 70
refl 11002
law 11775
subst 11774 2122 11145 11399 11776
subst 11773 11179 11032 11225 11777
refl 11003
law 11779
subst 11772 11002 11032 11778 11780
subst 11771 11061 11025 11099 11781
+ 11003 9816
refl 11783
law 11784
subst 11770 11003 11025 11782 11785
subst 11018 11653 11415 11768 11786
subst 11018 11415 11028 11652 11787
subst 11018 11028 10996 11414 11788
subst 11010 9816 17 11016 11789
subst 11001 11003 275 11006 11790
mp 10997 10998 11791
intro 11792
mp 10994 1881 11793
intro 11794
gen 11795
mp 10989 1881 11796
intro 11797
dne 11798
mp 10986 1881 11799
intro 11800
gen 11801
mp 250 10982 11802
intro 11803
dne 11804
mp 781 10976 11805
intro 11806
intro 11807
intro 11808
gen 11809
gen 11810
gen 11811
gen 11812
gen 11813
mp 791 10969 11814
intro 11815
* 127 112
+ 11817 17
* 435 11818
+ 112 11819
= 11820 1
* 5 112
* 1 11822
* 17 112
* 1 11824
* 112 112
* 17 11826
* 1 11827
+ 17 11824
+ 5 11829
+ 11828 11830
+ 11825 11831
+ 11823 11832
+ 64 11833
* 5 11818
+ 11835 112
* 11836 433
+ 11837 17
= 1 11838
= 11838 1
+ 11828 11829
+ 11825 11841
+ 11823 11842
+ 64 11843
+ 11844 5
* 5 7810
* 112 127
* 5 11847
* 127 127
* 112 11849
* 5 11850
+ 112 11847
+ 11851 11852
+ 11848 11853
+ 11846 11854
+ 7449 11855
+ 11856 17
= 11857 1
+ 11843 5
+ 64 11859
+ 11855 17
+ 7449 11861
+ 7449 1
= 11862 11863
= 11861 1
+ 11842 5
+ 11823 11866
+ 11854 17
+ 11846 11868
+ 11846 1
= 11869 11870
= 11868 1
+ 11841 5
+ 11825 11873
+ 11853 17
+ 11848 11875
+ 11848 1
= 11876 11877
= 11875 1
+ 11829 5
+ 11828 11880
+ 11852 17
+ 11851 11882
+ 11851 1
= 11883 11884
= 11882 1
+ 5 11824
+ 17 11887
+ 112 25
+ 17 113
= 11889 11890
all 11614
spec 34 17 1881
spec 11892 5 11893
spec 11891 11824 11894
+ 11824 5
+ 17 11896
+ 11847 17
+ 112 11898
= 11899 113
+ 11847 1
+ 1 11847
= 11901 11902
spec 15 11824 1881
spec 11903 5 11904
refl 11897
law 11906
subst 11900 11896 11887 11905 11907
+ 11852 1
+ 112 11901
= 11909 11910
+ 8766 1
= 11912 11612
all 11913
spec 23 17 1881
spec 11914 11824 11915
spec 11911 5 11916
subst 11886 11897 11888 11908 11917
subst 11886 11888 11830 11895 11918
refl 11881
law 11920
subst 11885 11880 11830 11919 11921
+ 11853 1
+ 11851 11909
= 11923 11924
* 245 245
* 127 11926
* 17 11927
+ 11928 5
+ 11929 1
+ 11928 8
= 11930 11931
all 11932
spec 23 11828 1881
spec 11933 11829 11934
spec 11925 5 11935
subst 11879 11881 11831 11922 11936
refl 11874
law 11938
subst 11878 11873 11831 11937 11939
+ 11854 1
+ 11848 11923
= 11941 11942
* 17 11019
+ 11944 5
+ 11945 1
+ 11944 8
= 11946 11947
all 11948
spec 23 11825 1881
spec 11949 11841 11950
spec 11943 5 11951
subst 11872 11874 11832 11940 11952
refl 11867
law 11954
subst 11871 11866 11832 11953 11955
+ 11855 1
+ 11846 11941
= 11957 11958
* 17 1069
+ 11960 5
+ 11961 1
+ 11960 8
= 11962 11963
all 11964
spec 23 11823 1881
spec 11965 11842 11966
spec 11959 5 11967
subst 11865 11867 11833 11956 11968
refl 11860
law 11970
subst 11864 11859 11833 11969 11971
+ 11856 1
+ 7449 11957
= 11973 11974
+ 11896 1
+ 11824 8
= 11976 11977
all 11978
spec 23 64 1881
spec 11979 11843 11980
spec 11975 5 11981
subst 11858 11860 11834 11972 11982
= 11838 42
= 11837 1
+ 11825 17
+ 64 11986
+ 51 112
* 11987 11988
+ 11848 112
+ 7449 11990
* 11991 11338
= 11992 1
+ 64 11823
+ 11994 11842
+ 7449 11846
+ 11996 1
+ 7449 11870
= 11997 11998
spec 11979 11823 11980
spec 11999 11842 12000
* 64 11988
* 11986 11988
+ 12002 12003
* 7449 11338
* 11990 11338
+ 12005 12006
= 12007 1
+ 11994 12003
+ 11996 12006
= 12010 11997
= 12006 1
+ 11825 11828
+ 12013 11829
+ 11848 11851
+ 12015 1
+ 11848 11884
= 12016 12017
spec 11949 11828 11950
spec 12018 11829 12019
* 11825 11988
* 17 11988
+ 12021 12022
* 11848 11338
* 112 11338
+ 12024 12025
= 12026 1
+ 12013 12022
+ 12015 12025
= 12029 12016
= 12025 1
+ 11192 11824
* 112 51
+ 12033 11847
= 12034 11902
spec 53 17 1881
refl 12032
law 12037
subst 12035 11192 17 12036 12038
* 112 538
+ 12033 461
= 12040 12041
* 127 8
+ 4705 1156
= 12043 12044
all 12045
spec 74 17 1881
spec 12046 51 12047
spec 12042 112 12048
subst 12031 12032 11829 12039 12049
refl 12028
law 12051
subst 12030 12022 11829 12050 12052
+ 1 12025
= 12026 12054
= 12024 1
* 11825 51
* 11825 112
+ 12057 12058
* 11848 51
* 11848 127
+ 12060 12061
= 12062 1
+ 11825 12058
+ 11848 12061
= 12065 11877
= 12061 1
* 11824 112
* 1 12068
* 11847 127
* 5 12070
= 12071 59
* 11847 1
* 112 1156
= 12073 12074
* 4705 1
* 127 59
= 12076 12077
all 12078
spec 86 17 1881
spec 12079 112 12080
spec 12075 112 12081
refl 12069
law 12083
subst 12072 12068 11827 12082 12084
* 11848 1
* 5 12073
= 12086 12087
spec 85 11824 7474
spec 12088 112 12089
subst 12067 12069 11828 12085 12090
refl 12064
law 12092
subst 12066 12058 11828 12091 12093
+ 1 12061
= 12062 12095
spec 53 11825 1881
refl 12059
law 12098
subst 12096 12057 11825 12097 12099
subst 12063 12064 12013 12094 12100
* 11848 538
+ 12060 12086
= 12102 12103
* 11944 8
* 11944 5
* 11944 1
+ 12106 12107
= 12105 12108
all 12109
spec 74 11825 1881
spec 12110 51 12111
spec 12104 112 12112
subst 12056 12059 12013 12101 12113
refl 12023
law 12115
subst 12055 12021 12013 12114 12116
subst 12027 12028 12014 12053 12117
* 11990 1
+ 12086 461
= 12119 12120
* 11945 1
+ 12107 59
= 12122 12123
all 12124
spec 80 11825 1881
spec 12125 17 12126
spec 12121 11988 12127
subst 12012 12023 12014 12118 12128
subst 12012 12014 11842 12020 12129
refl 12009
law 12131
subst 12011 12003 11842 12130 12132
+ 1 12006
= 12007 12134
= 12005 1
* 64 51
* 64 112
+ 12137 12138
* 7449 51
* 7449 127
+ 12140 12141
= 12142 1
+ 64 12138
+ 7449 12141
= 12145 11863
* 7449 1
* 5 70
= 12147 12148
spec 85 5 7474
spec 12149 112 12150
refl 12144
law 12152
subst 12146 12138 11823 12151 12153
+ 1 12141
= 12142 12155
spec 53 64 1881
refl 12139
law 12158
subst 12156 12137 64 12157 12159
subst 12143 12144 11994 12154 12160
* 7449 538
+ 12140 12147
= 12162 12163
* 11824 8
* 11824 5
* 11824 1
+ 12166 12167
= 12165 12168
all 12169
spec 74 64 1881
spec 12170 51 12171
spec 12164 112 12172
subst 12136 12139 11994 12161 12173
refl 12004
law 12175
subst 12135 12002 11994 12174 12176
subst 12008 12009 11995 12133 12177
* 11991 1
+ 12147 12119
= 12179 12180
* 11896 1
+ 12167 59
= 12182 12183
all 12184
spec 80 64 1881
spec 12185 11986 12186
spec 12181 11988 12187
subst 11993 12004 11995 12178 12188
subst 11993 11995 11844 12001 12189
* 11987 233
* 11991 433
= 12192 12179
= 433 1
+ 112 51
spec 11592 51 11593
= 1 11368
= 11368 1
+ 112 0
s 12199
= 11375 193
add0 112
law 12202
refl 12200
law 12204
subst 12201 12199 112 12203 12205
addS 112 0
law 12207
subst 12198 12200 233 12206 12208
refl 12195
law 12210
subst 12197 12195 233 12209 12211
subst 12194 12195 11988 12196 12212
refl 12191
law 12214
subst 12193 233 11988 12213 12215
* 1 433
= 11837 12217
= 11836 1
+ 64 11825
+ 12220 17
+ 7449 11848
+ 12222 1
+ 7449 11877
= 12223 12224
spec 11979 11825 11980
spec 12225 17 12226
= 11836 8951
= 11835 1
* 1 11887
* 5 25
+ 7449 59
= 12231 12232
spec 73 5 11243
spec 12233 11824 12234
= 11835 59
= 11818 1
= 11818 42
= 1156 11689
spec 66 112 1881
spec 12239 17 12240
refl 760
law 12242
subst 12238 670 11824 12241 12243
subst 12237 11896 11887 11905 12244
refl 763
law 12246
subst 12236 760 11887 12245 12247
subst 12229 12230 12220 12235 12248
refl 764
law 12250
subst 12228 763 12220 12249 12251
subst 12219 12221 11987 12227 12252
refl 765
law 12254
subst 12218 764 11987 12253 12255
subst 11985 12191 11989 12216 12256
subst 11985 11989 11844 12190 12257
refl 766
law 12259
subst 11984 765 11844 12258 12260
subst 11840 11845 11834 11983 12261
subst 11839 766 11834 12262 12260
+ 11828 11887
+ 11825 12264
+ 11823 12265
+ 64 12266
+ 17 12267
+ 17 11847
+ 11851 12269
+ 11848 12270
+ 11846 12271
+ 7449 12272
+ 112 12273
= 12274 1
+ 17 12266
+ 64 12276
+ 112 12272
+ 7449 12278
= 12279 11863
= 12278 1
+ 17 12265
+ 11823 12282
+ 112 12271
+ 11846 12284
= 12285 11870
= 12284 1
+ 17 12264
+ 11825 12288
+ 112 12270
+ 11848 12290
= 12291 11877
= 12290 1
+ 11828 11888
+ 112 12269
+ 11851 12295
= 12296 11884
refl 12294
law 12298
subst 12297 11888 11830 11895 12299
+ 112 11884
+ 11851 113
= 12301 12302
spec 11892 11828 11893
spec 12303 11887 12304
subst 12293 12294 11831 12300 12305
refl 12289
law 12307
subst 12292 12288 11831 12306 12308
+ 112 11877
+ 11848 113
= 12310 12311
spec 11892 11825 11893
spec 12312 12264 12313
subst 12287 12289 11832 12309 12314
refl 12283
law 12316
subst 12286 12282 11832 12315 12317
+ 112 11870
+ 11846 113
= 12319 12320
spec 11892 11823 11893
spec 12321 12265 12322
subst 12281 12283 11833 12318 12323
refl 12277
law 12325
subst 12280 12276 11833 12324 12326
+ 112 11863
+ 7449 113
= 12328 12329
spec 11892 64 11893
spec 12330 12266 12331
subst 12275 12277 11834 12327 12332
= 11820 113
= 11819 1
* 1 112
+ 1 12336
+ 51 12337
* 12338 11887
* 5 127
+ 5 12340
+ 51 12341
* 12342 12269
= 12343 1
+ 11823 12013
+ 64 12345
+ 11887 12346
+ 11846 12015
+ 7449 12348
+ 12269 12349
= 12350 1
+ 11828 11824
+ 11825 12352
+ 11823 12353
+ 64 12354
+ 5 12355
+ 11851 11847
+ 11848 12357
+ 11846 12358
+ 7449 12359
+ 17 12360
= 12361 1
+ 5 12354
+ 64 12363
+ 17 12359
+ 7449 12365
= 12366 11863
= 12365 1
+ 5 12353
+ 11823 12369
+ 17 12358
+ 11846 12371
= 12372 11870
= 12371 1
+ 5 12352
+ 11825 12375
+ 17 12357
+ 11848 12377
= 12378 11877
+ 17 11884
+ 11851 25
= 12380 12381
spec 11446 11828 11447
spec 12382 11824 12383
refl 12376
law 12385
subst 12379 12375 12264 12384 12386
+ 17 11877
+ 11848 25
= 12388 12389
spec 11446 11825 11447
spec 12390 12352 12391
subst 12374 12376 12265 12387 12392
refl 12370
law 12394
subst 12373 12369 12265 12393 12395
+ 17 11870
+ 11846 25
= 12397 12398
spec 11446 11823 11447
spec 12399 12353 12400
subst 12368 12370 12266 12396 12401
refl 12364
law 12403
subst 12367 12363 12266 12402 12404
+ 17 11863
+ 7449 25
= 12406 12407
spec 11446 64 11447
spec 12408 12354 12409
subst 12362 12364 12267 12405 12410
+ 11824 12346
+ 5 12412
+ 11847 12349
+ 17 12414
= 12415 25
= 12414 1
+ 11824 12345
+ 64 12418
+ 11847 12348
+ 7449 12420
= 12421 11863
= 12420 1
+ 11824 12013
+ 11823 12424
+ 11847 12015
+ 11846 12426
= 12427 11870
= 12426 1
+ 11824 11828
+ 11825 12430
+ 11847 11851
+ 11848 12432
= 12433 11877
spec 11903 11828 11904
refl 12431
law 12436
subst 12434 12430 12352 12435 12437
+ 11847 11877
+ 11848 11901
= 12439 12440
+ 11019 8
+ 11019 1
+ 5 12443
= 12442 12444
all 12445
spec 34 11824 1881
spec 12446 11825 12447
spec 12441 11828 12448
subst 12429 12431 12353 12438 12449
refl 12425
law 12451
subst 12428 12424 12353 12450 12452
+ 11847 11870
+ 11846 11901
= 12454 12455
spec 12446 11823 12447
spec 12456 12013 12457
subst 12423 12425 12354 12453 12458
refl 12419
law 12460
subst 12422 12418 12354 12459 12461
+ 11847 11863
+ 7449 11901
= 12463 12464
spec 12446 64 12447
spec 12465 12345 12466
subst 12417 12419 12355 12462 12467
refl 12413
law 12469
subst 12416 12412 12355 12468 12470
+ 12269 1
+ 17 11901
= 12472 12473
spec 11095 11824 11096
spec 12474 12346 12475
subst 12351 12413 12356 12471 12476
subst 12351 12356 12267 12411 12477
* 51 11887
* 12337 11887
+ 12479 12480
* 51 12269
* 12341 12269
+ 12482 12483
= 12484 1
+ 11887 12480
+ 12269 12483
= 12487 12472
= 12483 1
+ 11823 11828
+ 12220 12490
+ 11846 11851
+ 12222 12492
= 12493 1
+ 11825 12490
+ 64 12495
+ 11848 12492
+ 7449 12497
= 12498 11863
+ 11848 11870
+ 11846 11877
= 12500 12501
+ 11944 1
+ 5 12503
= 11947 12504
all 12505
spec 34 11825 1881
spec 12506 11823 12507
spec 12502 11828 12508
refl 12496
law 12510
subst 12499 12495 12345 12509 12511
spec 12225 12490 12226
subst 12494 12496 12346 12512 12513
* 12336 11887
+ 12230 12515
* 5 12269
* 12340 12269
+ 12517 12518
= 12519 1
+ 12220 12515
+ 12222 12518
= 12522 12223
= 12518 1
* 12336 5
* 12336 11824
+ 12525 12526
* 12340 17
* 12340 11847
+ 12528 12529
= 12530 1
+ 11823 12526
+ 11846 12529
= 12533 11870
= 12529 1
* 112 11824
* 1 12536
* 127 11847
* 5 12538
= 12539 59
= 12538 1
* 670 112
* 11817 127
= 12543 11689
refl 12542
law 12545
subst 12544 670 11824 12241 12546
= 1 12543
* 11817 1
* 127 461
= 12549 12550
all 11708
spec 86 112 1881
spec 12552 17 12553
spec 12551 112 12554
subst 12548 12542 12536 12555 12546
subst 12541 12542 12068 12547 12556
subst 12541 12068 11827 12082 12557
refl 12537
law 12559
subst 12540 12536 11827 12558 12560
* 12340 1
* 5 1156
= 12562 12563
spec 85 112 7474
spec 12564 11824 12565
subst 12535 12537 11828 12561 12566
refl 12532
law 12568
subst 12534 12526 11828 12567 12569
+ 1 12529
= 12530 12571
= 12528 1
* 1 148
* 5 146
= 12575 59
spec 12239 5 12240
refl 12574
law 12578
subst 12576 148 11822 12577 12579
spec 12564 5 12565
subst 12573 12574 11823 12580 12581
refl 12527
law 12583
subst 12572 12525 11823 12582 12584
subst 12531 12532 12490 12570 12585
* 12340 25
+ 12528 12562
= 12587 12588
* 17 245
* 12590 8
* 12590 5
* 12590 1
+ 12592 12593
= 12591 12594
all 12595
spec 74 12336 1881
spec 12596 5 12597
spec 12589 11824 12598
subst 12524 12527 12490 12586 12599
refl 12521
law 12601
subst 12523 12515 12490 12600 12602
+ 1 12518
= 12519 12604
refl 12516
law 12606
subst 12605 12230 12220 12235 12607
subst 12520 12521 12491 12603 12608
* 12341 1
+ 59 12562
= 12610 12611
spec 79 12336 11269
spec 12612 11887 12613
subst 12489 12516 12491 12609 12614
subst 12489 12491 12346 12514 12615
refl 12486
law 12617
subst 12488 12480 12346 12616 12618
+ 1 12483
= 12484 12620
= 12482 1
* 51 11824
+ 218 12623
* 51 11847
+ 3155 12625
= 12626 1
+ 5 12623
+ 17 12625
= 12629 25
spec 56 11824 1881
refl 12628
law 12632
subst 12630 12623 11824 12631 12633
+ 1 12625
= 12626 12635
spec 56 5 1881
refl 12624
law 12638
subst 12636 218 5 12637 12639
subst 12627 12628 11887 12634 12640
* 51 25
+ 3155 55
= 12642 12643
* 51 8
+ 218 55
= 12645 12646
all 12647
spec 74 51 1881
spec 12648 5 12649
spec 12644 11824 12650
subst 12622 12624 11887 12641 12651
refl 12481
law 12653
subst 12621 12479 11887 12652 12654
subst 12485 12486 12347 12619 12655
* 12342 1
+ 55 12610
= 12657 12658
spec 11360 12337 11361
spec 12659 11887 12660
subst 12344 12481 12347 12656 12661
subst 12344 12347 12267 12478 12662
* 12338 760
* 12342 11818
= 12665 12657
refl 12664
law 12667
subst 12666 760 11887 12245 12668
* 1 11818
= 11819 12670
= 435 1
+ 12337 51
+ 12341 51
= 12674 1
+ 51 12336
+ 1 12676
+ 5 538
+ 51 8
= 12678 12679
spec 34 1 1881
spec 33 51 12681
spec 12680 12336 12682
+ 12336 51
+ 1 12684
+ 12340 51
+ 5 12686
= 12687 8
+ 12340 1
+ 1 12340
= 12689 12690
spec 15 12336 1881
spec 12691 51 12692
refl 12685
law 12694
subst 12688 12684 12676 12693 12695
+ 12341 1
+ 5 12689
= 12697 12698
spec 22 12336 11138
spec 12699 51 12700
subst 12675 12685 12677 12696 12701
subst 12675 12677 12338 12683 12702
s 12337
= 1 12674
+ 12337 0
s 12706
+ 12341 0
s 12708
= 12709 193
add0 12337
law 12711
refl 12707
law 12713
subst 12710 12706 12337 12712 12714
addS 12337 0
law 12716
subst 12675 12707 12704 12715 12717
refl 12673
law 12719
subst 12705 12673 12704 12718 12720
= 435 193
= 434 1
* 11988 1
* 11338 5
= 12725 1
+ 55 461
+ 218 4705
= 12728 1
+ 1 461
+ 5 4705
= 12731 8
spec 12239 1 12240
refl 12730
law 12734
subst 12732 461 12336 12733 12735
+ 1 4705
= 12728 12737
refl 12727
law 12739
subst 12738 55 1 6855 12740
subst 12729 12730 12337 12736 12741
* 11338 1
+ 55 1156
= 12743 12744
spec 11360 112 11361
spec 12745 1 12746
subst 12726 12727 12337 12742 12747
= 434 64
refl 625
law 12750
subst 12749 233 11988 12213 12751
subst 12723 12724 12337 12748 12752
refl 759
law 12754
subst 12722 625 12337 12753 12755
subst 12672 12704 12673 12721 12756
subst 12672 12673 12338 12703 12757
refl 761
law 12759
subst 12671 759 12338 12758 12760
subst 12335 12664 12339 12669 12761
subst 12335 12339 12267 12663 12762
refl 762
law 12764
subst 12334 761 12267 12763 12765
subst 11821 12268 11834 12333 12766
subst 11821 11834 766 12263 12767
gen 12768
gen 12769
gen 12770
gen 12771
mp 771 11816 12772
intro 12773
imp 740 10555
all 12775
imp 12776 89
all 12777
imp 12778 89
imp 204 12779
all 12780
spec 12780 1 1881
mp 92 12782 7100
intro 12783
imp 624 10555
all 12785
imp 12786 89
all 12787
imp 12788 89
imp 559 12789
imp 12780 12790
all 12791
imp 6731 749
all 12793
imp 12794 89
all 12795
imp 12796 89
imp 97 12797
ind 12780
* 6 112
s 12800
* 12801 1
* 304 0
s 12803
= 12802 12804
imp 12805 89
all 12806
imp 12807 89
imp 6731 12808
all 12809
spec 12795 0 1881
mp 12810 12811 6759
intro 12812
intro 12813
mp 12798 12799 12814
spec 9779 5 9780
mp 102 12816 9782
mp 559 12817 1881
mp 204 1881 12818
= 7 433
imp 12820 89
all 12821
imp 12822 89
* 2181 17
s 12824
= 10565 12825
imp 12826 89
all 12827
imp 12828 89
imp 12823 12829
all 12830
imp 12831 89
all 12832
imp 12833 89
* 701 5
= 12835 10776
imp 12836 89
all 12837
imp 12838 89
imp 12839 89
all 12840
= 113 112
imp 12842 89
all 12843
imp 12844 89
* 815 5
= 12846 10787
imp 12847 89
all 12848
imp 12849 89
imp 12850 89
all 12851
imp 12852 89
imp 7700 12853
imp 10715 12854
imp 9285 12855
imp 9282 12856
imp 8836 4735
imp 571 12858
all 12859
* 961 5
s 10812
= 12861 12862
imp 12863 89
all 12864
imp 12865 89
imp 12866 89
all 12867
imp 12868 89
imp 559 12869
imp 9404 12870
imp 12860 12871
imp 9323 12872
all 12873
= 538 820
imp 12875 89
all 12876
imp 12877 89
imp 685 4847
imp 571 12879
all 12880
* 993 5
* 8549 1
s 12883
= 12882 12884
imp 12885 89
all 12886
imp 12887 89
imp 12888 89
all 12889
imp 12890 89
imp 559 12891
imp 696 12892
imp 12881 12893
imp 12878 12894
all 12895
all 12896
spec 717 112 1881
spec 12897 17 12898
spec 12874 17 12899
spec 12857 5 12900
mp 681 12901 1881
mp 692 12902 1881
spec 92 17 1881
mp 12845 12903 12904
mp 1014 12905 1881
= 7 859
imp 12907 89
all 12908
imp 12909 89
* 10905 17
s 12911
= 10937 12912
imp 12913 89
all 12914
imp 12915 89
imp 12910 12916
all 12917
imp 12918 89
all 12919
imp 12920 89
= 7 342
imp 12922 89
all 12923
imp 12924 89
* 9529 1
* 9560 17
s 12927
= 12926 12928
imp 12929 89
all 12930
imp 12931 89
imp 12925 12932
all 12933
imp 12934 89
all 12935
imp 12936 89
* 127 12912
+ 12938 17
* 10905 12939
s 12940
= 10937 12941
imp 12942 89
all 12943
imp 12944 89
imp 12910 12945
all 12946
* 17 10776
+ 12948 1
spec 12935 12949 1881
* 993 1
= 12951 5
imp 12952 89
all 12953
imp 12954 89
s 11011
* 10613 12956
* 112 12956
+ 12958 5
* 2181 12959
s 12960
= 1 12941
* 10905 1
s 12963
* 127 12964
+ 12965 1
* 10905 12966
s 12967
* 10907 12964
= 12968 12969
* 9560 1
s 12971
* 5 12972
+ 12973 1
* 9560 12974
s 12975
* 9560 5
s 12977
* 12978 12972
= 12976 12979
all 12980
spec 728 2181 1881
spec 12981 112 12982
spec 12970 5 12983
refl 12961
law 12985
subst 12962 12961 12957 12984 12986
imp 1487 89
* 10907 12912
= 10937 12989
imp 12990 89
all 12991
imp 12992 89
* 9560 245
s 12994
= 12951 12995
imp 12996 89
all 12997
imp 12998 89
* 12995 5
= 12951 13000
imp 13001 89
all 13002
imp 13003 89
imp 12999 13004
= 10857 17
imp 13006 89
all 13007
imp 13008 89
= 10857 69
imp 13010 89
all 13011
imp 13012 89
imp 13009 13013
all 13014
* 193 275
s 13016
spec 590 13017 1881
spec 13015 10613 13018
spec 13005 12956 13019
= 12926 12995
imp 13021 89
all 13022
imp 13023 89
imp 10934 13024
spec 13025 1 1881
spec 210 1 1881
spec 209 127 13027
spec 495 1 1881
spec 494 127 13029
mp 12910 13030 1881
mp 8694 13028 13031
mp 12988 13032 1881
mp 7069 13026 13033
mp 10941 13020 13034
mp 12993 1881 13035
intro 13036
* 9560 112
s 13038
* 12995 13039
= 12926 13040
imp 13041 89
all 13042
imp 13043 89
subst 1659 1 127 1881 2493
* 342 296
s 13046
* 13047 1
= 13048 5
imp 13049 89
all 13050
imp 13051 89
* 12956 10613
= 1 12989
* 10907 1
* 1 10907
= 13055 13056
spec 66 10613 1881
spec 13057 12956 13058
refl 12957
law 13060
subst 13054 12957 13053 13059 13061
* 8519 1
= 13063 12912
imp 13064 89
all 13065
imp 13066 89
= 13048 13039
imp 13068 89
all 13069
imp 13070 89
* 13039 5
= 13048 13072
imp 13073 89
all 13074
imp 13075 89
imp 13071 13076
* 1983 370
s 13078
* 13079 1
= 13080 17
imp 13081 89
all 13082
imp 13083 89
= 13080 69
imp 13085 89
all 13086
imp 13087 89
imp 13084 13088
all 13089
spec 590 8490 1881
spec 13090 12956 13091
spec 13077 10613 13092
* 8490 17
= 13094 12956
spec 13065 17 1881
mp 13095 13096 1881
intro 13097
mp 13067 13093 13098
subst 13052 13053 12957 13062 13099
subst 13044 127 1 13045 13100
mp 12993 1881 13101
intro 13102
mp 12988 13037 13103
intro 13104
dne 13105
subst 12955 12957 12961 12987 13106
intro 13107
gen 13108
mp 12947 12950 13109
intro 13110
mp 12937 1881 13111
intro 13112
gen 13113
mp 12838 1881 13114
intro 13115
dne 13116
mp 12921 1881 13117
intro 13118
gen 13119
mp 12841 12906 13120
intro 13121
dne 13122
mp 12834 1881 13123
intro 13124
gen 13125
mp 12778 12819 13126
intro 13127
dne 13128
intro 13129
intro 13130
gen 13131
mp 12792 12815 13132
mp 12781 12784 13133
intro 13134
intro 13135
gen 13136
gen 13137
mp 758 12774 13138
intro 13139
* 17 1580
+ 13141 5
* 112 13142
s 13143
= 13144 1
* 17 17
* 5 13146
* 1 13147
+ 6384 7449
+ 13148 13149
+ 51 13150
s 670
* 13152 1580
= 1 13153
= 13153 1
+ 51 7449
+ 51 6384
* 13156 13157
+ 51 11824
+ 51 11822
* 13159 13160
= 13161 1
+ 13148 7449
+ 13157 13163
* 5 11827
+ 13165 11824
+ 13160 13166
= 13167 1
+ 6384 13163
+ 51 13169
+ 11822 13166
+ 51 13171
= 13172 538
+ 13165 1
+ 11822 13174
+ 11822 1
+ 13165 13176
= 13175 13177
+ 7810 8
+ 7810 1
+ 5 13180
= 13179 13181
all 13182
spec 34 6384 1881
spec 13183 13148 13184
spec 13178 7449 13185
refl 13170
law 13187
subst 13173 13169 13150 13186 13188
+ 13160 1
+ 51 13176
= 13190 13191
+ 11356 1
= 13193 12679
all 13194
spec 23 51 1881
spec 13195 6384 13196
spec 13192 13163 13197
subst 13168 13170 13151 13189 13198
* 51 13157
* 7449 13157
+ 13200 13201
* 51 13160
* 11824 13160
+ 13203 13204
= 13205 1
+ 13157 13201
+ 13160 13204
= 13208 13190
= 13204 1
+ 7449 13148
+ 11824 1
+ 1 11824
= 13212 13213
spec 15 7449 1881
spec 13214 13148 13215
* 7449 6384
+ 12140 13217
* 11824 51
* 11824 11822
+ 13219 13220
= 13221 1
+ 7449 13217
+ 11824 13220
= 13224 13212
= 13220 1
* 1 13146
* 5 13227
* 5 11826
* 17 13229
= 13230 1
* 64 13146
spec 12149 13146 12150
* 59 13146
* 69 11826
* 1 11826
= 13235 13236
= 70 6384
spec 66 5 1881
spec 13238 1 13239
refl 13234
law 13241
subst 13237 59 64 13240 13242
= 1 13235
* 148 1
* 112 59
= 13245 13246
all 13247
spec 86 5 1881
spec 13248 1 13249
spec 84 13146 13250
subst 13244 13234 13228 13251 13242
subst 13231 13234 13232 13243 13252
subst 13231 13232 13148 13233 13253
* 17 6384
* 5 13255
* 112 11822
* 17 13257
= 13258 70
= 13257 1
* 6384 17
* 11822 1
* 5 461
= 13262 13263
spec 85 17 7474
spec 13264 17 13265
* 70 17
* 148 112
= 13268 12336
= 461 12336
spec 66 17 1881
spec 13270 1 13271
refl 13267
law 13273
subst 13269 70 6384 13272 13274
= 1 13268
spec 12079 1 12080
spec 13247 17 13277
subst 13276 13267 13255 13278 13274
subst 13260 13267 13261 13275 13279
subst 13260 13261 13227 13266 13280
refl 13256
law 13282
subst 13259 13255 13227 13281 13283
* 17 461
= 12167 13285
spec 13248 17 13249
spec 13286 6384 13287
subst 13226 13256 13228 13284 13288
subst 13226 13228 13148 13254 13289
refl 13223
law 13291
subst 13225 13217 13148 13290 13292
+ 1 13220
= 13221 13294
spec 53 7449 1881
refl 13218
law 13297
subst 13295 12140 7449 13296 13298
subst 13222 13223 13211 13293 13299
* 11824 538
+ 13219 12167
= 13301 13302
* 11847 8
* 11847 5
+ 13305 12073
= 13304 13306
all 13307
spec 74 7449 1881
spec 13308 51 13309
spec 13303 6384 13310
subst 13210 13218 13211 13300 13311
subst 13210 13211 13163 13216 13312
refl 13207
law 13314
subst 13209 13201 13163 13313 13315
+ 1 13204
= 13205 13317
= 13203 1
* 51 6384
+ 4250 13320
* 51 11822
+ 4250 13322
= 13323 1
+ 51 13320
+ 51 13322
= 13326 538
spec 56 6384 1881
refl 13325
law 13329
subst 13327 13320 6384 13328 13330
+ 1 13322
= 13323 13332
refl 13321
law 13334
subst 13333 4250 51 4332 13335
subst 13324 13325 13157 13331 13336
* 51 538
+ 4250 55
= 13338 13339
spec 12648 51 12649
spec 13340 6384 13341
subst 13319 13321 13157 13337 13342
refl 13202
law 13344
subst 13318 13200 13157 13343 13345
subst 13206 13207 13164 13316 13346
* 13159 1
+ 55 12167
= 13348 13349
spec 11360 7449 11361
spec 13350 13157 13351
subst 13162 13202 13164 13347 13352
subst 13162 13164 13151 13199 13353
* 13156 719
* 13159 1580
= 13356 13348
= 1580 1
+ 6384 51
+ 1 11822
= 13176 13360
spec 15 6384 1881
spec 13361 51 13362
s 6384
+ 11822 51
= 1 13365
= 13365 1
+ 6384 0
s 13368
+ 11822 0
s 13370
= 13371 193
add0 6384
law 13373
refl 13369
law 13375
subst 13372 13368 6384 13374 13376
addS 6384 0
law 13378
subst 13367 13369 13364 13377 13379
refl 13359
law 13381
subst 13366 13359 13364 13380 13382
= 1580 193
refl 719
law 13385
subst 13384 70 6384 13272 13386
subst 13358 13364 13359 13383 13387
subst 13358 13359 13157 13363 13388
refl 13355
law 13390
subst 13357 719 13157 13389 13391
* 1 1580
= 13153 13393
= 13152 1
+ 7449 51
spec 13214 51 13215
s 7449
+ 11824 51
= 1 13399
= 13399 1
+ 7449 0
s 13402
+ 11824 0
s 13404
= 13405 193
add0 7449
law 13407
refl 13403
law 13409
subst 13406 13402 7449 13408 13410
addS 7449 0
law 13412
subst 13401 13403 13398 13411 13413
refl 13396
law 13415
subst 13400 13396 13398 13414 13416
= 13152 193
spec 13270 5 13271
refl 724
law 13420
subst 13418 69 7449 13419 13421
subst 13395 13398 13396 13417 13422
subst 13395 13396 13156 13397 13423
refl 725
law 13425
subst 13394 724 13156 13424 13426
subst 13155 13355 13158 13392 13427
subst 13155 13158 13151 13354 13428
subst 13154 725 13151 13429 13426
+ 13150 51
+ 11822 11824
+ 13165 13432
+ 13433 51
= 13434 1
+ 51 13149
+ 13148 13436
+ 13165 538
+ 51 13174
= 13438 13439
* 17 11850
+ 13441 8
+ 13441 1
+ 5 13443
= 13442 13444
all 13445
spec 34 13148 1881
spec 13446 51 13447
spec 13440 13149 13448
+ 13149 51
+ 13148 13450
+ 13432 51
+ 13165 13452
= 13453 13174
= 13452 1
+ 6384 13156
+ 11822 538
= 13457 13191
spec 13183 51 13184
spec 13458 7449 13459
+ 6384 13396
+ 11822 13399
= 13462 13176
refl 13461
law 13464
subst 13463 13396 13156 13397 13465
+ 13432 1
+ 11822 13212
= 13467 13468
+ 7810 5
+ 13470 1
= 13471 13179
all 13472
spec 23 6384 1881
spec 13473 7449 13474
spec 13469 51 13475
subst 13455 13461 13456 13466 13476
subst 13455 13456 13436 13460 13477
refl 13451
law 13479
subst 13454 13450 13436 13478 13480
+ 13433 1
+ 13165 13467
= 13482 13483
+ 13441 5
+ 13485 1
= 13486 13442
all 13487
spec 23 13148 1881
spec 13488 13149 13489
spec 13484 51 13490
subst 13435 13451 13437 13481 13491
subst 13435 13437 13151 13449 13492
s 13150
= 1 13434
+ 13150 0
s 13496
+ 13433 0
s 13498
= 13499 193
add0 13150
law 13501
refl 13497
law 13503
subst 13500 13496 13150 13502 13504
addS 13150 0
law 13506
subst 13435 13497 13494 13505 13507
refl 13431
law 13509
subst 13495 13431 13494 13508 13510
= 13144 193
= 13143 1
* 1 7449
+ 13514 5
+ 1 13515
* 17 13516
* 5 11824
+ 13518 17
+ 5 13519
* 112 13520
= 13521 1
* 17 13515
+ 70 13523
* 112 13519
+ 148 13525
= 13526 1
+ 6384 13523
+ 11822 13525
= 13529 13176
= 13525 1
* 17 13514
+ 13532 69
* 112 13518
+ 13534 670
= 13535 1
+ 13148 69
+ 13165 670
= 13538 13174
refl 13537
law 13540
subst 13539 69 7449 13419 13541
+ 1 670
= 13535 13543
= 13534 1
* 17 7449
* 1 13546
* 5 12536
= 13548 59
= 12536 1
* 7449 17
spec 13286 17 13287
* 69 17
= 12542 12336
refl 13553
law 13555
subst 13554 69 7449 13419 13556
= 1 12542
* 670 1
* 112 70
= 13559 13560
spec 12079 5 12080
spec 13561 17 13562
subst 13558 13553 13546 13563 13556
subst 13550 13553 13551 13557 13564
subst 13550 13551 13147 13552 13565
refl 13547
law 13567
subst 13549 13546 13147 13566 13568
* 6384 7449
spec 13264 7449 13265
* 70 7449
* 148 11824
= 13573 11825
refl 13572
law 13575
subst 13574 70 6384 13272 13576
= 1 13573
spec 13247 7449 13277
subst 13578 13572 13532 13579 13576
subst 13545 13572 13570 13577 13580
subst 13545 13570 13547 13571 13581
subst 13545 13547 13148 13569 13582
refl 13533
law 13584
subst 13544 13532 13148 13583 13585
subst 13536 13537 13163 13542 13586
+ 13518 1
* 112 13588
+ 13534 461
= 13589 13590
spec 12046 13514 12047
spec 13591 5 13592
subst 13531 13533 13163 13587 13593
refl 13528
law 13595
subst 13530 13523 13163 13594 13596
+ 1 13525
= 13526 13598
refl 13524
law 13600
subst 13599 70 6384 13272 13601
subst 13527 13528 13169 13597 13602
spec 12046 1 12047
spec 11205 13515 13604
subst 13522 13524 13169 13603 13605
subst 13522 13169 13150 13186 13606
= 13143 461
= 13142 1
+ 13515 1
+ 13519 5
= 13611 1
+ 13514 13
+ 13518 8
+ 5 13588
= 13614 13615
* 17 11847
+ 13617 8
+ 13617 1
+ 5 13619
= 13618 13620
all 13621
spec 34 13514 1881
spec 13622 1 13623
spec 13616 5 13624
+ 13514 8
+ 13518 18
= 13627 13588
refl 13626
law 13629
subst 13628 8 13 11404 13630
+ 13519 1
+ 13518 25
= 13632 13633
+ 13617 5
+ 13635 1
= 13636 13618
all 13637
spec 23 13514 1881
spec 13638 5 13639
spec 13634 1 13640
subst 13612 13626 13613 13631 13641
subst 13612 13613 13516 13625 13642
= 13142 13
= 13141 1
* 5 13157
* 17 13160
= 13647 1
+ 5 13514
spec 10530 13514 10531
* 5 6384
+ 11189 13651
* 17 11822
+ 11192 13653
= 13654 1
+ 5 13651
+ 17 13653
= 13657 25
= 13653 1
* 64 17
spec 12149 17 12150
* 59 17
* 69 112
= 13663 12336
refl 13662
law 13665
subst 13664 59 64 13240 13666
= 1 13663
spec 84 17 13250
subst 13668 13662 13651 13669 13666
subst 13659 13662 13660 13667 13670
subst 13659 13660 13514 13661 13671
refl 13656
law 13673
subst 13658 13651 13514 13672 13674
+ 1 13653
= 13654 13676
refl 13652
law 13678
subst 13677 11189 5 11215 13679
subst 13655 13656 13649 13675 13680
spec 11222 6384 11223
subst 13648 13652 13649 13681 13682
subst 13648 13649 13515 13650 13683
= 13141 70
refl 720
law 13686
subst 13685 719 13157 13389 13687
subst 13645 13646 13515 13684 13688
refl 721
law 13690
subst 13644 720 13515 13689 13691
subst 13609 13610 13516 13643 13692
refl 722
law 13694
subst 13608 721 13516 13693 13695
subst 13513 13517 13150 13607 13696
refl 723
law 13698
subst 13512 722 13150 13697 13699
subst 13145 13494 13431 13511 13700
subst 13145 13431 13151 13493 13701
subst 13145 13151 725 13430 13702
gen 13703
gen 13704
gen 13705
mp 729 13140 13706
intro 13707
* 3197 5
* 8490 1
s 13710
= 13709 13711
imp 13712 89
all 13713
imp 13714 89
imp 13715 89
all 13716
imp 13717 89
= 58 245
imp 13719 89
all 13720
spec 9284 193 1881
spec 566 1 1881
mp 566 13722 13723
= 113 127
imp 13725 89
all 13726
imp 13727 89
imp 930 186
imp 9134 13729
spec 6748 17 6749
spec 13730 112 13731
+ 193 5
= 13733 17
spec 738 5 1881
+ 6 17
= 13736 1
+ 51 13
+ 168 5
= 1 13739
= 13739 1
+ 51 17
+ 13742 5
= 13743 1
+ 51 18
= 13745 538
refl 12679
law 13747
subst 13746 8 13 11404 13748
+ 13742 1
+ 51 25
= 13750 13751
spec 13195 5 13196
spec 13752 1 13753
subst 13744 12679 13738 13749 13754
= 13739 13
= 168 1
spec 10530 51 10531
+ 17 51
= 1 13759
= 13759 1
+ 17 0
s 13762
= 13763 193
add0 5
law 13765
refl 6972
law 13767
subst 13764 6971 5 13766 13768
addS 5 0
law 13770
subst 13761 6972 6 13769 13771
refl 6967
law 13773
subst 13760 6967 6 13772 13774
subst 13757 6967 11356 13758 13775
refl 7
law 13777
subst 13756 6 11356 13776 13778
subst 13741 13193 13738 13755 13779
subst 13740 7 13738 13780 13778
+ 538 5
spec 13195 1 13196
spec 13194 5 13783
= 13736 42
refl 13733
law 13786
subst 13785 193 538 6992 13787
subst 13737 13782 13738 13784 13788
subst 13737 13738 7 13781 13789
subst 13737 7 17 1881 13790
mp 13734 13735 13791
intro 13792
mp 740 13732 13793
mp 13728 13794 1881
mp 7700 13724 13795
* 3216 5
s 13063
= 13797 13798
imp 13799 89
all 13800
imp 13801 89
imp 13802 89
all 13803
imp 13804 89
* 3197 1
* 3196 3196
* 3196 13807
s 13808
= 13806 13809
imp 13810 89
all 13811
= 538 3196
imp 13813 89
all 13814
imp 13815 89
spec 668 697 1881
= 538 434
imp 13818 89
all 13819
imp 13820 89
imp 571 13821
imp 10723 13822
spec 578 168 1881
spec 13823 245 13824
mp 10719 13825 10754
mp 9323 13826 1881
mp 13816 13817 13827
* 3278 5
s 13048
= 13829 13830
imp 13831 89
all 13832
imp 13833 89
imp 13834 89
all 13835
imp 13836 89
* 433 17
* 433 3215
* 13838 13839
+ 13840 5
* 3216 13841
= 13842 13798
imp 13843 89
all 13844
imp 13845 89
* 233 5
* 233 3196
* 13847 13848
+ 13849 1
spec 13835 13850 1881
* 3197 13850
* 8490 13849
s 13853
= 13852 13854
spec 13844 13849 1881
= 13842 1
* 3197 13849
+ 13858 13806
* 3216 13840
+ 13860 13797
= 13861 1
+ 13858 13809
* 3215 3215
* 3215 13864
s 13865
+ 13860 13866
= 13867 1
* 814 13849
s 13869
+ 13858 13870
* 2239 13840
s 13872
+ 13860 13873
= 13874 1
+ 3197 814
* 13876 13849
s 13877
+ 3216 2239
* 13879 13840
s 13880
* 1 13840
s 13882
= 13881 13883
= 1 8519
= 8519 1
+ 233 168
* 13887 275
s 13888
+ 433 233
* 13890 820
s 13891
= 13892 1
+ 3196 814
s 13894
= 1 13879
+ 3216 1
+ 3215 1
s 13898
= 13897 13899
spec 11 3196 1881
spec 13900 814 13901
refl 13876
law 13903
subst 13896 13876 13895 13902 13904
= 13892 193
* 13890 1
+ 866 625
= 13907 13908
+ 859 5
* 13910 1
+ 9994 59
= 13911 13912
all 13913
spec 80 233 1881
spec 13914 168 13915
spec 13909 275 13916
refl 13889
law 13918
subst 13906 13888 13894 13917 13919
subst 13893 13895 13876 13905 13920
s 7464
= 8519 13922
+ 233 17
s 13924
= 1 13890
addS 233 17
law 13927
refl 13887
law 13929
subst 13926 13887 13925 13928 13930
= 859 193
+ 433 112
= 1 13933
refl 13924
law 13935
subst 13934 13924 127 1881 13936
refl 433
law 13938
subst 13932 127 13924 13937 13939
subst 11367 13925 13887 13931 13940
refl 8490
law 13942
subst 13923 433 13887 13941 13943
subst 13886 13889 13876 13921 13944
subst 13885 8490 13876 13945 13943
refl 13878
law 13947
subst 13884 13876 8490 13946 13948
+ 13858 13869
s 13950
+ 13860 13872
s 13952
= 13953 193
= 1 13880
* 13879 1
* 3216 1
* 2239 1
+ 13957 13958
= 13956 13959
+ 3278 5
* 13961 1
* 3278 1
+ 13963 59
= 13962 13964
all 13965
spec 80 3197 1881
spec 13966 814 13967
spec 13960 13849 13968
refl 13877
law 13970
subst 13955 13877 13950 13969 13971
refl 13951
law 13973
subst 13954 13950 13877 13972 13974
addS 13858 13869
law 13976
subst 13875 13951 13878 13975 13977
subst 13875 13878 13854 13949 13978
+ 13860 193
= 13867 13980
= 1 13872
= 13872 1
* 168 13847
* 275 13848
* 13984 13985
* 820 13839
* 1 13987
= 13988 13865
* 233 13838
= 1 13990
= 13990 1
* 168 5
* 233 13993
* 233 17
* 433 13995
= 13996 866
refl 13994
law 13998
subst 13997 13993 275 1881 13999
+ 13518 11822
+ 7449 14001
+ 5 14002
= 1 13996
= 13996 1
+ 5 7449
* 11988 14006
* 11338 11829
= 14008 1
+ 14006 14001
+ 11829 1
+ 17 13212
= 14011 14012
spec 11095 7449 11096
spec 14013 14001 14014
* 51 14006
* 112 14006
+ 14016 14017
* 51 11829
* 127 11829
+ 14019 14020
= 14021 1
+ 14006 14017
+ 11829 14020
= 14024 14011
= 14020 1
+ 11822 13518
+ 1 7810
= 13180 14028
spec 15 11822 1881
spec 14029 13518 14030
* 112 7449
+ 148 14032
* 127 11824
+ 146 14034
= 14035 1
+ 11822 14032
+ 7810 14034
= 14038 13180
= 14034 1
* 5 670
* 17 11817
= 14042 70
refl 14041
law 14044
subst 14043 670 11824 12241 14045
* 11822 17
* 7810 1
* 17 1156
= 14048 14049
spec 13248 112 13249
spec 14050 17 14051
* 148 17
* 146 112
= 14054 12336
refl 14053
law 14056
subst 14055 148 11822 12577 14057
= 1 14054
* 146 1
* 127 70
= 14060 14061
spec 12552 5 12553
spec 14062 17 14063
subst 14059 14053 14032 14064 14057
subst 14040 14053 14047 14058 14065
subst 14040 14047 14041 14052 14066
subst 14040 14041 13518 14046 14067
refl 14037
law 14069
subst 14039 14032 13518 14068 14070
+ 1 14034
= 14035 14072
refl 14033
law 14074
subst 14073 148 11822 12577 14075
subst 14036 14037 14027 14071 14076
* 127 25
+ 146 1156
= 14078 14079
* 245 8
+ 5001 1540
= 14081 14082
all 14083
spec 74 112 1881
spec 14084 5 14085
spec 14080 7449 14086
subst 14026 14033 14027 14077 14087
subst 14026 14027 14001 14031 14088
refl 14023
law 14090
subst 14025 14017 14001 14089 14091
+ 1 14020
= 14021 14093
= 14019 1
* 51 7449
+ 218 14096
+ 3155 12623
= 14098 1
+ 5 14096
+ 17 12623
= 14101 25
spec 56 7449 1881
refl 14100
law 14104
subst 14102 14096 7449 14103 14105
+ 1 12623
= 14098 14107
refl 14097
law 14109
subst 14108 218 5 12637 14110
subst 14099 14100 14006 14106 14111
spec 12644 7449 12650
subst 14095 14097 14006 14112 14113
refl 14018
law 14115
subst 14094 14016 14006 14114 14116
subst 14022 14023 14010 14092 14117
spec 12745 14006 12746
subst 14009 14018 14010 14118 14119
subst 14009 14010 14003 14015 14120
* 11988 13993
* 11338 13995
= 14123 12743
= 13995 1
* 13742 5
* 11988 17
= 14127 1
+ 218 69
+ 3155 670
= 14130 1
+ 5 69
+ 17 670
= 14133 25
refl 14132
law 14135
subst 14134 69 7449 13419 14136
= 14130 13543
refl 14129
law 14139
subst 14138 218 5 12637 14140
subst 14131 14132 14006 14137 14141
= 12724 12727
spec 11360 17 11361
spec 14143 5 14144
subst 14128 14129 14006 14142 14145
= 13995 6384
= 233 1
spec 8952 51 8953
= 1 12195
= 12195 1
= 12200 193
add0 17
law 14153
refl 13763
law 14155
subst 14152 13762 17 14154 14156
addS 17 0
law 14158
subst 14151 13763 168 14157 14159
refl 13759
law 14161
subst 14150 13759 168 14160 14162
subst 14148 13759 13742 14149 14163
refl 13993
law 14165
subst 14147 168 13742 14164 14166
subst 14125 14126 14006 14146 14167
refl 14122
law 14169
subst 14124 13993 14006 14168 14170
* 1 13995
= 13996 14172
subst 14173 233 11988 12213 13999
subst 14005 14122 14007 14171 14174
subst 14005 14007 14003 14121 14175
subst 14004 13994 14003 14176 13999
+ 5 11822
* 13742 14178
+ 17 7810
* 11988 14180
= 14181 1
+ 7449 13518
+ 14178 14183
+ 11824 13617
+ 14180 14185
= 14186 1
+ 11822 14183
+ 5 14188
+ 7810 14185
+ 17 14190
= 14191 25
= 14190 1
+ 7449 14027
+ 7810 13617
+ 11824 14195
= 14196 13212
refl 14194
law 14198
subst 14197 14027 14001 14031 14199
+ 7810 13212
+ 11824 13180
= 14201 14202
+ 1069 8
+ 1069 1
+ 5 14205
= 14204 14206
all 14207
spec 34 11822 1881
spec 14208 7449 14209
spec 14203 13518 14210
subst 14193 14194 14002 14200 14211
refl 14189
law 14213
subst 14192 14188 14002 14212 14214
+ 14180 1
+ 17 13180
= 14216 14217
spec 11095 11822 11096
spec 14218 14183 14219
subst 14187 14189 14003 14215 14220
* 51 14178
* 17 14178
+ 14222 14223
* 51 14180
* 112 14180
+ 14225 14226
= 14227 1
+ 14178 14223
+ 14180 14226
= 14230 14216
= 14226 1
+ 69 13653
* 112 7810
+ 670 14234
= 14235 1
+ 7449 13653
+ 11824 14234
= 14238 13212
= 14234 1
* 7449 112
spec 13286 112 13287
* 670 127
= 14243 11689
refl 13663
law 14245
subst 14244 69 7449 13419 14246
= 1 14243
spec 13561 112 13562
subst 14248 13663 13653 14249 14246
subst 14240 13663 14241 14247 14250
subst 14240 14241 13518 14242 14251
refl 14237
law 14253
subst 14239 13653 13518 14252 14254
+ 1 14234
= 14235 14256
refl 14233
law 14258
subst 14257 69 7449 13419 14259
subst 14236 14237 14183 14255 14260
* 112 25
+ 670 461
= 14262 14263
spec 12046 5 12047
spec 14264 11822 14265
subst 14232 14233 14183 14261 14266
refl 14229
law 14268
subst 14231 14223 14183 14267 14269
+ 1 14226
= 14227 14271
= 14225 1
+ 218 13322
* 51 7810
+ 3155 14275
= 14276 1
+ 5 13322
+ 17 14275
= 14279 25
spec 56 11822 1881
refl 14278
law 14282
subst 14280 13322 11822 14281 14283
+ 1 14275
= 14276 14285
refl 14274
law 14287
subst 14286 218 5 12637 14288
subst 14277 14278 14178 14284 14289
spec 12644 11822 12650
subst 14273 14274 14178 14290 14291
refl 14224
law 14293
subst 14272 14222 14178 14292 14294
subst 14228 14229 14184 14270 14295
spec 14143 14178 14144
subst 14182 14224 14184 14296 14297
subst 14182 14184 14003 14221 14298
* 13742 13847
* 11988 13838
= 14301 12724
= 13838 1
* 11988 5
* 11338 17
= 14305 1
+ 218 148
+ 3155 146
= 14308 1
+ 5 148
+ 17 146
= 14311 25
refl 14310
law 14313
subst 14312 148 11822 12577 14314
+ 1 146
= 14308 14316
refl 14307
law 14318
subst 14317 218 5 12637 14319
subst 14309 14310 14178 14315 14320
spec 12745 5 12746
subst 14306 14307 14178 14321 14322
= 13838 6384
refl 13847
law 14325
subst 14324 233 11988 12213 14326
subst 14303 14304 14178 14323 14327
refl 14300
law 14329
subst 14302 13847 14178 14328 14330
* 1 13838
= 13990 14332
refl 13984
law 14334
subst 14333 168 13742 14164 14335
subst 13992 14300 14179 14331 14336
subst 13992 14179 14003 14299 14337
subst 13992 14003 13994 14177 14338
subst 13992 13994 3196 14000 14339
subst 13991 13984 3196 14340 14335
* 3215 1
= 14342 13865
= 1 13987
= 13987 1
* 275 233
* 14346 3196
* 820 433
* 14348 3215
* 1 3215
= 14349 14350
spec 7465 233 7466
refl 14347
law 14353
subst 14351 14346 3196 14352 14354
= 1 14349
* 14348 1
* 820 866
= 14357 14358
spec 7493 233 7494
spec 14359 3196 14360
subst 14356 14347 13985 14361 14354
subst 14345 14347 13807 14355 14362
refl 13985
law 14364
subst 14344 13985 13807 14363 14365
refl 13808
law 14367
subst 14343 13807 13985 14366 14368
subst 13989 3196 13984 14341 14369
* 13838 1
* 2239 14371
* 13990 4788
= 14372 14373
* 8449 59
* 434 4900
= 14375 14376
all 14377
* 9990 59
* 1117 70
= 14379 14380
all 14381
all 14382
spec 676 168 1881
spec 14383 275 14384
spec 14378 13847 14385
spec 14374 13848 14386
subst 13983 13986 13808 14370 14387
refl 13869
law 14389
subst 13982 13869 13808 14388 14390
refl 13863
law 14392
subst 13981 13808 13869 14391 14393
subst 13868 13871 13854 13979 14394
+ 13860 1
= 13861 14396
refl 13859
law 14398
subst 14397 13806 13809 1881 14399
subst 13862 13863 13854 14395 14400
+ 13840 1
* 3216 14402
+ 13860 13957
= 14403 14404
* 3278 8
+ 13829 13963
= 14406 14407
all 14408
spec 74 3197 1881
spec 14409 13849 14410
spec 14405 1 14411
subst 13857 13859 13854 14401 14412
mp 13855 13856 14413
intro 14414
mp 13846 13851 14415
intro 14416
mp 13837 1881 14417
intro 14418
gen 14419
mp 13812 13828 14420
intro 14421
dne 14422
mp 13805 1881 14423
intro 14424
gen 14425
mp 13721 13796 14426
intro 14427
dne 14428
mp 13718 1881 14429
intro 14430
gen 14431
mp 558 1881 14432
intro 14433
dne 14434
intro 14435
intro 14436
intro 14437
intro 14438
gen 14439
gen 14440
gen 14441
gen 14442
mp 718 13708 14443
intro 14444
* 11817 69
= 14446 1
* 112 83
* 112 69
* 127 14449
= 14450 1
* 112 12148
* 146 148
= 1 14453
spec 14062 70 14063
refl 672
law 14456
subst 14454 672 14452 14455 14457
= 14450 1156
= 14449 1
* 17 148
= 1 14461
= 14461 1
= 14461 70
refl 12148
law 14465
subst 14464 70 6384 13272 14466
subst 14463 13651 13514 13672 14467
subst 14462 12148 13514 14468 14466
* 17 64
= 14032 1
* 1 69
= 14041 59
refl 14472
law 14474
subst 14473 69 7449 13419 14475
* 6384 5
spec 13264 5 13265
* 70 5
= 14053 6384
refl 14479
law 14481
subst 14480 70 6384 13272 14482
= 1 14053
spec 13247 5 13277
subst 14484 14479 14470 14485 14482
subst 14471 14479 14477 14483 14486
subst 14471 14477 14472 14478 14487
subst 14471 14472 13514 14476 14488
= 14449 461
refl 83
law 14491
subst 14490 59 64 13240 14492
subst 14460 14470 13514 14489 14493
subst 14460 13514 12148 14469 14494
refl 14448
law 14496
subst 14459 83 12148 14495 14497
subst 14451 14452 672 14458 14498
spec 12551 59 12554
subst 14447 14448 672 14499 14500
gen 14501
gen 14502
gen 14503
gen 14504
mp 677 14445 14505
intro 14506
spec 659 1 1881
mp 571 14508 1881
* 168 1
* 17 13146
s 14511
= 14510 14512
imp 14513 89
all 14514
imp 14515 89
s 59
* 6 14517
= 14518 663
spec 14514 14517 1881
s 64
* 193 14521
* 1 1
* 1 14523
s 14524
= 14522 14525
subst 1185 5 193 1881 8141
* 6 5
s 14528
* 3916 14529
= 14530 1
+ 14523 14524
+ 14523 14532
+ 14523 14533
+ 1 14534
+ 1 14535
+ 1 14536
+ 51 14537
+ 51 14538
* 193 193
* 193 14540
s 14541
* 6 6
* 6 14543
s 14544
= 1 14545
= 14545 1
+ 14538 51
+ 661 662
+ 661 14549
+ 661 14550
+ 5 14551
+ 5 14552
+ 5 14553
+ 51 14554
+ 14555 51
= 14556 1
+ 14537 51
+ 51 14558
+ 14554 51
+ 51 14560
= 14561 538
= 14560 1
+ 51 14536
+ 1 14564
spec 12680 14536 12682
+ 14536 51
+ 1 14567
+ 14553 51
+ 5 14569
= 14570 8
= 14569 1
+ 51 14535
+ 1 14573
spec 12680 14535 12682
+ 14535 51
+ 1 14576
+ 14552 51
+ 5 14578
= 14579 8
= 14578 1
+ 51 14534
+ 1 14582
spec 12680 14534 12682
+ 14534 51
+ 1 14585
+ 14551 51
+ 5 14587
= 14588 8
= 14587 1
+ 51 14533
+ 14523 14591
+ 661 538
+ 661 1
+ 51 14594
= 14593 14595
+ 13146 8
+ 13146 1
+ 5 14598
= 14597 14599
all 14600
spec 34 14523 1881
spec 14601 51 14602
spec 14596 14533 14603
+ 14533 51
+ 14523 14605
+ 14550 51
+ 661 14607
= 14608 14594
= 14607 1
+ 51 14532
+ 14523 14611
spec 14596 14532 14603
+ 14532 51
+ 14523 14614
+ 14549 51
+ 661 14616
= 14617 14594
= 14616 1
+ 51 14524
+ 14523 14620
spec 14596 14524 14603
+ 14524 51
+ 14523 14623
+ 662 51
+ 661 14625
= 14626 14594
+ 662 1
+ 1 662
= 14628 14629
spec 15 14524 1881
spec 14630 51 14631
refl 14624
law 14633
subst 14627 14623 14620 14632 14634
+ 14549 1
+ 661 14628
= 14636 14637
+ 13146 5
+ 14639 1
= 14640 14597
all 14641
spec 23 14523 1881
spec 14642 14524 14643
spec 14638 51 14644
subst 14619 14624 14621 14635 14645
subst 14619 14621 14611 14622 14646
refl 14615
law 14648
subst 14618 14614 14611 14647 14649
+ 14550 1
+ 661 14636
= 14651 14652
spec 14642 14532 14643
spec 14653 51 14654
subst 14610 14615 14612 14650 14655
subst 14610 14612 14591 14613 14656
refl 14606
law 14658
subst 14609 14605 14591 14657 14659
+ 14551 1
+ 661 14651
= 14661 14662
spec 14642 14533 14643
spec 14663 51 14664
subst 14590 14606 14592 14660 14665
subst 14590 14592 14582 14604 14666
refl 14586
law 14668
subst 14589 14585 14582 14667 14669
+ 14552 1
+ 5 14661
= 14671 14672
spec 22 14534 11138
spec 14673 51 14674
subst 14581 14586 14583 14670 14675
subst 14581 14583 14573 14584 14676
refl 14577
law 14678
subst 14580 14576 14573 14677 14679
+ 14553 1
+ 5 14671
= 14681 14682
spec 22 14535 11138
spec 14683 51 14684
subst 14572 14577 14574 14680 14685
subst 14572 14574 14564 14575 14686
refl 14568
law 14688
subst 14571 14567 14564 14687 14689
+ 14554 1
+ 5 14681
= 14691 14692
spec 22 14536 11138
spec 14693 51 14694
subst 14563 14568 14565 14690 14695
subst 14563 14565 14538 14566 14696
refl 14559
law 14698
subst 14562 14558 14538 14697 14699
+ 14555 1
+ 51 14691
= 14701 14702
spec 13195 14537 13196
spec 14703 51 14704
subst 14557 14559 14539 14700 14705
s 14538
= 1 14556
+ 14538 0
s 14709
+ 14555 0
s 14711
= 14712 193
add0 14538
law 14714
refl 14710
law 14716
subst 14713 14709 14538 14715 14717
addS 14538 0
law 14719
subst 14557 14710 14707 14718 14720
refl 14548
law 14722
subst 14708 14548 14707 14721 14723
= 14545 193
= 14544 1
+ 1 14523
+ 1 14727
+ 51 14728
* 538 14729
+ 5 661
+ 5 14731
+ 51 14732
* 11356 14733
= 14734 1
+ 1 14533
+ 14729 14736
+ 5 14550
+ 14733 14738
= 14739 1
+ 14728 14736
+ 51 14741
+ 14732 14738
+ 51 14743
= 14744 538
= 14743 1
+ 14727 14736
+ 1 14747
+ 14731 14738
+ 5 14749
= 14750 8
= 14749 1
+ 14523 14736
+ 1 14753
+ 661 14738
+ 5 14755
= 14756 8
+ 661 8
+ 5 14594
= 14758 14759
spec 14601 1 14602
spec 14760 14533 14761
refl 14754
law 14763
subst 14757 14753 14535 14762 14764
+ 14731 1
= 14766 14759
spec 22 14523 11138
spec 14767 14736 14768
subst 14752 14754 14536 14765 14769
refl 14748
law 14771
subst 14751 14747 14536 14770 14772
+ 14732 1
+ 5 14766
= 14774 14775
spec 22 14727 11138
spec 14776 14736 14777
subst 14746 14748 14537 14773 14778
refl 14742
law 14780
subst 14745 14741 14537 14779 14781
+ 14733 1
+ 51 14774
= 14783 14784
spec 13195 14728 13196
spec 14785 14736 14786
subst 14740 14742 14538 14782 14787
* 51 14729
* 1 14729
+ 14789 14790
* 51 14733
* 5 14733
+ 14792 14793
= 14794 1
+ 14729 14790
+ 14733 14793
= 14797 14783
= 14793 1
* 1 14728
+ 52 14800
* 5 14732
+ 11189 14802
= 14803 1
+ 1 14800
+ 5 14802
= 14806 8
= 14802 1
* 1 14727
+ 14523 14809
* 5 14731
+ 661 14811
= 14812 14594
* 5 8
+ 661 59
= 14814 14815
spec 73 1 11243
spec 14816 14523 14817
refl 14810
law 14819
subst 14813 14809 14532 14818 14820
spec 14816 14727 14817
subst 14808 14810 14533 14821 14822
refl 14805
law 14824
subst 14807 14800 14533 14823 14825
+ 1 14802
= 14803 14827
refl 14801
law 14829
subst 14828 52 1 11251 14830
subst 14804 14805 14736 14826 14831
spec 11258 14728 11259
subst 14799 14801 14736 14832 14833
refl 14796
law 14835
subst 14798 14790 14736 14834 14836
+ 1 14793
= 14794 14838
= 14792 1
* 51 14728
+ 4250 14841
* 51 14732
+ 4250 14843
= 14844 1
+ 51 14841
+ 51 14843
= 14847 538
= 14843 1
* 51 14727
+ 55 14850
* 51 14731
+ 218 14852
= 14853 1
+ 1 14850
+ 5 14852
= 14856 8
= 14852 1
* 51 14523
+ 55 14859
* 51 661
+ 218 14861
= 14862 1
+ 1 14859
+ 5 14861
= 14865 8
spec 56 14523 1881
refl 14864
law 14868
subst 14866 14859 14523 14867 14869
+ 1 14861
= 14862 14871
refl 14860
law 14873
subst 14872 55 1 6855 14874
subst 14863 14864 14727 14870 14875
spec 12648 1 12649
spec 12647 14523 14877
subst 14858 14860 14727 14876 14878
refl 14855
law 14880
subst 14857 14850 14727 14879 14881
+ 1 14852
= 14853 14883
refl 14851
law 14885
subst 14884 55 1 6855 14886
subst 14854 14855 14728 14882 14887
spec 12647 14727 14877
subst 14849 14851 14728 14888 14889
refl 14846
law 14891
subst 14848 14841 14728 14890 14892
+ 1 14843
= 14844 14894
refl 14842
law 14896
subst 14895 4250 51 4332 14897
subst 14845 14846 14729 14893 14898
spec 13340 14728 13341
subst 14840 14842 14729 14899 14900
refl 14791
law 14902
subst 14839 14789 14729 14901 14903
subst 14795 14796 14737 14837 14904
spec 11360 1 11361
spec 11359 14729 14906
subst 14735 14791 14737 14905 14907
subst 14735 14737 14538 14788 14908
* 538 14540
* 11356 14543
= 14911 11357
= 14543 1
* 538 538
* 11356 11356
= 14915 1
+ 538 14727
spec 13194 14727 13783
* 1 538
+ 13338 14919
* 51 11356
* 5 11356
+ 14921 14922
= 14923 1
+ 538 14919
+ 11356 14922
= 14926 13193
= 14922 1
+ 52 14523
+ 11189 661
+ 1 661
= 14930 14931
refl 14929
law 14933
subst 14932 52 1 11251 14934
spec 11258 1 11259
subst 14928 14929 14727 14935 14936
refl 14925
law 14938
subst 14927 14919 14727 14937 14939
+ 1 14922
= 14923 14941
= 14921 1
+ 4250 218
= 14944 1
+ 51 55
+ 51 218
= 14947 538
refl 14946
law 14949
subst 14948 55 1 6855 14950
+ 1 218
= 14944 14952
refl 13339
law 14954
subst 14953 4250 51 4332 14955
subst 14945 14946 538 14951 14956
spec 13340 1 13341
subst 14943 13339 538 14957 14958
refl 14920
law 14960
subst 14942 13338 538 14959 14961
subst 14924 14925 14917 14940 14962
spec 11359 538 14906
subst 14916 14920 14917 14963 14964
subst 14916 14917 14729 14918 14965
* 538 193
* 11356 6
= 14968 11357
refl 14967
law 14970
subst 14969 193 538 6992 14971
* 1 6
= 14543 14973
refl 14540
law 14975
subst 14974 193 538 6992 14976
subst 14913 14967 14914 14972 14977
subst 14913 14914 14729 14966 14978
refl 14910
law 14980
subst 14912 14540 14729 14979 14981
* 1 14543
= 14544 14983
refl 14541
law 14985
subst 14984 193 538 6992 14986
subst 14726 14910 14730 14982 14987
subst 14726 14730 14538 14909 14988
refl 14542
law 14990
subst 14725 14541 14538 14989 14991
subst 14547 14707 14548 14724 14992
subst 14547 14548 14539 14706 14993
subst 14546 14542 14539 14994 14991
+ 51 538
+ 51 14727
* 14996 14997
+ 51 11356
+ 51 14731
* 14999 15000
= 15001 1
+ 1 14736
+ 51 15003
+ 14997 15004
+ 5 14738
+ 51 15006
+ 15000 15007
= 15008 1
+ 14727 15004
+ 51 15010
+ 14731 15007
+ 51 15012
= 15013 538
= 15012 1
+ 14523 15004
+ 1 15016
+ 661 15007
+ 5 15018
= 15019 8
= 15018 1
+ 14523 15003
+ 51 15022
+ 661 15006
+ 51 15024
= 15025 538
= 15024 1
spec 14760 14736 14761
subst 15027 14754 14536 14765 15028
refl 15023
law 15030
subst 15026 15022 14536 15029 15031
spec 14596 15003 14603
subst 15021 15023 14564 15032 15033
refl 15017
law 15035
subst 15020 15016 14564 15034 15036
spec 14767 15004 14768
subst 15015 15017 14565 15037 15038
subst 15015 14565 14538 14566 15039
refl 15011
law 15041
subst 15014 15010 14538 15040 15042
+ 15000 1
+ 51 14766
= 15044 15045
spec 13195 14727 13196
spec 15046 15004 15047
subst 15009 15011 14539 15043 15048
* 51 14997
* 538 14997
+ 15050 15051
* 51 15000
* 11356 15000
+ 15053 15054
= 15055 1
+ 14997 15051
+ 15000 15054
= 15058 15044
= 15054 1
+ 1 14532
+ 14997 15061
+ 5 14549
+ 15000 15063
= 15064 1
+ 14727 15061
+ 51 15066
+ 14731 15063
+ 51 15068
= 15069 538
= 15068 1
+ 14523 15061
+ 1 15072
+ 661 15063
+ 5 15074
= 15075 8
spec 14760 14532 14761
refl 15073
law 15078
subst 15076 15072 14736 15077 15079
spec 14767 15061 14768
subst 15071 15073 15003 15080 15081
refl 15067
law 15083
subst 15070 15066 15003 15082 15084
spec 15046 15061 15047
subst 15065 15067 15004 15085 15086
* 1 14997
+ 15050 15088
* 5 15000
+ 15053 15090
= 15091 1
+ 14997 15088
+ 15000 15090
= 15094 15044
= 15090 1
+ 52 14809
+ 11189 14811
= 15098 1
+ 1 14809
+ 5 14811
= 15101 8
refl 15100
law 15103
subst 15102 14809 14532 14818 15104
+ 1 14811
= 15098 15106
refl 15097
law 15108
subst 15107 52 1 11251 15109
subst 15099 15100 15061 15105 15110
spec 11258 14727 11259
subst 15096 15097 15061 15111 15112
refl 15093
law 15114
subst 15095 15088 15061 15113 15115
+ 1 15090
= 15091 15117
= 15053 1
+ 4250 14850
+ 4250 14852
= 15121 1
+ 51 14850
+ 51 14852
= 15124 538
refl 15123
law 15126
subst 15125 14850 14727 14879 15127
= 15121 14883
refl 15120
law 15130
subst 15129 4250 51 4332 15131
subst 15122 15123 14997 15128 15132
spec 13340 14727 13341
subst 15119 15120 14997 15133 15134
refl 15089
law 15136
subst 15118 15050 14997 15135 15137
subst 15092 15093 15062 15116 15138
spec 11359 14997 14906
subst 15060 15089 15062 15139 15140
subst 15060 15062 15004 15087 15141
refl 15057
law 15143
subst 15059 15051 15004 15142 15144
+ 1 15054
= 15055 15146
refl 15052
law 15148
subst 15147 15050 14997 15135 15149
subst 15056 15057 15005 15145 15150
* 14999 1
+ 55 11357
= 15152 15153
spec 11360 538 11361
spec 15154 14997 15155
subst 15002 15052 15005 15151 15156
subst 15002 15005 14539 15049 15157
* 193 1
s 15159
* 14996 15160
* 14999 14529
= 15162 15152
= 14529 1
+ 14727 51
+ 14731 51
= 15166 1
+ 51 14523
+ 1 15168
spec 12680 14523 12682
+ 14523 51
+ 1 15171
+ 661 51
+ 5 15173
= 15174 8
= 14594 14931
spec 15 14523 1881
spec 15176 51 15177
refl 15172
law 15179
subst 15175 15171 15168 15178 15180
spec 14767 51 14768
subst 15167 15172 15169 15181 15182
subst 15167 15169 14997 15170 15183
s 14727
= 1 15166
+ 14727 0
s 15187
+ 14731 0
s 15189
= 15190 193
add0 14727
law 15192
refl 15188
law 15194
subst 15191 15187 14727 15193 15195
addS 14727 0
law 15197
subst 15167 15188 15185 15196 15198
refl 15165
law 15200
subst 15186 15165 15185 15199 15201
= 14529 193
= 14528 1
* 538 1
* 11356 5
= 15206 1
+ 55 14523
+ 218 661
= 15209 14931
refl 15208
law 15211
subst 15210 55 1 6855 15212
spec 11359 1 14906
subst 15207 15208 14727 15213 15214
= 14528 64
refl 15159
law 15217
subst 15216 193 538 6992 15218
subst 15204 15205 14727 15215 15219
refl 15160
law 15221
subst 15203 15159 14727 15220 15222
subst 15164 15185 15165 15202 15223
subst 15164 15165 14997 15184 15224
refl 15161
law 15226
subst 15163 15160 14997 15225 15227
* 1 14529
= 14530 15229
s 193
= 3916 1
+ 538 51
+ 11356 51
= 15234 1
+ 51 4359
+ 51 6967
= 15237 538
refl 15236
law 15239
subst 15238 4359 538 6966 15240
spec 13194 51 13783
subst 15235 15236 14996 15241 15242
s 538
= 1 15234
+ 538 0
s 15246
+ 11356 0
s 15248
= 15249 193
add0 538
law 15251
refl 15247
law 15253
subst 15250 15246 538 15252 15254
addS 538 0
law 15256
subst 15235 15247 15244 15255 15257
refl 15233
law 15259
subst 15245 15233 15244 15258 15260
= 3916 193
refl 15231
law 15263
subst 15262 193 538 6992 15264
subst 15232 15244 15233 15261 15265
subst 15232 15233 14996 15243 15266
* 15231 15160
refl 15268
law 15269
subst 15230 15231 14996 15267 15270
subst 14531 15161 14998 15228 15271
subst 14531 14998 14539 15158 15272
subst 14531 14539 14542 14995 15273
subst 14526 193 5 14527 15274
mp 14519 14520 15275
intro 15276
mp 14516 1881 15277
intro 15278
gen 15279
mp 196 14509 15280
intro 15281
dne 15282
intro 15283
gen 15284
mp 669 14507 15285
intro 15286
spec 198 1 1881
imp 571 7076
spec 189 0 1881
spec 15289 1 15290
mp 571 15291 1881
mp 7075 15292 7084
intro 15293
mp 192 15288 15294
intro 15295
gen 15296
mp 660 15287 15297
intro 15298
imp 647 89
all 15300
= 9800 17
imp 15302 89
all 15303
imp 15304 89
imp 15305 89
imp 911 15306
imp 15307 89
imp 15308 89
all 15309
imp 15310 89
* 193 5
spec 637 15312 1881
spec 15311 17 15313
imp 919 89
all 15315
imp 15316 89
spec 15315 1 1881
imp 9807 919
* 698 1
+ 15320 5
= 15321 275
imp 15322 89
all 15323
imp 15324 89
imp 15325 89
imp 2908 15326
imp 15327 89
imp 15328 2917
all 15329
= 640 820
imp 15331 89
all 15332
imp 15333 89
imp 15334 89
imp 308 15335
imp 15336 89
imp 15337 4697
all 15338
all 15339
spec 651 112 1881
spec 15340 17 15341
spec 15330 5 15342
spec 15319 1 15343
mp 647 15344 1881
mp 317 15318 15345
intro 15346
mp 15317 1881 15347
intro 15348
gen 15349
mp 15301 15314 15350
intro 15351
dne 15352
gen 15353
gen 15354
gen 15355
mp 658 15299 15356
intro 15357
mp 646 1881 9930
intro 15359
dne 15360
mp 308 1881 15361
mp 644 1881 1881
intro 15363
intro 15364
mp 646 1881 15365
intro 15366
dne 15367
spec 249 1 1881
= 1 9943
subst 15370 640 127 1881 9953
subst 7511 640 310 9954 15371
mp 311 15369 15372
intro 15373
mp 251 1881 15374
intro 15375
gen 15376
mp 643 15368 15377
intro 15378
dne 15379
mp 314 15362 15380
intro 15381
intro 15382
gen 15383
gen 15384
gen 15385
gen 15386
mp 652 15358 15387
intro 15388
= 626 168
imp 15390 89
all 15391
imp 15392 89
imp 15393 89
imp 624 15394
imp 15395 89
imp 15396 89
all 15397
imp 15398 89
imp 636 15399
all 15400
+ 14510 5
= 15402 0
imp 15403 89
all 15404
imp 15405 89
imp 15406 89
imp 6693 15407
imp 15408 89
imp 15409 89
all 15410
imp 15411 89
ind 636
+ 58 0
= 15414 0
imp 15415 89
all 15416
imp 15417 89
imp 15418 89
imp 566 15419
imp 15420 89
spec 15410 0 1881
mp 566 1881 13723
* 193 0
+ 15424 0
= 15425 0
spec 15416 0 1881
* 6 0
+ 15428 0
= 15429 1
mul0 193
law 15431
add0 15424
law 15433
subst 15430 15424 0 15432 15434
mp 15426 15427 15435
intro 15436
mp 15418 15423 15437
intro 15438
mp 15421 15422 15439
intro 15440
mp 15412 15413 15441
+ 866 5
= 15443 233
imp 15444 89
all 15445
imp 15446 89
imp 15447 89
imp 12823 15448
imp 15449 89
imp 15450 89
all 15451
imp 15452 89
mp 630 1881 1881
intro 15454
intro 15455
mp 632 1881 15456
intro 15457
dne 15458
+ 9994 5
= 15460 433
imp 15461 89
all 15462
imp 15463 89
imp 15464 89
imp 12910 15465
imp 15466 89
imp 15467 89
all 15468
imp 15469 89
= 6 233
imp 15471 89
= 7930 433
imp 15473 89
all 15474
imp 15475 89
+ 866 168
= 15477 233
imp 15478 89
all 15479
imp 15480 89
imp 15481 89
imp 15476 15482
imp 15483 89
spec 15468 6 1881
imp 13757 89
= 3658 5
imp 15487 89
all 15488
imp 15489 89
imp 15486 15490
imp 6745 15491
spec 210 6 1881
spec 15492 233 15493
mp 9155 15494 1881
mp 15472 15495 1881
mp 15476 1881 15496
+ 625 6
= 15498 168
spec 15479 1 1881
+ 434 168
= 15501 1
s 626
s 9976
= 15504 193
refl 15503
law 15506
subst 15505 626 17 1881 15507
addS 625 5
law 15509
subst 15502 15503 168 15508 15510
mp 15499 15500 15511
intro 15512
mp 15481 15497 15513
intro 15514
mp 15484 15485 15515
intro 15516
mp 15470 1881 15517
intro 15518
+ 866 0
= 15520 233
imp 15521 89
all 15522
imp 15523 89
imp 15524 89
imp 10723 15525
imp 15526 89
spec 15468 0 1881
spec 566 112 1881
mp 10723 1881 15529
* 233 193
+ 15531 0
= 15532 168
spec 15522 193 1881
+ 10419 0
= 15535 1
+ 625 233
= 10264 1
+ 64 1
+ 64 168
= 15539 15540
= 1 433
= 1 168
refl 6
law 15544
subst 15543 6 233 1881 15545
refl 233
law 15547
subst 15542 233 6 15546 15548
+ 58 6
refl 15550
law 15551
subst 15541 6 233 15549 15552
subst 15538 15498 168 15511 15553
mulS 233 1
law 15555
add0 15531
law 15557
subst 15536 15531 15537 15556 15558
subst 15536 15537 168 15554 15559
mp 15533 15534 15560
intro 15561
mp 15524 15530 15562
intro 15563
mp 15527 15528 15564
intro 15565
mp 15470 1881 15566
intro 15567
mp 15472 15519 15568
intro 15569
dne 15570
mp 15470 1881 15571
intro 15572
gen 15573
mp 629 15459 15574
intro 15575
dne 15576
intro 15577
mp 632 1881 10153
intro 15579
dne 15580
mp 624 15578 15581
mp 15453 1881 15582
intro 15583
gen 15584
mp 635 1881 15585
intro 15586
dne 15587
intro 15588
gen 15589
mp 15401 15442 15590
gen 15591
mp 638 15389 15592
intro 15593
= 8 233
imp 15595 89
all 15596
imp 15597 89
imp 15598 606
imp 571 15599
all 15600
imp 15601 610
imp 15602 89
imp 15603 89
imp 571 15604
imp 15605 89
imp 15606 89
all 15607
imp 15608 89
imp 618 15609
all 15610
= 8 0
imp 15612 89
all 15613
imp 15614 89
imp 15615 606
imp 571 15616
all 15617
imp 15618 200
imp 15619 89
imp 15620 89
imp 571 15621
imp 15622 89
imp 15623 89
all 15624
imp 15625 89
ind 618
= 59 168
imp 15628 89
all 15629
imp 15630 89
imp 15615 15631
imp 571 15632
all 15633
imp 102 89
imp 15634 15635
imp 15636 89
imp 15637 89
imp 566 15638
imp 15639 89
spec 15624 193 1881
= 538 0
imp 15642 89
all 15643
imp 15644 89
spec 181 0 1881
imp 108 571
imp 542 15647
all 15648
spec 125 51 1881
spec 15649 1 15650
spec 15648 0 15651
mp 571 15652 1881
mp 15615 15653 1881
mp 15645 15646 15654
intro 15655
dne 15656
intro 15657
intro 15658
gen 15659
mp 15634 1881 15660
mp 102 15661 9782
intro 15662
mp 15637 15423 15663
intro 15664
mp 15640 15641 15665
intro 15666
mp 15626 15627 15667
= 8 433
imp 15669 89
all 15670
imp 15671 89
imp 15672 606
imp 571 15673
all 15674
imp 930 89
imp 15675 15676
imp 15677 89
imp 15678 89
imp 571 15679
imp 15680 89
imp 15681 89
all 15682
imp 15683 89
= 538 1848
imp 15685 89
all 15686
imp 15687 89
* 17 233
= 59 15689
imp 15690 89
all 15691
imp 15692 89
imp 15598 15693
imp 571 15694
all 15695
= 113 1848
imp 15697 89
all 15698
imp 15699 89
imp 15700 89
imp 15696 15701
imp 15702 89
imp 15703 89
imp 15688 15704
imp 15705 89
spec 15682 14973 1881
= 538 168
imp 15708 89
all 15709
imp 15710 89
spec 578 1 1881
spec 577 6 15712
mp 571 15713 1881
spec 566 5 1881
mp 15711 15714 15715
mp 15688 1881 15716
imp 15543 89
= 70 112
imp 15719 89
all 15720
imp 15721 89
= 70 148
imp 15723 89
all 15724
imp 15725 89
imp 15722 15726
spec 590 1 1881
spec 589 5 15728
spec 15727 168 15729
imp 685 733
imp 571 15731
spec 15732 1 1881
mp 571 15733 1881
spec 494 17 13029
spec 209 168 13027
mp 15598 15736 1881
mp 15718 15737 1881
mp 624 15735 15738
mp 602 15734 15739
mp 606 15730 15740
mp 15693 1881 15741
intro 15742
= 64 1848
spec 15691 5 1881
= 6384 15689
subst 1659 1 168 1881 2493
* 1 233
= 625 15748
spec 66 168 1881
spec 15749 5 15750
subst 15746 168 1 15747 15751
mp 15744 15745 15752
intro 15753
mp 15693 1881 15754
intro 15755
mp 15718 15743 15756
intro 15757
dne 15758
intro 15759
intro 15760
gen 15761
mp 15696 1881 15762
= 8 1848
imp 15764 89
all 15765
imp 15766 89
spec 8944 1 8945
spec 10664 14973 15768
mp 121 15769 1881
spec 597 1 1881
spec 596 6 15771
mp 15711 15772 15715
mp 15767 15770 15773
mp 15700 15763 15774
intro 15775
mp 15703 15717 15776
intro 15777
mp 15706 15707 15778
intro 15779
intro 15780
mp 121 1881 1881
intro 15782
intro 15783
mp 611 1881 15784
intro 15785
dne 15786
mp 121 15781 15787
intro 15788
mp 609 1881 1881
intro 15790
intro 15791
mp 611 1881 15792
intro 15793
dne 15794
mp 609 15789 15795
intro 15796
mp 612 1881 1881
intro 15798
intro 15799
mp 614 1881 15800
intro 15801
dne 15802
mp 612 15797 15803
intro 15804
mp 614 1881 9112
intro 15806
dne 15807
mp 571 15805 15808
intro 15809
mp 615 15810 1881
mp 15684 1881 15811
intro 15812
gen 15813
mp 617 1881 15814
intro 15815
dne 15816
intro 15817
gen 15818
mp 15611 15668 15819
gen 15820
mp 620 15594 15821
intro 15822
+ 11192 1
= 15824 69
imp 15825 89
all 15826
imp 15827 89
= 25 11192
imp 15829 89
all 15830
imp 15831 89
= 113 12033
imp 15833 89
all 15834
imp 15835 89
+ 12033 1
= 15837 5
imp 15838 89
all 15839
imp 15840 89
imp 15841 121
imp 15836 15842
spec 10665 11189 10666
spec 15843 59 15844
= 5 11189
imp 7082 121
spec 110 5 1881
spec 15847 11189 15848
= 1 11192
refl 11189
law 15851
subst 15850 11189 5 11215 15852
mp 15846 15849 15853
mp 15832 15845 15854
= 15837 148
imp 15856 89
all 15857
imp 15858 89
imp 571 15859
imp 12845 15860
= 147 4705
imp 15862 89
all 15863
imp 15864 89
imp 108 15865
imp 10715 15866
all 15867
= 1494 112
imp 15869 89
all 15870
imp 15871 89
= 7010 148
imp 15873 89
all 15874
imp 15875 89
imp 108 15876
imp 15872 15877
all 15878
all 15879
spec 157 5 1881
spec 15880 5 15881
spec 15868 51 15882
spec 15861 1 15883
mp 9147 15884 9149
mp 571 15885 1881
mp 15828 15855 15886
intro 15887
gen 15888
gen 15889
mp 598 15823 15890
intro 15891
= 1156 670
imp 15893 89
all 15894
imp 15895 89
* 112 64
= 15897 69
spec 15894 64 1881
* 127 7449
= 15900 1
* 461 5
* 4705 17
= 15903 6384
refl 15902
law 15905
subst 15904 461 17 1881 15906
= 1 15903
spec 12552 1 12553
spec 12078 5 15909
subst 15908 15902 15897 15910 15906
subst 15901 15902 69 15907 15911
mp 15898 15899 15912
intro 15913
mp 15896 1881 15914
intro 15915
gen 15916
mp 582 1881 15917
intro 15918
dne 15919
intro 15920
gen 15921
gen 15922
gen 15923
mp 591 15892 15924
intro 15925
+ 4250 1
= 15927 69
imp 15928 89
all 15929
imp 15930 89
= 538 4250
imp 15932 89
all 15933
imp 15934 89
= 15927 5
imp 15936 89
all 15937
imp 15938 89
imp 15939 571
imp 15935 15940
spec 15649 4250 15650
spec 15941 59 15942
= 51 4250
= 51 1
imp 15945 571
spec 110 51 1881
spec 15946 4250 15947
= 1 4250
refl 4250
law 15950
subst 15949 4250 51 4332 15951
mp 15944 15948 15952
mp 15935 15943 15953
= 15927 148
imp 15955 89
all 15956
imp 15957 89
imp 571 15958
imp 795 15959
= 10734 4705
imp 15961 89
all 15962
imp 15963 89
imp 108 15964
imp 681 15965
all 15966
spec 10749 5 10750
spec 15967 51 15968
spec 15960 1 15969
mp 542 15970 1881
mp 571 15971 1881
mp 15931 15954 15972
intro 15973
intro 15974
gen 15975
gen 15976
mp 579 15926 15977
intro 15978
imp 97 566
spec 175 0 1881
spec 15980 1 15981
mp 97 15982 6753
gen 15983
mp 567 15979 15984
intro 15985
imp 1659 89
spec 209 5 13027
imp 610 602
spec 206 5 1881
spec 15989 1 15990
mp 200 15991 1881
mp 204 15988 15992
spec 15847 1 15848
subst 1659 1 5 1881 2493
mp 104 15994 15995
mp 108 1881 15996
intro 15997
mp 15987 15993 15998
intro 15999
gen 16000
gen 16001
mp 562 15986 16002
intro 16003
+ 13838 1
= 16005 148
imp 16006 89
all 16007
imp 16008 89
= 544 13838
imp 16010 89
all 16011
imp 16012 89
* 245 112
s 16014
+ 16015 1
= 16016 8792
imp 16017 89
all 16018
imp 16019 89
+ 8792 1
= 16021 5
imp 16022 89
all 16023
imp 16024 89
= 16016 5
imp 16026 89
all 16027
imp 16028 89
imp 16025 16029
imp 16020 16030
* 275 127
s 16032
+ 16033 1
= 16034 17
imp 16035 89
all 16036
imp 16037 89
= 16034 5
imp 16039 89
all 16040
imp 16041 89
imp 108 16042
imp 16038 16043
all 16044
spec 125 1580 1881
spec 16045 13847 16046
spec 16031 70 16047
+ 146 51
+ 16049 1
= 16050 13838
imp 16051 89
all 16052
imp 16053 89
= 544 16049
imp 16055 89
all 16056
imp 16057 89
+ 16014 51
= 16016 16059
imp 16060 89
all 16061
imp 16062 89
+ 16059 1
= 16064 5
imp 16065 89
all 16066
imp 16067 89
imp 16068 16029
imp 16063 16069
+ 148 51
spec 16045 16071 16046
spec 16070 13847 16072
= 1580 16071
= 543 1
imp 16075 16029
spec 110 1580 1881
spec 16076 16071 16077
= 1 16049
= 16049 1
spec 14029 51 14030
= 16049 4359
refl 16071
law 16083
subst 16082 148 11822 12577 16084
subst 16080 13365 13160 16081 16085
subst 16079 16071 13160 16086 16084
s 11822
+ 7810 51
= 1 16089
= 16089 1
+ 7810 0
s 16092
= 16093 193
add0 11822
law 16095
refl 13371
law 16097
subst 16094 13370 11822 16096 16098
addS 11822 0
law 16100
subst 16091 13371 16088 16099 16101
refl 13365
law 16103
subst 16090 13365 16088 16102 16104
= 543 193
refl 1580
law 16107
subst 16106 148 11822 12577 16108
subst 16075 16088 13365 16105 16109
subst 16075 13365 13160 16081 16110
subst 16075 13160 16071 16087 16111
mp 16074 16078 16112
mp 16058 16073 16113
+ 146 17
+ 16115 1
= 16116 13838
imp 16117 89
all 16118
imp 16119 89
= 16050 16115
imp 16121 89
all 16122
imp 16123 89
+ 16014 112
= 16064 16125
imp 16126 89
all 16127
imp 16128 89
+ 16125 1
= 16130 5
imp 16131 89
all 16132
imp 16133 89
imp 16134 16068
imp 16129 16135
+ 16032 51
+ 16137 1
= 16138 17
imp 16139 89
all 16140
imp 16141 89
= 16138 5
imp 16143 89
all 16144
imp 16145 89
imp 108 16146
imp 16142 16147
all 16148
+ 148 5
spec 125 16071 1881
spec 16149 16150 16151
spec 16136 13847 16152
= 147 146
imp 16154 89
all 16155
imp 16156 89
+ 16014 1
= 16158 16014
imp 16159 89
all 16160
imp 16161 89
+ 16014 5
= 16064 16163
imp 16164 89
all 16165
imp 16166 89
imp 571 16167
imp 16162 16168
+ 16032 1
= 16170 16032
imp 16171 89
all 16172
imp 16173 89
+ 16032 17
+ 16175 1
+ 16032 5
= 16176 16177
imp 16178 89
all 16179
imp 16180 89
imp 108 16181
imp 16174 16182
all 16183
* 820 245
+ 16185 1
= 16186 112
imp 16187 89
all 16188
imp 16189 89
+ 16185 17
+ 16191 1
= 16192 135
imp 16193 89
all 16194
imp 16195 89
imp 108 16196
imp 16190 16197
all 16198
all 16199
spec 144 148 1881
spec 16200 148 16201
spec 16184 51 16202
spec 16169 5 16203
spec 92 148 1881
mp 16157 16204 16205
mp 542 16206 1881
mp 16124 16153 16207
= 16150 13847
= 16115 1
imp 16210 16134
spec 110 16150 1881
spec 16211 13847 16212
= 1 13838
subst 16214 13847 14178 14328 14326
+ 11822 5
spec 14029 5 14030
= 16115 42
refl 16150
law 16219
subst 16218 148 11822 12577 16220
subst 16210 16216 14178 16217 16221
subst 16210 14178 13847 16215 16222
mp 16209 16213 16223
mp 16120 16208 16224
mp 16054 16114 16225
mp 16013 16048 16226
= 2022 127
imp 16228 89
all 16229
imp 16230 89
= 16021 4705
imp 16232 89
all 16233
imp 16234 89
imp 121 16235
imp 16231 16236
= 2989 245
imp 16238 89
all 16239
imp 16240 89
= 10374 5001
imp 16242 89
all 16243
imp 16244 89
imp 108 16245
imp 16241 16246
all 16247
= 3023 112
imp 16249 89
all 16250
imp 16251 89
= 10454 148
imp 16253 89
all 16254
imp 16255 89
imp 108 16256
imp 16252 16257
all 16258
all 16259
spec 157 233 1881
spec 16260 17 16261
spec 16248 5 16262
spec 16237 1 16263
mp 537 16264 1881
mp 108 16265 1881
mp 16009 16227 16266
intro 16267
intro 16268
intro 16269
gen 16270
gen 16271
gen 16272
gen 16273
mp 555 16004 16274
intro 16275
= 51 310
imp 16277 89
all 16278
imp 16279 89
imp 16280 89
imp 308 16281
imp 16282 89
s 12340
+ 16284 1
= 16285 324
imp 16286 89
all 16287
imp 16288 89
+ 329 12340
= 51 16290
imp 16291 89
all 16292
imp 16293 89
imp 16294 89
imp 16289 16295
imp 16296 89
imp 16283 16297
imp 500 16298
all 16299
all 16300
imp 4191 89
imp 16301 16302
imp 16303 89
imp 16304 89
imp 4191 16305
imp 16306 89
imp 16307 89
all 16308
imp 16309 89
spec 529 51 1881
* 168 51
s 16312
= 7 16313
imp 16314 89
all 16315
imp 16316 89
* 1 16313
+ 16318 5
= 51 16319
imp 16320 89
all 16321
imp 16322 89
imp 16323 89
imp 16317 16324
imp 16325 89
+ 16088 1
* 322 51
s 16328
= 16327 16329
imp 16330 89
all 16331
imp 16332 89
* 1 16329
+ 16334 11822
= 51 16335
imp 16336 89
all 16337
imp 16338 89
imp 16339 89
imp 16333 16340
imp 16341 89
imp 16326 16342
imp 500 16343
all 16344
all 16345
imp 4264 89
imp 16346 16347
imp 16348 89
imp 16349 89
imp 4264 16350
imp 16351 89
spec 16308 51 1881
mp 16346 1881 9215
mp 4264 16354 4377
intro 16355
mp 16349 4378 16356
intro 16357
mp 16352 16353 16358
intro 16359
mp 16310 16311 16360
intro 16361
gen 16362
mp 532 16276 16363
intro 16364
+ 13759 1
= 16366 6967
imp 16367 89
all 16368
imp 16369 89
= 11912 18
imp 16371 89
all 16372
imp 16373 89
imp 16374 10662
all 16375
spec 166 5 1881
spec 16376 1 16377
spec 164 51 16378
= 169 6967
imp 16380 89
all 16381
imp 16382 89
= 16366 168
imp 16384 89
all 16385
imp 16386 89
+ 12195 1
= 16388 233
imp 16389 89
all 16390
imp 16391 89
= 16388 5
imp 16393 89
all 16394
imp 16395 89
imp 6745 16396
imp 16392 16397
+ 11368 1
= 16399 17
imp 16400 89
all 16401
imp 16402 89
= 16399 5
imp 16404 89
all 16405
imp 16406 89
imp 108 16407
imp 16403 16408
all 16409
spec 125 6967 1881
spec 16410 6 16411
spec 16398 4359 16412
= 6967 6
imp 13761 16396
spec 110 6967 1881
spec 16415 6 16416
subst 15543 6 11356 13776 15545
subst 13761 11356 6 16418 13758
mp 16414 16417 16419
mp 16387 16413 16420
= 7 6967
imp 16422 89
all 16423
imp 16424 89
= 234 168
imp 16426 89
all 16427
imp 16428 89
imp 186 6745
imp 16429 16430
spec 9202 193 9203
spec 16431 4359 16432
mp 173 16433 1881
= 193 4359
spec 6960 4359 6961
subst 6968 4359 538 6966 6983
subst 6959 538 4359 16437 6992
mp 16435 16436 16438
mp 16425 16434 16439
mp 16383 16421 16440
mp 16370 16379 16441
intro 16442
gen 16443
gen 16444
mp 496 16365 16445
intro 16446
imp 369 5414
imp 16448 89
imp 16449 89
all 16450
imp 16451 89
imp 5420 388
imp 381 16453
imp 16454 89
imp 16452 16455
imp 16456 89
imp 16457 89
imp 5412 16458
imp 16459 89
imp 16460 89
imp 295 16461
imp 16462 89
imp 16463 89
all 16464
imp 16465 89
imp 288 16466
imp 16467 407
imp 16468 89
imp 16469 466
imp 16470 89
imp 16471 89
all 16472
imp 16473 89
imp 16474 89
all 16475
imp 16476 89
imp 4205 16477
imp 4198 16478
imp 238 16479
all 16480
all 16481
all 16482
imp 16483 89
imp 4191 16484
imp 16485 89
imp 16486 89
imp 4191 16487
imp 16488 89
imp 16489 89
all 16490
imp 16491 89
spec 490 51 1881
imp 4294 1380
imp 4279 16494
imp 238 16495
all 16496
all 16497
all 16498
imp 16499 89
imp 4264 16500
imp 16501 89
imp 16502 89
imp 4264 16503
imp 16504 89
spec 16490 51 1881
mp 16499 4378 4407
intro 16507
mp 16502 4378 16508
intro 16509
mp 16505 16506 16510
intro 16511
mp 16492 16493 16512
intro 16513
gen 16514
mp 493 16447 16515
intro 16516
spec 9202 1 9203
spec 6747 5 16518
spec 8112 1 8113
mp 108 16520 1881
mp 187 16521 1881
mp 186 16519 16522
mp 204 16523 1881
mp 9192 9193 16524
intro 16525
dne 16526
intro 16527
intro 16528
gen 16529
gen 16530
mp 215 16517 16531
intro 16532
mp 192 15288 1881
spec 535 1 1881
+ 433 5
= 16536 1
= 1 133
refl 135
law 16539
subst 16538 135 17 1881 16540
subst 3750 17 135 16541 3752
= 16536 128
+ 51 8951
+ 112 193
+ 127 6
= 1 16546
= 16546 1
+ 112 538
+ 127 11356
= 16550 1
+ 51 113
+ 51 8766
= 16553 538
spec 11592 1 11593
refl 16552
law 16556
subst 16554 113 8951 16555 16557
+ 127 538
+ 51 128
= 16559 16560
spec 11604 51 11605
spec 16561 1 16562
subst 16551 16552 16544 16558 16563
= 16546 128
refl 16545
law 16566
subst 16565 193 538 6992 16567
subst 16548 16549 16544 16564 16568
subst 16547 16545 16544 16569 16567
+ 11988 1
+ 11338 5
= 16572 1
+ 11338 1
= 16574 16560
spec 13195 112 13196
spec 16575 1 16576
subst 16573 16552 16544 16558 16577
= 16536 13
refl 234
law 16580
subst 16579 233 11988 12213 16581
subst 16537 16571 16544 16578 16582
subst 16537 16544 16545 16570 16583
subst 16543 193 5 14527 16584
subst 16537 135 17 16542 16585
mp 6738 16535 16586
intro 16587
mp 537 1881 16588
intro 16589
gen 16590
mp 196 16534 16591
intro 16592
dne 16593
mp 6741 1881 16594
intro 16595
= 112 113
= 1 12199
refl 13762
law 16599
subst 16598 13762 17 14154 16600
subst 16597 0 1 7084 16601
subst 3690 25 5 1881 16602
mp 37 1881 16603
intro 16604
dne 16605
mp 6741 1881 16606
intro 16607
mp 192 16596 16608
intro 16609
dne 16610
mp 6741 1881 16611
intro 16612
gen 16613
mp 107 1881 16614
intro 16615
dne 16616
intro 16617
intro 16618
gen 16619
gen 16620
mp 211 16533 16621
intro 16622
imp 186 89
= 8 168
imp 16625 89
all 16626
imp 16627 89
imp 16624 16628
all 16629
imp 206 16630
all 16631
imp 97 89
imp 16633 15615
all 16634
ind 206
mp 97 1881 6753
intro 16637
dne 16638
intro 16639
gen 16640
mp 16635 16636 16641
= 25 233
imp 16643 89
all 16644
imp 16645 89
spec 175 1 1881
spec 174 17 16647
imp 15676 685
spec 16649 1 1881
imp 930 3699
spec 175 17 1881
spec 16651 1 16652
mp 121 16653 1881
subst 3635 193 5 14527 16654
mp 6741 1881 16655
intro 16656
mp 610 16650 16657
mp 602 16648 16658
subst 15672 193 5 14527 16659
mp 16646 1881 16660
intro 16661
gen 16662
mp 196 16534 16663
intro 16664
dne 16665
mp 16628 1881 16666
intro 16667
spec 97 6 1881
subst 15598 0 1 7084 16669
mp 16628 1881 16670
intro 16671
mp 192 16668 16672
intro 16673
dne 16674
intro 16675
gen 16676
intro 16677
gen 16678
mp 16632 16642 16679
mp 207 16623 16680
intro 16681
= 193 0
imp 16683 89
= 6 193
imp 16685 89
all 16686
imp 16687 89
imp 16684 16688
imp 198 16689
all 16690
imp 6468 89
= 0 193
imp 16693 89
all 16694
imp 16695 89
imp 16692 16696
ind 198
mp 6468 1881 6521
intro 16699
dne 16700
intro 16701
mp 16697 16698 16702
= 193 193
spec 16686 1 1881
refl 193
law 16706
mp 16704 16705 16707
intro 16708
intro 16709
intro 16710
gen 16711
mp 16691 16703 16712
mp 199 16682 16713
intro 16714
mp 186 16519 1881
spec 110 1 1881
spec 109 5 16717
subst 1185 5 1 1881 8141
mp 1659 16718 16719
mp 204 16716 16720
mp 9192 9193 16721
intro 16722
intro 16723
gen 16724
gen 16725
mp 190 16715 16726
intro 16727
nz 1
law 16729
+ 5 193
= 16731 6971
+ 1 6
= 16733 4341
= 6 0
imp 16734 16735
+ 1 168
= 16737 13
= 168 5
imp 16738 16739
all 16740
spec 46 193 1881
spec 16741 0 16742
spec 16736 5 16743
+ 17 6
= 16745 1
= 1 13762
refl 6971
law 16748
subst 16747 6971 5 13766 16749
subst 13741 5 6971 16750 1881
+ 17 11356
= 16752 1
+ 17 538
= 16754 13751
spec 11446 51 11447
spec 16755 1 16756
subst 16753 12679 13738 13749 16757
= 16745 25
refl 16731
law 16760
subst 16759 193 538 6992 16761
subst 16746 12678 13738 16758 16762
subst 16746 13738 7 13781 16763
subst 16746 7 6971 16751 16764
mp 16732 16744 16765
mp 16683 16730 16766
mp 89 1881 16767
intro 16768
gen 16769
mp 179 1881 16770
intro 16771
dne 16772
intro 16773
gen 16774
mp 182 16728 16775
intro 16776
spec 16427 1 1881
+ 233 5
= 16779 193
= 1 135
refl 25
law 16782
subst 16781 25 5 1881 16783
subst 1185 5 25 16784 8141
= 16779 1
+ 51 42
s 25
s 135
= 1 16789
= 16789 1
+ 42 51
+ 5 112
+ 16793 51
= 16794 1
+ 1 13742
spec 12680 17 12682
+ 1 13759
+ 5 12195
= 16799 8
refl 16798
law 16801
subst 16800 13759 13742 14149 16802
+ 16793 1
= 16804 11444
spec 22 17 11138
spec 16805 51 16806
subst 16795 16798 16796 16803 16807
subst 16795 16796 16787 16797 16808
s 42
= 1 16794
+ 42 0
s 16812
+ 16793 0
s 16814
= 16815 193
add0 42
law 16817
refl 16813
law 16819
subst 16816 16812 42 16818 16820
addS 42 0
law 16822
subst 16795 16813 16810 16821 16823
refl 16792
law 16825
subst 16811 16792 16810 16824 16826
= 16789 193
spec 8952 1 8953
refl 16788
law 16830
subst 16828 25 42 16829 16831
subst 16791 16810 16792 16827 16832
subst 16791 16792 16787 16809 16833
subst 16790 16788 16787 16834 16831
+ 11988 5
= 16836 1
+ 51 135
= 16838 538
refl 13751
law 16840
subst 16839 25 42 16829 16841
= 16571 16552
spec 13195 17 13196
spec 16843 1 16844
subst 16837 13751 16787 16842 16845
= 16779 13
refl 169
law 16848
subst 16847 168 13742 14164 16849
subst 16786 13750 16787 16846 16850
subst 16786 16787 16788 16835 16851
subst 16780 25 5 16785 16852
mp 170 16778 16853
intro 16854
mp 16429 1881 16855
intro 16856
gen 16857
mp 107 1881 16858
intro 16859
dne 16860
intro 16861
gen 16862
gen 16863
mp 176 16777 16864
intro 16865
spec 130 1 1881
+ 113 5
= 16868 18
= 11912 113
= 8766 112
imp 16870 16871
= 8643 8
= 1653 5
imp 16873 16874
all 16875
spec 40 113 1881
spec 16876 17 16877
spec 16872 5 16878
+ 8766 17
= 16880 1
+ 1 16793
+ 133 5
= 1 16883
= 16883 1
+ 17 127
+ 16886 5
= 16887 1
+ 5 8951
spec 32 112 11462
+ 17 8766
= 16891 25
refl 11444
law 16893
subst 16892 113 8951 16555 16894
+ 16886 1
+ 17 128
= 16896 16897
spec 11095 112 11096
spec 16898 1 16899
subst 16888 11444 16889 16895 16900
subst 16888 16889 16882 16890 16901
= 16883 13
spec 11592 5 11593
refl 159
law 16905
subst 16903 135 16793 16904 16906
subst 16885 16804 16882 16902 16907
subst 16884 159 16882 16908 16906
+ 8951 5
+ 5 127
+ 16911 17
= 16912 1
+ 1 135
+ 5 133
= 16915 8
refl 16914
law 16917
subst 16916 135 16793 16904 16918
+ 16911 1
= 16920 11613
spec 22 112 11138
spec 16921 5 16922
subst 16913 16914 16882 16919 16923
= 16880 42
refl 16868
law 16926
subst 16925 113 8951 16555 16927
subst 16881 16910 16882 16924 16928
subst 16881 16882 159 16909 16929
subst 16881 159 18 1881 16930
mp 16869 16879 16931
mp 114 16867 16932
intro 16933
mp 132 1881 16934
intro 16935
gen 16936
mp 162 1881 16937
intro 16938
dne 16939
intro 16940
gen 16941
gen 16942
gen 16943
mp 167 16866 16944
intro 16945
= 16158 146
imp 16947 89
all 16948
imp 16949 89
= 16170 16014
imp 16951 89
all 16952
imp 16953 89
+ 11822 1156
+ 16014 16955
= 16956 146
spec 16952 16955 1881
+ 7810 64
+ 16032 16959
= 16960 12336
= 1 2418
refl 777
law 16963
subst 16962 777 127 1881 16964
subst 282 127 777 16965 9946
* 2418 5
+ 7810 16967
+ 16032 16968
* 2418 1
= 16969 16970
= 1 8766
refl 113
law 16973
subst 16972 113 17 1881 16974
subst 3750 17 113 16975 3752
= 16969 1
+ 11822 1069
+ 11021 16978
+ 64 16979
* 777 113
* 2418 8766
= 1 16982
= 16982 1
+ 5 245
* 16985 8951
+ 17 275
* 16987 16911
= 16988 1
+ 64 11822
+ 11021 1069
+ 16990 16991
+ 7449 7810
+ 6322 7730
+ 16993 16994
= 16995 1
+ 11822 16991
+ 64 16997
+ 7810 16994
+ 7449 16999
= 17000 11863
+ 7810 11065
+ 6322 13180
= 17002 17003
spec 14208 11021 14209
spec 17004 1069 17005
refl 16998
law 17007
subst 17001 16997 16979 17006 17008
+ 16993 1
+ 7449 13180
= 17010 17011
spec 11979 11822 11980
spec 17012 16991 17013
subst 16996 16998 16980 17009 17014
* 5 8951
* 245 8951
+ 17016 17017
* 17 16911
* 275 16911
+ 17019 17020
= 17021 1
+ 16990 17017
+ 16993 17020
= 17024 17010
= 17020 1
+ 1540 16014
+ 5031 16032
= 17028 1
+ 11021 16014
+ 6322 16032
= 17031 11065
spec 11677 112 11678
refl 17030
law 17034
subst 17032 16014 1069 17033 17035
+ 1 16032
= 17028 17037
refl 17027
law 17039
subst 17038 1540 11021 11679 17040
subst 17029 17030 16991 17036 17041
* 275 8
+ 5031 383
= 17043 17044
* 820 8
+ 7478 4788
= 17046 17047
all 17048
spec 74 245 1881
spec 17049 1 17050
spec 17045 112 17051
subst 17026 17027 16991 17042 17052
refl 17023
law 17054
subst 17025 17017 16991 17053 17055
+ 1 17020
= 17021 17057
= 17019 1
+ 59 11822
+ 69 7810
= 17061 14028
refl 17060
law 17063
subst 17062 59 64 13240 17064
spec 11206 1 11207
spec 72 112 17066
subst 17059 17060 16990 17065 17067
refl 17018
law 17069
subst 17058 17016 16990 17068 17070
subst 17022 17023 16992 17056 17071
* 16987 1
+ 70 383
= 17073 17074
* 135 1
+ 461 59
= 17076 17077
all 17078
spec 80 5 1881
spec 17079 245 17080
spec 17075 8951 17081
subst 16989 17018 16992 17072 17082
subst 16989 16992 16980 17015 17083
* 16985 113
* 16987 8766
= 17086 17073
refl 17085
law 17088
subst 17087 113 8951 16555 17089
* 1 8766
= 16982 17091
spec 11300 5 11301
refl 16981
law 17094
subst 17092 777 16985 17093 17095
subst 16984 17085 16986 17090 17096
subst 16984 16986 16980 17084 17097
subst 16983 16981 16980 17098 17095
+ 11021 11822
+ 64 17100
+ 1069 17101
+ 6322 7810
+ 7449 17103
+ 7730 17104
= 17105 1
+ 1069 17100
+ 64 17107
+ 7730 17103
+ 7449 17109
= 17110 11863
= 17109 1
+ 1069 11822
+ 11021 17113
+ 7730 7810
+ 6322 17115
= 17116 11065
+ 7730 1
+ 1 7730
= 17118 17119
spec 15 1069 1881
spec 17120 11822 17121
refl 17114
law 17123
subst 17117 17113 16978 17122 17124
+ 7730 11065
+ 6322 17118
= 17126 17127
+ 7760 8
+ 7760 1
+ 5 17130
= 17129 17131
all 17132
spec 34 1069 1881
spec 17133 11021 17134
spec 17128 11822 17135
subst 17112 17114 16979 17125 17136
refl 17108
law 17138
subst 17111 17107 16979 17137 17139
+ 7730 11863
+ 7449 17118
= 17141 17142
spec 17133 64 17134
spec 17143 17100 17144
subst 17106 17108 16980 17140 17145
* 777 1
+ 11822 17147
+ 1069 17148
+ 7730 16968
= 17150 17118
= 16968 1
+ 64 11021
+ 11822 17153
+ 7449 6322
+ 7810 17155
= 17156 1
+ 11822 11021
+ 64 17158
+ 7810 6322
+ 7449 17160
= 17161 11863
spec 14029 11021 14030
refl 17159
law 17164
subst 17162 17158 17100 17163 17165
+ 7810 11863
= 17167 17011
spec 14208 64 14209
spec 17168 11021 17169
subst 17157 17159 17101 17166 17170
= 16968 13180
= 16967 1
* 16985 1
* 16987 5
= 17175 1
+ 59 1540
+ 69 5031
= 17178 1
+ 64 1540
+ 7449 5031
= 17181 11863
refl 17180
law 17183
subst 17182 1540 11021 11679 17184
= 17178 11683
refl 17177
law 17187
subst 17186 59 64 13240 17188
subst 17179 17180 17153 17185 17189
spec 17075 1 17081
subst 17176 17177 17153 17190 17191
= 16967 64
refl 17147
law 17194
subst 17193 777 16985 17093 17195
subst 17173 17174 17153 17192 17196
refl 17148
law 17198
subst 17172 17147 17153 17197 17199
subst 17152 17154 17101 17171 17200
refl 17149
law 17202
subst 17151 17148 17101 17201 17203
+ 1 16968
= 16969 17205
+ 16014 17148
refl 17207
law 17208
subst 17206 16014 1069 17033 17209
subst 16977 17149 17102 17204 17210
subst 16977 17102 16980 17146 17211
subst 16977 16980 16981 17099 17212
subst 16971 113 17 16976 17213
subst 16961 777 127 16966 17214
mp 16957 16958 17215
intro 17216
mp 16954 1881 17217
intro 17218
gen 17219
mp 116 1881 17220
intro 17221
dne 17222
mp 16950 1881 17223
intro 17224
gen 17225
mp 131 1881 17226
intro 17227
dne 17228
intro 17229
intro 17230
gen 17231
gen 17232
gen 17233
gen 17234
mp 158 16946 17235
intro 17236
+ 4206 1
= 17238 133
imp 17239 89
all 17240
imp 17241 89
+ 4212 1
= 17243 4206
imp 17244 89
all 17245
imp 17246 89
+ 4206 8
= 17248 133
spec 17245 8 1881
+ 4212 18
= 17251 8951
+ 2418 1
= 17251 17253
= 17251 1
+ 112 245
+ 5 17256
+ 1 17257
+ 777 113
+ 2418 8766
= 1 17260
= 17260 1
+ 16985 8951
+ 16987 16911
= 17264 1
+ 1 17256
+ 5 17266
spec 32 17256 11462
+ 245 8951
+ 5 17269
+ 275 16911
+ 17 17271
= 17272 25
= 17271 1
+ 1 4206
+ 5 4212
= 17276 8
spec 11300 112 11301
refl 17275
law 17279
subst 17277 4206 17256 17278 17280
+ 275 8
+ 5 289
= 17282 17283
+ 820 8
+ 5 4743
= 17285 17286
all 17287
spec 34 245 1881
spec 17288 1 17289
spec 17284 112 17290
subst 17274 17275 17266 17281 17291
refl 17270
law 17293
subst 17273 17269 17266 17292 17294
+ 16987 1
+ 17 289
= 17296 17297
spec 11095 245 11096
spec 17298 8951 17299
subst 17265 17270 17267 17295 17300
subst 17265 17267 17258 17268 17301
+ 16985 113
+ 16987 8766
= 17304 17296
refl 17303
law 17306
subst 17305 113 8951 16555 17307
+ 1 8766
= 17260 17309
refl 17259
law 17311
subst 17310 777 16985 17093 17312
subst 17262 17303 17263 17308 17313
subst 17262 17263 17258 17302 17314
subst 17261 17259 17258 17315 17312
+ 17256 13
+ 127 275
+ 17318 11147
= 17319 1
+ 1 16985
+ 112 17321
+ 5 16987
+ 127 17323
= 17324 1
+ 112 16985
+ 1 17326
+ 127 16987
+ 5 17328
= 17329 8
+ 127 25
= 17331 16897
spec 11604 5 11605
spec 17332 245 17333
refl 17327
law 17335
subst 17330 17326 17257 17334 17336
spec 11614 16985 11615
subst 17325 17327 17258 17337 17338
+ 245 13
+ 112 17340
+ 275 11147
+ 127 17342
= 17343 128
= 17342 1
+ 1 777
+ 5 2418
= 17347 8
refl 17346
law 17349
subst 17348 777 16985 17093 17350
spec 17284 5 17290
subst 17345 17346 17321 17351 17352
refl 17341
law 17354
subst 17344 17340 17321 17353 17355
+ 17318 1
+ 127 289
= 17357 17358
+ 777 1
= 17360 11601
all 17361
spec 23 112 1881
spec 17362 245 17363
spec 17359 13 17364
subst 17320 17341 17322 17356 17365
subst 17320 17322 17258 17339 17366
+ 17256 8
+ 17318 18
= 17369 17357
refl 17368
law 17371
subst 17370 8 13 11404 17372
+ 1 18
= 17251 17374
refl 17248
law 17376
subst 17375 4206 17256 17278 17377
subst 17255 17368 17317 17373 17378
subst 17255 17317 17258 17367 17379
subst 17255 17258 17259 17316 17380
subst 17254 113 17 16976 17381
subst 17252 777 127 16966 17382
mp 17249 17250 17383
intro 17384
mp 17247 1881 17385
intro 17386
gen 17387
mp 116 1881 17388
intro 17389
dne 17390
mp 17242 1881 17391
intro 17392
gen 17393
mp 131 1881 17394
intro 17395
dne 17396
intro 17397
intro 17398
gen 17399
gen 17400
gen 17401
gen 17402
mp 145 17237 17403
intro 17404
= 11612 17
spec 15870 8 1881
+ 245 18
= 17408 1
= 17408 13
= 1 1653
subst 17411 8766 112 1881 8773
subst 1487 112 8766 17412 7514
+ 1 16911
+ 1653 5
= 1 17415
= 17415 1
+ 8948 5
= 17418 1
+ 5 9978
spec 32 127 11462
+ 17 777
= 17422 25
spec 11369 1 11370
refl 11613
law 17425
subst 17423 128 9978 17424 17426
+ 8948 1
+ 17 1494
= 17428 17429
spec 11095 127 11096
spec 17430 1 17431
subst 17419 11613 17420 17427 17432
subst 17419 17420 17414 17421 17433
= 17415 13
spec 11369 5 11370
refl 11912
law 17437
subst 17435 8766 16911 17436 17438
subst 17417 16920 17414 17434 17439
subst 17416 11912 17414 17440 17438
+ 127 13
+ 245 11147
= 17443 1
+ 5 1653
= 17445 8
refl 17309
law 17447
subst 17446 8766 16911 17436 17448
all 17284
spec 34 127 1881
spec 17450 1 17451
spec 11603 5 17452
subst 17444 17309 17414 17449 17453
= 17408 1494
refl 11612
law 17456
subst 17455 8 13 11404 17457
subst 17409 17442 17414 17454 17458
subst 17409 17414 11912 17441 17459
subst 17410 8766 112 17413 17460
subst 17409 113 17 16976 17461
mp 17406 17407 17462
intro 17463
mp 15872 1881 17464
intro 17465
gen 17466
mp 116 1881 17467
intro 17468
dne 17469
mp 10662 1881 17470
intro 17471
gen 17472
mp 116 1881 17473
intro 17474
dne 17475
intro 17476
intro 17477
gen 17478
gen 17479
gen 17480
mp 126 17405 17481
intro 17482
= 6971 1
spec 106 0 1881
= 13762 1
subst 17486 5 1 1881 13766
mp 17484 17485 17487
intro 17488
intro 17489
gen 17490
gen 17491
mp 111 17483 17492
intro 17493
= 4359 193
spec 100 51 1881
= 1 6
subst 17497 193 538 6992 16707
subst 6969 538 193 17498 6966
mp 17495 17496 17499
intro 17500
gen 17501
mp 103 17494 17502
intro 17503
spec 95 1 1881
spec 3 1 1881
mp 3 17505 17506
intro 17507
gen 17508
mp 98 17504 17509
intro 17510
= 4341 1
spec 90 0 1881
mp 17512 17513 6975
intro 17514
gen 17515
mp 93 17511 17516
intro 17517
* 69 193
* 5 193
* 17 17520
= 17519 17521
imp 84 17522
all 17523
* 59 0
* 1 0
* 5 17526
= 17525 17527
ind 84
* 69 0
= 17530 1
* 5 0
* 17 0
= 17533 70
= 1 17532
mul0 1
law 17536
refl 17526
law 17538
subst 17535 17526 0 17537 17539
refl 17532
law 17541
subst 17534 0 17526 17540 17542
= 1 17533
mul0 5
law 17545
subst 17544 17532 0 17546 17542
subst 7075 17532 17527 17543 17547
mul0 59
law 17549
subst 17531 0 17527 17548 17550
mp 17528 17529 17551
* 670 6
= 17553 1
+ 82 69
* 670 5
+ 17556 670
= 17557 1
+ 83 69
+ 14449 670
= 17560 1
+ 59 5
* 17 17562
+ 69 17
* 112 17564
= 17565 461
* 17 6
= 1 17567
mulS 5 1
law 17569
refl 17520
law 17571
subst 17568 17520 17562 17570 17572
refl 17563
law 17574
subst 17566 17562 17520 17573 17575
= 1 17565
+ 69 1
* 112 17578
+ 14449 461
= 17579 17580
spec 12046 59 12047
spec 17581 5 17582
subst 17577 17563 17559 17583 17575
subst 17561 17563 17521 17576 17584
= 17557 13543
refl 17555
law 17587
subst 17586 82 83 1881 17588
subst 17558 17559 17521 17585 17589
mulS 69 1
law 17591
subst 17554 17555 17521 17590 17592
intro 17593
gen 17594
mp 17524 17552 17595
gen 17596
gen 17597
mp 87 17518 17598
intro 17599
* 1749 5
= 17601 1
* 1 18
* 5 1749
= 17604 1
+ 6384 64
+ 11822 7449
= 17607 1
+ 70 64
+ 148 7449
+ 148 1
= 17610 17611
spec 66 1 1881
spec 65 5 17613
refl 17609
law 17615
subst 17612 64 59 17614 17616
+ 1 7449
= 17607 17618
spec 65 17 17613
refl 17606
law 17621
subst 17619 6384 70 17620 17622
subst 17608 17609 77 17617 17623
* 5 113
+ 11822 59
= 17625 17626
spec 73 17 11243
spec 17627 5 17628
subst 17605 17606 77 17624 17629
* 1749 1
* 1 1749
= 17631 17632
spec 66 18 1881
spec 17633 1 17634
subst 17602 17603 77 17630 17635
gen 17636
gen 17637
gen 17638
mp 81 17600 17639
intro 17640
* 17 16731
* 17 193
+ 69 17643
= 17642 17644
imp 72 17645
all 17646
* 5 4341
+ 59 17532
= 17648 17649
ind 72
* 17 6971
= 17652 1
= 69 1
+ 59 0
+ 69 0
= 17656 17578
refl 17655
law 17658
subst 17657 0 17532 17547 17659
= 1 17656
add0 59
law 17662
subst 17661 17655 59 17663 17659
subst 17654 17655 17649 17660 17664
= 17652 70
refl 17648
law 17667
subst 17666 4341 1 6975 17668
subst 17653 59 17649 17665 17669
mp 17650 17651 17670
* 112 16745
= 17672 1
* 17 9
* 112 2477
= 17675 1
+ 68 17
* 112 18
+ 17678 112
= 17679 1
+ 71 17
+ 670 148
+ 17682 112
= 17683 1
+ 70 17
+ 69 17685
+ 148 112
+ 670 17687
+ 670 1
= 17688 17689
* 112 6
= 1 17691
mulS 17 1
law 17693
refl 17643
law 17695
subst 17692 17643 17685 17694 17696
refl 17686
law 17698
subst 17690 17685 17643 17697 17699
+ 17682 1
+ 670 17611
= 17701 17702
+ 11817 5
+ 17704 1
+ 11817 8
= 17705 17706
all 17707
spec 23 69 1881
spec 17708 70 17709
spec 17703 17 17710
subst 17684 17686 17644 17700 17711
= 17679 8951
refl 17677
law 17714
subst 17713 68 71 1881 17715
subst 17680 17681 17644 17712 17716
mulS 17 8
law 17718
subst 17676 17677 17644 17717 17719
= 17672 461
addS 5 1
law 17722
refl 17642
law 17724
subst 17721 16731 9 17723 17725
subst 17673 17674 17644 17720 17726
intro 17727
gen 17728
mp 17647 17671 17729
gen 17730
gen 17731
mp 75 17641 17732
intro 17733
= 17520 15312
imp 65 17735
all 17736
= 17526 48
ind 65
= 17532 1
* 0 5
= 1 17741
spec 49 1 1881
refl 48
law 17744
subst 17742 48 0 17743 17745
subst 17740 0 48 17746 17537
mp 17738 17739 17747
= 17567 1
= 17564 1
+ 64 5
* 6 17
= 1 17752
spec 62 1 1881
spec 61 5 17754
refl 15312
law 17756
subst 17753 15312 17751 17755 17757
= 17564 42
refl 17562
law 17760
subst 17759 59 64 1881 17761
subst 17750 17751 15312 17758 17762
subst 17749 17562 15312 17763 17570
intro 17764
gen 17765
mp 17737 17748 17766
gen 17767
mp 67 17734 17768
intro 17769
* 6 193
+ 17520 193
= 17771 17772
imp 61 17773
all 17774
+ 17526 0
= 15424 17776
ind 61
= 15428 1
+ 17532 0
= 1 17780
add0 17526
law 17782
refl 17776
law 17784
subst 17781 17776 17526 17783 17785
subst 7075 17526 17776 17786 17540
subst 17779 0 17776 17787 15432
mp 17777 17778 17788
* 168 6
= 17790 1
+ 13993 168
= 17792 1
+ 60 6
+ 69 5
+ 17795 168
= 17796 1
+ 60 5
s 17798
+ 17795 17
s 17800
= 17801 1
+ 17562 1
s 17803
+ 17564 5
s 17805
= 17806 1
+ 17562 193
+ 17564 6
= 17809 16733
refl 17808
law 17811
subst 17810 17562 17520 17573 17812
= 1 17809
addS 17562 1
law 17815
subst 17814 17808 17804 17816 17812
subst 17807 17808 17772 17813 17817
= 17801 193
+ 17795 1
+ 17578 5
= 17820 17821
+ 760 1
+ 17689 5
= 17823 17824
all 17825
spec 29 59 1881
spec 17826 1 17827
spec 17822 5 17828
refl 17799
law 17830
subst 17819 17798 17803 17829 17831
subst 17802 17804 17772 17818 17832
addS 60 5
law 17834
subst 17797 17799 17772 17833 17835
= 17792 16737
subst 17837 58 60 1881 15552
subst 17793 17794 17772 17836 17838
mulS 6 1
law 17840
subst 17791 15550 17772 17839 17841
intro 17842
gen 17843
mp 17775 17789 17844
gen 17845
mp 63 17770 17846
intro 17847
* 51 193
= 17849 193
imp 56 17850
all 17851
* 51 0
= 17853 0
ind 56
mul0 51
law 17856
mp 17854 17855 17857
* 51 6
= 17859 1
+ 55 51
+ 218 51
= 17862 1
+ 55 0
s 17864
+ 218 0
s 17866
= 17867 1
subst 6985 55 1 1881 6987
= 17867 193
add0 55
law 17871
refl 17865
law 17873
subst 17870 17864 55 17872 17874
subst 17868 6955 193 17869 17875
addS 55 0
law 17877
subst 17863 17865 193 17876 17878
mulS 51 1
law 17880
subst 17860 17861 193 17879 17881
intro 17882
gen 17883
mp 17852 17858 17884
mp 57 17848 17885
intro 17886
= 11189 1
+ 17526 1
+ 17532 5
= 17890 1
= 17890 13
refl 17889
law 17893
subst 17892 17526 0 17537 17894
subst 17891 2 1 17506 17895
mulS 1 0
law 17897
subst 17888 17889 1 17896 17898
gen 17899
mp 54 17887 17900
intro 17901
* 0 193
= 17903 0
imp 49 17904
all 17905
* 0 0
= 17907 0
ind 49
mul0 0
law 17910
mp 17908 17909 17911
* 0 6
= 17913 1
+ 48 0
+ 17741 0
= 17916 1
add0 48
law 17918
subst 17917 48 0 1881 17919
mulS 0 1
law 17921
subst 17914 17915 0 17920 17922
intro 17923
gen 17924
mp 17906 17912 17925
mp 50 17902 17926
intro 17927
= 113 25
imp 17929 9975
= 128 8
= 127 5
imp 17931 17932
all 17933
spec 40 17 1881
spec 17934 5 17935
spec 17930 1 17936
= 135 1
= 16793 1
spec 14 5 6965
subst 17939 13 8 17940 1881
subst 17938 42 8 17941 16829
mp 36 17937 17942
intro 17943
gen 17944
gen 17945
gen 17946
mp 47 17928 17947
intro 17948
+ 17 193
= 17950 16731
imp 17951 37
imp 38 17952
all 17953
= 6971 4341
imp 17955 104
ind 38
subst 17486 4341 1 6975 1881
subst 7082 6971 1 17958 16750
intro 17959
mp 17956 17957 17960
= 16788 9
inj 25 8
law 17963
+ 112 6
= 17965 1
subst 17966 16731 9 17723 1881
= 1 17965
addS 17 1
law 17969
refl 17950
law 17971
subst 17968 17950 16788 17970 17972
subst 16791 17950 9 17967 17973
mp 17962 17964 17974
mp 36 1881 17975
intro 17976
intro 17977
gen 17978
mp 17954 17961 17979
gen 17980
gen 17981
mp 41 17949 17982
intro 17983
+ 112 18
= 17985 1
+ 1749 5
= 17987 1
+ 11147 1
+ 17 112
+ 17990 1
= 17991 11890
spec 11095 17 11096
spec 17992 1 17993
= 17987 13
spec 8952 5 8953
refl 19
law 17997
subst 17995 18 11147 17996 17998
subst 17988 17989 31 17994 17999
= 1 17987
+ 1749 1
= 18002 11889
spec 11914 5 11915
spec 18003 1 18004
subst 18001 19 20 18005 17998
subst 17986 19 31 18000 18006
gen 18007
gen 18008
gen 18009
mp 35 17984 18010
intro 18011
+ 17 13
+ 135 17
= 1 18014
spec 11914 1 11915
spec 11094 5 18016
refl 26
law 18018
subst 18015 26 18013 18017 18019
= 17985 113
refl 20
law 18022
subst 18021 8 13 11404 18023
subst 17986 18013 26 18020 18024
subst 17988 20 26 18025 18005
gen 18026
gen 18027
gen 18028
mp 30 18012 18029
intro 18030
+ 18 193
+ 17 16731
= 18032 18033
imp 21 18034
all 18035
+ 8 0
+ 5 4341
= 18037 18038
ind 21
+ 18 0
= 18041 1
= 18 25
= 1 6971
refl 4341
law 18045
subst 18044 4341 1 6975 18046
refl 8
law 18048
subst 18043 1 4341 18047 18049
add0 8
law 18051
subst 18042 8 18038 18050 18052
mp 18039 18040 18053
+ 1749 6
= 18055 1
s 19
s 17987
= 18058 1
s 20
s 17985
= 18061 1
+ 17 9
+ 112 2477
= 18064 113
= 1 16745
subst 18066 16731 9 17723 16761
refl 18063
law 18068
subst 18065 9 16731 18067 18069
= 1 18064
addS 17 8
law 18072
subst 18071 18063 18060 18073 18069
subst 18062 18063 18033 18070 18074
= 18058 193
refl 18057
law 18077
subst 18076 19 20 1881 18078
subst 18059 18060 18033 18075 18079
addS 18 1
law 18081
subst 18056 18057 18033 18080 18082
intro 18083
gen 18084
mp 18036 18054 18085
gen 18086
gen 18087
mp 24 18031 18088
intro 18089
= 16731 13733
imp 14 18091
all 18092
= 4341 2
ind 14
+ 0 5
= 1 18096
refl 2
law 18098
subst 18097 2 1 17506 18099
subst 17484 1 2 18100 6975
mp 18094 18095 18101
= 2477 1
s 13
= 1 13736
spec 11 1 1881
spec 10 5 18106
subst 18105 13733 18104 18107 13787
= 2477 193
refl 9
law 18110
subst 18109 8 13 1881 18111
subst 18103 18104 13733 18108 18112
subst 16746 9 13733 18113 17723
intro 18114
gen 18115
mp 18093 18102 18116
gen 18117
mp 16 18090 18118
intro 18119
+ 6 193
s 16731
= 18121 18122
imp 10 18123
all 18124
+ 193 0
= 18126 6970
ind 10
+ 6 0
= 18129 1
subst 16685 1 4341 18047 16707
add0 193
law 18132
subst 18130 193 6970 18131 18133
mp 18127 18128 18134
+ 168 6
= 18136 1
s 7
s 13739
= 18139 1
s 9
s 2477
= 18142 193
refl 18141
law 18144
subst 18143 9 16731 18067 18145
= 18139 193
refl 18138
law 18148
subst 18147 7 9 1881 18149
subst 18140 18141 18122 18146 18150
addS 6 1
law 18152
subst 18137 18138 18122 18151 18153
intro 18154
gen 18155
mp 18125 18135 18156
gen 18157
mp 12 18120 18158
intro 18159
+ 0 193
= 18161 193
imp 3 18162
all 18163
+ 0 0
= 18165 0
ind 3
add0 0
law 18168
mp 18166 18167 18169
+ 0 6
= 18171 1
s 2
s 18096
= 18174 193
refl 18173
law 18176
subst 18175 2 1 1881 18177
addS 0 1
law 18179
subst 18172 18173 193 18178 18180
intro 18181
gen 18182
mp 18164 18170 18183
mp 4 18160 18184"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 10
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 12
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 4
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 6
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 3
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 7
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 3
theorem result10 : part10.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part10.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 10 result1
    (link Peanis.Theory.pa target part1.rest 12 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 4 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 3 result8
    (link Peanis.Theory.pa target part8.rest 7 result9
    (link Peanis.Theory.pa target part9.rest 3 result10 bodyOk)))))))))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, ((((((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = n5) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((n9 * n10) = n5) → False)) → False) → (((n9 = (Nat.succ 0)) → False) → (n9 = n5)))) → False)) → False) → ((∀ n9 : Nat, ((((((∀ n10 : Nat, (((n5 + n10) = (Nat.succ 0)) → False)) → False) → (n7 = 0)) → (((((n0 = 0) → (n7 = 0)) → (((((∀ n10 : Nat, (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n7) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ (n14 * n5)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 * n5))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n10 * n9) = n0) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = n5) → False)) → False) → (((n0 = 0) → False) → (((∀ n10 : Nat, (((n5 * n10) = n9) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = n5) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((n9 * n10) = n5) → False)) → False) → (((n9 = (Nat.succ 0)) → False) → (n9 = n5)))) → False)) → False) → False) → (n7 = 0)) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n7) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ (n12 * n5)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * n5))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n7) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n7) * n10))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ (n6 * n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n9 : Nat, ((n3 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n8))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n5) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n7)) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ (n0 + n5))) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = (Nat.succ (n0 + n5))) → False)) → False) → (((n8 = (Nat.succ 0)) → False) → (n8 = (Nat.succ (n0 + n5)))))) → False)) → False) → (n7 = (n6 * (Nat.succ (n0 + n5))))) → (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ (n0 + n5))) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = (Nat.succ (n0 + n5))) → False)) → False) → (((n8 = (Nat.succ 0)) → False) → (n8 = (Nat.succ (n0 + n5)))))) → False)) → False) → False) → (n7 = n6)) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → ((∀ n0 : Nat, ((∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n4) + n7) = n0) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n6)) → False)) → False) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ n4)) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = (Nat.succ n4)) → False)) → False) → (((n7 = (Nat.succ 0)) → False) → (n7 = (Nat.succ n4))))) → False)) → False) → (n6 = (n5 * (Nat.succ n4)))) → (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ n4)) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = (Nat.succ n4)) → False)) → False) → (((n7 = (Nat.succ 0)) → False) → (n7 = (Nat.succ n4))))) → False)) → False) → False) → (n6 = n5)) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ (((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)))) ∧ (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → (∃ n7 : Nat, (∃ n8 : Nat, (((((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = n5)) ∧ (∀ n9 : Nat, ((∃ n10 : Nat, ((n9 * n10) = n5)) → (((n9 = (Nat.succ 0)) → False) → (n9 = n5))))) → (∃ n9 : Nat, (((∃ n10 : Nat, ((n5 + n10) = (Nat.succ 0))) → (n7 = 0)) ∧ (((n0 = 0) → (n7 = 0)) ∧ ((∃ n10 : Nat, ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n7)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ (n14 * n5)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 * n5))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)))))))) ∧ ((n10 * n9) = n0))) ∧ ((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = n5)) → (((n0 = 0) → False) → ((∃ n10 : Nat, ((n5 * n10) = n9)) → False)))))))) ∧ ((((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = n5)) ∧ (∀ n9 : Nat, ((∃ n10 : Nat, ((n9 * n10) = n5)) → (((n9 = (Nat.succ 0)) → False) → (n9 = n5))))) → False) → (n7 = 0))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n7)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ (n12 * n5)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * n5))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n7) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n7) * n10))) + n8)))))))) ∧ ((∃ n9 : Nat, (((Nat.succ (n6 * n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n9 : Nat, (n3 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n8)))))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ (((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)))) ∧ (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n5) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n7)))) → ((((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ (n0 + n5)))) ∧ (∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = (Nat.succ (n0 + n5)))) → (((n8 = (Nat.succ 0)) → False) → (n8 = (Nat.succ (n0 + n5))))))) → (n7 = (n6 * (Nat.succ (n0 + n5))))) ∧ ((((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ (n0 + n5)))) ∧ (∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = (Nat.succ (n0 + n5)))) → (((n8 = (Nat.succ 0)) → False) → (n8 = (Nat.succ (n0 + n5))))))) → False) → (n7 = n6)))))))))))))))) ∧ (∀ n0 : Nat, (∃ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))))) ∧ (((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)))) ∧ (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n4) + n7) = n0)) → (((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n6)))) → ((((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ n4))) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = (Nat.succ n4))) → (((n7 = (Nat.succ 0)) → False) → (n7 = (Nat.succ n4)))))) → (n6 = (n5 * (Nat.succ n4)))) ∧ ((((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ n4))) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = (Nat.succ n4))) → (((n7 = (Nat.succ 0)) → False) → (n7 = (Nat.succ n4)))))) → False) → (n6 = n5))))))))))))))))) :=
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
