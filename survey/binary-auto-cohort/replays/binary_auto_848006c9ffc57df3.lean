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


namespace Replay
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "v n2
s 0
v n0
+ 1 2
v n1
= 3 4
bot
imp 5 6
all 7
imp 8 6
+ 0 0
z
s 11
+ 10 12
s 13
+ 14 2
+ 4 4
= 15 16
imp 17 6
all 18
imp 19 6
imp 9 20
all 21
all 22"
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
* 0 1
= 36 0
all 37
s 0
* 39 1
= 40 1
all 41
* 6 1
* 5 1
+ 44 1
= 43 45
all 46
all 47
* 1 5
= 44 49
all 50
all 51
* 17 8
* 17 5
* 17 1
+ 54 55
= 53 56
all 57
all 58
all 59
* 18 1
+ 55 44
= 61 62
all 63
all 64
all 65
s 17
+ 67 1
= 68 5
bot
imp 69 70
all 71
hyp
v n3
+ 74 74
+ 75 39
s 76
+ 77 1
+ 17 17
= 78 79
imp 80 70
all 81
imp 82 70
v n4
+ 84 84
+ 85 39
s 86
+ 87 1
+ 5 5
= 88 89
imp 90 70
all 91
imp 92 70
= 1 17
s 74
+ 95 5
= 1 96
refl 68
law 98
subst 97 68 5 73 99
refl 5
law 101
subst 94 5 68 100 102
+ 79 39
s 104
s 39
* 106 1
+ 105 107
+ 68 68
= 108 109
+ 96 96
= 78 111
imp 112 70
spec 113 107 73
* 106 5
+ 77 115
= 116 1
+ 1 79
+ 1 118
+ 39 119
+ 39 120
= 1 111
= 111 1
+ 1 17
+ 39 124
+ 125 125
+ 5 74
+ 39 127
+ 128 128
= 129 1
+ 124 125
+ 39 131
+ 127 128
+ 39 133
+ 39 1
= 134 135
= 133 1
+ 39 118
+ 1 138
+ 5 135
+ 39 8
= 140 141
spec 34 1 73
spec 33 39 143
spec 142 118 144
+ 17 125
+ 1 146
+ 74 128
+ 5 148
= 149 8
= 148 1
+ 17 124
+ 39 152
+ 74 127
+ 39 154
= 155 135
+ 74 8
+ 74 1
+ 5 158
= 157 159
+ 84 8
+ 84 1
+ 5 162
= 161 163
all 164
spec 34 17 73
spec 165 1 166
spec 160 17 167
refl 153
law 169
subst 156 152 118 168 170
+ 74 135
+ 39 158
= 172 173
spec 165 39 166
spec 174 124 175
subst 151 153 138 171 176
refl 147
law 178
subst 150 146 138 177 179
+ 127 1
= 181 159
spec 23 1 73
spec 22 17 183
spec 182 125 184
subst 137 147 139 180 185
subst 137 139 120 145 186
refl 132
law 188
subst 136 131 120 187 189
+ 128 1
+ 39 181
= 191 192
+ 39 5
+ 194 1
= 195 141
all 196
spec 23 39 73
spec 197 124 198
spec 193 125 199
subst 130 132 121 190 200
+ 125 68
+ 128 96
= 203 191
= 96 1
+ 39 17
+ 206 1
+ 39 74
+ 208 5
= 209 1
+ 39 25
+ 74 5
+ 39 212
= 213 135
+ 1 74
= 158 215
spec 15 17 73
spec 216 1 217
refl 211
law 219
subst 214 25 124 218 220
+ 208 1
= 222 173
spec 197 17 198
spec 223 1 224
subst 210 211 125 221 225
= 96 13
= 95 1
+ 17 39
spec 216 39 217
+ 74 39
= 1 231
= 231 1
+ 17 0
s 234
+ 74 0
s 236
s 1
= 237 238
add0 17
law 240
refl 235
law 242
subst 239 234 17 241 243
addS 17 0
law 245
subst 233 235 67 244 246
refl 229
law 248
subst 232 229 67 247 249
subst 228 229 206 230 250
subst 227 67 206 251 99
subst 205 207 125 226 252
refl 202
law 254
subst 204 68 125 253 255
+ 1 96
= 111 257
refl 109
law 259
subst 258 68 125 253 260
subst 123 202 126 256 261
subst 123 126 121 201 262
subst 122 109 121 263 260
+ 39 79
+ 39 265
+ 1 1
+ 266 267
+ 39 75
+ 39 269
+ 270 89
= 271 1
+ 265 267
+ 39 273
+ 269 89
+ 39 275
= 276 135
= 275 1
+ 79 267
+ 39 279
+ 75 89
+ 39 281
= 282 135
= 281 1
+ 1 124
+ 17 285
+ 5 127
+ 74 287
= 288 1
+ 1 152
+ 5 154
= 291 8
refl 290
law 293
subst 292 152 118 168 294
spec 160 124 167
subst 289 290 119 295 296
+ 17 267
+ 17 298
+ 74 89
+ 74 300
= 301 158
= 300 1
+ 1 25
+ 5 212
= 305 8
refl 304
law 307
subst 306 25 124 218 308
spec 160 1 167
subst 303 304 285 309 310
refl 299
law 312
subst 302 298 285 311 313
+ 75 1
+ 74 158
= 315 316
+ 84 5
+ 318 1
= 319 161
all 320
spec 23 17 73
spec 321 17 322
spec 317 267 323
subst 284 299 286 314 324
subst 284 286 119 297 325
refl 280
law 327
subst 283 279 119 326 328
+ 269 1
+ 39 315
= 330 331
spec 197 79 198
spec 332 267 333
subst 278 280 120 329 334
refl 274
law 336
subst 277 273 120 335 337
+ 270 1
+ 39 330
= 339 340
spec 197 265 198
spec 341 267 342
subst 272 274 121 338 343
+ 266 107
+ 270 115
= 346 339
= 115 1
+ 39 39
* 349 1
* 349 5
= 351 1
+ 40 40
* 39 5
+ 354 354
= 355 1
+ 1 40
+ 5 354
= 358 8
spec 41 1 73
refl 357
law 361
subst 359 40 1 360 362
+ 1 354
= 355 364
refl 353
law 366
subst 365 40 1 360 367
subst 356 357 267 363 368
= 350 353
* 194 1
+ 40 44
= 371 372
all 373
spec 65 39 73
spec 374 39 375
spec 370 1 376
subst 352 353 267 369 377
= 115 49
= 1 349
= 349 1
+ 39 0
s 382
= 383 238
add0 39
law 385
refl 383
law 387
subst 384 382 39 386 388
addS 39 0
law 390
subst 381 383 106 389 391
refl 349
law 393
subst 380 349 106 392 394
refl 107
law 396
subst 379 106 349 395 397
subst 348 350 267 378 398
refl 345
law 400
subst 347 107 267 399 401
+ 1 115
= 116 403
= 77 1
+ 265 39
+ 269 39
= 407 1
+ 39 104
+ 39 76
= 410 135
= 76 1
+ 17 206
spec 174 17 175
+ 17 229
+ 74 231
= 416 158
refl 415
law 418
subst 417 229 206 230 419
spec 317 39 323
subst 412 415 413 420 421
subst 412 413 265 414 422
refl 409
law 424
subst 411 104 265 423 425
spec 332 39 333
subst 408 409 266 426 427
s 265
= 1 407
+ 265 0
s 431
+ 269 0
s 433
= 434 238
add0 265
law 436
refl 432
law 438
subst 435 431 265 437 439
addS 265 0
law 441
subst 408 432 429 440 442
refl 406
law 444
subst 430 406 429 443 445
= 77 238
refl 105
law 448
subst 447 104 265 423 449
subst 405 429 406 446 450
subst 405 406 266 428 451
refl 108
law 453
subst 404 105 266 452 454
subst 117 345 268 402 455
subst 117 268 121 344 456
subst 117 121 109 264 457
mp 110 114 458
intro 459
subst 93 68 5 103 460
mp 83 73 461
intro 462
gen 463
mp 72 73 464
intro 465
dne 466
intro 467
gen 468
gen 469
intro 470
+ 74 17
* 472 5
= 473 1
* 1 18
* 5 472
= 476 1
* 1 17
+ 478 49
* 5 74
* 5 17
+ 480 481
= 482 1
+ 55 49
* 74 5
+ 485 481
+ 485 1
= 486 487
spec 51 1 73
spec 50 5 489
refl 484
law 491
subst 488 49 44 490 492
+ 1 481
= 482 494
spec 50 17 489
refl 479
law 497
subst 495 478 55 496 498
subst 483 484 62 493 499
* 5 158
+ 480 44
= 501 502
spec 59 1 73
spec 58 17 504
spec 503 5 505
subst 477 479 62 500 506
* 472 1
* 1 472
= 508 509
spec 51 18 73
spec 510 1 511
subst 474 475 62 507 512
gen 513
gen 514
gen 515
mp 66 471 516
intro 517
+ 5 238
* 17 519
* 17 238
+ 54 521
= 520 522
imp 57 523
all 524
+ 1 0
* 5 526
* 5 0
+ 44 528
= 527 529
ind 57
+ 5 0
* 17 532
= 533 1
= 54 1
+ 44 0
+ 54 0
+ 54 1
= 537 538
* 17 0
= 1 540
mul0 5
law 542
refl 528
law 544
subst 541 528 0 543 545
refl 536
law 547
subst 539 0 528 546 548
= 1 537
add0 44
law 551
subst 550 536 44 552 548
subst 535 536 529 549 553
= 533 55
add0 1
law 556
refl 527
law 558
subst 555 526 1 557 559
subst 534 44 529 554 560
mp 530 531 561
+ 17 6
* 74 563
= 564 1
* 17 9
s 18
* 74 567
= 568 1
+ 53 17
* 74 18
+ 571 74
= 572 1
+ 56 17
* 74 17
+ 575 485
+ 576 74
= 577 1
+ 55 17
+ 54 579
+ 485 74
+ 575 581
+ 575 1
= 582 583
* 74 6
= 1 585
mulS 17 1
law 587
refl 521
law 589
subst 586 521 579 588 590
refl 580
law 592
subst 584 579 521 591 593
+ 576 1
+ 575 487
= 595 596
* 84 74
+ 598 5
+ 599 1
+ 598 8
= 600 601
all 602
spec 23 54 73
spec 603 55 604
spec 597 17 605
subst 578 580 522 594 606
= 572 215
refl 570
law 609
subst 608 53 56 73 610
subst 573 574 522 607 611
mulS 17 8
law 613
subst 569 570 522 612 614
* 74 1
= 564 616
addS 5 1
law 618
refl 520
law 620
subst 617 519 9 619 621
subst 565 566 522 615 622
intro 623
gen 624
mp 525 562 625
gen 626
gen 627
mp 60 518 628
intro 629
* 5 238
* 238 5
= 631 632
imp 50 633
all 634
* 1 0
= 636 36
ind 50
= 528 1
* 0 5
= 1 640
spec 37 1 73
refl 36
law 643
subst 641 36 0 642 644
mul0 1
law 646
subst 639 0 36 645 647
mp 637 638 648
* 17 6
= 650 1
+ 44 5
+ 54 17
= 653 1
+ 49 5
* 6 17
= 1 656
spec 47 1 73
spec 46 5 658
refl 632
law 660
subst 657 632 655 659 661
= 653 124
refl 652
law 664
subst 663 44 49 73 665
subst 654 655 632 662 666
mulS 5 1
law 668
subst 651 652 632 667 669
intro 670
gen 671
mp 635 649 672
gen 673
mp 52 630 674
intro 675
* 6 238
+ 631 238
= 677 678
imp 46 679
all 680
* 238 0
+ 636 0
= 682 683
ind 46
* 6 0
= 686 1
= 0 1
+ 528 0
= 1 689
add0 636
law 691
refl 683
law 693
subst 690 683 636 692 694
= 1 528
refl 636
law 697
subst 696 636 0 647 698
subst 688 636 683 695 699
mul0 238
law 701
subst 687 0 683 700 702
mp 684 685 703
* 67 6
= 705 1
+ 43 6
* 67 5
+ 708 67
= 709 1
+ 45 6
+ 54 5
+ 712 67
= 713 1
+ 45 5
s 715
+ 712 17
s 717
= 718 1
+ 652 1
s 720
+ 653 5
s 722
= 723 1
+ 652 238
+ 653 6
+ 1 6
= 726 727
= 1 650
refl 631
law 730
subst 729 631 652 669 731
refl 725
law 733
subst 728 652 631 732 734
= 1 726
addS 652 1
law 737
subst 736 725 721 738 734
subst 724 725 678 735 739
= 718 238
+ 712 1
+ 538 5
= 742 743
+ 575 5
+ 745 1
+ 583 5
= 746 747
all 748
spec 29 44 73
spec 749 1 750
spec 744 5 751
refl 716
law 753
subst 741 715 720 752 754
subst 719 721 678 740 755
addS 45 5
law 757
subst 714 716 678 756 758
+ 1 67
= 709 760
refl 707
law 762
subst 761 43 45 73 763
subst 710 711 678 759 764
mulS 6 1
law 766
subst 706 707 678 765 767
intro 768
gen 769
mp 681 704 770
gen 771
mp 48 676 772
intro 773
* 39 238
= 775 238
imp 41 776
all 777
* 39 0
= 779 0
ind 41
mul0 39
law 782
mp 780 781 783
* 39 6
= 785 1
+ 40 39
+ 354 39
= 788 1
+ 40 0
s 790
+ 354 0
s 792
= 793 1
s 40
s 354
= 796 238
refl 795
law 798
subst 797 40 1 73 799
= 793 238
add0 40
law 802
refl 791
law 804
subst 801 790 40 803 805
subst 794 795 238 800 806
addS 40 0
law 808
subst 789 791 238 807 809
mulS 39 1
law 811
subst 786 787 238 810 812
intro 813
gen 814
mp 778 784 815
mp 42 774 816
intro 817
* 0 238
= 819 0
imp 37 820
all 821
* 0 0
= 823 0
ind 37
mul0 0
law 826
mp 824 825 827
* 0 6
= 829 1
+ 36 0
+ 640 0
= 832 1
add0 36
law 834
subst 833 36 0 73 835
mulS 0 1
law 837
subst 830 831 0 836 838
intro 839
gen 840
mp 822 828 841
mp 38 818 842
intro 843
+ 74 18
= 845 1
+ 472 5
= 847 1
+ 5 17
+ 849 1
+ 17 74
+ 851 1
+ 17 158
= 852 853
+ 212 1
= 855 157
all 856
spec 23 5 73
spec 857 17 858
spec 854 1 859
= 847 13
spec 216 5 217
refl 19
law 863
subst 861 18 849 862 864
subst 848 850 31 860 865
= 1 847
+ 472 1
+ 74 25
= 868 869
spec 321 5 322
spec 870 1 871
subst 867 19 20 872 864
subst 846 19 31 866 873
gen 874
gen 875
gen 876
mp 35 844 877
intro 878
+ 17 13
+ 212 17
= 1 881
spec 321 1 322
spec 856 5 883
refl 26
law 885
subst 882 26 880 884 886
= 845 158
= 25 124
spec 15 5 73
spec 889 1 890
refl 20
law 892
subst 888 8 13 891 893
subst 846 880 26 887 894
subst 848 20 26 895 872
gen 896
gen 897
gen 898
mp 30 879 899
intro 900
+ 18 238
+ 17 519
= 902 903
imp 21 904
all 905
+ 8 0
+ 5 526
= 907 908
ind 21
+ 18 0
= 911 1
= 18 25
= 1 532
refl 526
law 915
subst 914 526 1 557 916
refl 8
law 918
subst 913 1 526 917 919
add0 8
law 921
subst 912 8 908 920 922
mp 909 910 923
+ 472 6
= 925 1
s 19
s 847
= 928 1
s 20
s 845
= 931 1
+ 17 9
+ 74 567
= 934 158
= 1 563
refl 519
law 937
subst 936 519 9 619 938
refl 933
law 940
subst 935 9 519 939 941
= 1 934
addS 17 8
law 944
subst 943 933 930 945 941
subst 932 933 903 942 946
= 928 238
refl 927
law 949
subst 948 19 20 73 950
subst 929 930 903 947 951
addS 18 1
law 953
subst 926 927 903 952 954
intro 955
gen 956
mp 906 924 957
gen 958
gen 959
mp 24 901 960
intro 961
+ 238 5
= 519 963
imp 14 964
all 965
= 526 2
ind 14
= 532 1
+ 0 5
= 1 970
spec 3 1 73
refl 2
law 973
subst 971 2 1 972 974
subst 969 1 2 975 557
mp 967 968 976
= 563 1
= 567 1
s 13
+ 6 17
= 1 981
spec 11 1 73
spec 10 5 983
refl 963
law 985
subst 982 963 980 984 986
= 567 238
refl 9
law 989
subst 988 8 13 73 990
subst 979 980 963 987 991
subst 978 9 963 992 619
intro 993
gen 994
mp 966 977 995
gen 996
mp 16 962 997
intro 998
+ 6 238
s 519
= 1000 1001
imp 10 1002
all 1003
+ 238 0
s 526
= 1005 1006
ind 10
+ 6 0
= 1009 1
= 6 238
refl 238
law 1012
subst 1011 1 526 917 1013
add0 238
law 1015
subst 1010 238 1006 1014 1016
mp 1007 1008 1017
+ 67 6
= 1019 1
s 7
+ 67 5
s 1022
= 1023 1
s 9
s 567
= 1026 238
refl 1025
law 1028
subst 1027 9 519 939 1029
= 1023 238
refl 1021
law 1032
subst 1031 7 9 73 1033
subst 1024 1025 1001 1030 1034
addS 6 1
law 1036
subst 1020 1021 1001 1035 1037
intro 1038
gen 1039
mp 1004 1018 1040
gen 1041
mp 12 999 1042
intro 1043
+ 0 238
= 1045 238
imp 3 1046
all 1047
+ 0 0
= 1049 0
ind 3
add0 0
law 1052
mp 1050 1051 1053
+ 0 6
= 1055 1
s 2
s 970
= 1058 238
refl 1057
law 1060
subst 1059 2 1 73 1061
addS 0 1
law 1063
subst 1056 1057 238 1062 1064
intro 1065
gen 1066
mp 1048 1054 1067
mp 4 1044 1068"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ n0) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, ((((Nat.succ ((n0 + n0) + (Nat.succ 0))) + n2) = (n1 + n1)) → False)) → False)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ n0) + n2) = n1)) → (∃ n2 : Nat, (((Nat.succ ((n0 + n0) + (Nat.succ 0))) + n2) = (n1 + n1)))))) :=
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
