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
  peanis_table% "v n7
v n8
v n5
* 1 2
v n4
+ 3 4
= 0 5
v n6
* 0 7
v n3
* 1 9
v n2
+ 10 11
= 8 12
v n1
+ 4 14
= 15 1
v n0
+ 11 17
= 18 1
* 14 7
z
s 21
+ 9 22
* 1 23
+ 20 24
* 2 7
+ 7 26
* 1 27
+ 17 28
= 25 29
imp 19 30
imp 16 31
imp 13 32
imp 6 33
all 34
all 35
all 36
all 37
all 38
all 39
all 40
all 41
all 42"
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
* 0 1
= 42 0
all 43
s 0
* 1 45
= 46 1
all 47
* 6 1
* 5 1
+ 50 1
= 49 51
all 52
all 53
* 1 5
= 50 55
all 56
all 57
* 17 8
* 17 5
* 17 1
+ 60 61
= 59 62
all 63
all 64
all 65
* 18 1
+ 61 50
= 67 68
all 69
all 70
all 71
* 60 1
* 17 50
= 73 74
all 75
all 76
all 77
v n6
* 5 79
v n8
v n3
+ 82 45
* 81 83
+ 80 84
v n4
* 86 79
+ 85 87
v n5
* 89 79
+ 79 90
* 81 91
+ 1 92
+ 93 87
= 88 94
v n7
* 17 96
v n9
+ 86 45
* 98 99
+ 97 100
+ 101 1
* 79 96
+ 96 103
* 98 104
+ 5 105
+ 106 1
= 102 107
= 101 106
imp 108 109
* 82 81
v n10
+ 89 45
* 112 113
+ 111 114
+ 115 1
= 116 8
= 115 5
imp 117 118
all 119
hyp
spec 40 85 121
spec 120 93 122
spec 110 87 123
* 89 96
+ 101 125
= 126 1
* 81 79
+ 128 84
+ 106 125
= 1 130
= 130 1
+ 1 128
* 81 89
+ 134 86
* 135 79
+ 133 136
* 98 96
+ 5 138
* 98 79
+ 140 89
* 141 96
+ 139 142
= 143 1
* 96 79
+ 133 145
* 81 96
+ 139 147
= 148 1
* 81 82
+ 150 17
+ 133 151
* 98 86
+ 153 82
+ 139 154
= 155 1
+ 128 150
+ 25 157
+ 82 5
+ 138 153
+ 159 160
= 161 1
+ 81 157
+ 98 160
= 164 1
* 79 81
+ 166 81
+ 111 167
+ 138 100
= 1 169
= 169 1
+ 111 81
+ 166 172
* 96 98
* 86 98
+ 175 1
+ 174 176
+ 174 1
+ 175 178
= 177 179
* 81 112
+ 181 8
+ 181 1
+ 5 183
= 182 184
all 185
spec 34 166 121
spec 186 111 187
spec 180 81 188
+ 166 84
+ 174 100
= 191 178
= 100 1
+ 45 82
* 81 194
+ 45 86
* 98 196
= 197 1
+ 81 111
+ 98 1
+ 1 98
= 200 201
spec 15 81 121
spec 202 111 203
* 81 45
+ 205 150
* 98 45
+ 207 153
= 208 1
+ 81 150
+ 98 153
= 211 200
* 98 1
* 1 98
= 213 214
spec 57 81 121
spec 215 82 216
refl 210
law 218
subst 212 150 111 217 219
+ 1 153
= 208 221
spec 47 81 121
refl 206
law 224
subst 222 205 81 223 225
subst 209 210 199 220 226
+ 45 1
* 98 228
+ 207 213
= 229 230
* 112 8
* 112 5
* 112 1
+ 233 234
= 232 235
all 236
spec 65 81 121
spec 237 45 238
spec 231 82 239
subst 198 206 199 227 240
subst 198 199 172 204 241
= 100 213
+ 86 1
+ 1 86
= 244 245
spec 15 82 121
spec 246 45 247
refl 84
law 249
subst 243 83 194 248 250
subst 193 195 172 242 251
refl 190
law 253
subst 192 84 172 252 254
+ 1 100
= 169 256
spec 215 79 216
refl 129
law 259
subst 257 128 166 258 260
subst 171 190 173 255 261
subst 171 173 168 189 262
subst 170 129 168 263 260
+ 111 166
+ 81 265
+ 175 174
+ 98 267
= 268 1
+ 81 166
+ 111 270
+ 98 174
+ 175 272
= 273 176
spec 202 166 203
refl 271
law 276
subst 274 270 167 275 277
+ 98 176
+ 175 200
= 279 280
+ 112 8
+ 112 1
+ 5 283
= 282 284
all 285
spec 34 81 121
spec 286 111 287
spec 281 166 288
subst 269 271 168 278 289
= 164 200
= 160 1
+ 166 111
+ 1 174
= 178 294
spec 15 166 121
spec 295 111 296
+ 166 150
+ 174 153
= 299 178
refl 298
law 301
subst 300 150 111 217 302
= 160 221
refl 157
law 305
subst 304 128 166 258 306
subst 292 298 293 303 307
subst 292 293 265 297 308
refl 163
law 310
subst 291 157 265 309 311
subst 165 266 168 290 312
subst 165 168 129 264 313
+ 1 160
= 161 315
refl 158
law 317
subst 316 25 81 121 318
subst 162 163 129 314 319
+ 17 265
+ 1 321
= 1 161
+ 1 17
+ 324 265
+ 5 82
+ 326 1
+ 82 1
+ 5 328
= 327 329
spec 23 1 121
spec 22 17 331
spec 330 265 332
+ 324 157
+ 326 160
= 335 327
refl 334
law 337
subst 336 157 265 309 338
+ 1 82
= 328 340
spec 15 17 121
spec 341 1 342
subst 316 25 324 343 318
subst 162 334 325 339 344
subst 162 325 322 333 345
subst 323 158 322 346 318
+ 1 166
+ 17 111
+ 348 349
+ 5 174
+ 82 175
+ 351 352
= 353 1
+ 166 349
+ 1 355
+ 174 352
+ 5 357
= 358 8
= 357 1
+ 17 293
+ 174 175
+ 82 362
= 363 328
refl 361
law 365
subst 364 293 265 297 366
+ 174 328
+ 82 178
= 368 369
spec 186 17 187
spec 370 111 371
subst 360 361 321 367 372
refl 356
law 374
subst 359 355 321 373 375
+ 351 1
+ 5 178
= 377 378
spec 22 166 331
spec 379 349 380
subst 354 356 322 376 381
+ 348 151
+ 351 154
= 384 377
= 154 1
+ 111 17
+ 1 175
= 176 388
spec 15 111 121
spec 389 17 390
= 154 340
refl 151
law 393
subst 392 150 111 217 394
subst 386 387 349 391 395
refl 383
law 397
subst 385 151 349 396 398
+ 1 154
= 155 400
= 139 8
refl 133
law 403
subst 402 128 166 258 404
refl 152
law 406
subst 401 133 348 405 407
subst 156 383 350 399 408
subst 156 350 322 382 409
subst 156 322 158 347 410
subst 156 158 129 320 411
+ 139 1
= 148 413
refl 146
law 415
subst 414 145 151 121 416
subst 149 152 129 412 417
* 1 96
+ 139 419
= 143 420
= 1 81
refl 96
law 423
subst 422 96 135 121 424
refl 137
law 426
subst 421 135 96 425 427
subst 144 146 129 418 428
* 89 166
+ 430 166
+ 87 431
+ 1 432
= 1 143
+ 87 430
+ 348 435
* 79 174
+ 125 437
+ 351 438
= 439 1
+ 166 435
+ 1 441
+ 174 438
+ 5 443
= 444 8
= 443 1
+ 166 430
+ 87 447
+ 174 437
+ 125 449
+ 125 1
= 450 451
spec 295 430 296
refl 448
law 454
subst 452 447 431 453 455
+ 174 451
+ 125 178
= 457 458
spec 186 87 187
spec 459 430 460
subst 446 448 432 456 461
refl 442
law 463
subst 445 441 432 462 464
spec 379 435 380
subst 440 442 433 465 466
+ 348 136
+ 351 142
= 469 377
= 142 1
* 89 81
+ 86 472
* 473 79
* 79 98
+ 89 475
* 476 96
= 477 1
* 472 79
+ 87 479
* 475 96
+ 125 481
= 482 451
= 481 1
* 89 128
* 79 138
* 79 1
= 486 487
refl 485
law 489
subst 488 128 166 258 490
* 475 1
* 79 213
= 492 493
* 96 5
* 495 1
* 96 50
= 496 497
all 498
spec 77 89 121
spec 499 81 500
spec 494 79 501
subst 484 485 430 491 502
refl 480
law 504
subst 483 479 430 503 505
* 476 1
* 89 1
+ 508 492
= 507 509
+ 79 5
* 511 1
+ 487 50
= 512 513
all 514
spec 71 86 121
spec 515 472 516
spec 510 79 517
subst 478 480 435 506 518
= 142 419
= 141 1
+ 472 86
+ 475 1
+ 1 475
= 523 524
spec 15 472 121
spec 525 86 526
+ 1 89
= 141 528
spec 215 89 216
refl 135
law 531
subst 529 134 472 530 532
subst 521 522 473 527 533
refl 136
law 535
subst 520 135 473 534 536
subst 471 474 435 519 537
refl 468
law 539
subst 470 136 435 538 540
+ 1 142
= 143 542
subst 543 133 348 405 427
subst 144 468 436 541 544
subst 144 436 433 467 545
subst 434 137 433 546 427
+ 1 431
+ 548 87
+ 437 174
+ 5 550
+ 551 125
= 552 1
+ 431 87
+ 1 554
+ 550 125
+ 5 556
= 557 8
= 556 1
+ 87 166
+ 430 560
+ 437 451
+ 437 1
+ 125 563
= 562 564
* 96 181
+ 566 8
+ 566 1
+ 5 568
= 567 569
all 570
spec 34 430 121
spec 571 87 572
spec 565 166 573
+ 166 87
+ 430 575
+ 174 125
+ 437 577
= 578 563
spec 295 87 296
refl 576
law 581
subst 579 575 560 580 582
+ 550 1
+ 437 178
= 584 585
+ 566 5
+ 587 1
= 588 567
all 589
spec 23 430 121
spec 590 166 591
spec 586 87 592
subst 559 576 561 583 593
subst 559 561 432 574 594
refl 555
law 596
subst 558 554 432 595 597
+ 551 1
+ 5 584
= 599 600
spec 22 431 331
spec 601 87 602
subst 553 555 433 598 603
+ 1 125
= 130 605
= 106 8
= 105 1
+ 90 79
* 81 609
+ 103 96
* 98 611
= 612 1
* 81 90
+ 614 128
* 98 103
+ 616 138
= 617 1
+ 430 128
+ 437 138
= 620 563
refl 619
law 622
subst 621 128 166 258 623
+ 1 138
= 617 625
= 616 1
* 134 79
* 140 96
= 629 419
refl 628
law 631
subst 630 134 472 530 632
= 1 629
* 140 1
* 98 487
= 635 636
* 233 1
* 112 50
= 638 639
all 640
spec 77 81 121
spec 641 89 642
spec 637 79 643
subst 634 628 614 644 632
subst 627 628 479 633 645
subst 627 479 485 502 646
subst 627 485 430 491 647
refl 615
law 649
subst 626 614 430 648 650
subst 618 619 431 624 651
+ 103 1
* 98 653
+ 616 213
= 654 655
spec 237 90 238
spec 656 79 657
subst 613 615 431 652 658
= 105 213
+ 96 1
+ 1 96
= 661 662
spec 15 79 121
spec 663 90 664
refl 92
law 666
subst 660 91 609 665 667
subst 608 610 431 659 668
refl 93
law 670
subst 607 92 431 669 671
refl 94
law 673
subst 606 93 548 672 674
subst 132 549 433 604 675
subst 132 433 137 547 676
subst 132 137 129 429 677
subst 131 94 129 678 674
+ 86 5
* 680 79
+ 681 84
+ 89 17
* 683 96
+ 684 100
+ 419 100
= 685 686
refl 682
law 688
subst 687 680 81 121 689
+ 87 81
+ 111 691
+ 80 692
= 1 685
= 685 1
+ 80 87
+ 696 172
+ 97 125
+ 175 98
+ 698 699
= 700 1
+ 87 172
+ 80 702
+ 125 699
+ 97 704
+ 97 1
= 705 706
+ 125 176
+ 175 451
= 708 709
+ 166 8
+ 166 1
+ 5 712
= 711 713
all 714
spec 34 87 121
spec 715 111 716
spec 710 81 717
refl 703
law 719
subst 707 702 692 718 720
+ 698 1
+ 97 451
= 722 723
+ 111 5
+ 725 1
+ 111 8
= 726 727
all 728
spec 23 80 121
spec 729 87 730
spec 724 172 731
subst 701 703 693 721 732
+ 696 84
+ 698 100
= 735 722
refl 734
law 737
subst 736 84 172 252 738
= 685 256
= 684 1
+ 5 86
* 742 79
+ 17 89
* 744 1
+ 61 508
= 745 746
* 159 1
* 82 1
+ 749 50
= 748 750
all 751
spec 71 5 121
spec 752 86 753
spec 747 79 754
= 684 419
+ 89 1
= 757 528
spec 15 86 121
spec 758 5 759
refl 681
law 761
subst 756 680 742 760 762
subst 741 743 696 755 763
subst 740 681 696 764 689
subst 695 734 697 739 765
subst 695 697 693 733 766
subst 694 682 693 767 689
+ 80 172
+ 769 87
+ 97 699
+ 771 125
= 772 1
+ 172 87
+ 80 774
+ 699 125
+ 97 776
= 777 706
= 776 1
+ 81 87
+ 111 780
+ 98 125
+ 175 782
= 783 176
spec 202 87 203
refl 781
law 786
subst 784 780 691 785 787
+ 699 1
= 789 280
* 89 112
+ 791 5
+ 792 1
+ 791 8
= 793 794
all 795
spec 23 111 121
spec 796 81 797
spec 790 87 798
subst 779 781 692 788 799
refl 775
law 801
subst 778 774 692 800 802
+ 771 1
+ 97 789
= 804 805
spec 729 172 730
spec 806 87 807
subst 773 775 693 803 808
= 126 605
= 101 706
refl 85
law 812
subst 811 84 172 252 813
refl 88
law 815
subst 810 85 769 814 816
subst 127 770 693 809 817
subst 127 693 682 768 818
subst 127 682 129 690 819
subst 127 129 94 679 820
mp 95 124 821
intro 822
intro 823
intro 824
intro 825
gen 826
gen 827
gen 828
gen 829
gen 830
gen 831
gen 832
gen 833
gen 834
intro 835
s 1
* 60 837
* 5 837
* 17 839
= 838 840
imp 75 841
all 842
* 50 0
* 1 0
* 5 845
= 844 846
ind 75
* 60 0
= 849 1
= 0 1
* 5 0
* 17 0
= 853 61
= 1 852
mul0 1
law 856
refl 845
law 858
subst 855 845 0 857 859
refl 852
law 861
subst 854 0 845 860 862
= 1 853
mul0 5
law 865
subst 864 852 0 866 862
subst 851 852 846 863 867
mul0 50
law 869
subst 850 0 846 868 870
mp 847 848 871
* 82 17
* 873 6
= 874 1
+ 73 60
* 873 5
+ 877 873
= 878 1
+ 74 60
* 82 60
+ 881 873
= 882 1
+ 50 5
* 17 884
+ 60 17
* 82 886
= 887 749
* 17 6
= 1 889
mulS 5 1
law 891
refl 839
law 893
subst 890 839 884 892 894
refl 885
law 896
subst 888 884 839 895 897
= 1 887
+ 60 1
* 82 900
+ 881 749
= 901 902
* 86 8
* 86 5
* 86 1
+ 905 906
= 904 907
all 908
spec 65 17 121
spec 909 50 910
spec 903 5 911
subst 899 885 880 912 897
subst 883 885 840 898 913
+ 1 873
= 878 915
refl 876
law 917
subst 916 73 74 121 918
subst 879 880 840 914 919
mulS 60 1
law 921
subst 875 876 840 920 922
intro 923
gen 924
mp 843 872 925
gen 926
gen 927
mp 78 836 928
intro 929
+ 82 17
* 931 5
= 932 1
* 1 18
* 5 931
= 935 1
* 1 17
+ 937 55
* 5 82
* 5 17
+ 939 940
= 941 1
+ 61 55
* 82 5
+ 944 940
+ 944 1
= 945 946
spec 57 1 121
spec 56 5 948
refl 943
law 950
subst 947 55 50 949 951
+ 1 940
= 941 953
spec 56 17 948
refl 938
law 956
subst 954 937 61 955 957
subst 942 943 68 952 958
* 5 328
+ 939 50
= 960 961
spec 65 1 121
spec 64 17 963
spec 962 5 964
subst 936 938 68 959 965
* 931 1
* 1 931
= 967 968
spec 57 18 121
spec 969 1 970
subst 933 934 68 966 971
gen 972
gen 973
gen 974
mp 72 930 975
intro 976
+ 5 837
* 17 978
* 17 837
+ 60 980
= 979 981
imp 63 982
all 983
+ 1 0
* 5 985
+ 50 852
= 986 987
ind 63
+ 5 0
* 17 990
= 991 1
= 60 1
+ 50 0
+ 60 0
= 995 900
refl 994
law 997
subst 996 0 852 867 998
= 1 995
add0 50
law 1001
subst 1000 994 50 1002 998
subst 993 994 987 999 1003
= 991 61
add0 1
law 1006
refl 986
law 1008
subst 1005 985 1 1007 1009
subst 992 50 987 1004 1010
mp 988 989 1011
+ 17 6
* 82 1013
= 1014 1
* 17 9
s 18
* 82 1017
= 1018 1
+ 59 17
* 82 18
+ 1021 82
= 1022 1
+ 62 17
+ 873 944
+ 1025 82
= 1026 1
+ 61 17
+ 60 1028
+ 944 82
+ 873 1030
+ 873 1
= 1031 1032
* 82 6
= 1 1034
mulS 17 1
law 1036
refl 980
law 1038
subst 1035 980 1028 1037 1039
refl 1029
law 1041
subst 1033 1028 980 1040 1042
+ 1025 1
+ 873 946
= 1044 1045
* 86 82
+ 1047 5
+ 1048 1
+ 1047 8
= 1049 1050
all 1051
spec 23 60 121
spec 1052 61 1053
spec 1046 17 1054
subst 1027 1029 981 1043 1055
= 1022 340
refl 1020
law 1058
subst 1057 59 62 121 1059
subst 1023 1024 981 1056 1060
mulS 17 8
law 1062
subst 1019 1020 981 1061 1063
= 1014 749
addS 5 1
law 1066
refl 979
law 1068
subst 1065 978 9 1067 1069
subst 1015 1016 981 1064 1070
intro 1071
gen 1072
mp 984 1012 1073
gen 1074
gen 1075
mp 66 977 1076
intro 1077
* 837 5
= 839 1079
imp 56 1080
all 1081
= 845 42
ind 56
= 852 1
* 0 5
= 1 1086
spec 43 1 121
refl 42
law 1089
subst 1087 42 0 1088 1090
subst 1085 0 42 1091 857
mp 1083 1084 1092
= 889 1
= 886 1
+ 55 5
* 6 17
= 1 1097
spec 53 1 121
spec 52 5 1099
refl 1079
law 1101
subst 1098 1079 1096 1100 1102
= 886 324
refl 884
law 1105
subst 1104 50 55 121 1106
subst 1095 1096 1079 1103 1107
subst 1094 884 1079 1108 892
intro 1109
gen 1110
mp 1082 1093 1111
gen 1112
mp 58 1078 1113
intro 1114
* 6 837
+ 839 837
= 1116 1117
imp 52 1118
all 1119
* 837 0
+ 845 0
= 1121 1122
ind 52
* 6 0
= 1125 1
+ 852 0
= 1 1127
add0 845
law 1129
refl 1122
law 1131
subst 1128 1122 845 1130 1132
subst 851 845 1122 1133 860
mul0 837
law 1135
subst 1126 0 1122 1134 1136
mp 1123 1124 1137
s 17
* 1139 6
= 1140 1
+ 49 6
* 1139 5
+ 1143 1139
= 1144 1
+ 51 6
+ 60 5
+ 1147 1139
= 1148 1
+ 51 5
s 1150
+ 1147 17
s 1152
= 1153 1
+ 884 1
s 1155
+ 886 5
s 1157
= 1158 1
+ 884 837
+ 886 6
+ 1 6
= 1161 1162
refl 1160
law 1164
subst 1163 884 839 895 1165
= 1 1161
addS 884 1
law 1168
subst 1167 1160 1156 1169 1165
subst 1159 1160 1117 1166 1170
= 1153 837
+ 1147 1
+ 900 5
= 1173 1174
+ 873 5
+ 1176 1
+ 1032 5
= 1177 1178
all 1179
spec 29 50 121
spec 1180 1 1181
spec 1175 5 1182
refl 1151
law 1184
subst 1172 1150 1155 1183 1185
subst 1154 1156 1117 1171 1186
addS 51 5
law 1188
subst 1149 1151 1117 1187 1189
+ 1 1139
= 1144 1191
refl 1142
law 1193
subst 1192 49 51 121 1194
subst 1145 1146 1117 1190 1195
mulS 6 1
law 1197
subst 1141 1142 1117 1196 1198
intro 1199
gen 1200
mp 1120 1138 1201
gen 1202
mp 54 1115 1203
intro 1204
* 5 45
= 1206 1
+ 845 1
+ 852 5
= 1209 1
spec 3 1 121
= 1209 13
refl 1208
law 1213
subst 1212 845 0 857 1214
subst 1210 2 1 1211 1215
mulS 1 0
law 1217
subst 1207 1208 1 1216 1218
gen 1219
mp 48 1205 1220
intro 1221
* 0 837
= 1223 0
imp 43 1224
all 1225
* 0 0
= 1227 0
ind 43
mul0 0
law 1230
mp 1228 1229 1231
* 0 6
= 1233 1
+ 42 0
+ 1086 0
= 1236 1
add0 42
law 1238
subst 1237 42 0 121 1239
mulS 0 1
law 1241
subst 1234 1235 0 1240 1242
intro 1243
gen 1244
mp 1226 1232 1245
mp 44 1222 1246
intro 1247
+ 17 837
= 1249 978
imp 1250 37
imp 38 1251
all 1252
= 990 985
= 5 1
imp 1254 1255
ind 38
= 17 1
+ 17 0
= 1259 1
subst 1260 985 1 1007 121
= 1 1259
add0 5
law 1263
refl 990
law 1265
subst 1262 990 5 1264 1266
subst 1258 990 1 1261 1267
intro 1268
mp 1256 1257 1269
s 25
= 1271 9
inj 25 8
law 1273
s 159
= 1275 1
+ 82 6
= 1277 1
subst 1278 978 9 1067 121
= 1 1277
addS 17 1
law 1281
refl 1249
law 1283
subst 1280 1249 1271 1282 1284
subst 1276 1249 9 1279 1285
mp 1272 1274 1286
mp 36 121 1287
intro 1288
intro 1289
gen 1290
mp 1253 1270 1291
gen 1292
gen 1293
mp 41 1248 1294
intro 1295
+ 82 18
= 1297 1
+ 931 5
= 1299 1
+ 5 17
+ 1301 1
+ 17 82
+ 1303 1
+ 17 328
= 1304 1305
+ 159 1
+ 82 8
= 1307 1308
all 1309
spec 23 5 121
spec 1310 17 1311
spec 1306 1 1312
= 1299 13
spec 341 5 342
refl 19
law 1316
subst 1314 18 1301 1315 1317
subst 1300 1302 31 1313 1318
= 1 1299
+ 931 1
+ 82 25
= 1321 1322
+ 680 1
+ 86 8
= 1324 1325
all 1326
spec 23 17 121
spec 1327 5 1328
spec 1323 1 1329
subst 1320 19 20 1330 1317
subst 1298 19 31 1319 1331
gen 1332
gen 1333
gen 1334
mp 35 1296 1335
intro 1336
+ 17 13
+ 159 17
= 1 1339
spec 1327 1 1328
spec 1309 5 1341
refl 26
law 1343
subst 1340 26 1338 1342 1344
= 1297 328
= 25 324
spec 15 5 121
spec 1347 1 1348
refl 20
law 1350
subst 1346 8 13 1349 1351
subst 1298 1338 26 1345 1352
subst 1300 20 26 1353 1330
gen 1354
gen 1355
gen 1356
mp 30 1337 1357
intro 1358
+ 18 837
+ 17 978
= 1360 1361
imp 21 1362
all 1363
+ 8 0
+ 5 985
= 1365 1366
ind 21
+ 18 0
= 1369 1
= 18 25
= 1 990
refl 985
law 1373
subst 1372 985 1 1007 1374
refl 8
law 1376
subst 1371 1 985 1375 1377
add0 8
law 1379
subst 1370 8 1366 1378 1380
mp 1367 1368 1381
+ 931 6
= 1383 1
s 19
s 1299
= 1386 1
s 20
s 1297
= 1389 1
+ 17 9
+ 82 1017
= 1392 328
= 1 1013
refl 978
law 1395
subst 1394 978 9 1067 1396
refl 1391
law 1398
subst 1393 9 978 1397 1399
= 1 1392
addS 17 8
law 1402
subst 1401 1391 1388 1403 1399
subst 1390 1391 1361 1400 1404
= 1386 837
refl 1385
law 1407
subst 1406 19 20 121 1408
subst 1387 1388 1361 1405 1409
addS 18 1
law 1411
subst 1384 1385 1361 1410 1412
intro 1413
gen 1414
mp 1364 1382 1415
gen 1416
gen 1417
mp 24 1359 1418
intro 1419
+ 837 5
= 978 1421
imp 14 1422
all 1423
= 985 2
ind 14
= 990 1
+ 0 5
= 1 1428
refl 2
law 1430
subst 1429 2 1 1211 1431
subst 1427 1 2 1432 1007
mp 1425 1426 1433
= 1013 1
= 1017 1
s 13
+ 6 17
= 1 1438
spec 11 1 121
spec 10 5 1440
refl 1421
law 1442
subst 1439 1421 1437 1441 1443
= 1017 837
refl 9
law 1446
subst 1445 8 13 121 1447
subst 1436 1437 1421 1444 1448
subst 1435 9 1421 1449 1067
intro 1450
gen 1451
mp 1424 1434 1452
gen 1453
mp 16 1420 1454
intro 1455
+ 6 837
s 978
= 1457 1458
imp 10 1459
all 1460
+ 837 0
s 985
= 1462 1463
ind 10
+ 6 0
= 1466 1
= 6 837
refl 837
law 1469
subst 1468 1 985 1375 1470
add0 837
law 1472
subst 1467 837 1463 1471 1473
mp 1464 1465 1474
+ 1139 6
= 1476 1
s 7
+ 1139 5
s 1479
= 1480 1
s 9
s 1017
= 1483 837
refl 1482
law 1485
subst 1484 9 978 1397 1486
= 1480 837
refl 1478
law 1489
subst 1488 7 9 121 1490
subst 1481 1482 1458 1487 1491
addS 6 1
law 1493
subst 1477 1478 1458 1492 1494
intro 1495
gen 1496
mp 1461 1475 1497
gen 1498
mp 12 1456 1499
intro 1500
+ 0 837
= 1502 837
imp 3 1503
all 1504
+ 0 0
= 1506 0
ind 3
add0 0
law 1509
mp 1507 1508 1510
+ 0 6
= 1512 1
s 2
s 1428
= 1515 837
refl 1514
law 1517
subst 1516 2 1 121 1518
addS 0 1
law 1520
subst 1513 1514 837 1519 1521
intro 1522
gen 1523
mp 1505 1511 1524
mp 4 1501 1525"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((n1 = ((n0 * n3) + n4)) → (((n1 * n2) = ((n0 * n5) + n6)) → (((n4 + n7) = n0) → (((n6 + n8) = n0) → (((n7 * n2) + (n0 * (n5 + (Nat.succ 0)))) = (n8 + (n0 * (n2 + (n3 * n2)))))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((n1 = ((n0 * n3) + n4)) → (((n1 * n2) = ((n0 * n5) + n6)) → (((n4 + n7) = n0) → (((n6 + n8) = n0) → (((n7 * n2) + (n0 * (n5 + (Nat.succ 0)))) = (n8 + (n0 * (n2 + (n3 * n2)))))))))))))))))) :=
  exportedNegative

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
