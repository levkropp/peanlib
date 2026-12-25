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
  peanis_table% "v n3
v n4
v n1
* 1 2
v n0
+ 3 4
= 0 5
v n2
+ 4 7
+ 8 3
+ 0 7
z
* 1 11
+ 10 12
= 9 13
* 4 7
* 2 7
* 1 16
+ 15 17
* 0 7
+ 19 12
= 18 20
bot
imp 21 22
imp 14 23
imp 24 22
imp 6 25
all 26
all 27
all 28
all 29
all 30"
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
* 0 1
= 31 0
all 32
* 6 1
* 5 1
+ 35 1
= 34 36
all 37
all 38
* 1 5
= 35 40
all 41
all 42
* 17 8
* 17 5
* 17 1
+ 45 46
= 44 47
all 48
all 49
all 50
* 18 1
+ 46 35
= 52 53
all 54
all 55
all 56
* 45 1
* 17 35
= 58 59
all 60
all 61
all 62
* 1 17
v n4
* 5 17
* 65 66
+ 64 67
v n3
* 69 17
* 65 0
+ 70 71
= 68 72
+ 1 17
* 65 5
+ 74 75
+ 69 17
+ 77 71
= 76 78
hyp
+ 5 69
v n5
* 82 17
+ 81 83
= 84 1
+ 75 1
+ 86 17
+ 83 5
+ 88 69
= 89 1
+ 65 69
= 91 1
+ 17 69
* 82 0
+ 91 94
= 1 95
= 95 1
+ 93 0
add0 93
law 99
+ 93 71
+ 69 65
+ 102 94
+ 102 1
= 103 104
mul0 65
law 106
refl 101
law 108
subst 105 71 0 107 109
+ 1 94
= 95 111
+ 65 1
+ 1 65
= 113 114
spec 15 69 80
spec 115 17 116
refl 78
law 118
subst 112 77 93 117 119
subst 97 101 98 110 120
subst 97 98 93 100 121
subst 96 78 93 122 119
subst 92 93 78 123 117
+ 1 69
= 89 125
= 1 65
refl 69
law 128
subst 127 69 86 80 129
refl 87
law 131
subst 126 86 69 130 132
subst 90 77 78 124 133
* 5 65
+ 135 17
+ 1 136
= 1 89
+ 1 135
+ 139 17
* 17 82
+ 5 141
+ 142 1
+ 141 1
+ 5 144
= 143 145
spec 23 1 80
spec 22 135 147
spec 146 17 148
= 88 1
+ 135 1
+ 1 141
= 144 152
spec 15 135 80
spec 153 1 154
= 88 13
* 82 1
* 1 82
= 157 158
spec 42 65 80
spec 159 5 160
refl 86
law 162
subst 156 75 135 161 163
subst 150 151 139 155 164
subst 126 86 139 165 132
subst 90 140 137 149 166
subst 138 87 137 167 132
+ 74 135
+ 81 141
= 170 1
+ 17 135
+ 1 172
+ 69 141
+ 5 174
= 175 8
+ 69 1
= 177 125
spec 15 17 80
spec 178 135 179
refl 173
law 181
subst 176 172 136 180 182
+ 81 1
+ 5 177
= 184 185
spec 22 17 147
spec 186 135 187
subst 171 173 137 183 188
= 84 184
refl 76
law 191
subst 190 75 135 161 192
subst 85 169 137 189 193
subst 85 137 87 168 194
subst 85 87 78 134 195
mp 79 80 196
* 5 69
* 17 69
* 82 199
+ 198 200
= 201 1
* 86 17
* 88 69
= 204 1
* 65 69
= 206 1
+ 206 94
= 1 208
= 208 1
+ 199 0
add0 199
law 212
+ 199 71
* 69 65
+ 215 94
+ 215 1
= 216 217
refl 214
law 219
subst 218 71 0 107 220
= 208 111
* 65 1
* 1 65
= 223 224
spec 42 69 80
spec 225 17 226
refl 72
law 228
subst 222 70 199 227 229
subst 210 214 211 221 230
subst 210 211 199 213 231
subst 209 72 199 232 229
subst 207 199 72 233 227
* 1 69
= 204 235
refl 203
law 237
subst 236 86 69 130 238
subst 205 70 72 234 239
* 17 65
* 5 241
+ 64 242
= 1 204
* 139 17
* 142 69
= 246 1
* 135 17
+ 64 248
* 141 69
+ 198 250
+ 198 1
= 251 252
= 250 1
* 65 17
* 5 255
* 82 69
* 17 257
= 258 46
spec 159 17 160
refl 256
law 261
subst 259 255 241 260 262
* 141 1
* 17 157
= 264 265
* 69 5
* 267 1
* 69 35
= 268 269
all 270
spec 62 5 80
spec 271 65 272
spec 266 17 273
subst 254 256 242 263 274
refl 249
law 276
subst 253 248 242 275 277
* 142 1
+ 35 264
= 279 280
spec 56 1 80
spec 55 135 282
spec 281 17 283
subst 247 249 243 278 284
subst 236 86 139 165 238
subst 205 245 243 285 286
subst 244 203 243 287 238
= 201 252
= 200 1
* 75 17
* 83 69
= 292 235
refl 291
law 294
subst 293 75 135 161 295
= 1 292
* 83 1
* 82 46
= 298 299
v n6
* 301 5
* 302 1
* 301 35
= 303 304
all 305
spec 62 65 80
spec 306 5 307
spec 300 17 308
subst 297 291 67 309 295
subst 290 291 248 296 310
subst 290 248 256 274 311
subst 290 256 242 263 312
refl 68
law 314
subst 289 67 242 313 315
subst 202 243 203 288 316
subst 202 203 72 240 317
mp 73 197 318
intro 319
intro 320
gen 321
gen 322
gen 323
gen 324
gen 325
intro 326
s 1
* 45 328
* 5 328
* 17 330
= 329 331
imp 60 332
all 333
* 35 0
* 1 0
* 5 336
= 335 337
ind 60
* 45 0
= 340 1
= 0 1
* 5 0
* 17 0
= 344 46
= 1 343
mul0 1
law 347
refl 336
law 349
subst 346 336 0 348 350
refl 343
law 352
subst 345 0 336 351 353
= 1 344
mul0 5
law 356
subst 355 343 0 357 353
subst 342 343 337 354 358
mul0 35
law 360
subst 341 0 337 359 361
mp 338 339 362
* 70 6
= 364 1
+ 58 45
* 70 5
+ 367 70
= 368 1
+ 59 45
* 69 45
+ 371 70
= 372 1
+ 35 5
* 17 374
+ 45 17
* 69 376
* 69 1
= 377 378
* 17 6
= 1 380
mulS 5 1
law 382
refl 330
law 384
subst 381 330 374 383 385
refl 375
law 387
subst 379 374 330 386 388
= 1 377
+ 45 1
* 69 391
+ 371 378
= 392 393
* 65 8
+ 75 223
= 395 396
all 397
spec 50 17 80
spec 398 35 399
spec 394 5 400
subst 390 375 370 401 388
subst 373 375 331 389 402
+ 1 70
= 368 404
refl 366
law 406
subst 405 58 59 80 407
subst 369 370 331 403 408
mulS 45 1
law 410
subst 365 366 331 409 411
intro 412
gen 413
mp 334 363 414
gen 415
gen 416
mp 63 327 417
intro 418
* 77 5
= 420 1
* 1 18
* 5 77
= 423 1
+ 64 40
+ 198 66
= 426 1
+ 46 40
+ 267 66
+ 267 1
= 429 430
spec 42 1 80
spec 41 5 432
refl 428
law 434
subst 431 40 35 433 435
+ 1 66
= 426 437
spec 41 17 432
refl 425
law 440
subst 438 64 46 439 441
subst 427 428 53 436 442
* 5 177
+ 198 35
= 444 445
spec 50 1 80
spec 49 17 447
spec 446 5 448
subst 424 425 53 443 449
* 77 1
* 1 77
= 451 452
spec 42 18 80
spec 453 1 454
subst 421 422 53 450 455
gen 456
gen 457
gen 458
mp 57 419 459
intro 460
+ 5 328
* 17 462
* 17 328
+ 45 464
= 463 465
imp 48 466
all 467
+ 1 0
* 5 469
+ 35 343
= 470 471
ind 48
+ 5 0
* 17 474
= 475 1
= 45 1
+ 35 0
+ 45 0
= 479 391
refl 478
law 481
subst 480 0 343 358 482
= 1 479
add0 35
law 485
subst 484 478 35 486 482
subst 477 478 471 483 487
= 475 46
add0 1
law 490
refl 470
law 492
subst 489 469 1 491 493
subst 476 35 471 488 494
mp 472 473 495
+ 17 6
* 69 497
= 498 1
* 17 9
s 18
* 69 501
= 502 1
+ 44 17
* 69 18
+ 505 69
= 506 1
+ 47 17
+ 70 267
+ 509 69
= 510 1
+ 46 17
+ 45 512
+ 267 69
+ 70 514
+ 70 1
= 515 516
* 69 6
= 1 518
mulS 17 1
law 520
refl 464
law 522
subst 519 464 512 521 523
refl 513
law 525
subst 517 512 464 524 526
+ 509 1
+ 70 430
= 528 529
+ 206 5
+ 531 1
+ 206 8
= 532 533
all 534
spec 23 45 80
spec 535 46 536
spec 530 17 537
subst 511 513 465 527 538
= 506 125
refl 504
law 541
subst 540 44 47 80 542
subst 507 508 465 539 543
mulS 17 8
law 545
subst 503 504 465 544 546
= 498 378
addS 5 1
law 549
refl 463
law 551
subst 548 462 9 550 552
subst 499 500 465 547 553
intro 554
gen 555
mp 468 496 556
gen 557
gen 558
mp 51 461 559
intro 560
* 328 5
= 330 562
imp 41 563
all 564
= 336 31
ind 41
= 343 1
* 0 5
= 1 569
spec 32 1 80
refl 31
law 572
subst 570 31 0 571 573
subst 568 0 31 574 348
mp 566 567 575
= 380 1
= 376 1
+ 40 5
* 6 17
= 1 580
spec 38 1 80
spec 37 5 582
refl 562
law 584
subst 581 562 579 583 585
= 376 74
refl 374
law 588
subst 587 35 40 80 589
subst 578 579 562 586 590
subst 577 374 562 591 383
intro 592
gen 593
mp 565 576 594
gen 595
mp 43 561 596
intro 597
* 6 328
+ 330 328
= 599 600
imp 37 601
all 602
* 328 0
+ 336 0
= 604 605
ind 37
* 6 0
= 608 1
+ 343 0
= 1 610
add0 336
law 612
refl 605
law 614
subst 611 605 336 613 615
subst 342 336 605 616 351
mul0 328
law 618
subst 609 0 605 617 619
mp 606 607 620
s 17
* 622 6
= 623 1
+ 34 6
* 622 5
+ 626 622
= 627 1
+ 36 6
+ 45 5
+ 630 622
= 631 1
+ 36 5
s 633
+ 630 17
s 635
= 636 1
+ 374 1
s 638
+ 376 5
s 640
= 641 1
+ 374 328
+ 376 6
+ 1 6
= 644 645
refl 643
law 647
subst 646 374 330 386 648
= 1 644
addS 374 1
law 651
subst 650 643 639 652 648
subst 642 643 600 649 653
= 636 328
+ 630 1
+ 391 5
= 656 657
+ 70 5
+ 659 1
+ 516 5
= 660 661
all 662
spec 29 35 80
spec 663 1 664
spec 658 5 665
refl 634
law 667
subst 655 633 638 666 668
subst 637 639 600 654 669
addS 36 5
law 671
subst 632 634 600 670 672
+ 1 622
= 627 674
refl 625
law 676
subst 675 34 36 80 677
subst 628 629 600 673 678
mulS 6 1
law 680
subst 624 625 600 679 681
intro 682
gen 683
mp 603 621 684
gen 685
mp 39 598 686
intro 687
* 0 328
= 689 0
imp 32 690
all 691
* 0 0
= 693 0
ind 32
mul0 0
law 696
mp 694 695 697
* 0 6
= 699 1
+ 31 0
+ 569 0
= 702 1
add0 31
law 704
subst 703 31 0 80 705
mulS 0 1
law 707
subst 700 701 0 706 708
intro 709
gen 710
mp 692 698 711
mp 33 688 712
intro 713
+ 77 5
= 715 1
+ 69 18
= 717 1
+ 17 13
+ 69 5
+ 720 17
= 1 721
+ 720 1
+ 69 8
= 723 724
+ 65 5
+ 726 1
+ 65 8
= 727 728
all 729
spec 23 17 80
spec 730 1 731
spec 725 5 732
refl 26
law 734
subst 722 26 719 733 735
= 717 177
= 25 74
spec 15 5 80
spec 738 1 739
refl 20
law 741
subst 737 8 13 740 742
subst 718 719 26 736 743
+ 77 1
+ 69 25
= 745 746
spec 730 5 731
spec 747 1 748
subst 716 20 26 744 749
gen 750
gen 751
gen 752
mp 30 714 753
intro 754
+ 18 328
+ 17 462
= 756 757
imp 21 758
all 759
+ 8 0
+ 5 469
= 761 762
ind 21
+ 18 0
= 765 1
= 18 25
= 1 474
refl 469
law 769
subst 768 469 1 491 770
refl 8
law 772
subst 767 1 469 771 773
add0 8
law 775
subst 766 8 762 774 776
mp 763 764 777
+ 77 6
= 779 1
s 19
s 715
= 782 1
s 20
s 717
= 785 1
+ 17 9
+ 69 501
= 788 177
= 1 497
refl 462
law 791
subst 790 462 9 550 792
refl 787
law 794
subst 789 9 462 793 795
= 1 788
addS 17 8
law 798
subst 797 787 784 799 795
subst 786 787 757 796 800
= 782 328
refl 781
law 803
subst 802 19 20 80 804
subst 783 784 757 801 805
addS 18 1
law 807
subst 780 781 757 806 808
intro 809
gen 810
mp 760 778 811
gen 812
gen 813
mp 24 755 814
intro 815
+ 328 5
= 462 817
imp 14 818
all 819
= 469 2
ind 14
= 474 1
+ 0 5
= 1 824
spec 3 1 80
refl 2
law 827
subst 825 2 1 826 828
subst 823 1 2 829 491
mp 821 822 830
= 497 1
= 501 1
s 13
+ 6 17
= 1 835
spec 11 1 80
spec 10 5 837
refl 817
law 839
subst 836 817 834 838 840
= 501 328
refl 9
law 843
subst 842 8 13 80 844
subst 833 834 817 841 845
subst 832 9 817 846 550
intro 847
gen 848
mp 820 831 849
gen 850
mp 16 816 851
intro 852
+ 6 328
s 462
= 854 855
imp 10 856
all 857
+ 328 0
s 469
= 859 860
ind 10
+ 6 0
= 863 1
= 6 328
refl 328
law 866
subst 865 1 469 771 867
add0 328
law 869
subst 864 328 860 868 870
mp 861 862 871
+ 622 6
= 873 1
s 7
+ 622 5
s 876
= 877 1
s 9
s 501
= 880 328
refl 879
law 882
subst 881 9 462 793 883
= 877 328
refl 875
law 886
subst 885 7 9 80 887
subst 878 879 855 884 888
addS 6 1
law 890
subst 874 875 855 889 891
intro 892
gen 893
mp 858 872 894
gen 895
mp 12 853 896
intro 897
+ 0 328
= 899 328
imp 3 900
all 901
+ 0 0
= 903 0
ind 3
add0 0
law 906
mp 904 905 907
+ 0 6
= 909 1
s 2
s 824
= 912 328
refl 911
law 914
subst 913 2 1 80 915
addS 0 1
law 917
subst 910 911 328 916 918
intro 919
gen 920
mp 902 908 921
mp 4 898 922"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((n1 = ((n0 * n3) + n4)) → (((((n4 + n2) + (n0 * n3)) = ((n1 + n2) + (n0 * 0))) → ((((n4 * n2) + (n0 * (n3 * n2))) = ((n1 * n2) + (n0 * 0))) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((n1 = ((n0 * n3) + n4)) → ((((n4 + n2) + (n0 * n3)) = ((n1 + n2) + (n0 * 0))) ∧ (((n4 * n2) + (n0 * (n3 * n2))) = ((n1 * n2) + (n0 * 0)))))))))) :=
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
