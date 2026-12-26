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
v n5
* 1 5
s 6
= 4 7
bot
imp 8 9
all 10
imp 11 9
v n6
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
* 1 23
s 24
= 4 25
imp 26 9
all 27
imp 28 9
v n4
* 3 25
+ 31 1
= 30 32
imp 33 9
all 34
imp 35 9
imp 36 9
imp 29 37
imp 38 9
v n1
* 1 40
s 41
= 4 42
imp 43 9
all 44
imp 45 9
v n2
* 3 42
+ 48 1
= 47 49
imp 50 9
all 51
imp 52 9
imp 53 9
imp 46 54
imp 55 9
v n7
s 57
+ 58 3
v n14
= 59 60
imp 61 9
all 62
imp 63 9
s 13
+ 65 3
v n12
* 58 67
s 68
= 66 69
imp 70 9
all 71
imp 72 9
v n13
* 3 69
+ 75 13
= 74 76
imp 77 9
all 78
imp 79 9
imp 80 9
imp 73 81
imp 82 9
s 5
+ 84 3
v n10
* 58 86
s 87
= 85 88
imp 89 9
all 90
imp 91 9
v n11
* 3 88
+ 94 5
= 93 95
imp 96 9
all 97
imp 98 9
imp 99 9
imp 92 100
imp 101 9
s 30
+ 103 3
v n8
* 58 105
s 106
= 104 107
imp 108 9
all 109
imp 110 9
v n9
* 3 107
+ 113 30
= 112 114
imp 115 9
all 116
imp 117 9
imp 118 9
imp 111 119
imp 120 9
s 23
+ 122 3
s 58
* 124 67
s 125
= 123 126
imp 127 9
all 128
imp 129 9
* 3 126
+ 131 23
= 74 132
imp 133 9
all 134
imp 135 9
imp 136 9
imp 130 137
imp 138 9
s 47
+ 140 3
* 124 86
s 142
= 141 143
imp 144 9
all 145
imp 146 9
* 3 143
+ 148 47
= 93 149
imp 150 9
all 151
imp 152 9
imp 153 9
imp 147 154
imp 155 9
s 40
+ 157 3
* 124 105
s 159
= 158 160
imp 161 9
all 162
imp 163 9
* 3 160
+ 165 40
= 112 166
imp 167 9
all 168
imp 169 9
imp 170 9
imp 164 171
imp 172 9
* 2 5
= 47 174
= 40 30
+ 30 23
= 3 177
imp 178 9
imp 176 179
imp 180 9
imp 181 9
imp 175 182
imp 183 9
imp 184 9
+ 174 1
= 47 186
= 40 177
= 3 23
imp 189 9
imp 188 190
imp 191 9
imp 192 9
imp 187 193
imp 194 9
imp 185 195
imp 173 196
imp 156 197
imp 139 198
imp 121 199
imp 102 200
imp 83 201
imp 64 202
all 203
all 204
all 205
all 206
all 207
all 208
all 209
* 58 5
s 211
= 4 212
imp 213 9
all 214
imp 215 9
* 3 212
+ 217 1
= 13 218
imp 219 9
all 220
imp 221 9
imp 222 9
imp 216 223
imp 224 9
* 58 23
s 226
= 4 227
imp 228 9
all 229
imp 230 9
* 3 227
+ 232 1
= 30 233
imp 234 9
all 235
imp 236 9
imp 237 9
imp 231 238
imp 239 9
* 58 40
s 241
= 4 242
imp 243 9
all 244
imp 245 9
* 3 242
+ 247 1
= 47 248
imp 249 9
all 250
imp 251 9
imp 252 9
imp 246 253
imp 254 9
imp 255 9
imp 240 256
imp 257 9
imp 258 9
imp 225 259
imp 260 9
imp 261 9
imp 210 262
imp 263 9
imp 264 9
imp 56 265
imp 266 9
imp 267 9
imp 39 268
imp 269 9
imp 270 9
imp 22 271
imp 272 9
imp 273 9
all 274
imp 275 9
imp 276 9
all 277
imp 278 9
imp 279 9
all 280
imp 281 9
imp 282 9
all 283
imp 284 9
imp 285 9
all 286
imp 287 9
imp 288 9
all 289
imp 290 9
imp 291 9
all 292
imp 293 9
s 74
+ 295 3
= 296 212
imp 297 9
all 298
imp 299 9
+ 217 74
= 13 301
imp 302 9
all 303
imp 304 9
imp 305 9
imp 300 306
imp 307 9
s 67
+ 309 3
= 310 227
imp 311 9
all 312
imp 313 9
+ 232 67
= 30 315
imp 316 9
all 317
imp 318 9
imp 319 9
imp 314 320
imp 321 9
s 93
+ 323 3
= 324 242
imp 325 9
all 326
imp 327 9
+ 247 93
= 47 329
imp 330 9
all 331
imp 332 9
imp 333 9
imp 328 334
imp 335 9
imp 336 9
imp 322 337
imp 338 9
imp 339 9
imp 308 340
imp 341 9
imp 342 9
imp 210 343
imp 344 9
imp 345 9
imp 56 346
imp 347 9
imp 348 9
imp 39 349
imp 350 9
imp 351 9
imp 22 352
imp 353 9
imp 354 9
all 355
imp 356 9
imp 357 9
all 358
imp 359 9
imp 360 9
all 361
imp 362 9
imp 363 9
all 364
imp 365 9
imp 366 9
all 367
imp 368 9
imp 369 9
all 370
imp 371 9
imp 372 9
all 373
imp 374 9
s 86
+ 376 3
= 377 212
imp 378 9
all 379
imp 380 9
+ 217 86
= 13 382
imp 383 9
all 384
imp 385 9
imp 386 9
imp 381 387
imp 388 9
s 112
+ 390 3
= 391 227
imp 392 9
all 393
imp 394 9
+ 232 112
= 30 396
imp 397 9
all 398
imp 399 9
imp 400 9
imp 395 401
imp 402 9
s 105
+ 404 3
= 405 242
imp 406 9
all 407
imp 408 9
+ 247 105
= 47 410
imp 411 9
all 412
imp 413 9
imp 414 9
imp 409 415
imp 416 9
imp 417 9
imp 403 418
imp 419 9
imp 420 9
imp 389 421
imp 422 9
imp 423 9
imp 210 424
imp 425 9
imp 426 9
imp 56 427
imp 428 9
imp 429 9
imp 39 430
imp 431 9
imp 432 9
imp 22 433
imp 434 9
imp 435 9
all 436
imp 437 9
imp 438 9
all 439
imp 440 9
imp 441 9
all 442
imp 443 9
imp 444 9
all 445
imp 446 9
imp 447 9
all 448
imp 449 9
imp 450 9
all 451
imp 452 9
imp 453 9
all 454
imp 455 9
imp 196 456
imp 375 457
all 458
all 459
all 460
all 461
all 462
all 463
+ 1 3
= 465 23
imp 466 9
all 467
imp 468 9
= 465 47
imp 470 9
all 471
imp 472 9
= 465 40
imp 474 9
all 475
imp 476 9
* 40 3
= 478 23
imp 479 9
all 480
imp 481 9
= 478 47
imp 483 9
all 484
imp 485 9
= 3 1
imp 486 487
imp 482 488
all 489
imp 490 9
imp 477 491
imp 492 9
imp 493 9
imp 473 494
imp 495 9
imp 496 9
imp 469 497
imp 498 9
imp 456 499
all 500
all 501
all 502
imp 456 9
all 504
imp 505 9
imp 506 9
all 507
imp 508 9
imp 477 509
all 510
= 405 212
imp 512 9
all 513
imp 514 9
+ 217 105
= 13 516
imp 517 9
all 518
imp 519 9
imp 520 9
imp 515 521
imp 522 9
= 377 227
imp 524 9
all 525
imp 526 9
+ 232 86
= 30 528
imp 529 9
all 530
imp 531 9
imp 532 9
imp 527 533
imp 534 9
= 391 242
imp 536 9
all 537
imp 538 9
+ 247 112
= 47 540
imp 541 9
all 542
imp 543 9
imp 544 9
imp 539 545
imp 546 9
imp 547 9
imp 535 548
imp 549 9
imp 550 9
imp 523 551
imp 552 9
imp 553 9
imp 210 554
imp 555 9
imp 556 9
imp 56 557
imp 558 9
imp 559 9
imp 39 560
imp 561 9
imp 562 9
imp 22 563
imp 564 9
imp 565 9
all 566
imp 567 9
imp 568 9
all 569
imp 570 9
imp 571 9
all 572
imp 573 9
imp 574 9
all 575
imp 576 9
imp 577 9
all 578
imp 579 9
imp 580 9
all 581
imp 582 9
imp 583 9
all 584
imp 585 9
imp 586 9
all 587
imp 588 9
imp 490 589
imp 477 590
imp 473 591
all 592
all 593
* 2 93
= 105 595
= 57 86
+ 86 112
= 13 598
imp 599 9
imp 597 600
imp 601 9
imp 602 9
imp 596 603
imp 604 9
imp 605 9
+ 595 1
= 105 607
= 57 598
= 13 112
imp 610 9
imp 609 611
imp 612 9
imp 613 9
imp 608 614
imp 615 9
imp 606 616
= 105 47
= 93 5
imp 618 619
imp 196 620
imp 617 621
all 622
all 623
all 624
all 625
all 626
all 627
all 628
all 629
all 630
all 631
all 632
all 633
= 465 93
imp 635 9
all 636
imp 637 9
= 465 86
imp 639 9
all 640
imp 641 9
= 465 5
imp 643 9
all 644
imp 645 9
= 465 30
imp 647 9
all 648
imp 649 9
= 57 40
= 13 3
= 86 30
= 112 23
imp 654 9
imp 653 655
imp 656 9
imp 652 657
imp 651 658
imp 196 659
imp 617 660
imp 650 661
imp 646 662
imp 642 663
imp 638 664
all 665
all 666
all 667
all 668
all 669
all 670
all 671
all 672
all 673
all 674
all 675
all 676
= 465 13
imp 678 9
all 679
imp 680 9
= 66 23
imp 682 9
all 683
imp 684 9
imp 196 685
imp 681 686
all 687
all 688
all 689
all 690
all 691
all 692
= 40 3
imp 694 9
imp 196 695
imp 650 696
imp 646 697
all 698
all 699
all 700
all 701
all 702
all 703
= 5 47
= 30 40
= 23 3
imp 707 9
imp 706 708
imp 709 9
imp 705 710
imp 707 705
imp 706 712
imp 713 9
imp 711 714
imp 715 9
imp 456 716
imp 375 717
all 718
all 719
all 720
all 721
all 722
all 723
imp 724 9
imp 704 725
imp 726 9
imp 727 9
imp 693 728
imp 729 9
imp 730 9
imp 677 731
imp 732 9
imp 733 9
imp 634 734
imp 735 9
imp 736 9
imp 594 737
imp 738 9
imp 739 9
imp 511 740
imp 741 9
imp 742 9
imp 503 743
imp 744 9
imp 745 9
imp 464 746
imp 747 9
imp 748 9
imp 294 749
imp 750 9"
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
= 59 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 55 5
imp 94 89
all 95
imp 96 89
all 97
= 59 0
imp 99 89
all 100
imp 101 89
all 102
= 8 5
imp 104 89
all 105
imp 106 89
all 107
= 2 5
imp 109 89
all 110
imp 111 89
all 112
= 8 6
imp 114 89
all 115
imp 116 89
all 117
= 5 1
= 25 5
imp 120 89
all 121
imp 122 89
imp 119 123
all 124
all 125
v n3
+ 127 1
= 128 17
imp 129 89
all 130
imp 131 89
= 128 5
imp 133 89
all 134
imp 135 89
imp 123 136
imp 132 137
all 138
all 139
all 140
v n4
+ 142 1
= 143 127
imp 144 89
all 145
imp 146 89
+ 142 17
+ 148 1
+ 127 5
= 149 150
imp 151 89
all 152
imp 153 89
imp 123 154
imp 147 155
all 156
all 157
all 158
all 159
* 142 17
+ 161 1
* 127 5
= 162 163
imp 164 89
all 165
imp 166 89
imp 123 167
imp 147 168
all 169
all 170
all 171
all 172
+ 150 1
= 174 18
imp 175 89
all 176
imp 177 89
imp 178 132
all 179
all 180
all 181
s 17
+ 183 1
= 184 6
imp 185 89
all 186
imp 187 89
imp 123 188
all 189
all 190
= 7 5
imp 192 89
all 193
imp 194 89
imp 195 89
all 196
= 184 5
imp 198 89
all 199
imp 200 89
imp 119 89
imp 201 202
all 203
all 204
= 1 0
imp 206 89
s 1
= 5 208
imp 209 89
all 210
imp 211 89
imp 207 212
all 213
imp 123 89
= 8 17
imp 216 89
all 217
imp 218 89
imp 215 219
all 220
all 221
imp 202 201
imp 123 223
all 224
all 225
imp 219 119
imp 123 227
all 228
all 229
= 8 0
imp 231 206
all 232
all 233
* 17 208
* 5 208
= 235 236
imp 237 37
imp 132 238
all 239
all 240
all 241
all 238
all 243
all 244
s 51
+ 246 1
v n5
* 51 248
s 249
= 247 250
imp 251 89
all 252
imp 253 89
v n6
* 1 250
+ 256 51
= 255 257
imp 258 89
all 259
imp 260 89
imp 261 89
imp 254 262
imp 263 89
* 51 127
s 265
= 247 266
imp 267 89
all 268
imp 269 89
* 1 266
+ 271 51
= 142 272
imp 273 89
all 274
imp 275 89
imp 276 89
imp 270 277
imp 278 89
* 51 5
s 280
= 247 281
imp 282 89
all 283
imp 284 89
* 1 281
+ 286 51
= 17 287
imp 288 89
all 289
imp 290 89
imp 291 89
imp 285 292
imp 293 89
v n7
s 295
+ 296 1
= 297 0
imp 298 89
all 299
imp 300 89
s 255
+ 302 1
v n12
* 296 304
s 305
= 303 306
imp 307 89
all 308
imp 309 89
v n13
* 1 306
+ 312 255
= 311 313
imp 314 89
all 315
imp 316 89
imp 317 89
imp 310 318
imp 319 89
s 248
+ 321 1
v n10
* 296 323
s 324
= 322 325
imp 326 89
all 327
imp 328 89
v n11
* 1 325
+ 331 248
= 330 332
imp 333 89
all 334
imp 335 89
imp 336 89
imp 329 337
imp 338 89
s 142
+ 340 1
v n8
* 296 342
s 343
= 341 344
imp 345 89
all 346
imp 347 89
v n9
* 1 344
+ 350 142
= 349 351
imp 352 89
all 353
imp 354 89
imp 355 89
imp 348 356
imp 357 89
s 127
+ 359 1
s 296
* 361 304
s 362
= 360 363
imp 364 89
all 365
imp 366 89
* 1 363
+ 368 127
= 311 369
imp 370 89
all 371
imp 372 89
imp 373 89
imp 367 374
imp 375 89
* 361 323
s 377
= 184 378
imp 379 89
all 380
imp 381 89
* 1 378
+ 383 17
= 330 384
imp 385 89
all 386
imp 387 89
imp 388 89
imp 382 389
imp 390 89
* 361 342
s 392
= 7 393
imp 394 89
all 395
imp 396 89
* 1 393
+ 398 5
= 349 399
imp 400 89
all 401
imp 402 89
imp 403 89
imp 397 404
imp 405 89
* 246 248
= 17 407
= 5 142
+ 142 127
= 1 410
imp 411 89
imp 409 412
imp 413 89
imp 414 89
imp 408 415
imp 416 89
imp 417 89
+ 407 51
= 17 419
= 5 410
= 1 127
imp 422 89
imp 421 423
imp 424 89
imp 425 89
imp 420 426
imp 427 89
imp 418 428
imp 406 429
imp 391 430
imp 376 431
imp 358 432
imp 339 433
imp 320 434
imp 301 435
all 436
all 437
all 438
all 439
all 440
all 441
all 442
imp 294 89
imp 279 444
imp 445 89
imp 446 89
imp 264 447
imp 448 89
imp 449 89
imp 443 450
imp 451 89
imp 452 89
imp 294 453
imp 454 89
imp 455 89
imp 279 456
imp 457 89
imp 458 89
imp 264 459
imp 460 89
imp 461 89
all 462
imp 463 89
imp 464 89
all 465
imp 466 89
imp 467 89
all 468
imp 469 89
imp 470 89
all 471
imp 472 89
imp 473 89
all 474
imp 475 89
imp 476 89
all 477
imp 478 89
v n14
= 297 480
imp 481 89
all 482
imp 483 89
imp 484 435
all 485
all 486
all 487
all 488
all 489
all 490
all 491
* 296 248
s 493
= 247 494
imp 495 89
all 496
imp 497 89
* 1 494
+ 499 51
= 255 500
imp 501 89
all 502
imp 503 89
imp 504 89
imp 498 505
imp 506 89
* 296 127
s 508
= 247 509
imp 510 89
all 511
imp 512 89
* 1 509
+ 514 51
= 142 515
imp 516 89
all 517
imp 518 89
imp 519 89
imp 513 520
imp 521 89
* 296 5
s 523
= 247 524
imp 525 89
all 526
imp 527 89
* 1 524
+ 529 51
= 17 530
imp 531 89
all 532
imp 533 89
imp 534 89
imp 528 535
imp 536 89
imp 537 89
imp 522 538
imp 539 89
imp 540 89
imp 507 541
imp 542 89
imp 543 89
imp 492 544
imp 545 89
imp 546 89
imp 294 547
imp 548 89
imp 549 89
imp 279 550
imp 551 89
imp 552 89
imp 264 553
imp 554 89
imp 555 89
all 556
imp 557 89
imp 558 89
all 559
imp 560 89
imp 561 89
all 562
imp 563 89
imp 564 89
all 565
imp 566 89
imp 567 89
all 568
imp 569 89
imp 570 89
all 571
imp 572 89
imp 573 89
all 574
imp 575 89
+ 51 1
= 577 6
imp 578 89
all 579
imp 580 89
all 581
= 577 17
imp 583 89
all 584
imp 585 89
= 577 5
imp 587 89
all 588
imp 589 89
= 577 69
imp 591 89
all 592
imp 593 89
imp 590 594
imp 586 595
all 596
all 597
* 127 1
= 599 17
imp 600 89
all 601
imp 602 89
= 599 69
imp 604 89
all 605
imp 606 89
imp 603 607
all 608
all 609
all 610
imp 188 123
all 612
all 613
= 25 69
imp 615 89
all 616
imp 617 89
imp 590 618
all 619
all 620
= 8 127
imp 622 89
all 623
imp 624 89
= 59 17
imp 626 89
all 627
imp 628 89
imp 625 629
imp 590 630
all 631
imp 136 89
imp 632 633
imp 634 89
imp 635 89
imp 590 636
imp 637 89
imp 638 89
all 639
imp 640 89
all 641
all 642
= 7 359
imp 644 89
all 645
imp 646 89
* 359 1
+ 648 5
= 649 17
imp 650 89
all 651
imp 652 89
imp 653 89
imp 647 654
imp 655 89
imp 656 89
all 657
imp 658 89
all 659
all 660
* 183 127
s 662
= 7 663
imp 664 89
all 665
imp 666 89
* 663 1
+ 668 5
= 669 142
imp 670 89
all 671
imp 672 89
imp 673 89
imp 667 674
imp 675 89
* 1 663
+ 677 5
= 142 678
imp 679 89
all 680
imp 681 89
imp 682 89
imp 667 683
imp 684 89
imp 676 685
all 686
all 687
all 688
all 689
imp 685 89
all 691
imp 692 89
all 693
all 694
all 695
imp 590 212
all 697
* 5 5
* 5 699
s 700
= 58 701
imp 702 89
all 703
imp 704 89
imp 590 705
all 706
* 127 17
* 708 59
* 163 70
= 709 710
all 711
all 712
all 713
all 714
= 577 142
imp 716 89
all 717
imp 718 89
= 8 142
imp 720 89
all 721
imp 722 89
= 59 248
imp 724 89
all 725
imp 726 89
imp 723 727
imp 590 728
all 729
= 25 127
imp 731 89
all 732
imp 733 89
= 7 17
imp 735 89
all 736
imp 737 89
* 183 248
s 739
* 740 5
* 359 248
s 742
* 743 1
s 744
= 741 745
imp 746 89
all 747
imp 748 89
imp 749 89
all 750
imp 751 89
imp 738 752
imp 734 753
imp 730 754
imp 719 755
all 756
all 757
all 758
all 759
s 70
* 5 761
+ 762 1
* 17 763
s 764
s 69
* 766 761
= 765 767
all 768
all 769
all 770
= 59 127
imp 772 89
all 773
imp 774 89
imp 219 775
imp 590 776
all 777
= 7 127
imp 779 89
all 780
imp 781 89
* 6 142
s 783
* 784 1
* 359 142
s 786
* 787 17
s 788
= 785 789
imp 790 89
all 791
imp 792 89
imp 782 793
all 794
imp 795 89
all 796
imp 797 89
imp 778 798
imp 586 799
all 800
all 801
s 648
+ 708 5
* 803 804
+ 17 805
* 1 804
+ 807 17
* 808 359
+ 809 5
= 806 810
all 811
all 812
all 813
all 814
= 184 787
imp 816 89
all 817
imp 818 89
* 1 787
+ 820 17
= 248 821
imp 822 89
all 823
imp 824 89
imp 825 89
imp 819 826
imp 827 89
* 787 1
= 829 5
imp 830 89
all 831
imp 832 89
+ 248 5
= 834 821
imp 835 89
all 836
imp 837 89
imp 838 89
imp 819 839
imp 840 89
imp 833 841
imp 828 842
all 843
all 844
all 845
all 846
all 847
= 577 127
imp 849 89
all 850
imp 851 89
= 59 142
imp 853 89
all 854
imp 855 89
imp 625 856
imp 590 857
all 858
= 5 821
imp 860 89
all 861
imp 862 89
imp 863 89
imp 819 864
imp 865 89
= 184 248
imp 867 89
all 868
imp 869 89
* 183 255
s 871
= 7 872
imp 873 89
all 874
imp 875 89
* 1 872
+ 877 5
= 295 878
imp 879 89
all 880
imp 881 89
imp 882 89
imp 876 883
imp 884 89
= 127 878
imp 886 89
all 887
imp 888 89
imp 889 89
imp 876 890
imp 891 89
imp 885 892
imp 870 893
all 894
all 895
imp 896 89
imp 866 897
imp 898 89
imp 899 89
all 900
imp 901 89
imp 625 902
imp 859 903
imp 852 904
all 905
all 906
all 907
all 908
imp 685 723
all 910
all 911
all 912
all 913
imp 215 738
all 915
all 916
= 341 321
imp 918 89
all 919
imp 920 89
* 340 5
+ 922 127
= 923 248
* 340 1
+ 925 17
= 926 248
imp 927 219
imp 924 928
imp 921 929
all 930
all 931
all 932
all 933
all 934
all 935
= 184 359
imp 937 89
all 938
imp 939 89
+ 648 17
= 941 142
imp 942 89
all 943
imp 944 89
imp 945 89
imp 940 946
imp 947 89
= 649 142
imp 949 89
all 950
imp 951 89
imp 952 89
imp 647 953
imp 954 89
imp 955 119
imp 948 956
all 957
all 958
all 959
all 960
imp 685 676
all 962
all 963
all 964
all 965
= 7 787
imp 967 89
all 968
imp 969 89
+ 820 5
= 248 971
imp 972 89
all 973
imp 974 89
imp 975 89
imp 970 976
imp 977 89
imp 978 119
imp 828 979
all 980
all 981
all 982
all 983
all 984
= 143 5
imp 986 89
all 987
imp 988 89
* 183 142
s 990
= 7 991
imp 992 89
all 993
imp 994 89
* 1 991
+ 996 5
= 127 997
imp 998 89
all 999
imp 1000 89
imp 1001 89
imp 995 1002
imp 1003 89
imp 885 1004
imp 870 1005
all 1006
all 1007
imp 1008 89
all 1009
imp 1010 89
imp 989 1011
imp 632 1012
imp 590 1013
all 1014
all 1015
all 1016
all 1017
s 922
= 360 1019
imp 1020 89
all 1021
imp 1022 89
* 1 1019
+ 1024 127
= 17 1025
imp 1026 89
all 1027
imp 1028 89
imp 1029 89
imp 1023 1030
imp 1031 89
= 184 255
imp 1033 89
all 1034
imp 1035 89
* 183 295
s 1037
= 7 1038
imp 1039 89
all 1040
imp 1041 89
* 1 1038
+ 1043 5
= 342 1044
imp 1045 89
all 1046
imp 1047 89
imp 1048 89
imp 1042 1049
imp 1050 89
imp 1051 685
imp 1036 1052
all 1053
all 1054
imp 1055 89
imp 1032 1056
imp 1057 89
imp 1058 89
all 1059
imp 1060 89
imp 1061 89
all 1062
imp 1063 89
all 1064
all 1065
all 1066
all 1067
* 183 342
s 1069
= 7 1070
imp 1071 89
all 1072
imp 1073 89
* 1 1070
+ 1075 5
= 349 1076
imp 1077 89
all 1078
imp 1079 89
imp 1080 89
imp 1074 1081
imp 1082 89
imp 1083 885
imp 870 1084
all 1085
all 1086
= 184 127
imp 1088 89
all 1089
imp 1090 89
= 248 997
imp 1092 89
all 1093
imp 1094 89
imp 1095 89
imp 995 1096
imp 1097 89
imp 1098 885
imp 1091 1099
imp 1087 1100
all 1101
all 1102
all 1103
all 1104
all 1105
all 1106
all 1107
v n20
= 297 1109
imp 1110 89
all 1111
imp 1112 89
imp 1113 435
all 1114
all 1115
all 1116
all 1117
all 1118
all 1119
all 1120
s 304
+ 1122 1
s 311
* 1124 248
s 1125
= 1123 1126
imp 1127 89
all 1128
imp 1129 89
* 1 1126
+ 1131 304
= 255 1132
imp 1133 89
all 1134
imp 1135 89
imp 1136 89
imp 1130 1137
imp 1138 89
s 330
+ 1140 1
* 1124 127
s 1142
= 1141 1143
imp 1144 89
all 1145
imp 1146 89
* 1 1143
+ 1148 330
= 142 1149
imp 1150 89
all 1151
imp 1152 89
imp 1153 89
imp 1147 1154
imp 1155 89
s 323
+ 1157 1
* 1124 5
s 1159
= 1158 1160
imp 1161 89
all 1162
imp 1163 89
* 1 1160
+ 1165 323
= 17 1166
imp 1167 89
all 1168
imp 1169 89
imp 1170 89
imp 1164 1171
imp 1172 89
imp 1173 89
imp 1156 1174
imp 1175 89
imp 1176 89
imp 1139 1177
imp 1178 89
imp 1179 89
imp 1121 1180
imp 1181 89
imp 1182 89
imp 294 1183
imp 1184 89
imp 1185 89
imp 279 1186
imp 1187 89
imp 1188 89
imp 264 1189
imp 1190 89
imp 1191 89
all 1192
imp 1193 89
imp 1194 89
all 1195
imp 1196 89
imp 1197 89
all 1198
imp 1199 89
imp 1200 89
all 1201
imp 1202 89
imp 1203 89
all 1204
imp 1205 89
imp 1206 89
all 1207
imp 1208 89
s 1109
= 297 1210
imp 1211 89
all 1212
imp 1213 89
imp 1214 435
all 1215
all 1216
all 1217
all 1218
all 1219
all 1220
all 1221
s 349
+ 1223 1
s 1124
* 1225 248
s 1226
= 1224 1227
imp 1228 89
all 1229
imp 1230 89
* 1 1227
+ 1232 349
= 255 1233
imp 1234 89
all 1235
imp 1236 89
imp 1237 89
imp 1231 1238
imp 1239 89
s 342
+ 1241 1
* 1225 127
s 1243
= 1242 1244
imp 1245 89
all 1246
imp 1247 89
* 1 1244
+ 1249 342
= 142 1250
imp 1251 89
all 1252
imp 1253 89
imp 1254 89
imp 1248 1255
imp 1256 89
* 1225 5
s 1258
= 297 1259
imp 1260 89
all 1261
imp 1262 89
* 1 1259
+ 1264 295
= 17 1265
imp 1266 89
all 1267
imp 1268 89
imp 1269 89
imp 1263 1270
imp 1271 89
imp 1272 89
imp 1257 1273
imp 1274 89
imp 1275 89
imp 1240 1276
imp 1277 89
imp 1278 89
imp 1222 1279
imp 1280 89
imp 1281 89
imp 294 1282
imp 1283 89
imp 1284 89
imp 279 1285
imp 1286 89
imp 1287 89
imp 264 1288
imp 1289 89
imp 1290 89
all 1291
imp 1292 89
imp 1293 89
all 1294
imp 1295 89
imp 1296 89
all 1297
imp 1298 89
imp 1299 89
all 1300
imp 1301 89
imp 1302 89
all 1303
imp 1304 89
imp 1305 89
all 1306
imp 1307 89
imp 429 1308
imp 1209 1309
all 1310
all 1311
all 1312
all 1313
all 1314
all 1315
all 1316
+ 1124 1
= 1318 494
imp 1319 89
all 1320
imp 1321 89
+ 499 311
= 255 1323
imp 1324 89
all 1325
imp 1326 89
imp 1327 89
imp 1322 1328
imp 1329 89
= 1123 509
imp 1331 89
all 1332
imp 1333 89
+ 514 304
= 142 1335
imp 1336 89
all 1337
imp 1338 89
imp 1339 89
imp 1334 1340
imp 1341 89
= 1141 524
imp 1343 89
all 1344
imp 1345 89
+ 529 330
= 17 1347
imp 1348 89
all 1349
imp 1350 89
imp 1351 89
imp 1346 1352
imp 1353 89
imp 1354 89
imp 1342 1355
imp 1356 89
imp 1357 89
imp 1330 1358
imp 1359 89
imp 1360 89
imp 492 1361
imp 1362 89
imp 1363 89
imp 294 1364
imp 1365 89
imp 1366 89
imp 279 1367
imp 1368 89
imp 1369 89
imp 264 1370
imp 1371 89
imp 1372 89
all 1373
imp 1374 89
imp 1375 89
all 1376
imp 1377 89
imp 1378 89
all 1379
imp 1380 89
imp 1381 89
all 1382
imp 1383 89
imp 1384 89
all 1385
imp 1386 89
imp 1387 89
all 1388
imp 1389 89
imp 1390 89
all 1391
imp 1392 89
= 1158 494
imp 1394 89
all 1395
imp 1396 89
+ 499 323
= 255 1398
imp 1399 89
all 1400
imp 1401 89
imp 1402 89
imp 1397 1403
imp 1404 89
= 1224 509
imp 1406 89
all 1407
imp 1408 89
+ 514 349
= 142 1410
imp 1411 89
all 1412
imp 1413 89
imp 1414 89
imp 1409 1415
imp 1416 89
= 1242 524
imp 1418 89
all 1419
imp 1420 89
+ 529 342
= 17 1422
imp 1423 89
all 1424
imp 1425 89
imp 1426 89
imp 1421 1427
imp 1428 89
imp 1429 89
imp 1417 1430
imp 1431 89
imp 1432 89
imp 1405 1433
imp 1434 89
imp 1435 89
imp 492 1436
imp 1437 89
imp 1438 89
imp 294 1439
imp 1440 89
imp 1441 89
imp 279 1442
imp 1443 89
imp 1444 89
imp 264 1445
imp 1446 89
imp 1447 89
all 1448
imp 1449 89
imp 1450 89
all 1451
imp 1452 89
imp 1453 89
all 1454
imp 1455 89
imp 1456 89
all 1457
imp 1458 89
imp 1459 89
all 1460
imp 1461 89
imp 1462 89
all 1463
imp 1464 89
imp 1465 89
all 1466
imp 1467 89
imp 429 1468
imp 1393 1469
all 1470
all 1471
all 1472
all 1473
all 1474
all 1475
= 1224 250
imp 1477 89
all 1478
imp 1479 89
+ 256 349
= 255 1481
imp 1482 89
all 1483
imp 1484 89
imp 1485 89
imp 1480 1486
imp 1487 89
= 1242 266
imp 1489 89
all 1490
imp 1491 89
+ 271 342
= 142 1493
imp 1494 89
all 1495
imp 1496 89
imp 1497 89
imp 1492 1498
imp 1499 89
= 297 281
imp 1501 89
all 1502
imp 1503 89
+ 286 295
= 17 1505
imp 1506 89
all 1507
imp 1508 89
imp 1509 89
imp 1504 1510
imp 1511 89
imp 1512 89
imp 1500 1513
imp 1514 89
imp 1515 89
imp 1488 1516
imp 1517 89
imp 1518 89
imp 443 1519
imp 1520 89
imp 1521 89
imp 294 1522
imp 1523 89
imp 1524 89
imp 279 1525
imp 1526 89
imp 1527 89
imp 264 1528
imp 1529 89
imp 1530 89
all 1531
imp 1532 89
imp 1533 89
all 1534
imp 1535 89
imp 1536 89
all 1537
imp 1538 89
imp 1539 89
all 1540
imp 1541 89
imp 1542 89
all 1543
imp 1544 89
imp 1545 89
all 1546
imp 1547 89
= 17 51
= 5 51
= 1 51
imp 1551 89
imp 1550 1552
imp 1553 89
imp 1554 89
imp 1549 1555
imp 1556 89
imp 1548 1557
all 1558
all 1559
all 1560
= 70 5
imp 1562 89
all 1563
imp 1564 89
imp 207 123
imp 1565 1566
all 1567
all 1568
= 48 5
imp 1570 89
all 1571
imp 1572 89
imp 1573 206
all 1574
imp 629 119
imp 1565 1576
all 1577
all 1578
= 59 51
imp 1580 89
all 1581
imp 1582 89
imp 1583 1551
all 1584
v n17
s 1586
= 297 1587
imp 1588 89
all 1589
imp 1590 89
imp 1591 435
all 1592
all 1593
all 1594
all 1595
all 1596
all 1597
all 1598
s 1157
* 1600 248
s 1601
= 1224 1602
imp 1603 89
all 1604
imp 1605 89
* 1 1602
+ 1607 349
= 255 1608
imp 1609 89
all 1610
imp 1611 89
imp 1612 89
imp 1606 1613
imp 1614 89
* 1600 127
s 1616
= 1242 1617
imp 1618 89
all 1619
imp 1620 89
* 1 1617
+ 1622 342
= 142 1623
imp 1624 89
all 1625
imp 1626 89
imp 1627 89
imp 1621 1628
imp 1629 89
* 1600 5
s 1631
= 297 1632
imp 1633 89
all 1634
imp 1635 89
* 1 1632
+ 1637 295
= 17 1638
imp 1639 89
all 1640
imp 1641 89
imp 1642 89
imp 1636 1643
imp 1644 89
imp 1645 89
imp 1630 1646
imp 1647 89
imp 1648 89
imp 1615 1649
imp 1650 89
imp 1651 89
imp 1599 1652
imp 1653 89
imp 1654 89
imp 294 1655
imp 1656 89
imp 1657 89
imp 279 1658
imp 1659 89
imp 1660 89
imp 264 1661
imp 1662 89
imp 1663 89
all 1664
imp 1665 89
imp 1666 89
all 1667
imp 1668 89
imp 1669 89
all 1670
imp 1671 89
imp 1672 89
all 1673
imp 1674 89
imp 1675 89
all 1676
imp 1677 89
imp 1678 89
all 1679
imp 1680 89
= 1224 1126
imp 1682 89
all 1683
imp 1684 89
+ 1131 349
= 255 1686
imp 1687 89
all 1688
imp 1689 89
imp 1690 89
imp 1685 1691
imp 1692 89
= 1242 1143
imp 1694 89
all 1695
imp 1696 89
+ 1148 342
= 142 1698
imp 1699 89
all 1700
imp 1701 89
imp 1702 89
imp 1697 1703
imp 1704 89
= 297 1160
imp 1706 89
all 1707
imp 1708 89
+ 1165 295
= 17 1710
imp 1711 89
all 1712
imp 1713 89
imp 1714 89
imp 1709 1715
imp 1716 89
imp 1717 89
imp 1705 1718
imp 1719 89
imp 1720 89
imp 1693 1721
imp 1722 89
imp 1723 89
imp 1121 1724
imp 1725 89
imp 1726 89
imp 294 1727
imp 1728 89
imp 1729 89
imp 279 1730
imp 1731 89
imp 1732 89
imp 264 1733
imp 1734 89
imp 1735 89
all 1736
imp 1737 89
imp 1738 89
all 1739
imp 1740 89
imp 1741 89
all 1742
imp 1743 89
imp 1744 89
all 1745
imp 1746 89
imp 1747 89
all 1748
imp 1749 89
imp 1750 89
all 1751
imp 1752 89
* 246 17
= 248 1754
= 142 5
= 127 8
imp 1757 89
imp 1756 1758
imp 1759 89
imp 1760 89
imp 1755 1761
imp 1762 89
imp 1763 89
+ 1754 51
= 248 1765
= 142 8
= 127 1
imp 1768 89
imp 1767 1769
imp 1770 89
imp 1771 89
imp 1766 1772
imp 1773 89
imp 1764 1774
imp 1775 89
imp 1753 1776
imp 1777 89
imp 1778 89
all 1779
imp 1780 89
imp 1781 89
all 1782
imp 1783 89
imp 1784 89
all 1785
imp 1786 89
imp 1681 1787
all 1788
all 1789
all 1790
all 1791
imp 231 89
all 1793
imp 1794 89
imp 1795 206
all 1796
= 599 18
imp 1798 89
all 1799
imp 1800 89
= 599 5
imp 1802 89
all 1803
imp 1804 89
imp 1801 1805
imp 603 1806
all 1807
all 1808
all 1809
imp 1801 603
imp 1805 1811
all 1812
all 1813
all 1814
= 577 255
imp 1816 89
all 1817
imp 1818 89
= 577 248
imp 1820 89
all 1821
imp 1822 89
= 59 255
imp 1824 89
all 1825
imp 1826 89
imp 727 1551
imp 1827 1828
all 1829
imp 629 1551
imp 775 1831
all 1832
imp 1833 89
imp 590 1834
imp 1835 89
imp 1836 89
imp 586 1837
imp 1838 89
imp 1839 89
imp 852 1840
imp 1841 89
imp 429 1842
imp 1830 1843
imp 719 1844
imp 1823 1845
imp 1819 1846
all 1847
all 1848
all 1849
all 1850
all 1851
all 1852
= 297 1586
imp 1854 89
all 1855
imp 1856 89
imp 1857 435
all 1858
all 1859
all 1860
all 1861
all 1862
all 1863
all 1864
* 1157 248
s 1866
= 1224 1867
imp 1868 89
all 1869
imp 1870 89
* 1 1867
+ 1872 349
= 255 1873
imp 1874 89
all 1875
imp 1876 89
imp 1877 89
imp 1871 1878
imp 1879 89
* 1157 127
s 1881
= 1242 1882
imp 1883 89
all 1884
imp 1885 89
* 1 1882
+ 1887 342
= 142 1888
imp 1889 89
all 1890
imp 1891 89
imp 1892 89
imp 1886 1893
imp 1894 89
* 1157 5
s 1896
= 297 1897
imp 1898 89
all 1899
imp 1900 89
* 1 1897
+ 1902 295
= 17 1903
imp 1904 89
all 1905
imp 1906 89
imp 1907 89
imp 1901 1908
imp 1909 89
imp 1910 89
imp 1895 1911
imp 1912 89
imp 1913 89
imp 1880 1914
imp 1915 89
imp 1916 89
imp 1865 1917
imp 1918 89
imp 1919 89
imp 294 1920
imp 1921 89
imp 1922 89
imp 279 1923
imp 1924 89
imp 1925 89
imp 264 1926
imp 1927 89
imp 1928 89
all 1929
imp 1930 89
imp 1931 89
all 1932
imp 1933 89
imp 1934 89
all 1935
imp 1936 89
imp 1937 89
all 1938
imp 1939 89
imp 1940 89
all 1941
imp 1942 89
imp 1943 89
all 1944
imp 1945 89
imp 1946 1842
all 1947
all 1948
all 1949
all 1950
imp 1468 1842
all 1952
all 1953
all 1954
+ 69 1
= 1956 127
imp 1957 89
imp 782 1958
imp 1959 89
imp 1960 89
all 1961
imp 1962 89
imp 1963 89
all 1964
imp 1965 89
imp 590 1966
all 1967
all 1968
= 17 0
= 5 0
imp 1970 1971
= 7 142
imp 1973 89
all 1974
imp 1975 89
+ 708 1
= 1977 142
imp 1978 89
imp 1976 1979
imp 1980 89
imp 1981 89
all 1982
imp 1983 89
imp 852 1984
imp 1985 89
imp 1972 1986
imp 1987 89
imp 1960 1988
all 1989
all 1990
all 1991
all 1992
imp 1971 206
imp 586 1963
imp 1995 89
imp 1994 1996
imp 1997 89
imp 1998 89
all 1999
imp 2000 89
all 2001
all 2002
imp 1970 422
+ 599 5
= 2005 142
imp 2006 89
all 2007
imp 2008 89
imp 2009 89
imp 782 2010
imp 2011 89
imp 852 2012
imp 2013 89
imp 2004 2014
imp 2015 89
imp 1960 2016
all 2017
all 2018
all 2019
all 2020
= 1 17
imp 1971 2022
+ 70 5
= 2024 127
imp 2025 89
all 2026
imp 2027 89
imp 2028 89
imp 738 2029
imp 2030 89
imp 586 2031
imp 2032 89
imp 2023 2033
imp 2034 89
imp 2035 89
all 2036
imp 2037 89
all 2038
all 2039
= 246 0
= 1 5
imp 2041 2042
= 577 246
imp 2044 89
all 2045
imp 2046 89
= 7 246
imp 2048 89
all 2049
imp 2050 89
* 246 1
+ 2052 5
= 2053 17
imp 2054 89
all 2055
imp 2056 89
imp 2057 89
imp 2051 2058
imp 2059 89
imp 2047 2060
imp 2061 89
imp 2043 2062
imp 2063 89
imp 207 1551
imp 2064 2065
all 2066
all 2067
= 360 248
imp 2069 89
all 2070
imp 2071 89
* 142 127
+ 2073 17
= 2074 248
imp 2075 89
imp 2072 2076
imp 2077 89
= 7 248
imp 2079 89
all 2080
imp 2081 89
* 142 5
+ 2083 1
= 2084 248
imp 2085 89
imp 2082 2086
imp 2087 89
= 127 5
= 17 1
imp 2090 89
imp 2089 2091
imp 2092 89
imp 2088 2093
imp 2078 2094
all 2095
all 2096
all 2097
all 2098
all 2099
all 2100
imp 2016 1960
imp 1988 2102
imp 852 2103
all 2104
all 2105
all 2106
all 2107
imp 2016 1957
imp 1988 2109
all 2110
all 2111
all 2112
all 2113
= 341 127
imp 2115 89
all 2116
imp 2117 89
s 161
+ 2119 1
= 2120 163
imp 2121 89
all 2122
imp 2123 89
imp 123 2124
imp 586 2125
imp 2118 2126
all 2127
all 2128
all 2129
all 2130
imp 1468 89
all 2132
imp 2133 89
imp 2134 89
all 2135
imp 2136 89
imp 590 2137
all 2138
imp 201 89
imp 2140 219
all 2141
all 2142
s 148
+ 2144 1
= 2145 150
imp 2146 89
all 2147
imp 2148 89
imp 123 2149
imp 2118 2150
all 2151
all 2152
all 2153
all 2154
imp 1805 1801
imp 603 2156
all 2157
all 2158
all 2159
= 1242 494
imp 2161 89
all 2162
imp 2163 89
+ 499 342
= 255 2165
imp 2166 89
all 2167
imp 2168 89
imp 2169 89
imp 2164 2170
imp 2171 89
= 1158 509
imp 2173 89
all 2174
imp 2175 89
+ 514 323
= 142 2177
imp 2178 89
all 2179
imp 2180 89
imp 2181 89
imp 2176 2182
imp 2183 89
= 1224 524
imp 2185 89
all 2186
imp 2187 89
+ 529 349
= 17 2189
imp 2190 89
all 2191
imp 2192 89
imp 2193 89
imp 2188 2194
imp 2195 89
imp 2196 89
imp 2184 2197
imp 2198 89
imp 2199 89
imp 2172 2200
imp 2201 89
imp 2202 89
imp 492 2203
imp 2204 89
imp 2205 89
imp 294 2206
imp 2207 89
imp 2208 89
imp 279 2209
imp 2210 89
imp 2211 89
imp 264 2212
imp 2213 89
imp 2214 89
all 2215
imp 2216 89
imp 2217 89
all 2218
imp 2219 89
imp 2220 89
all 2221
imp 2222 89
imp 2223 89
all 2224
imp 2225 89
imp 2226 89
all 2227
imp 2228 89
imp 2229 89
all 2230
imp 2231 89
imp 2232 89
all 2233
imp 2234 89
imp 2235 89
all 2236
imp 2237 89
imp 1833 2238
imp 590 2239
imp 586 2240
imp 216 2241
all 2242
all 2243
all 2244
all 2241
all 2246
* 246 5
+ 2248 51
= 2052 2249
imp 2250 89
all 2251
all 2252
imp 2252 89
imp 2254 89
all 2255
* 246 330
= 342 2257
= 295 323
+ 323 349
= 255 2260
imp 2261 89
imp 2259 2262
imp 2263 89
imp 2264 89
imp 2258 2265
imp 2266 89
imp 2267 89
+ 2257 51
= 342 2269
= 295 2260
= 255 349
imp 2272 89
imp 2271 2273
imp 2274 89
imp 2275 89
imp 2270 2276
imp 2277 89
imp 2268 2278
= 342 17
= 330 248
imp 2280 2281
imp 429 2282
imp 2279 2283
all 2284
all 2285
all 2286
all 2287
all 2288
all 2289
all 2290
all 2291
all 2292
all 2293
all 2294
all 2295
= 577 330
imp 2297 89
all 2298
imp 2299 89
= 577 323
imp 2301 89
all 2302
imp 2303 89
= 295 5
= 255 1
= 323 142
= 349 127
imp 2308 89
imp 2307 2309
imp 2310 89
imp 2306 2311
imp 2305 2312
imp 429 2313
imp 2279 2314
imp 719 2315
imp 1823 2316
imp 2304 2317
imp 2300 2318
all 2319
all 2320
all 2321
all 2322
all 2323
all 2324
all 2325
all 2326
all 2327
all 2328
all 2329
all 2330
= 303 127
imp 2332 89
all 2333
imp 2334 89
imp 429 2335
imp 1819 2336
all 2337
all 2338
all 2339
all 2340
all 2341
all 2342
imp 429 202
imp 719 2344
imp 1823 2345
all 2346
all 2347
all 2348
all 2349
all 2350
all 2351
imp 2306 89
imp 2305 2353
imp 2354 89
imp 2308 2355
imp 2307 2356
imp 2280 2357
imp 429 2358
imp 2279 2359
all 2360
all 2361
all 2362
all 2363
all 2364
all 2365
all 2366
all 2367
all 2368
all 2369
all 2370
all 2371
imp 2281 2280
imp 2306 2373
imp 2305 2374
imp 429 2375
imp 2279 2376
imp 719 2377
imp 1823 2378
imp 2304 2379
imp 2300 2380
all 2381
all 2382
all 2383
all 2384
all 2385
all 2386
all 2387
all 2388
all 2389
all 2390
all 2391
all 2392
= 248 17
imp 1756 1769
imp 2395 89
imp 2394 2396
imp 1768 2394
imp 1756 2398
imp 2399 89
imp 2397 2400
imp 2401 89
imp 1468 2402
imp 1209 2403
all 2404
all 2405
all 2406
all 2407
all 2408
all 2409
all 2410
imp 1393 2403
all 2412
all 2413
all 2414
all 2415
all 2416
all 2417
imp 2418 89
imp 2352 2419
imp 2420 89
imp 2421 89
imp 2343 2422
imp 2423 89
imp 2424 89
imp 2331 2425
imp 2426 89
imp 2427 89
imp 2296 2428
imp 2429 89
imp 2430 89
imp 2247 2431
imp 2432 89
imp 2433 89
imp 2139 2434
imp 2435 89
imp 2436 89
imp 1955 2437
imp 2438 89
imp 2439 89
imp 1476 2440
imp 2441 89
hyp
mp 576 2443 2443
mp 1476 2443 2443
mp 1955 2443 2443
mp 2139 2443 2443
mp 2247 2443 2443
mp 2296 2443 2443
mp 2331 2443 2443
mp 2343 2443 2443
mp 2352 2443 2443
mp 2418 2452 2443
intro 2453
mp 2421 2451 2454
intro 2455
mp 2424 2450 2456
intro 2457
mp 2427 2449 2458
intro 2459
mp 2430 2448 2460
intro 2461
mp 2433 2447 2462
intro 2463
mp 2436 2446 2464
intro 2465
mp 2439 2445 2466
intro 2467
mp 2442 2444 2468
intro 2469
intro 2470
= 255 127
imp 1756 89
imp 2394 2473
imp 2474 89
imp 2472 2475
imp 1756 2472
imp 2394 2477
imp 2478 89
imp 2476 2479
imp 2480 89
= 1141 494
imp 2482 89
all 2483
imp 2484 89
+ 499 330
= 255 2486
imp 2487 89
all 2488
imp 2489 89
imp 2490 89
imp 2485 2491
imp 2492 89
imp 2493 2200
imp 2494 89
imp 2495 89
imp 492 2496
imp 2497 89
imp 2498 89
imp 294 2499
imp 2500 89
imp 2501 89
imp 279 2502
imp 2503 89
imp 2504 89
imp 264 2505
imp 2506 89
imp 2507 89
all 2508
imp 2509 89
imp 2510 89
all 2511
imp 2512 89
imp 2513 89
all 2514
imp 2515 89
imp 2516 89
all 2517
imp 2518 89
imp 2519 89
all 2520
imp 2521 89
imp 2522 89
all 2523
imp 2524 89
imp 2525 89
all 2526
imp 2527 89
v n15
= 297 2529
imp 2530 89
all 2531
imp 2532 89
imp 2533 435
all 2534
all 2535
all 2536
all 2537
all 2538
all 2539
all 2540
s 480
+ 2542 1
* 1241 248
s 2544
= 2543 2545
imp 2546 89
all 2547
imp 2548 89
* 1 2545
+ 2550 480
= 255 2551
imp 2552 89
all 2553
imp 2554 89
imp 2555 89
imp 2549 2556
imp 2557 89
* 1241 127
s 2559
= 1318 2560
imp 2561 89
all 2562
imp 2563 89
* 1 2560
+ 2565 311
= 142 2566
imp 2567 89
all 2568
imp 2569 89
imp 2570 89
imp 2564 2571
imp 2572 89
* 1241 5
s 2574
= 1123 2575
imp 2576 89
all 2577
imp 2578 89
* 1 2575
+ 2580 304
= 17 2581
imp 2582 89
all 2583
imp 2584 89
imp 2585 89
imp 2579 2586
imp 2587 89
imp 2588 89
imp 2573 2589
imp 2590 89
imp 2591 89
imp 2558 2592
imp 2593 89
imp 2594 89
imp 2541 2595
imp 2596 89
imp 2597 89
imp 294 2598
imp 2599 89
imp 2600 89
imp 279 2601
imp 2602 89
imp 2603 89
imp 264 2604
imp 2605 89
imp 2606 89
all 2607
imp 2608 89
imp 2609 89
all 2610
imp 2611 89
imp 2612 89
all 2613
imp 2614 89
imp 2615 89
all 2616
imp 2617 89
imp 2618 89
all 2619
imp 2620 89
imp 2621 89
all 2622
imp 2623 89
= 1123 494
imp 2625 89
all 2626
imp 2627 89
+ 499 304
= 255 2629
imp 2630 89
all 2631
imp 2632 89
imp 2633 89
imp 2628 2634
imp 2635 89
= 1141 509
imp 2637 89
all 2638
imp 2639 89
+ 514 330
= 142 2641
imp 2642 89
all 2643
imp 2644 89
imp 2645 89
imp 2640 2646
imp 2647 89
imp 2648 1430
imp 2649 89
imp 2650 89
imp 2636 2651
imp 2652 89
imp 2653 89
imp 492 2654
imp 2655 89
imp 2656 89
imp 294 2657
imp 2658 89
imp 2659 89
imp 279 2660
imp 2661 89
imp 2662 89
imp 264 2663
imp 2664 89
imp 2665 89
all 2666
imp 2667 89
imp 2668 89
all 2669
imp 2670 89
imp 2671 89
all 2672
imp 2673 89
imp 2674 89
all 2675
imp 2676 89
imp 2677 89
all 2678
imp 2679 89
imp 2680 89
all 2681
imp 2682 89
imp 2683 89
all 2684
imp 2685 89
= 295 142
= 248 1
imp 2688 89
imp 2472 2689
imp 2690 89
imp 2687 2691
imp 2688 2687
imp 2472 2693
imp 2694 89
imp 2692 2695
imp 2696 89
imp 2686 2697
imp 2624 2698
v n16
= 297 2700
imp 2701 89
all 2702
imp 2703 89
imp 2704 435
all 2705
all 2706
all 2707
all 2708
all 2709
all 2710
all 2711
s 2529
+ 2713 1
* 1223 248
s 2715
= 2714 2716
imp 2717 89
all 2718
imp 2719 89
* 1 2716
+ 2721 2529
= 255 2722
imp 2723 89
all 2724
imp 2725 89
imp 2726 89
imp 2720 2727
imp 2728 89
* 1223 127
s 2730
= 2543 2731
imp 2732 89
all 2733
imp 2734 89
* 1 2731
+ 2736 480
= 142 2737
imp 2738 89
all 2739
imp 2740 89
imp 2741 89
imp 2735 2742
imp 2743 89
* 1223 5
s 2745
= 1318 2746
imp 2747 89
all 2748
imp 2749 89
* 1 2746
+ 2751 311
= 17 2752
imp 2753 89
all 2754
imp 2755 89
imp 2756 89
imp 2750 2757
imp 2758 89
imp 2759 89
imp 2744 2760
imp 2761 89
imp 2762 89
imp 2729 2763
imp 2764 89
imp 2765 89
imp 2712 2766
imp 2767 89
imp 2768 89
imp 294 2769
imp 2770 89
imp 2771 89
imp 279 2772
imp 2773 89
imp 2774 89
imp 264 2775
imp 2776 89
imp 2777 89
all 2778
imp 2779 89
imp 2780 89
all 2781
imp 2782 89
imp 2783 89
all 2784
imp 2785 89
imp 2786 89
all 2787
imp 2788 89
imp 2789 89
all 2790
imp 2791 89
imp 2792 89
all 2793
imp 2794 89
imp 1330 1433
imp 2796 89
imp 2797 89
imp 492 2798
imp 2799 89
imp 2800 89
imp 294 2801
imp 2802 89
imp 2803 89
imp 279 2804
imp 2805 89
imp 2806 89
imp 264 2807
imp 2808 89
imp 2809 89
all 2810
imp 2811 89
imp 2812 89
all 2813
imp 2814 89
imp 2815 89
all 2816
imp 2817 89
imp 2818 89
all 2819
imp 2820 89
imp 2821 89
all 2822
imp 2823 89
imp 2824 89
all 2825
imp 2826 89
imp 2827 89
all 2828
imp 2829 89
= 342 248
imp 2831 2355
imp 2306 2831
imp 2305 2833
imp 2834 89
imp 2832 2835
imp 2836 89
imp 2830 2837
imp 2795 2838
all 2839
s 2700
+ 2841 1
= 2842 1867
imp 2843 89
all 2844
imp 2845 89
+ 1872 2700
= 255 2847
imp 2848 89
all 2849
imp 2850 89
imp 2851 89
imp 2846 2852
imp 2853 89
= 2714 1882
imp 2855 89
all 2856
imp 2857 89
+ 1887 2529
= 142 2859
imp 2860 89
all 2861
imp 2862 89
imp 2863 89
imp 2858 2864
imp 2865 89
= 2543 1897
imp 2867 89
all 2868
imp 2869 89
+ 1902 480
= 17 2871
imp 2872 89
all 2873
imp 2874 89
imp 2875 89
imp 2870 2876
imp 2877 89
imp 2878 89
imp 2866 2879
imp 2880 89
imp 2881 89
imp 2854 2882
imp 2883 89
imp 2884 89
imp 1865 2885
imp 2886 89
imp 2887 89
imp 294 2888
imp 2889 89
imp 2890 89
imp 279 2891
imp 2892 89
imp 2893 89
imp 264 2894
imp 2895 89
imp 2896 89
all 2897
imp 2898 89
imp 2899 89
all 2900
imp 2901 89
imp 2902 89
all 2903
imp 2904 89
imp 2905 89
all 2906
imp 2907 89
imp 2908 89
all 2909
imp 2910 89
imp 2911 89
all 2912
imp 2913 89
= 349 17
= 342 5
= 295 1
imp 2917 89
imp 2916 2918
imp 2919 89
imp 2915 2920
imp 2917 2915
imp 2916 2922
imp 2923 89
imp 2921 2924
imp 2925 89
imp 1468 2926
imp 2914 2927
all 2928
all 2929
v n18
= 297 2931
imp 2932 89
all 2933
imp 2934 89
imp 2935 435
all 2936
all 2937
all 2938
all 2939
all 2940
all 2941
all 2942
+ 1587 1
* 1140 248
s 2945
= 2944 2946
imp 2947 89
all 2948
imp 2949 89
* 1 2946
+ 2951 1586
= 255 2952
imp 2953 89
all 2954
imp 2955 89
imp 2956 89
imp 2950 2957
imp 2958 89
* 1140 127
s 2960
= 2842 2961
imp 2962 89
all 2963
imp 2964 89
* 1 2961
+ 2966 2700
= 142 2967
imp 2968 89
all 2969
imp 2970 89
imp 2971 89
imp 2965 2972
imp 2973 89
* 1140 5
s 2975
= 1158 2976
imp 2977 89
all 2978
imp 2979 89
* 1 2976
+ 2981 323
= 17 2982
imp 2983 89
all 2984
imp 2985 89
imp 2986 89
imp 2980 2987
imp 2988 89
imp 2989 89
imp 2974 2990
imp 2991 89
imp 2992 89
imp 2959 2993
imp 2994 89
imp 2995 89
imp 2943 2996
imp 2997 89
imp 2998 89
imp 294 2999
imp 3000 89
imp 3001 89
imp 279 3002
imp 3003 89
imp 3004 89
imp 264 3005
imp 3006 89
imp 3007 89
all 3008
imp 3009 89
imp 3010 89
all 3011
imp 3012 89
imp 3013 89
all 3014
imp 3015 89
imp 3016 89
all 3017
imp 3018 89
imp 3019 89
all 3020
imp 3021 89
imp 3022 89
all 3023
imp 3024 89
= 323 17
= 349 5
imp 3027 1769
imp 3028 89
imp 3026 3029
imp 1768 3026
imp 3027 3031
imp 3032 89
imp 3030 3033
imp 3034 89
imp 1468 3035
imp 3025 3036
all 3037
all 3038
all 3039
v n19
= 297 3041
imp 3042 89
all 3043
imp 3044 89
imp 3045 435
all 3046
all 3047
all 3048
all 3049
all 3050
all 3051
all 3052
s 2931
+ 3054 1
* 1122 248
s 3056
= 3055 3057
imp 3058 89
all 3059
imp 3060 89
* 1 3057
+ 3062 2931
= 255 3063
imp 3064 89
all 3065
imp 3066 89
imp 3067 89
imp 3061 3068
imp 3069 89
* 1122 127
s 3071
= 1141 3072
imp 3073 89
all 3074
imp 3075 89
* 1 3072
+ 3077 330
= 142 3078
imp 3079 89
all 3080
imp 3081 89
imp 3082 89
imp 3076 3083
imp 3084 89
* 1122 5
s 3086
= 1158 3087
imp 3088 89
all 3089
imp 3090 89
* 1 3087
+ 3092 323
= 17 3093
imp 3094 89
all 3095
imp 3096 89
imp 3097 89
imp 3091 3098
imp 3099 89
imp 3100 89
imp 3085 3101
imp 3102 89
imp 3103 89
imp 3070 3104
imp 3105 89
imp 3106 89
imp 3053 3107
imp 3108 89
imp 3109 89
imp 294 3110
imp 3111 89
imp 3112 89
imp 279 3113
imp 3114 89
imp 3115 89
imp 264 3116
imp 3117 89
imp 3118 89
all 3119
imp 3120 89
imp 3121 89
all 3122
imp 3123 89
imp 3124 89
all 3125
imp 3126 89
imp 3127 89
all 3128
imp 3129 89
imp 3130 89
all 3131
imp 3132 89
imp 3133 89
all 3134
imp 3135 89
= 330 17
imp 3137 2396
imp 1768 3137
imp 1756 3139
imp 3140 89
imp 3138 3141
imp 3142 89
imp 1468 3143
imp 3136 3144
all 3145
all 3146
all 3147
all 3148
spec 2410 1 2443
spec 2409 255 3150
spec 3149 248 3151
spec 3040 142 3152
spec 2930 127 3153
spec 2840 17 3154
spec 2699 5 3155
mp 1390 3156 2443
mp 2528 3157 2443
mp 2481 2443 3158
intro 3159
gen 3160
mp 1392 2443 3161
intro 3162
dne 3163
intro 3164
intro 3165
gen 3166
gen 3167
gen 3168
gen 3169
gen 3170
gen 3171
mp 2418 2471 3172
intro 3173
= 1123 1227
imp 3175 89
all 3176
imp 3177 89
+ 1232 304
= 255 3179
imp 3180 89
all 3181
imp 3182 89
imp 3183 89
imp 3178 3184
imp 3185 89
= 1141 1244
imp 3187 89
all 3188
imp 3189 89
+ 1249 330
= 142 3191
imp 3192 89
all 3193
imp 3194 89
imp 3195 89
imp 3190 3196
imp 3197 89
= 1158 1259
imp 3199 89
all 3200
imp 3201 89
+ 1264 323
= 17 3203
imp 3204 89
all 3205
imp 3206 89
imp 3207 89
imp 3202 3208
imp 3209 89
imp 3210 89
imp 3198 3211
imp 3212 89
imp 3213 89
imp 3186 3214
imp 3215 89
imp 3216 89
imp 1222 3217
imp 3218 89
imp 3219 89
imp 294 3220
imp 3221 89
imp 3222 89
imp 279 3223
imp 3224 89
imp 3225 89
imp 264 3226
imp 3227 89
imp 3228 89
all 3229
imp 3230 89
imp 3231 89
all 3232
imp 3233 89
imp 3234 89
all 3235
imp 3236 89
imp 3237 89
all 3238
imp 3239 89
imp 3240 89
all 3241
imp 3242 89
imp 3243 89
all 3244
imp 3245 89
imp 3246 2403
all 3247
all 3248
all 3249
all 3250
all 3251
all 3252
imp 2410 3253
all 3254
= 1123 250
imp 3256 89
all 3257
imp 3258 89
+ 256 304
= 255 3260
imp 3261 89
all 3262
imp 3263 89
imp 3264 89
imp 3259 3265
imp 3266 89
= 1141 266
imp 3268 89
all 3269
imp 3270 89
+ 271 330
= 142 3272
imp 3273 89
all 3274
imp 3275 89
imp 3276 89
imp 3271 3277
imp 3278 89
= 1158 281
imp 3280 89
all 3281
imp 3282 89
+ 286 323
= 17 3284
imp 3285 89
all 3286
imp 3287 89
imp 3288 89
imp 3283 3289
imp 3290 89
imp 3291 89
imp 3279 3292
imp 3293 89
imp 3294 89
imp 3267 3295
imp 3296 89
imp 3297 89
imp 443 3298
imp 3299 89
imp 3300 89
imp 294 3301
imp 3302 89
imp 3303 89
imp 279 3304
imp 3305 89
imp 3306 89
imp 264 3307
imp 3308 89
imp 3309 89
all 3310
imp 3311 89
imp 3312 89
all 3313
imp 3314 89
imp 3315 89
all 3316
imp 3317 89
imp 3318 89
all 3319
imp 3320 89
imp 3321 89
all 3322
imp 3323 89
imp 3324 89
all 3325
imp 3326 89
imp 3327 2403
all 3328
all 3329
all 3330
all 3331
all 3332
all 3333
ind 2410
spec 697 1 2443
= 0 1
imp 3337 89
imp 3338 590
imp 112 3339
spec 225 0 2443
spec 3340 1 3341
spec 112 1 2443
mp 112 3342 3343
refl 0
law 3345
subst 206 0 1 2443 3346
mp 206 2443 3347
intro 3348
mp 3338 3344 3349
mp 590 3336 3350
imp 2394 89
imp 2472 3352
imp 3353 89
imp 2687 3354
imp 2394 2687
imp 2472 3356
imp 3357 89
imp 3355 3358
imp 3359 89
= 297 2542
imp 3361 89
all 3362
imp 3363 89
imp 3364 435
all 3365
all 3366
all 3367
all 3368
all 3369
all 3370
all 3371
* 361 248
s 3373
= 1141 3374
imp 3375 89
all 3376
imp 3377 89
* 1 3374
+ 3379 330
= 255 3380
imp 3381 89
all 3382
imp 3383 89
imp 3384 89
imp 3378 3385
imp 3386 89
* 361 127
s 3388
= 1158 3389
imp 3390 89
all 3391
imp 3392 89
* 1 3389
+ 3394 323
= 142 3395
imp 3396 89
all 3397
imp 3398 89
imp 3399 89
imp 3393 3400
imp 3401 89
* 361 5
s 3403
= 1224 3404
imp 3405 89
all 3406
imp 3407 89
* 1 3404
+ 3409 349
= 17 3410
imp 3411 89
all 3412
imp 3413 89
imp 3414 89
imp 3408 3415
imp 3416 89
imp 3417 89
imp 3402 3418
imp 3419 89
imp 3420 89
imp 3387 3421
imp 3422 89
imp 3423 89
imp 3372 3424
imp 3425 89
imp 3426 89
imp 294 3427
imp 3428 89
imp 3429 89
imp 279 3430
imp 3431 89
imp 3432 89
imp 264 3433
imp 3434 89
imp 3435 89
all 3436
imp 3437 89
imp 3438 89
all 3439
imp 3440 89
imp 3441 89
all 3442
imp 3443 89
imp 3444 89
all 3445
imp 3446 89
imp 3447 89
all 3448
imp 3449 89
imp 3450 89
all 3451
imp 3452 89
= 295 51
= 255 51
= 248 51
imp 3456 89
imp 3455 3457
imp 3458 89
imp 3459 89
imp 3454 3460
imp 3461 89
= 295 1754
= 255 5
= 248 8
imp 3465 89
imp 3464 3466
imp 3467 89
imp 3468 89
imp 3463 3469
imp 3470 89
imp 3471 89
= 295 1765
= 255 8
imp 3474 2689
imp 3475 89
imp 3476 89
imp 3473 3477
imp 3478 89
imp 3472 3479
imp 3480 89
imp 1946 3481
imp 3482 89
imp 3483 89
all 3484
imp 3485 89
imp 3486 89
all 3487
imp 3488 89
imp 3489 89
all 3490
= 297 2713
imp 3492 89
all 3493
imp 3494 89
imp 3495 435
all 3496
all 3497
all 3498
all 3499
all 3500
all 3501
all 3502
s 1241
* 3504 248
s 3505
= 1123 3506
imp 3507 89
all 3508
imp 3509 89
* 1 3506
+ 3511 304
= 255 3512
imp 3513 89
all 3514
imp 3515 89
imp 3516 89
imp 3510 3517
imp 3518 89
* 3504 127
s 3520
= 1141 3521
imp 3522 89
all 3523
imp 3524 89
* 1 3521
+ 3526 330
= 142 3527
imp 3528 89
all 3529
imp 3530 89
imp 3531 89
imp 3525 3532
imp 3533 89
* 3504 5
s 3535
= 297 3536
imp 3537 89
all 3538
imp 3539 89
* 1 3536
+ 3541 295
= 17 3542
imp 3543 89
all 3544
imp 3545 89
imp 3546 89
imp 3540 3547
imp 3548 89
imp 3549 89
imp 3534 3550
imp 3551 89
imp 3552 89
imp 3519 3553
imp 3554 89
imp 3555 89
imp 3503 3556
imp 3557 89
imp 3558 89
imp 294 3559
imp 3560 89
imp 3561 89
imp 279 3562
imp 3563 89
imp 3564 89
imp 264 3565
imp 3566 89
imp 3567 89
all 3568
imp 3569 89
imp 3570 89
all 3571
imp 3572 89
imp 3573 89
all 3574
imp 3575 89
imp 3576 89
all 3577
imp 3578 89
imp 3579 89
all 3580
imp 3581 89
imp 3582 89
all 3583
imp 3584 89
= 1224 2946
imp 3586 89
all 3587
imp 3588 89
+ 2951 349
= 255 3590
imp 3591 89
all 3592
imp 3593 89
imp 3594 89
imp 3589 3595
imp 3596 89
= 1242 2961
imp 3598 89
all 3599
imp 3600 89
+ 2966 342
= 142 3602
imp 3603 89
all 3604
imp 3605 89
imp 3606 89
imp 3601 3607
imp 3608 89
= 297 2976
imp 3610 89
all 3611
imp 3612 89
+ 2981 295
= 17 3614
imp 3615 89
all 3616
imp 3617 89
imp 3618 89
imp 3613 3619
imp 3620 89
imp 3621 89
imp 3609 3622
imp 3623 89
imp 3624 89
imp 3597 3625
imp 3626 89
imp 3627 89
imp 2943 3628
imp 3629 89
imp 3630 89
imp 294 3631
imp 3632 89
imp 3633 89
imp 279 3634
imp 3635 89
imp 3636 89
imp 264 3637
imp 3638 89
imp 3639 89
all 3640
imp 3641 89
imp 3642 89
all 3643
imp 3644 89
imp 3645 89
all 3646
imp 3647 89
imp 3648 89
all 3649
imp 3650 89
imp 3651 89
all 3652
imp 3653 89
imp 3654 89
all 3655
imp 3656 89
= 342 1754
imp 2305 1758
imp 3659 89
imp 3660 89
imp 3658 3661
imp 3662 89
imp 3663 89
= 342 1765
= 295 8
imp 3666 1769
imp 3667 89
imp 3668 89
imp 3665 3669
imp 3670 89
imp 3664 3671
imp 3672 89
imp 3657 3673
imp 3674 89
imp 3675 89
all 3676
imp 3677 89
imp 3678 89
all 3679
imp 3680 89
imp 3681 89
all 3682
imp 3683 89
imp 3585 3684
= 297 2841
imp 3686 89
all 3687
imp 3688 89
imp 3689 435
all 3690
all 3691
all 3692
all 3693
all 3694
all 3695
all 3696
s 1223
* 3698 248
s 3699
= 1318 3700
imp 3701 89
all 3702
imp 3703 89
* 1 3700
+ 3705 311
= 255 3706
imp 3707 89
all 3708
imp 3709 89
imp 3710 89
imp 3704 3711
imp 3712 89
* 3698 127
s 3714
= 1242 3715
imp 3716 89
all 3717
imp 3718 89
* 1 3715
+ 3720 342
= 142 3721
imp 3722 89
all 3723
imp 3724 89
imp 3725 89
imp 3719 3726
imp 3727 89
* 3698 5
s 3729
= 297 3730
imp 3731 89
all 3732
imp 3733 89
* 1 3730
+ 3735 295
= 17 3736
imp 3737 89
all 3738
imp 3739 89
imp 3740 89
imp 3734 3741
imp 3742 89
imp 3743 89
imp 3728 3744
imp 3745 89
imp 3746 89
imp 3713 3747
imp 3748 89
imp 3749 89
imp 3697 3750
imp 3751 89
imp 3752 89
imp 294 3753
imp 3754 89
imp 3755 89
imp 279 3756
imp 3757 89
imp 3758 89
imp 264 3759
imp 3760 89
imp 3761 89
all 3762
imp 3763 89
imp 3764 89
all 3765
imp 3766 89
imp 3767 89
all 3768
imp 3769 89
imp 3770 89
all 3771
imp 3772 89
imp 3773 89
all 3774
imp 3775 89
imp 3776 89
all 3777
imp 3778 89
= 1224 3057
imp 3780 89
all 3781
imp 3782 89
+ 3062 349
= 255 3784
imp 3785 89
all 3786
imp 3787 89
imp 3788 89
imp 3783 3789
imp 3790 89
= 1242 3072
imp 3792 89
all 3793
imp 3794 89
+ 3077 342
= 142 3796
imp 3797 89
all 3798
imp 3799 89
imp 3800 89
imp 3795 3801
imp 3802 89
= 297 3087
imp 3804 89
all 3805
imp 3806 89
+ 3092 295
= 17 3808
imp 3809 89
all 3810
imp 3811 89
imp 3812 89
imp 3807 3813
imp 3814 89
imp 3815 89
imp 3803 3816
imp 3817 89
imp 3818 89
imp 3791 3819
imp 3820 89
imp 3821 89
imp 3053 3822
imp 3823 89
imp 3824 89
imp 294 3825
imp 3826 89
imp 3827 89
imp 279 3828
imp 3829 89
imp 3830 89
imp 264 3831
imp 3832 89
imp 3833 89
all 3834
imp 3835 89
imp 3836 89
all 3837
imp 3838 89
imp 3839 89
all 3840
imp 3841 89
imp 3842 89
all 3843
imp 3844 89
imp 3845 89
all 3846
imp 3847 89
imp 3848 89
all 3849
imp 3850 89
= 349 1754
imp 3852 1761
imp 3853 89
imp 3854 89
= 349 1765
imp 3856 1772
imp 3857 89
imp 3855 3858
imp 3859 89
imp 3851 3860
imp 3861 89
imp 3862 89
all 3863
imp 3864 89
imp 3865 89
all 3866
imp 3867 89
imp 3868 89
all 3869
imp 3870 89
imp 3779 3871
all 3872
spec 1791 1 2443
spec 1790 142 3874
spec 3873 127 3875
spec 3685 17 3876
mp 3453 3877 2443
imp 2472 89
imp 2687 3879
imp 3880 89
imp 2831 3881
imp 2472 2831
imp 2687 3883
imp 3884 89
imp 3882 3885
imp 3886 89
= 349 255
imp 2687 89
imp 2831 3889
imp 3890 89
imp 3888 3891
imp 2687 3888
imp 2831 3893
imp 3894 89
imp 3892 3895
imp 3896 89
= 323 295
imp 2831 89
imp 3888 3899
imp 3900 89
imp 3898 3901
imp 2831 3898
imp 3888 3903
imp 3904 89
imp 3902 3905
imp 3906 89
= 360 127
imp 3908 89
all 3909
imp 3910 89
spec 196 17 2443
+ 342 1
= 3913 127
imp 3914 89
all 3915
imp 3916 89
= 360 342
imp 3918 89
all 3919
imp 3920 89
= 341 349
imp 3922 89
all 3923
imp 3924 89
+ 349 1
= 3926 5
imp 3927 89
all 3928
imp 3929 89
= 341 5
imp 3931 89
all 3932
imp 3933 89
imp 3930 3934
imp 3925 3935
= 322 17
imp 3937 89
all 3938
imp 3939 89
= 322 5
imp 3941 89
all 3942
imp 3943 89
imp 123 3944
imp 3940 3945
all 3946
spec 140 183 2443
spec 3947 295 3948
spec 3936 17 3949
* 246 127
= 342 3951
= 295 17
= 1 18
imp 3954 89
imp 3953 3955
imp 3956 89
imp 3957 89
imp 3952 3958
imp 3959 89
imp 3960 89
+ 3951 51
= 342 3962
= 295 18
imp 2042 89
imp 3964 3965
imp 3966 89
imp 3967 89
imp 3963 3968
imp 3969 89
imp 3961 3970
imp 3971 3925
imp 719 3972
* 246 142
= 349 3974
= 5 127
+ 127 17
= 1 3977
imp 3978 89
imp 3976 3979
imp 3980 89
imp 3981 89
imp 3975 3982
imp 3983 89
imp 3984 89
+ 3974 51
= 349 3986
= 5 3977
imp 2022 89
imp 3988 3989
imp 3990 89
imp 3991 89
imp 3987 3992
imp 3993 89
imp 3985 3994
= 322 323
imp 3996 89
all 3997
imp 3998 89
imp 3995 3999
imp 1823 4000
all 4001
= 577 295
imp 4003 89
all 4004
imp 4005 89
* 246 255
= 17 4007
= 5 248
+ 248 127
= 1 4010
imp 4011 89
imp 4009 4012
imp 4013 89
imp 4014 89
imp 4008 4015
imp 4016 89
imp 4017 89
+ 4007 51
= 17 4019
= 5 4010
imp 4021 423
imp 4022 89
imp 4023 89
imp 4020 4024
imp 4025 89
imp 4018 4026
= 297 127
imp 4028 89
all 4029
imp 4030 89
imp 4027 4031
imp 4006 4032
all 4033
all 4034
all 4035
= 577 342
imp 4037 89
all 4038
imp 4039 89
* 246 295
= 17 4041
imp 4042 415
imp 4043 89
imp 4044 89
+ 4041 51
= 17 4046
imp 4047 426
imp 4048 89
imp 4045 4049
= 1242 127
imp 4051 89
all 4052
imp 4053 89
imp 4050 4054
imp 4040 4055
all 4056
all 4057
all 4058
all 4059
spec 2342 17 2443
spec 4060 5 4061
spec 4036 1 4062
spec 2339 295 4063
spec 4002 255 4064
spec 3973 248 4065
mp 852 4066 2443
mp 3480 4067 2443
mp 3921 3950 4068
= 3913 51
imp 4070 89
all 4071
imp 4072 89
= 3926 51
imp 4074 89
all 4075
imp 4076 89
imp 590 3930
imp 4077 4078
+ 323 1
= 4080 17
imp 4081 89
all 4082
imp 4083 89
= 4080 5
imp 4085 89
all 4086
imp 4087 89
imp 123 4088
imp 4084 4089
all 4090
spec 140 295 2443
spec 4091 51 4092
spec 4079 17 4093
= 342 1
imp 4095 3930
spec 125 295 2443
spec 4096 51 4097
= 1 330
refl 323
law 4100
subst 4099 323 295 2443 4101
subst 4095 323 51 2443 4102
mp 3454 4098 4103
mp 4073 4094 4104
mp 852 4105 2443
mp 3917 4069 4106
mp 3911 3912 4107
intro 4108
dne 4109
intro 4110
mp 3902 2443 4111
= 255 248
imp 3971 2918
imp 586 4114
imp 852 4115
imp 3995 202
imp 852 4117
imp 719 4118
all 4119
imp 4027 202
imp 719 4121
imp 1819 4122
all 4123
all 4124
all 4125
imp 4050 202
imp 719 4127
imp 1823 4128
all 4129
all 4130
all 4131
all 4132
spec 2351 17 2443
spec 4133 5 4134
spec 4126 1 4135
spec 2348 295 4136
spec 4120 255 4137
spec 4116 248 4138
mp 586 4139 2443
mp 590 4140 2443
mp 3480 4141 2443
= 323 1
= 51 1
= 1 349
refl 342
law 4146
subst 4145 342 51 2443 4147
subst 4144 342 248 2443 4148
subst 4143 51 248 4149 2443
= 1 323
refl 349
law 4152
subst 4151 349 255 2443 4153
subst 2917 349 248 4150 4154
mp 4113 4142 4155
intro 4156
dne 4157
intro 4158
intro 4159
mp 3904 4112 4160
intro 4161
intro 4162
mp 1833 2443 2443
intro 4164
intro 4165
mp 1835 2443 4166
intro 4167
dne 4168
mp 1833 4163 4169
intro 4170
mp 590 2443 2443
intro 4172
intro 4173
mp 1835 2443 4174
intro 4175
dne 4176
mp 590 4171 4177
intro 4178
mp 1836 2443 2443
intro 4180
intro 4181
mp 1838 2443 4182
intro 4183
dne 4184
mp 1836 4179 4185
intro 4186
mp 586 2443 2443
intro 4188
intro 4189
mp 1838 2443 4190
intro 4191
dne 4192
mp 586 4187 4193
intro 4194
mp 1839 2443 2443
intro 4196
intro 4197
mp 1841 2443 4198
intro 4199
dne 4200
mp 1839 4195 4201
intro 4202
mp 852 2443 2443
intro 4204
intro 4205
mp 1841 2443 4206
intro 4207
dne 4208
mp 852 4203 4209
intro 4210
= 1158 2946
imp 4212 89
all 4213
imp 4214 89
+ 2951 323
= 255 4216
imp 4217 89
all 4218
imp 4219 89
imp 4220 89
imp 4215 4221
imp 4222 89
= 1224 2961
imp 4224 89
all 4225
imp 4226 89
+ 2966 349
= 142 4228
imp 4229 89
all 4230
imp 4231 89
imp 4232 89
imp 4227 4233
imp 4234 89
imp 4235 3622
imp 4236 89
imp 4237 89
imp 4223 4238
imp 4239 89
imp 4240 89
imp 2943 4241
imp 4242 89
imp 4243 89
imp 294 4244
imp 4245 89
imp 4246 89
imp 279 4247
imp 4248 89
imp 4249 89
imp 264 4250
imp 4251 89
imp 4252 89
all 4253
imp 4254 89
imp 4255 89
all 4256
imp 4257 89
imp 4258 89
all 4259
imp 4260 89
imp 4261 89
all 4262
imp 4263 89
imp 4264 89
all 4265
imp 4266 89
imp 4267 89
all 4268
imp 4269 89
imp 856 1831
all 4271
imp 4272 89
imp 590 4273
imp 4274 89
imp 4275 89
imp 852 4276
imp 4277 89
imp 4278 89
imp 719 4279
imp 4280 89
imp 4270 4281
= 1141 3057
imp 4283 89
all 4284
imp 4285 89
+ 3062 330
= 255 4287
imp 4288 89
all 4289
imp 4290 89
imp 4291 89
imp 4286 4292
imp 4293 89
imp 4294 3819
imp 4295 89
imp 4296 89
imp 3053 4297
imp 4298 89
imp 4299 89
imp 294 4300
imp 4301 89
imp 4302 89
imp 279 4303
imp 4304 89
imp 4305 89
imp 264 4306
imp 4307 89
imp 4308 89
all 4309
imp 4310 89
imp 4311 89
all 4312
imp 4313 89
imp 4314 89
all 4315
imp 4316 89
imp 4317 89
all 4318
imp 4319 89
imp 4320 89
all 4321
imp 4322 89
imp 4323 89
all 4324
imp 4325 89
imp 1823 1840
imp 4327 89
imp 4326 4328
all 4329
imp 1753 1842
all 4331
all 4332
spec 1950 127 2443
spec 4333 17 4334
spec 4330 5 4335
spec 4282 1 4336
mp 1946 4337 2443
mp 1842 4211 4338
intro 4339
mp 3480 2443 2443
intro 4341
intro 4342
mp 3482 2443 4343
intro 4344
dne 4345
mp 3480 4340 4346
intro 4347
mp 1946 2443 2443
intro 4349
intro 4350
mp 3482 2443 4351
intro 4352
dne 4353
mp 1946 4348 4354
intro 4355
mp 3483 4356 2443
mp 3907 2443 4357
intro 4358
gen 4359
mp 3485 2443 4360
intro 4361
dne 4362
mp 3897 2443 4363
intro 4364
gen 4365
mp 3488 2443 4366
intro 4367
dne 4368
mp 3887 2443 4369
intro 4370
gen 4371
mp 3491 3878 4372
intro 4373
dne 4374
intro 4375
mp 3456 2443 2443
intro 4377
intro 4378
mp 3458 2443 4379
intro 4380
dne 4381
mp 3456 4376 4382
intro 4383
mp 3455 2443 2443
intro 4385
intro 4386
mp 3458 2443 4387
intro 4388
dne 4389
mp 3455 4384 4390
intro 4391
mp 3459 2443 2443
intro 4393
intro 4394
mp 3461 2443 4395
intro 4396
dne 4397
mp 3459 4392 4398
intro 4399
mp 3454 2443 2443
intro 4401
intro 4402
mp 3461 2443 4403
intro 4404
dne 4405
mp 3454 4400 4406
intro 4407
= 2543 250
imp 4409 89
all 4410
imp 4411 89
+ 256 480
= 255 4413
imp 4414 89
all 4415
imp 4416 89
imp 4417 89
imp 4412 4418
imp 4419 89
= 1318 266
imp 4421 89
all 4422
imp 4423 89
+ 271 311
= 142 4425
imp 4426 89
all 4427
imp 4428 89
imp 4429 89
imp 4424 4430
imp 4431 89
= 1123 281
imp 4433 89
all 4434
imp 4435 89
+ 286 304
= 17 4437
imp 4438 89
all 4439
imp 4440 89
imp 4441 89
imp 4436 4442
imp 4443 89
imp 4444 89
imp 4432 4445
imp 4446 89
imp 4447 89
imp 4420 4448
imp 4449 89
imp 4450 89
imp 443 4451
imp 4452 89
imp 4453 89
imp 294 4454
imp 4455 89
imp 4456 89
imp 279 4457
imp 4458 89
imp 4459 89
imp 264 4460
imp 4461 89
imp 4462 89
all 4463
imp 4464 89
imp 4465 89
all 4466
imp 4467 89
imp 4468 89
all 4469
imp 4470 89
imp 4471 89
all 4472
imp 4473 89
imp 4474 89
all 4475
imp 4476 89
imp 4477 89
all 4478
imp 4479 89
= 2714 250
imp 4481 89
all 4482
imp 4483 89
+ 256 2529
= 255 4485
imp 4486 89
all 4487
imp 4488 89
imp 4489 89
imp 4484 4490
imp 4491 89
= 2543 266
imp 4493 89
all 4494
imp 4495 89
+ 271 480
= 142 4497
imp 4498 89
all 4499
imp 4500 89
imp 4501 89
imp 4496 4502
imp 4503 89
imp 4504 1513
imp 4505 89
imp 4506 89
imp 4492 4507
imp 4508 89
imp 4509 89
imp 443 4510
imp 4511 89
imp 4512 89
imp 294 4513
imp 4514 89
imp 4515 89
imp 279 4516
imp 4517 89
imp 4518 89
imp 264 4519
imp 4520 89
imp 4521 89
all 4522
imp 4523 89
imp 4524 89
all 4525
imp 4526 89
imp 4527 89
all 4528
imp 4529 89
imp 4530 89
all 4531
imp 4532 89
imp 4533 89
all 4534
imp 4535 89
imp 4536 89
all 4537
imp 4538 89
= 342 51
imp 3454 1552
imp 4541 89
imp 4542 89
imp 4540 4543
imp 4544 89
imp 4539 4545
= 2842 250
imp 4547 89
all 4548
imp 4549 89
+ 256 2700
= 255 4551
imp 4552 89
all 4553
imp 4554 89
imp 4555 89
imp 4550 4556
imp 4557 89
imp 4558 1516
imp 4559 89
imp 4560 89
imp 443 4561
imp 4562 89
imp 4563 89
imp 294 4564
imp 4565 89
imp 4566 89
imp 279 4567
imp 4568 89
imp 4569 89
imp 264 4570
imp 4571 89
imp 4572 89
all 4573
imp 4574 89
imp 4575 89
all 4576
imp 4577 89
imp 4578 89
all 4579
imp 4580 89
imp 4581 89
all 4582
imp 4583 89
imp 4584 89
all 4585
imp 4586 89
imp 4587 89
all 4588
imp 4589 89
= 349 51
imp 4591 1555
imp 4592 89
imp 4590 4593
all 4594
spec 1560 295 2443
spec 4595 255 4596
spec 4546 248 4597
mp 4480 4598 2443
mp 3462 4408 4599
intro 4600
= 1158 524
imp 4602 89
all 4603
imp 4604 89
+ 529 323
= 17 4606
imp 4607 89
all 4608
imp 4609 89
imp 4610 89
imp 4605 4611
imp 4612 89
imp 4613 89
imp 2648 4614
imp 4615 89
imp 4616 89
imp 2636 4617
imp 4618 89
imp 4619 89
imp 492 4620
imp 4621 89
imp 4622 89
imp 294 4623
imp 4624 89
imp 4625 89
imp 279 4626
imp 4627 89
imp 4628 89
imp 264 4629
imp 4630 89
imp 4631 89
all 4632
imp 4633 89
imp 4634 89
all 4635
imp 4636 89
imp 4637 89
all 4638
imp 4639 89
imp 4640 89
all 4641
imp 4642 89
imp 4643 89
all 4644
imp 4645 89
imp 4646 89
all 4647
imp 4648 89
subst 4649 5 208 2443 2443
mp 3453 4601 4650
mp 3360 2443 4651
intro 4652
gen 4653
mp 211 3351 4654
intro 4655
dne 4656
mp 2481 2443 4657
intro 4658
= 1158 250
imp 4660 89
all 4661
imp 4662 89
+ 256 323
= 255 4664
imp 4665 89
all 4666
imp 4667 89
imp 4668 89
imp 4663 4669
imp 4670 89
= 1224 266
imp 4672 89
all 4673
imp 4674 89
+ 271 349
= 142 4676
imp 4677 89
all 4678
imp 4679 89
imp 4680 89
imp 4675 4681
imp 4682 89
= 1242 281
imp 4684 89
all 4685
imp 4686 89
+ 286 342
= 17 4688
imp 4689 89
all 4690
imp 4691 89
imp 4692 89
imp 4687 4693
imp 4694 89
imp 4695 89
imp 4683 4696
imp 4697 89
imp 4698 89
imp 4671 4699
imp 4700 89
imp 4701 89
imp 443 4702
imp 4703 89
imp 4704 89
imp 294 4705
imp 4706 89
imp 4707 89
imp 279 4708
imp 4709 89
imp 4710 89
imp 264 4711
imp 4712 89
imp 4713 89
all 4714
imp 4715 89
imp 4716 89
all 4717
imp 4718 89
imp 4719 89
all 4720
imp 4721 89
imp 4722 89
all 4723
imp 4724 89
imp 4725 89
all 4726
imp 4727 89
imp 4728 89
all 4729
imp 4730 89
= 142 51
imp 4732 89
imp 3456 4733
imp 4734 89
imp 4735 89
imp 3455 4736
imp 4737 89
= 127 51
imp 1550 89
imp 1549 4740
imp 4741 89
imp 4742 89
imp 4739 4743
imp 4744 89
refl 17
law 4746
subst 422 17 51 2443 4747
subst 2306 51 17 4748 2443
mp 2394 2443 4749
refl 5
law 4751
subst 2022 5 51 2443 4752
subst 2688 51 5 4753 2443
mp 1756 4750 4754
intro 4755
intro 4756
mp 2476 2443 4757
= 1 142
refl 127
law 4760
subst 4759 127 51 2443 4761
subst 2917 51 127 4762 2443
intro 4763
intro 4764
mp 2478 4758 4765
intro 4766
intro 4767
mp 1550 2443 2443
intro 4769
intro 4770
mp 4741 2443 4771
intro 4772
dne 4773
mp 1550 4768 4774
intro 4775
mp 1549 2443 2443
intro 4777
intro 4778
mp 4741 2443 4779
intro 4780
dne 4781
mp 1549 4776 4782
intro 4783
mp 4742 2443 2443
intro 4785
intro 4786
mp 4744 2443 4787
intro 4788
dne 4789
mp 4742 4784 4790
intro 4791
mp 4739 2443 2443
intro 4793
intro 4794
mp 4744 2443 4795
intro 4796
dne 4797
mp 4739 4792 4798
intro 4799
= 1141 250
imp 4801 89
all 4802
imp 4803 89
+ 256 330
= 255 4805
imp 4806 89
all 4807
imp 4808 89
imp 4809 89
imp 4804 4810
imp 4811 89
= 1158 266
imp 4813 89
all 4814
imp 4815 89
+ 271 323
= 142 4817
imp 4818 89
all 4819
imp 4820 89
imp 4821 89
imp 4816 4822
imp 4823 89
imp 4824 1513
imp 4825 89
imp 4826 89
imp 4812 4827
imp 4828 89
imp 4829 89
imp 443 4830
imp 4831 89
imp 4832 89
imp 294 4833
imp 4834 89
imp 4835 89
imp 279 4836
imp 4837 89
imp 4838 89
imp 264 4839
imp 4840 89
imp 4841 89
all 4842
imp 4843 89
imp 4844 89
all 4845
imp 4846 89
imp 4847 89
all 4848
imp 4849 89
imp 4850 89
all 4851
imp 4852 89
imp 4853 89
all 4854
imp 4855 89
imp 4856 89
all 4857
imp 4858 89
imp 4739 1552
imp 4860 89
imp 4861 89
imp 4732 4862
imp 4863 89
imp 4859 4864
imp 3267 1516
imp 4866 89
imp 4867 89
imp 443 4868
imp 4869 89
imp 4870 89
imp 294 4871
imp 4872 89
imp 4873 89
imp 279 4874
imp 4875 89
imp 4876 89
imp 264 4877
imp 4878 89
imp 4879 89
all 4880
imp 4881 89
imp 4882 89
all 4883
imp 4884 89
imp 4885 89
all 4886
imp 4887 89
imp 4888 89
all 4889
imp 4890 89
imp 4891 89
all 4892
imp 4893 89
imp 4894 89
all 4895
imp 4896 89
imp 3456 1555
imp 4898 89
imp 4897 4899
all 4900
spec 1560 127 2443
spec 4901 17 4902
spec 4865 5 4903
mp 4731 4904 2443
mp 4745 4800 4905
intro 4906
mp 4732 2443 2443
intro 4908
intro 4909
mp 4734 2443 4910
intro 4911
dne 4912
mp 4732 4907 4913
intro 4914
mp 4734 2443 4379
intro 4916
dne 4917
mp 3456 4915 4918
intro 4919
mp 4735 2443 2443
intro 4921
intro 4922
mp 4737 2443 4923
intro 4924
dne 4925
mp 4735 4920 4926
intro 4927
mp 4737 2443 4387
intro 4929
dne 4930
mp 3455 4928 4931
intro 4932
= 1318 250
imp 4934 89
all 4935
imp 4936 89
+ 256 311
= 255 4938
imp 4939 89
all 4940
imp 4941 89
imp 4942 89
imp 4937 4943
imp 4944 89
= 1123 266
imp 4946 89
all 4947
imp 4948 89
+ 271 304
= 142 4950
imp 4951 89
all 4952
imp 4953 89
imp 4954 89
imp 4949 4955
imp 4956 89
= 1141 281
imp 4958 89
all 4959
imp 4960 89
+ 286 330
= 17 4962
imp 4963 89
all 4964
imp 4965 89
imp 4966 89
imp 4961 4967
imp 4968 89
imp 4969 89
imp 4957 4970
imp 4971 89
imp 4972 89
imp 4945 4973
imp 4974 89
imp 4975 89
imp 443 4976
imp 4977 89
imp 4978 89
imp 294 4979
imp 4980 89
imp 4981 89
imp 279 4982
imp 4983 89
imp 4984 89
imp 264 4985
imp 4986 89
imp 4987 89
all 4988
imp 4989 89
imp 4990 89
all 4991
imp 4992 89
imp 4993 89
all 4994
imp 4995 89
imp 4996 89
all 4997
imp 4998 89
imp 4999 89
all 5000
imp 5001 89
imp 5002 89
all 5003
imp 5004 89
imp 4432 1513
imp 5006 89
imp 5007 89
imp 4420 5008
imp 5009 89
imp 5010 89
imp 443 5011
imp 5012 89
imp 5013 89
imp 294 5014
imp 5015 89
imp 5016 89
imp 279 5017
imp 5018 89
imp 5019 89
imp 264 5020
imp 5021 89
imp 5022 89
all 5023
imp 5024 89
imp 5025 89
all 5026
imp 5027 89
imp 5028 89
all 5029
imp 5030 89
imp 5031 89
all 5032
imp 5033 89
imp 5034 89
all 5035
imp 5036 89
imp 5037 89
all 5038
imp 5039 89
imp 3455 1552
imp 5041 89
imp 5042 89
imp 3454 5043
imp 5044 89
imp 5040 5045
imp 4492 1516
imp 5047 89
imp 5048 89
imp 443 5049
imp 5050 89
imp 5051 89
imp 294 5052
imp 5053 89
imp 5054 89
imp 279 5055
imp 5056 89
imp 5057 89
imp 264 5058
imp 5059 89
imp 5060 89
all 5061
imp 5062 89
imp 5063 89
all 5064
imp 5065 89
imp 5066 89
all 5067
imp 5068 89
imp 5069 89
all 5070
imp 5071 89
imp 5072 89
all 5073
imp 5074 89
imp 5075 89
all 5076
imp 5077 89
imp 4540 1555
imp 5079 89
imp 5078 5080
all 5081
spec 1560 255 2443
spec 5082 248 5083
spec 5046 142 5084
mp 5005 5085 2443
mp 4738 4933 5086
intro 5087
subst 2525 1 0 2443 2443
mp 4731 5088 5089
mp 2481 2443 5090
intro 5091
mp 207 4659 5092
intro 5093
dne 5094
mp 2481 2443 5095
intro 5096
gen 5097
mp 1467 2443 5098
intro 5099
dne 5100
intro 5101
intro 5102
gen 5103
gen 5104
gen 5105
gen 5106
gen 5107
gen 5108
mp 3334 3335 5109
v n25
= 297 5111
imp 5112 89
all 5113
imp 5114 89
imp 5115 435
all 5116
all 5117
all 5118
all 5119
all 5120
all 5121
all 5122
* 3054 248
s 5124
= 1224 5125
imp 5126 89
all 5127
imp 5128 89
* 1 5125
+ 5130 349
= 255 5131
imp 5132 89
all 5133
imp 5134 89
imp 5135 89
imp 5129 5136
imp 5137 89
* 3054 127
s 5139
= 1242 5140
imp 5141 89
all 5142
imp 5143 89
* 1 5140
+ 5145 342
= 142 5146
imp 5147 89
all 5148
imp 5149 89
imp 5150 89
imp 5144 5151
imp 5152 89
* 3054 5
s 5154
= 297 5155
imp 5156 89
all 5157
imp 5158 89
* 1 5155
+ 5160 295
= 17 5161
imp 5162 89
all 5163
imp 5164 89
imp 5165 89
imp 5159 5166
imp 5167 89
imp 5168 89
imp 5153 5169
imp 5170 89
imp 5171 89
imp 5138 5172
imp 5173 89
imp 5174 89
imp 5123 5175
imp 5176 89
imp 5177 89
imp 294 5178
imp 5179 89
imp 5180 89
imp 279 5181
imp 5182 89
imp 5183 89
imp 264 5184
imp 5185 89
imp 5186 89
all 5187
imp 5188 89
imp 5189 89
all 5190
imp 5191 89
imp 5192 89
all 5193
imp 5194 89
imp 5195 89
all 5196
imp 5197 89
imp 5198 89
all 5199
imp 5200 89
imp 5201 89
all 5202
imp 5203 89
= 323 1754
= 342 8
imp 5206 89
imp 3027 5207
imp 5208 89
imp 5209 89
imp 5205 5210
imp 5211 89
imp 5212 89
= 323 1765
= 349 8
imp 4095 89
imp 5215 5216
imp 5217 89
imp 5218 89
imp 5214 5219
imp 5220 89
imp 5213 5221
imp 5222 89
imp 5204 5223
imp 5224 89
imp 5225 89
all 5226
imp 5227 89
imp 5228 89
all 5229
imp 5230 89
imp 5231 89
all 5232
v n22
s 5234
= 297 5235
imp 5236 89
all 5237
imp 5238 89
imp 5239 435
all 5240
all 5241
all 5242
all 5243
all 5244
all 5245
all 5246
s 2713
* 5248 248
s 5249
= 2543 5250
imp 5251 89
all 5252
imp 5253 89
* 1 5250
+ 5255 480
= 255 5256
imp 5257 89
all 5258
imp 5259 89
imp 5260 89
imp 5254 5261
imp 5262 89
* 5248 127
s 5264
= 1318 5265
imp 5266 89
all 5267
imp 5268 89
* 1 5265
+ 5270 311
= 142 5271
imp 5272 89
all 5273
imp 5274 89
imp 5275 89
imp 5269 5276
imp 5277 89
* 5248 5
s 5279
= 1123 5280
imp 5281 89
all 5282
imp 5283 89
* 1 5280
+ 5285 304
= 17 5286
imp 5287 89
all 5288
imp 5289 89
imp 5290 89
imp 5284 5291
imp 5292 89
imp 5293 89
imp 5278 5294
imp 5295 89
imp 5296 89
imp 5263 5297
imp 5298 89
imp 5299 89
imp 5247 5300
imp 5301 89
imp 5302 89
imp 294 5303
imp 5304 89
imp 5305 89
imp 279 5306
imp 5307 89
imp 5308 89
imp 264 5309
imp 5310 89
imp 5311 89
all 5312
imp 5313 89
imp 5314 89
all 5315
imp 5316 89
imp 5317 89
all 5318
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
v n23
s 5330
= 297 5331
imp 5332 89
all 5333
imp 5334 89
imp 5335 435
all 5336
all 5337
all 5338
all 5339
all 5340
all 5341
all 5342
s 2841
* 5344 248
s 5345
= 2714 5346
imp 5347 89
all 5348
imp 5349 89
* 1 5346
+ 5351 2529
= 255 5352
imp 5353 89
all 5354
imp 5355 89
imp 5356 89
imp 5350 5357
imp 5358 89
* 5344 127
s 5360
= 2543 5361
imp 5362 89
all 5363
imp 5364 89
* 1 5361
+ 5366 480
= 142 5367
imp 5368 89
all 5369
imp 5370 89
imp 5371 89
imp 5365 5372
imp 5373 89
* 5344 5
s 5375
= 297 5376
imp 5377 89
all 5378
imp 5379 89
* 1 5376
+ 5381 295
= 17 5382
imp 5383 89
all 5384
imp 5385 89
imp 5386 89
imp 5380 5387
imp 5388 89
imp 5389 89
imp 5374 5390
imp 5391 89
imp 5392 89
imp 5359 5393
imp 5394 89
imp 5395 89
imp 5343 5396
imp 5397 89
imp 5398 89
imp 294 5399
imp 5400 89
imp 5401 89
imp 279 5402
imp 5403 89
imp 5404 89
imp 264 5405
imp 5406 89
imp 5407 89
all 5408
imp 5409 89
imp 5410 89
all 5411
imp 5412 89
imp 5413 89
all 5414
imp 5415 89
imp 5416 89
all 5417
imp 5418 89
imp 5419 89
all 5420
imp 5421 89
imp 5422 89
all 5423
imp 5424 89
v n26
= 297 5426
imp 5427 89
all 5428
imp 5429 89
imp 5430 435
all 5431
all 5432
all 5433
all 5434
all 5435
all 5436
all 5437
s 3041
* 5439 248
s 5440
= 1224 5441
imp 5442 89
all 5443
imp 5444 89
* 1 5441
+ 5446 349
= 255 5447
imp 5448 89
all 5449
imp 5450 89
imp 5451 89
imp 5445 5452
imp 5453 89
* 5439 127
s 5455
= 1242 5456
imp 5457 89
all 5458
imp 5459 89
* 1 5456
+ 5461 342
= 142 5462
imp 5463 89
all 5464
imp 5465 89
imp 5466 89
imp 5460 5467
imp 5468 89
* 5439 5
s 5470
= 297 5471
imp 5472 89
all 5473
imp 5474 89
* 1 5471
+ 5476 295
= 17 5477
imp 5478 89
all 5479
imp 5480 89
imp 5481 89
imp 5475 5482
imp 5483 89
imp 5484 89
imp 5469 5485
imp 5486 89
imp 5487 89
imp 5454 5488
imp 5489 89
imp 5490 89
imp 5438 5491
imp 5492 89
imp 5493 89
imp 294 5494
imp 5495 89
imp 5496 89
imp 279 5497
imp 5498 89
imp 5499 89
imp 264 5500
imp 5501 89
imp 5502 89
all 5503
imp 5504 89
imp 5505 89
all 5506
imp 5507 89
imp 5508 89
all 5509
imp 5510 89
imp 5511 89
all 5512
imp 5513 89
imp 5514 89
all 5515
imp 5516 89
imp 5517 89
all 5518
imp 5519 89
= 330 1754
= 323 5
imp 5522 1758
imp 5523 89
imp 5524 89
imp 5521 5525
imp 5526 89
imp 5527 89
= 330 1765
= 323 8
imp 5530 1769
imp 5531 89
imp 5532 89
imp 5529 5533
imp 5534 89
imp 5528 5535
imp 5536 89
imp 5520 5537
imp 5538 89
imp 5539 89
all 5540
imp 5541 89
imp 5542 89
all 5543
imp 5544 89
imp 5545 89
all 5546
imp 5547 89
imp 5425 5548
v n24
s 5550
= 297 5551
imp 5552 89
all 5553
imp 5554 89
imp 5555 435
all 5556
all 5557
all 5558
all 5559
all 5560
all 5561
all 5562
s 1587
* 5564 248
s 5565
= 2842 5566
imp 5567 89
all 5568
imp 5569 89
* 1 5566
+ 5571 2700
= 255 5572
imp 5573 89
all 5574
imp 5575 89
imp 5576 89
imp 5570 5577
imp 5578 89
* 5564 127
s 5580
= 1242 5581
imp 5582 89
all 5583
imp 5584 89
* 1 5581
+ 5586 342
= 142 5587
imp 5588 89
all 5589
imp 5590 89
imp 5591 89
imp 5585 5592
imp 5593 89
* 5564 5
s 5595
= 297 5596
imp 5597 89
all 5598
imp 5599 89
* 1 5596
+ 5601 295
= 17 5602
imp 5603 89
all 5604
imp 5605 89
imp 5606 89
imp 5600 5607
imp 5608 89
imp 5609 89
imp 5594 5610
imp 5611 89
imp 5612 89
imp 5579 5613
imp 5614 89
imp 5615 89
imp 5563 5616
imp 5617 89
imp 5618 89
imp 294 5619
imp 5620 89
imp 5621 89
imp 279 5622
imp 5623 89
imp 5624 89
imp 264 5625
imp 5626 89
imp 5627 89
all 5628
imp 5629 89
imp 5630 89
all 5631
imp 5632 89
imp 5633 89
all 5634
imp 5635 89
imp 5636 89
all 5637
imp 5638 89
imp 5639 89
all 5640
imp 5641 89
imp 5642 89
all 5643
imp 5644 89
v n27
= 297 5646
imp 5647 89
all 5648
imp 5649 89
imp 5650 435
all 5651
all 5652
all 5653
all 5654
all 5655
all 5656
all 5657
* 1210 248
s 5659
= 1224 5660
imp 5661 89
all 5662
imp 5663 89
* 1 5660
+ 5665 349
= 255 5666
imp 5667 89
all 5668
imp 5669 89
imp 5670 89
imp 5664 5671
imp 5672 89
* 1210 127
s 5674
= 1242 5675
imp 5676 89
all 5677
imp 5678 89
* 1 5675
+ 5680 342
= 142 5681
imp 5682 89
all 5683
imp 5684 89
imp 5685 89
imp 5679 5686
imp 5687 89
* 1210 5
s 5689
= 297 5690
imp 5691 89
all 5692
imp 5693 89
* 1 5690
+ 5695 295
= 17 5696
imp 5697 89
all 5698
imp 5699 89
imp 5700 89
imp 5694 5701
imp 5702 89
imp 5703 89
imp 5688 5704
imp 5705 89
imp 5706 89
imp 5673 5707
imp 5708 89
imp 5709 89
imp 5658 5710
imp 5711 89
imp 5712 89
imp 294 5713
imp 5714 89
imp 5715 89
imp 279 5716
imp 5717 89
imp 5718 89
imp 264 5719
imp 5720 89
imp 5721 89
all 5722
imp 5723 89
imp 5724 89
all 5725
imp 5726 89
imp 5727 89
all 5728
imp 5729 89
imp 5730 89
all 5731
imp 5732 89
imp 5733 89
all 5734
imp 5735 89
imp 5736 89
all 5737
imp 5738 89
= 304 1754
imp 5740 1761
imp 5741 89
imp 5742 89
= 304 1765
imp 5744 1772
imp 5745 89
imp 5743 5746
imp 5747 89
imp 5739 5748
imp 5749 89
imp 5750 89
all 5751
imp 5752 89
imp 5753 89
all 5754
imp 5755 89
imp 5756 89
all 5757
imp 5758 89
imp 5645 5759
all 5760
s 5111
= 297 5762
imp 5763 89
all 5764
imp 5765 89
imp 5766 435
all 5767
all 5768
all 5769
all 5770
all 5771
all 5772
all 5773
s 3054
* 5775 248
s 5776
= 1224 5777
imp 5778 89
all 5779
imp 5780 89
* 1 5777
+ 5782 349
= 255 5783
imp 5784 89
all 5785
imp 5786 89
imp 5787 89
imp 5781 5788
imp 5789 89
* 5775 127
s 5791
= 1242 5792
imp 5793 89
all 5794
imp 5795 89
* 1 5792
+ 5797 342
= 142 5798
imp 5799 89
all 5800
imp 5801 89
imp 5802 89
imp 5796 5803
imp 5804 89
* 5775 5
s 5806
= 297 5807
imp 5808 89
all 5809
imp 5810 89
* 1 5807
+ 5812 295
= 17 5813
imp 5814 89
all 5815
imp 5816 89
imp 5817 89
imp 5811 5818
imp 5819 89
imp 5820 89
imp 5805 5821
imp 5822 89
imp 5823 89
imp 5790 5824
imp 5825 89
imp 5826 89
imp 5774 5827
imp 5828 89
imp 5829 89
imp 294 5830
imp 5831 89
imp 5832 89
imp 279 5833
imp 5834 89
imp 5835 89
imp 264 5836
imp 5837 89
imp 5838 89
all 5839
imp 5840 89
imp 5841 89
all 5842
imp 5843 89
imp 5844 89
all 5845
imp 5846 89
imp 5847 89
all 5848
imp 5849 89
imp 5850 89
all 5851
imp 5852 89
imp 5853 89
all 5854
imp 5855 89
v n28
= 297 5857
imp 5858 89
all 5859
imp 5860 89
imp 5861 435
all 5862
all 5863
all 5864
all 5865
all 5866
all 5867
all 5868
v n21
s 5870
* 5871 248
s 5872
= 1224 5873
imp 5874 89
all 5875
imp 5876 89
* 1 5873
+ 5878 349
= 255 5879
imp 5880 89
all 5881
imp 5882 89
imp 5883 89
imp 5877 5884
imp 5885 89
* 5871 127
s 5887
= 1242 5888
imp 5889 89
all 5890
imp 5891 89
* 1 5888
+ 5893 342
= 142 5894
imp 5895 89
all 5896
imp 5897 89
imp 5898 89
imp 5892 5899
imp 5900 89
* 5871 5
s 5902
= 297 5903
imp 5904 89
all 5905
imp 5906 89
* 1 5903
+ 5908 295
= 17 5909
imp 5910 89
all 5911
imp 5912 89
imp 5913 89
imp 5907 5914
imp 5915 89
imp 5916 89
imp 5901 5917
imp 5918 89
imp 5919 89
imp 5886 5920
imp 5921 89
imp 5922 89
imp 5869 5923
imp 5924 89
imp 5925 89
imp 294 5926
imp 5927 89
imp 5928 89
imp 279 5929
imp 5930 89
imp 5931 89
imp 264 5932
imp 5933 89
imp 5934 89
all 5935
imp 5936 89
imp 5937 89
all 5938
imp 5939 89
imp 5940 89
all 5941
imp 5942 89
imp 5943 89
all 5944
imp 5945 89
imp 5946 89
all 5947
imp 5948 89
imp 5949 89
all 5950
imp 5951 89
imp 5952 1776
imp 5953 89
imp 5954 89
all 5955
imp 5956 89
imp 5957 89
all 5958
imp 5959 89
imp 5960 89
all 5961
imp 5962 89
imp 5856 5963
all 5964
all 5965
spec 1791 342 2443
spec 5966 295 5967
spec 5761 255 5968
spec 5549 248 5969
mp 5329 5970 2443
imp 1753 5223
imp 5972 89
imp 5973 89
all 5974
imp 5975 89
imp 5976 89
all 5977
imp 5978 89
imp 5979 89
all 5980
= 2543 1602
imp 5982 89
all 5983
imp 5984 89
+ 1607 480
= 255 5986
imp 5987 89
all 5988
imp 5989 89
imp 5990 89
imp 5985 5991
imp 5992 89
= 1318 1617
imp 5994 89
all 5995
imp 5996 89
+ 1622 311
= 142 5998
imp 5999 89
all 6000
imp 6001 89
imp 6002 89
imp 5997 6003
imp 6004 89
= 1123 1632
imp 6006 89
all 6007
imp 6008 89
+ 1637 304
= 17 6010
imp 6011 89
all 6012
imp 6013 89
imp 6014 89
imp 6009 6015
imp 6016 89
imp 6017 89
imp 6005 6018
imp 6019 89
imp 6020 89
imp 5993 6021
imp 6022 89
imp 6023 89
imp 1599 6024
imp 6025 89
imp 6026 89
imp 294 6027
imp 6028 89
imp 6029 89
imp 279 6030
imp 6031 89
imp 6032 89
imp 264 6033
imp 6034 89
imp 6035 89
all 6036
imp 6037 89
imp 6038 89
all 6039
imp 6040 89
imp 6041 89
all 6042
imp 6043 89
imp 6044 89
all 6045
imp 6046 89
imp 6047 89
all 6048
imp 6049 89
imp 6050 89
all 6051
imp 6052 89
= 297 3054
imp 6054 89
all 6055
imp 6056 89
imp 6057 435
all 6058
all 6059
all 6060
all 6061
all 6062
all 6063
all 6064
s 1140
* 6066 248
s 6067
= 2714 6068
imp 6069 89
all 6070
imp 6071 89
* 1 6068
+ 6073 2529
= 255 6074
imp 6075 89
all 6076
imp 6077 89
imp 6078 89
imp 6072 6079
imp 6080 89
* 6066 127
s 6082
= 2543 6083
imp 6084 89
all 6085
imp 6086 89
* 1 6083
+ 6088 480
= 142 6089
imp 6090 89
all 6091
imp 6092 89
imp 6093 89
imp 6087 6094
imp 6095 89
* 6066 5
s 6097
= 297 6098
imp 6099 89
all 6100
imp 6101 89
* 1 6098
+ 6103 295
= 17 6104
imp 6105 89
all 6106
imp 6107 89
imp 6108 89
imp 6102 6109
imp 6110 89
imp 6111 89
imp 6096 6112
imp 6113 89
imp 6114 89
imp 6081 6115
imp 6116 89
imp 6117 89
imp 6065 6118
imp 6119 89
imp 6120 89
imp 294 6121
imp 6122 89
imp 6123 89
imp 279 6124
imp 6125 89
imp 6126 89
imp 264 6127
imp 6128 89
imp 6129 89
all 6130
imp 6131 89
imp 6132 89
all 6133
imp 6134 89
imp 6135 89
all 6136
imp 6137 89
imp 6138 89
all 6139
imp 6140 89
imp 6141 89
all 6142
imp 6143 89
imp 6144 89
all 6145
imp 6146 89
= 297 5870
imp 6148 89
all 6149
imp 6150 89
imp 6151 435
all 6152
all 6153
all 6154
all 6155
all 6156
all 6157
all 6158
* 2542 248
s 6160
= 1224 6161
imp 6162 89
all 6163
imp 6164 89
* 1 6161
+ 6166 349
= 255 6167
imp 6168 89
all 6169
imp 6170 89
imp 6171 89
imp 6165 6172
imp 6173 89
* 2542 127
s 6175
= 1242 6176
imp 6177 89
all 6178
imp 6179 89
* 1 6176
+ 6181 342
= 142 6182
imp 6183 89
all 6184
imp 6185 89
imp 6186 89
imp 6180 6187
imp 6188 89
* 2542 5
s 6190
= 297 6191
imp 6192 89
all 6193
imp 6194 89
* 1 6191
+ 6196 295
= 17 6197
imp 6198 89
all 6199
imp 6200 89
imp 6201 89
imp 6195 6202
imp 6203 89
imp 6204 89
imp 6189 6205
imp 6206 89
imp 6207 89
imp 6174 6208
imp 6209 89
imp 6210 89
imp 6159 6211
imp 6212 89
imp 6213 89
imp 294 6214
imp 6215 89
imp 6216 89
imp 279 6217
imp 6218 89
imp 6219 89
imp 264 6220
imp 6221 89
imp 6222 89
all 6223
imp 6224 89
imp 6225 89
all 6226
imp 6227 89
imp 6228 89
all 6229
imp 6230 89
imp 6231 89
all 6232
imp 6233 89
imp 6234 89
all 6235
imp 6236 89
imp 6237 89
all 6238
imp 6239 89
imp 6240 5537
imp 6241 89
imp 6242 89
all 6243
imp 6244 89
imp 6245 89
all 6246
imp 6247 89
imp 6248 89
all 6249
imp 6250 89
imp 6147 6251
= 297 5439
imp 6253 89
all 6254
imp 6255 89
imp 6256 435
all 6257
all 6258
all 6259
all 6260
all 6261
all 6262
all 6263
s 1122
* 6265 248
s 6266
= 2842 6267
imp 6268 89
all 6269
imp 6270 89
* 1 6267
+ 6272 2700
= 255 6273
imp 6274 89
all 6275
imp 6276 89
imp 6277 89
imp 6271 6278
imp 6279 89
* 6265 127
s 6281
= 1242 6282
imp 6283 89
all 6284
imp 6285 89
* 1 6282
+ 6287 342
= 142 6288
imp 6289 89
all 6290
imp 6291 89
imp 6292 89
imp 6286 6293
imp 6294 89
* 6265 5
s 6296
= 297 6297
imp 6298 89
all 6299
imp 6300 89
* 1 6297
+ 6302 295
= 17 6303
imp 6304 89
all 6305
imp 6306 89
imp 6307 89
imp 6301 6308
imp 6309 89
imp 6310 89
imp 6295 6311
imp 6312 89
imp 6313 89
imp 6280 6314
imp 6315 89
imp 6316 89
imp 6264 6317
imp 6318 89
imp 6319 89
imp 294 6320
imp 6321 89
imp 6322 89
imp 279 6323
imp 6324 89
imp 6325 89
imp 264 6326
imp 6327 89
imp 6328 89
all 6329
imp 6330 89
imp 6331 89
all 6332
imp 6333 89
imp 6334 89
all 6335
imp 6336 89
imp 6337 89
all 6338
imp 6339 89
imp 6340 89
all 6341
imp 6342 89
imp 6343 89
all 6344
imp 6345 89
= 297 5234
imp 6347 89
all 6348
imp 6349 89
imp 6350 435
all 6351
all 6352
all 6353
all 6354
all 6355
all 6356
all 6357
* 2713 248
s 6359
= 1224 6360
imp 6361 89
all 6362
imp 6363 89
* 1 6360
+ 6365 349
= 255 6366
imp 6367 89
all 6368
imp 6369 89
imp 6370 89
imp 6364 6371
imp 6372 89
* 2713 127
s 6374
= 1242 6375
imp 6376 89
all 6377
imp 6378 89
* 1 6375
+ 6380 342
= 142 6381
imp 6382 89
all 6383
imp 6384 89
imp 6385 89
imp 6379 6386
imp 6387 89
* 2713 5
s 6389
= 297 6390
imp 6391 89
all 6392
imp 6393 89
* 1 6390
+ 6395 295
= 17 6396
imp 6397 89
all 6398
imp 6399 89
imp 6400 89
imp 6394 6401
imp 6402 89
imp 6403 89
imp 6388 6404
imp 6405 89
imp 6406 89
imp 6373 6407
imp 6408 89
imp 6409 89
imp 6358 6410
imp 6411 89
imp 6412 89
imp 294 6413
imp 6414 89
imp 6415 89
imp 279 6416
imp 6417 89
imp 6418 89
imp 264 6419
imp 6420 89
imp 6421 89
all 6422
imp 6423 89
imp 6424 89
all 6425
imp 6426 89
imp 6427 89
all 6428
imp 6429 89
imp 6430 89
all 6431
imp 6432 89
imp 6433 89
all 6434
imp 6435 89
imp 6436 89
all 6437
imp 6438 89
imp 6439 5748
imp 6440 89
imp 6441 89
all 6442
imp 6443 89
imp 6444 89
all 6445
imp 6446 89
imp 6447 89
all 6448
imp 6449 89
imp 6346 6450
all 6451
= 297 5330
imp 6453 89
all 6454
imp 6455 89
imp 6456 435
all 6457
all 6458
all 6459
all 6460
all 6461
all 6462
all 6463
* 2841 248
s 6465
= 1224 6466
imp 6467 89
all 6468
imp 6469 89
* 1 6466
+ 6471 349
= 255 6472
imp 6473 89
all 6474
imp 6475 89
imp 6476 89
imp 6470 6477
imp 6478 89
* 2841 127
s 6480
= 1242 6481
imp 6482 89
all 6483
imp 6484 89
* 1 6481
+ 6486 342
= 142 6487
imp 6488 89
all 6489
imp 6490 89
imp 6491 89
imp 6485 6492
imp 6493 89
* 2841 5
s 6495
= 297 6496
imp 6497 89
all 6498
imp 6499 89
* 1 6496
+ 6501 295
= 17 6502
imp 6503 89
all 6504
imp 6505 89
imp 6506 89
imp 6500 6507
imp 6508 89
imp 6509 89
imp 6494 6510
imp 6511 89
imp 6512 89
imp 6479 6513
imp 6514 89
imp 6515 89
imp 6464 6516
imp 6517 89
imp 6518 89
imp 294 6519
imp 6520 89
imp 6521 89
imp 279 6522
imp 6523 89
imp 6524 89
imp 264 6525
imp 6526 89
imp 6527 89
all 6528
imp 6529 89
imp 6530 89
all 6531
imp 6532 89
imp 6533 89
all 6534
imp 6535 89
imp 6536 89
all 6537
imp 6538 89
imp 6539 89
all 6540
imp 6541 89
imp 6542 89
all 6543
imp 6544 89
imp 6545 1776
imp 6546 89
imp 6547 89
all 6548
imp 6549 89
imp 6550 89
all 6551
imp 6552 89
imp 6553 89
all 6554
imp 6555 89
imp 1308 6556
all 6557
all 6558
spec 1791 127 2443
spec 6559 295 6560
spec 6452 255 6561
spec 6252 248 6562
mp 6053 6563 2443
= 330 342
imp 3888 89
imp 3898 6566
imp 6567 89
imp 6565 6568
imp 3888 6565
imp 3898 6570
imp 6571 89
imp 6569 6572
imp 6573 89
= 304 349
imp 3898 89
imp 6565 6576
imp 6577 89
imp 6575 6578
imp 3898 6575
imp 6565 6580
imp 6581 89
imp 6579 6582
imp 6583 89
= 311 323
imp 6565 89
imp 6575 6586
imp 6587 89
imp 6585 6588
imp 6565 6585
imp 6575 6590
imp 6591 89
imp 6589 6592
imp 6593 89
imp 1830 89
imp 719 6595
imp 6596 89
imp 6597 89
imp 1823 6598
imp 6599 89
imp 6600 89
imp 1819 6601
imp 6602 89
= 311 407
= 304 142
= 330 410
imp 6606 89
imp 6605 6607
imp 6608 89
imp 6609 89
imp 6604 6610
imp 6611 89
imp 6612 89
= 311 419
= 304 410
= 330 127
imp 6616 89
imp 6615 6617
imp 6618 89
imp 6619 89
imp 6614 6620
imp 6621 89
imp 6613 6622
= 480 4007
= 311 248
+ 248 142
= 304 6626
imp 6627 89
imp 6625 6628
imp 6629 89
imp 6630 89
imp 6624 6631
imp 6632 89
imp 6633 89
= 480 4019
= 311 6626
imp 6605 89
imp 6636 6637
imp 6638 89
imp 6639 89
imp 6635 6640
imp 6641 89
imp 6634 6642
= 330 3951
imp 3026 3955
imp 6645 89
imp 6646 89
imp 6644 6647
imp 6648 89
imp 6649 89
= 330 3962
= 323 18
imp 6652 3965
imp 6653 89
imp 6654 89
imp 6651 6655
imp 6656 89
imp 6650 6657
= 480 330
= 304 1
imp 6660 89
imp 6585 6661
imp 6662 89
imp 1756 6663
imp 2394 6664
imp 6659 6665
imp 6658 6666
imp 6643 6667
= 2529 4041
= 480 255
+ 255 248
= 311 6671
imp 6672 89
imp 6670 6673
imp 6674 89
imp 6675 89
imp 6669 6676
imp 6677 89
imp 6678 89
= 2529 4046
= 480 6671
imp 6625 89
imp 6681 6682
imp 6683 89
imp 6684 89
imp 6680 6685
imp 6686 89
imp 6679 6687
= 304 3974
imp 6689 3982
imp 6690 89
imp 6691 89
= 304 3986
imp 6693 3992
imp 6694 89
imp 6692 6695
= 2529 304
= 480 5
= 311 1
imp 6699 89
imp 6698 6700
imp 6701 89
imp 2394 6702
imp 2472 6703
imp 6697 6704
imp 6696 6705
imp 6688 6706
all 6707
* 246 342
= 2700 6709
= 2529 295
+ 295 255
= 480 6712
imp 6713 89
imp 6711 6714
imp 6715 89
imp 6716 89
imp 6710 6717
imp 6718 89
imp 6719 89
+ 6709 51
= 2700 6721
= 2529 6712
imp 6670 89
imp 6723 6724
imp 6725 89
imp 6726 89
imp 6722 6727
imp 6728 89
imp 6720 6729
= 2700 17
= 2529 5
= 480 1
imp 6733 89
imp 6732 6734
imp 6735 89
imp 2472 6736
imp 2687 6737
imp 6731 6738
imp 429 6739
imp 6730 6740
all 6741
all 6742
* 246 349
= 1586 6744
= 2700 342
+ 342 295
= 2529 6747
imp 6748 89
imp 6746 6749
imp 6750 89
imp 6751 89
imp 6745 6752
imp 6753 89
imp 6754 89
+ 6744 51
= 1586 6756
= 2700 6747
imp 6711 89
imp 6758 6759
imp 6760 89
imp 6761 89
imp 6757 6762
imp 6763 89
imp 6755 6764
= 1586 17
= 295 127
= 2700 5
= 2529 1
imp 6769 89
imp 6768 6770
imp 6771 89
imp 6767 6772
imp 2831 6773
imp 6766 6774
imp 4027 6775
imp 6765 6776
all 6777
all 6778
all 6779
* 246 323
= 2931 6781
= 1586 349
+ 349 342
= 2700 6784
imp 6785 89
imp 6783 6786
imp 6787 89
imp 6788 89
imp 6782 6789
imp 6790 89
imp 6791 89
+ 6781 51
= 2931 6793
= 1586 6784
imp 6746 89
imp 6795 6796
imp 6797 89
imp 6798 89
imp 6794 6799
imp 6800 89
imp 6792 6801
= 2931 17
= 349 142
= 342 127
= 1586 5
= 2700 1
imp 6807 89
imp 6806 6808
imp 6809 89
imp 6805 6810
imp 6804 6811
imp 6803 6812
imp 4050 6813
imp 6802 6814
all 6815
all 6816
all 6817
all 6818
= 3041 2257
= 2931 323
= 1586 2260
imp 6822 89
imp 6821 6823
imp 6824 89
imp 6825 89
imp 6820 6826
imp 6827 89
imp 6828 89
= 3041 2269
= 2931 2260
imp 6783 89
imp 6831 6832
imp 6833 89
imp 6834 89
imp 6830 6835
imp 6836 89
imp 6829 6837
= 3041 17
= 2931 5
= 1586 1
imp 6841 89
imp 6840 6842
imp 6843 89
imp 2308 6844
imp 2307 6845
imp 6839 6846
imp 429 6847
imp 6838 6848
all 6849
all 6850
all 6851
all 6852
all 6853
* 246 304
= 1109 6855
= 3041 330
+ 330 323
= 255 6858
imp 6859 89
imp 6857 6860
imp 6861 89
imp 6862 89
imp 6856 6863
imp 6864 89
imp 6865 89
+ 6855 51
= 1109 6867
= 3041 6858
= 255 323
imp 6870 89
imp 6869 6871
imp 6872 89
imp 6873 89
imp 6868 6874
imp 6875 89
imp 6866 6876
= 1109 17
= 330 142
= 323 127
= 3041 5
imp 6881 2353
imp 6882 89
imp 6880 6883
imp 6879 6884
imp 6878 6885
imp 429 6886
imp 6877 6887
all 6888
all 6889
all 6890
all 6891
all 6892
all 6893
* 246 311
= 5870 6895
= 295 304
+ 304 330
= 255 6898
imp 6899 89
imp 6897 6900
imp 6901 89
imp 6902 89
imp 6896 6903
imp 6904 89
imp 6905 89
+ 6895 51
= 5870 6907
= 295 6898
= 255 330
imp 6910 89
imp 6909 6911
imp 6912 89
imp 6913 89
imp 6908 6914
imp 6915 89
imp 6906 6916
= 5870 17
imp 6616 2355
imp 6605 6919
imp 6918 6920
imp 429 6921
imp 6917 6922
all 6923
all 6924
all 6925
all 6926
all 6927
all 6928
all 6929
* 246 480
= 342 6931
= 295 311
+ 311 304
= 255 6934
imp 6935 89
imp 6933 6936
imp 6937 89
imp 6938 89
imp 6932 6939
imp 6940 89
imp 6941 89
+ 6931 51
= 342 6943
= 295 6934
= 255 304
imp 6946 89
imp 6945 6947
imp 6948 89
imp 6949 89
imp 6944 6950
imp 6951 89
imp 6942 6952
= 311 142
= 304 127
imp 6955 2355
imp 6954 6956
imp 2280 6957
imp 429 6958
imp 6953 6959
all 6960
all 6961
all 6962
all 6963
all 6964
all 6965
all 6966
all 6967
* 246 2529
= 342 6969
= 295 480
+ 480 349
= 255 6972
imp 6973 89
imp 6971 6974
imp 6975 89
imp 6976 89
imp 6970 6977
imp 6978 89
imp 6979 89
+ 6969 51
= 342 6981
= 295 6972
imp 6983 2273
imp 6984 89
imp 6985 89
imp 6982 6986
imp 6987 89
imp 6980 6988
= 480 142
imp 6990 2356
imp 2280 6991
imp 429 6992
imp 6989 6993
all 6994
all 6995
all 6996
all 6997
all 6998
all 6999
all 7000
all 7001
all 7002
* 246 2700
= 342 7004
imp 7005 2265
imp 7006 89
imp 7007 89
+ 7004 51
= 342 7009
imp 7010 2276
imp 7011 89
imp 7008 7012
imp 7013 2359
all 7014
all 7015
all 7016
all 7017
all 7018
all 7019
all 7020
all 7021
all 7022
all 7023
spec 2371 248 2443
spec 7024 142 7025
spec 7003 127 7026
spec 6968 311 7027
spec 6930 304 7028
spec 6894 330 7029
spec 6854 17 7030
spec 6819 5 7031
spec 6780 1 7032
spec 6743 323 7033
spec 6708 349 7034
spec 6668 342 7035
mp 6623 7036 2443
mp 5222 7037 2443
mp 6585 7038 2443
mp 1756 7039 2443
mp 1768 7040 2443
intro 7041
mp 1768 2443 2443
intro 7043
intro 7044
mp 2395 2443 7045
intro 7046
dne 7047
mp 1768 7042 7048
intro 7049
mp 1756 2443 2443
intro 7051
intro 7052
mp 2395 2443 7053
intro 7054
dne 7055
mp 1756 7050 7056
intro 7057
mp 2394 2443 2443
mp 2396 7058 7059
intro 7060
imp 6659 2472
imp 6658 7062
imp 6643 7063
imp 6697 2687
imp 6696 7065
imp 6688 7066
all 7067
imp 6731 2831
imp 429 7069
imp 6730 7070
all 7071
all 7072
imp 6766 3888
imp 4027 7074
imp 6765 7075
all 7076
all 7077
all 7078
imp 6803 3898
imp 4050 7080
imp 6802 7081
all 7082
all 7083
all 7084
all 7085
imp 6839 2281
imp 429 7087
imp 6838 7088
all 7089
all 7090
all 7091
all 7092
all 7093
= 304 248
imp 6878 7095
imp 429 7096
imp 6877 7097
all 7098
all 7099
all 7100
all 7101
all 7102
all 7103
imp 6918 6625
imp 429 7105
imp 6917 7106
all 7107
all 7108
all 7109
all 7110
all 7111
all 7112
all 7113
= 480 248
imp 2280 7115
imp 429 7116
imp 6953 7117
all 7118
all 7119
all 7120
all 7121
all 7122
all 7123
all 7124
all 7125
= 2529 248
imp 2280 7127
imp 429 7128
imp 6989 7129
all 7130
all 7131
all 7132
all 7133
all 7134
all 7135
all 7136
all 7137
all 7138
= 2700 248
imp 2280 7140
imp 429 7141
imp 7013 7142
all 7143
all 7144
all 7145
all 7146
all 7147
all 7148
all 7149
all 7150
all 7151
all 7152
spec 2295 248 2443
spec 7153 142 7154
spec 7139 127 7155
spec 7126 311 7156
spec 7114 304 7157
spec 7104 330 7158
spec 7094 17 7159
spec 7086 5 7160
spec 7079 1 7161
spec 7073 323 7162
spec 7068 349 7163
spec 7064 342 7164
mp 6623 7165 2443
mp 5222 7166 2443
mp 6585 7167 2443
mp 2394 7061 7168
intro 7169
mp 6589 2443 7170
imp 2472 6659
imp 6660 7172
imp 6585 7173
imp 6658 7174
imp 6643 7175
imp 586 7176
imp 852 7177
imp 1823 7178
imp 1819 7179
imp 2687 6697
imp 6699 7181
imp 6698 7182
imp 6696 7183
imp 6688 7184
imp 852 7185
imp 719 7186
imp 1819 7187
imp 4006 7188
all 7189
imp 2831 6731
imp 6733 7191
imp 6732 7192
imp 429 7193
imp 6730 7194
imp 719 7195
imp 1823 7196
imp 4006 7197
imp 4040 7198
all 7199
all 7200
= 577 349
imp 7202 89
all 7203
imp 7204 89
imp 3888 6766
imp 6769 7206
imp 6768 7207
imp 4027 7208
imp 6765 7209
imp 719 7210
imp 1819 7211
imp 4040 7212
imp 7205 7213
all 7214
all 7215
all 7216
imp 3898 6803
imp 6807 7218
imp 6806 7219
imp 4050 7220
imp 6802 7221
imp 719 7222
imp 1823 7223
imp 7205 7224
imp 2304 7225
all 7226
all 7227
all 7228
all 7229
imp 2281 6839
imp 6841 7231
imp 6840 7232
imp 429 7233
imp 6838 7234
imp 719 7235
imp 1823 7236
imp 2304 7237
imp 2300 7238
all 7239
all 7240
all 7241
all 7242
all 7243
= 577 304
imp 7245 89
all 7246
imp 7247 89
imp 7095 6878
imp 2306 7249
imp 6881 7250
imp 429 7251
imp 6877 7252
imp 719 7253
imp 1823 7254
imp 2300 7255
imp 7248 7256
all 7257
all 7258
all 7259
all 7260
all 7261
all 7262
= 577 311
imp 7264 89
all 7265
imp 7266 89
imp 6625 6918
imp 2306 7268
imp 2305 7269
imp 429 7270
imp 6917 7271
imp 719 7272
imp 1823 7273
imp 7248 7274
imp 7267 7275
all 7276
all 7277
all 7278
all 7279
all 7280
all 7281
all 7282
= 577 480
imp 7284 89
all 7285
imp 7286 89
imp 7115 2280
imp 2306 7288
imp 2305 7289
imp 429 7290
imp 6953 7291
imp 719 7292
imp 1823 7293
imp 7267 7294
imp 7287 7295
all 7296
all 7297
all 7298
all 7299
all 7300
all 7301
all 7302
all 7303
= 577 2529
imp 7305 89
all 7306
imp 7307 89
imp 7127 2280
imp 2306 7309
imp 2305 7310
imp 429 7311
imp 6989 7312
imp 719 7313
imp 1823 7314
imp 2304 7315
imp 7308 7316
all 7317
all 7318
all 7319
all 7320
all 7321
all 7322
all 7323
all 7324
all 7325
imp 7140 2280
imp 2306 7327
imp 2305 7328
imp 429 7329
imp 7013 7330
imp 719 7331
imp 1823 7332
imp 2304 7333
imp 2300 7334
all 7335
all 7336
all 7337
all 7338
all 7339
all 7340
all 7341
all 7342
all 7343
all 7344
spec 2392 248 2443
spec 7345 142 7346
spec 7326 127 7347
spec 7304 311 7348
spec 7283 304 7349
spec 7263 330 7350
spec 7244 17 7351
spec 7230 5 7352
spec 7217 1 7353
spec 7201 323 7354
spec 7190 349 7355
spec 7180 342 7356
mp 1823 7357 2443
mp 719 7358 2443
mp 586 7359 2443
mp 590 7360 2443
mp 6623 7361 2443
mp 5222 7362 2443
mp 6575 7363 2443
mp 6565 7364 2443
mp 2394 7365 2443
intro 7366
mp 1768 7051 2443
mp 2394 7367 7368
intro 7369
mp 1768 7370 7048
intro 7371
mp 1756 7372 7056
intro 7373
imp 6660 2475
imp 6585 7375
imp 6658 7376
imp 6643 7377
imp 586 7378
imp 852 7379
imp 1823 7380
imp 1819 7381
imp 6699 3354
imp 6698 7383
imp 6696 7384
imp 6688 7385
imp 852 7386
imp 719 7387
imp 1819 7388
imp 4006 7389
all 7390
imp 6733 3881
imp 6732 7392
imp 429 7393
imp 6730 7394
imp 719 7395
imp 1823 7396
imp 4006 7397
imp 4040 7398
all 7399
all 7400
imp 6767 89
imp 2831 7402
imp 7403 89
imp 6769 7404
imp 6768 7405
imp 4027 7406
imp 6765 7407
imp 719 7408
imp 1819 7409
imp 4040 7410
imp 7205 7411
all 7412
all 7413
all 7414
imp 6805 89
imp 6804 7416
imp 7417 89
imp 6807 7418
imp 6806 7419
imp 4050 7420
imp 6802 7421
imp 719 7422
imp 1823 7423
imp 7205 7424
imp 2304 7425
all 7426
all 7427
all 7428
all 7429
imp 6841 2311
imp 6840 7431
imp 429 7432
imp 6838 7433
imp 719 7434
imp 1823 7435
imp 2304 7436
imp 2300 7437
all 7438
all 7439
all 7440
all 7441
all 7442
imp 6880 89
imp 6879 7444
imp 7445 89
imp 2306 7446
imp 6881 7447
imp 429 7448
imp 6877 7449
imp 719 7450
imp 1823 7451
imp 2300 7452
imp 7248 7453
all 7454
all 7455
all 7456
all 7457
all 7458
all 7459
imp 6605 6617
imp 7461 89
imp 2306 7462
imp 2305 7463
imp 429 7464
imp 6917 7465
imp 719 7466
imp 1823 7467
imp 7248 7468
imp 7267 7469
all 7470
all 7471
all 7472
all 7473
all 7474
all 7475
all 7476
imp 6955 89
imp 6954 7478
imp 7479 89
imp 2306 7480
imp 2305 7481
imp 429 7482
imp 6953 7483
imp 719 7484
imp 1823 7485
imp 7267 7486
imp 7287 7487
all 7488
all 7489
all 7490
all 7491
all 7492
all 7493
all 7494
all 7495
imp 6990 2309
imp 7497 89
imp 2306 7498
imp 2305 7499
imp 429 7500
imp 6989 7501
imp 719 7502
imp 1823 7503
imp 2304 7504
imp 7308 7505
all 7506
all 7507
all 7508
all 7509
all 7510
all 7511
all 7512
all 7513
all 7514
imp 7013 2314
imp 719 7516
imp 1823 7517
imp 2304 7518
imp 2300 7519
all 7520
all 7521
all 7522
all 7523
all 7524
all 7525
all 7526
all 7527
all 7528
all 7529
spec 2330 248 2443
spec 7530 142 7531
spec 7515 127 7532
spec 7496 311 7533
spec 7477 304 7534
spec 7460 330 7535
spec 7443 17 7536
spec 7430 5 7537
spec 7415 1 7538
spec 7401 323 7539
spec 7391 349 7540
spec 7382 342 7541
mp 1823 7542 2443
mp 719 7543 2443
mp 586 7544 2443
mp 590 7545 2443
mp 6623 7546 2443
mp 5222 7547 2443
mp 6575 7548 2443
mp 6565 7549 2443
mp 2396 7374 7550
intro 7551
intro 7552
mp 6591 7171 7553
intro 7554
intro 7555
mp 2399 2443 2443
intro 7557
intro 7558
mp 2401 2443 7559
intro 7560
dne 7561
mp 2399 7556 7562
intro 7563
mp 2397 2443 2443
intro 7565
intro 7566
mp 2401 2443 7567
intro 7568
dne 7569
mp 2397 7564 7570
intro 7571
= 1123 5873
imp 7573 89
all 7574
imp 7575 89
+ 5878 304
= 255 7577
imp 7578 89
all 7579
imp 7580 89
imp 7581 89
imp 7576 7582
imp 7583 89
= 1141 5888
imp 7585 89
all 7586
imp 7587 89
+ 5893 330
= 142 7589
imp 7590 89
all 7591
imp 7592 89
imp 7593 89
imp 7588 7594
imp 7595 89
= 1158 5903
imp 7597 89
all 7598
imp 7599 89
+ 5908 323
= 17 7601
imp 7602 89
all 7603
imp 7604 89
imp 7605 89
imp 7600 7606
imp 7607 89
imp 7608 89
imp 7596 7609
imp 7610 89
imp 7611 89
imp 7584 7612
imp 7613 89
imp 7614 89
imp 5869 7615
imp 7616 89
imp 7617 89
imp 294 7618
imp 7619 89
imp 7620 89
imp 279 7621
imp 7622 89
imp 7623 89
imp 264 7624
imp 7625 89
imp 7626 89
all 7627
imp 7628 89
imp 7629 89
all 7630
imp 7631 89
imp 7632 89
all 7633
imp 7634 89
imp 7635 89
all 7636
imp 7637 89
imp 7638 89
all 7639
imp 7640 89
imp 7641 89
all 7642
imp 7643 89
v n29
= 297 7645
imp 7646 89
all 7647
imp 7648 89
imp 7649 435
all 7650
all 7651
all 7652
all 7653
all 7654
all 7655
all 7656
* 5235 248
s 7658
= 1318 7659
imp 7660 89
all 7661
imp 7662 89
* 1 7659
+ 7664 311
= 255 7665
imp 7666 89
all 7667
imp 7668 89
imp 7669 89
imp 7663 7670
imp 7671 89
* 5235 127
s 7673
= 1123 7674
imp 7675 89
all 7676
imp 7677 89
* 1 7674
+ 7679 304
= 142 7680
imp 7681 89
all 7682
imp 7683 89
imp 7684 89
imp 7678 7685
imp 7686 89
* 5235 5
s 7688
= 1141 7689
imp 7690 89
all 7691
imp 7692 89
* 1 7689
+ 7694 330
= 17 7695
imp 7696 89
all 7697
imp 7698 89
imp 7699 89
imp 7693 7700
imp 7701 89
imp 7702 89
imp 7687 7703
imp 7704 89
imp 7705 89
imp 7672 7706
imp 7707 89
imp 7708 89
imp 7657 7709
imp 7710 89
imp 7711 89
imp 294 7712
imp 7713 89
imp 7714 89
imp 279 7715
imp 7716 89
imp 7717 89
imp 264 7718
imp 7719 89
imp 7720 89
all 7721
imp 7722 89
imp 7723 89
all 7724
imp 7725 89
imp 7726 89
all 7727
imp 7728 89
imp 7729 89
all 7730
imp 7731 89
imp 7732 89
all 7733
imp 7734 89
imp 7735 89
all 7736
imp 7737 89
imp 2184 1430
imp 7739 89
imp 7740 89
imp 2493 7741
imp 7742 89
imp 7743 89
imp 492 7744
imp 7745 89
imp 7746 89
imp 294 7747
imp 7748 89
imp 7749 89
imp 279 7750
imp 7751 89
imp 7752 89
imp 264 7753
imp 7754 89
imp 7755 89
all 7756
imp 7757 89
imp 7758 89
all 7759
imp 7760 89
imp 7761 89
all 7762
imp 7763 89
imp 7764 89
all 7765
imp 7766 89
imp 7767 89
all 7768
imp 7769 89
imp 7770 89
all 7771
imp 7772 89
imp 7773 89
all 7774
imp 7775 89
= 142 1
imp 7777 89
imp 2394 7778
imp 7779 89
imp 2472 7780
imp 7777 2472
imp 2394 7782
imp 7783 89
imp 7781 7784
imp 7785 89
imp 7776 7786
imp 7738 7787
v n30
= 297 7789
imp 7790 89
all 7791
imp 7792 89
imp 7793 435
all 7794
all 7795
all 7796
all 7797
all 7798
all 7799
all 7800
* 5331 248
s 7802
= 2543 7803
imp 7804 89
all 7805
imp 7806 89
* 1 7803
+ 7808 480
= 255 7809
imp 7810 89
all 7811
imp 7812 89
imp 7813 89
imp 7807 7814
imp 7815 89
* 5331 127
s 7817
= 1318 7818
imp 7819 89
all 7820
imp 7821 89
* 1 7818
+ 7823 311
= 142 7824
imp 7825 89
all 7826
imp 7827 89
imp 7828 89
imp 7822 7829
imp 7830 89
* 5331 5
s 7832
= 1123 7833
imp 7834 89
all 7835
imp 7836 89
* 1 7833
+ 7838 304
= 17 7839
imp 7840 89
all 7841
imp 7842 89
imp 7843 89
imp 7837 7844
imp 7845 89
imp 7846 89
imp 7831 7847
imp 7848 89
imp 7849 89
imp 7816 7850
imp 7851 89
imp 7852 89
imp 7801 7853
imp 7854 89
imp 7855 89
imp 294 7856
imp 7857 89
imp 7858 89
imp 279 7859
imp 7860 89
imp 7861 89
imp 264 7862
imp 7863 89
imp 7864 89
all 7865
imp 7866 89
imp 7867 89
all 7868
imp 7869 89
imp 7870 89
all 7871
imp 7872 89
imp 7873 89
all 7874
imp 7875 89
imp 7876 89
all 7877
imp 7878 89
imp 7879 89
all 7880
imp 7881 89
imp 2636 1433
imp 7883 89
imp 7884 89
imp 492 7885
imp 7886 89
imp 7887 89
imp 294 7888
imp 7889 89
imp 7890 89
imp 279 7891
imp 7892 89
imp 7893 89
imp 264 7894
imp 7895 89
imp 7896 89
all 7897
imp 7898 89
imp 7899 89
all 7900
imp 7901 89
imp 7902 89
all 7903
imp 7904 89
imp 7905 89
all 7906
imp 7907 89
imp 7908 89
all 7909
imp 7910 89
imp 7911 89
all 7912
imp 7913 89
imp 7914 89
all 7915
imp 7916 89
imp 3464 2689
imp 7918 89
imp 2687 7919
imp 3464 2693
imp 7921 89
imp 7920 7922
imp 7923 89
imp 7917 7924
imp 7882 7925
all 7926
v n31
= 297 7928
imp 7929 89
all 7930
imp 7931 89
imp 7932 435
all 7933
all 7934
all 7935
all 7936
all 7937
all 7938
all 7939
* 5551 248
s 7941
= 2714 7942
imp 7943 89
all 7944
imp 7945 89
* 1 7942
+ 7947 2529
= 255 7948
imp 7949 89
all 7950
imp 7951 89
imp 7952 89
imp 7946 7953
imp 7954 89
* 5551 127
s 7956
= 2543 7957
imp 7958 89
all 7959
imp 7960 89
* 1 7957
+ 7962 480
= 142 7963
imp 7964 89
all 7965
imp 7966 89
imp 7967 89
imp 7961 7968
imp 7969 89
* 5551 5
s 7971
= 1318 7972
imp 7973 89
all 7974
imp 7975 89
* 1 7972
+ 7977 311
= 17 7978
imp 7979 89
all 7980
imp 7981 89
imp 7982 89
imp 7976 7983
imp 7984 89
imp 7985 89
imp 7970 7986
imp 7987 89
imp 7988 89
imp 7955 7989
imp 7990 89
imp 7991 89
imp 7940 7992
imp 7993 89
imp 7994 89
imp 294 7995
imp 7996 89
imp 7997 89
imp 279 7998
imp 7999 89
imp 8000 89
imp 264 8001
imp 8002 89
imp 8003 89
all 8004
imp 8005 89
imp 8006 89
all 8007
imp 8008 89
imp 8009 89
all 8010
imp 8011 89
imp 8012 89
all 8013
imp 8014 89
imp 8015 89
all 8016
imp 8017 89
imp 8018 89
all 8019
imp 8020 89
imp 2280 2355
imp 2306 2280
imp 2305 8023
imp 8024 89
imp 8022 8025
imp 8026 89
imp 1468 8027
imp 8021 8028
all 8029
all 8030
v n32
= 297 8032
imp 8033 89
all 8034
imp 8035 89
imp 8036 435
all 8037
all 8038
all 8039
all 8040
all 8041
all 8042
all 8043
* 5762 248
s 8045
= 2842 8046
imp 8047 89
all 8048
imp 8049 89
* 1 8046
+ 8051 2700
= 255 8052
imp 8053 89
all 8054
imp 8055 89
imp 8056 89
imp 8050 8057
imp 8058 89
* 5762 127
s 8060
= 2714 8061
imp 8062 89
all 8063
imp 8064 89
* 1 8061
+ 8066 2529
= 142 8067
imp 8068 89
all 8069
imp 8070 89
imp 8071 89
imp 8065 8072
imp 8073 89
* 5762 5
s 8075
= 1158 8076
imp 8077 89
all 8078
imp 8079 89
* 1 8076
+ 8081 323
= 17 8082
imp 8083 89
all 8084
imp 8085 89
imp 8086 89
imp 8080 8087
imp 8088 89
imp 8089 89
imp 8074 8090
imp 8091 89
imp 8092 89
imp 8059 8093
imp 8094 89
imp 8095 89
imp 8044 8096
imp 8097 89
imp 8098 89
imp 294 8099
imp 8100 89
imp 8101 89
imp 279 8102
imp 8103 89
imp 8104 89
imp 264 8105
imp 8106 89
imp 8107 89
all 8108
imp 8109 89
imp 8110 89
all 8111
imp 8112 89
imp 8113 89
all 8114
imp 8115 89
imp 8116 89
all 8117
imp 8118 89
imp 8119 89
all 8120
imp 8121 89
imp 8122 89
all 8123
imp 8124 89
imp 2916 1769
imp 8126 89
imp 2915 8127
imp 1768 2915
imp 2916 8129
imp 8130 89
imp 8128 8131
imp 8132 89
imp 1468 8133
imp 8125 8134
all 8135
all 8136
all 8137
v n33
= 297 8139
imp 8140 89
all 8141
imp 8142 89
imp 8143 435
all 8144
all 8145
all 8146
all 8147
all 8148
all 8149
all 8150
s 5426
* 8152 248
s 8153
= 2944 8154
imp 8155 89
all 8156
imp 8157 89
* 1 8154
+ 8159 1586
= 255 8160
imp 8161 89
all 8162
imp 8163 89
imp 8164 89
imp 8158 8165
imp 8166 89
* 8152 127
s 8168
= 1141 8169
imp 8170 89
all 8171
imp 8172 89
* 1 8169
+ 8174 330
= 142 8175
imp 8176 89
all 8177
imp 8178 89
imp 8179 89
imp 8173 8180
imp 8181 89
* 8152 5
s 8183
= 1158 8184
imp 8185 89
all 8186
imp 8187 89
* 1 8184
+ 8189 323
= 17 8190
imp 8191 89
all 8192
imp 8193 89
imp 8194 89
imp 8188 8195
imp 8196 89
imp 8197 89
imp 8182 8198
imp 8199 89
imp 8200 89
imp 8167 8201
imp 8202 89
imp 8203 89
imp 8151 8204
imp 8205 89
imp 8206 89
imp 294 8207
imp 8208 89
imp 8209 89
imp 279 8210
imp 8211 89
imp 8212 89
imp 264 8213
imp 8214 89
imp 8215 89
all 8216
imp 8217 89
imp 8218 89
all 8219
imp 8220 89
imp 8221 89
all 8222
imp 8223 89
imp 8224 89
all 8225
imp 8226 89
imp 8227 89
all 8228
imp 8229 89
imp 8230 89
all 8231
imp 8232 89
imp 3026 2396
imp 1756 3031
imp 8235 89
imp 8234 8236
imp 8237 89
imp 1468 8238
imp 8233 8239
all 8240
all 8241
all 8242
all 8243
v n34
= 297 8245
imp 8246 89
all 8247
imp 8248 89
imp 8249 435
all 8250
all 8251
all 8252
all 8253
all 8254
all 8255
all 8256
s 5646
* 8258 248
s 8259
= 1123 8260
imp 8261 89
all 8262
imp 8263 89
* 1 8260
+ 8265 304
= 255 8266
imp 8267 89
all 8268
imp 8269 89
imp 8270 89
imp 8264 8271
imp 8272 89
* 8258 127
s 8274
= 1141 8275
imp 8276 89
all 8277
imp 8278 89
* 1 8275
+ 8280 330
= 142 8281
imp 8282 89
all 8283
imp 8284 89
imp 8285 89
imp 8279 8286
imp 8287 89
* 8258 5
s 8289
= 1158 8290
imp 8291 89
all 8292
imp 8293 89
* 1 8290
+ 8295 323
= 17 8296
imp 8297 89
all 8298
imp 8299 89
imp 8300 89
imp 8294 8301
imp 8302 89
imp 8303 89
imp 8288 8304
imp 8305 89
imp 8306 89
imp 8273 8307
imp 8308 89
imp 8309 89
imp 8257 8310
imp 8311 89
imp 8312 89
imp 294 8313
imp 8314 89
imp 8315 89
imp 279 8316
imp 8317 89
imp 8318 89
imp 264 8319
imp 8320 89
imp 8321 89
all 8322
imp 8323 89
imp 8324 89
all 8325
imp 8326 89
imp 8327 89
all 8328
imp 8329 89
imp 8330 89
all 8331
imp 8332 89
imp 8333 89
all 8334
imp 8335 89
imp 8336 89
all 8337
imp 8338 89
imp 8339 2403
all 8340
all 8341
all 8342
all 8343
all 8344
spec 8345 248 2443
spec 8244 142 8346
spec 8138 127 8347
spec 8031 17 8348
spec 7927 5 8349
spec 7788 1 8350
mp 7644 8351 2443
mp 1468 8352 2443
mp 2402 7572 8353
intro 8354
spec 1466 255 2443
mp 1753 8356 2443
intro 8357
mp 1468 8355 8358
intro 8359
mp 1833 8360 4169
intro 8361
mp 590 8362 4177
intro 8363
mp 1836 8364 4185
intro 8365
mp 586 8366 4193
intro 8367
mp 1839 8368 4201
intro 8369
mp 852 8370 4209
intro 8371
= 1158 6161
imp 8373 89
all 8374
imp 8375 89
+ 6166 323
= 255 8377
imp 8378 89
all 8379
imp 8380 89
imp 8381 89
imp 8376 8382
imp 8383 89
= 1224 6176
imp 8385 89
all 8386
imp 8387 89
+ 6181 349
= 142 8389
imp 8390 89
all 8391
imp 8392 89
imp 8393 89
imp 8388 8394
imp 8395 89
imp 8396 6205
imp 8397 89
imp 8398 89
imp 8384 8399
imp 8400 89
imp 8401 89
imp 6159 8402
imp 8403 89
imp 8404 89
imp 294 8405
imp 8406 89
imp 8407 89
imp 279 8408
imp 8409 89
imp 8410 89
imp 264 8411
imp 8412 89
imp 8413 89
all 8414
imp 8415 89
imp 8416 89
all 8417
imp 8418 89
imp 8419 89
all 8420
imp 8421 89
imp 8422 89
all 8423
imp 8424 89
imp 8425 89
all 8426
imp 8427 89
imp 8428 89
all 8429
imp 8430 89
imp 8431 4281
= 1141 6360
imp 8433 89
all 8434
imp 8435 89
+ 6365 330
= 255 8437
imp 8438 89
all 8439
imp 8440 89
imp 8441 89
imp 8436 8442
imp 8443 89
imp 8444 6407
imp 8445 89
imp 8446 89
imp 6358 8447
imp 8448 89
imp 8449 89
imp 294 8450
imp 8451 89
imp 8452 89
imp 279 8453
imp 8454 89
imp 8455 89
imp 264 8456
imp 8457 89
imp 8458 89
all 8459
imp 8460 89
imp 8461 89
all 8462
imp 8463 89
imp 8464 89
all 8465
imp 8466 89
imp 8467 89
all 8468
imp 8469 89
imp 8470 89
all 8471
imp 8472 89
imp 8473 89
all 8474
imp 8475 89
imp 8476 4328
all 8477
imp 6545 1842
all 8479
all 8480
spec 1950 255 2443
spec 8481 17 8482
spec 8478 5 8483
spec 8432 1 8484
mp 1753 8485 2443
mp 1842 8372 8486
intro 8487
mp 1830 2443 2443
intro 8489
intro 8490
mp 6596 2443 8491
intro 8492
dne 8493
mp 1830 8488 8494
intro 8495
mp 719 2443 2443
intro 8497
intro 8498
mp 6596 2443 8499
intro 8500
dne 8501
mp 719 8496 8502
intro 8503
mp 6597 2443 2443
intro 8505
intro 8506
mp 6599 2443 8507
intro 8508
dne 8509
mp 6597 8504 8510
intro 8511
mp 1823 2443 2443
intro 8513
intro 8514
mp 6599 2443 8515
intro 8516
dne 8517
mp 1823 8512 8518
intro 8519
mp 6600 2443 2443
intro 8521
intro 8522
mp 6602 2443 8523
intro 8524
dne 8525
mp 6600 8520 8526
intro 8527
mp 1819 2443 2443
intro 8529
intro 8530
mp 6602 2443 8531
intro 8532
dne 8533
mp 1819 8528 8534
intro 8535
= 297 7689
imp 8537 89
all 8538
imp 8539 89
+ 7694 295
= 17 8541
imp 8542 89
all 8543
imp 8544 89
imp 8545 89
imp 8540 8546
imp 8547 89
imp 8548 89
imp 7687 8549
imp 8550 89
imp 8551 89
imp 7672 8552
imp 8553 89
imp 8554 89
imp 7657 8555
imp 8556 89
imp 8557 89
imp 294 8558
imp 8559 89
imp 8560 89
imp 279 8561
imp 8562 89
imp 8563 89
imp 264 8564
imp 8565 89
imp 8566 89
all 8567
imp 8568 89
imp 8569 89
all 8570
imp 8571 89
imp 8572 89
all 8573
imp 8574 89
imp 8575 89
all 8576
imp 8577 89
imp 8578 89
all 8579
imp 8580 89
imp 8581 89
all 8582
imp 8583 89
= 59 295
imp 8585 89
all 8586
imp 8587 89
imp 8588 1831
all 8589
imp 8590 89
imp 590 8591
imp 8592 89
imp 8593 89
imp 1819 8594
imp 8595 89
imp 8596 89
imp 4006 8597
imp 8598 89
imp 8584 8599
= 1242 7818
imp 8601 89
all 8602
imp 8603 89
+ 7823 342
= 142 8605
imp 8606 89
all 8607
imp 8608 89
imp 8609 89
imp 8604 8610
imp 8611 89
= 297 7833
imp 8613 89
all 8614
imp 8615 89
+ 7838 295
= 17 8617
imp 8618 89
all 8619
imp 8620 89
imp 8621 89
imp 8616 8622
imp 8623 89
imp 8624 89
imp 8612 8625
imp 8626 89
imp 8627 89
imp 7816 8628
imp 8629 89
imp 8630 89
imp 7801 8631
imp 8632 89
imp 8633 89
imp 294 8634
imp 8635 89
imp 8636 89
imp 279 8637
imp 8638 89
imp 8639 89
imp 264 8640
imp 8641 89
imp 8642 89
all 8643
imp 8644 89
imp 8645 89
all 8646
imp 8647 89
imp 8648 89
all 8649
imp 8650 89
imp 8651 89
all 8652
imp 8653 89
imp 8654 89
all 8655
imp 8656 89
imp 8657 89
all 8658
imp 8659 89
imp 4040 1840
imp 8661 89
imp 8660 8662
all 8663
= 1224 7942
imp 8665 89
all 8666
imp 8667 89
+ 7947 349
= 255 8669
imp 8670 89
all 8671
imp 8672 89
imp 8673 89
imp 8668 8674
imp 8675 89
= 1242 7957
imp 8677 89
all 8678
imp 8679 89
+ 7962 342
= 142 8681
imp 8682 89
all 8683
imp 8684 89
imp 8685 89
imp 8680 8686
imp 8687 89
= 297 7972
imp 8689 89
all 8690
imp 8691 89
+ 7977 295
= 17 8693
imp 8694 89
all 8695
imp 8696 89
imp 8697 89
imp 8692 8698
imp 8699 89
imp 8700 89
imp 8688 8701
imp 8702 89
imp 8703 89
imp 8676 8704
imp 8705 89
imp 8706 89
imp 7940 8707
imp 8708 89
imp 8709 89
imp 294 8710
imp 8711 89
imp 8712 89
imp 279 8713
imp 8714 89
imp 8715 89
imp 264 8716
imp 8717 89
imp 8718 89
all 8719
imp 8720 89
imp 8721 89
all 8722
imp 8723 89
imp 8724 89
all 8725
imp 8726 89
imp 8727 89
all 8728
imp 8729 89
imp 8730 89
all 8731
imp 8732 89
imp 8733 89
all 8734
imp 8735 89
imp 8736 1842
all 8737
all 8738
spec 1950 480 2443
spec 8739 248 8740
spec 8664 142 8741
spec 8600 127 8742
mp 7644 8743 2443
mp 6603 8536 8744
intro 8745
mp 5222 2443 2443
intro 8747
intro 8748
mp 5972 2443 8749
intro 8750
dne 8751
mp 5222 8746 8752
intro 8753
mp 1753 2443 2443
intro 8755
intro 8756
mp 5972 2443 8757
intro 8758
dne 8759
mp 1753 8754 8760
intro 8761
mp 5973 8762 2443
mp 6594 2443 8763
intro 8764
gen 8765
mp 5975 2443 8766
intro 8767
dne 8768
mp 6584 2443 8769
intro 8770
gen 8771
mp 5978 2443 8772
intro 8773
dne 8774
mp 6574 2443 8775
intro 8776
gen 8777
mp 5981 6564 8778
intro 8779
dne 8780
intro 8781
mp 5224 2443 8749
intro 8783
dne 8784
mp 5222 8782 8785
intro 8786
mp 5204 2443 2443
intro 8788
intro 8789
mp 5224 2443 8790
intro 8791
dne 8792
mp 5204 8787 8793
intro 8794
mp 5225 8795 2443
mp 3907 2443 8796
intro 8797
gen 8798
mp 5227 2443 8799
intro 8800
dne 8801
mp 3897 2443 8802
intro 8803
gen 8804
mp 5230 2443 8805
intro 8806
dne 8807
mp 3887 2443 8808
intro 8809
gen 8810
mp 5233 5971 8811
intro 8812
dne 8813
intro 8814
mp 3453 8815 4650
mp 3360 2443 8816
intro 8817
gen 8818
mp 211 3351 8819
intro 8820
dne 8821
mp 2481 2443 8822
intro 8823
= 297 5550
imp 8825 89
all 8826
imp 8827 89
imp 8828 435
all 8829
all 8830
all 8831
all 8832
all 8833
all 8834
all 8835
* 1587 248
s 8837
= 1224 8838
imp 8839 89
all 8840
imp 8841 89
* 1 8838
+ 8843 349
= 255 8844
imp 8845 89
all 8846
imp 8847 89
imp 8848 89
imp 8842 8849
imp 8850 89
* 1587 127
s 8852
= 1242 8853
imp 8854 89
all 8855
imp 8856 89
* 1 8853
+ 8858 342
= 142 8859
imp 8860 89
all 8861
imp 8862 89
imp 8863 89
imp 8857 8864
imp 8865 89
* 1587 5
s 8867
= 297 8868
imp 8869 89
all 8870
imp 8871 89
* 1 8868
+ 8873 295
= 17 8874
imp 8875 89
all 8876
imp 8877 89
imp 8878 89
imp 8872 8879
imp 8880 89
imp 8881 89
imp 8866 8882
imp 8883 89
imp 8884 89
imp 8851 8885
imp 8886 89
imp 8887 89
imp 8836 8888
imp 8889 89
imp 8890 89
imp 294 8891
imp 8892 89
imp 8893 89
imp 279 8894
imp 8895 89
imp 8896 89
imp 264 8897
imp 8898 89
imp 8899 89
all 8900
imp 8901 89
imp 8902 89
all 8903
imp 8904 89
imp 8905 89
all 8906
imp 8907 89
imp 8908 89
all 8909
imp 8910 89
imp 8911 89
all 8912
imp 8913 89
imp 8914 89
all 8915
imp 8916 89
imp 3666 89
imp 2916 8918
imp 8919 89
imp 8920 89
imp 3852 8921
imp 8922 89
imp 8923 89
imp 5206 2918
imp 8925 89
imp 8926 89
imp 3856 8927
imp 8928 89
imp 8924 8929
imp 8930 89
imp 8917 8931
imp 8932 89
imp 8933 89
all 8934
imp 8935 89
imp 8936 89
all 8937
imp 8938 89
imp 8939 89
all 8940
= 297 5871
imp 8942 89
all 8943
imp 8944 89
imp 8945 435
all 8946
all 8947
all 8948
all 8949
all 8950
all 8951
all 8952
s 2542
* 8954 248
s 8955
= 1318 8956
imp 8957 89
all 8958
imp 8959 89
* 1 8956
+ 8961 311
= 255 8962
imp 8963 89
all 8964
imp 8965 89
imp 8966 89
imp 8960 8967
imp 8968 89
* 8954 127
s 8970
= 1123 8971
imp 8972 89
all 8973
imp 8974 89
* 1 8971
+ 8976 304
= 142 8977
imp 8978 89
all 8979
imp 8980 89
imp 8981 89
imp 8975 8982
imp 8983 89
* 8954 5
s 8985
= 1141 8986
imp 8987 89
all 8988
imp 8989 89
* 1 8986
+ 8991 330
= 17 8992
imp 8993 89
all 8994
imp 8995 89
imp 8996 89
imp 8990 8997
imp 8998 89
imp 8999 89
imp 8984 9000
imp 9001 89
imp 9002 89
imp 8969 9003
imp 9004 89
imp 9005 89
imp 8953 9006
imp 9007 89
imp 9008 89
imp 294 9009
imp 9010 89
imp 9011 89
imp 279 9012
imp 9013 89
imp 9014 89
imp 264 9015
imp 9016 89
imp 9017 89
all 9018
imp 9019 89
imp 9020 89
all 9021
imp 9022 89
imp 9023 89
all 9024
imp 9025 89
imp 9026 89
all 9027
imp 9028 89
imp 9029 89
all 9030
imp 9031 89
imp 9032 89
all 9033
imp 9034 89
= 297 5280
imp 9036 89
all 9037
imp 9038 89
+ 5285 295
= 17 9040
imp 9041 89
all 9042
imp 9043 89
imp 9044 89
imp 9039 9045
imp 9046 89
imp 9047 89
imp 5278 9048
imp 9049 89
imp 9050 89
imp 5263 9051
imp 9052 89
imp 9053 89
imp 5247 9054
imp 9055 89
imp 9056 89
imp 294 9057
imp 9058 89
imp 9059 89
imp 279 9060
imp 9061 89
imp 9062 89
imp 264 9063
imp 9064 89
imp 9065 89
all 9066
imp 9067 89
imp 9068 89
all 9069
imp 9070 89
imp 9071 89
all 9072
imp 9073 89
imp 9074 89
all 9075
imp 9076 89
imp 9077 89
all 9078
imp 9079 89
imp 9080 89
all 9081
imp 9082 89
imp 3027 1758
imp 9084 89
imp 9085 89
imp 5205 9086
imp 9087 89
imp 9088 89
imp 5215 1769
imp 9090 89
imp 9091 89
imp 5214 9092
imp 9093 89
imp 9089 9094
imp 9095 89
imp 5204 9096
imp 9097 89
imp 9098 89
all 9099
imp 9100 89
imp 9101 89
all 9102
imp 9103 89
imp 9104 89
all 9105
imp 9106 89
imp 9083 9107
= 1242 5361
imp 9109 89
all 9110
imp 9111 89
+ 5366 342
= 142 9113
imp 9114 89
all 9115
imp 9116 89
imp 9117 89
imp 9112 9118
imp 9119 89
imp 9120 5390
imp 9121 89
imp 9122 89
imp 5359 9123
imp 9124 89
imp 9125 89
imp 5343 9126
imp 9127 89
imp 9128 89
imp 294 9129
imp 9130 89
imp 9131 89
imp 279 9132
imp 9133 89
imp 9134 89
imp 264 9135
imp 9136 89
imp 9137 89
all 9138
imp 9139 89
imp 9140 89
all 9141
imp 9142 89
imp 9143 89
all 9144
imp 9145 89
imp 9146 89
all 9147
imp 9148 89
imp 9149 89
all 9150
imp 9151 89
imp 9152 89
all 9153
imp 9154 89
imp 5521 1761
imp 9156 89
imp 9157 89
imp 5529 1772
imp 9159 89
imp 9158 9160
imp 9161 89
imp 5520 9162
imp 9163 89
imp 9164 89
all 9165
imp 9166 89
imp 9167 89
all 9168
imp 9169 89
imp 9170 89
all 9171
imp 9172 89
imp 9155 9173
all 9174
= 1224 5566
imp 9176 89
all 9177
imp 9178 89
+ 5571 349
= 255 9180
imp 9181 89
all 9182
imp 9183 89
imp 9184 89
imp 9179 9185
imp 9186 89
imp 9187 5613
imp 9188 89
imp 9189 89
imp 5563 9190
imp 9191 89
imp 9192 89
imp 294 9193
imp 9194 89
imp 9195 89
imp 279 9196
imp 9197 89
imp 9198 89
imp 264 9199
imp 9200 89
imp 9201 89
all 9202
imp 9203 89
imp 9204 89
all 9205
imp 9206 89
imp 9207 89
all 9208
imp 9209 89
imp 9210 89
all 9211
imp 9212 89
imp 9213 89
all 9214
imp 9215 89
imp 9216 89
all 9217
imp 9218 89
imp 5739 1776
imp 9220 89
imp 9221 89
all 9222
imp 9223 89
imp 9224 89
all 9225
imp 9226 89
imp 9227 89
all 9228
imp 9229 89
imp 9219 9230
all 9231
all 9232
spec 1791 295 2443
spec 9233 255 9234
spec 9175 248 9235
spec 9108 142 9236
mp 9035 9237 2443
= 4080 127
imp 9239 89
all 9240
imp 9241 89
= 360 323
imp 9243 89
all 9244
imp 9245 89
= 341 330
imp 9247 89
all 9248
imp 9249 89
+ 330 1
= 9251 5
imp 9252 89
all 9253
imp 9254 89
imp 9255 3934
imp 9250 9256
spec 3947 349 3948
spec 9257 17 9258
= 323 3951
imp 2915 3955
imp 9261 89
imp 9262 89
imp 9260 9263
imp 9264 89
imp 9265 89
= 323 3962
= 349 18
imp 9268 3965
imp 9269 89
imp 9270 89
imp 9267 9271
imp 9272 89
imp 9266 9273
imp 9274 9250
imp 719 9275
= 330 3974
imp 9277 3982
imp 9278 89
imp 9279 89
= 330 3986
imp 9281 3992
imp 9282 89
imp 9280 9283
= 322 304
imp 9285 89
all 9286
imp 9287 89
imp 9284 9288
imp 1823 9289
all 9290
spec 2339 349 4063
spec 9291 342 9292
spec 9276 295 9293
mp 852 9294 2443
mp 8930 9295 2443
mp 9246 9259 9296
= 4080 51
imp 9298 89
all 9299
imp 9300 89
= 9251 51
imp 9302 89
all 9303
imp 9304 89
imp 590 9255
imp 9305 9306
+ 304 1
= 9308 17
imp 9309 89
all 9310
imp 9311 89
= 9308 5
imp 9313 89
all 9314
imp 9315 89
imp 123 9316
imp 9312 9317
all 9318
spec 140 349 2443
spec 9319 51 9320
spec 9307 17 9321
imp 4143 9255
spec 125 349 2443
spec 9323 51 9324
subst 4143 255 51 2443 2443
mp 4591 9325 9326
mp 9301 9322 9327
mp 852 9328 2443
mp 9242 9297 9329
mp 3911 3912 9330
intro 9331
dne 9332
intro 9333
mp 3892 2443 9334
= 342 295
= 349 1
imp 9337 89
imp 9274 9338
imp 586 9339
imp 852 9340
imp 9284 202
imp 852 9342
imp 719 9343
all 9344
spec 2348 349 4136
spec 9345 342 9346
spec 9341 295 9347
mp 586 9348 2443
mp 590 9349 2443
mp 8930 9350 2443
= 1 342
refl 295
law 9353
subst 9352 295 142 2443 9354
= 1 248
refl 142
law 9357
subst 9356 142 51 2443 9358
subst 4144 142 295 9355 9359
subst 2306 51 295 9360 2443
subst 9337 248 295 9361 2443
mp 9336 9351 9362
intro 9363
dne 9364
intro 9365
intro 9366
mp 3894 9335 9367
intro 9368
intro 9369
mp 1833 9370 4169
intro 9371
mp 590 9372 4177
intro 9373
mp 1836 9374 4185
intro 9375
mp 586 9376 4193
intro 9377
mp 1839 9378 4201
intro 9379
mp 852 9380 4209
intro 9381
= 1158 5125
imp 9383 89
all 9384
imp 9385 89
+ 5130 323
= 255 9387
imp 9388 89
all 9389
imp 9390 89
imp 9391 89
imp 9386 9392
imp 9393 89
= 1224 5140
imp 9395 89
all 9396
imp 9397 89
+ 5145 349
= 142 9399
imp 9400 89
all 9401
imp 9402 89
imp 9403 89
imp 9398 9404
imp 9405 89
imp 9406 5169
imp 9407 89
imp 9408 89
imp 9394 9409
imp 9410 89
imp 9411 89
imp 5123 9412
imp 9413 89
imp 9414 89
imp 294 9415
imp 9416 89
imp 9417 89
imp 279 9418
imp 9419 89
imp 9420 89
imp 264 9421
imp 9422 89
imp 9423 89
all 9424
imp 9425 89
imp 9426 89
all 9427
imp 9428 89
imp 9429 89
all 9430
imp 9431 89
imp 9432 89
all 9433
imp 9434 89
imp 9435 89
all 9436
imp 9437 89
imp 9438 89
all 9439
imp 9440 89
imp 9441 4281
= 1141 5441
imp 9443 89
all 9444
imp 9445 89
+ 5446 330
= 255 9447
imp 9448 89
all 9449
imp 9450 89
imp 9451 89
imp 9446 9452
imp 9453 89
imp 9454 5488
imp 9455 89
imp 9456 89
imp 5438 9457
imp 9458 89
imp 9459 89
imp 294 9460
imp 9461 89
imp 9462 89
imp 279 9463
imp 9464 89
imp 9465 89
imp 264 9466
imp 9467 89
imp 9468 89
all 9469
imp 9470 89
imp 9471 89
all 9472
imp 9473 89
imp 9474 89
all 9475
imp 9476 89
imp 9477 89
all 9478
imp 9479 89
imp 9480 89
all 9481
imp 9482 89
imp 9483 89
all 9484
imp 9485 89
imp 9486 4328
all 9487
imp 5739 1842
all 9489
all 9490
spec 1950 323 2443
spec 9491 17 9492
spec 9488 5 9493
spec 9442 1 9494
mp 8917 9495 2443
mp 1842 9382 9496
intro 9497
mp 8930 2443 2443
intro 9499
intro 9500
mp 8932 2443 9501
intro 9502
dne 9503
mp 8930 9498 9504
intro 9505
mp 8917 2443 2443
intro 9507
intro 9508
mp 8932 2443 9509
intro 9510
dne 9511
mp 8917 9506 9512
intro 9513
mp 8933 9514 2443
mp 3897 2443 9515
intro 9516
gen 9517
mp 8935 2443 9518
intro 9519
dne 9520
mp 3887 2443 9521
intro 9522
gen 9523
mp 8938 2443 9524
intro 9525
dne 9526
mp 3360 2443 9527
intro 9528
gen 9529
mp 8941 9238 9530
intro 9531
dne 9532
intro 9533
mp 1550 9534 4774
intro 9535
mp 1549 9536 4782
intro 9537
mp 4742 9538 4790
intro 9539
mp 4739 9540 4798
intro 9541
mp 4745 9542 4905
intro 9543
mp 4731 9544 5089
mp 2481 2443 9545
intro 9546
mp 207 8824 9547
intro 9548
dne 9549
mp 2481 2443 9550
intro 9551
gen 9552
mp 1467 2443 9553
intro 9554
dne 9555
intro 9556
intro 9557
gen 9558
gen 9559
gen 9560
gen 9561
gen 9562
gen 9563
intro 9564
gen 9565
mp 3255 5110 9566
mp 2411 3174 9567
intro 9568
= 6867 1
subst 422 17 419 2443 4747
+ 2052 51
= 6867 9572
refl 2269
law 9574
subst 9573 330 248 2443 9575
subst 9570 419 17 9571 9576
subst 9337 2269 17 9577 2443
intro 9578
mp 422 2443 2443
intro 9580
intro 9581
mp 424 2443 9582
intro 9583
dne 9584
mp 422 9579 9585
intro 9586
mp 421 2443 2443
intro 9588
intro 9589
mp 424 2443 9590
intro 9591
dne 9592
mp 421 9587 9593
intro 9594
mp 425 2443 2443
intro 9596
intro 9597
mp 427 2443 9598
intro 9599
dne 9600
mp 425 9595 9601
intro 9602
mp 420 2443 2443
intro 9604
intro 9605
mp 427 2443 9606
intro 9607
dne 9608
mp 420 9603 9609
intro 9610
mp 418 2443 2443
mp 428 9611 9612
mp 2280 2443 9613
intro 9614
= 297 295
imp 9616 89
all 9617
imp 9618 89
spec 196 255 2443
= 3913 295
imp 9621 89
all 9622
imp 9623 89
= 297 342
imp 9625 89
all 9626
imp 9627 89
= 1242 349
imp 9629 89
all 9630
imp 9631 89
= 1242 5
imp 9633 89
all 9634
imp 9635 89
imp 3930 9636
imp 9632 9637
= 1224 17
imp 9639 89
all 9640
imp 9641 89
= 1224 5
imp 9643 89
all 9644
imp 9645 89
imp 123 9646
imp 9642 9647
all 9648
spec 140 302 2443
spec 9649 295 9650
spec 9638 255 9651
= 1158 342
imp 9653 89
all 9654
imp 9655 89
= 297 1157
imp 9657 89
all 9658
imp 9659 89
= 1242 1140
imp 9661 89
all 9662
imp 9663 89
= 1141 5
imp 9665 89
all 9666
imp 9667 89
imp 9668 9636
imp 9664 9669
spec 9649 1223 9650
spec 9670 295 9671
= 302 1223
= 296 1
imp 9674 9636
spec 125 302 2443
spec 9675 1223 9676
= 296 208
refl 302
law 9679
subst 9678 255 349 2443 9680
mp 9673 9677 9681
mp 9660 9672 9682
+ 6858 1
= 9684 342
imp 9685 89
all 9686
imp 9687 89
= 1158 6858
imp 9689 89
all 9690
imp 9691 89
= 1141 6898
imp 9693 89
all 9694
imp 9695 89
+ 6898 1
= 9697 5
imp 9698 89
all 9699
imp 9700 89
imp 9701 9668
imp 9696 9702
= 1123 17
imp 9704 89
all 9705
imp 9706 89
= 1123 5
imp 9708 89
all 9709
imp 9710 89
imp 123 9711
imp 9707 9712
all 9713
spec 140 1223 2443
spec 9714 2260 9715
spec 9703 295 9716
+ 0 323
s 9718
+ 9719 1
= 9720 6858
imp 9721 89
all 9722
imp 9723 89
= 1158 9719
imp 9725 89
all 9726
imp 9727 89
+ 0 330
s 9729
= 1141 9730
imp 9731 89
all 9732
imp 9733 89
+ 9730 1
= 9735 5
imp 9736 89
all 9737
imp 9738 89
imp 9739 9668
imp 9734 9740
+ 0 349
s 9742
spec 9714 9743 9715
spec 9741 2260 9744
= 1223 9743
= 1157 1
imp 9747 9668
spec 125 1223 2443
spec 9748 9743 9749
+ 51 349
= 1 9719
= 9719 1
+ 349 51
+ 1 323
= 4080 9755
spec 15 349 2443
spec 9756 51 9757
+ 323 51
= 1 9759
= 9759 1
+ 349 0
s 9762
+ 323 0
s 9764
= 9765 208
add0 349
law 9767
refl 9763
law 9769
subst 9766 9762 349 9768 9770
addS 349 0
law 9772
subst 9761 9763 1223 9771 9773
refl 9754
law 9775
subst 9760 9754 1223 9774 9776
= 9719 208
spec 3 349 2443
refl 9743
law 9780
subst 9778 9742 349 9779 9781
subst 9753 1223 9754 9777 9782
subst 9753 9754 9751 9758 9783
subst 9752 9743 9751 9784 9781
subst 9747 9754 9751 9758 9777
subst 9747 9751 9743 9785 9786
mp 9746 9750 9787
mp 9728 9745 9788
= 9684 6858
imp 9790 89
all 9791
imp 9792 89
= 9735 6898
imp 9794 89
all 9795
imp 9796 89
imp 9701 9739
imp 9797 9798
+ 0 304
s 9800
+ 9801 1
= 9802 17
imp 9803 89
all 9804
imp 9805 89
= 9802 5
imp 9807 89
all 9808
imp 9809 89
imp 123 9810
imp 9806 9811
all 9812
spec 140 9743 2443
spec 9813 2260 9814
spec 9799 2260 9815
= 4080 323
imp 9817 89
all 9818
imp 9819 89
+ 304 5
= 9735 9821
imp 9822 89
all 9823
imp 9824 89
imp 9255 9825
imp 7248 9826
+ 0 17
s 9828
+ 9829 1
+ 311 5
= 9830 9831
imp 9832 89
all 9833
imp 9834 89
imp 123 9835
imp 7267 9836
all 9837
= 9830 150
imp 9839 89
all 9840
imp 9841 89
imp 123 9842
imp 852 9843
all 9844
all 9845
spec 2154 0 2443
spec 9846 323 9847
spec 9838 349 9848
spec 9827 349 9849
mp 2300 9850 2443
spec 107 349 2443
mp 9820 9851 9852
mp 9724 9816 9853
= 2260 2260
= 6858 1
imp 9856 9701
spec 125 2260 2443
spec 9857 2260 9858
refl 2260
law 9860
mp 9855 9859 9861
mp 9793 9854 9862
mp 9724 9789 9863
mp 9692 9717 9864
= 2260 295
spec 9857 295 9858
subst 9352 295 2260 2443 9354
mp 9866 9867 9868
mp 9688 9865 9869
mp 9656 9683 9870
mp 9628 9652 9871
= 1242 295
imp 9873 89
all 9874
imp 9875 89
= 3913 1241
imp 9877 89
all 9878
imp 9879 89
= 3926 1223
imp 9881 89
all 9882
imp 9883 89
imp 9646 3930
imp 9884 9885
spec 4091 296 4092
spec 9886 255 9887
spec 117 295 2443
mp 9880 9888 9889
= 1 295
refl 255
law 9892
subst 9891 255 1 2443 9893
subst 9352 295 5 2443 9354
= 184 321
imp 9896 89
all 9897
imp 9898 89
= 360 302
imp 9900 89
all 9901
imp 9902 89
= 303 5
imp 9904 89
all 9905
imp 9906 89
= 360 5
imp 9908 89
all 9909
imp 9910 89
imp 9907 9911
imp 9903 9912
= 341 17
imp 9914 89
all 9915
imp 9916 89
imp 123 3934
imp 9917 9918
all 9919
spec 140 6 2443
spec 9920 340 9921
spec 9913 1 9922
= 6 340
= 183 1
imp 9925 9911
spec 125 6 2443
spec 9926 340 9927
= 183 208
refl 6
law 9930
subst 9929 5 142 2443 9931
mp 9924 9928 9932
mp 9899 9923 9933
+ 6626 1
= 9935 5
imp 9936 89
all 9937
imp 9938 89
= 322 6626
imp 9940 89
all 9941
imp 9942 89
= 303 6671
imp 9944 89
all 9945
imp 9946 89
+ 6671 1
= 9948 5
imp 9949 89
all 9950
imp 9951 89
imp 9952 9907
imp 9947 9953
= 297 17
imp 9955 89
all 9956
imp 9957 89
= 297 5
imp 9959 89
all 9960
imp 9961 89
imp 123 9962
imp 9958 9963
all 9964
spec 140 340 2443
spec 9965 410 9966
spec 9954 1 9967
+ 0 248
s 9969
+ 9970 1
= 9971 6626
imp 9972 89
all 9973
imp 9974 89
= 322 9970
imp 9976 89
all 9977
imp 9978 89
+ 0 255
s 9980
= 303 9981
imp 9982 89
all 9983
imp 9984 89
+ 9981 1
= 9986 5
imp 9987 89
all 9988
imp 9989 89
imp 9990 9907
imp 9985 9991
+ 0 142
s 9993
spec 9965 9994 9966
spec 9992 410 9995
= 340 9994
= 321 1
imp 9998 9907
spec 125 340 2443
spec 9999 9994 10000
+ 51 142
= 1 9970
= 9970 1
+ 142 51
+ 248 1
+ 1 248
= 10006 10007
spec 15 142 2443
spec 10008 51 10009
+ 248 51
= 1 10011
= 10011 1
+ 142 0
s 10014
+ 248 0
s 10016
= 10017 208
add0 142
law 10019
refl 10015
law 10021
subst 10018 10014 142 10020 10022
addS 142 0
law 10024
subst 10013 10015 340 10023 10025
refl 10005
law 10027
subst 10012 10005 340 10026 10028
= 9970 208
spec 3 142 2443
refl 9994
law 10032
subst 10030 9993 142 10031 10033
subst 10004 340 10005 10029 10034
subst 10004 10005 10002 10010 10035
subst 10003 9994 10002 10036 10033
subst 9998 10005 10002 10010 10029
subst 9998 10002 9994 10037 10038
mp 9997 10001 10039
mp 9979 9996 10040
+ 142 248
+ 10042 1
= 10043 6626
imp 10044 89
all 10045
imp 10046 89
= 9971 10042
imp 10048 89
all 10049
imp 10050 89
+ 248 255
= 9986 10052
imp 10053 89
all 10054
imp 10055 89
+ 10052 1
= 10057 5
imp 10058 89
all 10059
imp 10060 89
imp 10061 9990
imp 10056 10062
+ 0 295
s 10064
+ 10065 1
= 10066 17
imp 10067 89
all 10068
imp 10069 89
= 10066 5
imp 10071 89
all 10072
imp 10073 89
imp 123 10074
imp 10070 10075
all 10076
+ 127 142
spec 140 9994 2443
spec 10077 10078 10079
spec 10063 410 10080
= 10006 248
imp 10082 89
all 10083
imp 10084 89
+ 255 1
= 10086 5
imp 10087 89
all 10088
imp 10089 89
= 9986 834
imp 10091 89
all 10092
imp 10093 89
imp 10090 10094
imp 1823 10095
+ 255 5
= 9830 10097
imp 10098 89
all 10099
imp 10100 89
imp 123 10101
imp 1819 10102
all 10103
spec 9846 127 9847
spec 10104 142 10105
spec 10096 142 10106
mp 719 10107 2443
spec 107 142 2443
mp 10085 10108 10109
mp 10051 10081 10110
= 10078 410
= 10042 1
imp 10113 10061
spec 125 10078 2443
spec 10114 410 10115
= 1 6626
spec 10008 127 10009
refl 410
law 10119
subst 10117 410 10078 10118 10120
mp 10112 10116 10121
mp 10047 10111 10122
mp 9975 10041 10123
mp 9943 9968 10124
= 410 1
= 6626 1
imp 10127 9952
spec 125 410 2443
spec 10128 1 10129
refl 1
law 10131
subst 2042 1 410 2443 10132
mp 10126 10130 10133
mp 9939 10125 10134
mp 3944 9934 10135
subst 738 5 295 9895 10136
subst 9646 1 255 9894 10137
mp 9876 9890 10138
mp 9624 9872 10139
mp 9619 9620 10140
intro 10141
dne 10142
intro 10143
mp 411 2443 2443
intro 10145
intro 10146
mp 413 2443 10147
intro 10148
dne 10149
mp 411 10144 10150
intro 10151
mp 409 2443 2443
intro 10153
intro 10154
mp 413 2443 10155
intro 10156
dne 10157
mp 409 10152 10158
intro 10159
mp 414 2443 2443
intro 10161
intro 10162
mp 416 2443 10163
intro 10164
dne 10165
mp 414 10160 10166
intro 10167
mp 408 2443 2443
intro 10169
intro 10170
mp 416 2443 10171
intro 10172
dne 10173
mp 408 10168 10174
intro 10175
mp 417 10176 2443
mp 2280 2443 10177
intro 10178
mp 418 9615 10179
intro 10180
dne 10181
intro 10182
mp 2272 2443 2443
intro 10184
intro 10185
mp 2274 2443 10186
intro 10187
dne 10188
mp 2272 10183 10189
intro 10190
mp 2271 2443 2443
intro 10192
intro 10193
mp 2274 2443 10194
intro 10195
dne 10196
mp 2271 10191 10197
intro 10198
mp 2275 2443 2443
intro 10200
intro 10201
mp 2277 2443 10202
intro 10203
dne 10204
mp 2275 10199 10205
intro 10206
mp 2270 2443 2443
intro 10208
intro 10209
mp 2277 2443 10210
intro 10211
dne 10212
mp 2270 10207 10213
intro 10214
mp 2268 2443 2443
mp 2278 10215 10216
mp 2280 2443 10217
intro 10218
= 1242 342
imp 10220 89
all 10221
imp 10222 89
spec 196 295 2443
+ 295 1
= 10225 342
imp 10226 89
all 10227
imp 10228 89
= 1224 342
imp 10230 89
all 10231
imp 10232 89
= 3913 5
imp 10234 89
all 10235
imp 10236 89
imp 10237 9646
imp 10233 10238
= 1158 17
imp 10240 89
all 10241
imp 10242 89
= 1158 5
imp 10244 89
all 10245
imp 10246 89
imp 123 10247
imp 10243 10248
all 10249
spec 140 296 2443
spec 10250 255 10251
spec 10239 295 10252
= 1141 295
imp 10254 89
all 10255
imp 10256 89
= 1224 1122
imp 10258 89
all 10259
imp 10260 89
imp 9711 9646
imp 10261 10262
spec 10250 1157 10251
spec 10263 255 10264
= 296 1157
= 1241 1
imp 10267 9646
spec 125 296 2443
spec 10268 1157 10269
= 1241 208
refl 296
law 10272
subst 10271 295 323 2443 10273
mp 10266 10270 10274
mp 9664 10265 10275
= 9684 295
imp 10277 89
all 10278
imp 10279 89
= 1141 6858
imp 10281 89
all 10282
imp 10283 89
= 1123 6898
imp 10285 89
all 10286
imp 10287 89
imp 9701 9711
imp 10288 10289
= 1318 17
imp 10291 89
all 10292
imp 10293 89
= 1318 5
imp 10295 89
all 10296
imp 10297 89
imp 123 10298
imp 10294 10299
all 10300
spec 140 1157 2443
spec 10301 2260 10302
spec 10290 255 10303
= 9735 6858
imp 10305 89
all 10306
imp 10307 89
= 1123 9801
imp 10309 89
all 10310
imp 10311 89
imp 9810 9711
imp 10312 10313
spec 10301 9719 10302
spec 10314 2260 10315
= 1157 9719
= 1140 1
imp 10318 9711
spec 125 1157 2443
spec 10319 9719 10320
+ 51 323
= 1 9730
= 9730 1
+ 1 330
= 9251 10325
spec 15 323 2443
spec 10326 51 10327
+ 330 51
= 1 10329
= 10329 1
+ 330 0
s 10332
= 10333 208
add0 323
law 10335
refl 9765
law 10337
subst 10334 9764 323 10336 10338
addS 323 0
law 10340
subst 10331 9765 1157 10339 10341
refl 9759
law 10343
subst 10330 9759 1157 10342 10344
= 9730 208
spec 3 323 2443
refl 9719
law 10348
subst 10346 9718 323 10347 10349
subst 10324 1157 9759 10345 10350
subst 10324 9759 10322 10328 10351
subst 10323 9719 10322 10352 10349
subst 10318 9759 10322 10328 10345
subst 10318 10322 9719 10353 10354
mp 10317 10321 10355
mp 9734 10316 10356
+ 323 330
+ 10358 1
= 10359 6858
imp 10360 89
all 10361
imp 10362 89
= 9735 10358
imp 10364 89
all 10365
imp 10366 89
+ 330 304
= 9802 10368
imp 10369 89
all 10370
imp 10371 89
+ 10368 1
= 10373 5
imp 10374 89
all 10375
imp 10376 89
imp 10377 9810
imp 10372 10378
+ 0 311
s 10380
+ 10381 1
= 10382 17
imp 10383 89
all 10384
imp 10385 89
= 10382 5
imp 10387 89
all 10388
imp 10389 89
imp 123 10390
imp 10386 10391
all 10392
+ 349 323
spec 140 9719 2443
spec 10393 10394 10395
spec 10379 2260 10396
= 9251 330
imp 10398 89
all 10399
imp 10400 89
+ 330 5
= 9802 10402
imp 10403 89
all 10404
imp 10405 89
imp 9316 10406
imp 2300 10407
= 9830 9821
imp 10409 89
all 10410
imp 10411 89
imp 123 10412
imp 7248 10413
all 10414
spec 9846 349 9847
spec 10415 323 10416
spec 10408 323 10417
mp 2304 10418 2443
spec 107 323 2443
mp 10401 10419 10420
mp 10367 10397 10421
= 10394 2260
= 10358 1
imp 10424 10377
spec 125 10394 2443
spec 10425 2260 10426
= 1 6858
spec 10326 349 10327
subst 10428 2260 10394 10429 9861
mp 10423 10427 10430
mp 10363 10422 10431
mp 10308 10357 10432
mp 10284 10304 10433
= 2260 255
spec 9857 255 9858
subst 9891 255 2260 2443 9893
mp 10435 10436 10437
mp 10280 10434 10438
mp 10257 10276 10439
mp 9876 10253 10440
= 10225 296
imp 10442 89
all 10443
imp 10444 89
imp 9636 10237
imp 9880 10446
= 3926 17
imp 10448 89
all 10449
imp 10450 89
imp 123 3930
imp 10451 10452
all 10453
spec 140 255 2443
spec 10454 302 10455
spec 10447 295 10456
spec 117 255 2443
mp 10445 10457 10458
= 7 340
imp 10460 89
all 10461
imp 10462 89
imp 3944 201
imp 9899 10464
= 360 17
imp 10466 89
all 10467
imp 10468 89
imp 123 9911
imp 10469 10470
all 10471
spec 140 208 2443
spec 10472 359 10473
spec 10465 5 10474
= 208 359
= 6 1
imp 10477 201
spec 125 208 2443
spec 10478 359 10479
= 6 208
refl 208
law 10482
subst 10481 1 127 2443 10483
mp 10476 10480 10484
mp 10463 10475 10485
= 9935 17
imp 10487 89
all 10488
imp 10489 89
= 341 6626
imp 10491 89
all 10492
imp 10493 89
= 322 6671
imp 10495 89
all 10496
imp 10497 89
imp 9952 3944
imp 10498 10499
= 303 17
imp 10501 89
all 10502
imp 10503 89
imp 123 9907
imp 10504 10505
all 10506
spec 140 359 2443
spec 10507 410 10508
spec 10500 5 10509
+ 9994 1
= 10511 6626
imp 10512 89
all 10513
imp 10514 89
= 341 9994
imp 10516 89
all 10517
imp 10518 89
= 9971 5
imp 10520 89
all 10521
imp 10522 89
imp 10523 3944
imp 9979 10524
+ 0 127
s 10526
spec 10507 10527 10508
spec 10525 410 10528
= 359 10527
= 340 1
imp 10531 3944
spec 125 359 2443
spec 10532 10527 10533
+ 51 127
= 1 9994
= 9994 1
+ 127 51
+ 1 142
= 143 10539
spec 15 127 2443
spec 10540 51 10541
= 1 10005
= 10005 1
+ 127 0
s 10545
= 10015 208
add0 127
law 10548
refl 10546
law 10550
subst 10547 10545 127 10549 10551
addS 127 0
law 10553
subst 10544 10546 359 10552 10554
refl 10538
law 10556
subst 10543 10538 359 10555 10557
= 9994 208
spec 3 127 2443
refl 10527
law 10561
subst 10559 10526 127 10560 10562
subst 10537 359 10538 10558 10563
subst 10537 10538 10535 10542 10564
subst 10536 10527 10535 10565 10562
subst 10531 10538 10535 10542 10558
subst 10531 10535 10527 10566 10567
mp 10530 10534 10568
mp 10519 10529 10569
= 9935 6626
imp 10571 89
all 10572
imp 10573 89
= 9971 6671
imp 10575 89
all 10576
imp 10577 89
imp 9952 10523
imp 10578 10579
= 9986 17
imp 10581 89
all 10582
imp 10583 89
imp 123 9990
imp 10584 10585
all 10586
spec 140 10527 2443
spec 10587 410 10588
spec 10580 410 10589
= 143 142
imp 10591 89
all 10592
imp 10593 89
= 10006 5
imp 10595 89
all 10596
imp 10597 89
= 9971 10097
imp 10599 89
all 10600
imp 10601 89
imp 10598 10602
imp 1819 10603
+ 295 5
= 9830 10605
imp 10606 89
all 10607
imp 10608 89
imp 123 10609
imp 4006 10610
all 10611
spec 9846 142 9847
spec 10612 127 10613
spec 10604 127 10614
mp 1823 10615 2443
spec 107 127 2443
mp 10594 10616 10617
mp 10515 10590 10618
= 410 410
spec 10128 410 10129
mp 10620 10621 10120
mp 10574 10619 10622
mp 10515 10570 10623
mp 10494 10510 10624
= 410 5
spec 10128 5 10129
subst 2022 5 410 2443 4752
mp 10626 10627 10628
mp 10490 10625 10629
mp 9917 10486 10630
subst 782 1 255 9894 10631
subst 9636 5 295 9895 10632
mp 9628 10459 10633
mp 10229 10441 10634
mp 10223 10224 10635
intro 10636
dne 10637
intro 10638
mp 422 10639 9585
intro 10640
mp 421 10641 9593
intro 10642
mp 425 10643 9601
intro 10644
mp 420 10645 9609
intro 10646
mp 428 10647 9612
mp 2280 2443 10648
intro 10649
= 6855 1
subst 422 17 407 2443 4747
= 6855 2052
refl 2257
law 10654
subst 10653 330 248 2443 10655
subst 10651 407 17 10652 10656
subst 9337 2257 17 10657 2443
intro 10658
mp 411 10659 10150
intro 10660
mp 409 10661 10158
intro 10662
mp 414 10663 10166
intro 10664
mp 408 10665 10174
intro 10666
mp 417 10667 2443
mp 2280 2443 10668
intro 10669
mp 418 10650 10670
intro 10671
dne 10672
intro 10673
mp 2261 2443 2443
intro 10675
intro 10676
mp 2263 2443 10677
intro 10678
dne 10679
mp 2261 10674 10680
intro 10681
mp 2259 2443 2443
intro 10683
intro 10684
mp 2263 2443 10685
intro 10686
dne 10687
mp 2259 10682 10688
intro 10689
mp 2264 2443 2443
intro 10691
intro 10692
mp 2266 2443 10693
intro 10694
dne 10695
mp 2264 10690 10696
intro 10697
mp 2258 2443 2443
intro 10699
intro 10700
mp 2266 2443 10701
intro 10702
dne 10703
mp 2258 10698 10704
intro 10705
mp 2267 10706 2443
mp 2280 2443 10707
intro 10708
mp 2268 10219 10709
intro 10710
dne 10711
intro 10712
intro 10713
intro 10714
intro 10715
intro 10716
intro 10717
intro 10718
intro 10719
intro 10720
gen 10721
gen 10722
gen 10723
gen 10724
gen 10725
gen 10726
gen 10727
gen 10728
gen 10729
gen 10730
gen 10731
gen 10732
mp 2393 9569 10733
intro 10734
+ 142 349
+ 248 323
= 10737 1
= 10737 10006
refl 10736
law 10740
subst 10739 349 127 2443 10741
subst 10738 410 5 10628 10742
= 6858 9755
subst 10744 323 142 2443 9861
subst 9856 10736 5 10743 10745
subst 4095 2260 5 10746 2443
mp 2305 2443 10747
subst 2042 1 127 2443 10132
subst 4143 127 1 10749 2443
subst 2917 349 1 10750 2443
mp 2306 10748 10751
intro 10752
intro 10753
mp 422 10754 9585
intro 10755
mp 421 10756 9593
intro 10757
mp 425 10758 9601
intro 10759
mp 420 10760 9609
intro 10761
mp 428 10762 9612
mp 2355 2443 10763
intro 10764
= 2052 6867
imp 10766 89
all 10767
imp 10768 89
spec 2255 330 2443
= 407 2269
spec 10767 248 2443
= 4007 1
subst 4145 342 17 2443 4147
subst 1768 342 2269 2443 10774
subst 10773 17 2269 10775 10652
mp 10771 10772 10776
intro 10777
mp 10769 10770 10778
intro 10779
dne 10780
intro 10781
mp 411 10782 10150
intro 10783
mp 409 10784 10158
intro 10785
mp 414 10786 10166
intro 10787
mp 408 10788 10174
intro 10789
mp 417 10790 2443
mp 2355 2443 10791
intro 10792
mp 418 10765 10793
intro 10794
dne 10795
intro 10796
mp 2272 10797 10189
intro 10798
mp 2271 10799 10197
intro 10800
mp 2275 10801 10205
intro 10802
mp 2270 10803 10213
intro 10804
mp 2278 10805 10216
mp 2355 2443 10806
intro 10807
= 2052 4019
imp 10809 89
all 10810
imp 10811 89
spec 2255 248 2443
= 2257 419
spec 10810 330 2443
subst 9337 17 419 2443 2443
subst 4145 342 2257 2443 4147
subst 10651 342 419 10816 10817
mp 10814 10815 10818
intro 10819
mp 10812 10813 10820
intro 10821
dne 10822
intro 10823
mp 422 10824 9585
intro 10825
mp 421 10826 9593
intro 10827
mp 425 10828 9601
intro 10829
mp 420 10830 9609
intro 10831
mp 428 10832 9612
mp 2355 2443 10833
intro 10834
= 330 1
subst 2022 5 142 2443 4752
subst 10836 142 5 10837 2443
subst 4095 323 5 10838 2443
mp 2305 2443 10839
subst 10738 410 1 10133 10742
subst 9856 10736 1 10841 10745
subst 2917 2260 1 10842 2443
mp 2306 10840 10843
intro 10844
intro 10845
mp 411 10846 10150
intro 10847
mp 409 10848 10158
intro 10849
mp 414 10850 10166
intro 10851
mp 408 10852 10174
intro 10853
mp 417 10854 2443
mp 2355 2443 10855
intro 10856
mp 418 10835 10857
intro 10858
dne 10859
intro 10860
mp 2261 10861 10680
intro 10862
mp 2259 10863 10688
intro 10864
mp 2264 10865 10696
intro 10866
mp 2258 10867 10704
intro 10868
mp 2267 10869 2443
mp 2355 2443 10870
intro 10871
mp 2268 10808 10872
intro 10873
dne 10874
intro 10875
intro 10876
intro 10877
intro 10878
intro 10879
gen 10880
gen 10881
gen 10882
gen 10883
gen 10884
gen 10885
gen 10886
gen 10887
gen 10888
gen 10889
gen 10890
gen 10891
mp 2372 10735 10892
intro 10893
spec 204 1 2443
spec 203 5 10895
mp 738 10896 10631
subst 2022 5 1 2443 4752
mp 2042 10897 10898
intro 10899
intro 10900
mp 422 10901 9585
intro 10902
mp 421 10903 9593
intro 10904
mp 425 10905 9601
intro 10906
mp 420 10907 9609
intro 10908
mp 428 10909 9612
mp 202 2443 10910
intro 10911
imp 9911 2091
spec 204 5 2443
spec 10913 1 10914
mp 201 10915 10136
intro 10916
mp 411 10917 10150
intro 10918
mp 409 10919 10158
intro 10920
mp 414 10921 10166
intro 10922
mp 408 10923 10174
intro 10924
mp 417 10925 2443
mp 202 2443 10926
intro 10927
mp 418 10912 10928
intro 10929
dne 10930
intro 10931
intro 10932
intro 10933
gen 10934
gen 10935
gen 10936
gen 10937
gen 10938
gen 10939
mp 2352 10894 10940
intro 10941
+ 4007 1
= 10943 4019
imp 10944 89
all 10945
imp 10946 89
= 303 4007
imp 10948 89
all 10949
imp 10950 89
= 297 4041
imp 10952 89
all 10953
imp 10954 89
+ 4041 1
= 10956 5
imp 10957 89
all 10958
imp 10959 89
imp 10960 9962
imp 10955 10961
= 1242 17
imp 10963 89
all 10964
imp 10965 89
imp 123 9636
imp 10966 10967
all 10968
spec 140 321 2443
spec 10969 407 10970
spec 10962 419 10971
* 51 255
s 10973
+ 10974 1
= 10975 4007
imp 10976 89
all 10977
imp 10978 89
= 303 10974
imp 10980 89
all 10981
imp 10982 89
* 51 295
s 10984
= 297 10985
imp 10986 89
all 10987
imp 10988 89
+ 10985 1
= 10990 5
imp 10991 89
all 10992
imp 10993 89
imp 10994 9962
imp 10989 10995
spec 10969 250 10970
spec 10996 407 10997
= 321 250
= 302 1
imp 11000 9962
spec 125 321 2443
spec 11001 250 11002
+ 51 248
= 1 10974
= 10974 1
+ 1 255
= 10086 11007
spec 15 248 2443
spec 11008 51 11009
+ 255 51
= 1 11011
= 11011 1
+ 255 0
s 11014
= 11015 208
add0 248
law 11017
refl 10017
law 11019
subst 11016 10016 248 11018 11020
addS 248 0
law 11022
subst 11013 10017 321 11021 11023
refl 10011
law 11025
subst 11012 10011 321 11024 11026
= 10974 208
spec 56 248 2443
refl 250
law 11030
subst 11028 249 248 11029 11031
subst 11006 321 10011 11027 11032
subst 11006 10011 11004 11010 11033
subst 11005 250 11004 11034 11031
subst 11000 10011 11004 11010 11027
subst 11000 11004 250 11035 11036
mp 10999 11003 11037
mp 10983 10998 11038
= 10943 4007
imp 11040 89
all 11041
imp 11042 89
= 10990 4041
imp 11044 89
all 11045
imp 11046 89
imp 10960 10994
imp 11047 11048
* 51 342
s 11050
+ 11051 1
= 11052 17
imp 11053 89
all 11054
imp 11055 89
= 11052 5
imp 11057 89
all 11058
imp 11059 89
imp 123 11060
imp 11056 11061
all 11062
spec 140 250 2443
spec 11063 407 11064
spec 11049 407 11065
= 10086 255
imp 11067 89
all 11068
imp 11069 89
= 247 246
imp 11071 89
all 11072
imp 11073 89
= 10225 5
imp 11075 89
all 11076
imp 11077 89
= 10990 2248
imp 11079 89
all 11080
imp 11081 89
imp 11078 11082
imp 4006 11083
imp 11074 11084
* 51 17
s 11086
+ 11087 1
= 11088 2248
imp 11089 89
all 11090
imp 11091 89
imp 123 11092
imp 586 11093
imp 11074 11094
all 11095
= 247 127
imp 11097 89
all 11098
imp 11099 89
= 11088 163
imp 11101 89
all 11102
imp 11103 89
imp 123 11104
imp 586 11105
imp 11100 11106
all 11107
all 11108
spec 2130 51 2443
spec 11109 246 11110
spec 11096 248 11111
spec 11085 248 11112
spec 107 246 2443
mp 11074 11113 11114
mp 1819 11115 2443
spec 107 248 2443
mp 11070 11116 11117
mp 10979 11066 11118
= 407 407
imp 10773 10960
spec 125 407 2443
spec 11121 407 11122
refl 407
law 11124
mp 11120 11123 11125
mp 11043 11119 11126
mp 10979 11039 11127
mp 10951 10972 11128
s 407
s 4007
= 11131 1
+ 248 248
+ 51 11133
= 1 4019
= 4019 1
+ 11133 51
+ 255 255
+ 11138 51
= 11139 1
+ 248 11004
+ 255 577
+ 51 10086
= 11142 11143
+ 295 8
+ 5 10225
= 11145 11146
all 11147
spec 34 248 2443
spec 11148 51 11149
spec 11144 248 11150
+ 248 10011
+ 255 11011
= 11153 10086
refl 11152
law 11155
subst 11154 10011 11004 11010 11156
+ 11138 1
+ 255 10086
= 11158 11159
+ 10605 1
= 11161 11145
all 11162
spec 23 248 2443
spec 11163 248 11164
spec 11160 51 11165
subst 11140 11152 11141 11157 11166
subst 11140 11141 11134 11151 11167
+ 1 51
= 4019 11169
+ 51 51
* 11171 248
* 11171 255
= 11173 1
+ 249 249
+ 10973 10973
= 11176 1
+ 248 249
+ 255 10973
= 11179 10086
refl 11178
law 11181
subst 11180 249 248 11029 11182
+ 1 10973
= 11176 11184
refl 11175
law 11186
subst 11185 249 248 11029 11187
subst 11177 11178 11133 11183 11188
* 11171 1
+ 55 55
= 11190 11191
+ 51 5
* 11193 1
+ 55 59
= 11194 11195
all 11196
spec 80 51 2443
spec 11197 51 11198
spec 11192 248 11199
subst 11174 11175 11133 11189 11200
* 1 255
= 4007 11202
= 1 11171
= 11171 1
+ 51 0
s 11206
= 11207 208
add0 51
law 11209
refl 11207
law 11211
subst 11208 11206 51 11210 11212
addS 51 0
law 11214
subst 11205 11207 246 11213 11215
refl 11171
law 11217
subst 11204 11171 246 11216 11218
subst 11203 246 11171 11219 11125
subst 10773 11172 11133 11201 11220
refl 419
law 11222
subst 11170 407 11133 11221 11223
subst 11136 11137 11134 11168 11224
subst 11135 419 11134 11225 11223
s 11133
= 1 11139
+ 11133 0
s 11229
+ 11138 0
s 11231
= 11232 208
add0 11133
law 11234
refl 11230
law 11236
subst 11233 11229 11133 11235 11237
addS 11133 0
law 11239
subst 11140 11230 11227 11238 11240
refl 11137
law 11242
subst 11228 11137 11227 11241 11243
= 11131 208
refl 11130
law 11246
subst 11245 407 11133 11221 11247
subst 11132 11227 11137 11244 11248
subst 11132 11137 11134 11168 11249
subst 11132 11134 419 11226 11250
spec 117 407 2443
subst 10960 11130 419 11251 11252
mp 10947 11129 11253
subst 9962 419 17 9571 11254
intro 11255
mp 422 11256 9585
intro 11257
mp 421 11258 9593
intro 11259
mp 425 11260 9601
intro 11261
mp 420 11262 9609
intro 11263
mp 428 11264 9612
mp 2335 2443 11265
intro 11266
subst 9962 407 17 10652 11128
intro 11268
mp 411 11269 10150
intro 11270
mp 409 11271 10158
intro 11272
mp 414 11273 10166
intro 11274
mp 408 11275 10174
intro 11276
mp 417 11277 2443
mp 2335 2443 11278
intro 11279
mp 418 11267 11280
intro 11281
dne 11282
intro 11283
intro 11284
gen 11285
gen 11286
gen 11287
gen 11288
gen 11289
gen 11290
mp 2343 10942 11291
intro 11292
+ 349 142
= 10394 11294
= 10325 10007
imp 11296 2281
+ 1 304
= 11298 13
= 304 5
imp 11299 11300
all 11301
spec 46 323 2443
spec 11302 142 11303
spec 11297 349 11304
= 10042 10007
subst 4151 349 127 2443 4153
refl 10078
law 11308
subst 11306 127 349 11307 11309
subst 10127 10078 11294 11310 10118
subst 2090 410 11294 11311 2443
subst 4095 5 11294 11312 2443
subst 9856 295 11294 11313 9868
subst 10424 2260 11294 11314 10430
mp 11295 11305 11315
mp 2307 2443 11316
mp 2308 11317 2443
intro 11318
intro 11319
subst 2917 1 127 2443 2443
subst 9891 255 349 2443 9893
subst 4143 255 127 11321 11322
mp 2308 11320 11323
intro 11324
mp 422 11325 9585
intro 11326
mp 421 11327 9593
intro 11328
mp 425 11329 9601
intro 11330
mp 420 11331 9609
intro 11332
mp 428 11333 9612
mp 2311 2443 11334
intro 11335
mp 2311 2443 10177
intro 11337
mp 418 11336 11338
intro 11339
dne 11340
intro 11341
mp 2272 11342 10189
intro 11343
mp 2271 11344 10197
intro 11345
mp 2275 11346 10205
intro 11347
mp 2270 11348 10213
intro 11349
mp 2278 11350 10216
mp 2311 2443 11351
intro 11352
mp 2311 2443 10648
intro 11354
mp 2307 2443 2443
+ 323 127
= 2260 11357
= 9755 10539
imp 11359 2307
= 10325 13
= 330 5
imp 11361 11362
all 11363
spec 46 349 2443
spec 11364 127 11365
spec 11360 323 11366
= 6626 10539
subst 4099 323 142 2443 4101
subst 11368 142 323 11369 10120
subst 119 410 11357 11370 2443
subst 2917 1 11357 11371 2443
subst 9856 255 11357 11372 10437
mp 11358 11367 11373
mp 2308 11356 11374
intro 11375
intro 11376
subst 4095 5 142 2443 2443
subst 9352 295 323 2443 9354
subst 10836 295 142 11378 11379
mp 2307 11377 11380
intro 11381
mp 411 11382 10150
intro 11383
mp 409 11384 10158
intro 11385
mp 414 11386 10166
intro 11387
mp 408 11388 10174
intro 11389
mp 417 11390 2443
mp 2311 2443 11391
intro 11392
mp 418 11355 11393
intro 11394
dne 11395
intro 11396
mp 2261 11397 10680
intro 11398
mp 2259 11399 10688
intro 11400
mp 2264 11401 10696
intro 11402
mp 2258 11403 10704
intro 11404
mp 2267 11405 2443
mp 2311 2443 11406
intro 11407
mp 2268 11353 11408
intro 11409
dne 11410
intro 11411
intro 11412
intro 11413
intro 11414
intro 11415
intro 11416
intro 11417
intro 11418
gen 11419
gen 11420
gen 11421
gen 11422
gen 11423
gen 11424
gen 11425
gen 11426
gen 11427
gen 11428
gen 11429
gen 11430
mp 2331 11293 11431
intro 11432
= 246 208
imp 11434 89
all 11435
imp 2041 89
spec 213 246 2443
= 0 246
imp 590 3338
spec 204 0 2443
spec 11440 246 11441
spec 581 51 2443
mp 2047 11442 11443
= 1 246
refl 246
law 11446
subst 11445 246 0 2443 11447
mp 11439 11444 11448
intro 11449
mp 11437 11438 11450
= 304 255
* 304 208
* 255 208
= 11453 11454
* 311 208
* 295 208
= 11456 11457
= 311 295
imp 11458 11459
* 480 208
= 11461 236
imp 11462 6698
all 11463
spec 244 304 2443
spec 11464 255 11465
spec 11460 1 11466
* 311 1
* 295 1
= 11468 11469
* 311 246
= 11471 1
* 255 246
= 6895 1
= 4041 1
* 295 246
= 1 11476
= 11476 1
* 255 11171
* 295 11171
= 11480 1
* 255 51
+ 11482 11482
* 295 51
+ 11484 11484
= 11485 1
+ 255 11482
+ 295 11484
= 11488 10225
spec 53 255 2443
refl 11487
law 11491
subst 11489 11482 255 11490 11492
+ 1 11484
= 11485 11494
refl 11483
law 11496
subst 11495 11482 255 11490 11497
subst 11486 11487 11138 11493 11498
* 295 577
+ 11484 11469
= 11500 11501
* 342 8
* 342 5
* 342 1
+ 11504 11505
= 11503 11506
all 11507
spec 74 255 2443
spec 11508 51 11509
spec 11502 51 11510
subst 11481 11483 11138 11499 11511
= 11476 11469
refl 11473
law 11514
subst 11513 246 11171 11219 11515
subst 11478 11479 11138 11512 11516
subst 11477 11473 11138 11517 11515
* 11171 295
= 11519 1
+ 10984 10984
= 11521 1
+ 295 10984
= 11523 10225
spec 56 255 2443
refl 11179
law 11526
subst 11524 10973 255 11525 11527
+ 1 10984
= 11521 11529
refl 11176
law 11531
subst 11530 10973 255 11525 11532
subst 11522 11179 11138 11528 11533
spec 11192 255 11199
subst 11520 11176 11138 11534 11535
* 1 295
= 4041 11537
refl 4007
law 11539
subst 11538 246 11171 11219 11540
subst 11475 11173 11138 11536 11541
subst 11475 11138 11473 11518 11542
+ 51 6855
+ 51 4007
= 11544 11545
+ 1 6895
+ 1 4041
= 11547 11548
= 6895 4041
imp 11549 11550
+ 1 6931
= 11552 13
= 6931 5
imp 11553 11554
all 11555
spec 46 6855 2443
spec 11556 4007 11557
spec 11551 51 11558
+ 51 6895
= 11560 1
= 6907 1
= 4046 1
+ 51 11138
+ 51 4041
= 1 11565
= 11565 577
refl 11545
law 11568
subst 11567 4007 11138 11542 11569
subst 11566 11545 11564 11570 11569
+ 295 295
+ 11572 51
= 11573 1
+ 51 255
+ 255 11575
+ 295 577
+ 51 10225
= 11577 11578
+ 342 8
+ 5 3913
= 11580 11581
all 11582
spec 34 255 2443
spec 11583 51 11584
spec 11579 255 11585
+ 295 51
+ 295 11587
= 11588 10225
+ 1 295
= 10225 11590
spec 15 255 2443
spec 11591 51 11592
refl 11153
law 11594
subst 11589 11011 11575 11593 11595
+ 11572 1
+ 295 10225
= 11597 11598
+ 342 5
+ 11600 1
= 11601 11580
all 11602
spec 23 255 2443
spec 11603 255 11604
spec 11599 51 11605
subst 11574 11153 11576 11596 11606
subst 11574 11576 11564 11586 11607
= 4046 11169
refl 4019
law 11610
subst 11609 4007 11138 11542 11611
subst 11563 11139 11564 11608 11612
subst 11563 11564 11545 11571 11613
subst 7777 4019 11545 11614 2443
subst 4143 127 11545 11615 2443
subst 4151 349 6867 2443 4153
subst 11562 349 11545 11616 11617
+ 304 304
+ 51 11619
= 1 6907
+ 11619 51
+ 311 311
+ 11623 51
= 11624 1
+ 51 304
+ 304 11626
+ 311 577
+ 311 1
+ 51 11629
= 11628 11630
+ 480 8
+ 480 1
+ 5 11633
= 11632 11634
all 11635
spec 34 304 2443
spec 11636 51 11637
spec 11631 304 11638
+ 304 51
+ 304 11640
+ 311 51
+ 311 11642
= 11643 11629
+ 1 311
= 11629 11645
spec 15 304 2443
spec 11646 51 11647
refl 11641
law 11649
subst 11644 11640 11626 11648 11650
+ 11623 1
+ 311 11629
= 11652 11653
+ 480 5
+ 11655 1
= 11656 11632
all 11657
spec 23 304 2443
spec 11658 304 11659
spec 11654 51 11660
subst 11625 11641 11627 11651 11661
subst 11625 11627 11620 11639 11662
= 6907 11169
* 11171 304
* 11171 311
= 11666 1
* 51 304
+ 11668 11668
* 51 311
+ 11670 11670
= 11671 1
+ 304 11668
+ 311 11670
= 11674 11629
spec 56 304 2443
refl 11673
law 11677
subst 11675 11668 304 11676 11678
+ 1 11670
= 11671 11680
refl 11669
law 11682
subst 11681 11668 304 11676 11683
subst 11672 11673 11619 11679 11684
spec 11192 304 11199
subst 11667 11669 11619 11685 11686
* 1 311
= 6895 11688
refl 6855
law 11690
subst 11689 246 11171 11219 11691
subst 11474 11665 11619 11687 11692
refl 6867
law 11694
subst 11664 6855 11619 11693 11695
subst 11562 11622 11620 11663 11696
subst 11621 6867 11620 11697 11695
= 11560 577
refl 11544
law 11700
subst 11699 6855 11619 11693 11701
subst 11561 11620 6867 11698 11702
subst 11561 6867 11545 11618 11703
mp 11546 11559 11704
subst 11474 4007 11473 11543 11705
= 1 6895
subst 11707 6855 11619 11693 11691
* 304 11171
* 311 11171
= 11710 1
* 304 51
+ 11712 11712
* 311 51
+ 11714 11714
= 11715 1
+ 304 11712
+ 311 11714
= 11718 11629
spec 53 304 2443
refl 11717
law 11721
subst 11719 11712 304 11720 11722
+ 1 11714
= 11715 11724
refl 11713
law 11726
subst 11725 11712 304 11720 11727
subst 11716 11717 11619 11723 11728
* 311 577
+ 11714 11468
= 11730 11731
* 480 8
* 480 5
* 480 1
+ 11734 11735
= 11733 11736
all 11737
spec 74 304 2443
spec 11738 51 11739
spec 11732 51 11740
subst 11711 11713 11619 11729 11741
= 11471 11468
* 304 246
refl 11744
law 11745
subst 11743 246 11171 11219 11746
subst 11472 11709 11619 11742 11747
subst 11472 11619 6855 11708 11748
subst 11472 6855 11473 11706 11749
subst 11470 246 208 2443 11750
mp 11455 11467 11751
mp 11452 2443 11752
intro 11753
gen 11754
mp 11436 11451 11755
intro 11756
dne 11757
intro 11758
mp 422 11759 9585
intro 11760
mp 421 11761 9593
intro 11762
mp 425 11763 9601
intro 11764
mp 420 11765 9609
intro 11766
mp 428 11767 9612
mp 2281 2443 11768
intro 11769
mp 2281 2443 10791
intro 11771
mp 418 11770 11772
intro 11773
dne 11774
intro 11775
mp 2272 11776 10189
intro 11777
mp 2271 11778 10197
intro 11779
mp 2275 11780 10205
intro 11781
mp 2270 11782 10213
intro 11783
mp 2278 11784 10216
mp 2281 2443 11785
intro 11786
mp 2281 2443 10833
intro 11788
subst 7777 4007 11473 11543 2443
subst 4143 127 11473 11790 2443
subst 4151 349 6855 2443 4153
subst 11474 349 11473 11791 11792
subst 11472 6855 11473 11793 11749
subst 11470 246 208 2443 11794
mp 11455 11467 11795
mp 11452 2443 11796
intro 11797
gen 11798
mp 11436 11451 11799
intro 11800
dne 11801
intro 11802
mp 411 11803 10150
intro 11804
mp 409 11805 10158
intro 11806
mp 414 11807 10166
intro 11808
mp 408 11809 10174
intro 11810
mp 417 11811 2443
mp 2281 2443 11812
intro 11813
mp 418 11789 11814
intro 11815
dne 11816
intro 11817
mp 2261 11818 10680
intro 11819
mp 2259 11820 10688
intro 11821
mp 2264 11822 10696
intro 11823
mp 2258 11824 10704
intro 11825
mp 2267 11826 2443
mp 2281 2443 11827
intro 11828
mp 2268 11787 11829
intro 11830
dne 11831
intro 11832
intro 11833
intro 11834
gen 11835
gen 11836
gen 11837
gen 11838
gen 11839
gen 11840
gen 11841
gen 11842
gen 11843
gen 11844
gen 11845
gen 11846
mp 2296 11433 11847
intro 11848
spec 2255 1 2443
gen 11850
mp 2256 11849 11851
intro 11852
= 2052 1765
imp 11854 89
spec 2252 5 2443
spec 11855 1 11856
mp 2250 11857 2443
mp 89 2443 11858
intro 11859
gen 11860
mp 2252 2443 11861
intro 11862
dne 11863
intro 11864
gen 11865
mp 2256 11853 11866
intro 11867
imp 219 89
s 1765
+ 11870 1
= 11871 1765
imp 11872 89
all 11873
imp 11874 89
spec 196 2249 2443
+ 1765 1
= 11877 1765
imp 11878 89
all 11879
imp 11880 89
s 3962
+ 11882 1
= 11883 3962
imp 11884 89
all 11885
imp 11886 89
+ 3962 1
= 11888 5
imp 11889 89
all 11890
imp 11891 89
= 11883 5
imp 11893 89
all 11894
imp 11895 89
imp 11892 11896
imp 11887 11897
s 3986
+ 11899 1
= 11900 17
imp 11901 89
all 11902
imp 11903 89
= 11900 5
imp 11905 89
all 11906
imp 11907 89
imp 123 11908
imp 11904 11909
all 11910
s 2249
spec 140 11912 2443
spec 11911 2249 11913
spec 11898 2249 11914
* 246 183
+ 11916 1
= 11917 1765
imp 11918 89
all 11919
imp 11920 89
= 11871 11916
imp 11922 89
all 11923
imp 11924 89
* 246 359
= 11883 11926
imp 11927 89
all 11928
imp 11929 89
+ 11926 1
= 11931 5
imp 11932 89
all 11933
imp 11934 89
imp 11935 11896
imp 11930 11936
* 246 6
spec 11911 11938 11913
spec 11937 2249 11939
= 11912 11938
= 11870 1
imp 11942 11896
spec 125 11912 2443
spec 11943 11938 11944
+ 5 5
+ 51 11946
+ 51 11947
= 1 11916
= 11916 1
* 11171 11193
+ 51 17
* 11171 11952
= 11953 1
+ 11193 11193
+ 11952 11952
= 11956 1
+ 5 11193
+ 51 11958
+ 17 11952
+ 51 11960
= 11961 577
+ 17 577
+ 51 25
= 11963 11964
+ 127 8
+ 5 128
= 11966 11967
all 11968
spec 34 5 2443
spec 11969 51 11970
spec 11965 5 11971
refl 11959
law 11973
subst 11962 11958 11947 11972 11974
+ 11952 1
= 11976 11964
+ 11193 1
+ 51 8
= 11978 11979
all 11980
spec 23 51 2443
spec 11981 5 11982
spec 11977 11193 11983
subst 11957 11959 11948 11975 11984
* 51 11193
+ 11986 11986
* 51 11952
+ 11988 11988
= 11989 1
+ 11193 11986
+ 11952 11988
= 11992 11976
= 11988 1
* 51 51
+ 11995 280
+ 11995 11086
= 11997 1
+ 51 280
+ 51 11086
= 12000 577
spec 56 5 2443
refl 11999
law 12003
subst 12001 280 5 12002 12004
+ 1 11086
= 11997 12006
spec 56 51 2443
refl 11996
law 12009
subst 12007 11995 51 12008 12010
subst 11998 11999 11193 12005 12011
* 51 577
+ 11995 55
= 12013 12014
* 51 8
+ 280 55
= 12016 12017
all 12018
spec 74 51 2443
spec 12019 51 12020
spec 12015 5 12021
subst 11994 11996 11193 12012 12022
refl 11991
law 12024
subst 11993 11986 11193 12023 12025
+ 1 11988
= 11989 12027
refl 11987
law 12029
subst 12028 11986 11193 12023 12030
subst 11990 11991 11955 12026 12031
spec 11192 11193 11199
subst 11954 11987 11955 12032 12033
subst 11954 11955 11948 11985 12034
* 11171 6
* 11171 183
= 12037 11190
+ 5 51
= 25 42
spec 15 5 2443
spec 12040 51 12041
+ 17 51
= 1 12043
= 12043 1
+ 5 0
s 12046
+ 17 0
s 12048
= 12049 208
add0 5
law 12051
refl 12047
law 12053
subst 12050 12046 5 12052 12054
addS 5 0
law 12056
subst 12045 12047 6 12055 12057
refl 12039
law 12059
subst 12044 12039 6 12058 12060
subst 9925 12039 11193 12042 12061
refl 12036
law 12063
subst 12038 6 11193 12062 12064
* 1 183
= 11916 12066
refl 11938
law 12068
subst 12067 246 11171 11219 12069
subst 11950 12036 11951 12065 12070
subst 11950 11951 11948 12035 12071
subst 11949 11938 11948 12072 12069
+ 11947 51
+ 17 17
+ 51 12075
+ 12076 51
= 12077 1
+ 11946 51
+ 51 12079
+ 12075 51
+ 51 12081
= 12082 577
= 12081 1
+ 5 12039
+ 17 12043
= 12086 25
refl 12085
law 12088
subst 12087 12039 11193 12042 12089
+ 12075 1
+ 17 25
= 12091 12092
= 174 11966
all 12094
spec 23 5 2443
spec 12095 5 12096
spec 12093 51 12097
subst 12084 12085 11958 12090 12098
subst 12084 11958 11947 11972 12099
refl 12080
law 12101
subst 12083 12079 11947 12100 12102
+ 12076 1
+ 51 12091
= 12104 12105
spec 11981 11946 11982
spec 12106 51 12107
subst 12078 12080 11948 12103 12108
s 11947
= 1 12077
+ 11947 0
s 12112
+ 12076 0
s 12114
= 12115 208
add0 11947
law 12117
refl 12113
law 12119
subst 12116 12112 11947 12118 12120
addS 11947 0
law 12122
subst 12078 12113 12110 12121 12123
refl 12074
law 12125
subst 12111 12074 12110 12124 12126
= 11870 208
= 1765 1
= 1765 11169
= 1754 1
* 11171 5
* 11171 17
= 12133 1
+ 280 280
+ 11086 11086
= 12136 1
+ 5 280
+ 17 11086
= 12139 25
refl 12138
law 12141
subst 12140 280 5 12002 12142
= 12136 12006
refl 12135
law 12145
subst 12144 280 5 12002 12146
subst 12137 12138 11946 12143 12147
spec 11192 5 11199
subst 12134 12135 11946 12148 12149
* 1 17
= 1754 12151
refl 2248
law 12153
subst 12152 246 11171 11219 12154
subst 12131 12132 11946 12150 12155
refl 2249
law 12157
subst 12130 2248 11946 12156 12158
subst 12129 12079 11947 12100 12159
refl 11912
law 12161
subst 12128 2249 11947 12160 12162
subst 11942 12110 12074 12127 12163
subst 11942 12074 11948 12109 12164
subst 11942 11948 11938 12073 12165
mp 11941 11945 12166
mp 11925 11940 12167
+ 2248 1
= 12169 1765
imp 12170 89
all 12171
imp 12172 89
= 11917 2248
imp 12174 89
all 12175
imp 12176 89
= 11931 1754
imp 12178 89
all 12179
imp 12180 89
+ 1754 1
= 12182 5
imp 12183 89
all 12184
imp 12185 89
imp 12186 11935
imp 12181 12187
* 246 340
+ 12189 1
= 12190 17
imp 12191 89
all 12192
imp 12193 89
= 12190 5
imp 12195 89
all 12196
imp 12197 89
imp 123 12198
imp 12194 12199
all 12200
spec 140 11938 2443
spec 12201 2052 12202
spec 12188 2249 12203
= 11931 2248
imp 12205 89
all 12206
imp 12207 89
imp 9911 12208
imp 11074 12209
= 12182 2248
imp 12211 89
all 12212
imp 12213 89
imp 123 12214
imp 11074 12215
all 12216
= 12182 163
imp 12218 89
all 12219
imp 12220 89
imp 123 12221
imp 11100 12222
all 12223
all 12224
spec 172 246 2443
spec 12225 246 12226
spec 12217 6 12227
spec 12210 1 12228
mp 11074 12229 11114
spec 916 1 2443
spec 915 5 12231
mp 11869 12232 2443
mp 201 12230 12233
mp 12177 12204 12234
= 2248 1
imp 12236 12186
spec 125 2052 2443
spec 12237 2249 12238
mp 2250 12239 2443
mp 12173 12235 12240
mp 11921 12168 12241
mp 11875 11915 12242
spec 107 2249 2443
mp 11881 12243 12244
mp 11875 11876 12245
mp 89 2443 12246
intro 12247
s 1754
+ 12249 1
= 12250 1754
imp 12251 89
all 12252
imp 12253 89
spec 196 2248 2443
= 12182 1754
imp 12256 89
all 12257
imp 12258 89
s 3951
+ 12260 1
= 12261 3951
imp 12262 89
all 12263
imp 12264 89
+ 3951 1
= 12266 5
imp 12267 89
all 12268
imp 12269 89
= 12261 5
imp 12271 89
all 12272
imp 12273 89
imp 12270 12274
imp 12265 12275
s 3974
+ 12277 1
= 12278 17
imp 12279 89
all 12280
imp 12281 89
= 12278 5
imp 12283 89
all 12284
imp 12285 89
imp 123 12286
imp 12282 12287
all 12288
s 2248
spec 140 12290 2443
spec 12289 2248 12291
spec 12276 2248 12292
= 12169 1754
imp 12294 89
all 12295
imp 12296 89
= 12250 2248
imp 12298 89
all 12299
imp 12300 89
= 12261 1754
imp 12302 89
all 12303
imp 12304 89
imp 12186 12274
imp 12305 12306
spec 12289 2052 12291
spec 12307 2248 12308
= 12290 2052
= 12249 1
imp 12311 12274
spec 125 12290 2443
spec 12312 2052 12313
= 1 2248
refl 2052
law 12316
subst 12315 2052 2249 2443 12317
= 1 1765
subst 12319 2249 11947 12160 12158
s 11946
= 1 12081
+ 11946 0
s 12323
+ 12075 0
s 12325
= 12326 208
add0 11946
law 12328
refl 12324
law 12330
subst 12327 12323 11946 12329 12331
addS 11946 0
law 12333
subst 12084 12324 12321 12332 12334
refl 12079
law 12336
subst 12322 12079 12321 12335 12337
= 12249 208
refl 12290
law 12340
subst 12339 2248 11946 12156 12341
subst 12311 12321 12079 12338 12342
subst 12311 12079 11947 12100 12343
subst 12311 11947 2249 12320 12344
subst 12311 2249 2052 12318 12345
mp 12310 12314 12346
mp 12301 12309 12347
spec 12217 1 12227
spec 12216 5 12349
mp 11074 12350 11114
mp 219 12351 2443
mp 12297 12348 12352
mp 12254 12293 12353
spec 107 2248 2443
mp 12259 12354 12355
mp 12254 12255 12356
mp 89 2443 12357
intro 12358
mp 11869 12248 12359
intro 12360
dne 12361
intro 12362
gen 12363
gen 12364
mp 2253 11868 12365
intro 12366
= 8 8
= 25 18
imp 2648 2197
imp 12370 89
imp 12371 89
imp 2172 12372
imp 12373 89
imp 12374 89
imp 492 12375
imp 12376 89
imp 12377 89
imp 294 12378
imp 12379 89
imp 12380 89
imp 279 12381
imp 12382 89
imp 12383 89
imp 264 12384
imp 12385 89
imp 12386 89
all 12387
imp 12388 89
imp 12389 89
all 12390
imp 12391 89
imp 12392 89
all 12393
imp 12394 89
imp 12395 89
all 12396
imp 12397 89
imp 12398 89
all 12399
imp 12400 89
imp 12401 89
all 12402
imp 12403 89
imp 12404 89
all 12405
imp 12406 89
imp 12407 89
all 12408
imp 12409 89
imp 4272 12410
imp 590 12411
imp 852 12412
imp 12369 12413
= 8 3977
imp 12415 2241
all 12416
spec 2244 8 2443
spec 12417 5 12418
spec 12414 1 12419
refl 8
law 12421
mp 12368 12420 12422
mp 586 12423 2443
mp 590 12424 2443
mp 1833 12425 2443
intro 12426
intro 12427
intro 12428
gen 12429
gen 12430
mp 2247 12367 12431
intro 12432
imp 738 2244
all 12434
all 12435
= 7 6
imp 12437 89
all 12438
imp 12439 89
= 7 183
imp 12441 89
all 12442
imp 12443 89
imp 12444 2244
spec 12435 208 2443
spec 12445 1 12446
spec 107 208 2443
mp 12440 12447 12448
gen 12449
intro 12450
all 12445
imp 12435 12452
all 12453
= 7 0
imp 12455 89
all 12456
imp 12457 89
imp 12458 2244
all 12459
ind 12435
spec 196 1 2443
= 184 0
imp 12463 89
all 12464
imp 12465 89
imp 112 201
imp 12466 12467
spec 10472 0 10473
spec 12468 1 12469
mp 12458 12470 2443
mp 112 12471 3343
mp 195 12462 12472
intro 12473
dne 12474
intro 12475
gen 12476
mp 12460 12461 12477
= 25 183
imp 12479 89
all 12480
imp 12481 89
imp 201 123
imp 12482 12483
spec 140 1 2443
spec 139 208 12485
spec 12484 5 12486
spec 117 1 2443
mp 117 12487 12488
mp 738 12489 2443
imp 2172 4617
imp 12491 89
imp 12492 89
imp 492 12493
imp 12494 89
imp 12495 89
imp 294 12496
imp 12497 89
imp 12498 89
imp 279 12499
imp 12500 89
imp 12501 89
imp 264 12502
imp 12503 89
imp 12504 89
all 12505
imp 12506 89
imp 12507 89
all 12508
imp 12509 89
imp 12510 89
all 12511
imp 12512 89
imp 12513 89
all 12514
imp 12515 89
imp 12516 89
all 12517
imp 12518 89
imp 12519 89
all 12520
imp 12521 89
imp 12522 89
all 12523
imp 12524 89
imp 12525 89
all 12526
imp 12527 89
imp 1417 4614
imp 12529 89
imp 12530 89
imp 2172 12531
imp 12532 89
imp 12533 89
imp 492 12534
imp 12535 89
imp 12536 89
imp 294 12537
imp 12538 89
imp 12539 89
imp 279 12540
imp 12541 89
imp 12542 89
imp 264 12543
imp 12544 89
imp 12545 89
all 12546
imp 12547 89
imp 12548 89
all 12549
imp 12550 89
imp 12551 89
all 12552
imp 12553 89
imp 12554 89
all 12555
imp 12556 89
imp 12557 89
all 12558
imp 12559 89
imp 12560 89
all 12561
imp 12562 89
imp 12563 89
all 12564
imp 12565 89
imp 12566 89
all 12567
imp 775 1551
imp 629 12569
all 12570
= 13 13
+ 5 17
= 8 12573
imp 12574 2241
+ 17 127
= 8 12576
imp 12577 2241
all 12578
s 12573
+ 12580 1
= 12581 142
imp 12582 89
all 12583
imp 12584 89
imp 2082 2244
spec 12586 13 2443
= 360 142
imp 12588 89
all 12589
imp 12590 89
= 12581 359
imp 12592 89
all 12593
imp 12594 89
s 12576
+ 12596 1
= 12597 340
imp 12598 89
all 12599
imp 12600 89
= 12597 5
imp 12602 89
all 12603
imp 12604 89
imp 3934 12605
imp 12601 12606
s 10078
+ 12608 1
= 12609 17
imp 12610 89
all 12611
imp 12612 89
= 12609 5
imp 12614 89
all 12615
imp 12616 89
imp 123 12617
imp 12613 12618
all 12619
s 13
spec 140 12621 2443
spec 12620 183 12622
spec 12607 127 12623
= 12621 183
= 12580 1
imp 12626 12605
spec 125 12621 2443
spec 12627 183 12628
= 12580 208
= 12573 1
spec 12040 1 12041
subst 3954 8 13 12632 12422
subst 12631 8 17 2443 12633
refl 12621
law 12635
subst 12630 13 17 12634 12636
mp 12625 12629 12637
mp 12595 12624 12638
+ 3977 1
= 12640 142
imp 12641 89
all 12642
imp 12643 89
= 360 3977
imp 12645 89
all 12646
imp 12647 89
= 341 410
imp 12649 89
all 12650
imp 12651 89
+ 410 1
= 12653 5
imp 12654 89
all 12655
imp 12656 89
imp 12657 3934
imp 12652 12658
spec 3947 18 3948
spec 12659 127 12660
+ 10527 1
= 12662 3977
imp 12663 89
all 12664
imp 12665 89
= 360 10527
imp 12667 89
all 12668
imp 12669 89
= 10511 5
imp 12671 89
all 12672
imp 12673 89
imp 12674 3934
imp 10519 12675
spec 3947 9829 3948
spec 12676 18 12677
= 183 9829
= 359 1
imp 12680 3934
spec 125 183 2443
spec 12681 9829 12682
= 1 10527
= 10527 1
+ 1 127
= 128 12686
spec 15 17 2443
spec 12687 51 12688
= 1 10538
= 10538 1
= 10546 208
add0 17
law 12693
refl 12049
law 12695
subst 12692 12048 17 12694 12696
addS 17 0
law 12698
subst 12691 12049 183 12697 12699
refl 12043
law 12701
subst 12690 12043 183 12700 12702
= 10527 208
spec 3 17 2443
refl 9829
law 12706
subst 12704 9828 17 12705 12707
subst 12685 183 12043 12703 12708
subst 12685 12043 11952 12689 12709
subst 12684 9829 11952 12710 12707
subst 12680 12043 11952 12689 12703
subst 12680 11952 9829 12711 12712
mp 12679 12683 12713
mp 12670 12678 12714
+ 12576 1
= 12716 3977
imp 12717 89
all 12718
imp 12719 89
= 12662 12576
imp 12721 89
all 12722
imp 12723 89
= 10511 10078
imp 12725 89
all 12726
imp 12727 89
+ 10078 1
= 12729 5
imp 12730 89
all 12731
imp 12732 89
imp 12733 12674
imp 12728 12734
= 9971 17
imp 12736 89
all 12737
imp 12738 89
imp 123 10523
imp 12739 12740
all 12741
spec 140 9829 2443
spec 12742 12573 12743
spec 12735 18 12744
= 128 127
imp 12746 89
all 12747
imp 12748 89
= 10511 150
imp 12750 89
all 12751
imp 12752 89
imp 989 12753
imp 852 12754
+ 142 5
= 9830 12756
imp 12757 89
all 12758
imp 12759 89
imp 123 12760
imp 719 12761
all 12762
spec 9846 5 9847
spec 12763 17 12764
spec 12755 17 12765
mp 586 12766 2443
spec 107 17 2443
mp 12749 12767 12768
mp 12724 12745 12769
= 12573 18
= 12576 1
imp 12772 12733
spec 125 12573 2443
spec 12773 18 12774
spec 12687 5 12688
refl 18
law 12777
subst 3978 18 12573 12776 12778
mp 12771 12775 12779
mp 12720 12770 12780
mp 12666 12715 12781
mp 12648 12661 12782
= 18 127
= 3977 1
imp 12785 12657
spec 125 18 2443
spec 12786 127 12787
mp 12784 12788 2443
mp 12644 12783 12789
mp 12591 12639 12790
mp 12585 12587 12791
spec 12579 1 12792
spec 12575 5 12793
refl 13
law 12795
mp 12572 12794 12796
= 5 17
spec 10913 17 10914
mp 1091 12799 2443
= 12048 25
refl 12046
law 12802
subst 12801 0 1 2443 12803
= 1 12048
subst 12805 12046 5 12052 12803
subst 2090 12046 8 12804 12806
subst 2090 8 17 2443 12807
mp 12798 12800 12808
intro 12809
mp 3338 3344 12810
mp 590 12797 12811
mp 586 12812 2443
imp 856 1551
imp 727 12814
spec 12815 1 2443
= 70 142
imp 12817 89
all 12818
imp 12819 89
= 70 12756
imp 12821 89
all 12822
imp 12823 89
imp 1565 12824
imp 12820 12825
spec 2159 1 2443
spec 2158 17 12827
spec 12826 5 12828
mp 775 12829 2443
mp 629 12830 2443
subst 1565 18 127 2443 12831
mp 856 12816 12832
mp 775 12833 2443
intro 12834
intro 12835
gen 12836
mp 12571 12813 12837
imp 2172 1358
imp 12839 89
imp 12840 89
imp 492 12841
imp 12842 89
imp 12843 89
imp 294 12844
imp 12845 89
imp 12846 89
imp 279 12847
imp 12848 89
imp 12849 89
imp 264 12850
imp 12851 89
imp 12852 89
all 12853
imp 12854 89
imp 12855 89
all 12856
imp 12857 89
imp 12858 89
all 12859
imp 12860 89
imp 12861 89
all 12862
imp 12863 89
imp 12864 89
all 12865
imp 12866 89
imp 12867 89
all 12868
imp 12869 89
imp 12870 89
all 12871
imp 12872 89
imp 12873 89
all 12874
imp 12875 89
s 6721
+ 12877 1
= 12878 494
imp 12879 89
all 12880
imp 12881 89
+ 499 6721
= 255 12883
imp 12884 89
all 12885
imp 12886 89
imp 12887 89
imp 12882 12888
imp 12889 89
imp 12890 4617
imp 12891 89
imp 12892 89
imp 492 12893
imp 12894 89
imp 12895 89
imp 294 12896
imp 12897 89
imp 12898 89
imp 279 12899
imp 12900 89
imp 12901 89
imp 264 12902
imp 12903 89
imp 12904 89
all 12905
imp 12906 89
imp 12907 89
all 12908
imp 12909 89
imp 12910 89
all 12911
imp 12912 89
imp 12913 89
all 12914
imp 12915 89
imp 12916 89
all 12917
imp 12918 89
imp 12919 89
all 12920
imp 12921 89
imp 12922 89
all 12923
imp 12924 89
spec 12874 9572 2443
s 6756
+ 12927 1
= 12928 494
imp 12929 89
all 12930
imp 12931 89
+ 499 6756
= 255 12933
imp 12934 89
all 12935
imp 12936 89
imp 12937 89
imp 12932 12938
imp 12939 89
= 1242 509
imp 12941 89
all 12942
imp 12943 89
+ 514 342
= 142 12945
imp 12946 89
all 12947
imp 12948 89
imp 12949 89
imp 12944 12950
imp 12951 89
imp 12952 1355
imp 12953 89
imp 12954 89
imp 12940 12955
imp 12956 89
imp 12957 89
imp 492 12958
imp 12959 89
imp 12960 89
imp 294 12961
imp 12962 89
imp 12963 89
imp 279 12964
imp 12965 89
imp 12966 89
imp 264 12967
imp 12968 89
imp 12969 89
all 12970
imp 12971 89
imp 12972 89
all 12973
imp 12974 89
imp 12975 89
all 12976
imp 12977 89
imp 12978 89
all 12979
imp 12980 89
imp 12981 89
all 12982
imp 12983 89
imp 12984 89
all 12985
imp 12986 89
imp 12987 89
all 12988
imp 12989 89
subst 12772 18 127 2443 12779
= 9572 2052
= 12573 5
= 17 12573
imp 12994 89
imp 12993 12995
imp 12996 89
imp 12997 89
imp 12992 12998
imp 12999 89
imp 13000 89
= 9572 9572
= 12573 12573
= 17 17
imp 13004 89
imp 13003 13005
imp 13006 89
imp 13007 89
imp 13002 13008
imp 13009 89
imp 13001 13010
= 1224 494
imp 13012 89
all 13013
imp 13014 89
+ 499 349
= 255 13016
imp 13017 89
all 13018
imp 13019 89
imp 13020 89
imp 13015 13021
imp 13022 89
imp 2184 1355
imp 13024 89
imp 13025 89
imp 13023 13026
imp 13027 89
imp 13028 89
imp 492 13029
imp 13030 89
imp 13031 89
imp 294 13032
imp 13033 89
imp 13034 89
imp 279 13035
imp 13036 89
imp 13037 89
imp 264 13038
imp 13039 89
imp 13040 89
all 13041
imp 13042 89
imp 13043 89
all 13044
imp 13045 89
imp 13046 89
all 13047
imp 13048 89
imp 13049 89
all 13050
imp 13051 89
imp 13052 89
all 13053
imp 13054 89
imp 13055 89
all 13056
imp 13057 89
imp 13058 89
all 13059
imp 13060 89
= 2249 2248
= 12576 17
= 1 12576
imp 13064 89
imp 13063 13065
imp 13066 89
imp 13067 89
imp 13062 13068
imp 13069 89
imp 13070 89
= 2249 2249
= 12576 12576
imp 13073 423
imp 13074 89
imp 13075 89
imp 13072 13076
imp 13077 89
imp 13071 13078
s 10358
+ 13080 1
= 13081 509
imp 13082 89
all 13083
imp 13084 89
+ 514 10358
= 142 13086
imp 13087 89
all 13088
imp 13089 89
imp 13090 89
imp 13085 13091
imp 13092 89
imp 13093 1430
imp 13094 89
imp 13095 89
imp 12940 13096
imp 13097 89
imp 13098 89
imp 492 13099
imp 13100 89
imp 13101 89
imp 294 13102
imp 13103 89
imp 13104 89
imp 279 13105
imp 13106 89
imp 13107 89
imp 264 13108
imp 13109 89
imp 13110 89
all 13111
imp 13112 89
imp 13113 89
all 13114
imp 13115 89
imp 13116 89
all 13117
imp 13118 89
imp 13119 89
all 13120
imp 13121 89
imp 13122 89
all 13123
imp 13124 89
imp 13125 89
all 13126
imp 13127 89
imp 13128 89
all 13129
imp 13130 89
imp 13079 13131
imp 13061 13132
= 1123 524
imp 13134 89
all 13135
imp 13136 89
+ 529 304
= 17 13138
imp 13139 89
all 13140
imp 13141 89
imp 13142 89
imp 13137 13143
imp 13144 89
imp 13145 89
imp 2648 13146
imp 13147 89
imp 13148 89
imp 1405 13149
imp 13150 89
imp 13151 89
imp 492 13152
imp 13153 89
imp 13154 89
imp 294 13155
imp 13156 89
imp 13157 89
imp 279 13158
imp 13159 89
imp 13160 89
imp 264 13161
imp 13162 89
imp 13163 89
all 13164
imp 13165 89
imp 13166 89
all 13167
imp 13168 89
imp 13169 89
all 13170
imp 13171 89
imp 13172 89
all 13173
imp 13174 89
imp 13175 89
all 13176
imp 13177 89
imp 13178 89
all 13179
imp 13180 89
imp 13181 89
all 13182
imp 13183 89
= 1765 1754
= 1 10078
imp 13186 89
imp 3976 13187
imp 13188 89
imp 13189 89
imp 13185 13190
imp 13191 89
imp 13192 89
= 1765 1765
= 5 10078
imp 4759 89
imp 13195 13196
imp 13197 89
imp 13198 89
imp 13194 13199
imp 13200 89
imp 13193 13201
s 6793
+ 13203 1
= 13204 494
imp 13205 89
all 13206
imp 13207 89
+ 499 6793
= 255 13209
imp 13210 89
all 13211
imp 13212 89
imp 13213 89
imp 13208 13214
imp 13215 89
imp 13216 1433
imp 13217 89
imp 13218 89
imp 492 13219
imp 13220 89
imp 13221 89
imp 294 13222
imp 13223 89
imp 13224 89
imp 279 13225
imp 13226 89
imp 13227 89
imp 264 13228
imp 13229 89
imp 13230 89
all 13231
imp 13232 89
imp 13233 89
all 13234
imp 13235 89
imp 13236 89
all 13237
imp 13238 89
imp 13239 89
all 13240
imp 13241 89
imp 13242 89
all 13243
imp 13244 89
imp 13245 89
all 13246
imp 13247 89
imp 13248 89
all 13249
imp 13250 89
imp 13202 13251
imp 13184 13252
all 13253
= 1318 524
imp 13255 89
all 13256
imp 13257 89
+ 529 311
= 17 13259
imp 13260 89
all 13261
imp 13262 89
imp 13263 89
imp 13258 13264
imp 13265 89
imp 13266 89
imp 1342 13267
imp 13268 89
imp 13269 89
imp 2493 13270
imp 13271 89
imp 13272 89
imp 492 13273
imp 13274 89
imp 13275 89
imp 294 13276
imp 13277 89
imp 13278 89
imp 279 13279
imp 13280 89
imp 13281 89
imp 264 13282
imp 13283 89
imp 13284 89
all 13285
imp 13286 89
imp 13287 89
all 13288
imp 13289 89
imp 13290 89
all 13291
imp 13292 89
imp 13293 89
all 13294
imp 13295 89
imp 13296 89
all 13297
imp 13298 89
imp 13299 89
all 13300
imp 13301 89
imp 13302 89
all 13303
imp 13304 89
= 17 3951
= 1 10042
imp 13307 89
imp 409 13308
imp 13309 89
imp 13310 89
imp 13306 13311
imp 13312 89
imp 13313 89
= 17 3962
= 5 10042
imp 9356 89
imp 13316 13317
imp 13318 89
imp 13319 89
imp 13315 13320
imp 13321 89
imp 13314 13322
imp 13323 1468
imp 13305 13324
all 13325
all 13326
= 1318 509
imp 13328 89
all 13329
imp 13330 89
+ 514 311
= 142 13332
imp 13333 89
all 13334
imp 13335 89
imp 13336 89
imp 13331 13337
imp 13338 89
imp 13339 1355
imp 13340 89
imp 13341 89
imp 2636 13342
imp 13343 89
imp 13344 89
imp 492 13345
imp 13346 89
imp 13347 89
imp 294 13348
imp 13349 89
imp 13350 89
imp 279 13351
imp 13352 89
imp 13353 89
imp 264 13354
imp 13355 89
imp 13356 89
all 13357
imp 13358 89
imp 13359 89
all 13360
imp 13361 89
imp 13362 89
all 13363
imp 13364 89
imp 13365 89
all 13366
imp 13367 89
imp 13368 89
all 13369
imp 13370 89
imp 13371 89
all 13372
imp 13373 89
imp 13374 89
all 13375
imp 13376 89
= 17 3974
imp 13378 4015
imp 13379 89
imp 13380 89
= 17 3986
imp 13382 4024
imp 13383 89
imp 13381 13384
imp 13385 1468
imp 13377 13386
all 13387
all 13388
all 13389
spec 1475 1 2443
spec 1474 5 13391
spec 13390 17 13392
spec 13327 9572 13393
spec 13254 12573 13394
spec 13133 17 13395
mp 12566 13396 2443
refl 9572
law 13398
mp 13002 2443 13399
refl 12573
law 13401
mp 13003 2443 13402
mp 13004 13403 4747
intro 13404
mp 13007 13400 13405
intro 13406
intro 13407
mp 13011 13397 13408
subst 12990 12573 127 12991 13409
mp 12925 12926 13410
intro 13411
mp 12876 2443 13412
intro 13413
gen 13414
mp 12568 12838 13415
intro 13416
dne 13417
mp 12528 2443 13418
intro 13419
gen 13420
mp 218 12490 13421
intro 13422
dne 13423
intro 13424
spec 225 1 2443
spec 224 5 13426
imp 9911 89
imp 13428 625
spec 2142 5 2443
spec 13429 1 13430
mp 2140 13431 2443
mp 219 13427 13432
subst 2042 1 5 2443 10132
mp 119 2443 13434
intro 13435
mp 3965 13433 13436
mp 738 13425 13437
mp 2238 2443 13438
intro 13439
= 128 359
imp 13441 89
all 13442
imp 13443 89
imp 9911 136
imp 13444 13445
= 143 17
imp 13447 89
all 13448
imp 13449 89
imp 123 989
imp 13450 13451
all 13452
spec 140 5 2443
spec 13453 6 13454
spec 13446 1 13455
spec 117 5 2443
mp 12482 13456 13457
mp 201 13458 2443
= 25 25
= 128 150
imp 727 1831
all 13462
imp 1342 2197
imp 13464 89
imp 13465 89
imp 2172 13466
imp 13467 89
imp 13468 89
imp 492 13469
imp 13470 89
imp 13471 89
imp 294 13472
imp 13473 89
imp 13474 89
imp 279 13475
imp 13476 89
imp 13477 89
imp 264 13478
imp 13479 89
imp 13480 89
all 13481
imp 13482 89
imp 13483 89
all 13484
imp 13485 89
imp 13486 89
all 13487
imp 13488 89
imp 13489 89
all 13490
imp 13491 89
imp 13492 89
all 13493
imp 13494 89
imp 13495 89
all 13496
imp 13497 89
imp 13498 89
all 13499
imp 13500 89
imp 13501 89
all 13502
imp 13503 89
imp 13463 13504
imp 590 13505
imp 719 13506
imp 13461 13507
= 8 148
imp 13509 2241
all 13510
s 150
+ 13512 1
= 13513 142
imp 13514 89
all 13515
imp 13516 89
spec 12586 25 2443
= 184 142
imp 13519 89
all 13520
imp 13521 89
= 13513 183
imp 13523 89
all 13524
imp 13525 89
= 2145 359
imp 13527 89
all 13528
imp 13529 89
= 2145 5
imp 13531 89
all 13532
imp 13533 89
imp 9911 13534
imp 13530 13535
s 4010
+ 13537 1
= 13538 17
imp 13539 89
all 13540
imp 13541 89
= 13538 5
imp 13543 89
all 13544
imp 13545 89
imp 123 13546
imp 13542 13547
all 13548
s 25
spec 140 13550 2443
spec 13549 6 13551
spec 13536 127 13552
= 13550 6
= 13512 1
imp 13555 13534
spec 125 13550 2443
spec 13556 6 13557
= 13512 208
refl 13550
law 13560
subst 13559 25 5 2443 13561
mp 13554 13558 13562
mp 13526 13553 13563
= 184 3977
imp 13565 89
all 13566
imp 13567 89
= 360 410
imp 13569 89
all 13570
imp 13571 89
imp 12657 9911
imp 13572 13573
spec 9920 18 9921
spec 13574 127 13575
= 9830 3977
imp 13577 89
all 13578
imp 13579 89
= 184 9829
imp 13581 89
all 13582
imp 13583 89
= 12662 5
imp 13585 89
all 13586
imp 13587 89
imp 13588 9911
imp 12670 13589
+ 0 5
s 13591
spec 9920 13592 9921
spec 13590 18 13593
= 6 13592
spec 9926 13592 9927
= 1 9829
= 9829 1
= 9829 208
spec 3 5 2443
refl 13592
law 13601
subst 13599 13591 5 13600 13602
subst 13598 6 12039 12061 13603
subst 13598 12039 11193 12042 13604
subst 13597 13592 11193 13605 13602
subst 9925 11193 13592 13606 12062
mp 13595 13596 13607
mp 13584 13594 13608
= 12640 3977
imp 13610 89
all 13611
imp 13612 89
= 12662 410
imp 13614 89
all 13615
imp 13616 89
imp 12657 13588
imp 13617 13618
= 10511 17
imp 13620 89
all 13621
imp 13622 89
imp 123 12674
imp 13623 13624
all 13625
spec 140 13592 2443
spec 13626 18 13627
spec 13619 18 13628
= 25 17
imp 13630 89
all 13631
imp 13632 89
= 12662 12756
imp 13634 89
all 13635
imp 13636 89
imp 136 13637
imp 719 13638
= 9830 834
imp 13640 89
all 13641
imp 13642 89
imp 123 13643
imp 1823 13644
all 13645
spec 9846 17 9847
spec 13646 5 13647
spec 13639 5 13648
mp 852 13649 2443
spec 107 5 2443
mp 13633 13650 13651
mp 13580 13629 13652
= 18 18
spec 12786 18 12787
mp 13654 13655 12778
mp 13613 13653 13656
mp 13580 13609 13657
mp 13568 13576 13658
mp 12644 13659 12789
mp 13522 13564 13660
mp 13517 13518 13661
spec 13511 17 13662
spec 13508 1 13663
refl 25
law 13665
mp 13460 13664 13666
mp 852 13667 2443
imp 3934 1769
spec 204 17 2443
spec 13669 5 13670
mp 10469 13671 2443
= 10545 128
refl 12048
law 13674
subst 13673 0 1 2443 13675
= 1 10545
subst 13677 12048 17 12694 13675
subst 1768 12048 25 13676 13678
subst 1768 25 5 2443 13679
mp 37 13672 13680
intro 13681
mp 3338 3344 13682
mp 590 13668 13683
mp 856 12816 2443
= 70 248
imp 13686 89
all 13687
imp 13688 89
= 70 834
imp 13690 89
all 13691
imp 13692 89
imp 1565 13693
imp 13689 13694
spec 2158 127 12827
spec 13695 5 13696
mp 856 13697 2443
mp 629 13698 2443
subst 1565 150 17 2443 13699
mp 775 13685 13700
intro 13701
intro 13702
gen 13703
mp 4272 13684 13704
s 6709
+ 13706 1
= 13707 494
imp 13708 89
all 13709
imp 13710 89
+ 499 6709
= 255 13712
imp 13713 89
all 13714
imp 13715 89
imp 13716 89
imp 13711 13717
imp 13718 89
imp 13719 4617
imp 13720 89
imp 13721 89
imp 492 13722
imp 13723 89
imp 13724 89
imp 294 13725
imp 13726 89
imp 13727 89
imp 279 13728
imp 13729 89
imp 13730 89
imp 264 13731
imp 13732 89
imp 13733 89
all 13734
imp 13735 89
imp 13736 89
all 13737
imp 13738 89
imp 13739 89
all 13740
imp 13741 89
imp 13742 89
all 13743
imp 13744 89
imp 13745 89
all 13746
imp 13747 89
imp 13748 89
all 13749
imp 13750 89
imp 13751 89
all 13752
imp 13753 89
spec 12874 2052 2443
s 6744
+ 13756 1
= 13757 494
imp 13758 89
all 13759
imp 13760 89
+ 499 6744
= 255 13762
imp 13763 89
all 13764
imp 13765 89
imp 13766 89
imp 13761 13767
imp 13768 89
imp 1342 1430
imp 13770 89
imp 13771 89
imp 13769 13772
imp 13773 89
imp 13774 89
imp 492 13775
imp 13776 89
imp 13777 89
imp 294 13778
imp 13779 89
imp 13780 89
imp 279 13781
imp 13782 89
imp 13783 89
imp 264 13784
imp 13785 89
imp 13786 89
all 13787
imp 13788 89
imp 13789 89
all 13790
imp 13791 89
imp 13792 89
all 13793
imp 13794 89
imp 13795 89
all 13796
imp 13797 89
imp 13798 89
all 13799
imp 13800 89
imp 13801 89
all 13802
imp 13803 89
imp 13804 89
all 13805
imp 13806 89
= 2052 2052
= 127 127
= 150 150
imp 13810 89
imp 13809 13811
imp 13812 89
imp 13813 89
imp 13808 13814
imp 13815 89
imp 13816 89
= 2052 9572
= 127 150
= 150 5
imp 13820 89
imp 13819 13821
imp 13822 89
imp 13823 89
imp 13818 13824
imp 13825 89
imp 13817 13826
imp 1342 4614
imp 13828 89
imp 13829 89
imp 13023 13830
imp 13831 89
imp 13832 89
imp 492 13833
imp 13834 89
imp 13835 89
imp 294 13836
imp 13837 89
imp 13838 89
imp 279 13839
imp 13840 89
imp 13841 89
imp 264 13842
imp 13843 89
imp 13844 89
all 13845
imp 13846 89
imp 13847 89
all 13848
imp 13849 89
imp 13850 89
all 13851
imp 13852 89
imp 13853 89
all 13854
imp 13855 89
imp 13856 89
all 13857
imp 13858 89
imp 13859 89
all 13860
imp 13861 89
imp 13862 89
all 13863
imp 13864 89
= 2248 2248
= 142 142
= 1 148
imp 13868 89
imp 13867 13869
imp 13870 89
imp 13871 89
imp 13866 13872
imp 13873 89
imp 13874 89
= 2248 2249
= 142 148
imp 13877 3989
imp 13878 89
imp 13879 89
imp 13876 13880
imp 13881 89
imp 13875 13882
imp 13883 13807
imp 13865 13884
imp 1405 13342
imp 13886 89
imp 13887 89
imp 492 13888
imp 13889 89
imp 13890 89
imp 294 13891
imp 13892 89
imp 13893 89
imp 279 13894
imp 13895 89
imp 13896 89
imp 264 13897
imp 13898 89
imp 13899 89
all 13900
imp 13901 89
imp 13902 89
all 13903
imp 13904 89
imp 13905 89
all 13906
imp 13907 89
imp 13908 89
all 13909
imp 13910 89
imp 13911 89
all 13912
imp 13913 89
imp 13914 89
all 13915
imp 13916 89
imp 13917 89
all 13918
imp 13919 89
= 1754 1754
imp 13921 4015
imp 13922 89
imp 13923 89
= 1754 1765
imp 13925 4024
imp 13926 89
imp 13924 13927
s 6781
+ 13929 1
= 13930 494
imp 13931 89
all 13932
imp 13933 89
+ 499 6781
= 255 13935
imp 13936 89
all 13937
imp 13938 89
imp 13939 89
imp 13934 13940
imp 13941 89
imp 13942 1433
imp 13943 89
imp 13944 89
imp 492 13945
imp 13946 89
imp 13947 89
imp 294 13948
imp 13949 89
imp 13950 89
imp 279 13951
imp 13952 89
imp 13953 89
imp 264 13954
imp 13955 89
imp 13956 89
all 13957
imp 13958 89
imp 13959 89
all 13960
imp 13961 89
imp 13962 89
all 13963
imp 13964 89
imp 13965 89
all 13966
imp 13967 89
imp 13968 89
all 13969
imp 13970 89
imp 13971 89
all 13972
imp 13973 89
imp 13974 89
all 13975
imp 13976 89
imp 13928 13977
imp 13920 13978
all 13979
= 2543 509
imp 13981 89
all 13982
imp 13983 89
+ 514 480
= 142 13985
imp 13986 89
all 13987
imp 13988 89
imp 13989 89
imp 13984 13990
imp 13991 89
imp 13992 13146
imp 13993 89
imp 13994 89
imp 2493 13995
imp 13996 89
imp 13997 89
imp 492 13998
imp 13999 89
imp 14000 89
imp 294 14001
imp 14002 89
imp 14003 89
imp 279 14004
imp 14005 89
imp 14006 89
imp 264 14007
imp 14008 89
imp 14009 89
all 14010
imp 14011 89
imp 14012 89
all 14013
imp 14014 89
imp 14015 89
all 14016
imp 14017 89
imp 14018 89
all 14019
imp 14020 89
imp 14021 89
all 14022
imp 14023 89
imp 14024 89
all 14025
imp 14026 89
imp 14027 89
all 14028
imp 14029 89
= 5 255
+ 255 142
= 1 14032
imp 14033 89
imp 14031 14034
imp 14035 89
imp 14036 89
imp 13306 14037
imp 14038 89
imp 14039 89
= 5 14032
imp 14041 13196
imp 14042 89
imp 14043 89
imp 13315 14044
imp 14045 89
imp 14040 14046
imp 14047 1468
imp 14030 14048
all 14049
all 14050
= 2714 509
imp 14052 89
all 14053
imp 14054 89
+ 514 2529
= 142 14056
imp 14057 89
all 14058
imp 14059 89
imp 14060 89
imp 14055 14061
imp 14062 89
imp 14063 1355
imp 14064 89
imp 14065 89
imp 2636 14066
imp 14067 89
imp 14068 89
imp 492 14069
imp 14070 89
imp 14071 89
imp 294 14072
imp 14073 89
imp 14074 89
imp 279 14075
imp 14076 89
imp 14077 89
imp 264 14078
imp 14079 89
imp 14080 89
all 14081
imp 14082 89
imp 14083 89
all 14084
imp 14085 89
imp 14086 89
all 14087
imp 14088 89
imp 14089 89
all 14090
imp 14091 89
imp 14092 89
all 14093
imp 14094 89
imp 14095 89
all 14096
imp 14097 89
imp 14098 89
all 14099
imp 14100 89
= 5 295
+ 295 127
= 1 14103
imp 14104 89
imp 14102 14105
imp 14106 89
imp 14107 89
imp 13378 14108
imp 14109 89
imp 14110 89
= 5 14103
imp 14112 423
imp 14113 89
imp 14114 89
imp 13382 14115
imp 14116 89
imp 14111 14117
imp 14118 1468
imp 14101 14119
all 14120
all 14121
all 14122
spec 1474 127 13391
spec 14123 5 14124
spec 14051 2052 14125
spec 13980 127 14126
spec 13885 150 14127
mp 12407 14128 2443
mp 13808 2443 12317
mp 13809 2443 4761
refl 150
law 14132
mp 13810 14131 14133
intro 14134
mp 13813 14130 14135
intro 14136
mp 13816 2443 14137
intro 14138
dne 14139
intro 14140
mp 13827 14129 14141
subst 13807 150 17 2443 14142
mp 13754 13755 14143
intro 14144
mp 12876 2443 14145
intro 14146
gen 14147
mp 12409 13705 14148
intro 14149
dne 14150
mp 12528 2443 14151
intro 14152
gen 14153
mp 122 13459 14154
intro 14155
dne 14156
mp 2238 2443 14157
intro 14158
mp 2140 13440 14159
intro 14160
dne 14161
mp 2238 2443 14162
intro 14163
imp 507 1433
imp 14165 89
imp 14166 89
imp 492 14167
imp 14168 89
imp 14169 89
imp 294 14170
imp 14171 89
imp 14172 89
imp 279 14173
imp 14174 89
imp 14175 89
imp 264 14176
imp 14177 89
imp 14178 89
all 14179
imp 14180 89
imp 14181 89
all 14182
imp 14183 89
imp 14184 89
all 14185
imp 14186 89
imp 14187 89
all 14188
imp 14189 89
imp 14190 89
all 14191
imp 14192 89
imp 14193 89
all 14194
imp 14195 89
imp 14196 89
all 14197
imp 14198 89
spec 2236 51 2443
imp 12952 2197
imp 14201 89
imp 14202 89
imp 507 14203
imp 14204 89
imp 14205 89
imp 492 14206
imp 14207 89
imp 14208 89
imp 294 14209
imp 14210 89
imp 14211 89
imp 279 14212
imp 14213 89
imp 14214 89
imp 264 14215
imp 14216 89
imp 14217 89
all 14218
imp 14219 89
imp 14220 89
all 14221
imp 14222 89
imp 14223 89
all 14224
imp 14225 89
imp 14226 89
all 14227
imp 14228 89
imp 14229 89
all 14230
imp 14231 89
imp 14232 89
all 14233
imp 14234 89
imp 14235 89
all 14236
imp 14237 89
imp 522 1430
imp 14239 89
imp 14240 89
imp 507 14241
imp 14242 89
imp 14243 89
imp 492 14244
imp 14245 89
imp 14246 89
imp 294 14247
imp 14248 89
imp 14249 89
imp 279 14250
imp 14251 89
imp 14252 89
imp 264 14253
imp 14254 89
imp 14255 89
all 14256
imp 14257 89
imp 14258 89
all 14259
imp 14260 89
imp 14261 89
all 14262
imp 14263 89
imp 14264 89
all 14265
imp 14266 89
imp 14267 89
all 14268
imp 14269 89
imp 14270 89
all 14271
imp 14272 89
imp 14273 89
all 14274
imp 14275 89
subst 2042 1 51 2443 10132
subst 14276 51 1 14277 2443
subst 14238 51 5 4753 14278
mp 14199 14200 14279
intro 14280
intro 14281
subst 119 5 51 2443 10898
mp 1551 14282 14283
intro 14284
= 70 17
imp 14286 89
all 14287
imp 14288 89
spec 1832 5 2443
spec 92 5 2443
mp 14289 14290 14291
* 5 51
= 14293 1
spec 1563 51 2443
* 17 51
= 14296 1
spec 53 5 2443
subst 14297 5 1 2443 14298
mp 14294 14295 14299
intro 14300
mp 1565 14292 14301
mp 1550 14285 14302
mp 2238 2443 14303
intro 14304
mp 202 14164 14305
intro 14306
dne 14307
intro 14308
intro 14309
intro 14310
intro 14311
gen 14312
gen 14313
intro 14314
imp 1976 2244
spec 14316 1 2443
imp 136 201
imp 1091 14318
spec 10472 5 10473
spec 14319 17 14320
mp 738 14321 2443
= 360 6
imp 14323 89
all 14324
imp 14325 89
imp 14326 136
spec 613 5 2443
spec 14327 17 14328
mp 940 14329 2443
mp 734 14322 14330
mp 782 14317 14331
intro 14332
gen 14333
mp 12435 14315 14334
intro 14335
gen 14336
intro 14337
gen 14338
mp 12454 12478 14339
mp 12436 12451 14340
mp 2245 12433 14341
intro 14342
* 142 1
= 14344 3977
imp 14345 89
all 14346
imp 14347 89
= 14344 17
imp 14349 89
all 14350
* 248 1
= 14352 410
imp 14353 89
all 14354
imp 14355 89
* 142 8
= 14357 3977
spec 14354 8 2443
* 248 18
= 14360 1
+ 2083 14344
* 248 17
* 248 5
+ 14363 14364
= 14365 1
+ 127 14344
+ 142 14364
= 14368 143
refl 14367
law 14370
subst 14369 14344 17 2443 14371
+ 1 14364
= 14365 14373
refl 14362
law 14375
subst 14374 2083 127 2443 14376
subst 14366 14367 3977 14372 14377
* 248 25
+ 14363 14352
= 14379 14380
* 255 8
* 255 5
* 255 1
+ 14383 14384
= 14382 14385
all 14386
spec 74 142 2443
spec 14387 5 14388
spec 14381 1 14389
subst 14361 14362 3977 14378 14390
mp 14358 14359 14391
intro 14392
mp 14356 2443 14393
intro 14394
gen 14395
mp 14351 2443 14396
intro 14397
dne 14398
mp 14348 2443 14399
intro 14400
gen 14401
mp 602 2443 14402
intro 14403
dne 14404
intro 14405
intro 14406
gen 14407
gen 14408
gen 14409
mp 2160 14343 14410
intro 14411
+ 340 17
+ 14413 1
= 14414 150
imp 14415 89
all 14416
imp 14417 89
= 2145 14413
imp 14419 89
all 14420
imp 14421 89
+ 321 127
= 13538 14423
imp 14424 89
all 14425
imp 14426 89
+ 14423 1
= 14428 5
imp 14429 89
all 14430
imp 14431 89
imp 14432 13546
imp 14427 14433
s 14032
+ 14435 1
= 14436 17
imp 14437 89
all 14438
imp 14439 89
= 14436 5
imp 14441 89
all 14442
imp 14443 89
imp 123 14444
imp 14440 14445
all 14446
+ 359 5
spec 140 13512 2443
spec 14447 14448 14449
spec 14434 25 14450
= 13512 14448
= 2144 1
imp 14453 13546
spec 125 13512 2443
spec 14454 14448 14455
= 1 14413
s 143
= 341 14458
spec 11 127 2443
spec 14459 5 14460
refl 14448
law 14462
subst 14457 14448 13512 14461 14463
mp 14452 14456 14464
mp 14422 14451 14465
= 322 142
imp 14467 89
all 14468
imp 14469 89
= 14428 12756
imp 14471 89
all 14472
imp 14473 89
imp 136 14474
imp 14470 14475
= 303 248
imp 14477 89
all 14478
imp 14479 89
+ 302 17
+ 14481 1
= 14482 834
imp 14483 89
all 14484
imp 14485 89
imp 123 14486
imp 14480 14487
all 14488
+ 296 17
+ 14490 1
= 14491 150
imp 14492 89
all 14493
imp 14494 89
imp 123 14495
imp 4031 14496
all 14497
all 14498
spec 159 359 2443
spec 14499 17 14500
spec 14489 5 14501
spec 14476 1 14502
mp 2118 14503 2443
mp 123 14504 2443
mp 14418 14466 14505
intro 14506
intro 14507
gen 14508
gen 14509
gen 14510
gen 14511
mp 2155 14412 14512
intro 14513
mp 201 2443 12233
intro 14515
dne 14516
intro 14517
gen 14518
gen 14519
mp 2143 14514 14520
intro 14521
imp 738 2138
all 14523
all 14524
imp 12444 2138
spec 14524 208 2443
spec 14526 1 14527
mp 12440 14528 12448
gen 14529
intro 14530
all 14526
imp 14524 14532
all 14533
imp 12458 2138
all 14535
ind 14524
mp 14536 14537 12477
= 247 5
imp 14539 89
all 14540
imp 14541 89
imp 2041 206
= 12169 17
imp 14544 89
imp 2051 14545
imp 14546 89
imp 14547 89
all 14548
imp 14549 89
imp 2047 14550
imp 14551 89
imp 14543 14552
imp 14553 89
imp 14554 89
all 14555
spec 2002 1 2443
spec 2001 246 14557
imp 2493 1433
imp 14559 89
imp 14560 89
imp 492 14561
imp 14562 89
imp 14563 89
imp 294 14564
imp 14565 89
imp 14566 89
imp 279 14567
imp 14568 89
imp 14569 89
imp 264 14570
imp 14571 89
imp 14572 89
all 14573
imp 14574 89
imp 14575 89
all 14576
imp 14577 89
imp 14578 89
all 14579
imp 14580 89
imp 14581 89
all 14582
imp 14583 89
imp 14584 89
all 14585
imp 14586 89
imp 14587 89
all 14588
imp 14589 89
imp 14590 89
all 14591
imp 14592 89
imp 14593 89
all 14594
imp 14595 89
imp 14596 89
all 14597
imp 14598 89
imp 2041 2022
= 2053 127
imp 14601 89
all 14602
imp 14603 89
imp 14604 89
imp 2051 14605
imp 14606 89
imp 2047 14607
imp 14608 89
imp 14600 14609
imp 14610 89
imp 14611 89
all 14612
imp 1971 422
= 2024 142
imp 14615 89
all 14616
imp 14617 89
imp 14618 89
imp 738 14619
imp 14620 89
imp 586 14621
imp 14622 89
imp 14614 14623
imp 14624 89
imp 14625 89
all 14626
imp 14627 89
spec 2039 5 2443
spec 14628 246 14629
imp 7917 89
all 14631
imp 14632 89
imp 14633 89
all 14634
imp 14635 89
= 17 2249
imp 1976 2138
spec 14638 5 2443
subst 422 17 2249 2443 4747
= 12182 1765
imp 14641 89
all 14642
imp 14643 89
= 184 1754
imp 14645 89
all 14646
imp 14647 89
= 360 3951
imp 14649 89
all 14650
imp 14651 89
imp 12270 9911
imp 14652 14653
spec 9920 2248 9921
spec 14654 2249 14655
= 11088 1754
imp 14657 89
all 14658
imp 14659 89
= 184 11087
imp 14661 89
all 14662
imp 14663 89
= 360 266
imp 14665 89
all 14666
imp 14667 89
+ 266 1
= 14669 5
imp 14670 89
all 14671
imp 14672 89
imp 14673 9911
imp 14668 14674
spec 9920 281 9921
spec 14675 2248 14676
= 6 281
spec 9926 281 9927
= 1 11087
= 11087 1
= 11087 208
refl 281
law 14683
subst 14682 280 5 12002 14684
subst 14681 6 12039 12061 14685
subst 14681 12039 11193 12042 14686
subst 14680 281 11193 14687 14684
subst 9925 11193 281 14688 12062
mp 14678 14679 14689
mp 14664 14677 14690
= 14669 3951
imp 14692 89
all 14693
imp 14694 89
imp 12270 14673
imp 14695 14696
* 51 142
s 14698
+ 14699 1
= 14700 17
imp 14701 89
all 14702
imp 14703 89
= 14700 5
imp 14705 89
all 14706
imp 14707 89
imp 123 14708
imp 14704 14709
all 14710
spec 140 281 2443
spec 14711 2248 14712
spec 14697 2248 14713
= 14669 2248
imp 14715 89
all 14716
imp 14717 89
imp 136 14718
imp 852 14719
imp 11074 14720
spec 11096 5 11111
spec 14721 5 14722
mp 11074 14723 11114
mp 586 14724 2443
mp 13633 14725 13651
mp 14660 14714 14726
imp 12131 12270
spec 125 2248 2443
spec 14728 2248 14729
mp 13866 14730 12154
mp 12259 14727 14731
mp 14660 14691 14732
mp 14648 14656 14733
spec 117 2248 2443
subst 12270 12290 2249 12345 14735
mp 14644 14734 14736
subst 9911 2249 17 14640 14737
mp 1091 14639 14738
mp 586 14739 2443
imp 2830 89
all 14741
imp 14742 89
imp 14743 89
all 14744
imp 14745 89
= 2543 494
imp 14747 89
all 14748
imp 14749 89
+ 499 480
= 255 14751
imp 14752 89
all 14753
imp 14754 89
imp 14755 89
imp 14750 14756
imp 14757 89
imp 14758 1433
imp 14759 89
imp 14760 89
imp 492 14761
imp 14762 89
imp 14763 89
imp 294 14764
imp 14765 89
imp 14766 89
imp 279 14767
imp 14768 89
imp 14769 89
imp 264 14770
imp 14771 89
imp 14772 89
all 14773
imp 14774 89
imp 14775 89
all 14776
imp 14777 89
imp 14778 89
all 14779
imp 14780 89
imp 14781 89
all 14782
imp 14783 89
imp 14784 89
all 14785
imp 14786 89
imp 14787 89
all 14788
imp 14789 89
imp 14790 89
all 14791
imp 14792 89
imp 14793 89
all 14794
imp 14795 89
imp 14796 89
all 14797
imp 14798 89
s 2260
+ 14800 1
= 14801 509
imp 14802 89
all 14803
imp 14804 89
+ 514 2260
= 142 14806
imp 14807 89
all 14808
imp 14809 89
imp 14810 89
imp 14805 14811
imp 14812 89
imp 14813 1430
imp 14814 89
imp 14815 89
imp 1330 14816
imp 14817 89
imp 14818 89
imp 492 14819
imp 14820 89
imp 14821 89
imp 294 14822
imp 14823 89
imp 14824 89
imp 279 14825
imp 14826 89
imp 14827 89
imp 264 14828
imp 14829 89
imp 14830 89
all 14831
imp 14832 89
imp 14833 89
all 14834
imp 14835 89
imp 14836 89
all 14837
imp 14838 89
imp 14839 89
all 14840
imp 14841 89
imp 14842 89
all 14843
imp 14844 89
imp 14845 89
all 14846
imp 14847 89
imp 14848 89
all 14849
imp 14850 89
imp 14851 89
all 14852
imp 14853 89
spec 14797 8 2443
s 6784
+ 14856 1
= 14857 509
imp 14858 89
all 14859
imp 14860 89
+ 514 6784
= 142 14862
imp 14863 89
all 14864
imp 14865 89
imp 14866 89
imp 14861 14867
imp 14868 89
imp 14869 1430
imp 14870 89
imp 14871 89
imp 2636 14872
imp 14873 89
imp 14874 89
imp 492 14875
imp 14876 89
imp 14877 89
imp 294 14878
imp 14879 89
imp 14880 89
imp 279 14881
imp 14882 89
imp 14883 89
imp 264 14884
imp 14885 89
imp 14886 89
all 14887
imp 14888 89
imp 14889 89
all 14890
imp 14891 89
imp 14892 89
all 14893
imp 14894 89
imp 14895 89
all 14896
imp 14897 89
imp 14898 89
all 14899
imp 14900 89
imp 14901 89
all 14902
imp 14903 89
imp 14904 89
all 14905
imp 14906 89
spec 14852 1 2443
imp 14813 2197
imp 14909 89
imp 14910 89
imp 2172 14911
imp 14912 89
imp 14913 89
imp 492 14914
imp 14915 89
imp 14916 89
imp 294 14917
imp 14918 89
imp 14919 89
imp 279 14920
imp 14921 89
imp 14922 89
imp 264 14923
imp 14924 89
imp 14925 89
all 14926
imp 14927 89
imp 14928 89
all 14929
imp 14930 89
imp 14931 89
all 14932
imp 14933 89
imp 14934 89
all 14935
imp 14936 89
imp 14937 89
all 14938
imp 14939 89
imp 14940 89
all 14941
imp 14942 89
imp 14943 89
all 14944
imp 14945 89
subst 9356 142 3962 2443 9358
= 3962 3951
= 1 8
imp 14949 89
imp 104 14950
imp 14951 89
imp 14952 89
imp 14948 14953
imp 14954 89
imp 14955 89
= 3962 3962
= 1 1
imp 14958 89
imp 12368 14959
imp 14960 89
imp 14961 89
imp 14957 14962
imp 14963 89
imp 14956 14964
imp 2636 2200
imp 14966 89
imp 14967 89
imp 492 14968
imp 14969 89
imp 14970 89
imp 294 14971
imp 14972 89
imp 14973 89
imp 279 14974
imp 14975 89
imp 14976 89
imp 264 14977
imp 14978 89
imp 14979 89
all 14980
imp 14981 89
imp 14982 89
all 14983
imp 14984 89
imp 14985 89
all 14986
imp 14987 89
imp 14988 89
all 14989
imp 14990 89
imp 14991 89
all 14992
imp 14993 89
imp 14994 89
all 14995
imp 14996 89
imp 14997 89
all 14998
imp 14999 89
= 3986 3974
= 18 17
imp 15002 3955
imp 15003 89
imp 15004 89
imp 15001 15005
imp 15006 89
imp 15007 89
= 3986 3986
imp 13654 3965
imp 15010 89
imp 15011 89
imp 15009 15012
imp 15013 89
imp 15008 15014
s 6867
+ 15016 1
= 15017 494
imp 15018 89
all 15019
imp 15020 89
+ 499 6867
= 255 15022
imp 15023 89
all 15024
imp 15025 89
imp 15026 89
imp 15021 15027
imp 15028 89
imp 15029 14816
imp 15030 89
imp 15031 89
imp 492 15032
imp 15033 89
imp 15034 89
imp 294 15035
imp 15036 89
imp 15037 89
imp 279 15038
imp 15039 89
imp 15040 89
imp 264 15041
imp 15042 89
imp 15043 89
all 15044
imp 15045 89
imp 15046 89
all 15047
imp 15048 89
imp 15049 89
all 15050
imp 15051 89
imp 15052 89
all 15053
imp 15054 89
imp 15055 89
all 15056
imp 15057 89
imp 15058 89
all 15059
imp 15060 89
imp 15061 89
all 15062
imp 15063 89
imp 15015 15064
imp 15000 15065
imp 1330 4617
imp 15067 89
imp 15068 89
imp 492 15069
imp 15070 89
imp 15071 89
imp 294 15072
imp 15073 89
imp 15074 89
imp 279 15075
imp 15076 89
imp 15077 89
imp 264 15078
imp 15079 89
imp 15080 89
all 15081
imp 15082 89
imp 15083 89
all 15084
imp 15085 89
imp 15086 89
all 15087
imp 15088 89
imp 15089 89
all 15090
imp 15091 89
imp 15092 89
all 15093
imp 15094 89
imp 15095 89
all 15096
imp 15097 89
imp 15098 89
all 15099
imp 15100 89
= 419 407
imp 15102 3982
imp 15103 89
imp 15104 89
= 419 419
imp 15106 3992
imp 15107 89
imp 15105 15108
s 6907
+ 15110 1
= 15111 494
imp 15112 89
all 15113
imp 15114 89
+ 499 6907
= 255 15116
imp 15117 89
all 15118
imp 15119 89
imp 15120 89
imp 15115 15121
imp 15122 89
imp 15123 1433
imp 15124 89
imp 15125 89
imp 492 15126
imp 15127 89
imp 15128 89
imp 294 15129
imp 15130 89
imp 15131 89
imp 279 15132
imp 15133 89
imp 15134 89
imp 264 15135
imp 15136 89
imp 15137 89
all 15138
imp 15139 89
imp 15140 89
all 15141
imp 15142 89
imp 15143 89
all 15144
imp 15145 89
imp 15146 89
all 15147
imp 15148 89
imp 15149 89
all 15150
imp 15151 89
imp 15152 89
all 15153
imp 15154 89
imp 15155 89
all 15156
imp 15157 89
imp 15109 15158
imp 15101 15159
all 15160
imp 14758 1358
imp 15162 89
imp 15163 89
imp 492 15164
imp 15165 89
imp 15166 89
imp 294 15167
imp 15168 89
imp 15169 89
imp 279 15170
imp 15171 89
imp 15172 89
imp 264 15173
imp 15174 89
imp 15175 89
all 15176
imp 15177 89
imp 15178 89
all 15179
imp 15180 89
imp 15181 89
all 15182
imp 15183 89
imp 15184 89
all 15185
imp 15186 89
imp 15187 89
all 15188
imp 15189 89
imp 15190 89
all 15191
imp 15192 89
imp 15193 89
all 15194
imp 15195 89
imp 4008 415
imp 15197 89
imp 15198 89
imp 4020 426
imp 15200 89
imp 15199 15201
imp 15202 1468
imp 15196 15203
all 15204
all 15205
= 2714 494
imp 15207 89
all 15208
imp 15209 89
+ 499 2529
= 255 15211
imp 15212 89
all 15213
imp 15214 89
imp 15215 89
imp 15210 15216
imp 15217 89
imp 15218 13342
imp 15219 89
imp 15220 89
imp 492 15221
imp 15222 89
imp 15223 89
imp 294 15224
imp 15225 89
imp 15226 89
imp 279 15227
imp 15228 89
imp 15229 89
imp 264 15230
imp 15231 89
imp 15232 89
all 15233
imp 15234 89
imp 15235 89
all 15236
imp 15237 89
imp 15238 89
all 15239
imp 15240 89
imp 15241 89
all 15242
imp 15243 89
imp 15244 89
all 15245
imp 15246 89
imp 15247 89
all 15248
imp 15249 89
imp 15250 89
all 15251
imp 15252 89
imp 4042 4015
imp 15254 89
imp 15255 89
imp 4047 4024
imp 15257 89
imp 15256 15258
imp 15259 1468
imp 15253 15260
all 15261
all 15262
all 15263
= 2842 494
imp 15265 89
all 15266
imp 15267 89
+ 499 2700
= 255 15269
imp 15270 89
all 15271
imp 15272 89
imp 15273 89
imp 15268 15274
imp 15275 89
imp 15276 1358
imp 15277 89
imp 15278 89
imp 492 15279
imp 15280 89
imp 15281 89
imp 294 15282
imp 15283 89
imp 15284 89
imp 279 15285
imp 15286 89
imp 15287 89
imp 264 15288
imp 15289 89
imp 15290 89
all 15291
imp 15292 89
imp 15293 89
all 15294
imp 15295 89
imp 15296 89
all 15297
imp 15298 89
imp 15299 89
all 15300
imp 15301 89
imp 15302 89
all 15303
imp 15304 89
imp 15305 89
all 15306
imp 15307 89
imp 15308 89
all 15309
imp 15310 89
= 17 6709
imp 15312 415
imp 15313 89
imp 15314 89
= 17 6721
imp 15316 426
imp 15317 89
imp 15315 15318
imp 15319 1468
imp 15311 15320
all 15321
all 15322
all 15323
all 15324
spec 1475 127 2443
spec 15325 5 15326
spec 15264 1 15327
spec 15206 3962 15328
spec 15161 8 15329
spec 15066 1 15330
mp 14593 15331 2443
refl 3962
law 15333
mp 14957 2443 15334
mp 12368 2443 12422
mp 14958 15336 10132
intro 15337
mp 14961 15335 15338
intro 15339
intro 15340
mp 14965 15332 15341
subst 14946 3962 142 14947 15342
mp 14907 14908 15343
intro 15344
mp 14854 14855 15345
intro 15346
mp 14799 2443 15347
intro 15348
gen 15349
mp 14595 2443 15350
intro 15351
dne 15352
mp 14746 2443 15353
intro 15354
gen 15355
mp 14598 14740 15356
intro 15357
dne 15358
intro 15359
= 0 5
imp 15361 89
= 2 17
imp 15363 89
all 15364
imp 15365 89
spec 3340 5 3341
spec 112 5 2443
mp 15366 15367 15368
= 247 51
imp 15370 89
all 15371
imp 15372 89
spec 196 51 2443
= 128 51
imp 15375 89
all 15376
imp 15377 89
= 247 142
imp 15379 89
all 15380
imp 15381 89
imp 989 14542
imp 15382 15383
= 247 17
imp 15385 89
all 15386
imp 15387 89
imp 123 14542
imp 15388 15389
all 15390
spec 140 246 2443
spec 15391 17 15392
spec 15384 51 15393
mp 11100 15394 2443
= 8 51
imp 15396 89
all 15397
imp 15398 89
spec 107 51 2443
subst 15399 51 17 4748 15400
mp 15378 15395 15401
mp 15373 15374 15402
intro 15403
* 246 0
+ 15405 51
= 15406 1
+ 0 51
spec 3 51 2443
= 15406 11169
= 15405 1
* 11171 0
mul0 11171
law 15413
* 1 0
= 15405 15415
refl 15405
law 15417
subst 15416 246 11171 11219 15418
subst 15411 15412 0 15414 15419
refl 15406
law 15421
subst 15410 15405 0 15420 15422
subst 15407 15408 51 15409 15423
= 1765 9572
subst 206 0 5 2443 3346
subst 15425 5 0 15426 12158
subst 12129 15406 51 15424 15427
subst 1768 2249 51 15428 2443
mp 1549 15404 15429
intro 15430
mp 15362 15369 15431
mp 586 15360 15432
intro 15433
+ 1754 5
= 15435 12182
refl 12169
law 15437
subst 15436 1 51 2443 15438
= 1 15435
imp 2041 1971
= 12182 127
imp 15442 89
imp 2051 15443
imp 15444 89
imp 15445 89
all 15446
imp 15447 89
imp 2047 15448
imp 15449 89
imp 15441 15450
imp 15451 89
imp 2041 1970
= 12266 142
imp 15454 89
imp 2051 15455
imp 15456 89
imp 15457 89
all 15458
imp 15459 89
imp 2047 15460
imp 15461 89
imp 15453 15462
imp 15463 89
imp 2041 422
= 2053 142
imp 15466 89
all 15467
imp 15468 89
imp 15469 89
imp 2051 15470
imp 15471 89
imp 2047 15472
imp 15473 89
imp 15465 15474
imp 15475 89
imp 15476 15442
imp 15464 15477
= 12182 248
imp 15479 89
imp 2051 15480
imp 15481 89
imp 15482 89
all 15483
imp 15484 89
imp 2047 15485
imp 15486 89
imp 15441 15487
imp 15488 89
imp 2041 4759
= 2053 248
imp 15491 89
all 15492
imp 15493 89
imp 15494 89
imp 2051 15495
imp 15496 89
imp 2047 15497
imp 15498 89
imp 15490 15499
imp 15500 89
= 12169 142
imp 15501 15502
imp 15489 15503
all 15504
= 1977 255
imp 15506 89
imp 1976 15507
imp 15508 89
imp 15509 89
all 15510
imp 15511 89
imp 852 15512
imp 15513 89
imp 1972 15514
imp 15515 89
imp 1970 9356
= 2005 255
imp 15518 89
all 15519
imp 15520 89
imp 15521 89
imp 782 15522
imp 15523 89
imp 852 15524
imp 15525 89
imp 15517 15526
imp 15527 89
= 1956 248
imp 15528 15529
imp 15516 15530
all 15531
all 15532
spec 2113 17 2443
spec 15533 246 15534
spec 15505 5 15535
spec 15478 1 15536
mp 15452 15537 2443
mp 14611 15538 2443
subst 15440 12169 17 15539 15438
subst 1768 12169 2249 15439 15540
mp 14637 15434 15541
intro 15542
mp 207 2443 2443
mp 1551 15543 15544
mp 14636 2443 15545
intro 15546
= 17 2248
subst 422 17 2248 2443 4747
subst 9911 2248 17 15549 14733
mp 1091 14639 15550
mp 586 15551 2443
imp 1330 7741
imp 15553 89
imp 15554 89
imp 492 15555
imp 15556 89
imp 15557 89
imp 294 15558
imp 15559 89
imp 15560 89
imp 279 15561
imp 15562 89
imp 15563 89
imp 264 15564
imp 15565 89
imp 15566 89
all 15567
imp 15568 89
imp 15569 89
all 15570
imp 15571 89
imp 15572 89
all 15573
imp 15574 89
imp 15575 89
all 15576
imp 15577 89
imp 15578 89
all 15579
imp 15580 89
imp 15581 89
all 15582
imp 15583 89
imp 15584 89
all 15585
imp 15586 89
imp 15587 89
all 15588
imp 15589 89
spec 14797 5 2443
= 14857 524
imp 15592 89
all 15593
imp 15594 89
+ 529 6784
= 17 15596
imp 15597 89
all 15598
imp 15599 89
imp 15600 89
imp 15595 15601
imp 15602 89
imp 15603 89
imp 1417 15604
imp 15605 89
imp 15606 89
imp 2636 15607
imp 15608 89
imp 15609 89
imp 492 15610
imp 15611 89
imp 15612 89
imp 294 15613
imp 15614 89
imp 15615 89
imp 279 15616
imp 15617 89
imp 15618 89
imp 264 15619
imp 15620 89
imp 15621 89
all 15622
imp 15623 89
imp 15624 89
all 15625
imp 15626 89
imp 15627 89
all 15628
imp 15629 89
imp 15630 89
all 15631
imp 15632 89
imp 15633 89
all 15634
imp 15635 89
imp 15636 89
all 15637
imp 15638 89
imp 15639 89
all 15640
imp 15641 89
spec 15588 8 2443
= 14801 524
imp 15644 89
all 15645
imp 15646 89
+ 529 2260
= 17 15648
imp 15649 89
all 15650
imp 15651 89
imp 15652 89
imp 15647 15653
imp 15654 89
imp 15655 89
imp 2184 15656
imp 15657 89
imp 15658 89
imp 2172 15659
imp 15660 89
imp 15661 89
imp 492 15662
imp 15663 89
imp 15664 89
imp 294 15665
imp 15666 89
imp 15667 89
imp 279 15668
imp 15669 89
imp 15670 89
imp 264 15671
imp 15672 89
imp 15673 89
all 15674
imp 15675 89
imp 15676 89
all 15677
imp 15678 89
imp 15679 89
all 15680
imp 15681 89
imp 15682 89
all 15683
imp 15684 89
imp 15685 89
all 15686
imp 15687 89
imp 15688 89
all 15689
imp 15690 89
imp 15691 89
all 15692
imp 15693 89
subst 9356 142 3951 2443 9358
= 3951 3951
= 5 5
imp 12368 89
imp 15697 15698
imp 15699 89
imp 15700 89
imp 15696 15701
imp 15702 89
imp 15703 89
= 3951 3962
= 5 8
= 8 1
imp 15707 89
imp 15706 15708
imp 15709 89
imp 15710 89
imp 15705 15711
imp 15712 89
imp 15704 15713
= 3974 3974
imp 13004 3955
imp 15716 89
imp 15717 89
imp 15715 15718
imp 15719 89
imp 15720 89
= 3974 3986
= 17 18
imp 15723 3965
imp 15724 89
imp 15725 89
imp 15722 15726
imp 15727 89
imp 15721 15728
s 6855
+ 15730 1
= 15731 494
imp 15732 89
all 15733
imp 15734 89
+ 499 6855
= 255 15736
imp 15737 89
all 15738
imp 15739 89
imp 15740 89
imp 15735 15741
imp 15742 89
imp 15743 7741
imp 15744 89
imp 15745 89
imp 492 15746
imp 15747 89
imp 15748 89
imp 294 15749
imp 15750 89
imp 15751 89
imp 279 15752
imp 15753 89
imp 15754 89
imp 264 15755
imp 15756 89
imp 15757 89
all 15758
imp 15759 89
imp 15760 89
all 15761
imp 15762 89
imp 15763 89
all 15764
imp 15765 89
imp 15766 89
all 15767
imp 15768 89
imp 15769 89
all 15770
imp 15771 89
imp 15772 89
all 15773
imp 15774 89
imp 15775 89
all 15776
imp 15777 89
imp 15729 15778
imp 15000 15779
imp 11120 3982
imp 15781 89
imp 15782 89
= 407 419
imp 15784 3992
imp 15785 89
imp 15783 15786
s 6895
+ 15788 1
= 15789 494
imp 15790 89
all 15791
imp 15792 89
+ 499 6895
= 255 15794
imp 15795 89
all 15796
imp 15797 89
imp 15798 89
imp 15793 15799
imp 15800 89
imp 15801 1433
imp 15802 89
imp 15803 89
imp 492 15804
imp 15805 89
imp 15806 89
imp 294 15807
imp 15808 89
imp 15809 89
imp 279 15810
imp 15811 89
imp 15812 89
imp 264 15813
imp 15814 89
imp 15815 89
all 15816
imp 15817 89
imp 15818 89
all 15819
imp 15820 89
imp 15821 89
all 15822
imp 15823 89
imp 15824 89
all 15825
imp 15826 89
imp 15827 89
all 15828
imp 15829 89
imp 15830 89
all 15831
imp 15832 89
imp 15833 89
all 15834
imp 15835 89
imp 15787 15836
imp 15101 15837
all 15838
spec 15206 3951 15328
spec 15839 5 15840
spec 15780 8 15841
mp 14593 15842 2443
refl 3951
law 15844
mp 15696 2443 15845
mp 15697 2443 4752
mp 12368 15847 12422
intro 15848
mp 15700 15846 15849
intro 15850
mp 15703 2443 15851
intro 15852
dne 15853
intro 15854
mp 15714 15843 15855
subst 15694 3951 142 15695 15856
mp 15642 15643 15857
intro 15858
mp 15590 15591 15859
intro 15860
mp 14799 2443 15861
intro 15862
gen 15863
mp 14595 2443 15864
intro 15865
dne 15866
mp 14746 2443 15867
intro 15868
gen 15869
mp 14598 15552 15870
intro 15871
dne 15872
intro 15873
subst 422 17 0 2443 4747
spec 112 51 2443
subst 15399 0 17 15875 15876
mp 15378 15395 15877
mp 15373 15374 15878
intro 15879
= 1754 2052
subst 15881 5 0 15426 12154
subst 12131 15405 0 15420 15882
subst 1768 2248 0 15883 2443
mp 1970 15880 15884
intro 15885
mp 15362 15369 15886
mp 586 15874 15887
intro 15888
= 15435 1
+ 2248 0
+ 1754 0
= 15892 1
= 1 1754
subst 15894 2248 11946 12156 12154
+ 1 0
= 15892 15896
refl 15891
law 15898
subst 15897 2248 11946 12156 15899
subst 15893 12323 11946 12329 15900
subst 15893 11946 2248 15895 15901
subst 15436 1 0 2443 15438
subst 15890 15891 2248 15902 15903
subst 1768 12169 2248 15904 15540
mp 15548 15889 15905
mp 14636 2443 15906
intro 15907
mp 207 15547 15908
intro 15909
dne 15910
intro 15911
imp 15476 2065
spec 2067 17 2443
spec 15913 1 15914
mp 14611 15915 2443
mp 2065 15912 15916
mp 14636 2443 15917
intro 15918
gen 15919
mp 14613 14630 15920
intro 15921
dne 15922
mp 14599 2443 15923
intro 15924
gen 15925
mp 14556 14558 15926
intro 15927
dne 15928
intro 15929
imp 4144 89
imp 15931 14542
imp 590 15932
spec 225 51 2443
spec 15933 1 15934
mp 590 15935 2443
refl 51
law 15937
subst 1551 51 1 2443 15938
mp 1551 2443 15939
intro 15940
mp 15931 15936 15941
mp 14542 15930 15942
mp 2137 2443 15943
intro 15944
imp 13023 14241
imp 15946 89
imp 15947 89
imp 492 15948
imp 15949 89
imp 15950 89
imp 294 15951
imp 15952 89
imp 15953 89
imp 279 15954
imp 15955 89
imp 15956 89
imp 264 15957
imp 15958 89
imp 15959 89
all 15960
imp 15961 89
imp 15962 89
all 15963
imp 15964 89
imp 15965 89
all 15966
imp 15967 89
imp 15968 89
all 15969
imp 15970 89
imp 15971 89
all 15972
imp 15973 89
imp 15974 89
all 15975
imp 15976 89
imp 15977 89
all 15978
imp 15979 89
imp 15980 89
all 15981
imp 15982 89
spec 2135 51 2443
imp 2172 541
imp 15985 89
imp 15986 89
imp 492 15987
imp 15988 89
imp 15989 89
imp 294 15990
imp 15991 89
imp 15992 89
imp 279 15993
imp 15994 89
imp 15995 89
imp 264 15996
imp 15997 89
imp 15998 89
all 15999
imp 16000 89
imp 16001 89
all 16002
imp 16003 89
imp 16004 89
all 16005
imp 16006 89
imp 16007 89
all 16008
imp 16009 89
imp 16010 89
all 16011
imp 16012 89
imp 16013 89
all 16014
imp 16015 89
imp 16016 89
all 16017
imp 16018 89
spec 15981 51 2443
subst 16019 51 1 14277 2443
mp 16019 16020 16021
intro 16022
mp 15983 15984 16023
intro 16024
mp 2137 2443 16025
intro 16026
mp 1552 15945 16027
intro 16028
dne 16029
intro 16030
intro 16031
spec 14638 1 2443
mp 782 16033 14331
intro 16034
gen 16035
mp 14524 16032 16036
intro 16037
gen 16038
intro 16039
gen 16040
mp 14534 14538 16041
mp 14525 14531 16042
mp 2139 14522 16043
intro 16044
* 340 17
+ 16046 1
= 16047 163
imp 16048 89
all 16049
imp 16050 89
= 2120 16046
imp 16052 89
all 16053
imp 16054 89
* 248 127
s 16056
+ 16057 1
* 321 127
= 16058 16059
imp 16060 89
all 16061
imp 16062 89
+ 16059 1
= 16064 5
imp 16065 89
all 16066
imp 16067 89
= 16058 5
imp 16069 89
all 16070
imp 16071 89
imp 16068 16072
imp 16063 16073
* 255 142
s 16075
+ 16076 1
= 16077 17
imp 16078 89
all 16079
imp 16080 89
= 16077 5
imp 16082 89
all 16083
imp 16084 89
imp 123 16085
imp 16081 16086
all 16087
* 359 5
s 163
spec 140 16090 2443
spec 16088 16089 16091
spec 16074 70 16092
+ 161 51
+ 16094 1
= 16095 16046
imp 16096 89
all 16097
imp 16098 89
= 2120 16094
imp 16100 89
all 16101
imp 16102 89
+ 16056 51
= 16058 16104
imp 16105 89
all 16106
imp 16107 89
+ 16104 1
= 16109 5
imp 16110 89
all 16111
imp 16112 89
imp 16113 16072
imp 16108 16114
+ 163 51
spec 16088 16116 16091
spec 16115 16089 16117
= 16090 16116
= 2119 1
imp 16120 16072
spec 125 16090 2443
spec 16121 16116 16122
* 5 127
+ 51 16124
= 1 16094
= 16094 1
+ 16124 51
* 17 142
+ 16129 1
+ 1 16129
= 16130 16131
spec 15 16124 2443
spec 16132 51 16133
= 16094 11169
* 1 142
= 14344 16136
spec 66 127 2443
spec 16137 5 16138
refl 16116
law 16140
subst 16135 163 16124 16139 16141
subst 16127 16128 16125 16134 16142
subst 16126 16116 16125 16143 16141
s 16124
+ 16129 51
= 1 16146
= 16146 1
+ 16124 0
s 16149
+ 16129 0
s 16151
= 16152 208
add0 16124
law 16154
refl 16150
law 16156
subst 16153 16149 16124 16155 16157
addS 16124 0
law 16159
subst 16148 16150 16145 16158 16160
refl 16128
law 16162
subst 16147 16128 16145 16161 16163
= 2119 208
refl 16090
law 16166
subst 16165 163 16124 16139 16167
subst 16120 16145 16128 16164 16168
subst 16120 16128 16125 16134 16169
subst 16120 16125 16116 16144 16170
mp 16119 16123 16171
mp 16103 16118 16172
+ 161 17
+ 16174 1
= 16175 16046
imp 16176 89
all 16177
imp 16178 89
= 16095 16174
imp 16180 89
all 16181
imp 16182 89
+ 16056 127
= 16109 16184
imp 16185 89
all 16186
imp 16187 89
+ 16184 1
= 16189 5
imp 16190 89
all 16191
imp 16192 89
imp 16193 16113
imp 16188 16194
+ 16075 51
+ 16196 1
= 16197 17
imp 16198 89
all 16199
imp 16200 89
= 16197 5
imp 16202 89
all 16203
imp 16204 89
imp 123 16205
imp 16201 16206
all 16207
+ 163 5
spec 140 16116 2443
spec 16208 16209 16210
spec 16195 16089 16211
= 162 161
imp 16213 89
all 16214
imp 16215 89
+ 16056 1
= 16217 16056
imp 16218 89
all 16219
imp 16220 89
+ 16056 5
= 16109 16222
imp 16223 89
all 16224
imp 16225 89
imp 590 16226
imp 16221 16227
+ 16075 1
= 16229 16075
imp 16230 89
all 16231
imp 16232 89
+ 16075 17
+ 16234 1
+ 16075 5
= 16235 16236
imp 16237 89
all 16238
imp 16239 89
imp 123 16240
imp 16233 16241
all 16242
* 295 248
+ 16244 1
= 16245 127
imp 16246 89
all 16247
imp 16248 89
+ 16244 17
+ 16250 1
= 16251 150
imp 16252 89
all 16253
imp 16254 89
imp 123 16255
imp 16249 16256
all 16257
all 16258
spec 159 163 2443
spec 16259 163 16260
spec 16243 51 16261
spec 16228 5 16262
spec 107 163 2443
mp 16216 16263 16264
mp 586 16265 2443
mp 16183 16212 16266
= 16209 16089
= 16174 1
imp 16269 16193
spec 125 16209 2443
spec 16270 16089 16271
+ 5 16124
= 1 16046
= 16046 1
* 10535 5
* 10002 17
= 16277 1
+ 280 163
+ 11086 161
= 16280 1
+ 5 163
+ 17 161
= 16283 25
refl 16282
law 16285
subst 16284 163 16124 16139 16286
+ 1 161
= 16280 16288
refl 16279
law 16290
subst 16289 280 5 12002 16291
subst 16281 16282 16273 16287 16292
* 10002 1
+ 55 14344
= 16294 16295
spec 11197 127 11198
spec 16296 5 16297
subst 16278 16279 16273 16293 16298
= 16046 12151
refl 16089
law 16301
subst 16300 359 10535 10567 16302
subst 16275 16276 16273 16299 16303
subst 16274 16089 16273 16304 16302
+ 16124 5
spec 16132 5 16133
= 16174 42
refl 16209
law 16309
subst 16308 163 16124 16139 16310
subst 16269 16306 16273 16307 16311
subst 16269 16273 16089 16305 16312
mp 16268 16272 16313
mp 16179 16267 16314
mp 16099 16173 16315
mp 16055 16093 16316
= 16064 2083
imp 16318 89
all 16319
imp 16320 89
imp 136 16321
imp 14470 16322
* 302 17
+ 16324 1
= 16325 14364
imp 16326 89
all 16327
imp 16328 89
imp 123 16329
imp 14480 16330
all 16331
* 296 17
+ 16333 1
= 16334 163
imp 16335 89
all 16336
imp 16337 89
imp 123 16338
imp 4031 16339
all 16340
all 16341
spec 172 359 2443
spec 16342 17 16343
spec 16332 5 16344
spec 16323 1 16345
mp 2118 16346 2443
mp 123 16347 2443
mp 16051 16317 16348
intro 16349
intro 16350
intro 16351
gen 16352
gen 16353
gen 16354
gen 16355
mp 2131 16045 16356
intro 16357
imp 1970 89
= 127 0
imp 16360 1970
+ 2073 1
= 16362 248
imp 16363 89
imp 2082 16364
imp 16365 89
imp 16366 89
all 16367
imp 16368 89
imp 719 16369
imp 16370 89
imp 16361 16371
imp 16372 89
imp 16360 4759
+ 14344 5
= 16375 248
imp 16376 89
all 16377
imp 16378 89
imp 16379 89
imp 1976 16380
imp 16381 89
imp 719 16382
imp 16383 89
imp 16374 16384
imp 16385 89
imp 16386 1981
imp 16373 16387
imp 719 16388
= 142 0
imp 16390 1971
= 7 255
imp 16392 89
all 16393
imp 16394 89
+ 14363 1
= 16396 255
imp 16397 89
imp 16395 16398
imp 16399 89
imp 16400 89
all 16401
imp 16402 89
imp 1823 16403
imp 16404 89
imp 16391 16405
imp 16406 89
imp 16390 9356
+ 14352 5
= 16409 255
imp 16410 89
all 16411
imp 16412 89
imp 16413 89
imp 2082 16414
imp 16415 89
imp 1823 16416
imp 16417 89
imp 16408 16418
imp 16419 89
imp 16420 2088
imp 16407 16421
imp 1823 16422
all 16423
= 1977 295
imp 16425 89
imp 1976 16426
imp 16427 89
imp 16428 89
all 16429
imp 16430 89
imp 852 16431
imp 16432 89
imp 1972 16433
imp 16434 89
= 1 255
imp 1970 16436
= 2005 295
imp 16438 89
all 16439
imp 16440 89
imp 16441 89
imp 782 16442
imp 16443 89
imp 852 16444
imp 16445 89
imp 16437 16446
imp 16447 89
= 1956 255
imp 16449 89
imp 782 16450
imp 16451 89
imp 16448 16452
imp 16435 16453
imp 852 16454
all 16455
all 16456
spec 2107 127 2443
spec 16457 17 16458
spec 16424 5 16459
spec 16389 1 16460
= 0 17
imp 16462 89
= 2 127
imp 16464 89
all 16465
imp 16466 89
spec 3340 17 3341
spec 112 17 2443
mp 16467 16468 16469
subst 206 0 17 2443 3346
mp 1970 2443 16471
intro 16472
mp 16463 16470 16473
mp 852 16461 16474
mp 1988 16475 2443
mp 2016 16476 2443
mp 1957 2443 2443
intro 16478
intro 16479
mp 1959 16477 16480
intro 16481
dne 16482
mp 1957 2443 16483
intro 16484
= 804 1
mp 2004 2443 2443
intro 16487
intro 16488
mp 2015 2443 16489
intro 16490
dne 16491
mp 1970 16492 2443
spec 3 1 2443
= 804 13
= 708 1
* 0 5
spec 49 5 2443
= 708 12151
refl 69
law 16500
subst 16499 17 0 2443 16501
subst 16496 16497 0 16498 16502
refl 1956
law 16504
subst 16495 69 0 16503 16505
subst 16486 2 1 16494 16506
subst 16486 1 127 16493 16507
mp 1957 2443 16508
intro 16509
mp 16359 16485 16510
intro 16511
dne 16512
intro 16513
intro 16514
gen 16515
gen 16516
gen 16517
gen 16518
mp 2114 16358 16519
intro 16520
mp 1985 2443 2443
intro 16522
intro 16523
mp 1987 2443 16524
intro 16525
dne 16526
mp 852 16527 2443
= 804 142
imp 16529 89
imp 13522 16530
imp 16531 89
+ 14344 17
= 16533 248
imp 16534 89
all 16535
imp 16536 89
imp 16537 89
imp 13522 16538
imp 16539 89
imp 2072 16535
imp 16541 89
* 248 142
+ 16543 1
= 16544 255
imp 16545 89
imp 16395 16546
imp 16547 89
imp 12798 89
imp 1768 16549
+ 2073 5
= 16551 248
imp 16552 89
imp 870 16553
imp 16554 89
= 360 255
imp 16556 89
all 16557
imp 16558 89
+ 16543 17
= 16560 255
imp 16561 89
imp 16559 16562
imp 16563 89
+ 14364 1
= 16565 255
imp 16566 89
imp 16395 16567
imp 16568 89
imp 1756 2091
imp 16570 89
imp 16569 16571
imp 16564 16572
= 341 295
imp 16574 89
all 16575
imp 16576 89
* 255 248
+ 16578 127
= 16579 295
imp 16580 89
imp 16577 16581
imp 16582 89
= 7 295
imp 16584 89
all 16585
imp 16586 89
+ 14383 1
= 16588 295
imp 16589 89
imp 16587 16590
imp 16591 89
= 248 5
imp 16593 1769
imp 16594 89
imp 16592 16595
imp 16583 16596
all 16597
* 295 255
+ 16599 17
= 16600 342
imp 16601 89
imp 3921 16602
imp 16603 89
= 7 342
imp 16605 89
all 16606
imp 16607 89
* 295 5
+ 16609 1
= 16610 342
imp 16611 89
imp 16608 16612
imp 16613 89
imp 3464 2091
imp 16615 89
imp 16614 16616
imp 16604 16617
all 16618
all 16619
= 360 349
imp 16621 89
all 16622
imp 16623 89
* 342 127
+ 16625 17
= 16626 349
imp 16627 89
imp 16624 16628
imp 16629 89
= 7 349
imp 16631 89
all 16632
imp 16633 89
+ 11504 1
= 16635 349
imp 16636 89
imp 16634 16637
imp 16638 89
imp 16639 2093
imp 16630 16640
all 16641
all 16642
all 16643
= 2074 323
imp 16645 89
imp 2072 16646
imp 16647 89
= 2084 323
imp 16649 89
imp 2082 16650
imp 16651 89
imp 16652 2093
imp 16648 16653
all 16654
all 16655
all 16656
all 16657
spec 2100 248 2443
spec 16658 142 16659
spec 16644 127 16660
spec 16620 5 16661
spec 16598 1 16662
spec 16573 17 16663
mp 16555 16664 2443
mp 16542 16665 2443
mp 12798 2443 2443
intro 16667
intro 16668
mp 16550 16666 16669
intro 16670
dne 16671
subst 16548 5 17 16672 2443
intro 16673
mp 2072 2443 2443
mp 16534 16675 2443
intro 16676
mp 16542 16674 16677
mp 2078 2443 16678
intro 16679
gen 16680
mp 16536 2443 16681
intro 16682
dne 16683
intro 16684
mp 16537 2443 2443
intro 16686
intro 16687
mp 16539 2443 16688
intro 16689
dne 16690
mp 16537 16685 16691
intro 16692
mp 13522 2443 2443
intro 16694
intro 16695
mp 16539 2443 16696
intro 16697
dne 16698
mp 13522 16693 16699
intro 16700
imp 16360 409
imp 719 16540
imp 16703 89
imp 16702 16704
mp 16703 2443 2443
intro 16706
intro 16707
mp 16705 2443 16708
intro 16709
dne 16710
mp 719 16711 2443
mp 16540 16701 16712
intro 16713
mp 1978 2443 2443
intro 16715
intro 16716
mp 1980 2443 16717
intro 16718
dne 16719
mp 1978 16714 16720
intro 16721
mp 1976 2443 2443
intro 16723
intro 16724
mp 1980 2443 16725
intro 16726
dne 16727
mp 1976 16722 16728
intro 16729
mp 1981 16730 2443
mp 16532 2443 16731
intro 16732
gen 16733
mp 1983 16528 16734
intro 16735
dne 16736
intro 16737
intro 16738
intro 16739
gen 16740
gen 16741
gen 16742
gen 16743
mp 2108 16521 16744
intro 16745
= 248 208
imp 16747 89
all 16748
spec 697 142 2443
= 577 359
imp 16751 89
all 16752
imp 16753 89
= 577 340
imp 16755 89
all 16756
imp 16757 89
imp 3934 590
imp 16758 16759
imp 123 590
imp 586 16761
all 16762
spec 140 51 2443
spec 16763 183 16764
spec 16760 142 16765
imp 112 581
spec 190 0 2443
spec 16767 17 16768
mp 16467 16769 16469
mp 16754 16766 16770
intro 16675
intro 16772
mp 2077 2443 16773
intro 16774
dne 16775
mp 2072 16771 16776
mp 1823 16750 16777
= 142 17
imp 2089 89
imp 16779 16780
imp 16781 89
= 341 6
imp 16783 89
all 16784
imp 16785 89
* 208 142
+ 16787 127
= 16788 255
imp 16789 89
imp 16786 16790
imp 16791 89
* 208 17
+ 16793 5
= 16794 255
imp 16795 89
imp 188 16796
imp 16797 89
= 128 248
imp 16799 89
all 16800
imp 16801 89
= 10006 127
imp 16803 89
all 16804
imp 16805 89
= 8 255
imp 16807 89
all 16808
imp 16809 89
imp 16810 2688
imp 10090 16811
spec 229 142 2443
spec 16812 17 16813
= 360 183
imp 16815 89
all 16816
imp 16817 89
* 6 127
+ 16819 17
= 16820 295
+ 58 142
= 16822 295
imp 16823 723
imp 16821 16824
imp 16818 16825
= 341 359
imp 16827 89
all 16828
imp 16829 89
* 183 5
+ 16831 127
= 16832 342
* 183 1
+ 16834 248
= 16835 342
imp 16836 219
imp 16833 16837
imp 16830 16838
all 16839
= 322 340
imp 16841 89
all 16842
imp 16843 89
+ 16089 142
= 16845 349
= 941 349
imp 16847 219
imp 16846 16848
imp 16844 16849
all 16850
all 16851
= 923 323
= 926 323
imp 16854 219
imp 16853 16855
imp 921 16856
all 16857
all 16858
all 16859
= 923 330
= 926 330
imp 16862 219
imp 16861 16863
imp 921 16864
all 16865
all 16866
all 16867
all 16868
spec 935 255 2443
spec 16869 1 16870
spec 16860 5 16871
spec 16852 127 16872
spec 16840 17 16873
spec 16826 142 16874
mp 188 16875 2443
mp 16795 16876 2443
mp 16789 16877 2443
mp 16806 16814 16878
= 322 183
imp 16880 89
all 16881
imp 16882 89
* 6 248
+ 16884 142
= 16885 295
+ 58 17
= 16887 295
imp 16888 16810
imp 16886 16889
imp 16883 16890
= 303 359
imp 16892 89
all 16893
imp 16894 89
+ 16831 248
= 16896 342
+ 16834 127
= 16898 342
imp 16899 219
imp 16897 16900
imp 16895 16901
all 16902
= 297 340
imp 16904 89
all 16905
imp 16906 89
+ 16089 255
= 16908 349
imp 16909 16848
imp 16907 16910
all 16911
all 16912
spec 16860 127 16871
spec 16913 5 16914
spec 16903 142 16915
spec 16891 17 16916
mp 16786 16917 2443
mp 16789 16918 2443
mp 16795 16919 2443
mp 16802 16879 16920
mp 16779 2443 16921
+ 16787 5
= 16788 16923
= 10539 42
imp 16925 16779
= 10007 13
imp 16927 16593
all 16928
spec 46 127 2443
spec 16929 5 16930
spec 16926 16787 16931
= 16885 1
= 16820 16887
subst 9356 142 17 16921 9358
refl 16794
law 16936
subst 16934 17 142 16935 16937
= 1 16820
subst 16939 16794 255 2443 16937
subst 2917 16794 16923 16938 16940
subst 16933 255 16923 16941 2443
mp 16924 16932 16942
mp 2089 16922 16943
intro 16944
intro 16945
mp 16795 2443 2443
intro 16947
intro 16948
mp 16797 2443 16949
intro 16950
dne 16951
mp 16795 16946 16952
intro 16953
mp 188 2443 2443
intro 16955
intro 16956
mp 16797 2443 16957
intro 16958
dne 16959
mp 188 16954 16960
intro 16961
* 1 127
+ 16963 17
= 16964 295
imp 16965 89
imp 9911 16966
imp 16967 89
subst 16968 248 208 2443 2443
mp 16798 16962 16969
intro 16970
mp 16789 2443 2443
intro 16972
intro 16973
mp 16791 2443 16974
intro 16975
dne 16976
mp 16789 16971 16977
intro 16978
mp 16786 2443 2443
intro 16980
intro 16981
mp 16791 2443 16982
intro 16983
dne 16984
mp 16786 16979 16985
intro 16986
* 1 248
+ 16988 142
= 16989 295
imp 16990 89
imp 3944 16991
imp 16992 89
subst 16993 248 208 2443 2443
mp 16792 16987 16994
mp 16782 2443 16995
intro 16996
gen 16997
mp 16749 16778 16998
intro 16999
dne 17000
intro 17001
intro 17002
gen 17003
gen 17004
gen 17005
gen 17006
gen 17007
gen 17008
mp 2101 16746 17009
intro 17010
spec 229 1 2443
spec 228 51 17012
spec 613 1 2443
spec 612 51 17014
mp 2061 2443 2443
intro 17016
intro 17017
mp 2063 2443 17018
intro 17019
dne 17020
mp 2047 17021 11443
mp 2051 2443 2443
intro 17023
intro 17024
mp 2059 17022 17025
intro 17026
dne 17027
mp 2051 17015 17028
mp 15399 17013 17029
mp 590 17030 3350
intro 17031
intro 17032
gen 17033
gen 17034
mp 2068 17011 17035
intro 17036
= 1956 142
imp 17038 89
imp 782 17039
imp 17040 89
imp 17041 89
all 17042
imp 17043 89
imp 17044 89
all 17045
imp 17046 89
imp 590 17047
spec 1968 5 2443
spec 17048 1 17049
mp 590 17050 3350
imp 2016 89
all 17052
imp 17053 89
imp 16386 89
all 17055
imp 17056 89
spec 17055 1 2443
imp 1981 16386
imp 2088 16420
all 17060
imp 16452 16448
all 17062
all 17063
spec 2020 127 2443
spec 17064 17 17065
spec 17061 5 17066
spec 17059 1 17067
mp 1960 17068 2443
mp 2016 17058 17069
intro 17070
mp 17057 2443 17071
intro 17072
gen 17073
mp 1962 2443 17074
intro 17075
dne 17076
mp 17054 2443 17077
intro 17078
gen 17079
mp 1965 17051 17080
intro 17081
dne 17082
mp 2038 2443 17083
intro 17084
imp 206 15697
+ 59 17
= 17087 17
imp 17088 89
all 17089
imp 17090 89
imp 17091 89
imp 201 17092
imp 17093 89
imp 590 17094
imp 17095 89
imp 17086 17096
imp 17097 89
spec 2036 5 2443
intro 4752
mp 17086 2443 17100
spec 11440 1 11441
mp 590 17102 2443
subst 2042 1 0 2443 10132
mp 3337 17103 17104
intro 17105
dne 17106
intro 17107
mp 17095 17101 17108
intro 17109
mp 17098 17099 17110
intro 17111
mp 2038 2443 17112
intro 17113
mp 207 17085 17114
intro 17115
dne 17116
gen 17117
gen 17118
mp 2040 17037 17119
intro 17120
spec 11440 17 11441
= 577 183
imp 17123 89
all 17124
imp 17125 89
imp 201 590
imp 17126 17127
spec 16763 208 16764
spec 17128 17 17129
spec 16767 1 16768
mp 112 17131 3343
mp 581 17130 17132
mp 782 2443 2443
intro 17134
intro 17135
mp 1959 2443 17136
intro 17137
dne 17138
mp 782 17133 17139
mp 852 17122 17140
mp 16462 17141 15875
intro 17142
dne 17143
intro 17144
mp 2004 2443 17145
mp 782 2443 17139
spec 2007 5 2443
mp 1959 2443 16480
intro 17149
dne 17150
mp 1957 17148 17151
intro 17152
mp 2009 17147 17153
intro 17154
intro 17155
mp 2013 17146 17156
intro 17157
intro 17158
gen 17159
gen 17160
gen 17161
gen 17162
mp 2021 17121 17163
intro 17164
imp 1970 206
+ 163 1
= 17167 142
imp 17168 89
imp 1976 17169
imp 17170 89
imp 17171 89
all 17172
imp 17173 89
imp 852 17174
imp 17175 89
imp 17166 17176
imp 17177 89
imp 17178 89
all 17179
imp 17180 89
imp 16360 206
imp 2088 89
all 17183
imp 17184 89
imp 719 17185
imp 17186 89
imp 17182 17187
imp 17188 89
imp 17189 89
all 17190
imp 17191 89
spec 17190 5 2443
imp 1981 16373
imp 2088 16407
all 17195
imp 16452 16435
all 17197
all 17198
spec 1992 127 2443
spec 17199 17 17200
spec 17196 5 17201
spec 17194 1 17202
mp 1960 17203 2443
mp 1988 17193 17204
intro 17205
mp 17192 2443 17206
intro 17207
gen 17208
mp 1962 2443 17209
intro 17210
dne 17211
mp 17181 2443 17212
intro 17213
gen 17214
mp 1965 17051 17215
intro 17216
dne 17217
mp 2001 2443 17218
intro 17219
= 0 0
imp 206 17221
* 5 0
+ 17223 1
= 17224 17
imp 17225 89
imp 738 17226
imp 17227 89
imp 17228 89
all 17229
imp 17230 89
imp 590 17231
imp 17232 89
imp 17222 17233
imp 17234 89
spec 1999 0 2443
intro 3346
mp 17222 2443 17237
mp 17232 17238 17108
intro 17239
mp 17235 17236 17240
intro 17241
mp 2001 2443 17242
intro 17243
mp 207 17220 17244
intro 17245
dne 17246
gen 17247
gen 17248
mp 2003 17165 17249
intro 17250
mp 1972 2443 17145
spec 1982 1 2443
mp 1960 17253 2443
intro 17254
intro 17255
mp 1985 17252 17256
intro 17257
intro 17258
gen 17259
gen 17260
gen 17261
gen 17262
mp 1993 17251 17263
intro 17264
mp 590 3336 2443
imp 17174 89
all 17267
imp 17268 89
imp 15529 89
imp 782 17270
imp 17271 89
imp 17272 89
all 17273
imp 17274 89
imp 17275 89
all 17276
imp 17277 89
subst 2022 5 208 2443 4752
+ 16834 5
= 17280 142
imp 17281 89
all 17282
imp 17283 89
imp 17284 89
imp 12444 17285
imp 17286 89
imp 17287 89
all 17288
spec 660 1 2443
spec 659 17 17290
+ 16089 1
= 17292 248
imp 17293 89
imp 10463 17294
imp 17295 89
imp 17296 89
all 17297
imp 17298 89
imp 17299 89
all 17300
imp 17301 89
= 7 321
imp 17303 89
all 17304
imp 17305 89
+ 922 1
= 17307 255
imp 17308 89
imp 17306 17309
imp 17310 89
imp 17311 89
all 17312
imp 17313 89
imp 17314 89
all 17315
imp 17316 89
spec 17315 1 2443
imp 940 17282
imp 17319 89
spec 17297 5 2443
mp 940 2443 2443
mp 17281 17322 2443
intro 17323
mp 17320 17321 17324
intro 17325
mp 17299 17318 17326
intro 17327
mp 17317 2443 17328
intro 17329
gen 17330
mp 17283 2443 17331
intro 17332
dne 17333
intro 17334
mp 17284 2443 2443
intro 17336
intro 17337
mp 17286 2443 17338
intro 17339
dne 17340
mp 17284 17335 17341
intro 17342
mp 12444 2443 2443
intro 17344
intro 17345
mp 17286 2443 17346
intro 17347
dne 17348
mp 12444 17343 17349
intro 17350
mp 17287 17351 2443
mp 17302 2443 17352
intro 17353
gen 17354
mp 17289 17291 17355
intro 17356
dne 17357
subst 17278 208 5 17279 17358
mp 17269 2443 17359
intro 17360
gen 17361
mp 211 17266 17362
intro 17363
dne 17364
intro 17365
gen 17366
gen 17367
mp 1969 17265 17368
intro 17369
imp 856 12569
all 17371
imp 17372 89
imp 586 17373
imp 17374 89
imp 17375 89
imp 852 17376
imp 17377 89
imp 17378 89
imp 719 17379
imp 17380 89
= 1141 2545
imp 17382 89
all 17383
imp 17384 89
+ 2550 330
= 255 17386
imp 17387 89
all 17388
imp 17389 89
imp 17390 89
imp 17385 17391
imp 17392 89
= 1158 2560
imp 17394 89
all 17395
imp 17396 89
+ 2565 323
= 142 17398
imp 17399 89
all 17400
imp 17401 89
imp 17402 89
imp 17397 17403
imp 17404 89
= 297 2575
imp 17406 89
all 17407
imp 17408 89
+ 2580 295
= 17 17410
imp 17411 89
all 17412
imp 17413 89
imp 17414 89
imp 17409 17415
imp 17416 89
imp 17417 89
imp 17405 17418
imp 17419 89
imp 17420 89
imp 17393 17421
imp 17422 89
imp 17423 89
imp 2541 17424
imp 17425 89
imp 17426 89
imp 294 17427
imp 17428 89
imp 17429 89
imp 279 17430
imp 17431 89
imp 17432 89
imp 264 17433
imp 17434 89
imp 17435 89
all 17436
imp 17437 89
imp 17438 89
all 17439
imp 17440 89
imp 17441 89
all 17442
imp 17443 89
imp 17444 89
all 17445
imp 17446 89
imp 17447 89
all 17448
imp 17449 89
imp 17450 89
all 17451
imp 17452 89
imp 13463 89
imp 590 17454
imp 17455 89
imp 17456 89
imp 719 17457
imp 17458 89
imp 17459 89
imp 1823 17460
imp 17461 89
imp 17453 17462
= 1123 2716
imp 17464 89
all 17465
imp 17466 89
+ 2721 304
= 255 17468
imp 17469 89
all 17470
imp 17471 89
imp 17472 89
imp 17467 17473
imp 17474 89
= 1242 2731
imp 17476 89
all 17477
imp 17478 89
+ 2736 342
= 142 17480
imp 17481 89
all 17482
imp 17483 89
imp 17484 89
imp 17479 17485
imp 17486 89
= 297 2746
imp 17488 89
all 17489
imp 17490 89
+ 2751 295
= 17 17492
imp 17493 89
all 17494
imp 17495 89
imp 17496 89
imp 17491 17497
imp 17498 89
imp 17499 89
imp 17487 17500
imp 17501 89
imp 17502 89
imp 17475 17503
imp 17504 89
imp 17505 89
imp 2712 17506
imp 17507 89
imp 17508 89
imp 294 17509
imp 17510 89
imp 17511 89
imp 279 17512
imp 17513 89
imp 17514 89
imp 264 17515
imp 17516 89
imp 17517 89
all 17518
imp 17519 89
imp 17520 89
all 17521
imp 17522 89
imp 17523 89
all 17524
imp 17525 89
imp 17526 89
all 17527
imp 17528 89
imp 17529 89
all 17530
imp 17531 89
imp 17532 89
all 17533
imp 17534 89
imp 1819 1840
imp 17536 89
imp 17535 17537
all 17538
spec 1950 1 2443
spec 1949 127 17540
spec 17539 17 17541
spec 17463 5 17542
mp 1465 17543 2443
mp 17381 2443 17544
intro 17545
gen 17546
mp 1467 2443 17547
intro 17548
dne 17549
intro 17550
gen 17551
gen 17552
gen 17553
mp 1955 17370 17554
intro 17555
imp 1681 1842
all 17557
all 17558
all 17559
imp 1950 17560
all 17561
imp 1548 1842
all 17563
all 17564
all 17565
ind 1950
imp 590 17379
imp 17568 89
= 577 51
imp 17570 89
all 17571
imp 17572 89
imp 12571 89
imp 586 17574
imp 17575 89
imp 17576 89
imp 590 17577
imp 17578 89
imp 17579 89
imp 17573 17580
imp 17581 89
imp 1583 1831
all 17583
imp 17584 89
imp 590 17585
imp 17586 89
imp 17587 89
imp 17573 17588
imp 17589 89
imp 17590 89
imp 17573 17591
imp 17592 89
imp 1583 1584
all 17594
imp 17595 89
imp 17573 17596
imp 17597 89
imp 17598 89
imp 17573 17599
imp 17600 89
spec 581 0 2443
mp 17573 2443 17602
spec 1584 1 2443
mp 1583 17604 2443
intro 17605
intro 17606
gen 17607
mp 17595 17603 17608
intro 17609
mp 17598 17603 17610
intro 17611
mp 17601 17603 17612
intro 17613
subst 17593 51 1 14277 17614
subst 17582 51 5 4753 17615
subst 17569 51 17 4748 17616
intro 17617
mp 1551 2443 2443
intro 17619
intro 17620
mp 1553 2443 17621
intro 17622
dne 17623
mp 1551 17618 17624
intro 17625
mp 1553 2443 4771
intro 17627
dne 17628
mp 1550 17626 17629
intro 17630
mp 1554 2443 2443
intro 17632
intro 17633
mp 1556 2443 17634
intro 17635
dne 17636
mp 1554 17631 17637
intro 17638
mp 1556 2443 4779
intro 17640
dne 17641
mp 1549 17639 17642
intro 17643
imp 4683 1513
imp 17645 89
imp 17646 89
imp 4671 17647
imp 17648 89
imp 17649 89
imp 443 17650
imp 17651 89
imp 17652 89
imp 294 17653
imp 17654 89
imp 17655 89
imp 279 17656
imp 17657 89
imp 17658 89
imp 264 17659
imp 17660 89
imp 17661 89
all 17662
imp 17663 89
imp 17664 89
all 17665
imp 17666 89
imp 17667 89
all 17668
imp 17669 89
imp 17670 89
all 17671
imp 17672 89
imp 17673 89
all 17674
imp 17675 89
imp 17676 89
all 17677
imp 17678 89
imp 1549 1552
imp 17680 89
imp 17681 89
imp 4739 17682
imp 17683 89
imp 17679 17684
imp 4812 1516
imp 17686 89
imp 17687 89
imp 443 17688
imp 17689 89
imp 17690 89
imp 294 17691
imp 17692 89
imp 17693 89
imp 279 17694
imp 17695 89
imp 17696 89
imp 264 17697
imp 17698 89
imp 17699 89
all 17700
imp 17701 89
imp 17702 89
all 17703
imp 17704 89
imp 17705 89
all 17706
imp 17707 89
imp 17708 89
all 17709
imp 17710 89
imp 17711 89
all 17712
imp 17713 89
imp 17714 89
all 17715
imp 17716 89
imp 4732 1555
imp 17718 89
imp 17717 17719
all 17720
spec 1560 17 2443
spec 17721 5 17722
spec 17685 1 17723
mp 1548 17724 2443
mp 1557 17644 17725
intro 17726
gen 17727
gen 17728
gen 17729
mp 17566 17567 17730
= 1158 6068
imp 17732 89
all 17733
imp 17734 89
+ 6073 323
= 255 17736
imp 17737 89
all 17738
imp 17739 89
imp 17740 89
imp 17735 17741
imp 17742 89
= 1224 6083
imp 17744 89
all 17745
imp 17746 89
+ 6088 349
= 142 17748
imp 17749 89
all 17750
imp 17751 89
imp 17752 89
imp 17747 17753
imp 17754 89
imp 17755 6112
imp 17756 89
imp 17757 89
imp 17743 17758
imp 17759 89
imp 17760 89
imp 6065 17761
imp 17762 89
imp 17763 89
imp 294 17764
imp 17765 89
imp 17766 89
imp 279 17767
imp 17768 89
imp 17769 89
imp 264 17770
imp 17771 89
imp 17772 89
all 17773
imp 17774 89
imp 17775 89
all 17776
imp 17777 89
imp 17778 89
all 17779
imp 17780 89
imp 17781 89
all 17782
imp 17783 89
imp 17784 89
all 17785
imp 17786 89
imp 17787 89
all 17788
imp 17789 89
= 255 1754
imp 16593 1758
imp 17792 89
imp 17793 89
imp 17791 17794
imp 17795 89
imp 17796 89
= 255 1765
imp 3465 1769
imp 17799 89
imp 17800 89
imp 17798 17801
imp 17802 89
imp 17797 17803
imp 17804 89
imp 6240 17805
imp 17806 89
imp 17807 89
all 17808
imp 17809 89
imp 17810 89
all 17811
imp 17812 89
imp 17813 89
all 17814
imp 17815 89
imp 17790 17816
= 1141 6267
imp 17818 89
all 17819
imp 17820 89
+ 6272 330
= 255 17822
imp 17823 89
all 17824
imp 17825 89
imp 17826 89
imp 17821 17827
imp 17828 89
imp 17829 6314
imp 17830 89
imp 17831 89
imp 6264 17832
imp 17833 89
imp 17834 89
imp 294 17835
imp 17836 89
imp 17837 89
imp 279 17838
imp 17839 89
imp 17840 89
imp 264 17841
imp 17842 89
imp 17843 89
all 17844
imp 17845 89
imp 17846 89
all 17847
imp 17848 89
imp 17849 89
all 17850
imp 17851 89
imp 17852 89
all 17853
imp 17854 89
imp 17855 89
all 17856
imp 17857 89
imp 17858 89
all 17859
imp 17860 89
imp 3463 1761
imp 17862 89
imp 17863 89
imp 3473 1772
imp 17865 89
imp 17864 17866
imp 17867 89
imp 6439 17868
imp 17869 89
imp 17870 89
all 17871
imp 17872 89
imp 17873 89
all 17874
imp 17875 89
imp 17876 89
all 17877
imp 17878 89
imp 17861 17879
all 17880
spec 6559 17 6560
spec 17881 5 17882
spec 17817 1 17883
mp 1681 17884 2443
all 12815
imp 17886 89
imp 852 17887
imp 17888 89
imp 17889 89
imp 719 17890
imp 17891 89
imp 17892 89
imp 1823 17893
imp 17894 89
= 255 3951
imp 2394 3955
imp 17897 89
imp 17898 89
imp 17896 17899
imp 17900 89
imp 17901 89
= 255 3962
= 248 18
imp 17904 3965
imp 17905 89
imp 17906 89
imp 17903 17907
imp 17908 89
imp 17902 17909
imp 17910 8599
imp 17372 17911
imp 586 17912
imp 852 17913
imp 719 17914
= 295 3974
imp 17916 3982
imp 17917 89
imp 17918 89
= 295 3986
imp 17920 3992
imp 17921 89
imp 17919 17922
imp 17923 8662
imp 17886 17924
imp 852 17925
imp 719 17926
imp 1823 17927
all 17928
imp 8588 1828
all 17930
imp 4027 1842
imp 17931 17932
imp 719 17933
imp 1819 17934
imp 4006 17935
all 17936
all 17937
all 17938
imp 4050 1842
imp 1830 17940
imp 719 17941
imp 1823 17942
imp 4040 17943
all 17944
all 17945
all 17946
all 17947
spec 1852 17 2443
spec 17948 5 17949
spec 17939 1 17950
spec 1849 248 17951
spec 17929 142 17952
spec 17915 127 17953
mp 852 17954 2443
mp 586 17955 2443
mp 590 17956 2443
mp 1833 17957 2443
mp 1775 17958 2443
intro 17959
mp 1833 17960 4169
intro 17961
mp 590 17962 4177
intro 17963
mp 1836 17964 4185
intro 17965
mp 586 17966 4193
intro 17967
mp 1839 17968 4201
intro 17969
mp 852 17970 4209
intro 17971
spec 8481 17 2443
spec 8478 5 17973
spec 8432 1 17974
mp 1753 17975 2443
mp 1842 17972 17976
intro 17977
mp 1775 2443 2443
intro 17979
intro 17980
mp 1777 2443 17981
intro 17982
dne 17983
mp 1775 17978 17984
intro 17985
mp 1777 2443 8757
intro 17987
dne 17988
mp 1753 17986 17989
intro 17990
mp 1778 17991 2443
mp 6603 2443 17992
intro 17993
gen 17994
mp 1780 2443 17995
intro 17996
dne 17997
mp 17895 2443 17998
intro 17999
gen 18000
mp 1783 2443 18001
intro 18002
dne 18003
mp 17381 2443 18004
intro 18005
gen 18006
mp 1786 17885 18007
intro 18008
dne 18009
intro 18010
gen 18011
gen 18012
gen 18013
intro 18014
gen 18015
mp 17562 17731 18016
mp 1951 17556 18017
intro 18018
= 577 4046
imp 18020 89
all 18021
imp 18022 89
imp 18023 17580
imp 18024 89
= 577 6671
imp 18026 89
all 18027
imp 18028 89
= 59 6712
imp 18030 89
all 18031
imp 18032 89
imp 18033 1831
all 18034
imp 18035 89
imp 590 18036
imp 18037 89
imp 18038 89
imp 18029 18039
imp 18040 89
imp 18041 89
imp 18023 18042
imp 18043 89
= 577 6626
imp 18045 89
all 18046
imp 18047 89
= 59 6671
imp 18049 89
all 18050
imp 18051 89
imp 18052 1828
all 18053
imp 18054 89
imp 719 18055
imp 18056 89
imp 18057 89
imp 18048 18058
imp 18059 89
= 577 4019
imp 18061 89
all 18062
imp 18063 89
imp 590 590
imp 17573 18065
spec 16763 51 16764
spec 18066 419 18067
= 51 51
imp 4144 590
spec 125 51 2443
spec 18070 51 18071
mp 18069 18072 15938
mp 17573 18068 18073
+ 11131 1
= 18075 4019
imp 18076 89
all 18077
imp 18078 89
= 577 11131
imp 18080 89
all 18081
imp 18082 89
s 4041
= 577 18084
imp 18085 89
all 18086
imp 18087 89
+ 18084 1
= 18089 5
imp 18090 89
all 18091
imp 18092 89
imp 18093 590
imp 18088 18094
spec 16763 11130 16764
spec 18095 419 18096
spec 581 407 2443
mp 18083 18097 18098
= 11130 419
imp 11132 18093
spec 125 11130 2443
spec 18101 419 18102
mp 18100 18103 11251
mp 18079 18099 18104
mp 18064 18074 18105
mp 18064 2443 18106
= 10006 6626
imp 18108 89
all 18109
imp 18110 89
imp 10090 590
imp 1819 18112
spec 16763 142 16764
spec 18113 410 18114
mp 1823 18115 2443
spec 18109 127 2443
mp 10620 18117 10120
intro 18118
mp 18111 18116 18119
mp 18048 2443 18120
imp 1827 1551
imp 8588 18122
spec 18123 1 2443
= 70 10605
imp 18125 89
all 18126
imp 18127 89
= 70 295
imp 18129 89
all 18130
imp 18131 89
imp 18128 18132
imp 1565 18133
spec 1814 1 2443
spec 1813 248 18135
spec 18134 142 18136
mp 727 18137 2443
mp 18052 18138 2443
mp 1827 18124 18139
mp 727 18140 2443
intro 18141
intro 18142
gen 18143
mp 18054 8497 18144
intro 18145
mp 18057 18121 18146
intro 18147
mp 18060 18107 18148
intro 18149
subst 18044 127 1 10749 18150
subst 18025 410 5 10628 18151
subst 17569 419 17 9571 18152
intro 18153
mp 422 18154 9585
intro 18155
mp 421 18156 9593
intro 18157
mp 425 18158 9601
intro 18159
mp 420 18160 9609
intro 18161
mp 428 18162 9612
mp 1842 2443 18163
intro 18164
= 577 4041
imp 18166 89
all 18167
imp 18168 89
imp 18169 17580
imp 18170 89
imp 18169 8597
imp 18172 89
imp 18052 1551
imp 1827 18174
all 18175
imp 18176 89
imp 18048 18177
imp 18178 89
imp 18179 89
imp 1823 18180
imp 18181 89
= 577 4007
imp 18183 89
all 18184
imp 18185 89
= 577 2248
imp 18187 89
all 18188
imp 18189 89
imp 590 18190
imp 2047 18191
spec 597 246 2443
spec 18192 248 18193
mp 2047 18194 11443
mp 1819 18195 2443
mp 18186 2443 18196
mp 1827 18124 2443
imp 18128 1565
imp 18132 18199
spec 1809 1 2443
spec 1808 248 18201
spec 18200 142 18202
mp 1827 18203 2443
mp 18052 18204 2443
mp 727 18198 18205
intro 18206
intro 18207
gen 18208
mp 18176 18121 18209
intro 18210
mp 18179 8513 18211
intro 18212
mp 18182 18197 18213
intro 18214
subst 18173 410 1 10133 18215
subst 18171 142 5 10837 18216
subst 17569 407 17 10652 18217
intro 18218
mp 411 18219 10150
intro 18220
mp 409 18221 10158
intro 18222
mp 414 18223 10166
intro 18224
mp 408 18225 10174
intro 18226
mp 417 18227 2443
mp 1842 2443 18228
intro 18229
mp 418 18165 18230
intro 18231
dne 18232
intro 18233
intro 18234
intro 18235
intro 18236
intro 18237
gen 18238
gen 18239
gen 18240
gen 18241
gen 18242
gen 18243
mp 1853 18019 18244
intro 18245
= 599 12573
imp 18247 89
all 18248
imp 18249 89
imp 14351 89
= 14344 18
imp 18252 89
all 18253
imp 18254 89
= 14344 5
imp 18256 89
all 18257
imp 18258 89
imp 18255 18259
imp 18251 18260
= 14352 17
imp 18262 89
all 18263
imp 18264 89
= 14352 18
imp 18266 89
all 18267
imp 18268 89
= 14352 5
imp 18270 89
all 18271
imp 18272 89
imp 18269 18273
imp 18265 18274
all 18275
spec 1809 17 2443
spec 18276 1 18277
spec 18261 5 18278
mp 1805 18279 2443
subst 18259 8 13 12632 2443
mp 18250 18280 18281
intro 18282
intro 18283
gen 18284
gen 18285
gen 18286
mp 1815 18246 18287
intro 18288
= 14352 127
imp 18290 89
all 18291
imp 18292 89
= 12653 142
imp 18294 89
all 18295
imp 18296 89
= 14384 5
imp 18298 89
all 18299
imp 18300 89
spec 102 142 2443
subst 18301 0 17 15875 18302
intro 18303
= 128 0
imp 18305 89
all 18306
imp 18307 89
spec 1796 17 2443
= 12729 9993
imp 18310 89
all 18311
imp 18312 89
+ 12756 1
= 18314 13591
imp 18315 89
all 18316
imp 18317 89
= 143 0
imp 18319 89
all 18320
imp 18321 89
imp 18318 18322
+ 834 1
= 18324 18
imp 18325 89
all 18326
imp 18327 89
= 10006 17
imp 18329 89
all 18330
imp 18331 89
imp 18328 18332
all 18333
spec 181 17 2443
spec 18334 0 18335
spec 18323 127 18336
= 12653 9993
imp 18338 89
all 18339
imp 18340 89
= 12729 410
imp 18342 89
all 18343
imp 18344 89
= 10043 5
imp 18346 89
all 18347
imp 18348 89
imp 9939 18349
imp 10047 18350
= 10057 17
imp 18352 89
all 18353
imp 18354 89
imp 123 10061
imp 18355 18356
all 18357
spec 140 12576 2443
spec 18358 3977 18359
spec 18351 10526 18360
= 12576 3977
= 10078 1
imp 18363 18349
spec 125 12576 2443
spec 18364 3977 18365
spec 10540 17 10541
refl 3977
law 18368
subst 411 3977 12576 18367 18369
mp 18362 18366 18370
mp 18345 18361 18371
= 143 9993
imp 18373 89
all 18374
imp 18375 89
= 9935 248
imp 18377 89
all 18378
imp 18379 89
imp 10598 9939
imp 18380 18381
= 9948 17
imp 18383 89
all 18384
imp 18385 89
imp 123 9952
imp 18386 18387
all 18388
spec 140 3977 2443
spec 18389 127 18390
spec 18382 10526 18391
mp 18297 18392 2443
= 127 10526
imp 7777 10598
spec 125 127 2443
spec 18395 10526 18396
= 1 9993
refl 10526
law 18399
subst 18398 10526 127 10560 18400
mp 18394 18397 18401
mp 18376 18393 18402
mp 18341 18372 18403
mp 18313 18337 18404
mp 18308 18309 18405
mp 1970 18304 18406
intro 18407
= 16565 142
imp 18409 89
all 18410
imp 18411 89
= 12653 14364
imp 18413 89
all 18414
imp 18415 89
* 255 17
= 9935 18417
imp 18418 89
all 18419
imp 18420 89
+ 18417 1
= 18422 5
imp 18423 89
all 18424
imp 18425 89
imp 18426 9939
imp 18421 18427
spec 18389 14344 18390
spec 18428 127 18429
= 3977 14344
imp 10126 9939
spec 125 3977 2443
spec 18432 14344 18433
= 1 14364
refl 14344
law 18436
subst 18435 14344 3977 2443 18437
mp 18431 18434 18438
mp 18416 18430 18439
= 16396 142
imp 18441 89
all 18442
imp 18443 89
= 16565 14363
imp 18445 89
all 18446
imp 18447 89
* 255 127
= 18422 18449
imp 18450 89
all 18451
imp 18452 89
+ 18449 1
= 18454 5
imp 18455 89
all 18456
imp 18457 89
imp 18458 18426
imp 18453 18459
* 295 127
+ 18461 1
= 18462 17
imp 18463 89
all 18464
imp 18465 89
= 18462 5
imp 18467 89
all 18468
imp 18469 89
imp 123 18470
imp 18466 18471
all 18472
spec 140 14344 2443
spec 18473 2083 18474
spec 18460 127 18475
= 18422 14383
imp 18477 89
all 18478
imp 18479 89
imp 123 18480
imp 11070 18481
= 10225 295
imp 18483 89
all 18484
imp 18485 89
* 295 17
+ 18487 1
= 18488 16609
imp 18489 89
all 18490
imp 18491 89
imp 123 18492
imp 18486 18493
all 18494
* 342 17
+ 18496 1
= 18497 163
imp 18498 89
all 18499
imp 18500 89
imp 123 18501
imp 3917 18502
all 18503
all 18504
spec 172 142 2443
spec 18505 142 18506
spec 18495 1 18507
spec 18482 5 18508
mp 10085 18509 10109
imp 633 625
spec 221 5 2443
spec 18511 1 18512
mp 215 18513 2443
mp 219 18510 18514
mp 18448 18476 18515
= 2083 127
= 14363 1
imp 18518 18458
spec 125 2083 2443
spec 18519 127 18520
mp 18517 18521 2443
mp 18444 18516 18522
mp 18412 18440 18523
mp 18297 18408 18524
mp 18293 2443 18525
intro 18526
= 14384 142
imp 18528 89
all 18529
imp 18530 89
spec 18529 1 2443
+ 142 14352
= 18533 410
+ 1 14383
= 18535 10539
= 14383 142
imp 18536 18537
+ 1 18487
= 18539 13
= 18487 5
imp 18540 18541
all 18542
spec 46 14352 2443
spec 18543 127 18544
spec 18538 142 18545
+ 248 14383
= 18547 1
+ 18449 14383
= 18549 1
* 255 150
= 18551 1
= 18551 14384
refl 14379
law 18554
subst 18553 25 5 2443 18555
subst 18552 14364 410 2443 18556
= 1 18551
* 255 128
+ 18449 14384
= 18559 18560
* 295 8
+ 16609 11469
= 18562 18563
all 18564
spec 74 248 2443
spec 18565 17 18566
spec 18561 1 18567
subst 18558 14379 14380 18568 18555
subst 18550 14379 410 18557 18569
= 18547 18535
= 1 18449
refl 14363
law 18573
subst 18572 14363 142 2443 18574
refl 18533
law 18576
subst 18571 142 14363 18575 18577
subst 18548 14380 410 18570 18578
mp 18534 18546 18579
mp 18290 18532 18580
intro 18581
mp 18531 2443 18582
intro 18583
gen 18584
mp 122 2443 18585
intro 18586
dne 18587
mp 18293 2443 18588
intro 18589
mp 215 18527 18590
intro 18591
dne 18592
mp 18293 2443 18593
intro 18594
gen 18595
mp 14347 2443 18596
intro 18597
dne 18598
mp 18251 2443 18599
intro 18600
gen 18601
mp 602 2443 18602
intro 18603
dne 18604
intro 18605
intro 18606
gen 18607
gen 18608
gen 18609
mp 1810 18289 18610
intro 18611
spec 228 0 17012
mp 1795 18613 2443
mp 112 18614 3343
intro 18615
gen 18616
mp 1797 18612 18617
intro 18618
imp 1767 89
imp 16593 18620
imp 18621 89
imp 18622 89
imp 17791 18623
imp 18624 89
imp 18625 89
imp 3465 7778
imp 18627 89
imp 18628 89
imp 17798 18629
imp 18630 89
imp 18626 18631
imp 18632 89
imp 6240 18633
imp 18634 89
imp 18635 89
all 18636
imp 18637 89
imp 18638 89
all 18639
imp 18640 89
imp 18641 89
all 18642
imp 18643 89
imp 6439 3481
imp 18645 89
imp 18646 89
all 18647
imp 18648 89
imp 18649 89
all 18650
imp 18651 89
imp 18652 89
all 18653
imp 18654 89
imp 3474 89
imp 2305 18656
imp 18657 89
imp 18658 89
imp 3658 18659
imp 18660 89
imp 18661 89
imp 3666 2353
imp 18663 89
imp 18664 89
imp 3665 18665
imp 18666 89
imp 18662 18667
imp 18668 89
imp 6545 18669
imp 18670 89
imp 18671 89
all 18672
imp 18673 89
imp 18674 89
all 18675
imp 18676 89
imp 18677 89
all 18678
imp 18679 89
imp 8941 89
imp 5233 89
imp 5215 89
imp 5522 18683
imp 18684 89
imp 18685 89
imp 5521 18686
imp 18687 89
imp 18688 89
imp 5530 9338
imp 18690 89
imp 18691 89
imp 5529 18692
imp 18693 89
imp 18689 18694
imp 18695 89
imp 5520 18696
imp 18697 89
imp 18698 89
all 18699
imp 18700 89
imp 18701 89
all 18702
imp 18703 89
imp 18704 89
all 18705
imp 18706 89
* 1140 255
s 18708
= 7 18709
imp 18710 89
all 18711
imp 18712 89
* 1 18709
+ 18714 5
= 295 18715
imp 18716 89
all 18717
imp 18718 89
imp 18719 89
imp 18713 18720
imp 18721 89
imp 18722 89
all 18723
imp 1051 89
all 18725
imp 18726 89
= 349 678
imp 18728 89
all 18729
imp 18730 89
imp 18731 89
imp 667 18732
imp 18733 89
imp 18734 89
all 18735
imp 18736 89
all 18737
spec 695 248 2443
spec 18738 142 18739
spec 18727 349 18740
imp 5530 89
imp 11362 18742
imp 18743 89
imp 18744 89
imp 5740 18745
imp 18746 89
imp 18747 89
= 330 8
imp 4143 89
imp 18749 18750
imp 18751 89
imp 18752 89
imp 5744 18753
imp 18754 89
imp 18748 18755
imp 18756 89
imp 5739 18757
imp 18758 89
imp 18759 89
all 18760
imp 18761 89
imp 18762 89
all 18763
imp 18764 89
imp 18765 89
all 18766
imp 18767 89
= 7 3057
imp 18769 89
all 18770
imp 18771 89
+ 3062 5
= 255 18773
imp 18774 89
all 18775
imp 18776 89
imp 18777 89
imp 18772 18778
imp 18779 89
imp 18780 89
all 18781
imp 885 89
all 18783
imp 18784 89
= 342 678
imp 18786 89
all 18787
imp 18788 89
imp 18789 89
imp 667 18790
imp 18791 89
imp 18792 89
all 18793
imp 18794 89
all 18795
spec 695 142 2443
spec 18796 127 18797
spec 18785 323 18798
= 311 1754
imp 18749 89
imp 11300 18801
imp 18802 89
imp 18803 89
imp 18800 18804
imp 18805 89
imp 18806 89
= 311 1765
= 304 8
imp 10836 89
imp 18809 18810
imp 18811 89
imp 18812 89
imp 18808 18813
imp 18814 89
imp 18807 18815
imp 18816 89
imp 5952 18817
imp 18818 89
imp 18819 89
all 18820
imp 18821 89
imp 18822 89
all 18823
imp 18824 89
imp 18825 89
all 18826
imp 18827 89
* 1124 142
s 18829
= 7 18830
imp 18831 89
all 18832
imp 18833 89
* 1 18830
+ 18835 5
= 248 18836
imp 18837 89
all 18838
imp 18839 89
imp 18840 89
imp 18834 18841
imp 18842 89
imp 18843 89
all 18844
= 7 740
imp 18846 89
all 18847
imp 18848 89
* 1 740
+ 18850 5
= 255 18851
imp 18852 89
all 18853
imp 18854 89
imp 18855 89
imp 18849 18856
imp 18857 89
imp 18858 89
all 18859
imp 18860 89
= 295 678
imp 18862 89
all 18863
imp 18864 89
imp 18865 89
imp 667 18866
imp 18867 89
imp 18868 89
all 18869
imp 18870 89
all 18871
spec 695 127 2443
spec 18872 17 18873
spec 18861 330 18874
= 1224 7659
imp 18876 89
all 18877
imp 18878 89
+ 7664 349
= 255 18880
imp 18881 89
all 18882
imp 18883 89
imp 18884 89
imp 18879 18885
imp 18886 89
= 1242 7674
imp 18888 89
all 18889
imp 18890 89
+ 7679 342
= 142 18892
imp 18893 89
all 18894
imp 18895 89
imp 18896 89
imp 18891 18897
imp 18898 89
imp 18899 8549
imp 18900 89
imp 18901 89
imp 18887 18902
imp 18903 89
imp 18904 89
imp 7657 18905
imp 18906 89
imp 18907 89
imp 294 18908
imp 18909 89
imp 18910 89
imp 279 18911
imp 18912 89
imp 18913 89
imp 264 18914
imp 18915 89
imp 18916 89
all 18917
imp 18918 89
imp 18919 89
all 18920
imp 18921 89
imp 18922 89
all 18923
imp 18924 89
imp 18925 89
all 18926
imp 18927 89
imp 18928 89
all 18929
imp 18930 89
imp 18931 89
all 18932
imp 18933 89
= 480 1754
= 311 5
imp 18809 89
imp 18936 18937
imp 18938 89
imp 18939 89
imp 18935 18940
imp 18941 89
imp 18942 89
= 480 1765
= 311 8
imp 18945 6661
imp 18946 89
imp 18947 89
imp 18944 18948
imp 18949 89
imp 18943 18950
imp 18951 89
imp 18934 18952
imp 18953 89
imp 18954 89
all 18955
imp 18956 89
imp 18957 89
all 18958
imp 18959 89
imp 18960 89
all 18961
imp 18962 89
= 1141 5873
imp 18964 89
all 18965
imp 18966 89
+ 5878 330
= 255 18968
imp 18969 89
all 18970
imp 18971 89
imp 18972 89
imp 18967 18973
imp 18974 89
imp 18975 5920
imp 18976 89
imp 18977 89
imp 5869 18978
imp 18979 89
imp 18980 89
imp 294 18981
imp 18982 89
imp 18983 89
imp 279 18984
imp 18985 89
imp 18986 89
imp 264 18987
imp 18988 89
imp 18989 89
all 18990
imp 18991 89
imp 18992 89
all 18993
imp 18994 89
imp 18995 89
all 18996
imp 18997 89
imp 18998 89
all 18999
imp 19000 89
imp 19001 89
all 19002
imp 19003 89
imp 19004 89
all 19005
imp 19006 89
= 311 3974
imp 19008 18804
imp 19009 89
imp 19010 89
= 311 3986
imp 19012 18813
imp 19013 89
imp 19011 19014
imp 19015 89
imp 19007 19016
imp 19017 89
imp 19018 89
all 19019
imp 19020 89
imp 19021 89
all 19022
imp 19023 89
spec 18961 17 2443
= 1158 5660
imp 19026 89
all 19027
imp 19028 89
+ 5665 323
= 255 19030
imp 19031 89
all 19032
imp 19033 89
imp 19034 89
imp 19029 19035
imp 19036 89
= 1224 5675
imp 19038 89
all 19039
imp 19040 89
+ 5680 349
= 142 19042
imp 19043 89
all 19044
imp 19045 89
imp 19046 89
imp 19041 19047
imp 19048 89
imp 19049 5704
imp 19050 89
imp 19051 89
imp 19037 19052
imp 19053 89
imp 19054 89
imp 5658 19055
imp 19056 89
imp 19057 89
imp 294 19058
imp 19059 89
imp 19060 89
imp 279 19061
imp 19062 89
imp 19063 89
imp 264 19064
imp 19065 89
imp 19066 89
all 19067
imp 19068 89
imp 19069 89
all 19070
imp 19071 89
imp 19072 89
all 19073
imp 19074 89
imp 19075 89
all 19076
imp 19077 89
imp 19078 89
all 19079
imp 19080 89
imp 19081 89
all 19082
imp 19083 89
= 304 3951
= 323 25
imp 19086 89
imp 3137 19087
imp 19088 89
imp 19089 89
imp 19085 19090
imp 19091 89
imp 19092 89
= 304 3962
= 330 25
imp 19095 18750
imp 19096 89
imp 19097 89
imp 19094 19098
imp 19099 89
imp 19093 19100
imp 19101 89
imp 19084 19102
imp 19103 89
imp 19104 89
all 19105
imp 19106 89
spec 19022 5 2443
spec 19105 1 2443
= 480 257
imp 19110 89
all 19111
imp 19112 89
imp 19113 89
imp 254 19114
imp 19115 89
= 5870 313
imp 19117 89
all 19118
imp 19119 89
imp 19120 89
imp 310 19121
imp 19122 89
= 5870 369
imp 19124 89
all 19125
imp 19126 89
imp 19127 89
imp 367 19128
imp 19129 89
imp 19130 431
imp 358 19131
imp 339 19132
imp 19123 19133
imp 5115 19134
all 19135
all 19136
all 19137
all 19138
all 19139
all 19140
all 19141
= 1242 5125
imp 19143 89
all 19144
imp 19145 89
+ 5130 342
= 480 19147
imp 19148 89
all 19149
imp 19150 89
imp 19151 89
imp 19146 19152
imp 19153 89
= 297 5140
imp 19155 89
all 19156
imp 19157 89
+ 5145 295
= 142 19159
imp 19160 89
all 19161
imp 19162 89
imp 19163 89
imp 19158 19164
imp 19165 89
= 303 5155
imp 19167 89
all 19168
imp 19169 89
+ 5160 255
= 17 19171
imp 19172 89
all 19173
imp 19174 89
imp 19175 89
imp 19170 19176
imp 19177 89
imp 19178 89
imp 19166 19179
imp 19180 89
imp 19181 89
imp 19154 19182
imp 19183 89
imp 19184 89
imp 19142 19185
imp 19186 89
imp 19187 89
imp 294 19188
imp 19189 89
imp 19190 89
imp 279 19191
imp 19192 89
imp 19193 89
imp 19116 19194
imp 19195 89
imp 19196 89
all 19197
imp 19198 89
imp 19199 89
all 19200
imp 19201 89
imp 19202 89
all 19203
imp 19204 89
imp 19205 89
all 19206
imp 19207 89
imp 19208 89
all 19209
imp 19210 89
spec 5518 342 2443
s 11668
= 247 19213
imp 19214 89
all 19215
imp 19216 89
* 1 19213
+ 19218 51
= 311 19219
imp 19220 89
all 19221
imp 19222 89
imp 19223 89
imp 19217 19224
imp 19225 89
* 296 3041
s 19227
= 303 19228
imp 19229 89
all 19230
imp 19231 89
* 1 19228
+ 19233 255
= 1109 19234
imp 19235 89
all 19236
imp 19237 89
imp 19238 89
imp 19232 19239
imp 19240 89
* 361 3041
s 19242
= 360 19243
imp 19244 89
all 19245
imp 19246 89
* 1 19243
+ 19248 127
= 1109 19249
imp 19250 89
all 19251
imp 19252 89
imp 19253 89
imp 19247 19254
imp 19255 89
imp 19256 431
imp 358 19257
imp 339 19258
imp 19241 19259
imp 8828 19260
all 19261
all 19262
all 19263
all 19264
all 19265
all 19266
all 19267
* 1587 304
s 19269
= 297 19270
imp 19271 89
all 19272
imp 19273 89
* 1 19270
+ 19275 295
= 311 19276
imp 19277 89
all 19278
imp 19279 89
imp 19280 89
imp 19274 19281
imp 19282 89
= 303 8853
imp 19284 89
all 19285
imp 19286 89
+ 8858 255
= 142 19288
imp 19289 89
all 19290
imp 19291 89
imp 19292 89
imp 19287 19293
imp 19294 89
= 322 8868
imp 19296 89
all 19297
imp 19298 89
+ 8873 248
= 17 19300
imp 19301 89
all 19302
imp 19303 89
imp 19304 89
imp 19299 19305
imp 19306 89
imp 19307 89
imp 19295 19308
imp 19309 89
imp 19310 89
imp 19283 19311
imp 19312 89
imp 19313 89
imp 19268 19314
imp 19315 89
imp 19316 89
imp 294 19317
imp 19318 89
imp 19319 89
imp 279 19320
imp 19321 89
imp 19322 89
imp 19226 19323
imp 19324 89
imp 19325 89
all 19326
imp 19327 89
imp 19328 89
all 19329
imp 19330 89
imp 19331 89
all 19332
imp 19333 89
imp 19334 89
all 19335
imp 19336 89
spec 19209 295 2443
* 51 330
s 19339
= 247 19340
imp 19341 89
all 19342
imp 19343 89
* 1 19340
+ 19345 51
= 304 19346
imp 19347 89
all 19348
imp 19349 89
imp 19350 89
imp 19344 19351
imp 19352 89
= 323 272
imp 19354 89
all 19355
imp 19356 89
imp 19357 89
imp 270 19358
imp 19359 89
* 296 2931
s 19361
= 303 19362
imp 19363 89
all 19364
imp 19365 89
* 1 19362
+ 19367 255
= 3041 19368
imp 19369 89
all 19370
imp 19371 89
imp 19372 89
imp 19366 19373
imp 19374 89
= 1586 332
imp 19376 89
all 19377
imp 19378 89
imp 19379 89
imp 329 19380
imp 19381 89
* 361 2931
s 19383
= 360 19384
imp 19385 89
all 19386
imp 19387 89
* 1 19384
+ 19389 127
= 3041 19390
imp 19391 89
all 19392
imp 19393 89
imp 19394 89
imp 19388 19395
imp 19396 89
= 1586 384
imp 19398 89
all 19399
imp 19400 89
imp 19401 89
imp 382 19402
imp 19403 89
imp 19404 430
imp 19397 19405
imp 358 19406
imp 19382 19407
imp 19375 19408
imp 6456 19409
all 19410
all 19411
all 19412
all 19413
all 19414
all 19415
all 19416
* 2841 330
s 19418
= 303 19419
imp 19420 89
all 19421
imp 19422 89
* 1 19419
+ 19424 255
= 304 19425
imp 19426 89
all 19427
imp 19428 89
imp 19429 89
imp 19423 19430
imp 19431 89
= 322 6481
imp 19433 89
all 19434
imp 19435 89
+ 6486 248
= 323 19437
imp 19438 89
all 19439
imp 19440 89
imp 19441 89
imp 19436 19442
imp 19443 89
= 341 6496
imp 19445 89
all 19446
imp 19447 89
+ 6501 142
= 17 19449
imp 19450 89
all 19451
imp 19452 89
imp 19453 89
imp 19448 19454
imp 19455 89
imp 19456 89
imp 19444 19457
imp 19458 89
imp 19459 89
imp 19432 19460
imp 19461 89
imp 19462 89
imp 19417 19463
imp 19464 89
imp 19465 89
imp 294 19466
imp 19467 89
imp 19468 89
imp 19360 19469
imp 19470 89
imp 19471 89
imp 19353 19472
imp 19473 89
imp 19474 89
all 19475
imp 19476 89
imp 19477 89
all 19478
imp 19479 89
imp 19480 89
all 19481
imp 19482 89
spec 19335 255 2443
* 51 323
s 19485
= 247 19486
imp 19487 89
all 19488
imp 19489 89
* 1 19486
+ 19491 51
= 330 19492
imp 19493 89
all 19494
imp 19495 89
imp 19496 89
imp 19490 19497
imp 19498 89
= 247 11051
imp 19500 89
all 19501
imp 19502 89
* 1 11051
+ 19504 51
= 349 19505
imp 19506 89
all 19507
imp 19508 89
imp 19509 89
imp 19503 19510
imp 19511 89
* 296 1586
s 19513
= 303 19514
imp 19515 89
all 19516
imp 19517 89
* 1 19514
+ 19519 255
= 2931 19520
imp 19521 89
all 19522
imp 19523 89
imp 19524 89
imp 19518 19525
imp 19526 89
* 296 2529
s 19528
= 322 19529
imp 19530 89
all 19531
imp 19532 89
* 1 19529
+ 19534 248
= 2700 19535
imp 19536 89
all 19537
imp 19538 89
imp 19539 89
imp 19533 19540
imp 19541 89
* 361 1586
s 19543
= 360 19544
imp 19545 89
all 19546
imp 19547 89
* 1 19544
+ 19549 127
= 2931 19550
imp 19551 89
all 19552
imp 19553 89
imp 19554 89
imp 19548 19555
imp 19556 89
* 361 2529
s 19558
= 184 19559
imp 19560 89
all 19561
imp 19562 89
* 1 19559
+ 19564 17
= 2700 19565
imp 19566 89
all 19567
imp 19568 89
imp 19569 89
imp 19563 19570
imp 19571 89
imp 19572 430
imp 19557 19573
imp 358 19574
imp 19542 19575
imp 19527 19576
imp 6350 19577
all 19578
all 19579
all 19580
all 19581
all 19582
all 19583
all 19584
* 2713 323
s 19586
= 322 19587
imp 19588 89
all 19589
imp 19590 89
* 1 19587
+ 19592 248
= 330 19593
imp 19594 89
all 19595
imp 19596 89
imp 19597 89
imp 19591 19598
imp 19599 89
* 2713 342
s 19601
= 341 19602
imp 19603 89
all 19604
imp 19605 89
* 1 19602
+ 19607 142
= 349 19608
imp 19609 89
all 19610
imp 19611 89
imp 19612 89
imp 19606 19613
imp 19614 89
= 360 6390
imp 19616 89
all 19617
imp 19618 89
+ 6395 127
= 17 19620
imp 19621 89
all 19622
imp 19623 89
imp 19624 89
imp 19619 19625
imp 19626 89
imp 19627 89
imp 19615 19628
imp 19629 89
imp 19630 89
imp 19600 19631
imp 19632 89
imp 19633 89
imp 19585 19634
imp 19635 89
imp 19636 89
imp 294 19637
imp 19638 89
imp 19639 89
imp 19512 19640
imp 19641 89
imp 19642 89
imp 19499 19643
imp 19644 89
imp 19645 89
all 19646
imp 19647 89
imp 19648 89
all 19649
imp 19650 89
spec 19481 248 2443
* 51 349
s 19653
= 247 19654
imp 19655 89
all 19656
imp 19657 89
* 1 19654
+ 19659 51
= 323 19660
imp 19661 89
all 19662
imp 19663 89
imp 19664 89
imp 19658 19665
imp 19666 89
= 247 10985
imp 19668 89
all 19669
imp 19670 89
* 1 10985
+ 19672 51
= 342 19673
imp 19674 89
all 19675
imp 19676 89
imp 19677 89
imp 19671 19678
imp 19679 89
= 255 287
imp 19681 89
all 19682
imp 19683 89
imp 19684 89
imp 285 19685
imp 19686 89
* 296 2700
s 19688
= 303 19689
imp 19690 89
all 19691
imp 19692 89
* 1 19689
+ 19694 255
= 1586 19695
imp 19696 89
all 19697
imp 19698 89
imp 19699 89
imp 19693 19700
imp 19701 89
* 296 480
s 19703
= 322 19704
imp 19705 89
all 19706
imp 19707 89
* 1 19704
+ 19709 248
= 2529 19710
imp 19711 89
all 19712
imp 19713 89
imp 19714 89
imp 19708 19715
imp 19716 89
= 311 351
imp 19718 89
all 19719
imp 19720 89
imp 19721 89
imp 348 19722
imp 19723 89
* 361 2700
s 19725
= 360 19726
imp 19727 89
all 19728
imp 19729 89
* 1 19726
+ 19731 127
= 1586 19732
imp 19733 89
all 19734
imp 19735 89
imp 19736 89
imp 19730 19737
imp 19738 89
* 361 480
s 19740
= 184 19741
imp 19742 89
all 19743
imp 19744 89
* 1 19741
+ 19746 17
= 2529 19747
imp 19748 89
all 19749
imp 19750 89
imp 19751 89
imp 19745 19752
imp 19753 89
= 311 399
imp 19755 89
all 19756
imp 19757 89
imp 19758 89
imp 397 19759
imp 19760 89
imp 19761 429
imp 19754 19762
imp 19739 19763
imp 19724 19764
imp 19717 19765
imp 19702 19766
imp 6151 19767
all 19768
all 19769
all 19770
all 19771
all 19772
all 19773
all 19774
* 2542 349
s 19776
= 341 19777
imp 19778 89
all 19779
imp 19780 89
* 1 19777
+ 19782 142
= 323 19783
imp 19784 89
all 19785
imp 19786 89
imp 19787 89
imp 19781 19788
imp 19789 89
* 2542 295
s 19791
= 360 19792
imp 19793 89
all 19794
imp 19795 89
* 1 19792
+ 19797 127
= 342 19798
imp 19799 89
all 19800
imp 19801 89
imp 19802 89
imp 19796 19803
imp 19804 89
= 184 6191
imp 19806 89
all 19807
imp 19808 89
+ 6196 17
= 255 19810
imp 19811 89
all 19812
imp 19813 89
imp 19814 89
imp 19809 19815
imp 19816 89
imp 19817 89
imp 19805 19818
imp 19819 89
imp 19820 89
imp 19790 19821
imp 19822 89
imp 19823 89
imp 19775 19824
imp 19825 89
imp 19826 89
imp 19687 19827
imp 19828 89
imp 19829 89
imp 19680 19830
imp 19831 89
imp 19832 89
imp 19667 19833
imp 19834 89
imp 19835 89
all 19836
imp 19837 89
spec 19649 142 2443
= 247 10974
imp 19840 89
all 19841
imp 19842 89
* 1 10974
+ 19844 51
= 295 19845
imp 19846 89
all 19847
imp 19848 89
imp 19849 89
imp 19843 19850
imp 19851 89
= 247 14699
imp 19853 89
all 19854
imp 19855 89
* 1 14699
+ 19857 51
= 248 19858
imp 19859 89
all 19860
imp 19861 89
imp 19862 89
imp 19856 19863
imp 19864 89
= 303 19529
imp 19866 89
all 19867
imp 19868 89
+ 19534 255
= 2700 19870
imp 19871 89
all 19872
imp 19873 89
imp 19874 89
imp 19869 19875
imp 19876 89
* 296 311
s 19878
= 322 19879
imp 19880 89
all 19881
imp 19882 89
* 1 19879
+ 19884 248
= 480 19885
imp 19886 89
all 19887
imp 19888 89
imp 19889 89
imp 19883 19890
imp 19891 89
* 296 330
s 19893
= 341 19894
imp 19895 89
all 19896
imp 19897 89
* 1 19894
+ 19899 142
= 304 19900
imp 19901 89
all 19902
imp 19903 89
imp 19904 89
imp 19898 19905
imp 19906 89
= 360 19559
imp 19908 89
all 19909
imp 19910 89
+ 19564 127
= 2700 19912
imp 19913 89
all 19914
imp 19915 89
imp 19916 89
imp 19911 19917
imp 19918 89
* 361 311
s 19920
= 184 19921
imp 19922 89
all 19923
imp 19924 89
* 1 19921
+ 19926 17
= 480 19927
imp 19928 89
all 19929
imp 19930 89
imp 19931 89
imp 19925 19932
imp 19933 89
* 361 330
s 19935
= 7 19936
imp 19937 89
all 19938
imp 19939 89
* 1 19936
+ 19941 5
= 304 19942
imp 19943 89
all 19944
imp 19945 89
imp 19946 89
imp 19940 19947
imp 19948 89
imp 19949 429
imp 19934 19950
imp 19919 19951
imp 19907 19952
imp 19892 19953
imp 19877 19954
imp 1113 19955
all 19956
all 19957
all 19958
all 19959
all 19960
all 19961
all 19962
* 1124 342
s 19964
= 360 19965
imp 19966 89
all 19967
imp 19968 89
* 1 19965
+ 19970 127
= 349 19971
imp 19972 89
all 19973
imp 19974 89
imp 19975 89
imp 19969 19976
imp 19977 89
* 1124 255
s 19979
= 184 19980
imp 19981 89
all 19982
imp 19983 89
* 1 19980
+ 19985 17
= 295 19986
imp 19987 89
all 19988
imp 19989 89
imp 19990 89
imp 19984 19991
imp 19992 89
imp 19993 18844
imp 19994 89
imp 19995 89
imp 19978 19996
imp 19997 89
imp 19998 89
imp 19963 19999
imp 20000 89
imp 20001 89
imp 19865 20002
imp 20003 89
imp 20004 89
imp 19852 20005
imp 20006 89
imp 20007 89
imp 19512 20008
imp 20009 89
spec 19836 127 2443
mp 19512 2443 2443
mp 19852 2443 2443
mp 19865 2443 2443
= 1242 5871
imp 20015 89
all 20016
imp 20017 89
* 1241 2700
s 20019
= 297 20020
imp 20021 89
all 20022
imp 20023 89
* 1 20020
+ 20025 295
= 1586 20026
imp 20027 89
all 20028
imp 20029 89
imp 20030 89
imp 20024 20031
imp 20032 89
* 1241 480
s 20034
= 303 20035
imp 20036 89
all 20037
imp 20038 89
* 1 20035
+ 20040 255
= 2529 20041
imp 20042 89
all 20043
imp 20044 89
imp 20045 89
imp 20039 20046
imp 20047 89
* 1241 304
s 20049
= 322 20050
imp 20051 89
all 20052
imp 20053 89
* 1 20050
+ 20055 248
= 311 20056
imp 20057 89
all 20058
imp 20059 89
imp 20060 89
imp 20054 20061
imp 20062 89
* 3504 2700
s 20064
= 341 20065
imp 20066 89
all 20067
imp 20068 89
* 1 20065
+ 20070 142
= 1586 20071
imp 20072 89
all 20073
imp 20074 89
imp 20075 89
imp 20069 20076
imp 20077 89
* 3504 480
s 20079
= 360 20080
imp 20081 89
all 20082
imp 20083 89
* 1 20080
+ 20085 127
= 2529 20086
imp 20087 89
all 20088
imp 20089 89
imp 20090 89
imp 20084 20091
imp 20092 89
* 3504 304
s 20094
= 7 20095
imp 20096 89
all 20097
imp 20098 89
* 1 20095
+ 20100 5
= 311 20101
imp 20102 89
all 20103
imp 20104 89
imp 20105 89
imp 20099 20106
imp 20107 89
= 127 4007
= 17 248
imp 10117 89
imp 20110 20111
imp 20112 89
imp 20113 89
imp 20109 20114
imp 20115 89
imp 20116 89
= 127 4019
= 17 6626
imp 20119 13196
imp 20120 89
imp 20121 89
imp 20118 20122
imp 20123 89
imp 20117 20124
imp 20108 20125
imp 20093 20126
imp 20078 20127
imp 20063 20128
imp 20048 20129
imp 20033 20130
imp 20018 20131
= 1224 5235
imp 20133 89
all 20134
imp 20135 89
* 1223 1586
s 20137
= 1242 20138
imp 20139 89
all 20140
imp 20141 89
* 1 20138
+ 20143 342
= 2931 20144
imp 20145 89
all 20146
imp 20147 89
imp 20148 89
imp 20142 20149
imp 20150 89
* 1223 2529
s 20152
= 297 20153
imp 20154 89
all 20155
imp 20156 89
* 1 20153
+ 20158 295
= 2700 20159
imp 20160 89
all 20161
imp 20162 89
imp 20163 89
imp 20157 20164
imp 20165 89
* 1223 311
s 20167
= 303 20168
imp 20169 89
all 20170
imp 20171 89
* 1 20168
+ 20173 255
= 480 20174
imp 20175 89
all 20176
imp 20177 89
imp 20178 89
imp 20172 20179
imp 20180 89
* 3698 1586
s 20182
= 322 20183
imp 20184 89
all 20185
imp 20186 89
* 1 20183
+ 20188 248
= 2931 20189
imp 20190 89
all 20191
imp 20192 89
imp 20193 89
imp 20187 20194
imp 20195 89
* 3698 2529
s 20197
= 184 20198
imp 20199 89
all 20200
imp 20201 89
* 1 20198
+ 20203 17
= 2700 20204
imp 20205 89
all 20206
imp 20207 89
imp 20208 89
imp 20202 20209
imp 20210 89
* 3698 311
s 20212
= 7 20213
imp 20214 89
all 20215
imp 20216 89
* 1 20213
+ 20218 5
= 480 20219
imp 20220 89
all 20221
imp 20222 89
imp 20223 89
imp 20217 20224
imp 20225 89
= 142 4041
= 1 6671
imp 20228 89
imp 14031 20229
imp 20230 89
imp 20231 89
imp 20227 20232
imp 20233 89
imp 20234 89
= 142 4046
= 5 6671
imp 20237 13317
imp 20238 89
imp 20239 89
imp 20236 20240
imp 20241 89
imp 20235 20242
imp 20226 20243
imp 20211 20244
imp 20196 20245
imp 20181 20246
imp 20166 20247
imp 20151 20248
imp 20136 20249
all 20250
= 1158 5331
imp 20252 89
all 20253
imp 20254 89
* 1157 2931
s 20256
= 1224 20257
imp 20258 89
all 20259
imp 20260 89
* 1 20257
+ 20262 349
= 3041 20263
imp 20264 89
all 20265
imp 20266 89
imp 20267 89
imp 20261 20268
imp 20269 89
* 1157 2700
s 20271
= 1242 20272
imp 20273 89
all 20274
imp 20275 89
* 1 20272
+ 20277 342
= 1586 20278
imp 20279 89
all 20280
imp 20281 89
imp 20282 89
imp 20276 20283
imp 20284 89
* 1157 480
s 20286
= 297 20287
imp 20288 89
all 20289
imp 20290 89
* 1 20287
+ 20292 295
= 2529 20293
imp 20294 89
all 20295
imp 20296 89
imp 20297 89
imp 20291 20298
imp 20299 89
* 1600 2931
s 20301
= 360 20302
imp 20303 89
all 20304
imp 20305 89
* 1 20302
+ 20307 127
= 3041 20308
imp 20309 89
all 20310
imp 20311 89
imp 20312 89
imp 20306 20313
imp 20314 89
* 1600 2700
s 20316
= 184 20317
imp 20318 89
all 20319
imp 20320 89
* 1 20317
+ 20322 17
= 1586 20323
imp 20324 89
all 20325
imp 20326 89
imp 20327 89
imp 20321 20328
imp 20329 89
* 1600 480
s 20331
= 7 20332
imp 20333 89
all 20334
imp 20335 89
* 1 20332
+ 20337 5
= 2529 20338
imp 20339 89
all 20340
imp 20341 89
imp 20342 89
imp 20336 20343
imp 20344 89
= 1 6712
imp 20346 89
imp 14102 20347
imp 20348 89
imp 20349 89
imp 15312 20350
imp 20351 89
imp 20352 89
= 5 6712
imp 16436 89
imp 20354 20355
imp 20356 89
imp 20357 89
imp 15316 20358
imp 20359 89
imp 20353 20360
imp 20345 20361
imp 20330 20362
imp 20315 20363
imp 20300 20364
imp 20285 20365
imp 20270 20366
imp 20255 20367
all 20368
all 20369
= 1141 5551
imp 20371 89
all 20372
imp 20373 89
* 1140 3041
s 20375
= 1158 20376
imp 20377 89
all 20378
imp 20379 89
* 1 20376
+ 20381 323
= 1109 20382
imp 20383 89
all 20384
imp 20385 89
imp 20386 89
imp 20380 20387
imp 20388 89
* 1140 1586
s 20390
= 1224 20391
imp 20392 89
all 20393
imp 20394 89
* 1 20391
+ 20396 349
= 2931 20397
imp 20398 89
all 20399
imp 20400 89
imp 20401 89
imp 20395 20402
imp 20403 89
* 1140 2529
s 20405
= 341 20406
imp 20407 89
all 20408
imp 20409 89
* 1 20406
+ 20411 142
= 2700 20412
imp 20413 89
all 20414
imp 20415 89
imp 20416 89
imp 20410 20417
imp 20418 89
* 6066 3041
s 20420
= 360 20421
imp 20422 89
all 20423
imp 20424 89
* 1 20421
+ 20426 127
= 1109 20427
imp 20428 89
all 20429
imp 20430 89
imp 20431 89
imp 20425 20432
imp 20433 89
* 6066 1586
s 20435
= 184 20436
imp 20437 89
all 20438
imp 20439 89
* 1 20436
+ 20441 17
= 2931 20442
imp 20443 89
all 20444
imp 20445 89
imp 20446 89
imp 20440 20447
imp 20448 89
* 6066 2529
s 20450
= 7 20451
imp 20452 89
all 20453
imp 20454 89
* 1 20451
+ 20456 5
= 2700 20457
imp 20458 89
all 20459
imp 20460 89
imp 20461 89
imp 20455 20462
imp 20463 89
= 17 6744
= 5 342
+ 342 127
= 1 20467
imp 20468 89
imp 20466 20469
imp 20470 89
imp 20471 89
imp 20465 20472
imp 20473 89
imp 20474 89
= 17 6756
= 5 20467
imp 20477 423
imp 20478 89
imp 20479 89
imp 20476 20480
imp 20481 89
imp 20475 20482
imp 20464 20483
imp 20449 20484
imp 20434 20485
imp 20419 20486
imp 20404 20487
imp 20389 20488
imp 20374 20489
all 20490
all 20491
all 20492
= 1123 5762
imp 20494 89
all 20495
imp 20496 89
* 1122 1109
s 20498
= 1141 20499
imp 20500 89
all 20501
imp 20502 89
* 1 20499
+ 20504 330
= 5870 20505
imp 20506 89
all 20507
imp 20508 89
imp 20509 89
imp 20503 20510
imp 20511 89
* 1122 2931
s 20513
= 322 20514
imp 20515 89
all 20516
imp 20517 89
* 1 20514
+ 20519 248
= 3041 20520
imp 20521 89
all 20522
imp 20523 89
imp 20524 89
imp 20518 20525
imp 20526 89
* 1122 2700
s 20528
= 341 20529
imp 20530 89
all 20531
imp 20532 89
* 1 20529
+ 20534 142
= 1586 20535
imp 20536 89
all 20537
imp 20538 89
imp 20539 89
imp 20533 20540
imp 20541 89
* 6265 1109
s 20543
= 360 20544
imp 20545 89
all 20546
imp 20547 89
* 1 20544
+ 20549 127
= 5870 20550
imp 20551 89
all 20552
imp 20553 89
imp 20554 89
imp 20548 20555
imp 20556 89
* 6265 2931
s 20558
= 184 20559
imp 20560 89
all 20561
imp 20562 89
* 1 20559
+ 20564 17
= 3041 20565
imp 20566 89
all 20567
imp 20568 89
imp 20569 89
imp 20563 20570
imp 20571 89
* 6265 2700
s 20573
= 7 20574
imp 20575 89
all 20576
imp 20577 89
* 1 20574
+ 20579 5
= 1586 20580
imp 20581 89
all 20582
imp 20583 89
imp 20584 89
imp 20578 20585
imp 20586 89
= 17 6781
imp 20588 415
imp 20589 89
imp 20590 89
= 17 6793
imp 20592 426
imp 20593 89
imp 20591 20594
imp 20587 20595
imp 20572 20596
imp 20557 20597
imp 20542 20598
imp 20527 20599
imp 20512 20600
imp 20497 20601
all 20602
all 20603
all 20604
all 20605
= 1318 8152
imp 20607 89
all 20608
imp 20609 89
* 1124 5870
s 20611
= 303 20612
imp 20613 89
all 20614
imp 20615 89
* 1 20612
+ 20617 255
= 5234 20618
imp 20619 89
all 20620
imp 20621 89
imp 20622 89
imp 20616 20623
imp 20624 89
* 1124 3041
s 20626
= 322 20627
imp 20628 89
all 20629
imp 20630 89
* 1 20627
+ 20632 248
= 1109 20633
imp 20634 89
all 20635
imp 20636 89
imp 20637 89
imp 20631 20638
imp 20639 89
* 1124 1586
s 20641
= 341 20642
imp 20643 89
all 20644
imp 20645 89
* 1 20642
+ 20647 142
= 2931 20648
imp 20649 89
all 20650
imp 20651 89
imp 20652 89
imp 20646 20653
imp 20654 89
* 1225 5870
s 20656
= 360 20657
imp 20658 89
all 20659
imp 20660 89
* 1 20657
+ 20662 127
= 5234 20663
imp 20664 89
all 20665
imp 20666 89
imp 20667 89
imp 20661 20668
imp 20669 89
* 1225 3041
s 20671
= 184 20672
imp 20673 89
all 20674
imp 20675 89
* 1 20672
+ 20677 17
= 1109 20678
imp 20679 89
all 20680
imp 20681 89
imp 20682 89
imp 20676 20683
imp 20684 89
* 1225 1586
s 20686
= 7 20687
imp 20688 89
all 20689
imp 20690 89
* 1 20687
+ 20692 5
= 2931 20693
imp 20694 89
all 20695
imp 20696 89
imp 20697 89
imp 20691 20698
imp 20699 89
imp 20700 429
imp 20685 20701
imp 20670 20702
imp 20655 20703
imp 20640 20704
imp 20625 20705
imp 20610 20706
all 20707
all 20708
all 20709
all 20710
all 20711
= 297 8258
imp 20713 89
all 20714
imp 20715 89
* 296 5234
s 20717
= 303 20718
imp 20719 89
all 20720
imp 20721 89
* 1 20718
+ 20723 255
= 5330 20724
imp 20725 89
all 20726
imp 20727 89
imp 20728 89
imp 20722 20729
imp 20730 89
* 296 1109
s 20732
= 322 20733
imp 20734 89
all 20735
imp 20736 89
* 1 20733
+ 20738 248
= 5870 20739
imp 20740 89
all 20741
imp 20742 89
imp 20743 89
imp 20737 20744
imp 20745 89
= 341 19362
imp 20747 89
all 20748
imp 20749 89
+ 19367 142
= 3041 20751
imp 20752 89
all 20753
imp 20754 89
imp 20755 89
imp 20750 20756
imp 20757 89
* 361 5234
s 20759
= 360 20760
imp 20761 89
all 20762
imp 20763 89
* 1 20760
+ 20765 127
= 5330 20766
imp 20767 89
all 20768
imp 20769 89
imp 20770 89
imp 20764 20771
imp 20772 89
* 361 1109
s 20774
= 184 20775
imp 20776 89
all 20777
imp 20778 89
* 1 20775
+ 20780 17
= 5870 20781
imp 20782 89
all 20783
imp 20784 89
imp 20785 89
imp 20779 20786
imp 20787 89
= 7 19384
imp 20789 89
all 20790
imp 20791 89
+ 19389 5
= 3041 20793
imp 20794 89
all 20795
imp 20796 89
imp 20797 89
imp 20792 20798
imp 20799 89
imp 20800 429
imp 20788 20801
imp 20773 20802
imp 20758 20803
imp 20746 20804
imp 20731 20805
imp 20716 20806
all 20807
all 20808
all 20809
all 20810
all 20811
all 20812
spec 20813 255 2443
spec 20712 248 20814
spec 20606 142 20815
spec 20493 127 20816
spec 20370 17 20817
spec 20251 5 20818
spec 20132 1 20819
+ 1109 1
= 20821 1210
imp 20822 89
all 20823
imp 20824 89
= 1242 5870
imp 20826 89
all 20827
imp 20828 89
+ 5870 1
= 20830 5
imp 20831 89
all 20832
imp 20833 89
imp 20834 9636
imp 20829 20835
spec 9649 3041 9650
spec 20836 5439 20837
mp 1113 20838 2443
spec 117 3041 2443
mp 20825 20839 20840
mp 1214 20820 20841
mp 19877 20842 2443
mp 19892 20843 2443
mp 19907 20844 2443
mp 19919 20845 2443
mp 19934 20846 2443
mp 19949 20847 2443
intro 20848
intro 20849
intro 20850
intro 20851
intro 20852
intro 20853
intro 20854
gen 20855
gen 20856
gen 20857
gen 20858
gen 20859
gen 20860
gen 20861
mp 19963 2443 20862
mp 19978 2443 2443
mp 19993 2443 2443
mp 18843 20865 2443
intro 20866
mp 19995 20864 20867
intro 20868
mp 19998 20863 20869
intro 20870
mp 20001 20014 20871
intro 20872
mp 20004 20013 20873
intro 20874
mp 20007 20012 20875
intro 20876
mp 20010 20011 20877
intro 20878
mp 19838 19839 20879
intro 20880
mp 19651 19652 20881
intro 20882
mp 19483 19484 20883
intro 20884
mp 19337 19338 20885
intro 20886
mp 19211 19212 20887
intro 20888
mp 5520 2443 20889
* 1225 142
s 20891
= 1158 20892
imp 20893 89
all 20894
imp 20895 89
* 1 20892
+ 20897 323
= 248 20898
imp 20899 89
all 20900
imp 20901 89
imp 20902 89
imp 20896 20903
imp 20904 89
* 1225 255
s 20906
= 1141 20907
imp 20908 89
all 20909
imp 20910 89
* 1 20907
+ 20912 330
= 295 20913
imp 20914 89
all 20915
imp 20916 89
imp 20917 89
imp 20911 20918
imp 20919 89
* 1225 342
s 20921
= 1123 20922
imp 20923 89
all 20924
imp 20925 89
* 1 20922
+ 20927 304
= 349 20928
imp 20929 89
all 20930
imp 20931 89
imp 20932 89
imp 20926 20933
imp 20934 89
= 1318 1124
imp 20936 89
all 20937
imp 20938 89
= 2543 2542
imp 20940 89
all 20941
imp 20942 89
= 184 6161
imp 20944 89
all 20945
imp 20946 89
+ 6166 17
= 255 20948
imp 20949 89
all 20950
imp 20951 89
imp 20952 89
imp 20947 20953
imp 20954 89
* 8954 349
s 20956
= 1318 20957
imp 20958 89
all 20959
imp 20960 89
* 1 20957
+ 20962 311
= 323 20963
imp 20964 89
all 20965
imp 20966 89
imp 20967 89
imp 20961 20968
imp 20969 89
* 8954 295
s 20971
= 1123 20972
imp 20973 89
all 20974
imp 20975 89
* 1 20972
+ 20977 304
= 342 20978
imp 20979 89
all 20980
imp 20981 89
imp 20982 89
imp 20976 20983
imp 20984 89
= 7 8956
imp 20986 89
all 20987
imp 20988 89
+ 8961 5
= 255 20990
imp 20991 89
all 20992
imp 20993 89
imp 20994 89
imp 20989 20995
imp 20996 89
imp 3137 3955
imp 20998 89
imp 20999 89
imp 19085 21000
imp 21001 89
imp 21002 89
= 330 18
imp 21004 3965
imp 21005 89
imp 21006 89
imp 19094 21007
imp 21008 89
imp 21003 21009
imp 20997 21010
imp 20985 21011
imp 20970 21012
imp 20955 21013
imp 19805 21014
imp 19790 21015
imp 20943 21016
= 2714 2713
imp 21018 89
all 21019
imp 21020 89
* 2713 255
s 21022
= 360 21023
imp 21024 89
all 21025
imp 21026 89
* 1 21023
+ 21028 127
= 295 21029
imp 21030 89
all 21031
imp 21032 89
imp 21033 89
imp 21027 21034
imp 21035 89
* 5248 323
s 21037
= 2543 21038
imp 21039 89
all 21040
imp 21041 89
* 1 21038
+ 21043 480
= 330 21044
imp 21045 89
all 21046
imp 21047 89
imp 21048 89
imp 21042 21049
imp 21050 89
* 5248 342
s 21052
= 184 21053
imp 21054 89
all 21055
imp 21056 89
* 1 21053
+ 21058 17
= 349 21059
imp 21060 89
all 21061
imp 21062 89
imp 21063 89
imp 21057 21064
imp 21065 89
* 5248 255
s 21067
= 7 21068
imp 21069 89
all 21070
imp 21071 89
* 1 21068
+ 21073 5
= 295 21074
imp 21075 89
all 21076
imp 21077 89
imp 21078 89
imp 21072 21079
imp 21080 89
imp 19008 3982
imp 21082 89
imp 21083 89
imp 19012 3992
imp 21085 89
imp 21084 21086
imp 21081 21087
imp 21066 21088
imp 21051 21089
imp 21036 21090
imp 19615 21091
imp 19600 21092
imp 21021 21093
all 21094
= 2842 2841
imp 21096 89
all 21097
imp 21098 89
* 2841 349
s 21100
= 322 21101
imp 21102 89
all 21103
imp 21104 89
* 1 21101
+ 21106 248
= 323 21107
imp 21108 89
all 21109
imp 21110 89
imp 21111 89
imp 21105 21112
imp 21113 89
* 2841 295
s 21115
= 341 21116
imp 21117 89
all 21118
imp 21119 89
* 1 21116
+ 21121 142
= 342 21122
imp 21123 89
all 21124
imp 21125 89
imp 21126 89
imp 21120 21127
imp 21128 89
* 5344 330
s 21130
= 360 21131
imp 21132 89
all 21133
imp 21134 89
* 1 21131
+ 21136 127
= 304 21137
imp 21138 89
all 21139
imp 21140 89
imp 21141 89
imp 21135 21142
imp 21143 89
* 5344 349
s 21145
= 184 21146
imp 21147 89
all 21148
imp 21149 89
* 1 21146
+ 21151 17
= 323 21152
imp 21153 89
all 21154
imp 21155 89
imp 21156 89
imp 21150 21157
imp 21158 89
* 5344 295
s 21160
= 7 21161
imp 21162 89
all 21163
imp 21164 89
* 1 21161
+ 21166 5
= 342 21167
imp 21168 89
all 21169
imp 21170 89
imp 21171 89
imp 21165 21172
imp 21173 89
imp 21174 429
imp 21159 21175
imp 21144 21176
imp 21129 21177
imp 21114 21178
imp 19432 21179
imp 21099 21180
all 21181
all 21182
= 2944 1587
imp 21184 89
all 21185
imp 21186 89
* 1587 323
s 21188
= 303 21189
imp 21190 89
all 21191
imp 21192 89
* 1 21189
+ 21194 255
= 330 21195
imp 21196 89
all 21197
imp 21198 89
imp 21199 89
imp 21193 21200
imp 21201 89
* 1587 342
s 21203
= 341 21204
imp 21205 89
all 21206
imp 21207 89
* 1 21204
+ 21209 142
= 349 21210
imp 21211 89
all 21212
imp 21213 89
imp 21214 89
imp 21208 21215
imp 21216 89
* 5564 304
s 21218
= 360 21219
imp 21220 89
all 21221
imp 21222 89
* 1 21219
+ 21224 127
= 311 21225
imp 21226 89
all 21227
imp 21228 89
imp 21229 89
imp 21223 21230
imp 21231 89
* 5564 323
s 21233
= 184 21234
imp 21235 89
all 21236
imp 21237 89
* 1 21234
+ 21239 17
= 330 21240
imp 21241 89
all 21242
imp 21243 89
imp 21244 89
imp 21238 21245
imp 21246 89
* 5564 342
s 21248
= 7 21249
imp 21250 89
all 21251
imp 21252 89
* 1 21249
+ 21254 5
= 349 21255
imp 21256 89
all 21257
imp 21258 89
imp 21259 89
imp 21253 21260
imp 21261 89
imp 21262 4027
imp 21247 21263
imp 21232 21264
imp 21217 21265
imp 21202 21266
imp 19283 21267
imp 21187 21268
all 21269
all 21270
all 21271
= 3055 3054
imp 21273 89
all 21274
imp 21275 89
* 3054 311
s 21277
= 1242 21278
imp 21279 89
all 21280
imp 21281 89
* 1 21278
+ 21283 342
= 480 21284
imp 21285 89
all 21286
imp 21287 89
imp 21288 89
imp 21282 21289
imp 21290 89
* 3054 330
s 21292
= 322 21293
imp 21294 89
all 21295
imp 21296 89
* 1 21293
+ 21298 248
= 304 21299
imp 21300 89
all 21301
imp 21302 89
imp 21303 89
imp 21297 21304
imp 21305 89
* 3054 349
s 21307
= 341 21308
imp 21309 89
all 21310
imp 21311 89
* 1 21308
+ 21313 142
= 323 21314
imp 21315 89
all 21316
imp 21317 89
imp 21318 89
imp 21312 21319
imp 21320 89
* 5775 311
s 21322
= 360 21323
imp 21324 89
all 21325
imp 21326 89
* 1 21323
+ 21328 127
= 480 21329
imp 21330 89
all 21331
imp 21332 89
imp 21333 89
imp 21327 21334
imp 21335 89
* 5775 330
s 21337
= 184 21338
imp 21339 89
all 21340
imp 21341 89
* 1 21338
+ 21343 17
= 304 21344
imp 21345 89
all 21346
imp 21347 89
imp 21348 89
imp 21342 21349
imp 21350 89
* 5775 349
s 21352
= 7 21353
imp 21354 89
all 21355
imp 21356 89
* 1 21353
+ 21358 5
= 323 21359
imp 21360 89
all 21361
imp 21362 89
imp 21363 89
imp 21357 21364
imp 21365 89
imp 21366 4050
imp 21351 21367
imp 21336 21368
imp 21321 21369
imp 21306 21370
imp 21291 21371
imp 21276 21372
all 21373
all 21374
all 21375
all 21376
+ 5439 1
= 21378 5439
imp 21379 89
all 21380
imp 21381 89
* 5439 480
s 21383
= 303 21384
imp 21385 89
all 21386
imp 21387 89
* 1 21384
+ 21389 255
= 2529 21390
imp 21391 89
all 21392
imp 21393 89
imp 21394 89
imp 21388 21395
imp 21396 89
* 5439 304
s 21398
= 322 21399
imp 21400 89
all 21401
imp 21402 89
* 1 21399
+ 21404 248
= 311 21405
imp 21406 89
all 21407
imp 21408 89
imp 21409 89
imp 21403 21410
imp 21411 89
* 5439 323
s 21413
= 341 21414
imp 21415 89
all 21416
imp 21417 89
* 1 21414
+ 21419 142
= 330 21420
imp 21421 89
all 21422
imp 21423 89
imp 21424 89
imp 21418 21425
imp 21426 89
s 5439
* 21428 480
s 21429
= 360 21430
imp 21431 89
all 21432
imp 21433 89
* 1 21430
+ 21435 127
= 2529 21436
imp 21437 89
all 21438
imp 21439 89
imp 21440 89
imp 21434 21441
imp 21442 89
* 21428 304
s 21444
= 184 21445
imp 21446 89
all 21447
imp 21448 89
* 1 21445
+ 21450 17
= 311 21451
imp 21452 89
all 21453
imp 21454 89
imp 21455 89
imp 21449 21456
imp 21457 89
* 21428 323
s 21459
= 7 21460
imp 21461 89
all 21462
imp 21463 89
* 1 21460
+ 21465 5
= 330 21466
imp 21467 89
all 21468
imp 21469 89
imp 21470 89
imp 21464 21471
imp 21472 89
imp 21473 429
imp 21458 21474
imp 21443 21475
imp 21427 21476
imp 21412 21477
imp 21397 21478
imp 21382 21479
all 21480
all 21481
all 21482
all 21483
all 21484
imp 1214 19955
all 21486
all 21487
all 21488
all 21489
all 21490
all 21491
spec 21492 304 2443
spec 21485 17 21493
spec 21377 5 21494
spec 21272 1 21495
spec 21183 330 21496
spec 21095 323 21497
spec 21017 349 21498
spec 107 1122 2443
mp 20939 21499 21500
mp 19978 21501 2443
mp 19993 21502 2443
mp 18843 21503 2443
mp 20935 21504 2443
mp 20920 21505 2443
mp 20905 21506 2443
mp 18695 20890 21507
intro 21508
mp 18698 19109 21509
intro 21510
mp 19107 19108 21511
intro 21512
mp 19024 19025 21513
intro 21514
mp 18963 2443 21515
intro 21516
gen 21517
mp 18845 18875 21518
intro 21519
dne 21520
mp 18828 2443 21521
intro 21522
gen 21523
mp 18782 18799 21524
intro 21525
dne 21526
mp 18768 2443 21527
intro 21528
gen 21529
mp 18724 18741 21530
intro 21531
dne 21532
intro 21533
mp 1645 2443 2443
intro 21535
intro 21536
mp 1647 2443 21537
intro 21538
dne 21539
mp 1645 21534 21540
intro 21541
mp 1630 2443 2443
intro 21543
intro 21544
mp 1647 2443 21545
intro 21546
dne 21547
mp 1630 21542 21548
intro 21549
mp 1648 2443 2443
intro 21551
intro 21552
mp 1650 2443 21553
intro 21554
dne 21555
mp 1648 21550 21556
intro 21557
mp 1615 2443 2443
intro 21559
intro 21560
mp 1650 2443 21561
intro 21562
dne 21563
mp 1615 21558 21564
intro 21565
mp 1651 2443 2443
intro 21567
intro 21568
mp 1653 2443 21569
intro 21570
dne 21571
mp 1651 21566 21572
intro 21573
mp 1599 2443 2443
intro 21575
intro 21576
mp 1653 2443 21577
intro 21578
dne 21579
mp 1599 21574 21580
intro 21581
mp 1654 2443 2443
intro 21583
intro 21584
mp 1656 2443 21585
intro 21586
dne 21587
mp 1654 21582 21588
intro 21589
mp 294 2443 2443
intro 21591
intro 21592
mp 1656 2443 21593
intro 21594
dne 21595
mp 294 21590 21596
intro 21597
mp 1657 2443 2443
intro 21599
intro 21600
mp 1659 2443 21601
intro 21602
dne 21603
mp 1657 21598 21604
intro 21605
mp 279 2443 2443
intro 21607
intro 21608
mp 1659 2443 21609
intro 21610
dne 21611
mp 279 21606 21612
intro 21613
mp 1660 2443 2443
intro 21615
intro 21616
mp 1662 2443 21617
intro 21618
dne 21619
mp 1660 21614 21620
intro 21621
mp 264 2443 2443
intro 21623
intro 21624
mp 1662 2443 21625
intro 21626
dne 21627
mp 264 21622 21628
intro 21629
mp 1663 21630 2443
mp 18707 2443 21631
intro 21632
gen 21633
mp 1665 2443 21634
intro 21635
dne 21636
mp 18682 2443 21637
intro 21638
gen 21639
mp 1668 2443 21640
intro 21641
dne 21642
mp 18681 2443 21643
intro 21644
gen 21645
mp 1671 2443 21646
intro 21647
dne 21648
mp 18680 2443 21649
intro 21650
gen 21651
mp 1674 2443 21652
intro 21653
dne 21654
mp 18655 2443 21655
intro 21656
gen 21657
mp 1677 2443 21658
intro 21659
dne 21660
mp 18644 2443 21661
intro 21662
gen 21663
mp 1680 2443 21664
intro 21665
dne 21666
intro 21667
gen 21668
gen 21669
gen 21670
gen 21671
mp 1792 18619 21672
intro 21673
spec 1578 1 2443
spec 1577 51 21675
mp 1583 21676 2443
spec 97 1 2443
mp 97 21677 21678
intro 21679
gen 21680
mp 1585 21674 21681
intro 21682
imp 1971 89
imp 625 2090
imp 136 21685
spec 229 5 2443
spec 21686 1 21687
imp 207 136
imp 1805 21689
spec 1568 5 2443
spec 21690 1 21691
mp 1565 21692 2443
mp 207 21693 2443
mp 123 21688 21694
spec 1568 1 2443
spec 1567 5 21696
mp 629 21697 2443
mp 21684 21698 2443
mp 219 21695 21699
mp 119 2443 21700
intro 21701
subst 2022 5 0 2443 4752
subst 119 0 5 21703 2443
intro 21704
= 48 17
imp 21706 89
all 21707
imp 21708 89
spec 1574 5 2443
subst 775 1 0 2443 2443
mp 21709 21710 21711
mp 1971 21705 21712
subst 2042 1 5 21713 10132
mp 119 2443 21714
intro 21715
mp 207 21702 21716
intro 21717
dne 21718
mp 119 2443 21719
intro 21720
subst 2090 0 1 17104 2443
intro 21722
spec 1574 1 2443
subst 629 5 0 2443 2443
mp 1573 21724 21725
mp 206 21723 21726
mp 119 2443 21727
intro 21728
mp 21684 21721 21729
intro 21730
dne 21731
intro 21732
intro 21733
gen 21734
gen 21735
mp 1579 21683 21736
intro 21737
spec 49 1 2443
= 1 16497
refl 48
law 21741
subst 21740 48 5 2443 21742
subst 2090 48 0 21739 21743
mp 1971 2443 21744
intro 21745
gen 21746
mp 1572 2443 21747
intro 21748
dne 21749
intro 21750
gen 21751
mp 1575 21738 21752
intro 21753
= 17167 17
imp 21755 89
all 21756
imp 21757 89
= 128 163
imp 21759 89
all 21760
imp 21761 89
= 143 161
imp 21763 89
all 21764
imp 21765 89
= 162 5
imp 21767 89
all 21768
imp 21769 89
imp 21770 989
imp 21766 21771
imp 123 10598
imp 18332 21773
all 21774
spec 140 17 2443
spec 21775 70 21776
spec 21772 5 21777
= 143 2083
imp 21779 89
all 21780
imp 21781 89
imp 590 21782
spec 620 17 2443
spec 21783 1 21784
mp 590 21785 3350
mp 21762 21778 21786
= 163 1
imp 21788 21770
spec 125 70 2443
spec 21789 5 21790
mp 1562 21791 2443
mp 21758 21787 21792
intro 21793
* 17 0
mul0 17
law 21796
= 163 599
refl 70
law 21799
subst 21798 1 0 2443 21800
subst 21788 21795 0 21797 21801
= 1 163
subst 21803 70 5 2443 21800
subst 2090 70 0 21802 21804
mp 1971 2443 21805
intro 21806
mp 207 21794 21807
mp 132 2443 21808
intro 21809
gen 21810
mp 1564 2443 21811
intro 21812
dne 21813
intro 21814
intro 21815
gen 21816
gen 21817
mp 1569 21754 21818
intro 21819
imp 1549 89
imp 4739 21821
imp 21822 89
imp 21823 89
imp 4732 21824
imp 21825 89
imp 4739 89
imp 4732 21827
imp 21828 89
imp 21829 89
imp 3456 21830
imp 21831 89
imp 3455 89
imp 3454 21833
imp 21834 89
imp 21835 89
imp 4540 21836
imp 21837 89
= 1158 10974
imp 21839 89
all 21840
imp 21841 89
+ 19844 323
= 295 21843
imp 21844 89
all 21845
imp 21846 89
imp 21847 89
imp 21842 21848
imp 21849 89
= 7 10974
imp 21851 89
all 21852
imp 21853 89
+ 19844 5
= 295 21855
imp 21856 89
all 21857
imp 21858 89
imp 21859 89
imp 21854 21860
imp 21861 89
imp 21862 9337
imp 21850 21863
= 184 10985
imp 21865 89
all 21866
imp 21867 89
+ 19672 17
= 342 21869
imp 21870 89
all 21871
imp 21872 89
imp 21873 89
imp 21868 21874
imp 21875 89
= 7 10985
imp 21877 89
all 21878
imp 21879 89
+ 19672 5
= 342 21881
imp 21882 89
all 21883
imp 21884 89
imp 21885 89
imp 21880 21886
imp 21887 89
imp 21888 119
imp 21876 21889
all 21890
* 359 342
s 21892
= 184 21893
imp 21894 89
all 21895
imp 21896 89
* 1 21893
+ 21898 17
= 349 21899
imp 21900 89
all 21901
imp 21902 89
imp 21903 89
imp 21897 21904
imp 21905 89
= 7 21893
imp 21907 89
all 21908
imp 21909 89
+ 21898 5
= 349 21911
imp 21912 89
all 21913
imp 21914 89
imp 21915 89
imp 21910 21916
imp 21917 89
imp 21918 119
imp 21906 21919
all 21920
all 21921
= 323 821
imp 21923 89
all 21924
imp 21925 89
imp 21926 89
imp 819 21927
imp 21928 89
= 323 971
imp 21930 89
all 21931
imp 21932 89
imp 21933 89
imp 970 21934
imp 21935 89
imp 21936 119
imp 21929 21937
all 21938
all 21939
all 21940
spec 984 248 2443
spec 21941 142 21942
spec 21922 0 21943
spec 21891 342 21944
spec 21864 51 21945
mp 1488 21946 2443
mp 264 21947 2443
mp 4540 2443 21948
= 1224 14699
imp 21950 89
all 21951
imp 21952 89
+ 19857 349
= 248 21954
imp 21955 89
all 21956
imp 21957 89
imp 21958 89
imp 21953 21959
imp 21960 89
= 7 14699
imp 21962 89
all 21963
imp 21964 89
+ 19857 5
= 248 21966
imp 21967 89
all 21968
imp 21969 89
imp 21970 89
imp 21965 21971
imp 21972 89
imp 21973 4095
imp 21961 21974
= 184 250
imp 21976 89
all 21977
imp 21978 89
+ 256 17
= 255 21980
imp 21981 89
all 21982
imp 21983 89
imp 21984 89
imp 21979 21985
imp 21986 89
= 7 250
imp 21988 89
all 21989
imp 21990 89
+ 256 5
= 255 21992
imp 21993 89
all 21994
imp 21995 89
imp 21996 89
imp 21991 21997
imp 21998 89
imp 21999 119
imp 21987 22000
all 22001
* 359 255
s 22003
= 184 22004
imp 22005 89
all 22006
imp 22007 89
* 1 22004
+ 22009 17
= 295 22010
imp 22011 89
all 22012
imp 22013 89
imp 22014 89
imp 22008 22015
imp 22016 89
= 7 22004
imp 22018 89
all 22019
imp 22020 89
+ 22009 5
= 295 22022
imp 22023 89
all 22024
imp 22025 89
imp 22026 89
imp 22021 22027
imp 22028 89
imp 22029 119
imp 22017 22030
all 22031
all 22032
= 342 821
imp 22034 89
all 22035
imp 22036 89
imp 22037 89
imp 819 22038
imp 22039 89
= 342 971
imp 22041 89
all 22042
imp 22043 89
imp 22044 89
imp 970 22045
imp 22046 89
imp 22047 119
imp 22040 22048
all 22049
all 22050
all 22051
spec 984 127 2443
spec 22052 17 22053
spec 22033 0 22054
spec 22002 295 22055
spec 21975 51 22056
mp 1500 22057 2443
mp 279 22058 2443
mp 3454 2443 22059
= 1242 11087
imp 22061 89
all 22062
imp 22063 89
* 1 11087
+ 22065 342
= 127 22066
imp 22067 89
all 22068
imp 22069 89
imp 22070 89
imp 22064 22071
imp 22072 89
= 7 11087
imp 22074 89
all 22075
imp 22076 89
+ 22065 5
= 127 22078
imp 22079 89
all 22080
imp 22081 89
imp 22082 89
imp 22077 22083
imp 22084 89
imp 22085 2917
imp 22073 22086
= 184 266
imp 22088 89
all 22089
imp 22090 89
+ 271 17
= 142 22092
imp 22093 89
all 22094
imp 22095 89
imp 22096 89
imp 22091 22097
imp 22098 89
= 7 266
imp 22100 89
all 22101
imp 22102 89
+ 271 5
= 142 22104
imp 22105 89
all 22106
imp 22107 89
imp 22108 89
imp 22103 22109
imp 22110 89
imp 22111 119
imp 22099 22112
all 22113
= 255 821
imp 22115 89
all 22116
imp 22117 89
imp 22118 89
imp 819 22119
imp 22120 89
= 255 971
imp 22122 89
all 22123
imp 22124 89
imp 22125 89
imp 970 22126
imp 22127 89
imp 22128 119
imp 22121 22129
all 22130
all 22131
all 22132
spec 984 5 2443
spec 22133 1 22134
spec 982 0 22135
spec 22114 255 22136
spec 22087 51 22137
mp 1512 22138 2443
mp 294 22139 2443
mp 3455 22060 22140
intro 22141
mp 21835 21949 22142
intro 22143
intro 22144
mp 1512 2443 2443
intro 22146
intro 22147
mp 1514 2443 22148
intro 22149
dne 22150
mp 1512 22145 22151
intro 22152
mp 1500 2443 2443
intro 22154
intro 22155
mp 1514 2443 22156
intro 22157
dne 22158
mp 1500 22153 22159
intro 22160
mp 1515 2443 2443
intro 22162
intro 22163
mp 1517 2443 22164
intro 22165
dne 22166
mp 1515 22161 22167
intro 22168
mp 1488 2443 2443
intro 22170
intro 22171
mp 1517 2443 22172
intro 22173
dne 22174
mp 1488 22169 22175
intro 22176
mp 1518 2443 2443
intro 22178
intro 22179
mp 1520 2443 22180
intro 22181
dne 22182
mp 1518 22177 22183
intro 22184
mp 443 2443 2443
intro 22186
intro 22187
mp 1520 2443 22188
intro 22189
dne 22190
mp 443 22185 22191
intro 22192
mp 1521 2443 2443
intro 22194
intro 22195
mp 1523 2443 22196
intro 22197
dne 22198
mp 1521 22193 22199
intro 22200
mp 1523 2443 21593
intro 22202
dne 22203
mp 294 22201 22204
intro 22205
mp 1524 2443 2443
intro 22207
intro 22208
mp 1526 2443 22209
intro 22210
dne 22211
mp 1524 22206 22212
intro 22213
mp 1526 2443 21609
intro 22215
dne 22216
mp 279 22214 22217
intro 22218
mp 1527 2443 2443
intro 22220
intro 22221
mp 1529 2443 22222
intro 22223
dne 22224
mp 1527 22219 22225
intro 22226
mp 1529 2443 21625
intro 22228
dne 22229
mp 264 22227 22230
intro 22231
mp 1530 22232 2443
mp 21838 2443 22233
intro 22234
gen 22235
mp 1532 2443 22236
intro 22237
dne 22238
mp 3462 2443 22239
intro 22240
gen 22241
mp 1535 2443 22242
intro 22243
dne 22244
mp 4738 2443 22245
intro 22246
gen 22247
mp 1538 2443 22248
intro 22249
dne 22250
mp 21832 2443 22251
intro 22252
gen 22253
mp 1541 2443 22254
intro 22255
dne 22256
mp 21826 2443 22257
intro 22258
gen 22259
mp 1544 2443 22260
intro 22261
dne 22262
mp 4745 2443 22263
intro 22264
gen 22265
mp 1547 2443 22266
intro 22267
dne 22268
intro 22269
gen 22270
gen 22271
gen 22272
mp 1561 21820 22273
intro 22274
= 1158 3374
imp 22276 89
all 22277
imp 22278 89
+ 3379 323
= 255 22280
imp 22281 89
all 22282
imp 22283 89
imp 22284 89
imp 22279 22285
imp 22286 89
= 1224 3389
imp 22288 89
all 22289
imp 22290 89
+ 3394 349
= 142 22292
imp 22293 89
all 22294
imp 22295 89
imp 22296 89
imp 22291 22297
imp 22298 89
= 1242 3404
imp 22300 89
all 22301
imp 22302 89
+ 3409 342
= 17 22304
imp 22305 89
all 22306
imp 22307 89
imp 22308 89
imp 22303 22309
imp 22310 89
imp 22311 89
imp 22299 22312
imp 22313 89
imp 22314 89
imp 22287 22315
imp 22316 89
imp 22317 89
imp 3372 22318
imp 22319 89
imp 22320 89
imp 294 22321
imp 22322 89
imp 22323 89
imp 279 22324
imp 22325 89
imp 22326 89
imp 264 22327
imp 22328 89
imp 22329 89
all 22330
imp 22331 89
imp 22332 89
all 22333
imp 22334 89
imp 22335 89
all 22336
imp 22337 89
imp 22338 89
all 22339
imp 22340 89
imp 22341 89
all 22342
imp 22343 89
imp 22344 89
all 22345
imp 22346 89
spec 2526 208 2443
= 5 6626
imp 22349 89
imp 20110 22350
imp 22351 89
imp 22352 89
imp 20109 22353
imp 22354 89
imp 22355 89
imp 409 89
imp 20119 22357
imp 22358 89
imp 22359 89
imp 20118 22360
imp 22361 89
imp 22356 22362
= 127 255
imp 22364 20229
imp 22365 89
imp 22366 89
imp 20227 22367
imp 22368 89
imp 22369 89
= 127 6671
imp 22371 13317
imp 22372 89
imp 22373 89
imp 20236 22374
imp 22375 89
imp 22370 22376
= 1141 3506
imp 22378 89
all 22379
imp 22380 89
+ 3511 330
= 255 22382
imp 22383 89
all 22384
imp 22385 89
imp 22386 89
imp 22381 22387
imp 22388 89
= 1158 3521
imp 22390 89
all 22391
imp 22392 89
+ 3526 323
= 142 22394
imp 22395 89
all 22396
imp 22397 89
imp 22398 89
imp 22393 22399
imp 22400 89
imp 22401 3550
imp 22402 89
imp 22403 89
imp 22389 22404
imp 22405 89
imp 22406 89
imp 3503 22407
imp 22408 89
imp 22409 89
imp 294 22410
imp 22411 89
imp 22412 89
imp 279 22413
imp 22414 89
imp 22415 89
imp 264 22416
imp 22417 89
imp 22418 89
all 22419
imp 22420 89
imp 22421 89
all 22422
imp 22423 89
imp 22424 89
all 22425
imp 22426 89
imp 22427 89
all 22428
imp 22429 89
imp 22430 89
all 22431
imp 22432 89
imp 22433 89
all 22434
imp 22435 89
imp 22377 22436
imp 2624 22437
= 248 6709
imp 22439 20350
imp 22440 89
imp 22441 89
= 248 6721
imp 22443 20358
imp 22444 89
imp 22442 22445
= 1123 3700
imp 22447 89
all 22448
imp 22449 89
+ 3705 304
= 255 22451
imp 22452 89
all 22453
imp 22454 89
imp 22455 89
imp 22450 22456
imp 22457 89
imp 22458 3747
imp 22459 89
imp 22460 89
imp 3697 22461
imp 22462 89
imp 22463 89
imp 294 22464
imp 22465 89
imp 22466 89
imp 279 22467
imp 22468 89
imp 22469 89
imp 264 22470
imp 22471 89
imp 22472 89
all 22473
imp 22474 89
imp 22475 89
all 22476
imp 22477 89
imp 22478 89
all 22479
imp 22480 89
imp 22481 89
all 22482
imp 22483 89
imp 22484 89
all 22485
imp 22486 89
imp 22487 89
all 22488
imp 22489 89
imp 22446 22490
imp 2795 22491
all 22492
= 1 6747
imp 22494 89
imp 20466 22495
imp 22496 89
imp 22497 89
imp 20465 22498
imp 22499 89
imp 22500 89
= 5 6747
imp 9891 89
imp 22502 22503
imp 22504 89
imp 22505 89
imp 20476 22506
imp 22507 89
imp 22501 22508
imp 22509 1681
imp 2914 22510
all 22511
all 22512
= 5 349
+ 349 127
= 1 22515
imp 22516 89
imp 22514 22517
imp 22518 89
imp 22519 89
imp 20588 22520
imp 22521 89
imp 22522 89
= 5 22515
imp 22524 423
imp 22525 89
imp 22526 89
imp 20592 22527
imp 22528 89
imp 22523 22529
= 1224 6068
imp 22531 89
all 22532
imp 22533 89
+ 6073 349
= 255 22535
imp 22536 89
all 22537
imp 22538 89
imp 22539 89
imp 22534 22540
imp 22541 89
= 1242 6083
imp 22543 89
all 22544
imp 22545 89
+ 6088 342
= 142 22547
imp 22548 89
all 22549
imp 22550 89
imp 22551 89
imp 22546 22552
imp 22553 89
imp 22554 6112
imp 22555 89
imp 22556 89
imp 22542 22557
imp 22558 89
imp 22559 89
imp 6065 22560
imp 22561 89
imp 22562 89
imp 294 22563
imp 22564 89
imp 22565 89
imp 279 22566
imp 22567 89
imp 22568 89
imp 264 22569
imp 22570 89
imp 22571 89
all 22572
imp 22573 89
imp 22574 89
all 22575
imp 22576 89
imp 22577 89
all 22578
imp 22579 89
imp 22580 89
all 22581
imp 22582 89
imp 22583 89
all 22584
imp 22585 89
imp 22586 89
all 22587
imp 22588 89
imp 22530 22589
imp 3025 22590
all 22591
all 22592
all 22593
= 17 2257
imp 22595 415
imp 22596 89
imp 22597 89
= 17 2269
imp 22599 426
imp 22600 89
imp 22598 22601
= 1224 6267
imp 22603 89
all 22604
imp 22605 89
+ 6272 349
= 255 22607
imp 22608 89
all 22609
imp 22610 89
imp 22611 89
imp 22606 22612
imp 22613 89
imp 22614 6314
imp 22615 89
imp 22616 89
imp 6264 22617
imp 22618 89
imp 22619 89
imp 294 22620
imp 22621 89
imp 22622 89
imp 279 22623
imp 22624 89
imp 22625 89
imp 264 22626
imp 22627 89
imp 22628 89
all 22629
imp 22630 89
imp 22631 89
all 22632
imp 22633 89
imp 22634 89
all 22635
imp 22636 89
imp 22637 89
all 22638
imp 22639 89
imp 22640 89
all 22641
imp 22642 89
imp 22643 89
all 22644
imp 22645 89
imp 22602 22646
imp 3136 22647
all 22648
all 22649
all 22650
all 22651
spec 1316 1 2443
spec 1315 255 22653
spec 22652 248 22654
spec 22594 142 22655
spec 22513 127 22656
spec 22493 17 22657
spec 22438 5 22658
mp 1390 22659 2443
mp 22363 22660 2443
mp 22347 22348 22661
intro 22662
mp 2528 2443 22663
intro 22664
gen 22665
mp 1392 2443 22666
intro 22667
dne 22668
intro 22669
intro 22670
gen 22671
gen 22672
gen 22673
gen 22674
gen 22675
gen 22676
mp 1476 22275 22677
intro 22678
= 1158 8956
imp 22680 89
all 22681
imp 22682 89
+ 8961 323
= 255 22684
imp 22685 89
all 22686
imp 22687 89
imp 22688 89
imp 22683 22689
imp 22690 89
= 1224 8971
imp 22692 89
all 22693
imp 22694 89
+ 8976 349
= 142 22696
imp 22697 89
all 22698
imp 22699 89
imp 22700 89
imp 22695 22701
imp 22702 89
= 1242 8986
imp 22704 89
all 22705
imp 22706 89
+ 8991 342
= 17 22708
imp 22709 89
all 22710
imp 22711 89
imp 22712 89
imp 22707 22713
imp 22714 89
imp 22715 89
imp 22703 22716
imp 22717 89
imp 22718 89
imp 22691 22719
imp 22720 89
imp 22721 89
imp 8953 22722
imp 22723 89
imp 22724 89
imp 294 22725
imp 22726 89
imp 22727 89
imp 279 22728
imp 22729 89
imp 22730 89
imp 264 22731
imp 22732 89
imp 22733 89
all 22734
imp 22735 89
imp 22736 89
all 22737
imp 22738 89
imp 22739 89
all 22740
imp 22741 89
imp 22742 89
all 22743
imp 22744 89
imp 22745 89
all 22746
imp 22747 89
imp 22748 89
all 22749
imp 22750 89
= 1141 5250
imp 22752 89
all 22753
imp 22754 89
+ 5255 330
= 255 22756
imp 22757 89
all 22758
imp 22759 89
imp 22760 89
imp 22755 22761
imp 22762 89
= 1158 5265
imp 22764 89
all 22765
imp 22766 89
+ 5270 323
= 142 22768
imp 22769 89
all 22770
imp 22771 89
imp 22772 89
imp 22767 22773
imp 22774 89
= 1224 5280
imp 22776 89
all 22777
imp 22778 89
+ 5285 349
= 17 22780
imp 22781 89
all 22782
imp 22783 89
imp 22784 89
imp 22779 22785
imp 22786 89
imp 22787 89
imp 22775 22788
imp 22789 89
imp 22790 89
imp 22763 22791
imp 22792 89
imp 22793 89
imp 5247 22794
imp 22795 89
imp 22796 89
imp 294 22797
imp 22798 89
imp 22799 89
imp 279 22800
imp 22801 89
imp 22802 89
imp 264 22803
imp 22804 89
imp 22805 89
all 22806
imp 22807 89
imp 22808 89
all 22809
imp 22810 89
imp 22811 89
all 22812
imp 22813 89
imp 22814 89
all 22815
imp 22816 89
imp 22817 89
all 22818
imp 22819 89
imp 22820 89
all 22821
imp 22822 89
= 1123 5346
imp 22824 89
all 22825
imp 22826 89
+ 5351 304
= 255 22828
imp 22829 89
all 22830
imp 22831 89
imp 22832 89
imp 22827 22833
imp 22834 89
= 1141 5361
imp 22836 89
all 22837
imp 22838 89
+ 5366 330
= 142 22840
imp 22841 89
all 22842
imp 22843 89
imp 22844 89
imp 22839 22845
imp 22846 89
= 1158 5376
imp 22848 89
all 22849
imp 22850 89
+ 5381 323
= 17 22852
imp 22853 89
all 22854
imp 22855 89
imp 22856 89
imp 22851 22857
imp 22858 89
imp 22859 89
imp 22847 22860
imp 22861 89
imp 22862 89
imp 22835 22863
imp 22864 89
imp 22865 89
imp 5343 22866
imp 22867 89
imp 22868 89
imp 294 22869
imp 22870 89
imp 22871 89
imp 279 22872
imp 22873 89
imp 22874 89
imp 264 22875
imp 22876 89
imp 22877 89
all 22878
imp 22879 89
imp 22880 89
all 22881
imp 22882 89
imp 22883 89
all 22884
imp 22885 89
imp 22886 89
all 22887
imp 22888 89
imp 22889 89
all 22890
imp 22891 89
imp 22892 89
all 22893
imp 22894 89
= 1318 5566
imp 22896 89
all 22897
imp 22898 89
+ 5571 311
= 255 22900
imp 22901 89
all 22902
imp 22903 89
imp 22904 89
imp 22899 22905
imp 22906 89
= 1123 5581
imp 22908 89
all 22909
imp 22910 89
+ 5586 304
= 142 22912
imp 22913 89
all 22914
imp 22915 89
imp 22916 89
imp 22911 22917
imp 22918 89
= 1141 5596
imp 22920 89
all 22921
imp 22922 89
+ 5601 330
= 17 22924
imp 22925 89
all 22926
imp 22927 89
imp 22928 89
imp 22923 22929
imp 22930 89
imp 22931 89
imp 22919 22932
imp 22933 89
imp 22934 89
imp 22907 22935
imp 22936 89
imp 22937 89
imp 5563 22938
imp 22939 89
imp 22940 89
imp 294 22941
imp 22942 89
imp 22943 89
imp 279 22944
imp 22945 89
imp 22946 89
imp 264 22947
imp 22948 89
imp 22949 89
all 22950
imp 22951 89
imp 22952 89
all 22953
imp 22954 89
imp 22955 89
all 22956
imp 22957 89
imp 22958 89
all 22959
imp 22960 89
imp 22961 89
all 22962
imp 22963 89
imp 22964 89
all 22965
imp 22966 89
= 2543 5777
imp 22968 89
all 22969
imp 22970 89
+ 5782 480
= 255 22972
imp 22973 89
all 22974
imp 22975 89
imp 22976 89
imp 22971 22977
imp 22978 89
= 1318 5792
imp 22980 89
all 22981
imp 22982 89
+ 5797 311
= 142 22984
imp 22985 89
all 22986
imp 22987 89
imp 22988 89
imp 22983 22989
imp 22990 89
= 1123 5807
imp 22992 89
all 22993
imp 22994 89
+ 5812 304
= 17 22996
imp 22997 89
all 22998
imp 22999 89
imp 23000 89
imp 22995 23001
imp 23002 89
imp 23003 89
imp 22991 23004
imp 23005 89
imp 23006 89
imp 22979 23007
imp 23008 89
imp 23009 89
imp 5774 23010
imp 23011 89
imp 23012 89
imp 294 23013
imp 23014 89
imp 23015 89
imp 279 23016
imp 23017 89
imp 23018 89
imp 264 23019
imp 23020 89
imp 23021 89
all 23022
imp 23023 89
imp 23024 89
all 23025
imp 23026 89
imp 23027 89
all 23028
imp 23029 89
imp 23030 89
all 23031
imp 23032 89
imp 23033 89
all 23034
imp 23035 89
imp 23036 89
all 23037
imp 23038 89
= 297 8152
imp 23040 89
all 23041
imp 23042 89
imp 23043 435
all 23044
all 23045
all 23046
all 23047
all 23048
all 23049
all 23050
* 21428 248
s 23052
= 2714 23053
imp 23054 89
all 23055
imp 23056 89
* 1 23053
+ 23058 2529
= 255 23059
imp 23060 89
all 23061
imp 23062 89
imp 23063 89
imp 23057 23064
imp 23065 89
* 21428 127
s 23067
= 2543 23068
imp 23069 89
all 23070
imp 23071 89
* 1 23068
+ 23073 480
= 142 23074
imp 23075 89
all 23076
imp 23077 89
imp 23078 89
imp 23072 23079
imp 23080 89
* 21428 5
s 23082
= 1318 23083
imp 23084 89
all 23085
imp 23086 89
* 1 23083
+ 23088 311
= 17 23089
imp 23090 89
all 23091
imp 23092 89
imp 23093 89
imp 23087 23094
imp 23095 89
imp 23096 89
imp 23081 23097
imp 23098 89
imp 23099 89
imp 23066 23100
imp 23101 89
imp 23102 89
imp 23051 23103
imp 23104 89
imp 23105 89
imp 294 23106
imp 23107 89
imp 23108 89
imp 279 23109
imp 23110 89
imp 23111 89
imp 264 23112
imp 23113 89
imp 23114 89
all 23115
imp 23116 89
imp 23117 89
all 23118
imp 23119 89
imp 23120 89
all 23121
imp 23122 89
imp 23123 89
all 23124
imp 23125 89
imp 23126 89
all 23127
imp 23128 89
imp 23129 89
all 23130
imp 23131 89
= 1141 5280
imp 23133 89
all 23134
imp 23135 89
+ 5285 330
= 17 23137
imp 23138 89
all 23139
imp 23140 89
imp 23141 89
imp 23136 23142
imp 23143 89
= 184 1587
imp 23145 89
all 23146
imp 23147 89
* 183 349
s 23149
= 7 23150
imp 23151 89
all 23152
imp 23153 89
* 1 23150
+ 23155 5
= 323 23156
imp 23157 89
all 23158
imp 23159 89
imp 23160 89
imp 23154 23161
imp 23162 89
imp 23163 685
imp 23148 23164
all 23165
all 23166
imp 23167 89
imp 23144 23168
imp 23169 89
imp 23170 89
all 23171
imp 23172 89
imp 23173 89
all 23174
= 360 5376
imp 23176 89
all 23177
imp 23178 89
+ 5381 127
= 17 23180
imp 23181 89
all 23182
imp 23183 89
imp 23184 89
imp 23179 23185
imp 23186 89
= 184 3054
imp 23188 89
all 23189
imp 23190 89
* 183 323
s 23192
= 7 23193
imp 23194 89
all 23195
imp 23196 89
* 1 23193
+ 23198 5
= 330 23199
imp 23200 89
all 23201
imp 23202 89
imp 23203 89
imp 23197 23204
imp 23205 89
imp 23206 685
imp 23191 23207
all 23208
all 23209
imp 23210 89
imp 23187 23211
imp 23212 89
imp 23213 89
all 23214
imp 23215 89
imp 23216 89
all 23217
imp 23218 89
* 183 330
s 23220
= 7 23221
imp 23222 89
all 23223
imp 23224 89
* 1 23221
+ 23226 5
= 304 23227
imp 23228 89
all 23229
imp 23230 89
imp 23231 89
imp 23225 23232
imp 23233 89
imp 23234 685
imp 1036 23235
all 23236
all 23237
imp 23238 89
imp 1032 23239
imp 23240 89
imp 23241 89
all 23242
imp 23243 89
imp 23244 89
all 23245
imp 23246 89
all 23247
= 311 1044
imp 23249 89
all 23250
imp 23251 89
imp 23252 89
imp 1042 23253
imp 23254 89
imp 23255 685
imp 1036 23256
all 23257
all 23258
imp 23259 89
imp 1032 23260
imp 23261 89
imp 23262 89
all 23263
imp 23264 89
imp 23265 89
all 23266
imp 23267 89
all 23268
all 23269
spec 1067 248 2443
spec 23270 142 23271
spec 23248 1122 23272
spec 23219 342 23273
imp 20716 435
all 23275
all 23276
all 23277
all 23278
all 23279
all 23280
all 23281
s 1210
* 23283 248
s 23284
= 2842 23285
imp 23286 89
all 23287
imp 23288 89
* 1 23285
+ 23290 2700
= 255 23291
imp 23292 89
all 23293
imp 23294 89
imp 23295 89
imp 23289 23296
imp 23297 89
* 23283 127
s 23299
= 2714 23300
imp 23301 89
all 23302
imp 23303 89
* 1 23300
+ 23305 2529
= 142 23306
imp 23307 89
all 23308
imp 23309 89
imp 23310 89
imp 23304 23311
imp 23312 89
* 23283 5
s 23314
= 2543 23315
imp 23316 89
all 23317
imp 23318 89
* 1 23315
+ 23320 480
= 17 23321
imp 23322 89
all 23323
imp 23324 89
imp 23325 89
imp 23319 23326
imp 23327 89
imp 23328 89
imp 23313 23329
imp 23330 89
imp 23331 89
imp 23298 23332
imp 23333 89
imp 23334 89
imp 23282 23335
imp 23336 89
imp 23337 89
imp 294 23338
imp 23339 89
imp 23340 89
imp 279 23341
imp 23342 89
imp 23343 89
imp 264 23344
imp 23345 89
imp 23346 89
all 23347
imp 23348 89
imp 23349 89
all 23350
imp 23351 89
imp 23352 89
all 23353
imp 23354 89
imp 23355 89
all 23356
imp 23357 89
imp 23358 89
all 23359
imp 23360 89
imp 23361 89
all 23362
imp 23363 89
s 5857
= 297 23365
imp 23366 89
all 23367
imp 23368 89
imp 23369 435
all 23370
all 23371
all 23372
all 23373
all 23374
all 23375
all 23376
s 5871
* 23378 248
s 23379
= 2944 23380
imp 23381 89
all 23382
imp 23383 89
* 1 23380
+ 23385 1586
= 255 23386
imp 23387 89
all 23388
imp 23389 89
imp 23390 89
imp 23384 23391
imp 23392 89
* 23378 127
s 23394
= 2842 23395
imp 23396 89
all 23397
imp 23398 89
* 1 23395
+ 23400 2700
= 142 23401
imp 23402 89
all 23403
imp 23404 89
imp 23405 89
imp 23399 23406
imp 23407 89
* 23378 5
s 23409
= 2714 23410
imp 23411 89
all 23412
imp 23413 89
* 1 23410
+ 23415 2529
= 17 23416
imp 23417 89
all 23418
imp 23419 89
imp 23420 89
imp 23414 23421
imp 23422 89
imp 23423 89
imp 23408 23424
imp 23425 89
imp 23426 89
imp 23393 23427
imp 23428 89
imp 23429 89
imp 23377 23430
imp 23431 89
imp 23432 89
imp 294 23433
imp 23434 89
imp 23435 89
imp 279 23436
imp 23437 89
imp 23438 89
imp 264 23439
imp 23440 89
imp 23441 89
all 23442
imp 23443 89
imp 23444 89
all 23445
imp 23446 89
imp 23447 89
all 23448
imp 23449 89
imp 23450 89
all 23451
imp 23452 89
imp 23453 89
all 23454
imp 23455 89
imp 23456 89
all 23457
imp 23458 89
= 1123 5596
imp 23460 89
all 23461
imp 23462 89
+ 5601 304
= 17 23464
imp 23465 89
all 23466
imp 23467 89
imp 23468 89
imp 23463 23469
imp 23470 89
= 184 5439
imp 23472 89
all 23473
imp 23474 89
imp 23475 23164
all 23476
all 23477
imp 23478 89
imp 23471 23479
imp 23480 89
imp 23481 89
all 23482
imp 23483 89
imp 23484 89
all 23485
= 360 5807
imp 23487 89
all 23488
imp 23489 89
+ 5812 127
= 17 23491
imp 23492 89
all 23493
imp 23494 89
imp 23495 89
imp 23490 23496
imp 23497 89
= 184 1210
imp 23499 89
all 23500
imp 23501 89
imp 23502 23207
all 23503
all 23504
imp 23505 89
imp 23498 23506
imp 23507 89
imp 23508 89
all 23509
imp 23510 89
imp 23511 89
all 23512
imp 23513 89
spec 23248 2542 23272
spec 23514 349 23515
s 7645
= 297 23517
imp 23518 89
all 23519
imp 23520 89
imp 23521 435
all 23522
all 23523
all 23524
all 23525
all 23526
all 23527
all 23528
s 5235
* 23530 248
s 23531
= 3055 23532
imp 23533 89
all 23534
imp 23535 89
* 1 23532
+ 23537 2931
= 255 23538
imp 23539 89
all 23540
imp 23541 89
imp 23542 89
imp 23536 23543
imp 23544 89
* 23530 127
s 23546
= 2944 23547
imp 23548 89
all 23549
imp 23550 89
* 1 23547
+ 23552 1586
= 142 23553
imp 23554 89
all 23555
imp 23556 89
imp 23557 89
imp 23551 23558
imp 23559 89
* 23530 5
s 23561
= 2842 23562
imp 23563 89
all 23564
imp 23565 89
* 1 23562
+ 23567 2700
= 17 23568
imp 23569 89
all 23570
imp 23571 89
imp 23572 89
imp 23566 23573
imp 23574 89
imp 23575 89
imp 23560 23576
imp 23577 89
imp 23578 89
imp 23545 23579
imp 23580 89
imp 23581 89
imp 23529 23582
imp 23583 89
imp 23584 89
imp 294 23585
imp 23586 89
imp 23587 89
imp 279 23588
imp 23589 89
imp 23590 89
imp 264 23591
imp 23592 89
imp 23593 89
all 23594
imp 23595 89
imp 23596 89
all 23597
imp 23598 89
imp 23599 89
all 23600
imp 23601 89
imp 23602 89
all 23603
imp 23604 89
imp 23605 89
all 23606
imp 23607 89
imp 23608 89
all 23609
imp 23610 89
s 7789
= 297 23612
imp 23613 89
all 23614
imp 23615 89
imp 23616 435
all 23617
all 23618
all 23619
all 23620
all 23621
all 23622
all 23623
s 5331
* 23625 248
s 23626
= 21378 23627
imp 23628 89
all 23629
imp 23630 89
* 1 23627
+ 23632 3041
= 255 23633
imp 23634 89
all 23635
imp 23636 89
imp 23637 89
imp 23631 23638
imp 23639 89
* 23625 127
s 23641
= 3055 23642
imp 23643 89
all 23644
imp 23645 89
* 1 23642
+ 23647 2931
= 142 23648
imp 23649 89
all 23650
imp 23651 89
imp 23652 89
imp 23646 23653
imp 23654 89
* 23625 5
s 23656
= 2944 23657
imp 23658 89
all 23659
imp 23660 89
* 1 23657
+ 23662 1586
= 17 23663
imp 23664 89
all 23665
imp 23666 89
imp 23667 89
imp 23661 23668
imp 23669 89
imp 23670 89
imp 23655 23671
imp 23672 89
imp 23673 89
imp 23640 23674
imp 23675 89
imp 23676 89
imp 23624 23677
imp 23678 89
imp 23679 89
imp 294 23680
imp 23681 89
imp 23682 89
imp 279 23683
imp 23684 89
imp 23685 89
imp 264 23686
imp 23687 89
imp 23688 89
all 23689
imp 23690 89
imp 23691 89
all 23692
imp 23693 89
imp 23694 89
all 23695
imp 23696 89
imp 23697 89
all 23698
imp 23699 89
imp 23700 89
all 23701
imp 23702 89
imp 23703 89
all 23704
imp 23705 89
= 184 5871
imp 23707 89
all 23708
imp 23709 89
imp 23710 23164
all 23711
all 23712
imp 23713 89
imp 23096 23714
imp 23715 89
imp 23716 89
all 23717
imp 23718 89
imp 23719 89
all 23720
= 360 23315
imp 23722 89
all 23723
imp 23724 89
+ 23320 127
= 17 23726
imp 23727 89
all 23728
imp 23729 89
imp 23730 89
imp 23725 23731
imp 23732 89
= 184 5235
imp 23734 89
all 23735
imp 23736 89
imp 23737 23207
all 23738
all 23739
imp 23740 89
imp 23733 23741
imp 23742 89
imp 23743 89
all 23744
imp 23745 89
imp 23746 89
all 23747
imp 23748 89
spec 23248 2841 23272
spec 23749 323 23750
s 7928
= 297 23752
imp 23753 89
all 23754
imp 23755 89
imp 23756 435
all 23757
all 23758
all 23759
all 23760
all 23761
all 23762
all 23763
+ 1210 1
s 5551
* 23766 248
s 23767
= 23765 23768
imp 23769 89
all 23770
imp 23771 89
* 1 23768
+ 23773 1109
= 255 23774
imp 23775 89
all 23776
imp 23777 89
imp 23778 89
imp 23772 23779
imp 23780 89
* 23766 127
s 23782
= 21378 23783
imp 23784 89
all 23785
imp 23786 89
* 1 23783
+ 23788 3041
= 142 23789
imp 23790 89
all 23791
imp 23792 89
imp 23793 89
imp 23787 23794
imp 23795 89
* 23766 5
s 23797
= 3055 23798
imp 23799 89
all 23800
imp 23801 89
* 1 23798
+ 23803 2931
= 17 23804
imp 23805 89
all 23806
imp 23807 89
imp 23808 89
imp 23802 23809
imp 23810 89
imp 23811 89
imp 23796 23812
imp 23813 89
imp 23814 89
imp 23781 23815
imp 23816 89
imp 23817 89
imp 23764 23818
imp 23819 89
imp 23820 89
imp 294 23821
imp 23822 89
imp 23823 89
imp 279 23824
imp 23825 89
imp 23826 89
imp 264 23827
imp 23828 89
imp 23829 89
all 23830
imp 23831 89
imp 23832 89
all 23833
imp 23834 89
imp 23835 89
all 23836
imp 23837 89
imp 23838 89
all 23839
imp 23840 89
imp 23841 89
all 23842
imp 23843 89
imp 23844 89
all 23845
imp 23846 89
s 8032
= 297 23848
imp 23849 89
all 23850
imp 23851 89
imp 23852 435
all 23853
all 23854
all 23855
all 23856
all 23857
all 23858
all 23859
+ 5871 1
s 5762
* 23862 248
s 23863
= 23861 23864
imp 23865 89
all 23866
imp 23867 89
* 1 23864
+ 23869 5870
= 255 23870
imp 23871 89
all 23872
imp 23873 89
imp 23874 89
imp 23868 23875
imp 23876 89
* 23862 127
s 23878
= 23765 23879
imp 23880 89
all 23881
imp 23882 89
* 1 23879
+ 23884 1109
= 142 23885
imp 23886 89
all 23887
imp 23888 89
imp 23889 89
imp 23883 23890
imp 23891 89
* 23862 5
s 23893
= 21378 23894
imp 23895 89
all 23896
imp 23897 89
* 1 23894
+ 23899 3041
= 17 23900
imp 23901 89
all 23902
imp 23903 89
imp 23904 89
imp 23898 23905
imp 23906 89
imp 23907 89
imp 23892 23908
imp 23909 89
imp 23910 89
imp 23877 23911
imp 23912 89
imp 23913 89
imp 23860 23914
imp 23915 89
imp 23916 89
imp 294 23917
imp 23918 89
imp 23919 89
imp 279 23920
imp 23921 89
imp 23922 89
imp 264 23923
imp 23924 89
imp 23925 89
all 23926
imp 23927 89
imp 23928 89
all 23929
imp 23930 89
imp 23931 89
all 23932
imp 23933 89
imp 23934 89
all 23935
imp 23936 89
imp 23937 89
all 23938
imp 23939 89
imp 23940 89
all 23941
imp 23942 89
= 330 257
imp 23944 89
all 23945
imp 23946 89
imp 23947 89
imp 254 23948
imp 23949 89
= 2931 313
imp 23951 89
all 23952
imp 23953 89
imp 23954 89
imp 310 23955
imp 23956 89
= 2931 369
imp 23958 89
all 23959
imp 23960 89
imp 23961 89
imp 367 23962
imp 23963 89
imp 23964 431
imp 358 23965
imp 339 23966
imp 23957 23967
imp 23756 23968
all 23969
all 23970
all 23971
all 23972
all 23973
all 23974
all 23975
= 330 23774
imp 23977 89
all 23978
imp 23979 89
imp 23980 89
imp 23772 23981
imp 23982 89
imp 23983 23815
imp 23984 89
imp 23985 89
imp 23976 23986
imp 23987 89
imp 23988 89
imp 294 23989
imp 23990 89
imp 23991 89
imp 279 23992
imp 23993 89
imp 23994 89
imp 23950 23995
imp 23996 89
imp 23997 89
all 23998
imp 23999 89
imp 24000 89
all 24001
imp 24002 89
imp 24003 89
all 24004
imp 24005 89
imp 24006 89
all 24007
imp 24008 89
imp 24009 89
all 24010
imp 24011 89
spec 23941 248 2443
imp 19739 431
imp 358 24014
imp 339 24015
imp 19702 24016
imp 23616 24017
all 24018
all 24019
all 24020
all 24021
all 24022
all 24023
all 24024
* 23625 349
s 24026
= 21378 24027
imp 24028 89
all 24029
imp 24030 89
* 1 24027
+ 24032 3041
= 323 24033
imp 24034 89
all 24035
imp 24036 89
imp 24037 89
imp 24031 24038
imp 24039 89
imp 24040 23674
imp 24041 89
imp 24042 89
imp 24025 24043
imp 24044 89
imp 24045 89
imp 294 24046
imp 24047 89
imp 24048 89
imp 279 24049
imp 24050 89
imp 24051 89
imp 19667 24052
imp 24053 89
imp 24054 89
all 24055
imp 24056 89
imp 24057 89
all 24058
imp 24059 89
imp 24060 89
all 24061
imp 24062 89
imp 24063 89
all 24064
imp 24065 89
spec 24010 142 2443
= 295 272
imp 24068 89
all 24069
imp 24070 89
imp 24071 89
imp 270 24072
imp 24073 89
= 480 332
imp 24075 89
all 24076
imp 24077 89
imp 24078 89
imp 329 24079
imp 24080 89
= 480 384
imp 24082 89
all 24083
imp 24084 89
imp 24085 89
imp 382 24086
imp 24087 89
imp 24088 430
imp 19919 24089
imp 358 24090
imp 24081 24091
imp 19877 24092
imp 23521 24093
all 24094
all 24095
all 24096
all 24097
all 24098
all 24099
all 24100
* 23530 342
s 24102
= 3055 24103
imp 24104 89
all 24105
imp 24106 89
* 1 24103
+ 24108 2931
= 349 24109
imp 24110 89
all 24111
imp 24112 89
imp 24113 89
imp 24107 24114
imp 24115 89
= 295 23553
imp 24117 89
all 24118
imp 24119 89
imp 24120 89
imp 23551 24121
imp 24122 89
imp 24123 23576
imp 24124 89
imp 24125 89
imp 24116 24126
imp 24127 89
imp 24128 89
imp 24101 24129
imp 24130 89
imp 24131 89
imp 294 24132
imp 24133 89
imp 24134 89
imp 24074 24135
imp 24136 89
imp 24137 89
imp 19512 24138
imp 24139 89
imp 24140 89
all 24141
imp 24142 89
imp 24143 89
all 24144
imp 24145 89
imp 24146 89
all 24147
imp 24148 89
spec 24064 127 2443
= 303 19704
imp 24151 89
all 24152
imp 24153 89
+ 19709 255
= 2529 24155
imp 24156 89
all 24157
imp 24158 89
imp 24159 89
imp 24154 24160
imp 24161 89
= 322 306
imp 24163 89
all 24164
imp 24165 89
+ 312 248
= 311 24167
imp 24168 89
all 24169
imp 24170 89
imp 24171 89
imp 24166 24172
imp 24173 89
= 360 19741
imp 24175 89
all 24176
imp 24177 89
+ 19746 127
= 2529 24179
imp 24180 89
all 24181
imp 24182 89
imp 24183 89
imp 24178 24184
imp 24185 89
= 184 363
imp 24187 89
all 24188
imp 24189 89
+ 368 17
= 311 24191
imp 24192 89
all 24193
imp 24194 89
imp 24195 89
imp 24190 24196
imp 24197 89
imp 24198 430
imp 24186 24199
imp 358 24200
imp 24174 24201
imp 24162 24202
imp 23369 24203
all 24204
all 24205
all 24206
all 24207
all 24208
all 24209
all 24210
* 23378 295
s 24212
= 2944 24213
imp 24214 89
all 24215
imp 24216 89
* 1 24213
+ 24218 1586
= 342 24219
imp 24220 89
all 24221
imp 24222 89
imp 24223 89
imp 24217 24224
imp 24225 89
= 2842 23380
imp 24227 89
all 24228
imp 24229 89
+ 23385 2700
= 255 24231
imp 24232 89
all 24233
imp 24234 89
imp 24235 89
imp 24230 24236
imp 24237 89
imp 24238 23424
imp 24239 89
imp 24240 89
imp 24226 24241
imp 24242 89
imp 24243 89
imp 24211 24244
imp 24245 89
imp 24246 89
imp 294 24247
imp 24248 89
imp 24249 89
imp 264 24250
imp 24251 89
imp 24252 89
imp 19680 24253
imp 24254 89
imp 24255 89
all 24256
imp 24257 89
imp 24258 89
all 24259
imp 24260 89
spec 24147 17 2443
= 127 287
imp 24263 89
all 24264
imp 24265 89
imp 24266 89
imp 285 24267
imp 24268 89
= 303 19879
imp 24270 89
all 24271
imp 24272 89
+ 19884 255
= 480 24274
imp 24275 89
all 24276
imp 24277 89
imp 24278 89
imp 24273 24279
imp 24280 89
= 322 19894
imp 24282 89
all 24283
imp 24284 89
+ 19899 248
= 304 24286
imp 24287 89
all 24288
imp 24289 89
imp 24290 89
imp 24285 24291
imp 24292 89
= 323 351
imp 24294 89
all 24295
imp 24296 89
imp 24297 89
imp 348 24298
imp 24299 89
= 360 19921
imp 24301 89
all 24302
imp 24303 89
+ 19926 127
= 480 24305
imp 24306 89
all 24307
imp 24308 89
imp 24309 89
imp 24304 24310
imp 24311 89
= 184 19936
imp 24313 89
all 24314
imp 24315 89
+ 19941 17
= 304 24317
imp 24318 89
all 24319
imp 24320 89
imp 24321 89
imp 24316 24322
imp 24323 89
= 323 399
imp 24325 89
all 24326
imp 24327 89
imp 24328 89
imp 397 24329
imp 24330 89
imp 24331 429
imp 24324 24332
imp 24312 24333
imp 24300 24334
imp 24293 24335
imp 24281 24336
imp 20716 24337
all 24338
all 24339
all 24340
all 24341
all 24342
all 24343
all 24344
* 23283 255
s 24346
= 2842 24347
imp 24348 89
all 24349
imp 24350 89
* 1 24347
+ 24352 2700
= 295 24353
imp 24354 89
all 24355
imp 24356 89
imp 24357 89
imp 24351 24358
imp 24359 89
* 23283 142
s 24361
= 2714 24362
imp 24363 89
all 24364
imp 24365 89
* 1 24362
+ 24367 2529
= 248 24368
imp 24369 89
all 24370
imp 24371 89
imp 24372 89
imp 24366 24373
imp 24374 89
= 127 23321
imp 24376 89
all 24377
imp 24378 89
imp 24379 89
imp 23319 24380
imp 24381 89
imp 24382 89
imp 24375 24383
imp 24384 89
imp 24385 89
imp 24360 24386
imp 24387 89
imp 24388 89
imp 24345 24389
imp 24390 89
imp 24391 89
imp 24269 24392
imp 24393 89
imp 24394 89
imp 19865 24395
imp 24396 89
imp 24397 89
imp 19852 24398
imp 24399 89
imp 24400 89
all 24401
imp 24402 89
spec 24259 5 2443
spec 24401 1 2443
= 577 5439
imp 24406 89
all 24407
imp 24408 89
= 577 1210
imp 24410 89
all 24411
imp 24412 89
= 7 19213
imp 24414 89
all 24415
imp 24416 89
+ 19218 5
= 311 24418
imp 24419 89
all 24420
imp 24421 89
imp 24422 89
imp 24417 24423
imp 24424 89
imp 24425 21862
imp 24413 24426
* 183 311
s 24428
= 7 24429
imp 24430 89
all 24431
imp 24432 89
* 1 24429
+ 24434 5
= 480 24435
imp 24436 89
all 24437
imp 24438 89
imp 24439 89
imp 24433 24440
imp 24441 89
imp 24442 1051
imp 23710 24443
all 24444
spec 24445 0 2443
spec 24427 51 24446
spec 581 2931 2443
mp 24409 24447 24448
mp 19353 24449 2443
mp 264 2443 24450
= 7 19486
imp 24452 89
all 24453
imp 24454 89
+ 19491 5
= 330 24456
imp 24457 89
all 24458
imp 24459 89
imp 24460 89
imp 24455 24461
imp 24462 89
imp 24463 21973
imp 24413 24464
imp 23234 18858
imp 23710 24466
all 24467
spec 24468 0 2443
spec 24465 51 24469
mp 24409 24470 24448
mp 19667 24471 2443
mp 279 2443 24472
= 7 11051
imp 24474 89
all 24475
imp 24476 89
+ 19504 5
= 349 24478
imp 24479 89
all 24480
imp 24481 89
imp 24482 89
imp 24477 24483
imp 24484 89
imp 24485 22085
imp 24413 24486
spec 23712 0 2443
spec 24487 51 24488
mp 24409 24489 24448
mp 19680 24490 2443
mp 294 2443 24491
= 255 5111
imp 24493 89
= 7 19741
imp 24495 89
all 24496
imp 24497 89
+ 19746 5
= 2529 24499
imp 24500 89
all 24501
imp 24502 89
imp 24503 89
imp 24498 24504
imp 24505 89
= 184 19726
imp 24507 89
all 24508
imp 24509 89
+ 19731 17
= 1586 24511
imp 24512 89
all 24513
imp 24514 89
imp 24515 89
imp 24510 24516
imp 24517 89
= 341 19704
imp 24519 89
all 24520
imp 24521 89
+ 19709 142
= 2529 24523
imp 24524 89
all 24525
imp 24526 89
imp 24527 89
imp 24522 24528
imp 24529 89
= 322 19689
imp 24531 89
all 24532
imp 24533 89
+ 19694 248
= 1586 24535
imp 24536 89
all 24537
imp 24538 89
imp 24539 89
imp 24534 24540
imp 24541 89
= 1242 5646
imp 24543 89
all 24544
imp 24545 89
* 1241 3041
s 24547
= 297 24548
imp 24549 89
all 24550
imp 24551 89
* 1 24548
+ 24553 295
= 1109 24554
imp 24555 89
all 24556
imp 24557 89
imp 24558 89
imp 24552 24559
imp 24560 89
* 1241 1586
s 24562
= 303 24563
imp 24564 89
all 24565
imp 24566 89
* 1 24563
+ 24568 255
= 2931 24569
imp 24570 89
all 24571
imp 24572 89
imp 24573 89
imp 24567 24574
imp 24575 89
* 1241 2529
s 24577
= 322 24578
imp 24579 89
all 24580
imp 24581 89
* 1 24578
+ 24583 248
= 2700 24584
imp 24585 89
all 24586
imp 24587 89
imp 24588 89
imp 24582 24589
imp 24590 89
* 3504 3041
s 24592
= 341 24593
imp 24594 89
all 24595
imp 24596 89
* 1 24593
+ 24598 142
= 1109 24599
imp 24600 89
all 24601
imp 24602 89
imp 24603 89
imp 24597 24604
imp 24605 89
* 3504 1586
s 24607
= 360 24608
imp 24609 89
all 24610
imp 24611 89
* 1 24608
+ 24613 127
= 2931 24614
imp 24615 89
all 24616
imp 24617 89
imp 24618 89
imp 24612 24619
imp 24620 89
* 3504 2529
s 24622
= 7 24623
imp 24624 89
all 24625
imp 24626 89
* 1 24623
+ 24628 5
= 2700 24629
imp 24630 89
all 24631
imp 24632 89
imp 24633 89
imp 24627 24634
imp 24635 89
imp 24636 20125
imp 24621 24637
imp 24606 24638
imp 24591 24639
imp 24576 24640
imp 24561 24641
imp 24546 24642
= 1224 5857
imp 24644 89
all 24645
imp 24646 89
* 1223 1109
s 24648
= 1242 24649
imp 24650 89
all 24651
imp 24652 89
* 1 24649
+ 24654 342
= 5870 24655
imp 24656 89
all 24657
imp 24658 89
imp 24659 89
imp 24653 24660
imp 24661 89
* 1223 2931
s 24663
= 297 24664
imp 24665 89
all 24666
imp 24667 89
* 1 24664
+ 24669 295
= 3041 24670
imp 24671 89
all 24672
imp 24673 89
imp 24674 89
imp 24668 24675
imp 24676 89
* 1223 2700
s 24678
= 303 24679
imp 24680 89
all 24681
imp 24682 89
* 1 24679
+ 24684 255
= 1586 24685
imp 24686 89
all 24687
imp 24688 89
imp 24689 89
imp 24683 24690
imp 24691 89
* 3698 1109
s 24693
= 322 24694
imp 24695 89
all 24696
imp 24697 89
* 1 24694
+ 24699 248
= 5870 24700
imp 24701 89
all 24702
imp 24703 89
imp 24704 89
imp 24698 24705
imp 24706 89
* 3698 2931
s 24708
= 184 24709
imp 24710 89
all 24711
imp 24712 89
* 1 24709
+ 24714 17
= 3041 24715
imp 24716 89
all 24717
imp 24718 89
imp 24719 89
imp 24713 24720
imp 24721 89
* 3698 2700
s 24723
= 7 24724
imp 24725 89
all 24726
imp 24727 89
* 1 24724
+ 24729 5
= 1586 24730
imp 24731 89
all 24732
imp 24733 89
imp 24734 89
imp 24728 24735
imp 24736 89
imp 24737 20243
imp 24722 24738
imp 24707 24739
imp 24692 24740
imp 24677 24741
imp 24662 24742
imp 24647 24743
all 24744
= 1158 7645
imp 24746 89
all 24747
imp 24748 89
* 1157 5870
s 24750
= 1224 24751
imp 24752 89
all 24753
imp 24754 89
* 1 24751
+ 24756 349
= 5234 24757
imp 24758 89
all 24759
imp 24760 89
imp 24761 89
imp 24755 24762
imp 24763 89
* 1157 3041
s 24765
= 1242 24766
imp 24767 89
all 24768
imp 24769 89
* 1 24766
+ 24771 342
= 1109 24772
imp 24773 89
all 24774
imp 24775 89
imp 24776 89
imp 24770 24777
imp 24778 89
* 1157 1586
s 24780
= 297 24781
imp 24782 89
all 24783
imp 24784 89
* 1 24781
+ 24786 295
= 2931 24787
imp 24788 89
all 24789
imp 24790 89
imp 24791 89
imp 24785 24792
imp 24793 89
* 1600 5870
s 24795
= 360 24796
imp 24797 89
all 24798
imp 24799 89
* 1 24796
+ 24801 127
= 5234 24802
imp 24803 89
all 24804
imp 24805 89
imp 24806 89
imp 24800 24807
imp 24808 89
* 1600 3041
s 24810
= 184 24811
imp 24812 89
all 24813
imp 24814 89
* 1 24811
+ 24816 17
= 1109 24817
imp 24818 89
all 24819
imp 24820 89
imp 24821 89
imp 24815 24822
imp 24823 89
* 1600 1586
s 24825
= 7 24826
imp 24827 89
all 24828
imp 24829 89
* 1 24826
+ 24831 5
= 2931 24832
imp 24833 89
all 24834
imp 24835 89
imp 24836 89
imp 24830 24837
imp 24838 89
imp 24839 20361
imp 24824 24840
imp 24809 24841
imp 24794 24842
imp 24779 24843
imp 24764 24844
imp 24749 24845
all 24846
all 24847
= 1141 7789
imp 24849 89
all 24850
imp 24851 89
* 1140 5234
s 24853
= 1158 24854
imp 24855 89
all 24856
imp 24857 89
* 1 24854
+ 24859 323
= 5330 24860
imp 24861 89
all 24862
imp 24863 89
imp 24864 89
imp 24858 24865
imp 24866 89
* 1140 1109
s 24868
= 1224 24869
imp 24870 89
all 24871
imp 24872 89
* 1 24869
+ 24874 349
= 5870 24875
imp 24876 89
all 24877
imp 24878 89
imp 24879 89
imp 24873 24880
imp 24881 89
* 1140 2931
s 24883
= 341 24884
imp 24885 89
all 24886
imp 24887 89
* 1 24884
+ 24889 142
= 3041 24890
imp 24891 89
all 24892
imp 24893 89
imp 24894 89
imp 24888 24895
imp 24896 89
* 6066 5234
s 24898
= 360 24899
imp 24900 89
all 24901
imp 24902 89
* 1 24899
+ 24904 127
= 5330 24905
imp 24906 89
all 24907
imp 24908 89
imp 24909 89
imp 24903 24910
imp 24911 89
* 6066 1109
s 24913
= 184 24914
imp 24915 89
all 24916
imp 24917 89
* 1 24914
+ 24919 17
= 5870 24920
imp 24921 89
all 24922
imp 24923 89
imp 24924 89
imp 24918 24925
imp 24926 89
* 6066 2931
s 24928
= 7 24929
imp 24930 89
all 24931
imp 24932 89
* 1 24929
+ 24934 5
= 3041 24935
imp 24936 89
all 24937
imp 24938 89
imp 24939 89
imp 24933 24940
imp 24941 89
imp 24942 20483
imp 24927 24943
imp 24912 24944
imp 24897 24945
imp 24882 24946
imp 24867 24947
imp 24852 24948
all 24949
all 24950
all 24951
= 1123 7928
imp 24953 89
all 24954
imp 24955 89
* 1122 5330
s 24957
= 1141 24958
imp 24959 89
all 24960
imp 24961 89
* 1 24958
+ 24963 330
= 5550 24964
imp 24965 89
all 24966
imp 24967 89
imp 24968 89
imp 24962 24969
imp 24970 89
* 1122 5870
s 24972
= 322 24973
imp 24974 89
all 24975
imp 24976 89
* 1 24973
+ 24978 248
= 5234 24979
imp 24980 89
all 24981
imp 24982 89
imp 24983 89
imp 24977 24984
imp 24985 89
* 1122 3041
s 24987
= 341 24988
imp 24989 89
all 24990
imp 24991 89
* 1 24988
+ 24993 142
= 1109 24994
imp 24995 89
all 24996
imp 24997 89
imp 24998 89
imp 24992 24999
imp 25000 89
* 6265 5330
s 25002
= 360 25003
imp 25004 89
all 25005
imp 25006 89
* 1 25003
+ 25008 127
= 5550 25009
imp 25010 89
all 25011
imp 25012 89
imp 25013 89
imp 25007 25014
imp 25015 89
* 6265 5870
s 25017
= 184 25018
imp 25019 89
all 25020
imp 25021 89
* 1 25018
+ 25023 17
= 5234 25024
imp 25025 89
all 25026
imp 25027 89
imp 25028 89
imp 25022 25029
imp 25030 89
* 6265 3041
s 25032
= 7 25033
imp 25034 89
all 25035
imp 25036 89
* 1 25033
+ 25038 5
= 1109 25039
imp 25040 89
all 25041
imp 25042 89
imp 25043 89
imp 25037 25044
imp 25045 89
imp 25046 20595
imp 25031 25047
imp 25016 25048
imp 25001 25049
imp 24986 25050
imp 24971 25051
imp 24956 25052
all 25053
all 25054
all 25055
all 25056
= 1318 8032
imp 25058 89
all 25059
imp 25060 89
* 1124 5550
s 25062
= 303 25063
imp 25064 89
all 25065
imp 25066 89
* 1 25063
+ 25068 255
= 5111 25069
imp 25070 89
all 25071
imp 25072 89
imp 25073 89
imp 25067 25074
imp 25075 89
* 1124 5234
s 25077
= 322 25078
imp 25079 89
all 25080
imp 25081 89
* 1 25078
+ 25083 248
= 5330 25084
imp 25085 89
all 25086
imp 25087 89
imp 25088 89
imp 25082 25089
imp 25090 89
* 1124 1109
s 25092
= 341 25093
imp 25094 89
all 25095
imp 25096 89
* 1 25093
+ 25098 142
= 5870 25099
imp 25100 89
all 25101
imp 25102 89
imp 25103 89
imp 25097 25104
imp 25105 89
* 1225 5550
s 25107
= 360 25108
imp 25109 89
all 25110
imp 25111 89
* 1 25108
+ 25113 127
= 5111 25114
imp 25115 89
all 25116
imp 25117 89
imp 25118 89
imp 25112 25119
imp 25120 89
* 1225 5234
s 25122
= 184 25123
imp 25124 89
all 25125
imp 25126 89
* 1 25123
+ 25128 17
= 5330 25129
imp 25130 89
all 25131
imp 25132 89
imp 25133 89
imp 25127 25134
imp 25135 89
* 1225 1109
s 25137
= 7 25138
imp 25139 89
all 25140
imp 25141 89
* 1 25138
+ 25143 5
= 5870 25144
imp 25145 89
all 25146
imp 25147 89
imp 25148 89
imp 25142 25149
imp 25150 89
imp 25151 429
imp 25136 25152
imp 25121 25153
imp 25106 25154
imp 25091 25155
imp 25076 25156
imp 25061 25157
all 25158
all 25159
all 25160
all 25161
all 25162
* 296 5111
s 25164
= 303 25165
imp 25166 89
all 25167
imp 25168 89
* 1 25165
+ 25170 255
= 5426 25171
imp 25172 89
all 25173
imp 25174 89
imp 25175 89
imp 25169 25176
imp 25177 89
* 296 5330
s 25179
= 322 25180
imp 25181 89
all 25182
imp 25183 89
* 1 25180
+ 25185 248
= 5550 25186
imp 25187 89
all 25188
imp 25189 89
imp 25190 89
imp 25184 25191
imp 25192 89
* 296 5870
s 25194
= 341 25195
imp 25196 89
all 25197
imp 25198 89
* 1 25195
+ 25200 142
= 5234 25201
imp 25202 89
all 25203
imp 25204 89
imp 25205 89
imp 25199 25206
imp 25207 89
* 361 5111
s 25209
= 360 25210
imp 25211 89
all 25212
imp 25213 89
* 1 25210
+ 25215 127
= 5426 25216
imp 25217 89
all 25218
imp 25219 89
imp 25220 89
imp 25214 25221
imp 25222 89
* 361 5330
s 25224
= 184 25225
imp 25226 89
all 25227
imp 25228 89
* 1 25225
+ 25230 17
= 5550 25231
imp 25232 89
all 25233
imp 25234 89
imp 25235 89
imp 25229 25236
imp 25237 89
* 361 5870
s 25239
= 7 25240
imp 25241 89
all 25242
imp 25243 89
* 1 25240
+ 25245 5
= 5234 25246
imp 25247 89
all 25248
imp 25249 89
imp 25250 89
imp 25244 25251
imp 25252 89
imp 25253 429
imp 25238 25254
imp 25223 25255
imp 25208 25256
imp 25193 25257
imp 25178 25258
imp 8143 25259
all 25260
all 25261
all 25262
all 25263
all 25264
all 25265
spec 25266 255 2443
spec 25163 248 25267
spec 25057 142 25268
spec 24952 127 25269
spec 24848 17 25270
spec 24745 5 25271
spec 24643 1 25272
mp 5430 25273 2443
= 184 23365
imp 25275 89
all 25276
imp 25277 89
* 183 1109
s 25279
= 7 25280
imp 25281 89
all 25282
imp 25283 89
* 1 25280
+ 25285 5
= 5870 25286
imp 25287 89
all 25288
imp 25289 89
imp 25290 89
imp 25284 25291
imp 25292 89
* 183 480
s 25294
= 7 25295
imp 25296 89
all 25297
imp 25298 89
* 1 25295
+ 25300 5
= 2529 25301
imp 25302 89
all 25303
imp 25304 89
imp 25305 89
imp 25299 25306
imp 25307 89
imp 25293 25308
imp 25278 25309
all 25310
all 25311
= 184 23517
imp 25313 89
all 25314
imp 25315 89
* 183 5870
s 25317
= 7 25318
imp 25319 89
all 25320
imp 25321 89
* 1 25318
+ 25323 5
= 5234 25324
imp 25325 89
all 25326
imp 25327 89
imp 25328 89
imp 25322 25329
imp 25330 89
* 183 2529
s 25332
= 7 25333
imp 25334 89
all 25335
imp 25336 89
* 1 25333
+ 25338 5
= 2700 25339
imp 25340 89
all 25341
imp 25342 89
imp 25343 89
imp 25337 25344
imp 25345 89
imp 25331 25346
imp 25316 25347
all 25348
all 25349
= 1242 8258
imp 25351 89
all 25352
imp 25353 89
* 1241 311
s 25355
= 7 25356
imp 25357 89
all 25358
imp 25359 89
* 1 25356
+ 25361 5
= 480 25362
imp 25363 89
all 25364
imp 25365 89
imp 25366 89
imp 25360 25367
imp 25368 89
= 7 24548
imp 25370 89
all 25371
imp 25372 89
+ 24553 5
= 1109 25374
imp 25375 89
all 25376
imp 25377 89
imp 25378 89
imp 25373 25379
imp 25380 89
imp 25369 25381
imp 25354 25382
imp 25350 25383
= 184 23612
imp 25385 89
all 25386
imp 25387 89
* 183 5234
s 25389
= 7 25390
imp 25391 89
all 25392
imp 25393 89
* 1 25390
+ 25395 5
= 5330 25396
imp 25397 89
all 25398
imp 25399 89
imp 25400 89
imp 25394 25401
imp 25402 89
* 183 2700
s 25404
= 7 25405
imp 25406 89
all 25407
imp 25408 89
* 1 25405
+ 25410 5
= 1586 25411
imp 25412 89
all 25413
imp 25414 89
imp 25415 89
imp 25409 25416
imp 25417 89
imp 25403 25418
imp 25388 25419
all 25420
all 25421
imp 25308 25293
imp 25278 25423
imp 25422 25424
all 25425
* 183 5330
s 25427
= 7 25428
imp 25429 89
all 25430
imp 25431 89
* 1 25428
+ 25433 5
= 5550 25434
imp 25435 89
all 25436
imp 25437 89
imp 25438 89
imp 25432 25439
imp 25440 89
* 183 1586
s 25442
= 7 25443
imp 25444 89
all 25445
imp 25446 89
* 1 25443
+ 25448 5
= 2931 25449
imp 25450 89
all 25451
imp 25452 89
imp 25453 89
imp 25447 25454
imp 25455 89
imp 25441 25456
imp 870 25457
all 25458
all 25459
imp 25346 25331
imp 1091 25461
imp 25460 25462
all 25463
all 25464
* 183 5550
s 25466
= 7 25467
imp 25468 89
all 25469
imp 25470 89
* 1 25467
+ 25472 5
= 5111 25473
imp 25474 89
all 25475
imp 25476 89
imp 25477 89
imp 25471 25478
imp 25479 89
= 3041 878
imp 25481 89
all 25482
imp 25483 89
imp 25484 89
imp 876 25485
imp 25486 89
imp 25480 25487
imp 870 25488
all 25489
all 25490
= 1586 997
imp 25492 89
all 25493
imp 25494 89
imp 25495 89
imp 995 25496
imp 25497 89
imp 25498 25403
imp 1091 25499
imp 25491 25500
all 25501
all 25502
all 25503
* 183 5111
s 25505
= 7 25506
imp 25507 89
all 25508
imp 25509 89
* 1 25506
+ 25511 5
= 5426 25512
imp 25513 89
all 25514
imp 25515 89
imp 25516 89
imp 25510 25517
imp 25518 89
imp 25519 885
imp 870 25520
all 25521
all 25522
imp 1098 25441
imp 1091 25524
imp 25523 25525
all 25526
all 25527
all 25528
all 25529
= 5646 1076
imp 25531 89
all 25532
imp 25533 89
imp 25534 89
imp 1074 25535
imp 25536 89
imp 25537 885
imp 870 25538
all 25539
all 25540
= 5111 878
imp 25542 89
all 25543
imp 25544 89
imp 25545 89
imp 876 25546
imp 25547 89
imp 1098 25548
imp 1091 25549
imp 25541 25550
all 25551
all 25552
all 25553
all 25554
all 25555
spec 1107 2931 2443
spec 25556 1586 25557
spec 25530 304 25558
spec 25504 330 25559
spec 25465 5762 25560
spec 25426 255 25561
spec 25384 248 25562
mp 25312 25563 2443
+ 5426 1
= 25565 8152
imp 25566 89
all 25567
imp 25568 89
+ 5646 1
= 25570 5
imp 25571 89
all 25572
imp 25573 89
imp 25574 9636
imp 24546 25575
spec 9649 5111 9650
spec 25576 5762 25577
mp 5430 25578 2443
spec 117 5111 2443
mp 25569 25579 25580
mp 23043 25564 25581
mp 320 25582 2443
mp 19375 25274 25583
* 183 2931
s 25585
= 7 25586
imp 25587 89
all 25588
imp 25589 89
* 1 25586
+ 25591 5
= 3041 25592
imp 25593 89
all 25594
imp 25595 89
imp 25596 89
imp 25590 25597
imp 25598 89
* 183 304
s 25600
= 7 25601
imp 25602 89
all 25603
imp 25604 89
* 1 25601
+ 25606 5
= 311 25607
imp 25608 89
all 25609
imp 25610 89
imp 25611 89
imp 25605 25612
imp 25613 89
imp 25599 25614
imp 25278 25615
all 25616
all 25617
* 183 3041
s 25619
= 7 25620
imp 25621 89
all 25622
imp 25623 89
* 1 25620
+ 25625 5
= 1109 25626
imp 25627 89
all 25628
imp 25629 89
imp 25630 89
imp 25624 25631
imp 25632 89
imp 25633 24442
imp 25316 25634
all 25635
all 25636
* 1241 330
s 25638
= 7 25639
imp 25640 89
all 25641
imp 25642 89
* 1 25639
+ 25644 5
= 304 25645
imp 25646 89
all 25647
imp 25648 89
imp 25649 89
imp 25643 25650
imp 25651 89
= 7 24563
imp 25653 89
all 25654
imp 25655 89
+ 24568 5
= 2931 25657
imp 25658 89
all 25659
imp 25660 89
imp 25661 89
imp 25656 25662
imp 25663 89
imp 25652 25664
imp 25354 25665
imp 25637 25666
imp 25388 25309
all 25668
all 25669
imp 25614 25599
imp 25278 25671
imp 25670 25672
all 25673
imp 870 25347
all 25675
all 25676
imp 24442 25633
imp 1091 25678
imp 25677 25679
all 25680
all 25681
= 1586 878
imp 25683 89
all 25684
imp 25685 89
imp 25686 89
imp 876 25687
imp 25688 89
imp 25403 25689
imp 870 25690
all 25691
all 25692
= 2529 997
imp 25694 89
all 25695
imp 25696 89
imp 25697 89
imp 995 25698
imp 25699 89
imp 25700 25293
imp 1091 25701
imp 25693 25702
all 25703
all 25704
all 25705
imp 25441 885
imp 870 25707
all 25708
all 25709
imp 1098 25331
imp 1091 25711
imp 25710 25712
all 25713
all 25714
all 25715
all 25716
= 5111 1076
imp 25718 89
all 25719
imp 25720 89
imp 25721 89
imp 1074 25722
imp 25723 89
imp 25724 885
imp 870 25725
all 25726
all 25727
= 5330 878
imp 25729 89
all 25730
imp 25731 89
imp 25732 89
imp 876 25733
imp 25734 89
imp 1098 25735
imp 1091 25736
imp 25728 25737
all 25738
all 25739
all 25740
all 25741
all 25742
spec 1107 2700 2443
spec 25743 2529 25744
spec 25717 323 25745
spec 25706 349 25746
spec 25682 5762 25747
spec 25674 255 25748
spec 25667 142 25749
mp 25618 25750 2443
mp 23043 25751 25581
mp 339 25752 2443
mp 24542 25584 25753
imp 25418 23206
imp 25278 25755
all 25756
all 25757
imp 25456 23234
imp 25316 25759
all 25760
all 25761
* 1241 349
s 25763
= 7 25764
imp 25765 89
all 25766
imp 25767 89
* 1 25764
+ 25769 5
= 323 25770
imp 25771 89
all 25772
imp 25773 89
imp 25774 89
imp 25768 25775
imp 25776 89
= 7 24578
imp 25778 89
all 25779
imp 25780 89
+ 24583 5
= 2700 25782
imp 25783 89
all 25784
imp 25785 89
imp 25786 89
imp 25781 25787
imp 25788 89
imp 25777 25789
imp 25354 25790
imp 25762 25791
imp 25388 25615
all 25793
all 25794
imp 23206 25418
imp 25278 25796
imp 25795 25797
all 25798
imp 870 25634
all 25800
all 25801
imp 23234 25456
imp 1091 25803
imp 25802 25804
all 25805
all 25806
= 2529 878
imp 25808 89
all 25809
imp 25810 89
imp 25811 89
imp 876 25812
imp 25813 89
imp 25293 25814
imp 870 25815
all 25816
all 25817
= 311 997
imp 25819 89
all 25820
imp 25821 89
imp 25822 89
imp 995 25823
imp 25824 89
imp 25825 25599
imp 1091 25826
imp 25818 25827
all 25828
all 25829
all 25830
imp 25331 885
imp 870 25832
all 25833
all 25834
imp 1098 25633
imp 1091 25836
imp 25835 25837
all 25838
all 25839
all 25840
all 25841
= 5330 1076
imp 25843 89
all 25844
imp 25845 89
imp 25846 89
imp 1074 25847
imp 25848 89
imp 25849 885
imp 870 25850
all 25851
all 25852
= 5870 878
imp 25854 89
all 25855
imp 25856 89
imp 25857 89
imp 876 25858
imp 25859 89
imp 1098 25860
imp 1091 25861
imp 25853 25862
all 25863
all 25864
all 25865
all 25866
all 25867
spec 1107 480 2443
spec 25868 311 25869
spec 25842 342 25870
spec 25831 295 25871
spec 25807 5762 25872
spec 25799 255 25873
spec 25792 127 25874
mp 25758 25875 2443
mp 23043 25876 25581
mp 358 25877 2443
mp 24530 25754 25878
+ 361 1
= 25880 8152
imp 25881 89
all 25882
imp 25883 89
+ 3504 1
= 25885 8258
imp 25886 89
all 25887
imp 25888 89
* 3504 311
s 25890
= 7 25891
imp 25892 89
all 25893
imp 25894 89
* 1 25891
+ 25896 5
= 480 25897
imp 25898 89
all 25899
imp 25900 89
imp 25901 89
imp 25895 25902
imp 25903 89
= 7 24593
imp 25905 89
all 25906
imp 25907 89
+ 24598 5
= 1109 25909
imp 25910 89
all 25911
imp 25912 89
imp 25913 89
imp 25908 25914
imp 25915 89
imp 25904 25916
imp 25889 25917
imp 25350 25918
spec 25426 302 25561
spec 25919 17 25920
mp 25312 25921 2443
= 25885 6
imp 25923 89
all 25924
imp 25925 89
imp 9636 25926
spec 190 302 2443
spec 25927 5111 25928
mp 5430 25929 2443
mp 25884 25922 25930
mp 376 25931 2443
mp 19397 25879 25932
* 3504 330
s 25934
= 7 25935
imp 25936 89
all 25937
imp 25938 89
* 1 25935
+ 25940 5
= 304 25941
imp 25942 89
all 25943
imp 25944 89
imp 25945 89
imp 25939 25946
imp 25947 89
= 7 24608
imp 25949 89
all 25950
imp 25951 89
+ 24613 5
= 2931 25953
imp 25954 89
all 25955
imp 25956 89
imp 25957 89
imp 25952 25958
imp 25959 89
imp 25948 25960
imp 25889 25961
imp 25637 25962
spec 25674 302 25748
spec 25963 5 25964
mp 25618 25965 2443
mp 25884 25966 25930
mp 391 25967 2443
mp 24518 25933 25968
* 3504 349
s 25970
= 7 25971
imp 25972 89
all 25973
imp 25974 89
* 1 25971
+ 25976 5
= 323 25977
imp 25978 89
all 25979
imp 25980 89
imp 25981 89
imp 25975 25982
imp 25983 89
imp 25984 24636
imp 25889 25985
imp 25762 25986
spec 25799 302 25873
spec 25987 1 25988
mp 25758 25989 2443
mp 25884 25990 25930
mp 406 25991 2443
mp 24506 25969 25992
intro 25993
= 10225 5426
imp 25995 89
all 25996
imp 25997 89
imp 2918 9636
imp 10237 25999
spec 225 255 2443
spec 26000 5111 26001
= 1242 6
imp 26003 89
all 26004
imp 26005 89
imp 26006 10237
spec 613 255 2443
spec 26007 5111 26008
mp 23043 26009 2443
mp 25998 26002 26010
mp 24494 26011 2443
mp 5430 25994 26012
mp 429 2443 26013
intro 26014
= 248 5550
= 142 5330
= 127 5234
= 17 5870
= 5 1109
= 1 3041
= 127 2052
imp 26022 22353
imp 26023 89
imp 26024 89
= 127 9572
imp 26026 22360
imp 26027 89
imp 26025 26028
refl 248
law 26030
subst 16436 248 5550 2443 26031
* 246 5111
= 127 26033
= 5 10539
imp 26035 89
imp 2090 26036
imp 26037 89
imp 26038 89
imp 26034 26039
imp 26040 89
imp 26041 89
+ 26033 51
= 127 26043
= 17 10539
imp 26045 22357
imp 26046 89
imp 26047 89
imp 26044 26048
imp 26049 89
imp 26042 26050
subst 9356 142 5330 2443 9358
= 17 5550
+ 5550 1
= 5 26054
imp 26055 89
imp 26053 26056
imp 26057 89
imp 26058 89
imp 26034 26059
imp 26060 89
imp 26061 89
= 17 26054
imp 26063 202
imp 26064 89
imp 26065 89
imp 26044 26066
imp 26067 89
imp 26062 26068
subst 4759 127 5234 2443 4761
= 1 26033
+ 5550 5330
= 5 26072
imp 26073 89
imp 26053 26074
imp 26075 89
imp 26076 89
imp 26071 26077
imp 26078 89
imp 26079 89
= 1 26043
= 17 26072
= 5 5330
imp 26083 89
imp 26082 26084
imp 26085 89
imp 26086 89
imp 26081 26087
imp 26088 89
imp 26080 26089
subst 422 17 5870 2443 4747
= 5234 26033
= 1 5550
imp 26093 26074
imp 26094 89
imp 26095 89
imp 26092 26096
imp 26097 89
imp 26098 89
= 5234 26043
= 1 26072
imp 26101 26084
imp 26102 89
imp 26103 89
imp 26100 26104
imp 26105 89
imp 26099 26106
subst 2022 5 1109 2443 4752
= 5870 5550
imp 26101 89
imp 26109 26110
imp 26111 89
imp 26112 89
imp 26092 26113
imp 26114 89
imp 26115 89
= 5870 26072
= 1 5330
imp 26118 89
imp 26117 26119
imp 26120 89
imp 26121 89
imp 26100 26122
imp 26123 89
imp 26116 26124
subst 2042 1 3041 2443 10132
subst 26125 3041 1 26126 2443
subst 26107 1109 5 26108 26127
subst 26090 5870 17 26091 26128
subst 26069 5234 127 26070 26129
subst 26051 5330 142 26052 26130
subst 26029 5550 248 26032 26131
intro 26132
s 8152
* 26134 342
s 26135
= 23765 26136
imp 26137 89
all 26138
imp 26139 89
* 1 26136
+ 26141 1109
= 349 26142
imp 26143 89
all 26144
imp 26145 89
imp 26146 89
imp 26140 26147
imp 26148 89
= 7 26136
imp 26150 89
all 26151
imp 26152 89
+ 26141 5
= 349 26154
imp 26155 89
all 26156
imp 26157 89
imp 26158 89
imp 26153 26159
imp 26160 89
s 8258
* 26162 349
s 26163
= 184 26164
imp 26165 89
all 26166
imp 26167 89
* 1 26164
+ 26169 17
= 323 26170
imp 26171 89
all 26172
imp 26173 89
imp 26174 89
imp 26168 26175
imp 26176 89
= 7 26164
imp 26178 89
all 26179
imp 26180 89
+ 26169 5
= 323 26182
imp 26183 89
all 26184
imp 26185 89
imp 26186 89
imp 26181 26187
imp 26188 89
imp 26189 119
imp 26177 26190
s 23365
* 26192 323
s 26193
= 184 26194
imp 26195 89
all 26196
imp 26197 89
* 1 26194
+ 26199 17
= 330 26200
imp 26201 89
all 26202
imp 26203 89
imp 26204 89
imp 26198 26205
imp 26206 89
= 7 26194
imp 26208 89
all 26209
imp 26210 89
+ 26199 5
= 330 26212
imp 26213 89
all 26214
imp 26215 89
imp 26216 89
imp 26211 26217
imp 26218 89
imp 26219 119
imp 26207 26220
all 26221
* 359 330
s 26223
= 184 26224
imp 26225 89
all 26226
imp 26227 89
* 1 26224
+ 26229 17
= 304 26230
imp 26231 89
all 26232
imp 26233 89
imp 26234 89
imp 26228 26235
imp 26236 89
= 7 26224
imp 26238 89
all 26239
imp 26240 89
+ 26229 5
= 304 26242
imp 26243 89
all 26244
imp 26245 89
imp 26246 89
imp 26241 26247
imp 26248 89
imp 26249 119
imp 26237 26250
all 26251
all 26252
= 311 821
imp 26254 89
all 26255
imp 26256 89
imp 26257 89
imp 819 26258
imp 26259 89
= 311 971
imp 26261 89
all 26262
imp 26263 89
imp 26264 89
imp 970 26265
imp 26266 89
imp 26267 119
imp 26260 26268
all 26269
all 26270
all 26271
spec 984 342 2443
spec 26272 295 26273
spec 26253 5762 26274
spec 26222 1 26275
spec 26191 3041 26276
s 6
* 26278 349
s 26279
= 184 26280
imp 26281 89
all 26282
imp 26283 89
* 1 26280
+ 26285 17
= 323 26286
imp 26287 89
all 26288
imp 26289 89
imp 26290 89
imp 26284 26291
imp 26292 89
subst 26293 255 5111 2443 2443
mp 26161 26277 26294
mp 26149 26295 2443
mp 26021 26133 26296
intro 26297
* 26134 323
s 26299
= 23861 26300
imp 26301 89
all 26302
imp 26303 89
* 1 26300
+ 26305 5870
= 330 26306
imp 26307 89
all 26308
imp 26309 89
imp 26310 89
imp 26304 26311
imp 26312 89
= 184 26300
imp 26314 89
all 26315
imp 26316 89
+ 26305 17
= 330 26318
imp 26319 89
all 26320
imp 26321 89
imp 26322 89
imp 26317 26323
imp 26324 89
* 26162 330
s 26326
= 360 26327
imp 26328 89
all 26329
imp 26330 89
* 1 26327
+ 26332 127
= 304 26333
imp 26334 89
all 26335
imp 26336 89
imp 26337 89
imp 26331 26338
imp 26339 89
= 7 26327
imp 26341 89
all 26342
imp 26343 89
+ 26332 5
= 304 26345
imp 26346 89
all 26347
imp 26348 89
imp 26349 89
imp 26344 26350
imp 26351 89
imp 26352 2090
imp 26340 26353
* 26192 304
s 26355
= 184 26356
imp 26357 89
all 26358
imp 26359 89
* 1 26356
+ 26361 17
= 311 26362
imp 26363 89
all 26364
imp 26365 89
imp 26366 89
imp 26360 26367
imp 26368 89
= 7 26356
imp 26370 89
all 26371
imp 26372 89
+ 26361 5
= 311 26374
imp 26375 89
all 26376
imp 26377 89
imp 26378 89
imp 26373 26379
imp 26380 89
imp 26381 119
imp 26369 26382
all 26383
* 359 311
s 26385
= 184 26386
imp 26387 89
all 26388
imp 26389 89
* 1 26386
+ 26391 17
= 480 26392
imp 26393 89
all 26394
imp 26395 89
imp 26396 89
imp 26390 26397
imp 26398 89
= 7 26386
imp 26400 89
all 26401
imp 26402 89
+ 26391 5
= 480 26404
imp 26405 89
all 26406
imp 26407 89
imp 26408 89
imp 26403 26409
imp 26410 89
imp 26411 119
imp 26399 26412
all 26413
all 26414
= 2529 821
imp 26416 89
all 26417
imp 26418 89
imp 26419 89
imp 819 26420
imp 26421 89
= 2529 971
imp 26423 89
all 26424
imp 26425 89
imp 26426 89
imp 970 26427
imp 26428 89
imp 26429 119
imp 26422 26430
all 26431
all 26432
all 26433
spec 984 323 2443
spec 26434 349 26435
spec 26415 5762 26436
spec 26384 5 26437
spec 26354 1109 26438
* 26278 330
s 26440
= 360 26441
imp 26442 89
all 26443
imp 26444 89
* 1 26441
+ 26446 127
= 304 26447
imp 26448 89
all 26449
imp 26450 89
imp 26451 89
imp 26445 26452
imp 26453 89
subst 26454 255 5111 2443 2443
mp 26325 26439 26455
mp 26313 26456 2443
mp 26020 26298 26457
intro 26458
+ 5235 1
* 26134 304
s 26461
= 26460 26462
imp 26463 89
all 26464
imp 26465 89
* 1 26462
+ 26467 5234
= 311 26468
imp 26469 89
all 26470
imp 26471 89
imp 26472 89
imp 26466 26473
imp 26474 89
= 360 26462
imp 26476 89
all 26477
imp 26478 89
+ 26467 127
= 311 26480
imp 26481 89
all 26482
imp 26483 89
imp 26484 89
imp 26479 26485
imp 26486 89
* 26162 311
s 26488
= 341 26489
imp 26490 89
all 26491
imp 26492 89
* 1 26489
+ 26494 142
= 480 26495
imp 26496 89
all 26497
imp 26498 89
imp 26499 89
imp 26493 26500
imp 26501 89
= 7 26489
imp 26503 89
all 26504
imp 26505 89
+ 26494 5
= 480 26507
imp 26508 89
all 26509
imp 26510 89
imp 26511 89
imp 26506 26512
imp 26513 89
imp 26514 1768
imp 26502 26515
* 26192 480
s 26517
= 184 26518
imp 26519 89
all 26520
imp 26521 89
* 1 26518
+ 26523 17
= 2529 26524
imp 26525 89
all 26526
imp 26527 89
imp 26528 89
imp 26522 26529
imp 26530 89
= 7 26518
imp 26532 89
all 26533
imp 26534 89
+ 26523 5
= 2529 26536
imp 26537 89
all 26538
imp 26539 89
imp 26540 89
imp 26535 26541
imp 26542 89
imp 26543 119
imp 26531 26544
all 26545
* 359 2529
s 26547
= 184 26548
imp 26549 89
all 26550
imp 26551 89
* 1 26548
+ 26553 17
= 2700 26554
imp 26555 89
all 26556
imp 26557 89
imp 26558 89
imp 26552 26559
imp 26560 89
= 7 26548
imp 26562 89
all 26563
imp 26564 89
+ 26553 5
= 2700 26566
imp 26567 89
all 26568
imp 26569 89
imp 26570 89
imp 26565 26571
imp 26572 89
imp 26573 119
imp 26561 26574
all 26575
all 26576
= 1586 821
imp 26578 89
all 26579
imp 26580 89
imp 26581 89
imp 819 26582
imp 26583 89
= 1586 971
imp 26585 89
all 26586
imp 26587 89
imp 26588 89
imp 970 26589
imp 26590 89
imp 26591 119
imp 26584 26592
all 26593
all 26594
all 26595
spec 984 304 2443
spec 26596 330 26597
spec 26577 5762 26598
spec 26546 17 26599
spec 26516 5870 26600
* 26278 311
s 26602
= 341 26603
imp 26604 89
all 26605
imp 26606 89
* 1 26603
+ 26608 142
= 480 26609
imp 26610 89
all 26611
imp 26612 89
imp 26613 89
imp 26607 26614
imp 26615 89
subst 26616 255 5111 2443 2443
mp 26487 26601 26617
mp 26475 26618 2443
mp 26019 26459 26619
intro 26620
+ 5331 1
* 8152 342
s 26623
= 26622 26624
imp 26625 89
all 26626
imp 26627 89
* 1 26624
+ 26629 5330
= 349 26630
imp 26631 89
all 26632
imp 26633 89
imp 26634 89
imp 26628 26635
imp 26636 89
= 341 26624
imp 26638 89
all 26639
imp 26640 89
+ 26629 142
= 349 26642
imp 26643 89
all 26644
imp 26645 89
imp 26646 89
imp 26641 26647
imp 26648 89
* 8258 349
s 26650
= 322 26651
imp 26652 89
all 26653
imp 26654 89
* 1 26651
+ 26656 248
= 323 26657
imp 26658 89
all 26659
imp 26660 89
imp 26661 89
imp 26655 26662
imp 26663 89
= 7 26651
imp 26665 89
all 26666
imp 26667 89
+ 26656 5
= 323 26669
imp 26670 89
all 26671
imp 26672 89
imp 26673 89
imp 26668 26674
imp 26675 89
imp 26676 7777
imp 26664 26677
* 23365 323
s 26679
= 184 26680
imp 26681 89
all 26682
imp 26683 89
* 1 26680
+ 26685 17
= 330 26686
imp 26687 89
all 26688
imp 26689 89
imp 26690 89
imp 26684 26691
imp 26692 89
= 7 26680
imp 26694 89
all 26695
imp 26696 89
+ 26685 5
= 330 26698
imp 26699 89
all 26700
imp 26701 89
imp 26702 89
imp 26697 26703
imp 26704 89
imp 26705 119
imp 26693 26706
all 26707
spec 26253 5111 26274
spec 26708 127 26709
spec 26678 5234 26710
* 6 349
s 26712
= 322 26713
imp 26714 89
all 26715
imp 26716 89
* 1 26713
+ 26718 248
= 323 26719
imp 26720 89
all 26721
imp 26722 89
imp 26723 89
imp 26717 26724
imp 26725 89
subst 26726 255 5111 2443 2443
mp 26649 26711 26727
* 8152 480
s 26729
= 26622 26730
imp 26731 89
all 26732
imp 26733 89
* 1 26730
+ 26735 5330
= 2529 26736
imp 26737 89
all 26738
imp 26739 89
imp 26740 89
imp 26734 26741
imp 26742 89
+ 8152 1
= 26744 8152
imp 26745 89
all 26746
imp 26747 89
+ 8258 1
= 26749 8258
imp 26750 89
all 26751
imp 26752 89
* 8258 2529
s 26754
= 7 26755
imp 26756 89
all 26757
imp 26758 89
* 1 26755
+ 26760 5
= 2700 26761
imp 26762 89
all 26763
imp 26764 89
imp 26765 89
imp 26759 26766
imp 26767 89
imp 26768 26676
imp 26753 26769
spec 25757 5111 2443
spec 26770 5234 26771
spec 107 5762 2443
mp 26748 26772 26773
mp 26743 26774 2443
mp 26637 26728 26775
mp 26018 26621 26776
intro 26777
+ 5551 1
* 8152 323
s 26780
= 26779 26781
imp 26782 89
all 26783
imp 26784 89
* 1 26781
+ 26786 5550
= 330 26787
imp 26788 89
all 26789
imp 26790 89
imp 26791 89
imp 26785 26792
imp 26793 89
= 322 26781
imp 26795 89
all 26796
imp 26797 89
+ 26786 248
= 330 26799
imp 26800 89
all 26801
imp 26802 89
imp 26803 89
imp 26798 26804
imp 26805 89
* 8258 330
s 26807
= 303 26808
imp 26809 89
all 26810
imp 26811 89
* 1 26808
+ 26813 255
= 304 26814
imp 26815 89
all 26816
imp 26817 89
imp 26818 89
imp 26812 26819
imp 26820 89
= 7 26808
imp 26822 89
all 26823
imp 26824 89
+ 26813 5
= 304 26826
imp 26827 89
all 26828
imp 26829 89
imp 26830 89
imp 26825 26831
imp 26832 89
imp 26833 2688
imp 26821 26834
* 23365 304
s 26836
= 184 26837
imp 26838 89
all 26839
imp 26840 89
* 1 26837
+ 26842 17
= 311 26843
imp 26844 89
all 26845
imp 26846 89
imp 26847 89
imp 26841 26848
imp 26849 89
= 7 26837
imp 26851 89
all 26852
imp 26853 89
+ 26842 5
= 311 26855
imp 26856 89
all 26857
imp 26858 89
imp 26859 89
imp 26854 26860
imp 26861 89
imp 26862 119
imp 26850 26863
all 26864
spec 26415 5111 26436
spec 26865 142 26866
spec 26835 5330 26867
* 6 330
s 26869
= 303 26870
imp 26871 89
all 26872
imp 26873 89
* 1 26870
+ 26875 255
= 304 26876
imp 26877 89
all 26878
imp 26879 89
imp 26880 89
imp 26874 26881
imp 26882 89
subst 26883 255 5111 2443 2443
mp 26806 26868 26884
* 8152 2700
s 26886
= 26779 26887
imp 26888 89
all 26889
imp 26890 89
* 1 26887
+ 26892 5550
= 1586 26893
imp 26894 89
all 26895
imp 26896 89
imp 26897 89
imp 26891 26898
imp 26899 89
* 8258 1586
s 26901
= 7 26902
imp 26903 89
all 26904
imp 26905 89
* 1 26902
+ 26907 5
= 2931 26908
imp 26909 89
all 26910
imp 26911 89
imp 26912 89
imp 26906 26913
imp 26914 89
imp 26915 26833
imp 26753 26916
spec 25617 5111 2443
spec 26917 5330 26918
mp 26748 26919 26773
mp 26900 26920 2443
mp 26794 26885 26921
mp 26017 26778 26922
intro 26923
+ 5762 1
* 8152 304
s 26926
= 26925 26927
imp 26928 89
all 26929
imp 26930 89
* 1 26927
+ 26932 5111
= 311 26933
imp 26934 89
all 26935
imp 26936 89
imp 26937 89
imp 26931 26938
imp 26939 89
= 303 26927
imp 26941 89
all 26942
imp 26943 89
+ 26932 255
= 311 26945
imp 26946 89
all 26947
imp 26948 89
imp 26949 89
imp 26944 26950
imp 26951 89
* 8258 311
s 26953
= 297 26954
imp 26955 89
all 26956
imp 26957 89
* 1 26954
+ 26959 295
= 480 26960
imp 26961 89
all 26962
imp 26963 89
imp 26964 89
imp 26958 26965
imp 26966 89
= 7 26954
imp 26968 89
all 26969
imp 26970 89
+ 26959 5
= 480 26972
imp 26973 89
all 26974
imp 26975 89
imp 26976 89
imp 26971 26977
imp 26978 89
imp 26979 2306
imp 26967 26980
* 23365 480
s 26982
= 184 26983
imp 26984 89
all 26985
imp 26986 89
* 1 26983
+ 26988 17
= 2529 26989
imp 26990 89
all 26991
imp 26992 89
imp 26993 89
imp 26987 26994
imp 26995 89
= 7 26983
imp 26997 89
all 26998
imp 26999 89
+ 26988 5
= 2529 27001
imp 27002 89
all 27003
imp 27004 89
imp 27005 89
imp 27000 27006
imp 27007 89
imp 27008 119
imp 26996 27009
all 27010
spec 26577 5111 26598
spec 27011 248 27012
spec 26981 5550 27013
* 6 311
s 27015
= 297 27016
imp 27017 89
all 27018
imp 27019 89
* 1 27016
+ 27021 295
= 480 27022
imp 27023 89
all 27024
imp 27025 89
imp 27026 89
imp 27020 27027
imp 27028 89
subst 27029 255 5111 2443 2443
mp 26952 27014 27030
* 8152 2931
s 27032
= 26925 27033
imp 27034 89
all 27035
imp 27036 89
* 1 27033
+ 27038 5111
= 3041 27039
imp 27040 89
all 27041
imp 27042 89
imp 27043 89
imp 27037 27044
imp 27045 89
* 8258 3041
s 27047
= 7 27048
imp 27049 89
all 27050
imp 27051 89
* 1 27048
+ 27053 5
= 1109 27054
imp 27055 89
all 27056
imp 27057 89
imp 27058 89
imp 27052 27059
imp 27060 89
imp 27061 26979
imp 26753 27062
spec 25311 5111 2443
spec 27063 5550 27064
mp 26748 27065 26773
mp 27046 27066 2443
mp 26940 27031 27067
mp 26016 26924 27068
mp 429 2443 27069
intro 27070
mp 24494 26015 27071
intro 27072
dne 27073
intro 27074
intro 27075
intro 27076
intro 27077
intro 27078
intro 27079
intro 27080
gen 27081
gen 27082
gen 27083
gen 27084
gen 27085
gen 27086
gen 27087
mp 23051 2443 27088
mp 23066 2443 2443
mp 23081 2443 2443
mp 23096 27091 2443
intro 27092
mp 23099 27090 27093
intro 27094
mp 23102 27089 27095
intro 27096
mp 23105 24492 27097
intro 27098
mp 23108 24473 27099
intro 27100
mp 23111 24451 27101
intro 27102
mp 23114 24405 27103
intro 27104
mp 24403 24404 27105
intro 27106
mp 24261 24262 27107
intro 27108
mp 24149 24150 27109
intro 27110
mp 24066 24067 27111
intro 27112
mp 24012 24013 27113
intro 27114
intro 27115
mp 23713 2443 2443
intro 27117
intro 27118
mp 23715 2443 27119
intro 27120
dne 27121
mp 23713 27116 27122
intro 27123
mp 23096 2443 2443
intro 27125
intro 27126
mp 23715 2443 27127
intro 27128
dne 27129
mp 23096 27124 27130
intro 27131
mp 23716 27132 2443
mp 23943 2443 27133
intro 27134
gen 27135
mp 23718 2443 27136
intro 27137
dne 27138
mp 23847 2443 27139
intro 27140
gen 27141
mp 23721 23751 27142
intro 27143
dne 27144
intro 27145
mp 23478 2443 2443
intro 27147
intro 27148
mp 23480 2443 27149
intro 27150
dne 27151
mp 23478 27146 27152
intro 27153
mp 23471 2443 2443
intro 27155
intro 27156
mp 23480 2443 27157
intro 27158
dne 27159
mp 23471 27154 27160
intro 27161
mp 23481 27162 2443
mp 23706 2443 27163
intro 27164
gen 27165
mp 23483 2443 27166
intro 27167
dne 27168
mp 23611 2443 27169
intro 27170
gen 27171
mp 23486 23516 27172
intro 27173
dne 27174
intro 27175
mp 23167 2443 2443
intro 27177
intro 27178
mp 23169 2443 27179
intro 27180
dne 27181
mp 23167 27176 27182
intro 27183
mp 23144 2443 2443
intro 27185
intro 27186
mp 23169 2443 27187
intro 27188
dne 27189
mp 23144 27184 27190
intro 27191
mp 23170 27192 2443
mp 23459 2443 27193
intro 27194
gen 27195
mp 23172 2443 27196
intro 27197
dne 27198
mp 23364 2443 27199
intro 27200
gen 27201
mp 23175 23274 27202
intro 27203
dne 27204
intro 27205
mp 1173 2443 2443
intro 27207
intro 27208
mp 1175 2443 27209
intro 27210
dne 27211
mp 1173 27206 27212
intro 27213
mp 1156 2443 2443
intro 27215
intro 27216
mp 1175 2443 27217
intro 27218
dne 27219
mp 1156 27214 27220
intro 27221
mp 1176 2443 2443
intro 27223
intro 27224
mp 1178 2443 27225
intro 27226
dne 27227
mp 1176 27222 27228
intro 27229
mp 1139 2443 2443
intro 27231
intro 27232
mp 1178 2443 27233
intro 27234
dne 27235
mp 1139 27230 27236
intro 27237
mp 1179 2443 2443
intro 27239
intro 27240
mp 1181 2443 27241
intro 27242
dne 27243
mp 1179 27238 27244
intro 27245
mp 1121 2443 2443
intro 27247
intro 27248
mp 1181 2443 27249
intro 27250
dne 27251
mp 1121 27246 27252
intro 27253
mp 1182 2443 2443
intro 27255
intro 27256
mp 1184 2443 27257
intro 27258
dne 27259
mp 1182 27254 27260
intro 27261
mp 1184 2443 21593
intro 27263
dne 27264
mp 294 27262 27265
intro 27266
mp 1185 2443 2443
intro 27268
intro 27269
mp 1187 2443 27270
intro 27271
dne 27272
mp 1185 27267 27273
intro 27274
mp 1187 2443 21609
intro 27276
dne 27277
mp 279 27275 27278
intro 27279
mp 1188 2443 2443
intro 27281
intro 27282
mp 1190 2443 27283
intro 27284
dne 27285
mp 1188 27280 27286
intro 27287
mp 1190 2443 21625
intro 27289
dne 27290
mp 264 27288 27291
intro 27292
mp 1191 27293 2443
mp 23132 2443 27294
intro 27295
gen 27296
mp 1193 2443 27297
intro 27298
dne 27299
mp 23039 2443 27300
intro 27301
gen 27302
mp 1196 2443 27303
intro 27304
dne 27305
mp 22967 2443 27306
intro 27307
gen 27308
mp 1199 2443 27309
intro 27310
dne 27311
mp 22895 2443 27312
intro 27313
gen 27314
mp 1202 2443 27315
intro 27316
dne 27317
mp 22823 2443 27318
intro 27319
gen 27320
mp 1205 2443 27321
intro 27322
dne 27323
mp 22751 2443 27324
intro 27325
gen 27326
mp 1208 2443 27327
intro 27328
dne 27329
intro 27330
intro 27331
gen 27332
gen 27333
gen 27334
gen 27335
gen 27336
gen 27337
gen 27338
mp 1317 22679 27339
intro 27340
* 359 295
s 27342
= 7 27343
imp 27344 89
all 27345
imp 27346 89
* 1 27343
+ 27348 5
= 342 27349
imp 27350 89
all 27351
imp 27352 89
imp 27353 89
imp 27347 27354
imp 27355 89
imp 27356 89
all 27357
imp 1083 89
all 27359
imp 27360 89
= 323 678
imp 27362 89
all 27363
imp 27364 89
imp 27365 89
imp 667 27366
imp 27367 89
imp 27368 89
all 27369
imp 27370 89
all 27371
spec 695 255 2443
spec 27372 248 27373
spec 27361 5 27374
= 184 27343
imp 27376 89
all 27377
imp 27378 89
+ 27348 17
= 342 27380
imp 27381 89
all 27382
imp 27383 89
imp 27384 89
imp 27379 27385
imp 27386 89
* 340 342
s 27388
= 7 27389
imp 27390 89
all 27391
imp 27392 89
* 1 27389
+ 27394 5
= 349 27395
imp 27396 89
all 27397
imp 27398 89
imp 27399 89
imp 27393 27400
imp 27401 89
= 184 743
imp 27403 89
all 27404
imp 27405 89
* 1 743
+ 27407 17
= 255 27408
imp 27409 89
all 27410
imp 27411 89
imp 27412 89
imp 27406 27413
imp 27414 89
= 7 743
imp 27416 89
all 27417
imp 27418 89
+ 27407 5
= 255 27420
imp 27421 89
all 27422
imp 27423 89
imp 27424 89
imp 27419 27425
imp 27426 89
* 340 255
s 27428
= 184 27429
imp 27430 89
all 27431
imp 27432 89
* 1 27429
+ 27434 17
= 295 27435
imp 27436 89
all 27437
imp 27438 89
imp 27439 89
imp 27433 27440
imp 27441 89
= 7 27429
imp 27443 89
all 27444
imp 27445 89
+ 27434 5
= 295 27447
imp 27448 89
all 27449
imp 27450 89
imp 27451 89
imp 27446 27452
imp 27453 89
imp 27454 119
imp 27442 27455
* 321 295
s 27457
= 184 27458
imp 27459 89
all 27460
imp 27461 89
* 1 27458
+ 27463 17
= 342 27464
imp 27465 89
all 27466
imp 27467 89
imp 27468 89
imp 27462 27469
imp 27470 89
= 7 27458
imp 27472 89
all 27473
imp 27474 89
+ 27463 5
= 342 27476
imp 27477 89
all 27478
imp 27479 89
imp 27480 89
imp 27475 27481
imp 27482 89
imp 27483 119
imp 27471 27484
all 27485
spec 21922 17 21943
spec 27486 1 27487
spec 27456 5 27488
= 341 248
imp 27490 89
all 27491
imp 27492 89
imp 27402 27454
imp 27493 27494
imp 23163 1051
imp 1036 27496
all 27497
spec 27498 17 2443
spec 27495 1 27499
mp 12591 27500 2443
mp 27356 27501 2443
mp 27427 27489 27502
mp 27415 27503 2443
subst 27402 1 5 27504 2443
mp 27387 2443 27505
intro 27506
gen 27507
mp 27358 27375 27508
intro 27509
dne 27510
intro 27511
intro 27512
intro 27513
gen 27514
gen 27515
gen 27516
gen 27517
gen 27518
gen 27519
gen 27520
mp 1108 27341 27521
intro 27522
imp 723 629
imp 590 27524
all 27525
+ 248 17
+ 27527 1
= 27528 5
imp 27529 89
all 27530
imp 27531 89
imp 27532 89
imp 27526 27533
imp 27534 89
imp 27535 89
imp 590 27536
imp 27537 89
imp 27538 89
all 27539
+ 255 127
+ 27541 1
= 27542 5
imp 27543 89
all 27544
imp 27545 89
imp 27546 89
imp 632 27547
imp 27548 89
imp 27549 89
imp 590 27550
imp 27551 89
imp 27552 89
all 27553
imp 27554 89
spec 642 128 2443
spec 27555 5 27556
* 321 5
s 27558
= 341 27559
imp 27560 89
all 27561
imp 27562 89
* 1 27559
+ 27564 142
= 17 27565
imp 27566 89
all 27567
imp 27568 89
imp 27569 89
imp 27563 27570
imp 27571 89
= 184 295
imp 27573 89
all 27574
imp 27575 89
imp 1083 685
imp 27576 27577
all 27578
all 27579
imp 27580 89
imp 27572 27581
imp 27582 89
imp 27583 89
all 27584
imp 27585 89
imp 27586 89
all 27587
imp 27588 89
imp 1051 1004
imp 1036 27590
all 27591
all 27592
imp 27593 89
all 27594
= 8 248
imp 27596 89
all 27597
imp 27598 89
imp 27599 629
imp 590 27600
all 27601
imp 1083 1004
imp 27576 27603
all 27604
all 27605
imp 27606 89
all 27607
imp 27608 89
imp 10090 27609
imp 27602 27610
imp 590 27611
imp 23163 1004
imp 870 27613
all 27614
all 27615
imp 27616 89
all 27617
imp 27618 89
imp 11078 27619
imp 632 27620
imp 590 27621
all 27622
= 330 878
imp 27624 89
all 27625
imp 27626 89
imp 27627 89
imp 876 27628
imp 27629 89
imp 27630 1004
imp 870 27631
all 27632
all 27633
imp 27634 89
all 27635
imp 27636 89
imp 10237 27637
imp 632 27638
imp 590 27639
all 27640
all 27641
spec 1017 142 2443
spec 27642 127 27643
spec 27623 17 27644
spec 27612 1 27645
mp 590 27646 2443
mp 27526 27647 2443
= 10006 27527
imp 27649 89
all 27650
imp 27651 89
= 10086 27541
imp 27653 89
all 27654
imp 27655 89
imp 27546 10090
imp 27656 27657
= 10225 17
imp 27659 89
all 27660
imp 27661 89
imp 123 11078
imp 27662 27663
all 27664
spec 140 142 2443
spec 27665 12756 27666
spec 27658 1 27667
= 12756 12756
spec 27650 5 2443
refl 12756
law 27671
mp 27669 27670 27672
intro 27673
mp 27652 27668 27674
mp 27532 27675 2443
mp 10598 27648 27676
* 302 5
s 27678
= 322 27679
imp 27680 89
all 27681
imp 27682 89
* 1 27679
+ 27684 248
= 17 27685
imp 27686 89
all 27687
imp 27688 89
imp 27689 89
imp 27683 27690
imp 27691 89
= 184 342
imp 27693 89
all 27694
imp 27695 89
imp 27696 23164
all 27697
all 27698
imp 27699 89
imp 27692 27700
imp 27701 89
imp 27702 89
all 27703
imp 27704 89
imp 27705 89
all 27706
imp 27707 89
s 16059
= 341 27709
imp 27710 89
all 27711
imp 27712 89
* 1 27709
+ 27714 142
= 5 27715
imp 27716 89
all 27717
imp 27718 89
imp 27719 89
imp 27713 27720
imp 27721 89
= 142 18851
imp 27723 89
all 27724
imp 27725 89
imp 27726 89
imp 18849 27727
imp 27728 89
= 127 18851
imp 27730 89
all 27731
imp 27732 89
imp 27733 89
imp 18849 27734
imp 27735 89
imp 27729 27736
imp 27576 27737
all 27738
all 27739
imp 27740 89
imp 27722 27741
imp 27742 89
imp 27743 89
all 27744
imp 27599 775
imp 590 27746
all 27747
imp 16810 856
imp 590 27749
all 27750
* 302 142
s 27752
= 184 27753
imp 27754 89
all 27755
imp 27756 89
* 1 27753
+ 27758 17
= 5 27759
imp 27760 89
all 27761
imp 27762 89
imp 27763 89
imp 27757 27764
imp 27765 89
= 248 878
imp 27767 89
all 27768
imp 27769 89
imp 27770 89
imp 876 27771
imp 27772 89
imp 27773 892
imp 27696 27774
all 27775
all 27776
imp 27777 89
imp 27766 27778
imp 27779 89
imp 27780 89
all 27781
imp 27782 89
imp 625 27783
imp 27751 27784
imp 852 27785
imp 625 727
imp 590 27787
all 27788
= 5 27408
imp 27790 89
all 27791
imp 27792 89
imp 27793 89
imp 27406 27794
imp 27795 89
= 255 1044
imp 27797 89
all 27798
imp 27799 89
imp 27800 89
imp 1042 27801
imp 27802 89
= 127 1044
imp 27804 89
all 27805
imp 27806 89
imp 27807 89
imp 1042 27808
imp 27809 89
imp 27803 27810
imp 870 27811
all 27812
all 27813
imp 27814 89
imp 27796 27815
imp 27816 89
imp 27817 89
all 27818
imp 27819 89
imp 723 27820
imp 27789 27821
imp 719 27822
all 27823
spec 908 1 2443
spec 907 5 27825
spec 27824 127 27826
spec 27786 17 27827
mp 586 27828 2443
mp 27748 27829 2443
= 27542 17
imp 27831 89
all 27832
imp 27833 89
= 128 27541
imp 27835 89
all 27836
imp 27837 89
+ 295 142
= 143 27839
imp 27840 89
all 27841
imp 27842 89
+ 27839 1
= 27844 5
imp 27845 89
all 27846
imp 27847 89
imp 27848 989
imp 27843 27849
spec 21775 27527 21776
spec 27850 5 27851
+ 17 248
= 27853 27527
spec 27836 248 2443
spec 12687 248 12688
mp 27854 27855 27856
intro 27857
mp 27838 27852 27858
mp 27834 27859 2443
mp 132 27830 27860
= 303 524
imp 27862 89
all 27863
imp 27864 89
+ 529 255
= 17 27866
imp 27867 89
all 27868
imp 27869 89
imp 27870 89
imp 27865 27871
imp 27872 89
= 184 349
imp 27874 89
all 27875
imp 27876 89
imp 27877 23207
all 27878
all 27879
imp 27880 89
imp 27873 27881
imp 27882 89
imp 27883 89
all 27884
imp 27885 89
imp 27886 89
all 27887
imp 27888 89
spec 27887 1 2443
imp 1083 27736
imp 27576 27891
all 27892
all 27893
imp 27894 89
imp 27722 27895
imp 27896 89
spec 27703 17 2443
mp 27722 2443 2443
= 248 22022
imp 27900 89
all 27901
imp 27902 89
imp 27903 89
imp 22021 27904
imp 27905 89
= 142 22022
imp 27907 89
all 27908
imp 27909 89
imp 27910 89
imp 22021 27911
imp 27912 89
imp 27906 27913
imp 3921 27914
= 248 1044
imp 27916 89
all 27917
imp 27918 89
imp 27919 89
imp 1042 27920
imp 27921 89
imp 27803 27922
imp 27877 27923
all 27924
spec 27925 5 2443
spec 27915 1 27926
mp 27576 27927 2443
* 359 349
s 27929
= 7 27930
imp 27931 89
all 27932
imp 27933 89
* 1 27930
+ 27935 5
= 323 27936
imp 27937 89
all 27938
imp 27939 89
imp 27940 89
imp 27934 27941
imp 27942 89
imp 27943 27906
imp 3921 27944
imp 23206 27803
imp 27877 27946
all 27947
spec 27948 5 2443
spec 27945 1 27949
mp 27576 27950 2443
mp 1083 27951 2443
mp 27729 27928 27952
intro 27953
intro 27954
gen 27955
gen 27956
mp 27894 27899 27957
intro 27958
mp 27897 27898 27959
intro 27960
mp 27705 27890 27961
intro 27962
intro 27963
mp 27740 2443 2443
intro 27965
intro 27966
mp 27742 2443 27967
intro 27968
dne 27969
mp 27740 27964 27970
intro 27971
intro 27899
intro 27973
mp 27742 2443 27974
intro 27975
dne 27976
mp 27722 27972 27977
intro 27978
mp 27743 27979 2443
mp 27889 2443 27980
intro 27981
gen 27982
mp 27745 27861 27983
intro 27984
dne 27985
mp 27708 2443 27986
intro 27987
gen 27988
mp 27595 27677 27989
intro 27990
dne 27991
intro 27992
mp 27532 2443 2443
intro 27994
intro 27995
mp 27534 2443 27996
intro 27997
dne 27998
mp 27532 27993 27999
intro 28000
mp 27526 2443 2443
intro 28002
intro 28003
mp 27534 2443 28004
intro 28005
dne 28006
mp 27526 28001 28007
intro 28008
mp 27535 2443 2443
intro 28010
intro 28011
mp 27537 2443 28012
intro 28013
dne 28014
mp 27535 28009 28015
intro 28016
mp 27537 2443 4174
intro 28018
dne 28019
mp 590 28017 28020
intro 28021
mp 27538 28022 2443
mp 27589 2443 28023
intro 28024
gen 28025
mp 27540 27557 28026
intro 28027
dne 28028
gen 28029
gen 28030
gen 28031
gen 28032
mp 1068 27523 28033
intro 28034
imp 1051 27736
imp 13522 28036
all 28037
all 28038
imp 28039 89
all 28040
imp 28041 89
imp 625 28042
all 28043
spec 28043 5 2443
mp 13633 28045 13651
intro 28046
= 184 340
imp 28048 89
all 28049
imp 28050 89
imp 28051 28036
all 28052
all 28053
imp 28054 89
all 28055
imp 28056 89
imp 782 28057
imp 28043 28058
all 28059
imp 12466 1005
all 28061
all 28062
imp 28063 89
all 28064
imp 28065 89
imp 15366 28066
ind 28043
= 0 678
imp 28069 89
all 28070
imp 28071 89
imp 28072 89
imp 667 28073
imp 28074 89
imp 18858 28075
imp 12466 28076
all 28077
all 28078
spec 28064 0 2443
= 184 17
imp 28081 89
all 28082
imp 28083 89
spec 196 5 2443
= 360 0
imp 28086 89
all 28087
imp 28088 89
imp 112 9911
imp 28089 28090
spec 9920 0 9921
spec 28091 5 28092
mp 12466 28093 2443
mp 15366 28094 15368
mp 28084 28085 28095
intro 28096
dne 28097
intro 28098
intro 28099
gen 28100
gen 28101
mp 28079 28080 28102
intro 28103
intro 28104
mp 28067 28068 28105
mp 625 2443 2443
imp 1083 892
imp 9899 28108
all 28109
all 28110
imp 28111 89
all 28112
imp 28113 89
imp 22029 89
all 28115
spec 18727 5 18740
= 184 302
imp 28118 89
all 28119
imp 28120 89
imp 23163 27810
imp 28121 28122
all 28123
all 28124
imp 28125 89
all 28126
imp 28127 89
* 340 248
s 28129
= 184 28130
imp 28131 89
all 28132
imp 28133 89
* 1 28130
+ 28135 17
= 5 28136
imp 28137 89
all 28138
imp 28139 89
imp 28140 89
imp 28134 28141
imp 28142 89
imp 27922 27810
imp 1036 28144
all 28145
all 28146
imp 28147 89
imp 28143 28148
imp 28149 89
imp 28150 89
all 28151
imp 27599 1827
imp 590 28153
all 28154
* 321 255
s 28156
= 184 28157
imp 28158 89
all 28159
imp 28160 89
* 1 28157
+ 28162 17
= 5 28163
imp 28164 89
all 28165
imp 28166 89
imp 28167 89
imp 28161 28168
imp 28169 89
= 255 1076
imp 28171 89
all 28172
imp 28173 89
imp 28174 89
imp 1074 28175
imp 28176 89
= 127 1076
imp 28178 89
all 28179
imp 28180 89
imp 28181 89
imp 1074 28182
imp 28183 89
imp 28177 28184
imp 27576 28185
all 28186
all 28187
imp 28188 89
imp 28170 28189
imp 28190 89
imp 28191 89
all 28192
imp 28193 89
imp 27599 28194
imp 28155 28195
imp 1823 28196
imp 625 8588
imp 590 28198
all 28199
= 5 27380
imp 28201 89
all 28202
imp 28203 89
imp 28204 89
imp 27379 28205
imp 28206 89
= 295 23156
imp 28208 89
all 28209
imp 28210 89
imp 28211 89
imp 23154 28212
imp 28213 89
= 127 23156
imp 28215 89
all 28216
imp 28217 89
imp 28218 89
imp 23154 28219
imp 28220 89
imp 28214 28221
imp 870 28222
all 28223
all 28224
imp 28225 89
imp 28207 28226
imp 28227 89
imp 28228 89
all 28229
imp 28230 89
imp 16810 28231
imp 28200 28232
imp 1819 28233
all 28234
= 342 878
imp 28236 89
all 28237
imp 28238 89
imp 28239 89
imp 876 28240
imp 28241 89
imp 28242 892
imp 870 28243
all 28244
all 28245
imp 28246 89
imp 866 28247
imp 28248 89
imp 28249 89
all 28250
imp 28251 89
imp 625 28252
imp 859 28253
imp 852 28254
all 28255
all 28256
spec 908 5 2443
spec 28257 127 28258
spec 28235 17 28259
spec 28197 1 28260
mp 719 28261 2443
= 8 295
imp 28263 89
all 28264
imp 28265 89
imp 28266 1827
imp 590 28267
spec 28268 1 2443
mp 590 28269 2443
= 143 255
imp 28271 89
all 28272
imp 28273 89
= 25 248
imp 28275 89
all 28276
imp 28277 89
imp 10598 123
imp 28278 28279
spec 139 127 12485
spec 28280 248 28281
mp 723 28282 2443
mp 28274 28283 2443
mp 16810 28270 28284
intro 28285
intro 28286
gen 28287
mp 730 28262 28288
= 10225 142
imp 28290 89
all 28291
imp 28292 89
= 25 342
imp 28294 89
all 28295
imp 28296 89
imp 10237 123
imp 28297 28298
spec 139 255 12485
spec 28299 127 28300
* 340 295
s 28302
= 7 28303
imp 28304 89
all 28305
imp 28306 89
* 1 28303
+ 28308 5
= 342 28309
imp 28310 89
all 28311
imp 28312 89
imp 28313 89
imp 28307 28314
imp 28315 89
= 8 342
imp 28317 89
all 28318
imp 28319 89
imp 28316 28320
= 8 349
imp 28322 89
all 28323
imp 28324 89
imp 1083 28325
all 28326
= 8 323
imp 28328 89
all 28329
imp 28330 89
imp 27368 28331
all 28332
all 28333
spec 913 255 2443
spec 28334 248 28335
spec 28327 17 28336
spec 28321 1 28337
mp 22029 28338 2443
mp 28266 28301 28339
mp 28293 28340 2443
mp 723 28289 28341
= 184 296
imp 28343 89
all 28344
imp 28345 89
imp 23206 28184
imp 28346 28347
all 28348
all 28349
imp 28350 89
all 28351
imp 28352 89
spec 28351 1 2443
imp 4009 89
= 360 295
imp 28356 89
all 28357
imp 28358 89
= 255 21911
imp 28360 89
all 28361
imp 28362 89
imp 28363 89
imp 21910 28364
imp 28365 89
= 142 21911
imp 28367 89
all 28368
imp 28369 89
imp 28370 89
imp 21910 28371
imp 28372 89
imp 28366 28373
imp 28359 28374
= 248 23156
imp 28376 89
all 28377
imp 28378 89
imp 28379 89
imp 23154 28380
imp 28381 89
imp 28214 28382
imp 27696 28383
all 28384
spec 28385 5 2443
spec 28375 1 28386
mp 1036 28387 2443
* 359 323
s 28389
= 7 28390
imp 28391 89
all 28392
imp 28393 89
* 1 28390
+ 28395 5
= 330 28396
imp 28397 89
all 28398
imp 28399 89
imp 28400 89
imp 28394 28401
imp 28402 89
imp 28403 28366
imp 28359 28404
imp 23234 28214
imp 27696 28406
all 28407
spec 28408 5 2443
spec 28405 1 28409
mp 1036 28410 2443
mp 23163 28411 2443
mp 27922 28388 28412
intro 28413
= 25 255
imp 28415 89
all 28416
imp 28417 89
imp 2091 9911
imp 136 28419
spec 225 5 2443
spec 28420 248 28421
spec 14327 248 14328
mp 28121 28423 2443
mp 28418 28422 28424
mp 28355 28425 2443
mp 1036 28414 28426
mp 27810 2443 28427
intro 28428
* 6 342
s 28430
= 184 28431
imp 28432 89
all 28433
imp 28434 89
* 1 28431
+ 28436 17
= 142 28437
imp 28438 89
all 28439
imp 28440 89
imp 28441 89
imp 28435 28442
imp 28443 89
subst 2022 5 248 2443 4752
* 302 349
s 28446
= 7 28447
imp 28448 89
all 28449
imp 28450 89
* 1 28447
+ 28452 5
= 323 28453
imp 28454 89
all 28455
imp 28456 89
imp 28457 89
imp 28451 28458
imp 28459 89
= 7 344
imp 28461 89
all 28462
imp 28463 89
+ 350 5
= 142 28465
imp 28466 89
all 28467
imp 28468 89
imp 28469 89
imp 28464 28470
imp 28471 89
= 341 28447
imp 28473 89
all 28474
imp 28475 89
+ 28452 142
= 323 28477
imp 28478 89
all 28479
imp 28480 89
imp 28481 89
imp 28476 28482
imp 28483 89
= 7 325
imp 28485 89
all 28486
imp 28487 89
+ 331 5
= 330 28489
imp 28490 89
all 28491
imp 28492 89
imp 28493 89
imp 28488 28494
imp 28495 89
imp 28496 7777
imp 339 28497
= 184 25639
imp 28499 89
all 28500
imp 28501 89
+ 25644 17
= 304 28503
imp 28504 89
all 28505
imp 28506 89
imp 28507 89
imp 28502 28508
imp 28509 89
imp 25652 119
imp 28510 28511
all 28512
* 359 304
s 28514
= 184 28515
imp 28516 89
all 28517
imp 28518 89
* 1 28515
+ 28520 17
= 311 28521
imp 28522 89
all 28523
imp 28524 89
imp 28525 89
imp 28519 28526
imp 28527 89
= 7 28515
imp 28529 89
all 28530
imp 28531 89
+ 28520 5
= 311 28533
imp 28534 89
all 28535
imp 28536 89
imp 28537 89
imp 28532 28538
imp 28539 89
imp 28540 119
imp 28528 28541
all 28542
all 28543
= 480 821
imp 28545 89
all 28546
imp 28547 89
imp 28548 89
imp 819 28549
imp 28550 89
= 480 971
imp 28552 89
all 28553
imp 28554 89
imp 28555 89
imp 970 28556
imp 28557 89
imp 28558 119
imp 28551 28559
all 28560
all 28561
all 28562
spec 984 349 2443
spec 28563 342 28564
spec 28544 248 28565
spec 28513 127 28566
spec 28498 1 28567
mp 28484 28568 2443
mp 28460 28569 2443
subst 28472 127 1 28570 2443
intro 28571
* 6 323
s 28573
= 184 28574
imp 28575 89
all 28576
imp 28577 89
* 1 28574
+ 28579 17
= 330 28580
imp 28581 89
all 28582
imp 28583 89
imp 28584 89
imp 28578 28585
imp 28586 89
subst 16436 248 5 28445 26031
subst 28587 5 248 28588 2443
mp 28460 28572 28589
subst 28444 248 5 28445 28590
mp 27810 2443 28591
intro 28592
mp 28355 28429 28593
intro 28594
dne 28595
intro 28596
intro 28597
gen 28598
gen 28599
mp 28125 28354 28600
intro 28601
intro 28602
mp 28147 2443 2443
intro 28604
intro 28605
mp 28149 2443 28606
intro 28607
dne 28608
mp 28147 28603 28609
intro 28610
mp 28143 2443 2443
intro 28612
intro 28613
mp 28149 2443 28614
intro 28615
dne 28616
mp 28143 28611 28617
intro 28618
mp 28150 28619 2443
mp 28353 2443 28620
intro 28621
gen 28622
mp 28152 28342 28623
intro 28624
dne 28625
mp 28128 2443 28626
intro 28627
gen 28628
mp 28116 28117 28629
intro 28630
dne 28631
mp 28114 2443 28632
intro 28633
gen 28634
mp 28041 28107 28635
intro 28636
dne 28637
intro 28638
spec 12484 17 12486
mp 117 28640 12488
mp 782 28641 2443
mp 625 28639 28642
intro 28643
intro 28644
gen 28645
mp 28060 28106 28646
mp 28044 28047 28647
intro 28648
intro 28649
intro 28650
gen 28651
gen 28652
gen 28653
gen 28654
mp 1018 28035 28655
intro 28656
+ 829 5
= 28658 248
imp 28659 89
all 28660
imp 28661 89
imp 28662 89
imp 970 28663
imp 28664 89
+ 829 17
= 28666 248
imp 28667 89
all 28668
imp 28669 89
imp 28670 89
imp 819 28671
imp 28672 89
= 360 28130
imp 28674 89
all 28675
imp 28676 89
* 28130 1
+ 28678 127
= 28679 255
imp 28680 89
all 28681
imp 28682 89
imp 28683 89
imp 28677 28684
imp 28685 89
= 7 28130
imp 28687 89
all 28688
imp 28689 89
+ 28678 5
= 28691 255
imp 28692 89
all 28693
imp 28694 89
imp 28695 89
imp 28690 28696
imp 28697 89
imp 28698 2090
imp 28686 28699
* 28157 1
+ 28701 17
= 28702 295
imp 28703 89
all 28704
imp 28705 89
imp 28706 89
imp 28161 28707
imp 28708 89
= 7 28157
imp 28710 89
all 28711
imp 28712 89
+ 28701 5
= 28714 295
imp 28715 89
all 28716
imp 28717 89
imp 28718 89
imp 28713 28719
imp 28720 89
imp 28721 119
imp 28709 28722
all 28723
= 941 342
imp 28725 89
all 28726
imp 28727 89
imp 28728 89
imp 940 28729
imp 28730 89
= 649 342
imp 28732 89
all 28733
imp 28734 89
imp 28735 89
imp 647 28736
imp 28737 89
imp 28738 119
imp 28731 28739
all 28740
all 28741
spec 960 142 2443
spec 28742 662 28743
spec 28724 5 28744
spec 28700 1 28745
+ 28135 5
= 255 28747
imp 28748 89
all 28749
imp 28750 89
imp 28751 89
imp 28690 28752
imp 28753 89
imp 28754 28698
* 872 1
+ 28756 5
= 28757 295
imp 28758 89
all 28759
imp 28760 89
imp 28761 89
imp 876 28762
imp 28763 89
imp 885 28764
all 28765
= 669 342
imp 28767 89
all 28768
imp 28769 89
imp 28770 89
imp 667 28771
imp 28772 89
imp 18792 28773
all 28774
all 28775
spec 965 142 2443
spec 28776 127 28777
spec 28766 17 28778
spec 28755 5 28779
mp 828 28780 2443
mp 28673 28746 28781
spec 28755 1 28779
mp 978 28783 2443
mp 28665 28782 28784
intro 28785
intro 28786
gen 28787
gen 28788
gen 28789
gen 28790
gen 28791
mp 985 28657 28792
intro 28793
mp 667 2443 2443
intro 28795
intro 28796
mp 684 2443 28797
intro 28798
dne 28799
mp 667 2443 28800
mp 682 2443 2443
intro 28802
intro 28803
mp 684 2443 28804
intro 28805
dne 28806
spec 28668 1 2443
* 787 5
+ 28809 17
= 28810 1
subst 9356 142 678 2443 9358
= 28810 42
= 829 820
spec 66 663 2443
spec 28814 1 28815
refl 669
law 28817
subst 28813 668 677 28816 28818
subst 28811 678 142 28812 28819
mp 670 28808 28820
intro 28821
mp 28670 2443 28822
intro 28823
gen 28824
mp 681 28807 28825
intro 28826
dne 28827
mp 673 28801 28828
intro 28829
intro 28830
gen 28831
gen 28832
gen 28833
gen 28834
mp 966 28794 28835
intro 28836
imp 927 89
all 28838
= 127 17
+ 922 17
= 923 28841
= 10539 12686
= 142 127
imp 28843 28844
spec 16929 17 16930
spec 28845 922 28846
* 321 17
+ 28848 142
= 28849 1
* 321 1
+ 28851 127
+ 28848 127
= 28852 28853
= 360 321
imp 28855 89
all 28856
imp 28857 89
= 341 302
imp 28859 89
all 28860
imp 28861 89
+ 27558 127
= 28863 255
+ 28851 142
= 28865 255
imp 28866 219
imp 28864 28867
imp 28862 28868
= 322 296
imp 28870 89
all 28871
imp 28872 89
+ 27678 142
= 28874 295
* 302 1
+ 28876 248
= 28877 295
imp 28878 219
imp 28875 28879
imp 28873 28880
all 28881
= 303 1241
imp 28883 89
all 28884
imp 28885 89
+ 523 248
= 28887 342
* 296 1
+ 28889 17
= 28890 342
imp 28891 219
imp 28888 28892
imp 28886 28893
all 28894
all 28895
= 341 1223
imp 28897 89
all 28898
imp 28899 89
+ 2574 127
= 28901 349
* 1241 1
+ 28903 17
= 28904 349
imp 28905 219
imp 28902 28906
imp 28900 28907
all 28908
all 28909
all 28910
all 16860
spec 935 248 2443
spec 28912 142 28913
spec 28911 17 28914
spec 28896 127 28915
spec 28882 1 28916
spec 28869 5 28917
mp 28858 28918 2443
mp 927 28919 2443
mp 924 28920 2443
mp 123 21688 28921
= 322 302
imp 28923 89
all 28924
imp 28925 89
= 28849 255
= 28852 255
imp 28928 625
imp 28927 28929
imp 28926 28930
= 303 296
imp 28932 89
all 28933
imp 28934 89
+ 27678 248
= 28936 295
+ 28876 142
= 28938 295
imp 28939 219
imp 28937 28940
imp 28935 28941
all 28942
= 297 1241
imp 28944 89
all 28945
imp 28946 89
+ 523 255
= 28948 342
imp 28949 28892
imp 28947 28950
all 28951
all 28952
spec 28911 127 28914
spec 28953 17 28954
spec 28943 5 28955
spec 28931 1 28956
mp 921 28957 2443
mp 924 28958 2443
mp 927 28959 2443
mp 219 28922 28960
subst 2022 5 1 28961 4752
subst 2042 1 5 28962 10132
refl 28841
law 28964
subst 28854 5 1 28963 28965
= 1 28863
refl 926
law 28968
subst 28967 926 248 2443 28969
subst 2306 926 28841 28966 28970
subst 28850 248 28841 28971 2443
mp 28842 28847 28972
mp 28840 2443 28973
intro 28974
gen 28975
mp 28839 2443 28976
intro 28977
dne 28978
mp 37 2443 28979
intro 28980
gen 28981
mp 944 2443 28982
intro 28983
dne 28984
intro 28985
mp 952 2443 2443
intro 28987
intro 28988
mp 954 2443 28989
intro 28990
dne 28991
mp 952 28986 28992
intro 28993
mp 647 2443 2443
intro 28995
intro 28996
mp 954 2443 28997
intro 28998
dne 28999
mp 647 28994 29000
intro 29001
mp 955 29002 2443
intro 29003
mp 945 2443 2443
intro 29005
intro 29006
mp 947 2443 29007
intro 29008
dne 29009
mp 945 29004 29010
intro 29011
intro 17322
intro 29013
mp 947 2443 29014
intro 29015
dne 29016
mp 940 29012 29017
intro 29018
mp 948 29019 2443
intro 29020
intro 29021
gen 29022
gen 29023
gen 29024
gen 29025
mp 961 28837 29026
intro 29027
s 28849
+ 29029 1
= 29030 28849
imp 29031 89
all 29032
imp 29033 89
spec 196 923 2443
+ 28863 1
= 29036 28849
imp 29037 89
all 29038
imp 29039 89
= 29030 28863
imp 29041 89
all 29042
imp 29043 89
* 302 127
+ 29045 248
s 29046
+ 29047 1
+ 16324 142
= 29048 29049
imp 29050 89
all 29051
imp 29052 89
+ 29049 1
= 29054 5
imp 29055 89
all 29056
imp 29057 89
= 29048 5
imp 29059 89
all 29060
imp 29061 89
imp 29058 29062
imp 29053 29063
* 296 142
+ 29065 255
s 29066
+ 29067 1
= 29068 17
imp 29069 89
all 29070
imp 29071 89
= 29068 5
imp 29073 89
all 29074
imp 29075 89
imp 123 29076
imp 29072 29077
all 29078
s 923
spec 140 29080 2443
spec 29079 926 29081
spec 29064 923 29082
+ 28848 321
+ 29084 1
= 29085 28863
imp 29086 89
all 29087
imp 29088 89
= 29030 29084
imp 29090 89
all 29091
imp 29092 89
+ 29045 302
= 29048 29094
imp 29095 89
all 29096
imp 29097 89
+ 29094 1
= 29099 5
imp 29100 89
all 29101
imp 29102 89
imp 29103 29062
imp 29098 29104
+ 922 340
spec 29079 29106 29081
spec 29105 926 29107
+ 28848 340
+ 29109 1
= 29110 29084
imp 29111 89
all 29112
imp 29113 89
= 29030 29109
imp 29115 89
all 29116
imp 29117 89
+ 29045 321
= 29048 29119
imp 29120 89
all 29121
imp 29122 89
+ 29119 1
= 29124 5
imp 29125 89
all 29126
imp 29127 89
imp 29128 29062
imp 29123 29129
+ 922 359
spec 29079 29131 29081
spec 29130 29106 29132
= 29080 29131
= 29029 1
imp 29135 29062
spec 125 29080 2443
spec 29136 29131 29137
= 1 29109
addS 922 127
law 29140
refl 29131
law 29142
subst 29139 29131 29080 29141 29143
mp 29134 29138 29144
mp 29118 29133 29145
+ 28848 1
= 29147 28848
imp 29148 89
all 29149
imp 29150 89
+ 29045 1
= 29152 29045
imp 29153 89
all 29154
imp 29155 89
+ 29045 5
= 29124 29157
imp 29158 89
all 29159
imp 29160 89
imp 3944 29161
imp 29156 29162
+ 29065 1
= 29164 29065
imp 29165 89
all 29166
imp 29167 89
+ 29065 17
+ 29169 1
+ 29065 5
= 29170 29171
imp 29172 89
all 29173
imp 29174 89
imp 123 29175
imp 29168 29176
all 29177
+ 2544 1
= 29179 127
imp 29180 89
all 29181
imp 29182 89
+ 2544 17
+ 29184 1
= 29185 150
imp 29186 89
all 29187
imp 29188 89
imp 123 29189
imp 29183 29190
all 29191
all 29192
spec 159 922 2443
spec 29193 922 29194
spec 29178 359 29195
spec 29163 340 29196
spec 107 922 2443
mp 29151 29197 29198
mp 921 29199 2443
mp 29114 29146 29200
mp 29093 29108 29201
+ 27558 1
= 29203 28863
imp 29204 89
all 29205
imp 29206 89
= 29085 27558
imp 29208 89
all 29209
imp 29210 89
= 29099 16324
imp 29212 89
all 29213
imp 29214 89
= 16325 5
imp 29216 89
all 29217
imp 29218 89
imp 29219 29103
imp 29215 29220
+ 29065 296
+ 29222 1
= 29223 17
imp 29224 89
all 29225
imp 29226 89
= 29223 5
imp 29228 89
all 29229
imp 29230 89
imp 123 29231
imp 29227 29232
all 29233
spec 140 29106 2443
spec 29234 925 29235
spec 29221 926 29236
* 321 183
+ 29238 1
= 29239 27558
imp 29240 89
all 29241
imp 29242 89
= 29085 29238
imp 29244 89
all 29245
imp 29246 89
* 302 359
= 29099 29248
imp 29249 89
all 29250
imp 29251 89
+ 29248 1
= 29253 5
imp 29254 89
all 29255
imp 29256 89
imp 29257 29103
imp 29252 29258
* 340 6
spec 29234 29260 29235
spec 29259 925 29261
= 29106 29260
= 29084 1
imp 29264 29103
spec 125 29106 2443
spec 29265 29260 29266
= 1 29238
mulS 340 5
law 29269
refl 29260
law 29271
subst 29268 29260 29106 29270 29272
mp 29263 29267 29273
mp 29247 29262 29274
= 322 321
imp 29276 89
all 29277
imp 29278 89
= 303 302
imp 29280 89
all 29281
imp 29282 89
= 29253 27678
imp 29284 89
all 29285
imp 29286 89
imp 9911 29287
imp 29283 29288
= 297 296
imp 29290 89
all 29291
imp 29292 89
= 16334 523
imp 29294 89
all 29295
imp 29296 89
imp 123 29297
imp 29293 29298
all 29299
* 1241 17
+ 29301 1
= 29302 163
imp 29303 89
all 29304
imp 29305 89
imp 123 29306
imp 4054 29307
all 29308
all 29309
spec 172 340 2443
spec 29310 340 29311
spec 29300 6 29312
spec 29289 1 29313
spec 107 340 2443
mp 29279 29314 29315
mp 201 29316 2443
mp 29243 29275 29317
mp 29211 29237 29318
= 926 926
spec 29205 17 2443
mp 29320 29321 28969
intro 29322
mp 29207 29319 29323
mp 29089 29202 29324
mp 29044 29083 29325
= 926 923
= 28863 1
imp 29328 29058
spec 125 926 2443
spec 29329 923 29330
= 1 28849
refl 923
law 29333
subst 29332 923 248 2443 29334
subst 29328 248 923 29335 2443
mp 29327 29331 29336
mp 29040 29326 29337
mp 29034 29035 29338
intro 29339
mp 201 29340 12233
intro 29341
dne 29342
intro 29343
intro 29344
intro 29345
gen 29346
gen 29347
gen 29348
gen 29349
gen 29350
gen 29351
mp 936 29028 29352
intro 29353
mp 219 13427 18514
imp 2090 136
spec 125 5 2443
spec 29356 1 29357
mp 119 29358 13434
mp 123 2443 29359
intro 29360
mp 3965 29355 29361
intro 29362
gen 29363
gen 29364
mp 917 29354 29365
intro 29366
+ 5 677
= 29368 142
spec 28276 677 2443
* 5 787
+ 17 29371
= 29372 1
spec 12040 677 12041
subst 29373 678 142 28812 29374
mp 29369 29370 29375
intro 29376
mp 28278 2443 29377
intro 29378
gen 29379
mp 681 28807 29380
intro 29381
dne 29382
intro 29383
gen 29384
gen 29385
gen 29386
gen 29387
mp 914 29367 29388
intro 29389
s 16884
* 29391 1
* 28130 17
s 29393
= 29392 29394
imp 29395 89
all 29396
imp 29397 89
imp 1976 29398
all 29399
imp 29400 89
all 29401
imp 219 727
imp 590 29403
all 29404
* 6 255
s 29406
* 29407 1
* 22004 17
s 29409
= 29408 29410
imp 29411 89
all 29412
imp 29413 89
imp 782 29414
all 29415
imp 29416 89
all 29417
imp 29418 89
imp 29405 29419
imp 719 29420
spec 801 17 2443
spec 29421 5 29422
mp 852 29423 2443
mp 859 29424 2443
+ 28135 127
= 5 29426
imp 29427 89
all 29428
imp 29429 89
imp 29430 89
imp 28677 29431
imp 29432 89
imp 1051 27810
imp 1036 29434
all 29435
all 29436
imp 29437 89
imp 29433 29438
imp 29439 89
imp 29440 89
all 29441
imp 29442 89
s 28809
* 786 248
+ 29445 17
* 29444 29446
+ 248 29447
= 29448 821
imp 29449 89
all 29450
imp 29451 89
imp 29452 89
imp 819 29453
imp 29454 89
* 28157 127
s 29456
* 28156 295
+ 29458 142
* 29457 29459
+ 295 29460
= 29461 878
imp 29462 89
all 29463
imp 29464 89
imp 29465 89
imp 876 29466
imp 29467 89
imp 885 29468
imp 870 29469
all 29470
all 29471
imp 29472 89
imp 29455 29473
imp 29474 89
s 668
* 662 142
+ 29477 5
* 29476 29478
+ 142 29479
spec 29441 29480 2443
= 25 786
imp 29482 89
all 29483
imp 29484 89
imp 136 14326
spec 190 5 2443
spec 29486 662 29487
= 143 786
imp 29489 89
all 29490
imp 29491 89
= 25 142
imp 29493 89
all 29494
imp 29495 89
imp 10598 136
imp 16802 29497
spec 13453 127 13454
spec 29498 662 29499
mp 29496 29500 2443
+ 14698 1
= 29502 786
imp 29503 89
all 29504
imp 29505 89
= 143 14698
imp 29507 89
all 29508
imp 29509 89
= 10006 249
imp 29511 89
all 29512
imp 29513 89
+ 249 1
= 29515 5
imp 29516 89
all 29517
imp 29518 89
imp 29519 10598
imp 29514 29520
= 10086 17
imp 29522 89
all 29523
imp 29524 89
imp 123 10090
imp 29525 29526
all 29527
spec 140 127 2443
spec 29528 265 29529
spec 29521 662 29530
= 127 265
spec 18395 265 18396
= 1 14698
spec 56 127 2443
refl 265
law 29536
subst 29534 265 127 29535 29537
mp 29532 29533 29538
mp 29510 29531 29539
= 29515 922
imp 29541 89
all 29542
imp 29543 89
imp 10598 29544
imp 16758 29545
= 577 321
imp 29547 89
all 29548
imp 29549 89
+ 11086 1
= 29551 27558
imp 29552 89
all 29553
imp 29554 89
imp 123 29555
imp 29550 29556
all 29557
= 29551 163
imp 29559 89
all 29560
imp 29561 89
imp 123 29562
imp 852 29563
all 29564
all 29565
spec 172 51 2443
spec 29566 183 29567
spec 29558 127 29568
spec 29546 127 29569
spec 581 17 2443
mp 16754 29570 29571
mp 10594 29572 10617
mp 29506 29540 29573
mp 29492 29501 29574
mp 29485 29488 29575
mp 819 2443 29576
* 1 29478
+ 29578 142
* 29579 663
+ 29580 5
= 29480 29581
spec 29450 29579 2443
s 829
* 29584 29446
+ 248 29585
* 1 29446
+ 29587 248
* 29588 787
+ 29589 17
= 29586 29590
s 28678
* 28129 255
+ 29593 5
* 29592 29594
+ 255 29595
* 1 29594
+ 29597 255
* 29598 28130
+ 29599 5
= 29596 29600
all 29601
s 28701
* 28156 17
+ 29604 5
* 29603 29605
+ 17 29606
* 1 29605
+ 29608 17
* 29609 28157
+ 29610 5
= 29607 29611
all 29612
all 29613
spec 814 662 2443
spec 29614 142 29615
spec 29602 5 29616
spec 29591 1 29617
mp 29582 29583 29618
intro 29619
mp 29452 29577 29620
intro 29621
mp 29455 2443 29622
= 28756 29460
imp 29624 89
all 29625
imp 29626 89
* 27343 1
= 29628 5
imp 29629 89
all 29630
imp 29631 89
= 11600 27380
imp 29633 89
all 29634
imp 29635 89
imp 29636 89
imp 27379 29637
imp 29638 89
imp 29632 29639
imp 27387 29640
+ 29593 127
* 29394 29642
= 184 27389
imp 29644 89
all 29645
imp 29646 89
+ 27394 17
= 349 29648
imp 29649 89
all 29650
imp 29651 89
imp 29652 89
imp 29647 29653
imp 29654 89
* 27389 1
= 29656 5
imp 29657 89
all 29658
imp 29659 89
+ 349 5
= 29661 29648
imp 29662 89
all 29663
imp 29664 89
imp 29665 89
imp 29647 29666
imp 29667 89
imp 29660 29668
imp 29655 29669
all 29670
= 184 27930
imp 29672 89
all 29673
imp 29674 89
+ 27935 17
= 323 29676
imp 29677 89
all 29678
imp 29679 89
imp 29680 89
imp 29675 29681
imp 29682 89
* 27930 1
= 29684 5
imp 29685 89
all 29686
imp 29687 89
+ 323 5
= 29689 29676
imp 29690 89
all 29691
imp 29692 89
imp 29693 89
imp 29675 29694
imp 29695 89
imp 29688 29696
imp 29683 29697
all 29698
all 29699
= 330 821
imp 29701 89
all 29702
imp 29703 89
imp 29704 89
imp 819 29705
imp 29706 89
= 10402 821
imp 29708 89
all 29709
imp 29710 89
imp 29711 89
imp 819 29712
imp 29713 89
imp 833 29714
imp 29707 29715
all 29716
all 29717
all 29718
spec 847 255 2443
spec 29719 248 29720
spec 29700 5 29721
spec 29671 1 29722
spec 29641 29643 29723
mp 885 29724 2443
= 28756 29457
imp 29726 89
all 29727
imp 29728 89
* 302 295
s 29730
* 29731 142
s 29732
= 29628 29733
imp 29734 89
all 29735
imp 29736 89
* 29733 5
= 29628 29738
imp 29739 89
all 29740
imp 29741 89
imp 29737 29742
= 29656 17
imp 29744 89
all 29745
imp 29746 89
= 29656 69
imp 29748 89
all 29749
imp 29750 89
imp 29747 29751
all 29752
spec 610 29391 2443
spec 29753 29394 29754
spec 29743 29642 29755
* 6 295
s 29757
* 29758 1
= 29759 29733
imp 29760 89
all 29761
imp 29762 89
imp 16395 29763
spec 29764 5 2443
mp 870 29765 2443
mp 29729 29756 29766
mp 29627 29725 29767
intro 29768
intro 29769
gen 29770
gen 29771
mp 29472 29623 29772
intro 29773
mp 29475 29481 29774
intro 29775
mp 29443 2443 29776
intro 29777
gen 29778
mp 29402 29425 29779
intro 29780
dne 29781
intro 29782
intro 29783
intro 29784
gen 29785
gen 29786
gen 29787
gen 29788
mp 909 29390 29789
intro 29790
mp 819 2443 2443
intro 29792
intro 29793
mp 827 2443 29794
intro 29795
dne 29796
mp 819 2443 29797
mp 825 2443 2443
intro 29799
intro 29800
mp 827 2443 29801
intro 29802
dne 29803
+ 255 17
= 29805 29426
imp 29806 89
all 29807
imp 29808 89
= 28678 17
imp 29810 89
all 29811
+ 28162 142
= 14103 29813
imp 29814 89
all 29815
imp 29816 89
* 8 28130
+ 29818 127
= 29805 29819
spec 29815 8 2443
* 18 28157
+ 29822 142
= 12686 29823
* 5 28130
+ 29825 127
subst 9891 255 29826 2443 9893
* 17 28157
+ 29828 142
+ 29829 1
= 29830 29823
* 28157 5
= 1 29832
refl 28678
law 29834
subst 29833 28678 17 2443 29835
subst 422 17 28678 29836 4747
+ 29829 29832
= 29838 1
* 142 248
* 1 29840
* 5 29840
* 5 248
+ 29843 127
+ 29842 29844
+ 5 29845
+ 16988 29846
+ 29841 29847
+ 1 29848
= 1 29823
= 29823 1
+ 29842 29843
+ 5 29852
+ 16988 29853
+ 29841 29854
+ 1 29855
+ 29856 127
* 248 255
* 5 29858
* 5 255
* 17 29858
* 17 255
+ 29861 29862
+ 17 29863
+ 29860 29864
+ 29859 29865
+ 5 29866
+ 29867 142
= 29868 1
+ 29855 127
+ 1 29870
+ 29866 142
+ 5 29872
= 29873 8
= 29872 1
+ 29854 127
+ 29841 29876
+ 29865 142
+ 29859 29878
+ 29859 1
= 29879 29880
= 29878 1
+ 29853 127
+ 16988 29883
+ 29864 142
+ 29860 29885
+ 29860 1
= 29886 29887
= 29885 1
+ 29852 127
+ 5 29890
+ 29863 142
+ 17 29892
= 29893 25
+ 29863 1
+ 29862 1
+ 29861 29896
= 29895 29897
* 255 295
* 127 29899
+ 29900 5
+ 29901 1
+ 29900 8
= 29902 29903
all 29904
spec 23 29842 2443
spec 29905 29843 29906
spec 29898 127 29907
refl 29891
law 29909
subst 29894 29890 29845 29908 29910
+ 29864 1
+ 17 29895
= 29912 29913
spec 12095 29852 12096
spec 29914 127 29915
subst 29889 29891 29846 29911 29916
refl 29884
law 29918
subst 29888 29883 29846 29917 29919
+ 29865 1
+ 29860 29912
= 29921 29922
* 17 295
+ 29924 5
+ 29925 1
+ 29924 8
= 29926 29927
all 29928
spec 23 16988 2443
spec 29929 29853 29930
spec 29923 127 29931
subst 29882 29884 29847 29920 29932
refl 29877
law 29934
subst 29881 29876 29847 29933 29935
+ 29866 1
+ 29859 29921
= 29937 29938
* 17 29899
+ 29940 5
+ 29941 1
+ 29940 8
= 29942 29943
all 29944
spec 23 29841 2443
spec 29945 29854 29946
spec 29939 127 29947
subst 29875 29877 29848 29936 29948
refl 29871
law 29950
subst 29874 29870 29848 29949 29951
+ 29867 1
+ 5 29937
= 29953 29954
spec 23 1 2443
spec 22 29855 29956
spec 29955 127 29957
subst 29869 29871 29849 29952 29958
= 29823 10539
= 29822 1
+ 29840 248
+ 51 29962
* 13 29963
+ 29858 255
+ 51 29965
* 12573 29966
= 29967 1
+ 29841 16988
+ 1 29969
+ 29970 29853
+ 29859 29860
+ 5 29972
+ 29973 29864
= 29974 1
+ 29969 29853
+ 1 29976
+ 29972 29864
+ 5 29978
= 29979 8
+ 29972 1
+ 29859 29887
= 29981 29982
spec 29945 16988 29946
spec 29983 29853 29984
refl 29977
law 29986
subst 29980 29976 29855 29985 29987
+ 29973 1
+ 5 29981
= 29989 29990
spec 22 29969 29956
spec 29991 29853 29992
subst 29975 29977 29856 29988 29993
* 1 29963
* 5 29963
+ 29995 29996
* 5 29966
* 17 29966
+ 29998 29999
= 30000 1
+ 29970 29996
+ 29973 29999
= 30003 29989
= 29999 1
* 5 29962
+ 14293 30006
* 17 29965
+ 14296 30008
= 30009 1
+ 5 30006
+ 17 30008
= 30012 25
+ 29858 1
* 17 30014
+ 29861 70
= 30015 30016
* 127 8
+ 163 599
= 30018 30019
all 30020
spec 74 5 2443
spec 30021 29840 30022
spec 30017 248 30023
refl 30011
law 30025
subst 30013 30006 29852 30024 30026
+ 1 30008
= 30009 30028
refl 30007
law 30030
subst 30029 14293 5 14298 30031
subst 30010 30011 29853 30027 30032
* 17 577
+ 14296 70
= 30034 30035
spec 30021 51 30022
spec 30036 29962 30037
subst 30005 30007 29853 30033 30038
refl 30002
law 30040
subst 30004 29996 29853 30039 30041
+ 1 29999
= 30000 30043
= 29998 1
* 1 29962
+ 52 30046
* 5 29965
+ 14293 30048
= 30049 1
+ 1 30046
+ 5 30048
= 30052 8
* 5 30014
+ 29859 59
= 30054 30055
spec 74 1 2443
spec 73 29840 30057
spec 30056 248 30058
refl 30051
law 30060
subst 30053 30046 29969 30059 30061
+ 1 30048
= 30049 30063
spec 53 1 2443
refl 30047
law 30066
subst 30064 52 1 30065 30067
subst 30050 30051 29970 30062 30068
* 5 577
+ 14293 59
= 30070 30071
spec 73 51 30057
spec 30072 29962 30073
subst 30045 30047 29970 30069 30074
refl 29997
law 30076
subst 30044 29995 29970 30075 30077
subst 30001 30002 29971 30042 30078
* 12573 1
+ 59 70
= 30080 30081
spec 80 1 2443
spec 79 5 30083
spec 30082 29963 30084
subst 29968 29997 29971 30079 30085
subst 29968 29971 29856 29994 30086
* 13 28130
* 12573 28157
= 30089 30080
= 28157 1
+ 29962 51
+ 29965 51
= 30093 1
+ 29840 11004
+ 29858 577
+ 51 30014
= 30096 30097
+ 29899 8
+ 29899 1
+ 5 30100
= 30099 30101
all 30102
spec 34 29840 2443
spec 30103 51 30104
spec 30098 248 30105
+ 29840 10011
+ 29858 11011
= 30108 30014
refl 30107
law 30110
subst 30109 10011 11004 11010 30111
+ 29965 1
+ 29858 10086
= 30113 30114
+ 29899 5
+ 30116 1
= 30117 30099
all 30118
spec 23 29840 2443
spec 30119 248 30120
spec 30115 51 30121
subst 30094 30107 30095 30112 30122
subst 30094 30095 29963 30106 30123
s 29962
= 1 30093
+ 29962 0
s 30127
+ 29965 0
s 30129
= 30130 208
add0 29962
law 30132
refl 30128
law 30134
subst 30131 30127 29962 30133 30135
addS 29962 0
law 30137
subst 30094 30128 30125 30136 30138
refl 30092
law 30140
subst 30126 30092 30125 30139 30141
= 28157 208
= 28156 1
* 10002 248
* 11004 255
= 30146 1
+ 248 29840
spec 11008 29840 11009
+ 249 29840
+ 10973 29858
+ 1 29858
= 30151 30152
refl 30150
law 30154
subst 30153 249 248 11029 30155
* 11004 1
+ 55 14352
= 30157 30158
spec 11197 142 11198
spec 30159 248 30160
subst 30147 30150 30148 30156 30161
subst 30147 30148 29962 30149 30162
= 28156 11202
refl 28129
law 30165
subst 30164 340 10002 10038 30166
subst 30144 30145 29962 30163 30167
refl 28130
law 30169
subst 30143 28129 29962 30168 30170
subst 30091 30125 30092 30142 30171
subst 30091 30092 29963 30124 30172
refl 30088
law 30174
subst 30090 28130 29963 30173 30175
= 29822 28162
refl 29818
law 30178
subst 30177 8 13 12632 30179
subst 29961 30088 29964 30176 30180
subst 29961 29964 29856 30087 30181
refl 29819
law 30183
subst 29960 29818 29856 30182 30184
subst 29851 29857 29849 29959 30185
subst 29850 29819 29849 30186 30184
+ 29846 29970
+ 29862 142
+ 29861 30189
+ 17 30190
+ 30191 29973
= 30192 1
+ 16988 29845
+ 29841 30194
+ 1 30195
+ 5 30196
+ 29860 30190
+ 29859 30198
+ 5 30199
+ 17 30200
= 30201 1
+ 5 30195
+ 1 30203
+ 17 30199
+ 5 30205
= 30206 8
= 30205 1
+ 5 30194
+ 29841 30209
+ 17 30198
+ 29859 30211
= 30212 29880
+ 17 29887
+ 29860 25
= 30214 30215
spec 11969 16988 11970
spec 30216 29845 30217
refl 30210
law 30219
subst 30213 30209 29847 30218 30220
+ 17 29880
+ 29859 25
= 30222 30223
spec 11969 29841 11970
spec 30224 30194 30225
subst 30208 30210 29848 30221 30226
refl 30204
law 30228
subst 30207 30203 29848 30227 30229
spec 11969 1 11970
spec 32 30195 30231
subst 30202 30204 29849 30230 30232
+ 29845 29970
+ 5 30234
+ 30190 29973
+ 17 30236
= 30237 25
= 30236 1
+ 16988 29844
+ 29841 30240
+ 1 30241
+ 29842 30242
+ 29860 30189
+ 29859 30244
+ 5 30245
+ 29861 30246
= 30247 1
+ 29842 30241
+ 1 30249
+ 29861 30245
+ 5 30251
= 30252 8
= 30251 1
+ 29842 30240
+ 29841 30255
+ 29861 30244
+ 29859 30257
= 30258 29880
+ 29861 29887
+ 29861 1
+ 29860 30261
= 30260 30262
+ 29900 1
+ 5 30264
= 29903 30265
all 30266
spec 34 29842 2443
spec 30267 16988 30268
spec 30263 29844 30269
refl 30256
law 30271
subst 30259 30255 30194 30270 30272
+ 29861 29880
+ 29859 30261
= 30274 30275
spec 30267 29841 30268
spec 30276 30240 30277
subst 30254 30256 30195 30273 30278
refl 30250
law 30280
subst 30253 30249 30195 30279 30281
+ 29861 8
+ 5 30261
= 30283 30284
spec 30267 1 30268
spec 30285 30241 30286
subst 30248 30250 30196 30282 30287
+ 29844 29970
+ 29842 30289
+ 30189 29973
+ 29861 30291
= 30292 30261
= 30291 1
+ 16988 127
+ 29841 30295
+ 1 30296
+ 29843 30297
+ 29860 142
+ 29859 30299
+ 5 30300
+ 29862 30301
= 30302 1
+ 29843 30296
+ 1 30304
+ 29862 30300
+ 5 30306
= 30307 8
= 30306 1
+ 29843 30295
+ 29841 30310
+ 29862 30299
+ 29859 30312
= 30313 29880
+ 29862 29887
+ 29860 29896
= 30315 30316
* 127 295
+ 30318 8
+ 30318 1
+ 5 30320
= 30319 30321
all 30322
spec 34 29843 2443
spec 30323 16988 30324
spec 30317 127 30325
refl 30311
law 30327
subst 30314 30310 30240 30326 30328
+ 29862 29880
+ 29859 29896
= 30330 30331
spec 30323 29841 30324
spec 30332 30295 30333
subst 30309 30311 30241 30329 30334
refl 30305
law 30336
subst 30308 30304 30241 30335 30337
+ 29862 8
+ 5 29896
= 30339 30340
spec 30323 1 30324
spec 30341 30296 30342
subst 30303 30305 30242 30338 30343
+ 127 29970
+ 29843 30345
+ 142 29973
+ 29862 30347
= 30348 29896
= 30347 1
+ 127 29969
+ 1 30351
+ 142 29972
+ 5 30353
= 30354 8
= 30353 1
+ 127 16988
+ 29841 30357
+ 142 29860
+ 29859 30359
= 30360 29880
spec 10540 16988 10541
refl 30358
law 30363
subst 30361 30357 30295 30362 30364
+ 142 29880
+ 29859 143
= 30366 30367
+ 248 8
+ 5 10006
= 30369 30370
all 30371
spec 34 127 2443
spec 30372 29841 30373
spec 30368 16988 30374
subst 30356 30358 30296 30365 30375
refl 30352
law 30377
subst 30355 30351 30296 30376 30378
+ 142 8
+ 5 143
= 30380 30381
spec 30372 1 30373
spec 30382 29969 30383
subst 30350 30352 30297 30379 30384
refl 30346
law 30386
subst 30349 30345 30297 30385 30387
+ 30189 1
+ 29862 143
= 30389 30390
+ 30318 5
+ 30392 1
= 30393 30319
all 30394
spec 23 29843 2443
spec 30395 127 30396
spec 30391 29970 30397
subst 30294 30346 30298 30388 30398
subst 30294 30298 30242 30344 30399
refl 30290
law 30401
subst 30293 30289 30242 30400 30402
+ 30190 1
+ 29861 30389
= 30404 30405
spec 29905 29844 29906
spec 30406 29970 30407
subst 30239 30290 30243 30403 30408
subst 30239 30243 30196 30288 30409
refl 30235
law 30411
subst 30238 30234 30196 30410 30412
+ 30191 1
+ 17 30404
= 30414 30415
spec 12095 29845 12096
spec 30416 29970 30417
subst 30193 30235 30197 30413 30418
subst 30193 30197 29849 30233 30419
+ 29846 28678
+ 30191 29832
= 30422 30414
= 29832 1
* 29963 1
* 29966 5
= 30426 1
* 29962 1
+ 55 30428
* 29965 5
+ 280 30430
= 30431 1
+ 1 30428
+ 5 30430
= 30434 8
= 30430 1
* 29840 1
+ 30437 14352
* 29858 5
+ 30439 14383
= 30440 1
+ 29841 14352
+ 29859 14383
= 30443 29880
= 14384 11202
spec 66 248 2443
spec 30445 1 30446
refl 30442
law 30448
subst 30444 14352 16988 30447 30449
= 30440 18535
= 30439 1
* 142 16988
* 248 29860
= 30454 1
* 16136 248
* 29843 1
* 5 14352
= 30457 30458
spec 86 1 2443
spec 85 142 30460
spec 30459 248 30461
* 14344 248
* 14364 255
= 30464 11202
= 14352 16988
spec 66 142 2443
spec 30466 1 30467
refl 30463
law 30469
subst 30465 14344 16136 30468 30470
= 1 30464
* 14364 1
* 248 59
= 30473 30474
* 14383 1
* 255 59
= 30476 30477
all 30478
spec 86 142 2443
spec 30479 1 30480
spec 30475 248 30481
subst 30472 30463 30453 30482 30470
subst 30455 30463 30456 30471 30483
subst 30455 30456 29841 30462 30484
* 142 14352
* 248 14383
= 30487 14352
refl 30486
law 30489
subst 30488 14352 16988 30447 30490
* 29858 1
* 248 14384
= 30492 30493
spec 30479 248 30480
spec 30494 1 30495
subst 30452 30486 30453 30491 30496
subst 30452 30453 29841 30485 30497
refl 30438
law 30499
subst 30451 30437 29841 30498 30500
subst 30441 30442 29969 30450 30501
* 29965 1
+ 30492 14384
= 30503 30504
* 30116 1
* 29899 1
+ 30507 59
= 30506 30508
all 30509
spec 80 29840 2443
spec 30510 248 30511
spec 30505 1 30512
subst 30436 30438 29969 30502 30513
refl 30433
law 30515
subst 30435 30428 29969 30514 30516
+ 1 30430
= 30431 30518
spec 56 1 2443
refl 30429
law 30521
subst 30519 55 1 30520 30522
subst 30432 30433 29970 30517 30523
* 29966 1
+ 55 30503
= 30525 30526
spec 11197 29962 11198
spec 30527 1 30528
subst 30427 30429 29970 30524 30529
= 29832 64
subst 30531 28130 29963 30173 29835
subst 30424 30425 29970 30530 30532
refl 30421
law 30534
subst 30423 28678 29970 30533 30535
+ 1 29832
= 29838 30537
= 29829 1
= 29829 10539
= 29828 1
= 29828 70
refl 29825
law 30543
subst 30542 28130 29963 30173 30544
subst 30541 29996 29853 30039 30545
refl 29826
law 30547
subst 30540 29825 29853 30546 30548
subst 30539 29883 29846 29917 30549
+ 29826 28678
refl 30551
law 30552
subst 30538 29826 29846 30550 30553
subst 29839 30421 30188 30536 30554
subst 29839 30188 29849 30420 30555
subst 29839 29849 29819 30187 30556
subst 29831 28678 17 29837 30557
subst 29824 29826 255 29827 30558
mp 29820 29821 30559
intro 30560
mp 29817 2443 30561
intro 30562
gen 30563
mp 29812 2443 30564
intro 30565
dne 30566
mp 29809 2443 30567
intro 30568
gen 30569
mp 824 29804 30570
intro 30571
dne 30572
mp 838 29798 30573
intro 30574
intro 30575
intro 30576
gen 30577
gen 30578
gen 30579
gen 30580
gen 30581
mp 848 29791 30582
intro 30583
* 1019 2074
+ 127 30585
= 30586 1
* 1 16124
* 17 127
* 1 30589
* 127 127
* 17 30591
* 1 30592
+ 17 30589
+ 5 30594
+ 30593 30595
+ 30590 30596
+ 30588 30597
+ 64 30598
* 5 2074
+ 30600 127
* 30601 340
+ 30602 17
= 1 30603
= 30603 1
+ 30593 30594
+ 30590 30606
+ 30588 30607
+ 64 30608
+ 30609 5
* 5 17
* 5 16129
* 127 142
* 5 30613
* 142 142
* 127 30615
* 5 30616
+ 127 30613
+ 30617 30618
+ 30614 30619
+ 30612 30620
+ 30611 30621
+ 30622 17
= 30623 1
+ 30608 5
+ 64 30625
+ 30621 17
+ 30611 30627
+ 30611 1
= 30628 30629
= 30627 1
+ 30607 5
+ 30588 30632
+ 30620 17
+ 30612 30634
+ 30612 1
= 30635 30636
= 30634 1
+ 30606 5
+ 30590 30639
+ 30619 17
+ 30614 30641
+ 30614 1
= 30642 30643
= 30641 1
+ 30594 5
+ 30593 30646
+ 30618 17
+ 30617 30648
+ 30617 1
= 30649 30650
= 30648 1
+ 5 30589
+ 17 30653
+ 127 25
+ 17 128
= 30655 30656
all 30382
spec 34 17 2443
spec 30658 5 30659
spec 30657 30589 30660
+ 30589 5
+ 17 30662
+ 30613 17
+ 127 30664
= 30665 128
+ 30613 1
+ 1 30613
= 30667 30668
spec 15 30589 2443
spec 30669 5 30670
refl 30663
law 30672
subst 30666 30662 30653 30671 30673
+ 30618 1
+ 127 30667
= 30675 30676
= 18314 30380
all 30678
spec 23 17 2443
spec 30679 30589 30680
spec 30677 5 30681
subst 30652 30663 30654 30674 30682
subst 30652 30654 30595 30661 30683
refl 30647
law 30685
subst 30651 30646 30595 30684 30686
+ 30619 1
+ 30617 30675
= 30688 30689
* 248 248
* 142 30691
* 17 30692
+ 30693 5
+ 30694 1
+ 30693 8
= 30695 30696
all 30697
spec 23 30593 2443
spec 30698 30594 30699
spec 30690 5 30700
subst 30645 30647 30596 30687 30701
refl 30640
law 30703
subst 30644 30639 30596 30702 30704
+ 30620 1
+ 30614 30688
= 30706 30707
* 17 29840
+ 30709 5
+ 30710 1
+ 30709 8
= 30711 30712
all 30713
spec 23 30590 2443
spec 30714 30606 30715
spec 30708 5 30716
subst 30638 30640 30597 30705 30717
refl 30633
law 30719
subst 30637 30632 30597 30718 30720
+ 30621 1
+ 30612 30706
= 30722 30723
* 127 248
* 17 30725
+ 30726 5
+ 30727 1
+ 30726 8
= 30728 30729
all 30730
spec 23 30588 2443
spec 30731 30607 30732
spec 30724 5 30733
subst 30631 30633 30598 30721 30734
refl 30626
law 30736
subst 30630 30625 30598 30735 30737
+ 30622 1
+ 30611 30722
= 30739 30740
+ 30662 1
+ 30589 8
= 30742 30743
all 30744
spec 23 64 2443
spec 30745 30608 30746
spec 30741 5 30747
subst 30624 30626 30599 30738 30748
= 30603 42
= 30602 1
+ 30590 17
+ 64 30752
* 30753 10535
+ 30614 127
+ 30611 30755
* 30756 10002
= 30757 1
+ 64 30588
+ 30759 30607
+ 30611 30612
+ 30761 1
+ 30611 30636
= 30762 30763
spec 30745 30588 30746
spec 30764 30607 30765
* 64 10535
* 30752 10535
+ 30767 30768
* 30611 10002
* 30755 10002
+ 30770 30771
= 30772 1
+ 30759 30768
+ 30761 30771
= 30775 30762
= 30771 1
+ 30590 30593
+ 30778 30594
+ 30614 30617
+ 30780 1
+ 30614 30650
= 30781 30782
spec 30714 30593 30715
spec 30783 30594 30784
* 30590 10535
* 17 10535
+ 30786 30787
* 30614 10002
* 127 10002
+ 30789 30790
= 30791 1
+ 30778 30787
+ 30780 30790
= 30794 30781
= 30790 1
+ 14296 30589
* 127 51
+ 30798 30613
= 30799 30668
spec 53 17 2443
refl 30797
law 30802
subst 30800 14296 17 30801 30803
* 127 577
+ 30798 599
= 30805 30806
= 14357 14362
all 30808
spec 74 17 2443
spec 30809 51 30810
spec 30807 127 30811
subst 30796 30797 30594 30804 30812
refl 30793
law 30814
subst 30795 30787 30594 30813 30815
+ 1 30790
= 30791 30817
= 30789 1
* 30590 51
* 30590 127
+ 30820 30821
* 30614 51
* 30614 142
+ 30823 30824
= 30825 1
+ 30590 30821
+ 30614 30824
= 30828 30643
= 30824 1
* 30589 127
* 1 30831
* 30613 142
* 5 30833
= 30834 59
* 30613 1
* 127 14344
= 30836 30837
* 2083 1
* 142 59
= 30839 30840
all 30841
spec 86 17 2443
spec 30842 127 30843
spec 30838 127 30844
refl 30832
law 30846
subst 30835 30831 30592 30845 30847
* 30614 1
* 5 30836
= 30849 30850
spec 85 30589 30460
spec 30851 127 30852
subst 30830 30832 30593 30848 30853
refl 30827
law 30855
subst 30829 30821 30593 30854 30856
+ 1 30824
= 30825 30858
spec 53 30590 2443
refl 30822
law 30861
subst 30859 30820 30590 30860 30862
subst 30826 30827 30778 30857 30863
* 30614 577
+ 30823 30849
= 30865 30866
* 30709 8
* 30709 5
* 30709 1
+ 30869 30870
= 30868 30871
all 30872
spec 74 30590 2443
spec 30873 51 30874
spec 30867 127 30875
subst 30819 30822 30778 30864 30876
refl 30788
law 30878
subst 30818 30786 30778 30877 30879
subst 30792 30793 30779 30816 30880
* 30755 1
+ 30849 599
= 30882 30883
* 30710 1
+ 30870 59
= 30885 30886
all 30887
spec 80 30590 2443
spec 30888 17 30889
spec 30884 10535 30890
subst 30777 30788 30779 30881 30891
subst 30777 30779 30607 30785 30892
refl 30774
law 30894
subst 30776 30768 30607 30893 30895
+ 1 30771
= 30772 30897
= 30770 1
* 64 51
* 64 127
+ 30900 30901
* 30611 51
* 30611 142
+ 30903 30904
= 30905 1
+ 64 30901
+ 30611 30904
= 30908 30629
* 30611 1
* 5 70
= 30910 30911
spec 85 5 30460
spec 30912 127 30913
refl 30907
law 30915
subst 30909 30901 30588 30914 30916
+ 1 30904
= 30905 30918
spec 53 64 2443
refl 30902
law 30921
subst 30919 30900 64 30920 30922
subst 30906 30907 30759 30917 30923
* 30611 577
+ 30903 30910
= 30925 30926
* 30589 8
* 30589 5
* 30589 1
+ 30929 30930
= 30928 30931
all 30932
spec 74 64 2443
spec 30933 51 30934
spec 30927 127 30935
subst 30899 30902 30759 30924 30936
refl 30769
law 30938
subst 30898 30767 30759 30937 30939
subst 30773 30774 30760 30896 30940
* 30756 1
+ 30910 30882
= 30942 30943
* 30662 1
+ 30930 59
= 30945 30946
all 30947
spec 80 64 2443
spec 30948 30752 30949
spec 30944 10535 30950
subst 30758 30769 30760 30941 30951
subst 30758 30760 30609 30766 30952
* 30753 359
* 30756 340
= 30955 30942
refl 30954
law 30957
subst 30956 359 10535 10567 30958
* 1 340
= 30602 30960
= 30601 1
+ 64 30590
+ 30963 17
+ 30611 30614
+ 30965 1
+ 30611 30643
= 30966 30967
spec 30745 30590 30746
spec 30968 17 30969
= 30601 12686
= 30600 1
* 1 30653
* 5 25
+ 30611 59
= 30974 30975
spec 73 5 30057
spec 30976 30589 30977
= 30600 59
= 2074 1
= 2074 42
spec 16137 17 16138
refl 804
law 30983
subst 30981 708 30589 30982 30984
subst 30980 30662 30653 30671 30985
refl 807
law 30987
subst 30979 804 30653 30986 30988
subst 30972 30973 30963 30978 30989
refl 808
law 30991
subst 30971 807 30963 30990 30992
subst 30962 30964 30753 30970 30993
refl 809
law 30995
subst 30961 808 30753 30994 30996
subst 30751 30954 30754 30959 30997
subst 30751 30754 30609 30953 30998
refl 810
law 31000
subst 30750 809 30609 30999 31001
subst 30605 30610 30599 30749 31002
subst 30604 810 30599 31003 31001
+ 30593 30653
+ 30590 31005
+ 30588 31006
+ 64 31007
+ 17 31008
+ 17 30613
+ 30617 31010
+ 30614 31011
+ 30612 31012
+ 30611 31013
+ 127 31014
= 31015 1
+ 17 31007
+ 64 31017
+ 127 31013
+ 30611 31019
= 31020 30629
= 31019 1
+ 17 31006
+ 30588 31023
+ 127 31012
+ 30612 31025
= 31026 30636
= 31025 1
+ 17 31005
+ 30590 31029
+ 127 31011
+ 30614 31031
= 31032 30643
= 31031 1
+ 30593 30654
+ 127 31010
+ 30617 31036
= 31037 30650
refl 31035
law 31039
subst 31038 30654 30595 30661 31040
+ 127 30650
+ 30617 128
= 31042 31043
spec 30658 30593 30659
spec 31044 30653 31045
subst 31034 31035 30596 31041 31046
refl 31030
law 31048
subst 31033 31029 30596 31047 31049
+ 127 30643
+ 30614 128
= 31051 31052
spec 30658 30590 30659
spec 31053 31005 31054
subst 31028 31030 30597 31050 31055
refl 31024
law 31057
subst 31027 31023 30597 31056 31058
+ 127 30636
+ 30612 128
= 31060 31061
spec 30658 30588 30659
spec 31062 31006 31063
subst 31022 31024 30598 31059 31064
refl 31018
law 31066
subst 31021 31017 30598 31065 31067
+ 127 30629
+ 30611 128
= 31069 31070
spec 30658 64 30659
spec 31071 31007 31072
subst 31016 31018 30599 31068 31073
= 30586 128
= 30585 1
+ 1 16963
+ 51 31077
* 31078 30653
* 5 142
+ 5 31080
+ 51 31081
* 31082 31010
= 31083 1
+ 30588 30778
+ 64 31085
+ 30653 31086
+ 30612 30780
+ 30611 31088
+ 31010 31089
= 31090 1
+ 30593 30589
+ 30590 31092
+ 30588 31093
+ 64 31094
+ 5 31095
+ 30617 30613
+ 30614 31097
+ 30612 31098
+ 30611 31099
+ 17 31100
= 31101 1
+ 5 31094
+ 64 31103
+ 17 31099
+ 30611 31105
= 31106 30629
= 31105 1
+ 5 31093
+ 30588 31109
+ 17 31098
+ 30612 31111
= 31112 30636
= 31111 1
+ 5 31092
+ 30590 31115
+ 17 31097
+ 30614 31117
= 31118 30643
+ 17 30650
+ 30617 25
= 31120 31121
spec 11969 30593 11970
spec 31122 30589 31123
refl 31116
law 31125
subst 31119 31115 31005 31124 31126
+ 17 30643
+ 30614 25
= 31128 31129
spec 11969 30590 11970
spec 31130 31092 31131
subst 31114 31116 31006 31127 31132
refl 31110
law 31134
subst 31113 31109 31006 31133 31135
+ 17 30636
+ 30612 25
= 31137 31138
spec 11969 30588 11970
spec 31139 31093 31140
subst 31108 31110 31007 31136 31141
refl 31104
law 31143
subst 31107 31103 31007 31142 31144
+ 17 30629
+ 30611 25
= 31146 31147
spec 11969 64 11970
spec 31148 31094 31149
subst 31102 31104 31008 31145 31150
+ 30589 31086
+ 5 31152
+ 30613 31089
+ 17 31154
= 31155 25
= 31154 1
+ 30589 31085
+ 64 31158
+ 30613 31088
+ 30611 31160
= 31161 30629
= 31160 1
+ 30589 30778
+ 30588 31164
+ 30613 30780
+ 30612 31166
= 31167 30636
= 31166 1
+ 30589 30593
+ 30590 31170
+ 30613 30617
+ 30614 31172
= 31173 30643
spec 30669 30593 30670
refl 31171
law 31176
subst 31174 31170 31092 31175 31177
+ 30613 30643
+ 30614 30667
= 31179 31180
+ 29840 8
+ 29840 1
+ 5 31183
= 31182 31184
all 31185
spec 34 30589 2443
spec 31186 30590 31187
spec 31181 30593 31188
subst 31169 31171 31093 31178 31189
refl 31165
law 31191
subst 31168 31164 31093 31190 31192
+ 30613 30636
+ 30612 30667
= 31194 31195
spec 31186 30588 31187
spec 31196 30778 31197
subst 31163 31165 31094 31193 31198
refl 31159
law 31200
subst 31162 31158 31094 31199 31201
+ 30613 30629
+ 30611 30667
= 31203 31204
spec 31186 64 31187
spec 31205 31085 31206
subst 31157 31159 31095 31202 31207
refl 31153
law 31209
subst 31156 31152 31095 31208 31210
+ 31010 1
+ 17 30667
= 31212 31213
spec 12095 30589 12096
spec 31214 31086 31215
subst 31091 31153 31096 31211 31216
subst 31091 31096 31008 31151 31217
* 51 30653
* 31077 30653
+ 31219 31220
* 51 31010
* 31081 31010
+ 31222 31223
= 31224 1
+ 30653 31220
+ 31010 31223
= 31227 31212
= 31223 1
+ 30588 30593
+ 30963 31230
+ 30612 30617
+ 30965 31232
= 31233 1
+ 30590 31230
+ 64 31235
+ 30614 31232
+ 30611 31237
= 31238 30629
+ 30614 30636
+ 30612 30643
= 31240 31241
+ 30709 1
+ 5 31243
= 30712 31244
all 31245
spec 34 30590 2443
spec 31246 30588 31247
spec 31242 30593 31248
refl 31236
law 31250
subst 31239 31235 31085 31249 31251
spec 30968 31230 30969
subst 31234 31236 31086 31252 31253
* 16963 30653
+ 30973 31255
* 5 31010
* 31080 31010
+ 31257 31258
= 31259 1
+ 30963 31255
+ 30965 31258
= 31262 30966
= 31258 1
* 16963 5
* 16963 30589
+ 31265 31266
* 31080 17
* 31080 30613
+ 31268 31269
= 31270 1
+ 30588 31266
+ 30612 31269
= 31273 30636
= 31269 1
* 127 30589
* 1 31276
* 142 30613
* 5 31278
= 31279 59
= 31278 1
* 708 127
* 2073 142
= 31283 16136
refl 31282
law 31285
subst 31284 708 30589 30982 31286
= 1 31283
* 2073 1
* 142 599
= 31289 31290
all 30475
spec 86 127 2443
spec 31292 17 31293
spec 31291 127 31294
subst 31288 31282 31276 31295 31286
subst 31281 31282 30831 31287 31296
subst 31281 30831 30592 30845 31297
refl 31277
law 31299
subst 31280 31276 30592 31298 31300
* 31080 1
* 5 14344
= 31302 31303
spec 85 127 30460
spec 31304 30589 31305
subst 31275 31277 30593 31301 31306
refl 31272
law 31308
subst 31274 31266 30593 31307 31309
+ 1 31269
= 31270 31311
= 31268 1
* 1 163
* 5 161
= 31315 59
refl 31314
law 31317
subst 31316 163 16124 16139 31318
spec 31304 5 31305
subst 31313 31314 30588 31319 31320
refl 31267
law 31322
subst 31312 31265 30588 31321 31323
subst 31271 31272 31230 31310 31324
* 31080 25
+ 31268 31302
= 31326 31327
* 17 248
* 31329 8
* 31329 5
* 31329 1
+ 31331 31332
= 31330 31333
all 31334
spec 74 16963 2443
spec 31335 5 31336
spec 31328 30589 31337
subst 31264 31267 31230 31325 31338
refl 31261
law 31340
subst 31263 31255 31230 31339 31341
+ 1 31258
= 31259 31343
refl 31256
law 31345
subst 31344 30973 30963 30978 31346
subst 31260 31261 31231 31342 31347
* 31081 1
+ 59 31302
= 31349 31350
spec 79 16963 30083
spec 31351 30653 31352
subst 31229 31256 31231 31348 31353
subst 31229 31231 31086 31254 31354
refl 31226
law 31356
subst 31228 31220 31086 31355 31357
+ 1 31223
= 31224 31359
= 31222 1
* 51 30589
+ 280 31362
* 51 30613
+ 11086 31364
= 31365 1
+ 5 31362
+ 17 31364
= 31368 25
spec 56 30589 2443
refl 31367
law 31371
subst 31369 31362 30589 31370 31372
+ 1 31364
= 31365 31374
refl 31363
law 31376
subst 31375 280 5 12002 31377
subst 31366 31367 30653 31373 31378
* 51 25
+ 11086 55
= 31380 31381
spec 12019 5 12020
spec 31382 30589 31383
subst 31361 31363 30653 31379 31384
refl 31221
law 31386
subst 31360 31219 30653 31385 31387
subst 31225 31226 31087 31358 31388
* 31082 1
+ 55 31349
= 31390 31391
spec 11197 31077 11198
spec 31392 30653 31393
subst 31084 31221 31087 31389 31394
subst 31084 31087 31008 31218 31395
* 31078 804
* 31082 2074
= 31398 31390
refl 31397
law 31400
subst 31399 804 30653 30986 31401
* 1 2074
= 30585 31403
= 1019 1
+ 31077 51
+ 31081 51
= 31407 1
+ 51 16963
+ 1 31409
+ 5 577
= 31411 11979
spec 34 1 2443
spec 33 51 31413
spec 31412 16963 31414
+ 16963 51
+ 1 31416
+ 31080 51
+ 5 31418
= 31419 8
+ 31080 1
+ 1 31080
= 31421 31422
spec 15 16963 2443
spec 31423 51 31424
refl 31417
law 31426
subst 31420 31416 31409 31425 31427
+ 31081 1
+ 5 31421
= 31429 31430
spec 22 16963 29956
spec 31431 51 31432
subst 31408 31417 31410 31428 31433
subst 31408 31410 31078 31415 31434
s 31077
= 1 31407
+ 31077 0
s 31438
+ 31081 0
s 31440
= 31441 208
add0 31077
law 31443
refl 31439
law 31445
subst 31442 31438 31077 31444 31446
addS 31077 0
law 31448
subst 31408 31439 31436 31447 31449
refl 31406
law 31451
subst 31437 31406 31436 31450 31452
= 1019 208
= 922 1
* 10535 1
* 10002 5
= 31457 1
+ 55 599
+ 280 2083
= 31460 1
+ 1 599
+ 5 2083
= 31463 8
spec 16137 1 16138
refl 31462
law 31466
subst 31464 599 16963 31465 31467
+ 1 2083
= 31460 31469
refl 31459
law 31471
subst 31470 55 1 30520 31472
subst 31461 31462 31077 31468 31473
spec 16296 1 16297
subst 31458 31459 31077 31474 31475
= 922 64
refl 648
law 31478
subst 31477 359 10535 10567 31479
subst 31455 31456 31077 31476 31480
refl 803
law 31482
subst 31454 648 31077 31481 31483
subst 31405 31436 31406 31453 31484
subst 31405 31406 31078 31435 31485
refl 805
law 31487
subst 31404 803 31078 31486 31488
subst 31076 31397 31079 31402 31489
subst 31076 31079 31008 31396 31490
refl 806
law 31492
subst 31075 805 31008 31491 31493
subst 30587 31009 30599 31074 31494
subst 30587 30599 810 31004 31495
gen 31496
gen 31497
gen 31498
gen 31499
mp 815 30584 31500
intro 31501
imp 782 29398
all 31503
imp 31504 89
all 31505
imp 31506 89
imp 219 31507
all 31508
spec 31508 1 2443
spec 107 1 2443
mp 107 31510 31511
intro 31512
imp 647 29398
all 31514
imp 31515 89
all 31516
imp 31517 89
imp 738 31518
imp 31508 31519
all 31520
imp 12458 793
all 31522
imp 31523 89
all 31524
imp 31525 89
imp 112 31526
ind 31508
s 16819
* 31529 1
* 663 0
s 31531
= 31530 31532
imp 31533 89
all 31534
imp 31535 89
imp 12458 31536
all 31537
spec 31524 0 2443
mp 31538 31539 12477
intro 31540
intro 31541
mp 31527 31528 31542
mp 219 2443 12490
* 28157 17
s 31545
= 29408 31546
imp 31547 89
all 31548
imp 31549 89
imp 10463 31550
all 31551
imp 31552 89
all 31553
imp 31554 89
* 743 5
= 31556 29592
imp 31557 89
all 31558
imp 31559 89
imp 31560 89
all 31561
* 872 5
= 31563 29603
imp 31564 89
all 31565
imp 31566 89
imp 31567 89
all 31568
imp 31569 89
imp 1976 31570
imp 10594 31571
imp 28155 31572
imp 1823 31573
imp 16810 8588
imp 590 31575
all 31576
* 1038 5
s 29628
= 31578 31579
imp 31580 89
all 31581
imp 31582 89
imp 31583 89
all 31584
imp 31585 89
imp 738 31586
imp 28278 31587
imp 31577 31588
imp 1819 31589
all 31590
= 59 342
imp 31592 89
all 31593
imp 31594 89
imp 723 31595
imp 590 31596
all 31597
* 1070 5
* 21893 1
s 31600
= 31599 31601
imp 31602 89
all 31603
imp 31604 89
imp 31605 89
all 31606
imp 31607 89
imp 738 31608
imp 734 31609
imp 31598 31610
imp 4006 31611
all 31612
all 31613
spec 759 127 2443
spec 31614 17 31615
spec 31591 17 31616
spec 31574 5 31617
mp 719 31618 2443
mp 730 31619 2443
mp 12749 31620 12768
mp 1091 31621 2443
* 29731 17
s 31623
= 29759 31624
imp 31625 89
all 31626
imp 31627 89
imp 17306 31628
all 31629
imp 31630 89
all 31631
imp 31632 89
= 7 302
imp 31634 89
all 31635
imp 31636 89
* 28431 1
* 344 17
s 31639
= 31638 31640
imp 31641 89
all 31642
imp 31643 89
imp 31637 31644
all 31645
imp 31646 89
all 31647
imp 31648 89
* 142 31624
+ 31650 17
* 29731 31651
s 31652
= 29759 31653
imp 31654 89
all 31655
imp 31656 89
imp 17306 31657
all 31658
* 17 29592
+ 31660 1
spec 31647 31661 2443
* 1070 1
= 31663 5
imp 31664 89
all 31665
imp 31666 89
s 29832
* 29457 31668
* 127 31668
+ 31670 5
* 28157 31671
s 31672
= 1 31653
* 29731 1
s 31675
* 142 31676
+ 31677 1
* 29731 31678
s 31679
* 29733 31676
= 31680 31681
* 344 1
s 31683
* 5 31684
+ 31685 1
* 344 31686
s 31687
* 344 5
s 31689
* 31690 31684
= 31688 31691
all 31692
spec 770 28157 2443
spec 31693 127 31694
spec 31682 5 31695
refl 31673
law 31697
subst 31674 31673 31669 31696 31698
* 29733 31624
= 29759 31700
imp 31701 89
all 31702
imp 31703 89
* 344 248
s 31705
= 31663 31706
imp 31707 89
all 31708
imp 31709 89
* 31706 5
= 31663 31711
imp 31712 89
all 31713
imp 31714 89
imp 31710 31715
= 29684 17
imp 31717 89
all 31718
imp 31719 89
= 29684 69
imp 31721 89
all 31722
imp 31723 89
imp 31720 31724
all 31725
* 208 255
s 31727
spec 610 31728 2443
spec 31726 29457 31729
spec 31716 31668 31730
= 31638 31706
imp 31732 89
all 31733
imp 31734 89
imp 16395 31735
spec 31736 1 2443
spec 224 142 13426
spec 612 142 17014
mp 17306 31739 2443
mp 27599 31738 31740
mp 13196 31741 2443
mp 2082 31737 31742
mp 29763 31731 31743
mp 31704 2443 31744
intro 31745
* 344 127
s 31747
* 31706 31748
= 31638 31749
imp 31750 89
all 31751
imp 31752 89
subst 2042 1 142 2443 10132
* 302 342
s 31755
* 31756 1
= 31757 5
imp 31758 89
all 31759
imp 31760 89
* 31668 29457
= 1 31700
* 29733 1
* 1 29733
= 31764 31765
spec 66 29457 2443
spec 31766 31668 31767
refl 31669
law 31769
subst 31763 31669 31762 31768 31770
* 27458 1
= 31772 31624
imp 31773 89
all 31774
imp 31775 89
= 31757 31748
imp 31777 89
all 31778
imp 31779 89
* 31748 5
= 31757 31781
imp 31782 89
all 31783
imp 31784 89
imp 31780 31785
* 296 349
s 31787
* 31788 1
= 31789 17
imp 31790 89
all 31791
imp 31792 89
= 31789 69
imp 31794 89
all 31795
imp 31796 89
imp 31793 31797
all 31798
spec 610 27429 2443
spec 31799 31668 31800
spec 31786 29457 31801
* 27429 17
= 31803 31668
spec 31774 17 2443
mp 31804 31805 2443
intro 31806
mp 31776 31802 31807
subst 31761 31762 31669 31771 31808
subst 31753 142 1 31754 31809
mp 31704 2443 31810
intro 31811
mp 13196 31746 31812
intro 31813
dne 31814
subst 31667 31669 31673 31699 31815
intro 31816
gen 31817
mp 31659 31662 31818
intro 31819
mp 31649 2443 31820
intro 31821
gen 31822
mp 31559 2443 31823
intro 31824
dne 31825
mp 31633 2443 31826
intro 31827
gen 31828
mp 31562 31622 31829
intro 31830
dne 31831
mp 31555 2443 31832
intro 31833
gen 31834
mp 31506 31544 31835
intro 31836
dne 31837
intro 31838
intro 31839
gen 31840
mp 31521 31543 31841
mp 31509 31513 31842
intro 31843
intro 31844
gen 31845
gen 31846
mp 802 31502 31847
intro 31848
* 17 16090
+ 31850 5
* 127 31851
s 31852
= 31853 1
* 17 17
* 5 31855
* 1 31856
+ 12151 30611
+ 31857 31858
+ 51 31859
s 708
* 31861 16090
= 1 31862
= 31862 1
+ 51 30611
+ 51 12151
* 31865 31866
+ 51 30589
* 31868 16125
= 31869 1
+ 31857 30611
+ 31866 31871
* 5 30592
+ 31873 30589
+ 16125 31874
= 31875 1
+ 12151 31871
+ 51 31877
+ 16124 31874
+ 51 31879
= 31880 577
+ 31873 1
+ 16124 31882
+ 16124 1
+ 31873 31884
= 31883 31885
+ 16129 8
+ 5 16130
= 31887 31888
all 31889
spec 34 12151 2443
spec 31890 31857 31891
spec 31886 30611 31892
refl 31878
law 31894
subst 31881 31877 31859 31893 31895
+ 16125 1
+ 51 31884
= 31897 31898
spec 11981 12151 11982
spec 31899 31871 31900
subst 31876 31878 31860 31896 31901
* 51 31866
* 30611 31866
+ 31903 31904
* 51 16125
* 30589 16125
+ 31906 31907
= 31908 1
+ 31866 31904
+ 16125 31907
= 31911 31897
= 31907 1
+ 30611 31857
+ 30589 1
+ 1 30589
= 31915 31916
spec 15 30611 2443
spec 31917 31857 31918
* 30611 12151
+ 30903 31920
* 30589 51
* 30589 16124
+ 31922 31923
= 31924 1
+ 30611 31920
+ 30589 31923
= 31927 31915
= 31923 1
* 1 31855
* 5 31930
* 5 30591
* 17 31932
= 31933 1
* 64 31855
spec 30912 31855 30913
* 59 31855
* 69 30591
* 1 30591
= 31938 31939
= 70 12151
spec 66 5 2443
spec 31941 1 31942
refl 31937
law 31944
subst 31940 59 64 31943 31945
= 1 31938
* 163 1
* 127 59
= 31948 31949
all 31950
spec 86 5 2443
spec 31951 1 31952
spec 84 31855 31953
subst 31947 31937 31931 31954 31945
subst 31934 31937 31935 31946 31955
subst 31934 31935 31857 31936 31956
* 17 12151
* 5 31958
* 127 16124
* 17 31960
= 31961 70
= 31960 1
* 12151 17
* 16124 1
* 5 599
= 31965 31966
spec 85 17 30460
spec 31967 17 31968
* 70 17
* 163 127
= 31971 16963
= 599 16963
spec 66 17 2443
spec 31973 1 31974
refl 31970
law 31976
subst 31972 70 12151 31975 31977
= 1 31971
spec 30842 1 30843
spec 31950 17 31980
subst 31979 31970 31958 31981 31977
subst 31963 31970 31964 31978 31982
subst 31963 31964 31930 31969 31983
refl 31959
law 31985
subst 31962 31958 31930 31984 31986
* 17 599
= 30930 31988
spec 31951 17 31952
spec 31989 12151 31990
subst 31929 31959 31931 31987 31991
subst 31929 31931 31857 31957 31992
refl 31926
law 31994
subst 31928 31920 31857 31993 31995
+ 1 31923
= 31924 31997
spec 53 30611 2443
refl 31921
law 32000
subst 31998 30903 30611 31999 32001
subst 31925 31926 31914 31996 32002
* 30589 577
+ 31922 30930
= 32004 32005
* 30613 8
* 30613 5
+ 32008 30836
= 32007 32009
all 32010
spec 74 30611 2443
spec 32011 51 32012
spec 32006 12151 32013
subst 31913 31921 31914 32003 32014
subst 31913 31914 31871 31919 32015
refl 31910
law 32017
subst 31912 31904 31871 32016 32018
+ 1 31907
= 31908 32020
= 31906 1
* 51 12151
+ 11995 32023
* 51 16124
+ 11995 32025
= 32026 1
+ 51 32023
+ 51 32025
= 32029 577
spec 56 12151 2443
refl 32028
law 32032
subst 32030 32023 12151 32031 32033
+ 1 32025
= 32026 32035
refl 32024
law 32037
subst 32036 11995 51 12008 32038
subst 32027 32028 31866 32034 32039
spec 12015 12151 12021
subst 32022 32024 31866 32040 32041
refl 31905
law 32043
subst 32021 31903 31866 32042 32044
subst 31909 31910 31872 32019 32045
* 31868 1
+ 55 30930
= 32047 32048
spec 11197 30611 11198
spec 32049 31866 32050
subst 31870 31905 31872 32046 32051
subst 31870 31872 31860 31902 32052
* 31865 761
* 31868 16090
= 32055 32047
= 16090 1
+ 12151 51
+ 1 16124
= 31884 32059
spec 15 12151 2443
spec 32060 51 32061
s 12151
= 1 16128
= 16128 1
+ 12151 0
s 32066
= 16150 208
add0 12151
law 32069
refl 32067
law 32071
subst 32068 32066 12151 32070 32072
addS 12151 0
law 32074
subst 32065 32067 32063 32073 32075
refl 32058
law 32077
subst 32064 32058 32063 32076 32078
= 16090 208
refl 761
law 32081
subst 32080 70 12151 31975 32082
subst 32057 32063 32058 32079 32083
subst 32057 32058 31866 32062 32084
refl 32054
law 32086
subst 32056 761 31866 32085 32087
* 1 16090
= 31862 32089
= 31861 1
+ 30611 51
spec 31917 51 31918
s 30611
+ 30589 51
= 1 32095
= 32095 1
+ 30611 0
s 32098
+ 30589 0
s 32100
= 32101 208
add0 30611
law 32103
refl 32099
law 32105
subst 32102 32098 30611 32104 32106
addS 30611 0
law 32108
subst 32097 32099 32094 32107 32109
refl 32092
law 32111
subst 32096 32092 32094 32110 32112
= 31861 208
spec 31973 5 31974
refl 766
law 32116
subst 32114 69 30611 32115 32117
subst 32091 32094 32092 32113 32118
subst 32091 32092 31865 32093 32119
refl 767
law 32121
subst 32090 766 31865 32120 32122
subst 31864 32054 31867 32088 32123
subst 31864 31867 31860 32053 32124
subst 31863 767 31860 32125 32122
+ 31859 51
+ 16124 30589
+ 31873 32128
+ 32129 51
= 32130 1
+ 51 31858
+ 31857 32132
+ 31873 577
+ 51 31882
= 32134 32135
* 17 30616
+ 32137 8
+ 32137 1
+ 5 32139
= 32138 32140
all 32141
spec 34 31857 2443
spec 32142 51 32143
spec 32136 31858 32144
+ 31858 51
+ 31857 32146
+ 32128 51
+ 31873 32148
= 32149 31882
= 32148 1
+ 12151 31865
+ 16124 577
= 32153 31898
spec 31890 51 31891
spec 32154 30611 32155
+ 12151 32092
+ 16124 32095
= 32158 31884
refl 32157
law 32160
subst 32159 32092 31865 32093 32161
+ 32128 1
+ 16124 31915
= 32163 32164
+ 16129 5
+ 32166 1
= 32167 31887
all 32168
spec 23 12151 2443
spec 32169 30611 32170
spec 32165 51 32171
subst 32151 32157 32152 32162 32172
subst 32151 32152 32132 32156 32173
refl 32147
law 32175
subst 32150 32146 32132 32174 32176
+ 32129 1
+ 31873 32163
= 32178 32179
+ 32137 5
+ 32181 1
= 32182 32138
all 32183
spec 23 31857 2443
spec 32184 31858 32185
spec 32180 51 32186
subst 32131 32147 32133 32177 32187
subst 32131 32133 31860 32145 32188
s 31859
= 1 32130
+ 31859 0
s 32192
+ 32129 0
s 32194
= 32195 208
add0 31859
law 32197
refl 32193
law 32199
subst 32196 32192 31859 32198 32200
addS 31859 0
law 32202
subst 32131 32193 32190 32201 32203
refl 32127
law 32205
subst 32191 32127 32190 32204 32206
= 31853 208
= 31852 1
* 1 30611
+ 32210 5
+ 1 32211
* 17 32212
* 5 30589
+ 32214 17
+ 5 32215
* 127 32216
= 32217 1
* 17 32211
+ 70 32219
* 127 32215
+ 163 32221
= 32222 1
+ 12151 32219
+ 16124 32221
= 32225 31884
= 32221 1
* 17 32210
+ 32228 69
* 127 32214
+ 32230 708
= 32231 1
+ 31857 69
+ 31873 708
= 32234 31882
refl 32233
law 32236
subst 32235 69 30611 32115 32237
+ 1 708
= 32231 32239
= 32230 1
* 17 30611
* 1 32242
* 5 31276
= 32244 59
= 31276 1
* 30611 17
spec 31989 17 31990
* 69 17
= 31282 16963
refl 32249
law 32251
subst 32250 69 30611 32115 32252
= 1 31282
* 708 1
* 127 70
= 32255 32256
spec 30842 5 30843
spec 32257 17 32258
subst 32254 32249 32242 32259 32252
subst 32246 32249 32247 32253 32260
subst 32246 32247 31856 32248 32261
refl 32243
law 32263
subst 32245 32242 31856 32262 32264
* 12151 30611
spec 31967 30611 31968
* 70 30611
* 163 30589
= 32269 30590
refl 32268
law 32271
subst 32270 70 12151 31975 32272
= 1 32269
spec 31950 30611 31980
subst 32274 32268 32228 32275 32272
subst 32241 32268 32266 32273 32276
subst 32241 32266 32243 32267 32277
subst 32241 32243 31857 32265 32278
refl 32229
law 32280
subst 32240 32228 31857 32279 32281
subst 32232 32233 31871 32238 32282
+ 32214 1
* 127 32284
+ 32230 599
= 32285 32286
spec 30809 32210 30810
spec 32287 5 32288
subst 32227 32229 31871 32283 32289
refl 32224
law 32291
subst 32226 32219 31871 32290 32292
+ 1 32221
= 32222 32294
refl 32220
law 32296
subst 32295 70 12151 31975 32297
subst 32223 32224 31877 32293 32298
spec 30809 1 30810
spec 30020 32211 32300
subst 32218 32220 31877 32299 32301
subst 32218 31877 31859 31893 32302
= 31852 599
= 31851 1
+ 32211 1
+ 32215 5
= 32307 1
+ 32210 13
+ 32214 8
+ 5 32284
= 32310 32311
* 17 30613
+ 32313 8
+ 32313 1
+ 5 32315
= 32314 32316
all 32317
spec 34 32210 2443
spec 32318 1 32319
spec 32312 5 32320
+ 32210 8
+ 32214 18
= 32323 32284
refl 32322
law 32325
subst 32324 8 13 12632 32326
+ 32215 1
+ 32214 25
= 32328 32329
+ 32313 5
+ 32331 1
= 32332 32314
all 32333
spec 23 32210 2443
spec 32334 5 32335
spec 32330 1 32336
subst 32308 32322 32309 32327 32337
subst 32308 32309 32212 32321 32338
= 31851 13
= 31850 1
* 5 31866
* 17 16125
= 32343 1
+ 5 32210
spec 12040 32210 12041
* 5 12151
+ 14293 32347
* 17 16124
+ 14296 32349
= 32350 1
+ 5 32347
+ 17 32349
= 32353 25
= 32349 1
* 64 17
spec 30912 17 30913
* 59 17
* 69 127
= 32359 16963
refl 32358
law 32361
subst 32360 59 64 31943 32362
= 1 32359
spec 84 17 31953
subst 32364 32358 32347 32365 32362
subst 32355 32358 32356 32363 32366
subst 32355 32356 32210 32357 32367
refl 32352
law 32369
subst 32354 32347 32210 32368 32370
+ 1 32349
= 32350 32372
refl 32348
law 32374
subst 32373 14293 5 14298 32375
subst 32351 32352 32345 32371 32376
spec 30036 12151 30037
subst 32344 32348 32345 32377 32378
subst 32344 32345 32211 32346 32379
= 31850 70
refl 762
law 32382
subst 32381 761 31866 32085 32383
subst 32341 32342 32211 32380 32384
refl 763
law 32386
subst 32340 762 32211 32385 32387
subst 32305 32306 32212 32339 32388
refl 764
law 32390
subst 32304 763 32212 32389 32391
subst 32209 32213 31859 32303 32392
refl 765
law 32394
subst 32208 764 31859 32393 32395
subst 31854 32190 32127 32207 32396
subst 31854 32127 31860 32189 32397
subst 31854 31860 767 32126 32398
gen 32399
gen 32400
gen 32401
mp 771 31849 32402
intro 32403
* 22004 5
* 27429 1
s 32406
= 32405 32407
imp 32408 89
all 32409
imp 32410 89
imp 32411 89
all 32412
imp 32413 89
= 58 248
imp 32415 89
all 32416
spec 28154 208 2443
spec 581 1 2443
mp 581 32418 32419
= 128 142
imp 32421 89
all 32422
imp 32423 89
imp 989 201
imp 13522 32425
spec 10472 17 10473
spec 32426 127 32427
+ 208 5
= 32429 17
spec 780 5 2443
+ 6 17
= 32432 1
+ 51 13
+ 183 5
= 1 32435
= 32435 1
+ 11952 5
= 32438 1
+ 51 18
= 32440 577
refl 11979
law 32442
subst 32441 8 13 12632 32443
spec 11977 1 11983
subst 32439 11979 32434 32444 32445
= 32435 13
refl 7
law 32448
subst 32447 6 11193 12062 32449
subst 32437 11978 32434 32446 32450
subst 32436 7 32434 32451 32449
+ 577 5
spec 11981 1 11982
spec 11980 5 32454
= 32432 42
spec 15 1 2443
spec 14 51 32457
= 1 12039
= 12039 1
s 15896
= 12047 208
add0 1
law 32463
refl 32461
law 32465
subst 32462 15896 1 32464 32466
addS 1 0
law 32468
subst 32460 32461 208 32467 32469
refl 11169
law 32471
subst 32459 11169 208 32470 32472
subst 10477 11169 577 32458 32473
refl 32429
law 32475
subst 32456 208 577 32474 32476
subst 32433 32453 32434 32455 32477
subst 32433 32434 7 32452 32478
subst 32433 7 17 2443 32479
mp 32430 32431 32480
intro 32481
mp 782 32428 32482
mp 32424 32483 2443
mp 1976 32420 32484
* 28303 5
s 31772
= 32486 32487
imp 32488 89
all 32489
imp 32490 89
imp 32491 89
all 32492
imp 32493 89
* 22004 1
* 22003 22003
* 22003 32496
s 32497
= 32495 32498
imp 32499 89
all 32500
= 577 22003
imp 32502 89
all 32503
imp 32504 89
spec 706 739 2443
= 577 922
imp 32507 89
all 32508
imp 32509 89
imp 590 32510
imp 16758 32511
spec 597 183 2443
spec 32512 248 32513
mp 16754 32514 29571
mp 1819 32515 2443
mp 32505 32506 32516
* 321 342
s 32518
* 32519 5
s 31757
= 32520 32521
imp 32522 89
all 32523
imp 32524 89
imp 32525 89
all 32526
imp 32527 89
* 340 28302
* 16046 32529
+ 32530 5
* 28303 32531
= 32532 32487
imp 32533 89
all 32534
imp 32535 89
* 359 22003
* 16089 32537
+ 32538 1
spec 32526 32539 2443
* 22004 32539
* 27429 32538
s 32542
= 32541 32543
spec 32534 32538 2443
= 32532 1
* 22004 32538
+ 32547 32495
* 28303 32530
+ 32549 32486
= 32550 1
+ 32547 32498
* 28302 28302
* 28302 32553
s 32554
+ 32549 32555
= 32556 1
* 871 32538
s 32558
+ 32547 32559
* 27342 32530
s 32561
+ 32549 32562
= 32563 1
+ 22004 871
* 32565 32538
s 32566
+ 28303 27342
* 32568 32530
s 32569
* 1 32530
s 32571
= 32570 32572
= 1 27458
= 27458 1
+ 359 183
* 32576 255
s 32577
+ 340 359
* 32579 295
s 32580
= 32581 1
+ 22003 871
s 32583
= 1 32568
+ 28303 1
+ 28302 1
s 32587
= 32586 32588
spec 11 22003 2443
spec 32589 871 32590
refl 32565
law 32592
subst 32585 32565 32584 32591 32593
= 32581 208
* 32579 1
+ 925 648
= 32596 32597
+ 321 5
* 32599 1
+ 28851 59
= 32600 32601
all 32602
spec 80 359 2443
spec 32603 183 32604
spec 32598 255 32605
refl 32578
law 32607
subst 32595 32577 32583 32606 32608
subst 32582 32584 32565 32594 32609
s 11537
= 27458 32611
+ 359 17
s 32613
= 1 32579
addS 359 17
law 32616
refl 32576
law 32618
subst 32615 32576 32614 32617 32619
= 321 208
+ 340 127
= 1 32622
refl 32613
law 32624
subst 32623 32613 142 2443 32625
refl 340
law 32627
subst 32621 142 32613 32626 32628
subst 9998 32614 32576 32620 32629
refl 27429
law 32631
subst 32612 340 32576 32630 32632
subst 32575 32578 32565 32610 32633
subst 32574 27429 32565 32634 32632
refl 32567
law 32636
subst 32573 32565 27429 32635 32637
+ 32547 32558
s 32639
+ 32549 32561
s 32641
= 32642 208
= 1 32569
* 32568 1
* 28303 1
* 27342 1
+ 32646 32647
= 32645 32648
+ 32519 5
* 32650 1
* 32519 1
+ 32652 59
= 32651 32653
all 32654
spec 80 22004 2443
spec 32655 871 32656
spec 32649 32538 32657
refl 32566
law 32659
subst 32644 32566 32639 32658 32660
refl 32640
law 32662
subst 32643 32639 32566 32661 32663
addS 32547 32558
law 32665
subst 32564 32640 32567 32664 32666
subst 32564 32567 32543 32638 32667
+ 32549 208
= 32556 32669
= 1 32561
= 32561 1
* 183 16089
* 255 32537
* 32673 32674
* 295 32529
* 1 32676
= 32677 32554
* 359 16046
= 1 32679
= 32679 1
* 359 16831
* 359 17
* 340 32683
= 32684 925
refl 32682
law 32686
subst 32685 16831 255 2443 32687
+ 32214 16124
+ 30611 32689
+ 5 32690
= 1 32684
= 32684 1
+ 5 30611
* 10535 32694
* 10002 30594
= 32696 1
+ 32694 32689
+ 30594 1
+ 17 31915
= 32699 32700
spec 12095 30611 12096
spec 32701 32689 32702
* 51 32694
* 127 32694
+ 32704 32705
* 51 30594
* 142 30594
+ 32707 32708
= 32709 1
+ 32694 32705
+ 30594 32708
= 32712 32699
= 32708 1
+ 16124 32214
spec 16132 32214 16133
* 127 30611
+ 163 32717
* 142 30589
+ 161 32719
= 32720 1
+ 16124 32717
+ 16129 32719
= 32723 16130
= 32719 1
* 5 708
* 17 2073
= 32727 70
refl 32726
law 32729
subst 32728 708 30589 30982 32730
* 16124 17
* 16129 1
* 17 14344
= 32733 32734
spec 31951 127 31952
spec 32735 17 32736
* 163 17
* 161 127
= 32739 16963
refl 32738
law 32741
subst 32740 163 16124 16139 32742
= 1 32739
* 161 1
* 142 70
= 32745 32746
spec 31292 5 31293
spec 32747 17 32748
subst 32744 32738 32717 32749 32742
subst 32725 32738 32732 32743 32750
subst 32725 32732 32726 32737 32751
subst 32725 32726 32214 32731 32752
refl 32722
law 32754
subst 32724 32717 32214 32753 32755
+ 1 32719
= 32720 32757
refl 32718
law 32759
subst 32758 163 16124 16139 32760
subst 32721 32722 32715 32756 32761
* 142 25
+ 161 14344
= 32763 32764
* 248 8
+ 14364 14352
= 32766 32767
all 32768
spec 74 127 2443
spec 32769 5 32770
spec 32765 30611 32771
subst 32714 32718 32715 32762 32772
subst 32714 32715 32689 32716 32773
refl 32711
law 32775
subst 32713 32705 32689 32774 32776
+ 1 32708
= 32709 32778
= 32707 1
* 51 30611
+ 280 32781
+ 11086 31362
= 32783 1
+ 5 32781
+ 17 31362
= 32786 25
spec 56 30611 2443
refl 32785
law 32789
subst 32787 32781 30611 32788 32790
+ 1 31362
= 32783 32792
refl 32782
law 32794
subst 32793 280 5 12002 32795
subst 32784 32785 32694 32791 32796
spec 31382 30611 31383
subst 32780 32782 32694 32797 32798
refl 32706
law 32800
subst 32779 32704 32694 32799 32801
subst 32710 32711 32698 32777 32802
spec 16296 32694 16297
subst 32697 32706 32698 32803 32804
subst 32697 32698 32691 32703 32805
* 10535 16831
* 10002 32683
= 32808 16294
= 32683 1
* 11952 5
* 10535 17
= 32812 1
+ 280 69
+ 11086 708
= 32815 1
+ 5 69
+ 17 708
= 32818 25
refl 32817
law 32820
subst 32819 69 30611 32115 32821
= 32815 32239
refl 32814
law 32824
subst 32823 280 5 12002 32825
subst 32816 32817 32694 32822 32826
= 31456 31459
spec 11197 17 11198
spec 32828 5 32829
subst 32813 32814 32694 32827 32830
= 32683 12151
refl 16831
law 32833
subst 32832 183 11952 12712 32834
subst 32810 32811 32694 32831 32835
refl 32807
law 32837
subst 32809 16831 32694 32836 32838
* 1 32683
= 32684 32840
subst 32841 359 10535 10567 32687
subst 32693 32807 32695 32839 32842
subst 32693 32695 32691 32806 32843
subst 32692 32682 32691 32844 32687
* 11952 16273
+ 17 16129
* 10535 32847
= 32848 1
+ 30611 32214
+ 16273 32850
+ 30589 32313
+ 32847 32852
= 32853 1
+ 16124 32850
+ 5 32855
+ 16129 32852
+ 17 32857
= 32858 25
= 32857 1
+ 30611 32715
+ 16129 32313
+ 30589 32862
= 32863 31915
refl 32861
law 32865
subst 32864 32715 32689 32716 32866
+ 16129 31915
+ 30589 16130
= 32868 32869
+ 30725 8
+ 30725 1
+ 5 32872
= 32871 32873
all 32874
spec 34 16124 2443
spec 32875 30611 32876
spec 32870 32214 32877
subst 32860 32861 32690 32867 32878
refl 32856
law 32880
subst 32859 32855 32690 32879 32881
+ 32847 1
+ 17 16130
= 32883 32884
spec 12095 16124 12096
spec 32885 32850 32886
subst 32854 32856 32691 32882 32887
* 51 16273
* 17 16273
+ 32889 32890
* 51 32847
* 127 32847
+ 32892 32893
= 32894 1
+ 16273 32890
+ 32847 32893
= 32897 32883
= 32893 1
+ 69 32349
* 127 16129
+ 708 32901
= 32902 1
+ 30611 32349
+ 30589 32901
= 32905 31915
= 32901 1
* 30611 127
spec 31989 127 31990
* 708 142
= 32910 16136
refl 32359
law 32912
subst 32911 69 30611 32115 32913
= 1 32910
spec 32257 127 32258
subst 32915 32359 32349 32916 32913
subst 32907 32359 32908 32914 32917
subst 32907 32908 32214 32909 32918
refl 32904
law 32920
subst 32906 32349 32214 32919 32921
+ 1 32901
= 32902 32923
refl 32900
law 32925
subst 32924 69 30611 32115 32926
subst 32903 32904 32850 32922 32927
* 127 25
+ 708 599
= 32929 32930
spec 30809 5 30810
spec 32931 16124 32932
subst 32899 32900 32850 32928 32933
refl 32896
law 32935
subst 32898 32890 32850 32934 32936
+ 1 32893
= 32894 32938
= 32892 1
+ 280 32025
* 51 16129
+ 11086 32942
= 32943 1
+ 5 32025
+ 17 32942
= 32946 25
spec 56 16124 2443
refl 32945
law 32949
subst 32947 32025 16124 32948 32950
+ 1 32942
= 32943 32952
refl 32941
law 32954
subst 32953 280 5 12002 32955
subst 32944 32945 16273 32951 32956
spec 31382 16124 31383
subst 32940 32941 16273 32957 32958
refl 32891
law 32960
subst 32939 32889 16273 32959 32961
subst 32895 32896 32851 32937 32962
spec 32828 16273 32829
subst 32849 32891 32851 32963 32964
subst 32849 32851 32691 32888 32965
* 11952 16089
* 10535 16046
= 32968 31456
refl 32967
law 32970
subst 32969 16089 16273 16304 32971
* 1 16046
= 32679 32973
refl 32673
law 32975
subst 32974 183 11952 12712 32976
subst 32681 32967 32846 32972 32977
subst 32681 32846 32691 32966 32978
subst 32681 32691 32682 32845 32979
subst 32681 32682 22003 32688 32980
subst 32680 32673 22003 32981 32976
* 28302 1
= 32983 32554
= 1 32676
= 32676 1
* 255 359
* 32987 22003
* 295 340
* 32989 28302
* 1 28302
= 32990 32991
= 11469 11537
spec 66 255 2443
spec 32993 359 32994
refl 32988
law 32996
subst 32992 32987 22003 32995 32997
= 1 32990
* 32989 1
* 295 925
= 33000 33001
* 11504 1
* 342 59
= 33003 33004
all 33005
spec 86 255 2443
spec 33006 359 33007
spec 33002 22003 33008
subst 32999 32988 32674 33009 32997
subst 32986 32988 32496 32998 33010
refl 32674
law 33012
subst 32985 32674 32496 33011 33013
refl 32497
law 33015
subst 32984 32496 32674 33014 33016
subst 32678 22003 32673 32982 33017
* 16046 1
* 27342 33019
* 32679 11469
= 33020 33021
* 27388 59
* 922 11505
= 33023 33024
all 33025
* 28848 59
* 27558 70
= 33027 33028
all 33029
all 33030
spec 714 183 2443
spec 33031 255 33032
spec 33026 16089 33033
spec 33022 32537 33034
subst 32672 32675 32497 33018 33035
refl 32558
law 33037
subst 32671 32558 32497 33036 33038
refl 32552
law 33040
subst 32670 32497 32558 33039 33041
subst 32557 32560 32543 32668 33042
+ 32549 1
= 32550 33044
refl 32548
law 33046
subst 33045 32495 32498 2443 33047
subst 32551 32552 32543 33043 33048
+ 32530 1
* 28303 33050
+ 32549 32646
= 33051 33052
* 32519 8
+ 32520 32652
= 33054 33055
all 33056
spec 74 22004 2443
spec 33057 32538 33058
spec 33053 1 33059
subst 32546 32548 32543 33049 33060
mp 32544 32545 33061
intro 33062
mp 32536 32540 33063
intro 33064
mp 32528 2443 33065
intro 33066
gen 33067
mp 32501 32517 33068
intro 33069
dne 33070
mp 32494 2443 33071
intro 33072
gen 33073
mp 32417 32485 33074
intro 33075
dne 33076
mp 32414 2443 33077
intro 33078
gen 33079
mp 737 2443 33080
intro 33081
dne 33082
intro 33083
intro 33084
intro 33085
intro 33086
gen 33087
gen 33088
gen 33089
gen 33090
mp 760 32404 33091
intro 33092
* 2073 69
= 33094 1
* 127 83
* 127 69
* 142 33097
= 33098 1
* 127 30911
* 161 163
= 1 33101
spec 32747 70 32748
refl 710
law 33104
subst 33102 710 33100 33103 33105
= 33098 14344
= 33097 1
* 17 163
= 1 33109
= 33109 1
= 33109 70
refl 30911
law 33113
subst 33112 70 12151 31975 33114
subst 33111 32347 32210 32368 33115
subst 33110 30911 32210 33116 33114
* 17 64
= 32717 1
* 1 69
= 32726 59
refl 33120
law 33122
subst 33121 69 30611 32115 33123
* 12151 5
spec 31967 5 31968
* 70 5
= 32738 12151
refl 33127
law 33129
subst 33128 70 12151 31975 33130
= 1 32738
spec 31950 5 31980
subst 33132 33127 33118 33133 33130
subst 33119 33127 33125 33131 33134
subst 33119 33125 33120 33126 33135
subst 33119 33120 32210 33124 33136
= 33097 599
refl 83
law 33139
subst 33138 59 64 31943 33140
subst 33108 33118 32210 33137 33141
subst 33108 32210 30911 33117 33142
refl 33096
law 33144
subst 33107 83 30911 33143 33145
subst 33099 33100 710 33106 33146
spec 31291 59 31294
subst 33095 33096 710 33147 33148
gen 33149
gen 33150
gen 33151
gen 33152
mp 715 33093 33153
intro 33154
* 17 31855
s 33156
= 16834 33157
imp 33158 89
all 33159
imp 33160 89
s 59
* 6 33162
= 33163 701
spec 33159 33162 2443
s 64
* 208 33166
* 1 1
* 1 33168
s 33169
= 33167 33170
* 6 5
s 33172
* 26278 33173
= 33174 1
+ 33168 33169
+ 33168 33176
+ 33168 33177
+ 1 33178
+ 1 33179
+ 1 33180
+ 51 33181
+ 51 33182
* 208 208
* 208 33184
s 33185
* 6 6
* 6 33187
s 33188
= 1 33189
= 33189 1
+ 33182 51
+ 699 700
+ 699 33193
+ 699 33194
+ 5 33195
+ 5 33196
+ 5 33197
+ 51 33198
+ 33199 51
= 33200 1
+ 33181 51
+ 51 33202
+ 33198 51
+ 51 33204
= 33205 577
= 33204 1
+ 51 33180
+ 1 33208
spec 31412 33180 31414
+ 33180 51
+ 1 33211
+ 33197 51
+ 5 33213
= 33214 8
= 33213 1
+ 51 33179
+ 1 33217
spec 31412 33179 31414
+ 33179 51
+ 1 33220
+ 33196 51
+ 5 33222
= 33223 8
= 33222 1
+ 51 33178
+ 1 33226
spec 31412 33178 31414
+ 33178 51
+ 1 33229
+ 33195 51
+ 5 33231
= 33232 8
= 33231 1
+ 51 33177
+ 33168 33235
+ 699 577
+ 699 1
+ 51 33238
= 33237 33239
+ 31855 8
+ 31855 1
+ 5 33242
= 33241 33243
all 33244
spec 34 33168 2443
spec 33245 51 33246
spec 33240 33177 33247
+ 33177 51
+ 33168 33249
+ 33194 51
+ 699 33251
= 33252 33238
= 33251 1
+ 51 33176
+ 33168 33255
spec 33240 33176 33247
+ 33176 51
+ 33168 33258
+ 33193 51
+ 699 33260
= 33261 33238
= 33260 1
+ 51 33169
+ 33168 33264
spec 33240 33169 33247
+ 33169 51
+ 33168 33267
+ 700 51
+ 699 33269
= 33270 33238
+ 700 1
+ 1 700
= 33272 33273
spec 15 33169 2443
spec 33274 51 33275
refl 33268
law 33277
subst 33271 33267 33264 33276 33278
+ 33193 1
+ 699 33272
= 33280 33281
+ 31855 5
+ 33283 1
= 33284 33241
all 33285
spec 23 33168 2443
spec 33286 33169 33287
spec 33282 51 33288
subst 33263 33268 33265 33279 33289
subst 33263 33265 33255 33266 33290
refl 33259
law 33292
subst 33262 33258 33255 33291 33293
+ 33194 1
+ 699 33280
= 33295 33296
spec 33286 33176 33287
spec 33297 51 33298
subst 33254 33259 33256 33294 33299
subst 33254 33256 33235 33257 33300
refl 33250
law 33302
subst 33253 33249 33235 33301 33303
+ 33195 1
+ 699 33295
= 33305 33306
spec 33286 33177 33287
spec 33307 51 33308
subst 33234 33250 33236 33304 33309
subst 33234 33236 33226 33248 33310
refl 33230
law 33312
subst 33233 33229 33226 33311 33313
+ 33196 1
+ 5 33305
= 33315 33316
spec 22 33178 29956
spec 33317 51 33318
subst 33225 33230 33227 33314 33319
subst 33225 33227 33217 33228 33320
refl 33221
law 33322
subst 33224 33220 33217 33321 33323
+ 33197 1
+ 5 33315
= 33325 33326
spec 22 33179 29956
spec 33327 51 33328
subst 33216 33221 33218 33324 33329
subst 33216 33218 33208 33219 33330
refl 33212
law 33332
subst 33215 33211 33208 33331 33333
+ 33198 1
+ 5 33325
= 33335 33336
spec 22 33180 29956
spec 33337 51 33338
subst 33207 33212 33209 33334 33339
subst 33207 33209 33182 33210 33340
refl 33203
law 33342
subst 33206 33202 33182 33341 33343
+ 33199 1
+ 51 33335
= 33345 33346
spec 11981 33181 11982
spec 33347 51 33348
subst 33201 33203 33183 33344 33349
s 33182
= 1 33200
+ 33182 0
s 33353
+ 33199 0
s 33355
= 33356 208
add0 33182
law 33358
refl 33354
law 33360
subst 33357 33353 33182 33359 33361
addS 33182 0
law 33363
subst 33201 33354 33351 33362 33364
refl 33192
law 33366
subst 33352 33192 33351 33365 33367
= 33189 208
= 33188 1
+ 1 33168
+ 1 33371
+ 51 33372
* 577 33373
+ 5 699
+ 5 33375
+ 51 33376
* 11193 33377
= 33378 1
+ 1 33177
+ 33373 33380
+ 5 33194
+ 33377 33382
= 33383 1
+ 33372 33380
+ 51 33385
+ 33376 33382
+ 51 33387
= 33388 577
= 33387 1
+ 33371 33380
+ 1 33391
+ 33375 33382
+ 5 33393
= 33394 8
= 33393 1
+ 33168 33380
+ 1 33397
+ 699 33382
+ 5 33399
= 33400 8
+ 699 8
+ 5 33238
= 33402 33403
spec 33245 1 33246
spec 33404 33177 33405
refl 33398
law 33407
subst 33401 33397 33179 33406 33408
+ 33375 1
= 33410 33403
spec 22 33168 29956
spec 33411 33380 33412
subst 33396 33398 33180 33409 33413
refl 33392
law 33415
subst 33395 33391 33180 33414 33416
+ 33376 1
+ 5 33410
= 33418 33419
spec 22 33371 29956
spec 33420 33380 33421
subst 33390 33392 33181 33417 33422
refl 33386
law 33424
subst 33389 33385 33181 33423 33425
+ 33377 1
+ 51 33418
= 33427 33428
spec 11981 33372 11982
spec 33429 33380 33430
subst 33384 33386 33182 33426 33431
* 51 33373
* 1 33373
+ 33433 33434
* 51 33377
* 5 33377
+ 33436 33437
= 33438 1
+ 33373 33434
+ 33377 33437
= 33441 33427
= 33437 1
* 1 33372
+ 52 33444
* 5 33376
+ 14293 33446
= 33447 1
+ 1 33444
+ 5 33446
= 33450 8
= 33446 1
* 1 33371
+ 33168 33453
* 5 33375
+ 699 33455
= 33456 33238
* 5 8
+ 699 59
= 33458 33459
spec 73 1 30057
spec 33460 33168 33461
refl 33454
law 33463
subst 33457 33453 33176 33462 33464
spec 33460 33371 33461
subst 33452 33454 33177 33465 33466
refl 33449
law 33468
subst 33451 33444 33177 33467 33469
+ 1 33446
= 33447 33471
refl 33445
law 33473
subst 33472 52 1 30065 33474
subst 33448 33449 33380 33470 33475
spec 30072 33372 30073
subst 33443 33445 33380 33476 33477
refl 33440
law 33479
subst 33442 33434 33380 33478 33480
+ 1 33437
= 33438 33482
= 33436 1
* 51 33372
+ 11995 33485
* 51 33376
+ 11995 33487
= 33488 1
+ 51 33485
+ 51 33487
= 33491 577
= 33487 1
* 51 33371
+ 55 33494
* 51 33375
+ 280 33496
= 33497 1
+ 1 33494
+ 5 33496
= 33500 8
= 33496 1
* 51 33168
+ 55 33503
* 51 699
+ 280 33505
= 33506 1
+ 1 33503
+ 5 33505
= 33509 8
spec 56 33168 2443
refl 33508
law 33512
subst 33510 33503 33168 33511 33513
+ 1 33505
= 33506 33515
refl 33504
law 33517
subst 33516 55 1 30520 33518
subst 33507 33508 33371 33514 33519
spec 12019 1 12020
spec 12018 33168 33521
subst 33502 33504 33371 33520 33522
refl 33499
law 33524
subst 33501 33494 33371 33523 33525
+ 1 33496
= 33497 33527
refl 33495
law 33529
subst 33528 55 1 30520 33530
subst 33498 33499 33372 33526 33531
spec 12018 33371 33521
subst 33493 33495 33372 33532 33533
refl 33490
law 33535
subst 33492 33485 33372 33534 33536
+ 1 33487
= 33488 33538
refl 33486
law 33540
subst 33539 11995 51 12008 33541
subst 33489 33490 33373 33537 33542
spec 12015 33372 12021
subst 33484 33486 33373 33543 33544
refl 33435
law 33546
subst 33483 33433 33373 33545 33547
subst 33439 33440 33381 33481 33548
spec 11197 1 11198
spec 11196 33373 33550
subst 33379 33435 33381 33549 33551
subst 33379 33381 33182 33432 33552
* 577 33184
* 11193 33187
= 33555 11194
= 33187 1
* 577 577
* 11193 11193
= 33559 1
+ 577 33371
spec 11980 33371 32454
* 1 577
+ 12013 33563
* 5 11193
+ 11986 33565
= 33566 1
+ 577 33563
+ 11193 33565
= 33569 11978
= 33565 1
+ 52 33168
+ 14293 699
+ 1 699
= 33573 33574
refl 33572
law 33576
subst 33575 52 1 30065 33577
spec 30072 1 30073
subst 33571 33572 33371 33578 33579
refl 33568
law 33581
subst 33570 33563 33371 33580 33582
+ 1 33565
= 33566 33584
= 11986 1
= 11996 1
+ 51 55
= 11999 577
refl 33588
law 33590
subst 33589 55 1 30520 33591
+ 1 280
= 11996 33593
refl 12014
law 33595
subst 33594 11995 51 12008 33596
subst 33587 33588 577 33592 33597
spec 12015 1 12021
subst 33586 12014 577 33598 33599
refl 33564
law 33601
subst 33585 12013 577 33600 33602
subst 33567 33568 33561 33583 33603
spec 11196 577 33550
subst 33560 33564 33561 33604 33605
subst 33560 33561 33373 33562 33606
* 577 208
* 11193 6
= 33609 11194
refl 33608
law 33611
subst 33610 208 577 32474 33612
* 1 6
= 33187 33614
refl 33184
law 33616
subst 33615 208 577 32474 33617
subst 33557 33608 33558 33613 33618
subst 33557 33558 33373 33607 33619
refl 33554
law 33621
subst 33556 33184 33373 33620 33622
* 1 33187
= 33188 33624
refl 33185
law 33626
subst 33625 208 577 32474 33627
subst 33370 33554 33374 33623 33628
subst 33370 33374 33182 33553 33629
refl 33186
law 33631
subst 33369 33185 33182 33630 33632
subst 33191 33351 33192 33368 33633
subst 33191 33192 33183 33350 33634
subst 33190 33186 33183 33635 33632
+ 51 577
+ 51 33371
* 33637 33638
+ 51 11193
+ 51 33375
* 33640 33641
= 33642 1
+ 1 33380
+ 51 33644
+ 33638 33645
+ 5 33382
+ 51 33647
+ 33641 33648
= 33649 1
+ 33371 33645
+ 51 33651
+ 33375 33648
+ 51 33653
= 33654 577
= 33653 1
+ 33168 33645
+ 1 33657
+ 699 33648
+ 5 33659
= 33660 8
= 33659 1
+ 33168 33644
+ 51 33663
+ 699 33647
+ 51 33665
= 33666 577
= 33665 1
spec 33404 33380 33405
subst 33668 33398 33180 33409 33669
refl 33664
law 33671
subst 33667 33663 33180 33670 33672
spec 33240 33644 33247
subst 33662 33664 33208 33673 33674
refl 33658
law 33676
subst 33661 33657 33208 33675 33677
spec 33411 33645 33412
subst 33656 33658 33209 33678 33679
subst 33656 33209 33182 33210 33680
refl 33652
law 33682
subst 33655 33651 33182 33681 33683
+ 33641 1
+ 51 33410
= 33685 33686
spec 11981 33371 11982
spec 33687 33645 33688
subst 33650 33652 33183 33684 33689
* 51 33638
* 577 33638
+ 33691 33692
* 51 33641
* 11193 33641
+ 33694 33695
= 33696 1
+ 33638 33692
+ 33641 33695
= 33699 33685
= 33695 1
+ 1 33176
+ 33638 33702
+ 5 33193
+ 33641 33704
= 33705 1
+ 33371 33702
+ 51 33707
+ 33375 33704
+ 51 33709
= 33710 577
= 33709 1
+ 33168 33702
+ 1 33713
+ 699 33704
+ 5 33715
= 33716 8
spec 33404 33176 33405
refl 33714
law 33719
subst 33717 33713 33380 33718 33720
spec 33411 33702 33412
subst 33712 33714 33644 33721 33722
refl 33708
law 33724
subst 33711 33707 33644 33723 33725
spec 33687 33702 33688
subst 33706 33708 33645 33726 33727
* 1 33638
+ 33691 33729
* 5 33641
+ 33694 33731
= 33732 1
+ 33638 33729
+ 33641 33731
= 33735 33685
= 33731 1
+ 52 33453
+ 14293 33455
= 33739 1
+ 1 33453
+ 5 33455
= 33742 8
refl 33741
law 33744
subst 33743 33453 33176 33462 33745
+ 1 33455
= 33739 33747
refl 33738
law 33749
subst 33748 52 1 30065 33750
subst 33740 33741 33702 33746 33751
spec 30072 33371 30073
subst 33737 33738 33702 33752 33753
refl 33734
law 33755
subst 33736 33729 33702 33754 33756
+ 1 33731
= 33732 33758
= 33694 1
+ 11995 33494
+ 11995 33496
= 33762 1
+ 51 33494
+ 51 33496
= 33765 577
refl 33764
law 33767
subst 33766 33494 33371 33523 33768
= 33762 33527
refl 33761
law 33771
subst 33770 11995 51 12008 33772
subst 33763 33764 33638 33769 33773
spec 12015 33371 12021
subst 33760 33761 33638 33774 33775
refl 33730
law 33777
subst 33759 33691 33638 33776 33778
subst 33733 33734 33703 33757 33779
spec 11196 33638 33550
subst 33701 33730 33703 33780 33781
subst 33701 33703 33645 33728 33782
refl 33698
law 33784
subst 33700 33692 33645 33783 33785
+ 1 33695
= 33696 33787
refl 33693
law 33789
subst 33788 33691 33638 33776 33790
subst 33697 33698 33646 33786 33791
* 33640 1
+ 55 11194
= 33793 33794
spec 11197 577 11198
spec 33795 33638 33796
subst 33643 33693 33646 33792 33797
subst 33643 33646 33183 33690 33798
* 208 1
s 33800
* 33637 33801
* 33640 33173
= 33803 33793
= 33173 1
+ 33371 51
+ 33375 51
= 33807 1
+ 51 33168
+ 1 33809
spec 31412 33168 31414
+ 33168 51
+ 1 33812
+ 699 51
+ 5 33814
= 33815 8
= 33238 33574
spec 15 33168 2443
spec 33817 51 33818
refl 33813
law 33820
subst 33816 33812 33809 33819 33821
spec 33411 51 33412
subst 33808 33813 33810 33822 33823
subst 33808 33810 33638 33811 33824
s 33371
= 1 33807
+ 33371 0
s 33828
+ 33375 0
s 33830
= 33831 208
add0 33371
law 33833
refl 33829
law 33835
subst 33832 33828 33371 33834 33836
addS 33371 0
law 33838
subst 33808 33829 33826 33837 33839
refl 33806
law 33841
subst 33827 33806 33826 33840 33842
= 33173 208
= 33172 1
* 577 1
* 11193 5
= 33847 1
+ 55 33168
+ 280 699
= 33850 33574
refl 33849
law 33852
subst 33851 55 1 30520 33853
spec 11196 1 33550
subst 33848 33849 33371 33854 33855
= 33172 64
refl 33800
law 33858
subst 33857 208 577 32474 33859
subst 33845 33846 33371 33856 33860
refl 33801
law 33862
subst 33844 33800 33371 33861 33863
subst 33805 33826 33806 33843 33864
subst 33805 33806 33638 33825 33865
refl 33802
law 33867
subst 33804 33801 33638 33866 33868
* 1 33173
= 33174 33870
s 208
= 26278 1
+ 577 51
+ 11193 51
= 33875 1
+ 51 11169
+ 51 12039
= 33878 577
refl 33877
law 33880
subst 33879 11169 577 32458 33881
spec 11980 51 32454
subst 33876 33877 33637 33882 33883
s 577
= 1 33875
+ 577 0
s 33887
+ 11193 0
s 33889
= 33890 208
add0 577
law 33892
refl 33888
law 33894
subst 33891 33887 577 33893 33895
addS 577 0
law 33897
subst 33876 33888 33885 33896 33898
refl 33874
law 33900
subst 33886 33874 33885 33899 33901
= 26278 208
refl 33872
law 33904
subst 33903 208 577 32474 33905
subst 33873 33885 33874 33902 33906
subst 33873 33874 33637 33884 33907
* 33872 33801
refl 33909
law 33910
subst 33871 33872 33637 33908 33911
subst 33175 33802 33639 33869 33912
subst 33175 33639 33183 33799 33913
subst 33175 33183 33186 33636 33914
subst 33171 208 5 17279 33915
mp 33164 33165 33916
intro 33917
mp 33161 2443 33918
intro 33919
gen 33920
mp 211 17266 33921
intro 33922
dne 33923
intro 33924
gen 33925
mp 707 33155 33926
intro 33927
spec 213 1 2443
mp 207 33929 17106
intro 33930
gen 33931
mp 698 33928 33932
intro 33933
imp 676 89
all 33935
= 28658 17
imp 33937 89
all 33938
imp 33939 89
imp 33940 89
imp 970 33941
imp 33942 89
imp 33943 89
all 33944
imp 33945 89
* 208 5
spec 660 33947 2443
spec 33946 17 33948
imp 978 89
all 33950
imp 33951 89
spec 33950 1 2443
imp 28665 978
* 740 1
+ 33955 5
= 33956 255
imp 33957 89
all 33958
imp 33959 89
imp 33960 89
imp 18849 33961
imp 33962 89
imp 33963 18858
all 33964
= 669 295
imp 33966 89
all 33967
imp 33968 89
imp 33969 89
imp 667 33970
imp 33971 89
imp 33972 18868
all 33973
all 33974
spec 689 127 2443
spec 33975 17 33976
spec 33965 5 33977
spec 33954 1 33978
mp 676 33979 2443
mp 685 33953 33980
intro 33981
mp 33952 2443 33982
intro 33983
gen 33984
mp 33936 33949 33985
intro 33986
dne 33987
gen 33988
gen 33989
gen 33990
mp 696 33934 33991
intro 33992
mp 675 2443 28797
intro 33994
dne 33995
mp 667 2443 33996
mp 673 2443 2443
intro 33998
intro 33999
mp 675 2443 34000
intro 34001
dne 34002
spec 823 1 2443
= 1 28810
subst 34005 669 142 2443 28818
subst 2688 669 678 28819 34006
mp 679 34004 34007
intro 34008
mp 825 2443 34009
intro 34010
gen 34011
mp 672 34003 34012
intro 34013
dne 34014
mp 682 33997 34015
intro 34016
intro 34017
gen 34018
gen 34019
gen 34020
gen 34021
mp 690 33993 34022
intro 34023
= 649 183
imp 34025 89
all 34026
imp 34027 89
imp 34028 89
imp 647 34029
imp 34030 89
imp 34031 89
all 34032
imp 34033 89
imp 659 34034
all 34035
= 17280 0
imp 34037 89
all 34038
imp 34039 89
imp 34040 89
imp 12444 34041
imp 34042 89
imp 34043 89
all 34044
imp 34045 89
ind 659
+ 58 0
= 34048 0
imp 34049 89
all 34050
imp 34051 89
imp 34052 89
imp 581 34053
imp 34054 89
spec 34044 0 2443
mp 581 2443 32419
* 208 0
+ 34058 0
= 34059 0
spec 34050 0 2443
* 6 0
+ 34062 0
= 34063 1
mul0 208
law 34065
add0 34058
law 34067
subst 34064 34058 0 34066 34068
mp 34060 34061 34069
intro 34070
mp 34052 34057 34071
intro 34072
mp 34055 34056 34073
intro 34074
mp 34046 34047 34075
+ 925 5
= 34077 359
imp 34078 89
all 34079
imp 34080 89
imp 34081 89
imp 10463 34082
imp 34083 89
imp 34084 89
all 34085
imp 34086 89
mp 653 2443 2443
intro 34088
intro 34089
mp 655 2443 34090
intro 34091
dne 34092
+ 28851 5
= 34094 340
imp 34095 89
all 34096
imp 34097 89
imp 34098 89
imp 17306 34099
imp 34100 89
imp 34101 89
all 34102
imp 34103 89
= 6 359
imp 34105 89
s 183
+ 34107 1
= 34108 340
imp 34109 89
all 34110
imp 34111 89
+ 925 183
= 34113 359
imp 34114 89
all 34115
imp 34116 89
imp 34117 89
imp 34112 34118
imp 34119 89
spec 34102 6 2443
imp 9925 89
s 359
+ 34123 1
= 34124 5
imp 34125 89
all 34126
imp 34127 89
imp 34122 34128
imp 9911 34129
spec 225 6 2443
spec 34130 359 34131
mp 28051 34132 2443
mp 34106 34133 2443
mp 34112 2443 34134
+ 648 6
= 34136 183
spec 34115 1 2443
+ 922 183
= 34139 1
s 649
s 28841
= 34142 208
refl 34141
law 34144
subst 34143 649 17 2443 34145
addS 648 5
law 34147
subst 34140 34141 183 34146 34148
mp 34137 34138 34149
intro 34150
mp 34117 34135 34151
intro 34152
mp 34120 34121 34153
intro 34154
mp 34104 2443 34155
intro 34156
+ 925 0
= 34158 359
imp 34159 89
all 34160
imp 34161 89
imp 34162 89
imp 16758 34163
imp 34164 89
spec 34102 0 2443
spec 581 127 2443
mp 16758 2443 34167
* 359 208
+ 34169 0
= 34170 183
spec 34160 208 2443
+ 29260 0
= 34173 1
+ 648 359
= 29106 1
+ 64 1
+ 64 183
= 34177 34178
= 1 340
= 1 183
subst 34181 6 359 2443 9931
refl 359
law 34183
subst 34180 359 6 34182 34184
+ 58 6
refl 34186
law 34187
subst 34179 6 359 34185 34188
subst 34176 34136 183 34149 34189
mulS 359 1
law 34191
add0 34169
law 34193
subst 34174 34169 34175 34192 34194
subst 34174 34175 183 34190 34195
mp 34171 34172 34196
intro 34197
mp 34162 34168 34198
intro 34199
mp 34165 34166 34200
intro 34201
mp 34104 2443 34202
intro 34203
mp 34106 34157 34204
intro 34205
dne 34206
mp 34104 2443 34207
intro 34208
gen 34209
mp 652 34093 34210
intro 34211
dne 34212
intro 34213
mp 655 2443 28997
intro 34215
dne 34216
mp 647 34214 34217
mp 34087 2443 34218
intro 34219
gen 34220
mp 658 2443 34221
intro 34222
dne 34223
intro 34224
gen 34225
mp 34036 34076 34226
gen 34227
mp 661 34024 34228
intro 34229
= 8 359
imp 34231 89
all 34232
imp 34233 89
imp 34234 629
imp 590 34235
all 34236
imp 34237 633
imp 34238 89
imp 34239 89
imp 590 34240
imp 34241 89
imp 34242 89
all 34243
imp 34244 89
imp 641 34245
all 34246
imp 1795 629
imp 590 34248
all 34249
imp 34250 215
imp 34251 89
imp 34252 89
imp 590 34253
imp 34254 89
imp 34255 89
all 34256
imp 34257 89
ind 641
= 59 183
imp 34260 89
all 34261
imp 34262 89
imp 1795 34263
imp 590 34264
all 34265
imp 117 89
imp 34266 34267
imp 34268 89
imp 34269 89
imp 581 34270
imp 34271 89
spec 34256 208 2443
= 577 0
imp 34274 89
all 34275
imp 34276 89
spec 196 0 2443
spec 16763 1 16764
spec 16762 0 34279
mp 590 34280 2443
mp 1795 34281 2443
mp 34277 34278 34282
intro 34283
dne 34284
intro 34285
intro 34286
gen 34287
mp 34266 2443 34288
mp 117 34289 12488
intro 34290
mp 34269 34057 34291
intro 34292
mp 34272 34273 34293
intro 34294
mp 34258 34259 34295
= 8 340
imp 34297 89
all 34298
imp 34299 89
imp 34300 629
imp 590 34301
all 34302
imp 989 89
imp 34303 34304
imp 34305 89
imp 34306 89
imp 590 34307
imp 34308 89
imp 34309 89
all 34310
imp 34311 89
* 5 183
= 577 34313
imp 34314 89
all 34315
imp 34316 89
* 17 359
= 59 34318
imp 34319 89
all 34320
imp 34321 89
imp 34234 34322
imp 590 34323
all 34324
= 128 34313
imp 34326 89
all 34327
imp 34328 89
imp 34329 89
imp 34325 34330
imp 34331 89
imp 34332 89
imp 34317 34333
imp 34334 89
spec 34310 33614 2443
spec 597 1 2443
spec 596 6 34337
mp 590 34338 2443
spec 581 5 2443
mp 17126 34339 34340
mp 34317 2443 34341
imp 34181 89
= 70 127
imp 34344 89
all 34345
imp 34346 89
= 70 163
imp 34348 89
all 34349
imp 34350 89
imp 34347 34351
spec 610 1 2443
spec 609 5 34353
spec 34352 183 34354
imp 723 775
imp 590 34356
spec 34357 1 2443
mp 590 34358 2443
spec 612 17 17014
spec 224 183 13426
mp 34234 34361 2443
mp 34343 34362 2443
mp 647 34360 34363
mp 625 34359 34364
mp 629 34355 34365
mp 34322 2443 34366
intro 34367
= 64 34313
spec 34320 5 2443
= 12151 34318
subst 2042 1 183 2443 10132
* 1 359
= 648 34373
spec 66 183 2443
spec 34374 5 34375
subst 34371 183 1 34372 34376
mp 34369 34370 34377
intro 34378
mp 34322 2443 34379
intro 34380
mp 34343 34368 34381
intro 34382
dne 34383
intro 34384
intro 34385
gen 34386
mp 34325 2443 34387
= 8 34313
imp 34389 89
all 34390
imp 34391 89
spec 21775 1 21776
spec 13452 33614 34393
mp 136 34394 2443
spec 620 1 2443
spec 619 6 34396
mp 17126 34397 34340
mp 34392 34395 34398
mp 34329 34388 34399
intro 34400
mp 34332 34342 34401
intro 34402
mp 34335 34336 34403
intro 34404
intro 34405
mp 136 2443 2443
intro 34407
intro 34408
mp 634 2443 34409
intro 34410
dne 34411
mp 136 34406 34412
intro 34413
mp 632 2443 2443
intro 34415
intro 34416
mp 634 2443 34417
intro 34418
dne 34419
mp 632 34414 34420
intro 34421
mp 635 2443 2443
intro 34423
intro 34424
mp 637 2443 34425
intro 34426
dne 34427
mp 635 34422 34428
intro 34429
mp 637 2443 4174
intro 34431
dne 34432
mp 590 34430 34433
intro 34434
mp 638 34435 2443
mp 34312 2443 34436
intro 34437
gen 34438
mp 640 2443 34439
intro 34440
dne 34441
intro 34442
gen 34443
mp 34247 34296 34444
gen 34445
mp 643 34230 34446
intro 34447
+ 14296 1
= 34449 69
imp 34450 89
all 34451
imp 34452 89
= 25 14296
imp 34454 89
all 34455
imp 34456 89
= 128 30798
imp 34458 89
all 34459
imp 34460 89
+ 30798 1
= 34462 5
imp 34463 89
all 34464
imp 34465 89
imp 34466 136
imp 34461 34467
spec 13453 14293 13454
spec 34468 59 34469
= 5 14293
spec 29356 14293 29357
= 1 14296
refl 14293
law 34474
subst 34473 14293 5 14298 34475
mp 34471 34472 34476
mp 34457 34470 34477
= 34462 163
imp 34479 89
all 34480
imp 34481 89
imp 590 34482
imp 12749 34483
= 162 2083
imp 34485 89
all 34486
imp 34487 89
imp 123 34488
imp 10594 34489
all 34490
= 16396 163
imp 34492 89
all 34493
imp 34494 89
imp 123 34495
imp 16806 34496
all 34497
all 34498
spec 172 5 2443
spec 34499 5 34500
spec 34491 51 34501
spec 34484 1 34502
mp 13633 34503 13651
mp 590 34504 2443
mp 34453 34478 34505
intro 34506
gen 34507
gen 34508
mp 621 34448 34509
intro 34510
+ 12043 1
= 34512 12039
imp 34513 89
all 34514
imp 34515 89
= 18314 18
imp 34517 89
all 34518
imp 34519 89
imp 34520 13450
all 34521
spec 181 5 2443
spec 34522 1 34523
spec 179 51 34524
= 184 12039
imp 34526 89
all 34527
imp 34528 89
= 34512 183
imp 34530 89
all 34531
imp 34532 89
+ 10538 1
= 34534 359
imp 34535 89
all 34536
imp 34537 89
= 34534 5
imp 34539 89
all 34540
imp 34541 89
imp 9911 34542
imp 34538 34543
+ 10005 1
= 34545 17
imp 34546 89
all 34547
imp 34548 89
= 34545 5
imp 34550 89
all 34551
imp 34552 89
imp 123 34553
imp 34549 34554
all 34555
spec 140 12039 2443
spec 34556 6 34557
spec 34544 11169 34558
= 12039 6
imp 12045 34542
spec 125 12039 2443
spec 34561 6 34562
subst 34181 6 11193 12062 9931
subst 12045 11193 6 34564 12042
mp 34560 34563 34565
mp 34533 34559 34566
= 7 12039
imp 34568 89
all 34569
imp 34570 89
imp 201 9911
imp 16818 34572
spec 9920 208 9921
spec 34573 11169 34574
mp 188 34575 2443
= 208 11169
spec 10478 11169 10479
subst 32459 11169 577 32458 32472
subst 10477 577 11169 34579 32474
mp 34577 34578 34580
mp 34571 34576 34581
mp 34529 34567 34582
mp 34516 34525 34583
intro 34584
gen 34585
gen 34586
mp 614 34511 34587
intro 34588
= 14344 708
imp 34590 89
all 34591
imp 34592 89
* 127 64
= 34594 69
spec 34591 64 2443
* 142 30611
= 34597 1
* 599 5
* 2083 17
= 34600 12151
refl 34599
law 34602
subst 34601 599 17 2443 34603
= 1 34600
spec 31292 1 31293
spec 30841 5 34606
subst 34605 34599 34594 34607 34603
subst 34598 34599 69 34604 34608
mp 34595 34596 34609
intro 34610
mp 34593 2443 34611
intro 34612
gen 34613
mp 602 2443 34614
intro 34615
dne 34616
intro 34617
gen 34618
gen 34619
gen 34620
mp 611 34589 34621
intro 34622
+ 11995 1
= 34624 69
imp 34625 89
all 34626
imp 34627 89
= 577 11995
imp 34629 89
all 34630
imp 34631 89
= 34624 5
imp 34633 89
all 34634
imp 34635 89
imp 34636 590
imp 34632 34637
spec 16763 11995 16764
spec 34638 59 34639
= 51 11995
spec 18070 11995 18071
= 1 11995
refl 11995
law 34644
subst 34643 11995 51 12008 34645
mp 34641 34642 34646
mp 34632 34640 34647
= 34624 163
imp 34649 89
all 34650
imp 34651 89
imp 590 34652
imp 852 34653
= 29551 2083
imp 34655 89
all 34656
imp 34657 89
imp 123 34658
imp 719 34659
all 34660
spec 29566 5 29567
spec 34661 51 34662
spec 34654 1 34663
mp 586 34664 2443
mp 590 34665 2443
mp 34628 34648 34666
intro 34667
intro 34668
gen 34669
gen 34670
mp 598 34623 34671
intro 34672
gen 17132
mp 582 34673 34674
intro 34675
spec 574 0 2443
mp 479 34677 2443
intro 34678
mp 576 34676 34679
intro 34680
= 51 257
imp 34682 89
all 34683
imp 34684 89
imp 34685 89
imp 254 34686
imp 34687 89
= 51 313
imp 34689 89
all 34690
imp 34691 89
imp 34692 89
imp 310 34693
imp 34694 89
= 51 369
imp 34696 89
all 34697
imp 34698 89
imp 34699 89
imp 367 34700
imp 34701 89
imp 34702 431
imp 358 34703
imp 339 34704
imp 34695 34705
imp 301 34706
all 34707
all 34708
all 34709
all 34710
all 34711
all 34712
all 34713
imp 34688 447
imp 34715 89
imp 34716 89
imp 34714 34717
imp 34718 89
imp 34719 89
imp 294 34720
imp 34721 89
imp 34722 89
imp 279 34723
imp 34724 89
imp 34725 89
imp 34688 34726
imp 34727 89
imp 34728 89
all 34729
imp 34730 89
imp 34731 89
all 34732
imp 34733 89
imp 34734 89
all 34735
imp 34736 89
imp 34737 89
all 34738
imp 34739 89
imp 34740 89
all 34741
imp 34742 89
spec 477 51 2443
s 11995
= 247 34745
imp 34746 89
all 34747
imp 34748 89
* 1 34745
+ 34750 51
= 51 34751
imp 34752 89
all 34753
imp 34754 89
imp 34755 89
imp 34749 34756
imp 34757 89
* 296 51
s 34759
= 303 34760
imp 34761 89
all 34762
imp 34763 89
* 1 34760
+ 34765 255
= 51 34766
imp 34767 89
all 34768
imp 34769 89
imp 34770 89
imp 34764 34771
imp 34772 89
* 361 51
s 34774
= 360 34775
imp 34776 89
all 34777
imp 34778 89
* 1 34775
+ 34780 127
= 51 34781
imp 34782 89
all 34783
imp 34784 89
imp 34785 89
imp 34779 34786
imp 34787 89
imp 34788 431
imp 358 34789
imp 339 34790
imp 34773 34791
imp 301 34792
all 34793
all 34794
all 34795
all 34796
all 34797
all 34798
all 34799
imp 34758 447
imp 34801 89
imp 34802 89
imp 34800 34803
imp 34804 89
imp 34805 89
imp 294 34806
imp 34807 89
imp 34808 89
imp 279 34809
imp 34810 89
imp 34811 89
imp 34758 34812
imp 34813 89
imp 34814 89
all 34815
imp 34816 89
imp 34817 89
all 34818
imp 34819 89
imp 34820 89
all 34821
imp 34822 89
imp 34823 89
all 34824
imp 34825 89
spec 34741 51 2443
= 51 272
imp 34828 89
all 34829
imp 34830 89
imp 34831 89
imp 270 34832
imp 34833 89
= 51 332
imp 34835 89
all 34836
imp 34837 89
imp 34838 89
imp 329 34839
imp 34840 89
= 51 384
imp 34842 89
all 34843
imp 34844 89
imp 34845 89
imp 382 34846
imp 34847 89
imp 34848 430
imp 34788 34849
imp 358 34850
imp 34841 34851
imp 34773 34852
imp 301 34853
all 34854
all 34855
all 34856
all 34857
all 34858
all 34859
all 34860
imp 34834 444
imp 34862 89
imp 34863 89
imp 34758 34864
imp 34865 89
imp 34866 89
imp 34861 34867
imp 34868 89
imp 34869 89
imp 294 34870
imp 34871 89
imp 34872 89
imp 34834 34873
imp 34874 89
imp 34875 89
imp 34758 34876
imp 34877 89
imp 34878 89
all 34879
imp 34880 89
imp 34881 89
all 34882
imp 34883 89
imp 34884 89
all 34885
imp 34886 89
spec 34824 51 2443
= 322 34760
imp 34889 89
all 34890
imp 34891 89
+ 34765 248
= 51 34893
imp 34894 89
all 34895
imp 34896 89
imp 34897 89
imp 34892 34898
imp 34899 89
= 184 34775
imp 34901 89
all 34902
imp 34903 89
+ 34780 17
= 51 34905
imp 34906 89
all 34907
imp 34908 89
imp 34909 89
imp 34904 34910
imp 34911 89
imp 34912 430
imp 34788 34913
imp 358 34914
imp 34900 34915
imp 34773 34916
imp 301 34917
all 34918
all 34919
all 34920
all 34921
all 34922
all 34923
all 34924
imp 34758 444
imp 34926 89
imp 34927 89
imp 34758 34928
imp 34929 89
imp 34930 89
imp 34925 34931
imp 34932 89
imp 34933 89
imp 294 34934
imp 34935 89
imp 34936 89
imp 34758 34937
imp 34938 89
imp 34939 89
imp 34758 34940
imp 34941 89
imp 34942 89
all 34943
imp 34944 89
imp 34945 89
all 34946
imp 34947 89
spec 34885 51 2443
= 51 287
imp 34950 89
all 34951
imp 34952 89
imp 34953 89
imp 285 34954
imp 34955 89
= 51 351
imp 34957 89
all 34958
imp 34959 89
imp 34960 89
imp 348 34961
imp 34962 89
= 51 399
imp 34964 89
all 34965
imp 34966 89
imp 34967 89
imp 397 34968
imp 34969 89
imp 34970 429
imp 34912 34971
imp 34788 34972
imp 34963 34973
imp 34900 34974
imp 34773 34975
imp 301 34976
all 34977
all 34978
all 34979
all 34980
all 34981
all 34982
all 34983
imp 34956 89
imp 34758 34985
imp 34986 89
imp 34987 89
imp 34758 34988
imp 34989 89
imp 34990 89
imp 34984 34991
imp 34992 89
imp 34993 89
imp 34956 34994
imp 34995 89
imp 34996 89
imp 34758 34997
imp 34998 89
imp 34999 89
imp 34758 35000
imp 35001 89
imp 35002 89
all 35003
imp 35004 89
spec 34946 51 2443
= 341 34760
imp 35007 89
all 35008
imp 35009 89
+ 34765 142
= 51 35011
imp 35012 89
all 35013
imp 35014 89
imp 35015 89
imp 35010 35016
imp 35017 89
= 7 34775
imp 35019 89
all 35020
imp 35021 89
+ 34780 5
= 51 35023
imp 35024 89
all 35025
imp 35026 89
imp 35027 89
imp 35022 35028
imp 35029 89
imp 35030 429
imp 34912 35031
imp 34788 35032
imp 35018 35033
imp 34900 35034
imp 34773 35035
imp 301 35036
all 35037
all 35038
all 35039
all 35040
all 35041
all 35042
all 35043
imp 34758 89
imp 34758 35045
imp 35046 89
imp 35047 89
imp 34758 35048
imp 35049 89
imp 35050 89
imp 35044 35051
imp 35052 89
imp 35053 89
imp 34758 35054
imp 35055 89
imp 35056 89
imp 34758 35057
imp 35058 89
imp 35059 89
imp 34758 35060
imp 35061 89
spec 35003 51 2443
+ 246 0
= 35064 34745
spec 34747 0 2443
= 35064 1
= 1 34745
= 34745 1
= 34745 208
refl 34745
law 35071
subst 35070 11995 51 12008 35072
subst 35069 246 11171 11219 35073
subst 35068 34745 11171 35074 35072
+ 11171 0
add0 11171
law 35077
= 35064 15896
refl 35064
law 35080
subst 35079 246 11171 11219 35081
subst 35067 35076 11171 35078 35082
subst 35067 11171 34745 35075 35083
mp 35065 35066 35084
intro 35085
mp 34749 2443 35086
* 0 34745
+ 35088 51
= 51 35089
spec 34753 0 2443
= 1 35089
= 35089 1
= 35089 11169
= 35088 1
* 0 11171
spec 49 11171 2443
= 35088 48
refl 35088
law 35099
subst 35098 34745 11171 35074 35100
subst 35095 35096 0 35097 35101
refl 35089
law 35103
subst 35094 35088 0 35102 35104
subst 35093 15408 51 15409 35105
subst 35092 35089 51 35106 35104
mp 35090 35091 35107
intro 35108
mp 34755 35087 35109
intro 35110
mp 34758 2443 35111
= 2 295
imp 35113 89
all 35114
imp 35115 89
= 1242 0
imp 35117 89
all 35118
imp 35119 89
imp 112 9636
imp 35120 35121
spec 9649 0 9650
spec 35122 255 35123
mp 301 35124 2443
spec 112 255 2443
mp 35116 35125 35126
mp 9619 9620 35127
intro 35128
dne 35129
intro 35130
intro 35131
intro 35132
intro 35133
intro 35134
intro 35135
intro 35136
gen 35137
gen 35138
gen 35139
gen 35140
gen 35141
gen 35142
gen 35143
mp 35044 2443 35144
mp 34758 35112 35111
intro 35146
mp 35047 35112 35147
intro 35148
mp 35050 35145 35149
intro 35150
mp 35053 35112 35151
intro 35152
mp 35056 35112 35153
intro 35154
mp 35059 35112 35155
intro 35156
mp 35062 35063 35157
intro 35158
mp 35005 35006 35159
intro 35160
mp 34948 34949 35161
intro 35162
mp 34887 34888 35163
intro 35164
mp 34826 34827 35165
intro 35166
mp 34743 34744 35167
intro 35168
mp 479 34681 35169
intro 35170
imp 132 89
= 236 235
* 127 208
= 235 35174
= 17 127
imp 35175 35176
imp 32424 35177
= 35174 236
imp 35179 2089
imp 13450 35180
all 35181
spec 241 5 2443
spec 35182 17 35183
spec 35178 1 35184
imp 34304 723
spec 221 17 2443
spec 35186 5 35187
mp 35172 35188 2443
mp 734 35185 35189
* 127 6
= 1 35191
refl 235
law 35193
subst 35192 235 236 2443 35194
mp 35173 35190 35195
subst 2022 5 17 35196 4752
mp 37 2443 35197
intro 35198
= 35174 235
imp 35200 28840
imp 147 35201
* 142 208
= 35203 236
imp 35204 1756
imp 18332 35205
all 35206
spec 241 17 2443
spec 35207 5 35208
spec 35202 1 35209
mp 132 35210 2443
mp 237 35211 2443
mp 37 2443 35212
intro 35213
mp 35172 35199 35214
intro 35215
dne 35216
intro 35217
gen 35218
gen 35219
gen 35220
mp 245 35171 35221
intro 35222
= 33614 0
= 142 143
= 1 10014
refl 10545
law 35227
subst 35226 10545 127 10549 35228
subst 35225 0 1 17104 35229
subst 7777 128 17 2443 35230
intro 35231
= 34177 0
= 30629 0
imp 35234 206
spec 233 64 2443
spec 35235 1 35236
+ 30611 5
= 35238 1
= 1 34313
mulS 1 5
law 35241
refl 33614
law 35243
subst 35240 33614 34177 35242 35244
subst 35239 33614 0 2443 35245
mp 35233 35237 35246
mp 206 35232 35247
intro 35248
+ 35191 33614
+ 35191 0
= 35250 35251
+ 1 34313
= 35253 15896
= 34313 0
imp 35254 35255
+ 1 34318
= 35257 13
= 34318 5
imp 35258 35259
all 35260
spec 46 33614 2443
spec 35261 0 35262
spec 35256 35191 35263
* 142 183
+ 35265 34313
= 35266 1
* 128 6
* 12756 183
= 35269 1
* 17 6
* 127 183
= 35272 1
+ 35265 0
= 1 35274
add0 35191
law 35276
refl 35251
law 35278
subst 35275 35251 35191 35277 35279
= 1 35265
refl 35191
law 35282
subst 35281 35191 35271 2443 35283
subst 35273 35191 35251 35280 35284
= 35269 12066
refl 35268
law 35287
subst 35286 128 17 2443 35288
subst 35270 35271 35251 35285 35289
+ 16124 127
+ 64 35291
+ 1 35292
= 1 35269
* 12686 11193
+ 5 142
* 35296 11952
= 35297 1
+ 1 64
+ 35299 35291
+ 32694 1
+ 5 30629
= 35301 35302
spec 22 64 29956
spec 35303 35291 35304
* 1 11193
* 127 11193
+ 35306 35307
* 5 11952
* 142 11952
+ 35309 35310
= 35311 1
+ 35299 35307
+ 32694 35310
= 35314 35301
= 35310 1
+ 127 16124
spec 10540 16124 10541
+ 30798 163
* 142 51
+ 35320 161
= 35321 1
+ 127 163
+ 142 161
= 35324 143
refl 35323
law 35326
subst 35325 163 16124 16139 35327
= 35321 16288
spec 53 127 2443
refl 35319
law 35331
subst 35329 30798 127 35330 35332
subst 35322 35323 35317 35328 35333
* 142 577
+ 35320 14344
= 35335 35336
spec 32769 51 32770
spec 35337 5 35338
subst 35316 35319 35317 35334 35339
subst 35316 35317 35291 35318 35340
refl 35313
law 35342
subst 35315 35307 35291 35341 35343
+ 1 35310
= 35311 35345
= 35309 1
+ 52 64
+ 14293 30611
+ 1 30611
= 35349 35350
refl 35348
law 35352
subst 35351 52 1 30065 35353
spec 30072 5 30073
subst 35347 35348 35299 35354 35355
refl 35308
law 35357
subst 35346 35306 35299 35356 35358
subst 35312 35313 35300 35344 35359
* 35296 1
+ 59 14344
= 35361 35362
spec 79 127 30083
spec 35363 11193 35364
subst 35298 35308 35300 35360 35365
subst 35298 35300 35293 35305 35366
* 12686 6
* 35296 183
= 35369 35361
refl 35368
law 35371
subst 35370 6 11193 12062 35372
spec 10540 1 10541
subst 35286 128 12686 35374 35288
subst 35270 35368 35295 35373 35375
subst 35270 35295 35293 35367 35376
subst 35294 35268 35293 35377 35288
+ 35291 35299
+ 16129 142
+ 35380 32694
= 35381 1
+ 64 127
+ 1 35383
+ 16124 35384
+ 30611 142
+ 5 35386
+ 16129 35387
= 35388 1
+ 16124 35383
+ 1 35390
+ 16129 35386
+ 5 35392
= 35393 8
+ 16129 30629
+ 30611 16130
= 35395 35396
spec 32875 64 32876
spec 35397 127 35398
refl 35391
law 35400
subst 35394 35390 35292 35399 35401
spec 32875 1 32876
spec 31889 35383 35403
subst 35389 35391 35293 35402 35404
+ 127 35299
+ 16124 35406
+ 142 32694
+ 16129 35408
= 35409 16130
= 35408 1
+ 127 64
+ 1 35412
+ 142 30611
+ 5 35414
= 35415 8
spec 10540 64 10541
refl 35413
law 35418
subst 35416 35412 35383 35417 35419
spec 30382 64 30383
subst 35411 35413 35384 35420 35421
refl 35407
law 35423
subst 35410 35406 35384 35422 35424
+ 35380 1
+ 16129 143
= 35426 35427
+ 30725 5
+ 35429 1
= 35430 32871
all 35431
spec 23 16124 2443
spec 35432 127 35433
spec 35428 35299 35434
subst 35382 35407 35385 35425 35435
subst 35382 35385 35293 35405 35436
+ 35291 33614
+ 35380 34313
= 35439 35426
= 34313 1
= 34313 59
subst 35442 6 11193 12062 35244
subst 35441 35306 35299 35356 35443
refl 35438
law 35445
subst 35440 33614 35299 35444 35446
= 35266 35253
= 35265 1
= 35265 14344
subst 35450 6 11193 12062 35283
subst 35449 35307 35291 35341 35451
refl 35250
law 35453
subst 35448 35191 35291 35452 35454
subst 35267 35438 35379 35447 35455
subst 35267 35379 35293 35437 35456
subst 35267 35293 35268 35378 35457
subst 35267 35268 35251 35290 35458
mp 35252 35264 35459
mp 35224 35249 35460
mp 28840 2443 35461
intro 35462
gen 35463
mp 131 2443 35464
intro 35465
dne 35466
intro 35467
intro 35468
gen 35469
gen 35470
gen 35471
mp 242 35223 35472
intro 35473
+ 5 208
= 35475 0
= 208 0
imp 35476 35477
imp 232 35478
all 35479
= 15896 0
imp 35481 17221
ind 232
mp 35482 35483 17237
= 9 0
nz 8
law 35486
s 18
= 35488 1
+ 17 6
= 1 35490
addS 5 1
law 35492
refl 35475
law 35494
subst 35491 35475 9 35493 35495
subst 35489 35475 0 2443 35496
mp 35485 35487 35497
intro 35498
dne 35499
intro 35500
intro 35501
gen 35502
mp 35480 35484 35503
gen 35504
mp 234 35474 35505
intro 35506
spec 9920 1 9921
spec 10471 5 35508
spec 28420 1 28421
mp 123 35510 2443
mp 202 35511 2443
mp 201 35509 35512
mp 219 35513 2443
mp 28084 28085 35514
intro 35515
dne 35516
intro 35517
intro 35518
gen 35519
gen 35520
mp 230 35507 35521
intro 35522
mp 207 33929 2443
spec 2116 1 2443
+ 340 5
= 35526 1
subst 13868 150 17 2443 14133
subst 422 17 150 35528 4747
= 35526 143
+ 51 12686
+ 127 208
+ 142 6
= 1 35533
= 35533 1
+ 127 577
+ 142 11193
= 35537 1
+ 51 128
+ 51 12756
= 35540 577
refl 35539
law 35542
subst 35541 128 12686 35374 35543
+ 142 577
+ 51 143
= 35545 35546
spec 30372 51 30373
spec 35547 1 35548
subst 35538 35539 35531 35544 35549
= 35533 143
refl 35532
law 35552
subst 35551 208 577 32474 35553
subst 35535 35536 35531 35550 35554
subst 35534 35532 35531 35555 35553
+ 10535 1
+ 10002 5
= 35558 1
+ 10002 1
= 35560 35546
spec 11981 127 11982
spec 35561 1 35562
subst 35559 35539 35531 35544 35563
= 35526 13
refl 360
law 35566
subst 35565 359 10535 10567 35567
subst 35527 35557 35531 35564 35568
subst 35527 35531 35532 35556 35569
subst 35530 208 5 17279 35570
subst 35527 150 17 35529 35571
mp 10466 35525 35572
intro 35573
mp 2118 2443 35574
intro 35575
gen 35576
mp 211 35524 35577
intro 35578
dne 35579
mp 10469 2443 35580
intro 35581
= 127 128
subst 35583 0 1 17104 13678
subst 1768 25 5 2443 35584
mp 37 2443 35585
intro 35586
dne 35587
mp 10469 2443 35588
intro 35589
mp 207 35582 35590
intro 35591
dne 35592
mp 10469 2443 35593
intro 35594
gen 35595
mp 122 2443 35596
intro 35597
dne 35598
intro 35599
intro 35600
gen 35601
gen 35602
mp 226 35523 35603
intro 35604
= 8 183
imp 35606 89
all 35607
imp 35608 89
imp 2140 35609
all 35610
imp 221 35611
all 35612
imp 112 89
imp 35614 1795
all 35615
ind 221
mp 112 2443 3343
intro 35618
dne 35619
intro 35620
gen 35621
mp 35616 35617 35622
= 25 359
imp 35624 89
all 35625
imp 35626 89
spec 190 1 2443
spec 189 17 35628
spec 35186 1 2443
imp 989 16786
spec 190 17 2443
spec 35631 1 35632
mp 136 35633 2443
subst 3934 208 5 17279 35634
mp 10469 2443 35635
intro 35636
mp 633 35630 35637
mp 625 35629 35638
subst 34300 208 5 17279 35639
mp 35627 2443 35640
intro 35641
gen 35642
mp 211 35524 35643
intro 35644
dne 35645
mp 35609 2443 35646
intro 35647
spec 112 6 2443
subst 34234 0 1 17104 35649
mp 35609 2443 35650
intro 35651
mp 207 35648 35652
intro 35653
dne 35654
intro 35655
gen 35656
intro 35657
gen 35658
mp 35613 35623 35659
mp 222 35605 35660
intro 35661
imp 35477 89
imp 10481 89
all 35664
imp 35665 89
imp 35663 35666
imp 213 35667
all 35668
imp 17221 89
= 0 208
imp 35671 89
all 35672
imp 35673 89
imp 35670 35674
ind 213
mp 17221 2443 3346
intro 35677
dne 35678
intro 35679
mp 35675 35676 35680
= 208 208
spec 35664 1 2443
mp 35682 35683 10483
intro 35684
intro 35685
intro 35686
gen 35687
mp 35669 35681 35688
mp 214 35662 35689
intro 35690
mp 201 35509 2443
spec 125 1 2443
spec 124 5 35693
mp 2042 35694 10898
mp 219 35692 35695
mp 28084 28085 35696
intro 35697
intro 35698
gen 35699
gen 35700
mp 205 35691 35701
intro 35702
nz 1
law 35704
= 35475 12046
+ 1 6
= 35707 15896
= 6 0
imp 35708 35709
+ 1 183
= 35711 13
= 183 5
imp 35712 35713
all 35714
spec 46 208 2443
spec 35715 0 35716
spec 35710 5 35717
= 35490 1
subst 32437 5 12046 12806 2443
+ 17 11193
= 35721 1
spec 11965 1 11971
subst 35722 11979 32434 32444 35723
= 35490 25
subst 35725 208 577 32474 35495
subst 35719 31411 32434 35724 35726
subst 35719 32434 7 32452 35727
subst 35719 7 12046 35720 35728
mp 35706 35718 35729
mp 35477 35705 35730
mp 89 2443 35731
intro 35732
gen 35733
mp 194 2443 35734
intro 35735
dne 35736
intro 35737
gen 35738
mp 197 35703 35739
intro 35740
spec 16816 1 2443
= 14448 208
= 1 150
subst 35744 25 5 2443 13666
subst 2022 5 25 35745 4752
= 14448 1
+ 51 42
= 1 13512
+ 42 51
+ 5 127
+ 35751 51
= 35752 1
+ 1 11952
spec 31412 17 31414
+ 1 12043
+ 5 10538
= 35757 8
refl 35756
law 35759
subst 35758 12043 11952 12689 35760
+ 35751 1
= 35762 11967
spec 22 17 29956
spec 35763 51 35764
subst 35753 35756 35754 35761 35765
subst 35753 35754 35748 35755 35766
s 42
= 1 35752
+ 42 0
s 35770
+ 35751 0
s 35772
= 35773 208
add0 42
law 35775
refl 35771
law 35777
subst 35774 35770 42 35776 35778
addS 42 0
law 35780
subst 35753 35771 35768 35779 35781
refl 35750
law 35783
subst 35769 35750 35768 35782 35784
spec 12687 1 12688
subst 13559 25 42 35786 13561
subst 13555 35768 35750 35785 35787
subst 13555 35750 35748 35767 35788
subst 35749 13550 35748 35789 13561
+ 10535 5
= 35791 1
+ 51 150
= 35793 577
refl 11964
law 35795
subst 35794 25 42 35786 35796
= 35557 35539
spec 11981 17 11982
spec 35798 1 35799
subst 35792 11964 35748 35797 35800
= 14448 13
refl 184
law 35803
subst 35802 183 11952 12712 35804
subst 35747 11976 35748 35801 35805
subst 35747 35748 13550 35790 35806
subst 35743 25 5 35746 35807
mp 185 35742 35808
intro 35809
mp 16818 2443 35810
intro 35811
gen 35812
mp 122 2443 35813
intro 35814
dne 35815
intro 35816
gen 35817
gen 35818
mp 191 35741 35819
intro 35820
spec 145 1 2443
+ 128 5
= 35823 18
= 18314 128
= 12756 127
imp 35825 35826
= 27528 8
= 27527 5
imp 35828 35829
all 35830
spec 40 128 2443
spec 35831 17 35832
spec 35827 5 35833
+ 12756 17
= 35835 1
+ 1 35751
+ 148 5
= 1 35838
= 35838 1
+ 17 142
+ 35841 5
= 35842 1
+ 5 12686
spec 32 127 30231
+ 17 12756
= 35846 25
refl 11967
law 35848
subst 35847 128 12686 35374 35849
+ 35841 1
+ 17 143
= 35851 35852
spec 12095 127 12096
spec 35853 1 35854
subst 35843 11967 35844 35850 35855
subst 35843 35844 35837 35845 35856
= 35838 13
spec 10540 5 10541
refl 174
law 35860
subst 35858 150 35751 35859 35861
subst 35840 35762 35837 35857 35862
subst 35839 174 35837 35863 35861
+ 12686 5
+ 35296 17
= 35866 1
+ 1 150
+ 5 148
= 35869 8
refl 35868
law 35871
subst 35870 150 35751 35859 35872
+ 35296 1
= 35874 30381
spec 22 127 29956
spec 35875 5 35876
subst 35867 35868 35837 35873 35877
= 35835 42
refl 35823
law 35880
subst 35879 128 12686 35374 35881
subst 35836 35865 35837 35878 35882
subst 35836 35837 174 35864 35883
subst 35836 174 18 2443 35884
mp 35824 35834 35885
mp 129 35822 35886
intro 35887
mp 147 2443 35888
intro 35889
gen 35890
mp 177 2443 35891
intro 35892
dne 35893
intro 35894
gen 35895
gen 35896
gen 35897
mp 182 35821 35898
intro 35899
= 16217 161
imp 35901 89
all 35902
imp 35903 89
= 16229 16056
imp 35905 89
all 35906
imp 35907 89
+ 16124 14344
+ 16056 35909
= 35910 161
spec 35906 35909 2443
+ 16129 64
+ 16075 35913
= 35914 16963
= 1 29805
refl 834
law 35917
subst 35916 834 142 2443 35918
subst 9356 142 834 35919 9358
* 29805 5
+ 16129 35921
+ 16075 35922
* 29805 1
= 35923 35924
= 1 12756
refl 128
law 35927
subst 35926 128 17 2443 35928
subst 422 17 128 35929 4747
= 35923 1
+ 16124 30725
+ 16988 35932
+ 64 35933
* 834 128
* 29805 12756
= 1 35936
= 35936 1
+ 5 248
* 35939 12686
+ 17 255
* 35941 35296
= 35942 1
+ 64 16124
+ 16988 30725
+ 35944 35945
+ 30611 16129
* 142 255
+ 29860 35948
+ 35947 35949
= 35950 1
+ 16124 35945
+ 64 35952
+ 16129 35949
+ 30611 35954
= 35955 30629
+ 16129 29887
+ 29860 16130
= 35957 35958
spec 32875 16988 32876
spec 35959 30725 35960
refl 35953
law 35962
subst 35956 35952 35933 35961 35963
+ 35947 1
= 35965 35396
spec 30745 16124 30746
spec 35966 35945 35967
subst 35951 35953 35934 35964 35968
* 5 12686
* 248 12686
+ 35970 35971
* 17 35296
* 255 35296
+ 35973 35974
= 35975 1
+ 35944 35971
+ 35947 35974
= 35978 35965
= 35974 1
+ 14352 16056
+ 14383 16075
= 35982 1
+ 16988 16056
+ 29860 16075
= 35985 29887
spec 30445 127 30446
refl 35984
law 35988
subst 35986 16056 30725 35987 35989
+ 1 16075
= 35982 35991
refl 35981
law 35993
subst 35992 14352 16988 30447 35994
subst 35983 35984 35945 35990 35995
spec 18565 1 18566
spec 14386 127 35997
subst 35980 35981 35945 35996 35998
refl 35977
law 36000
subst 35979 35971 35945 35999 36001
+ 1 35974
= 35975 36003
= 35973 1
+ 59 16124
+ 69 16129
= 36007 16131
refl 36006
law 36009
subst 36008 59 64 31943 36010
spec 30021 1 30022
spec 72 127 36012
subst 36005 36006 35944 36011 36013
refl 35972
law 36015
subst 36004 35970 35944 36014 36016
subst 35976 35977 35946 36002 36017
* 35941 1
+ 70 14384
= 36019 36020
* 150 1
+ 599 59
= 36022 36023
all 36024
spec 80 5 2443
spec 36025 248 36026
spec 36021 12686 36027
subst 35943 35972 35946 36018 36028
subst 35943 35946 35934 35969 36029
* 35939 128
* 35941 12756
= 36032 36019
refl 36031
law 36034
subst 36033 128 12686 35374 36035
* 1 12756
= 35936 36037
spec 11008 5 11009
refl 35935
law 36040
subst 36038 834 35939 36039 36041
subst 35938 36031 35940 36036 36042
subst 35938 35940 35934 36030 36043
subst 35937 35935 35934 36044 36041
+ 16988 16124
+ 64 36046
+ 30725 36047
+ 29860 16129
+ 30611 36049
+ 35948 36050
= 36051 1
+ 30725 36046
+ 64 36053
+ 35948 36049
+ 30611 36055
= 36056 30629
= 36055 1
+ 30725 16124
+ 16988 36059
+ 35948 16129
+ 29860 36061
= 36062 29887
+ 35948 1
+ 1 35948
= 36064 36065
spec 15 30725 2443
spec 36066 16124 36067
refl 36060
law 36069
subst 36063 36059 35932 36068 36070
+ 35948 29887
+ 29860 36064
= 36072 36073
* 248 295
+ 36075 8
+ 36075 1
+ 5 36077
= 36076 36078
all 36079
spec 34 30725 2443
spec 36080 16988 36081
spec 36074 16124 36082
subst 36058 36060 35933 36071 36083
refl 36054
law 36085
subst 36057 36053 35933 36084 36086
+ 35948 30629
+ 30611 36064
= 36088 36089
spec 36080 64 36081
spec 36090 36046 36091
subst 36052 36054 35934 36087 36092
* 834 1
+ 16124 36094
+ 30725 36095
+ 35948 35922
= 36097 36064
= 35922 1
+ 64 16988
+ 16124 36100
+ 30611 29860
+ 16129 36102
= 36103 1
+ 16124 16988
+ 64 36105
+ 16129 29860
+ 30611 36107
= 36108 30629
spec 16132 16988 16133
refl 36106
law 36111
subst 36109 36105 36046 36110 36112
spec 35397 16988 35398
subst 36104 36106 36047 36113 36114
= 35922 16130
= 35921 1
* 35939 1
* 35941 5
= 36119 1
+ 59 14352
+ 69 14383
= 36122 1
+ 64 14352
+ 30611 14383
= 36125 30629
refl 36124
law 36127
subst 36126 14352 16988 30447 36128
= 36122 18535
refl 36121
law 36131
subst 36130 59 64 31943 36132
subst 36123 36124 36100 36129 36133
spec 36021 1 36027
subst 36120 36121 36100 36134 36135
= 35921 64
refl 36094
law 36138
subst 36137 834 35939 36039 36139
subst 36117 36118 36100 36136 36140
refl 36095
law 36142
subst 36116 36094 36100 36141 36143
subst 36099 36101 36047 36115 36144
refl 36096
law 36146
subst 36098 36095 36047 36145 36147
+ 1 35922
= 35923 36149
+ 16056 36095
refl 36151
law 36152
subst 36150 16056 30725 35987 36153
subst 35931 36096 36048 36148 36154
subst 35931 36048 35934 36093 36155
subst 35931 35934 35935 36045 36156
subst 35925 128 17 35930 36157
subst 35915 834 142 35920 36158
mp 35911 35912 36159
intro 36160
mp 35908 2443 36161
intro 36162
gen 36163
mp 131 2443 36164
intro 36165
dne 36166
mp 35904 2443 36167
intro 36168
gen 36169
mp 146 2443 36170
intro 36171
dne 36172
intro 36173
intro 36174
gen 36175
gen 36176
gen 36177
gen 36178
mp 173 35900 36179
intro 36180
+ 4010 1
= 36182 148
imp 36183 89
all 36184
imp 36185 89
+ 14032 1
= 36187 4010
imp 36188 89
all 36189
imp 36190 89
+ 4010 8
= 36192 148
spec 36189 8 2443
+ 14032 18
= 36195 12686
+ 29805 1
= 36195 36197
= 36195 1
+ 127 248
+ 5 36200
+ 1 36201
+ 834 128
+ 29805 12756
= 1 36204
= 36204 1
+ 35939 12686
+ 35941 35296
= 36208 1
+ 1 36200
+ 5 36210
spec 32 36200 30231
+ 248 12686
+ 5 36213
+ 255 35296
+ 17 36215
= 36216 25
= 36215 1
+ 1 4010
+ 5 14032
= 36220 8
spec 11008 127 11009
refl 36219
law 36223
subst 36221 4010 36200 36222 36224
+ 255 8
+ 5 10086
= 36226 36227
spec 11148 1 11149
spec 36228 127 36229
subst 36218 36219 36210 36225 36230
refl 36214
law 36232
subst 36217 36213 36210 36231 36233
+ 35941 1
+ 17 10086
= 36235 36236
spec 12095 248 12096
spec 36237 12686 36238
subst 36209 36214 36211 36234 36239
subst 36209 36211 36202 36212 36240
+ 35939 128
+ 35941 12756
= 36243 36235
refl 36242
law 36245
subst 36244 128 12686 35374 36246
+ 1 12756
= 36204 36248
refl 36203
law 36250
subst 36249 834 35939 36039 36251
subst 36206 36242 36207 36247 36252
subst 36206 36207 36202 36241 36253
subst 36205 36203 36202 36254 36251
+ 36200 13
+ 142 255
+ 36257 12573
= 36258 1
+ 1 35939
+ 127 36260
+ 5 35941
+ 142 36262
= 36263 1
+ 127 35939
+ 1 36265
+ 142 35941
+ 5 36267
= 36268 8
+ 142 25
= 36270 35852
spec 30372 5 30373
spec 36271 248 36272
refl 36266
law 36274
subst 36269 36265 36201 36273 36275
spec 30382 35939 30383
subst 36264 36266 36202 36276 36277
+ 248 13
+ 127 36279
+ 255 12573
+ 142 36281
= 36282 143
= 36281 1
+ 1 834
+ 5 29805
= 36286 8
refl 36285
law 36288
subst 36287 834 35939 36039 36289
spec 36228 5 36229
subst 36284 36285 36260 36290 36291
refl 36280
law 36293
subst 36283 36279 36260 36292 36294
+ 36257 1
+ 142 10086
= 36296 36297
= 18324 30369
all 36299
spec 23 127 2443
spec 36300 248 36301
spec 36298 13 36302
subst 36259 36280 36261 36295 36303
subst 36259 36261 36202 36278 36304
+ 36200 8
+ 36257 18
= 36307 36296
refl 36306
law 36309
subst 36308 8 13 12632 36310
+ 1 18
= 36195 36312
refl 36192
law 36314
subst 36313 4010 36200 36222 36315
subst 36199 36306 36256 36311 36316
subst 36199 36256 36202 36305 36317
subst 36199 36202 36203 36255 36318
subst 36198 128 17 35930 36319
subst 36196 834 142 35920 36320
mp 36193 36194 36321
intro 36322
mp 36191 2443 36323
intro 36324
gen 36325
mp 131 2443 36326
intro 36327
dne 36328
mp 36186 2443 36329
intro 36330
gen 36331
mp 146 2443 36332
intro 36333
dne 36334
intro 36335
intro 36336
gen 36337
gen 36338
gen 36339
gen 36340
mp 160 36181 36341
intro 36342
= 30380 17
spec 16804 8 2443
+ 248 18
= 36346 1
= 36346 13
= 1 27527
subst 36349 12756 127 2443 27672
subst 4759 127 12756 36350 4761
+ 1 35296
+ 27527 5
= 1 36353
= 36353 1
+ 27853 5
= 36356 1
+ 5 10539
spec 32 142 30231
+ 17 834
= 36360 25
spec 10008 1 10009
refl 30381
law 36363
subst 36361 143 10539 36362 36364
+ 27853 1
+ 17 10006
= 36366 36367
spec 12095 142 12096
spec 36368 1 36369
subst 36357 30381 36358 36365 36370
subst 36357 36358 36352 36359 36371
= 36353 13
spec 10008 5 10009
refl 18314
law 36375
subst 36373 12756 35296 36374 36376
subst 36355 35874 36352 36372 36377
subst 36354 18314 36352 36378 36376
+ 142 13
+ 248 12573
= 36381 1
+ 5 27527
= 36383 8
refl 36248
law 36385
subst 36384 12756 35296 36374 36386
all 36228
spec 34 142 2443
spec 36388 1 36389
spec 30371 5 36390
subst 36382 36248 36352 36387 36391
= 36346 10006
refl 30380
law 36394
subst 36393 8 13 12632 36395
subst 36347 36380 36352 36392 36396
subst 36347 36352 18314 36379 36397
subst 36348 12756 127 36351 36398
subst 36347 128 17 35930 36399
mp 36344 36345 36400
intro 36401
mp 16806 2443 36402
intro 36403
gen 36404
mp 131 2443 36405
intro 36406
dne 36407
mp 13450 2443 36408
intro 36409
gen 36410
mp 131 2443 36411
intro 36412
dne 36413
intro 36414
intro 36415
gen 36416
gen 36417
gen 36418
mp 141 36343 36419
intro 36420
= 12046 1
spec 121 0 2443
= 12048 1
subst 36424 5 1 2443 12052
mp 36422 36423 36425
intro 36426
intro 36427
gen 36428
gen 36429
mp 126 36421 36430
intro 36431
= 11169 208
spec 115 51 2443
= 1 6
subst 36435 208 577 32474 10483
subst 32460 577 208 36436 32458
mp 36433 36434 36437
intro 36438
gen 36439
mp 118 36432 36440
intro 36441
spec 110 1 2443
mp 3 36443 16494
intro 36444
gen 36445
mp 113 36442 36446
intro 36447
= 15896 1
spec 105 0 2443
mp 36449 36450 32464
intro 36451
gen 36452
mp 108 36448 36453
intro 36454
= 15415 0
spec 100 0 2443
mul0 1
law 36458
mp 36456 36457 36459
intro 36460
gen 36461
mp 103 36455 36462
intro 36463
spec 95 1 2443
mp 56 36465 30520
intro 36466
gen 36467
mp 98 36464 36468
intro 36469
spec 90 51 2443
mp 53 36471 30065
intro 36472
gen 36473
mp 93 36470 36474
intro 36475
* 69 208
* 17 236
= 36477 36478
imp 84 36479
all 36480
* 59 0
* 5 15415
= 36482 36483
ind 84
* 69 0
= 36486 1
= 21795 70
= 1 17223
refl 15415
law 36490
subst 36489 15415 0 36459 36491
refl 17223
law 36493
subst 36488 0 15415 36492 36494
= 1 21795
mul0 5
law 36497
subst 36496 17223 0 36498 36494
subst 3337 17223 36483 36495 36499
mul0 59
law 36501
subst 36487 0 36483 36500 36502
mp 36484 36485 36503
* 708 6
= 36505 1
+ 82 69
* 708 5
+ 36508 708
= 36509 1
+ 83 69
+ 33097 708
= 36512 1
+ 59 5
* 17 36514
+ 69 17
* 127 36516
= 36517 599
= 1 35271
mulS 5 1
law 36520
refl 236
law 36522
subst 36519 236 36514 36521 36523
refl 36515
law 36525
subst 36518 36514 236 36524 36526
= 1 36517
* 127 1956
+ 33097 599
= 36529 36530
spec 30809 59 30810
spec 36531 5 36532
subst 36528 36515 36511 36533 36526
subst 36513 36515 36478 36527 36534
= 36509 32239
refl 36507
law 36537
subst 36536 82 83 2443 36538
subst 36510 36511 36478 36535 36539
mulS 69 1
law 36541
subst 36506 36507 36478 36540 36542
intro 36543
gen 36544
mp 36481 36504 36545
gen 36546
gen 36547
mp 87 36476 36548
intro 36549
* 3977 5
= 36551 1
* 1 18
* 5 3977
= 36554 1
+ 12151 64
+ 16124 30611
= 36557 1
+ 70 64
+ 163 30611
= 36560 17167
spec 66 1 2443
spec 65 5 36562
refl 36559
law 36564
subst 36561 64 59 36563 36565
= 36557 35350
spec 65 17 36562
refl 36556
law 36569
subst 36567 12151 70 36568 36570
subst 36558 36559 77 36566 36571
* 5 128
+ 16124 59
= 36573 36574
spec 73 17 30057
spec 36575 5 36576
subst 36555 36556 77 36572 36577
* 3977 1
* 1 3977
= 36579 36580
spec 66 18 2443
spec 36581 1 36582
subst 36552 36553 77 36578 36583
gen 36584
gen 36585
gen 36586
mp 81 36550 36587
intro 36588
* 17 35475
+ 69 235
= 36590 36591
imp 72 36592
all 36593
* 5 15896
+ 59 17223
= 36595 36596
ind 72
* 17 12046
= 36599 1
= 69 1
+ 59 0
+ 69 0
= 36603 1956
refl 36602
law 36605
subst 36604 0 17223 36499 36606
= 1 36603
add0 59
law 36609
subst 36608 36602 59 36610 36606
subst 36601 36602 36596 36607 36611
= 36599 70
refl 36595
law 36614
subst 36613 15896 1 32464 36615
subst 36600 59 36596 36612 36616
mp 36597 36598 36617
* 127 35490
= 36619 1
* 17 9
* 127 35488
= 36622 1
+ 68 17
* 127 18
+ 36625 127
= 36626 1
+ 71 17
+ 708 163
+ 36629 127
= 36630 1
+ 70 17
+ 69 36632
+ 163 127
+ 708 36634
= 36635 1977
mulS 17 1
law 36637
subst 35192 235 36632 36638 35194
refl 36633
law 36640
subst 36636 36632 235 36639 36641
+ 36629 1
+ 708 17167
= 36643 36644
+ 16551 1
+ 2073 8
= 36646 36647
all 36648
spec 23 69 2443
spec 36649 70 36650
spec 36645 17 36651
subst 36631 36633 36591 36642 36652
= 36626 12686
refl 36624
law 36655
subst 36654 68 71 2443 36656
subst 36627 36628 36591 36653 36657
mulS 17 8
law 36659
subst 36623 36624 36591 36658 36660
= 36619 599
refl 36590
law 36663
subst 36662 35475 9 35493 36664
subst 36620 36621 36591 36661 36665
intro 36666
gen 36667
mp 36594 36618 36668
gen 36669
gen 36670
mp 75 36589 36671
intro 36672
= 236 33947
imp 65 36674
all 36675
= 15415 48
ind 65
= 17223 1
subst 21740 48 0 21739 21742
subst 36679 0 48 36680 36459
mp 36677 36678 36681
= 35271 1
= 36516 1
+ 64 5
* 6 17
= 1 36686
spec 62 1 2443
spec 61 5 36688
refl 33947
law 36690
subst 36687 33947 36685 36689 36691
= 36516 42
refl 36514
law 36694
subst 36693 59 64 2443 36695
subst 36684 36685 33947 36692 36696
subst 36683 36514 33947 36697 36521
intro 36698
gen 36699
mp 36676 36682 36700
gen 36701
mp 67 36673 36702
intro 36703
* 6 208
+ 236 208
= 36705 36706
imp 61 36707
all 36708
+ 15415 0
= 34058 36710
ind 61
= 34062 1
+ 17223 0
= 1 36714
add0 15415
law 36716
refl 36710
law 36718
subst 36715 36710 15415 36717 36719
subst 3337 15415 36710 36720 36492
subst 36713 0 36710 36721 34066
mp 36711 36712 36722
* 183 6
= 36724 1
+ 16831 183
= 36726 1
+ 60 6
+ 69 5
+ 36729 183
= 36730 1
+ 60 5
s 36732
+ 36729 17
s 36734
= 36735 1
+ 36514 1
s 36737
+ 36516 5
s 36739
= 36740 1
+ 36514 208
+ 36516 6
= 36743 35707
refl 36742
law 36745
subst 36744 36514 236 36524 36746
= 1 36743
addS 36514 1
law 36749
subst 36748 36742 36738 36750 36746
subst 36741 36742 36706 36747 36751
= 36735 208
+ 36729 1
+ 1956 5
= 36754 36755
+ 804 1
+ 1977 5
= 36757 36758
all 36759
spec 29 59 2443
spec 36760 1 36761
spec 36756 5 36762
refl 36733
law 36764
subst 36753 36732 36737 36763 36765
subst 36736 36738 36706 36752 36766
addS 60 5
law 36768
subst 36731 36733 36706 36767 36769
= 36726 35711
subst 36771 58 60 2443 34188
subst 36727 36728 36706 36770 36772
mulS 6 1
law 36774
subst 36725 34186 36706 36773 36775
intro 36776
gen 36777
mp 36709 36723 36778
gen 36779
mp 63 36704 36780
intro 36781
* 51 208
= 36783 208
imp 56 36784
all 36785
* 51 0
= 36787 0
ind 56
mul0 51
law 36790
mp 36788 36789 36791
* 51 6
= 36793 1
+ 55 51
+ 280 51
= 36796 1
+ 55 0
s 36798
+ 280 0
s 36800
= 36801 1
s 55
= 281 208
refl 36803
law 36805
subst 36804 55 1 2443 36806
= 36801 208
add0 55
law 36809
refl 36799
law 36811
subst 36808 36798 55 36810 36812
subst 36802 36803 208 36807 36813
addS 55 0
law 36815
subst 36797 36799 208 36814 36816
mulS 51 1
law 36818
subst 36794 36795 208 36817 36819
intro 36820
gen 36821
mp 36786 36792 36822
mp 57 36782 36823
intro 36824
+ 15415 1
+ 17223 5
= 36827 1
= 36827 13
refl 36826
law 36830
subst 36829 15415 0 36459 36831
subst 36828 2 1 16494 36832
mulS 1 0
law 36834
subst 14294 36826 1 36833 36835
gen 36836
mp 54 36825 36837
intro 36838
* 0 208
= 36840 0
imp 49 36841
all 36842
* 0 0
= 36844 0
ind 49
mul0 0
law 36847
mp 36845 36846 36848
* 0 6
= 36850 1
+ 48 0
+ 16497 0
= 36853 1
add0 48
law 36855
subst 36854 48 0 2443 36856
mulS 0 1
law 36858
subst 36851 36852 0 36857 36859
intro 36860
gen 36861
mp 36843 36849 36862
mp 50 36839 36863
intro 36864
= 128 25
imp 36866 28840
= 143 8
imp 36868 1756
all 36869
spec 40 17 2443
spec 36870 5 36871
spec 36867 1 36872
= 150 1
= 35751 1
spec 14 5 32457
subst 36875 13 8 36876 2443
subst 36874 42 8 36877 35786
mp 36 36873 36878
intro 36879
gen 36880
gen 36881
gen 36882
mp 47 36865 36883
intro 36884
+ 17 208
= 36886 35475
imp 36887 37
imp 38 36888
all 36889
= 12046 15896
imp 36891 119
ind 38
subst 36424 15896 1 32464 2443
subst 2090 12046 1 36894 12806
intro 36895
mp 36892 36893 36896
= 13550 9
inj 25 8
law 36899
+ 127 6
= 36901 1
subst 36902 35475 9 35493 2443
= 1 36901
addS 17 1
law 36905
refl 36886
law 36907
subst 36904 36886 13550 36906 36908
subst 13555 36886 9 36903 36909
mp 36898 36900 36910
mp 36 2443 36911
intro 36912
intro 36913
gen 36914
mp 36890 36897 36915
gen 36916
gen 36917
mp 41 36885 36918
intro 36919
+ 127 18
= 36921 1
+ 3977 5
= 36923 1
+ 12573 1
= 12716 30656
spec 12095 17 12096
spec 36926 1 36927
= 36923 13
refl 19
law 36930
subst 36929 18 12573 12776 36931
subst 36924 36925 31 36928 36932
= 1 36923
= 12640 30655
spec 30679 5 30680
spec 36935 1 36936
subst 36934 19 20 36937 36931
subst 36922 19 31 36933 36938
gen 36939
gen 36940
gen 36941
mp 35 36920 36942
intro 36943
+ 17 13
+ 150 17
= 1 36946
spec 30679 1 30680
spec 12094 5 36948
refl 26
law 36950
subst 36947 26 36945 36949 36951
= 36921 128
refl 20
law 36954
subst 36953 8 13 12632 36955
subst 36922 36945 26 36952 36956
subst 36924 20 26 36957 36937
gen 36958
gen 36959
gen 36960
mp 30 36944 36961
intro 36962
+ 18 208
+ 17 35475
= 36964 36965
imp 21 36966
all 36967
+ 8 0
+ 5 15896
= 36969 36970
ind 21
+ 18 0
= 36973 1
= 18 25
= 1 12046
refl 15896
law 36977
subst 36976 15896 1 32464 36978
subst 36975 1 15896 36979 12422
add0 8
law 36981
subst 36974 8 36970 36980 36982
mp 36971 36972 36983
+ 3977 6
= 36985 1
s 19
s 36923
= 36988 1
s 20
s 36921
= 36991 1
+ 17 9
+ 127 35488
= 36994 128
refl 36993
law 36996
subst 36995 9 35475 35496 36997
= 1 36994
addS 17 8
law 37000
subst 36999 36993 36990 37001 36997
subst 36992 36993 36965 36998 37002
= 36988 208
refl 36987
law 37005
subst 37004 19 20 2443 37006
subst 36989 36990 36965 37003 37007
addS 18 1
law 37009
subst 36986 36987 36965 37008 37010
intro 37011
gen 37012
mp 36968 36984 37013
gen 37014
gen 37015
mp 24 36963 37016
intro 37017
= 35475 32429
imp 14 37019
all 37020
= 15896 2
ind 14
= 1 13591
refl 2
law 37025
subst 37024 2 1 16494 37026
subst 36422 1 2 37027 32464
mp 37022 37023 37028
= 1 32432
spec 11 1 2443
spec 10 5 37031
subst 37030 32429 12621 37032 32476
= 35488 208
refl 9
law 37035
subst 37034 8 13 2443 37036
subst 35489 12621 32429 37033 37037
subst 35719 9 32429 37038 35493
intro 37039
gen 37040
mp 37021 37029 37041
gen 37042
mp 16 37018 37043
intro 37044
+ 6 208
s 35475
= 37046 37047
imp 10 37048
all 37049
+ 208 0
= 37051 32461
ind 10
+ 6 0
= 37054 1
subst 10481 1 15896 36979 10483
add0 208
law 37057
subst 37055 208 32461 37056 37058
mp 37052 37053 37059
+ 183 6
= 37061 1
s 7
s 32435
= 37064 1
s 9
s 35488
= 37067 208
refl 37066
law 37069
subst 37068 9 35475 35496 37070
= 37064 208
refl 37063
law 37073
subst 37072 7 9 2443 37074
subst 37065 37066 37047 37071 37075
addS 6 1
law 37077
subst 37062 37063 37047 37076 37078
intro 37079
gen 37080
mp 37050 37060 37081
gen 37082
mp 12 37045 37083
intro 37084
+ 0 208
= 37086 208
imp 3 37087
all 37088
+ 0 0
= 37090 0
ind 3
add0 0
law 37093
mp 37091 37092 37094
+ 0 6
= 37096 1
s 2
= 13592 208
refl 37098
law 37100
subst 37099 2 1 2443 37101
addS 0 1
law 37103
subst 37097 37098 208 37102 37104
intro 37105
gen 37106
mp 37089 37095 37107
mp 4 37085 37108"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 7
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 7
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 2
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 5
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 6
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 2
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 7
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 5
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 9
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 2
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 5
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take Peanis.Theory.pa part14.rest 3
theorem result15 : part15.passed := by decide +kernel
noncomputable def part16 := take Peanis.Theory.pa part15.rest 1
theorem result16 : part16.passed := by decide +kernel
noncomputable def part17 := take Peanis.Theory.pa part16.rest 1
theorem result17 : part17.passed := by decide +kernel
noncomputable def part18 := take Peanis.Theory.pa part17.rest 2
theorem result18 : part18.passed := by decide +kernel
noncomputable def part19 := take Peanis.Theory.pa part18.rest 1
theorem result19 : part19.passed := by decide +kernel
noncomputable def part20 := take Peanis.Theory.pa part19.rest 1
theorem result20 : part20.passed := by decide +kernel
noncomputable def part21 := take Peanis.Theory.pa part20.rest 1
theorem result21 : part21.passed := by decide +kernel
noncomputable def part22 := take Peanis.Theory.pa part21.rest 1
theorem result22 : part22.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part22.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 7 result2
    (link Peanis.Theory.pa target part2.rest 7 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 2 result6
    (link Peanis.Theory.pa target part6.rest 5 result7
    (link Peanis.Theory.pa target part7.rest 6 result8
    (link Peanis.Theory.pa target part8.rest 2 result9
    (link Peanis.Theory.pa target part9.rest 7 result10
    (link Peanis.Theory.pa target part10.rest 5 result11
    (link Peanis.Theory.pa target part11.rest 9 result12
    (link Peanis.Theory.pa target part12.rest 2 result13
    (link Peanis.Theory.pa target part13.rest 5 result14
    (link Peanis.Theory.pa target part14.rest 3 result15
    (link Peanis.Theory.pa target part15.rest 1 result16
    (link Peanis.Theory.pa target part16.rest 1 result17
    (link Peanis.Theory.pa target part17.rest 2 result18
    (link Peanis.Theory.pa target part18.rest 1 result19
    (link Peanis.Theory.pa target part19.rest 1 result20
    (link Peanis.Theory.pa target part20.rest 1 result21
    (link Peanis.Theory.pa target part21.rest 1 result22 bodyOk)))))))))))))))))))))))
theorem exportedNegative :
    ((((∀ n0 : Nat, (((∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n2))) → False)) → False) → (((∀ n7 : Nat, ((n1 = ((n7 * (Nat.succ ((Nat.succ 0) * n2))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n7) + n14) = n0) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n8) + n14) = (Nat.succ ((Nat.succ n7) * n2))) → False)) → False) → (((∀ n14 : Nat, ((n1 = ((n14 * (Nat.succ ((Nat.succ n7) * n2))) + n8)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n9) + n14) = (Nat.succ ((Nat.succ n7) * n4))) → False)) → False) → (((∀ n14 : Nat, ((n3 = ((n14 * (Nat.succ ((Nat.succ n7) * n4))) + n9)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n14 : Nat, ((n5 = ((n14 * (Nat.succ ((Nat.succ n7) * n6))) + n10)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n2))) → False)) → False) → (((∀ n14 : Nat, ((n1 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n2))) + n11)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n4))) → False)) → False) → (((∀ n14 : Nat, ((n3 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n4))) + n12)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n14 : Nat, ((n5 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n13)) → False)) → False) → False)) → False) → (((((n11 = ((Nat.succ (Nat.succ 0)) * n8)) → ((((n12 = n9) → ((n13 = (n9 + n10)) → False)) → False) → False)) → False) → False) → (((n11 = (((Nat.succ (Nat.succ 0)) * n8) + (Nat.succ 0))) → ((((n12 = (n9 + n10)) → ((n13 = n10) → False)) → False) → False)) → False)))))))))))))))) → (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ n0) * n2))) → False)) → False) → (((∀ n7 : Nat, ((n1 = ((n7 * (Nat.succ ((Nat.succ n0) * n2))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ n0) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ n0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n13 : Nat, ((n7 = ((n13 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n13) + n20) = n6) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n14) + n20) = (Nat.succ ((Nat.succ n13) * n8))) → False)) → False) → (((∀ n20 : Nat, ((n7 = ((n20 * (Nat.succ ((Nat.succ n13) * n8))) + n14)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n15) + n20) = (Nat.succ ((Nat.succ n13) * n10))) → False)) → False) → (((∀ n20 : Nat, ((n9 = ((n20 * (Nat.succ ((Nat.succ n13) * n10))) + n15)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n16) + n20) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n20 : Nat, ((n11 = ((n20 * (Nat.succ ((Nat.succ n13) * n12))) + n16)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n17) + n20) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n8))) → False)) → False) → (((∀ n20 : Nat, ((n7 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n8))) + n17)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n10))) → False)) → False) → (((∀ n20 : Nat, ((n9 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n10))) + n18)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n20 : Nat, ((n11 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + n19)) → False)) → False) → False)) → False) → (((((n17 = ((Nat.succ (Nat.succ 0)) * n14)) → ((((n18 = n15) → ((n19 = (n15 + n16)) → False)) → False) → False)) → False) → False) → (((n17 = (((Nat.succ (Nat.succ 0)) * n14) + (Nat.succ 0))) → ((((n18 = (n15 + n16)) → ((n19 = n16) → False)) → False) → False)) → False)))))))))))))))) → (((((((∀ n13 : Nat, ((((Nat.succ n0) + n13) = (Nat.succ ((Nat.succ n6) * n8))) → False)) → False) → (((∀ n13 : Nat, ((n7 = ((n13 * (Nat.succ ((Nat.succ n6) * n8))) + n0)) → False)) → False) → False)) → False) → (((((((∀ n13 : Nat, ((((Nat.succ n1) + n13) = (Nat.succ ((Nat.succ n6) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n6) * n10))) + n1)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n2) + n13) = (Nat.succ ((Nat.succ n6) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n6) * n12))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((n3 = ((Nat.succ (Nat.succ 0)) * n0)) → ((((n4 = n1) → ((n5 = (n1 + n2)) → False)) → False) → False)) → False) → False) → (((n3 = (((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0))) → ((((n4 = (n1 + n2)) → ((n5 = n2) → False)) → False) → False)) → False)) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n13 : Nat, ((n7 = ((n13 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n13) + n20) = n6) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n14) + n20) = (Nat.succ ((Nat.succ n13) * n8))) → False)) → False) → (((∀ n20 : Nat, ((n7 = ((n20 * (Nat.succ ((Nat.succ n13) * n8))) + n14)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n15) + n20) = (Nat.succ ((Nat.succ n13) * n10))) → False)) → False) → (((∀ n20 : Nat, ((n9 = ((n20 * (Nat.succ ((Nat.succ n13) * n10))) + n15)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n16) + n20) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n20 : Nat, ((n11 = ((n20 * (Nat.succ ((Nat.succ n13) * n12))) + n16)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n17) + n20) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n8))) → False)) → False) → (((∀ n20 : Nat, ((n7 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n8))) + n17)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n10))) → False)) → False) → (((∀ n20 : Nat, ((n9 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n10))) + n18)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n20 : Nat, ((n11 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + n19)) → False)) → False) → False)) → False) → (((((n17 = ((Nat.succ (Nat.succ 0)) * n14)) → ((((n18 = n15) → ((n19 = (n15 + n16)) → False)) → False) → False)) → False) → False) → (((n17 = (((Nat.succ (Nat.succ 0)) * n14) + (Nat.succ 0))) → ((((n18 = (n15 + n16)) → ((n19 = n16) → False)) → False) → False)) → False)))))))))))))))) → (((((((∀ n13 : Nat, ((((Nat.succ n3) + n13) = (Nat.succ ((Nat.succ n6) * n8))) → False)) → False) → (((∀ n13 : Nat, ((n7 = ((n13 * (Nat.succ ((Nat.succ n6) * n8))) + n3)) → False)) → False) → False)) → False) → (((((((∀ n13 : Nat, ((((Nat.succ n4) + n13) = (Nat.succ ((Nat.succ n6) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n6) * n10))) + n4)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n5) + n13) = (Nat.succ ((Nat.succ n6) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n6) * n12))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n10 : Nat, ((n4 = ((n10 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n10) + n17) = n3) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n11) + n17) = (Nat.succ ((Nat.succ n10) * n5))) → False)) → False) → (((∀ n17 : Nat, ((n4 = ((n17 * (Nat.succ ((Nat.succ n10) * n5))) + n11)) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n12) + n17) = (Nat.succ ((Nat.succ n10) * n7))) → False)) → False) → (((∀ n17 : Nat, ((n6 = ((n17 * (Nat.succ ((Nat.succ n10) * n7))) + n12)) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n13) + n17) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n17 : Nat, ((n8 = ((n17 * (Nat.succ ((Nat.succ n10) * n9))) + n13)) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n14) + n17) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n5))) → False)) → False) → (((∀ n17 : Nat, ((n4 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n5))) + n14)) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n7))) → False)) → False) → (((∀ n17 : Nat, ((n6 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n7))) + n15)) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n17 : Nat, ((n8 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + n16)) → False)) → False) → False)) → False) → (((((n14 = ((Nat.succ (Nat.succ 0)) * n11)) → ((((n15 = n12) → ((n16 = (n12 + n13)) → False)) → False) → False)) → False) → False) → (((n14 = (((Nat.succ (Nat.succ 0)) * n11) + (Nat.succ 0))) → ((((n15 = (n12 + n13)) → ((n16 = n13) → False)) → False) → False)) → False)))))))))))))))) → (((((((∀ n10 : Nat, ((((Nat.succ n0) + n10) = (Nat.succ ((Nat.succ n3) * n5))) → False)) → False) → (((∀ n10 : Nat, ((n4 = ((n10 * (Nat.succ ((Nat.succ n3) * n5))) + n0)) → False)) → False) → False)) → False) → (((((((∀ n10 : Nat, ((((Nat.succ n1) + n10) = (Nat.succ ((Nat.succ n3) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n3) * n7))) + n1)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n2) + n10) = (Nat.succ ((Nat.succ n3) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n3) * n9))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n0) → False)) → False) → (((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n1) → False)) → False) → (((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (n3 = (Nat.succ 0))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (((∀ n1 : Nat, ((((Nat.succ 0) + n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n10 : Nat, ((n4 = ((n10 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n10) + n17) = n3) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n11) + n17) = (Nat.succ ((Nat.succ n10) * n5))) → False)) → False) → (((∀ n17 : Nat, ((n4 = ((n17 * (Nat.succ ((Nat.succ n10) * n5))) + n11)) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n12) + n17) = (Nat.succ ((Nat.succ n10) * n7))) → False)) → False) → (((∀ n17 : Nat, ((n6 = ((n17 * (Nat.succ ((Nat.succ n10) * n7))) + n12)) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n13) + n17) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n17 : Nat, ((n8 = ((n17 * (Nat.succ ((Nat.succ n10) * n9))) + n13)) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n14) + n17) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n5))) → False)) → False) → (((∀ n17 : Nat, ((n4 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n5))) + n14)) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n7))) → False)) → False) → (((∀ n17 : Nat, ((n6 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n7))) + n15)) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n17 : Nat, ((n8 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + n16)) → False)) → False) → False)) → False) → (((((n14 = ((Nat.succ (Nat.succ 0)) * n11)) → ((((n15 = n12) → ((n16 = (n12 + n13)) → False)) → False) → False)) → False) → False) → (((n14 = (((Nat.succ (Nat.succ 0)) * n11) + (Nat.succ 0))) → ((((n15 = (n12 + n13)) → ((n16 = n13) → False)) → False) → False)) → False)))))))))))))))) → (((((((∀ n10 : Nat, ((((Nat.succ n0) + n10) = (Nat.succ ((Nat.succ n3) * n5))) → False)) → False) → (((∀ n10 : Nat, ((n4 = ((n10 * (Nat.succ ((Nat.succ n3) * n5))) + n0)) → False)) → False) → False)) → False) → (((((((∀ n10 : Nat, ((((Nat.succ n1) + n10) = (Nat.succ ((Nat.succ n3) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n3) * n7))) + n1)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n2) + n10) = (Nat.succ ((Nat.succ n3) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n3) * n9))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n0) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (n2 = (Nat.succ 0))))) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n10 : Nat, ((n4 = ((n10 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n10) + n17) = n3) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n11) + n17) = (Nat.succ ((Nat.succ n10) * n5))) → False)) → False) → (((∀ n17 : Nat, ((n4 = ((n17 * (Nat.succ ((Nat.succ n10) * n5))) + n11)) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n12) + n17) = (Nat.succ ((Nat.succ n10) * n7))) → False)) → False) → (((∀ n17 : Nat, ((n6 = ((n17 * (Nat.succ ((Nat.succ n10) * n7))) + n12)) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n13) + n17) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n17 : Nat, ((n8 = ((n17 * (Nat.succ ((Nat.succ n10) * n9))) + n13)) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n14) + n17) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n5))) → False)) → False) → (((∀ n17 : Nat, ((n4 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n5))) + n14)) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n7))) → False)) → False) → (((∀ n17 : Nat, ((n6 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n7))) + n15)) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n17 : Nat, ((n8 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + n16)) → False)) → False) → False)) → False) → (((((n14 = ((Nat.succ (Nat.succ 0)) * n11)) → ((((n15 = n12) → ((n16 = (n12 + n13)) → False)) → False) → False)) → False) → False) → (((n14 = (((Nat.succ (Nat.succ 0)) * n11) + (Nat.succ 0))) → ((((n15 = (n12 + n13)) → ((n16 = n13) → False)) → False) → False)) → False)))))))))))))))) → (((((((∀ n10 : Nat, ((((Nat.succ n2) + n10) = (Nat.succ ((Nat.succ n3) * n5))) → False)) → False) → (((∀ n10 : Nat, ((n4 = ((n10 * (Nat.succ ((Nat.succ n3) * n5))) + n2)) → False)) → False) → False)) → False) → (((((((∀ n10 : Nat, ((((Nat.succ n0) + n10) = (Nat.succ ((Nat.succ n3) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n3) * n7))) + n0)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n1) + n10) = (Nat.succ ((Nat.succ n3) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n3) * n9))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((((((n3 = ((Nat.succ (Nat.succ 0)) * n0)) → ((((n4 = n1) → ((n5 = (n1 + n2)) → False)) → False) → False)) → False) → False) → (((n3 = (((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0))) → ((((n4 = (n1 + n2)) → ((n5 = n2) → False)) → False) → False)) → False)) → ((((((n9 = ((Nat.succ (Nat.succ 0)) * n6)) → ((((n10 = n7) → ((n11 = (n7 + n8)) → False)) → False) → False)) → False) → False) → (((n9 = (((Nat.succ (Nat.succ 0)) * n6) + (Nat.succ 0))) → ((((n10 = (n7 + n8)) → ((n11 = n8) → False)) → False) → False)) → False)) → ((n3 = n9) → (n0 = n6)))))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ 0) + n12) = n1) → False)) → False) → (((∀ n12 : Nat, ((((Nat.succ 0) + n12) = n2) → False)) → False) → (((∀ n12 : Nat, ((((Nat.succ 0) + n12) = n7) → False)) → False) → (((∀ n12 : Nat, ((((Nat.succ 0) + n12) = n8) → False)) → False) → ((((((n3 = ((Nat.succ (Nat.succ 0)) * n0)) → ((((n4 = n1) → ((n5 = (n1 + n2)) → False)) → False) → False)) → False) → False) → (((n3 = (((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0))) → ((((n4 = (n1 + n2)) → ((n5 = n2) → False)) → False) → False)) → False)) → ((((((n9 = ((Nat.succ (Nat.succ 0)) * n6)) → ((((n10 = n7) → ((n11 = (n7 + n8)) → False)) → False) → False)) → False) → False) → (((n9 = (((Nat.succ (Nat.succ 0)) * n6) + (Nat.succ 0))) → ((((n10 = (n7 + n8)) → ((n11 = n8) → False)) → False) → False)) → False)) → ((n4 = n10) → ((n5 = n11) → (((n1 = n7) → ((n2 = n8) → False)) → False))))))))))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n0) → False)) → False) → ((((((n3 = ((Nat.succ (Nat.succ 0)) * n0)) → ((((n4 = n1) → ((n5 = (n1 + n2)) → False)) → False) → False)) → False) → False) → (((n3 = (((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0))) → ((((n4 = (n1 + n2)) → ((n5 = n2) → False)) → False) → False)) → False)) → ((∀ n6 : Nat, ((((Nat.succ n0) + n6) = n3) → False)) → False))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n1) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n2) → False)) → False) → ((((((n3 = ((Nat.succ (Nat.succ 0)) * n0)) → ((((n4 = n1) → ((n5 = (n1 + n2)) → False)) → False) → False)) → False) → False) → (((n3 = (((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0))) → ((((n4 = (n1 + n2)) → ((n5 = n2) → False)) → False) → False)) → False)) → ((n4 = n5) → False)))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n13 : Nat, ((n7 = ((n13 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n13) + n20) = n6) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n14) + n20) = (Nat.succ ((Nat.succ n13) * n8))) → False)) → False) → (((∀ n20 : Nat, ((n7 = ((n20 * (Nat.succ ((Nat.succ n13) * n8))) + n14)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n15) + n20) = (Nat.succ ((Nat.succ n13) * n10))) → False)) → False) → (((∀ n20 : Nat, ((n9 = ((n20 * (Nat.succ ((Nat.succ n13) * n10))) + n15)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n16) + n20) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n20 : Nat, ((n11 = ((n20 * (Nat.succ ((Nat.succ n13) * n12))) + n16)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n17) + n20) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n8))) → False)) → False) → (((∀ n20 : Nat, ((n7 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n8))) + n17)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n10))) → False)) → False) → (((∀ n20 : Nat, ((n9 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n10))) + n18)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n20 : Nat, ((n11 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + n19)) → False)) → False) → False)) → False) → (((((n17 = ((Nat.succ (Nat.succ 0)) * n14)) → ((((n18 = n15) → ((n19 = (n15 + n16)) → False)) → False) → False)) → False) → False) → (((n17 = (((Nat.succ (Nat.succ 0)) * n14) + (Nat.succ 0))) → ((((n18 = (n15 + n16)) → ((n19 = n16) → False)) → False) → False)) → False)))))))))))))))) → (((((((∀ n13 : Nat, ((((Nat.succ n0) + n13) = (Nat.succ ((Nat.succ n6) * n8))) → False)) → False) → (((∀ n13 : Nat, ((n7 = ((n13 * (Nat.succ ((Nat.succ n6) * n8))) + n0)) → False)) → False) → False)) → False) → (((((((∀ n13 : Nat, ((((Nat.succ n1) + n13) = (Nat.succ ((Nat.succ n6) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n6) * n10))) + n1)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n2) + n13) = (Nat.succ ((Nat.succ n6) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n6) * n12))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n13 : Nat, ((n7 = ((n13 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n13) + n20) = n6) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n14) + n20) = (Nat.succ ((Nat.succ n13) * n8))) → False)) → False) → (((∀ n20 : Nat, ((n7 = ((n20 * (Nat.succ ((Nat.succ n13) * n8))) + n14)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n15) + n20) = (Nat.succ ((Nat.succ n13) * n10))) → False)) → False) → (((∀ n20 : Nat, ((n9 = ((n20 * (Nat.succ ((Nat.succ n13) * n10))) + n15)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n16) + n20) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n20 : Nat, ((n11 = ((n20 * (Nat.succ ((Nat.succ n13) * n12))) + n16)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n17) + n20) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n8))) → False)) → False) → (((∀ n20 : Nat, ((n7 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n8))) + n17)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n10))) → False)) → False) → (((∀ n20 : Nat, ((n9 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n10))) + n18)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n20 : Nat, ((n11 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + n19)) → False)) → False) → False)) → False) → (((((n17 = ((Nat.succ (Nat.succ 0)) * n14)) → ((((n18 = n15) → ((n19 = (n15 + n16)) → False)) → False) → False)) → False) → False) → (((n17 = (((Nat.succ (Nat.succ 0)) * n14) + (Nat.succ 0))) → ((((n18 = (n15 + n16)) → ((n19 = n16) → False)) → False) → False)) → False)))))))))))))))) → (((((((∀ n13 : Nat, ((((Nat.succ n3) + n13) = (Nat.succ ((Nat.succ n6) * n8))) → False)) → False) → (((∀ n13 : Nat, ((n7 = ((n13 * (Nat.succ ((Nat.succ n6) * n8))) + n3)) → False)) → False) → False)) → False) → (((((((∀ n13 : Nat, ((((Nat.succ n4) + n13) = (Nat.succ ((Nat.succ n6) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n6) * n10))) + n4)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n5) + n13) = (Nat.succ ((Nat.succ n6) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n6) * n12))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n0 = n3) → (((n1 = n4) → ((n2 = n5) → False)) → False)) → (((n1 = n4) → ((n2 = n5) → (n0 = n3))) → False)) → False))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∃ n0 : Nat, (∃ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n2)))) ∧ (∃ n7 : Nat, (n1 = ((n7 * (Nat.succ ((Nat.succ 0) * n2))) + (Nat.succ 0))))) ∧ (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n7) + n14) = n0)) → (((∃ n14 : Nat, (((Nat.succ n8) + n14) = (Nat.succ ((Nat.succ n7) * n2)))) ∧ (∃ n14 : Nat, (n1 = ((n14 * (Nat.succ ((Nat.succ n7) * n2))) + n8)))) → (((∃ n14 : Nat, (((Nat.succ n9) + n14) = (Nat.succ ((Nat.succ n7) * n4)))) ∧ (∃ n14 : Nat, (n3 = ((n14 * (Nat.succ ((Nat.succ n7) * n4))) + n9)))) → (((∃ n14 : Nat, (((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n14 : Nat, (n5 = ((n14 * (Nat.succ ((Nat.succ n7) * n6))) + n10)))) → (((∃ n14 : Nat, (((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n2)))) ∧ (∃ n14 : Nat, (n1 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n2))) + n11)))) → (((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n4)))) ∧ (∃ n14 : Nat, (n3 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n4))) + n12)))) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n14 : Nat, (n5 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n13)))) → ((((n11 = ((Nat.succ (Nat.succ 0)) * n8)) ∧ ((n12 = n9) ∧ (n13 = (n9 + n10)))) → False) → ((n11 = (((Nat.succ (Nat.succ 0)) * n8) + (Nat.succ 0))) ∧ ((n12 = (n9 + n10)) ∧ (n13 = n10)))))))))))))))))) ∧ (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ n0) * n2)))) ∧ (∃ n7 : Nat, (n1 = ((n7 * (Nat.succ ((Nat.succ n0) * n2))) + (Nat.succ 0))))) ∧ (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ n0) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n0) * n4))) + (Nat.succ 0))))) ∧ ((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ n0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n0) * n6))) + (Nat.succ 0)))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n13 : Nat, (n7 = ((n13 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n13) + n20) = n6)) → (((∃ n20 : Nat, (((Nat.succ n14) + n20) = (Nat.succ ((Nat.succ n13) * n8)))) ∧ (∃ n20 : Nat, (n7 = ((n20 * (Nat.succ ((Nat.succ n13) * n8))) + n14)))) → (((∃ n20 : Nat, (((Nat.succ n15) + n20) = (Nat.succ ((Nat.succ n13) * n10)))) ∧ (∃ n20 : Nat, (n9 = ((n20 * (Nat.succ ((Nat.succ n13) * n10))) + n15)))) → (((∃ n20 : Nat, (((Nat.succ n16) + n20) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n20 : Nat, (n11 = ((n20 * (Nat.succ ((Nat.succ n13) * n12))) + n16)))) → (((∃ n20 : Nat, (((Nat.succ n17) + n20) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n8)))) ∧ (∃ n20 : Nat, (n7 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n8))) + n17)))) → (((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n10)))) ∧ (∃ n20 : Nat, (n9 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n10))) + n18)))) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n20 : Nat, (n11 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + n19)))) → ((((n17 = ((Nat.succ (Nat.succ 0)) * n14)) ∧ ((n18 = n15) ∧ (n19 = (n15 + n16)))) → False) → ((n17 = (((Nat.succ (Nat.succ 0)) * n14) + (Nat.succ 0))) ∧ ((n18 = (n15 + n16)) ∧ (n19 = n16)))))))))))))))))) ∧ (((∃ n13 : Nat, (((Nat.succ n0) + n13) = (Nat.succ ((Nat.succ n6) * n8)))) ∧ (∃ n13 : Nat, (n7 = ((n13 * (Nat.succ ((Nat.succ n6) * n8))) + n0)))) ∧ (((∃ n13 : Nat, (((Nat.succ n1) + n13) = (Nat.succ ((Nat.succ n6) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n6) * n10))) + n1)))) ∧ ((∃ n13 : Nat, (((Nat.succ n2) + n13) = (Nat.succ ((Nat.succ n6) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n6) * n12))) + n2))))))))))))))))) → (((((n3 = ((Nat.succ (Nat.succ 0)) * n0)) ∧ ((n4 = n1) ∧ (n5 = (n1 + n2)))) → False) → ((n3 = (((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0))) ∧ ((n4 = (n1 + n2)) ∧ (n5 = n2)))) → (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n13 : Nat, (n7 = ((n13 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n13) + n20) = n6)) → (((∃ n20 : Nat, (((Nat.succ n14) + n20) = (Nat.succ ((Nat.succ n13) * n8)))) ∧ (∃ n20 : Nat, (n7 = ((n20 * (Nat.succ ((Nat.succ n13) * n8))) + n14)))) → (((∃ n20 : Nat, (((Nat.succ n15) + n20) = (Nat.succ ((Nat.succ n13) * n10)))) ∧ (∃ n20 : Nat, (n9 = ((n20 * (Nat.succ ((Nat.succ n13) * n10))) + n15)))) → (((∃ n20 : Nat, (((Nat.succ n16) + n20) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n20 : Nat, (n11 = ((n20 * (Nat.succ ((Nat.succ n13) * n12))) + n16)))) → (((∃ n20 : Nat, (((Nat.succ n17) + n20) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n8)))) ∧ (∃ n20 : Nat, (n7 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n8))) + n17)))) → (((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n10)))) ∧ (∃ n20 : Nat, (n9 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n10))) + n18)))) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n20 : Nat, (n11 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + n19)))) → ((((n17 = ((Nat.succ (Nat.succ 0)) * n14)) ∧ ((n18 = n15) ∧ (n19 = (n15 + n16)))) → False) → ((n17 = (((Nat.succ (Nat.succ 0)) * n14) + (Nat.succ 0))) ∧ ((n18 = (n15 + n16)) ∧ (n19 = n16)))))))))))))))))) ∧ (((∃ n13 : Nat, (((Nat.succ n3) + n13) = (Nat.succ ((Nat.succ n6) * n8)))) ∧ (∃ n13 : Nat, (n7 = ((n13 * (Nat.succ ((Nat.succ n6) * n8))) + n3)))) ∧ (((∃ n13 : Nat, (((Nat.succ n4) + n13) = (Nat.succ ((Nat.succ n6) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n6) * n10))) + n4)))) ∧ ((∃ n13 : Nat, (((Nat.succ n5) + n13) = (Nat.succ ((Nat.succ n6) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n6) * n12))) + n5))))))))))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n10 : Nat, (n4 = ((n10 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n10) + n17) = n3)) → (((∃ n17 : Nat, (((Nat.succ n11) + n17) = (Nat.succ ((Nat.succ n10) * n5)))) ∧ (∃ n17 : Nat, (n4 = ((n17 * (Nat.succ ((Nat.succ n10) * n5))) + n11)))) → (((∃ n17 : Nat, (((Nat.succ n12) + n17) = (Nat.succ ((Nat.succ n10) * n7)))) ∧ (∃ n17 : Nat, (n6 = ((n17 * (Nat.succ ((Nat.succ n10) * n7))) + n12)))) → (((∃ n17 : Nat, (((Nat.succ n13) + n17) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n17 : Nat, (n8 = ((n17 * (Nat.succ ((Nat.succ n10) * n9))) + n13)))) → (((∃ n17 : Nat, (((Nat.succ n14) + n17) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n5)))) ∧ (∃ n17 : Nat, (n4 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n5))) + n14)))) → (((∃ n17 : Nat, (((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n7)))) ∧ (∃ n17 : Nat, (n6 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n7))) + n15)))) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n17 : Nat, (n8 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + n16)))) → ((((n14 = ((Nat.succ (Nat.succ 0)) * n11)) ∧ ((n15 = n12) ∧ (n16 = (n12 + n13)))) → False) → ((n14 = (((Nat.succ (Nat.succ 0)) * n11) + (Nat.succ 0))) ∧ ((n15 = (n12 + n13)) ∧ (n16 = n13)))))))))))))))))) ∧ (((∃ n10 : Nat, (((Nat.succ n0) + n10) = (Nat.succ ((Nat.succ n3) * n5)))) ∧ (∃ n10 : Nat, (n4 = ((n10 * (Nat.succ ((Nat.succ n3) * n5))) + n0)))) ∧ (((∃ n10 : Nat, (((Nat.succ n1) + n10) = (Nat.succ ((Nat.succ n3) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n3) * n7))) + n1)))) ∧ ((∃ n10 : Nat, (((Nat.succ n2) + n10) = (Nat.succ ((Nat.succ n3) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n3) * n9))) + n2))))))))))))))))) → ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n0)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n1)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n2)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n1)) → ((∃ n4 : Nat, ((n3 * n4) = n2)) → (n3 = (Nat.succ 0)))))))))))) ∧ ((∀ n0 : Nat, ((∃ n1 : Nat, (((Nat.succ 0) + n1) = n0)) → (∃ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n10 : Nat, (n4 = ((n10 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n10) + n17) = n3)) → (((∃ n17 : Nat, (((Nat.succ n11) + n17) = (Nat.succ ((Nat.succ n10) * n5)))) ∧ (∃ n17 : Nat, (n4 = ((n17 * (Nat.succ ((Nat.succ n10) * n5))) + n11)))) → (((∃ n17 : Nat, (((Nat.succ n12) + n17) = (Nat.succ ((Nat.succ n10) * n7)))) ∧ (∃ n17 : Nat, (n6 = ((n17 * (Nat.succ ((Nat.succ n10) * n7))) + n12)))) → (((∃ n17 : Nat, (((Nat.succ n13) + n17) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n17 : Nat, (n8 = ((n17 * (Nat.succ ((Nat.succ n10) * n9))) + n13)))) → (((∃ n17 : Nat, (((Nat.succ n14) + n17) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n5)))) ∧ (∃ n17 : Nat, (n4 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n5))) + n14)))) → (((∃ n17 : Nat, (((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n7)))) ∧ (∃ n17 : Nat, (n6 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n7))) + n15)))) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n17 : Nat, (n8 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + n16)))) → ((((n14 = ((Nat.succ (Nat.succ 0)) * n11)) ∧ ((n15 = n12) ∧ (n16 = (n12 + n13)))) → False) → ((n14 = (((Nat.succ (Nat.succ 0)) * n11) + (Nat.succ 0))) ∧ ((n15 = (n12 + n13)) ∧ (n16 = n13)))))))))))))))))) ∧ (((∃ n10 : Nat, (((Nat.succ n0) + n10) = (Nat.succ ((Nat.succ n3) * n5)))) ∧ (∃ n10 : Nat, (n4 = ((n10 * (Nat.succ ((Nat.succ n3) * n5))) + n0)))) ∧ (((∃ n10 : Nat, (((Nat.succ n1) + n10) = (Nat.succ ((Nat.succ n3) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n3) * n7))) + n1)))) ∧ ((∃ n10 : Nat, (((Nat.succ n2) + n10) = (Nat.succ ((Nat.succ n3) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n3) * n9))) + n2))))))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n0)) → ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n1)) → ((∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → ((∃ n3 : Nat, ((n2 * n3) = n1)) → (n2 = (Nat.succ 0))))) → (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n10 : Nat, (n4 = ((n10 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n10) + n17) = n3)) → (((∃ n17 : Nat, (((Nat.succ n11) + n17) = (Nat.succ ((Nat.succ n10) * n5)))) ∧ (∃ n17 : Nat, (n4 = ((n17 * (Nat.succ ((Nat.succ n10) * n5))) + n11)))) → (((∃ n17 : Nat, (((Nat.succ n12) + n17) = (Nat.succ ((Nat.succ n10) * n7)))) ∧ (∃ n17 : Nat, (n6 = ((n17 * (Nat.succ ((Nat.succ n10) * n7))) + n12)))) → (((∃ n17 : Nat, (((Nat.succ n13) + n17) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n17 : Nat, (n8 = ((n17 * (Nat.succ ((Nat.succ n10) * n9))) + n13)))) → (((∃ n17 : Nat, (((Nat.succ n14) + n17) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n5)))) ∧ (∃ n17 : Nat, (n4 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n5))) + n14)))) → (((∃ n17 : Nat, (((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n7)))) ∧ (∃ n17 : Nat, (n6 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n7))) + n15)))) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n17 : Nat, (n8 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + n16)))) → ((((n14 = ((Nat.succ (Nat.succ 0)) * n11)) ∧ ((n15 = n12) ∧ (n16 = (n12 + n13)))) → False) → ((n14 = (((Nat.succ (Nat.succ 0)) * n11) + (Nat.succ 0))) ∧ ((n15 = (n12 + n13)) ∧ (n16 = n13)))))))))))))))))) ∧ (((∃ n10 : Nat, (((Nat.succ n2) + n10) = (Nat.succ ((Nat.succ n3) * n5)))) ∧ (∃ n10 : Nat, (n4 = ((n10 * (Nat.succ ((Nat.succ n3) * n5))) + n2)))) ∧ (((∃ n10 : Nat, (((Nat.succ n0) + n10) = (Nat.succ ((Nat.succ n3) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n3) * n7))) + n0)))) ∧ ((∃ n10 : Nat, (((Nat.succ n1) + n10) = (Nat.succ ((Nat.succ n3) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n3) * n9))) + n1))))))))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((((n3 = ((Nat.succ (Nat.succ 0)) * n0)) ∧ ((n4 = n1) ∧ (n5 = (n1 + n2)))) → False) → ((n3 = (((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0))) ∧ ((n4 = (n1 + n2)) ∧ (n5 = n2)))) → (((((n9 = ((Nat.succ (Nat.succ 0)) * n6)) ∧ ((n10 = n7) ∧ (n11 = (n7 + n8)))) → False) → ((n9 = (((Nat.succ (Nat.succ 0)) * n6) + (Nat.succ 0))) ∧ ((n10 = (n7 + n8)) ∧ (n11 = n8)))) → ((n3 = n9) → (n0 = n6)))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ 0) + n12) = n1)) → ((∃ n12 : Nat, (((Nat.succ 0) + n12) = n2)) → ((∃ n12 : Nat, (((Nat.succ 0) + n12) = n7)) → ((∃ n12 : Nat, (((Nat.succ 0) + n12) = n8)) → (((((n3 = ((Nat.succ (Nat.succ 0)) * n0)) ∧ ((n4 = n1) ∧ (n5 = (n1 + n2)))) → False) → ((n3 = (((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0))) ∧ ((n4 = (n1 + n2)) ∧ (n5 = n2)))) → (((((n9 = ((Nat.succ (Nat.succ 0)) * n6)) ∧ ((n10 = n7) ∧ (n11 = (n7 + n8)))) → False) → ((n9 = (((Nat.succ (Nat.succ 0)) * n6) + (Nat.succ 0))) ∧ ((n10 = (n7 + n8)) ∧ (n11 = n8)))) → ((n4 = n10) → ((n5 = n11) → ((n1 = n7) ∧ (n2 = n8)))))))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n0)) → (((((n3 = ((Nat.succ (Nat.succ 0)) * n0)) ∧ ((n4 = n1) ∧ (n5 = (n1 + n2)))) → False) → ((n3 = (((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0))) ∧ ((n4 = (n1 + n2)) ∧ (n5 = n2)))) → (∃ n6 : Nat, (((Nat.succ n0) + n6) = n3)))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n1)) → ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n2)) → (((((n3 = ((Nat.succ (Nat.succ 0)) * n0)) ∧ ((n4 = n1) ∧ (n5 = (n1 + n2)))) → False) → ((n3 = (((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0))) ∧ ((n4 = (n1 + n2)) ∧ (n5 = n2)))) → ((n4 = n5) → False)))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n13 : Nat, (n7 = ((n13 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n13) + n20) = n6)) → (((∃ n20 : Nat, (((Nat.succ n14) + n20) = (Nat.succ ((Nat.succ n13) * n8)))) ∧ (∃ n20 : Nat, (n7 = ((n20 * (Nat.succ ((Nat.succ n13) * n8))) + n14)))) → (((∃ n20 : Nat, (((Nat.succ n15) + n20) = (Nat.succ ((Nat.succ n13) * n10)))) ∧ (∃ n20 : Nat, (n9 = ((n20 * (Nat.succ ((Nat.succ n13) * n10))) + n15)))) → (((∃ n20 : Nat, (((Nat.succ n16) + n20) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n20 : Nat, (n11 = ((n20 * (Nat.succ ((Nat.succ n13) * n12))) + n16)))) → (((∃ n20 : Nat, (((Nat.succ n17) + n20) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n8)))) ∧ (∃ n20 : Nat, (n7 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n8))) + n17)))) → (((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n10)))) ∧ (∃ n20 : Nat, (n9 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n10))) + n18)))) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n20 : Nat, (n11 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + n19)))) → ((((n17 = ((Nat.succ (Nat.succ 0)) * n14)) ∧ ((n18 = n15) ∧ (n19 = (n15 + n16)))) → False) → ((n17 = (((Nat.succ (Nat.succ 0)) * n14) + (Nat.succ 0))) ∧ ((n18 = (n15 + n16)) ∧ (n19 = n16)))))))))))))))))) ∧ (((∃ n13 : Nat, (((Nat.succ n0) + n13) = (Nat.succ ((Nat.succ n6) * n8)))) ∧ (∃ n13 : Nat, (n7 = ((n13 * (Nat.succ ((Nat.succ n6) * n8))) + n0)))) ∧ (((∃ n13 : Nat, (((Nat.succ n1) + n13) = (Nat.succ ((Nat.succ n6) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n6) * n10))) + n1)))) ∧ ((∃ n13 : Nat, (((Nat.succ n2) + n13) = (Nat.succ ((Nat.succ n6) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n6) * n12))) + n2))))))))))))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n13 : Nat, (n7 = ((n13 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n13) + n20) = n6)) → (((∃ n20 : Nat, (((Nat.succ n14) + n20) = (Nat.succ ((Nat.succ n13) * n8)))) ∧ (∃ n20 : Nat, (n7 = ((n20 * (Nat.succ ((Nat.succ n13) * n8))) + n14)))) → (((∃ n20 : Nat, (((Nat.succ n15) + n20) = (Nat.succ ((Nat.succ n13) * n10)))) ∧ (∃ n20 : Nat, (n9 = ((n20 * (Nat.succ ((Nat.succ n13) * n10))) + n15)))) → (((∃ n20 : Nat, (((Nat.succ n16) + n20) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n20 : Nat, (n11 = ((n20 * (Nat.succ ((Nat.succ n13) * n12))) + n16)))) → (((∃ n20 : Nat, (((Nat.succ n17) + n20) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n8)))) ∧ (∃ n20 : Nat, (n7 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n8))) + n17)))) → (((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n10)))) ∧ (∃ n20 : Nat, (n9 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n10))) + n18)))) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n20 : Nat, (n11 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + n19)))) → ((((n17 = ((Nat.succ (Nat.succ 0)) * n14)) ∧ ((n18 = n15) ∧ (n19 = (n15 + n16)))) → False) → ((n17 = (((Nat.succ (Nat.succ 0)) * n14) + (Nat.succ 0))) ∧ ((n18 = (n15 + n16)) ∧ (n19 = n16)))))))))))))))))) ∧ (((∃ n13 : Nat, (((Nat.succ n3) + n13) = (Nat.succ ((Nat.succ n6) * n8)))) ∧ (∃ n13 : Nat, (n7 = ((n13 * (Nat.succ ((Nat.succ n6) * n8))) + n3)))) ∧ (((∃ n13 : Nat, (((Nat.succ n4) + n13) = (Nat.succ ((Nat.succ n6) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n6) * n10))) + n4)))) ∧ ((∃ n13 : Nat, (((Nat.succ n5) + n13) = (Nat.succ ((Nat.succ n6) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n6) * n12))) + n5))))))))))))))))) → (((n0 = n3) → ((n1 = n4) ∧ (n2 = n5))) ∧ ((n1 = n4) → ((n2 = n5) → (n0 = n3))))))))))))))))))))) :=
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
