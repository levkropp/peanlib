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
s 13
+ 23 3
v n11
= 24 25
imp 26 9
all 27
imp 28 9
s 5
+ 30 3
v n3
* 23 32
s 33
= 31 34
imp 35 9
all 36
imp 37 9
v n4
* 3 34
+ 40 5
= 39 41
imp 42 9
all 43
imp 44 9
imp 45 9
imp 38 46
imp 47 9
* 23 5
s 49
+ 50 3
s 23
* 52 32
s 53
= 51 54
imp 55 9
all 56
imp 57 9
* 3 54
+ 59 49
= 39 60
imp 61 9
all 62
imp 63 9
imp 64 9
imp 58 65
imp 66 9
imp 48 67
imp 29 68
all 69
all 70
v n6
s 72
+ 73 3
v n9
s 75
* 76 5
s 77
= 74 78
imp 79 9
all 80
imp 81 9
* 3 78
+ 83 72
= 13 84
imp 85 9
all 86
imp 87 9
imp 88 9
imp 82 89
imp 90 9
imp 91 9
imp 71 92
imp 93 9
imp 94 9
imp 22 95
imp 96 9
imp 97 9
all 98
imp 99 9
imp 100 9
all 101
imp 102 9
v n10
s 104
= 24 105
imp 106 9
all 107
imp 108 9
imp 109 68
all 110
all 111
v n5
s 113
+ 114 3
v n8
s 116
s 117
* 118 5
s 119
= 115 120
imp 121 9
all 122
imp 123 9
* 3 120
+ 125 113
= 13 126
imp 127 9
all 128
imp 129 9
imp 130 9
imp 124 131
imp 132 9
imp 133 9
imp 112 134
imp 135 9
imp 136 9
imp 22 137
imp 138 9
imp 139 9
all 140
imp 141 9
imp 142 9
all 143
imp 144 9
= 13 0
= 5 0
imp 146 147
+ 1 3
= 149 32
imp 150 9
all 151
imp 152 9
= 31 39
imp 154 9
all 155
imp 156 9
* 32 13
+ 158 3
= 159 39
imp 160 9
imp 157 161
imp 162 9
imp 163 9
all 164
imp 165 9
imp 153 166
imp 167 9
imp 148 168
imp 169 9
v n7
s 171
s 172
+ 173 3
= 174 72
imp 175 9
all 176
imp 177 9
= 3 0
imp 178 179
+ 72 3
= 181 172
imp 182 9
all 183
imp 184 9
+ 75 32
= 186 105
v n15
s 188
= 24 189
imp 190 9
all 191
imp 192 9
imp 193 68
all 194
all 195
v n13
s 197
s 198
* 199 5
s 200
= 115 201
imp 202 9
all 203
imp 204 9
* 3 201
+ 206 113
= 13 207
imp 208 9
all 209
imp 210 9
imp 211 9
imp 205 212
imp 213 9
imp 214 9
imp 196 215
imp 216 9
imp 217 9
imp 22 218
imp 219 9
imp 220 9
all 221
imp 222 9
imp 223 9
all 224
imp 225 9
v n14
= 24 227
imp 228 9
all 229
imp 230 9
imp 231 68
all 232
all 233
s 39
+ 235 3
v n12
s 237
* 238 5
s 239
= 236 240
imp 241 9
all 242
imp 243 9
* 3 240
+ 245 39
= 13 246
imp 247 9
all 248
imp 249 9
imp 250 9
imp 244 251
imp 252 9
imp 253 9
imp 234 254
imp 255 9
imp 256 9
imp 22 257
imp 258 9
imp 259 9
all 260
imp 261 9
imp 262 9
all 263
imp 264 9
= 24 116
imp 266 9
all 267
imp 268 9
imp 269 68
all 270
all 271
s 32
+ 273 3
* 73 5
s 275
= 274 276
imp 277 9
all 278
imp 279 9
* 3 276
+ 281 32
= 13 282
imp 283 9
all 284
imp 285 9
imp 286 9
imp 280 287
imp 288 9
imp 289 9
imp 272 290
imp 291 9
imp 292 9
imp 22 293
imp 294 9
imp 295 9
all 296
imp 297 9
imp 298 9
all 299
imp 300 9
* 5 3
* 302 39
= 303 13
imp 304 9
imp 301 305
imp 306 9
imp 307 9
imp 265 308
imp 309 9
imp 310 9
imp 226 311
imp 312 9
imp 313 9
imp 187 314
imp 315 9
imp 316 9
all 317
imp 318 9
imp 319 9
all 320
imp 321 9
imp 322 9
all 323
imp 324 9
imp 325 9
all 326
imp 327 9
imp 185 328
imp 329 9
imp 180 330
imp 331 9
= 39 302
imp 333 9
imp 332 334
imp 335 9
imp 336 9
imp 170 337
imp 338 9
imp 339 9
imp 145 340
imp 341 9
imp 342 9
imp 103 343
imp 344 9
imp 345 9
all 346
imp 347 9
imp 348 9
all 349
imp 350 9
imp 351 9
all 352
imp 353 9
imp 354 9
all 355
imp 356 9
imp 357 9
all 358
imp 359 9
all 360
all 361"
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
= 8 0
imp 216 191
all 217
all 218
* 17 193
* 5 193
= 220 221
imp 222 37
imp 117 223
all 224
all 225
all 226
all 223
all 228
all 229
s 51
+ 231 1
* 51 5
s 233
= 232 234
imp 235 89
all 236
imp 237 89
* 1 234
+ 239 51
= 17 240
imp 241 89
all 242
imp 243 89
imp 244 89
imp 238 245
imp 246 89
= 169 0
imp 248 89
all 249
imp 250 89
* 168 112
s 252
= 7 253
imp 254 89
all 255
imp 256 89
* 1 253
+ 258 5
= 127 259
imp 260 89
all 261
imp 262 89
imp 263 89
imp 257 264
imp 265 89
* 168 5
s 267
+ 268 1
s 168
* 270 112
s 271
= 269 272
imp 273 89
all 274
imp 275 89
* 1 272
+ 277 267
= 127 278
imp 279 89
all 280
imp 281 89
imp 282 89
imp 276 283
imp 284 89
imp 266 285
imp 251 286
all 287
all 288
imp 247 89
imp 289 290
imp 291 89
imp 292 89
imp 247 293
imp 294 89
imp 295 89
all 296
imp 297 89
imp 298 89
all 299
imp 300 89
+ 51 1
= 302 6
imp 303 89
all 304
imp 305 89
all 306
= 302 17
imp 308 89
all 309
imp 310 89
= 302 5
imp 312 89
all 313
imp 314 89
= 302 69
imp 316 89
all 317
imp 318 89
imp 315 319
imp 311 320
all 321
all 322
* 112 1
= 324 17
imp 325 89
all 326
imp 327 89
= 324 69
imp 329 89
all 330
imp 331 89
imp 328 332
all 333
all 334
all 335
imp 173 108
all 337
all 338
= 25 69
imp 340 89
all 341
imp 342 89
imp 315 343
all 344
all 345
= 8 112
imp 347 89
all 348
imp 349 89
= 59 17
imp 351 89
all 352
imp 353 89
imp 350 354
imp 315 355
all 356
imp 121 89
imp 357 358
imp 359 89
imp 360 89
imp 315 361
imp 362 89
imp 363 89
all 364
imp 365 89
all 366
all 367
s 112
= 7 369
imp 370 89
all 371
imp 372 89
* 369 1
+ 374 5
= 375 17
imp 376 89
all 377
imp 378 89
imp 379 89
imp 373 380
imp 381 89
imp 382 89
all 383
imp 384 89
all 385
all 386
* 253 1
+ 388 5
= 389 127
imp 390 89
all 391
imp 392 89
imp 393 89
imp 257 394
imp 395 89
imp 396 266
all 397
all 398
all 399
all 400
imp 266 89
all 402
imp 403 89
all 404
all 405
all 406
imp 315 197
all 408
* 5 5
* 5 410
s 411
= 58 412
imp 413 89
all 414
imp 415 89
imp 315 416
all 417
* 112 17
* 419 59
* 148 70
= 420 421
all 422
all 423
all 424
all 425
= 302 127
imp 427 89
all 428
imp 429 89
= 8 127
imp 431 89
all 432
imp 433 89
v n5
= 59 435
imp 436 89
all 437
imp 438 89
imp 434 439
imp 315 440
all 441
= 25 112
imp 443 89
all 444
imp 445 89
= 7 17
imp 447 89
all 448
imp 449 89
* 168 435
s 451
* 452 5
* 369 435
s 454
* 455 1
s 456
= 453 457
imp 458 89
all 459
imp 460 89
imp 461 89
all 462
imp 463 89
imp 450 464
imp 446 465
imp 442 466
imp 430 467
all 468
all 469
all 470
all 471
s 70
* 5 473
+ 474 1
* 17 475
s 476
s 69
* 478 473
= 477 479
all 480
all 481
all 482
= 59 112
imp 484 89
all 485
imp 486 89
imp 204 487
imp 315 488
all 489
= 7 112
imp 491 89
all 492
imp 493 89
* 6 127
s 495
* 496 1
* 369 127
s 498
* 499 17
s 500
= 497 501
imp 502 89
all 503
imp 504 89
imp 494 505
all 506
imp 507 89
all 508
imp 509 89
imp 490 510
imp 311 511
all 512
all 513
s 374
+ 419 5
* 515 516
+ 17 517
* 1 516
+ 519 17
* 520 369
+ 521 5
= 518 522
all 523
all 524
all 525
all 526
= 169 499
imp 528 89
all 529
imp 530 89
* 1 499
+ 532 17
= 435 533
imp 534 89
all 535
imp 536 89
imp 537 89
imp 531 538
imp 539 89
* 499 1
= 541 5
imp 542 89
all 543
imp 544 89
+ 435 5
= 546 533
imp 547 89
all 548
imp 549 89
imp 550 89
imp 531 551
imp 552 89
imp 545 553
imp 540 554
all 555
all 556
all 557
all 558
all 559
= 302 112
imp 561 89
all 562
imp 563 89
= 59 127
imp 565 89
all 566
imp 567 89
imp 350 568
imp 315 569
all 570
= 5 533
imp 572 89
all 573
imp 574 89
imp 575 89
imp 531 576
imp 577 89
= 169 435
imp 579 89
all 580
imp 581 89
v n6
* 168 583
s 584
= 7 585
imp 586 89
all 587
imp 588 89
v n7
* 1 585
+ 591 5
= 590 592
imp 593 89
all 594
imp 595 89
imp 596 89
imp 589 597
imp 598 89
= 112 592
imp 600 89
all 601
imp 602 89
imp 603 89
imp 589 604
imp 605 89
imp 599 606
imp 582 607
all 608
all 609
imp 610 89
imp 578 611
imp 612 89
imp 613 89
all 614
imp 615 89
imp 350 616
imp 571 617
imp 564 618
all 619
all 620
all 621
all 622
imp 266 434
all 624
all 625
all 626
all 627
imp 200 450
all 629
all 630
s 127
+ 632 1
s 435
= 633 634
imp 635 89
all 636
imp 637 89
* 632 5
+ 639 112
= 640 435
* 632 1
+ 642 17
= 643 435
imp 644 204
imp 641 645
imp 638 646
all 647
all 648
all 649
all 650
all 651
all 652
= 169 369
imp 654 89
all 655
imp 656 89
+ 374 17
= 658 127
imp 659 89
all 660
imp 661 89
imp 662 89
imp 657 663
imp 664 89
= 375 127
imp 666 89
all 667
imp 668 89
imp 669 89
imp 373 670
imp 671 89
imp 672 104
imp 665 673
all 674
all 675
all 676
all 677
imp 266 396
all 679
all 680
all 681
all 682
= 7 499
imp 684 89
all 685
imp 686 89
+ 532 5
= 435 688
imp 689 89
all 690
imp 691 89
imp 692 89
imp 687 693
imp 694 89
imp 695 104
imp 540 696
all 697
all 698
all 699
all 700
all 701
= 128 5
imp 703 89
all 704
imp 705 89
* 168 127
s 707
= 7 708
imp 709 89
all 710
imp 711 89
* 1 708
+ 713 5
= 112 714
imp 715 89
all 716
imp 717 89
imp 718 89
imp 712 719
imp 720 89
imp 599 721
imp 582 722
all 723
all 724
imp 725 89
all 726
imp 727 89
imp 706 728
imp 357 729
imp 315 730
all 731
all 732
all 733
all 734
+ 369 1
s 639
= 736 737
imp 738 89
all 739
imp 740 89
* 1 737
+ 742 112
= 17 743
imp 744 89
all 745
imp 746 89
imp 747 89
imp 741 748
imp 749 89
= 169 583
imp 751 89
all 752
imp 753 89
* 168 590
s 755
= 7 756
imp 757 89
all 758
imp 759 89
v n8
* 1 756
+ 762 5
= 761 763
imp 764 89
all 765
imp 766 89
imp 767 89
imp 760 768
imp 769 89
imp 770 266
imp 754 771
all 772
all 773
imp 774 89
imp 750 775
imp 776 89
imp 777 89
all 778
imp 779 89
imp 780 89
all 781
imp 782 89
all 783
all 784
all 785
all 786
* 168 761
s 788
= 7 789
imp 790 89
all 791
imp 792 89
v n9
* 1 789
+ 795 5
= 794 796
imp 797 89
all 798
imp 799 89
imp 800 89
imp 793 801
imp 802 89
imp 803 599
imp 582 804
all 805
all 806
= 169 112
imp 808 89
all 809
imp 810 89
= 435 714
imp 812 89
all 813
imp 814 89
imp 815 89
imp 712 816
imp 817 89
imp 818 599
imp 811 819
imp 807 820
all 821
all 822
all 823
all 824
all 825
all 826
all 827
imp 754 286
all 829
all 830
imp 750 89
imp 831 832
imp 833 89
imp 834 89
imp 247 835
imp 836 89
imp 837 89
all 838
imp 839 89
imp 840 89
all 841
imp 842 89
s 583
= 169 844
imp 845 89
all 846
imp 847 89
imp 848 286
all 849
all 850
* 632 112
s 852
+ 853 1
s 632
* 855 5
s 856
= 854 857
imp 858 89
all 859
imp 860 89
* 1 857
+ 862 852
= 17 863
imp 864 89
all 865
imp 866 89
imp 867 89
imp 861 868
imp 869 89
imp 870 89
imp 851 871
imp 872 89
imp 873 89
imp 247 874
imp 875 89
imp 876 89
all 877
imp 878 89
imp 879 89
all 880
imp 881 89
imp 843 882
all 883
all 884
imp 843 89
all 886
imp 887 89
all 888
+ 69 1
= 890 112
imp 891 89
imp 494 892
imp 893 89
imp 894 89
all 895
imp 896 89
imp 897 89
all 898
imp 899 89
imp 315 900
all 901
all 902
= 17 0
= 5 0
imp 904 905
= 7 127
imp 907 89
all 908
imp 909 89
+ 419 1
= 911 127
imp 912 89
imp 910 913
imp 914 89
imp 915 89
all 916
imp 917 89
imp 564 918
imp 919 89
imp 906 920
imp 921 89
imp 894 922
all 923
all 924
all 925
all 926
imp 905 191
imp 311 897
imp 929 89
imp 928 930
imp 931 89
imp 932 89
all 933
imp 934 89
all 935
all 936
= 0 0
imp 186 938
+ 127 112
= 940 435
v n10
= 169 942
imp 943 89
all 944
imp 945 89
imp 946 286
all 947
all 948
+ 634 1
s 761
* 951 5
s 952
= 950 953
imp 954 89
all 955
imp 956 89
* 1 953
+ 958 435
= 17 959
imp 960 89
all 961
imp 962 89
imp 963 89
imp 957 964
imp 965 89
imp 966 89
imp 949 967
imp 968 89
imp 969 89
imp 247 970
imp 971 89
imp 972 89
all 973
imp 974 89
imp 975 89
all 976
imp 977 89
= 169 794
imp 979 89
all 980
imp 981 89
imp 982 286
all 983
all 984
s 590
* 986 5
s 987
= 633 988
imp 989 89
all 990
imp 991 89
* 1 988
+ 993 127
= 17 994
imp 995 89
all 996
imp 997 89
imp 998 89
imp 992 999
imp 1000 89
imp 1001 89
imp 985 1002
imp 1003 89
imp 1004 89
imp 247 1005
imp 1006 89
imp 1007 89
all 1008
imp 1009 89
imp 1010 89
all 1011
imp 1012 89
= 169 761
imp 1014 89
all 1015
imp 1016 89
imp 1017 286
all 1018
all 1019
* 844 5
s 1021
= 736 1022
imp 1023 89
all 1024
imp 1025 89
* 1 1022
+ 1027 112
= 17 1028
imp 1029 89
all 1030
imp 1031 89
imp 1032 89
imp 1026 1033
imp 1034 89
imp 1035 89
imp 1020 1036
imp 1037 89
imp 1038 89
imp 247 1039
imp 1040 89
imp 1041 89
all 1042
imp 1043 89
imp 1044 89
all 1045
imp 1046 89
* 59 0
= 1048 17
imp 1049 89
imp 1047 1050
imp 1051 89
imp 1052 89
imp 1013 1053
imp 1054 89
imp 1055 89
imp 978 1056
imp 1057 89
imp 1058 89
imp 941 1059
imp 1060 89
imp 1061 89
all 1062
imp 1063 89
imp 1064 89
all 1065
imp 1066 89
imp 1067 89
all 1068
imp 1069 89
imp 1070 89
all 1071
imp 1072 89
imp 204 1073
imp 1074 89
imp 939 1075
imp 1076 89
imp 186 1077
all 1078
all 1079
+ 435 112
= 1081 583
v n11
= 169 1083
imp 1084 89
all 1085
imp 1086 89
imp 1087 286
all 1088
all 1089
s 794
* 1091 5
s 1092
= 950 1093
imp 1094 89
all 1095
imp 1096 89
* 1 1093
+ 1098 435
= 17 1099
imp 1100 89
all 1101
imp 1102 89
imp 1103 89
imp 1097 1104
imp 1105 89
imp 1106 89
imp 1090 1107
imp 1108 89
imp 1109 89
imp 247 1110
imp 1111 89
imp 1112 89
all 1113
imp 1114 89
imp 1115 89
all 1116
imp 1117 89
= 633 953
imp 1119 89
all 1120
imp 1121 89
+ 958 127
= 17 1123
imp 1124 89
all 1125
imp 1126 89
imp 1127 89
imp 1122 1128
imp 1129 89
imp 1130 89
imp 949 1131
imp 1132 89
imp 1133 89
imp 247 1134
imp 1135 89
imp 1136 89
all 1137
imp 1138 89
imp 1139 89
all 1140
imp 1141 89
* 59 127
= 1143 17
+ 986 1
= 1145 583
imp 1146 89
all 1147
imp 1148 89
= 127 0
imp 1149 1150
+ 583 1
= 1152 590
imp 1153 89
all 1154
imp 1155 89
+ 794 112
= 1157 942
v n15
= 169 1159
imp 1160 89
all 1161
imp 1162 89
imp 1163 286
all 1164
all 1165
v n13
s 1167
* 1168 5
s 1169
= 950 1170
imp 1171 89
all 1172
imp 1173 89
* 1 1170
+ 1175 435
= 17 1176
imp 1177 89
all 1178
imp 1179 89
imp 1180 89
imp 1174 1181
imp 1182 89
imp 1183 89
imp 1166 1184
imp 1185 89
imp 1186 89
imp 247 1187
imp 1188 89
imp 1189 89
all 1190
imp 1191 89
imp 1192 89
all 1193
imp 1194 89
v n14
= 169 1196
imp 1197 89
all 1198
imp 1199 89
imp 1200 286
all 1201
all 1202
v n12
s 1204
* 1205 5
s 1206
= 633 1207
imp 1208 89
all 1209
imp 1210 89
* 1 1207
+ 1212 127
= 17 1213
imp 1214 89
all 1215
imp 1216 89
imp 1217 89
imp 1211 1218
imp 1219 89
imp 1220 89
imp 1203 1221
imp 1222 89
imp 1223 89
imp 247 1224
imp 1225 89
imp 1226 89
all 1227
imp 1228 89
imp 1229 89
all 1230
imp 1231 89
* 59 761
= 1233 17
imp 1234 89
imp 1047 1235
imp 1236 89
imp 1237 89
imp 1232 1238
imp 1239 89
imp 1240 89
imp 1195 1241
imp 1242 89
imp 1243 89
imp 1158 1244
imp 1245 89
imp 1246 89
all 1247
imp 1248 89
imp 1249 89
all 1250
imp 1251 89
imp 1252 89
all 1253
imp 1254 89
imp 1255 89
all 1256
imp 1257 89
imp 1156 1258
imp 1259 89
imp 1151 1260
imp 1261 89
imp 1144 1262
imp 1047 1263
imp 1142 1264
imp 1118 1265
imp 1082 1266
all 1267
all 1268
all 1269
all 1270
all 1271
all 1272
all 1273
= 7 0
imp 1275 89
all 1276
imp 1277 89
= 51 0
imp 1278 1279
+ 0 112
= 1281 127
= 950 988
imp 1283 89
all 1284
imp 1285 89
+ 993 435
= 17 1287
imp 1288 89
all 1289
imp 1290 89
imp 1291 89
imp 1286 1292
imp 1293 89
imp 1294 89
imp 985 1295
imp 1296 89
imp 1297 89
imp 247 1298
imp 1299 89
imp 1300 89
all 1301
imp 1302 89
imp 1303 89
all 1304
imp 1305 89
= 633 234
imp 1307 89
all 1308
imp 1309 89
+ 239 127
= 17 1311
imp 1312 89
all 1313
imp 1314 89
imp 1315 89
imp 1310 1316
imp 1317 89
imp 1318 89
imp 289 1319
imp 1320 89
imp 1321 89
imp 247 1322
imp 1323 89
imp 1324 89
all 1325
imp 1326 89
imp 1327 89
all 1328
imp 1329 89
* 59 51
= 1331 17
imp 1332 89
imp 1047 1333
imp 1334 89
imp 1335 89
imp 1330 1336
imp 1337 89
imp 1338 89
imp 1306 1339
imp 1340 89
imp 1341 89
imp 1282 1342
imp 1343 89
imp 1344 89
all 1345
imp 1346 89
imp 1347 89
all 1348
imp 1349 89
imp 1350 89
all 1351
imp 1352 89
imp 1353 89
all 1354
imp 1355 89
imp 97 1356
imp 1357 89
imp 1280 1358
imp 1359 89
all 1360
imp 186 89
imp 1362 204
all 1363
all 1364
= 736 234
imp 1366 89
all 1367
imp 1368 89
+ 239 112
= 17 1370
imp 1371 89
all 1372
imp 1373 89
imp 1374 89
imp 1369 1375
imp 1376 89
imp 1377 89
imp 289 1378
imp 1379 89
imp 1380 89
imp 247 1381
imp 1382 89
imp 1383 89
all 1384
imp 1385 89
imp 1386 89
all 1387
imp 1388 89
= 1 51
imp 1389 1390
all 1391
= 736 857
imp 1393 89
all 1394
imp 1395 89
+ 862 112
= 17 1397
imp 1398 89
all 1399
imp 1400 89
imp 1401 89
imp 1396 1402
imp 1403 89
imp 1404 89
imp 851 1405
imp 1406 89
imp 1407 89
imp 247 1408
imp 1409 89
imp 1410 89
all 1411
imp 1412 89
imp 1413 89
all 1414
imp 1415 89
= 169 590
imp 1417 89
all 1418
imp 1419 89
imp 1420 286
all 1421
all 1422
* 634 5
s 1424
= 736 1425
imp 1426 89
all 1427
imp 1428 89
* 1 1425
+ 1430 112
= 17 1431
imp 1432 89
all 1433
imp 1434 89
imp 1435 89
imp 1429 1436
imp 1437 89
imp 1438 89
imp 1423 1439
imp 1440 89
imp 1441 89
imp 247 1442
imp 1443 89
imp 1444 89
all 1445
imp 1446 89
imp 1447 89
all 1448
imp 1449 89
* 168 1
= 5 1451
imp 1452 89
imp 1450 1453
imp 1454 89
imp 1455 89
all 1456
imp 1457 89
imp 1416 1458
all 1459
all 1460
= 633 1425
imp 1462 89
all 1463
imp 1464 89
+ 1430 127
= 17 1466
imp 1467 89
all 1468
imp 1469 89
imp 1470 89
imp 1465 1471
imp 1472 89
imp 1473 89
imp 1423 1474
imp 1475 89
imp 1476 89
imp 247 1477
imp 1478 89
imp 1479 89
all 1480
imp 1481 89
imp 1482 89
all 1483
imp 1484 89
imp 1450 104
imp 1485 1486
all 1487
all 1488
all 1489
imp 1047 1144
imp 1142 1491
imp 1118 1492
imp 1082 1493
imp 1262 1494
all 1495
all 1496
all 1497
all 1498
all 1499
all 1500
all 1501
+ 369 17
= 1503 127
= 950 127
imp 1505 89
all 1506
imp 1507 89
imp 1508 905
= 128 435
imp 1510 89
all 1511
imp 1512 89
+ 590 112
= 1514 761
= 169 1167
imp 1516 89
all 1517
imp 1518 89
imp 1519 286
all 1520
all 1521
s 1083
* 1523 5
s 1524
= 950 1525
imp 1526 89
all 1527
imp 1528 89
* 1 1525
+ 1530 435
= 17 1531
imp 1532 89
all 1533
imp 1534 89
imp 1535 89
imp 1529 1536
imp 1537 89
imp 1538 89
imp 1522 1539
imp 1540 89
imp 1541 89
imp 247 1542
imp 1543 89
imp 1544 89
all 1545
imp 1546 89
imp 1547 89
all 1548
imp 1549 89
= 169 1204
imp 1551 89
all 1552
imp 1553 89
imp 1554 286
all 1555
all 1556
s 942
* 1558 5
s 1559
= 633 1560
imp 1561 89
all 1562
imp 1563 89
* 1 1560
+ 1565 127
= 17 1566
imp 1567 89
all 1568
imp 1569 89
imp 1570 89
imp 1564 1571
imp 1572 89
imp 1573 89
imp 1557 1574
imp 1575 89
imp 1576 89
imp 247 1577
imp 1578 89
imp 1579 89
all 1580
imp 1581 89
imp 1582 89
all 1583
imp 1584 89
* 59 435
= 1586 17
imp 1587 89
imp 1047 1588
imp 1589 89
imp 1590 89
imp 1585 1591
imp 1592 89
imp 1593 89
imp 1550 1594
imp 1595 89
imp 1596 89
imp 1515 1597
imp 1598 89
imp 1599 89
all 1600
imp 1601 89
imp 1602 89
all 1603
imp 1604 89
imp 1605 89
all 1606
imp 1607 89
imp 1608 89
all 1609
imp 1610 89
imp 1513 1611
imp 1612 89
imp 1509 1613
imp 1614 89
= 950 632
imp 1616 89
all 1617
imp 1618 89
imp 1619 191
= 633 435
imp 1621 89
all 1622
imp 1623 89
+ 986 112
= 1625 761
= 169 1205
imp 1627 89
all 1628
imp 1629 89
imp 1630 286
all 1631
all 1632
s 1558
* 1634 5
s 1635
= 633 1636
imp 1637 89
all 1638
imp 1639 89
* 1 1636
+ 1641 127
= 17 1642
imp 1643 89
all 1644
imp 1645 89
imp 1646 89
imp 1640 1647
imp 1648 89
imp 1649 89
imp 1633 1650
imp 1651 89
imp 1652 89
imp 247 1653
imp 1654 89
imp 1655 89
all 1656
imp 1657 89
imp 1658 89
all 1659
imp 1660 89
imp 1144 89
imp 1047 1662
imp 1663 89
imp 1664 89
imp 1661 1665
imp 1666 89
imp 1667 89
imp 1550 1668
imp 1669 89
imp 1670 89
imp 1626 1671
imp 1672 89
imp 1673 89
all 1674
imp 1675 89
imp 1676 89
all 1677
imp 1678 89
imp 1679 89
all 1680
imp 1681 89
imp 1682 89
all 1683
imp 1684 89
imp 1624 1685
imp 1686 89
imp 1620 1687
imp 1688 89
s 634
+ 1690 1
= 1691 632
imp 1692 89
all 1693
imp 1694 89
imp 1695 216
= 1625 951
= 169 1168
imp 1698 89
all 1699
imp 1700 89
imp 1701 286
all 1702
all 1703
s 1523
* 1705 5
s 1706
= 950 1707
imp 1708 89
all 1709
imp 1710 89
* 1 1707
+ 1712 435
= 17 1713
imp 1714 89
all 1715
imp 1716 89
imp 1717 89
imp 1711 1718
imp 1719 89
imp 1720 89
imp 1704 1721
imp 1722 89
imp 1723 89
imp 247 1724
imp 1725 89
imp 1726 89
all 1727
imp 1728 89
imp 1729 89
all 1730
imp 1731 89
+ 435 127
* 59 1733
= 1734 17
imp 1735 89
imp 1047 1736
imp 1737 89
imp 1738 89
imp 1661 1739
imp 1740 89
imp 1741 89
imp 1732 1742
imp 1743 89
imp 1744 89
imp 1697 1745
imp 1746 89
imp 1747 89
all 1748
imp 1749 89
imp 1750 89
all 1751
imp 1752 89
imp 1753 89
all 1754
imp 1755 89
imp 1756 89
all 1757
imp 1758 89
imp 638 1759
imp 1760 89
imp 1696 1761
imp 1762 89
imp 1689 1763
imp 1615 1764
imp 1504 1765
all 1766
all 1767
all 1768
all 1769
all 1770
imp 843 315
all 1772
all 1773
= 736 17
imp 1775 89
all 1776
imp 1777 89
imp 1778 191
imp 1142 1665
imp 1780 89
imp 1781 89
imp 1118 1782
imp 1783 89
imp 1784 89
imp 1082 1785
imp 1786 89
imp 1787 89
all 1788
imp 1789 89
imp 1790 89
all 1791
imp 1792 89
imp 1793 89
all 1794
imp 1795 89
imp 1796 89
all 1797
imp 1798 89
imp 446 1799
imp 1800 89
imp 1779 1801
imp 1802 89
imp 1803 191
imp 1778 1804
all 1805
all 1806
all 1807
= 633 112
imp 1809 89
all 1810
imp 1811 89
imp 1812 905
= 113 127
imp 1814 89
all 1815
imp 1816 89
+ 583 112
= 1818 590
= 950 1560
imp 1820 89
all 1821
imp 1822 89
+ 1565 435
= 17 1824
imp 1825 89
all 1826
imp 1827 89
imp 1828 89
imp 1823 1829
imp 1830 89
imp 1831 89
imp 1557 1832
imp 1833 89
imp 1834 89
imp 247 1835
imp 1836 89
imp 1837 89
all 1838
imp 1839 89
imp 1840 89
all 1841
imp 1842 89
= 633 1093
imp 1844 89
all 1845
imp 1846 89
+ 1098 127
= 17 1848
imp 1849 89
all 1850
imp 1851 89
imp 1852 89
imp 1847 1853
imp 1854 89
imp 1855 89
imp 1090 1856
imp 1857 89
imp 1858 89
imp 247 1859
imp 1860 89
imp 1861 89
all 1862
imp 1863 89
imp 1864 89
all 1865
imp 1866 89
imp 1867 1591
imp 1868 89
imp 1869 89
imp 1843 1870
imp 1871 89
imp 1872 89
imp 1819 1873
imp 1874 89
imp 1875 89
all 1876
imp 1877 89
imp 1878 89
all 1879
imp 1880 89
imp 1881 89
all 1882
imp 1883 89
imp 1884 89
all 1885
imp 1886 89
imp 1817 1887
imp 1888 89
imp 1813 1889
imp 1890 89
imp 1812 191
imp 1867 1665
imp 1893 89
imp 1894 89
imp 1843 1895
imp 1896 89
imp 1897 89
imp 1819 1898
imp 1899 89
imp 1900 89
all 1901
imp 1902 89
imp 1903 89
all 1904
imp 1905 89
imp 1906 89
all 1907
imp 1908 89
imp 1909 89
all 1910
imp 1911 89
imp 1817 1912
imp 1913 89
imp 1892 1914
imp 1915 89
imp 1916 104
imp 1891 1917
all 1918
all 1919
all 1920
all 1921
imp 180 1279
= 940 127
imp 1013 1336
imp 1925 89
imp 1926 89
imp 1306 1927
imp 1928 89
imp 1929 89
imp 1924 1930
imp 1931 89
imp 1932 89
all 1933
imp 1934 89
imp 1935 89
all 1936
imp 1937 89
imp 1938 89
all 1939
imp 1940 89
imp 1941 89
all 1942
imp 1943 89
imp 92 1944
imp 1945 89
imp 1923 1946
imp 1947 89
all 1948
= 633 369
imp 1950 89
all 1951
imp 1952 89
imp 1953 191
= 736 127
imp 1955 89
all 1956
imp 1957 89
+ 844 112
= 1959 590
= 169 1523
imp 1961 89
all 1962
imp 1963 89
imp 1964 286
all 1965
all 1966
s 1091
* 1968 5
s 1969
= 633 1970
imp 1971 89
all 1972
imp 1973 89
* 1 1970
+ 1975 127
= 17 1976
imp 1977 89
all 1978
imp 1979 89
imp 1980 89
imp 1974 1981
imp 1982 89
imp 1983 89
imp 1967 1984
imp 1985 89
imp 1986 89
imp 247 1987
imp 1988 89
imp 1989 89
all 1990
imp 1991 89
imp 1992 89
all 1993
imp 1994 89
imp 1995 1665
imp 1996 89
imp 1997 89
imp 1843 1998
imp 1999 89
imp 2000 89
imp 1960 2001
imp 2002 89
imp 2003 89
all 2004
imp 2005 89
imp 2006 89
all 2007
imp 2008 89
imp 2009 89
all 2010
imp 2011 89
imp 2012 89
all 2013
imp 2014 89
imp 1958 2015
imp 2016 89
imp 1954 2017
imp 2018 89
+ 855 1
= 2020 369
imp 2021 89
all 2022
imp 2023 89
imp 2024 216
= 736 632
imp 2026 89
all 2027
imp 2028 89
= 1959 986
= 950 1636
imp 2031 89
all 2032
imp 2033 89
+ 1641 435
= 17 2035
imp 2036 89
all 2037
imp 2038 89
imp 2039 89
imp 2034 2040
imp 2041 89
imp 2042 89
imp 1633 2043
imp 2044 89
imp 2045 89
imp 247 2046
imp 2047 89
imp 2048 89
all 2049
imp 2050 89
imp 2051 89
all 2052
imp 2053 89
imp 1995 1739
imp 2055 89
imp 2056 89
imp 2054 2057
imp 2058 89
imp 2059 89
imp 2030 2060
imp 2061 89
imp 2062 89
all 2063
imp 2064 89
imp 2065 89
all 2066
imp 2067 89
imp 2068 89
all 2069
imp 2070 89
imp 2071 89
all 2072
imp 2073 89
imp 2029 2074
imp 2075 89
imp 2025 2076
imp 2077 89
imp 2019 2078
imp 1891 2079
all 2080
all 2081
all 2082
all 2083
imp 1803 89
all 2085
imp 2086 89
all 2087
all 2088
imp 1450 89
all 2090
hyp
spec 888 5 2092
+ 844 1
= 2094 1560
imp 2095 89
all 2096
imp 2097 89
+ 1565 583
= 17 2099
imp 2100 89
all 2101
imp 2102 89
imp 2103 89
imp 2098 2104
imp 2105 89
imp 2106 89
imp 1557 2107
imp 2108 89
imp 2109 89
imp 247 2110
imp 2111 89
imp 2112 89
all 2113
imp 2114 89
imp 2115 89
all 2116
imp 2117 89
= 950 1970
imp 2119 89
all 2120
imp 2121 89
+ 1975 435
= 17 2123
imp 2124 89
all 2125
imp 2126 89
imp 2127 89
imp 2122 2128
imp 2129 89
imp 2130 89
imp 1967 2131
imp 2132 89
imp 2133 89
imp 247 2134
imp 2135 89
imp 2136 89
all 2137
imp 2138 89
imp 2139 89
all 2140
imp 2141 89
s 951
+ 2143 1
= 2144 590
imp 2145 89
all 2146
imp 2147 89
imp 2148 191
+ 590 1
= 2150 951
imp 2151 89
all 2152
imp 2153 89
+ 942 112
= 2155 1523
v n16
s 2157
= 169 2158
imp 2159 89
all 2160
imp 2161 89
imp 2162 286
all 2163
all 2164
s 1196
s 2166
* 2167 5
s 2168
= 950 2169
imp 2170 89
all 2171
imp 2172 89
* 1 2169
+ 2174 435
= 17 2175
imp 2176 89
all 2177
imp 2178 89
imp 2179 89
imp 2173 2180
imp 2181 89
imp 2182 89
imp 2165 2183
imp 2184 89
imp 2185 89
imp 247 2186
imp 2187 89
imp 2188 89
all 2189
imp 2190 89
imp 2191 89
all 2192
imp 2193 89
= 633 1170
imp 2195 89
all 2196
imp 2197 89
+ 1175 127
= 17 2199
imp 2200 89
all 2201
imp 2202 89
imp 2203 89
imp 2198 2204
imp 2205 89
imp 2206 89
imp 1166 2207
imp 2208 89
imp 2209 89
imp 247 2210
imp 2211 89
imp 2212 89
all 2213
imp 2214 89
imp 2215 89
all 2216
imp 2217 89
imp 2218 1665
imp 2219 89
imp 2220 89
imp 2194 2221
imp 2222 89
imp 2223 89
imp 2156 2224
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
imp 2154 2238
imp 2239 89
imp 2149 2240
imp 2241 89
= 127 59
imp 2243 89
imp 2242 2244
imp 2245 89
imp 2246 89
imp 922 2247
imp 2248 89
imp 2249 89
imp 2142 2250
imp 2251 89
imp 2252 89
imp 2118 2253
imp 2254 89
imp 2255 89
all 2256
imp 2257 89
imp 2258 89
all 2259
imp 2260 89
imp 2261 89
all 2262
imp 2263 89
imp 2264 89
all 2265
imp 2266 89
imp 2267 89
all 2268
imp 2269 89
= 169 986
imp 2271 89
all 2272
imp 2273 89
imp 2274 286
all 2275
all 2276
* 1690 5
s 2278
= 736 2279
imp 2280 89
all 2281
imp 2282 89
* 1 2279
+ 2284 112
= 17 2285
imp 2286 89
all 2287
imp 2288 89
imp 2289 89
imp 2283 2290
imp 2291 89
imp 2292 89
imp 2277 2293
imp 2294 89
imp 2295 89
imp 247 2296
imp 2297 89
imp 2298 89
all 2299
imp 2300 89
imp 2301 89
all 2302
imp 2303 89
imp 2304 89
all 2305
spec 888 6 2092
= 2094 1525
imp 2308 89
all 2309
imp 2310 89
+ 1530 583
= 17 2312
imp 2313 89
all 2314
imp 2315 89
imp 2316 89
imp 2311 2317
imp 2318 89
imp 2319 89
imp 1522 2320
imp 2321 89
imp 2322 89
imp 247 2323
imp 2324 89
imp 2325 89
all 2326
imp 2327 89
imp 2328 89
all 2329
imp 2330 89
+ 1968 1
= 2332 761
imp 2333 89
all 2334
imp 2335 89
imp 2336 191
+ 761 1
= 2338 1091
imp 2339 89
all 2340
imp 2341 89
+ 1083 112
= 2343 1205
v n17
s 2345
= 169 2346
imp 2347 89
all 2348
imp 2349 89
imp 2350 286
all 2351
all 2352
s 1159
s 2354
* 2355 5
s 2356
= 950 2357
imp 2358 89
all 2359
imp 2360 89
* 1 2357
+ 2362 435
= 17 2363
imp 2364 89
all 2365
imp 2366 89
imp 2367 89
imp 2361 2368
imp 2369 89
imp 2370 89
imp 2353 2371
imp 2372 89
imp 2373 89
imp 247 2374
imp 2375 89
imp 2376 89
all 2377
imp 2378 89
imp 2379 89
all 2380
imp 2381 89
= 169 2157
imp 2383 89
all 2384
imp 2385 89
imp 2386 286
all 2387
all 2388
* 2166 5
s 2390
= 633 2391
imp 2392 89
all 2393
imp 2394 89
* 1 2391
+ 2396 127
= 17 2397
imp 2398 89
all 2399
imp 2400 89
imp 2401 89
imp 2395 2402
imp 2403 89
imp 2404 89
imp 2389 2405
imp 2406 89
imp 2407 89
imp 247 2408
imp 2409 89
imp 2410 89
all 2411
imp 2412 89
imp 2413 89
all 2414
imp 2415 89
imp 2416 1665
imp 2417 89
imp 2418 89
imp 2382 2419
imp 2420 89
imp 2421 89
imp 2344 2422
imp 2423 89
imp 2424 89
all 2425
imp 2426 89
imp 2427 89
all 2428
imp 2429 89
imp 2430 89
all 2431
imp 2432 89
imp 2433 89
all 2434
imp 2435 89
imp 2342 2436
imp 2437 89
imp 2337 2438
imp 2439 89
imp 2440 2244
imp 2441 89
imp 2442 89
imp 922 2443
imp 2444 89
imp 2445 89
imp 2054 2446
imp 2447 89
imp 2448 89
imp 2331 2449
imp 2450 89
imp 2451 89
all 2452
imp 2453 89
imp 2454 89
all 2455
imp 2456 89
imp 2457 89
all 2458
imp 2459 89
imp 2460 89
all 2461
imp 2462 89
imp 2463 89
all 2464
imp 2465 89
= 890 127
imp 2467 89
imp 494 2468
imp 2469 89
imp 2470 89
all 2471
imp 2472 89
imp 311 2473
imp 2474 89
imp 928 2475
imp 2476 89
imp 2477 89
all 2478
imp 2479 89
spec 936 5 2092
spec 2480 1 2481
= 2094 1207
imp 2483 89
all 2484
imp 2485 89
+ 1212 583
= 17 2487
imp 2488 89
all 2489
imp 2490 89
imp 2491 89
imp 2486 2492
imp 2493 89
imp 2494 89
imp 1203 2495
imp 2496 89
imp 2497 89
imp 247 2498
imp 2499 89
imp 2500 89
all 2501
imp 2502 89
imp 2503 89
all 2504
imp 2505 89
+ 1634 1
= 2507 794
imp 2508 89
all 2509
imp 2510 89
imp 2511 191
+ 794 1
= 2513 1558
imp 2514 89
all 2515
imp 2516 89
+ 1204 112
= 2518 1168
v n18
s 2520
= 169 2521
imp 2522 89
all 2523
imp 2524 89
imp 2525 286
all 2526
all 2527
s 2158
* 2529 5
s 2530
= 950 2531
imp 2532 89
all 2533
imp 2534 89
* 1 2531
+ 2536 435
= 17 2537
imp 2538 89
all 2539
imp 2540 89
imp 2541 89
imp 2535 2542
imp 2543 89
imp 2544 89
imp 2528 2545
imp 2546 89
imp 2547 89
imp 247 2548
imp 2549 89
imp 2550 89
all 2551
imp 2552 89
imp 2553 89
all 2554
imp 2555 89
= 169 2345
imp 2557 89
all 2558
imp 2559 89
imp 2560 286
all 2561
all 2562
* 2354 5
s 2564
= 633 2565
imp 2566 89
all 2567
imp 2568 89
* 1 2565
+ 2570 127
= 17 2571
imp 2572 89
all 2573
imp 2574 89
imp 2575 89
imp 2569 2576
imp 2577 89
imp 2578 89
imp 2563 2579
imp 2580 89
imp 2581 89
imp 247 2582
imp 2583 89
imp 2584 89
all 2585
imp 2586 89
imp 2587 89
all 2588
imp 2589 89
imp 2590 1665
imp 2591 89
imp 2592 89
imp 2556 2593
imp 2594 89
imp 2595 89
imp 2519 2596
imp 2597 89
imp 2598 89
all 2599
imp 2600 89
imp 2601 89
all 2602
imp 2603 89
imp 2604 89
all 2605
imp 2606 89
imp 2607 89
all 2608
imp 2609 89
imp 2517 2610
imp 2611 89
imp 2512 2612
imp 2613 89
imp 2614 2244
imp 2615 89
imp 2616 89
imp 922 2617
imp 2618 89
imp 2619 89
imp 1732 2620
imp 2621 89
imp 2622 89
imp 2506 2623
imp 2624 89
imp 2625 89
all 2626
imp 2627 89
imp 2628 89
all 2629
imp 2630 89
imp 2631 89
all 2632
imp 2633 89
imp 2634 89
all 2635
imp 2636 89
imp 2637 89
all 2638
imp 2639 89
s 844
+ 2641 1
= 2642 435
imp 2643 89
all 2644
imp 2645 89
imp 2646 191
+ 435 1
= 2648 844
imp 2649 89
all 2650
imp 2651 89
+ 761 112
= 2653 1091
= 169 2166
imp 2655 89
all 2656
imp 2657 89
imp 2658 286
all 2659
all 2660
s 1205
* 2662 5
s 2663
= 950 2664
imp 2665 89
all 2666
imp 2667 89
* 1 2664
+ 2669 435
= 17 2670
imp 2671 89
all 2672
imp 2673 89
imp 2674 89
imp 2668 2675
imp 2676 89
imp 2677 89
imp 2661 2678
imp 2679 89
imp 2680 89
imp 247 2681
imp 2682 89
imp 2683 89
all 2684
imp 2685 89
imp 2686 89
all 2687
imp 2688 89
= 633 1525
imp 2690 89
all 2691
imp 2692 89
+ 1530 127
= 17 2694
imp 2695 89
all 2696
imp 2697 89
imp 2698 89
imp 2693 2699
imp 2700 89
imp 2701 89
imp 1522 2702
imp 2703 89
imp 2704 89
imp 247 2705
imp 2706 89
imp 2707 89
all 2708
imp 2709 89
imp 2710 89
all 2711
imp 2712 89
imp 2713 1665
imp 2714 89
imp 2715 89
imp 2689 2716
imp 2717 89
imp 2718 89
imp 2654 2719
imp 2720 89
imp 2721 89
all 2722
imp 2723 89
imp 2724 89
all 2725
imp 2726 89
imp 2727 89
all 2728
imp 2729 89
imp 2730 89
all 2731
imp 2732 89
imp 2652 2733
imp 2734 89
imp 2647 2735
imp 2736 89
imp 2737 89
all 2738
s 986
+ 2740 1
= 2741 17
imp 2742 89
all 2743
imp 2744 89
imp 2745 191
= 25 986
imp 2747 89
all 2748
imp 2749 89
= 1081 1558
= 169 2354
imp 2752 89
all 2753
imp 2754 89
imp 2755 286
all 2756
all 2757
s 1168
* 2759 5
s 2760
= 950 2761
imp 2762 89
all 2763
imp 2764 89
* 1 2761
+ 2766 435
= 17 2767
imp 2768 89
all 2769
imp 2770 89
imp 2771 89
imp 2765 2772
imp 2773 89
imp 2774 89
imp 2758 2775
imp 2776 89
imp 2777 89
imp 247 2778
imp 2779 89
imp 2780 89
all 2781
imp 2782 89
imp 2783 89
all 2784
imp 2785 89
imp 2786 1782
imp 2787 89
imp 2788 89
imp 2751 2789
imp 2790 89
imp 2791 89
all 2792
imp 2793 89
imp 2794 89
all 2795
imp 2796 89
imp 2797 89
all 2798
imp 2799 89
imp 2800 89
all 2801
imp 2802 89
imp 2750 2803
imp 2804 89
imp 2746 2805
imp 2806 89
imp 2807 89
all 2808
imp 2809 89
spec 2088 632 2092
spec 2810 112 2811
= 2094 1170
imp 2813 89
all 2814
imp 2815 89
+ 1175 583
= 17 2817
imp 2818 89
all 2819
imp 2820 89
imp 2821 89
imp 2816 2822
imp 2823 89
imp 2824 89
imp 1166 2825
imp 2826 89
imp 2827 89
imp 247 2828
imp 2829 89
imp 2830 89
all 2831
imp 2832 89
imp 2833 89
all 2834
imp 2835 89
+ 1705 1
= 2837 942
imp 2838 89
all 2839
imp 2840 89
imp 2841 191
+ 942 1
= 2843 1523
imp 2844 89
all 2845
imp 2846 89
+ 1167 112
= 2848 2166
v n19
s 2850
= 169 2851
imp 2852 89
all 2853
imp 2854 89
imp 2855 286
all 2856
all 2857
s 2346
* 2859 5
s 2860
= 950 2861
imp 2862 89
all 2863
imp 2864 89
* 1 2861
+ 2866 435
= 17 2867
imp 2868 89
all 2869
imp 2870 89
imp 2871 89
imp 2865 2872
imp 2873 89
imp 2874 89
imp 2858 2875
imp 2876 89
imp 2877 89
imp 247 2878
imp 2879 89
imp 2880 89
all 2881
imp 2882 89
imp 2883 89
all 2884
imp 2885 89
= 169 2520
imp 2887 89
all 2888
imp 2889 89
imp 2890 286
all 2891
all 2892
* 2158 5
s 2894
= 633 2895
imp 2896 89
all 2897
imp 2898 89
* 1 2895
+ 2900 127
= 17 2901
imp 2902 89
all 2903
imp 2904 89
imp 2905 89
imp 2899 2906
imp 2907 89
imp 2908 89
imp 2893 2909
imp 2910 89
imp 2911 89
imp 247 2912
imp 2913 89
imp 2914 89
all 2915
imp 2916 89
imp 2917 89
all 2918
imp 2919 89
imp 2920 1665
imp 2921 89
imp 2922 89
imp 2886 2923
imp 2924 89
imp 2925 89
imp 2849 2926
imp 2927 89
imp 2928 89
all 2929
imp 2930 89
imp 2931 89
all 2932
imp 2933 89
imp 2934 89
all 2935
imp 2936 89
imp 2937 89
all 2938
imp 2939 89
imp 2847 2940
imp 2941 89
imp 2842 2942
imp 2943 89
imp 2944 2244
imp 2945 89
imp 2946 89
imp 922 2947
imp 2948 89
imp 2949 89
imp 2689 2950
imp 2951 89
imp 2952 89
imp 2836 2953
imp 2954 89
imp 2955 89
all 2956
imp 2957 89
imp 2958 89
all 2959
imp 2960 89
imp 2961 89
all 2962
imp 2963 89
imp 2964 89
all 2965
imp 2966 89
imp 2967 89
all 2968
imp 2969 89
* 435 127
= 2971 59
imp 2972 89
imp 2614 2973
imp 2974 89
imp 2975 89
imp 922 2976
imp 2977 89
imp 2978 89
imp 1732 2979
imp 2980 89
imp 2981 89
imp 2506 2982
imp 2983 89
imp 2984 89
all 2985
imp 2986 89
imp 2987 89
all 2988
imp 2989 89
imp 2990 89
all 2991
imp 2992 89
imp 2993 89
all 2994
imp 2995 89
spec 2968 59 2092
+ 1091 1
= 2998 1525
imp 2999 89
all 3000
imp 3001 89
+ 1530 794
= 17 3003
imp 3004 89
all 3005
imp 3006 89
imp 3007 89
imp 3002 3008
imp 3009 89
imp 3010 89
imp 1522 3011
imp 3012 89
imp 3013 89
imp 247 3014
imp 3015 89
imp 3016 89
all 3017
imp 3018 89
imp 3019 89
all 3020
imp 3021 89
= 911 590
imp 3023 89
imp 910 3024
imp 3025 89
imp 3026 89
all 3027
imp 3028 89
imp 564 3029
imp 3030 89
imp 906 3031
imp 3032 89
* 127 112
= 3034 59
imp 3035 89
imp 2440 3036
imp 3037 89
imp 3038 89
imp 3033 3039
imp 3040 89
imp 3041 89
imp 2054 3042
imp 3043 89
imp 3044 89
imp 3022 3045
imp 3046 89
imp 3047 89
all 3048
imp 3049 89
imp 3050 89
all 3051
imp 3052 89
imp 3053 89
all 3054
imp 3055 89
spec 2994 112 2092
+ 951 1
= 3058 1560
imp 3059 89
all 3060
imp 3061 89
+ 1565 761
= 17 3063
imp 3064 89
all 3065
imp 3066 89
imp 3067 89
imp 3062 3068
imp 3069 89
imp 3070 89
imp 1557 3071
imp 3072 89
imp 3073 89
imp 247 3074
imp 3075 89
imp 3076 89
all 3077
imp 3078 89
imp 3079 89
all 3080
imp 3081 89
= 1145 1970
imp 3083 89
all 3084
imp 3085 89
+ 1975 590
= 17 3087
imp 3088 89
all 3089
imp 3090 89
imp 3091 89
imp 3086 3092
imp 3093 89
imp 3094 89
imp 1967 3095
imp 3096 89
imp 3097 89
imp 247 3098
imp 3099 89
imp 3100 89
all 3101
imp 3102 89
imp 3103 89
all 3104
imp 3105 89
imp 1150 905
= 302 435
imp 3108 89
all 3109
imp 3110 89
= 7 583
imp 3112 89
all 3113
imp 3114 89
* 435 17
+ 3116 1
= 3117 583
imp 3118 89
imp 3115 3119
imp 3120 89
imp 3121 89
all 3122
imp 3123 89
imp 3111 3124
imp 3125 89
imp 3107 3126
imp 3127 89
= 419 59
imp 3129 89
imp 2242 3130
imp 3131 89
imp 3132 89
imp 3128 3133
imp 3134 89
imp 3135 89
imp 3106 3136
imp 3137 89
imp 3138 89
imp 3082 3139
imp 3140 89
imp 3141 89
all 3142
imp 3143 89
imp 3144 89
all 3145
imp 3146 89
spec 3054 17 2092
= 1145 1093
imp 3149 89
all 3150
imp 3151 89
+ 1098 590
= 17 3153
imp 3154 89
all 3155
imp 3156 89
imp 3157 89
imp 3152 3158
imp 3159 89
imp 3160 89
imp 1090 3161
imp 3162 89
imp 3163 89
imp 247 3164
imp 3165 89
imp 3166 89
all 3167
imp 3168 89
imp 3169 89
all 3170
imp 3171 89
= 169 1558
imp 3173 89
all 3174
imp 3175 89
imp 3176 286
all 3177
all 3178
* 2143 5
s 3180
= 2094 3181
imp 3182 89
all 3183
imp 3184 89
* 1 3181
+ 3186 583
= 17 3187
imp 3188 89
all 3189
imp 3190 89
imp 3191 89
imp 3185 3192
imp 3193 89
imp 3194 89
imp 3179 3195
imp 3196 89
imp 3197 89
imp 247 3198
imp 3199 89
imp 3200 89
all 3201
imp 3202 89
imp 3203 89
all 3204
imp 3205 89
= 112 0
imp 3207 904
= 7 435
imp 3209 89
all 3210
imp 3211 89
+ 3034 1
= 3213 435
imp 3214 89
imp 3212 3215
imp 3216 89
imp 3217 89
all 3218
imp 3219 89
imp 430 3220
imp 3221 89
imp 3208 3222
imp 3223 89
= 2741 583
imp 3225 89
all 3226
imp 3227 89
imp 3228 191
= 1152 986
imp 3230 89
all 3231
imp 3232 89
= 1157 1558
imp 1232 1665
imp 3235 89
imp 3236 89
imp 2786 3237
imp 3238 89
imp 3239 89
imp 3234 3240
imp 3241 89
imp 3242 89
all 3243
imp 3244 89
imp 3245 89
all 3246
imp 3247 89
imp 3248 89
all 3249
imp 3250 89
imp 3251 89
all 3252
imp 3253 89
imp 3233 3254
imp 3255 89
imp 3229 3256
imp 3257 89
= 69 70
imp 3259 89
imp 3258 3260
imp 3261 89
imp 3262 89
imp 3224 3263
imp 3264 89
imp 3265 89
imp 3206 3266
imp 3267 89
imp 3268 89
imp 3172 3269
imp 3270 89
imp 3271 89
all 3272
imp 3273 89
spec 3145 5 2092
= 2094 953
imp 3276 89
all 3277
imp 3278 89
+ 958 583
= 17 3280
imp 3281 89
all 3282
imp 3283 89
imp 3284 89
imp 3279 3285
imp 3286 89
imp 3287 89
imp 949 3288
imp 3289 89
imp 3290 89
imp 247 3291
imp 3292 89
imp 3293 89
all 3294
imp 3295 89
imp 3296 89
all 3297
imp 3298 89
= 169 1091
imp 3300 89
all 3301
imp 3302 89
imp 3303 286
all 3304
all 3305
* 2740 5
s 3307
= 950 3308
imp 3309 89
all 3310
imp 3311 89
* 1 3308
+ 3313 435
= 17 3314
imp 3315 89
all 3316
imp 3317 89
imp 3318 89
imp 3312 3319
imp 3320 89
imp 3321 89
imp 3306 3322
imp 3323 89
imp 3324 89
imp 247 3325
imp 3326 89
imp 3327 89
all 3328
imp 3329 89
imp 3330 89
all 3331
imp 3332 89
= 59 59
imp 3334 89
imp 2737 3335
imp 3336 89
imp 3337 89
imp 922 3338
imp 3339 89
imp 3340 89
imp 3333 3341
imp 3342 89
imp 3343 89
imp 3299 3344
imp 3345 89
spec 3272 1 2092
mp 3299 2092 2092
mp 3333 2092 2092
mp 922 2092 2092
mp 2737 2092 2092
refl 59
law 3352
mp 3334 3351 3353
intro 3354
mp 3337 3350 3355
intro 3356
mp 3340 3349 3357
intro 3358
mp 3343 3348 3359
intro 3360
mp 3346 3347 3361
intro 3362
mp 3274 3275 3363
intro 3364
mp 3147 3148 3365
intro 3366
mp 3056 3057 3367
intro 3368
mp 2996 2997 3369
intro 3370
mp 2970 2092 3371
intro 3372
gen 3373
mp 2739 2812 3374
intro 3375
dne 3376
mp 2640 2092 3377
intro 3378
gen 3379
mp 934 2482 3380
intro 3381
dne 3382
mp 2466 2092 3383
intro 3384
gen 3385
mp 2306 2307 3386
intro 3387
dne 3388
mp 2270 2092 3389
intro 3390
gen 3391
mp 2091 2093 3392
intro 3393
dne 3394
gen 3395
gen 3396
intro 3397
s 369
+ 3399 1
= 3400 17
imp 3401 89
all 3402
imp 3403 89
imp 3404 191
= 25 369
imp 3406 89
all 3407
imp 3408 89
= 1081 844
imp 2142 1782
imp 3411 89
imp 3412 89
imp 3410 3413
imp 3414 89
imp 3415 89
all 3416
imp 3417 89
imp 3418 89
all 3419
imp 3420 89
imp 3421 89
all 3422
imp 3423 89
imp 3424 89
all 3425
imp 3426 89
imp 3409 3427
imp 3428 89
imp 3405 3429
imp 3430 89
imp 3431 89
all 3432
imp 3433 89
all 3434
imp 2088 3435
all 3436
imp 311 191
= 25 0
imp 3439 89
all 3440
imp 3441 89
= 1081 0
= 950 234
imp 3444 89
all 3445
imp 3446 89
+ 239 435
= 17 3448
imp 3449 89
all 3450
imp 3451 89
imp 3452 89
imp 3447 3453
imp 3454 89
imp 3455 89
imp 289 3456
imp 3457 89
imp 3458 89
imp 247 3459
imp 3460 89
imp 3461 89
all 3462
imp 3463 89
imp 3464 89
all 3465
imp 3466 89
imp 3467 1782
imp 3468 89
imp 3469 89
imp 3443 3470
imp 3471 89
imp 3472 89
all 3473
imp 3474 89
imp 3475 89
all 3476
imp 3477 89
imp 3478 89
all 3479
imp 3480 89
imp 3481 89
all 3482
imp 3483 89
imp 3442 3484
imp 3485 89
imp 3438 3486
imp 3487 89
imp 3488 89
all 3489
imp 3490 89
all 3491
ind 2088
imp 315 938
imp 216 89
all 3495
imp 3496 89
= 940 0
imp 3467 1056
imp 3499 89
imp 3500 89
imp 3498 3501
imp 3502 89
imp 3503 89
all 3504
imp 3505 89
imp 3506 89
all 3507
imp 3508 89
imp 3509 89
all 3510
imp 3511 89
imp 3512 89
all 3513
imp 3514 89
imp 3497 3515
imp 3516 89
imp 3494 3517
imp 3518 89
spec 3489 0 2092
imp 315 3519
spec 1079 0 2092
spec 3521 1 3522
= 0 1
imp 3524 89
imp 3525 315
imp 97 3526
spec 210 0 2092
spec 3527 1 3528
spec 97 1 2092
mp 97 3529 3530
refl 0
law 3532
subst 191 0 1 2092 3533
mp 191 2092 3534
intro 3535
mp 3525 3531 3536
mp 315 3523 3537
mp 3519 3520 3538
intro 3539
mp 3491 2092 3540
intro 3541
imp 315 1279
imp 3467 1927
imp 3544 89
imp 3545 89
imp 3498 3546
imp 3547 89
imp 3548 89
all 3549
imp 3550 89
imp 3551 89
all 3552
imp 3553 89
imp 3554 89
all 3555
imp 3556 89
imp 3557 89
all 3558
imp 3559 89
imp 3497 3560
imp 3561 89
imp 3543 3562
imp 3563 89
spec 3489 51 2092
= 1 5
refl 1
law 3567
subst 3566 1 0 2092 3568
spec 1360 0 2092
subst 3564 0 1 3569 3570
mp 3564 3565 3571
intro 3572
mp 3491 2092 3573
intro 3574
mp 192 3542 3575
intro 3576
dne 3577
gen 3578
mp 3492 3493 3579
spec 198 1 2092
mp 192 3581 2092
= 2020 112
imp 3583 89
all 3584
imp 3585 89
imp 3586 191
= 113 632
imp 3588 89
all 3589
imp 3590 89
= 1818 986
imp 2054 1895
imp 3593 89
imp 3594 89
imp 3592 3595
imp 3596 89
imp 3597 89
all 3598
imp 3599 89
imp 3600 89
all 3601
imp 3602 89
imp 3603 89
all 3604
imp 3605 89
imp 3606 89
all 3607
imp 3608 89
imp 3591 3609
imp 3610 89
imp 3587 3611
imp 3612 89
imp 3613 89
all 3614
imp 3615 89
= 633 17
imp 3617 89
all 3618
imp 3619 89
imp 3620 191
= 25 127
imp 3622 89
all 3623
imp 3624 89
= 1081 590
imp 1843 1782
imp 3627 89
imp 3628 89
imp 3626 3629
imp 3630 89
imp 3631 89
all 3632
imp 3633 89
imp 3634 89
all 3635
imp 3636 89
imp 3637 89
all 3638
imp 3639 89
imp 3640 89
all 3641
imp 3642 89
imp 3625 3643
imp 3644 89
imp 3621 3645
imp 3646 89
imp 3647 89
all 3648
= 950 17
imp 3650 89
all 3651
imp 3652 89
imp 3653 191
= 25 435
imp 3655 89
all 3656
imp 3657 89
= 1081 761
imp 1550 1782
imp 3660 89
imp 3661 89
imp 3659 3662
imp 3663 89
imp 3664 89
all 3665
imp 3666 89
imp 3667 89
all 3668
imp 3669 89
imp 3670 89
all 3671
imp 3672 89
imp 3673 89
all 3674
imp 3675 89
imp 3658 3676
imp 3677 89
imp 3654 3678
imp 3679 89
imp 3680 89
all 3681
imp 3682 89
spec 3683 1 2092
= 1691 127
imp 3685 89
all 3686
imp 3687 89
imp 3688 191
= 128 634
imp 3690 89
all 3691
imp 3692 89
= 1514 951
imp 1585 1665
imp 3695 89
imp 3696 89
imp 1732 3697
imp 3698 89
imp 3699 89
imp 3694 3700
imp 3701 89
imp 3702 89
all 3703
imp 3704 89
imp 3705 89
all 3706
imp 3707 89
imp 3708 89
all 3709
imp 3710 89
imp 3711 89
all 3712
imp 3713 89
imp 3693 3714
imp 3715 89
imp 3689 3716
imp 3717 89
imp 3718 89
all 3719
imp 3720 89
= 950 369
imp 3722 89
all 3723
imp 3724 89
imp 3725 191
= 736 435
imp 3727 89
all 3728
imp 3729 89
= 1959 761
imp 1550 1998
imp 3732 89
imp 3733 89
imp 3731 3734
imp 3735 89
imp 3736 89
all 3737
imp 3738 89
imp 3739 89
all 3740
imp 3741 89
imp 3742 89
all 3743
imp 3744 89
imp 3745 89
all 3746
imp 3747 89
imp 3730 3748
imp 3749 89
imp 3726 3750
imp 3751 89
imp 3752 89
all 3753
= 2094 17
imp 3755 89
all 3756
imp 3757 89
imp 3758 191
= 25 583
imp 3760 89
all 3761
imp 3762 89
= 1081 794
= 950 1207
imp 3765 89
all 3766
imp 3767 89
+ 1212 435
= 17 3769
imp 3770 89
all 3771
imp 3772 89
imp 3773 89
imp 3768 3774
imp 3775 89
imp 3776 89
imp 1203 3777
imp 3778 89
imp 3779 89
imp 247 3780
imp 3781 89
imp 3782 89
all 3783
imp 3784 89
imp 3785 89
all 3786
imp 3787 89
imp 3788 1782
imp 3789 89
imp 3790 89
imp 3764 3791
imp 3792 89
imp 3793 89
all 3794
imp 3795 89
imp 3796 89
all 3797
imp 3798 89
imp 3799 89
all 3800
imp 3801 89
imp 3802 89
all 3803
imp 3804 89
imp 3763 3805
imp 3806 89
imp 3759 3807
imp 3808 89
imp 3809 89
all 3810
imp 3811 89
spec 3812 6 2092
imp 2739 89
imp 3688 216
imp 1585 1739
imp 3816 89
imp 3817 89
imp 1732 3818
imp 3819 89
imp 3820 89
imp 3694 3821
imp 3822 89
imp 3823 89
all 3824
imp 3825 89
imp 3826 89
all 3827
imp 3828 89
imp 3829 89
all 3830
imp 3831 89
imp 3832 89
all 3833
imp 3834 89
imp 3693 3835
imp 3836 89
imp 3815 3837
imp 3838 89
spec 2738 8 2092
= 2642 5
imp 3841 89
all 3842
imp 3843 89
= 18 0
imp 3844 3845
= 8 844
imp 3847 89
all 3848
imp 3849 89
= 940 1091
+ 583 435
* 59 3852
= 3853 17
imp 3854 89
imp 1047 3855
imp 3856 89
imp 3857 89
imp 1013 3858
imp 3859 89
imp 3860 89
imp 2689 3861
imp 3862 89
imp 3863 89
imp 3851 3864
imp 3865 89
imp 3866 89
all 3867
imp 3868 89
imp 3869 89
all 3870
imp 3871 89
imp 3872 89
all 3873
imp 3874 89
imp 3875 89
all 3876
imp 3877 89
imp 3850 3878
imp 3879 89
imp 3846 3880
imp 3881 89
= 1 127
refl 112
law 3884
subst 3883 112 168 2092 3885
= 950 112
imp 3887 89
all 3888
imp 3889 89
imp 3890 905
= 113 435
imp 3892 89
all 3893
imp 3894 89
= 1818 761
imp 1550 1870
imp 3897 89
imp 3898 89
imp 3896 3899
imp 3900 89
imp 3901 89
all 3902
imp 3903 89
imp 3904 89
all 3905
imp 3906 89
imp 3907 89
all 3908
imp 3909 89
imp 3910 89
all 3911
imp 3912 89
imp 3895 3913
imp 3914 89
imp 3891 3915
imp 3916 89
= 2094 127
imp 3918 89
all 3919
imp 3920 89
imp 3921 904
= 128 583
imp 3923 89
all 3924
imp 3925 89
= 1514 794
* 59 583
= 3928 17
imp 3929 89
imp 1047 3930
imp 3931 89
imp 3932 89
imp 1585 3933
imp 3934 89
imp 3935 89
imp 3788 3936
imp 3937 89
imp 3938 89
imp 3927 3939
imp 3940 89
imp 3941 89
all 3942
imp 3943 89
imp 3944 89
all 3945
imp 3946 89
imp 3947 89
all 3948
imp 3949 89
imp 3950 89
all 3951
imp 3952 89
imp 3926 3953
imp 3954 89
imp 3922 3955
imp 3956 89
= 2094 632
imp 3958 89
all 3959
imp 3960 89
imp 3961 191
= 633 583
imp 3963 89
all 3964
imp 3965 89
= 1625 794
imp 3788 1668
imp 3968 89
imp 3969 89
imp 3967 3970
imp 3971 89
imp 3972 89
all 3973
imp 3974 89
imp 3975 89
all 3976
imp 3977 89
imp 3978 89
all 3979
imp 3980 89
imp 3981 89
all 3982
imp 3983 89
imp 3966 3984
imp 3985 89
imp 3962 3986
imp 3987 89
= 2642 632
imp 3989 89
all 3990
imp 3991 89
imp 3992 3439
= 633 844
imp 3994 89
all 3995
imp 3996 89
= 1625 1091
+ 583 127
* 59 3999
= 4000 17
imp 4001 89
imp 1047 4002
imp 4003 89
imp 4004 89
imp 1661 4005
imp 4006 89
imp 4007 89
imp 2689 4008
imp 4009 89
imp 4010 89
imp 3998 4011
imp 4012 89
imp 4013 89
all 4014
imp 4015 89
imp 4016 89
all 4017
imp 4018 89
imp 4019 89
all 4020
imp 4021 89
imp 4022 89
all 4023
imp 4024 89
imp 3997 4025
imp 4026 89
imp 3993 4027
imp 4028 89
imp 3988 4029
imp 3957 4030
= 1145 435
imp 4032 89
all 4033
imp 4034 89
imp 4035 905
= 2648 590
imp 4037 89
all 4038
imp 4039 89
= 2653 942
imp 2713 1591
imp 4042 89
imp 4043 89
imp 1195 4044
imp 4045 89
imp 4046 89
imp 4041 4047
imp 4048 89
imp 4049 89
all 4050
imp 4051 89
imp 4052 89
all 4053
imp 4054 89
imp 4055 89
all 4056
imp 4057 89
imp 4058 89
all 4059
imp 4060 89
imp 4040 4061
imp 4062 89
imp 4036 4063
imp 4064 89
= 1145 634
imp 4066 89
all 4067
imp 4068 89
imp 4069 191
= 950 590
imp 4071 89
all 4072
imp 4073 89
+ 951 112
= 4075 942
= 633 1707
imp 4077 89
all 4078
imp 4079 89
+ 1712 127
= 17 4081
imp 4082 89
all 4083
imp 4084 89
imp 4085 89
imp 4080 4086
imp 4087 89
imp 4088 89
imp 1704 4089
imp 4090 89
imp 4091 89
imp 247 4092
imp 4093 89
imp 4094 89
all 4095
imp 4096 89
imp 4097 89
all 4098
imp 4099 89
imp 4100 1665
imp 4101 89
imp 4102 89
imp 1195 4103
imp 4104 89
imp 4105 89
imp 4076 4106
imp 4107 89
imp 4108 89
all 4109
imp 4110 89
imp 4111 89
all 4112
imp 4113 89
imp 4114 89
all 4115
imp 4116 89
imp 4117 89
all 4118
imp 4119 89
imp 4074 4120
imp 4121 89
imp 4070 4122
imp 4123 89
= 2741 634
imp 4125 89
all 4126
imp 4127 89
imp 4128 216
= 950 986
imp 4130 89
all 4131
imp 4132 89
= 4075 1558
imp 4100 1739
imp 4135 89
imp 4136 89
imp 2786 4137
imp 4138 89
imp 4139 89
imp 4134 4140
imp 4141 89
imp 4142 89
all 4143
imp 4144 89
imp 4145 89
all 4146
imp 4147 89
imp 4148 89
all 4149
imp 4150 89
imp 4151 89
all 4152
imp 4153 89
imp 4133 4154
imp 4155 89
imp 4129 4156
imp 4157 89
imp 4124 4158
imp 4065 4159
all 4160
= 3058 112
imp 4162 89
all 4163
imp 4164 89
imp 4165 905
= 113 761
imp 4167 89
all 4168
imp 4169 89
= 1818 1083
= 950 2391
imp 4172 89
all 4173
imp 4174 89
+ 2396 435
= 17 4176
imp 4177 89
all 4178
imp 4179 89
imp 4180 89
imp 4175 4181
imp 4182 89
imp 4183 89
imp 2389 4184
imp 4185 89
imp 4186 89
imp 247 4187
imp 4188 89
imp 4189 89
all 4190
imp 4191 89
imp 4192 89
all 4193
imp 4194 89
imp 4195 1870
imp 4196 89
imp 4197 89
imp 4171 4198
imp 4199 89
imp 4200 89
all 4201
imp 4202 89
imp 4203 89
all 4204
imp 4205 89
imp 4206 89
all 4207
imp 4208 89
imp 4209 89
all 4210
imp 4211 89
imp 4170 4212
imp 4213 89
imp 4166 4214
imp 4215 89
= 3058 369
imp 4217 89
all 4218
imp 4219 89
imp 4220 191
= 736 761
imp 4222 89
all 4223
imp 4224 89
= 1959 1083
imp 4195 1998
imp 4227 89
imp 4228 89
imp 4226 4229
imp 4230 89
imp 4231 89
all 4232
imp 4233 89
imp 4234 89
all 4235
imp 4236 89
imp 4237 89
all 4238
imp 4239 89
imp 4240 89
all 4241
imp 4242 89
imp 4225 4243
imp 4244 89
imp 4221 4245
imp 4246 89
= 2144 369
imp 4248 89
all 4249
imp 4250 89
imp 4251 216
= 736 951
imp 4253 89
all 4254
imp 4255 89
= 1959 1523
imp 2194 2057
imp 4258 89
imp 4259 89
imp 4257 4260
imp 4261 89
imp 4262 89
all 4263
imp 4264 89
imp 4265 89
all 4266
imp 4267 89
imp 4268 89
all 4269
imp 4270 89
imp 4271 89
all 4272
imp 4273 89
imp 4256 4274
imp 4275 89
imp 4252 4276
imp 4277 89
imp 4247 4278
imp 4216 4279
all 4280
all 4281
spec 2083 127 2092
spec 4282 17 4283
spec 4161 5 4284
spec 4031 1 4285
mp 3917 4286 2092
mp 3752 4287 2092
subst 3882 168 112 3886 4288
mp 3839 3840 4289
intro 4290
mp 3814 2092 4291
intro 4292
gen 4293
mp 3754 3813 4294
intro 4295
dne 4296
mp 3721 2092 4297
intro 4298
gen 4299
mp 3649 3684 4300
intro 4301
dne 4302
mp 3616 2092 4303
intro 4304
gen 4305
mp 196 3582 4306
intro 4307
dne 4308
mp 3434 2092 4309
intro 4310
+ 270 1
= 4312 5
imp 4313 89
all 4314
imp 4315 89
imp 4316 1279
= 8 168
imp 4318 89
all 4319
imp 4320 89
= 940 634
= 950 3181
imp 4323 89
all 4324
imp 4325 89
+ 3186 435
= 17 4327
imp 4328 89
all 4329
imp 4330 89
imp 4331 89
imp 4326 4332
imp 4333 89
imp 4334 89
imp 3179 4335
imp 4336 89
imp 4337 89
imp 247 4338
imp 4339 89
imp 4340 89
all 4341
imp 4342 89
imp 4343 89
all 4344
imp 4345 89
imp 4346 1927
imp 4347 89
imp 4348 89
imp 4322 4349
imp 4350 89
imp 4351 89
all 4352
imp 4353 89
imp 4354 89
all 4355
imp 4356 89
imp 4357 89
all 4358
imp 4359 89
imp 4360 89
all 4361
imp 4362 89
imp 4321 4363
imp 4364 89
imp 4317 4365
imp 4366 89
spec 3432 51 2092
= 3400 5
imp 4369 89
all 4370
imp 4371 89
imp 4372 1279
= 8 369
imp 4374 89
all 4375
imp 4376 89
= 940 844
imp 2142 1927
imp 4379 89
imp 4380 89
imp 4378 4381
imp 4382 89
imp 4383 89
all 4384
imp 4385 89
imp 4386 89
all 4387
imp 4388 89
imp 4389 89
all 4390
imp 4391 89
imp 4392 89
all 4393
imp 4394 89
imp 4377 4395
imp 4396 89
imp 4373 4397
imp 4398 89
spec 1360 6 2092
subst 4399 0 1 3569 4400
mp 4367 4368 4401
intro 4402
mp 3434 2092 4403
intro 4404
mp 192 4311 4405
intro 4406
dne 4407
gen 4408
intro 4409
gen 4410
mp 3437 3580 4411
mp 2089 3398 4412
intro 4413
imp 1812 89
= 112 17
imp 4416 89
= 17 112
imp 4418 89
= 112 1
imp 4420 89
= 633 5
imp 4422 89
all 4423
imp 4424 89
imp 4421 4425
imp 706 4426
spec 210 17 2092
spec 4427 112 4428
= 950 5
imp 4430 89
all 4431
imp 4432 89
imp 4433 89
= 8 435
imp 4435 89
all 4436
imp 4437 89
imp 4434 4438
spec 1364 112 2092
spec 4439 17 4440
mp 4415 4441 2092
mp 1817 4429 4442
= 1 112
refl 17
law 4445
subst 4444 17 112 2092 4446
mp 4416 2092 4447
intro 4448
mp 4419 4443 4449
imp 1695 3845
imp 1661 3858
imp 4452 89
imp 4453 89
imp 1732 4454
imp 4455 89
imp 4456 89
imp 1697 4457
imp 4458 89
imp 4459 89
all 4460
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
imp 638 4471
imp 4472 89
imp 4451 4473
imp 4474 89
imp 1619 905
imp 1661 1591
imp 4477 89
imp 4478 89
imp 1550 4479
imp 4480 89
imp 4481 89
imp 1626 4482
imp 4483 89
imp 4484 89
all 4485
imp 4486 89
imp 4487 89
all 4488
imp 4489 89
imp 4490 89
all 4491
imp 4492 89
imp 4493 89
all 4494
imp 4495 89
imp 1624 4496
imp 4497 89
imp 4476 4498
imp 4499 89
imp 1508 904
imp 1550 3936
imp 4502 89
imp 4503 89
imp 1515 4504
imp 4505 89
imp 4506 89
all 4507
imp 4508 89
imp 4509 89
all 4510
imp 4511 89
imp 4512 89
all 4513
imp 4514 89
imp 4515 89
all 4516
imp 4517 89
imp 1513 4518
imp 4519 89
imp 4501 4520
imp 4521 89
+ 632 5
= 4523 435
= 2094 435
imp 4525 89
all 4526
imp 4527 89
imp 4528 3207
= 2648 583
imp 4530 89
all 4531
imp 4532 89
= 2653 794
* 59 590
= 4535 17
imp 4536 89
imp 1047 4537
imp 4538 89
imp 4539 89
imp 2713 4540
imp 4541 89
imp 4542 89
imp 3788 4543
imp 4544 89
imp 4545 89
imp 4534 4546
imp 4547 89
imp 4548 89
all 4549
imp 4550 89
imp 4551 89
all 4552
imp 4553 89
imp 4554 89
all 4555
imp 4556 89
imp 4557 89
all 4558
imp 4559 89
imp 4533 4560
imp 4561 89
imp 4529 4562
imp 4563 89
= 2094 634
imp 4565 89
all 4566
imp 4567 89
imp 4568 191
= 950 583
imp 4570 89
all 4571
imp 4572 89
= 4075 794
imp 3788 4103
imp 4575 89
imp 4576 89
imp 4574 4577
imp 4578 89
imp 4579 89
all 4580
imp 4581 89
imp 4582 89
all 4583
imp 4584 89
imp 4585 89
all 4586
imp 4587 89
imp 4588 89
all 4589
imp 4590 89
imp 4573 4591
imp 4592 89
imp 4569 4593
imp 4594 89
= 2642 634
imp 4596 89
all 4597
imp 4598 89
= 113 0
imp 4599 4600
= 950 844
imp 4602 89
all 4603
imp 4604 89
= 4075 1091
+ 590 127
* 59 4607
= 4608 17
imp 4609 89
imp 1047 4610
imp 4611 89
imp 4612 89
imp 4100 4613
imp 4614 89
imp 4615 89
imp 2689 4616
imp 4617 89
imp 4618 89
imp 4606 4619
imp 4620 89
imp 4621 89
all 4622
imp 4623 89
imp 4624 89
all 4625
imp 4626 89
imp 4627 89
all 4628
imp 4629 89
imp 4630 89
all 4631
imp 4632 89
imp 4605 4633
imp 4634 89
imp 4601 4635
imp 4636 89
imp 4595 4637
imp 4564 4638
imp 4524 4639
+ 634 17
= 4641 583
imp 1149 905
imp 1232 1591
imp 4644 89
imp 4645 89
imp 1195 4646
imp 4647 89
imp 4648 89
imp 1158 4649
imp 4650 89
imp 4651 89
all 4652
imp 4653 89
imp 4654 89
all 4655
imp 4656 89
imp 4657 89
all 4658
imp 4659 89
imp 4660 89
all 4661
imp 4662 89
imp 1156 4663
imp 4664 89
imp 4643 4665
imp 4666 89
= 1145 844
imp 4668 89
all 4669
imp 4670 89
imp 4671 191
= 2094 590
imp 4673 89
all 4674
imp 4675 89
+ 1091 112
= 4677 942
= 633 2664
imp 4679 89
all 4680
imp 4681 89
+ 2669 127
= 17 4683
imp 4684 89
all 4685
imp 4686 89
imp 4687 89
imp 4682 4688
imp 4689 89
imp 4690 89
imp 2661 4691
imp 4692 89
imp 4693 89
imp 247 4694
imp 4695 89
imp 4696 89
all 4697
imp 4698 89
imp 4699 89
all 4700
imp 4701 89
imp 4702 1665
imp 4703 89
imp 4704 89
imp 1195 4705
imp 4706 89
imp 4707 89
imp 4678 4708
imp 4709 89
imp 4710 89
all 4711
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
imp 4676 4722
imp 4723 89
imp 4672 4724
imp 4725 89
= 2741 844
imp 4727 89
all 4728
imp 4729 89
imp 4730 216
= 2094 986
imp 4732 89
all 4733
imp 4734 89
= 4677 1558
imp 4702 1739
imp 4737 89
imp 4738 89
imp 2786 4739
imp 4740 89
imp 4741 89
imp 4736 4742
imp 4743 89
imp 4744 89
all 4745
imp 4746 89
imp 4747 89
all 4748
imp 4749 89
imp 4750 89
all 4751
imp 4752 89
imp 4753 89
all 4754
imp 4755 89
imp 4735 4756
imp 4757 89
imp 4731 4758
imp 4759 89
imp 4726 4760
imp 4667 4761
imp 4642 4762
all 4763
+ 844 17
= 4765 590
= 3058 590
imp 4767 89
all 4768
imp 4769 89
imp 4770 905
= 2150 761
imp 4772 89
all 4773
imp 4774 89
= 2155 1083
imp 2218 1591
imp 4777 89
imp 4778 89
imp 4195 4779
imp 4780 89
imp 4781 89
imp 4776 4782
imp 4783 89
imp 4784 89
all 4785
imp 4786 89
imp 4787 89
all 4788
imp 4789 89
imp 4790 89
all 4791
imp 4792 89
imp 4793 89
all 4794
imp 4795 89
imp 4775 4796
imp 4797 89
imp 4771 4798
imp 4799 89
= 3058 986
imp 4801 89
all 4802
imp 4803 89
imp 4804 191
= 1145 761
imp 4806 89
all 4807
imp 4808 89
+ 1558 112
= 4810 1083
= 633 2761
imp 4812 89
all 4813
imp 4814 89
+ 2766 127
= 17 4816
imp 4817 89
all 4818
imp 4819 89
imp 4820 89
imp 4815 4821
imp 4822 89
imp 4823 89
imp 2758 4824
imp 4825 89
imp 4826 89
imp 247 4827
imp 4828 89
imp 4829 89
all 4830
imp 4831 89
imp 4832 89
all 4833
imp 4834 89
imp 4835 1665
imp 4836 89
imp 4837 89
imp 4195 4838
imp 4839 89
imp 4840 89
imp 4811 4841
imp 4842 89
imp 4843 89
all 4844
imp 4845 89
imp 4846 89
all 4847
imp 4848 89
imp 4849 89
all 4850
imp 4851 89
imp 4852 89
all 4853
imp 4854 89
imp 4809 4855
imp 4856 89
imp 4805 4857
imp 4858 89
= 2144 986
imp 4860 89
all 4861
imp 4862 89
imp 4863 216
= 1145 951
imp 4865 89
all 4866
imp 4867 89
= 4810 1523
imp 4835 1739
imp 4870 89
imp 4871 89
imp 2194 4872
imp 4873 89
imp 4874 89
imp 4869 4875
imp 4876 89
imp 4877 89
all 4878
imp 4879 89
imp 4880 89
all 4881
imp 4882 89
imp 4883 89
all 4884
imp 4885 89
imp 4886 89
all 4887
imp 4888 89
imp 4868 4889
imp 4890 89
imp 4864 4891
imp 4892 89
imp 4859 4893
imp 4800 4894
imp 4766 4895
all 4896
all 4897
= 1503 761
= 2998 127
imp 4900 89
all 4901
imp 4902 89
imp 4903 905
= 128 794
imp 4905 89
all 4906
imp 4907 89
= 1514 1204
= 950 2565
imp 4910 89
all 4911
imp 4912 89
+ 2570 435
= 17 4914
imp 4915 89
all 4916
imp 4917 89
imp 4918 89
imp 4913 4919
imp 4920 89
imp 4921 89
imp 2563 4922
imp 4923 89
imp 4924 89
imp 247 4925
imp 4926 89
imp 4927 89
all 4928
imp 4929 89
imp 4930 89
all 4931
imp 4932 89
imp 4933 1594
imp 4934 89
imp 4935 89
imp 4909 4936
imp 4937 89
imp 4938 89
all 4939
imp 4940 89
imp 4941 89
all 4942
imp 4943 89
imp 4944 89
all 4945
imp 4946 89
imp 4947 89
all 4948
imp 4949 89
imp 4908 4950
imp 4951 89
imp 4904 4952
imp 4953 89
= 2998 632
imp 4955 89
all 4956
imp 4957 89
imp 4958 191
= 633 794
imp 4960 89
all 4961
imp 4962 89
= 1625 1204
imp 4933 1668
imp 4965 89
imp 4966 89
imp 4964 4967
imp 4968 89
imp 4969 89
all 4970
imp 4971 89
imp 4972 89
all 4973
imp 4974 89
imp 4975 89
all 4976
imp 4977 89
imp 4978 89
all 4979
imp 4980 89
imp 4963 4981
imp 4982 89
imp 4959 4983
imp 4984 89
= 2332 632
imp 4986 89
all 4987
imp 4988 89
imp 4989 216
= 633 1091
imp 4991 89
all 4992
imp 4993 89
= 1625 1205
imp 2382 1742
imp 4996 89
imp 4997 89
imp 4995 4998
imp 4999 89
imp 5000 89
all 5001
imp 5002 89
imp 5003 89
all 5004
imp 5005 89
imp 5006 89
all 5007
imp 5008 89
imp 5009 89
all 5010
imp 5011 89
imp 4994 5012
imp 5013 89
imp 4990 5014
imp 5015 89
imp 4985 5016
imp 4954 5017
imp 4899 5018
all 5019
all 5020
all 5021
spec 1770 127 2092
spec 5022 112 5023
spec 4898 1 5024
spec 4764 17 5025
spec 4640 5 5026
mp 1955 5027 2092
mp 4522 5028 2092
mp 4500 5029 2092
mp 4475 2092 5030
intro 5031
gen 5032
mp 1957 4450 5033
intro 5034
dne 5035
mp 2078 2092 5036
intro 5037
imp 1695 191
imp 1732 1668
imp 5040 89
imp 5041 89
imp 1697 5042
imp 5043 89
imp 5044 89
all 5045
imp 5046 89
imp 5047 89
all 5048
imp 5049 89
imp 5050 89
all 5051
imp 5052 89
imp 5053 89
all 5054
imp 5055 89
imp 638 5056
imp 5057 89
imp 5039 5058
imp 5059 89
= 1 18
= 13 51
= 1 17
= 736 112
imp 5064 89
all 5065
imp 5066 89
imp 5067 1279
= 113 112
imp 5069 89
all 5070
imp 5071 89
= 1818 583
imp 1867 1336
imp 5074 89
imp 5075 89
imp 1118 5076
imp 5077 89
imp 5078 89
imp 5073 5079
imp 5080 89
imp 5081 89
all 5082
imp 5083 89
imp 5084 89
all 5085
imp 5086 89
imp 5087 89
all 5088
imp 5089 89
imp 5090 89
all 5091
imp 5092 89
imp 5072 5093
imp 5094 89
imp 5068 5095
imp 5096 89
imp 5067 905
imp 1118 1870
imp 5099 89
imp 5100 89
imp 5073 5101
imp 5102 89
imp 5103 89
all 5104
imp 5105 89
imp 5106 89
all 5107
imp 5108 89
imp 5109 89
all 5110
imp 5111 89
imp 5112 89
all 5113
imp 5114 89
imp 5072 5115
imp 5116 89
imp 5098 5117
imp 5118 89
= 633 127
imp 5120 89
all 5121
imp 5122 89
imp 5123 904
= 128 127
imp 5125 89
all 5126
imp 5127 89
= 1514 590
imp 1843 3936
imp 5130 89
imp 5131 89
imp 5129 5132
imp 5133 89
imp 5134 89
all 5135
imp 5136 89
imp 5137 89
all 5138
imp 5139 89
imp 5140 89
all 5141
imp 5142 89
imp 5143 89
all 5144
imp 5145 89
imp 5128 5146
imp 5147 89
imp 5124 5148
imp 5149 89
imp 5123 191
imp 1843 3697
imp 5152 89
imp 5153 89
imp 5129 5154
imp 5155 89
imp 5156 89
all 5157
imp 5158 89
imp 5159 89
all 5160
imp 5161 89
imp 5162 89
all 5163
imp 5164 89
imp 5165 89
all 5166
imp 5167 89
imp 5128 5168
imp 5169 89
imp 5151 5170
imp 5171 89
= 17 1
imp 5172 5173
imp 5150 5174
= 950 435
imp 5176 89
all 5177
imp 5178 89
imp 5179 905
= 2648 435
imp 5181 89
all 5182
imp 5183 89
= 2653 761
imp 1550 4044
imp 5186 89
imp 5187 89
imp 5185 5188
imp 5189 89
imp 5190 89
all 5191
imp 5192 89
imp 5193 89
all 5194
imp 5195 89
imp 5196 89
all 5197
imp 5198 89
imp 5199 89
all 5200
imp 5201 89
imp 5184 5202
imp 5203 89
imp 5180 5204
imp 5205 89
imp 5179 191
imp 1550 2716
imp 5208 89
imp 5209 89
imp 5185 5210
imp 5211 89
imp 5212 89
all 5213
imp 5214 89
imp 5215 89
all 5216
imp 5217 89
imp 5218 89
all 5219
imp 5220 89
imp 5221 89
all 5222
imp 5223 89
imp 5184 5224
imp 5225 89
imp 5207 5226
imp 5227 89
imp 5228 104
imp 5206 5229
all 5230
= 2094 112
imp 5232 89
all 5233
imp 5234 89
imp 5235 905
= 113 583
imp 5237 89
all 5238
imp 5239 89
= 1818 794
imp 3788 1870
imp 5242 89
imp 5243 89
imp 5241 5244
imp 5245 89
imp 5246 89
all 5247
imp 5248 89
imp 5249 89
all 5250
imp 5251 89
imp 5252 89
all 5253
imp 5254 89
imp 5255 89
all 5256
imp 5257 89
imp 5240 5258
imp 5259 89
imp 5236 5260
imp 5261 89
imp 5235 191
imp 3788 1895
imp 5264 89
imp 5265 89
imp 5241 5266
imp 5267 89
imp 5268 89
all 5269
imp 5270 89
imp 5271 89
all 5272
imp 5273 89
imp 5274 89
all 5275
imp 5276 89
imp 5277 89
all 5278
imp 5279 89
imp 5240 5280
imp 5281 89
imp 5263 5282
imp 5283 89
imp 5284 104
imp 5262 5285
all 5286
all 5287
spec 1921 17 2092
spec 5288 17 5289
spec 5231 5 5290
spec 5175 51 5291
imp 910 904
= 1514 127
imp 1306 3936
imp 5295 89
imp 5296 89
imp 5294 5297
imp 5298 89
imp 5299 89
all 5300
imp 5301 89
imp 5302 89
all 5303
imp 5304 89
imp 5305 89
all 5306
imp 5307 89
imp 5308 89
all 5309
imp 5310 89
imp 706 5311
imp 5312 89
imp 5293 5313
imp 5314 89
subst 5315 112 17 2092 2092
mp 5119 5292 5316
spec 1948 17 2092
mp 5097 5317 5318
refl 5
law 5320
subst 5063 5 51 5319 5321
= 302 51
imp 1689 191
imp 1619 5324
imp 3809 191
imp 3758 5326
all 5327
spec 1807 112 2092
spec 5328 168 5329
spec 5325 1 5330
= 7 632
imp 5332 89
all 5333
imp 5334 89
subst 3883 112 17 2092 3885
spec 92 168 2092
subst 5335 17 112 5336 5337
mp 1953 5331 5338
mp 2019 5339 2092
subst 3566 1 0 5340 3568
add0 51
law 5342
subst 5323 0 1 5341 5343
subst 5062 51 5 5322 5344
refl 8
law 5346
subst 5061 8 51 5345 5347
imp 5335 1279
= 1625 127
imp 1661 1336
imp 5351 89
imp 5352 89
imp 1306 5353
imp 5354 89
imp 5355 89
imp 5350 5356
imp 5357 89
imp 5358 89
all 5359
imp 5360 89
imp 5361 89
all 5362
imp 5363 89
imp 5364 89
all 5365
imp 5366 89
imp 5367 89
all 5368
imp 5369 89
imp 4425 5370
imp 5371 89
imp 5349 5372
imp 5373 89
= 369 193
refl 168
law 5376
subst 5375 17 112 5336 5377
spec 1948 168 2092
subst 5374 168 369 5378 5379
subst 5060 51 8 5348 5380
mp 2078 2092 5381
intro 5382
mp 4417 5038 5383
intro 5384
dne 5385
mp 2078 2092 5386
intro 5387
= 13 0
imp 1508 191
imp 1550 3697
imp 5391 89
imp 5392 89
imp 1515 5393
imp 5394 89
imp 5395 89
all 5396
imp 5397 89
imp 5398 89
all 5399
imp 5400 89
imp 5401 89
all 5402
imp 5403 89
imp 5404 89
all 5405
imp 5406 89
imp 1513 5407
imp 5408 89
imp 5390 5409
imp 5410 89
imp 5411 191
imp 1508 5412
spec 5328 17 5329
spec 5413 5 5414
mp 1812 5415 2092
mp 1891 5416 2092
subst 5063 5 0 5417 5321
= 2 0
= 113 369
imp 5420 89
all 5421
imp 5422 89
imp 706 4433
imp 1508 5424
= 2094 5
imp 5426 89
all 5427
imp 5428 89
imp 108 5429
imp 3758 5430
all 5431
spec 125 369 2092
spec 5432 17 5433
spec 5425 168 5434
mp 1812 5435 2092
spec 102 17 2092
mp 5423 5436 5437
mp 1953 5331 5438
mp 2019 5439 2092
subst 3566 1 0 5440 3568
add0 0
law 5442
subst 5419 0 1 5441 5443
subst 5389 0 5 5418 5444
subst 5061 8 0 5445 5347
= 1691 5
imp 5447 89
all 5448
imp 5449 89
imp 5450 938
= 8 634
imp 5452 89
all 5453
imp 5454 89
= 940 951
imp 1732 1056
imp 5457 89
imp 5458 89
imp 5456 5459
imp 5460 89
imp 5461 89
all 5462
imp 5463 89
imp 5464 89
all 5465
imp 5466 89
imp 5467 89
all 5468
imp 5469 89
imp 5470 89
all 5471
imp 5472 89
imp 5455 5473
imp 5474 89
imp 5451 5475
imp 5476 89
imp 5450 5477
spec 1079 369 2092
spec 5478 168 5479
= 1691 6
imp 5481 89
all 5482
imp 5483 89
imp 4433 5484
spec 175 369 2092
spec 5485 17 5486
mp 1812 5487 2092
mp 2024 5480 5488
subst 5060 0 8 5446 5489
mp 2078 2092 5490
intro 5491
mp 4415 5388 5492
intro 5493
dne 5494
intro 5495
intro 5496
gen 5497
gen 5498
gen 5499
gen 5500
mp 2084 4414 5501
intro 5502
spec 888 1 2092
= 169 17
imp 5505 89
all 5506
imp 5507 89
imp 5508 1279
= 25 17
imp 5510 89
all 5511
imp 5512 89
= 1081 435
imp 1142 1336
imp 5515 89
imp 5516 89
imp 978 5517
imp 5518 89
imp 5519 89
imp 5514 5520
imp 5521 89
imp 5522 89
all 5523
imp 5524 89
imp 5525 89
all 5526
imp 5527 89
imp 5528 89
all 5529
imp 5530 89
imp 5531 89
all 5532
imp 5533 89
imp 5513 5534
imp 5535 89
imp 5509 5536
imp 5537 89
* 52 51
= 5539 1
+ 5 0
= 5541 5
+ 17 0
= 5543 17
= 1331 5
imp 5545 5097
imp 1389 5546
imp 1485 5547
imp 1485 5548
imp 5544 5549
+ 112 0
= 5551 112
= 950 1022
imp 5553 89
all 5554
imp 5555 89
+ 1027 435
= 17 5557
imp 5558 89
all 5559
imp 5560 89
imp 5561 89
imp 5556 5562
imp 5563 89
imp 5564 89
imp 1020 5565
imp 5566 89
imp 5567 89
imp 247 5568
imp 5569 89
imp 5570 89
all 5571
imp 5572 89
imp 5573 89
all 5574
imp 5575 89
= 633 1022
imp 5577 89
all 5578
imp 5579 89
+ 1027 127
= 17 5581
imp 5582 89
all 5583
imp 5584 89
imp 5585 89
imp 5580 5586
imp 5587 89
imp 5588 89
imp 1020 5589
imp 5590 89
imp 5591 89
imp 247 5592
imp 5593 89
imp 5594 89
all 5595
imp 5596 89
imp 5597 89
all 5598
imp 5599 89
imp 5123 1279
imp 1585 1336
imp 5602 89
imp 5603 89
imp 1843 5604
imp 5605 89
imp 5606 89
imp 5129 5607
imp 5608 89
imp 5609 89
all 5610
imp 5611 89
imp 5612 89
all 5613
imp 5614 89
imp 5615 89
all 5616
imp 5617 89
imp 5618 89
all 5619
imp 5620 89
imp 5128 5621
imp 5622 89
imp 5601 5623
imp 5624 89
imp 1332 5625
imp 1389 5626
imp 5600 5627
imp 5576 5628
imp 5552 5629
all 5630
+ 127 0
= 5632 127
imp 5179 1279
imp 2713 1336
imp 5635 89
imp 5636 89
imp 1550 5637
imp 5638 89
imp 5639 89
imp 5185 5640
imp 5641 89
imp 5642 89
all 5643
imp 5644 89
imp 5645 89
all 5646
imp 5647 89
imp 5648 89
all 5649
imp 5650 89
imp 5651 89
all 5652
imp 5653 89
imp 5184 5654
imp 5655 89
imp 5634 5656
imp 5657 89
imp 1332 5658
imp 1389 5659
imp 1013 5660
imp 1306 5661
imp 5633 5662
all 5663
all 5664
= 2094 583
imp 5666 89
all 5667
imp 5668 89
imp 5669 1279
= 1152 583
imp 5671 89
all 5672
imp 5673 89
= 1157 794
imp 1232 1336
imp 5676 89
imp 5677 89
imp 3788 5678
imp 5679 89
imp 5680 89
imp 5675 5681
imp 5682 89
imp 5683 89
all 5684
imp 5685 89
imp 5686 89
all 5687
imp 5688 89
imp 5689 89
all 5690
imp 5691 89
imp 5692 89
all 5693
imp 5694 89
imp 5674 5695
imp 5696 89
imp 5670 5697
imp 5698 89
imp 1332 5699
imp 1047 5700
imp 1142 5701
imp 978 5702
imp 5514 5703
all 5704
all 5705
all 5706
= 1145 590
imp 5708 89
all 5709
imp 5710 89
imp 5711 1150
= 2150 590
imp 5713 89
all 5714
imp 5715 89
= 2155 942
imp 2218 1238
imp 5718 89
imp 5719 89
imp 1195 5720
imp 5721 89
imp 5722 89
imp 5717 5723
imp 5724 89
imp 5725 89
all 5726
imp 5727 89
imp 5728 89
all 5729
imp 5730 89
imp 5731 89
all 5732
imp 5733 89
imp 5734 89
all 5735
imp 5736 89
imp 5716 5737
imp 5738 89
imp 5712 5739
imp 5740 89
imp 1144 5741
imp 1047 5742
imp 1867 5743
imp 1118 5744
imp 5073 5745
all 5746
all 5747
all 5748
all 5749
= 3058 583
imp 5751 89
all 5752
imp 5753 89
imp 5754 1150
= 1152 761
imp 5756 89
all 5757
imp 5758 89
= 1157 1083
imp 4195 1241
imp 5761 89
imp 5762 89
imp 5760 5763
imp 5764 89
imp 5765 89
all 5766
imp 5767 89
imp 5768 89
all 5769
imp 5770 89
imp 5771 89
all 5772
imp 5773 89
imp 5774 89
all 5775
imp 5776 89
imp 5759 5777
imp 5778 89
imp 5755 5779
imp 5780 89
imp 1144 5781
imp 1047 5782
imp 1142 5783
imp 1843 5784
imp 3626 5785
all 5786
all 5787
all 5788
all 5789
all 5790
spec 1273 5 2092
spec 5791 5 5792
spec 5750 51 5793
spec 5707 0 5794
spec 5665 1 5795
spec 5631 1 5796
spec 5550 51 5797
add0 5
law 5799
mp 5542 5798 5800
mp 843 5801 2092
mp 843 5802 2092
mp 301 5803 2092
* 5 51
* 5805 51
= 5806 1
spec 53 1 2092
= 5806 52
refl 5539
law 5810
subst 5809 52 1 5808 5811
subst 5807 52 1 5808 5812
mp 5540 5804 5813
mp 5538 2092 5814
intro 5815
gen 5816
mp 887 5504 5817
intro 5818
dne 5819
gen 5820
mp 1949 5503 5821
intro 5822
= 736 953
imp 5824 89
all 5825
imp 5826 89
+ 958 112
= 17 5828
imp 5829 89
all 5830
imp 5831 89
imp 5832 89
imp 5827 5833
imp 5834 89
imp 5835 89
imp 949 5836
imp 5837 89
imp 5838 89
imp 247 5839
imp 5840 89
imp 5841 89
all 5842
imp 5843 89
imp 5844 89
all 5845
imp 5846 89
imp 5847 89
all 5848
spec 888 127 2092
= 127 112
imp 1047 89
all 5852
spec 888 17 2092
= 435 127
= 69 193
imp 5856 89
all 5857
= 59 0
imp 5859 89
spec 198 59 2092
= 0 59
imp 315 3525
spec 189 0 2092
spec 5863 59 5864
= 302 148
imp 5866 89
all 5867
imp 5868 89
imp 315 5869
imp 564 5870
spec 322 5 2092
spec 5871 1 5872
= 736 1560
imp 5874 89
all 5875
imp 5876 89
+ 1565 112
= 17 5878
imp 5879 89
all 5880
imp 5881 89
imp 5882 89
imp 5877 5883
imp 5884 89
imp 5885 89
imp 1557 5886
imp 5887 89
imp 5888 89
imp 247 5889
imp 5890 89
imp 5891 89
all 5892
imp 5893 89
imp 5894 89
all 5895
imp 5896 89
imp 5897 315
spec 1773 583 2092
spec 5898 5 5899
mp 1867 5900 2092
mp 311 5873 5901
= 736 988
imp 5903 89
all 5904
imp 5905 89
+ 993 112
= 17 5907
imp 5908 89
all 5909
imp 5910 89
imp 5911 89
imp 5906 5912
imp 5913 89
imp 5914 89
imp 985 5915
imp 5916 89
imp 5917 89
imp 247 5918
imp 5919 89
imp 5920 89
all 5921
imp 5922 89
imp 5923 89
all 5924
imp 5925 89
imp 5926 315
spec 1773 112 2092
spec 5927 1 5928
mp 1047 5929 2092
mp 315 5902 5930
mp 319 5865 5931
= 1 69
subst 5933 59 0 2092 3353
mp 5862 5932 5934
intro 5935
mp 5860 5861 5936
= 583 435
* 583 193
* 435 193
= 5939 5940
* 590 193
= 5942 5939
= 590 583
imp 5943 5944
* 761 193
= 5946 221
= 761 5
imp 5947 5948
all 5949
spec 229 583 2092
spec 5950 435 5951
spec 5945 1 5952
* 590 1
* 583 1
= 5954 5955
* 590 419
= 5957 1
* 69 583
* 435 69
* 419 590
= 5961 1
= 127 1
* 69 435
* 419 583
= 5965 1
* 17 435
* 5 5967
* 583 419
= 1 5969
= 5969 1
* 5 17
* 435 5972
* 17 112
* 583 5974
= 5975 1
* 5 3116
* 583 112
* 17 5978
= 5979 70
* 1 583
= 5955 5981
spec 66 435 2092
spec 5982 17 5983
refl 5977
law 5985
subst 5980 3116 5967 5984 5986
* 5 435
* 5988 17
* 17 583
* 5990 1
* 17 5955
= 5991 5992
* 148 1
* 112 59
= 5994 5995
all 5996
spec 86 5 2092
spec 5997 435 5998
spec 5993 17 5999
* 435 5
* 6001 17
* 583 17
* 6003 112
* 1 112
= 6004 6005
spec 5982 5 5983
refl 6002
law 6008
subst 6006 6001 5988 6007 6009
= 1 6004
* 6003 1
* 583 70
= 6012 6013
* 590 5
* 6015 1
* 590 59
= 6016 6017
all 6018
spec 86 435 2092
spec 6019 5 6020
spec 6014 17 6021
subst 6011 6002 5973 6022 6009
subst 5976 6002 5989 6010 6023
subst 5976 5989 5977 6000 6024
subst 5976 5977 5968 5987 6025
= 5969 5955
= 324 6005
spec 66 17 2092
spec 6028 5 6029
refl 5960
law 6031
subst 6027 69 5972 6030 6032
subst 5971 5973 5968 6026 6033
subst 5970 5960 5968 6034 6032
* 5972 435
* 5974 1
* 17 324
= 6037 6038
spec 5997 17 5998
spec 6039 435 6040
= 5965 5981
refl 5964
law 6043
subst 6042 69 5972 6030 6044
subst 5966 6036 5968 6041 6045
subst 5966 5968 5960 6035 6046
= 1 5965
= 4607 761
= 2998 761
imp 6050 89
all 6051
imp 6052 89
= 435 0
imp 6053 6054
= 2338 794
imp 6056 89
all 6057
imp 6058 89
= 2343 1204
* 59 794
= 6061 17
imp 6062 89
imp 1047 6063
imp 6064 89
imp 6065 89
imp 2416 6066
imp 6067 89
imp 6068 89
imp 4933 6069
imp 6070 89
imp 6071 89
imp 6060 6072
imp 6073 89
imp 6074 89
all 6075
imp 6076 89
imp 6077 89
all 6078
imp 6079 89
imp 6080 89
all 6081
imp 6082 89
imp 6083 89
all 6084
imp 6085 89
imp 6059 6086
imp 6087 89
imp 6055 6088
imp 6089 89
+ 1558 1
= 6091 794
imp 6092 89
all 6093
imp 6094 89
= 583 0
imp 6095 6096
= 2513 942
imp 6098 89
all 6099
imp 6100 89
= 2518 1167
= 950 2895
imp 6103 89
all 6104
imp 6105 89
+ 2900 435
= 17 6107
imp 6108 89
all 6109
imp 6110 89
imp 6111 89
imp 6106 6112
imp 6113 89
imp 6114 89
imp 2893 6115
imp 6116 89
imp 6117 89
imp 247 6118
imp 6119 89
imp 6120 89
all 6121
imp 6122 89
imp 6123 89
all 6124
imp 6125 89
* 59 942
= 6127 17
imp 6128 89
imp 1047 6129
imp 6130 89
imp 6131 89
imp 2590 6132
imp 6133 89
imp 6134 89
imp 6126 6135
imp 6136 89
imp 6137 89
imp 6102 6138
imp 6139 89
imp 6140 89
all 6141
imp 6142 89
imp 6143 89
all 6144
imp 6145 89
imp 6146 89
all 6147
imp 6148 89
imp 6149 89
all 6150
imp 6151 89
imp 6101 6152
imp 6153 89
imp 6097 6154
imp 6155 89
+ 761 435
= 6157 794
= 1145 1207
imp 6159 89
all 6160
imp 6161 89
+ 1212 590
= 17 6163
imp 6164 89
all 6165
imp 6166 89
imp 6167 89
imp 6162 6168
imp 6169 89
imp 6170 89
imp 1203 6171
imp 6172 89
imp 6173 89
imp 247 6174
imp 6175 89
imp 6176 89
all 6177
imp 6178 89
imp 6179 89
all 6180
imp 6181 89
* 324 583
= 6183 127
imp 5847 6184
imp 2331 6185
imp 6182 6186
imp 6158 6187
imp 6156 6188
+ 1523 1
= 6190 942
imp 6191 89
all 6192
imp 6193 89
= 590 0
imp 6194 6195
= 2843 1083
imp 6197 89
all 6198
imp 6199 89
= 2848 1196
= 169 2850
imp 6202 89
all 6203
imp 6204 89
imp 6205 286
all 6206
all 6207
* 2346 5
s 6209
= 950 6210
imp 6211 89
all 6212
imp 6213 89
* 1 6210
+ 6215 435
= 17 6216
imp 6217 89
all 6218
imp 6219 89
imp 6220 89
imp 6214 6221
imp 6222 89
imp 6223 89
imp 6208 6224
imp 6225 89
imp 6226 89
imp 247 6227
imp 6228 89
imp 6229 89
all 6230
imp 6231 89
imp 6232 89
all 6233
imp 6234 89
* 59 1083
= 6236 17
imp 6237 89
imp 1047 6238
imp 6239 89
imp 6240 89
imp 2920 6241
imp 6242 89
imp 6243 89
imp 6235 6244
imp 6245 89
imp 6246 89
imp 6201 6247
imp 6248 89
imp 6249 89
all 6250
imp 6251 89
imp 6252 89
all 6253
imp 6254 89
imp 6255 89
all 6256
imp 6257 89
imp 6258 89
all 6259
imp 6260 89
imp 6200 6261
imp 6262 89
imp 6196 6263
imp 6264 89
+ 794 583
= 6266 942
= 3058 1170
imp 6268 89
all 6269
imp 6270 89
+ 1175 761
= 17 6272
imp 6273 89
all 6274
imp 6275 89
imp 6276 89
imp 6271 6277
imp 6278 89
imp 6279 89
imp 1166 6280
imp 6281 89
imp 6282 89
imp 247 6283
imp 6284 89
imp 6285 89
all 6286
imp 6287 89
imp 6288 89
all 6289
imp 6290 89
= 736 1093
imp 6292 89
all 6293
imp 6294 89
+ 1098 112
= 17 6296
imp 6297 89
all 6298
imp 6299 89
imp 6300 89
imp 6295 6301
imp 6302 89
imp 6303 89
imp 1090 6304
imp 6305 89
imp 6306 89
imp 247 6307
imp 6308 89
imp 6309 89
all 6310
imp 6311 89
imp 6312 89
all 6313
imp 6314 89
= 4535 435
imp 6315 6316
imp 1232 6317
imp 6291 6318
imp 6267 6319
imp 6265 6320
all 6321
+ 1205 1
= 6323 1083
imp 6324 89
all 6325
imp 6326 89
= 761 0
imp 6327 6328
+ 1083 1
= 6330 1204
imp 6331 89
all 6332
imp 6333 89
+ 1196 112
= 6335 1159
v n20
= 169 6337
imp 6338 89
all 6339
imp 6340 89
imp 6341 286
all 6342
all 6343
* 2521 5
s 6345
= 950 6346
imp 6347 89
all 6348
imp 6349 89
* 1 6346
+ 6351 435
= 17 6352
imp 6353 89
all 6354
imp 6355 89
imp 6356 89
imp 6350 6357
imp 6358 89
imp 6359 89
imp 6344 6360
imp 6361 89
imp 6362 89
imp 247 6363
imp 6364 89
imp 6365 89
all 6366
imp 6367 89
imp 6368 89
all 6369
imp 6370 89
= 633 6210
imp 6372 89
all 6373
imp 6374 89
+ 6215 127
= 17 6376
imp 6377 89
all 6378
imp 6379 89
imp 6380 89
imp 6375 6381
imp 6382 89
imp 6383 89
imp 6208 6384
imp 6385 89
imp 6386 89
imp 247 6387
imp 6388 89
imp 6389 89
all 6390
imp 6391 89
imp 6392 89
all 6393
imp 6394 89
* 59 1204
= 6396 17
imp 6397 89
imp 1047 6398
imp 6399 89
imp 6400 89
imp 6395 6401
imp 6402 89
imp 6403 89
imp 6371 6404
imp 6405 89
imp 6406 89
imp 6336 6407
imp 6408 89
imp 6409 89
all 6410
imp 6411 89
imp 6412 89
all 6413
imp 6414 89
imp 6415 89
all 6416
imp 6417 89
imp 6418 89
all 6419
imp 6420 89
imp 6334 6421
imp 6422 89
imp 6329 6423
imp 6424 89
+ 942 590
= 6426 1083
imp 5897 1234
imp 2218 6428
imp 4195 6429
imp 6427 6430
imp 6425 6431
all 6432
all 6433
+ 1168 1
= 6435 1204
imp 6436 89
all 6437
imp 6438 89
= 794 0
imp 6439 6440
+ 1204 1
= 6442 1167
imp 6443 89
all 6444
imp 6445 89
+ 1159 112
= 6447 2157
v n21
= 169 6449
imp 6450 89
all 6451
imp 6452 89
imp 6453 286
all 6454
all 6455
* 2851 5
s 6457
= 950 6458
imp 6459 89
all 6460
imp 6461 89
* 1 6458
+ 6463 435
= 17 6464
imp 6465 89
all 6466
imp 6467 89
imp 6468 89
imp 6462 6469
imp 6470 89
imp 6471 89
imp 6456 6472
imp 6473 89
imp 6474 89
imp 247 6475
imp 6476 89
imp 6477 89
all 6478
imp 6479 89
imp 6480 89
all 6481
imp 6482 89
= 633 6346
imp 6484 89
all 6485
imp 6486 89
+ 6351 127
= 17 6488
imp 6489 89
all 6490
imp 6491 89
imp 6492 89
imp 6487 6493
imp 6494 89
imp 6495 89
imp 6344 6496
imp 6497 89
imp 6498 89
imp 247 6499
imp 6500 89
imp 6501 89
all 6502
imp 6503 89
imp 6504 89
all 6505
imp 6506 89
* 59 1167
= 6508 17
imp 6509 89
imp 1047 6510
imp 6511 89
imp 6512 89
imp 6507 6513
imp 6514 89
imp 6515 89
imp 6483 6516
imp 6517 89
imp 6518 89
imp 6448 6519
imp 6520 89
imp 6521 89
all 6522
imp 6523 89
imp 6524 89
all 6525
imp 6526 89
imp 6527 89
all 6528
imp 6529 89
imp 6530 89
all 6531
imp 6532 89
imp 6446 6533
imp 6534 89
imp 6441 6535
imp 6536 89
imp 1047 6062
imp 2416 6538
imp 4933 6539
imp 6060 6540
imp 6537 6541
all 6542
all 6543
all 6544
+ 2166 1
= 6546 1167
imp 6547 89
all 6548
imp 6549 89
imp 6550 1150
+ 1167 1
= 6552 1196
imp 6553 89
all 6554
imp 6555 89
+ 2157 112
= 6557 2345
v n22
= 169 6559
imp 6560 89
all 6561
imp 6562 89
imp 6563 286
all 6564
all 6565
s 6337
* 6567 5
s 6568
= 950 6569
imp 6570 89
all 6571
imp 6572 89
* 1 6569
+ 6574 435
= 17 6575
imp 6576 89
all 6577
imp 6578 89
imp 6579 89
imp 6573 6580
imp 6581 89
imp 6582 89
imp 6566 6583
imp 6584 89
imp 6585 89
imp 247 6586
imp 6587 89
imp 6588 89
all 6589
imp 6590 89
imp 6591 89
all 6592
imp 6593 89
= 633 6458
imp 6595 89
all 6596
imp 6597 89
+ 6463 127
= 17 6599
imp 6600 89
all 6601
imp 6602 89
imp 6603 89
imp 6598 6604
imp 6605 89
imp 6606 89
imp 6456 6607
imp 6608 89
imp 6609 89
imp 247 6610
imp 6611 89
imp 6612 89
all 6613
imp 6614 89
imp 6615 89
all 6616
imp 6617 89
imp 6618 1238
imp 6619 89
imp 6620 89
imp 6594 6621
imp 6622 89
imp 6623 89
imp 6558 6624
imp 6625 89
imp 6626 89
all 6627
imp 6628 89
imp 6629 89
all 6630
imp 6631 89
imp 6632 89
all 6633
imp 6634 89
imp 6635 89
all 6636
imp 6637 89
imp 6556 6638
imp 6639 89
imp 6551 6640
imp 6641 89
imp 2590 1491
imp 6126 6643
imp 6102 6644
imp 6642 6645
all 6646
all 6647
all 6648
all 6649
+ 2354 1
= 6651 583
imp 6652 89
all 6653
imp 6654 89
imp 6655 1150
= 1152 1159
imp 6657 89
all 6658
imp 6659 89
= 1157 2520
v n23
= 169 6662
imp 6663 89
all 6664
imp 6665 89
imp 6666 286
all 6667
all 6668
s 6449
* 6670 5
s 6671
= 950 6672
imp 6673 89
all 6674
imp 6675 89
* 1 6672
+ 6677 435
= 17 6678
imp 6679 89
all 6680
imp 6681 89
imp 6682 89
imp 6676 6683
imp 6684 89
imp 6685 89
imp 6669 6686
imp 6687 89
imp 6688 89
imp 247 6689
imp 6690 89
imp 6691 89
all 6692
imp 6693 89
imp 6694 89
all 6695
imp 6696 89
imp 6697 1241
imp 6698 89
imp 6699 89
imp 6661 6700
imp 6701 89
imp 6702 89
all 6703
imp 6704 89
imp 6705 89
all 6706
imp 6707 89
imp 6708 89
all 6709
imp 6710 89
imp 6711 89
all 6712
imp 6713 89
imp 6660 6714
imp 6715 89
imp 6656 6716
imp 6717 89
= 1081 1196
imp 6235 1492
imp 6719 6720
imp 6718 6721
all 6722
all 6723
all 6724
all 6725
all 6726
spec 1501 761 2092
spec 6727 590 6728
spec 6650 435 6729
spec 6545 127 6730
spec 6434 112 6731
spec 6322 17 6732
spec 6189 5 6733
mp 6090 6734 2092
mp 6049 6735 2092
mp 2331 6736 2092
mp 1843 6737 2092
mp 1013 6738 2092
subst 6048 5964 112 6739 6044
subst 5963 5964 5960 6047 6740
imp 6053 6096
imp 2416 6132
imp 6743 89
imp 6744 89
imp 4933 6745
imp 6746 89
imp 6747 89
imp 6060 6748
imp 6749 89
imp 6750 89
all 6751
imp 6752 89
imp 6753 89
all 6754
imp 6755 89
imp 6756 89
all 6757
imp 6758 89
imp 6759 89
all 6760
imp 6761 89
imp 6059 6762
imp 6763 89
imp 6742 6764
imp 6765 89
imp 6095 6195
imp 2590 6241
imp 6768 89
imp 6769 89
imp 6126 6770
imp 6771 89
imp 6772 89
imp 6102 6773
imp 6774 89
imp 6775 89
all 6776
imp 6777 89
imp 6778 89
all 6779
imp 6780 89
imp 6781 89
all 6782
imp 6783 89
imp 6784 89
all 6785
imp 6786 89
imp 6101 6787
imp 6788 89
imp 6767 6789
imp 6790 89
* 324 590
= 6792 127
imp 5847 6793
imp 2331 6794
imp 6182 6795
imp 6158 6796
imp 6791 6797
imp 6194 6328
imp 2920 6401
imp 6800 89
imp 6801 89
imp 6235 6802
imp 6803 89
imp 6804 89
imp 6201 6805
imp 6806 89
imp 6807 89
all 6808
imp 6809 89
imp 6810 89
all 6811
imp 6812 89
imp 6813 89
all 6814
imp 6815 89
imp 6816 89
all 6817
imp 6818 89
imp 6200 6819
imp 6820 89
imp 6799 6821
imp 6822 89
= 1233 435
imp 6315 6824
imp 1232 6825
imp 6291 6826
imp 6267 6827
imp 6823 6828
all 6829
imp 6327 6440
imp 6395 6513
imp 6832 89
imp 6833 89
imp 6371 6834
imp 6835 89
imp 6836 89
imp 6336 6837
imp 6838 89
imp 6839 89
all 6840
imp 6841 89
imp 6842 89
all 6843
imp 6844 89
imp 6845 89
all 6846
imp 6847 89
imp 6848 89
all 6849
imp 6850 89
imp 6334 6851
imp 6852 89
imp 6831 6853
imp 6854 89
imp 5897 6062
imp 2218 6856
imp 4195 6857
imp 6427 6858
imp 6855 6859
all 6860
all 6861
= 942 0
imp 6439 6863
* 59 1196
= 6865 17
imp 6866 89
imp 1047 6867
imp 6868 89
imp 6869 89
imp 6507 6870
imp 6871 89
imp 6872 89
imp 6483 6873
imp 6874 89
imp 6875 89
imp 6448 6876
imp 6877 89
imp 6878 89
all 6879
imp 6880 89
imp 6881 89
all 6882
imp 6883 89
imp 6884 89
all 6885
imp 6886 89
imp 6887 89
all 6888
imp 6889 89
imp 6446 6890
imp 6891 89
imp 6864 6892
imp 6893 89
imp 1047 6128
imp 2416 6895
imp 4933 6896
imp 6060 6897
imp 6894 6898
all 6899
all 6900
all 6901
spec 6650 583 6729
spec 6902 127 6903
spec 6862 112 6904
spec 6830 17 6905
spec 6798 5 6906
mp 6766 6907 2092
mp 6049 6908 2092
mp 2331 6909 2092
mp 1843 6910 2092
mp 1013 6911 2092
subst 5962 112 5960 6741 6912
* 5 5990
= 1 5961
* 5972 583
spec 6039 583 6040
* 1 590
= 5961 6918
refl 5959
law 6920
subst 6919 69 5972 6030 6921
subst 5962 6916 6914 6917 6922
subst 6915 5959 6914 6923 6921
* 583 5972
* 590 5974
= 6926 1
* 5 6003
* 590 112
* 17 6929
= 6930 70
= 5954 6918
spec 66 583 2092
spec 6932 17 6933
refl 6928
law 6935
subst 6931 6003 5990 6934 6936
* 5 583
* 6938 17
* 17 590
* 6940 1
* 17 5954
= 6941 6942
spec 5997 583 5998
spec 6943 17 6944
* 583 5
* 6946 17
* 590 17
* 6948 112
= 6949 6005
spec 6932 5 6933
refl 6947
law 6952
subst 6950 6946 6938 6951 6953
= 1 6949
* 6948 1
* 590 70
= 6956 6957
* 761 5
* 6959 1
* 761 59
= 6960 6961
all 6962
spec 86 583 2092
spec 6963 5 6964
spec 6958 17 6965
subst 6955 6947 6925 6966 6953
subst 6927 6947 6939 6954 6967
subst 6927 6939 6928 6945 6968
subst 6927 6928 6914 6937 6969
= 5957 5954
* 583 69
refl 6972
law 6973
subst 6971 69 5972 6030 6974
subst 5958 6925 6914 6970 6975
subst 5958 6914 5959 6924 6976
subst 5958 5959 5960 6913 6977
subst 5956 69 193 2092 6978
mp 5941 5953 6979
mp 5938 2092 6980
intro 6981
gen 6982
mp 5858 5937 6983
intro 6984
dne 6985
mp 5855 2092 6986
intro 6987
gen 6988
mp 5853 5854 6989
intro 6990
dne 6991
mp 5851 2092 6992
intro 6993
gen 6994
mp 5849 5850 6995
intro 6996
dne 6997
mp 4416 2092 6998
intro 6999
gen 7000
mp 5849 5850 7001
intro 7002
dne 7003
mp 37 2092 7004
intro 7005
gen 7006
mp 1816 4442 7007
intro 7008
dne 7009
mp 104 2092 7010
intro 7011
spec 5413 1 5414
mp 1812 7013 2092
mp 1916 7014 2092
subst 3566 1 0 7015 3568
subst 5173 0 1 7016 5417
mp 104 2092 7017
intro 7018
mp 4415 7012 7019
intro 7020
dne 7021
intro 7022
intro 7023
gen 7024
gen 7025
gen 7026
gen 7027
mp 1922 5823 7028
intro 7029
mp 1779 2092 2092
intro 7031
intro 7032
mp 1802 2092 7033
intro 7034
dne 7035
mp 1778 7036 2092
intro 7037
intro 7038
gen 7039
gen 7040
gen 7041
mp 1808 7030 7042
intro 7043
imp 1416 315
all 7045
imp 1773 7046
all 7047
imp 1389 315
all 7049
ind 1773
spec 1391 1 2092
mp 1389 7052 2092
subst 3566 1 51 7053 3568
spec 306 0 2092
subst 315 51 1 7054 7055
intro 7056
gen 7057
mp 7050 7051 7058
= 5 374
imp 7060 89
imp 1047 7061
imp 7062 89
imp 7063 89
all 7064
imp 7065 89
imp 2304 7066
spec 1460 5 2092
spec 7067 1 7068
mp 1416 7069 2092
subst 5063 5 1451 2092 5321
= 302 369
imp 7072 89
all 7073
imp 7074 89
= 302 632
imp 7076 89
all 7077
imp 7078 89
= 302 639
imp 7080 89
all 7081
imp 7082 89
imp 315 7083
imp 7079 7084
spec 322 168 2092
spec 7085 1 7086
spec 306 17 2092
mp 7075 7087 7088
imp 1047 315
spec 7090 1 2092
mp 1450 7091 2092
mp 315 7089 7092
subst 315 1451 5 7071 7093
intro 7094
mp 1452 2092 2092
intro 7096
intro 7097
mp 1454 2092 7098
intro 7099
dne 7100
mp 1452 7095 7101
intro 7102
mp 1450 2092 2092
intro 7104
intro 7105
mp 1454 2092 7106
intro 7107
dne 7108
mp 1450 7103 7109
intro 7110
mp 1455 7111 2092
mp 311 2092 7112
intro 7113
gen 7114
mp 1457 7070 7115
intro 7116
dne 7117
intro 7118
gen 7119
intro 7120
gen 7121
mp 7048 7059 7122
mp 1774 7044 7123
intro 7124
imp 4599 3845
imp 4100 3858
imp 7127 89
imp 7128 89
imp 2689 7129
imp 7130 89
imp 7131 89
imp 4606 7132
imp 7133 89
imp 7134 89
all 7135
imp 7136 89
imp 7137 89
all 7138
imp 7139 89
imp 7140 89
all 7141
imp 7142 89
imp 7143 89
all 7144
imp 7145 89
imp 4605 7146
imp 7147 89
imp 7126 7148
imp 7149 89
+ 112 17
= 7151 0
imp 4730 7152
+ 590 583
* 59 7154
= 7155 17
imp 7156 89
imp 1047 7157
imp 7158 89
imp 7159 89
imp 4702 7160
imp 7161 89
imp 7162 89
imp 2786 7163
imp 7164 89
imp 7165 89
imp 4736 7166
imp 7167 89
imp 7168 89
all 7169
imp 7170 89
imp 7171 89
all 7172
imp 7173 89
imp 7174 89
all 7175
imp 7176 89
imp 7177 89
all 7178
imp 7179 89
imp 4735 7180
imp 7181 89
imp 7153 7182
imp 7183 89
imp 4863 3498
+ 761 590
* 59 7186
= 7187 17
imp 7188 89
imp 1047 7189
imp 7190 89
imp 7191 89
imp 4835 7192
imp 7193 89
imp 7194 89
imp 2194 7195
imp 7196 89
imp 7197 89
imp 4869 7198
imp 7199 89
imp 7200 89
all 7201
imp 7202 89
imp 7203 89
all 7204
imp 7205 89
imp 7206 89
all 7207
imp 7208 89
imp 7209 89
all 7210
imp 7211 89
imp 4868 7212
imp 7213 89
imp 7185 7214
imp 7215 89
* 634 1
* 1021 7217
* 7218 940
* 986 17
= 7219 7220
* 951 112
s 7222
+ 7223 1
= 7224 3181
imp 7225 89
all 7226
imp 7227 89
+ 3186 7222
= 17 7229
imp 7230 89
all 7231
imp 7232 89
imp 7233 89
imp 7228 7234
imp 7235 89
imp 7236 89
imp 3179 7237
imp 7238 89
imp 7239 89
imp 247 7240
imp 7241 89
imp 7242 89
all 7243
imp 7244 89
imp 7245 89
all 7246
imp 7247 89
* 1091 127
s 7249
+ 7250 1
= 7251 1970
imp 7252 89
all 7253
imp 7254 89
+ 1975 7249
= 17 7256
imp 7257 89
all 7258
imp 7259 89
imp 7260 89
imp 7255 7261
imp 7262 89
imp 7263 89
imp 1967 7264
imp 7265 89
imp 7266 89
imp 247 7267
imp 7268 89
imp 7269 89
all 7270
imp 7271 89
imp 7272 89
all 7273
imp 7274 89
* 1558 435
s 7276
+ 7277 1
= 7278 1636
imp 7279 89
all 7280
imp 7281 89
+ 1641 7276
= 17 7283
imp 7284 89
all 7285
imp 7286 89
imp 7287 89
imp 7282 7288
imp 7289 89
imp 7290 89
imp 1633 7291
imp 7292 89
imp 7293 89
imp 247 7294
imp 7295 89
imp 7296 89
all 7297
imp 7298 89
imp 7299 89
all 7300
imp 7301 89
+ 844 634
= 7303 986
+ 986 844
= 7305 951
* 1523 583
s 7307
+ 7308 1
= 7309 1707
imp 7310 89
all 7311
imp 7312 89
+ 1712 7307
= 17 7314
imp 7315 89
all 7316
imp 7317 89
imp 7318 89
imp 7313 7319
imp 7320 89
imp 7321 89
imp 1704 7322
imp 7323 89
imp 7324 89
imp 247 7325
imp 7326 89
imp 7327 89
all 7328
imp 7329 89
imp 7330 89
all 7331
imp 7332 89
= 736 1970
imp 7334 89
all 7335
imp 7336 89
+ 1975 112
= 17 7338
imp 7339 89
all 7340
imp 7341 89
imp 7342 89
imp 7337 7343
imp 7344 89
imp 7345 89
imp 1967 7346
imp 7347 89
imp 7348 89
imp 247 7349
imp 7350 89
imp 7351 89
all 7352
imp 7353 89
imp 7354 89
all 7355
imp 7356 89
* 7220 1
* 7358 1733
= 7359 7222
= 2332 951
imp 7361 89
all 7362
imp 7363 89
= 1733 0
imp 7364 7365
= 3058 1091
imp 7367 89
all 7368
imp 7369 89
+ 1523 112
= 7371 1205
= 633 2169
imp 7373 89
all 7374
imp 7375 89
+ 2174 127
= 17 7377
imp 7378 89
all 7379
imp 7380 89
imp 7381 89
imp 7376 7382
imp 7383 89
imp 7384 89
imp 2165 7385
imp 7386 89
imp 7387 89
imp 247 7388
imp 7389 89
imp 7390 89
all 7391
imp 7392 89
imp 7393 89
all 7394
imp 7395 89
+ 794 761
* 59 7397
= 7398 17
imp 7399 89
imp 1047 7400
imp 7401 89
imp 7402 89
imp 7396 7403
imp 7404 89
imp 7405 89
imp 2382 7406
imp 7407 89
imp 7408 89
imp 7372 7409
imp 7410 89
imp 7411 89
all 7412
imp 7413 89
imp 7414 89
all 7415
imp 7416 89
imp 7417 89
all 7418
imp 7419 89
imp 7420 89
all 7421
imp 7422 89
imp 7370 7423
imp 7424 89
imp 7366 7425
imp 7426 89
imp 7360 7427
imp 7357 7428
imp 7302 7429
imp 7333 7430
imp 7306 7431
+ 951 986
= 7433 1091
* 1205 590
s 7435
+ 7436 1
= 7437 2664
imp 7438 89
all 7439
imp 7440 89
+ 2669 7435
= 17 7442
imp 7443 89
all 7444
imp 7445 89
imp 7446 89
imp 7441 7447
imp 7448 89
imp 7449 89
imp 2661 7450
imp 7451 89
imp 7452 89
imp 247 7453
imp 7454 89
imp 7455 89
all 7456
imp 7457 89
imp 7458 89
all 7459
imp 7460 89
= 736 1636
imp 7462 89
all 7463
imp 7464 89
+ 1641 112
= 17 7466
imp 7467 89
all 7468
imp 7469 89
imp 7470 89
imp 7465 7471
imp 7472 89
imp 7473 89
imp 1633 7474
imp 7475 89
imp 7476 89
imp 247 7477
imp 7478 89
imp 7479 89
all 7480
imp 7481 89
imp 7482 89
all 7483
imp 7484 89
= 3853 7249
= 2507 1091
imp 7487 89
all 7488
imp 7489 89
= 3852 0
imp 7490 7491
= 2998 1558
imp 7493 89
all 7494
imp 7495 89
+ 1205 112
= 7497 1168
= 633 2357
imp 7499 89
all 7500
imp 7501 89
+ 2362 127
= 17 7503
imp 7504 89
all 7505
imp 7506 89
imp 7507 89
imp 7502 7508
imp 7509 89
imp 7510 89
imp 2353 7511
imp 7512 89
imp 7513 89
imp 247 7514
imp 7515 89
imp 7516 89
all 7517
imp 7518 89
imp 7519 89
all 7520
imp 7521 89
+ 942 794
* 59 7523
= 7524 17
imp 7525 89
imp 1047 7526
imp 7527 89
imp 7528 89
imp 7522 7529
imp 7530 89
imp 7531 89
imp 2556 7532
imp 7533 89
imp 7534 89
imp 7498 7535
imp 7536 89
imp 7537 89
all 7538
imp 7539 89
imp 7540 89
all 7541
imp 7542 89
imp 7543 89
all 7544
imp 7545 89
imp 7546 89
all 7547
imp 7548 89
imp 7496 7549
imp 7550 89
imp 7492 7551
imp 7552 89
imp 7486 7553
imp 7485 7554
imp 4100 7555
imp 7461 7556
imp 7434 7557
all 7558
+ 1091 951
= 7560 1558
= 736 1707
imp 7562 89
all 7563
imp 7564 89
+ 1712 112
= 17 7566
imp 7567 89
all 7568
imp 7569 89
imp 7570 89
imp 7565 7571
imp 7572 89
imp 7573 89
imp 1704 7574
imp 7575 89
imp 7576 89
imp 247 7577
imp 7578 89
imp 7579 89
all 7580
imp 7581 89
imp 7582 89
all 7583
imp 7584 89
= 2837 1558
imp 7586 89
all 7587
imp 7588 89
= 7154 0
imp 7589 7590
= 6091 1523
imp 7592 89
all 7593
imp 7594 89
+ 1168 112
= 7596 2166
= 633 2531
imp 7598 89
all 7599
imp 7600 89
+ 2536 127
= 17 7602
imp 7603 89
all 7604
imp 7605 89
imp 7606 89
imp 7601 7607
imp 7608 89
imp 7609 89
imp 2528 7610
imp 7611 89
imp 7612 89
imp 247 7613
imp 7614 89
imp 7615 89
all 7616
imp 7617 89
imp 7618 89
all 7619
imp 7620 89
+ 1083 942
* 59 7622
= 7623 17
imp 7624 89
imp 1047 7625
imp 7626 89
imp 7627 89
imp 7621 7628
imp 7629 89
imp 7630 89
imp 2886 7631
imp 7632 89
imp 7633 89
imp 7597 7634
imp 7635 89
imp 7636 89
all 7637
imp 7638 89
imp 7639 89
all 7640
imp 7641 89
imp 7642 89
all 7643
imp 7644 89
imp 7645 89
all 7646
imp 7647 89
imp 7595 7648
imp 7649 89
imp 7591 7650
imp 7651 89
imp 7156 7652
imp 7585 7653
imp 4702 7654
imp 2786 7655
imp 7561 7656
all 7657
all 7658
+ 2662 1
= 7660 1523
imp 7661 89
all 7662
imp 7663 89
= 7186 0
imp 7664 7665
= 6190 1205
imp 7667 89
all 7668
imp 7669 89
+ 2166 112
= 7671 2354
= 169 6567
imp 7673 89
all 7674
imp 7675 89
imp 7676 286
all 7677
all 7678
s 2521
* 7680 5
s 7681
= 950 7682
imp 7683 89
all 7684
imp 7685 89
* 1 7682
+ 7687 435
= 17 7688
imp 7689 89
all 7690
imp 7691 89
imp 7692 89
imp 7686 7693
imp 7694 89
imp 7695 89
imp 7679 7696
imp 7697 89
imp 7698 89
imp 247 7699
imp 7700 89
imp 7701 89
all 7702
imp 7703 89
imp 7704 89
all 7705
imp 7706 89
= 633 2861
imp 7708 89
all 7709
imp 7710 89
+ 2866 127
= 17 7712
imp 7713 89
all 7714
imp 7715 89
imp 7716 89
imp 7711 7717
imp 7718 89
imp 7719 89
imp 2858 7720
imp 7721 89
imp 7722 89
imp 247 7723
imp 7724 89
imp 7725 89
all 7726
imp 7727 89
imp 7728 89
all 7729
imp 7730 89
+ 1204 1083
* 59 7732
= 7733 17
imp 7734 89
imp 1047 7735
imp 7736 89
imp 7737 89
imp 7731 7738
imp 7739 89
imp 7740 89
imp 7707 7741
imp 7742 89
imp 7743 89
imp 7672 7744
imp 7745 89
imp 7746 89
all 7747
imp 7748 89
imp 7749 89
all 7750
imp 7751 89
imp 7752 89
all 7753
imp 7754 89
imp 7755 89
all 7756
imp 7757 89
imp 7670 7758
imp 7759 89
imp 7666 7760
imp 7761 89
imp 7188 7762
imp 1047 7763
imp 4835 7764
imp 2194 7765
imp 4869 7766
all 7767
all 7768
all 7769
+ 2759 1
= 7771 1205
imp 7772 89
all 7773
imp 7774 89
imp 7775 1150
= 6323 1168
imp 7777 89
all 7778
imp 7779 89
+ 2354 112
= 7781 2158
= 169 6670
imp 7783 89
all 7784
imp 7785 89
imp 7786 286
all 7787
all 7788
s 2851
* 7790 5
s 7791
= 950 7792
imp 7793 89
all 7794
imp 7795 89
* 1 7792
+ 7797 435
= 17 7798
imp 7799 89
all 7800
imp 7801 89
imp 7802 89
imp 7796 7803
imp 7804 89
imp 7805 89
imp 7789 7806
imp 7807 89
imp 7808 89
imp 247 7809
imp 7810 89
imp 7811 89
all 7812
imp 7813 89
imp 7814 89
all 7815
imp 7816 89
= 633 7682
imp 7818 89
all 7819
imp 7820 89
+ 7687 127
= 17 7822
imp 7823 89
all 7824
imp 7825 89
imp 7826 89
imp 7821 7827
imp 7828 89
imp 7829 89
imp 7679 7830
imp 7831 89
imp 7832 89
imp 247 7833
imp 7834 89
imp 7835 89
all 7836
imp 7837 89
imp 7838 89
all 7839
imp 7840 89
imp 7841 1238
imp 7842 89
imp 7843 89
imp 7817 7844
imp 7845 89
imp 7846 89
imp 7782 7847
imp 7848 89
imp 7849 89
all 7850
imp 7851 89
imp 7852 89
all 7853
imp 7854 89
imp 7855 89
all 7856
imp 7857 89
imp 7858 89
all 7859
imp 7860 89
imp 7780 7861
imp 7862 89
imp 7776 7863
imp 7864 89
imp 1144 7865
imp 1047 7866
imp 7396 7867
imp 2382 7868
imp 7372 7869
all 7870
all 7871
all 7872
all 7873
= 1081 1168
+ 2167 1
= 7876 583
imp 7877 89
all 7878
imp 7879 89
imp 7880 1150
= 1152 2166
imp 7882 89
all 7883
imp 7884 89
= 1157 2346
s 6559
= 169 7887
imp 7888 89
all 7889
imp 7890 89
imp 7891 286
all 7892
all 7893
s 6567
* 7895 5
s 7896
= 950 7897
imp 7898 89
all 7899
imp 7900 89
* 1 7897
+ 7902 435
= 17 7903
imp 7904 89
all 7905
imp 7906 89
imp 7907 89
imp 7901 7908
imp 7909 89
imp 7910 89
imp 7894 7911
imp 7912 89
imp 7913 89
imp 247 7914
imp 7915 89
imp 7916 89
all 7917
imp 7918 89
imp 7919 89
all 7920
imp 7921 89
imp 7922 1241
imp 7923 89
imp 7924 89
imp 7886 7925
imp 7926 89
imp 7927 89
all 7928
imp 7929 89
imp 7930 89
all 7931
imp 7932 89
imp 7933 89
all 7934
imp 7935 89
imp 7936 89
all 7937
imp 7938 89
imp 7885 7939
imp 7940 89
imp 7881 7941
imp 7942 89
imp 1144 7943
imp 1047 7944
imp 1142 7945
imp 2556 7946
imp 7875 7947
all 7948
all 7949
all 7950
all 7951
all 7952
spec 1273 986 2092
spec 7953 844 7954
spec 7874 940 7955
spec 7770 634 7956
spec 7659 7220 7957
spec 7559 1021 7958
spec 7432 7217 7959
= 7305 1
+ 844 435
s 7962
+ 986 583
s 7964
= 7965 193
refl 7963
law 7967
subst 7966 7962 590 2092 7968
+ 435 583
+ 51 7970
+ 51 7971
= 1 7965
= 7965 1
+ 7971 51
+ 583 590
+ 51 7976
+ 7977 51
= 7978 1
+ 7970 51
+ 51 7980
+ 7976 51
+ 51 7982
= 7983 302
= 7982 1
+ 51 583
+ 435 7986
+ 583 302
+ 51 1152
= 7988 7989
+ 590 8
+ 5 2150
= 7991 7992
all 7993
spec 34 435 2092
spec 7994 51 7995
spec 7990 583 7996
+ 583 51
+ 435 7998
+ 590 51
+ 583 8000
= 8001 1152
+ 1 590
= 2150 8003
spec 15 583 2092
spec 8004 51 8005
refl 7999
law 8007
subst 8002 7998 7986 8006 8008
+ 7976 1
+ 583 2150
= 8010 8011
+ 590 5
+ 8013 1
= 8014 7991
all 8015
spec 23 435 2092
spec 8016 583 8017
spec 8012 51 8018
subst 7985 7999 7987 8009 8019
subst 7985 7987 7971 7997 8020
refl 7981
law 8022
subst 7984 7980 7971 8021 8023
+ 7977 1
+ 51 8010
= 8025 8026
+ 51 5
+ 8028 1
+ 51 8
= 8029 8030
all 8031
spec 23 51 2092
spec 8032 7970 8033
spec 8027 51 8034
subst 7979 7981 7972 8024 8035
s 7971
= 1 7978
+ 7971 0
s 8039
+ 7977 0
s 8041
= 8042 193
add0 7971
law 8044
refl 8040
law 8046
subst 8043 8039 7971 8045 8047
addS 7971 0
law 8049
subst 7979 8040 8037 8048 8050
refl 7975
law 8052
subst 8038 7975 8037 8051 8053
= 7964 1
+ 7986 435
+ 51 590
+ 8057 583
= 8058 1
+ 51 3852
+ 51 7154
= 8061 302
spec 8004 435 8005
refl 8060
law 8064
subst 8062 3852 7970 8063 8065
+ 8057 1
+ 51 2150
= 8067 8068
spec 8032 583 8033
spec 8069 435 8070
subst 8059 8060 7971 8066 8071
+ 1 583
= 7964 8073
= 986 1
= 1 8000
= 8000 1
+ 583 0
s 8078
+ 590 0
s 8080
= 8081 193
add0 583
law 8083
refl 8079
law 8085
subst 8082 8078 583 8084 8086
addS 583 0
law 8088
subst 8077 8079 844 8087 8089
refl 7998
law 8091
subst 8076 7998 844 8090 8092
subst 8075 7998 7986 8006 8093
refl 7962
law 8095
subst 8074 844 7986 8094 8096
subst 8055 8056 7971 8072 8097
subst 7966 7962 7971 8098 7968
subst 7974 8037 7975 8054 8099
subst 7974 7975 7972 8036 8100
subst 7973 7963 7972 8101 7968
+ 51 435
+ 7986 8103
+ 8057 7986
= 8105 1
+ 583 8103
+ 51 8107
+ 590 7986
+ 51 8109
= 8110 302
= 8109 1
+ 590 302
= 8113 8068
+ 761 8
+ 5 2338
= 8115 8116
all 8117
spec 34 583 2092
spec 8118 51 8119
spec 8114 435 8120
subst 8112 8060 7971 8066 8121
refl 8108
law 8123
subst 8111 8107 7971 8122 8124
spec 8069 8103 8070
subst 8106 8108 7972 8125 8126
+ 7986 634
+ 8057 844
= 8129 8067
= 844 1
+ 435 51
= 1152 8073
spec 15 435 2092
spec 8133 51 8134
= 1 7998
= 7998 1
+ 435 0
s 8138
= 8079 193
add0 435
law 8141
refl 8139
law 8143
subst 8140 8138 435 8142 8144
addS 435 0
law 8146
subst 8137 8139 634 8145 8147
refl 8132
law 8149
subst 8136 8132 634 8148 8150
subst 8131 8132 8103 8135 8151
refl 8128
law 8153
subst 8130 634 8103 8152 8154
+ 1 844
= 7305 8156
refl 7303
law 8158
subst 8157 844 7986 8094 8159
subst 7961 8128 8104 8155 8160
subst 7961 8104 7972 8127 8161
subst 7961 7972 7963 8102 8162
subst 7961 7963 986 7969 8163
mp 7304 7960 8164
= 736 1525
imp 8166 89
all 8167
imp 8168 89
+ 1530 112
= 17 8170
imp 8171 89
all 8172
imp 8173 89
imp 8174 89
imp 8169 8175
imp 8176 89
imp 8177 89
imp 1522 8178
imp 8179 89
imp 8180 89
imp 247 8181
imp 8182 89
imp 8183 89
all 8184
imp 8185 89
imp 8186 89
all 8187
imp 8188 89
* 1523 112
s 8190
+ 8191 1
= 8192 1707
imp 8193 89
all 8194
imp 8195 89
+ 1712 8190
= 17 8197
imp 8198 89
all 8199
imp 8200 89
imp 8201 89
imp 8196 8202
imp 8203 89
imp 8204 89
imp 1704 8205
imp 8206 89
imp 8207 89
imp 247 8208
imp 8209 89
imp 8210 89
all 8211
imp 8212 89
imp 8213 89
all 8214
imp 8215 89
imp 8189 8216
spec 884 590 2092
spec 8217 17 8218
mp 1843 8219 2092
mp 7302 8165 8220
* 1558 112
s 8222
+ 8223 1
= 8224 1636
imp 8225 89
all 8226
imp 8227 89
+ 1641 8222
= 17 8229
imp 8230 89
all 8231
imp 8232 89
imp 8233 89
imp 8228 8234
imp 8235 89
imp 8236 89
imp 1633 8237
imp 8238 89
imp 8239 89
imp 247 8240
imp 8241 89
imp 8242 89
all 8243
imp 8244 89
imp 8245 89
all 8246
imp 8247 89
imp 5897 8248
spec 884 583 2092
spec 8249 5 8250
mp 1867 8251 2092
mp 7275 8221 8252
* 1091 112
s 8254
+ 8255 1
= 8256 1970
imp 8257 89
all 8258
imp 8259 89
+ 1975 8254
= 17 8261
imp 8262 89
all 8263
imp 8264 89
imp 8265 89
imp 8260 8266
imp 8267 89
imp 8268 89
imp 1967 8269
imp 8270 89
imp 8271 89
imp 247 8272
imp 8273 89
imp 8274 89
all 8275
imp 8276 89
imp 8277 89
all 8278
imp 8279 89
imp 6315 8280
spec 884 435 2092
spec 8281 1 8282
mp 5847 8283 2092
mp 7248 8253 8284
* 7220 1021
* 8286 1733
= 8287 1
* 5 7217
* 8289 127
* 844 8290
* 1021 1
* 8292 112
* 634 8293
+ 8291 8294
* 17 1021
* 8296 435
* 986 8297
* 7220 5
* 8299 127
* 844 8300
+ 8298 8301
= 8302 1
* 844 17
* 634 17
+ 8304 8305
* 986 112
* 844 112
+ 8307 8308
* 193 112
= 8309 8310
= 1 761
= 1 7964
subst 8313 7962 590 2092 8096
refl 590
law 8315
subst 8312 590 7962 8314 8316
= 8309 1
+ 5967 5990
+ 17 8319
+ 17 8320
* 7963 17
* 7965 112
= 1 8323
= 8323 1
* 7972 17
+ 51 7977
* 8327 112
= 8328 1
* 51 17
* 7971 17
+ 8330 8331
* 51 112
* 7977 112
+ 8333 8334
= 8335 1
+ 17 8331
+ 112 8334
= 8338 113
= 8334 1
* 7970 17
+ 8330 8341
* 7976 112
+ 8333 8343
= 8344 1
+ 17 8341
+ 112 8343
= 8347 113
= 8343 1
+ 3116 6003
+ 5978 6929
= 8351 1
+ 5967 6003
* 112 583
+ 8354 6929
+ 8354 1
= 8355 8356
refl 8353
law 8358
subst 8357 6003 5990 6934 8359
+ 1 6929
= 8351 8361
refl 8350
law 8363
subst 8362 3116 5967 5984 8364
subst 8352 8353 8319 8360 8365
* 7976 1
+ 5955 5954
= 8367 8368
* 8013 1
+ 5954 59
= 8370 8371
all 8372
spec 80 435 2092
spec 8373 583 8374
spec 8369 17 8375
subst 8349 8350 8319 8366 8376
refl 8346
law 8378
subst 8348 8341 8319 8377 8379
+ 1 8343
= 8344 8381
spec 56 17 2092
refl 8342
law 8384
subst 8382 8330 17 8383 8385
subst 8345 8346 8320 8380 8386
* 7977 1
+ 55 8367
= 8388 8389
* 8028 1
+ 55 59
= 8391 8392
all 8393
spec 80 51 2092
spec 8394 7970 8395
spec 8390 17 8396
subst 8340 8342 8320 8387 8397
refl 8337
law 8399
subst 8339 8331 8320 8398 8400
+ 1 8334
= 8335 8402
refl 8332
law 8404
subst 8403 8330 17 8383 8405
subst 8336 8337 8321 8401 8406
* 8327 1
+ 55 8388
= 8408 8409
spec 8394 7971 8395
spec 8410 17 8411
subst 8329 8332 8321 8407 8412
= 8323 6005
refl 8322
law 8415
subst 8414 7963 7972 8101 8416
subst 8325 8326 8321 8413 8417
subst 8324 8322 8321 8418 8416
+ 17 5990
+ 17 5967
+ 8420 8421
* 112 590
+ 112 8423
+ 112 8354
+ 8424 8425
= 8426 1
+ 5990 8421
+ 17 8428
+ 8423 8425
+ 112 8430
= 8431 113
= 8430 1
+ 5990 5967
+ 17 8434
+ 8423 8354
+ 112 8436
= 8437 113
+ 8423 1
+ 1 8423
= 8439 8440
spec 15 5990 2092
spec 8441 5967 8442
refl 8435
law 8444
subst 8438 8434 8319 8443 8445
+ 8423 113
+ 112 8439
= 8447 8448
* 127 761
+ 8450 8
+ 8450 1
+ 5 8452
= 8451 8453
all 8454
spec 34 5990 2092
spec 8455 17 8456
spec 8449 5967 8457
subst 8433 8435 8320 8446 8458
refl 8429
law 8460
subst 8432 8428 8320 8459 8461
+ 8424 1
= 8463 8448
+ 127 5
+ 8465 1
+ 127 8
= 8466 8467
all 8468
spec 23 17 2092
spec 8469 5990 8470
spec 8464 8421 8471
subst 8427 8429 8321 8462 8472
+ 8420 8305
+ 8424 8308
= 8475 8463
= 8308 1
* 8103 17
* 7986 112
= 8479 1
+ 8330 3116
+ 8333 5978
= 8482 1
+ 17 3116
+ 112 5978
= 8485 113
refl 8484
law 8487
subst 8486 3116 5967 5984 8488
+ 1 5978
= 8482 8490
refl 8481
law 8492
subst 8491 8330 17 8383 8493
subst 8483 8484 8421 8489 8494
* 7986 1
+ 55 5955
= 8496 8497
spec 8394 435 8395
spec 8498 17 8499
subst 8480 8481 8421 8495 8500
= 8308 6005
refl 8305
law 8503
subst 8502 634 8103 8152 8504
subst 8477 8478 8421 8501 8505
refl 8474
law 8507
subst 8476 8305 8421 8506 8508
+ 1 8308
= 8309 8510
= 8307 1
* 7986 17
* 8057 112
= 8514 1
+ 8330 6003
+ 8333 6929
= 8517 1
+ 17 6003
+ 112 6929
= 8520 113
refl 8519
law 8522
subst 8521 6003 5990 6934 8523
= 8517 8361
refl 8516
law 8526
subst 8525 8330 17 8383 8527
subst 8518 8519 8420 8524 8528
* 8057 1
+ 55 5954
= 8530 8531
spec 8394 583 8395
spec 8532 17 8533
subst 8515 8516 8420 8529 8534
= 8307 6005
refl 8304
law 8537
subst 8536 844 7986 8094 8538
subst 8512 8513 8420 8535 8539
refl 8306
law 8541
subst 8511 8304 8420 8540 8542
subst 8318 8474 8422 8509 8543
subst 8318 8422 8321 8473 8544
subst 8318 8321 8322 8419 8545
subst 8311 7962 590 8317 8546
* 986 1
+ 8548 8301
= 8549 8309
= 1 8297
+ 583 634
= 8552 590
imp 4770 1150
imp 4195 5720
imp 8555 89
imp 8556 89
imp 4776 8557
imp 8558 89
imp 8559 89
all 8560
imp 8561 89
imp 8562 89
all 8563
imp 8564 89
imp 8565 89
all 8566
imp 8567 89
imp 8568 89
all 8569
imp 8570 89
imp 4775 8571
imp 8572 89
imp 8554 8573
imp 8574 89
+ 590 844
= 8576 761
* 70 435
= 8578 112
imp 7357 8579
imp 1843 8580
imp 2331 8581
imp 8577 8582
imp 6090 8583
+ 761 986
= 8585 794
= 3928 127
imp 7485 8587
imp 2713 8588
imp 6182 8589
imp 8586 8590
imp 6156 8591
all 8592
+ 794 951
= 8594 942
imp 7585 4536
imp 1232 8596
imp 1195 8597
imp 8595 8598
imp 6265 8599
all 8600
all 8601
imp 1047 1234
imp 2218 8603
imp 4195 8604
imp 4776 8605
imp 6425 8606
all 8607
all 8608
all 8609
imp 6439 1150
imp 6507 1238
imp 8612 89
imp 8613 89
imp 6483 8614
imp 8615 89
imp 8616 89
imp 6448 8617
imp 8618 89
imp 8619 89
all 8620
imp 8621 89
imp 8622 89
all 8623
imp 8624 89
imp 8625 89
all 8626
imp 8627 89
imp 8628 89
all 8629
imp 8630 89
imp 6446 8631
imp 8632 89
imp 8611 8633
imp 8634 89
imp 2416 1491
imp 4933 8636
imp 6060 8637
imp 8635 8638
all 8639
all 8640
all 8641
all 8642
= 6546 583
imp 8644 89
all 8645
imp 8646 89
imp 8647 1150
= 1152 1196
imp 8649 89
all 8650
imp 8651 89
= 1157 2345
imp 6594 1241
imp 8654 89
imp 8655 89
imp 8653 8656
imp 8657 89
imp 8658 89
all 8659
imp 8660 89
imp 8661 89
all 8662
imp 8663 89
imp 8664 89
all 8665
imp 8666 89
imp 8667 89
all 8668
imp 8669 89
imp 8652 8670
imp 8671 89
imp 8648 8672
imp 8673 89
= 1081 1167
imp 6126 1492
imp 8675 8676
imp 8674 8677
all 8678
all 8679
all 8680
all 8681
all 8682
spec 1501 590 2092
spec 8683 583 8684
spec 8643 127 8685
spec 8610 634 8686
spec 8602 17 8687
spec 8593 5 8688
spec 8584 7217 8689
mp 8575 8690 2092
= 8576 1
subst 8313 7962 7971 8098 8096
= 8576 2150
refl 8552
law 8695
subst 8694 634 8103 8152 8696
subst 8692 8107 7971 8122 8697
subst 8692 7971 7962 8693 8698
subst 8692 7962 590 2092 8699
mp 8553 8691 8700
mp 1843 8701 2092
mp 1867 8702 2092
mp 7248 8703 8284
refl 8290
law 8705
subst 8551 8290 17 8704 8706
* 844 1
+ 8307 8708
= 8709 8309
= 1 8300
= 7962 590
imp 4804 3207
imp 4835 4540
imp 8714 89
imp 8715 89
imp 4195 8716
imp 8717 89
imp 8718 89
imp 4811 8719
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
imp 4809 8733
imp 8734 89
imp 8713 8735
imp 8736 89
= 2998 951
imp 8738 89
all 8739
imp 8740 89
imp 8741 1150
= 3058 794
imp 8743 89
all 8744
imp 8745 89
= 7371 1204
imp 7396 1238
imp 8748 89
imp 8749 89
imp 4933 8750
imp 8751 89
imp 8752 89
imp 8747 8753
imp 8754 89
imp 8755 89
all 8756
imp 8757 89
imp 8758 89
all 8759
imp 8760 89
imp 8761 89
all 8762
imp 8763 89
imp 8764 89
all 8765
imp 8766 89
imp 8746 8767
imp 8768 89
imp 8742 8769
imp 8770 89
= 7964 761
* 7358 127
= 8773 112
imp 6315 8774
imp 7302 8775
imp 2331 8776
imp 8772 8777
imp 8771 8778
= 6091 1091
imp 8780 89
all 8781
imp 8782 89
imp 8783 6054
= 2998 942
imp 8785 89
all 8786
imp 8787 89
= 7497 1167
imp 7522 6066
imp 8790 89
imp 8791 89
imp 6126 8792
imp 8793 89
imp 8794 89
imp 8789 8795
imp 8796 89
imp 8797 89
all 8798
imp 8799 89
imp 8800 89
all 8801
imp 8802 89
imp 8803 89
all 8804
imp 8805 89
imp 8806 89
all 8807
imp 8808 89
imp 8788 8809
imp 8810 89
imp 8784 8811
imp 8812 89
+ 951 590
= 8814 794
= 1586 127
imp 5897 8816
imp 4100 8817
imp 6182 8818
imp 8815 8819
imp 8813 8820
all 8821
= 6190 1558
imp 8823 89
all 8824
imp 8825 89
imp 8826 6096
= 6091 1083
imp 8828 89
all 8829
imp 8830 89
= 7596 1196
imp 7621 6132
imp 8833 89
imp 8834 89
imp 6235 8835
imp 8836 89
imp 8837 89
imp 8832 8838
imp 8839 89
imp 8840 89
all 8841
imp 8842 89
imp 8843 89
all 8844
imp 8845 89
imp 8846 89
all 8847
imp 8848 89
imp 8849 89
all 8850
imp 8851 89
imp 8831 8852
imp 8853 89
imp 8827 8854
imp 8855 89
+ 1091 761
= 8857 942
imp 8189 3929
imp 4702 8859
imp 1195 8860
imp 8858 8861
imp 8856 8862
all 8863
all 8864
= 6323 1523
imp 8866 89
all 8867
imp 8868 89
imp 8869 6195
= 6190 1204
imp 8871 89
all 8872
imp 8873 89
= 7671 1159
imp 7731 6241
imp 8876 89
imp 8877 89
imp 6371 8878
imp 8879 89
imp 8880 89
imp 8875 8881
imp 8882 89
imp 8883 89
all 8884
imp 8885 89
imp 8886 89
all 8887
imp 8888 89
imp 8889 89
all 8890
imp 8891 89
imp 8892 89
all 8893
imp 8894 89
imp 8874 8895
imp 8896 89
imp 8870 8897
imp 8898 89
imp 1047 4536
imp 4835 8900
imp 4195 8901
imp 4811 8902
imp 8899 8903
all 8904
all 8905
all 8906
= 6435 1205
imp 8908 89
all 8909
imp 8910 89
imp 8911 1150
= 6323 1167
imp 8913 89
all 8914
imp 8915 89
= 7781 2157
imp 6483 7844
imp 8918 89
imp 8919 89
imp 8917 8920
imp 8921 89
imp 8922 89
all 8923
imp 8924 89
imp 8925 89
all 8926
imp 8927 89
imp 8928 89
all 8929
imp 8930 89
imp 8931 89
all 8932
imp 8933 89
imp 8916 8934
imp 8935 89
imp 8912 8936
imp 8937 89
imp 7396 1491
imp 4933 8939
imp 8747 8940
imp 8938 8941
all 8942
all 8943
all 8944
all 8945
spec 8683 844 8684
spec 8946 112 8947
spec 8907 435 8948
spec 8865 17 8949
spec 8822 1021 8950
spec 8779 1 8951
mp 8737 8952 2092
mp 8712 8953 2092
mp 1843 8954 2092
mp 7275 8955 8252
mp 5847 8956 2092
refl 8293
law 8958
subst 8711 8293 17 8957 8959
subst 8710 17 8293 8960 8542
subst 8550 17 8290 8707 8961
subst 8303 8306 7220 8547 8962
* 5 112
* 1 8964
* 112 435
* 5 8966
* 1 8967
* 435 583
* 112 8969
* 5 8970
* 1 8971
* 5 8354
* 1 8973
* 5 127
* 1 8975
* 127 435
* 5 8977
* 1 8978
* 127 8969
* 5 8980
* 1 8981
* 127 583
* 5 8983
* 1 8984
+ 8982 8985
+ 8979 8986
+ 8976 8987
+ 8974 8988
+ 8972 8989
+ 8968 8990
+ 8965 8991
= 1 8302
+ 8972 8974
+ 8968 8994
+ 8965 8995
+ 8988 8996
* 17 8969
* 5 8998
* 583 590
* 435 9000
* 17 9001
* 5 9002
* 435 590
* 17 9004
* 5 9005
+ 9003 9006
+ 8999 9007
+ 5968 9008
* 17 127
* 5 9010
* 17 8983
* 5 9012
* 127 9000
* 17 9014
* 5 9015
* 127 590
* 17 9017
* 5 9018
+ 9016 9019
+ 9013 9020
+ 9011 9021
+ 9009 9022
= 9023 1
+ 8974 8987
+ 8972 9025
+ 8968 9026
+ 8965 9027
+ 8976 9028
+ 9019 9008
+ 9016 9030
+ 9013 9031
+ 9011 9032
+ 5968 9033
= 9034 1
+ 8976 9027
+ 8965 9036
+ 5968 9032
+ 9011 9038
+ 9011 1
= 9039 9040
= 9038 1
+ 8976 9026
+ 8968 9043
+ 5968 9031
+ 9013 9045
+ 9013 1
= 9046 9047
= 9045 1
+ 8976 9025
+ 8972 9050
+ 5968 9030
+ 9016 9052
+ 9016 1
= 9053 9054
+ 9019 1
+ 5968 9056
+ 5968 1
+ 9019 9058
= 9057 9059
* 17 8354
+ 9061 8
+ 9061 1
+ 5 9063
= 9062 9064
all 9065
spec 34 8976 2092
spec 9066 8974 9067
spec 9060 8987 9068
refl 9051
law 9070
subst 9055 9050 8989 9069 9071
+ 5968 9054
+ 9016 9058
= 9073 9074
spec 9066 8972 9067
spec 9075 9025 9076
subst 9049 9051 8990 9072 9077
refl 9044
law 9079
subst 9048 9043 8990 9078 9080
+ 5968 9047
+ 9013 9058
= 9082 9083
spec 9066 8968 9067
spec 9084 9026 9085
subst 9042 9044 8991 9081 9086
refl 9037
law 9088
subst 9041 9036 8991 9087 9089
+ 5968 9040
+ 9011 9058
= 9091 9092
spec 9066 8965 9067
spec 9093 9027 9094
subst 9035 9037 8992 9090 9095
+ 8987 8996
+ 8976 9097
+ 9008 9022
+ 5968 9099
= 9100 9058
= 9099 1
+ 8974 8986
+ 8972 9103
+ 8968 9104
+ 8965 9105
+ 8979 9106
+ 9019 9007
+ 9016 9108
+ 9013 9109
+ 9011 9110
+ 8999 9111
= 9112 1
+ 8979 9105
+ 8965 9114
+ 8999 9110
+ 9011 9116
= 9117 9040
= 9116 1
+ 8979 9104
+ 8968 9120
+ 8999 9109
+ 9013 9122
= 9123 9047
= 9122 1
+ 8979 9103
+ 8972 9126
+ 8999 9108
+ 9016 9128
= 9129 9054
+ 8999 9056
+ 8999 1
+ 9019 9132
= 9131 9133
* 112 9000
* 17 9135
+ 9136 8
+ 9136 1
+ 5 9138
= 9137 9139
all 9140
spec 34 8979 2092
spec 9141 8974 9142
spec 9134 8986 9143
refl 9127
law 9145
subst 9130 9126 9025 9144 9146
+ 8999 9054
+ 9016 9132
= 9148 9149
spec 9141 8972 9142
spec 9150 9103 9151
subst 9125 9127 9026 9147 9152
refl 9121
law 9154
subst 9124 9120 9026 9153 9155
+ 8999 9047
+ 9013 9132
= 9157 9158
spec 9141 8968 9142
spec 9159 9104 9160
subst 9119 9121 9027 9156 9161
refl 9115
law 9163
subst 9118 9114 9027 9162 9164
+ 8999 9040
+ 9011 9132
= 9166 9167
spec 9141 8965 9142
spec 9168 9105 9169
subst 9113 9115 9028 9165 9170
+ 8986 8996
+ 8979 9172
+ 9007 9022
+ 8999 9174
= 9175 9132
= 9174 1
+ 8974 8985
+ 8972 9178
+ 8968 9179
+ 8965 9180
+ 8982 9181
+ 9019 9006
+ 9016 9183
+ 9013 9184
+ 9011 9185
+ 9003 9186
= 9187 1
+ 8982 9180
+ 8965 9189
+ 9003 9185
+ 9011 9191
= 9192 9040
= 9191 1
+ 8982 9179
+ 8968 9195
+ 9003 9184
+ 9013 9197
= 9198 9047
= 9197 1
+ 8982 9178
+ 8972 9201
+ 9003 9183
+ 9016 9203
= 9204 9054
+ 9003 9056
+ 9003 1
+ 9019 9207
= 9206 9208
* 590 761
* 583 9210
* 112 9211
* 17 9212
+ 9213 8
+ 9213 1
+ 5 9215
= 9214 9216
all 9217
spec 34 8982 2092
spec 9218 8974 9219
spec 9209 8985 9220
refl 9202
law 9222
subst 9205 9201 9103 9221 9223
+ 9003 9054
+ 9016 9207
= 9225 9226
spec 9218 8972 9219
spec 9227 9178 9228
subst 9200 9202 9104 9224 9229
refl 9196
law 9231
subst 9199 9195 9104 9230 9232
+ 9003 9047
+ 9013 9207
= 9234 9235
spec 9218 8968 9219
spec 9236 9179 9237
subst 9194 9196 9105 9233 9238
refl 9190
law 9240
subst 9193 9189 9105 9239 9241
+ 9003 9040
+ 9011 9207
= 9243 9244
spec 9218 8965 9219
spec 9245 9180 9246
subst 9188 9190 9106 9242 9247
+ 8985 8996
+ 8982 9249
+ 9006 9022
+ 9003 9251
= 9252 9207
= 9251 1
+ 8985 8995
+ 8965 9255
+ 9006 9021
+ 9011 9257
= 9258 9040
= 9257 1
+ 8985 8994
+ 8968 9261
+ 9006 9020
+ 9013 9263
= 9264 9047
= 9263 1
+ 8985 8974
+ 8972 9267
+ 9006 9019
+ 9016 9269
= 9270 9054
+ 9006 1
+ 1 9006
= 9272 9273
spec 15 8985 2092
spec 9274 8974 9275
refl 9268
law 9277
subst 9271 9267 9178 9276 9278
+ 9006 9054
+ 9016 9272
= 9280 9281
* 583 761
* 112 9283
* 17 9284
+ 9285 8
+ 9285 1
+ 5 9287
= 9286 9288
all 9289
spec 34 8985 2092
spec 9290 8972 9291
spec 9282 8974 9292
subst 9266 9268 9179 9279 9293
refl 9262
law 9295
subst 9265 9261 9179 9294 9296
+ 9006 9047
+ 9013 9272
= 9298 9299
spec 9290 8968 9291
spec 9300 8994 9301
subst 9260 9262 9180 9297 9302
refl 9256
law 9304
subst 9259 9255 9180 9303 9305
+ 9006 9040
+ 9011 9272
= 9307 9308
spec 9290 8965 9291
spec 9309 8995 9310
subst 9254 9256 9181 9306 9311
refl 9250
law 9313
subst 9253 9249 9181 9312 9314
+ 9007 1
+ 9003 9272
= 9316 9317
+ 9213 5
+ 9319 1
= 9320 9214
all 9321
spec 23 8982 2092
spec 9322 8985 9323
spec 9318 8996 9324
subst 9177 9250 9182 9315 9325
subst 9177 9182 9106 9248 9326
refl 9173
law 9328
subst 9176 9172 9106 9327 9329
+ 9008 1
+ 8999 9316
= 9331 9332
+ 9136 5
+ 9334 1
= 9335 9137
all 9336
spec 23 8979 2092
spec 9337 8986 9338
spec 9333 8996 9339
subst 9102 9173 9107 9330 9340
subst 9102 9107 9028 9171 9341
refl 9098
law 9343
subst 9101 9097 9028 9342 9344
+ 9009 1
+ 5968 9331
= 9346 9347
+ 9061 5
+ 9349 1
= 9350 9062
all 9351
spec 23 8976 2092
spec 9352 8987 9353
spec 9348 8996 9354
subst 9024 9098 9029 9345 9355
subst 9024 9029 8992 9096 9356
+ 8988 8294
+ 9009 8301
= 9359 9346
= 8301 1
+ 8965 8974
* 8103 9362
+ 9011 9019
* 7986 9364
= 9365 1
+ 8968 8972
+ 9362 9367
+ 9013 9016
+ 9364 9369
= 9370 1
+ 8974 9367
+ 8965 9372
+ 9019 9369
+ 9011 9374
= 9375 9040
= 9374 1
+ 8974 8972
+ 8968 9378
+ 9019 9016
+ 9013 9380
= 9381 9047
+ 1 9019
= 9056 9383
spec 15 8974 2092
spec 9384 8972 9385
refl 9379
law 9387
subst 9382 9378 8994 9386 9388
+ 9019 9047
+ 9013 9056
= 9390 9391
* 435 761
* 112 9393
* 17 9394
+ 9395 8
+ 9395 1
+ 5 9397
= 9396 9398
all 9399
spec 34 8974 2092
spec 9400 8968 9401
spec 9392 8972 9402
subst 9377 9379 8995 9389 9403
refl 9373
law 9405
subst 9376 9372 8995 9404 9406
+ 9364 1
+ 9011 9056
= 9408 9409
* 17 8966
+ 9411 5
+ 9412 1
+ 9411 8
= 9413 9414
all 9415
spec 23 8965 2092
spec 9416 8974 9417
spec 9410 9367 9418
subst 9371 9373 8996 9407 9419
* 51 9362
* 435 9362
+ 9421 9422
* 51 9364
* 583 9364
+ 9424 9425
= 9426 1
+ 9362 9422
+ 9364 9425
= 9429 9408
= 9425 1
* 435 8965
* 435 8974
+ 9432 9433
* 583 9011
* 583 9019
+ 9435 9436
= 9437 1
+ 8968 9433
+ 9013 9436
= 9440 9047
= 9436 1
* 435 8973
* 1 9443
* 583 9018
* 5 9445
= 9446 59
= 9445 1
* 435 8354
* 5 9449
* 583 9017
* 17 9451
= 9452 70
= 9451 1
* 8966 583
* 8983 1
* 127 5955
= 9456 9457
* 6001 1
* 435 59
= 9459 9460
all 9461
spec 86 112 2092
spec 9462 435 9463
spec 9458 583 9464
* 435 112
* 9466 583
* 583 127
* 9468 590
= 9469 6918
spec 5982 112 5983
refl 9467
law 9472
subst 9470 9466 8966 9471 9473
= 1 9469
* 9468 1
* 127 1
* 583 9477
= 9476 9478
spec 6019 112 6020
spec 9479 583 9480
subst 9475 9467 9449 9481 9473
subst 9454 9467 9455 9474 9482
subst 9454 9455 8970 9465 9483
refl 9450
law 9485
subst 9453 9449 8970 9484 9486
* 5988 8354
spec 5993 8354 5999
* 6001 8354
* 6003 9017
* 1 9017
= 9491 9492
refl 9490
law 9494
subst 9493 6001 5988 6007 9495
= 1 9491
spec 6014 8354 6021
subst 9497 9490 9443 9498 9495
subst 9448 9490 9488 9496 9499
subst 9448 9488 9450 9489 9500
subst 9448 9450 8971 9487 9501
refl 9444
law 9503
subst 9447 9443 8971 9502 9504
* 1 435
* 9506 8973
* 6938 1
* 5 5955
= 9508 9509
spec 86 1 2092
spec 85 435 9511
spec 9510 8973 9512
* 435 1
* 9514 8973
* 6946 9018
* 1 9018
= 9516 9517
spec 5982 1 5983
refl 9515
law 9520
subst 9518 9514 9506 9519 9521
= 1 9516
* 6946 1
* 583 59
= 9524 9525
spec 6019 1 6020
spec 9526 8973 9527
subst 9523 9515 9433 9528 9521
subst 9442 9515 9507 9522 9529
subst 9442 9507 9444 9513 9530
subst 9442 9444 8972 9505 9531
refl 9439
law 9533
subst 9441 9433 8972 9532 9534
+ 1 9436
= 9437 9536
= 9435 1
* 435 8964
* 1 9539
* 583 9010
* 5 9541
= 9542 59
= 9541 1
* 5 9466
* 17 9468
= 9546 70
refl 9545
law 9548
subst 9547 9466 8966 9471 9549
* 5988 112
spec 5993 112 5999
* 6001 112
* 6003 127
* 1 127
= 9554 9555
refl 9553
law 9557
subst 9556 6001 5988 6007 9558
= 1 9554
spec 6014 112 6021
subst 9560 9553 9539 9561 9558
subst 9544 9553 9551 9559 9562
subst 9544 9551 9545 9552 9563
subst 9544 9545 8967 9550 9564
refl 9540
law 9566
subst 9543 9539 8967 9565 9567
* 9506 8964
spec 9510 8964 9512
* 9514 8964
* 6946 9010
* 1 9010
= 9572 9573
refl 9571
law 9575
subst 9574 9514 9506 9519 9576
= 1 9572
spec 9526 8964 9527
subst 9578 9571 9432 9579 9576
subst 9538 9571 9569 9577 9580
subst 9538 9569 9540 9570 9581
subst 9538 9540 8968 9568 9582
refl 9434
law 9584
subst 9537 9432 8968 9583 9585
subst 9438 9439 9367 9535 9586
* 583 9040
+ 9435 5955
= 9588 9589
* 590 8
+ 6015 5954
= 9591 9592
all 9593
spec 74 435 2092
spec 9594 8965 9595
spec 9590 8974 9596
subst 9431 9434 9367 9587 9597
refl 9428
law 9599
subst 9430 9422 9367 9598 9600
+ 1 9425
= 9426 9602
= 9424 1
* 51 8965
* 51 8974
+ 9605 9606
* 51 9011
* 51 9019
+ 9608 9609
= 9610 1
+ 8965 9606
+ 9011 9609
= 9613 9040
spec 56 8974 2092
refl 9612
law 9616
subst 9614 9606 8974 9615 9617
+ 1 9609
= 9610 9619
spec 56 8965 2092
refl 9607
law 9622
subst 9620 9605 8965 9621 9623
subst 9611 9612 9362 9618 9624
* 51 9040
+ 9608 55
= 9626 9627
* 51 8
+ 233 55
= 9629 9630
all 9631
spec 74 51 2092
spec 9632 8965 9633
spec 9628 8974 9634
subst 9604 9607 9362 9625 9635
refl 9423
law 9637
subst 9603 9421 9362 9636 9638
subst 9427 9428 9368 9601 9639
spec 8498 9362 8499
subst 9366 9423 9368 9640 9641
subst 9366 9368 8996 9420 9642
* 8103 8293
* 7986 8300
= 9645 8496
= 8300 1
* 1 6938
+ 64 9648
* 9649 112
* 5 6940
+ 5972 9651
* 9652 127
= 9653 1
* 64 112
* 9648 112
+ 9655 9656
* 5972 127
* 9651 127
+ 9658 9659
= 9660 1
+ 8965 9656
+ 9011 9659
= 9663 9040
= 9659 1
* 6938 112
* 1 9666
* 6940 127
* 5 9668
= 9669 59
= 9668 1
* 5 5978
* 590 127
* 17 9673
= 9674 70
spec 6932 112 6933
refl 9672
law 9677
subst 9675 5978 8354 9676 9678
spec 6943 112 6944
subst 9671 9672 8973 9679 9680
refl 9667
law 9682
subst 9670 9666 8973 9681 9683
* 9651 1
* 5 6941
= 9685 9686
spec 85 6938 9511
spec 9687 112 9688
subst 9665 9667 8974 9684 9689
refl 9662
law 9691
subst 9664 9656 8974 9690 9692
+ 1 9659
= 9660 9694
* 5972 1
* 5 70
= 9696 9697
spec 85 5 9511
spec 9698 112 9699
refl 9657
law 9701
subst 9695 9655 8965 9700 9702
subst 9661 9662 9362 9693 9703
* 9652 1
+ 9696 9685
= 9705 9706
+ 5974 5
* 9708 1
+ 6037 59
= 9709 9710
all 9711
spec 80 64 2092
spec 9712 9648 9713
spec 9707 112 9714
subst 9654 9657 9362 9704 9715
= 8300 9555
= 8299 1
+ 5 6938
* 9719 1
+ 17 6940
* 9721 5
= 9722 1
+ 59 9508
* 6940 5
+ 69 9725
= 9726 1
+ 64 9508
+ 5972 9725
+ 5972 1
= 9729 9730
= 9725 1
* 5 5981
* 5 590
* 17 9734
= 9735 1
* 64 583
spec 9698 583 9699
* 69 590
= 9739 6918
* 1 17
= 70 9741
spec 66 5 2092
spec 9742 1 9743
refl 3928
law 9745
subst 9740 59 64 9744 9746
= 1 9739
spec 5997 1 5998
spec 84 583 9749
subst 9748 3928 9733 9750 9746
subst 9736 3928 9737 9747 9751
subst 9736 9737 9648 9738 9752
* 17 6015
= 9754 70
spec 6932 1 6933
refl 9509
law 9757
subst 9755 5955 5981 9756 9758
spec 6943 1 6944
subst 9732 9509 9733 9759 9760
subst 9732 9733 9648 9753 9761
refl 9728
law 9763
subst 9731 9508 9648 9762 9764
+ 1 9725
= 9726 9766
refl 9724
law 9768
subst 9767 59 64 9744 9769
subst 9727 9728 9649 9765 9770
* 9721 1
+ 70 6941
= 9772 9773
* 135 1
+ 324 59
= 9775 9776
all 9777
spec 80 5 2092
spec 9778 6938 9779
spec 9774 1 9780
subst 9723 9724 9649 9771 9781
= 8299 64
= 7220 1
* 7986 5
* 8057 17
= 9786 1
+ 233 6946
+ 8330 6948
= 9789 1
+ 5 6946
+ 17 6948
= 9792 25
refl 9791
law 9794
subst 9793 6946 6938 6951 9795
+ 1 6948
= 9789 9797
spec 56 5 2092
refl 9788
law 9800
subst 9798 233 5 9799 9801
subst 9790 9791 9719 9796 9802
spec 8532 5 8533
subst 9787 9788 9719 9803 9804
= 7220 9741
refl 1021
law 9807
subst 9806 844 7986 8094 9808
subst 9784 9785 9719 9805 9809
refl 8292
law 9811
subst 9783 1021 9719 9810 9812
subst 9718 9720 9649 9782 9813
subst 9717 8292 9649 9814 8959
subst 9647 9650 9362 9716 9815
refl 9644
law 9817
subst 9646 8293 9362 9816 9818
* 1 8300
= 8301 9820
refl 8294
law 9822
subst 9821 634 8103 8152 9823
subst 9361 9644 9363 9819 9824
subst 9361 9363 8996 9643 9825
refl 9358
law 9827
subst 9360 8294 8996 9826 9828
+ 1 8301
= 8302 9830
= 8298 1
+ 8976 8979
* 7986 9833
+ 5968 8999
* 8057 9835
= 9836 1
+ 9833 8986
+ 9835 1
+ 5968 9132
= 9839 9840
spec 9352 8979 9353
spec 9841 8986 9842
* 51 9833
* 583 9833
+ 9844 9845
* 51 9835
* 590 9835
+ 9847 9848
= 9849 1
+ 9833 9845
+ 9835 9848
= 9852 9839
= 9848 1
+ 8985 8982
spec 9274 8982 9275
* 583 8976
* 583 8979
+ 9857 9858
* 590 5968
* 590 8999
+ 9860 9861
= 9862 1
+ 8985 9858
+ 9006 9861
= 9865 9272
= 9861 1
* 583 8978
* 1 9868
* 590 8998
* 5 9870
= 9871 59
= 9870 1
* 583 8977
* 5 9874
* 590 8969
* 17 9876
= 9877 70
= 9876 1
* 583 435
* 127 9880
* 590 583
* 435 9882
= 9883 9514
spec 6932 435 6933
refl 9881
law 9886
subst 9884 9880 8969 9885 9887
* 8983 435
* 9004 1
* 435 5954
= 9890 9891
all 9526
spec 86 127 2092
spec 9893 583 9894
spec 9892 435 9895
* 9468 435
* 590 435
* 9898 583
= 9899 5981
spec 6932 127 6933
refl 9897
law 9902
subst 9900 9468 8983 9901 9903
= 1 9899
* 9898 1
* 590 9514
= 9906 9907
spec 6963 127 6964
spec 9908 435 9909
subst 9905 9897 9874 9910 9903
subst 9879 9897 9889 9904 9911
subst 9879 9889 9881 9896 9912
subst 9879 9881 8980 9888 9913
refl 9875
law 9915
subst 9878 9874 8980 9914 9916
* 6938 8977
spec 6943 8977 6944
* 6946 8977
* 6948 8969
* 1 8969
= 9921 9922
refl 9920
law 9924
subst 9923 6946 6938 6951 9925
= 1 9921
spec 6958 8977 6965
subst 9927 9920 9868 9928 9925
subst 9873 9920 9918 9926 9929
subst 9873 9918 9875 9919 9930
subst 9873 9875 8981 9917 9931
refl 9869
law 9933
subst 9872 9868 8981 9932 9934
* 5981 8978
* 9734 1
* 5 5954
= 9937 9938
spec 85 583 9511
spec 9939 8978 9940
* 5955 8978
* 6015 8998
* 1 8998
= 9943 9944
refl 9942
law 9946
subst 9945 5955 5981 9756 9947
= 1 9943
spec 6963 1 6964
spec 6018 8978 9950
subst 9949 9942 9858 9951 9947
subst 9867 9942 9936 9948 9952
subst 9867 9936 9869 9941 9953
subst 9867 9869 8982 9935 9954
refl 9864
law 9956
subst 9866 9858 8982 9955 9957
+ 1 9861
= 9862 9959
= 9860 1
* 583 8975
* 1 9962
* 590 5967
* 5 9964
= 9965 59
= 9964 1
* 5 9468
* 17 9898
= 9969 70
refl 9968
law 9971
subst 9970 9468 8983 9901 9972
* 6938 127
spec 6943 127 6944
* 6946 127
* 6948 435
= 9977 9506
refl 9976
law 9979
subst 9978 6946 6938 6951 9980
= 1 9977
spec 6958 127 6965
subst 9982 9976 9962 9983 9980
subst 9967 9976 9974 9981 9984
subst 9967 9974 9968 9975 9985
subst 9967 9968 8984 9973 9986
refl 9963
law 9988
subst 9966 9962 8984 9987 9989
* 5981 8975
spec 9939 8975 9940
* 5955 8975
* 6015 5967
* 1 5967
= 9994 9995
refl 9993
law 9997
subst 9996 5955 5981 9756 9998
= 1 9994
spec 6018 8975 9950
subst 10000 9993 9857 10001 9998
subst 9961 9993 9991 9999 10002
subst 9961 9991 9963 9992 10003
subst 9961 9963 8985 9990 10004
refl 9859
law 10006
subst 9960 9857 8985 10005 10007
subst 9863 9864 9855 9958 10008
* 590 9058
+ 9860 5954
= 10010 10011
* 761 8
* 761 1
+ 6959 10014
= 10013 10015
all 10016
spec 74 583 2092
spec 10017 8976 10018
spec 10012 8979 10019
subst 9854 9859 9855 10009 10020
subst 9854 9855 8986 9856 10021
refl 9851
law 10023
subst 9853 9845 8986 10022 10024
+ 1 9848
= 9849 10026
= 9847 1
* 51 8976
* 51 8979
+ 10029 10030
* 51 5968
* 51 8999
+ 10032 10033
= 10034 1
+ 8976 10030
+ 5968 10033
= 10037 9058
spec 56 8979 2092
refl 10036
law 10040
subst 10038 10030 8979 10039 10041
+ 1 10033
= 10034 10043
spec 56 8976 2092
refl 10031
law 10046
subst 10044 10029 8976 10045 10047
subst 10035 10036 9833 10042 10048
* 51 9058
+ 10032 55
= 10050 10051
spec 9632 8976 9633
spec 10052 8979 10053
subst 10028 10031 9833 10049 10054
refl 9846
law 10056
subst 10027 9844 9833 10055 10057
subst 9850 9851 9838 10025 10058
spec 8532 9833 8533
subst 9837 9846 9838 10059 10060
subst 9837 9838 8988 9843 10061
* 7986 8290
* 8057 8297
= 10064 8530
= 8297 1
* 1 5988
+ 64 10067
* 10068 127
+ 5972 6914
* 10070 435
= 10071 1
* 64 127
* 10067 127
+ 10073 10074
* 6914 435
+ 6036 10076
= 10077 1
+ 8976 10074
+ 5968 10076
= 10080 9058
= 10076 1
* 5988 127
* 1 10083
* 5990 435
* 5 10085
= 10086 59
= 10085 1
* 5 2971
* 17 9880
= 10090 70
spec 5982 127 5983
refl 10089
law 10093
subst 10091 2971 8977 10092 10094
spec 5993 127 5999
subst 10088 10089 8978 10095 10096
refl 10084
law 10098
subst 10087 10083 8978 10097 10099
* 6914 1
* 5 5991
= 10101 10102
spec 85 5988 9511
spec 10103 127 10104
subst 10082 10084 8979 10100 10105
refl 10079
law 10107
subst 10081 10074 8979 10106 10108
+ 1 10076
= 10077 10110
spec 9698 127 9699
refl 10075
law 10113
subst 10111 10073 8976 10112 10114
subst 10078 10079 9833 10109 10115
* 10070 1
+ 9696 10101
= 10117 10118
spec 9712 10067 9713
spec 10119 127 10120
subst 10072 10075 9833 10116 10121
= 8297 9506
= 8296 1
+ 1 9506
* 5 10125
* 17 9719
= 10127 1
* 5 9506
+ 59 10129
* 17 6938
+ 69 10131
= 10132 1
+ 64 10129
+ 5972 10131
= 10135 9730
= 10131 1
* 64 435
spec 9698 435 9699
= 5959 5981
refl 1586
law 10141
subst 10140 59 64 9744 10142
= 1 5959
spec 84 435 9749
subst 10144 1586 10129 10145 10142
subst 10137 1586 10138 10143 10146
subst 10137 10138 10067 10139 10147
refl 10134
law 10149
subst 10136 10129 10067 10148 10150
+ 1 10131
= 10132 10152
refl 10130
law 10154
subst 10153 59 64 9744 10155
subst 10133 10134 10068 10151 10156
* 112 8
+ 148 324
= 10158 10159
all 10160
spec 74 5 2092
spec 10161 1 10162
spec 72 9506 10163
subst 10128 10130 10068 10157 10164
= 8296 70
= 1021 1
* 8103 1
= 9785 1
+ 55 9514
= 9788 1
+ 1 9514
= 9791 8
refl 10172
law 10174
subst 10173 9514 9506 9519 10175
+ 1 6946
= 9788 10177
spec 56 1 2092
refl 10170
law 10180
subst 10178 55 1 10179 10181
subst 10171 10172 10125 10176 10182
spec 8498 1 8499
subst 10169 10170 10125 10183 10184
= 1021 64
refl 7217
law 10187
subst 10186 634 8103 8152 10188
subst 10167 10168 10125 10185 10189
refl 8289
law 10191
subst 10166 7217 10125 10190 10192
subst 10124 10126 10068 10165 10193
subst 10123 8289 10068 10194 8706
subst 10066 10069 9833 10122 10195
refl 10063
law 10197
subst 10065 8290 9833 10196 10198
* 1 8297
= 8298 10200
refl 8291
law 10202
subst 10201 844 7986 8094 10203
subst 9832 10063 9834 10199 10204
subst 9832 9834 8988 10062 10205
refl 8295
law 10207
subst 9831 8291 8988 10206 10208
subst 8303 9358 8997 9829 10209
subst 8303 8997 8992 9357 10210
subst 8993 8295 8992 10211 10208
* 5 8969
* 1 10213
+ 10214 9648
+ 10067 10215
+ 64 10216
+ 112 127
* 10217 10218
* 17 9000
* 5 10220
+ 10221 9651
+ 6914 10222
+ 5972 10223
+ 127 435
* 10224 10225
= 10226 1
+ 8965 8976
+ 10228 9027
+ 9011 5968
+ 10230 9032
= 10231 1
+ 10230 1
= 10233 9092
spec 9416 8976 9417
spec 10234 9027 10235
subst 10232 9037 8992 9090 10236
* 64 10218
* 10216 10218
+ 10238 10239
* 5972 10225
* 10223 10225
+ 10241 10242
= 10243 1
+ 10228 10239
+ 10230 10242
= 10246 10233
= 10242 1
+ 8968 8979
+ 10249 9104
+ 9013 8999
+ 10251 9109
= 10252 1
+ 10251 1
= 10254 9158
* 112 9004
* 17 10256
+ 10257 5
+ 10258 1
+ 10257 8
= 10259 10260
all 10261
spec 23 8968 2092
spec 10262 8979 10263
spec 10255 9104 10264
subst 10253 9121 9027 9156 10265
* 10067 10218
* 10215 10218
+ 10267 10268
* 6914 10225
* 10222 10225
+ 10270 10271
= 10272 1
+ 10249 10268
+ 10251 10271
= 10275 10254
= 10271 1
+ 8972 8982
+ 10278 9178
+ 9016 9003
+ 10280 9183
= 10281 1
+ 10280 1
= 10283 9226
* 435 9210
* 112 10285
* 17 10286
+ 10287 5
+ 10288 1
+ 10287 8
= 10289 10290
all 10291
spec 23 8972 2092
spec 10292 8982 10293
spec 10284 9178 10294
subst 10282 9202 9104 9224 10295
* 10214 10218
* 9648 10218
+ 10297 10298
* 10221 10225
* 9651 10225
+ 10300 10301
= 10302 1
+ 10278 10298
+ 10280 10301
= 10305 10283
= 10301 1
* 9648 127
+ 9656 10308
* 9651 435
+ 9659 10310
= 10311 1
+ 8974 10308
+ 9019 10310
= 10314 9056
= 10310 1
* 1 9974
* 6940 435
* 5 10318
= 10319 59
= 10318 1
subst 10321 9968 8984 9973 9975
refl 10317
law 10323
subst 10320 9974 8984 10322 10324
spec 9687 127 9688
subst 10316 10317 8985 10325 10326
refl 10313
law 10328
subst 10315 10308 8985 10327 10329
+ 1 10310
= 10311 10331
refl 10309
law 10333
subst 10332 9656 8974 9690 10334
subst 10312 10313 9178 10330 10335
* 9651 128
+ 9659 9685
= 10337 10338
* 112 761
* 17 10340
* 10341 8
* 10341 5
* 10341 1
+ 10343 10344
= 10342 10345
all 10346
spec 74 9648 2092
spec 10347 112 10348
spec 10339 127 10349
subst 10307 10309 9178 10336 10350
refl 10304
law 10352
subst 10306 10298 9178 10351 10353
+ 1 10301
= 10302 10355
= 10300 1
* 10214 112
* 10214 127
+ 10358 10359
* 10221 127
* 10221 435
+ 10361 10362
= 10363 1
+ 8972 10359
+ 9016 10362
= 10366 9054
= 10362 1
* 10213 127
* 1 10369
* 10220 435
* 5 10371
= 10372 59
= 10371 1
* 8969 127
* 5 10375
* 9000 435
* 17 10377
= 10378 70
= 10377 1
* 435 8983
* 583 9004
= 10382 1
* 8977 583
* 8969 1
* 435 5955
= 10385 10386
spec 9893 435 9894
spec 10387 583 10388
* 2971 583
* 9880 590
= 10391 6918
refl 10390
law 10393
subst 10392 2971 8977 10092 10394
= 1 10391
* 9880 1
* 583 9514
= 10397 10398
spec 6019 127 6020
spec 10399 583 10400
subst 10396 10390 10381 10401 10394
subst 10383 10390 10384 10395 10402
subst 10383 10384 8980 10389 10403
* 435 9468
* 583 9898
= 10406 5955
refl 10405
law 10408
subst 10407 9468 8983 9901 10409
* 9000 1
* 583 5954
= 10411 10412
spec 6019 583 6020
spec 10413 127 10414
subst 10380 10405 10381 10410 10415
subst 10380 10381 8980 10404 10416
refl 10376
law 10418
subst 10379 10375 8980 10417 10419
* 10220 1
* 17 10411
= 10421 10422
spec 5997 8969 5998
spec 10423 127 10424
subst 10374 10376 8981 10420 10425
refl 10370
law 10427
subst 10373 10369 8981 10426 10428
* 10221 1
* 5 10421
= 10430 10431
spec 85 10213 9511
spec 10432 127 10433
subst 10368 10370 8982 10429 10434
refl 10365
law 10436
subst 10367 10359 8982 10435 10437
+ 1 10362
= 10363 10439
= 10361 1
* 10213 112
* 1 10442
* 10220 127
* 5 10444
= 10445 59
= 10444 1
* 8969 112
* 5 10448
* 9000 127
* 17 10450
= 10451 70
= 10450 1
* 435 5978
* 583 9673
= 10455 5955
refl 10454
law 10457
subst 10456 5978 8354 9676 10458
spec 10413 112 10414
subst 10453 10454 9449 10459 10460
subst 10453 9449 8970 9484 10461
refl 10449
law 10463
subst 10452 10448 8970 10462 10464
spec 10423 112 10424
subst 10447 10449 8971 10465 10466
refl 10443
law 10468
subst 10446 10442 8971 10467 10469
spec 10432 112 10433
subst 10441 10443 8972 10470 10471
refl 10360
law 10473
subst 10440 10358 8972 10472 10474
subst 10364 10365 10278 10438 10475
* 10221 128
+ 10361 10430
= 10477 10478
* 112 9210
* 17 10480
* 10481 8
* 10481 5
* 10481 1
+ 10483 10484
= 10482 10485
all 10486
spec 74 10214 2092
spec 10487 112 10488
spec 10479 127 10489
subst 10357 10360 10278 10476 10490
refl 10299
law 10492
subst 10356 10297 10278 10491 10493
subst 10303 10304 10279 10354 10494
* 10222 1
+ 10430 9685
= 10496 10497
+ 10481 5
* 10499 1
+ 10484 59
= 10500 10501
all 10502
spec 80 10214 2092
spec 10503 9648 10504
spec 10498 10218 10505
subst 10277 10299 10279 10495 10506
subst 10277 10279 9104 10296 10507
refl 10274
law 10509
subst 10276 10268 9104 10508 10510
+ 1 10271
= 10272 10512
= 10270 1
* 10067 112
+ 10515 10074
* 6914 127
+ 10517 10076
= 10518 1
+ 8968 10074
+ 9013 10076
= 10521 9047
refl 10520
law 10523
subst 10522 10074 8979 10106 10524
= 10518 10110
= 10517 1
* 1 9551
* 5990 127
* 5 10529
= 10530 59
= 10529 1
subst 10532 9545 8967 9550 9552
refl 10528
law 10534
subst 10531 9551 8967 10533 10535
spec 10103 112 10104
subst 10527 10528 8968 10536 10537
refl 10516
law 10539
subst 10526 10515 8968 10538 10540
subst 10519 10520 10249 10525 10541
* 6914 128
+ 10517 10101
= 10543 10544
* 17 8423
* 10546 8
* 10546 5
* 10546 1
+ 10548 10549
= 10547 10550
all 10551
spec 74 10067 2092
spec 10552 112 10553
spec 10545 127 10554
subst 10514 10516 10249 10542 10555
refl 10269
law 10557
subst 10513 10267 10249 10556 10558
subst 10273 10274 10250 10511 10559
* 10223 1
+ 10101 10496
= 10561 10562
+ 10546 5
* 10564 1
+ 10549 59
= 10565 10566
all 10567
spec 80 10067 2092
spec 10568 10215 10569
spec 10563 10218 10570
subst 10248 10269 10250 10560 10571
subst 10248 10250 9027 10266 10572
refl 10245
law 10574
subst 10247 10239 9027 10573 10575
+ 1 10242
= 10243 10577
= 10241 1
+ 9655 10073
+ 9658 6036
= 10581 1
+ 8965 10073
+ 9011 6036
= 10584 9040
refl 10583
law 10586
subst 10585 10073 8976 10112 10587
+ 1 6036
= 10581 10589
refl 10580
law 10591
subst 10590 9655 8965 9700 10592
subst 10582 10583 10228 10588 10593
* 5972 128
+ 9658 9696
= 10595 10596
* 5974 8
* 5974 5
+ 10599 6037
= 10598 10600
all 10601
spec 74 64 2092
spec 10602 112 10603
spec 10597 127 10604
subst 10579 10580 10228 10594 10605
refl 10240
law 10607
subst 10578 10238 10228 10606 10608
subst 10244 10245 10229 10576 10609
* 10224 1
+ 9696 10561
= 10611 10612
spec 9712 10216 9713
spec 10613 10218 10614
subst 10227 10240 10229 10610 10615
subst 10227 10229 8992 10237 10616
* 10217 940
* 10224 1733
= 10619 10611
+ 1 435
= 2648 10621
spec 15 127 2092
spec 10622 112 10623
refl 10618
law 10625
subst 10620 940 10218 10624 10626
* 1 1733
= 8287 10628
= 8286 1
* 9719 10125
* 9721 9719
= 10632 1
+ 10068 10215
+ 10070 1
+ 6914 1
+ 5972 10636
= 10635 10637
+ 9708 1
+ 5974 8
= 10639 10640
all 10641
spec 23 64 2092
spec 10642 10067 10643
spec 10638 10215 10644
* 6938 10125
+ 10126 10646
* 6940 9719
+ 10127 10648
= 10649 1
+ 10068 10646
+ 10070 10648
= 10652 10635
= 10648 1
+ 9648 10214
+ 9651 1
+ 1 9651
= 10656 10657
spec 15 9648 2092
spec 10658 10214 10659
* 6938 9506
+ 9508 10661
* 6940 6938
+ 9725 10663
= 10664 1
+ 9648 10661
+ 9651 10663
= 10667 10656
= 10663 1
* 5 9922
* 5 9000
* 17 10671
= 10672 1
* 64 8969
spec 9698 8969 9699
* 59 8969
* 69 9000
* 1 9000
= 10677 10678
refl 10676
law 10680
subst 10679 59 64 9744 10681
= 1 10677
spec 84 8969 9749
subst 10683 10676 10670 10684 10681
subst 10673 10676 10674 10682 10685
subst 10673 10674 10214 10675 10686
* 583 9506
* 5 10688
* 590 6938
* 17 10690
= 10691 70
= 10690 1
* 1 9880
* 5 9882
= 10695 59
refl 10694
law 10697
subst 10696 9880 8969 9885 10698
* 5981 435
spec 9939 435 9940
* 5955 435
* 6015 583
= 10703 5981
refl 10702
law 10705
subst 10704 5955 5981 9756 10706
= 1 10703
spec 6018 435 9950
subst 10708 10702 10688 10709 10706
subst 10693 10702 10700 10707 10710
subst 10693 10700 10694 10701 10711
subst 10693 10694 9922 10699 10712
refl 10689
law 10714
subst 10692 10688 9922 10713 10715
spec 6943 9506 6944
subst 10669 10689 10670 10716 10717
subst 10669 10670 10214 10687 10718
refl 10666
law 10720
subst 10668 10661 10214 10719 10721
+ 1 10663
= 10664 10723
refl 10662
law 10725
subst 10724 9508 9648 9762 10726
subst 10665 10666 10655 10722 10727
* 6940 8
+ 9725 6941
= 10729 10730
* 10340 8
* 10340 5
* 10340 1
+ 10733 10734
= 10732 10735
all 10736
spec 74 6938 2092
spec 10737 1 10738
spec 10731 9506 10739
subst 10654 10662 10655 10728 10740
subst 10654 10655 10215 10660 10741
refl 10651
law 10743
subst 10653 10646 10215 10742 10744
+ 1 10648
= 10649 10746
refl 10647
law 10748
subst 10747 10126 10068 10165 10749
subst 10650 10651 10634 10745 10750
spec 9774 10125 9780
subst 10633 10647 10634 10751 10752
subst 10633 10634 10217 10645 10753
* 9719 7217
* 9721 1021
= 10756 9772
refl 10755
law 10758
subst 10757 7217 10125 10190 10759
* 1 1021
= 8286 10761
refl 7218
law 10763
subst 10762 1021 9719 9810 10764
subst 10630 10755 10631 10760 10765
subst 10630 10631 10217 10754 10766
refl 7219
law 10768
subst 10629 7218 10217 10767 10769
subst 8288 10618 10219 10627 10770
subst 8288 10219 8992 10617 10771
subst 8288 8992 8295 10212 10772
subst 8288 8295 7220 8963 10773
mp 7221 8285 10774
mp 7216 2092 10775
intro 10776
gen 10777
mp 5849 5850 10778
intro 10779
dne 10780
mp 7184 2092 10781
intro 10782
gen 10783
mp 5849 5850 10784
intro 10785
dne 10786
mp 7150 2092 10787
intro 10788
gen 10789
mp 5849 5850 10790
intro 10791
dne 10792
intro 10793
intro 10794
intro 10795
gen 10796
gen 10797
gen 10798
gen 10799
gen 10800
mp 1771 7125 10801
intro 10802
mp 1259 2092 2092
intro 10804
intro 10805
mp 1261 2092 10806
intro 10807
dne 10808
spec 1154 112 2092
mp 1082 10810 2092
intro 10811
mp 1156 10809 10812
= 5964 112
= 5965 127
* 3034 590
= 10816 435
* 2971 761
= 10818 583
* 9880 794
= 10820 1
= 1 590
= 2998 1170
imp 10823 89
all 10824
imp 10825 89
+ 1175 794
= 17 10827
imp 10828 89
all 10829
imp 10830 89
imp 10831 89
imp 10826 10832
imp 10833 89
imp 10834 89
imp 1166 10835
imp 10836 89
imp 10837 89
imp 247 10838
imp 10839 89
imp 10840 89
all 10841
imp 10842 89
imp 10843 89
all 10844
imp 10845 89
= 6091 2391
imp 10847 89
all 10848
imp 10849 89
+ 2396 942
= 17 10851
imp 10852 89
all 10853
imp 10854 89
imp 10855 89
imp 10850 10856
imp 10857 89
imp 10858 89
imp 2389 10859
imp 10860 89
imp 10861 89
imp 247 10862
imp 10863 89
imp 10864 89
all 10865
imp 10866 89
imp 10867 89
all 10868
imp 10869 89
= 736 2391
imp 10871 89
all 10872
imp 10873 89
+ 2396 112
= 17 10875
imp 10876 89
all 10877
imp 10878 89
imp 10879 89
imp 10874 10880
imp 10881 89
imp 10882 89
imp 2389 10883
imp 10884 89
imp 10885 89
imp 247 10886
imp 10887 89
imp 10888 89
all 10889
imp 10890 89
imp 10891 89
all 10892
imp 10893 89
= 590 1
imp 10894 10895
imp 10870 10896
= 736 2565
imp 10898 89
all 10899
imp 10900 89
+ 2570 112
= 17 10902
imp 10903 89
all 10904
imp 10905 89
imp 10906 89
imp 10901 10907
imp 10908 89
imp 10909 89
imp 2563 10910
imp 10911 89
imp 10912 89
imp 247 10913
imp 10914 89
imp 10915 89
all 10916
imp 10917 89
imp 10918 89
all 10919
imp 10920 89
imp 10921 104
imp 2590 10922
all 10923
spec 1489 942 2092
spec 10924 583 10925
spec 10897 17 10926
mp 10846 10927 2092
mp 1195 10928 2092
refl 583
law 10930
subst 10822 583 17 10929 10931
* 9506 794
= 10933 112
= 1 583
= 3058 1207
imp 10936 89
all 10937
imp 10938 89
+ 1212 761
= 17 10940
imp 10941 89
all 10942
imp 10943 89
imp 10944 89
imp 10939 10945
imp 10946 89
imp 10947 89
imp 1203 10948
imp 10949 89
imp 10950 89
imp 247 10951
imp 10952 89
imp 10953 89
all 10954
imp 10955 89
imp 10956 89
all 10957
imp 10958 89
= 736 1170
imp 10960 89
all 10961
imp 10962 89
+ 1175 112
= 17 10964
imp 10965 89
all 10966
imp 10967 89
imp 10968 89
imp 10963 10969
imp 10970 89
imp 10971 89
imp 1166 10972
imp 10973 89
imp 10974 89
imp 247 10975
imp 10976 89
imp 10977 89
all 10978
imp 10979 89
imp 10980 89
all 10981
imp 10982 89
= 583 1
imp 10983 10984
imp 10846 10985
imp 10894 104
imp 2416 10987
all 10988
spec 1489 794 2092
spec 10989 435 10990
spec 10986 5 10991
mp 10959 10992 2092
mp 1232 10993 2092
refl 435
law 10995
subst 10935 435 5 10994 10996
* 70 794
= 10998 112
= 1 435
= 1145 1560
imp 11001 89
all 11002
imp 11003 89
+ 1565 590
= 17 11005
imp 11006 89
all 11007
imp 11008 89
imp 11009 89
imp 11004 11010
imp 11011 89
imp 11012 89
imp 1557 11013
imp 11014 89
imp 11015 89
imp 247 11016
imp 11017 89
imp 11018 89
all 11019
imp 11020 89
imp 11021 89
all 11022
imp 11023 89
= 3058 1525
imp 11025 89
all 11026
imp 11027 89
+ 1530 761
= 17 11029
imp 11030 89
all 11031
imp 11032 89
imp 11033 89
imp 11028 11034
imp 11035 89
imp 11036 89
imp 1522 11037
imp 11038 89
imp 11039 89
imp 247 11040
imp 11041 89
imp 11042 89
all 11043
imp 11044 89
imp 11045 89
all 11046
imp 11047 89
= 435 1
imp 8189 11049
imp 11048 11050
= 736 1207
imp 11052 89
all 11053
imp 11054 89
+ 1212 112
= 17 11056
imp 11057 89
all 11058
imp 11059 89
imp 11060 89
imp 11055 11061
imp 11062 89
imp 11063 89
imp 1203 11064
imp 11065 89
imp 11066 89
imp 247 11067
imp 11068 89
imp 11069 89
all 11070
imp 11071 89
imp 11072 89
all 11073
imp 11074 89
imp 11075 104
imp 1232 11076
all 11077
spec 1489 590 2092
spec 11078 127 11079
spec 11051 1 11080
mp 11024 11081 2092
imp 582 286
all 11083
all 11084
* 369 5
s 11086
= 633 11087
imp 11088 89
all 11089
imp 11090 89
* 1 11087
+ 11092 127
= 17 11093
imp 11094 89
all 11095
imp 11096 89
imp 11097 89
imp 11091 11098
imp 11099 89
imp 11100 89
imp 11085 11101
imp 11102 89
imp 11103 89
imp 247 11104
imp 11105 89
imp 11106 89
all 11107
imp 11108 89
imp 11109 89
all 11110
imp 11111 89
+ 794 590
= 1157 11113
+ 1 127
+ 1 761
= 11115 11116
= 127 761
imp 11117 11118
= 10621 13
= 435 5
imp 11120 11121
all 11122
spec 46 112 2092
spec 11123 590 11124
spec 11119 794 11125
+ 942 127
= 11127 1
+ 942 761
= 1 11129
refl 11113
law 11131
subst 11130 11113 942 2092 11132
subst 11128 942 11113 11133 2092
mp 11114 11126 11134
subst 11112 112 590 11135 2092
mp 5897 11082 11136
refl 127
law 11138
subst 11000 127 1 11137 11139
subst 10999 1 127 11140 2092
subst 10934 5 435 10997 11141
subst 10821 17 583 10932 11142
intro 11143
mp 1234 2092 2092
intro 11145
intro 11146
mp 1236 2092 11147
intro 11148
dne 11149
mp 1234 11144 11150
intro 11151
mp 1047 2092 2092
intro 11153
intro 11154
mp 1236 2092 11155
intro 11156
dne 11157
mp 1047 11152 11158
intro 11159
mp 1237 2092 2092
intro 11161
intro 11162
mp 1239 2092 11163
intro 11164
dne 11165
mp 1237 11160 11166
intro 11167
mp 1232 2092 2092
intro 11169
intro 11170
mp 1239 2092 11171
intro 11172
dne 11173
mp 1232 11168 11174
intro 11175
mp 1240 2092 2092
intro 11177
intro 11178
mp 1242 2092 11179
intro 11180
dne 11181
mp 1240 11176 11182
intro 11183
mp 1195 2092 2092
intro 11185
intro 11186
mp 1242 2092 11187
intro 11188
dne 11189
mp 1195 11184 11190
intro 11191
mp 1243 2092 2092
intro 11193
intro 11194
mp 1245 2092 11195
intro 11196
dne 11197
mp 1243 11192 11198
intro 11199
mp 1158 2092 2092
intro 11201
intro 11202
mp 1245 2092 11203
intro 11204
dne 11205
mp 1158 11200 11206
intro 11207
mp 1246 11208 2092
mp 10819 2092 11209
intro 11210
gen 11211
mp 1248 2092 11212
intro 11213
dne 11214
mp 10817 2092 11215
intro 11216
gen 11217
mp 1251 2092 11218
intro 11219
dne 11220
mp 10815 2092 11221
intro 11222
gen 11223
mp 1254 2092 11224
intro 11225
dne 11226
mp 10814 2092 11227
intro 11228
gen 11229
mp 1257 10813 11230
intro 11231
dne 11232
intro 11233
intro 11234
intro 11235
intro 11236
intro 11237
gen 11238
gen 11239
gen 11240
gen 11241
gen 11242
gen 11243
gen 11244
mp 1502 10803 11245
intro 11246
= 633 2279
imp 11248 89
all 11249
imp 11250 89
+ 2284 127
= 17 11252
imp 11253 89
all 11254
imp 11255 89
imp 11256 89
imp 11251 11257
imp 11258 89
imp 11259 89
imp 2277 11260
imp 11261 89
imp 11262 89
imp 247 11263
imp 11264 89
imp 11265 89
all 11266
imp 11267 89
imp 11268 89
all 11269
imp 11270 89
imp 2304 104
imp 11271 11272
all 11273
all 11274
imp 1489 11275
all 11276
imp 1389 104
imp 1330 11278
all 11279
all 11280
ind 1489
spec 1391 5 2092
mp 1330 11283 2092
subst 5173 51 1 7054 11284
intro 11285
intro 11286
gen 11287
gen 11288
mp 11281 11282 11289
= 17 374
imp 11291 89
imp 1047 11292
imp 11293 89
imp 11294 89
all 11295
= 169 951
imp 11297 89
all 11298
imp 11299 89
imp 11300 286
all 11301
all 11302
* 2641 5
s 11304
= 736 11305
imp 11306 89
all 11307
imp 11308 89
* 1 11305
+ 11310 112
= 17 11311
imp 11312 89
all 11313
imp 11314 89
imp 11315 89
imp 11309 11316
imp 11317 89
imp 11318 89
imp 11303 11319
imp 11320 89
imp 11321 89
imp 247 11322
imp 11323 89
imp 11324 89
all 11325
imp 11326 89
imp 11327 89
all 11328
imp 11329 89
= 5 642
imp 11331 89
imp 5926 11332
imp 11333 89
imp 11334 89
all 11335
imp 11336 89
imp 11330 11337
spec 1460 17 2092
spec 11338 5 11339
mp 11271 11340 2092
= 17 642
imp 11342 89
imp 5926 11343
imp 11344 89
imp 11345 89
all 11346
= 633 11305
imp 11348 89
all 11349
imp 11350 89
+ 11310 127
= 17 11352
imp 11353 89
all 11354
imp 11355 89
imp 11356 89
imp 11351 11357
imp 11358 89
imp 11359 89
imp 11303 11360
imp 11361 89
imp 11362 89
imp 247 11363
imp 11364 89
imp 11365 89
all 11366
imp 11367 89
imp 11368 89
all 11369
imp 11370 89
= 736 3308
imp 11372 89
all 11373
imp 11374 89
+ 3313 112
= 17 11376
imp 11377 89
all 11378
imp 11379 89
imp 11380 89
imp 11375 11381
imp 11382 89
imp 11383 89
imp 3306 11384
imp 11385 89
imp 11386 89
imp 247 11387
imp 11388 89
imp 11389 89
all 11390
imp 11391 89
imp 11392 89
all 11393
imp 11394 89
= 5 7217
imp 11396 89
imp 5847 11397
imp 11398 89
imp 11399 89
all 11400
imp 11401 89
imp 11395 11402
spec 1460 112 2092
spec 11403 5 11404
mp 11371 11405 2092
= 8305 1
mp 11342 2092 2092
intro 11408
intro 11409
mp 11344 2092 11410
intro 11411
dne 11412
subst 4444 17 642 11413 4446
= 8305 7217
imp 5847 5173
imp 978 11416
imp 6315 104
imp 1867 11418
all 11419
spec 11420 5 2092
spec 11417 1 11421
= 112 639
imp 11423 89
imp 1013 11424
mp 1013 2092 2092
intro 11426
intro 11427
mp 11425 2092 11428
intro 11429
dne 11430
mp 1013 11422 11431
mp 5926 2092 2092
intro 11433
intro 11434
mp 11344 2092 11435
intro 11436
dne 11437
mp 5926 11432 11438
refl 639
law 11440
subst 11415 5 1 11439 11441
subst 11407 642 17 11414 11442
mp 11423 2092 2092
intro 11444
intro 11445
mp 11425 2092 11446
intro 11447
dne 11448
subst 5963 639 17 11443 11449
mp 4416 2092 11450
intro 11451
gen 11452
mp 11347 11406 11453
intro 11454
dne 11455
mp 37 2092 11456
intro 11457
gen 11458
mp 11296 11341 11459
intro 11460
dne 11461
intro 11462
intro 11463
gen 11464
gen 11465
intro 11466
gen 11467
mp 11277 11290 11468
mp 1490 11247 11469
intro 11470
imp 11296 89
= 112 642
imp 11473 89
imp 5926 11474
imp 11475 89
imp 11476 89
all 11477
imp 11478 89
s 8305
= 7 11480
imp 11481 89
all 11482
imp 11483 89
* 1 11480
+ 11485 5
= 112 11486
imp 11487 89
all 11488
imp 11489 89
imp 11490 89
imp 11484 11491
imp 11492 89
imp 11493 89
all 11494
= 435 259
imp 11496 89
all 11497
imp 11498 89
imp 11499 89
imp 257 11500
imp 11501 89
imp 11502 89
all 11503
imp 11504 89
all 11505
spec 406 5 2092
spec 11506 1 11507
spec 404 112 11508
= 127 7217
imp 11510 89
imp 5847 11511
imp 11512 89
imp 11513 89
all 11514
imp 11515 89
spec 11514 1 2092
= 127 240
imp 11518 89
all 11519
imp 11520 89
imp 11521 89
imp 238 11522
imp 11523 89
= 583 259
imp 11525 89
all 11526
imp 11527 89
imp 11528 89
imp 257 11529
imp 11530 89
= 583 278
imp 11532 89
all 11533
imp 11534 89
imp 11535 89
imp 276 11536
imp 11537 89
imp 11531 11538
imp 1017 11539
all 11540
all 11541
= 169 1022
imp 11543 89
all 11544
imp 11545 89
+ 1027 17
= 127 11547
imp 11548 89
all 11549
imp 11550 89
imp 11551 89
imp 11546 11552
imp 11553 89
imp 11554 89
imp 11542 11555
imp 11556 89
imp 11557 89
imp 11524 11558
imp 11559 89
imp 11560 89
all 11561
imp 11562 89
spec 5924 17 2092
s 8330
= 232 11565
imp 11566 89
all 11567
imp 11568 89
* 1 11565
+ 11570 51
= 112 11571
imp 11572 89
all 11573
imp 11574 89
imp 11575 89
imp 11569 11576
imp 11577 89
* 270 127
s 11579
= 269 11580
imp 11581 89
all 11582
imp 11583 89
* 1 11580
+ 11585 267
= 435 11586
imp 11587 89
all 11588
imp 11589 89
imp 11590 89
imp 11584 11591
imp 11592 89
imp 818 11593
imp 1420 11594
all 11595
all 11596
imp 11597 11494
imp 11598 89
imp 11599 89
imp 11578 11600
imp 11601 89
spec 11561 5 2092
mp 11578 2092 2092
= 7 455
imp 11605 89
all 11606
imp 11607 89
* 1 455
+ 11609 5
= 583 11610
imp 11611 89
all 11612
imp 11613 89
imp 11614 89
imp 11608 11615
imp 11616 89
+ 11087 1
* 3399 435
s 11619
= 11618 11620
imp 11621 89
all 11622
imp 11623 89
* 1 11620
+ 11625 11086
= 583 11626
imp 11627 89
all 11628
imp 11629 89
imp 11630 89
imp 11624 11631
imp 11632 89
imp 11617 11633
imp 4256 11634
* 270 583
s 11636
= 269 11637
imp 11638 89
all 11639
imp 11640 89
* 1 11637
+ 11642 267
= 590 11643
imp 11644 89
all 11645
imp 11646 89
imp 11647 89
imp 11641 11648
imp 11649 89
imp 599 11650
imp 3303 11651
all 11652
spec 11653 5 2092
spec 11635 1 11654
= 2150 986
imp 11656 89
all 11657
imp 11658 89
= 2338 5
imp 11660 89
all 11661
imp 11662 89
= 736 5
imp 11664 89
all 11665
imp 11666 89
imp 11663 11667
imp 4225 11668
imp 108 4425
imp 3620 11670
all 11671
spec 125 6 2092
spec 11672 583 11673
spec 11669 844 11674
mp 1420 11675 2092
spec 102 583 2092
mp 11659 11676 11677
mp 2274 11655 11678
mp 818 11679 2092
intro 11680
intro 11681
gen 11682
gen 11683
mp 11597 2092 11684
mp 11493 11685 2092
intro 11686
mp 11599 11604 11687
intro 11688
mp 11602 11603 11689
intro 11690
mp 11563 11564 11691
intro 11692
mp 5926 2092 11693
+ 1425 1
* 1690 17
s 11696
= 11695 11697
imp 11698 89
all 11699
imp 11700 89
* 1 11697
+ 11702 1424
= 112 11703
imp 11704 89
all 11705
imp 11706 89
imp 11707 89
imp 11701 11708
imp 11709 89
= 633 11697
imp 11711 89
all 11712
imp 11713 89
+ 11702 127
= 112 11715
imp 11716 89
all 11717
imp 11718 89
imp 11719 89
imp 11714 11720
imp 11721 89
* 2641 112
s 11723
= 950 11724
imp 11725 89
all 11726
imp 11727 89
* 1 11724
+ 11729 435
= 127 11730
imp 11731 89
all 11732
imp 11733 89
imp 11734 89
imp 11728 11735
imp 11736 89
= 7 11724
imp 11738 89
all 11739
imp 11740 89
+ 11729 5
= 127 11742
imp 11743 89
all 11744
imp 11745 89
imp 11746 89
imp 11741 11747
imp 11748 89
imp 11749 5963
imp 11737 11750
* 2740 127
s 11752
= 169 11753
imp 11754 89
all 11755
imp 11756 89
* 1 11753
+ 11758 17
= 435 11759
imp 11760 89
all 11761
imp 11762 89
imp 11763 89
imp 11757 11764
imp 11765 89
= 7 11753
imp 11767 89
all 11768
imp 11769 89
+ 11758 5
= 435 11771
imp 11772 89
all 11773
imp 11774 89
imp 11775 89
imp 11770 11776
imp 11777 89
imp 11778 104
imp 11766 11779
all 11780
= 169 455
imp 11782 89
all 11783
imp 11784 89
+ 11609 17
= 583 11786
imp 11787 89
all 11788
imp 11789 89
imp 11790 89
imp 11785 11791
imp 11792 89
imp 11617 104
imp 11793 11794
all 11795
all 11796
= 590 533
imp 11798 89
all 11799
imp 11800 89
imp 11801 89
imp 531 11802
imp 11803 89
= 590 688
imp 11805 89
all 11806
imp 11807 89
imp 11808 89
imp 687 11809
imp 11810 89
imp 11811 104
imp 11804 11812
all 11813
all 11814
all 11815
spec 701 17 2092
spec 11816 5 11817
spec 11797 632 11818
spec 11781 112 11819
spec 11751 642 11820
mp 11722 11821 2092
= 950 634
imp 11823 89
all 11824
imp 11825 89
= 2094 844
imp 11827 89
all 11828
imp 11829 89
s 8308
= 7 11831
imp 11832 89
all 11833
imp 11834 89
* 1 11831
+ 11836 5
= 127 11837
imp 11838 89
all 11839
imp 11840 89
imp 11841 89
imp 11835 11842
imp 11843 89
+ 1022 1
= 11845 11724
imp 11846 89
all 11847
imp 11848 89
+ 11729 1021
= 127 11850
imp 11851 89
all 11852
imp 11853 89
imp 11854 89
imp 11849 11855
imp 11856 89
imp 11844 11857
imp 11830 11858
imp 2274 11594
all 11860
spec 11861 127 2092
spec 11859 1 11862
spec 92 632 2092
mp 11826 11863 11864
mp 11493 11865 2092
mp 11710 11822 11866
mp 11473 11694 11867
intro 11868
mp 11476 11517 11869
intro 11870
mp 11516 2092 11871
intro 11872
gen 11873
mp 11495 11509 11874
intro 11875
dne 11876
intro 11877
mp 1404 2092 2092
intro 11879
intro 11880
mp 1406 2092 11881
intro 11882
dne 11883
mp 1404 11878 11884
intro 11885
mp 851 2092 2092
intro 11887
intro 11888
mp 1406 2092 11889
intro 11890
dne 11891
mp 851 11886 11892
intro 11893
mp 1407 2092 2092
intro 11895
intro 11896
mp 1409 2092 11897
intro 11898
dne 11899
mp 1407 11894 11900
intro 11901
mp 247 2092 2092
intro 11903
intro 11904
mp 1409 2092 11905
intro 11906
dne 11907
mp 247 11902 11908
intro 11909
mp 1410 11910 2092
mp 11479 2092 11911
intro 11912
gen 11913
mp 1412 2092 11914
intro 11915
dne 11916
mp 11472 2092 11917
intro 11918
gen 11919
mp 1415 2092 11920
intro 11921
dne 11922
intro 11923
gen 11924
gen 11925
mp 1461 11471 11926
intro 11927
= 5 51
= 17 51
= 633 11565
imp 11931 89
all 11932
imp 11933 89
+ 11570 127
= 112 11935
imp 11936 89
all 11937
imp 11938 89
imp 11939 89
imp 11934 11940
imp 11941 89
= 7 11565
imp 11943 89
all 11944
imp 11945 89
+ 11570 5
= 112 11947
imp 11948 89
all 11949
imp 11950 89
imp 11951 89
imp 11946 11952
imp 11953 89
imp 11954 4420
imp 11942 11955
s 8333
= 169 11957
imp 11958 89
all 11959
imp 11960 89
* 1 11957
+ 11962 17
= 127 11963
imp 11964 89
all 11965
imp 11966 89
imp 11967 89
imp 11961 11968
imp 11969 89
= 7 11957
imp 11971 89
all 11972
imp 11973 89
+ 11962 5
= 127 11975
imp 11976 89
all 11977
imp 11978 89
imp 11979 89
imp 11974 11980
imp 11981 89
imp 11982 104
imp 11970 11983
all 11984
= 583 533
imp 11986 89
all 11987
imp 11988 89
imp 11989 89
imp 531 11990
imp 11991 89
= 583 688
imp 11993 89
all 11994
imp 11995 89
imp 11996 89
imp 687 11997
imp 11998 89
imp 11999 104
imp 11992 12000
all 12001
all 12002
all 12003
spec 701 5 2092
spec 12004 1 12005
spec 699 0 12006
spec 11985 17 12007
spec 11956 51 12008
mp 1377 12009 2092
mp 247 12010 2092
intro 12011
mp 1377 2092 2092
intro 12013
intro 12014
mp 1379 2092 12015
intro 12016
dne 12017
mp 1377 12012 12018
intro 12019
mp 289 2092 2092
intro 12021
intro 12022
mp 1379 2092 12023
intro 12024
dne 12025
mp 289 12020 12026
intro 12027
mp 1380 2092 2092
intro 12029
intro 12030
mp 1382 2092 12031
intro 12032
dne 12033
mp 1380 12028 12034
intro 12035
mp 1382 2092 11905
intro 12037
dne 12038
mp 247 12036 12039
intro 12040
mp 1383 12041 2092
mp 11930 2092 12042
intro 12043
gen 12044
mp 1385 2092 12045
intro 12046
dne 12047
mp 11929 2092 12048
intro 12049
gen 12050
mp 1388 2092 12051
intro 12052
dne 12053
intro 12054
gen 12055
mp 1392 11928 12056
intro 12057
imp 204 89
spec 630 1 2092
spec 629 5 12060
mp 12059 12061 2092
mp 186 2092 12062
intro 12063
dne 12064
intro 12065
gen 12066
gen 12067
mp 1365 12058 12068
intro 12069
imp 251 1279
= 2 17
imp 12072 89
all 12073
imp 12074 89
= 1281 435
imp 978 1339
imp 12077 89
imp 12078 89
imp 12076 12079
imp 12080 89
imp 12081 89
all 12082
imp 12083 89
imp 12084 89
all 12085
imp 12086 89
imp 12087 89
all 12088
imp 12089 89
imp 12090 89
all 12091
imp 12092 89
imp 12075 12093
imp 12094 89
imp 12071 12095
imp 12096 89
* 55 51
= 12098 1
+ 0 5
= 12100 5
+ 0 17
= 12102 17
= 12098 5
= 736 0
imp 12105 89
all 12106
imp 12107 89
imp 12108 1279
= 2 112
imp 12110 89
all 12111
imp 12112 89
= 1281 583
imp 1118 1339
imp 12115 89
imp 12116 89
imp 12114 12117
imp 12118 89
imp 12119 89
all 12120
imp 12121 89
imp 12122 89
all 12123
imp 12124 89
imp 12125 89
all 12126
imp 12127 89
imp 12128 89
all 12129
imp 12130 89
imp 12113 12131
imp 12132 89
imp 12109 12133
imp 12134 89
imp 12104 12135
imp 1450 12136
imp 301 12137
imp 1485 12138
imp 12103 12139
= 1281 112
= 633 0
imp 12142 89
all 12143
imp 12144 89
imp 12145 1279
= 2 127
imp 12147 89
all 12148
imp 12149 89
= 1281 590
imp 1843 1339
imp 12152 89
imp 12153 89
imp 12151 12154
imp 12155 89
imp 12156 89
all 12157
imp 12158 89
imp 12159 89
all 12160
imp 12161 89
imp 12162 89
all 12163
imp 12164 89
imp 12165 89
all 12166
imp 12167 89
imp 12150 12168
imp 12169 89
imp 12146 12170
imp 12171 89
imp 1332 12172
imp 1047 12173
imp 1330 12174
imp 5576 12175
imp 12141 12176
all 12177
+ 0 127
= 12179 127
= 950 0
imp 12181 89
all 12182
imp 12183 89
imp 12184 1279
= 2 435
imp 12186 89
all 12187
imp 12188 89
= 1281 761
imp 1550 1339
imp 12191 89
imp 12192 89
imp 12190 12193
imp 12194 89
imp 12195 89
all 12196
imp 12197 89
imp 12198 89
all 12199
imp 12200 89
imp 12201 89
all 12202
imp 12203 89
imp 12204 89
all 12205
imp 12206 89
imp 12189 12207
imp 12208 89
imp 12185 12209
imp 12210 89
imp 1332 12211
imp 5926 12212
imp 1330 12213
imp 1306 12214
imp 12180 12215
all 12216
all 12217
= 2094 0
imp 12219 89
all 12220
imp 12221 89
imp 12222 1279
= 2 583
imp 12224 89
all 12225
imp 12226 89
= 1281 794
imp 3788 1339
imp 12229 89
imp 12230 89
imp 12228 12231
imp 12232 89
imp 12233 89
all 12234
imp 12235 89
imp 12236 89
all 12237
imp 12238 89
imp 12239 89
all 12240
imp 12241 89
imp 12242 89
all 12243
imp 12244 89
imp 12227 12245
imp 12246 89
imp 12223 12247
imp 12248 89
imp 1332 12249
imp 1047 12250
imp 1330 12251
imp 978 12252
imp 12076 12253
all 12254
all 12255
all 12256
= 1145 0
imp 12258 89
all 12259
imp 12260 89
imp 12261 1150
= 2 590
imp 12263 89
all 12264
imp 12265 89
= 1281 942
imp 1330 1238
imp 12268 89
imp 12269 89
imp 1195 12270
imp 12271 89
imp 12272 89
imp 12267 12273
imp 12274 89
imp 12275 89
all 12276
imp 12277 89
imp 12278 89
all 12279
imp 12280 89
imp 12281 89
all 12282
imp 12283 89
imp 12284 89
all 12285
imp 12286 89
imp 12266 12287
imp 12288 89
imp 12262 12289
imp 12290 89
imp 1144 12291
imp 1047 12292
imp 1330 12293
imp 1118 12294
imp 12114 12295
all 12296
all 12297
all 12298
all 12299
spec 5791 0 5792
spec 12300 51 12301
spec 12257 5 12302
spec 12218 1 12303
spec 12178 51 12304
spec 12140 1 12305
spec 3 5 2092
mp 12101 12306 12307
mp 843 12308 2092
mp 301 12309 2092
mp 843 12310 2092
* 233 51
= 12312 1
= 12312 52
refl 12098
law 12315
subst 12314 55 1 10179 12316
subst 12313 52 1 5808 12317
mp 12099 12311 12318
mp 12097 2092 12319
intro 12320
gen 12321
mp 887 5504 12322
intro 12323
dne 12324
gen 12325
mp 1361 12070 12326
intro 12327
spec 181 583 2092
= 2150 5
imp 12330 89
all 12331
imp 12332 89
= 3058 5
imp 12334 89
all 12335
imp 12336 89
imp 12333 12337
imp 4770 12338
= 2998 17
imp 12340 89
all 12341
imp 12342 89
= 2998 5
imp 12344 89
all 12345
imp 12346 89
imp 108 12347
imp 12343 12348
all 12349
spec 125 844 2092
spec 12350 435 12351
spec 12339 583 12352
mp 1149 12353 2092
mp 1156 12354 10812
mp 5711 12329 12355
intro 12356
dne 12357
intro 12358
mp 1151 2092 12359
+ 761 583
= 12361 794
imp 6315 4537
imp 12363 89
imp 12364 89
imp 2713 12365
imp 12366 89
imp 12367 89
imp 3788 12368
imp 12369 89
imp 12370 89
imp 12362 12371
imp 12372 89
imp 12373 89
all 12374
imp 12375 89
imp 12376 89
all 12377
imp 12378 89
imp 12379 89
all 12380
imp 12381 89
spec 1256 112 2092
+ 590 435
= 12384 761
= 1145 1525
imp 12386 89
all 12387
imp 12388 89
+ 1530 590
= 17 12390
imp 12391 89
all 12392
imp 12393 89
imp 12394 89
imp 12389 12395
imp 12396 89
imp 12397 89
imp 1522 12398
imp 12399 89
imp 12400 89
imp 247 12401
imp 12402 89
imp 12403 89
all 12404
imp 12405 89
imp 12406 89
all 12407
imp 12408 89
imp 8587 89
imp 5847 12410
imp 12411 89
imp 12412 89
imp 1585 12413
imp 12414 89
imp 12415 89
imp 12409 12416
imp 12417 89
imp 12418 89
imp 12385 12419
imp 12420 89
imp 12421 89
all 12422
imp 12423 89
imp 12424 89
all 12425
imp 12426 89
spec 12380 17 2092
= 3999 590
imp 8579 89
imp 5926 12430
imp 12431 89
imp 12432 89
imp 1118 12433
imp 12434 89
imp 12435 89
imp 2118 12436
imp 12437 89
imp 12438 89
imp 12429 12439
imp 12440 89
imp 12441 89
all 12442
imp 12443 89
spec 12425 5 2092
spec 12442 1 2092
mp 1082 2092 2092
mp 1118 2092 2092
mp 1142 2092 2092
mp 1144 11153 2092
intro 12450
mp 1664 12449 12451
intro 12452
mp 1781 12448 12453
intro 12454
mp 1784 12447 12455
intro 12456
mp 1787 12446 12457
intro 12458
mp 12444 12445 12459
intro 12460
mp 12427 12428 12461
intro 12462
mp 12382 12383 12463
intro 12464
intro 12465
mp 1259 12360 12466
intro 12467
intro 12468
intro 12469
intro 12470
intro 12471
intro 12472
gen 12473
gen 12474
gen 12475
gen 12476
gen 12477
gen 12478
gen 12479
mp 1274 12328 12480
intro 12481
intro 3533
mp 939 2092 12483
spec 181 5 2092
imp 108 11667
imp 1778 12486
spec 11672 1 11673
spec 12487 5 12488
mp 186 12489 2092
mp 204 12490 2092
mp 5508 12485 12491
intro 12492
dne 12493
intro 12494
mp 1074 12484 12495
intro 12496
intro 12497
gen 12498
gen 12499
mp 1080 12482 12500
intro 12501
imp 2473 89
all 12503
imp 12504 89
imp 315 12505
spec 902 5 2092
spec 12506 1 12507
mp 315 12508 3537
imp 904 191
+ 148 1
= 12511 127
imp 12512 89
imp 910 12513
imp 12514 89
imp 12515 89
all 12516
imp 12517 89
imp 564 12518
imp 12519 89
imp 12510 12520
imp 12521 89
imp 12522 89
all 12523
imp 12524 89
imp 3207 191
* 127 5
+ 12527 1
= 12528 435
imp 12529 89
imp 3212 12530
imp 12531 89
imp 12532 89
all 12533
imp 12534 89
imp 430 12535
imp 12536 89
imp 12526 12537
imp 12538 89
imp 12539 89
all 12540
imp 12541 89
spec 12540 5 2092
imp 915 3224
imp 12532 3128
all 12545
= 890 583
imp 12547 89
imp 494 12548
imp 12549 89
imp 12550 3033
all 12551
all 12552
spec 926 112 2092
spec 12553 17 12554
spec 12546 5 12555
spec 12544 1 12556
mp 894 12557 2092
mp 922 12543 12558
intro 12559
mp 12542 2092 12560
intro 12561
gen 12562
mp 896 2092 12563
intro 12564
dne 12565
mp 12525 2092 12566
intro 12567
gen 12568
mp 899 12509 12569
intro 12570
dne 12571
mp 935 2092 12572
intro 12573
imp 191 938
* 5 0
+ 12576 1
= 12577 17
imp 12578 89
imp 450 12579
imp 12580 89
imp 12581 89
all 12582
imp 12583 89
imp 315 12584
imp 12585 89
imp 12575 12586
imp 12587 89
spec 933 0 2092
mp 12575 2092 12483
spec 5863 1 5864
mp 315 12591 2092
mp 3524 12592 3569
intro 12593
dne 12594
intro 12595
mp 12585 12590 12596
intro 12597
mp 12588 12589 12598
intro 12599
mp 935 2092 12600
intro 12601
mp 192 12574 12602
intro 12603
dne 12604
gen 12605
gen 12606
mp 937 12502 12607
intro 12608
= 0 17
spec 5863 17 5864
= 302 168
imp 12612 89
all 12613
imp 12614 89
imp 186 315
imp 12615 12616
imp 108 315
imp 311 12618
all 12619
spec 125 51 2092
spec 12620 193 12621
spec 12617 17 12622
imp 97 306
spec 175 0 2092
spec 12624 1 12625
mp 97 12626 3530
mp 306 12623 12627
mp 494 2092 2092
intro 12629
intro 12630
mp 893 2092 12631
intro 12632
dne 12633
mp 494 12628 12634
mp 564 12611 12635
subst 4444 17 0 2092 4446
mp 12610 12636 12637
intro 12638
dne 12639
intro 12640
mp 906 2092 12641
spec 916 1 2092
mp 894 12643 2092
intro 12644
intro 12645
mp 919 12642 12646
intro 12647
intro 12648
gen 12649
gen 12650
gen 12651
gen 12652
mp 927 12609 12653
intro 12654
spec 408 1 2092
mp 315 12656 2092
imp 12518 89
all 12658
imp 12659 89
= 890 435
imp 12661 89
imp 494 12662
imp 12663 89
imp 12664 89
all 12665
imp 12666 89
imp 12667 89
all 12668
imp 12669 89
subst 5063 5 193 2092 5321
= 7 168
imp 12672 89
all 12673
imp 12674 89
+ 1451 5
= 12676 127
imp 12677 89
all 12678
imp 12679 89
imp 12680 89
imp 12675 12681
imp 12682 89
imp 12683 89
all 12684
spec 386 1 2092
spec 385 17 12686
+ 11086 1
= 12688 435
imp 12689 89
imp 5335 12690
imp 12691 89
imp 12692 89
all 12693
imp 12694 89
imp 12695 89
all 12696
imp 12697 89
= 7 634
imp 12699 89
all 12700
imp 12701 89
+ 639 1
= 12703 583
imp 12704 89
imp 12702 12705
imp 12706 89
imp 12707 89
all 12708
imp 12709 89
imp 12710 89
all 12711
imp 12712 89
spec 12711 1 2092
imp 657 12678
imp 12715 89
spec 12693 5 2092
mp 657 2092 2092
mp 12677 12718 2092
intro 12719
mp 12716 12717 12720
intro 12721
mp 12695 12714 12722
intro 12723
mp 12713 2092 12724
intro 12725
gen 12726
mp 12679 2092 12727
intro 12728
dne 12729
intro 12730
mp 12680 2092 2092
intro 12732
intro 12733
mp 12682 2092 12734
intro 12735
dne 12736
mp 12680 12731 12737
intro 12738
mp 12675 2092 2092
intro 12740
intro 12741
mp 12682 2092 12742
intro 12743
dne 12744
mp 12675 12739 12745
intro 12746
mp 12683 12747 2092
mp 12698 2092 12748
intro 12749
gen 12750
mp 12685 12687 12751
intro 12752
dne 12753
subst 12670 193 5 12671 12754
mp 12660 2092 12755
intro 12756
gen 12757
mp 196 12657 12758
intro 12759
dne 12760
intro 12761
gen 12762
gen 12763
mp 903 12655 12764
intro 12765
imp 1416 89
all 12767
imp 12768 89
imp 888 12769
all 12770
imp 1389 89
all 12772
imp 12773 89
ind 888
spec 12772 51 2092
mp 301 12776 2092
intro 12777
mp 12774 12775 12778
imp 2306 89
spec 2305 58 2092
* 634 112
s 12782
+ 12783 1
= 12784 2279
imp 12785 89
all 12786
imp 12787 89
+ 2284 12782
= 17 12789
imp 12790 89
all 12791
imp 12792 89
imp 12793 89
imp 12788 12794
imp 12795 89
imp 12796 89
imp 2277 12797
imp 12798 89
imp 12799 89
imp 247 12800
imp 12801 89
imp 12802 89
all 12803
imp 12804 89
imp 12805 89
all 12806
imp 12807 89
imp 1450 12808
spec 884 5 2092
spec 12809 1 12810
mp 843 12811 2092
mp 882 12781 12812
intro 12813
mp 12780 2092 12814
intro 12815
gen 12816
mp 887 2092 12817
intro 12818
dne 12819
intro 12820
gen 12821
mp 12771 12779 12822
mp 889 12766 12823
intro 12824
* 634 127
s 12826
+ 12827 1
= 12828 2279
imp 12829 89
all 12830
imp 12831 89
+ 2284 12826
= 17 12833
imp 12834 89
all 12835
imp 12836 89
imp 12837 89
imp 12832 12838
imp 12839 89
imp 12840 89
imp 2277 12841
imp 12842 89
imp 12843 89
imp 247 12844
imp 12845 89
imp 12846 89
all 12847
imp 12848 89
imp 12849 89
all 12850
imp 12851 89
* 844 435
s 12853
+ 12854 1
= 12855 11305
imp 12856 89
all 12857
imp 12858 89
+ 11310 12853
= 17 12860
imp 12861 89
all 12862
imp 12863 89
imp 12864 89
imp 12859 12865
imp 12866 89
imp 12867 89
imp 11303 12868
imp 12869 89
imp 12870 89
imp 247 12871
imp 12872 89
imp 12873 89
all 12874
imp 12875 89
imp 12876 89
all 12877
imp 12878 89
= 7 452
imp 12880 89
all 12881
imp 12882 89
* 1 452
+ 12884 5
= 583 12885
imp 12886 89
all 12887
imp 12888 89
imp 12889 89
imp 12883 12890
imp 12891 89
imp 12892 266
imp 11300 12893
all 12894
all 12895
imp 12896 89
imp 12867 12897
imp 12898 89
imp 12899 89
all 12900
imp 12901 89
imp 12902 89
all 12903
imp 599 266
imp 3303 12905
all 12906
all 12907
imp 12908 89
imp 11383 12909
imp 12910 89
imp 12911 89
all 12912
imp 12913 89
imp 12914 89
all 12915
imp 12916 89
* 369 17
= 794 763
imp 12919 89
all 12920
imp 12921 89
imp 12922 89
imp 760 12923
imp 12924 89
imp 12925 266
imp 754 12926
all 12927
all 12928
imp 12929 89
imp 750 12930
imp 12931 89
imp 12932 89
all 12933
imp 12934 89
imp 12935 89
all 12936
imp 12937 89
all 12938
all 12939
spec 786 5 2092
spec 12940 1 12941
spec 784 369 12942
spec 12917 12918 12943
* 986 583
s 12945
+ 12946 1
= 12947 3308
imp 12948 89
all 12949
imp 12950 89
+ 3313 12945
= 17 12952
imp 12953 89
all 12954
imp 12955 89
imp 12956 89
imp 12951 12957
imp 12958 89
imp 12959 89
imp 3306 12960
imp 12961 89
imp 12962 89
imp 247 12963
imp 12964 89
imp 12965 89
all 12966
imp 12967 89
imp 12968 89
all 12969
imp 12970 89
* 951 590
s 12972
+ 12973 1
= 12974 3181
imp 12975 89
all 12976
imp 12977 89
+ 3186 12972
= 17 12979
imp 12980 89
all 12981
imp 12982 89
imp 12983 89
imp 12978 12984
imp 12985 89
imp 12986 89
imp 3179 12987
imp 12988 89
imp 12989 89
imp 247 12990
imp 12991 89
imp 12992 89
all 12993
imp 12994 89
imp 12995 89
all 12996
imp 12997 89
= 112 240
imp 12999 89
all 13000
imp 13001 89
imp 13002 89
imp 238 13003
imp 13004 89
= 435 278
imp 13006 89
all 13007
imp 13008 89
imp 13009 89
imp 276 13010
imp 13011 89
imp 11502 13012
imp 3303 13013
all 13014
all 13015
= 112 12952
imp 13017 89
all 13018
imp 13019 89
imp 13020 89
imp 12951 13021
imp 13022 89
imp 13023 89
imp 13016 13024
imp 13025 89
imp 13026 89
imp 13005 13027
imp 13028 89
imp 13029 89
all 13030
imp 13031 89
spec 12996 5 2092
spec 13030 1 2092
= 232 11957
imp 13035 89
all 13036
imp 13037 89
+ 11962 51
= 127 13039
imp 13040 89
all 13041
imp 13042 89
imp 13043 89
imp 13038 13044
imp 13045 89
= 302 844
imp 13047 89
all 13048
imp 13049 89
= 302 986
imp 13051 89
all 13052
imp 13053 89
* 51 127
s 13055
= 7 13056
imp 13057 89
all 13058
imp 13059 89
* 1 13056
+ 13061 5
= 435 13062
imp 13063 89
all 13064
imp 13065 89
imp 13066 89
imp 13060 13067
imp 13068 89
imp 13069 11954
imp 13054 13070
spec 12895 0 2092
spec 13071 51 13072
spec 306 435 2092
mp 13050 13073 13074
mp 13046 13075 2092
mp 247 2092 13076
= 5 590
imp 13078 89
* 270 435
s 13080
= 269 13081
imp 13082 89
all 13083
imp 13084 89
* 1 13081
+ 13086 267
= 583 13087
imp 13088 89
all 13089
imp 13090 89
imp 13091 89
imp 13085 13092
imp 13093 89
= 4312 951
imp 13095 89
all 13096
imp 13097 89
= 3400 1091
imp 13099 89
all 13100
imp 13101 89
* 3399 583
s 13103
= 7 13104
imp 13105 89
all 13106
imp 13107 89
* 1 13104
+ 13109 5
= 590 13110
imp 13111 89
all 13112
imp 13113 89
imp 13114 89
imp 13108 13115
imp 13116 89
* 3399 127
s 13118
= 7 13119
imp 13120 89
all 13121
imp 13122 89
* 1 13119
+ 13124 5
= 435 13125
imp 13126 89
all 13127
imp 13128 89
imp 13129 89
imp 13123 13130
imp 13131 89
imp 13117 13132
imp 13102 13133
imp 770 12892
imp 3176 13135
all 13136
spec 13137 6 2092
spec 13134 58 13138
= 3400 6
imp 13140 89
all 13141
imp 13142 89
imp 11667 13143
spec 175 6 2092
spec 13144 590 13145
mp 1017 13146 2092
mp 13098 13139 13147
= 736 794
imp 13149 89
all 13150
imp 13151 89
* 369 583
s 13153
= 7 13154
imp 13155 89
all 13156
imp 13157 89
* 1 13154
+ 13159 5
= 590 13160
imp 13161 89
all 13162
imp 13163 89
imp 13164 89
imp 13158 13165
imp 13166 89
= 11618 13104
imp 13168 89
all 13169
imp 13170 89
+ 13109 11086
= 590 13172
imp 13173 89
all 13174
imp 13175 89
imp 13176 89
imp 13171 13177
imp 13178 89
imp 13167 13179
imp 13152 13180
* 270 590
s 13182
= 269 13183
imp 13184 89
all 13185
imp 13186 89
* 1 13183
+ 13188 267
= 761 13189
imp 13190 89
all 13191
imp 13192 89
imp 13193 89
imp 13187 13194
imp 13195 89
imp 770 13196
imp 946 13197
all 13198
spec 13199 5 2092
spec 13181 1 13200
mp 1017 13201 2092
all 13137
imp 1964 804
all 13204
all 13205
= 736 1091
imp 13207 89
all 13208
imp 13209 89
imp 695 13167
imp 13210 13211
imp 13206 13212
* 168 794
s 13214
= 7 13215
imp 13216 89
all 13217
imp 13218 89
* 1 13215
+ 13220 5
= 942 13221
imp 13222 89
all 13223
imp 13224 89
imp 13225 89
imp 13219 13226
imp 13227 89
imp 13228 770
imp 1630 13229
all 13230
all 13231
imp 12892 770
imp 3176 13233
imp 13232 13234
all 13235
* 168 942
s 13237
= 7 13238
imp 13239 89
all 13240
imp 13241 89
* 1 13238
+ 13243 5
= 1083 13244
imp 13245 89
all 13246
imp 13247 89
imp 13248 89
imp 13242 13249
imp 13250 89
imp 13251 803
imp 582 13252
all 13253
all 13254
imp 599 803
imp 811 13256
imp 13255 13257
all 13258
all 13259
* 168 1083
s 13261
= 7 13262
imp 13263 89
all 13264
imp 13265 89
* 1 13262
+ 13267 5
= 1204 13268
imp 13269 89
all 13270
imp 13271 89
imp 13272 89
imp 13266 13273
imp 13274 89
= 942 592
imp 13276 89
all 13277
imp 13278 89
imp 13279 89
imp 589 13280
imp 13281 89
imp 13275 13282
imp 582 13283
all 13284
all 13285
= 761 714
imp 13287 89
all 13288
imp 13289 89
imp 13290 89
imp 712 13291
imp 13292 89
imp 13293 13228
imp 811 13294
imp 13286 13295
all 13296
all 13297
all 13298
* 168 1204
s 13300
= 7 13301
imp 13302 89
all 13303
imp 13304 89
* 1 13301
+ 13306 5
= 1167 13307
imp 13308 89
all 13309
imp 13310 89
imp 13311 89
imp 13305 13312
imp 13313 89
imp 13314 599
imp 582 13315
all 13316
all 13317
imp 818 13251
imp 811 13319
imp 13318 13320
all 13321
all 13322
all 13323
all 13324
= 1196 796
imp 13326 89
all 13327
imp 13328 89
imp 13329 89
imp 793 13330
imp 13331 89
imp 13332 599
imp 582 13333
all 13334
all 13335
= 1204 592
imp 13337 89
all 13338
imp 13339 89
imp 13340 89
imp 589 13341
imp 13342 89
imp 818 13343
imp 811 13344
imp 13336 13345
all 13346
all 13347
all 13348
all 13349
all 13350
spec 827 435 2092
spec 13351 127 13352
spec 13325 112 13353
spec 13299 17 13354
spec 13260 986 13355
spec 13236 5 13356
spec 13213 1 13357
mp 13203 13358 2092
mp 11300 13359 2092
mp 266 13360 2092
mp 12892 13202 13361
mp 13094 13148 13362
intro 13363
= 25 761
imp 13365 89
all 13366
imp 13367 89
imp 5173 89
imp 13369 11667
imp 121 13370
spec 210 5 2092
spec 13371 590 13372
= 736 6
imp 13374 89
all 13375
imp 13376 89
imp 13377 121
spec 338 5 2092
spec 13378 590 13379
mp 11300 13380 2092
mp 13368 13373 13381
mp 13079 13382 2092
mp 1017 13364 13383
mp 285 2092 13384
intro 13385
* 6 17
s 13387
+ 13388 1
s 6
* 13390 127
s 13391
= 13389 13392
imp 13393 89
all 13394
imp 13395 89
* 1 13392
+ 13397 13387
= 435 13398
imp 13399 89
all 13400
imp 13401 89
imp 13402 89
imp 13396 13403
imp 13404 89
subst 5063 5 590 2092 5321
+ 1093 1
* 1968 127
s 13408
= 13407 13409
imp 13410 89
all 13411
imp 13412 89
* 1 13409
+ 13414 1092
= 435 13415
imp 13416 89
all 13417
imp 13418 89
imp 13419 89
imp 13413 13420
imp 13421 89
= 7 7223
imp 13423 89
all 13424
imp 13425 89
* 1 7223
+ 13427 5
= 127 13428
imp 13429 89
all 13430
imp 13431 89
imp 13432 89
imp 13426 13433
imp 13434 89
= 1145 7223
imp 13436 89
all 13437
imp 13438 89
+ 13427 590
= 127 13440
imp 13441 89
all 13442
imp 13443 89
imp 13444 89
imp 13439 13445
imp 13446 89
= 3058 7250
imp 13448 89
all 13449
imp 13450 89
* 1 7250
+ 13452 761
= 435 13453
imp 13454 89
all 13455
imp 13456 89
imp 13457 89
imp 13451 13458
imp 13459 89
= 7 7250
imp 13461 89
all 13462
imp 13463 89
+ 13452 5
= 435 13465
imp 13466 89
all 13467
imp 13468 89
imp 13469 89
imp 13464 13470
imp 13471 89
imp 13472 10895
imp 13460 13473
= 169 7277
imp 13475 89
all 13476
imp 13477 89
* 1 7277
+ 13479 17
= 583 13480
imp 13481 89
all 13482
imp 13483 89
imp 13484 89
imp 13478 13485
imp 13486 89
= 7 7277
imp 13488 89
all 13489
imp 13490 89
+ 13479 5
= 583 13492
imp 13493 89
all 13494
imp 13495 89
imp 13496 89
imp 13491 13497
imp 13498 89
imp 13499 104
imp 13487 13500
all 13501
= 169 13154
imp 13503 89
all 13504
imp 13505 89
+ 13159 17
= 590 13507
imp 13508 89
all 13509
imp 13510 89
imp 13511 89
imp 13506 13512
imp 13513 89
imp 13167 104
imp 13514 13515
all 13516
all 13517
= 761 533
imp 13519 89
all 13520
imp 13521 89
imp 13522 89
imp 531 13523
imp 13524 89
= 761 688
imp 13526 89
all 13527
imp 13528 89
imp 13529 89
imp 687 13530
imp 13531 89
imp 13532 104
imp 13525 13533
all 13534
all 13535
all 13536
spec 701 112 2092
spec 13537 17 13538
spec 13518 590 13539
spec 13502 583 13540
spec 13474 1 13541
* 951 435
s 13543
= 1145 13544
imp 13545 89
all 13546
imp 13547 89
* 1 13544
+ 13549 590
= 583 13550
imp 13551 89
all 13552
imp 13553 89
imp 13554 89
imp 13548 13555
imp 13556 89
= 3058 951
imp 13558 89
all 13559
imp 13560 89
= 2998 1091
imp 13562 89
all 13563
imp 13564 89
* 1091 583
s 13566
= 7 13567
imp 13568 89
all 13569
imp 13570 89
* 1 13567
+ 13572 5
= 590 13573
imp 13574 89
all 13575
imp 13576 89
imp 13577 89
imp 13571 13578
imp 13579 89
imp 13580 13472
imp 13565 13581
spec 13137 590 2092
spec 13582 583 13583
spec 92 986 2092
mp 13561 13584 13585
mp 13557 13586 2092
mp 13447 13542 13587
= 169 496
imp 13589 89
all 13590
imp 13591 89
* 1 496
+ 13593 17
= 435 13594
imp 13595 89
all 13596
imp 13597 89
imp 13598 89
imp 13592 13599
imp 13600 89
subst 13601 5 590 2092 2092
mp 13435 13588 13602
subst 13422 583 1 13603 2092
subst 13405 590 5 13406 13604
mp 285 2092 13605
intro 13606
mp 13079 13386 13607
intro 13608
dne 13609
intro 13610
intro 13611
gen 13612
gen 13613
mp 11303 2092 13614
mp 12867 13615 2092
intro 13616
mp 12870 13077 13617
intro 13618
mp 12873 13034 13619
intro 13620
mp 13032 13033 13621
intro 13622
intro 13623
mp 12896 2092 2092
intro 13625
intro 13626
mp 12898 2092 13627
intro 13628
dne 13629
mp 12896 13624 13630
intro 13631
mp 12867 2092 2092
intro 13633
intro 13634
mp 12898 2092 13635
intro 13636
dne 13637
mp 12867 13632 13638
intro 13639
mp 12899 13640 2092
mp 12998 2092 13641
intro 13642
gen 13643
mp 12901 2092 13644
intro 13645
dne 13646
mp 12971 2092 13647
intro 13648
gen 13649
mp 12904 12944 13650
intro 13651
dne 13652
intro 13653
mp 750 2092 2092
intro 13655
intro 13656
mp 833 2092 13657
intro 13658
dne 13659
mp 750 13654 13660
intro 13661
mp 831 2092 2092
intro 13663
intro 13664
mp 833 2092 13665
intro 13666
dne 13667
mp 831 13662 13668
intro 13669
mp 834 2092 2092
intro 13671
intro 13672
mp 836 2092 13673
intro 13674
dne 13675
mp 834 13670 13676
intro 13677
mp 836 2092 11905
intro 13679
dne 13680
mp 247 13678 13681
intro 13682
mp 837 13683 2092
mp 12879 2092 13684
intro 13685
gen 13686
mp 839 2092 13687
intro 13688
dne 13689
mp 12852 2092 13690
intro 13691
gen 13692
mp 842 2092 13693
intro 13694
dne 13695
intro 13696
gen 13697
gen 13698
mp 885 12825 13699
intro 13700
* 369 590
s 13702
= 7 13703
imp 13704 89
all 13705
imp 13706 89
* 1 13703
+ 13708 5
= 761 13709
imp 13710 89
all 13711
imp 13712 89
imp 13713 89
imp 13707 13714
imp 13715 89
imp 13716 89
all 13717
imp 803 89
all 13719
imp 13720 89
= 942 259
imp 13722 89
all 13723
imp 13724 89
imp 13725 89
imp 257 13726
imp 13727 89
imp 13728 89
all 13729
imp 13730 89
all 13731
spec 406 583 2092
spec 13732 435 13733
spec 13721 5 13734
= 169 13703
imp 13736 89
all 13737
imp 13738 89
+ 13708 17
= 761 13740
imp 13741 89
all 13742
imp 13743 89
imp 13744 89
imp 13739 13745
imp 13746 89
* 632 761
s 13748
= 7 13749
imp 13750 89
all 13751
imp 13752 89
* 1 13749
+ 13754 5
= 794 13755
imp 13756 89
all 13757
imp 13758 89
imp 13759 89
imp 13753 13760
imp 13761 89
* 632 583
s 13763
= 169 13764
imp 13765 89
all 13766
imp 13767 89
* 1 13764
+ 13769 17
= 590 13770
imp 13771 89
all 13772
imp 13773 89
imp 13774 89
imp 13768 13775
imp 13776 89
= 7 13764
imp 13778 89
all 13779
imp 13780 89
+ 13769 5
= 590 13782
imp 13783 89
all 13784
imp 13785 89
imp 13786 89
imp 13781 13787
imp 13788 89
imp 13789 104
imp 13777 13790
* 634 590
s 13792
= 169 13793
imp 13794 89
all 13795
imp 13796 89
* 1 13793
+ 13798 17
= 761 13799
imp 13800 89
all 13801
imp 13802 89
imp 13803 89
imp 13797 13804
imp 13805 89
= 7 13793
imp 13807 89
all 13808
imp 13809 89
+ 13798 5
= 761 13811
imp 13812 89
all 13813
imp 13814 89
imp 13815 89
imp 13810 13816
imp 13817 89
imp 13818 104
imp 13806 13819
all 13820
* 369 761
s 13822
= 169 13823
imp 13824 89
all 13825
imp 13826 89
* 1 13823
+ 13828 17
= 794 13829
imp 13830 89
all 13831
imp 13832 89
imp 13833 89
imp 13827 13834
imp 13835 89
= 7 13823
imp 13837 89
all 13838
imp 13839 89
+ 13828 5
= 794 13841
imp 13842 89
all 13843
imp 13844 89
imp 13845 89
imp 13840 13846
imp 13847 89
imp 13848 104
imp 13836 13849
all 13850
all 13851
= 942 533
imp 13853 89
all 13854
imp 13855 89
imp 13856 89
imp 531 13857
imp 13858 89
= 942 688
imp 13860 89
all 13861
imp 13862 89
imp 13863 89
imp 687 13864
imp 13865 89
imp 13866 104
imp 13859 13867
all 13868
all 13869
all 13870
spec 701 435 2092
spec 13871 127 13872
spec 13852 17 13873
spec 13821 1 13874
spec 13791 5 13875
imp 13762 13789
imp 1624 13877
imp 754 13229
all 13879
spec 13880 17 2092
spec 13878 1 13881
mp 1958 13882 2092
mp 13716 13883 2092
mp 11617 13876 13884
mp 11793 13885 2092
subst 13762 1 5 13886 2092
mp 13747 2092 13887
intro 13888
gen 13889
mp 13718 13735 13890
intro 13891
dne 13892
intro 13893
intro 13894
intro 13895
gen 13896
gen 13897
gen 13898
gen 13899
gen 13900
gen 13901
gen 13902
mp 828 13701 13903
intro 13904
imp 434 354
imp 315 13906
all 13907
+ 435 17
+ 13909 1
= 13910 5
imp 13911 89
all 13912
imp 13913 89
imp 13914 89
imp 13908 13915
imp 13916 89
imp 13917 89
imp 315 13918
imp 13919 89
imp 13920 89
all 13921
+ 1818 1
= 13923 5
imp 13924 89
all 13925
imp 13926 89
imp 13927 89
imp 357 13928
imp 13929 89
imp 13930 89
imp 315 13931
imp 13932 89
imp 13933 89
all 13934
imp 13935 89
spec 367 113 2092
spec 13936 5 13937
imp 803 266
imp 1420 13939
all 13940
all 13941
imp 13942 89
imp 1473 13943
imp 13944 89
imp 13945 89
all 13946
imp 13947 89
imp 13948 89
all 13949
imp 13950 89
imp 770 721
imp 754 13952
all 13953
all 13954
imp 13955 89
all 13956
= 2648 5
imp 13958 89
all 13959
imp 13960 89
imp 4438 354
imp 315 13962
all 13963
= 1152 5
imp 13965 89
all 13966
imp 13967 89
imp 803 721
imp 1420 13969
all 13970
all 13971
imp 13972 89
all 13973
imp 13974 89
imp 13968 13975
imp 13964 13976
imp 315 13977
imp 13228 721
imp 582 13979
all 13980
all 13981
imp 13982 89
all 13983
imp 13984 89
imp 12333 13985
imp 357 13986
imp 315 13987
all 13988
= 1083 592
imp 13990 89
all 13991
imp 13992 89
imp 13993 89
imp 589 13994
imp 13995 89
imp 13996 721
imp 582 13997
all 13998
all 13999
imp 14000 89
all 14001
imp 14002 89
imp 11663 14003
imp 357 14004
imp 315 14005
all 14006
all 14007
spec 734 127 2092
spec 14008 112 14009
spec 13989 17 14010
spec 13978 1 14011
mp 315 14012 2092
mp 13908 14013 2092
= 2648 13909
imp 14015 89
all 14016
imp 14017 89
= 1152 1818
imp 14019 89
all 14020
imp 14021 89
imp 13927 13968
imp 14022 14023
= 2150 17
imp 14025 89
all 14026
imp 14027 89
imp 108 12333
imp 14028 14029
all 14030
spec 125 127 2092
spec 14031 8465 14032
spec 14024 1 14033
= 8465 8465
spec 14016 5 2092
refl 8465
law 14037
mp 14035 14036 14038
intro 14039
mp 14018 14034 14040
mp 13914 14041 2092
mp 13961 14014 14042
imp 13228 266
imp 1017 14044
all 14045
all 14046
imp 14047 89
imp 5564 14048
imp 14049 89
imp 14050 89
all 14051
imp 14052 89
imp 14053 89
all 14054
imp 14055 89
= 633 12783
imp 14057 89
all 14058
imp 14059 89
* 1 12783
+ 14061 127
= 5 14062
imp 14063 89
all 14064
imp 14065 89
imp 14066 89
imp 14060 14067
imp 14068 89
= 127 12885
imp 14070 89
all 14071
imp 14072 89
imp 14073 89
imp 12883 14074
imp 14075 89
= 112 12885
imp 14077 89
all 14078
imp 14079 89
imp 14080 89
imp 12883 14081
imp 14082 89
imp 14076 14083
imp 1420 14084
all 14085
all 14086
imp 14087 89
imp 14069 14088
imp 14089 89
imp 14090 89
all 14091
imp 4438 487
imp 315 14093
all 14094
= 8 583
imp 14096 89
all 14097
imp 14098 89
imp 14099 568
imp 315 14100
all 14101
* 844 127
s 14103
= 169 14104
imp 14105 89
all 14106
imp 14107 89
* 1 14104
+ 14109 17
= 5 14110
imp 14111 89
all 14112
imp 14113 89
imp 14114 89
imp 14108 14115
imp 14116 89
= 435 592
imp 14118 89
all 14119
imp 14120 89
imp 14121 89
imp 589 14122
imp 14123 89
imp 14124 606
imp 1017 14125
all 14126
all 14127
imp 14128 89
imp 14117 14129
imp 14130 89
imp 14131 89
all 14132
imp 14133 89
imp 350 14134
imp 14102 14135
imp 564 14136
imp 350 439
imp 315 14138
all 14139
= 5 11786
imp 14141 89
all 14142
imp 14143 89
imp 14144 89
imp 11785 14145
imp 14146 89
= 583 763
imp 14148 89
all 14149
imp 14150 89
imp 14151 89
imp 760 14152
imp 14153 89
= 112 763
imp 14155 89
all 14156
imp 14157 89
imp 14158 89
imp 760 14159
imp 14160 89
imp 14154 14161
imp 582 14162
all 14163
all 14164
imp 14165 89
imp 14147 14166
imp 14167 89
imp 14168 89
all 14169
imp 14170 89
imp 434 14171
imp 14140 14172
imp 430 14173
all 14174
spec 622 1 2092
spec 621 5 14176
spec 14175 112 14177
spec 14137 17 14178
mp 311 14179 2092
mp 14095 14180 2092
= 13923 17
imp 14182 89
all 14183
imp 14184 89
= 113 1818
imp 14186 89
all 14187
imp 14188 89
= 128 4607
imp 14190 89
all 14191
imp 14192 89
+ 4607 1
= 14194 5
imp 14195 89
all 14196
imp 14197 89
imp 14198 706
imp 14193 14199
= 2648 17
imp 14201 89
all 14202
imp 14203 89
imp 108 13961
imp 14204 14205
all 14206
spec 125 17 2092
spec 14207 13909 14208
spec 14200 5 14209
+ 17 435
= 14211 13909
spec 14187 435 2092
+ 1 112
= 113 14214
spec 15 17 2092
spec 14215 435 14216
mp 14212 14213 14217
intro 14218
mp 14189 14210 14219
mp 14185 14220 2092
mp 117 14181 14221
= 2094 988
imp 14223 89
all 14224
imp 14225 89
+ 993 583
= 17 14227
imp 14228 89
all 14229
imp 14230 89
imp 14231 89
imp 14226 14232
imp 14233 89
imp 13251 266
imp 982 14235
all 14236
all 14237
imp 14238 89
imp 14234 14239
imp 14240 89
imp 14241 89
all 14242
imp 14243 89
imp 14244 89
all 14245
imp 14246 89
spec 14245 1 2092
imp 803 14083
imp 1420 14249
all 14250
all 14251
imp 14252 89
imp 14069 14253
imp 14254 89
spec 14051 17 2092
mp 14069 2092 2092
= 435 13160
imp 14258 89
all 14259
imp 14260 89
imp 14261 89
imp 13158 14262
imp 14263 89
= 127 13160
imp 14265 89
all 14266
imp 14267 89
imp 14268 89
imp 13158 14269
imp 14270 89
imp 14264 14271
imp 4225 14272
= 435 763
imp 14274 89
all 14275
imp 14276 89
imp 14277 89
imp 760 14278
imp 14279 89
imp 14154 14280
imp 982 14281
all 14282
spec 14283 5 2092
spec 14273 1 14284
mp 1420 14285 2092
* 369 794
s 14287
= 7 14288
imp 14289 89
all 14290
imp 14291 89
* 1 14288
+ 14293 5
= 942 14294
imp 14295 89
all 14296
imp 14297 89
imp 14298 89
imp 14292 14299
imp 14300 89
imp 14301 14264
imp 4225 14302
imp 13251 14154
imp 982 14304
all 14305
spec 14306 5 2092
spec 14303 1 14307
mp 1420 14308 2092
mp 803 14309 2092
mp 14076 14286 14310
intro 14311
intro 14312
gen 14313
gen 14314
mp 14252 14257 14315
intro 14316
mp 14255 14256 14317
intro 14318
mp 14053 14248 14319
intro 14320
intro 14321
mp 14087 2092 2092
intro 14323
intro 14324
mp 14089 2092 14325
intro 14326
dne 14327
mp 14087 14322 14328
intro 14329
intro 14257
intro 14331
mp 14089 2092 14332
intro 14333
dne 14334
mp 14069 14330 14335
intro 14336
mp 14090 14337 2092
mp 14247 2092 14338
intro 14339
gen 14340
mp 14092 14222 14341
intro 14342
dne 14343
mp 14056 2092 14344
intro 14345
gen 14346
mp 13957 14043 14347
intro 14348
dne 14349
intro 14350
mp 13914 2092 2092
intro 14352
intro 14353
mp 13916 2092 14354
intro 14355
dne 14356
mp 13914 14351 14357
intro 14358
mp 13908 2092 2092
intro 14360
intro 14361
mp 13916 2092 14362
intro 14363
dne 14364
mp 13908 14359 14365
intro 14366
mp 13917 2092 2092
intro 14368
intro 14369
mp 13919 2092 14370
intro 14371
dne 14372
mp 13917 14367 14373
intro 14374
mp 315 2092 2092
intro 14376
intro 14377
mp 13919 2092 14378
intro 14379
dne 14380
mp 315 14375 14381
intro 14382
mp 13920 14383 2092
mp 13951 2092 14384
intro 14385
gen 14386
mp 13922 13938 14387
intro 14388
dne 14389
gen 14390
gen 14391
gen 14392
gen 14393
mp 787 13905 14394
intro 14395
= 169 127
imp 14397 89
all 14398
imp 14399 89
imp 770 14083
imp 14400 14401
all 14402
all 14403
imp 14404 89
all 14405
imp 14406 89
imp 350 14407
all 14408
spec 14408 5 2092
spec 92 5 2092
mp 5513 14410 14411
intro 14412
= 169 632
imp 14414 89
all 14415
imp 14416 89
imp 14417 14401
all 14418
all 14419
imp 14420 89
all 14421
imp 14422 89
imp 494 14423
imp 14408 14424
all 14425
imp 251 722
all 14427
all 14428
imp 14429 89
all 14430
imp 14431 89
imp 12075 14432
ind 14408
= 0 259
imp 14435 89
all 14436
imp 14437 89
imp 14438 89
imp 257 14439
imp 14440 89
imp 12892 14441
imp 251 14442
all 14443
all 14444
spec 14430 0 2092
imp 97 11667
imp 12108 14447
spec 11672 0 11673
spec 14448 5 14449
mp 251 14450 2092
spec 97 5 2092
mp 12075 14451 14452
mp 5508 12485 14453
intro 14454
dne 14455
intro 14456
intro 14457
gen 14458
gen 14459
mp 14445 14446 14460
intro 14461
intro 14462
mp 14433 14434 14463
mp 350 2092 2092
= 169 634
imp 14466 89
all 14467
imp 14468 89
imp 803 606
imp 14469 14470
all 14471
all 14472
imp 14473 89
all 14474
imp 14475 89
imp 13167 89
all 14477
imp 770 89
all 14479
imp 14480 89
= 794 259
imp 14482 89
all 14483
imp 14484 89
imp 14485 89
imp 257 14486
imp 14487 89
imp 14488 89
all 14489
imp 14490 89
all 14491
spec 406 435 2092
spec 14492 127 14493
spec 14481 5 14494
imp 13228 14161
imp 848 14496
all 14497
all 14498
imp 14499 89
all 14500
imp 14501 89
* 632 435
s 14503
= 169 14504
imp 14505 89
all 14506
imp 14507 89
* 1 14504
+ 14509 17
= 5 14510
imp 14511 89
all 14512
imp 14513 89
imp 14514 89
imp 14508 14515
imp 14516 89
imp 14280 14161
imp 754 14518
all 14519
all 14520
imp 14521 89
imp 14517 14522
imp 14523 89
imp 14524 89
all 14525
= 59 583
imp 14527 89
all 14528
imp 14529 89
imp 4438 14530
imp 315 14531
all 14532
* 634 583
s 14534
= 169 14535
imp 14536 89
all 14537
imp 14538 89
* 1 14535
+ 14540 17
= 5 14541
imp 14542 89
all 14543
imp 14544 89
imp 14545 89
imp 14539 14546
imp 14547 89
= 583 796
imp 14549 89
all 14550
imp 14551 89
imp 14552 89
imp 793 14553
imp 14554 89
= 112 796
imp 14556 89
all 14557
imp 14558 89
imp 14559 89
imp 793 14560
imp 14561 89
imp 14555 14562
imp 1420 14563
all 14564
all 14565
imp 14566 89
imp 14548 14567
imp 14568 89
imp 14569 89
all 14570
imp 14571 89
imp 4438 14572
imp 14533 14573
imp 3111 14574
= 302 583
imp 14576 89
all 14577
imp 14578 89
= 59 590
imp 14580 89
all 14581
imp 14582 89
imp 350 14583
imp 315 14584
all 14585
= 5 13740
imp 14587 89
all 14588
imp 14589 89
imp 14590 89
imp 13739 14591
imp 14592 89
= 590 13221
imp 14594 89
all 14595
imp 14596 89
imp 14597 89
imp 13219 14598
imp 14599 89
= 112 13221
imp 14601 89
all 14602
imp 14603 89
imp 14604 89
imp 13219 14605
imp 14606 89
imp 14600 14607
imp 582 14608
all 14609
all 14610
imp 14611 89
imp 14593 14612
imp 14613 89
imp 14614 89
all 14615
imp 14616 89
imp 14099 14617
imp 14586 14618
imp 14579 14619
all 14620
= 761 592
imp 14622 89
all 14623
imp 14624 89
imp 14625 89
imp 589 14626
imp 14627 89
imp 14628 606
imp 582 14629
all 14630
all 14631
imp 14632 89
imp 578 14633
imp 14634 89
imp 14635 89
all 14636
imp 14637 89
imp 350 14638
imp 571 14639
imp 564 14640
all 14641
all 14642
spec 622 5 2092
spec 14643 112 14644
spec 14621 17 14645
spec 14575 1 14646
mp 430 14647 2092
= 8 590
imp 14649 89
all 14650
imp 14651 89
imp 14652 14530
imp 315 14653
spec 14654 1 2092
mp 315 14655 2092
imp 13961 108
imp 3658 14657
spec 125 1 2092
spec 124 112 14659
spec 14658 435 14660
mp 434 14661 2092
mp 3926 14662 2092
mp 14099 14656 14663
intro 14664
intro 14665
gen 14666
mp 442 14648 14667
= 2150 127
imp 14669 89
all 14670
imp 14671 89
imp 11663 108
imp 13368 14673
spec 124 583 14659
spec 14674 112 14675
* 632 590
s 14677
= 7 14678
imp 14679 89
all 14680
imp 14681 89
* 1 14678
+ 14683 5
= 761 14684
imp 14685 89
all 14686
imp 14687 89
imp 14688 89
imp 14682 14689
imp 14690 89
= 8 761
imp 14692 89
all 14693
imp 14694 89
imp 14691 14695
= 8 794
imp 14697 89
all 14698
imp 14699 89
imp 803 14700
all 14701
= 8 942
imp 14703 89
all 14704
imp 14705 89
imp 13728 14706
all 14707
all 14708
spec 627 583 2092
spec 14709 435 14710
spec 14702 17 14711
spec 14696 1 14712
mp 13167 14713 2092
mp 14652 14676 14714
mp 14672 14715 2092
mp 434 14668 14716
imp 13251 14562
imp 2274 14718
all 14719
all 14720
imp 14721 89
all 14722
imp 14723 89
spec 14722 1 2092
= 5 435
imp 14726 89
= 736 590
imp 14728 89
all 14729
imp 14730 89
= 583 13841
imp 14732 89
all 14733
imp 14734 89
imp 14735 89
imp 13840 14736
imp 14737 89
= 127 13841
imp 14739 89
all 14740
imp 14741 89
imp 14742 89
imp 13840 14743
imp 14744 89
imp 14738 14745
imp 14731 14746
= 435 13221
imp 14748 89
all 14749
imp 14750 89
imp 14751 89
imp 13219 14752
imp 14753 89
imp 14600 14754
imp 1017 14755
all 14756
spec 14757 5 2092
spec 14747 1 14758
mp 754 14759 2092
* 369 942
s 14761
= 7 14762
imp 14763 89
all 14764
imp 14765 89
* 1 14762
+ 14767 5
= 1083 14768
imp 14769 89
all 14770
imp 14771 89
imp 14772 89
imp 14766 14773
imp 14774 89
imp 14775 14738
imp 14731 14776
imp 13275 14600
imp 1017 14778
all 14779
spec 14780 5 2092
spec 14777 1 14781
mp 754 14782 2092
mp 13228 14783 2092
mp 14280 14760 14784
intro 14785
spec 13371 435 13372
spec 13378 435 13379
mp 848 14788 2092
mp 3763 14787 14789
mp 14727 14790 2092
mp 754 14786 14791
mp 14161 2092 14792
intro 14793
* 6 761
s 14795
= 169 14796
imp 14797 89
all 14798
imp 14799 89
* 1 14796
+ 14801 17
= 127 14802
imp 14803 89
all 14804
imp 14805 89
imp 14806 89
imp 14800 14807
imp 14808 89
subst 5063 5 435 2092 5321
* 844 794
s 14811
= 7 14812
imp 14813 89
all 14814
imp 14815 89
* 1 14812
+ 14817 5
= 942 14818
imp 14819 89
all 14820
imp 14821 89
imp 14822 89
imp 14816 14823
imp 14824 89
* 986 761
s 14826
= 7 14827
imp 14828 89
all 14829
imp 14830 89
* 1 14827
+ 14832 5
= 127 14833
imp 14834 89
all 14835
imp 14836 89
imp 14837 89
imp 14831 14838
imp 14839 89
= 633 14812
imp 14841 89
all 14842
imp 14843 89
+ 14817 127
= 942 14845
imp 14846 89
all 14847
imp 14848 89
imp 14849 89
imp 14844 14850
imp 14851 89
* 986 942
s 14853
= 950 14854
imp 14855 89
all 14856
imp 14857 89
* 1 14854
+ 14859 435
= 1083 14860
imp 14861 89
all 14862
imp 14863 89
imp 14864 89
imp 14858 14865
imp 14866 89
= 7 14854
imp 14868 89
all 14869
imp 14870 89
+ 14859 5
= 1083 14872
imp 14873 89
all 14874
imp 14875 89
imp 14876 89
imp 14871 14877
imp 14878 89
imp 14879 5963
imp 14867 14880
* 951 1083
s 14882
= 169 14883
imp 14884 89
all 14885
imp 14886 89
* 1 14883
+ 14888 17
= 1204 14889
imp 14890 89
all 14891
imp 14892 89
imp 14893 89
imp 14887 14894
imp 14895 89
= 7 14883
imp 14897 89
all 14898
imp 14899 89
+ 14888 5
= 1204 14901
imp 14902 89
all 14903
imp 14904 89
imp 14905 89
imp 14900 14906
imp 14907 89
imp 14908 104
imp 14896 14909
all 14910
* 369 1204
s 14912
= 169 14913
imp 14914 89
all 14915
imp 14916 89
* 1 14913
+ 14918 17
= 1167 14919
imp 14920 89
all 14921
imp 14922 89
imp 14923 89
imp 14917 14924
imp 14925 89
= 7 14913
imp 14927 89
all 14928
imp 14929 89
+ 14918 5
= 1167 14931
imp 14932 89
all 14933
imp 14934 89
imp 14935 89
imp 14930 14936
imp 14937 89
imp 14938 104
imp 14926 14939
all 14940
all 14941
= 1196 533
imp 14943 89
all 14944
imp 14945 89
imp 14946 89
imp 531 14947
imp 14948 89
= 1196 688
imp 14950 89
all 14951
imp 14952 89
imp 14953 89
imp 687 14954
imp 14955 89
imp 14956 104
imp 14949 14957
all 14958
all 14959
all 14960
spec 701 794 2092
spec 14961 761 14962
spec 14942 435 14963
spec 14911 112 14964
spec 14881 1 14965
mp 14852 14966 2092
mp 14825 14967 2092
subst 14840 112 1 14968 2092
intro 14969
* 6 942
s 14971
= 169 14972
imp 14973 89
all 14974
imp 14975 89
* 1 14972
+ 14977 17
= 1083 14978
imp 14979 89
all 14980
imp 14981 89
imp 14982 89
imp 14976 14983
imp 14984 89
subst 10935 435 5 14810 10996
subst 14985 5 435 14986 2092
mp 14825 14970 14987
subst 14809 435 5 14810 14988
mp 14161 2092 14989
intro 14990
mp 14727 14794 14991
intro 14992
dne 14993
intro 14994
intro 14995
gen 14996
gen 14997
mp 14499 14725 14998
intro 14999
intro 15000
mp 14521 2092 2092
intro 15002
intro 15003
mp 14523 2092 15004
intro 15005
dne 15006
mp 14521 15001 15007
intro 15008
mp 14517 2092 2092
intro 15010
intro 15011
mp 14523 2092 15012
intro 15013
dne 15014
mp 14517 15009 15015
intro 15016
mp 14524 15017 2092
mp 14724 2092 15018
intro 15019
gen 15020
mp 14526 14717 15021
intro 15022
dne 15023
mp 14502 2092 15024
intro 15025
gen 15026
mp 14478 14495 15027
intro 15028
dne 15029
mp 14476 2092 15030
intro 15031
gen 15032
mp 14406 14465 15033
intro 15034
dne 15035
intro 15036
= 25 168
imp 15038 89
all 15039
imp 15040 89
imp 186 108
imp 15041 15042
spec 124 193 14659
spec 15043 17 15044
spec 102 1 2092
mp 102 15045 15046
mp 494 15047 2092
mp 350 15037 15048
intro 15049
intro 15050
gen 15051
mp 14426 14464 15052
mp 14409 14413 15053
intro 15054
intro 15055
intro 15056
gen 15057
gen 15058
gen 15059
gen 15060
mp 735 14396 15061
intro 15062
+ 541 5
= 15064 435
imp 15065 89
all 15066
imp 15067 89
imp 15068 89
imp 687 15069
imp 15070 89
+ 541 17
= 15072 435
imp 15073 89
all 15074
imp 15075 89
imp 15076 89
imp 531 15077
imp 15078 89
= 736 14504
imp 15080 89
all 15081
imp 15082 89
* 14504 1
+ 15084 112
= 15085 583
imp 15086 89
all 15087
imp 15088 89
imp 15089 89
imp 15083 15090
imp 15091 89
= 7 14504
imp 15093 89
all 15094
imp 15095 89
+ 15084 5
= 15097 583
imp 15098 89
all 15099
imp 15100 89
imp 15101 89
imp 15096 15102
imp 15103 89
imp 15104 5173
imp 15092 15105
* 14535 1
+ 15107 17
= 15108 590
imp 15109 89
all 15110
imp 15111 89
imp 15112 89
imp 14539 15113
imp 15114 89
= 7 14535
imp 15116 89
all 15117
imp 15118 89
+ 15107 5
= 15120 590
imp 15121 89
all 15122
imp 15123 89
imp 15124 89
imp 15119 15125
imp 15126 89
imp 15127 104
imp 15115 15128
all 15129
= 658 761
imp 15131 89
all 15132
imp 15133 89
imp 15134 89
imp 657 15135
imp 15136 89
= 375 761
imp 15138 89
all 15139
imp 15140 89
imp 15141 89
imp 373 15142
imp 15143 89
imp 15144 104
imp 15137 15145
all 15146
all 15147
spec 677 127 2092
spec 15148 252 15149
spec 15130 5 15150
spec 15106 1 15151
+ 14509 5
= 583 15153
imp 15154 89
all 15155
imp 15156 89
imp 15157 89
imp 15096 15158
imp 15159 89
imp 15160 15104
* 585 1
+ 15162 5
= 15163 590
imp 15164 89
all 15165
imp 15166 89
imp 15167 89
imp 589 15168
imp 15169 89
imp 599 15170
all 15171
= 761 259
imp 15173 89
all 15174
imp 15175 89
imp 15176 89
imp 257 15177
imp 15178 89
= 389 761
imp 15180 89
all 15181
imp 15182 89
imp 15183 89
imp 257 15184
imp 15185 89
imp 15179 15186
all 15187
all 15188
spec 682 127 2092
spec 15189 112 15190
spec 15172 17 15191
spec 15161 5 15192
mp 540 15193 2092
mp 15079 15152 15194
spec 15161 1 15192
mp 695 15196 2092
mp 15071 15195 15197
intro 15198
intro 15199
gen 15200
gen 15201
gen 15202
gen 15203
gen 15204
mp 702 15063 15205
intro 15206
mp 257 2092 2092
intro 15208
intro 15209
mp 265 2092 15210
intro 15211
dne 15212
mp 257 2092 15213
mp 263 2092 2092
intro 15215
intro 15216
mp 265 2092 15217
intro 15218
dne 15219
spec 15074 1 2092
* 499 5
+ 15222 17
= 15223 1
subst 11000 127 259 2092 11139
= 15223 42
= 541 532
spec 66 253 2092
spec 15227 1 15228
refl 389
law 15230
subst 15226 388 258 15229 15231
subst 15224 259 127 15225 15232
mp 390 15221 15233
intro 15234
mp 15076 2092 15235
intro 15236
gen 15237
mp 262 15220 15238
intro 15239
dne 15240
mp 393 15214 15241
intro 15242
intro 15243
gen 15244
gen 15245
gen 15246
gen 15247
mp 683 15207 15248
intro 15249
imp 644 89
all 15251
+ 639 17
= 640 15253
= 11115 14214
imp 15255 5851
spec 11123 17 11124
spec 15256 639 15257
+ 8305 127
= 15259 1
+ 7217 112
+ 8305 112
= 15261 15262
imp 350 5173
imp 121 15264
spec 214 5 2092
spec 15265 1 15266
= 736 634
imp 15268 89
all 15269
imp 15270 89
+ 1424 112
= 15272 583
+ 7217 127
= 15274 583
imp 15275 204
imp 15273 15276
imp 3997 15277
+ 1021 127
= 15279 590
+ 8708 435
= 15281 590
imp 15282 204
imp 15280 15283
imp 4133 15284
all 15285
= 2094 951
imp 15287 89
all 15288
imp 15289 89
+ 987 435
= 15291 761
+ 8548 17
= 15293 761
imp 15294 204
imp 15292 15295
imp 15290 15296
all 15297
all 15298
+ 952 112
= 15300 794
* 951 1
+ 15302 17
= 15303 794
imp 15304 204
imp 15301 15305
imp 4994 15306
all 15307
all 15308
all 15309
= 640 942
= 643 942
imp 15312 204
imp 15311 15313
imp 638 15314
all 15315
all 15316
all 15317
all 15318
spec 652 435 2092
spec 15319 127 15320
spec 15310 17 15321
spec 15299 112 15322
spec 15286 1 15323
spec 15278 5 15324
mp 15271 15325 2092
mp 644 15326 2092
mp 641 15327 2092
mp 108 15267 15328
= 15259 583
= 15261 583
imp 15331 350
imp 15330 15332
imp 4605 15333
+ 1021 435
= 15335 590
+ 8708 127
= 15337 590
imp 15338 204
imp 15336 15339
imp 4735 15340
all 15341
+ 987 583
= 15343 761
imp 15344 15295
imp 4868 15345
all 15346
all 15347
spec 15310 112 15321
spec 15348 17 15349
spec 15342 5 15350
spec 15334 1 15351
mp 638 15352 2092
mp 641 15353 2092
mp 644 15354 2092
mp 204 15329 15355
subst 5063 5 1 15356 5321
subst 3566 1 5 15357 3568
refl 15253
law 15359
subst 15263 5 1 15358 15360
= 1 15272
refl 643
law 15363
subst 15362 643 435 2092 15364
subst 10984 643 15253 15361 15365
subst 15260 435 15253 15366 2092
mp 15254 15258 15367
mp 4416 2092 15368
intro 15369
gen 15370
mp 15252 2092 15371
intro 15372
dne 15373
mp 37 2092 15374
intro 15375
gen 15376
mp 661 2092 15377
intro 15378
dne 15379
intro 15380
mp 669 2092 2092
intro 15382
intro 15383
mp 671 2092 15384
intro 15385
dne 15386
mp 669 15381 15387
intro 15388
mp 373 2092 2092
intro 15390
intro 15391
mp 671 2092 15392
intro 15393
dne 15394
mp 373 15389 15395
intro 15396
mp 672 15397 2092
intro 15398
mp 662 2092 2092
intro 15400
intro 15401
mp 664 2092 15402
intro 15403
dne 15404
mp 662 15399 15405
intro 15406
intro 12718
intro 15408
mp 664 2092 15409
intro 15410
dne 15411
mp 657 15407 15412
intro 15413
mp 665 15414 2092
intro 15415
intro 15416
gen 15417
gen 15418
gen 15419
gen 15420
mp 678 15250 15421
intro 15422
s 15259
+ 15424 1
= 15425 15259
imp 15426 89
all 15427
imp 15428 89
spec 181 640 2092
+ 15272 1
= 15431 15259
imp 15432 89
all 15433
imp 15434 89
= 15425 15272
imp 15436 89
all 15437
imp 15438 89
+ 8308 435
s 15440
+ 15441 1
+ 8304 127
= 15442 15443
imp 15444 89
all 15445
imp 15446 89
+ 15443 1
= 15448 5
imp 15449 89
all 15450
imp 15451 89
= 15442 5
imp 15453 89
all 15454
imp 15455 89
imp 15452 15456
imp 15447 15457
* 986 127
+ 15459 583
s 15460
+ 15461 1
= 15462 17
imp 15463 89
all 15464
imp 15465 89
= 15462 5
imp 15467 89
all 15468
imp 15469 89
imp 108 15470
imp 15466 15471
all 15472
s 640
spec 125 15474 2092
spec 15473 643 15475
spec 15458 640 15476
+ 8305 634
+ 15478 1
= 15479 15272
imp 15480 89
all 15481
imp 15482 89
= 15425 15478
imp 15484 89
all 15485
imp 15486 89
+ 8308 844
= 15442 15488
imp 15489 89
all 15490
imp 15491 89
+ 15488 1
= 15493 5
imp 15494 89
all 15495
imp 15496 89
imp 15497 15456
imp 15492 15498
+ 639 632
spec 15473 15500 15475
spec 15499 643 15501
+ 8305 632
+ 15503 1
= 15504 15478
imp 15505 89
all 15506
imp 15507 89
= 15425 15503
imp 15509 89
all 15510
imp 15511 89
+ 8308 634
= 15442 15513
imp 15514 89
all 15515
imp 15516 89
+ 15513 1
= 15518 5
imp 15519 89
all 15520
imp 15521 89
imp 15522 15456
imp 15517 15523
+ 639 369
spec 15473 15525 15475
spec 15524 15500 15526
= 15474 15525
= 15424 1
imp 15529 15456
spec 110 15474 2092
spec 15530 15525 15531
= 1 15503
addS 639 112
law 15534
refl 15525
law 15536
subst 15533 15525 15474 15535 15537
mp 15528 15532 15538
mp 15512 15527 15539
+ 8305 1
= 15541 8305
imp 15542 89
all 15543
imp 15544 89
+ 8308 1
= 15546 8308
imp 15547 89
all 15548
imp 15549 89
+ 8308 5
= 15518 15551
imp 15552 89
all 15553
imp 15554 89
imp 4433 15555
imp 15550 15556
+ 15459 1
= 15558 15459
imp 15559 89
all 15560
imp 15561 89
+ 15459 17
+ 15563 1
+ 15459 5
= 15564 15565
imp 15566 89
all 15567
imp 15568 89
imp 108 15569
imp 15562 15570
all 15571
+ 13543 1
= 15573 112
imp 15574 89
all 15575
imp 15576 89
+ 13543 17
+ 15578 1
= 15579 135
imp 15580 89
all 15581
imp 15582 89
imp 108 15583
imp 15577 15584
all 15585
all 15586
spec 144 639 2092
spec 15587 639 15588
spec 15572 369 15589
spec 15557 632 15590
spec 92 639 2092
mp 15545 15591 15592
mp 638 15593 2092
mp 15508 15540 15594
mp 15487 15502 15595
+ 1424 1
= 15597 15272
imp 15598 89
all 15599
imp 15600 89
= 15479 1424
imp 15602 89
all 15603
imp 15604 89
= 15493 8304
imp 15606 89
all 15607
imp 15608 89
+ 8304 1
= 15610 5
imp 15611 89
all 15612
imp 15613 89
imp 15614 15497
imp 15609 15615
+ 15459 986
+ 15617 1
= 15618 17
imp 15619 89
all 15620
imp 15621 89
= 15618 5
imp 15623 89
all 15624
imp 15625 89
imp 108 15626
imp 15622 15627
all 15628
spec 125 15500 2092
spec 15629 642 15630
spec 15616 643 15631
* 634 168
+ 15633 1
= 15634 1424
imp 15635 89
all 15636
imp 15637 89
= 15479 15633
imp 15639 89
all 15640
imp 15641 89
* 844 369
= 15493 15643
imp 15644 89
all 15645
imp 15646 89
+ 15643 1
= 15648 5
imp 15649 89
all 15650
imp 15651 89
imp 15652 15497
imp 15647 15653
* 632 6
spec 15629 15655 15630
spec 15654 642 15656
= 15500 15655
= 15478 1
imp 15659 15497
spec 110 15500 2092
spec 15660 15655 15661
= 1 15633
mulS 632 5
law 15664
refl 15655
law 15666
subst 15663 15655 15500 15665 15667
mp 15658 15662 15668
mp 15642 15657 15669
= 15648 1021
imp 15671 89
all 15672
imp 15673 89
imp 11667 15674
imp 11830 15675
= 1145 986
imp 15677 89
all 15678
imp 15679 89
+ 7220 1
= 15681 987
imp 15682 89
all 15683
imp 15684 89
imp 108 15685
imp 15680 15686
all 15687
* 951 17
+ 15689 1
= 15690 148
imp 15691 89
all 15692
imp 15693 89
imp 108 15694
imp 4165 15695
all 15696
all 15697
spec 157 632 2092
spec 15698 632 15699
spec 15688 6 15700
spec 15676 1 15701
mp 11826 15702 11864
mp 186 15703 2092
mp 15638 15670 15704
mp 15605 15632 15705
= 643 643
spec 15599 17 2092
mp 15707 15708 15364
intro 15709
mp 15601 15706 15710
mp 15483 15596 15711
mp 15439 15477 15712
= 643 640
= 15272 1
imp 15715 15452
spec 110 643 2092
spec 15716 640 15717
= 1 15259
refl 640
law 15720
subst 15719 640 435 2092 15721
subst 15715 435 640 15722 2092
mp 15714 15718 15723
mp 15435 15713 15724
mp 15429 15430 15725
intro 15726
mp 186 15727 12062
intro 15728
dne 15729
intro 15730
intro 15731
intro 15732
gen 15733
gen 15734
gen 15735
gen 15736
gen 15737
gen 15738
mp 653 15423 15739
intro 15740
imp 3566 89
spec 210 1 2092
spec 209 5 15743
imp 358 350
spec 206 5 2092
spec 15745 1 15746
mp 200 15747 2092
mp 204 15744 15748
imp 5173 121
spec 110 5 2092
spec 15750 1 15751
subst 3566 1 5 2092 3568
mp 104 15752 15753
mp 108 2092 15754
intro 15755
mp 15742 15749 15756
intro 15757
gen 15758
gen 15759
mp 631 15741 15760
intro 15761
+ 5 258
= 15763 127
spec 3656 258 2092
* 5 499
+ 17 15766
= 15767 1
= 25 42
spec 15 5 2092
spec 15769 258 15770
subst 15768 259 127 15225 15771
mp 15764 15765 15772
intro 15773
mp 3658 2092 15774
intro 15775
gen 15776
mp 262 15220 15777
intro 15778
dne 15779
intro 15780
gen 15781
gen 15782
gen 15783
gen 15784
mp 628 15762 15785
intro 15786
* 6 435
s 15788
* 15789 1
* 14504 17
s 15791
= 15790 15792
imp 15793 89
all 15794
imp 15795 89
imp 910 15796
all 15797
imp 15798 89
all 15799
imp 204 439
imp 315 15801
all 15802
* 6 583
s 15804
* 15805 1
* 13154 17
s 15807
= 15806 15808
imp 15809 89
all 15810
imp 15811 89
imp 494 15812
all 15813
imp 15814 89
all 15815
imp 15816 89
imp 15803 15817
imp 430 15818
spec 513 17 2092
spec 15819 5 15820
mp 564 15821 2092
mp 571 15822 2092
+ 14509 112
= 5 15824
imp 15825 89
all 15826
imp 15827 89
imp 15828 89
imp 15083 15829
imp 15830 89
imp 770 14161
imp 754 15832
all 15833
all 15834
imp 15835 89
imp 15831 15836
imp 15837 89
imp 15838 89
all 15839
imp 15840 89
s 15222
* 498 435
+ 15843 17
* 15842 15844
+ 435 15845
= 15846 533
imp 15847 89
all 15848
imp 15849 89
imp 15850 89
imp 531 15851
imp 15852 89
* 14535 112
s 15854
* 14534 590
+ 15856 127
* 15855 15857
+ 590 15858
= 15859 592
imp 15860 89
all 15861
imp 15862 89
imp 15863 89
imp 589 15864
imp 15865 89
imp 599 15866
imp 582 15867
all 15868
all 15869
imp 15870 89
imp 15853 15871
imp 15872 89
s 388
* 252 127
+ 15875 5
* 15874 15876
+ 127 15877
spec 15839 15878 2092
= 25 498
imp 15880 89
all 15881
imp 15882 89
imp 121 13377
spec 175 5 2092
spec 15884 252 15885
= 128 498
imp 15887 89
all 15888
imp 15889 89
imp 13961 121
imp 3895 15891
= 128 17
imp 15893 89
all 15894
imp 15895 89
imp 108 706
imp 15896 15897
all 15898
spec 125 5 2092
spec 15899 112 15900
spec 15892 252 15901
mp 3625 15902 2092
+ 13055 1
= 15904 498
imp 15905 89
all 15906
imp 15907 89
= 128 13055
imp 15909 89
all 15910
imp 15911 89
* 51 435
= 2648 15913
imp 15914 89
all 15915
imp 15916 89
+ 15913 1
= 15918 5
imp 15919 89
all 15920
imp 15921 89
imp 15922 13961
imp 15917 15923
= 1152 17
imp 15925 89
all 15926
imp 15927 89
imp 108 13968
imp 15928 15929
all 15930
spec 125 112 2092
spec 15931 8333 15932
spec 15924 252 15933
= 112 8333
imp 5963 13961
spec 110 112 2092
spec 15936 8333 15937
= 1 13055
spec 56 112 2092
refl 8333
law 15941
subst 15939 8333 112 15940 15942
mp 15935 15938 15943
mp 15912 15934 15944
= 15918 639
imp 15946 89
all 15947
imp 15948 89
imp 13961 15949
imp 7079 15950
= 302 634
imp 15952 89
all 15953
imp 15954 89
+ 8330 1
= 15956 1424
imp 15957 89
all 15958
imp 15959 89
imp 108 15960
imp 15955 15961
all 15962
= 15956 148
imp 15964 89
all 15965
imp 15966 89
imp 108 15967
imp 564 15968
all 15969
all 15970
spec 157 51 2092
spec 15971 168 15972
spec 15963 112 15973
spec 15951 112 15974
mp 7075 15975 7088
spec 92 112 2092
mp 5128 15976 15977
mp 15908 15945 15978
mp 15890 15903 15979
mp 15883 15886 15980
mp 531 2092 15981
* 1 15876
+ 15983 127
* 15984 253
+ 15985 5
= 15878 15986
spec 15848 15984 2092
s 541
* 15989 15844
+ 435 15990
* 1 15844
+ 15992 435
* 15993 499
+ 15994 17
= 15991 15995
s 15084
* 14503 583
+ 15998 5
* 15997 15999
+ 583 16000
* 1 15999
+ 16002 583
* 16003 14504
+ 16004 5
= 16001 16005
all 16006
s 15107
* 14534 17
+ 16009 5
* 16008 16010
+ 17 16011
* 1 16010
+ 16013 17
* 16014 14535
+ 16015 5
= 16012 16016
all 16017
all 16018
spec 526 252 2092
spec 16019 127 16020
spec 16007 5 16021
spec 15996 1 16022
mp 15987 15988 16023
intro 16024
mp 15850 15982 16025
intro 16026
mp 15853 2092 16027
= 15162 15858
imp 16029 89
all 16030
imp 16031 89
* 13703 1
= 16033 5
imp 16034 89
all 16035
imp 16036 89
+ 761 5
= 16038 13740
imp 16039 89
all 16040
imp 16041 89
imp 16042 89
imp 13739 16043
imp 16044 89
imp 16037 16045
imp 13747 16046
+ 15998 112
* 15792 16048
= 169 13749
imp 16050 89
all 16051
imp 16052 89
+ 13754 17
= 794 16054
imp 16055 89
all 16056
imp 16057 89
imp 16058 89
imp 16053 16059
imp 16060 89
* 13749 1
= 16062 5
imp 16063 89
all 16064
imp 16065 89
+ 794 5
= 16067 16054
imp 16068 89
all 16069
imp 16070 89
imp 16071 89
imp 16053 16072
imp 16073 89
imp 16066 16074
imp 16061 16075
all 16076
= 169 14288
imp 16078 89
all 16079
imp 16080 89
+ 14293 17
= 942 16082
imp 16083 89
all 16084
imp 16085 89
imp 16086 89
imp 16081 16087
imp 16088 89
* 14288 1
= 16090 5
imp 16091 89
all 16092
imp 16093 89
+ 942 5
= 16095 16082
imp 16096 89
all 16097
imp 16098 89
imp 16099 89
imp 16081 16100
imp 16101 89
imp 16094 16102
imp 16089 16103
all 16104
all 16105
= 1083 533
imp 16107 89
all 16108
imp 16109 89
imp 16110 89
imp 531 16111
imp 16112 89
+ 1083 5
= 16114 533
imp 16115 89
all 16116
imp 16117 89
imp 16118 89
imp 531 16119
imp 16120 89
imp 545 16121
imp 16113 16122
all 16123
all 16124
all 16125
spec 559 583 2092
spec 16126 435 16127
spec 16106 5 16128
spec 16077 1 16129
spec 16047 16049 16130
mp 599 16131 2092
= 15162 15855
imp 16133 89
all 16134
imp 16135 89
* 844 590
s 16137
* 16138 127
s 16139
= 16033 16140
imp 16141 89
all 16142
imp 16143 89
* 16140 5
= 16033 16145
imp 16146 89
all 16147
imp 16148 89
imp 16144 16149
= 16062 17
imp 16151 89
all 16152
imp 16153 89
= 16062 69
imp 16155 89
all 16156
imp 16157 89
imp 16154 16158
all 16159
spec 335 15789 2092
spec 16160 15792 16161
spec 16150 16048 16162
* 6 590
s 16164
* 16165 1
= 16166 16140
imp 16167 89
all 16168
imp 16169 89
imp 3115 16170
spec 16171 5 2092
mp 582 16172 2092
mp 16136 16163 16173
mp 16032 16132 16174
intro 16175
intro 16176
gen 16177
gen 16178
mp 15870 16028 16179
intro 16180
mp 15873 15879 16181
intro 16182
mp 15841 2092 16183
intro 16184
gen 16185
mp 15800 15823 16186
intro 16187
dne 16188
intro 16189
intro 16190
intro 16191
gen 16192
gen 16193
gen 16194
gen 16195
mp 623 15787 16196
intro 16197
mp 531 2092 2092
intro 16199
intro 16200
mp 539 2092 16201
intro 16202
dne 16203
mp 531 2092 16204
mp 537 2092 2092
intro 16206
intro 16207
mp 539 2092 16208
intro 16209
dne 16210
+ 583 17
= 16212 15824
imp 16213 89
all 16214
imp 16215 89
= 15084 17
imp 16217 89
all 16218
+ 14540 127
= 1514 16220
imp 16221 89
all 16222
imp 16223 89
* 8 14504
+ 16225 112
= 16212 16226
spec 16222 8 2092
* 18 14535
+ 16229 127
= 14214 16230
* 5 14504
+ 16232 112
subst 10822 583 16233 2092 10931
* 17 14535
+ 16235 127
+ 16236 1
= 16237 16230
* 14535 5
= 1 16239
refl 15084
law 16241
subst 16240 15084 17 2092 16242
subst 4444 17 15084 16243 4446
+ 16236 16239
= 16245 1
* 1 8977
+ 5988 112
+ 8978 16248
+ 5 16249
+ 9506 16250
+ 16247 16251
+ 1 16252
= 1 16230
= 16230 1
+ 8978 5988
+ 5 16256
+ 9506 16257
+ 16247 16258
+ 1 16259
+ 16260 112
+ 8998 5990
+ 17 16262
+ 6938 16263
+ 10213 16264
+ 5 16265
+ 16266 127
= 16267 1
+ 16259 112
+ 1 16269
+ 16265 127
+ 5 16271
= 16272 8
= 16271 1
+ 16258 112
+ 16247 16275
+ 16264 127
+ 10213 16277
+ 10213 1
= 16278 16279
= 16277 1
+ 16257 112
+ 9506 16282
+ 16263 127
+ 6938 16284
+ 6938 1
= 16285 16286
= 16284 1
+ 16256 112
+ 5 16289
+ 16262 127
+ 17 16291
= 16292 25
+ 16262 1
+ 5990 1
+ 8998 16295
= 16294 16296
+ 9135 5
+ 16298 1
+ 9135 8
= 16299 16300
all 16301
spec 23 8978 2092
spec 16302 5988 16303
spec 16297 112 16304
refl 16290
law 16306
subst 16293 16289 16249 16305 16307
+ 16263 1
+ 17 16294
= 16309 16310
+ 112 8
= 159 16312
all 16313
spec 23 5 2092
spec 16314 16256 16315
spec 16311 112 16316
subst 16288 16290 16250 16308 16317
refl 16283
law 16319
subst 16287 16282 16250 16318 16320
+ 16264 1
+ 6938 16309
= 16322 16323
+ 6940 5
+ 16325 1
+ 6940 8
= 16326 16327
all 16328
spec 23 9506 2092
spec 16329 16257 16330
spec 16324 112 16331
subst 16281 16283 16251 16321 16332
refl 16276
law 16334
subst 16280 16275 16251 16333 16335
+ 16265 1
+ 10213 16322
= 16337 16338
+ 10220 5
+ 16340 1
+ 10220 8
= 16341 16342
all 16343
spec 23 16247 2092
spec 16344 16258 16345
spec 16339 112 16346
subst 16274 16276 16252 16336 16347
refl 16270
law 16349
subst 16273 16269 16252 16348 16350
+ 16266 1
+ 5 16337
= 16352 16353
spec 23 1 2092
spec 22 16259 16355
spec 16354 112 16356
subst 16268 16270 16253 16351 16357
= 16230 11115
= 16229 1
+ 8977 435
+ 51 16361
* 13 16362
+ 5 17
+ 8969 583
+ 51 16365
* 16364 16366
= 16367 1
+ 16247 9506
+ 1 16369
+ 16370 16257
+ 10213 6938
+ 5 16372
+ 16373 16263
= 16374 1
+ 16369 16257
+ 1 16376
+ 16372 16263
+ 5 16378
= 16379 8
+ 16372 1
+ 10213 16286
= 16381 16382
spec 16344 9506 16345
spec 16383 16257 16384
refl 16377
law 16386
subst 16380 16376 16259 16385 16387
+ 16373 1
+ 5 16381
= 16389 16390
spec 22 16369 16355
spec 16391 16257 16392
subst 16375 16377 16260 16388 16393
* 1 16362
* 5 16362
+ 16395 16396
* 5 16366
* 17 16366
+ 16398 16399
= 16400 1
+ 16370 16396
+ 16373 16399
= 16403 16389
= 16399 1
* 5 16361
+ 5805 16406
* 17 51
* 17 16365
+ 16408 16409
= 16410 1
+ 5 16406
+ 17 16409
= 16413 25
+ 8969 1
* 17 16415
+ 8998 70
= 16416 16417
spec 10161 8977 10162
spec 16418 435 16419
refl 16412
law 16421
subst 16414 16406 16256 16420 16422
+ 1 16409
= 16410 16424
spec 53 5 2092
refl 16407
law 16427
subst 16425 5805 5 16426 16428
subst 16411 16412 16257 16423 16429
* 17 302
+ 16408 70
= 16431 16432
spec 10161 51 10162
spec 16433 16361 16434
subst 16405 16407 16257 16430 16435
refl 16402
law 16437
subst 16404 16396 16257 16436 16438
+ 1 16399
= 16400 16440
= 16398 1
* 1 16361
+ 52 16443
* 5 16365
+ 5805 16445
= 16446 1
+ 1 16443
+ 5 16445
= 16449 8
* 5 16415
+ 10213 59
= 16451 16452
spec 74 1 2092
spec 73 8977 16454
spec 16453 435 16455
refl 16448
law 16457
subst 16450 16443 16369 16456 16458
+ 1 16445
= 16446 16460
refl 16444
law 16462
subst 16461 52 1 5808 16463
subst 16447 16448 16370 16459 16464
* 5 302
+ 5805 59
= 16466 16467
spec 73 51 16454
spec 16468 16361 16469
subst 16442 16444 16370 16465 16470
refl 16397
law 16472
subst 16441 16395 16370 16471 16473
subst 16401 16402 16371 16439 16474
* 16364 1
+ 59 70
= 16476 16477
spec 80 1 2092
spec 79 5 16479
spec 16478 16362 16480
subst 16368 16397 16371 16475 16481
subst 16368 16371 16260 16394 16482
* 13 14504
* 16364 14535
= 16485 16476
= 14535 1
+ 16361 51
+ 16365 51
= 16489 1
+ 8977 8103
+ 8969 302
+ 51 16415
= 16492 16493
+ 9000 8
+ 9000 1
+ 5 16496
= 16495 16497
all 16498
spec 34 8977 2092
spec 16499 51 16500
spec 16494 435 16501
+ 8977 8132
+ 8969 7998
= 16504 16415
refl 16503
law 16506
subst 16505 8132 8103 8135 16507
+ 16365 1
+ 8969 1152
= 16509 16510
+ 9000 5
+ 16512 1
= 16513 16495
all 16514
spec 23 8977 2092
spec 16515 435 16516
spec 16511 51 16517
subst 16490 16503 16491 16508 16518
subst 16490 16491 16362 16502 16519
s 16361
= 1 16489
+ 16361 0
s 16523
+ 16365 0
s 16525
= 16526 193
add0 16361
law 16528
refl 16524
law 16530
subst 16527 16523 16361 16529 16531
addS 16361 0
law 16533
subst 16490 16524 16521 16532 16534
refl 16488
law 16536
subst 16522 16488 16521 16535 16537
= 14535 193
= 14534 1
+ 51 127
* 16541 435
* 8103 583
= 16543 1
+ 435 8977
spec 8133 8977 8134
+ 15913 8977
* 51 583
+ 16548 8969
+ 1 8969
= 16549 16550
spec 56 435 2092
refl 16547
law 16553
subst 16551 15913 435 16552 16554
= 10168 10170
spec 8394 127 8395
spec 16556 435 16557
subst 16544 16547 16545 16555 16558
subst 16544 16545 16361 16546 16559
= 14534 5981
= 634 1
+ 127 51
spec 10622 51 10623
= 1 8132
= 8132 1
s 5632
= 8139 193
add0 127
law 16569
refl 16567
law 16571
subst 16568 5632 127 16570 16572
addS 127 0
law 16574
subst 16566 16567 632 16573 16575
refl 16563
law 16577
subst 16565 16563 632 16576 16578
subst 16562 16563 16541 16564 16579
refl 14503
law 16581
subst 16561 632 16541 16580 16582
subst 16540 16542 16361 16560 16583
refl 14504
law 16585
subst 16539 14503 16361 16584 16586
subst 16487 16521 16488 16538 16587
subst 16487 16488 16362 16520 16588
refl 16484
law 16590
subst 16486 14504 16362 16589 16591
= 16229 14540
spec 15769 1 15770
refl 16225
law 16595
subst 16593 8 13 16594 16596
subst 16360 16484 16363 16592 16597
subst 16360 16363 16260 16483 16598
refl 16226
law 16600
subst 16359 16225 16260 16599 16601
subst 16255 16261 16253 16358 16602
subst 16254 16226 16253 16603 16601
+ 16250 16370
+ 5990 127
+ 8998 16606
+ 17 16607
+ 16608 16373
= 16609 1
+ 9506 16249
+ 16247 16611
+ 1 16612
+ 5 16613
+ 6938 16607
+ 10213 16615
+ 5 16616
+ 17 16617
= 16618 1
+ 5 16612
+ 1 16620
+ 17 16616
+ 5 16622
= 16623 8
= 16622 1
+ 5 16611
+ 16247 16626
+ 17 16615
+ 10213 16628
= 16629 16279
+ 17 16286
+ 6938 25
= 16631 16632
+ 5 113
= 16312 16634
all 16635
spec 34 5 2092
spec 16636 9506 16637
spec 16633 16249 16638
refl 16627
law 16640
subst 16630 16626 16251 16639 16641
+ 17 16279
+ 10213 25
= 16643 16644
spec 16636 16247 16637
spec 16645 16611 16646
subst 16625 16627 16252 16642 16647
refl 16621
law 16649
subst 16624 16620 16252 16648 16650
spec 16636 1 16637
spec 32 16612 16652
subst 16619 16621 16253 16651 16653
+ 16249 16370
+ 5 16655
+ 16607 16373
+ 17 16657
= 16658 25
= 16657 1
+ 9506 16248
+ 16247 16661
+ 1 16662
+ 8978 16663
+ 6938 16606
+ 10213 16665
+ 5 16666
+ 8998 16667
= 16668 1
+ 8978 16662
+ 1 16670
+ 8998 16666
+ 5 16672
= 16673 8
= 16672 1
+ 8978 16661
+ 16247 16676
+ 8998 16665
+ 10213 16678
= 16679 16279
+ 8998 16286
+ 8998 1
+ 6938 16682
= 16681 16683
+ 9135 1
+ 5 16685
= 16300 16686
all 16687
spec 34 8978 2092
spec 16688 9506 16689
spec 16684 16248 16690
refl 16677
law 16692
subst 16680 16676 16611 16691 16693
+ 8998 16279
+ 10213 16682
= 16695 16696
spec 16688 16247 16689
spec 16697 16661 16698
subst 16675 16677 16612 16694 16699
refl 16671
law 16701
subst 16674 16670 16612 16700 16702
+ 8998 8
+ 5 16682
= 16704 16705
spec 16688 1 16689
spec 16706 16662 16707
subst 16669 16671 16613 16703 16708
+ 16248 16370
+ 8978 16710
+ 16606 16373
+ 8998 16712
= 16713 16682
= 16712 1
+ 9506 112
+ 16247 16716
+ 1 16717
+ 5988 16718
+ 6938 127
+ 10213 16720
+ 5 16721
+ 5990 16722
= 16723 1
+ 5988 16717
+ 1 16725
+ 5990 16721
+ 5 16727
= 16728 8
= 16727 1
+ 5988 16716
+ 16247 16731
+ 5990 16720
+ 10213 16733
= 16734 16279
+ 5990 16286
+ 6938 16295
= 16736 16737
+ 8423 8
+ 5 8439
= 16739 16740
all 16741
spec 34 5988 2092
spec 16742 9506 16743
spec 16738 112 16744
refl 16732
law 16746
subst 16735 16731 16661 16745 16747
+ 5990 16279
+ 10213 16295
= 16749 16750
spec 16742 16247 16743
spec 16751 16716 16752
subst 16730 16732 16662 16748 16753
refl 16726
law 16755
subst 16729 16725 16662 16754 16756
+ 5990 8
+ 5 16295
= 16758 16759
spec 16742 1 16743
spec 16760 16717 16761
subst 16724 16726 16663 16757 16762
+ 112 16370
+ 5988 16764
+ 127 16373
+ 5990 16766
= 16767 16295
= 16766 1
+ 112 16369
+ 1 16770
+ 127 16372
+ 5 16772
= 16773 8
= 16772 1
+ 112 9506
+ 16247 16776
+ 127 6938
+ 10213 16778
= 16779 16279
= 128 11115
spec 15 112 2092
spec 16781 9506 16782
refl 16777
law 16784
subst 16780 16776 16716 16783 16785
+ 127 16279
+ 10213 128
= 16787 16788
+ 435 8
+ 5 2648
= 16790 16791
all 16792
spec 34 112 2092
spec 16793 16247 16794
spec 16789 9506 16795
subst 16775 16777 16717 16786 16796
refl 16771
law 16798
subst 16774 16770 16717 16797 16799
+ 5 128
= 8467 16801
spec 16793 1 16794
spec 16802 16369 16803
subst 16769 16771 16718 16800 16804
refl 16765
law 16806
subst 16768 16764 16718 16805 16807
+ 16606 1
+ 5990 128
= 16809 16810
+ 8423 5
+ 16812 1
= 16813 16739
all 16814
spec 23 5988 2092
spec 16815 112 16816
spec 16811 16370 16817
subst 16715 16765 16719 16808 16818
subst 16715 16719 16663 16763 16819
refl 16711
law 16821
subst 16714 16710 16663 16820 16822
+ 16607 1
+ 8998 16809
= 16824 16825
spec 16302 16248 16303
spec 16826 16370 16827
subst 16660 16711 16664 16823 16828
subst 16660 16664 16613 16709 16829
refl 16656
law 16831
subst 16659 16655 16613 16830 16832
+ 16608 1
+ 17 16824
= 16834 16835
spec 16314 16249 16315
spec 16836 16370 16837
subst 16610 16656 16614 16833 16838
subst 16610 16614 16253 16654 16839
+ 16250 15084
+ 16608 16239
= 16842 16834
= 16239 1
* 16362 1
* 16366 5
= 16846 1
* 16361 1
+ 55 16848
* 16365 5
+ 233 16850
= 16851 1
+ 1 16848
+ 5 16850
= 16854 8
= 16850 1
* 8977 1
+ 16857 9514
* 8969 5
+ 16859 6946
= 16860 1
+ 16247 9514
+ 10213 6946
= 16863 16279
refl 16862
law 16865
subst 16864 9514 9506 9519 16866
= 16860 10177
= 16859 1
* 127 9506
* 435 6938
= 16871 1
* 9555 435
* 5988 1
* 5 9514
= 16874 16875
spec 85 127 9511
spec 16876 435 16877
* 9477 435
* 6001 583
= 16880 5981
= 9514 9506
spec 66 127 2092
spec 16882 1 16883
refl 16879
law 16885
subst 16881 9477 9555 16884 16886
= 1 16880
spec 9893 1 9894
spec 9461 435 16889
subst 16888 16879 16870 16890 16886
subst 16872 16879 16873 16887 16891
subst 16872 16873 16247 16878 16892
* 127 9514
* 435 6946
= 16895 9514
refl 16894
law 16897
subst 16896 9514 9506 9519 16898
spec 10387 1 10388
subst 16869 16894 16870 16899 16900
subst 16869 16870 16247 16893 16901
refl 16858
law 16903
subst 16868 16857 16247 16902 16904
subst 16861 16862 16369 16867 16905
* 16365 1
+ 10385 5955
= 16907 16908
* 16512 1
+ 10411 59
= 16910 16911
all 16912
spec 80 8977 2092
spec 16913 435 16914
spec 16909 1 16915
subst 16856 16858 16369 16906 16916
refl 16853
law 16918
subst 16855 16848 16369 16917 16919
+ 1 16850
= 16851 16921
refl 16849
law 16923
subst 16922 55 1 10179 16924
subst 16852 16853 16370 16920 16925
* 16366 1
+ 55 16907
= 16927 16928
spec 8394 16361 8395
spec 16929 1 16930
subst 16847 16849 16370 16926 16931
= 16239 64
subst 16933 14504 16362 16589 16242
subst 16844 16845 16370 16932 16934
refl 16841
law 16936
subst 16843 15084 16370 16935 16937
+ 1 16239
= 16245 16939
= 16236 1
= 16236 11115
= 16235 1
= 16235 70
refl 16232
law 16945
subst 16944 14504 16362 16589 16946
subst 16943 16396 16257 16436 16947
refl 16233
law 16949
subst 16942 16232 16257 16948 16950
subst 16941 16282 16250 16318 16951
+ 16233 15084
refl 16953
law 16954
subst 16940 16233 16250 16952 16955
subst 16246 16841 16605 16938 16956
subst 16246 16605 16253 16840 16957
subst 16246 16253 16226 16604 16958
subst 16238 15084 17 16244 16959
subst 16231 16233 583 16234 16960
mp 16227 16228 16961
intro 16962
mp 16224 2092 16963
intro 16964
gen 16965
mp 16219 2092 16966
intro 16967
dne 16968
mp 16216 2092 16969
intro 16970
gen 16971
mp 536 16211 16972
intro 16973
dne 16974
mp 550 16205 16975
intro 16976
intro 16977
intro 16978
gen 16979
gen 16980
gen 16981
gen 16982
gen 16983
mp 560 16198 16984
intro 16985
+ 3034 17
* 737 16987
+ 112 16988
= 16989 1
* 1 5974
* 112 112
* 17 16992
* 1 16993
+ 17 5974
+ 5 16995
+ 16994 16996
+ 16991 16997
+ 8965 16998
+ 64 16999
* 5 16987
+ 17001 112
* 17002 632
+ 17003 17
= 1 17004
= 17004 1
+ 16994 16995
+ 16991 17007
+ 8965 17008
+ 64 17009
+ 17010 5
* 112 127
* 5 17012
* 127 127
* 112 17014
* 5 17015
+ 112 17012
+ 17016 17017
+ 17013 17018
+ 9011 17019
+ 5972 17020
+ 17021 17
= 17022 1
+ 17009 5
+ 64 17024
+ 17020 17
+ 5972 17026
= 17027 9730
= 17026 1
+ 17008 5
+ 8965 17030
+ 17019 17
+ 9011 17032
= 17033 9040
= 17032 1
+ 17007 5
+ 16991 17036
+ 17018 17
+ 17013 17038
+ 17013 1
= 17039 17040
= 17038 1
+ 16995 5
+ 16994 17043
+ 17017 17
+ 17016 17045
+ 17016 1
= 17046 17047
= 17045 1
+ 5 5974
+ 17 17050
+ 112 25
+ 17 113
= 17052 17053
all 16802
spec 34 17 2092
spec 17055 5 17056
spec 17054 5974 17057
+ 17 9708
+ 17012 17
+ 112 17060
= 17061 113
+ 17012 1
+ 1 17012
= 17063 17064
spec 15 5974 2092
spec 17065 5 17066
refl 17059
law 17068
subst 17062 9708 17050 17067 17069
+ 17017 1
+ 112 17063
= 17071 17072
spec 8469 5974 8470
spec 17073 5 17074
subst 17049 17059 17051 17070 17075
subst 17049 17051 16996 17058 17076
refl 17044
law 17078
subst 17048 17043 16996 17077 17079
+ 17018 1
+ 17016 17071
= 17081 17082
* 435 435
* 127 17084
* 17 17085
+ 17086 5
+ 17087 1
+ 17086 8
= 17088 17089
all 17090
spec 23 16994 2092
spec 17091 16995 17092
spec 17083 5 17093
subst 17042 17044 16997 17080 17094
refl 17037
law 17096
subst 17041 17036 16997 17095 17097
+ 17019 1
+ 17013 17081
= 17099 17100
* 17 8977
+ 17102 5
+ 17103 1
+ 17102 8
= 17104 17105
all 17106
spec 23 16991 2092
spec 17107 17007 17108
spec 17101 5 17109
subst 17035 17037 16998 17098 17110
refl 17031
law 17112
subst 17034 17030 16998 17111 17113
+ 17020 1
+ 9011 17099
= 17115 17116
spec 9416 17008 9417
spec 17117 5 17118
subst 17029 17031 16999 17114 17119
refl 17025
law 17121
subst 17028 17024 16999 17120 17122
+ 17021 1
+ 5972 17115
= 17124 17125
spec 10642 17009 10643
spec 17126 5 17127
subst 17023 17025 17000 17123 17128
= 17004 42
= 17003 1
+ 16991 17
+ 64 17132
+ 51 112
* 17133 17134
+ 17013 112
+ 5972 17136
* 17137 16541
= 17138 1
+ 64 8965
+ 17140 17008
+ 5972 9011
+ 17142 1
+ 5972 9040
= 17143 17144
spec 10642 8965 10643
spec 17145 17008 17146
* 64 17134
* 17132 17134
+ 17148 17149
* 5972 16541
* 17136 16541
+ 17151 17152
= 17153 1
+ 17140 17149
+ 17142 17152
= 17156 17143
= 17152 1
+ 16991 16994
+ 17159 16995
+ 17013 17016
+ 17161 1
+ 17013 17047
= 17162 17163
spec 17107 16994 17108
spec 17164 16995 17165
* 16991 17134
* 17 17134
+ 17167 17168
* 17013 16541
* 112 16541
+ 17170 17171
= 17172 1
+ 17159 17168
+ 17161 17171
= 17175 17162
= 17171 1
+ 16408 5974
* 112 51
+ 17179 17012
= 17180 17064
spec 53 17 2092
refl 17178
law 17183
subst 17181 16408 17 17182 17184
* 112 302
+ 17179 324
= 17186 17187
* 127 8
+ 12527 9477
= 17189 17190
all 17191
spec 74 17 2092
spec 17192 51 17193
spec 17188 112 17194
subst 17177 17178 16995 17185 17195
refl 17174
law 17197
subst 17176 17168 16995 17196 17198
+ 1 17171
= 17172 17200
= 17170 1
* 16991 51
* 16991 112
+ 17203 17204
* 17013 51
* 17013 127
+ 17206 17207
= 17208 1
+ 16991 17204
+ 17013 17207
= 17211 17040
= 17207 1
* 5974 112
* 1 17214
* 17012 127
* 5 17216
= 17217 59
* 17012 1
* 112 9477
= 17219 17220
* 12527 1
* 127 59
= 17222 17223
all 17224
spec 86 17 2092
spec 17225 112 17226
spec 17221 112 17227
refl 17215
law 17229
subst 17218 17214 16993 17228 17230
* 17013 1
* 5 17219
= 17232 17233
spec 85 5974 9511
spec 17234 112 17235
subst 17213 17215 16994 17231 17236
refl 17210
law 17238
subst 17212 17204 16994 17237 17239
+ 1 17207
= 17208 17241
spec 53 16991 2092
refl 17205
law 17244
subst 17242 17203 16991 17243 17245
subst 17209 17210 17159 17240 17246
* 17013 302
+ 17206 17232
= 17248 17249
* 17102 8
* 17102 5
* 17102 1
+ 17252 17253
= 17251 17254
all 17255
spec 74 16991 2092
spec 17256 51 17257
spec 17250 112 17258
subst 17202 17205 17159 17247 17259
refl 17169
law 17261
subst 17201 17167 17159 17260 17262
subst 17173 17174 17160 17199 17263
* 17136 1
+ 17232 324
= 17265 17266
* 17103 1
+ 17253 59
= 17268 17269
all 17270
spec 80 16991 2092
spec 17271 17 17272
spec 17267 17134 17273
subst 17158 17169 17160 17264 17274
subst 17158 17160 17008 17166 17275
refl 17155
law 17277
subst 17157 17149 17008 17276 17278
+ 1 17152
= 17153 17280
= 17151 1
* 64 51
+ 17283 9655
* 5972 51
+ 17285 9658
= 17286 1
+ 64 9655
+ 5972 9658
= 17289 9730
refl 17288
law 17291
subst 17290 9655 8965 9700 17292
+ 1 9658
= 17286 17294
spec 53 64 2092
refl 17284
law 17297
subst 17295 17283 64 17296 17298
subst 17287 17288 17140 17293 17299
* 5972 302
+ 17285 9696
= 17301 17302
spec 10602 51 10603
spec 17303 112 17304
subst 17282 17284 17140 17300 17305
refl 17150
law 17307
subst 17281 17148 17140 17306 17308
subst 17154 17155 17141 17279 17309
* 17137 1
+ 9696 17265
= 17311 17312
spec 9712 17132 9713
spec 17313 17134 17314
subst 17139 17150 17141 17310 17315
subst 17139 17141 17010 17147 17316
* 17133 369
* 17137 632
= 17319 17311
= 632 1
+ 112 51
spec 16781 51 16782
= 1 16563
= 16563 1
s 5551
= 16567 193
add0 112
law 17328
refl 17326
law 17330
subst 17327 5551 112 17329 17331
addS 112 0
law 17333
subst 17325 17326 369 17332 17334
refl 17322
law 17336
subst 17324 17322 369 17335 17337
subst 17321 17322 17134 17323 17338
refl 17318
law 17340
subst 17320 369 17134 17339 17341
* 1 632
= 17003 17343
= 17002 1
+ 64 16991
+ 17346 17
+ 5972 17013
+ 17348 1
+ 5972 17040
= 17349 17350
spec 10642 16991 10643
spec 17351 17 17352
= 17002 14214
= 17001 1
* 1 17050
* 5 25
+ 5972 59
= 17357 17358
spec 73 5 16454
spec 17359 5974 17360
= 17001 59
= 16987 1
= 16987 42
= 9477 9555
spec 66 112 2092
spec 17365 17 17366
refl 516
law 17368
subst 17364 419 5974 17367 17369
subst 17363 9708 17050 17067 17370
refl 519
law 17372
subst 17362 516 17050 17371 17373
subst 17355 17356 17346 17361 17374
refl 520
law 17376
subst 17354 519 17346 17375 17377
subst 17345 17347 17133 17353 17378
refl 521
law 17380
subst 17344 520 17133 17379 17381
subst 17131 17318 17135 17342 17382
subst 17131 17135 17010 17317 17383
refl 522
law 17385
subst 17130 521 17010 17384 17386
subst 17006 17011 17000 17129 17387
subst 17005 522 17000 17388 17386
+ 16994 17050
+ 16991 17390
+ 8965 17391
+ 64 17392
+ 17 17393
+ 17 17012
+ 17016 17395
+ 17013 17396
+ 9011 17397
+ 5972 17398
+ 112 17399
= 17400 1
+ 17 17392
+ 64 17402
+ 112 17398
+ 5972 17404
= 17405 9730
= 17404 1
+ 17 17391
+ 8965 17408
+ 112 17397
+ 9011 17410
= 17411 9040
= 17410 1
+ 17 17390
+ 16991 17414
+ 112 17396
+ 17013 17416
= 17417 17040
= 17416 1
+ 16994 17051
+ 112 17395
+ 17016 17421
= 17422 17047
refl 17420
law 17424
subst 17423 17051 16996 17058 17425
+ 112 17047
+ 17016 113
= 17427 17428
spec 17055 16994 17056
spec 17429 17050 17430
subst 17419 17420 16997 17426 17431
refl 17415
law 17433
subst 17418 17414 16997 17432 17434
+ 112 17040
+ 17013 113
= 17436 17437
spec 17055 16991 17056
spec 17438 17390 17439
subst 17413 17415 16998 17435 17440
refl 17409
law 17442
subst 17412 17408 16998 17441 17443
+ 112 9040
+ 9011 113
= 17445 17446
spec 17055 8965 17056
spec 17447 17391 17448
subst 17407 17409 16999 17444 17449
refl 17403
law 17451
subst 17406 17402 16999 17450 17452
+ 112 9730
+ 5972 113
= 17454 17455
spec 17055 64 17056
spec 17456 17392 17457
subst 17401 17403 17000 17453 17458
= 16989 113
= 16988 1
+ 1 6005
+ 51 17462
* 17463 17050
+ 5 8975
+ 51 17465
* 17466 17395
= 17467 1
+ 8965 17159
+ 64 17469
+ 17050 17470
+ 9011 17161
+ 5972 17472
+ 17395 17473
= 17474 1
+ 16994 5974
+ 16991 17476
+ 8965 17477
+ 64 17478
+ 5 17479
+ 17016 17012
+ 17013 17481
+ 9011 17482
+ 5972 17483
+ 17 17484
= 17485 1
+ 5 17478
+ 64 17487
+ 17 17483
+ 5972 17489
= 17490 9730
= 17489 1
+ 5 17477
+ 8965 17493
+ 17 17482
+ 9011 17495
= 17496 9040
= 17495 1
+ 5 17476
+ 16991 17499
+ 17 17481
+ 17013 17501
= 17502 17040
+ 17 17047
+ 17016 25
= 17504 17505
spec 16636 16994 16637
spec 17506 5974 17507
refl 17500
law 17509
subst 17503 17499 17390 17508 17510
+ 17 17040
+ 17013 25
= 17512 17513
spec 16636 16991 16637
spec 17514 17476 17515
subst 17498 17500 17391 17511 17516
refl 17494
law 17518
subst 17497 17493 17391 17517 17519
+ 17 9040
+ 9011 25
= 17521 17522
spec 16636 8965 16637
spec 17523 17477 17524
subst 17492 17494 17392 17520 17525
refl 17488
law 17527
subst 17491 17487 17392 17526 17528
+ 17 9730
+ 5972 25
= 17530 17531
spec 16636 64 16637
spec 17532 17478 17533
subst 17486 17488 17393 17529 17534
+ 5974 17470
+ 5 17536
+ 17012 17473
+ 17 17538
= 17539 25
= 17538 1
+ 5974 17469
+ 64 17542
+ 17012 17472
+ 5972 17544
= 17545 9730
= 17544 1
+ 5974 17159
+ 8965 17548
+ 17012 17161
+ 9011 17550
= 17551 9040
= 17550 1
+ 5974 16994
+ 16991 17554
+ 17012 17016
+ 17013 17556
= 17557 17040
spec 17065 16994 17066
refl 17555
law 17560
subst 17558 17554 17476 17559 17561
+ 17012 17040
+ 17013 17063
= 17563 17564
+ 8977 8
+ 8977 1
+ 5 17567
= 17566 17568
all 17569
spec 34 5974 2092
spec 17570 16991 17571
spec 17565 16994 17572
subst 17553 17555 17477 17562 17573
refl 17549
law 17575
subst 17552 17548 17477 17574 17576
+ 17012 9040
+ 9011 17063
= 17578 17579
spec 17570 8965 17571
spec 17580 17159 17581
subst 17547 17549 17478 17577 17582
refl 17543
law 17584
subst 17546 17542 17478 17583 17585
+ 17012 9730
+ 5972 17063
= 17587 17588
spec 17570 64 17571
spec 17589 17469 17590
subst 17541 17543 17479 17586 17591
refl 17537
law 17593
subst 17540 17536 17479 17592 17594
+ 17395 1
+ 17 17063
= 17596 17597
spec 16314 5974 16315
spec 17598 17470 17599
subst 17475 17537 17480 17595 17600
subst 17475 17480 17393 17535 17601
* 51 17050
* 17462 17050
+ 17603 17604
* 51 17395
* 17465 17395
+ 17606 17607
= 17608 1
+ 17050 17604
+ 17395 17607
= 17611 17596
= 17607 1
+ 8965 16994
+ 17346 17614
+ 9011 17016
+ 17348 17616
= 17617 1
+ 16991 17614
+ 64 17619
+ 17013 17616
+ 5972 17621
= 17622 9730
+ 17013 9040
+ 9011 17040
= 17624 17625
+ 17102 1
+ 5 17627
= 17105 17628
all 17629
spec 34 16991 2092
spec 17630 8965 17631
spec 17626 16994 17632
refl 17620
law 17634
subst 17623 17619 17469 17633 17635
spec 17351 17614 17352
subst 17618 17620 17470 17636 17637
* 6005 17050
+ 17356 17639
* 5 17395
* 8975 17395
+ 17641 17642
= 17643 1
+ 17346 17639
+ 17348 17642
= 17646 17349
= 17642 1
* 6005 5
* 6005 5974
+ 17649 17650
* 8975 17
* 8975 17012
+ 17652 17653
= 17654 1
+ 8965 17650
+ 9011 17653
= 17657 9040
= 17653 1
* 112 5974
* 1 17660
* 127 17012
* 5 17662
= 17663 59
= 17662 1
* 419 112
* 3034 127
= 17667 9555
refl 17666
law 17669
subst 17668 419 5974 17367 17670
= 1 17667
* 3034 1
* 127 324
= 17673 17674
spec 9462 17 9463
spec 17675 112 17676
subst 17672 17666 17660 17677 17670
subst 17665 17666 17214 17671 17678
subst 17665 17214 16993 17228 17679
refl 17661
law 17681
subst 17664 17660 16993 17680 17682
* 8975 1
* 5 9477
= 17684 17685
spec 85 112 9511
spec 17686 5974 17687
subst 17659 17661 16994 17683 17688
refl 17656
law 17690
subst 17658 17650 16994 17689 17691
+ 1 17653
= 17654 17693
= 17652 1
* 1 148
* 5 146
= 17697 59
spec 17365 5 17366
refl 17696
law 17700
subst 17698 148 8964 17699 17701
spec 17686 5 17687
subst 17695 17696 8965 17702 17703
refl 17651
law 17705
subst 17694 17649 8965 17704 17706
subst 17655 17656 17614 17692 17707
* 8975 25
+ 17652 17684
= 17709 17710
* 5967 8
* 5967 5
* 5967 1
+ 17713 17714
= 17712 17715
all 17716
spec 74 6005 2092
spec 17717 5 17718
spec 17711 5974 17719
subst 17648 17651 17614 17708 17720
refl 17645
law 17722
subst 17647 17639 17614 17721 17723
+ 1 17642
= 17643 17725
refl 17640
law 17727
subst 17726 17356 17346 17361 17728
subst 17644 17645 17615 17724 17729
* 17465 1
+ 59 17684
= 17731 17732
spec 79 6005 16479
spec 17733 17050 17734
subst 17613 17640 17615 17730 17735
subst 17613 17615 17470 17638 17736
refl 17610
law 17738
subst 17612 17604 17470 17737 17739
+ 1 17607
= 17608 17741
= 17606 1
* 51 5974
+ 233 17744
* 51 17012
+ 8330 17746
= 17747 1
+ 5 17744
+ 17 17746
= 17750 25
spec 56 5974 2092
refl 17749
law 17753
subst 17751 17744 5974 17752 17754
+ 1 17746
= 17747 17756
refl 17745
law 17758
subst 17757 233 5 9799 17759
subst 17748 17749 17050 17755 17760
* 51 25
+ 8330 55
= 17762 17763
spec 9632 5 9633
spec 17764 5974 17765
subst 17743 17745 17050 17761 17766
refl 17605
law 17768
subst 17742 17603 17050 17767 17769
subst 17609 17610 17471 17740 17770
* 17466 1
+ 55 17731
= 17772 17773
spec 8394 17462 8395
spec 17774 17050 17775
subst 17468 17605 17471 17771 17776
subst 17468 17471 17393 17602 17777
* 17463 516
* 17466 16987
= 17780 17772
refl 17779
law 17782
subst 17781 516 17050 17371 17783
* 1 16987
= 16988 17785
= 737 1
+ 17462 51
+ 17465 51
= 17789 1
+ 51 6005
+ 1 17791
+ 5 302
= 17793 8030
spec 34 1 2092
spec 33 51 17795
spec 17794 6005 17796
+ 6005 51
+ 1 17798
+ 8975 51
+ 5 17800
= 17801 8
+ 8975 1
+ 1 8975
= 17803 17804
spec 15 6005 2092
spec 17805 51 17806
refl 17799
law 17808
subst 17802 17798 17791 17807 17809
+ 17465 1
+ 5 17803
= 17811 17812
spec 22 6005 16355
spec 17813 51 17814
subst 17790 17799 17792 17810 17815
subst 17790 17792 17463 17797 17816
s 17462
= 1 17789
+ 17462 0
s 17820
+ 17465 0
s 17822
= 17823 193
add0 17462
law 17825
refl 17821
law 17827
subst 17824 17820 17462 17826 17828
addS 17462 0
law 17830
subst 17790 17821 17818 17829 17831
refl 17788
law 17833
subst 17819 17788 17818 17832 17834
= 737 193
= 639 1
* 17134 1
* 16541 5
= 17839 1
+ 55 324
+ 233 12527
= 17842 1
+ 1 324
+ 5 12527
= 17845 8
spec 17365 1 17366
refl 17844
law 17848
subst 17846 324 6005 17847 17849
+ 1 12527
= 17842 17851
refl 17841
law 17853
subst 17852 55 1 10179 17854
subst 17843 17844 17462 17850 17855
* 16541 1
+ 55 9477
= 17857 17858
spec 8394 112 8395
spec 17859 1 17860
subst 17840 17841 17462 17856 17861
= 639 64
refl 374
law 17864
subst 17863 369 17134 17339 17865
subst 17837 17838 17462 17862 17866
refl 515
law 17868
subst 17836 374 17462 17867 17869
subst 17787 17818 17788 17835 17870
subst 17787 17788 17463 17817 17871
refl 517
law 17873
subst 17786 515 17463 17872 17874
subst 17461 17779 17464 17784 17875
subst 17461 17464 17393 17778 17876
refl 518
law 17878
subst 17460 517 17393 17877 17879
subst 16990 17394 17000 17459 17880
subst 16990 17000 522 17389 17881
gen 17882
gen 17883
gen 17884
gen 17885
mp 527 16986 17886
intro 17887
imp 494 15796
all 17889
imp 17890 89
all 17891
imp 17892 89
imp 204 17893
all 17894
spec 17894 1 2092
spec 92 1 2092
mp 92 17896 17897
intro 17898
imp 373 15796
all 17900
imp 17901 89
all 17902
imp 17903 89
imp 450 17904
imp 17894 17905
all 17906
imp 1278 505
all 17908
imp 17909 89
all 17910
imp 17911 89
imp 97 17912
ind 17894
* 6 112
s 17915
* 17916 1
* 253 0
s 17918
= 17917 17919
imp 17920 89
all 17921
imp 17922 89
imp 1278 17923
all 17924
spec 17910 0 2092
spec 181 1 2092
imp 97 186
imp 251 17928
all 12487
spec 125 193 2092
spec 17930 0 17931
spec 17929 1 17932
mp 1278 17933 2092
mp 97 17934 3530
mp 180 17927 17935
intro 17936
dne 17937
intro 17938
gen 17939
mp 17925 17926 17940
intro 17941
intro 17942
mp 17913 17914 17943
spec 15043 5 15044
mp 102 17945 15046
mp 450 17946 2092
mp 204 2092 17947
* 14535 17
s 17949
= 15806 17950
imp 17951 89
all 17952
imp 17953 89
imp 5335 17954
all 17955
imp 17956 89
all 17957
imp 17958 89
* 455 5
= 17960 15997
imp 17961 89
all 17962
imp 17963 89
imp 17964 89
all 17965
* 585 5
= 17967 16008
imp 17968 89
all 17969
imp 17970 89
imp 17971 89
all 17972
imp 17973 89
imp 910 17974
imp 5128 17975
imp 14533 17976
imp 3111 17977
imp 14099 14583
imp 315 17979
all 17980
* 756 5
s 16033
= 17982 17983
imp 17984 89
all 17985
imp 17986 89
imp 17987 89
all 17988
imp 17989 89
imp 450 17990
imp 3658 17991
imp 17981 17992
imp 14579 17993
all 17994
= 302 590
imp 17996 89
all 17997
imp 17998 89
= 59 761
imp 18000 89
all 18001
imp 18002 89
imp 434 18003
imp 315 18004
all 18005
* 789 5
* 13823 1
s 18008
= 18007 18009
imp 18010 89
all 18011
imp 18012 89
imp 18013 89
all 18014
imp 18015 89
imp 450 18016
imp 446 18017
imp 18006 18018
imp 17999 18019
all 18020
all 18021
spec 471 112 2092
spec 18022 17 18023
spec 17995 17 18024
spec 17978 5 18025
mp 430 18026 2092
mp 442 18027 2092
spec 92 17 2092
mp 5072 18028 18029
mp 811 18030 2092
* 16138 17
s 18032
= 16166 18033
imp 18034 89
all 18035
imp 18036 89
imp 12702 18037
all 18038
imp 18039 89
all 18040
imp 18041 89
= 7 844
imp 18043 89
all 18044
imp 18045 89
* 14796 1
* 14827 17
s 18048
= 18047 18049
imp 18050 89
all 18051
imp 18052 89
imp 18046 18053
all 18054
imp 18055 89
all 18056
imp 18057 89
* 127 18033
+ 18059 17
* 16138 18060
s 18061
= 16166 18062
imp 18063 89
all 18064
imp 18065 89
imp 12702 18066
all 18067
* 17 15997
+ 18069 1
spec 18056 18070 2092
* 789 1
= 18072 5
imp 18073 89
all 18074
imp 18075 89
s 16239
* 15855 18077
* 112 18077
+ 18079 5
* 14535 18080
s 18081
= 1 18062
* 16138 1
s 18084
* 127 18085
+ 18086 1
* 16138 18087
s 18088
* 16140 18085
= 18089 18090
* 14827 1
s 18092
* 5 18093
+ 18094 1
* 14827 18095
s 18096
* 14827 5
s 18098
* 18099 18093
= 18097 18100
all 18101
spec 482 14535 2092
spec 18102 112 18103
spec 18091 5 18104
refl 18082
law 18106
subst 18083 18082 18078 18105 18107
imp 3883 89
* 16140 18033
= 16166 18110
imp 18111 89
all 18112
imp 18113 89
* 14827 435
s 18115
= 18072 18116
imp 18117 89
all 18118
imp 18119 89
* 18116 5
= 18072 18121
imp 18122 89
all 18123
imp 18124 89
imp 18120 18125
= 16090 17
imp 18127 89
all 18128
imp 18129 89
= 16090 69
imp 18131 89
all 18132
imp 18133 89
imp 18130 18134
all 18135
* 193 583
s 18137
spec 335 18138 2092
spec 18136 15855 18139
spec 18126 18077 18140
= 18047 18116
imp 18142 89
all 18143
imp 18144 89
imp 3115 18145
spec 18146 1 2092
spec 209 127 15743
spec 338 1 2092
spec 337 127 18149
mp 12702 18150 2092
mp 4438 18148 18151
mp 18109 18152 2092
mp 3212 18147 18153
mp 16170 18141 18154
mp 18114 2092 18155
intro 18156
* 14827 112
s 18158
* 18116 18159
= 18047 18160
imp 18161 89
all 18162
imp 18163 89
subst 3566 1 127 2092 3568
* 844 761
s 18166
* 18167 1
= 18168 5
imp 18169 89
all 18170
imp 18171 89
* 18077 15855
= 1 18110
* 16140 1
* 1 16140
= 18175 18176
spec 66 15855 2092
spec 18177 18077 18178
refl 18078
law 18180
subst 18174 18078 18173 18179 18181
* 13793 1
= 18183 18033
imp 18184 89
all 18185
imp 18186 89
= 18168 18159
imp 18188 89
all 18189
imp 18190 89
* 18159 5
= 18168 18192
imp 18193 89
all 18194
imp 18195 89
imp 18191 18196
* 986 794
s 18198
* 18199 1
= 18200 17
imp 18201 89
all 18202
imp 18203 89
= 18200 69
imp 18205 89
all 18206
imp 18207 89
imp 18204 18208
all 18209
spec 335 13764 2092
spec 18210 18077 18211
spec 18197 15855 18212
* 13764 17
= 18214 18077
spec 18185 17 2092
mp 18215 18216 2092
intro 18217
mp 18187 18213 18218
subst 18172 18173 18078 18182 18219
subst 18164 127 1 18165 18220
mp 18114 2092 18221
intro 18222
mp 18109 18157 18223
intro 18224
dne 18225
subst 18076 18078 18082 18108 18226
intro 18227
gen 18228
mp 18068 18071 18229
intro 18230
mp 18058 2092 18231
intro 18232
gen 18233
mp 17963 2092 18234
intro 18235
dne 18236
mp 18042 2092 18237
intro 18238
gen 18239
mp 17966 18031 18240
intro 18241
dne 18242
mp 17959 2092 18243
intro 18244
gen 18245
mp 17892 17948 18246
intro 18247
dne 18248
intro 18249
intro 18250
gen 18251
mp 17907 17944 18252
mp 17895 17899 18253
intro 18254
intro 18255
gen 18256
gen 18257
mp 514 17888 18258
intro 18259
s 148
* 17 18261
+ 18262 5
* 112 18263
s 18264
= 18265 1
* 17 17
* 5 18267
* 1 18268
+ 9741 5972
+ 18269 18270
+ 51 18271
s 419
* 18273 18261
= 1 18274
= 18274 1
+ 51 5972
+ 51 9741
* 18277 18278
+ 51 5974
+ 51 8964
* 18280 18281
= 18282 1
+ 18269 5972
+ 18278 18284
* 5 16993
+ 18286 5974
+ 18281 18287
= 18288 1
+ 9741 18284
+ 51 18290
+ 8964 18287
+ 51 18292
= 18293 302
+ 18286 1
+ 8964 18295
+ 8964 1
+ 18286 18297
= 18296 18298
+ 9010 8
+ 9010 1
+ 5 18301
= 18300 18302
all 18303
spec 34 9741 2092
spec 18304 18269 18305
spec 18299 5972 18306
refl 18291
law 18308
subst 18294 18290 18271 18307 18309
+ 18281 1
+ 51 18297
= 18311 18312
spec 8032 9741 8033
spec 18313 18284 18314
subst 18289 18291 18272 18310 18315
* 51 18278
* 5972 18278
+ 18317 18318
* 51 18281
* 5974 18281
+ 18320 18321
= 18322 1
+ 18278 18318
+ 18281 18321
= 18325 18311
= 18321 1
+ 5972 18269
+ 5974 1
+ 1 5974
= 18329 18330
spec 15 5972 2092
spec 18331 18269 18332
* 5972 9741
+ 17285 18334
* 5974 51
* 5974 8964
+ 18336 18337
= 18338 1
+ 5972 18334
+ 5974 18337
= 18341 18329
= 18337 1
* 1 18267
* 5 18344
* 5 16992
* 17 18346
= 18347 1
* 64 18267
spec 9698 18267 9699
* 59 18267
* 69 16992
* 1 16992
= 18352 18353
refl 18351
law 18355
subst 18354 59 64 9744 18356
= 1 18352
spec 84 18267 9749
subst 18358 18351 18345 18359 18356
subst 18348 18351 18349 18357 18360
subst 18348 18349 18269 18350 18361
* 17 9741
* 5 18363
* 112 8964
* 17 18365
= 18366 70
= 18365 1
* 9741 17
* 8964 1
* 5 324
= 18370 18371
spec 85 17 9511
spec 18372 17 18373
* 70 17
* 148 112
= 18376 6005
spec 6028 1 6029
refl 18375
law 18379
subst 18377 70 9741 18378 18380
= 1 18376
spec 17225 1 17226
spec 5996 17 18383
subst 18382 18375 18363 18384 18380
subst 18368 18375 18369 18381 18385
subst 18368 18369 18344 18374 18386
refl 18364
law 18388
subst 18367 18363 18344 18387 18389
spec 6039 9741 6040
subst 18343 18364 18345 18390 18391
subst 18343 18345 18269 18362 18392
refl 18340
law 18394
subst 18342 18334 18269 18393 18395
+ 1 18337
= 18338 18397
spec 53 5972 2092
refl 18335
law 18400
subst 18398 17285 5972 18399 18401
subst 18339 18340 18328 18396 18402
* 5974 302
+ 18336 6037
= 18404 18405
* 17012 8
* 17012 5
+ 18408 17219
= 18407 18409
all 18410
spec 74 5972 2092
spec 18411 51 18412
spec 18406 9741 18413
subst 18327 18335 18328 18403 18414
subst 18327 18328 18284 18333 18415
refl 18324
law 18417
subst 18326 18318 18284 18416 18418
+ 1 18321
= 18322 18420
= 18320 1
* 51 51
* 51 9741
+ 18423 18424
* 51 8964
+ 18423 18426
= 18427 1
+ 51 18424
+ 51 18426
= 18430 302
spec 56 9741 2092
refl 18429
law 18433
subst 18431 18424 9741 18432 18434
+ 1 18426
= 18427 18436
spec 56 51 2092
refl 18425
law 18439
subst 18437 18423 51 18438 18440
subst 18428 18429 18278 18435 18441
* 51 302
+ 18423 55
= 18443 18444
spec 9632 51 9633
spec 18445 9741 18446
subst 18422 18425 18278 18442 18447
refl 18319
law 18449
subst 18421 18317 18278 18448 18450
subst 18323 18324 18285 18419 18451
* 18280 1
+ 55 6037
= 18453 18454
spec 8394 5972 8395
spec 18455 18278 18456
subst 18283 18319 18285 18452 18457
subst 18283 18285 18272 18316 18458
* 18277 473
* 18280 18261
= 18461 18453
= 18261 1
+ 9741 51
+ 1 8964
= 18297 18465
spec 15 9741 2092
spec 18466 51 18467
s 9741
+ 8964 51
= 1 18470
= 18470 1
+ 9741 0
s 18473
+ 8964 0
s 18475
= 18476 193
add0 9741
law 18478
refl 18474
law 18480
subst 18477 18473 9741 18479 18481
addS 9741 0
law 18483
subst 18472 18474 18469 18482 18484
refl 18464
law 18486
subst 18471 18464 18469 18485 18487
= 18261 193
refl 473
law 18490
subst 18489 70 9741 18378 18491
subst 18463 18469 18464 18488 18492
subst 18463 18464 18278 18468 18493
refl 18460
law 18495
subst 18462 473 18278 18494 18496
* 1 18261
= 18274 18498
= 18273 1
+ 5972 51
spec 18331 51 18332
s 5972
+ 5974 51
= 1 18504
= 18504 1
+ 5972 0
s 18507
+ 5974 0
s 18509
= 18510 193
add0 5972
law 18512
refl 18508
law 18514
subst 18511 18507 5972 18513 18515
addS 5972 0
law 18517
subst 18506 18508 18503 18516 18518
refl 18501
law 18520
subst 18505 18501 18503 18519 18521
= 18273 193
refl 478
law 18524
subst 18523 69 5972 6030 18525
subst 18500 18503 18501 18522 18526
subst 18500 18501 18277 18502 18527
refl 479
law 18529
subst 18499 478 18277 18528 18530
subst 18276 18460 18279 18497 18531
subst 18276 18279 18272 18459 18532
subst 18275 479 18272 18533 18530
+ 18271 51
+ 8964 5974
+ 18286 18536
+ 18537 51
= 18538 1
+ 51 18270
+ 18269 18540
+ 18286 302
+ 51 18295
= 18542 18543
* 17 17015
+ 18545 8
+ 18545 1
+ 5 18547
= 18546 18548
all 18549
spec 34 18269 2092
spec 18550 51 18551
spec 18544 18270 18552
+ 18270 51
+ 18269 18554
+ 18536 51
+ 18286 18556
= 18557 18295
= 18556 1
+ 9741 18277
+ 8964 302
= 18561 18312
spec 18304 51 18305
spec 18562 5972 18563
+ 9741 18501
+ 8964 18504
= 18566 18297
refl 18565
law 18568
subst 18567 18501 18277 18502 18569
+ 18536 1
+ 8964 18329
= 18571 18572
+ 9010 5
+ 18574 1
= 18575 18300
all 18576
spec 23 9741 2092
spec 18577 5972 18578
spec 18573 51 18579
subst 18559 18565 18560 18570 18580
subst 18559 18560 18540 18564 18581
refl 18555
law 18583
subst 18558 18554 18540 18582 18584
+ 18537 1
+ 18286 18571
= 18586 18587
+ 18545 5
+ 18589 1
= 18590 18546
all 18591
spec 23 18269 2092
spec 18592 18270 18593
spec 18588 51 18594
subst 18539 18555 18541 18585 18595
subst 18539 18541 18272 18553 18596
s 18271
= 1 18538
+ 18271 0
s 18600
+ 18537 0
s 18602
= 18603 193
add0 18271
law 18605
refl 18601
law 18607
subst 18604 18600 18271 18606 18608
addS 18271 0
law 18610
subst 18539 18601 18598 18609 18611
refl 18535
law 18613
subst 18599 18535 18598 18612 18614
= 18265 193
= 18264 1
* 1 5972
+ 18618 5
+ 1 18619
* 17 18620
* 5 5974
+ 18622 17
+ 5 18623
* 112 18624
= 18625 1
* 17 18619
+ 70 18627
* 112 18623
+ 148 18629
= 18630 1
+ 9741 18627
+ 8964 18629
= 18633 18297
= 18629 1
* 17 18618
+ 18636 69
* 112 18622
+ 18638 419
= 18639 1
+ 18269 69
+ 18286 419
= 18642 18295
refl 18641
law 18644
subst 18643 69 5972 6030 18645
+ 1 419
= 18639 18647
= 18638 1
* 17 5972
* 1 18650
* 5 17660
= 18652 59
= 17660 1
* 5972 17
spec 6039 17 6040
* 69 17
= 17666 6005
refl 18657
law 18659
subst 18658 69 5972 6030 18660
= 1 17666
* 419 1
* 112 70
= 18663 18664
spec 17225 5 17226
spec 18665 17 18666
subst 18662 18657 18650 18667 18660
subst 18654 18657 18655 18661 18668
subst 18654 18655 18268 18656 18669
refl 18651
law 18671
subst 18653 18650 18268 18670 18672
* 9741 5972
spec 18372 5972 18373
* 70 5972
* 148 5974
= 18677 16991
refl 18676
law 18679
subst 18678 70 9741 18378 18680
= 1 18677
spec 5996 5972 18383
subst 18682 18676 18636 18683 18680
subst 18649 18676 18674 18681 18684
subst 18649 18674 18651 18675 18685
subst 18649 18651 18269 18673 18686
refl 18637
law 18688
subst 18648 18636 18269 18687 18689
subst 18640 18641 18284 18646 18690
+ 18622 1
* 112 18692
+ 18638 324
= 18693 18694
spec 17192 18618 17193
spec 18695 5 18696
subst 18635 18637 18284 18691 18697
refl 18632
law 18699
subst 18634 18627 18284 18698 18700
+ 1 18629
= 18630 18702
refl 18628
law 18704
subst 18703 70 9741 18378 18705
subst 18631 18632 18290 18701 18706
spec 17192 1 17193
spec 10160 18619 18708
subst 18626 18628 18290 18707 18709
subst 18626 18290 18271 18307 18710
= 18264 324
= 18263 1
+ 18619 1
+ 18623 5
= 18715 1
+ 18618 13
+ 18622 8
+ 5 18692
= 18718 18719
* 17 17012
+ 18721 8
+ 18721 1
+ 5 18723
= 18722 18724
all 18725
spec 34 18618 2092
spec 18726 1 18727
spec 18720 5 18728
+ 18618 8
+ 18622 18
= 18731 18692
refl 18730
law 18733
subst 18732 8 13 16594 18734
+ 18623 1
+ 18622 25
= 18736 18737
+ 18721 5
+ 18739 1
= 18740 18722
all 18741
spec 23 18618 2092
spec 18742 5 18743
spec 18738 1 18744
subst 18716 18730 18717 18735 18745
subst 18716 18717 18620 18729 18746
= 18263 13
= 18262 1
* 5 18278
* 17 18281
= 18751 1
+ 5 18618
spec 15769 18618 15770
* 5 9741
+ 5805 18755
* 17 8964
+ 16408 18757
= 18758 1
+ 5 18755
+ 17 18757
= 18761 25
= 18757 1
* 64 17
spec 9698 17 9699
* 59 17
* 69 112
= 18767 6005
refl 18766
law 18769
subst 18768 59 64 9744 18770
= 1 18767
spec 84 17 9749
subst 18772 18766 18755 18773 18770
subst 18763 18766 18764 18771 18774
subst 18763 18764 18618 18765 18775
refl 18760
law 18777
subst 18762 18755 18618 18776 18778
+ 1 18757
= 18758 18780
refl 18756
law 18782
subst 18781 5805 5 16426 18783
subst 18759 18760 18753 18779 18784
spec 16433 9741 16434
subst 18752 18756 18753 18785 18786
subst 18752 18753 18619 18754 18787
= 18262 70
refl 474
law 18790
subst 18789 473 18278 18494 18791
subst 18749 18750 18619 18788 18792
refl 475
law 18794
subst 18748 474 18619 18793 18795
subst 18713 18714 18620 18747 18796
refl 476
law 18798
subst 18712 475 18620 18797 18799
subst 18617 18621 18271 18711 18800
refl 477
law 18802
subst 18616 476 18271 18801 18803
subst 18266 18598 18535 18615 18804
subst 18266 18535 18272 18597 18805
subst 18266 18272 479 18534 18806
gen 18807
gen 18808
gen 18809
mp 483 18260 18810
intro 18811
* 13154 5
* 13764 1
s 18814
= 18813 18815
imp 18816 89
all 18817
imp 18818 89
imp 18819 89
all 18820
imp 18821 89
= 58 435
imp 18823 89
all 18824
spec 14532 193 2092
spec 306 1 2092
mp 306 18826 18827
imp 706 186
imp 14400 18829
spec 17930 17 17931
spec 18830 112 18831
+ 193 5
= 18833 17
spec 492 5 2092
+ 6 17
= 18836 1
+ 51 13
+ 168 5
= 1 18839
= 18839 1
+ 51 17
+ 18842 5
= 18843 1
+ 51 18
= 18845 302
refl 8030
law 18847
subst 18846 8 13 16594 18848
+ 18842 1
+ 51 25
= 18850 18851
spec 8032 5 8033
spec 18852 1 18853
subst 18844 8030 18838 18849 18854
= 18839 13
= 168 1
+ 5 51
spec 15769 51 15770
+ 17 51
= 1 18860
= 18860 1
s 5541
s 5543
= 18864 193
refl 18863
law 18866
subst 18865 5541 5 5800 18867
addS 5 0
law 18869
subst 18862 18863 6 18868 18870
refl 18858
law 18872
subst 18861 18858 6 18871 18873
subst 18857 18858 8028 18859 18874
refl 7
law 18876
subst 18856 6 8028 18875 18877
subst 18841 8029 18838 18855 18878
subst 18840 7 18838 18879 18877
+ 302 5
spec 8032 1 8033
spec 8031 5 18882
= 18836 42
= 6 1
+ 1 51
spec 15 1 2092
spec 14 51 18887
= 1 18858
= 18858 1
+ 1 0
s 18891
= 18863 193
add0 1
law 18894
refl 18892
law 18896
subst 18893 18891 1 18895 18897
addS 1 0
law 18899
subst 18890 18892 193 18898 18900
refl 18886
law 18902
subst 18889 18886 193 18901 18903
subst 18885 18886 302 18888 18904
refl 18833
law 18906
subst 18884 193 302 18905 18907
subst 18837 18881 18838 18883 18908
subst 18837 18838 7 18880 18909
subst 18837 7 17 2092 18910
mp 18834 18835 18911
intro 18912
mp 494 18832 18913
mp 1817 18914 2092
mp 910 18828 18915
* 14678 5
s 18183
= 18917 18918
imp 18919 89
all 18920
imp 18921 89
imp 18922 89
all 18923
imp 18924 89
* 13154 1
* 13153 13153
* 13153 18927
s 18928
= 18926 18929
imp 18930 89
all 18931
= 302 13153
imp 18933 89
all 18934
imp 18935 89
spec 417 451 2092
spec 7085 435 7086
mp 7075 18938 7088
mp 14579 18939 2092
mp 18936 18937 18940
* 634 761
s 18942
* 18943 5
s 18168
= 18944 18945
imp 18946 89
all 18947
imp 18948 89
imp 18949 89
all 18950
imp 18951 89
* 632 17
* 632 14677
* 18953 18954
+ 18955 5
* 14678 18956
= 18957 18918
imp 18958 89
all 18959
imp 18960 89
* 369 13153
* 11086 18962
+ 18963 1
spec 18950 18964 2092
* 13154 18964
* 13764 18963
s 18967
= 18966 18968
spec 18959 18963 2092
= 18957 1
* 13154 18963
+ 18972 18926
* 14678 18955
+ 18974 18917
= 18975 1
+ 18972 18929
* 14677 14677
* 14677 18978
s 18979
+ 18974 18980
= 18981 1
* 584 18963
s 18983
+ 18972 18984
* 13702 18955
s 18986
+ 18974 18987
= 18988 1
+ 13154 584
* 18990 18963
s 18991
+ 14678 13702
* 18993 18955
s 18994
* 1 18955
s 18996
= 18995 18997
= 1 13793
= 13793 1
+ 369 168
* 19001 583
s 19002
+ 632 369
* 19004 590
s 19005
= 19006 1
+ 13153 584
s 19008
= 1 18993
+ 14678 1
+ 14677 1
s 19012
= 19011 19013
spec 11 13153 2092
spec 19014 584 19015
refl 18990
law 19017
subst 19010 18990 19009 19016 19018
= 19006 193
* 19004 1
+ 642 374
= 19021 19022
+ 634 5
* 19024 1
+ 7217 59
= 19025 19026
all 19027
spec 80 369 2092
spec 19028 168 19029
spec 19023 583 19030
refl 19003
law 19032
subst 19020 19002 19008 19031 19033
subst 19007 19009 18990 19019 19034
s 6918
= 13793 19036
s 1503
= 1 19004
addS 369 17
law 19040
refl 19001
law 19042
subst 19039 19001 19038 19041 19043
= 634 193
+ 632 112
= 1 19046
refl 1503
law 19048
subst 19047 1503 127 2092 19049
refl 632
law 19051
subst 19045 127 1503 19050 19052
subst 16562 19038 19001 19044 19053
refl 13764
law 19055
subst 19037 632 19001 19054 19056
subst 19000 19003 18990 19035 19057
subst 18999 13764 18990 19058 19056
refl 18992
law 19060
subst 18998 18990 13764 19059 19061
+ 18972 18983
s 19063
+ 18974 18986
s 19065
= 19066 193
= 1 18994
* 18993 1
* 14678 1
* 13702 1
+ 19070 19071
= 19069 19072
+ 18943 5
* 19074 1
* 18943 1
+ 19076 59
= 19075 19077
all 19078
spec 80 13154 2092
spec 19079 584 19080
spec 19073 18963 19081
refl 18991
law 19083
subst 19068 18991 19063 19082 19084
refl 19064
law 19086
subst 19067 19063 18991 19085 19087
addS 18972 18983
law 19089
subst 18989 19064 18992 19088 19090
subst 18989 18992 18968 19062 19091
+ 18974 193
= 18981 19093
= 1 18986
= 18986 1
* 168 11086
* 583 18962
* 19097 19098
* 590 18954
* 1 19100
= 19101 18979
* 369 18953
= 1 19103
= 19103 1
* 369 267
* 632 12918
= 19107 642
refl 19106
law 19109
subst 19108 267 583 2092 19110
+ 18622 8964
+ 5972 19112
+ 5 19113
= 1 19107
= 19107 1
+ 5 5972
* 17134 19117
* 16541 16995
= 19119 1
+ 19117 19112
+ 16995 1
+ 17 18329
= 19122 19123
spec 16314 5972 16315
spec 19124 19112 19125
* 51 19117
* 112 19117
+ 19127 19128
* 51 16995
* 127 16995
+ 19130 19131
= 19132 1
+ 19117 19128
+ 16995 19131
= 19135 19122
= 19131 1
+ 8964 18622
+ 1 9010
= 18301 19139
spec 15 8964 2092
spec 19140 18622 19141
* 112 5972
+ 148 19143
* 127 5974
+ 146 19145
= 19146 1
+ 8964 19143
+ 9010 19145
= 19149 18301
= 19145 1
* 5 419
* 17 3034
= 19153 70
refl 19152
law 19155
subst 19154 419 5974 17367 19156
* 8964 17
* 9010 1
* 17 9477
= 19159 19160
spec 5997 112 5998
spec 19161 17 19162
* 148 17
* 146 112
= 19165 6005
refl 19164
law 19167
subst 19166 148 8964 17699 19168
= 1 19165
* 146 1
* 127 70
= 19171 19172
spec 9462 5 9463
spec 19173 17 19174
subst 19170 19164 19143 19175 19168
subst 19151 19164 19158 19169 19176
subst 19151 19158 19152 19163 19177
subst 19151 19152 18622 19157 19178
refl 19148
law 19180
subst 19150 19143 18622 19179 19181
+ 1 19145
= 19146 19183
refl 19144
law 19185
subst 19184 148 8964 17699 19186
subst 19147 19148 19138 19182 19187
* 127 25
+ 146 9477
= 19189 19190
* 435 8
+ 6001 9514
= 19192 19193
all 19194
spec 74 112 2092
spec 19195 5 19196
spec 19191 5972 19197
subst 19137 19144 19138 19188 19198
subst 19137 19138 19112 19142 19199
refl 19134
law 19201
subst 19136 19128 19112 19200 19202
+ 1 19131
= 19132 19204
= 19130 1
* 51 5972
+ 233 19207
+ 8330 17744
= 19209 1
+ 5 19207
+ 17 17744
= 19212 25
spec 56 5972 2092
refl 19211
law 19215
subst 19213 19207 5972 19214 19216
+ 1 17744
= 19209 19218
refl 19208
law 19220
subst 19219 233 5 9799 19221
subst 19210 19211 19117 19217 19222
spec 17764 5972 17765
subst 19206 19208 19117 19223 19224
refl 19129
law 19226
subst 19205 19127 19117 19225 19227
subst 19133 19134 19121 19203 19228
spec 17859 19117 17860
subst 19120 19129 19121 19229 19230
subst 19120 19121 19114 19126 19231
* 17134 267
* 16541 12918
= 19234 17857
= 12918 1
* 18842 5
* 17134 17
= 19238 1
+ 233 69
+ 8330 419
= 19241 1
+ 5 69
+ 17 419
= 19244 25
refl 19243
law 19246
subst 19245 69 5972 6030 19247
= 19241 18647
refl 19240
law 19250
subst 19249 233 5 9799 19251
subst 19242 19243 19117 19248 19252
= 17838 17841
spec 8394 17 8395
spec 19254 5 19255
subst 19239 19240 19117 19253 19256
= 12918 9741
= 369 1
spec 14215 51 14216
= 1 17322
= 17322 1
= 17326 193
add0 17
law 19264
refl 18864
law 19266
subst 19263 5543 17 19265 19267
addS 17 0
law 19269
subst 19262 18864 168 19268 19270
refl 18860
law 19272
subst 19261 18860 168 19271 19273
subst 19259 18860 18842 19260 19274
refl 267
law 19276
subst 19258 168 18842 19275 19277
subst 19236 19237 19117 19257 19278
refl 19233
law 19280
subst 19235 267 19117 19279 19281
* 1 12918
= 19107 19283
subst 19284 369 17134 17339 19110
subst 19116 19233 19118 19282 19285
subst 19116 19118 19114 19232 19286
subst 19115 19106 19114 19287 19110
+ 5 8964
* 18842 19289
+ 17 9010
* 17134 19291
= 19292 1
+ 5972 18622
+ 19289 19294
+ 5974 18721
+ 19291 19296
= 19297 1
+ 8964 19294
+ 5 19299
+ 9010 19296
+ 17 19301
= 19302 25
= 19301 1
+ 5972 19138
+ 9010 18721
+ 5974 19306
= 19307 18329
refl 19305
law 19309
subst 19308 19138 19112 19142 19310
+ 9010 18329
+ 5974 18301
= 19312 19313
+ 8966 8
+ 8966 1
+ 5 19316
= 19315 19317
all 19318
spec 34 8964 2092
spec 19319 5972 19320
spec 19314 18622 19321
subst 19304 19305 19113 19311 19322
refl 19300
law 19324
subst 19303 19299 19113 19323 19325
+ 19291 1
+ 17 18301
= 19327 19328
spec 16314 8964 16315
spec 19329 19294 19330
subst 19298 19300 19114 19326 19331
* 51 19289
* 17 19289
+ 19333 19334
* 51 19291
* 112 19291
+ 19336 19337
= 19338 1
+ 19289 19334
+ 19291 19337
= 19341 19327
= 19337 1
+ 69 18757
* 112 9010
+ 419 19345
= 19346 1
+ 5972 18757
+ 5974 19345
= 19349 18329
= 19345 1
* 5972 112
spec 6039 112 6040
* 419 127
= 19354 9555
refl 18767
law 19356
subst 19355 69 5972 6030 19357
= 1 19354
spec 18665 112 18666
subst 19359 18767 18757 19360 19357
subst 19351 18767 19352 19358 19361
subst 19351 19352 18622 19353 19362
refl 19348
law 19364
subst 19350 18757 18622 19363 19365
+ 1 19345
= 19346 19367
refl 19344
law 19369
subst 19368 69 5972 6030 19370
subst 19347 19348 19294 19366 19371
* 112 25
+ 419 324
= 19373 19374
spec 17192 5 17193
spec 19375 8964 19376
subst 19343 19344 19294 19372 19377
refl 19340
law 19379
subst 19342 19334 19294 19378 19380
+ 1 19337
= 19338 19382
= 19336 1
+ 233 18426
* 51 9010
+ 8330 19386
= 19387 1
+ 5 18426
+ 17 19386
= 19390 25
spec 56 8964 2092
refl 19389
law 19393
subst 19391 18426 8964 19392 19394
+ 1 19386
= 19387 19396
refl 19385
law 19398
subst 19397 233 5 9799 19399
subst 19388 19389 19289 19395 19400
spec 17764 8964 17765
subst 19384 19385 19289 19401 19402
refl 19335
law 19404
subst 19383 19333 19289 19403 19405
subst 19339 19340 19295 19381 19406
spec 19254 19289 19255
subst 19293 19335 19295 19407 19408
subst 19293 19295 19114 19332 19409
* 18842 11086
* 17134 18953
= 19412 17838
= 18953 1
* 17134 5
* 16541 17
= 19416 1
+ 233 148
+ 8330 146
= 19419 1
+ 5 148
+ 17 146
= 19422 25
refl 19421
law 19424
subst 19423 148 8964 17699 19425
+ 1 146
= 19419 19427
refl 19418
law 19429
subst 19428 233 5 9799 19430
subst 19420 19421 19289 19426 19431
spec 17859 5 17860
subst 19417 19418 19289 19432 19433
= 18953 9741
refl 11086
law 19436
subst 19435 369 17134 17339 19437
subst 19414 19415 19289 19434 19438
refl 19411
law 19440
subst 19413 11086 19289 19439 19441
* 1 18953
= 19103 19443
refl 19097
law 19445
subst 19444 168 18842 19275 19446
subst 19105 19411 19290 19442 19447
subst 19105 19290 19114 19410 19448
subst 19105 19114 19106 19288 19449
subst 19105 19106 13153 19111 19450
subst 19104 19097 13153 19451 19446
* 14677 1
= 19453 18979
= 1 19100
= 19100 1
* 583 369
* 19457 13153
* 590 632
* 19459 14677
* 1 14677
= 19460 19461
spec 6932 369 6933
refl 19458
law 19464
subst 19462 19457 13153 19463 19465
= 1 19460
* 19459 1
* 590 642
= 19468 19469
spec 6963 369 6964
spec 19470 13153 19471
subst 19467 19458 19098 19472 19465
subst 19456 19458 18927 19466 19473
refl 19098
law 19475
subst 19455 19098 18927 19474 19476
refl 18928
law 19478
subst 19454 18927 19098 19477 19479
subst 19102 13153 19097 19452 19480
* 18953 1
* 13702 19482
* 19103 5954
= 19483 19484
* 13748 59
* 639 10014
= 19486 19487
all 19488
* 8305 59
* 1424 70
= 19490 19491
all 19492
all 19493
spec 425 168 2092
spec 19494 583 19495
spec 19489 11086 19496
spec 19485 18962 19497
subst 19096 19099 18928 19481 19498
refl 18983
law 19500
subst 19095 18983 18928 19499 19501
refl 18977
law 19503
subst 19094 18928 18983 19502 19504
subst 18982 18985 18968 19092 19505
+ 18974 1
= 18975 19507
refl 18973
law 19509
subst 19508 18926 18929 2092 19510
subst 18976 18977 18968 19506 19511
+ 18955 1
* 14678 19513
+ 18974 19070
= 19514 19515
* 18943 8
+ 18944 19076
= 19517 19518
all 19519
spec 74 13154 2092
spec 19520 18963 19521
spec 19516 1 19522
subst 18971 18973 18968 19512 19523
mp 18969 18970 19524
intro 19525
mp 18961 18965 19526
intro 19527
mp 18952 2092 19528
intro 19529
gen 19530
mp 18932 18941 19531
intro 19532
dne 19533
mp 18925 2092 19534
intro 19535
gen 19536
mp 18825 18916 19537
intro 19538
dne 19539
mp 18822 2092 19540
intro 19541
gen 19542
mp 449 2092 19543
intro 19544
dne 19545
intro 19546
intro 19547
intro 19548
intro 19549
gen 19550
gen 19551
gen 19552
gen 19553
mp 472 18812 19554
intro 19555
* 3034 69
= 19557 1
* 112 83
* 112 69
* 127 19560
= 19561 1
* 112 9697
* 146 148
= 1 19564
spec 19173 70 19174
refl 421
law 19567
subst 19565 421 19563 19566 19568
= 19561 9477
= 19560 1
* 17 148
= 1 19572
= 19572 1
= 19572 70
refl 9697
law 19576
subst 19575 70 9741 18378 19577
subst 19574 18755 18618 18776 19578
subst 19573 9697 18618 19579 19577
* 17 64
= 19143 1
* 1 69
= 19152 59
refl 19583
law 19585
subst 19584 69 5972 6030 19586
* 9741 5
spec 18372 5 18373
* 70 5
= 19164 9741
refl 19590
law 19592
subst 19591 70 9741 18378 19593
= 1 19164
spec 5996 5 18383
subst 19595 19590 19581 19596 19593
subst 19582 19590 19588 19594 19597
subst 19582 19588 19583 19589 19598
subst 19582 19583 18618 19587 19599
= 19560 324
refl 83
law 19602
subst 19601 59 64 9744 19603
subst 19571 19581 18618 19600 19604
subst 19571 18618 9697 19580 19605
refl 19559
law 19607
subst 19570 83 9697 19606 19608
subst 19562 19563 421 19569 19609
spec 17675 59 17676
subst 19558 19559 421 19610 19611
gen 19612
gen 19613
gen 19614
gen 19615
mp 426 19556 19616
intro 19617
* 17 18267
s 19619
= 1451 19620
imp 19621 89
all 19622
imp 19623 89
s 59
* 6 19625
= 19626 412
spec 19622 19625 2092
s 64
* 193 19629
* 1 1
* 1 19631
s 19632
= 19630 19633
* 6 5
s 19635
* 13390 19636
= 19637 1
+ 19631 19632
+ 19631 19639
+ 19631 19640
+ 1 19641
+ 1 19642
+ 1 19643
+ 51 19644
+ 51 19645
* 193 193
* 193 19647
s 19648
* 6 6
* 6 19650
s 19651
= 1 19652
= 19652 1
+ 19645 51
+ 410 411
+ 410 19656
+ 410 19657
+ 5 19658
+ 5 19659
+ 5 19660
+ 51 19661
+ 19662 51
= 19663 1
+ 19644 51
+ 51 19665
+ 19661 51
+ 51 19667
= 19668 302
= 19667 1
+ 51 19643
+ 1 19671
spec 17794 19643 17796
+ 19643 51
+ 1 19674
+ 19660 51
+ 5 19676
= 19677 8
= 19676 1
+ 51 19642
+ 1 19680
spec 17794 19642 17796
+ 19642 51
+ 1 19683
+ 19659 51
+ 5 19685
= 19686 8
= 19685 1
+ 51 19641
+ 1 19689
spec 17794 19641 17796
+ 19641 51
+ 1 19692
+ 19658 51
+ 5 19694
= 19695 8
= 19694 1
+ 51 19640
+ 19631 19698
+ 410 302
+ 410 1
+ 51 19701
= 19700 19702
+ 18267 8
+ 18267 1
+ 5 19705
= 19704 19706
all 19707
spec 34 19631 2092
spec 19708 51 19709
spec 19703 19640 19710
+ 19640 51
+ 19631 19712
+ 19657 51
+ 410 19714
= 19715 19701
= 19714 1
+ 51 19639
+ 19631 19718
spec 19703 19639 19710
+ 19639 51
+ 19631 19721
+ 19656 51
+ 410 19723
= 19724 19701
= 19723 1
+ 51 19632
+ 19631 19727
spec 19703 19632 19710
+ 19632 51
+ 19631 19730
+ 411 51
+ 410 19732
= 19733 19701
+ 411 1
+ 1 411
= 19735 19736
spec 15 19632 2092
spec 19737 51 19738
refl 19731
law 19740
subst 19734 19730 19727 19739 19741
+ 19656 1
+ 410 19735
= 19743 19744
+ 18267 5
+ 19746 1
= 19747 19704
all 19748
spec 23 19631 2092
spec 19749 19632 19750
spec 19745 51 19751
subst 19726 19731 19728 19742 19752
subst 19726 19728 19718 19729 19753
refl 19722
law 19755
subst 19725 19721 19718 19754 19756
+ 19657 1
+ 410 19743
= 19758 19759
spec 19749 19639 19750
spec 19760 51 19761
subst 19717 19722 19719 19757 19762
subst 19717 19719 19698 19720 19763
refl 19713
law 19765
subst 19716 19712 19698 19764 19766
+ 19658 1
+ 410 19758
= 19768 19769
spec 19749 19640 19750
spec 19770 51 19771
subst 19697 19713 19699 19767 19772
subst 19697 19699 19689 19711 19773
refl 19693
law 19775
subst 19696 19692 19689 19774 19776
+ 19659 1
+ 5 19768
= 19778 19779
spec 22 19641 16355
spec 19780 51 19781
subst 19688 19693 19690 19777 19782
subst 19688 19690 19680 19691 19783
refl 19684
law 19785
subst 19687 19683 19680 19784 19786
+ 19660 1
+ 5 19778
= 19788 19789
spec 22 19642 16355
spec 19790 51 19791
subst 19679 19684 19681 19787 19792
subst 19679 19681 19671 19682 19793
refl 19675
law 19795
subst 19678 19674 19671 19794 19796
+ 19661 1
+ 5 19788
= 19798 19799
spec 22 19643 16355
spec 19800 51 19801
subst 19670 19675 19672 19797 19802
subst 19670 19672 19645 19673 19803
refl 19666
law 19805
subst 19669 19665 19645 19804 19806
+ 19662 1
+ 51 19798
= 19808 19809
spec 8032 19644 8033
spec 19810 51 19811
subst 19664 19666 19646 19807 19812
s 19645
= 1 19663
+ 19645 0
s 19816
+ 19662 0
s 19818
= 19819 193
add0 19645
law 19821
refl 19817
law 19823
subst 19820 19816 19645 19822 19824
addS 19645 0
law 19826
subst 19664 19817 19814 19825 19827
refl 19655
law 19829
subst 19815 19655 19814 19828 19830
= 19652 193
= 19651 1
+ 1 19631
+ 1 19834
+ 51 19835
* 302 19836
+ 5 410
+ 5 19838
+ 51 19839
* 8028 19840
= 19841 1
+ 1 19640
+ 19836 19843
+ 5 19657
+ 19840 19845
= 19846 1
+ 19835 19843
+ 51 19848
+ 19839 19845
+ 51 19850
= 19851 302
= 19850 1
+ 19834 19843
+ 1 19854
+ 19838 19845
+ 5 19856
= 19857 8
= 19856 1
+ 19631 19843
+ 1 19860
+ 410 19845
+ 5 19862
= 19863 8
+ 410 8
+ 5 19701
= 19865 19866
spec 19708 1 19709
spec 19867 19640 19868
refl 19861
law 19870
subst 19864 19860 19642 19869 19871
+ 19838 1
= 19873 19866
spec 22 19631 16355
spec 19874 19843 19875
subst 19859 19861 19643 19872 19876
refl 19855
law 19878
subst 19858 19854 19643 19877 19879
+ 19839 1
+ 5 19873
= 19881 19882
spec 22 19834 16355
spec 19883 19843 19884
subst 19853 19855 19644 19880 19885
refl 19849
law 19887
subst 19852 19848 19644 19886 19888
+ 19840 1
+ 51 19881
= 19890 19891
spec 8032 19835 8033
spec 19892 19843 19893
subst 19847 19849 19645 19889 19894
* 51 19836
* 1 19836
+ 19896 19897
* 51 19840
* 5 19840
+ 19899 19900
= 19901 1
+ 19836 19897
+ 19840 19900
= 19904 19890
= 19900 1
* 1 19835
+ 52 19907
* 5 19839
+ 5805 19909
= 19910 1
+ 1 19907
+ 5 19909
= 19913 8
= 19909 1
* 1 19834
+ 19631 19916
* 5 19838
+ 410 19918
= 19919 19701
* 5 8
+ 410 59
= 19921 19922
spec 73 1 16454
spec 19923 19631 19924
refl 19917
law 19926
subst 19920 19916 19639 19925 19927
spec 19923 19834 19924
subst 19915 19917 19640 19928 19929
refl 19912
law 19931
subst 19914 19907 19640 19930 19932
+ 1 19909
= 19910 19934
refl 19908
law 19936
subst 19935 52 1 5808 19937
subst 19911 19912 19843 19933 19938
spec 16468 19835 16469
subst 19906 19908 19843 19939 19940
refl 19903
law 19942
subst 19905 19897 19843 19941 19943
+ 1 19900
= 19901 19945
= 19899 1
* 51 19835
+ 18423 19948
* 51 19839
+ 18423 19950
= 19951 1
+ 51 19948
+ 51 19950
= 19954 302
= 19950 1
* 51 19834
+ 55 19957
* 51 19838
+ 233 19959
= 19960 1
+ 1 19957
+ 5 19959
= 19963 8
= 19959 1
* 51 19631
+ 55 19966
* 51 410
+ 233 19968
= 19969 1
+ 1 19966
+ 5 19968
= 19972 8
spec 56 19631 2092
refl 19971
law 19975
subst 19973 19966 19631 19974 19976
+ 1 19968
= 19969 19978
refl 19967
law 19980
subst 19979 55 1 10179 19981
subst 19970 19971 19834 19977 19982
spec 9632 1 9633
spec 9631 19631 19984
subst 19965 19967 19834 19983 19985
refl 19962
law 19987
subst 19964 19957 19834 19986 19988
+ 1 19959
= 19960 19990
refl 19958
law 19992
subst 19991 55 1 10179 19993
subst 19961 19962 19835 19989 19994
spec 9631 19834 19984
subst 19956 19958 19835 19995 19996
refl 19953
law 19998
subst 19955 19948 19835 19997 19999
+ 1 19950
= 19951 20001
refl 19949
law 20003
subst 20002 18423 51 18438 20004
subst 19952 19953 19836 20000 20005
spec 18445 19835 18446
subst 19947 19949 19836 20006 20007
refl 19898
law 20009
subst 19946 19896 19836 20008 20010
subst 19902 19903 19844 19944 20011
spec 8394 1 8395
spec 8393 19836 20013
subst 19842 19898 19844 20012 20014
subst 19842 19844 19645 19895 20015
* 302 19647
* 8028 19650
= 20018 8391
= 19650 1
* 302 302
* 8028 8028
= 20022 1
+ 302 19834
spec 8031 19834 18882
* 1 302
+ 18443 20026
* 51 8028
* 5 8028
+ 20028 20029
= 20030 1
+ 302 20026
+ 8028 20029
= 20033 8029
= 20029 1
+ 52 19631
+ 5805 410
+ 1 410
= 20037 20038
refl 20036
law 20040
subst 20039 52 1 5808 20041
spec 16468 1 16469
subst 20035 20036 19834 20042 20043
refl 20032
law 20045
subst 20034 20026 19834 20044 20046
+ 1 20029
= 20030 20048
= 20028 1
+ 18423 233
= 20051 1
+ 51 55
+ 51 233
= 20054 302
refl 20053
law 20056
subst 20055 55 1 10179 20057
+ 1 233
= 20051 20059
refl 18444
law 20061
subst 20060 18423 51 18438 20062
subst 20052 20053 302 20058 20063
spec 18445 1 18446
subst 20050 18444 302 20064 20065
refl 20027
law 20067
subst 20049 18443 302 20066 20068
subst 20031 20032 20024 20047 20069
spec 8393 302 20013
subst 20023 20027 20024 20070 20071
subst 20023 20024 19836 20025 20072
* 302 193
* 8028 6
= 20075 8391
refl 20074
law 20077
subst 20076 193 302 18905 20078
* 1 6
= 19650 20080
refl 19647
law 20082
subst 20081 193 302 18905 20083
subst 20020 20074 20021 20079 20084
subst 20020 20021 19836 20073 20085
refl 20017
law 20087
subst 20019 19647 19836 20086 20088
* 1 19650
= 19651 20090
refl 19648
law 20092
subst 20091 193 302 18905 20093
subst 19833 20017 19837 20089 20094
subst 19833 19837 19645 20016 20095
refl 19649
law 20097
subst 19832 19648 19645 20096 20098
subst 19654 19814 19655 19831 20099
subst 19654 19655 19646 19813 20100
subst 19653 19649 19646 20101 20098
+ 51 302
+ 51 19834
* 20103 20104
+ 51 8028
+ 51 19838
* 20106 20107
= 20108 1
+ 1 19843
+ 51 20110
+ 20104 20111
+ 5 19845
+ 51 20113
+ 20107 20114
= 20115 1
+ 19834 20111
+ 51 20117
+ 19838 20114
+ 51 20119
= 20120 302
= 20119 1
+ 19631 20111
+ 1 20123
+ 410 20114
+ 5 20125
= 20126 8
= 20125 1
+ 19631 20110
+ 51 20129
+ 410 20113
+ 51 20131
= 20132 302
= 20131 1
spec 19867 19843 19868
subst 20134 19861 19643 19872 20135
refl 20130
law 20137
subst 20133 20129 19643 20136 20138
spec 19703 20110 19710
subst 20128 20130 19671 20139 20140
refl 20124
law 20142
subst 20127 20123 19671 20141 20143
spec 19874 20111 19875
subst 20122 20124 19672 20144 20145
subst 20122 19672 19645 19673 20146
refl 20118
law 20148
subst 20121 20117 19645 20147 20149
+ 20107 1
+ 51 19873
= 20151 20152
spec 8032 19834 8033
spec 20153 20111 20154
subst 20116 20118 19646 20150 20155
* 51 20104
* 302 20104
+ 20157 20158
* 51 20107
* 8028 20107
+ 20160 20161
= 20162 1
+ 20104 20158
+ 20107 20161
= 20165 20151
= 20161 1
+ 1 19639
+ 20104 20168
+ 5 19656
+ 20107 20170
= 20171 1
+ 19834 20168
+ 51 20173
+ 19838 20170
+ 51 20175
= 20176 302
= 20175 1
+ 19631 20168
+ 1 20179
+ 410 20170
+ 5 20181
= 20182 8
spec 19867 19639 19868
refl 20180
law 20185
subst 20183 20179 19843 20184 20186
spec 19874 20168 19875
subst 20178 20180 20110 20187 20188
refl 20174
law 20190
subst 20177 20173 20110 20189 20191
spec 20153 20168 20154
subst 20172 20174 20111 20192 20193
* 1 20104
+ 20157 20195
* 5 20107
+ 20160 20197
= 20198 1
+ 20104 20195
+ 20107 20197
= 20201 20151
= 20197 1
+ 52 19916
+ 5805 19918
= 20205 1
+ 1 19916
+ 5 19918
= 20208 8
refl 20207
law 20210
subst 20209 19916 19639 19925 20211
+ 1 19918
= 20205 20213
refl 20204
law 20215
subst 20214 52 1 5808 20216
subst 20206 20207 20168 20212 20217
spec 16468 19834 16469
subst 20203 20204 20168 20218 20219
refl 20200
law 20221
subst 20202 20195 20168 20220 20222
+ 1 20197
= 20198 20224
= 20160 1
+ 18423 19957
+ 18423 19959
= 20228 1
+ 51 19957
+ 51 19959
= 20231 302
refl 20230
law 20233
subst 20232 19957 19834 19986 20234
= 20228 19990
refl 20227
law 20237
subst 20236 18423 51 18438 20238
subst 20229 20230 20104 20235 20239
spec 18445 19834 18446
subst 20226 20227 20104 20240 20241
refl 20196
law 20243
subst 20225 20157 20104 20242 20244
subst 20199 20200 20169 20223 20245
spec 8393 20104 20013
subst 20167 20196 20169 20246 20247
subst 20167 20169 20111 20194 20248
refl 20164
law 20250
subst 20166 20158 20111 20249 20251
+ 1 20161
= 20162 20253
refl 20159
law 20255
subst 20254 20157 20104 20242 20256
subst 20163 20164 20112 20252 20257
* 20106 1
+ 55 8391
= 20259 20260
spec 8394 302 8395
spec 20261 20104 20262
subst 20109 20159 20112 20258 20263
subst 20109 20112 19646 20156 20264
* 193 1
s 20266
* 20103 20267
* 20106 19636
= 20269 20259
= 19636 1
+ 19834 51
+ 19838 51
= 20273 1
+ 51 19631
+ 1 20275
spec 17794 19631 17796
+ 19631 51
+ 1 20278
+ 410 51
+ 5 20280
= 20281 8
= 19701 20038
spec 15 19631 2092
spec 20283 51 20284
refl 20279
law 20286
subst 20282 20278 20275 20285 20287
spec 19874 51 19875
subst 20274 20279 20276 20288 20289
subst 20274 20276 20104 20277 20290
s 19834
= 1 20273
+ 19834 0
s 20294
+ 19838 0
s 20296
= 20297 193
add0 19834
law 20299
refl 20295
law 20301
subst 20298 20294 19834 20300 20302
addS 19834 0
law 20304
subst 20274 20295 20292 20303 20305
refl 20272
law 20307
subst 20293 20272 20292 20306 20308
= 19636 193
= 19635 1
* 302 1
* 8028 5
= 20313 1
+ 55 19631
+ 233 410
= 20316 20038
refl 20315
law 20318
subst 20317 55 1 10179 20319
spec 8393 1 20013
subst 20314 20315 19834 20320 20321
= 19635 64
refl 20266
law 20324
subst 20323 193 302 18905 20325
subst 20311 20312 19834 20322 20326
refl 20267
law 20328
subst 20310 20266 19834 20327 20329
subst 20271 20292 20272 20309 20330
subst 20271 20272 20104 20291 20331
refl 20268
law 20333
subst 20270 20267 20104 20332 20334
* 1 19636
= 19637 20336
s 193
= 13390 1
+ 302 51
+ 8028 51
= 20341 1
+ 51 18886
+ 51 18858
= 20344 302
refl 20343
law 20346
subst 20345 18886 302 18888 20347
spec 8031 51 18882
subst 20342 20343 20103 20348 20349
s 302
= 1 20341
+ 302 0
s 20353
+ 8028 0
s 20355
= 20356 193
add0 302
law 20358
refl 20354
law 20360
subst 20357 20353 302 20359 20361
addS 302 0
law 20363
subst 20342 20354 20351 20362 20364
refl 20340
law 20366
subst 20352 20340 20351 20365 20367
= 13390 193
refl 20338
law 20370
subst 20369 193 302 18905 20371
subst 20339 20351 20340 20368 20372
subst 20339 20340 20103 20350 20373
* 20338 20267
refl 20375
law 20376
subst 20337 20338 20103 20374 20377
subst 19638 20268 20105 20335 20378
subst 19638 20105 19646 20265 20379
subst 19638 19646 19649 20102 20380
subst 19634 193 5 12671 20381
mp 19627 19628 20382
intro 20383
mp 19624 2092 20384
intro 20385
gen 20386
mp 196 12657 20387
intro 20388
dne 20389
intro 20390
gen 20391
mp 418 19618 20392
intro 20393
mp 192 3581 12594
intro 20395
gen 20396
mp 409 20394 20397
intro 20398
imp 396 89
all 20400
= 15064 17
imp 20402 89
all 20403
imp 20404 89
imp 20405 89
imp 687 20406
imp 20407 89
imp 20408 89
all 20409
imp 20410 89
* 193 5
spec 386 20412 2092
spec 20411 17 20413
imp 695 89
all 20415
imp 20416 89
spec 20415 1 2092
imp 15071 695
* 452 1
+ 20420 5
= 20421 583
imp 20422 89
all 20423
imp 20424 89
imp 20425 89
imp 12883 20426
imp 20427 89
imp 20428 12892
all 20429
= 389 590
imp 20431 89
all 20432
imp 20433 89
imp 20434 89
imp 257 20435
imp 20436 89
= 590 259
imp 20438 89
all 20439
imp 20440 89
imp 20441 89
imp 257 20442
imp 20443 89
imp 20437 20444
all 20445
all 20446
spec 400 112 2092
spec 20447 17 20448
spec 20430 5 20449
spec 20419 1 20450
mp 396 20451 2092
mp 266 20418 20452
intro 20453
mp 20417 2092 20454
intro 20455
gen 20456
mp 20401 20414 20457
intro 20458
dne 20459
gen 20460
gen 20461
gen 20462
mp 407 20399 20463
intro 20464
mp 395 2092 15210
intro 20466
dne 20467
mp 257 2092 20468
mp 393 2092 2092
intro 20470
intro 20471
mp 395 2092 20472
intro 20473
dne 20474
spec 535 1 2092
= 1 15223
subst 20477 389 127 2092 15231
subst 11049 389 259 15232 20478
mp 260 20476 20479
intro 20480
mp 537 2092 20481
intro 20482
gen 20483
mp 392 20475 20484
intro 20485
dne 20486
mp 263 20469 20487
intro 20488
intro 20489
gen 20490
gen 20491
gen 20492
gen 20493
mp 401 20465 20494
intro 20495
= 375 168
imp 20497 89
all 20498
imp 20499 89
imp 20500 89
imp 373 20501
imp 20502 89
imp 20503 89
all 20504
imp 20505 89
imp 385 20506
all 20507
= 12676 0
imp 20509 89
all 20510
imp 20511 89
imp 20512 89
imp 12675 20513
imp 20514 89
imp 20515 89
all 20516
imp 20517 89
ind 385
+ 58 0
= 20520 0
imp 20521 89
all 20522
imp 20523 89
imp 20524 89
imp 306 20525
imp 20526 89
spec 20516 0 2092
mp 306 2092 18827
* 193 0
+ 20530 0
= 20531 0
spec 20522 0 2092
* 6 0
+ 20534 0
= 20535 1
mul0 193
law 20537
add0 20530
law 20539
subst 20536 20530 0 20538 20540
mp 20532 20533 20541
intro 20542
mp 20524 20529 20543
intro 20544
mp 20527 20528 20545
intro 20546
mp 20518 20519 20547
+ 642 5
= 20549 369
imp 20550 89
all 20551
imp 20552 89
imp 20553 89
imp 5335 20554
imp 20555 89
imp 20556 89
all 20557
imp 20558 89
mp 379 2092 2092
intro 20560
intro 20561
mp 381 2092 20562
intro 20563
dne 20564
+ 7217 5
= 20566 632
imp 20567 89
all 20568
imp 20569 89
imp 20570 89
imp 12702 20571
imp 20572 89
imp 20573 89
all 20574
imp 20575 89
= 6 369
imp 20577 89
= 4312 632
imp 20579 89
all 20580
imp 20581 89
+ 642 168
= 20583 369
imp 20584 89
all 20585
imp 20586 89
imp 20587 89
imp 20582 20588
imp 20589 89
spec 20574 6 2092
imp 18857 89
imp 20592 4372
imp 11667 20593
spec 210 6 2092
spec 20594 369 20595
mp 14417 20596 2092
mp 20578 20597 2092
mp 20582 2092 20598
+ 374 6
= 20600 168
spec 20585 1 2092
+ 639 168
= 20603 1
s 375
s 15253
= 20606 193
refl 20605
law 20608
subst 20607 375 17 2092 20609
addS 374 5
law 20611
subst 20604 20605 168 20610 20612
mp 20601 20602 20613
intro 20614
mp 20587 20599 20615
intro 20616
mp 20590 20591 20617
intro 20618
mp 20576 2092 20619
intro 20620
+ 642 0
= 20622 369
imp 20623 89
all 20624
imp 20625 89
imp 20626 89
imp 7079 20627
imp 20628 89
spec 20574 0 2092
spec 306 112 2092
mp 7079 2092 20631
* 369 193
+ 20633 0
= 20634 168
spec 20624 193 2092
+ 15655 0
= 20637 1
+ 374 369
= 15500 1
+ 64 1
+ 64 168
= 20641 20642
= 1 632
= 1 168
refl 6
law 20646
subst 20645 6 369 2092 20647
refl 369
law 20649
subst 20644 369 6 20648 20650
+ 58 6
refl 20652
law 20653
subst 20643 6 369 20651 20654
subst 20640 20600 168 20613 20655
mulS 369 1
law 20657
add0 20633
law 20659
subst 20638 20633 20639 20658 20660
subst 20638 20639 168 20656 20661
mp 20635 20636 20662
intro 20663
mp 20626 20632 20664
intro 20665
mp 20629 20630 20666
intro 20667
mp 20576 2092 20668
intro 20669
mp 20578 20621 20670
intro 20671
dne 20672
mp 20576 2092 20673
intro 20674
gen 20675
mp 378 20565 20676
intro 20677
dne 20678
intro 20679
mp 381 2092 15392
intro 20681
dne 20682
mp 373 20680 20683
mp 20559 2092 20684
intro 20685
gen 20686
mp 384 2092 20687
intro 20688
dne 20689
intro 20690
gen 20691
mp 20508 20548 20692
gen 20693
mp 387 20496 20694
intro 20695
imp 4377 354
imp 315 20697
all 20698
imp 20699 358
imp 20700 89
imp 20701 89
imp 315 20702
imp 20703 89
imp 20704 89
all 20705
imp 20706 89
imp 366 20707
all 20708
imp 3497 354
imp 315 20710
all 20711
imp 20712 200
imp 20713 89
imp 20714 89
imp 315 20715
imp 20716 89
imp 20717 89
all 20718
imp 20719 89
ind 366
= 59 168
imp 20722 89
all 20723
imp 20724 89
imp 3497 20725
imp 315 20726
all 20727
imp 102 89
imp 20728 20729
imp 20730 89
imp 20731 89
imp 306 20732
imp 20733 89
spec 20718 193 2092
= 302 0
imp 20736 89
all 20737
imp 20738 89
spec 181 0 2092
spec 12620 1 12621
spec 12619 0 20741
mp 315 20742 2092
mp 3497 20743 2092
mp 20739 20740 20744
intro 20745
dne 20746
intro 20747
intro 20748
gen 20749
mp 20728 2092 20750
mp 102 20751 15046
intro 20752
mp 20731 20529 20753
intro 20754
mp 20734 20735 20755
intro 20756
mp 20720 20721 20757
= 8 632
imp 20759 89
all 20760
imp 20761 89
imp 20762 354
imp 315 20763
all 20764
imp 706 89
imp 20765 20766
imp 20767 89
imp 20768 89
imp 315 20769
imp 20770 89
imp 20771 89
all 20772
imp 20773 89
* 5 168
= 302 20775
imp 20776 89
all 20777
imp 20778 89
* 17 369
= 59 20780
imp 20781 89
all 20782
imp 20783 89
imp 4377 20784
imp 315 20785
all 20786
= 113 20775
imp 20788 89
all 20789
imp 20790 89
imp 20791 89
imp 20787 20792
imp 20793 89
imp 20794 89
imp 20779 20795
imp 20796 89
spec 20772 20080 2092
spec 322 1 2092
spec 321 6 20799
mp 315 20800 2092
spec 306 5 2092
mp 12615 20801 20802
mp 20779 2092 20803
imp 20645 89
= 70 112
imp 20806 89
all 20807
imp 20808 89
= 70 148
imp 20810 89
all 20811
imp 20812 89
imp 20809 20813
spec 335 1 2092
spec 334 5 20815
spec 20814 168 20816
imp 434 487
imp 315 20818
spec 20819 1 2092
mp 315 20820 2092
spec 337 17 18149
spec 209 168 15743
mp 4377 20823 2092
mp 20805 20824 2092
mp 373 20822 20825
mp 350 20821 20826
mp 354 20817 20827
mp 20784 2092 20828
intro 20829
= 64 20775
spec 20782 5 2092
= 9741 20780
subst 3566 1 168 2092 3568
* 1 369
= 374 20835
spec 66 168 2092
spec 20836 5 20837
subst 20833 168 1 20834 20838
mp 20831 20832 20839
intro 20840
mp 20784 2092 20841
intro 20842
mp 20805 20830 20843
intro 20844
dne 20845
intro 20846
intro 20847
gen 20848
mp 20787 2092 20849
= 8 20775
imp 20851 89
all 20852
imp 20853 89
spec 14207 1 14208
spec 15898 20080 20855
mp 121 20856 2092
spec 345 1 2092
spec 344 6 20858
mp 12615 20859 20802
mp 20854 20857 20860
mp 20791 20850 20861
intro 20862
mp 20794 20804 20863
intro 20864
mp 20797 20798 20865
intro 20866
intro 20867
mp 121 2092 2092
intro 20869
intro 20870
mp 359 2092 20871
intro 20872
dne 20873
mp 121 20868 20874
intro 20875
mp 357 2092 2092
intro 20877
intro 20878
mp 359 2092 20879
intro 20880
dne 20881
mp 357 20876 20882
intro 20883
mp 360 2092 2092
intro 20885
intro 20886
mp 362 2092 20887
intro 20888
dne 20889
mp 360 20884 20890
intro 20891
mp 362 2092 14378
intro 20893
dne 20894
mp 315 20892 20895
intro 20896
mp 363 20897 2092
mp 20774 2092 20898
intro 20899
gen 20900
mp 365 2092 20901
intro 20902
dne 20903
intro 20904
gen 20905
mp 20709 20758 20906
gen 20907
mp 368 20696 20908
intro 20909
+ 16408 1
= 20911 69
imp 20912 89
all 20913
imp 20914 89
= 25 16408
imp 20916 89
all 20917
imp 20918 89
= 113 17179
imp 20920 89
all 20921
imp 20922 89
+ 17179 1
= 20924 5
imp 20925 89
all 20926
imp 20927 89
imp 20928 121
imp 20923 20929
spec 15899 5805 15900
spec 20930 59 20931
= 5 5805
spec 15750 5805 15751
= 1 16408
refl 5805
law 20936
subst 20935 5805 5 16426 20937
mp 20933 20934 20938
mp 20919 20932 20939
= 20924 148
imp 20941 89
all 20942
imp 20943 89
imp 315 20944
imp 5072 20945
= 147 12527
imp 20947 89
all 20948
imp 20949 89
imp 108 20950
imp 5128 20951
all 20952
= 2648 112
imp 20954 89
all 20955
imp 20956 89
= 3117 148
imp 20958 89
all 20959
imp 20960 89
imp 108 20961
imp 20957 20962
all 20963
all 20964
spec 157 5 2092
spec 20965 5 20966
spec 20953 51 20967
spec 20946 1 20968
mp 5513 20969 14411
mp 315 20970 2092
mp 20915 20940 20971
intro 20972
gen 20973
gen 20974
mp 346 20910 20975
intro 20976
+ 18860 1
= 20978 18858
imp 20979 89
all 20980
imp 20981 89
= 8466 18
imp 20983 89
all 20984
imp 20985 89
imp 20986 15896
all 20987
spec 166 5 2092
spec 20988 1 20989
spec 164 51 20990
= 169 18858
imp 20992 89
all 20993
imp 20994 89
= 20978 168
imp 20996 89
all 20997
imp 20998 89
+ 17322 1
= 21000 369
imp 21001 89
all 21002
imp 21003 89
= 21000 5
imp 21005 89
all 21006
imp 21007 89
imp 11667 21008
imp 21004 21009
+ 16563 1
= 21011 17
imp 21012 89
all 21013
imp 21014 89
= 21011 5
imp 21016 89
all 21017
imp 21018 89
imp 108 21019
imp 21015 21020
all 21021
spec 125 18858 2092
spec 21022 6 21023
spec 21010 18886 21024
= 18858 6
imp 18862 21008
spec 110 18858 2092
spec 21027 6 21028
subst 20645 6 8028 18875 20647
subst 18862 8028 6 21030 18859
mp 21026 21029 21031
mp 20999 21025 21032
= 7 18858
imp 21034 89
all 21035
imp 21036 89
= 736 168
imp 21038 89
all 21039
imp 21040 89
imp 186 11667
imp 21041 21042
spec 11672 193 11673
spec 21043 18886 21044
mp 173 21045 2092
= 193 18886
imp 18885 186
spec 110 193 2092
spec 21048 18886 21049
subst 18889 18886 302 18888 18903
subst 18885 302 18886 21051 18905
mp 21047 21050 21052
mp 21037 21046 21053
mp 20995 21033 21054
mp 20982 20991 21055
intro 21056
gen 21057
gen 21058
mp 339 20977 21059
intro 21060
= 9477 419
imp 21062 89
all 21063
imp 21064 89
* 112 64
= 21066 69
spec 21063 64 2092
* 127 5972
= 21069 1
* 324 5
* 12527 17
= 21072 9741
refl 21071
law 21074
subst 21073 324 17 2092 21075
= 1 21072
spec 9462 1 9463
spec 17224 5 21078
subst 21077 21071 21066 21079 21075
subst 21070 21071 69 21076 21080
mp 21067 21068 21081
intro 21082
mp 21065 2092 21083
intro 21084
gen 21085
mp 327 2092 21086
intro 21087
dne 21088
intro 21089
gen 21090
gen 21091
gen 21092
mp 336 21061 21093
intro 21094
+ 18423 1
= 21096 69
imp 21097 89
all 21098
imp 21099 89
= 302 18423
imp 21101 89
all 21102
imp 21103 89
= 21096 5
imp 21105 89
all 21106
imp 21107 89
imp 21108 315
imp 21104 21109
spec 12620 18423 12621
spec 21110 59 21111
= 51 18423
= 51 1
imp 21114 315
spec 110 51 2092
spec 21115 18423 21116
= 1 18423
refl 18423
law 21119
subst 21118 18423 51 18438 21120
mp 21113 21117 21121
mp 21104 21112 21122
= 21096 148
imp 21124 89
all 21125
imp 21126 89
imp 315 21127
imp 564 21128
= 15956 12527
imp 21130 89
all 21131
imp 21132 89
imp 108 21133
imp 430 21134
all 21135
spec 15971 5 15972
spec 21136 51 21137
spec 21129 1 21138
mp 311 21139 2092
mp 315 21140 2092
mp 21100 21123 21141
intro 21142
intro 21143
gen 21144
gen 21145
mp 323 21095 21146
intro 21147
gen 12627
mp 307 21148 21149
intro 21150
= 51 240
imp 21152 89
all 21153
imp 21154 89
imp 21155 89
imp 238 21156
imp 21157 89
= 51 259
imp 21159 89
all 21160
imp 21161 89
imp 21162 89
imp 257 21163
imp 21164 89
= 51 278
imp 21166 89
all 21167
imp 21168 89
imp 21169 89
imp 276 21170
imp 21171 89
imp 21165 21172
imp 251 21173
all 21174
all 21175
imp 21158 89
imp 21176 21177
imp 21178 89
imp 21179 89
imp 21158 21180
imp 21181 89
imp 21182 89
all 21183
imp 21184 89
spec 299 51 2092
s 18423
= 232 21187
imp 21188 89
all 21189
imp 21190 89
* 1 21187
+ 21192 51
= 51 21193
imp 21194 89
all 21195
imp 21196 89
imp 21197 89
imp 21191 21198
imp 21199 89
* 168 51
s 21201
= 7 21202
imp 21203 89
all 21204
imp 21205 89
* 1 21202
+ 21207 5
= 51 21208
imp 21209 89
all 21210
imp 21211 89
imp 21212 89
imp 21206 21213
imp 21214 89
* 270 51
s 21216
= 269 21217
imp 21218 89
all 21219
imp 21220 89
* 1 21217
+ 21222 267
= 51 21223
imp 21224 89
all 21225
imp 21226 89
imp 21227 89
imp 21221 21228
imp 21229 89
imp 21215 21230
imp 251 21231
all 21232
all 21233
imp 21200 89
imp 21234 21235
imp 21236 89
imp 21237 89
imp 21200 21238
imp 21239 89
spec 21183 51 2092
+ 231 0
= 21242 21187
spec 21189 0 2092
= 21242 1
+ 51 51
= 1 21187
= 21187 1
= 1 21246
= 21246 1
+ 51 0
s 21251
= 21252 193
refl 21252
law 21254
subst 21253 21251 51 5343 21255
addS 51 0
law 21257
subst 21250 21252 231 21256 21258
refl 21246
law 21260
subst 21249 21246 231 21259 21261
= 21187 193
refl 21187
law 21264
subst 21263 18423 51 18438 21265
subst 21248 231 21246 21262 21266
subst 21247 21187 21246 21267 21265
+ 21246 0
add0 21246
law 21270
= 21242 18891
refl 21242
law 21273
subst 21272 231 21246 21262 21274
subst 21245 21269 21246 21271 21275
subst 21245 21246 21187 21268 21276
mp 21243 21244 21277
intro 21278
mp 21191 2092 21279
* 0 21187
+ 21281 51
= 51 21282
spec 21195 0 2092
= 1 21282
= 21282 1
+ 0 51
spec 3 51 2092
= 21282 18886
= 21281 1
* 0 21246
spec 49 21246 2092
= 21281 48
refl 21281
law 21294
subst 21293 21187 21246 21267 21295
subst 21290 21291 0 21292 21296
refl 21282
law 21298
subst 21289 21281 0 21297 21299
subst 21286 21287 51 21288 21300
subst 21285 21282 51 21301 21299
mp 21283 21284 21302
intro 21303
mp 21197 21280 21304
intro 21305
mp 21200 2092 21306
mp 21234 2092 14460
mp 21200 21308 21306
intro 21309
mp 21237 21307 21310
intro 21311
mp 21240 21241 21312
intro 21313
mp 21185 21186 21314
intro 21315
mp 301 21151 21316
intro 21317
imp 117 89
= 221 220
* 112 193
= 220 21321
imp 21322 4418
imp 1817 21323
= 21321 221
= 112 5
imp 21325 21326
imp 15896 21327
all 21328
spec 226 5 2092
spec 21329 17 21330
spec 21324 1 21331
imp 20766 434
spec 206 17 2092
spec 21333 5 21334
mp 21319 21335 2092
mp 446 21332 21336
* 112 6
= 1 21338
refl 220
law 21340
subst 21339 220 221 2092 21341
mp 21320 21337 21342
subst 5063 5 17 21343 5321
mp 37 2092 21344
intro 21345
= 21321 220
imp 21347 4416
imp 132 21348
* 127 193
= 21350 221
= 127 5
imp 21351 21352
imp 14204 21353
all 21354
spec 226 17 2092
spec 21355 5 21356
spec 21349 1 21357
mp 117 21358 2092
mp 222 21359 2092
mp 37 2092 21360
intro 21361
mp 21319 21346 21362
intro 21363
dne 21364
intro 21365
gen 21366
gen 21367
gen 21368
mp 230 21318 21369
intro 21370
= 20080 0
= 127 128
= 1 5632
refl 5551
law 21375
subst 21374 5551 112 17329 21376
subst 21373 0 1 3569 21377
subst 5963 113 17 2092 21378
intro 21379
= 20641 0
= 9730 0
imp 21382 191
spec 218 64 2092
spec 21383 1 21384
+ 5972 5
= 21386 1
= 1 20775
mulS 1 5
law 21389
refl 20080
law 21391
subst 21388 20080 20641 21390 21392
subst 21387 20080 0 2092 21393
mp 21381 21385 21394
mp 191 21380 21395
intro 21396
+ 21338 20080
+ 21338 0
= 21398 21399
+ 1 20775
= 21401 18891
= 20775 0
imp 21402 21403
+ 1 20780
= 21405 13
= 20780 5
imp 21406 21407
all 21408
spec 46 20080 2092
spec 21409 0 21410
spec 21404 21338 21411
* 127 168
+ 21413 20775
= 21414 1
* 113 6
* 8465 168
= 21417 1
* 17 6
* 112 168
= 21420 1
+ 21413 0
= 1 21422
add0 21338
law 21424
refl 21399
law 21426
subst 21423 21399 21338 21425 21427
= 1 21413
refl 21338
law 21430
subst 21429 21338 21419 2092 21431
subst 21421 21338 21399 21428 21432
* 1 168
= 21417 21434
refl 21416
law 21436
subst 21435 113 17 2092 21437
subst 21418 21419 21399 21433 21438
+ 8964 112
+ 64 21440
+ 1 21441
= 1 21417
* 14214 8028
+ 5 127
* 21445 18842
= 21446 1
+ 1 64
+ 21448 21440
+ 19117 1
+ 5 9730
= 21450 21451
spec 22 64 16355
spec 21452 21440 21453
* 1 8028
* 112 8028
+ 21455 21456
* 5 18842
* 127 18842
+ 21458 21459
= 21460 1
+ 21448 21456
+ 19117 21459
= 21463 21450
= 21459 1
+ 112 8964
spec 16781 8964 16782
+ 17179 148
* 127 51
+ 21469 146
= 21470 1
+ 112 148
+ 127 146
= 21473 128
refl 21472
law 21475
subst 21474 148 8964 17699 21476
= 21470 19427
spec 53 112 2092
refl 21468
law 21480
subst 21478 17179 112 21479 21481
subst 21471 21472 21466 21477 21482
* 127 302
+ 21469 9477
= 21484 21485
spec 19195 51 19196
spec 21486 5 21487
subst 21465 21468 21466 21483 21488
subst 21465 21466 21440 21467 21489
refl 21462
law 21491
subst 21464 21456 21440 21490 21492
+ 1 21459
= 21460 21494
= 21458 1
+ 52 64
+ 5805 5972
+ 1 5972
= 21498 21499
refl 21497
law 21501
subst 21500 52 1 5808 21502
spec 16468 5 16469
subst 21496 21497 21448 21503 21504
refl 21457
law 21506
subst 21495 21455 21448 21505 21507
subst 21461 21462 21449 21493 21508
* 21445 1
+ 59 9477
= 21510 21511
spec 79 112 16479
spec 21512 8028 21513
subst 21447 21457 21449 21509 21514
subst 21447 21449 21442 21454 21515
* 14214 6
* 21445 168
= 21518 21510
refl 21517
law 21520
subst 21519 6 8028 18875 21521
spec 16781 1 16782
subst 21435 113 14214 21523 21437
subst 21418 21517 21444 21522 21524
subst 21418 21444 21442 21516 21525
subst 21443 21416 21442 21526 21437
+ 21440 21448
+ 9010 127
+ 21529 19117
= 21530 1
+ 64 112
+ 1 21532
+ 8964 21533
+ 5972 127
+ 5 21535
+ 9010 21536
= 21537 1
+ 8964 21532
+ 1 21539
+ 9010 21535
+ 5 21541
= 21542 8
+ 9010 9730
+ 5972 18301
= 21544 21545
spec 19319 64 19320
spec 21546 112 21547
refl 21540
law 21549
subst 21543 21539 21441 21548 21550
spec 19319 1 19320
spec 18303 21532 21552
subst 21538 21540 21442 21551 21553
+ 112 21448
+ 8964 21555
+ 127 19117
+ 9010 21557
= 21558 18301
= 21557 1
+ 112 64
+ 1 21561
+ 127 5972
+ 5 21563
= 21564 8
spec 16781 64 16782
refl 21562
law 21567
subst 21565 21561 21532 21566 21568
spec 16802 64 16803
subst 21560 21562 21533 21569 21570
refl 21556
law 21572
subst 21559 21555 21533 21571 21573
+ 21529 1
+ 9010 128
= 21575 21576
+ 8966 5
+ 21578 1
= 21579 19315
all 21580
spec 23 8964 2092
spec 21581 112 21582
spec 21577 21448 21583
subst 21531 21556 21534 21574 21584
subst 21531 21534 21442 21554 21585
+ 21440 20080
+ 21529 20775
= 21588 21575
= 20775 1
= 20775 59
subst 21591 6 8028 18875 21392
subst 21590 21455 21448 21505 21592
refl 21587
law 21594
subst 21589 20080 21448 21593 21595
= 21414 21401
= 21413 1
= 21413 9477
subst 21599 6 8028 18875 21431
subst 21598 21456 21440 21490 21600
refl 21398
law 21602
subst 21597 21338 21440 21601 21603
subst 21415 21587 21528 21596 21604
subst 21415 21528 21442 21586 21605
subst 21415 21442 21416 21527 21606
subst 21415 21416 21399 21439 21607
mp 21400 21412 21608
mp 21372 21397 21609
mp 4416 2092 21610
intro 21611
gen 21612
mp 116 2092 21613
intro 21614
dne 21615
intro 21616
intro 21617
gen 21618
gen 21619
gen 21620
mp 227 21371 21621
intro 21622
+ 5 193
= 21624 0
= 193 0
imp 21625 21626
imp 217 21627
all 21628
= 18891 0
imp 21630 938
ind 217
mp 21631 21632 12483
= 9 0
nz 8
law 21635
s 18
= 21637 1
+ 17 6
= 1 21639
addS 5 1
law 21641
refl 21624
law 21643
subst 21640 21624 9 21642 21644
subst 21638 21624 0 2092 21645
mp 21634 21636 21646
intro 21647
dne 21648
intro 21649
intro 21650
gen 21651
mp 21629 21633 21652
gen 21653
mp 219 21623 21654
intro 21655
spec 13371 1 13372
mp 108 21657 2092
mp 187 21658 2092
mp 186 12489 21659
mp 204 21660 2092
mp 5508 12485 21661
intro 21662
dne 21663
intro 21664
intro 21665
gen 21666
gen 21667
mp 215 21656 21668
intro 21669
spec 1810 1 2092
= 4523 1
= 1 133
refl 135
law 21674
subst 21673 135 17 2092 21675
subst 4444 17 135 21676 4446
= 4523 128
+ 51 14214
+ 112 193
+ 127 6
= 1 21681
= 21681 1
+ 112 302
+ 127 8028
= 21685 1
+ 51 113
+ 51 8465
= 21688 302
refl 21687
law 21690
subst 21689 113 14214 21523 21691
+ 127 302
+ 51 128
= 21693 21694
spec 16793 51 16794
spec 21695 1 21696
subst 21686 21687 21679 21692 21697
= 21681 128
refl 21680
law 21700
subst 21699 193 302 18905 21701
subst 21683 21684 21679 21698 21702
subst 21682 21680 21679 21703 21701
+ 17134 1
+ 16541 5
= 21706 1
+ 16541 1
= 21708 21694
spec 8032 112 8033
spec 21709 1 21710
subst 21707 21687 21679 21692 21711
= 4523 13
refl 736
law 21714
subst 21713 369 17134 17339 21715
subst 21672 21705 21679 21712 21716
subst 21672 21679 21680 21704 21717
subst 21678 193 5 12671 21718
subst 21672 135 17 21677 21719
mp 1775 21671 21720
intro 21721
mp 1812 2092 21722
intro 21723
gen 21724
mp 196 3582 21725
intro 21726
dne 21727
mp 1778 2092 21728
intro 21729
= 112 113
= 1 5551
refl 5543
law 21733
subst 21732 5543 17 19265 21734
subst 21731 0 1 3569 21735
subst 4420 25 5 2092 21736
mp 37 2092 21737
intro 21738
dne 21739
mp 1778 2092 21740
intro 21741
mp 192 21730 21742
intro 21743
dne 21744
mp 1778 2092 21745
intro 21746
gen 21747
mp 107 2092 21748
intro 21749
dne 21750
intro 21751
intro 21752
gen 21753
gen 21754
mp 211 21670 21755
intro 21756
imp 1362 4321
all 21758
imp 206 21759
all 21760
imp 97 89
imp 21762 3497
all 21763
ind 206
mp 97 2092 3530
intro 21766
dne 21767
intro 21768
gen 21769
mp 21764 21765 21770
spec 175 1 2092
spec 174 17 21772
spec 21333 1 2092
= 633 6
imp 21775 89
all 21776
imp 21777 89
imp 706 21778
spec 175 17 2092
spec 21779 1 21780
mp 121 21781 2092
subst 4425 193 5 12671 21782
mp 1778 2092 21783
intro 21784
mp 358 21774 21785
mp 350 21773 21786
subst 20762 193 5 12671 21787
mp 3409 2092 21788
intro 21789
gen 21790
mp 196 3582 21791
intro 21792
dne 21793
mp 4321 2092 21794
intro 21795
spec 97 6 2092
subst 4377 0 1 3569 21797
mp 4321 2092 21798
intro 21799
mp 192 21796 21800
intro 21801
dne 21802
intro 21803
gen 21804
intro 21805
gen 21806
mp 21761 21771 21807
mp 207 21757 21808
intro 21809
imp 21626 89
= 6 193
imp 21812 89
all 21813
imp 21814 89
imp 21811 21815
imp 198 21816
all 21817
imp 938 89
= 0 193
imp 21820 89
all 21821
imp 21822 89
imp 21819 21823
ind 198
mp 938 2092 3533
intro 21826
dne 21827
intro 21828
mp 21824 21825 21829
= 193 193
spec 21813 1 2092
refl 193
law 21833
mp 21831 21832 21834
intro 21835
intro 21836
intro 21837
gen 21838
mp 21818 21830 21839
mp 199 21810 21840
intro 21841
spec 110 1 2092
spec 109 5 21843
subst 5063 5 1 2092 5321
mp 3566 21844 21845
mp 204 12490 21846
mp 5508 12485 21847
intro 21848
intro 21849
gen 21850
gen 21851
mp 190 21842 21852
intro 21853
nz 1
law 21855
= 21624 5541
+ 1 6
= 21858 18891
= 6 0
imp 21859 21860
+ 1 168
= 21862 13
= 168 5
imp 21863 21864
all 21865
spec 46 193 2092
spec 21866 0 21867
spec 21861 5 21868
= 21639 1
= 1 5543
refl 5541
law 21872
subst 21871 5541 5 5800 21873
subst 18841 5 5541 21874 2092
+ 17 8028
= 21876 1
+ 17 302
= 21878 18851
spec 16636 51 16637
spec 21879 1 21880
subst 21877 8030 18838 18849 21881
= 21639 25
subst 21883 193 302 18905 21644
subst 21870 17793 18838 21882 21884
subst 21870 18838 7 18880 21885
subst 21870 7 5541 21875 21886
mp 21857 21869 21887
mp 21626 21856 21888
mp 89 2092 21889
intro 21890
gen 21891
mp 179 2092 21892
intro 21893
dne 21894
intro 21895
gen 21896
mp 182 21854 21897
intro 21898
spec 21039 1 2092
+ 369 5
= 21901 193
= 1 135
refl 25
law 21904
subst 21903 25 5 2092 21905
subst 5063 5 25 21906 5321
= 21901 1
+ 51 42
s 25
s 135
= 1 21911
= 21911 1
+ 42 51
+ 5 112
+ 21915 51
= 21916 1
+ 1 18842
spec 17794 17 17796
+ 1 18860
+ 5 17322
= 21921 8
refl 21920
law 21923
subst 21922 18860 18842 19260 21924
+ 21915 1
= 21926 16634
spec 22 17 16355
spec 21927 51 21928
subst 21917 21920 21918 21925 21929
subst 21917 21918 21909 21919 21930
s 42
= 1 21916
+ 42 0
s 21934
+ 21915 0
s 21936
= 21937 193
add0 42
law 21939
refl 21935
law 21941
subst 21938 21934 42 21940 21942
addS 42 0
law 21944
subst 21917 21935 21932 21943 21945
refl 21914
law 21947
subst 21933 21914 21932 21946 21948
= 21911 193
spec 14215 1 14216
refl 21910
law 21952
subst 21950 25 42 21951 21953
subst 21913 21932 21914 21949 21954
subst 21913 21914 21909 21931 21955
subst 21912 21910 21909 21956 21953
+ 17134 5
= 21958 1
+ 51 135
= 21960 302
refl 18851
law 21962
subst 21961 25 42 21951 21963
= 21705 21687
spec 8032 17 8033
spec 21965 1 21966
subst 21959 18851 21909 21964 21967
= 21901 13
refl 169
law 21970
subst 21969 168 18842 19275 21971
subst 21908 18850 21909 21968 21972
subst 21908 21909 21910 21957 21973
subst 21902 25 5 21907 21974
mp 170 21900 21975
intro 21976
mp 21041 2092 21977
intro 21978
gen 21979
mp 107 2092 21980
intro 21981
dne 21982
intro 21983
gen 21984
gen 21985
mp 176 21899 21986
intro 21987
spec 130 1 2092
+ 113 5
= 21990 18
= 8466 113
= 8465 112
imp 21992 21993
= 13910 8
= 13909 5
imp 21995 21996
all 21997
spec 40 113 2092
spec 21998 17 21999
spec 21994 5 22000
+ 8465 17
= 22002 1
+ 1 21915
+ 133 5
= 1 22005
= 22005 1
+ 17 127
+ 22008 5
= 22009 1
+ 5 14214
spec 32 112 16652
+ 17 8465
= 22013 25
refl 16634
law 22015
subst 22014 113 14214 21523 22016
+ 22008 1
+ 17 128
= 22018 22019
spec 16314 112 16315
spec 22020 1 22021
subst 22010 16634 22011 22017 22022
subst 22010 22011 22004 22012 22023
= 22005 13
spec 16781 5 16782
refl 159
law 22027
subst 22025 135 21915 22026 22028
subst 22007 21926 22004 22024 22029
subst 22006 159 22004 22030 22028
+ 14214 5
+ 21445 17
= 22033 1
+ 1 135
+ 5 133
= 22036 8
refl 22035
law 22038
subst 22037 135 21915 22026 22039
+ 21445 1
= 22041 16801
spec 22 112 16355
spec 22042 5 22043
subst 22034 22035 22004 22040 22044
= 22002 42
refl 21990
law 22047
subst 22046 113 14214 21523 22048
subst 22003 22032 22004 22045 22049
subst 22003 22004 159 22031 22050
subst 22003 159 18 2092 22051
mp 21991 22001 22052
mp 114 21989 22053
intro 22054
mp 132 2092 22055
intro 22056
gen 22057
mp 162 2092 22058
intro 22059
dne 22060
intro 22061
gen 22062
gen 22063
gen 22064
mp 167 21988 22065
intro 22066
+ 9466 1
= 22068 146
imp 22069 89
all 22070
imp 22071 89
+ 9468 1
= 22073 9466
imp 22074 89
all 22075
imp 22076 89
+ 8964 9477
+ 9466 22078
= 22079 146
spec 22075 22078 2092
+ 9010 64
+ 9468 22082
= 22083 6005
= 1 16212
refl 546
law 22086
subst 22085 546 127 2092 22087
subst 11000 127 546 22088 11139
* 16212 5
+ 9010 22090
+ 9468 22091
* 16212 1
= 22092 22093
= 1 8465
refl 113
law 22096
subst 22095 113 17 2092 22097
subst 4444 17 113 22098 4446
= 22092 1
+ 8964 8966
+ 9506 22101
+ 64 22102
* 546 113
* 16212 8465
= 1 22105
= 22105 1
+ 5 435
* 22108 14214
+ 17 583
* 22110 21445
= 22111 1
+ 64 8964
+ 9506 8966
+ 22113 22114
+ 5972 9010
+ 6938 8983
+ 22116 22117
= 22118 1
+ 8964 22114
+ 64 22120
+ 9010 22117
+ 5972 22122
= 22123 9730
+ 9010 16286
+ 6938 18301
= 22125 22126
spec 19319 9506 19320
spec 22127 8966 22128
refl 22121
law 22130
subst 22124 22120 22102 22129 22131
+ 22116 1
= 22133 21545
spec 10642 8964 10643
spec 22134 22114 22135
subst 22119 22121 22103 22132 22136
* 5 14214
* 435 14214
+ 22138 22139
* 17 21445
* 583 21445
+ 22141 22142
= 22143 1
+ 22113 22139
+ 22116 22142
= 22146 22133
= 22142 1
+ 9514 9466
+ 6946 9468
= 22150 1
+ 9506 9466
+ 6938 9468
= 22153 16286
refl 22152
law 22155
subst 22154 9466 8966 9471 22156
+ 1 9468
= 22150 22158
refl 22149
law 22160
subst 22159 9514 9506 9519 22161
subst 22151 22152 22114 22157 22162
* 583 8
+ 6946 5955
= 22164 22165
spec 9594 1 9595
spec 22166 112 22167
subst 22148 22149 22114 22163 22168
refl 22145
law 22170
subst 22147 22139 22114 22169 22171
+ 1 22142
= 22143 22173
= 22141 1
+ 59 8964
+ 69 9010
= 22177 19139
refl 22176
law 22179
subst 22178 59 64 9744 22180
spec 72 112 10163
subst 22175 22176 22113 22181 22182
refl 22140
law 22184
subst 22174 22138 22113 22183 22185
subst 22144 22145 22115 22172 22186
* 22110 1
+ 70 5955
= 22188 22189
spec 9778 435 9779
spec 22190 14214 22191
subst 22112 22140 22115 22187 22192
subst 22112 22115 22103 22137 22193
* 22108 113
* 22110 8465
= 22196 22188
refl 22195
law 22198
subst 22197 113 14214 21523 22199
* 1 8465
= 22105 22201
spec 8133 5 8134
refl 22104
law 22204
subst 22202 546 22108 22203 22205
subst 22107 22195 22109 22200 22206
subst 22107 22109 22103 22194 22207
subst 22106 22104 22103 22208 22205
+ 9506 8964
+ 64 22210
+ 8966 22211
+ 6938 9010
+ 5972 22213
+ 8983 22214
= 22215 1
+ 8966 22210
+ 64 22217
+ 8983 22213
+ 5972 22219
= 22220 9730
= 22219 1
+ 8966 8964
+ 9506 22223
+ 8983 9010
+ 6938 22225
= 22226 16286
+ 8983 1
+ 1 8983
= 22228 22229
spec 15 8966 2092
spec 22230 8964 22231
refl 22224
law 22233
subst 22227 22223 22101 22232 22234
+ 8983 16286
+ 6938 22228
= 22236 22237
+ 9004 8
+ 9004 1
+ 5 22240
= 22239 22241
all 22242
spec 34 8966 2092
spec 22243 9506 22244
spec 22238 8964 22245
subst 22222 22224 22102 22235 22246
refl 22218
law 22248
subst 22221 22217 22102 22247 22249
+ 8983 9730
+ 5972 22228
= 22251 22252
spec 22243 64 22244
spec 22253 22210 22254
subst 22216 22218 22103 22250 22255
* 546 1
+ 8964 22257
+ 8966 22258
+ 8983 22091
= 22260 22228
= 22091 1
+ 64 9506
+ 8964 22263
+ 5972 6938
+ 9010 22265
= 22266 1
+ 8964 9506
+ 64 22268
+ 9010 6938
+ 5972 22270
= 22271 9730
spec 19140 9506 19141
refl 22269
law 22274
subst 22272 22268 22210 22273 22275
spec 21546 9506 21547
subst 22267 22269 22211 22276 22277
= 22091 18301
= 22090 1
* 22108 1
* 22110 5
= 22282 1
+ 59 9514
+ 69 6946
= 22285 1
+ 64 9514
+ 5972 6946
= 22288 9730
refl 22287
law 22290
subst 22289 9514 9506 9519 22291
= 22285 10177
refl 22284
law 22294
subst 22293 59 64 9744 22295
subst 22286 22287 22263 22292 22296
spec 22190 1 22191
subst 22283 22284 22263 22297 22298
= 22090 64
refl 22257
law 22301
subst 22300 546 22108 22203 22302
subst 22280 22281 22263 22299 22303
refl 22258
law 22305
subst 22279 22257 22263 22304 22306
subst 22262 22264 22211 22278 22307
refl 22259
law 22309
subst 22261 22258 22211 22308 22310
+ 1 22091
= 22092 22312
+ 9466 22258
refl 22314
law 22315
subst 22313 9466 8966 9471 22316
subst 22100 22259 22212 22311 22317
subst 22100 22212 22103 22256 22318
subst 22100 22103 22104 22209 22319
subst 22094 113 17 22099 22320
subst 22084 546 127 22089 22321
mp 22080 22081 22322
intro 22323
mp 22077 2092 22324
intro 22325
gen 22326
mp 116 2092 22327
intro 22328
dne 22329
mp 22072 2092 22330
intro 22331
gen 22332
mp 131 2092 22333
intro 22334
dne 22335
intro 22336
intro 22337
gen 22338
gen 22339
gen 22340
gen 22341
mp 158 22067 22342
intro 22343
+ 1081 1
= 22345 133
imp 22346 89
all 22347
imp 22348 89
+ 3999 1
= 22350 1081
imp 22351 89
all 22352
imp 22353 89
+ 1081 8
= 22355 133
spec 22352 8 2092
+ 3999 18
= 22358 14214
+ 16212 1
= 22358 22360
= 22358 1
+ 112 435
+ 5 22363
+ 1 22364
+ 546 113
+ 16212 8465
= 1 22367
= 22367 1
+ 22108 14214
+ 22110 21445
= 22371 1
+ 1 22363
+ 5 22373
spec 32 22363 16652
+ 435 14214
+ 5 22376
+ 583 21445
+ 17 22378
= 22379 25
= 22378 1
+ 1 1081
+ 5 3999
= 22383 8
spec 8133 112 8134
refl 22382
law 22386
subst 22384 1081 22363 22385 22387
+ 583 8
+ 5 1152
= 22389 22390
spec 7994 1 7995
spec 22391 112 22392
subst 22381 22382 22373 22388 22393
refl 22377
law 22395
subst 22380 22376 22373 22394 22396
+ 22110 1
+ 17 1152
= 22398 22399
spec 16314 435 16315
spec 22400 14214 22401
subst 22372 22377 22374 22397 22402
subst 22372 22374 22365 22375 22403
+ 22108 113
+ 22110 8465
= 22406 22398
refl 22405
law 22408
subst 22407 113 14214 21523 22409
+ 1 8465
= 22367 22411
refl 22366
law 22413
subst 22412 546 22108 22203 22414
subst 22369 22405 22370 22410 22415
subst 22369 22370 22365 22404 22416
subst 22368 22366 22365 22417 22414
+ 22363 13
+ 127 583
+ 22420 16364
= 22421 1
+ 1 22108
+ 112 22423
+ 5 22110
+ 127 22425
= 22426 1
+ 112 22108
+ 1 22428
+ 127 22110
+ 5 22430
= 22431 8
+ 127 25
= 22433 22019
spec 16793 5 16794
spec 22434 435 22435
refl 22429
law 22437
subst 22432 22428 22364 22436 22438
spec 16802 22108 16803
subst 22427 22429 22365 22439 22440
+ 435 13
+ 112 22442
+ 583 16364
+ 127 22444
= 22445 128
= 22444 1
+ 1 546
+ 5 16212
= 22449 8
refl 22448
law 22451
subst 22450 546 22108 22203 22452
spec 22391 5 22392
subst 22447 22448 22423 22453 22454
refl 22443
law 22456
subst 22446 22442 22423 22455 22457
+ 22420 1
+ 127 1152
= 22459 22460
+ 546 1
= 22462 16790
all 22463
spec 23 112 2092
spec 22464 435 22465
spec 22461 13 22466
subst 22422 22443 22424 22458 22467
subst 22422 22424 22365 22441 22468
+ 22363 8
+ 22420 18
= 22471 22459
refl 22470
law 22473
subst 22472 8 13 16594 22474
+ 1 18
= 22358 22476
refl 22355
law 22478
subst 22477 1081 22363 22385 22479
subst 22362 22470 22419 22475 22480
subst 22362 22419 22365 22469 22481
subst 22362 22365 22366 22418 22482
subst 22361 113 17 22099 22483
subst 22359 546 127 22089 22484
mp 22356 22357 22485
intro 22486
mp 22354 2092 22487
intro 22488
gen 22489
mp 116 2092 22490
intro 22491
dne 22492
mp 22349 2092 22493
intro 22494
gen 22495
mp 131 2092 22496
intro 22497
dne 22498
intro 22499
intro 22500
gen 22501
gen 22502
gen 22503
gen 22504
mp 145 22344 22505
intro 22506
= 8467 17
spec 20955 8 2092
+ 435 18
= 22510 1
= 22510 13
= 1 13909
subst 22513 8465 112 2092 14038
subst 3883 112 8465 22514 3885
+ 1 21445
+ 13909 5
= 1 22517
= 22517 1
+ 14211 5
= 22520 1
+ 5 11115
spec 32 127 16652
+ 17 546
= 22524 25
spec 10622 1 10623
refl 16801
law 22527
subst 22525 128 11115 22526 22528
+ 14211 1
+ 17 2648
= 22530 22531
spec 16314 127 16315
spec 22532 1 22533
subst 22521 16801 22522 22529 22534
subst 22521 22522 22516 22523 22535
= 22517 13
spec 10622 5 10623
refl 8466
law 22539
subst 22537 8465 21445 22538 22540
subst 22519 22041 22516 22536 22541
subst 22518 8466 22516 22542 22540
+ 127 13
+ 435 16364
= 22545 1
+ 5 13909
= 22547 8
refl 22411
law 22549
subst 22548 8465 21445 22538 22550
all 22391
spec 34 127 2092
spec 22552 1 22553
spec 16792 5 22554
subst 22546 22411 22516 22551 22555
= 22510 2648
refl 8467
law 22558
subst 22557 8 13 16594 22559
subst 22511 22544 22516 22556 22560
subst 22511 22516 8466 22543 22561
subst 22512 8465 112 22515 22562
subst 22511 113 17 22099 22563
mp 22508 22509 22564
intro 22565
mp 20957 2092 22566
intro 22567
gen 22568
mp 116 2092 22569
intro 22570
dne 22571
mp 15896 2092 22572
intro 22573
gen 22574
mp 116 2092 22575
intro 22576
dne 22577
intro 22578
intro 22579
gen 22580
gen 22581
gen 22582
mp 126 22507 22583
intro 22584
= 5541 1
spec 106 0 2092
= 5543 1
subst 22588 5 1 2092 5800
mp 22586 22587 22589
intro 22590
intro 22591
gen 22592
gen 22593
mp 111 22585 22594
intro 22595
= 18886 193
spec 100 51 2092
= 1 6
subst 22599 193 302 18905 21834
subst 18890 302 193 22600 18888
mp 22597 22598 22601
intro 22602
gen 22603
mp 103 22596 22604
intro 22605
spec 95 1 2092
spec 3 1 2092
mp 3 22607 22608
intro 22609
gen 22610
mp 98 22606 22611
intro 22612
= 18891 1
spec 90 0 2092
mp 22614 22615 18895
intro 22616
gen 22617
mp 93 22613 22618
intro 22619
* 69 193
* 17 221
= 22621 22622
imp 84 22623
all 22624
* 1 0
* 5 22626
= 1048 22627
ind 84
* 69 0
= 22630 1
* 17 0
= 22632 70
= 1 12576
mul0 1
law 22635
refl 22626
law 22637
subst 22634 22626 0 22636 22638
refl 12576
law 22640
subst 22633 0 22626 22639 22641
= 1 22632
mul0 5
law 22644
subst 22643 12576 0 22645 22641
subst 3524 12576 22627 22642 22646
mul0 59
law 22648
subst 22631 0 22627 22647 22649
mp 22628 22629 22650
* 419 6
= 22652 1
+ 82 69
* 419 5
+ 22655 419
= 22656 1
+ 83 69
+ 19560 419
= 22659 1
+ 59 5
* 17 22661
+ 69 17
* 112 22663
= 22664 324
= 1 21419
mulS 5 1
law 22667
refl 221
law 22669
subst 22666 221 22661 22668 22670
refl 22662
law 22672
subst 22665 22661 221 22671 22673
= 1 22664
* 112 890
+ 19560 324
= 22676 22677
spec 17192 59 17193
spec 22678 5 22679
subst 22675 22662 22658 22680 22673
subst 22660 22662 22622 22674 22681
= 22656 18647
refl 22654
law 22684
subst 22683 82 83 2092 22685
subst 22657 22658 22622 22682 22686
mulS 69 1
law 22688
subst 22653 22654 22622 22687 22689
intro 22690
gen 22691
mp 22625 22651 22692
gen 22693
gen 22694
mp 87 22620 22695
intro 22696
* 7151 5
= 22698 1
* 1 18
* 5 7151
= 22701 1
+ 9741 64
+ 8964 5972
= 22704 1
+ 70 64
+ 148 5972
= 22707 12511
spec 66 1 2092
spec 65 5 22709
refl 22706
law 22711
subst 22708 64 59 22710 22712
= 22704 21499
spec 65 17 22709
refl 22703
law 22716
subst 22714 9741 70 22715 22717
subst 22705 22706 77 22713 22718
* 5 113
+ 8964 59
= 22720 22721
spec 73 17 16454
spec 22722 5 22723
subst 22702 22703 77 22719 22724
* 7151 1
* 1 7151
= 22726 22727
spec 66 18 2092
spec 22728 1 22729
subst 22699 22700 77 22725 22730
gen 22731
gen 22732
gen 22733
mp 81 22697 22734
intro 22735
* 17 21624
+ 69 220
= 22737 22738
imp 72 22739
all 22740
* 5 18891
+ 59 12576
= 22742 22743
ind 72
* 17 5541
= 22746 1
= 69 1
+ 59 0
+ 69 0
= 22750 890
refl 22749
law 22752
subst 22751 0 12576 22646 22753
= 1 22750
add0 59
law 22756
subst 22755 22749 59 22757 22753
subst 22748 22749 22743 22754 22758
= 22746 70
refl 22742
law 22761
subst 22760 18891 1 18895 22762
subst 22747 59 22743 22759 22763
mp 22744 22745 22764
* 112 21639
= 22766 1
* 17 9
* 112 21637
= 22769 1
+ 68 17
* 112 18
+ 22772 112
= 22773 1
+ 71 17
+ 419 148
+ 22776 112
= 22777 1
+ 70 17
+ 69 22779
+ 148 112
+ 419 22781
= 22782 911
mulS 17 1
law 22784
subst 21339 220 22779 22785 21341
refl 22780
law 22787
subst 22783 22779 220 22786 22788
+ 22776 1
+ 419 12511
= 22790 22791
+ 3034 5
+ 22793 1
+ 3034 8
= 22794 22795
all 22796
spec 23 69 2092
spec 22797 70 22798
spec 22792 17 22799
subst 22778 22780 22738 22789 22800
= 22773 14214
refl 22771
law 22803
subst 22802 68 71 2092 22804
subst 22774 22775 22738 22801 22805
mulS 17 8
law 22807
subst 22770 22771 22738 22806 22808
= 22766 324
refl 22737
law 22811
subst 22810 21624 9 21642 22812
subst 22767 22768 22738 22809 22813
intro 22814
gen 22815
mp 22741 22765 22816
gen 22817
gen 22818
mp 75 22736 22819
intro 22820
= 221 20412
imp 65 22822
all 22823
= 22626 48
ind 65
= 12576 1
* 0 5
= 1 22828
spec 49 1 2092
refl 48
law 22831
subst 22829 48 0 22830 22832
subst 22827 0 48 22833 22636
mp 22825 22826 22834
= 21419 1
= 22663 1
+ 64 5
= 1 13387
spec 62 1 2092
spec 61 5 22840
refl 20412
law 22842
subst 22839 20412 22838 22841 22843
= 22663 42
refl 22661
law 22846
subst 22845 59 64 2092 22847
subst 22837 22838 20412 22844 22848
subst 22836 22661 20412 22849 22668
intro 22850
gen 22851
mp 22824 22835 22852
gen 22853
mp 67 22821 22854
intro 22855
* 6 193
+ 221 193
= 22857 22858
imp 61 22859
all 22860
+ 22626 0
= 20530 22862
ind 61
= 20534 1
+ 12576 0
= 1 22866
add0 22626
law 22868
refl 22862
law 22870
subst 22867 22862 22626 22869 22871
subst 3524 22626 22862 22872 22639
subst 22865 0 22862 22873 20538
mp 22863 22864 22874
* 168 6
= 22876 1
+ 267 168
= 22878 1
+ 60 6
+ 69 5
+ 22881 168
= 22882 1
+ 60 5
s 22884
+ 22881 17
s 22886
= 22887 1
+ 22661 1
s 22889
+ 22663 5
s 22891
= 22892 1
+ 22661 193
+ 22663 6
= 22895 21858
refl 22894
law 22897
subst 22896 22661 221 22671 22898
= 1 22895
addS 22661 1
law 22901
subst 22900 22894 22890 22902 22898
subst 22893 22894 22858 22899 22903
= 22887 193
+ 22881 1
+ 890 5
= 22906 22907
+ 516 1
+ 911 5
= 22909 22910
all 22911
spec 29 59 2092
spec 22912 1 22913
spec 22908 5 22914
refl 22885
law 22916
subst 22905 22884 22889 22915 22917
subst 22888 22890 22858 22904 22918
addS 60 5
law 22920
subst 22883 22885 22858 22919 22921
= 22878 21862
subst 22923 58 60 2092 20654
subst 22879 22880 22858 22922 22924
mulS 6 1
law 22926
subst 22877 20652 22858 22925 22927
intro 22928
gen 22929
mp 22861 22875 22930
gen 22931
mp 63 22856 22932
intro 22933
* 51 193
= 22935 193
imp 56 22936
all 22937
* 51 0
= 22939 0
ind 56
mul0 51
law 22942
mp 22940 22941 22943
* 51 6
= 22945 1
+ 55 51
+ 233 51
= 22948 1
+ 55 0
s 22950
+ 233 0
s 22952
= 22953 1
s 55
= 234 193
refl 22955
law 22957
subst 22956 55 1 2092 22958
= 22953 193
add0 55
law 22961
refl 22951
law 22963
subst 22960 22950 55 22962 22964
subst 22954 22955 193 22959 22965
addS 55 0
law 22967
subst 22949 22951 193 22966 22968
mulS 51 1
law 22970
subst 22946 22947 193 22969 22971
intro 22972
gen 22973
mp 22938 22944 22974
mp 57 22934 22975
intro 22976
= 5805 1
+ 22626 1
+ 12576 5
= 22980 1
= 22980 13
refl 22979
law 22983
subst 22982 22626 0 22636 22984
subst 22981 2 1 22608 22985
mulS 1 0
law 22987
subst 22978 22979 1 22986 22988
gen 22989
mp 54 22977 22990
intro 22991
* 0 193
= 22993 0
imp 49 22994
all 22995
* 0 0
= 22997 0
ind 49
mul0 0
law 23000
mp 22998 22999 23001
* 0 6
= 23003 1
+ 48 0
+ 22828 0
= 23006 1
add0 48
law 23008
subst 23007 48 0 2092 23009
mulS 0 1
law 23011
subst 23004 23005 0 23010 23012
intro 23013
gen 23014
mp 22996 23002 23015
mp 50 22992 23016
intro 23017
= 113 25
imp 23019 4416
= 128 8
imp 23021 21352
all 23022
spec 40 17 2092
spec 23023 5 23024
spec 23020 1 23025
= 135 1
= 21915 1
spec 14 5 18887
subst 23028 13 8 23029 2092
subst 23027 42 8 23030 21951
mp 36 23026 23031
intro 23032
gen 23033
gen 23034
gen 23035
mp 47 23018 23036
intro 23037
+ 17 193
= 23039 21624
imp 23040 37
imp 38 23041
all 23042
= 5541 18891
imp 23044 104
ind 38
subst 22588 18891 1 18895 2092
subst 5173 5541 1 23047 21874
intro 23048
mp 23045 23046 23049
= 21910 9
inj 25 8
law 23052
+ 112 6
= 23054 1
subst 23055 21624 9 21642 2092
= 1 23054
addS 17 1
law 23058
refl 23039
law 23060
subst 23057 23039 21910 23059 23061
subst 21913 23039 9 23056 23062
mp 23051 23053 23063
mp 36 2092 23064
intro 23065
intro 23066
gen 23067
mp 23043 23050 23068
gen 23069
gen 23070
mp 41 23038 23071
intro 23072
+ 112 18
= 23074 1
+ 7151 5
= 23076 1
+ 16364 1
+ 17 112
+ 23079 1
= 23080 17053
spec 16314 17 16315
spec 23081 1 23082
= 23076 13
spec 14215 5 14216
refl 19
law 23086
subst 23084 18 16364 23085 23087
subst 23077 23078 31 23083 23088
= 1 23076
+ 7151 1
= 23091 17052
spec 8469 5 8470
spec 23092 1 23093
subst 23090 19 20 23094 23087
subst 23075 19 31 23089 23095
gen 23096
gen 23097
gen 23098
mp 35 23073 23099
intro 23100
+ 17 13
+ 135 17
= 1 23103
spec 8469 1 8470
spec 16313 5 23105
refl 26
law 23107
subst 23104 26 23102 23106 23108
= 23074 113
refl 20
law 23111
subst 23110 8 13 16594 23112
subst 23075 23102 26 23109 23113
subst 23077 20 26 23114 23094
gen 23115
gen 23116
gen 23117
mp 30 23101 23118
intro 23119
+ 18 193
+ 17 21624
= 23121 23122
imp 21 23123
all 23124
+ 8 0
+ 5 18891
= 23126 23127
ind 21
+ 18 0
= 23130 1
= 18 25
= 1 5541
refl 18891
law 23134
subst 23133 18891 1 18895 23135
subst 23132 1 18891 23136 5347
add0 8
law 23138
subst 23131 8 23127 23137 23139
mp 23128 23129 23140
+ 7151 6
= 23142 1
s 19
s 23076
= 23145 1
s 20
s 23074
= 23148 1
+ 17 9
+ 112 21637
= 23151 113
refl 23150
law 23153
subst 23152 9 21624 21645 23154
= 1 23151
addS 17 8
law 23157
subst 23156 23150 23147 23158 23154
subst 23149 23150 23122 23155 23159
= 23145 193
refl 23144
law 23162
subst 23161 19 20 2092 23163
subst 23146 23147 23122 23160 23164
addS 18 1
law 23166
subst 23143 23144 23122 23165 23167
intro 23168
gen 23169
mp 23125 23141 23170
gen 23171
gen 23172
mp 24 23120 23173
intro 23174
= 21624 18833
imp 14 23176
all 23177
= 18891 2
ind 14
= 1 12100
refl 2
law 23182
subst 23181 2 1 22608 23183
subst 22586 1 2 23184 18895
mp 23179 23180 23185
s 13
= 1 18836
spec 11 1 2092
spec 10 5 23189
subst 23188 18833 23187 23190 18907
= 21637 193
refl 9
law 23193
subst 23192 8 13 2092 23194
subst 21638 23187 18833 23191 23195
subst 21870 9 18833 23196 21642
intro 23197
gen 23198
mp 23178 23186 23199
gen 23200
mp 16 23175 23201
intro 23202
+ 6 193
s 21624
= 23204 23205
imp 10 23206
all 23207
+ 193 0
= 23209 18892
ind 10
+ 6 0
= 23212 1
subst 21812 1 18891 23136 21834
add0 193
law 23215
subst 23213 193 18892 23214 23216
mp 23210 23211 23217
+ 168 6
= 23219 1
s 7
s 18839
= 23222 1
s 9
s 21637
= 23225 193
refl 23224
law 23227
subst 23226 9 21624 21645 23228
= 23222 193
refl 23221
law 23231
subst 23230 7 9 2092 23232
subst 23223 23224 23205 23229 23233
addS 6 1
law 23235
subst 23220 23221 23205 23234 23236
intro 23237
gen 23238
mp 23208 23218 23239
gen 23240
mp 12 23203 23241
intro 23242
+ 0 193
= 23244 193
imp 3 23245
all 23246
+ 0 0
= 23248 0
ind 3
mp 23249 23250 5443
+ 0 6
= 23252 1
s 2
s 12100
= 23255 193
refl 23254
law 23257
subst 23256 2 1 2092 23258
addS 0 1
law 23260
subst 23253 23254 193 23259 23261
intro 23262
gen 23263
mp 23247 23251 23264
mp 4 23243 23265"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 11
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 5
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 6
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 11
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 2
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 1
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 6
theorem result11 : part11.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part11.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 11 result8
    (link Peanis.Theory.pa target part8.rest 2 result9
    (link Peanis.Theory.pa target part9.rest 1 result10
    (link Peanis.Theory.pa target part10.rest 6 result11 bodyOk))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n0) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n3) + n9) = (Nat.succ ((Nat.succ n0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ n1)) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n8))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((n4 = 0) → (n5 = 0)) → ((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = n4) → False)) → False) → ((∀ n7 : Nat, (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = n4) → False)) → False) → ((((n4 * n5) + n7) = n3) → False)) → False) → False)) → False)) → False)) → False) → ((((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ n0)) + n7) = n1) → False)) → False) → (n6 = 0)) → ((((∀ n7 : Nat, (((n1 + n7) = (Nat.succ n0)) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((((n1 + n7) = (Nat.succ n0)) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ n0)) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n12))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n1) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n1) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n1) * n12))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n7) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n9 * n10) * n6) = n8) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n2 = (n5 * n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n0)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n3) + n9) = (Nat.succ ((Nat.succ n0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n3)))))))) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ n1))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n8))) + n4)))))))) ∧ ((((n4 = 0) → (n5 = 0)) ∧ ((∃ n7 : Nat, (((Nat.succ 0) + n7) = n4)) → (∃ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = n4)) ∧ (((n4 * n5) + n7) = n3))))) ∧ ((((∃ n7 : Nat, (((Nat.succ (Nat.succ n0)) + n7) = n1)) → (n6 = 0)) ∧ ((∃ n7 : Nat, ((n1 + n7) = (Nat.succ n0))) → (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (((n1 + n7) = (Nat.succ n0)) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ n0))) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n12))) + n8)))))))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n1)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n1) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n1) * n12))) + n9)))))))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n7)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)))))))) ∧ (((n9 * n10) * n6) = n8))))))))))) ∧ (n2 = (n5 * n6))))))))))))) :=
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
