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
all 361
= 115 72
imp 363 9
all 364
imp 365 9
= 24 104
imp 367 9
all 368
imp 369 9
imp 370 68
all 371
all 372
* 117 5
s 374
= 115 375
imp 376 9
all 377
imp 378 9
* 3 375
+ 380 113
= 13 381
imp 382 9
all 383
imp 384 9
imp 385 9
imp 379 386
imp 387 9
imp 388 9
imp 373 389
imp 390 9
imp 391 9
imp 22 392
imp 393 9
imp 394 9
all 395
imp 396 9
imp 397 9
all 398
imp 399 9
= 24 76
imp 401 9
all 402
imp 403 9
imp 404 68
all 405
all 406
* 173 5
s 408
= 236 409
imp 410 9
all 411
imp 412 9
* 3 409
+ 414 39
= 13 415
imp 416 9
all 417
imp 418 9
imp 419 9
imp 413 420
imp 421 9
imp 422 9
imp 407 423
imp 424 9
imp 425 9
imp 22 426
imp 427 9
imp 428 9
all 429
imp 430 9
imp 431 9
all 432
imp 433 9
s 73
+ 435 3
= 436 113
imp 437 9
all 438
imp 439 9
imp 440 179
+ 113 3
= 442 73
imp 443 9
all 444
imp 445 9
+ 116 32
= 447 76
s 227
= 24 449
imp 450 9
all 451
imp 452 9
imp 453 68
all 454
all 455
s 238
* 457 5
s 458
= 115 459
imp 460 9
all 461
imp 462 9
* 3 459
+ 464 113
= 13 465
imp 466 9
all 467
imp 468 9
imp 469 9
imp 463 470
imp 471 9
imp 472 9
imp 456 473
imp 474 9
imp 475 9
imp 22 476
imp 477 9
imp 478 9
all 479
imp 480 9
imp 481 9
all 482
imp 483 9
= 24 197
imp 485 9
all 486
imp 487 9
imp 488 68
all 489
all 490
s 25
* 492 5
s 493
= 236 494
imp 495 9
all 496
imp 497 9
* 3 494
+ 499 39
= 13 500
imp 501 9
all 502
imp 503 9
imp 504 9
imp 498 505
imp 506 9
imp 507 9
imp 491 508
imp 509 9
imp 510 9
imp 22 511
imp 512 9
imp 513 9
all 514
imp 515 9
imp 516 9
all 517
imp 518 9
imp 519 308
imp 520 9
imp 521 9
imp 484 522
imp 523 9
imp 524 9
imp 448 525
imp 526 9
imp 527 9
all 528
imp 529 9
imp 530 9
all 531
imp 532 9
imp 533 9
all 534
imp 535 9
imp 536 9
all 537
imp 538 9
imp 446 539
imp 540 9
imp 441 541
imp 542 9
= 74 240
imp 544 9
all 545
imp 546 9
+ 245 72
= 13 548
imp 549 9
all 550
imp 551 9
imp 552 9
imp 547 553
imp 554 9
imp 555 9
imp 234 556
imp 557 9
imp 558 9
imp 22 559
imp 560 9
imp 561 9
all 562
imp 563 9
imp 564 9
all 565
imp 566 9
= 24 198
imp 568 9
all 569
imp 570 9
imp 571 68
all 572
all 573
s 492
* 575 5
s 576
= 115 577
imp 578 9
all 579
imp 580 9
* 3 577
+ 582 113
= 13 583
imp 584 9
all 585
imp 586 9
imp 587 9
imp 581 588
imp 589 9
imp 590 9
imp 574 591
imp 592 9
imp 593 9
imp 22 594
imp 595 9
imp 596 9
all 597
imp 598 9
imp 599 9
all 600
imp 601 9
s 105
+ 603 3
= 604 75
imp 605 9
all 606
imp 607 9
imp 608 179
+ 75 3
= 610 105
imp 611 9
all 612
imp 613 9
+ 237 32
= 615 198
v n18
s 617
= 24 618
imp 619 9
all 620
imp 621 9
imp 622 68
all 623
all 624
v n16
s 626
s 627
* 628 5
s 629
= 115 630
imp 631 9
all 632
imp 633 9
* 3 630
+ 635 113
= 13 636
imp 637 9
all 638
imp 639 9
imp 640 9
imp 634 641
imp 642 9
imp 643 9
imp 625 644
imp 645 9
imp 646 9
imp 22 647
imp 648 9
imp 649 9
all 650
imp 651 9
imp 652 9
all 653
imp 654 9
v n17
= 24 656
imp 657 9
all 658
imp 659 9
imp 660 68
all 661
all 662
* 189 5
s 664
= 236 665
imp 666 9
all 667
imp 668 9
* 3 665
+ 670 39
= 13 671
imp 672 9
all 673
imp 674 9
imp 675 9
imp 669 676
imp 677 9
imp 678 9
imp 663 679
imp 680 9
imp 681 9
imp 22 682
imp 683 9
imp 684 9
all 685
imp 686 9
imp 687 9
all 688
imp 689 9
imp 690 308
imp 691 9
imp 692 9
imp 655 693
imp 694 9
imp 695 9
imp 616 696
imp 697 9
imp 698 9
all 699
imp 700 9
imp 701 9
all 702
imp 703 9
imp 704 9
all 705
imp 706 9
imp 707 9
all 708
imp 709 9
imp 614 710
imp 711 9
imp 609 712
imp 713 9
= 171 302
imp 715 9
imp 714 716
imp 717 9
imp 718 9
imp 170 719
imp 720 9
imp 721 9
imp 602 722
imp 723 9
imp 724 9
imp 567 725
imp 726 9
imp 727 9
all 728
imp 729 9
imp 730 9
all 731
imp 732 9
imp 733 9
all 734
imp 735 9
imp 736 9
all 737
imp 738 9
* 32 5
* 13 3
= 740 741
imp 739 742
imp 543 743
imp 434 744
imp 400 745
imp 366 746
all 747
all 748
all 749
all 750
all 751
all 752
+ 32 13
= 754 39
= 115 39
imp 756 9
all 757
imp 758 9
imp 759 147
+ 39 3
= 761 113
imp 762 9
all 763
imp 764 9
+ 171 32
= 766 116
= 115 494
imp 768 9
all 769
imp 770 9
+ 499 113
= 13 772
imp 773 9
all 774
imp 775 9
imp 776 9
imp 771 777
imp 778 9
imp 779 9
imp 491 780
imp 781 9
imp 782 9
imp 22 783
imp 784 9
imp 785 9
all 786
imp 787 9
imp 788 9
all 789
imp 790 9
= 24 237
imp 792 9
all 793
imp 794 9
imp 795 68
all 796
all 797
* 105 5
s 799
= 236 800
imp 801 9
all 802
imp 803 9
* 3 800
+ 805 39
= 13 806
imp 807 9
all 808
imp 809 9
imp 810 9
imp 804 811
imp 812 9
imp 813 9
imp 798 814
imp 815 9
imp 816 9
imp 22 817
imp 818 9
imp 819 9
all 820
imp 821 9
imp 822 9
all 823
imp 824 9
* 302 113
= 826 13
imp 827 9
imp 301 828
imp 829 9
imp 830 9
imp 825 831
imp 832 9
imp 833 9
imp 791 834
imp 835 9
imp 836 9
imp 767 837
imp 838 9
imp 839 9
all 840
imp 841 9
imp 842 9
all 843
imp 844 9
imp 845 9
all 846
imp 847 9
imp 848 9
all 849
imp 850 9
imp 765 851
imp 852 9
imp 760 853
imp 854 9
s 114
+ 856 3
= 857 39
imp 858 9
all 859
imp 860 9
imp 861 179
= 761 114
imp 863 9
all 864
imp 865 9
= 766 117
imp 825 308
imp 868 9
imp 869 9
imp 602 870
imp 871 9
imp 872 9
imp 867 873
imp 874 9
imp 875 9
all 876
imp 877 9
imp 878 9
all 879
imp 880 9
imp 881 9
all 882
imp 883 9
imp 884 9
all 885
imp 886 9
imp 866 887
imp 888 9
imp 862 889
imp 890 9
* 23 3
* 235 5
= 892 893
imp 891 894
imp 855 895
imp 755 896
all 897
all 898
all 899
all 900
all 901
= 31 13
imp 903 9
all 904
imp 905 9
+ 72 113
= 907 171
+ 172 3
= 909 800
imp 910 9
all 911
imp 912 9
+ 805 171
= 13 914
imp 915 9
all 916
imp 917 9
imp 918 9
imp 913 919
imp 920 9
imp 921 9
imp 798 922
imp 923 9
imp 924 9
imp 22 925
imp 926 9
imp 927 9
all 928
imp 929 9
imp 930 9
all 931
imp 932 9
= 24 492
imp 934 9
all 935
imp 936 9
imp 937 68
all 938
all 939
s 76
* 941 5
s 942
= 74 943
imp 944 9
all 945
imp 946 9
* 3 943
+ 948 72
= 13 949
imp 950 9
all 951
imp 952 9
imp 953 9
imp 947 954
imp 955 9
imp 956 9
imp 940 957
imp 958 9
imp 959 9
imp 22 960
imp 961 9
imp 962 9
all 963
imp 964 9
imp 965 9
all 966
imp 967 9
+ 117 3
= 969 171
imp 970 9
all 971
imp 972 9
imp 973 146
+ 171 3
= 975 116
imp 976 9
all 977
imp 978 9
+ 104 32
= 980 25
= 24 626
imp 982 9
all 983
imp 984 9
imp 985 68
all 986
all 987
* 449 5
s 989
= 115 990
imp 991 9
all 992
imp 993 9
* 3 990
+ 995 113
= 13 996
imp 997 9
all 998
imp 999 9
imp 1000 9
imp 994 1001
imp 1002 9
imp 1003 9
imp 988 1004
imp 1005 9
imp 1006 9
imp 22 1007
imp 1008 9
imp 1009 9
all 1010
imp 1011 9
imp 1012 9
all 1013
imp 1014 9
= 24 188
imp 1016 9
all 1017
imp 1018 9
imp 1019 68
all 1020
all 1021
* 198 5
s 1023
= 236 1024
imp 1025 9
all 1026
imp 1027 9
* 3 1024
+ 1029 39
= 13 1030
imp 1031 9
all 1032
imp 1033 9
imp 1034 9
imp 1028 1035
imp 1036 9
imp 1037 9
imp 1022 1038
imp 1039 9
imp 1040 9
imp 22 1041
imp 1042 9
imp 1043 9
all 1044
imp 1045 9
imp 1046 9
all 1047
imp 1048 9
* 302 72
= 1050 13
imp 1051 9
imp 301 1052
imp 1053 9
imp 1054 9
imp 1049 1055
imp 1056 9
imp 1057 9
imp 1015 1058
imp 1059 9
imp 1060 9
imp 981 1061
imp 1062 9
imp 1063 9
all 1064
imp 1065 9
imp 1066 9
all 1067
imp 1068 9
imp 1069 9
all 1070
imp 1071 9
imp 1072 9
all 1073
imp 1074 9
imp 979 1075
imp 1076 9
imp 974 1077
imp 1078 9
+ 118 3
= 1080 171
imp 1081 9
all 1082
imp 1083 9
imp 1084 147
= 975 117
imp 1086 9
all 1087
imp 1088 9
= 980 492
= 24 627
imp 1091 9
all 1092
imp 1093 9
imp 1094 68
all 1095
all 1096
s 449
* 1098 5
s 1099
= 115 1100
imp 1101 9
all 1102
imp 1103 9
* 3 1100
+ 1105 113
= 13 1106
imp 1107 9
all 1108
imp 1109 9
imp 1110 9
imp 1104 1111
imp 1112 9
imp 1113 9
imp 1097 1114
imp 1115 9
imp 1116 9
imp 22 1117
imp 1118 9
imp 1119 9
all 1120
imp 1121 9
imp 1122 9
all 1123
imp 1124 9
imp 1049 831
imp 1126 9
imp 1127 9
imp 1125 1128
imp 1129 9
imp 1130 9
imp 1090 1131
imp 1132 9
imp 1133 9
all 1134
imp 1135 9
imp 1136 9
all 1137
imp 1138 9
imp 1139 9
all 1140
imp 1141 9
imp 1142 9
all 1143
imp 1144 9
imp 1089 1145
imp 1146 9
imp 1085 1147
imp 1148 9
= 74 990
imp 1150 9
all 1151
imp 1152 9
+ 995 72
= 13 1154
imp 1155 9
all 1156
imp 1157 9
imp 1158 9
imp 1153 1159
imp 1160 9
imp 1161 9
imp 988 1162
imp 1163 9
imp 1164 9
imp 22 1165
imp 1166 9
imp 1167 9
all 1168
imp 1169 9
imp 1170 9
all 1171
imp 1172 9
+ 457 3
= 1174 25
imp 1175 9
all 1176
imp 1177 9
imp 1178 179
+ 25 3
= 1180 238
imp 1181 9
all 1182
imp 1183 9
+ 227 32
= 1185 189
v n20
s 1187
= 24 1188
imp 1189 9
all 1190
imp 1191 9
imp 1192 68
all 1193
all 1194
s 618
* 1196 5
s 1197
= 115 1198
imp 1199 9
all 1200
imp 1201 9
* 3 1198
+ 1203 113
= 13 1204
imp 1205 9
all 1206
imp 1207 9
imp 1208 9
imp 1202 1209
imp 1210 9
imp 1211 9
imp 1195 1212
imp 1213 9
imp 1214 9
imp 22 1215
imp 1216 9
imp 1217 9
all 1218
imp 1219 9
imp 1220 9
all 1221
imp 1222 9
v n19
= 24 1224
imp 1225 9
all 1226
imp 1227 9
imp 1228 68
all 1229
all 1230
s 656
* 1232 5
s 1233
= 236 1234
imp 1235 9
all 1236
imp 1237 9
* 3 1234
+ 1239 39
= 13 1240
imp 1241 9
all 1242
imp 1243 9
imp 1244 9
imp 1238 1245
imp 1246 9
imp 1247 9
imp 1231 1248
imp 1249 9
imp 1250 9
imp 22 1251
imp 1252 9
imp 1253 9
all 1254
imp 1255 9
imp 1256 9
all 1257
imp 1258 9
imp 1259 308
imp 1260 9
imp 1261 9
imp 1223 1262
imp 1263 9
imp 1264 9
imp 1186 1265
imp 1266 9
imp 1267 9
all 1268
imp 1269 9
imp 1270 9
all 1271
imp 1272 9
imp 1273 9
all 1274
imp 1275 9
imp 1276 9
all 1277
imp 1278 9
imp 1184 1279
imp 1280 9
imp 1179 1281
imp 1282 9
imp 1283 334
imp 1284 9
imp 1285 9
imp 170 1286
imp 1287 9
imp 1288 9
imp 226 1289
imp 1290 9
imp 1291 9
imp 1173 1292
imp 1293 9
imp 1294 9
all 1295
imp 1296 9
imp 1297 9
all 1298
imp 1299 9
imp 1300 9
all 1301
imp 1302 9
imp 1303 9
all 1304
imp 1305 9
* 3 32
* 39 5
= 1307 1308
* 114 5
* 172 13
= 1310 1311
imp 1312 9
imp 1309 1313
imp 1314 9
imp 1315 9
imp 1306 1316
imp 1317 9
imp 1318 9
imp 1149 1319
imp 1320 9
imp 1321 9
imp 1079 1322
imp 1323 9
imp 1324 9
imp 968 1325
imp 1326 9
imp 1327 9
imp 933 1328
imp 1329 9
imp 1330 9
imp 908 1331
imp 1332 9
imp 1333 9
all 1334
imp 1335 9
imp 1336 9
all 1337
imp 1338 9
imp 1339 9
all 1340
imp 1341 9
imp 1342 9
all 1343
imp 1344 9
imp 1345 9
all 1346
imp 1347 9
imp 1348 9
all 1349
imp 1350 9
imp 906 1351
all 1352
all 1353
imp 902 1354
imp 753 1355
imp 362 1356"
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
= 0 0
imp 186 890
+ 127 112
= 892 435
v n10
= 169 894
imp 895 89
all 896
imp 897 89
imp 898 286
all 899
all 900
+ 634 1
s 761
* 903 5
s 904
= 902 905
imp 906 89
all 907
imp 908 89
* 1 905
+ 910 435
= 17 911
imp 912 89
all 913
imp 914 89
imp 915 89
imp 909 916
imp 917 89
imp 918 89
imp 901 919
imp 920 89
imp 921 89
imp 247 922
imp 923 89
imp 924 89
all 925
imp 926 89
imp 927 89
all 928
imp 929 89
= 169 794
imp 931 89
all 932
imp 933 89
imp 934 286
all 935
all 936
s 590
* 938 5
s 939
= 633 940
imp 941 89
all 942
imp 943 89
* 1 940
+ 945 127
= 17 946
imp 947 89
all 948
imp 949 89
imp 950 89
imp 944 951
imp 952 89
imp 953 89
imp 937 954
imp 955 89
imp 956 89
imp 247 957
imp 958 89
imp 959 89
all 960
imp 961 89
imp 962 89
all 963
imp 964 89
= 169 761
imp 966 89
all 967
imp 968 89
imp 969 286
all 970
all 971
* 844 5
s 973
= 736 974
imp 975 89
all 976
imp 977 89
* 1 974
+ 979 112
= 17 980
imp 981 89
all 982
imp 983 89
imp 984 89
imp 978 985
imp 986 89
imp 987 89
imp 972 988
imp 989 89
imp 990 89
imp 247 991
imp 992 89
imp 993 89
all 994
imp 995 89
imp 996 89
all 997
imp 998 89
* 59 0
= 1000 17
imp 1001 89
imp 999 1002
imp 1003 89
imp 1004 89
imp 965 1005
imp 1006 89
imp 1007 89
imp 930 1008
imp 1009 89
imp 1010 89
imp 893 1011
imp 1012 89
imp 1013 89
all 1014
imp 1015 89
imp 1016 89
all 1017
imp 1018 89
imp 1019 89
all 1020
imp 1021 89
imp 1022 89
all 1023
imp 1024 89
imp 204 1025
imp 1026 89
imp 891 1027
imp 1028 89
imp 186 1029
all 1030
all 1031
+ 435 112
= 1033 583
v n11
= 169 1035
imp 1036 89
all 1037
imp 1038 89
imp 1039 286
all 1040
all 1041
s 794
* 1043 5
s 1044
= 902 1045
imp 1046 89
all 1047
imp 1048 89
* 1 1045
+ 1050 435
= 17 1051
imp 1052 89
all 1053
imp 1054 89
imp 1055 89
imp 1049 1056
imp 1057 89
imp 1058 89
imp 1042 1059
imp 1060 89
imp 1061 89
imp 247 1062
imp 1063 89
imp 1064 89
all 1065
imp 1066 89
imp 1067 89
all 1068
imp 1069 89
= 633 905
imp 1071 89
all 1072
imp 1073 89
+ 910 127
= 17 1075
imp 1076 89
all 1077
imp 1078 89
imp 1079 89
imp 1074 1080
imp 1081 89
imp 1082 89
imp 901 1083
imp 1084 89
imp 1085 89
imp 247 1086
imp 1087 89
imp 1088 89
all 1089
imp 1090 89
imp 1091 89
all 1092
imp 1093 89
* 59 127
= 1095 17
+ 938 1
= 1097 583
imp 1098 89
all 1099
imp 1100 89
= 127 0
imp 1101 1102
+ 583 1
= 1104 590
imp 1105 89
all 1106
imp 1107 89
+ 794 112
= 1109 894
v n15
= 169 1111
imp 1112 89
all 1113
imp 1114 89
imp 1115 286
all 1116
all 1117
v n13
s 1119
* 1120 5
s 1121
= 902 1122
imp 1123 89
all 1124
imp 1125 89
* 1 1122
+ 1127 435
= 17 1128
imp 1129 89
all 1130
imp 1131 89
imp 1132 89
imp 1126 1133
imp 1134 89
imp 1135 89
imp 1118 1136
imp 1137 89
imp 1138 89
imp 247 1139
imp 1140 89
imp 1141 89
all 1142
imp 1143 89
imp 1144 89
all 1145
imp 1146 89
v n14
= 169 1148
imp 1149 89
all 1150
imp 1151 89
imp 1152 286
all 1153
all 1154
v n12
s 1156
* 1157 5
s 1158
= 633 1159
imp 1160 89
all 1161
imp 1162 89
* 1 1159
+ 1164 127
= 17 1165
imp 1166 89
all 1167
imp 1168 89
imp 1169 89
imp 1163 1170
imp 1171 89
imp 1172 89
imp 1155 1173
imp 1174 89
imp 1175 89
imp 247 1176
imp 1177 89
imp 1178 89
all 1179
imp 1180 89
imp 1181 89
all 1182
imp 1183 89
* 59 761
= 1185 17
imp 1186 89
imp 999 1187
imp 1188 89
imp 1189 89
imp 1184 1190
imp 1191 89
imp 1192 89
imp 1147 1193
imp 1194 89
imp 1195 89
imp 1110 1196
imp 1197 89
imp 1198 89
all 1199
imp 1200 89
imp 1201 89
all 1202
imp 1203 89
imp 1204 89
all 1205
imp 1206 89
imp 1207 89
all 1208
imp 1209 89
imp 1108 1210
imp 1211 89
imp 1103 1212
imp 1213 89
imp 1096 1214
imp 999 1215
imp 1094 1216
imp 1070 1217
imp 1034 1218
all 1219
all 1220
all 1221
all 1222
all 1223
all 1224
all 1225
= 7 0
imp 1227 89
all 1228
imp 1229 89
= 51 0
imp 1230 1231
+ 0 112
= 1233 127
= 902 940
imp 1235 89
all 1236
imp 1237 89
+ 945 435
= 17 1239
imp 1240 89
all 1241
imp 1242 89
imp 1243 89
imp 1238 1244
imp 1245 89
imp 1246 89
imp 937 1247
imp 1248 89
imp 1249 89
imp 247 1250
imp 1251 89
imp 1252 89
all 1253
imp 1254 89
imp 1255 89
all 1256
imp 1257 89
= 633 234
imp 1259 89
all 1260
imp 1261 89
+ 239 127
= 17 1263
imp 1264 89
all 1265
imp 1266 89
imp 1267 89
imp 1262 1268
imp 1269 89
imp 1270 89
imp 289 1271
imp 1272 89
imp 1273 89
imp 247 1274
imp 1275 89
imp 1276 89
all 1277
imp 1278 89
imp 1279 89
all 1280
imp 1281 89
* 59 51
= 1283 17
imp 1284 89
imp 999 1285
imp 1286 89
imp 1287 89
imp 1282 1288
imp 1289 89
imp 1290 89
imp 1258 1291
imp 1292 89
imp 1293 89
imp 1234 1294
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
imp 97 1308
imp 1309 89
imp 1232 1310
imp 1311 89
all 1312
imp 186 89
imp 1314 204
all 1315
all 1316
= 736 234
imp 1318 89
all 1319
imp 1320 89
+ 239 112
= 17 1322
imp 1323 89
all 1324
imp 1325 89
imp 1326 89
imp 1321 1327
imp 1328 89
imp 1329 89
imp 289 1330
imp 1331 89
imp 1332 89
imp 247 1333
imp 1334 89
imp 1335 89
all 1336
imp 1337 89
imp 1338 89
all 1339
imp 1340 89
= 1 51
imp 1341 1342
all 1343
= 736 857
imp 1345 89
all 1346
imp 1347 89
+ 862 112
= 17 1349
imp 1350 89
all 1351
imp 1352 89
imp 1353 89
imp 1348 1354
imp 1355 89
imp 1356 89
imp 851 1357
imp 1358 89
imp 1359 89
imp 247 1360
imp 1361 89
imp 1362 89
all 1363
imp 1364 89
imp 1365 89
all 1366
imp 1367 89
= 169 590
imp 1369 89
all 1370
imp 1371 89
imp 1372 286
all 1373
all 1374
* 634 5
s 1376
= 736 1377
imp 1378 89
all 1379
imp 1380 89
* 1 1377
+ 1382 112
= 17 1383
imp 1384 89
all 1385
imp 1386 89
imp 1387 89
imp 1381 1388
imp 1389 89
imp 1390 89
imp 1375 1391
imp 1392 89
imp 1393 89
imp 247 1394
imp 1395 89
imp 1396 89
all 1397
imp 1398 89
imp 1399 89
all 1400
imp 1401 89
* 168 1
= 5 1403
imp 1404 89
imp 1402 1405
imp 1406 89
imp 1407 89
all 1408
imp 1409 89
imp 1368 1410
all 1411
all 1412
= 633 1377
imp 1414 89
all 1415
imp 1416 89
+ 1382 127
= 17 1418
imp 1419 89
all 1420
imp 1421 89
imp 1422 89
imp 1417 1423
imp 1424 89
imp 1425 89
imp 1375 1426
imp 1427 89
imp 1428 89
imp 247 1429
imp 1430 89
imp 1431 89
all 1432
imp 1433 89
imp 1434 89
all 1435
imp 1436 89
imp 1402 104
imp 1437 1438
all 1439
all 1440
all 1441
imp 999 1096
imp 1094 1443
imp 1070 1444
imp 1034 1445
imp 1214 1446
all 1447
all 1448
all 1449
all 1450
all 1451
all 1452
all 1453
+ 369 17
= 1455 127
= 902 127
imp 1457 89
all 1458
imp 1459 89
= 5 0
imp 1460 1461
= 128 435
imp 1463 89
all 1464
imp 1465 89
+ 590 112
= 1467 761
= 169 1119
imp 1469 89
all 1470
imp 1471 89
imp 1472 286
all 1473
all 1474
s 1035
* 1476 5
s 1477
= 902 1478
imp 1479 89
all 1480
imp 1481 89
* 1 1478
+ 1483 435
= 17 1484
imp 1485 89
all 1486
imp 1487 89
imp 1488 89
imp 1482 1489
imp 1490 89
imp 1491 89
imp 1475 1492
imp 1493 89
imp 1494 89
imp 247 1495
imp 1496 89
imp 1497 89
all 1498
imp 1499 89
imp 1500 89
all 1501
imp 1502 89
= 169 1156
imp 1504 89
all 1505
imp 1506 89
imp 1507 286
all 1508
all 1509
s 894
* 1511 5
s 1512
= 633 1513
imp 1514 89
all 1515
imp 1516 89
* 1 1513
+ 1518 127
= 17 1519
imp 1520 89
all 1521
imp 1522 89
imp 1523 89
imp 1517 1524
imp 1525 89
imp 1526 89
imp 1510 1527
imp 1528 89
imp 1529 89
imp 247 1530
imp 1531 89
imp 1532 89
all 1533
imp 1534 89
imp 1535 89
all 1536
imp 1537 89
* 59 435
= 1539 17
imp 1540 89
imp 999 1541
imp 1542 89
imp 1543 89
imp 1538 1544
imp 1545 89
imp 1546 89
imp 1503 1547
imp 1548 89
imp 1549 89
imp 1468 1550
imp 1551 89
imp 1552 89
all 1553
imp 1554 89
imp 1555 89
all 1556
imp 1557 89
imp 1558 89
all 1559
imp 1560 89
imp 1561 89
all 1562
imp 1563 89
imp 1466 1564
imp 1565 89
imp 1462 1566
imp 1567 89
= 902 632
imp 1569 89
all 1570
imp 1571 89
imp 1572 191
= 633 435
imp 1574 89
all 1575
imp 1576 89
+ 938 112
= 1578 761
= 169 1157
imp 1580 89
all 1581
imp 1582 89
imp 1583 286
all 1584
all 1585
s 1511
* 1587 5
s 1588
= 633 1589
imp 1590 89
all 1591
imp 1592 89
* 1 1589
+ 1594 127
= 17 1595
imp 1596 89
all 1597
imp 1598 89
imp 1599 89
imp 1593 1600
imp 1601 89
imp 1602 89
imp 1586 1603
imp 1604 89
imp 1605 89
imp 247 1606
imp 1607 89
imp 1608 89
all 1609
imp 1610 89
imp 1611 89
all 1612
imp 1613 89
imp 1096 89
imp 999 1615
imp 1616 89
imp 1617 89
imp 1614 1618
imp 1619 89
imp 1620 89
imp 1503 1621
imp 1622 89
imp 1623 89
imp 1579 1624
imp 1625 89
imp 1626 89
all 1627
imp 1628 89
imp 1629 89
all 1630
imp 1631 89
imp 1632 89
all 1633
imp 1634 89
imp 1635 89
all 1636
imp 1637 89
imp 1577 1638
imp 1639 89
imp 1573 1640
imp 1641 89
s 634
+ 1643 1
= 1644 632
imp 1645 89
all 1646
imp 1647 89
imp 1648 216
= 1578 903
= 169 1120
imp 1651 89
all 1652
imp 1653 89
imp 1654 286
all 1655
all 1656
s 1476
* 1658 5
s 1659
= 902 1660
imp 1661 89
all 1662
imp 1663 89
* 1 1660
+ 1665 435
= 17 1666
imp 1667 89
all 1668
imp 1669 89
imp 1670 89
imp 1664 1671
imp 1672 89
imp 1673 89
imp 1657 1674
imp 1675 89
imp 1676 89
imp 247 1677
imp 1678 89
imp 1679 89
all 1680
imp 1681 89
imp 1682 89
all 1683
imp 1684 89
+ 435 127
* 59 1686
= 1687 17
imp 1688 89
imp 999 1689
imp 1690 89
imp 1691 89
imp 1614 1692
imp 1693 89
imp 1694 89
imp 1685 1695
imp 1696 89
imp 1697 89
imp 1650 1698
imp 1699 89
imp 1700 89
all 1701
imp 1702 89
imp 1703 89
all 1704
imp 1705 89
imp 1706 89
all 1707
imp 1708 89
imp 1709 89
all 1710
imp 1711 89
imp 638 1712
imp 1713 89
imp 1649 1714
imp 1715 89
imp 1642 1716
imp 1568 1717
imp 1456 1718
all 1719
all 1720
all 1721
all 1722
all 1723
imp 843 315
all 1725
all 1726
= 736 17
imp 1728 89
all 1729
imp 1730 89
imp 1731 191
imp 1094 1618
imp 1733 89
imp 1734 89
imp 1070 1735
imp 1736 89
imp 1737 89
imp 1034 1738
imp 1739 89
imp 1740 89
all 1741
imp 1742 89
imp 1743 89
all 1744
imp 1745 89
imp 1746 89
all 1747
imp 1748 89
imp 1749 89
all 1750
imp 1751 89
imp 446 1752
imp 1753 89
imp 1732 1754
imp 1755 89
imp 1756 191
imp 1731 1757
all 1758
all 1759
all 1760
= 633 112
imp 1762 89
all 1763
imp 1764 89
imp 1765 1461
= 113 127
imp 1767 89
all 1768
imp 1769 89
+ 583 112
= 1771 590
= 902 1513
imp 1773 89
all 1774
imp 1775 89
+ 1518 435
= 17 1777
imp 1778 89
all 1779
imp 1780 89
imp 1781 89
imp 1776 1782
imp 1783 89
imp 1784 89
imp 1510 1785
imp 1786 89
imp 1787 89
imp 247 1788
imp 1789 89
imp 1790 89
all 1791
imp 1792 89
imp 1793 89
all 1794
imp 1795 89
= 633 1045
imp 1797 89
all 1798
imp 1799 89
+ 1050 127
= 17 1801
imp 1802 89
all 1803
imp 1804 89
imp 1805 89
imp 1800 1806
imp 1807 89
imp 1808 89
imp 1042 1809
imp 1810 89
imp 1811 89
imp 247 1812
imp 1813 89
imp 1814 89
all 1815
imp 1816 89
imp 1817 89
all 1818
imp 1819 89
imp 1820 1544
imp 1821 89
imp 1822 89
imp 1796 1823
imp 1824 89
imp 1825 89
imp 1772 1826
imp 1827 89
imp 1828 89
all 1829
imp 1830 89
imp 1831 89
all 1832
imp 1833 89
imp 1834 89
all 1835
imp 1836 89
imp 1837 89
all 1838
imp 1839 89
imp 1770 1840
imp 1841 89
imp 1766 1842
imp 1843 89
imp 1765 191
imp 1820 1618
imp 1846 89
imp 1847 89
imp 1796 1848
imp 1849 89
imp 1850 89
imp 1772 1851
imp 1852 89
imp 1853 89
all 1854
imp 1855 89
imp 1856 89
all 1857
imp 1858 89
imp 1859 89
all 1860
imp 1861 89
imp 1862 89
all 1863
imp 1864 89
imp 1770 1865
imp 1866 89
imp 1845 1867
imp 1868 89
imp 1869 104
imp 1844 1870
all 1871
all 1872
all 1873
all 1874
imp 180 1231
= 892 127
imp 965 1288
imp 1878 89
imp 1879 89
imp 1258 1880
imp 1881 89
imp 1882 89
imp 1877 1883
imp 1884 89
imp 1885 89
all 1886
imp 1887 89
imp 1888 89
all 1889
imp 1890 89
imp 1891 89
all 1892
imp 1893 89
imp 1894 89
all 1895
imp 1896 89
imp 92 1897
imp 1898 89
imp 1876 1899
imp 1900 89
all 1901
= 633 369
imp 1903 89
all 1904
imp 1905 89
imp 1906 191
= 736 127
imp 1908 89
all 1909
imp 1910 89
+ 844 112
= 1912 590
= 169 1476
imp 1914 89
all 1915
imp 1916 89
imp 1917 286
all 1918
all 1919
s 1043
* 1921 5
s 1922
= 633 1923
imp 1924 89
all 1925
imp 1926 89
* 1 1923
+ 1928 127
= 17 1929
imp 1930 89
all 1931
imp 1932 89
imp 1933 89
imp 1927 1934
imp 1935 89
imp 1936 89
imp 1920 1937
imp 1938 89
imp 1939 89
imp 247 1940
imp 1941 89
imp 1942 89
all 1943
imp 1944 89
imp 1945 89
all 1946
imp 1947 89
imp 1948 1618
imp 1949 89
imp 1950 89
imp 1796 1951
imp 1952 89
imp 1953 89
imp 1913 1954
imp 1955 89
imp 1956 89
all 1957
imp 1958 89
imp 1959 89
all 1960
imp 1961 89
imp 1962 89
all 1963
imp 1964 89
imp 1965 89
all 1966
imp 1967 89
imp 1911 1968
imp 1969 89
imp 1907 1970
imp 1971 89
+ 855 1
= 1973 369
imp 1974 89
all 1975
imp 1976 89
imp 1977 216
= 736 632
imp 1979 89
all 1980
imp 1981 89
= 1912 938
= 902 1589
imp 1984 89
all 1985
imp 1986 89
+ 1594 435
= 17 1988
imp 1989 89
all 1990
imp 1991 89
imp 1992 89
imp 1987 1993
imp 1994 89
imp 1995 89
imp 1586 1996
imp 1997 89
imp 1998 89
imp 247 1999
imp 2000 89
imp 2001 89
all 2002
imp 2003 89
imp 2004 89
all 2005
imp 2006 89
imp 1948 1692
imp 2008 89
imp 2009 89
imp 2007 2010
imp 2011 89
imp 2012 89
imp 1983 2013
imp 2014 89
imp 2015 89
all 2016
imp 2017 89
imp 2018 89
all 2019
imp 2020 89
imp 2021 89
all 2022
imp 2023 89
imp 2024 89
all 2025
imp 2026 89
imp 1982 2027
imp 2028 89
imp 1978 2029
imp 2030 89
imp 1972 2031
imp 1844 2032
all 2033
all 2034
all 2035
all 2036
imp 1756 89
all 2038
imp 2039 89
all 2040
all 2041
+ 844 1
= 2043 1045
imp 2044 89
all 2045
imp 2046 89
+ 1050 583
= 17 2048
imp 2049 89
all 2050
imp 2051 89
imp 2052 89
imp 2047 2053
imp 2054 89
imp 2055 89
imp 1042 2056
imp 2057 89
imp 2058 89
imp 247 2059
imp 2060 89
imp 2061 89
all 2062
imp 2063 89
imp 2064 89
all 2065
imp 2066 89
= 169 1511
imp 2068 89
all 2069
imp 2070 89
imp 2071 286
all 2072
all 2073
s 903
* 2075 5
s 2076
= 902 2077
imp 2078 89
all 2079
imp 2080 89
* 1 2077
+ 2082 435
= 17 2083
imp 2084 89
all 2085
imp 2086 89
imp 2087 89
imp 2081 2088
imp 2089 89
imp 2090 89
imp 2074 2091
imp 2092 89
imp 2093 89
imp 247 2094
imp 2095 89
imp 2096 89
all 2097
imp 2098 89
imp 2099 89
all 2100
imp 2101 89
= 17 0
imp 2103 1461
= 7 127
imp 2105 89
all 2106
imp 2107 89
+ 419 1
= 2109 127
imp 2110 89
imp 2108 2111
imp 2112 89
imp 2113 89
all 2114
imp 2115 89
imp 564 2116
imp 2117 89
imp 2104 2118
imp 2119 89
s 938
+ 2121 1
= 2122 583
imp 2123 89
all 2124
imp 2125 89
imp 2126 191
= 1104 938
imp 2128 89
all 2129
imp 2130 89
= 1109 1511
s 1111
= 169 2133
imp 2134 89
all 2135
imp 2136 89
imp 2137 286
all 2138
all 2139
s 1120
* 2141 5
s 2142
= 902 2143
imp 2144 89
all 2145
imp 2146 89
* 1 2143
+ 2148 435
= 17 2149
imp 2150 89
all 2151
imp 2152 89
imp 2153 89
imp 2147 2154
imp 2155 89
imp 2156 89
imp 2140 2157
imp 2158 89
imp 2159 89
imp 247 2160
imp 2161 89
imp 2162 89
all 2163
imp 2164 89
imp 2165 89
all 2166
imp 2167 89
imp 1184 1618
imp 2169 89
imp 2170 89
imp 2168 2171
imp 2172 89
imp 2173 89
imp 2132 2174
imp 2175 89
imp 2176 89
all 2177
imp 2178 89
imp 2179 89
all 2180
imp 2181 89
imp 2182 89
all 2183
imp 2184 89
imp 2185 89
all 2186
imp 2187 89
imp 2131 2188
imp 2189 89
imp 2127 2190
imp 2191 89
= 127 59
imp 2193 89
imp 2192 2194
imp 2195 89
imp 2196 89
imp 2120 2197
imp 2198 89
imp 2199 89
imp 2102 2200
imp 2201 89
imp 2202 89
imp 2067 2203
imp 2204 89
imp 2205 89
all 2206
imp 2207 89
imp 2208 89
all 2209
imp 2210 89
imp 2211 89
all 2212
imp 2213 89
imp 2214 89
all 2215
imp 2216 89
imp 2217 89
all 2218
imp 2219 89
all 2220
all 2221
imp 2222 2222
= 902 583
imp 2224 89
all 2225
imp 2226 89
= 169 1043
imp 2228 89
all 2229
imp 2230 89
imp 2231 286
all 2232
all 2233
* 2121 5
s 2235
= 633 2236
imp 2237 89
all 2238
imp 2239 89
* 1 2236
+ 2241 127
= 17 2242
imp 2243 89
all 2244
imp 2245 89
imp 2246 89
imp 2240 2247
imp 2248 89
imp 2249 89
imp 2234 2250
imp 2251 89
imp 2252 89
imp 247 2253
imp 2254 89
imp 2255 89
all 2256
imp 2257 89
imp 2258 89
all 2259
imp 2260 89
s 844
+ 2262 1
= 2263 435
imp 2264 89
all 2265
imp 2266 89
imp 2267 191
+ 435 1
= 2269 844
imp 2270 89
all 2271
imp 2272 89
+ 761 112
= 2274 1043
s 1148
= 169 2276
imp 2277 89
all 2278
imp 2279 89
imp 2280 286
all 2281
all 2282
s 1157
* 2284 5
s 2285
= 902 2286
imp 2287 89
all 2288
imp 2289 89
* 1 2286
+ 2291 435
= 17 2292
imp 2293 89
all 2294
imp 2295 89
imp 2296 89
imp 2290 2297
imp 2298 89
imp 2299 89
imp 2283 2300
imp 2301 89
imp 2302 89
imp 247 2303
imp 2304 89
imp 2305 89
all 2306
imp 2307 89
imp 2308 89
all 2309
imp 2310 89
= 633 1478
imp 2312 89
all 2313
imp 2314 89
+ 1483 127
= 17 2316
imp 2317 89
all 2318
imp 2319 89
imp 2320 89
imp 2315 2321
imp 2322 89
imp 2323 89
imp 1475 2324
imp 2325 89
imp 2326 89
imp 247 2327
imp 2328 89
imp 2329 89
all 2330
imp 2331 89
imp 2332 89
all 2333
imp 2334 89
imp 2335 1618
imp 2336 89
imp 2337 89
imp 2311 2338
imp 2339 89
imp 2340 89
imp 2275 2341
imp 2342 89
imp 2343 89
all 2344
imp 2345 89
imp 2346 89
all 2347
imp 2348 89
imp 2349 89
all 2350
imp 2351 89
imp 2352 89
all 2353
imp 2354 89
imp 2273 2355
imp 2356 89
imp 2268 2357
imp 2358 89
= 2043 1159
imp 2360 89
all 2361
imp 2362 89
+ 1164 583
= 17 2364
imp 2365 89
all 2366
imp 2367 89
imp 2368 89
imp 2363 2369
imp 2370 89
imp 2371 89
imp 1155 2372
imp 2373 89
imp 2374 89
imp 247 2375
imp 2376 89
imp 2377 89
all 2378
imp 2379 89
imp 2380 89
all 2381
imp 2382 89
+ 1587 1
= 2384 794
imp 2385 89
all 2386
imp 2387 89
imp 2388 191
+ 794 1
= 2390 1511
imp 2391 89
all 2392
imp 2393 89
+ 1156 112
= 2395 1120
v n18
s 2397
= 169 2398
imp 2399 89
all 2400
imp 2401 89
imp 2402 286
all 2403
all 2404
v n16
s 2406
s 2407
* 2408 5
s 2409
= 902 2410
imp 2411 89
all 2412
imp 2413 89
* 1 2410
+ 2415 435
= 17 2416
imp 2417 89
all 2418
imp 2419 89
imp 2420 89
imp 2414 2421
imp 2422 89
imp 2423 89
imp 2405 2424
imp 2425 89
imp 2426 89
imp 247 2427
imp 2428 89
imp 2429 89
all 2430
imp 2431 89
imp 2432 89
all 2433
imp 2434 89
v n17
= 169 2436
imp 2437 89
all 2438
imp 2439 89
imp 2440 286
all 2441
all 2442
* 2133 5
s 2444
= 633 2445
imp 2446 89
all 2447
imp 2448 89
* 1 2445
+ 2450 127
= 17 2451
imp 2452 89
all 2453
imp 2454 89
imp 2455 89
imp 2449 2456
imp 2457 89
imp 2458 89
imp 2443 2459
imp 2460 89
imp 2461 89
imp 247 2462
imp 2463 89
imp 2464 89
all 2465
imp 2466 89
imp 2467 89
all 2468
imp 2469 89
imp 2470 1618
imp 2471 89
imp 2472 89
imp 2435 2473
imp 2474 89
imp 2475 89
imp 2396 2476
imp 2477 89
imp 2478 89
all 2479
imp 2480 89
imp 2481 89
all 2482
imp 2483 89
imp 2484 89
all 2485
imp 2486 89
imp 2487 89
all 2488
imp 2489 89
imp 2394 2490
imp 2491 89
imp 2389 2492
imp 2493 89
= 590 59
imp 2495 89
imp 2494 2496
imp 2497 89
imp 2498 89
imp 2120 2499
imp 2500 89
imp 2501 89
imp 1685 2502
imp 2503 89
imp 2504 89
imp 2383 2505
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
= 148 70
imp 2519 2520
imp 2359 2521
imp 2261 2522
imp 930 2523
imp 2227 2524
all 2525
all 2526
all 2527
all 2528
all 2529
all 2530
imp 2531 2531
+ 112 17
= 2533 127
= 1644 127
imp 2535 89
all 2536
imp 2537 89
imp 2538 191
= 128 634
imp 2540 89
all 2541
imp 2542 89
= 1467 903
imp 1538 1618
imp 2545 89
imp 2546 89
imp 1685 2547
imp 2548 89
imp 2549 89
imp 2544 2550
imp 2551 89
imp 2552 89
all 2553
imp 2554 89
imp 2555 89
all 2556
imp 2557 89
imp 2558 89
all 2559
imp 2560 89
imp 2561 89
all 2562
imp 2563 89
imp 2543 2564
imp 2565 89
imp 2539 2566
imp 2567 89
= 1403 639
imp 2568 2569
imp 1568 2570
imp 2534 2571
all 2572
all 2573
all 2574
all 2575
all 2576
imp 2577 2577
= 25 168
imp 2579 89
all 2580
imp 2581 89
imp 186 108
imp 2582 2583
hyp
spec 125 1 2585
spec 124 193 2586
spec 2584 5 2587
spec 102 1 2585
mp 102 2588 2589
mp 450 2590 2585
+ 590 435
= 2592 761
= 1097 1478
imp 2594 89
all 2595
imp 2596 89
+ 1483 590
= 17 2598
imp 2599 89
all 2600
imp 2601 89
imp 2602 89
imp 2597 2603
imp 2604 89
imp 2605 89
imp 1475 2606
imp 2607 89
imp 2608 89
imp 247 2609
imp 2610 89
imp 2611 89
all 2612
imp 2613 89
imp 2614 89
all 2615
imp 2616 89
= 2043 1589
imp 2618 89
all 2619
imp 2620 89
+ 1594 583
= 17 2622
imp 2623 89
all 2624
imp 2625 89
imp 2626 89
imp 2621 2627
imp 2628 89
imp 2629 89
imp 1586 2630
imp 2631 89
imp 2632 89
imp 247 2633
imp 2634 89
imp 2635 89
all 2636
imp 2637 89
imp 2638 89
all 2639
imp 2640 89
+ 1043 1
= 2642 761
imp 2643 89
all 2644
imp 2645 89
imp 2646 2103
+ 761 1
= 2648 794
imp 2649 89
all 2650
imp 2651 89
+ 1035 112
= 2653 1156
= 902 2445
imp 2655 89
all 2656
imp 2657 89
+ 2450 435
= 17 2659
imp 2660 89
all 2661
imp 2662 89
imp 2663 89
imp 2658 2664
imp 2665 89
imp 2666 89
imp 2443 2667
imp 2668 89
imp 2669 89
imp 247 2670
imp 2671 89
imp 2672 89
all 2673
imp 2674 89
imp 2675 89
all 2676
imp 2677 89
= 169 2406
imp 2679 89
all 2680
imp 2681 89
imp 2682 286
all 2683
all 2684
* 2276 5
s 2686
= 633 2687
imp 2688 89
all 2689
imp 2690 89
* 1 2687
+ 2692 127
= 17 2693
imp 2694 89
all 2695
imp 2696 89
imp 2697 89
imp 2691 2698
imp 2699 89
imp 2700 89
imp 2685 2701
imp 2702 89
imp 2703 89
imp 247 2704
imp 2705 89
imp 2706 89
all 2707
imp 2708 89
imp 2709 89
all 2710
imp 2711 89
* 59 583
= 2713 17
imp 2714 89
imp 999 2715
imp 2716 89
imp 2717 89
imp 2712 2718
imp 2719 89
imp 2720 89
imp 2678 2721
imp 2722 89
imp 2723 89
imp 2654 2724
imp 2725 89
imp 2726 89
all 2727
imp 2728 89
imp 2729 89
all 2730
imp 2731 89
imp 2732 89
all 2733
imp 2734 89
imp 2735 89
all 2736
imp 2737 89
imp 2652 2738
imp 2739 89
imp 2647 2740
imp 2741 89
+ 1921 1
= 2743 761
imp 2744 89
all 2745
imp 2746 89
imp 2747 1461
= 2648 1043
imp 2749 89
all 2750
imp 2751 89
= 2653 1157
s 2436
= 169 2754
imp 2755 89
all 2756
imp 2757 89
imp 2758 286
all 2759
all 2760
s 2133
* 2762 5
s 2763
= 902 2764
imp 2765 89
all 2766
imp 2767 89
* 1 2764
+ 2769 435
= 17 2770
imp 2771 89
all 2772
imp 2773 89
imp 2774 89
imp 2768 2775
imp 2776 89
imp 2777 89
imp 2761 2778
imp 2779 89
imp 2780 89
imp 247 2781
imp 2782 89
imp 2783 89
all 2784
imp 2785 89
imp 2786 89
all 2787
imp 2788 89
imp 2712 1544
imp 2790 89
imp 2791 89
imp 2789 2792
imp 2793 89
imp 2794 89
imp 2753 2795
imp 2796 89
imp 2797 89
all 2798
imp 2799 89
imp 2800 89
all 2801
imp 2802 89
imp 2803 89
all 2804
imp 2805 89
imp 2806 89
all 2807
imp 2808 89
imp 2752 2809
imp 2810 89
imp 2748 2811
imp 2812 89
= 2043 2445
imp 2814 89
all 2815
imp 2816 89
+ 2450 583
= 17 2818
imp 2819 89
all 2820
imp 2821 89
imp 2822 89
imp 2817 2823
imp 2824 89
imp 2825 89
imp 2443 2826
imp 2827 89
imp 2828 89
imp 247 2829
imp 2830 89
imp 2831 89
all 2832
imp 2833 89
imp 2834 89
all 2835
imp 2836 89
= 169 2407
imp 2838 89
all 2839
imp 2840 89
imp 2841 286
all 2842
all 2843
s 2276
* 2845 5
s 2846
= 902 2847
imp 2848 89
all 2849
imp 2850 89
* 1 2847
+ 2852 435
= 17 2853
imp 2854 89
all 2855
imp 2856 89
imp 2857 89
imp 2851 2858
imp 2859 89
imp 2860 89
imp 2844 2861
imp 2862 89
imp 2863 89
imp 247 2864
imp 2865 89
imp 2866 89
all 2867
imp 2868 89
imp 2869 89
all 2870
imp 2871 89
+ 2141 1
= 2873 1156
imp 2874 89
all 2875
imp 2876 89
imp 2877 191
+ 1156 1
= 2879 1120
imp 2880 89
all 2881
imp 2882 89
+ 1111 112
= 2884 2407
v n21
s 2886
= 169 2887
imp 2888 89
all 2889
imp 2890 89
imp 2891 286
all 2892
all 2893
v n19
s 2895
s 2896
* 2897 5
s 2898
= 902 2899
imp 2900 89
all 2901
imp 2902 89
* 1 2899
+ 2904 435
= 17 2905
imp 2906 89
all 2907
imp 2908 89
imp 2909 89
imp 2903 2910
imp 2911 89
imp 2912 89
imp 2894 2913
imp 2914 89
imp 2915 89
imp 247 2916
imp 2917 89
imp 2918 89
all 2919
imp 2920 89
imp 2921 89
all 2922
imp 2923 89
v n20
= 169 2925
imp 2926 89
all 2927
imp 2928 89
imp 2929 286
all 2930
all 2931
* 2398 5
s 2933
= 633 2934
imp 2935 89
all 2936
imp 2937 89
* 1 2934
+ 2939 127
= 17 2940
imp 2941 89
all 2942
imp 2943 89
imp 2944 89
imp 2938 2945
imp 2946 89
imp 2947 89
imp 2932 2948
imp 2949 89
imp 2950 89
imp 247 2951
imp 2952 89
imp 2953 89
all 2954
imp 2955 89
imp 2956 89
all 2957
imp 2958 89
imp 2959 1618
imp 2960 89
imp 2961 89
imp 2924 2962
imp 2963 89
imp 2964 89
imp 2885 2965
imp 2966 89
imp 2967 89
all 2968
imp 2969 89
imp 2970 89
all 2971
imp 2972 89
imp 2973 89
all 2974
imp 2975 89
imp 2976 89
all 2977
imp 2978 89
imp 2883 2979
imp 2980 89
imp 2878 2981
imp 2982 89
imp 2983 2194
imp 2984 89
imp 2985 89
imp 2120 2986
imp 2987 89
imp 2988 89
imp 2872 2989
imp 2990 89
imp 2991 89
imp 2837 2992
imp 2993 89
imp 2994 89
all 2995
imp 2996 89
imp 2997 89
all 2998
imp 2999 89
imp 3000 89
all 3001
imp 3002 89
imp 3003 89
all 3004
imp 3005 89
* 1 112
* 127 5
= 3007 3008
* 903 17
= 1376 3010
imp 3011 89
imp 3009 3012
imp 3013 89
imp 3014 89
imp 3006 3015
imp 3016 89
imp 3017 89
imp 2813 3018
imp 3019 89
imp 3020 89
imp 2742 3021
imp 3022 89
imp 3023 89
imp 2641 3024
imp 3025 89
imp 3026 89
imp 2617 3027
imp 3028 89
imp 3029 89
imp 2593 3030
imp 3031 89
imp 3032 89
all 3033
imp 3034 89
imp 3035 89
all 3036
imp 3037 89
imp 3038 89
all 3039
imp 3040 89
imp 3041 89
all 3042
imp 3043 89
imp 3044 89
all 3045
imp 3046 89
imp 3047 89
all 3048
imp 3049 89
imp 999 89
all 3051
spec 888 17 2585
+ 761 435
= 3054 794
= 1097 1159
imp 3056 89
all 3057
imp 3058 89
+ 1164 590
= 17 3060
imp 3061 89
all 3062
imp 3063 89
imp 3064 89
imp 3059 3065
imp 3066 89
imp 3067 89
imp 1155 3068
imp 3069 89
imp 3070 89
imp 247 3071
imp 3072 89
imp 3073 89
all 3074
imp 3075 89
imp 3076 89
all 3077
imp 3078 89
= 2043 1660
imp 3080 89
all 3081
imp 3082 89
+ 1665 583
= 17 3084
imp 3085 89
all 3086
imp 3087 89
imp 3088 89
imp 3083 3089
imp 3090 89
imp 3091 89
imp 1657 3092
imp 3093 89
imp 3094 89
imp 247 3095
imp 3096 89
imp 3097 89
all 3098
imp 3099 89
imp 3100 89
all 3101
imp 3102 89
+ 1511 1
= 3104 794
imp 3105 89
all 3106
imp 3107 89
imp 3108 2103
= 2390 894
imp 3110 89
all 3111
imp 3112 89
= 2395 1119
= 169 2397
imp 3115 89
all 3116
imp 3117 89
imp 3118 286
all 3119
all 3120
* 2407 5
s 3122
= 902 3123
imp 3124 89
all 3125
imp 3126 89
* 1 3123
+ 3128 435
= 17 3129
imp 3130 89
all 3131
imp 3132 89
imp 3133 89
imp 3127 3134
imp 3135 89
imp 3136 89
imp 3121 3137
imp 3138 89
imp 3139 89
imp 247 3140
imp 3141 89
imp 3142 89
all 3143
imp 3144 89
imp 3145 89
all 3146
imp 3147 89
imp 2470 2718
imp 3149 89
imp 3150 89
imp 3148 3151
imp 3152 89
imp 3153 89
imp 3114 3154
imp 3155 89
imp 3156 89
all 3157
imp 3158 89
imp 3159 89
all 3160
imp 3161 89
imp 3162 89
all 3163
imp 3164 89
imp 3165 89
all 3166
imp 3167 89
imp 3113 3168
imp 3169 89
imp 3109 3170
imp 3171 89
imp 2388 1461
imp 2470 1544
imp 3174 89
imp 3175 89
imp 2435 3176
imp 3177 89
imp 3178 89
imp 2396 3179
imp 3180 89
imp 3181 89
all 3182
imp 3183 89
imp 3184 89
all 3185
imp 3186 89
imp 3187 89
all 3188
imp 3189 89
imp 3190 89
all 3191
imp 3192 89
imp 2394 3193
imp 3194 89
imp 3173 3195
imp 3196 89
= 2043 3123
imp 3198 89
all 3199
imp 3200 89
+ 3128 583
= 17 3202
imp 3203 89
all 3204
imp 3205 89
imp 3206 89
imp 3201 3207
imp 3208 89
imp 3209 89
imp 3121 3210
imp 3211 89
imp 3212 89
imp 247 3213
imp 3214 89
imp 3215 89
all 3216
imp 3217 89
imp 3218 89
all 3219
imp 3220 89
+ 2845 1
= 3222 1119
imp 3223 89
all 3224
imp 3225 89
imp 3226 191
+ 1119 1
= 3228 2276
imp 3229 89
all 3230
imp 3231 89
+ 2406 112
= 3233 2754
v n22
s 3235
= 169 3236
imp 3237 89
all 3238
imp 3239 89
imp 3240 286
all 3241
all 3242
s 2925
s 3244
* 3245 5
s 3246
= 902 3247
imp 3248 89
all 3249
imp 3250 89
* 1 3247
+ 3252 435
= 17 3253
imp 3254 89
all 3255
imp 3256 89
imp 3257 89
imp 3251 3258
imp 3259 89
imp 3260 89
imp 3243 3261
imp 3262 89
imp 3263 89
imp 247 3264
imp 3265 89
imp 3266 89
all 3267
imp 3268 89
imp 3269 89
all 3270
imp 3271 89
= 169 2886
imp 3273 89
all 3274
imp 3275 89
imp 3276 286
all 3277
all 3278
* 2896 5
s 3280
= 633 3281
imp 3282 89
all 3283
imp 3284 89
* 1 3281
+ 3286 127
= 17 3287
imp 3288 89
all 3289
imp 3290 89
imp 3291 89
imp 3285 3292
imp 3293 89
imp 3294 89
imp 3279 3295
imp 3296 89
imp 3297 89
imp 247 3298
imp 3299 89
imp 3300 89
all 3301
imp 3302 89
imp 3303 89
all 3304
imp 3305 89
imp 3306 1618
imp 3307 89
imp 3308 89
imp 3272 3309
imp 3310 89
imp 3311 89
imp 3234 3312
imp 3313 89
imp 3314 89
all 3315
imp 3316 89
imp 3317 89
all 3318
imp 3319 89
imp 3320 89
all 3321
imp 3322 89
imp 3323 89
all 3324
imp 3325 89
imp 3232 3326
imp 3327 89
imp 3227 3328
imp 3329 89
imp 3330 2194
imp 3331 89
imp 3332 89
imp 2120 3333
imp 3334 89
imp 3335 89
imp 2789 3336
imp 3337 89
imp 3338 89
imp 3221 3339
imp 3340 89
imp 3341 89
all 3342
imp 3343 89
imp 3344 89
all 3345
imp 3346 89
imp 3347 89
all 3348
imp 3349 89
imp 3350 89
all 3351
imp 3352 89
* 1043 17
= 1376 3354
imp 3355 89
imp 3009 3356
imp 3357 89
imp 3358 89
imp 3353 3359
imp 3360 89
imp 3361 89
imp 3197 3362
imp 3363 89
imp 3364 89
imp 3172 3365
imp 3366 89
imp 3367 89
imp 3103 3368
imp 3369 89
imp 3370 89
imp 3079 3371
imp 3372 89
imp 3373 89
imp 3055 3374
imp 3375 89
imp 3376 89
all 3377
imp 3378 89
imp 3379 89
all 3380
imp 3381 89
imp 3382 89
all 3383
imp 3384 89
imp 3385 89
all 3386
imp 3387 89
imp 3388 89
all 3389
imp 3390 89
imp 3391 89
all 3392
imp 3393 89
= 169 903
imp 3395 89
all 3396
imp 3397 89
imp 3398 286
all 3399
all 3400
* 2262 5
s 3402
= 736 3403
imp 3404 89
all 3405
imp 3406 89
* 1 3403
+ 3408 112
= 17 3409
imp 3410 89
all 3411
imp 3412 89
imp 3413 89
imp 3407 3414
imp 3415 89
imp 3416 89
imp 3401 3417
imp 3418 89
imp 3419 89
imp 247 3420
imp 3421 89
imp 3422 89
all 3423
imp 3424 89
imp 3425 89
all 3426
imp 3427 89
imp 3428 89
all 3429
spec 888 168 2585
+ 794 435
= 3432 894
= 1097 1122
imp 3434 89
all 3435
imp 3436 89
+ 1127 590
= 17 3438
imp 3439 89
all 3440
imp 3441 89
imp 3442 89
imp 3437 3443
imp 3444 89
imp 3445 89
imp 1118 3446
imp 3447 89
imp 3448 89
imp 247 3449
imp 3450 89
imp 3451 89
all 3452
imp 3453 89
imp 3454 89
all 3455
imp 3456 89
= 2043 2286
imp 3458 89
all 3459
imp 3460 89
+ 2291 583
= 17 3462
imp 3463 89
all 3464
imp 3465 89
imp 3466 89
imp 3461 3467
imp 3468 89
imp 3469 89
imp 2283 3470
imp 3471 89
imp 3472 89
imp 247 3473
imp 3474 89
imp 3475 89
all 3476
imp 3477 89
imp 3478 89
all 3479
imp 3480 89
+ 1476 1
= 3482 894
imp 3483 89
all 3484
imp 3485 89
imp 3486 2103
+ 894 1
= 3488 1035
imp 3489 89
all 3490
imp 3491 89
+ 1119 112
= 3493 1148
= 169 2895
imp 3495 89
all 3496
imp 3497 89
imp 3498 286
all 3499
all 3500
* 2754 5
s 3502
= 902 3503
imp 3504 89
all 3505
imp 3506 89
* 1 3503
+ 3508 435
= 17 3509
imp 3510 89
all 3511
imp 3512 89
imp 3513 89
imp 3507 3514
imp 3515 89
imp 3516 89
imp 3501 3517
imp 3518 89
imp 3519 89
imp 247 3520
imp 3521 89
imp 3522 89
all 3523
imp 3524 89
imp 3525 89
all 3526
imp 3527 89
= 633 3123
imp 3529 89
all 3530
imp 3531 89
+ 3128 127
= 17 3533
imp 3534 89
all 3535
imp 3536 89
imp 3537 89
imp 3532 3538
imp 3539 89
imp 3540 89
imp 3121 3541
imp 3542 89
imp 3543 89
imp 247 3544
imp 3545 89
imp 3546 89
all 3547
imp 3548 89
imp 3549 89
all 3550
imp 3551 89
imp 3552 2718
imp 3553 89
imp 3554 89
imp 3528 3555
imp 3556 89
imp 3557 89
imp 3494 3558
imp 3559 89
imp 3560 89
all 3561
imp 3562 89
imp 3563 89
all 3564
imp 3565 89
imp 3566 89
all 3567
imp 3568 89
imp 3569 89
all 3570
imp 3571 89
imp 3492 3572
imp 3573 89
imp 3487 3574
imp 3575 89
+ 1658 1
= 3577 894
imp 3578 89
all 3579
imp 3580 89
imp 3581 1461
= 3488 1476
imp 3583 89
all 3584
imp 3585 89
= 3493 2276
= 169 2896
imp 3588 89
all 3589
imp 3590 89
imp 3591 286
all 3592
all 3593
s 2754
* 3595 5
s 3596
= 902 3597
imp 3598 89
all 3599
imp 3600 89
* 1 3597
+ 3602 435
= 17 3603
imp 3604 89
all 3605
imp 3606 89
imp 3607 89
imp 3601 3608
imp 3609 89
imp 3610 89
imp 3594 3611
imp 3612 89
imp 3613 89
imp 247 3614
imp 3615 89
imp 3616 89
all 3617
imp 3618 89
imp 3619 89
all 3620
imp 3621 89
imp 3552 1544
imp 3623 89
imp 3624 89
imp 3622 3625
imp 3626 89
imp 3627 89
imp 3587 3628
imp 3629 89
imp 3630 89
all 3631
imp 3632 89
imp 3633 89
all 3634
imp 3635 89
imp 3636 89
all 3637
imp 3638 89
imp 3639 89
all 3640
imp 3641 89
imp 3586 3642
imp 3643 89
imp 3582 3644
imp 3645 89
= 2043 3503
imp 3647 89
all 3648
imp 3649 89
+ 3508 583
= 17 3651
imp 3652 89
all 3653
imp 3654 89
imp 3655 89
imp 3650 3656
imp 3657 89
imp 3658 89
imp 3501 3659
imp 3660 89
imp 3661 89
imp 247 3662
imp 3663 89
imp 3664 89
all 3665
imp 3666 89
imp 3667 89
all 3668
imp 3669 89
+ 2762 1
= 3671 1148
imp 3672 89
all 3673
imp 3674 89
imp 3675 191
+ 1148 1
= 3677 2133
imp 3678 89
all 3679
imp 3680 89
+ 2436 112
= 3682 2398
v n23
s 3684
= 169 3685
imp 3686 89
all 3687
imp 3688 89
imp 3689 286
all 3690
all 3691
s 2887
* 3693 5
s 3694
= 902 3695
imp 3696 89
all 3697
imp 3698 89
* 1 3695
+ 3700 435
= 17 3701
imp 3702 89
all 3703
imp 3704 89
imp 3705 89
imp 3699 3706
imp 3707 89
imp 3708 89
imp 3692 3709
imp 3710 89
imp 3711 89
imp 247 3712
imp 3713 89
imp 3714 89
all 3715
imp 3716 89
imp 3717 89
all 3718
imp 3719 89
= 169 3235
imp 3721 89
all 3722
imp 3723 89
imp 3724 286
all 3725
all 3726
* 3244 5
s 3728
= 633 3729
imp 3730 89
all 3731
imp 3732 89
* 1 3729
+ 3734 127
= 17 3735
imp 3736 89
all 3737
imp 3738 89
imp 3739 89
imp 3733 3740
imp 3741 89
imp 3742 89
imp 3727 3743
imp 3744 89
imp 3745 89
imp 247 3746
imp 3747 89
imp 3748 89
all 3749
imp 3750 89
imp 3751 89
all 3752
imp 3753 89
imp 3754 1618
imp 3755 89
imp 3756 89
imp 3720 3757
imp 3758 89
imp 3759 89
imp 3683 3760
imp 3761 89
imp 3762 89
all 3763
imp 3764 89
imp 3765 89
all 3766
imp 3767 89
imp 3768 89
all 3769
imp 3770 89
imp 3771 89
all 3772
imp 3773 89
imp 3681 3774
imp 3775 89
imp 3676 3776
imp 3777 89
imp 3778 2194
imp 3779 89
imp 3780 89
imp 2120 3781
imp 3782 89
imp 3783 89
imp 2435 3784
imp 3785 89
imp 3786 89
imp 3670 3787
imp 3788 89
imp 3789 89
all 3790
imp 3791 89
imp 3792 89
all 3793
imp 3794 89
imp 3795 89
all 3796
imp 3797 89
imp 3798 89
all 3799
imp 3800 89
* 1511 17
= 1376 3802
imp 3803 89
imp 3009 3804
imp 3805 89
imp 3806 89
imp 3801 3807
imp 3808 89
imp 3809 89
imp 3646 3810
imp 3811 89
imp 3812 89
imp 3576 3813
imp 3814 89
imp 3815 89
imp 3481 3816
imp 3817 89
imp 3818 89
imp 3457 3819
imp 3820 89
imp 3821 89
imp 3433 3822
imp 3823 89
imp 3824 89
all 3825
imp 3826 89
imp 3827 89
all 3828
imp 3829 89
imp 3830 89
all 3831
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
= 2043 435
imp 3843 89
all 3844
imp 3845 89
imp 3846 191
= 2269 583
imp 3848 89
all 3849
imp 3850 89
= 2274 794
= 902 1159
imp 3853 89
all 3854
imp 3855 89
+ 1164 435
= 17 3857
imp 3858 89
all 3859
imp 3860 89
imp 3861 89
imp 3856 3862
imp 3863 89
imp 3864 89
imp 1155 3865
imp 3866 89
imp 3867 89
imp 247 3868
imp 3869 89
imp 3870 89
all 3871
imp 3872 89
imp 3873 89
all 3874
imp 3875 89
imp 3876 2338
imp 3877 89
imp 3878 89
imp 3852 3879
imp 3880 89
imp 3881 89
all 3882
imp 3883 89
imp 3884 89
all 3885
imp 3886 89
imp 3887 89
all 3888
imp 3889 89
imp 3890 89
all 3891
imp 3892 89
imp 3851 3893
imp 3894 89
imp 3847 3895
imp 3896 89
imp 3897 89
all 3898
= 1097 17
imp 3900 89
all 3901
imp 3902 89
imp 3903 191
= 25 590
imp 3905 89
all 3906
imp 3907 89
= 1033 894
imp 1147 1735
imp 3910 89
imp 3911 89
imp 3909 3912
imp 3913 89
imp 3914 89
all 3915
imp 3916 89
imp 3917 89
all 3918
imp 3919 89
imp 3920 89
all 3921
imp 3922 89
imp 3923 89
all 3924
imp 3925 89
imp 3908 3926
imp 3927 89
imp 3904 3928
imp 3929 89
imp 3930 89
all 3931
imp 3932 89
spec 2041 127 2585
spec 3933 112 3934
+ 894 435
= 3936 1035
= 1097 2687
imp 3938 89
all 3939
imp 3940 89
+ 2692 590
= 17 3942
imp 3943 89
all 3944
imp 3945 89
imp 3946 89
imp 3941 3947
imp 3948 89
imp 3949 89
imp 2685 3950
imp 3951 89
imp 3952 89
imp 247 3953
imp 3954 89
imp 3955 89
all 3956
imp 3957 89
imp 3958 89
all 3959
imp 3960 89
= 2043 2143
imp 3962 89
all 3963
imp 3964 89
+ 2148 583
= 17 3966
imp 3967 89
all 3968
imp 3969 89
imp 3970 89
imp 3965 3971
imp 3972 89
imp 3973 89
imp 2140 3974
imp 3975 89
imp 3976 89
imp 247 3977
imp 3978 89
imp 3979 89
all 3980
imp 3981 89
imp 3982 89
all 3983
imp 3984 89
+ 1157 1
= 3986 1035
imp 3987 89
all 3988
imp 3989 89
imp 3990 2103
+ 1035 1
= 3992 1156
imp 3993 89
all 3994
imp 3995 89
+ 1148 112
= 3997 1111
= 902 2934
imp 3999 89
all 4000
imp 4001 89
+ 2939 435
= 17 4003
imp 4004 89
all 4005
imp 4006 89
imp 4007 89
imp 4002 4008
imp 4009 89
imp 4010 89
imp 2932 4011
imp 4012 89
imp 4013 89
imp 247 4014
imp 4015 89
imp 4016 89
all 4017
imp 4018 89
imp 4019 89
all 4020
imp 4021 89
= 633 3503
imp 4023 89
all 4024
imp 4025 89
+ 3508 127
= 17 4027
imp 4028 89
all 4029
imp 4030 89
imp 4031 89
imp 4026 4032
imp 4033 89
imp 4034 89
imp 3501 4035
imp 4036 89
imp 4037 89
imp 247 4038
imp 4039 89
imp 4040 89
all 4041
imp 4042 89
imp 4043 89
all 4044
imp 4045 89
imp 4046 2718
imp 4047 89
imp 4048 89
imp 4022 4049
imp 4050 89
imp 4051 89
imp 3998 4052
imp 4053 89
imp 4054 89
all 4055
imp 4056 89
imp 4057 89
all 4058
imp 4059 89
imp 4060 89
all 4061
imp 4062 89
imp 4063 89
all 4064
imp 4065 89
imp 3996 4066
imp 4067 89
imp 3991 4068
imp 4069 89
+ 2284 1
= 4071 1035
imp 4072 89
all 4073
imp 4074 89
imp 4075 1461
= 3992 1157
imp 4077 89
all 4078
imp 4079 89
= 3997 2133
= 169 3244
imp 4082 89
all 4083
imp 4084 89
imp 4085 286
all 4086
all 4087
s 2398
* 4089 5
s 4090
= 902 4091
imp 4092 89
all 4093
imp 4094 89
* 1 4091
+ 4096 435
= 17 4097
imp 4098 89
all 4099
imp 4100 89
imp 4101 89
imp 4095 4102
imp 4103 89
imp 4104 89
imp 4088 4105
imp 4106 89
imp 4107 89
imp 247 4108
imp 4109 89
imp 4110 89
all 4111
imp 4112 89
imp 4113 89
all 4114
imp 4115 89
imp 4046 1544
imp 4117 89
imp 4118 89
imp 4116 4119
imp 4120 89
imp 4121 89
imp 4081 4122
imp 4123 89
imp 4124 89
all 4125
imp 4126 89
imp 4127 89
all 4128
imp 4129 89
imp 4130 89
all 4131
imp 4132 89
imp 4133 89
all 4134
imp 4135 89
imp 4080 4136
imp 4137 89
imp 4076 4138
imp 4139 89
= 2043 2934
imp 4141 89
all 4142
imp 4143 89
+ 2939 583
= 17 4145
imp 4146 89
all 4147
imp 4148 89
imp 4149 89
imp 4144 4150
imp 4151 89
imp 4152 89
imp 2932 4153
imp 4154 89
imp 4155 89
imp 247 4156
imp 4157 89
imp 4158 89
all 4159
imp 4160 89
imp 4161 89
all 4162
imp 4163 89
+ 2408 1
= 4165 1111
imp 4166 89
all 4167
imp 4168 89
imp 4169 191
+ 1111 1
= 4171 2407
imp 4172 89
all 4173
imp 4174 89
+ 2397 112
= 4176 2896
v n24
s 4178
= 169 4179
imp 4180 89
all 4181
imp 4182 89
imp 4183 286
all 4184
all 4185
s 3236
* 4187 5
s 4188
= 902 4189
imp 4190 89
all 4191
imp 4192 89
* 1 4189
+ 4194 435
= 17 4195
imp 4196 89
all 4197
imp 4198 89
imp 4199 89
imp 4193 4200
imp 4201 89
imp 4202 89
imp 4186 4203
imp 4204 89
imp 4205 89
imp 247 4206
imp 4207 89
imp 4208 89
all 4209
imp 4210 89
imp 4211 89
all 4212
imp 4213 89
= 169 3684
imp 4215 89
all 4216
imp 4217 89
imp 4218 286
all 4219
all 4220
* 2887 5
s 4222
= 633 4223
imp 4224 89
all 4225
imp 4226 89
* 1 4223
+ 4228 127
= 17 4229
imp 4230 89
all 4231
imp 4232 89
imp 4233 89
imp 4227 4234
imp 4235 89
imp 4236 89
imp 4221 4237
imp 4238 89
imp 4239 89
imp 247 4240
imp 4241 89
imp 4242 89
all 4243
imp 4244 89
imp 4245 89
all 4246
imp 4247 89
imp 4248 1618
imp 4249 89
imp 4250 89
imp 4214 4251
imp 4252 89
imp 4253 89
imp 4177 4254
imp 4255 89
imp 4256 89
all 4257
imp 4258 89
imp 4259 89
all 4260
imp 4261 89
imp 4262 89
all 4263
imp 4264 89
imp 4265 89
all 4266
imp 4267 89
imp 4175 4268
imp 4269 89
imp 4170 4270
imp 4271 89
imp 4272 2194
imp 4273 89
imp 4274 89
imp 2120 4275
imp 4276 89
imp 4277 89
imp 3622 4278
imp 4279 89
imp 4280 89
imp 4164 4281
imp 4282 89
imp 4283 89
all 4284
imp 4285 89
imp 4286 89
all 4287
imp 4288 89
imp 4289 89
all 4290
imp 4291 89
imp 4292 89
all 4293
imp 4294 89
* 1476 17
= 1376 4296
imp 4297 89
imp 3009 4298
imp 4299 89
imp 4300 89
imp 4295 4301
imp 4302 89
imp 4303 89
imp 4140 4304
imp 4305 89
imp 4306 89
imp 4070 4307
imp 4308 89
imp 4309 89
imp 3985 4310
imp 4311 89
imp 4312 89
imp 3961 4313
imp 4314 89
imp 4315 89
imp 3937 4316
imp 4317 89
imp 4318 89
all 4319
imp 4320 89
imp 4321 89
all 4322
imp 4323 89
imp 4324 89
all 4325
imp 4326 89
imp 4327 89
all 4328
imp 4329 89
imp 4330 89
all 4331
imp 4332 89
imp 4333 89
all 4334
imp 4335 89
imp 2192 89
all 4337
+ 2075 1
= 4339 17
imp 4340 89
all 4341
imp 4342 89
imp 4343 191
= 25 903
imp 4345 89
all 4346
imp 4347 89
= 1033 1476
imp 2872 1735
imp 4350 89
imp 4351 89
imp 4349 4352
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
imp 4363 89
all 4364
imp 4365 89
imp 4348 4366
imp 4367 89
imp 4344 4368
imp 4369 89
imp 4370 89
all 4371
imp 4372 89
spec 2041 634 2585
spec 4373 127 4374
+ 1035 435
= 4376 1156
= 1097 2445
imp 4378 89
all 4379
imp 4380 89
+ 2450 590
= 17 4382
imp 4383 89
all 4384
imp 4385 89
imp 4386 89
imp 4381 4387
imp 4388 89
imp 4389 89
imp 2443 4390
imp 4391 89
imp 4392 89
imp 247 4393
imp 4394 89
imp 4395 89
all 4396
imp 4397 89
imp 4398 89
all 4399
imp 4400 89
= 2043 2847
imp 4402 89
all 4403
imp 4404 89
+ 2852 583
= 17 4406
imp 4407 89
all 4408
imp 4409 89
imp 4410 89
imp 4405 4411
imp 4412 89
imp 4413 89
imp 2844 4414
imp 4415 89
imp 4416 89
imp 247 4417
imp 4418 89
imp 4419 89
all 4420
imp 4421 89
imp 4422 89
all 4423
imp 4424 89
+ 1120 1
= 4426 1156
imp 4427 89
all 4428
imp 4429 89
imp 4430 2103
= 2879 1119
imp 4432 89
all 4433
imp 4434 89
= 2884 2406
= 902 3281
imp 4437 89
all 4438
imp 4439 89
+ 3286 435
= 17 4441
imp 4442 89
all 4443
imp 4444 89
imp 4445 89
imp 4440 4446
imp 4447 89
imp 4448 89
imp 3279 4449
imp 4450 89
imp 4451 89
imp 247 4452
imp 4453 89
imp 4454 89
all 4455
imp 4456 89
imp 4457 89
all 4458
imp 4459 89
imp 2959 2718
imp 4461 89
imp 4462 89
imp 4460 4463
imp 4464 89
imp 4465 89
imp 4436 4466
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
imp 4435 4480
imp 4481 89
imp 4431 4482
imp 4483 89
imp 2877 1461
imp 2959 1544
imp 4486 89
imp 4487 89
imp 2924 4488
imp 4489 89
imp 4490 89
imp 2885 4491
imp 4492 89
imp 4493 89
all 4494
imp 4495 89
imp 4496 89
all 4497
imp 4498 89
imp 4499 89
all 4500
imp 4501 89
imp 4502 89
all 4503
imp 4504 89
imp 2883 4505
imp 4506 89
imp 4485 4507
imp 4508 89
= 2043 3281
imp 4510 89
all 4511
imp 4512 89
+ 3286 583
= 17 4514
imp 4515 89
all 4516
imp 4517 89
imp 4518 89
imp 4513 4519
imp 4520 89
imp 4521 89
imp 3279 4522
imp 4523 89
imp 4524 89
imp 247 4525
imp 4526 89
imp 4527 89
all 4528
imp 4529 89
imp 4530 89
all 4531
imp 4532 89
+ 3595 1
= 4534 2406
imp 4535 89
all 4536
imp 4537 89
imp 4538 191
+ 2406 1
= 4540 2754
imp 4541 89
all 4542
imp 4543 89
+ 2895 112
= 4545 3244
v n25
s 4547
= 169 4548
imp 4549 89
all 4550
imp 4551 89
imp 4552 286
all 4553
all 4554
s 3685
* 4556 5
s 4557
= 902 4558
imp 4559 89
all 4560
imp 4561 89
* 1 4558
+ 4563 435
= 17 4564
imp 4565 89
all 4566
imp 4567 89
imp 4568 89
imp 4562 4569
imp 4570 89
imp 4571 89
imp 4555 4572
imp 4573 89
imp 4574 89
imp 247 4575
imp 4576 89
imp 4577 89
all 4578
imp 4579 89
imp 4580 89
all 4581
imp 4582 89
= 169 4178
imp 4584 89
all 4585
imp 4586 89
imp 4587 286
all 4588
all 4589
* 3236 5
s 4591
= 633 4592
imp 4593 89
all 4594
imp 4595 89
* 1 4592
+ 4597 127
= 17 4598
imp 4599 89
all 4600
imp 4601 89
imp 4602 89
imp 4596 4603
imp 4604 89
imp 4605 89
imp 4590 4606
imp 4607 89
imp 4608 89
imp 247 4609
imp 4610 89
imp 4611 89
all 4612
imp 4613 89
imp 4614 89
all 4615
imp 4616 89
imp 4617 1618
imp 4618 89
imp 4619 89
imp 4583 4620
imp 4621 89
imp 4622 89
imp 4546 4623
imp 4624 89
imp 4625 89
all 4626
imp 4627 89
imp 4628 89
all 4629
imp 4630 89
imp 4631 89
all 4632
imp 4633 89
imp 4634 89
all 4635
imp 4636 89
imp 4544 4637
imp 4638 89
imp 4539 4639
imp 4640 89
imp 4641 2194
imp 4642 89
imp 4643 89
imp 2120 4644
imp 4645 89
imp 4646 89
imp 4116 4647
imp 4648 89
imp 4649 89
imp 4533 4650
imp 4651 89
imp 4652 89
all 4653
imp 4654 89
imp 4655 89
all 4656
imp 4657 89
imp 4658 89
all 4659
imp 4660 89
imp 4661 89
all 4662
imp 4663 89
* 1157 17
= 1376 4665
imp 4666 89
imp 3009 4667
imp 4668 89
imp 4669 89
imp 4664 4670
imp 4671 89
imp 4672 89
imp 4509 4673
imp 4674 89
imp 4675 89
imp 4484 4676
imp 4677 89
imp 4678 89
imp 4425 4679
imp 4680 89
imp 4681 89
imp 4401 4682
imp 4683 89
imp 4684 89
imp 4377 4685
imp 4686 89
imp 4687 89
all 4688
imp 4689 89
imp 4690 89
all 4691
imp 4692 89
imp 4693 89
all 4694
imp 4695 89
imp 4696 89
all 4697
imp 4698 89
imp 4699 89
all 4700
imp 4701 89
imp 4702 89
all 4703
imp 4704 89
= 2043 2687
imp 4706 89
all 4707
imp 4708 89
+ 2692 583
= 17 4710
imp 4711 89
all 4712
imp 4713 89
imp 4714 89
imp 4709 4715
imp 4716 89
imp 4717 89
imp 2685 4718
imp 4719 89
imp 4720 89
imp 247 4721
imp 4722 89
imp 4723 89
all 4724
imp 4725 89
imp 4726 89
all 4727
imp 4728 89
imp 4075 191
imp 4046 1618
imp 4731 89
imp 4732 89
imp 4116 4733
imp 4734 89
imp 4735 89
imp 4081 4736
imp 4737 89
imp 4738 89
all 4739
imp 4740 89
imp 4741 89
all 4742
imp 4743 89
imp 4744 89
all 4745
imp 4746 89
imp 4747 89
all 4748
imp 4749 89
imp 4080 4750
imp 4751 89
imp 4730 4752
imp 4753 89
imp 4754 2194
imp 4755 89
imp 4756 89
imp 2120 4757
imp 4758 89
imp 4759 89
imp 2168 4760
imp 4761 89
imp 4762 89
imp 4729 4763
imp 4764 89
imp 4765 89
all 4766
imp 4767 89
imp 4768 89
all 4769
imp 4770 89
imp 4771 89
all 4772
imp 4773 89
imp 4774 89
all 4775
imp 4776 89
imp 4777 89
all 4778
= 2873 583
imp 4780 89
all 4781
imp 4782 89
imp 4783 191
= 1104 1120
imp 4785 89
all 4786
imp 4787 89
= 1109 2407
imp 2924 2171
imp 4790 89
imp 4791 89
imp 4789 4792
imp 4793 89
imp 4794 89
all 4795
imp 4796 89
imp 4797 89
all 4798
imp 4799 89
imp 4800 89
all 4801
imp 4802 89
imp 4803 89
all 4804
imp 4805 89
imp 4788 4806
imp 4807 89
imp 4784 4808
imp 4809 89
imp 4810 2194
imp 4811 89
imp 4812 89
imp 2120 4813
imp 4814 89
imp 4815 89
imp 2102 4816
imp 4817 89
imp 4818 89
imp 2837 4819
imp 4820 89
imp 4821 89
all 4822
imp 4823 89
imp 4824 89
all 4825
imp 4826 89
imp 4827 89
all 4828
imp 4829 89
imp 4830 89
all 4831
imp 4832 89
imp 4833 89
all 4834
imp 4835 89
mp 2222 2585 2585
spec 2221 583 4837
spec 4836 435 4838
+ 1156 435
= 4840 1119
= 1097 3123
imp 4842 89
all 4843
imp 4844 89
+ 3128 590
= 17 4846
imp 4847 89
all 4848
imp 4849 89
imp 4850 89
imp 4845 4851
imp 4852 89
imp 4853 89
imp 3121 4854
imp 4855 89
imp 4856 89
imp 247 4857
imp 4858 89
imp 4859 89
all 4860
imp 4861 89
imp 4862 89
all 4863
imp 4864 89
= 2043 2764
imp 4866 89
all 4867
imp 4868 89
+ 2769 583
= 17 4870
imp 4871 89
all 4872
imp 4873 89
imp 4874 89
imp 4869 4875
imp 4876 89
imp 4877 89
imp 2761 4878
imp 4879 89
imp 4880 89
imp 247 4881
imp 4882 89
imp 4883 89
all 4884
imp 4885 89
imp 4886 89
all 4887
imp 4888 89
+ 2276 1
= 4890 1119
imp 4891 89
all 4892
imp 4893 89
imp 4894 2103
= 3228 1148
imp 4896 89
all 4897
imp 4898 89
= 3233 2436
= 902 3729
imp 4901 89
all 4902
imp 4903 89
+ 3734 435
= 17 4905
imp 4906 89
all 4907
imp 4908 89
imp 4909 89
imp 4904 4910
imp 4911 89
imp 4912 89
imp 3727 4913
imp 4914 89
imp 4915 89
imp 247 4916
imp 4917 89
imp 4918 89
all 4919
imp 4920 89
imp 4921 89
all 4922
imp 4923 89
imp 3306 2718
imp 4925 89
imp 4926 89
imp 4924 4927
imp 4928 89
imp 4929 89
imp 4900 4930
imp 4931 89
imp 4932 89
all 4933
imp 4934 89
imp 4935 89
all 4936
imp 4937 89
imp 4938 89
all 4939
imp 4940 89
imp 4941 89
all 4942
imp 4943 89
imp 4899 4944
imp 4945 89
imp 4895 4946
imp 4947 89
imp 3226 1461
imp 3306 1544
imp 4950 89
imp 4951 89
imp 3272 4952
imp 4953 89
imp 4954 89
imp 3234 4955
imp 4956 89
imp 4957 89
all 4958
imp 4959 89
imp 4960 89
all 4961
imp 4962 89
imp 4963 89
all 4964
imp 4965 89
imp 4966 89
all 4967
imp 4968 89
imp 3232 4969
imp 4970 89
imp 4949 4971
imp 4972 89
= 2043 3729
imp 4974 89
all 4975
imp 4976 89
+ 3734 583
= 17 4978
imp 4979 89
all 4980
imp 4981 89
imp 4982 89
imp 4977 4983
imp 4984 89
imp 4985 89
imp 3727 4986
imp 4987 89
imp 4988 89
imp 247 4989
imp 4990 89
imp 4991 89
all 4992
imp 4993 89
imp 4994 89
all 4995
imp 4996 89
+ 4089 1
= 4998 2436
imp 4999 89
all 5000
imp 5001 89
imp 5002 191
+ 2436 1
= 5004 2398
imp 5005 89
all 5006
imp 5007 89
+ 2925 112
= 5009 2887
v n26
s 5011
= 169 5012
imp 5013 89
all 5014
imp 5015 89
imp 5016 286
all 5017
all 5018
s 4179
* 5020 5
s 5021
= 902 5022
imp 5023 89
all 5024
imp 5025 89
* 1 5022
+ 5027 435
= 17 5028
imp 5029 89
all 5030
imp 5031 89
imp 5032 89
imp 5026 5033
imp 5034 89
imp 5035 89
imp 5019 5036
imp 5037 89
imp 5038 89
imp 247 5039
imp 5040 89
imp 5041 89
all 5042
imp 5043 89
imp 5044 89
all 5045
imp 5046 89
= 169 4547
imp 5048 89
all 5049
imp 5050 89
imp 5051 286
all 5052
all 5053
* 3685 5
s 5055
= 633 5056
imp 5057 89
all 5058
imp 5059 89
* 1 5056
+ 5061 127
= 17 5062
imp 5063 89
all 5064
imp 5065 89
imp 5066 89
imp 5060 5067
imp 5068 89
imp 5069 89
imp 5054 5070
imp 5071 89
imp 5072 89
imp 247 5073
imp 5074 89
imp 5075 89
all 5076
imp 5077 89
imp 5078 89
all 5079
imp 5080 89
imp 5081 1618
imp 5082 89
imp 5083 89
imp 5047 5084
imp 5085 89
imp 5086 89
imp 5010 5087
imp 5088 89
imp 5089 89
all 5090
imp 5091 89
imp 5092 89
all 5093
imp 5094 89
imp 5095 89
all 5096
imp 5097 89
imp 5098 89
all 5099
imp 5100 89
imp 5008 5101
imp 5102 89
imp 5003 5103
imp 5104 89
imp 5105 2194
imp 5106 89
imp 5107 89
imp 2120 5108
imp 5109 89
imp 5110 89
imp 2924 5111
imp 5112 89
imp 5113 89
imp 4997 5114
imp 5115 89
imp 5116 89
all 5117
imp 5118 89
imp 5119 89
all 5120
imp 5121 89
imp 5122 89
all 5123
imp 5124 89
imp 5125 89
all 5126
imp 5127 89
* 1120 17
= 1376 5129
imp 5130 89
imp 3009 5131
imp 5132 89
imp 5133 89
imp 5128 5134
imp 5135 89
imp 5136 89
imp 4973 5137
imp 5138 89
imp 5139 89
imp 4948 5140
imp 5141 89
imp 5142 89
imp 4889 5143
imp 5144 89
imp 5145 89
imp 4865 5146
imp 5147 89
imp 5148 89
imp 4841 5149
imp 5150 89
imp 5151 89
all 5152
imp 5153 89
imp 5154 89
all 5155
imp 5156 89
imp 5157 89
all 5158
imp 5159 89
imp 5160 89
all 5161
imp 5162 89
imp 5163 89
all 5164
imp 5165 89
imp 5166 89
all 5167
imp 5168 89
+ 1035 894
= 5170 1156
= 1512 4665
imp 5172 89
imp 3009 5173
imp 5174 89
imp 5175 89
imp 4664 5176
imp 5177 89
imp 5178 89
imp 4509 5179
imp 5180 89
imp 5181 89
imp 4484 5182
imp 5183 89
imp 5184 89
imp 4425 5185
imp 5186 89
imp 5187 89
imp 4401 5188
imp 5189 89
imp 5190 89
imp 5171 5191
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
imp 5202 89
all 5203
imp 5204 89
imp 5205 89
all 5206
imp 5207 89
spec 5167 435 2585
+ 894 794
= 5210 1035
= 3482 2687
imp 5212 89
all 5213
imp 5214 89
+ 2692 1035
= 17 5216
imp 5217 89
all 5218
imp 5219 89
imp 5220 89
imp 5215 5221
imp 5222 89
imp 5223 89
imp 2685 5224
imp 5225 89
imp 5226 89
imp 247 5227
imp 5228 89
imp 5229 89
all 5230
imp 5231 89
imp 5232 89
all 5233
imp 5234 89
* 761 5
= 3007 5236
= 1044 4296
imp 5238 89
imp 5237 5239
imp 5240 89
imp 5241 89
imp 4295 5242
imp 5243 89
imp 5244 89
imp 4140 5245
imp 5246 89
imp 5247 89
imp 4070 5248
imp 5249 89
imp 5250 89
imp 3985 5251
imp 5252 89
imp 5253 89
imp 5235 5254
imp 5255 89
imp 5256 89
imp 5211 5257
imp 5258 89
imp 5259 89
all 5260
imp 5261 89
imp 5262 89
all 5263
imp 5264 89
imp 5265 89
all 5266
imp 5267 89
imp 5268 89
all 5269
imp 5270 89
spec 5206 127 2585
+ 794 761
= 5273 894
= 3104 1122
imp 5275 89
all 5276
imp 5277 89
+ 1127 894
= 17 5279
imp 5280 89
all 5281
imp 5282 89
imp 5283 89
imp 5278 5284
imp 5285 89
imp 5286 89
imp 1118 5287
imp 5288 89
imp 5289 89
imp 247 5290
imp 5291 89
imp 5292 89
all 5293
imp 5294 89
imp 5295 89
all 5296
imp 5297 89
= 2642 2286
imp 5299 89
all 5300
imp 5301 89
+ 2291 794
= 17 5303
imp 5304 89
all 5305
imp 5306 89
imp 5307 89
imp 5302 5308
imp 5309 89
imp 5310 89
imp 2283 5311
imp 5312 89
imp 5313 89
imp 247 5314
imp 5315 89
imp 5316 89
all 5317
imp 5318 89
imp 5319 89
all 5320
imp 5321 89
* 1 583
* 590 5
= 5323 5324
= 904 3802
imp 5326 89
imp 5325 5327
imp 5328 89
imp 5329 89
imp 3801 5330
imp 5331 89
imp 5332 89
imp 3646 5333
imp 5334 89
imp 5335 89
imp 3576 5336
imp 5337 89
imp 5338 89
imp 5322 5339
imp 5340 89
imp 5341 89
imp 5298 5342
imp 5343 89
imp 5344 89
imp 5274 5345
imp 5346 89
imp 5347 89
all 5348
imp 5349 89
imp 5350 89
all 5351
imp 5352 89
imp 5353 89
all 5354
imp 5355 89
spec 5269 112 2585
+ 761 590
= 5358 794
= 2642 1159
imp 5360 89
all 5361
imp 5362 89
+ 1164 794
= 17 5364
imp 5365 89
all 5366
imp 5367 89
imp 5368 89
imp 5363 5369
imp 5370 89
imp 5371 89
imp 1155 5372
imp 5373 89
imp 5374 89
imp 247 5375
imp 5376 89
imp 5377 89
all 5378
imp 5379 89
imp 5380 89
all 5381
imp 5382 89
+ 903 1
= 5384 1660
imp 5385 89
all 5386
imp 5387 89
+ 1665 761
= 17 5389
imp 5390 89
all 5391
imp 5392 89
imp 5393 89
imp 5388 5394
imp 5395 89
imp 5396 89
imp 1657 5397
imp 5398 89
imp 5399 89
imp 247 5400
imp 5401 89
imp 5402 89
all 5403
imp 5404 89
imp 5405 89
all 5406
imp 5407 89
imp 3108 1102
imp 2470 1190
imp 5410 89
imp 5411 89
imp 3148 5412
imp 5413 89
imp 5414 89
imp 3114 5415
imp 5416 89
imp 5417 89
all 5418
imp 5419 89
imp 5420 89
all 5421
imp 5422 89
imp 5423 89
all 5424
imp 5425 89
imp 5426 89
all 5427
imp 5428 89
imp 3113 5429
imp 5430 89
imp 5409 5431
imp 5432 89
* 1 435
* 583 5
= 5434 5435
* 1043 127
= 939 5437
imp 5438 89
imp 5436 5439
imp 5440 89
imp 5441 89
imp 3353 5442
imp 5443 89
imp 5444 89
imp 3197 5445
imp 5446 89
imp 5447 89
imp 5433 5448
imp 5449 89
imp 5450 89
imp 5408 5451
imp 5452 89
imp 5453 89
imp 5383 5454
imp 5455 89
imp 5456 89
imp 5359 5457
imp 5458 89
imp 5459 89
all 5460
imp 5461 89
imp 5462 89
all 5463
imp 5464 89
spec 5354 17 2585
+ 590 583
= 5467 761
= 5384 1478
imp 5469 89
all 5470
imp 5471 89
+ 1483 761
= 17 5473
imp 5474 89
all 5475
imp 5476 89
imp 5477 89
imp 5472 5478
imp 5479 89
imp 5480 89
imp 1475 5481
imp 5482 89
imp 5483 89
imp 247 5484
imp 5485 89
imp 5486 89
all 5487
imp 5488 89
imp 5489 89
all 5490
imp 5491 89
= 1097 1589
imp 5493 89
all 5494
imp 5495 89
+ 1594 590
= 17 5497
imp 5498 89
all 5499
imp 5500 89
imp 5501 89
imp 5496 5502
imp 5503 89
imp 5504 89
imp 1586 5505
imp 5506 89
imp 5507 89
imp 247 5508
imp 5509 89
imp 5510 89
all 5511
imp 5512 89
imp 5513 89
all 5514
imp 5515 89
= 112 0
imp 2646 5517
* 59 590
= 5519 17
imp 5520 89
imp 999 5521
imp 5522 89
imp 5523 89
imp 2712 5524
imp 5525 89
imp 5526 89
imp 2678 5527
imp 5528 89
imp 5529 89
imp 2654 5530
imp 5531 89
imp 5532 89
all 5533
imp 5534 89
imp 5535 89
all 5536
imp 5537 89
imp 5538 89
all 5539
imp 5540 89
imp 5541 89
all 5542
imp 5543 89
imp 2652 5544
imp 5545 89
imp 5518 5546
imp 5547 89
imp 2747 2103
imp 2789 2721
imp 5550 89
imp 5551 89
imp 2753 5552
imp 5553 89
imp 5554 89
all 5555
imp 5556 89
imp 5557 89
all 5558
imp 5559 89
imp 5560 89
all 5561
imp 5562 89
imp 5563 89
all 5564
imp 5565 89
imp 2752 5566
imp 5567 89
imp 5549 5568
imp 5569 89
* 1 127
* 435 17
= 5571 5572
* 844 17
* 903 112
= 5574 5575
imp 5576 89
imp 5573 5577
imp 5578 89
imp 5579 89
imp 3006 5580
imp 5581 89
imp 5582 89
imp 5570 5583
imp 5584 89
imp 5585 89
imp 5548 5586
imp 5587 89
imp 5588 89
imp 5516 5589
imp 5590 89
imp 5591 89
imp 5492 5592
imp 5593 89
imp 5594 89
imp 5468 5595
imp 5596 89
imp 5597 89
all 5598
imp 5599 89
spec 5463 5 2585
+ 583 435
= 5602 590
= 1097 1513
imp 5604 89
all 5605
imp 5606 89
+ 1518 590
= 17 5608
imp 5609 89
all 5610
imp 5611 89
imp 5612 89
imp 5607 5613
imp 5614 89
imp 5615 89
imp 1510 5616
imp 5617 89
imp 5618 89
imp 247 5619
imp 5620 89
imp 5621 89
all 5622
imp 5623 89
imp 5624 89
all 5625
imp 5626 89
= 2043 1923
imp 5628 89
all 5629
imp 5630 89
+ 1928 583
= 17 5632
imp 5633 89
all 5634
imp 5635 89
imp 5636 89
imp 5631 5637
imp 5638 89
imp 5639 89
imp 1920 5640
imp 5641 89
imp 5642 89
imp 247 5643
imp 5644 89
imp 5645 89
all 5646
imp 5647 89
imp 5648 89
all 5649
imp 5650 89
= 5384 590
imp 5652 89
all 5653
imp 5654 89
imp 5655 2103
+ 590 1
= 5657 761
imp 5658 89
all 5659
imp 5660 89
+ 894 112
= 5662 1035
= 902 2687
imp 5664 89
all 5665
imp 5666 89
+ 2692 435
= 17 5668
imp 5669 89
all 5670
imp 5671 89
imp 5672 89
imp 5667 5673
imp 5674 89
imp 5675 89
imp 2685 5676
imp 5677 89
imp 5678 89
imp 247 5679
imp 5680 89
imp 5681 89
all 5682
imp 5683 89
imp 5684 89
all 5685
imp 5686 89
= 633 1122
imp 5688 89
all 5689
imp 5690 89
+ 1127 127
= 17 5692
imp 5693 89
all 5694
imp 5695 89
imp 5696 89
imp 5691 5697
imp 5698 89
imp 5699 89
imp 1118 5700
imp 5701 89
imp 5702 89
imp 247 5703
imp 5704 89
imp 5705 89
all 5706
imp 5707 89
imp 5708 89
all 5709
imp 5710 89
imp 5711 2718
imp 5712 89
imp 5713 89
imp 5687 5714
imp 5715 89
imp 5716 89
imp 5663 5717
imp 5718 89
imp 5719 89
all 5720
imp 5721 89
imp 5722 89
all 5723
imp 5724 89
imp 5725 89
all 5726
imp 5727 89
imp 5728 89
all 5729
imp 5730 89
imp 5661 5731
imp 5732 89
imp 5656 5733
imp 5734 89
= 4339 590
imp 5736 89
all 5737
imp 5738 89
imp 5739 1461
= 5657 903
imp 5741 89
all 5742
imp 5743 89
= 5662 1476
imp 5711 1544
imp 5746 89
imp 5747 89
imp 2872 5748
imp 5749 89
imp 5750 89
imp 5745 5751
imp 5752 89
imp 5753 89
all 5754
imp 5755 89
imp 5756 89
all 5757
imp 5758 89
imp 5759 89
all 5760
imp 5761 89
imp 5762 89
all 5763
imp 5764 89
imp 5744 5765
imp 5766 89
imp 5740 5767
imp 5768 89
* 938 17
= 1376 5770
imp 5771 89
imp 3009 5772
imp 5773 89
imp 5774 89
imp 4777 5775
imp 5776 89
imp 5777 89
imp 5769 5778
imp 5779 89
imp 5780 89
imp 5735 5781
imp 5782 89
imp 5783 89
imp 5651 5784
imp 5785 89
imp 5786 89
imp 5627 5787
imp 5788 89
imp 5789 89
imp 5603 5790
imp 5791 89
spec 5598 1 2585
mp 5603 2585 2585
mp 5627 2585 2585
mp 5651 2585 2585
mp 5735 2585 2585
mp 5769 2585 2585
mp 4777 2585 2585
= 1097 761
imp 5800 89
all 5801
imp 5802 89
= 5384 794
imp 5804 89
all 5805
imp 5806 89
imp 2747 191
imp 2712 1618
imp 5809 89
imp 5810 89
imp 2789 5811
imp 5812 89
imp 5813 89
imp 2753 5814
imp 5815 89
imp 5816 89
all 5817
imp 5818 89
imp 5819 89
all 5820
imp 5821 89
imp 5822 89
all 5823
imp 5824 89
imp 5825 89
all 5826
imp 5827 89
imp 2752 5828
imp 5829 89
imp 5808 5830
imp 5831 89
= 435 59
imp 5833 89
imp 2983 5834
imp 5835 89
imp 5836 89
imp 2120 5837
imp 5838 89
imp 5839 89
imp 2872 5840
imp 5841 89
imp 5842 89
imp 2837 5843
imp 5844 89
imp 5845 89
all 5846
imp 5847 89
imp 5848 89
all 5849
imp 5850 89
imp 5851 89
all 5852
imp 5853 89
imp 5854 89
all 5855
imp 5856 89
* 5 127
* 435 1
= 5858 5859
imp 5857 5860
imp 5832 5861
imp 5516 5862
imp 5492 5863
imp 5807 5864
= 2642 894
imp 5866 89
all 5867
imp 5868 89
= 633 1660
imp 5870 89
all 5871
imp 5872 89
+ 1665 127
= 17 5874
imp 5875 89
all 5876
imp 5877 89
imp 5878 89
imp 5873 5879
imp 5880 89
imp 5881 89
imp 1657 5882
imp 5883 89
imp 5884 89
imp 247 5885
imp 5886 89
imp 5887 89
all 5888
imp 5889 89
imp 5890 89
all 5891
imp 5892 89
= 583 59
imp 5894 89
imp 3330 5895
imp 5896 89
imp 5897 89
imp 2120 5898
imp 5899 89
imp 5900 89
imp 2789 5901
imp 5902 89
imp 5903 89
imp 3221 5904
imp 5905 89
imp 5906 89
all 5907
imp 5908 89
imp 5909 89
all 5910
imp 5911 89
imp 5912 89
all 5913
imp 5914 89
imp 5915 89
all 5916
imp 5917 89
* 583 1
= 69 5919
imp 5918 5920
imp 2494 5921
imp 5893 5922
imp 5383 5923
imp 5869 5924
all 5925
= 3104 1035
imp 5927 89
all 5928
imp 5929 89
= 633 2286
imp 5931 89
all 5932
imp 5933 89
+ 2291 127
= 17 5935
imp 5936 89
all 5937
imp 5938 89
imp 5939 89
imp 5934 5940
imp 5941 89
imp 5942 89
imp 2283 5943
imp 5944 89
imp 5945 89
imp 247 5946
imp 5947 89
imp 5948 89
all 5949
imp 5950 89
imp 5951 89
all 5952
imp 5953 89
imp 3581 191
imp 3552 1618
imp 5956 89
imp 5957 89
imp 3622 5958
imp 5959 89
imp 5960 89
imp 3587 5961
imp 5962 89
imp 5963 89
all 5964
imp 5965 89
imp 5966 89
all 5967
imp 5968 89
imp 5969 89
all 5970
imp 5971 89
imp 5972 89
all 5973
imp 5974 89
imp 3586 5975
imp 5976 89
imp 5955 5977
imp 5978 89
imp 3778 2496
imp 5980 89
imp 5981 89
imp 2120 5982
imp 5983 89
imp 5984 89
imp 2435 5985
imp 5986 89
imp 5987 89
imp 3670 5988
imp 5989 89
imp 5990 89
all 5991
imp 5992 89
imp 5993 89
all 5994
imp 5995 89
imp 5996 89
all 5997
imp 5998 89
imp 5999 89
all 6000
imp 6001 89
imp 6002 2520
imp 5979 6003
imp 5954 6004
imp 1147 6005
imp 5930 6006
all 6007
all 6008
= 3482 1156
imp 6010 89
all 6011
imp 6012 89
= 633 2143
imp 6014 89
all 6015
imp 6016 89
+ 2148 127
= 17 6018
imp 6019 89
all 6020
imp 6021 89
imp 6022 89
imp 6017 6023
imp 6024 89
imp 6025 89
imp 2140 6026
imp 6027 89
imp 6028 89
imp 247 6029
imp 6030 89
imp 6031 89
all 6032
imp 6033 89
imp 6034 89
all 6035
imp 6036 89
imp 4272 2496
imp 6038 89
imp 6039 89
imp 2120 6040
imp 6041 89
imp 6042 89
imp 3622 6043
imp 6044 89
imp 6045 89
imp 4164 6046
imp 6047 89
imp 6048 89
all 6049
imp 6050 89
imp 6051 89
all 6052
imp 6053 89
imp 6054 89
all 6055
imp 6056 89
imp 6057 89
all 6058
imp 6059 89
imp 6060 2520
imp 4754 6061
imp 6037 6062
imp 5687 6063
imp 6013 6064
all 6065
all 6066
all 6067
= 902 1119
imp 6069 89
all 6070
imp 6071 89
= 2873 435
imp 6073 89
all 6074
imp 6075 89
imp 6076 191
= 2269 1120
imp 6078 89
all 6079
imp 6080 89
= 2274 2407
imp 2924 2338
imp 6083 89
imp 6084 89
imp 6082 6085
imp 6086 89
imp 6087 89
all 6088
imp 6089 89
imp 6090 89
all 6091
imp 6092 89
imp 6093 89
all 6094
imp 6095 89
imp 6096 89
all 6097
imp 6098 89
imp 6081 6099
imp 6100 89
imp 6077 6101
imp 6102 89
= 4534 794
imp 6104 89
all 6105
imp 6106 89
imp 6107 191
= 2390 2754
imp 6109 89
all 6110
imp 6111 89
= 2395 3244
imp 4583 2473
imp 6114 89
imp 6115 89
imp 6113 6116
imp 6117 89
imp 6118 89
all 6119
imp 6120 89
imp 6121 89
all 6122
imp 6123 89
imp 6124 89
all 6125
imp 6126 89
imp 6127 89
all 6128
imp 6129 89
imp 6112 6130
imp 6131 89
imp 6108 6132
imp 6133 89
imp 6134 2496
imp 6135 89
imp 6136 89
imp 2120 6137
imp 6138 89
imp 6139 89
imp 1685 6140
imp 6141 89
imp 6142 89
imp 4533 6143
imp 6144 89
imp 6145 89
all 6146
imp 6147 89
imp 6148 89
all 6149
imp 6150 89
imp 6151 89
all 6152
imp 6153 89
imp 6154 89
all 6155
imp 6156 89
imp 6157 2520
imp 6103 6158
imp 2261 6159
imp 2678 6160
imp 6072 6161
all 6162
all 6163
all 6164
all 6165
mp 2531 2585 2585
spec 2530 590 6167
spec 6166 583 6168
spec 6068 1 6169
spec 6009 127 6170
spec 5926 112 6171
spec 5865 5 6172
mp 5803 6173 2585
mp 5627 6174 2585
mp 5651 6175 2585
mp 5769 6176 2585
mp 4777 6177 2585
mp 3009 2585 6178
* 844 1
= 6180 5575
imp 5832 6181
imp 5548 6182
imp 5468 6183
imp 3108 1461
imp 3148 3176
imp 6186 89
imp 6187 89
imp 3114 6188
imp 6189 89
imp 6190 89
all 6191
imp 6192 89
imp 6193 89
all 6194
imp 6195 89
imp 6196 89
all 6197
imp 6198 89
imp 6199 89
all 6200
imp 6201 89
imp 3113 6202
imp 6203 89
imp 6185 6204
imp 6205 89
* 938 1
= 6207 1044
imp 2494 6208
imp 6206 6209
imp 5359 6210
all 6211
+ 794 17
= 6213 894
imp 3486 1461
imp 3528 3625
imp 6216 89
imp 6217 89
imp 3494 6218
imp 6219 89
imp 6220 89
all 6221
imp 6222 89
imp 6223 89
all 6224
imp 6225 89
imp 6226 89
all 6227
imp 6228 89
imp 6229 89
all 6230
imp 6231 89
imp 3492 6232
imp 6233 89
imp 6215 6234
imp 6235 89
= 1403 1512
imp 5979 6237
imp 6236 6238
imp 6214 6239
all 6240
all 6241
= 2533 1035
= 3986 127
imp 6244 89
all 6245
imp 6246 89
imp 6247 1461
= 128 1156
imp 6249 89
all 6250
imp 6251 89
= 1467 1111
imp 4022 1547
imp 6254 89
imp 6255 89
imp 6253 6256
imp 6257 89
imp 6258 89
all 6259
imp 6260 89
imp 6261 89
all 6262
imp 6263 89
imp 6264 89
all 6265
imp 6266 89
imp 6267 89
all 6268
imp 6269 89
imp 6252 6270
imp 6271 89
imp 6248 6272
imp 6273 89
= 4071 127
imp 6275 89
all 6276
imp 6277 89
imp 6278 191
= 128 1157
imp 6280 89
all 6281
imp 6282 89
= 1467 2133
imp 4116 2547
imp 6285 89
imp 6286 89
imp 6284 6287
imp 6288 89
imp 6289 89
all 6290
imp 6291 89
imp 6292 89
all 6293
imp 6294 89
imp 6295 89
all 6296
imp 6297 89
imp 6298 89
all 6299
imp 6300 89
imp 6283 6301
imp 6302 89
imp 6279 6303
imp 6304 89
= 1403 1477
imp 6305 6306
imp 6274 6307
imp 6243 6308
all 6309
all 6310
all 6311
mp 2577 2585 2585
spec 2576 590 6313
spec 6312 583 6314
spec 6242 435 6315
spec 6212 17 6316
spec 6184 5 6317
mp 5603 6318 2585
mp 5735 6319 2585
mp 5769 6320 2585
mp 5771 6179 6321
intro 6322
mp 5774 5799 6323
intro 6324
mp 5777 5798 6325
intro 6326
mp 5780 5797 6327
intro 6328
mp 5783 5796 6329
intro 6330
mp 5786 5795 6331
intro 6332
mp 5789 5794 6333
intro 6334
mp 5792 5793 6335
intro 6336
mp 5600 5601 6337
intro 6338
mp 5465 5466 6339
intro 6340
mp 5356 5357 6341
intro 6342
mp 5271 5272 6343
intro 6344
mp 5208 5209 6345
intro 6346
mp 5169 2585 6347
intro 6348
gen 6349
mp 4779 4839 6350
intro 6351
dne 6352
mp 4705 2585 6353
intro 6354
gen 6355
mp 4338 4375 6356
intro 6357
dne 6358
mp 4336 2585 6359
intro 6360
gen 6361
mp 3899 3935 6362
intro 6363
dne 6364
mp 3842 2585 6365
intro 6366
gen 6367
mp 3430 3431 6368
intro 6369
dne 6370
mp 3394 2585 6371
intro 6372
gen 6373
mp 3052 3053 6374
intro 6375
dne 6376
mp 3050 2585 6377
intro 6378
gen 6379
mp 203 2591 6380
intro 6381
dne 6382
intro 6383
gen 6384
gen 6385
intro 6386
intro 6387
intro 6388
intro 6389
intro 2585
mp 2578 6390 6391
intro 6392
mp 2532 6393 6391
intro 6394
mp 2223 6395 6391
intro 6396
s 369
+ 6398 1
= 6399 17
imp 6400 89
all 6401
imp 6402 89
imp 6403 191
= 25 369
imp 6405 89
all 6406
imp 6407 89
= 1033 844
= 902 1923
imp 6410 89
all 6411
imp 6412 89
+ 1928 435
= 17 6414
imp 6415 89
all 6416
imp 6417 89
imp 6418 89
imp 6413 6419
imp 6420 89
imp 6421 89
imp 1920 6422
imp 6423 89
imp 6424 89
imp 247 6425
imp 6426 89
imp 6427 89
all 6428
imp 6429 89
imp 6430 89
all 6431
imp 6432 89
imp 6433 1735
imp 6434 89
imp 6435 89
imp 6409 6436
imp 6437 89
imp 6438 89
all 6439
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
imp 6408 6450
imp 6451 89
imp 6404 6452
imp 6453 89
imp 6454 89
all 6455
imp 6456 89
all 6457
imp 2041 6458
all 6459
imp 311 191
= 25 0
imp 6462 89
all 6463
imp 6464 89
= 1033 0
= 902 234
imp 6467 89
all 6468
imp 6469 89
+ 239 435
= 17 6471
imp 6472 89
all 6473
imp 6474 89
imp 6475 89
imp 6470 6476
imp 6477 89
imp 6478 89
imp 289 6479
imp 6480 89
imp 6481 89
imp 247 6482
imp 6483 89
imp 6484 89
all 6485
imp 6486 89
imp 6487 89
all 6488
imp 6489 89
imp 6490 1735
imp 6491 89
imp 6492 89
imp 6466 6493
imp 6494 89
imp 6495 89
all 6496
imp 6497 89
imp 6498 89
all 6499
imp 6500 89
imp 6501 89
all 6502
imp 6503 89
imp 6504 89
all 6505
imp 6506 89
imp 6465 6507
imp 6508 89
imp 6461 6509
imp 6510 89
imp 6511 89
all 6512
imp 6513 89
all 6514
ind 2041
imp 315 890
imp 216 89
all 6518
imp 6519 89
= 892 0
imp 6490 1008
imp 6522 89
imp 6523 89
imp 6521 6524
imp 6525 89
imp 6526 89
all 6527
imp 6528 89
imp 6529 89
all 6530
imp 6531 89
imp 6532 89
all 6533
imp 6534 89
imp 6535 89
all 6536
imp 6537 89
imp 6520 6538
imp 6539 89
imp 6517 6540
imp 6541 89
spec 6512 0 2585
imp 315 6542
spec 1031 0 2585
spec 6544 1 6545
= 0 1
imp 6547 89
imp 6548 315
imp 97 6549
spec 210 0 2585
spec 6550 1 6551
spec 97 1 2585
mp 97 6552 6553
refl 0
law 6555
subst 191 0 1 2585 6556
mp 191 2585 6557
intro 6558
mp 6548 6554 6559
mp 315 6546 6560
mp 6542 6543 6561
intro 6562
mp 6514 2585 6563
intro 6564
imp 315 1231
imp 6490 1880
imp 6567 89
imp 6568 89
imp 6521 6569
imp 6570 89
imp 6571 89
all 6572
imp 6573 89
imp 6574 89
all 6575
imp 6576 89
imp 6577 89
all 6578
imp 6579 89
imp 6580 89
all 6581
imp 6582 89
imp 6520 6583
imp 6584 89
imp 6566 6585
imp 6586 89
spec 6512 51 2585
= 1 5
refl 1
law 6590
subst 6589 1 0 2585 6591
spec 1312 0 2585
subst 6587 0 1 6592 6593
mp 6587 6588 6594
intro 6595
mp 6514 2585 6596
intro 6597
mp 192 6565 6598
intro 6599
dne 6600
gen 6601
mp 6515 6516 6602
spec 198 1 2585
mp 192 6604 2585
= 1973 112
imp 6606 89
all 6607
imp 6608 89
imp 6609 191
= 113 632
imp 6611 89
all 6612
imp 6613 89
= 1771 938
imp 2007 1848
imp 6616 89
imp 6617 89
imp 6615 6618
imp 6619 89
imp 6620 89
all 6621
imp 6622 89
imp 6623 89
all 6624
imp 6625 89
imp 6626 89
all 6627
imp 6628 89
imp 6629 89
all 6630
imp 6631 89
imp 6614 6632
imp 6633 89
imp 6610 6634
imp 6635 89
imp 6636 89
all 6637
imp 6638 89
= 633 17
imp 6640 89
all 6641
imp 6642 89
imp 6643 191
= 25 127
imp 6645 89
all 6646
imp 6647 89
= 1033 590
imp 1796 1735
imp 6650 89
imp 6651 89
imp 6649 6652
imp 6653 89
imp 6654 89
all 6655
imp 6656 89
imp 6657 89
all 6658
imp 6659 89
imp 6660 89
all 6661
imp 6662 89
imp 6663 89
all 6664
imp 6665 89
imp 6648 6666
imp 6667 89
imp 6644 6668
imp 6669 89
imp 6670 89
all 6671
= 902 17
imp 6673 89
all 6674
imp 6675 89
imp 6676 191
= 25 435
imp 6678 89
all 6679
imp 6680 89
= 1033 761
imp 1503 1735
imp 6683 89
imp 6684 89
imp 6682 6685
imp 6686 89
imp 6687 89
all 6688
imp 6689 89
imp 6690 89
all 6691
imp 6692 89
imp 6693 89
all 6694
imp 6695 89
imp 6696 89
all 6697
imp 6698 89
imp 6681 6699
imp 6700 89
imp 6677 6701
imp 6702 89
imp 6703 89
all 6704
imp 6705 89
spec 6706 1 2585
imp 2568 89
all 6708
imp 6709 89
= 902 369
imp 6711 89
all 6712
imp 6713 89
imp 6714 191
= 736 435
imp 6716 89
all 6717
imp 6718 89
= 1912 761
imp 1503 1951
imp 6721 89
imp 6722 89
imp 6720 6723
imp 6724 89
imp 6725 89
all 6726
imp 6727 89
imp 6728 89
all 6729
imp 6730 89
imp 6731 89
all 6732
imp 6733 89
imp 6734 89
all 6735
imp 6736 89
imp 6719 6737
imp 6738 89
imp 6715 6739
imp 6740 89
imp 6741 89
all 6742
= 2043 17
imp 6744 89
all 6745
imp 6746 89
imp 6747 191
= 25 583
imp 6749 89
all 6750
imp 6751 89
= 1033 794
imp 3876 1735
imp 6754 89
imp 6755 89
imp 6753 6756
imp 6757 89
imp 6758 89
all 6759
imp 6760 89
imp 6761 89
all 6762
imp 6763 89
imp 6764 89
all 6765
imp 6766 89
imp 6767 89
all 6768
imp 6769 89
imp 6752 6770
imp 6771 89
imp 6748 6772
imp 6773 89
imp 6774 89
all 6775
imp 6776 89
spec 6777 6 2585
imp 2359 89
all 6779
imp 6780 89
imp 2538 216
imp 1538 1692
imp 6783 89
imp 6784 89
imp 1685 6785
imp 6786 89
imp 6787 89
imp 2544 6788
imp 6789 89
imp 6790 89
all 6791
imp 6792 89
imp 6793 89
all 6794
imp 6795 89
imp 6796 89
all 6797
imp 6798 89
imp 6799 89
all 6800
imp 6801 89
imp 2543 6802
imp 6803 89
imp 6782 6804
imp 6805 89
spec 6779 8 2585
= 2263 5
imp 6808 89
all 6809
imp 6810 89
= 18 0
imp 6811 6812
= 8 844
imp 6814 89
all 6815
imp 6816 89
= 892 1043
* 59 5602
= 6819 17
imp 6820 89
imp 999 6821
imp 6822 89
imp 6823 89
imp 965 6824
imp 6825 89
imp 6826 89
imp 2311 6827
imp 6828 89
imp 6829 89
imp 6818 6830
imp 6831 89
imp 6832 89
all 6833
imp 6834 89
imp 6835 89
all 6836
imp 6837 89
imp 6838 89
all 6839
imp 6840 89
imp 6841 89
all 6842
imp 6843 89
imp 6817 6844
imp 6845 89
imp 6813 6846
imp 6847 89
= 1 127
refl 112
law 6850
subst 6849 112 168 2585 6851
= 902 112
imp 6853 89
all 6854
imp 6855 89
imp 6856 1461
= 113 435
imp 6858 89
all 6859
imp 6860 89
= 1771 761
imp 1503 1823
imp 6863 89
imp 6864 89
imp 6862 6865
imp 6866 89
imp 6867 89
all 6868
imp 6869 89
imp 6870 89
all 6871
imp 6872 89
imp 6873 89
all 6874
imp 6875 89
imp 6876 89
all 6877
imp 6878 89
imp 6861 6879
imp 6880 89
imp 6857 6881
imp 6882 89
= 2043 127
imp 6884 89
all 6885
imp 6886 89
imp 6887 2103
= 128 583
imp 6889 89
all 6890
imp 6891 89
= 1467 794
imp 1538 2718
imp 6894 89
imp 6895 89
imp 3876 6896
imp 6897 89
imp 6898 89
imp 6893 6899
imp 6900 89
imp 6901 89
all 6902
imp 6903 89
imp 6904 89
all 6905
imp 6906 89
imp 6907 89
all 6908
imp 6909 89
imp 6910 89
all 6911
imp 6912 89
imp 6892 6913
imp 6914 89
imp 6888 6915
imp 6916 89
= 2043 632
imp 6918 89
all 6919
imp 6920 89
imp 6921 191
= 633 583
imp 6923 89
all 6924
imp 6925 89
= 1578 794
imp 3876 1621
imp 6928 89
imp 6929 89
imp 6927 6930
imp 6931 89
imp 6932 89
all 6933
imp 6934 89
imp 6935 89
all 6936
imp 6937 89
imp 6938 89
all 6939
imp 6940 89
imp 6941 89
all 6942
imp 6943 89
imp 6926 6944
imp 6945 89
imp 6922 6946
imp 6947 89
= 2263 632
imp 6949 89
all 6950
imp 6951 89
imp 6952 6462
= 633 844
imp 6954 89
all 6955
imp 6956 89
= 1578 1043
+ 583 127
* 59 6959
= 6960 17
imp 6961 89
imp 999 6962
imp 6963 89
imp 6964 89
imp 1614 6965
imp 6966 89
imp 6967 89
imp 2311 6968
imp 6969 89
imp 6970 89
imp 6958 6971
imp 6972 89
imp 6973 89
all 6974
imp 6975 89
imp 6976 89
all 6977
imp 6978 89
imp 6979 89
all 6980
imp 6981 89
imp 6982 89
all 6983
imp 6984 89
imp 6957 6985
imp 6986 89
imp 6953 6987
imp 6988 89
imp 6948 6989
imp 6917 6990
= 1097 435
imp 6992 89
all 6993
imp 6994 89
imp 6995 1461
= 2269 590
imp 6997 89
all 6998
imp 6999 89
= 2274 894
imp 2335 1544
imp 7002 89
imp 7003 89
imp 1147 7004
imp 7005 89
imp 7006 89
imp 7001 7007
imp 7008 89
imp 7009 89
all 7010
imp 7011 89
imp 7012 89
all 7013
imp 7014 89
imp 7015 89
all 7016
imp 7017 89
imp 7018 89
all 7019
imp 7020 89
imp 7000 7021
imp 7022 89
imp 6996 7023
imp 7024 89
= 1097 634
imp 7026 89
all 7027
imp 7028 89
imp 7029 191
= 902 590
imp 7031 89
all 7032
imp 7033 89
+ 903 112
= 7035 894
imp 5893 1618
imp 7037 89
imp 7038 89
imp 1147 7039
imp 7040 89
imp 7041 89
imp 7036 7042
imp 7043 89
imp 7044 89
all 7045
imp 7046 89
imp 7047 89
all 7048
imp 7049 89
imp 7050 89
all 7051
imp 7052 89
imp 7053 89
all 7054
imp 7055 89
imp 7034 7056
imp 7057 89
imp 7030 7058
imp 7059 89
= 2122 634
imp 7061 89
all 7062
imp 7063 89
imp 7064 216
= 902 938
imp 7066 89
all 7067
imp 7068 89
= 7035 1511
imp 5893 1692
imp 7071 89
imp 7072 89
imp 2168 7073
imp 7074 89
imp 7075 89
imp 7070 7076
imp 7077 89
imp 7078 89
all 7079
imp 7080 89
imp 7081 89
all 7082
imp 7083 89
imp 7084 89
all 7085
imp 7086 89
imp 7087 89
all 7088
imp 7089 89
imp 7069 7090
imp 7091 89
imp 7065 7092
imp 7093 89
imp 7060 7094
imp 7025 7095
all 7096
= 5384 112
imp 7098 89
all 7099
imp 7100 89
imp 7101 1461
= 113 761
imp 7103 89
all 7104
imp 7105 89
= 1771 1035
imp 5687 1823
imp 7108 89
imp 7109 89
imp 7107 7110
imp 7111 89
imp 7112 89
all 7113
imp 7114 89
imp 7115 89
all 7116
imp 7117 89
imp 7118 89
all 7119
imp 7120 89
imp 7121 89
all 7122
imp 7123 89
imp 7106 7124
imp 7125 89
imp 7102 7126
imp 7127 89
= 5384 369
imp 7129 89
all 7130
imp 7131 89
imp 7132 191
= 736 761
imp 7134 89
all 7135
imp 7136 89
= 1912 1035
imp 5687 1951
imp 7139 89
imp 7140 89
imp 7138 7141
imp 7142 89
imp 7143 89
all 7144
imp 7145 89
imp 7146 89
all 7147
imp 7148 89
imp 7149 89
all 7150
imp 7151 89
imp 7152 89
all 7153
imp 7154 89
imp 7137 7155
imp 7156 89
imp 7133 7157
imp 7158 89
= 4339 369
imp 7160 89
all 7161
imp 7162 89
imp 7163 216
= 736 903
imp 7165 89
all 7166
imp 7167 89
= 1912 1476
imp 2872 2010
imp 7170 89
imp 7171 89
imp 7169 7172
imp 7173 89
imp 7174 89
all 7175
imp 7176 89
imp 7177 89
all 7178
imp 7179 89
imp 7180 89
all 7181
imp 7182 89
imp 7183 89
all 7184
imp 7185 89
imp 7168 7186
imp 7187 89
imp 7164 7188
imp 7189 89
imp 7159 7190
imp 7128 7191
all 7192
all 7193
spec 2036 127 2585
spec 7194 17 7195
spec 7097 5 7196
spec 6991 1 7197
mp 6883 7198 2585
mp 6741 7199 2585
subst 6848 168 112 6852 7200
mp 6806 6807 7201
intro 7202
mp 6781 2585 7203
intro 7204
gen 7205
mp 6743 6778 7206
intro 7207
dne 7208
mp 6710 2585 7209
intro 7210
gen 7211
mp 6672 6707 7212
intro 7213
dne 7214
mp 6639 2585 7215
intro 7216
gen 7217
mp 196 6605 7218
intro 7219
dne 7220
mp 6457 2585 7221
intro 7222
+ 270 1
= 7224 5
imp 7225 89
all 7226
imp 7227 89
imp 7228 1231
= 8 168
imp 7230 89
all 7231
imp 7232 89
= 892 634
imp 2102 1880
imp 7235 89
imp 7236 89
imp 7234 7237
imp 7238 89
imp 7239 89
all 7240
imp 7241 89
imp 7242 89
all 7243
imp 7244 89
imp 7245 89
all 7246
imp 7247 89
imp 7248 89
all 7249
imp 7250 89
imp 7233 7251
imp 7252 89
imp 7229 7253
imp 7254 89
spec 6455 51 2585
= 6399 5
imp 7257 89
all 7258
imp 7259 89
imp 7260 1231
= 8 369
imp 7262 89
all 7263
imp 7264 89
= 892 844
imp 6433 1880
imp 7267 89
imp 7268 89
imp 7266 7269
imp 7270 89
imp 7271 89
all 7272
imp 7273 89
imp 7274 89
all 7275
imp 7276 89
imp 7277 89
all 7278
imp 7279 89
imp 7280 89
all 7281
imp 7282 89
imp 7265 7283
imp 7284 89
imp 7261 7285
imp 7286 89
spec 1312 6 2585
subst 7287 0 1 6592 7288
mp 7255 7256 7289
intro 7290
mp 6457 2585 7291
intro 7292
mp 192 7223 7293
intro 7294
dne 7295
gen 7296
intro 7297
gen 7298
mp 6460 6603 7299
mp 2042 6397 7300
intro 7301
imp 1765 89
= 112 17
imp 7304 89
= 17 112
imp 7306 89
= 112 1
imp 7308 89
= 633 5
imp 7310 89
all 7311
imp 7312 89
imp 7309 7313
imp 706 7314
spec 210 17 2585
spec 7315 112 7316
= 902 5
imp 7318 89
all 7319
imp 7320 89
imp 7321 89
= 8 435
imp 7323 89
all 7324
imp 7325 89
imp 7322 7326
spec 1316 112 2585
spec 7327 17 7328
mp 7303 7329 2585
mp 1770 7317 7330
= 1 112
refl 17
law 7333
subst 7332 17 112 2585 7334
mp 7304 2585 7335
intro 7336
mp 7307 7331 7337
imp 1648 6812
imp 1614 6824
imp 7340 89
imp 7341 89
imp 1685 7342
imp 7343 89
imp 7344 89
imp 1650 7345
imp 7346 89
imp 7347 89
all 7348
imp 7349 89
imp 7350 89
all 7351
imp 7352 89
imp 7353 89
all 7354
imp 7355 89
imp 7356 89
all 7357
imp 7358 89
imp 638 7359
imp 7360 89
imp 7339 7361
imp 7362 89
imp 1572 1461
imp 1614 1544
imp 7365 89
imp 7366 89
imp 1503 7367
imp 7368 89
imp 7369 89
imp 1579 7370
imp 7371 89
imp 7372 89
all 7373
imp 7374 89
imp 7375 89
all 7376
imp 7377 89
imp 7378 89
all 7379
imp 7380 89
imp 7381 89
all 7382
imp 7383 89
imp 1577 7384
imp 7385 89
imp 7364 7386
imp 7387 89
imp 1460 2103
imp 1503 6896
imp 7390 89
imp 7391 89
imp 1468 7392
imp 7393 89
imp 7394 89
all 7395
imp 7396 89
imp 7397 89
all 7398
imp 7399 89
imp 7400 89
all 7401
imp 7402 89
imp 7403 89
all 7404
imp 7405 89
imp 1466 7406
imp 7407 89
imp 7389 7408
imp 7409 89
+ 632 5
= 7411 435
imp 3846 5517
imp 2335 5524
imp 7414 89
imp 7415 89
imp 3876 7416
imp 7417 89
imp 7418 89
imp 3852 7419
imp 7420 89
imp 7421 89
all 7422
imp 7423 89
imp 7424 89
all 7425
imp 7426 89
imp 7427 89
all 7428
imp 7429 89
imp 7430 89
all 7431
imp 7432 89
imp 3851 7433
imp 7434 89
imp 7413 7435
imp 7436 89
= 2043 634
imp 7438 89
all 7439
imp 7440 89
imp 7441 191
= 7035 794
imp 3876 7039
imp 7444 89
imp 7445 89
imp 7443 7446
imp 7447 89
imp 7448 89
all 7449
imp 7450 89
imp 7451 89
all 7452
imp 7453 89
imp 7454 89
all 7455
imp 7456 89
imp 7457 89
all 7458
imp 7459 89
imp 2227 7460
imp 7461 89
imp 7442 7462
imp 7463 89
= 2263 634
imp 7465 89
all 7466
imp 7467 89
= 113 0
imp 7468 7469
= 902 844
imp 7471 89
all 7472
imp 7473 89
= 7035 1043
+ 590 127
* 59 7476
= 7477 17
imp 7478 89
imp 999 7479
imp 7480 89
imp 7481 89
imp 5893 7482
imp 7483 89
imp 7484 89
imp 2311 7485
imp 7486 89
imp 7487 89
imp 7475 7488
imp 7489 89
imp 7490 89
all 7491
imp 7492 89
imp 7493 89
all 7494
imp 7495 89
imp 7496 89
all 7497
imp 7498 89
imp 7499 89
all 7500
imp 7501 89
imp 7474 7502
imp 7503 89
imp 7470 7504
imp 7505 89
imp 7464 7506
imp 7437 7507
imp 7412 7508
+ 634 17
= 7510 583
imp 1101 1461
imp 1184 1544
imp 7513 89
imp 7514 89
imp 1147 7515
imp 7516 89
imp 7517 89
imp 1110 7518
imp 7519 89
imp 7520 89
all 7521
imp 7522 89
imp 7523 89
all 7524
imp 7525 89
imp 7526 89
all 7527
imp 7528 89
imp 7529 89
all 7530
imp 7531 89
imp 1108 7532
imp 7533 89
imp 7512 7534
imp 7535 89
= 1097 844
imp 7537 89
all 7538
imp 7539 89
imp 7540 191
= 2043 590
imp 7542 89
all 7543
imp 7544 89
+ 1043 112
= 7546 894
imp 5954 1618
imp 7548 89
imp 7549 89
imp 1147 7550
imp 7551 89
imp 7552 89
imp 7547 7553
imp 7554 89
imp 7555 89
all 7556
imp 7557 89
imp 7558 89
all 7559
imp 7560 89
imp 7561 89
all 7562
imp 7563 89
imp 7564 89
all 7565
imp 7566 89
imp 7545 7567
imp 7568 89
imp 7541 7569
imp 7570 89
= 2122 844
imp 7572 89
all 7573
imp 7574 89
imp 7575 216
= 2043 938
imp 7577 89
all 7578
imp 7579 89
= 7546 1511
imp 5954 1692
imp 7582 89
imp 7583 89
imp 2168 7584
imp 7585 89
imp 7586 89
imp 7581 7587
imp 7588 89
imp 7589 89
all 7590
imp 7591 89
imp 7592 89
all 7593
imp 7594 89
imp 7595 89
all 7596
imp 7597 89
imp 7598 89
all 7599
imp 7600 89
imp 7580 7601
imp 7602 89
imp 7576 7603
imp 7604 89
imp 7571 7605
imp 7536 7606
imp 7511 7607
all 7608
+ 844 17
= 7610 590
imp 5655 1461
imp 5687 5748
imp 7613 89
imp 7614 89
imp 5663 7615
imp 7616 89
imp 7617 89
all 7618
imp 7619 89
imp 7620 89
all 7621
imp 7622 89
imp 7623 89
all 7624
imp 7625 89
imp 7626 89
all 7627
imp 7628 89
imp 5661 7629
imp 7630 89
imp 7612 7631
imp 7632 89
= 5384 938
imp 7634 89
all 7635
imp 7636 89
imp 7637 191
+ 1511 112
= 7639 1035
imp 6037 1618
imp 7641 89
imp 7642 89
imp 5687 7643
imp 7644 89
imp 7645 89
imp 7640 7646
imp 7647 89
imp 7648 89
all 7649
imp 7650 89
imp 7651 89
all 7652
imp 7653 89
imp 7654 89
all 7655
imp 7656 89
imp 7657 89
all 7658
imp 7659 89
imp 5803 7660
imp 7661 89
imp 7638 7662
imp 7663 89
= 4339 938
imp 7665 89
all 7666
imp 7667 89
imp 7668 216
= 1097 903
imp 7670 89
all 7671
imp 7672 89
= 7639 1476
imp 6037 1692
imp 7675 89
imp 7676 89
imp 2872 7677
imp 7678 89
imp 7679 89
imp 7674 7680
imp 7681 89
imp 7682 89
all 7683
imp 7684 89
imp 7685 89
all 7686
imp 7687 89
imp 7688 89
all 7689
imp 7690 89
imp 7691 89
all 7692
imp 7693 89
imp 7673 7694
imp 7695 89
imp 7669 7696
imp 7697 89
imp 7664 7698
imp 7633 7699
imp 7611 7700
all 7701
all 7702
= 1455 761
= 2642 127
imp 7705 89
all 7706
imp 7707 89
imp 7708 1461
= 128 794
imp 7710 89
all 7711
imp 7712 89
= 1467 1156
imp 2678 1547
imp 7715 89
imp 7716 89
imp 7714 7717
imp 7718 89
imp 7719 89
all 7720
imp 7721 89
imp 7722 89
all 7723
imp 7724 89
imp 7725 89
all 7726
imp 7727 89
imp 7728 89
all 7729
imp 7730 89
imp 7713 7731
imp 7732 89
imp 7709 7733
imp 7734 89
= 2642 632
imp 7736 89
all 7737
imp 7738 89
imp 7739 191
= 633 794
imp 7741 89
all 7742
imp 7743 89
= 1578 1156
imp 2678 1621
imp 7746 89
imp 7747 89
imp 7745 7748
imp 7749 89
imp 7750 89
all 7751
imp 7752 89
imp 7753 89
all 7754
imp 7755 89
imp 7756 89
all 7757
imp 7758 89
imp 7759 89
all 7760
imp 7761 89
imp 7744 7762
imp 7763 89
imp 7740 7764
imp 7765 89
= 2743 632
imp 7767 89
all 7768
imp 7769 89
imp 7770 216
= 633 1043
imp 7772 89
all 7773
imp 7774 89
= 1578 1157
imp 2789 1695
imp 7777 89
imp 7778 89
imp 7776 7779
imp 7780 89
imp 7781 89
all 7782
imp 7783 89
imp 7784 89
all 7785
imp 7786 89
imp 7787 89
all 7788
imp 7789 89
imp 7790 89
all 7791
imp 7792 89
imp 7775 7793
imp 7794 89
imp 7771 7795
imp 7796 89
imp 7766 7797
imp 7735 7798
imp 7704 7799
all 7800
all 7801
all 7802
spec 1723 127 2585
spec 7803 112 7804
spec 7703 1 7805
spec 7609 17 7806
spec 7509 5 7807
mp 1908 7808 2585
mp 7410 7809 2585
mp 7388 7810 2585
mp 7363 2585 7811
intro 7812
gen 7813
mp 1910 7338 7814
intro 7815
dne 7816
mp 2031 2585 7817
intro 7818
imp 1648 191
imp 1685 1621
imp 7821 89
imp 7822 89
imp 1650 7823
imp 7824 89
imp 7825 89
all 7826
imp 7827 89
imp 7828 89
all 7829
imp 7830 89
imp 7831 89
all 7832
imp 7833 89
imp 7834 89
all 7835
imp 7836 89
imp 638 7837
imp 7838 89
imp 7820 7839
imp 7840 89
= 1 18
= 13 51
= 1 17
= 736 112
imp 7845 89
all 7846
imp 7847 89
imp 7848 1231
= 113 112
imp 7850 89
all 7851
imp 7852 89
= 1771 583
imp 1820 1288
imp 7855 89
imp 7856 89
imp 1070 7857
imp 7858 89
imp 7859 89
imp 7854 7860
imp 7861 89
imp 7862 89
all 7863
imp 7864 89
imp 7865 89
all 7866
imp 7867 89
imp 7868 89
all 7869
imp 7870 89
imp 7871 89
all 7872
imp 7873 89
imp 7853 7874
imp 7875 89
imp 7849 7876
imp 7877 89
imp 7848 1461
imp 1070 1823
imp 7880 89
imp 7881 89
imp 7854 7882
imp 7883 89
imp 7884 89
all 7885
imp 7886 89
imp 7887 89
all 7888
imp 7889 89
imp 7890 89
all 7891
imp 7892 89
imp 7893 89
all 7894
imp 7895 89
imp 7853 7896
imp 7897 89
imp 7879 7898
imp 7899 89
= 633 127
imp 7901 89
all 7902
imp 7903 89
imp 7904 2103
= 128 127
imp 7906 89
all 7907
imp 7908 89
= 1467 590
imp 1796 6896
imp 7911 89
imp 7912 89
imp 7910 7913
imp 7914 89
imp 7915 89
all 7916
imp 7917 89
imp 7918 89
all 7919
imp 7920 89
imp 7921 89
all 7922
imp 7923 89
imp 7924 89
all 7925
imp 7926 89
imp 7909 7927
imp 7928 89
imp 7905 7929
imp 7930 89
imp 7904 191
imp 1796 2547
imp 7933 89
imp 7934 89
imp 7910 7935
imp 7936 89
imp 7937 89
all 7938
imp 7939 89
imp 7940 89
all 7941
imp 7942 89
imp 7943 89
all 7944
imp 7945 89
imp 7946 89
all 7947
imp 7948 89
imp 7909 7949
imp 7950 89
imp 7932 7951
imp 7952 89
= 17 1
imp 7953 7954
imp 7931 7955
= 902 435
imp 7957 89
all 7958
imp 7959 89
imp 7960 1461
= 2269 435
imp 7962 89
all 7963
imp 7964 89
= 2274 761
imp 1503 7004
imp 7967 89
imp 7968 89
imp 7966 7969
imp 7970 89
imp 7971 89
all 7972
imp 7973 89
imp 7974 89
all 7975
imp 7976 89
imp 7977 89
all 7978
imp 7979 89
imp 7980 89
all 7981
imp 7982 89
imp 7965 7983
imp 7984 89
imp 7961 7985
imp 7986 89
imp 7960 191
imp 1503 2338
imp 7989 89
imp 7990 89
imp 7966 7991
imp 7992 89
imp 7993 89
all 7994
imp 7995 89
imp 7996 89
all 7997
imp 7998 89
imp 7999 89
all 8000
imp 8001 89
imp 8002 89
all 8003
imp 8004 89
imp 7965 8005
imp 8006 89
imp 7988 8007
imp 8008 89
imp 8009 104
imp 7987 8010
all 8011
= 2043 112
imp 8013 89
all 8014
imp 8015 89
imp 8016 1461
= 113 583
imp 8018 89
all 8019
imp 8020 89
= 1771 794
imp 3876 1823
imp 8023 89
imp 8024 89
imp 8022 8025
imp 8026 89
imp 8027 89
all 8028
imp 8029 89
imp 8030 89
all 8031
imp 8032 89
imp 8033 89
all 8034
imp 8035 89
imp 8036 89
all 8037
imp 8038 89
imp 8021 8039
imp 8040 89
imp 8017 8041
imp 8042 89
imp 8016 191
imp 3876 1848
imp 8045 89
imp 8046 89
imp 8022 8047
imp 8048 89
imp 8049 89
all 8050
imp 8051 89
imp 8052 89
all 8053
imp 8054 89
imp 8055 89
all 8056
imp 8057 89
imp 8058 89
all 8059
imp 8060 89
imp 8021 8061
imp 8062 89
imp 8044 8063
imp 8064 89
imp 8065 104
imp 8043 8066
all 8067
all 8068
spec 1874 17 2585
spec 8069 17 8070
spec 8012 5 8071
spec 7956 51 8072
imp 2108 2103
= 1467 127
imp 1258 6896
imp 8076 89
imp 8077 89
imp 8075 8078
imp 8079 89
imp 8080 89
all 8081
imp 8082 89
imp 8083 89
all 8084
imp 8085 89
imp 8086 89
all 8087
imp 8088 89
imp 8089 89
all 8090
imp 8091 89
imp 706 8092
imp 8093 89
imp 8074 8094
imp 8095 89
subst 8096 112 17 2585 2585
mp 7900 8073 8097
spec 1901 17 2585
mp 7878 8098 8099
refl 5
law 8101
subst 7844 5 51 8100 8102
= 302 51
imp 1642 191
imp 1572 8105
imp 6774 191
imp 6747 8107
all 8108
spec 1760 112 2585
spec 8109 168 8110
spec 8106 1 8111
= 7 632
imp 8113 89
all 8114
imp 8115 89
subst 6849 112 17 2585 6851
spec 92 168 2585
subst 8116 17 112 8117 8118
mp 1906 8112 8119
mp 1972 8120 2585
subst 6589 1 0 8121 6591
add0 51
law 8123
subst 8104 0 1 8122 8124
subst 7843 51 5 8103 8125
refl 8
law 8127
subst 7842 8 51 8126 8128
imp 8116 1231
= 1578 127
imp 1614 1288
imp 8132 89
imp 8133 89
imp 1258 8134
imp 8135 89
imp 8136 89
imp 8131 8137
imp 8138 89
imp 8139 89
all 8140
imp 8141 89
imp 8142 89
all 8143
imp 8144 89
imp 8145 89
all 8146
imp 8147 89
imp 8148 89
all 8149
imp 8150 89
imp 7313 8151
imp 8152 89
imp 8130 8153
imp 8154 89
= 369 193
refl 168
law 8157
subst 8156 17 112 8117 8158
spec 1901 168 2585
subst 8155 168 369 8159 8160
subst 7841 51 8 8129 8161
mp 2031 2585 8162
intro 8163
mp 7305 7819 8164
intro 8165
dne 8166
mp 2031 2585 8167
intro 8168
= 13 0
imp 1460 191
imp 1503 2547
imp 8172 89
imp 8173 89
imp 1468 8174
imp 8175 89
imp 8176 89
all 8177
imp 8178 89
imp 8179 89
all 8180
imp 8181 89
imp 8182 89
all 8183
imp 8184 89
imp 8185 89
all 8186
imp 8187 89
imp 1466 8188
imp 8189 89
imp 8171 8190
imp 8191 89
imp 8192 191
imp 1460 8193
spec 8109 17 8110
spec 8194 5 8195
mp 1765 8196 2585
mp 1844 8197 2585
subst 7844 5 0 8198 8102
= 2 0
= 113 369
imp 8201 89
all 8202
imp 8203 89
imp 706 7321
imp 1460 8205
= 2043 5
imp 8207 89
all 8208
imp 8209 89
imp 108 8210
imp 6747 8211
all 8212
spec 125 369 2585
spec 8213 17 8214
spec 8206 168 8215
mp 1765 8216 2585
spec 102 17 2585
mp 8204 8217 8218
mp 1906 8112 8219
mp 1972 8220 2585
subst 6589 1 0 8221 6591
add0 0
law 8223
subst 8200 0 1 8222 8224
subst 8170 0 5 8199 8225
subst 7842 8 0 8226 8128
= 1644 5
imp 8228 89
all 8229
imp 8230 89
imp 8231 890
= 8 634
imp 8233 89
all 8234
imp 8235 89
= 892 903
imp 1685 1008
imp 8238 89
imp 8239 89
imp 8237 8240
imp 8241 89
imp 8242 89
all 8243
imp 8244 89
imp 8245 89
all 8246
imp 8247 89
imp 8248 89
all 8249
imp 8250 89
imp 8251 89
all 8252
imp 8253 89
imp 8236 8254
imp 8255 89
imp 8232 8256
imp 8257 89
imp 8231 8258
spec 1031 369 2585
spec 8259 168 8260
= 1644 6
imp 8262 89
all 8263
imp 8264 89
imp 7321 8265
spec 175 369 2585
spec 8266 17 8267
mp 1765 8268 2585
mp 1977 8261 8269
subst 7841 0 8 8227 8270
mp 2031 2585 8271
intro 8272
mp 7303 8169 8273
intro 8274
dne 8275
intro 8276
intro 8277
gen 8278
gen 8279
gen 8280
gen 8281
mp 2037 7302 8282
intro 8283
spec 888 1 2585
= 169 17
imp 8286 89
all 8287
imp 8288 89
imp 8289 1231
= 25 17
imp 8291 89
all 8292
imp 8293 89
= 1033 435
imp 1094 1288
imp 8296 89
imp 8297 89
imp 930 8298
imp 8299 89
imp 8300 89
imp 8295 8301
imp 8302 89
imp 8303 89
all 8304
imp 8305 89
imp 8306 89
all 8307
imp 8308 89
imp 8309 89
all 8310
imp 8311 89
imp 8312 89
all 8313
imp 8314 89
imp 8294 8315
imp 8316 89
imp 8290 8317
imp 8318 89
* 52 51
= 8320 1
+ 5 0
= 8322 5
+ 17 0
= 8324 17
= 1283 5
imp 8326 7878
imp 1341 8327
imp 1437 8328
imp 1437 8329
imp 8325 8330
+ 112 0
= 8332 112
= 902 974
imp 8334 89
all 8335
imp 8336 89
+ 979 435
= 17 8338
imp 8339 89
all 8340
imp 8341 89
imp 8342 89
imp 8337 8343
imp 8344 89
imp 8345 89
imp 972 8346
imp 8347 89
imp 8348 89
imp 247 8349
imp 8350 89
imp 8351 89
all 8352
imp 8353 89
imp 8354 89
all 8355
imp 8356 89
= 633 974
imp 8358 89
all 8359
imp 8360 89
+ 979 127
= 17 8362
imp 8363 89
all 8364
imp 8365 89
imp 8366 89
imp 8361 8367
imp 8368 89
imp 8369 89
imp 972 8370
imp 8371 89
imp 8372 89
imp 247 8373
imp 8374 89
imp 8375 89
all 8376
imp 8377 89
imp 8378 89
all 8379
imp 8380 89
imp 7904 1231
imp 1538 1288
imp 8383 89
imp 8384 89
imp 1796 8385
imp 8386 89
imp 8387 89
imp 7910 8388
imp 8389 89
imp 8390 89
all 8391
imp 8392 89
imp 8393 89
all 8394
imp 8395 89
imp 8396 89
all 8397
imp 8398 89
imp 8399 89
all 8400
imp 8401 89
imp 7909 8402
imp 8403 89
imp 8382 8404
imp 8405 89
imp 1284 8406
imp 1341 8407
imp 8381 8408
imp 8357 8409
imp 8333 8410
all 8411
+ 127 0
= 8413 127
imp 7960 1231
imp 2335 1288
imp 8416 89
imp 8417 89
imp 1503 8418
imp 8419 89
imp 8420 89
imp 7966 8421
imp 8422 89
imp 8423 89
all 8424
imp 8425 89
imp 8426 89
all 8427
imp 8428 89
imp 8429 89
all 8430
imp 8431 89
imp 8432 89
all 8433
imp 8434 89
imp 7965 8435
imp 8436 89
imp 8415 8437
imp 8438 89
imp 1284 8439
imp 1341 8440
imp 965 8441
imp 1258 8442
imp 8414 8443
all 8444
all 8445
= 2043 583
imp 8447 89
all 8448
imp 8449 89
imp 8450 1231
= 1104 583
imp 8452 89
all 8453
imp 8454 89
= 1109 794
imp 1184 1288
imp 8457 89
imp 8458 89
imp 3876 8459
imp 8460 89
imp 8461 89
imp 8456 8462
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
imp 8455 8476
imp 8477 89
imp 8451 8478
imp 8479 89
imp 1284 8480
imp 999 8481
imp 1094 8482
imp 930 8483
imp 8295 8484
all 8485
all 8486
all 8487
= 1097 590
imp 8489 89
all 8490
imp 8491 89
imp 8492 1102
= 5657 590
imp 8494 89
all 8495
imp 8496 89
= 5662 894
imp 5711 1190
imp 8499 89
imp 8500 89
imp 1147 8501
imp 8502 89
imp 8503 89
imp 8498 8504
imp 8505 89
imp 8506 89
all 8507
imp 8508 89
imp 8509 89
all 8510
imp 8511 89
imp 8512 89
all 8513
imp 8514 89
imp 8515 89
all 8516
imp 8517 89
imp 8497 8518
imp 8519 89
imp 8493 8520
imp 8521 89
imp 1096 8522
imp 999 8523
imp 1820 8524
imp 1070 8525
imp 7854 8526
all 8527
all 8528
all 8529
all 8530
= 5384 583
imp 8532 89
all 8533
imp 8534 89
imp 8535 1102
= 1104 761
imp 8537 89
all 8538
imp 8539 89
= 1109 1035
imp 5687 1193
imp 8542 89
imp 8543 89
imp 8541 8544
imp 8545 89
imp 8546 89
all 8547
imp 8548 89
imp 8549 89
all 8550
imp 8551 89
imp 8552 89
all 8553
imp 8554 89
imp 8555 89
all 8556
imp 8557 89
imp 8540 8558
imp 8559 89
imp 8536 8560
imp 8561 89
imp 1096 8562
imp 999 8563
imp 1094 8564
imp 1796 8565
imp 6649 8566
all 8567
all 8568
all 8569
all 8570
all 8571
spec 1225 5 2585
spec 8572 5 8573
spec 8531 51 8574
spec 8488 0 8575
spec 8446 1 8576
spec 8412 1 8577
spec 8331 51 8578
add0 5
law 8580
mp 8323 8579 8581
mp 843 8582 2585
mp 843 8583 2585
mp 301 8584 2585
* 5 51
* 8586 51
= 8587 1
spec 53 1 2585
= 8587 52
refl 8320
law 8591
subst 8590 52 1 8589 8592
subst 8588 52 1 8589 8593
mp 8321 8585 8594
mp 8319 2585 8595
intro 8596
gen 8597
mp 887 8285 8598
intro 8599
dne 8600
gen 8601
mp 1902 8284 8602
intro 8603
= 736 905
imp 8605 89
all 8606
imp 8607 89
+ 910 112
= 17 8609
imp 8610 89
all 8611
imp 8612 89
imp 8613 89
imp 8608 8614
imp 8615 89
imp 8616 89
imp 901 8617
imp 8618 89
imp 8619 89
imp 247 8620
imp 8621 89
imp 8622 89
all 8623
imp 8624 89
imp 8625 89
all 8626
imp 8627 89
imp 8628 89
all 8629
spec 888 127 2585
= 127 112
= 435 127
= 69 193
imp 8634 89
all 8635
= 59 0
imp 8637 89
spec 198 59 2585
= 0 59
imp 315 6548
spec 189 0 2585
spec 8641 59 8642
= 302 148
imp 8644 89
all 8645
imp 8646 89
imp 315 8647
imp 564 8648
spec 322 5 2585
spec 8649 1 8650
= 736 1513
imp 8652 89
all 8653
imp 8654 89
+ 1518 112
= 17 8656
imp 8657 89
all 8658
imp 8659 89
imp 8660 89
imp 8655 8661
imp 8662 89
imp 8663 89
imp 1510 8664
imp 8665 89
imp 8666 89
imp 247 8667
imp 8668 89
imp 8669 89
all 8670
imp 8671 89
imp 8672 89
all 8673
imp 8674 89
imp 8675 315
spec 1726 583 2585
spec 8676 5 8677
mp 1820 8678 2585
mp 311 8651 8679
= 736 940
imp 8681 89
all 8682
imp 8683 89
+ 945 112
= 17 8685
imp 8686 89
all 8687
imp 8688 89
imp 8689 89
imp 8684 8690
imp 8691 89
imp 8692 89
imp 937 8693
imp 8694 89
imp 8695 89
imp 247 8696
imp 8697 89
imp 8698 89
all 8699
imp 8700 89
imp 8701 89
all 8702
imp 8703 89
imp 8704 315
spec 1726 112 2585
spec 8705 1 8706
mp 999 8707 2585
mp 315 8680 8708
mp 319 8643 8709
= 1 69
refl 59
law 8712
subst 8711 59 0 2585 8713
mp 8640 8710 8714
intro 8715
mp 8638 8639 8716
= 583 435
* 583 193
* 435 193
= 8719 8720
* 590 193
= 8722 8719
= 590 583
imp 8723 8724
* 761 193
= 8726 221
= 761 5
imp 8727 8728
all 8729
spec 229 583 2585
spec 8730 435 8731
spec 8725 1 8732
* 590 1
= 8734 5919
* 590 419
= 8736 1
* 69 583
* 435 69
* 419 590
= 8740 1
= 127 1
* 69 435
* 419 583
= 8744 1
* 17 435
* 5 8746
* 583 419
= 1 8748
= 8748 1
* 5 17
* 435 8751
* 17 112
* 583 8753
= 8754 1
* 5 5572
* 583 112
* 17 8757
= 8758 70
= 5919 5323
spec 66 435 2585
spec 8760 17 8761
refl 8756
law 8763
subst 8759 5572 8746 8762 8764
* 5 435
* 8766 17
* 17 583
* 8768 1
* 17 5919
= 8769 8770
* 148 1
* 112 59
= 8772 8773
all 8774
spec 86 5 2585
spec 8775 435 8776
spec 8771 17 8777
* 435 5
* 8779 17
* 583 17
* 8781 112
= 8782 3007
spec 8760 5 8761
refl 8780
law 8785
subst 8783 8779 8766 8784 8786
= 1 8782
* 8781 1
* 583 70
= 8789 8790
* 5324 1
* 590 59
= 8792 8793
all 8794
spec 86 435 2585
spec 8795 5 8796
spec 8791 17 8797
subst 8788 8780 8752 8798 8786
subst 8755 8780 8767 8787 8799
subst 8755 8767 8756 8778 8800
subst 8755 8756 8747 8765 8801
= 8748 5919
= 324 3007
spec 66 17 2585
spec 8804 5 8805
refl 8739
law 8807
subst 8803 69 8751 8806 8808
subst 8750 8752 8747 8802 8809
subst 8749 8739 8747 8810 8808
* 8751 435
* 8753 1
* 17 324
= 8813 8814
spec 8775 17 8776
spec 8815 435 8816
= 8744 5323
refl 8743
law 8819
subst 8818 69 8751 8806 8820
subst 8745 8812 8747 8817 8821
subst 8745 8747 8739 8811 8822
= 1 8744
= 2043 1478
imp 8825 89
all 8826
imp 8827 89
+ 1483 583
= 17 8829
imp 8830 89
all 8831
imp 8832 89
imp 8833 89
imp 8828 8834
imp 8835 89
imp 8836 89
imp 1475 8837
imp 8838 89
imp 8839 89
imp 247 8840
imp 8841 89
imp 8842 89
all 8843
imp 8844 89
imp 8845 89
all 8846
imp 8847 89
= 7476 761
= 435 0
imp 2646 8850
* 59 794
= 8852 17
imp 8853 89
imp 999 8854
imp 8855 89
imp 8856 89
imp 2712 8857
imp 8858 89
imp 8859 89
imp 2678 8860
imp 8861 89
imp 8862 89
imp 2654 8863
imp 8864 89
imp 8865 89
all 8866
imp 8867 89
imp 8868 89
all 8869
imp 8870 89
imp 8871 89
all 8872
imp 8873 89
imp 8874 89
all 8875
imp 8876 89
imp 2652 8877
imp 8878 89
imp 8851 8879
imp 8880 89
= 583 0
imp 3108 8882
* 59 894
= 8884 17
imp 8885 89
imp 999 8886
imp 8887 89
imp 8888 89
imp 2470 8889
imp 8890 89
imp 8891 89
imp 3148 8892
imp 8893 89
imp 8894 89
imp 3114 8895
imp 8896 89
imp 8897 89
all 8898
imp 8899 89
imp 8900 89
all 8901
imp 8902 89
imp 8903 89
all 8904
imp 8905 89
imp 8906 89
all 8907
imp 8908 89
imp 3113 8909
imp 8910 89
imp 8883 8911
imp 8912 89
* 324 583
= 8914 127
imp 8628 8915
imp 8848 8916
imp 3079 8917
imp 3055 8918
imp 8913 8919
= 590 0
imp 3486 8921
* 59 1035
= 8923 17
imp 8924 89
imp 999 8925
imp 8926 89
imp 8927 89
imp 3552 8928
imp 8929 89
imp 8930 89
imp 3528 8931
imp 8932 89
imp 8933 89
imp 3494 8934
imp 8935 89
imp 8936 89
all 8937
imp 8938 89
imp 8939 89
all 8940
imp 8941 89
imp 8942 89
all 8943
imp 8944 89
imp 8945 89
all 8946
imp 8947 89
imp 3492 8948
imp 8949 89
imp 8922 8950
imp 8951 89
+ 794 583
= 8953 894
= 5384 1122
imp 8955 89
all 8956
imp 8957 89
+ 1127 761
= 17 8959
imp 8960 89
all 8961
imp 8962 89
imp 8963 89
imp 8958 8964
imp 8965 89
imp 8966 89
imp 1118 8967
imp 8968 89
imp 8969 89
imp 247 8970
imp 8971 89
imp 8972 89
all 8973
imp 8974 89
imp 8975 89
all 8976
imp 8977 89
= 736 1045
imp 8979 89
all 8980
imp 8981 89
+ 1050 112
= 17 8983
imp 8984 89
all 8985
imp 8986 89
imp 8987 89
imp 8982 8988
imp 8989 89
imp 8990 89
imp 1042 8991
imp 8992 89
imp 8993 89
imp 247 8994
imp 8995 89
imp 8996 89
all 8997
imp 8998 89
imp 8999 89
all 9000
imp 9001 89
= 5519 435
imp 9002 9003
imp 1184 9004
imp 8978 9005
imp 8954 9006
imp 8952 9007
all 9008
= 761 0
imp 3990 9010
* 59 1156
= 9012 17
imp 9013 89
imp 999 9014
imp 9015 89
imp 9016 89
imp 4046 9017
imp 9018 89
imp 9019 89
imp 4022 9020
imp 9021 89
imp 9022 89
imp 3998 9023
imp 9024 89
imp 9025 89
all 9026
imp 9027 89
imp 9028 89
all 9029
imp 9030 89
imp 9031 89
all 9032
imp 9033 89
imp 9034 89
all 9035
imp 9036 89
imp 3996 9037
imp 9038 89
imp 9011 9039
imp 9040 89
+ 894 590
= 9042 1035
imp 8675 1186
imp 5711 9044
imp 5687 9045
imp 9043 9046
imp 9041 9047
all 9048
all 9049
= 794 0
imp 4430 9051
* 59 1119
= 9053 17
imp 9054 89
imp 999 9055
imp 9056 89
imp 9057 89
imp 2959 9058
imp 9059 89
imp 9060 89
imp 4460 9061
imp 9062 89
imp 9063 89
imp 4436 9064
imp 9065 89
imp 9066 89
all 9067
imp 9068 89
imp 9069 89
all 9070
imp 9071 89
imp 9072 89
all 9073
imp 9074 89
imp 9075 89
all 9076
imp 9077 89
imp 4435 9078
imp 9079 89
imp 9052 9080
imp 9081 89
imp 999 8853
imp 2712 9083
imp 2678 9084
imp 2654 9085
imp 9082 9086
all 9087
all 9088
all 9089
imp 4894 1102
imp 3306 1190
imp 9092 89
imp 9093 89
imp 4924 9094
imp 9095 89
imp 9096 89
imp 4900 9097
imp 9098 89
imp 9099 89
all 9100
imp 9101 89
imp 9102 89
all 9103
imp 9104 89
imp 9105 89
all 9106
imp 9107 89
imp 9108 89
all 9109
imp 9110 89
imp 4899 9111
imp 9112 89
imp 9091 9113
imp 9114 89
imp 2470 1443
imp 3148 9116
imp 3114 9117
imp 9115 9118
all 9119
all 9120
all 9121
all 9122
+ 2133 1
= 9124 583
imp 9125 89
all 9126
imp 9127 89
imp 9128 1102
= 1104 1111
imp 9130 89
all 9131
imp 9132 89
= 1109 2397
= 902 4223
imp 9135 89
all 9136
imp 9137 89
+ 4228 435
= 17 9139
imp 9140 89
all 9141
imp 9142 89
imp 9143 89
imp 9138 9144
imp 9145 89
imp 9146 89
imp 4221 9147
imp 9148 89
imp 9149 89
imp 247 9150
imp 9151 89
imp 9152 89
all 9153
imp 9154 89
imp 9155 89
all 9156
imp 9157 89
imp 9158 1193
imp 9159 89
imp 9160 89
imp 9134 9161
imp 9162 89
imp 9163 89
all 9164
imp 9165 89
imp 9166 89
all 9167
imp 9168 89
imp 9169 89
all 9170
imp 9171 89
imp 9172 89
all 9173
imp 9174 89
imp 9133 9175
imp 9176 89
imp 9129 9177
imp 9178 89
= 1033 1148
imp 3528 1444
imp 9180 9181
imp 9179 9182
all 9183
all 9184
all 9185
all 9186
all 9187
spec 1453 761 2585
spec 9188 590 9189
spec 9123 435 9190
spec 9090 127 9191
spec 9050 112 9192
spec 9009 17 9193
spec 8920 5 9194
mp 8881 9195 2585
mp 8849 9196 2585
mp 8848 9197 2585
mp 1796 9198 2585
mp 965 9199 2585
subst 8824 8743 112 9200 8820
subst 8742 8743 8739 8823 9201
imp 2646 8882
imp 2712 8889
imp 9204 89
imp 9205 89
imp 2678 9206
imp 9207 89
imp 9208 89
imp 2654 9209
imp 9210 89
imp 9211 89
all 9212
imp 9213 89
imp 9214 89
all 9215
imp 9216 89
imp 9217 89
all 9218
imp 9219 89
imp 9220 89
all 9221
imp 9222 89
imp 2652 9223
imp 9224 89
imp 9203 9225
imp 9226 89
imp 3108 8921
imp 2470 8928
imp 9229 89
imp 9230 89
imp 3148 9231
imp 9232 89
imp 9233 89
imp 3114 9234
imp 9235 89
imp 9236 89
all 9237
imp 9238 89
imp 9239 89
all 9240
imp 9241 89
imp 9242 89
all 9243
imp 9244 89
imp 9245 89
all 9246
imp 9247 89
imp 3113 9248
imp 9249 89
imp 9228 9250
imp 9251 89
* 324 590
= 9253 127
imp 8628 9254
imp 8848 9255
imp 3079 9256
imp 3055 9257
imp 9252 9258
imp 3486 9010
imp 3552 9017
imp 9261 89
imp 9262 89
imp 3528 9263
imp 9264 89
imp 9265 89
imp 3494 9266
imp 9267 89
imp 9268 89
all 9269
imp 9270 89
imp 9271 89
all 9272
imp 9273 89
imp 9274 89
all 9275
imp 9276 89
imp 9277 89
all 9278
imp 9279 89
imp 3492 9280
imp 9281 89
imp 9260 9282
imp 9283 89
= 1185 435
imp 9002 9285
imp 1184 9286
imp 8978 9287
imp 8954 9288
imp 9284 9289
all 9290
imp 3990 9051
imp 4046 9058
imp 9293 89
imp 9294 89
imp 4022 9295
imp 9296 89
imp 9297 89
imp 3998 9298
imp 9299 89
imp 9300 89
all 9301
imp 9302 89
imp 9303 89
all 9304
imp 9305 89
imp 9306 89
all 9307
imp 9308 89
imp 9309 89
all 9310
imp 9311 89
imp 3996 9312
imp 9313 89
imp 9292 9314
imp 9315 89
imp 8675 8853
imp 5711 9317
imp 5687 9318
imp 9043 9319
imp 9316 9320
all 9321
all 9322
= 894 0
imp 4430 9324
* 59 1148
= 9326 17
imp 9327 89
imp 999 9328
imp 9329 89
imp 9330 89
imp 2959 9331
imp 9332 89
imp 9333 89
imp 4460 9334
imp 9335 89
imp 9336 89
imp 4436 9337
imp 9338 89
imp 9339 89
all 9340
imp 9341 89
imp 9342 89
all 9343
imp 9344 89
imp 9345 89
all 9346
imp 9347 89
imp 9348 89
all 9349
imp 9350 89
imp 4435 9351
imp 9352 89
imp 9325 9353
imp 9354 89
imp 999 8885
imp 2712 9356
imp 2678 9357
imp 2654 9358
imp 9355 9359
all 9360
all 9361
all 9362
spec 9123 583 9190
spec 9363 127 9364
spec 9323 112 9365
spec 9291 17 9366
spec 9259 5 9367
mp 9227 9368 2585
mp 8849 9369 2585
mp 8848 9370 2585
mp 1796 9371 2585
mp 965 9372 2585
subst 8741 112 8739 9202 9373
* 5 8768
= 1 8740
* 8751 583
spec 8815 583 8816
* 1 590
= 8740 9379
refl 8738
law 9381
subst 9380 69 8751 8806 9382
subst 8741 9377 9375 9378 9383
subst 9376 8738 9375 9384 9382
* 583 8751
* 590 8753
= 9387 1
* 5 8781
* 590 112
* 17 9390
= 9391 70
= 8734 9379
spec 66 583 2585
spec 9393 17 9394
refl 9389
law 9396
subst 9392 8781 8768 9395 9397
* 5 583
* 9399 17
* 17 590
* 9401 1
* 17 8734
= 9402 9403
spec 8775 583 8776
spec 9404 17 9405
* 5435 17
* 590 17
* 9408 112
= 9409 3007
spec 9393 5 9394
refl 9407
law 9412
subst 9410 5435 9399 9411 9413
= 1 9409
* 9408 1
* 590 70
= 9416 9417
* 5236 1
* 761 59
= 9419 9420
all 9421
spec 86 583 2585
spec 9422 5 9423
spec 9418 17 9424
subst 9415 9407 9386 9425 9413
subst 9388 9407 9400 9414 9426
subst 9388 9400 9389 9406 9427
subst 9388 9389 9375 9398 9428
= 8736 8734
* 583 69
refl 9431
law 9432
subst 9430 69 8751 8806 9433
subst 8737 9386 9375 9429 9434
subst 8737 9375 8738 9385 9435
subst 8737 8738 8739 9374 9436
subst 8735 69 193 2585 9437
mp 8721 8733 9438
mp 8718 2585 9439
intro 9440
gen 9441
mp 8636 8717 9442
intro 9443
dne 9444
mp 8633 2585 9445
intro 9446
gen 9447
mp 3052 3053 9448
intro 9449
dne 9450
mp 8632 2585 9451
intro 9452
gen 9453
mp 8630 8631 9454
intro 9455
dne 9456
mp 7304 2585 9457
intro 9458
gen 9459
mp 8630 8631 9460
intro 9461
dne 9462
mp 37 2585 9463
intro 9464
gen 9465
mp 1769 7330 9466
intro 9467
dne 9468
mp 104 2585 9469
intro 9470
spec 8194 1 8195
mp 1765 9472 2585
mp 1869 9473 2585
subst 6589 1 0 9474 6591
subst 7954 0 1 9475 8198
mp 104 2585 9476
intro 9477
mp 7303 9471 9478
intro 9479
dne 9480
intro 9481
intro 9482
gen 9483
gen 9484
gen 9485
gen 9486
mp 1875 8604 9487
intro 9488
mp 1732 2585 2585
intro 9490
intro 9491
mp 1755 2585 9492
intro 9493
dne 9494
mp 1731 9495 2585
intro 9496
intro 9497
gen 9498
gen 9499
gen 9500
mp 1761 9489 9501
intro 9502
imp 1368 315
all 9504
imp 1726 9505
all 9506
imp 1341 315
all 9508
ind 1726
spec 1343 1 2585
mp 1341 9511 2585
subst 6589 1 51 9512 6591
spec 306 0 2585
subst 315 51 1 9513 9514
intro 9515
gen 9516
mp 9509 9510 9517
= 169 938
imp 9519 89
all 9520
imp 9521 89
imp 9522 286
all 9523
all 9524
* 1643 5
s 9526
= 736 9527
imp 9528 89
all 9529
imp 9530 89
* 1 9527
+ 9532 112
= 17 9533
imp 9534 89
all 9535
imp 9536 89
imp 9537 89
imp 9531 9538
imp 9539 89
imp 9540 89
imp 9525 9541
imp 9542 89
imp 9543 89
imp 247 9544
imp 9545 89
imp 9546 89
all 9547
imp 9548 89
imp 9549 89
all 9550
imp 9551 89
= 5 374
imp 9553 89
imp 999 9554
imp 9555 89
imp 9556 89
all 9557
imp 9558 89
imp 9552 9559
spec 1412 5 2585
spec 9560 1 9561
mp 1368 9562 2585
subst 7844 5 1403 2585 8102
= 302 369
imp 9565 89
all 9566
imp 9567 89
= 302 632
imp 9569 89
all 9570
imp 9571 89
= 302 639
imp 9573 89
all 9574
imp 9575 89
imp 315 9576
imp 9572 9577
spec 322 168 2585
spec 9578 1 9579
spec 306 17 2585
mp 9568 9580 9581
imp 999 315
spec 9583 1 2585
mp 1402 9584 2585
mp 315 9582 9585
subst 315 1403 5 9564 9586
intro 9587
mp 1404 2585 2585
intro 9589
intro 9590
mp 1406 2585 9591
intro 9592
dne 9593
mp 1404 9588 9594
intro 9595
mp 1402 2585 2585
intro 9597
intro 9598
mp 1406 2585 9599
intro 9600
dne 9601
mp 1402 9596 9602
intro 9603
mp 1407 9604 2585
mp 311 2585 9605
intro 9606
gen 9607
mp 1409 9563 9608
intro 9609
dne 9610
intro 9611
gen 9612
intro 9613
gen 9614
mp 9507 9518 9615
mp 1727 9503 9616
intro 9617
imp 7468 6812
imp 5893 6824
imp 9620 89
imp 9621 89
imp 2311 9622
imp 9623 89
imp 9624 89
imp 7475 9625
imp 9626 89
imp 9627 89
all 9628
imp 9629 89
imp 9630 89
all 9631
imp 9632 89
imp 9633 89
all 9634
imp 9635 89
imp 9636 89
all 9637
imp 9638 89
imp 7474 9639
imp 9640 89
imp 9619 9641
imp 9642 89
= 2533 0
imp 7575 9644
* 59 5467
= 9646 17
imp 9647 89
imp 999 9648
imp 9649 89
imp 9650 89
imp 5954 9651
imp 9652 89
imp 9653 89
imp 2168 9654
imp 9655 89
imp 9656 89
imp 7581 9657
imp 9658 89
imp 9659 89
all 9660
imp 9661 89
imp 9662 89
all 9663
imp 9664 89
imp 9665 89
all 9666
imp 9667 89
imp 9668 89
all 9669
imp 9670 89
imp 7580 9671
imp 9672 89
imp 9645 9673
imp 9674 89
imp 7668 6521
* 59 5358
= 9677 17
imp 9678 89
imp 999 9679
imp 9680 89
imp 9681 89
imp 6037 9682
imp 9683 89
imp 9684 89
imp 2872 9685
imp 9686 89
imp 9687 89
imp 7674 9688
imp 9689 89
imp 9690 89
all 9691
imp 9692 89
imp 9693 89
all 9694
imp 9695 89
imp 9696 89
all 9697
imp 9698 89
imp 9699 89
all 9700
imp 9701 89
imp 7673 9702
imp 9703 89
imp 9676 9704
imp 9705 89
* 634 1
* 973 9707
* 9708 892
= 9709 5770
s 5575
+ 9711 1
= 9712 2077
imp 9713 89
all 9714
imp 9715 89
+ 2082 5575
= 17 9717
imp 9718 89
all 9719
imp 9720 89
imp 9721 89
imp 9716 9722
imp 9723 89
imp 9724 89
imp 2074 9725
imp 9726 89
imp 9727 89
imp 247 9728
imp 9729 89
imp 9730 89
all 9731
imp 9732 89
imp 9733 89
all 9734
imp 9735 89
s 5437
+ 9737 1
= 9738 1923
imp 9739 89
all 9740
imp 9741 89
+ 1928 5437
= 17 9743
imp 9744 89
all 9745
imp 9746 89
imp 9747 89
imp 9742 9748
imp 9749 89
imp 9750 89
imp 1920 9751
imp 9752 89
imp 9753 89
imp 247 9754
imp 9755 89
imp 9756 89
all 9757
imp 9758 89
imp 9759 89
all 9760
imp 9761 89
* 1511 435
s 9763
+ 9764 1
= 9765 1589
imp 9766 89
all 9767
imp 9768 89
+ 1594 9763
= 17 9770
imp 9771 89
all 9772
imp 9773 89
imp 9774 89
imp 9769 9775
imp 9776 89
imp 9777 89
imp 1586 9778
imp 9779 89
imp 9780 89
imp 247 9781
imp 9782 89
imp 9783 89
all 9784
imp 9785 89
imp 9786 89
all 9787
imp 9788 89
+ 844 634
= 9790 938
+ 938 844
= 9792 903
* 1476 583
s 9794
+ 9795 1
= 9796 1660
imp 9797 89
all 9798
imp 9799 89
+ 1665 9794
= 17 9801
imp 9802 89
all 9803
imp 9804 89
imp 9805 89
imp 9800 9806
imp 9807 89
imp 9808 89
imp 1657 9809
imp 9810 89
imp 9811 89
imp 247 9812
imp 9813 89
imp 9814 89
all 9815
imp 9816 89
imp 9817 89
all 9818
imp 9819 89
= 736 1923
imp 9821 89
all 9822
imp 9823 89
+ 1928 112
= 17 9825
imp 9826 89
all 9827
imp 9828 89
imp 9829 89
imp 9824 9830
imp 9831 89
imp 9832 89
imp 1920 9833
imp 9834 89
imp 9835 89
imp 247 9836
imp 9837 89
imp 9838 89
all 9839
imp 9840 89
imp 9841 89
all 9842
imp 9843 89
* 5770 1
* 9845 1686
= 9846 5575
= 2743 903
imp 9848 89
all 9849
imp 9850 89
= 1686 0
imp 9851 9852
= 5384 1043
imp 9854 89
all 9855
imp 9856 89
+ 1476 112
= 9858 1157
= 633 2847
imp 9860 89
all 9861
imp 9862 89
+ 2852 127
= 17 9864
imp 9865 89
all 9866
imp 9867 89
imp 9868 89
imp 9863 9869
imp 9870 89
imp 9871 89
imp 2844 9872
imp 9873 89
imp 9874 89
imp 247 9875
imp 9876 89
imp 9877 89
all 9878
imp 9879 89
imp 9880 89
all 9881
imp 9882 89
* 59 5273
= 9884 17
imp 9885 89
imp 999 9886
imp 9887 89
imp 9888 89
imp 9883 9889
imp 9890 89
imp 9891 89
imp 2789 9892
imp 9893 89
imp 9894 89
imp 9859 9895
imp 9896 89
imp 9897 89
all 9898
imp 9899 89
imp 9900 89
all 9901
imp 9902 89
imp 9903 89
all 9904
imp 9905 89
imp 9906 89
all 9907
imp 9908 89
imp 9857 9909
imp 9910 89
imp 9853 9911
imp 9912 89
imp 9847 9913
imp 9844 9914
imp 9789 9915
imp 9820 9916
imp 9793 9917
+ 903 938
= 9919 1043
* 1157 590
s 9921
+ 9922 1
= 9923 2286
imp 9924 89
all 9925
imp 9926 89
+ 2291 9921
= 17 9928
imp 9929 89
all 9930
imp 9931 89
imp 9932 89
imp 9927 9933
imp 9934 89
imp 9935 89
imp 2283 9936
imp 9937 89
imp 9938 89
imp 247 9939
imp 9940 89
imp 9941 89
all 9942
imp 9943 89
imp 9944 89
all 9945
imp 9946 89
= 736 1589
imp 9948 89
all 9949
imp 9950 89
+ 1594 112
= 17 9952
imp 9953 89
all 9954
imp 9955 89
imp 9956 89
imp 9951 9957
imp 9958 89
imp 9959 89
imp 1586 9960
imp 9961 89
imp 9962 89
imp 247 9963
imp 9964 89
imp 9965 89
all 9966
imp 9967 89
imp 9968 89
all 9969
imp 9970 89
= 6819 5437
= 2384 1043
imp 9973 89
all 9974
imp 9975 89
= 5602 0
imp 9976 9977
= 2642 1511
imp 9979 89
all 9980
imp 9981 89
+ 1157 112
= 9983 1120
= 633 2764
imp 9985 89
all 9986
imp 9987 89
+ 2769 127
= 17 9989
imp 9990 89
all 9991
imp 9992 89
imp 9993 89
imp 9988 9994
imp 9995 89
imp 9996 89
imp 2761 9997
imp 9998 89
imp 9999 89
imp 247 10000
imp 10001 89
imp 10002 89
all 10003
imp 10004 89
imp 10005 89
all 10006
imp 10007 89
* 59 5210
= 10009 17
imp 10010 89
imp 999 10011
imp 10012 89
imp 10013 89
imp 10008 10014
imp 10015 89
imp 10016 89
imp 2435 10017
imp 10018 89
imp 10019 89
imp 9984 10020
imp 10021 89
imp 10022 89
all 10023
imp 10024 89
imp 10025 89
all 10026
imp 10027 89
imp 10028 89
all 10029
imp 10030 89
imp 10031 89
all 10032
imp 10033 89
imp 9982 10034
imp 10035 89
imp 9978 10036
imp 10037 89
imp 9972 10038
imp 9971 10039
imp 5893 10040
imp 9947 10041
imp 9920 10042
all 10043
+ 1043 903
= 10045 1511
= 736 1660
imp 10047 89
all 10048
imp 10049 89
+ 1665 112
= 17 10051
imp 10052 89
all 10053
imp 10054 89
imp 10055 89
imp 10050 10056
imp 10057 89
imp 10058 89
imp 1657 10059
imp 10060 89
imp 10061 89
imp 247 10062
imp 10063 89
imp 10064 89
all 10065
imp 10066 89
imp 10067 89
all 10068
imp 10069 89
= 3577 1511
imp 10071 89
all 10072
imp 10073 89
= 5467 0
imp 10074 10075
= 3104 1476
imp 10077 89
all 10078
imp 10079 89
+ 1120 112
= 10081 2276
= 633 2410
imp 10083 89
all 10084
imp 10085 89
+ 2415 127
= 17 10087
imp 10088 89
all 10089
imp 10090 89
imp 10091 89
imp 10086 10092
imp 10093 89
imp 10094 89
imp 2405 10095
imp 10096 89
imp 10097 89
imp 247 10098
imp 10099 89
imp 10100 89
all 10101
imp 10102 89
imp 10103 89
all 10104
imp 10105 89
* 59 5170
= 10107 17
imp 10108 89
imp 999 10109
imp 10110 89
imp 10111 89
imp 10106 10112
imp 10113 89
imp 10114 89
imp 3622 10115
imp 10116 89
imp 10117 89
imp 10082 10118
imp 10119 89
imp 10120 89
all 10121
imp 10122 89
imp 10123 89
all 10124
imp 10125 89
imp 10126 89
all 10127
imp 10128 89
imp 10129 89
all 10130
imp 10131 89
imp 10080 10132
imp 10133 89
imp 10076 10134
imp 10135 89
imp 9647 10136
imp 10070 10137
imp 5954 10138
imp 2168 10139
imp 10046 10140
all 10141
all 10142
= 4071 1476
imp 10144 89
all 10145
imp 10146 89
= 5358 0
imp 10147 10148
= 3482 1157
imp 10150 89
all 10151
imp 10152 89
+ 2276 112
= 10154 2133
= 633 3597
imp 10156 89
all 10157
imp 10158 89
+ 3602 127
= 17 10160
imp 10161 89
all 10162
imp 10163 89
imp 10164 89
imp 10159 10165
imp 10166 89
imp 10167 89
imp 3594 10168
imp 10169 89
imp 10170 89
imp 247 10171
imp 10172 89
imp 10173 89
all 10174
imp 10175 89
imp 10176 89
all 10177
imp 10178 89
+ 1156 1035
* 59 10180
= 10181 17
imp 10182 89
imp 999 10183
imp 10184 89
imp 10185 89
imp 10179 10186
imp 10187 89
imp 10188 89
imp 4116 10189
imp 10190 89
imp 10191 89
imp 10155 10192
imp 10193 89
imp 10194 89
all 10195
imp 10196 89
imp 10197 89
all 10198
imp 10199 89
imp 10200 89
all 10201
imp 10202 89
imp 10203 89
all 10204
imp 10205 89
imp 10153 10206
imp 10207 89
imp 10149 10208
imp 10209 89
imp 9678 10210
imp 999 10211
imp 6037 10212
imp 2872 10213
imp 7674 10214
all 10215
all 10216
all 10217
= 2873 1157
imp 10219 89
all 10220
imp 10221 89
imp 10222 1102
= 3986 1120
imp 10224 89
all 10225
imp 10226 89
+ 2133 112
= 10228 2407
= 633 4091
imp 10230 89
all 10231
imp 10232 89
+ 4096 127
= 17 10234
imp 10235 89
all 10236
imp 10237 89
imp 10238 89
imp 10233 10239
imp 10240 89
imp 10241 89
imp 4088 10242
imp 10243 89
imp 10244 89
imp 247 10245
imp 10246 89
imp 10247 89
all 10248
imp 10249 89
imp 10250 89
all 10251
imp 10252 89
imp 10253 1190
imp 10254 89
imp 10255 89
imp 2924 10256
imp 10257 89
imp 10258 89
imp 10229 10259
imp 10260 89
imp 10261 89
all 10262
imp 10263 89
imp 10264 89
all 10265
imp 10266 89
imp 10267 89
all 10268
imp 10269 89
imp 10270 89
all 10271
imp 10272 89
imp 10227 10273
imp 10274 89
imp 10223 10275
imp 10276 89
imp 1096 10277
imp 999 10278
imp 9883 10279
imp 2789 10280
imp 9859 10281
all 10282
all 10283
all 10284
all 10285
= 1033 1120
= 3222 583
imp 10288 89
all 10289
imp 10290 89
imp 10291 1102
= 1104 2276
imp 10293 89
all 10294
imp 10295 89
= 1109 2754
imp 3272 1193
imp 10298 89
imp 10299 89
imp 10297 10300
imp 10301 89
imp 10302 89
all 10303
imp 10304 89
imp 10305 89
all 10306
imp 10307 89
imp 10308 89
all 10309
imp 10310 89
imp 10311 89
all 10312
imp 10313 89
imp 10296 10314
imp 10315 89
imp 10292 10316
imp 10317 89
imp 1096 10318
imp 999 10319
imp 1094 10320
imp 2435 10321
imp 10287 10322
all 10323
all 10324
all 10325
all 10326
all 10327
spec 1225 938 2585
spec 10328 844 10329
spec 10286 892 10330
spec 10218 634 10331
spec 10143 5770 10332
spec 10044 973 10333
spec 9918 9707 10334
= 9792 1
+ 844 435
s 10337
+ 938 583
s 10339
= 10340 193
refl 10338
law 10342
subst 10341 10337 590 2585 10343
+ 435 583
+ 51 10345
+ 51 10346
= 1 10340
= 10340 1
+ 10346 51
+ 583 590
+ 51 10351
+ 10352 51
= 10353 1
+ 10345 51
+ 51 10355
+ 10351 51
+ 51 10357
= 10358 302
= 10357 1
+ 51 583
+ 435 10361
+ 583 302
+ 51 1104
= 10363 10364
+ 590 8
+ 5 5657
= 10366 10367
all 10368
spec 34 435 2585
spec 10369 51 10370
spec 10365 583 10371
+ 583 51
+ 435 10373
+ 590 51
+ 583 10375
= 10376 1104
+ 1 590
= 5657 10378
spec 15 583 2585
spec 10379 51 10380
refl 10374
law 10382
subst 10377 10373 10361 10381 10383
+ 10351 1
+ 583 5657
= 10385 10386
+ 590 5
+ 10388 1
= 10389 10366
all 10390
spec 23 435 2585
spec 10391 583 10392
spec 10387 51 10393
subst 10360 10374 10362 10384 10394
subst 10360 10362 10346 10372 10395
refl 10356
law 10397
subst 10359 10355 10346 10396 10398
+ 10352 1
+ 51 10385
= 10400 10401
+ 51 5
+ 10403 1
+ 51 8
= 10404 10405
all 10406
spec 23 51 2585
spec 10407 10345 10408
spec 10402 51 10409
subst 10354 10356 10347 10399 10410
s 10346
= 1 10353
+ 10346 0
s 10414
+ 10352 0
s 10416
= 10417 193
add0 10346
law 10419
refl 10415
law 10421
subst 10418 10414 10346 10420 10422
addS 10346 0
law 10424
subst 10354 10415 10412 10423 10425
refl 10350
law 10427
subst 10413 10350 10412 10426 10428
= 10339 1
+ 10361 435
+ 51 590
+ 10432 583
= 10433 1
+ 51 5602
+ 51 5467
= 10436 302
spec 10379 435 10380
refl 10435
law 10439
subst 10437 5602 10345 10438 10440
+ 10432 1
+ 51 5657
= 10442 10443
spec 10407 583 10408
spec 10444 435 10445
subst 10434 10435 10346 10441 10446
+ 1 583
= 10339 10448
= 938 1
= 1 10375
= 10375 1
+ 583 0
s 10453
+ 590 0
s 10455
= 10456 193
add0 583
law 10458
refl 10454
law 10460
subst 10457 10453 583 10459 10461
addS 583 0
law 10463
subst 10452 10454 844 10462 10464
refl 10373
law 10466
subst 10451 10373 844 10465 10467
subst 10450 10373 10361 10381 10468
refl 10337
law 10470
subst 10449 844 10361 10469 10471
subst 10430 10431 10346 10447 10472
subst 10341 10337 10346 10473 10343
subst 10349 10412 10350 10429 10474
subst 10349 10350 10347 10411 10475
subst 10348 10338 10347 10476 10343
+ 51 435
+ 10361 10478
+ 10432 10361
= 10480 1
+ 583 10478
+ 51 10482
+ 590 10361
+ 51 10484
= 10485 302
= 10484 1
+ 590 302
= 10488 10443
+ 761 8
+ 5 2648
= 10490 10491
all 10492
spec 34 583 2585
spec 10493 51 10494
spec 10489 435 10495
subst 10487 10435 10346 10441 10496
refl 10483
law 10498
subst 10486 10482 10346 10497 10499
spec 10444 10478 10445
subst 10481 10483 10347 10500 10501
+ 10361 634
+ 10432 844
= 10504 10442
= 844 1
+ 435 51
= 1104 10448
spec 15 435 2585
spec 10508 51 10509
= 1 10373
= 10373 1
+ 435 0
s 10513
= 10454 193
add0 435
law 10516
refl 10514
law 10518
subst 10515 10513 435 10517 10519
addS 435 0
law 10521
subst 10512 10514 634 10520 10522
refl 10507
law 10524
subst 10511 10507 634 10523 10525
subst 10506 10507 10478 10510 10526
refl 10503
law 10528
subst 10505 634 10478 10527 10529
+ 1 844
= 9792 10531
refl 9790
law 10533
subst 10532 844 10361 10469 10534
subst 10336 10503 10479 10530 10535
subst 10336 10479 10347 10502 10536
subst 10336 10347 10338 10477 10537
subst 10336 10338 938 10344 10538
mp 9791 10335 10539
= 736 1478
imp 10541 89
all 10542
imp 10543 89
+ 1483 112
= 17 10545
imp 10546 89
all 10547
imp 10548 89
imp 10549 89
imp 10544 10550
imp 10551 89
imp 10552 89
imp 1475 10553
imp 10554 89
imp 10555 89
imp 247 10556
imp 10557 89
imp 10558 89
all 10559
imp 10560 89
imp 10561 89
all 10562
imp 10563 89
* 1476 112
s 10565
+ 10566 1
= 10567 1660
imp 10568 89
all 10569
imp 10570 89
+ 1665 10565
= 17 10572
imp 10573 89
all 10574
imp 10575 89
imp 10576 89
imp 10571 10577
imp 10578 89
imp 10579 89
imp 1657 10580
imp 10581 89
imp 10582 89
imp 247 10583
imp 10584 89
imp 10585 89
all 10586
imp 10587 89
imp 10588 89
all 10589
imp 10590 89
imp 10564 10591
spec 884 590 2585
spec 10592 17 10593
mp 1796 10594 2585
mp 9789 10540 10595
* 1511 112
s 10597
+ 10598 1
= 10599 1589
imp 10600 89
all 10601
imp 10602 89
+ 1594 10597
= 17 10604
imp 10605 89
all 10606
imp 10607 89
imp 10608 89
imp 10603 10609
imp 10610 89
imp 10611 89
imp 1586 10612
imp 10613 89
imp 10614 89
imp 247 10615
imp 10616 89
imp 10617 89
all 10618
imp 10619 89
imp 10620 89
all 10621
imp 10622 89
imp 8675 10623
spec 884 583 2585
spec 10624 5 10625
mp 1820 10626 2585
mp 9762 10596 10627
* 1043 112
s 10629
+ 10630 1
= 10631 1923
imp 10632 89
all 10633
imp 10634 89
+ 1928 10629
= 17 10636
imp 10637 89
all 10638
imp 10639 89
imp 10640 89
imp 10635 10641
imp 10642 89
imp 10643 89
imp 1920 10644
imp 10645 89
imp 10646 89
imp 247 10647
imp 10648 89
imp 10649 89
all 10650
imp 10651 89
imp 10652 89
all 10653
imp 10654 89
imp 9002 10655
spec 884 435 2585
spec 10656 1 10657
mp 8628 10658 2585
mp 9736 10628 10659
* 5770 973
* 10661 1686
= 10662 1
* 5 9707
* 10664 127
* 844 10665
* 973 1
* 10667 112
* 634 10668
+ 10666 10669
* 17 973
* 10671 435
* 938 10672
* 5770 5
* 10674 127
* 844 10675
+ 10673 10676
= 10677 1
* 634 17
+ 5574 10679
* 938 112
* 844 112
+ 10681 10682
* 193 112
= 10683 10684
= 1 761
= 1 10339
subst 10687 10337 590 2585 10471
refl 590
law 10689
subst 10686 590 10337 10688 10690
= 10683 1
+ 8746 8768
+ 17 10693
+ 17 10694
* 10338 17
* 10340 112
= 1 10697
= 10697 1
* 10347 17
+ 51 10352
* 10701 112
= 10702 1
* 51 17
* 10346 17
+ 10704 10705
* 51 112
* 10352 112
+ 10707 10708
= 10709 1
+ 17 10705
+ 112 10708
= 10712 113
= 10708 1
* 10345 17
+ 10704 10715
* 10351 112
+ 10707 10717
= 10718 1
+ 17 10715
+ 112 10717
= 10721 113
= 10717 1
+ 5572 8781
+ 8757 9390
= 10725 1
+ 8746 8781
* 112 583
+ 10728 9390
+ 10728 1
= 10729 10730
refl 10727
law 10732
subst 10731 8781 8768 9395 10733
+ 1 9390
= 10725 10735
refl 10724
law 10737
subst 10736 5572 8746 8762 10738
subst 10726 10727 10693 10734 10739
* 10351 1
+ 5919 8734
= 10741 10742
* 10388 1
+ 8734 59
= 10744 10745
all 10746
spec 80 435 2585
spec 10747 583 10748
spec 10743 17 10749
subst 10723 10724 10693 10740 10750
refl 10720
law 10752
subst 10722 10715 10693 10751 10753
+ 1 10717
= 10718 10755
spec 56 17 2585
refl 10716
law 10758
subst 10756 10704 17 10757 10759
subst 10719 10720 10694 10754 10760
* 10352 1
+ 55 10741
= 10762 10763
* 10403 1
+ 55 59
= 10765 10766
all 10767
spec 80 51 2585
spec 10768 10345 10769
spec 10764 17 10770
subst 10714 10716 10694 10761 10771
refl 10711
law 10773
subst 10713 10705 10694 10772 10774
+ 1 10708
= 10709 10776
refl 10706
law 10778
subst 10777 10704 17 10757 10779
subst 10710 10711 10695 10775 10780
* 10701 1
+ 55 10762
= 10782 10783
spec 10768 10346 10769
spec 10784 17 10785
subst 10703 10706 10695 10781 10786
= 10697 3007
refl 10696
law 10789
subst 10788 10338 10347 10476 10790
subst 10699 10700 10695 10787 10791
subst 10698 10696 10695 10792 10790
+ 17 8768
+ 17 8746
+ 10794 10795
* 112 590
+ 112 10797
+ 112 10728
+ 10798 10799
= 10800 1
+ 8768 10795
+ 17 10802
+ 10797 10799
+ 112 10804
= 10805 113
= 10804 1
+ 8768 8746
+ 17 10808
+ 10797 10728
+ 112 10810
= 10811 113
+ 10797 1
+ 1 10797
= 10813 10814
spec 15 8768 2585
spec 10815 8746 10816
refl 10809
law 10818
subst 10812 10808 10693 10817 10819
+ 10797 113
+ 112 10813
= 10821 10822
* 127 761
+ 10824 8
+ 10824 1
+ 5 10826
= 10825 10827
all 10828
spec 34 8768 2585
spec 10829 17 10830
spec 10823 8746 10831
subst 10807 10809 10694 10820 10832
refl 10803
law 10834
subst 10806 10802 10694 10833 10835
+ 10798 1
= 10837 10822
+ 127 5
+ 10839 1
+ 127 8
= 10840 10841
all 10842
spec 23 17 2585
spec 10843 8768 10844
spec 10838 10795 10845
subst 10801 10803 10695 10836 10846
+ 10794 10679
+ 10798 10682
= 10849 10837
= 10682 1
* 10478 17
* 10361 112
= 10853 1
+ 10704 5572
+ 10707 8757
= 10856 1
+ 17 5572
+ 112 8757
= 10859 113
refl 10858
law 10861
subst 10860 5572 8746 8762 10862
+ 1 8757
= 10856 10864
refl 10855
law 10866
subst 10865 10704 17 10757 10867
subst 10857 10858 10795 10863 10868
* 10361 1
+ 55 5919
= 10870 10871
spec 10768 435 10769
spec 10872 17 10873
subst 10854 10855 10795 10869 10874
= 10682 3007
refl 10679
law 10877
subst 10876 634 10478 10527 10878
subst 10851 10852 10795 10875 10879
refl 10848
law 10881
subst 10850 10679 10795 10880 10882
+ 1 10682
= 10683 10884
= 10681 1
* 10361 17
* 10432 112
= 10888 1
+ 10704 8781
+ 10707 9390
= 10891 1
+ 17 8781
+ 112 9390
= 10894 113
refl 10893
law 10896
subst 10895 8781 8768 9395 10897
= 10891 10735
refl 10890
law 10900
subst 10899 10704 17 10757 10901
subst 10892 10893 10794 10898 10902
* 10432 1
+ 55 8734
= 10904 10905
spec 10768 583 10769
spec 10906 17 10907
subst 10889 10890 10794 10903 10908
= 10681 3007
refl 5574
law 10911
subst 10910 844 10361 10469 10912
subst 10886 10887 10794 10909 10913
refl 10680
law 10915
subst 10885 5574 10794 10914 10916
subst 10692 10848 10796 10883 10917
subst 10692 10796 10695 10847 10918
subst 10692 10695 10696 10793 10919
subst 10685 10337 590 10691 10920
+ 6207 10676
= 10922 10683
= 1 10672
+ 583 634
= 10925 590
imp 5655 1102
imp 5687 8501
imp 10928 89
imp 10929 89
imp 5663 10930
imp 10931 89
imp 10932 89
all 10933
imp 10934 89
imp 10935 89
all 10936
imp 10937 89
imp 10938 89
all 10939
imp 10940 89
imp 10941 89
all 10942
imp 10943 89
imp 5661 10944
imp 10945 89
imp 10927 10946
imp 10947 89
+ 590 844
= 10949 761
* 70 435
= 10951 112
imp 9844 10952
imp 1796 10953
imp 8848 10954
imp 10950 10955
imp 8881 10956
+ 761 938
= 10958 794
= 2713 127
imp 9971 10960
imp 2335 10961
imp 3079 10962
imp 10959 10963
imp 8913 10964
all 10965
+ 794 903
= 10967 894
imp 10070 5520
imp 1184 10969
imp 1147 10970
imp 10968 10971
imp 8952 10972
all 10973
all 10974
imp 999 1186
imp 5711 10976
imp 5687 10977
imp 5663 10978
imp 9041 10979
all 10980
all 10981
all 10982
imp 4430 1102
imp 2959 1190
imp 10985 89
imp 10986 89
imp 4460 10987
imp 10988 89
imp 10989 89
imp 4436 10990
imp 10991 89
imp 10992 89
all 10993
imp 10994 89
imp 10995 89
all 10996
imp 10997 89
imp 10998 89
all 10999
imp 11000 89
imp 11001 89
all 11002
imp 11003 89
imp 4435 11004
imp 11005 89
imp 10984 11006
imp 11007 89
imp 2712 1443
imp 2678 11009
imp 2654 11010
imp 11008 11011
all 11012
all 11013
all 11014
all 11015
= 4890 583
imp 11017 89
all 11018
imp 11019 89
imp 11020 1102
= 1104 1148
imp 11022 89
all 11023
imp 11024 89
= 1109 2436
imp 4924 1193
imp 11027 89
imp 11028 89
imp 11026 11029
imp 11030 89
imp 11031 89
all 11032
imp 11033 89
imp 11034 89
all 11035
imp 11036 89
imp 11037 89
all 11038
imp 11039 89
imp 11040 89
all 11041
imp 11042 89
imp 11025 11043
imp 11044 89
imp 11021 11045
imp 11046 89
= 1033 1119
imp 3148 1444
imp 11048 11049
imp 11047 11050
all 11051
all 11052
all 11053
all 11054
all 11055
spec 1453 590 2585
spec 11056 583 11057
spec 11016 127 11058
spec 10983 634 11059
spec 10975 17 11060
spec 10966 5 11061
spec 10957 9707 11062
mp 10948 11063 2585
= 10949 1
subst 10687 10337 10346 10473 10471
= 10949 5657
refl 10925
law 11068
subst 11067 634 10478 10527 11069
subst 11065 10482 10346 10497 11070
subst 11065 10346 10337 11066 11071
subst 11065 10337 590 2585 11072
mp 10926 11064 11073
mp 1796 11074 2585
mp 1820 11075 2585
mp 9736 11076 10659
refl 10665
law 11078
subst 10924 10665 17 11077 11079
+ 10681 6180
= 11081 10683
= 1 10675
= 10337 590
imp 7637 5517
imp 6037 5524
imp 11086 89
imp 11087 89
imp 5687 11088
imp 11089 89
imp 11090 89
imp 7640 11091
imp 11092 89
imp 11093 89
all 11094
imp 11095 89
imp 11096 89
all 11097
imp 11098 89
imp 11099 89
all 11100
imp 11101 89
imp 11102 89
all 11103
imp 11104 89
imp 5803 11105
imp 11106 89
imp 11085 11107
imp 11108 89
= 2642 903
imp 11110 89
all 11111
imp 11112 89
imp 11113 1102
= 9858 1156
imp 9883 1190
imp 11116 89
imp 11117 89
imp 2678 11118
imp 11119 89
imp 11120 89
imp 11115 11121
imp 11122 89
imp 11123 89
all 11124
imp 11125 89
imp 11126 89
all 11127
imp 11128 89
imp 11129 89
all 11130
imp 11131 89
imp 11132 89
all 11133
imp 11134 89
imp 5807 11135
imp 11136 89
imp 11114 11137
imp 11138 89
= 10339 761
* 9845 127
= 11141 112
imp 9002 11142
imp 9789 11143
imp 8848 11144
imp 11140 11145
imp 11139 11146
= 3104 1043
imp 11148 89
all 11149
imp 11150 89
imp 11151 8850
= 9983 1119
imp 10008 8857
imp 11154 89
imp 11155 89
imp 3148 11156
imp 11157 89
imp 11158 89
imp 11153 11159
imp 11160 89
imp 11161 89
all 11162
imp 11163 89
imp 11164 89
all 11165
imp 11166 89
imp 11167 89
all 11168
imp 11169 89
imp 11170 89
all 11171
imp 11172 89
imp 5869 11173
imp 11174 89
imp 11152 11175
imp 11176 89
+ 903 590
= 11178 794
= 1539 127
imp 8675 11180
imp 5893 11181
imp 3079 11182
imp 11179 11183
imp 11177 11184
all 11185
= 3482 1511
imp 11187 89
all 11188
imp 11189 89
imp 11190 8882
= 10081 1148
imp 10106 8889
imp 11193 89
imp 11194 89
imp 3528 11195
imp 11196 89
imp 11197 89
imp 11192 11198
imp 11199 89
imp 11200 89
all 11201
imp 11202 89
imp 11203 89
all 11204
imp 11205 89
imp 11206 89
all 11207
imp 11208 89
imp 11209 89
all 11210
imp 11211 89
imp 5930 11212
imp 11213 89
imp 11191 11214
imp 11215 89
+ 1043 761
= 11217 894
imp 10564 2714
imp 5954 11219
imp 1147 11220
imp 11218 11221
imp 11216 11222
all 11223
all 11224
= 3986 1476
imp 11226 89
all 11227
imp 11228 89
imp 11229 8921
= 10154 1111
imp 10179 8928
imp 11232 89
imp 11233 89
imp 4022 11234
imp 11235 89
imp 11236 89
imp 11231 11237
imp 11238 89
imp 11239 89
all 11240
imp 11241 89
imp 11242 89
all 11243
imp 11244 89
imp 11245 89
all 11246
imp 11247 89
imp 11248 89
all 11249
imp 11250 89
imp 6013 11251
imp 11252 89
imp 11230 11253
imp 11254 89
imp 999 5520
imp 6037 11256
imp 5687 11257
imp 7640 11258
imp 11255 11259
all 11260
all 11261
all 11262
= 4426 1157
imp 11264 89
all 11265
imp 11266 89
imp 11267 1102
= 3986 1119
imp 11269 89
all 11270
imp 11271 89
= 10228 2406
imp 4460 10256
imp 11274 89
imp 11275 89
imp 11273 11276
imp 11277 89
imp 11278 89
all 11279
imp 11280 89
imp 11281 89
all 11282
imp 11283 89
imp 11284 89
all 11285
imp 11286 89
imp 11287 89
all 11288
imp 11289 89
imp 11272 11290
imp 11291 89
imp 11268 11292
imp 11293 89
imp 9883 1443
imp 2678 11295
imp 11115 11296
imp 11294 11297
all 11298
all 11299
all 11300
all 11301
spec 11056 844 11057
spec 11302 112 11303
spec 11263 435 11304
spec 11225 17 11305
spec 11186 973 11306
spec 11147 1 11307
mp 11109 11308 2585
mp 11084 11309 2585
mp 1796 11310 2585
mp 9762 11311 10627
mp 8628 11312 2585
refl 10668
law 11314
subst 11083 10668 17 11313 11315
subst 11082 17 10668 11316 10916
subst 10923 17 10665 11080 11317
subst 10678 10680 5770 10921 11318
* 5 112
* 1 11320
* 112 435
* 5 11322
* 1 11323
* 435 583
* 112 11325
* 5 11326
* 1 11327
* 5 10728
* 1 11329
* 1 5858
* 127 435
* 5 11332
* 1 11333
* 127 11325
* 5 11335
* 1 11336
* 127 583
* 5 11338
* 1 11339
+ 11337 11340
+ 11334 11341
+ 11331 11342
+ 11330 11343
+ 11328 11344
+ 11324 11345
+ 11321 11346
= 1 10677
+ 11328 11330
+ 11324 11349
+ 11321 11350
+ 11343 11351
* 17 11325
* 5 11353
* 583 590
* 435 11355
* 17 11356
* 5 11357
* 435 590
* 17 11359
* 5 11360
+ 11358 11361
+ 11354 11362
+ 8747 11363
* 17 127
* 5 11365
* 17 11338
* 5 11367
* 127 11355
* 17 11369
* 5 11370
* 127 590
* 17 11372
* 5 11373
+ 11371 11374
+ 11368 11375
+ 11366 11376
+ 11364 11377
= 11378 1
+ 11330 11342
+ 11328 11380
+ 11324 11381
+ 11321 11382
+ 11331 11383
+ 11374 11363
+ 11371 11385
+ 11368 11386
+ 11366 11387
+ 8747 11388
= 11389 1
+ 11331 11382
+ 11321 11391
+ 8747 11387
+ 11366 11393
+ 11366 1
= 11394 11395
= 11393 1
+ 11331 11381
+ 11324 11398
+ 8747 11386
+ 11368 11400
+ 11368 1
= 11401 11402
= 11400 1
+ 11331 11380
+ 11328 11405
+ 8747 11385
+ 11371 11407
+ 11371 1
= 11408 11409
+ 11374 1
+ 8747 11411
+ 8747 1
+ 11374 11413
= 11412 11414
* 17 10728
+ 11416 8
+ 11416 1
+ 5 11418
= 11417 11419
all 11420
spec 34 11331 2585
spec 11421 11330 11422
spec 11415 11342 11423
refl 11406
law 11425
subst 11410 11405 11344 11424 11426
+ 8747 11409
+ 11371 11413
= 11428 11429
spec 11421 11328 11422
spec 11430 11380 11431
subst 11404 11406 11345 11427 11432
refl 11399
law 11434
subst 11403 11398 11345 11433 11435
+ 8747 11402
+ 11368 11413
= 11437 11438
spec 11421 11324 11422
spec 11439 11381 11440
subst 11397 11399 11346 11436 11441
refl 11392
law 11443
subst 11396 11391 11346 11442 11444
+ 8747 11395
+ 11366 11413
= 11446 11447
spec 11421 11321 11422
spec 11448 11382 11449
subst 11390 11392 11347 11445 11450
+ 11342 11351
+ 11331 11452
+ 11363 11377
+ 8747 11454
= 11455 11413
= 11454 1
+ 11330 11341
+ 11328 11458
+ 11324 11459
+ 11321 11460
+ 11334 11461
+ 11374 11362
+ 11371 11463
+ 11368 11464
+ 11366 11465
+ 11354 11466
= 11467 1
+ 11334 11460
+ 11321 11469
+ 11354 11465
+ 11366 11471
= 11472 11395
= 11471 1
+ 11334 11459
+ 11324 11475
+ 11354 11464
+ 11368 11477
= 11478 11402
= 11477 1
+ 11334 11458
+ 11328 11481
+ 11354 11463
+ 11371 11483
= 11484 11409
+ 11354 11411
+ 11354 1
+ 11374 11487
= 11486 11488
* 112 11355
* 17 11490
+ 11491 8
+ 11491 1
+ 5 11493
= 11492 11494
all 11495
spec 34 11334 2585
spec 11496 11330 11497
spec 11489 11341 11498
refl 11482
law 11500
subst 11485 11481 11380 11499 11501
+ 11354 11409
+ 11371 11487
= 11503 11504
spec 11496 11328 11497
spec 11505 11458 11506
subst 11480 11482 11381 11502 11507
refl 11476
law 11509
subst 11479 11475 11381 11508 11510
+ 11354 11402
+ 11368 11487
= 11512 11513
spec 11496 11324 11497
spec 11514 11459 11515
subst 11474 11476 11382 11511 11516
refl 11470
law 11518
subst 11473 11469 11382 11517 11519
+ 11354 11395
+ 11366 11487
= 11521 11522
spec 11496 11321 11497
spec 11523 11460 11524
subst 11468 11470 11383 11520 11525
+ 11341 11351
+ 11334 11527
+ 11362 11377
+ 11354 11529
= 11530 11487
= 11529 1
+ 11330 11340
+ 11328 11533
+ 11324 11534
+ 11321 11535
+ 11337 11536
+ 11374 11361
+ 11371 11538
+ 11368 11539
+ 11366 11540
+ 11358 11541
= 11542 1
+ 11337 11535
+ 11321 11544
+ 11358 11540
+ 11366 11546
= 11547 11395
= 11546 1
+ 11337 11534
+ 11324 11550
+ 11358 11539
+ 11368 11552
= 11553 11402
= 11552 1
+ 11337 11533
+ 11328 11556
+ 11358 11538
+ 11371 11558
= 11559 11409
+ 11358 11411
+ 11358 1
+ 11374 11562
= 11561 11563
* 590 761
* 583 11565
* 112 11566
* 17 11567
+ 11568 8
+ 11568 1
+ 5 11570
= 11569 11571
all 11572
spec 34 11337 2585
spec 11573 11330 11574
spec 11564 11340 11575
refl 11557
law 11577
subst 11560 11556 11458 11576 11578
+ 11358 11409
+ 11371 11562
= 11580 11581
spec 11573 11328 11574
spec 11582 11533 11583
subst 11555 11557 11459 11579 11584
refl 11551
law 11586
subst 11554 11550 11459 11585 11587
+ 11358 11402
+ 11368 11562
= 11589 11590
spec 11573 11324 11574
spec 11591 11534 11592
subst 11549 11551 11460 11588 11593
refl 11545
law 11595
subst 11548 11544 11460 11594 11596
+ 11358 11395
+ 11366 11562
= 11598 11599
spec 11573 11321 11574
spec 11600 11535 11601
subst 11543 11545 11461 11597 11602
+ 11340 11351
+ 11337 11604
+ 11361 11377
+ 11358 11606
= 11607 11562
= 11606 1
+ 11340 11350
+ 11321 11610
+ 11361 11376
+ 11366 11612
= 11613 11395
= 11612 1
+ 11340 11349
+ 11324 11616
+ 11361 11375
+ 11368 11618
= 11619 11402
= 11618 1
+ 11340 11330
+ 11328 11622
+ 11361 11374
+ 11371 11624
= 11625 11409
+ 11361 1
+ 1 11361
= 11627 11628
spec 15 11340 2585
spec 11629 11330 11630
refl 11623
law 11632
subst 11626 11622 11533 11631 11633
+ 11361 11409
+ 11371 11627
= 11635 11636
* 583 761
* 112 11638
* 17 11639
+ 11640 8
+ 11640 1
+ 5 11642
= 11641 11643
all 11644
spec 34 11340 2585
spec 11645 11328 11646
spec 11637 11330 11647
subst 11621 11623 11534 11634 11648
refl 11617
law 11650
subst 11620 11616 11534 11649 11651
+ 11361 11402
+ 11368 11627
= 11653 11654
spec 11645 11324 11646
spec 11655 11349 11656
subst 11615 11617 11535 11652 11657
refl 11611
law 11659
subst 11614 11610 11535 11658 11660
+ 11361 11395
+ 11366 11627
= 11662 11663
spec 11645 11321 11646
spec 11664 11350 11665
subst 11609 11611 11536 11661 11666
refl 11605
law 11668
subst 11608 11604 11536 11667 11669
+ 11362 1
+ 11358 11627
= 11671 11672
+ 11568 5
+ 11674 1
= 11675 11569
all 11676
spec 23 11337 2585
spec 11677 11340 11678
spec 11673 11351 11679
subst 11532 11605 11537 11670 11680
subst 11532 11537 11461 11603 11681
refl 11528
law 11683
subst 11531 11527 11461 11682 11684
+ 11363 1
+ 11354 11671
= 11686 11687
+ 11491 5
+ 11689 1
= 11690 11492
all 11691
spec 23 11334 2585
spec 11692 11341 11693
spec 11688 11351 11694
subst 11457 11528 11462 11685 11695
subst 11457 11462 11383 11526 11696
refl 11453
law 11698
subst 11456 11452 11383 11697 11699
+ 11364 1
+ 8747 11686
= 11701 11702
+ 11416 5
+ 11704 1
= 11705 11417
all 11706
spec 23 11331 2585
spec 11707 11342 11708
spec 11703 11351 11709
subst 11379 11453 11384 11700 11710
subst 11379 11384 11347 11451 11711
+ 11343 10669
+ 11364 10676
= 11714 11701
= 10676 1
+ 11321 11330
* 10478 11717
+ 11366 11374
* 10361 11719
= 11720 1
+ 11324 11328
+ 11717 11722
+ 11368 11371
+ 11719 11724
= 11725 1
+ 11330 11722
+ 11321 11727
+ 11374 11724
+ 11366 11729
= 11730 11395
= 11729 1
+ 11330 11328
+ 11324 11733
+ 11374 11371
+ 11368 11735
= 11736 11402
+ 1 11374
= 11411 11738
spec 15 11330 2585
spec 11739 11328 11740
refl 11734
law 11742
subst 11737 11733 11349 11741 11743
+ 11374 11402
+ 11368 11411
= 11745 11746
* 435 761
* 112 11748
* 17 11749
+ 11750 8
+ 11750 1
+ 5 11752
= 11751 11753
all 11754
spec 34 11330 2585
spec 11755 11324 11756
spec 11747 11328 11757
subst 11732 11734 11350 11744 11758
refl 11728
law 11760
subst 11731 11727 11350 11759 11761
+ 11719 1
+ 11366 11411
= 11763 11764
* 17 11322
+ 11766 5
+ 11767 1
+ 11766 8
= 11768 11769
all 11770
spec 23 11321 2585
spec 11771 11330 11772
spec 11765 11722 11773
subst 11726 11728 11351 11762 11774
* 51 11717
* 435 11717
+ 11776 11777
* 51 11719
* 583 11719
+ 11779 11780
= 11781 1
+ 11717 11777
+ 11719 11780
= 11784 11763
= 11780 1
* 435 11321
* 435 11330
+ 11787 11788
* 583 11366
* 583 11374
+ 11790 11791
= 11792 1
+ 11324 11788
+ 11368 11791
= 11795 11402
= 11791 1
* 435 11329
* 1 11798
* 583 11373
* 5 11800
= 11801 59
= 11800 1
* 435 10728
* 5 11804
* 583 11372
* 17 11806
= 11807 70
= 11806 1
* 11322 583
* 11338 1
* 127 5919
= 11811 11812
* 8779 1
* 435 59
= 11814 11815
all 11816
spec 86 112 2585
spec 11817 435 11818
spec 11813 583 11819
* 435 112
* 11821 583
* 583 127
* 11823 590
= 11824 9379
spec 8760 112 8761
refl 11822
law 11827
subst 11825 11821 11322 11826 11828
= 1 11824
* 11823 1
* 127 1
* 583 11832
= 11831 11833
spec 8795 112 8796
spec 11834 583 11835
subst 11830 11822 11804 11836 11828
subst 11809 11822 11810 11829 11837
subst 11809 11810 11326 11820 11838
refl 11805
law 11840
subst 11808 11804 11326 11839 11841
* 8766 10728
spec 8771 10728 8777
* 8779 10728
* 8781 11372
* 1 11372
= 11846 11847
refl 11845
law 11849
subst 11848 8779 8766 8784 11850
= 1 11846
spec 8791 10728 8797
subst 11852 11845 11798 11853 11850
subst 11803 11845 11843 11851 11854
subst 11803 11843 11805 11844 11855
subst 11803 11805 11327 11842 11856
refl 11799
law 11858
subst 11802 11798 11327 11857 11859
* 5434 11329
* 9399 1
* 5 5919
= 11862 11863
spec 86 1 2585
spec 85 435 11865
spec 11864 11329 11866
* 5859 11329
* 5435 11373
* 1 11373
= 11869 11870
spec 8760 1 8761
refl 11868
law 11873
subst 11871 5859 5434 11872 11874
= 1 11869
* 5435 1
* 583 59
= 11877 11878
spec 8795 1 8796
spec 11879 11329 11880
subst 11876 11868 11788 11881 11874
subst 11797 11868 11861 11875 11882
subst 11797 11861 11799 11867 11883
subst 11797 11799 11328 11860 11884
refl 11794
law 11886
subst 11796 11788 11328 11885 11887
+ 1 11791
= 11792 11889
= 11790 1
* 435 11320
* 1 11892
* 583 11365
* 5 11894
= 11895 59
= 11894 1
* 5 11821
* 17 11823
= 11899 70
refl 11898
law 11901
subst 11900 11821 11322 11826 11902
* 8766 112
spec 8771 112 8777
* 8779 112
* 8781 127
= 11907 5571
refl 11906
law 11909
subst 11908 8779 8766 8784 11910
= 1 11907
spec 8791 112 8797
subst 11912 11906 11892 11913 11910
subst 11897 11906 11904 11911 11914
subst 11897 11904 11898 11905 11915
subst 11897 11898 11323 11903 11916
refl 11893
law 11918
subst 11896 11892 11323 11917 11919
* 5434 11320
spec 11864 11320 11866
* 5859 11320
* 5435 11365
* 1 11365
= 11924 11925
refl 11923
law 11927
subst 11926 5859 5434 11872 11928
= 1 11924
spec 11879 11320 11880
subst 11930 11923 11787 11931 11928
subst 11891 11923 11921 11929 11932
subst 11891 11921 11893 11922 11933
subst 11891 11893 11324 11920 11934
refl 11789
law 11936
subst 11890 11787 11324 11935 11937
subst 11793 11794 11722 11888 11938
* 583 11395
+ 11790 5919
= 11940 11941
* 590 8
+ 5324 8734
= 11943 11944
all 11945
spec 74 435 2585
spec 11946 11321 11947
spec 11942 11330 11948
subst 11786 11789 11722 11939 11949
refl 11783
law 11951
subst 11785 11777 11722 11950 11952
+ 1 11780
= 11781 11954
= 11779 1
* 51 11321
* 51 11330
+ 11957 11958
* 51 11366
* 51 11374
+ 11960 11961
= 11962 1
+ 11321 11958
+ 11366 11961
= 11965 11395
spec 56 11330 2585
refl 11964
law 11968
subst 11966 11958 11330 11967 11969
+ 1 11961
= 11962 11971
spec 56 11321 2585
refl 11959
law 11974
subst 11972 11957 11321 11973 11975
subst 11963 11964 11717 11970 11976
* 51 11395
+ 11960 55
= 11978 11979
* 51 8
+ 233 55
= 11981 11982
all 11983
spec 74 51 2585
spec 11984 11321 11985
spec 11980 11330 11986
subst 11956 11959 11717 11977 11987
refl 11778
law 11989
subst 11955 11776 11717 11988 11990
subst 11782 11783 11723 11953 11991
spec 10872 11717 10873
subst 11721 11778 11723 11992 11993
subst 11721 11723 11351 11775 11994
* 10478 10668
* 10361 10675
= 11997 10870
= 10675 1
* 1 9399
+ 64 12000
* 12001 112
* 5 9401
+ 8751 12003
* 12004 127
= 12005 1
* 64 112
* 12000 112
+ 12007 12008
* 8751 127
* 12003 127
+ 12010 12011
= 12012 1
+ 11321 12008
+ 11366 12011
= 12015 11395
= 12011 1
* 9399 112
* 1 12018
* 9401 127
* 5 12020
= 12021 59
= 12020 1
* 5 8757
* 590 127
* 17 12025
= 12026 70
spec 9393 112 9394
refl 12024
law 12029
subst 12027 8757 10728 12028 12030
spec 9404 112 9405
subst 12023 12024 11329 12031 12032
refl 12019
law 12034
subst 12022 12018 11329 12033 12035
* 12003 1
* 5 9402
= 12037 12038
spec 85 9399 11865
spec 12039 112 12040
subst 12017 12019 11330 12036 12041
refl 12014
law 12043
subst 12016 12008 11330 12042 12044
+ 1 12011
= 12012 12046
* 8751 1
* 5 70
= 12048 12049
spec 85 5 11865
spec 12050 112 12051
refl 12009
law 12053
subst 12047 12007 11321 12052 12054
subst 12013 12014 11717 12045 12055
* 12004 1
+ 12048 12037
= 12057 12058
+ 8753 5
* 12060 1
+ 8813 59
= 12061 12062
all 12063
spec 80 64 2585
spec 12064 12000 12065
spec 12059 112 12066
subst 12006 12009 11717 12056 12067
= 10675 5571
= 10674 1
+ 5 9399
* 12071 1
+ 17 9401
* 12073 5
= 12074 1
+ 59 11862
* 9401 5
+ 69 12077
= 12078 1
+ 64 11862
+ 8751 12077
+ 8751 1
= 12081 12082
= 12077 1
* 5 5323
* 5 590
* 17 12086
= 12087 1
* 64 583
spec 12050 583 12051
* 69 590
= 12091 9379
* 1 17
= 70 12093
spec 66 5 2585
spec 12094 1 12095
refl 2713
law 12097
subst 12092 59 64 12096 12098
= 1 12091
spec 8775 1 8776
spec 84 583 12101
subst 12100 2713 12085 12102 12098
subst 12088 2713 12089 12099 12103
subst 12088 12089 12000 12090 12104
* 17 5324
= 12106 70
spec 9393 1 9394
refl 11863
law 12109
subst 12107 5919 5323 12108 12110
spec 9404 1 9405
subst 12084 11863 12085 12111 12112
subst 12084 12085 12000 12105 12113
refl 12080
law 12115
subst 12083 11862 12000 12114 12116
+ 1 12077
= 12078 12118
refl 12076
law 12120
subst 12119 59 64 12096 12121
subst 12079 12080 12001 12117 12122
* 12073 1
+ 70 9402
= 12124 12125
* 135 1
+ 324 59
= 12127 12128
all 12129
spec 80 5 2585
spec 12130 9399 12131
spec 12126 1 12132
subst 12075 12076 12001 12123 12133
= 10674 64
= 5770 1
* 10361 5
* 10432 17
= 12138 1
+ 233 5435
+ 10704 9408
= 12141 1
+ 5 5435
+ 17 9408
= 12144 25
refl 12143
law 12146
subst 12145 5435 9399 9411 12147
+ 1 9408
= 12141 12149
spec 56 5 2585
refl 12140
law 12152
subst 12150 233 5 12151 12153
subst 12142 12143 12071 12148 12154
spec 10906 5 10907
subst 12139 12140 12071 12155 12156
= 5770 12093
refl 973
law 12159
subst 12158 844 10361 10469 12160
subst 12136 12137 12071 12157 12161
refl 10667
law 12163
subst 12135 973 12071 12162 12164
subst 12070 12072 12001 12134 12165
subst 12069 10667 12001 12166 11315
subst 11999 12002 11717 12068 12167
refl 11996
law 12169
subst 11998 10668 11717 12168 12170
* 1 10675
= 10676 12172
refl 10669
law 12174
subst 12173 634 10478 10527 12175
subst 11716 11996 11718 12171 12176
subst 11716 11718 11351 11995 12177
refl 11713
law 12179
subst 11715 10669 11351 12178 12180
+ 1 10676
= 10677 12182
= 10673 1
+ 11331 11334
* 10361 12185
+ 8747 11354
* 10432 12187
= 12188 1
+ 12185 11341
+ 12187 1
+ 8747 11487
= 12191 12192
spec 11707 11334 11708
spec 12193 11341 12194
* 51 12185
* 583 12185
+ 12196 12197
* 51 12187
* 590 12187
+ 12199 12200
= 12201 1
+ 12185 12197
+ 12187 12200
= 12204 12191
= 12200 1
+ 11340 11337
spec 11629 11337 11630
* 583 11331
* 583 11334
+ 12209 12210
* 590 8747
* 590 11354
+ 12212 12213
= 12214 1
+ 11340 12210
+ 11361 12213
= 12217 11627
= 12213 1
* 583 11333
* 1 12220
* 590 11353
* 5 12222
= 12223 59
= 12222 1
* 583 11332
* 5 12226
* 590 11325
* 17 12228
= 12229 70
= 12228 1
* 583 435
* 127 12232
* 590 583
* 435 12234
= 12235 5859
spec 9393 435 9394
refl 12233
law 12238
subst 12236 12232 11325 12237 12239
* 11338 435
* 11359 1
* 435 8734
= 12242 12243
all 11879
spec 86 127 2585
spec 12245 583 12246
spec 12244 435 12247
* 11823 435
* 590 435
* 12250 583
= 12251 5323
spec 9393 127 9394
refl 12249
law 12254
subst 12252 11823 11338 12253 12255
= 1 12251
* 12250 1
* 590 5859
= 12258 12259
spec 9422 127 9423
spec 12260 435 12261
subst 12257 12249 12226 12262 12255
subst 12231 12249 12241 12256 12263
subst 12231 12241 12233 12248 12264
subst 12231 12233 11335 12240 12265
refl 12227
law 12267
subst 12230 12226 11335 12266 12268
* 9399 11332
spec 9404 11332 9405
* 5435 11332
* 9408 11325
* 1 11325
= 12273 12274
refl 12272
law 12276
subst 12275 5435 9399 9411 12277
= 1 12273
spec 9418 11332 9424
subst 12279 12272 12220 12280 12277
subst 12225 12272 12270 12278 12281
subst 12225 12270 12227 12271 12282
subst 12225 12227 11336 12269 12283
refl 12221
law 12285
subst 12224 12220 11336 12284 12286
* 5323 11333
* 12086 1
* 5 8734
= 12289 12290
spec 85 583 11865
spec 12291 11333 12292
* 5919 11333
* 5324 11353
* 1 11353
= 12295 12296
refl 12294
law 12298
subst 12297 5919 5323 12108 12299
= 1 12295
spec 9422 1 9423
spec 8794 11333 12302
subst 12301 12294 12210 12303 12299
subst 12219 12294 12288 12300 12304
subst 12219 12288 12221 12293 12305
subst 12219 12221 11337 12287 12306
refl 12216
law 12308
subst 12218 12210 11337 12307 12309
+ 1 12213
= 12214 12311
= 12212 1
* 583 5858
* 1 12314
* 590 8746
* 5 12316
= 12317 59
= 12316 1
* 5 11823
* 17 12250
= 12321 70
refl 12320
law 12323
subst 12322 11823 11338 12253 12324
* 9399 127
spec 9404 127 9405
* 5435 127
* 9408 435
= 12329 5434
refl 12328
law 12331
subst 12330 5435 9399 9411 12332
= 1 12329
spec 9418 127 9424
subst 12334 12328 12314 12335 12332
subst 12319 12328 12326 12333 12336
subst 12319 12326 12320 12327 12337
subst 12319 12320 11339 12325 12338
refl 12315
law 12340
subst 12318 12314 11339 12339 12341
* 5323 5858
spec 12291 5858 12292
* 5919 5858
* 5324 8746
* 1 8746
= 12346 12347
refl 12345
law 12349
subst 12348 5919 5323 12108 12350
= 1 12346
spec 8794 5858 12302
subst 12352 12345 12209 12353 12350
subst 12313 12345 12343 12351 12354
subst 12313 12343 12315 12344 12355
subst 12313 12315 11340 12342 12356
refl 12211
law 12358
subst 12312 12209 11340 12357 12359
subst 12215 12216 12207 12310 12360
* 590 11413
+ 12212 8734
= 12362 12363
* 761 8
* 761 1
+ 5236 12366
= 12365 12367
all 12368
spec 74 583 2585
spec 12369 11331 12370
spec 12364 11334 12371
subst 12206 12211 12207 12361 12372
subst 12206 12207 11341 12208 12373
refl 12203
law 12375
subst 12205 12197 11341 12374 12376
+ 1 12200
= 12201 12378
= 12199 1
* 51 11331
* 51 11334
+ 12381 12382
* 51 8747
* 51 11354
+ 12384 12385
= 12386 1
+ 11331 12382
+ 8747 12385
= 12389 11413
spec 56 11334 2585
refl 12388
law 12392
subst 12390 12382 11334 12391 12393
+ 1 12385
= 12386 12395
spec 56 11331 2585
refl 12383
law 12398
subst 12396 12381 11331 12397 12399
subst 12387 12388 12185 12394 12400
* 51 11413
+ 12384 55
= 12402 12403
spec 11984 11331 11985
spec 12404 11334 12405
subst 12380 12383 12185 12401 12406
refl 12198
law 12408
subst 12379 12196 12185 12407 12409
subst 12202 12203 12190 12377 12410
spec 10906 12185 10907
subst 12189 12198 12190 12411 12412
subst 12189 12190 11343 12195 12413
* 10361 10665
* 10432 10672
= 12416 10904
= 10672 1
* 1 8766
+ 64 12419
* 12420 127
+ 8751 9375
* 12422 435
= 12423 1
* 64 127
* 12419 127
+ 12425 12426
* 9375 435
+ 8812 12428
= 12429 1
+ 11331 12426
+ 8747 12428
= 12432 11413
= 12428 1
* 8766 127
* 1 12435
* 8768 435
* 5 12437
= 12438 59
= 12437 1
* 435 127
* 5 12441
* 17 12232
= 12443 70
spec 8760 127 8761
refl 12442
law 12446
subst 12444 12441 11332 12445 12447
spec 8771 127 8777
subst 12440 12442 11333 12448 12449
refl 12436
law 12451
subst 12439 12435 11333 12450 12452
* 9375 1
* 5 8769
= 12454 12455
spec 85 8766 11865
spec 12456 127 12457
subst 12434 12436 11334 12453 12458
refl 12431
law 12460
subst 12433 12426 11334 12459 12461
+ 1 12428
= 12429 12463
spec 12050 127 12051
refl 12427
law 12466
subst 12464 12425 11331 12465 12467
subst 12430 12431 12185 12462 12468
* 12422 1
+ 12048 12454
= 12470 12471
spec 12064 12419 12065
spec 12472 127 12473
subst 12424 12427 12185 12469 12474
= 10672 5434
= 10671 1
+ 1 5434
* 5 12478
* 17 12071
= 12480 1
* 5 5434
+ 59 12482
* 17 9399
+ 69 12484
= 12485 1
+ 64 12482
+ 8751 12484
= 12488 12082
= 12484 1
* 64 435
spec 12050 435 12051
= 8738 5323
refl 1539
law 12494
subst 12493 59 64 12096 12495
= 1 8738
spec 84 435 12101
subst 12497 1539 12482 12498 12495
subst 12490 1539 12491 12496 12499
subst 12490 12491 12419 12492 12500
refl 12487
law 12502
subst 12489 12482 12419 12501 12503
+ 1 12484
= 12485 12505
refl 12483
law 12507
subst 12506 59 64 12096 12508
subst 12486 12487 12420 12504 12509
* 112 8
+ 148 324
= 12511 12512
all 12513
spec 74 5 2585
spec 12514 1 12515
spec 72 5434 12516
subst 12481 12483 12420 12510 12517
= 10671 70
= 973 1
* 10478 1
= 12137 1
+ 55 5859
= 12140 1
+ 1 5859
= 12143 8
refl 12525
law 12527
subst 12526 5859 5434 11872 12528
+ 1 5435
= 12140 12530
spec 56 1 2585
refl 12523
law 12533
subst 12531 55 1 12532 12534
subst 12524 12525 12478 12529 12535
spec 10872 1 10873
subst 12522 12523 12478 12536 12537
= 973 64
refl 9707
law 12540
subst 12539 634 10478 10527 12541
subst 12520 12521 12478 12538 12542
refl 10664
law 12544
subst 12519 9707 12478 12543 12545
subst 12477 12479 12420 12518 12546
subst 12476 10664 12420 12547 11079
subst 12418 12421 12185 12475 12548
refl 12415
law 12550
subst 12417 10665 12185 12549 12551
* 1 10672
= 10673 12553
refl 10666
law 12555
subst 12554 844 10361 10469 12556
subst 12184 12415 12186 12552 12557
subst 12184 12186 11343 12414 12558
refl 10670
law 12560
subst 12183 10666 11343 12559 12561
subst 10678 11713 11352 12181 12562
subst 10678 11352 11347 11712 12563
subst 11348 10670 11347 12564 12561
* 5 11325
* 1 12566
+ 12567 12000
+ 12419 12568
+ 64 12569
+ 112 127
* 12570 12571
* 17 11355
* 5 12573
+ 12574 12003
+ 9375 12575
+ 8751 12576
+ 127 435
* 12577 12578
= 12579 1
+ 11321 11331
+ 12581 11382
+ 11366 8747
+ 12583 11387
= 12584 1
+ 12583 1
= 12586 11447
spec 11771 11331 11772
spec 12587 11382 12588
subst 12585 11392 11347 11445 12589
* 64 12571
* 12569 12571
+ 12591 12592
* 8751 12578
* 12576 12578
+ 12594 12595
= 12596 1
+ 12581 12592
+ 12583 12595
= 12599 12586
= 12595 1
+ 11324 11334
+ 12602 11459
+ 11368 11354
+ 12604 11464
= 12605 1
+ 12604 1
= 12607 11513
* 112 11359
* 17 12609
+ 12610 5
+ 12611 1
+ 12610 8
= 12612 12613
all 12614
spec 23 11324 2585
spec 12615 11334 12616
spec 12608 11459 12617
subst 12606 11476 11382 11511 12618
* 12419 12571
* 12568 12571
+ 12620 12621
* 9375 12578
* 12575 12578
+ 12623 12624
= 12625 1
+ 12602 12621
+ 12604 12624
= 12628 12607
= 12624 1
+ 11328 11337
+ 12631 11533
+ 11371 11358
+ 12633 11538
= 12634 1
+ 12633 1
= 12636 11581
* 435 11565
* 112 12638
* 17 12639
+ 12640 5
+ 12641 1
+ 12640 8
= 12642 12643
all 12644
spec 23 11328 2585
spec 12645 11337 12646
spec 12637 11533 12647
subst 12635 11557 11459 11579 12648
* 12567 12571
* 12000 12571
+ 12650 12651
* 12574 12578
* 12003 12578
+ 12653 12654
= 12655 1
+ 12631 12651
+ 12633 12654
= 12658 12636
= 12654 1
* 12000 127
+ 12008 12661
* 12003 435
+ 12011 12663
= 12664 1
+ 11330 12661
+ 11374 12663
= 12667 11411
= 12663 1
* 1 12326
* 9401 435
* 5 12671
= 12672 59
= 12671 1
subst 12674 12320 11339 12325 12327
refl 12670
law 12676
subst 12673 12326 11339 12675 12677
spec 12039 127 12040
subst 12669 12670 11340 12678 12679
refl 12666
law 12681
subst 12668 12661 11340 12680 12682
+ 1 12663
= 12664 12684
refl 12662
law 12686
subst 12685 12008 11330 12042 12687
subst 12665 12666 11533 12683 12688
* 12003 128
+ 12011 12037
= 12690 12691
* 112 761
* 17 12693
* 12694 8
* 12694 5
* 12694 1
+ 12696 12697
= 12695 12698
all 12699
spec 74 12000 2585
spec 12700 112 12701
spec 12692 127 12702
subst 12660 12662 11533 12689 12703
refl 12657
law 12705
subst 12659 12651 11533 12704 12706
+ 1 12654
= 12655 12708
= 12653 1
* 12567 112
* 12567 127
+ 12711 12712
* 12574 127
* 12574 435
+ 12714 12715
= 12716 1
+ 11328 12712
+ 11371 12715
= 12719 11409
= 12715 1
* 12566 127
* 1 12722
* 12573 435
* 5 12724
= 12725 59
= 12724 1
* 11325 127
* 5 12728
* 11355 435
* 17 12730
= 12731 70
= 12730 1
* 435 11338
* 583 11359
= 12735 1
* 11332 583
* 11325 1
* 435 5919
= 12738 12739
spec 12245 435 12246
spec 12740 583 12741
* 12441 583
* 12232 590
= 12744 9379
refl 12743
law 12746
subst 12745 12441 11332 12445 12747
= 1 12744
* 12232 1
* 583 5859
= 12750 12751
spec 8795 127 8796
spec 12752 583 12753
subst 12749 12743 12734 12754 12747
subst 12736 12743 12737 12748 12755
subst 12736 12737 11335 12742 12756
* 435 11823
* 583 12250
= 12759 5919
refl 12758
law 12761
subst 12760 11823 11338 12253 12762
* 11355 1
* 583 8734
= 12764 12765
spec 8795 583 8796
spec 12766 127 12767
subst 12733 12758 12734 12763 12768
subst 12733 12734 11335 12757 12769
refl 12729
law 12771
subst 12732 12728 11335 12770 12772
* 12573 1
* 17 12764
= 12774 12775
spec 8775 11325 8776
spec 12776 127 12777
subst 12727 12729 11336 12773 12778
refl 12723
law 12780
subst 12726 12722 11336 12779 12781
* 12574 1
* 5 12774
= 12783 12784
spec 85 12566 11865
spec 12785 127 12786
subst 12721 12723 11337 12782 12787
refl 12718
law 12789
subst 12720 12712 11337 12788 12790
+ 1 12715
= 12716 12792
= 12714 1
* 12566 112
* 1 12795
* 12573 127
* 5 12797
= 12798 59
= 12797 1
* 11325 112
* 5 12801
* 11355 127
* 17 12803
= 12804 70
= 12803 1
* 435 8757
* 583 12025
= 12808 5919
refl 12807
law 12810
subst 12809 8757 10728 12028 12811
spec 12766 112 12767
subst 12806 12807 11804 12812 12813
subst 12806 11804 11326 11839 12814
refl 12802
law 12816
subst 12805 12801 11326 12815 12817
spec 12776 112 12777
subst 12800 12802 11327 12818 12819
refl 12796
law 12821
subst 12799 12795 11327 12820 12822
spec 12785 112 12786
subst 12794 12796 11328 12823 12824
refl 12713
law 12826
subst 12793 12711 11328 12825 12827
subst 12717 12718 12631 12791 12828
* 12574 128
+ 12714 12783
= 12830 12831
* 112 11565
* 17 12833
* 12834 8
* 12834 5
* 12834 1
+ 12836 12837
= 12835 12838
all 12839
spec 74 12567 2585
spec 12840 112 12841
spec 12832 127 12842
subst 12710 12713 12631 12829 12843
refl 12652
law 12845
subst 12709 12650 12631 12844 12846
subst 12656 12657 12632 12707 12847
* 12575 1
+ 12783 12037
= 12849 12850
+ 12834 5
* 12852 1
+ 12837 59
= 12853 12854
all 12855
spec 80 12567 2585
spec 12856 12000 12857
spec 12851 12571 12858
subst 12630 12652 12632 12848 12859
subst 12630 12632 11459 12649 12860
refl 12627
law 12862
subst 12629 12621 11459 12861 12863
+ 1 12624
= 12625 12865
= 12623 1
* 12419 112
+ 12868 12426
* 9375 127
+ 12870 12428
= 12871 1
+ 11324 12426
+ 11368 12428
= 12874 11402
refl 12873
law 12876
subst 12875 12426 11334 12459 12877
= 12871 12463
= 12870 1
* 1 11904
* 8768 127
* 5 12882
= 12883 59
= 12882 1
subst 12885 11898 11323 11903 11905
refl 12881
law 12887
subst 12884 11904 11323 12886 12888
spec 12456 112 12457
subst 12880 12881 11324 12889 12890
refl 12869
law 12892
subst 12879 12868 11324 12891 12893
subst 12872 12873 12602 12878 12894
* 9375 128
+ 12870 12454
= 12896 12897
* 17 10797
* 12899 8
* 12899 5
* 12899 1
+ 12901 12902
= 12900 12903
all 12904
spec 74 12419 2585
spec 12905 112 12906
spec 12898 127 12907
subst 12867 12869 12602 12895 12908
refl 12622
law 12910
subst 12866 12620 12602 12909 12911
subst 12626 12627 12603 12864 12912
* 12576 1
+ 12454 12849
= 12914 12915
+ 12899 5
* 12917 1
+ 12902 59
= 12918 12919
all 12920
spec 80 12419 2585
spec 12921 12568 12922
spec 12916 12571 12923
subst 12601 12622 12603 12913 12924
subst 12601 12603 11382 12619 12925
refl 12598
law 12927
subst 12600 12592 11382 12926 12928
+ 1 12595
= 12596 12930
= 12594 1
+ 12007 12425
+ 12010 8812
= 12934 1
+ 11321 12425
+ 11366 8812
= 12937 11395
refl 12936
law 12939
subst 12938 12425 11331 12465 12940
+ 1 8812
= 12934 12942
refl 12933
law 12944
subst 12943 12007 11321 12052 12945
subst 12935 12936 12581 12941 12946
* 8751 128
+ 12010 12048
= 12948 12949
* 8753 8
* 8753 5
+ 12952 8813
= 12951 12953
all 12954
spec 74 64 2585
spec 12955 112 12956
spec 12950 127 12957
subst 12932 12933 12581 12947 12958
refl 12593
law 12960
subst 12931 12591 12581 12959 12961
subst 12597 12598 12582 12929 12962
* 12577 1
+ 12048 12914
= 12964 12965
spec 12064 12569 12065
spec 12966 12571 12967
subst 12580 12593 12582 12963 12968
subst 12580 12582 11347 12590 12969
* 12570 892
* 12577 1686
= 12972 12964
+ 1 435
= 2269 12974
spec 15 127 2585
spec 12975 112 12976
refl 12971
law 12978
subst 12973 892 12571 12977 12979
* 1 1686
= 10662 12981
= 10661 1
* 12071 12478
* 12073 12071
= 12985 1
+ 12420 12568
+ 12422 1
+ 9375 1
+ 8751 12989
= 12988 12990
+ 12060 1
+ 8753 8
= 12992 12993
all 12994
spec 23 64 2585
spec 12995 12419 12996
spec 12991 12568 12997
* 9399 12478
+ 12479 12999
* 9401 12071
+ 12480 13001
= 13002 1
+ 12420 12999
+ 12422 13001
= 13005 12988
= 13001 1
+ 12000 12567
+ 12003 1
+ 1 12003
= 13009 13010
spec 15 12000 2585
spec 13011 12567 13012
* 9399 5434
+ 11862 13014
* 9401 9399
+ 12077 13016
= 13017 1
+ 12000 13014
+ 12003 13016
= 13020 13009
= 13016 1
* 5 12274
* 5 11355
* 17 13024
= 13025 1
* 64 11325
spec 12050 11325 12051
* 59 11325
* 69 11355
* 1 11355
= 13030 13031
refl 13029
law 13033
subst 13032 59 64 12096 13034
= 1 13030
spec 84 11325 12101
subst 13036 13029 13023 13037 13034
subst 13026 13029 13027 13035 13038
subst 13026 13027 12567 13028 13039
* 583 5434
* 5 13041
* 590 9399
* 17 13043
= 13044 70
= 13043 1
* 1 12232
* 5 12234
= 13048 59
refl 13047
law 13050
subst 13049 12232 11325 12237 13051
* 5323 435
spec 12291 435 12292
* 5919 435
* 5324 583
= 13056 5323
refl 13055
law 13058
subst 13057 5919 5323 12108 13059
= 1 13056
spec 8794 435 12302
subst 13061 13055 13041 13062 13059
subst 13046 13055 13053 13060 13063
subst 13046 13053 13047 13054 13064
subst 13046 13047 12274 13052 13065
refl 13042
law 13067
subst 13045 13041 12274 13066 13068
spec 9404 5434 9405
subst 13022 13042 13023 13069 13070
subst 13022 13023 12567 13040 13071
refl 13019
law 13073
subst 13021 13014 12567 13072 13074
+ 1 13016
= 13017 13076
refl 13015
law 13078
subst 13077 11862 12000 12114 13079
subst 13018 13019 13008 13075 13080
* 9401 8
+ 12077 9402
= 13082 13083
* 12693 8
* 12693 5
* 12693 1
+ 13086 13087
= 13085 13088
all 13089
spec 74 9399 2585
spec 13090 1 13091
spec 13084 5434 13092
subst 13007 13015 13008 13081 13093
subst 13007 13008 12568 13013 13094
refl 13004
law 13096
subst 13006 12999 12568 13095 13097
+ 1 13001
= 13002 13099
refl 13000
law 13101
subst 13100 12479 12420 12518 13102
subst 13003 13004 12987 13098 13103
spec 12126 12478 12132
subst 12986 13000 12987 13104 13105
subst 12986 12987 12570 12998 13106
* 12071 9707
* 12073 973
= 13109 12124
refl 13108
law 13111
subst 13110 9707 12478 12543 13112
* 1 973
= 10661 13114
refl 9708
law 13116
subst 13115 973 12071 12162 13117
subst 12983 13108 12984 13113 13118
subst 12983 12984 12570 13107 13119
refl 9709
law 13121
subst 12982 9708 12570 13120 13122
subst 10663 12971 12572 12980 13123
subst 10663 12572 11347 12970 13124
subst 10663 11347 10670 12565 13125
subst 10663 10670 5770 11319 13126
mp 9710 10660 13127
mp 9706 2585 13128
intro 13129
gen 13130
mp 8630 8631 13131
intro 13132
dne 13133
mp 9675 2585 13134
intro 13135
gen 13136
mp 8630 8631 13137
intro 13138
dne 13139
mp 9643 2585 13140
intro 13141
gen 13142
mp 8630 8631 13143
intro 13144
dne 13145
intro 13146
intro 13147
intro 13148
gen 13149
gen 13150
gen 13151
gen 13152
gen 13153
mp 1724 9618 13154
intro 13155
mp 1211 2585 2585
intro 13157
intro 13158
mp 1213 2585 13159
intro 13160
dne 13161
spec 1106 112 2585
mp 1034 13163 2585
intro 13164
mp 1108 13162 13165
= 8743 112
= 8744 127
* 127 112
* 13169 590
= 13170 435
* 12441 761
= 13172 583
* 12232 794
= 13174 1
= 1 590
= 2642 1122
imp 13177 89
all 13178
imp 13179 89
+ 1127 794
= 17 13181
imp 13182 89
all 13183
imp 13184 89
imp 13185 89
imp 13180 13186
imp 13187 89
imp 13188 89
imp 1118 13189
imp 13190 89
imp 13191 89
imp 247 13192
imp 13193 89
imp 13194 89
all 13195
imp 13196 89
imp 13197 89
all 13198
imp 13199 89
= 3104 2687
imp 13201 89
all 13202
imp 13203 89
+ 2692 894
= 17 13205
imp 13206 89
all 13207
imp 13208 89
imp 13209 89
imp 13204 13210
imp 13211 89
imp 13212 89
imp 2685 13213
imp 13214 89
imp 13215 89
imp 247 13216
imp 13217 89
imp 13218 89
all 13219
imp 13220 89
imp 13221 89
all 13222
imp 13223 89
= 736 2687
imp 13225 89
all 13226
imp 13227 89
+ 2692 112
= 17 13229
imp 13230 89
all 13231
imp 13232 89
imp 13233 89
imp 13228 13234
imp 13235 89
imp 13236 89
imp 2685 13237
imp 13238 89
imp 13239 89
imp 247 13240
imp 13241 89
imp 13242 89
all 13243
imp 13244 89
imp 13245 89
all 13246
imp 13247 89
= 590 1
imp 13248 13249
imp 13224 13250
= 736 2445
imp 13252 89
all 13253
imp 13254 89
+ 2450 112
= 17 13256
imp 13257 89
all 13258
imp 13259 89
imp 13260 89
imp 13255 13261
imp 13262 89
imp 13263 89
imp 2443 13264
imp 13265 89
imp 13266 89
imp 247 13267
imp 13268 89
imp 13269 89
all 13270
imp 13271 89
imp 13272 89
all 13273
imp 13274 89
imp 13275 104
imp 2470 13276
all 13277
spec 1441 894 2585
spec 13278 583 13279
spec 13251 17 13280
mp 13200 13281 2585
mp 1147 13282 2585
refl 583
law 13284
subst 13176 583 17 13283 13285
* 5434 794
= 13287 112
= 1 583
= 5384 1159
imp 13290 89
all 13291
imp 13292 89
+ 1164 761
= 17 13294
imp 13295 89
all 13296
imp 13297 89
imp 13298 89
imp 13293 13299
imp 13300 89
imp 13301 89
imp 1155 13302
imp 13303 89
imp 13304 89
imp 247 13305
imp 13306 89
imp 13307 89
all 13308
imp 13309 89
imp 13310 89
all 13311
imp 13312 89
= 736 1122
imp 13314 89
all 13315
imp 13316 89
+ 1127 112
= 17 13318
imp 13319 89
all 13320
imp 13321 89
imp 13322 89
imp 13317 13323
imp 13324 89
imp 13325 89
imp 1118 13326
imp 13327 89
imp 13328 89
imp 247 13329
imp 13330 89
imp 13331 89
all 13332
imp 13333 89
imp 13334 89
all 13335
imp 13336 89
= 583 1
imp 13337 13338
imp 13200 13339
imp 13248 104
imp 2712 13341
all 13342
spec 1441 794 2585
spec 13343 435 13344
spec 13340 5 13345
mp 13313 13346 2585
mp 1184 13347 2585
refl 435
law 13349
subst 13289 435 5 13348 13350
* 70 794
= 13352 112
= 1 435
= 435 1
imp 10564 13355
imp 5492 13356
= 736 1159
imp 13358 89
all 13359
imp 13360 89
+ 1164 112
= 17 13362
imp 13363 89
all 13364
imp 13365 89
imp 13366 89
imp 13361 13367
imp 13368 89
imp 13369 89
imp 1155 13370
imp 13371 89
imp 13372 89
imp 247 13373
imp 13374 89
imp 13375 89
all 13376
imp 13377 89
imp 13378 89
all 13379
imp 13380 89
imp 13381 104
imp 1184 13382
all 13383
spec 1441 590 2585
spec 13384 127 13385
spec 13357 1 13386
mp 5627 13387 2585
imp 582 286
all 13389
all 13390
* 369 5
s 13392
= 633 13393
imp 13394 89
all 13395
imp 13396 89
* 1 13393
+ 13398 127
= 17 13399
imp 13400 89
all 13401
imp 13402 89
imp 13403 89
imp 13397 13404
imp 13405 89
imp 13406 89
imp 13391 13407
imp 13408 89
imp 13409 89
imp 247 13410
imp 13411 89
imp 13412 89
all 13413
imp 13414 89
imp 13415 89
all 13416
imp 13417 89
+ 794 590
= 1109 13419
+ 1 127
+ 1 761
= 13421 13422
= 127 761
imp 13423 13424
= 12974 13
= 435 5
imp 13426 13427
all 13428
spec 46 112 2585
spec 13429 590 13430
spec 13425 794 13431
+ 894 127
= 13433 1
+ 894 761
= 1 13435
refl 13419
law 13437
subst 13436 13419 894 2585 13438
subst 13434 894 13419 13439 2585
mp 13420 13432 13440
subst 13418 112 590 13441 2585
mp 8675 13388 13442
refl 127
law 13444
subst 13354 127 1 13443 13445
subst 13353 1 127 13446 2585
subst 13288 5 435 13351 13447
subst 13175 17 583 13286 13448
intro 13449
mp 1186 2585 2585
intro 13451
intro 13452
mp 1188 2585 13453
intro 13454
dne 13455
mp 1186 13450 13456
intro 13457
mp 999 2585 2585
intro 13459
intro 13460
mp 1188 2585 13461
intro 13462
dne 13463
mp 999 13458 13464
intro 13465
mp 1189 2585 2585
intro 13467
intro 13468
mp 1191 2585 13469
intro 13470
dne 13471
mp 1189 13466 13472
intro 13473
mp 1184 2585 2585
intro 13475
intro 13476
mp 1191 2585 13477
intro 13478
dne 13479
mp 1184 13474 13480
intro 13481
mp 1192 2585 2585
intro 13483
intro 13484
mp 1194 2585 13485
intro 13486
dne 13487
mp 1192 13482 13488
intro 13489
mp 1147 2585 2585
intro 13491
intro 13492
mp 1194 2585 13493
intro 13494
dne 13495
mp 1147 13490 13496
intro 13497
mp 1195 2585 2585
intro 13499
intro 13500
mp 1197 2585 13501
intro 13502
dne 13503
mp 1195 13498 13504
intro 13505
mp 1110 2585 2585
intro 13507
intro 13508
mp 1197 2585 13509
intro 13510
dne 13511
mp 1110 13506 13512
intro 13513
mp 1198 13514 2585
mp 13173 2585 13515
intro 13516
gen 13517
mp 1200 2585 13518
intro 13519
dne 13520
mp 13171 2585 13521
intro 13522
gen 13523
mp 1203 2585 13524
intro 13525
dne 13526
mp 13168 2585 13527
intro 13528
gen 13529
mp 1206 2585 13530
intro 13531
dne 13532
mp 13167 2585 13533
intro 13534
gen 13535
mp 1209 13166 13536
intro 13537
dne 13538
intro 13539
intro 13540
intro 13541
intro 13542
intro 13543
gen 13544
gen 13545
gen 13546
gen 13547
gen 13548
gen 13549
gen 13550
mp 1454 13156 13551
intro 13552
= 633 9527
imp 13554 89
all 13555
imp 13556 89
+ 9532 127
= 17 13558
imp 13559 89
all 13560
imp 13561 89
imp 13562 89
imp 13557 13563
imp 13564 89
imp 13565 89
imp 9525 13566
imp 13567 89
imp 13568 89
imp 247 13569
imp 13570 89
imp 13571 89
all 13572
imp 13573 89
imp 13574 89
all 13575
imp 13576 89
imp 9552 104
imp 13577 13578
all 13579
all 13580
imp 1441 13581
all 13582
imp 1341 104
imp 1282 13584
all 13585
all 13586
ind 1441
spec 1343 5 2585
mp 1282 13589 2585
subst 7954 51 1 9513 13590
intro 13591
intro 13592
gen 13593
gen 13594
mp 13587 13588 13595
= 17 374
imp 13597 89
imp 999 13598
imp 13599 89
imp 13600 89
all 13601
= 5 642
imp 13603 89
imp 8704 13604
imp 13605 89
imp 13606 89
all 13607
imp 13608 89
imp 3428 13609
spec 1412 17 2585
spec 13610 5 13611
mp 13577 13612 2585
= 17 642
imp 13614 89
imp 8704 13615
imp 13616 89
imp 13617 89
all 13618
= 633 3403
imp 13620 89
all 13621
imp 13622 89
+ 3408 127
= 17 13624
imp 13625 89
all 13626
imp 13627 89
imp 13628 89
imp 13623 13629
imp 13630 89
imp 13631 89
imp 3401 13632
imp 13633 89
imp 13634 89
imp 247 13635
imp 13636 89
imp 13637 89
all 13638
imp 13639 89
imp 13640 89
all 13641
imp 13642 89
= 736 2236
imp 13644 89
all 13645
imp 13646 89
+ 2241 112
= 17 13648
imp 13649 89
all 13650
imp 13651 89
imp 13652 89
imp 13647 13653
imp 13654 89
imp 13655 89
imp 2234 13656
imp 13657 89
imp 13658 89
imp 247 13659
imp 13660 89
imp 13661 89
all 13662
imp 13663 89
imp 13664 89
all 13665
imp 13666 89
= 5 9707
imp 13668 89
imp 8628 13669
imp 13670 89
imp 13671 89
all 13672
imp 13673 89
imp 13667 13674
spec 1412 112 2585
spec 13675 5 13676
mp 13643 13677 2585
= 10679 1
mp 13614 2585 2585
intro 13680
intro 13681
mp 13616 2585 13682
intro 13683
dne 13684
subst 7332 17 642 13685 7334
= 10679 9707
imp 8628 7954
imp 930 13688
imp 9002 104
imp 1820 13690
all 13691
spec 13692 5 2585
spec 13689 1 13693
= 112 639
imp 13695 89
imp 965 13696
mp 965 2585 2585
intro 13698
intro 13699
mp 13697 2585 13700
intro 13701
dne 13702
mp 965 13694 13703
mp 8704 2585 2585
intro 13705
intro 13706
mp 13616 2585 13707
intro 13708
dne 13709
mp 8704 13704 13710
refl 639
law 13712
subst 13687 5 1 13711 13713
subst 13679 642 17 13686 13714
mp 13695 2585 2585
intro 13716
intro 13717
mp 13697 2585 13718
intro 13719
dne 13720
subst 8742 639 17 13715 13721
mp 7304 2585 13722
intro 13723
gen 13724
mp 13619 13678 13725
intro 13726
dne 13727
mp 37 2585 13728
intro 13729
gen 13730
mp 13602 13613 13731
intro 13732
dne 13733
intro 13734
intro 13735
gen 13736
gen 13737
intro 13738
gen 13739
mp 13583 13596 13740
mp 1442 13553 13741
intro 13742
imp 13602 89
= 112 642
imp 13745 89
imp 8704 13746
imp 13747 89
imp 13748 89
all 13749
imp 13750 89
s 10679
= 7 13752
imp 13753 89
all 13754
imp 13755 89
* 1 13752
+ 13757 5
= 112 13758
imp 13759 89
all 13760
imp 13761 89
imp 13762 89
imp 13756 13763
imp 13764 89
imp 13765 89
all 13766
= 435 259
imp 13768 89
all 13769
imp 13770 89
imp 13771 89
imp 257 13772
imp 13773 89
imp 13774 89
all 13775
imp 13776 89
all 13777
spec 406 5 2585
spec 13778 1 13779
spec 404 112 13780
= 127 9707
imp 13782 89
imp 8628 13783
imp 13784 89
imp 13785 89
all 13786
imp 13787 89
spec 13786 1 2585
= 127 240
imp 13790 89
all 13791
imp 13792 89
imp 13793 89
imp 238 13794
imp 13795 89
= 583 259
imp 13797 89
all 13798
imp 13799 89
imp 13800 89
imp 257 13801
imp 13802 89
= 583 278
imp 13804 89
all 13805
imp 13806 89
imp 13807 89
imp 276 13808
imp 13809 89
imp 13803 13810
imp 969 13811
all 13812
all 13813
= 169 974
imp 13815 89
all 13816
imp 13817 89
+ 979 17
= 127 13819
imp 13820 89
all 13821
imp 13822 89
imp 13823 89
imp 13818 13824
imp 13825 89
imp 13826 89
imp 13814 13827
imp 13828 89
imp 13829 89
imp 13796 13830
imp 13831 89
imp 13832 89
all 13833
imp 13834 89
spec 8702 17 2585
s 10704
= 232 13837
imp 13838 89
all 13839
imp 13840 89
* 1 13837
+ 13842 51
= 112 13843
imp 13844 89
all 13845
imp 13846 89
imp 13847 89
imp 13841 13848
imp 13849 89
* 270 127
s 13851
= 269 13852
imp 13853 89
all 13854
imp 13855 89
* 1 13852
+ 13857 267
= 435 13858
imp 13859 89
all 13860
imp 13861 89
imp 13862 89
imp 13856 13863
imp 13864 89
imp 818 13865
imp 1372 13866
all 13867
all 13868
imp 13869 13766
imp 13870 89
imp 13871 89
imp 13850 13872
imp 13873 89
spec 13833 5 2585
mp 13850 2585 2585
= 7 455
imp 13877 89
all 13878
imp 13879 89
* 1 455
+ 13881 5
= 583 13882
imp 13883 89
all 13884
imp 13885 89
imp 13886 89
imp 13880 13887
imp 13888 89
+ 13393 1
* 6398 435
s 13891
= 13890 13892
imp 13893 89
all 13894
imp 13895 89
* 1 13892
+ 13897 13392
= 583 13898
imp 13899 89
all 13900
imp 13901 89
imp 13902 89
imp 13896 13903
imp 13904 89
imp 13889 13905
imp 7168 13906
* 270 583
s 13908
= 269 13909
imp 13910 89
all 13911
imp 13912 89
* 1 13909
+ 13914 267
= 590 13915
imp 13916 89
all 13917
imp 13918 89
imp 13919 89
imp 13913 13920
imp 13921 89
imp 599 13922
imp 2231 13923
all 13924
spec 13925 5 2585
spec 13907 1 13926
= 5657 938
imp 13928 89
all 13929
imp 13930 89
= 2648 5
imp 13932 89
all 13933
imp 13934 89
= 736 5
imp 13936 89
all 13937
imp 13938 89
imp 13935 13939
imp 7137 13940
imp 108 7313
imp 6643 13942
all 13943
spec 125 6 2585
spec 13944 583 13945
spec 13941 844 13946
mp 1372 13947 2585
spec 102 583 2585
mp 13931 13948 13949
mp 9522 13927 13950
mp 818 13951 2585
intro 13952
intro 13953
gen 13954
gen 13955
mp 13869 2585 13956
mp 13765 13957 2585
intro 13958
mp 13871 13876 13959
intro 13960
mp 13874 13875 13961
intro 13962
mp 13835 13836 13963
intro 13964
mp 8704 2585 13965
+ 1377 1
* 1643 17
s 13968
= 13967 13969
imp 13970 89
all 13971
imp 13972 89
* 1 13969
+ 13974 1376
= 112 13975
imp 13976 89
all 13977
imp 13978 89
imp 13979 89
imp 13973 13980
imp 13981 89
= 633 13969
imp 13983 89
all 13984
imp 13985 89
+ 13974 127
= 112 13987
imp 13988 89
all 13989
imp 13990 89
imp 13991 89
imp 13986 13992
imp 13993 89
* 2262 112
s 13995
= 902 13996
imp 13997 89
all 13998
imp 13999 89
* 1 13996
+ 14001 435
= 127 14002
imp 14003 89
all 14004
imp 14005 89
imp 14006 89
imp 14000 14007
imp 14008 89
= 7 13996
imp 14010 89
all 14011
imp 14012 89
+ 14001 5
= 127 14014
imp 14015 89
all 14016
imp 14017 89
imp 14018 89
imp 14013 14019
imp 14020 89
imp 14021 8742
imp 14009 14022
* 2121 127
s 14024
= 169 14025
imp 14026 89
all 14027
imp 14028 89
* 1 14025
+ 14030 17
= 435 14031
imp 14032 89
all 14033
imp 14034 89
imp 14035 89
imp 14029 14036
imp 14037 89
= 7 14025
imp 14039 89
all 14040
imp 14041 89
+ 14030 5
= 435 14043
imp 14044 89
all 14045
imp 14046 89
imp 14047 89
imp 14042 14048
imp 14049 89
imp 14050 104
imp 14038 14051
all 14052
= 169 455
imp 14054 89
all 14055
imp 14056 89
+ 13881 17
= 583 14058
imp 14059 89
all 14060
imp 14061 89
imp 14062 89
imp 14057 14063
imp 14064 89
imp 13889 104
imp 14065 14066
all 14067
all 14068
= 590 533
imp 14070 89
all 14071
imp 14072 89
imp 14073 89
imp 531 14074
imp 14075 89
= 590 688
imp 14077 89
all 14078
imp 14079 89
imp 14080 89
imp 687 14081
imp 14082 89
imp 14083 104
imp 14076 14084
all 14085
all 14086
all 14087
spec 701 17 2585
spec 14088 5 14089
spec 14069 632 14090
spec 14053 112 14091
spec 14023 642 14092
mp 13994 14093 2585
= 902 634
imp 14095 89
all 14096
imp 14097 89
= 2043 844
imp 14099 89
all 14100
imp 14101 89
s 10682
= 7 14103
imp 14104 89
all 14105
imp 14106 89
* 1 14103
+ 14108 5
= 127 14109
imp 14110 89
all 14111
imp 14112 89
imp 14113 89
imp 14107 14114
imp 14115 89
+ 974 1
= 14117 13996
imp 14118 89
all 14119
imp 14120 89
+ 14001 973
= 127 14122
imp 14123 89
all 14124
imp 14125 89
imp 14126 89
imp 14121 14127
imp 14128 89
imp 14116 14129
imp 14102 14130
imp 9522 13866
all 14132
spec 14133 127 2585
spec 14131 1 14134
spec 92 632 2585
mp 14098 14135 14136
mp 13765 14137 2585
mp 13982 14094 14138
mp 13745 13966 14139
intro 14140
mp 13748 13789 14141
intro 14142
mp 13788 2585 14143
intro 14144
gen 14145
mp 13767 13781 14146
intro 14147
dne 14148
intro 14149
mp 1356 2585 2585
intro 14151
intro 14152
mp 1358 2585 14153
intro 14154
dne 14155
mp 1356 14150 14156
intro 14157
mp 851 2585 2585
intro 14159
intro 14160
mp 1358 2585 14161
intro 14162
dne 14163
mp 851 14158 14164
intro 14165
mp 1359 2585 2585
intro 14167
intro 14168
mp 1361 2585 14169
intro 14170
dne 14171
mp 1359 14166 14172
intro 14173
mp 247 2585 2585
intro 14175
intro 14176
mp 1361 2585 14177
intro 14178
dne 14179
mp 247 14174 14180
intro 14181
mp 1362 14182 2585
mp 13751 2585 14183
intro 14184
gen 14185
mp 1364 2585 14186
intro 14187
dne 14188
mp 13744 2585 14189
intro 14190
gen 14191
mp 1367 2585 14192
intro 14193
dne 14194
intro 14195
gen 14196
gen 14197
mp 1413 13743 14198
intro 14199
= 5 51
= 17 51
= 633 13837
imp 14203 89
all 14204
imp 14205 89
+ 13842 127
= 112 14207
imp 14208 89
all 14209
imp 14210 89
imp 14211 89
imp 14206 14212
imp 14213 89
= 7 13837
imp 14215 89
all 14216
imp 14217 89
+ 13842 5
= 112 14219
imp 14220 89
all 14221
imp 14222 89
imp 14223 89
imp 14218 14224
imp 14225 89
imp 14226 7308
imp 14214 14227
s 10707
= 169 14229
imp 14230 89
all 14231
imp 14232 89
* 1 14229
+ 14234 17
= 127 14235
imp 14236 89
all 14237
imp 14238 89
imp 14239 89
imp 14233 14240
imp 14241 89
= 7 14229
imp 14243 89
all 14244
imp 14245 89
+ 14234 5
= 127 14247
imp 14248 89
all 14249
imp 14250 89
imp 14251 89
imp 14246 14252
imp 14253 89
imp 14254 104
imp 14242 14255
all 14256
= 583 533
imp 14258 89
all 14259
imp 14260 89
imp 14261 89
imp 531 14262
imp 14263 89
= 583 688
imp 14265 89
all 14266
imp 14267 89
imp 14268 89
imp 687 14269
imp 14270 89
imp 14271 104
imp 14264 14272
all 14273
all 14274
all 14275
spec 701 5 2585
spec 14276 1 14277
spec 699 0 14278
spec 14257 17 14279
spec 14228 51 14280
mp 1329 14281 2585
mp 247 14282 2585
intro 14283
mp 1329 2585 2585
intro 14285
intro 14286
mp 1331 2585 14287
intro 14288
dne 14289
mp 1329 14284 14290
intro 14291
mp 289 2585 2585
intro 14293
intro 14294
mp 1331 2585 14295
intro 14296
dne 14297
mp 289 14292 14298
intro 14299
mp 1332 2585 2585
intro 14301
intro 14302
mp 1334 2585 14303
intro 14304
dne 14305
mp 1332 14300 14306
intro 14307
mp 1334 2585 14177
intro 14309
dne 14310
mp 247 14308 14311
intro 14312
mp 1335 14313 2585
mp 14202 2585 14314
intro 14315
gen 14316
mp 1337 2585 14317
intro 14318
dne 14319
mp 14201 2585 14320
intro 14321
gen 14322
mp 1340 2585 14323
intro 14324
dne 14325
intro 14326
gen 14327
mp 1344 14200 14328
intro 14329
imp 204 89
spec 630 1 2585
spec 629 5 14332
mp 14331 14333 2585
mp 186 2585 14334
intro 14335
dne 14336
intro 14337
gen 14338
gen 14339
mp 1317 14330 14340
intro 14341
imp 251 1231
= 2 17
imp 14344 89
all 14345
imp 14346 89
= 1233 435
imp 930 1291
imp 14349 89
imp 14350 89
imp 14348 14351
imp 14352 89
imp 14353 89
all 14354
imp 14355 89
imp 14356 89
all 14357
imp 14358 89
imp 14359 89
all 14360
imp 14361 89
imp 14362 89
all 14363
imp 14364 89
imp 14347 14365
imp 14366 89
imp 14343 14367
imp 14368 89
* 55 51
= 14370 1
+ 0 5
= 14372 5
+ 0 17
= 14374 17
= 14370 5
= 736 0
imp 14377 89
all 14378
imp 14379 89
imp 14380 1231
= 2 112
imp 14382 89
all 14383
imp 14384 89
= 1233 583
imp 1070 1291
imp 14387 89
imp 14388 89
imp 14386 14389
imp 14390 89
imp 14391 89
all 14392
imp 14393 89
imp 14394 89
all 14395
imp 14396 89
imp 14397 89
all 14398
imp 14399 89
imp 14400 89
all 14401
imp 14402 89
imp 14385 14403
imp 14404 89
imp 14381 14405
imp 14406 89
imp 14376 14407
imp 1402 14408
imp 301 14409
imp 1437 14410
imp 14375 14411
= 1233 112
= 633 0
imp 14414 89
all 14415
imp 14416 89
imp 14417 1231
= 2 127
imp 14419 89
all 14420
imp 14421 89
= 1233 590
imp 1796 1291
imp 14424 89
imp 14425 89
imp 14423 14426
imp 14427 89
imp 14428 89
all 14429
imp 14430 89
imp 14431 89
all 14432
imp 14433 89
imp 14434 89
all 14435
imp 14436 89
imp 14437 89
all 14438
imp 14439 89
imp 14422 14440
imp 14441 89
imp 14418 14442
imp 14443 89
imp 1284 14444
imp 999 14445
imp 1282 14446
imp 8357 14447
imp 14413 14448
all 14449
+ 0 127
= 14451 127
= 902 0
imp 14453 89
all 14454
imp 14455 89
imp 14456 1231
= 2 435
imp 14458 89
all 14459
imp 14460 89
= 1233 761
imp 1503 1291
imp 14463 89
imp 14464 89
imp 14462 14465
imp 14466 89
imp 14467 89
all 14468
imp 14469 89
imp 14470 89
all 14471
imp 14472 89
imp 14473 89
all 14474
imp 14475 89
imp 14476 89
all 14477
imp 14478 89
imp 14461 14479
imp 14480 89
imp 14457 14481
imp 14482 89
imp 1284 14483
imp 8704 14484
imp 1282 14485
imp 1258 14486
imp 14452 14487
all 14488
all 14489
= 2043 0
imp 14491 89
all 14492
imp 14493 89
imp 14494 1231
= 2 583
imp 14496 89
all 14497
imp 14498 89
= 1233 794
imp 3876 1291
imp 14501 89
imp 14502 89
imp 14500 14503
imp 14504 89
imp 14505 89
all 14506
imp 14507 89
imp 14508 89
all 14509
imp 14510 89
imp 14511 89
all 14512
imp 14513 89
imp 14514 89
all 14515
imp 14516 89
imp 14499 14517
imp 14518 89
imp 14495 14519
imp 14520 89
imp 1284 14521
imp 999 14522
imp 1282 14523
imp 930 14524
imp 14348 14525
all 14526
all 14527
all 14528
= 1097 0
imp 14530 89
all 14531
imp 14532 89
imp 14533 1102
= 2 590
imp 14535 89
all 14536
imp 14537 89
= 1233 894
imp 1282 1190
imp 14540 89
imp 14541 89
imp 1147 14542
imp 14543 89
imp 14544 89
imp 14539 14545
imp 14546 89
imp 14547 89
all 14548
imp 14549 89
imp 14550 89
all 14551
imp 14552 89
imp 14553 89
all 14554
imp 14555 89
imp 14556 89
all 14557
imp 14558 89
imp 14538 14559
imp 14560 89
imp 14534 14561
imp 14562 89
imp 1096 14563
imp 999 14564
imp 1282 14565
imp 1070 14566
imp 14386 14567
all 14568
all 14569
all 14570
all 14571
spec 8572 0 8573
spec 14572 51 14573
spec 14529 5 14574
spec 14490 1 14575
spec 14450 51 14576
spec 14412 1 14577
spec 3 5 2585
mp 14373 14578 14579
mp 843 14580 2585
mp 301 14581 2585
mp 843 14582 2585
* 233 51
= 14584 1
= 14584 52
refl 14370
law 14587
subst 14586 55 1 12532 14588
subst 14585 52 1 8589 14589
mp 14371 14583 14590
mp 14369 2585 14591
intro 14592
gen 14593
mp 887 8285 14594
intro 14595
dne 14596
gen 14597
mp 1313 14342 14598
intro 14599
spec 181 583 2585
= 5657 5
imp 14602 89
all 14603
imp 14604 89
= 5384 5
imp 14606 89
all 14607
imp 14608 89
imp 14605 14609
imp 5655 14610
= 2642 17
imp 14612 89
all 14613
imp 14614 89
= 2642 5
imp 14616 89
all 14617
imp 14618 89
imp 108 14619
imp 14615 14620
all 14621
spec 125 844 2585
spec 14622 435 14623
spec 14611 583 14624
mp 1101 14625 2585
mp 1108 14626 13165
mp 8492 14601 14627
intro 14628
dne 14629
intro 14630
mp 1103 2585 14631
+ 761 583
= 14633 794
imp 9002 5521
imp 14635 89
imp 14636 89
imp 2335 14637
imp 14638 89
imp 14639 89
imp 3876 14640
imp 14641 89
imp 14642 89
imp 14634 14643
imp 14644 89
imp 14645 89
all 14646
imp 14647 89
imp 14648 89
all 14649
imp 14650 89
imp 14651 89
all 14652
imp 14653 89
spec 1208 112 2585
imp 10960 89
imp 8628 14656
imp 14657 89
imp 14658 89
imp 1538 14659
imp 14660 89
imp 14661 89
imp 2617 14662
imp 14663 89
imp 14664 89
imp 2593 14665
imp 14666 89
imp 14667 89
all 14668
imp 14669 89
imp 14670 89
all 14671
imp 14672 89
spec 14652 17 2585
= 6959 590
= 2043 1513
imp 14676 89
all 14677
imp 14678 89
+ 1518 583
= 17 14680
imp 14681 89
all 14682
imp 14683 89
imp 14684 89
imp 14679 14685
imp 14686 89
imp 14687 89
imp 1510 14688
imp 14689 89
imp 14690 89
imp 247 14691
imp 14692 89
imp 14693 89
all 14694
imp 14695 89
imp 14696 89
all 14697
imp 14698 89
imp 10952 89
imp 8704 14700
imp 14701 89
imp 14702 89
imp 1070 14703
imp 14704 89
imp 14705 89
imp 14699 14706
imp 14707 89
imp 14708 89
imp 14675 14709
imp 14710 89
imp 14711 89
all 14712
imp 14713 89
spec 14671 5 2585
spec 14712 1 2585
mp 1034 2585 2585
mp 1070 2585 2585
mp 1094 2585 2585
mp 1096 13459 2585
intro 14720
mp 1617 14719 14721
intro 14722
mp 1734 14718 14723
intro 14724
mp 1737 14717 14725
intro 14726
mp 1740 14716 14727
intro 14728
mp 14714 14715 14729
intro 14730
mp 14673 14674 14731
intro 14732
mp 14654 14655 14733
intro 14734
intro 14735
mp 1211 14632 14736
intro 14737
intro 14738
intro 14739
intro 14740
intro 14741
intro 14742
gen 14743
gen 14744
gen 14745
gen 14746
gen 14747
gen 14748
gen 14749
mp 1226 14600 14750
intro 14751
intro 6556
mp 891 2585 14753
spec 181 5 2585
imp 108 13939
imp 1731 14756
spec 13944 1 13945
spec 14757 5 14758
mp 186 14759 2585
mp 204 14760 2585
mp 8289 14755 14761
intro 14762
dne 14763
intro 14764
mp 1026 14754 14765
intro 14766
intro 14767
gen 14768
gen 14769
mp 1032 14752 14770
intro 14771
imp 1368 89
all 14773
imp 14774 89
imp 888 14775
all 14776
imp 1341 89
all 14778
imp 14779 89
ind 888
spec 14778 51 2585
mp 301 14782 2585
intro 14783
mp 14780 14781 14784
imp 9552 89
all 14786
imp 14787 89
spec 14786 58 2585
* 634 112
s 14790
+ 14791 1
= 14792 9527
imp 14793 89
all 14794
imp 14795 89
+ 9532 14790
= 17 14797
imp 14798 89
all 14799
imp 14800 89
imp 14801 89
imp 14796 14802
imp 14803 89
imp 14804 89
imp 9525 14805
imp 14806 89
imp 14807 89
imp 247 14808
imp 14809 89
imp 14810 89
all 14811
imp 14812 89
imp 14813 89
all 14814
imp 14815 89
imp 1402 14816
spec 884 5 2585
spec 14817 1 14818
mp 843 14819 2585
mp 882 14789 14820
intro 14821
mp 14788 2585 14822
intro 14823
gen 14824
mp 887 2585 14825
intro 14826
dne 14827
intro 14828
gen 14829
mp 14777 14785 14830
mp 889 14772 14831
intro 14832
* 634 127
s 14834
+ 14835 1
= 14836 9527
imp 14837 89
all 14838
imp 14839 89
+ 9532 14834
= 17 14841
imp 14842 89
all 14843
imp 14844 89
imp 14845 89
imp 14840 14846
imp 14847 89
imp 14848 89
imp 9525 14849
imp 14850 89
imp 14851 89
imp 247 14852
imp 14853 89
imp 14854 89
all 14855
imp 14856 89
imp 14857 89
all 14858
imp 14859 89
* 844 435
s 14861
+ 14862 1
= 14863 3403
imp 14864 89
all 14865
imp 14866 89
+ 3408 14861
= 17 14868
imp 14869 89
all 14870
imp 14871 89
imp 14872 89
imp 14867 14873
imp 14874 89
imp 14875 89
imp 3401 14876
imp 14877 89
imp 14878 89
imp 247 14879
imp 14880 89
imp 14881 89
all 14882
imp 14883 89
imp 14884 89
all 14885
imp 14886 89
= 7 452
imp 14888 89
all 14889
imp 14890 89
* 1 452
+ 14892 5
= 583 14893
imp 14894 89
all 14895
imp 14896 89
imp 14897 89
imp 14891 14898
imp 14899 89
imp 14900 266
imp 3398 14901
all 14902
all 14903
imp 14904 89
imp 14875 14905
imp 14906 89
imp 14907 89
all 14908
imp 14909 89
imp 14910 89
all 14911
imp 599 266
imp 2231 14913
all 14914
all 14915
imp 14916 89
imp 13655 14917
imp 14918 89
imp 14919 89
all 14920
imp 14921 89
imp 14922 89
all 14923
imp 14924 89
* 369 17
= 794 763
imp 14927 89
all 14928
imp 14929 89
imp 14930 89
imp 760 14931
imp 14932 89
imp 14933 266
imp 754 14934
all 14935
all 14936
imp 14937 89
imp 750 14938
imp 14939 89
imp 14940 89
all 14941
imp 14942 89
imp 14943 89
all 14944
imp 14945 89
all 14946
all 14947
spec 786 5 2585
spec 14948 1 14949
spec 784 369 14950
spec 14925 14926 14951
* 938 583
s 14953
+ 14954 1
= 14955 2236
imp 14956 89
all 14957
imp 14958 89
+ 2241 14953
= 17 14960
imp 14961 89
all 14962
imp 14963 89
imp 14964 89
imp 14959 14965
imp 14966 89
imp 14967 89
imp 2234 14968
imp 14969 89
imp 14970 89
imp 247 14971
imp 14972 89
imp 14973 89
all 14974
imp 14975 89
imp 14976 89
all 14977
imp 14978 89
* 903 590
s 14980
+ 14981 1
= 14982 2077
imp 14983 89
all 14984
imp 14985 89
+ 2082 14980
= 17 14987
imp 14988 89
all 14989
imp 14990 89
imp 14991 89
imp 14986 14992
imp 14993 89
imp 14994 89
imp 2074 14995
imp 14996 89
imp 14997 89
imp 247 14998
imp 14999 89
imp 15000 89
all 15001
imp 15002 89
imp 15003 89
all 15004
imp 15005 89
= 112 240
imp 15007 89
all 15008
imp 15009 89
imp 15010 89
imp 238 15011
imp 15012 89
= 435 278
imp 15014 89
all 15015
imp 15016 89
imp 15017 89
imp 276 15018
imp 15019 89
imp 13774 15020
imp 2231 15021
all 15022
all 15023
= 112 14960
imp 15025 89
all 15026
imp 15027 89
imp 15028 89
imp 14959 15029
imp 15030 89
imp 15031 89
imp 15024 15032
imp 15033 89
imp 15034 89
imp 15013 15035
imp 15036 89
imp 15037 89
all 15038
imp 15039 89
spec 15004 5 2585
spec 15038 1 2585
= 232 14229
imp 15043 89
all 15044
imp 15045 89
+ 14234 51
= 127 15047
imp 15048 89
all 15049
imp 15050 89
imp 15051 89
imp 15046 15052
imp 15053 89
= 302 844
imp 15055 89
all 15056
imp 15057 89
= 302 938
imp 15059 89
all 15060
imp 15061 89
* 51 127
s 15063
= 7 15064
imp 15065 89
all 15066
imp 15067 89
* 1 15064
+ 15069 5
= 435 15070
imp 15071 89
all 15072
imp 15073 89
imp 15074 89
imp 15068 15075
imp 15076 89
imp 15077 14226
imp 15062 15078
spec 14903 0 2585
spec 15079 51 15080
spec 306 435 2585
mp 15058 15081 15082
mp 15054 15083 2585
mp 247 2585 15084
= 5 590
imp 15086 89
* 270 435
s 15088
= 269 15089
imp 15090 89
all 15091
imp 15092 89
* 1 15089
+ 15094 267
= 583 15095
imp 15096 89
all 15097
imp 15098 89
imp 15099 89
imp 15093 15100
imp 15101 89
= 7224 903
imp 15103 89
all 15104
imp 15105 89
= 6399 1043
imp 15107 89
all 15108
imp 15109 89
* 6398 583
s 15111
= 7 15112
imp 15113 89
all 15114
imp 15115 89
* 1 15112
+ 15117 5
= 590 15118
imp 15119 89
all 15120
imp 15121 89
imp 15122 89
imp 15116 15123
imp 15124 89
* 6398 127
s 15126
= 7 15127
imp 15128 89
all 15129
imp 15130 89
* 1 15127
+ 15132 5
= 435 15133
imp 15134 89
all 15135
imp 15136 89
imp 15137 89
imp 15131 15138
imp 15139 89
imp 15125 15140
imp 15110 15141
imp 770 14900
imp 2071 15143
all 15144
spec 15145 6 2585
spec 15142 58 15146
= 6399 6
imp 15148 89
all 15149
imp 15150 89
imp 13939 15151
spec 175 6 2585
spec 15152 590 15153
mp 969 15154 2585
mp 15106 15147 15155
= 736 794
imp 15157 89
all 15158
imp 15159 89
* 369 583
s 15161
= 7 15162
imp 15163 89
all 15164
imp 15165 89
* 1 15162
+ 15167 5
= 590 15168
imp 15169 89
all 15170
imp 15171 89
imp 15172 89
imp 15166 15173
imp 15174 89
= 13890 15112
imp 15176 89
all 15177
imp 15178 89
+ 15117 13392
= 590 15180
imp 15181 89
all 15182
imp 15183 89
imp 15184 89
imp 15179 15185
imp 15186 89
imp 15175 15187
imp 15160 15188
* 270 590
s 15190
= 269 15191
imp 15192 89
all 15193
imp 15194 89
* 1 15191
+ 15196 267
= 761 15197
imp 15198 89
all 15199
imp 15200 89
imp 15201 89
imp 15195 15202
imp 15203 89
imp 770 15204
imp 898 15205
all 15206
spec 15207 5 2585
spec 15189 1 15208
mp 969 15209 2585
all 15145
imp 1917 804
all 15212
all 15213
= 736 1043
imp 15215 89
all 15216
imp 15217 89
imp 695 15175
imp 15218 15219
imp 15214 15220
* 168 794
s 15222
= 7 15223
imp 15224 89
all 15225
imp 15226 89
* 1 15223
+ 15228 5
= 894 15229
imp 15230 89
all 15231
imp 15232 89
imp 15233 89
imp 15227 15234
imp 15235 89
imp 15236 770
imp 1583 15237
all 15238
all 15239
imp 14900 770
imp 2071 15241
imp 15240 15242
all 15243
* 168 894
s 15245
= 7 15246
imp 15247 89
all 15248
imp 15249 89
* 1 15246
+ 15251 5
= 1035 15252
imp 15253 89
all 15254
imp 15255 89
imp 15256 89
imp 15250 15257
imp 15258 89
imp 15259 803
imp 582 15260
all 15261
all 15262
imp 599 803
imp 811 15264
imp 15263 15265
all 15266
all 15267
* 168 1035
s 15269
= 7 15270
imp 15271 89
all 15272
imp 15273 89
* 1 15270
+ 15275 5
= 1156 15276
imp 15277 89
all 15278
imp 15279 89
imp 15280 89
imp 15274 15281
imp 15282 89
= 894 592
imp 15284 89
all 15285
imp 15286 89
imp 15287 89
imp 589 15288
imp 15289 89
imp 15283 15290
imp 582 15291
all 15292
all 15293
= 761 714
imp 15295 89
all 15296
imp 15297 89
imp 15298 89
imp 712 15299
imp 15300 89
imp 15301 15236
imp 811 15302
imp 15294 15303
all 15304
all 15305
all 15306
* 168 1156
s 15308
= 7 15309
imp 15310 89
all 15311
imp 15312 89
* 1 15309
+ 15314 5
= 1119 15315
imp 15316 89
all 15317
imp 15318 89
imp 15319 89
imp 15313 15320
imp 15321 89
imp 15322 599
imp 582 15323
all 15324
all 15325
imp 818 15259
imp 811 15327
imp 15326 15328
all 15329
all 15330
all 15331
all 15332
= 1148 796
imp 15334 89
all 15335
imp 15336 89
imp 15337 89
imp 793 15338
imp 15339 89
imp 15340 599
imp 582 15341
all 15342
all 15343
= 1156 592
imp 15345 89
all 15346
imp 15347 89
imp 15348 89
imp 589 15349
imp 15350 89
imp 818 15351
imp 811 15352
imp 15344 15353
all 15354
all 15355
all 15356
all 15357
all 15358
spec 827 435 2585
spec 15359 127 15360
spec 15333 112 15361
spec 15307 17 15362
spec 15268 938 15363
spec 15244 5 15364
spec 15221 1 15365
mp 15211 15366 2585
mp 3398 15367 2585
mp 266 15368 2585
mp 14900 15210 15369
mp 15102 15156 15370
intro 15371
= 25 761
imp 15373 89
all 15374
imp 15375 89
imp 7954 89
imp 15377 13939
imp 121 15378
spec 210 5 2585
spec 15379 590 15380
= 736 6
imp 15382 89
all 15383
imp 15384 89
imp 15385 121
spec 338 5 2585
spec 15386 590 15387
mp 3398 15388 2585
mp 15376 15381 15389
mp 15087 15390 2585
mp 969 15372 15391
mp 285 2585 15392
intro 15393
* 6 17
s 15395
+ 15396 1
s 6
* 15398 127
s 15399
= 15397 15400
imp 15401 89
all 15402
imp 15403 89
* 1 15400
+ 15405 15395
= 435 15406
imp 15407 89
all 15408
imp 15409 89
imp 15410 89
imp 15404 15411
imp 15412 89
subst 7844 5 590 2585 8102
+ 1045 1
* 1921 127
s 15416
= 15415 15417
imp 15418 89
all 15419
imp 15420 89
* 1 15417
+ 15422 1044
= 435 15423
imp 15424 89
all 15425
imp 15426 89
imp 15427 89
imp 15421 15428
imp 15429 89
= 7 9711
imp 15431 89
all 15432
imp 15433 89
* 1 9711
+ 15435 5
= 127 15436
imp 15437 89
all 15438
imp 15439 89
imp 15440 89
imp 15434 15441
imp 15442 89
= 1097 9711
imp 15444 89
all 15445
imp 15446 89
+ 15435 590
= 127 15448
imp 15449 89
all 15450
imp 15451 89
imp 15452 89
imp 15447 15453
imp 15454 89
= 5384 9737
imp 15456 89
all 15457
imp 15458 89
* 1 9737
+ 15460 761
= 435 15461
imp 15462 89
all 15463
imp 15464 89
imp 15465 89
imp 15459 15466
imp 15467 89
= 7 9737
imp 15469 89
all 15470
imp 15471 89
+ 15460 5
= 435 15473
imp 15474 89
all 15475
imp 15476 89
imp 15477 89
imp 15472 15478
imp 15479 89
imp 15480 13249
imp 15468 15481
= 169 9764
imp 15483 89
all 15484
imp 15485 89
* 1 9764
+ 15487 17
= 583 15488
imp 15489 89
all 15490
imp 15491 89
imp 15492 89
imp 15486 15493
imp 15494 89
= 7 9764
imp 15496 89
all 15497
imp 15498 89
+ 15487 5
= 583 15500
imp 15501 89
all 15502
imp 15503 89
imp 15504 89
imp 15499 15505
imp 15506 89
imp 15507 104
imp 15495 15508
all 15509
= 169 15162
imp 15511 89
all 15512
imp 15513 89
+ 15167 17
= 590 15515
imp 15516 89
all 15517
imp 15518 89
imp 15519 89
imp 15514 15520
imp 15521 89
imp 15175 104
imp 15522 15523
all 15524
all 15525
= 761 533
imp 15527 89
all 15528
imp 15529 89
imp 15530 89
imp 531 15531
imp 15532 89
= 761 688
imp 15534 89
all 15535
imp 15536 89
imp 15537 89
imp 687 15538
imp 15539 89
imp 15540 104
imp 15533 15541
all 15542
all 15543
all 15544
spec 701 112 2585
spec 15545 17 15546
spec 15526 590 15547
spec 15510 583 15548
spec 15482 1 15549
* 903 435
s 15551
= 1097 15552
imp 15553 89
all 15554
imp 15555 89
* 1 15552
+ 15557 590
= 583 15558
imp 15559 89
all 15560
imp 15561 89
imp 15562 89
imp 15556 15563
imp 15564 89
= 5384 903
imp 15566 89
all 15567
imp 15568 89
= 2642 1043
imp 15570 89
all 15571
imp 15572 89
* 1043 583
s 15574
= 7 15575
imp 15576 89
all 15577
imp 15578 89
* 1 15575
+ 15580 5
= 590 15581
imp 15582 89
all 15583
imp 15584 89
imp 15585 89
imp 15579 15586
imp 15587 89
imp 15588 15480
imp 15573 15589
spec 15145 590 2585
spec 15590 583 15591
spec 92 938 2585
mp 15569 15592 15593
mp 15565 15594 2585
mp 15455 15550 15595
= 169 496
imp 15597 89
all 15598
imp 15599 89
* 1 496
+ 15601 17
= 435 15602
imp 15603 89
all 15604
imp 15605 89
imp 15606 89
imp 15600 15607
imp 15608 89
subst 15609 5 590 2585 2585
mp 15443 15596 15610
subst 15430 583 1 15611 2585
subst 15413 590 5 15414 15612
mp 285 2585 15613
intro 15614
mp 15087 15394 15615
intro 15616
dne 15617
intro 15618
intro 15619
gen 15620
gen 15621
mp 3401 2585 15622
mp 14875 15623 2585
intro 15624
mp 14878 15085 15625
intro 15626
mp 14881 15042 15627
intro 15628
mp 15040 15041 15629
intro 15630
intro 15631
mp 14904 2585 2585
intro 15633
intro 15634
mp 14906 2585 15635
intro 15636
dne 15637
mp 14904 15632 15638
intro 15639
mp 14875 2585 2585
intro 15641
intro 15642
mp 14906 2585 15643
intro 15644
dne 15645
mp 14875 15640 15646
intro 15647
mp 14907 15648 2585
mp 15006 2585 15649
intro 15650
gen 15651
mp 14909 2585 15652
intro 15653
dne 15654
mp 14979 2585 15655
intro 15656
gen 15657
mp 14912 14952 15658
intro 15659
dne 15660
intro 15661
mp 750 2585 2585
intro 15663
intro 15664
mp 833 2585 15665
intro 15666
dne 15667
mp 750 15662 15668
intro 15669
mp 831 2585 2585
intro 15671
intro 15672
mp 833 2585 15673
intro 15674
dne 15675
mp 831 15670 15676
intro 15677
mp 834 2585 2585
intro 15679
intro 15680
mp 836 2585 15681
intro 15682
dne 15683
mp 834 15678 15684
intro 15685
mp 836 2585 14177
intro 15687
dne 15688
mp 247 15686 15689
intro 15690
mp 837 15691 2585
mp 14887 2585 15692
intro 15693
gen 15694
mp 839 2585 15695
intro 15696
dne 15697
mp 14860 2585 15698
intro 15699
gen 15700
mp 842 2585 15701
intro 15702
dne 15703
intro 15704
gen 15705
gen 15706
mp 885 14833 15707
intro 15708
* 369 590
s 15710
= 7 15711
imp 15712 89
all 15713
imp 15714 89
* 1 15711
+ 15716 5
= 761 15717
imp 15718 89
all 15719
imp 15720 89
imp 15721 89
imp 15715 15722
imp 15723 89
imp 15724 89
all 15725
imp 803 89
all 15727
imp 15728 89
= 894 259
imp 15730 89
all 15731
imp 15732 89
imp 15733 89
imp 257 15734
imp 15735 89
imp 15736 89
all 15737
imp 15738 89
all 15739
spec 406 583 2585
spec 15740 435 15741
spec 15729 5 15742
= 169 15711
imp 15744 89
all 15745
imp 15746 89
+ 15716 17
= 761 15748
imp 15749 89
all 15750
imp 15751 89
imp 15752 89
imp 15747 15753
imp 15754 89
* 632 761
s 15756
= 7 15757
imp 15758 89
all 15759
imp 15760 89
* 1 15757
+ 15762 5
= 794 15763
imp 15764 89
all 15765
imp 15766 89
imp 15767 89
imp 15761 15768
imp 15769 89
* 632 583
s 15771
= 169 15772
imp 15773 89
all 15774
imp 15775 89
* 1 15772
+ 15777 17
= 590 15778
imp 15779 89
all 15780
imp 15781 89
imp 15782 89
imp 15776 15783
imp 15784 89
= 7 15772
imp 15786 89
all 15787
imp 15788 89
+ 15777 5
= 590 15790
imp 15791 89
all 15792
imp 15793 89
imp 15794 89
imp 15789 15795
imp 15796 89
imp 15797 104
imp 15785 15798
* 634 590
s 15800
= 169 15801
imp 15802 89
all 15803
imp 15804 89
* 1 15801
+ 15806 17
= 761 15807
imp 15808 89
all 15809
imp 15810 89
imp 15811 89
imp 15805 15812
imp 15813 89
= 7 15801
imp 15815 89
all 15816
imp 15817 89
+ 15806 5
= 761 15819
imp 15820 89
all 15821
imp 15822 89
imp 15823 89
imp 15818 15824
imp 15825 89
imp 15826 104
imp 15814 15827
all 15828
* 369 761
s 15830
= 169 15831
imp 15832 89
all 15833
imp 15834 89
* 1 15831
+ 15836 17
= 794 15837
imp 15838 89
all 15839
imp 15840 89
imp 15841 89
imp 15835 15842
imp 15843 89
= 7 15831
imp 15845 89
all 15846
imp 15847 89
+ 15836 5
= 794 15849
imp 15850 89
all 15851
imp 15852 89
imp 15853 89
imp 15848 15854
imp 15855 89
imp 15856 104
imp 15844 15857
all 15858
all 15859
= 894 533
imp 15861 89
all 15862
imp 15863 89
imp 15864 89
imp 531 15865
imp 15866 89
= 894 688
imp 15868 89
all 15869
imp 15870 89
imp 15871 89
imp 687 15872
imp 15873 89
imp 15874 104
imp 15867 15875
all 15876
all 15877
all 15878
spec 701 435 2585
spec 15879 127 15880
spec 15860 17 15881
spec 15829 1 15882
spec 15799 5 15883
imp 15770 15797
imp 1577 15885
imp 754 15237
all 15887
spec 15888 17 2585
spec 15886 1 15889
mp 1911 15890 2585
mp 15724 15891 2585
mp 13889 15884 15892
mp 14065 15893 2585
subst 15770 1 5 15894 2585
mp 15755 2585 15895
intro 15896
gen 15897
mp 15726 15743 15898
intro 15899
dne 15900
intro 15901
intro 15902
intro 15903
gen 15904
gen 15905
gen 15906
gen 15907
gen 15908
gen 15909
gen 15910
mp 828 15709 15911
intro 15912
imp 434 354
imp 315 15914
all 15915
+ 435 17
+ 15917 1
= 15918 5
imp 15919 89
all 15920
imp 15921 89
imp 15922 89
imp 15916 15923
imp 15924 89
imp 15925 89
imp 315 15926
imp 15927 89
imp 15928 89
all 15929
+ 1771 1
= 15931 5
imp 15932 89
all 15933
imp 15934 89
imp 15935 89
imp 357 15936
imp 15937 89
imp 15938 89
imp 315 15939
imp 15940 89
imp 15941 89
all 15942
imp 15943 89
spec 367 113 2585
spec 15944 5 15945
imp 803 266
imp 1372 15947
all 15948
all 15949
imp 15950 89
imp 1425 15951
imp 15952 89
imp 15953 89
all 15954
imp 15955 89
imp 15956 89
all 15957
imp 15958 89
imp 770 721
imp 754 15960
all 15961
all 15962
imp 15963 89
all 15964
= 2269 5
imp 15966 89
all 15967
imp 15968 89
imp 7326 354
imp 315 15970
all 15971
= 1104 5
imp 15973 89
all 15974
imp 15975 89
imp 803 721
imp 1372 15977
all 15978
all 15979
imp 15980 89
all 15981
imp 15982 89
imp 15976 15983
imp 15972 15984
imp 315 15985
imp 15236 721
imp 582 15987
all 15988
all 15989
imp 15990 89
all 15991
imp 15992 89
imp 14605 15993
imp 357 15994
imp 315 15995
all 15996
= 1035 592
imp 15998 89
all 15999
imp 16000 89
imp 16001 89
imp 589 16002
imp 16003 89
imp 16004 721
imp 582 16005
all 16006
all 16007
imp 16008 89
all 16009
imp 16010 89
imp 13935 16011
imp 357 16012
imp 315 16013
all 16014
all 16015
spec 734 127 2585
spec 16016 112 16017
spec 15997 17 16018
spec 15986 1 16019
mp 315 16020 2585
mp 15916 16021 2585
= 2269 15917
imp 16023 89
all 16024
imp 16025 89
= 1104 1771
imp 16027 89
all 16028
imp 16029 89
imp 15935 15976
imp 16030 16031
= 5657 17
imp 16033 89
all 16034
imp 16035 89
imp 108 14605
imp 16036 16037
all 16038
spec 125 127 2585
spec 16039 10839 16040
spec 16032 1 16041
= 10839 10839
spec 16024 5 2585
refl 10839
law 16045
mp 16043 16044 16046
intro 16047
mp 16026 16042 16048
mp 15922 16049 2585
mp 15969 16022 16050
imp 15236 266
imp 969 16052
all 16053
all 16054
imp 16055 89
imp 8345 16056
imp 16057 89
imp 16058 89
all 16059
imp 16060 89
imp 16061 89
all 16062
imp 16063 89
= 633 14791
imp 16065 89
all 16066
imp 16067 89
* 1 14791
+ 16069 127
= 5 16070
imp 16071 89
all 16072
imp 16073 89
imp 16074 89
imp 16068 16075
imp 16076 89
= 127 14893
imp 16078 89
all 16079
imp 16080 89
imp 16081 89
imp 14891 16082
imp 16083 89
= 112 14893
imp 16085 89
all 16086
imp 16087 89
imp 16088 89
imp 14891 16089
imp 16090 89
imp 16084 16091
imp 1372 16092
all 16093
all 16094
imp 16095 89
imp 16077 16096
imp 16097 89
imp 16098 89
all 16099
imp 7326 487
imp 315 16101
all 16102
= 8 583
imp 16104 89
all 16105
imp 16106 89
imp 16107 568
imp 315 16108
all 16109
* 844 127
s 16111
= 169 16112
imp 16113 89
all 16114
imp 16115 89
* 1 16112
+ 16117 17
= 5 16118
imp 16119 89
all 16120
imp 16121 89
imp 16122 89
imp 16116 16123
imp 16124 89
= 435 592
imp 16126 89
all 16127
imp 16128 89
imp 16129 89
imp 589 16130
imp 16131 89
imp 16132 606
imp 969 16133
all 16134
all 16135
imp 16136 89
imp 16125 16137
imp 16138 89
imp 16139 89
all 16140
imp 16141 89
imp 350 16142
imp 16110 16143
imp 564 16144
imp 350 439
imp 315 16146
all 16147
= 5 14058
imp 16149 89
all 16150
imp 16151 89
imp 16152 89
imp 14057 16153
imp 16154 89
= 583 763
imp 16156 89
all 16157
imp 16158 89
imp 16159 89
imp 760 16160
imp 16161 89
= 112 763
imp 16163 89
all 16164
imp 16165 89
imp 16166 89
imp 760 16167
imp 16168 89
imp 16162 16169
imp 582 16170
all 16171
all 16172
imp 16173 89
imp 16155 16174
imp 16175 89
imp 16176 89
all 16177
imp 16178 89
imp 434 16179
imp 16148 16180
imp 430 16181
all 16182
spec 622 1 2585
spec 621 5 16184
spec 16183 112 16185
spec 16145 17 16186
mp 311 16187 2585
mp 16103 16188 2585
= 15931 17
imp 16190 89
all 16191
imp 16192 89
= 113 1771
imp 16194 89
all 16195
imp 16196 89
= 128 7476
imp 16198 89
all 16199
imp 16200 89
+ 7476 1
= 16202 5
imp 16203 89
all 16204
imp 16205 89
imp 16206 706
imp 16201 16207
= 2269 17
imp 16209 89
all 16210
imp 16211 89
imp 108 15969
imp 16212 16213
all 16214
spec 125 17 2585
spec 16215 15917 16216
spec 16208 5 16217
+ 17 435
= 16219 15917
spec 16195 435 2585
+ 1 112
= 113 16222
spec 15 17 2585
spec 16223 435 16224
mp 16220 16221 16225
intro 16226
mp 16197 16218 16227
mp 16193 16228 2585
mp 117 16189 16229
= 2043 940
imp 16231 89
all 16232
imp 16233 89
+ 945 583
= 17 16235
imp 16236 89
all 16237
imp 16238 89
imp 16239 89
imp 16234 16240
imp 16241 89
imp 15259 266
imp 934 16243
all 16244
all 16245
imp 16246 89
imp 16242 16247
imp 16248 89
imp 16249 89
all 16250
imp 16251 89
imp 16252 89
all 16253
imp 16254 89
spec 16253 1 2585
imp 803 16091
imp 1372 16257
all 16258
all 16259
imp 16260 89
imp 16077 16261
imp 16262 89
spec 16059 17 2585
mp 16077 2585 2585
= 435 15168
imp 16266 89
all 16267
imp 16268 89
imp 16269 89
imp 15166 16270
imp 16271 89
= 127 15168
imp 16273 89
all 16274
imp 16275 89
imp 16276 89
imp 15166 16277
imp 16278 89
imp 16272 16279
imp 7137 16280
= 435 763
imp 16282 89
all 16283
imp 16284 89
imp 16285 89
imp 760 16286
imp 16287 89
imp 16162 16288
imp 934 16289
all 16290
spec 16291 5 2585
spec 16281 1 16292
mp 1372 16293 2585
* 369 794
s 16295
= 7 16296
imp 16297 89
all 16298
imp 16299 89
* 1 16296
+ 16301 5
= 894 16302
imp 16303 89
all 16304
imp 16305 89
imp 16306 89
imp 16300 16307
imp 16308 89
imp 16309 16272
imp 7137 16310
imp 15259 16162
imp 934 16312
all 16313
spec 16314 5 2585
spec 16311 1 16315
mp 1372 16316 2585
mp 803 16317 2585
mp 16084 16294 16318
intro 16319
intro 16320
gen 16321
gen 16322
mp 16260 16265 16323
intro 16324
mp 16263 16264 16325
intro 16326
mp 16061 16256 16327
intro 16328
intro 16329
mp 16095 2585 2585
intro 16331
intro 16332
mp 16097 2585 16333
intro 16334
dne 16335
mp 16095 16330 16336
intro 16337
intro 16265
intro 16339
mp 16097 2585 16340
intro 16341
dne 16342
mp 16077 16338 16343
intro 16344
mp 16098 16345 2585
mp 16255 2585 16346
intro 16347
gen 16348
mp 16100 16230 16349
intro 16350
dne 16351
mp 16064 2585 16352
intro 16353
gen 16354
mp 15965 16051 16355
intro 16356
dne 16357
intro 16358
mp 15922 2585 2585
intro 16360
intro 16361
mp 15924 2585 16362
intro 16363
dne 16364
mp 15922 16359 16365
intro 16366
mp 15916 2585 2585
intro 16368
intro 16369
mp 15924 2585 16370
intro 16371
dne 16372
mp 15916 16367 16373
intro 16374
mp 15925 2585 2585
intro 16376
intro 16377
mp 15927 2585 16378
intro 16379
dne 16380
mp 15925 16375 16381
intro 16382
mp 315 2585 2585
intro 16384
intro 16385
mp 15927 2585 16386
intro 16387
dne 16388
mp 315 16383 16389
intro 16390
mp 15928 16391 2585
mp 15959 2585 16392
intro 16393
gen 16394
mp 15930 15946 16395
intro 16396
dne 16397
gen 16398
gen 16399
gen 16400
gen 16401
mp 787 15913 16402
intro 16403
= 169 127
imp 16405 89
all 16406
imp 16407 89
imp 770 16091
imp 16408 16409
all 16410
all 16411
imp 16412 89
all 16413
imp 16414 89
imp 350 16415
all 16416
spec 16416 5 2585
spec 92 5 2585
mp 8294 16418 16419
intro 16420
= 169 632
imp 16422 89
all 16423
imp 16424 89
imp 16425 16409
all 16426
all 16427
imp 16428 89
all 16429
imp 16430 89
imp 494 16431
imp 16416 16432
all 16433
imp 251 722
all 16435
all 16436
imp 16437 89
all 16438
imp 16439 89
imp 14347 16440
ind 16416
= 0 259
imp 16443 89
all 16444
imp 16445 89
imp 16446 89
imp 257 16447
imp 16448 89
imp 14900 16449
imp 251 16450
all 16451
all 16452
spec 16438 0 2585
imp 97 13939
imp 14380 16455
spec 13944 0 13945
spec 16456 5 16457
mp 251 16458 2585
spec 97 5 2585
mp 14347 16459 16460
mp 8289 14755 16461
intro 16462
dne 16463
intro 16464
intro 16465
gen 16466
gen 16467
mp 16453 16454 16468
intro 16469
intro 16470
mp 16441 16442 16471
mp 350 2585 2585
= 169 634
imp 16474 89
all 16475
imp 16476 89
imp 803 606
imp 16477 16478
all 16479
all 16480
imp 16481 89
all 16482
imp 16483 89
imp 15175 89
all 16485
imp 770 89
all 16487
imp 16488 89
= 794 259
imp 16490 89
all 16491
imp 16492 89
imp 16493 89
imp 257 16494
imp 16495 89
imp 16496 89
all 16497
imp 16498 89
all 16499
spec 406 435 2585
spec 16500 127 16501
spec 16489 5 16502
imp 15236 16169
imp 848 16504
all 16505
all 16506
imp 16507 89
all 16508
imp 16509 89
* 632 435
s 16511
= 169 16512
imp 16513 89
all 16514
imp 16515 89
* 1 16512
+ 16517 17
= 5 16518
imp 16519 89
all 16520
imp 16521 89
imp 16522 89
imp 16516 16523
imp 16524 89
imp 16288 16169
imp 754 16526
all 16527
all 16528
imp 16529 89
imp 16525 16530
imp 16531 89
imp 16532 89
all 16533
= 302 435
imp 16535 89
all 16536
imp 16537 89
= 59 583
imp 16539 89
all 16540
imp 16541 89
imp 7326 16542
imp 315 16543
all 16544
* 634 583
s 16546
= 169 16547
imp 16548 89
all 16549
imp 16550 89
* 1 16547
+ 16552 17
= 5 16553
imp 16554 89
all 16555
imp 16556 89
imp 16557 89
imp 16551 16558
imp 16559 89
= 583 796
imp 16561 89
all 16562
imp 16563 89
imp 16564 89
imp 793 16565
imp 16566 89
= 112 796
imp 16568 89
all 16569
imp 16570 89
imp 16571 89
imp 793 16572
imp 16573 89
imp 16567 16574
imp 1372 16575
all 16576
all 16577
imp 16578 89
imp 16560 16579
imp 16580 89
imp 16581 89
all 16582
imp 16583 89
imp 7326 16584
imp 16545 16585
imp 16538 16586
= 302 583
imp 16588 89
all 16589
imp 16590 89
= 59 590
imp 16592 89
all 16593
imp 16594 89
imp 350 16595
imp 315 16596
all 16597
= 5 15748
imp 16599 89
all 16600
imp 16601 89
imp 16602 89
imp 15747 16603
imp 16604 89
= 590 15229
imp 16606 89
all 16607
imp 16608 89
imp 16609 89
imp 15227 16610
imp 16611 89
= 112 15229
imp 16613 89
all 16614
imp 16615 89
imp 16616 89
imp 15227 16617
imp 16618 89
imp 16612 16619
imp 582 16620
all 16621
all 16622
imp 16623 89
imp 16605 16624
imp 16625 89
imp 16626 89
all 16627
imp 16628 89
imp 16107 16629
imp 16598 16630
imp 16591 16631
all 16632
= 761 592
imp 16634 89
all 16635
imp 16636 89
imp 16637 89
imp 589 16638
imp 16639 89
imp 16640 606
imp 582 16641
all 16642
all 16643
imp 16644 89
imp 578 16645
imp 16646 89
imp 16647 89
all 16648
imp 16649 89
imp 350 16650
imp 571 16651
imp 564 16652
all 16653
all 16654
spec 622 5 2585
spec 16655 112 16656
spec 16633 17 16657
spec 16587 1 16658
mp 430 16659 2585
= 8 590
imp 16661 89
all 16662
imp 16663 89
imp 16664 16542
imp 315 16665
spec 16666 1 2585
mp 315 16667 2585
imp 15969 108
imp 6681 16669
spec 124 112 2586
spec 16670 435 16671
mp 434 16672 2585
mp 6892 16673 2585
mp 16107 16668 16674
intro 16675
intro 16676
gen 16677
mp 442 16660 16678
= 5657 127
imp 16680 89
all 16681
imp 16682 89
imp 13935 108
imp 15376 16684
spec 124 583 2586
spec 16685 112 16686
* 632 590
s 16688
= 7 16689
imp 16690 89
all 16691
imp 16692 89
* 1 16689
+ 16694 5
= 761 16695
imp 16696 89
all 16697
imp 16698 89
imp 16699 89
imp 16693 16700
imp 16701 89
= 8 761
imp 16703 89
all 16704
imp 16705 89
imp 16702 16706
= 8 794
imp 16708 89
all 16709
imp 16710 89
imp 803 16711
all 16712
= 8 894
imp 16714 89
all 16715
imp 16716 89
imp 15736 16717
all 16718
all 16719
spec 627 583 2585
spec 16720 435 16721
spec 16713 17 16722
spec 16707 1 16723
mp 15175 16724 2585
mp 16664 16687 16725
mp 16683 16726 2585
mp 434 16679 16727
imp 15259 16574
imp 9522 16729
all 16730
all 16731
imp 16732 89
all 16733
imp 16734 89
spec 16733 1 2585
= 5 435
imp 16737 89
= 736 590
imp 16739 89
all 16740
imp 16741 89
= 583 15849
imp 16743 89
all 16744
imp 16745 89
imp 16746 89
imp 15848 16747
imp 16748 89
= 127 15849
imp 16750 89
all 16751
imp 16752 89
imp 16753 89
imp 15848 16754
imp 16755 89
imp 16749 16756
imp 16742 16757
= 435 15229
imp 16759 89
all 16760
imp 16761 89
imp 16762 89
imp 15227 16763
imp 16764 89
imp 16612 16765
imp 969 16766
all 16767
spec 16768 5 2585
spec 16758 1 16769
mp 754 16770 2585
* 369 894
s 16772
= 7 16773
imp 16774 89
all 16775
imp 16776 89
* 1 16773
+ 16778 5
= 1035 16779
imp 16780 89
all 16781
imp 16782 89
imp 16783 89
imp 16777 16784
imp 16785 89
imp 16786 16749
imp 16742 16787
imp 15283 16612
imp 969 16789
all 16790
spec 16791 5 2585
spec 16788 1 16792
mp 754 16793 2585
mp 15236 16794 2585
mp 16288 16771 16795
intro 16796
spec 15379 435 15380
spec 15386 435 15387
mp 848 16799 2585
mp 6752 16798 16800
mp 16738 16801 2585
mp 754 16797 16802
mp 16169 2585 16803
intro 16804
* 6 761
s 16806
= 169 16807
imp 16808 89
all 16809
imp 16810 89
* 1 16807
+ 16812 17
= 127 16813
imp 16814 89
all 16815
imp 16816 89
imp 16817 89
imp 16811 16818
imp 16819 89
subst 7844 5 435 2585 8102
* 844 794
s 16822
= 7 16823
imp 16824 89
all 16825
imp 16826 89
* 1 16823
+ 16828 5
= 894 16829
imp 16830 89
all 16831
imp 16832 89
imp 16833 89
imp 16827 16834
imp 16835 89
* 938 761
s 16837
= 7 16838
imp 16839 89
all 16840
imp 16841 89
* 1 16838
+ 16843 5
= 127 16844
imp 16845 89
all 16846
imp 16847 89
imp 16848 89
imp 16842 16849
imp 16850 89
= 633 16823
imp 16852 89
all 16853
imp 16854 89
+ 16828 127
= 894 16856
imp 16857 89
all 16858
imp 16859 89
imp 16860 89
imp 16855 16861
imp 16862 89
* 938 894
s 16864
= 902 16865
imp 16866 89
all 16867
imp 16868 89
* 1 16865
+ 16870 435
= 1035 16871
imp 16872 89
all 16873
imp 16874 89
imp 16875 89
imp 16869 16876
imp 16877 89
= 7 16865
imp 16879 89
all 16880
imp 16881 89
+ 16870 5
= 1035 16883
imp 16884 89
all 16885
imp 16886 89
imp 16887 89
imp 16882 16888
imp 16889 89
imp 16890 8742
imp 16878 16891
* 903 1035
s 16893
= 169 16894
imp 16895 89
all 16896
imp 16897 89
* 1 16894
+ 16899 17
= 1156 16900
imp 16901 89
all 16902
imp 16903 89
imp 16904 89
imp 16898 16905
imp 16906 89
= 7 16894
imp 16908 89
all 16909
imp 16910 89
+ 16899 5
= 1156 16912
imp 16913 89
all 16914
imp 16915 89
imp 16916 89
imp 16911 16917
imp 16918 89
imp 16919 104
imp 16907 16920
all 16921
* 369 1156
s 16923
= 169 16924
imp 16925 89
all 16926
imp 16927 89
* 1 16924
+ 16929 17
= 1119 16930
imp 16931 89
all 16932
imp 16933 89
imp 16934 89
imp 16928 16935
imp 16936 89
= 7 16924
imp 16938 89
all 16939
imp 16940 89
+ 16929 5
= 1119 16942
imp 16943 89
all 16944
imp 16945 89
imp 16946 89
imp 16941 16947
imp 16948 89
imp 16949 104
imp 16937 16950
all 16951
all 16952
= 1148 533
imp 16954 89
all 16955
imp 16956 89
imp 16957 89
imp 531 16958
imp 16959 89
= 1148 688
imp 16961 89
all 16962
imp 16963 89
imp 16964 89
imp 687 16965
imp 16966 89
imp 16967 104
imp 16960 16968
all 16969
all 16970
all 16971
spec 701 794 2585
spec 16972 761 16973
spec 16953 435 16974
spec 16922 112 16975
spec 16892 1 16976
mp 16863 16977 2585
mp 16836 16978 2585
subst 16851 112 1 16979 2585
intro 16980
* 6 894
s 16982
= 169 16983
imp 16984 89
all 16985
imp 16986 89
* 1 16983
+ 16988 17
= 1035 16989
imp 16990 89
all 16991
imp 16992 89
imp 16993 89
imp 16987 16994
imp 16995 89
subst 13289 435 5 16821 13350
subst 16996 5 435 16997 2585
mp 16836 16981 16998
subst 16820 435 5 16821 16999
mp 16169 2585 17000
intro 17001
mp 16738 16805 17002
intro 17003
dne 17004
intro 17005
intro 17006
gen 17007
gen 17008
mp 16507 16736 17009
intro 17010
intro 17011
mp 16529 2585 2585
intro 17013
intro 17014
mp 16531 2585 17015
intro 17016
dne 17017
mp 16529 17012 17018
intro 17019
mp 16525 2585 2585
intro 17021
intro 17022
mp 16531 2585 17023
intro 17024
dne 17025
mp 16525 17020 17026
intro 17027
mp 16532 17028 2585
mp 16735 2585 17029
intro 17030
gen 17031
mp 16534 16728 17032
intro 17033
dne 17034
mp 16510 2585 17035
intro 17036
gen 17037
mp 16486 16503 17038
intro 17039
dne 17040
mp 16484 2585 17041
intro 17042
gen 17043
mp 16414 16473 17044
intro 17045
dne 17046
intro 17047
spec 2584 17 2587
mp 102 17049 2589
mp 494 17050 2585
mp 350 17048 17051
intro 17052
intro 17053
gen 17054
mp 16434 16472 17055
mp 16417 16421 17056
intro 17057
intro 17058
intro 17059
gen 17060
gen 17061
gen 17062
gen 17063
mp 735 16404 17064
intro 17065
+ 541 5
= 17067 435
imp 17068 89
all 17069
imp 17070 89
imp 17071 89
imp 687 17072
imp 17073 89
+ 541 17
= 17075 435
imp 17076 89
all 17077
imp 17078 89
imp 17079 89
imp 531 17080
imp 17081 89
= 736 16512
imp 17083 89
all 17084
imp 17085 89
* 16512 1
+ 17087 112
= 17088 583
imp 17089 89
all 17090
imp 17091 89
imp 17092 89
imp 17086 17093
imp 17094 89
= 7 16512
imp 17096 89
all 17097
imp 17098 89
+ 17087 5
= 17100 583
imp 17101 89
all 17102
imp 17103 89
imp 17104 89
imp 17099 17105
imp 17106 89
imp 17107 7954
imp 17095 17108
* 16547 1
+ 17110 17
= 17111 590
imp 17112 89
all 17113
imp 17114 89
imp 17115 89
imp 16551 17116
imp 17117 89
= 7 16547
imp 17119 89
all 17120
imp 17121 89
+ 17110 5
= 17123 590
imp 17124 89
all 17125
imp 17126 89
imp 17127 89
imp 17122 17128
imp 17129 89
imp 17130 104
imp 17118 17131
all 17132
= 658 761
imp 17134 89
all 17135
imp 17136 89
imp 17137 89
imp 657 17138
imp 17139 89
= 375 761
imp 17141 89
all 17142
imp 17143 89
imp 17144 89
imp 373 17145
imp 17146 89
imp 17147 104
imp 17140 17148
all 17149
all 17150
spec 677 127 2585
spec 17151 252 17152
spec 17133 5 17153
spec 17109 1 17154
+ 16517 5
= 583 17156
imp 17157 89
all 17158
imp 17159 89
imp 17160 89
imp 17099 17161
imp 17162 89
imp 17163 17107
* 585 1
+ 17165 5
= 17166 590
imp 17167 89
all 17168
imp 17169 89
imp 17170 89
imp 589 17171
imp 17172 89
imp 599 17173
all 17174
= 761 259
imp 17176 89
all 17177
imp 17178 89
imp 17179 89
imp 257 17180
imp 17181 89
= 389 761
imp 17183 89
all 17184
imp 17185 89
imp 17186 89
imp 257 17187
imp 17188 89
imp 17182 17189
all 17190
all 17191
spec 682 127 2585
spec 17192 112 17193
spec 17175 17 17194
spec 17164 5 17195
mp 540 17196 2585
mp 17082 17155 17197
spec 17164 1 17195
mp 695 17199 2585
mp 17074 17198 17200
intro 17201
intro 17202
gen 17203
gen 17204
gen 17205
gen 17206
gen 17207
mp 702 17066 17208
intro 17209
mp 257 2585 2585
intro 17211
intro 17212
mp 265 2585 17213
intro 17214
dne 17215
mp 257 2585 17216
mp 263 2585 2585
intro 17218
intro 17219
mp 265 2585 17220
intro 17221
dne 17222
spec 17077 1 2585
* 499 5
+ 17225 17
= 17226 1
subst 13354 127 259 2585 13445
= 17226 42
= 541 532
spec 66 253 2585
spec 17230 1 17231
refl 389
law 17233
subst 17229 388 258 17232 17234
subst 17227 259 127 17228 17235
mp 390 17224 17236
intro 17237
mp 17079 2585 17238
intro 17239
gen 17240
mp 262 17223 17241
intro 17242
dne 17243
mp 393 17217 17244
intro 17245
intro 17246
gen 17247
gen 17248
gen 17249
gen 17250
mp 683 17210 17251
intro 17252
imp 644 89
all 17254
+ 639 17
= 640 17256
= 13421 16222
imp 17258 8632
spec 13429 17 13430
spec 17259 639 17260
+ 10679 127
= 17262 1
+ 9707 112
+ 10679 112
= 17264 17265
imp 350 7954
imp 121 17267
spec 214 5 2585
spec 17268 1 17269
= 736 634
imp 17271 89
all 17272
imp 17273 89
+ 1376 112
= 17275 583
+ 9707 127
= 17277 583
imp 17278 204
imp 17276 17279
imp 6957 17280
+ 973 127
= 17282 590
+ 6180 435
= 17284 590
imp 17285 204
imp 17283 17286
imp 7069 17287
all 17288
= 2043 903
imp 17290 89
all 17291
imp 17292 89
+ 939 435
= 17294 761
+ 6207 17
= 17296 761
imp 17297 204
imp 17295 17298
imp 17293 17299
all 17300
all 17301
+ 904 112
= 17303 794
* 903 1
+ 17305 17
= 17306 794
imp 17307 204
imp 17304 17308
imp 7775 17309
all 17310
all 17311
all 17312
= 640 894
= 643 894
imp 17315 204
imp 17314 17316
imp 638 17317
all 17318
all 17319
all 17320
all 17321
spec 652 435 2585
spec 17322 127 17323
spec 17313 17 17324
spec 17302 112 17325
spec 17289 1 17326
spec 17281 5 17327
mp 17274 17328 2585
mp 644 17329 2585
mp 641 17330 2585
mp 108 17270 17331
= 17262 583
= 17264 583
imp 17334 350
imp 17333 17335
imp 7474 17336
+ 973 435
= 17338 590
+ 6180 127
= 17340 590
imp 17341 204
imp 17339 17342
imp 7580 17343
all 17344
+ 939 583
= 17346 761
imp 17347 17298
imp 7673 17348
all 17349
all 17350
spec 17313 112 17324
spec 17351 17 17352
spec 17345 5 17353
spec 17337 1 17354
mp 638 17355 2585
mp 641 17356 2585
mp 644 17357 2585
mp 204 17332 17358
subst 7844 5 1 17359 8102
subst 6589 1 5 17360 6591
refl 17256
law 17362
subst 17266 5 1 17361 17363
= 1 17275
refl 643
law 17366
subst 17365 643 435 2585 17367
subst 13338 643 17256 17364 17368
subst 17263 435 17256 17369 2585
mp 17257 17261 17370
mp 7304 2585 17371
intro 17372
gen 17373
mp 17255 2585 17374
intro 17375
dne 17376
mp 37 2585 17377
intro 17378
gen 17379
mp 661 2585 17380
intro 17381
dne 17382
intro 17383
mp 669 2585 2585
intro 17385
intro 17386
mp 671 2585 17387
intro 17388
dne 17389
mp 669 17384 17390
intro 17391
mp 373 2585 2585
intro 17393
intro 17394
mp 671 2585 17395
intro 17396
dne 17397
mp 373 17392 17398
intro 17399
mp 672 17400 2585
intro 17401
mp 662 2585 2585
intro 17403
intro 17404
mp 664 2585 17405
intro 17406
dne 17407
mp 662 17402 17408
intro 17409
mp 657 2585 2585
intro 17411
intro 17412
mp 664 2585 17413
intro 17414
dne 17415
mp 657 17410 17416
intro 17417
mp 665 17418 2585
intro 17419
intro 17420
gen 17421
gen 17422
gen 17423
gen 17424
mp 678 17253 17425
intro 17426
s 17262
+ 17428 1
= 17429 17262
imp 17430 89
all 17431
imp 17432 89
spec 181 640 2585
+ 17275 1
= 17435 17262
imp 17436 89
all 17437
imp 17438 89
= 17429 17275
imp 17440 89
all 17441
imp 17442 89
+ 10682 435
s 17444
+ 17445 1
+ 5574 127
= 17446 17447
imp 17448 89
all 17449
imp 17450 89
+ 17447 1
= 17452 5
imp 17453 89
all 17454
imp 17455 89
= 17446 5
imp 17457 89
all 17458
imp 17459 89
imp 17456 17460
imp 17451 17461
* 938 127
+ 17463 583
s 17464
+ 17465 1
= 17466 17
imp 17467 89
all 17468
imp 17469 89
= 17466 5
imp 17471 89
all 17472
imp 17473 89
imp 108 17474
imp 17470 17475
all 17476
s 640
spec 125 17478 2585
spec 17477 643 17479
spec 17462 640 17480
+ 10679 634
+ 17482 1
= 17483 17275
imp 17484 89
all 17485
imp 17486 89
= 17429 17482
imp 17488 89
all 17489
imp 17490 89
+ 10682 844
= 17446 17492
imp 17493 89
all 17494
imp 17495 89
+ 17492 1
= 17497 5
imp 17498 89
all 17499
imp 17500 89
imp 17501 17460
imp 17496 17502
+ 639 632
spec 17477 17504 17479
spec 17503 643 17505
+ 10679 632
+ 17507 1
= 17508 17482
imp 17509 89
all 17510
imp 17511 89
= 17429 17507
imp 17513 89
all 17514
imp 17515 89
+ 10682 634
= 17446 17517
imp 17518 89
all 17519
imp 17520 89
+ 17517 1
= 17522 5
imp 17523 89
all 17524
imp 17525 89
imp 17526 17460
imp 17521 17527
+ 639 369
spec 17477 17529 17479
spec 17528 17504 17530
= 17478 17529
= 17428 1
imp 17533 17460
spec 110 17478 2585
spec 17534 17529 17535
= 1 17507
addS 639 112
law 17538
refl 17529
law 17540
subst 17537 17529 17478 17539 17541
mp 17532 17536 17542
mp 17516 17531 17543
+ 10679 1
= 17545 10679
imp 17546 89
all 17547
imp 17548 89
+ 10682 1
= 17550 10682
imp 17551 89
all 17552
imp 17553 89
+ 10682 5
= 17522 17555
imp 17556 89
all 17557
imp 17558 89
imp 7321 17559
imp 17554 17560
+ 17463 1
= 17562 17463
imp 17563 89
all 17564
imp 17565 89
+ 17463 17
+ 17567 1
+ 17463 5
= 17568 17569
imp 17570 89
all 17571
imp 17572 89
imp 108 17573
imp 17566 17574
all 17575
+ 15551 1
= 17577 112
imp 17578 89
all 17579
imp 17580 89
+ 15551 17
+ 17582 1
= 17583 135
imp 17584 89
all 17585
imp 17586 89
imp 108 17587
imp 17581 17588
all 17589
all 17590
spec 144 639 2585
spec 17591 639 17592
spec 17576 369 17593
spec 17561 632 17594
spec 92 639 2585
mp 17549 17595 17596
mp 638 17597 2585
mp 17512 17544 17598
mp 17491 17506 17599
+ 1376 1
= 17601 17275
imp 17602 89
all 17603
imp 17604 89
= 17483 1376
imp 17606 89
all 17607
imp 17608 89
= 17497 5574
imp 17610 89
all 17611
imp 17612 89
+ 5574 1
= 17614 5
imp 17615 89
all 17616
imp 17617 89
imp 17618 17501
imp 17613 17619
+ 17463 938
+ 17621 1
= 17622 17
imp 17623 89
all 17624
imp 17625 89
= 17622 5
imp 17627 89
all 17628
imp 17629 89
imp 108 17630
imp 17626 17631
all 17632
spec 125 17504 2585
spec 17633 642 17634
spec 17620 643 17635
* 634 168
+ 17637 1
= 17638 1376
imp 17639 89
all 17640
imp 17641 89
= 17483 17637
imp 17643 89
all 17644
imp 17645 89
* 844 369
= 17497 17647
imp 17648 89
all 17649
imp 17650 89
+ 17647 1
= 17652 5
imp 17653 89
all 17654
imp 17655 89
imp 17656 17501
imp 17651 17657
* 632 6
spec 17633 17659 17634
spec 17658 642 17660
= 17504 17659
= 17482 1
imp 17663 17501
spec 110 17504 2585
spec 17664 17659 17665
= 1 17637
mulS 632 5
law 17668
refl 17659
law 17670
subst 17667 17659 17504 17669 17671
mp 17662 17666 17672
mp 17646 17661 17673
= 17652 973
imp 17675 89
all 17676
imp 17677 89
imp 13939 17678
imp 14102 17679
= 1097 938
imp 17681 89
all 17682
imp 17683 89
+ 5770 1
= 17685 939
imp 17686 89
all 17687
imp 17688 89
imp 108 17689
imp 17684 17690
all 17691
+ 3010 1
= 17693 148
imp 17694 89
all 17695
imp 17696 89
imp 108 17697
imp 7101 17698
all 17699
all 17700
spec 157 632 2585
spec 17701 632 17702
spec 17692 6 17703
spec 17680 1 17704
mp 14098 17705 14136
mp 186 17706 2585
mp 17642 17674 17707
mp 17609 17636 17708
= 643 643
spec 17603 17 2585
mp 17710 17711 17367
intro 17712
mp 17605 17709 17713
mp 17487 17600 17714
mp 17443 17481 17715
= 643 640
= 17275 1
imp 17718 17456
spec 110 643 2585
spec 17719 640 17720
= 1 17262
refl 640
law 17723
subst 17722 640 435 2585 17724
subst 17718 435 640 17725 2585
mp 17717 17721 17726
mp 17439 17716 17727
mp 17433 17434 17728
intro 17729
mp 186 17730 14334
intro 17731
dne 17732
intro 17733
intro 17734
intro 17735
gen 17736
gen 17737
gen 17738
gen 17739
gen 17740
gen 17741
mp 653 17427 17742
intro 17743
imp 6589 89
spec 210 1 2585
spec 209 5 17746
imp 358 350
spec 206 5 2585
spec 17748 1 17749
mp 200 17750 2585
mp 204 17747 17751
imp 7954 121
spec 110 5 2585
spec 17753 1 17754
subst 6589 1 5 2585 6591
mp 104 17755 17756
mp 108 2585 17757
intro 17758
mp 17745 17752 17759
intro 17760
gen 17761
gen 17762
mp 631 17744 17763
intro 17764
+ 5 258
= 17766 127
spec 6679 258 2585
* 5 499
+ 17 17769
= 17770 1
= 25 42
spec 15 5 2585
spec 17772 258 17773
subst 17771 259 127 17228 17774
mp 17767 17768 17775
intro 17776
mp 6681 2585 17777
intro 17778
gen 17779
mp 262 17223 17780
intro 17781
dne 17782
intro 17783
gen 17784
gen 17785
gen 17786
gen 17787
mp 628 17765 17788
intro 17789
* 6 435
s 17791
* 17792 1
* 16512 17
s 17794
= 17793 17795
imp 17796 89
all 17797
imp 17798 89
imp 2108 17799
all 17800
imp 17801 89
all 17802
imp 204 439
imp 315 17804
all 17805
* 6 583
s 17807
* 17808 1
* 15162 17
s 17810
= 17809 17811
imp 17812 89
all 17813
imp 17814 89
imp 494 17815
all 17816
imp 17817 89
all 17818
imp 17819 89
imp 17806 17820
imp 430 17821
spec 513 17 2585
spec 17822 5 17823
mp 564 17824 2585
mp 571 17825 2585
+ 16517 112
= 5 17827
imp 17828 89
all 17829
imp 17830 89
imp 17831 89
imp 17086 17832
imp 17833 89
imp 770 16169
imp 754 17835
all 17836
all 17837
imp 17838 89
imp 17834 17839
imp 17840 89
imp 17841 89
all 17842
imp 17843 89
s 17225
* 498 435
+ 17846 17
* 17845 17847
+ 435 17848
= 17849 533
imp 17850 89
all 17851
imp 17852 89
imp 17853 89
imp 531 17854
imp 17855 89
* 16547 112
s 17857
* 16546 590
+ 17859 127
* 17858 17860
+ 590 17861
= 17862 592
imp 17863 89
all 17864
imp 17865 89
imp 17866 89
imp 589 17867
imp 17868 89
imp 599 17869
imp 582 17870
all 17871
all 17872
imp 17873 89
imp 17856 17874
imp 17875 89
s 388
* 252 127
+ 17878 5
* 17877 17879
+ 127 17880
spec 17842 17881 2585
= 25 498
imp 17883 89
all 17884
imp 17885 89
imp 121 15385
spec 175 5 2585
spec 17887 252 17888
= 128 498
imp 17890 89
all 17891
imp 17892 89
imp 15969 121
imp 6861 17894
= 128 17
imp 17896 89
all 17897
imp 17898 89
imp 108 706
imp 17899 17900
all 17901
spec 125 5 2585
spec 17902 112 17903
spec 17895 252 17904
mp 6648 17905 2585
+ 15063 1
= 17907 498
imp 17908 89
all 17909
imp 17910 89
= 128 15063
imp 17912 89
all 17913
imp 17914 89
* 51 435
= 2269 17916
imp 17917 89
all 17918
imp 17919 89
+ 17916 1
= 17921 5
imp 17922 89
all 17923
imp 17924 89
imp 17925 15969
imp 17920 17926
= 1104 17
imp 17928 89
all 17929
imp 17930 89
imp 108 15976
imp 17931 17932
all 17933
spec 125 112 2585
spec 17934 10707 17935
spec 17927 252 17936
= 112 10707
imp 8742 15969
spec 110 112 2585
spec 17939 10707 17940
= 1 15063
spec 56 112 2585
refl 10707
law 17944
subst 17942 10707 112 17943 17945
mp 17938 17941 17946
mp 17915 17937 17947
= 17921 639
imp 17949 89
all 17950
imp 17951 89
imp 15969 17952
imp 9572 17953
= 302 634
imp 17955 89
all 17956
imp 17957 89
+ 10704 1
= 17959 1376
imp 17960 89
all 17961
imp 17962 89
imp 108 17963
imp 17958 17964
all 17965
= 17959 148
imp 17967 89
all 17968
imp 17969 89
imp 108 17970
imp 564 17971
all 17972
all 17973
spec 157 51 2585
spec 17974 168 17975
spec 17966 112 17976
spec 17954 112 17977
mp 9568 17978 9581
spec 92 112 2585
mp 7909 17979 17980
mp 17911 17948 17981
mp 17893 17906 17982
mp 17886 17889 17983
mp 531 2585 17984
* 1 17879
+ 17986 127
* 17987 253
+ 17988 5
= 17881 17989
spec 17851 17987 2585
s 541
* 17992 17847
+ 435 17993
* 1 17847
+ 17995 435
* 17996 499
+ 17997 17
= 17994 17998
s 17087
* 16511 583
+ 18001 5
* 18000 18002
+ 583 18003
* 1 18002
+ 18005 583
* 18006 16512
+ 18007 5
= 18004 18008
all 18009
s 17110
* 16546 17
+ 18012 5
* 18011 18013
+ 17 18014
* 1 18013
+ 18016 17
* 18017 16547
+ 18018 5
= 18015 18019
all 18020
all 18021
spec 526 252 2585
spec 18022 127 18023
spec 18010 5 18024
spec 17999 1 18025
mp 17990 17991 18026
intro 18027
mp 17853 17985 18028
intro 18029
mp 17856 2585 18030
= 17165 17861
imp 18032 89
all 18033
imp 18034 89
* 15711 1
= 18036 5
imp 18037 89
all 18038
imp 18039 89
+ 761 5
= 18041 15748
imp 18042 89
all 18043
imp 18044 89
imp 18045 89
imp 15747 18046
imp 18047 89
imp 18040 18048
imp 15755 18049
+ 18001 112
* 17795 18051
= 169 15757
imp 18053 89
all 18054
imp 18055 89
+ 15762 17
= 794 18057
imp 18058 89
all 18059
imp 18060 89
imp 18061 89
imp 18056 18062
imp 18063 89
* 15757 1
= 18065 5
imp 18066 89
all 18067
imp 18068 89
+ 794 5
= 18070 18057
imp 18071 89
all 18072
imp 18073 89
imp 18074 89
imp 18056 18075
imp 18076 89
imp 18069 18077
imp 18064 18078
all 18079
= 169 16296
imp 18081 89
all 18082
imp 18083 89
+ 16301 17
= 894 18085
imp 18086 89
all 18087
imp 18088 89
imp 18089 89
imp 18084 18090
imp 18091 89
* 16296 1
= 18093 5
imp 18094 89
all 18095
imp 18096 89
+ 894 5
= 18098 18085
imp 18099 89
all 18100
imp 18101 89
imp 18102 89
imp 18084 18103
imp 18104 89
imp 18097 18105
imp 18092 18106
all 18107
all 18108
= 1035 533
imp 18110 89
all 18111
imp 18112 89
imp 18113 89
imp 531 18114
imp 18115 89
+ 1035 5
= 18117 533
imp 18118 89
all 18119
imp 18120 89
imp 18121 89
imp 531 18122
imp 18123 89
imp 545 18124
imp 18116 18125
all 18126
all 18127
all 18128
spec 559 583 2585
spec 18129 435 18130
spec 18109 5 18131
spec 18080 1 18132
spec 18050 18052 18133
mp 599 18134 2585
= 17165 17858
imp 18136 89
all 18137
imp 18138 89
* 844 590
s 18140
* 18141 127
s 18142
= 18036 18143
imp 18144 89
all 18145
imp 18146 89
* 18143 5
= 18036 18148
imp 18149 89
all 18150
imp 18151 89
imp 18147 18152
= 18065 17
imp 18154 89
all 18155
imp 18156 89
= 18065 69
imp 18158 89
all 18159
imp 18160 89
imp 18157 18161
all 18162
spec 335 17792 2585
spec 18163 17795 18164
spec 18153 18051 18165
= 7 583
imp 18167 89
all 18168
imp 18169 89
* 6 590
s 18171
* 18172 1
= 18173 18143
imp 18174 89
all 18175
imp 18176 89
imp 18170 18177
spec 18178 5 2585
mp 582 18179 2585
mp 18139 18166 18180
mp 18035 18135 18181
intro 18182
intro 18183
gen 18184
gen 18185
mp 17873 18031 18186
intro 18187
mp 17876 17882 18188
intro 18189
mp 17844 2585 18190
intro 18191
gen 18192
mp 17803 17826 18193
intro 18194
dne 18195
intro 18196
intro 18197
intro 18198
gen 18199
gen 18200
gen 18201
gen 18202
mp 623 17790 18203
intro 18204
mp 531 2585 2585
intro 18206
intro 18207
mp 539 2585 18208
intro 18209
dne 18210
mp 531 2585 18211
mp 537 2585 2585
intro 18213
intro 18214
mp 539 2585 18215
intro 18216
dne 18217
+ 583 17
= 18219 17827
imp 18220 89
all 18221
imp 18222 89
= 17087 17
imp 18224 89
all 18225
+ 16552 127
= 1467 18227
imp 18228 89
all 18229
imp 18230 89
* 8 16512
+ 18232 112
= 18219 18233
spec 18229 8 2585
* 18 16547
+ 18236 127
= 16222 18237
* 5 16512
+ 18239 112
subst 13176 583 18240 2585 13285
* 17 16547
+ 18242 127
+ 18243 1
= 18244 18237
* 16547 5
= 1 18246
refl 17087
law 18248
subst 18247 17087 17 2585 18249
subst 7332 17 17087 18250 7334
+ 18243 18246
= 18252 1
* 1 11332
+ 8766 112
+ 11333 18255
+ 5 18256
+ 5434 18257
+ 18254 18258
+ 1 18259
= 1 18237
= 18237 1
+ 11333 8766
+ 5 18263
+ 5434 18264
+ 18254 18265
+ 1 18266
+ 18267 112
+ 11353 8768
+ 17 18269
+ 9399 18270
+ 12566 18271
+ 5 18272
+ 18273 127
= 18274 1
+ 18266 112
+ 1 18276
+ 18272 127
+ 5 18278
= 18279 8
= 18278 1
+ 18265 112
+ 18254 18282
+ 18271 127
+ 12566 18284
+ 12566 1
= 18285 18286
= 18284 1
+ 18264 112
+ 5434 18289
+ 18270 127
+ 9399 18291
+ 9399 1
= 18292 18293
= 18291 1
+ 18263 112
+ 5 18296
+ 18269 127
+ 17 18298
= 18299 25
+ 18269 1
+ 8768 1
+ 11353 18302
= 18301 18303
+ 11490 5
+ 18305 1
+ 11490 8
= 18306 18307
all 18308
spec 23 11333 2585
spec 18309 8766 18310
spec 18304 112 18311
refl 18297
law 18313
subst 18300 18296 18256 18312 18314
+ 18270 1
+ 17 18301
= 18316 18317
+ 112 8
= 159 18319
all 18320
spec 23 5 2585
spec 18321 18263 18322
spec 18318 112 18323
subst 18295 18297 18257 18315 18324
refl 18290
law 18326
subst 18294 18289 18257 18325 18327
+ 18271 1
+ 9399 18316
= 18329 18330
+ 9401 5
+ 18332 1
+ 9401 8
= 18333 18334
all 18335
spec 23 5434 2585
spec 18336 18264 18337
spec 18331 112 18338
subst 18288 18290 18258 18328 18339
refl 18283
law 18341
subst 18287 18282 18258 18340 18342
+ 18272 1
+ 12566 18329
= 18344 18345
+ 12573 5
+ 18347 1
+ 12573 8
= 18348 18349
all 18350
spec 23 18254 2585
spec 18351 18265 18352
spec 18346 112 18353
subst 18281 18283 18259 18343 18354
refl 18277
law 18356
subst 18280 18276 18259 18355 18357
+ 18273 1
+ 5 18344
= 18359 18360
spec 23 1 2585
spec 22 18266 18362
spec 18361 112 18363
subst 18275 18277 18260 18358 18364
= 18237 13421
= 18236 1
+ 11332 435
+ 51 18368
* 13 18369
+ 5 17
+ 11325 583
+ 51 18372
* 18371 18373
= 18374 1
+ 18254 5434
+ 1 18376
+ 18377 18264
+ 12566 9399
+ 5 18379
+ 18380 18270
= 18381 1
+ 18376 18264
+ 1 18383
+ 18379 18270
+ 5 18385
= 18386 8
+ 18379 1
+ 12566 18293
= 18388 18389
spec 18351 5434 18352
spec 18390 18264 18391
refl 18384
law 18393
subst 18387 18383 18266 18392 18394
+ 18380 1
+ 5 18388
= 18396 18397
spec 22 18376 18362
spec 18398 18264 18399
subst 18382 18384 18267 18395 18400
* 1 18369
* 5 18369
+ 18402 18403
* 5 18373
* 17 18373
+ 18405 18406
= 18407 1
+ 18377 18403
+ 18380 18406
= 18410 18396
= 18406 1
* 5 18368
+ 8586 18413
* 17 51
* 17 18372
+ 18415 18416
= 18417 1
+ 5 18413
+ 17 18416
= 18420 25
+ 11325 1
* 17 18422
+ 11353 70
= 18423 18424
spec 12514 11332 12515
spec 18425 435 18426
refl 18419
law 18428
subst 18421 18413 18263 18427 18429
+ 1 18416
= 18417 18431
spec 53 5 2585
refl 18414
law 18434
subst 18432 8586 5 18433 18435
subst 18418 18419 18264 18430 18436
* 17 302
+ 18415 70
= 18438 18439
spec 12514 51 12515
spec 18440 18368 18441
subst 18412 18414 18264 18437 18442
refl 18409
law 18444
subst 18411 18403 18264 18443 18445
+ 1 18406
= 18407 18447
= 18405 1
* 1 18368
+ 52 18450
* 5 18372
+ 8586 18452
= 18453 1
+ 1 18450
+ 5 18452
= 18456 8
* 5 18422
+ 12566 59
= 18458 18459
spec 74 1 2585
spec 73 11332 18461
spec 18460 435 18462
refl 18455
law 18464
subst 18457 18450 18376 18463 18465
+ 1 18452
= 18453 18467
refl 18451
law 18469
subst 18468 52 1 8589 18470
subst 18454 18455 18377 18466 18471
* 5 302
+ 8586 59
= 18473 18474
spec 73 51 18461
spec 18475 18368 18476
subst 18449 18451 18377 18472 18477
refl 18404
law 18479
subst 18448 18402 18377 18478 18480
subst 18408 18409 18378 18446 18481
* 18371 1
+ 59 70
= 18483 18484
spec 80 1 2585
spec 79 5 18486
spec 18485 18369 18487
subst 18375 18404 18378 18482 18488
subst 18375 18378 18267 18401 18489
* 13 16512
* 18371 16547
= 18492 18483
= 16547 1
+ 18368 51
+ 18372 51
= 18496 1
+ 11332 10478
+ 11325 302
+ 51 18422
= 18499 18500
+ 11355 8
+ 11355 1
+ 5 18503
= 18502 18504
all 18505
spec 34 11332 2585
spec 18506 51 18507
spec 18501 435 18508
+ 11332 10507
+ 11325 10373
= 18511 18422
refl 18510
law 18513
subst 18512 10507 10478 10510 18514
+ 18372 1
+ 11325 1104
= 18516 18517
+ 11355 5
+ 18519 1
= 18520 18502
all 18521
spec 23 11332 2585
spec 18522 435 18523
spec 18518 51 18524
subst 18497 18510 18498 18515 18525
subst 18497 18498 18369 18509 18526
s 18368
= 1 18496
+ 18368 0
s 18530
+ 18372 0
s 18532
= 18533 193
add0 18368
law 18535
refl 18531
law 18537
subst 18534 18530 18368 18536 18538
addS 18368 0
law 18540
subst 18497 18531 18528 18539 18541
refl 18495
law 18543
subst 18529 18495 18528 18542 18544
= 16547 193
= 16546 1
+ 51 127
* 18548 435
* 10478 583
= 18550 1
+ 435 11332
spec 10508 11332 10509
+ 17916 11332
* 51 583
+ 18555 11325
+ 1 11325
= 18556 18557
spec 56 435 2585
refl 18554
law 18560
subst 18558 17916 435 18559 18561
= 12521 12523
spec 10768 127 10769
spec 18563 435 18564
subst 18551 18554 18552 18562 18565
subst 18551 18552 18368 18553 18566
= 16546 5323
= 634 1
+ 127 51
spec 12975 51 12976
= 1 10507
= 10507 1
s 8413
= 10514 193
add0 127
law 18576
refl 18574
law 18578
subst 18575 8413 127 18577 18579
addS 127 0
law 18581
subst 18573 18574 632 18580 18582
refl 18570
law 18584
subst 18572 18570 632 18583 18585
subst 18569 18570 18548 18571 18586
refl 16511
law 18588
subst 18568 632 18548 18587 18589
subst 18547 18549 18368 18567 18590
refl 16512
law 18592
subst 18546 16511 18368 18591 18593
subst 18494 18528 18495 18545 18594
subst 18494 18495 18369 18527 18595
refl 18491
law 18597
subst 18493 16512 18369 18596 18598
= 18236 16552
spec 17772 1 17773
refl 18232
law 18602
subst 18600 8 13 18601 18603
subst 18367 18491 18370 18599 18604
subst 18367 18370 18267 18490 18605
refl 18233
law 18607
subst 18366 18232 18267 18606 18608
subst 18262 18268 18260 18365 18609
subst 18261 18233 18260 18610 18608
+ 18257 18377
+ 8768 127
+ 11353 18613
+ 17 18614
+ 18615 18380
= 18616 1
+ 5434 18256
+ 18254 18618
+ 1 18619
+ 5 18620
+ 9399 18614
+ 12566 18622
+ 5 18623
+ 17 18624
= 18625 1
+ 5 18619
+ 1 18627
+ 17 18623
+ 5 18629
= 18630 8
= 18629 1
+ 5 18618
+ 18254 18633
+ 17 18622
+ 12566 18635
= 18636 18286
+ 17 18293
+ 9399 25
= 18638 18639
+ 5 113
= 18319 18641
all 18642
spec 34 5 2585
spec 18643 5434 18644
spec 18640 18256 18645
refl 18634
law 18647
subst 18637 18633 18258 18646 18648
+ 17 18286
+ 12566 25
= 18650 18651
spec 18643 18254 18644
spec 18652 18618 18653
subst 18632 18634 18259 18649 18654
refl 18628
law 18656
subst 18631 18627 18259 18655 18657
spec 18643 1 18644
spec 32 18619 18659
subst 18626 18628 18260 18658 18660
+ 18256 18377
+ 5 18662
+ 18614 18380
+ 17 18664
= 18665 25
= 18664 1
+ 5434 18255
+ 18254 18668
+ 1 18669
+ 11333 18670
+ 9399 18613
+ 12566 18672
+ 5 18673
+ 11353 18674
= 18675 1
+ 11333 18669
+ 1 18677
+ 11353 18673
+ 5 18679
= 18680 8
= 18679 1
+ 11333 18668
+ 18254 18683
+ 11353 18672
+ 12566 18685
= 18686 18286
+ 11353 18293
+ 11353 1
+ 9399 18689
= 18688 18690
+ 11490 1
+ 5 18692
= 18307 18693
all 18694
spec 34 11333 2585
spec 18695 5434 18696
spec 18691 18255 18697
refl 18684
law 18699
subst 18687 18683 18618 18698 18700
+ 11353 18286
+ 12566 18689
= 18702 18703
spec 18695 18254 18696
spec 18704 18668 18705
subst 18682 18684 18619 18701 18706
refl 18678
law 18708
subst 18681 18677 18619 18707 18709
+ 11353 8
+ 5 18689
= 18711 18712
spec 18695 1 18696
spec 18713 18669 18714
subst 18676 18678 18620 18710 18715
+ 18255 18377
+ 11333 18717
+ 18613 18380
+ 11353 18719
= 18720 18689
= 18719 1
+ 5434 112
+ 18254 18723
+ 1 18724
+ 8766 18725
+ 9399 127
+ 12566 18727
+ 5 18728
+ 8768 18729
= 18730 1
+ 8766 18724
+ 1 18732
+ 8768 18728
+ 5 18734
= 18735 8
= 18734 1
+ 8766 18723
+ 18254 18738
+ 8768 18727
+ 12566 18740
= 18741 18286
+ 8768 18293
+ 9399 18302
= 18743 18744
+ 10797 8
+ 5 10813
= 18746 18747
all 18748
spec 34 8766 2585
spec 18749 5434 18750
spec 18745 112 18751
refl 18739
law 18753
subst 18742 18738 18668 18752 18754
+ 8768 18286
+ 12566 18302
= 18756 18757
spec 18749 18254 18750
spec 18758 18723 18759
subst 18737 18739 18669 18755 18760
refl 18733
law 18762
subst 18736 18732 18669 18761 18763
+ 8768 8
+ 5 18302
= 18765 18766
spec 18749 1 18750
spec 18767 18724 18768
subst 18731 18733 18670 18764 18769
+ 112 18377
+ 8766 18771
+ 127 18380
+ 8768 18773
= 18774 18302
= 18773 1
+ 112 18376
+ 1 18777
+ 127 18379
+ 5 18779
= 18780 8
= 18779 1
+ 112 5434
+ 18254 18783
+ 127 9399
+ 12566 18785
= 18786 18286
= 128 13421
spec 15 112 2585
spec 18788 5434 18789
refl 18784
law 18791
subst 18787 18783 18723 18790 18792
+ 127 18286
+ 12566 128
= 18794 18795
+ 435 8
+ 5 2269
= 18797 18798
all 18799
spec 34 112 2585
spec 18800 18254 18801
spec 18796 5434 18802
subst 18782 18784 18724 18793 18803
refl 18778
law 18805
subst 18781 18777 18724 18804 18806
+ 5 128
= 10841 18808
spec 18800 1 18801
spec 18809 18376 18810
subst 18776 18778 18725 18807 18811
refl 18772
law 18813
subst 18775 18771 18725 18812 18814
+ 18613 1
+ 8768 128
= 18816 18817
+ 10797 5
+ 18819 1
= 18820 18746
all 18821
spec 23 8766 2585
spec 18822 112 18823
spec 18818 18377 18824
subst 18722 18772 18726 18815 18825
subst 18722 18726 18670 18770 18826
refl 18718
law 18828
subst 18721 18717 18670 18827 18829
+ 18614 1
+ 11353 18816
= 18831 18832
spec 18309 18255 18310
spec 18833 18377 18834
subst 18667 18718 18671 18830 18835
subst 18667 18671 18620 18716 18836
refl 18663
law 18838
subst 18666 18662 18620 18837 18839
+ 18615 1
+ 17 18831
= 18841 18842
spec 18321 18256 18322
spec 18843 18377 18844
subst 18617 18663 18621 18840 18845
subst 18617 18621 18260 18661 18846
+ 18257 17087
+ 18615 18246
= 18849 18841
= 18246 1
* 18369 1
* 18373 5
= 18853 1
* 18368 1
+ 55 18855
* 18372 5
+ 233 18857
= 18858 1
+ 1 18855
+ 5 18857
= 18861 8
= 18857 1
* 11332 1
+ 18864 5859
* 11325 5
+ 18866 5435
= 18867 1
+ 18254 5859
+ 12566 5435
= 18870 18286
refl 18869
law 18872
subst 18871 5859 5434 11872 18873
= 18867 12530
= 18866 1
* 127 5434
* 435 9399
= 18878 1
* 5571 435
* 8766 1
* 5 5859
= 18881 18882
spec 85 127 11865
spec 18883 435 18884
* 11832 435
* 8779 583
= 18887 5323
= 5859 5434
spec 66 127 2585
spec 18889 1 18890
refl 18886
law 18892
subst 18888 11832 5571 18891 18893
= 1 18887
spec 12245 1 12246
spec 11816 435 18896
subst 18895 18886 18877 18897 18893
subst 18879 18886 18880 18894 18898
subst 18879 18880 18254 18885 18899
* 127 5859
* 435 5435
= 18902 5859
refl 18901
law 18904
subst 18903 5859 5434 11872 18905
spec 12740 1 12741
subst 18876 18901 18877 18906 18907
subst 18876 18877 18254 18900 18908
refl 18865
law 18910
subst 18875 18864 18254 18909 18911
subst 18868 18869 18376 18874 18912
* 18372 1
+ 12738 5919
= 18914 18915
* 18519 1
+ 12764 59
= 18917 18918
all 18919
spec 80 11332 2585
spec 18920 435 18921
spec 18916 1 18922
subst 18863 18865 18376 18913 18923
refl 18860
law 18925
subst 18862 18855 18376 18924 18926
+ 1 18857
= 18858 18928
refl 18856
law 18930
subst 18929 55 1 12532 18931
subst 18859 18860 18377 18927 18932
* 18373 1
+ 55 18914
= 18934 18935
spec 10768 18368 10769
spec 18936 1 18937
subst 18854 18856 18377 18933 18938
= 18246 64
subst 18940 16512 18369 18596 18249
subst 18851 18852 18377 18939 18941
refl 18848
law 18943
subst 18850 17087 18377 18942 18944
+ 1 18246
= 18252 18946
= 18243 1
= 18243 13421
= 18242 1
= 18242 70
refl 18239
law 18952
subst 18951 16512 18369 18596 18953
subst 18950 18403 18264 18443 18954
refl 18240
law 18956
subst 18949 18239 18264 18955 18957
subst 18948 18289 18257 18325 18958
+ 18240 17087
refl 18960
law 18961
subst 18947 18240 18257 18959 18962
subst 18253 18848 18612 18945 18963
subst 18253 18612 18260 18847 18964
subst 18253 18260 18233 18611 18965
subst 18245 17087 17 18251 18966
subst 18238 18240 583 18241 18967
mp 18234 18235 18968
intro 18969
mp 18231 2585 18970
intro 18971
gen 18972
mp 18226 2585 18973
intro 18974
dne 18975
mp 18223 2585 18976
intro 18977
gen 18978
mp 536 18218 18979
intro 18980
dne 18981
mp 550 18212 18982
intro 18983
intro 18984
intro 18985
gen 18986
gen 18987
gen 18988
gen 18989
gen 18990
mp 560 18205 18991
intro 18992
+ 13169 17
* 737 18994
+ 112 18995
= 18996 1
* 1 8753
* 112 112
* 17 18999
* 1 19000
+ 17 8753
+ 5 19002
+ 19001 19003
+ 18998 19004
+ 11321 19005
+ 64 19006
* 5 18994
+ 19008 112
* 19009 632
+ 19010 17
= 1 19011
= 19011 1
+ 19001 19002
+ 18998 19014
+ 11321 19015
+ 64 19016
+ 19017 5
* 112 127
* 5 19019
* 127 127
* 112 19021
* 5 19022
+ 112 19019
+ 19023 19024
+ 19020 19025
+ 11366 19026
+ 8751 19027
+ 19028 17
= 19029 1
+ 19016 5
+ 64 19031
+ 19027 17
+ 8751 19033
= 19034 12082
= 19033 1
+ 19015 5
+ 11321 19037
+ 19026 17
+ 11366 19039
= 19040 11395
= 19039 1
+ 19014 5
+ 18998 19043
+ 19025 17
+ 19020 19045
+ 19020 1
= 19046 19047
= 19045 1
+ 19002 5
+ 19001 19050
+ 19024 17
+ 19023 19052
+ 19023 1
= 19053 19054
= 19052 1
+ 5 8753
+ 17 19057
+ 112 25
+ 17 113
= 19059 19060
all 18809
spec 34 17 2585
spec 19062 5 19063
spec 19061 8753 19064
+ 17 12060
+ 19019 17
+ 112 19067
= 19068 113
+ 19019 1
+ 1 19019
= 19070 19071
spec 15 8753 2585
spec 19072 5 19073
refl 19066
law 19075
subst 19069 12060 19057 19074 19076
+ 19024 1
+ 112 19070
= 19078 19079
spec 10843 8753 10844
spec 19080 5 19081
subst 19056 19066 19058 19077 19082
subst 19056 19058 19003 19065 19083
refl 19051
law 19085
subst 19055 19050 19003 19084 19086
+ 19025 1
+ 19023 19078
= 19088 19089
* 435 435
* 127 19091
* 17 19092
+ 19093 5
+ 19094 1
+ 19093 8
= 19095 19096
all 19097
spec 23 19001 2585
spec 19098 19002 19099
spec 19090 5 19100
subst 19049 19051 19004 19087 19101
refl 19044
law 19103
subst 19048 19043 19004 19102 19104
+ 19026 1
+ 19020 19088
= 19106 19107
* 17 11332
+ 19109 5
+ 19110 1
+ 19109 8
= 19111 19112
all 19113
spec 23 18998 2585
spec 19114 19014 19115
spec 19108 5 19116
subst 19042 19044 19005 19105 19117
refl 19038
law 19119
subst 19041 19037 19005 19118 19120
+ 19027 1
+ 11366 19106
= 19122 19123
spec 11771 19015 11772
spec 19124 5 19125
subst 19036 19038 19006 19121 19126
refl 19032
law 19128
subst 19035 19031 19006 19127 19129
+ 19028 1
+ 8751 19122
= 19131 19132
spec 12995 19016 12996
spec 19133 5 19134
subst 19030 19032 19007 19130 19135
= 19011 42
= 19010 1
+ 18998 17
+ 64 19139
+ 51 112
* 19140 19141
+ 19020 112
+ 8751 19143
* 19144 18548
= 19145 1
+ 64 11321
+ 19147 19015
+ 8751 11366
+ 19149 1
+ 8751 11395
= 19150 19151
spec 12995 11321 12996
spec 19152 19015 19153
* 64 19141
* 19139 19141
+ 19155 19156
* 8751 18548
* 19143 18548
+ 19158 19159
= 19160 1
+ 19147 19156
+ 19149 19159
= 19163 19150
= 19159 1
+ 18998 19001
+ 19166 19002
+ 19020 19023
+ 19168 1
+ 19020 19054
= 19169 19170
spec 19114 19001 19115
spec 19171 19002 19172
* 18998 19141
* 17 19141
+ 19174 19175
* 19020 18548
* 112 18548
+ 19177 19178
= 19179 1
+ 19166 19175
+ 19168 19178
= 19182 19169
= 19178 1
+ 18415 8753
* 112 51
+ 19186 19019
= 19187 19071
spec 53 17 2585
refl 19185
law 19190
subst 19188 18415 17 19189 19191
* 112 302
+ 19186 324
= 19193 19194
* 127 8
+ 3008 11832
= 19196 19197
all 19198
spec 74 17 2585
spec 19199 51 19200
spec 19195 112 19201
subst 19184 19185 19002 19192 19202
refl 19181
law 19204
subst 19183 19175 19002 19203 19205
+ 1 19178
= 19179 19207
= 19177 1
* 18998 51
* 18998 112
+ 19210 19211
* 19020 51
* 19020 127
+ 19213 19214
= 19215 1
+ 18998 19211
+ 19020 19214
= 19218 19047
= 19214 1
* 8753 112
* 1 19221
* 19019 127
* 5 19223
= 19224 59
* 19019 1
* 112 11832
= 19226 19227
* 3008 1
* 127 59
= 19229 19230
all 19231
spec 86 17 2585
spec 19232 112 19233
spec 19228 112 19234
refl 19222
law 19236
subst 19225 19221 19000 19235 19237
* 19020 1
* 5 19226
= 19239 19240
spec 85 8753 11865
spec 19241 112 19242
subst 19220 19222 19001 19238 19243
refl 19217
law 19245
subst 19219 19211 19001 19244 19246
+ 1 19214
= 19215 19248
spec 53 18998 2585
refl 19212
law 19251
subst 19249 19210 18998 19250 19252
subst 19216 19217 19166 19247 19253
* 19020 302
+ 19213 19239
= 19255 19256
* 19109 8
* 19109 5
* 19109 1
+ 19259 19260
= 19258 19261
all 19262
spec 74 18998 2585
spec 19263 51 19264
spec 19257 112 19265
subst 19209 19212 19166 19254 19266
refl 19176
law 19268
subst 19208 19174 19166 19267 19269
subst 19180 19181 19167 19206 19270
* 19143 1
+ 19239 324
= 19272 19273
* 19110 1
+ 19260 59
= 19275 19276
all 19277
spec 80 18998 2585
spec 19278 17 19279
spec 19274 19141 19280
subst 19165 19176 19167 19271 19281
subst 19165 19167 19015 19173 19282
refl 19162
law 19284
subst 19164 19156 19015 19283 19285
+ 1 19159
= 19160 19287
= 19158 1
* 64 51
+ 19290 12007
* 8751 51
+ 19292 12010
= 19293 1
+ 64 12007
+ 8751 12010
= 19296 12082
refl 19295
law 19298
subst 19297 12007 11321 12052 19299
+ 1 12010
= 19293 19301
spec 53 64 2585
refl 19291
law 19304
subst 19302 19290 64 19303 19305
subst 19294 19295 19147 19300 19306
* 8751 302
+ 19292 12048
= 19308 19309
spec 12955 51 12956
spec 19310 112 19311
subst 19289 19291 19147 19307 19312
refl 19157
law 19314
subst 19288 19155 19147 19313 19315
subst 19161 19162 19148 19286 19316
* 19144 1
+ 12048 19272
= 19318 19319
spec 12064 19139 12065
spec 19320 19141 19321
subst 19146 19157 19148 19317 19322
subst 19146 19148 19017 19154 19323
* 19140 369
* 19144 632
= 19326 19318
= 632 1
+ 112 51
spec 18788 51 18789
= 1 18570
= 18570 1
s 8332
= 18574 193
add0 112
law 19335
refl 19333
law 19337
subst 19334 8332 112 19336 19338
addS 112 0
law 19340
subst 19332 19333 369 19339 19341
refl 19329
law 19343
subst 19331 19329 369 19342 19344
subst 19328 19329 19141 19330 19345
refl 19325
law 19347
subst 19327 369 19141 19346 19348
* 1 632
= 19010 19350
= 19009 1
+ 64 18998
+ 19353 17
+ 8751 19020
+ 19355 1
+ 8751 19047
= 19356 19357
spec 12995 18998 12996
spec 19358 17 19359
= 19009 16222
= 19008 1
* 1 19057
* 5 25
+ 8751 59
= 19364 19365
spec 73 5 18461
spec 19366 8753 19367
= 19008 59
= 18994 1
= 18994 42
= 11832 5571
spec 66 112 2585
spec 19372 17 19373
refl 516
law 19375
subst 19371 419 8753 19374 19376
subst 19370 12060 19057 19074 19377
refl 519
law 19379
subst 19369 516 19057 19378 19380
subst 19362 19363 19353 19368 19381
refl 520
law 19383
subst 19361 519 19353 19382 19384
subst 19352 19354 19140 19360 19385
refl 521
law 19387
subst 19351 520 19140 19386 19388
subst 19138 19325 19142 19349 19389
subst 19138 19142 19017 19324 19390
refl 522
law 19392
subst 19137 521 19017 19391 19393
subst 19013 19018 19007 19136 19394
subst 19012 522 19007 19395 19393
+ 19001 19057
+ 18998 19397
+ 11321 19398
+ 64 19399
+ 17 19400
+ 17 19019
+ 19023 19402
+ 19020 19403
+ 11366 19404
+ 8751 19405
+ 112 19406
= 19407 1
+ 17 19399
+ 64 19409
+ 112 19405
+ 8751 19411
= 19412 12082
= 19411 1
+ 17 19398
+ 11321 19415
+ 112 19404
+ 11366 19417
= 19418 11395
= 19417 1
+ 17 19397
+ 18998 19421
+ 112 19403
+ 19020 19423
= 19424 19047
= 19423 1
+ 19001 19058
+ 112 19402
+ 19023 19428
= 19429 19054
refl 19427
law 19431
subst 19430 19058 19003 19065 19432
+ 112 19054
+ 19023 113
= 19434 19435
spec 19062 19001 19063
spec 19436 19057 19437
subst 19426 19427 19004 19433 19438
refl 19422
law 19440
subst 19425 19421 19004 19439 19441
+ 112 19047
+ 19020 113
= 19443 19444
spec 19062 18998 19063
spec 19445 19397 19446
subst 19420 19422 19005 19442 19447
refl 19416
law 19449
subst 19419 19415 19005 19448 19450
+ 112 11395
+ 11366 113
= 19452 19453
spec 19062 11321 19063
spec 19454 19398 19455
subst 19414 19416 19006 19451 19456
refl 19410
law 19458
subst 19413 19409 19006 19457 19459
+ 112 12082
+ 8751 113
= 19461 19462
spec 19062 64 19063
spec 19463 19399 19464
subst 19408 19410 19007 19460 19465
= 18996 113
= 18995 1
+ 1 3007
+ 51 19469
* 19470 19057
+ 5 5858
+ 51 19472
* 19473 19402
= 19474 1
+ 11321 19166
+ 64 19476
+ 19057 19477
+ 11366 19168
+ 8751 19479
+ 19402 19480
= 19481 1
+ 19001 8753
+ 18998 19483
+ 11321 19484
+ 64 19485
+ 5 19486
+ 19023 19019
+ 19020 19488
+ 11366 19489
+ 8751 19490
+ 17 19491
= 19492 1
+ 5 19485
+ 64 19494
+ 17 19490
+ 8751 19496
= 19497 12082
= 19496 1
+ 5 19484
+ 11321 19500
+ 17 19489
+ 11366 19502
= 19503 11395
= 19502 1
+ 5 19483
+ 18998 19506
+ 17 19488
+ 19020 19508
= 19509 19047
+ 17 19054
+ 19023 25
= 19511 19512
spec 18643 19001 18644
spec 19513 8753 19514
refl 19507
law 19516
subst 19510 19506 19397 19515 19517
+ 17 19047
+ 19020 25
= 19519 19520
spec 18643 18998 18644
spec 19521 19483 19522
subst 19505 19507 19398 19518 19523
refl 19501
law 19525
subst 19504 19500 19398 19524 19526
+ 17 11395
+ 11366 25
= 19528 19529
spec 18643 11321 18644
spec 19530 19484 19531
subst 19499 19501 19399 19527 19532
refl 19495
law 19534
subst 19498 19494 19399 19533 19535
+ 17 12082
+ 8751 25
= 19537 19538
spec 18643 64 18644
spec 19539 19485 19540
subst 19493 19495 19400 19536 19541
+ 8753 19477
+ 5 19543
+ 19019 19480
+ 17 19545
= 19546 25
= 19545 1
+ 8753 19476
+ 64 19549
+ 19019 19479
+ 8751 19551
= 19552 12082
= 19551 1
+ 8753 19166
+ 11321 19555
+ 19019 19168
+ 11366 19557
= 19558 11395
= 19557 1
+ 8753 19001
+ 18998 19561
+ 19019 19023
+ 19020 19563
= 19564 19047
spec 19072 19001 19073
refl 19562
law 19567
subst 19565 19561 19483 19566 19568
+ 19019 19047
+ 19020 19070
= 19570 19571
+ 11332 8
+ 11332 1
+ 5 19574
= 19573 19575
all 19576
spec 34 8753 2585
spec 19577 18998 19578
spec 19572 19001 19579
subst 19560 19562 19484 19569 19580
refl 19556
law 19582
subst 19559 19555 19484 19581 19583
+ 19019 11395
+ 11366 19070
= 19585 19586
spec 19577 11321 19578
spec 19587 19166 19588
subst 19554 19556 19485 19584 19589
refl 19550
law 19591
subst 19553 19549 19485 19590 19592
+ 19019 12082
+ 8751 19070
= 19594 19595
spec 19577 64 19578
spec 19596 19476 19597
subst 19548 19550 19486 19593 19598
refl 19544
law 19600
subst 19547 19543 19486 19599 19601
+ 19402 1
+ 17 19070
= 19603 19604
spec 18321 8753 18322
spec 19605 19477 19606
subst 19482 19544 19487 19602 19607
subst 19482 19487 19400 19542 19608
* 51 19057
* 19469 19057
+ 19610 19611
* 51 19402
* 19472 19402
+ 19613 19614
= 19615 1
+ 19057 19611
+ 19402 19614
= 19618 19603
= 19614 1
+ 11321 19001
+ 19353 19621
+ 11366 19023
+ 19355 19623
= 19624 1
+ 18998 19621
+ 64 19626
+ 19020 19623
+ 8751 19628
= 19629 12082
+ 19020 11395
+ 11366 19047
= 19631 19632
+ 19109 1
+ 5 19634
= 19112 19635
all 19636
spec 34 18998 2585
spec 19637 11321 19638
spec 19633 19001 19639
refl 19627
law 19641
subst 19630 19626 19476 19640 19642
spec 19358 19621 19359
subst 19625 19627 19477 19643 19644
* 3007 19057
+ 19363 19646
* 5 19402
* 5858 19402
+ 19648 19649
= 19650 1
+ 19353 19646
+ 19355 19649
= 19653 19356
= 19649 1
* 3007 5
* 3007 8753
+ 19656 19657
* 5858 17
* 5858 19019
+ 19659 19660
= 19661 1
+ 11321 19657
+ 11366 19660
= 19664 11395
= 19660 1
* 112 8753
* 1 19667
* 127 19019
* 5 19669
= 19670 59
= 19669 1
* 419 112
* 13169 127
= 19674 5571
refl 19673
law 19676
subst 19675 419 8753 19374 19677
= 1 19674
* 13169 1
* 127 324
= 19680 19681
spec 11817 17 11818
spec 19682 112 19683
subst 19679 19673 19667 19684 19677
subst 19672 19673 19221 19678 19685
subst 19672 19221 19000 19235 19686
refl 19668
law 19688
subst 19671 19667 19000 19687 19689
* 5858 1
* 5 11832
= 19691 19692
spec 85 112 11865
spec 19693 8753 19694
subst 19666 19668 19001 19690 19695
refl 19663
law 19697
subst 19665 19657 19001 19696 19698
+ 1 19660
= 19661 19700
= 19659 1
* 1 148
* 5 146
= 19704 59
spec 19372 5 19373
refl 19703
law 19707
subst 19705 148 11320 19706 19708
spec 19693 5 19694
subst 19702 19703 11321 19709 19710
refl 19658
law 19712
subst 19701 19656 11321 19711 19713
subst 19662 19663 19621 19699 19714
* 5858 25
+ 19659 19691
= 19716 19717
* 8746 8
* 8746 5
* 8746 1
+ 19720 19721
= 19719 19722
all 19723
spec 74 3007 2585
spec 19724 5 19725
spec 19718 8753 19726
subst 19655 19658 19621 19715 19727
refl 19652
law 19729
subst 19654 19646 19621 19728 19730
+ 1 19649
= 19650 19732
refl 19647
law 19734
subst 19733 19363 19353 19368 19735
subst 19651 19652 19622 19731 19736
* 19472 1
+ 59 19691
= 19738 19739
spec 79 3007 18486
spec 19740 19057 19741
subst 19620 19647 19622 19737 19742
subst 19620 19622 19477 19645 19743
refl 19617
law 19745
subst 19619 19611 19477 19744 19746
+ 1 19614
= 19615 19748
= 19613 1
* 51 8753
+ 233 19751
* 51 19019
+ 10704 19753
= 19754 1
+ 5 19751
+ 17 19753
= 19757 25
spec 56 8753 2585
refl 19756
law 19760
subst 19758 19751 8753 19759 19761
+ 1 19753
= 19754 19763
refl 19752
law 19765
subst 19764 233 5 12151 19766
subst 19755 19756 19057 19762 19767
* 51 25
+ 10704 55
= 19769 19770
spec 11984 5 11985
spec 19771 8753 19772
subst 19750 19752 19057 19768 19773
refl 19612
law 19775
subst 19749 19610 19057 19774 19776
subst 19616 19617 19478 19747 19777
* 19473 1
+ 55 19738
= 19779 19780
spec 10768 19469 10769
spec 19781 19057 19782
subst 19475 19612 19478 19778 19783
subst 19475 19478 19400 19609 19784
* 19470 516
* 19473 18994
= 19787 19779
refl 19786
law 19789
subst 19788 516 19057 19378 19790
* 1 18994
= 18995 19792
= 737 1
+ 19469 51
+ 19472 51
= 19796 1
+ 51 3007
+ 1 19798
+ 5 302
= 19800 10405
spec 34 1 2585
spec 33 51 19802
spec 19801 3007 19803
+ 3007 51
+ 1 19805
+ 5858 51
+ 5 19807
= 19808 8
+ 5858 1
+ 1 5858
= 19810 19811
spec 15 3007 2585
spec 19812 51 19813
refl 19806
law 19815
subst 19809 19805 19798 19814 19816
+ 19472 1
+ 5 19810
= 19818 19819
spec 22 3007 18362
spec 19820 51 19821
subst 19797 19806 19799 19817 19822
subst 19797 19799 19470 19804 19823
s 19469
= 1 19796
+ 19469 0
s 19827
+ 19472 0
s 19829
= 19830 193
add0 19469
law 19832
refl 19828
law 19834
subst 19831 19827 19469 19833 19835
addS 19469 0
law 19837
subst 19797 19828 19825 19836 19838
refl 19795
law 19840
subst 19826 19795 19825 19839 19841
= 737 193
= 639 1
* 19141 1
* 18548 5
= 19846 1
+ 55 324
+ 233 3008
= 19849 1
+ 1 324
+ 5 3008
= 19852 8
spec 19372 1 19373
refl 19851
law 19855
subst 19853 324 3007 19854 19856
+ 1 3008
= 19849 19858
refl 19848
law 19860
subst 19859 55 1 12532 19861
subst 19850 19851 19469 19857 19862
* 18548 1
+ 55 11832
= 19864 19865
spec 10768 112 10769
spec 19866 1 19867
subst 19847 19848 19469 19863 19868
= 639 64
refl 374
law 19871
subst 19870 369 19141 19346 19872
subst 19844 19845 19469 19869 19873
refl 515
law 19875
subst 19843 374 19469 19874 19876
subst 19794 19825 19795 19842 19877
subst 19794 19795 19470 19824 19878
refl 517
law 19880
subst 19793 515 19470 19879 19881
subst 19468 19786 19471 19791 19882
subst 19468 19471 19400 19785 19883
refl 518
law 19885
subst 19467 517 19400 19884 19886
subst 18997 19401 19007 19466 19887
subst 18997 19007 522 19396 19888
gen 19889
gen 19890
gen 19891
gen 19892
mp 527 18993 19893
intro 19894
imp 494 17799
all 19896
imp 19897 89
all 19898
imp 19899 89
imp 204 19900
all 19901
spec 19901 1 2585
spec 92 1 2585
mp 92 19903 19904
intro 19905
imp 373 17799
all 19907
imp 19908 89
all 19909
imp 19910 89
imp 450 19911
imp 19901 19912
all 19913
imp 1230 505
all 19915
imp 19916 89
all 19917
imp 19918 89
imp 97 19919
ind 19901
* 6 112
s 19922
* 19923 1
* 253 0
s 19925
= 19924 19926
imp 19927 89
all 19928
imp 19929 89
imp 1230 19930
all 19931
spec 19917 0 2585
spec 181 1 2585
imp 97 186
imp 251 19935
all 14757
spec 125 193 2585
spec 19937 0 19938
spec 19936 1 19939
mp 1230 19940 2585
mp 97 19941 6553
mp 180 19934 19942
intro 19943
dne 19944
intro 19945
gen 19946
mp 19932 19933 19947
intro 19948
intro 19949
mp 19920 19921 19950
mp 204 2585 2591
* 16547 17
s 19953
= 17809 19954
imp 19955 89
all 19956
imp 19957 89
imp 8116 19958
all 19959
imp 19960 89
all 19961
imp 19962 89
* 455 5
= 19964 18000
imp 19965 89
all 19966
imp 19967 89
imp 19968 89
all 19969
* 585 5
= 19971 18011
imp 19972 89
all 19973
imp 19974 89
imp 19975 89
all 19976
imp 19977 89
imp 2108 19978
imp 7909 19979
imp 16545 19980
imp 16538 19981
imp 16107 16595
imp 315 19983
all 19984
* 756 5
s 18036
= 19986 19987
imp 19988 89
all 19989
imp 19990 89
imp 19991 89
all 19992
imp 19993 89
imp 450 19994
imp 6681 19995
imp 19985 19996
imp 16591 19997
all 19998
= 302 590
imp 20000 89
all 20001
imp 20002 89
= 59 761
imp 20004 89
all 20005
imp 20006 89
imp 434 20007
imp 315 20008
all 20009
* 789 5
* 15831 1
s 20012
= 20011 20013
imp 20014 89
all 20015
imp 20016 89
imp 20017 89
all 20018
imp 20019 89
imp 450 20020
imp 446 20021
imp 20010 20022
imp 20003 20023
all 20024
all 20025
spec 471 112 2585
spec 20026 17 20027
spec 19999 17 20028
spec 19982 5 20029
mp 430 20030 2585
mp 442 20031 2585
spec 92 17 2585
mp 7853 20032 20033
mp 811 20034 2585
= 7 634
imp 20036 89
all 20037
imp 20038 89
* 18141 17
s 20040
= 18173 20041
imp 20042 89
all 20043
imp 20044 89
imp 20039 20045
all 20046
imp 20047 89
all 20048
imp 20049 89
= 7 844
imp 20051 89
all 20052
imp 20053 89
* 16807 1
* 16838 17
s 20056
= 20055 20057
imp 20058 89
all 20059
imp 20060 89
imp 20054 20061
all 20062
imp 20063 89
all 20064
imp 20065 89
* 127 20041
+ 20067 17
* 18141 20068
s 20069
= 18173 20070
imp 20071 89
all 20072
imp 20073 89
imp 20039 20074
all 20075
* 17 18000
+ 20077 1
spec 20064 20078 2585
* 789 1
= 20080 5
imp 20081 89
all 20082
imp 20083 89
s 18246
* 17858 20085
* 112 20085
+ 20087 5
* 16547 20088
s 20089
= 1 20070
* 18141 1
s 20092
* 127 20093
+ 20094 1
* 18141 20095
s 20096
* 18143 20093
= 20097 20098
* 16838 1
s 20100
* 5 20101
+ 20102 1
* 16838 20103
s 20104
* 16838 5
s 20106
* 20107 20101
= 20105 20108
all 20109
spec 482 16547 2585
spec 20110 112 20111
spec 20099 5 20112
refl 20090
law 20114
subst 20091 20090 20086 20113 20115
imp 6849 89
* 18143 20041
= 18173 20118
imp 20119 89
all 20120
imp 20121 89
* 16838 435
s 20123
= 20080 20124
imp 20125 89
all 20126
imp 20127 89
* 20124 5
= 20080 20129
imp 20130 89
all 20131
imp 20132 89
imp 20128 20133
= 18093 17
imp 20135 89
all 20136
imp 20137 89
= 18093 69
imp 20139 89
all 20140
imp 20141 89
imp 20138 20142
all 20143
* 193 583
s 20145
spec 335 20146 2585
spec 20144 17858 20147
spec 20134 20085 20148
= 7 435
imp 20150 89
all 20151
imp 20152 89
= 20055 20124
imp 20154 89
all 20155
imp 20156 89
imp 18170 20157
spec 20158 1 2585
spec 209 127 17746
spec 338 1 2585
spec 337 127 20161
mp 20039 20162 2585
mp 7326 20160 20163
mp 20117 20164 2585
mp 20153 20159 20165
mp 18177 20149 20166
mp 20122 2585 20167
intro 20168
* 16838 112
s 20170
* 20124 20171
= 20055 20172
imp 20173 89
all 20174
imp 20175 89
subst 6589 1 127 2585 6591
* 844 761
s 20178
* 20179 1
= 20180 5
imp 20181 89
all 20182
imp 20183 89
* 20085 17858
= 1 20118
* 18143 1
* 1 18143
= 20187 20188
spec 66 17858 2585
spec 20189 20085 20190
refl 20086
law 20192
subst 20186 20086 20185 20191 20193
* 15801 1
= 20195 20041
imp 20196 89
all 20197
imp 20198 89
= 20180 20171
imp 20200 89
all 20201
imp 20202 89
* 20171 5
= 20180 20204
imp 20205 89
all 20206
imp 20207 89
imp 20203 20208
* 938 794
s 20210
* 20211 1
= 20212 17
imp 20213 89
all 20214
imp 20215 89
= 20212 69
imp 20217 89
all 20218
imp 20219 89
imp 20216 20220
all 20221
spec 335 15772 2585
spec 20222 20085 20223
spec 20209 17858 20224
* 15772 17
= 20226 20085
spec 20197 17 2585
mp 20227 20228 2585
intro 20229
mp 20199 20225 20230
subst 20184 20185 20086 20194 20231
subst 20176 127 1 20177 20232
mp 20122 2585 20233
intro 20234
mp 20117 20169 20235
intro 20236
dne 20237
subst 20084 20086 20090 20116 20238
intro 20239
gen 20240
mp 20076 20079 20241
intro 20242
mp 20066 2585 20243
intro 20244
gen 20245
mp 19967 2585 20246
intro 20247
dne 20248
mp 20050 2585 20249
intro 20250
gen 20251
mp 19970 20035 20252
intro 20253
dne 20254
mp 19963 2585 20255
intro 20256
gen 20257
mp 19899 19952 20258
intro 20259
dne 20260
intro 20261
intro 20262
gen 20263
mp 19914 19951 20264
mp 19902 19906 20265
intro 20266
intro 20267
gen 20268
gen 20269
mp 514 19895 20270
intro 20271
s 148
* 17 20273
+ 20274 5
* 112 20275
s 20276
= 20277 1
* 17 17
* 5 20279
* 1 20280
+ 12093 8751
+ 20281 20282
+ 51 20283
s 419
* 20285 20273
= 1 20286
= 20286 1
+ 51 8751
+ 51 12093
* 20289 20290
+ 51 8753
+ 51 11320
* 20292 20293
= 20294 1
+ 20281 8751
+ 20290 20296
* 5 19000
+ 20298 8753
+ 20293 20299
= 20300 1
+ 12093 20296
+ 51 20302
+ 11320 20299
+ 51 20304
= 20305 302
+ 20298 1
+ 11320 20307
+ 11320 1
+ 20298 20309
= 20308 20310
+ 11365 8
+ 11365 1
+ 5 20313
= 20312 20314
all 20315
spec 34 12093 2585
spec 20316 20281 20317
spec 20311 8751 20318
refl 20303
law 20320
subst 20306 20302 20283 20319 20321
+ 20293 1
+ 51 20309
= 20323 20324
spec 10407 12093 10408
spec 20325 20296 20326
subst 20301 20303 20284 20322 20327
* 51 20290
* 8751 20290
+ 20329 20330
* 51 20293
* 8753 20293
+ 20332 20333
= 20334 1
+ 20290 20330
+ 20293 20333
= 20337 20323
= 20333 1
+ 8751 20281
+ 8753 1
+ 1 8753
= 20341 20342
spec 15 8751 2585
spec 20343 20281 20344
* 8751 12093
+ 19292 20346
* 8753 51
* 8753 11320
+ 20348 20349
= 20350 1
+ 8751 20346
+ 8753 20349
= 20353 20341
= 20349 1
* 1 20279
* 5 20356
* 5 18999
* 17 20358
= 20359 1
* 64 20279
spec 12050 20279 12051
* 59 20279
* 69 18999
* 1 18999
= 20364 20365
refl 20363
law 20367
subst 20366 59 64 12096 20368
= 1 20364
spec 84 20279 12101
subst 20370 20363 20357 20371 20368
subst 20360 20363 20361 20369 20372
subst 20360 20361 20281 20362 20373
* 17 12093
* 5 20375
* 112 11320
* 17 20377
= 20378 70
= 20377 1
* 12093 17
* 11320 1
* 5 324
= 20382 20383
spec 85 17 11865
spec 20384 17 20385
* 70 17
* 148 112
= 20388 3007
spec 8804 1 8805
refl 20387
law 20391
subst 20389 70 12093 20390 20392
= 1 20388
spec 19232 1 19233
spec 8774 17 20395
subst 20394 20387 20375 20396 20392
subst 20380 20387 20381 20393 20397
subst 20380 20381 20356 20386 20398
refl 20376
law 20400
subst 20379 20375 20356 20399 20401
spec 8815 12093 8816
subst 20355 20376 20357 20402 20403
subst 20355 20357 20281 20374 20404
refl 20352
law 20406
subst 20354 20346 20281 20405 20407
+ 1 20349
= 20350 20409
spec 53 8751 2585
refl 20347
law 20412
subst 20410 19292 8751 20411 20413
subst 20351 20352 20340 20408 20414
* 8753 302
+ 20348 8813
= 20416 20417
* 19019 8
* 19019 5
+ 20420 19226
= 20419 20421
all 20422
spec 74 8751 2585
spec 20423 51 20424
spec 20418 12093 20425
subst 20339 20347 20340 20415 20426
subst 20339 20340 20296 20345 20427
refl 20336
law 20429
subst 20338 20330 20296 20428 20430
+ 1 20333
= 20334 20432
= 20332 1
* 51 51
* 51 12093
+ 20435 20436
* 51 11320
+ 20435 20438
= 20439 1
+ 51 20436
+ 51 20438
= 20442 302
spec 56 12093 2585
refl 20441
law 20445
subst 20443 20436 12093 20444 20446
+ 1 20438
= 20439 20448
spec 56 51 2585
refl 20437
law 20451
subst 20449 20435 51 20450 20452
subst 20440 20441 20290 20447 20453
* 51 302
+ 20435 55
= 20455 20456
spec 11984 51 11985
spec 20457 12093 20458
subst 20434 20437 20290 20454 20459
refl 20331
law 20461
subst 20433 20329 20290 20460 20462
subst 20335 20336 20297 20431 20463
* 20292 1
+ 55 8813
= 20465 20466
spec 10768 8751 10769
spec 20467 20290 20468
subst 20295 20331 20297 20464 20469
subst 20295 20297 20284 20328 20470
* 20289 473
* 20292 20273
= 20473 20465
= 20273 1
+ 12093 51
+ 1 11320
= 20309 20477
spec 15 12093 2585
spec 20478 51 20479
s 12093
+ 11320 51
= 1 20482
= 20482 1
+ 12093 0
s 20485
+ 11320 0
s 20487
= 20488 193
add0 12093
law 20490
refl 20486
law 20492
subst 20489 20485 12093 20491 20493
addS 12093 0
law 20495
subst 20484 20486 20481 20494 20496
refl 20476
law 20498
subst 20483 20476 20481 20497 20499
= 20273 193
refl 473
law 20502
subst 20501 70 12093 20390 20503
subst 20475 20481 20476 20500 20504
subst 20475 20476 20290 20480 20505
refl 20472
law 20507
subst 20474 473 20290 20506 20508
* 1 20273
= 20286 20510
= 20285 1
+ 8751 51
spec 20343 51 20344
s 8751
+ 8753 51
= 1 20516
= 20516 1
+ 8751 0
s 20519
+ 8753 0
s 20521
= 20522 193
add0 8751
law 20524
refl 20520
law 20526
subst 20523 20519 8751 20525 20527
addS 8751 0
law 20529
subst 20518 20520 20515 20528 20530
refl 20513
law 20532
subst 20517 20513 20515 20531 20533
= 20285 193
refl 478
law 20536
subst 20535 69 8751 8806 20537
subst 20512 20515 20513 20534 20538
subst 20512 20513 20289 20514 20539
refl 479
law 20541
subst 20511 478 20289 20540 20542
subst 20288 20472 20291 20509 20543
subst 20288 20291 20284 20471 20544
subst 20287 479 20284 20545 20542
+ 20283 51
+ 11320 8753
+ 20298 20548
+ 20549 51
= 20550 1
+ 51 20282
+ 20281 20552
+ 20298 302
+ 51 20307
= 20554 20555
* 17 19022
+ 20557 8
+ 20557 1
+ 5 20559
= 20558 20560
all 20561
spec 34 20281 2585
spec 20562 51 20563
spec 20556 20282 20564
+ 20282 51
+ 20281 20566
+ 20548 51
+ 20298 20568
= 20569 20307
= 20568 1
+ 12093 20289
+ 11320 302
= 20573 20324
spec 20316 51 20317
spec 20574 8751 20575
+ 12093 20513
+ 11320 20516
= 20578 20309
refl 20577
law 20580
subst 20579 20513 20289 20514 20581
+ 20548 1
+ 11320 20341
= 20583 20584
+ 11365 5
+ 20586 1
= 20587 20312
all 20588
spec 23 12093 2585
spec 20589 8751 20590
spec 20585 51 20591
subst 20571 20577 20572 20582 20592
subst 20571 20572 20552 20576 20593
refl 20567
law 20595
subst 20570 20566 20552 20594 20596
+ 20549 1
+ 20298 20583
= 20598 20599
+ 20557 5
+ 20601 1
= 20602 20558
all 20603
spec 23 20281 2585
spec 20604 20282 20605
spec 20600 51 20606
subst 20551 20567 20553 20597 20607
subst 20551 20553 20284 20565 20608
s 20283
= 1 20550
+ 20283 0
s 20612
+ 20549 0
s 20614
= 20615 193
add0 20283
law 20617
refl 20613
law 20619
subst 20616 20612 20283 20618 20620
addS 20283 0
law 20622
subst 20551 20613 20610 20621 20623
refl 20547
law 20625
subst 20611 20547 20610 20624 20626
= 20277 193
= 20276 1
* 1 8751
+ 20630 5
+ 1 20631
* 17 20632
* 5 8753
+ 20634 17
+ 5 20635
* 112 20636
= 20637 1
* 17 20631
+ 70 20639
* 112 20635
+ 148 20641
= 20642 1
+ 12093 20639
+ 11320 20641
= 20645 20309
= 20641 1
* 17 20630
+ 20648 69
* 112 20634
+ 20650 419
= 20651 1
+ 20281 69
+ 20298 419
= 20654 20307
refl 20653
law 20656
subst 20655 69 8751 8806 20657
+ 1 419
= 20651 20659
= 20650 1
* 17 8751
* 1 20662
* 5 19667
= 20664 59
= 19667 1
* 8751 17
spec 8815 17 8816
* 69 17
= 19673 3007
refl 20669
law 20671
subst 20670 69 8751 8806 20672
= 1 19673
* 419 1
* 112 70
= 20675 20676
spec 19232 5 19233
spec 20677 17 20678
subst 20674 20669 20662 20679 20672
subst 20666 20669 20667 20673 20680
subst 20666 20667 20280 20668 20681
refl 20663
law 20683
subst 20665 20662 20280 20682 20684
* 12093 8751
spec 20384 8751 20385
* 70 8751
* 148 8753
= 20689 18998
refl 20688
law 20691
subst 20690 70 12093 20390 20692
= 1 20689
spec 8774 8751 20395
subst 20694 20688 20648 20695 20692
subst 20661 20688 20686 20693 20696
subst 20661 20686 20663 20687 20697
subst 20661 20663 20281 20685 20698
refl 20649
law 20700
subst 20660 20648 20281 20699 20701
subst 20652 20653 20296 20658 20702
+ 20634 1
* 112 20704
+ 20650 324
= 20705 20706
spec 19199 20630 19200
spec 20707 5 20708
subst 20647 20649 20296 20703 20709
refl 20644
law 20711
subst 20646 20639 20296 20710 20712
+ 1 20641
= 20642 20714
refl 20640
law 20716
subst 20715 70 12093 20390 20717
subst 20643 20644 20302 20713 20718
spec 19199 1 19200
spec 12513 20631 20720
subst 20638 20640 20302 20719 20721
subst 20638 20302 20283 20319 20722
= 20276 324
= 20275 1
+ 20631 1
+ 20635 5
= 20727 1
+ 20630 13
+ 20634 8
+ 5 20704
= 20730 20731
* 17 19019
+ 20733 8
+ 20733 1
+ 5 20735
= 20734 20736
all 20737
spec 34 20630 2585
spec 20738 1 20739
spec 20732 5 20740
+ 20630 8
+ 20634 18
= 20743 20704
refl 20742
law 20745
subst 20744 8 13 18601 20746
+ 20635 1
+ 20634 25
= 20748 20749
+ 20733 5
+ 20751 1
= 20752 20734
all 20753
spec 23 20630 2585
spec 20754 5 20755
spec 20750 1 20756
subst 20728 20742 20729 20747 20757
subst 20728 20729 20632 20741 20758
= 20275 13
= 20274 1
* 5 20290
* 17 20293
= 20763 1
+ 5 20630
spec 17772 20630 17773
* 5 12093
+ 8586 20767
* 17 11320
+ 18415 20769
= 20770 1
+ 5 20767
+ 17 20769
= 20773 25
= 20769 1
* 64 17
spec 12050 17 12051
* 59 17
* 69 112
= 20779 3007
refl 20778
law 20781
subst 20780 59 64 12096 20782
= 1 20779
spec 84 17 12101
subst 20784 20778 20767 20785 20782
subst 20775 20778 20776 20783 20786
subst 20775 20776 20630 20777 20787
refl 20772
law 20789
subst 20774 20767 20630 20788 20790
+ 1 20769
= 20770 20792
refl 20768
law 20794
subst 20793 8586 5 18433 20795
subst 20771 20772 20765 20791 20796
spec 18440 12093 18441
subst 20764 20768 20765 20797 20798
subst 20764 20765 20631 20766 20799
= 20274 70
refl 474
law 20802
subst 20801 473 20290 20506 20803
subst 20761 20762 20631 20800 20804
refl 475
law 20806
subst 20760 474 20631 20805 20807
subst 20725 20726 20632 20759 20808
refl 476
law 20810
subst 20724 475 20632 20809 20811
subst 20629 20633 20283 20723 20812
refl 477
law 20814
subst 20628 476 20283 20813 20815
subst 20278 20610 20547 20627 20816
subst 20278 20547 20284 20609 20817
subst 20278 20284 479 20546 20818
gen 20819
gen 20820
gen 20821
mp 483 20272 20822
intro 20823
* 15162 5
* 15772 1
s 20826
= 20825 20827
imp 20828 89
all 20829
imp 20830 89
imp 20831 89
all 20832
imp 20833 89
= 58 435
imp 20835 89
all 20836
spec 16544 193 2585
spec 306 1 2585
mp 306 20838 20839
imp 706 186
imp 16408 20841
spec 19937 17 19938
spec 20842 112 20843
+ 193 5
= 20845 17
spec 492 5 2585
+ 6 17
= 20848 1
+ 51 13
+ 168 5
= 1 20851
= 20851 1
+ 51 17
+ 20854 5
= 20855 1
+ 51 18
= 20857 302
refl 10405
law 20859
subst 20858 8 13 18601 20860
+ 20854 1
+ 51 25
= 20862 20863
spec 10407 5 10408
spec 20864 1 20865
subst 20856 10405 20850 20861 20866
= 20851 13
= 168 1
+ 5 51
spec 17772 51 17773
+ 17 51
= 1 20872
= 20872 1
s 8322
s 8324
= 20876 193
refl 20875
law 20878
subst 20877 8322 5 8581 20879
addS 5 0
law 20881
subst 20874 20875 6 20880 20882
refl 20870
law 20884
subst 20873 20870 6 20883 20885
subst 20869 20870 10403 20871 20886
refl 7
law 20888
subst 20868 6 10403 20887 20889
subst 20853 10404 20850 20867 20890
subst 20852 7 20850 20891 20889
+ 302 5
spec 10407 1 10408
spec 10406 5 20894
= 20848 42
= 6 1
+ 1 51
spec 15 1 2585
spec 14 51 20899
= 1 20870
= 20870 1
+ 1 0
s 20903
= 20875 193
add0 1
law 20906
refl 20904
law 20908
subst 20905 20903 1 20907 20909
addS 1 0
law 20911
subst 20902 20904 193 20910 20912
refl 20898
law 20914
subst 20901 20898 193 20913 20915
subst 20897 20898 302 20900 20916
refl 20845
law 20918
subst 20896 193 302 20917 20919
subst 20849 20893 20850 20895 20920
subst 20849 20850 7 20892 20921
subst 20849 7 17 2585 20922
mp 20846 20847 20923
intro 20924
mp 494 20844 20925
mp 1770 20926 2585
mp 2108 20840 20927
* 16689 5
s 20195
= 20929 20930
imp 20931 89
all 20932
imp 20933 89
imp 20934 89
all 20935
imp 20936 89
* 15162 1
* 15161 15161
* 15161 20939
s 20940
= 20938 20941
imp 20942 89
all 20943
= 302 15161
imp 20945 89
all 20946
imp 20947 89
spec 417 451 2585
spec 9578 435 9579
mp 9568 20950 9581
mp 16591 20951 2585
mp 20948 20949 20952
* 634 761
s 20954
* 20955 5
s 20180
= 20956 20957
imp 20958 89
all 20959
imp 20960 89
imp 20961 89
all 20962
imp 20963 89
* 632 17
* 632 16688
* 20965 20966
+ 20967 5
* 16689 20968
= 20969 20930
imp 20970 89
all 20971
imp 20972 89
* 369 15161
* 13392 20974
+ 20975 1
spec 20962 20976 2585
* 15162 20976
* 15772 20975
s 20979
= 20978 20980
spec 20971 20975 2585
= 20969 1
* 15162 20975
+ 20984 20938
* 16689 20967
+ 20986 20929
= 20987 1
+ 20984 20941
* 16688 16688
* 16688 20990
s 20991
+ 20986 20992
= 20993 1
* 584 20975
s 20995
+ 20984 20996
* 15710 20967
s 20998
+ 20986 20999
= 21000 1
+ 15162 584
* 21002 20975
s 21003
+ 16689 15710
* 21005 20967
s 21006
* 1 20967
s 21008
= 21007 21009
= 1 15801
= 15801 1
+ 369 168
* 21013 583
s 21014
+ 632 369
* 21016 590
s 21017
= 21018 1
+ 15161 584
s 21020
= 1 21005
+ 16689 1
+ 16688 1
s 21024
= 21023 21025
spec 11 15161 2585
spec 21026 584 21027
refl 21002
law 21029
subst 21022 21002 21021 21028 21030
= 21018 193
* 21016 1
+ 642 374
= 21033 21034
+ 634 5
* 21036 1
+ 9707 59
= 21037 21038
all 21039
spec 80 369 2585
spec 21040 168 21041
spec 21035 583 21042
refl 21015
law 21044
subst 21032 21014 21020 21043 21045
subst 21019 21021 21002 21031 21046
s 9379
= 15801 21048
s 1455
= 1 21016
addS 369 17
law 21052
refl 21013
law 21054
subst 21051 21013 21050 21053 21055
= 634 193
+ 632 112
= 1 21058
refl 1455
law 21060
subst 21059 1455 127 2585 21061
refl 632
law 21063
subst 21057 127 1455 21062 21064
subst 18569 21050 21013 21056 21065
refl 15772
law 21067
subst 21049 632 21013 21066 21068
subst 21012 21015 21002 21047 21069
subst 21011 15772 21002 21070 21068
refl 21004
law 21072
subst 21010 21002 15772 21071 21073
+ 20984 20995
s 21075
+ 20986 20998
s 21077
= 21078 193
= 1 21006
* 21005 1
* 16689 1
* 15710 1
+ 21082 21083
= 21081 21084
+ 20955 5
* 21086 1
* 20955 1
+ 21088 59
= 21087 21089
all 21090
spec 80 15162 2585
spec 21091 584 21092
spec 21085 20975 21093
refl 21003
law 21095
subst 21080 21003 21075 21094 21096
refl 21076
law 21098
subst 21079 21075 21003 21097 21099
addS 20984 20995
law 21101
subst 21001 21076 21004 21100 21102
subst 21001 21004 20980 21074 21103
+ 20986 193
= 20993 21105
= 1 20998
= 20998 1
* 168 13392
* 583 20974
* 21109 21110
* 590 20966
* 1 21112
= 21113 20991
* 369 20965
= 1 21115
= 21115 1
* 369 267
* 632 14926
= 21119 642
refl 21118
law 21121
subst 21120 267 583 2585 21122
+ 20634 11320
+ 8751 21124
+ 5 21125
= 1 21119
= 21119 1
+ 5 8751
* 19141 21129
* 18548 19002
= 21131 1
+ 21129 21124
+ 19002 1
+ 17 20341
= 21134 21135
spec 18321 8751 18322
spec 21136 21124 21137
* 51 21129
* 112 21129
+ 21139 21140
* 51 19002
* 127 19002
+ 21142 21143
= 21144 1
+ 21129 21140
+ 19002 21143
= 21147 21134
= 21143 1
+ 11320 20634
+ 1 11365
= 20313 21151
spec 15 11320 2585
spec 21152 20634 21153
* 112 8751
+ 148 21155
* 127 8753
+ 146 21157
= 21158 1
+ 11320 21155
+ 11365 21157
= 21161 20313
= 21157 1
* 5 419
* 17 13169
= 21165 70
refl 21164
law 21167
subst 21166 419 8753 19374 21168
* 11320 17
* 11365 1
* 17 11832
= 21171 21172
spec 8775 112 8776
spec 21173 17 21174
* 148 17
* 146 112
= 21177 3007
refl 21176
law 21179
subst 21178 148 11320 19706 21180
= 1 21177
* 146 1
* 127 70
= 21183 21184
spec 11817 5 11818
spec 21185 17 21186
subst 21182 21176 21155 21187 21180
subst 21163 21176 21170 21181 21188
subst 21163 21170 21164 21175 21189
subst 21163 21164 20634 21169 21190
refl 21160
law 21192
subst 21162 21155 20634 21191 21193
+ 1 21157
= 21158 21195
refl 21156
law 21197
subst 21196 148 11320 19706 21198
subst 21159 21160 21150 21194 21199
* 127 25
+ 146 11832
= 21201 21202
* 435 8
+ 8779 5859
= 21204 21205
all 21206
spec 74 112 2585
spec 21207 5 21208
spec 21203 8751 21209
subst 21149 21156 21150 21200 21210
subst 21149 21150 21124 21154 21211
refl 21146
law 21213
subst 21148 21140 21124 21212 21214
+ 1 21143
= 21144 21216
= 21142 1
* 51 8751
+ 233 21219
+ 10704 19751
= 21221 1
+ 5 21219
+ 17 19751
= 21224 25
spec 56 8751 2585
refl 21223
law 21227
subst 21225 21219 8751 21226 21228
+ 1 19751
= 21221 21230
refl 21220
law 21232
subst 21231 233 5 12151 21233
subst 21222 21223 21129 21229 21234
spec 19771 8751 19772
subst 21218 21220 21129 21235 21236
refl 21141
law 21238
subst 21217 21139 21129 21237 21239
subst 21145 21146 21133 21215 21240
spec 19866 21129 19867
subst 21132 21141 21133 21241 21242
subst 21132 21133 21126 21138 21243
* 19141 267
* 18548 14926
= 21246 19864
= 14926 1
* 20854 5
* 19141 17
= 21250 1
+ 233 69
+ 10704 419
= 21253 1
+ 5 69
+ 17 419
= 21256 25
refl 21255
law 21258
subst 21257 69 8751 8806 21259
= 21253 20659
refl 21252
law 21262
subst 21261 233 5 12151 21263
subst 21254 21255 21129 21260 21264
= 19845 19848
spec 10768 17 10769
spec 21266 5 21267
subst 21251 21252 21129 21265 21268
= 14926 12093
= 369 1
spec 16223 51 16224
= 1 19329
= 19329 1
= 19333 193
add0 17
law 21276
refl 20876
law 21278
subst 21275 8324 17 21277 21279
addS 17 0
law 21281
subst 21274 20876 168 21280 21282
refl 20872
law 21284
subst 21273 20872 168 21283 21285
subst 21271 20872 20854 21272 21286
refl 267
law 21288
subst 21270 168 20854 21287 21289
subst 21248 21249 21129 21269 21290
refl 21245
law 21292
subst 21247 267 21129 21291 21293
* 1 14926
= 21119 21295
subst 21296 369 19141 19346 21122
subst 21128 21245 21130 21294 21297
subst 21128 21130 21126 21244 21298
subst 21127 21118 21126 21299 21122
+ 5 11320
* 20854 21301
+ 17 11365
* 19141 21303
= 21304 1
+ 8751 20634
+ 21301 21306
+ 8753 20733
+ 21303 21308
= 21309 1
+ 11320 21306
+ 5 21311
+ 11365 21308
+ 17 21313
= 21314 25
= 21313 1
+ 8751 21150
+ 11365 20733
+ 8753 21318
= 21319 20341
refl 21317
law 21321
subst 21320 21150 21124 21154 21322
+ 11365 20341
+ 8753 20313
= 21324 21325
+ 11322 8
+ 11322 1
+ 5 21328
= 21327 21329
all 21330
spec 34 11320 2585
spec 21331 8751 21332
spec 21326 20634 21333
subst 21316 21317 21125 21323 21334
refl 21312
law 21336
subst 21315 21311 21125 21335 21337
+ 21303 1
+ 17 20313
= 21339 21340
spec 18321 11320 18322
spec 21341 21306 21342
subst 21310 21312 21126 21338 21343
* 51 21301
* 17 21301
+ 21345 21346
* 51 21303
* 112 21303
+ 21348 21349
= 21350 1
+ 21301 21346
+ 21303 21349
= 21353 21339
= 21349 1
+ 69 20769
* 112 11365
+ 419 21357
= 21358 1
+ 8751 20769
+ 8753 21357
= 21361 20341
= 21357 1
* 8751 112
spec 8815 112 8816
* 419 127
= 21366 5571
refl 20779
law 21368
subst 21367 69 8751 8806 21369
= 1 21366
spec 20677 112 20678
subst 21371 20779 20769 21372 21369
subst 21363 20779 21364 21370 21373
subst 21363 21364 20634 21365 21374
refl 21360
law 21376
subst 21362 20769 20634 21375 21377
+ 1 21357
= 21358 21379
refl 21356
law 21381
subst 21380 69 8751 8806 21382
subst 21359 21360 21306 21378 21383
* 112 25
+ 419 324
= 21385 21386
spec 19199 5 19200
spec 21387 11320 21388
subst 21355 21356 21306 21384 21389
refl 21352
law 21391
subst 21354 21346 21306 21390 21392
+ 1 21349
= 21350 21394
= 21348 1
+ 233 20438
* 51 11365
+ 10704 21398
= 21399 1
+ 5 20438
+ 17 21398
= 21402 25
spec 56 11320 2585
refl 21401
law 21405
subst 21403 20438 11320 21404 21406
+ 1 21398
= 21399 21408
refl 21397
law 21410
subst 21409 233 5 12151 21411
subst 21400 21401 21301 21407 21412
spec 19771 11320 19772
subst 21396 21397 21301 21413 21414
refl 21347
law 21416
subst 21395 21345 21301 21415 21417
subst 21351 21352 21307 21393 21418
spec 21266 21301 21267
subst 21305 21347 21307 21419 21420
subst 21305 21307 21126 21344 21421
* 20854 13392
* 19141 20965
= 21424 19845
= 20965 1
* 19141 5
* 18548 17
= 21428 1
+ 233 148
+ 10704 146
= 21431 1
+ 5 148
+ 17 146
= 21434 25
refl 21433
law 21436
subst 21435 148 11320 19706 21437
+ 1 146
= 21431 21439
refl 21430
law 21441
subst 21440 233 5 12151 21442
subst 21432 21433 21301 21438 21443
spec 19866 5 19867
subst 21429 21430 21301 21444 21445
= 20965 12093
refl 13392
law 21448
subst 21447 369 19141 19346 21449
subst 21426 21427 21301 21446 21450
refl 21423
law 21452
subst 21425 13392 21301 21451 21453
* 1 20965
= 21115 21455
refl 21109
law 21457
subst 21456 168 20854 21287 21458
subst 21117 21423 21302 21454 21459
subst 21117 21302 21126 21422 21460
subst 21117 21126 21118 21300 21461
subst 21117 21118 15161 21123 21462
subst 21116 21109 15161 21463 21458
* 16688 1
= 21465 20991
= 1 21112
= 21112 1
* 583 369
* 21469 15161
* 590 632
* 21471 16688
* 1 16688
= 21472 21473
spec 9393 369 9394
refl 21470
law 21476
subst 21474 21469 15161 21475 21477
= 1 21472
* 21471 1
* 590 642
= 21480 21481
spec 9422 369 9423
spec 21482 15161 21483
subst 21479 21470 21110 21484 21477
subst 21468 21470 20939 21478 21485
refl 21110
law 21487
subst 21467 21110 20939 21486 21488
refl 20940
law 21490
subst 21466 20939 21110 21489 21491
subst 21114 15161 21109 21464 21492
* 20965 1
* 15710 21494
* 21115 8734
= 21495 21496
* 15756 59
* 639 12366
= 21498 21499
all 21500
* 10679 59
* 1376 70
= 21502 21503
all 21504
all 21505
spec 425 168 2585
spec 21506 583 21507
spec 21501 13392 21508
spec 21497 20974 21509
subst 21108 21111 20940 21493 21510
refl 20995
law 21512
subst 21107 20995 20940 21511 21513
refl 20989
law 21515
subst 21106 20940 20995 21514 21516
subst 20994 20997 20980 21104 21517
+ 20986 1
= 20987 21519
refl 20985
law 21521
subst 21520 20938 20941 2585 21522
subst 20988 20989 20980 21518 21523
+ 20967 1
* 16689 21525
+ 20986 21082
= 21526 21527
* 20955 8
+ 20956 21088
= 21529 21530
all 21531
spec 74 15162 2585
spec 21532 20975 21533
spec 21528 1 21534
subst 20983 20985 20980 21524 21535
mp 20981 20982 21536
intro 21537
mp 20973 20977 21538
intro 21539
mp 20964 2585 21540
intro 21541
gen 21542
mp 20944 20953 21543
intro 21544
dne 21545
mp 20937 2585 21546
intro 21547
gen 21548
mp 20837 20928 21549
intro 21550
dne 21551
mp 20834 2585 21552
intro 21553
gen 21554
mp 449 2585 21555
intro 21556
dne 21557
intro 21558
intro 21559
intro 21560
intro 21561
gen 21562
gen 21563
gen 21564
gen 21565
mp 472 20824 21566
intro 21567
* 13169 69
= 21569 1
* 112 83
* 112 69
* 127 21572
= 21573 1
* 112 12049
* 146 148
= 1 21576
spec 21185 70 21186
refl 421
law 21579
subst 21577 421 21575 21578 21580
= 21573 11832
= 21572 1
* 17 148
= 1 21584
= 21584 1
= 21584 70
refl 12049
law 21588
subst 21587 70 12093 20390 21589
subst 21586 20767 20630 20788 21590
subst 21585 12049 20630 21591 21589
* 17 64
= 21155 1
* 1 69
= 21164 59
refl 21595
law 21597
subst 21596 69 8751 8806 21598
* 12093 5
spec 20384 5 20385
* 70 5
= 21176 12093
refl 21602
law 21604
subst 21603 70 12093 20390 21605
= 1 21176
spec 8774 5 20395
subst 21607 21602 21593 21608 21605
subst 21594 21602 21600 21606 21609
subst 21594 21600 21595 21601 21610
subst 21594 21595 20630 21599 21611
= 21572 324
refl 83
law 21614
subst 21613 59 64 12096 21615
subst 21583 21593 20630 21612 21616
subst 21583 20630 12049 21592 21617
refl 21571
law 21619
subst 21582 83 12049 21618 21620
subst 21574 21575 421 21581 21621
spec 19682 59 19683
subst 21570 21571 421 21622 21623
gen 21624
gen 21625
gen 21626
gen 21627
mp 426 21568 21628
intro 21629
spec 408 1 2585
mp 315 21631 2585
* 17 20279
s 21633
= 1403 21634
imp 21635 89
all 21636
imp 21637 89
s 59
* 6 21639
= 21640 412
spec 21636 21639 2585
s 64
* 193 21643
* 1 1
* 1 21645
s 21646
= 21644 21647
subst 7844 5 193 2585 8102
* 6 5
s 21650
* 15398 21651
= 21652 1
+ 21645 21646
+ 21645 21654
+ 21645 21655
+ 1 21656
+ 1 21657
+ 1 21658
+ 51 21659
+ 51 21660
* 193 193
* 193 21662
s 21663
* 6 6
* 6 21665
s 21666
= 1 21667
= 21667 1
+ 21660 51
+ 410 411
+ 410 21671
+ 410 21672
+ 5 21673
+ 5 21674
+ 5 21675
+ 51 21676
+ 21677 51
= 21678 1
+ 21659 51
+ 51 21680
+ 21676 51
+ 51 21682
= 21683 302
= 21682 1
+ 51 21658
+ 1 21686
spec 19801 21658 19803
+ 21658 51
+ 1 21689
+ 21675 51
+ 5 21691
= 21692 8
= 21691 1
+ 51 21657
+ 1 21695
spec 19801 21657 19803
+ 21657 51
+ 1 21698
+ 21674 51
+ 5 21700
= 21701 8
= 21700 1
+ 51 21656
+ 1 21704
spec 19801 21656 19803
+ 21656 51
+ 1 21707
+ 21673 51
+ 5 21709
= 21710 8
= 21709 1
+ 51 21655
+ 21645 21713
+ 410 302
+ 410 1
+ 51 21716
= 21715 21717
+ 20279 8
+ 20279 1
+ 5 21720
= 21719 21721
all 21722
spec 34 21645 2585
spec 21723 51 21724
spec 21718 21655 21725
+ 21655 51
+ 21645 21727
+ 21672 51
+ 410 21729
= 21730 21716
= 21729 1
+ 51 21654
+ 21645 21733
spec 21718 21654 21725
+ 21654 51
+ 21645 21736
+ 21671 51
+ 410 21738
= 21739 21716
= 21738 1
+ 51 21646
+ 21645 21742
spec 21718 21646 21725
+ 21646 51
+ 21645 21745
+ 411 51
+ 410 21747
= 21748 21716
+ 411 1
+ 1 411
= 21750 21751
spec 15 21646 2585
spec 21752 51 21753
refl 21746
law 21755
subst 21749 21745 21742 21754 21756
+ 21671 1
+ 410 21750
= 21758 21759
+ 20279 5
+ 21761 1
= 21762 21719
all 21763
spec 23 21645 2585
spec 21764 21646 21765
spec 21760 51 21766
subst 21741 21746 21743 21757 21767
subst 21741 21743 21733 21744 21768
refl 21737
law 21770
subst 21740 21736 21733 21769 21771
+ 21672 1
+ 410 21758
= 21773 21774
spec 21764 21654 21765
spec 21775 51 21776
subst 21732 21737 21734 21772 21777
subst 21732 21734 21713 21735 21778
refl 21728
law 21780
subst 21731 21727 21713 21779 21781
+ 21673 1
+ 410 21773
= 21783 21784
spec 21764 21655 21765
spec 21785 51 21786
subst 21712 21728 21714 21782 21787
subst 21712 21714 21704 21726 21788
refl 21708
law 21790
subst 21711 21707 21704 21789 21791
+ 21674 1
+ 5 21783
= 21793 21794
spec 22 21656 18362
spec 21795 51 21796
subst 21703 21708 21705 21792 21797
subst 21703 21705 21695 21706 21798
refl 21699
law 21800
subst 21702 21698 21695 21799 21801
+ 21675 1
+ 5 21793
= 21803 21804
spec 22 21657 18362
spec 21805 51 21806
subst 21694 21699 21696 21802 21807
subst 21694 21696 21686 21697 21808
refl 21690
law 21810
subst 21693 21689 21686 21809 21811
+ 21676 1
+ 5 21803
= 21813 21814
spec 22 21658 18362
spec 21815 51 21816
subst 21685 21690 21687 21812 21817
subst 21685 21687 21660 21688 21818
refl 21681
law 21820
subst 21684 21680 21660 21819 21821
+ 21677 1
+ 51 21813
= 21823 21824
spec 10407 21659 10408
spec 21825 51 21826
subst 21679 21681 21661 21822 21827
s 21660
= 1 21678
+ 21660 0
s 21831
+ 21677 0
s 21833
= 21834 193
add0 21660
law 21836
refl 21832
law 21838
subst 21835 21831 21660 21837 21839
addS 21660 0
law 21841
subst 21679 21832 21829 21840 21842
refl 21670
law 21844
subst 21830 21670 21829 21843 21845
= 21667 193
= 21666 1
+ 1 21645
+ 1 21849
+ 51 21850
* 302 21851
+ 5 410
+ 5 21853
+ 51 21854
* 10403 21855
= 21856 1
+ 1 21655
+ 21851 21858
+ 5 21672
+ 21855 21860
= 21861 1
+ 21850 21858
+ 51 21863
+ 21854 21860
+ 51 21865
= 21866 302
= 21865 1
+ 21849 21858
+ 1 21869
+ 21853 21860
+ 5 21871
= 21872 8
= 21871 1
+ 21645 21858
+ 1 21875
+ 410 21860
+ 5 21877
= 21878 8
+ 410 8
+ 5 21716
= 21880 21881
spec 21723 1 21724
spec 21882 21655 21883
refl 21876
law 21885
subst 21879 21875 21657 21884 21886
+ 21853 1
= 21888 21881
spec 22 21645 18362
spec 21889 21858 21890
subst 21874 21876 21658 21887 21891
refl 21870
law 21893
subst 21873 21869 21658 21892 21894
+ 21854 1
+ 5 21888
= 21896 21897
spec 22 21849 18362
spec 21898 21858 21899
subst 21868 21870 21659 21895 21900
refl 21864
law 21902
subst 21867 21863 21659 21901 21903
+ 21855 1
+ 51 21896
= 21905 21906
spec 10407 21850 10408
spec 21907 21858 21908
subst 21862 21864 21660 21904 21909
* 51 21851
* 1 21851
+ 21911 21912
* 51 21855
* 5 21855
+ 21914 21915
= 21916 1
+ 21851 21912
+ 21855 21915
= 21919 21905
= 21915 1
* 1 21850
+ 52 21922
* 5 21854
+ 8586 21924
= 21925 1
+ 1 21922
+ 5 21924
= 21928 8
= 21924 1
* 1 21849
+ 21645 21931
* 5 21853
+ 410 21933
= 21934 21716
* 5 8
+ 410 59
= 21936 21937
spec 73 1 18461
spec 21938 21645 21939
refl 21932
law 21941
subst 21935 21931 21654 21940 21942
spec 21938 21849 21939
subst 21930 21932 21655 21943 21944
refl 21927
law 21946
subst 21929 21922 21655 21945 21947
+ 1 21924
= 21925 21949
refl 21923
law 21951
subst 21950 52 1 8589 21952
subst 21926 21927 21858 21948 21953
spec 18475 21850 18476
subst 21921 21923 21858 21954 21955
refl 21918
law 21957
subst 21920 21912 21858 21956 21958
+ 1 21915
= 21916 21960
= 21914 1
* 51 21850
+ 20435 21963
* 51 21854
+ 20435 21965
= 21966 1
+ 51 21963
+ 51 21965
= 21969 302
= 21965 1
* 51 21849
+ 55 21972
* 51 21853
+ 233 21974
= 21975 1
+ 1 21972
+ 5 21974
= 21978 8
= 21974 1
* 51 21645
+ 55 21981
* 51 410
+ 233 21983
= 21984 1
+ 1 21981
+ 5 21983
= 21987 8
spec 56 21645 2585
refl 21986
law 21990
subst 21988 21981 21645 21989 21991
+ 1 21983
= 21984 21993
refl 21982
law 21995
subst 21994 55 1 12532 21996
subst 21985 21986 21849 21992 21997
spec 11984 1 11985
spec 11983 21645 21999
subst 21980 21982 21849 21998 22000
refl 21977
law 22002
subst 21979 21972 21849 22001 22003
+ 1 21974
= 21975 22005
refl 21973
law 22007
subst 22006 55 1 12532 22008
subst 21976 21977 21850 22004 22009
spec 11983 21849 21999
subst 21971 21973 21850 22010 22011
refl 21968
law 22013
subst 21970 21963 21850 22012 22014
+ 1 21965
= 21966 22016
refl 21964
law 22018
subst 22017 20435 51 20450 22019
subst 21967 21968 21851 22015 22020
spec 20457 21850 20458
subst 21962 21964 21851 22021 22022
refl 21913
law 22024
subst 21961 21911 21851 22023 22025
subst 21917 21918 21859 21959 22026
spec 10768 1 10769
spec 10767 21851 22028
subst 21857 21913 21859 22027 22029
subst 21857 21859 21660 21910 22030
* 302 21662
* 10403 21665
= 22033 10765
= 21665 1
* 302 302
* 10403 10403
= 22037 1
+ 302 21849
spec 10406 21849 20894
* 1 302
+ 20455 22041
* 51 10403
* 5 10403
+ 22043 22044
= 22045 1
+ 302 22041
+ 10403 22044
= 22048 10404
= 22044 1
+ 52 21645
+ 8586 410
+ 1 410
= 22052 22053
refl 22051
law 22055
subst 22054 52 1 8589 22056
spec 18475 1 18476
subst 22050 22051 21849 22057 22058
refl 22047
law 22060
subst 22049 22041 21849 22059 22061
+ 1 22044
= 22045 22063
= 22043 1
+ 20435 233
= 22066 1
+ 51 55
+ 51 233
= 22069 302
refl 22068
law 22071
subst 22070 55 1 12532 22072
+ 1 233
= 22066 22074
refl 20456
law 22076
subst 22075 20435 51 20450 22077
subst 22067 22068 302 22073 22078
spec 20457 1 20458
subst 22065 20456 302 22079 22080
refl 22042
law 22082
subst 22064 20455 302 22081 22083
subst 22046 22047 22039 22062 22084
spec 10767 302 22028
subst 22038 22042 22039 22085 22086
subst 22038 22039 21851 22040 22087
* 302 193
* 10403 6
= 22090 10765
refl 22089
law 22092
subst 22091 193 302 20917 22093
* 1 6
= 21665 22095
refl 21662
law 22097
subst 22096 193 302 20917 22098
subst 22035 22089 22036 22094 22099
subst 22035 22036 21851 22088 22100
refl 22032
law 22102
subst 22034 21662 21851 22101 22103
* 1 21665
= 21666 22105
refl 21663
law 22107
subst 22106 193 302 20917 22108
subst 21848 22032 21852 22104 22109
subst 21848 21852 21660 22031 22110
refl 21664
law 22112
subst 21847 21663 21660 22111 22113
subst 21669 21829 21670 21846 22114
subst 21669 21670 21661 21828 22115
subst 21668 21664 21661 22116 22113
+ 51 302
+ 51 21849
* 22118 22119
+ 51 10403
+ 51 21853
* 22121 22122
= 22123 1
+ 1 21858
+ 51 22125
+ 22119 22126
+ 5 21860
+ 51 22128
+ 22122 22129
= 22130 1
+ 21849 22126
+ 51 22132
+ 21853 22129
+ 51 22134
= 22135 302
= 22134 1
+ 21645 22126
+ 1 22138
+ 410 22129
+ 5 22140
= 22141 8
= 22140 1
+ 21645 22125
+ 51 22144
+ 410 22128
+ 51 22146
= 22147 302
= 22146 1
spec 21882 21858 21883
subst 22149 21876 21658 21887 22150
refl 22145
law 22152
subst 22148 22144 21658 22151 22153
spec 21718 22125 21725
subst 22143 22145 21686 22154 22155
refl 22139
law 22157
subst 22142 22138 21686 22156 22158
spec 21889 22126 21890
subst 22137 22139 21687 22159 22160
subst 22137 21687 21660 21688 22161
refl 22133
law 22163
subst 22136 22132 21660 22162 22164
+ 22122 1
+ 51 21888
= 22166 22167
spec 10407 21849 10408
spec 22168 22126 22169
subst 22131 22133 21661 22165 22170
* 51 22119
* 302 22119
+ 22172 22173
* 51 22122
* 10403 22122
+ 22175 22176
= 22177 1
+ 22119 22173
+ 22122 22176
= 22180 22166
= 22176 1
+ 1 21654
+ 22119 22183
+ 5 21671
+ 22122 22185
= 22186 1
+ 21849 22183
+ 51 22188
+ 21853 22185
+ 51 22190
= 22191 302
= 22190 1
+ 21645 22183
+ 1 22194
+ 410 22185
+ 5 22196
= 22197 8
spec 21882 21654 21883
refl 22195
law 22200
subst 22198 22194 21858 22199 22201
spec 21889 22183 21890
subst 22193 22195 22125 22202 22203
refl 22189
law 22205
subst 22192 22188 22125 22204 22206
spec 22168 22183 22169
subst 22187 22189 22126 22207 22208
* 1 22119
+ 22172 22210
* 5 22122
+ 22175 22212
= 22213 1
+ 22119 22210
+ 22122 22212
= 22216 22166
= 22212 1
+ 52 21931
+ 8586 21933
= 22220 1
+ 1 21931
+ 5 21933
= 22223 8
refl 22222
law 22225
subst 22224 21931 21654 21940 22226
+ 1 21933
= 22220 22228
refl 22219
law 22230
subst 22229 52 1 8589 22231
subst 22221 22222 22183 22227 22232
spec 18475 21849 18476
subst 22218 22219 22183 22233 22234
refl 22215
law 22236
subst 22217 22210 22183 22235 22237
+ 1 22212
= 22213 22239
= 22175 1
+ 20435 21972
+ 20435 21974
= 22243 1
+ 51 21972
+ 51 21974
= 22246 302
refl 22245
law 22248
subst 22247 21972 21849 22001 22249
= 22243 22005
refl 22242
law 22252
subst 22251 20435 51 20450 22253
subst 22244 22245 22119 22250 22254
spec 20457 21849 20458
subst 22241 22242 22119 22255 22256
refl 22211
law 22258
subst 22240 22172 22119 22257 22259
subst 22214 22215 22184 22238 22260
spec 10767 22119 22028
subst 22182 22211 22184 22261 22262
subst 22182 22184 22126 22209 22263
refl 22179
law 22265
subst 22181 22173 22126 22264 22266
+ 1 22176
= 22177 22268
refl 22174
law 22270
subst 22269 22172 22119 22257 22271
subst 22178 22179 22127 22267 22272
* 22121 1
+ 55 10765
= 22274 22275
spec 10768 302 10769
spec 22276 22119 22277
subst 22124 22174 22127 22273 22278
subst 22124 22127 21661 22171 22279
* 193 1
s 22281
* 22118 22282
* 22121 21651
= 22284 22274
= 21651 1
+ 21849 51
+ 21853 51
= 22288 1
+ 51 21645
+ 1 22290
spec 19801 21645 19803
+ 21645 51
+ 1 22293
+ 410 51
+ 5 22295
= 22296 8
= 21716 22053
spec 15 21645 2585
spec 22298 51 22299
refl 22294
law 22301
subst 22297 22293 22290 22300 22302
spec 21889 51 21890
subst 22289 22294 22291 22303 22304
subst 22289 22291 22119 22292 22305
s 21849
= 1 22288
+ 21849 0
s 22309
+ 21853 0
s 22311
= 22312 193
add0 21849
law 22314
refl 22310
law 22316
subst 22313 22309 21849 22315 22317
addS 21849 0
law 22319
subst 22289 22310 22307 22318 22320
refl 22287
law 22322
subst 22308 22287 22307 22321 22323
= 21651 193
= 21650 1
* 302 1
* 10403 5
= 22328 1
+ 55 21645
+ 233 410
= 22331 22053
refl 22330
law 22333
subst 22332 55 1 12532 22334
spec 10767 1 22028
subst 22329 22330 21849 22335 22336
= 21650 64
refl 22281
law 22339
subst 22338 193 302 20917 22340
subst 22326 22327 21849 22337 22341
refl 22282
law 22343
subst 22325 22281 21849 22342 22344
subst 22286 22307 22287 22324 22345
subst 22286 22287 22119 22306 22346
refl 22283
law 22348
subst 22285 22282 22119 22347 22349
* 1 21651
= 21652 22351
s 193
= 15398 1
+ 302 51
+ 10403 51
= 22356 1
+ 51 20898
+ 51 20870
= 22359 302
refl 22358
law 22361
subst 22360 20898 302 20900 22362
spec 10406 51 20894
subst 22357 22358 22118 22363 22364
s 302
= 1 22356
+ 302 0
s 22368
+ 10403 0
s 22370
= 22371 193
add0 302
law 22373
refl 22369
law 22375
subst 22372 22368 302 22374 22376
addS 302 0
law 22378
subst 22357 22369 22366 22377 22379
refl 22355
law 22381
subst 22367 22355 22366 22380 22382
= 15398 193
refl 22353
law 22385
subst 22384 193 302 20917 22386
subst 22354 22366 22355 22383 22387
subst 22354 22355 22118 22365 22388
* 22353 22282
refl 22390
law 22391
subst 22352 22353 22118 22389 22392
subst 21653 22283 22120 22350 22393
subst 21653 22120 21661 22280 22394
subst 21653 21661 21664 22117 22395
subst 21648 193 5 21649 22396
mp 21641 21642 22397
intro 22398
mp 21638 2585 22399
intro 22400
gen 22401
mp 196 21632 22402
intro 22403
dne 22404
intro 22405
gen 22406
mp 418 21630 22407
intro 22408
spec 8641 1 8642
mp 315 22410 2585
mp 6547 22411 6592
intro 22412
mp 192 6604 22413
intro 22414
gen 22415
mp 409 22409 22416
intro 22417
imp 396 89
all 22419
= 17067 17
imp 22421 89
all 22422
imp 22423 89
imp 22424 89
imp 687 22425
imp 22426 89
imp 22427 89
all 22428
imp 22429 89
* 193 5
spec 386 22431 2585
spec 22430 17 22432
imp 695 89
all 22434
imp 22435 89
spec 22434 1 2585
imp 17074 695
* 452 1
+ 22439 5
= 22440 583
imp 22441 89
all 22442
imp 22443 89
imp 22444 89
imp 14891 22445
imp 22446 89
imp 22447 14900
all 22448
= 389 590
imp 22450 89
all 22451
imp 22452 89
imp 22453 89
imp 257 22454
imp 22455 89
= 590 259
imp 22457 89
all 22458
imp 22459 89
imp 22460 89
imp 257 22461
imp 22462 89
imp 22456 22463
all 22464
all 22465
spec 400 112 2585
spec 22466 17 22467
spec 22449 5 22468
spec 22438 1 22469
mp 396 22470 2585
mp 266 22437 22471
intro 22472
mp 22436 2585 22473
intro 22474
gen 22475
mp 22420 22433 22476
intro 22477
dne 22478
gen 22479
gen 22480
gen 22481
mp 407 22418 22482
intro 22483
mp 395 2585 17213
intro 22485
dne 22486
mp 257 2585 22487
mp 393 2585 2585
intro 22489
intro 22490
mp 395 2585 22491
intro 22492
dne 22493
spec 535 1 2585
= 1 17226
subst 22496 389 127 2585 17234
subst 13355 389 259 17235 22497
mp 260 22495 22498
intro 22499
mp 537 2585 22500
intro 22501
gen 22502
mp 392 22494 22503
intro 22504
dne 22505
mp 263 22488 22506
intro 22507
intro 22508
gen 22509
gen 22510
gen 22511
gen 22512
mp 401 22484 22513
intro 22514
= 375 168
imp 22516 89
all 22517
imp 22518 89
imp 22519 89
imp 373 22520
imp 22521 89
imp 22522 89
all 22523
imp 22524 89
imp 385 22525
all 22526
= 7 168
imp 22528 89
all 22529
imp 22530 89
+ 1403 5
= 22532 0
imp 22533 89
all 22534
imp 22535 89
imp 22536 89
imp 22531 22537
imp 22538 89
imp 22539 89
all 22540
imp 22541 89
ind 385
+ 58 0
= 22544 0
imp 22545 89
all 22546
imp 22547 89
imp 22548 89
imp 306 22549
imp 22550 89
spec 22540 0 2585
mp 306 2585 20839
* 193 0
+ 22554 0
= 22555 0
spec 22546 0 2585
* 6 0
+ 22558 0
= 22559 1
mul0 193
law 22561
add0 22554
law 22563
subst 22560 22554 0 22562 22564
mp 22556 22557 22565
intro 22566
mp 22548 22553 22567
intro 22568
mp 22551 22552 22569
intro 22570
mp 22542 22543 22571
+ 642 5
= 22573 369
imp 22574 89
all 22575
imp 22576 89
imp 22577 89
imp 8116 22578
imp 22579 89
imp 22580 89
all 22581
imp 22582 89
mp 379 2585 2585
intro 22584
intro 22585
mp 381 2585 22586
intro 22587
dne 22588
+ 9707 5
= 22590 632
imp 22591 89
all 22592
imp 22593 89
imp 22594 89
imp 20039 22595
imp 22596 89
imp 22597 89
all 22598
imp 22599 89
= 6 369
imp 22601 89
= 7224 632
imp 22603 89
all 22604
imp 22605 89
+ 642 168
= 22607 369
imp 22608 89
all 22609
imp 22610 89
imp 22611 89
imp 22606 22612
imp 22613 89
spec 22598 6 2585
imp 20869 89
imp 22616 7260
imp 13939 22617
spec 210 6 2585
spec 22618 369 22619
mp 16425 22620 2585
mp 22602 22621 2585
mp 22606 2585 22622
+ 374 6
= 22624 168
spec 22609 1 2585
+ 639 168
= 22627 1
s 375
s 17256
= 22630 193
refl 22629
law 22632
subst 22631 375 17 2585 22633
addS 374 5
law 22635
subst 22628 22629 168 22634 22636
mp 22625 22626 22637
intro 22638
mp 22611 22623 22639
intro 22640
mp 22614 22615 22641
intro 22642
mp 22600 2585 22643
intro 22644
+ 642 0
= 22646 369
imp 22647 89
all 22648
imp 22649 89
imp 22650 89
imp 9572 22651
imp 22652 89
spec 22598 0 2585
spec 306 112 2585
mp 9572 2585 22655
* 369 193
+ 22657 0
= 22658 168
spec 22648 193 2585
+ 17659 0
= 22661 1
+ 374 369
= 17504 1
+ 64 1
+ 64 168
= 22665 22666
= 1 632
= 1 168
refl 6
law 22670
subst 22669 6 369 2585 22671
refl 369
law 22673
subst 22668 369 6 22672 22674
+ 58 6
refl 22676
law 22677
subst 22667 6 369 22675 22678
subst 22664 22624 168 22637 22679
mulS 369 1
law 22681
add0 22657
law 22683
subst 22662 22657 22663 22682 22684
subst 22662 22663 168 22680 22685
mp 22659 22660 22686
intro 22687
mp 22650 22656 22688
intro 22689
mp 22653 22654 22690
intro 22691
mp 22600 2585 22692
intro 22693
mp 22602 22645 22694
intro 22695
dne 22696
mp 22600 2585 22697
intro 22698
gen 22699
mp 378 22589 22700
intro 22701
dne 22702
intro 22703
mp 381 2585 17395
intro 22705
dne 22706
mp 373 22704 22707
mp 22583 2585 22708
intro 22709
gen 22710
mp 384 2585 22711
intro 22712
dne 22713
intro 22714
gen 22715
mp 22527 22572 22716
gen 22717
mp 387 22515 22718
intro 22719
imp 7265 354
imp 315 22721
all 22722
imp 22723 358
imp 22724 89
imp 22725 89
imp 315 22726
imp 22727 89
imp 22728 89
all 22729
imp 22730 89
imp 366 22731
all 22732
imp 6520 354
imp 315 22734
all 22735
imp 22736 200
imp 22737 89
imp 22738 89
imp 315 22739
imp 22740 89
imp 22741 89
all 22742
imp 22743 89
ind 366
= 59 168
imp 22746 89
all 22747
imp 22748 89
imp 6520 22749
imp 315 22750
all 22751
imp 102 89
imp 22752 22753
imp 22754 89
imp 22755 89
imp 306 22756
imp 22757 89
spec 22742 193 2585
= 302 0
imp 22760 89
all 22761
imp 22762 89
spec 181 0 2585
imp 108 315
imp 311 22765
all 22766
spec 125 51 2585
spec 22767 1 22768
spec 22766 0 22769
mp 315 22770 2585
mp 6520 22771 2585
mp 22763 22764 22772
intro 22773
dne 22774
intro 22775
intro 22776
gen 22777
mp 22752 2585 22778
mp 102 22779 2589
intro 22780
mp 22755 22553 22781
intro 22782
mp 22758 22759 22783
intro 22784
mp 22744 22745 22785
= 8 632
imp 22787 89
all 22788
imp 22789 89
imp 22790 354
imp 315 22791
all 22792
imp 706 89
imp 22793 22794
imp 22795 89
imp 22796 89
imp 315 22797
imp 22798 89
imp 22799 89
all 22800
imp 22801 89
* 5 168
= 302 22803
imp 22804 89
all 22805
imp 22806 89
* 17 369
= 59 22808
imp 22809 89
all 22810
imp 22811 89
imp 7265 22812
imp 315 22813
all 22814
= 113 22803
imp 22816 89
all 22817
imp 22818 89
imp 22819 89
imp 22815 22820
imp 22821 89
imp 22822 89
imp 22807 22823
imp 22824 89
spec 22800 22095 2585
= 302 168
imp 22827 89
all 22828
imp 22829 89
spec 322 1 2585
spec 321 6 22831
mp 315 22832 2585
spec 306 5 2585
mp 22830 22833 22834
mp 22807 2585 22835
imp 22669 89
= 70 112
imp 22838 89
all 22839
imp 22840 89
= 70 148
imp 22842 89
all 22843
imp 22844 89
imp 22841 22845
spec 335 1 2585
spec 334 5 22847
spec 22846 168 22848
imp 434 487
imp 315 22850
spec 22851 1 2585
mp 315 22852 2585
spec 337 17 20161
spec 209 168 17746
mp 7265 22855 2585
mp 22837 22856 2585
mp 373 22854 22857
mp 350 22853 22858
mp 354 22849 22859
mp 22812 2585 22860
intro 22861
= 64 22803
spec 22810 5 2585
= 12093 22808
subst 6589 1 168 2585 6591
* 1 369
= 374 22867
spec 66 168 2585
spec 22868 5 22869
subst 22865 168 1 22866 22870
mp 22863 22864 22871
intro 22872
mp 22812 2585 22873
intro 22874
mp 22837 22862 22875
intro 22876
dne 22877
intro 22878
intro 22879
gen 22880
mp 22815 2585 22881
= 8 22803
imp 22883 89
all 22884
imp 22885 89
spec 16215 1 16216
spec 17901 22095 22887
mp 121 22888 2585
spec 345 1 2585
spec 344 6 22890
mp 22830 22891 22834
mp 22886 22889 22892
mp 22819 22882 22893
intro 22894
mp 22822 22836 22895
intro 22896
mp 22825 22826 22897
intro 22898
intro 22899
mp 121 2585 2585
intro 22901
intro 22902
mp 359 2585 22903
intro 22904
dne 22905
mp 121 22900 22906
intro 22907
mp 357 2585 2585
intro 22909
intro 22910
mp 359 2585 22911
intro 22912
dne 22913
mp 357 22908 22914
intro 22915
mp 360 2585 2585
intro 22917
intro 22918
mp 362 2585 22919
intro 22920
dne 22921
mp 360 22916 22922
intro 22923
mp 362 2585 16386
intro 22925
dne 22926
mp 315 22924 22927
intro 22928
mp 363 22929 2585
mp 22802 2585 22930
intro 22931
gen 22932
mp 365 2585 22933
intro 22934
dne 22935
intro 22936
gen 22937
mp 22733 22786 22938
gen 22939
mp 368 22720 22940
intro 22941
+ 18415 1
= 22943 69
imp 22944 89
all 22945
imp 22946 89
= 25 18415
imp 22948 89
all 22949
imp 22950 89
= 113 19186
imp 22952 89
all 22953
imp 22954 89
+ 19186 1
= 22956 5
imp 22957 89
all 22958
imp 22959 89
imp 22960 121
imp 22955 22961
spec 17902 8586 17903
spec 22962 59 22963
= 5 8586
spec 17753 8586 17754
= 1 18415
refl 8586
law 22968
subst 22967 8586 5 18433 22969
mp 22965 22966 22970
mp 22951 22964 22971
= 22956 148
imp 22973 89
all 22974
imp 22975 89
imp 315 22976
imp 7853 22977
= 147 3008
imp 22979 89
all 22980
imp 22981 89
imp 108 22982
imp 7909 22983
all 22984
= 2269 112
imp 22986 89
all 22987
imp 22988 89
+ 5572 1
= 22990 148
imp 22991 89
all 22992
imp 22993 89
imp 108 22994
imp 22989 22995
all 22996
all 22997
spec 157 5 2585
spec 22998 5 22999
spec 22985 51 23000
spec 22978 1 23001
mp 8294 23002 16419
mp 315 23003 2585
mp 22947 22972 23004
intro 23005
gen 23006
gen 23007
mp 346 22942 23008
intro 23009
+ 20872 1
= 23011 20870
imp 23012 89
all 23013
imp 23014 89
= 10840 18
imp 23016 89
all 23017
imp 23018 89
imp 23019 17899
all 23020
spec 166 5 2585
spec 23021 1 23022
spec 164 51 23023
= 169 20870
imp 23025 89
all 23026
imp 23027 89
= 23011 168
imp 23029 89
all 23030
imp 23031 89
+ 19329 1
= 23033 369
imp 23034 89
all 23035
imp 23036 89
= 23033 5
imp 23038 89
all 23039
imp 23040 89
imp 13939 23041
imp 23037 23042
+ 18570 1
= 23044 17
imp 23045 89
all 23046
imp 23047 89
= 23044 5
imp 23049 89
all 23050
imp 23051 89
imp 108 23052
imp 23048 23053
all 23054
spec 125 20870 2585
spec 23055 6 23056
spec 23043 20898 23057
= 20870 6
imp 20874 23041
spec 110 20870 2585
spec 23060 6 23061
subst 22669 6 10403 20887 22671
subst 20874 10403 6 23063 20871
mp 23059 23062 23064
mp 23032 23058 23065
= 7 20870
imp 23067 89
all 23068
imp 23069 89
= 736 168
imp 23071 89
all 23072
imp 23073 89
imp 186 13939
imp 23074 23075
spec 13944 193 13945
spec 23076 20898 23077
mp 173 23078 2585
= 193 20898
imp 20897 186
spec 110 193 2585
spec 23081 20898 23082
subst 20901 20898 302 20900 20915
subst 20897 302 20898 23084 20917
mp 23080 23083 23085
mp 23070 23079 23086
mp 23028 23066 23087
mp 23015 23024 23088
intro 23089
gen 23090
gen 23091
mp 339 23010 23092
intro 23093
= 11832 419
imp 23095 89
all 23096
imp 23097 89
* 112 64
= 23099 69
spec 23096 64 2585
* 127 8751
= 23102 1
* 324 5
* 3008 17
= 23105 12093
refl 23104
law 23107
subst 23106 324 17 2585 23108
= 1 23105
spec 11817 1 11818
spec 19231 5 23111
subst 23110 23104 23099 23112 23108
subst 23103 23104 69 23109 23113
mp 23100 23101 23114
intro 23115
mp 23098 2585 23116
intro 23117
gen 23118
mp 327 2585 23119
intro 23120
dne 23121
intro 23122
gen 23123
gen 23124
gen 23125
mp 336 23094 23126
intro 23127
+ 20435 1
= 23129 69
imp 23130 89
all 23131
imp 23132 89
= 302 20435
imp 23134 89
all 23135
imp 23136 89
= 23129 5
imp 23138 89
all 23139
imp 23140 89
imp 23141 315
imp 23137 23142
spec 22767 20435 22768
spec 23143 59 23144
= 51 20435
= 51 1
imp 23147 315
spec 110 51 2585
spec 23148 20435 23149
= 1 20435
refl 20435
law 23152
subst 23151 20435 51 20450 23153
mp 23146 23150 23154
mp 23137 23145 23155
= 23129 148
imp 23157 89
all 23158
imp 23159 89
imp 315 23160
imp 564 23161
= 17959 3008
imp 23163 89
all 23164
imp 23165 89
imp 108 23166
imp 430 23167
all 23168
spec 17974 5 17975
spec 23169 51 23170
spec 23162 1 23171
mp 311 23172 2585
mp 315 23173 2585
mp 23133 23156 23174
intro 23175
intro 23176
gen 23177
gen 23178
mp 323 23128 23179
intro 23180
imp 97 306
spec 175 0 2585
spec 23182 1 23183
mp 97 23184 6553
gen 23185
mp 307 23181 23186
intro 23187
= 51 240
imp 23189 89
all 23190
imp 23191 89
imp 23192 89
imp 238 23193
imp 23194 89
= 51 259
imp 23196 89
all 23197
imp 23198 89
imp 23199 89
imp 257 23200
imp 23201 89
= 51 278
imp 23203 89
all 23204
imp 23205 89
imp 23206 89
imp 276 23207
imp 23208 89
imp 23202 23209
imp 251 23210
all 23211
all 23212
imp 23195 89
imp 23213 23214
imp 23215 89
imp 23216 89
imp 23195 23217
imp 23218 89
imp 23219 89
all 23220
imp 23221 89
spec 299 51 2585
s 20435
= 232 23224
imp 23225 89
all 23226
imp 23227 89
* 1 23224
+ 23229 51
= 51 23230
imp 23231 89
all 23232
imp 23233 89
imp 23234 89
imp 23228 23235
imp 23236 89
* 168 51
s 23238
= 7 23239
imp 23240 89
all 23241
imp 23242 89
* 1 23239
+ 23244 5
= 51 23245
imp 23246 89
all 23247
imp 23248 89
imp 23249 89
imp 23243 23250
imp 23251 89
* 270 51
s 23253
= 269 23254
imp 23255 89
all 23256
imp 23257 89
* 1 23254
+ 23259 267
= 51 23260
imp 23261 89
all 23262
imp 23263 89
imp 23264 89
imp 23258 23265
imp 23266 89
imp 23252 23267
imp 251 23268
all 23269
all 23270
imp 23237 89
imp 23271 23272
imp 23273 89
imp 23274 89
imp 23237 23275
imp 23276 89
spec 23220 51 2585
+ 231 0
= 23279 23224
spec 23226 0 2585
= 23279 1
+ 51 51
= 1 23224
= 23224 1
= 1 23283
= 23283 1
+ 51 0
s 23288
= 23289 193
refl 23289
law 23291
subst 23290 23288 51 8124 23292
addS 51 0
law 23294
subst 23287 23289 231 23293 23295
refl 23283
law 23297
subst 23286 23283 231 23296 23298
= 23224 193
refl 23224
law 23301
subst 23300 20435 51 20450 23302
subst 23285 231 23283 23299 23303
subst 23284 23224 23283 23304 23302
+ 23283 0
add0 23283
law 23307
= 23279 20903
refl 23279
law 23310
subst 23309 231 23283 23299 23311
subst 23282 23306 23283 23308 23312
subst 23282 23283 23224 23305 23313
mp 23280 23281 23314
intro 23315
mp 23228 2585 23316
* 0 23224
+ 23318 51
= 51 23319
spec 23232 0 2585
= 1 23319
= 23319 1
+ 0 51
spec 3 51 2585
= 23319 20898
= 23318 1
* 0 23283
spec 49 23283 2585
= 23318 48
refl 23318
law 23331
subst 23330 23224 23283 23304 23332
subst 23327 23328 0 23329 23333
refl 23319
law 23335
subst 23326 23318 0 23334 23336
subst 23323 23324 51 23325 23337
subst 23322 23319 51 23338 23336
mp 23320 23321 23339
intro 23340
mp 23234 23317 23341
intro 23342
mp 23237 2585 23343
mp 23271 2585 16468
mp 23237 23345 23343
intro 23346
mp 23274 23344 23347
intro 23348
mp 23277 23278 23349
intro 23350
mp 23222 23223 23351
intro 23352
mp 301 23188 23353
intro 23354
imp 117 89
= 221 220
* 112 193
= 220 23358
imp 23359 7306
imp 1770 23360
= 23358 221
= 112 5
imp 23362 23363
imp 17899 23364
all 23365
spec 226 5 2585
spec 23366 17 23367
spec 23361 1 23368
imp 22794 434
spec 206 17 2585
spec 23370 5 23371
mp 23356 23372 2585
mp 446 23369 23373
* 112 6
= 1 23375
refl 220
law 23377
subst 23376 220 221 2585 23378
mp 23357 23374 23379
subst 7844 5 17 23380 8102
mp 37 2585 23381
intro 23382
= 23358 220
imp 23384 7304
imp 132 23385
* 127 193
= 23387 221
= 127 5
imp 23388 23389
imp 16212 23390
all 23391
spec 226 17 2585
spec 23392 5 23393
spec 23386 1 23394
mp 117 23395 2585
mp 222 23396 2585
mp 37 2585 23397
intro 23398
mp 23356 23383 23399
intro 23400
dne 23401
intro 23402
gen 23403
gen 23404
gen 23405
mp 230 23355 23406
intro 23407
= 22095 0
= 127 128
= 1 8413
refl 8332
law 23412
subst 23411 8332 112 19336 23413
subst 23410 0 1 6592 23414
subst 8742 113 17 2585 23415
intro 23416
= 22665 0
= 12082 0
imp 23419 191
spec 218 64 2585
spec 23420 1 23421
+ 8751 5
= 23423 1
= 1 22803
mulS 1 5
law 23426
refl 22095
law 23428
subst 23425 22095 22665 23427 23429
subst 23424 22095 0 2585 23430
mp 23418 23422 23431
mp 191 23417 23432
intro 23433
+ 23375 22095
+ 23375 0
= 23435 23436
+ 1 22803
= 23438 20903
= 22803 0
imp 23439 23440
+ 1 22808
= 23442 13
= 22808 5
imp 23443 23444
all 23445
spec 46 22095 2585
spec 23446 0 23447
spec 23441 23375 23448
* 127 168
+ 23450 22803
= 23451 1
* 113 6
* 10839 168
= 23454 1
* 17 6
* 112 168
= 23457 1
+ 23450 0
= 1 23459
add0 23375
law 23461
refl 23436
law 23463
subst 23460 23436 23375 23462 23464
= 1 23450
refl 23375
law 23467
subst 23466 23375 23456 2585 23468
subst 23458 23375 23436 23465 23469
* 1 168
= 23454 23471
refl 23453
law 23473
subst 23472 113 17 2585 23474
subst 23455 23456 23436 23470 23475
+ 11320 112
+ 64 23477
+ 1 23478
= 1 23454
* 16222 10403
+ 5 127
* 23482 20854
= 23483 1
+ 1 64
+ 23485 23477
+ 21129 1
+ 5 12082
= 23487 23488
spec 22 64 18362
spec 23489 23477 23490
* 1 10403
* 112 10403
+ 23492 23493
* 5 20854
* 127 20854
+ 23495 23496
= 23497 1
+ 23485 23493
+ 21129 23496
= 23500 23487
= 23496 1
+ 112 11320
spec 18788 11320 18789
+ 19186 148
* 127 51
+ 23506 146
= 23507 1
+ 112 148
+ 127 146
= 23510 128
refl 23509
law 23512
subst 23511 148 11320 19706 23513
= 23507 21439
spec 53 112 2585
refl 23505
law 23517
subst 23515 19186 112 23516 23518
subst 23508 23509 23503 23514 23519
* 127 302
+ 23506 11832
= 23521 23522
spec 21207 51 21208
spec 23523 5 23524
subst 23502 23505 23503 23520 23525
subst 23502 23503 23477 23504 23526
refl 23499
law 23528
subst 23501 23493 23477 23527 23529
+ 1 23496
= 23497 23531
= 23495 1
+ 52 64
+ 8586 8751
+ 1 8751
= 23535 23536
refl 23534
law 23538
subst 23537 52 1 8589 23539
spec 18475 5 18476
subst 23533 23534 23485 23540 23541
refl 23494
law 23543
subst 23532 23492 23485 23542 23544
subst 23498 23499 23486 23530 23545
* 23482 1
+ 59 11832
= 23547 23548
spec 79 112 18486
spec 23549 10403 23550
subst 23484 23494 23486 23546 23551
subst 23484 23486 23479 23491 23552
* 16222 6
* 23482 168
= 23555 23547
refl 23554
law 23557
subst 23556 6 10403 20887 23558
spec 18788 1 18789
subst 23472 113 16222 23560 23474
subst 23455 23554 23481 23559 23561
subst 23455 23481 23479 23553 23562
subst 23480 23453 23479 23563 23474
+ 23477 23485
+ 11365 127
+ 23566 21129
= 23567 1
+ 64 112
+ 1 23569
+ 11320 23570
+ 8751 127
+ 5 23572
+ 11365 23573
= 23574 1
+ 11320 23569
+ 1 23576
+ 11365 23572
+ 5 23578
= 23579 8
+ 11365 12082
+ 8751 20313
= 23581 23582
spec 21331 64 21332
spec 23583 112 23584
refl 23577
law 23586
subst 23580 23576 23478 23585 23587
spec 21331 1 21332
spec 20315 23569 23589
subst 23575 23577 23479 23588 23590
+ 112 23485
+ 11320 23592
+ 127 21129
+ 11365 23594
= 23595 20313
= 23594 1
+ 112 64
+ 1 23598
+ 127 8751
+ 5 23600
= 23601 8
spec 18788 64 18789
refl 23599
law 23604
subst 23602 23598 23569 23603 23605
spec 18809 64 18810
subst 23597 23599 23570 23606 23607
refl 23593
law 23609
subst 23596 23592 23570 23608 23610
+ 23566 1
+ 11365 128
= 23612 23613
+ 11322 5
+ 23615 1
= 23616 21327
all 23617
spec 23 11320 2585
spec 23618 112 23619
spec 23614 23485 23620
subst 23568 23593 23571 23611 23621
subst 23568 23571 23479 23591 23622
+ 23477 22095
+ 23566 22803
= 23625 23612
= 22803 1
= 22803 59
subst 23628 6 10403 20887 23429
subst 23627 23492 23485 23542 23629
refl 23624
law 23631
subst 23626 22095 23485 23630 23632
= 23451 23438
= 23450 1
= 23450 11832
subst 23636 6 10403 20887 23468
subst 23635 23493 23477 23527 23637
refl 23435
law 23639
subst 23634 23375 23477 23638 23640
subst 23452 23624 23565 23633 23641
subst 23452 23565 23479 23623 23642
subst 23452 23479 23453 23564 23643
subst 23452 23453 23436 23476 23644
mp 23437 23449 23645
mp 23409 23434 23646
mp 7304 2585 23647
intro 23648
gen 23649
mp 116 2585 23650
intro 23651
dne 23652
intro 23653
intro 23654
gen 23655
gen 23656
gen 23657
mp 227 23408 23658
intro 23659
+ 5 193
= 23661 0
= 193 0
imp 23662 23663
imp 217 23664
all 23665
= 20903 0
imp 23667 890
ind 217
mp 23668 23669 14753
= 9 0
nz 8
law 23672
s 18
= 23674 1
+ 17 6
= 1 23676
addS 5 1
law 23678
refl 23661
law 23680
subst 23677 23661 9 23679 23681
subst 23675 23661 0 2585 23682
mp 23671 23673 23683
intro 23684
dne 23685
intro 23686
intro 23687
gen 23688
mp 23666 23670 23689
gen 23690
mp 219 23660 23691
intro 23692
spec 15379 1 15380
mp 108 23694 2585
mp 187 23695 2585
mp 186 14759 23696
mp 204 23697 2585
mp 8289 14755 23698
intro 23699
dne 23700
intro 23701
intro 23702
gen 23703
gen 23704
mp 215 23693 23705
intro 23706
spec 1763 1 2585
= 7411 1
= 1 133
refl 135
law 23711
subst 23710 135 17 2585 23712
subst 7332 17 135 23713 7334
= 7411 128
+ 51 16222
+ 112 193
+ 127 6
= 1 23718
= 23718 1
+ 112 302
+ 127 10403
= 23722 1
+ 51 113
+ 51 10839
= 23725 302
refl 23724
law 23727
subst 23726 113 16222 23560 23728
+ 127 302
+ 51 128
= 23730 23731
spec 18800 51 18801
spec 23732 1 23733
subst 23723 23724 23716 23729 23734
= 23718 128
refl 23717
law 23737
subst 23736 193 302 20917 23738
subst 23720 23721 23716 23735 23739
subst 23719 23717 23716 23740 23738
+ 19141 1
+ 18548 5
= 23743 1
+ 18548 1
= 23745 23731
spec 10407 112 10408
spec 23746 1 23747
subst 23744 23724 23716 23729 23748
= 7411 13
refl 736
law 23751
subst 23750 369 19141 19346 23752
subst 23709 23742 23716 23749 23753
subst 23709 23716 23717 23741 23754
subst 23715 193 5 21649 23755
subst 23709 135 17 23714 23756
mp 1728 23708 23757
intro 23758
mp 1765 2585 23759
intro 23760
gen 23761
mp 196 6605 23762
intro 23763
dne 23764
mp 1731 2585 23765
intro 23766
= 112 113
= 1 8332
refl 8324
law 23770
subst 23769 8324 17 21277 23771
subst 23768 0 1 6592 23772
subst 7308 25 5 2585 23773
mp 37 2585 23774
intro 23775
dne 23776
mp 1731 2585 23777
intro 23778
mp 192 23767 23779
intro 23780
dne 23781
mp 1731 2585 23782
intro 23783
gen 23784
mp 107 2585 23785
intro 23786
dne 23787
intro 23788
intro 23789
gen 23790
gen 23791
mp 211 23707 23792
intro 23793
imp 1314 7233
all 23795
imp 206 23796
all 23797
imp 97 89
imp 23799 6520
all 23800
ind 206
mp 97 2585 6553
intro 23803
dne 23804
intro 23805
gen 23806
mp 23801 23802 23807
spec 175 1 2585
spec 174 17 23809
spec 23370 1 2585
= 633 6
imp 23812 89
all 23813
imp 23814 89
imp 706 23815
spec 175 17 2585
spec 23816 1 23817
mp 121 23818 2585
subst 7313 193 5 21649 23819
mp 1731 2585 23820
intro 23821
mp 358 23811 23822
mp 350 23810 23823
subst 22790 193 5 21649 23824
mp 6408 2585 23825
intro 23826
gen 23827
mp 196 6605 23828
intro 23829
dne 23830
mp 7233 2585 23831
intro 23832
spec 97 6 2585
subst 7265 0 1 6592 23834
mp 7233 2585 23835
intro 23836
mp 192 23833 23837
intro 23838
dne 23839
intro 23840
gen 23841
intro 23842
gen 23843
mp 23798 23808 23844
mp 207 23794 23845
intro 23846
imp 23663 89
= 6 193
imp 23849 89
all 23850
imp 23851 89
imp 23848 23852
imp 198 23853
all 23854
imp 890 89
= 0 193
imp 23857 89
all 23858
imp 23859 89
imp 23856 23860
ind 198
mp 890 2585 6556
intro 23863
dne 23864
intro 23865
mp 23861 23862 23866
= 193 193
spec 23850 1 2585
refl 193
law 23870
mp 23868 23869 23871
intro 23872
intro 23873
intro 23874
gen 23875
mp 23855 23867 23876
mp 199 23847 23877
intro 23878
spec 110 1 2585
spec 109 5 23880
subst 7844 5 1 2585 8102
mp 6589 23881 23882
mp 204 14760 23883
mp 8289 14755 23884
intro 23885
intro 23886
gen 23887
gen 23888
mp 190 23879 23889
intro 23890
nz 1
law 23892
= 23661 8322
+ 1 6
= 23895 20903
= 6 0
imp 23896 23897
+ 1 168
= 23899 13
= 168 5
imp 23900 23901
all 23902
spec 46 193 2585
spec 23903 0 23904
spec 23898 5 23905
= 23676 1
= 1 8324
refl 8322
law 23909
subst 23908 8322 5 8581 23910
subst 20853 5 8322 23911 2585
+ 17 10403
= 23913 1
+ 17 302
= 23915 20863
spec 18643 51 18644
spec 23916 1 23917
subst 23914 10405 20850 20861 23918
= 23676 25
subst 23920 193 302 20917 23681
subst 23907 19800 20850 23919 23921
subst 23907 20850 7 20892 23922
subst 23907 7 8322 23912 23923
mp 23894 23906 23924
mp 23663 23893 23925
mp 89 2585 23926
intro 23927
gen 23928
mp 179 2585 23929
intro 23930
dne 23931
intro 23932
gen 23933
mp 182 23891 23934
intro 23935
spec 23072 1 2585
+ 369 5
= 23938 193
= 1 135
refl 25
law 23941
subst 23940 25 5 2585 23942
subst 7844 5 25 23943 8102
= 23938 1
+ 51 42
s 25
s 135
= 1 23948
= 23948 1
+ 42 51
+ 5 112
+ 23952 51
= 23953 1
+ 1 20854
spec 19801 17 19803
+ 1 20872
+ 5 19329
= 23958 8
refl 23957
law 23960
subst 23959 20872 20854 21272 23961
+ 23952 1
= 23963 18641
spec 22 17 18362
spec 23964 51 23965
subst 23954 23957 23955 23962 23966
subst 23954 23955 23946 23956 23967
s 42
= 1 23953
+ 42 0
s 23971
+ 23952 0
s 23973
= 23974 193
add0 42
law 23976
refl 23972
law 23978
subst 23975 23971 42 23977 23979
addS 42 0
law 23981
subst 23954 23972 23969 23980 23982
refl 23951
law 23984
subst 23970 23951 23969 23983 23985
= 23948 193
spec 16223 1 16224
refl 23947
law 23989
subst 23987 25 42 23988 23990
subst 23950 23969 23951 23986 23991
subst 23950 23951 23946 23968 23992
subst 23949 23947 23946 23993 23990
+ 19141 5
= 23995 1
+ 51 135
= 23997 302
refl 20863
law 23999
subst 23998 25 42 23988 24000
= 23742 23724
spec 10407 17 10408
spec 24002 1 24003
subst 23996 20863 23946 24001 24004
= 23938 13
refl 169
law 24007
subst 24006 168 20854 21287 24008
subst 23945 20862 23946 24005 24009
subst 23945 23946 23947 23994 24010
subst 23939 25 5 23944 24011
mp 170 23937 24012
intro 24013
mp 23074 2585 24014
intro 24015
gen 24016
mp 107 2585 24017
intro 24018
dne 24019
intro 24020
gen 24021
gen 24022
mp 176 23936 24023
intro 24024
spec 130 1 2585
+ 113 5
= 24027 18
= 10840 113
= 10839 112
imp 24029 24030
= 15918 8
= 15917 5
imp 24032 24033
all 24034
spec 40 113 2585
spec 24035 17 24036
spec 24031 5 24037
+ 10839 17
= 24039 1
+ 1 23952
+ 133 5
= 1 24042
= 24042 1
+ 17 127
+ 24045 5
= 24046 1
+ 5 16222
spec 32 112 18659
+ 17 10839
= 24050 25
refl 18641
law 24052
subst 24051 113 16222 23560 24053
+ 24045 1
+ 17 128
= 24055 24056
spec 18321 112 18322
spec 24057 1 24058
subst 24047 18641 24048 24054 24059
subst 24047 24048 24041 24049 24060
= 24042 13
spec 18788 5 18789
refl 159
law 24064
subst 24062 135 23952 24063 24065
subst 24044 23963 24041 24061 24066
subst 24043 159 24041 24067 24065
+ 16222 5
+ 23482 17
= 24070 1
+ 1 135
+ 5 133
= 24073 8
refl 24072
law 24075
subst 24074 135 23952 24063 24076
+ 23482 1
= 24078 18808
spec 22 112 18362
spec 24079 5 24080
subst 24071 24072 24041 24077 24081
= 24039 42
refl 24027
law 24084
subst 24083 113 16222 23560 24085
subst 24040 24069 24041 24082 24086
subst 24040 24041 159 24068 24087
subst 24040 159 18 2585 24088
mp 24028 24038 24089
mp 114 24026 24090
intro 24091
mp 132 2585 24092
intro 24093
gen 24094
mp 162 2585 24095
intro 24096
dne 24097
intro 24098
gen 24099
gen 24100
gen 24101
mp 167 24025 24102
intro 24103
+ 11821 1
= 24105 146
imp 24106 89
all 24107
imp 24108 89
+ 11823 1
= 24110 11821
imp 24111 89
all 24112
imp 24113 89
+ 11320 11832
+ 11821 24115
= 24116 146
spec 24112 24115 2585
+ 11365 64
+ 11823 24119
= 24120 3007
= 1 18219
refl 546
law 24123
subst 24122 546 127 2585 24124
subst 13354 127 546 24125 13445
* 18219 5
+ 11365 24127
+ 11823 24128
* 18219 1
= 24129 24130
= 1 10839
refl 113
law 24133
subst 24132 113 17 2585 24134
subst 7332 17 113 24135 7334
= 24129 1
+ 11320 11322
+ 5434 24138
+ 64 24139
* 546 113
* 18219 10839
= 1 24142
= 24142 1
+ 5 435
* 24145 16222
+ 17 583
* 24147 23482
= 24148 1
+ 64 11320
+ 5434 11322
+ 24150 24151
+ 8751 11365
+ 9399 11338
+ 24153 24154
= 24155 1
+ 11320 24151
+ 64 24157
+ 11365 24154
+ 8751 24159
= 24160 12082
+ 11365 18293
+ 9399 20313
= 24162 24163
spec 21331 5434 21332
spec 24164 11322 24165
refl 24158
law 24167
subst 24161 24157 24139 24166 24168
+ 24153 1
= 24170 23582
spec 12995 11320 12996
spec 24171 24151 24172
subst 24156 24158 24140 24169 24173
* 5 16222
* 435 16222
+ 24175 24176
* 17 23482
* 583 23482
+ 24178 24179
= 24180 1
+ 24150 24176
+ 24153 24179
= 24183 24170
= 24179 1
+ 5859 11821
+ 5435 11823
= 24187 1
+ 5434 11821
+ 9399 11823
= 24190 18293
refl 24189
law 24192
subst 24191 11821 11322 11826 24193
+ 1 11823
= 24187 24195
refl 24186
law 24197
subst 24196 5859 5434 11872 24198
subst 24188 24189 24151 24194 24199
* 583 8
+ 5435 5919
= 24201 24202
spec 11946 1 11947
spec 24203 112 24204
subst 24185 24186 24151 24200 24205
refl 24182
law 24207
subst 24184 24176 24151 24206 24208
+ 1 24179
= 24180 24210
= 24178 1
+ 59 11320
+ 69 11365
= 24214 21151
refl 24213
law 24216
subst 24215 59 64 12096 24217
spec 72 112 12516
subst 24212 24213 24150 24218 24219
refl 24177
law 24221
subst 24211 24175 24150 24220 24222
subst 24181 24182 24152 24209 24223
* 24147 1
+ 70 5919
= 24225 24226
spec 12130 435 12131
spec 24227 16222 24228
subst 24149 24177 24152 24224 24229
subst 24149 24152 24140 24174 24230
* 24145 113
* 24147 10839
= 24233 24225
refl 24232
law 24235
subst 24234 113 16222 23560 24236
* 1 10839
= 24142 24238
spec 10508 5 10509
refl 24141
law 24241
subst 24239 546 24145 24240 24242
subst 24144 24232 24146 24237 24243
subst 24144 24146 24140 24231 24244
subst 24143 24141 24140 24245 24242
+ 5434 11320
+ 64 24247
+ 11322 24248
+ 9399 11365
+ 8751 24250
+ 11338 24251
= 24252 1
+ 11322 24247
+ 64 24254
+ 11338 24250
+ 8751 24256
= 24257 12082
= 24256 1
+ 11322 11320
+ 5434 24260
+ 11338 11365
+ 9399 24262
= 24263 18293
+ 11338 1
+ 1 11338
= 24265 24266
spec 15 11322 2585
spec 24267 11320 24268
refl 24261
law 24270
subst 24264 24260 24138 24269 24271
+ 11338 18293
+ 9399 24265
= 24273 24274
+ 11359 8
+ 11359 1
+ 5 24277
= 24276 24278
all 24279
spec 34 11322 2585
spec 24280 5434 24281
spec 24275 11320 24282
subst 24259 24261 24139 24272 24283
refl 24255
law 24285
subst 24258 24254 24139 24284 24286
+ 11338 12082
+ 8751 24265
= 24288 24289
spec 24280 64 24281
spec 24290 24247 24291
subst 24253 24255 24140 24287 24292
* 546 1
+ 11320 24294
+ 11322 24295
+ 11338 24128
= 24297 24265
= 24128 1
+ 64 5434
+ 11320 24300
+ 8751 9399
+ 11365 24302
= 24303 1
+ 11320 5434
+ 64 24305
+ 11365 9399
+ 8751 24307
= 24308 12082
spec 21152 5434 21153
refl 24306
law 24311
subst 24309 24305 24247 24310 24312
spec 23583 5434 23584
subst 24304 24306 24248 24313 24314
= 24128 20313
= 24127 1
* 24145 1
* 24147 5
= 24319 1
+ 59 5859
+ 69 5435
= 24322 1
+ 64 5859
+ 8751 5435
= 24325 12082
refl 24324
law 24327
subst 24326 5859 5434 11872 24328
= 24322 12530
refl 24321
law 24331
subst 24330 59 64 12096 24332
subst 24323 24324 24300 24329 24333
spec 24227 1 24228
subst 24320 24321 24300 24334 24335
= 24127 64
refl 24294
law 24338
subst 24337 546 24145 24240 24339
subst 24317 24318 24300 24336 24340
refl 24295
law 24342
subst 24316 24294 24300 24341 24343
subst 24299 24301 24248 24315 24344
refl 24296
law 24346
subst 24298 24295 24248 24345 24347
+ 1 24128
= 24129 24349
+ 11821 24295
refl 24351
law 24352
subst 24350 11821 11322 11826 24353
subst 24137 24296 24249 24348 24354
subst 24137 24249 24140 24293 24355
subst 24137 24140 24141 24246 24356
subst 24131 113 17 24136 24357
subst 24121 546 127 24126 24358
mp 24117 24118 24359
intro 24360
mp 24114 2585 24361
intro 24362
gen 24363
mp 116 2585 24364
intro 24365
dne 24366
mp 24109 2585 24367
intro 24368
gen 24369
mp 131 2585 24370
intro 24371
dne 24372
intro 24373
intro 24374
gen 24375
gen 24376
gen 24377
gen 24378
mp 158 24104 24379
intro 24380
+ 1033 1
= 24382 133
imp 24383 89
all 24384
imp 24385 89
+ 6959 1
= 24387 1033
imp 24388 89
all 24389
imp 24390 89
+ 1033 8
= 24392 133
spec 24389 8 2585
+ 6959 18
= 24395 16222
+ 18219 1
= 24395 24397
= 24395 1
+ 112 435
+ 5 24400
+ 1 24401
+ 546 113
+ 18219 10839
= 1 24404
= 24404 1
+ 24145 16222
+ 24147 23482
= 24408 1
+ 1 24400
+ 5 24410
spec 32 24400 18659
+ 435 16222
+ 5 24413
+ 583 23482
+ 17 24415
= 24416 25
= 24415 1
+ 1 1033
+ 5 6959
= 24420 8
spec 10508 112 10509
refl 24419
law 24423
subst 24421 1033 24400 24422 24424
+ 583 8
+ 5 1104
= 24426 24427
spec 10369 1 10370
spec 24428 112 24429
subst 24418 24419 24410 24425 24430
refl 24414
law 24432
subst 24417 24413 24410 24431 24433
+ 24147 1
+ 17 1104
= 24435 24436
spec 18321 435 18322
spec 24437 16222 24438
subst 24409 24414 24411 24434 24439
subst 24409 24411 24402 24412 24440
+ 24145 113
+ 24147 10839
= 24443 24435
refl 24442
law 24445
subst 24444 113 16222 23560 24446
+ 1 10839
= 24404 24448
refl 24403
law 24450
subst 24449 546 24145 24240 24451
subst 24406 24442 24407 24447 24452
subst 24406 24407 24402 24441 24453
subst 24405 24403 24402 24454 24451
+ 24400 13
+ 127 583
+ 24457 18371
= 24458 1
+ 1 24145
+ 112 24460
+ 5 24147
+ 127 24462
= 24463 1
+ 112 24145
+ 1 24465
+ 127 24147
+ 5 24467
= 24468 8
+ 127 25
= 24470 24056
spec 18800 5 18801
spec 24471 435 24472
refl 24466
law 24474
subst 24469 24465 24401 24473 24475
spec 18809 24145 18810
subst 24464 24466 24402 24476 24477
+ 435 13
+ 112 24479
+ 583 18371
+ 127 24481
= 24482 128
= 24481 1
+ 1 546
+ 5 18219
= 24486 8
refl 24485
law 24488
subst 24487 546 24145 24240 24489
spec 24428 5 24429
subst 24484 24485 24460 24490 24491
refl 24480
law 24493
subst 24483 24479 24460 24492 24494
+ 24457 1
+ 127 1104
= 24496 24497
+ 546 1
= 24499 18797
all 24500
spec 23 112 2585
spec 24501 435 24502
spec 24498 13 24503
subst 24459 24480 24461 24495 24504
subst 24459 24461 24402 24478 24505
+ 24400 8
+ 24457 18
= 24508 24496
refl 24507
law 24510
subst 24509 8 13 18601 24511
+ 1 18
= 24395 24513
refl 24392
law 24515
subst 24514 1033 24400 24422 24516
subst 24399 24507 24456 24512 24517
subst 24399 24456 24402 24506 24518
subst 24399 24402 24403 24455 24519
subst 24398 113 17 24136 24520
subst 24396 546 127 24126 24521
mp 24393 24394 24522
intro 24523
mp 24391 2585 24524
intro 24525
gen 24526
mp 116 2585 24527
intro 24528
dne 24529
mp 24386 2585 24530
intro 24531
gen 24532
mp 131 2585 24533
intro 24534
dne 24535
intro 24536
intro 24537
gen 24538
gen 24539
gen 24540
gen 24541
mp 145 24381 24542
intro 24543
= 10841 17
spec 22987 8 2585
+ 435 18
= 24547 1
= 24547 13
= 1 15917
subst 24550 10839 112 2585 16046
subst 6849 112 10839 24551 6851
+ 1 23482
+ 15917 5
= 1 24554
= 24554 1
+ 16219 5
= 24557 1
+ 5 13421
spec 32 127 18659
+ 17 546
= 24561 25
spec 12975 1 12976
refl 18808
law 24564
subst 24562 128 13421 24563 24565
+ 16219 1
+ 17 2269
= 24567 24568
spec 18321 127 18322
spec 24569 1 24570
subst 24558 18808 24559 24566 24571
subst 24558 24559 24553 24560 24572
= 24554 13
spec 12975 5 12976
refl 10840
law 24576
subst 24574 10839 23482 24575 24577
subst 24556 24078 24553 24573 24578
subst 24555 10840 24553 24579 24577
+ 127 13
+ 435 18371
= 24582 1
+ 5 15917
= 24584 8
refl 24448
law 24586
subst 24585 10839 23482 24575 24587
all 24428
spec 34 127 2585
spec 24589 1 24590
spec 18799 5 24591
subst 24583 24448 24553 24588 24592
= 24547 2269
refl 10841
law 24595
subst 24594 8 13 18601 24596
subst 24548 24581 24553 24593 24597
subst 24548 24553 10840 24580 24598
subst 24549 10839 112 24552 24599
subst 24548 113 17 24136 24600
mp 24545 24546 24601
intro 24602
mp 22989 2585 24603
intro 24604
gen 24605
mp 116 2585 24606
intro 24607
dne 24608
mp 17899 2585 24609
intro 24610
gen 24611
mp 116 2585 24612
intro 24613
dne 24614
intro 24615
intro 24616
gen 24617
gen 24618
gen 24619
mp 126 24544 24620
intro 24621
= 8322 1
spec 106 0 2585
= 8324 1
subst 24625 5 1 2585 8581
mp 24623 24624 24626
intro 24627
intro 24628
gen 24629
gen 24630
mp 111 24622 24631
intro 24632
= 20898 193
spec 100 51 2585
= 1 6
subst 24636 193 302 20917 23871
subst 20902 302 193 24637 20900
mp 24634 24635 24638
intro 24639
gen 24640
mp 103 24633 24641
intro 24642
spec 95 1 2585
spec 3 1 2585
mp 3 24644 24645
intro 24646
gen 24647
mp 98 24643 24648
intro 24649
= 20903 1
spec 90 0 2585
mp 24651 24652 20907
intro 24653
gen 24654
mp 93 24650 24655
intro 24656
* 69 193
* 17 221
= 24658 24659
imp 84 24660
all 24661
* 1 0
* 5 24663
= 1000 24664
ind 84
* 69 0
= 24667 1
* 5 0
* 17 0
= 24670 70
= 1 24669
mul0 1
law 24673
refl 24663
law 24675
subst 24672 24663 0 24674 24676
refl 24669
law 24678
subst 24671 0 24663 24677 24679
= 1 24670
mul0 5
law 24682
subst 24681 24669 0 24683 24679
subst 6547 24669 24664 24680 24684
mul0 59
law 24686
subst 24668 0 24664 24685 24687
mp 24665 24666 24688
* 419 6
= 24690 1
+ 82 69
* 419 5
+ 24693 419
= 24694 1
+ 83 69
+ 21572 419
= 24697 1
+ 59 5
* 17 24699
+ 69 17
* 112 24701
= 24702 324
= 1 23456
mulS 5 1
law 24705
refl 221
law 24707
subst 24704 221 24699 24706 24708
refl 24700
law 24710
subst 24703 24699 221 24709 24711
= 1 24702
+ 69 1
* 112 24714
+ 21572 324
= 24715 24716
spec 19199 59 19200
spec 24717 5 24718
subst 24713 24700 24696 24719 24711
subst 24698 24700 24659 24712 24720
= 24694 20659
refl 24692
law 24723
subst 24722 82 83 2585 24724
subst 24695 24696 24659 24721 24725
mulS 69 1
law 24727
subst 24691 24692 24659 24726 24728
intro 24729
gen 24730
mp 24662 24689 24731
gen 24732
gen 24733
mp 87 24657 24734
intro 24735
* 2533 5
= 24737 1
* 1 18
* 5 2533
= 24740 1
+ 12093 64
+ 11320 8751
= 24743 1
+ 70 64
+ 148 8751
+ 148 1
= 24746 24747
spec 66 1 2585
spec 65 5 24749
refl 24745
law 24751
subst 24748 64 59 24750 24752
= 24743 23536
spec 65 17 24749
refl 24742
law 24756
subst 24754 12093 70 24755 24757
subst 24744 24745 77 24753 24758
* 5 113
+ 11320 59
= 24760 24761
spec 73 17 18461
spec 24762 5 24763
subst 24741 24742 77 24759 24764
* 2533 1
* 1 2533
= 24766 24767
spec 66 18 2585
spec 24768 1 24769
subst 24738 24739 77 24765 24770
gen 24771
gen 24772
gen 24773
mp 81 24736 24774
intro 24775
* 17 23661
+ 69 220
= 24777 24778
imp 72 24779
all 24780
* 5 20903
+ 59 24669
= 24782 24783
ind 72
* 17 8322
= 24786 1
= 69 1
+ 59 0
+ 69 0
= 24790 24714
refl 24789
law 24792
subst 24791 0 24669 24684 24793
= 1 24790
add0 59
law 24796
subst 24795 24789 59 24797 24793
subst 24788 24789 24783 24794 24798
= 24786 70
refl 24782
law 24801
subst 24800 20903 1 20907 24802
subst 24787 59 24783 24799 24803
mp 24784 24785 24804
* 112 23676
= 24806 1
* 17 9
* 112 23674
= 24809 1
+ 68 17
* 112 18
+ 24812 112
= 24813 1
+ 71 17
+ 419 148
+ 24816 112
= 24817 1
+ 70 17
+ 69 24819
+ 148 112
+ 419 24821
= 24822 2109
mulS 17 1
law 24824
subst 23376 220 24819 24825 23378
refl 24820
law 24827
subst 24823 24819 220 24826 24828
+ 24816 1
+ 419 24747
= 24830 24831
+ 13169 5
+ 24833 1
+ 13169 8
= 24834 24835
all 24836
spec 23 69 2585
spec 24837 70 24838
spec 24832 17 24839
subst 24818 24820 24778 24829 24840
= 24813 16222
refl 24811
law 24843
subst 24842 68 71 2585 24844
subst 24814 24815 24778 24841 24845
mulS 17 8
law 24847
subst 24810 24811 24778 24846 24848
= 24806 324
refl 24777
law 24851
subst 24850 23661 9 23679 24852
subst 24807 24808 24778 24849 24853
intro 24854
gen 24855
mp 24781 24805 24856
gen 24857
gen 24858
mp 75 24776 24859
intro 24860
= 221 22431
imp 65 24862
all 24863
= 24663 48
ind 65
= 24669 1
* 0 5
= 1 24868
spec 49 1 2585
refl 48
law 24871
subst 24869 48 0 24870 24872
subst 24867 0 48 24873 24674
mp 24865 24866 24874
= 23456 1
= 24701 1
+ 64 5
= 1 15395
spec 62 1 2585
spec 61 5 24880
refl 22431
law 24882
subst 24879 22431 24878 24881 24883
= 24701 42
refl 24699
law 24886
subst 24885 59 64 2585 24887
subst 24877 24878 22431 24884 24888
subst 24876 24699 22431 24889 24706
intro 24890
gen 24891
mp 24864 24875 24892
gen 24893
mp 67 24861 24894
intro 24895
* 6 193
+ 221 193
= 24897 24898
imp 61 24899
all 24900
+ 24663 0
= 22554 24902
ind 61
= 22558 1
+ 24669 0
= 1 24906
add0 24663
law 24908
refl 24902
law 24910
subst 24907 24902 24663 24909 24911
subst 6547 24663 24902 24912 24677
subst 24905 0 24902 24913 22562
mp 24903 24904 24914
* 168 6
= 24916 1
+ 267 168
= 24918 1
+ 60 6
+ 69 5
+ 24921 168
= 24922 1
+ 60 5
s 24924
+ 24921 17
s 24926
= 24927 1
+ 24699 1
s 24929
+ 24701 5
s 24931
= 24932 1
+ 24699 193
+ 24701 6
= 24935 23895
refl 24934
law 24937
subst 24936 24699 221 24709 24938
= 1 24935
addS 24699 1
law 24941
subst 24940 24934 24930 24942 24938
subst 24933 24934 24898 24939 24943
= 24927 193
+ 24921 1
+ 24714 5
= 24946 24947
+ 516 1
+ 2109 5
= 24949 24950
all 24951
spec 29 59 2585
spec 24952 1 24953
spec 24948 5 24954
refl 24925
law 24956
subst 24945 24924 24929 24955 24957
subst 24928 24930 24898 24944 24958
addS 60 5
law 24960
subst 24923 24925 24898 24959 24961
= 24918 23899
subst 24963 58 60 2585 22678
subst 24919 24920 24898 24962 24964
mulS 6 1
law 24966
subst 24917 22676 24898 24965 24967
intro 24968
gen 24969
mp 24901 24915 24970
gen 24971
mp 63 24896 24972
intro 24973
* 51 193
= 24975 193
imp 56 24976
all 24977
* 51 0
= 24979 0
ind 56
mul0 51
law 24982
mp 24980 24981 24983
* 51 6
= 24985 1
+ 55 51
+ 233 51
= 24988 1
+ 55 0
s 24990
+ 233 0
s 24992
= 24993 1
s 55
= 234 193
refl 24995
law 24997
subst 24996 55 1 2585 24998
= 24993 193
add0 55
law 25001
refl 24991
law 25003
subst 25000 24990 55 25002 25004
subst 24994 24995 193 24999 25005
addS 55 0
law 25007
subst 24989 24991 193 25006 25008
mulS 51 1
law 25010
subst 24986 24987 193 25009 25011
intro 25012
gen 25013
mp 24978 24984 25014
mp 57 24974 25015
intro 25016
= 8586 1
+ 24663 1
+ 24669 5
= 25020 1
= 25020 13
refl 25019
law 25023
subst 25022 24663 0 24674 25024
subst 25021 2 1 24645 25025
mulS 1 0
law 25027
subst 25018 25019 1 25026 25028
gen 25029
mp 54 25017 25030
intro 25031
* 0 193
= 25033 0
imp 49 25034
all 25035
* 0 0
= 25037 0
ind 49
mul0 0
law 25040
mp 25038 25039 25041
* 0 6
= 25043 1
+ 48 0
+ 24868 0
= 25046 1
add0 48
law 25048
subst 25047 48 0 2585 25049
mulS 0 1
law 25051
subst 25044 25045 0 25050 25052
intro 25053
gen 25054
mp 25036 25042 25055
mp 50 25032 25056
intro 25057
= 113 25
imp 25059 7304
= 128 8
imp 25061 23389
all 25062
spec 40 17 2585
spec 25063 5 25064
spec 25060 1 25065
= 135 1
= 23952 1
spec 14 5 20899
subst 25068 13 8 25069 2585
subst 25067 42 8 25070 23988
mp 36 25066 25071
intro 25072
gen 25073
gen 25074
gen 25075
mp 47 25058 25076
intro 25077
+ 17 193
= 25079 23661
imp 25080 37
imp 38 25081
all 25082
= 8322 20903
imp 25084 104
ind 38
subst 24625 20903 1 20907 2585
subst 7954 8322 1 25087 23911
intro 25088
mp 25085 25086 25089
= 23947 9
inj 25 8
law 25092
+ 112 6
= 25094 1
subst 25095 23661 9 23679 2585
= 1 25094
addS 17 1
law 25098
refl 25079
law 25100
subst 25097 25079 23947 25099 25101
subst 23950 25079 9 25096 25102
mp 25091 25093 25103
mp 36 2585 25104
intro 25105
intro 25106
gen 25107
mp 25083 25090 25108
gen 25109
gen 25110
mp 41 25078 25111
intro 25112
+ 112 18
= 25114 1
+ 2533 5
= 25116 1
+ 18371 1
+ 17 112
+ 25119 1
= 25120 19060
spec 18321 17 18322
spec 25121 1 25122
= 25116 13
spec 16223 5 16224
refl 19
law 25126
subst 25124 18 18371 25125 25127
subst 25117 25118 31 25123 25128
= 1 25116
+ 2533 1
= 25131 19059
spec 10843 5 10844
spec 25132 1 25133
subst 25130 19 20 25134 25127
subst 25115 19 31 25129 25135
gen 25136
gen 25137
gen 25138
mp 35 25113 25139
intro 25140
+ 17 13
+ 135 17
= 1 25143
spec 10843 1 10844
spec 18320 5 25145
refl 26
law 25147
subst 25144 26 25142 25146 25148
= 25114 113
refl 20
law 25151
subst 25150 8 13 18601 25152
subst 25115 25142 26 25149 25153
subst 25117 20 26 25154 25134
gen 25155
gen 25156
gen 25157
mp 30 25141 25158
intro 25159
+ 18 193
+ 17 23661
= 25161 25162
imp 21 25163
all 25164
+ 8 0
+ 5 20903
= 25166 25167
ind 21
+ 18 0
= 25170 1
= 18 25
= 1 8322
refl 20903
law 25174
subst 25173 20903 1 20907 25175
subst 25172 1 20903 25176 8128
add0 8
law 25178
subst 25171 8 25167 25177 25179
mp 25168 25169 25180
+ 2533 6
= 25182 1
s 19
s 25116
= 25185 1
s 20
s 25114
= 25188 1
+ 17 9
+ 112 23674
= 25191 113
refl 25190
law 25193
subst 25192 9 23661 23682 25194
= 1 25191
addS 17 8
law 25197
subst 25196 25190 25187 25198 25194
subst 25189 25190 25162 25195 25199
= 25185 193
refl 25184
law 25202
subst 25201 19 20 2585 25203
subst 25186 25187 25162 25200 25204
addS 18 1
law 25206
subst 25183 25184 25162 25205 25207
intro 25208
gen 25209
mp 25165 25181 25210
gen 25211
gen 25212
mp 24 25160 25213
intro 25214
= 23661 20845
imp 14 25216
all 25217
= 20903 2
ind 14
= 1 14372
refl 2
law 25222
subst 25221 2 1 24645 25223
subst 24623 1 2 25224 20907
mp 25219 25220 25225
s 13
= 1 20848
spec 11 1 2585
spec 10 5 25229
subst 25228 20845 25227 25230 20919
= 23674 193
refl 9
law 25233
subst 25232 8 13 2585 25234
subst 23675 25227 20845 25231 25235
subst 23907 9 20845 25236 23679
intro 25237
gen 25238
mp 25218 25226 25239
gen 25240
mp 16 25215 25241
intro 25242
+ 6 193
s 23661
= 25244 25245
imp 10 25246
all 25247
+ 193 0
= 25249 20904
ind 10
+ 6 0
= 25252 1
subst 23849 1 20903 25176 23871
add0 193
law 25255
subst 25253 193 20904 25254 25256
mp 25250 25251 25257
+ 168 6
= 25259 1
s 7
s 20851
= 25262 1
s 9
s 23674
= 25265 193
refl 25264
law 25267
subst 25266 9 23661 23682 25268
= 25262 193
refl 25261
law 25271
subst 25270 7 9 2585 25272
subst 25263 25264 25245 25269 25273
addS 6 1
law 25275
subst 25260 25261 25245 25274 25276
intro 25277
gen 25278
mp 25248 25258 25279
gen 25280
mp 12 25243 25281
intro 25282
+ 0 193
= 25284 193
imp 3 25285
all 25286
+ 0 0
= 25288 0
ind 3
mp 25289 25290 8224
+ 0 6
= 25292 1
s 2
s 14372
= 25295 193
refl 25294
law 25297
subst 25296 2 1 2585 25298
addS 0 1
law 25300
subst 25293 25294 193 25299 25301
intro 25302
gen 25303
mp 25287 25291 25304
mp 4 25283 25305"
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
noncomputable def part8 := take Peanis.Theory.pa part7.rest 9
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 1
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 1
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 9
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
    (link Peanis.Theory.pa target part7.rest 9 result8
    (link Peanis.Theory.pa target part8.rest 1 result9
    (link Peanis.Theory.pa target part9.rest 1 result10
    (link Peanis.Theory.pa target part10.rest 9 result11 bodyOk))))))))))))
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n0) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n3) + n9) = (Nat.succ ((Nat.succ n0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ n1)) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n8))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((n4 = 0) → (n5 = 0)) → ((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = n4) → False)) → False) → ((∀ n7 : Nat, (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = n4) → False)) → False) → ((((n4 * n5) + n7) = n3) → False)) → False) → False)) → False)) → False)) → False) → ((((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ n0)) + n7) = n1) → False)) → False) → (n6 = 0)) → ((((∀ n7 : Nat, (((n1 + n7) = (Nat.succ n0)) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((((n1 + n7) = (Nat.succ n0)) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ n0)) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n12))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n1) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n1) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n1) * n12))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n7) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n9 * n10) * n6) = n8) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n2 = (n5 * n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n1) + n6) = n0) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n0) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ n0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n0) * n7))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ n1)) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n7))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ n0)) + n6) = n1) → False)) → False) → (n5 = 0)) → ((((∀ n6 : Nat, (((n1 + n6) = (Nat.succ n0)) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((((n1 + n6) = (Nat.succ n0)) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ n0)) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n11))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n1) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n1) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n1) * n11))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n6) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n8 * n9) * n5) = n7) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n0) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n6) + n12) = (Nat.succ ((Nat.succ n0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n0) * n11))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ n1)) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n11))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((n7 = 0) → (n8 = 0)) → ((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = n7) → False)) → False) → ((∀ n10 : Nat, (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = n7) → False)) → False) → ((((n7 * n8) + n10) = n6) → False)) → False) → False)) → False)) → False)) → False) → ((((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ n0)) + n10) = n1) → False)) → False) → (n9 = 0)) → ((((∀ n10 : Nat, (((n1 + n10) = (Nat.succ n0)) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((((n1 + n10) = (Nat.succ n0)) → (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = (Nat.succ n0)) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n11) + n16) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n15))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n1) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n12) + n16) = (Nat.succ ((Nat.succ n1) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n1) * n15))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n10) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n10) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n10) * n15))) + n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n12 * n13) * n9) = n11) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n2 = (n8 * n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n2 * n4) = (n3 * n5))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((n1 + n2) = n0) → ((((((∀ n5 : Nat, ((((Nat.succ n0) + n5) = n1) → False)) → False) → (n3 = 0)) → ((((∀ n5 : Nat, (((n1 + n5) = n0) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((n1 + n5) = n0) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n0) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ n0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n0) * n10))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n1) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ n1) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n1) * n10))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n5) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n7 * n8) * n3) = n6) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ n0)) + n5) = n1) → False)) → False) → (n4 = 0)) → ((((∀ n5 : Nat, (((n1 + n5) = (Nat.succ n0)) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((n1 + n5) = (Nat.succ n0)) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ n0)) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n10))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n1) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ n1) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n1) * n10))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n5) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n7 * n8) * n4) = n6) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((Nat.succ n2) * n4) = ((Nat.succ n0) * n3)))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ n1) + n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((n1 + n2) = n0) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n0) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n3) + n10) = (Nat.succ ((Nat.succ n0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ n1)) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n4) + n10) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n9))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((((∀ n8 : Nat, ((((Nat.succ n0) + n8) = n1) → False)) → False) → (n5 = 0)) → ((((∀ n8 : Nat, (((n1 + n8) = n0) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((((n1 + n8) = n0) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n0) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n9) + n14) = (Nat.succ ((Nat.succ n0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n0) * n13))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n1) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ n1) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n1) * n13))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n8) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n8) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n8) * n13))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n10 * n11) * n5) = n9) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ n0)) + n8) = n1) → False)) → False) → (n6 = 0)) → ((((∀ n8 : Nat, (((n1 + n8) = (Nat.succ n0)) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((((n1 + n8) = (Nat.succ n0)) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ n0)) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n9) + n14) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n13))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n1) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ n1) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n1) * n13))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n8) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n8) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n8) * n13))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n10 * n11) * n6) = n9) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n0) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n8) + n14) = (Nat.succ ((Nat.succ n0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n0) * n13))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ n1)) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n9) + n14) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n13))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((n9 = 0) → (n10 = 0)) → ((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = n9) → False)) → False) → ((∀ n12 : Nat, (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = n9) → False)) → False) → ((((n9 * n10) + n12) = n8) → False)) → False) → False)) → False)) → False)) → False) → ((((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ n0)) + n12) = n1) → False)) → False) → (n11 = 0)) → ((((∀ n12 : Nat, (((n1 + n12) = (Nat.succ n0)) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, (((((n1 + n12) = (Nat.succ n0)) → (((((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ n0)) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, ((((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))) → False)) → False) → False)) → False))))) → (((((∀ n18 : Nat, ((((Nat.succ n13) + n18) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n17))) + n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n18) + n20) = n1) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, ((((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))) → False)) → False) → False)) → False))))) → (((((∀ n18 : Nat, ((((Nat.succ n14) + n18) = (Nat.succ ((Nat.succ n1) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n1) * n17))) + n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n18) + n20) = n12) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, ((((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))) → False)) → False) → False)) → False))))) → (((((∀ n18 : Nat, ((((Nat.succ n15) + n18) = (Nat.succ ((Nat.succ n12) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n12) * n17))) + n15)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n14 * n15) * n11) = n13) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n7 = (n10 * n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n7 * n4) = (n3 * n6)) → ((((Nat.succ n2) * n6) = ((Nat.succ n0) * n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n0)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n3) + n9) = (Nat.succ ((Nat.succ n0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n3)))))))) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ n1))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n8))) + n4)))))))) ∧ ((((n4 = 0) → (n5 = 0)) ∧ ((∃ n7 : Nat, (((Nat.succ 0) + n7) = n4)) → (∃ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = n4)) ∧ (((n4 * n5) + n7) = n3))))) ∧ ((((∃ n7 : Nat, (((Nat.succ (Nat.succ n0)) + n7) = n1)) → (n6 = 0)) ∧ ((∃ n7 : Nat, ((n1 + n7) = (Nat.succ n0))) → (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (((n1 + n7) = (Nat.succ n0)) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ n0))) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n12))) + n8)))))))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n1)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n1) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n1) * n12))) + n9)))))))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n7)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)))))))) ∧ (((n9 * n10) * n6) = n8))))))))))) ∧ (n2 = (n5 * n6))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n1) + n6) = n0)) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n0)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ n0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n0) * n7))) + n3)))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ n1))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n7))) + n4)))))))) → ((((∃ n6 : Nat, (((Nat.succ (Nat.succ n0)) + n6) = n1)) → (n5 = 0)) ∧ ((∃ n6 : Nat, ((n1 + n6) = (Nat.succ n0))) → (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (((n1 + n6) = (Nat.succ n0)) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ n0))) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n11))) + n7)))))))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n1)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n1) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n1) * n11))) + n8)))))))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n6)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)))))))) ∧ (((n8 * n9) * n5) = n7))))))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n0)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n6) + n12) = (Nat.succ ((Nat.succ n0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n0) * n11))) + n6)))))))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ n1))) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n11))) + n7)))))))) ∧ ((((n7 = 0) → (n8 = 0)) ∧ ((∃ n10 : Nat, (((Nat.succ 0) + n10) = n7)) → (∃ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n10) + n11) = n7)) ∧ (((n7 * n8) + n10) = n6))))) ∧ ((((∃ n10 : Nat, (((Nat.succ (Nat.succ n0)) + n10) = n1)) → (n9 = 0)) ∧ ((∃ n10 : Nat, ((n1 + n10) = (Nat.succ n0))) → (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (((n1 + n10) = (Nat.succ n0)) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = (Nat.succ n0))) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n11) + n16) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n15))) + n11)))))))) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n1)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n12) + n16) = (Nat.succ ((Nat.succ n1) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n1) * n15))) + n12)))))))) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n10)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n10) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n10) * n15))) + n13)))))))) ∧ (((n12 * n13) * n9) = n11))))))))))) ∧ (n2 = (n8 * n9)))))))))) → ((n2 * n4) = (n3 * n5))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((n1 + n2) = n0) → ((((∃ n5 : Nat, (((Nat.succ n0) + n5) = n1)) → (n3 = 0)) ∧ ((∃ n5 : Nat, ((n1 + n5) = n0)) → (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (((n1 + n5) = n0) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n0)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ n0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n0) * n10))) + n6)))))))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n1)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ n1) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n1) * n10))) + n7)))))))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n5)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)))))))) ∧ (((n7 * n8) * n3) = n6))))))))))) → ((((∃ n5 : Nat, (((Nat.succ (Nat.succ n0)) + n5) = n1)) → (n4 = 0)) ∧ ((∃ n5 : Nat, ((n1 + n5) = (Nat.succ n0))) → (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (((n1 + n5) = (Nat.succ n0)) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ n0))) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n10))) + n6)))))))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n1)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ n1) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n1) * n10))) + n7)))))))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n5)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)))))))) ∧ (((n7 * n8) * n4) = n6))))))))))) → (((Nat.succ n2) * n4) = ((Nat.succ n0) * n3)))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ n1) + n2) = n0)) → (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (((n1 + n2) = n0) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n0)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n3) + n10) = (Nat.succ ((Nat.succ n0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n3)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ n1))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n4) + n10) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n9))) + n4)))))))) ∧ ((((∃ n8 : Nat, (((Nat.succ n0) + n8) = n1)) → (n5 = 0)) ∧ ((∃ n8 : Nat, ((n1 + n8) = n0)) → (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (((n1 + n8) = n0) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n0)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n9) + n14) = (Nat.succ ((Nat.succ n0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n0) * n13))) + n9)))))))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n1)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ n1) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n1) * n13))) + n10)))))))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n8)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n8) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n8) * n13))) + n11)))))))) ∧ (((n10 * n11) * n5) = n9))))))))))) ∧ ((((∃ n8 : Nat, (((Nat.succ (Nat.succ n0)) + n8) = n1)) → (n6 = 0)) ∧ ((∃ n8 : Nat, ((n1 + n8) = (Nat.succ n0))) → (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (((n1 + n8) = (Nat.succ n0)) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ n0))) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n9) + n14) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n13))) + n9)))))))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n1)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ n1) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n1) * n13))) + n10)))))))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n8)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n8) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n8) * n13))) + n11)))))))) ∧ (((n10 * n11) * n6) = n9))))))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n0)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n8) + n14) = (Nat.succ ((Nat.succ n0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n0) * n13))) + n8)))))))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ n1))) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n9) + n14) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n13))) + n9)))))))) ∧ ((((n9 = 0) → (n10 = 0)) ∧ ((∃ n12 : Nat, (((Nat.succ 0) + n12) = n9)) → (∃ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n12) + n13) = n9)) ∧ (((n9 * n10) + n12) = n8))))) ∧ ((((∃ n12 : Nat, (((Nat.succ (Nat.succ n0)) + n12) = n1)) → (n11 = 0)) ∧ ((∃ n12 : Nat, ((n1 + n12) = (Nat.succ n0))) → (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, (∃ n15 : Nat, (((n1 + n12) = (Nat.succ n0)) ∧ ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))))) ∧ ((∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ n0))) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → ((∃ n20 : Nat, (((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))))))))) ∧ ((∃ n18 : Nat, (((Nat.succ n13) + n18) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n17))) + n13)))))))) ∧ ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))))) ∧ ((∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n18) + n20) = n1)) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → ((∃ n20 : Nat, (((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))))))))) ∧ ((∃ n18 : Nat, (((Nat.succ n14) + n18) = (Nat.succ ((Nat.succ n1) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n1) * n17))) + n14)))))))) ∧ ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))))) ∧ ((∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n18) + n20) = n12)) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → ((∃ n20 : Nat, (((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))))))))) ∧ ((∃ n18 : Nat, (((Nat.succ n15) + n18) = (Nat.succ ((Nat.succ n12) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n12) * n17))) + n15)))))))) ∧ (((n14 * n15) * n11) = n13))))))))))) ∧ (n7 = (n10 * n11)))))))))) ∧ (((n7 * n4) = (n3 * n6)) ∧ (((Nat.succ n2) * n6) = ((Nat.succ n0) * n5))))))))))))))))))))) :=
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
