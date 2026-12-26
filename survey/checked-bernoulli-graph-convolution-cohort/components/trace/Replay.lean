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
  peanis_table% "v n1
v n0
* 0 1
z
= 2 3
s 3
s 5
+ 6 1
* 5 0
s 8
= 7 9
bot
imp 10 11
all 12
imp 13 11
v n2
* 1 9
+ 16 5
= 15 17
imp 18 11
all 19
imp 20 11
imp 21 11
imp 14 22
imp 23 11
s 15
+ 25 1
v n10
s 27
= 26 28
imp 29 11
all 30
imp 31 11
s 0
+ 33 1
v n3
* 25 35
s 36
= 34 37
imp 38 11
all 39
imp 40 11
v n4
* 1 37
+ 43 0
= 42 44
imp 45 11
all 46
imp 47 11
imp 48 11
imp 41 49
imp 50 11
* 25 0
s 52
+ 53 1
s 25
* 55 35
s 56
= 54 57
imp 58 11
all 59
imp 60 11
* 1 57
+ 62 52
= 42 63
imp 64 11
all 65
imp 66 11
imp 67 11
imp 61 68
imp 69 11
imp 51 70
imp 32 71
all 72
all 73
v n5
s 75
+ 76 1
v n8
s 78
s 79
* 80 0
s 81
= 77 82
imp 83 11
all 84
imp 85 11
* 1 82
+ 87 75
= 15 88
imp 89 11
all 90
imp 91 11
imp 92 11
imp 86 93
imp 94 11
imp 95 11
imp 74 96
imp 97 11
imp 98 11
imp 24 99
imp 100 11
imp 101 11
all 102
imp 103 11
imp 104 11
all 105
imp 106 11
+ 5 1
= 108 9
imp 109 11
all 110
imp 111 11
+ 16 3
= 15 113
imp 114 11
all 115
imp 116 11
imp 117 11
imp 112 118
imp 119 11
s 42
+ 121 1
* 79 0
s 123
= 122 124
imp 125 11
all 126
imp 127 11
* 1 124
+ 129 42
= 15 130
imp 131 11
all 132
imp 133 11
imp 134 11
imp 128 135
imp 136 11
v n9
= 34 138
imp 139 11
all 140
imp 141 11
s 35
* 143 42
s 144
= 26 145
imp 146 11
all 147
imp 148 11
* 1 145
+ 150 15
= 75 151
imp 152 11
all 153
imp 154 11
imp 155 11
imp 149 156
imp 157 11
v n16
* 76 159
s 160
= 26 161
imp 162 11
all 163
imp 164 11
v n17
* 1 161
+ 167 15
= 166 168
imp 169 11
all 170
imp 171 11
imp 172 11
imp 165 173
imp 174 11
v n21
= 26 176
imp 177 11
all 178
imp 179 11
imp 180 71
all 181
all 182
v n6
s 184
+ 185 1
v n19
s 187
* 188 0
s 189
= 186 190
imp 191 11
all 192
imp 193 11
* 1 190
+ 195 184
= 15 196
imp 197 11
all 198
imp 199 11
imp 200 11
imp 194 201
imp 202 11
imp 203 11
imp 183 204
imp 205 11
imp 206 11
imp 24 207
imp 208 11
imp 209 11
all 210
imp 211 11
imp 212 11
all 213
imp 214 11
v n13
s 216
= 26 217
imp 218 11
all 219
imp 220 11
imp 221 71
all 222
all 223
v n11
s 225
s 226
* 227 0
s 228
= 77 229
imp 230 11
all 231
imp 232 11
* 1 229
+ 234 75
= 15 235
imp 236 11
all 237
imp 238 11
imp 239 11
imp 233 240
imp 241 11
imp 242 11
imp 224 243
imp 244 11
imp 245 11
imp 24 246
imp 247 11
imp 248 11
all 249
imp 250 11
imp 251 11
all 252
imp 253 11
= 15 3
= 0 3
imp 255 256
= 108 35
imp 258 11
all 259
imp 260 11
= 34 42
imp 262 11
all 263
imp 264 11
* 35 15
+ 266 1
= 267 42
imp 268 11
imp 265 269
imp 270 11
imp 271 11
all 272
imp 273 11
imp 261 274
imp 275 11
imp 257 276
imp 277 11
s 166
s 279
+ 280 1
= 281 138
imp 282 11
all 283
imp 284 11
= 1 3
imp 285 286
+ 138 1
= 288 279
imp 289 11
all 290
imp 291 11
v n12
+ 293 35
v n20
s 295
= 294 296
v n25
s 298
= 26 299
imp 300 11
all 301
imp 302 11
imp 303 71
all 304
all 305
v n23
s 307
s 308
* 309 0
s 310
= 77 311
imp 312 11
all 313
imp 314 11
* 1 311
+ 316 75
= 15 317
imp 318 11
all 319
imp 320 11
imp 321 11
imp 315 322
imp 323 11
imp 324 11
imp 306 325
imp 326 11
imp 327 11
imp 24 328
imp 329 11
imp 330 11
all 331
imp 332 11
imp 333 11
all 334
imp 335 11
= 26 166
imp 337 11
all 338
imp 339 11
imp 340 71
all 341
all 342
v n15
s 344
* 345 0
s 346
= 122 347
imp 348 11
all 349
imp 350 11
* 1 347
+ 352 42
= 15 353
imp 354 11
all 355
imp 356 11
imp 357 11
imp 351 358
imp 359 11
imp 360 11
imp 343 361
imp 362 11
imp 363 11
imp 24 364
imp 365 11
imp 366 11
all 367
imp 368 11
imp 369 11
all 370
imp 371 11
= 26 78
imp 373 11
all 374
imp 375 11
imp 376 71
all 377
all 378
+ 143 1
* 185 0
s 381
= 380 382
imp 383 11
all 384
imp 385 11
* 1 382
+ 387 35
= 15 388
imp 389 11
all 390
imp 391 11
imp 392 11
imp 386 393
imp 394 11
imp 395 11
imp 379 396
imp 397 11
imp 398 11
imp 24 399
imp 400 11
imp 401 11
all 402
imp 403 11
imp 404 11
all 405
imp 406 11
* 2 42
= 408 15
imp 409 11
imp 407 410
imp 411 11
imp 412 11
imp 372 413
imp 414 11
imp 415 11
imp 336 416
imp 417 11
imp 418 11
imp 297 419
imp 420 11
imp 421 11
all 422
imp 423 11
imp 424 11
all 425
imp 426 11
imp 427 11
all 428
imp 429 11
imp 430 11
all 431
imp 432 11
imp 292 433
imp 434 11
imp 287 435
imp 436 11
= 42 2
imp 438 11
imp 437 439
imp 440 11
imp 441 11
imp 278 442
imp 443 11
imp 444 11
imp 254 445
imp 446 11
imp 447 11
imp 215 448
imp 449 11
imp 450 11
all 451
imp 452 11
imp 453 11
all 454
imp 455 11
imp 456 11
all 457
imp 458 11
imp 459 11
all 460
imp 461 11
* 1 0
= 15 463
imp 464 11
imp 462 465
imp 466 11
imp 467 11
imp 175 468
imp 469 11
imp 470 11
all 471
imp 472 11
imp 473 11
all 474
imp 475 11
+ 15 0
s 477
+ 478 1
s 143
* 480 42
s 481
= 479 482
imp 483 11
all 484
imp 485 11
* 1 482
+ 487 477
= 75 488
imp 489 11
all 490
imp 491 11
imp 492 11
imp 486 493
imp 494 11
imp 495 11
imp 476 496
imp 497 11
imp 498 11
imp 158 499
imp 500 11
imp 501 11
all 502
imp 503 11
imp 504 11
all 505
imp 506 11
imp 142 507
all 508
imp 509 11
imp 137 510
imp 511 11
imp 512 11
imp 120 513
imp 514 11
imp 515 11
all 516
imp 517 11
imp 518 11
all 519
imp 520 11
= 380 124
imp 522 11
all 523
imp 524 11
+ 129 35
= 15 526
imp 527 11
all 528
imp 529 11
imp 530 11
imp 525 531
imp 532 11
v n14
* 76 534
s 535
= 26 536
imp 537 11
all 538
imp 539 11
* 1 536
+ 541 15
= 344 542
imp 543 11
all 544
imp 545 11
imp 546 11
imp 540 547
imp 548 11
imp 549 468
imp 550 11
imp 551 11
all 552
imp 553 11
imp 554 11
all 555
imp 556 11
imp 557 496
imp 558 11
imp 559 11
imp 158 560
imp 561 11
imp 562 11
all 563
imp 564 11
imp 565 11
all 566
imp 567 11
imp 142 568
all 569
imp 570 11
imp 533 571
imp 572 11
imp 573 11
imp 120 574
imp 575 11
imp 576 11
all 577
imp 578 11
imp 579 11
all 580
imp 581 11
+ 42 0
+ 15 1
+ 35 584
= 583 585
imp 586 11
imp 582 587
imp 588 11
imp 589 11
imp 521 590
imp 591 11
imp 592 11
imp 107 593
imp 594 11
imp 595 11
all 596
imp 597 11
imp 598 11
all 599
imp 600 11
imp 601 11
all 602
imp 603 11
imp 604 11
imp 4 605
imp 606 11
imp 607 11
all 608
imp 609 11
imp 610 11
all 611
imp 612 11
all 613
all 614
all 615
all 616
all 617
= 26 184
imp 619 11
all 620
imp 621 11
* 25 216
s 623
= 34 624
imp 625 11
all 626
imp 627 11
* 1 624
+ 629 0
= 534 630
imp 631 11
all 632
imp 633 11
imp 634 11
imp 628 635
imp 636 11
* 25 138
s 638
= 34 639
imp 640 11
all 641
imp 642 11
* 1 639
+ 644 0
= 27 645
imp 646 11
all 647
imp 648 11
imp 649 11
imp 643 650
imp 651 11
imp 637 652
imp 622 653
all 654
all 655
* 25 225
s 657
= 34 658
imp 659 11
all 660
imp 661 11
* 1 658
+ 663 0
= 293 664
imp 665 11
all 666
imp 667 11
imp 668 11
imp 662 669
imp 670 11
v n7
* 25 672
s 673
= 34 674
imp 675 11
all 676
imp 677 11
* 1 674
+ 679 0
= 78 680
imp 681 11
all 682
imp 683 11
imp 684 11
imp 678 685
imp 686 11
imp 671 687
imp 622 688
all 689
all 690
+ 35 1
= 692 42
imp 693 11
all 694
imp 695 11
* 76 176
s 697
= 26 698
imp 699 11
all 700
imp 701 11
v n22
* 1 698
+ 704 15
= 703 705
imp 706 11
all 707
imp 708 11
imp 709 11
imp 702 710
imp 711 11
imp 712 468
imp 713 11
imp 714 11
all 715
imp 716 11
imp 717 11
all 718
imp 719 11
imp 720 496
imp 721 11
imp 722 11
imp 158 723
imp 724 11
imp 725 11
all 726
imp 727 11
imp 728 11
all 729
imp 730 11
imp 142 731
all 732
imp 733 11
imp 137 734
imp 735 11
imp 736 11
imp 120 737
imp 738 11
imp 739 11
all 740
imp 741 11
imp 742 11
all 743
imp 744 11
* 76 187
s 746
= 26 747
imp 748 11
all 749
imp 750 11
* 1 747
+ 752 15
= 295 753
imp 754 11
all 755
imp 756 11
imp 757 11
imp 751 758
imp 759 11
imp 760 468
imp 761 11
imp 762 11
all 763
imp 764 11
imp 765 11
all 766
imp 767 11
imp 768 496
imp 769 11
imp 770 11
imp 158 771
imp 772 11
imp 773 11
all 774
imp 775 11
imp 776 11
all 777
imp 778 11
imp 142 779
all 780
imp 781 11
imp 533 782
imp 783 11
imp 784 11
imp 120 785
imp 786 11
imp 787 11
all 788
imp 789 11
imp 790 11
all 791
imp 792 11
imp 793 587
imp 794 11
imp 795 11
imp 745 796
imp 797 11
imp 798 11
imp 107 799
imp 800 11
imp 801 11
all 802
imp 803 11
imp 804 11
all 805
imp 806 11
imp 807 11
all 808
imp 809 11
imp 810 11
imp 4 811
imp 812 11
* 76 166
s 814
= 26 815
imp 816 11
all 817
imp 818 11
v n18
* 1 815
+ 821 15
= 820 822
imp 823 11
all 824
imp 825 11
imp 826 11
imp 819 827
imp 828 11
imp 829 468
imp 830 11
imp 831 11
all 832
imp 833 11
imp 834 11
all 835
imp 836 11
imp 837 496
imp 838 11
imp 839 11
imp 158 840
imp 841 11
imp 842 11
all 843
imp 844 11
imp 845 11
all 846
imp 847 11
imp 142 848
all 849
imp 850 11
imp 137 851
imp 852 11
imp 853 11
imp 120 854
imp 855 11
imp 856 11
all 857
imp 858 11
imp 859 11
all 860
imp 861 11
* 76 344
s 863
= 26 864
imp 865 11
all 866
imp 867 11
* 1 864
+ 869 15
= 159 870
imp 871 11
all 872
imp 873 11
imp 874 11
imp 868 875
imp 876 11
imp 877 468
imp 878 11
imp 879 11
all 880
imp 881 11
imp 882 11
all 883
imp 884 11
imp 885 496
imp 886 11
imp 887 11
imp 158 888
imp 889 11
imp 890 11
all 891
imp 892 11
imp 893 11
all 894
imp 895 11
imp 142 896
all 897
imp 898 11
imp 533 899
imp 900 11
imp 901 11
imp 120 902
imp 903 11
imp 904 11
all 905
imp 906 11
imp 907 11
all 908
imp 909 11
imp 910 587
imp 911 11
imp 912 11
imp 862 913
imp 914 11
imp 915 11
imp 107 916
imp 917 11
imp 918 11
all 919
imp 920 11
imp 921 11
all 922
imp 923 11
imp 924 11
all 925
imp 926 11
imp 927 11
imp 4 928
imp 929 11
imp 813 930
imp 696 931
imp 691 932
imp 656 933
all 934
all 935
all 936
all 937
all 938
all 939
all 940
all 941
all 942
all 943
all 944
all 945
= 380 78
imp 947 11
all 948
imp 949 11
* 143 184
s 951
= 26 952
imp 953 11
all 954
imp 955 11
* 1 952
+ 957 15
= 672 958
imp 959 11
all 960
imp 961 11
imp 962 11
imp 956 963
imp 964 11
= 34 145
imp 966 11
all 967
imp 968 11
+ 150 0
= 75 970
imp 971 11
all 972
imp 973 11
imp 974 11
imp 969 975
imp 976 11
imp 977 607
imp 965 978
imp 950 979
all 980
all 981
all 982
imp 983 11
all 984
imp 985 11
imp 986 11
all 987
imp 988 11
imp 989 11
all 990
imp 991 11
imp 992 11
all 993
imp 994 11
all 995
imp 946 996
imp 618 997"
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
= 59 0
s 51
+ 217 1
* 51 5
s 219
= 218 220
imp 221 89
all 222
imp 223 89
* 1 220
+ 225 51
= 17 226
imp 227 89
all 228
imp 229 89
imp 230 89
imp 224 231
imp 232 89
v n10
s 234
= 169 235
imp 236 89
all 237
imp 238 89
* 168 112
s 240
= 7 241
imp 242 89
all 243
imp 244 89
* 1 241
+ 246 5
= 127 247
imp 248 89
all 249
imp 250 89
imp 251 89
imp 245 252
imp 253 89
* 168 5
s 255
+ 256 1
s 168
* 258 112
s 259
= 257 260
imp 261 89
all 262
imp 263 89
* 1 260
+ 265 255
= 127 266
imp 267 89
all 268
imp 269 89
imp 270 89
imp 264 271
imp 272 89
imp 254 273
imp 239 274
all 275
all 276
v n5
s 278
+ 279 1
v n8
s 281
s 282
* 283 5
s 284
= 280 285
imp 286 89
all 287
imp 288 89
* 1 285
+ 290 278
= 17 291
imp 292 89
all 293
imp 294 89
imp 295 89
imp 289 296
imp 297 89
imp 298 89
imp 277 299
imp 300 89
imp 301 89
imp 233 302
imp 303 89
imp 304 89
all 305
imp 306 89
imp 307 89
all 308
imp 309 89
+ 51 1
= 311 220
imp 312 89
all 313
imp 314 89
+ 225 0
= 17 316
imp 317 89
all 318
imp 319 89
imp 320 89
imp 315 321
imp 322 89
s 127
+ 324 1
* 282 5
s 326
= 325 327
imp 328 89
all 329
imp 330 89
* 1 327
+ 332 127
= 17 333
imp 334 89
all 335
imp 336 89
imp 337 89
imp 331 338
imp 339 89
v n9
= 7 341
imp 342 89
all 343
imp 344 89
s 112
* 346 127
s 347
= 169 348
imp 349 89
all 350
imp 351 89
* 1 348
+ 353 17
= 278 354
imp 355 89
all 356
imp 357 89
imp 358 89
imp 352 359
imp 360 89
v n16
* 279 362
s 363
= 169 364
imp 365 89
all 366
imp 367 89
v n17
* 1 364
+ 370 17
= 369 371
imp 372 89
all 373
imp 374 89
imp 375 89
imp 368 376
imp 377 89
v n21
= 169 379
imp 380 89
all 381
imp 382 89
imp 383 274
all 384
all 385
v n6
s 387
+ 388 1
v n19
s 390
* 391 5
s 392
= 389 393
imp 394 89
all 395
imp 396 89
* 1 393
+ 398 387
= 17 399
imp 400 89
all 401
imp 402 89
imp 403 89
imp 397 404
imp 405 89
imp 406 89
imp 386 407
imp 408 89
imp 409 89
imp 233 410
imp 411 89
imp 412 89
all 413
imp 414 89
imp 415 89
all 416
imp 417 89
v n13
s 419
= 169 420
imp 421 89
all 422
imp 423 89
imp 424 274
all 425
all 426
v n11
s 428
s 429
* 430 5
s 431
= 280 432
imp 433 89
all 434
imp 435 89
* 1 432
+ 437 278
= 17 438
imp 439 89
all 440
imp 441 89
imp 442 89
imp 436 443
imp 444 89
imp 445 89
imp 427 446
imp 447 89
imp 448 89
imp 233 449
imp 450 89
imp 451 89
all 452
imp 453 89
imp 454 89
all 455
imp 456 89
= 17 0
= 5 0
imp 458 459
= 311 112
imp 461 89
all 462
imp 463 89
= 7 127
imp 465 89
all 466
imp 467 89
* 112 17
+ 469 1
= 470 127
imp 471 89
imp 468 472
imp 473 89
imp 474 89
all 475
imp 476 89
imp 464 477
imp 478 89
imp 460 479
imp 480 89
s 369
s 482
+ 483 1
= 484 341
imp 485 89
all 486
imp 487 89
imp 488 191
+ 341 1
= 490 482
imp 491 89
all 492
imp 493 89
v n12
+ 495 112
v n20
s 497
= 496 498
v n25
s 500
= 169 501
imp 502 89
all 503
imp 504 89
imp 505 274
all 506
all 507
v n23
s 509
s 510
* 511 5
s 512
= 280 513
imp 514 89
all 515
imp 516 89
* 1 513
+ 518 278
= 17 519
imp 520 89
all 521
imp 522 89
imp 523 89
imp 517 524
imp 525 89
imp 526 89
imp 508 527
imp 528 89
imp 529 89
imp 233 530
imp 531 89
imp 532 89
all 533
imp 534 89
imp 535 89
all 536
imp 537 89
= 169 369
imp 539 89
all 540
imp 541 89
imp 542 274
all 543
all 544
v n15
s 546
* 547 5
s 548
= 325 549
imp 550 89
all 551
imp 552 89
* 1 549
+ 554 127
= 17 555
imp 556 89
all 557
imp 558 89
imp 559 89
imp 553 560
imp 561 89
imp 562 89
imp 545 563
imp 564 89
imp 565 89
imp 233 566
imp 567 89
imp 568 89
all 569
imp 570 89
imp 571 89
all 572
imp 573 89
= 169 281
imp 575 89
all 576
imp 577 89
imp 578 274
all 579
all 580
+ 346 1
* 388 5
s 583
= 582 584
imp 585 89
all 586
imp 587 89
* 1 584
+ 589 112
= 17 590
imp 591 89
all 592
imp 593 89
imp 594 89
imp 588 595
imp 596 89
imp 597 89
imp 581 598
imp 599 89
imp 600 89
imp 233 601
imp 602 89
imp 603 89
all 604
imp 605 89
imp 606 89
all 607
imp 608 89
* 59 127
= 610 17
imp 611 89
imp 609 612
imp 613 89
imp 614 89
imp 574 615
imp 616 89
imp 617 89
imp 538 618
imp 619 89
imp 620 89
imp 499 621
imp 622 89
imp 623 89
all 624
imp 625 89
imp 626 89
all 627
imp 628 89
imp 629 89
all 630
imp 631 89
imp 632 89
all 633
imp 634 89
imp 494 635
imp 636 89
imp 489 637
imp 638 89
= 127 59
imp 640 89
imp 639 641
imp 642 89
imp 643 89
imp 481 644
imp 645 89
imp 646 89
imp 457 647
imp 648 89
imp 649 89
imp 418 650
imp 651 89
imp 652 89
all 653
imp 654 89
imp 655 89
all 656
imp 657 89
imp 658 89
all 659
imp 660 89
imp 661 89
all 662
imp 663 89
= 17 64
imp 665 89
imp 664 666
imp 667 89
imp 668 89
imp 378 669
imp 670 89
imp 671 89
all 672
imp 673 89
imp 674 89
all 675
imp 676 89
s 18
+ 678 1
s 346
* 680 127
s 681
= 679 682
imp 683 89
all 684
imp 685 89
* 1 682
+ 687 18
= 278 688
imp 689 89
all 690
imp 691 89
imp 692 89
imp 686 693
imp 694 89
imp 695 89
imp 677 696
imp 697 89
imp 698 89
imp 361 699
imp 700 89
imp 701 89
all 702
imp 703 89
imp 704 89
all 705
imp 706 89
imp 345 707
all 708
imp 709 89
imp 340 710
imp 711 89
imp 712 89
imp 323 713
imp 714 89
imp 715 89
all 716
imp 717 89
imp 718 89
all 719
imp 720 89
= 582 327
imp 722 89
all 723
imp 724 89
+ 332 112
= 17 726
imp 727 89
all 728
imp 729 89
imp 730 89
imp 725 731
imp 732 89
v n14
* 279 734
s 735
= 169 736
imp 737 89
all 738
imp 739 89
* 1 736
+ 741 17
= 546 742
imp 743 89
all 744
imp 745 89
imp 746 89
imp 740 747
imp 748 89
imp 749 669
imp 750 89
imp 751 89
all 752
imp 753 89
imp 754 89
all 755
imp 756 89
imp 757 696
imp 758 89
imp 759 89
imp 361 760
imp 761 89
imp 762 89
all 763
imp 764 89
imp 765 89
all 766
imp 767 89
imp 345 768
all 769
imp 770 89
imp 733 771
imp 772 89
imp 773 89
imp 323 774
imp 775 89
imp 776 89
all 777
imp 778 89
imp 779 89
all 780
imp 781 89
+ 127 5
+ 112 25
= 783 784
imp 785 89
imp 782 786
imp 787 89
imp 788 89
imp 721 789
imp 790 89
imp 791 89
imp 310 792
imp 793 89
imp 794 89
all 795
imp 796 89
imp 797 89
all 798
imp 799 89
imp 800 89
all 801
imp 802 89
imp 803 89
imp 216 804
imp 805 89
imp 806 89
all 807
imp 808 89
imp 809 89
all 810
imp 811 89
all 812
all 813
all 814
all 815
all 816
imp 817 817
= 311 6
imp 819 89
all 820
imp 821 89
all 822
= 311 17
imp 824 89
all 825
imp 826 89
= 311 5
imp 828 89
all 829
imp 830 89
= 311 69
imp 832 89
all 833
imp 834 89
imp 831 835
imp 827 836
all 837
all 838
* 112 1
= 840 17
imp 841 89
all 842
imp 843 89
= 840 69
imp 845 89
all 846
imp 847 89
imp 844 848
all 849
all 850
all 851
imp 173 108
all 853
all 854
= 25 69
imp 856 89
all 857
imp 858 89
imp 831 859
all 860
all 861
= 8 112
imp 863 89
all 864
imp 865 89
= 59 17
imp 867 89
all 868
imp 869 89
imp 866 870
imp 831 871
all 872
imp 121 89
imp 873 874
imp 875 89
imp 876 89
imp 831 877
imp 878 89
imp 879 89
all 880
imp 881 89
all 882
all 883
= 7 346
imp 885 89
all 886
imp 887 89
* 346 1
+ 889 5
= 890 17
imp 891 89
all 892
imp 893 89
imp 894 89
imp 888 895
imp 896 89
imp 897 89
all 898
imp 899 89
all 900
all 901
* 241 1
+ 903 5
= 904 127
imp 905 89
all 906
imp 907 89
imp 908 89
imp 245 909
imp 910 89
imp 911 254
all 912
all 913
all 914
all 915
imp 254 89
all 917
imp 918 89
all 919
all 920
all 921
imp 831 197
all 923
* 5 5
* 5 925
s 926
= 58 927
imp 928 89
all 929
imp 930 89
imp 831 931
all 932
* 469 59
* 148 70
= 934 935
all 936
all 937
all 938
all 939
= 311 127
imp 941 89
all 942
imp 943 89
= 8 127
imp 945 89
all 946
imp 947 89
= 59 278
imp 949 89
all 950
imp 951 89
imp 948 952
imp 831 953
all 954
= 25 112
imp 956 89
all 957
imp 958 89
= 7 17
imp 960 89
all 961
imp 962 89
* 168 278
s 964
* 965 5
* 346 278
s 967
* 968 1
s 969
= 966 970
imp 971 89
all 972
imp 973 89
imp 974 89
all 975
imp 976 89
imp 963 977
imp 959 978
imp 955 979
imp 944 980
all 981
all 982
all 983
all 984
s 70
* 5 986
+ 987 1
* 17 988
s 989
s 69
* 991 986
= 990 992
all 993
all 994
all 995
= 59 112
imp 997 89
all 998
imp 999 89
imp 204 1000
imp 831 1001
all 1002
= 7 112
imp 1004 89
all 1005
imp 1006 89
* 6 127
s 1008
* 1009 1
* 348 17
s 1011
= 1010 1012
imp 1013 89
all 1014
imp 1015 89
imp 1007 1016
all 1017
imp 1018 89
all 1019
imp 1020 89
imp 1003 1021
imp 827 1022
all 1023
all 1024
s 889
+ 469 5
* 1026 1027
+ 17 1028
* 1 1027
+ 1030 17
* 1031 346
+ 1032 5
= 1029 1033
all 1034
all 1035
all 1036
all 1037
* 348 1
= 1039 5
imp 1040 89
all 1041
imp 1042 89
+ 278 5
= 1044 354
imp 1045 89
all 1046
imp 1047 89
imp 1048 89
imp 352 1049
imp 1050 89
imp 1043 1051
imp 361 1052
all 1053
all 1054
all 1055
all 1056
all 1057
= 59 127
imp 1059 89
all 1060
imp 1061 89
imp 866 1062
imp 831 1063
all 1064
= 5 354
imp 1066 89
all 1067
imp 1068 89
imp 1069 89
imp 352 1070
imp 1071 89
= 169 278
imp 1073 89
all 1074
imp 1075 89
* 168 387
s 1077
= 7 1078
imp 1079 89
all 1080
imp 1081 89
v n7
* 1 1078
+ 1084 5
= 1083 1085
imp 1086 89
all 1087
imp 1088 89
imp 1089 89
imp 1082 1090
imp 1091 89
= 112 1085
imp 1093 89
all 1094
imp 1095 89
imp 1096 89
imp 1082 1097
imp 1098 89
imp 1092 1099
imp 1076 1100
all 1101
all 1102
imp 1103 89
imp 1072 1104
imp 1105 89
imp 1106 89
all 1107
imp 1108 89
imp 866 1109
imp 1065 1110
imp 464 1111
all 1112
all 1113
all 1114
all 1115
imp 254 948
all 1117
all 1118
all 1119
all 1120
imp 200 963
all 1122
all 1123
= 325 279
imp 1125 89
all 1126
imp 1127 89
* 324 5
+ 1129 112
= 1130 278
* 324 1
+ 1132 17
= 1133 278
imp 1134 204
imp 1131 1135
imp 1128 1136
all 1137
all 1138
all 1139
all 1140
all 1141
all 1142
= 169 346
imp 1144 89
all 1145
imp 1146 89
+ 889 17
= 1148 127
imp 1149 89
all 1150
imp 1151 89
imp 1152 89
imp 1147 1153
imp 1154 89
= 890 127
imp 1156 89
all 1157
imp 1158 89
imp 1159 89
imp 888 1160
imp 1161 89
imp 1162 104
imp 1155 1163
all 1164
all 1165
all 1166
all 1167
imp 254 911
all 1169
all 1170
all 1171
all 1172
= 7 348
imp 1174 89
all 1175
imp 1176 89
+ 353 5
= 278 1178
imp 1179 89
all 1180
imp 1181 89
imp 1182 89
imp 1177 1183
imp 1184 89
imp 1185 104
imp 361 1186
all 1187
all 1188
all 1189
all 1190
all 1191
= 128 5
imp 1193 89
all 1194
imp 1195 89
* 168 127
s 1197
= 7 1198
imp 1199 89
all 1200
imp 1201 89
* 1 1198
+ 1203 5
= 112 1204
imp 1205 89
all 1206
imp 1207 89
imp 1208 89
imp 1202 1209
imp 1210 89
imp 1092 1211
imp 1076 1212
all 1213
all 1214
imp 1215 89
all 1216
imp 1217 89
imp 1196 1218
imp 873 1219
imp 831 1220
all 1221
all 1222
all 1223
all 1224
s 1129
= 582 1226
imp 1227 89
all 1228
imp 1229 89
* 1 1226
+ 1231 112
= 17 1232
imp 1233 89
all 1234
imp 1235 89
imp 1236 89
imp 1230 1237
imp 1238 89
= 169 387
imp 1240 89
all 1241
imp 1242 89
* 168 1083
s 1244
= 7 1245
imp 1246 89
all 1247
imp 1248 89
* 1 1245
+ 1250 5
= 281 1251
imp 1252 89
all 1253
imp 1254 89
imp 1255 89
imp 1249 1256
imp 1257 89
imp 1258 254
imp 1243 1259
all 1260
all 1261
imp 1262 89
imp 1239 1263
imp 1264 89
imp 1265 89
all 1266
imp 1267 89
imp 1268 89
all 1269
imp 1270 89
all 1271
all 1272
all 1273
all 1274
* 168 419
s 1276
= 7 1277
imp 1278 89
all 1279
imp 1280 89
* 1 1277
+ 1282 5
= 734 1283
imp 1284 89
all 1285
imp 1286 89
imp 1287 89
imp 1281 1288
imp 1289 89
* 168 341
s 1291
= 7 1292
imp 1293 89
all 1294
imp 1295 89
* 1 1292
+ 1297 5
= 234 1298
imp 1299 89
all 1300
imp 1301 89
imp 1302 89
imp 1296 1303
imp 1304 89
imp 1290 1305
imp 1243 1306
all 1307
all 1308
* 168 428
s 1310
= 7 1311
imp 1312 89
all 1313
imp 1314 89
* 1 1311
+ 1316 5
= 495 1317
imp 1318 89
all 1319
imp 1320 89
imp 1321 89
imp 1315 1322
imp 1323 89
imp 1324 1258
imp 1243 1325
all 1326
all 1327
= 113 127
imp 1329 89
all 1330
imp 1331 89
* 279 379
s 1333
= 169 1334
imp 1335 89
all 1336
imp 1337 89
v n22
* 1 1334
+ 1340 17
= 1339 1341
imp 1342 89
all 1343
imp 1344 89
imp 1345 89
imp 1338 1346
imp 1347 89
imp 1348 669
imp 1349 89
imp 1350 89
all 1351
imp 1352 89
imp 1353 89
all 1354
imp 1355 89
imp 1356 696
imp 1357 89
imp 1358 89
imp 361 1359
imp 1360 89
imp 1361 89
all 1362
imp 1363 89
imp 1364 89
all 1365
imp 1366 89
imp 345 1367
all 1368
imp 1369 89
imp 340 1370
imp 1371 89
imp 1372 89
imp 323 1373
imp 1374 89
imp 1375 89
all 1376
imp 1377 89
imp 1378 89
all 1379
imp 1380 89
* 279 390
s 1382
= 169 1383
imp 1384 89
all 1385
imp 1386 89
* 1 1383
+ 1388 17
= 497 1389
imp 1390 89
all 1391
imp 1392 89
imp 1393 89
imp 1387 1394
imp 1395 89
imp 1396 669
imp 1397 89
imp 1398 89
all 1399
imp 1400 89
imp 1401 89
all 1402
imp 1403 89
imp 1404 696
imp 1405 89
imp 1406 89
imp 361 1407
imp 1408 89
imp 1409 89
all 1410
imp 1411 89
imp 1412 89
all 1413
imp 1414 89
imp 345 1415
all 1416
imp 1417 89
imp 733 1418
imp 1419 89
imp 1420 89
imp 323 1421
imp 1422 89
imp 1423 89
all 1424
imp 1425 89
imp 1426 89
all 1427
imp 1428 89
imp 1429 786
imp 1430 89
imp 1431 89
imp 1381 1432
imp 1433 89
imp 1434 89
imp 310 1435
imp 1436 89
imp 1437 89
all 1438
imp 1439 89
imp 1440 89
all 1441
imp 1442 89
imp 1443 89
all 1444
imp 1445 89
imp 1446 89
imp 216 1447
imp 1448 89
* 279 369
s 1450
= 169 1451
imp 1452 89
all 1453
imp 1454 89
v n18
* 1 1451
+ 1457 17
= 1456 1458
imp 1459 89
all 1460
imp 1461 89
imp 1462 89
imp 1455 1463
imp 1464 89
imp 1465 669
imp 1466 89
imp 1467 89
all 1468
imp 1469 89
imp 1470 89
all 1471
imp 1472 89
imp 1473 696
imp 1474 89
imp 1475 89
imp 361 1476
imp 1477 89
imp 1478 89
all 1479
imp 1480 89
imp 1481 89
all 1482
imp 1483 89
imp 345 1484
all 1485
imp 1486 89
imp 340 1487
imp 1488 89
imp 1489 89
imp 323 1490
imp 1491 89
imp 1492 89
all 1493
imp 1494 89
imp 1495 89
all 1496
imp 1497 89
* 279 546
s 1499
= 169 1500
imp 1501 89
all 1502
imp 1503 89
* 1 1500
+ 1505 17
= 362 1506
imp 1507 89
all 1508
imp 1509 89
imp 1510 89
imp 1504 1511
imp 1512 89
imp 1513 669
imp 1514 89
imp 1515 89
all 1516
imp 1517 89
imp 1518 89
all 1519
imp 1520 89
imp 1521 696
imp 1522 89
imp 1523 89
imp 361 1524
imp 1525 89
imp 1526 89
all 1527
imp 1528 89
imp 1529 89
all 1530
imp 1531 89
imp 345 1532
all 1533
imp 1534 89
imp 733 1535
imp 1536 89
imp 1537 89
imp 323 1538
imp 1539 89
imp 1540 89
all 1541
imp 1542 89
imp 1543 89
all 1544
imp 1545 89
imp 1546 786
imp 1547 89
imp 1548 89
imp 1498 1549
imp 1550 89
imp 1551 89
imp 310 1552
imp 1553 89
imp 1554 89
all 1555
imp 1556 89
imp 1557 89
all 1558
imp 1559 89
imp 1560 89
all 1561
imp 1562 89
imp 1563 89
imp 216 1564
imp 1565 89
imp 1449 1566
imp 1332 1567
imp 1328 1568
imp 1309 1569
all 1570
all 1571
all 1572
all 1573
all 1574
all 1575
all 1576
all 1577
all 1578
all 1579
all 1580
all 1581
imp 1582 1582
* 168 281
s 1584
= 7 1585
imp 1586 89
all 1587
imp 1588 89
* 1 1585
+ 1590 5
= 341 1591
imp 1592 89
all 1593
imp 1594 89
imp 1595 89
imp 1589 1596
imp 1597 89
imp 1598 1092
imp 1076 1599
all 1600
all 1601
= 169 112
imp 1603 89
all 1604
imp 1605 89
= 278 1204
imp 1607 89
all 1608
imp 1609 89
imp 1610 89
imp 1202 1611
imp 1612 89
imp 1613 1092
imp 1606 1614
imp 1602 1615
all 1616
all 1617
all 1618
all 1619
all 1620
all 1621
all 1622
= 582 281
imp 1624 89
all 1625
imp 1626 89
* 346 387
s 1628
= 169 1629
imp 1630 89
all 1631
imp 1632 89
* 1 1629
+ 1634 17
= 1083 1635
imp 1636 89
all 1637
imp 1638 89
imp 1639 89
imp 1633 1640
imp 1641 89
imp 1185 806
imp 1642 1643
imp 1627 1644
all 1645
all 1646
all 1647
imp 1648 89
all 1649
imp 1650 89
imp 1651 89
all 1652
imp 1653 89
imp 1654 89
all 1655
imp 1656 89
imp 1657 89
all 1658
imp 1659 89
= 582 282
imp 1661 89
all 1662
imp 1663 89
imp 1664 1644
all 1665
all 1666
all 1667
imp 1668 89
all 1669
imp 1670 89
imp 1671 89
all 1672
imp 1673 89
imp 1674 89
all 1675
imp 1676 89
imp 1677 89
all 1678
imp 1679 89
imp 1660 1680
all 1681
= 582 0
imp 1683 89
all 1684
imp 1685 89
imp 1686 1644
all 1687
all 1688
all 1689
imp 1690 89
all 1691
imp 1692 89
imp 1693 89
all 1694
imp 1695 89
imp 1696 89
all 1697
imp 1698 89
imp 1699 89
all 1700
imp 1701 89
ind 1660
= 0 1635
imp 1704 89
all 1705
imp 1706 89
imp 1707 89
imp 1633 1708
imp 1709 89
= 0 371
imp 1711 89
all 1712
imp 1713 89
imp 1714 89
imp 368 1715
imp 1716 89
imp 1717 669
imp 1718 89
imp 1719 89
all 1720
imp 1721 89
imp 1722 89
all 1723
imp 1724 89
imp 1725 696
imp 1726 89
imp 1727 89
imp 361 1728
imp 1729 89
imp 1730 89
all 1731
imp 1732 89
imp 1733 89
all 1734
imp 1735 89
imp 345 1736
all 1737
imp 1738 89
imp 340 1739
imp 1740 89
imp 1741 89
imp 323 1742
imp 1743 89
imp 1744 89
all 1745
imp 1746 89
imp 1747 89
all 1748
imp 1749 89
imp 1750 789
imp 1751 89
imp 1752 89
imp 310 1753
imp 1754 89
imp 1755 89
all 1756
imp 1757 89
imp 1758 89
all 1759
imp 1760 89
imp 1761 89
all 1762
imp 1763 89
imp 1764 89
imp 216 1765
imp 1766 89
imp 1185 1767
imp 1710 1768
imp 1686 1769
all 1770
all 1771
all 1772
imp 1773 89
all 1774
imp 1775 89
imp 1776 89
all 1777
imp 1778 89
imp 1779 89
all 1780
imp 1781 89
hyp
spec 1700 0 1783
* 346 0
s 1785
= 169 1786
imp 1787 89
all 1788
imp 1789 89
* 1 1786
+ 1791 17
= 0 1792
imp 1793 89
all 1794
imp 1795 89
imp 1796 89
imp 1790 1797
imp 1798 89
* 279 0
s 1800
= 169 1801
imp 1802 89
all 1803
imp 1804 89
* 1 1801
+ 1806 17
= 0 1807
imp 1808 89
all 1809
imp 1810 89
imp 1811 89
imp 1805 1812
imp 1813 89
imp 1814 669
imp 1815 89
imp 1816 89
all 1817
imp 1818 89
imp 1819 89
all 1820
imp 1821 89
imp 1822 696
imp 1823 89
imp 1824 89
imp 361 1825
imp 1826 89
imp 1827 89
all 1828
imp 1829 89
imp 1830 89
all 1831
imp 1832 89
imp 345 1833
all 1834
imp 1835 89
imp 340 1836
imp 1837 89
imp 1838 89
imp 323 1839
imp 1840 89
imp 1841 89
all 1842
imp 1843 89
imp 1844 89
all 1845
imp 1846 89
imp 1847 789
imp 1848 89
imp 1849 89
imp 310 1850
imp 1851 89
imp 1852 89
all 1853
imp 1854 89
imp 1855 89
all 1856
imp 1857 89
imp 1858 89
all 1859
imp 1860 89
imp 1861 89
imp 216 1862
imp 1863 89
imp 1185 1864
imp 1799 1865
imp 1686 1866
all 1867
all 1868
all 1869
imp 1870 89
all 1871
imp 1872 89
imp 1873 89
all 1874
imp 1875 89
spec 1780 0 1783
= 0 1178
imp 1878 89
all 1879
imp 1880 89
imp 1881 89
imp 1177 1882
imp 1883 89
= 0 742
imp 1885 89
all 1886
imp 1887 89
imp 1888 89
imp 740 1889
imp 1890 89
imp 1891 669
imp 1892 89
imp 1893 89
all 1894
imp 1895 89
imp 1896 89
all 1897
imp 1898 89
imp 1899 696
imp 1900 89
imp 1901 89
imp 361 1902
imp 1903 89
imp 1904 89
all 1905
imp 1906 89
imp 1907 89
all 1908
imp 1909 89
imp 345 1910
all 1911
imp 1912 89
imp 733 1913
imp 1914 89
imp 1915 89
imp 323 1916
imp 1917 89
imp 1918 89
all 1919
imp 1920 89
imp 1921 89
all 1922
imp 1923 89
imp 1924 786
imp 1925 89
imp 1926 89
imp 1847 1927
imp 1928 89
imp 1929 89
imp 310 1930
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
imp 216 1942
imp 1943 89
imp 1884 1944
imp 1799 1945
imp 1686 1946
all 1947
all 1948
all 1949
imp 1950 89
all 1951
imp 1952 89
spec 1874 0 1783
= 7 1786
imp 1955 89
all 1956
imp 1957 89
+ 1791 5
= 0 1959
imp 1960 89
all 1961
imp 1962 89
imp 1963 89
imp 1958 1964
imp 1965 89
imp 733 1836
imp 1967 89
imp 1968 89
imp 323 1969
imp 1970 89
imp 1971 89
all 1972
imp 1973 89
imp 1974 89
all 1975
imp 1976 89
imp 1977 786
imp 1978 89
imp 1979 89
imp 1847 1980
imp 1981 89
imp 1982 89
imp 310 1983
imp 1984 89
imp 1985 89
all 1986
imp 1987 89
imp 1988 89
all 1989
imp 1990 89
imp 1991 89
all 1992
imp 1993 89
imp 1994 89
imp 216 1995
imp 1996 89
imp 1966 1997
imp 1799 1998
imp 1686 1999
all 2000
all 2001
all 2002
spec 1951 0 1783
= 582 112
imp 2005 89
all 2006
imp 2007 89
spec 181 17 1783
= 2 112
imp 2010 89
all 2011
imp 2012 89
= 325 0
imp 2014 89
all 2015
imp 2016 89
= 325 5
imp 2018 89
all 2019
imp 2020 89
imp 97 2021
imp 2017 2022
= 280 17
imp 2024 89
all 2025
imp 2026 89
= 280 5
imp 2028 89
all 2029
imp 2030 89
imp 108 2031
imp 2027 2032
all 2033
spec 125 168 1783
spec 2034 0 2035
spec 2023 17 2036
mp 1686 2037 1783
spec 97 17 1783
mp 2013 2038 2039
mp 2008 2009 2040
intro 2041
dne 2042
intro 2043
intro 2044
intro 2045
gen 2046
gen 2047
gen 2048
mp 2003 2004 2049
intro 2050
mp 1953 1954 2051
intro 2052
mp 1876 1877 2053
intro 2054
mp 1782 1784 2055
intro 2056
mp 1702 1703 2057
s 341
= 582 2059
imp 2060 89
all 2061
imp 2062 89
imp 2063 1644
all 2064
all 2065
all 2066
imp 2067 89
all 2068
imp 2069 89
imp 2070 89
all 2071
imp 2072 89
imp 2073 89
all 2074
imp 2075 89
imp 2076 89
all 2077
imp 2078 89
= 582 235
imp 2080 89
all 2081
imp 2082 89
imp 2083 1644
all 2084
all 2085
all 2086
imp 2087 89
all 2088
imp 2089 89
imp 2090 89
all 2091
imp 2092 89
imp 2093 89
all 2094
imp 2095 89
imp 2096 89
all 2097
imp 2098 89
= 582 429
imp 2100 89
all 2101
imp 2102 89
imp 2103 1644
all 2104
all 2105
all 2106
imp 2107 89
all 2108
imp 2109 89
imp 2110 89
all 2111
imp 2112 89
imp 2113 89
all 2114
imp 2115 89
imp 2116 89
all 2117
imp 2118 89
s 495
= 582 2120
imp 2121 89
all 2122
imp 2123 89
imp 2124 1644
all 2125
all 2126
all 2127
imp 2128 89
all 2129
imp 2130 89
imp 2131 89
all 2132
imp 2133 89
imp 2134 89
all 2135
imp 2136 89
imp 2137 89
all 2138
imp 2139 89
s 734
= 169 2141
imp 2142 89
all 2143
imp 2144 89
imp 2145 274
all 2146
all 2147
s 2120
* 2149 5
s 2150
= 280 2151
imp 2152 89
all 2153
imp 2154 89
* 1 2151
+ 2156 278
= 17 2157
imp 2158 89
all 2159
imp 2160 89
imp 2161 89
imp 2155 2162
imp 2163 89
imp 2164 89
imp 2148 2165
imp 2166 89
imp 2167 89
imp 233 2168
imp 2169 89
imp 2170 89
all 2171
imp 2172 89
imp 2173 89
all 2174
imp 2175 89
* 2120 5
s 2177
= 325 2178
imp 2179 89
all 2180
imp 2181 89
* 1 2178
+ 2183 127
= 17 2184
imp 2185 89
all 2186
imp 2187 89
imp 2188 89
imp 2182 2189
imp 2190 89
= 7 419
imp 2192 89
all 2193
imp 2194 89
= 169 500
imp 2196 89
all 2197
imp 2198 89
imp 2199 274
all 2200
all 2201
* 510 5
s 2203
= 389 2204
imp 2205 89
all 2206
imp 2207 89
* 1 2204
+ 2209 387
= 17 2210
imp 2211 89
all 2212
imp 2213 89
imp 2214 89
imp 2208 2215
imp 2216 89
imp 2217 89
imp 2202 2218
imp 2219 89
imp 2220 89
imp 233 2221
imp 2222 89
imp 2223 89
all 2224
imp 2225 89
imp 2226 89
all 2227
imp 2228 89
s 379
s 2230
+ 2231 1
= 2232 341
imp 2233 89
all 2234
imp 2235 89
imp 2236 191
= 490 2230
imp 2238 89
all 2239
imp 2240 89
v n24
s 2242
= 496 2243
v n29
s 2245
= 169 2246
imp 2247 89
all 2248
imp 2249 89
imp 2250 274
all 2251
all 2252
v n27
s 2254
s 2255
* 2256 5
s 2257
= 280 2258
imp 2259 89
all 2260
imp 2261 89
* 1 2258
+ 2263 278
= 17 2264
imp 2265 89
all 2266
imp 2267 89
imp 2268 89
imp 2262 2269
imp 2270 89
imp 2271 89
imp 2253 2272
imp 2273 89
imp 2274 89
imp 233 2275
imp 2276 89
imp 2277 89
all 2278
imp 2279 89
imp 2280 89
all 2281
imp 2282 89
imp 2283 618
imp 2284 89
imp 2285 89
imp 2244 2286
imp 2287 89
imp 2288 89
all 2289
imp 2290 89
imp 2291 89
all 2292
imp 2293 89
imp 2294 89
all 2295
imp 2296 89
imp 2297 89
all 2298
imp 2299 89
imp 2241 2300
imp 2301 89
imp 2237 2302
imp 2303 89
imp 2304 641
imp 2305 89
imp 2306 89
imp 481 2307
imp 2308 89
imp 2309 89
imp 457 2310
imp 2311 89
imp 2312 89
imp 2229 2313
imp 2314 89
imp 2315 89
all 2316
imp 2317 89
imp 2318 89
all 2319
imp 2320 89
imp 2321 89
all 2322
imp 2323 89
imp 2324 89
all 2325
imp 2326 89
imp 2327 666
imp 2328 89
imp 2329 89
imp 1513 2330
imp 2331 89
imp 2332 89
all 2333
imp 2334 89
imp 2335 89
all 2336
imp 2337 89
imp 2338 696
imp 2339 89
imp 2340 89
imp 361 2341
imp 2342 89
imp 2343 89
all 2344
imp 2345 89
imp 2346 89
all 2347
imp 2348 89
imp 2195 2349
all 2350
imp 2351 89
imp 2191 2352
imp 2353 89
imp 2354 89
imp 323 2355
imp 2356 89
imp 2357 89
all 2358
imp 2359 89
imp 2360 89
all 2361
imp 2362 89
= 582 2178
imp 2364 89
all 2365
imp 2366 89
+ 2183 112
= 17 2368
imp 2369 89
all 2370
imp 2371 89
imp 2372 89
imp 2367 2373
imp 2374 89
* 279 419
s 2376
= 169 2377
imp 2378 89
all 2379
imp 2380 89
* 1 2377
+ 2382 17
= 734 2383
imp 2384 89
all 2385
imp 2386 89
imp 2387 89
imp 2381 2388
imp 2389 89
imp 2390 2330
imp 2391 89
imp 2392 89
all 2393
imp 2394 89
imp 2395 89
all 2396
imp 2397 89
imp 2398 696
imp 2399 89
imp 2400 89
imp 361 2401
imp 2402 89
imp 2403 89
all 2404
imp 2405 89
imp 2406 89
all 2407
imp 2408 89
imp 2195 2409
all 2410
imp 2411 89
imp 2375 2412
imp 2413 89
imp 2414 89
imp 323 2415
imp 2416 89
imp 2417 89
all 2418
imp 2419 89
imp 2420 89
all 2421
imp 2422 89
imp 2423 786
imp 2424 89
imp 2425 89
imp 2363 2426
imp 2427 89
imp 2428 89
imp 2176 2429
imp 2430 89
imp 2431 89
all 2432
imp 2433 89
imp 2434 89
all 2435
imp 2436 89
imp 2437 89
all 2438
imp 2439 89
imp 2440 89
imp 216 2441
imp 2442 89
imp 2443 89
all 2444
imp 2445 89
imp 2446 89
all 2447
= 362 742
imp 2449 89
all 2450
imp 2451 89
imp 2452 89
imp 740 2453
imp 2454 89
imp 2455 669
imp 2456 89
imp 2457 89
all 2458
imp 2459 89
imp 2460 89
all 2461
imp 2462 89
imp 2463 696
imp 2464 89
imp 2465 89
imp 361 2466
imp 2467 89
imp 2468 89
all 2469
imp 2470 89
imp 2471 89
all 2472
imp 2473 89
imp 345 2474
all 2475
imp 2476 89
imp 733 2477
imp 2478 89
imp 2479 89
imp 323 2480
imp 2481 89
imp 2482 89
all 2483
imp 2484 89
imp 2485 89
all 2486
imp 2487 89
imp 2488 786
imp 2489 89
imp 2490 89
imp 1498 2491
imp 2492 89
imp 2493 89
imp 310 2494
imp 2495 89
imp 2496 89
all 2497
imp 2498 89
imp 2499 89
all 2500
imp 2501 89
imp 2502 89
all 2503
imp 2504 89
imp 2505 89
imp 216 2506
imp 2507 89
imp 2508 89
all 2509
imp 2510 89
imp 2511 89
all 2512
imp 2513 89
all 2514
* 279 1456
s 2516
= 169 2517
imp 2518 89
all 2519
imp 2520 89
* 1 2517
+ 2522 17
= 390 2523
imp 2524 89
all 2525
imp 2526 89
imp 2527 89
imp 2521 2528
imp 2529 89
imp 2530 669
imp 2531 89
imp 2532 89
all 2533
imp 2534 89
imp 2535 89
all 2536
imp 2537 89
imp 2538 696
imp 2539 89
imp 2540 89
imp 361 2541
imp 2542 89
imp 2543 89
all 2544
imp 2545 89
imp 2546 89
all 2547
imp 2548 89
imp 345 2549
all 2550
imp 2551 89
imp 340 2552
imp 2553 89
imp 2554 89
imp 323 2555
imp 2556 89
imp 2557 89
all 2558
imp 2559 89
imp 2560 89
all 2561
imp 2562 89
imp 2563 789
imp 2564 89
imp 2565 89
imp 310 2566
imp 2567 89
imp 2568 89
all 2569
imp 2570 89
imp 2571 89
all 2572
imp 2573 89
imp 2574 89
all 2575
imp 2576 89
imp 2577 89
imp 216 2578
imp 2579 89
imp 2580 89
all 2581
imp 2582 89
imp 2583 89
all 2584
imp 2585 89
all 2586
all 2587
= 497 371
imp 2589 89
all 2590
imp 2591 89
imp 2592 89
imp 368 2593
imp 2594 89
imp 2595 669
imp 2596 89
imp 2597 89
all 2598
imp 2599 89
imp 2600 89
all 2601
imp 2602 89
imp 2603 696
imp 2604 89
imp 2605 89
imp 361 2606
imp 2607 89
imp 2608 89
all 2609
imp 2610 89
imp 2611 89
all 2612
imp 2613 89
imp 345 2614
all 2615
imp 2616 89
imp 340 2617
imp 2618 89
imp 2619 89
imp 323 2620
imp 2621 89
imp 2622 89
all 2623
imp 2624 89
imp 2625 89
all 2626
imp 2627 89
imp 2628 789
imp 2629 89
imp 2630 89
imp 310 2631
imp 2632 89
imp 2633 89
all 2634
imp 2635 89
imp 2636 89
all 2637
imp 2638 89
imp 2639 89
all 2640
imp 2641 89
imp 2642 89
imp 216 2643
imp 2644 89
imp 2645 89
all 2646
imp 2647 89
imp 2648 89
all 2649
imp 2650 89
all 2651
all 2652
all 2653
mp 817 1783 1783
spec 816 112 2655
spec 2654 17 2656
spec 2588 5 2657
spec 2515 1 2658
spec 812 127 2659
= 582 420
imp 2661 89
all 2662
imp 2663 89
imp 2664 1644
all 2665
all 2666
all 2667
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
= 582 2141
imp 2681 89
all 2682
imp 2683 89
imp 2684 1644
all 2685
all 2686
all 2687
imp 2688 89
all 2689
imp 2690 89
imp 2691 89
all 2692
imp 2693 89
imp 2694 89
all 2695
imp 2696 89
imp 2697 89
all 2698
imp 2699 89
* 2059 5
s 2701
= 325 2702
imp 2703 89
all 2704
imp 2705 89
* 1 2702
+ 2707 127
= 17 2708
imp 2709 89
all 2710
imp 2711 89
imp 2712 89
imp 2706 2713
imp 2714 89
= 169 428
imp 2716 89
all 2717
imp 2718 89
imp 1305 254
imp 2719 2720
all 2721
all 2722
imp 2723 89
imp 2715 2724
imp 2725 89
imp 2726 89
all 2727
imp 2728 89
imp 2729 89
all 2730
* 235 5
s 2732
= 582 2733
imp 2734 89
all 2735
imp 2736 89
* 1 2733
+ 2738 112
= 17 2739
imp 2740 89
all 2741
imp 2742 89
imp 2743 89
imp 2737 2744
imp 2745 89
= 169 495
imp 2747 89
all 2748
imp 2749 89
* 168 234
s 2751
= 7 2752
imp 2753 89
all 2754
imp 2755 89
* 1 2752
+ 2757 5
= 428 2758
imp 2759 89
all 2760
imp 2761 89
imp 2762 89
imp 2756 2763
imp 2764 89
imp 2765 254
imp 2750 2766
all 2767
all 2768
imp 2769 89
imp 2746 2770
imp 2771 89
imp 2772 89
all 2773
imp 2774 89
imp 2775 89
all 2776
imp 2777 89
imp 1324 254
imp 1243 2779
all 2780
all 2781
imp 2782 89
imp 1239 2783
imp 2784 89
imp 2785 89
all 2786
imp 2787 89
imp 2788 89
all 2789
imp 2790 89
all 2791
= 419 1251
imp 2793 89
all 2794
imp 2795 89
imp 2796 89
imp 1249 2797
imp 2798 89
imp 2799 254
imp 1243 2800
all 2801
all 2802
imp 2803 89
imp 1239 2804
imp 2805 89
imp 2806 89
all 2807
imp 2808 89
imp 2809 89
all 2810
imp 2811 89
all 2812
all 2813
spec 1274 278 1783
spec 2814 127 2815
spec 2792 387 2816
spec 2778 5 2817
= 582 547
imp 2819 89
all 2820
imp 2821 89
imp 2822 1644
all 2823
all 2824
all 2825
imp 2826 89
all 2827
imp 2828 89
imp 2829 89
all 2830
imp 2831 89
imp 2832 89
all 2833
imp 2834 89
imp 2835 89
all 2836
imp 2837 89
s 362
= 582 2839
imp 2840 89
all 2841
imp 2842 89
imp 2843 1644
all 2844
all 2845
all 2846
imp 2847 89
all 2848
imp 2849 89
imp 2850 89
all 2851
imp 2852 89
imp 2853 89
all 2854
imp 2855 89
imp 2856 89
all 2857
imp 2858 89
* 429 5
s 2860
= 280 2861
imp 2862 89
all 2863
imp 2864 89
* 1 2861
+ 2866 278
= 17 2867
imp 2868 89
all 2869
imp 2870 89
imp 2871 89
imp 2865 2872
imp 2873 89
= 169 419
imp 2875 89
all 2876
imp 2877 89
imp 2878 2720
all 2879
all 2880
imp 2881 89
imp 2874 2882
imp 2883 89
imp 2884 89
all 2885
imp 2886 89
imp 2887 89
all 2888
= 169 734
imp 2890 89
all 2891
imp 2892 89
imp 2893 2766
all 2894
all 2895
imp 2896 89
imp 2375 2897
imp 2898 89
imp 2899 89
all 2900
imp 2901 89
imp 2902 89
all 2903
imp 2904 89
spec 2792 281 2816
spec 2905 17 2906
= 582 482
imp 2908 89
all 2909
imp 2910 89
imp 2911 1644
all 2912
all 2913
all 2914
imp 2915 89
all 2916
imp 2917 89
imp 2918 89
all 2919
imp 2920 89
imp 2921 89
all 2922
imp 2923 89
imp 2924 89
all 2925
imp 2926 89
s 1456
= 582 2928
imp 2929 89
all 2930
imp 2931 89
imp 2932 1644
all 2933
all 2934
all 2935
imp 2936 89
all 2937
imp 2938 89
imp 2939 89
all 2940
imp 2941 89
imp 2942 89
all 2943
imp 2944 89
imp 2945 89
all 2946
imp 2947 89
= 234 1635
imp 2949 89
all 2950
imp 2951 89
imp 2952 89
imp 1633 2953
imp 2954 89
imp 1185 2645
imp 2955 2956
imp 2911 2957
all 2958
all 2959
all 2960
imp 2961 89
all 2962
imp 2963 89
imp 2964 89
all 2965
imp 2966 89
imp 2967 89
all 2968
imp 2969 89
spec 2946 112 1783
* 346 281
s 2972
= 169 2973
imp 2974 89
all 2975
imp 2976 89
* 1 2973
+ 2978 17
= 341 2979
imp 2980 89
all 2981
imp 2982 89
imp 2983 89
imp 2977 2984
imp 2985 89
imp 1185 2580
imp 2986 2987
imp 2843 2988
all 2989
all 2990
all 2991
imp 2992 89
all 2993
imp 2994 89
imp 2995 89
all 2996
imp 2997 89
spec 2968 17 1783
* 346 1083
s 3000
= 169 3001
imp 3002 89
all 3003
imp 3004 89
* 1 3001
+ 3006 17
= 281 3007
imp 3008 89
all 3009
imp 3010 89
imp 3011 89
imp 3005 3012
imp 3013 89
= 387 1178
imp 3015 89
all 3016
imp 3017 89
imp 3018 89
imp 1177 3019
imp 3020 89
imp 3021 2508
imp 3014 3022
imp 2822 3023
all 3024
all 3025
all 3026
imp 3027 89
all 3028
imp 3029 89
spec 2996 5 1783
spec 3028 1 1783
= 17 419
imp 3033 89
= 582 734
imp 3035 89
all 3036
imp 3037 89
* 279 1339
s 3039
= 169 3040
imp 3041 89
all 3042
imp 3043 89
* 1 3040
+ 3045 17
= 509 3046
imp 3047 89
all 3048
imp 3049 89
imp 3050 89
imp 3044 3051
imp 3052 89
imp 3053 669
imp 3054 89
imp 3055 89
all 3056
imp 3057 89
imp 3058 89
all 3059
imp 3060 89
imp 3061 696
imp 3062 89
imp 3063 89
imp 361 3064
imp 3065 89
imp 3066 89
all 3067
imp 3068 89
imp 3069 89
all 3070
imp 3071 89
imp 345 3072
all 3073
imp 3074 89
imp 340 3075
imp 3076 89
imp 3077 89
imp 323 3078
imp 3079 89
imp 3080 89
all 3081
imp 3082 89
imp 3083 89
all 3084
imp 3085 89
* 279 497
s 3087
= 169 3088
imp 3089 89
all 3090
imp 3091 89
* 1 3088
+ 3093 17
= 379 3094
imp 3095 89
all 3096
imp 3097 89
imp 3098 89
imp 3092 3099
imp 3100 89
imp 3101 669
imp 3102 89
imp 3103 89
all 3104
imp 3105 89
imp 3106 89
all 3107
imp 3108 89
imp 3109 696
imp 3110 89
imp 3111 89
imp 361 3112
imp 3113 89
imp 3114 89
all 3115
imp 3116 89
imp 3117 89
all 3118
imp 3119 89
imp 345 3120
all 3121
imp 3122 89
imp 733 3123
imp 3124 89
imp 3125 89
imp 323 3126
imp 3127 89
imp 3128 89
all 3129
imp 3130 89
imp 3131 89
all 3132
imp 3133 89
imp 3134 786
imp 3135 89
imp 3136 89
imp 3086 3137
imp 3138 89
imp 3139 89
imp 310 3140
imp 3141 89
imp 3142 89
all 3143
imp 3144 89
imp 3145 89
all 3146
imp 3147 89
imp 3148 89
all 3149
imp 3150 89
imp 3151 89
imp 216 3152
imp 3153 89
= 113 734
imp 3155 89
all 3156
imp 3157 89
= 169 362
imp 3159 89
all 3160
imp 3161 89
* 168 495
s 3163
= 7 3164
imp 3165 89
all 3166
imp 3167 89
* 1 3164
+ 3169 5
= 419 3170
imp 3171 89
all 3172
imp 3173 89
imp 3174 89
imp 3168 3175
imp 3176 89
imp 3177 1092
imp 3162 3178
all 3179
all 3180
* 168 734
s 3182
= 7 3183
imp 3184 89
all 3185
imp 3186 89
* 1 3183
+ 3188 5
= 546 3189
imp 3190 89
all 3191
imp 3192 89
imp 3193 89
imp 3187 3194
imp 3195 89
imp 3196 1598
imp 3162 3197
all 3198
all 3199
* 168 546
s 3201
= 7 3202
imp 3203 89
all 3204
imp 3205 89
* 1 3202
+ 3207 5
= 362 3208
imp 3209 89
all 3210
imp 3211 89
imp 3212 89
imp 3206 3213
imp 3214 89
imp 3215 1305
imp 542 3216
all 3217
all 3218
imp 1290 1258
imp 542 3220
all 3221
all 3222
= 128 546
imp 3224 89
all 3225
imp 3226 89
= 70 0
= 169 429
imp 3229 89
all 3230
imp 3231 89
imp 3232 274
all 3233
all 3234
s 2059
* 3236 5
s 3237
= 280 3238
imp 3239 89
all 3240
imp 3241 89
* 1 3238
+ 3243 278
= 17 3244
imp 3245 89
all 3246
imp 3247 89
imp 3248 89
imp 3242 3249
imp 3250 89
imp 3251 89
imp 3235 3252
imp 3253 89
imp 3254 89
imp 233 3255
imp 3256 89
imp 3257 89
all 3258
imp 3259 89
imp 3260 89
all 3261
imp 3262 89
= 7 234
imp 3264 89
all 3265
imp 3266 89
* 279 509
s 3268
= 169 3269
imp 3270 89
all 3271
imp 3272 89
* 1 3269
+ 3274 17
= 2242 3275
imp 3276 89
all 3277
imp 3278 89
imp 3279 89
imp 3273 3280
imp 3281 89
= 169 1339
imp 3283 89
all 3284
imp 3285 89
imp 3286 274
all 3287
all 3288
* 498 5
s 3290
= 389 3291
imp 3292 89
all 3293
imp 3294 89
* 1 3291
+ 3296 387
= 17 3297
imp 3298 89
all 3299
imp 3300 89
imp 3301 89
imp 3295 3302
imp 3303 89
imp 3304 89
imp 3289 3305
imp 3306 89
imp 3307 89
imp 233 3308
imp 3309 89
imp 3310 89
all 3311
imp 3312 89
imp 3313 89
all 3314
imp 3315 89
s 2928
+ 3317 1
= 3318 341
imp 3319 89
all 3320
imp 3321 89
imp 3322 191
= 490 2928
imp 3324 89
all 3325
imp 3326 89
= 496 2230
v n26
s 3329
= 169 3330
imp 3331 89
all 3332
imp 3333 89
imp 3334 274
all 3335
all 3336
s 2243
* 3338 5
s 3339
= 280 3340
imp 3341 89
all 3342
imp 3343 89
* 1 3340
+ 3345 278
= 17 3346
imp 3347 89
all 3348
imp 3349 89
imp 3350 89
imp 3344 3351
imp 3352 89
imp 3353 89
imp 3337 3354
imp 3355 89
imp 3356 89
imp 233 3357
imp 3358 89
imp 3359 89
all 3360
imp 3361 89
imp 3362 89
all 3363
imp 3364 89
imp 3365 618
imp 3366 89
imp 3367 89
imp 3328 3368
imp 3369 89
imp 3370 89
all 3371
imp 3372 89
imp 3373 89
all 3374
imp 3375 89
imp 3376 89
all 3377
imp 3378 89
imp 3379 89
all 3380
imp 3381 89
imp 3327 3382
imp 3383 89
imp 3323 3384
imp 3385 89
imp 3386 641
imp 3387 89
imp 3388 89
imp 481 3389
imp 3390 89
imp 3391 89
imp 457 3392
imp 3393 89
imp 3394 89
imp 3316 3395
imp 3396 89
imp 3397 89
all 3398
imp 3399 89
imp 3400 89
all 3401
imp 3402 89
imp 3403 89
all 3404
imp 3405 89
imp 3406 89
all 3407
imp 3408 89
imp 3409 666
imp 3410 89
imp 3411 89
imp 3282 3412
imp 3413 89
imp 3414 89
all 3415
imp 3416 89
imp 3417 89
all 3418
imp 3419 89
imp 3420 696
imp 3421 89
imp 3422 89
imp 361 3423
imp 3424 89
imp 3425 89
all 3426
imp 3427 89
imp 3428 89
all 3429
imp 3430 89
imp 3267 3431
all 3432
imp 3433 89
imp 2715 3434
imp 3435 89
imp 3436 89
imp 323 3437
imp 3438 89
imp 3439 89
all 3440
imp 3441 89
imp 3442 89
all 3443
imp 3444 89
= 582 2702
imp 3446 89
all 3447
imp 3448 89
+ 2707 112
= 17 3450
imp 3451 89
all 3452
imp 3453 89
imp 3454 89
imp 3449 3455
imp 3456 89
imp 1348 3412
imp 3458 89
imp 3459 89
all 3460
imp 3461 89
imp 3462 89
all 3463
imp 3464 89
imp 3465 696
imp 3466 89
imp 3467 89
imp 361 3468
imp 3469 89
imp 3470 89
all 3471
imp 3472 89
imp 3473 89
all 3474
imp 3475 89
imp 3267 3476
all 3477
imp 3478 89
imp 3457 3479
imp 3480 89
imp 3481 89
imp 323 3482
imp 3483 89
imp 3484 89
all 3485
imp 3486 89
imp 3487 89
all 3488
imp 3489 89
= 1044 784
imp 3491 89
imp 3490 3492
imp 3493 89
imp 3494 89
imp 3445 3495
imp 3496 89
imp 3497 89
imp 3263 3498
imp 3499 89
imp 3500 89
all 3501
imp 3502 89
imp 3503 89
all 3504
imp 3505 89
imp 3506 89
all 3507
imp 3508 89
imp 3509 89
imp 3228 3510
imp 3511 89
imp 1465 3412
imp 3513 89
imp 3514 89
all 3515
imp 3516 89
imp 3517 89
all 3518
imp 3519 89
imp 3520 696
imp 3521 89
imp 3522 89
imp 361 3523
imp 3524 89
imp 3525 89
all 3526
imp 3527 89
imp 3528 89
all 3529
imp 3530 89
imp 3267 3531
all 3532
imp 3533 89
imp 2715 3534
imp 3535 89
imp 3536 89
imp 323 3537
imp 3538 89
imp 3539 89
all 3540
imp 3541 89
imp 3542 89
all 3543
imp 3544 89
imp 1513 3412
imp 3546 89
imp 3547 89
all 3548
imp 3549 89
imp 3550 89
all 3551
imp 3552 89
imp 3553 696
imp 3554 89
imp 3555 89
imp 361 3556
imp 3557 89
imp 3558 89
all 3559
imp 3560 89
imp 3561 89
all 3562
imp 3563 89
imp 3267 3564
all 3565
imp 3566 89
imp 3457 3567
imp 3568 89
imp 3569 89
imp 323 3570
imp 3571 89
imp 3572 89
all 3573
imp 3574 89
imp 3575 89
all 3576
imp 3577 89
imp 3578 3492
imp 3579 89
imp 3580 89
imp 3545 3581
imp 3582 89
imp 3583 89
imp 3263 3584
imp 3585 89
imp 3586 89
all 3587
imp 3588 89
imp 3589 89
all 3590
imp 3591 89
imp 3592 89
all 3593
imp 3594 89
imp 3595 89
imp 3228 3596
imp 3597 89
imp 3512 3598
imp 3227 3599
imp 3223 3600
imp 3219 3601
= 169 1456
imp 3603 89
all 3604
imp 3605 89
* 168 362
s 3607
= 7 3608
imp 3609 89
all 3610
imp 3611 89
* 1 3608
+ 3613 5
= 369 3614
imp 3615 89
all 3616
imp 3617 89
imp 3618 89
imp 3612 3619
imp 3620 89
imp 3621 2765
imp 3606 3622
all 3623
all 3624
imp 3606 3197
all 3626
all 3627
+ 278 1
= 3629 362
imp 3630 89
all 3631
imp 3632 89
= 169 2120
imp 3634 89
all 3635
imp 3636 89
imp 3637 274
all 3638
all 3639
s 235
* 3641 5
s 3642
= 280 3643
imp 3644 89
all 3645
imp 3646 89
* 1 3643
+ 3648 278
= 17 3649
imp 3650 89
all 3651
imp 3652 89
imp 3653 89
imp 3647 3654
imp 3655 89
imp 3656 89
imp 3640 3657
imp 3658 89
imp 3659 89
imp 233 3660
imp 3661 89
imp 3662 89
all 3663
imp 3664 89
imp 3665 89
all 3666
imp 3667 89
= 325 2733
imp 3669 89
all 3670
imp 3671 89
+ 2738 127
= 17 3673
imp 3674 89
all 3675
imp 3676 89
imp 3677 89
imp 3672 3678
imp 3679 89
= 7 428
imp 3681 89
all 3682
imp 3683 89
* 279 2242
s 3685
= 169 3686
imp 3687 89
all 3688
imp 3689 89
* 1 3686
+ 3691 17
= 500 3692
imp 3693 89
all 3694
imp 3695 89
imp 3696 89
imp 3690 3697
imp 3698 89
= 169 509
imp 3700 89
all 3701
imp 3702 89
imp 3703 274
all 3704
all 3705
* 2230 5
s 3707
= 389 3708
imp 3709 89
all 3710
imp 3711 89
* 1 3708
+ 3713 387
= 17 3714
imp 3715 89
all 3716
imp 3717 89
imp 3718 89
imp 3712 3719
imp 3720 89
imp 3721 89
imp 3706 3722
imp 3723 89
imp 3724 89
imp 233 3725
imp 3726 89
imp 3727 89
all 3728
imp 3729 89
imp 3730 89
all 3731
imp 3732 89
s 391
+ 3734 1
= 3735 341
imp 3736 89
all 3737
imp 3738 89
imp 3739 191
= 490 391
imp 3741 89
all 3742
imp 3743 89
s 1339
= 496 3745
= 169 2255
imp 3747 89
all 3748
imp 3749 89
imp 3750 274
all 3751
all 3752
s 501
* 3754 5
s 3755
= 280 3756
imp 3757 89
all 3758
imp 3759 89
* 1 3756
+ 3761 278
= 17 3762
imp 3763 89
all 3764
imp 3765 89
imp 3766 89
imp 3760 3767
imp 3768 89
imp 3769 89
imp 3753 3770
imp 3771 89
imp 3772 89
imp 233 3773
imp 3774 89
imp 3775 89
all 3776
imp 3777 89
imp 3778 89
all 3779
imp 3780 89
imp 3781 618
imp 3782 89
imp 3783 89
imp 3746 3784
imp 3785 89
imp 3786 89
all 3787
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
imp 3744 3798
imp 3799 89
imp 3740 3800
imp 3801 89
imp 3802 641
imp 3803 89
imp 3804 89
imp 481 3805
imp 3806 89
imp 3807 89
imp 457 3808
imp 3809 89
imp 3810 89
imp 3733 3811
imp 3812 89
imp 3813 89
all 3814
imp 3815 89
imp 3816 89
all 3817
imp 3818 89
imp 3819 89
all 3820
imp 3821 89
imp 3822 89
all 3823
imp 3824 89
imp 3825 666
imp 3826 89
imp 3827 89
imp 3699 3828
imp 3829 89
imp 3830 89
all 3831
imp 3832 89
imp 3833 89
all 3834
imp 3835 89
imp 3836 696
imp 3837 89
imp 3838 89
imp 361 3839
imp 3840 89
imp 3841 89
all 3842
imp 3843 89
imp 3844 89
all 3845
imp 3846 89
imp 3684 3847
all 3848
imp 3849 89
imp 3680 3850
imp 3851 89
imp 3852 89
imp 323 3853
imp 3854 89
imp 3855 89
all 3856
imp 3857 89
imp 3858 89
all 3859
imp 3860 89
imp 3053 3828
imp 3862 89
imp 3863 89
all 3864
imp 3865 89
imp 3866 89
all 3867
imp 3868 89
imp 3869 696
imp 3870 89
imp 3871 89
imp 361 3872
imp 3873 89
imp 3874 89
all 3875
imp 3876 89
imp 3877 89
all 3878
imp 3879 89
imp 3684 3880
all 3881
imp 3882 89
imp 2746 3883
imp 3884 89
imp 3885 89
imp 323 3886
imp 3887 89
imp 3888 89
all 3889
imp 3890 89
imp 3891 89
all 3892
imp 3893 89
imp 3894 786
imp 3895 89
imp 3896 89
imp 3861 3897
imp 3898 89
imp 3899 89
imp 3668 3900
imp 3901 89
imp 3902 89
all 3903
imp 3904 89
imp 3905 89
all 3906
imp 3907 89
imp 3908 89
all 3909
imp 3910 89
imp 3911 89
imp 216 3912
imp 3913 89
imp 2530 3828
imp 3915 89
imp 3916 89
all 3917
imp 3918 89
imp 3919 89
all 3920
imp 3921 89
imp 3922 696
imp 3923 89
imp 3924 89
imp 361 3925
imp 3926 89
imp 3927 89
all 3928
imp 3929 89
imp 3930 89
all 3931
imp 3932 89
imp 3684 3933
all 3934
imp 3935 89
imp 3680 3936
imp 3937 89
imp 3938 89
imp 323 3939
imp 3940 89
imp 3941 89
all 3942
imp 3943 89
imp 3944 89
all 3945
imp 3946 89
imp 378 3828
imp 3948 89
imp 3949 89
all 3950
imp 3951 89
imp 3952 89
all 3953
imp 3954 89
imp 3955 696
imp 3956 89
imp 3957 89
imp 361 3958
imp 3959 89
imp 3960 89
all 3961
imp 3962 89
imp 3963 89
all 3964
imp 3965 89
imp 3684 3966
all 3967
imp 3968 89
imp 2746 3969
imp 3970 89
imp 3971 89
imp 323 3972
imp 3973 89
imp 3974 89
all 3975
imp 3976 89
imp 3977 89
all 3978
imp 3979 89
imp 3980 786
imp 3981 89
imp 3982 89
imp 3947 3983
imp 3984 89
imp 3985 89
imp 3668 3986
imp 3987 89
imp 3988 89
all 3989
imp 3990 89
imp 3991 89
all 3992
imp 3993 89
imp 3994 89
all 3995
imp 3996 89
imp 3997 89
imp 216 3998
imp 3999 89
imp 3914 4000
imp 3633 4001
imp 3628 4002
imp 3625 4003
all 4004
= 169 390
imp 4006 89
all 4007
imp 4008 89
* 168 369
s 4010
= 7 4011
imp 4012 89
all 4013
imp 4014 89
* 1 4011
+ 4016 5
= 1456 4017
imp 4018 89
all 4019
imp 4020 89
imp 4021 89
imp 4015 4022
imp 4023 89
imp 4024 1324
imp 4009 4025
all 4026
all 4027
imp 4009 3216
all 4029
all 4030
= 113 369
imp 4032 89
all 4033
imp 4034 89
* 279 500
s 4036
= 169 4037
imp 4038 89
all 4039
imp 4040 89
* 1 4037
+ 4042 17
= 3329 4043
imp 4044 89
all 4045
imp 4046 89
imp 4047 89
imp 4041 4048
imp 4049 89
imp 4050 669
imp 4051 89
imp 4052 89
all 4053
imp 4054 89
imp 4055 89
all 4056
imp 4057 89
imp 4058 696
imp 4059 89
imp 4060 89
imp 361 4061
imp 4062 89
imp 4063 89
all 4064
imp 4065 89
imp 4066 89
all 4067
imp 4068 89
imp 345 4069
all 4070
imp 4071 89
imp 340 4072
imp 4073 89
imp 4074 89
imp 323 4075
imp 4076 89
imp 4077 89
all 4078
imp 4079 89
imp 4080 89
all 4081
imp 4082 89
imp 3282 669
imp 4084 89
imp 4085 89
all 4086
imp 4087 89
imp 4088 89
all 4089
imp 4090 89
imp 4091 696
imp 4092 89
imp 4093 89
imp 361 4094
imp 4095 89
imp 4096 89
all 4097
imp 4098 89
imp 4099 89
all 4100
imp 4101 89
imp 345 4102
all 4103
imp 4104 89
imp 733 4105
imp 4106 89
imp 4107 89
imp 323 4108
imp 4109 89
imp 4110 89
all 4111
imp 4112 89
imp 4113 89
all 4114
imp 4115 89
imp 4116 786
imp 4117 89
imp 4118 89
imp 4083 4119
imp 4120 89
imp 4121 89
imp 310 4122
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
imp 216 4134
imp 4135 89
imp 340 1418
imp 4137 89
imp 4138 89
imp 323 4139
imp 4140 89
imp 4141 89
all 4142
imp 4143 89
imp 4144 89
all 4145
imp 4146 89
imp 733 1487
imp 4148 89
imp 4149 89
imp 323 4150
imp 4151 89
imp 4152 89
all 4153
imp 4154 89
imp 4155 89
all 4156
imp 4157 89
imp 4158 786
imp 4159 89
imp 4160 89
imp 4147 4161
imp 4162 89
imp 4163 89
imp 310 4164
imp 4165 89
imp 4166 89
all 4167
imp 4168 89
imp 4169 89
all 4170
imp 4171 89
imp 4172 89
all 4173
imp 4174 89
imp 4175 89
imp 216 4176
imp 4177 89
imp 4136 4178
imp 4035 4179
imp 4031 4180
imp 4028 4181
all 4182
all 4183
* 168 1456
s 4185
= 7 4186
imp 4187 89
all 4188
imp 4189 89
* 1 4186
+ 4191 5
= 390 4192
imp 4193 89
all 4194
imp 4195 89
imp 4196 89
imp 4190 4197
imp 4198 89
imp 4199 3177
imp 1243 4200
all 4201
all 4202
imp 1243 3622
all 4204
all 4205
* 279 3329
s 4207
= 169 4208
imp 4209 89
all 4210
imp 4211 89
* 1 4208
+ 4213 17
= 2254 4214
imp 4215 89
all 4216
imp 4217 89
imp 4218 89
imp 4212 4219
imp 4220 89
imp 4221 669
imp 4222 89
imp 4223 89
all 4224
imp 4225 89
imp 4226 89
all 4227
imp 4228 89
imp 4229 696
imp 4230 89
imp 4231 89
imp 361 4232
imp 4233 89
imp 4234 89
all 4235
imp 4236 89
imp 4237 89
all 4238
imp 4239 89
imp 345 4240
all 4241
imp 4242 89
imp 340 4243
imp 4244 89
imp 4245 89
imp 323 4246
imp 4247 89
imp 4248 89
all 4249
imp 4250 89
imp 4251 89
all 4252
imp 4253 89
imp 3699 669
imp 4255 89
imp 4256 89
all 4257
imp 4258 89
imp 4259 89
all 4260
imp 4261 89
imp 4262 696
imp 4263 89
imp 4264 89
imp 361 4265
imp 4266 89
imp 4267 89
all 4268
imp 4269 89
imp 4270 89
all 4271
imp 4272 89
imp 345 4273
all 4274
imp 4275 89
imp 733 4276
imp 4277 89
imp 4278 89
imp 323 4279
imp 4280 89
imp 4281 89
all 4282
imp 4283 89
imp 4284 89
all 4285
imp 4286 89
imp 4287 786
imp 4288 89
imp 4289 89
imp 4254 4290
imp 4291 89
imp 4292 89
imp 310 4293
imp 4294 89
imp 4295 89
all 4296
imp 4297 89
imp 4298 89
all 4299
imp 4300 89
imp 4301 89
all 4302
imp 4303 89
imp 4304 89
imp 216 4305
imp 4306 89
imp 340 3123
imp 4308 89
imp 4309 89
imp 323 4310
imp 4311 89
imp 4312 89
all 4313
imp 4314 89
imp 4315 89
all 4316
imp 4317 89
imp 733 2552
imp 4319 89
imp 4320 89
imp 323 4321
imp 4322 89
imp 4323 89
all 4324
imp 4325 89
imp 4326 89
all 4327
imp 4328 89
imp 4329 786
imp 4330 89
imp 4331 89
imp 4318 4332
imp 4333 89
imp 4334 89
imp 310 4335
imp 4336 89
imp 4337 89
all 4338
imp 4339 89
imp 4340 89
all 4341
imp 4342 89
imp 4343 89
all 4344
imp 4345 89
imp 4346 89
imp 216 4347
imp 4348 89
imp 4307 4349
imp 1332 4350
imp 4206 4351
imp 4203 4352
all 4353
all 4354
all 4355
* 168 390
s 4357
= 7 4358
imp 4359 89
all 4360
imp 4361 89
* 1 4358
+ 4363 5
= 497 4364
imp 4365 89
all 4366
imp 4367 89
imp 4368 89
imp 4362 4369
imp 4370 89
imp 4371 1290
imp 1243 4372
all 4373
all 4374
= 495 1251
imp 4376 89
all 4377
imp 4378 89
imp 4379 89
imp 1249 4380
imp 4381 89
imp 4024 4382
imp 1243 4383
all 4384
all 4385
* 279 2254
s 4387
= 169 4388
imp 4389 89
all 4390
imp 4391 89
v n28
* 1 4388
+ 4394 17
= 4393 4395
imp 4396 89
all 4397
imp 4398 89
imp 4399 89
imp 4392 4400
imp 4401 89
imp 4402 669
imp 4403 89
imp 4404 89
all 4405
imp 4406 89
imp 4407 89
all 4408
imp 4409 89
imp 4410 696
imp 4411 89
imp 4412 89
imp 361 4413
imp 4414 89
imp 4415 89
all 4416
imp 4417 89
imp 4418 89
all 4419
imp 4420 89
imp 345 4421
all 4422
imp 4423 89
imp 340 4424
imp 4425 89
imp 4426 89
imp 323 4427
imp 4428 89
imp 4429 89
all 4430
imp 4431 89
imp 4432 89
all 4433
imp 4434 89
imp 733 4072
imp 4436 89
imp 4437 89
imp 323 4438
imp 4439 89
imp 4440 89
all 4441
imp 4442 89
imp 4443 89
all 4444
imp 4445 89
imp 4446 786
imp 4447 89
imp 4448 89
imp 4435 4449
imp 4450 89
imp 4451 89
imp 310 4452
imp 4453 89
imp 4454 89
all 4455
imp 4456 89
imp 4457 89
all 4458
imp 4459 89
imp 4460 89
all 4461
imp 4462 89
imp 4463 89
imp 216 4464
imp 4465 89
= 497 1506
imp 4467 89
all 4468
imp 4469 89
imp 4470 89
imp 1504 4471
imp 4472 89
imp 4473 669
imp 4474 89
imp 4475 89
all 4476
imp 4477 89
imp 4478 89
all 4479
imp 4480 89
imp 4481 696
imp 4482 89
imp 4483 89
imp 361 4484
imp 4485 89
imp 4486 89
all 4487
imp 4488 89
imp 4489 89
all 4490
imp 4491 89
imp 345 4492
all 4493
imp 4494 89
imp 733 4495
imp 4496 89
imp 4497 89
imp 323 4498
imp 4499 89
imp 4500 89
all 4501
imp 4502 89
imp 4503 89
all 4504
imp 4505 89
imp 4506 786
imp 4507 89
imp 4508 89
imp 1381 4509
imp 4510 89
imp 4511 89
imp 310 4512
imp 4513 89
imp 4514 89
all 4515
imp 4516 89
imp 4517 89
all 4518
imp 4519 89
imp 4520 89
all 4521
imp 4522 89
imp 4523 89
imp 216 4524
imp 4525 89
imp 4466 4526
imp 1332 4527
imp 4386 4528
imp 4375 4529
all 4530
all 4531
all 4532
all 4533
* 168 497
s 4535
= 7 4536
imp 4537 89
all 4538
imp 4539 89
* 1 4536
+ 4541 5
= 379 4542
imp 4543 89
all 4544
imp 4545 89
imp 4546 89
imp 4540 4547
imp 4548 89
imp 4549 3196
imp 1243 4550
all 4551
all 4552
imp 4199 1258
imp 1243 4554
all 4555
all 4556
* 279 4393
s 4558
= 169 4559
imp 4560 89
all 4561
imp 4562 89
* 1 4559
+ 4564 17
= 2245 4565
imp 4566 89
all 4567
imp 4568 89
imp 4569 89
imp 4563 4570
imp 4571 89
imp 4572 669
imp 4573 89
imp 4574 89
all 4575
imp 4576 89
imp 4577 89
all 4578
imp 4579 89
imp 4580 696
imp 4581 89
imp 4582 89
imp 361 4583
imp 4584 89
imp 4585 89
all 4586
imp 4587 89
imp 4588 89
all 4589
imp 4590 89
imp 345 4591
all 4592
imp 4593 89
imp 340 4594
imp 4595 89
imp 4596 89
imp 323 4597
imp 4598 89
imp 4599 89
all 4600
imp 4601 89
imp 4602 89
all 4603
imp 4604 89
imp 733 4243
imp 4606 89
imp 4607 89
imp 323 4608
imp 4609 89
imp 4610 89
all 4611
imp 4612 89
imp 4613 89
all 4614
imp 4615 89
imp 4616 786
imp 4617 89
imp 4618 89
imp 4605 4619
imp 4620 89
imp 4621 89
imp 310 4622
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
imp 4633 89
imp 216 4634
imp 4635 89
imp 3086 1549
imp 4637 89
imp 4638 89
imp 310 4639
imp 4640 89
imp 4641 89
all 4642
imp 4643 89
imp 4644 89
all 4645
imp 4646 89
imp 4647 89
all 4648
imp 4649 89
imp 4650 89
imp 216 4651
imp 4652 89
imp 4636 4653
imp 1332 4654
imp 4557 4655
imp 4553 4656
all 4657
all 4658
all 4659
all 4660
all 4661
* 168 379
s 4663
= 7 4664
imp 4665 89
all 4666
imp 4667 89
* 1 4664
+ 4669 5
= 1339 4670
imp 4671 89
all 4672
imp 4673 89
imp 4674 89
imp 4668 4675
imp 4676 89
= 362 1298
imp 4678 89
all 4679
imp 4680 89
imp 4681 89
imp 1296 4682
imp 4683 89
imp 4677 4684
imp 1243 4685
all 4686
all 4687
imp 4371 1258
imp 1243 4689
all 4690
all 4691
* 279 2245
s 4693
= 169 4694
imp 4695 89
all 4696
imp 4697 89
v n30
* 1 4694
+ 4700 17
= 4699 4701
imp 4702 89
all 4703
imp 4704 89
imp 4705 89
imp 4698 4706
imp 4707 89
imp 4708 669
imp 4709 89
imp 4710 89
all 4711
imp 4712 89
imp 4713 89
all 4714
imp 4715 89
imp 4716 696
imp 4717 89
imp 4718 89
imp 361 4719
imp 4720 89
imp 4721 89
all 4722
imp 4723 89
imp 4724 89
all 4725
imp 4726 89
imp 345 4727
all 4728
imp 4729 89
imp 340 4730
imp 4731 89
imp 4732 89
imp 323 4733
imp 4734 89
imp 4735 89
all 4736
imp 4737 89
imp 4738 89
all 4739
imp 4740 89
imp 733 4424
imp 4742 89
imp 4743 89
imp 323 4744
imp 4745 89
imp 4746 89
all 4747
imp 4748 89
imp 4749 89
all 4750
imp 4751 89
imp 4752 786
imp 4753 89
imp 4754 89
imp 4741 4755
imp 4756 89
imp 4757 89
imp 310 4758
imp 4759 89
imp 4760 89
all 4761
imp 4762 89
imp 4763 89
all 4764
imp 4765 89
imp 4766 89
all 4767
imp 4768 89
imp 4769 89
imp 216 4770
imp 4771 89
= 2242 1458
imp 4773 89
all 4774
imp 4775 89
imp 4776 89
imp 1455 4777
imp 4778 89
imp 4779 669
imp 4780 89
imp 4781 89
all 4782
imp 4783 89
imp 4784 89
all 4785
imp 4786 89
imp 4787 696
imp 4788 89
imp 4789 89
imp 361 4790
imp 4791 89
imp 4792 89
all 4793
imp 4794 89
imp 4795 89
all 4796
imp 4797 89
imp 345 4798
all 4799
imp 4800 89
imp 340 4801
imp 4802 89
imp 4803 89
imp 323 4804
imp 4805 89
imp 4806 89
all 4807
imp 4808 89
imp 4809 89
all 4810
imp 4811 89
imp 4812 1549
imp 4813 89
imp 4814 89
imp 310 4815
imp 4816 89
imp 4817 89
all 4818
imp 4819 89
imp 4820 89
all 4821
imp 4822 89
imp 4823 89
all 4824
imp 4825 89
imp 4826 89
imp 216 4827
imp 4828 89
imp 4772 4829
imp 1332 4830
imp 4692 4831
imp 4688 4832
all 4833
all 4834
all 4835
all 4836
all 4837
all 4838
* 168 1339
s 4840
= 7 4841
imp 4842 89
all 4843
imp 4844 89
* 1 4841
+ 4846 5
= 509 4847
imp 4848 89
all 4849
imp 4850 89
imp 4851 89
imp 4845 4852
imp 4853 89
imp 4854 1305
imp 1243 4855
all 4856
all 4857
imp 4549 1258
imp 1243 4859
all 4860
all 4861
* 279 4699
s 4863
= 169 4864
imp 4865 89
all 4866
imp 4867 89
v n31
* 1 4864
+ 4870 17
= 4869 4871
imp 4872 89
all 4873
imp 4874 89
imp 4875 89
imp 4868 4876
imp 4877 89
imp 4878 669
imp 4879 89
imp 4880 89
all 4881
imp 4882 89
imp 4883 89
all 4884
imp 4885 89
imp 4886 696
imp 4887 89
imp 4888 89
imp 361 4889
imp 4890 89
imp 4891 89
all 4892
imp 4893 89
imp 4894 89
all 4895
imp 4896 89
imp 345 4897
all 4898
imp 4899 89
imp 340 4900
imp 4901 89
imp 4902 89
imp 323 4903
imp 4904 89
imp 4905 89
all 4906
imp 4907 89
imp 4908 89
all 4909
imp 4910 89
imp 733 4594
imp 4912 89
imp 4913 89
imp 323 4914
imp 4915 89
imp 4916 89
all 4917
imp 4918 89
imp 4919 89
all 4920
imp 4921 89
imp 4922 786
imp 4923 89
imp 4924 89
imp 4911 4925
imp 4926 89
imp 4927 89
imp 310 4928
imp 4929 89
imp 4930 89
all 4931
imp 4932 89
imp 4933 89
all 4934
imp 4935 89
imp 4936 89
all 4937
imp 4938 89
imp 4939 89
imp 216 4940
imp 4941 89
imp 4942 1566
imp 1332 4943
imp 4862 4944
imp 4858 4945
all 4946
all 4947
all 4948
all 4949
all 4950
all 4951
all 4952
* 168 509
s 4954
= 7 4955
imp 4956 89
all 4957
imp 4958 89
* 1 4955
+ 4960 5
= 2242 4961
imp 4962 89
all 4963
imp 4964 89
imp 4965 89
imp 4959 4966
imp 4967 89
imp 4968 1305
imp 1243 4969
all 4970
all 4971
= 1339 1317
imp 4973 89
all 4974
imp 4975 89
imp 4976 89
imp 1315 4977
imp 4978 89
imp 4979 1258
imp 1243 4980
all 4981
all 4982
* 279 4869
s 4984
= 169 4985
imp 4986 89
all 4987
imp 4988 89
v n32
* 1 4985
+ 4991 17
= 4990 4992
imp 4993 89
all 4994
imp 4995 89
imp 4996 89
imp 4989 4997
imp 4998 89
imp 4999 669
imp 5000 89
imp 5001 89
all 5002
imp 5003 89
imp 5004 89
all 5005
imp 5006 89
imp 5007 696
imp 5008 89
imp 5009 89
imp 361 5010
imp 5011 89
imp 5012 89
all 5013
imp 5014 89
imp 5015 89
all 5016
imp 5017 89
imp 345 5018
all 5019
imp 5020 89
imp 340 5021
imp 5022 89
imp 5023 89
imp 323 5024
imp 5025 89
imp 5026 89
all 5027
imp 5028 89
imp 5029 89
all 5030
imp 5031 89
= 4699 1389
imp 5033 89
all 5034
imp 5035 89
imp 5036 89
imp 1387 5037
imp 5038 89
imp 5039 669
imp 5040 89
imp 5041 89
all 5042
imp 5043 89
imp 5044 89
all 5045
imp 5046 89
imp 5047 696
imp 5048 89
imp 5049 89
imp 361 5050
imp 5051 89
imp 5052 89
all 5053
imp 5054 89
imp 5055 89
all 5056
imp 5057 89
imp 345 5058
all 5059
imp 5060 89
imp 733 5061
imp 5062 89
imp 5063 89
imp 323 5064
imp 5065 89
imp 5066 89
all 5067
imp 5068 89
imp 5069 89
all 5070
imp 5071 89
imp 5072 786
imp 5073 89
imp 5074 89
imp 5032 5075
imp 5076 89
imp 5077 89
imp 310 5078
imp 5079 89
imp 5080 89
all 5081
imp 5082 89
imp 5083 89
all 5084
imp 5085 89
imp 5086 89
all 5087
imp 5088 89
imp 5089 89
imp 216 5090
imp 5091 89
imp 5092 1566
imp 1332 5093
imp 4983 5094
imp 4972 5095
all 5096
all 5097
all 5098
all 5099
all 5100
all 5101
all 5102
all 5103
* 168 2242
s 5105
= 7 5106
imp 5107 89
all 5108
imp 5109 89
* 1 5106
+ 5111 5
= 500 5112
imp 5113 89
all 5114
imp 5115 89
imp 5116 89
imp 5110 5117
imp 5118 89
imp 5119 1305
imp 1243 5120
all 5121
all 5122
* 279 4990
s 5124
= 169 5125
imp 5126 89
all 5127
imp 5128 89
v n33
* 1 5125
+ 5131 17
= 5130 5132
imp 5133 89
all 5134
imp 5135 89
imp 5136 89
imp 5129 5137
imp 5138 89
imp 5139 669
imp 5140 89
imp 5141 89
all 5142
imp 5143 89
imp 5144 89
all 5145
imp 5146 89
imp 5147 696
imp 5148 89
imp 5149 89
imp 361 5150
imp 5151 89
imp 5152 89
all 5153
imp 5154 89
imp 5155 89
all 5156
imp 5157 89
imp 345 5158
all 5159
imp 5160 89
imp 340 5161
imp 5162 89
imp 5163 89
imp 323 5164
imp 5165 89
imp 5166 89
all 5167
imp 5168 89
imp 5169 89
all 5170
imp 5171 89
imp 5172 1432
imp 5173 89
imp 5174 89
imp 310 5175
imp 5176 89
imp 5177 89
all 5178
imp 5179 89
imp 5180 89
all 5181
imp 5182 89
imp 5183 89
all 5184
imp 5185 89
imp 5186 89
imp 216 5187
imp 5188 89
imp 5189 1566
imp 1332 5190
imp 1328 5191
imp 5123 5192
all 5193
all 5194
all 5195
all 5196
all 5197
all 5198
all 5199
all 5200
all 5201
= 3329 1283
imp 5203 89
all 5204
imp 5205 89
imp 5206 89
imp 1281 5207
imp 5208 89
imp 5209 1305
imp 1243 5210
all 5211
all 5212
v n34
= 5214 1341
imp 5215 89
all 5216
imp 5217 89
imp 5218 89
imp 1338 5219
imp 5220 89
imp 5221 669
imp 5222 89
imp 5223 89
all 5224
imp 5225 89
imp 5226 89
all 5227
imp 5228 89
imp 5229 696
imp 5230 89
imp 5231 89
imp 361 5232
imp 5233 89
imp 5234 89
all 5235
imp 5236 89
imp 5237 89
all 5238
imp 5239 89
imp 345 5240
all 5241
imp 5242 89
imp 340 5243
imp 5244 89
imp 5245 89
imp 323 5246
imp 5247 89
imp 5248 89
all 5249
imp 5250 89
imp 5251 89
all 5252
imp 5253 89
imp 5254 1432
imp 5255 89
imp 5256 89
imp 310 5257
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
imp 216 5269
imp 5270 89
imp 5271 1566
imp 1332 5272
imp 1328 5273
imp 5213 5274
all 5275
all 5276
all 5277
all 5278
all 5279
all 5280
all 5281
all 5282
all 5283
all 5284
mp 1582 1783 1783
spec 1581 495 5286
spec 5285 428 5287
spec 5202 234 5288
spec 5104 341 5289
spec 4953 387 5290
spec 4839 278 5291
spec 4662 127 5292
spec 4534 112 5293
spec 4356 419 5294
spec 4184 17 5295
spec 4005 5 5296
spec 3602 1 5297
mp 3200 5298 1783
mp 3181 5299 1783
= 113 346
imp 5301 89
all 5302
imp 5303 89
= 128 324
imp 5305 89
all 5306
imp 5307 89
imp 2021 1196
imp 5308 5309
= 3629 17
imp 5311 89
all 5312
imp 5313 89
= 3629 5
imp 5315 89
all 5316
imp 5317 89
imp 108 5318
imp 5314 5319
all 5320
spec 125 17 1783
spec 5321 168 5322
spec 5310 419 5323
spec 102 17 1783
mp 5304 5324 5325
mp 3038 5326 1783
mp 3158 5300 5327
* 346 234
s 5329
= 7 5330
imp 5331 89
all 5332
imp 5333 89
* 1 5330
+ 5335 5
= 428 5336
imp 5337 89
all 5338
imp 5339 89
imp 5340 89
imp 5334 5341
imp 5342 89
* 346 495
s 5344
= 169 5345
imp 5346 89
all 5347
imp 5348 89
* 1 5345
+ 5350 17
= 419 5351
imp 5352 89
all 5353
imp 5354 89
imp 5355 89
imp 5349 5356
imp 5357 89
= 325 546
imp 5359 89
all 5360
imp 5361 89
* 324 419
s 5363
= 582 5364
imp 5365 89
all 5366
imp 5367 89
* 1 5364
+ 5369 112
= 734 5370
imp 5371 89
all 5372
imp 5373 89
imp 5374 89
imp 5368 5375
imp 5376 89
* 324 428
s 5378
= 7 5379
imp 5380 89
all 5381
imp 5382 89
* 1 5379
+ 5384 5
= 495 5385
imp 5386 89
all 5387
imp 5388 89
imp 5389 89
imp 5383 5390
imp 5391 89
imp 5392 3512
imp 5377 5393
imp 5362 5394
= 280 362
imp 5396 89
all 5397
imp 5398 89
* 279 495
s 5400
= 7 5401
imp 5402 89
all 5403
imp 5404 89
* 1 5401
+ 5406 5
= 419 5407
imp 5408 89
all 5409
imp 5410 89
imp 5411 89
imp 5405 5412
imp 5413 89
imp 5414 3914
imp 749 5415
imp 5399 5416
all 5417
= 582 369
imp 5419 89
all 5420
imp 5421 89
* 346 546
s 5423
= 169 5424
imp 5425 89
all 5426
imp 5427 89
* 1 5424
+ 5429 17
= 362 5430
imp 5431 89
all 5432
imp 5433 89
imp 5434 89
imp 5428 5435
imp 5436 89
* 346 419
s 5438
= 7 5439
imp 5440 89
all 5441
imp 5442 89
* 1 5439
+ 5444 5
= 734 5445
imp 5446 89
all 5447
imp 5448 89
imp 5449 89
imp 5443 5450
imp 5451 89
imp 5452 4136
imp 5437 5453
imp 5422 5454
all 5455
all 5456
spec 5457 17 1783
spec 5418 5 5458
spec 5395 1 5459
mp 3038 5460 1783
* 324 1083
s 5462
= 7 5463
imp 5464 89
all 5465
imp 5466 89
* 1 5463
+ 5468 5
= 281 5469
imp 5470 89
all 5471
imp 5472 89
imp 5473 89
imp 5467 5474
imp 5475 89
= 7 5364
imp 5477 89
all 5478
imp 5479 89
+ 5369 5
= 734 5481
imp 5482 89
all 5483
imp 5484 89
imp 5485 89
imp 5480 5486
imp 5487 89
imp 5476 5488
imp 5362 5489
imp 3219 5490
imp 1598 3196
imp 3162 5492
imp 3625 5493
all 5494
imp 1076 4025
all 5496
all 5497
imp 1305 3215
imp 1606 5499
imp 5498 5500
all 5501
all 5502
= 419 1085
imp 5504 89
all 5505
imp 5506 89
imp 5507 89
imp 1082 5508
imp 5509 89
imp 4199 5510
imp 1076 5511
all 5512
all 5513
= 428 1204
imp 5515 89
all 5516
imp 5517 89
imp 5518 89
imp 1202 5519
imp 5520 89
imp 5521 3621
imp 1606 5522
imp 5514 5523
all 5524
all 5525
all 5526
imp 4371 1092
imp 1076 5528
all 5529
all 5530
imp 1613 4024
imp 1606 5532
imp 5531 5533
all 5534
all 5535
all 5536
all 5537
= 379 1591
imp 5539 89
all 5540
imp 5541 89
imp 5542 89
imp 1589 5543
imp 5544 89
imp 5545 1092
imp 1076 5546
all 5547
all 5548
= 390 1085
imp 5550 89
all 5551
imp 5552 89
imp 5553 89
imp 1082 5554
imp 5555 89
imp 1613 5556
imp 1606 5557
imp 5549 5558
all 5559
all 5560
all 5561
all 5562
all 5563
spec 1622 495 1783
spec 5564 428 5565
spec 5538 387 5566
spec 5527 278 5567
spec 5503 419 5568
spec 5495 17 5569
spec 5491 5 5570
mp 3200 5571 1783
mp 3038 5572 1783
mp 1642 5573 1783
mp 5358 5461 5574
* 324 278
s 5576
= 7 5577
imp 5578 89
all 5579
imp 5580 89
* 1 5577
+ 5582 5
= 387 5583
imp 5584 89
all 5585
imp 5586 89
imp 5587 89
imp 5581 5588
imp 5589 89
imp 5590 5392
imp 5362 5591
imp 3223 5592
imp 1092 3177
imp 3162 5594
imp 3628 5595
all 5596
imp 1076 3216
all 5598
all 5599
imp 1258 1290
imp 1606 5601
imp 5600 5602
all 5603
all 5604
= 428 1085
imp 5606 89
all 5607
imp 5608 89
imp 5609 89
imp 1082 5610
imp 5611 89
imp 3621 5612
imp 1076 5613
all 5614
all 5615
= 341 1204
imp 5617 89
all 5618
imp 5619 89
imp 5620 89
imp 1202 5621
imp 5622 89
imp 5623 3196
imp 1606 5624
imp 5616 5625
all 5626
all 5627
all 5628
imp 4024 1092
imp 1076 5630
all 5631
all 5632
imp 1613 3215
imp 1606 5634
imp 5633 5635
all 5636
all 5637
all 5638
all 5639
= 390 1591
imp 5641 89
all 5642
imp 5643 89
imp 5644 89
imp 1589 5645
imp 5646 89
imp 5647 1092
imp 1076 5648
all 5649
all 5650
= 369 1085
imp 5652 89
all 5653
imp 5654 89
imp 5655 89
imp 1082 5656
imp 5657 89
imp 1613 5658
imp 1606 5659
imp 5651 5660
all 5661
all 5662
all 5663
all 5664
all 5665
spec 1622 234 1783
spec 5666 341 5667
spec 5640 127 5668
spec 5629 112 5669
spec 5605 419 5670
spec 5597 17 5671
spec 5593 1 5672
mp 3181 5673 1783
mp 3038 5674 1783
mp 1185 5675 1783
mp 5343 5575 5676
mp 3154 5328 5677
intro 5678
= 112 1
imp 5680 89
imp 5681 2021
imp 1196 5682
spec 210 17 1783
spec 5683 419 5684
= 325 6
imp 5686 89
all 5687
imp 5688 89
imp 5689 1196
spec 854 17 1783
spec 5690 419 5691
mp 2684 5692 1783
mp 3158 5685 5693
mp 3034 5694 1783
mp 3038 5679 5695
mp 806 1783 5696
intro 5697
= 281 5
= 1083 1
= 69 0
= 169 282
imp 5702 89
all 5703
imp 5704 89
imp 5705 274
all 5706
all 5707
s 388
* 5709 5
s 5710
= 280 5711
imp 5712 89
all 5713
imp 5714 89
* 1 5711
+ 5716 278
= 17 5717
imp 5718 89
all 5719
imp 5720 89
imp 5721 89
imp 5715 5722
imp 5723 89
imp 5724 89
imp 5708 5725
imp 5726 89
imp 5727 89
imp 233 5728
imp 5729 89
imp 5730 89
all 5731
imp 5732 89
imp 5733 89
all 5734
imp 5735 89
= 325 584
imp 5737 89
all 5738
imp 5739 89
+ 589 127
= 17 5741
imp 5742 89
all 5743
imp 5744 89
imp 5745 89
imp 5740 5746
imp 5747 89
= 7 1083
imp 5749 89
all 5750
imp 5751 89
imp 4009 274
all 5753
all 5754
* 482 5
s 5756
= 389 5757
imp 5758 89
all 5759
imp 5760 89
* 1 5757
+ 5762 387
= 17 5763
imp 5764 89
all 5765
imp 5766 89
imp 5767 89
imp 5761 5768
imp 5769 89
imp 5770 89
imp 5755 5771
imp 5772 89
imp 5773 89
imp 233 5774
imp 5775 89
imp 5776 89
all 5777
imp 5778 89
imp 5779 89
all 5780
imp 5781 89
s 547
+ 5783 1
= 5784 341
imp 5785 89
all 5786
imp 5787 89
imp 5788 191
= 490 547
imp 5790 89
all 5791
imp 5792 89
= 496 2928
= 169 510
imp 5795 89
all 5796
imp 5797 89
imp 5798 274
all 5799
all 5800
* 2231 5
s 5802
= 280 5803
imp 5804 89
all 5805
imp 5806 89
* 1 5803
+ 5808 278
= 17 5809
imp 5810 89
all 5811
imp 5812 89
imp 5813 89
imp 5807 5814
imp 5815 89
imp 5816 89
imp 5801 5817
imp 5818 89
imp 5819 89
imp 233 5820
imp 5821 89
imp 5822 89
all 5823
imp 5824 89
imp 5825 89
all 5826
imp 5827 89
imp 5828 618
imp 5829 89
imp 5830 89
imp 5794 5831
imp 5832 89
imp 5833 89
all 5834
imp 5835 89
imp 5836 89
all 5837
imp 5838 89
imp 5839 89
all 5840
imp 5841 89
imp 5842 89
all 5843
imp 5844 89
imp 5793 5845
imp 5846 89
imp 5789 5847
imp 5848 89
imp 5849 641
imp 5850 89
imp 5851 89
imp 481 5852
imp 5853 89
imp 5854 89
imp 457 5855
imp 5856 89
imp 5857 89
imp 5782 5858
imp 5859 89
imp 5860 89
all 5861
imp 5862 89
imp 5863 89
all 5864
imp 5865 89
imp 5866 89
all 5867
imp 5868 89
imp 5869 89
all 5870
imp 5871 89
imp 5872 666
imp 5873 89
imp 5874 89
imp 1465 5875
imp 5876 89
imp 5877 89
all 5878
imp 5879 89
imp 5880 89
all 5881
imp 5882 89
imp 5883 696
imp 5884 89
imp 5885 89
imp 361 5886
imp 5887 89
imp 5888 89
all 5889
imp 5890 89
imp 5891 89
all 5892
imp 5893 89
imp 5752 5894
all 5895
imp 5896 89
imp 5748 5897
imp 5898 89
imp 5899 89
imp 323 5900
imp 5901 89
imp 5902 89
all 5903
imp 5904 89
imp 5905 89
all 5906
imp 5907 89
imp 1513 5875
imp 5909 89
imp 5910 89
all 5911
imp 5912 89
imp 5913 89
all 5914
imp 5915 89
imp 5916 696
imp 5917 89
imp 5918 89
imp 361 5919
imp 5920 89
imp 5921 89
all 5922
imp 5923 89
imp 5924 89
all 5925
imp 5926 89
imp 5752 5927
all 5928
imp 5929 89
imp 597 5930
imp 5931 89
imp 5932 89
imp 323 5933
imp 5934 89
imp 5935 89
all 5936
imp 5937 89
imp 5938 89
all 5939
imp 5940 89
+ 127 25
= 1044 5942
imp 5943 89
imp 5941 5944
imp 5945 89
imp 5946 89
imp 5908 5947
imp 5948 89
imp 5949 89
imp 5736 5950
imp 5951 89
imp 5952 89
all 5953
imp 5954 89
imp 5955 89
all 5956
imp 5957 89
imp 5958 89
all 5959
imp 5960 89
imp 5961 89
imp 5701 5962
imp 5963 89
= 1 112
refl 17
law 5966
subst 5965 17 419 1783 5967
= 169 3745
imp 5969 89
all 5970
imp 5971 89
imp 5972 274
all 5973
all 5974
s 498
* 5976 5
s 5977
= 280 5978
imp 5979 89
all 5980
imp 5981 89
* 1 5978
+ 5983 278
= 17 5984
imp 5985 89
all 5986
imp 5987 89
imp 5988 89
imp 5982 5989
imp 5990 89
imp 5991 89
imp 5975 5992
imp 5993 89
imp 5994 89
imp 233 5995
imp 5996 89
imp 5997 89
all 5998
imp 5999 89
imp 6000 89
all 6001
imp 6002 89
= 325 3291
imp 6004 89
all 6005
imp 6006 89
+ 3296 127
= 17 6008
imp 6009 89
all 6010
imp 6011 89
imp 6012 89
imp 6007 6013
imp 6014 89
= 7 379
imp 6016 89
all 6017
imp 6018 89
= 169 5130
imp 6020 89
all 6021
imp 6022 89
imp 6023 274
all 6024
all 6025
s 4869
* 6027 5
s 6028
= 389 6029
imp 6030 89
all 6031
imp 6032 89
* 1 6029
+ 6034 387
= 17 6035
imp 6036 89
all 6037
imp 6038 89
imp 6039 89
imp 6033 6040
imp 6041 89
imp 6042 89
imp 6026 6043
imp 6044 89
imp 6045 89
imp 233 6046
imp 6047 89
imp 6048 89
all 6049
imp 6050 89
imp 6051 89
all 6052
imp 6053 89
s 2246
+ 6055 1
= 6056 341
imp 6057 89
all 6058
imp 6059 89
imp 6060 191
= 490 2246
imp 6062 89
all 6063
imp 6064 89
s 4990
= 496 6066
v n37
s 6068
= 169 6069
imp 6070 89
all 6071
imp 6072 89
imp 6073 274
all 6074
all 6075
v n35
s 6077
s 6078
* 6079 5
s 6080
= 280 6081
imp 6082 89
all 6083
imp 6084 89
* 1 6081
+ 6086 278
= 17 6087
imp 6088 89
all 6089
imp 6090 89
imp 6091 89
imp 6085 6092
imp 6093 89
imp 6094 89
imp 6076 6095
imp 6096 89
imp 6097 89
imp 233 6098
imp 6099 89
imp 6100 89
all 6101
imp 6102 89
imp 6103 89
all 6104
imp 6105 89
imp 6106 618
imp 6107 89
imp 6108 89
imp 6067 6109
imp 6110 89
imp 6111 89
all 6112
imp 6113 89
imp 6114 89
all 6115
imp 6116 89
imp 6117 89
all 6118
imp 6119 89
imp 6120 89
all 6121
imp 6122 89
imp 6065 6123
imp 6124 89
imp 6061 6125
imp 6126 89
imp 6127 641
imp 6128 89
imp 6129 89
imp 481 6130
imp 6131 89
imp 6132 89
imp 457 6133
imp 6134 89
imp 6135 89
imp 6054 6136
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
imp 6147 89
all 6148
imp 6149 89
imp 6150 666
imp 6151 89
imp 6152 89
imp 1465 6153
imp 6154 89
imp 6155 89
all 6156
imp 6157 89
imp 6158 89
all 6159
imp 6160 89
imp 6161 696
imp 6162 89
imp 6163 89
imp 361 6164
imp 6165 89
imp 6166 89
all 6167
imp 6168 89
imp 6169 89
all 6170
imp 6171 89
imp 6019 6172
all 6173
imp 6174 89
imp 6015 6175
imp 6176 89
imp 6177 89
imp 323 6178
imp 6179 89
imp 6180 89
all 6181
imp 6182 89
imp 6183 89
all 6184
imp 6185 89
= 582 3291
imp 6187 89
all 6188
imp 6189 89
+ 3296 112
= 17 6191
imp 6192 89
all 6193
imp 6194 89
imp 6195 89
imp 6190 6196
imp 6197 89
imp 1513 6153
imp 6199 89
imp 6200 89
all 6201
imp 6202 89
imp 6203 89
all 6204
imp 6205 89
imp 6206 696
imp 6207 89
imp 6208 89
imp 361 6209
imp 6210 89
imp 6211 89
all 6212
imp 6213 89
imp 6214 89
all 6215
imp 6216 89
imp 6019 6217
all 6218
imp 6219 89
imp 6198 6220
imp 6221 89
imp 6222 89
imp 323 6223
imp 6224 89
imp 6225 89
all 6226
imp 6227 89
imp 6228 89
all 6229
imp 6230 89
imp 6231 3492
imp 6232 89
imp 6233 89
imp 6186 6234
imp 6235 89
imp 6236 89
imp 6003 6237
imp 6238 89
imp 6239 89
all 6240
imp 6241 89
imp 6242 89
all 6243
imp 6244 89
imp 6245 89
all 6246
imp 6247 89
imp 6248 89
imp 3228 6249
imp 6250 89
* 1 281
= 6252 0
+ 428 25
= 135 6254
imp 6255 89
imp 6231 6256
imp 6257 89
imp 6258 89
imp 6186 6259
imp 6260 89
imp 6261 89
imp 6003 6262
imp 6263 89
imp 6264 89
all 6265
imp 6266 89
imp 6267 89
all 6268
imp 6269 89
imp 6270 89
all 6271
imp 6272 89
imp 6273 89
imp 6253 6274
imp 6275 89
* 281 1083
= 6277 0
= 169 2230
imp 6279 89
all 6280
imp 6281 89
imp 6282 274
all 6283
all 6284
* 3734 5
s 6286
= 280 6287
imp 6288 89
all 6289
imp 6290 89
* 1 6287
+ 6292 278
= 17 6293
imp 6294 89
all 6295
imp 6296 89
imp 6297 89
imp 6291 6298
imp 6299 89
imp 6300 89
imp 6285 6301
imp 6302 89
imp 6303 89
imp 233 6304
imp 6305 89
imp 6306 89
all 6307
imp 6308 89
imp 6309 89
all 6310
imp 6311 89
= 325 393
imp 6313 89
all 6314
imp 6315 89
+ 398 127
= 17 6317
imp 6318 89
all 6319
imp 6320 89
imp 6321 89
imp 6316 6322
imp 6323 89
= 7 497
imp 6325 89
all 6326
imp 6327 89
= 169 4990
imp 6329 89
all 6330
imp 6331 89
imp 6332 274
all 6333
all 6334
s 4699
* 6336 5
s 6337
= 389 6338
imp 6339 89
all 6340
imp 6341 89
* 1 6338
+ 6343 387
= 17 6344
imp 6345 89
all 6346
imp 6347 89
imp 6348 89
imp 6342 6349
imp 6350 89
imp 6351 89
imp 6335 6352
imp 6353 89
imp 6354 89
imp 233 6355
imp 6356 89
imp 6357 89
all 6358
imp 6359 89
imp 6360 89
all 6361
imp 6362 89
s 4393
s 6364
+ 6365 1
= 6366 341
imp 6367 89
all 6368
imp 6369 89
imp 6370 191
= 490 6364
imp 6372 89
all 6373
imp 6374 89
= 496 6027
v n36
s 6377
= 169 6378
imp 6379 89
all 6380
imp 6381 89
imp 6382 274
all 6383
all 6384
s 5214
s 6386
* 6387 5
s 6388
= 280 6389
imp 6390 89
all 6391
imp 6392 89
* 1 6389
+ 6394 278
= 17 6395
imp 6396 89
all 6397
imp 6398 89
imp 6399 89
imp 6393 6400
imp 6401 89
imp 6402 89
imp 6385 6403
imp 6404 89
imp 6405 89
imp 233 6406
imp 6407 89
imp 6408 89
all 6409
imp 6410 89
imp 6411 89
all 6412
imp 6413 89
imp 6414 618
imp 6415 89
imp 6416 89
imp 6376 6417
imp 6418 89
imp 6419 89
all 6420
imp 6421 89
imp 6422 89
all 6423
imp 6424 89
imp 6425 89
all 6426
imp 6427 89
imp 6428 89
all 6429
imp 6430 89
imp 6375 6431
imp 6432 89
imp 6371 6433
imp 6434 89
imp 6435 641
imp 6436 89
imp 6437 89
imp 481 6438
imp 6439 89
imp 6440 89
imp 457 6441
imp 6442 89
imp 6443 89
imp 6363 6444
imp 6445 89
imp 6446 89
all 6447
imp 6448 89
imp 6449 89
all 6450
imp 6451 89
imp 6452 89
all 6453
imp 6454 89
imp 6455 89
all 6456
imp 6457 89
imp 6458 666
imp 6459 89
imp 6460 89
imp 3053 6461
imp 6462 89
imp 6463 89
all 6464
imp 6465 89
imp 6466 89
all 6467
imp 6468 89
imp 6469 696
imp 6470 89
imp 6471 89
imp 361 6472
imp 6473 89
imp 6474 89
all 6475
imp 6476 89
imp 6477 89
all 6478
imp 6479 89
imp 6328 6480
all 6481
imp 6482 89
imp 6324 6483
imp 6484 89
imp 6485 89
imp 323 6486
imp 6487 89
imp 6488 89
all 6489
imp 6490 89
imp 6491 89
all 6492
imp 6493 89
= 582 393
imp 6495 89
all 6496
imp 6497 89
+ 398 112
= 17 6499
imp 6500 89
all 6501
imp 6502 89
imp 6503 89
imp 6498 6504
imp 6505 89
imp 3101 6461
imp 6507 89
imp 6508 89
all 6509
imp 6510 89
imp 6511 89
all 6512
imp 6513 89
imp 6514 696
imp 6515 89
imp 6516 89
imp 361 6517
imp 6518 89
imp 6519 89
all 6520
imp 6521 89
imp 6522 89
all 6523
imp 6524 89
imp 6328 6525
all 6526
imp 6527 89
imp 6506 6528
imp 6529 89
imp 6530 89
imp 323 6531
imp 6532 89
imp 6533 89
all 6534
imp 6535 89
imp 6536 89
all 6537
imp 6538 89
+ 428 5
+ 234 25
= 6540 6541
imp 6542 89
imp 6539 6543
imp 6544 89
imp 6545 89
imp 6494 6546
imp 6547 89
imp 6548 89
imp 6312 6549
imp 6550 89
imp 6551 89
all 6552
imp 6553 89
imp 6554 89
all 6555
imp 6556 89
imp 6557 89
all 6558
imp 6559 89
imp 6560 89
imp 6278 6561
imp 6562 89
+ 734 1
= 6564 734
imp 6565 89
all 6566
imp 6567 89
+ 546 1
= 6569 546
imp 6570 89
all 6571
imp 6572 89
* 341 1
= 6574 0
imp 3282 6153
imp 6576 89
imp 6577 89
all 6578
imp 6579 89
imp 6580 89
all 6581
imp 6582 89
imp 6583 696
imp 6584 89
imp 6585 89
imp 361 6586
imp 6587 89
imp 6588 89
all 6589
imp 6590 89
imp 6591 89
all 6592
imp 6593 89
imp 6019 6594
all 6595
imp 6596 89
imp 6015 6597
imp 6598 89
imp 6599 89
imp 323 6600
imp 6601 89
imp 6602 89
all 6603
imp 6604 89
imp 6605 89
all 6606
imp 6607 89
imp 1348 6153
imp 6609 89
imp 6610 89
all 6611
imp 6612 89
imp 6613 89
all 6614
imp 6615 89
imp 6616 696
imp 6617 89
imp 6618 89
imp 361 6619
imp 6620 89
imp 6621 89
all 6622
imp 6623 89
imp 6624 89
all 6625
imp 6626 89
imp 6019 6627
all 6628
imp 6629 89
imp 6198 6630
imp 6631 89
imp 6632 89
imp 323 6633
imp 6634 89
imp 6635 89
all 6636
imp 6637 89
imp 6638 89
all 6639
imp 6640 89
+ 495 5
= 6642 784
imp 6643 89
imp 6641 6644
imp 6645 89
imp 6646 89
imp 6608 6647
imp 6648 89
imp 6649 89
imp 6003 6650
imp 6651 89
imp 6652 89
all 6653
imp 6654 89
imp 6655 89
all 6656
imp 6657 89
imp 6658 89
all 6659
imp 6660 89
imp 6661 89
imp 6575 6662
imp 6663 89
imp 6231 6644
imp 6665 89
imp 6666 89
imp 6186 6667
imp 6668 89
imp 6669 89
imp 6003 6670
imp 6671 89
imp 6672 89
all 6673
imp 6674 89
imp 6675 89
all 6676
imp 6677 89
imp 6678 89
all 6679
imp 6680 89
imp 6681 89
imp 6575 6682
imp 6683 89
imp 6664 6684
imp 6573 6685
imp 3223 6686
imp 3219 6687
+ 362 1
= 6689 362
imp 6690 89
all 6691
imp 6692 89
= 325 3708
imp 6694 89
all 6695
imp 6696 89
+ 3713 127
= 17 6698
imp 6699 89
all 6700
imp 6701 89
imp 6702 89
imp 6697 6703
imp 6704 89
= 7 1339
imp 6706 89
all 6707
imp 6708 89
= 169 5214
imp 6710 89
all 6711
imp 6712 89
imp 6713 274
all 6714
all 6715
* 6066 5
s 6717
= 389 6718
imp 6719 89
all 6720
imp 6721 89
* 1 6718
+ 6723 387
= 17 6724
imp 6725 89
all 6726
imp 6727 89
imp 6728 89
imp 6722 6729
imp 6730 89
imp 6731 89
imp 6716 6732
imp 6733 89
imp 6734 89
imp 233 6735
imp 6736 89
imp 6737 89
all 6738
imp 6739 89
imp 6740 89
all 6741
imp 6742 89
s 6336
+ 6744 1
= 6745 341
imp 6746 89
all 6747
imp 6748 89
imp 6749 191
= 490 6336
imp 6751 89
all 6752
imp 6753 89
s 5130
= 496 6755
v n38
s 6757
= 169 6758
imp 6759 89
all 6760
imp 6761 89
imp 6762 274
all 6763
all 6764
s 6378
* 6766 5
s 6767
= 280 6768
imp 6769 89
all 6770
imp 6771 89
* 1 6768
+ 6773 278
= 17 6774
imp 6775 89
all 6776
imp 6777 89
imp 6778 89
imp 6772 6779
imp 6780 89
imp 6781 89
imp 6765 6782
imp 6783 89
imp 6784 89
imp 233 6785
imp 6786 89
imp 6787 89
all 6788
imp 6789 89
imp 6790 89
all 6791
imp 6792 89
imp 6793 618
imp 6794 89
imp 6795 89
imp 6756 6796
imp 6797 89
imp 6798 89
all 6799
imp 6800 89
imp 6801 89
all 6802
imp 6803 89
imp 6804 89
all 6805
imp 6806 89
imp 6807 89
all 6808
imp 6809 89
imp 6754 6810
imp 6811 89
imp 6750 6812
imp 6813 89
imp 6814 641
imp 6815 89
imp 6816 89
imp 481 6817
imp 6818 89
imp 6819 89
imp 457 6820
imp 6821 89
imp 6822 89
imp 6743 6823
imp 6824 89
imp 6825 89
all 6826
imp 6827 89
imp 6828 89
all 6829
imp 6830 89
imp 6831 89
all 6832
imp 6833 89
imp 6834 89
all 6835
imp 6836 89
imp 6837 666
imp 6838 89
imp 6839 89
imp 3699 6840
imp 6841 89
imp 6842 89
all 6843
imp 6844 89
imp 6845 89
all 6846
imp 6847 89
imp 6848 696
imp 6849 89
imp 6850 89
imp 361 6851
imp 6852 89
imp 6853 89
all 6854
imp 6855 89
imp 6856 89
all 6857
imp 6858 89
imp 6709 6859
all 6860
imp 6861 89
imp 6705 6862
imp 6863 89
imp 6864 89
imp 323 6865
imp 6866 89
imp 6867 89
all 6868
imp 6869 89
imp 6870 89
all 6871
imp 6872 89
= 582 3708
imp 6874 89
all 6875
imp 6876 89
+ 3713 112
= 17 6878
imp 6879 89
all 6880
imp 6881 89
imp 6882 89
imp 6877 6883
imp 6884 89
imp 3053 6840
imp 6886 89
imp 6887 89
all 6888
imp 6889 89
imp 6890 89
all 6891
imp 6892 89
imp 6893 696
imp 6894 89
imp 6895 89
imp 361 6896
imp 6897 89
imp 6898 89
all 6899
imp 6900 89
imp 6901 89
all 6902
imp 6903 89
imp 6709 6904
all 6905
imp 6906 89
imp 6885 6907
imp 6908 89
imp 6909 89
imp 323 6910
imp 6911 89
imp 6912 89
all 6913
imp 6914 89
imp 6915 89
all 6916
imp 6917 89
imp 6918 786
imp 6919 89
imp 6920 89
imp 6873 6921
imp 6922 89
imp 6923 89
imp 5828 6924
imp 6925 89
imp 6926 89
all 6927
imp 6928 89
imp 6929 89
all 6930
imp 6931 89
imp 6932 89
all 6933
imp 6934 89
imp 6935 89
imp 216 6936
imp 6937 89
imp 2530 6840
imp 6939 89
imp 6940 89
all 6941
imp 6942 89
imp 6943 89
all 6944
imp 6945 89
imp 6946 696
imp 6947 89
imp 6948 89
imp 361 6949
imp 6950 89
imp 6951 89
all 6952
imp 6953 89
imp 6954 89
all 6955
imp 6956 89
imp 6709 6957
all 6958
imp 6959 89
imp 6705 6960
imp 6961 89
imp 6962 89
imp 323 6963
imp 6964 89
imp 6965 89
all 6966
imp 6967 89
imp 6968 89
all 6969
imp 6970 89
imp 378 6840
imp 6972 89
imp 6973 89
all 6974
imp 6975 89
imp 6976 89
all 6977
imp 6978 89
imp 6979 696
imp 6980 89
imp 6981 89
imp 361 6982
imp 6983 89
imp 6984 89
all 6985
imp 6986 89
imp 6987 89
all 6988
imp 6989 89
imp 6709 6990
all 6991
imp 6992 89
imp 6885 6993
imp 6994 89
imp 6995 89
imp 323 6996
imp 6997 89
imp 6998 89
all 6999
imp 7000 89
imp 7001 89
all 7002
imp 7003 89
imp 7004 786
imp 7005 89
imp 7006 89
imp 6971 7007
imp 7008 89
imp 7009 89
imp 5828 7010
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
imp 7021 89
imp 216 7022
imp 7023 89
imp 6938 7024
imp 6693 7025
imp 3628 7026
imp 3625 7027
all 7028
spec 4184 419 5295
spec 7029 281 7030
spec 6688 1083 7031
mp 3200 7032 1783
mp 3181 7033 1783
spec 92 419 1783
mp 6568 7034 7035
mp 6563 7036 1783
subst 6276 281 5 1783 7037
subst 6251 1083 1 1783 7038
subst 5964 419 17 5968 7039
intro 7040
* 2141 127
s 7042
= 7 7043
imp 7044 89
all 7045
imp 7046 89
* 1 7043
+ 7048 5
= 278 7049
imp 7050 89
all 7051
imp 7052 89
imp 7053 89
imp 7047 7054
imp 7055 89
+ 282 1
= 7057 7043
imp 7058 89
all 7059
imp 7060 89
+ 7048 281
= 278 7062
imp 7063 89
all 7064
imp 7065 89
imp 7066 89
imp 7061 7067
imp 7068 89
+ 2059 1
* 547 278
s 7071
= 7070 7072
imp 7073 89
all 7074
imp 7075 89
* 1 7072
+ 7077 341
= 387 7078
imp 7079 89
all 7080
imp 7081 89
imp 7082 89
imp 7076 7083
imp 7084 89
= 7 7072
imp 7086 89
all 7087
imp 7088 89
+ 7077 5
= 387 7090
imp 7091 89
all 7092
imp 7093 89
imp 7094 89
imp 7089 7095
imp 7096 89
= 281 1
imp 7097 7098
imp 7085 7099
* 2839 387
s 7101
= 169 7102
imp 7103 89
all 7104
imp 7105 89
* 1 7102
+ 7107 17
= 1083 7108
imp 7109 89
all 7110
imp 7111 89
imp 7112 89
imp 7106 7113
imp 7114 89
= 7 7102
imp 7116 89
all 7117
imp 7118 89
+ 7107 5
= 1083 7120
imp 7121 89
all 7122
imp 7123 89
imp 7124 89
imp 7119 7125
imp 7126 89
imp 7127 104
imp 7115 7128
all 7129
= 7 3001
imp 7131 89
all 7132
imp 7133 89
+ 3006 5
= 281 7135
imp 7136 89
all 7137
imp 7138 89
imp 7139 89
imp 7134 7140
imp 7141 89
imp 7142 104
imp 3014 7143
all 7144
all 7145
= 341 354
imp 7147 89
all 7148
imp 7149 89
imp 7150 89
imp 352 7151
imp 7152 89
= 341 1178
imp 7154 89
all 7155
imp 7156 89
imp 7157 89
imp 1177 7158
imp 7159 89
imp 7160 104
imp 7153 7161
all 7162
all 7163
all 7164
spec 1191 127 1783
spec 7165 112 7166
spec 7146 419 7167
spec 7130 1083 7168
spec 7100 1 7169
mp 7069 7170 1783
* 6 278
s 7172
= 169 7173
imp 7174 89
all 7175
imp 7176 89
* 1 7173
+ 7178 17
= 387 7179
imp 7180 89
all 7181
imp 7182 89
imp 7183 89
imp 7177 7184
imp 7185 89
subst 7186 17 419 1783 1783
mp 7056 7171 7187
mp 5700 7041 7188
intro 7189
* 2141 387
s 7191
= 169 7192
imp 7193 89
all 7194
imp 7195 89
* 1 7192
+ 7197 17
= 1083 7198
imp 7199 89
all 7200
imp 7201 89
imp 7202 89
imp 7196 7203
imp 7204 89
= 7070 7192
imp 7206 89
all 7207
imp 7208 89
+ 7197 341
= 1083 7210
imp 7211 89
all 7212
imp 7213 89
imp 7214 89
imp 7209 7215
imp 7216 89
+ 235 1
* 547 1083
s 7219
= 7218 7220
imp 7221 89
all 7222
imp 7223 89
* 1 7220
+ 7225 234
= 281 7226
imp 7227 89
all 7228
imp 7229 89
imp 7230 89
imp 7224 7231
imp 7232 89
= 7 7220
imp 7234 89
all 7235
imp 7236 89
+ 7225 5
= 281 7238
imp 7239 89
all 7240
imp 7241 89
imp 7242 89
imp 7237 7243
imp 7244 89
= 341 1
imp 7245 7246
imp 7233 7247
* 2839 281
s 7249
= 169 7250
imp 7251 89
all 7252
imp 7253 89
* 1 7250
+ 7255 17
= 341 7256
imp 7257 89
all 7258
imp 7259 89
imp 7260 89
imp 7254 7261
imp 7262 89
= 7 7250
imp 7264 89
all 7265
imp 7266 89
+ 7255 5
= 341 7268
imp 7269 89
all 7270
imp 7271 89
imp 7272 89
imp 7267 7273
imp 7274 89
imp 7275 104
imp 7263 7276
all 7277
* 346 341
s 7279
= 169 7280
imp 7281 89
all 7282
imp 7283 89
* 1 7280
+ 7285 17
= 234 7286
imp 7287 89
all 7288
imp 7289 89
imp 7290 89
imp 7284 7291
imp 7292 89
= 7 7280
imp 7294 89
all 7295
imp 7296 89
+ 7285 5
= 234 7298
imp 7299 89
all 7300
imp 7301 89
imp 7302 89
imp 7297 7303
imp 7304 89
imp 7305 104
imp 7293 7306
all 7307
all 7308
= 428 354
imp 7310 89
all 7311
imp 7312 89
imp 7313 89
imp 352 7314
imp 7315 89
= 428 1178
imp 7317 89
all 7318
imp 7319 89
imp 7320 89
imp 1177 7321
imp 7322 89
imp 7323 104
imp 7316 7324
all 7325
all 7326
all 7327
spec 1191 387 1783
spec 7328 278 7329
spec 7309 419 7330
spec 7278 281 7331
spec 7248 5 7332
mp 7217 7333 1783
* 6 1083
s 7335
= 582 7336
imp 7337 89
all 7338
imp 7339 89
* 1 7336
+ 7341 112
= 281 7342
imp 7343 89
all 7344
imp 7345 89
imp 7346 89
imp 7340 7347
imp 7348 89
subst 7349 17 419 1783 1783
mp 7205 7334 7350
mp 5699 7190 7351
mp 806 1783 7352
intro 7353
mp 3034 5698 7354
intro 7355
dne 7356
intro 7357
intro 7358
intro 7359
gen 7360
gen 7361
gen 7362
mp 2688 3032 7363
intro 7364
mp 3030 3031 7365
intro 7366
mp 2998 2999 7367
intro 7368
mp 2970 2971 7369
intro 7370
intro 7371
mp 2881 1783 1783
intro 7373
intro 7374
mp 2883 1783 7375
intro 7376
dne 7377
mp 2881 7372 7378
intro 7379
mp 2874 1783 1783
intro 7381
intro 7382
mp 2883 1783 7383
intro 7384
dne 7385
mp 2874 7380 7386
intro 7387
mp 2884 7388 1783
mp 2948 1783 7389
intro 7390
gen 7391
mp 2886 1783 7392
intro 7393
dne 7394
mp 2927 1783 7395
intro 7396
gen 7397
mp 2889 2907 7398
intro 7399
dne 7400
intro 7401
mp 2723 1783 1783
intro 7403
intro 7404
mp 2725 1783 7405
intro 7406
dne 7407
mp 2723 7402 7408
intro 7409
mp 2715 1783 1783
intro 7411
intro 7412
mp 2725 1783 7413
intro 7414
dne 7415
mp 2715 7410 7416
intro 7417
mp 2726 7418 1783
mp 2859 1783 7419
intro 7420
gen 7421
mp 2728 1783 7422
intro 7423
dne 7424
mp 2838 1783 7425
intro 7426
gen 7427
mp 2731 2818 7428
intro 7429
dne 7430
mp 2700 1783 7431
intro 7432
gen 7433
mp 2445 1783 7434
intro 7435
dne 7436
mp 2680 1783 7437
intro 7438
gen 7439
mp 2448 2660 7440
intro 7441
dne 7442
mp 2140 1783 7443
intro 7444
gen 7445
mp 1650 1783 7446
intro 7447
dne 7448
mp 2119 1783 7449
intro 7450
gen 7451
mp 1653 1783 7452
intro 7453
dne 7454
mp 2099 1783 7455
intro 7456
gen 7457
mp 1656 1783 7458
intro 7459
dne 7460
mp 2079 1783 7461
intro 7462
gen 7463
mp 1659 1783 7464
intro 7465
dne 7466
intro 7467
gen 7468
mp 1682 2058 7469
intro 7470
intro 7471
intro 7472
imp 7142 89
all 7474
imp 1598 89
all 7476
imp 7477 89
= 234 247
imp 7479 89
all 7480
imp 7481 89
imp 7482 89
imp 245 7483
imp 7484 89
imp 7485 89
all 7486
imp 7487 89
all 7488
spec 921 387 1783
spec 7489 278 7490
spec 7478 5 7491
* 324 281
s 7493
= 7 7494
imp 7495 89
all 7496
imp 7497 89
* 1 7494
+ 7499 5
= 341 7500
imp 7501 89
all 7502
imp 7503 89
imp 7504 89
imp 7498 7505
imp 7506 89
= 169 968
imp 7508 89
all 7509
imp 7510 89
* 1 968
+ 7512 17
= 387 7513
imp 7514 89
all 7515
imp 7516 89
imp 7517 89
imp 7511 7518
imp 7519 89
= 7 968
imp 7521 89
all 7522
imp 7523 89
+ 7512 5
= 387 7525
imp 7526 89
all 7527
imp 7528 89
imp 7529 89
imp 7524 7530
imp 7531 89
* 324 387
s 7533
= 169 7534
imp 7535 89
all 7536
imp 7537 89
* 1 7534
+ 7539 17
= 1083 7540
imp 7541 89
all 7542
imp 7543 89
imp 7544 89
imp 7538 7545
imp 7546 89
= 7 7534
imp 7548 89
all 7549
imp 7550 89
+ 7539 5
= 1083 7552
imp 7553 89
all 7554
imp 7555 89
imp 7556 89
imp 7551 7557
imp 7558 89
imp 7559 104
imp 7547 7560
* 279 1083
s 7562
= 169 7563
imp 7564 89
all 7565
imp 7566 89
* 1 7563
+ 7568 17
= 281 7569
imp 7570 89
all 7571
imp 7572 89
imp 7573 89
imp 7567 7574
imp 7575 89
= 7 7563
imp 7577 89
all 7578
imp 7579 89
+ 7568 5
= 281 7581
imp 7582 89
all 7583
imp 7584 89
imp 7585 89
imp 7580 7586
imp 7587 89
imp 7588 104
imp 7576 7589
all 7590
= 7 2973
imp 7592 89
all 7593
imp 7594 89
+ 2978 5
= 341 7596
imp 7597 89
all 7598
imp 7599 89
imp 7600 89
imp 7595 7601
imp 7602 89
imp 7603 104
imp 2986 7604
all 7605
all 7606
= 234 354
imp 7608 89
all 7609
imp 7610 89
imp 7611 89
imp 352 7612
imp 7613 89
= 234 1178
imp 7615 89
all 7616
imp 7617 89
imp 7618 89
imp 1177 7619
imp 7620 89
imp 7621 104
imp 7614 7622
all 7623
all 7624
all 7625
spec 1191 278 1783
spec 7626 127 7627
spec 7607 17 7628
spec 7591 1 7629
spec 7561 5 7630
= 582 127
imp 7632 89
all 7633
imp 7634 89
= 325 278
imp 7636 89
all 7637
imp 7638 89
imp 7507 7559
imp 7639 7640
imp 1305 1258
imp 1243 7642
all 7643
spec 7644 17 1783
spec 7641 1 7645
mp 7635 7646 1783
mp 7142 7647 1783
mp 7532 7631 7648
mp 7520 7649 1783
subst 7507 1 5 7650 1783
mp 3014 1783 7651
intro 7652
gen 7653
mp 7475 7492 7654
intro 7655
dne 7656
intro 7657
intro 7658
intro 7659
gen 7660
gen 7661
gen 7662
gen 7663
gen 7664
gen 7665
gen 7666
mp 1623 7473 7667
intro 7668
intro 1783
mp 1583 7669 7670
intro 7671
imp 948 870
imp 831 7673
all 7674
+ 278 17
+ 7676 1
= 7677 5
imp 7678 89
all 7679
imp 7680 89
imp 7681 89
imp 7675 7682
imp 7683 89
imp 7684 89
imp 831 7685
imp 7686 89
imp 7687 89
all 7688
+ 387 112
+ 7690 1
= 7691 5
imp 7692 89
all 7693
imp 7694 89
imp 7695 89
imp 873 7696
imp 7697 89
imp 7698 89
imp 831 7699
imp 7700 89
imp 7701 89
all 7702
imp 7703 89
spec 883 113 1783
spec 7704 5 7705
* 279 5
s 7707
= 325 7708
imp 7709 89
all 7710
imp 7711 89
* 1 7708
+ 7713 127
= 17 7714
imp 7715 89
all 7716
imp 7717 89
imp 7718 89
imp 7712 7719
imp 7720 89
= 169 1083
imp 7722 89
all 7723
imp 7724 89
imp 1598 254
imp 7725 7726
all 7727
all 7728
imp 7729 89
imp 7721 7730
imp 7731 89
imp 7732 89
all 7733
imp 7734 89
imp 7735 89
all 7736
imp 7737 89
imp 1258 1211
imp 1243 7739
all 7740
all 7741
imp 7742 89
all 7743
= 8 278
imp 7745 89
all 7746
imp 7747 89
imp 7748 870
imp 831 7749
all 7750
+ 387 1
= 7752 5
imp 7753 89
all 7754
imp 7755 89
imp 1598 1211
imp 7725 7757
all 7758
all 7759
imp 7760 89
all 7761
imp 7762 89
imp 7756 7763
imp 7751 7764
imp 831 7765
+ 1083 1
= 7767 5
imp 7768 89
all 7769
imp 7770 89
imp 1305 1211
imp 1076 7772
all 7773
all 7774
imp 7775 89
all 7776
imp 7777 89
imp 7771 7778
imp 873 7779
imp 831 7780
all 7781
+ 281 1
= 7783 5
imp 7784 89
all 7785
imp 7786 89
imp 5612 1211
imp 1076 7788
all 7789
all 7790
imp 7791 89
all 7792
imp 7793 89
imp 7787 7794
imp 873 7795
imp 831 7796
all 7797
all 7798
spec 1224 127 1783
spec 7799 112 7800
spec 7782 17 7801
spec 7766 1 7802
mp 831 7803 1783
mp 7675 7804 1783
= 3629 7676
imp 7806 89
all 7807
imp 7808 89
= 7752 7690
imp 7810 89
all 7811
imp 7812 89
imp 7695 7756
imp 7813 7814
= 7767 17
imp 7816 89
all 7817
imp 7818 89
imp 108 7771
imp 7819 7820
all 7821
spec 125 127 1783
spec 7822 783 7823
spec 7815 1 7824
= 783 783
spec 7807 5 1783
refl 783
law 7828
mp 7826 7827 7829
intro 7830
mp 7809 7825 7831
mp 7681 7832 1783
mp 5318 7805 7833
= 280 584
imp 7835 89
all 7836
imp 7837 89
+ 589 278
= 17 7839
imp 7840 89
all 7841
imp 7842 89
imp 7843 89
imp 7838 7844
imp 7845 89
imp 578 2720
all 7847
all 7848
imp 7849 89
imp 7846 7850
imp 7851 89
imp 7852 89
all 7853
imp 7854 89
imp 7855 89
all 7856
imp 7857 89
* 279 112
s 7859
= 325 7860
imp 7861 89
all 7862
imp 7863 89
* 1 7860
+ 7865 127
= 5 7866
imp 7867 89
all 7868
imp 7869 89
imp 7870 89
imp 7864 7871
imp 7872 89
= 7 965
imp 7874 89
all 7875
imp 7876 89
* 1 965
+ 7878 5
= 127 7879
imp 7880 89
all 7881
imp 7882 89
imp 7883 89
imp 7877 7884
imp 7885 89
= 112 7879
imp 7887 89
all 7888
imp 7889 89
imp 7890 89
imp 7877 7891
imp 7892 89
imp 7886 7893
imp 7725 7894
all 7895
all 7896
imp 7897 89
imp 7873 7898
imp 7899 89
imp 7900 89
all 7901
imp 7748 1000
imp 831 7903
all 7904
= 8 387
imp 7906 89
all 7907
imp 7908 89
imp 7909 1062
imp 831 7910
all 7911
* 388 127
s 7913
= 169 7914
imp 7915 89
all 7916
imp 7917 89
* 1 7914
+ 7919 17
= 5 7920
imp 7921 89
all 7922
imp 7923 89
imp 7924 89
imp 7918 7925
imp 7926 89
= 278 1085
imp 7928 89
all 7929
imp 7930 89
imp 7931 89
imp 1082 7932
imp 7933 89
imp 7934 1099
imp 578 7935
all 7936
all 7937
imp 7938 89
imp 7927 7939
imp 7940 89
imp 7941 89
all 7942
imp 7943 89
imp 866 7944
imp 7912 7945
imp 464 7946
imp 866 952
imp 831 7948
all 7949
= 5 7513
imp 7951 89
all 7952
imp 7953 89
imp 7954 89
imp 7511 7955
imp 7956 89
= 387 1251
imp 7958 89
all 7959
imp 7960 89
imp 7961 89
imp 1249 7962
imp 7963 89
= 112 1251
imp 7965 89
all 7966
imp 7967 89
imp 7968 89
imp 1249 7969
imp 7970 89
imp 7964 7971
imp 1076 7972
all 7973
all 7974
imp 7975 89
imp 7957 7976
imp 7977 89
imp 7978 89
all 7979
imp 7980 89
imp 948 7981
imp 7950 7982
imp 944 7983
all 7984
spec 1115 1 1783
spec 1114 5 7986
spec 7985 112 7987
spec 7947 17 7988
mp 827 7989 1783
mp 7905 7990 1783
= 7691 17
imp 7992 89
all 7993
imp 7994 89
= 113 7690
imp 7996 89
all 7997
imp 7998 89
+ 1083 127
= 128 8000
imp 8001 89
all 8002
imp 8003 89
+ 8000 1
= 8005 5
imp 8006 89
all 8007
imp 8008 89
imp 8009 1196
imp 8004 8010
spec 5321 7676 5322
spec 8011 5 8012
+ 17 278
= 8014 7676
spec 7997 278 1783
+ 1 112
= 113 8017
spec 15 17 1783
spec 8018 278 8019
mp 8015 8016 8020
intro 8021
mp 7999 8013 8022
mp 7995 8023 1783
mp 117 7991 8024
s 1083
* 8026 5
s 8027
= 389 8028
imp 8029 89
all 8030
imp 8031 89
* 1 8028
+ 8033 387
= 17 8034
imp 8035 89
all 8036
imp 8037 89
imp 8038 89
imp 8032 8039
imp 8040 89
= 169 341
imp 8042 89
all 8043
imp 8044 89
imp 8045 2766
all 8046
all 8047
imp 8048 89
imp 8041 8049
imp 8050 89
imp 8051 89
all 8052
imp 8053 89
imp 8054 89
all 8055
imp 8056 89
spec 8055 1 1783
imp 1598 7893
imp 7725 8059
all 8060
all 8061
imp 8062 89
imp 7873 8063
imp 8064 89
spec 7853 17 1783
mp 7873 1783 1783
= 7 1629
imp 8068 89
all 8069
imp 8070 89
+ 1634 5
= 278 8072
imp 8073 89
all 8074
imp 8075 89
imp 8076 89
imp 8071 8077
imp 8078 89
= 127 8072
imp 8080 89
all 8081
imp 8082 89
imp 8083 89
imp 8071 8084
imp 8085 89
imp 8079 8086
imp 1627 8087
= 278 1251
imp 8089 89
all 8090
imp 8091 89
imp 8092 89
imp 1249 8093
imp 8094 89
imp 7964 8095
imp 8045 8096
all 8097
spec 8098 5 1783
spec 8088 1 8099
mp 7725 8100 1783
imp 7305 8079
imp 1627 8102
imp 2765 7964
imp 8045 8104
all 8105
spec 8106 5 1783
spec 8103 1 8107
mp 7725 8108 1783
mp 1598 8109 1783
mp 7886 8101 8110
intro 8111
intro 8112
gen 8113
gen 8114
mp 8062 8067 8115
intro 8116
mp 8065 8066 8117
intro 8118
mp 7855 8058 8119
intro 8120
intro 8121
mp 7897 1783 1783
intro 8123
intro 8124
mp 7899 1783 8125
intro 8126
dne 8127
mp 7897 8122 8128
intro 8129
intro 8067
intro 8131
mp 7899 1783 8132
intro 8133
dne 8134
mp 7873 8130 8135
intro 8136
mp 7900 8137 1783
mp 8057 1783 8138
intro 8139
gen 8140
mp 7902 8025 8141
intro 8142
dne 8143
mp 7858 1783 8144
intro 8145
gen 8146
mp 7744 7834 8147
intro 8148
dne 8149
intro 8150
mp 7681 1783 1783
intro 8152
intro 8153
mp 7683 1783 8154
intro 8155
dne 8156
mp 7681 8151 8157
intro 8158
mp 7675 1783 1783
intro 8160
intro 8161
mp 7683 1783 8162
intro 8163
dne 8164
mp 7675 8159 8165
intro 8166
mp 7684 1783 1783
intro 8168
intro 8169
mp 7686 1783 8170
intro 8171
dne 8172
mp 7684 8167 8173
intro 8174
mp 831 1783 1783
intro 8176
intro 8177
mp 7686 1783 8178
intro 8179
dne 8180
mp 831 8175 8181
intro 8182
mp 7687 8183 1783
mp 7738 1783 8184
intro 8185
gen 8186
mp 7689 7706 8187
intro 8188
dne 8189
gen 8190
gen 8191
gen 8192
gen 8193
mp 1275 7672 8194
intro 8195
= 169 127
imp 8197 89
all 8198
imp 8199 89
imp 1258 7893
imp 8200 8201
all 8202
all 8203
imp 8204 89
all 8205
imp 8206 89
imp 866 8207
all 8208
= 25 17
imp 8210 89
all 8211
imp 8212 89
spec 8208 5 1783
spec 92 5 1783
mp 8213 8214 8215
intro 8216
= 169 324
imp 8218 89
all 8219
imp 8220 89
imp 8221 8201
all 8222
all 8223
imp 8224 89
all 8225
imp 8226 89
imp 1007 8227
imp 8208 8228
all 8229
= 2 17
imp 8231 89
all 8232
imp 8233 89
= 169 0
imp 8235 89
all 8236
imp 8237 89
imp 8238 1212
all 8239
all 8240
imp 8241 89
all 8242
imp 8243 89
imp 8234 8244
ind 8208
= 387 7879
imp 8247 89
all 8248
imp 8249 89
imp 8250 89
imp 7877 8251
imp 8252 89
= 0 247
imp 8254 89
all 8255
imp 8256 89
imp 8257 89
imp 245 8258
imp 8259 89
imp 8253 8260
imp 8238 8261
all 8262
all 8263
spec 8242 0 1783
= 169 17
imp 8266 89
all 8267
imp 8268 89
spec 181 5 1783
= 582 5
imp 8271 89
all 8272
imp 8273 89
imp 97 8274
imp 1686 8275
= 325 17
imp 8277 89
all 8278
imp 8279 89
imp 108 2021
imp 8280 8281
all 8282
spec 125 6 1783
spec 8283 0 8284
spec 8276 5 8285
mp 8238 8286 1783
spec 97 5 1783
mp 8234 8287 8288
mp 8269 8270 8289
intro 8290
dne 8291
intro 8292
intro 8293
gen 8294
gen 8295
mp 8264 8265 8296
intro 8297
intro 8298
mp 8245 8246 8299
mp 866 1783 1783
= 169 279
imp 8302 89
all 8303
imp 8304 89
imp 1598 1099
imp 8305 8306
all 8307
all 8308
imp 8309 89
all 8310
imp 8311 89
= 1083 8072
imp 8313 89
all 8314
imp 8315 89
imp 8316 89
imp 8071 8317
imp 8318 89
imp 8319 89
all 8320
imp 1258 89
all 8322
imp 8323 89
= 341 247
imp 8325 89
all 8326
imp 8327 89
imp 8328 89
imp 245 8329
imp 8330 89
imp 8331 89
all 8332
imp 8333 89
all 8334
spec 921 278 1783
spec 8335 127 8336
spec 8324 5 8337
= 169 388
imp 8339 89
all 8340
imp 8341 89
imp 1305 7971
imp 8342 8343
all 8344
all 8345
imp 8346 89
all 8347
imp 8348 89
= 169 5577
imp 8350 89
all 8351
imp 8352 89
+ 5582 17
= 5 8354
imp 8355 89
all 8356
imp 8357 89
imp 8358 89
imp 8353 8359
imp 8360 89
imp 8095 7971
imp 1243 8362
all 8363
all 8364
imp 8365 89
imp 8361 8366
imp 8367 89
imp 8368 89
all 8369
= 311 278
imp 8371 89
all 8372
imp 8373 89
= 59 387
imp 8375 89
all 8376
imp 8377 89
imp 7748 8378
imp 831 8379
all 8380
* 279 387
s 8382
= 169 8383
imp 8384 89
all 8385
imp 8386 89
* 1 8383
+ 8388 17
= 5 8389
imp 8390 89
all 8391
imp 8392 89
imp 8393 89
imp 8387 8394
imp 8395 89
= 387 1591
imp 8397 89
all 8398
imp 8399 89
imp 8400 89
imp 1589 8401
imp 8402 89
= 112 1591
imp 8404 89
all 8405
imp 8406 89
imp 8407 89
imp 1589 8408
imp 8409 89
imp 8403 8410
imp 7725 8411
all 8412
all 8413
imp 8414 89
imp 8396 8415
imp 8416 89
imp 8417 89
all 8418
imp 8419 89
imp 7748 8420
imp 8381 8421
imp 8374 8422
= 311 387
imp 8424 89
all 8425
imp 8426 89
= 59 1083
imp 8428 89
all 8429
imp 8430 89
imp 866 8431
imp 831 8432
all 8433
= 5 3007
imp 8435 89
all 8436
imp 8437 89
imp 8438 89
imp 3005 8439
imp 8440 89
= 1083 1298
imp 8442 89
all 8443
imp 8444 89
imp 8445 89
imp 1296 8446
imp 8447 89
= 112 1298
imp 8449 89
all 8450
imp 8451 89
imp 8452 89
imp 1296 8453
imp 8454 89
imp 8448 8455
imp 1076 8456
all 8457
all 8458
imp 8459 89
imp 8441 8460
imp 8461 89
imp 8462 89
all 8463
imp 8464 89
imp 7909 8465
imp 8434 8466
imp 8427 8467
all 8468
= 281 1085
imp 8470 89
all 8471
imp 8472 89
imp 8473 89
imp 1082 8474
imp 8475 89
imp 8476 1099
imp 1076 8477
all 8478
all 8479
imp 8480 89
imp 1072 8481
imp 8482 89
imp 8483 89
all 8484
imp 8485 89
imp 866 8486
imp 1065 8487
imp 464 8488
all 8489
all 8490
spec 1115 5 1783
spec 8491 112 8492
spec 8469 17 8493
spec 8423 1 8494
mp 944 8495 1783
= 8 1083
imp 8497 89
all 8498
imp 8499 89
imp 8500 8378
imp 831 8501
spec 8502 1 1783
mp 831 8503 1783
= 128 387
imp 8505 89
all 8506
imp 8507 89
= 25 278
imp 8509 89
all 8510
imp 8511 89
imp 5318 108
imp 8512 8513
spec 125 1 1783
spec 124 112 8515
spec 8514 278 8516
mp 948 8517 1783
mp 8508 8518 1783
mp 7909 8504 8519
intro 8520
intro 8521
gen 8522
mp 955 8496 8523
= 7767 127
imp 8525 89
all 8526
imp 8527 89
= 25 281
imp 8529 89
all 8530
imp 8531 89
imp 7787 108
imp 8532 8533
spec 124 387 8515
spec 8534 112 8535
= 8 281
imp 8537 89
all 8538
imp 8539 89
imp 5476 8540
= 8 341
imp 8542 89
all 8543
imp 8544 89
imp 1598 8545
all 8546
= 8 234
imp 8548 89
all 8549
imp 8550 89
imp 7485 8551
all 8552
all 8553
spec 1120 387 1783
spec 8554 278 8555
spec 8547 17 8556
spec 8541 1 8557
mp 8319 8558 1783
mp 8500 8536 8559
mp 8528 8560 1783
mp 948 8524 8561
= 169 8026
imp 8563 89
all 8564
imp 8565 89
imp 2765 8410
imp 8566 8567
all 8568
all 8569
imp 8570 89
all 8571
imp 8572 89
spec 8571 1 1783
= 5 278
imp 8575 89
= 582 1083
imp 8577 89
all 8578
imp 8579 89
= 387 7596
imp 8581 89
all 8582
imp 8583 89
imp 8584 89
imp 7595 8585
imp 8586 89
= 127 7596
imp 8588 89
all 8589
imp 8590 89
imp 8591 89
imp 7595 8592
imp 8593 89
imp 8587 8594
imp 8580 8595
= 278 1298
imp 8597 89
all 8598
imp 8599 89
imp 8600 89
imp 1296 8601
imp 8602 89
imp 8448 8603
imp 578 8604
all 8605
spec 8606 5 1783
spec 8596 1 8607
mp 1243 8608 1783
imp 5343 8587
imp 8580 8610
imp 1324 8448
imp 578 8612
all 8613
spec 8614 5 1783
spec 8611 1 8615
mp 1243 8616 1783
mp 1305 8617 1783
mp 8095 8609 8618
intro 8619
= 25 387
imp 8621 89
all 8622
imp 8623 89
= 17 1
imp 8625 89
imp 8626 8274
imp 121 8627
spec 210 5 1783
spec 8628 278 8629
= 582 6
imp 8631 89
all 8632
imp 8633 89
imp 8634 121
spec 854 5 1783
spec 8635 278 8636
mp 8342 8637 1783
mp 8624 8630 8638
mp 8576 8639 1783
mp 1243 8620 8640
mp 7971 1783 8641
intro 8642
* 6 281
s 8644
= 169 8645
imp 8646 89
all 8647
imp 8648 89
* 1 8645
+ 8650 17
= 127 8651
imp 8652 89
all 8653
imp 8654 89
imp 8655 89
imp 8649 8656
imp 8657 89
= 1 17
refl 5
law 8660
subst 8659 5 278 1783 8661
* 388 341
s 8663
= 7 8664
imp 8665 89
all 8666
imp 8667 89
* 1 8664
+ 8669 5
= 234 8670
imp 8671 89
all 8672
imp 8673 89
imp 8674 89
imp 8668 8675
imp 8676 89
* 8026 281
s 8678
= 7 8679
imp 8680 89
all 8681
imp 8682 89
* 1 8679
+ 8684 5
= 127 8685
imp 8686 89
all 8687
imp 8688 89
imp 8689 89
imp 8683 8690
imp 8691 89
= 325 8664
imp 8693 89
all 8694
imp 8695 89
+ 8669 127
= 234 8697
imp 8698 89
all 8699
imp 8700 89
imp 8701 89
imp 8696 8702
imp 8703 89
* 8026 234
s 8705
= 280 8706
imp 8707 89
all 8708
imp 8709 89
* 1 8706
+ 8711 278
= 428 8712
imp 8713 89
all 8714
imp 8715 89
imp 8716 89
imp 8710 8717
imp 8718 89
= 7 8706
imp 8720 89
all 8721
imp 8722 89
+ 8711 5
= 428 8724
imp 8725 89
all 8726
imp 8727 89
imp 8728 89
imp 8723 8729
imp 8730 89
= 127 1
imp 8731 8732
imp 8719 8733
* 282 428
s 8735
= 169 8736
imp 8737 89
all 8738
imp 8739 89
* 1 8736
+ 8741 17
= 495 8742
imp 8743 89
all 8744
imp 8745 89
imp 8746 89
imp 8740 8747
imp 8748 89
= 7 8736
imp 8750 89
all 8751
imp 8752 89
+ 8741 5
= 495 8754
imp 8755 89
all 8756
imp 8757 89
imp 8758 89
imp 8753 8759
imp 8760 89
imp 8761 104
imp 8749 8762
all 8763
= 7 5345
imp 8765 89
all 8766
imp 8767 89
+ 5350 5
= 419 8769
imp 8770 89
all 8771
imp 8772 89
imp 8773 89
imp 8768 8774
imp 8775 89
imp 8776 104
imp 5358 8777
all 8778
all 8779
= 734 354
imp 8781 89
all 8782
imp 8783 89
imp 8784 89
imp 352 8785
imp 8786 89
= 734 1178
imp 8788 89
all 8789
imp 8790 89
imp 8791 89
imp 1177 8792
imp 8793 89
imp 8794 104
imp 8787 8795
all 8796
all 8797
all 8798
spec 1191 341 1783
spec 8799 281 8800
spec 8780 278 8801
spec 8764 112 8802
spec 8734 1 8803
mp 8704 8804 1783
mp 8677 8805 1783
subst 8692 112 1 8806 1783
intro 8807
* 6 234
s 8809
= 169 8810
imp 8811 89
all 8812
imp 8813 89
* 1 8810
+ 8815 17
= 428 8816
imp 8817 89
all 8818
imp 8819 89
imp 8820 89
imp 8814 8821
imp 8822 89
= 1 387
refl 278
law 8825
subst 8824 278 5 8662 8826
subst 8823 5 278 8827 1783
mp 8677 8808 8828
subst 8658 278 5 8662 8829
mp 7971 1783 8830
intro 8831
mp 8576 8643 8832
intro 8833
dne 8834
intro 8835
intro 8836
gen 8837
gen 8838
mp 8346 8574 8839
intro 8840
intro 8841
mp 8365 1783 1783
intro 8843
intro 8844
mp 8367 1783 8845
intro 8846
dne 8847
mp 8365 8842 8848
intro 8849
mp 8361 1783 1783
intro 8851
intro 8852
mp 8367 1783 8853
intro 8854
dne 8855
mp 8361 8850 8856
intro 8857
mp 8368 8858 1783
mp 8573 1783 8859
intro 8860
gen 8861
mp 8370 8562 8862
intro 8863
dne 8864
mp 8349 1783 8865
intro 8866
gen 8867
mp 8321 8338 8868
intro 8869
dne 8870
mp 8312 1783 8871
intro 8872
gen 8873
mp 8206 8301 8874
intro 8875
dne 8876
intro 8877
= 25 168
imp 8879 89
all 8880
imp 8881 89
imp 186 108
imp 8882 8883
spec 124 193 8515
spec 8884 17 8885
spec 102 1 1783
mp 102 8886 8887
mp 1007 8888 1783
mp 866 8878 8889
intro 8890
intro 8891
gen 8892
mp 8230 8300 8893
mp 8209 8217 8894
intro 8895
intro 8896
intro 8897
gen 8898
gen 8899
gen 8900
gen 8901
mp 1225 8196 8902
intro 8903
+ 1039 5
= 8905 278
imp 8906 89
all 8907
imp 8908 89
imp 8909 89
imp 1177 8910
imp 8911 89
+ 1039 17
= 8913 278
imp 8914 89
all 8915
imp 8916 89
imp 8917 89
imp 352 8918
imp 8919 89
= 582 5577
imp 8921 89
all 8922
imp 8923 89
* 5577 1
+ 8925 112
= 8926 387
imp 8927 89
all 8928
imp 8929 89
imp 8930 89
imp 8924 8931
imp 8932 89
+ 8925 5
= 8934 387
imp 8935 89
all 8936
imp 8937 89
imp 8938 89
imp 5581 8939
imp 8940 89
imp 8941 8625
imp 8933 8942
* 8383 1
+ 8944 17
= 8945 1083
imp 8946 89
all 8947
imp 8948 89
imp 8949 89
imp 8387 8950
imp 8951 89
= 7 8383
imp 8953 89
all 8954
imp 8955 89
+ 8944 5
= 8957 1083
imp 8958 89
all 8959
imp 8960 89
imp 8961 89
imp 8956 8962
imp 8963 89
imp 8964 104
imp 8952 8965
all 8966
= 1148 281
imp 8968 89
all 8969
imp 8970 89
imp 8971 89
imp 1147 8972
imp 8973 89
= 890 281
imp 8975 89
all 8976
imp 8977 89
imp 8978 89
imp 888 8979
imp 8980 89
imp 8981 104
imp 8974 8982
all 8983
all 8984
spec 1167 127 1783
spec 8985 240 8986
spec 8967 5 8987
spec 8943 1 8988
imp 5590 8941
* 1078 1
+ 8991 5
= 8992 1083
imp 8993 89
all 8994
imp 8995 89
imp 8996 89
imp 1082 8997
imp 8998 89
imp 1092 8999
all 9000
= 281 247
imp 9002 89
all 9003
imp 9004 89
imp 9005 89
imp 245 9006
imp 9007 89
= 904 281
imp 9009 89
all 9010
imp 9011 89
imp 9012 89
imp 245 9013
imp 9014 89
imp 9008 9015
all 9016
all 9017
spec 1172 127 1783
spec 9018 112 9019
spec 9001 17 9020
spec 8990 5 9021
mp 361 9022 1783
mp 8920 8989 9023
spec 8990 1 9021
mp 1185 9025 1783
mp 8912 9024 9026
intro 9027
intro 9028
gen 9029
gen 9030
gen 9031
gen 9032
gen 9033
mp 1192 8904 9034
intro 9035
mp 245 1783 1783
intro 9037
intro 9038
mp 253 1783 9039
intro 9040
dne 9041
mp 245 1783 9042
mp 251 1783 1783
intro 9044
intro 9045
mp 253 1783 9046
intro 9047
dne 9048
spec 8915 1 1783
* 348 5
+ 9051 17
= 9052 1
= 1 278
refl 127
law 9055
subst 9054 127 247 1783 9056
= 9052 42
= 1039 353
spec 66 241 1783
spec 9059 1 9060
refl 904
law 9062
subst 9058 903 246 9061 9063
subst 9053 247 127 9057 9064
mp 905 9050 9065
intro 9066
mp 8917 1783 9067
intro 9068
gen 9069
mp 250 9049 9070
intro 9071
dne 9072
mp 908 9043 9073
intro 9074
intro 9075
gen 9076
gen 9077
gen 9078
gen 9079
mp 1173 9036 9080
intro 9081
imp 1134 89
all 9083
= 112 17
+ 1129 17
= 1130 9086
+ 1 127
= 9088 8017
= 127 112
imp 9089 9090
+ 1 278
= 9092 13
= 278 5
imp 9093 9094
all 9095
spec 46 112 1783
spec 9096 17 9097
spec 9091 1129 9098
* 279 17
+ 9100 127
= 9101 1
= 387 1
* 279 1
+ 9104 112
+ 9100 112
= 9105 9106
= 1 5
imp 866 8625
imp 121 9109
spec 214 5 1783
spec 9110 1 9111
= 582 279
imp 9113 89
all 9114
imp 9115 89
= 325 388
imp 9117 89
all 9118
imp 9119 89
+ 7707 112
= 9121 387
+ 9104 127
= 9123 387
imp 9124 204
imp 9122 9125
imp 9120 9126
= 280 8026
imp 9128 89
all 9129
imp 9130 89
+ 583 127
= 9132 1083
* 388 1
+ 9134 278
= 9135 1083
imp 9136 204
imp 9133 9137
imp 9131 9138
all 9139
= 389 282
imp 9141 89
all 9142
imp 9143 89
+ 8027 278
= 9145 281
* 8026 1
+ 9147 17
= 9148 281
imp 9149 204
imp 9146 9150
imp 9144 9151
all 9152
all 9153
= 325 2059
imp 9155 89
all 9156
imp 9157 89
+ 326 112
= 9159 341
* 282 1
+ 9161 17
= 9162 341
imp 9163 204
imp 9160 9164
imp 9158 9165
all 9166
all 9167
all 9168
= 1130 234
= 1133 234
imp 9171 204
imp 9170 9172
imp 1128 9173
all 9174
all 9175
all 9176
all 9177
spec 1142 278 1783
spec 9178 127 9179
spec 9169 17 9180
spec 9154 112 9181
spec 9140 1 9182
spec 9127 5 9183
mp 9116 9184 1783
mp 1134 9185 1783
mp 1131 9186 1783
mp 108 9112 9187
= 280 388
imp 9189 89
all 9190
imp 9191 89
= 9101 387
= 9105 387
imp 9194 866
imp 9193 9195
imp 9192 9196
= 389 8026
imp 9198 89
all 9199
imp 9200 89
+ 583 278
= 9202 1083
+ 9134 127
= 9204 1083
imp 9205 204
imp 9203 9206
imp 9201 9207
all 9208
+ 8026 1
= 9210 282
imp 9211 89
all 9212
imp 9213 89
+ 8027 387
= 9215 281
imp 9216 9150
imp 9214 9217
all 9218
all 9219
spec 9169 112 9180
spec 9220 17 9221
spec 9209 5 9222
spec 9197 1 9223
mp 1128 9224 1783
mp 1131 9225 1783
mp 1134 9226 1783
mp 204 9188 9227
subst 8659 5 1 9228 8661
refl 1
law 9230
subst 9108 1 5 9229 9231
refl 9086
law 9233
subst 9107 5 1 9232 9234
= 1 9121
refl 1133
law 9237
subst 9236 1133 278 1783 9238
subst 9103 1133 9086 9235 9239
subst 9102 278 9086 9240 1783
mp 9087 9099 9241
mp 9085 1783 9242
intro 9243
gen 9244
mp 9084 1783 9245
intro 9246
dne 9247
mp 37 1783 9248
intro 9249
gen 9250
mp 1151 1783 9251
intro 9252
dne 9253
intro 9254
mp 1159 1783 1783
intro 9256
intro 9257
mp 1161 1783 9258
intro 9259
dne 9260
mp 1159 9255 9261
intro 9262
mp 888 1783 1783
intro 9264
intro 9265
mp 1161 1783 9266
intro 9267
dne 9268
mp 888 9263 9269
intro 9270
mp 1162 9271 1783
intro 9272
mp 1152 1783 1783
intro 9274
intro 9275
mp 1154 1783 9276
intro 9277
dne 9278
mp 1152 9273 9279
intro 9280
mp 1147 1783 1783
intro 9282
intro 9283
mp 1154 1783 9284
intro 9285
dne 9286
mp 1147 9281 9287
intro 9288
mp 1155 9289 1783
intro 9290
intro 9291
gen 9292
gen 9293
gen 9294
gen 9295
mp 1168 9082 9296
intro 9297
s 9101
+ 9299 1
= 9300 9101
imp 9301 89
all 9302
imp 9303 89
spec 181 1130 1783
+ 9121 1
= 9306 9101
imp 9307 89
all 9308
imp 9309 89
= 9300 9121
imp 9311 89
all 9312
imp 9313 89
* 388 112
+ 9315 278
s 9316
+ 9317 1
* 388 17
+ 9319 127
= 9318 9320
imp 9321 89
all 9322
imp 9323 89
+ 9320 1
= 9325 5
imp 9326 89
all 9327
imp 9328 89
= 9318 5
imp 9330 89
all 9331
imp 9332 89
imp 9329 9333
imp 9324 9334
* 8026 127
+ 9336 387
s 9337
+ 9338 1
= 9339 17
imp 9340 89
all 9341
imp 9342 89
= 9339 5
imp 9344 89
all 9345
imp 9346 89
imp 108 9347
imp 9343 9348
all 9349
s 1130
spec 125 9351 1783
spec 9350 1133 9352
spec 9335 1130 9353
+ 9100 279
+ 9355 1
= 9356 9121
imp 9357 89
all 9358
imp 9359 89
= 9300 9355
imp 9361 89
all 9362
imp 9363 89
+ 9315 388
= 9318 9365
imp 9366 89
all 9367
imp 9368 89
+ 9365 1
= 9370 5
imp 9371 89
all 9372
imp 9373 89
imp 9374 9333
imp 9369 9375
+ 1129 324
spec 9350 9377 9352
spec 9376 1133 9378
+ 9100 324
+ 9380 1
= 9381 9355
imp 9382 89
all 9383
imp 9384 89
= 9300 9380
imp 9386 89
all 9387
imp 9388 89
+ 9315 279
= 9318 9390
imp 9391 89
all 9392
imp 9393 89
+ 9390 1
= 9395 5
imp 9396 89
all 9397
imp 9398 89
imp 9399 9333
imp 9394 9400
+ 1129 346
spec 9350 9402 9352
spec 9401 9377 9403
= 9351 9402
= 9299 1
imp 9406 9333
spec 110 9351 1783
spec 9407 9402 9408
= 1 9380
addS 1129 112
law 9411
refl 9402
law 9413
subst 9410 9402 9351 9412 9414
mp 9405 9409 9415
mp 9389 9404 9416
+ 9100 1
= 9418 9100
imp 9419 89
all 9420
imp 9421 89
+ 9315 1
= 9423 9315
imp 9424 89
all 9425
imp 9426 89
+ 9315 5
= 9395 9428
imp 9429 89
all 9430
imp 9431 89
imp 2031 9432
imp 9427 9433
+ 9336 1
= 9435 9336
imp 9436 89
all 9437
imp 9438 89
+ 9336 17
+ 9440 1
+ 9336 5
= 9441 9442
imp 9443 89
all 9444
imp 9445 89
imp 108 9446
imp 9439 9447
all 9448
* 282 278
+ 9450 1
= 9451 112
imp 9452 89
all 9453
imp 9454 89
+ 9450 17
+ 9456 1
= 9457 135
imp 9458 89
all 9459
imp 9460 89
imp 108 9461
imp 9455 9462
all 9463
all 9464
spec 144 1129 1783
spec 9465 1129 9466
spec 9449 346 9467
spec 9434 324 9468
spec 92 1129 1783
mp 9422 9469 9470
mp 1128 9471 1783
mp 9385 9417 9472
mp 9364 9379 9473
+ 7707 1
= 9475 9121
imp 9476 89
all 9477
imp 9478 89
= 9356 7707
imp 9480 89
all 9481
imp 9482 89
= 9370 9319
imp 9484 89
all 9485
imp 9486 89
+ 9319 1
= 9488 5
imp 9489 89
all 9490
imp 9491 89
imp 9492 9374
imp 9487 9493
+ 9336 8026
+ 9495 1
= 9496 17
imp 9497 89
all 9498
imp 9499 89
= 9496 5
imp 9501 89
all 9502
imp 9503 89
imp 108 9504
imp 9500 9505
all 9506
spec 125 9377 1783
spec 9507 1132 9508
spec 9494 1133 9509
* 279 168
+ 9511 1
= 9512 7707
imp 9513 89
all 9514
imp 9515 89
= 9356 9511
imp 9517 89
all 9518
imp 9519 89
* 388 346
= 9370 9521
imp 9522 89
all 9523
imp 9524 89
+ 9521 1
= 9526 5
imp 9527 89
all 9528
imp 9529 89
imp 9530 9374
imp 9525 9531
* 324 6
spec 9507 9533 9508
spec 9532 1132 9534
= 9377 9533
= 9355 1
imp 9537 9374
spec 110 9377 1783
spec 9538 9533 9539
= 1 9511
mulS 324 5
law 9542
refl 9533
law 9544
subst 9541 9533 9377 9543 9545
mp 9536 9540 9546
mp 9520 9535 9547
= 280 279
imp 9549 89
all 9550
imp 9551 89
= 389 388
imp 9553 89
all 9554
imp 9555 89
= 9526 583
imp 9557 89
all 9558
imp 9559 89
imp 8274 9560
imp 9556 9561
= 9210 8026
imp 9563 89
all 9564
imp 9565 89
* 8026 17
+ 9567 1
= 9568 8027
imp 9569 89
all 9570
imp 9571 89
imp 108 9572
imp 9566 9573
all 9574
= 7057 112
imp 9576 89
all 9577
imp 9578 89
* 282 17
+ 9580 1
= 9581 148
imp 9582 89
all 9583
imp 9584 89
imp 108 9585
imp 9579 9586
all 9587
all 9588
spec 157 324 1783
spec 9589 324 9590
spec 9575 6 9591
spec 9562 1 9592
spec 92 324 1783
mp 9552 9593 9594
mp 186 9595 1783
mp 9516 9548 9596
mp 9483 9510 9597
= 1133 1133
spec 9477 17 1783
mp 9599 9600 9238
intro 9601
mp 9479 9598 9602
mp 9360 9474 9603
mp 9314 9354 9604
= 1133 1130
= 9121 1
imp 9607 9329
spec 110 1133 1783
spec 9608 1130 9609
= 1 9101
refl 1130
law 9612
subst 9611 1130 278 1783 9613
subst 9607 278 1130 9614 1783
mp 9606 9610 9615
mp 9310 9605 9616
mp 9304 9305 9617
intro 9618
imp 204 89
spec 1123 1 1783
spec 1122 5 9621
mp 9620 9622 1783
mp 186 9619 9623
intro 9624
dne 9625
intro 9626
intro 9627
intro 9628
gen 9629
gen 9630
gen 9631
gen 9632
gen 9633
gen 9634
mp 1143 9298 9635
intro 9636
imp 9108 89
spec 210 1 1783
spec 209 5 9639
imp 874 866
spec 206 5 1783
spec 9641 1 9642
mp 200 9643 1783
mp 204 9640 9644
imp 8625 121
spec 110 5 1783
spec 9646 1 9647
subst 9108 1 5 1783 9231
mp 104 9648 9649
mp 108 1783 9650
intro 9651
mp 9638 9645 9652
intro 9653
gen 9654
gen 9655
mp 1124 9637 9656
intro 9657
+ 5 246
= 9659 127
spec 8510 246 1783
* 5 348
+ 17 9662
= 9663 1
= 25 42
spec 15 5 1783
spec 9665 246 9666
subst 9664 247 127 9057 9667
mp 9660 9661 9668
intro 9669
mp 8512 1783 9670
intro 9671
gen 9672
mp 250 9049 9673
intro 9674
dne 9675
intro 9676
gen 9677
gen 9678
gen 9679
gen 9680
mp 1121 9658 9681
intro 9682
* 7173 1
* 5577 17
s 9685
= 9684 9686
imp 9687 89
all 9688
imp 9689 89
imp 468 9690
all 9691
imp 9692 89
all 9693
imp 204 952
imp 831 9695
all 9696
* 6 387
s 9698
* 9699 1
* 1629 17
s 9701
= 9700 9702
imp 9703 89
all 9704
imp 9705 89
imp 1007 9706
all 9707
imp 9708 89
all 9709
imp 9710 89
imp 9697 9711
imp 944 9712
spec 1024 17 1783
spec 9713 5 9714
mp 464 9715 1783
mp 1065 9716 1783
+ 5582 112
= 5 9718
imp 9719 89
all 9720
imp 9721 89
imp 9722 89
imp 8924 9723
imp 9724 89
imp 1258 7971
imp 1243 9726
all 9727
all 9728
imp 9729 89
imp 9725 9730
imp 9731 89
imp 9732 89
all 9733
imp 9734 89
s 9051
* 347 278
+ 9737 17
* 9736 9738
+ 278 9739
= 9740 354
imp 9741 89
all 9742
imp 9743 89
imp 9744 89
imp 352 9745
imp 9746 89
* 8383 112
s 9748
* 8382 1083
+ 9750 127
* 9749 9751
+ 1083 9752
= 9753 1085
imp 9754 89
all 9755
imp 9756 89
imp 9757 89
imp 1082 9758
imp 9759 89
imp 1092 9760
imp 1076 9761
all 9762
all 9763
imp 9764 89
imp 9747 9765
imp 9766 89
s 903
* 240 127
+ 9769 5
* 9768 9770
+ 127 9771
spec 9733 9772 1783
= 25 347
imp 9774 89
all 9775
imp 9776 89
imp 121 8634
spec 175 5 1783
spec 9778 240 9779
= 128 347
imp 9781 89
all 9782
imp 9783 89
= 25 127
imp 9785 89
all 9786
imp 9787 89
= 113 278
imp 9789 89
all 9790
imp 9791 89
imp 5318 121
imp 9792 9793
= 128 17
imp 9795 89
all 9796
imp 9797 89
imp 108 1196
imp 9798 9799
all 9800
spec 125 5 1783
spec 9801 112 9802
spec 9794 240 9803
mp 9788 9804 1783
* 51 127
+ 9806 1
= 9807 347
imp 9808 89
all 9809
imp 9810 89
= 128 9806
imp 9812 89
all 9813
imp 9814 89
* 51 278
= 3629 9816
imp 9817 89
all 9818
imp 9819 89
+ 9816 1
= 9821 5
imp 9822 89
all 9823
imp 9824 89
imp 9825 5318
imp 9820 9826
= 7752 17
imp 9828 89
all 9829
imp 9830 89
imp 108 7756
imp 9831 9832
all 9833
* 51 112
spec 125 112 1783
spec 9834 9835 9836
spec 9827 240 9837
= 112 9835
imp 8732 5318
spec 110 112 1783
spec 9840 9835 9841
= 1 9806
spec 56 112 1783
refl 9835
law 9845
subst 9843 9835 112 9844 9846
mp 9839 9842 9847
mp 9815 9838 9848
= 128 127
imp 9850 89
all 9851
imp 9852 89
= 311 346
imp 9854 89
all 9855
imp 9856 89
= 311 324
imp 9858 89
all 9859
imp 9860 89
= 9821 1129
imp 9862 89
all 9863
imp 9864 89
imp 5318 9865
imp 9861 9866
= 311 279
imp 9868 89
all 9869
imp 9870 89
* 51 17
+ 9872 1
= 9873 7707
imp 9874 89
all 9875
imp 9876 89
imp 108 9877
imp 9871 9878
all 9879
= 9873 148
imp 9881 89
all 9882
imp 9883 89
imp 108 9884
imp 464 9885
all 9886
all 9887
spec 157 51 1783
spec 9888 168 9889
spec 9880 112 9890
spec 9867 112 9891
spec 822 17 1783
mp 9857 9892 9893
spec 92 112 1783
mp 9853 9894 9895
mp 9811 9849 9896
mp 9784 9805 9897
mp 9777 9780 9898
mp 352 1783 9899
* 1 9770
+ 9901 127
* 9902 241
+ 9903 5
= 9772 9904
spec 9742 9902 1783
s 1039
* 9907 9738
+ 278 9908
* 1 9738
+ 9910 278
* 9911 348
+ 9912 17
= 9909 9913
s 8925
* 5576 387
+ 9916 5
* 9915 9917
+ 387 9918
* 1 9917
+ 9920 387
* 9921 5577
+ 9922 5
= 9919 9923
all 9924
s 8944
* 8382 17
+ 9927 5
* 9926 9928
+ 17 9929
* 1 9928
+ 9931 17
* 9932 8383
+ 9933 5
= 9930 9934
all 9935
all 9936
spec 1037 240 1783
spec 9937 127 9938
spec 9925 5 9939
spec 9914 1 9940
mp 9905 9906 9941
intro 9942
mp 9744 9900 9943
intro 9944
mp 9747 1783 9945
= 8991 9752
imp 9947 89
all 9948
imp 9949 89
* 3001 1
= 9951 5
imp 9952 89
all 9953
imp 9954 89
+ 281 5
= 9956 3007
imp 9957 89
all 9958
imp 9959 89
imp 9960 89
imp 3005 9961
imp 9962 89
imp 9955 9963
imp 3014 9964
+ 9916 112
* 9686 9966
= 169 7494
imp 9968 89
all 9969
imp 9970 89
+ 7499 17
= 341 9972
imp 9973 89
all 9974
imp 9975 89
imp 9976 89
imp 9971 9977
imp 9978 89
* 7494 1
= 9980 5
imp 9981 89
all 9982
imp 9983 89
+ 341 5
= 9985 9972
imp 9986 89
all 9987
imp 9988 89
imp 9989 89
imp 9971 9990
imp 9991 89
imp 9984 9992
imp 9979 9993
all 9994
* 7280 1
= 9996 5
imp 9997 89
all 9998
imp 9999 89
+ 234 5
= 10001 7286
imp 10002 89
all 10003
imp 10004 89
imp 10005 89
imp 7284 10006
imp 10007 89
imp 10000 10008
imp 7293 10009
all 10010
all 10011
= 6540 354
imp 10013 89
all 10014
imp 10015 89
imp 10016 89
imp 352 10017
imp 10018 89
imp 1043 10019
imp 7316 10020
all 10021
all 10022
all 10023
spec 1057 387 1783
spec 10024 278 10025
spec 10012 5 10026
spec 9995 1 10027
spec 9965 9967 10028
mp 1092 10029 1783
= 8991 9749
imp 10031 89
all 10032
imp 10033 89
* 388 1083
s 10035
* 10036 127
s 10037
= 9951 10038
imp 10039 89
all 10040
imp 10041 89
* 10038 5
= 9951 10043
imp 10044 89
all 10045
imp 10046 89
imp 10042 10047
= 9980 17
imp 10049 89
all 10050
imp 10051 89
= 9980 69
imp 10053 89
all 10054
imp 10055 89
imp 10052 10056
all 10057
spec 851 7173 1783
spec 10058 9686 10059
spec 10048 9966 10060
= 7 387
imp 10062 89
all 10063
imp 10064 89
* 7336 1
= 10066 10038
imp 10067 89
all 10068
imp 10069 89
imp 10065 10070
spec 10071 5 1783
mp 1076 10072 1783
mp 10034 10061 10073
mp 9950 10030 10074
intro 10075
intro 10076
gen 10077
gen 10078
mp 9764 9946 10079
intro 10080
mp 9767 9773 10081
intro 10082
mp 9735 1783 10083
intro 10084
gen 10085
mp 9694 9717 10086
intro 10087
dne 10088
intro 10089
intro 10090
intro 10091
gen 10092
gen 10093
gen 10094
gen 10095
mp 1116 9683 10096
intro 10097
mp 352 1783 1783
intro 10099
intro 10100
mp 360 1783 10101
intro 10102
dne 10103
mp 352 1783 10104
mp 358 1783 1783
intro 10106
intro 10107
mp 360 1783 10108
intro 10109
dne 10110
+ 387 17
= 10112 9718
imp 10113 89
all 10114
imp 10115 89
= 8925 17
imp 10117 89
all 10118
+ 1083 112
+ 8388 127
= 10120 10121
imp 10122 89
all 10123
imp 10124 89
* 8 5577
+ 10126 112
= 10112 10127
spec 10123 8 1783
* 18 8383
+ 10130 127
= 8017 10131
* 5 5577
+ 10133 112
= 1 1083
refl 387
law 10136
subst 10135 387 10134 1783 10137
* 17 8383
+ 10139 127
+ 10140 1
= 10141 10131
* 8383 5
= 1 10143
refl 8925
law 10145
subst 10144 8925 17 1783 10146
subst 5965 17 8925 10147 5967
+ 10140 10143
= 10149 1
* 127 278
* 1 10151
* 1 278
* 5 10151
* 5 278
+ 10155 112
+ 10154 10156
+ 5 10157
+ 10153 10158
+ 10152 10159
+ 1 10160
= 1 10131
= 10131 1
+ 10154 10155
+ 5 10164
+ 10153 10165
+ 10152 10166
+ 1 10167
+ 10168 112
* 278 387
* 5 10170
* 5 387
* 17 10170
* 17 387
+ 10173 10174
+ 17 10175
+ 10172 10176
+ 10171 10177
+ 5 10178
+ 10179 127
= 10180 1
+ 10167 112
+ 1 10182
+ 10178 127
+ 5 10184
= 10185 8
= 10184 1
+ 10166 112
+ 10152 10188
+ 10177 127
+ 10171 10190
+ 10171 1
= 10191 10192
= 10190 1
+ 10165 112
+ 10153 10195
+ 10176 127
+ 10172 10197
+ 10172 1
= 10198 10199
= 10197 1
+ 10164 112
+ 5 10202
+ 10175 127
+ 17 10204
= 10205 25
+ 10175 1
+ 10174 1
+ 10173 10208
= 10207 10209
* 387 1083
* 112 10211
+ 10212 5
+ 10213 1
+ 10212 8
= 10214 10215
all 10216
spec 23 10154 1783
spec 10217 10155 10218
spec 10210 112 10219
refl 10203
law 10221
subst 10206 10202 10157 10220 10222
+ 10176 1
+ 17 10207
= 10224 10225
+ 112 8
= 159 10227
all 10228
spec 23 5 1783
spec 10229 10164 10230
spec 10226 112 10231
subst 10201 10203 10158 10223 10232
refl 10196
law 10234
subst 10200 10195 10158 10233 10235
+ 10177 1
+ 10172 10224
= 10237 10238
* 17 1083
+ 10240 5
+ 10241 1
+ 10240 8
= 10242 10243
all 10244
spec 23 10153 1783
spec 10245 10165 10246
spec 10239 112 10247
subst 10194 10196 10159 10236 10248
refl 10189
law 10250
subst 10193 10188 10159 10249 10251
+ 10178 1
+ 10171 10237
= 10253 10254
* 17 10211
+ 10256 5
+ 10257 1
+ 10256 8
= 10258 10259
all 10260
spec 23 10152 1783
spec 10261 10166 10262
spec 10255 112 10263
subst 10187 10189 10160 10252 10264
refl 10183
law 10266
subst 10186 10182 10160 10265 10267
+ 10179 1
+ 5 10253
= 10269 10270
spec 23 1 1783
spec 22 10167 10272
spec 10271 112 10273
subst 10181 10183 10161 10268 10274
= 10131 9088
= 10130 1
+ 10151 278
+ 51 10278
* 13 10279
+ 5 17
+ 10170 387
+ 51 10282
* 10281 10283
= 10284 1
+ 10152 10153
+ 1 10286
+ 10287 10165
+ 10171 10172
+ 5 10289
+ 10290 10176
= 10291 1
+ 10286 10165
+ 1 10293
+ 10289 10176
+ 5 10295
= 10296 8
+ 10289 1
+ 10171 10199
= 10298 10299
spec 10261 10153 10262
spec 10300 10165 10301
refl 10294
law 10303
subst 10297 10293 10167 10302 10304
+ 10290 1
+ 5 10298
= 10306 10307
spec 22 10286 10272
spec 10308 10165 10309
subst 10292 10294 10168 10305 10310
* 1 10279
* 5 10279
+ 10312 10313
* 5 10283
* 17 10283
+ 10315 10316
= 10317 1
+ 10287 10313
+ 10290 10316
= 10320 10306
= 10316 1
* 5 51
* 5 10278
+ 10323 10324
* 17 51
* 17 10282
+ 10326 10327
= 10328 1
+ 5 10324
+ 17 10327
= 10331 25
+ 10170 1
* 17 10333
+ 10173 70
= 10334 10335
* 112 8
+ 148 840
= 10337 10338
all 10339
spec 74 5 1783
spec 10340 10151 10341
spec 10336 278 10342
refl 10330
law 10344
subst 10332 10324 10164 10343 10345
+ 1 10327
= 10328 10347
spec 53 5 1783
refl 10325
law 10350
subst 10348 10323 5 10349 10351
subst 10329 10330 10165 10346 10352
* 17 311
+ 10326 70
= 10354 10355
spec 10340 51 10341
spec 10356 10278 10357
subst 10322 10325 10165 10353 10358
refl 10319
law 10360
subst 10321 10313 10165 10359 10361
+ 1 10316
= 10317 10363
= 10315 1
* 1 10278
+ 52 10366
* 5 10282
+ 10323 10368
= 10369 1
+ 1 10366
+ 5 10368
= 10372 8
* 5 10333
+ 10171 59
= 10374 10375
spec 74 1 1783
spec 73 10151 10377
spec 10376 278 10378
refl 10371
law 10380
subst 10373 10366 10286 10379 10381
+ 1 10368
= 10369 10383
spec 53 1 1783
refl 10367
law 10386
subst 10384 52 1 10385 10387
subst 10370 10371 10287 10382 10388
* 5 311
+ 10323 59
= 10390 10391
spec 73 51 10377
spec 10392 10278 10393
subst 10365 10367 10287 10389 10394
refl 10314
law 10396
subst 10364 10312 10287 10395 10397
subst 10318 10319 10288 10362 10398
* 10281 1
+ 59 70
= 10400 10401
spec 80 1 1783
spec 79 5 10403
spec 10402 10279 10404
subst 10285 10314 10288 10399 10405
subst 10285 10288 10168 10311 10406
* 13 5577
* 10281 8383
= 10409 10400
= 8383 1
+ 10278 51
+ 10282 51
= 10413 1
+ 51 278
+ 10151 10415
+ 10170 311
+ 51 10333
= 10417 10418
+ 10211 8
+ 10211 1
+ 5 10421
= 10420 10422
all 10423
spec 34 10151 1783
spec 10424 51 10425
spec 10419 278 10426
+ 278 51
+ 10151 10428
+ 387 51
+ 10170 10430
= 10431 10333
+ 1 387
= 7752 10433
spec 15 278 1783
spec 10434 51 10435
refl 10429
law 10437
subst 10432 10428 10415 10436 10438
+ 10282 1
+ 10170 7752
= 10440 10441
+ 10211 5
+ 10443 1
= 10444 10420
all 10445
spec 23 10151 1783
spec 10446 278 10447
spec 10442 51 10448
subst 10414 10429 10416 10439 10449
subst 10414 10416 10279 10427 10450
s 10278
= 1 10413
+ 10278 0
s 10454
+ 10282 0
s 10456
= 10457 193
add0 10278
law 10459
refl 10455
law 10461
subst 10458 10454 10278 10460 10462
addS 10278 0
law 10464
subst 10414 10455 10452 10463 10465
refl 10412
law 10467
subst 10453 10412 10452 10466 10468
= 8383 193
= 8382 1
+ 51 127
* 10472 278
* 10415 387
= 10474 1
+ 278 10151
spec 10434 10151 10435
+ 9816 10151
* 51 387
+ 10479 10170
+ 1 10170
= 10480 10481
spec 56 278 1783
refl 10478
law 10484
subst 10482 9816 278 10483 10485
* 10415 1
* 278 1
+ 55 10488
= 10487 10489
+ 51 5
* 10491 1
+ 55 59
= 10492 10493
all 10494
spec 80 51 1783
spec 10495 127 10496
spec 10490 278 10497
subst 10475 10478 10476 10486 10498
subst 10475 10476 10278 10477 10499
* 1 387
= 8382 10501
= 279 1
+ 127 51
= 3629 9092
spec 15 127 1783
spec 10505 51 10506
= 1 10428
= 10428 1
+ 127 0
s 10510
+ 278 0
s 10512
= 10513 193
add0 127
law 10515
refl 10511
law 10517
subst 10514 10510 127 10516 10518
addS 127 0
law 10520
subst 10509 10511 324 10519 10521
refl 10504
law 10523
subst 10508 10504 324 10522 10524
subst 10503 10504 10472 10507 10525
refl 5576
law 10527
subst 10502 324 10472 10526 10528
subst 10471 10473 10278 10500 10529
refl 5577
law 10531
subst 10470 5576 10278 10530 10532
subst 10411 10452 10412 10469 10533
subst 10411 10412 10279 10451 10534
refl 10408
law 10536
subst 10410 5577 10279 10535 10537
= 10130 8388
spec 9665 1 9666
refl 10126
law 10541
subst 10539 8 13 10540 10542
subst 10277 10408 10280 10538 10543
subst 10277 10280 10168 10407 10544
refl 10127
law 10546
subst 10276 10126 10168 10545 10547
subst 10163 10169 10161 10275 10548
subst 10162 10127 10161 10549 10547
+ 10158 10287
+ 10174 127
+ 10173 10552
+ 17 10553
+ 10554 10290
= 10555 1
+ 10153 10157
+ 10152 10557
+ 1 10558
+ 5 10559
+ 10172 10553
+ 10171 10561
+ 5 10562
+ 17 10563
= 10564 1
+ 5 10558
+ 1 10566
+ 17 10562
+ 5 10568
= 10569 8
= 10568 1
+ 5 10557
+ 10152 10572
+ 17 10561
+ 10171 10574
= 10575 10192
+ 17 10199
+ 10172 25
= 10577 10578
+ 5 113
= 10227 10580
all 10581
spec 34 5 1783
spec 10582 10153 10583
spec 10579 10157 10584
refl 10573
law 10586
subst 10576 10572 10159 10585 10587
+ 17 10192
+ 10171 25
= 10589 10590
spec 10582 10152 10583
spec 10591 10557 10592
subst 10571 10573 10160 10588 10593
refl 10567
law 10595
subst 10570 10566 10160 10594 10596
spec 10582 1 10583
spec 32 10558 10598
subst 10565 10567 10161 10597 10599
+ 10157 10287
+ 5 10601
+ 10553 10290
+ 17 10603
= 10604 25
= 10603 1
+ 10153 10156
+ 10152 10607
+ 1 10608
+ 10154 10609
+ 10172 10552
+ 10171 10611
+ 5 10612
+ 10173 10613
= 10614 1
+ 10154 10608
+ 1 10616
+ 10173 10612
+ 5 10618
= 10619 8
= 10618 1
+ 10154 10607
+ 10152 10622
+ 10173 10611
+ 10171 10624
= 10625 10192
+ 10173 10199
+ 10173 1
+ 10172 10628
= 10627 10629
+ 10212 1
+ 5 10631
= 10215 10632
all 10633
spec 34 10154 1783
spec 10634 10153 10635
spec 10630 10156 10636
refl 10623
law 10638
subst 10626 10622 10557 10637 10639
+ 10173 10192
+ 10171 10628
= 10641 10642
spec 10634 10152 10635
spec 10643 10607 10644
subst 10621 10623 10558 10640 10645
refl 10617
law 10647
subst 10620 10616 10558 10646 10648
+ 10173 8
+ 5 10628
= 10650 10651
spec 10634 1 10635
spec 10652 10608 10653
subst 10615 10617 10559 10649 10654
+ 10156 10287
+ 10154 10656
+ 10552 10290
+ 10173 10658
= 10659 10628
= 10658 1
+ 10153 112
+ 10152 10662
+ 1 10663
+ 10155 10664
+ 10172 127
+ 10171 10666
+ 5 10667
+ 10174 10668
= 10669 1
+ 10155 10663
+ 1 10671
+ 10174 10667
+ 5 10673
= 10674 8
= 10673 1
+ 10155 10662
+ 10152 10677
+ 10174 10666
+ 10171 10679
= 10680 10192
+ 10174 10199
+ 10172 10208
= 10682 10683
* 112 1083
+ 10685 8
+ 10685 1
+ 5 10687
= 10686 10688
all 10689
spec 34 10155 1783
spec 10690 10153 10691
spec 10684 112 10692
refl 10678
law 10694
subst 10681 10677 10607 10693 10695
+ 10174 10192
+ 10171 10208
= 10697 10698
spec 10690 10152 10691
spec 10699 10662 10700
subst 10676 10678 10608 10696 10701
refl 10672
law 10703
subst 10675 10671 10608 10702 10704
+ 10174 8
+ 5 10208
= 10706 10707
spec 10690 1 10691
spec 10708 10663 10709
subst 10670 10672 10609 10705 10710
+ 112 10287
+ 10155 10712
+ 127 10290
+ 10174 10714
= 10715 10208
= 10714 1
+ 112 10286
+ 1 10718
+ 127 10289
+ 5 10720
= 10721 8
= 10720 1
+ 112 10153
+ 10152 10724
+ 127 10172
+ 10171 10726
= 10727 10192
= 128 9088
spec 15 112 1783
spec 10729 10153 10730
refl 10725
law 10732
subst 10728 10724 10662 10731 10733
+ 127 10192
+ 10171 128
= 10735 10736
+ 278 8
+ 5 3629
= 10738 10739
all 10740
spec 34 112 1783
spec 10741 10152 10742
spec 10737 10153 10743
subst 10723 10725 10663 10734 10744
refl 10719
law 10746
subst 10722 10718 10663 10745 10747
+ 127 8
+ 5 128
= 10749 10750
spec 10741 1 10742
spec 10751 10286 10752
subst 10717 10719 10664 10748 10753
refl 10713
law 10755
subst 10716 10712 10664 10754 10756
+ 10552 1
+ 10174 128
= 10758 10759
+ 10685 5
+ 10761 1
= 10762 10686
all 10763
spec 23 10155 1783
spec 10764 112 10765
spec 10760 10287 10766
subst 10661 10713 10665 10757 10767
subst 10661 10665 10609 10711 10768
refl 10657
law 10770
subst 10660 10656 10609 10769 10771
+ 10553 1
+ 10173 10758
= 10773 10774
spec 10217 10156 10218
spec 10775 10287 10776
subst 10606 10657 10610 10772 10777
subst 10606 10610 10559 10655 10778
refl 10602
law 10780
subst 10605 10601 10559 10779 10781
+ 10554 1
+ 17 10773
= 10783 10784
spec 10229 10157 10230
spec 10785 10287 10786
subst 10556 10602 10560 10782 10787
subst 10556 10560 10161 10600 10788
+ 10158 8925
+ 10554 10143
= 10791 10783
= 10143 1
* 10279 1
* 10283 5
= 10795 1
* 10278 1
+ 55 10797
* 10282 5
+ 219 10799
= 10800 1
+ 1 10797
+ 5 10799
= 10803 8
= 10799 1
* 10151 1
+ 10806 10488
* 10170 5
* 387 5
+ 10808 10809
= 10810 1
+ 10152 10488
+ 10171 10809
= 10813 10192
* 387 1
= 10815 10501
spec 66 278 1783
spec 10816 1 10817
refl 10812
law 10819
subst 10814 10488 10153 10818 10820
+ 1 10809
= 10810 10822
= 10808 1
* 127 10153
* 278 10172
= 10826 1
* 1 127
* 10828 278
* 10155 1
* 5 10488
= 10830 10831
spec 86 1 1783
spec 85 127 10833
spec 10832 278 10834
* 127 1
* 10836 278
* 278 5
* 10838 387
= 10839 10501
= 10488 10153
spec 66 127 1783
spec 10841 1 10842
refl 10837
law 10844
subst 10840 10836 10828 10843 10845
= 1 10839
* 10838 1
* 278 59
= 10848 10849
* 10809 1
* 387 59
= 10851 10852
all 10853
spec 86 127 1783
spec 10854 1 10855
spec 10850 278 10856
subst 10847 10837 10825 10857 10845
subst 10827 10837 10829 10846 10858
subst 10827 10829 10152 10835 10859
* 127 10488
* 278 10809
= 10862 10488
refl 10861
law 10864
subst 10863 10488 10153 10818 10865
* 10170 1
* 278 10815
= 10867 10868
spec 10854 278 10855
spec 10869 1 10870
subst 10824 10861 10825 10866 10871
subst 10824 10825 10152 10860 10872
refl 10807
law 10874
subst 10823 10806 10152 10873 10875
subst 10811 10812 10286 10821 10876
* 10282 1
+ 10867 10815
= 10878 10879
* 10443 1
* 10211 1
+ 10882 59
= 10881 10883
all 10884
spec 80 10151 1783
spec 10885 278 10886
spec 10880 1 10887
subst 10805 10807 10286 10877 10888
refl 10802
law 10890
subst 10804 10797 10286 10889 10891
+ 1 10799
= 10800 10893
spec 56 1 1783
refl 10798
law 10896
subst 10894 55 1 10895 10897
subst 10801 10802 10287 10892 10898
* 10283 1
+ 55 10878
= 10900 10901
spec 10495 10278 10496
spec 10902 1 10903
subst 10796 10798 10287 10899 10904
= 10143 64
subst 10906 5577 10279 10535 10146
subst 10793 10794 10287 10905 10907
refl 10790
law 10909
subst 10792 8925 10287 10908 10910
+ 1 10143
= 10149 10912
= 10140 1
= 10140 9088
= 10139 1
= 10139 70
refl 10133
law 10918
subst 10917 5577 10279 10535 10919
subst 10916 10313 10165 10359 10920
refl 10134
law 10922
subst 10915 10133 10165 10921 10923
subst 10914 10195 10158 10233 10924
+ 10134 8925
refl 10926
law 10927
subst 10913 10134 10158 10925 10928
subst 10150 10790 10551 10911 10929
subst 10150 10551 10161 10789 10930
subst 10150 10161 10127 10550 10931
subst 10142 8925 17 10148 10932
subst 10132 10134 387 10138 10933
mp 10128 10129 10934
intro 10935
mp 10125 1783 10936
intro 10937
gen 10938
mp 10119 1783 10939
intro 10940
dne 10941
mp 10116 1783 10942
intro 10943
gen 10944
mp 357 10111 10945
intro 10946
dne 10947
mp 1048 10105 10948
intro 10949
intro 10950
intro 10951
gen 10952
gen 10953
gen 10954
gen 10955
gen 10956
mp 1058 10098 10957
intro 10958
* 127 112
+ 10960 17
* 1226 10961
+ 112 10962
= 10963 1
* 5 112
* 1 10965
* 17 112
* 1 10967
* 112 112
* 17 10969
* 1 10970
+ 17 10967
+ 5 10972
+ 10971 10973
+ 10968 10974
+ 10966 10975
+ 64 10976
* 5 10961
+ 10978 112
* 10979 324
+ 10980 17
= 1 10981
= 10981 1
+ 10971 10972
+ 10968 10984
+ 10966 10985
+ 64 10986
+ 10987 5
* 5 17
* 17 127
* 5 10990
* 112 127
* 5 10992
* 127 127
* 112 10994
* 5 10995
+ 112 10992
+ 10996 10997
+ 10993 10998
+ 10991 10999
+ 10989 11000
+ 11001 17
= 11002 1
+ 10986 5
+ 64 11004
+ 11000 17
+ 10989 11006
+ 10989 1
= 11007 11008
= 11006 1
+ 10985 5
+ 10966 11011
+ 10999 17
+ 10991 11013
+ 10991 1
= 11014 11015
= 11013 1
+ 10984 5
+ 10968 11018
+ 10998 17
+ 10993 11020
+ 10993 1
= 11021 11022
= 11020 1
+ 10972 5
+ 10971 11025
+ 10997 17
+ 10996 11027
+ 10996 1
= 11028 11029
= 11027 1
+ 5 10967
+ 17 11032
+ 17 113
= 784 11034
all 10751
spec 34 17 1783
spec 11036 5 11037
spec 11035 10967 11038
+ 10967 5
+ 17 11040
+ 10992 17
+ 112 11042
= 11043 113
+ 10992 1
+ 1 10992
= 11045 11046
spec 15 10967 1783
spec 11047 5 11048
refl 11041
law 11050
subst 11044 11040 11032 11049 11051
+ 10997 1
+ 112 11045
= 11053 11054
+ 783 1
= 11056 10749
all 11057
spec 23 17 1783
spec 11058 10967 11059
spec 11055 5 11060
subst 11031 11041 11033 11052 11061
subst 11031 11033 10973 11039 11062
refl 11026
law 11064
subst 11030 11025 10973 11063 11065
+ 10998 1
+ 10996 11053
= 11067 11068
* 278 278
* 127 11070
* 17 11071
+ 11072 5
+ 11073 1
+ 11072 8
= 11074 11075
all 11076
spec 23 10971 1783
spec 11077 10972 11078
spec 11069 5 11079
subst 11024 11026 10974 11066 11080
refl 11019
law 11082
subst 11023 11018 10974 11081 11083
+ 10999 1
+ 10993 11067
= 11085 11086
* 17 10151
+ 11088 5
+ 11089 1
+ 11088 8
= 11090 11091
all 11092
spec 23 10968 1783
spec 11093 10984 11094
spec 11087 5 11095
subst 11017 11019 10975 11084 11096
refl 11012
law 11098
subst 11016 11011 10975 11097 11099
+ 11000 1
+ 10991 11085
= 11101 11102
* 112 278
* 17 11104
+ 11105 5
+ 11106 1
+ 11105 8
= 11107 11108
all 11109
spec 23 10966 1783
spec 11110 10985 11111
spec 11103 5 11112
subst 11010 11012 10976 11100 11113
refl 11005
law 11115
subst 11009 11004 10976 11114 11116
+ 11001 1
+ 10989 11101
= 11118 11119
+ 11040 1
+ 10967 8
= 11121 11122
all 11123
spec 23 64 1783
spec 11124 10986 11125
spec 11120 5 11126
subst 11003 11005 10977 11117 11127
= 10981 42
= 10980 1
+ 10968 17
+ 64 11131
+ 51 112
* 11132 11133
+ 10993 112
+ 10989 11135
* 11136 10472
= 11137 1
+ 64 10966
+ 11139 10985
+ 10989 10991
+ 11141 1
+ 10989 11015
= 11142 11143
spec 11124 10966 11125
spec 11144 10985 11145
* 64 11133
* 11131 11133
+ 11147 11148
* 10989 10472
* 11135 10472
+ 11150 11151
= 11152 1
+ 11139 11148
+ 11141 11151
= 11155 11142
= 11151 1
+ 10968 10971
+ 11158 10972
+ 10993 10996
+ 11160 1
+ 10993 11029
= 11161 11162
spec 11093 10971 11094
spec 11163 10972 11164
* 10968 11133
* 17 11133
+ 11166 11167
* 10993 10472
* 112 10472
+ 11169 11170
= 11171 1
+ 11158 11167
+ 11160 11170
= 11174 11161
= 11170 1
+ 10326 10967
* 112 51
+ 11178 10992
= 11179 11046
spec 53 17 1783
refl 11177
law 11182
subst 11180 10326 17 11181 11183
* 112 311
+ 11178 840
= 11185 11186
* 127 8
* 127 5
+ 11189 10836
= 11188 11190
all 11191
spec 74 17 1783
spec 11192 51 11193
spec 11187 112 11194
subst 11176 11177 10972 11184 11195
refl 11173
law 11197
subst 11175 11167 10972 11196 11198
+ 1 11170
= 11171 11200
= 11169 1
* 10968 51
* 10968 112
+ 11203 11204
* 10993 51
* 10993 127
+ 11206 11207
= 11208 1
+ 10968 11204
+ 10993 11207
= 11211 11022
= 11207 1
* 10967 112
* 1 11214
* 10992 127
* 5 11216
= 11217 59
* 10992 1
* 112 10836
= 11219 11220
* 11189 1
* 127 59
= 11222 11223
all 11224
spec 86 17 1783
spec 11225 112 11226
spec 11221 112 11227
refl 11215
law 11229
subst 11218 11214 10970 11228 11230
* 10993 1
* 5 11219
= 11232 11233
spec 85 10967 10833
spec 11234 112 11235
subst 11213 11215 10971 11231 11236
refl 11210
law 11238
subst 11212 11204 10971 11237 11239
+ 1 11207
= 11208 11241
spec 53 10968 1783
refl 11205
law 11244
subst 11242 11203 10968 11243 11245
subst 11209 11210 11158 11240 11246
* 10993 311
+ 11206 11232
= 11248 11249
* 11088 8
* 11088 5
* 11088 1
+ 11252 11253
= 11251 11254
all 11255
spec 74 10968 1783
spec 11256 51 11257
spec 11250 112 11258
subst 11202 11205 11158 11247 11259
refl 11168
law 11261
subst 11201 11166 11158 11260 11262
subst 11172 11173 11159 11199 11263
* 11135 1
+ 11232 840
= 11265 11266
* 11089 1
+ 11253 59
= 11268 11269
all 11270
spec 80 10968 1783
spec 11271 17 11272
spec 11267 11133 11273
subst 11157 11168 11159 11264 11274
subst 11157 11159 10985 11165 11275
refl 11154
law 11277
subst 11156 11148 10985 11276 11278
+ 1 11151
= 11152 11280
= 11150 1
* 64 51
* 64 112
+ 11283 11284
* 10989 51
* 10989 127
+ 11286 11287
= 11288 1
+ 64 11284
+ 10989 11287
= 11291 11008
* 10989 1
* 5 70
= 11293 11294
spec 85 5 10833
spec 11295 112 11296
refl 11290
law 11298
subst 11292 11284 10966 11297 11299
+ 1 11287
= 11288 11301
spec 53 64 1783
refl 11285
law 11304
subst 11302 11283 64 11303 11305
subst 11289 11290 11139 11300 11306
* 10989 311
+ 11286 11293
= 11308 11309
* 10967 8
* 10967 5
* 10967 1
+ 11312 11313
= 11311 11314
all 11315
spec 74 64 1783
spec 11316 51 11317
spec 11310 112 11318
subst 11282 11285 11139 11307 11319
refl 11149
law 11321
subst 11281 11147 11139 11320 11322
subst 11153 11154 11140 11279 11323
* 11136 1
+ 11293 11265
= 11325 11326
* 11040 1
+ 11313 59
= 11328 11329
all 11330
spec 80 64 1783
spec 11331 11131 11332
spec 11327 11133 11333
subst 11138 11149 11140 11324 11334
subst 11138 11140 10987 11146 11335
* 11132 346
* 11136 324
= 11338 11325
= 324 1
+ 112 51
spec 10729 51 10730
= 1 10504
= 10504 1
+ 112 0
s 11345
= 10511 193
add0 112
law 11348
refl 11346
law 11350
subst 11347 11345 112 11349 11351
addS 112 0
law 11353
subst 11344 11346 346 11352 11354
refl 11341
law 11356
subst 11343 11341 346 11355 11357
subst 11340 11341 11133 11342 11358
refl 11337
law 11360
subst 11339 346 11133 11359 11361
* 1 324
= 10980 11363
= 10979 1
+ 64 10968
+ 11366 17
+ 10989 10993
+ 11368 1
+ 10989 11022
= 11369 11370
spec 11124 10968 11125
spec 11371 17 11372
= 10979 8017
= 10978 1
* 1 11032
* 5 25
+ 10989 59
= 11377 11378
spec 73 5 10377
spec 11379 10967 11380
= 10978 59
= 10961 1
= 10961 42
= 10836 10828
spec 66 112 1783
spec 11385 17 11386
refl 1027
law 11388
subst 11384 469 10967 11387 11389
subst 11383 11040 11032 11049 11390
refl 1030
law 11392
subst 11382 1027 11032 11391 11393
subst 11375 11376 11366 11381 11394
refl 1031
law 11396
subst 11374 1030 11366 11395 11397
subst 11365 11367 11132 11373 11398
refl 1032
law 11400
subst 11364 1031 11132 11399 11401
subst 11130 11337 11134 11362 11402
subst 11130 11134 10987 11336 11403
refl 1033
law 11405
subst 11129 1032 10987 11404 11406
subst 10983 10988 10977 11128 11407
subst 10982 1033 10977 11408 11406
+ 10971 11032
+ 10968 11410
+ 10966 11411
+ 64 11412
+ 17 11413
+ 17 10992
+ 10996 11415
+ 10993 11416
+ 10991 11417
+ 10989 11418
+ 112 11419
= 11420 1
+ 17 11412
+ 64 11422
+ 112 11418
+ 10989 11424
= 11425 11008
= 11424 1
+ 17 11411
+ 10966 11428
+ 112 11417
+ 10991 11430
= 11431 11015
= 11430 1
+ 17 11410
+ 10968 11434
+ 112 11416
+ 10993 11436
= 11437 11022
= 11436 1
+ 10971 11033
+ 112 11415
+ 10996 11441
= 11442 11029
refl 11440
law 11444
subst 11443 11033 10973 11039 11445
+ 112 11029
+ 10996 113
= 11447 11448
spec 11036 10971 11037
spec 11449 11032 11450
subst 11439 11440 10974 11446 11451
refl 11435
law 11453
subst 11438 11434 10974 11452 11454
+ 112 11022
+ 10993 113
= 11456 11457
spec 11036 10968 11037
spec 11458 11410 11459
subst 11433 11435 10975 11455 11460
refl 11429
law 11462
subst 11432 11428 10975 11461 11463
+ 112 11015
+ 10991 113
= 11465 11466
spec 11036 10966 11037
spec 11467 11411 11468
subst 11427 11429 10976 11464 11469
refl 11423
law 11471
subst 11426 11422 10976 11470 11472
+ 112 11008
+ 10989 113
= 11474 11475
spec 11036 64 11037
spec 11476 11412 11477
subst 11421 11423 10977 11473 11478
= 10963 113
= 10962 1
* 1 112
+ 1 11482
+ 51 11483
* 11484 11032
* 5 127
+ 5 11486
+ 51 11487
* 11488 11415
= 11489 1
+ 10966 11158
+ 64 11491
+ 11032 11492
+ 10991 11160
+ 10989 11494
+ 11415 11495
= 11496 1
+ 10971 10967
+ 10968 11498
+ 10966 11499
+ 64 11500
+ 5 11501
+ 10996 10992
+ 10993 11503
+ 10991 11504
+ 10989 11505
+ 17 11506
= 11507 1
+ 5 11500
+ 64 11509
+ 17 11505
+ 10989 11511
= 11512 11008
= 11511 1
+ 5 11499
+ 10966 11515
+ 17 11504
+ 10991 11517
= 11518 11015
= 11517 1
+ 5 11498
+ 10968 11521
+ 17 11503
+ 10993 11523
= 11524 11022
+ 17 11029
+ 10996 25
= 11526 11527
spec 10582 10971 10583
spec 11528 10967 11529
refl 11522
law 11531
subst 11525 11521 11410 11530 11532
+ 17 11022
+ 10993 25
= 11534 11535
spec 10582 10968 10583
spec 11536 11498 11537
subst 11520 11522 11411 11533 11538
refl 11516
law 11540
subst 11519 11515 11411 11539 11541
+ 17 11015
+ 10991 25
= 11543 11544
spec 10582 10966 10583
spec 11545 11499 11546
subst 11514 11516 11412 11542 11547
refl 11510
law 11549
subst 11513 11509 11412 11548 11550
+ 17 11008
+ 10989 25
= 11552 11553
spec 10582 64 10583
spec 11554 11500 11555
subst 11508 11510 11413 11551 11556
+ 10967 11492
+ 5 11558
+ 10992 11495
+ 17 11560
= 11561 25
= 11560 1
+ 10967 11491
+ 64 11564
+ 10992 11494
+ 10989 11566
= 11567 11008
= 11566 1
+ 10967 11158
+ 10966 11570
+ 10992 11160
+ 10991 11572
= 11573 11015
= 11572 1
+ 10967 10971
+ 10968 11576
+ 10992 10996
+ 10993 11578
= 11579 11022
spec 11047 10971 11048
refl 11577
law 11582
subst 11580 11576 11498 11581 11583
+ 10992 11022
+ 10993 11045
= 11585 11586
+ 10151 8
+ 10151 1
+ 5 11589
= 11588 11590
all 11591
spec 34 10967 1783
spec 11592 10968 11593
spec 11587 10971 11594
subst 11575 11577 11499 11584 11595
refl 11571
law 11597
subst 11574 11570 11499 11596 11598
+ 10992 11015
+ 10991 11045
= 11600 11601
spec 11592 10966 11593
spec 11602 11158 11603
subst 11569 11571 11500 11599 11604
refl 11565
law 11606
subst 11568 11564 11500 11605 11607
+ 10992 11008
+ 10989 11045
= 11609 11610
spec 11592 64 11593
spec 11611 11491 11612
subst 11563 11565 11501 11608 11613
refl 11559
law 11615
subst 11562 11558 11501 11614 11616
+ 11415 1
+ 17 11045
= 11618 11619
spec 10229 10967 10230
spec 11620 11492 11621
subst 11497 11559 11502 11617 11622
subst 11497 11502 11413 11557 11623
* 51 11032
* 11483 11032
+ 11625 11626
* 51 11415
* 11487 11415
+ 11628 11629
= 11630 1
+ 11032 11626
+ 11415 11629
= 11633 11618
= 11629 1
+ 10966 10971
+ 11366 11636
+ 10991 10996
+ 11368 11638
= 11639 1
+ 10968 11636
+ 64 11641
+ 10993 11638
+ 10989 11643
= 11644 11008
+ 10993 11015
+ 10991 11022
= 11646 11647
+ 11088 1
+ 5 11649
= 11091 11650
all 11651
spec 34 10968 1783
spec 11652 10966 11653
spec 11648 10971 11654
refl 11642
law 11656
subst 11645 11641 11491 11655 11657
spec 11371 11636 11372
subst 11640 11642 11492 11658 11659
* 11482 11032
+ 11376 11661
* 5 11415
* 11486 11415
+ 11663 11664
= 11665 1
+ 11366 11661
+ 11368 11664
= 11668 11369
= 11664 1
* 11482 5
* 11482 10967
+ 11671 11672
* 11486 17
* 11486 10992
+ 11674 11675
= 11676 1
+ 10966 11672
+ 10991 11675
= 11679 11015
= 11675 1
* 112 10967
* 1 11682
* 127 10992
* 5 11684
= 11685 59
= 11684 1
* 469 112
* 10960 127
= 11689 10828
refl 11688
law 11691
subst 11690 469 10967 11387 11692
= 1 11689
* 10960 1
* 127 840
= 11695 11696
all 10850
spec 86 112 1783
spec 11698 17 11699
spec 11697 112 11700
subst 11694 11688 11682 11701 11692
subst 11687 11688 11214 11693 11702
subst 11687 11214 10970 11228 11703
refl 11683
law 11705
subst 11686 11682 10970 11704 11706
* 11486 1
* 5 10836
= 11708 11709
spec 85 112 10833
spec 11710 10967 11711
subst 11681 11683 10971 11707 11712
refl 11678
law 11714
subst 11680 11672 10971 11713 11715
+ 1 11675
= 11676 11717
= 11674 1
* 1 148
* 5 146
= 11721 59
spec 11385 5 11386
refl 11720
law 11724
subst 11722 148 10965 11723 11725
spec 11710 5 11711
subst 11719 11720 10966 11726 11727
refl 11673
law 11729
subst 11718 11671 10966 11728 11730
subst 11677 11678 11636 11716 11731
* 11486 25
+ 11674 11708
= 11733 11734
* 17 278
* 11736 8
* 11736 5
* 11736 1
+ 11738 11739
= 11737 11740
all 11741
spec 74 11482 1783
spec 11742 5 11743
spec 11735 10967 11744
subst 11670 11673 11636 11732 11745
refl 11667
law 11747
subst 11669 11661 11636 11746 11748
+ 1 11664
= 11665 11750
refl 11662
law 11752
subst 11751 11376 11366 11381 11753
subst 11666 11667 11637 11749 11754
* 11487 1
+ 59 11708
= 11756 11757
spec 79 11482 10403
spec 11758 11032 11759
subst 11635 11662 11637 11755 11760
subst 11635 11637 11492 11660 11761
refl 11632
law 11763
subst 11634 11626 11492 11762 11764
+ 1 11629
= 11630 11766
= 11628 1
* 51 10967
+ 219 11769
* 51 10992
+ 9872 11771
= 11772 1
+ 5 11769
+ 17 11771
= 11775 25
spec 56 10967 1783
refl 11774
law 11778
subst 11776 11769 10967 11777 11779
+ 1 11771
= 11772 11781
spec 56 5 1783
refl 11770
law 11784
subst 11782 219 5 11783 11785
subst 11773 11774 11032 11780 11786
* 51 25
+ 9872 55
= 11788 11789
* 51 8
+ 219 55
= 11791 11792
all 11793
spec 74 51 1783
spec 11794 5 11795
spec 11790 10967 11796
subst 11768 11770 11032 11787 11797
refl 11627
law 11799
subst 11767 11625 11032 11798 11800
subst 11631 11632 11493 11765 11801
* 11488 1
+ 55 11756
= 11803 11804
spec 10495 11483 10496
spec 11805 11032 11806
subst 11490 11627 11493 11802 11807
subst 11490 11493 11413 11624 11808
* 11484 1027
* 11488 10961
= 11811 11803
refl 11810
law 11813
subst 11812 1027 11032 11391 11814
* 1 10961
= 10962 11816
= 1226 1
+ 11483 51
+ 11487 51
= 11820 1
+ 51 11482
+ 1 11822
+ 5 311
+ 51 8
= 11824 11825
spec 34 1 1783
spec 33 51 11827
spec 11826 11482 11828
+ 11482 51
+ 1 11830
+ 11486 51
+ 5 11832
= 11833 8
+ 11486 1
+ 1 11486
= 11835 11836
spec 15 11482 1783
spec 11837 51 11838
refl 11831
law 11840
subst 11834 11830 11822 11839 11841
+ 11487 1
+ 5 11835
= 11843 11844
spec 22 11482 10272
spec 11845 51 11846
subst 11821 11831 11823 11842 11847
subst 11821 11823 11484 11829 11848
s 11483
= 1 11820
+ 11483 0
s 11852
+ 11487 0
s 11854
= 11855 193
add0 11483
law 11857
refl 11853
law 11859
subst 11856 11852 11483 11858 11860
addS 11483 0
law 11862
subst 11821 11853 11850 11861 11863
refl 11819
law 11865
subst 11851 11819 11850 11864 11866
= 1226 193
= 1129 1
* 11133 1
* 10472 5
= 11871 1
+ 55 840
+ 219 11189
= 11874 1
+ 1 840
+ 5 11189
= 11877 8
spec 11385 1 11386
refl 11876
law 11880
subst 11878 840 11482 11879 11881
+ 1 11189
= 11874 11883
refl 11873
law 11885
subst 11884 55 1 10895 11886
subst 11875 11876 11483 11882 11887
* 10472 1
+ 55 10836
= 11889 11890
spec 10495 112 10496
spec 11891 1 11892
subst 11872 11873 11483 11888 11893
= 1129 64
refl 889
law 11896
subst 11895 346 11133 11359 11897
subst 11869 11870 11483 11894 11898
refl 1026
law 11900
subst 11868 889 11483 11899 11901
subst 11818 11850 11819 11867 11902
subst 11818 11819 11484 11849 11903
refl 1028
law 11905
subst 11817 1026 11484 11904 11906
subst 11481 11810 11485 11815 11907
subst 11481 11485 11413 11809 11908
refl 1029
law 11910
subst 11480 1028 11413 11909 11911
subst 10964 11414 10977 11479 11912
subst 10964 10977 1033 11409 11913
gen 11914
gen 11915
gen 11916
gen 11917
mp 1038 10959 11918
intro 11919
imp 1007 9690
all 11921
imp 11922 89
all 11923
imp 11924 89
imp 204 11925
all 11926
spec 11926 1 1783
spec 92 1 1783
mp 92 11928 11929
intro 11930
imp 888 9690
all 11932
imp 11933 89
all 11934
imp 11935 89
imp 963 11936
imp 11926 11937
all 11938
= 7 0
imp 11940 89
all 11941
imp 11942 89
imp 11943 1016
all 11944
imp 11945 89
all 11946
imp 11947 89
imp 97 11948
ind 11926
* 6 112
s 11951
* 11952 1
* 241 0
s 11954
= 11953 11955
imp 11956 89
all 11957
imp 11958 89
imp 11943 11959
all 11960
spec 11946 0 1783
spec 181 1 1783
imp 97 186
imp 8238 11964
= 582 17
imp 11966 89
all 11967
imp 11968 89
imp 108 8274
imp 11969 11970
all 11971
spec 125 193 1783
spec 11972 0 11973
spec 11965 1 11974
mp 11943 11975 1783
spec 97 1 1783
mp 97 11976 11977
mp 180 11963 11978
intro 11979
dne 11980
intro 11981
gen 11982
mp 11961 11962 11983
intro 11984
intro 11985
mp 11949 11950 11986
spec 8884 5 8885
mp 102 11988 8887
mp 963 11989 1783
mp 204 1783 11990
= 7 324
imp 11992 89
all 11993
imp 11994 89
* 8383 17
s 11996
= 9700 11997
imp 11998 89
all 11999
imp 12000 89
imp 11995 12001
all 12002
imp 12003 89
all 12004
imp 12005 89
* 968 5
= 12007 9915
imp 12008 89
all 12009
imp 12010 89
imp 12011 89
all 12012
= 113 112
imp 12014 89
all 12015
imp 12016 89
* 1078 5
= 12018 9926
imp 12019 89
all 12020
imp 12021 89
imp 12022 89
all 12023
imp 12024 89
imp 468 12025
imp 9853 12026
imp 8381 12027
imp 8374 12028
imp 7909 8431
imp 831 12030
all 12031
* 1245 5
s 9951
= 12033 12034
imp 12035 89
all 12036
imp 12037 89
imp 12038 89
all 12039
imp 12040 89
imp 963 12041
imp 8512 12042
imp 12032 12043
imp 8427 12044
all 12045
= 311 1083
imp 12047 89
all 12048
imp 12049 89
= 59 281
imp 12051 89
all 12052
imp 12053 89
imp 948 12054
imp 831 12055
all 12056
* 1585 5
* 2973 1
s 12059
= 12058 12060
imp 12061 89
all 12062
imp 12063 89
imp 12064 89
all 12065
imp 12066 89
imp 963 12067
imp 959 12068
imp 12057 12069
imp 12050 12070
all 12071
all 12072
spec 984 112 1783
spec 12073 17 12074
spec 12046 17 12075
spec 12029 5 12076
mp 944 12077 1783
mp 955 12078 1783
spec 92 17 1783
mp 12017 12079 12080
mp 1606 12081 1783
= 7 279
imp 12083 89
all 12084
imp 12085 89
* 10036 17
s 12087
= 10066 12088
imp 12089 89
all 12090
imp 12091 89
imp 12086 12092
all 12093
imp 12094 89
all 12095
imp 12096 89
= 7 388
imp 12098 89
all 12099
imp 12100 89
* 8645 1
* 8679 17
s 12103
= 12102 12104
imp 12105 89
all 12106
imp 12107 89
imp 12101 12108
all 12109
imp 12110 89
all 12111
imp 12112 89
* 127 12088
+ 12114 17
* 10036 12115
s 12116
= 10066 12117
imp 12118 89
all 12119
imp 12120 89
imp 12086 12121
all 12122
* 17 9915
+ 12124 1
spec 12111 12125 1783
* 1585 1
= 12127 5
imp 12128 89
all 12129
imp 12130 89
s 10143
* 9749 12132
* 112 12132
+ 12134 5
* 8383 12135
s 12136
= 1 12117
* 10036 1
s 12139
* 127 12140
+ 12141 1
* 10036 12142
s 12143
* 10038 12140
= 12144 12145
* 8679 1
s 12147
* 5 12148
+ 12149 1
* 8679 12150
s 12151
* 8679 5
s 12153
* 12154 12148
= 12152 12155
all 12156
spec 995 8383 1783
spec 12157 112 12158
spec 12146 5 12159
refl 12137
law 12161
subst 12138 12137 12133 12160 12162
= 1 127
imp 12164 89
* 10038 12088
= 10066 12166
imp 12167 89
all 12168
imp 12169 89
* 8679 278
s 12171
= 12127 12172
imp 12173 89
all 12174
imp 12175 89
* 12172 5
= 12127 12177
imp 12178 89
all 12179
imp 12180 89
imp 12176 12181
= 9996 17
imp 12183 89
all 12184
imp 12185 89
= 9996 69
imp 12187 89
all 12188
imp 12189 89
imp 12186 12190
all 12191
* 193 387
s 12193
spec 851 12194 1783
spec 12192 9749 12195
spec 12182 12132 12196
= 7 278
imp 12198 89
all 12199
imp 12200 89
= 12102 12172
imp 12202 89
all 12203
imp 12204 89
imp 10065 12205
spec 12206 1 1783
spec 209 127 9639
spec 854 1 1783
spec 853 127 12209
mp 12086 12210 1783
mp 7748 12208 12211
mp 12165 12212 1783
mp 12201 12207 12213
mp 10070 12197 12214
mp 12170 1783 12215
intro 12216
* 8679 112
s 12218
* 12172 12219
= 12102 12220
imp 12221 89
all 12222
imp 12223 89
subst 9108 1 127 1783 9231
* 388 281
s 12226
* 12227 1
= 12228 5
imp 12229 89
all 12230
imp 12231 89
* 12132 9749
= 1 12166
* 10038 1
* 1 10038
= 12235 12236
spec 66 9749 1783
spec 12237 12132 12238
refl 12133
law 12240
subst 12234 12133 12233 12239 12241
* 7563 1
= 12243 12088
imp 12244 89
all 12245
imp 12246 89
= 12228 12219
imp 12248 89
all 12249
imp 12250 89
* 12219 5
= 12228 12252
imp 12253 89
all 12254
imp 12255 89
imp 12251 12256
* 8026 341
s 12258
* 12259 1
= 12260 17
imp 12261 89
all 12262
imp 12263 89
= 12260 69
imp 12265 89
all 12266
imp 12267 89
imp 12264 12268
all 12269
spec 851 7534 1783
spec 12270 12132 12271
spec 12257 9749 12272
* 7534 17
= 12274 12132
spec 12245 17 1783
mp 12275 12276 1783
intro 12277
mp 12247 12273 12278
subst 12232 12233 12133 12242 12279
subst 12224 127 1 12225 12280
mp 12170 1783 12281
intro 12282
mp 12165 12217 12283
intro 12284
dne 12285
subst 12131 12133 12137 12163 12286
intro 12287
gen 12288
mp 12123 12126 12289
intro 12290
mp 12113 1783 12291
intro 12292
gen 12293
mp 12010 1783 12294
intro 12295
dne 12296
mp 12097 1783 12297
intro 12298
gen 12299
mp 12013 12082 12300
intro 12301
dne 12302
mp 12006 1783 12303
intro 12304
gen 12305
mp 11924 11991 12306
intro 12307
dne 12308
intro 12309
intro 12310
gen 12311
mp 11939 11987 12312
mp 11927 11931 12313
intro 12314
intro 12315
gen 12316
gen 12317
mp 1025 11920 12318
intro 12319
s 148
* 17 12321
+ 12322 5
* 112 12323
s 12324
= 12325 1
* 17 17
* 5 12327
* 1 12328
* 1 17
+ 12330 10989
+ 12329 12331
+ 51 12332
s 469
* 12334 12321
= 1 12335
= 12335 1
+ 51 10989
+ 51 12330
* 12338 12339
+ 51 10967
+ 51 10965
* 12341 12342
= 12343 1
+ 12329 10989
+ 12339 12345
* 5 10970
+ 12347 10967
+ 12342 12348
= 12349 1
+ 12330 12345
+ 51 12351
+ 10965 12348
+ 51 12353
= 12354 311
+ 12347 1
+ 10965 12356
+ 10965 1
+ 12347 12358
= 12357 12359
+ 10990 8
+ 10990 1
+ 5 12362
= 12361 12363
all 12364
spec 34 12330 1783
spec 12365 12329 12366
spec 12360 10989 12367
refl 12352
law 12369
subst 12355 12351 12332 12368 12370
+ 12342 1
+ 51 12358
= 12372 12373
+ 10491 1
= 12375 11825
all 12376
spec 23 51 1783
spec 12377 12330 12378
spec 12374 12345 12379
subst 12350 12352 12333 12371 12380
* 51 12339
* 10989 12339
+ 12382 12383
* 51 12342
* 10967 12342
+ 12385 12386
= 12387 1
+ 12339 12383
+ 12342 12386
= 12390 12372
= 12386 1
+ 10989 12329
+ 10967 1
+ 1 10967
= 12394 12395
spec 15 10989 1783
spec 12396 12329 12397
* 10989 12330
+ 11286 12399
* 10967 51
* 10967 10965
+ 12401 12402
= 12403 1
+ 10989 12399
+ 10967 12402
= 12406 12394
= 12402 1
* 1 12327
* 5 12409
* 5 10969
* 17 12411
= 12412 1
* 64 12327
spec 11295 12327 11296
* 59 12327
* 69 10969
* 1 10969
= 12417 12418
= 70 12330
spec 66 5 1783
spec 12420 1 12421
refl 12416
law 12423
subst 12419 59 64 12422 12424
= 1 12417
* 148 1
* 112 59
= 12427 12428
all 12429
spec 86 5 1783
spec 12430 1 12431
spec 84 12327 12432
subst 12426 12416 12410 12433 12424
subst 12413 12416 12414 12425 12434
subst 12413 12414 12329 12415 12435
* 17 12330
* 5 12437
* 112 10965
* 17 12439
= 12440 70
= 12439 1
* 12330 17
* 10965 1
* 5 840
= 12444 12445
spec 85 17 10833
spec 12446 17 12447
* 70 17
* 148 112
= 12450 11482
= 840 11482
spec 66 17 1783
spec 12452 1 12453
refl 12449
law 12455
subst 12451 70 12330 12454 12456
= 1 12450
spec 11225 1 11226
spec 12429 17 12459
subst 12458 12449 12437 12460 12456
subst 12442 12449 12443 12457 12461
subst 12442 12443 12409 12448 12462
refl 12438
law 12464
subst 12441 12437 12409 12463 12465
* 17 840
= 11313 12467
spec 12430 17 12431
spec 12468 12330 12469
subst 12408 12438 12410 12466 12470
subst 12408 12410 12329 12436 12471
refl 12405
law 12473
subst 12407 12399 12329 12472 12474
+ 1 12402
= 12403 12476
spec 53 10989 1783
refl 12400
law 12479
subst 12477 11286 10989 12478 12480
subst 12404 12405 12393 12475 12481
* 10967 311
+ 12401 11313
= 12483 12484
* 10992 8
* 10992 5
+ 12487 11219
= 12486 12488
all 12489
spec 74 10989 1783
spec 12490 51 12491
spec 12485 12330 12492
subst 12392 12400 12393 12482 12493
subst 12392 12393 12345 12398 12494
refl 12389
law 12496
subst 12391 12383 12345 12495 12497
+ 1 12386
= 12387 12499
= 12385 1
* 51 51
* 51 12330
+ 12502 12503
* 51 10965
+ 12502 12505
= 12506 1
+ 51 12503
+ 51 12505
= 12509 311
spec 56 12330 1783
refl 12508
law 12512
subst 12510 12503 12330 12511 12513
+ 1 12505
= 12506 12515
spec 56 51 1783
refl 12504
law 12518
subst 12516 12502 51 12517 12519
subst 12507 12508 12339 12514 12520
* 51 311
+ 12502 55
= 12522 12523
spec 11794 51 11795
spec 12524 12330 12525
subst 12501 12504 12339 12521 12526
refl 12384
law 12528
subst 12500 12382 12339 12527 12529
subst 12388 12389 12346 12498 12530
* 12341 1
+ 55 11313
= 12532 12533
spec 10495 10989 10496
spec 12534 12339 12535
subst 12344 12384 12346 12531 12536
subst 12344 12346 12333 12381 12537
* 12338 986
* 12341 12321
= 12540 12532
= 12321 1
+ 12330 51
+ 1 10965
= 12358 12544
spec 15 12330 1783
spec 12545 51 12546
s 12330
+ 10965 51
= 1 12549
= 12549 1
+ 12330 0
s 12552
+ 10965 0
s 12554
= 12555 193
add0 12330
law 12557
refl 12553
law 12559
subst 12556 12552 12330 12558 12560
addS 12330 0
law 12562
subst 12551 12553 12548 12561 12563
refl 12543
law 12565
subst 12550 12543 12548 12564 12566
= 12321 193
refl 986
law 12569
subst 12568 70 12330 12454 12570
subst 12542 12548 12543 12567 12571
subst 12542 12543 12339 12547 12572
refl 12539
law 12574
subst 12541 986 12339 12573 12575
* 1 12321
= 12335 12577
= 12334 1
+ 10989 51
spec 12396 51 12397
s 10989
+ 10967 51
= 1 12583
= 12583 1
+ 10989 0
s 12586
+ 10967 0
s 12588
= 12589 193
add0 10989
law 12591
refl 12587
law 12593
subst 12590 12586 10989 12592 12594
addS 10989 0
law 12596
subst 12585 12587 12582 12595 12597
refl 12580
law 12599
subst 12584 12580 12582 12598 12600
= 12334 193
spec 12452 5 12453
refl 991
law 12604
subst 12602 69 10989 12603 12605
subst 12579 12582 12580 12601 12606
subst 12579 12580 12338 12581 12607
refl 992
law 12609
subst 12578 991 12338 12608 12610
subst 12337 12539 12340 12576 12611
subst 12337 12340 12333 12538 12612
subst 12336 992 12333 12613 12610
+ 12332 51
+ 10965 10967
+ 12347 12616
+ 12617 51
= 12618 1
+ 51 12331
+ 12329 12620
+ 12347 311
+ 51 12356
= 12622 12623
* 17 10995
+ 12625 8
+ 12625 1
+ 5 12627
= 12626 12628
all 12629
spec 34 12329 1783
spec 12630 51 12631
spec 12624 12331 12632
+ 12331 51
+ 12329 12634
+ 12616 51
+ 12347 12636
= 12637 12356
= 12636 1
+ 12330 12338
+ 10965 311
= 12641 12373
spec 12365 51 12366
spec 12642 10989 12643
+ 12330 12580
+ 10965 12583
= 12646 12358
refl 12645
law 12648
subst 12647 12580 12338 12581 12649
+ 12616 1
+ 10965 12394
= 12651 12652
+ 10990 5
+ 12654 1
= 12655 12361
all 12656
spec 23 12330 1783
spec 12657 10989 12658
spec 12653 51 12659
subst 12639 12645 12640 12650 12660
subst 12639 12640 12620 12644 12661
refl 12635
law 12663
subst 12638 12634 12620 12662 12664
+ 12617 1
+ 12347 12651
= 12666 12667
+ 12625 5
+ 12669 1
= 12670 12626
all 12671
spec 23 12329 1783
spec 12672 12331 12673
spec 12668 51 12674
subst 12619 12635 12621 12665 12675
subst 12619 12621 12333 12633 12676
s 12332
= 1 12618
+ 12332 0
s 12680
+ 12617 0
s 12682
= 12683 193
add0 12332
law 12685
refl 12681
law 12687
subst 12684 12680 12332 12686 12688
addS 12332 0
law 12690
subst 12619 12681 12678 12689 12691
refl 12615
law 12693
subst 12679 12615 12678 12692 12694
= 12325 193
= 12324 1
* 1 10989
+ 12698 5
+ 1 12699
* 17 12700
* 5 10967
+ 12702 17
+ 5 12703
* 112 12704
= 12705 1
* 17 12699
+ 70 12707
* 112 12703
+ 148 12709
= 12710 1
+ 12330 12707
+ 10965 12709
= 12713 12358
= 12709 1
* 17 12698
+ 12716 69
* 112 12702
+ 12718 469
= 12719 1
+ 12329 69
+ 12347 469
= 12722 12356
refl 12721
law 12724
subst 12723 69 10989 12603 12725
+ 1 469
= 12719 12727
= 12718 1
* 17 10989
* 1 12730
* 5 11682
= 12732 59
= 11682 1
* 10989 17
spec 12468 17 12469
* 69 17
= 11688 11482
refl 12737
law 12739
subst 12738 69 10989 12603 12740
= 1 11688
* 469 1
* 112 70
= 12743 12744
spec 11225 5 11226
spec 12745 17 12746
subst 12742 12737 12730 12747 12740
subst 12734 12737 12735 12741 12748
subst 12734 12735 12328 12736 12749
refl 12731
law 12751
subst 12733 12730 12328 12750 12752
* 12330 10989
spec 12446 10989 12447
* 70 10989
* 148 10967
= 12757 10968
refl 12756
law 12759
subst 12758 70 12330 12454 12760
= 1 12757
spec 12429 10989 12459
subst 12762 12756 12716 12763 12760
subst 12729 12756 12754 12761 12764
subst 12729 12754 12731 12755 12765
subst 12729 12731 12329 12753 12766
refl 12717
law 12768
subst 12728 12716 12329 12767 12769
subst 12720 12721 12345 12726 12770
+ 12702 1
* 112 12772
+ 12718 840
= 12773 12774
spec 11192 12698 11193
spec 12775 5 12776
subst 12715 12717 12345 12771 12777
refl 12712
law 12779
subst 12714 12707 12345 12778 12780
+ 1 12709
= 12710 12782
refl 12708
law 12784
subst 12783 70 12330 12454 12785
subst 12711 12712 12351 12781 12786
spec 11192 1 11193
spec 10339 12699 12788
subst 12706 12708 12351 12787 12789
subst 12706 12351 12332 12368 12790
= 12324 840
= 12323 1
+ 12699 1
+ 12703 5
= 12795 1
+ 12698 13
+ 12702 8
+ 5 12772
= 12798 12799
* 17 10992
+ 12801 8
+ 12801 1
+ 5 12803
= 12802 12804
all 12805
spec 34 12698 1783
spec 12806 1 12807
spec 12800 5 12808
+ 12698 8
+ 12702 18
= 12811 12772
refl 12810
law 12813
subst 12812 8 13 10540 12814
+ 12703 1
+ 12702 25
= 12816 12817
+ 12801 5
+ 12819 1
= 12820 12802
all 12821
spec 23 12698 1783
spec 12822 5 12823
spec 12818 1 12824
subst 12796 12810 12797 12815 12825
subst 12796 12797 12700 12809 12826
= 12323 13
= 12322 1
* 5 12339
* 17 12342
= 12831 1
+ 5 12698
spec 9665 12698 9666
* 5 12330
+ 10323 12835
* 17 10965
+ 10326 12837
= 12838 1
+ 5 12835
+ 17 12837
= 12841 25
= 12837 1
* 64 17
spec 11295 17 11296
* 59 17
* 69 112
= 12847 11482
refl 12846
law 12849
subst 12848 59 64 12422 12850
= 1 12847
spec 84 17 12432
subst 12852 12846 12835 12853 12850
subst 12843 12846 12844 12851 12854
subst 12843 12844 12698 12845 12855
refl 12840
law 12857
subst 12842 12835 12698 12856 12858
+ 1 12837
= 12838 12860
refl 12836
law 12862
subst 12861 10323 5 10349 12863
subst 12839 12840 12833 12859 12864
spec 10356 12330 10357
subst 12832 12836 12833 12865 12866
subst 12832 12833 12699 12834 12867
= 12322 70
refl 987
law 12870
subst 12869 986 12339 12573 12871
subst 12829 12830 12699 12868 12872
refl 988
law 12874
subst 12828 987 12699 12873 12875
subst 12793 12794 12700 12827 12876
refl 989
law 12878
subst 12792 988 12700 12877 12879
subst 12697 12701 12332 12791 12880
refl 990
law 12882
subst 12696 989 12332 12881 12883
subst 12326 12678 12615 12695 12884
subst 12326 12615 12333 12677 12885
subst 12326 12333 992 12614 12886
gen 12887
gen 12888
gen 12889
mp 996 12320 12890
intro 12891
* 1629 5
* 7534 1
s 12894
= 12893 12895
imp 12896 89
all 12897
imp 12898 89
imp 12899 89
all 12900
imp 12901 89
= 58 278
imp 12903 89
all 12904
spec 8380 193 1783
spec 822 1 1783
mp 822 12906 12907
imp 1196 186
imp 8200 12909
spec 11972 17 11973
spec 12910 112 12911
+ 193 5
= 12913 17
spec 1005 5 1783
+ 6 17
= 12916 1
+ 51 13
+ 168 5
= 1 12919
= 12919 1
+ 51 17
+ 12922 5
= 12923 1
+ 51 18
= 12925 311
refl 11825
law 12927
subst 12926 8 13 10540 12928
+ 12922 1
+ 51 25
= 12930 12931
spec 12377 5 12378
spec 12932 1 12933
subst 12924 11825 12918 12929 12934
= 12919 13
= 168 1
+ 5 51
spec 9665 51 9666
+ 17 51
= 1 12940
= 12940 1
+ 5 0
s 12943
+ 17 0
s 12945
= 12946 193
add0 5
law 12948
refl 12944
law 12950
subst 12947 12943 5 12949 12951
addS 5 0
law 12953
subst 12942 12944 6 12952 12954
refl 12938
law 12956
subst 12941 12938 6 12955 12957
subst 12937 12938 10491 12939 12958
refl 7
law 12960
subst 12936 6 10491 12959 12961
subst 12921 12375 12918 12935 12962
subst 12920 7 12918 12963 12961
+ 311 5
spec 12377 1 12378
spec 12376 5 12966
= 12916 42
= 6 1
+ 1 51
spec 15 1 1783
spec 14 51 12971
= 1 12938
= 12938 1
+ 1 0
s 12975
= 12944 193
add0 1
law 12978
refl 12976
law 12980
subst 12977 12975 1 12979 12981
addS 1 0
law 12983
subst 12974 12976 193 12982 12984
refl 12970
law 12986
subst 12973 12970 193 12985 12987
subst 12969 12970 311 12972 12988
refl 12913
law 12990
subst 12968 193 311 12989 12991
subst 12917 12965 12918 12967 12992
subst 12917 12918 7 12964 12993
subst 12917 7 17 1783 12994
mp 12914 12915 12995
intro 12996
mp 1007 12912 12997
mp 1332 12998 1783
mp 468 12908 12999
* 5463 5
s 12243
= 13001 13002
imp 13003 89
all 13004
imp 13005 89
imp 13006 89
all 13007
imp 13008 89
* 1629 1
* 1628 1628
* 1628 13011
s 13012
= 13010 13013
imp 13014 89
all 13015
= 311 1628
imp 13017 89
all 13018
imp 13019 89
spec 932 964 1783
= 311 1129
imp 13022 89
all 13023
imp 13024 89
imp 831 13025
imp 9861 13026
spec 838 168 1783
spec 13027 278 13028
mp 9857 13029 9893
mp 8427 13030 1783
mp 13020 13021 13031
* 279 281
s 13033
* 13034 5
s 12228
= 13035 13036
imp 13037 89
all 13038
imp 13039 89
imp 13040 89
all 13041
imp 13042 89
* 324 17
* 324 5462
* 13044 13045
+ 13046 5
* 5463 13047
= 13048 13002
imp 13049 89
all 13050
imp 13051 89
* 346 5
* 346 1628
* 13053 13054
+ 13055 1
spec 13041 13056 1783
* 1629 13056
* 7534 13055
s 13059
= 13058 13060
spec 13050 13055 1783
= 13048 1
* 1629 13055
+ 13064 13010
* 5463 13046
+ 13066 13001
= 13067 1
+ 13064 13013
* 5462 5462
* 5462 13070
s 13071
+ 13066 13072
= 13073 1
* 1077 13055
s 13075
+ 13064 13076
* 3000 13046
s 13078
+ 13066 13079
= 13080 1
+ 1629 1077
* 13082 13055
s 13083
+ 5463 3000
* 13085 13046
s 13086
* 1 13046
s 13088
= 13087 13089
= 1 7563
= 7563 1
+ 346 168
* 13093 387
s 13094
+ 324 346
* 13096 1083
s 13097
= 13098 1
+ 1628 1077
s 13100
= 1 13085
+ 5463 1
+ 5462 1
s 13104
= 13103 13105
spec 11 1628 1783
spec 13106 1077 13107
refl 13082
law 13109
subst 13102 13082 13101 13108 13110
= 13098 193
* 13096 1
+ 1132 889
= 13113 13114
+ 279 5
* 13116 1
+ 9104 59
= 13117 13118
all 13119
spec 80 346 1783
spec 13120 168 13121
spec 13115 387 13122
refl 13095
law 13124
subst 13112 13094 13100 13123 13125
subst 13099 13101 13082 13111 13126
* 1 1083
s 13128
= 7563 13129
+ 346 17
s 13131
= 1 13096
addS 346 17
law 13134
refl 13093
law 13136
subst 13133 13093 13132 13135 13137
= 279 193
+ 324 112
= 1 13140
refl 13131
law 13142
subst 13141 13131 127 1783 13143
refl 324
law 13145
subst 13139 127 13131 13144 13146
subst 10503 13132 13093 13138 13147
refl 7534
law 13149
subst 13130 324 13093 13148 13150
subst 13092 13095 13082 13127 13151
subst 13091 7534 13082 13152 13150
refl 13084
law 13154
subst 13090 13082 7534 13153 13155
+ 13064 13075
s 13157
+ 13066 13078
s 13159
= 13160 193
= 1 13086
* 13085 1
* 5463 1
* 3000 1
+ 13164 13165
= 13163 13166
+ 13034 5
* 13168 1
* 13034 1
+ 13170 59
= 13169 13171
all 13172
spec 80 1629 1783
spec 13173 1077 13174
spec 13167 13055 13175
refl 13083
law 13177
subst 13162 13083 13157 13176 13178
refl 13158
law 13180
subst 13161 13157 13083 13179 13181
addS 13064 13075
law 13183
subst 13081 13158 13084 13182 13184
subst 13081 13084 13060 13156 13185
+ 13066 193
= 13073 13187
= 1 13078
= 13078 1
* 168 13053
* 387 13054
* 13191 13192
* 1083 13045
* 1 13194
= 13195 13071
* 346 13044
= 1 13197
= 13197 1
* 346 255
* 346 17
* 324 13201
= 13202 1132
refl 13200
law 13204
subst 13203 255 387 1783 13205
+ 12702 10965
+ 10989 13207
+ 5 13208
= 1 13202
= 13202 1
+ 5 10989
* 11133 13212
* 10472 10972
= 13214 1
+ 13212 13207
+ 10972 1
+ 17 12394
= 13217 13218
spec 10229 10989 10230
spec 13219 13207 13220
* 51 13212
* 112 13212
+ 13222 13223
* 51 10972
* 127 10972
+ 13225 13226
= 13227 1
+ 13212 13223
+ 10972 13226
= 13230 13217
= 13226 1
+ 10965 12702
+ 1 10990
= 12362 13234
spec 15 10965 1783
spec 13235 12702 13236
* 112 10989
+ 148 13238
* 127 10967
+ 146 13240
= 13241 1
+ 10965 13238
+ 10990 13240
= 13244 12362
= 13240 1
* 5 469
* 17 10960
= 13248 70
refl 13247
law 13250
subst 13249 469 10967 11387 13251
* 10965 17
* 10990 1
* 17 10836
= 13254 13255
spec 12430 112 12431
spec 13256 17 13257
* 148 17
* 146 112
= 13260 11482
refl 13259
law 13262
subst 13261 148 10965 11723 13263
= 1 13260
* 146 1
* 127 70
= 13266 13267
spec 11698 5 11699
spec 13268 17 13269
subst 13265 13259 13238 13270 13263
subst 13246 13259 13253 13264 13271
subst 13246 13253 13247 13258 13272
subst 13246 13247 12702 13252 13273
refl 13243
law 13275
subst 13245 13238 12702 13274 13276
+ 1 13240
= 13241 13278
refl 13239
law 13280
subst 13279 148 10965 11723 13281
subst 13242 13243 13233 13277 13282
* 127 25
+ 146 10836
= 13284 13285
* 278 8
+ 10838 10488
= 13287 13288
all 13289
spec 74 112 1783
spec 13290 5 13291
spec 13286 10989 13292
subst 13232 13239 13233 13283 13293
subst 13232 13233 13207 13237 13294
refl 13229
law 13296
subst 13231 13223 13207 13295 13297
+ 1 13226
= 13227 13299
= 13225 1
* 51 10989
+ 219 13302
+ 9872 11769
= 13304 1
+ 5 13302
+ 17 11769
= 13307 25
spec 56 10989 1783
refl 13306
law 13310
subst 13308 13302 10989 13309 13311
+ 1 11769
= 13304 13313
refl 13303
law 13315
subst 13314 219 5 11783 13316
subst 13305 13306 13212 13312 13317
spec 11790 10989 11796
subst 13301 13303 13212 13318 13319
refl 13224
law 13321
subst 13300 13222 13212 13320 13322
subst 13228 13229 13216 13298 13323
spec 11891 13212 11892
subst 13215 13224 13216 13324 13325
subst 13215 13216 13209 13221 13326
* 11133 255
* 10472 13201
= 13329 11889
= 13201 1
* 12922 5
* 11133 17
= 13333 1
+ 219 69
+ 9872 469
= 13336 1
+ 5 69
+ 17 469
= 13339 25
refl 13338
law 13341
subst 13340 69 10989 12603 13342
= 13336 12727
refl 13335
law 13345
subst 13344 219 5 11783 13346
subst 13337 13338 13212 13343 13347
= 11870 11873
spec 10495 17 10496
spec 13349 5 13350
subst 13334 13335 13212 13348 13351
= 13201 12330
= 346 1
spec 8018 51 8019
= 1 11341
= 11341 1
= 11346 193
add0 17
law 13359
refl 12946
law 13361
subst 13358 12945 17 13360 13362
addS 17 0
law 13364
subst 13357 12946 168 13363 13365
refl 12940
law 13367
subst 13356 12940 168 13366 13368
subst 13354 12940 12922 13355 13369
refl 255
law 13371
subst 13353 168 12922 13370 13372
subst 13331 13332 13212 13352 13373
refl 13328
law 13375
subst 13330 255 13212 13374 13376
* 1 13201
= 13202 13378
subst 13379 346 11133 11359 13205
subst 13211 13328 13213 13377 13380
subst 13211 13213 13209 13327 13381
subst 13210 13200 13209 13382 13205
+ 5 10965
* 12922 13384
+ 17 10990
* 11133 13386
= 13387 1
+ 10989 12702
+ 13384 13389
+ 10967 12801
+ 13386 13391
= 13392 1
+ 10965 13389
+ 5 13394
+ 10990 13391
+ 17 13396
= 13397 25
= 13396 1
+ 10989 13233
+ 10990 12801
+ 10967 13401
= 13402 12394
refl 13400
law 13404
subst 13403 13233 13207 13237 13405
+ 10990 12394
+ 10967 12362
= 13407 13408
+ 11104 8
+ 11104 1
+ 5 13411
= 13410 13412
all 13413
spec 34 10965 1783
spec 13414 10989 13415
spec 13409 12702 13416
subst 13399 13400 13208 13406 13417
refl 13395
law 13419
subst 13398 13394 13208 13418 13420
+ 13386 1
+ 17 12362
= 13422 13423
spec 10229 10965 10230
spec 13424 13389 13425
subst 13393 13395 13209 13421 13426
* 51 13384
* 17 13384
+ 13428 13429
* 51 13386
* 112 13386
+ 13431 13432
= 13433 1
+ 13384 13429
+ 13386 13432
= 13436 13422
= 13432 1
+ 69 12837
* 112 10990
+ 469 13440
= 13441 1
+ 10989 12837
+ 10967 13440
= 13444 12394
= 13440 1
* 10989 112
spec 12468 112 12469
* 469 127
= 13449 10828
refl 12847
law 13451
subst 13450 69 10989 12603 13452
= 1 13449
spec 12745 112 12746
subst 13454 12847 12837 13455 13452
subst 13446 12847 13447 13453 13456
subst 13446 13447 12702 13448 13457
refl 13443
law 13459
subst 13445 12837 12702 13458 13460
+ 1 13440
= 13441 13462
refl 13439
law 13464
subst 13463 69 10989 12603 13465
subst 13442 13443 13389 13461 13466
* 112 25
+ 469 840
= 13468 13469
spec 11192 5 11193
spec 13470 10965 13471
subst 13438 13439 13389 13467 13472
refl 13435
law 13474
subst 13437 13429 13389 13473 13475
+ 1 13432
= 13433 13477
= 13431 1
+ 219 12505
* 51 10990
+ 9872 13481
= 13482 1
+ 5 12505
+ 17 13481
= 13485 25
spec 56 10965 1783
refl 13484
law 13488
subst 13486 12505 10965 13487 13489
+ 1 13481
= 13482 13491
refl 13480
law 13493
subst 13492 219 5 11783 13494
subst 13483 13484 13384 13490 13495
spec 11790 10965 11796
subst 13479 13480 13384 13496 13497
refl 13430
law 13499
subst 13478 13428 13384 13498 13500
subst 13434 13435 13390 13476 13501
spec 13349 13384 13350
subst 13388 13430 13390 13502 13503
subst 13388 13390 13209 13427 13504
* 12922 13053
* 11133 13044
= 13507 11870
= 13044 1
* 11133 5
* 10472 17
= 13511 1
+ 219 148
+ 9872 146
= 13514 1
+ 5 148
+ 17 146
= 13517 25
refl 13516
law 13519
subst 13518 148 10965 11723 13520
+ 1 146
= 13514 13522
refl 13513
law 13524
subst 13523 219 5 11783 13525
subst 13515 13516 13384 13521 13526
spec 11891 5 11892
subst 13512 13513 13384 13527 13528
= 13044 12330
refl 13053
law 13531
subst 13530 346 11133 11359 13532
subst 13509 13510 13384 13529 13533
refl 13506
law 13535
subst 13508 13053 13384 13534 13536
* 1 13044
= 13197 13538
refl 13191
law 13540
subst 13539 168 12922 13370 13541
subst 13199 13506 13385 13537 13542
subst 13199 13385 13209 13505 13543
subst 13199 13209 13200 13383 13544
subst 13199 13200 1628 13206 13545
subst 13198 13191 1628 13546 13541
* 5462 1
= 13548 13071
= 1 13194
= 13194 1
* 387 346
* 13552 1628
* 1083 324
* 13554 5462
* 1 5462
= 13555 13556
* 1083 1
= 13558 13128
spec 66 387 1783
spec 13559 346 13560
refl 13553
law 13562
subst 13557 13552 1628 13561 13563
= 1 13555
* 13554 1
* 1083 1132
= 13566 13567
* 281 5
* 13569 1
* 281 59
= 13570 13571
all 13572
spec 86 387 1783
spec 13573 346 13574
spec 13568 1628 13575
subst 13565 13553 13192 13576 13563
subst 13551 13553 13011 13564 13577
refl 13192
law 13579
subst 13550 13192 13011 13578 13580
refl 13012
law 13582
subst 13549 13011 13192 13581 13583
subst 13196 1628 13191 13547 13584
* 13044 1
* 3000 13586
* 13197 13558
= 13587 13588
* 7493 59
* 281 1
* 1129 13591
= 13590 13592
all 13593
* 9100 59
* 7707 70
= 13595 13596
all 13597
all 13598
spec 939 168 1783
spec 13599 387 13600
spec 13594 13053 13601
spec 13589 13054 13602
subst 13190 13193 13012 13585 13603
refl 13075
law 13605
subst 13189 13075 13012 13604 13606
refl 13069
law 13608
subst 13188 13012 13075 13607 13609
subst 13074 13077 13060 13186 13610
+ 13066 1
= 13067 13612
refl 13065
law 13614
subst 13613 13010 13013 1783 13615
subst 13068 13069 13060 13611 13616
+ 13046 1
* 5463 13618
+ 13066 13164
= 13619 13620
* 13034 8
+ 13035 13170
= 13622 13623
all 13624
spec 74 1629 1783
spec 13625 13055 13626
spec 13621 1 13627
subst 13063 13065 13060 13617 13628
mp 13061 13062 13629
intro 13630
mp 13052 13057 13631
intro 13632
mp 13043 1783 13633
intro 13634
gen 13635
mp 13016 13032 13636
intro 13637
dne 13638
mp 13009 1783 13639
intro 13640
gen 13641
mp 12905 13000 13642
intro 13643
dne 13644
mp 12902 1783 13645
intro 13646
gen 13647
mp 962 1783 13648
intro 13649
dne 13650
intro 13651
intro 13652
intro 13653
intro 13654
gen 13655
gen 13656
gen 13657
gen 13658
mp 985 12892 13659
intro 13660
* 10960 69
= 13662 1
* 112 83
* 112 69
* 127 13665
= 13666 1
* 112 11294
* 146 148
= 1 13669
spec 13268 70 13269
refl 935
law 13672
subst 13670 935 13668 13671 13673
= 13666 10836
= 13665 1
* 17 148
= 1 13677
= 13677 1
= 13677 70
refl 11294
law 13681
subst 13680 70 12330 12454 13682
subst 13679 12835 12698 12856 13683
subst 13678 11294 12698 13684 13682
* 17 64
= 13238 1
* 1 69
= 13247 59
refl 13688
law 13690
subst 13689 69 10989 12603 13691
* 12330 5
spec 12446 5 12447
* 70 5
= 13259 12330
refl 13695
law 13697
subst 13696 70 12330 12454 13698
= 1 13259
spec 12429 5 12459
subst 13700 13695 13686 13701 13698
subst 13687 13695 13693 13699 13702
subst 13687 13693 13688 13694 13703
subst 13687 13688 12698 13692 13704
= 13665 840
refl 83
law 13707
subst 13706 59 64 12422 13708
subst 13676 13686 12698 13705 13709
subst 13676 12698 11294 13685 13710
refl 13664
law 13712
subst 13675 83 11294 13711 13713
subst 13667 13668 935 13674 13714
spec 11697 59 11700
subst 13663 13664 935 13715 13716
gen 13717
gen 13718
gen 13719
gen 13720
mp 940 13661 13721
intro 13722
spec 923 1 1783
mp 831 13724 1783
* 168 1
* 17 12327
s 13727
= 13726 13728
imp 13729 89
all 13730
imp 13731 89
s 59
* 6 13733
= 13734 927
spec 13730 13733 1783
s 64
* 193 13737
* 1 1
* 1 13739
s 13740
= 13738 13741
subst 8659 5 193 1783 8661
s 6
* 6 5
s 13745
* 13744 13746
= 13747 1
+ 13739 13740
+ 13739 13749
+ 13739 13750
+ 1 13751
+ 1 13752
+ 1 13753
+ 51 13754
+ 51 13755
* 193 193
* 193 13757
s 13758
* 6 6
* 6 13760
s 13761
= 1 13762
= 13762 1
+ 13755 51
+ 925 926
+ 925 13766
+ 925 13767
+ 5 13768
+ 5 13769
+ 5 13770
+ 51 13771
+ 13772 51
= 13773 1
+ 13754 51
+ 51 13775
+ 13771 51
+ 51 13777
= 13778 311
= 13777 1
+ 51 13753
+ 1 13781
spec 11826 13753 11828
+ 13753 51
+ 1 13784
+ 13770 51
+ 5 13786
= 13787 8
= 13786 1
+ 51 13752
+ 1 13790
spec 11826 13752 11828
+ 13752 51
+ 1 13793
+ 13769 51
+ 5 13795
= 13796 8
= 13795 1
+ 51 13751
+ 1 13799
spec 11826 13751 11828
+ 13751 51
+ 1 13802
+ 13768 51
+ 5 13804
= 13805 8
= 13804 1
+ 51 13750
+ 13739 13808
+ 925 311
+ 925 1
+ 51 13811
= 13810 13812
+ 12327 8
+ 12327 1
+ 5 13815
= 13814 13816
all 13817
spec 34 13739 1783
spec 13818 51 13819
spec 13813 13750 13820
+ 13750 51
+ 13739 13822
+ 13767 51
+ 925 13824
= 13825 13811
= 13824 1
+ 51 13749
+ 13739 13828
spec 13813 13749 13820
+ 13749 51
+ 13739 13831
+ 13766 51
+ 925 13833
= 13834 13811
= 13833 1
+ 51 13740
+ 13739 13837
spec 13813 13740 13820
+ 13740 51
+ 13739 13840
+ 926 51
+ 925 13842
= 13843 13811
+ 926 1
+ 1 926
= 13845 13846
spec 15 13740 1783
spec 13847 51 13848
refl 13841
law 13850
subst 13844 13840 13837 13849 13851
+ 13766 1
+ 925 13845
= 13853 13854
+ 12327 5
+ 13856 1
= 13857 13814
all 13858
spec 23 13739 1783
spec 13859 13740 13860
spec 13855 51 13861
subst 13836 13841 13838 13852 13862
subst 13836 13838 13828 13839 13863
refl 13832
law 13865
subst 13835 13831 13828 13864 13866
+ 13767 1
+ 925 13853
= 13868 13869
spec 13859 13749 13860
spec 13870 51 13871
subst 13827 13832 13829 13867 13872
subst 13827 13829 13808 13830 13873
refl 13823
law 13875
subst 13826 13822 13808 13874 13876
+ 13768 1
+ 925 13868
= 13878 13879
spec 13859 13750 13860
spec 13880 51 13881
subst 13807 13823 13809 13877 13882
subst 13807 13809 13799 13821 13883
refl 13803
law 13885
subst 13806 13802 13799 13884 13886
+ 13769 1
+ 5 13878
= 13888 13889
spec 22 13751 10272
spec 13890 51 13891
subst 13798 13803 13800 13887 13892
subst 13798 13800 13790 13801 13893
refl 13794
law 13895
subst 13797 13793 13790 13894 13896
+ 13770 1
+ 5 13888
= 13898 13899
spec 22 13752 10272
spec 13900 51 13901
subst 13789 13794 13791 13897 13902
subst 13789 13791 13781 13792 13903
refl 13785
law 13905
subst 13788 13784 13781 13904 13906
+ 13771 1
+ 5 13898
= 13908 13909
spec 22 13753 10272
spec 13910 51 13911
subst 13780 13785 13782 13907 13912
subst 13780 13782 13755 13783 13913
refl 13776
law 13915
subst 13779 13775 13755 13914 13916
+ 13772 1
+ 51 13908
= 13918 13919
spec 12377 13754 12378
spec 13920 51 13921
subst 13774 13776 13756 13917 13922
s 13755
= 1 13773
+ 13755 0
s 13926
+ 13772 0
s 13928
= 13929 193
add0 13755
law 13931
refl 13927
law 13933
subst 13930 13926 13755 13932 13934
addS 13755 0
law 13936
subst 13774 13927 13924 13935 13937
refl 13765
law 13939
subst 13925 13765 13924 13938 13940
= 13762 193
= 13761 1
+ 1 13739
+ 1 13944
+ 51 13945
* 311 13946
+ 5 925
+ 5 13948
+ 51 13949
* 10491 13950
= 13951 1
+ 1 13750
+ 13946 13953
+ 5 13767
+ 13950 13955
= 13956 1
+ 13945 13953
+ 51 13958
+ 13949 13955
+ 51 13960
= 13961 311
= 13960 1
+ 13944 13953
+ 1 13964
+ 13948 13955
+ 5 13966
= 13967 8
= 13966 1
+ 13739 13953
+ 1 13970
+ 925 13955
+ 5 13972
= 13973 8
+ 925 8
+ 5 13811
= 13975 13976
spec 13818 1 13819
spec 13977 13750 13978
refl 13971
law 13980
subst 13974 13970 13752 13979 13981
+ 13948 1
= 13983 13976
spec 22 13739 10272
spec 13984 13953 13985
subst 13969 13971 13753 13982 13986
refl 13965
law 13988
subst 13968 13964 13753 13987 13989
+ 13949 1
+ 5 13983
= 13991 13992
spec 22 13944 10272
spec 13993 13953 13994
subst 13963 13965 13754 13990 13995
refl 13959
law 13997
subst 13962 13958 13754 13996 13998
+ 13950 1
+ 51 13991
= 14000 14001
spec 12377 13945 12378
spec 14002 13953 14003
subst 13957 13959 13755 13999 14004
* 51 13946
* 1 13946
+ 14006 14007
* 51 13950
* 5 13950
+ 14009 14010
= 14011 1
+ 13946 14007
+ 13950 14010
= 14014 14000
= 14010 1
* 1 13945
+ 52 14017
* 5 13949
+ 10323 14019
= 14020 1
+ 1 14017
+ 5 14019
= 14023 8
= 14019 1
* 1 13944
+ 13739 14026
* 5 13948
+ 925 14028
= 14029 13811
* 5 8
+ 925 59
= 14031 14032
spec 73 1 10377
spec 14033 13739 14034
refl 14027
law 14036
subst 14030 14026 13749 14035 14037
spec 14033 13944 14034
subst 14025 14027 13750 14038 14039
refl 14022
law 14041
subst 14024 14017 13750 14040 14042
+ 1 14019
= 14020 14044
refl 14018
law 14046
subst 14045 52 1 10385 14047
subst 14021 14022 13953 14043 14048
spec 10392 13945 10393
subst 14016 14018 13953 14049 14050
refl 14013
law 14052
subst 14015 14007 13953 14051 14053
+ 1 14010
= 14011 14055
= 14009 1
* 51 13945
+ 12502 14058
* 51 13949
+ 12502 14060
= 14061 1
+ 51 14058
+ 51 14060
= 14064 311
= 14060 1
* 51 13944
+ 55 14067
* 51 13948
+ 219 14069
= 14070 1
+ 1 14067
+ 5 14069
= 14073 8
= 14069 1
* 51 13739
+ 55 14076
* 51 925
+ 219 14078
= 14079 1
+ 1 14076
+ 5 14078
= 14082 8
spec 56 13739 1783
refl 14081
law 14085
subst 14083 14076 13739 14084 14086
+ 1 14078
= 14079 14088
refl 14077
law 14090
subst 14089 55 1 10895 14091
subst 14080 14081 13944 14087 14092
spec 11794 1 11795
spec 11793 13739 14094
subst 14075 14077 13944 14093 14095
refl 14072
law 14097
subst 14074 14067 13944 14096 14098
+ 1 14069
= 14070 14100
refl 14068
law 14102
subst 14101 55 1 10895 14103
subst 14071 14072 13945 14099 14104
spec 11793 13944 14094
subst 14066 14068 13945 14105 14106
refl 14063
law 14108
subst 14065 14058 13945 14107 14109
+ 1 14060
= 14061 14111
refl 14059
law 14113
subst 14112 12502 51 12517 14114
subst 14062 14063 13946 14110 14115
spec 12524 13945 12525
subst 14057 14059 13946 14116 14117
refl 14008
law 14119
subst 14056 14006 13946 14118 14120
subst 14012 14013 13954 14054 14121
spec 10495 1 10496
spec 10494 13946 14123
subst 13952 14008 13954 14122 14124
subst 13952 13954 13755 14005 14125
* 311 13757
* 10491 13760
= 14128 10492
= 13760 1
* 311 311
* 10491 10491
= 14132 1
+ 311 13944
spec 12376 13944 12966
* 1 311
+ 12522 14136
* 51 10491
* 5 10491
+ 14138 14139
= 14140 1
+ 311 14136
+ 10491 14139
= 14143 12375
= 14139 1
+ 52 13739
+ 10323 925
+ 1 925
= 14147 14148
refl 14146
law 14150
subst 14149 52 1 10385 14151
spec 10392 1 10393
subst 14145 14146 13944 14152 14153
refl 14142
law 14155
subst 14144 14136 13944 14154 14156
+ 1 14139
= 14140 14158
= 14138 1
+ 12502 219
= 14161 1
+ 51 55
+ 51 219
= 14164 311
refl 14163
law 14166
subst 14165 55 1 10895 14167
+ 1 219
= 14161 14169
refl 12523
law 14171
subst 14170 12502 51 12517 14172
subst 14162 14163 311 14168 14173
spec 12524 1 12525
subst 14160 12523 311 14174 14175
refl 14137
law 14177
subst 14159 12522 311 14176 14178
subst 14141 14142 14134 14157 14179
spec 10494 311 14123
subst 14133 14137 14134 14180 14181
subst 14133 14134 13946 14135 14182
* 311 193
* 10491 6
= 14185 10492
refl 14184
law 14187
subst 14186 193 311 12989 14188
* 1 6
= 13760 14190
refl 13757
law 14192
subst 14191 193 311 12989 14193
subst 14130 14184 14131 14189 14194
subst 14130 14131 13946 14183 14195
refl 14127
law 14197
subst 14129 13757 13946 14196 14198
* 1 13760
= 13761 14200
refl 13758
law 14202
subst 14201 193 311 12989 14203
subst 13943 14127 13947 14199 14204
subst 13943 13947 13755 14126 14205
refl 13759
law 14207
subst 13942 13758 13755 14206 14208
subst 13764 13924 13765 13941 14209
subst 13764 13765 13756 13923 14210
subst 13763 13759 13756 14211 14208
+ 51 311
+ 51 13944
* 14213 14214
+ 51 10491
+ 51 13948
* 14216 14217
= 14218 1
+ 1 13953
+ 51 14220
+ 14214 14221
+ 5 13955
+ 51 14223
+ 14217 14224
= 14225 1
+ 13944 14221
+ 51 14227
+ 13948 14224
+ 51 14229
= 14230 311
= 14229 1
+ 13739 14221
+ 1 14233
+ 925 14224
+ 5 14235
= 14236 8
= 14235 1
+ 13739 14220
+ 51 14239
+ 925 14223
+ 51 14241
= 14242 311
= 14241 1
spec 13977 13953 13978
subst 14244 13971 13753 13982 14245
refl 14240
law 14247
subst 14243 14239 13753 14246 14248
spec 13813 14220 13820
subst 14238 14240 13781 14249 14250
refl 14234
law 14252
subst 14237 14233 13781 14251 14253
spec 13984 14221 13985
subst 14232 14234 13782 14254 14255
subst 14232 13782 13755 13783 14256
refl 14228
law 14258
subst 14231 14227 13755 14257 14259
+ 14217 1
+ 51 13983
= 14261 14262
spec 12377 13944 12378
spec 14263 14221 14264
subst 14226 14228 13756 14260 14265
* 51 14214
* 311 14214
+ 14267 14268
* 51 14217
* 10491 14217
+ 14270 14271
= 14272 1
+ 14214 14268
+ 14217 14271
= 14275 14261
= 14271 1
+ 1 13749
+ 14214 14278
+ 5 13766
+ 14217 14280
= 14281 1
+ 13944 14278
+ 51 14283
+ 13948 14280
+ 51 14285
= 14286 311
= 14285 1
+ 13739 14278
+ 1 14289
+ 925 14280
+ 5 14291
= 14292 8
spec 13977 13749 13978
refl 14290
law 14295
subst 14293 14289 13953 14294 14296
spec 13984 14278 13985
subst 14288 14290 14220 14297 14298
refl 14284
law 14300
subst 14287 14283 14220 14299 14301
spec 14263 14278 14264
subst 14282 14284 14221 14302 14303
* 1 14214
+ 14267 14305
* 5 14217
+ 14270 14307
= 14308 1
+ 14214 14305
+ 14217 14307
= 14311 14261
= 14307 1
+ 52 14026
+ 10323 14028
= 14315 1
+ 1 14026
+ 5 14028
= 14318 8
refl 14317
law 14320
subst 14319 14026 13749 14035 14321
+ 1 14028
= 14315 14323
refl 14314
law 14325
subst 14324 52 1 10385 14326
subst 14316 14317 14278 14322 14327
spec 10392 13944 10393
subst 14313 14314 14278 14328 14329
refl 14310
law 14331
subst 14312 14305 14278 14330 14332
+ 1 14307
= 14308 14334
= 14270 1
+ 12502 14067
+ 12502 14069
= 14338 1
+ 51 14067
+ 51 14069
= 14341 311
refl 14340
law 14343
subst 14342 14067 13944 14096 14344
= 14338 14100
refl 14337
law 14347
subst 14346 12502 51 12517 14348
subst 14339 14340 14214 14345 14349
spec 12524 13944 12525
subst 14336 14337 14214 14350 14351
refl 14306
law 14353
subst 14335 14267 14214 14352 14354
subst 14309 14310 14279 14333 14355
spec 10494 14214 14123
subst 14277 14306 14279 14356 14357
subst 14277 14279 14221 14304 14358
refl 14274
law 14360
subst 14276 14268 14221 14359 14361
+ 1 14271
= 14272 14363
refl 14269
law 14365
subst 14364 14267 14214 14352 14366
subst 14273 14274 14222 14362 14367
* 14216 1
+ 55 10492
= 14369 14370
spec 10495 311 10496
spec 14371 14214 14372
subst 14219 14269 14222 14368 14373
subst 14219 14222 13756 14266 14374
* 193 1
s 14376
* 14213 14377
* 14216 13746
= 14379 14369
= 13746 1
+ 13944 51
+ 13948 51
= 14383 1
+ 51 13739
+ 1 14385
spec 11826 13739 11828
+ 13739 51
+ 1 14388
+ 925 51
+ 5 14390
= 14391 8
= 13811 14148
spec 15 13739 1783
spec 14393 51 14394
refl 14389
law 14396
subst 14392 14388 14385 14395 14397
spec 13984 51 13985
subst 14384 14389 14386 14398 14399
subst 14384 14386 14214 14387 14400
s 13944
= 1 14383
+ 13944 0
s 14404
+ 13948 0
s 14406
= 14407 193
add0 13944
law 14409
refl 14405
law 14411
subst 14408 14404 13944 14410 14412
addS 13944 0
law 14414
subst 14384 14405 14402 14413 14415
refl 14382
law 14417
subst 14403 14382 14402 14416 14418
= 13746 193
= 13745 1
* 311 1
* 10491 5
= 14423 1
+ 55 13739
+ 219 925
= 14426 14148
refl 14425
law 14428
subst 14427 55 1 10895 14429
spec 10494 1 14123
subst 14424 14425 13944 14430 14431
= 13745 64
refl 14376
law 14434
subst 14433 193 311 12989 14435
subst 14421 14422 13944 14432 14436
refl 14377
law 14438
subst 14420 14376 13944 14437 14439
subst 14381 14402 14382 14419 14440
subst 14381 14382 14214 14401 14441
refl 14378
law 14443
subst 14380 14377 14214 14442 14444
* 1 13746
= 13747 14446
s 193
= 13744 1
+ 311 51
+ 10491 51
= 14451 1
+ 51 12970
+ 51 12938
= 14454 311
refl 14453
law 14456
subst 14455 12970 311 12972 14457
spec 12376 51 12966
subst 14452 14453 14213 14458 14459
s 311
= 1 14451
+ 311 0
s 14463
+ 10491 0
s 14465
= 14466 193
add0 311
law 14468
refl 14464
law 14470
subst 14467 14463 311 14469 14471
addS 311 0
law 14473
subst 14452 14464 14461 14472 14474
refl 14450
law 14476
subst 14462 14450 14461 14475 14477
= 13744 193
refl 14448
law 14480
subst 14479 193 311 12989 14481
subst 14449 14461 14450 14478 14482
subst 14449 14450 14213 14460 14483
* 14448 14377
refl 14485
law 14486
subst 14447 14448 14213 14484 14487
subst 13748 14378 14215 14445 14488
subst 13748 14215 13756 14375 14489
subst 13748 13756 13759 14212 14490
subst 13742 193 5 13743 14491
mp 13735 13736 14492
intro 14493
mp 13732 1783 14494
intro 14495
gen 14496
mp 196 13725 14497
intro 14498
dne 14499
intro 14500
gen 14501
mp 933 13723 14502
intro 14503
spec 198 1 1783
= 0 1
imp 14506 89
imp 831 14507
spec 189 0 1783
spec 14508 1 14509
mp 831 14510 1783
subst 9108 1 0 1783 9231
mp 14506 14511 14512
intro 14513
mp 192 14505 14514
intro 14515
gen 14516
mp 924 14504 14517
intro 14518
imp 911 89
all 14520
= 8905 17
imp 14522 89
all 14523
imp 14524 89
imp 14525 89
imp 1177 14526
imp 14527 89
imp 14528 89
all 14529
imp 14530 89
* 193 5
spec 901 14532 1783
spec 14531 17 14533
imp 1185 89
all 14535
imp 14536 89
spec 14535 1 1783
imp 8912 1185
* 965 1
+ 14540 5
= 14541 387
imp 14542 89
all 14543
imp 14544 89
imp 14545 89
imp 7877 14546
imp 14547 89
imp 14548 8253
all 14549
= 904 1083
imp 14551 89
all 14552
imp 14553 89
imp 14554 89
imp 245 14555
imp 14556 89
= 1083 247
imp 14558 89
all 14559
imp 14560 89
imp 14561 89
imp 245 14562
imp 14563 89
imp 14557 14564
all 14565
all 14566
spec 915 112 1783
spec 14567 17 14568
spec 14550 5 14569
spec 14539 1 14570
mp 911 14571 1783
mp 254 14538 14572
intro 14573
mp 14537 1783 14574
intro 14575
gen 14576
mp 14521 14534 14577
intro 14578
dne 14579
gen 14580
gen 14581
gen 14582
mp 922 14519 14583
intro 14584
mp 910 1783 9039
intro 14586
dne 14587
mp 245 1783 14588
mp 908 1783 1783
intro 14590
intro 14591
mp 910 1783 14592
intro 14593
dne 14594
spec 356 1 1783
= 278 1
= 1 9052
subst 14598 904 127 1783 9063
subst 14597 904 247 9064 14599
mp 248 14596 14600
intro 14601
mp 358 1783 14602
intro 14603
gen 14604
mp 907 14595 14605
intro 14606
dne 14607
mp 251 14589 14608
intro 14609
intro 14610
gen 14611
gen 14612
gen 14613
gen 14614
mp 916 14585 14615
intro 14616
= 890 168
imp 14618 89
all 14619
imp 14620 89
imp 14621 89
imp 888 14622
imp 14623 89
imp 14624 89
all 14625
imp 14626 89
imp 900 14627
all 14628
= 7 168
imp 14630 89
all 14631
imp 14632 89
+ 13726 5
= 14634 0
imp 14635 89
all 14636
imp 14637 89
imp 14638 89
imp 14633 14639
imp 14640 89
imp 14641 89
all 14642
imp 14643 89
ind 900
+ 58 0
= 14646 0
imp 14647 89
all 14648
imp 14649 89
imp 14650 89
imp 822 14651
imp 14652 89
spec 14642 0 1783
mp 822 1783 12907
* 193 0
+ 14656 0
= 14657 0
spec 14648 0 1783
* 6 0
+ 14660 0
= 14661 1
mul0 193
law 14663
add0 14656
law 14665
subst 14662 14656 0 14664 14666
mp 14658 14659 14667
intro 14668
mp 14650 14655 14669
intro 14670
mp 14653 14654 14671
intro 14672
mp 14644 14645 14673
+ 1132 5
= 14675 346
imp 14676 89
all 14677
imp 14678 89
imp 14679 89
imp 11995 14680
imp 14681 89
imp 14682 89
all 14683
imp 14684 89
mp 894 1783 1783
intro 14686
intro 14687
mp 896 1783 14688
intro 14689
dne 14690
+ 9104 5
= 14692 324
imp 14693 89
all 14694
imp 14695 89
imp 14696 89
imp 12086 14697
imp 14698 89
imp 14699 89
all 14700
imp 14701 89
= 6 346
imp 14703 89
+ 258 1
= 14705 324
imp 14706 89
all 14707
imp 14708 89
+ 1132 168
= 14710 346
imp 14711 89
all 14712
imp 14713 89
imp 14714 89
imp 14709 14715
imp 14716 89
spec 14700 6 1783
imp 12937 89
+ 680 1
= 14720 5
imp 14721 89
all 14722
imp 14723 89
imp 14719 14724
imp 8274 14725
spec 210 6 1783
spec 14726 346 14727
mp 8221 14728 1783
mp 14704 14729 1783
mp 14709 1783 14730
+ 889 6
= 14732 168
spec 14712 1 1783
+ 1129 168
= 14735 1
s 890
s 9086
= 14738 193
refl 14737
law 14740
subst 14739 890 17 1783 14741
addS 889 5
law 14743
subst 14736 14737 168 14742 14744
mp 14733 14734 14745
intro 14746
mp 14714 14731 14747
intro 14748
mp 14717 14718 14749
intro 14750
mp 14702 1783 14751
intro 14752
+ 1132 0
= 14754 346
imp 14755 89
all 14756
imp 14757 89
imp 14758 89
imp 9861 14759
imp 14760 89
spec 14700 0 1783
spec 822 112 1783
mp 9861 1783 14763
* 346 193
+ 14765 0
= 14766 168
spec 14756 193 1783
+ 9533 0
= 14769 1
+ 889 346
= 9377 1
+ 64 1
+ 64 168
= 14773 14774
= 1 324
= 1 168
refl 6
law 14778
subst 14777 6 346 1783 14779
refl 346
law 14781
subst 14776 346 6 14780 14782
+ 58 6
refl 14784
law 14785
subst 14775 6 346 14783 14786
subst 14772 14732 168 14745 14787
mulS 346 1
law 14789
add0 14765
law 14791
subst 14770 14765 14771 14790 14792
subst 14770 14771 168 14788 14793
mp 14767 14768 14794
intro 14795
mp 14758 14764 14796
intro 14797
mp 14761 14762 14798
intro 14799
mp 14702 1783 14800
intro 14801
mp 14704 14753 14802
intro 14803
dne 14804
mp 14702 1783 14805
intro 14806
gen 14807
mp 893 14691 14808
intro 14809
dne 14810
intro 14811
mp 896 1783 9266
intro 14813
dne 14814
mp 888 14812 14815
mp 14685 1783 14816
intro 14817
gen 14818
mp 899 1783 14819
intro 14820
dne 14821
intro 14822
gen 14823
mp 14629 14674 14824
gen 14825
mp 902 14617 14826
intro 14827
= 8 346
imp 14829 89
all 14830
imp 14831 89
imp 14832 870
imp 831 14833
all 14834
imp 14835 874
imp 14836 89
imp 14837 89
imp 831 14838
imp 14839 89
imp 14840 89
all 14841
imp 14842 89
imp 882 14843
all 14844
= 8 0
imp 14846 89
all 14847
imp 14848 89
imp 14849 870
imp 831 14850
all 14851
imp 14852 200
imp 14853 89
imp 14854 89
imp 831 14855
imp 14856 89
imp 14857 89
all 14858
imp 14859 89
ind 882
= 59 168
imp 14862 89
all 14863
imp 14864 89
imp 14849 14865
imp 831 14866
all 14867
imp 102 89
imp 14868 14869
imp 14870 89
imp 14871 89
imp 822 14872
imp 14873 89
spec 14858 193 1783
= 311 0
imp 14876 89
all 14877
imp 14878 89
spec 181 0 1783
imp 108 831
imp 827 14881
all 14882
spec 125 51 1783
spec 14883 1 14884
spec 14882 0 14885
mp 831 14886 1783
mp 14849 14887 1783
mp 14879 14880 14888
intro 14889
dne 14890
intro 14891
intro 14892
gen 14893
mp 14868 1783 14894
mp 102 14895 8887
intro 14896
mp 14871 14655 14897
intro 14898
mp 14874 14875 14899
intro 14900
mp 14860 14861 14901
= 8 324
imp 14903 89
all 14904
imp 14905 89
imp 14906 870
imp 831 14907
all 14908
imp 1196 89
imp 14909 14910
imp 14911 89
imp 14912 89
imp 831 14913
imp 14914 89
imp 14915 89
all 14916
imp 14917 89
* 5 168
= 311 14919
imp 14920 89
all 14921
imp 14922 89
* 17 346
= 59 14924
imp 14925 89
all 14926
imp 14927 89
imp 14832 14928
imp 831 14929
all 14930
= 113 14919
imp 14932 89
all 14933
imp 14934 89
imp 14935 89
imp 14931 14936
imp 14937 89
imp 14938 89
imp 14923 14939
imp 14940 89
spec 14916 14190 1783
= 311 168
imp 14943 89
all 14944
imp 14945 89
spec 838 1 1783
spec 837 6 14947
mp 831 14948 1783
spec 822 5 1783
mp 14946 14949 14950
mp 14923 1783 14951
imp 14777 89
= 70 112
imp 14954 89
all 14955
imp 14956 89
= 70 148
imp 14958 89
all 14959
imp 14960 89
imp 14957 14961
spec 851 1 1783
spec 850 5 14963
spec 14962 168 14964
imp 948 1000
imp 831 14966
spec 14967 1 1783
mp 831 14968 1783
spec 853 17 12209
spec 209 168 9639
mp 14832 14971 1783
mp 14953 14972 1783
mp 888 14970 14973
mp 866 14969 14974
mp 870 14965 14975
mp 14928 1783 14976
intro 14977
= 64 14919
spec 14926 5 1783
= 12330 14924
subst 9108 1 168 1783 9231
* 1 346
= 889 14983
spec 66 168 1783
spec 14984 5 14985
subst 14981 168 1 14982 14986
mp 14979 14980 14987
intro 14988
mp 14928 1783 14989
intro 14990
mp 14953 14978 14991
intro 14992
dne 14993
intro 14994
intro 14995
gen 14996
mp 14931 1783 14997
= 8 14919
imp 14999 89
all 15000
imp 15001 89
spec 5321 1 5322
spec 9800 14190 15003
mp 121 15004 1783
spec 861 1 1783
spec 860 6 15006
mp 14946 15007 14950
mp 15002 15005 15008
mp 14935 14998 15009
intro 15010
mp 14938 14952 15011
intro 15012
mp 14941 14942 15013
intro 15014
intro 15015
mp 121 1783 1783
intro 15017
intro 15018
mp 875 1783 15019
intro 15020
dne 15021
mp 121 15016 15022
intro 15023
mp 873 1783 1783
intro 15025
intro 15026
mp 875 1783 15027
intro 15028
dne 15029
mp 873 15024 15030
intro 15031
mp 876 1783 1783
intro 15033
intro 15034
mp 878 1783 15035
intro 15036
dne 15037
mp 876 15032 15038
intro 15039
mp 878 1783 8178
intro 15041
dne 15042
mp 831 15040 15043
intro 15044
mp 879 15045 1783
mp 14918 1783 15046
intro 15047
gen 15048
mp 881 1783 15049
intro 15050
dne 15051
intro 15052
gen 15053
mp 14845 14902 15054
gen 15055
mp 884 14828 15056
intro 15057
+ 10326 1
= 15059 69
imp 15060 89
all 15061
imp 15062 89
= 25 10326
imp 15064 89
all 15065
imp 15066 89
= 113 11178
imp 15068 89
all 15069
imp 15070 89
+ 11178 1
= 15072 5
imp 15073 89
all 15074
imp 15075 89
imp 15076 121
imp 15071 15077
spec 9801 10323 9802
spec 15078 59 15079
= 5 10323
spec 9646 10323 9647
= 1 10326
refl 10323
law 15084
subst 15083 10323 5 10349 15085
mp 15081 15082 15086
mp 15067 15080 15087
= 15072 148
imp 15089 89
all 15090
imp 15091 89
imp 831 15092
imp 12017 15093
= 147 11189
imp 15095 89
all 15096
imp 15097 89
imp 108 15098
imp 9853 15099
all 15100
= 3629 112
imp 15102 89
all 15103
imp 15104 89
* 278 17
+ 15106 1
= 15107 148
imp 15108 89
all 15109
imp 15110 89
imp 108 15111
imp 15105 15112
all 15113
all 15114
spec 157 5 1783
spec 15115 5 15116
spec 15101 51 15117
spec 15094 1 15118
mp 8213 15119 8215
mp 831 15120 1783
mp 15063 15088 15121
intro 15122
gen 15123
gen 15124
mp 862 15058 15125
intro 15126
+ 12940 1
= 15128 12938
imp 15129 89
all 15130
imp 15131 89
= 11056 18
imp 15133 89
all 15134
imp 15135 89
imp 15136 9798
all 15137
spec 166 5 1783
spec 15138 1 15139
spec 164 51 15140
= 169 12938
imp 15142 89
all 15143
imp 15144 89
= 15128 168
imp 15146 89
all 15147
imp 15148 89
+ 11341 1
= 15150 346
imp 15151 89
all 15152
imp 15153 89
= 15150 5
imp 15155 89
all 15156
imp 15157 89
imp 8274 15158
imp 15154 15159
+ 10504 1
= 15161 17
imp 15162 89
all 15163
imp 15164 89
= 15161 5
imp 15166 89
all 15167
imp 15168 89
imp 108 15169
imp 15165 15170
all 15171
spec 125 12938 1783
spec 15172 6 15173
spec 15160 12970 15174
= 12938 6
imp 12942 15158
spec 110 12938 1783
spec 15177 6 15178
subst 14777 6 10491 12959 14779
subst 12942 10491 6 15180 12939
mp 15176 15179 15181
mp 15149 15175 15182
= 7 12938
imp 15184 89
all 15185
imp 15186 89
= 582 168
imp 15188 89
all 15189
imp 15190 89
imp 186 8274
imp 15191 15192
spec 8283 193 8284
spec 15193 12970 15194
mp 173 15195 1783
= 193 12970
imp 12969 186
spec 110 193 1783
spec 15198 12970 15199
subst 12973 12970 311 12972 12987
subst 12969 311 12970 15201 12989
mp 15197 15200 15202
mp 15187 15196 15203
mp 15145 15183 15204
mp 15132 15141 15205
intro 15206
gen 15207
gen 15208
mp 855 15127 15209
intro 15210
= 10836 469
imp 15212 89
all 15213
imp 15214 89
* 112 64
= 15216 69
spec 15213 64 1783
* 127 10989
= 15219 1
* 840 5
* 11189 17
= 15222 12330
refl 15221
law 15224
subst 15223 840 17 1783 15225
= 1 15222
spec 11698 1 11699
spec 11224 5 15228
subst 15227 15221 15216 15229 15225
subst 15220 15221 69 15226 15230
mp 15217 15218 15231
intro 15232
mp 15215 1783 15233
intro 15234
gen 15235
mp 843 1783 15236
intro 15237
dne 15238
intro 15239
gen 15240
gen 15241
gen 15242
mp 852 15211 15243
intro 15244
+ 12502 1
= 15246 69
imp 15247 89
all 15248
imp 15249 89
= 311 12502
imp 15251 89
all 15252
imp 15253 89
= 15246 5
imp 15255 89
all 15256
imp 15257 89
imp 15258 831
imp 15254 15259
spec 14883 12502 14884
spec 15260 59 15261
= 51 12502
= 51 1
imp 15264 831
spec 110 51 1783
spec 15265 12502 15266
= 1 12502
refl 12502
law 15269
subst 15268 12502 51 12517 15270
mp 15263 15267 15271
mp 15254 15262 15272
= 15246 148
imp 15274 89
all 15275
imp 15276 89
imp 831 15277
imp 464 15278
= 9873 11189
imp 15280 89
all 15281
imp 15282 89
imp 108 15283
imp 944 15284
all 15285
spec 9888 5 9889
spec 15286 51 15287
spec 15279 1 15288
mp 827 15289 1783
mp 831 15290 1783
mp 15250 15273 15291
intro 15292
intro 15293
gen 15294
gen 15295
mp 839 15245 15296
intro 15297
imp 97 822
spec 175 0 1783
spec 15299 1 15300
mp 97 15301 11977
gen 15302
mp 823 15298 15303
intro 15304
mp 818 15305 7670
intro 15306
spec 8283 1 8284
spec 11971 5 15308
spec 8628 1 8629
mp 108 15310 1783
mp 187 15311 1783
mp 186 15309 15312
mp 204 15313 1783
mp 8269 8270 15314
intro 15315
dne 15316
intro 15317
intro 15318
gen 15319
gen 15320
mp 215 15307 15321
intro 15322
mp 192 14505 1783
= 325 112
imp 15325 89
all 15326
imp 15327 89
spec 15326 1 1783
+ 324 5
= 15330 1
= 1 133
refl 135
law 15333
subst 15332 135 17 1783 15334
subst 5965 17 135 15335 5967
= 15330 128
+ 51 8017
+ 112 193
+ 127 6
= 1 15340
= 15340 1
+ 112 311
+ 127 10491
= 15344 1
+ 51 113
+ 51 783
= 15347 311
spec 10729 1 10730
refl 15346
law 15350
subst 15348 113 8017 15349 15351
+ 127 311
+ 51 128
= 15353 15354
spec 10741 51 10742
spec 15355 1 15356
subst 15345 15346 15338 15352 15357
= 15340 128
refl 15339
law 15360
subst 15359 193 311 12989 15361
subst 15342 15343 15338 15358 15362
subst 15341 15339 15338 15363 15361
+ 11133 1
+ 10472 5
= 15366 1
+ 10472 1
= 15368 15354
spec 12377 112 12378
spec 15369 1 15370
subst 15367 15346 15338 15352 15371
= 15330 13
refl 582
law 15374
subst 15373 346 11133 11359 15375
subst 15331 15365 15338 15372 15376
subst 15331 15338 15339 15364 15377
subst 15337 193 5 13743 15378
subst 15331 135 17 15336 15379
mp 11966 15329 15380
intro 15381
mp 15328 1783 15382
intro 15383
gen 15384
mp 196 15324 15385
intro 15386
dne 15387
mp 11969 1783 15388
intro 15389
= 112 113
= 1 11345
refl 12945
law 15393
subst 15392 12945 17 13360 15394
subst 15391 0 1 14512 15395
subst 5680 25 5 1783 15396
mp 37 1783 15397
intro 15398
dne 15399
mp 11969 1783 15400
intro 15401
mp 192 15390 15402
intro 15403
dne 15404
mp 11969 1783 15405
intro 15406
gen 15407
mp 107 1783 15408
intro 15409
dne 15410
intro 15411
intro 15412
gen 15413
gen 15414
mp 211 15323 15415
intro 15416
imp 186 89
= 8 168
imp 15419 89
all 15420
imp 15421 89
imp 15418 15422
all 15423
imp 206 15424
all 15425
imp 97 89
imp 15427 14849
all 15428
ind 206
mp 97 1783 11977
intro 15431
dne 15432
intro 15433
gen 15434
mp 15429 15430 15435
= 25 346
imp 15437 89
all 15438
imp 15439 89
spec 175 1 1783
spec 174 17 15441
imp 14910 948
spec 15443 1 1783
imp 1196 5689
spec 175 17 1783
spec 15445 1 15446
mp 121 15447 1783
subst 2021 193 5 13743 15448
mp 11969 1783 15449
intro 15450
mp 874 15444 15451
mp 866 15442 15452
subst 14906 193 5 13743 15453
mp 15440 1783 15454
intro 15455
gen 15456
mp 196 15324 15457
intro 15458
dne 15459
mp 15422 1783 15460
intro 15461
spec 97 6 1783
subst 14832 0 1 14512 15463
mp 15422 1783 15464
intro 15465
mp 192 15462 15466
intro 15467
dne 15468
intro 15469
gen 15470
intro 15471
gen 15472
mp 15426 15436 15473
mp 207 15417 15474
intro 15475
= 193 0
imp 15477 89
= 6 193
imp 15479 89
all 15480
imp 15481 89
imp 15478 15482
imp 198 15483
all 15484
= 0 0
imp 15486 89
= 0 193
imp 15488 89
all 15489
imp 15490 89
imp 15487 15491
ind 198
refl 0
law 15494
mp 15486 1783 15495
intro 15496
dne 15497
intro 15498
mp 15492 15493 15499
= 193 193
spec 15480 1 1783
refl 193
law 15503
mp 15501 15502 15504
intro 15505
intro 15506
intro 15507
gen 15508
mp 15485 15500 15509
mp 199 15476 15510
intro 15511
mp 186 15309 1783
spec 110 1 1783
spec 109 5 15514
subst 8659 5 1 1783 8661
mp 9108 15515 15516
mp 204 15513 15517
mp 8269 8270 15518
intro 15519
intro 15520
gen 15521
gen 15522
mp 190 15512 15523
intro 15524
nz 1
law 15526
+ 5 193
= 15528 12943
+ 1 6
= 15530 12975
= 6 0
imp 15531 15532
+ 1 168
= 15534 13
= 168 5
imp 15535 15536
all 15537
spec 46 193 1783
spec 15538 0 15539
spec 15533 5 15540
+ 17 6
= 15542 1
= 1 12945
refl 12943
law 15545
subst 15544 12943 5 12949 15546
subst 12921 5 12943 15547 1783
+ 17 10491
= 15549 1
+ 17 311
= 15551 12931
spec 10582 51 10583
spec 15552 1 15553
subst 15550 11825 12918 12929 15554
= 15542 25
refl 15528
law 15557
subst 15556 193 311 12989 15558
subst 15543 11824 12918 15555 15559
subst 15543 12918 7 12964 15560
subst 15543 7 12943 15548 15561
mp 15529 15541 15562
mp 15477 15527 15563
mp 89 1783 15564
intro 15565
gen 15566
mp 179 1783 15567
intro 15568
dne 15569
intro 15570
gen 15571
mp 182 15525 15572
intro 15573
spec 15189 1 1783
+ 346 5
= 15576 193
= 1 135
refl 25
law 15579
subst 15578 25 5 1783 15580
subst 8659 5 25 15581 8661
= 15576 1
+ 51 42
s 25
s 135
= 1 15586
= 15586 1
+ 42 51
+ 5 112
+ 15590 51
= 15591 1
+ 1 12922
spec 11826 17 11828
+ 1 12940
+ 5 11341
= 15596 8
refl 15595
law 15598
subst 15597 12940 12922 13355 15599
+ 15590 1
= 15601 10580
spec 22 17 10272
spec 15602 51 15603
subst 15592 15595 15593 15600 15604
subst 15592 15593 15584 15594 15605
s 42
= 1 15591
+ 42 0
s 15609
+ 15590 0
s 15611
= 15612 193
add0 42
law 15614
refl 15610
law 15616
subst 15613 15609 42 15615 15617
addS 42 0
law 15619
subst 15592 15610 15607 15618 15620
refl 15589
law 15622
subst 15608 15589 15607 15621 15623
= 15586 193
spec 8018 1 8019
refl 15585
law 15627
subst 15625 25 42 15626 15628
subst 15588 15607 15589 15624 15629
subst 15588 15589 15584 15606 15630
subst 15587 15585 15584 15631 15628
+ 11133 5
= 15633 1
+ 51 135
= 15635 311
refl 12931
law 15637
subst 15636 25 42 15626 15638
= 15365 15346
spec 12377 17 12378
spec 15640 1 15641
subst 15634 12931 15584 15639 15642
= 15576 13
refl 169
law 15645
subst 15644 168 12922 13370 15646
subst 15583 12930 15584 15643 15647
subst 15583 15584 15585 15632 15648
subst 15577 25 5 15582 15649
mp 170 15575 15650
intro 15651
mp 15191 1783 15652
intro 15653
gen 15654
mp 107 1783 15655
intro 15656
dne 15657
intro 15658
gen 15659
gen 15660
mp 176 15574 15661
intro 15662
spec 130 1 1783
+ 113 5
= 15665 18
= 11056 113
= 783 112
imp 15667 15668
= 7677 8
= 7676 5
imp 15670 15671
all 15672
spec 40 113 1783
spec 15673 17 15674
spec 15669 5 15675
+ 783 17
= 15677 1
+ 1 15590
+ 133 5
= 1 15680
= 15680 1
+ 17 127
+ 15683 5
= 15684 1
+ 5 8017
spec 32 112 10598
+ 17 783
= 15688 25
refl 10580
law 15690
subst 15689 113 8017 15349 15691
+ 15683 1
+ 17 128
= 15693 15694
spec 10229 112 10230
spec 15695 1 15696
subst 15685 10580 15686 15692 15697
subst 15685 15686 15679 15687 15698
= 15680 13
spec 10729 5 10730
refl 159
law 15702
subst 15700 135 15590 15701 15703
subst 15682 15601 15679 15699 15704
subst 15681 159 15679 15705 15703
+ 8017 5
+ 5 127
+ 15708 17
= 15709 1
+ 1 135
+ 5 133
= 15712 8
refl 15711
law 15714
subst 15713 135 15590 15701 15715
+ 15708 1
= 15717 10750
spec 22 112 10272
spec 15718 5 15719
subst 15710 15711 15679 15716 15720
= 15677 42
refl 15665
law 15723
subst 15722 113 8017 15349 15724
subst 15678 15707 15679 15721 15725
subst 15678 15679 159 15706 15726
subst 15678 159 18 1783 15727
mp 15666 15676 15728
mp 114 15664 15729
intro 15730
mp 132 1783 15731
intro 15732
gen 15733
mp 162 1783 15734
intro 15735
dne 15736
intro 15737
gen 15738
gen 15739
gen 15740
mp 167 15663 15741
intro 15742
* 278 112
+ 15744 1
= 15745 146
imp 15746 89
all 15747
imp 15748 89
* 387 127
+ 15750 1
= 15751 15744
imp 15752 89
all 15753
imp 15754 89
+ 10965 10836
+ 15744 15756
= 15757 146
spec 15753 15756 1783
+ 10990 64
+ 15750 15760
= 15761 11482
= 1 10112
refl 1044
law 15764
subst 15763 1044 127 1783 15765
subst 9054 127 1044 15766 9056
* 10112 5
+ 10990 15768
+ 15750 15769
* 10112 1
= 15770 15771
= 1 783
refl 113
law 15774
subst 15773 113 17 1783 15775
subst 5965 17 113 15776 5967
= 15770 1
+ 10965 11104
+ 10153 15779
+ 64 15780
* 1044 113
* 10112 783
= 1 15783
= 15783 1
+ 5 278
* 15786 8017
+ 17 387
* 15788 15708
= 15789 1
+ 64 10965
+ 10153 11104
+ 15791 15792
+ 10989 10990
* 127 387
+ 10172 15795
+ 15794 15796
= 15797 1
+ 10965 15792
+ 64 15799
+ 10990 15796
+ 10989 15801
= 15802 11008
+ 10990 10199
+ 10172 12362
= 15804 15805
spec 13414 10153 13415
spec 15806 11104 15807
refl 15800
law 15809
subst 15803 15799 15780 15808 15810
+ 15794 1
+ 10989 12362
= 15812 15813
spec 11124 10965 11125
spec 15814 15792 15815
subst 15798 15800 15781 15811 15816
* 5 8017
* 278 8017
+ 15818 15819
* 17 15708
* 387 15708
+ 15821 15822
= 15823 1
+ 15791 15819
+ 15794 15822
= 15826 15812
= 15822 1
+ 10488 15744
+ 10809 15750
= 15830 1
+ 10153 15744
+ 10172 15750
= 15833 10199
spec 10816 112 10817
refl 15832
law 15836
subst 15834 15744 11104 15835 15837
+ 1 15750
= 15830 15839
refl 15829
law 15841
subst 15840 10488 10153 10818 15842
subst 15831 15832 15792 15838 15843
* 387 8
+ 10809 10815
= 15845 15846
* 1083 8
* 1083 5
+ 15849 13558
= 15848 15850
all 15851
spec 74 278 1783
spec 15852 1 15853
spec 15847 112 15854
subst 15828 15829 15792 15844 15855
refl 15825
law 15857
subst 15827 15819 15792 15856 15858
+ 1 15822
= 15823 15860
= 15821 1
+ 59 10965
+ 69 10990
= 15864 13234
refl 15863
law 15866
subst 15865 59 64 12422 15867
spec 10340 1 10341
spec 72 112 15869
subst 15862 15863 15791 15868 15870
refl 15820
law 15872
subst 15861 15818 15791 15871 15873
subst 15824 15825 15793 15859 15874
* 15788 1
+ 70 10815
= 15876 15877
* 135 1
+ 840 59
= 15879 15880
all 15881
spec 80 5 1783
spec 15882 278 15883
spec 15878 8017 15884
subst 15790 15820 15793 15875 15885
subst 15790 15793 15781 15817 15886
* 15786 113
* 15788 783
= 15889 15876
refl 15888
law 15891
subst 15890 113 8017 15349 15892
* 1 783
= 15783 15894
spec 10434 5 10435
refl 15782
law 15897
subst 15895 1044 15786 15896 15898
subst 15785 15888 15787 15893 15899
subst 15785 15787 15781 15887 15900
subst 15784 15782 15781 15901 15898
+ 10153 10965
+ 64 15903
+ 11104 15904
+ 10172 10990
+ 10989 15906
+ 15795 15907
= 15908 1
+ 11104 15903
+ 64 15910
+ 15795 15906
+ 10989 15912
= 15913 11008
= 15912 1
+ 11104 10965
+ 10153 15916
+ 15795 10990
+ 10172 15918
= 15919 10199
+ 15795 1
+ 1 15795
= 15921 15922
spec 15 11104 1783
spec 15923 10965 15924
refl 15917
law 15926
subst 15920 15916 15779 15925 15927
+ 15795 10199
+ 10172 15921
= 15929 15930
* 278 1083
+ 15932 8
+ 15932 1
+ 5 15934
= 15933 15935
all 15936
spec 34 11104 1783
spec 15937 10153 15938
spec 15931 10965 15939
subst 15915 15917 15780 15928 15940
refl 15911
law 15942
subst 15914 15910 15780 15941 15943
+ 15795 11008
+ 10989 15921
= 15945 15946
spec 15937 64 15938
spec 15947 15903 15948
subst 15909 15911 15781 15944 15949
* 1044 1
+ 10965 15951
+ 11104 15952
+ 15795 15769
= 15954 15921
= 15769 1
+ 64 10153
+ 10965 15957
+ 10989 10172
+ 10990 15959
= 15960 1
+ 10965 10153
+ 64 15962
+ 10990 10172
+ 10989 15964
= 15965 11008
spec 13235 10153 13236
refl 15963
law 15968
subst 15966 15962 15903 15967 15969
+ 10990 11008
= 15971 15813
spec 13414 64 13415
spec 15972 10153 15973
subst 15961 15963 15904 15970 15974
= 15769 12362
= 15768 1
* 15786 1
* 15788 5
= 15979 1
+ 59 10488
+ 69 10809
= 15982 1
+ 64 10488
+ 10989 10809
= 15985 11008
refl 15984
law 15987
subst 15986 10488 10153 10818 15988
= 15982 10822
refl 15981
law 15991
subst 15990 59 64 12422 15992
subst 15983 15984 15957 15989 15993
spec 15878 1 15884
subst 15980 15981 15957 15994 15995
= 15768 64
refl 15951
law 15998
subst 15997 1044 15786 15896 15999
subst 15977 15978 15957 15996 16000
refl 15952
law 16002
subst 15976 15951 15957 16001 16003
subst 15956 15958 15904 15975 16004
refl 15953
law 16006
subst 15955 15952 15904 16005 16007
+ 1 15769
= 15770 16009
+ 15744 15952
refl 16011
law 16012
subst 16010 15744 11104 15835 16013
subst 15778 15953 15905 16008 16014
subst 15778 15905 15781 15950 16015
subst 15778 15781 15782 15902 16016
subst 15772 113 17 15777 16017
subst 15762 1044 127 15767 16018
mp 15758 15759 16019
intro 16020
mp 15755 1783 16021
intro 16022
gen 16023
mp 116 1783 16024
intro 16025
dne 16026
mp 15749 1783 16027
intro 16028
gen 16029
mp 131 1783 16030
intro 16031
dne 16032
intro 16033
intro 16034
gen 16035
gen 16036
gen 16037
gen 16038
mp 158 15743 16039
intro 16040
+ 278 112
+ 16042 1
= 16043 133
imp 16044 89
all 16045
imp 16046 89
+ 387 127
+ 16048 1
= 16049 16042
imp 16050 89
all 16051
imp 16052 89
+ 16042 8
= 16054 133
spec 16051 8 1783
+ 16048 18
= 16057 8017
+ 10112 1
= 16057 16059
= 16057 1
+ 112 278
+ 5 16062
+ 1 16063
+ 1044 113
+ 10112 783
= 1 16066
= 16066 1
+ 15786 8017
+ 15788 15708
= 16070 1
+ 1 16062
+ 5 16072
spec 32 16062 10598
+ 278 8017
+ 5 16075
+ 387 15708
+ 17 16077
= 16078 25
= 16077 1
+ 1 16042
+ 5 16048
= 16082 8
spec 10434 112 10435
refl 16081
law 16085
subst 16083 16042 16062 16084 16086
+ 387 8
+ 5 7752
= 16088 16089
+ 1083 8
+ 5 7767
= 16091 16092
all 16093
spec 34 278 1783
spec 16094 1 16095
spec 16090 112 16096
subst 16080 16081 16072 16087 16097
refl 16076
law 16099
subst 16079 16075 16072 16098 16100
+ 15788 1
+ 17 7752
= 16102 16103
spec 10229 278 10230
spec 16104 8017 16105
subst 16071 16076 16073 16101 16106
subst 16071 16073 16064 16074 16107
+ 15786 113
+ 15788 783
= 16110 16102
refl 16109
law 16112
subst 16111 113 8017 15349 16113
+ 1 783
= 16066 16115
refl 16065
law 16117
subst 16116 1044 15786 15896 16118
subst 16068 16109 16069 16114 16119
subst 16068 16069 16064 16108 16120
subst 16067 16065 16064 16121 16118
+ 16062 13
+ 127 387
+ 16124 10281
= 16125 1
+ 1 15786
+ 112 16127
+ 5 15788
+ 127 16129
= 16130 1
+ 112 15786
+ 1 16132
+ 127 15788
+ 5 16134
= 16135 8
= 5942 15694
spec 10741 5 10742
spec 16137 278 16138
refl 16133
law 16140
subst 16136 16132 16063 16139 16141
spec 10751 15786 10752
subst 16131 16133 16064 16142 16143
+ 278 13
+ 112 16145
+ 387 10281
+ 127 16147
= 16148 128
= 16147 1
+ 1 1044
+ 5 10112
= 16152 8
refl 16151
law 16154
subst 16153 1044 15786 15896 16155
spec 16090 5 16096
subst 16150 16151 16127 16156 16157
refl 16146
law 16159
subst 16149 16145 16127 16158 16160
+ 16124 1
+ 127 7752
= 16162 16163
+ 1044 1
= 16165 10738
all 16166
spec 23 112 1783
spec 16167 278 16168
spec 16164 13 16169
subst 16126 16146 16128 16161 16170
subst 16126 16128 16064 16144 16171
+ 16062 8
+ 16124 18
= 16174 16162
refl 16173
law 16176
subst 16175 8 13 10540 16177
+ 1 18
= 16057 16179
refl 16054
law 16181
subst 16180 16042 16062 16084 16182
subst 16061 16173 16123 16178 16183
subst 16061 16123 16064 16172 16184
subst 16061 16064 16065 16122 16185
subst 16060 113 17 15777 16186
subst 16058 1044 127 15767 16187
mp 16055 16056 16188
intro 16189
mp 16053 1783 16190
intro 16191
gen 16192
mp 116 1783 16193
intro 16194
dne 16195
mp 16047 1783 16196
intro 16197
gen 16198
mp 131 1783 16199
intro 16200
dne 16201
intro 16202
intro 16203
gen 16204
gen 16205
gen 16206
gen 16207
mp 145 16041 16208
intro 16209
= 10749 17
spec 15103 8 1783
+ 278 18
= 16213 1
= 16213 13
= 1 7676
subst 16216 783 112 1783 7829
refl 112
law 16218
subst 12164 112 783 16217 16219
+ 1 15708
+ 7676 5
= 1 16222
= 16222 1
+ 8014 5
= 16225 1
+ 5 9088
spec 32 127 10598
+ 17 1044
= 16229 25
spec 10505 1 10506
refl 10750
law 16232
subst 16230 128 9088 16231 16233
+ 8014 1
+ 17 3629
= 16235 16236
spec 10229 127 10230
spec 16237 1 16238
subst 16226 10750 16227 16234 16239
subst 16226 16227 16221 16228 16240
= 16222 13
spec 10505 5 10506
refl 11056
law 16244
subst 16242 783 15708 16243 16245
subst 16224 15717 16221 16241 16246
subst 16223 11056 16221 16247 16245
+ 127 13
+ 278 10281
= 16250 1
+ 5 7676
= 16252 8
refl 16115
law 16254
subst 16253 783 15708 16243 16255
all 16090
spec 34 127 1783
spec 16257 1 16258
spec 10740 5 16259
subst 16251 16115 16221 16256 16260
= 16213 3629
refl 10749
law 16263
subst 16262 8 13 10540 16264
subst 16214 16249 16221 16261 16265
subst 16214 16221 11056 16248 16266
subst 16215 783 112 16220 16267
subst 16214 113 17 15777 16268
mp 16211 16212 16269
intro 16270
mp 15105 1783 16271
intro 16272
gen 16273
mp 116 1783 16274
intro 16275
dne 16276
mp 9798 1783 16277
intro 16278
gen 16279
mp 116 1783 16280
intro 16281
dne 16282
intro 16283
intro 16284
gen 16285
gen 16286
gen 16287
mp 126 16210 16288
intro 16289
= 12943 1
spec 106 0 1783
= 12945 1
subst 16293 5 1 1783 12949
mp 16291 16292 16294
intro 16295
intro 16296
gen 16297
gen 16298
mp 111 16290 16299
intro 16300
= 12970 193
spec 100 51 1783
= 1 6
subst 16304 193 311 12989 15504
subst 12974 311 193 16305 12972
mp 16302 16303 16306
intro 16307
gen 16308
mp 103 16301 16309
intro 16310
spec 95 1 1783
spec 3 1 1783
mp 3 16312 16313
intro 16314
gen 16315
mp 98 16311 16316
intro 16317
= 12975 1
spec 90 0 1783
mp 16319 16320 12979
intro 16321
gen 16322
mp 93 16318 16323
intro 16324
* 69 193
* 5 193
* 17 16327
= 16326 16328
imp 84 16329
all 16330
* 59 0
* 1 0
* 5 16333
= 16332 16334
ind 84
* 69 0
= 16337 1
* 5 0
* 17 0
= 16340 70
= 1 16339
mul0 1
law 16343
refl 16333
law 16345
subst 16342 16333 0 16344 16346
refl 16339
law 16348
subst 16341 0 16333 16347 16349
= 1 16340
mul0 5
law 16352
subst 16351 16339 0 16353 16349
subst 14506 16339 16334 16350 16354
mul0 59
law 16356
subst 16338 0 16334 16355 16357
mp 16335 16336 16358
* 469 6
= 16360 1
+ 82 69
* 469 5
+ 16363 469
= 16364 1
+ 83 69
+ 13665 469
= 16367 1
+ 59 5
* 17 16369
+ 69 17
* 112 16371
= 16372 840
* 17 6
= 1 16374
mulS 5 1
law 16376
refl 16327
law 16378
subst 16375 16327 16369 16377 16379
refl 16370
law 16381
subst 16373 16369 16327 16380 16382
= 1 16372
+ 69 1
* 112 16385
+ 13665 840
= 16386 16387
spec 11192 59 11193
spec 16388 5 16389
subst 16384 16370 16366 16390 16382
subst 16368 16370 16328 16383 16391
= 16364 12727
refl 16362
law 16394
subst 16393 82 83 1783 16395
subst 16365 16366 16328 16392 16396
mulS 69 1
law 16398
subst 16361 16362 16328 16397 16399
intro 16400
gen 16401
mp 16331 16359 16402
gen 16403
gen 16404
mp 87 16325 16405
intro 16406
+ 112 17
* 16408 5
= 16409 1
* 1 18
* 5 16408
= 16412 1
+ 12330 64
+ 10965 10989
= 16415 1
+ 70 64
+ 148 10989
+ 148 1
= 16418 16419
spec 66 1 1783
spec 65 5 16421
refl 16417
law 16423
subst 16420 64 59 16422 16424
+ 1 10989
= 16415 16426
spec 65 17 16421
refl 16414
law 16429
subst 16427 12330 70 16428 16430
subst 16416 16417 77 16425 16431
* 5 113
+ 10965 59
= 16433 16434
spec 73 17 10377
spec 16435 5 16436
subst 16413 16414 77 16432 16437
* 16408 1
* 1 16408
= 16439 16440
spec 66 18 1783
spec 16441 1 16442
subst 16410 16411 77 16438 16443
gen 16444
gen 16445
gen 16446
mp 81 16407 16447
intro 16448
* 17 15528
* 17 193
+ 69 16451
= 16450 16452
imp 72 16453
all 16454
* 5 12975
+ 59 16339
= 16456 16457
ind 72
* 17 12943
= 16460 1
= 69 1
+ 59 0
+ 69 0
= 16464 16385
refl 16463
law 16466
subst 16465 0 16339 16354 16467
= 1 16464
add0 59
law 16470
subst 16469 16463 59 16471 16467
subst 16462 16463 16457 16468 16472
= 16460 70
refl 16456
law 16475
subst 16474 12975 1 12979 16476
subst 16461 59 16457 16473 16477
mp 16458 16459 16478
* 112 15542
= 16480 1
* 17 9
* 112 678
= 16483 1
+ 68 17
* 112 18
+ 16486 112
= 16487 1
+ 71 17
+ 469 148
+ 16490 112
= 16491 1
+ 70 17
+ 69 16493
+ 148 112
+ 469 16495
= 16496 470
* 112 6
= 1 16498
mulS 17 1
law 16500
refl 16451
law 16502
subst 16499 16451 16493 16501 16503
refl 16494
law 16505
subst 16497 16493 16451 16504 16506
+ 16490 1
+ 469 16419
= 16508 16509
+ 10960 5
+ 16511 1
+ 10960 8
= 16512 16513
all 16514
spec 23 69 1783
spec 16515 70 16516
spec 16510 17 16517
subst 16492 16494 16452 16507 16518
= 16487 8017
refl 16485
law 16521
subst 16520 68 71 1783 16522
subst 16488 16489 16452 16519 16523
mulS 17 8
law 16525
subst 16484 16485 16452 16524 16526
= 16480 840
addS 5 1
law 16529
refl 16450
law 16531
subst 16528 15528 9 16530 16532
subst 16481 16482 16452 16527 16533
intro 16534
gen 16535
mp 16455 16479 16536
gen 16537
gen 16538
mp 75 16449 16539
intro 16540
= 16327 14532
imp 65 16542
all 16543
= 16333 48
ind 65
= 16339 1
* 0 5
= 1 16548
spec 49 1 1783
refl 48
law 16551
subst 16549 48 0 16550 16552
subst 16547 0 48 16553 16344
mp 16545 16546 16554
= 16374 1
= 16371 1
+ 64 5
* 6 17
= 1 16559
spec 62 1 1783
spec 61 5 16561
refl 14532
law 16563
subst 16560 14532 16558 16562 16564
= 16371 42
refl 16369
law 16567
subst 16566 59 64 1783 16568
subst 16557 16558 14532 16565 16569
subst 16556 16369 14532 16570 16377
intro 16571
gen 16572
mp 16544 16555 16573
gen 16574
mp 67 16541 16575
intro 16576
* 6 193
+ 16327 193
= 16578 16579
imp 61 16580
all 16581
+ 16333 0
= 14656 16583
ind 61
= 14660 1
+ 16339 0
= 1 16587
add0 16333
law 16589
refl 16583
law 16591
subst 16588 16583 16333 16590 16592
subst 14506 16333 16583 16593 16347
subst 16586 0 16583 16594 14664
mp 16584 16585 16595
* 168 6
= 16597 1
+ 255 168
= 16599 1
+ 60 6
+ 69 5
+ 16602 168
= 16603 1
+ 60 5
s 16605
+ 16602 17
s 16607
= 16608 1
+ 16369 1
s 16610
+ 16371 5
s 16612
= 16613 1
+ 16369 193
+ 16371 6
= 16616 15530
refl 16615
law 16618
subst 16617 16369 16327 16380 16619
= 1 16616
addS 16369 1
law 16622
subst 16621 16615 16611 16623 16619
subst 16614 16615 16579 16620 16624
= 16608 193
+ 16602 1
+ 16385 5
= 16627 16628
+ 1027 1
+ 470 5
= 16630 16631
all 16632
spec 29 59 1783
spec 16633 1 16634
spec 16629 5 16635
refl 16606
law 16637
subst 16626 16605 16610 16636 16638
subst 16609 16611 16579 16625 16639
addS 60 5
law 16641
subst 16604 16606 16579 16640 16642
= 16599 15534
subst 16644 58 60 1783 14786
subst 16600 16601 16579 16643 16645
mulS 6 1
law 16647
subst 16598 14784 16579 16646 16648
intro 16649
gen 16650
mp 16582 16596 16651
gen 16652
mp 63 16577 16653
intro 16654
* 51 193
= 16656 193
imp 56 16657
all 16658
* 51 0
= 16660 0
ind 56
mul0 51
law 16663
mp 16661 16662 16664
* 51 6
= 16666 1
+ 55 51
+ 219 51
= 16669 1
+ 55 0
s 16671
+ 219 0
s 16673
= 16674 1
s 55
= 220 193
refl 16676
law 16678
subst 16677 55 1 1783 16679
= 16674 193
add0 55
law 16682
refl 16672
law 16684
subst 16681 16671 55 16683 16685
subst 16675 16676 193 16680 16686
addS 55 0
law 16688
subst 16670 16672 193 16687 16689
mulS 51 1
law 16691
subst 16667 16668 193 16690 16692
intro 16693
gen 16694
mp 16659 16665 16695
mp 57 16655 16696
intro 16697
= 10323 1
+ 16333 1
+ 16339 5
= 16701 1
= 16701 13
refl 16700
law 16704
subst 16703 16333 0 16344 16705
subst 16702 2 1 16313 16706
mulS 1 0
law 16708
subst 16699 16700 1 16707 16709
gen 16710
mp 54 16698 16711
intro 16712
* 0 193
= 16714 0
imp 49 16715
all 16716
* 0 0
= 16718 0
ind 49
mul0 0
law 16721
mp 16719 16720 16722
* 0 6
= 16724 1
+ 48 0
+ 16548 0
= 16727 1
add0 48
law 16729
subst 16728 48 0 1783 16730
mulS 0 1
law 16732
subst 16725 16726 0 16731 16733
intro 16734
gen 16735
mp 16717 16723 16736
mp 50 16713 16737
intro 16738
= 113 25
imp 16740 9085
= 128 8
= 127 5
imp 16742 16743
all 16744
spec 40 17 1783
spec 16745 5 16746
spec 16741 1 16747
= 135 1
= 15590 1
spec 14 5 12971
subst 16750 13 8 16751 1783
subst 16749 42 8 16752 15626
mp 36 16748 16753
intro 16754
gen 16755
gen 16756
gen 16757
mp 47 16739 16758
intro 16759
+ 17 193
= 16761 15528
imp 16762 37
imp 38 16763
all 16764
= 12943 12975
imp 16766 104
ind 38
subst 16293 12975 1 12979 1783
subst 8625 12943 1 16769 15547
intro 16770
mp 16767 16768 16771
= 15585 9
inj 25 8
law 16774
+ 112 6
= 16776 1
subst 16777 15528 9 16530 1783
= 1 16776
addS 17 1
law 16780
refl 16761
law 16782
subst 16779 16761 15585 16781 16783
subst 15588 16761 9 16778 16784
mp 16773 16775 16785
mp 36 1783 16786
intro 16787
intro 16788
gen 16789
mp 16765 16772 16790
gen 16791
gen 16792
mp 41 16760 16793
intro 16794
+ 112 18
= 16796 1
+ 16408 5
= 16798 1
+ 10281 1
+ 17 112
+ 16801 1
= 16802 11034
spec 10229 17 10230
spec 16803 1 16804
= 16798 13
spec 8018 5 8019
refl 19
law 16808
subst 16806 18 10281 16807 16809
subst 16799 16800 31 16805 16810
= 1 16798
+ 16408 1
= 16813 784
spec 11058 5 11059
spec 16814 1 16815
subst 16812 19 20 16816 16809
subst 16797 19 31 16811 16817
gen 16818
gen 16819
gen 16820
mp 35 16795 16821
intro 16822
+ 17 13
+ 135 17
= 1 16825
spec 11058 1 11059
spec 10228 5 16827
refl 26
law 16829
subst 16826 26 16824 16828 16830
= 16796 113
refl 20
law 16833
subst 16832 8 13 10540 16834
subst 16797 16824 26 16831 16835
subst 16799 20 26 16836 16816
gen 16837
gen 16838
gen 16839
mp 30 16823 16840
intro 16841
+ 18 193
+ 17 15528
= 16843 16844
imp 21 16845
all 16846
+ 8 0
+ 5 12975
= 16848 16849
ind 21
+ 18 0
= 16852 1
= 18 25
= 1 12943
refl 12975
law 16856
subst 16855 12975 1 12979 16857
refl 8
law 16859
subst 16854 1 12975 16858 16860
add0 8
law 16862
subst 16853 8 16849 16861 16863
mp 16850 16851 16864
+ 16408 6
= 16866 1
s 19
s 16798
= 16869 1
s 20
s 16796
= 16872 1
+ 17 9
+ 112 678
= 16875 113
= 1 15542
subst 16877 15528 9 16530 15558
refl 16874
law 16879
subst 16876 9 15528 16878 16880
= 1 16875
addS 17 8
law 16883
subst 16882 16874 16871 16884 16880
subst 16873 16874 16844 16881 16885
= 16869 193
refl 16868
law 16888
subst 16887 19 20 1783 16889
subst 16870 16871 16844 16886 16890
addS 18 1
law 16892
subst 16867 16868 16844 16891 16893
intro 16894
gen 16895
mp 16847 16865 16896
gen 16897
gen 16898
mp 24 16842 16899
intro 16900
= 15528 12913
imp 14 16902
all 16903
= 12975 2
ind 14
+ 0 5
= 1 16907
refl 2
law 16909
subst 16908 2 1 16313 16910
subst 16291 1 2 16911 12979
mp 16905 16906 16912
= 678 1
s 13
= 1 12916
spec 11 1 1783
spec 10 5 16917
subst 16916 12913 16915 16918 12991
= 678 193
refl 9
law 16921
subst 16920 8 13 1783 16922
subst 16914 16915 12913 16919 16923
subst 15543 9 12913 16924 16530
intro 16925
gen 16926
mp 16904 16913 16927
gen 16928
mp 16 16901 16929
intro 16930
+ 6 193
s 15528
= 16932 16933
imp 10 16934
all 16935
+ 193 0
= 16937 12976
ind 10
+ 6 0
= 16940 1
subst 15479 1 12975 16858 15504
add0 193
law 16943
subst 16941 193 12976 16942 16944
mp 16938 16939 16945
+ 168 6
= 16947 1
s 7
s 12919
= 16950 1
s 9
s 678
= 16953 193
refl 16952
law 16955
subst 16954 9 15528 16878 16956
= 16950 193
refl 16949
law 16959
subst 16958 7 9 1783 16960
subst 16951 16952 16933 16957 16961
addS 6 1
law 16963
subst 16948 16949 16933 16962 16964
intro 16965
gen 16966
mp 16936 16946 16967
gen 16968
mp 12 16931 16969
intro 16970
+ 0 193
= 16972 193
imp 3 16973
all 16974
+ 0 0
= 16976 0
ind 3
add0 0
law 16979
mp 16977 16978 16980
+ 0 6
= 16982 1
s 2
s 16907
= 16985 193
refl 16984
law 16987
subst 16986 2 1 1783 16988
addS 0 1
law 16990
subst 16983 16984 193 16989 16991
intro 16992
gen 16993
mp 16975 16981 16994
mp 4 16971 16995"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 15
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 5
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 1
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 5
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 7
theorem result7 : part7.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part7.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 15 result1
    (link Peanis.Theory.pa target part1.rest 5 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 1 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 7 result7 bodyOk))))))))
theorem exportedNegative :
    (Peanis.negative target).denote Peanis.emptyEnv :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (Peanis.translate target).denote Peanis.emptyEnv :=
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
