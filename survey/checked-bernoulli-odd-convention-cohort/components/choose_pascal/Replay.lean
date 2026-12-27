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
  peanis_table% "v n3
s 0
v n2
+ 1 2
v n4
= 3 4
v n5
s 6
v n0
+ 7 8
= 9 4
bot
imp 10 11
all 12
imp 13 11
v n1
z
= 15 16
imp 14 17
+ 4 8
= 19 6
imp 20 11
all 21
imp 22 11
v n7
+ 24 0
v n8
= 25 26
s 16
s 28
+ 29 8
* 28 15
s 31
= 30 32
imp 33 11
all 34
imp 35 11
* 8 32
+ 37 28
= 2 38
imp 39 11
all 40
imp 41 11
imp 42 11
imp 36 43
imp 44 11
s 2
+ 46 8
v n13
= 47 48
imp 49 11
all 50
imp 51 11
s 15
+ 53 8
* 46 0
s 55
= 54 56
imp 57 11
all 58
imp 59 11
* 8 56
+ 61 15
= 4 62
imp 63 11
all 64
imp 65 11
imp 66 11
imp 60 67
imp 68 11
* 46 15
s 70
+ 71 8
s 46
* 73 0
s 74
= 72 75
imp 76 11
all 77
imp 78 11
* 8 75
+ 80 70
= 4 81
imp 82 11
all 83
imp 84 11
imp 85 11
imp 79 86
imp 87 11
imp 69 88
imp 52 89
all 90
all 91
v n11
s 93
* 94 15
s 95
= 9 96
imp 97 11
all 98
imp 99 11
* 8 96
+ 101 6
= 2 102
imp 103 11
all 104
imp 105 11
imp 106 11
imp 100 107
imp 108 11
imp 109 11
imp 92 110
imp 111 11
imp 112 11
imp 45 113
imp 114 11
imp 115 11
all 116
imp 117 11
imp 118 11
all 119
imp 120 11
v n12
= 47 122
imp 123 11
all 124
imp 125 11
imp 126 89
all 127
all 128
s 4
+ 130 8
v n10
s 132
* 133 15
s 134
= 131 135
imp 136 11
all 137
imp 138 11
* 8 135
+ 140 4
= 2 141
imp 142 11
all 143
imp 144 11
imp 145 11
imp 139 146
imp 147 11
imp 148 11
imp 129 149
imp 150 11
imp 151 11
imp 45 152
imp 153 11
imp 154 11
all 155
imp 156 11
imp 157 11
all 158
imp 159 11
= 47 26
imp 161 11
all 162
imp 163 11
imp 164 89
all 165
all 166
+ 1 8
v n6
s 169
* 170 15
s 171
= 168 172
imp 173 11
all 174
imp 175 11
* 8 172
+ 177 0
= 2 178
imp 179 11
all 180
imp 181 11
imp 182 11
imp 176 183
imp 184 11
imp 185 11
imp 167 186
imp 187 11
imp 188 11
imp 45 189
imp 190 11
imp 191 11
all 192
imp 193 11
imp 194 11
all 195
imp 196 11
* 15 8
* 198 6
= 199 2
imp 200 11
imp 197 201
imp 202 11
imp 203 11
imp 160 204
imp 205 11
imp 206 11
imp 121 207
imp 208 11
imp 209 11
imp 27 210
imp 211 11
imp 212 11
all 213
imp 214 11
imp 215 11
all 216
imp 217 11
imp 218 11
all 219
imp 220 11
imp 221 11
all 222
imp 223 11
imp 23 224
imp 225 11
imp 18 226
imp 227 11
= 9 130
imp 229 11
all 230
imp 231 11
= 8 16
imp 232 233
= 131 6
imp 235 11
all 236
imp 237 11
s 24
+ 239 0
= 240 26
s 122
= 47 242
imp 243 11
all 244
imp 245 11
imp 246 89
all 247
all 248
s 133
* 250 15
s 251
= 131 252
imp 253 11
all 254
imp 255 11
* 8 252
+ 257 4
= 2 258
imp 259 11
all 260
imp 261 11
imp 262 11
imp 256 263
imp 264 11
imp 265 11
imp 249 266
imp 267 11
imp 268 11
imp 45 269
imp 270 11
imp 271 11
all 272
imp 273 11
imp 274 11
all 275
imp 276 11
* 198 4
= 278 2
imp 279 11
imp 197 280
imp 281 11
imp 282 11
imp 277 283
imp 284 11
imp 285 11
imp 121 286
imp 287 11
imp 288 11
imp 241 289
imp 290 11
imp 291 11
all 292
imp 293 11
imp 294 11
all 295
imp 296 11
imp 297 11
all 298
imp 299 11
imp 300 11
all 301
imp 302 11
imp 238 303
imp 304 11
imp 234 305
imp 306 11
s 7
+ 308 8
= 309 130
imp 310 11
all 311
imp 312 11
+ 15 8
= 314 16
imp 313 315
= 131 7
imp 317 11
all 318
imp 319 11
s 26
= 240 321
s 48
= 47 323
imp 324 11
all 325
imp 326 11
imp 327 89
all 328
all 329
s 94
* 331 15
s 332
= 9 333
imp 334 11
all 335
imp 336 11
* 8 333
+ 338 6
= 2 339
imp 340 11
all 341
imp 342 11
imp 343 11
imp 337 344
imp 345 11
imp 346 11
imp 330 347
imp 348 11
imp 349 11
imp 45 350
imp 351 11
imp 352 11
all 353
imp 354 11
imp 355 11
all 356
imp 357 11
+ 6 4
* 198 359
= 360 2
imp 361 11
imp 197 362
imp 363 11
imp 364 11
imp 277 365
imp 366 11
imp 367 11
imp 358 368
imp 369 11
imp 370 11
imp 322 371
imp 372 11
imp 373 11
all 374
imp 375 11
imp 376 11
all 377
imp 378 11
imp 379 11
all 380
imp 381 11
imp 382 11
all 383
imp 384 11
imp 320 385
imp 386 11
imp 316 387
imp 388 11
imp 307 389
imp 228 390
imp 5 391
all 392
all 393
all 394
all 395
all 396
= 131 0
imp 398 11
all 399
imp 400 11
imp 401 17
+ 0 8
= 403 4
imp 404 11
all 405
imp 406 11
+ 169 0
= 408 24
= 9 135
imp 410 11
all 411
imp 412 11
+ 140 6
= 2 414
imp 415 11
all 416
imp 417 11
imp 418 11
imp 413 419
imp 420 11
imp 421 11
imp 129 422
imp 423 11
imp 424 11
imp 45 425
imp 426 11
imp 427 11
all 428
imp 429 11
imp 430 11
all 431
imp 432 11
= 47 93
imp 434 11
all 435
imp 436 11
imp 437 89
all 438
all 439
v n9
s 441
* 442 15
s 443
= 131 444
imp 445 11
all 446
imp 447 11
* 8 444
+ 449 4
= 2 450
imp 451 11
all 452
imp 453 11
imp 454 11
imp 448 455
imp 456 11
imp 457 11
imp 440 458
imp 459 11
imp 460 11
imp 45 461
imp 462 11
imp 463 11
all 464
imp 465 11
imp 466 11
all 467
imp 468 11
imp 469 204
imp 470 11
imp 471 11
imp 433 472
imp 473 11
imp 474 11
imp 409 475
imp 476 11
imp 477 11
all 478
imp 479 11
imp 480 11
all 481
imp 482 11
imp 483 11
all 484
imp 485 11
imp 486 11
all 487
imp 488 11
imp 407 489
imp 490 11
imp 402 491
imp 492 11
imp 401 233
imp 469 283
imp 495 11
imp 496 11
imp 433 497
imp 498 11
imp 499 11
imp 409 500
imp 501 11
imp 502 11
all 503
imp 504 11
imp 505 11
all 506
imp 507 11
imp 508 11
all 509
imp 510 11
imp 511 11
all 512
imp 513 11
imp 407 514
imp 515 11
imp 494 516
imp 517 11
= 15 8
imp 518 519
imp 493 520
all 521
all 522
all 523
all 524
= 131 1
imp 526 11
all 527
imp 528 11
imp 529 233
= 168 4
imp 531 11
all 532
imp 533 11
+ 170 0
= 535 24
= 47 94
imp 537 11
all 538
imp 539 11
imp 540 89
all 541
all 542
s 442
* 544 15
s 545
= 131 546
imp 547 11
all 548
imp 549 11
* 8 546
+ 551 4
= 2 552
imp 553 11
all 554
imp 555 11
imp 556 11
imp 550 557
imp 558 11
imp 559 11
imp 543 560
imp 561 11
imp 562 11
imp 45 563
imp 564 11
imp 565 11
all 566
imp 567 11
imp 568 11
all 569
imp 570 11
imp 571 283
imp 572 11
imp 573 11
imp 433 574
imp 575 11
imp 576 11
imp 536 577
imp 578 11
imp 579 11
all 580
imp 581 11
imp 582 11
all 583
imp 584 11
imp 585 11
all 586
imp 587 11
imp 588 11
all 589
imp 590 11
imp 534 591
imp 592 11
imp 530 593
imp 594 11
s 130
+ 596 8
= 597 1
imp 598 11
all 599
imp 600 11
imp 601 315
= 168 130
imp 603 11
all 604
imp 605 11
= 535 239
= 9 252
imp 608 11
all 609
imp 610 11
+ 257 6
= 2 612
imp 613 11
all 614
imp 615 11
imp 616 11
imp 611 617
imp 618 11
imp 619 11
imp 249 620
imp 621 11
imp 622 11
imp 45 623
imp 624 11
imp 625 11
all 626
imp 627 11
imp 628 11
all 629
imp 630 11
imp 571 365
imp 632 11
imp 633 11
imp 631 634
imp 635 11
imp 636 11
imp 607 637
imp 638 11
imp 639 11
all 640
imp 641 11
imp 642 11
all 643
imp 644 11
imp 645 11
all 646
imp 647 11
imp 648 11
all 649
imp 650 11
imp 606 651
imp 652 11
imp 602 653
imp 654 11
imp 595 655
imp 493 656
all 657
all 658
all 659
all 660
imp 525 661
imp 397 662"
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
= 7 17
imp 216 89
all 217
imp 218 89
imp 200 219
all 220
all 221
imp 186 89
imp 223 204
all 224
all 225
s 112
+ 227 17
= 228 127
v n5
s 230
+ 231 1
= 232 127
imp 233 89
all 234
imp 235 89
= 5 0
imp 236 237
= 128 230
imp 239 89
all 240
imp 241 89
v n7
+ 243 112
v n8
= 244 245
s 51
+ 247 1
* 51 5
s 249
= 248 250
imp 251 89
all 252
imp 253 89
* 1 250
+ 255 51
= 17 256
imp 257 89
all 258
imp 259 89
imp 260 89
imp 254 261
imp 262 89
v n13
= 169 264
imp 265 89
all 266
imp 267 89
* 168 112
s 269
= 7 270
imp 271 89
all 272
imp 273 89
* 1 270
+ 275 5
= 127 276
imp 277 89
all 278
imp 279 89
imp 280 89
imp 274 281
imp 282 89
* 168 5
s 284
+ 285 1
s 168
* 287 112
s 288
= 286 289
imp 290 89
all 291
imp 292 89
* 1 289
+ 294 284
= 127 295
imp 296 89
all 297
imp 298 89
imp 299 89
imp 293 300
imp 301 89
imp 283 302
imp 268 303
all 304
all 305
v n11
s 307
* 308 5
s 309
= 232 310
imp 311 89
all 312
imp 313 89
* 1 310
+ 315 230
= 17 316
imp 317 89
all 318
imp 319 89
imp 320 89
imp 314 321
imp 322 89
imp 323 89
imp 306 324
imp 325 89
imp 326 89
imp 263 327
imp 328 89
imp 329 89
all 330
imp 331 89
imp 332 89
all 333
imp 334 89
v n12
= 169 336
imp 337 89
all 338
imp 339 89
imp 340 303
all 341
all 342
s 127
+ 344 1
v n10
s 346
* 347 5
s 348
= 345 349
imp 350 89
all 351
imp 352 89
* 1 349
+ 354 127
= 17 355
imp 356 89
all 357
imp 358 89
imp 359 89
imp 353 360
imp 361 89
imp 362 89
imp 343 363
imp 364 89
imp 365 89
imp 263 366
imp 367 89
imp 368 89
all 369
imp 370 89
imp 371 89
all 372
imp 373 89
= 169 245
imp 375 89
all 376
imp 377 89
imp 378 303
all 379
all 380
+ 227 1
v n6
s 383
* 384 5
s 385
= 382 386
imp 387 89
all 388
imp 389 89
* 1 386
+ 391 112
= 17 392
imp 393 89
all 394
imp 395 89
imp 396 89
imp 390 397
imp 398 89
imp 399 89
imp 381 400
imp 401 89
imp 402 89
imp 263 403
imp 404 89
imp 405 89
all 406
imp 407 89
imp 408 89
all 409
imp 410 89
* 59 230
= 412 17
imp 413 89
imp 411 414
imp 415 89
imp 416 89
imp 374 417
imp 418 89
imp 419 89
imp 335 420
imp 421 89
imp 422 89
imp 246 423
imp 424 89
imp 425 89
all 426
imp 427 89
imp 428 89
all 429
imp 430 89
imp 431 89
all 432
imp 433 89
imp 434 89
all 435
imp 436 89
imp 242 437
imp 438 89
imp 238 439
imp 440 89
= 232 344
imp 442 89
all 443
imp 444 89
imp 445 191
= 345 230
imp 447 89
all 448
imp 449 89
s 243
+ 451 112
= 452 245
s 336
= 169 454
imp 455 89
all 456
imp 457 89
imp 458 303
all 459
all 460
s 347
* 462 5
s 463
= 345 464
imp 465 89
all 466
imp 467 89
* 1 464
+ 469 127
= 17 470
imp 471 89
all 472
imp 473 89
imp 474 89
imp 468 475
imp 476 89
imp 477 89
imp 461 478
imp 479 89
imp 480 89
imp 263 481
imp 482 89
imp 483 89
all 484
imp 485 89
imp 486 89
all 487
imp 488 89
* 59 127
= 490 17
imp 491 89
imp 411 492
imp 493 89
imp 494 89
imp 489 495
imp 496 89
imp 497 89
imp 335 498
imp 499 89
imp 500 89
imp 453 501
imp 502 89
imp 503 89
all 504
imp 505 89
imp 506 89
all 507
imp 508 89
imp 509 89
all 510
imp 511 89
imp 512 89
all 513
imp 514 89
imp 450 515
imp 516 89
imp 446 517
imp 518 89
s 231
+ 520 1
= 521 344
imp 522 89
all 523
imp 524 89
= 8 0
imp 525 526
= 345 231
imp 528 89
all 529
imp 530 89
s 245
= 452 532
s 264
= 169 534
imp 535 89
all 536
imp 537 89
imp 538 303
all 539
all 540
s 308
* 542 5
s 543
= 232 544
imp 545 89
all 546
imp 547 89
* 1 544
+ 549 230
= 17 550
imp 551 89
all 552
imp 553 89
imp 554 89
imp 548 555
imp 556 89
imp 557 89
imp 541 558
imp 559 89
imp 560 89
imp 263 561
imp 562 89
imp 563 89
all 564
imp 565 89
imp 566 89
all 567
imp 568 89
+ 230 127
* 59 570
= 571 17
imp 572 89
imp 411 573
imp 574 89
imp 575 89
imp 489 576
imp 577 89
imp 578 89
imp 569 579
imp 580 89
imp 581 89
imp 533 582
imp 583 89
imp 584 89
all 585
imp 586 89
imp 587 89
all 588
imp 589 89
imp 590 89
all 591
imp 592 89
imp 593 89
all 594
imp 595 89
imp 531 596
imp 597 89
imp 527 598
imp 599 89
imp 519 600
imp 441 601
imp 229 602
all 603
all 604
all 605
all 606
all 607
imp 608 608
= 345 112
imp 610 89
all 611
imp 612 89
imp 613 237
= 113 127
imp 615 89
all 616
imp 617 89
+ 383 112
= 619 243
= 232 349
imp 621 89
all 622
imp 623 89
+ 354 230
= 17 625
imp 626 89
all 627
imp 628 89
imp 629 89
imp 624 630
imp 631 89
imp 632 89
imp 343 633
imp 634 89
imp 635 89
imp 263 636
imp 637 89
imp 638 89
all 639
imp 640 89
imp 641 89
all 642
imp 643 89
= 169 307
imp 645 89
all 646
imp 647 89
imp 648 303
all 649
all 650
v n9
s 652
* 653 5
s 654
= 345 655
imp 656 89
all 657
imp 658 89
* 1 655
+ 660 127
= 17 661
imp 662 89
all 663
imp 664 89
imp 665 89
imp 659 666
imp 667 89
imp 668 89
imp 651 669
imp 670 89
imp 671 89
imp 263 672
imp 673 89
imp 674 89
all 675
imp 676 89
imp 677 89
all 678
imp 679 89
imp 680 417
imp 681 89
imp 682 89
imp 644 683
imp 684 89
imp 685 89
imp 620 686
imp 687 89
imp 688 89
all 689
imp 690 89
imp 691 89
all 692
imp 693 89
imp 694 89
all 695
imp 696 89
imp 697 89
all 698
imp 699 89
imp 618 700
imp 701 89
imp 614 702
imp 703 89
imp 613 191
imp 680 495
imp 706 89
imp 707 89
imp 644 708
imp 709 89
imp 710 89
imp 620 711
imp 712 89
imp 713 89
all 714
imp 715 89
imp 716 89
all 717
imp 718 89
imp 719 89
all 720
imp 721 89
imp 722 89
all 723
imp 724 89
imp 618 725
imp 726 89
imp 705 727
imp 728 89
imp 729 104
imp 704 730
all 731
all 732
all 733
all 734
imp 735 735
= 169 0
imp 737 89
all 738
imp 739 89
imp 740 303
all 741
all 742
imp 263 89
imp 743 744
imp 745 89
imp 746 89
imp 263 747
imp 748 89
imp 749 89
all 750
imp 751 89
imp 752 89
all 753
imp 754 89
+ 51 1
= 756 6
imp 757 89
all 758
imp 759 89
all 760
= 756 17
imp 762 89
all 763
imp 764 89
= 756 5
imp 766 89
all 767
imp 768 89
= 756 69
imp 770 89
all 771
imp 772 89
imp 769 773
imp 765 774
all 775
all 776
* 112 1
= 778 17
imp 779 89
all 780
imp 781 89
= 778 69
imp 783 89
all 784
imp 785 89
imp 782 786
all 787
all 788
all 789
imp 173 108
all 791
all 792
= 25 69
imp 794 89
all 795
imp 796 89
imp 769 797
all 798
all 799
= 8 112
imp 801 89
all 802
imp 803 89
= 59 17
imp 805 89
all 806
imp 807 89
imp 804 808
imp 769 809
all 810
imp 121 89
imp 811 812
imp 813 89
imp 814 89
imp 769 815
imp 816 89
imp 817 89
all 818
imp 819 89
all 820
all 821
= 7 227
imp 823 89
all 824
imp 825 89
* 227 1
+ 827 5
= 828 17
imp 829 89
all 830
imp 831 89
imp 832 89
imp 826 833
imp 834 89
imp 835 89
all 836
imp 837 89
all 838
all 839
* 270 1
+ 841 5
= 842 127
imp 843 89
all 844
imp 845 89
imp 846 89
imp 274 847
imp 848 89
imp 849 283
all 850
all 851
all 852
all 853
imp 283 89
all 855
imp 856 89
all 857
all 858
all 859
imp 769 197
all 861
* 5 5
* 5 863
s 864
= 58 865
imp 866 89
all 867
imp 868 89
imp 769 869
all 870
* 112 17
* 872 59
* 148 70
= 873 874
all 875
all 876
all 877
all 878
= 756 127
imp 880 89
all 881
imp 882 89
= 8 127
imp 884 89
all 885
imp 886 89
= 59 230
imp 888 89
all 889
imp 890 89
imp 887 891
imp 769 892
all 893
= 25 112
imp 895 89
all 896
imp 897 89
* 168 230
s 899
* 900 5
* 227 230
s 902
* 903 1
s 904
= 901 905
imp 906 89
all 907
imp 908 89
imp 909 89
all 910
imp 911 89
imp 219 912
imp 898 913
imp 894 914
imp 883 915
all 916
all 917
all 918
all 919
s 70
* 5 921
+ 922 1
* 17 923
s 924
s 69
* 926 921
= 925 927
all 928
all 929
all 930
= 59 112
imp 932 89
all 933
imp 934 89
imp 204 935
imp 769 936
all 937
= 7 112
imp 939 89
all 940
imp 941 89
* 6 127
s 943
* 944 1
* 227 127
s 946
* 947 17
s 948
= 945 949
imp 950 89
all 951
imp 952 89
imp 942 953
all 954
imp 955 89
all 956
imp 957 89
imp 938 958
imp 765 959
all 960
all 961
s 827
+ 872 5
* 963 964
+ 17 965
* 1 964
+ 967 17
* 968 227
+ 969 5
= 966 970
all 971
all 972
all 973
all 974
= 169 947
imp 976 89
all 977
imp 978 89
* 1 947
+ 980 17
= 230 981
imp 982 89
all 983
imp 984 89
imp 985 89
imp 979 986
imp 987 89
* 947 1
= 989 5
imp 990 89
all 991
imp 992 89
+ 230 5
= 994 981
imp 995 89
all 996
imp 997 89
imp 998 89
imp 979 999
imp 1000 89
imp 993 1001
imp 988 1002
all 1003
all 1004
all 1005
all 1006
all 1007
= 756 112
imp 1009 89
all 1010
imp 1011 89
= 59 127
imp 1013 89
all 1014
imp 1015 89
imp 804 1016
imp 769 1017
all 1018
= 5 981
imp 1020 89
all 1021
imp 1022 89
imp 1023 89
imp 979 1024
imp 1025 89
= 169 230
imp 1027 89
all 1028
imp 1029 89
* 168 383
s 1031
= 7 1032
imp 1033 89
all 1034
imp 1035 89
* 1 1032
+ 1037 5
= 243 1038
imp 1039 89
all 1040
imp 1041 89
imp 1042 89
imp 1036 1043
imp 1044 89
= 112 1038
imp 1046 89
all 1047
imp 1048 89
imp 1049 89
imp 1036 1050
imp 1051 89
imp 1045 1052
imp 1030 1053
all 1054
all 1055
imp 1056 89
imp 1026 1057
imp 1058 89
imp 1059 89
all 1060
imp 1061 89
imp 804 1062
imp 1019 1063
imp 1012 1064
all 1065
all 1066
all 1067
all 1068
imp 283 887
all 1070
all 1071
all 1072
all 1073
* 344 5
+ 1075 112
= 1076 230
* 344 1
+ 1078 17
= 1079 230
imp 1080 204
imp 1077 1081
imp 531 1082
all 1083
all 1084
all 1085
all 1086
all 1087
all 1088
= 169 227
imp 1090 89
all 1091
imp 1092 89
+ 827 17
= 1094 127
imp 1095 89
all 1096
imp 1097 89
imp 1098 89
imp 1093 1099
imp 1100 89
= 828 127
imp 1102 89
all 1103
imp 1104 89
imp 1105 89
imp 826 1106
imp 1107 89
imp 1108 104
imp 1101 1109
all 1110
all 1111
all 1112
all 1113
imp 283 849
all 1115
all 1116
all 1117
all 1118
= 7 947
imp 1120 89
all 1121
imp 1122 89
+ 980 5
= 230 1124
imp 1125 89
all 1126
imp 1127 89
imp 1128 89
imp 1123 1129
imp 1130 89
imp 1131 104
imp 988 1132
all 1133
all 1134
all 1135
all 1136
all 1137
= 128 5
imp 1139 89
all 1140
imp 1141 89
* 168 127
s 1143
= 7 1144
imp 1145 89
all 1146
imp 1147 89
* 1 1144
+ 1149 5
= 112 1150
imp 1151 89
all 1152
imp 1153 89
imp 1154 89
imp 1148 1155
imp 1156 89
imp 1045 1157
imp 1030 1158
all 1159
all 1160
imp 1161 89
all 1162
imp 1163 89
imp 1142 1164
imp 811 1165
imp 769 1166
all 1167
all 1168
all 1169
all 1170
s 1075
= 382 1172
imp 1173 89
all 1174
imp 1175 89
* 1 1172
+ 1177 112
= 17 1178
imp 1179 89
all 1180
imp 1181 89
imp 1182 89
imp 1176 1183
imp 1184 89
= 169 383
imp 1186 89
all 1187
imp 1188 89
* 168 243
s 1190
= 7 1191
imp 1192 89
all 1193
imp 1194 89
* 1 1191
+ 1196 5
= 245 1197
imp 1198 89
all 1199
imp 1200 89
imp 1201 89
imp 1195 1202
imp 1203 89
imp 1204 283
imp 1189 1205
all 1206
all 1207
imp 1208 89
imp 1185 1209
imp 1210 89
imp 1211 89
all 1212
imp 1213 89
imp 1214 89
all 1215
imp 1216 89
all 1217
all 1218
all 1219
all 1220
* 168 245
s 1222
= 7 1223
imp 1224 89
all 1225
imp 1226 89
* 1 1223
+ 1228 5
= 652 1229
imp 1230 89
all 1231
imp 1232 89
imp 1233 89
imp 1227 1234
imp 1235 89
imp 1236 1045
imp 1030 1237
all 1238
all 1239
= 169 112
imp 1241 89
all 1242
imp 1243 89
= 230 1150
imp 1245 89
all 1246
imp 1247 89
imp 1248 89
imp 1148 1249
imp 1250 89
imp 1251 1045
imp 1244 1252
imp 1240 1253
all 1254
all 1255
all 1256
all 1257
all 1258
all 1259
all 1260
imp 1189 303
all 1262
all 1263
imp 1185 89
imp 1264 1265
imp 1266 89
imp 1267 89
imp 263 1268
imp 1269 89
imp 1270 89
all 1271
imp 1272 89
imp 1273 89
all 1274
imp 1275 89
= 169 384
imp 1277 89
all 1278
imp 1279 89
imp 1280 303
all 1281
all 1282
* 344 112
s 1284
+ 1285 1
s 344
* 1287 5
s 1288
= 1286 1289
imp 1290 89
all 1291
imp 1292 89
* 1 1289
+ 1294 1284
= 17 1295
imp 1296 89
all 1297
imp 1298 89
imp 1299 89
imp 1293 1300
imp 1301 89
imp 1302 89
imp 1283 1303
imp 1304 89
imp 1305 89
imp 263 1306
imp 1307 89
imp 1308 89
all 1309
imp 1310 89
imp 1311 89
all 1312
imp 1313 89
imp 1276 1314
all 1315
all 1316
imp 1276 89
all 1318
imp 1319 89
all 1320
+ 230 112
= 1322 383
= 232 655
imp 1324 89
all 1325
imp 1326 89
+ 660 230
= 17 1328
imp 1329 89
all 1330
imp 1331 89
imp 1332 89
imp 1327 1333
imp 1334 89
imp 1335 89
imp 651 1336
imp 1337 89
imp 1338 89
imp 263 1339
imp 1340 89
imp 1341 89
all 1342
imp 1343 89
imp 1344 89
all 1345
imp 1346 89
= 169 346
imp 1348 89
all 1349
imp 1350 89
imp 1351 303
all 1352
all 1353
* 532 5
s 1355
= 345 1356
imp 1357 89
all 1358
imp 1359 89
* 1 1356
+ 1361 127
= 17 1362
imp 1363 89
all 1364
imp 1365 89
imp 1366 89
imp 1360 1367
imp 1368 89
imp 1369 89
imp 1354 1370
imp 1371 89
imp 1372 89
imp 263 1373
imp 1374 89
imp 1375 89
all 1376
imp 1377 89
imp 1378 89
all 1379
imp 1380 89
+ 451 1
= 1382 383
imp 1383 89
all 1384
imp 1385 89
= 127 0
imp 1386 1387
+ 383 1
= 1389 243
imp 1390 89
all 1391
imp 1392 89
+ 652 112
= 1394 346
v n15
= 169 1396
imp 1397 89
all 1398
imp 1399 89
imp 1400 303
all 1401
all 1402
* 534 5
s 1404
= 232 1405
imp 1406 89
all 1407
imp 1408 89
* 1 1405
+ 1410 230
= 17 1411
imp 1412 89
all 1413
imp 1414 89
imp 1415 89
imp 1409 1416
imp 1417 89
imp 1418 89
imp 1403 1419
imp 1420 89
imp 1421 89
imp 263 1422
imp 1423 89
imp 1424 89
all 1425
imp 1426 89
imp 1427 89
all 1428
imp 1429 89
v n14
= 169 1431
imp 1432 89
all 1433
imp 1434 89
imp 1435 303
all 1436
all 1437
* 454 5
s 1439
= 345 1440
imp 1441 89
all 1442
imp 1443 89
* 1 1440
+ 1445 127
= 17 1446
imp 1447 89
all 1448
imp 1449 89
imp 1450 89
imp 1444 1451
imp 1452 89
imp 1453 89
imp 1438 1454
imp 1455 89
imp 1456 89
imp 263 1457
imp 1458 89
imp 1459 89
all 1460
imp 1461 89
imp 1462 89
all 1463
imp 1464 89
* 59 245
= 1466 17
imp 1467 89
imp 411 1468
imp 1469 89
imp 1470 89
imp 1465 1471
imp 1472 89
imp 1473 89
imp 1430 1474
imp 1475 89
imp 1476 89
imp 1395 1477
imp 1478 89
imp 1479 89
all 1480
imp 1481 89
imp 1482 89
all 1483
imp 1484 89
imp 1485 89
all 1486
imp 1487 89
imp 1488 89
all 1489
imp 1490 89
imp 1393 1491
imp 1492 89
imp 1388 1493
imp 1494 89
imp 491 1495
imp 411 1496
imp 1381 1497
imp 1347 1498
imp 1323 1499
all 1500
all 1501
all 1502
all 1503
all 1504
all 1505
all 1506
= 51 0
imp 180 1508
+ 127 112
= 1510 127
= 169 652
imp 1512 89
all 1513
imp 1514 89
imp 1515 303
all 1516
all 1517
* 451 5
s 1519
= 232 1520
imp 1521 89
all 1522
imp 1523 89
* 1 1520
+ 1525 230
= 17 1526
imp 1527 89
all 1528
imp 1529 89
imp 1530 89
imp 1524 1531
imp 1532 89
imp 1533 89
imp 1518 1534
imp 1535 89
imp 1536 89
imp 263 1537
imp 1538 89
imp 1539 89
all 1540
imp 1541 89
imp 1542 89
all 1543
imp 1544 89
= 345 1520
imp 1546 89
all 1547
imp 1548 89
+ 1525 127
= 17 1550
imp 1551 89
all 1552
imp 1553 89
imp 1554 89
imp 1549 1555
imp 1556 89
imp 1557 89
imp 1518 1558
imp 1559 89
imp 1560 89
imp 263 1561
imp 1562 89
imp 1563 89
all 1564
imp 1565 89
imp 1566 89
all 1567
imp 1568 89
* 59 51
= 1570 17
imp 1571 89
imp 411 1572
imp 1573 89
imp 1574 89
imp 1569 1575
imp 1576 89
imp 1577 89
imp 1545 1578
imp 1579 89
imp 1580 89
imp 1511 1581
imp 1582 89
imp 1583 89
all 1584
imp 1585 89
imp 1586 89
all 1587
imp 1588 89
imp 1589 89
all 1590
imp 1591 89
imp 1592 89
all 1593
imp 1594 89
imp 92 1595
imp 1596 89
imp 1509 1597
imp 1598 89
all 1599
= 382 17
imp 1601 89
all 1602
imp 1603 89
imp 1604 191
imp 1381 495
imp 1606 89
imp 1607 89
imp 1347 1608
imp 1609 89
imp 1610 89
imp 1323 1611
imp 1612 89
imp 1613 89
all 1614
imp 1615 89
imp 1616 89
all 1617
imp 1618 89
imp 1619 89
all 1620
imp 1621 89
imp 1622 89
all 1623
imp 1624 89
imp 898 1625
imp 1626 89
imp 1605 1627
imp 1628 89
imp 1629 191
imp 1604 1630
all 1631
all 1632
all 1633
= 0 0
imp 186 1635
= 1510 230
= 232 1356
imp 1638 89
all 1639
imp 1640 89
+ 1361 230
= 17 1642
imp 1643 89
all 1644
imp 1645 89
imp 1646 89
imp 1641 1647
imp 1648 89
imp 1649 89
imp 1354 1650
imp 1651 89
imp 1652 89
imp 263 1653
imp 1654 89
imp 1655 89
all 1656
imp 1657 89
imp 1658 89
all 1659
imp 1660 89
* 59 0
= 1662 17
imp 1663 89
imp 411 1664
imp 1665 89
imp 1666 89
imp 1569 1667
imp 1668 89
imp 1669 89
imp 1661 1670
imp 1671 89
imp 1672 89
imp 1637 1673
imp 1674 89
imp 1675 89
all 1676
imp 1677 89
imp 1678 89
all 1679
imp 1680 89
imp 1681 89
all 1682
imp 1683 89
imp 1684 89
all 1685
imp 1686 89
imp 204 1687
imp 1688 89
imp 1636 1689
imp 1690 89
imp 186 1691
all 1692
all 1693
imp 613 89
+ 1287 1
= 1696 227
imp 1697 89
all 1698
imp 1699 89
imp 1700 526
= 382 344
imp 1702 89
all 1703
imp 1704 89
+ 384 112
= 1706 451
= 232 464
imp 1708 89
all 1709
imp 1710 89
+ 469 230
= 17 1712
imp 1713 89
all 1714
imp 1715 89
imp 1716 89
imp 1711 1717
imp 1718 89
imp 1719 89
imp 461 1720
imp 1721 89
imp 1722 89
imp 263 1723
imp 1724 89
imp 1725 89
all 1726
imp 1727 89
imp 1728 89
all 1729
imp 1730 89
= 169 308
imp 1732 89
all 1733
imp 1734 89
imp 1735 303
all 1736
all 1737
s 653
* 1739 5
s 1740
= 345 1741
imp 1742 89
all 1743
imp 1744 89
* 1 1741
+ 1746 127
= 17 1747
imp 1748 89
all 1749
imp 1750 89
imp 1751 89
imp 1745 1752
imp 1753 89
imp 1754 89
imp 1738 1755
imp 1756 89
imp 1757 89
imp 263 1758
imp 1759 89
imp 1760 89
all 1761
imp 1762 89
imp 1763 89
all 1764
imp 1765 89
imp 1766 576
imp 1767 89
imp 1768 89
imp 1731 1769
imp 1770 89
imp 1771 89
imp 1707 1772
imp 1773 89
imp 1774 89
all 1775
imp 1776 89
imp 1777 89
all 1778
imp 1779 89
imp 1780 89
all 1781
imp 1782 89
imp 1783 89
all 1784
imp 1785 89
imp 1705 1786
imp 1787 89
imp 1701 1788
imp 1789 89
hyp
= 112 17
imp 1792 89
= 382 127
imp 1794 89
all 1795
= 17 112
imp 1797 89
= 112 1
imp 1799 89
= 345 5
imp 1801 89
all 1802
imp 1803 89
imp 1800 1804
imp 1142 1805
spec 210 17 1791
spec 1806 112 1807
= 232 5
imp 1809 89
all 1810
imp 1811 89
imp 1812 89
= 8 230
imp 1814 89
all 1815
imp 1816 89
imp 1813 1817
spec 225 112 1791
spec 1818 17 1819
mp 1695 1820 1791
mp 618 1808 1821
= 1 112
refl 17
law 1824
subst 1823 17 112 1791 1825
mp 1792 1791 1826
intro 1827
mp 1798 1822 1828
= 18 0
imp 525 1830
+ 383 230
* 59 1832
= 1833 17
imp 1834 89
imp 411 1835
imp 1836 89
imp 1837 89
imp 489 1838
imp 1839 89
imp 1840 89
imp 569 1841
imp 1842 89
imp 1843 89
imp 533 1844
imp 1845 89
imp 1846 89
all 1847
imp 1848 89
imp 1849 89
all 1850
imp 1851 89
imp 1852 89
all 1853
imp 1854 89
imp 1855 89
all 1856
imp 1857 89
imp 531 1858
imp 1859 89
imp 1831 1860
imp 1861 89
imp 445 237
imp 489 417
imp 1864 89
imp 1865 89
imp 335 1866
imp 1867 89
imp 1868 89
imp 453 1869
imp 1870 89
imp 1871 89
all 1872
imp 1873 89
imp 1874 89
all 1875
imp 1876 89
imp 1877 89
all 1878
imp 1879 89
imp 1880 89
all 1881
imp 1882 89
imp 450 1883
imp 1884 89
imp 1863 1885
imp 1886 89
= 17 0
imp 236 1888
* 59 383
= 1890 17
imp 1891 89
imp 411 1892
imp 1893 89
imp 1894 89
imp 374 1895
imp 1896 89
imp 1897 89
imp 335 1898
imp 1899 89
imp 1900 89
imp 246 1901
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
imp 1912 89
all 1913
imp 1914 89
imp 242 1915
imp 1916 89
imp 1889 1917
imp 1918 89
+ 344 5
= 1920 230
+ 384 1
= 1922 230
imp 1923 89
all 1924
imp 1925 89
= 112 0
imp 1926 1927
+ 230 1
= 1929 383
imp 1930 89
all 1931
imp 1932 89
+ 245 112
= 1934 652
= 232 1440
imp 1936 89
all 1937
imp 1938 89
+ 1445 230
= 17 1940
imp 1941 89
all 1942
imp 1943 89
imp 1944 89
imp 1939 1945
imp 1946 89
imp 1947 89
imp 1438 1948
imp 1949 89
imp 1950 89
imp 263 1951
imp 1952 89
imp 1953 89
all 1954
imp 1955 89
imp 1956 89
all 1957
imp 1958 89
= 345 310
imp 1960 89
all 1961
imp 1962 89
+ 315 127
= 17 1964
imp 1965 89
all 1966
imp 1967 89
imp 1968 89
imp 1963 1969
imp 1970 89
imp 1971 89
imp 306 1972
imp 1973 89
imp 1974 89
imp 263 1975
imp 1976 89
imp 1977 89
all 1978
imp 1979 89
imp 1980 89
all 1981
imp 1982 89
* 59 243
= 1984 17
imp 1985 89
imp 411 1986
imp 1987 89
imp 1988 89
imp 1983 1989
imp 1990 89
imp 1991 89
imp 1959 1992
imp 1993 89
imp 1994 89
imp 1935 1995
imp 1996 89
imp 1997 89
all 1998
imp 1999 89
imp 2000 89
all 2001
imp 2002 89
imp 2003 89
all 2004
imp 2005 89
imp 2006 89
all 2007
imp 2008 89
imp 1933 2009
imp 2010 89
imp 1928 2011
imp 2012 89
= 1922 231
imp 2014 89
all 2015
imp 2016 89
imp 2017 191
= 232 383
imp 2019 89
all 2020
imp 2021 89
+ 532 112
= 2023 652
= 345 544
imp 2025 89
all 2026
imp 2027 89
+ 549 127
= 17 2029
imp 2030 89
all 2031
imp 2032 89
imp 2033 89
imp 2028 2034
imp 2035 89
imp 2036 89
imp 541 2037
imp 2038 89
imp 2039 89
imp 263 2040
imp 2041 89
imp 2042 89
all 2043
imp 2044 89
imp 2045 89
all 2046
imp 2047 89
imp 2048 495
imp 2049 89
imp 2050 89
imp 1959 2051
imp 2052 89
imp 2053 89
imp 2024 2054
imp 2055 89
imp 2056 89
all 2057
imp 2058 89
imp 2059 89
all 2060
imp 2061 89
imp 2062 89
all 2063
imp 2064 89
imp 2065 89
all 2066
imp 2067 89
imp 2022 2068
imp 2069 89
imp 2018 2070
imp 2071 89
s 384
+ 2073 1
= 2074 231
imp 2075 89
all 2076
imp 2077 89
= 113 0
imp 2078 2079
= 232 384
imp 2081 89
all 2082
imp 2083 89
= 2023 653
s 1431
= 169 2086
imp 2087 89
all 2088
imp 2089 89
imp 2090 303
all 2091
all 2092
s 454
* 2094 5
s 2095
= 232 2096
imp 2097 89
all 2098
imp 2099 89
* 1 2096
+ 2101 230
= 17 2102
imp 2103 89
all 2104
imp 2105 89
imp 2106 89
imp 2100 2107
imp 2108 89
imp 2109 89
imp 2093 2110
imp 2111 89
imp 2112 89
imp 263 2113
imp 2114 89
imp 2115 89
all 2116
imp 2117 89
imp 2118 89
all 2119
imp 2120 89
+ 243 127
* 59 2122
= 2123 17
imp 2124 89
imp 411 2125
imp 2126 89
imp 2127 89
imp 2048 2128
imp 2129 89
imp 2130 89
imp 2121 2131
imp 2132 89
imp 2133 89
imp 2085 2134
imp 2135 89
imp 2136 89
all 2137
imp 2138 89
imp 2139 89
all 2140
imp 2141 89
imp 2142 89
all 2143
imp 2144 89
imp 2145 89
all 2146
imp 2147 89
imp 2084 2148
imp 2149 89
imp 2080 2150
imp 2151 89
imp 2072 2152
imp 2013 2153
imp 1921 2154
+ 231 17
= 2156 383
imp 1386 237
imp 1465 417
imp 2159 89
imp 2160 89
imp 1430 2161
imp 2162 89
imp 2163 89
imp 1395 2164
imp 2165 89
imp 2166 89
all 2167
imp 2168 89
imp 2169 89
all 2170
imp 2171 89
imp 2172 89
all 2173
imp 2174 89
imp 2175 89
all 2176
imp 2177 89
imp 1393 2178
imp 2179 89
imp 2158 2180
imp 2181 89
= 1382 384
imp 2183 89
all 2184
imp 2185 89
imp 2186 191
= 1922 243
imp 2188 89
all 2189
imp 2190 89
+ 653 112
= 2192 346
= 345 2096
imp 2194 89
all 2195
imp 2196 89
+ 2101 127
= 17 2198
imp 2199 89
all 2200
imp 2201 89
imp 2202 89
imp 2197 2203
imp 2204 89
imp 2205 89
imp 2093 2206
imp 2207 89
imp 2208 89
imp 263 2209
imp 2210 89
imp 2211 89
all 2212
imp 2213 89
imp 2214 89
all 2215
imp 2216 89
imp 2217 495
imp 2218 89
imp 2219 89
imp 1430 2220
imp 2221 89
imp 2222 89
imp 2193 2223
imp 2224 89
imp 2225 89
all 2226
imp 2227 89
imp 2228 89
all 2229
imp 2230 89
imp 2231 89
all 2232
imp 2233 89
imp 2234 89
all 2235
imp 2236 89
imp 2191 2237
imp 2238 89
imp 2187 2239
imp 2240 89
s 451
+ 2242 1
= 2243 384
imp 2244 89
all 2245
imp 2246 89
imp 2247 526
= 1922 451
imp 2249 89
all 2250
imp 2251 89
= 2192 347
s 1396
= 169 2254
imp 2255 89
all 2256
imp 2257 89
imp 2258 303
all 2259
all 2260
s 534
* 2262 5
s 2263
= 232 2264
imp 2265 89
all 2266
imp 2267 89
* 1 2264
+ 2269 230
= 17 2270
imp 2271 89
all 2272
imp 2273 89
imp 2274 89
imp 2268 2275
imp 2276 89
imp 2277 89
imp 2261 2278
imp 2279 89
imp 2280 89
imp 263 2281
imp 2282 89
imp 2283 89
all 2284
imp 2285 89
imp 2286 89
all 2287
imp 2288 89
imp 2217 576
imp 2290 89
imp 2291 89
imp 2289 2292
imp 2293 89
imp 2294 89
imp 2253 2295
imp 2296 89
imp 2297 89
all 2298
imp 2299 89
imp 2300 89
all 2301
imp 2302 89
imp 2303 89
all 2304
imp 2305 89
imp 2306 89
all 2307
imp 2308 89
imp 2252 2309
imp 2310 89
imp 2248 2311
imp 2312 89
imp 2241 2313
imp 2182 2314
imp 2157 2315
all 2316
+ 384 17
= 2318 243
+ 532 1
= 2320 243
imp 2321 89
all 2322
imp 2323 89
imp 2324 237
+ 243 1
= 2326 245
imp 2327 89
all 2328
imp 2329 89
+ 346 112
= 2331 307
v n16
= 169 2333
imp 2334 89
all 2335
imp 2336 89
imp 2337 303
all 2338
all 2339
* 2086 5
s 2341
= 232 2342
imp 2343 89
all 2344
imp 2345 89
* 1 2342
+ 2347 230
= 17 2348
imp 2349 89
all 2350
imp 2351 89
imp 2352 89
imp 2346 2353
imp 2354 89
imp 2355 89
imp 2340 2356
imp 2357 89
imp 2358 89
imp 263 2359
imp 2360 89
imp 2361 89
all 2362
imp 2363 89
imp 2364 89
all 2365
imp 2366 89
= 345 1405
imp 2368 89
all 2369
imp 2370 89
+ 1410 127
= 17 2372
imp 2373 89
all 2374
imp 2375 89
imp 2376 89
imp 2371 2377
imp 2378 89
imp 2379 89
imp 1403 2380
imp 2381 89
imp 2382 89
imp 263 2383
imp 2384 89
imp 2385 89
all 2386
imp 2387 89
imp 2388 89
all 2389
imp 2390 89
imp 2391 417
imp 2392 89
imp 2393 89
imp 2367 2394
imp 2395 89
imp 2396 89
imp 2332 2397
imp 2398 89
imp 2399 89
all 2400
imp 2401 89
imp 2402 89
all 2403
imp 2404 89
imp 2405 89
all 2406
imp 2407 89
imp 2408 89
all 2409
imp 2410 89
imp 2330 2411
imp 2412 89
imp 2325 2413
imp 2414 89
= 2320 451
imp 2416 89
all 2417
imp 2418 89
imp 2419 191
= 1382 245
imp 2421 89
all 2422
imp 2423 89
+ 347 112
= 2425 307
= 345 2264
imp 2427 89
all 2428
imp 2429 89
+ 2269 127
= 17 2431
imp 2432 89
all 2433
imp 2434 89
imp 2435 89
imp 2430 2436
imp 2437 89
imp 2438 89
imp 2261 2439
imp 2440 89
imp 2441 89
imp 263 2442
imp 2443 89
imp 2444 89
all 2445
imp 2446 89
imp 2447 89
all 2448
imp 2449 89
imp 2450 495
imp 2451 89
imp 2452 89
imp 2367 2453
imp 2454 89
imp 2455 89
imp 2426 2456
imp 2457 89
imp 2458 89
all 2459
imp 2460 89
imp 2461 89
all 2462
imp 2463 89
imp 2464 89
all 2465
imp 2466 89
imp 2467 89
all 2468
imp 2469 89
imp 2424 2470
imp 2471 89
imp 2420 2472
imp 2473 89
s 532
+ 2475 1
= 2476 451
imp 2477 89
all 2478
imp 2479 89
imp 2480 526
= 1382 532
imp 2482 89
all 2483
imp 2484 89
= 2425 308
s 2333
= 169 2487
imp 2488 89
all 2489
imp 2490 89
imp 2491 303
all 2492
all 2493
s 2086
* 2495 5
s 2496
= 232 2497
imp 2498 89
all 2499
imp 2500 89
* 1 2497
+ 2502 230
= 17 2503
imp 2504 89
all 2505
imp 2506 89
imp 2507 89
imp 2501 2508
imp 2509 89
imp 2510 89
imp 2494 2511
imp 2512 89
imp 2513 89
imp 263 2514
imp 2515 89
imp 2516 89
all 2517
imp 2518 89
imp 2519 89
all 2520
imp 2521 89
imp 2450 576
imp 2523 89
imp 2524 89
imp 2522 2525
imp 2526 89
imp 2527 89
imp 2486 2528
imp 2529 89
imp 2530 89
all 2531
imp 2532 89
imp 2533 89
all 2534
imp 2535 89
imp 2536 89
all 2537
imp 2538 89
imp 2539 89
all 2540
imp 2541 89
imp 2485 2542
imp 2543 89
imp 2481 2544
imp 2545 89
imp 2474 2546
imp 2415 2547
imp 2319 2548
all 2549
all 2550
= 228 245
+ 653 1
= 2553 127
imp 2554 89
all 2555
imp 2556 89
imp 2557 237
= 128 652
imp 2559 89
all 2560
imp 2561 89
= 244 336
v n17
= 169 2564
imp 2565 89
all 2566
imp 2567 89
imp 2568 303
all 2569
all 2570
* 2254 5
s 2572
= 232 2573
imp 2574 89
all 2575
imp 2576 89
* 1 2573
+ 2578 230
= 17 2579
imp 2580 89
all 2581
imp 2582 89
imp 2583 89
imp 2577 2584
imp 2585 89
imp 2586 89
imp 2571 2587
imp 2588 89
imp 2589 89
imp 263 2590
imp 2591 89
imp 2592 89
all 2593
imp 2594 89
imp 2595 89
all 2596
imp 2597 89
imp 2598 420
imp 2599 89
imp 2600 89
imp 2563 2601
imp 2602 89
imp 2603 89
all 2604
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
imp 2562 2615
imp 2616 89
imp 2558 2617
imp 2618 89
= 2553 344
imp 2620 89
all 2621
imp 2622 89
imp 2623 191
= 345 652
imp 2625 89
all 2626
imp 2627 89
= 452 336
imp 2598 498
imp 2630 89
imp 2631 89
imp 2629 2632
imp 2633 89
imp 2634 89
all 2635
imp 2636 89
imp 2637 89
all 2638
imp 2639 89
imp 2640 89
all 2641
imp 2642 89
imp 2643 89
all 2644
imp 2645 89
imp 2628 2646
imp 2647 89
imp 2624 2648
imp 2649 89
+ 1739 1
= 2651 344
imp 2652 89
all 2653
imp 2654 89
imp 2655 526
= 345 653
imp 2657 89
all 2658
imp 2659 89
= 452 454
s 2564
= 169 2662
imp 2663 89
all 2664
imp 2665 89
imp 2666 303
all 2667
all 2668
s 2254
* 2670 5
s 2671
= 232 2672
imp 2673 89
all 2674
imp 2675 89
* 1 2672
+ 2677 230
= 17 2678
imp 2679 89
all 2680
imp 2681 89
imp 2682 89
imp 2676 2683
imp 2684 89
imp 2685 89
imp 2669 2686
imp 2687 89
imp 2688 89
imp 263 2689
imp 2690 89
imp 2691 89
all 2692
imp 2693 89
imp 2694 89
all 2695
imp 2696 89
imp 2697 579
imp 2698 89
imp 2699 89
imp 2661 2700
imp 2701 89
imp 2702 89
all 2703
imp 2704 89
imp 2705 89
all 2706
imp 2707 89
imp 2708 89
all 2709
imp 2710 89
imp 2711 89
all 2712
imp 2713 89
imp 2660 2714
imp 2715 89
imp 2656 2716
imp 2717 89
imp 2650 2718
imp 2619 2719
imp 2552 2720
all 2721
all 2722
all 2723
mp 608 1791 1791
spec 607 127 2725
spec 2724 112 2726
spec 2551 1 2727
spec 2317 17 2728
spec 2155 5 2729
mp 1794 2730 1791
mp 1919 2731 1791
mp 1887 2732 1791
mp 1862 1791 2733
intro 2734
gen 2735
mp 1796 1829 2736
intro 2737
dne 2738
mp 1790 1791 2739
intro 2740
imp 525 191
imp 569 498
imp 2743 89
imp 2744 89
imp 533 2745
imp 2746 89
imp 2747 89
all 2748
imp 2749 89
imp 2750 89
all 2751
imp 2752 89
imp 2753 89
all 2754
imp 2755 89
imp 2756 89
all 2757
imp 2758 89
imp 531 2759
imp 2760 89
imp 2742 2761
imp 2762 89
= 1 18
= 13 51
= 1 17
= 382 112
imp 2767 89
all 2768
imp 2769 89
imp 2770 1508
= 113 112
imp 2772 89
all 2773
imp 2774 89
= 619 383
imp 680 1575
imp 2777 89
imp 2778 89
imp 1347 2779
imp 2780 89
imp 2781 89
imp 2776 2782
imp 2783 89
imp 2784 89
all 2785
imp 2786 89
imp 2787 89
all 2788
imp 2789 89
imp 2790 89
all 2791
imp 2792 89
imp 2793 89
all 2794
imp 2795 89
imp 2775 2796
imp 2797 89
imp 2771 2798
imp 2799 89
imp 2770 237
imp 1347 683
imp 2802 89
imp 2803 89
imp 2776 2804
imp 2805 89
imp 2806 89
all 2807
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
imp 2775 2818
imp 2819 89
imp 2801 2820
imp 2821 89
= 345 127
imp 2823 89
all 2824
imp 2825 89
imp 2826 1888
= 128 127
imp 2828 89
all 2829
imp 2830 89
= 244 243
imp 644 1898
imp 2833 89
imp 2834 89
imp 2832 2835
imp 2836 89
imp 2837 89
all 2838
imp 2839 89
imp 2840 89
all 2841
imp 2842 89
imp 2843 89
all 2844
imp 2845 89
imp 2846 89
all 2847
imp 2848 89
imp 2831 2849
imp 2850 89
imp 2827 2851
imp 2852 89
imp 2826 191
imp 374 495
imp 2855 89
imp 2856 89
imp 644 2857
imp 2858 89
imp 2859 89
imp 2832 2860
imp 2861 89
imp 2862 89
all 2863
imp 2864 89
imp 2865 89
all 2866
imp 2867 89
imp 2868 89
all 2869
imp 2870 89
imp 2871 89
all 2872
imp 2873 89
imp 2831 2874
imp 2875 89
imp 2854 2876
imp 2877 89
= 17 1
imp 2878 2879
imp 2853 2880
= 232 230
imp 2882 89
all 2883
imp 2884 89
imp 2885 237
= 1929 230
imp 2887 89
all 2888
imp 2889 89
= 1934 245
imp 1983 417
imp 2892 89
imp 2893 89
imp 335 2894
imp 2895 89
imp 2896 89
imp 2891 2897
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
imp 2890 2911
imp 2912 89
imp 2886 2913
imp 2914 89
imp 2885 191
imp 1983 495
imp 2917 89
imp 2918 89
imp 335 2919
imp 2920 89
imp 2921 89
imp 2891 2922
imp 2923 89
imp 2924 89
all 2925
imp 2926 89
imp 2927 89
all 2928
imp 2929 89
imp 2930 89
all 2931
imp 2932 89
imp 2933 89
all 2934
imp 2935 89
imp 2890 2936
imp 2937 89
imp 2916 2938
imp 2939 89
imp 2940 104
imp 2915 2941
all 2942
= 1922 112
imp 2944 89
all 2945
imp 2946 89
imp 2947 237
= 113 383
imp 2949 89
all 2950
imp 2951 89
= 619 652
imp 1959 683
imp 2954 89
imp 2955 89
imp 2953 2956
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
imp 2952 2970
imp 2971 89
imp 2948 2972
imp 2973 89
imp 2947 191
imp 1959 708
imp 2976 89
imp 2977 89
imp 2953 2978
imp 2979 89
imp 2980 89
all 2981
imp 2982 89
imp 2983 89
all 2984
imp 2985 89
imp 2986 89
all 2987
imp 2988 89
imp 2989 89
all 2990
imp 2991 89
imp 2952 2992
imp 2993 89
imp 2975 2994
imp 2995 89
imp 2996 104
imp 2974 2997
all 2998
all 2999
mp 735 1791 1791
spec 734 17 3001
spec 3000 17 3002
spec 2943 5 3003
spec 2881 51 3004
= 7 127
imp 3006 89
all 3007
imp 3008 89
imp 3009 1888
= 244 127
imp 1545 1898
imp 3012 89
imp 3013 89
imp 3011 3014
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
imp 3025 89
all 3026
imp 3027 89
imp 1142 3028
imp 3029 89
imp 3010 3030
imp 3031 89
subst 3032 112 17 1791 1791
mp 2822 3005 3033
spec 1599 17 1791
mp 2800 3034 3035
refl 5
law 3037
subst 2766 5 51 3036 3038
= 756 51
= 1 5
= 345 227
imp 3042 89
all 3043
imp 3044 89
imp 3045 191
imp 1796 89
= 1706 243
imp 1766 495
imp 3049 89
imp 3050 89
imp 644 3051
imp 3052 89
imp 3053 89
imp 3048 3054
imp 3055 89
imp 3056 89
all 3057
imp 3058 89
imp 3059 89
all 3060
imp 3061 89
imp 3062 89
all 3063
imp 3064 89
imp 3065 89
all 3066
imp 3067 89
imp 3047 3068
imp 3069 89
imp 3046 3070
imp 3071 89
imp 519 191
imp 445 3073
= 1922 17
imp 3075 89
all 3076
imp 3077 89
imp 3078 191
= 25 383
imp 3080 89
all 3081
imp 3082 89
= 1322 652
imp 1959 1608
imp 3085 89
imp 3086 89
imp 3084 3087
imp 3088 89
imp 3089 89
all 3090
imp 3091 89
imp 3092 89
all 3093
imp 3094 89
imp 3095 89
all 3096
imp 3097 89
imp 3098 89
all 3099
imp 3100 89
imp 3083 3101
imp 3102 89
imp 3079 3103
imp 3104 89
imp 3105 191
imp 3078 3106
all 3107
spec 1633 112 1791
spec 3108 168 3109
spec 3074 1 3110
= 7 344
imp 3112 89
all 3113
imp 3114 89
= 1 127
refl 112
law 3117
subst 3116 112 17 1791 3118
spec 92 168 1791
subst 3115 17 112 3119 3120
mp 3045 3111 3121
mp 3072 3122 1791
refl 1
law 3124
subst 3041 1 0 3123 3125
add0 51
law 3127
subst 3040 0 1 3126 3128
subst 2765 51 5 3039 3129
refl 8
law 3131
subst 2764 8 51 3130 3132
imp 3115 1508
= 452 127
imp 489 1575
imp 3136 89
imp 3137 89
imp 1545 3138
imp 3139 89
imp 3140 89
imp 3135 3141
imp 3142 89
imp 3143 89
all 3144
imp 3145 89
imp 3146 89
all 3147
imp 3148 89
imp 3149 89
all 3150
imp 3151 89
imp 3152 89
all 3153
imp 3154 89
imp 1804 3155
imp 3156 89
imp 3134 3157
imp 3158 89
= 227 193
refl 168
law 3161
subst 3160 17 112 3119 3162
spec 1599 168 1791
subst 3159 168 227 3163 3164
subst 2763 51 8 3133 3165
mp 1790 1791 3166
intro 3167
mp 1793 2741 3168
intro 3169
dne 3170
mp 1790 1791 3171
intro 3172
= 13 0
imp 236 191
imp 335 2857
imp 3176 89
imp 3177 89
imp 246 3178
imp 3179 89
imp 3180 89
all 3181
imp 3182 89
imp 3183 89
all 3184
imp 3185 89
imp 3186 89
all 3187
imp 3188 89
imp 3189 89
all 3190
imp 3191 89
imp 242 3192
imp 3193 89
imp 3175 3194
imp 3195 89
imp 3196 191
imp 236 3197
spec 3108 17 3109
spec 3198 5 3199
mp 613 3200 1791
mp 704 3201 1791
subst 2766 5 0 3202 3038
= 2 0
= 113 227
imp 3205 89
all 3206
imp 3207 89
imp 1142 1812
imp 236 3209
= 1922 5
imp 3211 89
all 3212
imp 3213 89
imp 108 3214
imp 3078 3215
all 3216
spec 125 227 1791
spec 3217 17 3218
spec 3210 168 3219
mp 613 3220 1791
spec 102 17 1791
mp 3208 3221 3222
mp 3045 3111 3223
mp 3072 3224 1791
subst 3041 1 0 3225 3125
add0 0
law 3227
subst 3204 0 1 3226 3228
subst 3174 0 5 3203 3229
subst 2764 8 0 3230 3132
= 521 5
imp 3232 89
all 3233
imp 3234 89
imp 3235 1635
= 8 231
imp 3237 89
all 3238
imp 3239 89
= 1510 532
imp 569 1670
imp 3242 89
imp 3243 89
imp 3241 3244
imp 3245 89
imp 3246 89
all 3247
imp 3248 89
imp 3249 89
all 3250
imp 3251 89
imp 3252 89
all 3253
imp 3254 89
imp 3255 89
all 3256
imp 3257 89
imp 3240 3258
imp 3259 89
imp 3236 3260
imp 3261 89
imp 3235 3262
spec 1693 227 1791
spec 3263 168 3264
= 521 6
imp 3266 89
all 3267
imp 3268 89
imp 1812 3269
spec 175 227 1791
spec 3270 17 3271
mp 613 3272 1791
mp 1700 3265 3273
subst 2763 0 8 3231 3274
mp 1790 1791 3275
intro 3276
mp 1695 3173 3277
intro 3278
dne 3279
intro 3280
intro 3281
gen 3282
gen 3283
gen 3284
gen 3285
intro 3286
intro 3287
intro 3288
refl 0
law 3290
intro 3291
mp 1636 1791 3292
= 169 17
imp 3294 89
all 3295
imp 3296 89
spec 181 5 1791
= 382 5
imp 3299 89
all 3300
imp 3301 89
imp 108 3302
imp 1604 3303
= 345 17
imp 3305 89
all 3306
imp 3307 89
imp 108 1804
imp 3308 3309
all 3310
spec 125 6 1791
spec 3311 1 3312
spec 3304 5 3313
mp 186 3314 1791
mp 204 3315 1791
mp 3297 3298 3316
intro 3317
dne 3318
intro 3319
mp 1688 3293 3320
intro 3321
intro 3322
gen 3323
gen 3324
mp 1694 3289 3325
intro 3326
mp 1605 1791 1791
intro 3328
intro 3329
mp 1628 1791 3330
intro 3331
dne 3332
mp 1604 3333 1791
intro 3334
intro 3335
gen 3336
gen 3337
gen 3338
mp 1634 3327 3339
intro 3340
spec 1320 1 1791
imp 3297 1508
= 25 17
imp 3344 89
all 3345
imp 3346 89
= 1322 230
imp 1381 1575
imp 3349 89
imp 3350 89
imp 1661 3351
imp 3352 89
imp 3353 89
imp 3348 3354
imp 3355 89
imp 3356 89
all 3357
imp 3358 89
imp 3359 89
all 3360
imp 3361 89
imp 3362 89
all 3363
imp 3364 89
imp 3365 89
all 3366
imp 3367 89
imp 3347 3368
imp 3369 89
imp 3343 3370
imp 3371 89
* 52 51
= 3373 1
+ 5 0
= 3375 5
+ 17 0
= 3377 17
= 169 243
imp 3379 89
all 3380
imp 3381 89
imp 3382 303
all 3383
all 3384
* 231 5
s 3386
= 345 3387
imp 3388 89
all 3389
imp 3390 89
* 1 3387
+ 3392 127
= 17 3393
imp 3394 89
all 3395
imp 3396 89
imp 3397 89
imp 3391 3398
imp 3399 89
imp 3400 89
imp 3385 3401
imp 3402 89
imp 3403 89
imp 263 3404
imp 3405 89
imp 3406 89
all 3407
imp 3408 89
imp 3409 89
all 3410
imp 3411 89
= 382 250
imp 3413 89
all 3414
imp 3415 89
+ 255 112
= 17 3417
imp 3418 89
all 3419
imp 3420 89
imp 3421 89
imp 3416 3422
imp 3423 89
imp 3424 89
imp 743 3425
imp 3426 89
imp 3427 89
imp 263 3428
imp 3429 89
imp 3430 89
all 3431
imp 3432 89
imp 3433 89
all 3434
imp 3435 89
= 1570 5
imp 3437 2800
imp 3436 3438
imp 3412 3439
imp 3412 3440
imp 3378 3441
+ 112 0
= 3443 112
= 232 386
imp 3445 89
all 3446
imp 3447 89
+ 391 230
= 17 3449
imp 3450 89
all 3451
imp 3452 89
imp 3453 89
imp 3448 3454
imp 3455 89
imp 3456 89
imp 381 3457
imp 3458 89
imp 3459 89
imp 263 3460
imp 3461 89
imp 3462 89
all 3463
imp 3464 89
imp 3465 89
all 3466
imp 3467 89
= 345 386
imp 3469 89
all 3470
imp 3471 89
+ 391 127
= 17 3473
imp 3474 89
all 3475
imp 3476 89
imp 3477 89
imp 3472 3478
imp 3479 89
imp 3480 89
imp 381 3481
imp 3482 89
imp 3483 89
imp 263 3484
imp 3485 89
imp 3486 89
all 3487
imp 3488 89
imp 3489 89
all 3490
imp 3491 89
imp 2826 1508
imp 374 1575
imp 3494 89
imp 3495 89
imp 644 3496
imp 3497 89
imp 3498 89
imp 2832 3499
imp 3500 89
imp 3501 89
all 3502
imp 3503 89
imp 3504 89
all 3505
imp 3506 89
imp 3507 89
all 3508
imp 3509 89
imp 3510 89
all 3511
imp 3512 89
imp 2831 3513
imp 3514 89
imp 3493 3515
imp 3516 89
imp 1571 3517
imp 3436 3518
imp 3492 3519
imp 3468 3520
imp 3444 3521
all 3522
+ 127 0
= 3524 127
imp 2885 1508
imp 1983 1575
imp 3527 89
imp 3528 89
imp 335 3529
imp 3530 89
imp 3531 89
imp 2891 3532
imp 3533 89
imp 3534 89
all 3535
imp 3536 89
imp 3537 89
all 3538
imp 3539 89
imp 3540 89
all 3541
imp 3542 89
imp 3543 89
all 3544
imp 3545 89
imp 2890 3546
imp 3547 89
imp 3526 3548
imp 3549 89
imp 1571 3550
imp 3436 3551
imp 1569 3552
imp 1545 3553
imp 3525 3554
all 3555
all 3556
= 1922 383
imp 3558 89
all 3559
imp 3560 89
imp 3561 1508
= 1389 383
imp 3563 89
all 3564
imp 3565 89
= 1394 652
imp 1465 1575
imp 3568 89
imp 3569 89
imp 1959 3570
imp 3571 89
imp 3572 89
imp 3567 3573
imp 3574 89
imp 3575 89
all 3576
imp 3577 89
imp 3578 89
all 3579
imp 3580 89
imp 3581 89
all 3582
imp 3583 89
imp 3584 89
all 3585
imp 3586 89
imp 3566 3587
imp 3588 89
imp 3562 3589
imp 3590 89
imp 1571 3591
imp 411 3592
imp 1381 3593
imp 1661 3594
imp 3348 3595
all 3596
all 3597
all 3598
= 1382 243
imp 3600 89
all 3601
imp 3602 89
imp 3603 1387
= 2326 243
imp 3605 89
all 3606
imp 3607 89
= 2331 346
imp 2391 1471
imp 3610 89
imp 3611 89
imp 1430 3612
imp 3613 89
imp 3614 89
imp 3609 3615
imp 3616 89
imp 3617 89
all 3618
imp 3619 89
imp 3620 89
all 3621
imp 3622 89
imp 3623 89
all 3624
imp 3625 89
imp 3626 89
all 3627
imp 3628 89
imp 3608 3629
imp 3630 89
imp 3604 3631
imp 3632 89
imp 491 3633
imp 411 3634
imp 680 3635
imp 1347 3636
imp 2776 3637
all 3638
all 3639
all 3640
all 3641
= 1322 243
= 2320 383
imp 3644 89
all 3645
imp 3646 89
imp 3647 1387
= 1389 245
imp 3649 89
all 3650
imp 3651 89
= 1394 307
imp 2367 1474
imp 3654 89
imp 3655 89
imp 3653 3656
imp 3657 89
imp 3658 89
all 3659
imp 3660 89
imp 3661 89
all 3662
imp 3663 89
imp 3664 89
all 3665
imp 3666 89
imp 3667 89
all 3668
imp 3669 89
imp 3652 3670
imp 3671 89
imp 3648 3672
imp 3673 89
imp 491 3674
imp 411 3675
imp 1381 3676
imp 644 3677
imp 3643 3678
all 3679
all 3680
all 3681
all 3682
all 3683
spec 1506 5 1791
spec 3684 5 3685
spec 3642 51 3686
spec 3599 0 3687
spec 3557 1 3688
spec 3523 1 3689
spec 3442 51 3690
add0 5
law 3692
mp 3376 3691 3693
mp 1276 3694 1791
mp 1276 3695 1791
mp 755 3696 1791
* 5 51
* 3698 51
= 3699 1
spec 53 1 1791
= 3699 52
refl 3373
law 3703
subst 3702 52 1 3701 3704
subst 3700 52 1 3701 3705
mp 3374 3697 3706
mp 3372 1791 3707
intro 3708
gen 3709
mp 1319 3342 3710
intro 3711
dne 3712
gen 3713
mp 1600 3341 3714
intro 3715
spec 181 383 1791
= 2326 5
imp 3718 89
all 3719
imp 3720 89
= 2320 5
imp 3722 89
all 3723
imp 3724 89
imp 3721 3725
imp 2324 3726
= 2553 17
imp 3728 89
all 3729
imp 3730 89
= 2553 5
imp 3732 89
all 3733
imp 3734 89
imp 108 3735
imp 3731 3736
all 3737
spec 125 384 1791
spec 3738 230 3739
spec 3727 383 3740
mp 1386 3741 1791
spec 1391 112 1791
mp 1323 3743 1791
intro 3744
mp 1393 3742 3745
mp 3603 3717 3746
intro 3747
dne 3748
intro 3749
mp 1388 1791 3750
+ 245 383
= 3752 652
= 382 655
imp 3754 89
all 3755
imp 3756 89
+ 660 112
= 17 3758
imp 3759 89
all 3760
imp 3761 89
imp 3762 89
imp 3757 3763
imp 3764 89
imp 3765 89
imp 651 3766
imp 3767 89
imp 3768 89
imp 263 3769
imp 3770 89
imp 3771 89
all 3772
imp 3773 89
imp 3774 89
all 3775
imp 3776 89
imp 3777 1986
imp 3778 89
imp 3779 89
imp 1983 3780
imp 3781 89
imp 3782 89
imp 1959 3783
imp 3784 89
imp 3785 89
imp 3753 3786
imp 3787 89
imp 3788 89
all 3789
imp 3790 89
imp 3791 89
all 3792
imp 3793 89
imp 3794 89
all 3795
imp 3796 89
spec 1489 112 1791
+ 243 230
= 3799 245
= 1382 310
imp 3801 89
all 3802
imp 3803 89
+ 315 243
= 17 3805
imp 3806 89
all 3807
imp 3808 89
imp 3809 89
imp 3804 3810
imp 3811 89
imp 3812 89
imp 306 3813
imp 3814 89
imp 3815 89
imp 263 3816
imp 3817 89
imp 3818 89
all 3819
imp 3820 89
imp 3821 89
all 3822
imp 3823 89
= 382 1356
imp 3825 89
all 3826
imp 3827 89
+ 1361 112
= 17 3829
imp 3830 89
all 3831
imp 3832 89
imp 3833 89
imp 3828 3834
imp 3835 89
imp 3836 89
imp 1354 3837
imp 3838 89
imp 3839 89
imp 263 3840
imp 3841 89
imp 3842 89
all 3843
imp 3844 89
imp 3845 89
all 3846
imp 3847 89
= 1890 127
imp 3849 89
imp 3848 3850
imp 3851 89
imp 3852 89
imp 374 3853
imp 3854 89
imp 3855 89
imp 3824 3856
imp 3857 89
imp 3858 89
imp 3800 3859
imp 3860 89
imp 3861 89
all 3862
imp 3863 89
imp 3864 89
all 3865
imp 3866 89
spec 3795 17 1791
+ 383 127
= 3869 243
= 1922 349
imp 3871 89
all 3872
imp 3873 89
+ 354 383
= 17 3875
imp 3876 89
all 3877
imp 3878 89
imp 3879 89
imp 3874 3880
imp 3881 89
imp 3882 89
imp 343 3883
imp 3884 89
imp 3885 89
imp 263 3886
imp 3887 89
imp 3888 89
all 3889
imp 3890 89
imp 3891 89
all 3892
imp 3893 89
= 382 1520
imp 3895 89
all 3896
imp 3897 89
+ 1525 112
= 17 3899
imp 3900 89
all 3901
imp 3902 89
imp 3903 89
imp 3898 3904
imp 3905 89
imp 3906 89
imp 1518 3907
imp 3908 89
imp 3909 89
imp 263 3910
imp 3911 89
imp 3912 89
all 3913
imp 3914 89
imp 3915 89
all 3916
imp 3917 89
* 70 230
= 3919 112
imp 3920 89
imp 3918 3921
imp 3922 89
imp 3923 89
imp 1347 3924
imp 3925 89
imp 3926 89
imp 3894 3927
imp 3928 89
imp 3929 89
imp 3870 3930
imp 3931 89
imp 3932 89
all 3933
imp 3934 89
spec 3865 5 1791
spec 3933 1 1791
mp 1323 1791 1791
mp 1347 1791 1791
mp 1381 1791 1791
mp 411 1791 1791
mp 491 3941 1791
intro 3942
mp 494 3940 3943
intro 3944
mp 1607 3939 3945
intro 3946
mp 1610 3938 3947
intro 3948
mp 1613 3937 3949
intro 3950
mp 3935 3936 3951
intro 3952
mp 3867 3868 3953
intro 3954
mp 3797 3798 3955
intro 3956
intro 3957
mp 1492 3751 3958
intro 3959
intro 3960
intro 3961
intro 3962
intro 3963
intro 3964
gen 3965
gen 3966
gen 3967
gen 3968
gen 3969
gen 3970
gen 3971
mp 1507 3716 3972
intro 3973
= 382 1289
imp 3975 89
all 3976
imp 3977 89
+ 1294 112
= 17 3979
imp 3980 89
all 3981
imp 3982 89
imp 3983 89
imp 3978 3984
imp 3985 89
imp 3986 89
imp 1283 3987
imp 3988 89
imp 3989 89
imp 263 3990
imp 3991 89
imp 3992 89
all 3993
imp 3994 89
imp 3995 89
all 3996
imp 3997 89
imp 3998 89
all 3999
imp 4000 89
imp 1320 4001
all 4002
imp 3436 89
all 4004
imp 4005 89
ind 1320
spec 4004 51 1791
mp 755 4008 1791
intro 4009
mp 4006 4007 4010
= 169 451
imp 4012 89
all 4013
imp 4014 89
imp 4015 303
all 4016
all 4017
* 520 5
s 4019
= 382 4020
imp 4021 89
all 4022
imp 4023 89
* 1 4020
+ 4025 112
= 17 4026
imp 4027 89
all 4028
imp 4029 89
imp 4030 89
imp 4024 4031
imp 4032 89
imp 4033 89
imp 4018 4034
imp 4035 89
imp 4036 89
imp 263 4037
imp 4038 89
imp 4039 89
all 4040
imp 4041 89
imp 4042 89
all 4043
imp 4044 89
imp 4045 89
all 4046
imp 4047 89
spec 4046 58 1791
= 382 3387
imp 4050 89
all 4051
imp 4052 89
+ 3392 112
= 17 4054
imp 4055 89
all 4056
imp 4057 89
imp 4058 89
imp 4053 4059
imp 4060 89
imp 4061 89
imp 3385 4062
imp 4063 89
imp 4064 89
imp 263 4065
imp 4066 89
imp 4067 89
all 4068
imp 4069 89
imp 4070 89
all 4071
imp 4072 89
* 231 112
s 4074
+ 4075 1
= 4076 4020
imp 4077 89
all 4078
imp 4079 89
+ 4025 4074
= 17 4081
imp 4082 89
all 4083
imp 4084 89
imp 4085 89
imp 4080 4086
imp 4087 89
imp 4088 89
imp 4018 4089
imp 4090 89
imp 4091 89
imp 263 4092
imp 4093 89
imp 4094 89
all 4095
imp 4096 89
imp 4097 89
all 4098
imp 4099 89
imp 4073 4100
spec 1316 5 1791
spec 4101 1 4102
mp 1276 4103 1791
mp 1314 4049 4104
intro 4105
mp 4048 1791 4106
intro 4107
gen 4108
mp 1319 1791 4109
intro 4110
dne 4111
intro 4112
gen 4113
mp 4003 4011 4114
mp 1321 3974 4115
intro 4116
* 231 127
s 4118
+ 4119 1
= 4120 4020
imp 4121 89
all 4122
imp 4123 89
+ 4025 4118
= 17 4125
imp 4126 89
all 4127
imp 4128 89
imp 4129 89
imp 4124 4130
imp 4131 89
imp 4132 89
imp 4018 4133
imp 4134 89
imp 4135 89
imp 263 4136
imp 4137 89
imp 4138 89
all 4139
imp 4140 89
imp 4141 89
all 4142
imp 4143 89
= 169 532
imp 4145 89
all 4146
imp 4147 89
imp 4148 303
all 4149
all 4150
* 384 230
s 4152
+ 4153 1
* 2073 5
s 4155
= 4154 4156
imp 4157 89
all 4158
imp 4159 89
* 1 4156
+ 4161 4152
= 17 4162
imp 4163 89
all 4164
imp 4165 89
imp 4166 89
imp 4160 4167
imp 4168 89
imp 4169 89
imp 4151 4170
imp 4171 89
imp 4172 89
imp 263 4173
imp 4174 89
imp 4175 89
all 4176
imp 4177 89
imp 4178 89
all 4179
imp 4180 89
= 7 900
imp 4182 89
all 4183
imp 4184 89
* 1 900
+ 4186 5
= 383 4187
imp 4188 89
all 4189
imp 4190 89
imp 4191 89
imp 4185 4192
imp 4193 89
imp 4194 283
imp 4148 4195
all 4196
all 4197
imp 4198 89
imp 4169 4199
imp 4200 89
imp 4201 89
all 4202
imp 4203 89
imp 4204 89
all 4205
* 2242 5
s 4207
= 382 4208
imp 4209 89
all 4210
imp 4211 89
* 1 4208
+ 4213 112
= 17 4214
imp 4215 89
all 4216
imp 4217 89
imp 4218 89
imp 4212 4219
imp 4220 89
= 169 653
imp 4222 89
all 4223
imp 4224 89
imp 1045 283
imp 4225 4226
all 4227
all 4228
imp 4229 89
imp 4221 4230
imp 4231 89
imp 4232 89
all 4233
imp 4234 89
imp 4235 89
all 4236
imp 4237 89
* 227 17
= 652 1197
imp 4240 89
all 4241
imp 4242 89
imp 4243 89
imp 1195 4244
imp 4245 89
imp 4246 283
imp 1189 4247
all 4248
all 4249
imp 4250 89
imp 1185 4251
imp 4252 89
imp 4253 89
all 4254
imp 4255 89
imp 4256 89
all 4257
imp 4258 89
all 4259
all 4260
spec 1220 5 1791
spec 4261 1 4262
spec 1218 227 4263
spec 4238 4239 4264
imp 4225 303
all 4266
all 4267
* 451 383
s 4269
+ 4270 1
= 4271 4208
imp 4272 89
all 4273
imp 4274 89
+ 4213 4269
= 17 4276
imp 4277 89
all 4278
imp 4279 89
imp 4280 89
imp 4275 4281
imp 4282 89
imp 4283 89
imp 4268 4284
imp 4285 89
imp 4286 89
imp 263 4287
imp 4288 89
imp 4289 89
all 4290
imp 4291 89
imp 4292 89
all 4293
imp 4294 89
= 169 347
imp 4296 89
all 4297
imp 4298 89
imp 4299 303
all 4300
all 4301
* 532 243
s 4303
+ 4304 1
* 2475 5
s 4306
= 4305 4307
imp 4308 89
all 4309
imp 4310 89
* 1 4307
+ 4312 4303
= 17 4313
imp 4314 89
all 4315
imp 4316 89
imp 4317 89
imp 4311 4318
imp 4319 89
imp 4320 89
imp 4302 4321
imp 4322 89
imp 4323 89
imp 263 4324
imp 4325 89
imp 4326 89
all 4327
imp 4328 89
imp 4329 89
all 4330
imp 4331 89
= 112 256
imp 4333 89
all 4334
imp 4335 89
imp 4336 89
imp 254 4337
imp 4338 89
= 230 276
imp 4340 89
all 4341
imp 4342 89
imp 4343 89
imp 274 4344
imp 4345 89
= 230 295
imp 4347 89
all 4348
imp 4349 89
imp 4350 89
imp 293 4351
imp 4352 89
imp 4346 4353
imp 4225 4354
all 4355
all 4356
= 112 4276
imp 4358 89
all 4359
imp 4360 89
imp 4361 89
imp 4275 4362
imp 4363 89
imp 4364 89
imp 4357 4365
imp 4366 89
imp 4367 89
imp 4339 4368
imp 4369 89
imp 4370 89
all 4371
imp 4372 89
spec 4330 5 1791
spec 4371 1 1791
* 51 112
s 4376
= 248 4377
imp 4378 89
all 4379
imp 4380 89
* 1 4377
+ 4382 51
= 127 4383
imp 4384 89
all 4385
imp 4386 89
imp 4387 89
imp 4381 4388
imp 4389 89
= 756 384
imp 4391 89
all 4392
imp 4393 89
= 756 451
imp 4395 89
all 4396
imp 4397 89
* 51 127
s 4399
= 7 4400
imp 4401 89
all 4402
imp 4403 89
* 1 4400
+ 4405 5
= 230 4406
imp 4407 89
all 4408
imp 4409 89
imp 4410 89
imp 4404 4411
imp 4412 89
* 51 17
s 4414
= 7 4415
imp 4416 89
all 4417
imp 4418 89
* 1 4415
+ 4420 5
= 112 4421
imp 4422 89
all 4423
imp 4424 89
imp 4425 89
imp 4419 4426
imp 4427 89
imp 4413 4428
imp 4398 4429
spec 4197 0 1791
spec 4430 51 4431
spec 760 230 1791
mp 4394 4432 4433
mp 4390 4434 1791
mp 263 1791 4435
= 5 243
imp 4437 89
* 287 230
s 4439
= 286 4440
imp 4441 89
all 4442
imp 4443 89
* 1 4440
+ 4445 284
= 383 4446
imp 4447 89
all 4448
imp 4449 89
imp 4450 89
imp 4444 4451
imp 4452 89
+ 287 1
= 4454 532
imp 4455 89
all 4456
imp 4457 89
s 227
+ 4459 1
= 4460 653
imp 4461 89
all 4462
imp 4463 89
* 4459 383
s 4465
= 7 4466
imp 4467 89
all 4468
imp 4469 89
* 1 4466
+ 4471 5
= 243 4472
imp 4473 89
all 4474
imp 4475 89
imp 4476 89
imp 4470 4477
imp 4478 89
* 4459 127
s 4480
= 7 4481
imp 4482 89
all 4483
imp 4484 89
* 1 4481
+ 4486 5
= 230 4487
imp 4488 89
all 4489
imp 4490 89
imp 4491 89
imp 4485 4492
imp 4493 89
imp 4479 4494
imp 4464 4495
imp 1204 4194
imp 4299 4497
all 4498
spec 4499 6 1791
spec 4496 58 4500
= 4460 6
imp 4502 89
all 4503
imp 4504 89
imp 3302 4505
spec 175 6 1791
spec 4506 243 4507
mp 378 4508 1791
mp 4458 4501 4509
= 382 652
imp 4511 89
all 4512
imp 4513 89
* 227 383
s 4515
= 7 4516
imp 4517 89
all 4518
imp 4519 89
* 1 4516
+ 4521 5
= 243 4522
imp 4523 89
all 4524
imp 4525 89
imp 4526 89
imp 4520 4527
imp 4528 89
* 227 5
s 4530
+ 4531 1
= 4532 4466
imp 4533 89
all 4534
imp 4535 89
+ 4471 4530
= 243 4537
imp 4538 89
all 4539
imp 4540 89
imp 4541 89
imp 4536 4542
imp 4543 89
imp 4529 4544
imp 4514 4545
* 287 243
s 4547
= 286 4548
imp 4549 89
all 4550
imp 4551 89
* 1 4548
+ 4553 284
= 245 4554
imp 4555 89
all 4556
imp 4557 89
imp 4558 89
imp 4552 4559
imp 4560 89
imp 1204 4561
imp 1351 4562
all 4563
spec 4564 5 1791
spec 4546 1 4565
mp 378 4566 1791
all 4499
imp 1735 1237
all 4569
all 4570
= 382 653
imp 4572 89
all 4573
imp 4574 89
imp 1131 4529
imp 4575 4576
imp 4571 4577
* 168 652
s 4579
= 7 4580
imp 4581 89
all 4582
imp 4583 89
* 1 4580
+ 4585 5
= 346 4586
imp 4587 89
all 4588
imp 4589 89
imp 4590 89
imp 4584 4591
imp 4592 89
imp 4593 1204
imp 458 4594
all 4595
all 4596
imp 4194 1204
imp 4299 4598
imp 4597 4599
all 4600
* 168 346
s 4602
= 7 4603
imp 4604 89
all 4605
imp 4606 89
* 1 4603
+ 4608 5
= 307 4609
imp 4610 89
all 4611
imp 4612 89
imp 4613 89
imp 4607 4614
imp 4615 89
imp 4616 1236
imp 1030 4617
all 4618
all 4619
imp 1045 1236
imp 1244 4621
imp 4620 4622
all 4623
all 4624
* 168 307
s 4626
= 7 4627
imp 4628 89
all 4629
imp 4630 89
* 1 4627
+ 4632 5
= 336 4633
imp 4634 89
all 4635
imp 4636 89
imp 4637 89
imp 4631 4638
imp 4639 89
= 346 1038
imp 4641 89
all 4642
imp 4643 89
imp 4644 89
imp 1036 4645
imp 4646 89
imp 4640 4647
imp 1030 4648
all 4649
all 4650
= 245 1150
imp 4652 89
all 4653
imp 4654 89
imp 4655 89
imp 1148 4656
imp 4657 89
imp 4658 4593
imp 1244 4659
imp 4651 4660
all 4661
all 4662
all 4663
* 168 336
s 4665
= 7 4666
imp 4667 89
all 4668
imp 4669 89
* 1 4666
+ 4671 5
= 264 4672
imp 4673 89
all 4674
imp 4675 89
imp 4676 89
imp 4670 4677
imp 4678 89
imp 4679 1045
imp 1030 4680
all 4681
all 4682
imp 1251 4616
imp 1244 4684
imp 4683 4685
all 4686
all 4687
all 4688
all 4689
= 1431 1229
imp 4691 89
all 4692
imp 4693 89
imp 4694 89
imp 1227 4695
imp 4696 89
imp 4697 1045
imp 1030 4698
all 4699
all 4700
= 336 1038
imp 4702 89
all 4703
imp 4704 89
imp 4705 89
imp 1036 4706
imp 4707 89
imp 1251 4708
imp 1244 4709
imp 4701 4710
all 4711
all 4712
all 4713
all 4714
all 4715
spec 1260 230 1791
spec 4716 127 4717
spec 4690 112 4718
spec 4664 17 4719
spec 4625 451 4720
spec 4601 5 4721
spec 4578 1 4722
mp 4568 4723 1791
mp 4148 4724 1791
mp 283 4725 1791
mp 4194 4567 4726
mp 4453 4510 4727
intro 4728
= 25 245
imp 4730 89
all 4731
imp 4732 89
imp 2879 89
imp 4734 3302
imp 121 4735
spec 210 5 1791
spec 4736 243 4737
= 382 6
imp 4739 89
all 4740
imp 4741 89
imp 4742 121
spec 792 5 1791
spec 4743 243 4744
mp 4148 4745 1791
mp 4733 4738 4746
mp 4438 4747 1791
mp 378 4729 4748
mp 302 1791 4749
intro 4750
* 6 17
s 4752
+ 4753 1
s 6
* 4755 127
s 4756
= 4754 4757
imp 4758 89
all 4759
imp 4760 89
* 1 4757
+ 4762 4752
= 230 4763
imp 4764 89
all 4765
imp 4766 89
imp 4767 89
imp 4761 4768
imp 4769 89
subst 2766 5 243 1791 3038
+ 655 1
* 1739 127
s 4773
= 4772 4774
imp 4775 89
all 4776
imp 4777 89
* 1 4774
+ 4779 654
= 230 4780
imp 4781 89
all 4782
imp 4783 89
imp 4784 89
imp 4778 4785
imp 4786 89
* 532 112
s 4788
= 7 4789
imp 4790 89
all 4791
imp 4792 89
* 1 4789
+ 4794 5
= 127 4795
imp 4796 89
all 4797
imp 4798 89
imp 4799 89
imp 4793 4800
imp 4801 89
= 1382 4789
imp 4803 89
all 4804
imp 4805 89
+ 4794 243
= 127 4807
imp 4808 89
all 4809
imp 4810 89
imp 4811 89
imp 4806 4812
imp 4813 89
* 653 127
s 4815
= 2320 4816
imp 4817 89
all 4818
imp 4819 89
* 1 4816
+ 4821 245
= 230 4822
imp 4823 89
all 4824
imp 4825 89
imp 4826 89
imp 4820 4827
imp 4828 89
= 7 4816
imp 4830 89
all 4831
imp 4832 89
+ 4821 5
= 230 4834
imp 4835 89
all 4836
imp 4837 89
imp 4838 89
imp 4833 4839
imp 4840 89
= 243 1
imp 4841 4842
imp 4829 4843
* 347 230
s 4845
= 169 4846
imp 4847 89
all 4848
imp 4849 89
* 1 4846
+ 4851 17
= 383 4852
imp 4853 89
all 4854
imp 4855 89
imp 4856 89
imp 4850 4857
imp 4858 89
= 7 4846
imp 4860 89
all 4861
imp 4862 89
+ 4851 5
= 383 4864
imp 4865 89
all 4866
imp 4867 89
imp 4868 89
imp 4863 4869
imp 4870 89
imp 4871 104
imp 4859 4872
all 4873
= 169 4516
imp 4875 89
all 4876
imp 4877 89
+ 4521 17
= 243 4879
imp 4880 89
all 4881
imp 4882 89
imp 4883 89
imp 4878 4884
imp 4885 89
imp 4529 104
imp 4886 4887
all 4888
all 4889
= 245 981
imp 4891 89
all 4892
imp 4893 89
imp 4894 89
imp 979 4895
imp 4896 89
= 245 1124
imp 4898 89
all 4899
imp 4900 89
imp 4901 89
imp 1123 4902
imp 4903 89
imp 4904 104
imp 4897 4905
all 4906
all 4907
all 4908
spec 1137 112 1791
spec 4909 17 4910
spec 4890 243 4911
spec 4874 383 4912
spec 4844 1 4913
* 532 230
s 4915
= 1382 4916
imp 4917 89
all 4918
imp 4919 89
* 1 4916
+ 4921 243
= 383 4922
imp 4923 89
all 4924
imp 4925 89
imp 4926 89
imp 4920 4927
imp 4928 89
= 2320 532
imp 4930 89
all 4931
imp 4932 89
= 2553 653
imp 4934 89
all 4935
imp 4936 89
* 653 383
s 4938
= 7 4939
imp 4940 89
all 4941
imp 4942 89
* 1 4939
+ 4944 5
= 243 4945
imp 4946 89
all 4947
imp 4948 89
imp 4949 89
imp 4943 4950
imp 4951 89
imp 4952 4841
imp 4937 4953
spec 4499 243 1791
spec 4954 383 4955
spec 92 451 1791
mp 4933 4956 4957
mp 4929 4958 1791
mp 4814 4914 4959
= 169 944
imp 4961 89
all 4962
imp 4963 89
* 1 944
+ 4965 17
= 230 4966
imp 4967 89
all 4968
imp 4969 89
imp 4970 89
imp 4964 4971
imp 4972 89
subst 4973 5 243 1791 1791
mp 4802 4960 4974
subst 4787 383 1 4975 1791
subst 4770 243 5 4771 4976
mp 302 1791 4977
intro 4978
mp 4438 4751 4979
intro 4980
dne 4981
intro 4982
intro 4983
gen 4984
gen 4985
mp 4151 1791 4986
mp 4169 4987 1791
intro 4988
mp 4172 4436 4989
intro 4990
mp 4175 4375 4991
intro 4992
mp 4373 4374 4993
intro 4994
intro 4995
mp 4198 1791 1791
intro 4997
intro 4998
mp 4200 1791 4999
intro 5000
dne 5001
mp 4198 4996 5002
intro 5003
mp 4169 1791 1791
intro 5005
intro 5006
mp 4200 1791 5007
intro 5008
dne 5009
mp 4169 5004 5010
intro 5011
mp 4201 5012 1791
mp 4332 1791 5013
intro 5014
gen 5015
mp 4203 1791 5016
intro 5017
dne 5018
mp 4295 1791 5019
intro 5020
gen 5021
mp 4206 4265 5022
intro 5023
dne 5024
intro 5025
mp 1185 1791 1791
intro 5027
intro 5028
mp 1266 1791 5029
intro 5030
dne 5031
mp 1185 5026 5032
intro 5033
mp 1264 1791 1791
intro 5035
intro 5036
mp 1266 1791 5037
intro 5038
dne 5039
mp 1264 5034 5040
intro 5041
mp 1267 1791 1791
intro 5043
intro 5044
mp 1269 1791 5045
intro 5046
dne 5047
mp 1267 5042 5048
intro 5049
mp 263 1791 1791
intro 5051
intro 5052
mp 1269 1791 5053
intro 5054
dne 5055
mp 263 5050 5056
intro 5057
mp 1270 5058 1791
mp 4181 1791 5059
intro 5060
gen 5061
mp 1272 1791 5062
intro 5063
dne 5064
mp 4144 1791 5065
intro 5066
gen 5067
mp 1275 1791 5068
intro 5069
dne 5070
intro 5071
gen 5072
gen 5073
mp 1317 4117 5074
intro 5075
* 227 243
s 5077
= 7 5078
imp 5079 89
all 5080
imp 5081 89
* 1 5078
+ 5083 5
= 245 5084
imp 5085 89
all 5086
imp 5087 89
imp 5088 89
imp 5082 5089
imp 5090 89
imp 5091 89
all 5092
imp 1236 89
all 5094
imp 5095 89
= 346 276
imp 5097 89
all 5098
imp 5099 89
imp 5100 89
imp 274 5101
imp 5102 89
imp 5103 89
all 5104
imp 5105 89
all 5106
spec 859 383 1791
spec 5107 230 5108
spec 5096 5 5109
= 169 5078
imp 5111 89
all 5112
imp 5113 89
+ 5083 17
= 245 5115
imp 5116 89
all 5117
imp 5118 89
imp 5119 89
imp 5114 5120
imp 5121 89
* 344 245
s 5123
= 7 5124
imp 5125 89
all 5126
imp 5127 89
* 1 5124
+ 5129 5
= 652 5130
imp 5131 89
all 5132
imp 5133 89
imp 5134 89
imp 5128 5135
imp 5136 89
= 169 903
imp 5138 89
all 5139
imp 5140 89
* 1 903
+ 5142 17
= 383 5143
imp 5144 89
all 5145
imp 5146 89
imp 5147 89
imp 5141 5148
imp 5149 89
= 7 903
imp 5151 89
all 5152
imp 5153 89
+ 5142 5
= 383 5155
imp 5156 89
all 5157
imp 5158 89
imp 5159 89
imp 5154 5160
imp 5161 89
* 344 383
s 5163
= 169 5164
imp 5165 89
all 5166
imp 5167 89
* 1 5164
+ 5169 17
= 243 5170
imp 5171 89
all 5172
imp 5173 89
imp 5174 89
imp 5168 5175
imp 5176 89
= 7 5164
imp 5178 89
all 5179
imp 5180 89
+ 5169 5
= 243 5182
imp 5183 89
all 5184
imp 5185 89
imp 5186 89
imp 5181 5187
imp 5188 89
imp 5189 104
imp 5177 5190
* 231 243
s 5192
= 169 5193
imp 5194 89
all 5195
imp 5196 89
* 1 5193
+ 5198 17
= 245 5199
imp 5200 89
all 5201
imp 5202 89
imp 5203 89
imp 5197 5204
imp 5205 89
= 7 5193
imp 5207 89
all 5208
imp 5209 89
+ 5198 5
= 245 5211
imp 5212 89
all 5213
imp 5214 89
imp 5215 89
imp 5210 5216
imp 5217 89
imp 5218 104
imp 5206 5219
all 5220
* 227 245
s 5222
= 169 5223
imp 5224 89
all 5225
imp 5226 89
* 1 5223
+ 5228 17
= 652 5229
imp 5230 89
all 5231
imp 5232 89
imp 5233 89
imp 5227 5234
imp 5235 89
= 7 5223
imp 5237 89
all 5238
imp 5239 89
+ 5228 5
= 652 5241
imp 5242 89
all 5243
imp 5244 89
imp 5245 89
imp 5240 5246
imp 5247 89
imp 5248 104
imp 5236 5249
all 5250
all 5251
= 346 981
imp 5253 89
all 5254
imp 5255 89
imp 5256 89
imp 979 5257
imp 5258 89
= 346 1124
imp 5260 89
all 5261
imp 5262 89
imp 5263 89
imp 1123 5264
imp 5265 89
imp 5266 104
imp 5259 5267
all 5268
all 5269
all 5270
spec 1137 230 1791
spec 5271 127 5272
spec 5252 17 5273
spec 5221 1 5274
spec 5191 5 5275
imp 5137 5189
imp 450 5277
imp 1189 4594
all 5279
spec 5280 17 1791
spec 5278 1 5281
mp 3047 5282 1791
mp 5091 5283 1791
mp 5162 5276 5284
mp 5150 5285 1791
subst 5137 1 5 5286 1791
mp 5122 1791 5287
intro 5288
gen 5289
mp 5093 5110 5290
intro 5291
dne 5292
intro 5293
intro 5294
intro 5295
gen 5296
gen 5297
gen 5298
gen 5299
gen 5300
gen 5301
gen 5302
mp 1261 5076 5303
intro 5304
imp 887 808
imp 769 5306
all 5307
+ 230 17
+ 5309 1
= 5310 5
imp 5311 89
all 5312
imp 5313 89
imp 5314 89
imp 5308 5315
imp 5316 89
imp 5317 89
imp 769 5318
imp 5319 89
imp 5320 89
all 5321
+ 619 1
= 5323 5
imp 5324 89
all 5325
imp 5326 89
imp 5327 89
imp 811 5328
imp 5329 89
imp 5330 89
imp 769 5331
imp 5332 89
imp 5333 89
all 5334
imp 5335 89
spec 821 113 1791
spec 5336 5 5337
imp 1236 283
imp 3382 5339
all 5340
all 5341
imp 5342 89
imp 3400 5343
imp 5344 89
imp 5345 89
all 5346
imp 5347 89
imp 5348 89
all 5349
imp 5350 89
imp 1204 1157
imp 1189 5352
all 5353
all 5354
imp 5355 89
all 5356
= 1929 5
imp 5358 89
all 5359
imp 5360 89
imp 1817 808
imp 769 5362
all 5363
= 1389 5
imp 5365 89
all 5366
imp 5367 89
imp 1236 1157
imp 3382 5369
all 5370
all 5371
imp 5372 89
all 5373
imp 5374 89
imp 5368 5375
imp 5364 5376
imp 769 5377
imp 4593 1157
imp 1030 5379
all 5380
all 5381
imp 5382 89
all 5383
imp 5384 89
imp 3721 5385
imp 811 5386
imp 769 5387
all 5388
+ 245 1
= 5390 5
imp 5391 89
all 5392
imp 5393 89
= 307 1038
imp 5395 89
all 5396
imp 5397 89
imp 5398 89
imp 1036 5399
imp 5400 89
imp 5401 1157
imp 1030 5402
all 5403
all 5404
imp 5405 89
all 5406
imp 5407 89
imp 5394 5408
imp 811 5409
imp 769 5410
all 5411
all 5412
spec 1170 127 1791
spec 5413 112 5414
spec 5389 17 5415
spec 5378 1 5416
mp 769 5417 1791
mp 5308 5418 1791
= 1929 5309
imp 5420 89
all 5421
imp 5422 89
= 1389 619
imp 5424 89
all 5425
imp 5426 89
imp 5327 5368
imp 5427 5428
= 2326 17
imp 5430 89
all 5431
imp 5432 89
imp 108 3721
imp 5433 5434
all 5435
+ 127 5
spec 125 127 1791
spec 5436 5437 5438
spec 5429 1 5439
= 5437 5437
spec 5421 5 1791
refl 5437
law 5443
mp 5441 5442 5444
intro 5445
mp 5423 5440 5446
mp 5314 5447 1791
mp 5361 5419 5448
imp 4593 283
imp 378 5450
all 5451
all 5452
imp 5453 89
imp 3456 5454
imp 5455 89
imp 5456 89
all 5457
imp 5458 89
imp 5459 89
all 5460
imp 5461 89
= 345 4075
imp 5463 89
all 5464
imp 5465 89
* 1 4075
+ 5467 127
= 5 5468
imp 5469 89
all 5470
imp 5471 89
imp 5472 89
imp 5466 5473
imp 5474 89
= 127 4187
imp 5476 89
all 5477
imp 5478 89
imp 5479 89
imp 4185 5480
imp 5481 89
= 112 4187
imp 5483 89
all 5484
imp 5485 89
imp 5486 89
imp 4185 5487
imp 5488 89
imp 5482 5489
imp 3382 5490
all 5491
all 5492
imp 5493 89
imp 5475 5494
imp 5495 89
imp 5496 89
all 5497
imp 1817 935
imp 769 5499
all 5500
= 8 383
imp 5502 89
all 5503
imp 5504 89
imp 5505 1016
imp 769 5506
all 5507
* 384 127
s 5509
= 169 5510
imp 5511 89
all 5512
imp 5513 89
* 1 5510
+ 5515 17
= 5 5516
imp 5517 89
all 5518
imp 5519 89
imp 5520 89
imp 5514 5521
imp 5522 89
= 230 1038
imp 5524 89
all 5525
imp 5526 89
imp 5527 89
imp 1036 5528
imp 5529 89
imp 5530 1052
imp 378 5531
all 5532
all 5533
imp 5534 89
imp 5523 5535
imp 5536 89
imp 5537 89
all 5538
imp 5539 89
imp 804 5540
imp 5508 5541
imp 1012 5542
imp 804 891
imp 769 5544
all 5545
= 5 5143
imp 5547 89
all 5548
imp 5549 89
imp 5550 89
imp 5141 5551
imp 5552 89
= 383 1197
imp 5554 89
all 5555
imp 5556 89
imp 5557 89
imp 1195 5558
imp 5559 89
= 112 1197
imp 5561 89
all 5562
imp 5563 89
imp 5564 89
imp 1195 5565
imp 5566 89
imp 5560 5567
imp 1030 5568
all 5569
all 5570
imp 5571 89
imp 5553 5572
imp 5573 89
imp 5574 89
all 5575
imp 5576 89
imp 887 5577
imp 5546 5578
imp 883 5579
all 5580
spec 1068 1 1791
spec 1067 5 5582
spec 5581 112 5583
spec 5543 17 5584
mp 765 5585 1791
mp 5501 5586 1791
= 5323 17
imp 5588 89
all 5589
imp 5590 89
= 113 619
imp 5592 89
all 5593
imp 5594 89
= 128 2122
imp 5596 89
all 5597
imp 5598 89
+ 2122 1
= 5600 5
imp 5601 89
all 5602
imp 5603 89
imp 5604 1142
imp 5599 5605
= 1929 17
imp 5607 89
all 5608
imp 5609 89
imp 108 5361
imp 5610 5611
all 5612
spec 125 17 1791
spec 5613 5309 5614
spec 5606 5 5615
+ 17 230
= 5617 5309
spec 5593 230 1791
+ 1 112
= 113 5620
spec 15 17 1791
spec 5621 230 5622
mp 5618 5619 5623
intro 5624
mp 5595 5616 5625
mp 5591 5626 1791
mp 117 5587 5627
= 1922 1520
imp 5629 89
all 5630
imp 5631 89
+ 1525 383
= 17 5633
imp 5634 89
all 5635
imp 5636 89
imp 5637 89
imp 5632 5638
imp 5639 89
imp 4616 283
imp 1515 5641
all 5642
all 5643
imp 5644 89
imp 5640 5645
imp 5646 89
imp 5647 89
all 5648
imp 5649 89
imp 5650 89
all 5651
imp 5652 89
spec 5651 1 1791
imp 1236 5489
imp 3382 5655
all 5656
all 5657
imp 5658 89
imp 5475 5659
imp 5660 89
spec 5457 17 1791
mp 5475 1791 1791
= 382 245
imp 5664 89
all 5665
imp 5666 89
= 230 4522
imp 5668 89
all 5669
imp 5670 89
imp 5671 89
imp 4520 5672
imp 5673 89
= 127 4522
imp 5675 89
all 5676
imp 5677 89
imp 5678 89
imp 4520 5679
imp 5680 89
imp 5674 5681
imp 5667 5682
= 230 1197
imp 5684 89
all 5685
imp 5686 89
imp 5687 89
imp 1195 5688
imp 5689 89
imp 5560 5690
imp 1515 5691
all 5692
spec 5693 5 1791
spec 5683 1 5694
mp 3382 5695 1791
* 227 652
s 5697
= 7 5698
imp 5699 89
all 5700
imp 5701 89
* 1 5698
+ 5703 5
= 346 5704
imp 5705 89
all 5706
imp 5707 89
imp 5708 89
imp 5702 5709
imp 5710 89
imp 5711 5674
imp 5667 5712
imp 4616 5560
imp 1515 5714
all 5715
spec 5716 5 1791
spec 5713 1 5717
mp 3382 5718 1791
mp 1236 5719 1791
mp 5482 5696 5720
intro 5721
intro 5722
gen 5723
gen 5724
mp 5658 5663 5725
intro 5726
mp 5661 5662 5727
intro 5728
mp 5459 5654 5729
intro 5730
intro 5731
mp 5493 1791 1791
intro 5733
intro 5734
mp 5495 1791 5735
intro 5736
dne 5737
mp 5493 5732 5738
intro 5739
intro 5663
intro 5741
mp 5495 1791 5742
intro 5743
dne 5744
mp 5475 5740 5745
intro 5746
mp 5496 5747 1791
mp 5653 1791 5748
intro 5749
gen 5750
mp 5498 5628 5751
intro 5752
dne 5753
mp 5462 1791 5754
intro 5755
gen 5756
mp 5357 5449 5757
intro 5758
dne 5759
intro 5760
mp 5314 1791 1791
intro 5762
intro 5763
mp 5316 1791 5764
intro 5765
dne 5766
mp 5314 5761 5767
intro 5768
mp 5308 1791 1791
intro 5770
intro 5771
mp 5316 1791 5772
intro 5773
dne 5774
mp 5308 5769 5775
intro 5776
mp 5317 1791 1791
intro 5778
intro 5779
mp 5319 1791 5780
intro 5781
dne 5782
mp 5317 5777 5783
intro 5784
mp 769 1791 1791
intro 5786
intro 5787
mp 5319 1791 5788
intro 5789
dne 5790
mp 769 5785 5791
intro 5792
mp 5320 5793 1791
mp 5351 1791 5794
intro 5795
gen 5796
mp 5322 5338 5797
intro 5798
dne 5799
gen 5800
gen 5801
gen 5802
gen 5803
mp 1221 5305 5804
intro 5805
= 169 127
imp 5807 89
all 5808
imp 5809 89
imp 1204 5489
imp 5810 5811
all 5812
all 5813
imp 5814 89
all 5815
imp 5816 89
imp 804 5817
all 5818
spec 5818 5 1791
spec 92 5 1791
mp 3347 5820 5821
intro 5822
= 169 344
imp 5824 89
all 5825
imp 5826 89
imp 5827 5811
all 5828
all 5829
imp 5830 89
all 5831
imp 5832 89
imp 942 5833
imp 5818 5834
all 5835
= 2 17
imp 5837 89
all 5838
imp 5839 89
imp 740 1158
all 5841
all 5842
imp 5843 89
all 5844
imp 5845 89
imp 5840 5846
ind 5818
= 0 276
imp 5849 89
all 5850
imp 5851 89
imp 5852 89
imp 274 5853
imp 5854 89
imp 4194 5855
imp 740 5856
all 5857
all 5858
spec 5844 0 1791
= 382 0
imp 5861 89
all 5862
imp 5863 89
imp 97 3302
imp 5864 5865
spec 3311 0 3312
spec 5866 5 5867
mp 740 5868 1791
spec 97 5 1791
mp 5840 5869 5870
mp 3297 3298 5871
intro 5872
dne 5873
intro 5874
intro 5875
gen 5876
gen 5877
mp 5859 5860 5878
intro 5879
intro 5880
mp 5847 5848 5881
mp 804 1791 1791
= 169 231
imp 5884 89
all 5885
imp 5886 89
imp 1236 1052
imp 5887 5888
all 5889
all 5890
imp 5891 89
all 5892
imp 5893 89
imp 4529 89
all 5895
imp 1204 89
all 5897
imp 5898 89
= 652 276
imp 5900 89
all 5901
imp 5902 89
imp 5903 89
imp 274 5904
imp 5905 89
imp 5906 89
all 5907
imp 5908 89
all 5909
spec 859 230 1791
spec 5910 127 5911
spec 5899 5 5912
imp 4593 5567
imp 1280 5914
all 5915
all 5916
imp 5917 89
all 5918
imp 5919 89
* 344 230
s 5921
= 169 5922
imp 5923 89
all 5924
imp 5925 89
* 1 5922
+ 5927 17
= 5 5928
imp 5929 89
all 5930
imp 5931 89
imp 5932 89
imp 5926 5933
imp 5934 89
imp 5690 5567
imp 1189 5936
all 5937
all 5938
imp 5939 89
imp 5935 5940
imp 5941 89
imp 5942 89
all 5943
= 756 230
imp 5945 89
all 5946
imp 5947 89
= 59 383
imp 5949 89
all 5950
imp 5951 89
imp 1817 5952
imp 769 5953
all 5954
* 231 383
s 5956
= 169 5957
imp 5958 89
all 5959
imp 5960 89
* 1 5957
+ 5962 17
= 5 5963
imp 5964 89
all 5965
imp 5966 89
imp 5967 89
imp 5961 5968
imp 5969 89
= 383 1229
imp 5971 89
all 5972
imp 5973 89
imp 5974 89
imp 1227 5975
imp 5976 89
= 112 1229
imp 5978 89
all 5979
imp 5980 89
imp 5981 89
imp 1227 5982
imp 5983 89
imp 5977 5984
imp 3382 5985
all 5986
all 5987
imp 5988 89
imp 5970 5989
imp 5990 89
imp 5991 89
all 5992
imp 5993 89
imp 1817 5994
imp 5955 5995
imp 5948 5996
= 756 383
imp 5998 89
all 5999
imp 6000 89
= 59 243
imp 6002 89
all 6003
imp 6004 89
imp 804 6005
imp 769 6006
all 6007
= 5 5115
imp 6009 89
all 6010
imp 6011 89
imp 6012 89
imp 5114 6013
imp 6014 89
= 243 4586
imp 6016 89
all 6017
imp 6018 89
imp 6019 89
imp 4584 6020
imp 6021 89
= 112 4586
imp 6023 89
all 6024
imp 6025 89
imp 6026 89
imp 4584 6027
imp 6028 89
imp 6022 6029
imp 1030 6030
all 6031
all 6032
imp 6033 89
imp 6015 6034
imp 6035 89
imp 6036 89
all 6037
imp 6038 89
imp 5505 6039
imp 6008 6040
imp 6001 6041
all 6042
= 245 1038
imp 6044 89
all 6045
imp 6046 89
imp 6047 89
imp 1036 6048
imp 6049 89
imp 6050 1052
imp 1030 6051
all 6052
all 6053
imp 6054 89
imp 1026 6055
imp 6056 89
imp 6057 89
all 6058
imp 6059 89
imp 804 6060
imp 1019 6061
imp 1012 6062
all 6063
all 6064
spec 1068 5 1791
spec 6065 112 6066
spec 6043 17 6067
spec 5997 1 6068
mp 883 6069 1791
= 8 243
imp 6071 89
all 6072
imp 6073 89
imp 6074 5952
imp 769 6075
spec 6076 1 1791
mp 769 6077 1791
= 128 383
imp 6079 89
all 6080
imp 6081 89
= 25 230
imp 6083 89
all 6084
imp 6085 89
imp 5361 108
imp 6086 6087
spec 125 1 1791
spec 124 112 6089
spec 6088 230 6090
mp 887 6091 1791
mp 6082 6092 1791
mp 5505 6078 6093
intro 6094
intro 6095
gen 6096
mp 894 6070 6097
= 2326 127
imp 6099 89
all 6100
imp 6101 89
imp 5394 108
imp 4733 6103
spec 124 383 6089
spec 6104 112 6105
* 344 243
s 6107
= 7 6108
imp 6109 89
all 6110
imp 6111 89
* 1 6108
+ 6113 5
= 245 6114
imp 6115 89
all 6116
imp 6117 89
imp 6118 89
imp 6112 6119
imp 6120 89
= 8 245
imp 6122 89
all 6123
imp 6124 89
imp 6121 6125
= 8 652
imp 6127 89
all 6128
imp 6129 89
imp 1236 6130
all 6131
= 8 346
imp 6133 89
all 6134
imp 6135 89
imp 5103 6136
all 6137
all 6138
spec 1073 383 1791
spec 6139 230 6140
spec 6132 17 6141
spec 6126 1 6142
mp 4529 6143 1791
mp 6074 6106 6144
mp 6102 6145 1791
mp 887 6098 6146
imp 4616 5984
imp 4015 6148
all 6149
all 6150
imp 6151 89
all 6152
imp 6153 89
spec 6152 1 1791
= 5 230
imp 6156 89
= 382 243
imp 6158 89
all 6159
imp 6160 89
= 383 5241
imp 6162 89
all 6163
imp 6164 89
imp 6165 89
imp 5240 6166
imp 6167 89
= 127 5241
imp 6169 89
all 6170
imp 6171 89
imp 6172 89
imp 5240 6173
imp 6174 89
imp 6168 6175
imp 6161 6176
= 230 4586
imp 6178 89
all 6179
imp 6180 89
imp 6181 89
imp 4584 6182
imp 6183 89
imp 6022 6184
imp 378 6185
all 6186
spec 6187 5 1791
spec 6177 1 6188
mp 1189 6189 1791
* 227 346
s 6191
= 7 6192
imp 6193 89
all 6194
imp 6195 89
* 1 6192
+ 6197 5
= 307 6198
imp 6199 89
all 6200
imp 6201 89
imp 6202 89
imp 6196 6203
imp 6204 89
imp 6205 6168
imp 6161 6206
imp 4640 6022
imp 378 6208
all 6209
spec 6210 5 1791
spec 6207 1 6211
mp 1189 6212 1791
mp 4593 6213 1791
mp 5690 6190 6214
intro 6215
spec 4736 230 4737
spec 4743 230 4744
mp 1280 6218 1791
mp 3083 6217 6219
mp 6157 6220 1791
mp 1189 6216 6221
mp 5567 1791 6222
intro 6223
* 6 245
s 6225
= 169 6226
imp 6227 89
all 6228
imp 6229 89
* 1 6226
+ 6231 17
= 127 6232
imp 6233 89
all 6234
imp 6235 89
imp 6236 89
imp 6230 6237
imp 6238 89
subst 2766 5 230 1791 3038
* 384 652
s 6241
= 7 6242
imp 6243 89
all 6244
imp 6245 89
* 1 6242
+ 6247 5
= 346 6248
imp 6249 89
all 6250
imp 6251 89
imp 6252 89
imp 6246 6253
imp 6254 89
* 451 245
s 6256
= 7 6257
imp 6258 89
all 6259
imp 6260 89
* 1 6257
+ 6262 5
= 127 6263
imp 6264 89
all 6265
imp 6266 89
imp 6267 89
imp 6261 6268
imp 6269 89
= 345 6242
imp 6271 89
all 6272
imp 6273 89
+ 6247 127
= 346 6275
imp 6276 89
all 6277
imp 6278 89
imp 6279 89
imp 6274 6280
imp 6281 89
* 451 346
s 6283
= 232 6284
imp 6285 89
all 6286
imp 6287 89
* 1 6284
+ 6289 230
= 307 6290
imp 6291 89
all 6292
imp 6293 89
imp 6294 89
imp 6288 6295
imp 6296 89
= 7 6284
imp 6298 89
all 6299
imp 6300 89
+ 6289 5
= 307 6302
imp 6303 89
all 6304
imp 6305 89
imp 6306 89
imp 6301 6307
imp 6308 89
= 127 1
imp 6309 6310
imp 6297 6311
* 532 307
s 6313
= 169 6314
imp 6315 89
all 6316
imp 6317 89
* 1 6314
+ 6319 17
= 336 6320
imp 6321 89
all 6322
imp 6323 89
imp 6324 89
imp 6318 6325
imp 6326 89
= 7 6314
imp 6328 89
all 6329
imp 6330 89
+ 6319 5
= 336 6332
imp 6333 89
all 6334
imp 6335 89
imp 6336 89
imp 6331 6337
imp 6338 89
imp 6339 104
imp 6327 6340
all 6341
* 227 336
s 6343
= 169 6344
imp 6345 89
all 6346
imp 6347 89
* 1 6344
+ 6349 17
= 264 6350
imp 6351 89
all 6352
imp 6353 89
imp 6354 89
imp 6348 6355
imp 6356 89
= 7 6344
imp 6358 89
all 6359
imp 6360 89
+ 6349 5
= 264 6362
imp 6363 89
all 6364
imp 6365 89
imp 6366 89
imp 6361 6367
imp 6368 89
imp 6369 104
imp 6357 6370
all 6371
all 6372
= 1431 981
imp 6374 89
all 6375
imp 6376 89
imp 6377 89
imp 979 6378
imp 6379 89
= 1431 1124
imp 6381 89
all 6382
imp 6383 89
imp 6384 89
imp 1123 6385
imp 6386 89
imp 6387 104
imp 6380 6388
all 6389
all 6390
all 6391
spec 1137 652 1791
spec 6392 245 6393
spec 6373 230 6394
spec 6342 112 6395
spec 6312 1 6396
mp 6282 6397 1791
mp 6255 6398 1791
subst 6270 112 1 6399 1791
intro 6400
* 6 346
s 6402
= 169 6403
imp 6404 89
all 6405
imp 6406 89
* 1 6403
+ 6408 17
= 307 6409
imp 6410 89
all 6411
imp 6412 89
imp 6413 89
imp 6407 6414
imp 6415 89
= 1 383
refl 230
law 6418
subst 6417 230 5 6240 6419
subst 6416 5 230 6420 1791
mp 6255 6401 6421
subst 6239 230 5 6240 6422
mp 5567 1791 6423
intro 6424
mp 6157 6224 6425
intro 6426
dne 6427
intro 6428
intro 6429
gen 6430
gen 6431
mp 5917 6155 6432
intro 6433
intro 6434
mp 5939 1791 1791
intro 6436
intro 6437
mp 5941 1791 6438
intro 6439
dne 6440
mp 5939 6435 6441
intro 6442
mp 5935 1791 1791
intro 6444
intro 6445
mp 5941 1791 6446
intro 6447
dne 6448
mp 5935 6443 6449
intro 6450
mp 5942 6451 1791
mp 6154 1791 6452
intro 6453
gen 6454
mp 5944 6147 6455
intro 6456
dne 6457
mp 5920 1791 6458
intro 6459
gen 6460
mp 5896 5913 6461
intro 6462
dne 6463
mp 5894 1791 6464
intro 6465
gen 6466
mp 5816 5883 6467
intro 6468
dne 6469
intro 6470
= 25 168
imp 6472 89
all 6473
imp 6474 89
imp 186 108
imp 6475 6476
spec 124 193 6089
spec 6477 17 6478
spec 102 1 1791
mp 102 6479 6480
mp 942 6481 1791
mp 804 6471 6482
intro 6483
intro 6484
gen 6485
mp 5836 5882 6486
mp 5819 5823 6487
intro 6488
intro 6489
intro 6490
gen 6491
gen 6492
gen 6493
gen 6494
mp 1171 5806 6495
intro 6496
+ 989 5
= 6498 230
imp 6499 89
all 6500
imp 6501 89
imp 6502 89
imp 1123 6503
imp 6504 89
+ 989 17
= 6506 230
imp 6507 89
all 6508
imp 6509 89
imp 6510 89
imp 979 6511
imp 6512 89
= 382 5922
imp 6514 89
all 6515
imp 6516 89
* 5922 1
+ 6518 112
= 6519 383
imp 6520 89
all 6521
imp 6522 89
imp 6523 89
imp 6517 6524
imp 6525 89
= 7 5922
imp 6527 89
all 6528
imp 6529 89
+ 6518 5
= 6531 383
imp 6532 89
all 6533
imp 6534 89
imp 6535 89
imp 6530 6536
imp 6537 89
imp 6538 2879
imp 6526 6539
* 5957 1
+ 6541 17
= 6542 243
imp 6543 89
all 6544
imp 6545 89
imp 6546 89
imp 5961 6547
imp 6548 89
= 7 5957
imp 6550 89
all 6551
imp 6552 89
+ 6541 5
= 6554 243
imp 6555 89
all 6556
imp 6557 89
imp 6558 89
imp 6553 6559
imp 6560 89
imp 6561 104
imp 6549 6562
all 6563
= 1094 245
imp 6565 89
all 6566
imp 6567 89
imp 6568 89
imp 1093 6569
imp 6570 89
= 828 245
imp 6572 89
all 6573
imp 6574 89
imp 6575 89
imp 826 6576
imp 6577 89
imp 6578 104
imp 6571 6579
all 6580
all 6581
spec 1113 127 1791
spec 6582 269 6583
spec 6564 5 6584
spec 6540 1 6585
+ 5927 5
= 383 6587
imp 6588 89
all 6589
imp 6590 89
imp 6591 89
imp 6530 6592
imp 6593 89
imp 6594 6538
* 1032 1
+ 6596 5
= 6597 243
imp 6598 89
all 6599
imp 6600 89
imp 6601 89
imp 1036 6602
imp 6603 89
imp 1045 6604
all 6605
= 245 276
imp 6607 89
all 6608
imp 6609 89
imp 6610 89
imp 274 6611
imp 6612 89
= 842 245
imp 6614 89
all 6615
imp 6616 89
imp 6617 89
imp 274 6618
imp 6619 89
imp 6613 6620
all 6621
all 6622
spec 1118 127 1791
spec 6623 112 6624
spec 6606 17 6625
spec 6595 5 6626
mp 988 6627 1791
mp 6513 6586 6628
spec 6595 1 6626
mp 1131 6630 1791
mp 6505 6629 6631
intro 6632
intro 6633
gen 6634
gen 6635
gen 6636
gen 6637
gen 6638
mp 1138 6497 6639
intro 6640
mp 274 1791 1791
intro 6642
intro 6643
mp 282 1791 6644
intro 6645
dne 6646
mp 274 1791 6647
mp 280 1791 1791
intro 6649
intro 6650
mp 282 1791 6651
intro 6652
dne 6653
spec 6508 1 1791
* 947 5
+ 6656 17
= 6657 1
= 1 230
refl 127
law 6660
subst 6659 127 276 1791 6661
= 6657 42
= 989 980
spec 66 270 1791
spec 6664 1 6665
refl 842
law 6667
subst 6663 841 275 6666 6668
subst 6658 276 127 6662 6669
mp 843 6655 6670
intro 6671
mp 6510 1791 6672
intro 6673
gen 6674
mp 279 6654 6675
intro 6676
dne 6677
mp 846 6648 6678
intro 6679
intro 6680
gen 6681
gen 6682
gen 6683
gen 6684
mp 1119 6641 6685
intro 6686
imp 1080 89
all 6688
+ 1075 17
= 1076 6690
+ 1 127
= 6692 5620
= 127 112
imp 6693 6694
+ 1 230
= 6696 13
= 230 5
imp 6697 6698
all 6699
spec 46 112 1791
spec 6700 17 6701
spec 6695 1075 6702
* 231 17
+ 6704 127
= 6705 1
= 383 1
* 231 1
+ 6708 112
+ 6704 112
= 6709 6710
imp 804 2879
imp 121 6712
spec 214 5 1791
spec 6713 1 6714
= 382 231
imp 6716 89
all 6717
imp 6718 89
= 345 384
imp 6720 89
all 6721
imp 6722 89
+ 3386 112
= 6724 383
+ 6708 127
= 6726 383
imp 6727 204
imp 6725 6728
imp 6723 6729
= 232 451
imp 6731 89
all 6732
imp 6733 89
+ 385 127
= 6735 243
* 384 1
+ 6737 230
= 6738 243
imp 6739 204
imp 6736 6740
imp 6734 6741
all 6742
= 1922 532
imp 6744 89
all 6745
imp 6746 89
+ 1519 230
= 6748 245
* 451 1
+ 6750 17
= 6751 245
imp 6752 204
imp 6749 6753
imp 6747 6754
all 6755
all 6756
+ 1355 112
= 6758 652
* 532 1
+ 6760 17
= 6761 652
imp 6762 204
imp 6759 6763
imp 2660 6764
all 6765
all 6766
all 6767
= 1076 346
= 1079 346
imp 6770 204
imp 6769 6771
imp 531 6772
all 6773
all 6774
all 6775
all 6776
spec 1088 230 1791
spec 6777 127 6778
spec 6768 17 6779
spec 6757 112 6780
spec 6743 1 6781
spec 6730 5 6782
mp 6719 6783 1791
mp 1080 6784 1791
mp 1077 6785 1791
mp 108 6715 6786
= 6705 383
= 6709 383
imp 6789 804
imp 6788 6790
imp 2084 6791
+ 385 230
= 6793 243
+ 6737 127
= 6795 243
imp 6796 204
imp 6794 6797
imp 2252 6798
all 6799
+ 1519 383
= 6801 245
imp 6802 6753
imp 2485 6803
all 6804
all 6805
spec 6768 112 6779
spec 6806 17 6807
spec 6800 5 6808
spec 6792 1 6809
mp 531 6810 1791
mp 1077 6811 1791
mp 1080 6812 1791
mp 204 6787 6813
subst 2766 5 1 6814 3038
subst 3041 1 5 6815 3125
refl 6690
law 6817
subst 6711 5 1 6816 6818
= 1 6724
refl 1079
law 6821
subst 6820 1079 230 1791 6822
subst 6707 1079 6690 6819 6823
subst 6706 230 6690 6824 1791
mp 6691 6703 6825
mp 1792 1791 6826
intro 6827
gen 6828
mp 6689 1791 6829
intro 6830
dne 6831
mp 37 1791 6832
intro 6833
gen 6834
mp 1097 1791 6835
intro 6836
dne 6837
intro 6838
mp 1105 1791 1791
intro 6840
intro 6841
mp 1107 1791 6842
intro 6843
dne 6844
mp 1105 6839 6845
intro 6846
mp 826 1791 1791
intro 6848
intro 6849
mp 1107 1791 6850
intro 6851
dne 6852
mp 826 6847 6853
intro 6854
mp 1108 6855 1791
intro 6856
mp 1098 1791 1791
intro 6858
intro 6859
mp 1100 1791 6860
intro 6861
dne 6862
mp 1098 6857 6863
intro 6864
mp 1093 1791 1791
intro 6866
intro 6867
mp 1100 1791 6868
intro 6869
dne 6870
mp 1093 6865 6871
intro 6872
mp 1101 6873 1791
intro 6874
intro 6875
gen 6876
gen 6877
gen 6878
gen 6879
mp 1114 6687 6880
intro 6881
s 6705
+ 6883 1
= 6884 6705
imp 6885 89
all 6886
imp 6887 89
spec 181 1076 1791
+ 6724 1
= 6890 6705
imp 6891 89
all 6892
imp 6893 89
= 6884 6724
imp 6895 89
all 6896
imp 6897 89
* 384 112
+ 6899 230
s 6900
+ 6901 1
* 384 17
+ 6903 127
= 6902 6904
imp 6905 89
all 6906
imp 6907 89
+ 6904 1
= 6909 5
imp 6910 89
all 6911
imp 6912 89
= 6902 5
imp 6914 89
all 6915
imp 6916 89
imp 6913 6917
imp 6908 6918
* 451 127
+ 6920 383
s 6921
+ 6922 1
= 6923 17
imp 6924 89
all 6925
imp 6926 89
= 6923 5
imp 6928 89
all 6929
imp 6930 89
imp 108 6931
imp 6927 6932
all 6933
s 1076
spec 125 6935 1791
spec 6934 1079 6936
spec 6919 1076 6937
+ 6704 231
+ 6939 1
= 6940 6724
imp 6941 89
all 6942
imp 6943 89
= 6884 6939
imp 6945 89
all 6946
imp 6947 89
+ 6899 384
= 6902 6949
imp 6950 89
all 6951
imp 6952 89
+ 6949 1
= 6954 5
imp 6955 89
all 6956
imp 6957 89
imp 6958 6917
imp 6953 6959
+ 1075 344
spec 6934 6961 6936
spec 6960 1079 6962
+ 6704 344
+ 6964 1
= 6965 6939
imp 6966 89
all 6967
imp 6968 89
= 6884 6964
imp 6970 89
all 6971
imp 6972 89
+ 6899 231
= 6902 6974
imp 6975 89
all 6976
imp 6977 89
+ 6974 1
= 6979 5
imp 6980 89
all 6981
imp 6982 89
imp 6983 6917
imp 6978 6984
+ 1075 227
spec 6934 6986 6936
spec 6985 6961 6987
= 6935 6986
= 6883 1
imp 6990 6917
spec 110 6935 1791
spec 6991 6986 6992
= 1 6964
addS 1075 112
law 6995
refl 6986
law 6997
subst 6994 6986 6935 6996 6998
mp 6989 6993 6999
mp 6973 6988 7000
+ 6704 1
= 7002 6704
imp 7003 89
all 7004
imp 7005 89
+ 6899 1
= 7007 6899
imp 7008 89
all 7009
imp 7010 89
+ 6899 5
= 6979 7012
imp 7013 89
all 7014
imp 7015 89
imp 1812 7016
imp 7011 7017
+ 6920 1
= 7019 6920
imp 7020 89
all 7021
imp 7022 89
+ 6920 17
+ 7024 1
+ 6920 5
= 7025 7026
imp 7027 89
all 7028
imp 7029 89
imp 108 7030
imp 7023 7031
all 7032
+ 4915 1
= 7034 112
imp 7035 89
all 7036
imp 7037 89
+ 4915 17
+ 7039 1
= 7040 135
imp 7041 89
all 7042
imp 7043 89
imp 108 7044
imp 7038 7045
all 7046
all 7047
spec 144 1075 1791
spec 7048 1075 7049
spec 7033 227 7050
spec 7018 344 7051
spec 92 1075 1791
mp 7006 7052 7053
mp 531 7054 1791
mp 6969 7001 7055
mp 6948 6963 7056
+ 3386 1
= 7058 6724
imp 7059 89
all 7060
imp 7061 89
= 6940 3386
imp 7063 89
all 7064
imp 7065 89
= 6954 6903
imp 7067 89
all 7068
imp 7069 89
+ 6903 1
= 7071 5
imp 7072 89
all 7073
imp 7074 89
imp 7075 6958
imp 7070 7076
+ 6920 451
+ 7078 1
= 7079 17
imp 7080 89
all 7081
imp 7082 89
= 7079 5
imp 7084 89
all 7085
imp 7086 89
imp 108 7087
imp 7083 7088
all 7089
spec 125 6961 1791
spec 7090 1078 7091
spec 7077 1079 7092
* 231 168
+ 7094 1
= 7095 3386
imp 7096 89
all 7097
imp 7098 89
= 6940 7094
imp 7100 89
all 7101
imp 7102 89
* 384 227
= 6954 7104
imp 7105 89
all 7106
imp 7107 89
+ 7104 1
= 7109 5
imp 7110 89
all 7111
imp 7112 89
imp 7113 6958
imp 7108 7114
* 344 6
spec 7090 7116 7091
spec 7115 1078 7117
= 6961 7116
= 6939 1
imp 7120 6958
spec 110 6961 1791
spec 7121 7116 7122
= 1 7094
mulS 344 5
law 7125
refl 7116
law 7127
subst 7124 7116 6961 7126 7128
mp 7119 7123 7129
mp 7103 7118 7130
= 232 231
imp 7132 89
all 7133
imp 7134 89
= 1922 384
imp 7136 89
all 7137
imp 7138 89
= 7109 385
imp 7140 89
all 7141
imp 7142 89
imp 3302 7143
imp 7139 7144
= 1382 451
imp 7146 89
all 7147
imp 7148 89
* 451 17
+ 7150 1
= 7151 1519
imp 7152 89
all 7153
imp 7154 89
imp 108 7155
imp 7149 7156
all 7157
= 2320 112
imp 7159 89
all 7160
imp 7161 89
* 532 17
+ 7163 1
= 7164 148
imp 7165 89
all 7166
imp 7167 89
imp 108 7168
imp 7162 7169
all 7170
all 7171
spec 157 344 1791
spec 7172 344 7173
spec 7158 6 7174
spec 7145 1 7175
spec 92 344 1791
mp 7135 7176 7177
mp 186 7178 1791
mp 7099 7131 7179
mp 7066 7093 7180
= 1079 1079
spec 7060 17 1791
mp 7182 7183 6822
intro 7184
mp 7062 7181 7185
mp 6944 7057 7186
mp 6898 6938 7187
= 1079 1076
= 6724 1
imp 7190 6913
spec 110 1079 1791
spec 7191 1076 7192
= 1 6705
refl 1076
law 7195
subst 7194 1076 230 1791 7196
subst 7190 230 1076 7197 1791
mp 7189 7193 7198
mp 6894 7188 7199
mp 6888 6889 7200
intro 7201
imp 204 89
spec 221 1 1791
spec 220 5 7204
mp 7203 7205 1791
mp 186 7202 7206
intro 7207
dne 7208
intro 7209
intro 7210
intro 7211
gen 7212
gen 7213
gen 7214
gen 7215
gen 7216
gen 7217
mp 1089 6882 7218
intro 7219
+ 5 275
= 7221 127
spec 6084 275 1791
* 5 947
+ 17 7224
= 7225 1
= 25 42
spec 15 5 1791
spec 7227 275 7228
subst 7226 276 127 6662 7229
mp 7222 7223 7230
intro 7231
mp 6086 1791 7232
intro 7233
gen 7234
mp 279 6654 7235
intro 7236
dne 7237
intro 7238
gen 7239
gen 7240
gen 7241
gen 7242
mp 1074 7220 7243
intro 7244
* 6 230
s 7246
* 7247 1
* 5922 17
s 7249
= 7248 7250
imp 7251 89
all 7252
imp 7253 89
imp 3009 7254
all 7255
imp 7256 89
all 7257
imp 204 891
imp 769 7259
all 7260
* 6 383
s 7262
* 7263 1
* 4516 17
s 7265
= 7264 7266
imp 7267 89
all 7268
imp 7269 89
imp 942 7270
all 7271
imp 7272 89
all 7273
imp 7274 89
imp 7261 7275
imp 883 7276
spec 961 17 1791
spec 7277 5 7278
mp 1012 7279 1791
mp 1019 7280 1791
+ 5927 112
= 5 7282
imp 7283 89
all 7284
imp 7285 89
imp 7286 89
imp 6517 7287
imp 7288 89
imp 1204 5567
imp 1189 7290
all 7291
all 7292
imp 7293 89
imp 7289 7294
imp 7295 89
imp 7296 89
all 7297
imp 7298 89
s 6656
* 946 230
+ 7301 17
* 7300 7302
+ 230 7303
= 7304 981
imp 7305 89
all 7306
imp 7307 89
imp 7308 89
imp 979 7309
imp 7310 89
* 5957 112
s 7312
* 5956 243
+ 7314 127
* 7313 7315
+ 243 7316
= 7317 1038
imp 7318 89
all 7319
imp 7320 89
imp 7321 89
imp 1036 7322
imp 7323 89
imp 1045 7324
imp 1030 7325
all 7326
all 7327
imp 7328 89
imp 7311 7329
imp 7330 89
s 841
* 269 127
+ 7333 5
* 7332 7334
+ 127 7335
spec 7297 7336 1791
= 25 946
imp 7338 89
all 7339
imp 7340 89
imp 121 4742
spec 175 5 1791
spec 7342 269 7343
= 128 946
imp 7345 89
all 7346
imp 7347 89
= 25 127
imp 7349 89
all 7350
imp 7351 89
= 113 230
imp 7353 89
all 7354
imp 7355 89
imp 5361 121
imp 7356 7357
= 128 17
imp 7359 89
all 7360
imp 7361 89
imp 108 1142
imp 7362 7363
all 7364
spec 125 5 1791
spec 7365 112 7366
spec 7358 269 7367
mp 7352 7368 1791
+ 4399 1
= 7370 946
imp 7371 89
all 7372
imp 7373 89
= 128 4399
imp 7375 89
all 7376
imp 7377 89
* 51 230
= 1929 7379
imp 7380 89
all 7381
imp 7382 89
+ 7379 1
= 7384 5
imp 7385 89
all 7386
imp 7387 89
imp 7388 5361
imp 7383 7389
= 1389 17
imp 7391 89
all 7392
imp 7393 89
imp 108 5368
imp 7394 7395
all 7396
spec 125 112 1791
spec 7397 4376 7398
spec 7390 269 7399
= 112 4376
imp 6310 5361
spec 110 112 1791
spec 7402 4376 7403
= 1 4399
spec 56 112 1791
refl 4376
law 7407
subst 7405 4376 112 7406 7408
mp 7401 7404 7409
mp 7378 7400 7410
= 756 227
imp 7412 89
all 7413
imp 7414 89
= 756 344
imp 7416 89
all 7417
imp 7418 89
= 7384 1075
imp 7420 89
all 7421
imp 7422 89
imp 5361 7423
imp 7419 7424
= 756 231
imp 7426 89
all 7427
imp 7428 89
+ 4414 1
= 7430 3386
imp 7431 89
all 7432
imp 7433 89
imp 108 7434
imp 7429 7435
all 7436
= 7430 148
imp 7438 89
all 7439
imp 7440 89
imp 108 7441
imp 1012 7442
all 7443
all 7444
spec 157 51 1791
spec 7445 168 7446
spec 7437 112 7447
spec 7425 112 7448
spec 760 17 1791
mp 7415 7449 7450
spec 92 112 1791
mp 2831 7451 7452
mp 7374 7411 7453
mp 7348 7369 7454
mp 7341 7344 7455
mp 979 1791 7456
* 1 7334
+ 7458 127
* 7459 270
+ 7460 5
= 7336 7461
spec 7306 7459 1791
s 989
* 7464 7302
+ 230 7465
* 1 7302
+ 7467 230
* 7468 947
+ 7469 17
= 7466 7470
s 6518
* 5921 383
+ 7473 5
* 7472 7474
+ 383 7475
* 1 7474
+ 7477 383
* 7478 5922
+ 7479 5
= 7476 7480
all 7481
s 6541
* 5956 17
+ 7484 5
* 7483 7485
+ 17 7486
* 1 7485
+ 7488 17
* 7489 5957
+ 7490 5
= 7487 7491
all 7492
all 7493
spec 974 269 1791
spec 7494 127 7495
spec 7482 5 7496
spec 7471 1 7497
mp 7462 7463 7498
intro 7499
mp 7308 7457 7500
intro 7501
mp 7311 1791 7502
= 6596 7316
imp 7504 89
all 7505
imp 7506 89
* 5078 1
= 7508 5
imp 7509 89
all 7510
imp 7511 89
+ 245 5
= 7513 5115
imp 7514 89
all 7515
imp 7516 89
imp 7517 89
imp 5114 7518
imp 7519 89
imp 7512 7520
imp 5122 7521
+ 7473 112
* 7250 7523
= 169 5124
imp 7525 89
all 7526
imp 7527 89
+ 5129 17
= 652 7529
imp 7530 89
all 7531
imp 7532 89
imp 7533 89
imp 7528 7534
imp 7535 89
* 5124 1
= 7537 5
imp 7538 89
all 7539
imp 7540 89
+ 652 5
= 7542 7529
imp 7543 89
all 7544
imp 7545 89
imp 7546 89
imp 7528 7547
imp 7548 89
imp 7541 7549
imp 7536 7550
all 7551
= 169 5698
imp 7553 89
all 7554
imp 7555 89
+ 5703 17
= 346 7557
imp 7558 89
all 7559
imp 7560 89
imp 7561 89
imp 7556 7562
imp 7563 89
* 5698 1
= 7565 5
imp 7566 89
all 7567
imp 7568 89
+ 346 5
= 7570 7557
imp 7571 89
all 7572
imp 7573 89
imp 7574 89
imp 7556 7575
imp 7576 89
imp 7569 7577
imp 7564 7578
all 7579
all 7580
= 307 981
imp 7582 89
all 7583
imp 7584 89
imp 7585 89
imp 979 7586
imp 7587 89
+ 307 5
= 7589 981
imp 7590 89
all 7591
imp 7592 89
imp 7593 89
imp 979 7594
imp 7595 89
imp 993 7596
imp 7588 7597
all 7598
all 7599
all 7600
spec 1007 383 1791
spec 7601 230 7602
spec 7581 5 7603
spec 7552 1 7604
spec 7522 7524 7605
mp 1045 7606 1791
= 6596 7313
imp 7608 89
all 7609
imp 7610 89
* 384 243
s 7612
* 7613 127
s 7614
= 7508 7615
imp 7616 89
all 7617
imp 7618 89
* 7615 5
= 7508 7620
imp 7621 89
all 7622
imp 7623 89
imp 7619 7624
= 7537 17
imp 7626 89
all 7627
imp 7628 89
= 7537 69
imp 7630 89
all 7631
imp 7632 89
imp 7629 7633
all 7634
spec 789 7247 1791
spec 7635 7250 7636
spec 7625 7523 7637
= 7 383
imp 7639 89
all 7640
imp 7641 89
* 6 243
s 7643
* 7644 1
= 7645 7615
imp 7646 89
all 7647
imp 7648 89
imp 7642 7649
spec 7650 5 1791
mp 1030 7651 1791
mp 7611 7638 7652
mp 7507 7607 7653
intro 7654
intro 7655
gen 7656
gen 7657
mp 7328 7503 7658
intro 7659
mp 7331 7337 7660
intro 7661
mp 7299 1791 7662
intro 7663
gen 7664
mp 7258 7281 7665
intro 7666
dne 7667
intro 7668
intro 7669
intro 7670
gen 7671
gen 7672
gen 7673
gen 7674
mp 1069 7245 7675
intro 7676
mp 979 1791 1791
intro 7678
intro 7679
mp 987 1791 7680
intro 7681
dne 7682
mp 979 1791 7683
mp 985 1791 1791
intro 7685
intro 7686
mp 987 1791 7687
intro 7688
dne 7689
+ 383 17
= 7691 7282
imp 7692 89
all 7693
imp 7694 89
= 6518 17
imp 7696 89
all 7697
+ 5962 127
= 244 7699
imp 7700 89
all 7701
imp 7702 89
* 8 5922
+ 7704 112
= 7691 7705
spec 7701 8 1791
* 18 5957
+ 7708 127
= 5620 7709
* 5 5922
+ 7711 112
= 1 243
refl 383
law 7714
subst 7713 383 7712 1791 7715
* 17 5957
+ 7717 127
+ 7718 1
= 7719 7709
* 5957 5
= 1 7721
refl 6518
law 7723
subst 7722 6518 17 1791 7724
subst 1823 17 6518 7725 1825
+ 7718 7721
= 7727 1
* 127 230
* 1 7729
* 1 230
* 5 7729
* 5 230
+ 7733 112
+ 7732 7734
+ 5 7735
+ 7731 7736
+ 7730 7737
+ 1 7738
= 1 7709
= 7709 1
+ 7732 7733
+ 5 7742
+ 7731 7743
+ 7730 7744
+ 1 7745
+ 7746 112
* 230 383
* 5 7748
* 5 383
* 17 7748
* 17 383
+ 7751 7752
+ 17 7753
+ 7750 7754
+ 7749 7755
+ 5 7756
+ 7757 127
= 7758 1
+ 7745 112
+ 1 7760
+ 7756 127
+ 5 7762
= 7763 8
= 7762 1
+ 7744 112
+ 7730 7766
+ 7755 127
+ 7749 7768
+ 7749 1
= 7769 7770
= 7768 1
+ 7743 112
+ 7731 7773
+ 7754 127
+ 7750 7775
+ 7750 1
= 7776 7777
= 7775 1
+ 7742 112
+ 5 7780
+ 7753 127
+ 17 7782
= 7783 25
+ 7753 1
+ 7752 1
+ 7751 7786
= 7785 7787
* 383 243
* 112 7789
+ 7790 5
+ 7791 1
+ 7790 8
= 7792 7793
all 7794
spec 23 7732 1791
spec 7795 7733 7796
spec 7788 112 7797
refl 7781
law 7799
subst 7784 7780 7735 7798 7800
+ 7754 1
+ 17 7785
= 7802 7803
+ 112 8
= 159 7805
all 7806
spec 23 5 1791
spec 7807 7742 7808
spec 7804 112 7809
subst 7779 7781 7736 7801 7810
refl 7774
law 7812
subst 7778 7773 7736 7811 7813
+ 7755 1
+ 7750 7802
= 7815 7816
* 17 243
+ 7818 5
+ 7819 1
+ 7818 8
= 7820 7821
all 7822
spec 23 7731 1791
spec 7823 7743 7824
spec 7817 112 7825
subst 7772 7774 7737 7814 7826
refl 7767
law 7828
subst 7771 7766 7737 7827 7829
+ 7756 1
+ 7749 7815
= 7831 7832
* 17 7789
+ 7834 5
+ 7835 1
+ 7834 8
= 7836 7837
all 7838
spec 23 7730 1791
spec 7839 7744 7840
spec 7833 112 7841
subst 7765 7767 7738 7830 7842
refl 7761
law 7844
subst 7764 7760 7738 7843 7845
+ 7757 1
+ 5 7831
= 7847 7848
spec 23 1 1791
spec 22 7745 7850
spec 7849 112 7851
subst 7759 7761 7739 7846 7852
= 7709 6692
= 7708 1
+ 7729 230
+ 51 7856
* 13 7857
+ 5 17
+ 7748 383
+ 51 7860
* 7859 7861
= 7862 1
+ 7730 7731
+ 1 7864
+ 7865 7743
+ 7749 7750
+ 5 7867
+ 7868 7754
= 7869 1
+ 7864 7743
+ 1 7871
+ 7867 7754
+ 5 7873
= 7874 8
+ 7867 1
+ 7749 7777
= 7876 7877
spec 7839 7731 7840
spec 7878 7743 7879
refl 7872
law 7881
subst 7875 7871 7745 7880 7882
+ 7868 1
+ 5 7876
= 7884 7885
spec 22 7864 7850
spec 7886 7743 7887
subst 7870 7872 7746 7883 7888
* 1 7857
* 5 7857
+ 7890 7891
* 5 7861
* 17 7861
+ 7893 7894
= 7895 1
+ 7865 7891
+ 7868 7894
= 7898 7884
= 7894 1
* 5 7856
+ 3698 7901
* 17 51
* 17 7860
+ 7903 7904
= 7905 1
+ 5 7901
+ 17 7904
= 7908 25
+ 7748 1
* 17 7910
+ 7751 70
= 7911 7912
* 112 8
+ 148 778
= 7914 7915
all 7916
spec 74 5 1791
spec 7917 7729 7918
spec 7913 230 7919
refl 7907
law 7921
subst 7909 7901 7742 7920 7922
+ 1 7904
= 7905 7924
spec 53 5 1791
refl 7902
law 7927
subst 7925 3698 5 7926 7928
subst 7906 7907 7743 7923 7929
* 17 756
+ 7903 70
= 7931 7932
spec 7917 51 7918
spec 7933 7856 7934
subst 7900 7902 7743 7930 7935
refl 7897
law 7937
subst 7899 7891 7743 7936 7938
+ 1 7894
= 7895 7940
= 7893 1
* 1 7856
+ 52 7943
* 5 7860
+ 3698 7945
= 7946 1
+ 1 7943
+ 5 7945
= 7949 8
* 5 7910
+ 7749 59
= 7951 7952
spec 74 1 1791
spec 73 7729 7954
spec 7953 230 7955
refl 7948
law 7957
subst 7950 7943 7864 7956 7958
+ 1 7945
= 7946 7960
refl 7944
law 7962
subst 7961 52 1 3701 7963
subst 7947 7948 7865 7959 7964
* 5 756
+ 3698 59
= 7966 7967
spec 73 51 7954
spec 7968 7856 7969
subst 7942 7944 7865 7965 7970
refl 7892
law 7972
subst 7941 7890 7865 7971 7973
subst 7896 7897 7866 7939 7974
* 7859 1
+ 59 70
= 7976 7977
spec 80 1 1791
spec 79 5 7979
spec 7978 7857 7980
subst 7863 7892 7866 7975 7981
subst 7863 7866 7746 7889 7982
* 13 5922
* 7859 5957
= 7985 7976
= 5957 1
+ 7856 51
+ 7860 51
= 7989 1
+ 51 230
+ 7729 7991
+ 7748 756
+ 51 7910
= 7993 7994
+ 7789 8
+ 7789 1
+ 5 7997
= 7996 7998
all 7999
spec 34 7729 1791
spec 8000 51 8001
spec 7995 230 8002
+ 230 51
+ 7729 8004
+ 383 51
+ 7748 8006
= 8007 7910
+ 1 383
= 1389 8009
spec 15 230 1791
spec 8010 51 8011
refl 8005
law 8013
subst 8008 8004 7991 8012 8014
+ 7860 1
+ 7748 1389
= 8016 8017
+ 7789 5
+ 8019 1
= 8020 7996
all 8021
spec 23 7729 1791
spec 8022 230 8023
spec 8018 51 8024
subst 7990 8005 7992 8015 8025
subst 7990 7992 7857 8003 8026
s 7856
= 1 7989
+ 7856 0
s 8030
+ 7860 0
s 8032
= 8033 193
add0 7856
law 8035
refl 8031
law 8037
subst 8034 8030 7856 8036 8038
addS 7856 0
law 8040
subst 7990 8031 8028 8039 8041
refl 7988
law 8043
subst 8029 7988 8028 8042 8044
= 5957 193
= 5956 1
+ 51 127
* 8048 230
* 7991 383
= 8050 1
+ 230 7729
spec 8010 7729 8011
+ 7379 7729
* 51 383
+ 8055 7748
+ 1 7748
= 8056 8057
spec 56 230 1791
refl 8054
law 8060
subst 8058 7379 230 8059 8061
* 7991 1
* 230 1
+ 55 8064
= 8063 8065
+ 51 5
* 8067 1
+ 55 59
= 8068 8069
all 8070
spec 80 51 1791
spec 8071 127 8072
spec 8066 230 8073
subst 8051 8054 8052 8062 8074
subst 8051 8052 7856 8053 8075
* 1 383
= 5956 8077
= 231 1
+ 127 51
= 1929 6696
spec 15 127 1791
spec 8081 51 8082
= 1 8004
= 8004 1
s 3524
+ 230 0
s 8087
= 8088 193
add0 127
law 8090
refl 8086
law 8092
subst 8089 3524 127 8091 8093
addS 127 0
law 8095
subst 8085 8086 344 8094 8096
refl 8080
law 8098
subst 8084 8080 344 8097 8099
subst 8079 8080 8048 8083 8100
refl 5921
law 8102
subst 8078 344 8048 8101 8103
subst 8047 8049 7856 8076 8104
refl 5922
law 8106
subst 8046 5921 7856 8105 8107
subst 7987 8028 7988 8045 8108
subst 7987 7988 7857 8027 8109
refl 7984
law 8111
subst 7986 5922 7857 8110 8112
= 7708 5962
spec 7227 1 7228
refl 7704
law 8116
subst 8114 8 13 8115 8117
subst 7855 7984 7858 8113 8118
subst 7855 7858 7746 7983 8119
refl 7705
law 8121
subst 7854 7704 7746 8120 8122
subst 7741 7747 7739 7853 8123
subst 7740 7705 7739 8124 8122
+ 7736 7865
+ 7752 127
+ 7751 8127
+ 17 8128
+ 8129 7868
= 8130 1
+ 7731 7735
+ 7730 8132
+ 1 8133
+ 5 8134
+ 7750 8128
+ 7749 8136
+ 5 8137
+ 17 8138
= 8139 1
+ 5 8133
+ 1 8141
+ 17 8137
+ 5 8143
= 8144 8
= 8143 1
+ 5 8132
+ 7730 8147
+ 17 8136
+ 7749 8149
= 8150 7770
+ 17 7777
+ 7750 25
= 8152 8153
+ 5 113
= 7805 8155
all 8156
spec 34 5 1791
spec 8157 7731 8158
spec 8154 7735 8159
refl 8148
law 8161
subst 8151 8147 7737 8160 8162
+ 17 7770
+ 7749 25
= 8164 8165
spec 8157 7730 8158
spec 8166 8132 8167
subst 8146 8148 7738 8163 8168
refl 8142
law 8170
subst 8145 8141 7738 8169 8171
spec 8157 1 8158
spec 32 8133 8173
subst 8140 8142 7739 8172 8174
+ 7735 7865
+ 5 8176
+ 8128 7868
+ 17 8178
= 8179 25
= 8178 1
+ 7731 7734
+ 7730 8182
+ 1 8183
+ 7732 8184
+ 7750 8127
+ 7749 8186
+ 5 8187
+ 7751 8188
= 8189 1
+ 7732 8183
+ 1 8191
+ 7751 8187
+ 5 8193
= 8194 8
= 8193 1
+ 7732 8182
+ 7730 8197
+ 7751 8186
+ 7749 8199
= 8200 7770
+ 7751 7777
+ 7751 1
+ 7750 8203
= 8202 8204
+ 7790 1
+ 5 8206
= 7793 8207
all 8208
spec 34 7732 1791
spec 8209 7731 8210
spec 8205 7734 8211
refl 8198
law 8213
subst 8201 8197 8132 8212 8214
+ 7751 7770
+ 7749 8203
= 8216 8217
spec 8209 7730 8210
spec 8218 8182 8219
subst 8196 8198 8133 8215 8220
refl 8192
law 8222
subst 8195 8191 8133 8221 8223
+ 7751 8
+ 5 8203
= 8225 8226
spec 8209 1 8210
spec 8227 8183 8228
subst 8190 8192 8134 8224 8229
+ 7734 7865
+ 7732 8231
+ 8127 7868
+ 7751 8233
= 8234 8203
= 8233 1
+ 7731 112
+ 7730 8237
+ 1 8238
+ 7733 8239
+ 7750 127
+ 7749 8241
+ 5 8242
+ 7752 8243
= 8244 1
+ 7733 8238
+ 1 8246
+ 7752 8242
+ 5 8248
= 8249 8
= 8248 1
+ 7733 8237
+ 7730 8252
+ 7752 8241
+ 7749 8254
= 8255 7770
+ 7752 7777
+ 7750 7786
= 8257 8258
* 112 243
+ 8260 8
+ 8260 1
+ 5 8262
= 8261 8263
all 8264
spec 34 7733 1791
spec 8265 7731 8266
spec 8259 112 8267
refl 8253
law 8269
subst 8256 8252 8182 8268 8270
+ 7752 7770
+ 7749 7786
= 8272 8273
spec 8265 7730 8266
spec 8274 8237 8275
subst 8251 8253 8183 8271 8276
refl 8247
law 8278
subst 8250 8246 8183 8277 8279
+ 7752 8
+ 5 7786
= 8281 8282
spec 8265 1 8266
spec 8283 8238 8284
subst 8245 8247 8184 8280 8285
+ 112 7865
+ 7733 8287
+ 127 7868
+ 7752 8289
= 8290 7786
= 8289 1
+ 112 7864
+ 1 8293
+ 127 7867
+ 5 8295
= 8296 8
= 8295 1
+ 112 7731
+ 7730 8299
+ 127 7750
+ 7749 8301
= 8302 7770
= 128 6692
spec 15 112 1791
spec 8304 7731 8305
refl 8300
law 8307
subst 8303 8299 8237 8306 8308
+ 127 7770
+ 7749 128
= 8310 8311
+ 230 8
+ 5 1929
= 8313 8314
all 8315
spec 34 112 1791
spec 8316 7730 8317
spec 8312 7731 8318
subst 8298 8300 8238 8309 8319
refl 8294
law 8321
subst 8297 8293 8238 8320 8322
+ 127 8
+ 5 128
= 8324 8325
spec 8316 1 8317
spec 8326 7864 8327
subst 8292 8294 8239 8323 8328
refl 8288
law 8330
subst 8291 8287 8239 8329 8331
+ 8127 1
+ 7752 128
= 8333 8334
+ 8260 5
+ 8336 1
= 8337 8261
all 8338
spec 23 7733 1791
spec 8339 112 8340
spec 8335 7865 8341
subst 8236 8288 8240 8332 8342
subst 8236 8240 8184 8286 8343
refl 8232
law 8345
subst 8235 8231 8184 8344 8346
+ 8128 1
+ 7751 8333
= 8348 8349
spec 7795 7734 7796
spec 8350 7865 8351
subst 8181 8232 8185 8347 8352
subst 8181 8185 8134 8230 8353
refl 8177
law 8355
subst 8180 8176 8134 8354 8356
+ 8129 1
+ 17 8348
= 8358 8359
spec 7807 7735 7808
spec 8360 7865 8361
subst 8131 8177 8135 8357 8362
subst 8131 8135 7739 8175 8363
+ 7736 6518
+ 8129 7721
= 8366 8358
= 7721 1
* 7857 1
* 7861 5
= 8370 1
* 7856 1
+ 55 8372
* 7860 5
+ 249 8374
= 8375 1
+ 1 8372
+ 5 8374
= 8378 8
= 8374 1
* 7729 1
+ 8381 8064
* 7748 5
* 383 5
+ 8383 8384
= 8385 1
+ 7730 8064
+ 7749 8384
= 8388 7770
* 383 1
= 8390 8077
spec 66 230 1791
spec 8391 1 8392
refl 8387
law 8394
subst 8389 8064 7731 8393 8395
+ 1 8384
= 8385 8397
= 8383 1
* 127 7731
* 230 7750
= 8401 1
* 1 127
* 8403 230
* 7733 1
* 5 8064
= 8405 8406
spec 86 1 1791
spec 85 127 8408
spec 8407 230 8409
* 127 1
* 8411 230
* 230 5
* 8413 383
= 8414 8077
= 8064 7731
spec 66 127 1791
spec 8416 1 8417
refl 8412
law 8419
subst 8415 8411 8403 8418 8420
= 1 8414
* 8413 1
* 230 59
= 8423 8424
* 8384 1
* 383 59
= 8426 8427
all 8428
spec 86 127 1791
spec 8429 1 8430
spec 8425 230 8431
subst 8422 8412 8400 8432 8420
subst 8402 8412 8404 8421 8433
subst 8402 8404 7730 8410 8434
* 127 8064
* 230 8384
= 8437 8064
refl 8436
law 8439
subst 8438 8064 7731 8393 8440
* 7748 1
* 230 8390
= 8442 8443
spec 8429 230 8430
spec 8444 1 8445
subst 8399 8436 8400 8441 8446
subst 8399 8400 7730 8435 8447
refl 8382
law 8449
subst 8398 8381 7730 8448 8450
subst 8386 8387 7864 8396 8451
* 7860 1
+ 8442 8390
= 8453 8454
* 8019 1
* 7789 1
+ 8457 59
= 8456 8458
all 8459
spec 80 7729 1791
spec 8460 230 8461
spec 8455 1 8462
subst 8380 8382 7864 8452 8463
refl 8377
law 8465
subst 8379 8372 7864 8464 8466
+ 1 8374
= 8375 8468
spec 56 1 1791
refl 8373
law 8471
subst 8469 55 1 8470 8472
subst 8376 8377 7865 8467 8473
* 7861 1
+ 55 8453
= 8475 8476
spec 8071 7856 8072
spec 8477 1 8478
subst 8371 8373 7865 8474 8479
= 7721 64
subst 8481 5922 7857 8110 7724
subst 8368 8369 7865 8480 8482
refl 8365
law 8484
subst 8367 6518 7865 8483 8485
+ 1 7721
= 7727 8487
= 7718 1
= 7718 6692
= 7717 1
= 7717 70
refl 7711
law 8493
subst 8492 5922 7857 8110 8494
subst 8491 7891 7743 7936 8495
refl 7712
law 8497
subst 8490 7711 7743 8496 8498
subst 8489 7773 7736 7811 8499
+ 7712 6518
refl 8501
law 8502
subst 8488 7712 7736 8500 8503
subst 7728 8365 8126 8486 8504
subst 7728 8126 7739 8364 8505
subst 7728 7739 7705 8125 8506
subst 7720 6518 17 7726 8507
subst 7710 7712 383 7716 8508
mp 7706 7707 8509
intro 8510
mp 7703 1791 8511
intro 8512
gen 8513
mp 7698 1791 8514
intro 8515
dne 8516
mp 7695 1791 8517
intro 8518
gen 8519
mp 984 7690 8520
intro 8521
dne 8522
mp 998 7684 8523
intro 8524
intro 8525
intro 8526
gen 8527
gen 8528
gen 8529
gen 8530
gen 8531
mp 1008 7677 8532
intro 8533
* 127 112
+ 8535 17
* 1172 8536
+ 112 8537
= 8538 1
* 5 112
* 1 8540
* 17 112
* 1 8542
* 112 112
* 17 8544
* 1 8545
+ 17 8542
+ 5 8547
+ 8546 8548
+ 8543 8549
+ 8541 8550
+ 64 8551
* 5 8536
+ 8553 112
* 8554 344
+ 8555 17
= 1 8556
= 8556 1
+ 8546 8547
+ 8543 8559
+ 8541 8560
+ 64 8561
+ 8562 5
* 5 17
* 17 127
* 5 8565
* 112 127
* 5 8567
* 127 127
* 112 8569
* 5 8570
+ 112 8567
+ 8571 8572
+ 8568 8573
+ 8566 8574
+ 8564 8575
+ 8576 17
= 8577 1
+ 8561 5
+ 64 8579
+ 8575 17
+ 8564 8581
+ 8564 1
= 8582 8583
= 8581 1
+ 8560 5
+ 8541 8586
+ 8574 17
+ 8566 8588
+ 8566 1
= 8589 8590
= 8588 1
+ 8559 5
+ 8543 8593
+ 8573 17
+ 8568 8595
+ 8568 1
= 8596 8597
= 8595 1
+ 8547 5
+ 8546 8600
+ 8572 17
+ 8571 8602
+ 8571 1
= 8603 8604
= 8602 1
+ 5 8542
+ 17 8607
+ 112 25
+ 17 113
= 8609 8610
all 8326
spec 34 17 1791
spec 8612 5 8613
spec 8611 8542 8614
+ 8542 5
+ 17 8616
+ 8567 17
+ 112 8618
= 8619 113
+ 8567 1
+ 1 8567
= 8621 8622
spec 15 8542 1791
spec 8623 5 8624
refl 8617
law 8626
subst 8620 8616 8607 8625 8627
+ 8572 1
+ 112 8621
= 8629 8630
+ 5437 1
= 8632 8324
all 8633
spec 23 17 1791
spec 8634 8542 8635
spec 8631 5 8636
subst 8606 8617 8608 8628 8637
subst 8606 8608 8548 8615 8638
refl 8601
law 8640
subst 8605 8600 8548 8639 8641
+ 8573 1
+ 8571 8629
= 8643 8644
* 230 230
* 127 8646
* 17 8647
+ 8648 5
+ 8649 1
+ 8648 8
= 8650 8651
all 8652
spec 23 8546 1791
spec 8653 8547 8654
spec 8645 5 8655
subst 8599 8601 8549 8642 8656
refl 8594
law 8658
subst 8598 8593 8549 8657 8659
+ 8574 1
+ 8568 8643
= 8661 8662
* 17 7729
+ 8664 5
+ 8665 1
+ 8664 8
= 8666 8667
all 8668
spec 23 8543 1791
spec 8669 8559 8670
spec 8663 5 8671
subst 8592 8594 8550 8660 8672
refl 8587
law 8674
subst 8591 8586 8550 8673 8675
+ 8575 1
+ 8566 8661
= 8677 8678
* 112 230
* 17 8680
+ 8681 5
+ 8682 1
+ 8681 8
= 8683 8684
all 8685
spec 23 8541 1791
spec 8686 8560 8687
spec 8679 5 8688
subst 8585 8587 8551 8676 8689
refl 8580
law 8691
subst 8584 8579 8551 8690 8692
+ 8576 1
+ 8564 8677
= 8694 8695
+ 8616 1
+ 8542 8
= 8697 8698
all 8699
spec 23 64 1791
spec 8700 8561 8701
spec 8696 5 8702
subst 8578 8580 8552 8693 8703
= 8556 42
= 8555 1
+ 8543 17
+ 64 8707
+ 51 112
* 8708 8709
+ 8568 112
+ 8564 8711
* 8712 8048
= 8713 1
+ 64 8541
+ 8715 8560
+ 8564 8566
+ 8717 1
+ 8564 8590
= 8718 8719
spec 8700 8541 8701
spec 8720 8560 8721
* 64 8709
* 8707 8709
+ 8723 8724
* 8564 8048
* 8711 8048
+ 8726 8727
= 8728 1
+ 8715 8724
+ 8717 8727
= 8731 8718
= 8727 1
+ 8543 8546
+ 8734 8547
+ 8568 8571
+ 8736 1
+ 8568 8604
= 8737 8738
spec 8669 8546 8670
spec 8739 8547 8740
* 8543 8709
* 17 8709
+ 8742 8743
* 8568 8048
* 112 8048
+ 8745 8746
= 8747 1
+ 8734 8743
+ 8736 8746
= 8750 8737
= 8746 1
+ 7903 8542
* 112 51
+ 8754 8567
= 8755 8622
spec 53 17 1791
refl 8753
law 8758
subst 8756 7903 17 8757 8759
* 112 756
+ 8754 778
= 8761 8762
* 127 8
* 127 5
+ 8765 8411
= 8764 8766
all 8767
spec 74 17 1791
spec 8768 51 8769
spec 8763 112 8770
subst 8752 8753 8547 8760 8771
refl 8749
law 8773
subst 8751 8743 8547 8772 8774
+ 1 8746
= 8747 8776
= 8745 1
* 8543 51
* 8543 112
+ 8779 8780
* 8568 51
* 8568 127
+ 8782 8783
= 8784 1
+ 8543 8780
+ 8568 8783
= 8787 8597
= 8783 1
* 8542 112
* 1 8790
* 8567 127
* 5 8792
= 8793 59
* 8567 1
* 112 8411
= 8795 8796
* 8765 1
* 127 59
= 8798 8799
all 8800
spec 86 17 1791
spec 8801 112 8802
spec 8797 112 8803
refl 8791
law 8805
subst 8794 8790 8545 8804 8806
* 8568 1
* 5 8795
= 8808 8809
spec 85 8542 8408
spec 8810 112 8811
subst 8789 8791 8546 8807 8812
refl 8786
law 8814
subst 8788 8780 8546 8813 8815
+ 1 8783
= 8784 8817
spec 53 8543 1791
refl 8781
law 8820
subst 8818 8779 8543 8819 8821
subst 8785 8786 8734 8816 8822
* 8568 756
+ 8782 8808
= 8824 8825
* 8664 8
* 8664 5
* 8664 1
+ 8828 8829
= 8827 8830
all 8831
spec 74 8543 1791
spec 8832 51 8833
spec 8826 112 8834
subst 8778 8781 8734 8823 8835
refl 8744
law 8837
subst 8777 8742 8734 8836 8838
subst 8748 8749 8735 8775 8839
* 8711 1
+ 8808 778
= 8841 8842
* 8665 1
+ 8829 59
= 8844 8845
all 8846
spec 80 8543 1791
spec 8847 17 8848
spec 8843 8709 8849
subst 8733 8744 8735 8840 8850
subst 8733 8735 8560 8741 8851
refl 8730
law 8853
subst 8732 8724 8560 8852 8854
+ 1 8727
= 8728 8856
= 8726 1
* 64 51
* 64 112
+ 8859 8860
* 8564 51
* 8564 127
+ 8862 8863
= 8864 1
+ 64 8860
+ 8564 8863
= 8867 8583
* 8564 1
* 5 70
= 8869 8870
spec 85 5 8408
spec 8871 112 8872
refl 8866
law 8874
subst 8868 8860 8541 8873 8875
+ 1 8863
= 8864 8877
spec 53 64 1791
refl 8861
law 8880
subst 8878 8859 64 8879 8881
subst 8865 8866 8715 8876 8882
* 8564 756
+ 8862 8869
= 8884 8885
* 8542 8
* 8542 5
* 8542 1
+ 8888 8889
= 8887 8890
all 8891
spec 74 64 1791
spec 8892 51 8893
spec 8886 112 8894
subst 8858 8861 8715 8883 8895
refl 8725
law 8897
subst 8857 8723 8715 8896 8898
subst 8729 8730 8716 8855 8899
* 8712 1
+ 8869 8841
= 8901 8902
* 8616 1
+ 8889 59
= 8904 8905
all 8906
spec 80 64 1791
spec 8907 8707 8908
spec 8903 8709 8909
subst 8714 8725 8716 8900 8910
subst 8714 8716 8562 8722 8911
* 8708 227
* 8712 344
= 8914 8901
= 344 1
+ 112 51
spec 8304 51 8305
= 1 8080
= 8080 1
s 3443
= 8086 193
add0 112
law 8923
refl 8921
law 8925
subst 8922 3443 112 8924 8926
addS 112 0
law 8928
subst 8920 8921 227 8927 8929
refl 8917
law 8931
subst 8919 8917 227 8930 8932
subst 8916 8917 8709 8918 8933
refl 8913
law 8935
subst 8915 227 8709 8934 8936
* 1 344
= 8555 8938
= 8554 1
+ 64 8543
+ 8941 17
+ 8564 8568
+ 8943 1
+ 8564 8597
= 8944 8945
spec 8700 8543 8701
spec 8946 17 8947
= 8554 5620
= 8553 1
* 1 8607
* 5 25
+ 8564 59
= 8952 8953
spec 73 5 7954
spec 8954 8542 8955
= 8553 59
= 8536 1
= 8536 42
= 8411 8403
spec 66 112 1791
spec 8960 17 8961
refl 964
law 8963
subst 8959 872 8542 8962 8964
subst 8958 8616 8607 8625 8965
refl 967
law 8967
subst 8957 964 8607 8966 8968
subst 8950 8951 8941 8956 8969
refl 968
law 8971
subst 8949 967 8941 8970 8972
subst 8940 8942 8708 8948 8973
refl 969
law 8975
subst 8939 968 8708 8974 8976
subst 8706 8913 8710 8937 8977
subst 8706 8710 8562 8912 8978
refl 970
law 8980
subst 8705 969 8562 8979 8981
subst 8558 8563 8552 8704 8982
subst 8557 970 8552 8983 8981
+ 8546 8607
+ 8543 8985
+ 8541 8986
+ 64 8987
+ 17 8988
+ 17 8567
+ 8571 8990
+ 8568 8991
+ 8566 8992
+ 8564 8993
+ 112 8994
= 8995 1
+ 17 8987
+ 64 8997
+ 112 8993
+ 8564 8999
= 9000 8583
= 8999 1
+ 17 8986
+ 8541 9003
+ 112 8992
+ 8566 9005
= 9006 8590
= 9005 1
+ 17 8985
+ 8543 9009
+ 112 8991
+ 8568 9011
= 9012 8597
= 9011 1
+ 8546 8608
+ 112 8990
+ 8571 9016
= 9017 8604
refl 9015
law 9019
subst 9018 8608 8548 8615 9020
+ 112 8604
+ 8571 113
= 9022 9023
spec 8612 8546 8613
spec 9024 8607 9025
subst 9014 9015 8549 9021 9026
refl 9010
law 9028
subst 9013 9009 8549 9027 9029
+ 112 8597
+ 8568 113
= 9031 9032
spec 8612 8543 8613
spec 9033 8985 9034
subst 9008 9010 8550 9030 9035
refl 9004
law 9037
subst 9007 9003 8550 9036 9038
+ 112 8590
+ 8566 113
= 9040 9041
spec 8612 8541 8613
spec 9042 8986 9043
subst 9002 9004 8551 9039 9044
refl 8998
law 9046
subst 9001 8997 8551 9045 9047
+ 112 8583
+ 8564 113
= 9049 9050
spec 8612 64 8613
spec 9051 8987 9052
subst 8996 8998 8552 9048 9053
= 8538 113
= 8537 1
* 1 112
+ 1 9057
+ 51 9058
* 9059 8607
* 5 127
+ 5 9061
+ 51 9062
* 9063 8990
= 9064 1
+ 8541 8734
+ 64 9066
+ 8607 9067
+ 8566 8736
+ 8564 9069
+ 8990 9070
= 9071 1
+ 8546 8542
+ 8543 9073
+ 8541 9074
+ 64 9075
+ 5 9076
+ 8571 8567
+ 8568 9078
+ 8566 9079
+ 8564 9080
+ 17 9081
= 9082 1
+ 5 9075
+ 64 9084
+ 17 9080
+ 8564 9086
= 9087 8583
= 9086 1
+ 5 9074
+ 8541 9090
+ 17 9079
+ 8566 9092
= 9093 8590
= 9092 1
+ 5 9073
+ 8543 9096
+ 17 9078
+ 8568 9098
= 9099 8597
+ 17 8604
+ 8571 25
= 9101 9102
spec 8157 8546 8158
spec 9103 8542 9104
refl 9097
law 9106
subst 9100 9096 8985 9105 9107
+ 17 8597
+ 8568 25
= 9109 9110
spec 8157 8543 8158
spec 9111 9073 9112
subst 9095 9097 8986 9108 9113
refl 9091
law 9115
subst 9094 9090 8986 9114 9116
+ 17 8590
+ 8566 25
= 9118 9119
spec 8157 8541 8158
spec 9120 9074 9121
subst 9089 9091 8987 9117 9122
refl 9085
law 9124
subst 9088 9084 8987 9123 9125
+ 17 8583
+ 8564 25
= 9127 9128
spec 8157 64 8158
spec 9129 9075 9130
subst 9083 9085 8988 9126 9131
+ 8542 9067
+ 5 9133
+ 8567 9070
+ 17 9135
= 9136 25
= 9135 1
+ 8542 9066
+ 64 9139
+ 8567 9069
+ 8564 9141
= 9142 8583
= 9141 1
+ 8542 8734
+ 8541 9145
+ 8567 8736
+ 8566 9147
= 9148 8590
= 9147 1
+ 8542 8546
+ 8543 9151
+ 8567 8571
+ 8568 9153
= 9154 8597
spec 8623 8546 8624
refl 9152
law 9157
subst 9155 9151 9073 9156 9158
+ 8567 8597
+ 8568 8621
= 9160 9161
+ 7729 8
+ 7729 1
+ 5 9164
= 9163 9165
all 9166
spec 34 8542 1791
spec 9167 8543 9168
spec 9162 8546 9169
subst 9150 9152 9074 9159 9170
refl 9146
law 9172
subst 9149 9145 9074 9171 9173
+ 8567 8590
+ 8566 8621
= 9175 9176
spec 9167 8541 9168
spec 9177 8734 9178
subst 9144 9146 9075 9174 9179
refl 9140
law 9181
subst 9143 9139 9075 9180 9182
+ 8567 8583
+ 8564 8621
= 9184 9185
spec 9167 64 9168
spec 9186 9066 9187
subst 9138 9140 9076 9183 9188
refl 9134
law 9190
subst 9137 9133 9076 9189 9191
+ 8990 1
+ 17 8621
= 9193 9194
spec 7807 8542 7808
spec 9195 9067 9196
subst 9072 9134 9077 9192 9197
subst 9072 9077 8988 9132 9198
* 51 8607
* 9058 8607
+ 9200 9201
* 51 8990
* 9062 8990
+ 9203 9204
= 9205 1
+ 8607 9201
+ 8990 9204
= 9208 9193
= 9204 1
+ 8541 8546
+ 8941 9211
+ 8566 8571
+ 8943 9213
= 9214 1
+ 8543 9211
+ 64 9216
+ 8568 9213
+ 8564 9218
= 9219 8583
+ 8568 8590
+ 8566 8597
= 9221 9222
+ 8664 1
+ 5 9224
= 8667 9225
all 9226
spec 34 8543 1791
spec 9227 8541 9228
spec 9223 8546 9229
refl 9217
law 9231
subst 9220 9216 9066 9230 9232
spec 8946 9211 8947
subst 9215 9217 9067 9233 9234
* 9057 8607
+ 8951 9236
* 5 8990
* 9061 8990
+ 9238 9239
= 9240 1
+ 8941 9236
+ 8943 9239
= 9243 8944
= 9239 1
* 9057 5
* 9057 8542
+ 9246 9247
* 9061 17
* 9061 8567
+ 9249 9250
= 9251 1
+ 8541 9247
+ 8566 9250
= 9254 8590
= 9250 1
* 112 8542
* 1 9257
* 127 8567
* 5 9259
= 9260 59
= 9259 1
* 872 112
* 8535 127
= 9264 8403
refl 9263
law 9266
subst 9265 872 8542 8962 9267
= 1 9264
* 8535 1
* 127 778
= 9270 9271
all 8425
spec 86 112 1791
spec 9273 17 9274
spec 9272 112 9275
subst 9269 9263 9257 9276 9267
subst 9262 9263 8790 9268 9277
subst 9262 8790 8545 8804 9278
refl 9258
law 9280
subst 9261 9257 8545 9279 9281
* 9061 1
* 5 8411
= 9283 9284
spec 85 112 8408
spec 9285 8542 9286
subst 9256 9258 8546 9282 9287
refl 9253
law 9289
subst 9255 9247 8546 9288 9290
+ 1 9250
= 9251 9292
= 9249 1
* 1 148
* 5 146
= 9296 59
spec 8960 5 8961
refl 9295
law 9299
subst 9297 148 8540 9298 9300
spec 9285 5 9286
subst 9294 9295 8541 9301 9302
refl 9248
law 9304
subst 9293 9246 8541 9303 9305
subst 9252 9253 9211 9291 9306
* 9061 25
+ 9249 9283
= 9308 9309
* 17 230
* 9311 8
* 9311 5
* 9311 1
+ 9313 9314
= 9312 9315
all 9316
spec 74 9057 1791
spec 9317 5 9318
spec 9310 8542 9319
subst 9245 9248 9211 9307 9320
refl 9242
law 9322
subst 9244 9236 9211 9321 9323
+ 1 9239
= 9240 9325
refl 9237
law 9327
subst 9326 8951 8941 8956 9328
subst 9241 9242 9212 9324 9329
* 9062 1
+ 59 9283
= 9331 9332
spec 79 9057 7979
spec 9333 8607 9334
subst 9210 9237 9212 9330 9335
subst 9210 9212 9067 9235 9336
refl 9207
law 9338
subst 9209 9201 9067 9337 9339
+ 1 9204
= 9205 9341
= 9203 1
* 51 8542
+ 249 9344
* 51 8567
+ 4414 9346
= 9347 1
+ 5 9344
+ 17 9346
= 9350 25
spec 56 8542 1791
refl 9349
law 9353
subst 9351 9344 8542 9352 9354
+ 1 9346
= 9347 9356
spec 56 5 1791
refl 9345
law 9359
subst 9357 249 5 9358 9360
subst 9348 9349 8607 9355 9361
* 51 25
+ 4414 55
= 9363 9364
* 51 8
+ 249 55
= 9366 9367
all 9368
spec 74 51 1791
spec 9369 5 9370
spec 9365 8542 9371
subst 9343 9345 8607 9362 9372
refl 9202
law 9374
subst 9342 9200 8607 9373 9375
subst 9206 9207 9068 9340 9376
* 9063 1
+ 55 9331
= 9378 9379
spec 8071 9058 8072
spec 9380 8607 9381
subst 9065 9202 9068 9377 9382
subst 9065 9068 8988 9199 9383
* 9059 964
* 9063 8536
= 9386 9378
refl 9385
law 9388
subst 9387 964 8607 8966 9389
* 1 8536
= 8537 9391
= 1172 1
+ 9058 51
+ 9062 51
= 9395 1
+ 51 9057
+ 1 9397
+ 5 756
+ 51 8
= 9399 9400
spec 34 1 1791
spec 33 51 9402
spec 9401 9057 9403
+ 9057 51
+ 1 9405
+ 9061 51
+ 5 9407
= 9408 8
+ 9061 1
+ 1 9061
= 9410 9411
spec 15 9057 1791
spec 9412 51 9413
refl 9406
law 9415
subst 9409 9405 9397 9414 9416
+ 9062 1
+ 5 9410
= 9418 9419
spec 22 9057 7850
spec 9420 51 9421
subst 9396 9406 9398 9417 9422
subst 9396 9398 9059 9404 9423
s 9058
= 1 9395
+ 9058 0
s 9427
+ 9062 0
s 9429
= 9430 193
add0 9058
law 9432
refl 9428
law 9434
subst 9431 9427 9058 9433 9435
addS 9058 0
law 9437
subst 9396 9428 9425 9436 9438
refl 9394
law 9440
subst 9426 9394 9425 9439 9441
= 1172 193
= 1075 1
* 8709 1
* 8048 5
= 9446 1
+ 55 778
+ 249 8765
= 9449 1
+ 1 778
+ 5 8765
= 9452 8
spec 8960 1 8961
refl 9451
law 9455
subst 9453 778 9057 9454 9456
+ 1 8765
= 9449 9458
refl 9448
law 9460
subst 9459 55 1 8470 9461
subst 9450 9451 9058 9457 9462
* 8048 1
+ 55 8411
= 9464 9465
spec 8071 112 8072
spec 9466 1 9467
subst 9447 9448 9058 9463 9468
= 1075 64
refl 827
law 9471
subst 9470 227 8709 8934 9472
subst 9444 9445 9058 9469 9473
refl 963
law 9475
subst 9443 827 9058 9474 9476
subst 9393 9425 9394 9442 9477
subst 9393 9394 9059 9424 9478
refl 965
law 9480
subst 9392 963 9059 9479 9481
subst 9056 9385 9060 9390 9482
subst 9056 9060 8988 9384 9483
refl 966
law 9485
subst 9055 965 8988 9484 9486
subst 8539 8989 8552 9054 9487
subst 8539 8552 970 8984 9488
gen 9489
gen 9490
gen 9491
gen 9492
mp 975 8534 9493
intro 9494
imp 942 7254
all 9496
imp 9497 89
all 9498
imp 9499 89
imp 204 9500
all 9501
spec 9501 1 1791
spec 92 1 1791
mp 92 9503 9504
intro 9505
imp 826 7254
all 9507
imp 9508 89
all 9509
imp 9510 89
imp 219 9511
imp 9501 9512
all 9513
= 7 0
imp 9515 89
all 9516
imp 9517 89
imp 9518 953
all 9519
imp 9520 89
all 9521
imp 9522 89
imp 97 9523
ind 9501
* 6 112
s 9526
* 9527 1
* 270 0
s 9529
= 9528 9530
imp 9531 89
all 9532
imp 9533 89
imp 9518 9534
all 9535
spec 9521 0 1791
spec 181 1 1791
imp 97 186
imp 740 9539
all 3304
spec 125 193 1791
spec 9541 0 9542
spec 9540 1 9543
mp 9518 9544 1791
spec 97 1 1791
mp 97 9545 9546
mp 180 9538 9547
intro 9548
dne 9549
intro 9550
gen 9551
mp 9536 9537 9552
intro 9553
intro 9554
mp 9524 9525 9555
spec 6477 5 6478
mp 102 9557 6480
mp 219 9558 1791
mp 204 1791 9559
* 5957 17
s 9561
= 7264 9562
imp 9563 89
all 9564
imp 9565 89
imp 3115 9566
all 9567
imp 9568 89
all 9569
imp 9570 89
* 903 5
= 9572 7472
imp 9573 89
all 9574
imp 9575 89
imp 9576 89
all 9577
* 1032 5
= 9579 7483
imp 9580 89
all 9581
imp 9582 89
imp 9583 89
all 9584
imp 9585 89
imp 3009 9586
imp 2831 9587
imp 5955 9588
imp 5948 9589
imp 5505 6005
imp 769 9591
all 9592
* 1191 5
s 7508
= 9594 9595
imp 9596 89
all 9597
imp 9598 89
imp 9599 89
all 9600
imp 9601 89
imp 219 9602
imp 6086 9603
imp 9593 9604
imp 6001 9605
all 9606
= 756 243
imp 9608 89
all 9609
imp 9610 89
= 59 245
imp 9612 89
all 9613
imp 9614 89
imp 887 9615
imp 769 9616
all 9617
* 1223 5
* 5223 1
s 9620
= 9619 9621
imp 9622 89
all 9623
imp 9624 89
imp 9625 89
all 9626
imp 9627 89
imp 219 9628
imp 898 9629
imp 9618 9630
imp 9611 9631
all 9632
all 9633
spec 919 112 1791
spec 9634 17 9635
spec 9607 17 9636
spec 9590 5 9637
mp 883 9638 1791
mp 894 9639 1791
spec 92 17 1791
mp 2775 9640 9641
mp 1244 9642 1791
= 7 231
imp 9644 89
all 9645
imp 9646 89
* 7613 17
s 9648
= 7645 9649
imp 9650 89
all 9651
imp 9652 89
imp 9647 9653
all 9654
imp 9655 89
all 9656
imp 9657 89
= 7 384
imp 9659 89
all 9660
imp 9661 89
* 6226 1
* 6257 17
s 9664
= 9663 9665
imp 9666 89
all 9667
imp 9668 89
imp 9662 9669
all 9670
imp 9671 89
all 9672
imp 9673 89
* 127 9649
+ 9675 17
* 7613 9676
s 9677
= 7645 9678
imp 9679 89
all 9680
imp 9681 89
imp 9647 9682
all 9683
* 17 7472
+ 9685 1
spec 9672 9686 1791
* 1223 1
= 9688 5
imp 9689 89
all 9690
imp 9691 89
s 7721
* 7313 9693
* 112 9693
+ 9695 5
* 5957 9696
s 9697
= 1 9678
* 7613 1
s 9700
* 127 9701
+ 9702 1
* 7613 9703
s 9704
* 7615 9701
= 9705 9706
* 6257 1
s 9708
* 5 9709
+ 9710 1
* 6257 9711
s 9712
* 6257 5
s 9714
* 9715 9709
= 9713 9716
all 9717
spec 930 5957 1791
spec 9718 112 9719
spec 9707 5 9720
refl 9698
law 9722
subst 9699 9698 9694 9721 9723
imp 3116 89
* 7615 9649
= 7645 9726
imp 9727 89
all 9728
imp 9729 89
* 6257 230
s 9731
= 9688 9732
imp 9733 89
all 9734
imp 9735 89
* 9732 5
= 9688 9737
imp 9738 89
all 9739
imp 9740 89
imp 9736 9741
= 7565 17
imp 9743 89
all 9744
imp 9745 89
= 7565 69
imp 9747 89
all 9748
imp 9749 89
imp 9746 9750
all 9751
* 193 383
s 9753
spec 789 9754 1791
spec 9752 7313 9755
spec 9742 9693 9756
= 7 230
imp 9758 89
all 9759
imp 9760 89
= 9663 9732
imp 9762 89
all 9763
imp 9764 89
imp 7642 9765
spec 9766 1 1791
spec 210 1 1791
spec 209 127 9768
spec 792 1 1791
spec 791 127 9770
mp 9647 9771 1791
mp 1817 9769 9772
mp 9725 9773 1791
mp 9761 9767 9774
mp 7649 9757 9775
mp 9730 1791 9776
intro 9777
* 6257 112
s 9779
* 9732 9780
= 9663 9781
imp 9782 89
all 9783
imp 9784 89
subst 3041 1 127 1791 3125
* 384 245
s 9787
* 9788 1
= 9789 5
imp 9790 89
all 9791
imp 9792 89
* 9693 7313
= 1 9726
* 7615 1
* 1 7615
= 9796 9797
spec 66 7313 1791
spec 9798 9693 9799
refl 9694
law 9801
subst 9795 9694 9794 9800 9802
* 5193 1
= 9804 9649
imp 9805 89
all 9806
imp 9807 89
= 9789 9780
imp 9809 89
all 9810
imp 9811 89
* 9780 5
= 9789 9813
imp 9814 89
all 9815
imp 9816 89
imp 9812 9817
* 451 652
s 9819
* 9820 1
= 9821 17
imp 9822 89
all 9823
imp 9824 89
= 9821 69
imp 9826 89
all 9827
imp 9828 89
imp 9825 9829
all 9830
spec 789 5164 1791
spec 9831 9693 9832
spec 9818 7313 9833
* 5164 17
= 9835 9693
spec 9806 17 1791
mp 9836 9837 1791
intro 9838
mp 9808 9834 9839
subst 9793 9794 9694 9803 9840
subst 9785 127 1 9786 9841
mp 9730 1791 9842
intro 9843
mp 9725 9778 9844
intro 9845
dne 9846
subst 9692 9694 9698 9724 9847
intro 9848
gen 9849
mp 9684 9687 9850
intro 9851
mp 9674 1791 9852
intro 9853
gen 9854
mp 9575 1791 9855
intro 9856
dne 9857
mp 9658 1791 9858
intro 9859
gen 9860
mp 9578 9643 9861
intro 9862
dne 9863
mp 9571 1791 9864
intro 9865
gen 9866
mp 9499 9560 9867
intro 9868
dne 9869
intro 9870
intro 9871
gen 9872
mp 9514 9556 9873
mp 9502 9506 9874
intro 9875
intro 9876
gen 9877
gen 9878
mp 962 9495 9879
intro 9880
s 148
* 17 9882
+ 9883 5
* 112 9884
s 9885
= 9886 1
* 17 17
* 5 9888
* 1 9889
* 1 17
+ 9891 8564
+ 9890 9892
+ 51 9893
s 872
* 9895 9882
= 1 9896
= 9896 1
+ 51 8564
+ 51 9891
* 9899 9900
+ 51 8542
+ 51 8540
* 9902 9903
= 9904 1
+ 9890 8564
+ 9900 9906
* 5 8545
+ 9908 8542
+ 9903 9909
= 9910 1
+ 9891 9906
+ 51 9912
+ 8540 9909
+ 51 9914
= 9915 756
+ 9908 1
+ 8540 9917
+ 8540 1
+ 9908 9919
= 9918 9920
+ 8565 8
+ 8565 1
+ 5 9923
= 9922 9924
all 9925
spec 34 9891 1791
spec 9926 9890 9927
spec 9921 8564 9928
refl 9913
law 9930
subst 9916 9912 9893 9929 9931
+ 9903 1
+ 51 9919
= 9933 9934
+ 8067 1
= 9936 9400
all 9937
spec 23 51 1791
spec 9938 9891 9939
spec 9935 9906 9940
subst 9911 9913 9894 9932 9941
* 51 9900
* 8564 9900
+ 9943 9944
* 51 9903
* 8542 9903
+ 9946 9947
= 9948 1
+ 9900 9944
+ 9903 9947
= 9951 9933
= 9947 1
+ 8564 9890
+ 8542 1
+ 1 8542
= 9955 9956
spec 15 8564 1791
spec 9957 9890 9958
* 8564 9891
+ 8862 9960
* 8542 51
* 8542 8540
+ 9962 9963
= 9964 1
+ 8564 9960
+ 8542 9963
= 9967 9955
= 9963 1
* 1 9888
* 5 9970
* 5 8544
* 17 9972
= 9973 1
* 64 9888
spec 8871 9888 8872
* 59 9888
* 69 8544
* 1 8544
= 9978 9979
= 70 9891
spec 66 5 1791
spec 9981 1 9982
refl 9977
law 9984
subst 9980 59 64 9983 9985
= 1 9978
* 148 1
* 112 59
= 9988 9989
all 9990
spec 86 5 1791
spec 9991 1 9992
spec 84 9888 9993
subst 9987 9977 9971 9994 9985
subst 9974 9977 9975 9986 9995
subst 9974 9975 9890 9976 9996
* 17 9891
* 5 9998
* 112 8540
* 17 10000
= 10001 70
= 10000 1
* 9891 17
* 8540 1
* 5 778
= 10005 10006
spec 85 17 8408
spec 10007 17 10008
* 70 17
* 148 112
= 10011 9057
= 778 9057
spec 66 17 1791
spec 10013 1 10014
refl 10010
law 10016
subst 10012 70 9891 10015 10017
= 1 10011
spec 8801 1 8802
spec 9990 17 10020
subst 10019 10010 9998 10021 10017
subst 10003 10010 10004 10018 10022
subst 10003 10004 9970 10009 10023
refl 9999
law 10025
subst 10002 9998 9970 10024 10026
* 17 778
= 8889 10028
spec 9991 17 9992
spec 10029 9891 10030
subst 9969 9999 9971 10027 10031
subst 9969 9971 9890 9997 10032
refl 9966
law 10034
subst 9968 9960 9890 10033 10035
+ 1 9963
= 9964 10037
spec 53 8564 1791
refl 9961
law 10040
subst 10038 8862 8564 10039 10041
subst 9965 9966 9954 10036 10042
* 8542 756
+ 9962 8889
= 10044 10045
* 8567 8
* 8567 5
+ 10048 8795
= 10047 10049
all 10050
spec 74 8564 1791
spec 10051 51 10052
spec 10046 9891 10053
subst 9953 9961 9954 10043 10054
subst 9953 9954 9906 9959 10055
refl 9950
law 10057
subst 9952 9944 9906 10056 10058
+ 1 9947
= 9948 10060
= 9946 1
* 51 51
* 51 9891
+ 10063 10064
* 51 8540
+ 10063 10066
= 10067 1
+ 51 10064
+ 51 10066
= 10070 756
spec 56 9891 1791
refl 10069
law 10073
subst 10071 10064 9891 10072 10074
+ 1 10066
= 10067 10076
spec 56 51 1791
refl 10065
law 10079
subst 10077 10063 51 10078 10080
subst 10068 10069 9900 10075 10081
* 51 756
+ 10063 55
= 10083 10084
spec 9369 51 9370
spec 10085 9891 10086
subst 10062 10065 9900 10082 10087
refl 9945
law 10089
subst 10061 9943 9900 10088 10090
subst 9949 9950 9907 10059 10091
* 9902 1
+ 55 8889
= 10093 10094
spec 8071 8564 8072
spec 10095 9900 10096
subst 9905 9945 9907 10092 10097
subst 9905 9907 9894 9942 10098
* 9899 921
* 9902 9882
= 10101 10093
= 9882 1
+ 9891 51
+ 1 8540
= 9919 10105
spec 15 9891 1791
spec 10106 51 10107
s 9891
+ 8540 51
= 1 10110
= 10110 1
+ 9891 0
s 10113
+ 8540 0
s 10115
= 10116 193
add0 9891
law 10118
refl 10114
law 10120
subst 10117 10113 9891 10119 10121
addS 9891 0
law 10123
subst 10112 10114 10109 10122 10124
refl 10104
law 10126
subst 10111 10104 10109 10125 10127
= 9882 193
refl 921
law 10130
subst 10129 70 9891 10015 10131
subst 10103 10109 10104 10128 10132
subst 10103 10104 9900 10108 10133
refl 10100
law 10135
subst 10102 921 9900 10134 10136
* 1 9882
= 9896 10138
= 9895 1
+ 8564 51
spec 9957 51 9958
s 8564
+ 8542 51
= 1 10144
= 10144 1
+ 8564 0
s 10147
+ 8542 0
s 10149
= 10150 193
add0 8564
law 10152
refl 10148
law 10154
subst 10151 10147 8564 10153 10155
addS 8564 0
law 10157
subst 10146 10148 10143 10156 10158
refl 10141
law 10160
subst 10145 10141 10143 10159 10161
= 9895 193
spec 10013 5 10014
refl 926
law 10165
subst 10163 69 8564 10164 10166
subst 10140 10143 10141 10162 10167
subst 10140 10141 9899 10142 10168
refl 927
law 10170
subst 10139 926 9899 10169 10171
subst 9898 10100 9901 10137 10172
subst 9898 9901 9894 10099 10173
subst 9897 927 9894 10174 10171
+ 9893 51
+ 8540 8542
+ 9908 10177
+ 10178 51
= 10179 1
+ 51 9892
+ 9890 10181
+ 9908 756
+ 51 9917
= 10183 10184
* 17 8570
+ 10186 8
+ 10186 1
+ 5 10188
= 10187 10189
all 10190
spec 34 9890 1791
spec 10191 51 10192
spec 10185 9892 10193
+ 9892 51
+ 9890 10195
+ 10177 51
+ 9908 10197
= 10198 9917
= 10197 1
+ 9891 9899
+ 8540 756
= 10202 9934
spec 9926 51 9927
spec 10203 8564 10204
+ 9891 10141
+ 8540 10144
= 10207 9919
refl 10206
law 10209
subst 10208 10141 9899 10142 10210
+ 10177 1
+ 8540 9955
= 10212 10213
+ 8565 5
+ 10215 1
= 10216 9922
all 10217
spec 23 9891 1791
spec 10218 8564 10219
spec 10214 51 10220
subst 10200 10206 10201 10211 10221
subst 10200 10201 10181 10205 10222
refl 10196
law 10224
subst 10199 10195 10181 10223 10225
+ 10178 1
+ 9908 10212
= 10227 10228
+ 10186 5
+ 10230 1
= 10231 10187
all 10232
spec 23 9890 1791
spec 10233 9892 10234
spec 10229 51 10235
subst 10180 10196 10182 10226 10236
subst 10180 10182 9894 10194 10237
s 9893
= 1 10179
+ 9893 0
s 10241
+ 10178 0
s 10243
= 10244 193
add0 9893
law 10246
refl 10242
law 10248
subst 10245 10241 9893 10247 10249
addS 9893 0
law 10251
subst 10180 10242 10239 10250 10252
refl 10176
law 10254
subst 10240 10176 10239 10253 10255
= 9886 193
= 9885 1
* 1 8564
+ 10259 5
+ 1 10260
* 17 10261
* 5 8542
+ 10263 17
+ 5 10264
* 112 10265
= 10266 1
* 17 10260
+ 70 10268
* 112 10264
+ 148 10270
= 10271 1
+ 9891 10268
+ 8540 10270
= 10274 9919
= 10270 1
* 17 10259
+ 10277 69
* 112 10263
+ 10279 872
= 10280 1
+ 9890 69
+ 9908 872
= 10283 9917
refl 10282
law 10285
subst 10284 69 8564 10164 10286
+ 1 872
= 10280 10288
= 10279 1
* 17 8564
* 1 10291
* 5 9257
= 10293 59
= 9257 1
* 8564 17
spec 10029 17 10030
* 69 17
= 9263 9057
refl 10298
law 10300
subst 10299 69 8564 10164 10301
= 1 9263
* 872 1
* 112 70
= 10304 10305
spec 8801 5 8802
spec 10306 17 10307
subst 10303 10298 10291 10308 10301
subst 10295 10298 10296 10302 10309
subst 10295 10296 9889 10297 10310
refl 10292
law 10312
subst 10294 10291 9889 10311 10313
* 9891 8564
spec 10007 8564 10008
* 70 8564
* 148 8542
= 10318 8543
refl 10317
law 10320
subst 10319 70 9891 10015 10321
= 1 10318
spec 9990 8564 10020
subst 10323 10317 10277 10324 10321
subst 10290 10317 10315 10322 10325
subst 10290 10315 10292 10316 10326
subst 10290 10292 9890 10314 10327
refl 10278
law 10329
subst 10289 10277 9890 10328 10330
subst 10281 10282 9906 10287 10331
+ 10263 1
* 112 10333
+ 10279 778
= 10334 10335
spec 8768 10259 8769
spec 10336 5 10337
subst 10276 10278 9906 10332 10338
refl 10273
law 10340
subst 10275 10268 9906 10339 10341
+ 1 10270
= 10271 10343
refl 10269
law 10345
subst 10344 70 9891 10015 10346
subst 10272 10273 9912 10342 10347
spec 8768 1 8769
spec 7916 10260 10349
subst 10267 10269 9912 10348 10350
subst 10267 9912 9893 9929 10351
= 9885 778
= 9884 1
+ 10260 1
+ 10264 5
= 10356 1
+ 10259 13
+ 10263 8
+ 5 10333
= 10359 10360
* 17 8567
+ 10362 8
+ 10362 1
+ 5 10364
= 10363 10365
all 10366
spec 34 10259 1791
spec 10367 1 10368
spec 10361 5 10369
+ 10259 8
+ 10263 18
= 10372 10333
refl 10371
law 10374
subst 10373 8 13 8115 10375
+ 10264 1
+ 10263 25
= 10377 10378
+ 10362 5
+ 10380 1
= 10381 10363
all 10382
spec 23 10259 1791
spec 10383 5 10384
spec 10379 1 10385
subst 10357 10371 10358 10376 10386
subst 10357 10358 10261 10370 10387
= 9884 13
= 9883 1
* 5 9900
* 17 9903
= 10392 1
+ 5 10259
spec 7227 10259 7228
* 5 9891
+ 3698 10396
* 17 8540
+ 7903 10398
= 10399 1
+ 5 10396
+ 17 10398
= 10402 25
= 10398 1
* 64 17
spec 8871 17 8872
* 59 17
* 69 112
= 10408 9057
refl 10407
law 10410
subst 10409 59 64 9983 10411
= 1 10408
spec 84 17 9993
subst 10413 10407 10396 10414 10411
subst 10404 10407 10405 10412 10415
subst 10404 10405 10259 10406 10416
refl 10401
law 10418
subst 10403 10396 10259 10417 10419
+ 1 10398
= 10399 10421
refl 10397
law 10423
subst 10422 3698 5 7926 10424
subst 10400 10401 10394 10420 10425
spec 7933 9891 7934
subst 10393 10397 10394 10426 10427
subst 10393 10394 10260 10395 10428
= 9883 70
refl 922
law 10431
subst 10430 921 9900 10134 10432
subst 10390 10391 10260 10429 10433
refl 923
law 10435
subst 10389 922 10260 10434 10436
subst 10354 10355 10261 10388 10437
refl 924
law 10439
subst 10353 923 10261 10438 10440
subst 10258 10262 9893 10352 10441
refl 925
law 10443
subst 10257 924 9893 10442 10444
subst 9887 10239 10176 10256 10445
subst 9887 10176 9894 10238 10446
subst 9887 9894 927 10175 10447
gen 10448
gen 10449
gen 10450
mp 931 9881 10451
intro 10452
* 4516 5
* 5164 1
s 10455
= 10454 10456
imp 10457 89
all 10458
imp 10459 89
imp 10460 89
all 10461
imp 10462 89
= 58 230
imp 10464 89
all 10465
spec 5954 193 1791
spec 760 1 1791
mp 760 10467 10468
imp 1142 186
imp 5810 10470
spec 9541 17 9542
spec 10471 112 10472
+ 193 5
= 10474 17
spec 940 5 1791
+ 6 17
= 10477 1
+ 51 13
+ 168 5
= 1 10480
= 10480 1
+ 51 17
+ 10483 5
= 10484 1
+ 51 18
= 10486 756
refl 9400
law 10488
subst 10487 8 13 8115 10489
+ 10483 1
+ 51 25
= 10491 10492
spec 9938 5 9939
spec 10493 1 10494
subst 10485 9400 10479 10490 10495
= 10480 13
= 168 1
+ 5 51
spec 7227 51 7228
+ 17 51
= 1 10501
= 10501 1
s 3375
s 3377
= 10505 193
refl 10504
law 10507
subst 10506 3375 5 3693 10508
addS 5 0
law 10510
subst 10503 10504 6 10509 10511
refl 10499
law 10513
subst 10502 10499 6 10512 10514
subst 10498 10499 8067 10500 10515
refl 7
law 10517
subst 10497 6 8067 10516 10518
subst 10482 9936 10479 10496 10519
subst 10481 7 10479 10520 10518
+ 756 5
spec 9938 1 9939
spec 9937 5 10523
= 10477 42
= 6 1
+ 1 51
spec 15 1 1791
spec 14 51 10528
= 1 10499
= 10499 1
+ 1 0
s 10532
= 10504 193
add0 1
law 10535
refl 10533
law 10537
subst 10534 10532 1 10536 10538
addS 1 0
law 10540
subst 10531 10533 193 10539 10541
refl 10527
law 10543
subst 10530 10527 193 10542 10544
subst 10526 10527 756 10529 10545
refl 10474
law 10547
subst 10525 193 756 10546 10548
subst 10478 10522 10479 10524 10549
subst 10478 10479 7 10521 10550
subst 10478 7 17 1791 10551
mp 10475 10476 10552
intro 10553
mp 942 10473 10554
mp 618 10555 1791
mp 3009 10469 10556
* 6108 5
s 9804
= 10558 10559
imp 10560 89
all 10561
imp 10562 89
imp 10563 89
all 10564
imp 10565 89
* 4516 1
* 4515 4515
* 4515 10568
s 10569
= 10567 10570
imp 10571 89
all 10572
= 756 4515
imp 10574 89
all 10575
imp 10576 89
spec 870 899 1791
= 756 1075
imp 10579 89
all 10580
imp 10581 89
imp 769 10582
imp 7419 10583
spec 776 168 1791
spec 10584 230 10585
mp 7415 10586 7450
mp 6001 10587 1791
mp 10577 10578 10588
* 231 245
s 10590
* 10591 5
s 9789
= 10592 10593
imp 10594 89
all 10595
imp 10596 89
imp 10597 89
all 10598
imp 10599 89
* 344 17
* 344 6107
* 10601 10602
+ 10603 5
* 6108 10604
= 10605 10559
imp 10606 89
all 10607
imp 10608 89
* 227 4515
* 4530 10610
+ 10611 1
spec 10598 10612 1791
* 4516 10612
* 5164 10611
s 10615
= 10614 10616
spec 10607 10611 1791
= 10605 1
* 4516 10611
+ 10620 10567
* 6108 10603
+ 10622 10558
= 10623 1
+ 10620 10570
* 6107 6107
* 6107 10626
s 10627
+ 10622 10628
= 10629 1
* 1031 10611
s 10631
+ 10620 10632
* 5077 10603
s 10634
+ 10622 10635
= 10636 1
+ 4516 1031
* 10638 10611
s 10639
+ 6108 5077
* 10641 10603
s 10642
* 1 10603
s 10644
= 10643 10645
= 1 5193
= 5193 1
+ 227 168
* 10649 383
s 10650
+ 344 227
* 10652 243
s 10653
= 10654 1
+ 4515 1031
s 10656
= 1 10641
+ 6108 1
+ 6107 1
s 10660
= 10659 10661
spec 11 4515 1791
spec 10662 1031 10663
refl 10638
law 10665
subst 10658 10638 10657 10664 10666
= 10654 193
* 10652 1
+ 1078 827
= 10669 10670
+ 231 5
* 10672 1
+ 6708 59
= 10673 10674
all 10675
spec 80 227 1791
spec 10676 168 10677
spec 10671 383 10678
refl 10651
law 10680
subst 10668 10650 10656 10679 10681
subst 10655 10657 10638 10667 10682
* 1 243
s 10684
= 5193 10685
s 228
= 1 10652
addS 227 17
law 10689
refl 10649
law 10691
subst 10688 10649 10687 10690 10692
= 231 193
+ 344 112
= 1 10695
refl 228
law 10697
subst 10696 228 127 1791 10698
refl 344
law 10700
subst 10694 127 228 10699 10701
subst 8079 10687 10649 10693 10702
refl 5164
law 10704
subst 10686 344 10649 10703 10705
subst 10648 10651 10638 10683 10706
subst 10647 5164 10638 10707 10705
refl 10640
law 10709
subst 10646 10638 5164 10708 10710
+ 10620 10631
s 10712
+ 10622 10634
s 10714
= 10715 193
= 1 10642
* 10641 1
* 6108 1
* 5077 1
+ 10719 10720
= 10718 10721
+ 10591 5
* 10723 1
* 10591 1
+ 10725 59
= 10724 10726
all 10727
spec 80 4516 1791
spec 10728 1031 10729
spec 10722 10611 10730
refl 10639
law 10732
subst 10717 10639 10712 10731 10733
refl 10713
law 10735
subst 10716 10712 10639 10734 10736
addS 10620 10631
law 10738
subst 10637 10713 10640 10737 10739
subst 10637 10640 10616 10711 10740
+ 10622 193
= 10629 10742
= 1 10634
= 10634 1
* 168 4530
* 383 10610
* 10746 10747
* 243 10602
* 1 10749
= 10750 10627
* 227 10601
= 1 10752
= 10752 1
* 227 284
* 344 4239
= 10756 1078
refl 10755
law 10758
subst 10757 284 383 1791 10759
+ 10263 8540
+ 8564 10761
+ 5 10762
= 1 10756
= 10756 1
+ 5 8564
* 8709 10766
* 8048 8547
= 10768 1
+ 10766 10761
+ 8547 1
+ 17 9955
= 10771 10772
spec 7807 8564 7808
spec 10773 10761 10774
* 51 10766
* 112 10766
+ 10776 10777
* 51 8547
* 127 8547
+ 10779 10780
= 10781 1
+ 10766 10777
+ 8547 10780
= 10784 10771
= 10780 1
+ 8540 10263
+ 1 8565
= 9923 10788
spec 15 8540 1791
spec 10789 10263 10790
* 112 8564
+ 148 10792
* 127 8542
+ 146 10794
= 10795 1
+ 8540 10792
+ 8565 10794
= 10798 9923
= 10794 1
* 5 872
* 17 8535
= 10802 70
refl 10801
law 10804
subst 10803 872 8542 8962 10805
* 8540 17
* 8565 1
* 17 8411
= 10808 10809
spec 9991 112 9992
spec 10810 17 10811
* 148 17
* 146 112
= 10814 9057
refl 10813
law 10816
subst 10815 148 8540 9298 10817
= 1 10814
* 146 1
* 127 70
= 10820 10821
spec 9273 5 9274
spec 10822 17 10823
subst 10819 10813 10792 10824 10817
subst 10800 10813 10807 10818 10825
subst 10800 10807 10801 10812 10826
subst 10800 10801 10263 10806 10827
refl 10797
law 10829
subst 10799 10792 10263 10828 10830
+ 1 10794
= 10795 10832
refl 10793
law 10834
subst 10833 148 8540 9298 10835
subst 10796 10797 10787 10831 10836
* 127 25
+ 146 8411
= 10838 10839
* 230 8
+ 8413 8064
= 10841 10842
all 10843
spec 74 112 1791
spec 10844 5 10845
spec 10840 8564 10846
subst 10786 10793 10787 10837 10847
subst 10786 10787 10761 10791 10848
refl 10783
law 10850
subst 10785 10777 10761 10849 10851
+ 1 10780
= 10781 10853
= 10779 1
* 51 8564
+ 249 10856
+ 4414 9344
= 10858 1
+ 5 10856
+ 17 9344
= 10861 25
spec 56 8564 1791
refl 10860
law 10864
subst 10862 10856 8564 10863 10865
+ 1 9344
= 10858 10867
refl 10857
law 10869
subst 10868 249 5 9358 10870
subst 10859 10860 10766 10866 10871
spec 9365 8564 9371
subst 10855 10857 10766 10872 10873
refl 10778
law 10875
subst 10854 10776 10766 10874 10876
subst 10782 10783 10770 10852 10877
spec 9466 10766 9467
subst 10769 10778 10770 10878 10879
subst 10769 10770 10763 10775 10880
* 8709 284
* 8048 4239
= 10883 9464
= 4239 1
* 10483 5
* 8709 17
= 10887 1
+ 249 69
+ 4414 872
= 10890 1
+ 5 69
+ 17 872
= 10893 25
refl 10892
law 10895
subst 10894 69 8564 10164 10896
= 10890 10288
refl 10889
law 10899
subst 10898 249 5 9358 10900
subst 10891 10892 10766 10897 10901
= 9445 9448
spec 8071 17 8072
spec 10903 5 10904
subst 10888 10889 10766 10902 10905
= 4239 9891
= 227 1
spec 5621 51 5622
= 1 8917
= 8917 1
= 8921 193
add0 17
law 10913
refl 10505
law 10915
subst 10912 3377 17 10914 10916
addS 17 0
law 10918
subst 10911 10505 168 10917 10919
refl 10501
law 10921
subst 10910 10501 168 10920 10922
subst 10908 10501 10483 10909 10923
refl 284
law 10925
subst 10907 168 10483 10924 10926
subst 10885 10886 10766 10906 10927
refl 10882
law 10929
subst 10884 284 10766 10928 10930
* 1 4239
= 10756 10932
subst 10933 227 8709 8934 10759
subst 10765 10882 10767 10931 10934
subst 10765 10767 10763 10881 10935
subst 10764 10755 10763 10936 10759
+ 5 8540
* 10483 10938
+ 17 8565
* 8709 10940
= 10941 1
+ 8564 10263
+ 10938 10943
+ 8542 10362
+ 10940 10945
= 10946 1
+ 8540 10943
+ 5 10948
+ 8565 10945
+ 17 10950
= 10951 25
= 10950 1
+ 8564 10787
+ 8565 10362
+ 8542 10955
= 10956 9955
refl 10954
law 10958
subst 10957 10787 10761 10791 10959
+ 8565 9955
+ 8542 9923
= 10961 10962
+ 8680 8
+ 8680 1
+ 5 10965
= 10964 10966
all 10967
spec 34 8540 1791
spec 10968 8564 10969
spec 10963 10263 10970
subst 10953 10954 10762 10960 10971
refl 10949
law 10973
subst 10952 10948 10762 10972 10974
+ 10940 1
+ 17 9923
= 10976 10977
spec 7807 8540 7808
spec 10978 10943 10979
subst 10947 10949 10763 10975 10980
* 51 10938
* 17 10938
+ 10982 10983
* 51 10940
* 112 10940
+ 10985 10986
= 10987 1
+ 10938 10983
+ 10940 10986
= 10990 10976
= 10986 1
+ 69 10398
* 112 8565
+ 872 10994
= 10995 1
+ 8564 10398
+ 8542 10994
= 10998 9955
= 10994 1
* 8564 112
spec 10029 112 10030
* 872 127
= 11003 8403
refl 10408
law 11005
subst 11004 69 8564 10164 11006
= 1 11003
spec 10306 112 10307
subst 11008 10408 10398 11009 11006
subst 11000 10408 11001 11007 11010
subst 11000 11001 10263 11002 11011
refl 10997
law 11013
subst 10999 10398 10263 11012 11014
+ 1 10994
= 10995 11016
refl 10993
law 11018
subst 11017 69 8564 10164 11019
subst 10996 10997 10943 11015 11020
* 112 25
+ 872 778
= 11022 11023
spec 8768 5 8769
spec 11024 8540 11025
subst 10992 10993 10943 11021 11026
refl 10989
law 11028
subst 10991 10983 10943 11027 11029
+ 1 10986
= 10987 11031
= 10985 1
+ 249 10066
* 51 8565
+ 4414 11035
= 11036 1
+ 5 10066
+ 17 11035
= 11039 25
spec 56 8540 1791
refl 11038
law 11042
subst 11040 10066 8540 11041 11043
+ 1 11035
= 11036 11045
refl 11034
law 11047
subst 11046 249 5 9358 11048
subst 11037 11038 10938 11044 11049
spec 9365 8540 9371
subst 11033 11034 10938 11050 11051
refl 10984
law 11053
subst 11032 10982 10938 11052 11054
subst 10988 10989 10944 11030 11055
spec 10903 10938 10904
subst 10942 10984 10944 11056 11057
subst 10942 10944 10763 10981 11058
* 10483 4530
* 8709 10601
= 11061 9445
= 10601 1
* 8709 5
* 8048 17
= 11065 1
+ 249 148
+ 4414 146
= 11068 1
+ 5 148
+ 17 146
= 11071 25
refl 11070
law 11073
subst 11072 148 8540 9298 11074
+ 1 146
= 11068 11076
refl 11067
law 11078
subst 11077 249 5 9358 11079
subst 11069 11070 10938 11075 11080
spec 9466 5 9467
subst 11066 11067 10938 11081 11082
= 10601 9891
refl 4530
law 11085
subst 11084 227 8709 8934 11086
subst 11063 11064 10938 11083 11087
refl 11060
law 11089
subst 11062 4530 10938 11088 11090
* 1 10601
= 10752 11092
refl 10746
law 11094
subst 11093 168 10483 10924 11095
subst 10754 11060 10939 11091 11096
subst 10754 10939 10763 11059 11097
subst 10754 10763 10755 10937 11098
subst 10754 10755 4515 10760 11099
subst 10753 10746 4515 11100 11095
* 6107 1
= 11102 10627
= 1 10749
= 10749 1
* 383 227
* 11106 4515
* 243 344
* 11108 6107
* 1 6107
= 11109 11110
* 243 1
= 11112 10684
spec 66 383 1791
spec 11113 227 11114
refl 11107
law 11116
subst 11111 11106 4515 11115 11117
= 1 11109
* 11108 1
* 243 1078
= 11120 11121
* 245 5
* 11123 1
* 245 59
= 11124 11125
all 11126
spec 86 383 1791
spec 11127 227 11128
spec 11122 4515 11129
subst 11119 11107 10747 11130 11117
subst 11105 11107 10568 11118 11131
refl 10747
law 11133
subst 11104 10747 10568 11132 11134
refl 10569
law 11136
subst 11103 10568 10747 11135 11137
subst 10751 4515 10746 11101 11138
* 10601 1
* 5077 11140
* 10752 11112
= 11141 11142
* 5123 59
* 245 1
* 1075 11145
= 11144 11146
all 11147
* 6704 59
* 3386 70
= 11149 11150
all 11151
all 11152
spec 878 168 1791
spec 11153 383 11154
spec 11148 4530 11155
spec 11143 10610 11156
subst 10745 10748 10569 11139 11157
refl 10631
law 11159
subst 10744 10631 10569 11158 11160
refl 10625
law 11162
subst 10743 10569 10631 11161 11163
subst 10630 10633 10616 10741 11164
+ 10622 1
= 10623 11166
refl 10621
law 11168
subst 11167 10567 10570 1791 11169
subst 10624 10625 10616 11165 11170
+ 10603 1
* 6108 11172
+ 10622 10719
= 11173 11174
* 10591 8
+ 10592 10725
= 11176 11177
all 11178
spec 74 4516 1791
spec 11179 10611 11180
spec 11175 1 11181
subst 10619 10621 10616 11171 11182
mp 10617 10618 11183
intro 11184
mp 10609 10613 11185
intro 11186
mp 10600 1791 11187
intro 11188
gen 11189
mp 10573 10589 11190
intro 11191
dne 11192
mp 10566 1791 11193
intro 11194
gen 11195
mp 10466 10557 11196
intro 11197
dne 11198
mp 10463 1791 11199
intro 11200
gen 11201
mp 218 1791 11202
intro 11203
dne 11204
intro 11205
intro 11206
intro 11207
intro 11208
gen 11209
gen 11210
gen 11211
gen 11212
mp 920 10453 11213
intro 11214
* 8535 69
= 11216 1
* 112 83
* 112 69
* 127 11219
= 11220 1
* 112 8870
* 146 148
= 1 11223
spec 10822 70 10823
refl 874
law 11226
subst 11224 874 11222 11225 11227
= 11220 8411
= 11219 1
* 17 148
= 1 11231
= 11231 1
= 11231 70
refl 8870
law 11235
subst 11234 70 9891 10015 11236
subst 11233 10396 10259 10417 11237
subst 11232 8870 10259 11238 11236
* 17 64
= 10792 1
* 1 69
= 10801 59
refl 11242
law 11244
subst 11243 69 8564 10164 11245
* 9891 5
spec 10007 5 10008
* 70 5
= 10813 9891
refl 11249
law 11251
subst 11250 70 9891 10015 11252
= 1 10813
spec 9990 5 10020
subst 11254 11249 11240 11255 11252
subst 11241 11249 11247 11253 11256
subst 11241 11247 11242 11248 11257
subst 11241 11242 10259 11246 11258
= 11219 778
refl 83
law 11261
subst 11260 59 64 9983 11262
subst 11230 11240 10259 11259 11263
subst 11230 10259 8870 11239 11264
refl 11218
law 11266
subst 11229 83 8870 11265 11267
subst 11221 11222 874 11228 11268
spec 9272 59 9275
subst 11217 11218 874 11269 11270
gen 11271
gen 11272
gen 11273
gen 11274
mp 879 11215 11275
intro 11276
spec 861 1 1791
mp 769 11278 1791
* 168 1
* 17 9888
s 11281
= 11280 11282
imp 11283 89
all 11284
imp 11285 89
s 59
* 6 11287
= 11288 865
spec 11284 11287 1791
s 64
* 193 11291
* 1 1
* 1 11293
s 11294
= 11292 11295
subst 2766 5 193 1791 3038
* 6 5
s 11298
* 4755 11299
= 11300 1
+ 11293 11294
+ 11293 11302
+ 11293 11303
+ 1 11304
+ 1 11305
+ 1 11306
+ 51 11307
+ 51 11308
* 193 193
* 193 11310
s 11311
* 6 6
* 6 11313
s 11314
= 1 11315
= 11315 1
+ 11308 51
+ 863 864
+ 863 11319
+ 863 11320
+ 5 11321
+ 5 11322
+ 5 11323
+ 51 11324
+ 11325 51
= 11326 1
+ 11307 51
+ 51 11328
+ 11324 51
+ 51 11330
= 11331 756
= 11330 1
+ 51 11306
+ 1 11334
spec 9401 11306 9403
+ 11306 51
+ 1 11337
+ 11323 51
+ 5 11339
= 11340 8
= 11339 1
+ 51 11305
+ 1 11343
spec 9401 11305 9403
+ 11305 51
+ 1 11346
+ 11322 51
+ 5 11348
= 11349 8
= 11348 1
+ 51 11304
+ 1 11352
spec 9401 11304 9403
+ 11304 51
+ 1 11355
+ 11321 51
+ 5 11357
= 11358 8
= 11357 1
+ 51 11303
+ 11293 11361
+ 863 756
+ 863 1
+ 51 11364
= 11363 11365
+ 9888 8
+ 9888 1
+ 5 11368
= 11367 11369
all 11370
spec 34 11293 1791
spec 11371 51 11372
spec 11366 11303 11373
+ 11303 51
+ 11293 11375
+ 11320 51
+ 863 11377
= 11378 11364
= 11377 1
+ 51 11302
+ 11293 11381
spec 11366 11302 11373
+ 11302 51
+ 11293 11384
+ 11319 51
+ 863 11386
= 11387 11364
= 11386 1
+ 51 11294
+ 11293 11390
spec 11366 11294 11373
+ 11294 51
+ 11293 11393
+ 864 51
+ 863 11395
= 11396 11364
+ 864 1
+ 1 864
= 11398 11399
spec 15 11294 1791
spec 11400 51 11401
refl 11394
law 11403
subst 11397 11393 11390 11402 11404
+ 11319 1
+ 863 11398
= 11406 11407
+ 9888 5
+ 11409 1
= 11410 11367
all 11411
spec 23 11293 1791
spec 11412 11294 11413
spec 11408 51 11414
subst 11389 11394 11391 11405 11415
subst 11389 11391 11381 11392 11416
refl 11385
law 11418
subst 11388 11384 11381 11417 11419
+ 11320 1
+ 863 11406
= 11421 11422
spec 11412 11302 11413
spec 11423 51 11424
subst 11380 11385 11382 11420 11425
subst 11380 11382 11361 11383 11426
refl 11376
law 11428
subst 11379 11375 11361 11427 11429
+ 11321 1
+ 863 11421
= 11431 11432
spec 11412 11303 11413
spec 11433 51 11434
subst 11360 11376 11362 11430 11435
subst 11360 11362 11352 11374 11436
refl 11356
law 11438
subst 11359 11355 11352 11437 11439
+ 11322 1
+ 5 11431
= 11441 11442
spec 22 11304 7850
spec 11443 51 11444
subst 11351 11356 11353 11440 11445
subst 11351 11353 11343 11354 11446
refl 11347
law 11448
subst 11350 11346 11343 11447 11449
+ 11323 1
+ 5 11441
= 11451 11452
spec 22 11305 7850
spec 11453 51 11454
subst 11342 11347 11344 11450 11455
subst 11342 11344 11334 11345 11456
refl 11338
law 11458
subst 11341 11337 11334 11457 11459
+ 11324 1
+ 5 11451
= 11461 11462
spec 22 11306 7850
spec 11463 51 11464
subst 11333 11338 11335 11460 11465
subst 11333 11335 11308 11336 11466
refl 11329
law 11468
subst 11332 11328 11308 11467 11469
+ 11325 1
+ 51 11461
= 11471 11472
spec 9938 11307 9939
spec 11473 51 11474
subst 11327 11329 11309 11470 11475
s 11308
= 1 11326
+ 11308 0
s 11479
+ 11325 0
s 11481
= 11482 193
add0 11308
law 11484
refl 11480
law 11486
subst 11483 11479 11308 11485 11487
addS 11308 0
law 11489
subst 11327 11480 11477 11488 11490
refl 11318
law 11492
subst 11478 11318 11477 11491 11493
= 11315 193
= 11314 1
+ 1 11293
+ 1 11497
+ 51 11498
* 756 11499
+ 5 863
+ 5 11501
+ 51 11502
* 8067 11503
= 11504 1
+ 1 11303
+ 11499 11506
+ 5 11320
+ 11503 11508
= 11509 1
+ 11498 11506
+ 51 11511
+ 11502 11508
+ 51 11513
= 11514 756
= 11513 1
+ 11497 11506
+ 1 11517
+ 11501 11508
+ 5 11519
= 11520 8
= 11519 1
+ 11293 11506
+ 1 11523
+ 863 11508
+ 5 11525
= 11526 8
+ 863 8
+ 5 11364
= 11528 11529
spec 11371 1 11372
spec 11530 11303 11531
refl 11524
law 11533
subst 11527 11523 11305 11532 11534
+ 11501 1
= 11536 11529
spec 22 11293 7850
spec 11537 11506 11538
subst 11522 11524 11306 11535 11539
refl 11518
law 11541
subst 11521 11517 11306 11540 11542
+ 11502 1
+ 5 11536
= 11544 11545
spec 22 11497 7850
spec 11546 11506 11547
subst 11516 11518 11307 11543 11548
refl 11512
law 11550
subst 11515 11511 11307 11549 11551
+ 11503 1
+ 51 11544
= 11553 11554
spec 9938 11498 9939
spec 11555 11506 11556
subst 11510 11512 11308 11552 11557
* 51 11499
* 1 11499
+ 11559 11560
* 51 11503
* 5 11503
+ 11562 11563
= 11564 1
+ 11499 11560
+ 11503 11563
= 11567 11553
= 11563 1
* 1 11498
+ 52 11570
* 5 11502
+ 3698 11572
= 11573 1
+ 1 11570
+ 5 11572
= 11576 8
= 11572 1
* 1 11497
+ 11293 11579
* 5 11501
+ 863 11581
= 11582 11364
* 5 8
+ 863 59
= 11584 11585
spec 73 1 7954
spec 11586 11293 11587
refl 11580
law 11589
subst 11583 11579 11302 11588 11590
spec 11586 11497 11587
subst 11578 11580 11303 11591 11592
refl 11575
law 11594
subst 11577 11570 11303 11593 11595
+ 1 11572
= 11573 11597
refl 11571
law 11599
subst 11598 52 1 3701 11600
subst 11574 11575 11506 11596 11601
spec 7968 11498 7969
subst 11569 11571 11506 11602 11603
refl 11566
law 11605
subst 11568 11560 11506 11604 11606
+ 1 11563
= 11564 11608
= 11562 1
* 51 11498
+ 10063 11611
* 51 11502
+ 10063 11613
= 11614 1
+ 51 11611
+ 51 11613
= 11617 756
= 11613 1
* 51 11497
+ 55 11620
* 51 11501
+ 249 11622
= 11623 1
+ 1 11620
+ 5 11622
= 11626 8
= 11622 1
* 51 11293
+ 55 11629
* 51 863
+ 249 11631
= 11632 1
+ 1 11629
+ 5 11631
= 11635 8
spec 56 11293 1791
refl 11634
law 11638
subst 11636 11629 11293 11637 11639
+ 1 11631
= 11632 11641
refl 11630
law 11643
subst 11642 55 1 8470 11644
subst 11633 11634 11497 11640 11645
spec 9369 1 9370
spec 9368 11293 11647
subst 11628 11630 11497 11646 11648
refl 11625
law 11650
subst 11627 11620 11497 11649 11651
+ 1 11622
= 11623 11653
refl 11621
law 11655
subst 11654 55 1 8470 11656
subst 11624 11625 11498 11652 11657
spec 9368 11497 11647
subst 11619 11621 11498 11658 11659
refl 11616
law 11661
subst 11618 11611 11498 11660 11662
+ 1 11613
= 11614 11664
refl 11612
law 11666
subst 11665 10063 51 10078 11667
subst 11615 11616 11499 11663 11668
spec 10085 11498 10086
subst 11610 11612 11499 11669 11670
refl 11561
law 11672
subst 11609 11559 11499 11671 11673
subst 11565 11566 11507 11607 11674
spec 8071 1 8072
spec 8070 11499 11676
subst 11505 11561 11507 11675 11677
subst 11505 11507 11308 11558 11678
* 756 11310
* 8067 11313
= 11681 8068
= 11313 1
* 756 756
* 8067 8067
= 11685 1
+ 756 11497
spec 9937 11497 10523
* 1 756
+ 10083 11689
* 51 8067
* 5 8067
+ 11691 11692
= 11693 1
+ 756 11689
+ 8067 11692
= 11696 9936
= 11692 1
+ 52 11293
+ 3698 863
+ 1 863
= 11700 11701
refl 11699
law 11703
subst 11702 52 1 3701 11704
spec 7968 1 7969
subst 11698 11699 11497 11705 11706
refl 11695
law 11708
subst 11697 11689 11497 11707 11709
+ 1 11692
= 11693 11711
= 11691 1
+ 10063 249
= 11714 1
+ 51 55
+ 51 249
= 11717 756
refl 11716
law 11719
subst 11718 55 1 8470 11720
+ 1 249
= 11714 11722
refl 10084
law 11724
subst 11723 10063 51 10078 11725
subst 11715 11716 756 11721 11726
spec 10085 1 10086
subst 11713 10084 756 11727 11728
refl 11690
law 11730
subst 11712 10083 756 11729 11731
subst 11694 11695 11687 11710 11732
spec 8070 756 11676
subst 11686 11690 11687 11733 11734
subst 11686 11687 11499 11688 11735
* 756 193
* 8067 6
= 11738 8068
refl 11737
law 11740
subst 11739 193 756 10546 11741
* 1 6
= 11313 11743
refl 11310
law 11745
subst 11744 193 756 10546 11746
subst 11683 11737 11684 11742 11747
subst 11683 11684 11499 11736 11748
refl 11680
law 11750
subst 11682 11310 11499 11749 11751
* 1 11313
= 11314 11753
refl 11311
law 11755
subst 11754 193 756 10546 11756
subst 11496 11680 11500 11752 11757
subst 11496 11500 11308 11679 11758
refl 11312
law 11760
subst 11495 11311 11308 11759 11761
subst 11317 11477 11318 11494 11762
subst 11317 11318 11309 11476 11763
subst 11316 11312 11309 11764 11761
+ 51 756
+ 51 11497
* 11766 11767
+ 51 8067
+ 51 11501
* 11769 11770
= 11771 1
+ 1 11506
+ 51 11773
+ 11767 11774
+ 5 11508
+ 51 11776
+ 11770 11777
= 11778 1
+ 11497 11774
+ 51 11780
+ 11501 11777
+ 51 11782
= 11783 756
= 11782 1
+ 11293 11774
+ 1 11786
+ 863 11777
+ 5 11788
= 11789 8
= 11788 1
+ 11293 11773
+ 51 11792
+ 863 11776
+ 51 11794
= 11795 756
= 11794 1
spec 11530 11506 11531
subst 11797 11524 11306 11535 11798
refl 11793
law 11800
subst 11796 11792 11306 11799 11801
spec 11366 11773 11373
subst 11791 11793 11334 11802 11803
refl 11787
law 11805
subst 11790 11786 11334 11804 11806
spec 11537 11774 11538
subst 11785 11787 11335 11807 11808
subst 11785 11335 11308 11336 11809
refl 11781
law 11811
subst 11784 11780 11308 11810 11812
+ 11770 1
+ 51 11536
= 11814 11815
spec 9938 11497 9939
spec 11816 11774 11817
subst 11779 11781 11309 11813 11818
* 51 11767
* 756 11767
+ 11820 11821
* 51 11770
* 8067 11770
+ 11823 11824
= 11825 1
+ 11767 11821
+ 11770 11824
= 11828 11814
= 11824 1
+ 1 11302
+ 11767 11831
+ 5 11319
+ 11770 11833
= 11834 1
+ 11497 11831
+ 51 11836
+ 11501 11833
+ 51 11838
= 11839 756
= 11838 1
+ 11293 11831
+ 1 11842
+ 863 11833
+ 5 11844
= 11845 8
spec 11530 11302 11531
refl 11843
law 11848
subst 11846 11842 11506 11847 11849
spec 11537 11831 11538
subst 11841 11843 11773 11850 11851
refl 11837
law 11853
subst 11840 11836 11773 11852 11854
spec 11816 11831 11817
subst 11835 11837 11774 11855 11856
* 1 11767
+ 11820 11858
* 5 11770
+ 11823 11860
= 11861 1
+ 11767 11858
+ 11770 11860
= 11864 11814
= 11860 1
+ 52 11579
+ 3698 11581
= 11868 1
+ 1 11579
+ 5 11581
= 11871 8
refl 11870
law 11873
subst 11872 11579 11302 11588 11874
+ 1 11581
= 11868 11876
refl 11867
law 11878
subst 11877 52 1 3701 11879
subst 11869 11870 11831 11875 11880
spec 7968 11497 7969
subst 11866 11867 11831 11881 11882
refl 11863
law 11884
subst 11865 11858 11831 11883 11885
+ 1 11860
= 11861 11887
= 11823 1
+ 10063 11620
+ 10063 11622
= 11891 1
+ 51 11620
+ 51 11622
= 11894 756
refl 11893
law 11896
subst 11895 11620 11497 11649 11897
= 11891 11653
refl 11890
law 11900
subst 11899 10063 51 10078 11901
subst 11892 11893 11767 11898 11902
spec 10085 11497 10086
subst 11889 11890 11767 11903 11904
refl 11859
law 11906
subst 11888 11820 11767 11905 11907
subst 11862 11863 11832 11886 11908
spec 8070 11767 11676
subst 11830 11859 11832 11909 11910
subst 11830 11832 11774 11857 11911
refl 11827
law 11913
subst 11829 11821 11774 11912 11914
+ 1 11824
= 11825 11916
refl 11822
law 11918
subst 11917 11820 11767 11905 11919
subst 11826 11827 11775 11915 11920
* 11769 1
+ 55 8068
= 11922 11923
spec 8071 756 8072
spec 11924 11767 11925
subst 11772 11822 11775 11921 11926
subst 11772 11775 11309 11819 11927
* 193 1
s 11929
* 11766 11930
* 11769 11299
= 11932 11922
= 11299 1
+ 11497 51
+ 11501 51
= 11936 1
+ 51 11293
+ 1 11938
spec 9401 11293 9403
+ 11293 51
+ 1 11941
+ 863 51
+ 5 11943
= 11944 8
= 11364 11701
spec 15 11293 1791
spec 11946 51 11947
refl 11942
law 11949
subst 11945 11941 11938 11948 11950
spec 11537 51 11538
subst 11937 11942 11939 11951 11952
subst 11937 11939 11767 11940 11953
s 11497
= 1 11936
+ 11497 0
s 11957
+ 11501 0
s 11959
= 11960 193
add0 11497
law 11962
refl 11958
law 11964
subst 11961 11957 11497 11963 11965
addS 11497 0
law 11967
subst 11937 11958 11955 11966 11968
refl 11935
law 11970
subst 11956 11935 11955 11969 11971
= 11299 193
= 11298 1
* 756 1
* 8067 5
= 11976 1
+ 55 11293
+ 249 863
= 11979 11701
refl 11978
law 11981
subst 11980 55 1 8470 11982
spec 8070 1 11676
subst 11977 11978 11497 11983 11984
= 11298 64
refl 11929
law 11987
subst 11986 193 756 10546 11988
subst 11974 11975 11497 11985 11989
refl 11930
law 11991
subst 11973 11929 11497 11990 11992
subst 11934 11955 11935 11972 11993
subst 11934 11935 11767 11954 11994
refl 11931
law 11996
subst 11933 11930 11767 11995 11997
* 1 11299
= 11300 11999
s 193
= 4755 1
+ 756 51
+ 8067 51
= 12004 1
+ 51 10527
+ 51 10499
= 12007 756
refl 12006
law 12009
subst 12008 10527 756 10529 12010
spec 9937 51 10523
subst 12005 12006 11766 12011 12012
s 756
= 1 12004
+ 756 0
s 12016
+ 8067 0
s 12018
= 12019 193
add0 756
law 12021
refl 12017
law 12023
subst 12020 12016 756 12022 12024
addS 756 0
law 12026
subst 12005 12017 12014 12025 12027
refl 12003
law 12029
subst 12015 12003 12014 12028 12030
= 4755 193
refl 12001
law 12033
subst 12032 193 756 10546 12034
subst 12002 12014 12003 12031 12035
subst 12002 12003 11766 12013 12036
* 12001 11930
refl 12038
law 12039
subst 12000 12001 11766 12037 12040
subst 11301 11931 11768 11998 12041
subst 11301 11768 11309 11928 12042
subst 11301 11309 11312 11765 12043
subst 11296 193 5 11297 12044
mp 11289 11290 12045
intro 12046
mp 11286 1791 12047
intro 12048
gen 12049
mp 196 11279 12050
intro 12051
dne 12052
intro 12053
gen 12054
mp 871 11277 12055
intro 12056
spec 198 1 1791
= 0 1
imp 12059 89
imp 769 12060
spec 189 0 1791
spec 12061 1 12062
mp 769 12063 1791
subst 3041 1 0 1791 3125
mp 12059 12064 12065
intro 12066
mp 192 12058 12067
intro 12068
gen 12069
mp 862 12057 12070
intro 12071
imp 849 89
all 12073
= 6498 17
imp 12075 89
all 12076
imp 12077 89
imp 12078 89
imp 1123 12079
imp 12080 89
imp 12081 89
all 12082
imp 12083 89
* 193 5
spec 839 12085 1791
spec 12084 17 12086
imp 1131 89
all 12088
imp 12089 89
spec 12088 1 1791
imp 6505 1131
* 900 1
+ 12093 5
= 12094 383
imp 12095 89
all 12096
imp 12097 89
imp 12098 89
imp 4185 12099
imp 12100 89
imp 12101 4194
all 12102
= 842 243
imp 12104 89
all 12105
imp 12106 89
imp 12107 89
imp 274 12108
imp 12109 89
= 243 276
imp 12111 89
all 12112
imp 12113 89
imp 12114 89
imp 274 12115
imp 12116 89
imp 12110 12117
all 12118
all 12119
spec 853 112 1791
spec 12120 17 12121
spec 12103 5 12122
spec 12092 1 12123
mp 849 12124 1791
mp 283 12091 12125
intro 12126
mp 12090 1791 12127
intro 12128
gen 12129
mp 12074 12087 12130
intro 12131
dne 12132
gen 12133
gen 12134
gen 12135
mp 860 12072 12136
intro 12137
mp 848 1791 6644
intro 12139
dne 12140
mp 274 1791 12141
mp 846 1791 1791
intro 12143
intro 12144
mp 848 1791 12145
intro 12146
dne 12147
spec 983 1 1791
= 230 1
= 1 6657
subst 12151 842 127 1791 6668
subst 12150 842 276 6669 12152
mp 277 12149 12153
intro 12154
mp 985 1791 12155
intro 12156
gen 12157
mp 845 12148 12158
intro 12159
dne 12160
mp 280 12142 12161
intro 12162
intro 12163
gen 12164
gen 12165
gen 12166
gen 12167
mp 854 12138 12168
intro 12169
= 828 168
imp 12171 89
all 12172
imp 12173 89
imp 12174 89
imp 826 12175
imp 12176 89
imp 12177 89
all 12178
imp 12179 89
imp 838 12180
all 12181
= 7 168
imp 12183 89
all 12184
imp 12185 89
+ 11280 5
= 12187 0
imp 12188 89
all 12189
imp 12190 89
imp 12191 89
imp 12186 12192
imp 12193 89
imp 12194 89
all 12195
imp 12196 89
ind 838
+ 58 0
= 12199 0
imp 12200 89
all 12201
imp 12202 89
imp 12203 89
imp 760 12204
imp 12205 89
spec 12195 0 1791
mp 760 1791 10468
* 193 0
+ 12209 0
= 12210 0
spec 12201 0 1791
* 6 0
+ 12213 0
= 12214 1
mul0 193
law 12216
add0 12209
law 12218
subst 12215 12209 0 12217 12219
mp 12211 12212 12220
intro 12221
mp 12203 12208 12222
intro 12223
mp 12206 12207 12224
intro 12225
mp 12197 12198 12226
+ 1078 5
= 12228 227
imp 12229 89
all 12230
imp 12231 89
imp 12232 89
imp 3115 12233
imp 12234 89
imp 12235 89
all 12236
imp 12237 89
mp 832 1791 1791
intro 12239
intro 12240
mp 834 1791 12241
intro 12242
dne 12243
+ 6708 5
= 12245 344
imp 12246 89
all 12247
imp 12248 89
imp 12249 89
imp 9647 12250
imp 12251 89
imp 12252 89
all 12253
imp 12254 89
= 6 227
imp 12256 89
= 4454 344
imp 12258 89
all 12259
imp 12260 89
+ 1078 168
= 12262 227
imp 12263 89
all 12264
imp 12265 89
imp 12266 89
imp 12261 12267
imp 12268 89
spec 12253 6 1791
imp 10498 89
= 4460 5
imp 12272 89
all 12273
imp 12274 89
imp 12271 12275
imp 3302 12276
spec 210 6 1791
spec 12277 227 12278
mp 5827 12279 1791
mp 12257 12280 1791
mp 12261 1791 12281
+ 827 6
= 12283 168
spec 12264 1 1791
+ 1075 168
= 12286 1
s 828
s 6690
= 12289 193
refl 12288
law 12291
subst 12290 828 17 1791 12292
addS 827 5
law 12294
subst 12287 12288 168 12293 12295
mp 12284 12285 12296
intro 12297
mp 12266 12282 12298
intro 12299
mp 12269 12270 12300
intro 12301
mp 12255 1791 12302
intro 12303
+ 1078 0
= 12305 227
imp 12306 89
all 12307
imp 12308 89
imp 12309 89
imp 7419 12310
imp 12311 89
spec 12253 0 1791
spec 760 112 1791
mp 7419 1791 12314
* 227 193
+ 12316 0
= 12317 168
spec 12307 193 1791
+ 7116 0
= 12320 1
+ 827 227
= 6961 1
+ 64 1
+ 64 168
= 12324 12325
= 1 344
= 1 168
refl 6
law 12329
subst 12328 6 227 1791 12330
refl 227
law 12332
subst 12327 227 6 12331 12333
+ 58 6
refl 12335
law 12336
subst 12326 6 227 12334 12337
subst 12323 12283 168 12296 12338
mulS 227 1
law 12340
add0 12316
law 12342
subst 12321 12316 12322 12341 12343
subst 12321 12322 168 12339 12344
mp 12318 12319 12345
intro 12346
mp 12309 12315 12347
intro 12348
mp 12312 12313 12349
intro 12350
mp 12255 1791 12351
intro 12352
mp 12257 12304 12353
intro 12354
dne 12355
mp 12255 1791 12356
intro 12357
gen 12358
mp 831 12244 12359
intro 12360
dne 12361
intro 12362
mp 834 1791 6850
intro 12364
dne 12365
mp 826 12363 12366
mp 12238 1791 12367
intro 12368
gen 12369
mp 837 1791 12370
intro 12371
dne 12372
intro 12373
gen 12374
mp 12182 12227 12375
gen 12376
mp 840 12170 12377
intro 12378
= 8 227
imp 12380 89
all 12381
imp 12382 89
imp 12383 808
imp 769 12384
all 12385
imp 12386 812
imp 12387 89
imp 12388 89
imp 769 12389
imp 12390 89
imp 12391 89
all 12392
imp 12393 89
imp 820 12394
all 12395
imp 526 89
all 12397
imp 12398 89
imp 12399 808
imp 769 12400
all 12401
imp 12402 200
imp 12403 89
imp 12404 89
imp 769 12405
imp 12406 89
imp 12407 89
all 12408
imp 12409 89
ind 820
= 59 168
imp 12412 89
all 12413
imp 12414 89
imp 12399 12415
imp 769 12416
all 12417
imp 102 89
imp 12418 12419
imp 12420 89
imp 12421 89
imp 760 12422
imp 12423 89
spec 12408 193 1791
= 756 0
imp 12426 89
all 12427
imp 12428 89
spec 181 0 1791
imp 108 769
imp 765 12431
all 12432
spec 125 51 1791
spec 12433 1 12434
spec 12432 0 12435
mp 769 12436 1791
mp 12399 12437 1791
mp 12429 12430 12438
intro 12439
dne 12440
intro 12441
intro 12442
gen 12443
mp 12418 1791 12444
mp 102 12445 6480
intro 12446
mp 12421 12208 12447
intro 12448
mp 12424 12425 12449
intro 12450
mp 12410 12411 12451
= 8 344
imp 12453 89
all 12454
imp 12455 89
imp 12456 808
imp 769 12457
all 12458
imp 1142 89
imp 12459 12460
imp 12461 89
imp 12462 89
imp 769 12463
imp 12464 89
imp 12465 89
all 12466
imp 12467 89
* 5 168
= 756 12469
imp 12470 89
all 12471
imp 12472 89
* 17 227
= 59 12474
imp 12475 89
all 12476
imp 12477 89
imp 12383 12478
imp 769 12479
all 12480
= 113 12469
imp 12482 89
all 12483
imp 12484 89
imp 12485 89
imp 12481 12486
imp 12487 89
imp 12488 89
imp 12473 12489
imp 12490 89
spec 12466 11743 1791
= 756 168
imp 12493 89
all 12494
imp 12495 89
spec 776 1 1791
spec 775 6 12497
mp 769 12498 1791
spec 760 5 1791
mp 12496 12499 12500
mp 12473 1791 12501
imp 12328 89
= 70 112
imp 12504 89
all 12505
imp 12506 89
= 70 148
imp 12508 89
all 12509
imp 12510 89
imp 12507 12511
spec 789 1 1791
spec 788 5 12513
spec 12512 168 12514
imp 887 935
imp 769 12516
spec 12517 1 1791
mp 769 12518 1791
spec 791 17 9770
spec 209 168 9768
mp 12383 12521 1791
mp 12503 12522 1791
mp 826 12520 12523
mp 804 12519 12524
mp 808 12515 12525
mp 12478 1791 12526
intro 12527
= 64 12469
spec 12476 5 1791
= 9891 12474
subst 3041 1 168 1791 3125
* 1 227
= 827 12533
spec 66 168 1791
spec 12534 5 12535
subst 12531 168 1 12532 12536
mp 12529 12530 12537
intro 12538
mp 12478 1791 12539
intro 12540
mp 12503 12528 12541
intro 12542
dne 12543
intro 12544
intro 12545
gen 12546
mp 12481 1791 12547
= 8 12469
imp 12549 89
all 12550
imp 12551 89
spec 5613 1 5614
spec 7364 11743 12553
mp 121 12554 1791
spec 799 1 1791
spec 798 6 12556
mp 12496 12557 12500
mp 12552 12555 12558
mp 12485 12548 12559
intro 12560
mp 12488 12502 12561
intro 12562
mp 12491 12492 12563
intro 12564
intro 12565
mp 121 1791 1791
intro 12567
intro 12568
mp 813 1791 12569
intro 12570
dne 12571
mp 121 12566 12572
intro 12573
mp 811 1791 1791
intro 12575
intro 12576
mp 813 1791 12577
intro 12578
dne 12579
mp 811 12574 12580
intro 12581
mp 814 1791 1791
intro 12583
intro 12584
mp 816 1791 12585
intro 12586
dne 12587
mp 814 12582 12588
intro 12589
mp 816 1791 5788
intro 12591
dne 12592
mp 769 12590 12593
intro 12594
mp 817 12595 1791
mp 12468 1791 12596
intro 12597
gen 12598
mp 819 1791 12599
intro 12600
dne 12601
intro 12602
gen 12603
mp 12396 12452 12604
gen 12605
mp 822 12379 12606
intro 12607
+ 7903 1
= 12609 69
imp 12610 89
all 12611
imp 12612 89
= 25 7903
imp 12614 89
all 12615
imp 12616 89
= 113 8754
imp 12618 89
all 12619
imp 12620 89
+ 8754 1
= 12622 5
imp 12623 89
all 12624
imp 12625 89
imp 12626 121
imp 12621 12627
spec 7365 3698 7366
spec 12628 59 12629
= 5 3698
imp 2879 121
spec 110 5 1791
spec 12632 3698 12633
= 1 7903
refl 3698
law 12636
subst 12635 3698 5 7926 12637
mp 12631 12634 12638
mp 12617 12630 12639
= 12622 148
imp 12641 89
all 12642
imp 12643 89
imp 769 12644
imp 2775 12645
= 147 8765
imp 12647 89
all 12648
imp 12649 89
imp 108 12650
imp 2831 12651
all 12652
= 1929 112
imp 12654 89
all 12655
imp 12656 89
* 230 17
+ 12658 1
= 12659 148
imp 12660 89
all 12661
imp 12662 89
imp 108 12663
imp 12657 12664
all 12665
all 12666
spec 157 5 1791
spec 12667 5 12668
spec 12653 51 12669
spec 12646 1 12670
mp 3347 12671 5821
mp 769 12672 1791
mp 12613 12640 12673
intro 12674
gen 12675
gen 12676
mp 800 12608 12677
intro 12678
+ 10501 1
= 12680 10499
imp 12681 89
all 12682
imp 12683 89
= 8632 18
imp 12685 89
all 12686
imp 12687 89
imp 12688 7362
all 12689
spec 166 5 1791
spec 12690 1 12691
spec 164 51 12692
= 169 10499
imp 12694 89
all 12695
imp 12696 89
= 12680 168
imp 12698 89
all 12699
imp 12700 89
+ 8917 1
= 12702 227
imp 12703 89
all 12704
imp 12705 89
= 12702 5
imp 12707 89
all 12708
imp 12709 89
imp 3302 12710
imp 12706 12711
+ 8080 1
= 12713 17
imp 12714 89
all 12715
imp 12716 89
= 12713 5
imp 12718 89
all 12719
imp 12720 89
imp 108 12721
imp 12717 12722
all 12723
spec 125 10499 1791
spec 12724 6 12725
spec 12712 10527 12726
= 10499 6
imp 10503 12710
spec 110 10499 1791
spec 12729 6 12730
subst 12328 6 8067 10516 12330
subst 10503 8067 6 12732 10500
mp 12728 12731 12733
mp 12701 12727 12734
= 7 10499
imp 12736 89
all 12737
imp 12738 89
= 382 168
imp 12740 89
all 12741
imp 12742 89
imp 186 3302
imp 12743 12744
spec 3311 193 3312
spec 12745 10527 12746
mp 173 12747 1791
= 193 10527
imp 10526 186
spec 110 193 1791
spec 12750 10527 12751
subst 10530 10527 756 10529 10544
subst 10526 756 10527 12753 10546
mp 12749 12752 12754
mp 12739 12748 12755
mp 12697 12735 12756
mp 12684 12693 12757
intro 12758
gen 12759
gen 12760
mp 793 12679 12761
intro 12762
= 8411 872
imp 12764 89
all 12765
imp 12766 89
* 112 64
= 12768 69
spec 12765 64 1791
* 127 8564
= 12771 1
* 778 5
* 8765 17
= 12774 9891
refl 12773
law 12776
subst 12775 778 17 1791 12777
= 1 12774
spec 9273 1 9274
spec 8800 5 12780
subst 12779 12773 12768 12781 12777
subst 12772 12773 69 12778 12782
mp 12769 12770 12783
intro 12784
mp 12767 1791 12785
intro 12786
gen 12787
mp 781 1791 12788
intro 12789
dne 12790
intro 12791
gen 12792
gen 12793
gen 12794
mp 790 12763 12795
intro 12796
+ 10063 1
= 12798 69
imp 12799 89
all 12800
imp 12801 89
= 756 10063
imp 12803 89
all 12804
imp 12805 89
= 12798 5
imp 12807 89
all 12808
imp 12809 89
imp 12810 769
imp 12806 12811
spec 12433 10063 12434
spec 12812 59 12813
= 51 10063
= 51 1
imp 12816 769
spec 110 51 1791
spec 12817 10063 12818
= 1 10063
refl 10063
law 12821
subst 12820 10063 51 10078 12822
mp 12815 12819 12823
mp 12806 12814 12824
= 12798 148
imp 12826 89
all 12827
imp 12828 89
imp 769 12829
imp 1012 12830
= 7430 8765
imp 12832 89
all 12833
imp 12834 89
imp 108 12835
imp 883 12836
all 12837
spec 7445 5 7446
spec 12838 51 12839
spec 12831 1 12840
mp 765 12841 1791
mp 769 12842 1791
mp 12802 12825 12843
intro 12844
intro 12845
gen 12846
gen 12847
mp 777 12797 12848
intro 12849
imp 97 760
spec 175 0 1791
spec 12851 1 12852
mp 97 12853 9546
gen 12854
mp 761 12850 12855
intro 12856
= 51 256
imp 12858 89
all 12859
imp 12860 89
imp 12861 89
imp 254 12862
imp 12863 89
= 51 276
imp 12865 89
all 12866
imp 12867 89
imp 12868 89
imp 274 12869
imp 12870 89
= 51 295
imp 12872 89
all 12873
imp 12874 89
imp 12875 89
imp 293 12876
imp 12877 89
imp 12871 12878
imp 740 12879
all 12880
all 12881
imp 12864 89
imp 12882 12883
imp 12884 89
imp 12885 89
imp 12864 12886
imp 12887 89
imp 12888 89
all 12889
imp 12890 89
spec 753 51 1791
s 10063
= 248 12893
imp 12894 89
all 12895
imp 12896 89
* 1 12893
+ 12898 51
= 51 12899
imp 12900 89
all 12901
imp 12902 89
imp 12903 89
imp 12897 12904
imp 12905 89
* 168 51
s 12907
= 7 12908
imp 12909 89
all 12910
imp 12911 89
* 1 12908
+ 12913 5
= 51 12914
imp 12915 89
all 12916
imp 12917 89
imp 12918 89
imp 12912 12919
imp 12920 89
* 287 51
s 12922
= 286 12923
imp 12924 89
all 12925
imp 12926 89
* 1 12923
+ 12928 284
= 51 12929
imp 12930 89
all 12931
imp 12932 89
imp 12933 89
imp 12927 12934
imp 12935 89
imp 12921 12936
imp 740 12937
all 12938
all 12939
imp 12906 89
imp 12940 12941
imp 12942 89
imp 12943 89
imp 12906 12944
imp 12945 89
spec 12889 51 1791
+ 247 0
= 12948 12893
spec 12895 0 1791
= 12948 1
+ 51 51
= 1 12893
= 12893 1
= 1 12952
= 12952 1
+ 51 0
s 12957
= 12958 193
refl 12958
law 12960
subst 12959 12957 51 3128 12961
addS 51 0
law 12963
subst 12956 12958 247 12962 12964
refl 12952
law 12966
subst 12955 12952 247 12965 12967
= 12893 193
refl 12893
law 12970
subst 12969 10063 51 10078 12971
subst 12954 247 12952 12968 12972
subst 12953 12893 12952 12973 12971
+ 12952 0
add0 12952
law 12976
= 12948 10532
refl 12948
law 12979
subst 12978 247 12952 12968 12980
subst 12951 12975 12952 12977 12981
subst 12951 12952 12893 12974 12982
mp 12949 12950 12983
intro 12984
mp 12897 1791 12985
* 0 12893
+ 12987 51
= 51 12988
spec 12901 0 1791
= 1 12988
= 12988 1
+ 0 51
spec 3 51 1791
= 12988 10527
= 12987 1
* 0 12952
spec 49 12952 1791
= 12987 48
refl 12987
law 13000
subst 12999 12893 12952 12973 13001
subst 12996 12997 0 12998 13002
refl 12988
law 13004
subst 12995 12987 0 13003 13005
subst 12992 12993 51 12994 13006
subst 12991 12988 51 13007 13005
mp 12989 12990 13008
intro 13009
mp 12903 12986 13010
intro 13011
mp 12906 1791 13012
mp 12940 1791 5878
mp 12906 13014 13012
intro 13015
mp 12943 13013 13016
intro 13017
mp 12946 12947 13018
intro 13019
mp 12891 12892 13020
intro 13021
mp 755 12857 13022
intro 13023
intro 1791
mp 736 13024 13025
intro 13026
mp 609 13027 13025
intro 13028
mp 186 1791 7206
intro 13030
dne 13031
intro 13032
gen 13033
gen 13034
mp 226 13029 13035
intro 13036
imp 3041 89
spec 209 5 9768
imp 812 804
spec 206 5 1791
spec 13040 1 13041
mp 200 13042 1791
mp 204 13039 13043
spec 12632 1 12633
subst 3041 1 5 1791 3125
mp 104 13045 13046
mp 108 1791 13047
intro 13048
mp 13038 13044 13049
intro 13050
gen 13051
gen 13052
mp 222 13037 13053
intro 13054
spec 4736 1 4737
mp 108 13056 1791
mp 187 13057 1791
mp 186 3314 13058
mp 204 13059 1791
mp 3297 3298 13060
intro 13061
dne 13062
intro 13063
intro 13064
gen 13065
gen 13066
mp 215 13055 13067
intro 13068
mp 192 12058 1791
spec 611 1 1791
= 1920 1
= 1 133
refl 135
law 13074
subst 13073 135 17 1791 13075
subst 1823 17 135 13076 1825
= 1920 128
+ 51 5620
+ 112 193
+ 127 6
= 1 13081
= 13081 1
+ 112 756
+ 127 8067
= 13085 1
+ 51 113
+ 51 5437
= 13088 756
spec 8304 1 8305
refl 13087
law 13091
subst 13089 113 5620 13090 13092
+ 127 756
+ 51 128
= 13094 13095
spec 8316 51 8317
spec 13096 1 13097
subst 13086 13087 13079 13093 13098
= 13081 128
refl 13080
law 13101
subst 13100 193 756 10546 13102
subst 13083 13084 13079 13099 13103
subst 13082 13080 13079 13104 13102
+ 8709 1
+ 8048 5
= 13107 1
+ 8048 1
= 13109 13095
spec 9938 112 9939
spec 13110 1 13111
subst 13108 13087 13079 13093 13112
= 1920 13
refl 382
law 13115
subst 13114 227 8709 8934 13116
subst 13072 13106 13079 13113 13117
subst 13072 13079 13080 13105 13118
subst 13078 193 5 11297 13119
subst 13072 135 17 13077 13120
mp 1601 13071 13121
intro 13122
mp 613 1791 13123
intro 13124
gen 13125
mp 196 13070 13126
intro 13127
dne 13128
mp 1604 1791 13129
intro 13130
= 112 113
= 1 3443
refl 3377
law 13134
subst 13133 3377 17 10914 13135
subst 13132 0 1 12065 13136
subst 1799 25 5 1791 13137
mp 37 1791 13138
intro 13139
dne 13140
mp 1604 1791 13141
intro 13142
mp 192 13131 13143
intro 13144
dne 13145
mp 1604 1791 13146
intro 13147
gen 13148
mp 107 1791 13149
intro 13150
dne 13151
intro 13152
intro 13153
gen 13154
gen 13155
mp 211 13069 13156
intro 13157
= 8 168
imp 13159 89
all 13160
imp 13161 89
imp 223 13162
all 13163
imp 206 13164
all 13165
imp 97 89
imp 13167 12399
all 13168
ind 206
mp 97 1791 9546
intro 13171
dne 13172
intro 13173
gen 13174
mp 13169 13170 13175
= 25 227
imp 13177 89
all 13178
imp 13179 89
spec 175 1 1791
spec 174 17 13181
imp 12460 887
spec 13183 1 1791
= 345 6
imp 13185 89
all 13186
imp 13187 89
imp 1142 13188
spec 175 17 1791
spec 13189 1 13190
mp 121 13191 1791
subst 1804 193 5 11297 13192
mp 1604 1791 13193
intro 13194
mp 812 13184 13195
mp 804 13182 13196
subst 12456 193 5 11297 13197
mp 13180 1791 13198
intro 13199
gen 13200
mp 196 13070 13201
intro 13202
dne 13203
mp 13162 1791 13204
intro 13205
spec 97 6 1791
subst 12383 0 1 12065 13207
mp 13162 1791 13208
intro 13209
mp 192 13206 13210
intro 13211
dne 13212
intro 13213
gen 13214
intro 13215
gen 13216
mp 13166 13176 13217
mp 207 13158 13218
intro 13219
= 193 0
imp 13221 89
= 6 193
imp 13223 89
all 13224
imp 13225 89
imp 13222 13226
imp 198 13227
all 13228
imp 1635 89
= 0 193
imp 13231 89
all 13232
imp 13233 89
imp 13230 13234
ind 198
mp 1635 1791 3291
intro 13237
dne 13238
intro 13239
mp 13235 13236 13240
= 193 193
spec 13224 1 1791
refl 193
law 13244
mp 13242 13243 13245
intro 13246
intro 13247
intro 13248
gen 13249
mp 13229 13241 13250
mp 199 13220 13251
intro 13252
spec 110 1 1791
spec 109 5 13254
subst 2766 5 1 1791 3038
mp 3041 13255 13256
mp 204 3315 13257
mp 3297 3298 13258
intro 13259
intro 13260
gen 13261
gen 13262
mp 190 13253 13263
intro 13264
nz 1
law 13266
+ 5 193
= 13268 3375
+ 1 6
= 13270 10532
= 6 0
imp 13271 13272
+ 1 168
= 13274 13
= 168 5
imp 13275 13276
all 13277
spec 46 193 1791
spec 13278 0 13279
spec 13273 5 13280
+ 17 6
= 13282 1
= 1 3377
refl 3375
law 13285
subst 13284 3375 5 3693 13286
subst 10482 5 3375 13287 1791
+ 17 8067
= 13289 1
+ 17 756
= 13291 10492
spec 8157 51 8158
spec 13292 1 13293
subst 13290 9400 10479 10490 13294
= 13282 25
refl 13268
law 13297
subst 13296 193 756 10546 13298
subst 13283 9399 10479 13295 13299
subst 13283 10479 7 10521 13300
subst 13283 7 3375 13288 13301
mp 13269 13281 13302
mp 13221 13267 13303
mp 89 1791 13304
intro 13305
gen 13306
mp 179 1791 13307
intro 13308
dne 13309
intro 13310
gen 13311
mp 182 13265 13312
intro 13313
spec 12741 1 1791
+ 227 5
= 13316 193
= 1 135
refl 25
law 13319
subst 13318 25 5 1791 13320
subst 2766 5 25 13321 3038
= 13316 1
+ 51 42
s 25
s 135
= 1 13326
= 13326 1
+ 42 51
+ 5 112
+ 13330 51
= 13331 1
+ 1 10483
spec 9401 17 9403
+ 1 10501
+ 5 8917
= 13336 8
refl 13335
law 13338
subst 13337 10501 10483 10909 13339
+ 13330 1
= 13341 8155
spec 22 17 7850
spec 13342 51 13343
subst 13332 13335 13333 13340 13344
subst 13332 13333 13324 13334 13345
s 42
= 1 13331
+ 42 0
s 13349
+ 13330 0
s 13351
= 13352 193
add0 42
law 13354
refl 13350
law 13356
subst 13353 13349 42 13355 13357
addS 42 0
law 13359
subst 13332 13350 13347 13358 13360
refl 13329
law 13362
subst 13348 13329 13347 13361 13363
= 13326 193
spec 5621 1 5622
refl 13325
law 13367
subst 13365 25 42 13366 13368
subst 13328 13347 13329 13364 13369
subst 13328 13329 13324 13346 13370
subst 13327 13325 13324 13371 13368
+ 8709 5
= 13373 1
+ 51 135
= 13375 756
refl 10492
law 13377
subst 13376 25 42 13366 13378
= 13106 13087
spec 9938 17 9939
spec 13380 1 13381
subst 13374 10492 13324 13379 13382
= 13316 13
refl 169
law 13385
subst 13384 168 10483 10924 13386
subst 13323 10491 13324 13383 13387
subst 13323 13324 13325 13372 13388
subst 13317 25 5 13322 13389
mp 170 13315 13390
intro 13391
mp 12743 1791 13392
intro 13393
gen 13394
mp 107 1791 13395
intro 13396
dne 13397
intro 13398
gen 13399
gen 13400
mp 176 13314 13401
intro 13402
spec 130 1 1791
+ 113 5
= 13405 18
= 8632 113
= 5437 112
imp 13407 13408
= 5310 8
= 5309 5
imp 13410 13411
all 13412
spec 40 113 1791
spec 13413 17 13414
spec 13409 5 13415
+ 5437 17
= 13417 1
+ 1 13330
+ 133 5
= 1 13420
= 13420 1
+ 17 127
+ 13423 5
= 13424 1
+ 5 5620
spec 32 112 8173
+ 17 5437
= 13428 25
refl 8155
law 13430
subst 13429 113 5620 13090 13431
+ 13423 1
+ 17 128
= 13433 13434
spec 7807 112 7808
spec 13435 1 13436
subst 13425 8155 13426 13432 13437
subst 13425 13426 13419 13427 13438
= 13420 13
spec 8304 5 8305
refl 159
law 13442
subst 13440 135 13330 13441 13443
subst 13422 13341 13419 13439 13444
subst 13421 159 13419 13445 13443
+ 5620 5
+ 5 127
+ 13448 17
= 13449 1
+ 1 135
+ 5 133
= 13452 8
refl 13451
law 13454
subst 13453 135 13330 13441 13455
+ 13448 1
= 13457 8325
spec 22 112 7850
spec 13458 5 13459
subst 13450 13451 13419 13456 13460
= 13417 42
refl 13405
law 13463
subst 13462 113 5620 13090 13464
subst 13418 13447 13419 13461 13465
subst 13418 13419 159 13446 13466
subst 13418 159 18 1791 13467
mp 13406 13416 13468
mp 114 13404 13469
intro 13470
mp 132 1791 13471
intro 13472
gen 13473
mp 162 1791 13474
intro 13475
dne 13476
intro 13477
gen 13478
gen 13479
gen 13480
mp 167 13403 13481
intro 13482
* 230 112
+ 13484 1
= 13485 146
imp 13486 89
all 13487
imp 13488 89
* 383 127
+ 13490 1
= 13491 13484
imp 13492 89
all 13493
imp 13494 89
+ 8540 8411
+ 13484 13496
= 13497 146
spec 13493 13496 1791
+ 8565 64
+ 13490 13500
= 13501 9057
= 1 7691
refl 994
law 13504
subst 13503 994 127 1791 13505
subst 6659 127 994 13506 6661
* 7691 5
+ 8565 13508
+ 13490 13509
* 7691 1
= 13510 13511
= 1 5437
refl 113
law 13514
subst 13513 113 17 1791 13515
subst 1823 17 113 13516 1825
= 13510 1
+ 8540 8680
+ 7731 13519
+ 64 13520
* 994 113
* 7691 5437
= 1 13523
= 13523 1
+ 5 230
* 13526 5620
+ 17 383
* 13528 13448
= 13529 1
+ 64 8540
+ 7731 8680
+ 13531 13532
+ 8564 8565
* 127 383
+ 7750 13535
+ 13534 13536
= 13537 1
+ 8540 13532
+ 64 13539
+ 8565 13536
+ 8564 13541
= 13542 8583
+ 8565 7777
+ 7750 9923
= 13544 13545
spec 10968 7731 10969
spec 13546 8680 13547
refl 13540
law 13549
subst 13543 13539 13520 13548 13550
+ 13534 1
+ 8564 9923
= 13552 13553
spec 8700 8540 8701
spec 13554 13532 13555
subst 13538 13540 13521 13551 13556
* 5 5620
* 230 5620
+ 13558 13559
* 17 13448
* 383 13448
+ 13561 13562
= 13563 1
+ 13531 13559
+ 13534 13562
= 13566 13552
= 13562 1
+ 8064 13484
+ 8384 13490
= 13570 1
+ 7731 13484
+ 7750 13490
= 13573 7777
spec 8391 112 8392
refl 13572
law 13576
subst 13574 13484 8680 13575 13577
+ 1 13490
= 13570 13579
refl 13569
law 13581
subst 13580 8064 7731 8393 13582
subst 13571 13572 13532 13578 13583
* 383 8
+ 8384 8390
= 13585 13586
* 243 8
* 243 5
+ 13589 11112
= 13588 13590
all 13591
spec 74 230 1791
spec 13592 1 13593
spec 13587 112 13594
subst 13568 13569 13532 13584 13595
refl 13565
law 13597
subst 13567 13559 13532 13596 13598
+ 1 13562
= 13563 13600
= 13561 1
+ 59 8540
+ 69 8565
= 13604 10788
refl 13603
law 13606
subst 13605 59 64 9983 13607
spec 7917 1 7918
spec 72 112 13609
subst 13602 13603 13531 13608 13610
refl 13560
law 13612
subst 13601 13558 13531 13611 13613
subst 13564 13565 13533 13599 13614
* 13528 1
+ 70 8390
= 13616 13617
* 135 1
+ 778 59
= 13619 13620
all 13621
spec 80 5 1791
spec 13622 230 13623
spec 13618 5620 13624
subst 13530 13560 13533 13615 13625
subst 13530 13533 13521 13557 13626
* 13526 113
* 13528 5437
= 13629 13616
refl 13628
law 13631
subst 13630 113 5620 13090 13632
* 1 5437
= 13523 13634
spec 8010 5 8011
refl 13522
law 13637
subst 13635 994 13526 13636 13638
subst 13525 13628 13527 13633 13639
subst 13525 13527 13521 13627 13640
subst 13524 13522 13521 13641 13638
+ 7731 8540
+ 64 13643
+ 8680 13644
+ 7750 8565
+ 8564 13646
+ 13535 13647
= 13648 1
+ 8680 13643
+ 64 13650
+ 13535 13646
+ 8564 13652
= 13653 8583
= 13652 1
+ 8680 8540
+ 7731 13656
+ 13535 8565
+ 7750 13658
= 13659 7777
+ 13535 1
+ 1 13535
= 13661 13662
spec 15 8680 1791
spec 13663 8540 13664
refl 13657
law 13666
subst 13660 13656 13519 13665 13667
+ 13535 7777
+ 7750 13661
= 13669 13670
* 230 243
+ 13672 8
+ 13672 1
+ 5 13674
= 13673 13675
all 13676
spec 34 8680 1791
spec 13677 7731 13678
spec 13671 8540 13679
subst 13655 13657 13520 13668 13680
refl 13651
law 13682
subst 13654 13650 13520 13681 13683
+ 13535 8583
+ 8564 13661
= 13685 13686
spec 13677 64 13678
spec 13687 13643 13688
subst 13649 13651 13521 13684 13689
* 994 1
+ 8540 13691
+ 8680 13692
+ 13535 13509
= 13694 13661
= 13509 1
+ 64 7731
+ 8540 13697
+ 8564 7750
+ 8565 13699
= 13700 1
+ 8540 7731
+ 64 13702
+ 8565 7750
+ 8564 13704
= 13705 8583
spec 10789 7731 10790
refl 13703
law 13708
subst 13706 13702 13643 13707 13709
+ 8565 8583
= 13711 13553
spec 10968 64 10969
spec 13712 7731 13713
subst 13701 13703 13644 13710 13714
= 13509 9923
= 13508 1
* 13526 1
* 13528 5
= 13719 1
+ 59 8064
+ 69 8384
= 13722 1
+ 64 8064
+ 8564 8384
= 13725 8583
refl 13724
law 13727
subst 13726 8064 7731 8393 13728
= 13722 8397
refl 13721
law 13731
subst 13730 59 64 9983 13732
subst 13723 13724 13697 13729 13733
spec 13618 1 13624
subst 13720 13721 13697 13734 13735
= 13508 64
refl 13691
law 13738
subst 13737 994 13526 13636 13739
subst 13717 13718 13697 13736 13740
refl 13692
law 13742
subst 13716 13691 13697 13741 13743
subst 13696 13698 13644 13715 13744
refl 13693
law 13746
subst 13695 13692 13644 13745 13747
+ 1 13509
= 13510 13749
+ 13484 13692
refl 13751
law 13752
subst 13750 13484 8680 13575 13753
subst 13518 13693 13645 13748 13754
subst 13518 13645 13521 13690 13755
subst 13518 13521 13522 13642 13756
subst 13512 113 17 13517 13757
subst 13502 994 127 13507 13758
mp 13498 13499 13759
intro 13760
mp 13495 1791 13761
intro 13762
gen 13763
mp 116 1791 13764
intro 13765
dne 13766
mp 13489 1791 13767
intro 13768
gen 13769
mp 131 1791 13770
intro 13771
dne 13772
intro 13773
intro 13774
gen 13775
gen 13776
gen 13777
gen 13778
mp 158 13483 13779
intro 13780
+ 1322 1
= 13782 133
imp 13783 89
all 13784
imp 13785 89
+ 3869 1
= 13787 1322
imp 13788 89
all 13789
imp 13790 89
+ 1322 8
= 13792 133
spec 13789 8 1791
+ 3869 18
= 13795 5620
+ 7691 1
= 13795 13797
= 13795 1
+ 112 230
+ 5 13800
+ 1 13801
+ 994 113
+ 7691 5437
= 1 13804
= 13804 1
+ 13526 5620
+ 13528 13448
= 13808 1
+ 1 13800
+ 5 13810
spec 32 13800 8173
+ 230 5620
+ 5 13813
+ 383 13448
+ 17 13815
= 13816 25
= 13815 1
+ 1 1322
+ 5 3869
= 13820 8
spec 8010 112 8011
refl 13819
law 13823
subst 13821 1322 13800 13822 13824
+ 383 8
+ 5 1389
= 13826 13827
+ 243 8
+ 5 2326
= 13829 13830
all 13831
spec 34 230 1791
spec 13832 1 13833
spec 13828 112 13834
subst 13818 13819 13810 13825 13835
refl 13814
law 13837
subst 13817 13813 13810 13836 13838
+ 13528 1
+ 17 1389
= 13840 13841
spec 7807 230 7808
spec 13842 5620 13843
subst 13809 13814 13811 13839 13844
subst 13809 13811 13802 13812 13845
+ 13526 113
+ 13528 5437
= 13848 13840
refl 13847
law 13850
subst 13849 113 5620 13090 13851
+ 1 5437
= 13804 13853
refl 13803
law 13855
subst 13854 994 13526 13636 13856
subst 13806 13847 13807 13852 13857
subst 13806 13807 13802 13846 13858
subst 13805 13803 13802 13859 13856
+ 13800 13
+ 127 383
+ 13862 7859
= 13863 1
+ 1 13526
+ 112 13865
+ 5 13528
+ 127 13867
= 13868 1
+ 112 13526
+ 1 13870
+ 127 13528
+ 5 13872
= 13873 8
+ 127 25
= 13875 13434
spec 8316 5 8317
spec 13876 230 13877
refl 13871
law 13879
subst 13874 13870 13801 13878 13880
spec 8326 13526 8327
subst 13869 13871 13802 13881 13882
+ 230 13
+ 112 13884
+ 383 7859
+ 127 13886
= 13887 128
= 13886 1
+ 1 994
+ 5 7691
= 13891 8
refl 13890
law 13893
subst 13892 994 13526 13636 13894
spec 13828 5 13834
subst 13889 13890 13865 13895 13896
refl 13885
law 13898
subst 13888 13884 13865 13897 13899
+ 13862 1
+ 127 1389
= 13901 13902
+ 994 1
= 13904 8313
all 13905
spec 23 112 1791
spec 13906 230 13907
spec 13903 13 13908
subst 13864 13885 13866 13900 13909
subst 13864 13866 13802 13883 13910
+ 13800 8
+ 13862 18
= 13913 13901
refl 13912
law 13915
subst 13914 8 13 8115 13916
+ 1 18
= 13795 13918
refl 13792
law 13920
subst 13919 1322 13800 13822 13921
subst 13799 13912 13861 13917 13922
subst 13799 13861 13802 13911 13923
subst 13799 13802 13803 13860 13924
subst 13798 113 17 13517 13925
subst 13796 994 127 13507 13926
mp 13793 13794 13927
intro 13928
mp 13791 1791 13929
intro 13930
gen 13931
mp 116 1791 13932
intro 13933
dne 13934
mp 13786 1791 13935
intro 13936
gen 13937
mp 131 1791 13938
intro 13939
dne 13940
intro 13941
intro 13942
gen 13943
gen 13944
gen 13945
gen 13946
mp 145 13781 13947
intro 13948
= 8324 17
spec 12655 8 1791
+ 230 18
= 13952 1
= 13952 13
= 1 5309
subst 13955 5437 112 1791 5444
subst 3116 112 5437 13956 3118
+ 1 13448
+ 5309 5
= 1 13959
= 13959 1
+ 5617 5
= 13962 1
+ 5 6692
spec 32 127 8173
+ 17 994
= 13966 25
spec 8081 1 8082
refl 8325
law 13969
subst 13967 128 6692 13968 13970
+ 5617 1
+ 17 1929
= 13972 13973
spec 7807 127 7808
spec 13974 1 13975
subst 13963 8325 13964 13971 13976
subst 13963 13964 13958 13965 13977
= 13959 13
spec 8081 5 8082
refl 8632
law 13981
subst 13979 5437 13448 13980 13982
subst 13961 13457 13958 13978 13983
subst 13960 8632 13958 13984 13982
+ 127 13
+ 230 7859
= 13987 1
+ 5 5309
= 13989 8
refl 13853
law 13991
subst 13990 5437 13448 13980 13992
all 13828
spec 34 127 1791
spec 13994 1 13995
spec 8315 5 13996
subst 13988 13853 13958 13993 13997
= 13952 1929
refl 8324
law 14000
subst 13999 8 13 8115 14001
subst 13953 13986 13958 13998 14002
subst 13953 13958 8632 13985 14003
subst 13954 5437 112 13957 14004
subst 13953 113 17 13517 14005
mp 13950 13951 14006
intro 14007
mp 12657 1791 14008
intro 14009
gen 14010
mp 116 1791 14011
intro 14012
dne 14013
mp 7362 1791 14014
intro 14015
gen 14016
mp 116 1791 14017
intro 14018
dne 14019
intro 14020
intro 14021
gen 14022
gen 14023
gen 14024
mp 126 13949 14025
intro 14026
= 3375 1
spec 106 0 1791
= 3377 1
subst 14030 5 1 1791 3693
mp 14028 14029 14031
intro 14032
intro 14033
gen 14034
gen 14035
mp 111 14027 14036
intro 14037
= 10527 193
spec 100 51 1791
= 1 6
subst 14041 193 756 10546 13245
subst 10531 756 193 14042 10529
mp 14039 14040 14043
intro 14044
gen 14045
mp 103 14038 14046
intro 14047
spec 95 1 1791
spec 3 1 1791
mp 3 14049 14050
intro 14051
gen 14052
mp 98 14048 14053
intro 14054
= 10532 1
spec 90 0 1791
mp 14056 14057 10536
intro 14058
gen 14059
mp 93 14055 14060
intro 14061
* 69 193
* 5 193
* 17 14064
= 14063 14065
imp 84 14066
all 14067
* 1 0
* 5 14069
= 1662 14070
ind 84
* 69 0
= 14073 1
* 5 0
* 17 0
= 14076 70
= 1 14075
mul0 1
law 14079
refl 14069
law 14081
subst 14078 14069 0 14080 14082
refl 14075
law 14084
subst 14077 0 14069 14083 14085
= 1 14076
mul0 5
law 14088
subst 14087 14075 0 14089 14085
subst 12059 14075 14070 14086 14090
mul0 59
law 14092
subst 14074 0 14070 14091 14093
mp 14071 14072 14094
* 872 6
= 14096 1
+ 82 69
* 872 5
+ 14099 872
= 14100 1
+ 83 69
+ 11219 872
= 14103 1
+ 59 5
* 17 14105
+ 69 17
* 112 14107
= 14108 778
* 17 6
= 1 14110
mulS 5 1
law 14112
refl 14064
law 14114
subst 14111 14064 14105 14113 14115
refl 14106
law 14117
subst 14109 14105 14064 14116 14118
= 1 14108
+ 69 1
* 112 14121
+ 11219 778
= 14122 14123
spec 8768 59 8769
spec 14124 5 14125
subst 14120 14106 14102 14126 14118
subst 14104 14106 14065 14119 14127
= 14100 10288
refl 14098
law 14130
subst 14129 82 83 1791 14131
subst 14101 14102 14065 14128 14132
mulS 69 1
law 14134
subst 14097 14098 14065 14133 14135
intro 14136
gen 14137
mp 14068 14095 14138
gen 14139
gen 14140
mp 87 14062 14141
intro 14142
+ 112 17
* 14144 5
= 14145 1
* 1 18
* 5 14144
= 14148 1
+ 9891 64
+ 8540 8564
= 14151 1
+ 70 64
+ 148 8564
+ 148 1
= 14154 14155
spec 66 1 1791
spec 65 5 14157
refl 14153
law 14159
subst 14156 64 59 14158 14160
+ 1 8564
= 14151 14162
spec 65 17 14157
refl 14150
law 14165
subst 14163 9891 70 14164 14166
subst 14152 14153 77 14161 14167
* 5 113
+ 8540 59
= 14169 14170
spec 73 17 7954
spec 14171 5 14172
subst 14149 14150 77 14168 14173
* 14144 1
* 1 14144
= 14175 14176
spec 66 18 1791
spec 14177 1 14178
subst 14146 14147 77 14174 14179
gen 14180
gen 14181
gen 14182
mp 81 14143 14183
intro 14184
* 17 13268
* 17 193
+ 69 14187
= 14186 14188
imp 72 14189
all 14190
* 5 10532
+ 59 14075
= 14192 14193
ind 72
* 17 3375
= 14196 1
= 69 1
+ 59 0
+ 69 0
= 14200 14121
refl 14199
law 14202
subst 14201 0 14075 14090 14203
= 1 14200
add0 59
law 14206
subst 14205 14199 59 14207 14203
subst 14198 14199 14193 14204 14208
= 14196 70
refl 14192
law 14211
subst 14210 10532 1 10536 14212
subst 14197 59 14193 14209 14213
mp 14194 14195 14214
* 112 13282
= 14216 1
* 17 9
s 18
* 112 14219
= 14220 1
+ 68 17
* 112 18
+ 14223 112
= 14224 1
+ 71 17
+ 872 148
+ 14227 112
= 14228 1
+ 70 17
+ 69 14230
+ 148 112
+ 872 14232
+ 872 1
= 14233 14234
* 112 6
= 1 14236
mulS 17 1
law 14238
refl 14187
law 14240
subst 14237 14187 14230 14239 14241
refl 14231
law 14243
subst 14235 14230 14187 14242 14244
+ 14227 1
+ 872 14155
= 14246 14247
+ 8535 5
+ 14249 1
+ 8535 8
= 14250 14251
all 14252
spec 23 69 1791
spec 14253 70 14254
spec 14248 17 14255
subst 14229 14231 14188 14245 14256
= 14224 5620
refl 14222
law 14259
subst 14258 68 71 1791 14260
subst 14225 14226 14188 14257 14261
mulS 17 8
law 14263
subst 14221 14222 14188 14262 14264
= 14216 778
addS 5 1
law 14267
refl 14186
law 14269
subst 14266 13268 9 14268 14270
subst 14217 14218 14188 14265 14271
intro 14272
gen 14273
mp 14191 14215 14274
gen 14275
gen 14276
mp 75 14185 14277
intro 14278
= 14064 12085
imp 65 14280
all 14281
= 14069 48
ind 65
= 14075 1
* 0 5
= 1 14286
spec 49 1 1791
refl 48
law 14289
subst 14287 48 0 14288 14290
subst 14285 0 48 14291 14080
mp 14283 14284 14292
= 14110 1
= 14107 1
+ 64 5
= 1 4752
spec 62 1 1791
spec 61 5 14298
refl 12085
law 14300
subst 14297 12085 14296 14299 14301
= 14107 42
refl 14105
law 14304
subst 14303 59 64 1791 14305
subst 14295 14296 12085 14302 14306
subst 14294 14105 12085 14307 14113
intro 14308
gen 14309
mp 14282 14293 14310
gen 14311
mp 67 14279 14312
intro 14313
* 6 193
+ 14064 193
= 14315 14316
imp 61 14317
all 14318
+ 14069 0
= 12209 14320
ind 61
= 12213 1
+ 14075 0
= 1 14324
add0 14069
law 14326
refl 14320
law 14328
subst 14325 14320 14069 14327 14329
subst 12059 14069 14320 14330 14083
subst 14323 0 14320 14331 12217
mp 14321 14322 14332
* 168 6
= 14334 1
+ 284 168
= 14336 1
+ 60 6
+ 69 5
+ 14339 168
= 14340 1
+ 60 5
s 14342
+ 14339 17
s 14344
= 14345 1
+ 14105 1
s 14347
+ 14107 5
s 14349
= 14350 1
+ 14105 193
+ 14107 6
= 14353 13270
refl 14352
law 14355
subst 14354 14105 14064 14116 14356
= 1 14353
addS 14105 1
law 14359
subst 14358 14352 14348 14360 14356
subst 14351 14352 14316 14357 14361
= 14345 193
+ 14339 1
+ 14121 5
= 14364 14365
+ 964 1
+ 14234 5
= 14367 14368
all 14369
spec 29 59 1791
spec 14370 1 14371
spec 14366 5 14372
refl 14343
law 14374
subst 14363 14342 14347 14373 14375
subst 14346 14348 14316 14362 14376
addS 60 5
law 14378
subst 14341 14343 14316 14377 14379
= 14336 13274
subst 14381 58 60 1791 12337
subst 14337 14338 14316 14380 14382
mulS 6 1
law 14384
subst 14335 12335 14316 14383 14385
intro 14386
gen 14387
mp 14319 14333 14388
gen 14389
mp 63 14314 14390
intro 14391
* 51 193
= 14393 193
imp 56 14394
all 14395
* 51 0
= 14397 0
ind 56
mul0 51
law 14400
mp 14398 14399 14401
* 51 6
= 14403 1
+ 55 51
+ 249 51
= 14406 1
+ 55 0
s 14408
+ 249 0
s 14410
= 14411 1
s 55
= 250 193
refl 14413
law 14415
subst 14414 55 1 1791 14416
= 14411 193
add0 55
law 14419
refl 14409
law 14421
subst 14418 14408 55 14420 14422
subst 14412 14413 193 14417 14423
addS 55 0
law 14425
subst 14407 14409 193 14424 14426
mulS 51 1
law 14428
subst 14404 14405 193 14427 14429
intro 14430
gen 14431
mp 14396 14402 14432
mp 57 14392 14433
intro 14434
= 3698 1
+ 14069 1
+ 14075 5
= 14438 1
= 14438 13
refl 14437
law 14441
subst 14440 14069 0 14080 14442
subst 14439 2 1 14050 14443
mulS 1 0
law 14445
subst 14436 14437 1 14444 14446
gen 14447
mp 54 14435 14448
intro 14449
* 0 193
= 14451 0
imp 49 14452
all 14453
* 0 0
= 14455 0
ind 49
mul0 0
law 14458
mp 14456 14457 14459
* 0 6
= 14461 1
+ 48 0
+ 14286 0
= 14464 1
add0 48
law 14466
subst 14465 48 0 1791 14467
mulS 0 1
law 14469
subst 14462 14463 0 14468 14470
intro 14471
gen 14472
mp 14454 14460 14473
mp 50 14450 14474
intro 14475
= 113 25
imp 14477 1792
= 128 8
= 127 5
imp 14479 14480
all 14481
spec 40 17 1791
spec 14482 5 14483
spec 14478 1 14484
= 135 1
= 13330 1
spec 14 5 10528
subst 14487 13 8 14488 1791
subst 14486 42 8 14489 13366
mp 36 14485 14490
intro 14491
gen 14492
gen 14493
gen 14494
mp 47 14476 14495
intro 14496
+ 17 193
= 14498 13268
imp 14499 37
imp 38 14500
all 14501
= 3375 10532
imp 14503 104
ind 38
subst 14030 10532 1 10536 1791
subst 2879 3375 1 14506 13287
intro 14507
mp 14504 14505 14508
= 13325 9
inj 25 8
law 14511
+ 112 6
= 14513 1
subst 14514 13268 9 14268 1791
= 1 14513
addS 17 1
law 14517
refl 14498
law 14519
subst 14516 14498 13325 14518 14520
subst 13328 14498 9 14515 14521
mp 14510 14512 14522
mp 36 1791 14523
intro 14524
intro 14525
gen 14526
mp 14502 14509 14527
gen 14528
gen 14529
mp 41 14497 14530
intro 14531
+ 112 18
= 14533 1
+ 14144 5
= 14535 1
+ 7859 1
+ 17 112
+ 14538 1
= 14539 8610
spec 7807 17 7808
spec 14540 1 14541
= 14535 13
spec 5621 5 5622
refl 19
law 14545
subst 14543 18 7859 14544 14546
subst 14536 14537 31 14542 14547
= 1 14535
+ 14144 1
= 14550 8609
spec 8634 5 8635
spec 14551 1 14552
subst 14549 19 20 14553 14546
subst 14534 19 31 14548 14554
gen 14555
gen 14556
gen 14557
mp 35 14532 14558
intro 14559
+ 17 13
+ 135 17
= 1 14562
spec 8634 1 8635
spec 7806 5 14564
refl 26
law 14566
subst 14563 26 14561 14565 14567
= 14533 113
refl 20
law 14570
subst 14569 8 13 8115 14571
subst 14534 14561 26 14568 14572
subst 14536 20 26 14573 14553
gen 14574
gen 14575
gen 14576
mp 30 14560 14577
intro 14578
+ 18 193
+ 17 13268
= 14580 14581
imp 21 14582
all 14583
+ 8 0
+ 5 10532
= 14585 14586
ind 21
+ 18 0
= 14589 1
= 18 25
= 1 3375
refl 10532
law 14593
subst 14592 10532 1 10536 14594
subst 14591 1 10532 14595 3132
add0 8
law 14597
subst 14590 8 14586 14596 14598
mp 14587 14588 14599
+ 14144 6
= 14601 1
s 19
s 14535
= 14604 1
s 20
s 14533
= 14607 1
+ 17 9
+ 112 14219
= 14610 113
= 1 13282
subst 14612 13268 9 14268 13298
refl 14609
law 14614
subst 14611 9 13268 14613 14615
= 1 14610
addS 17 8
law 14618
subst 14617 14609 14606 14619 14615
subst 14608 14609 14581 14616 14620
= 14604 193
refl 14603
law 14623
subst 14622 19 20 1791 14624
subst 14605 14606 14581 14621 14625
addS 18 1
law 14627
subst 14602 14603 14581 14626 14628
intro 14629
gen 14630
mp 14584 14600 14631
gen 14632
gen 14633
mp 24 14579 14634
intro 14635
= 13268 10474
imp 14 14637
all 14638
= 10532 2
ind 14
+ 0 5
= 1 14642
refl 2
law 14644
subst 14643 2 1 14050 14645
subst 14028 1 2 14646 10536
mp 14640 14641 14647
= 14219 1
s 13
= 1 10477
spec 11 1 1791
spec 10 5 14652
subst 14651 10474 14650 14653 10548
= 14219 193
refl 9
law 14656
subst 14655 8 13 1791 14657
subst 14649 14650 10474 14654 14658
subst 13283 9 10474 14659 14268
intro 14660
gen 14661
mp 14639 14648 14662
gen 14663
mp 16 14636 14664
intro 14665
+ 6 193
s 13268
= 14667 14668
imp 10 14669
all 14670
+ 193 0
= 14672 10533
ind 10
+ 6 0
= 14675 1
subst 13223 1 10532 14595 13245
add0 193
law 14678
subst 14676 193 10533 14677 14679
mp 14673 14674 14680
+ 168 6
= 14682 1
s 7
s 10480
= 14685 1
s 9
s 14219
= 14688 193
refl 14687
law 14690
subst 14689 9 13268 14613 14691
= 14685 193
refl 14684
law 14694
subst 14693 7 9 1791 14695
subst 14686 14687 14668 14692 14696
addS 6 1
law 14698
subst 14683 14684 14668 14697 14699
intro 14700
gen 14701
mp 14671 14681 14702
gen 14703
mp 12 14666 14704
intro 14705
+ 0 193
= 14707 193
imp 3 14708
all 14709
+ 0 0
= 14711 0
ind 3
mp 14712 14713 3228
+ 0 6
= 14715 1
s 2
s 14642
= 14718 193
refl 14717
law 14720
subst 14719 2 1 1791 14721
addS 0 1
law 14723
subst 14716 14717 193 14722 14724
intro 14725
gen 14726
mp 14710 14714 14727
mp 4 14706 14728"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 18
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 5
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
noncomputable def part8 := take Peanis.Theory.pa part7.rest 6
theorem result8 : part8.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part8.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 18 result1
    (link Peanis.Theory.pa target part1.rest 5 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 4 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 6 result8 bodyOk)))))))))
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((Nat.succ n1) + n2) = n0) → ((((((∀ n5 : Nat, ((((Nat.succ n0) + n5) = n1) → False)) → False) → (n3 = 0)) → ((((∀ n5 : Nat, (((n1 + n5) = n0) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((n1 + n5) = n0) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n0) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ n0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n0) * n10))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n1) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ n1) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n1) * n10))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n5) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n7 * n8) * n3) = n6) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n5 : Nat, ((((Nat.succ n0) + n5) = (Nat.succ n1)) → False)) → False) → (n4 = 0)) → ((((∀ n5 : Nat, ((((Nat.succ n1) + n5) = n0) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, ((((((Nat.succ n1) + n5) = n0) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n0) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ n0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n0) * n10))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ n1)) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n10))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n5) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n7 * n8) * n4) = n6) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ (Nat.succ n0)) + n5) = (Nat.succ n1)) → False)) → False) → ((n3 + n4) = 0)) → ((((∀ n5 : Nat, ((((Nat.succ n1) + n5) = (Nat.succ n0)) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, ((((((Nat.succ n1) + n5) = (Nat.succ n0)) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ n0)) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n10))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ n1)) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n10))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n5) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n7 * n8) * (n3 + n4)) = n6) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((((∀ n4 : Nat, ((((Nat.succ n0) + n4) = n1) → False)) → False) → (n2 = 0)) → ((((∀ n4 : Nat, (((n1 + n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((n1 + n4) = n0) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n0) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n1) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n1) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n6 * n7) * n2) = n5) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n4 : Nat, ((((Nat.succ n0) + n4) = n1) → False)) → False) → (n3 = 0)) → ((((∀ n4 : Nat, (((n1 + n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((n1 + n4) = n0) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n0) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n1) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n1) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n6 * n7) * n3) = n5) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (n2 = n3))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((((∀ n4 : Nat, ((((Nat.succ n0) + n4) = n1) → False)) → False) → (n2 = 0)) → ((((∀ n4 : Nat, (((n1 + n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((n1 + n4) = n0) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n0) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n1) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n1) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n6 * n7) * n2) = n5) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n4 : Nat, ((((Nat.succ n0) + n4) = (Nat.succ n1)) → False)) → False) → (n3 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, ((((((Nat.succ n1) + n4) = n0) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n0) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ n1)) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n9))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n6 * n7) * n3) = n5) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ n0)) + n4) = (Nat.succ n1)) → False)) → False) → ((n2 + n3) = 0)) → ((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ n0)) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, ((((((Nat.succ n1) + n4) = (Nat.succ n0)) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ n0)) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n9))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ n1)) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n9))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n6 * n7) * (n2 + n3)) = n5) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((Nat.succ n1) + n2) = n0) → ((((∃ n5 : Nat, (((Nat.succ n0) + n5) = n1)) → (n3 = 0)) ∧ ((∃ n5 : Nat, ((n1 + n5) = n0)) → (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (((n1 + n5) = n0) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n0)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ n0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n0) * n10))) + n6)))))))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n1)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ n1) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n1) * n10))) + n7)))))))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n5)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)))))))) ∧ (((n7 * n8) * n3) = n6))))))))))) → ((((∃ n5 : Nat, (((Nat.succ n0) + n5) = (Nat.succ n1))) → (n4 = 0)) ∧ ((∃ n5 : Nat, (((Nat.succ n1) + n5) = n0)) → (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, ((((Nat.succ n1) + n5) = n0) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n0)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ n0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n0) * n10))) + n6)))))))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ n1))) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n10))) + n7)))))))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n5)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)))))))) ∧ (((n7 * n8) * n4) = n6))))))))))) → (((∃ n5 : Nat, (((Nat.succ (Nat.succ n0)) + n5) = (Nat.succ n1))) → ((n3 + n4) = 0)) ∧ ((∃ n5 : Nat, (((Nat.succ n1) + n5) = (Nat.succ n0))) → (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, ((((Nat.succ n1) + n5) = (Nat.succ n0)) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ n0))) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n10))) + n6)))))))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ n1))) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n10))) + n7)))))))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n5)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)))))))) ∧ (((n7 * n8) * (n3 + n4)) = n6))))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((∃ n4 : Nat, (((Nat.succ n0) + n4) = n1)) → (n2 = 0)) ∧ ((∃ n4 : Nat, ((n1 + n4) = n0)) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (((n1 + n4) = n0) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n0)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n5)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n1)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n1) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n6)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)))))))) ∧ (((n6 * n7) * n2) = n5))))))))))) → ((((∃ n4 : Nat, (((Nat.succ n0) + n4) = n1)) → (n3 = 0)) ∧ ((∃ n4 : Nat, ((n1 + n4) = n0)) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (((n1 + n4) = n0) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n0)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n5)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n1)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n1) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n6)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)))))))) ∧ (((n6 * n7) * n3) = n5))))))))))) → (n2 = n3))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((∃ n4 : Nat, (((Nat.succ n0) + n4) = n1)) → (n2 = 0)) ∧ ((∃ n4 : Nat, ((n1 + n4) = n0)) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (((n1 + n4) = n0) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n0)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n5)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n1)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n1) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n6)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)))))))) ∧ (((n6 * n7) * n2) = n5))))))))))) → ((((∃ n4 : Nat, (((Nat.succ n0) + n4) = (Nat.succ n1))) → (n3 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = n0)) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, ((((Nat.succ n1) + n4) = n0) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n0)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n5)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ n1))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n9))) + n6)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)))))))) ∧ (((n6 * n7) * n3) = n5))))))))))) → (((∃ n4 : Nat, (((Nat.succ (Nat.succ n0)) + n4) = (Nat.succ n1))) → ((n2 + n3) = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ n0))) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ n0)) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ n0))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n9))) + n5)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ n1))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n9))) + n6)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)))))))) ∧ (((n6 * n7) * (n2 + n3)) = n5))))))))))))))))))) :=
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
