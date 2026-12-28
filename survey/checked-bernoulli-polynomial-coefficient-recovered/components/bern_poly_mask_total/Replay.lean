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
v n0
+ 1 2
v n1
* 1 4
s 5
= 3 6
bot
imp 7 8
all 9
imp 10 8
v n2
* 2 6
+ 13 0
= 12 14
imp 15 8
all 16
imp 17 8
imp 18 8
imp 11 19
imp 20 8
v n3
s 22
+ 23 2
v n4
s 25
* 26 4
s 27
= 24 28
imp 29 8
all 30
imp 31 8
* 2 28
+ 33 22
= 12 34
imp 35 8
all 36
imp 37 8
imp 38 8
imp 32 39
imp 40 8
s 4
+ 42 2
v n5
= 43 44
imp 45 8
all 46
imp 47 8
s 12
+ 49 2
* 23 25
s 51
= 50 52
imp 53 8
all 54
imp 55 8
* 2 52
+ 57 12
= 44 58
imp 59 8
all 60
imp 61 8
imp 62 8
imp 56 63
imp 64 8
v n7
= 12 66
s 44
v n12
* 68 69
s 70
= 50 71
imp 72 8
all 73
imp 74 8
v n13
* 2 71
+ 77 12
= 76 78
imp 79 8
all 80
imp 81 8
imp 82 8
imp 75 83
imp 84 8
v n11
s 86
+ 87 2
= 88 44
imp 89 8
all 90
imp 91 8
= 2 0
imp 92 93
+ 44 2
= 95 86
imp 96 8
all 97
imp 98 8
v n8
+ 100 22
v n14
= 101 102
s 1
+ 104 2
= 105 6
imp 106 8
all 107
imp 108 8
+ 13 1
= 12 110
imp 111 8
all 112
imp 113 8
imp 114 8
imp 109 115
imp 116 8
v n19
= 50 118
imp 119 8
all 120
imp 121 8
* 49 22
s 123
= 43 124
imp 125 8
all 126
imp 127 8
* 2 124
+ 129 4
= 25 130
imp 131 8
all 132
imp 133 8
imp 134 8
imp 128 135
imp 136 8
* 49 4
s 138
+ 139 2
s 49
* 141 22
s 142
= 140 143
imp 144 8
all 145
imp 146 8
* 2 143
+ 148 138
= 25 149
imp 150 8
all 151
imp 152 8
imp 153 8
imp 147 154
imp 155 8
imp 137 156
imp 122 157
all 158
all 159
+ 68 2
v n17
s 162
* 163 4
s 164
= 161 165
imp 166 8
all 167
imp 168 8
* 2 165
+ 170 44
= 12 171
imp 172 8
all 173
imp 174 8
imp 175 8
imp 169 176
imp 177 8
imp 178 8
imp 160 179
imp 180 8
imp 181 8
imp 117 182
imp 183 8
imp 184 8
all 185
imp 186 8
imp 187 8
all 188
imp 189 8
= 50 76
imp 191 8
all 192
imp 193 8
imp 194 157
all 195
all 196
+ 26 2
* 87 4
s 199
= 198 200
imp 201 8
all 202
imp 203 8
* 2 200
+ 205 25
= 12 206
imp 207 8
all 208
imp 209 8
imp 210 8
imp 204 211
imp 212 8
imp 213 8
imp 197 214
imp 215 8
imp 216 8
imp 117 217
imp 218 8
imp 219 8
all 220
imp 221 8
imp 222 8
all 223
imp 224 8
= 50 100
imp 226 8
all 227
imp 228 8
imp 229 157
all 230
all 231
v n6
s 233
* 234 4
s 235
= 24 236
imp 237 8
all 238
imp 239 8
* 2 236
+ 241 22
= 12 242
imp 243 8
all 244
imp 245 8
imp 246 8
imp 240 247
imp 248 8
imp 249 8
imp 232 250
imp 251 8
imp 252 8
imp 117 253
imp 254 8
imp 255 8
all 256
imp 257 8
imp 258 8
all 259
imp 260 8
* 4 2
* 262 25
= 263 12
imp 264 8
imp 261 265
imp 266 8
imp 267 8
imp 225 268
imp 269 8
imp 270 8
imp 190 271
imp 272 8
imp 273 8
imp 103 274
imp 275 8
imp 276 8
all 277
imp 278 8
imp 279 8
all 280
imp 281 8
imp 282 8
all 283
imp 284 8
imp 285 8
all 286
imp 287 8
imp 99 288
imp 289 8
imp 94 290
imp 291 8
= 12 262
imp 293 8
imp 292 294
imp 295 8
imp 296 8
imp 85 297
imp 298 8
imp 299 8
all 300
imp 301 8
imp 302 8
all 303
imp 304 8
imp 67 305
imp 67 8
imp 307 93
imp 308 8
imp 306 309
imp 310 8
+ 12 4
s 312
+ 313 2
s 23
* 315 25
s 316
= 314 317
imp 318 8
all 319
imp 320 8
* 2 317
+ 322 312
= 44 323
imp 324 8
all 325
imp 326 8
imp 327 8
imp 321 328
imp 329 8
imp 330 8
imp 311 331
imp 332 8
imp 333 8
imp 65 334
imp 335 8
imp 336 8
all 337
imp 338 8
imp 339 8
all 340
imp 341 8
imp 48 342
all 343
imp 344 8
imp 41 345
imp 346 8
imp 347 8
imp 21 348
imp 349 8
imp 350 8
all 351
imp 352 8
imp 353 8
all 354
imp 355 8
imp 356 8
all 357
imp 358 8
all 359
all 360
all 361
all 362
all 363"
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
+ 51 1
= 231 6
imp 232 89
all 233
imp 234 89
all 235
* 51 5
s 237
= 231 238
imp 239 89
all 240
imp 241 89
* 1 238
+ 243 0
= 17 244
imp 245 89
all 246
imp 247 89
imp 248 89
imp 242 249
imp 250 89
= 7 0
imp 252 89
all 253
imp 254 89
s 112
* 256 127
s 257
= 169 258
imp 259 89
all 260
imp 261 89
v n5
* 1 258
+ 264 17
= 263 265
imp 266 89
all 267
imp 268 89
imp 269 89
imp 262 270
imp 271 89
= 17 263
s 263
v n10
* 274 275
s 276
= 169 277
imp 278 89
all 279
imp 280 89
v n11
* 1 277
+ 283 17
= 282 284
imp 285 89
all 286
imp 287 89
imp 288 89
imp 281 289
imp 290 89
v n9
s 292
+ 293 1
= 294 263
imp 295 89
all 296
imp 297 89
imp 298 191
+ 263 1
= 300 292
imp 301 89
all 302
imp 303 89
v n8
+ 305 112
v n12
= 306 307
s 51
+ 309 1
= 310 238
imp 311 89
all 312
imp 313 89
+ 243 51
= 17 315
imp 316 89
all 317
imp 318 89
imp 319 89
imp 314 320
imp 321 89
v n17
= 169 323
imp 324 89
all 325
imp 326 89
* 168 112
s 328
= 7 329
imp 330 89
all 331
imp 332 89
* 1 329
+ 334 5
= 127 335
imp 336 89
all 337
imp 338 89
imp 339 89
imp 333 340
imp 341 89
* 168 5
s 343
+ 344 1
s 168
* 346 112
s 347
= 345 348
imp 349 89
all 350
imp 351 89
* 1 348
+ 353 343
= 127 354
imp 355 89
all 356
imp 357 89
imp 358 89
imp 352 359
imp 360 89
imp 342 361
imp 327 362
all 363
all 364
+ 274 1
v n15
s 367
* 368 5
s 369
= 366 370
imp 371 89
all 372
imp 373 89
* 1 370
+ 375 263
= 17 376
imp 377 89
all 378
imp 379 89
imp 380 89
imp 374 381
imp 382 89
imp 383 89
imp 365 384
imp 385 89
imp 386 89
imp 322 387
imp 388 89
imp 389 89
all 390
imp 391 89
imp 392 89
all 393
imp 394 89
v n13
= 169 396
imp 397 89
all 398
imp 399 89
imp 400 362
all 401
all 402
s 127
+ 404 1
s 282
* 406 5
s 407
= 405 408
imp 409 89
all 410
imp 411 89
* 1 408
+ 413 127
= 17 414
imp 415 89
all 416
imp 417 89
imp 418 89
imp 412 419
imp 420 89
imp 421 89
imp 403 422
imp 423 89
imp 424 89
imp 322 425
imp 426 89
imp 427 89
all 428
imp 429 89
imp 430 89
all 431
imp 432 89
= 169 305
imp 434 89
all 435
imp 436 89
imp 437 362
all 438
all 439
+ 256 1
v n6
s 442
* 443 5
s 444
= 441 445
imp 446 89
all 447
imp 448 89
* 1 445
+ 450 112
= 17 451
imp 452 89
all 453
imp 454 89
imp 455 89
imp 449 456
imp 457 89
imp 458 89
imp 440 459
imp 460 89
imp 461 89
imp 322 462
imp 463 89
imp 464 89
all 465
imp 466 89
imp 467 89
all 468
imp 469 89
* 59 127
= 471 17
imp 472 89
imp 470 473
imp 474 89
imp 475 89
imp 433 476
imp 477 89
imp 478 89
imp 395 479
imp 480 89
imp 481 89
imp 308 482
imp 483 89
imp 484 89
all 485
imp 486 89
imp 487 89
all 488
imp 489 89
imp 490 89
all 491
imp 492 89
imp 493 89
all 494
imp 495 89
imp 304 496
imp 497 89
imp 299 498
imp 499 89
= 17 59
imp 501 89
imp 500 502
imp 503 89
imp 504 89
imp 291 505
imp 506 89
imp 507 89
all 508
imp 509 89
imp 510 89
all 511
imp 512 89
imp 273 513
imp 273 89
imp 515 191
imp 516 89
imp 514 517
imp 518 89
s 18
+ 520 1
s 256
* 522 127
s 523
= 521 524
imp 525 89
all 526
imp 527 89
* 1 524
+ 529 18
= 263 530
imp 531 89
all 532
imp 533 89
imp 534 89
imp 528 535
imp 536 89
imp 537 89
imp 519 538
imp 539 89
imp 540 89
imp 272 541
imp 542 89
imp 543 89
all 544
imp 545 89
imp 546 89
all 547
imp 548 89
imp 255 549
all 550
imp 551 89
imp 251 552
imp 553 89
imp 554 89
imp 251 555
imp 556 89
imp 557 89
all 558
imp 559 89
imp 560 89
all 561
imp 562 89
all 563
all 564
all 565
all 566
= 7 256
imp 568 89
all 569
imp 570 89
* 256 1
+ 572 5
= 573 17
imp 574 89
all 575
imp 576 89
imp 577 89
imp 571 578
imp 579 89
imp 580 89
all 581
imp 582 89
all 583
all 584
* 329 1
+ 586 5
= 587 127
imp 588 89
all 589
imp 590 89
imp 591 89
imp 333 592
imp 593 89
imp 594 342
all 595
all 596
all 597
all 598
imp 342 89
all 600
imp 601 89
all 602
all 603
all 604
= 0 0
imp 186 606
+ 127 112
= 608 263
= 169 275
imp 610 89
all 611
imp 612 89
imp 613 362
all 614
all 615
s 305
* 617 5
s 618
= 366 619
imp 620 89
all 621
imp 622 89
* 1 619
+ 624 263
= 17 625
imp 626 89
all 627
imp 628 89
imp 629 89
imp 623 630
imp 631 89
imp 632 89
imp 616 633
imp 634 89
imp 635 89
imp 322 636
imp 637 89
imp 638 89
all 639
imp 640 89
imp 641 89
all 642
imp 643 89
= 169 292
imp 645 89
all 646
imp 647 89
imp 648 362
all 649
all 650
v n7
s 652
* 653 5
s 654
= 405 655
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
imp 322 672
imp 673 89
imp 674 89
all 675
imp 676 89
imp 677 89
all 678
imp 679 89
* 59 0
= 681 17
imp 682 89
imp 470 683
imp 684 89
imp 685 89
imp 680 686
imp 687 89
imp 688 89
imp 644 689
imp 690 89
imp 691 89
imp 609 692
imp 693 89
imp 694 89
all 695
imp 696 89
imp 697 89
all 698
imp 699 89
imp 700 89
all 701
imp 702 89
imp 703 89
all 704
imp 705 89
imp 204 706
imp 707 89
imp 607 708
imp 709 89
imp 186 710
all 711
all 712
= 169 0
imp 714 89
all 715
imp 716 89
imp 717 362
all 718
all 719
imp 322 89
imp 720 721
imp 722 89
imp 723 89
imp 322 724
imp 725 89
imp 726 89
all 727
imp 728 89
imp 729 89
all 730
imp 731 89
= 231 17
imp 733 89
all 734
imp 735 89
= 231 5
imp 737 89
all 738
imp 739 89
= 231 69
imp 741 89
all 742
imp 743 89
imp 740 744
imp 736 745
all 746
all 747
* 112 1
= 749 17
imp 750 89
all 751
imp 752 89
= 749 69
imp 754 89
all 755
imp 756 89
imp 753 757
all 758
all 759
all 760
imp 173 108
all 762
all 763
= 25 69
imp 765 89
all 766
imp 767 89
imp 740 768
all 769
all 770
= 8 112
imp 772 89
all 773
imp 774 89
= 59 17
imp 776 89
all 777
imp 778 89
imp 775 779
imp 740 780
all 781
imp 121 89
imp 782 783
imp 784 89
imp 785 89
imp 740 786
imp 787 89
imp 788 89
all 789
imp 790 89
all 791
all 792
imp 740 197
all 794
* 5 5
* 5 796
s 797
= 58 798
imp 799 89
all 800
imp 801 89
imp 740 802
all 803
* 112 17
* 805 59
* 148 70
= 806 807
all 808
all 809
all 810
all 811
= 231 127
imp 813 89
all 814
imp 815 89
= 8 127
imp 817 89
all 818
imp 819 89
= 59 263
imp 821 89
all 822
imp 823 89
imp 820 824
imp 740 825
all 826
= 25 112
imp 828 89
all 829
imp 830 89
= 7 17
imp 832 89
all 833
imp 834 89
* 168 263
s 836
* 837 5
* 256 263
s 839
* 840 1
s 841
= 838 842
imp 843 89
all 844
imp 845 89
imp 846 89
all 847
imp 848 89
imp 835 849
imp 831 850
imp 827 851
imp 816 852
all 853
all 854
all 855
all 856
s 70
* 5 858
+ 859 1
* 17 860
s 861
s 69
* 863 858
= 862 864
all 865
all 866
all 867
= 59 112
imp 869 89
all 870
imp 871 89
imp 204 872
imp 740 873
all 874
= 7 112
imp 876 89
all 877
imp 878 89
* 6 127
s 880
* 881 1
* 258 17
s 883
= 882 884
imp 885 89
all 886
imp 887 89
imp 879 888
all 889
imp 890 89
all 891
imp 892 89
imp 875 893
imp 736 894
all 895
all 896
s 572
+ 805 5
* 898 899
+ 17 900
* 1 899
+ 902 17
* 903 256
+ 904 5
= 901 905
all 906
all 907
all 908
all 909
* 258 1
= 911 5
imp 912 89
all 913
imp 914 89
+ 263 5
= 916 265
imp 917 89
all 918
imp 919 89
imp 920 89
imp 262 921
imp 922 89
imp 915 923
imp 272 924
all 925
all 926
all 927
all 928
all 929
= 231 112
imp 931 89
all 932
imp 933 89
= 59 127
imp 935 89
all 936
imp 937 89
imp 775 938
imp 740 939
all 940
= 5 265
imp 942 89
all 943
imp 944 89
imp 945 89
imp 262 946
imp 947 89
= 169 263
imp 949 89
all 950
imp 951 89
* 168 442
s 953
= 7 954
imp 955 89
all 956
imp 957 89
* 1 954
+ 959 5
= 652 960
imp 961 89
all 962
imp 963 89
imp 964 89
imp 958 965
imp 966 89
= 112 960
imp 968 89
all 969
imp 970 89
imp 971 89
imp 958 972
imp 973 89
imp 967 974
imp 952 975
all 976
all 977
imp 978 89
imp 948 979
imp 980 89
imp 981 89
all 982
imp 983 89
imp 775 984
imp 941 985
imp 934 986
all 987
all 988
all 989
all 990
imp 342 820
all 992
all 993
all 994
all 995
imp 200 835
all 997
all 998
= 405 274
imp 1000 89
all 1001
imp 1002 89
* 404 5
+ 1004 112
= 1005 263
* 404 1
+ 1007 17
= 1008 263
imp 1009 204
imp 1006 1010
imp 1003 1011
all 1012
all 1013
all 1014
all 1015
all 1016
all 1017
= 169 256
imp 1019 89
all 1020
imp 1021 89
+ 572 17
= 1023 127
imp 1024 89
all 1025
imp 1026 89
imp 1027 89
imp 1022 1028
imp 1029 89
= 573 127
imp 1031 89
all 1032
imp 1033 89
imp 1034 89
imp 571 1035
imp 1036 89
imp 1037 104
imp 1030 1038
all 1039
all 1040
all 1041
all 1042
imp 342 594
all 1044
all 1045
all 1046
all 1047
= 7 258
imp 1049 89
all 1050
imp 1051 89
+ 264 5
= 263 1053
imp 1054 89
all 1055
imp 1056 89
imp 1057 89
imp 1052 1058
imp 1059 89
imp 1060 104
imp 272 1061
all 1062
all 1063
all 1064
all 1065
all 1066
= 128 5
imp 1068 89
all 1069
imp 1070 89
* 168 127
s 1072
= 7 1073
imp 1074 89
all 1075
imp 1076 89
* 1 1073
+ 1078 5
= 112 1079
imp 1080 89
all 1081
imp 1082 89
imp 1083 89
imp 1077 1084
imp 1085 89
imp 967 1086
imp 952 1087
all 1088
all 1089
imp 1090 89
all 1091
imp 1092 89
imp 1071 1093
imp 782 1094
imp 740 1095
all 1096
all 1097
all 1098
all 1099
s 1004
= 441 1101
imp 1102 89
all 1103
imp 1104 89
* 1 1101
+ 1106 112
= 17 1107
imp 1108 89
all 1109
imp 1110 89
imp 1111 89
imp 1105 1112
imp 1113 89
= 169 442
imp 1115 89
all 1116
imp 1117 89
* 168 652
s 1119
= 7 1120
imp 1121 89
all 1122
imp 1123 89
* 1 1120
+ 1125 5
= 305 1126
imp 1127 89
all 1128
imp 1129 89
imp 1130 89
imp 1124 1131
imp 1132 89
imp 1133 342
imp 1118 1134
all 1135
all 1136
imp 1137 89
imp 1114 1138
imp 1139 89
imp 1140 89
all 1141
imp 1142 89
imp 1143 89
all 1144
imp 1145 89
all 1146
all 1147
all 1148
all 1149
* 168 305
s 1151
= 7 1152
imp 1153 89
all 1154
imp 1155 89
* 1 1152
+ 1157 5
= 292 1158
imp 1159 89
all 1160
imp 1161 89
imp 1162 89
imp 1156 1163
imp 1164 89
imp 1165 967
imp 952 1166
all 1167
all 1168
= 169 112
imp 1170 89
all 1171
imp 1172 89
= 263 1079
imp 1174 89
all 1175
imp 1176 89
imp 1177 89
imp 1077 1178
imp 1179 89
imp 1180 967
imp 1173 1181
imp 1169 1182
all 1183
all 1184
all 1185
all 1186
all 1187
all 1188
all 1189
imp 1118 362
all 1191
all 1192
imp 1114 89
imp 1193 1194
imp 1195 89
imp 1196 89
imp 322 1197
imp 1198 89
imp 1199 89
all 1200
imp 1201 89
imp 1202 89
all 1203
imp 1204 89
= 169 443
imp 1206 89
all 1207
imp 1208 89
imp 1209 362
all 1210
all 1211
* 404 112
s 1213
+ 1214 1
s 404
* 1216 5
s 1217
= 1215 1218
imp 1219 89
all 1220
imp 1221 89
* 1 1218
+ 1223 1213
= 17 1224
imp 1225 89
all 1226
imp 1227 89
imp 1228 89
imp 1222 1229
imp 1230 89
imp 1231 89
imp 1212 1232
imp 1233 89
imp 1234 89
imp 322 1235
imp 1236 89
imp 1237 89
all 1238
imp 1239 89
imp 1240 89
all 1241
imp 1242 89
imp 1205 1243
all 1244
all 1245
imp 1205 89
all 1247
imp 1248 89
all 1249
+ 263 112
= 1251 442
= 169 282
imp 1253 89
all 1254
imp 1255 89
imp 1256 362
all 1257
all 1258
* 293 5
s 1260
= 366 1261
imp 1262 89
all 1263
imp 1264 89
* 1 1261
+ 1266 263
= 17 1267
imp 1268 89
all 1269
imp 1270 89
imp 1271 89
imp 1265 1272
imp 1273 89
imp 1274 89
imp 1259 1275
imp 1276 89
imp 1277 89
imp 322 1278
imp 1279 89
imp 1280 89
all 1281
imp 1282 89
imp 1283 89
all 1284
imp 1285 89
= 405 619
imp 1287 89
all 1288
imp 1289 89
+ 624 127
= 17 1291
imp 1292 89
all 1293
imp 1294 89
imp 1295 89
imp 1290 1296
imp 1297 89
imp 1298 89
imp 616 1299
imp 1300 89
imp 1301 89
imp 322 1302
imp 1303 89
imp 1304 89
all 1305
imp 1306 89
imp 1307 89
all 1308
imp 1309 89
+ 653 1
= 1311 442
imp 1312 89
all 1313
imp 1314 89
= 127 0
imp 1315 1316
+ 442 1
= 1318 652
imp 1319 89
all 1320
imp 1321 89
+ 292 112
= 1323 275
= 169 367
imp 1325 89
all 1326
imp 1327 89
imp 1328 362
all 1329
all 1330
s 396
* 1332 5
s 1333
= 366 1334
imp 1335 89
all 1336
imp 1337 89
* 1 1334
+ 1339 263
= 17 1340
imp 1341 89
all 1342
imp 1343 89
imp 1344 89
imp 1338 1345
imp 1346 89
imp 1347 89
imp 1331 1348
imp 1349 89
imp 1350 89
imp 322 1351
imp 1352 89
imp 1353 89
all 1354
imp 1355 89
imp 1356 89
all 1357
imp 1358 89
v n14
= 169 1360
imp 1361 89
all 1362
imp 1363 89
imp 1364 362
all 1365
all 1366
s 307
* 1368 5
s 1369
= 405 1370
imp 1371 89
all 1372
imp 1373 89
* 1 1370
+ 1375 127
= 17 1376
imp 1377 89
all 1378
imp 1379 89
imp 1380 89
imp 1374 1381
imp 1382 89
imp 1383 89
imp 1367 1384
imp 1385 89
imp 1386 89
imp 322 1387
imp 1388 89
imp 1389 89
all 1390
imp 1391 89
imp 1392 89
all 1393
imp 1394 89
* 59 305
= 1396 17
imp 1397 89
imp 470 1398
imp 1399 89
imp 1400 89
imp 1395 1401
imp 1402 89
imp 1403 89
imp 1359 1404
imp 1405 89
imp 1406 89
imp 1324 1407
imp 1408 89
imp 1409 89
all 1410
imp 1411 89
imp 1412 89
all 1413
imp 1414 89
imp 1415 89
all 1416
imp 1417 89
imp 1418 89
all 1419
imp 1420 89
imp 1322 1421
imp 1422 89
imp 1317 1423
imp 1424 89
imp 472 1425
imp 470 1426
imp 1310 1427
imp 1286 1428
imp 1252 1429
all 1430
all 1431
all 1432
all 1433
all 1434
all 1435
all 1436
= 51 0
imp 255 1438
+ 0 112
= 1440 127
= 366 655
imp 1442 89
all 1443
imp 1444 89
+ 660 263
= 17 1446
imp 1447 89
all 1448
imp 1449 89
imp 1450 89
imp 1445 1451
imp 1452 89
imp 1453 89
imp 651 1454
imp 1455 89
imp 1456 89
imp 322 1457
imp 1458 89
imp 1459 89
all 1460
imp 1461 89
imp 1462 89
all 1463
imp 1464 89
= 405 238
imp 1466 89
all 1467
imp 1468 89
+ 243 127
= 17 1470
imp 1471 89
all 1472
imp 1473 89
imp 1474 89
imp 1469 1475
imp 1476 89
imp 1477 89
imp 720 1478
imp 1479 89
imp 1480 89
imp 322 1481
imp 1482 89
imp 1483 89
all 1484
imp 1485 89
imp 1486 89
all 1487
imp 1488 89
* 59 51
= 1490 17
imp 1491 89
imp 470 1492
imp 1493 89
imp 1494 89
imp 1489 1495
imp 1496 89
imp 1497 89
imp 1465 1498
imp 1499 89
imp 1500 89
imp 1441 1501
imp 1502 89
imp 1503 89
all 1504
imp 1505 89
imp 1506 89
all 1507
imp 1508 89
imp 1509 89
all 1510
imp 1511 89
imp 1512 89
all 1513
imp 1514 89
imp 97 1515
imp 1516 89
imp 1439 1517
imp 1518 89
all 1519
imp 186 89
imp 1521 204
all 1522
all 1523
= 441 238
imp 1525 89
all 1526
imp 1527 89
+ 243 112
= 17 1529
imp 1530 89
all 1531
imp 1532 89
imp 1533 89
imp 1528 1534
imp 1535 89
imp 1536 89
imp 720 1537
imp 1538 89
imp 1539 89
imp 322 1540
imp 1541 89
imp 1542 89
all 1543
imp 1544 89
imp 1545 89
all 1546
imp 1547 89
= 1 51
imp 1548 1549
all 1550
= 441 1218
imp 1552 89
all 1553
imp 1554 89
+ 1223 112
= 17 1556
imp 1557 89
all 1558
imp 1559 89
imp 1560 89
imp 1555 1561
imp 1562 89
imp 1563 89
imp 1212 1564
imp 1565 89
imp 1566 89
imp 322 1567
imp 1568 89
imp 1569 89
all 1570
imp 1571 89
imp 1572 89
all 1573
imp 1574 89
= 169 652
imp 1576 89
all 1577
imp 1578 89
imp 1579 362
all 1580
all 1581
* 274 5
s 1583
= 441 1584
imp 1585 89
all 1586
imp 1587 89
* 1 1584
+ 1589 112
= 17 1590
imp 1591 89
all 1592
imp 1593 89
imp 1594 89
imp 1588 1595
imp 1596 89
imp 1597 89
imp 1582 1598
imp 1599 89
imp 1600 89
imp 322 1601
imp 1602 89
imp 1603 89
all 1604
imp 1605 89
imp 1606 89
all 1607
imp 1608 89
* 168 1
= 5 1610
imp 1611 89
imp 1609 1612
imp 1613 89
imp 1614 89
all 1615
imp 1616 89
imp 1575 1617
all 1618
all 1619
= 405 1584
imp 1621 89
all 1622
imp 1623 89
+ 1589 127
= 17 1625
imp 1626 89
all 1627
imp 1628 89
imp 1629 89
imp 1624 1630
imp 1631 89
imp 1632 89
imp 1582 1633
imp 1634 89
imp 1635 89
imp 322 1636
imp 1637 89
imp 1638 89
all 1639
imp 1640 89
imp 1641 89
all 1642
imp 1643 89
imp 1609 104
imp 1644 1645
all 1646
all 1647
all 1648
imp 470 472
imp 1310 1650
imp 1286 1651
imp 1252 1652
imp 1425 1653
all 1654
all 1655
all 1656
all 1657
all 1658
all 1659
all 1660
+ 256 17
= 1662 127
= 366 127
imp 1664 89
all 1665
imp 1666 89
= 5 0
imp 1667 1668
= 128 263
imp 1670 89
all 1671
imp 1672 89
+ 652 112
= 1674 305
= 366 408
imp 1676 89
all 1677
imp 1678 89
+ 413 263
= 17 1680
imp 1681 89
all 1682
imp 1683 89
imp 1684 89
imp 1679 1685
imp 1686 89
imp 1687 89
imp 403 1688
imp 1689 89
imp 1690 89
imp 322 1691
imp 1692 89
imp 1693 89
all 1694
imp 1695 89
imp 1696 89
all 1697
imp 1698 89
= 169 307
imp 1700 89
all 1701
imp 1702 89
imp 1703 362
all 1704
all 1705
s 275
* 1707 5
s 1708
= 405 1709
imp 1710 89
all 1711
imp 1712 89
* 1 1709
+ 1714 127
= 17 1715
imp 1716 89
all 1717
imp 1718 89
imp 1719 89
imp 1713 1720
imp 1721 89
imp 1722 89
imp 1706 1723
imp 1724 89
imp 1725 89
imp 322 1726
imp 1727 89
imp 1728 89
all 1729
imp 1730 89
imp 1731 89
all 1732
imp 1733 89
* 59 263
= 1735 17
imp 1736 89
imp 470 1737
imp 1738 89
imp 1739 89
imp 1734 1740
imp 1741 89
imp 1742 89
imp 1699 1743
imp 1744 89
imp 1745 89
imp 1675 1746
imp 1747 89
imp 1748 89
all 1749
imp 1750 89
imp 1751 89
all 1752
imp 1753 89
imp 1754 89
all 1755
imp 1756 89
imp 1757 89
all 1758
imp 1759 89
imp 1673 1760
imp 1761 89
imp 1669 1762
imp 1763 89
= 366 404
imp 1765 89
all 1766
imp 1767 89
imp 1768 191
= 405 263
imp 1770 89
all 1771
imp 1772 89
+ 653 112
= 1774 305
= 169 1368
imp 1776 89
all 1777
imp 1778 89
imp 1779 362
all 1780
all 1781
s 1707
* 1783 5
s 1784
= 405 1785
imp 1786 89
all 1787
imp 1788 89
* 1 1785
+ 1790 127
= 17 1791
imp 1792 89
all 1793
imp 1794 89
imp 1795 89
imp 1789 1796
imp 1797 89
imp 1798 89
imp 1782 1799
imp 1800 89
imp 1801 89
imp 322 1802
imp 1803 89
imp 1804 89
all 1805
imp 1806 89
imp 1807 89
all 1808
imp 1809 89
imp 1810 476
imp 1811 89
imp 1812 89
imp 1699 1813
imp 1814 89
imp 1815 89
imp 1775 1816
imp 1817 89
imp 1818 89
all 1819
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
imp 1773 1830
imp 1831 89
imp 1769 1832
imp 1833 89
s 274
+ 1835 1
= 1836 404
imp 1837 89
all 1838
imp 1839 89
imp 1840 216
= 1774 617
= 169 1332
imp 1843 89
all 1844
imp 1845 89
imp 1846 362
all 1847
all 1848
s 406
* 1850 5
s 1851
= 366 1852
imp 1853 89
all 1854
imp 1855 89
* 1 1852
+ 1857 263
= 17 1858
imp 1859 89
all 1860
imp 1861 89
imp 1862 89
imp 1856 1863
imp 1864 89
imp 1865 89
imp 1849 1866
imp 1867 89
imp 1868 89
imp 322 1869
imp 1870 89
imp 1871 89
all 1872
imp 1873 89
imp 1874 89
all 1875
imp 1876 89
+ 263 127
* 59 1878
= 1879 17
imp 1880 89
imp 470 1881
imp 1882 89
imp 1883 89
imp 1810 1884
imp 1885 89
imp 1886 89
imp 1877 1887
imp 1888 89
imp 1889 89
imp 1842 1890
imp 1891 89
imp 1892 89
all 1893
imp 1894 89
imp 1895 89
all 1896
imp 1897 89
imp 1898 89
all 1899
imp 1900 89
imp 1901 89
all 1902
imp 1903 89
imp 1003 1904
imp 1905 89
imp 1841 1906
imp 1907 89
imp 1834 1908
imp 1764 1909
imp 1663 1910
all 1911
all 1912
all 1913
all 1914
all 1915
imp 1205 740
all 1917
all 1918
= 441 17
imp 1920 89
all 1921
imp 1922 89
imp 1923 191
imp 1310 476
imp 1925 89
imp 1926 89
imp 1286 1927
imp 1928 89
imp 1929 89
imp 1252 1930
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
imp 831 1944
imp 1945 89
imp 1924 1946
imp 1947 89
imp 1948 191
imp 1923 1949
all 1950
all 1951
all 1952
= 405 112
imp 1954 89
all 1955
imp 1956 89
imp 1957 1668
= 113 127
imp 1959 89
all 1960
imp 1961 89
+ 442 112
= 1963 652
= 366 1709
imp 1965 89
all 1966
imp 1967 89
+ 1714 263
= 17 1969
imp 1970 89
all 1971
imp 1972 89
imp 1973 89
imp 1968 1974
imp 1975 89
imp 1976 89
imp 1706 1977
imp 1978 89
imp 1979 89
imp 322 1980
imp 1981 89
imp 1982 89
all 1983
imp 1984 89
imp 1985 89
all 1986
imp 1987 89
= 405 1261
imp 1989 89
all 1990
imp 1991 89
+ 1266 127
= 17 1993
imp 1994 89
all 1995
imp 1996 89
imp 1997 89
imp 1992 1998
imp 1999 89
imp 2000 89
imp 1259 2001
imp 2002 89
imp 2003 89
imp 322 2004
imp 2005 89
imp 2006 89
all 2007
imp 2008 89
imp 2009 89
all 2010
imp 2011 89
imp 2012 1740
imp 2013 89
imp 2014 89
imp 1988 2015
imp 2016 89
imp 2017 89
imp 1964 2018
imp 2019 89
imp 2020 89
all 2021
imp 2022 89
imp 2023 89
all 2024
imp 2025 89
imp 2026 89
all 2027
imp 2028 89
imp 2029 89
all 2030
imp 2031 89
imp 1962 2032
imp 2033 89
imp 1958 2034
imp 2035 89
imp 1957 191
imp 2012 476
imp 2038 89
imp 2039 89
imp 1988 2040
imp 2041 89
imp 2042 89
imp 1964 2043
imp 2044 89
imp 2045 89
all 2046
imp 2047 89
imp 2048 89
all 2049
imp 2050 89
imp 2051 89
all 2052
imp 2053 89
imp 2054 89
all 2055
imp 2056 89
imp 1962 2057
imp 2058 89
imp 2037 2059
imp 2060 89
imp 2061 104
imp 2036 2062
all 2063
all 2064
all 2065
all 2066
imp 180 1438
= 608 127
imp 680 1495
imp 2070 89
imp 2071 89
imp 1465 2072
imp 2073 89
imp 2074 89
imp 2069 2075
imp 2076 89
imp 2077 89
all 2078
imp 2079 89
imp 2080 89
all 2081
imp 2082 89
imp 2083 89
all 2084
imp 2085 89
imp 2086 89
all 2087
imp 2088 89
imp 92 2089
imp 2090 89
imp 2068 2091
imp 2092 89
all 2093
= 405 256
imp 2095 89
all 2096
imp 2097 89
imp 2098 191
= 441 127
imp 2100 89
all 2101
imp 2102 89
+ 443 112
= 2104 652
= 169 406
imp 2106 89
all 2107
imp 2108 89
imp 2109 362
all 2110
all 2111
s 293
* 2113 5
s 2114
= 405 2115
imp 2116 89
all 2117
imp 2118 89
* 1 2115
+ 2120 127
= 17 2121
imp 2122 89
all 2123
imp 2124 89
imp 2125 89
imp 2119 2126
imp 2127 89
imp 2128 89
imp 2112 2129
imp 2130 89
imp 2131 89
imp 322 2132
imp 2133 89
imp 2134 89
all 2135
imp 2136 89
imp 2137 89
all 2138
imp 2139 89
imp 2140 476
imp 2141 89
imp 2142 89
imp 1988 2143
imp 2144 89
imp 2145 89
imp 2105 2146
imp 2147 89
imp 2148 89
all 2149
imp 2150 89
imp 2151 89
all 2152
imp 2153 89
imp 2154 89
all 2155
imp 2156 89
imp 2157 89
all 2158
imp 2159 89
imp 2103 2160
imp 2161 89
imp 2099 2162
imp 2163 89
+ 1216 1
= 2165 256
imp 2166 89
all 2167
imp 2168 89
imp 2169 216
= 441 404
imp 2171 89
all 2172
imp 2173 89
= 2104 653
= 366 1785
imp 2176 89
all 2177
imp 2178 89
+ 1790 263
= 17 2180
imp 2181 89
all 2182
imp 2183 89
imp 2184 89
imp 2179 2185
imp 2186 89
imp 2187 89
imp 1782 2188
imp 2189 89
imp 2190 89
imp 322 2191
imp 2192 89
imp 2193 89
all 2194
imp 2195 89
imp 2196 89
all 2197
imp 2198 89
imp 2140 1884
imp 2200 89
imp 2201 89
imp 2199 2202
imp 2203 89
imp 2204 89
imp 2175 2205
imp 2206 89
imp 2207 89
all 2208
imp 2209 89
imp 2210 89
all 2211
imp 2212 89
imp 2213 89
all 2214
imp 2215 89
imp 2216 89
all 2217
imp 2218 89
imp 2174 2219
imp 2220 89
imp 2170 2221
imp 2222 89
imp 2164 2223
imp 2036 2224
all 2225
all 2226
all 2227
all 2228
imp 1948 89
all 2230
imp 2231 89
all 2232
all 2233
* 404 442
s 2235
= 169 2236
imp 2237 89
all 2238
imp 2239 89
* 1 2236
+ 2241 17
= 652 2242
imp 2243 89
all 2244
imp 2245 89
imp 2246 89
imp 2240 2247
imp 2248 89
imp 1667 191
imp 1734 476
imp 2251 89
imp 2252 89
imp 1699 2253
imp 2254 89
imp 2255 89
imp 1675 2256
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
imp 1673 2270
imp 2271 89
imp 2250 2272
imp 2273 89
imp 2274 502
imp 2275 89
imp 2276 89
imp 2249 2277
imp 2278 89
imp 2279 89
all 2280
imp 2281 89
imp 2282 89
all 2283
imp 2284 89
imp 2285 89
all 2286
imp 2287 89
all 2288
all 2289
all 2290
all 2291
= 5 17
* 404 652
s 2294
= 169 2295
imp 2296 89
all 2297
imp 2298 89
* 1 2295
+ 2300 17
= 305 2301
imp 2302 89
all 2303
imp 2304 89
imp 2305 89
imp 2299 2306
imp 2307 89
+ 443 1
= 2309 127
imp 2310 89
all 2311
imp 2312 89
imp 2313 191
= 128 442
imp 2315 89
all 2316
imp 2317 89
= 1674 292
= 366 1370
imp 2320 89
all 2321
imp 2322 89
+ 1375 263
= 17 2324
imp 2325 89
all 2326
imp 2327 89
imp 2328 89
imp 2323 2329
imp 2330 89
imp 2331 89
imp 1367 2332
imp 2333 89
imp 2334 89
imp 322 2335
imp 2336 89
imp 2337 89
all 2338
imp 2339 89
imp 2340 89
all 2341
imp 2342 89
imp 2343 2253
imp 2344 89
imp 2345 89
imp 2319 2346
imp 2347 89
imp 2348 89
all 2349
imp 2350 89
imp 2351 89
all 2352
imp 2353 89
imp 2354 89
all 2355
imp 2356 89
imp 2357 89
all 2358
imp 2359 89
imp 2318 2360
imp 2361 89
imp 2314 2362
imp 2363 89
imp 2364 502
imp 2365 89
imp 2366 89
imp 2308 2367
imp 2368 89
imp 2369 89
all 2370
imp 2371 89
imp 2372 89
all 2373
imp 2374 89
imp 2293 2375
imp 2293 89
imp 2377 191
imp 2378 89
imp 2376 2379
imp 2380 89
imp 2381 89
all 2382
imp 2383 89
all 2384
all 2385
all 2386
all 2387
all 2388
= 7 442
imp 2390 89
all 2391
imp 2392 89
= 17 305
* 274 396
s 2395
= 169 2396
imp 2397 89
all 2398
imp 2399 89
* 1 2396
+ 2401 17
= 1360 2402
imp 2403 89
all 2404
imp 2405 89
imp 2406 89
imp 2400 2407
imp 2408 89
+ 1368 1
= 2410 263
imp 2411 89
all 2412
imp 2413 89
imp 2414 191
= 300 307
imp 2416 89
all 2417
imp 2418 89
= 306 367
v n20
= 169 2421
imp 2422 89
all 2423
imp 2424 89
imp 2425 362
all 2426
all 2427
v n18
s 2429
* 2430 5
s 2431
= 366 2432
imp 2433 89
all 2434
imp 2435 89
* 1 2432
+ 2437 263
= 17 2438
imp 2439 89
all 2440
imp 2441 89
imp 2442 89
imp 2436 2443
imp 2444 89
imp 2445 89
imp 2428 2446
imp 2447 89
imp 2448 89
imp 322 2449
imp 2450 89
imp 2451 89
all 2452
imp 2453 89
imp 2454 89
all 2455
imp 2456 89
imp 2457 479
imp 2458 89
imp 2459 89
imp 2420 2460
imp 2461 89
imp 2462 89
all 2463
imp 2464 89
imp 2465 89
all 2466
imp 2467 89
imp 2468 89
all 2469
imp 2470 89
imp 2471 89
all 2472
imp 2473 89
imp 2419 2474
imp 2475 89
imp 2415 2476
imp 2477 89
imp 2478 502
imp 2479 89
imp 2480 89
imp 2409 2481
imp 2482 89
imp 2483 89
all 2484
imp 2485 89
imp 2486 89
all 2487
imp 2488 89
imp 2394 2489
imp 2394 89
imp 2491 191
imp 2492 89
imp 2490 2493
imp 2494 89
imp 2495 538
imp 2496 89
imp 2497 89
imp 272 2498
imp 2499 89
imp 2500 89
all 2501
imp 2502 89
imp 2503 89
all 2504
imp 2505 89
imp 2393 2506
all 2507
imp 2508 89
imp 1632 2509
imp 2510 89
imp 2511 89
imp 251 2512
imp 2513 89
imp 2514 89
all 2515
imp 2516 89
imp 2517 89
all 2518
imp 2519 89
= 17 112
* 274 305
s 2522
= 169 2523
imp 2524 89
all 2525
imp 2526 89
* 1 2523
+ 2528 17
= 292 2529
imp 2530 89
all 2531
imp 2532 89
imp 2533 89
imp 2527 2534
imp 2535 89
= 1311 263
imp 2537 89
all 2538
imp 2539 89
imp 2540 191
= 300 652
imp 2542 89
all 2543
imp 2544 89
= 306 275
imp 1359 479
imp 2547 89
imp 2548 89
imp 2546 2549
imp 2550 89
imp 2551 89
all 2552
imp 2553 89
imp 2554 89
all 2555
imp 2556 89
imp 2557 89
all 2558
imp 2559 89
imp 2560 89
all 2561
imp 2562 89
imp 2545 2563
imp 2564 89
imp 2541 2565
imp 2566 89
imp 2567 502
imp 2568 89
imp 2569 89
imp 2536 2570
imp 2571 89
imp 2572 89
all 2573
imp 2574 89
imp 2575 89
all 2576
imp 2577 89
imp 2521 2578
imp 2521 89
imp 2580 191
imp 2581 89
imp 2579 2582
imp 2583 89
s 608
+ 2585 1
* 1835 5
s 2587
= 2586 2588
imp 2589 89
all 2590
imp 2591 89
* 1 2588
+ 2593 608
= 17 2594
imp 2595 89
all 2596
imp 2597 89
imp 2598 89
imp 2592 2599
imp 2600 89
= 7 443
imp 2602 89
all 2603
imp 2604 89
imp 2605 2506
all 2606
imp 2607 89
imp 2601 2608
imp 2609 89
imp 2610 89
imp 251 2611
imp 2612 89
imp 2613 89
all 2614
imp 2615 89
imp 2616 89
all 2617
imp 2618 89
imp 2584 2619
imp 2520 2620
all 2621
all 2622
all 2623
all 2624
all 2625
all 2626
all 2627
= 7 263
imp 2629 89
all 2630
imp 2631 89
= 17 652
* 274 307
s 2634
= 169 2635
imp 2636 89
all 2637
imp 2638 89
* 1 2635
+ 2640 17
= 396 2641
imp 2642 89
all 2643
imp 2644 89
imp 2645 89
imp 2639 2646
imp 2647 89
+ 406 1
= 2649 263
imp 2650 89
all 2651
imp 2652 89
imp 2653 191
= 300 282
imp 2655 89
all 2656
imp 2657 89
= 306 1360
v n19
= 169 2660
imp 2661 89
all 2662
imp 2663 89
imp 2664 362
all 2665
all 2666
s 323
* 2668 5
s 2669
= 366 2670
imp 2671 89
all 2672
imp 2673 89
* 1 2670
+ 2675 263
= 17 2676
imp 2677 89
all 2678
imp 2679 89
imp 2680 89
imp 2674 2681
imp 2682 89
imp 2683 89
imp 2667 2684
imp 2685 89
imp 2686 89
imp 322 2687
imp 2688 89
imp 2689 89
all 2690
imp 2691 89
imp 2692 89
all 2693
imp 2694 89
imp 2695 479
imp 2696 89
imp 2697 89
imp 2659 2698
imp 2699 89
imp 2700 89
all 2701
imp 2702 89
imp 2703 89
all 2704
imp 2705 89
imp 2706 89
all 2707
imp 2708 89
imp 2709 89
all 2710
imp 2711 89
imp 2658 2712
imp 2713 89
imp 2654 2714
imp 2715 89
imp 2716 502
imp 2717 89
imp 2718 89
imp 2648 2719
imp 2720 89
imp 2721 89
all 2722
imp 2723 89
imp 2724 89
all 2725
imp 2726 89
imp 2633 2727
imp 2633 89
imp 2729 191
imp 2730 89
imp 2728 2731
imp 2732 89
imp 2733 538
imp 2734 89
imp 2735 89
imp 272 2736
imp 2737 89
imp 2738 89
all 2739
imp 2740 89
imp 2741 89
all 2742
imp 2743 89
imp 2632 2744
all 2745
imp 2746 89
imp 1114 2747
imp 2748 89
imp 2749 89
imp 251 2750
imp 2751 89
imp 2752 89
all 2753
imp 2754 89
imp 2755 89
all 2756
imp 2757 89
imp 2758 89
all 2759
imp 2760 89
= 7 274
imp 2762 89
all 2763
imp 2764 89
imp 2765 2744
all 2766
imp 2767 89
imp 1563 2768
imp 2769 89
imp 2770 89
imp 251 2771
imp 2772 89
imp 2773 89
all 2774
imp 2775 89
imp 2776 89
all 2777
imp 2778 89
imp 2779 89
all 2780
imp 2781 89
imp 2761 2782
all 2783
= 17 442
* 274 282
s 2786
= 169 2787
imp 2788 89
all 2789
imp 2790 89
* 1 2787
+ 2792 17
= 307 2793
imp 2794 89
all 2795
imp 2796 89
imp 2797 89
imp 2791 2798
imp 2799 89
+ 1707 1
= 2801 263
imp 2802 89
all 2803
imp 2804 89
imp 2805 191
= 300 275
imp 2807 89
all 2808
imp 2809 89
= 306 396
= 169 2429
imp 2812 89
all 2813
imp 2814 89
imp 2815 362
all 2816
all 2817
v n16
s 2819
* 2820 5
s 2821
= 366 2822
imp 2823 89
all 2824
imp 2825 89
* 1 2822
+ 2827 263
= 17 2828
imp 2829 89
all 2830
imp 2831 89
imp 2832 89
imp 2826 2833
imp 2834 89
imp 2835 89
imp 2818 2836
imp 2837 89
imp 2838 89
imp 322 2839
imp 2840 89
imp 2841 89
all 2842
imp 2843 89
imp 2844 89
all 2845
imp 2846 89
imp 2847 479
imp 2848 89
imp 2849 89
imp 2811 2850
imp 2851 89
imp 2852 89
all 2853
imp 2854 89
imp 2855 89
all 2856
imp 2857 89
imp 2858 89
all 2859
imp 2860 89
imp 2861 89
all 2862
imp 2863 89
imp 2810 2864
imp 2865 89
imp 2806 2866
imp 2867 89
imp 2868 502
imp 2869 89
imp 2870 89
imp 2800 2871
imp 2872 89
imp 2873 89
all 2874
imp 2875 89
imp 2876 89
all 2877
imp 2878 89
imp 2785 2879
imp 2785 89
imp 2881 191
imp 2882 89
imp 2880 2883
imp 2884 89
imp 2885 538
imp 2886 89
imp 2887 89
imp 272 2888
imp 2889 89
imp 2890 89
all 2891
imp 2892 89
imp 2893 89
all 2894
imp 2895 89
imp 255 2896
all 2897
imp 2898 89
imp 1536 2899
imp 2900 89
imp 2901 89
imp 251 2902
imp 2903 89
imp 2904 89
all 2905
imp 2906 89
imp 2907 89
all 2908
imp 2909 89
imp 2910 89
all 2911
imp 2912 89
ind 2761
hyp
spec 2911 0 2915
imp 273 2879
imp 2917 517
imp 2918 89
imp 2919 538
imp 2920 89
imp 2921 89
imp 272 2922
imp 2923 89
imp 2924 89
all 2925
imp 2926 89
imp 2927 89
all 2928
imp 2929 89
imp 255 2930
all 2931
imp 2932 89
imp 251 2933
imp 2934 89
imp 2935 89
imp 251 2936
imp 2937 89
imp 2938 89
all 2939
imp 2940 89
imp 2941 89
all 2942
imp 2943 89
imp 2648 505
imp 2945 89
imp 2946 89
all 2947
imp 2948 89
imp 2949 89
all 2950
imp 2951 89
imp 273 2952
imp 2953 517
imp 2954 89
imp 2955 538
imp 2956 89
imp 2957 89
imp 272 2958
imp 2959 89
imp 2960 89
all 2961
imp 2962 89
imp 2963 89
all 2964
imp 2965 89
imp 255 2966
all 2967
imp 2968 89
imp 251 2969
imp 2970 89
imp 2971 89
imp 251 2972
imp 2973 89
imp 2974 89
all 2975
imp 2976 89
imp 2977 89
all 2978
imp 2979 89
all 2980
= 1360 284
imp 2982 89
all 2983
imp 2984 89
imp 2985 89
imp 281 2986
imp 2987 89
imp 2988 505
imp 2989 89
imp 2990 89
all 2991
imp 2992 89
imp 2993 89
all 2994
imp 2995 89
imp 273 2996
imp 2997 517
imp 2998 89
imp 2999 538
imp 3000 89
imp 3001 89
imp 272 3002
imp 3003 89
imp 3004 89
all 3005
imp 3006 89
imp 3007 89
all 3008
imp 3009 89
imp 255 3010
all 3011
imp 3012 89
imp 251 3013
imp 3014 89
imp 3015 89
imp 251 3016
imp 3017 89
imp 3018 89
all 3019
imp 3020 89
imp 3021 89
all 3022
imp 3023 89
all 3024
all 3025
spec 566 112 2915
spec 3026 17 3027
spec 2981 5 3028
spec 2944 1 3029
mp 563 2916 3030
intro 3031
mp 2913 2914 3032
= 441 2588
imp 3034 89
all 3035
imp 3036 89
+ 2593 112
= 17 3038
imp 3039 89
all 3040
imp 3041 89
imp 3042 89
imp 3037 3043
imp 3044 89
imp 3045 2608
imp 3046 89
imp 3047 89
imp 251 3048
imp 3049 89
imp 3050 89
all 3051
imp 3052 89
imp 3053 89
all 3054
imp 3055 89
imp 3056 89
all 3057
imp 3058 89
imp 2584 89
all 3060
= 5 127
* 404 292
s 3063
= 169 3064
imp 3065 89
all 3066
imp 3067 89
* 1 3064
+ 3069 17
= 275 3070
imp 3071 89
all 3072
imp 3073 89
imp 3074 89
imp 3068 3075
imp 3076 89
+ 617 1
= 3078 127
imp 3079 89
all 3080
imp 3081 89
imp 3082 191
= 128 305
imp 3084 89
all 3085
imp 3086 89
= 1674 282
= 169 2819
imp 3089 89
all 3090
imp 3091 89
imp 3092 362
all 3093
all 3094
s 1360
* 3096 5
s 3097
= 366 3098
imp 3099 89
all 3100
imp 3101 89
* 1 3098
+ 3103 263
= 17 3104
imp 3105 89
all 3106
imp 3107 89
imp 3108 89
imp 3102 3109
imp 3110 89
imp 3111 89
imp 3095 3112
imp 3113 89
imp 3114 89
imp 322 3115
imp 3116 89
imp 3117 89
all 3118
imp 3119 89
imp 3120 89
all 3121
imp 3122 89
imp 3123 2253
imp 3124 89
imp 3125 89
imp 3088 3126
imp 3127 89
imp 3128 89
all 3129
imp 3130 89
imp 3131 89
all 3132
imp 3133 89
imp 3134 89
all 3135
imp 3136 89
imp 3137 89
all 3138
imp 3139 89
imp 3087 3140
imp 3141 89
imp 3083 3142
imp 3143 89
imp 3144 502
imp 3145 89
imp 3146 89
imp 3077 3147
imp 3148 89
imp 3149 89
all 3150
imp 3151 89
imp 3152 89
all 3153
imp 3154 89
imp 3062 3155
imp 3062 89
imp 3157 191
imp 3158 89
imp 3156 3159
imp 3160 89
imp 3161 89
all 3162
imp 3163 89
* 404 275
s 3165
= 169 3166
imp 3167 89
all 3168
imp 3169 89
* 1 3166
+ 3171 17
= 282 3172
imp 3173 89
all 3174
imp 3175 89
imp 3176 89
imp 3170 3177
imp 3178 89
= 294 127
imp 3180 89
all 3181
imp 3182 89
imp 3183 191
= 128 292
imp 3185 89
all 3186
imp 3187 89
= 1674 307
imp 395 2253
imp 3190 89
imp 3191 89
imp 3189 3192
imp 3193 89
imp 3194 89
all 3195
imp 3196 89
imp 3197 89
all 3198
imp 3199 89
imp 3200 89
all 3201
imp 3202 89
imp 3203 89
all 3204
imp 3205 89
imp 3188 3206
imp 3207 89
imp 3184 3208
imp 3209 89
imp 3210 502
imp 3211 89
imp 3212 89
imp 3179 3213
imp 3214 89
imp 3215 89
all 3216
imp 3217 89
imp 3218 89
all 3219
imp 3220 89
imp 2293 3221
imp 3222 2379
imp 3223 89
imp 3224 89
all 3225
imp 3226 89
all 3227
* 404 282
s 3229
= 169 3230
imp 3231 89
all 3232
imp 3233 89
* 1 3230
+ 3235 17
= 307 3236
imp 3237 89
all 3238
imp 3239 89
imp 3240 89
imp 3234 3241
imp 3242 89
imp 3243 2367
imp 3244 89
imp 3245 89
all 3246
imp 3247 89
imp 3248 89
all 3249
imp 3250 89
imp 2293 3251
imp 3252 2379
imp 3253 89
imp 3254 89
all 3255
imp 3256 89
all 3257
all 3258
= 396 2301
imp 3260 89
all 3261
imp 3262 89
imp 3263 89
imp 2299 3264
imp 3265 89
imp 3266 2367
imp 3267 89
imp 3268 89
all 3269
imp 3270 89
imp 3271 89
all 3272
imp 3273 89
imp 2293 3274
imp 3275 2379
imp 3276 89
imp 3277 89
all 3278
imp 3279 89
all 3280
all 3281
all 3282
spec 2388 263 2915
spec 3283 127 3284
spec 3259 112 3285
spec 3228 17 3286
spec 3164 5 3287
s 443
* 3289 5
s 3290
= 441 3291
imp 3292 89
all 3293
imp 3294 89
* 1 3291
+ 3296 112
= 17 3297
imp 3298 89
all 3299
imp 3300 89
imp 3301 89
imp 3295 3302
imp 3303 89
= 7 653
imp 3305 89
all 3306
imp 3307 89
= 17 292
* 274 1360
s 3310
= 169 3311
imp 3312 89
all 3313
imp 3314 89
* 1 3311
+ 3316 17
= 367 3317
imp 3318 89
all 3319
imp 3320 89
imp 3321 89
imp 3315 3322
imp 3323 89
+ 1332 1
= 3325 263
imp 3326 89
all 3327
imp 3328 89
imp 3329 191
= 300 396
imp 3331 89
all 3332
imp 3333 89
= 306 2819
v n21
= 169 3336
imp 3337 89
all 3338
imp 3339 89
imp 3340 362
all 3341
all 3342
s 2660
* 3344 5
s 3345
= 366 3346
imp 3347 89
all 3348
imp 3349 89
* 1 3346
+ 3351 263
= 17 3352
imp 3353 89
all 3354
imp 3355 89
imp 3356 89
imp 3350 3357
imp 3358 89
imp 3359 89
imp 3343 3360
imp 3361 89
imp 3362 89
imp 322 3363
imp 3364 89
imp 3365 89
all 3366
imp 3367 89
imp 3368 89
all 3369
imp 3370 89
imp 3371 479
imp 3372 89
imp 3373 89
imp 3335 3374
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
imp 3334 3388
imp 3389 89
imp 3330 3390
imp 3391 89
imp 3392 502
imp 3393 89
imp 3394 89
imp 3324 3395
imp 3396 89
imp 3397 89
all 3398
imp 3399 89
imp 3400 89
all 3401
imp 3402 89
imp 3309 3403
imp 3309 89
imp 3405 191
imp 3406 89
imp 3404 3407
imp 3408 89
imp 3409 538
imp 3410 89
imp 3411 89
imp 272 3412
imp 3413 89
imp 3414 89
all 3415
imp 3416 89
imp 3417 89
all 3418
imp 3419 89
imp 3308 3420
all 3421
imp 3422 89
imp 3304 3423
imp 3424 89
imp 3425 89
imp 251 3426
imp 3427 89
imp 3428 89
all 3429
imp 3430 89
imp 3431 89
all 3432
imp 3433 89
imp 3434 89
all 3435
imp 3436 89
spec 3435 8 2915
= 366 445
imp 3439 89
all 3440
imp 3441 89
+ 450 263
= 17 3443
imp 3444 89
all 3445
imp 3446 89
imp 3447 89
imp 3442 3448
imp 3449 89
= 7 652
imp 3451 89
all 3452
imp 3453 89
imp 3454 3420
all 3455
imp 3456 89
imp 3450 3457
imp 3458 89
imp 3459 89
imp 251 3460
imp 3461 89
imp 3462 89
all 3463
imp 3464 89
imp 3465 89
all 3466
imp 3467 89
= 112 127
* 443 292
s 3470
= 169 3471
imp 3472 89
all 3473
imp 3474 89
* 1 3471
+ 3476 17
= 275 3477
imp 3478 89
all 3479
imp 3480 89
imp 3481 89
imp 3475 3482
imp 3483 89
= 3078 442
imp 3485 89
all 3486
imp 3487 89
imp 3488 191
= 1318 305
imp 3490 89
all 3491
imp 3492 89
= 1323 282
imp 1395 476
imp 3495 89
imp 3496 89
imp 3123 3497
imp 3498 89
imp 3499 89
imp 3494 3500
imp 3501 89
imp 3502 89
all 3503
imp 3504 89
imp 3505 89
all 3506
imp 3507 89
imp 3508 89
all 3509
imp 3510 89
imp 3511 89
all 3512
imp 3513 89
imp 3493 3514
imp 3515 89
imp 3489 3516
imp 3517 89
imp 3518 502
imp 3519 89
imp 3520 89
imp 3484 3521
imp 3522 89
imp 3523 89
all 3524
imp 3525 89
imp 3526 89
all 3527
imp 3528 89
imp 3469 3529
imp 3469 89
imp 3531 191
imp 3532 89
imp 3530 3533
imp 3534 89
s 1251
+ 3536 1
= 3537 3291
imp 3538 89
all 3539
imp 3540 89
+ 3296 1251
= 17 3542
imp 3543 89
all 3544
imp 3545 89
imp 3546 89
imp 3541 3547
imp 3548 89
imp 3549 3423
imp 3550 89
imp 3551 89
imp 251 3552
imp 3553 89
imp 3554 89
all 3555
imp 3556 89
imp 3557 89
all 3558
imp 3559 89
imp 3535 3560
imp 3468 3561
= 7 305
imp 3563 89
all 3564
imp 3565 89
= 17 275
* 274 367
s 3568
= 169 3569
imp 3570 89
all 3571
imp 3572 89
* 1 3569
+ 3574 17
= 2819 3575
imp 3576 89
all 3577
imp 3578 89
imp 3579 89
imp 3573 3580
imp 3581 89
+ 3096 1
= 3583 263
imp 3584 89
all 3585
imp 3586 89
imp 3587 191
= 300 1360
imp 3589 89
all 3590
imp 3591 89
= 306 323
v n22
= 169 3594
imp 3595 89
all 3596
imp 3597 89
imp 3598 362
all 3599
all 3600
s 2421
* 3602 5
s 3603
= 366 3604
imp 3605 89
all 3606
imp 3607 89
* 1 3604
+ 3609 263
= 17 3610
imp 3611 89
all 3612
imp 3613 89
imp 3614 89
imp 3608 3615
imp 3616 89
imp 3617 89
imp 3601 3618
imp 3619 89
imp 3620 89
imp 322 3621
imp 3622 89
imp 3623 89
all 3624
imp 3625 89
imp 3626 89
all 3627
imp 3628 89
imp 3629 479
imp 3630 89
imp 3631 89
imp 3593 3632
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
imp 3643 89
all 3644
imp 3645 89
imp 3592 3646
imp 3647 89
imp 3588 3648
imp 3649 89
imp 3650 502
imp 3651 89
imp 3652 89
imp 3582 3653
imp 3654 89
imp 3655 89
all 3656
imp 3657 89
imp 3658 89
all 3659
imp 3660 89
imp 3567 3661
imp 3567 89
imp 3663 191
imp 3664 89
imp 3662 3665
imp 3666 89
imp 3667 538
imp 3668 89
imp 3669 89
imp 272 3670
imp 3671 89
imp 3672 89
all 3673
imp 3674 89
imp 3675 89
all 3676
imp 3677 89
imp 3566 3678
all 3679
imp 3680 89
imp 668 3681
imp 3682 89
imp 3683 89
imp 251 3684
imp 3685 89
imp 3686 89
all 3687
imp 3688 89
imp 3689 89
all 3690
imp 3691 89
= 127 263
* 653 275
s 3694
= 169 3695
imp 3696 89
all 3697
imp 3698 89
* 1 3695
+ 3700 17
= 282 3701
imp 3702 89
all 3703
imp 3704 89
imp 3705 89
imp 3699 3706
imp 3707 89
= 294 652
imp 3709 89
all 3710
imp 3711 89
imp 3712 191
+ 652 1
= 3714 292
imp 3715 89
all 3716
imp 3717 89
+ 275 112
= 3719 307
= 405 1334
imp 3721 89
all 3722
imp 3723 89
+ 1339 127
= 17 3725
imp 3726 89
all 3727
imp 3728 89
imp 3729 89
imp 3724 3730
imp 3731 89
imp 3732 89
imp 1331 3733
imp 3734 89
imp 3735 89
imp 322 3736
imp 3737 89
imp 3738 89
all 3739
imp 3740 89
imp 3741 89
all 3742
imp 3743 89
imp 3744 476
imp 3745 89
imp 3746 89
imp 395 3747
imp 3748 89
imp 3749 89
imp 3720 3750
imp 3751 89
imp 3752 89
all 3753
imp 3754 89
imp 3755 89
all 3756
imp 3757 89
imp 3758 89
all 3759
imp 3760 89
imp 3761 89
all 3762
imp 3763 89
imp 3718 3764
imp 3765 89
imp 3713 3766
imp 3767 89
imp 3768 502
imp 3769 89
imp 3770 89
imp 3708 3771
imp 3772 89
imp 3773 89
all 3774
imp 3775 89
imp 3776 89
all 3777
imp 3778 89
imp 3693 3779
imp 3693 89
imp 3781 191
imp 3782 89
imp 3780 3783
imp 3784 89
s 653
* 3786 5
s 3787
= 2586 3788
imp 3789 89
all 3790
imp 3791 89
* 1 3788
+ 3793 608
= 17 3794
imp 3795 89
all 3796
imp 3797 89
imp 3798 89
imp 3792 3799
imp 3800 89
= 7 617
imp 3802 89
all 3803
imp 3804 89
imp 3805 3678
all 3806
imp 3807 89
imp 3801 3808
imp 3809 89
imp 3810 89
imp 251 3811
imp 3812 89
imp 3813 89
all 3814
imp 3815 89
imp 3816 89
all 3817
imp 3818 89
imp 3785 3819
imp 3692 3820
all 3821
= 17 282
* 274 2819
s 3824
= 169 3825
imp 3826 89
all 3827
imp 3828 89
* 1 3825
+ 3830 17
= 323 3831
imp 3832 89
all 3833
imp 3834 89
imp 3835 89
imp 3829 3836
imp 3837 89
+ 368 1
= 3839 263
imp 3840 89
all 3841
imp 3842 89
imp 3843 191
= 300 367
imp 3845 89
all 3846
imp 3847 89
= 306 2429
v n23
= 169 3850
imp 3851 89
all 3852
imp 3853 89
imp 3854 362
all 3855
all 3856
s 3336
* 3858 5
s 3859
= 366 3860
imp 3861 89
all 3862
imp 3863 89
* 1 3860
+ 3865 263
= 17 3866
imp 3867 89
all 3868
imp 3869 89
imp 3870 89
imp 3864 3871
imp 3872 89
imp 3873 89
imp 3857 3874
imp 3875 89
imp 3876 89
imp 322 3877
imp 3878 89
imp 3879 89
all 3880
imp 3881 89
imp 3882 89
all 3883
imp 3884 89
imp 3885 479
imp 3886 89
imp 3887 89
imp 3849 3888
imp 3889 89
imp 3890 89
all 3891
imp 3892 89
imp 3893 89
all 3894
imp 3895 89
imp 3896 89
all 3897
imp 3898 89
imp 3899 89
all 3900
imp 3901 89
imp 3848 3902
imp 3903 89
imp 3844 3904
imp 3905 89
imp 3906 502
imp 3907 89
imp 3908 89
imp 3838 3909
imp 3910 89
imp 3911 89
all 3912
imp 3913 89
imp 3914 89
all 3915
imp 3916 89
imp 3823 3917
imp 3823 89
imp 3919 191
imp 3920 89
imp 3918 3921
imp 3922 89
imp 3923 538
imp 3924 89
imp 3925 89
imp 272 3926
imp 3927 89
imp 3928 89
all 3929
imp 3930 89
imp 3931 89
all 3932
imp 3933 89
imp 2393 3934
all 3935
imp 3936 89
imp 1632 3937
imp 3938 89
imp 3939 89
imp 251 3940
imp 3941 89
imp 3942 89
all 3943
imp 3944 89
imp 3945 89
all 3946
imp 3947 89
imp 2605 3934
all 3949
imp 3950 89
imp 2601 3951
imp 3952 89
imp 3953 89
imp 251 3954
imp 3955 89
imp 3956 89
all 3957
imp 3958 89
imp 3959 89
all 3960
imp 3961 89
imp 2885 3962
imp 3948 3963
all 3964
all 3965
* 274 323
s 3967
= 169 3968
imp 3969 89
all 3970
imp 3971 89
* 1 3968
+ 3973 17
= 2429 3974
imp 3975 89
all 3976
imp 3977 89
imp 3978 89
imp 3972 3979
imp 3980 89
+ 2820 1
= 3982 263
imp 3983 89
all 3984
imp 3985 89
imp 3986 191
= 300 2819
imp 3988 89
all 3989
imp 3990 89
= 306 2660
v n24
= 169 3993
imp 3994 89
all 3995
imp 3996 89
imp 3997 362
all 3998
all 3999
s 3594
* 4001 5
s 4002
= 366 4003
imp 4004 89
all 4005
imp 4006 89
* 1 4003
+ 4008 263
= 17 4009
imp 4010 89
all 4011
imp 4012 89
imp 4013 89
imp 4007 4014
imp 4015 89
imp 4016 89
imp 4000 4017
imp 4018 89
imp 4019 89
imp 322 4020
imp 4021 89
imp 4022 89
all 4023
imp 4024 89
imp 4025 89
all 4026
imp 4027 89
imp 4028 479
imp 4029 89
imp 4030 89
imp 3992 4031
imp 4032 89
imp 4033 89
all 4034
imp 4035 89
imp 4036 89
all 4037
imp 4038 89
imp 4039 89
all 4040
imp 4041 89
imp 4042 89
all 4043
imp 4044 89
imp 3991 4045
imp 4046 89
imp 3987 4047
imp 4048 89
imp 4049 502
imp 4050 89
imp 4051 89
imp 3981 4052
imp 4053 89
imp 4054 89
all 4055
imp 4056 89
imp 4057 89
all 4058
imp 4059 89
imp 2394 4060
imp 4061 2493
imp 4062 89
imp 4063 538
imp 4064 89
imp 4065 89
imp 272 4066
imp 4067 89
imp 4068 89
all 4069
imp 4070 89
imp 4071 89
all 4072
imp 4073 89
imp 2393 4074
all 4075
imp 4076 89
imp 1632 4077
imp 4078 89
imp 4079 89
imp 251 4080
imp 4081 89
imp 4082 89
all 4083
imp 4084 89
imp 4085 89
all 4086
imp 4087 89
imp 2521 2727
imp 4089 2582
imp 4090 89
imp 2605 4074
all 4092
imp 4093 89
imp 2601 4094
imp 4095 89
imp 4096 89
imp 251 4097
imp 4098 89
imp 4099 89
all 4100
imp 4101 89
imp 4102 89
all 4103
imp 4104 89
imp 4091 4105
imp 4088 4106
all 4107
all 4108
all 4109
* 274 2429
s 4111
= 169 4112
imp 4113 89
all 4114
imp 4115 89
* 1 4112
+ 4117 17
= 2660 4118
imp 4119 89
all 4120
imp 4121 89
imp 4122 89
imp 4116 4123
imp 4124 89
imp 4125 2481
imp 4126 89
imp 4127 89
all 4128
imp 4129 89
imp 4130 89
all 4131
imp 4132 89
imp 2394 4133
imp 4134 2493
imp 4135 89
imp 4136 538
imp 4137 89
imp 4138 89
imp 272 4139
imp 4140 89
imp 4141 89
all 4142
imp 4143 89
imp 4144 89
all 4145
imp 4146 89
imp 2393 4147
all 4148
imp 4149 89
imp 1632 4150
imp 4151 89
imp 4152 89
imp 251 4153
imp 4154 89
imp 4155 89
all 4156
imp 4157 89
imp 4158 89
all 4159
imp 4160 89
imp 2409 2570
imp 4162 89
imp 4163 89
all 4164
imp 4165 89
imp 4166 89
all 4167
imp 4168 89
imp 2521 4169
imp 4170 2582
imp 4171 89
imp 2605 4147
all 4173
imp 4174 89
imp 2601 4175
imp 4176 89
imp 4177 89
imp 251 4178
imp 4179 89
imp 4180 89
all 4181
imp 4182 89
imp 4183 89
all 4184
imp 4185 89
imp 4172 4186
imp 4161 4187
all 4188
all 4189
all 4190
all 4191
= 2421 2402
imp 4193 89
all 4194
imp 4195 89
imp 4196 89
imp 2400 4197
imp 4198 89
imp 4199 2481
imp 4200 89
imp 4201 89
all 4202
imp 4203 89
imp 4204 89
all 4205
imp 4206 89
imp 2394 4207
imp 4208 2493
imp 4209 89
imp 4210 538
imp 4211 89
imp 4212 89
imp 272 4213
imp 4214 89
imp 4215 89
all 4216
imp 4217 89
imp 4218 89
all 4219
imp 4220 89
imp 2393 4221
all 4222
imp 4223 89
imp 1632 4224
imp 4225 89
imp 4226 89
imp 251 4227
imp 4228 89
imp 4229 89
all 4230
imp 4231 89
imp 4232 89
all 4233
imp 4234 89
= 367 2529
imp 4236 89
all 4237
imp 4238 89
imp 4239 89
imp 2527 4240
imp 4241 89
imp 4242 2570
imp 4243 89
imp 4244 89
all 4245
imp 4246 89
imp 4247 89
all 4248
imp 4249 89
imp 2521 4250
imp 4251 2582
imp 4252 89
imp 2605 4221
all 4254
imp 4255 89
imp 2601 4256
imp 4257 89
imp 4258 89
imp 251 4259
imp 4260 89
imp 4261 89
all 4262
imp 4263 89
imp 4264 89
all 4265
imp 4266 89
imp 4253 4267
imp 4235 4268
all 4269
all 4270
all 4271
all 4272
all 4273
spec 2627 442 2915
spec 4274 263 4275
spec 4192 127 4276
spec 4110 112 4277
spec 3966 17 4278
spec 3822 5 4279
spec 3562 1 4280
mp 2520 4281 2915
mp 2584 4282 2915
mp 2619 3438 4283
intro 4284
mp 3437 2915 4285
intro 4286
gen 4287
mp 3061 3288 4288
intro 4289
dne 4290
mp 3059 2915 4291
intro 4292
gen 4293
mp 2760 2915 4294
intro 4295
dne 4296
intro 4297
gen 4298
mp 2784 3033 4299
gen 4300
gen 4301
gen 4302
gen 4303
intro 4304
s 1878
+ 4306 1
= 4307 3291
imp 4308 89
all 4309
imp 4310 89
+ 3296 1878
= 17 4312
imp 4313 89
all 4314
imp 4315 89
imp 4316 89
imp 4311 4317
imp 4318 89
imp 4319 3423
imp 4320 89
imp 4321 89
imp 251 4322
imp 4323 89
imp 4324 89
all 4325
imp 4326 89
imp 4327 89
all 4328
imp 4329 89
+ 442 263
s 4331
+ 4332 1
= 4333 3788
imp 4334 89
all 4335
imp 4336 89
+ 3793 4331
= 17 4338
imp 4339 89
all 4340
imp 4341 89
imp 4342 89
imp 4337 4343
imp 4344 89
imp 4345 3808
imp 4346 89
imp 4347 89
imp 251 4348
imp 4349 89
imp 4350 89
all 4351
imp 4352 89
imp 4353 89
all 4354
imp 4355 89
= 169 293
imp 4357 89
all 4358
imp 4359 89
= 7 837
imp 4361 89
all 4362
imp 4363 89
* 1 837
+ 4365 5
= 442 4366
imp 4367 89
all 4368
imp 4369 89
imp 4370 89
imp 4364 4371
imp 4372 89
imp 4373 342
imp 4360 4374
all 4375
all 4376
imp 4377 89
imp 4345 4378
imp 4379 89
imp 4380 89
all 4381
imp 4382 89
imp 4383 89
all 4384
s 617
* 4386 5
s 4387
= 441 4388
imp 4389 89
all 4390
imp 4391 89
* 1 4388
+ 4393 112
= 17 4394
imp 4395 89
all 4396
imp 4397 89
imp 4398 89
imp 4392 4399
imp 4400 89
= 169 1707
imp 4402 89
all 4403
imp 4404 89
imp 967 342
imp 4405 4406
all 4407
all 4408
imp 4409 89
imp 4401 4410
imp 4411 89
imp 4412 89
all 4413
imp 4414 89
imp 4415 89
all 4416
imp 4417 89
+ 112 17
= 292 1126
imp 4420 89
all 4421
imp 4422 89
imp 4423 89
imp 1124 4424
imp 4425 89
imp 4426 342
imp 1118 4427
all 4428
all 4429
imp 4430 89
imp 1114 4431
imp 4432 89
imp 4433 89
all 4434
imp 4435 89
imp 4436 89
all 4437
imp 4438 89
all 4439
all 4440
spec 1149 5 2915
spec 4441 1 4442
spec 1147 404 4443
spec 4418 4419 4444
+ 652 442
s 4446
+ 4447 1
= 4448 4388
imp 4449 89
all 4450
imp 4451 89
+ 4393 4446
= 17 4453
imp 4454 89
all 4455
imp 4456 89
imp 4457 89
imp 4452 4458
imp 4459 89
= 7 293
imp 4461 89
all 4462
imp 4463 89
imp 4464 3934
all 4465
imp 4466 89
imp 4460 4467
imp 4468 89
imp 4469 89
imp 251 4470
imp 4471 89
imp 4472 89
all 4473
imp 4474 89
imp 4475 89
all 4476
imp 4477 89
+ 305 652
s 4479
+ 4480 1
= 4481 2115
imp 4482 89
all 4483
imp 4484 89
+ 2120 4479
= 17 4486
imp 4487 89
all 4488
imp 4489 89
imp 4490 89
imp 4485 4491
imp 4492 89
= 7 1707
imp 4494 89
all 4495
imp 4496 89
= 17 307
imp 4498 4060
imp 4498 89
imp 4500 191
imp 4501 89
imp 4499 4502
imp 4503 89
imp 4504 538
imp 4505 89
imp 4506 89
imp 272 4507
imp 4508 89
imp 4509 89
all 4510
imp 4511 89
imp 4512 89
all 4513
imp 4514 89
imp 4497 4515
all 4516
imp 4517 89
imp 4493 4518
imp 4519 89
imp 4520 89
imp 251 4521
imp 4522 89
imp 4523 89
all 4524
imp 4525 89
imp 4526 89
all 4527
imp 4528 89
= 112 244
imp 4530 89
all 4531
imp 4532 89
imp 4533 89
imp 242 4534
imp 4535 89
= 112 4453
imp 4537 89
all 4538
imp 4539 89
imp 4540 89
imp 4452 4541
imp 4542 89
= 442 265
imp 4544 89
all 4545
imp 4546 89
imp 4547 89
imp 262 4548
imp 4549 89
= 442 530
imp 4551 89
all 4552
imp 4553 89
imp 4554 89
imp 528 4555
imp 4556 89
imp 4557 89
imp 3923 4558
imp 4559 89
imp 4560 89
imp 4550 4561
imp 4562 89
imp 4563 89
all 4564
imp 4565 89
imp 4566 89
all 4567
imp 4568 89
imp 4464 4569
all 4570
imp 4571 89
imp 4543 4572
imp 4573 89
imp 4574 89
imp 4536 4575
imp 4576 89
imp 4577 89
all 4578
imp 4579 89
spec 4527 5 2915
spec 4578 1 2915
* 51 112
s 4583
= 231 4584
imp 4585 89
all 4586
imp 4587 89
* 1 4584
+ 4589 0
= 127 4590
imp 4591 89
all 4592
imp 4593 89
imp 4594 89
imp 4588 4595
imp 4596 89
= 231 653
imp 4598 89
all 4599
imp 4600 89
= 231 617
imp 4602 89
all 4603
imp 4604 89
* 51 127
s 4606
= 7 4607
imp 4608 89
all 4609
imp 4610 89
* 1 4607
+ 4612 5
= 263 4613
imp 4614 89
all 4615
imp 4616 89
imp 4617 89
imp 4611 4618
imp 4619 89
* 51 17
s 4621
= 7 4622
imp 4623 89
all 4624
imp 4625 89
* 1 4622
+ 4627 5
= 112 4628
imp 4629 89
all 4630
imp 4631 89
imp 4632 89
imp 4626 4633
imp 4634 89
imp 4620 4635
imp 4605 4636
spec 4376 0 2915
spec 4637 0 4638
spec 235 442 2915
mp 4601 4639 4640
mp 4597 4641 2915
mp 251 2915 4642
mp 4345 2915 2915
= 1 652
imp 4645 89
* 256 442
s 4647
= 169 4648
imp 4649 89
all 4650
imp 4651 89
* 1 4648
+ 4653 17
= 652 4654
imp 4655 89
all 4656
imp 4657 89
imp 4658 89
imp 4652 4659
imp 4660 89
* 522 442
s 4662
= 521 4663
imp 4664 89
all 4665
imp 4666 89
* 1 4663
+ 4668 18
= 652 4669
imp 4670 89
all 4671
imp 4672 89
imp 4673 89
imp 4667 4674
imp 4675 89
imp 4676 89
imp 3667 4677
imp 4678 89
imp 4679 89
imp 4661 4680
imp 4681 89
imp 4682 89
all 4683
imp 4684 89
imp 4685 89
all 4686
= 7 292
imp 4688 89
all 4689
imp 4690 89
* 256 652
s 4692
= 169 4693
imp 4694 89
all 4695
imp 4696 89
* 1 4693
+ 4698 17
= 305 4699
imp 4700 89
all 4701
imp 4702 89
imp 4703 89
imp 4697 4704
imp 4705 89
* 522 652
s 4707
= 521 4708
imp 4709 89
all 4710
imp 4711 89
* 1 4708
+ 4713 18
= 305 4714
imp 4715 89
all 4716
imp 4717 89
imp 4718 89
imp 4712 4719
imp 4720 89
imp 4721 89
imp 3923 4722
imp 4723 89
imp 4724 89
imp 4706 4725
imp 4726 89
imp 4727 89
all 4728
imp 4729 89
imp 4730 89
all 4731
imp 4732 89
imp 4691 4733
spec 4734 1 2915
mp 3566 4735 2915
* 404 263
s 4737
= 169 4738
imp 4739 89
all 4740
imp 4741 89
* 1 4738
+ 4743 17
= 442 4744
imp 4745 89
all 4746
imp 4747 89
imp 4748 89
imp 4742 4749
imp 4750 89
= 112 282
* 443 2819
s 4753
= 169 4754
imp 4755 89
all 4756
imp 4757 89
* 1 4754
+ 4759 17
= 323 4760
imp 4761 89
all 4762
imp 4763 89
imp 4764 89
imp 4758 4765
imp 4766 89
= 3839 442
imp 4768 89
all 4769
imp 4770 89
imp 4771 191
= 1318 367
imp 4773 89
all 4774
imp 4775 89
= 1323 2429
imp 3885 3497
imp 4778 89
imp 4779 89
imp 4777 4780
imp 4781 89
imp 4782 89
all 4783
imp 4784 89
imp 4785 89
all 4786
imp 4787 89
imp 4788 89
all 4789
imp 4790 89
imp 4791 89
all 4792
imp 4793 89
imp 4776 4794
imp 4795 89
imp 4772 4796
imp 4797 89
imp 4798 502
imp 4799 89
imp 4800 89
imp 4767 4801
imp 4802 89
imp 4803 89
all 4804
imp 4805 89
imp 4806 89
all 4807
imp 4808 89
imp 4752 4809
imp 4752 89
imp 4811 191
imp 4812 89
imp 4810 4813
imp 4814 89
* 1216 263
s 4816
= 521 4817
imp 4818 89
all 4819
imp 4820 89
* 1 4817
+ 4822 18
= 442 4823
imp 4824 89
all 4825
imp 4826 89
imp 4827 89
imp 4821 4828
imp 4829 89
imp 4830 89
imp 4815 4831
imp 4832 89
imp 4833 89
imp 4751 4834
imp 4835 89
imp 4836 89
all 4837
imp 4838 89
imp 4839 89
all 4840
imp 4841 89
* 274 442
s 4843
= 169 4844
imp 4845 89
all 4846
imp 4847 89
* 1 4844
+ 4849 17
= 652 4850
imp 4851 89
all 4852
imp 4853 89
imp 4854 89
imp 4848 4855
imp 4856 89
= 127 307
* 653 323
s 4859
= 169 4860
imp 4861 89
all 4862
imp 4863 89
* 1 4860
+ 4865 17
= 2429 4866
imp 4867 89
all 4868
imp 4869 89
imp 4870 89
imp 4864 4871
imp 4872 89
= 3982 652
imp 4874 89
all 4875
imp 4876 89
imp 4877 191
= 3714 2819
imp 4879 89
all 4880
imp 4881 89
= 3719 2660
imp 4028 3747
imp 4884 89
imp 4885 89
imp 4883 4886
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
imp 4897 89
all 4898
imp 4899 89
imp 4882 4900
imp 4901 89
imp 4878 4902
imp 4903 89
imp 4904 502
imp 4905 89
imp 4906 89
imp 4873 4907
imp 4908 89
imp 4909 89
all 4910
imp 4911 89
imp 4912 89
all 4913
imp 4914 89
imp 4858 4915
imp 4858 89
imp 4917 191
imp 4918 89
imp 4916 4919
imp 4920 89
* 1835 442
s 4922
= 521 4923
imp 4924 89
all 4925
imp 4926 89
* 1 4923
+ 4928 18
= 652 4929
imp 4930 89
all 4931
imp 4932 89
imp 4933 89
imp 4927 4934
imp 4935 89
imp 4936 89
imp 4921 4937
imp 4938 89
imp 4939 89
imp 4857 4940
imp 4941 89
imp 4942 89
all 4943
imp 4944 89
imp 4945 89
all 4946
imp 4947 89
= 441 4738
imp 4949 89
all 4950
imp 4951 89
+ 4743 112
= 442 4953
imp 4954 89
all 4955
imp 4956 89
imp 4957 89
imp 4952 4958
imp 4959 89
s 135
+ 4961 1
= 4962 4817
imp 4963 89
all 4964
imp 4965 89
+ 4822 135
= 442 4967
imp 4968 89
all 4969
imp 4970 89
imp 4971 89
imp 4966 4972
imp 4973 89
imp 4974 89
imp 4815 4975
imp 4976 89
imp 4977 89
imp 4960 4978
imp 4979 89
imp 4980 89
all 4981
imp 4982 89
spec 4946 5 2915
spec 4981 1 2915
= 441 1707
imp 4986 89
all 4987
imp 4988 89
= 405 406
imp 4990 89
all 4991
imp 4992 89
= 7 2295
imp 4994 89
all 4995
imp 4996 89
+ 2300 5
= 305 4998
imp 4999 89
all 5000
imp 5001 89
imp 5002 89
imp 4997 5003
imp 5004 89
= 7 4738
imp 5006 89
all 5007
imp 5008 89
+ 4743 5
= 442 5010
imp 5011 89
all 5012
imp 5013 89
imp 5014 89
imp 5009 5015
imp 5016 89
imp 5005 5017
imp 4993 5018
imp 1779 1166
all 5020
spec 5021 17 2915
spec 5019 5 5022
mp 4989 5023 2915
mp 4661 5024 2915
mp 272 2915 5025
mp 3667 2915 2915
+ 522 1
= 5028 1707
imp 5029 89
all 5030
imp 5031 89
= 2165 406
imp 5033 89
all 5034
imp 5035 89
* 1216 652
s 5037
= 7 5038
imp 5039 89
all 5040
imp 5041 89
* 1 5038
+ 5043 5
= 305 5044
imp 5045 89
all 5046
imp 5047 89
imp 5048 89
imp 5042 5049
imp 5050 89
= 7 4817
imp 5052 89
all 5053
imp 5054 89
+ 4822 5
= 442 5056
imp 5057 89
all 5058
imp 5059 89
imp 5060 89
imp 5055 5061
imp 5062 89
imp 5051 5063
imp 5036 5064
spec 5021 168 2915
spec 5065 8 5066
= 441 275
imp 5068 89
all 5069
imp 5070 89
= 405 5
imp 5072 89
all 5073
imp 5074 89
= 2165 6
imp 5076 89
all 5077
imp 5078 89
imp 5075 5079
spec 175 168 2915
spec 5080 292 5081
mp 5071 5082 2915
mp 5032 5067 5083
mp 4676 5084 2915
mp 537 5027 5085
intro 5086
mp 3669 5026 5087
intro 5088
mp 3672 4985 5089
intro 5090
mp 4983 4984 5091
intro 5092
intro 5093
mp 4676 2915 2915
intro 5095
intro 5096
mp 4678 2915 5097
intro 5098
dne 5099
mp 4676 5094 5100
intro 5101
intro 5027
intro 5103
mp 4678 2915 5104
intro 5105
dne 5106
mp 3667 5102 5107
intro 5108
mp 4679 2915 2915
intro 5110
intro 5111
mp 4681 2915 5112
intro 5113
dne 5114
mp 4679 5109 5115
intro 5116
mp 4661 2915 2915
intro 5118
intro 5119
mp 4681 2915 5120
intro 5121
dne 5122
mp 4661 5117 5123
intro 5124
mp 4682 5125 2915
mp 4948 2915 5126
intro 5127
gen 5128
mp 4684 2915 5129
intro 5130
dne 5131
mp 4842 2915 5132
intro 5133
gen 5134
mp 4687 4736 5135
intro 5136
dne 5137
intro 5138
= 8 305
imp 5140 89
all 5141
imp 5142 89
spec 210 1 2915
spec 209 652 5144
spec 763 1 2915
spec 762 652 5146
mp 3805 5147 2915
mp 5143 5145 5148
mp 4646 5149 2915
mp 3566 5139 5150
mp 3678 2915 5151
intro 5152
= 169 840
imp 5154 89
all 5155
imp 5156 89
* 1 840
+ 5158 17
= 442 5159
imp 5160 89
all 5161
imp 5162 89
imp 5163 89
imp 5157 5164
imp 5165 89
* 522 263
s 5167
= 521 5168
imp 5169 89
all 5170
imp 5171 89
* 1 5168
+ 5173 18
= 442 5174
imp 5175 89
all 5176
imp 5177 89
imp 5178 89
imp 5172 5179
imp 5180 89
imp 5181 89
imp 3923 5182
imp 5183 89
imp 5184 89
imp 5166 5185
imp 5186 89
imp 5187 89
all 5188
imp 5189 89
imp 5190 89
all 5191
imp 5192 89
= 1 5
refl 1
law 5195
subst 5194 1 652 2915 5196
* 293 112
s 5198
= 3078 5199
imp 5200 89
all 5201
imp 5202 89
* 1 5199
+ 5204 305
= 127 5205
imp 5206 89
all 5207
imp 5208 89
imp 5209 89
imp 5203 5210
imp 5211 89
= 305 292
* 406 1360
s 5214
= 169 5215
imp 5216 89
all 5217
imp 5218 89
* 1 5215
+ 5220 17
= 367 5221
imp 5222 89
all 5223
imp 5224 89
imp 5225 89
imp 5219 5226
imp 5227 89
= 3325 282
imp 5229 89
all 5230
imp 5231 89
imp 5232 191
+ 282 1
= 5234 396
imp 5235 89
all 5236
imp 5237 89
+ 1360 112
= 5239 2819
= 405 2670
imp 5241 89
all 5242
imp 5243 89
+ 2675 127
= 17 5245
imp 5246 89
all 5247
imp 5248 89
imp 5249 89
imp 5244 5250
imp 5251 89
imp 5252 89
imp 2667 5253
imp 5254 89
imp 5255 89
imp 322 5256
imp 5257 89
imp 5258 89
all 5259
imp 5260 89
imp 5261 89
all 5262
imp 5263 89
imp 5264 476
imp 5265 89
imp 5266 89
imp 3371 5267
imp 5268 89
imp 5269 89
imp 5240 5270
imp 5271 89
imp 5272 89
all 5273
imp 5274 89
imp 5275 89
all 5276
imp 5277 89
imp 5278 89
all 5279
imp 5280 89
imp 5281 89
all 5282
imp 5283 89
imp 5238 5284
imp 5285 89
imp 5233 5286
imp 5287 89
imp 5288 502
imp 5289 89
imp 5290 89
imp 5228 5291
imp 5292 89
imp 5293 89
all 5294
imp 5295 89
imp 5296 89
all 5297
imp 5298 89
imp 5213 5299
imp 5213 89
imp 5301 191
imp 5302 89
imp 5300 5303
imp 5304 89
+ 305 5
s 5306
+ 5307 1
* 2113 112
s 5309
= 5308 5310
imp 5311 89
all 5312
imp 5313 89
* 1 5310
+ 5315 5306
= 127 5316
imp 5317 89
all 5318
imp 5319 89
imp 5320 89
imp 5314 5321
imp 5322 89
imp 5323 89
imp 5305 5324
imp 5325 89
imp 5326 89
imp 5212 5327
imp 5328 89
imp 5329 89
all 5330
imp 5331 89
* 1707 127
s 5333
= 169 5334
imp 5335 89
all 5336
imp 5337 89
* 1 5334
+ 5339 17
= 263 5340
imp 5341 89
all 5342
imp 5343 89
imp 5344 89
imp 5338 5345
imp 5346 89
= 292 275
* 1368 367
s 5349
= 169 5350
imp 5351 89
all 5352
imp 5353 89
* 1 5350
+ 5355 17
= 2819 5356
imp 5357 89
all 5358
imp 5359 89
imp 5360 89
imp 5354 5361
imp 5362 89
= 3583 307
imp 5364 89
all 5365
imp 5366 89
imp 5367 191
+ 307 1
= 5369 1360
imp 5370 89
all 5371
imp 5372 89
+ 367 112
= 5374 323
= 405 2432
imp 5376 89
all 5377
imp 5378 89
+ 2437 127
= 17 5380
imp 5381 89
all 5382
imp 5383 89
imp 5384 89
imp 5379 5385
imp 5386 89
imp 5387 89
imp 2428 5388
imp 5389 89
imp 5390 89
imp 322 5391
imp 5392 89
imp 5393 89
all 5394
imp 5395 89
imp 5396 89
all 5397
imp 5398 89
imp 5399 476
imp 5400 89
imp 5401 89
imp 3629 5402
imp 5403 89
imp 5404 89
imp 5375 5405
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
imp 5373 5419
imp 5420 89
imp 5368 5421
imp 5422 89
imp 5423 502
imp 5424 89
imp 5425 89
imp 5363 5426
imp 5427 89
imp 5428 89
all 5429
imp 5430 89
imp 5431 89
all 5432
imp 5433 89
imp 5348 5434
imp 5348 89
imp 5436 191
imp 5437 89
imp 5435 5438
imp 5439 89
* 1783 127
s 5441
= 521 5442
imp 5443 89
all 5444
imp 5445 89
* 1 5442
+ 5447 18
= 263 5448
imp 5449 89
all 5450
imp 5451 89
imp 5452 89
imp 5446 5453
imp 5454 89
imp 5455 89
imp 5440 5456
imp 5457 89
imp 5458 89
imp 5347 5459
imp 5460 89
imp 5461 89
all 5462
imp 5463 89
imp 5464 89
spec 5465 442 2915
* 617 17
s 5467
= 1311 5468
imp 5469 89
all 5470
imp 5471 89
* 1 5468
+ 5473 652
= 112 5474
imp 5475 89
all 5476
imp 5477 89
imp 5478 89
imp 5472 5479
imp 5480 89
= 652 305
* 1707 396
s 5483
= 169 5484
imp 5485 89
all 5486
imp 5487 89
* 1 5484
+ 5489 17
= 1360 5490
imp 5491 89
all 5492
imp 5493 89
imp 5494 89
imp 5488 5495
imp 5496 89
= 2410 275
imp 5498 89
all 5499
imp 5500 89
imp 5501 191
+ 275 1
= 5503 307
imp 5504 89
all 5505
imp 5506 89
+ 396 112
= 5508 367
= 405 2822
imp 5510 89
all 5511
imp 5512 89
+ 2827 127
= 17 5514
imp 5515 89
all 5516
imp 5517 89
imp 5518 89
imp 5513 5519
imp 5520 89
imp 5521 89
imp 2818 5522
imp 5523 89
imp 5524 89
imp 322 5525
imp 5526 89
imp 5527 89
all 5528
imp 5529 89
imp 5530 89
all 5531
imp 5532 89
imp 5533 476
imp 5534 89
imp 5535 89
imp 2457 5536
imp 5537 89
imp 5538 89
imp 5509 5539
imp 5540 89
imp 5541 89
all 5542
imp 5543 89
imp 5544 89
all 5545
imp 5546 89
imp 5547 89
all 5548
imp 5549 89
imp 5550 89
all 5551
imp 5552 89
imp 5507 5553
imp 5554 89
imp 5502 5555
imp 5556 89
= 652 59
imp 5558 89
imp 5557 5559
imp 5560 89
imp 5561 89
imp 5497 5562
imp 5563 89
imp 5564 89
all 5565
imp 5566 89
imp 5567 89
all 5568
imp 5569 89
imp 5482 5570
imp 5482 89
= 263 0
imp 5572 5573
imp 5574 89
imp 5571 5575
imp 5576 89
* 4386 17
s 5578
= 4448 5579
imp 5580 89
all 5581
imp 5582 89
* 1 5579
+ 5584 4446
= 112 5585
imp 5586 89
all 5587
imp 5588 89
imp 5589 89
imp 5583 5590
imp 5591 89
imp 5592 89
imp 5577 5593
imp 5594 89
imp 5595 89
imp 5481 5596
imp 5597 89
spec 5330 263 2915
* 617 127
s 5600
= 1311 5601
imp 5602 89
all 5603
imp 5604 89
* 1 5601
+ 5606 652
= 263 5607
imp 5608 89
all 5609
imp 5610 89
imp 5611 89
imp 5605 5612
imp 5613 89
= 3078 617
imp 5615 89
all 5616
imp 5617 89
= 294 293
imp 5619 89
all 5620
imp 5621 89
* 293 263
s 5623
= 7 5624
imp 5625 89
all 5626
imp 5627 89
* 1 5624
+ 5629 5
= 442 5630
imp 5631 89
all 5632
imp 5633 89
imp 5634 89
imp 5628 5635
imp 5636 89
= 7 5199
imp 5638 89
all 5639
imp 5640 89
+ 5204 5
= 127 5642
imp 5643 89
all 5644
imp 5645 89
imp 5646 89
imp 5641 5647
imp 5648 89
imp 5637 5649
imp 5622 5650
imp 967 1180
imp 4405 5652
all 5653
spec 5654 652 2915
spec 5651 442 5655
spec 92 653 2915
mp 5618 5656 5657
mp 5614 5658 2915
mp 5481 2915 5659
mp 5577 2915 2915
mp 5592 5661 2915
intro 5662
mp 5595 5660 5663
intro 5664
mp 5598 5599 5665
intro 5666
mp 5332 5466 5667
intro 5668
subst 5193 652 1 5197 5669
mp 3678 2915 5670
intro 5671
mp 4646 5153 5672
intro 5673
dne 5674
intro 5675
gen 5676
mp 3807 4644 5677
intro 5678
mp 4347 4643 5679
intro 5680
mp 4350 4582 5681
intro 5682
mp 4580 4581 5683
intro 5684
intro 5685
mp 4377 2915 2915
intro 5687
intro 5688
mp 4379 2915 5689
intro 5690
dne 5691
mp 4377 5686 5692
intro 5693
intro 4644
intro 5695
mp 4379 2915 5696
intro 5697
dne 5698
mp 4345 5694 5699
intro 5700
mp 4380 5701 2915
mp 4529 2915 5702
intro 5703
gen 5704
mp 4382 2915 5705
intro 5706
dne 5707
mp 4478 2915 5708
intro 5709
gen 5710
mp 4385 4445 5711
intro 5712
dne 5713
intro 5714
mp 2508 2915 2915
intro 5716
intro 5717
mp 2510 2915 5718
intro 5719
dne 5720
mp 2508 5715 5721
intro 5722
mp 1632 2915 2915
intro 5724
intro 5725
mp 2510 2915 5726
intro 5727
dne 5728
mp 1632 5723 5729
intro 5730
mp 2511 2915 2915
intro 5732
intro 5733
mp 2513 2915 5734
intro 5735
dne 5736
mp 2511 5731 5737
intro 5738
mp 251 2915 2915
intro 5740
intro 5741
mp 2513 2915 5742
intro 5743
dne 5744
mp 251 5739 5745
intro 5746
mp 2514 5747 2915
mp 4356 2915 5748
intro 5749
gen 5750
mp 2516 2915 5751
intro 5752
dne 5753
mp 4330 2915 5754
intro 5755
gen 5756
mp 2519 2915 5757
intro 5758
dne 5759
intro 5760
intro 5761
gen 5762
gen 5763
gen 5764
gen 5765
gen 5766
gen 5767
gen 5768
mp 2628 4305 5769
intro 5770
imp 5194 89
= 366 112
imp 5773 89
all 5774
imp 5775 89
imp 5776 191
= 113 263
imp 5778 89
all 5779
imp 5780 89
= 1963 305
imp 1699 2040
imp 5783 89
imp 5784 89
imp 5782 5785
imp 5786 89
imp 5787 89
all 5788
imp 5789 89
imp 5790 89
all 5791
imp 5792 89
imp 5793 89
all 5794
imp 5795 89
imp 5796 89
all 5797
imp 5798 89
imp 5781 5799
imp 5800 89
imp 5777 5801
imp 5802 89
= 0 59
imp 5804 89
imp 5803 5805
imp 5806 89
imp 5807 89
imp 4661 5808
imp 5809 89
imp 5810 89
all 5811
imp 5812 89
imp 5813 89
all 5814
imp 5815 89
imp 5194 5816
imp 5772 606
imp 5818 89
imp 5817 5819
imp 5820 89
spec 2382 0 2915
mp 5194 2915 2915
intro 5823
dne 5824
intro 5825
mp 5817 2915 5826
refl 0
law 5828
intro 5829
mp 5818 5827 5830
intro 5831
mp 5821 5822 5832
intro 5833
mp 2384 2915 5834
intro 5835
imp 2375 89
all 5837
* 404 305
s 5839
= 169 5840
imp 5841 89
all 5842
imp 5843 89
* 1 5840
+ 5845 17
= 292 5846
imp 5847 89
all 5848
imp 5849 89
imp 5850 89
imp 5844 5851
imp 5852 89
= 1311 127
imp 5854 89
all 5855
imp 5856 89
imp 5857 191
= 128 652
imp 5859 89
all 5860
imp 5861 89
= 1674 275
imp 1359 2253
imp 5864 89
imp 5865 89
imp 5863 5866
imp 5867 89
imp 5868 89
all 5869
imp 5870 89
imp 5871 89
all 5872
imp 5873 89
imp 5874 89
all 5875
imp 5876 89
imp 5877 89
all 5878
imp 5879 89
imp 5862 5880
imp 5881 89
imp 5858 5882
imp 5883 89
imp 5884 502
imp 5885 89
imp 5886 89
imp 5853 5887
imp 5888 89
imp 5889 89
all 5890
imp 5891 89
imp 5892 89
all 5893
imp 5894 89
imp 5895 89
all 5896
imp 5897 89
imp 3077 2277
imp 5899 89
imp 5900 89
all 5901
imp 5902 89
imp 5903 89
all 5904
imp 5905 89
imp 5906 89
all 5907
imp 5908 89
all 5909
= 282 2242
imp 5911 89
all 5912
imp 5913 89
imp 5914 89
imp 2240 5915
imp 5916 89
imp 5917 2277
imp 5918 89
imp 5919 89
all 5920
imp 5921 89
imp 5922 89
all 5923
imp 5924 89
imp 5925 89
all 5926
imp 5927 89
all 5928
all 5929
spec 2291 127 2915
spec 5930 112 5931
spec 5910 17 5932
spec 5898 1 5933
imp 3061 89
spec 3060 1 2915
intro 2915
mp 2376 2915 5937
mp 2293 2915 2915
intro 5939
dne 5940
intro 5941
mp 2378 5938 5942
intro 5943
mp 2381 5936 5944
intro 5945
mp 5935 2915 5946
intro 5947
gen 5948
mp 5838 5934 5949
intro 5950
dne 5951
mp 2384 2915 5952
intro 5953
mp 5772 5836 5954
intro 5955
dne 5956
gen 5957
gen 5958
gen 5959
gen 5960
gen 5961
mp 2389 5771 5962
intro 5963
imp 1180 89
all 5965
imp 4373 89
all 5967
imp 5968 89
= 652 335
imp 5970 89
all 5971
imp 5972 89
imp 5973 89
imp 333 5974
imp 5975 89
imp 5976 89
all 5977
imp 5978 89
all 5979
spec 604 112 2915
spec 5980 17 5981
spec 5969 1 5982
* 274 652
s 5984
= 169 5985
imp 5986 89
all 5987
imp 5988 89
* 1 5985
+ 5990 17
= 305 5991
imp 5992 89
all 5993
imp 5994 89
imp 5995 89
imp 5989 5996
imp 5997 89
= 2309 263
imp 5999 89
all 6000
imp 6001 89
imp 6002 191
= 300 442
imp 6004 89
all 6005
imp 6006 89
= 306 292
imp 2343 479
imp 6009 89
imp 6010 89
imp 6008 6011
imp 6012 89
imp 6013 89
all 6014
imp 6015 89
imp 6016 89
all 6017
imp 6018 89
imp 6019 89
all 6020
imp 6021 89
imp 6022 89
all 6023
imp 6024 89
imp 6007 6025
imp 6026 89
imp 6003 6027
imp 6028 89
imp 6029 502
imp 6030 89
imp 6031 89
imp 5998 6032
imp 6033 89
imp 6034 89
all 6035
imp 6036 89
imp 6037 89
all 6038
imp 6039 89
imp 6040 89
all 6041
imp 6042 89
imp 2061 89
all 6044
= 366 17
imp 6046 89
all 6047
imp 6048 89
imp 6049 191
= 25 263
imp 6051 89
all 6052
imp 6053 89
= 1251 305
imp 1699 1927
imp 6056 89
imp 6057 89
imp 6055 6058
imp 6059 89
imp 6060 89
all 6061
imp 6062 89
imp 6063 89
all 6064
imp 6065 89
imp 6066 89
all 6067
imp 6068 89
imp 6069 89
all 6070
imp 6071 89
imp 6054 6072
imp 6073 89
imp 6050 6074
imp 6075 89
imp 6076 89
all 6077
imp 6078 89
spec 2233 17 2915
spec 6079 5 6080
* 443 305
s 6082
= 169 6083
imp 6084 89
all 6085
imp 6086 89
* 1 6083
+ 6088 17
= 292 6089
imp 6090 89
all 6091
imp 6092 89
imp 6093 89
imp 6087 6094
imp 6095 89
imp 1315 191
imp 1359 3497
imp 6098 89
imp 6099 89
imp 1324 6100
imp 6101 89
imp 6102 89
all 6103
imp 6104 89
imp 6105 89
all 6106
imp 6107 89
imp 6108 89
all 6109
imp 6110 89
imp 6111 89
all 6112
imp 6113 89
imp 1322 6114
imp 6115 89
imp 6097 6116
imp 6117 89
imp 6118 502
imp 6119 89
imp 6120 89
imp 6096 6121
imp 6122 89
imp 6123 89
all 6124
imp 6125 89
imp 6126 89
all 6127
imp 6128 89
imp 6129 89
all 6130
imp 6131 89
= 805 59
imp 6133 89
imp 6029 6134
imp 6135 89
imp 6136 89
imp 5998 6137
imp 6138 89
imp 6139 89
all 6140
imp 6141 89
imp 6142 89
all 6143
imp 6144 89
spec 6130 59 2915
= 441 2236
imp 6147 89
all 6148
imp 6149 89
+ 2241 112
= 652 6151
imp 6152 89
all 6153
imp 6154 89
imp 6155 89
imp 6150 6156
imp 6157 89
= 69 70
imp 6159 89
imp 2274 6160
imp 6161 89
imp 6162 89
imp 6158 6163
imp 6164 89
imp 6165 89
all 6166
imp 6167 89
spec 6143 5 2915
= 59 59
imp 6170 89
imp 2061 6171
imp 6172 89
imp 6173 89
imp 5166 6174
imp 6175 89
spec 6166 1 2915
mp 5166 2915 2915
mp 2061 2915 2915
refl 59
law 6180
mp 6170 6179 6181
intro 6182
mp 6173 6178 6183
intro 6184
mp 6176 6177 6185
intro 6186
mp 6168 6169 6187
intro 6188
mp 6145 6146 6189
intro 6190
mp 6132 2915 6191
intro 6192
gen 6193
mp 6045 6081 6194
intro 6195
dne 6196
mp 6043 2915 6197
intro 6198
gen 6199
mp 5966 5983 6200
intro 6201
dne 6202
gen 6203
gen 6204
gen 6205
gen 6206
mp 2292 5964 6207
intro 6208
= 5028 17
imp 6210 89
all 6211
imp 6212 89
imp 6213 191
= 25 256
imp 6215 89
all 6216
imp 6217 89
= 1251 443
= 366 2115
imp 6220 89
all 6221
imp 6222 89
+ 2120 263
= 17 6224
imp 6225 89
all 6226
imp 6227 89
imp 6228 89
imp 6223 6229
imp 6230 89
imp 6231 89
imp 2112 6232
imp 6233 89
imp 6234 89
imp 322 6235
imp 6236 89
imp 6237 89
all 6238
imp 6239 89
imp 6240 89
all 6241
imp 6242 89
imp 6243 1927
imp 6244 89
imp 6245 89
imp 6219 6246
imp 6247 89
imp 6248 89
all 6249
imp 6250 89
imp 6251 89
all 6252
imp 6253 89
imp 6254 89
all 6255
imp 6256 89
imp 6257 89
all 6258
imp 6259 89
imp 6218 6260
imp 6261 89
imp 6214 6262
imp 6263 89
imp 6264 89
all 6265
imp 6266 89
all 6267
imp 2233 6268
all 6269
imp 736 191
= 25 0
imp 6272 89
all 6273
imp 6274 89
= 1251 0
= 366 238
imp 6277 89
all 6278
imp 6279 89
+ 243 263
= 17 6281
imp 6282 89
all 6283
imp 6284 89
imp 6285 89
imp 6280 6286
imp 6287 89
imp 6288 89
imp 720 6289
imp 6290 89
imp 6291 89
imp 322 6292
imp 6293 89
imp 6294 89
all 6295
imp 6296 89
imp 6297 89
all 6298
imp 6299 89
imp 6300 1927
imp 6301 89
imp 6302 89
imp 6276 6303
imp 6304 89
imp 6305 89
all 6306
imp 6307 89
imp 6308 89
all 6309
imp 6310 89
imp 6311 89
all 6312
imp 6313 89
imp 6314 89
all 6315
imp 6316 89
imp 6275 6317
imp 6318 89
imp 6271 6319
imp 6320 89
imp 6321 89
all 6322
imp 6323 89
all 6324
ind 2233
imp 740 606
imp 216 89
all 6328
imp 6329 89
= 608 0
imp 6300 689
imp 6332 89
imp 6333 89
imp 6331 6334
imp 6335 89
imp 6336 89
all 6337
imp 6338 89
imp 6339 89
all 6340
imp 6341 89
imp 6342 89
all 6343
imp 6344 89
imp 6345 89
all 6346
imp 6347 89
imp 6330 6348
imp 6349 89
imp 6327 6350
imp 6351 89
spec 6322 0 2915
imp 740 6352
spec 712 0 2915
spec 6354 1 6355
= 0 1
imp 6357 89
imp 6358 740
imp 97 6359
spec 210 0 2915
spec 6360 1 6361
spec 97 1 2915
mp 97 6362 6363
subst 191 0 1 2915 5829
mp 191 2915 6365
intro 6366
mp 6358 6364 6367
mp 740 6356 6368
mp 6352 6353 6369
intro 6370
mp 6324 2915 6371
intro 6372
imp 740 1438
imp 6300 2072
imp 6375 89
imp 6376 89
imp 6331 6377
imp 6378 89
imp 6379 89
all 6380
imp 6381 89
imp 6382 89
all 6383
imp 6384 89
imp 6385 89
all 6386
imp 6387 89
imp 6388 89
all 6389
imp 6390 89
imp 6330 6391
imp 6392 89
imp 6374 6393
imp 6394 89
spec 6322 51 2915
subst 5194 1 0 2915 5196
spec 1519 0 2915
subst 6395 0 1 6397 6398
mp 6395 6396 6399
intro 6400
mp 6324 2915 6401
intro 6402
mp 192 6373 6403
intro 6404
dne 6405
gen 6406
mp 6325 6326 6407
spec 198 1 2915
mp 192 6409 2915
= 2165 112
imp 6411 89
all 6412
imp 6413 89
imp 6414 191
= 113 404
imp 6416 89
all 6417
imp 6418 89
= 1963 653
imp 2199 2040
imp 6421 89
imp 6422 89
imp 6420 6423
imp 6424 89
imp 6425 89
all 6426
imp 6427 89
imp 6428 89
all 6429
imp 6430 89
imp 6431 89
all 6432
imp 6433 89
imp 6434 89
all 6435
imp 6436 89
imp 6419 6437
imp 6438 89
imp 6415 6439
imp 6440 89
imp 6441 89
all 6442
imp 6443 89
= 405 17
imp 6445 89
all 6446
imp 6447 89
imp 6448 191
= 25 127
imp 6450 89
all 6451
imp 6452 89
= 1251 652
imp 1988 1927
imp 6455 89
imp 6456 89
imp 6454 6457
imp 6458 89
imp 6459 89
all 6460
imp 6461 89
imp 6462 89
all 6463
imp 6464 89
imp 6465 89
all 6466
imp 6467 89
imp 6468 89
all 6469
imp 6470 89
imp 6453 6471
imp 6472 89
imp 6449 6473
imp 6474 89
imp 6475 89
all 6476
spec 6079 1 2915
= 1836 127
imp 6479 89
all 6480
imp 6481 89
imp 6482 191
= 128 274
imp 6484 89
all 6485
imp 6486 89
= 1674 617
imp 1877 2253
imp 6489 89
imp 6490 89
imp 6488 6491
imp 6492 89
imp 6493 89
all 6494
imp 6495 89
imp 6496 89
all 6497
imp 6498 89
imp 6499 89
all 6500
imp 6501 89
imp 6502 89
all 6503
imp 6504 89
imp 6487 6505
imp 6506 89
imp 6483 6507
imp 6508 89
imp 6509 89
all 6510
imp 6511 89
= 366 256
imp 6513 89
all 6514
imp 6515 89
imp 6516 191
= 441 263
imp 6518 89
all 6519
imp 6520 89
= 2104 305
imp 1699 2143
imp 6523 89
imp 6524 89
imp 6522 6525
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
imp 6521 6539
imp 6540 89
imp 6517 6541
imp 6542 89
imp 6543 89
all 6544
= 2309 17
imp 6546 89
all 6547
imp 6548 89
imp 6549 191
= 25 442
imp 6551 89
all 6552
imp 6553 89
= 1251 292
imp 2343 1927
imp 6556 89
imp 6557 89
imp 6555 6558
imp 6559 89
imp 6560 89
all 6561
imp 6562 89
imp 6563 89
all 6564
imp 6565 89
imp 6566 89
all 6567
imp 6568 89
imp 6569 89
all 6570
imp 6571 89
imp 6554 6572
imp 6573 89
imp 6550 6574
imp 6575 89
imp 6576 89
all 6577
imp 6578 89
spec 6579 6 2915
+ 3289 1
= 6581 263
imp 6582 89
all 6583
imp 6584 89
imp 6585 191
= 300 443
imp 6587 89
all 6588
imp 6589 89
= 306 293
= 169 3096
imp 6592 89
all 6593
imp 6594 89
imp 6595 362
all 6596
all 6597
s 1368
* 6599 5
s 6600
= 366 6601
imp 6602 89
all 6603
imp 6604 89
* 1 6601
+ 6606 263
= 17 6607
imp 6608 89
all 6609
imp 6610 89
imp 6611 89
imp 6605 6612
imp 6613 89
imp 6614 89
imp 6598 6615
imp 6616 89
imp 6617 89
imp 322 6618
imp 6619 89
imp 6620 89
all 6621
imp 6622 89
imp 6623 89
all 6624
imp 6625 89
imp 6626 479
imp 6627 89
imp 6628 89
imp 6591 6629
imp 6630 89
imp 6631 89
all 6632
imp 6633 89
imp 6634 89
all 6635
imp 6636 89
imp 6637 89
all 6638
imp 6639 89
imp 6640 89
all 6641
imp 6642 89
imp 6590 6643
imp 6644 89
imp 6586 6645
imp 6646 89
imp 6647 89
all 6648
imp 6649 89
imp 6482 216
imp 1734 1884
imp 6652 89
imp 6653 89
imp 1877 6654
imp 6655 89
imp 6656 89
imp 6488 6657
imp 6658 89
imp 6659 89
all 6660
imp 6661 89
imp 6662 89
all 6663
imp 6664 89
imp 6665 89
all 6666
imp 6667 89
imp 6668 89
all 6669
imp 6670 89
imp 6487 6671
imp 6672 89
imp 6651 6673
imp 6674 89
spec 6648 8 2915
= 6581 5
imp 6677 89
all 6678
imp 6679 89
= 18 0
imp 6680 6681
= 8 443
imp 6683 89
all 6684
imp 6685 89
= 608 293
* 59 4331
= 6688 17
imp 6689 89
imp 470 6690
imp 6691 89
imp 6692 89
imp 680 6693
imp 6694 89
imp 6695 89
imp 6626 6696
imp 6697 89
imp 6698 89
imp 6687 6699
imp 6700 89
imp 6701 89
all 6702
imp 6703 89
imp 6704 89
all 6705
imp 6706 89
imp 6707 89
all 6708
imp 6709 89
imp 6710 89
all 6711
imp 6712 89
imp 6686 6713
imp 6714 89
imp 6682 6715
imp 6716 89
= 1 127
refl 112
law 6719
subst 6718 112 168 2915 6720
imp 5776 1668
imp 1699 2015
imp 6723 89
imp 6724 89
imp 5782 6725
imp 6726 89
imp 6727 89
all 6728
imp 6729 89
imp 6730 89
all 6731
imp 6732 89
imp 6733 89
all 6734
imp 6735 89
imp 6736 89
all 6737
imp 6738 89
imp 5781 6739
imp 6740 89
imp 6722 6741
imp 6742 89
= 17 0
imp 2313 6744
* 59 442
= 6746 17
imp 6747 89
imp 470 6748
imp 6749 89
imp 6750 89
imp 1734 6751
imp 6752 89
imp 6753 89
imp 2343 6754
imp 6755 89
imp 6756 89
imp 2319 6757
imp 6758 89
imp 6759 89
all 6760
imp 6761 89
imp 6762 89
all 6763
imp 6764 89
imp 6765 89
all 6766
imp 6767 89
imp 6768 89
all 6769
imp 6770 89
imp 2318 6771
imp 6772 89
imp 6745 6773
imp 6774 89
= 2309 404
imp 6776 89
all 6777
imp 6778 89
imp 6779 191
= 405 442
imp 6781 89
all 6782
imp 6783 89
= 1774 292
imp 2343 1813
imp 6786 89
imp 6787 89
imp 6785 6788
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
imp 6784 6802
imp 6803 89
imp 6780 6804
imp 6805 89
= 6581 404
imp 6807 89
all 6808
imp 6809 89
imp 6810 6272
= 405 443
imp 6812 89
all 6813
imp 6814 89
= 1774 293
+ 442 127
* 59 6817
= 6818 17
imp 6819 89
imp 470 6820
imp 6821 89
imp 6822 89
imp 1810 6823
imp 6824 89
imp 6825 89
imp 6626 6826
imp 6827 89
imp 6828 89
imp 6816 6829
imp 6830 89
imp 6831 89
all 6832
imp 6833 89
imp 6834 89
all 6835
imp 6836 89
imp 6837 89
all 6838
imp 6839 89
imp 6840 89
all 6841
imp 6842 89
imp 6815 6843
imp 6844 89
imp 6811 6845
imp 6846 89
imp 6806 6847
imp 6775 6848
imp 2540 1668
imp 433 1740
imp 6851 89
imp 6852 89
imp 1359 6853
imp 6854 89
imp 6855 89
imp 2546 6856
imp 6857 89
imp 6858 89
all 6859
imp 6860 89
imp 6861 89
all 6862
imp 6863 89
imp 6864 89
all 6865
imp 6866 89
imp 6867 89
all 6868
imp 6869 89
imp 2545 6870
imp 6871 89
imp 6850 6872
imp 6873 89
= 1311 274
imp 6875 89
all 6876
imp 6877 89
imp 6878 191
= 366 652
imp 6880 89
all 6881
imp 6882 89
+ 617 112
= 6884 275
= 405 1852
imp 6886 89
all 6887
imp 6888 89
+ 1857 127
= 17 6890
imp 6891 89
all 6892
imp 6893 89
imp 6894 89
imp 6889 6895
imp 6896 89
imp 6897 89
imp 1849 6898
imp 6899 89
imp 6900 89
imp 322 6901
imp 6902 89
imp 6903 89
all 6904
imp 6905 89
imp 6906 89
all 6907
imp 6908 89
imp 6909 476
imp 6910 89
imp 6911 89
imp 1359 6912
imp 6913 89
imp 6914 89
imp 6885 6915
imp 6916 89
imp 6917 89
all 6918
imp 6919 89
imp 6920 89
all 6921
imp 6922 89
imp 6923 89
all 6924
imp 6925 89
imp 6926 89
all 6927
imp 6928 89
imp 6883 6929
imp 6930 89
imp 6879 6931
imp 6932 89
+ 3786 1
= 6934 274
imp 6935 89
all 6936
imp 6937 89
imp 6938 216
= 366 653
imp 6940 89
all 6941
imp 6942 89
= 6884 1707
= 169 368
imp 6945 89
all 6946
imp 6947 89
imp 6948 362
all 6949
all 6950
s 1332
* 6952 5
s 6953
= 366 6954
imp 6955 89
all 6956
imp 6957 89
* 1 6954
+ 6959 263
= 17 6960
imp 6961 89
all 6962
imp 6963 89
imp 6964 89
imp 6958 6965
imp 6966 89
imp 6967 89
imp 6951 6968
imp 6969 89
imp 6970 89
imp 322 6971
imp 6972 89
imp 6973 89
all 6974
imp 6975 89
imp 6976 89
all 6977
imp 6978 89
imp 6909 1884
imp 6980 89
imp 6981 89
imp 6979 6982
imp 6983 89
imp 6984 89
imp 6944 6985
imp 6986 89
imp 6987 89
all 6988
imp 6989 89
imp 6990 89
all 6991
imp 6992 89
imp 6993 89
all 6994
imp 6995 89
imp 6996 89
all 6997
imp 6998 89
imp 6943 6999
imp 7000 89
imp 6939 7001
imp 7002 89
imp 6933 7003
imp 6874 7004
all 7005
= 3078 112
imp 7007 89
all 7008
imp 7009 89
imp 7010 1668
= 113 305
imp 7012 89
all 7013
imp 7014 89
= 1963 282
imp 3123 2015
imp 7017 89
imp 7018 89
imp 7016 7019
imp 7020 89
imp 7021 89
all 7022
imp 7023 89
imp 7024 89
all 7025
imp 7026 89
imp 7027 89
all 7028
imp 7029 89
imp 7030 89
all 7031
imp 7032 89
imp 7015 7033
imp 7034 89
imp 7011 7035
imp 7036 89
= 3078 256
imp 7038 89
all 7039
imp 7040 89
imp 7041 191
= 441 305
imp 7043 89
all 7044
imp 7045 89
= 2104 282
imp 3123 2143
imp 7048 89
imp 7049 89
imp 7047 7050
imp 7051 89
imp 7052 89
all 7053
imp 7054 89
imp 7055 89
all 7056
imp 7057 89
imp 7058 89
all 7059
imp 7060 89
imp 7061 89
all 7062
imp 7063 89
imp 7046 7064
imp 7065 89
imp 7042 7066
imp 7067 89
+ 4386 1
= 7069 256
imp 7070 89
all 7071
imp 7072 89
imp 7073 216
= 441 617
imp 7075 89
all 7076
imp 7077 89
= 2104 406
= 169 2820
imp 7080 89
all 7081
imp 7082 89
imp 7083 362
all 7084
all 7085
s 3096
* 7087 5
s 7088
= 366 7089
imp 7090 89
all 7091
imp 7092 89
* 1 7089
+ 7094 263
= 17 7095
imp 7096 89
all 7097
imp 7098 89
imp 7099 89
imp 7093 7100
imp 7101 89
imp 7102 89
imp 7086 7103
imp 7104 89
imp 7105 89
imp 322 7106
imp 7107 89
imp 7108 89
all 7109
imp 7110 89
imp 7111 89
all 7112
imp 7113 89
imp 7114 2202
imp 7115 89
imp 7116 89
imp 7079 7117
imp 7118 89
imp 7119 89
all 7120
imp 7121 89
imp 7122 89
all 7123
imp 7124 89
imp 7125 89
all 7126
imp 7127 89
imp 7128 89
all 7129
imp 7130 89
imp 7078 7131
imp 7132 89
imp 7074 7133
imp 7134 89
imp 7068 7135
imp 7037 7136
all 7137
all 7138
spec 2228 127 2915
spec 7139 17 7140
spec 7006 5 7141
spec 6849 1 7142
mp 6743 7143 2915
mp 6543 7144 2915
subst 6717 168 112 6721 7145
mp 6675 6676 7146
intro 7147
mp 6650 2915 7148
intro 7149
gen 7150
mp 6545 6580 7151
intro 7152
dne 7153
mp 6512 2915 7154
intro 7155
gen 7156
mp 6477 6478 7157
intro 7158
dne 7159
mp 6444 2915 7160
intro 7161
gen 7162
mp 196 6410 7163
intro 7164
dne 7165
mp 6267 2915 7166
intro 7167
+ 346 1
= 7169 5
imp 7170 89
all 7171
imp 7172 89
imp 7173 1438
= 8 168
imp 7175 89
all 7176
imp 7177 89
= 608 274
imp 4405 362
all 7180
all 7181
= 366 4388
imp 7183 89
all 7184
imp 7185 89
+ 4393 263
= 17 7187
imp 7188 89
all 7189
imp 7190 89
imp 7191 89
imp 7186 7192
imp 7193 89
imp 7194 89
imp 7182 7195
imp 7196 89
imp 7197 89
imp 322 7198
imp 7199 89
imp 7200 89
all 7201
imp 7202 89
imp 7203 89
all 7204
imp 7205 89
imp 7206 2072
imp 7207 89
imp 7208 89
imp 7179 7209
imp 7210 89
imp 7211 89
all 7212
imp 7213 89
imp 7214 89
all 7215
imp 7216 89
imp 7217 89
all 7218
imp 7219 89
imp 7220 89
all 7221
imp 7222 89
imp 7178 7223
imp 7224 89
imp 7174 7225
imp 7226 89
spec 6265 51 2915
= 5028 5
imp 7229 89
all 7230
imp 7231 89
imp 7232 1438
= 8 256
imp 7234 89
all 7235
imp 7236 89
= 608 443
imp 6243 2072
imp 7239 89
imp 7240 89
imp 7238 7241
imp 7242 89
imp 7243 89
all 7244
imp 7245 89
imp 7246 89
all 7247
imp 7248 89
imp 7249 89
all 7250
imp 7251 89
imp 7252 89
all 7253
imp 7254 89
imp 7237 7255
imp 7256 89
imp 7233 7257
imp 7258 89
spec 1519 6 2915
subst 7259 0 1 6397 7260
mp 7227 7228 7261
intro 7262
mp 6267 2915 7263
intro 7264
mp 192 7168 7265
intro 7266
dne 7267
gen 7268
intro 7269
gen 7270
mp 6270 6408 7271
mp 2234 6209 7272
intro 7273
imp 1957 89
= 112 17
imp 7276 89
= 112 1
imp 7278 89
imp 7279 5075
imp 1071 7280
spec 210 17 2915
spec 7281 112 7282
= 366 5
imp 7284 89
all 7285
imp 7286 89
imp 7287 89
= 8 263
imp 7289 89
all 7290
imp 7291 89
imp 7288 7292
spec 1523 112 2915
spec 7293 17 7294
mp 7275 7295 2915
mp 1962 7283 7296
= 1 112
refl 17
law 7299
subst 7298 17 112 2915 7300
mp 7276 2915 7301
intro 7302
mp 2580 7297 7303
imp 1840 6681
imp 1810 6693
imp 7306 89
imp 7307 89
imp 1877 7308
imp 7309 89
imp 7310 89
imp 1842 7311
imp 7312 89
imp 7313 89
all 7314
imp 7315 89
imp 7316 89
all 7317
imp 7318 89
imp 7319 89
all 7320
imp 7321 89
imp 7322 89
all 7323
imp 7324 89
imp 1003 7325
imp 7326 89
imp 7305 7327
imp 7328 89
imp 1768 1668
imp 1810 1740
imp 7331 89
imp 7332 89
imp 1699 7333
imp 7334 89
imp 7335 89
imp 1775 7336
imp 7337 89
imp 7338 89
all 7339
imp 7340 89
imp 7341 89
all 7342
imp 7343 89
imp 7344 89
all 7345
imp 7346 89
imp 7347 89
all 7348
imp 7349 89
imp 1773 7350
imp 7351 89
imp 7330 7352
imp 7353 89
imp 1667 6744
imp 1699 6754
imp 7356 89
imp 7357 89
imp 1675 7358
imp 7359 89
imp 7360 89
all 7361
imp 7362 89
imp 7363 89
all 7364
imp 7365 89
imp 7366 89
all 7367
imp 7368 89
imp 7369 89
all 7370
imp 7371 89
imp 1673 7372
imp 7373 89
imp 7355 7374
imp 7375 89
+ 404 5
= 7377 263
= 112 0
imp 6002 7379
* 59 652
= 7381 17
imp 7382 89
imp 470 7383
imp 7384 89
imp 7385 89
imp 433 7386
imp 7387 89
imp 7388 89
imp 2343 7389
imp 7390 89
imp 7391 89
imp 6008 7392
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
imp 6007 7406
imp 7407 89
imp 7380 7408
imp 7409 89
= 2309 274
imp 7411 89
all 7412
imp 7413 89
imp 7414 191
= 366 442
imp 7416 89
all 7417
imp 7418 89
= 6884 292
imp 2343 6912
imp 7421 89
imp 7422 89
imp 7420 7423
imp 7424 89
imp 7425 89
all 7426
imp 7427 89
imp 7428 89
all 7429
imp 7430 89
imp 7431 89
all 7432
imp 7433 89
imp 7434 89
all 7435
imp 7436 89
imp 7419 7437
imp 7438 89
imp 7415 7439
imp 7440 89
= 6581 274
imp 7442 89
all 7443
imp 7444 89
= 113 0
imp 7445 7446
= 366 443
imp 7448 89
all 7449
imp 7450 89
= 6884 293
+ 652 127
* 59 7453
= 7454 17
imp 7455 89
imp 470 7456
imp 7457 89
imp 7458 89
imp 6909 7459
imp 7460 89
imp 7461 89
imp 6626 7462
imp 7463 89
imp 7464 89
imp 7452 7465
imp 7466 89
imp 7467 89
all 7468
imp 7469 89
imp 7470 89
all 7471
imp 7472 89
imp 7473 89
all 7474
imp 7475 89
imp 7476 89
all 7477
imp 7478 89
imp 7451 7479
imp 7480 89
imp 7447 7481
imp 7482 89
imp 7441 7483
imp 7410 7484
imp 7378 7485
+ 274 17
= 7487 442
imp 1315 1668
imp 1395 1740
imp 7490 89
imp 7491 89
imp 1359 7492
imp 7493 89
imp 7494 89
imp 1324 7495
imp 7496 89
imp 7497 89
all 7498
imp 7499 89
imp 7500 89
all 7501
imp 7502 89
imp 7503 89
all 7504
imp 7505 89
imp 7506 89
all 7507
imp 7508 89
imp 1322 7509
imp 7510 89
imp 7489 7511
imp 7512 89
= 1311 443
imp 7514 89
all 7515
imp 7516 89
imp 7517 191
= 2309 652
imp 7519 89
all 7520
imp 7521 89
+ 293 112
= 7523 275
= 405 6601
imp 7525 89
all 7526
imp 7527 89
+ 6606 127
= 17 7529
imp 7530 89
all 7531
imp 7532 89
imp 7533 89
imp 7528 7534
imp 7535 89
imp 7536 89
imp 6598 7537
imp 7538 89
imp 7539 89
imp 322 7540
imp 7541 89
imp 7542 89
all 7543
imp 7544 89
imp 7545 89
all 7546
imp 7547 89
imp 7548 476
imp 7549 89
imp 7550 89
imp 1359 7551
imp 7552 89
imp 7553 89
imp 7524 7554
imp 7555 89
imp 7556 89
all 7557
imp 7558 89
imp 7559 89
all 7560
imp 7561 89
imp 7562 89
all 7563
imp 7564 89
imp 7565 89
all 7566
imp 7567 89
imp 7522 7568
imp 7569 89
imp 7518 7570
imp 7571 89
= 6934 443
imp 7573 89
all 7574
imp 7575 89
imp 7576 216
= 2309 653
imp 7578 89
all 7579
imp 7580 89
= 7523 1707
imp 7548 1884
imp 7583 89
imp 7584 89
imp 6979 7585
imp 7586 89
imp 7587 89
imp 7582 7588
imp 7589 89
imp 7590 89
all 7591
imp 7592 89
imp 7593 89
all 7594
imp 7595 89
imp 7596 89
all 7597
imp 7598 89
imp 7599 89
all 7600
imp 7601 89
imp 7581 7602
imp 7603 89
imp 7577 7604
imp 7605 89
imp 7572 7606
imp 7513 7607
imp 7488 7608
all 7609
+ 443 17
= 7611 652
= 3078 652
imp 7613 89
all 7614
imp 7615 89
imp 7616 1668
= 3714 305
imp 7618 89
all 7619
imp 7620 89
= 3719 282
imp 3744 1740
imp 7623 89
imp 7624 89
imp 3123 7625
imp 7626 89
imp 7627 89
imp 7622 7628
imp 7629 89
imp 7630 89
all 7631
imp 7632 89
imp 7633 89
all 7634
imp 7635 89
imp 7636 89
all 7637
imp 7638 89
imp 7639 89
all 7640
imp 7641 89
imp 7621 7642
imp 7643 89
imp 7617 7644
imp 7645 89
= 3078 653
imp 7647 89
all 7648
imp 7649 89
imp 7650 191
= 1311 305
imp 7652 89
all 7653
imp 7654 89
+ 1707 112
= 7656 282
= 405 6954
imp 7658 89
all 7659
imp 7660 89
+ 6959 127
= 17 7662
imp 7663 89
all 7664
imp 7665 89
imp 7666 89
imp 7661 7667
imp 7668 89
imp 7669 89
imp 6951 7670
imp 7671 89
imp 7672 89
imp 322 7673
imp 7674 89
imp 7675 89
all 7676
imp 7677 89
imp 7678 89
all 7679
imp 7680 89
imp 7681 476
imp 7682 89
imp 7683 89
imp 3123 7684
imp 7685 89
imp 7686 89
imp 7657 7687
imp 7688 89
imp 7689 89
all 7690
imp 7691 89
imp 7692 89
all 7693
imp 7694 89
imp 7695 89
all 7696
imp 7697 89
imp 7698 89
all 7699
imp 7700 89
imp 7655 7701
imp 7702 89
imp 7651 7703
imp 7704 89
= 7069 653
imp 7706 89
all 7707
imp 7708 89
imp 7709 216
= 1311 617
imp 7711 89
all 7712
imp 7713 89
= 7656 406
imp 7681 1884
imp 7716 89
imp 7717 89
imp 7114 7718
imp 7719 89
imp 7720 89
imp 7715 7721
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
imp 7714 7735
imp 7736 89
imp 7710 7737
imp 7738 89
imp 7705 7739
imp 7646 7740
imp 7612 7741
all 7742
all 7743
= 1662 305
imp 3183 1668
imp 395 1743
imp 7747 89
imp 7748 89
imp 3189 7749
imp 7750 89
imp 7751 89
all 7752
imp 7753 89
imp 7754 89
all 7755
imp 7756 89
imp 7757 89
all 7758
imp 7759 89
imp 7760 89
all 7761
imp 7762 89
imp 3188 7763
imp 7764 89
imp 7746 7765
imp 7766 89
= 294 404
imp 7768 89
all 7769
imp 7770 89
imp 7771 191
= 405 292
imp 7773 89
all 7774
imp 7775 89
= 1774 307
imp 395 1813
imp 7778 89
imp 7779 89
imp 7777 7780
imp 7781 89
imp 7782 89
all 7783
imp 7784 89
imp 7785 89
all 7786
imp 7787 89
imp 7788 89
all 7789
imp 7790 89
imp 7791 89
all 7792
imp 7793 89
imp 7776 7794
imp 7795 89
imp 7772 7796
imp 7797 89
+ 2113 1
= 7799 404
imp 7800 89
all 7801
imp 7802 89
imp 7803 216
= 405 293
imp 7805 89
all 7806
imp 7807 89
= 1774 1368
= 169 2668
imp 7810 89
all 7811
imp 7812 89
imp 7813 362
all 7814
all 7815
s 368
* 7817 5
s 7818
= 366 7819
imp 7820 89
all 7821
imp 7822 89
* 1 7819
+ 7824 263
= 17 7825
imp 7826 89
all 7827
imp 7828 89
imp 7829 89
imp 7823 7830
imp 7831 89
imp 7832 89
imp 7816 7833
imp 7834 89
imp 7835 89
imp 322 7836
imp 7837 89
imp 7838 89
all 7839
imp 7840 89
imp 7841 89
all 7842
imp 7843 89
imp 7844 1887
imp 7845 89
imp 7846 89
imp 7809 7847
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
imp 7808 7861
imp 7862 89
imp 7804 7863
imp 7864 89
imp 7798 7865
imp 7767 7866
imp 7745 7867
all 7868
all 7869
all 7870
spec 1915 127 2915
spec 7871 112 7872
spec 7744 1 7873
spec 7610 17 7874
spec 7486 5 7875
mp 2100 7876 2915
mp 7376 7877 2915
mp 7354 7878 2915
mp 7329 2915 7879
intro 7880
gen 7881
mp 2102 7304 7882
intro 7883
dne 7884
mp 2223 2915 7885
intro 7886
imp 1840 191
imp 1877 1813
imp 7889 89
imp 7890 89
imp 1842 7891
imp 7892 89
imp 7893 89
all 7894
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
imp 1003 7905
imp 7906 89
imp 7888 7907
imp 7908 89
= 1 18
= 13 51
= 1 17
= 441 112
imp 7913 89
all 7914
imp 7915 89
imp 7916 1438
= 113 112
imp 7918 89
all 7919
imp 7920 89
= 1963 442
imp 2012 1495
imp 7923 89
imp 7924 89
imp 1286 7925
imp 7926 89
imp 7927 89
imp 7922 7928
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
imp 7939 89
all 7940
imp 7941 89
imp 7921 7942
imp 7943 89
imp 7917 7944
imp 7945 89
imp 7916 1668
imp 1286 2015
imp 7948 89
imp 7949 89
imp 7922 7950
imp 7951 89
imp 7952 89
all 7953
imp 7954 89
imp 7955 89
all 7956
imp 7957 89
imp 7958 89
all 7959
imp 7960 89
imp 7961 89
all 7962
imp 7963 89
imp 7921 7964
imp 7965 89
imp 7947 7966
imp 7967 89
= 405 127
imp 7969 89
all 7970
imp 7971 89
imp 7972 6744
= 128 127
imp 7974 89
all 7975
imp 7976 89
= 1674 652
imp 1988 6754
imp 7979 89
imp 7980 89
imp 7978 7981
imp 7982 89
imp 7983 89
all 7984
imp 7985 89
imp 7986 89
all 7987
imp 7988 89
imp 7989 89
all 7990
imp 7991 89
imp 7992 89
all 7993
imp 7994 89
imp 7977 7995
imp 7996 89
imp 7973 7997
imp 7998 89
imp 7972 191
imp 1988 2253
imp 8001 89
imp 8002 89
imp 7978 8003
imp 8004 89
imp 8005 89
all 8006
imp 8007 89
imp 8008 89
all 8009
imp 8010 89
imp 8011 89
all 8012
imp 8013 89
imp 8014 89
all 8015
imp 8016 89
imp 7977 8017
imp 8018 89
imp 8000 8019
imp 8020 89
= 17 1
imp 8021 8022
imp 7999 8023
= 366 263
imp 8025 89
all 8026
imp 8027 89
imp 8028 1668
= 300 263
imp 8030 89
all 8031
imp 8032 89
= 306 305
imp 1699 6853
imp 8035 89
imp 8036 89
imp 8034 8037
imp 8038 89
imp 8039 89
all 8040
imp 8041 89
imp 8042 89
all 8043
imp 8044 89
imp 8045 89
all 8046
imp 8047 89
imp 8048 89
all 8049
imp 8050 89
imp 8033 8051
imp 8052 89
imp 8029 8053
imp 8054 89
imp 8028 191
imp 1699 479
imp 8057 89
imp 8058 89
imp 8034 8059
imp 8060 89
imp 8061 89
all 8062
imp 8063 89
imp 8064 89
all 8065
imp 8066 89
imp 8067 89
all 8068
imp 8069 89
imp 8070 89
all 8071
imp 8072 89
imp 8033 8073
imp 8074 89
imp 8056 8075
imp 8076 89
imp 8077 104
imp 8055 8078
all 8079
= 2309 112
imp 8081 89
all 8082
imp 8083 89
imp 8084 1668
= 113 442
imp 8086 89
all 8087
imp 8088 89
= 1963 292
imp 2343 2015
imp 8091 89
imp 8092 89
imp 8090 8093
imp 8094 89
imp 8095 89
all 8096
imp 8097 89
imp 8098 89
all 8099
imp 8100 89
imp 8101 89
all 8102
imp 8103 89
imp 8104 89
all 8105
imp 8106 89
imp 8089 8107
imp 8108 89
imp 8085 8109
imp 8110 89
imp 8084 191
imp 2343 2040
imp 8113 89
imp 8114 89
imp 8090 8115
imp 8116 89
imp 8117 89
all 8118
imp 8119 89
imp 8120 89
all 8121
imp 8122 89
imp 8123 89
all 8124
imp 8125 89
imp 8126 89
all 8127
imp 8128 89
imp 8089 8129
imp 8130 89
imp 8112 8131
imp 8132 89
imp 8133 104
imp 8111 8134
all 8135
all 8136
spec 2066 17 2915
spec 8137 17 8138
spec 8080 5 8139
spec 8024 51 8140
= 7 127
imp 8142 89
all 8143
imp 8144 89
imp 8145 6744
= 1674 127
imp 1465 6754
imp 8148 89
imp 8149 89
imp 8147 8150
imp 8151 89
imp 8152 89
all 8153
imp 8154 89
imp 8155 89
all 8156
imp 8157 89
imp 8158 89
all 8159
imp 8160 89
imp 8161 89
all 8162
imp 8163 89
imp 1071 8164
imp 8165 89
imp 8146 8166
imp 8167 89
subst 8168 112 17 2915 2915
mp 7968 8141 8169
spec 2093 17 2915
mp 7946 8170 8171
refl 5
law 8173
subst 7912 5 51 8172 8174
= 231 51
imp 1834 191
imp 1768 8177
imp 6576 191
imp 6549 8179
all 8180
spec 1952 112 2915
spec 8181 168 8182
spec 8178 1 8183
= 7 404
imp 8185 89
all 8186
imp 8187 89
subst 6718 112 17 2915 6720
spec 92 168 2915
subst 8188 17 112 8189 8190
mp 2098 8184 8191
mp 2164 8192 2915
subst 5194 1 0 8193 5196
add0 51
law 8195
subst 8176 0 1 8194 8196
subst 7911 51 5 8175 8197
refl 8
law 8199
subst 7910 8 51 8198 8200
imp 8188 1438
= 1774 127
imp 1810 1495
imp 8204 89
imp 8205 89
imp 1465 8206
imp 8207 89
imp 8208 89
imp 8203 8209
imp 8210 89
imp 8211 89
all 8212
imp 8213 89
imp 8214 89
all 8215
imp 8216 89
imp 8217 89
all 8218
imp 8219 89
imp 8220 89
all 8221
imp 8222 89
imp 5075 8223
imp 8224 89
imp 8202 8225
imp 8226 89
= 256 193
refl 168
law 8229
subst 8228 17 112 8189 8230
spec 2093 168 2915
subst 8227 168 256 8231 8232
subst 7909 51 8 8201 8233
mp 2223 2915 8234
intro 8235
mp 7277 7887 8236
intro 8237
dne 8238
mp 2223 2915 8239
intro 8240
= 13 0
imp 2274 191
imp 1667 8243
spec 8181 17 8182
spec 8244 5 8245
mp 1957 8246 2915
mp 2036 8247 2915
subst 7912 5 0 8248 8174
= 2 0
= 113 256
imp 8251 89
all 8252
imp 8253 89
imp 1071 7287
imp 1667 8255
= 2309 5
imp 8257 89
all 8258
imp 8259 89
imp 108 8260
imp 6549 8261
all 8262
spec 125 256 2915
spec 8263 17 8264
spec 8256 168 8265
mp 1957 8266 2915
spec 102 17 2915
mp 8254 8267 8268
mp 2098 8184 8269
mp 2164 8270 2915
subst 5194 1 0 8271 5196
add0 0
law 8273
subst 8250 0 1 8272 8274
subst 8242 0 5 8249 8275
subst 7910 8 0 8276 8200
= 1836 5
imp 8278 89
all 8279
imp 8280 89
imp 8281 606
= 8 274
imp 8283 89
all 8284
imp 8285 89
= 608 617
imp 1877 689
imp 8288 89
imp 8289 89
imp 8287 8290
imp 8291 89
imp 8292 89
all 8293
imp 8294 89
imp 8295 89
all 8296
imp 8297 89
imp 8298 89
all 8299
imp 8300 89
imp 8301 89
all 8302
imp 8303 89
imp 8286 8304
imp 8305 89
imp 8282 8306
imp 8307 89
imp 8281 8308
spec 712 256 2915
spec 8309 168 8310
= 1836 6
imp 8312 89
all 8313
imp 8314 89
imp 7287 8315
spec 175 256 2915
spec 8316 17 8317
mp 1957 8318 2915
mp 2169 8311 8319
subst 7909 0 8 8277 8320
mp 2223 2915 8321
intro 8322
mp 7275 8241 8323
intro 8324
dne 8325
intro 8326
intro 8327
gen 8328
gen 8329
gen 8330
gen 8331
mp 2229 7274 8332
intro 8333
spec 1249 1 2915
= 169 17
imp 8336 89
all 8337
imp 8338 89
imp 8339 1438
= 25 17
imp 8341 89
all 8342
imp 8343 89
= 1251 263
imp 1310 1495
imp 8346 89
imp 8347 89
imp 644 8348
imp 8349 89
imp 8350 89
imp 8345 8351
imp 8352 89
imp 8353 89
all 8354
imp 8355 89
imp 8356 89
all 8357
imp 8358 89
imp 8359 89
all 8360
imp 8361 89
imp 8362 89
all 8363
imp 8364 89
imp 8344 8365
imp 8366 89
imp 8340 8367
imp 8368 89
* 52 51
= 8370 1
+ 5 0
= 8372 5
+ 17 0
= 8374 17
= 1490 5
imp 8376 7946
imp 1548 8377
imp 1644 8378
imp 1644 8379
imp 8375 8380
+ 112 0
= 8382 112
imp 3450 89
imp 440 8384
imp 8385 89
imp 8386 89
imp 322 8387
imp 8388 89
imp 8389 89
all 8390
imp 8391 89
imp 8392 89
all 8393
imp 8394 89
= 405 445
imp 8396 89
all 8397
imp 8398 89
+ 450 127
= 17 8400
imp 8401 89
all 8402
imp 8403 89
imp 8404 89
imp 8399 8405
imp 8406 89
imp 8407 89
imp 440 8408
imp 8409 89
imp 8410 89
imp 322 8411
imp 8412 89
imp 8413 89
all 8414
imp 8415 89
imp 8416 89
all 8417
imp 8418 89
imp 7972 1438
imp 1734 1495
imp 8421 89
imp 8422 89
imp 1988 8423
imp 8424 89
imp 8425 89
imp 7978 8426
imp 8427 89
imp 8428 89
all 8429
imp 8430 89
imp 8431 89
all 8432
imp 8433 89
imp 8434 89
all 8435
imp 8436 89
imp 8437 89
all 8438
imp 8439 89
imp 7977 8440
imp 8441 89
imp 8420 8442
imp 8443 89
imp 1491 8444
imp 1548 8445
imp 8419 8446
imp 8395 8447
imp 8383 8448
all 8449
+ 127 0
= 8451 127
imp 8028 1438
imp 433 1495
imp 8454 89
imp 8455 89
imp 1699 8456
imp 8457 89
imp 8458 89
imp 8034 8459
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
imp 8033 8473
imp 8474 89
imp 8453 8475
imp 8476 89
imp 1491 8477
imp 1548 8478
imp 680 8479
imp 1465 8480
imp 8452 8481
all 8482
all 8483
= 2309 442
imp 8485 89
all 8486
imp 8487 89
imp 8488 1438
= 1318 442
imp 8490 89
all 8491
imp 8492 89
= 1323 292
imp 1395 1495
imp 8495 89
imp 8496 89
imp 2343 8497
imp 8498 89
imp 8499 89
imp 8494 8500
imp 8501 89
imp 8502 89
all 8503
imp 8504 89
imp 8505 89
all 8506
imp 8507 89
imp 8508 89
all 8509
imp 8510 89
imp 8511 89
all 8512
imp 8513 89
imp 8493 8514
imp 8515 89
imp 8489 8516
imp 8517 89
imp 1491 8518
imp 470 8519
imp 1310 8520
imp 644 8521
imp 8345 8522
all 8523
all 8524
all 8525
= 1311 652
imp 8527 89
all 8528
imp 8529 89
imp 8530 1316
= 3714 652
imp 8532 89
all 8533
imp 8534 89
= 3719 275
imp 3744 1401
imp 8537 89
imp 8538 89
imp 1359 8539
imp 8540 89
imp 8541 89
imp 8536 8542
imp 8543 89
imp 8544 89
all 8545
imp 8546 89
imp 8547 89
all 8548
imp 8549 89
imp 8550 89
all 8551
imp 8552 89
imp 8553 89
all 8554
imp 8555 89
imp 8535 8556
imp 8557 89
imp 8531 8558
imp 8559 89
imp 472 8560
imp 470 8561
imp 2012 8562
imp 1286 8563
imp 7922 8564
all 8565
all 8566
all 8567
all 8568
imp 3488 1316
imp 3123 1404
imp 8571 89
imp 8572 89
imp 3494 8573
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
imp 8584 89
all 8585
imp 8586 89
imp 3493 8587
imp 8588 89
imp 8570 8589
imp 8590 89
imp 472 8591
imp 470 8592
imp 1310 8593
imp 1988 8594
imp 6454 8595
all 8596
all 8597
all 8598
all 8599
all 8600
spec 1436 5 2915
spec 8601 5 8602
spec 8569 51 8603
spec 8526 0 8604
spec 8484 1 8605
spec 8450 1 8606
spec 8381 51 8607
add0 5
law 8609
mp 8373 8608 8610
mp 1205 8611 2915
mp 1205 8612 2915
mp 732 8613 2915
* 5 51
* 8615 51
= 8616 1
spec 53 1 2915
= 8616 52
refl 8370
law 8620
subst 8619 52 1 8618 8621
subst 8617 52 1 8618 8622
mp 8371 8614 8623
mp 8369 2915 8624
intro 8625
gen 8626
mp 1248 8335 8627
intro 8628
dne 8629
gen 8630
mp 2094 8334 8631
intro 8632
= 441 619
imp 8634 89
all 8635
imp 8636 89
+ 624 112
= 17 8638
imp 8639 89
all 8640
imp 8641 89
imp 8642 89
imp 8637 8643
imp 8644 89
imp 8645 89
imp 616 8646
imp 8647 89
imp 8648 89
imp 322 8649
imp 8650 89
imp 8651 89
all 8652
imp 8653 89
imp 8654 89
all 8655
imp 8656 89
imp 8657 89
all 8658
spec 1249 127 2915
= 127 112
imp 470 89
all 8662
spec 1249 17 2915
= 263 127
= 69 193
imp 8666 89
all 8667
= 59 0
imp 8669 89
spec 198 59 2915
imp 740 6358
spec 189 0 2915
spec 8672 59 8673
= 231 148
imp 8675 89
all 8676
imp 8677 89
imp 740 8678
imp 934 8679
spec 747 5 2915
spec 8680 1 8681
= 441 1709
imp 8683 89
all 8684
imp 8685 89
+ 1714 112
= 17 8687
imp 8688 89
all 8689
imp 8690 89
imp 8691 89
imp 8686 8692
imp 8693 89
imp 8694 89
imp 1706 8695
imp 8696 89
imp 8697 89
imp 322 8698
imp 8699 89
imp 8700 89
all 8701
imp 8702 89
imp 8703 89
all 8704
imp 8705 89
imp 8706 740
spec 1918 442 2915
spec 8707 5 8708
mp 2012 8709 2915
mp 736 8682 8710
= 441 655
imp 8712 89
all 8713
imp 8714 89
+ 660 112
= 17 8716
imp 8717 89
all 8718
imp 8719 89
imp 8720 89
imp 8715 8721
imp 8722 89
imp 8723 89
imp 651 8724
imp 8725 89
imp 8726 89
imp 322 8727
imp 8728 89
imp 8729 89
all 8730
imp 8731 89
imp 8732 89
all 8733
imp 8734 89
imp 8735 740
spec 1918 112 2915
spec 8736 1 8737
mp 470 8738 2915
mp 740 8711 8739
mp 744 8674 8740
= 1 69
subst 8742 59 0 2915 6181
mp 5804 8741 8743
intro 8744
mp 8670 8671 8745
= 442 263
* 442 193
* 263 193
= 8748 8749
* 652 193
= 8751 8748
= 652 442
imp 8752 8753
* 305 193
= 8755 221
= 305 5
imp 8756 8757
all 8758
spec 229 442 2915
spec 8759 263 8760
spec 8754 1 8761
* 652 1
* 442 1
= 8763 8764
* 652 805
= 8766 1
* 69 442
* 263 69
* 805 652
= 8770 1
= 127 1
* 69 263
* 805 442
= 8774 1
* 17 263
* 5 8776
* 442 805
= 1 8778
= 8778 1
* 5 17
* 263 8781
* 17 112
* 442 8783
= 8784 1
* 263 17
* 5 8786
* 442 112
* 17 8788
= 8789 70
* 1 442
= 8764 8791
spec 66 263 2915
spec 8792 17 8793
refl 8787
law 8795
subst 8790 8786 8776 8794 8796
* 5 263
* 8798 17
* 17 442
* 8800 1
* 17 8764
= 8801 8802
* 148 1
* 112 59
= 8804 8805
all 8806
spec 86 5 2915
spec 8807 263 8808
spec 8803 17 8809
* 263 5
* 8811 17
* 442 17
* 8813 112
* 1 112
= 8814 8815
spec 8792 5 8793
refl 8812
law 8818
subst 8816 8811 8798 8817 8819
= 1 8814
* 8813 1
* 442 70
= 8822 8823
* 652 5
* 8825 1
* 652 59
= 8826 8827
all 8828
spec 86 263 2915
spec 8829 5 8830
spec 8824 17 8831
subst 8821 8812 8782 8832 8819
subst 8785 8812 8799 8820 8833
subst 8785 8799 8787 8810 8834
subst 8785 8787 8777 8797 8835
= 8778 8764
= 749 8815
spec 66 17 2915
spec 8838 5 8839
refl 8769
law 8841
subst 8837 69 8781 8840 8842
subst 8780 8782 8777 8836 8843
subst 8779 8769 8777 8844 8842
* 8781 263
* 8783 1
* 17 749
= 8847 8848
spec 8807 17 8808
spec 8849 263 8850
= 8774 8791
refl 8773
law 8853
subst 8852 69 8781 8840 8854
subst 8775 8846 8777 8851 8855
subst 8775 8777 8769 8845 8856
= 1 8774
= 2309 408
imp 8859 89
all 8860
imp 8861 89
+ 413 442
= 17 8863
imp 8864 89
all 8865
imp 8866 89
imp 8867 89
imp 8862 8868
imp 8869 89
imp 8870 89
imp 403 8871
imp 8872 89
imp 8873 89
imp 322 8874
imp 8875 89
imp 8876 89
all 8877
imp 8878 89
imp 8879 89
all 8880
imp 8881 89
= 7453 305
= 294 305
imp 8884 89
all 8885
imp 8886 89
imp 8887 5573
+ 305 1
= 8889 292
imp 8890 89
all 8891
imp 8892 89
+ 282 112
= 8894 307
= 405 3098
imp 8896 89
all 8897
imp 8898 89
+ 3103 127
= 17 8900
imp 8901 89
all 8902
imp 8903 89
imp 8904 89
imp 8899 8905
imp 8906 89
imp 8907 89
imp 3095 8908
imp 8909 89
imp 8910 89
imp 322 8911
imp 8912 89
imp 8913 89
all 8914
imp 8915 89
imp 8916 89
all 8917
imp 8918 89
* 59 292
= 8920 17
imp 8921 89
imp 470 8922
imp 8923 89
imp 8924 89
imp 8919 8925
imp 8926 89
imp 8927 89
imp 395 8928
imp 8929 89
imp 8930 89
imp 8895 8931
imp 8932 89
imp 8933 89
all 8934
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
imp 8893 8945
imp 8946 89
imp 8888 8947
imp 8948 89
= 2801 292
imp 8950 89
all 8951
imp 8952 89
= 442 0
imp 8953 8954
+ 292 1
= 8956 275
imp 8957 89
all 8958
imp 8959 89
+ 307 112
= 8961 396
= 405 370
imp 8963 89
all 8964
imp 8965 89
+ 375 127
= 17 8967
imp 8968 89
all 8969
imp 8970 89
imp 8971 89
imp 8966 8972
imp 8973 89
imp 8974 89
imp 365 8975
imp 8976 89
imp 8977 89
imp 322 8978
imp 8979 89
imp 8980 89
all 8981
imp 8982 89
imp 8983 89
all 8984
imp 8985 89
* 59 275
= 8987 17
imp 8988 89
imp 470 8989
imp 8990 89
imp 8991 89
imp 8986 8992
imp 8993 89
imp 8994 89
imp 2847 8995
imp 8996 89
imp 8997 89
imp 8962 8998
imp 8999 89
imp 9000 89
all 9001
imp 9002 89
imp 9003 89
all 9004
imp 9005 89
imp 9006 89
all 9007
imp 9008 89
imp 9009 89
all 9010
imp 9011 89
imp 8960 9012
imp 9013 89
imp 8955 9014
imp 9015 89
+ 305 263
= 9017 292
= 1311 1370
imp 9019 89
all 9020
imp 9021 89
+ 1375 652
= 17 9023
imp 9024 89
all 9025
imp 9026 89
imp 9027 89
imp 9022 9028
imp 9029 89
imp 9030 89
imp 1367 9031
imp 9032 89
imp 9033 89
imp 322 9034
imp 9035 89
imp 9036 89
all 9037
imp 9038 89
imp 9039 89
all 9040
imp 9041 89
* 749 442
= 9043 127
imp 8657 9044
imp 8882 9045
imp 9042 9046
imp 9018 9047
imp 9016 9048
= 2649 275
imp 9050 89
all 9051
imp 9052 89
= 652 0
imp 9053 9054
= 5503 282
imp 9056 89
all 9057
imp 9058 89
= 5508 1360
* 59 282
= 9061 17
imp 9062 89
imp 470 9063
imp 9064 89
imp 9065 89
imp 5533 9066
imp 9067 89
imp 9068 89
imp 2695 9069
imp 9070 89
imp 9071 89
imp 9060 9072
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
imp 9083 89
all 9084
imp 9085 89
imp 9059 9086
imp 9087 89
imp 9055 9088
imp 9089 89
+ 292 442
= 9091 275
= 3078 1334
imp 9093 89
all 9094
imp 9095 89
+ 1339 305
= 17 9097
imp 9098 89
all 9099
imp 9100 89
imp 9101 89
imp 9096 9102
imp 9103 89
imp 9104 89
imp 1331 9105
imp 9106 89
imp 9107 89
imp 322 9108
imp 9109 89
imp 9110 89
all 9111
imp 9112 89
imp 9113 89
all 9114
imp 9115 89
= 441 1261
imp 9117 89
all 9118
imp 9119 89
+ 1266 112
= 17 9121
imp 9122 89
all 9123
imp 9124 89
imp 9125 89
imp 9120 9126
imp 9127 89
imp 9128 89
imp 1259 9129
imp 9130 89
imp 9131 89
imp 322 9132
imp 9133 89
imp 9134 89
all 9135
imp 9136 89
imp 9137 89
all 9138
imp 9139 89
= 7381 263
imp 9140 9141
imp 1395 9142
imp 9116 9143
imp 9092 9144
imp 9090 9145
all 9146
= 2410 282
imp 9148 89
all 9149
imp 9150 89
= 305 0
imp 9151 9152
= 5234 307
imp 9154 89
all 9155
imp 9156 89
= 5239 367
* 59 307
= 9159 17
imp 9160 89
imp 470 9161
imp 9162 89
imp 9163 89
imp 5264 9164
imp 9165 89
imp 9166 89
imp 2457 9167
imp 9168 89
imp 9169 89
imp 9158 9170
imp 9171 89
imp 9172 89
all 9173
imp 9174 89
imp 9175 89
all 9176
imp 9177 89
imp 9178 89
all 9179
imp 9180 89
imp 9181 89
all 9182
imp 9183 89
imp 9157 9184
imp 9185 89
imp 9153 9186
imp 9187 89
+ 275 652
= 9189 282
imp 8706 1397
imp 3744 9191
imp 3123 9192
imp 9190 9193
imp 9188 9194
all 9195
all 9196
= 3325 307
imp 9198 89
all 9199
imp 9200 89
= 292 0
imp 9201 9202
= 5369 396
imp 9204 89
all 9205
imp 9206 89
= 5374 2819
* 59 396
= 9209 17
imp 9210 89
imp 470 9211
imp 9212 89
imp 9213 89
imp 5399 9214
imp 9215 89
imp 9216 89
imp 3371 9217
imp 9218 89
imp 9219 89
imp 9208 9220
imp 9221 89
imp 9222 89
all 9223
imp 9224 89
imp 9225 89
all 9226
imp 9227 89
imp 9228 89
all 9229
imp 9230 89
imp 9231 89
all 9232
imp 9233 89
imp 9207 9234
imp 9235 89
imp 9203 9236
imp 9237 89
imp 470 8921
imp 8919 9239
imp 395 9240
imp 8895 9241
imp 9238 9242
all 9243
all 9244
all 9245
= 3583 396
imp 9247 89
all 9248
imp 9249 89
imp 9250 1316
+ 396 1
= 9252 1360
imp 9253 89
all 9254
imp 9255 89
+ 2819 112
= 9257 323
= 405 3346
imp 9259 89
all 9260
imp 9261 89
+ 3351 127
= 17 9263
imp 9264 89
all 9265
imp 9266 89
imp 9267 89
imp 9262 9268
imp 9269 89
imp 9270 89
imp 3343 9271
imp 9272 89
imp 9273 89
imp 322 9274
imp 9275 89
imp 9276 89
all 9277
imp 9278 89
imp 9279 89
all 9280
imp 9281 89
imp 9282 1401
imp 9283 89
imp 9284 89
imp 3629 9285
imp 9286 89
imp 9287 89
imp 9258 9288
imp 9289 89
imp 9290 89
all 9291
imp 9292 89
imp 9293 89
all 9294
imp 9295 89
imp 9296 89
all 9297
imp 9298 89
imp 9299 89
all 9300
imp 9301 89
imp 9256 9302
imp 9303 89
imp 9251 9304
imp 9305 89
imp 8986 1650
imp 2847 9307
imp 8962 9308
imp 9306 9309
all 9310
all 9311
all 9312
all 9313
imp 4771 1316
imp 3885 1404
imp 9316 89
imp 9317 89
imp 4777 9318
imp 9319 89
imp 9320 89
all 9321
imp 9322 89
imp 9323 89
all 9324
imp 9325 89
imp 9326 89
all 9327
imp 9328 89
imp 9329 89
all 9330
imp 9331 89
imp 4776 9332
imp 9333 89
imp 9315 9334
imp 9335 89
= 1251 1360
imp 2695 1651
imp 9337 9338
imp 9336 9339
all 9340
all 9341
all 9342
all 9343
all 9344
spec 1660 305 2915
spec 9345 652 9346
spec 9314 263 9347
spec 9246 127 9348
spec 9197 112 9349
spec 9147 17 9350
spec 9049 5 9351
mp 8949 9352 2915
mp 8883 9353 2915
mp 8882 9354 2915
mp 1988 9355 2915
mp 680 9356 2915
subst 8858 8773 112 9357 8854
subst 8772 8773 8769 8857 9358
imp 8887 8954
imp 8919 8992
imp 9361 89
imp 9362 89
imp 395 9363
imp 9364 89
imp 9365 89
imp 8895 9366
imp 9367 89
imp 9368 89
all 9369
imp 9370 89
imp 9371 89
all 9372
imp 9373 89
imp 9374 89
all 9375
imp 9376 89
imp 9377 89
all 9378
imp 9379 89
imp 8893 9380
imp 9381 89
imp 9360 9382
imp 9383 89
imp 8953 9054
imp 8986 9066
imp 9386 89
imp 9387 89
imp 2847 9388
imp 9389 89
imp 9390 89
imp 8962 9391
imp 9392 89
imp 9393 89
all 9394
imp 9395 89
imp 9396 89
all 9397
imp 9398 89
imp 9399 89
all 9400
imp 9401 89
imp 9402 89
all 9403
imp 9404 89
imp 8960 9405
imp 9406 89
imp 9385 9407
imp 9408 89
* 749 652
= 9410 127
imp 8657 9411
imp 8882 9412
imp 9042 9413
imp 9018 9414
imp 9409 9415
imp 9053 9152
imp 5533 9164
imp 9418 89
imp 9419 89
imp 2695 9420
imp 9421 89
imp 9422 89
imp 9060 9423
imp 9424 89
imp 9425 89
all 9426
imp 9427 89
imp 9428 89
all 9429
imp 9430 89
imp 9431 89
all 9432
imp 9433 89
imp 9434 89
all 9435
imp 9436 89
imp 9059 9437
imp 9438 89
imp 9417 9439
imp 9440 89
= 1396 263
imp 9140 9442
imp 1395 9443
imp 9116 9444
imp 9092 9445
imp 9441 9446
all 9447
imp 9151 9202
imp 5264 9214
imp 9450 89
imp 9451 89
imp 2457 9452
imp 9453 89
imp 9454 89
imp 9158 9455
imp 9456 89
imp 9457 89
all 9458
imp 9459 89
imp 9460 89
all 9461
imp 9462 89
imp 9463 89
all 9464
imp 9465 89
imp 9466 89
all 9467
imp 9468 89
imp 9157 9469
imp 9470 89
imp 9449 9471
imp 9472 89
imp 8706 8921
imp 3744 9474
imp 3123 9475
imp 9190 9476
imp 9473 9477
all 9478
all 9479
= 275 0
imp 9201 9481
* 59 1360
= 9483 17
imp 9484 89
imp 470 9485
imp 9486 89
imp 9487 89
imp 5399 9488
imp 9489 89
imp 9490 89
imp 3371 9491
imp 9492 89
imp 9493 89
imp 9208 9494
imp 9495 89
imp 9496 89
all 9497
imp 9498 89
imp 9499 89
all 9500
imp 9501 89
imp 9502 89
all 9503
imp 9504 89
imp 9505 89
all 9506
imp 9507 89
imp 9207 9508
imp 9509 89
imp 9482 9510
imp 9511 89
imp 470 8988
imp 8919 9513
imp 395 9514
imp 8895 9515
imp 9512 9516
all 9517
all 9518
all 9519
spec 9314 442 9347
spec 9520 127 9521
spec 9480 112 9522
spec 9448 17 9523
spec 9416 5 9524
mp 9384 9525 2915
mp 8883 9526 2915
mp 8882 9527 2915
mp 1988 9528 2915
mp 680 9529 2915
subst 8771 112 8769 9359 9530
* 5 8800
= 1 8770
* 8781 442
spec 8849 442 8850
* 1 652
= 8770 9536
refl 8768
law 9538
subst 9537 69 8781 8840 9539
subst 8771 9534 9532 9535 9540
subst 9533 8768 9532 9541 9539
* 442 8781
* 652 8783
= 9544 1
* 5 8813
* 652 112
* 17 9547
= 9548 70
= 8763 9536
spec 66 442 2915
spec 9550 17 9551
refl 9546
law 9553
subst 9549 8813 8800 9552 9554
* 5 442
* 9556 17
* 17 652
* 9558 1
* 17 8763
= 9559 9560
spec 8807 442 8808
spec 9561 17 9562
* 442 5
* 9564 17
* 652 17
* 9566 112
= 9567 8815
spec 9550 5 9551
refl 9565
law 9570
subst 9568 9564 9556 9569 9571
= 1 9567
* 9566 1
* 652 70
= 9574 9575
* 305 5
* 9577 1
* 305 59
= 9578 9579
all 9580
spec 86 442 2915
spec 9581 5 9582
spec 9576 17 9583
subst 9573 9565 9543 9584 9571
subst 9545 9565 9557 9572 9585
subst 9545 9557 9546 9563 9586
subst 9545 9546 9532 9555 9587
= 8766 8763
* 442 69
refl 9590
law 9591
subst 9589 69 8781 8840 9592
subst 8767 9543 9532 9588 9593
subst 8767 9532 8768 9542 9594
subst 8767 8768 8769 9531 9595
subst 8765 69 193 2915 9596
mp 8750 8762 9597
mp 8747 2915 9598
intro 9599
gen 9600
mp 8668 8746 9601
intro 9602
dne 9603
mp 8665 2915 9604
intro 9605
gen 9606
mp 8663 8664 9607
intro 9608
dne 9609
mp 8661 2915 9610
intro 9611
gen 9612
mp 8659 8660 9613
intro 9614
dne 9615
mp 7276 2915 9616
intro 9617
gen 9618
mp 8659 8660 9619
intro 9620
dne 9621
mp 37 2915 9622
intro 9623
gen 9624
mp 1961 7296 9625
intro 9626
dne 9627
mp 104 2915 9628
intro 9629
spec 8244 1 8245
mp 1957 9631 2915
mp 2061 9632 2915
subst 5194 1 0 9633 5196
subst 8022 0 1 9634 8248
mp 104 2915 9635
intro 9636
mp 7275 9630 9637
intro 9638
dne 9639
intro 9640
intro 9641
gen 9642
gen 9643
gen 9644
gen 9645
mp 2067 8633 9646
intro 9647
mp 1924 2915 2915
intro 9649
intro 9650
mp 1947 2915 9651
intro 9652
dne 9653
mp 1923 9654 2915
intro 9655
intro 9656
gen 9657
gen 9658
gen 9659
mp 1953 9648 9660
intro 9661
imp 1575 740
all 9663
imp 1918 9664
all 9665
imp 1548 740
all 9667
ind 1918
spec 1550 1 2915
mp 1548 9670 2915
subst 5194 1 51 9671 5196
spec 235 0 2915
subst 740 51 1 9672 9673
intro 9674
gen 9675
mp 9668 9669 9676
= 169 653
imp 9678 89
all 9679
imp 9680 89
imp 9681 362
all 9682
all 9683
imp 3045 89
imp 9684 9685
imp 9686 89
imp 9687 89
imp 322 9688
imp 9689 89
imp 9690 89
all 9691
imp 9692 89
imp 9693 89
all 9694
imp 9695 89
= 5 572
imp 9697 89
imp 470 9698
imp 9699 89
imp 9700 89
all 9701
imp 9702 89
imp 9696 9703
spec 1619 5 2915
spec 9704 1 9705
mp 1575 9706 2915
subst 7912 5 1610 2915 8174
= 231 256
imp 9709 89
all 9710
imp 9711 89
= 231 404
imp 9713 89
all 9714
imp 9715 89
= 231 1004
imp 9717 89
all 9718
imp 9719 89
imp 740 9720
imp 9716 9721
spec 747 168 2915
spec 9722 1 9723
spec 235 17 2915
mp 9712 9724 9725
imp 470 740
spec 9727 1 2915
mp 1609 9728 2915
mp 740 9726 9729
subst 740 1610 5 9708 9730
intro 9731
mp 1611 2915 2915
intro 9733
intro 9734
mp 1613 2915 9735
intro 9736
dne 9737
mp 1611 9732 9738
intro 9739
mp 1609 2915 2915
intro 9741
intro 9742
mp 1613 2915 9743
intro 9744
dne 9745
mp 1609 9740 9746
intro 9747
mp 1614 9748 2915
mp 736 2915 9749
intro 9750
gen 9751
mp 1616 9707 9752
intro 9753
dne 9754
intro 9755
gen 9756
intro 9757
gen 9758
mp 9666 9677 9759
mp 1919 9662 9760
intro 9761
imp 7445 6681
imp 6909 6693
imp 9764 89
imp 9765 89
imp 6626 9766
imp 9767 89
imp 9768 89
imp 7452 9769
imp 9770 89
imp 9771 89
all 9772
imp 9773 89
imp 9774 89
all 9775
imp 9776 89
imp 9777 89
all 9778
imp 9779 89
imp 9780 89
all 9781
imp 9782 89
imp 7451 9783
imp 9784 89
imp 9763 9785
imp 9786 89
= 4419 0
imp 7576 9788
* 59 4446
= 9790 17
imp 9791 89
imp 470 9792
imp 9793 89
imp 9794 89
imp 7548 9795
imp 9796 89
imp 9797 89
imp 6979 9798
imp 9799 89
imp 9800 89
imp 7582 9801
imp 9802 89
imp 9803 89
all 9804
imp 9805 89
imp 9806 89
all 9807
imp 9808 89
imp 9809 89
all 9810
imp 9811 89
imp 9812 89
all 9813
imp 9814 89
imp 7581 9815
imp 9816 89
imp 9789 9817
imp 9818 89
imp 7709 6331
* 59 4479
= 9821 17
imp 9822 89
imp 470 9823
imp 9824 89
imp 9825 89
imp 7681 9826
imp 9827 89
imp 9828 89
imp 7114 9829
imp 9830 89
imp 9831 89
imp 7715 9832
imp 9833 89
imp 9834 89
all 9835
imp 9836 89
imp 9837 89
all 9838
imp 9839 89
imp 9840 89
all 9841
imp 9842 89
imp 9843 89
all 9844
imp 9845 89
imp 7714 9846
imp 9847 89
imp 9820 9848
imp 9849 89
* 274 1
* 444 9851
* 9852 608
* 653 17
= 9853 9854
* 617 112
s 9856
+ 9857 1
= 9858 4388
imp 9859 89
all 9860
imp 9861 89
+ 4393 9856
= 17 9863
imp 9864 89
all 9865
imp 9866 89
imp 9867 89
imp 9862 9868
imp 9869 89
imp 9870 89
imp 7182 9871
imp 9872 89
imp 9873 89
imp 322 9874
imp 9875 89
imp 9876 89
all 9877
imp 9878 89
imp 9879 89
all 9880
imp 9881 89
* 293 127
s 9883
+ 9884 1
= 9885 2115
imp 9886 89
all 9887
imp 9888 89
+ 2120 9883
= 17 9890
imp 9891 89
all 9892
imp 9893 89
imp 9894 89
imp 9889 9895
imp 9896 89
imp 9897 89
imp 2112 9898
imp 9899 89
imp 9900 89
imp 322 9901
imp 9902 89
imp 9903 89
all 9904
imp 9905 89
imp 9906 89
all 9907
imp 9908 89
* 1707 263
s 9910
+ 9911 1
= 9912 1785
imp 9913 89
all 9914
imp 9915 89
+ 1790 9910
= 17 9917
imp 9918 89
all 9919
imp 9920 89
imp 9921 89
imp 9916 9922
imp 9923 89
imp 9924 89
imp 1782 9925
imp 9926 89
imp 9927 89
imp 322 9928
imp 9929 89
imp 9930 89
all 9931
imp 9932 89
imp 9933 89
all 9934
imp 9935 89
+ 443 274
= 9937 653
+ 653 443
= 9939 617
* 406 442
s 9941
+ 9942 1
= 9943 1852
imp 9944 89
all 9945
imp 9946 89
+ 1857 9941
= 17 9948
imp 9949 89
all 9950
imp 9951 89
imp 9952 89
imp 9947 9953
imp 9954 89
imp 9955 89
imp 1849 9956
imp 9957 89
imp 9958 89
imp 322 9959
imp 9960 89
imp 9961 89
all 9962
imp 9963 89
imp 9964 89
all 9965
imp 9966 89
= 441 2115
imp 9968 89
all 9969
imp 9970 89
+ 2120 112
= 17 9972
imp 9973 89
all 9974
imp 9975 89
imp 9976 89
imp 9971 9977
imp 9978 89
imp 9979 89
imp 2112 9980
imp 9981 89
imp 9982 89
imp 322 9983
imp 9984 89
imp 9985 89
all 9986
imp 9987 89
imp 9988 89
all 9989
imp 9990 89
* 9854 1
* 9992 1878
= 9993 9856
= 7799 617
imp 9995 89
all 9996
imp 9997 89
= 1878 0
imp 9998 9999
= 3078 293
imp 10001 89
all 10002
imp 10003 89
+ 406 112
= 10005 1368
= 405 7089
imp 10007 89
all 10008
imp 10009 89
+ 7094 127
= 17 10011
imp 10012 89
all 10013
imp 10014 89
imp 10015 89
imp 10010 10016
imp 10017 89
imp 10018 89
imp 7086 10019
imp 10020 89
imp 10021 89
imp 322 10022
imp 10023 89
imp 10024 89
all 10025
imp 10026 89
imp 10027 89
all 10028
imp 10029 89
+ 292 305
* 59 10031
= 10032 17
imp 10033 89
imp 470 10034
imp 10035 89
imp 10036 89
imp 10030 10037
imp 10038 89
imp 10039 89
imp 7844 10040
imp 10041 89
imp 10042 89
imp 10006 10043
imp 10044 89
imp 10045 89
all 10046
imp 10047 89
imp 10048 89
all 10049
imp 10050 89
imp 10051 89
all 10052
imp 10053 89
imp 10054 89
all 10055
imp 10056 89
imp 10004 10057
imp 10058 89
imp 10000 10059
imp 10060 89
imp 9994 10061
imp 9991 10062
imp 9936 10063
imp 9967 10064
imp 9940 10065
+ 617 653
= 10067 293
* 1368 652
s 10069
+ 10070 1
= 10071 6601
imp 10072 89
all 10073
imp 10074 89
+ 6606 10069
= 17 10076
imp 10077 89
all 10078
imp 10079 89
imp 10080 89
imp 10075 10081
imp 10082 89
imp 10083 89
imp 6598 10084
imp 10085 89
imp 10086 89
imp 322 10087
imp 10088 89
imp 10089 89
all 10090
imp 10091 89
imp 10092 89
all 10093
imp 10094 89
= 441 1785
imp 10096 89
all 10097
imp 10098 89
+ 1790 112
= 17 10100
imp 10101 89
all 10102
imp 10103 89
imp 10104 89
imp 10099 10105
imp 10106 89
imp 10107 89
imp 1782 10108
imp 10109 89
imp 10110 89
imp 322 10111
imp 10112 89
imp 10113 89
all 10114
imp 10115 89
imp 10116 89
all 10117
imp 10118 89
= 6688 9883
+ 1783 1
= 10121 293
imp 10122 89
all 10123
imp 10124 89
= 4331 0
imp 10125 10126
= 294 1707
imp 10128 89
all 10129
imp 10130 89
+ 1368 112
= 10132 1332
= 169 2430
imp 10134 89
all 10135
imp 10136 89
imp 10137 362
all 10138
all 10139
s 2820
* 10141 5
s 10142
= 366 10143
imp 10144 89
all 10145
imp 10146 89
* 1 10143
+ 10148 263
= 17 10149
imp 10150 89
all 10151
imp 10152 89
imp 10153 89
imp 10147 10154
imp 10155 89
imp 10156 89
imp 10140 10157
imp 10158 89
imp 10159 89
imp 322 10160
imp 10161 89
imp 10162 89
all 10163
imp 10164 89
imp 10165 89
all 10166
imp 10167 89
= 405 7819
imp 10169 89
all 10170
imp 10171 89
+ 7824 127
= 17 10173
imp 10174 89
all 10175
imp 10176 89
imp 10177 89
imp 10172 10178
imp 10179 89
imp 10180 89
imp 7816 10181
imp 10182 89
imp 10183 89
imp 322 10184
imp 10185 89
imp 10186 89
all 10187
imp 10188 89
imp 10189 89
all 10190
imp 10191 89
+ 275 292
* 59 10193
= 10194 17
imp 10195 89
imp 470 10196
imp 10197 89
imp 10198 89
imp 10192 10199
imp 10200 89
imp 10201 89
imp 10168 10202
imp 10203 89
imp 10204 89
imp 10133 10205
imp 10206 89
imp 10207 89
all 10208
imp 10209 89
imp 10210 89
all 10211
imp 10212 89
imp 10213 89
all 10214
imp 10215 89
imp 10216 89
all 10217
imp 10218 89
imp 10131 10219
imp 10220 89
imp 10127 10221
imp 10222 89
imp 10120 10223
imp 10119 10224
imp 6909 10225
imp 10095 10226
imp 10068 10227
all 10228
+ 293 617
= 10230 1707
= 441 1852
imp 10232 89
all 10233
imp 10234 89
+ 1857 112
= 17 10236
imp 10237 89
all 10238
imp 10239 89
imp 10240 89
imp 10235 10241
imp 10242 89
imp 10243 89
imp 1849 10244
imp 10245 89
imp 10246 89
imp 322 10247
imp 10248 89
imp 10249 89
all 10250
imp 10251 89
imp 10252 89
all 10253
imp 10254 89
+ 1850 1
= 10256 1707
imp 10257 89
all 10258
imp 10259 89
= 4446 0
imp 10260 10261
= 2801 406
imp 10263 89
all 10264
imp 10265 89
+ 1332 112
= 10267 3096
= 169 3344
imp 10269 89
all 10270
imp 10271 89
imp 10272 362
all 10273
all 10274
s 2668
* 10276 5
s 10277
= 366 10278
imp 10279 89
all 10280
imp 10281 89
* 1 10278
+ 10283 263
= 17 10284
imp 10285 89
all 10286
imp 10287 89
imp 10288 89
imp 10282 10289
imp 10290 89
imp 10291 89
imp 10275 10292
imp 10293 89
imp 10294 89
imp 322 10295
imp 10296 89
imp 10297 89
all 10298
imp 10299 89
imp 10300 89
all 10301
imp 10302 89
= 405 10143
imp 10304 89
all 10305
imp 10306 89
+ 10148 127
= 17 10308
imp 10309 89
all 10310
imp 10311 89
imp 10312 89
imp 10307 10313
imp 10314 89
imp 10315 89
imp 10140 10316
imp 10317 89
imp 10318 89
imp 322 10319
imp 10320 89
imp 10321 89
all 10322
imp 10323 89
imp 10324 89
all 10325
imp 10326 89
+ 282 275
* 59 10328
= 10329 17
imp 10330 89
imp 470 10331
imp 10332 89
imp 10333 89
imp 10327 10334
imp 10335 89
imp 10336 89
imp 10303 10337
imp 10338 89
imp 10339 89
imp 10268 10340
imp 10341 89
imp 10342 89
all 10343
imp 10344 89
imp 10345 89
all 10346
imp 10347 89
imp 10348 89
all 10349
imp 10350 89
imp 10351 89
all 10352
imp 10353 89
imp 10266 10354
imp 10355 89
imp 10262 10356
imp 10357 89
imp 9791 10358
imp 10255 10359
imp 7548 10360
imp 6979 10361
imp 10231 10362
all 10363
all 10364
+ 6599 1
= 10366 406
imp 10367 89
all 10368
imp 10369 89
= 4479 0
imp 10370 10371
= 2649 1368
imp 10373 89
all 10374
imp 10375 89
+ 3096 112
= 10377 368
= 169 3602
imp 10379 89
all 10380
imp 10381 89
imp 10382 362
all 10383
all 10384
s 2430
* 10386 5
s 10387
= 366 10388
imp 10389 89
all 10390
imp 10391 89
* 1 10388
+ 10393 263
= 17 10394
imp 10395 89
all 10396
imp 10397 89
imp 10398 89
imp 10392 10399
imp 10400 89
imp 10401 89
imp 10385 10402
imp 10403 89
imp 10404 89
imp 322 10405
imp 10406 89
imp 10407 89
all 10408
imp 10409 89
imp 10410 89
all 10411
imp 10412 89
= 405 10278
imp 10414 89
all 10415
imp 10416 89
+ 10283 127
= 17 10418
imp 10419 89
all 10420
imp 10421 89
imp 10422 89
imp 10417 10423
imp 10424 89
imp 10425 89
imp 10275 10426
imp 10427 89
imp 10428 89
imp 322 10429
imp 10430 89
imp 10431 89
all 10432
imp 10433 89
imp 10434 89
all 10435
imp 10436 89
+ 307 282
* 59 10438
= 10439 17
imp 10440 89
imp 470 10441
imp 10442 89
imp 10443 89
imp 10437 10444
imp 10445 89
imp 10446 89
imp 10413 10447
imp 10448 89
imp 10449 89
imp 10378 10450
imp 10451 89
imp 10452 89
all 10453
imp 10454 89
imp 10455 89
all 10456
imp 10457 89
imp 10458 89
all 10459
imp 10460 89
imp 10461 89
all 10462
imp 10463 89
imp 10376 10464
imp 10465 89
imp 10372 10466
imp 10467 89
imp 9822 10468
imp 470 10469
imp 7681 10470
imp 7114 10471
imp 7715 10472
all 10473
all 10474
all 10475
+ 6952 1
= 10477 1368
imp 10478 89
all 10479
imp 10480 89
imp 10481 1316
= 2410 1332
imp 10483 89
all 10484
imp 10485 89
+ 368 112
= 10487 2820
= 169 3858
imp 10489 89
all 10490
imp 10491 89
imp 10492 362
all 10493
all 10494
s 3344
* 10496 5
s 10497
= 366 10498
imp 10499 89
all 10500
imp 10501 89
* 1 10498
+ 10503 263
= 17 10504
imp 10505 89
all 10506
imp 10507 89
imp 10508 89
imp 10502 10509
imp 10510 89
imp 10511 89
imp 10495 10512
imp 10513 89
imp 10514 89
imp 322 10515
imp 10516 89
imp 10517 89
all 10518
imp 10519 89
imp 10520 89
all 10521
imp 10522 89
= 405 10388
imp 10524 89
all 10525
imp 10526 89
+ 10393 127
= 17 10528
imp 10529 89
all 10530
imp 10531 89
imp 10532 89
imp 10527 10533
imp 10534 89
imp 10535 89
imp 10385 10536
imp 10537 89
imp 10538 89
imp 322 10539
imp 10540 89
imp 10541 89
all 10542
imp 10543 89
imp 10544 89
all 10545
imp 10546 89
imp 10547 1401
imp 10548 89
imp 10549 89
imp 10523 10550
imp 10551 89
imp 10552 89
imp 10488 10553
imp 10554 89
imp 10555 89
all 10556
imp 10557 89
imp 10558 89
all 10559
imp 10560 89
imp 10561 89
all 10562
imp 10563 89
imp 10564 89
all 10565
imp 10566 89
imp 10486 10567
imp 10568 89
imp 10482 10569
imp 10570 89
imp 472 10571
imp 470 10572
imp 10030 10573
imp 7844 10574
imp 10006 10575
all 10576
all 10577
all 10578
all 10579
= 1251 1332
+ 7087 1
= 10582 442
imp 10583 89
all 10584
imp 10585 89
imp 10586 1316
= 1318 3096
imp 10588 89
all 10589
imp 10590 89
= 1323 2668
= 169 4001
imp 10593 89
all 10594
imp 10595 89
imp 10596 362
all 10597
all 10598
s 3602
* 10600 5
s 10601
= 366 10602
imp 10603 89
all 10604
imp 10605 89
* 1 10602
+ 10607 263
= 17 10608
imp 10609 89
all 10610
imp 10611 89
imp 10612 89
imp 10606 10613
imp 10614 89
imp 10615 89
imp 10599 10616
imp 10617 89
imp 10618 89
imp 322 10619
imp 10620 89
imp 10621 89
all 10622
imp 10623 89
imp 10624 89
all 10625
imp 10626 89
imp 10627 1404
imp 10628 89
imp 10629 89
imp 10592 10630
imp 10631 89
imp 10632 89
all 10633
imp 10634 89
imp 10635 89
all 10636
imp 10637 89
imp 10638 89
all 10639
imp 10640 89
imp 10641 89
all 10642
imp 10643 89
imp 10591 10644
imp 10645 89
imp 10587 10646
imp 10647 89
imp 472 10648
imp 470 10649
imp 1310 10650
imp 10168 10651
imp 10581 10652
all 10653
all 10654
all 10655
all 10656
all 10657
spec 1436 653 2915
spec 10658 443 10659
spec 10580 608 10660
spec 10476 274 10661
spec 10365 9854 10662
spec 10229 444 10663
spec 10066 9851 10664
= 9939 1
+ 443 263
s 10667
+ 653 442
s 10669
= 10670 193
refl 10668
law 10672
subst 10671 10667 652 2915 10673
+ 263 442
+ 51 10675
+ 51 10676
= 1 10670
= 10670 1
+ 10676 51
+ 442 652
+ 51 10681
+ 10682 51
= 10683 1
+ 10675 51
+ 51 10685
+ 10681 51
+ 51 10687
= 10688 231
= 10687 1
+ 51 442
+ 263 10691
+ 442 231
+ 51 1318
= 10693 10694
+ 652 8
+ 5 3714
= 10696 10697
all 10698
spec 34 263 2915
spec 10699 51 10700
spec 10695 442 10701
+ 442 51
+ 263 10703
+ 652 51
+ 442 10705
= 10706 1318
+ 1 652
= 3714 10708
spec 15 442 2915
spec 10709 51 10710
refl 10704
law 10712
subst 10707 10703 10691 10711 10713
+ 10681 1
+ 442 3714
= 10715 10716
+ 652 5
+ 10718 1
= 10719 10696
all 10720
spec 23 263 2915
spec 10721 442 10722
spec 10717 51 10723
subst 10690 10704 10692 10714 10724
subst 10690 10692 10676 10702 10725
refl 10686
law 10727
subst 10689 10685 10676 10726 10728
+ 10682 1
+ 51 10715
= 10730 10731
+ 51 5
+ 10733 1
+ 51 8
= 10734 10735
all 10736
spec 23 51 2915
spec 10737 10675 10738
spec 10732 51 10739
subst 10684 10686 10677 10729 10740
s 10676
= 1 10683
+ 10676 0
s 10744
+ 10682 0
s 10746
= 10747 193
add0 10676
law 10749
refl 10745
law 10751
subst 10748 10744 10676 10750 10752
addS 10676 0
law 10754
subst 10684 10745 10742 10753 10755
refl 10680
law 10757
subst 10743 10680 10742 10756 10758
= 10669 1
+ 10691 263
+ 51 652
+ 10762 442
= 10763 1
+ 51 4331
+ 51 4446
= 10766 231
spec 10709 263 10710
refl 10765
law 10769
subst 10767 4331 10675 10768 10770
+ 10762 1
+ 51 3714
= 10772 10773
spec 10737 442 10738
spec 10774 263 10775
subst 10764 10765 10676 10771 10776
+ 1 442
= 10669 10778
= 653 1
= 1 10705
= 10705 1
+ 442 0
s 10783
+ 652 0
s 10785
= 10786 193
add0 442
law 10788
refl 10784
law 10790
subst 10787 10783 442 10789 10791
addS 442 0
law 10793
subst 10782 10784 443 10792 10794
refl 10703
law 10796
subst 10781 10703 443 10795 10797
subst 10780 10703 10691 10711 10798
refl 10667
law 10800
subst 10779 443 10691 10799 10801
subst 10760 10761 10676 10777 10802
subst 10671 10667 10676 10803 10673
subst 10679 10742 10680 10759 10804
subst 10679 10680 10677 10741 10805
subst 10678 10668 10677 10806 10673
+ 51 263
+ 10691 10808
+ 10762 10691
= 10810 1
+ 442 10808
+ 51 10812
+ 652 10691
+ 51 10814
= 10815 231
= 10814 1
+ 652 231
= 10818 10773
+ 305 8
+ 5 8889
= 10820 10821
all 10822
spec 34 442 2915
spec 10823 51 10824
spec 10819 263 10825
subst 10817 10765 10676 10771 10826
refl 10813
law 10828
subst 10816 10812 10676 10827 10829
spec 10774 10808 10775
subst 10811 10813 10677 10830 10831
+ 10691 274
+ 10762 443
= 10834 10772
= 443 1
+ 263 51
= 1318 10778
spec 15 263 2915
spec 10838 51 10839
= 1 10703
= 10703 1
+ 263 0
s 10843
= 10784 193
add0 263
law 10846
refl 10844
law 10848
subst 10845 10843 263 10847 10849
addS 263 0
law 10851
subst 10842 10844 274 10850 10852
refl 10837
law 10854
subst 10841 10837 274 10853 10855
subst 10836 10837 10808 10840 10856
refl 10833
law 10858
subst 10835 274 10808 10857 10859
+ 1 443
= 9939 10861
refl 9937
law 10863
subst 10862 443 10691 10799 10864
subst 10666 10833 10809 10860 10865
subst 10666 10809 10677 10832 10866
subst 10666 10677 10668 10807 10867
subst 10666 10668 653 10674 10868
mp 9938 10665 10869
= 441 408
imp 10871 89
all 10872
imp 10873 89
+ 413 112
= 17 10875
imp 10876 89
all 10877
imp 10878 89
imp 10879 89
imp 10874 10880
imp 10881 89
imp 10882 89
imp 403 10883
imp 10884 89
imp 10885 89
imp 322 10886
imp 10887 89
imp 10888 89
all 10889
imp 10890 89
imp 10891 89
all 10892
imp 10893 89
* 406 112
s 10895
+ 10896 1
= 10897 1852
imp 10898 89
all 10899
imp 10900 89
+ 1857 10895
= 17 10902
imp 10903 89
all 10904
imp 10905 89
imp 10906 89
imp 10901 10907
imp 10908 89
imp 10909 89
imp 1849 10910
imp 10911 89
imp 10912 89
imp 322 10913
imp 10914 89
imp 10915 89
all 10916
imp 10917 89
imp 10918 89
all 10919
imp 10920 89
imp 10894 10921
spec 1245 652 2915
spec 10922 17 10923
mp 1988 10924 2915
mp 9936 10870 10925
* 1707 112
s 10927
+ 10928 1
= 10929 1785
imp 10930 89
all 10931
imp 10932 89
+ 1790 10927
= 17 10934
imp 10935 89
all 10936
imp 10937 89
imp 10938 89
imp 10933 10939
imp 10940 89
imp 10941 89
imp 1782 10942
imp 10943 89
imp 10944 89
imp 322 10945
imp 10946 89
imp 10947 89
all 10948
imp 10949 89
imp 10950 89
all 10951
imp 10952 89
imp 8706 10953
spec 1245 442 2915
spec 10954 5 10955
mp 2012 10956 2915
mp 9909 10926 10957
+ 5199 1
= 10959 2115
imp 10960 89
all 10961
imp 10962 89
+ 2120 5198
= 17 10964
imp 10965 89
all 10966
imp 10967 89
imp 10968 89
imp 10963 10969
imp 10970 89
imp 10971 89
imp 2112 10972
imp 10973 89
imp 10974 89
imp 322 10975
imp 10976 89
imp 10977 89
all 10978
imp 10979 89
imp 10980 89
all 10981
imp 10982 89
imp 9140 10983
spec 1245 263 2915
spec 10984 1 10985
mp 8657 10986 2915
mp 9882 10958 10987
* 9854 444
* 10989 1878
= 10990 1
* 5 9851
* 10992 127
* 443 10993
* 444 1
* 10995 112
* 274 10996
+ 10994 10997
* 17 444
* 10999 263
* 653 11000
* 9854 5
* 11002 127
* 443 11003
+ 11001 11004
= 11005 1
* 443 17
* 274 17
+ 11007 11008
* 653 112
* 443 112
+ 11010 11011
* 193 112
= 11012 11013
= 1 305
= 1 10669
subst 11016 10667 652 2915 10801
refl 652
law 11018
subst 11015 652 10667 11017 11019
= 11012 1
+ 8776 8800
+ 17 11022
+ 17 11023
* 10668 17
* 10670 112
= 1 11026
= 11026 1
* 10677 17
+ 51 10682
* 11030 112
= 11031 1
* 10676 17
+ 4621 11033
* 10682 112
+ 4583 11035
= 11036 1
+ 17 11033
+ 112 11035
= 11039 113
= 11035 1
* 10675 17
+ 4621 11042
* 10681 112
+ 4583 11044
= 11045 1
+ 17 11042
+ 112 11044
= 11048 113
= 11044 1
+ 8786 8813
+ 8788 9547
= 11052 1
+ 8776 8813
* 112 442
+ 11055 9547
+ 11055 1
= 11056 11057
refl 11054
law 11059
subst 11058 8813 8800 9552 11060
+ 1 9547
= 11052 11062
refl 11051
law 11064
subst 11063 8786 8776 8794 11065
subst 11053 11054 11022 11061 11066
* 10681 1
+ 8764 8763
= 11068 11069
* 10718 1
+ 8763 59
= 11071 11072
all 11073
spec 80 263 2915
spec 11074 442 11075
spec 11070 17 11076
subst 11050 11051 11022 11067 11077
refl 11047
law 11079
subst 11049 11042 11022 11078 11080
+ 1 11044
= 11045 11082
spec 56 17 2915
refl 11043
law 11085
subst 11083 4621 17 11084 11086
subst 11046 11047 11023 11081 11087
* 10682 1
+ 55 11068
= 11089 11090
* 10733 1
+ 55 59
= 11092 11093
all 11094
spec 80 51 2915
spec 11095 10675 11096
spec 11091 17 11097
subst 11041 11043 11023 11088 11098
refl 11038
law 11100
subst 11040 11033 11023 11099 11101
+ 1 11035
= 11036 11103
refl 11034
law 11105
subst 11104 4621 17 11084 11106
subst 11037 11038 11024 11102 11107
* 11030 1
+ 55 11089
= 11109 11110
spec 11095 10676 11096
spec 11111 17 11112
subst 11032 11034 11024 11108 11113
= 11026 8815
refl 11025
law 11116
subst 11115 10668 10677 10806 11117
subst 11028 11029 11024 11114 11118
subst 11027 11025 11024 11119 11117
+ 17 8800
+ 17 8776
+ 11121 11122
* 112 652
+ 112 11124
+ 112 11055
+ 11125 11126
= 11127 1
+ 8800 11122
+ 17 11129
+ 11124 11126
+ 112 11131
= 11132 113
= 11131 1
+ 8800 8776
+ 17 11135
+ 11124 11055
+ 112 11137
= 11138 113
+ 11124 1
+ 1 11124
= 11140 11141
spec 15 8800 2915
spec 11142 8776 11143
refl 11136
law 11145
subst 11139 11135 11022 11144 11146
+ 11124 113
+ 112 11140
= 11148 11149
* 127 305
+ 11151 8
+ 11151 1
+ 5 11153
= 11152 11154
all 11155
spec 34 8800 2915
spec 11156 17 11157
spec 11150 8776 11158
subst 11134 11136 11023 11147 11159
refl 11130
law 11161
subst 11133 11129 11023 11160 11162
+ 11125 1
= 11164 11149
+ 127 5
+ 11166 1
+ 127 8
= 11167 11168
all 11169
spec 23 17 2915
spec 11170 8800 11171
spec 11165 11122 11172
subst 11128 11130 11024 11163 11173
+ 11121 11008
+ 11125 11011
= 11176 11164
= 11011 1
* 10808 17
* 10691 112
= 11180 1
+ 4621 8786
+ 4583 8788
= 11183 1
+ 17 8786
+ 112 8788
= 11186 113
refl 11185
law 11188
subst 11187 8786 8776 8794 11189
+ 1 8788
= 11183 11191
refl 11182
law 11193
subst 11192 4621 17 11084 11194
subst 11184 11185 11122 11190 11195
* 10691 1
+ 55 8764
= 11197 11198
spec 11095 263 11096
spec 11199 17 11200
subst 11181 11182 11122 11196 11201
= 11011 8815
refl 11008
law 11204
subst 11203 274 10808 10857 11205
subst 11178 11179 11122 11202 11206
refl 11175
law 11208
subst 11177 11008 11122 11207 11209
+ 1 11011
= 11012 11211
= 11010 1
* 10691 17
* 10762 112
= 11215 1
+ 4621 8813
+ 4583 9547
= 11218 1
+ 17 8813
+ 112 9547
= 11221 113
refl 11220
law 11223
subst 11222 8813 8800 9552 11224
= 11218 11062
refl 11217
law 11227
subst 11226 4621 17 11084 11228
subst 11219 11220 11121 11225 11229
* 10762 1
+ 55 8763
= 11231 11232
spec 11095 442 11096
spec 11233 17 11234
subst 11216 11217 11121 11230 11235
= 11010 8815
refl 11007
law 11238
subst 11237 443 10691 10799 11239
subst 11213 11214 11121 11236 11240
refl 11009
law 11242
subst 11212 11007 11121 11241 11243
subst 11021 11175 11123 11210 11244
subst 11021 11123 11024 11174 11245
subst 11021 11024 11025 11120 11246
subst 11014 10667 652 11020 11247
* 653 1
+ 11249 11004
= 11250 11012
= 1 11000
+ 442 274
= 11253 652
imp 7616 1316
imp 3123 8539
imp 11256 89
imp 11257 89
imp 7622 11258
imp 11259 89
imp 11260 89
all 11261
imp 11262 89
imp 11263 89
all 11264
imp 11265 89
imp 11266 89
all 11267
imp 11268 89
imp 11269 89
all 11270
imp 11271 89
imp 7621 11272
imp 11273 89
imp 11255 11274
imp 11275 89
+ 652 443
= 11277 305
* 70 263
= 11279 112
imp 9991 11280
imp 1988 11281
imp 8882 11282
imp 11278 11283
imp 8949 11284
+ 305 653
= 11286 292
= 6746 127
imp 10119 11288
imp 433 11289
imp 9042 11290
imp 11287 11291
imp 9016 11292
all 11293
+ 292 617
= 11295 275
imp 10255 7382
imp 1395 11297
imp 1359 11298
imp 11296 11299
imp 9090 11300
all 11301
all 11302
imp 470 1397
imp 3744 11304
imp 3123 11305
imp 7622 11306
imp 9188 11307
all 11308
all 11309
all 11310
imp 9201 1316
imp 5399 1401
imp 11313 89
imp 11314 89
imp 3371 11315
imp 11316 89
imp 11317 89
imp 9208 11318
imp 11319 89
imp 11320 89
all 11321
imp 11322 89
imp 11323 89
all 11324
imp 11325 89
imp 11326 89
all 11327
imp 11328 89
imp 11329 89
all 11330
imp 11331 89
imp 9207 11332
imp 11333 89
imp 11312 11334
imp 11335 89
imp 8919 1650
imp 395 11337
imp 8895 11338
imp 11336 11339
all 11340
all 11341
all 11342
all 11343
= 3583 442
imp 11345 89
all 11346
imp 11347 89
imp 11348 1316
= 1318 1360
imp 11350 89
all 11351
imp 11352 89
= 1323 323
imp 3629 1404
imp 11355 89
imp 11356 89
imp 11354 11357
imp 11358 89
imp 11359 89
all 11360
imp 11361 89
imp 11362 89
all 11363
imp 11364 89
imp 11365 89
all 11366
imp 11367 89
imp 11368 89
all 11369
imp 11370 89
imp 11353 11371
imp 11372 89
imp 11349 11373
imp 11374 89
= 1251 396
imp 2847 1651
imp 11376 11377
imp 11375 11378
all 11379
all 11380
all 11381
all 11382
all 11383
spec 1660 652 2915
spec 11384 442 11385
spec 11344 127 11386
spec 11311 274 11387
spec 11303 17 11388
spec 11294 5 11389
spec 11285 9851 11390
mp 11276 11391 2915
= 11277 1
subst 11016 10667 10676 10803 10801
= 11277 3714
refl 11253
law 11396
subst 11395 274 10808 10857 11397
subst 11393 10812 10676 10827 11398
subst 11393 10676 10667 11394 11399
subst 11393 10667 652 2915 11400
mp 11254 11392 11401
mp 1988 11402 2915
mp 2012 11403 2915
mp 9882 11404 10987
refl 10993
law 11406
subst 11252 10993 17 11405 11407
* 443 1
+ 11010 11409
= 11410 11012
= 1 11003
= 10667 652
imp 7650 7379
imp 7681 7386
imp 11415 89
imp 11416 89
imp 3123 11417
imp 11418 89
imp 11419 89
imp 7657 11420
imp 11421 89
imp 11422 89
all 11423
imp 11424 89
imp 11425 89
all 11426
imp 11427 89
imp 11428 89
all 11429
imp 11430 89
imp 11431 89
all 11432
imp 11433 89
imp 7655 11434
imp 11435 89
imp 11414 11436
imp 11437 89
= 294 617
imp 11439 89
all 11440
imp 11441 89
imp 11442 1316
= 3078 292
imp 11444 89
all 11445
imp 11446 89
= 10005 307
imp 10030 1401
imp 11449 89
imp 11450 89
imp 395 11451
imp 11452 89
imp 11453 89
imp 11448 11454
imp 11455 89
imp 11456 89
all 11457
imp 11458 89
imp 11459 89
all 11460
imp 11461 89
imp 11462 89
all 11463
imp 11464 89
imp 11465 89
all 11466
imp 11467 89
imp 11447 11468
imp 11469 89
imp 11443 11470
imp 11471 89
= 10669 305
* 9992 127
= 11474 112
imp 9140 11475
imp 9936 11476
imp 8882 11477
imp 11473 11478
imp 11472 11479
= 2801 293
imp 11481 89
all 11482
imp 11483 89
imp 11484 5573
= 294 275
imp 11486 89
all 11487
imp 11488 89
= 10132 396
imp 10192 8925
imp 11491 89
imp 11492 89
imp 2847 11493
imp 11494 89
imp 11495 89
imp 11490 11496
imp 11497 89
imp 11498 89
all 11499
imp 11500 89
imp 11501 89
all 11502
imp 11503 89
imp 11504 89
all 11505
imp 11506 89
imp 11507 89
all 11508
imp 11509 89
imp 11489 11510
imp 11511 89
imp 11485 11512
imp 11513 89
+ 617 652
= 11515 292
= 1735 127
imp 8706 11517
imp 6909 11518
imp 9042 11519
imp 11516 11520
imp 11514 11521
all 11522
= 2649 1707
imp 11524 89
all 11525
imp 11526 89
imp 11527 8954
= 2801 282
imp 11529 89
all 11530
imp 11531 89
= 10267 1360
imp 10327 8992
imp 11534 89
imp 11535 89
imp 2695 11536
imp 11537 89
imp 11538 89
imp 11533 11539
imp 11540 89
imp 11541 89
all 11542
imp 11543 89
imp 11544 89
all 11545
imp 11546 89
imp 11547 89
all 11548
imp 11549 89
imp 11550 89
all 11551
imp 11552 89
imp 11532 11553
imp 11554 89
imp 11528 11555
imp 11556 89
+ 293 305
= 11558 275
imp 10894 6747
imp 7548 11560
imp 1359 11561
imp 11559 11562
imp 11557 11563
all 11564
all 11565
= 2410 406
imp 11567 89
all 11568
imp 11569 89
imp 11570 9054
= 2649 307
imp 11572 89
all 11573
imp 11574 89
= 10377 367
imp 10437 9066
imp 11577 89
imp 11578 89
imp 2457 11579
imp 11580 89
imp 11581 89
imp 11576 11582
imp 11583 89
imp 11584 89
all 11585
imp 11586 89
imp 11587 89
all 11588
imp 11589 89
imp 11590 89
all 11591
imp 11592 89
imp 11593 89
all 11594
imp 11595 89
imp 11575 11596
imp 11597 89
imp 11571 11598
imp 11599 89
imp 470 7382
imp 7681 11601
imp 3123 11602
imp 7657 11603
imp 11600 11604
all 11605
all 11606
all 11607
= 3325 1368
imp 11609 89
all 11610
imp 11611 89
imp 11612 1316
= 2410 396
imp 11614 89
all 11615
imp 11616 89
= 10487 2819
imp 3371 10550
imp 11619 89
imp 11620 89
imp 11618 11621
imp 11622 89
imp 11623 89
all 11624
imp 11625 89
imp 11626 89
all 11627
imp 11628 89
imp 11629 89
all 11630
imp 11631 89
imp 11632 89
all 11633
imp 11634 89
imp 11617 11635
imp 11636 89
imp 11613 11637
imp 11638 89
imp 10030 1650
imp 395 11640
imp 11448 11641
imp 11639 11642
all 11643
all 11644
all 11645
all 11646
spec 11384 443 11385
spec 11647 112 11648
spec 11608 263 11649
spec 11566 17 11650
spec 11523 444 11651
spec 11480 1 11652
mp 11438 11653 2915
mp 11413 11654 2915
mp 1988 11655 2915
mp 9909 11656 10957
mp 8657 11657 2915
refl 10996
law 11659
subst 11412 10996 17 11658 11660
subst 11411 17 10996 11661 11243
subst 11251 17 10993 11408 11662
subst 11006 11009 9854 11248 11663
* 5 112
* 1 11665
* 112 263
* 5 11667
* 1 11668
* 263 442
* 112 11670
* 5 11671
* 1 11672
* 5 11055
* 1 11674
* 5 127
* 1 11676
* 127 263
* 5 11678
* 1 11679
* 127 11670
* 5 11681
* 1 11682
* 127 442
* 5 11684
* 1 11685
+ 11683 11686
+ 11680 11687
+ 11677 11688
+ 11675 11689
+ 11673 11690
+ 11669 11691
+ 11666 11692
= 1 11005
+ 11673 11675
+ 11669 11695
+ 11666 11696
+ 11689 11697
* 17 11670
* 5 11699
* 442 652
* 263 11701
* 17 11702
* 5 11703
* 263 652
* 17 11705
* 5 11706
+ 11704 11707
+ 11700 11708
+ 8777 11709
* 17 127
* 5 11711
* 17 11684
* 5 11713
* 127 11701
* 17 11715
* 5 11716
* 127 652
* 17 11718
* 5 11719
+ 11717 11720
+ 11714 11721
+ 11712 11722
+ 11710 11723
= 11724 1
+ 11675 11688
+ 11673 11726
+ 11669 11727
+ 11666 11728
+ 11677 11729
+ 11720 11709
+ 11717 11731
+ 11714 11732
+ 11712 11733
+ 8777 11734
= 11735 1
+ 11677 11728
+ 11666 11737
+ 8777 11733
+ 11712 11739
+ 11712 1
= 11740 11741
= 11739 1
+ 11677 11727
+ 11669 11744
+ 8777 11732
+ 11714 11746
+ 11714 1
= 11747 11748
= 11746 1
+ 11677 11726
+ 11673 11751
+ 8777 11731
+ 11717 11753
+ 11717 1
= 11754 11755
+ 11720 1
+ 8777 11757
+ 8777 1
+ 11720 11759
= 11758 11760
* 17 11055
+ 11762 8
+ 11762 1
+ 5 11764
= 11763 11765
all 11766
spec 34 11677 2915
spec 11767 11675 11768
spec 11761 11688 11769
refl 11752
law 11771
subst 11756 11751 11690 11770 11772
+ 8777 11755
+ 11717 11759
= 11774 11775
spec 11767 11673 11768
spec 11776 11726 11777
subst 11750 11752 11691 11773 11778
refl 11745
law 11780
subst 11749 11744 11691 11779 11781
+ 8777 11748
+ 11714 11759
= 11783 11784
spec 11767 11669 11768
spec 11785 11727 11786
subst 11743 11745 11692 11782 11787
refl 11738
law 11789
subst 11742 11737 11692 11788 11790
+ 8777 11741
+ 11712 11759
= 11792 11793
spec 11767 11666 11768
spec 11794 11728 11795
subst 11736 11738 11693 11791 11796
+ 11688 11697
+ 11677 11798
+ 11709 11723
+ 8777 11800
= 11801 11759
= 11800 1
+ 11675 11687
+ 11673 11804
+ 11669 11805
+ 11666 11806
+ 11680 11807
+ 11720 11708
+ 11717 11809
+ 11714 11810
+ 11712 11811
+ 11700 11812
= 11813 1
+ 11680 11806
+ 11666 11815
+ 11700 11811
+ 11712 11817
= 11818 11741
= 11817 1
+ 11680 11805
+ 11669 11821
+ 11700 11810
+ 11714 11823
= 11824 11748
= 11823 1
+ 11680 11804
+ 11673 11827
+ 11700 11809
+ 11717 11829
= 11830 11755
+ 11700 11757
+ 11700 1
+ 11720 11833
= 11832 11834
* 112 11701
* 17 11836
+ 11837 8
+ 11837 1
+ 5 11839
= 11838 11840
all 11841
spec 34 11680 2915
spec 11842 11675 11843
spec 11835 11687 11844
refl 11828
law 11846
subst 11831 11827 11726 11845 11847
+ 11700 11755
+ 11717 11833
= 11849 11850
spec 11842 11673 11843
spec 11851 11804 11852
subst 11826 11828 11727 11848 11853
refl 11822
law 11855
subst 11825 11821 11727 11854 11856
+ 11700 11748
+ 11714 11833
= 11858 11859
spec 11842 11669 11843
spec 11860 11805 11861
subst 11820 11822 11728 11857 11862
refl 11816
law 11864
subst 11819 11815 11728 11863 11865
+ 11700 11741
+ 11712 11833
= 11867 11868
spec 11842 11666 11843
spec 11869 11806 11870
subst 11814 11816 11729 11866 11871
+ 11687 11697
+ 11680 11873
+ 11708 11723
+ 11700 11875
= 11876 11833
= 11875 1
+ 11675 11686
+ 11673 11879
+ 11669 11880
+ 11666 11881
+ 11683 11882
+ 11720 11707
+ 11717 11884
+ 11714 11885
+ 11712 11886
+ 11704 11887
= 11888 1
+ 11683 11881
+ 11666 11890
+ 11704 11886
+ 11712 11892
= 11893 11741
= 11892 1
+ 11683 11880
+ 11669 11896
+ 11704 11885
+ 11714 11898
= 11899 11748
= 11898 1
+ 11683 11879
+ 11673 11902
+ 11704 11884
+ 11717 11904
= 11905 11755
+ 11704 11757
+ 11704 1
+ 11720 11908
= 11907 11909
* 652 305
* 442 11911
* 112 11912
* 17 11913
+ 11914 8
+ 11914 1
+ 5 11916
= 11915 11917
all 11918
spec 34 11683 2915
spec 11919 11675 11920
spec 11910 11686 11921
refl 11903
law 11923
subst 11906 11902 11804 11922 11924
+ 11704 11755
+ 11717 11908
= 11926 11927
spec 11919 11673 11920
spec 11928 11879 11929
subst 11901 11903 11805 11925 11930
refl 11897
law 11932
subst 11900 11896 11805 11931 11933
+ 11704 11748
+ 11714 11908
= 11935 11936
spec 11919 11669 11920
spec 11937 11880 11938
subst 11895 11897 11806 11934 11939
refl 11891
law 11941
subst 11894 11890 11806 11940 11942
+ 11704 11741
+ 11712 11908
= 11944 11945
spec 11919 11666 11920
spec 11946 11881 11947
subst 11889 11891 11807 11943 11948
+ 11686 11697
+ 11683 11950
+ 11707 11723
+ 11704 11952
= 11953 11908
= 11952 1
+ 11686 11696
+ 11666 11956
+ 11707 11722
+ 11712 11958
= 11959 11741
= 11958 1
+ 11686 11695
+ 11669 11962
+ 11707 11721
+ 11714 11964
= 11965 11748
= 11964 1
+ 11686 11675
+ 11673 11968
+ 11707 11720
+ 11717 11970
= 11971 11755
+ 11707 1
+ 1 11707
= 11973 11974
spec 15 11686 2915
spec 11975 11675 11976
refl 11969
law 11978
subst 11972 11968 11879 11977 11979
+ 11707 11755
+ 11717 11973
= 11981 11982
* 442 305
* 112 11984
* 17 11985
+ 11986 8
+ 11986 1
+ 5 11988
= 11987 11989
all 11990
spec 34 11686 2915
spec 11991 11673 11992
spec 11983 11675 11993
subst 11967 11969 11880 11980 11994
refl 11963
law 11996
subst 11966 11962 11880 11995 11997
+ 11707 11748
+ 11714 11973
= 11999 12000
spec 11991 11669 11992
spec 12001 11695 12002
subst 11961 11963 11881 11998 12003
refl 11957
law 12005
subst 11960 11956 11881 12004 12006
+ 11707 11741
+ 11712 11973
= 12008 12009
spec 11991 11666 11992
spec 12010 11696 12011
subst 11955 11957 11882 12007 12012
refl 11951
law 12014
subst 11954 11950 11882 12013 12015
+ 11708 1
+ 11704 11973
= 12017 12018
+ 11914 5
+ 12020 1
= 12021 11915
all 12022
spec 23 11683 2915
spec 12023 11686 12024
spec 12019 11697 12025
subst 11878 11951 11883 12016 12026
subst 11878 11883 11807 11949 12027
refl 11874
law 12029
subst 11877 11873 11807 12028 12030
+ 11709 1
+ 11700 12017
= 12032 12033
+ 11837 5
+ 12035 1
= 12036 11838
all 12037
spec 23 11680 2915
spec 12038 11687 12039
spec 12034 11697 12040
subst 11803 11874 11808 12031 12041
subst 11803 11808 11729 11872 12042
refl 11799
law 12044
subst 11802 11798 11729 12043 12045
+ 11710 1
+ 8777 12032
= 12047 12048
+ 11762 5
+ 12050 1
= 12051 11763
all 12052
spec 23 11677 2915
spec 12053 11688 12054
spec 12049 11697 12055
subst 11725 11799 11730 12046 12056
subst 11725 11730 11693 11797 12057
+ 11689 10997
+ 11710 11004
= 12060 12047
= 11004 1
+ 11666 11675
* 10808 12063
+ 11712 11720
* 10691 12065
= 12066 1
+ 11669 11673
+ 12063 12068
+ 11714 11717
+ 12065 12070
= 12071 1
+ 11675 12068
+ 11666 12073
+ 11720 12070
+ 11712 12075
= 12076 11741
= 12075 1
+ 11675 11673
+ 11669 12079
+ 11720 11717
+ 11714 12081
= 12082 11748
+ 1 11720
= 11757 12084
spec 15 11675 2915
spec 12085 11673 12086
refl 12080
law 12088
subst 12083 12079 11695 12087 12089
+ 11720 11748
+ 11714 11757
= 12091 12092
* 263 305
* 112 12094
* 17 12095
+ 12096 8
+ 12096 1
+ 5 12098
= 12097 12099
all 12100
spec 34 11675 2915
spec 12101 11669 12102
spec 12093 11673 12103
subst 12078 12080 11696 12090 12104
refl 12074
law 12106
subst 12077 12073 11696 12105 12107
+ 12065 1
+ 11712 11757
= 12109 12110
* 17 11667
+ 12112 5
+ 12113 1
+ 12112 8
= 12114 12115
all 12116
spec 23 11666 2915
spec 12117 11675 12118
spec 12111 12068 12119
subst 12072 12074 11697 12108 12120
* 51 12063
* 263 12063
+ 12122 12123
* 51 12065
* 442 12065
+ 12125 12126
= 12127 1
+ 12063 12123
+ 12065 12126
= 12130 12109
= 12126 1
* 263 11666
* 263 11675
+ 12133 12134
* 442 11712
* 442 11720
+ 12136 12137
= 12138 1
+ 11669 12134
+ 11714 12137
= 12141 11748
= 12137 1
* 263 11674
* 1 12144
* 442 11719
* 5 12146
= 12147 59
= 12146 1
* 263 11055
* 5 12150
* 442 11718
* 17 12152
= 12153 70
= 12152 1
* 11667 442
* 11684 1
* 127 8764
= 12157 12158
* 8811 1
* 263 59
= 12160 12161
all 12162
spec 86 112 2915
spec 12163 263 12164
spec 12159 442 12165
* 263 112
* 12167 442
* 442 127
* 12169 652
= 12170 9536
spec 8792 112 8793
refl 12168
law 12173
subst 12171 12167 11667 12172 12174
= 1 12170
* 12169 1
* 127 1
* 442 12178
= 12177 12179
spec 8829 112 8830
spec 12180 442 12181
subst 12176 12168 12150 12182 12174
subst 12155 12168 12156 12175 12183
subst 12155 12156 11671 12166 12184
refl 12151
law 12186
subst 12154 12150 11671 12185 12187
* 8798 11055
spec 8803 11055 8809
* 8811 11055
* 8813 11718
* 1 11718
= 12192 12193
refl 12191
law 12195
subst 12194 8811 8798 8817 12196
= 1 12192
spec 8824 11055 8831
subst 12198 12191 12144 12199 12196
subst 12149 12191 12189 12197 12200
subst 12149 12189 12151 12190 12201
subst 12149 12151 11672 12188 12202
refl 12145
law 12204
subst 12148 12144 11672 12203 12205
* 1 263
* 12207 11674
* 9556 1
* 5 8764
= 12209 12210
spec 86 1 2915
spec 85 263 12212
spec 12211 11674 12213
* 263 1
* 12215 11674
* 9564 11719
* 1 11719
= 12217 12218
spec 8792 1 8793
refl 12216
law 12221
subst 12219 12215 12207 12220 12222
= 1 12217
* 9564 1
* 442 59
= 12225 12226
spec 8829 1 8830
spec 12227 11674 12228
subst 12224 12216 12134 12229 12222
subst 12143 12216 12208 12223 12230
subst 12143 12208 12145 12214 12231
subst 12143 12145 11673 12206 12232
refl 12140
law 12234
subst 12142 12134 11673 12233 12235
+ 1 12137
= 12138 12237
= 12136 1
* 263 11665
* 1 12240
* 442 11711
* 5 12242
= 12243 59
= 12242 1
* 5 12167
* 17 12169
= 12247 70
refl 12246
law 12249
subst 12248 12167 11667 12172 12250
* 8798 112
spec 8803 112 8809
* 8811 112
* 8813 127
* 1 127
= 12255 12256
refl 12254
law 12258
subst 12257 8811 8798 8817 12259
= 1 12255
spec 8824 112 8831
subst 12261 12254 12240 12262 12259
subst 12245 12254 12252 12260 12263
subst 12245 12252 12246 12253 12264
subst 12245 12246 11668 12251 12265
refl 12241
law 12267
subst 12244 12240 11668 12266 12268
* 12207 11665
spec 12211 11665 12213
* 12215 11665
* 9564 11711
* 1 11711
= 12273 12274
refl 12272
law 12276
subst 12275 12215 12207 12220 12277
= 1 12273
spec 12227 11665 12228
subst 12279 12272 12133 12280 12277
subst 12239 12272 12270 12278 12281
subst 12239 12270 12241 12271 12282
subst 12239 12241 11669 12269 12283
refl 12135
law 12285
subst 12238 12133 11669 12284 12286
subst 12139 12140 12068 12236 12287
* 442 11741
+ 12136 8764
= 12289 12290
* 652 8
+ 8825 8763
= 12292 12293
all 12294
spec 74 263 2915
spec 12295 11666 12296
spec 12291 11675 12297
subst 12132 12135 12068 12288 12298
refl 12129
law 12300
subst 12131 12123 12068 12299 12301
+ 1 12126
= 12127 12303
= 12125 1
* 51 11666
* 51 11675
+ 12306 12307
* 51 11712
* 51 11720
+ 12309 12310
= 12311 1
+ 11666 12307
+ 11712 12310
= 12314 11741
spec 56 11675 2915
refl 12313
law 12317
subst 12315 12307 11675 12316 12318
+ 1 12310
= 12311 12320
spec 56 11666 2915
refl 12308
law 12323
subst 12321 12306 11666 12322 12324
subst 12312 12313 12063 12319 12325
* 51 11741
+ 12309 55
= 12327 12328
* 51 8
+ 237 55
= 12330 12331
all 12332
spec 74 51 2915
spec 12333 11666 12334
spec 12329 11675 12335
subst 12305 12308 12063 12326 12336
refl 12124
law 12338
subst 12304 12122 12063 12337 12339
subst 12128 12129 12069 12302 12340
spec 11199 12063 11200
subst 12067 12124 12069 12341 12342
subst 12067 12069 11697 12121 12343
* 10808 10996
* 10691 11003
= 12346 11197
= 11003 1
* 1 9556
+ 64 12349
* 12350 112
* 5 9558
+ 8781 12352
* 12353 127
= 12354 1
* 64 112
* 12349 112
+ 12356 12357
* 8781 127
* 12352 127
+ 12359 12360
= 12361 1
+ 11666 12357
+ 11712 12360
= 12364 11741
= 12360 1
* 9556 112
* 1 12367
* 9558 127
* 5 12369
= 12370 59
= 12369 1
* 5 8788
* 652 127
* 17 12374
= 12375 70
spec 9550 112 9551
refl 12373
law 12378
subst 12376 8788 11055 12377 12379
spec 9561 112 9562
subst 12372 12373 11674 12380 12381
refl 12368
law 12383
subst 12371 12367 11674 12382 12384
* 12352 1
* 5 9559
= 12386 12387
spec 85 9556 12212
spec 12388 112 12389
subst 12366 12368 11675 12385 12390
refl 12363
law 12392
subst 12365 12357 11675 12391 12393
+ 1 12360
= 12361 12395
* 8781 1
* 5 70
= 12397 12398
spec 85 5 12212
spec 12399 112 12400
refl 12358
law 12402
subst 12396 12356 11666 12401 12403
subst 12362 12363 12063 12394 12404
* 12353 1
+ 12397 12386
= 12406 12407
+ 8783 5
* 12409 1
+ 8847 59
= 12410 12411
all 12412
spec 80 64 2915
spec 12413 12349 12414
spec 12408 112 12415
subst 12355 12358 12063 12405 12416
= 11003 12256
= 11002 1
+ 5 9556
* 12420 1
+ 17 9558
* 12422 5
= 12423 1
+ 59 12209
* 9558 5
+ 69 12426
= 12427 1
+ 64 12209
+ 8781 12426
+ 8781 1
= 12430 12431
= 12426 1
* 5 8791
* 5 652
* 17 12435
= 12436 1
* 64 442
spec 12399 442 12400
* 69 652
= 12440 9536
* 1 17
= 70 12442
spec 66 5 2915
spec 12443 1 12444
refl 6746
law 12446
subst 12441 59 64 12445 12447
= 1 12440
spec 8807 1 8808
spec 84 442 12450
subst 12449 6746 12434 12451 12447
subst 12437 6746 12438 12448 12452
subst 12437 12438 12349 12439 12453
* 17 8825
= 12455 70
spec 9550 1 9551
refl 12210
law 12458
subst 12456 8764 8791 12457 12459
spec 9561 1 9562
subst 12433 12210 12434 12460 12461
subst 12433 12434 12349 12454 12462
refl 12429
law 12464
subst 12432 12209 12349 12463 12465
+ 1 12426
= 12427 12467
refl 12425
law 12469
subst 12468 59 64 12445 12470
subst 12428 12429 12350 12466 12471
* 12422 1
+ 70 9559
= 12473 12474
* 135 1
+ 749 59
= 12476 12477
all 12478
spec 80 5 2915
spec 12479 9556 12480
spec 12475 1 12481
subst 12424 12425 12350 12472 12482
= 11002 64
= 9854 1
* 10691 5
* 10762 17
= 12487 1
+ 237 9564
+ 4621 9566
= 12490 1
+ 5 9564
+ 17 9566
= 12493 25
refl 12492
law 12495
subst 12494 9564 9556 9569 12496
+ 1 9566
= 12490 12498
spec 56 5 2915
refl 12489
law 12501
subst 12499 237 5 12500 12502
subst 12491 12492 12420 12497 12503
spec 11233 5 11234
subst 12488 12489 12420 12504 12505
= 9854 12442
refl 444
law 12508
subst 12507 443 10691 10799 12509
subst 12485 12486 12420 12506 12510
refl 10995
law 12512
subst 12484 444 12420 12511 12513
subst 12419 12421 12350 12483 12514
subst 12418 10995 12350 12515 11660
subst 12348 12351 12063 12417 12516
refl 12345
law 12518
subst 12347 10996 12063 12517 12519
* 1 11003
= 11004 12521
refl 10997
law 12523
subst 12522 274 10808 10857 12524
subst 12062 12345 12064 12520 12525
subst 12062 12064 11697 12344 12526
refl 12059
law 12528
subst 12061 10997 11697 12527 12529
+ 1 11004
= 11005 12531
= 11001 1
+ 11677 11680
* 10691 12534
+ 8777 11700
* 10762 12536
= 12537 1
+ 12534 11687
+ 12536 1
+ 8777 11833
= 12540 12541
spec 12053 11680 12054
spec 12542 11687 12543
* 51 12534
* 442 12534
+ 12545 12546
* 51 12536
* 652 12536
+ 12548 12549
= 12550 1
+ 12534 12546
+ 12536 12549
= 12553 12540
= 12549 1
+ 11686 11683
spec 11975 11683 11976
* 442 11677
* 442 11680
+ 12558 12559
* 652 8777
* 652 11700
+ 12561 12562
= 12563 1
+ 11686 12559
+ 11707 12562
= 12566 11973
= 12562 1
* 442 11679
* 1 12569
* 652 11699
* 5 12571
= 12572 59
= 12571 1
* 442 11678
* 5 12575
* 652 11670
* 17 12577
= 12578 70
= 12577 1
* 442 263
* 127 12581
* 652 442
* 263 12583
= 12584 12215
spec 9550 263 9551
refl 12582
law 12587
subst 12585 12581 11670 12586 12588
* 11684 263
* 11705 1
* 263 8763
= 12591 12592
all 12227
spec 86 127 2915
spec 12594 442 12595
spec 12593 263 12596
* 12169 263
* 652 263
* 12599 442
= 12600 8791
spec 9550 127 9551
refl 12598
law 12603
subst 12601 12169 11684 12602 12604
= 1 12600
* 12599 1
* 652 12215
= 12607 12608
spec 9581 127 9582
spec 12609 263 12610
subst 12606 12598 12575 12611 12604
subst 12580 12598 12590 12605 12612
subst 12580 12590 12582 12597 12613
subst 12580 12582 11681 12589 12614
refl 12576
law 12616
subst 12579 12575 11681 12615 12617
* 9556 11678
spec 9561 11678 9562
* 9564 11678
* 9566 11670
* 1 11670
= 12622 12623
refl 12621
law 12625
subst 12624 9564 9556 9569 12626
= 1 12622
spec 9576 11678 9583
subst 12628 12621 12569 12629 12626
subst 12574 12621 12619 12627 12630
subst 12574 12619 12576 12620 12631
subst 12574 12576 11682 12618 12632
refl 12570
law 12634
subst 12573 12569 11682 12633 12635
* 8791 11679
* 12435 1
* 5 8763
= 12638 12639
spec 85 442 12212
spec 12640 11679 12641
* 8764 11679
* 8825 11699
* 1 11699
= 12644 12645
refl 12643
law 12647
subst 12646 8764 8791 12457 12648
= 1 12644
spec 9581 1 9582
spec 8828 11679 12651
subst 12650 12643 12559 12652 12648
subst 12568 12643 12637 12649 12653
subst 12568 12637 12570 12642 12654
subst 12568 12570 11683 12636 12655
refl 12565
law 12657
subst 12567 12559 11683 12656 12658
+ 1 12562
= 12563 12660
= 12561 1
* 442 11676
* 1 12663
* 652 8776
* 5 12665
= 12666 59
= 12665 1
* 5 12169
* 17 12599
= 12670 70
refl 12669
law 12672
subst 12671 12169 11684 12602 12673
* 9556 127
spec 9561 127 9562
* 9564 127
* 9566 263
= 12678 12207
refl 12677
law 12680
subst 12679 9564 9556 9569 12681
= 1 12678
spec 9576 127 9583
subst 12683 12677 12663 12684 12681
subst 12668 12677 12675 12682 12685
subst 12668 12675 12669 12676 12686
subst 12668 12669 11685 12674 12687
refl 12664
law 12689
subst 12667 12663 11685 12688 12690
* 8791 11676
spec 12640 11676 12641
* 8764 11676
* 8825 8776
* 1 8776
= 12695 12696
refl 12694
law 12698
subst 12697 8764 8791 12457 12699
= 1 12695
spec 8828 11676 12651
subst 12701 12694 12558 12702 12699
subst 12662 12694 12692 12700 12703
subst 12662 12692 12664 12693 12704
subst 12662 12664 11686 12691 12705
refl 12560
law 12707
subst 12661 12558 11686 12706 12708
subst 12564 12565 12556 12659 12709
* 652 11759
+ 12561 8763
= 12711 12712
* 305 8
* 305 1
+ 9577 12715
= 12714 12716
all 12717
spec 74 442 2915
spec 12718 11677 12719
spec 12713 11680 12720
subst 12555 12560 12556 12710 12721
subst 12555 12556 11687 12557 12722
refl 12552
law 12724
subst 12554 12546 11687 12723 12725
+ 1 12549
= 12550 12727
= 12548 1
* 51 11677
* 51 11680
+ 12730 12731
* 51 8777
* 51 11700
+ 12733 12734
= 12735 1
+ 11677 12731
+ 8777 12734
= 12738 11759
spec 56 11680 2915
refl 12737
law 12741
subst 12739 12731 11680 12740 12742
+ 1 12734
= 12735 12744
spec 56 11677 2915
refl 12732
law 12747
subst 12745 12730 11677 12746 12748
subst 12736 12737 12534 12743 12749
* 51 11759
+ 12733 55
= 12751 12752
spec 12333 11677 12334
spec 12753 11680 12754
subst 12729 12732 12534 12750 12755
refl 12547
law 12757
subst 12728 12545 12534 12756 12758
subst 12551 12552 12539 12726 12759
spec 11233 12534 11234
subst 12538 12547 12539 12760 12761
subst 12538 12539 11689 12544 12762
* 10691 10993
* 10762 11000
= 12765 11231
= 11000 1
* 1 8798
+ 64 12768
* 12769 127
+ 8781 9532
* 12771 263
= 12772 1
* 64 127
* 12768 127
+ 12774 12775
* 9532 263
+ 8846 12777
= 12778 1
+ 11677 12775
+ 8777 12777
= 12781 11759
= 12777 1
* 8798 127
* 1 12784
* 8800 263
* 5 12786
= 12787 59
= 12786 1
* 263 127
* 5 12790
* 17 12581
= 12792 70
spec 8792 127 8793
refl 12791
law 12795
subst 12793 12790 11678 12794 12796
spec 8803 127 8809
subst 12789 12791 11679 12797 12798
refl 12785
law 12800
subst 12788 12784 11679 12799 12801
* 9532 1
* 5 8801
= 12803 12804
spec 85 8798 12212
spec 12805 127 12806
subst 12783 12785 11680 12802 12807
refl 12780
law 12809
subst 12782 12775 11680 12808 12810
+ 1 12777
= 12778 12812
spec 12399 127 12400
refl 12776
law 12815
subst 12813 12774 11677 12814 12816
subst 12779 12780 12534 12811 12817
* 12771 1
+ 12397 12803
= 12819 12820
spec 12413 12768 12414
spec 12821 127 12822
subst 12773 12776 12534 12818 12823
= 11000 12207
= 10999 1
+ 1 12207
* 5 12827
* 17 12420
= 12829 1
* 5 12207
+ 59 12831
* 17 9556
+ 69 12833
= 12834 1
+ 64 12831
+ 8781 12833
= 12837 12431
= 12833 1
* 64 263
spec 12399 263 12400
= 8768 8791
refl 1735
law 12843
subst 12842 59 64 12445 12844
= 1 8768
spec 84 263 12450
subst 12846 1735 12831 12847 12844
subst 12839 1735 12840 12845 12848
subst 12839 12840 12768 12841 12849
refl 12836
law 12851
subst 12838 12831 12768 12850 12852
+ 1 12833
= 12834 12854
refl 12832
law 12856
subst 12855 59 64 12445 12857
subst 12835 12836 12769 12853 12858
* 112 8
+ 148 749
= 12860 12861
all 12862
spec 74 5 2915
spec 12863 1 12864
spec 72 12207 12865
subst 12830 12832 12769 12859 12866
= 10999 70
= 444 1
* 10808 1
= 12486 1
+ 55 12215
= 12489 1
+ 1 12215
= 12492 8
refl 12874
law 12876
subst 12875 12215 12207 12220 12877
+ 1 9564
= 12489 12879
spec 56 1 2915
refl 12872
law 12882
subst 12880 55 1 12881 12883
subst 12873 12874 12827 12878 12884
spec 11199 1 11200
subst 12871 12872 12827 12885 12886
= 444 64
refl 9851
law 12889
subst 12888 274 10808 10857 12890
subst 12869 12870 12827 12887 12891
refl 10992
law 12893
subst 12868 9851 12827 12892 12894
subst 12826 12828 12769 12867 12895
subst 12825 10992 12769 12896 11407
subst 12767 12770 12534 12824 12897
refl 12764
law 12899
subst 12766 10993 12534 12898 12900
* 1 11000
= 11001 12902
refl 10994
law 12904
subst 12903 443 10691 10799 12905
subst 12533 12764 12535 12901 12906
subst 12533 12535 11689 12763 12907
refl 10998
law 12909
subst 12532 10994 11689 12908 12910
subst 11006 12059 11698 12530 12911
subst 11006 11698 11693 12058 12912
subst 11694 10998 11693 12913 12910
* 5 11670
* 1 12915
+ 12916 12349
+ 12768 12917
+ 64 12918
+ 112 127
* 12919 12920
* 17 11701
* 5 12922
+ 12923 12352
+ 9532 12924
+ 8781 12925
+ 127 263
* 12926 12927
= 12928 1
+ 11666 11677
+ 12930 11728
+ 11712 8777
+ 12932 11733
= 12933 1
+ 12932 1
= 12935 11793
spec 12117 11677 12118
spec 12936 11728 12937
subst 12934 11738 11693 11791 12938
* 64 12920
* 12918 12920
+ 12940 12941
* 8781 12927
* 12925 12927
+ 12943 12944
= 12945 1
+ 12930 12941
+ 12932 12944
= 12948 12935
= 12944 1
+ 11669 11680
+ 12951 11805
+ 11714 11700
+ 12953 11810
= 12954 1
+ 12953 1
= 12956 11859
* 112 11705
* 17 12958
+ 12959 5
+ 12960 1
+ 12959 8
= 12961 12962
all 12963
spec 23 11669 2915
spec 12964 11680 12965
spec 12957 11805 12966
subst 12955 11822 11728 11857 12967
* 12768 12920
* 12917 12920
+ 12969 12970
* 9532 12927
* 12924 12927
+ 12972 12973
= 12974 1
+ 12951 12970
+ 12953 12973
= 12977 12956
= 12973 1
+ 11673 11683
+ 12980 11879
+ 11717 11704
+ 12982 11884
= 12983 1
+ 12982 1
= 12985 11927
* 263 11911
* 112 12987
* 17 12988
+ 12989 5
+ 12990 1
+ 12989 8
= 12991 12992
all 12993
spec 23 11673 2915
spec 12994 11683 12995
spec 12986 11879 12996
subst 12984 11903 11805 11925 12997
* 12916 12920
* 12349 12920
+ 12999 13000
* 12923 12927
* 12352 12927
+ 13002 13003
= 13004 1
+ 12980 13000
+ 12982 13003
= 13007 12985
= 13003 1
* 12349 127
+ 12357 13010
* 12352 263
+ 12360 13012
= 13013 1
+ 11675 13010
+ 11720 13012
= 13016 11757
= 13012 1
* 1 12675
* 9558 263
* 5 13020
= 13021 59
= 13020 1
subst 13023 12669 11685 12674 12676
refl 13019
law 13025
subst 13022 12675 11685 13024 13026
spec 12388 127 12389
subst 13018 13019 11686 13027 13028
refl 13015
law 13030
subst 13017 13010 11686 13029 13031
+ 1 13012
= 13013 13033
refl 13011
law 13035
subst 13034 12357 11675 12391 13036
subst 13014 13015 11879 13032 13037
* 12352 128
+ 12360 12386
= 13039 13040
* 112 305
* 17 13042
* 13043 8
* 13043 5
* 13043 1
+ 13045 13046
= 13044 13047
all 13048
spec 74 12349 2915
spec 13049 112 13050
spec 13041 127 13051
subst 13009 13011 11879 13038 13052
refl 13006
law 13054
subst 13008 13000 11879 13053 13055
+ 1 13003
= 13004 13057
= 13002 1
* 12916 112
* 12916 127
+ 13060 13061
* 12923 127
* 12923 263
+ 13063 13064
= 13065 1
+ 11673 13061
+ 11717 13064
= 13068 11755
= 13064 1
* 12915 127
* 1 13071
* 12922 263
* 5 13073
= 13074 59
= 13073 1
* 11670 127
* 5 13077
* 11701 263
* 17 13079
= 13080 70
= 13079 1
* 263 11684
* 442 11705
= 13084 1
* 11678 442
* 11670 1
* 263 8764
= 13087 13088
spec 12594 263 12595
spec 13089 442 13090
* 12790 442
* 12581 652
= 13093 9536
refl 13092
law 13095
subst 13094 12790 11678 12794 13096
= 1 13093
* 12581 1
* 442 12215
= 13099 13100
spec 8829 127 8830
spec 13101 442 13102
subst 13098 13092 13083 13103 13096
subst 13085 13092 13086 13097 13104
subst 13085 13086 11681 13091 13105
* 263 12169
* 442 12599
= 13108 8764
refl 13107
law 13110
subst 13109 12169 11684 12602 13111
* 11701 1
* 442 8763
= 13113 13114
spec 8829 442 8830
spec 13115 127 13116
subst 13082 13107 13083 13112 13117
subst 13082 13083 11681 13106 13118
refl 13078
law 13120
subst 13081 13077 11681 13119 13121
* 12922 1
* 17 13113
= 13123 13124
spec 8807 11670 8808
spec 13125 127 13126
subst 13076 13078 11682 13122 13127
refl 13072
law 13129
subst 13075 13071 11682 13128 13130
* 12923 1
* 5 13123
= 13132 13133
spec 85 12915 12212
spec 13134 127 13135
subst 13070 13072 11683 13131 13136
refl 13067
law 13138
subst 13069 13061 11683 13137 13139
+ 1 13064
= 13065 13141
= 13063 1
* 12915 112
* 1 13144
* 12922 127
* 5 13146
= 13147 59
= 13146 1
* 11670 112
* 5 13150
* 11701 127
* 17 13152
= 13153 70
= 13152 1
* 263 8788
* 442 12374
= 13157 8764
refl 13156
law 13159
subst 13158 8788 11055 12377 13160
spec 13115 112 13116
subst 13155 13156 12150 13161 13162
subst 13155 12150 11671 12185 13163
refl 13151
law 13165
subst 13154 13150 11671 13164 13166
spec 13125 112 13126
subst 13149 13151 11672 13167 13168
refl 13145
law 13170
subst 13148 13144 11672 13169 13171
spec 13134 112 13135
subst 13143 13145 11673 13172 13173
refl 13062
law 13175
subst 13142 13060 11673 13174 13176
subst 13066 13067 12980 13140 13177
* 12923 128
+ 13063 13132
= 13179 13180
* 112 11911
* 17 13182
* 13183 8
* 13183 5
* 13183 1
+ 13185 13186
= 13184 13187
all 13188
spec 74 12916 2915
spec 13189 112 13190
spec 13181 127 13191
subst 13059 13062 12980 13178 13192
refl 13001
law 13194
subst 13058 12999 12980 13193 13195
subst 13005 13006 12981 13056 13196
* 12924 1
+ 13132 12386
= 13198 13199
+ 13183 5
* 13201 1
+ 13186 59
= 13202 13203
all 13204
spec 80 12916 2915
spec 13205 12349 13206
spec 13200 12920 13207
subst 12979 13001 12981 13197 13208
subst 12979 12981 11805 12998 13209
refl 12976
law 13211
subst 12978 12970 11805 13210 13212
+ 1 12973
= 12974 13214
= 12972 1
* 12768 112
+ 13217 12775
* 9532 127
+ 13219 12777
= 13220 1
+ 11669 12775
+ 11714 12777
= 13223 11748
refl 13222
law 13225
subst 13224 12775 11680 12808 13226
= 13220 12812
= 13219 1
* 1 12252
* 8800 127
* 5 13231
= 13232 59
= 13231 1
subst 13234 12246 11668 12251 12253
refl 13230
law 13236
subst 13233 12252 11668 13235 13237
spec 12805 112 12806
subst 13229 13230 11669 13238 13239
refl 13218
law 13241
subst 13228 13217 11669 13240 13242
subst 13221 13222 12951 13227 13243
* 9532 128
+ 13219 12803
= 13245 13246
* 17 11124
* 13248 8
* 13248 5
* 13248 1
+ 13250 13251
= 13249 13252
all 13253
spec 74 12768 2915
spec 13254 112 13255
spec 13247 127 13256
subst 13216 13218 12951 13244 13257
refl 12971
law 13259
subst 13215 12969 12951 13258 13260
subst 12975 12976 12952 13213 13261
* 12925 1
+ 12803 13198
= 13263 13264
+ 13248 5
* 13266 1
+ 13251 59
= 13267 13268
all 13269
spec 80 12768 2915
spec 13270 12917 13271
spec 13265 12920 13272
subst 12950 12971 12952 13262 13273
subst 12950 12952 11728 12968 13274
refl 12947
law 13276
subst 12949 12941 11728 13275 13277
+ 1 12944
= 12945 13279
= 12943 1
+ 12356 12774
+ 12359 8846
= 13283 1
+ 11666 12774
+ 11712 8846
= 13286 11741
refl 13285
law 13288
subst 13287 12774 11677 12814 13289
+ 1 8846
= 13283 13291
refl 13282
law 13293
subst 13292 12356 11666 12401 13294
subst 13284 13285 12930 13290 13295
* 8781 128
+ 12359 12397
= 13297 13298
* 8783 8
* 8783 5
+ 13301 8847
= 13300 13302
all 13303
spec 74 64 2915
spec 13304 112 13305
spec 13299 127 13306
subst 13281 13282 12930 13296 13307
refl 12942
law 13309
subst 13280 12940 12930 13308 13310
subst 12946 12947 12931 13278 13311
* 12926 1
+ 12397 13263
= 13313 13314
spec 12413 12918 12414
spec 13315 12920 13316
subst 12929 12942 12931 13312 13317
subst 12929 12931 11693 12939 13318
* 12919 608
* 12926 1878
= 13321 13313
+ 1 263
= 300 13323
spec 15 127 2915
spec 13324 112 13325
refl 13320
law 13327
subst 13322 608 12920 13326 13328
* 1 1878
= 10990 13330
= 10989 1
* 12420 12827
* 12422 12420
= 13334 1
+ 12769 12917
+ 12771 1
+ 9532 1
+ 8781 13338
= 13337 13339
+ 12409 1
+ 8783 8
= 13341 13342
all 13343
spec 23 64 2915
spec 13344 12768 13345
spec 13340 12917 13346
* 9556 12827
+ 12828 13348
* 9558 12420
+ 12829 13350
= 13351 1
+ 12769 13348
+ 12771 13350
= 13354 13337
= 13350 1
+ 12349 12916
+ 12352 1
+ 1 12352
= 13358 13359
spec 15 12349 2915
spec 13360 12916 13361
* 9556 12207
+ 12209 13363
* 9558 9556
+ 12426 13365
= 13366 1
+ 12349 13363
+ 12352 13365
= 13369 13358
= 13365 1
* 5 12623
* 5 11701
* 17 13373
= 13374 1
* 64 11670
spec 12399 11670 12400
* 59 11670
* 69 11701
* 1 11701
= 13379 13380
refl 13378
law 13382
subst 13381 59 64 12445 13383
= 1 13379
spec 84 11670 12450
subst 13385 13378 13372 13386 13383
subst 13375 13378 13376 13384 13387
subst 13375 13376 12916 13377 13388
* 442 12207
* 5 13390
* 652 9556
* 17 13392
= 13393 70
= 13392 1
* 1 12581
* 5 12583
= 13397 59
refl 13396
law 13399
subst 13398 12581 11670 12586 13400
* 8791 263
spec 12640 263 12641
* 8764 263
* 8825 442
= 13405 8791
refl 13404
law 13407
subst 13406 8764 8791 12457 13408
= 1 13405
spec 8828 263 12651
subst 13410 13404 13390 13411 13408
subst 13395 13404 13402 13409 13412
subst 13395 13402 13396 13403 13413
subst 13395 13396 12623 13401 13414
refl 13391
law 13416
subst 13394 13390 12623 13415 13417
spec 9561 12207 9562
subst 13371 13391 13372 13418 13419
subst 13371 13372 12916 13389 13420
refl 13368
law 13422
subst 13370 13363 12916 13421 13423
+ 1 13365
= 13366 13425
refl 13364
law 13427
subst 13426 12209 12349 12463 13428
subst 13367 13368 13357 13424 13429
* 9558 8
+ 12426 9559
= 13431 13432
* 13042 8
* 13042 5
* 13042 1
+ 13435 13436
= 13434 13437
all 13438
spec 74 9556 2915
spec 13439 1 13440
spec 13433 12207 13441
subst 13356 13364 13357 13430 13442
subst 13356 13357 12917 13362 13443
refl 13353
law 13445
subst 13355 13348 12917 13444 13446
+ 1 13350
= 13351 13448
refl 13349
law 13450
subst 13449 12828 12769 12867 13451
subst 13352 13353 13336 13447 13452
spec 12475 12827 12481
subst 13335 13349 13336 13453 13454
subst 13335 13336 12919 13347 13455
* 12420 9851
* 12422 444
= 13458 12473
refl 13457
law 13460
subst 13459 9851 12827 12892 13461
* 1 444
= 10989 13463
refl 9852
law 13465
subst 13464 444 12420 12511 13466
subst 13332 13457 13333 13462 13467
subst 13332 13333 12919 13456 13468
refl 9853
law 13470
subst 13331 9852 12919 13469 13471
subst 10991 13320 12921 13329 13472
subst 10991 12921 11693 13319 13473
subst 10991 11693 10998 12914 13474
subst 10991 10998 9854 11664 13475
mp 9855 10988 13476
mp 9850 2915 13477
intro 13478
gen 13479
mp 8659 8660 13480
intro 13481
dne 13482
mp 9819 2915 13483
intro 13484
gen 13485
mp 8659 8660 13486
intro 13487
dne 13488
mp 9787 2915 13489
intro 13490
gen 13491
mp 8659 8660 13492
intro 13493
dne 13494
intro 13495
intro 13496
intro 13497
gen 13498
gen 13499
gen 13500
gen 13501
gen 13502
mp 1916 9762 13503
intro 13504
mp 1422 2915 2915
intro 13506
intro 13507
mp 1424 2915 13508
intro 13509
dne 13510
spec 1320 112 2915
mp 1252 13512 2915
intro 13513
mp 1322 13511 13514
= 8773 112
= 8774 127
* 127 112
* 13518 652
= 13519 263
* 12790 305
= 13521 442
* 12581 292
= 13523 1
= 294 1334
imp 13525 89
all 13526
imp 13527 89
+ 1339 292
= 17 13529
imp 13530 89
all 13531
imp 13532 89
imp 13533 89
imp 13528 13534
imp 13535 89
imp 13536 89
imp 1331 13537
imp 13538 89
imp 13539 89
imp 322 13540
imp 13541 89
imp 13542 89
all 13543
imp 13544 89
imp 13545 89
all 13546
imp 13547 89
= 2801 3098
imp 13549 89
all 13550
imp 13551 89
+ 3103 275
= 17 13553
imp 13554 89
all 13555
imp 13556 89
imp 13557 89
imp 13552 13558
imp 13559 89
imp 13560 89
imp 3095 13561
imp 13562 89
imp 13563 89
imp 322 13564
imp 13565 89
imp 13566 89
all 13567
imp 13568 89
imp 13569 89
all 13570
imp 13571 89
= 441 3098
imp 13573 89
all 13574
imp 13575 89
+ 3103 112
= 17 13577
imp 13578 89
all 13579
imp 13580 89
imp 13581 89
imp 13576 13582
imp 13583 89
imp 13584 89
imp 3095 13585
imp 13586 89
imp 13587 89
imp 322 13588
imp 13589 89
imp 13590 89
all 13591
imp 13592 89
imp 13593 89
all 13594
imp 13595 89
= 652 1
imp 13596 13597
imp 13572 13598
= 441 370
imp 13600 89
all 13601
imp 13602 89
+ 375 112
= 17 13604
imp 13605 89
all 13606
imp 13607 89
imp 13608 89
imp 13603 13609
imp 13610 89
imp 13611 89
imp 365 13612
imp 13613 89
imp 13614 89
imp 322 13615
imp 13616 89
imp 13617 89
all 13618
imp 13619 89
imp 13620 89
all 13621
imp 13622 89
imp 13623 104
imp 8986 13624
all 13625
spec 1648 275 2915
spec 13626 442 13627
spec 13599 17 13628
mp 13548 13629 2915
mp 1359 13630 2915
refl 442
law 13632
subst 4645 442 17 13631 13633
* 12207 292
= 13635 112
= 1 442
= 3078 1370
imp 13638 89
all 13639
imp 13640 89
+ 1375 305
= 17 13642
imp 13643 89
all 13644
imp 13645 89
imp 13646 89
imp 13641 13647
imp 13648 89
imp 13649 89
imp 1367 13650
imp 13651 89
imp 13652 89
imp 322 13653
imp 13654 89
imp 13655 89
all 13656
imp 13657 89
imp 13658 89
all 13659
imp 13660 89
= 441 1334
imp 13662 89
all 13663
imp 13664 89
+ 1339 112
= 17 13666
imp 13667 89
all 13668
imp 13669 89
imp 13670 89
imp 13665 13671
imp 13672 89
imp 13673 89
imp 1331 13674
imp 13675 89
imp 13676 89
imp 322 13677
imp 13678 89
imp 13679 89
all 13680
imp 13681 89
imp 13682 89
all 13683
imp 13684 89
= 442 1
imp 13685 13686
imp 13548 13687
imp 13596 104
imp 8919 13689
all 13690
spec 1648 292 2915
spec 13691 263 13692
spec 13688 5 13693
mp 13661 13694 2915
mp 1395 13695 2915
refl 263
law 13697
subst 13637 263 5 13696 13698
* 70 292
= 13700 112
= 1 263
= 1311 1709
imp 13703 89
all 13704
imp 13705 89
+ 1714 652
= 17 13707
imp 13708 89
all 13709
imp 13710 89
imp 13711 89
imp 13706 13712
imp 13713 89
imp 13714 89
imp 1706 13715
imp 13716 89
imp 13717 89
imp 322 13718
imp 13719 89
imp 13720 89
all 13721
imp 13722 89
imp 13723 89
all 13724
imp 13725 89
= 3078 408
imp 13727 89
all 13728
imp 13729 89
+ 413 305
= 17 13731
imp 13732 89
all 13733
imp 13734 89
imp 13735 89
imp 13730 13736
imp 13737 89
imp 13738 89
imp 403 13739
imp 13740 89
imp 13741 89
imp 322 13742
imp 13743 89
imp 13744 89
all 13745
imp 13746 89
imp 13747 89
all 13748
imp 13749 89
= 263 1
imp 10894 13751
imp 13750 13752
= 441 1370
imp 13754 89
all 13755
imp 13756 89
+ 1375 112
= 17 13758
imp 13759 89
all 13760
imp 13761 89
imp 13762 89
imp 13757 13763
imp 13764 89
imp 13765 89
imp 1367 13766
imp 13767 89
imp 13768 89
imp 322 13769
imp 13770 89
imp 13771 89
all 13772
imp 13773 89
imp 13774 89
all 13775
imp 13776 89
imp 13777 104
imp 1395 13778
all 13779
spec 1648 652 2915
spec 13780 127 13781
spec 13753 1 13782
mp 13726 13783 2915
imp 952 362
all 13785
all 13786
* 256 5
s 13788
= 405 13789
imp 13790 89
all 13791
imp 13792 89
* 1 13789
+ 13794 127
= 17 13795
imp 13796 89
all 13797
imp 13798 89
imp 13799 89
imp 13793 13800
imp 13801 89
imp 13802 89
imp 13787 13803
imp 13804 89
imp 13805 89
imp 322 13806
imp 13807 89
imp 13808 89
all 13809
imp 13810 89
imp 13811 89
all 13812
imp 13813 89
+ 292 652
= 1323 13815
+ 1 127
+ 1 305
= 13817 13818
= 127 305
imp 13819 13820
= 13323 13
= 263 5
imp 13822 13823
all 13824
spec 46 112 2915
spec 13825 652 13826
spec 13821 292 13827
+ 275 127
= 13829 1
+ 275 305
= 1 13831
refl 13815
law 13833
subst 13832 13815 275 2915 13834
subst 13830 275 13815 13835 2915
mp 13816 13828 13836
subst 13814 112 652 13837 2915
mp 8706 13784 13838
refl 127
law 13840
subst 13702 127 1 13839 13841
subst 13701 1 127 13842 2915
subst 13636 5 263 13699 13843
subst 13524 17 442 13634 13844
intro 13845
mp 1397 2915 2915
intro 13847
intro 13848
mp 1399 2915 13849
intro 13850
dne 13851
mp 1397 13846 13852
intro 13853
mp 470 2915 2915
intro 13855
intro 13856
mp 1399 2915 13857
intro 13858
dne 13859
mp 470 13854 13860
intro 13861
mp 1400 2915 2915
intro 13863
intro 13864
mp 1402 2915 13865
intro 13866
dne 13867
mp 1400 13862 13868
intro 13869
mp 1395 2915 2915
intro 13871
intro 13872
mp 1402 2915 13873
intro 13874
dne 13875
mp 1395 13870 13876
intro 13877
mp 1403 2915 2915
intro 13879
intro 13880
mp 1405 2915 13881
intro 13882
dne 13883
mp 1403 13878 13884
intro 13885
mp 1359 2915 2915
intro 13887
intro 13888
mp 1405 2915 13889
intro 13890
dne 13891
mp 1359 13886 13892
intro 13893
mp 1406 2915 2915
intro 13895
intro 13896
mp 1408 2915 13897
intro 13898
dne 13899
mp 1406 13894 13900
intro 13901
mp 1324 2915 2915
intro 13903
intro 13904
mp 1408 2915 13905
intro 13906
dne 13907
mp 1324 13902 13908
intro 13909
mp 1409 13910 2915
mp 13522 2915 13911
intro 13912
gen 13913
mp 1411 2915 13914
intro 13915
dne 13916
mp 13520 2915 13917
intro 13918
gen 13919
mp 1414 2915 13920
intro 13921
dne 13922
mp 13517 2915 13923
intro 13924
gen 13925
mp 1417 2915 13926
intro 13927
dne 13928
mp 13516 2915 13929
intro 13930
gen 13931
mp 1420 13515 13932
intro 13933
dne 13934
intro 13935
intro 13936
intro 13937
intro 13938
intro 13939
gen 13940
gen 13941
gen 13942
gen 13943
gen 13944
gen 13945
gen 13946
mp 1661 13505 13947
intro 13948
= 405 2588
imp 13950 89
all 13951
imp 13952 89
+ 2593 127
= 17 13954
imp 13955 89
all 13956
imp 13957 89
imp 13958 89
imp 13953 13959
imp 13960 89
imp 13961 89
imp 9684 13962
imp 13963 89
imp 13964 89
imp 322 13965
imp 13966 89
imp 13967 89
all 13968
imp 13969 89
imp 13970 89
all 13971
imp 13972 89
imp 9696 104
imp 13973 13974
all 13975
all 13976
imp 1648 13977
all 13978
imp 1548 104
imp 1489 13980
all 13981
all 13982
ind 1648
spec 1550 5 2915
mp 1489 13985 2915
subst 8022 51 1 9672 13986
intro 13987
intro 13988
gen 13989
gen 13990
mp 13983 13984 13991
= 17 572
imp 13993 89
imp 470 13994
imp 13995 89
imp 13996 89
all 13997
= 169 617
imp 13999 89
all 14000
imp 14001 89
imp 14002 362
all 14003
all 14004
imp 3304 89
imp 14005 14006
imp 14007 89
imp 14008 89
imp 322 14009
imp 14010 89
imp 14011 89
all 14012
imp 14013 89
imp 14014 89
all 14015
imp 14016 89
= 5 1007
imp 14018 89
imp 8735 14019
imp 14020 89
imp 14021 89
all 14022
imp 14023 89
imp 14017 14024
spec 1619 17 2915
spec 14025 5 14026
mp 13973 14027 2915
= 17 1007
imp 14029 89
imp 8735 14030
imp 14031 89
imp 14032 89
all 14033
= 405 3291
imp 14035 89
all 14036
imp 14037 89
+ 3296 127
= 17 14039
imp 14040 89
all 14041
imp 14042 89
imp 14043 89
imp 14038 14044
imp 14045 89
imp 14046 89
imp 14005 14047
imp 14048 89
imp 14049 89
imp 322 14050
imp 14051 89
imp 14052 89
all 14053
imp 14054 89
imp 14055 89
all 14056
imp 14057 89
imp 4360 362
all 14059
all 14060
= 441 3788
imp 14062 89
all 14063
imp 14064 89
+ 3793 112
= 17 14066
imp 14067 89
all 14068
imp 14069 89
imp 14070 89
imp 14065 14071
imp 14072 89
imp 14073 89
imp 14061 14074
imp 14075 89
imp 14076 89
imp 322 14077
imp 14078 89
imp 14079 89
all 14080
imp 14081 89
imp 14082 89
all 14083
imp 14084 89
= 5 9851
imp 14086 89
imp 8657 14087
imp 14088 89
imp 14089 89
all 14090
imp 14091 89
imp 14085 14092
spec 1619 112 2915
spec 14093 5 14094
mp 14058 14095 2915
= 11008 1
mp 14029 2915 2915
intro 14098
intro 14099
mp 14031 2915 14100
intro 14101
dne 14102
subst 7298 17 1007 14103 7300
= 11008 9851
imp 8657 8022
imp 644 14106
imp 9140 104
imp 2012 14108
all 14109
spec 14110 5 2915
spec 14107 1 14111
= 112 1004
imp 14113 89
imp 680 14114
mp 680 2915 2915
intro 14116
intro 14117
mp 14115 2915 14118
intro 14119
dne 14120
mp 680 14112 14121
mp 8735 2915 2915
intro 14123
intro 14124
mp 14031 2915 14125
intro 14126
dne 14127
mp 8735 14122 14128
refl 1004
law 14130
subst 14105 5 1 14129 14131
subst 14097 1007 17 14104 14132
mp 14113 2915 2915
intro 14134
intro 14135
mp 14115 2915 14136
intro 14137
dne 14138
subst 8772 1004 17 14133 14139
mp 7276 2915 14140
intro 14141
gen 14142
mp 14034 14096 14143
intro 14144
dne 14145
mp 37 2915 14146
intro 14147
gen 14148
mp 13998 14028 14149
intro 14150
dne 14151
intro 14152
intro 14153
gen 14154
gen 14155
intro 14156
gen 14157
mp 13979 13992 14158
mp 1649 13949 14159
intro 14160
imp 13998 89
= 112 1007
imp 14163 89
imp 8735 14164
imp 14165 89
imp 14166 89
all 14167
imp 14168 89
s 11008
= 7 14170
imp 14171 89
all 14172
imp 14173 89
* 1 14170
+ 14175 5
= 112 14176
imp 14177 89
all 14178
imp 14179 89
imp 14180 89
imp 14174 14181
imp 14182 89
imp 14183 89
all 14184
= 263 335
imp 14186 89
all 14187
imp 14188 89
imp 14189 89
imp 333 14190
imp 14191 89
imp 14192 89
all 14193
imp 14194 89
all 14195
spec 604 5 2915
spec 14196 1 14197
spec 602 112 14198
= 127 9851
imp 14200 89
imp 8657 14201
imp 14202 89
imp 14203 89
all 14204
imp 14205 89
spec 14204 1 2915
= 127 315
imp 14208 89
all 14209
imp 14210 89
imp 14211 89
imp 314 14212
imp 14213 89
= 442 335
imp 14215 89
all 14216
imp 14217 89
imp 14218 89
imp 333 14219
imp 14220 89
= 442 354
imp 14222 89
all 14223
imp 14224 89
imp 14225 89
imp 352 14226
imp 14227 89
imp 14221 14228
imp 437 14229
all 14230
all 14231
= 169 445
imp 14233 89
all 14234
imp 14235 89
+ 450 17
= 127 14237
imp 14238 89
all 14239
imp 14240 89
imp 14241 89
imp 14236 14242
imp 14243 89
imp 14244 89
imp 14232 14245
imp 14246 89
imp 14247 89
imp 14214 14248
imp 14249 89
imp 14250 89
all 14251
imp 14252 89
spec 8733 17 2915
= 310 4622
imp 14255 89
all 14256
imp 14257 89
+ 4627 51
= 112 14259
imp 14260 89
all 14261
imp 14262 89
imp 14263 89
imp 14258 14264
imp 14265 89
* 346 127
s 14267
= 345 14268
imp 14269 89
all 14270
imp 14271 89
* 1 14268
+ 14273 343
= 263 14274
imp 14275 89
all 14276
imp 14277 89
imp 14278 89
imp 14272 14279
imp 14280 89
imp 1180 14281
imp 1579 14282
all 14283
all 14284
imp 14285 14184
imp 14286 89
imp 14287 89
imp 14266 14288
imp 14289 89
spec 14251 5 2915
mp 14266 2915 2915
= 7 840
imp 14293 89
all 14294
imp 14295 89
+ 5158 5
= 442 14297
imp 14298 89
all 14299
imp 14300 89
imp 14301 89
imp 14296 14302
imp 14303 89
+ 13789 1
= 14305 5168
imp 14306 89
all 14307
imp 14308 89
+ 5173 13788
= 442 14310
imp 14311 89
all 14312
imp 14313 89
imp 14314 89
imp 14309 14315
imp 14316 89
imp 14304 14317
imp 7078 14318
* 346 442
s 14320
= 345 14321
imp 14322 89
all 14323
imp 14324 89
* 1 14321
+ 14326 343
= 652 14327
imp 14328 89
all 14329
imp 14330 89
imp 14331 89
imp 14325 14332
imp 14333 89
imp 967 14334
imp 4360 14335
all 14336
spec 14337 5 2915
spec 14319 1 14338
= 3714 653
imp 14340 89
all 14341
imp 14342 89
= 8889 5
imp 14344 89
all 14345
imp 14346 89
= 441 5
imp 14348 89
all 14349
imp 14350 89
imp 14347 14351
imp 7046 14352
imp 108 5075
imp 6448 14354
all 14355
spec 125 6 2915
spec 14356 442 14357
spec 14353 443 14358
mp 1579 14359 2915
spec 102 442 2915
mp 14343 14360 14361
mp 9681 14339 14362
mp 1180 14363 2915
intro 14364
intro 14365
gen 14366
gen 14367
mp 14285 2915 14368
mp 14183 14369 2915
intro 14370
mp 14287 14292 14371
intro 14372
mp 14290 14291 14373
intro 14374
mp 14253 14254 14375
intro 14376
mp 8735 2915 14377
+ 1584 1
* 1835 17
s 14380
= 14379 14381
imp 14382 89
all 14383
imp 14384 89
* 1 14381
+ 14386 1583
= 112 14387
imp 14388 89
all 14389
imp 14390 89
imp 14391 89
imp 14385 14392
imp 14393 89
= 405 14381
imp 14395 89
all 14396
imp 14397 89
+ 14386 127
= 112 14399
imp 14400 89
all 14401
imp 14402 89
imp 14403 89
imp 14398 14404
imp 14405 89
* 3289 112
s 14407
= 366 14408
imp 14409 89
all 14410
imp 14411 89
* 1 14408
+ 14413 263
= 127 14414
imp 14415 89
all 14416
imp 14417 89
imp 14418 89
imp 14412 14419
imp 14420 89
= 7 14408
imp 14422 89
all 14423
imp 14424 89
+ 14413 5
= 127 14426
imp 14427 89
all 14428
imp 14429 89
imp 14430 89
imp 14425 14431
imp 14432 89
imp 14433 8772
imp 14421 14434
* 3786 127
s 14436
= 169 14437
imp 14438 89
all 14439
imp 14440 89
* 1 14437
+ 14442 17
= 263 14443
imp 14444 89
all 14445
imp 14446 89
imp 14447 89
imp 14441 14448
imp 14449 89
= 7 14437
imp 14451 89
all 14452
imp 14453 89
+ 14442 5
= 263 14455
imp 14456 89
all 14457
imp 14458 89
imp 14459 89
imp 14454 14460
imp 14461 89
imp 14462 104
imp 14450 14463
all 14464
imp 14304 104
imp 5166 14466
all 14467
all 14468
= 652 265
imp 14470 89
all 14471
imp 14472 89
imp 14473 89
imp 262 14474
imp 14475 89
= 652 1053
imp 14477 89
all 14478
imp 14479 89
imp 14480 89
imp 1052 14481
imp 14482 89
imp 14483 104
imp 14476 14484
all 14485
all 14486
all 14487
spec 1066 17 2915
spec 14488 5 14489
spec 14469 404 14490
spec 14465 112 14491
spec 14435 1007 14492
mp 14406 14493 2915
= 366 274
imp 14495 89
all 14496
imp 14497 89
= 2309 443
imp 14499 89
all 14500
imp 14501 89
s 11011
= 7 14503
imp 14504 89
all 14505
imp 14506 89
* 1 14503
+ 14508 5
= 127 14509
imp 14510 89
all 14511
imp 14512 89
imp 14513 89
imp 14507 14514
imp 14515 89
+ 445 1
= 14517 14408
imp 14518 89
all 14519
imp 14520 89
+ 14413 444
= 127 14522
imp 14523 89
all 14524
imp 14525 89
imp 14526 89
imp 14521 14527
imp 14528 89
imp 14516 14529
imp 14502 14530
imp 9681 14282
all 14532
spec 14533 127 2915
spec 14531 1 14534
spec 92 404 2915
mp 14498 14535 14536
mp 14183 14537 2915
mp 14394 14494 14538
mp 14163 14378 14539
intro 14540
mp 14166 14207 14541
intro 14542
mp 14206 2915 14543
intro 14544
gen 14545
mp 14185 14199 14546
intro 14547
dne 14548
intro 14549
mp 1563 2915 2915
intro 14551
intro 14552
mp 1565 2915 14553
intro 14554
dne 14555
mp 1563 14550 14556
intro 14557
mp 1212 2915 2915
intro 14559
intro 14560
mp 1565 2915 14561
intro 14562
dne 14563
mp 1212 14558 14564
intro 14565
mp 1566 2915 2915
intro 14567
intro 14568
mp 1568 2915 14569
intro 14570
dne 14571
mp 1566 14566 14572
intro 14573
mp 322 2915 2915
intro 14575
intro 14576
mp 1568 2915 14577
intro 14578
dne 14579
mp 322 14574 14580
intro 14581
mp 1569 14582 2915
mp 14169 2915 14583
intro 14584
gen 14585
mp 1571 2915 14586
intro 14587
dne 14588
mp 14162 2915 14589
intro 14590
gen 14591
mp 1574 2915 14592
intro 14593
dne 14594
intro 14595
gen 14596
gen 14597
mp 1620 14161 14598
intro 14599
= 5 51
= 17 51
= 405 4622
imp 14603 89
all 14604
imp 14605 89
+ 4627 127
= 112 14607
imp 14608 89
all 14609
imp 14610 89
imp 14611 89
imp 14606 14612
imp 14613 89
imp 4635 7278
imp 14614 14615
= 169 4584
imp 14617 89
all 14618
imp 14619 89
+ 4589 17
= 127 14621
imp 14622 89
all 14623
imp 14624 89
imp 14625 89
imp 14620 14626
imp 14627 89
= 7 4584
imp 14629 89
all 14630
imp 14631 89
+ 4589 5
= 127 14633
imp 14634 89
all 14635
imp 14636 89
imp 14637 89
imp 14632 14638
imp 14639 89
imp 14640 104
imp 14628 14641
all 14642
= 442 1053
imp 14644 89
all 14645
imp 14646 89
imp 14647 89
imp 1052 14648
imp 14649 89
imp 14650 104
imp 4550 14651
all 14652
all 14653
all 14654
spec 1066 5 2915
spec 14655 1 14656
spec 1064 0 14657
spec 14643 17 14658
spec 14616 51 14659
mp 1536 14660 2915
mp 322 14661 2915
intro 14662
mp 1536 2915 2915
intro 14664
intro 14665
mp 1538 2915 14666
intro 14667
dne 14668
mp 1536 14663 14669
intro 14670
mp 720 2915 2915
intro 14672
intro 14673
mp 1538 2915 14674
intro 14675
dne 14676
mp 720 14671 14677
intro 14678
mp 1539 2915 2915
intro 14680
intro 14681
mp 1541 2915 14682
intro 14683
dne 14684
mp 1539 14679 14685
intro 14686
mp 1541 2915 14577
intro 14688
dne 14689
mp 322 14687 14690
intro 14691
mp 1542 14692 2915
mp 14602 2915 14693
intro 14694
gen 14695
mp 1544 2915 14696
intro 14697
dne 14698
mp 14601 2915 14699
intro 14700
gen 14701
mp 1547 2915 14702
intro 14703
dne 14704
intro 14705
gen 14706
mp 1551 14600 14707
intro 14708
imp 204 89
spec 998 1 2915
spec 997 5 14711
mp 14710 14712 2915
mp 186 2915 14713
intro 14714
dne 14715
intro 14716
gen 14717
gen 14718
mp 1524 14709 14719
intro 14720
imp 717 1438
= 2 17
imp 14723 89
all 14724
imp 14725 89
= 1440 263
imp 644 1498
imp 14728 89
imp 14729 89
imp 14727 14730
imp 14731 89
imp 14732 89
all 14733
imp 14734 89
imp 14735 89
all 14736
imp 14737 89
imp 14738 89
all 14739
imp 14740 89
imp 14741 89
all 14742
imp 14743 89
imp 14726 14744
imp 14745 89
imp 14722 14746
imp 14747 89
* 55 51
= 14749 1
+ 0 5
= 14751 5
+ 0 17
= 14753 17
= 14749 5
= 441 0
imp 14756 89
all 14757
imp 14758 89
imp 14759 1438
= 2 112
imp 14761 89
all 14762
imp 14763 89
= 1440 442
imp 1286 1498
imp 14766 89
imp 14767 89
imp 14765 14768
imp 14769 89
imp 14770 89
all 14771
imp 14772 89
imp 14773 89
all 14774
imp 14775 89
imp 14776 89
all 14777
imp 14778 89
imp 14779 89
all 14780
imp 14781 89
imp 14764 14782
imp 14783 89
imp 14760 14784
imp 14785 89
imp 14755 14786
imp 1609 14787
imp 732 14788
imp 1644 14789
imp 14754 14790
= 1440 112
= 405 0
imp 14793 89
all 14794
imp 14795 89
imp 14796 1438
= 2 127
imp 14798 89
all 14799
imp 14800 89
= 1440 652
imp 1988 1498
imp 14803 89
imp 14804 89
imp 14802 14805
imp 14806 89
imp 14807 89
all 14808
imp 14809 89
imp 14810 89
all 14811
imp 14812 89
imp 14813 89
all 14814
imp 14815 89
imp 14816 89
all 14817
imp 14818 89
imp 14801 14819
imp 14820 89
imp 14797 14821
imp 14822 89
imp 1491 14823
imp 470 14824
imp 1489 14825
imp 8395 14826
imp 14792 14827
all 14828
+ 0 127
= 14830 127
= 366 0
imp 14832 89
all 14833
imp 14834 89
imp 14835 1438
= 2 263
imp 14837 89
all 14838
imp 14839 89
= 1440 305
imp 1699 1498
imp 14842 89
imp 14843 89
imp 14841 14844
imp 14845 89
imp 14846 89
all 14847
imp 14848 89
imp 14849 89
all 14850
imp 14851 89
imp 14852 89
all 14853
imp 14854 89
imp 14855 89
all 14856
imp 14857 89
imp 14840 14858
imp 14859 89
imp 14836 14860
imp 14861 89
imp 1491 14862
imp 8735 14863
imp 1489 14864
imp 1465 14865
imp 14831 14866
all 14867
all 14868
= 2309 0
imp 14870 89
all 14871
imp 14872 89
imp 14873 1438
= 2 442
imp 14875 89
all 14876
imp 14877 89
= 1440 292
imp 2343 1498
imp 14880 89
imp 14881 89
imp 14879 14882
imp 14883 89
imp 14884 89
all 14885
imp 14886 89
imp 14887 89
all 14888
imp 14889 89
imp 14890 89
all 14891
imp 14892 89
imp 14893 89
all 14894
imp 14895 89
imp 14878 14896
imp 14897 89
imp 14874 14898
imp 14899 89
imp 1491 14900
imp 470 14901
imp 1489 14902
imp 644 14903
imp 14727 14904
all 14905
all 14906
all 14907
= 1311 0
imp 14909 89
all 14910
imp 14911 89
imp 14912 1316
= 2 652
imp 14914 89
all 14915
imp 14916 89
= 1440 275
imp 1489 1401
imp 14919 89
imp 14920 89
imp 1359 14921
imp 14922 89
imp 14923 89
imp 14918 14924
imp 14925 89
imp 14926 89
all 14927
imp 14928 89
imp 14929 89
all 14930
imp 14931 89
imp 14932 89
all 14933
imp 14934 89
imp 14935 89
all 14936
imp 14937 89
imp 14917 14938
imp 14939 89
imp 14913 14940
imp 14941 89
imp 472 14942
imp 470 14943
imp 1489 14944
imp 1286 14945
imp 14765 14946
all 14947
all 14948
all 14949
all 14950
spec 8601 0 8602
spec 14951 51 14952
spec 14908 5 14953
spec 14869 1 14954
spec 14829 51 14955
spec 14791 1 14956
spec 3 5 2915
mp 14752 14957 14958
mp 1205 14959 2915
mp 732 14960 2915
mp 1205 14961 2915
* 237 51
= 14963 1
= 14963 52
refl 14749
law 14966
subst 14965 55 1 12881 14967
subst 14964 52 1 8618 14968
mp 14750 14962 14969
mp 14748 2915 14970
intro 14971
gen 14972
mp 1248 8335 14973
intro 14974
dne 14975
gen 14976
mp 1520 14721 14977
intro 14978
spec 181 442 2915
= 3714 5
imp 14981 89
all 14982
imp 14983 89
= 3078 5
imp 14985 89
all 14986
imp 14987 89
imp 14984 14988
imp 7616 14989
= 294 17
imp 14991 89
all 14992
imp 14993 89
= 294 5
imp 14995 89
all 14996
imp 14997 89
imp 108 14998
imp 14994 14999
all 15000
spec 125 443 2915
spec 15001 263 15002
spec 14990 442 15003
mp 1315 15004 2915
mp 1322 15005 13514
mp 8530 14980 15006
intro 15007
dne 15008
intro 15009
mp 1317 2915 15010
+ 305 442
= 15012 292
imp 9140 7383
imp 15014 89
imp 15015 89
imp 433 15016
imp 15017 89
imp 15018 89
imp 2343 15019
imp 15020 89
imp 15021 89
imp 15013 15022
imp 15023 89
imp 15024 89
all 15025
imp 15026 89
imp 15027 89
all 15028
imp 15029 89
imp 15030 89
all 15031
imp 15032 89
spec 1419 112 2915
+ 652 263
= 15035 305
= 1311 408
imp 15037 89
all 15038
imp 15039 89
+ 413 652
= 17 15041
imp 15042 89
all 15043
imp 15044 89
imp 15045 89
imp 15040 15046
imp 15047 89
imp 15048 89
imp 403 15049
imp 15050 89
imp 15051 89
imp 322 15052
imp 15053 89
imp 15054 89
all 15055
imp 15056 89
imp 15057 89
all 15058
imp 15059 89
imp 11288 89
imp 8657 15061
imp 15062 89
imp 15063 89
imp 1734 15064
imp 15065 89
imp 15066 89
imp 15060 15067
imp 15068 89
imp 15069 89
imp 15036 15070
imp 15071 89
imp 15072 89
all 15073
imp 15074 89
imp 15075 89
all 15076
imp 15077 89
spec 15031 17 2915
= 6817 652
= 2309 1709
imp 15081 89
all 15082
imp 15083 89
+ 1714 442
= 17 15085
imp 15086 89
all 15087
imp 15088 89
imp 15089 89
imp 15084 15090
imp 15091 89
imp 15092 89
imp 1706 15093
imp 15094 89
imp 15095 89
imp 322 15096
imp 15097 89
imp 15098 89
all 15099
imp 15100 89
imp 15101 89
all 15102
imp 15103 89
imp 11280 89
imp 8735 15105
imp 15106 89
imp 15107 89
imp 1286 15108
imp 15109 89
imp 15110 89
imp 15104 15111
imp 15112 89
imp 15113 89
imp 15080 15114
imp 15115 89
imp 15116 89
all 15117
imp 15118 89
spec 15076 5 2915
spec 15117 1 2915
mp 1252 2915 2915
mp 1286 2915 2915
mp 1310 2915 2915
mp 472 13855 2915
intro 15125
mp 475 15124 15126
intro 15127
mp 1926 15123 15128
intro 15129
mp 1929 15122 15130
intro 15131
mp 1932 15121 15132
intro 15133
mp 15119 15120 15134
intro 15135
mp 15078 15079 15136
intro 15137
mp 15033 15034 15138
intro 15139
intro 15140
mp 1422 15011 15141
intro 15142
intro 15143
intro 15144
intro 15145
intro 15146
intro 15147
gen 15148
gen 15149
gen 15150
gen 15151
gen 15152
gen 15153
gen 15154
mp 1437 14979 15155
intro 15156
imp 1575 89
all 15158
imp 15159 89
imp 1249 15160
all 15161
imp 1548 89
all 15163
imp 15164 89
ind 1249
spec 15163 51 2915
mp 732 15167 2915
intro 15168
mp 15165 15166 15169
imp 9696 89
all 15171
imp 15172 89
spec 15171 58 2915
* 274 112
s 15175
+ 15176 1
= 15177 2588
imp 15178 89
all 15179
imp 15180 89
+ 2593 15175
= 17 15182
imp 15183 89
all 15184
imp 15185 89
imp 15186 89
imp 15181 15187
imp 15188 89
imp 15189 89
imp 9684 15190
imp 15191 89
imp 15192 89
imp 322 15193
imp 15194 89
imp 15195 89
all 15196
imp 15197 89
imp 15198 89
all 15199
imp 15200 89
imp 1609 15201
spec 1245 5 2915
spec 15202 1 15203
mp 1205 15204 2915
mp 1243 15174 15205
intro 15206
mp 15173 2915 15207
intro 15208
gen 15209
mp 1248 2915 15210
intro 15211
dne 15212
intro 15213
gen 15214
mp 15162 15170 15215
mp 1250 15157 15216
intro 15217
* 274 127
s 15219
+ 15220 1
= 15221 2588
imp 15222 89
all 15223
imp 15224 89
+ 2593 15219
= 17 15226
imp 15227 89
all 15228
imp 15229 89
imp 15230 89
imp 15225 15231
imp 15232 89
imp 15233 89
imp 9684 15234
imp 15235 89
imp 15236 89
imp 322 15237
imp 15238 89
imp 15239 89
all 15240
imp 15241 89
imp 15242 89
all 15243
imp 15244 89
* 443 263
s 15246
+ 15247 1
= 15248 3291
imp 15249 89
all 15250
imp 15251 89
+ 3296 15246
= 17 15253
imp 15254 89
all 15255
imp 15256 89
imp 15257 89
imp 15252 15258
imp 15259 89
imp 15260 89
imp 14005 15261
imp 15262 89
imp 15263 89
imp 322 15264
imp 15265 89
imp 15266 89
all 15267
imp 15268 89
imp 15269 89
all 15270
imp 15271 89
imp 14002 4374
all 15273
all 15274
imp 15275 89
imp 15260 15276
imp 15277 89
imp 15278 89
all 15279
imp 15280 89
imp 15281 89
all 15282
imp 4360 4406
all 15284
all 15285
imp 15286 89
imp 14073 15287
imp 15288 89
imp 15289 89
all 15290
imp 15291 89
imp 15292 89
all 15293
imp 15294 89
* 256 17
spec 1147 256 4443
spec 15295 15296 15297
* 653 442
s 15299
+ 15300 1
= 15301 3788
imp 15302 89
all 15303
imp 15304 89
+ 3793 15299
= 17 15306
imp 15307 89
all 15308
imp 15309 89
imp 15310 89
imp 15305 15311
imp 15312 89
imp 15313 89
imp 14061 15314
imp 15315 89
imp 15316 89
imp 322 15317
imp 15318 89
imp 15319 89
all 15320
imp 15321 89
imp 15322 89
all 15323
imp 15324 89
* 617 652
s 15326
+ 15327 1
= 15328 4388
imp 15329 89
all 15330
imp 15331 89
+ 4393 15326
= 17 15333
imp 15334 89
all 15335
imp 15336 89
imp 15337 89
imp 15332 15338
imp 15339 89
imp 15340 89
imp 7182 15341
imp 15342 89
imp 15343 89
imp 322 15344
imp 15345 89
imp 15346 89
all 15347
imp 15348 89
imp 15349 89
all 15350
imp 15351 89
= 112 315
imp 15353 89
all 15354
imp 15355 89
imp 15356 89
imp 314 15357
imp 15358 89
= 263 354
imp 15360 89
all 15361
imp 15362 89
imp 15363 89
imp 352 15364
imp 15365 89
imp 14192 15366
imp 4360 15367
all 15368
all 15369
= 112 15306
imp 15371 89
all 15372
imp 15373 89
imp 15374 89
imp 15305 15375
imp 15376 89
imp 15377 89
imp 15370 15378
imp 15379 89
imp 15380 89
imp 15359 15381
imp 15382 89
imp 15383 89
all 15384
imp 15385 89
spec 15350 5 2915
spec 15384 1 2915
= 310 4584
imp 15389 89
all 15390
imp 15391 89
+ 4589 51
= 127 15393
imp 15394 89
all 15395
imp 15396 89
imp 15397 89
imp 15392 15398
imp 15399 89
= 231 443
imp 15401 89
all 15402
imp 15403 89
imp 4601 4636
spec 15274 0 2915
spec 15405 51 15406
spec 235 263 2915
mp 15404 15407 15408
mp 15400 15409 2915
mp 322 2915 15410
= 5 652
imp 15412 89
* 346 263
s 15414
= 345 15415
imp 15416 89
all 15417
imp 15418 89
* 1 15415
+ 15420 343
= 442 15421
imp 15422 89
all 15423
imp 15424 89
imp 15425 89
imp 15419 15426
imp 15427 89
= 7169 617
imp 15429 89
all 15430
imp 15431 89
= 5028 293
imp 15433 89
all 15434
imp 15435 89
= 7 4663
imp 15437 89
all 15438
imp 15439 89
+ 4668 5
= 652 15441
imp 15442 89
all 15443
imp 15444 89
imp 15445 89
imp 15440 15446
imp 15447 89
= 7 524
imp 15449 89
all 15450
imp 15451 89
+ 529 5
= 263 15453
imp 15454 89
all 15455
imp 15456 89
imp 15457 89
imp 15452 15458
imp 15459 89
imp 15448 15460
imp 15436 15461
imp 1133 4373
imp 4405 15463
all 15464
spec 15465 6 2915
spec 15462 58 15466
= 5028 6
imp 15468 89
all 15469
imp 15470 89
imp 14351 15471
spec 175 6 2915
spec 15472 652 15473
mp 437 15474 2915
mp 15432 15467 15475
= 441 292
imp 15477 89
all 15478
imp 15479 89
= 7 4648
imp 15481 89
all 15482
imp 15483 89
+ 4653 5
= 652 15485
imp 15486 89
all 15487
imp 15488 89
imp 15489 89
imp 15484 15490
imp 15491 89
= 14305 4663
imp 15493 89
all 15494
imp 15495 89
+ 4668 13788
= 652 15497
imp 15498 89
all 15499
imp 15500 89
imp 15501 89
imp 15496 15502
imp 15503 89
imp 15492 15504
imp 15480 15505
* 346 652
s 15507
= 345 15508
imp 15509 89
all 15510
imp 15511 89
* 1 15508
+ 15513 343
= 305 15514
imp 15515 89
all 15516
imp 15517 89
imp 15518 89
imp 15512 15519
imp 15520 89
imp 1133 15521
imp 613 15522
all 15523
spec 15524 5 2915
spec 15506 1 15525
mp 437 15526 2915
all 15465
imp 2109 1166
all 15529
all 15530
= 441 293
imp 15532 89
all 15533
imp 15534 89
imp 1060 15492
imp 15535 15536
imp 15531 15537
* 168 292
s 15539
= 7 15540
imp 15541 89
all 15542
imp 15543 89
* 1 15540
+ 15545 5
= 275 15546
imp 15547 89
all 15548
imp 15549 89
imp 15550 89
imp 15544 15551
imp 15552 89
imp 15553 1133
imp 1779 15554
all 15555
all 15556
imp 4373 1133
imp 4405 15558
imp 15557 15559
all 15560
* 168 275
s 15562
= 7 15563
imp 15564 89
all 15565
imp 15566 89
* 1 15563
+ 15568 5
= 282 15569
imp 15570 89
all 15571
imp 15572 89
imp 15573 89
imp 15567 15574
imp 15575 89
imp 15576 1165
imp 952 15577
all 15578
all 15579
imp 967 1165
imp 1173 15581
imp 15580 15582
all 15583
all 15584
* 168 282
s 15586
= 7 15587
imp 15588 89
all 15589
imp 15590 89
* 1 15587
+ 15592 5
= 307 15593
imp 15594 89
all 15595
imp 15596 89
imp 15597 89
imp 15591 15598
imp 15599 89
= 275 960
imp 15601 89
all 15602
imp 15603 89
imp 15604 89
imp 958 15605
imp 15606 89
imp 15600 15607
imp 952 15608
all 15609
all 15610
= 305 1079
imp 15612 89
all 15613
imp 15614 89
imp 15615 89
imp 1077 15616
imp 15617 89
imp 15618 15553
imp 1173 15619
imp 15611 15620
all 15621
all 15622
all 15623
* 168 307
s 15625
= 7 15626
imp 15627 89
all 15628
imp 15629 89
* 1 15626
+ 15631 5
= 396 15632
imp 15633 89
all 15634
imp 15635 89
imp 15636 89
imp 15630 15637
imp 15638 89
imp 15639 967
imp 952 15640
all 15641
all 15642
imp 1180 15576
imp 1173 15644
imp 15643 15645
all 15646
all 15647
all 15648
all 15649
= 1360 1158
imp 15651 89
all 15652
imp 15653 89
imp 15654 89
imp 1156 15655
imp 15656 89
imp 15657 967
imp 952 15658
all 15659
all 15660
= 307 960
imp 15662 89
all 15663
imp 15664 89
imp 15665 89
imp 958 15666
imp 15667 89
imp 1180 15668
imp 1173 15669
imp 15661 15670
all 15671
all 15672
all 15673
all 15674
all 15675
spec 1189 263 2915
spec 15676 127 15677
spec 15650 112 15678
spec 15624 17 15679
spec 15585 653 15680
spec 15561 5 15681
spec 15538 1 15682
mp 15528 15683 2915
mp 14002 15684 2915
mp 342 15685 2915
mp 4373 15527 15686
mp 15428 15476 15687
intro 15688
= 25 305
imp 15690 89
all 15691
imp 15692 89
imp 8022 89
imp 15694 14351
imp 121 15695
spec 210 5 2915
spec 15696 652 15697
= 441 6
imp 15699 89
all 15700
imp 15701 89
imp 15702 121
spec 763 5 2915
spec 15703 652 15704
mp 14002 15705 2915
mp 15693 15698 15706
mp 15413 15707 2915
mp 437 15689 15708
mp 361 2915 15709
intro 15710
* 6 17
s 15712
+ 15713 1
s 6
* 15715 127
s 15716
= 15714 15717
imp 15718 89
all 15719
imp 15720 89
* 1 15717
+ 15722 15712
= 263 15723
imp 15724 89
all 15725
imp 15726 89
imp 15727 89
imp 15721 15728
imp 15729 89
subst 7912 5 652 2915 8174
+ 1261 1
* 2113 127
s 15733
= 15732 15734
imp 15735 89
all 15736
imp 15737 89
* 1 15734
+ 15739 1260
= 263 15740
imp 15741 89
all 15742
imp 15743 89
imp 15744 89
imp 15738 15745
imp 15746 89
= 7 9857
imp 15748 89
all 15749
imp 15750 89
* 1 9857
+ 15752 5
= 127 15753
imp 15754 89
all 15755
imp 15756 89
imp 15757 89
imp 15751 15758
imp 15759 89
= 1311 9857
imp 15761 89
all 15762
imp 15763 89
+ 15752 652
= 127 15765
imp 15766 89
all 15767
imp 15768 89
imp 15769 89
imp 15764 15770
imp 15771 89
= 3078 9884
imp 15773 89
all 15774
imp 15775 89
* 1 9884
+ 15777 305
= 263 15778
imp 15779 89
all 15780
imp 15781 89
imp 15782 89
imp 15776 15783
imp 15784 89
= 7 9884
imp 15786 89
all 15787
imp 15788 89
+ 15777 5
= 263 15790
imp 15791 89
all 15792
imp 15793 89
imp 15794 89
imp 15789 15795
imp 15796 89
imp 15797 13597
imp 15785 15798
= 169 9911
imp 15800 89
all 15801
imp 15802 89
* 1 9911
+ 15804 17
= 442 15805
imp 15806 89
all 15807
imp 15808 89
imp 15809 89
imp 15803 15810
imp 15811 89
= 7 9911
imp 15813 89
all 15814
imp 15815 89
+ 15804 5
= 442 15817
imp 15818 89
all 15819
imp 15820 89
imp 15821 89
imp 15816 15822
imp 15823 89
imp 15824 104
imp 15812 15825
all 15826
imp 15492 104
imp 4661 15828
all 15829
all 15830
= 305 265
imp 15832 89
all 15833
imp 15834 89
imp 15835 89
imp 262 15836
imp 15837 89
= 305 1053
imp 15839 89
all 15840
imp 15841 89
imp 15842 89
imp 1052 15843
imp 15844 89
imp 15845 104
imp 15838 15846
all 15847
all 15848
all 15849
spec 1066 112 2915
spec 15850 17 15851
spec 15831 652 15852
spec 15827 442 15853
spec 15799 1 15854
* 617 263
s 15856
= 1311 15857
imp 15858 89
all 15859
imp 15860 89
* 1 15857
+ 15862 652
= 442 15863
imp 15864 89
all 15865
imp 15866 89
imp 15867 89
imp 15861 15868
imp 15869 89
* 293 442
s 15871
= 7 15872
imp 15873 89
all 15874
imp 15875 89
* 1 15872
+ 15877 5
= 652 15878
imp 15879 89
all 15880
imp 15881 89
imp 15882 89
imp 15876 15883
imp 15884 89
imp 15885 15797
imp 5622 15886
spec 15465 652 2915
spec 15887 442 15888
mp 5618 15889 5657
mp 15870 15890 2915
mp 15772 15855 15891
= 169 881
imp 15893 89
all 15894
imp 15895 89
* 1 881
+ 15897 17
= 263 15898
imp 15899 89
all 15900
imp 15901 89
imp 15902 89
imp 15896 15903
imp 15904 89
subst 15905 5 652 2915 2915
mp 15760 15892 15906
subst 15747 442 1 15907 2915
subst 15730 652 5 15731 15908
mp 361 2915 15909
intro 15910
mp 15413 15711 15911
intro 15912
dne 15913
intro 15914
intro 15915
gen 15916
gen 15917
mp 14005 2915 15918
mp 15260 15919 2915
intro 15920
mp 15263 15411 15921
intro 15922
mp 15266 15388 15923
intro 15924
mp 15386 15387 15925
intro 15926
intro 15927
mp 15275 2915 2915
intro 15929
intro 15930
mp 15277 2915 15931
intro 15932
dne 15933
mp 15275 15928 15934
intro 15935
mp 15260 2915 2915
intro 15937
intro 15938
mp 15277 2915 15939
intro 15940
dne 15941
mp 15260 15936 15942
intro 15943
mp 15278 15944 2915
mp 15352 2915 15945
intro 15946
gen 15947
mp 15280 2915 15948
intro 15949
dne 15950
mp 15325 2915 15951
intro 15952
gen 15953
mp 15283 15298 15954
intro 15955
dne 15956
intro 15957
mp 1114 2915 2915
intro 15959
intro 15960
mp 1195 2915 15961
intro 15962
dne 15963
mp 1114 15958 15964
intro 15965
mp 1193 2915 2915
intro 15967
intro 15968
mp 1195 2915 15969
intro 15970
dne 15971
mp 1193 15966 15972
intro 15973
mp 1196 2915 2915
intro 15975
intro 15976
mp 1198 2915 15977
intro 15978
dne 15979
mp 1196 15974 15980
intro 15981
mp 1198 2915 14577
intro 15983
dne 15984
mp 322 15982 15985
intro 15986
mp 1199 15987 2915
mp 15272 2915 15988
intro 15989
gen 15990
mp 1201 2915 15991
intro 15992
dne 15993
mp 15245 2915 15994
intro 15995
gen 15996
mp 1204 2915 15997
intro 15998
dne 15999
intro 16000
gen 16001
gen 16002
mp 1246 15218 16003
intro 16004
= 7 4693
imp 16006 89
all 16007
imp 16008 89
+ 4698 5
= 305 16010
imp 16011 89
all 16012
imp 16013 89
imp 16014 89
imp 16009 16015
imp 16016 89
imp 16017 89
all 16018
imp 1165 89
all 16020
imp 16021 89
= 275 335
imp 16023 89
all 16024
imp 16025 89
imp 16026 89
imp 333 16027
imp 16028 89
imp 16029 89
all 16030
imp 16031 89
all 16032
spec 604 442 2915
spec 16033 263 16034
spec 16022 5 16035
= 7 5840
imp 16037 89
all 16038
imp 16039 89
+ 5845 5
= 292 16041
imp 16042 89
all 16043
imp 16044 89
imp 16045 89
imp 16040 16046
imp 16047 89
= 7 2236
imp 16049 89
all 16050
imp 16051 89
+ 2241 5
= 652 16053
imp 16054 89
all 16055
imp 16056 89
imp 16057 89
imp 16052 16058
imp 16059 89
imp 16060 104
imp 2249 16061
= 7 5985
imp 16063 89
all 16064
imp 16065 89
+ 5990 5
= 305 16067
imp 16068 89
all 16069
imp 16070 89
imp 16071 89
imp 16066 16072
imp 16073 89
imp 16074 104
imp 5998 16075
all 16076
* 256 305
s 16078
= 169 16079
imp 16080 89
all 16081
imp 16082 89
* 1 16079
+ 16084 17
= 292 16085
imp 16086 89
all 16087
imp 16088 89
imp 16089 89
imp 16083 16090
imp 16091 89
= 7 16079
imp 16093 89
all 16094
imp 16095 89
+ 16084 5
= 292 16097
imp 16098 89
all 16099
imp 16100 89
imp 16101 89
imp 16096 16102
imp 16103 89
imp 16104 104
imp 16092 16105
all 16106
all 16107
= 275 265
imp 16109 89
all 16110
imp 16111 89
imp 16112 89
imp 262 16113
imp 16114 89
= 275 1053
imp 16116 89
all 16117
imp 16118 89
imp 16119 89
imp 1052 16120
imp 16121 89
imp 16122 104
imp 16115 16123
all 16124
all 16125
all 16126
spec 1066 263 2915
spec 16127 127 16128
spec 16108 17 16129
spec 16077 1 16130
spec 16062 5 16131
imp 16048 16060
imp 1773 16133
imp 1118 15554
all 16135
spec 16136 17 2915
spec 16134 1 16137
mp 2103 16138 2915
mp 16017 16139 2915
mp 14304 16132 16140
mp 5166 16141 2915
subst 16048 1 5 16142 2915
mp 4706 2915 16143
intro 16144
gen 16145
mp 16019 16036 16146
intro 16147
dne 16148
intro 16149
intro 16150
intro 16151
gen 16152
gen 16153
gen 16154
gen 16155
gen 16156
gen 16157
gen 16158
mp 1190 16005 16159
intro 16160
imp 820 779
imp 740 16162
all 16163
+ 263 17
+ 16165 1
= 16166 5
imp 16167 89
all 16168
imp 16169 89
imp 16170 89
imp 16164 16171
imp 16172 89
imp 16173 89
imp 740 16174
imp 16175 89
imp 16176 89
all 16177
+ 1963 1
= 16179 5
imp 16180 89
all 16181
imp 16182 89
imp 16183 89
imp 782 16184
imp 16185 89
imp 16186 89
imp 740 16187
imp 16188 89
imp 16189 89
all 16190
imp 16191 89
spec 792 113 2915
spec 16192 5 16193
imp 1165 342
imp 1579 16195
all 16196
all 16197
imp 16198 89
imp 1632 16199
imp 16200 89
imp 16201 89
all 16202
imp 16203 89
imp 16204 89
all 16205
imp 16206 89
imp 1133 1086
imp 1118 16208
all 16209
all 16210
imp 16211 89
all 16212
= 300 5
imp 16214 89
all 16215
imp 16216 89
imp 7292 779
imp 740 16218
all 16219
= 1318 5
imp 16221 89
all 16222
imp 16223 89
imp 1165 1086
imp 1579 16225
all 16226
all 16227
imp 16228 89
all 16229
imp 16230 89
imp 16224 16231
imp 16220 16232
imp 740 16233
imp 15553 1086
imp 952 16235
all 16236
all 16237
imp 16238 89
all 16239
imp 16240 89
imp 14984 16241
imp 782 16242
imp 740 16243
all 16244
= 282 960
imp 16246 89
all 16247
imp 16248 89
imp 16249 89
imp 958 16250
imp 16251 89
imp 16252 1086
imp 952 16253
all 16254
all 16255
imp 16256 89
all 16257
imp 16258 89
imp 14347 16259
imp 782 16260
imp 740 16261
all 16262
all 16263
spec 1099 127 2915
spec 16264 112 16265
spec 16245 17 16266
spec 16234 1 16267
mp 740 16268 2915
mp 16164 16269 2915
= 300 16165
imp 16271 89
all 16272
imp 16273 89
= 1318 1963
imp 16275 89
all 16276
imp 16277 89
imp 16183 16224
imp 16278 16279
= 3714 17
imp 16281 89
all 16282
imp 16283 89
imp 108 14984
imp 16284 16285
all 16286
spec 125 127 2915
spec 16287 11166 16288
spec 16280 1 16289
= 11166 11166
spec 16272 5 2915
refl 11166
law 16293
mp 16291 16292 16294
intro 16295
mp 16274 16290 16296
mp 16170 16297 2915
mp 16217 16270 16298
imp 15553 342
imp 437 16300
all 16301
all 16302
imp 16303 89
imp 3450 16304
imp 16305 89
imp 16306 89
all 16307
imp 16308 89
imp 16309 89
all 16310
imp 16311 89
= 405 15176
imp 16313 89
all 16314
imp 16315 89
* 1 15176
+ 16317 127
= 5 16318
imp 16319 89
all 16320
imp 16321 89
imp 16322 89
imp 16316 16323
imp 16324 89
= 127 4366
imp 16326 89
all 16327
imp 16328 89
imp 16329 89
imp 4364 16330
imp 16331 89
= 112 4366
imp 16333 89
all 16334
imp 16335 89
imp 16336 89
imp 4364 16337
imp 16338 89
imp 16332 16339
imp 1579 16340
all 16341
all 16342
imp 16343 89
imp 16325 16344
imp 16345 89
imp 16346 89
all 16347
imp 7292 872
imp 740 16349
all 16350
= 8 442
imp 16352 89
all 16353
imp 16354 89
imp 16355 938
imp 740 16356
all 16357
* 443 127
s 16359
= 169 16360
imp 16361 89
all 16362
imp 16363 89
* 1 16360
+ 16365 17
= 5 16366
imp 16367 89
all 16368
imp 16369 89
imp 16370 89
imp 16364 16371
imp 16372 89
= 263 960
imp 16374 89
all 16375
imp 16376 89
imp 16377 89
imp 958 16378
imp 16379 89
imp 16380 974
imp 437 16381
all 16382
all 16383
imp 16384 89
imp 16373 16385
imp 16386 89
imp 16387 89
all 16388
imp 16389 89
imp 775 16390
imp 16358 16391
imp 934 16392
imp 775 824
imp 740 16394
all 16395
= 5 5159
imp 16397 89
all 16398
imp 16399 89
imp 16400 89
imp 5157 16401
imp 16402 89
= 442 1126
imp 16404 89
all 16405
imp 16406 89
imp 16407 89
imp 1124 16408
imp 16409 89
= 112 1126
imp 16411 89
all 16412
imp 16413 89
imp 16414 89
imp 1124 16415
imp 16416 89
imp 16410 16417
imp 952 16418
all 16419
all 16420
imp 16421 89
imp 16403 16422
imp 16423 89
imp 16424 89
all 16425
imp 16426 89
imp 820 16427
imp 16396 16428
imp 816 16429
all 16430
spec 990 1 2915
spec 989 5 16432
spec 16431 112 16433
spec 16393 17 16434
mp 736 16435 2915
mp 16351 16436 2915
= 16179 17
imp 16438 89
all 16439
imp 16440 89
= 113 1963
imp 16442 89
all 16443
imp 16444 89
= 128 7453
imp 16446 89
all 16447
imp 16448 89
+ 7453 1
= 16450 5
imp 16451 89
all 16452
imp 16453 89
imp 16454 1071
imp 16449 16455
= 300 17
imp 16457 89
all 16458
imp 16459 89
imp 108 16217
imp 16460 16461
all 16462
spec 125 17 2915
spec 16463 16165 16464
spec 16456 5 16465
+ 17 263
= 16467 16165
spec 16443 263 2915
+ 1 112
= 113 16470
spec 15 17 2915
spec 16471 263 16472
mp 16468 16469 16473
intro 16474
mp 16445 16466 16475
mp 16441 16476 2915
mp 117 16437 16477
= 2309 655
imp 16479 89
all 16480
imp 16481 89
+ 660 442
= 17 16483
imp 16484 89
all 16485
imp 16486 89
imp 16487 89
imp 16482 16488
imp 16489 89
imp 15576 342
imp 648 16491
all 16492
all 16493
imp 16494 89
imp 16490 16495
imp 16496 89
imp 16497 89
all 16498
imp 16499 89
imp 16500 89
all 16501
imp 16502 89
spec 16501 1 2915
imp 1165 16339
imp 1579 16505
all 16506
all 16507
imp 16508 89
imp 16325 16509
imp 16510 89
spec 16307 17 2915
mp 16325 2915 2915
= 263 15485
imp 16514 89
all 16515
imp 16516 89
imp 16517 89
imp 15484 16518
imp 16519 89
= 127 15485
imp 16521 89
all 16522
imp 16523 89
imp 16524 89
imp 15484 16525
imp 16526 89
imp 16520 16527
imp 7046 16528
= 263 1126
imp 16530 89
all 16531
imp 16532 89
imp 16533 89
imp 1124 16534
imp 16535 89
imp 16410 16536
imp 648 16537
all 16538
spec 16539 5 2915
spec 16529 1 16540
mp 1579 16541 2915
* 256 292
s 16543
= 7 16544
imp 16545 89
all 16546
imp 16547 89
* 1 16544
+ 16549 5
= 275 16550
imp 16551 89
all 16552
imp 16553 89
imp 16554 89
imp 16548 16555
imp 16556 89
imp 16557 16520
imp 7046 16558
imp 15576 16410
imp 648 16560
all 16561
spec 16562 5 2915
spec 16559 1 16563
mp 1579 16564 2915
mp 1165 16565 2915
mp 16332 16542 16566
intro 16567
intro 16568
gen 16569
gen 16570
mp 16508 16513 16571
intro 16572
mp 16511 16512 16573
intro 16574
mp 16309 16504 16575
intro 16576
intro 16577
mp 16343 2915 2915
intro 16579
intro 16580
mp 16345 2915 16581
intro 16582
dne 16583
mp 16343 16578 16584
intro 16585
intro 16513
intro 16587
mp 16345 2915 16588
intro 16589
dne 16590
mp 16325 16586 16591
intro 16592
mp 16346 16593 2915
mp 16503 2915 16594
intro 16595
gen 16596
mp 16348 16478 16597
intro 16598
dne 16599
mp 16312 2915 16600
intro 16601
gen 16602
mp 16213 16299 16603
intro 16604
dne 16605
intro 16606
mp 16170 2915 2915
intro 16608
intro 16609
mp 16172 2915 16610
intro 16611
dne 16612
mp 16170 16607 16613
intro 16614
mp 16164 2915 2915
intro 16616
intro 16617
mp 16172 2915 16618
intro 16619
dne 16620
mp 16164 16615 16621
intro 16622
mp 16173 2915 2915
intro 16624
intro 16625
mp 16175 2915 16626
intro 16627
dne 16628
mp 16173 16623 16629
intro 16630
mp 740 2915 2915
intro 16632
intro 16633
mp 16175 2915 16634
intro 16635
dne 16636
mp 740 16631 16637
intro 16638
mp 16176 16639 2915
mp 16207 2915 16640
intro 16641
gen 16642
mp 16178 16194 16643
intro 16644
dne 16645
gen 16646
gen 16647
gen 16648
gen 16649
mp 1150 16161 16650
intro 16651
= 169 127
imp 16653 89
all 16654
imp 16655 89
imp 1133 16339
imp 16656 16657
all 16658
all 16659
imp 16660 89
all 16661
imp 16662 89
imp 775 16663
all 16664
spec 16664 5 2915
spec 92 5 2915
mp 8344 16666 16667
intro 16668
= 169 404
imp 16670 89
all 16671
imp 16672 89
imp 16673 16657
all 16674
all 16675
imp 16676 89
all 16677
imp 16678 89
imp 879 16679
imp 16664 16680
all 16681
imp 717 1087
all 16683
all 16684
imp 16685 89
all 16686
imp 16687 89
imp 14726 16688
ind 16664
= 0 335
imp 16691 89
all 16692
imp 16693 89
imp 16694 89
imp 333 16695
imp 16696 89
imp 4373 16697
imp 717 16698
all 16699
all 16700
spec 16686 0 2915
spec 181 5 2915
imp 97 14351
imp 14759 16704
spec 14356 0 14357
spec 16705 5 16706
mp 717 16707 2915
spec 97 5 2915
mp 14726 16708 16709
mp 8339 16703 16710
intro 16711
dne 16712
intro 16713
intro 16714
gen 16715
gen 16716
mp 16701 16702 16717
intro 16718
intro 16719
mp 16689 16690 16720
mp 775 2915 2915
= 169 274
imp 16723 89
all 16724
imp 16725 89
imp 1165 974
imp 16726 16727
all 16728
all 16729
imp 16730 89
all 16731
imp 16732 89
imp 15492 89
all 16734
imp 1133 89
all 16736
imp 16737 89
= 292 335
imp 16739 89
all 16740
imp 16741 89
imp 16742 89
imp 333 16743
imp 16744 89
imp 16745 89
all 16746
imp 16747 89
all 16748
spec 604 263 2915
spec 16749 127 16750
spec 16738 5 16751
imp 15553 16417
imp 1209 16753
all 16754
all 16755
imp 16756 89
all 16757
imp 16758 89
= 5 4744
imp 16760 89
all 16761
imp 16762 89
imp 16763 89
imp 4742 16764
imp 16765 89
imp 16536 16417
imp 1118 16767
all 16768
all 16769
imp 16770 89
imp 16766 16771
imp 16772 89
imp 16773 89
all 16774
= 231 263
imp 16776 89
all 16777
imp 16778 89
= 59 442
imp 16780 89
all 16781
imp 16782 89
imp 7292 16783
imp 740 16784
all 16785
= 5 4850
imp 16787 89
all 16788
imp 16789 89
imp 16790 89
imp 4848 16791
imp 16792 89
= 442 1158
imp 16794 89
all 16795
imp 16796 89
imp 16797 89
imp 1156 16798
imp 16799 89
= 112 1158
imp 16801 89
all 16802
imp 16803 89
imp 16804 89
imp 1156 16805
imp 16806 89
imp 16800 16807
imp 1579 16808
all 16809
all 16810
imp 16811 89
imp 16793 16812
imp 16813 89
imp 16814 89
all 16815
imp 16816 89
imp 7292 16817
imp 16786 16818
imp 16779 16819
= 231 442
imp 16821 89
all 16822
imp 16823 89
= 59 652
imp 16825 89
all 16826
imp 16827 89
imp 775 16828
imp 740 16829
all 16830
= 5 4699
imp 16832 89
all 16833
imp 16834 89
imp 16835 89
imp 4697 16836
imp 16837 89
= 652 15546
imp 16839 89
all 16840
imp 16841 89
imp 16842 89
imp 15544 16843
imp 16844 89
= 112 15546
imp 16846 89
all 16847
imp 16848 89
imp 16849 89
imp 15544 16850
imp 16851 89
imp 16845 16852
imp 952 16853
all 16854
all 16855
imp 16856 89
imp 16838 16857
imp 16858 89
imp 16859 89
all 16860
imp 16861 89
imp 16355 16862
imp 16831 16863
imp 16824 16864
all 16865
= 305 960
imp 16867 89
all 16868
imp 16869 89
imp 16870 89
imp 958 16871
imp 16872 89
imp 16873 974
imp 952 16874
all 16875
all 16876
imp 16877 89
imp 948 16878
imp 16879 89
imp 16880 89
all 16881
imp 16882 89
imp 775 16883
imp 941 16884
imp 934 16885
all 16886
all 16887
spec 990 5 2915
spec 16888 112 16889
spec 16866 17 16890
spec 16820 1 16891
mp 816 16892 2915
= 8 652
imp 16894 89
all 16895
imp 16896 89
imp 16897 16783
imp 740 16898
spec 16899 1 2915
mp 740 16900 2915
imp 16217 108
imp 6054 16902
spec 125 1 2915
spec 124 112 16904
spec 16903 263 16905
mp 820 16906 2915
mp 2318 16907 2915
mp 16355 16901 16908
intro 16909
intro 16910
gen 16911
mp 827 16893 16912
= 3714 127
imp 16914 89
all 16915
imp 16916 89
imp 14347 108
imp 15693 16918
spec 124 442 16904
spec 16919 112 16920
imp 5005 5143
= 8 292
imp 16923 89
all 16924
imp 16925 89
imp 1165 16926
all 16927
= 8 275
imp 16929 89
all 16930
imp 16931 89
imp 16029 16932
all 16933
all 16934
spec 995 442 2915
spec 16935 263 16936
spec 16928 17 16937
spec 16922 1 16938
mp 15492 16939 2915
mp 16897 16921 16940
mp 16917 16941 2915
mp 820 16913 16942
imp 15576 16807
imp 9681 16944
all 16945
all 16946
imp 16947 89
all 16948
imp 16949 89
spec 16948 1 2915
= 5 263
imp 16952 89
= 441 652
imp 16954 89
all 16955
imp 16956 89
= 442 16097
imp 16958 89
all 16959
imp 16960 89
imp 16961 89
imp 16096 16962
imp 16963 89
= 127 16097
imp 16965 89
all 16966
imp 16967 89
imp 16968 89
imp 16096 16969
imp 16970 89
imp 16964 16971
imp 16957 16972
= 263 15546
imp 16974 89
all 16975
imp 16976 89
imp 16977 89
imp 15544 16978
imp 16979 89
imp 16845 16980
imp 437 16981
all 16982
spec 16983 5 2915
spec 16973 1 16984
mp 1118 16985 2915
* 256 275
s 16987
= 7 16988
imp 16989 89
all 16990
imp 16991 89
* 1 16988
+ 16993 5
= 282 16994
imp 16995 89
all 16996
imp 16997 89
imp 16998 89
imp 16992 16999
imp 17000 89
imp 17001 16964
imp 16957 17002
imp 15600 16845
imp 437 17004
all 17005
spec 17006 5 2915
spec 17003 1 17007
mp 1118 17008 2915
mp 15553 17009 2915
mp 16536 16986 17010
intro 17011
spec 15696 263 15697
spec 15703 263 15704
mp 1209 17014 2915
mp 6554 17013 17015
mp 16953 17016 2915
mp 1118 17012 17017
mp 16417 2915 17018
intro 17019
* 6 305
s 17021
= 169 17022
imp 17023 89
all 17024
imp 17025 89
* 1 17022
+ 17027 17
= 127 17028
imp 17029 89
all 17030
imp 17031 89
imp 17032 89
imp 17026 17033
imp 17034 89
subst 7912 5 263 2915 8174
= 7 3471
imp 17037 89
all 17038
imp 17039 89
+ 3476 5
= 275 17041
imp 17042 89
all 17043
imp 17044 89
imp 17045 89
imp 17040 17046
imp 17047 89
* 653 305
s 17049
= 7 17050
imp 17051 89
all 17052
imp 17053 89
* 1 17050
+ 17055 5
= 127 17056
imp 17057 89
all 17058
imp 17059 89
imp 17060 89
imp 17054 17061
imp 17062 89
= 405 3471
imp 17064 89
all 17065
imp 17066 89
+ 3476 127
= 275 17068
imp 17069 89
all 17070
imp 17071 89
imp 17072 89
imp 17067 17073
imp 17074 89
= 366 3695
imp 17076 89
all 17077
imp 17078 89
+ 3700 263
= 282 17080
imp 17081 89
all 17082
imp 17083 89
imp 17084 89
imp 17079 17085
imp 17086 89
= 7 3695
imp 17088 89
all 17089
imp 17090 89
+ 3700 5
= 282 17092
imp 17093 89
all 17094
imp 17095 89
imp 17096 89
imp 17091 17097
imp 17098 89
imp 17099 8772
imp 17087 17100
* 617 282
s 17102
= 169 17103
imp 17104 89
all 17105
imp 17106 89
* 1 17103
+ 17108 17
= 307 17109
imp 17110 89
all 17111
imp 17112 89
imp 17113 89
imp 17107 17114
imp 17115 89
= 7 17103
imp 17117 89
all 17118
imp 17119 89
+ 17108 5
= 307 17121
imp 17122 89
all 17123
imp 17124 89
imp 17125 89
imp 17120 17126
imp 17127 89
imp 17128 104
imp 17116 17129
all 17130
* 256 307
s 17132
= 169 17133
imp 17134 89
all 17135
imp 17136 89
* 1 17133
+ 17138 17
= 396 17139
imp 17140 89
all 17141
imp 17142 89
imp 17143 89
imp 17137 17144
imp 17145 89
= 7 17133
imp 17147 89
all 17148
imp 17149 89
+ 17138 5
= 396 17151
imp 17152 89
all 17153
imp 17154 89
imp 17155 89
imp 17150 17156
imp 17157 89
imp 17158 104
imp 17146 17159
all 17160
all 17161
= 1360 265
imp 17163 89
all 17164
imp 17165 89
imp 17166 89
imp 262 17167
imp 17168 89
= 1360 1053
imp 17170 89
all 17171
imp 17172 89
imp 17173 89
imp 1052 17174
imp 17175 89
imp 17176 104
imp 17169 17177
all 17178
all 17179
all 17180
spec 1066 292 2915
spec 17181 305 17182
spec 17162 263 17183
spec 17131 112 17184
spec 17101 1 17185
mp 17075 17186 2915
mp 17048 17187 2915
subst 17063 112 1 17188 2915
intro 17189
* 6 275
s 17191
= 169 17192
imp 17193 89
all 17194
imp 17195 89
* 1 17192
+ 17197 17
= 282 17198
imp 17199 89
all 17200
imp 17201 89
imp 17202 89
imp 17196 17203
imp 17204 89
subst 13637 263 5 17036 13698
subst 17205 5 263 17206 2915
mp 17048 17190 17207
subst 17035 263 5 17036 17208
mp 16417 2915 17209
intro 17210
mp 16953 17020 17211
intro 17212
dne 17213
intro 17214
intro 17215
gen 17216
gen 17217
mp 16756 16951 17218
intro 17219
intro 17220
mp 16770 2915 2915
intro 17222
intro 17223
mp 16772 2915 17224
intro 17225
dne 17226
mp 16770 17221 17227
intro 17228
mp 16766 2915 2915
intro 17230
intro 17231
mp 16772 2915 17232
intro 17233
dne 17234
mp 16766 17229 17235
intro 17236
mp 16773 17237 2915
mp 16950 2915 17238
intro 17239
gen 17240
mp 16775 16943 17241
intro 17242
dne 17243
mp 16759 2915 17244
intro 17245
gen 17246
mp 16735 16752 17247
intro 17248
dne 17249
mp 16733 2915 17250
intro 17251
gen 17252
mp 16662 16722 17253
intro 17254
dne 17255
intro 17256
= 25 168
imp 17258 89
all 17259
imp 17260 89
imp 186 108
imp 17261 17262
spec 124 193 16904
spec 17263 17 17264
spec 102 1 2915
mp 102 17265 17266
mp 879 17267 2915
mp 775 17257 17268
intro 17269
intro 17270
gen 17271
mp 16682 16721 17272
mp 16665 16669 17273
intro 17274
intro 17275
intro 17276
gen 17277
gen 17278
gen 17279
gen 17280
mp 1100 16652 17281
intro 17282
+ 911 5
= 17284 263
imp 17285 89
all 17286
imp 17287 89
imp 17288 89
imp 1052 17289
imp 17290 89
+ 911 17
= 17292 263
imp 17293 89
all 17294
imp 17295 89
imp 17296 89
imp 262 17297
imp 17298 89
* 4738 1
+ 17300 112
= 17301 442
imp 17302 89
all 17303
imp 17304 89
imp 17305 89
imp 4952 17306
imp 17307 89
+ 17300 5
= 17309 442
imp 17310 89
all 17311
imp 17312 89
imp 17313 89
imp 5009 17314
imp 17315 89
imp 17316 8022
imp 17308 17317
* 4844 1
+ 17319 17
= 17320 652
imp 17321 89
all 17322
imp 17323 89
imp 17324 89
imp 4848 17325
imp 17326 89
= 7 4844
imp 17328 89
all 17329
imp 17330 89
+ 17319 5
= 17332 652
imp 17333 89
all 17334
imp 17335 89
imp 17336 89
imp 17331 17337
imp 17338 89
imp 17339 104
imp 17327 17340
all 17341
= 1023 305
imp 17343 89
all 17344
imp 17345 89
imp 17346 89
imp 1022 17347
imp 17348 89
= 573 305
imp 17350 89
all 17351
imp 17352 89
imp 17353 89
imp 571 17354
imp 17355 89
imp 17356 104
imp 17349 17357
all 17358
all 17359
spec 1042 127 2915
spec 17360 328 17361
spec 17342 5 17362
spec 17318 1 17363
imp 5017 17316
* 954 1
+ 17366 5
= 17367 652
imp 17368 89
all 17369
imp 17370 89
imp 17371 89
imp 958 17372
imp 17373 89
imp 967 17374
all 17375
= 305 335
imp 17377 89
all 17378
imp 17379 89
imp 17380 89
imp 333 17381
imp 17382 89
= 587 305
imp 17384 89
all 17385
imp 17386 89
imp 17387 89
imp 333 17388
imp 17389 89
imp 17383 17390
all 17391
all 17392
spec 1047 127 2915
spec 17393 112 17394
spec 17376 17 17395
spec 17365 5 17396
mp 272 17397 2915
mp 17299 17364 17398
spec 17365 1 17396
mp 1060 17400 2915
mp 17291 17399 17401
intro 17402
intro 17403
gen 17404
gen 17405
gen 17406
gen 17407
gen 17408
mp 1067 17283 17409
intro 17410
mp 333 2915 2915
intro 17412
intro 17413
mp 341 2915 17414
intro 17415
dne 17416
mp 333 2915 17417
mp 339 2915 2915
intro 17419
intro 17420
mp 341 2915 17421
intro 17422
dne 17423
spec 17294 1 2915
* 258 5
+ 17426 17
= 17427 1
subst 13702 127 335 2915 13841
= 17427 42
= 911 264
spec 66 329 2915
spec 17431 1 17432
refl 587
law 17434
subst 17430 586 334 17433 17435
subst 17428 335 127 17429 17436
mp 588 17425 17437
intro 17438
mp 17296 2915 17439
intro 17440
gen 17441
mp 338 17424 17442
intro 17443
dne 17444
mp 591 17418 17445
intro 17446
intro 17447
gen 17448
gen 17449
gen 17450
gen 17451
mp 1048 17411 17452
intro 17453
imp 1009 89
all 17455
+ 1004 17
= 1005 17457
= 13817 16470
imp 17459 8661
spec 13825 17 13826
spec 17460 1004 17461
+ 11008 127
= 17463 1
+ 9851 112
+ 11008 112
= 17465 17466
imp 775 8022
imp 121 17468
spec 214 5 2915
spec 17469 1 17470
= 441 274
imp 17472 89
all 17473
imp 17474 89
+ 1583 112
= 17476 442
+ 9851 127
= 17478 442
imp 17479 204
imp 17477 17480
imp 6815 17481
+ 444 127
= 17483 652
+ 11409 263
= 17485 652
imp 17486 204
imp 17484 17487
imp 6943 17488
all 17489
= 2309 617
imp 17491 89
all 17492
imp 17493 89
+ 654 263
= 17495 305
+ 11249 17
= 17497 305
imp 17498 204
imp 17496 17499
imp 17494 17500
all 17501
all 17502
+ 618 112
= 17504 292
* 617 1
+ 17506 17
= 17507 292
imp 17508 204
imp 17505 17509
imp 7808 17510
all 17511
all 17512
all 17513
= 1005 275
= 1008 275
imp 17516 204
imp 17515 17517
imp 1003 17518
all 17519
all 17520
all 17521
all 17522
spec 1017 263 2915
spec 17523 127 17524
spec 17514 17 17525
spec 17503 112 17526
spec 17490 1 17527
spec 17482 5 17528
mp 17475 17529 2915
mp 1009 17530 2915
mp 1006 17531 2915
mp 108 17471 17532
= 17463 442
= 17465 442
imp 17535 775
imp 17534 17536
imp 7451 17537
+ 444 263
= 17539 652
+ 11409 127
= 17541 652
imp 17542 204
imp 17540 17543
imp 7581 17544
all 17545
+ 654 442
= 17547 305
imp 17548 17499
imp 7714 17549
all 17550
all 17551
spec 17514 112 17525
spec 17552 17 17553
spec 17546 5 17554
spec 17538 1 17555
mp 1003 17556 2915
mp 1006 17557 2915
mp 1009 17558 2915
mp 204 17533 17559
subst 7912 5 1 17560 8174
subst 5194 1 5 17561 5196
refl 17457
law 17563
subst 17467 5 1 17562 17564
= 1 17476
refl 1008
law 17567
subst 17566 1008 263 2915 17568
subst 13686 1008 17457 17565 17569
subst 17464 263 17457 17570 2915
mp 17458 17462 17571
mp 7276 2915 17572
intro 17573
gen 17574
mp 17456 2915 17575
intro 17576
dne 17577
mp 37 2915 17578
intro 17579
gen 17580
mp 1026 2915 17581
intro 17582
dne 17583
intro 17584
mp 1034 2915 2915
intro 17586
intro 17587
mp 1036 2915 17588
intro 17589
dne 17590
mp 1034 17585 17591
intro 17592
mp 571 2915 2915
intro 17594
intro 17595
mp 1036 2915 17596
intro 17597
dne 17598
mp 571 17593 17599
intro 17600
mp 1037 17601 2915
intro 17602
mp 1027 2915 2915
intro 17604
intro 17605
mp 1029 2915 17606
intro 17607
dne 17608
mp 1027 17603 17609
intro 17610
mp 1022 2915 2915
intro 17612
intro 17613
mp 1029 2915 17614
intro 17615
dne 17616
mp 1022 17611 17617
intro 17618
mp 1030 17619 2915
intro 17620
intro 17621
gen 17622
gen 17623
gen 17624
gen 17625
mp 1043 17454 17626
intro 17627
s 17463
+ 17629 1
= 17630 17463
imp 17631 89
all 17632
imp 17633 89
spec 181 1005 2915
+ 17476 1
= 17636 17463
imp 17637 89
all 17638
imp 17639 89
= 17630 17476
imp 17641 89
all 17642
imp 17643 89
+ 11011 263
s 17645
+ 17646 1
+ 11007 127
= 17647 17648
imp 17649 89
all 17650
imp 17651 89
+ 17648 1
= 17653 5
imp 17654 89
all 17655
imp 17656 89
= 17647 5
imp 17658 89
all 17659
imp 17660 89
imp 17657 17661
imp 17652 17662
* 653 127
+ 17664 442
s 17665
+ 17666 1
= 17667 17
imp 17668 89
all 17669
imp 17670 89
= 17667 5
imp 17672 89
all 17673
imp 17674 89
imp 108 17675
imp 17671 17676
all 17677
s 1005
spec 125 17679 2915
spec 17678 1008 17680
spec 17663 1005 17681
+ 11008 274
+ 17683 1
= 17684 17476
imp 17685 89
all 17686
imp 17687 89
= 17630 17683
imp 17689 89
all 17690
imp 17691 89
+ 11011 443
= 17647 17693
imp 17694 89
all 17695
imp 17696 89
+ 17693 1
= 17698 5
imp 17699 89
all 17700
imp 17701 89
imp 17702 17661
imp 17697 17703
+ 1004 404
spec 17678 17705 17680
spec 17704 1008 17706
+ 11008 404
+ 17708 1
= 17709 17683
imp 17710 89
all 17711
imp 17712 89
= 17630 17708
imp 17714 89
all 17715
imp 17716 89
+ 11011 274
= 17647 17718
imp 17719 89
all 17720
imp 17721 89
+ 17718 1
= 17723 5
imp 17724 89
all 17725
imp 17726 89
imp 17727 17661
imp 17722 17728
+ 1004 256
spec 17678 17730 17680
spec 17729 17705 17731
= 17679 17730
= 17629 1
imp 17734 17661
spec 110 17679 2915
spec 17735 17730 17736
= 1 17708
addS 1004 112
law 17739
refl 17730
law 17741
subst 17738 17730 17679 17740 17742
mp 17733 17737 17743
mp 17717 17732 17744
+ 11008 1
= 17746 11008
imp 17747 89
all 17748
imp 17749 89
+ 11011 1
= 17751 11011
imp 17752 89
all 17753
imp 17754 89
+ 11011 5
= 17723 17756
imp 17757 89
all 17758
imp 17759 89
imp 7287 17760
imp 17755 17761
+ 17664 1
= 17763 17664
imp 17764 89
all 17765
imp 17766 89
+ 17664 17
+ 17768 1
+ 17664 5
= 17769 17770
imp 17771 89
all 17772
imp 17773 89
imp 108 17774
imp 17767 17775
all 17776
+ 15856 1
= 17778 112
imp 17779 89
all 17780
imp 17781 89
+ 15856 17
+ 17783 1
= 17784 135
imp 17785 89
all 17786
imp 17787 89
imp 108 17788
imp 17782 17789
all 17790
all 17791
spec 144 1004 2915
spec 17792 1004 17793
spec 17777 256 17794
spec 17762 404 17795
spec 92 1004 2915
mp 17750 17796 17797
mp 1003 17798 2915
mp 17713 17745 17799
mp 17692 17707 17800
+ 1583 1
= 17802 17476
imp 17803 89
all 17804
imp 17805 89
= 17684 1583
imp 17807 89
all 17808
imp 17809 89
= 17698 11007
imp 17811 89
all 17812
imp 17813 89
+ 11007 1
= 17815 5
imp 17816 89
all 17817
imp 17818 89
imp 17819 17702
imp 17814 17820
+ 17664 653
+ 17822 1
= 17823 17
imp 17824 89
all 17825
imp 17826 89
= 17823 5
imp 17828 89
all 17829
imp 17830 89
imp 108 17831
imp 17827 17832
all 17833
spec 125 17705 2915
spec 17834 1007 17835
spec 17821 1008 17836
* 274 168
+ 17838 1
= 17839 1583
imp 17840 89
all 17841
imp 17842 89
= 17684 17838
imp 17844 89
all 17845
imp 17846 89
* 443 256
= 17698 17848
imp 17849 89
all 17850
imp 17851 89
+ 17848 1
= 17853 5
imp 17854 89
all 17855
imp 17856 89
imp 17857 17702
imp 17852 17858
* 404 6
spec 17834 17860 17835
spec 17859 1007 17861
= 17705 17860
= 17683 1
imp 17864 17702
spec 110 17705 2915
spec 17865 17860 17866
= 1 17838
mulS 404 5
law 17869
refl 17860
law 17871
subst 17868 17860 17705 17870 17872
mp 17863 17867 17873
mp 17847 17862 17874
= 17853 444
imp 17876 89
all 17877
imp 17878 89
imp 14351 17879
imp 14502 17880
= 1311 653
imp 17882 89
all 17883
imp 17884 89
+ 9854 1
= 17886 654
imp 17887 89
all 17888
imp 17889 89
imp 108 17890
imp 17885 17891
all 17892
+ 5467 1
= 17894 148
imp 17895 89
all 17896
imp 17897 89
imp 108 17898
imp 7010 17899
all 17900
all 17901
spec 157 404 2915
spec 17902 404 17903
spec 17893 6 17904
spec 17881 1 17905
mp 14498 17906 14536
mp 186 17907 2915
mp 17843 17875 17908
mp 17810 17837 17909
= 1008 1008
spec 17804 17 2915
mp 17911 17912 17568
intro 17913
mp 17806 17910 17914
mp 17688 17801 17915
mp 17644 17682 17916
= 1008 1005
= 17476 1
imp 17919 17657
spec 110 1008 2915
spec 17920 1005 17921
= 1 17463
refl 1005
law 17924
subst 17923 1005 263 2915 17925
subst 17919 263 1005 17926 2915
mp 17918 17922 17927
mp 17640 17917 17928
mp 17634 17635 17929
intro 17930
mp 186 17931 14713
intro 17932
dne 17933
intro 17934
intro 17935
intro 17936
gen 17937
gen 17938
gen 17939
gen 17940
gen 17941
gen 17942
mp 1018 17628 17943
intro 17944
spec 209 5 5144
imp 783 775
spec 206 5 2915
spec 17947 1 17948
mp 200 17949 2915
mp 204 17946 17950
imp 8022 121
spec 110 5 2915
spec 17952 1 17953
subst 5194 1 5 2915 5196
mp 104 17954 17955
mp 108 2915 17956
intro 17957
mp 5772 17951 17958
intro 17959
gen 17960
gen 17961
mp 999 17945 17962
intro 17963
+ 5 334
= 17965 127
spec 6052 334 2915
* 5 258
+ 17 17968
= 17969 1
= 25 42
spec 15 5 2915
spec 17971 334 17972
subst 17970 335 127 17429 17973
mp 17966 17967 17974
intro 17975
mp 6054 2915 17976
intro 17977
gen 17978
mp 338 17424 17979
intro 17980
dne 17981
intro 17982
gen 17983
gen 17984
gen 17985
gen 17986
mp 996 17964 17987
intro 17988
* 6 263
s 17990
* 17991 1
* 4738 17
s 17993
= 17992 17994
imp 17995 89
all 17996
imp 17997 89
imp 8145 17998
all 17999
imp 18000 89
all 18001
imp 204 824
imp 740 18003
all 18004
* 6 442
s 18006
* 18007 1
* 4648 17
s 18009
= 18008 18010
imp 18011 89
all 18012
imp 18013 89
imp 879 18014
all 18015
imp 18016 89
all 18017
imp 18018 89
imp 18005 18019
imp 816 18020
spec 896 17 2915
spec 18021 5 18022
mp 934 18023 2915
mp 941 18024 2915
= 5 4953
imp 18026 89
all 18027
imp 18028 89
imp 18029 89
imp 4952 18030
imp 18031 89
imp 1133 16417
imp 1118 18033
all 18034
all 18035
imp 18036 89
imp 18032 18037
imp 18038 89
imp 18039 89
all 18040
imp 18041 89
s 17426
* 257 263
+ 18044 17
* 18043 18045
+ 263 18046
= 18047 265
imp 18048 89
all 18049
imp 18050 89
imp 18051 89
imp 262 18052
imp 18053 89
* 4844 112
s 18055
* 4843 652
+ 18057 127
* 18056 18058
+ 652 18059
= 18060 960
imp 18061 89
all 18062
imp 18063 89
imp 18064 89
imp 958 18065
imp 18066 89
imp 967 18067
imp 952 18068
all 18069
all 18070
imp 18071 89
imp 18054 18072
imp 18073 89
s 586
* 328 127
+ 18076 5
* 18075 18077
+ 127 18078
spec 18040 18079 2915
= 25 257
imp 18081 89
all 18082
imp 18083 89
imp 121 15702
spec 175 5 2915
spec 18085 328 18086
= 128 257
imp 18088 89
all 18089
imp 18090 89
imp 16217 121
imp 5781 18092
= 128 17
imp 18094 89
all 18095
imp 18096 89
imp 108 1071
imp 18097 18098
all 18099
spec 125 5 2915
spec 18100 112 18101
spec 18093 328 18102
mp 6453 18103 2915
+ 4606 1
= 18105 257
imp 18106 89
all 18107
imp 18108 89
= 128 4606
imp 18110 89
all 18111
imp 18112 89
* 51 263
= 300 18114
imp 18115 89
all 18116
imp 18117 89
+ 18114 1
= 18119 5
imp 18120 89
all 18121
imp 18122 89
imp 18123 16217
imp 18118 18124
= 1318 17
imp 18126 89
all 18127
imp 18128 89
imp 108 16224
imp 18129 18130
all 18131
spec 125 112 2915
spec 18132 4583 18133
spec 18125 328 18134
= 112 4583
imp 8772 16217
spec 110 112 2915
spec 18137 4583 18138
= 1 4606
spec 56 112 2915
refl 4583
law 18142
subst 18140 4583 112 18141 18143
mp 18136 18139 18144
mp 18113 18135 18145
= 18119 1004
imp 18147 89
all 18148
imp 18149 89
imp 16217 18150
imp 9716 18151
= 231 274
imp 18153 89
all 18154
imp 18155 89
+ 4621 1
= 18157 1583
imp 18158 89
all 18159
imp 18160 89
imp 108 18161
imp 18156 18162
all 18163
= 18157 148
imp 18165 89
all 18166
imp 18167 89
imp 108 18168
imp 934 18169
all 18170
all 18171
spec 157 51 2915
spec 18172 168 18173
spec 18164 112 18174
spec 18152 112 18175
mp 9712 18176 9725
spec 92 112 2915
mp 7977 18177 18178
mp 18109 18146 18179
mp 18091 18104 18180
mp 18084 18087 18181
mp 262 2915 18182
* 1 18077
+ 18184 127
* 18185 329
+ 18186 5
= 18079 18187
spec 18049 18185 2915
s 911
* 18190 18045
+ 263 18191
* 1 18045
+ 18193 263
* 18194 258
+ 18195 17
= 18192 18196
s 17300
* 4737 442
+ 18199 5
* 18198 18200
+ 442 18201
* 1 18200
+ 18203 442
* 18204 4738
+ 18205 5
= 18202 18206
all 18207
s 17319
* 4843 17
+ 18210 5
* 18209 18211
+ 17 18212
* 1 18211
+ 18214 17
* 18215 4844
+ 18216 5
= 18213 18217
all 18218
all 18219
spec 909 328 2915
spec 18220 127 18221
spec 18208 5 18222
spec 18197 1 18223
mp 18188 18189 18224
intro 18225
mp 18051 18183 18226
intro 18227
mp 18054 2915 18228
= 17366 18059
imp 18230 89
all 18231
imp 18232 89
* 4693 1
= 18234 5
imp 18235 89
all 18236
imp 18237 89
= 5306 4699
imp 18239 89
all 18240
imp 18241 89
imp 18242 89
imp 4697 18243
imp 18244 89
imp 18238 18245
imp 4706 18246
+ 18199 112
* 17994 18248
* 5840 1
= 18250 5
imp 18251 89
all 18252
imp 18253 89
+ 292 5
= 18255 5846
imp 18256 89
all 18257
imp 18258 89
imp 18259 89
imp 5844 18260
imp 18261 89
imp 18254 18262
imp 5853 18263
all 18264
= 169 16544
imp 18266 89
all 18267
imp 18268 89
+ 16549 17
= 275 18270
imp 18271 89
all 18272
imp 18273 89
imp 18274 89
imp 18269 18275
imp 18276 89
* 16544 1
= 18278 5
imp 18279 89
all 18280
imp 18281 89
+ 275 5
= 18283 18270
imp 18284 89
all 18285
imp 18286 89
imp 18287 89
imp 18269 18288
imp 18289 89
imp 18282 18290
imp 18277 18291
all 18292
all 18293
= 282 265
imp 18295 89
all 18296
imp 18297 89
imp 18298 89
imp 262 18299
imp 18300 89
+ 282 5
= 18302 265
imp 18303 89
all 18304
imp 18305 89
imp 18306 89
imp 262 18307
imp 18308 89
imp 915 18309
imp 18301 18310
all 18311
all 18312
all 18313
spec 929 442 2915
spec 18314 263 18315
spec 18294 5 18316
spec 18265 1 18317
spec 18247 18249 18318
mp 967 18319 2915
= 17366 18056
imp 18321 89
all 18322
imp 18323 89
* 443 652
s 18325
* 18326 127
s 18327
= 18234 18328
imp 18329 89
all 18330
imp 18331 89
* 18328 5
= 18234 18333
imp 18334 89
all 18335
imp 18336 89
imp 18332 18337
= 18250 17
imp 18339 89
all 18340
imp 18341 89
= 18250 69
imp 18343 89
all 18344
imp 18345 89
imp 18342 18346
all 18347
spec 760 17991 2915
spec 18348 17994 18349
spec 18338 18248 18350
* 6 652
s 18352
* 18353 1
= 18354 18328
imp 18355 89
all 18356
imp 18357 89
imp 2393 18358
spec 18359 5 2915
mp 952 18360 2915
mp 18324 18351 18361
mp 18233 18320 18362
intro 18363
intro 18364
gen 18365
gen 18366
mp 18071 18229 18367
intro 18368
mp 18074 18080 18369
intro 18370
mp 18042 2915 18371
intro 18372
gen 18373
mp 18002 18025 18374
intro 18375
dne 18376
intro 18377
intro 18378
intro 18379
gen 18380
gen 18381
gen 18382
gen 18383
mp 991 17989 18384
intro 18385
mp 262 2915 2915
intro 18387
intro 18388
mp 271 2915 18389
intro 18390
dne 18391
mp 262 2915 18392
mp 269 2915 2915
intro 18394
intro 18395
mp 271 2915 18396
intro 18397
dne 18398
+ 442 17
= 18400 4953
imp 18401 89
all 18402
imp 18403 89
= 17300 17
imp 18405 89
all 18406
+ 4849 127
= 1674 18408
imp 18409 89
all 18410
imp 18411 89
* 8 4738
+ 18413 112
= 18400 18414
spec 18410 8 2915
* 18 4844
+ 18417 127
= 16470 18418
* 5 4738
+ 18420 112
subst 4645 442 18421 2915 13633
* 17 4844
+ 18423 127
+ 18424 1
= 18425 18418
* 4844 5
= 1 18427
refl 17300
law 18429
subst 18428 17300 17 2915 18430
subst 7298 17 17300 18431 7300
+ 18424 18427
= 18433 1
* 1 11678
+ 8798 112
+ 11679 18436
+ 5 18437
+ 12207 18438
+ 18435 18439
+ 1 18440
= 1 18418
= 18418 1
+ 11679 8798
+ 5 18444
+ 12207 18445
+ 18435 18446
+ 1 18447
+ 18448 112
+ 11699 8800
+ 17 18450
+ 9556 18451
+ 12915 18452
+ 5 18453
+ 18454 127
= 18455 1
+ 18447 112
+ 1 18457
+ 18453 127
+ 5 18459
= 18460 8
= 18459 1
+ 18446 112
+ 18435 18463
+ 18452 127
+ 12915 18465
+ 12915 1
= 18466 18467
= 18465 1
+ 18445 112
+ 12207 18470
+ 18451 127
+ 9556 18472
+ 9556 1
= 18473 18474
= 18472 1
+ 18444 112
+ 5 18477
+ 18450 127
+ 17 18479
= 18480 25
+ 18450 1
+ 8800 1
+ 11699 18483
= 18482 18484
+ 11836 5
+ 18486 1
+ 11836 8
= 18487 18488
all 18489
spec 23 11679 2915
spec 18490 8798 18491
spec 18485 112 18492
refl 18478
law 18494
subst 18481 18477 18437 18493 18495
+ 18451 1
+ 17 18482
= 18497 18498
+ 112 8
= 159 18500
all 18501
spec 23 5 2915
spec 18502 18444 18503
spec 18499 112 18504
subst 18476 18478 18438 18496 18505
refl 18471
law 18507
subst 18475 18470 18438 18506 18508
+ 18452 1
+ 9556 18497
= 18510 18511
+ 9558 5
+ 18513 1
+ 9558 8
= 18514 18515
all 18516
spec 23 12207 2915
spec 18517 18445 18518
spec 18512 112 18519
subst 18469 18471 18439 18509 18520
refl 18464
law 18522
subst 18468 18463 18439 18521 18523
+ 18453 1
+ 12915 18510
= 18525 18526
+ 12922 5
+ 18528 1
+ 12922 8
= 18529 18530
all 18531
spec 23 18435 2915
spec 18532 18446 18533
spec 18527 112 18534
subst 18462 18464 18440 18524 18535
refl 18458
law 18537
subst 18461 18457 18440 18536 18538
+ 18454 1
+ 5 18525
= 18540 18541
spec 23 1 2915
spec 22 18447 18543
spec 18542 112 18544
subst 18456 18458 18441 18539 18545
= 18418 13817
= 18417 1
+ 11678 263
+ 51 18549
* 13 18550
+ 5 17
+ 11670 442
+ 51 18553
* 18552 18554
= 18555 1
+ 18435 12207
+ 1 18557
+ 18558 18445
+ 12915 9556
+ 5 18560
+ 18561 18451
= 18562 1
+ 18557 18445
+ 1 18564
+ 18560 18451
+ 5 18566
= 18567 8
+ 18560 1
+ 12915 18474
= 18569 18570
spec 18532 12207 18533
spec 18571 18445 18572
refl 18565
law 18574
subst 18568 18564 18447 18573 18575
+ 18561 1
+ 5 18569
= 18577 18578
spec 22 18557 18543
spec 18579 18445 18580
subst 18563 18565 18448 18576 18581
* 1 18550
* 5 18550
+ 18583 18584
* 5 18554
* 17 18554
+ 18586 18587
= 18588 1
+ 18558 18584
+ 18561 18587
= 18591 18577
= 18587 1
* 5 18549
+ 8615 18594
* 17 51
* 17 18553
+ 18596 18597
= 18598 1
+ 5 18594
+ 17 18597
= 18601 25
+ 11670 1
* 17 18603
+ 11699 70
= 18604 18605
spec 12863 11678 12864
spec 18606 263 18607
refl 18600
law 18609
subst 18602 18594 18444 18608 18610
+ 1 18597
= 18598 18612
spec 53 5 2915
refl 18595
law 18615
subst 18613 8615 5 18614 18616
subst 18599 18600 18445 18611 18617
* 17 231
+ 18596 70
= 18619 18620
spec 12863 51 12864
spec 18621 18549 18622
subst 18593 18595 18445 18618 18623
refl 18590
law 18625
subst 18592 18584 18445 18624 18626
+ 1 18587
= 18588 18628
= 18586 1
* 1 18549
+ 52 18631
* 5 18553
+ 8615 18633
= 18634 1
+ 1 18631
+ 5 18633
= 18637 8
* 5 18603
+ 12915 59
= 18639 18640
spec 74 1 2915
spec 73 11678 18642
spec 18641 263 18643
refl 18636
law 18645
subst 18638 18631 18557 18644 18646
+ 1 18633
= 18634 18648
refl 18632
law 18650
subst 18649 52 1 8618 18651
subst 18635 18636 18558 18647 18652
* 5 231
+ 8615 59
= 18654 18655
spec 73 51 18642
spec 18656 18549 18657
subst 18630 18632 18558 18653 18658
refl 18585
law 18660
subst 18629 18583 18558 18659 18661
subst 18589 18590 18559 18627 18662
* 18552 1
+ 59 70
= 18664 18665
spec 80 1 2915
spec 79 5 18667
spec 18666 18550 18668
subst 18556 18585 18559 18663 18669
subst 18556 18559 18448 18582 18670
* 13 4738
* 18552 4844
= 18673 18664
= 4844 1
+ 18549 51
+ 18553 51
= 18677 1
+ 11678 10808
+ 11670 231
+ 51 18603
= 18680 18681
+ 11701 8
+ 11701 1
+ 5 18684
= 18683 18685
all 18686
spec 34 11678 2915
spec 18687 51 18688
spec 18682 263 18689
+ 11678 10837
+ 11670 10703
= 18692 18603
refl 18691
law 18694
subst 18693 10837 10808 10840 18695
+ 18553 1
+ 11670 1318
= 18697 18698
+ 11701 5
+ 18700 1
= 18701 18683
all 18702
spec 23 11678 2915
spec 18703 263 18704
spec 18699 51 18705
subst 18678 18691 18679 18696 18706
subst 18678 18679 18550 18690 18707
s 18549
= 1 18677
+ 18549 0
s 18711
+ 18553 0
s 18713
= 18714 193
add0 18549
law 18716
refl 18712
law 18718
subst 18715 18711 18549 18717 18719
addS 18549 0
law 18721
subst 18678 18712 18709 18720 18722
refl 18676
law 18724
subst 18710 18676 18709 18723 18725
= 4844 193
= 4843 1
+ 51 127
* 18729 263
* 10808 442
= 18731 1
+ 263 11678
spec 10838 11678 10839
+ 18114 11678
* 51 442
+ 18736 11670
+ 1 11670
= 18737 18738
spec 56 263 2915
refl 18735
law 18741
subst 18739 18114 263 18740 18742
= 12870 12872
spec 11095 127 11096
spec 18744 263 18745
subst 18732 18735 18733 18743 18746
subst 18732 18733 18549 18734 18747
= 4843 8791
= 274 1
+ 127 51
spec 13324 51 13325
= 1 10837
= 10837 1
s 8451
= 10844 193
add0 127
law 18757
refl 18755
law 18759
subst 18756 8451 127 18758 18760
addS 127 0
law 18762
subst 18754 18755 404 18761 18763
refl 18751
law 18765
subst 18753 18751 404 18764 18766
subst 18750 18751 18729 18752 18767
refl 4737
law 18769
subst 18749 404 18729 18768 18770
subst 18728 18730 18549 18748 18771
refl 4738
law 18773
subst 18727 4737 18549 18772 18774
subst 18675 18709 18676 18726 18775
subst 18675 18676 18550 18708 18776
refl 18672
law 18778
subst 18674 4738 18550 18777 18779
= 18417 4849
spec 17971 1 17972
refl 18413
law 18783
subst 18781 8 13 18782 18784
subst 18548 18672 18551 18780 18785
subst 18548 18551 18448 18671 18786
refl 18414
law 18788
subst 18547 18413 18448 18787 18789
subst 18443 18449 18441 18546 18790
subst 18442 18414 18441 18791 18789
+ 18438 18558
+ 8800 127
+ 11699 18794
+ 17 18795
+ 18796 18561
= 18797 1
+ 12207 18437
+ 18435 18799
+ 1 18800
+ 5 18801
+ 9556 18795
+ 12915 18803
+ 5 18804
+ 17 18805
= 18806 1
+ 5 18800
+ 1 18808
+ 17 18804
+ 5 18810
= 18811 8
= 18810 1
+ 5 18799
+ 18435 18814
+ 17 18803
+ 12915 18816
= 18817 18467
+ 17 18474
+ 9556 25
= 18819 18820
+ 5 113
= 18500 18822
all 18823
spec 34 5 2915
spec 18824 12207 18825
spec 18821 18437 18826
refl 18815
law 18828
subst 18818 18814 18439 18827 18829
+ 17 18467
+ 12915 25
= 18831 18832
spec 18824 18435 18825
spec 18833 18799 18834
subst 18813 18815 18440 18830 18835
refl 18809
law 18837
subst 18812 18808 18440 18836 18838
spec 18824 1 18825
spec 32 18800 18840
subst 18807 18809 18441 18839 18841
+ 18437 18558
+ 5 18843
+ 18795 18561
+ 17 18845
= 18846 25
= 18845 1
+ 12207 18436
+ 18435 18849
+ 1 18850
+ 11679 18851
+ 9556 18794
+ 12915 18853
+ 5 18854
+ 11699 18855
= 18856 1
+ 11679 18850
+ 1 18858
+ 11699 18854
+ 5 18860
= 18861 8
= 18860 1
+ 11679 18849
+ 18435 18864
+ 11699 18853
+ 12915 18866
= 18867 18467
+ 11699 18474
+ 11699 1
+ 9556 18870
= 18869 18871
+ 11836 1
+ 5 18873
= 18488 18874
all 18875
spec 34 11679 2915
spec 18876 12207 18877
spec 18872 18436 18878
refl 18865
law 18880
subst 18868 18864 18799 18879 18881
+ 11699 18467
+ 12915 18870
= 18883 18884
spec 18876 18435 18877
spec 18885 18849 18886
subst 18863 18865 18800 18882 18887
refl 18859
law 18889
subst 18862 18858 18800 18888 18890
+ 11699 8
+ 5 18870
= 18892 18893
spec 18876 1 18877
spec 18894 18850 18895
subst 18857 18859 18801 18891 18896
+ 18436 18558
+ 11679 18898
+ 18794 18561
+ 11699 18900
= 18901 18870
= 18900 1
+ 12207 112
+ 18435 18904
+ 1 18905
+ 8798 18906
+ 9556 127
+ 12915 18908
+ 5 18909
+ 8800 18910
= 18911 1
+ 8798 18905
+ 1 18913
+ 8800 18909
+ 5 18915
= 18916 8
= 18915 1
+ 8798 18904
+ 18435 18919
+ 8800 18908
+ 12915 18921
= 18922 18467
+ 8800 18474
+ 9556 18483
= 18924 18925
+ 11124 8
+ 5 11140
= 18927 18928
all 18929
spec 34 8798 2915
spec 18930 12207 18931
spec 18926 112 18932
refl 18920
law 18934
subst 18923 18919 18849 18933 18935
+ 8800 18467
+ 12915 18483
= 18937 18938
spec 18930 18435 18931
spec 18939 18904 18940
subst 18918 18920 18850 18936 18941
refl 18914
law 18943
subst 18917 18913 18850 18942 18944
+ 8800 8
+ 5 18483
= 18946 18947
spec 18930 1 18931
spec 18948 18905 18949
subst 18912 18914 18851 18945 18950
+ 112 18558
+ 8798 18952
+ 127 18561
+ 8800 18954
= 18955 18483
= 18954 1
+ 112 18557
+ 1 18958
+ 127 18560
+ 5 18960
= 18961 8
= 18960 1
+ 112 12207
+ 18435 18964
+ 127 9556
+ 12915 18966
= 18967 18467
= 128 13817
spec 15 112 2915
spec 18969 12207 18970
refl 18965
law 18972
subst 18968 18964 18904 18971 18973
+ 127 18467
+ 12915 128
= 18975 18976
+ 263 8
+ 5 300
= 18978 18979
all 18980
spec 34 112 2915
spec 18981 18435 18982
spec 18977 12207 18983
subst 18963 18965 18905 18974 18984
refl 18959
law 18986
subst 18962 18958 18905 18985 18987
+ 5 128
= 11168 18989
spec 18981 1 18982
spec 18990 18557 18991
subst 18957 18959 18906 18988 18992
refl 18953
law 18994
subst 18956 18952 18906 18993 18995
+ 18794 1
+ 8800 128
= 18997 18998
+ 11124 5
+ 19000 1
= 19001 18927
all 19002
spec 23 8798 2915
spec 19003 112 19004
spec 18999 18558 19005
subst 18903 18953 18907 18996 19006
subst 18903 18907 18851 18951 19007
refl 18899
law 19009
subst 18902 18898 18851 19008 19010
+ 18795 1
+ 11699 18997
= 19012 19013
spec 18490 18436 18491
spec 19014 18558 19015
subst 18848 18899 18852 19011 19016
subst 18848 18852 18801 18897 19017
refl 18844
law 19019
subst 18847 18843 18801 19018 19020
+ 18796 1
+ 17 19012
= 19022 19023
spec 18502 18437 18503
spec 19024 18558 19025
subst 18798 18844 18802 19021 19026
subst 18798 18802 18441 18842 19027
+ 18438 17300
+ 18796 18427
= 19030 19022
= 18427 1
* 18550 1
* 18554 5
= 19034 1
* 18549 1
+ 55 19036
* 18553 5
+ 237 19038
= 19039 1
+ 1 19036
+ 5 19038
= 19042 8
= 19038 1
* 11678 1
+ 19045 12215
* 11670 5
+ 19047 9564
= 19048 1
+ 18435 12215
+ 12915 9564
= 19051 18467
refl 19050
law 19053
subst 19052 12215 12207 12220 19054
= 19048 12879
= 19047 1
* 127 12207
* 263 9556
= 19059 1
* 12256 263
* 8798 1
* 5 12215
= 19062 19063
spec 85 127 12212
spec 19064 263 19065
* 12178 263
* 8811 442
= 19068 8791
= 12215 12207
spec 66 127 2915
spec 19070 1 19071
refl 19067
law 19073
subst 19069 12178 12256 19072 19074
= 1 19068
spec 12594 1 12595
spec 12162 263 19077
subst 19076 19067 19058 19078 19074
subst 19060 19067 19061 19075 19079
subst 19060 19061 18435 19066 19080
* 127 12215
* 263 9564
= 19083 12215
refl 19082
law 19085
subst 19084 12215 12207 12220 19086
spec 13089 1 13090
subst 19057 19082 19058 19087 19088
subst 19057 19058 18435 19081 19089
refl 19046
law 19091
subst 19056 19045 18435 19090 19092
subst 19049 19050 18557 19055 19093
* 18553 1
+ 13087 8764
= 19095 19096
* 18700 1
+ 13113 59
= 19098 19099
all 19100
spec 80 11678 2915
spec 19101 263 19102
spec 19097 1 19103
subst 19044 19046 18557 19094 19104
refl 19041
law 19106
subst 19043 19036 18557 19105 19107
+ 1 19038
= 19039 19109
refl 19037
law 19111
subst 19110 55 1 12881 19112
subst 19040 19041 18558 19108 19113
* 18554 1
+ 55 19095
= 19115 19116
spec 11095 18549 11096
spec 19117 1 19118
subst 19035 19037 18558 19114 19119
= 18427 64
subst 19121 4738 18550 18777 18430
subst 19032 19033 18558 19120 19122
refl 19029
law 19124
subst 19031 17300 18558 19123 19125
+ 1 18427
= 18433 19127
= 18424 1
= 18424 13817
= 18423 1
= 18423 70
refl 18420
law 19133
subst 19132 4738 18550 18777 19134
subst 19131 18584 18445 18624 19135
refl 18421
law 19137
subst 19130 18420 18445 19136 19138
subst 19129 18470 18438 18506 19139
+ 18421 17300
refl 19141
law 19142
subst 19128 18421 18438 19140 19143
subst 18434 19029 18793 19126 19144
subst 18434 18793 18441 19028 19145
subst 18434 18441 18414 18792 19146
subst 18426 17300 17 18432 19147
subst 18419 18421 442 18422 19148
mp 18415 18416 19149
intro 19150
mp 18412 2915 19151
intro 19152
gen 19153
mp 18407 2915 19154
intro 19155
dne 19156
mp 18404 2915 19157
intro 19158
gen 19159
mp 268 18399 19160
intro 19161
dne 19162
mp 920 18393 19163
intro 19164
intro 19165
intro 19166
gen 19167
gen 19168
gen 19169
gen 19170
gen 19171
mp 930 18386 19172
intro 19173
+ 13518 17
* 1101 19175
+ 112 19176
= 19177 1
* 1 8783
* 112 112
* 17 19180
* 1 19181
+ 17 8783
+ 5 19183
+ 19182 19184
+ 19179 19185
+ 11666 19186
+ 64 19187
* 5 19175
+ 19189 112
* 19190 404
+ 19191 17
= 1 19192
= 19192 1
+ 19182 19183
+ 19179 19195
+ 11666 19196
+ 64 19197
+ 19198 5
* 112 127
* 5 19200
* 127 127
* 112 19202
* 5 19203
+ 112 19200
+ 19204 19205
+ 19201 19206
+ 11712 19207
+ 8781 19208
+ 19209 17
= 19210 1
+ 19197 5
+ 64 19212
+ 19208 17
+ 8781 19214
= 19215 12431
= 19214 1
+ 19196 5
+ 11666 19218
+ 19207 17
+ 11712 19220
= 19221 11741
= 19220 1
+ 19195 5
+ 19179 19224
+ 19206 17
+ 19201 19226
+ 19201 1
= 19227 19228
= 19226 1
+ 19183 5
+ 19182 19231
+ 19205 17
+ 19204 19233
+ 19204 1
= 19234 19235
= 19233 1
+ 5 8783
+ 17 19238
+ 112 25
+ 17 113
= 19240 19241
all 18990
spec 34 17 2915
spec 19243 5 19244
spec 19242 8783 19245
+ 17 12409
+ 19200 17
+ 112 19248
= 19249 113
+ 19200 1
+ 1 19200
= 19251 19252
spec 15 8783 2915
spec 19253 5 19254
refl 19247
law 19256
subst 19250 12409 19238 19255 19257
+ 19205 1
+ 112 19251
= 19259 19260
spec 11170 8783 11171
spec 19261 5 19262
subst 19237 19247 19239 19258 19263
subst 19237 19239 19184 19246 19264
refl 19232
law 19266
subst 19236 19231 19184 19265 19267
+ 19206 1
+ 19204 19259
= 19269 19270
* 263 263
* 127 19272
* 17 19273
+ 19274 5
+ 19275 1
+ 19274 8
= 19276 19277
all 19278
spec 23 19182 2915
spec 19279 19183 19280
spec 19271 5 19281
subst 19230 19232 19185 19268 19282
refl 19225
law 19284
subst 19229 19224 19185 19283 19285
+ 19207 1
+ 19201 19269
= 19287 19288
* 17 11678
+ 19290 5
+ 19291 1
+ 19290 8
= 19292 19293
all 19294
spec 23 19179 2915
spec 19295 19195 19296
spec 19289 5 19297
subst 19223 19225 19186 19286 19298
refl 19219
law 19300
subst 19222 19218 19186 19299 19301
+ 19208 1
+ 11712 19287
= 19303 19304
spec 12117 19196 12118
spec 19305 5 19306
subst 19217 19219 19187 19302 19307
refl 19213
law 19309
subst 19216 19212 19187 19308 19310
+ 19209 1
+ 8781 19303
= 19312 19313
spec 13344 19197 13345
spec 19314 5 19315
subst 19211 19213 19188 19311 19316
= 19192 42
= 19191 1
+ 19179 17
+ 64 19320
+ 51 112
* 19321 19322
+ 19201 112
+ 8781 19324
* 19325 18729
= 19326 1
+ 64 11666
+ 19328 19196
+ 8781 11712
+ 19330 1
+ 8781 11741
= 19331 19332
spec 13344 11666 13345
spec 19333 19196 19334
* 64 19322
* 19320 19322
+ 19336 19337
* 8781 18729
* 19324 18729
+ 19339 19340
= 19341 1
+ 19328 19337
+ 19330 19340
= 19344 19331
= 19340 1
+ 19179 19182
+ 19347 19183
+ 19201 19204
+ 19349 1
+ 19201 19235
= 19350 19351
spec 19295 19182 19296
spec 19352 19183 19353
* 19179 19322
* 17 19322
+ 19355 19356
* 19201 18729
* 112 18729
+ 19358 19359
= 19360 1
+ 19347 19356
+ 19349 19359
= 19363 19350
= 19359 1
+ 18596 8783
* 112 51
+ 19367 19200
= 19368 19252
spec 53 17 2915
refl 19366
law 19371
subst 19369 18596 17 19370 19372
* 112 231
+ 19367 749
= 19374 19375
* 127 8
* 127 5
+ 19378 12178
= 19377 19379
all 19380
spec 74 17 2915
spec 19381 51 19382
spec 19376 112 19383
subst 19365 19366 19183 19373 19384
refl 19362
law 19386
subst 19364 19356 19183 19385 19387
+ 1 19359
= 19360 19389
= 19358 1
* 19179 51
* 19179 112
+ 19392 19393
* 19201 51
* 19201 127
+ 19395 19396
= 19397 1
+ 19179 19393
+ 19201 19396
= 19400 19228
= 19396 1
* 8783 112
* 1 19403
* 19200 127
* 5 19405
= 19406 59
* 19200 1
* 112 12178
= 19408 19409
* 19378 1
* 127 59
= 19411 19412
all 19413
spec 86 17 2915
spec 19414 112 19415
spec 19410 112 19416
refl 19404
law 19418
subst 19407 19403 19181 19417 19419
* 19201 1
* 5 19408
= 19421 19422
spec 85 8783 12212
spec 19423 112 19424
subst 19402 19404 19182 19420 19425
refl 19399
law 19427
subst 19401 19393 19182 19426 19428
+ 1 19396
= 19397 19430
spec 53 19179 2915
refl 19394
law 19433
subst 19431 19392 19179 19432 19434
subst 19398 19399 19347 19429 19435
* 19201 231
+ 19395 19421
= 19437 19438
* 19290 8
* 19290 5
* 19290 1
+ 19441 19442
= 19440 19443
all 19444
spec 74 19179 2915
spec 19445 51 19446
spec 19439 112 19447
subst 19391 19394 19347 19436 19448
refl 19357
law 19450
subst 19390 19355 19347 19449 19451
subst 19361 19362 19348 19388 19452
* 19324 1
+ 19421 749
= 19454 19455
* 19291 1
+ 19442 59
= 19457 19458
all 19459
spec 80 19179 2915
spec 19460 17 19461
spec 19456 19322 19462
subst 19346 19357 19348 19453 19463
subst 19346 19348 19196 19354 19464
refl 19343
law 19466
subst 19345 19337 19196 19465 19467
+ 1 19340
= 19341 19469
= 19339 1
* 64 51
+ 19472 12356
* 8781 51
+ 19474 12359
= 19475 1
+ 64 12356
+ 8781 12359
= 19478 12431
refl 19477
law 19480
subst 19479 12356 11666 12401 19481
+ 1 12359
= 19475 19483
spec 53 64 2915
refl 19473
law 19486
subst 19484 19472 64 19485 19487
subst 19476 19477 19328 19482 19488
* 8781 231
+ 19474 12397
= 19490 19491
spec 13304 51 13305
spec 19492 112 19493
subst 19471 19473 19328 19489 19494
refl 19338
law 19496
subst 19470 19336 19328 19495 19497
subst 19342 19343 19329 19468 19498
* 19325 1
+ 12397 19454
= 19500 19501
spec 12413 19320 12414
spec 19502 19322 19503
subst 19327 19338 19329 19499 19504
subst 19327 19329 19198 19335 19505
* 19321 256
* 19325 404
= 19508 19500
= 404 1
+ 112 51
spec 18969 51 18970
= 1 18751
= 18751 1
s 8382
= 18755 193
add0 112
law 19517
refl 19515
law 19519
subst 19516 8382 112 19518 19520
addS 112 0
law 19522
subst 19514 19515 256 19521 19523
refl 19511
law 19525
subst 19513 19511 256 19524 19526
subst 19510 19511 19322 19512 19527
refl 19507
law 19529
subst 19509 256 19322 19528 19530
* 1 404
= 19191 19532
= 19190 1
+ 64 19179
+ 19535 17
+ 8781 19201
+ 19537 1
+ 8781 19228
= 19538 19539
spec 13344 19179 13345
spec 19540 17 19541
= 19190 16470
= 19189 1
* 1 19238
* 5 25
+ 8781 59
= 19546 19547
spec 73 5 18642
spec 19548 8783 19549
= 19189 59
= 19175 1
= 19175 42
= 12178 12256
spec 66 112 2915
spec 19554 17 19555
refl 899
law 19557
subst 19553 805 8783 19556 19558
subst 19552 12409 19238 19255 19559
refl 902
law 19561
subst 19551 899 19238 19560 19562
subst 19544 19545 19535 19550 19563
refl 903
law 19565
subst 19543 902 19535 19564 19566
subst 19534 19536 19321 19542 19567
refl 904
law 19569
subst 19533 903 19321 19568 19570
subst 19319 19507 19323 19531 19571
subst 19319 19323 19198 19506 19572
refl 905
law 19574
subst 19318 904 19198 19573 19575
subst 19194 19199 19188 19317 19576
subst 19193 905 19188 19577 19575
+ 19182 19238
+ 19179 19579
+ 11666 19580
+ 64 19581
+ 17 19582
+ 17 19200
+ 19204 19584
+ 19201 19585
+ 11712 19586
+ 8781 19587
+ 112 19588
= 19589 1
+ 17 19581
+ 64 19591
+ 112 19587
+ 8781 19593
= 19594 12431
= 19593 1
+ 17 19580
+ 11666 19597
+ 112 19586
+ 11712 19599
= 19600 11741
= 19599 1
+ 17 19579
+ 19179 19603
+ 112 19585
+ 19201 19605
= 19606 19228
= 19605 1
+ 19182 19239
+ 112 19584
+ 19204 19610
= 19611 19235
refl 19609
law 19613
subst 19612 19239 19184 19246 19614
+ 112 19235
+ 19204 113
= 19616 19617
spec 19243 19182 19244
spec 19618 19238 19619
subst 19608 19609 19185 19615 19620
refl 19604
law 19622
subst 19607 19603 19185 19621 19623
+ 112 19228
+ 19201 113
= 19625 19626
spec 19243 19179 19244
spec 19627 19579 19628
subst 19602 19604 19186 19624 19629
refl 19598
law 19631
subst 19601 19597 19186 19630 19632
+ 112 11741
+ 11712 113
= 19634 19635
spec 19243 11666 19244
spec 19636 19580 19637
subst 19596 19598 19187 19633 19638
refl 19592
law 19640
subst 19595 19591 19187 19639 19641
+ 112 12431
+ 8781 113
= 19643 19644
spec 19243 64 19244
spec 19645 19581 19646
subst 19590 19592 19188 19642 19647
= 19177 113
= 19176 1
+ 1 8815
+ 51 19651
* 19652 19238
+ 5 11676
+ 51 19654
* 19655 19584
= 19656 1
+ 11666 19347
+ 64 19658
+ 19238 19659
+ 11712 19349
+ 8781 19661
+ 19584 19662
= 19663 1
+ 19182 8783
+ 19179 19665
+ 11666 19666
+ 64 19667
+ 5 19668
+ 19204 19200
+ 19201 19670
+ 11712 19671
+ 8781 19672
+ 17 19673
= 19674 1
+ 5 19667
+ 64 19676
+ 17 19672
+ 8781 19678
= 19679 12431
= 19678 1
+ 5 19666
+ 11666 19682
+ 17 19671
+ 11712 19684
= 19685 11741
= 19684 1
+ 5 19665
+ 19179 19688
+ 17 19670
+ 19201 19690
= 19691 19228
+ 17 19235
+ 19204 25
= 19693 19694
spec 18824 19182 18825
spec 19695 8783 19696
refl 19689
law 19698
subst 19692 19688 19579 19697 19699
+ 17 19228
+ 19201 25
= 19701 19702
spec 18824 19179 18825
spec 19703 19665 19704
subst 19687 19689 19580 19700 19705
refl 19683
law 19707
subst 19686 19682 19580 19706 19708
+ 17 11741
+ 11712 25
= 19710 19711
spec 18824 11666 18825
spec 19712 19666 19713
subst 19681 19683 19581 19709 19714
refl 19677
law 19716
subst 19680 19676 19581 19715 19717
+ 17 12431
+ 8781 25
= 19719 19720
spec 18824 64 18825
spec 19721 19667 19722
subst 19675 19677 19582 19718 19723
+ 8783 19659
+ 5 19725
+ 19200 19662
+ 17 19727
= 19728 25
= 19727 1
+ 8783 19658
+ 64 19731
+ 19200 19661
+ 8781 19733
= 19734 12431
= 19733 1
+ 8783 19347
+ 11666 19737
+ 19200 19349
+ 11712 19739
= 19740 11741
= 19739 1
+ 8783 19182
+ 19179 19743
+ 19200 19204
+ 19201 19745
= 19746 19228
spec 19253 19182 19254
refl 19744
law 19749
subst 19747 19743 19665 19748 19750
+ 19200 19228
+ 19201 19251
= 19752 19753
+ 11678 8
+ 11678 1
+ 5 19756
= 19755 19757
all 19758
spec 34 8783 2915
spec 19759 19179 19760
spec 19754 19182 19761
subst 19742 19744 19666 19751 19762
refl 19738
law 19764
subst 19741 19737 19666 19763 19765
+ 19200 11741
+ 11712 19251
= 19767 19768
spec 19759 11666 19760
spec 19769 19347 19770
subst 19736 19738 19667 19766 19771
refl 19732
law 19773
subst 19735 19731 19667 19772 19774
+ 19200 12431
+ 8781 19251
= 19776 19777
spec 19759 64 19760
spec 19778 19658 19779
subst 19730 19732 19668 19775 19780
refl 19726
law 19782
subst 19729 19725 19668 19781 19783
+ 19584 1
+ 17 19251
= 19785 19786
spec 18502 8783 18503
spec 19787 19659 19788
subst 19664 19726 19669 19784 19789
subst 19664 19669 19582 19724 19790
* 51 19238
* 19651 19238
+ 19792 19793
* 51 19584
* 19654 19584
+ 19795 19796
= 19797 1
+ 19238 19793
+ 19584 19796
= 19800 19785
= 19796 1
+ 11666 19182
+ 19535 19803
+ 11712 19204
+ 19537 19805
= 19806 1
+ 19179 19803
+ 64 19808
+ 19201 19805
+ 8781 19810
= 19811 12431
+ 19201 11741
+ 11712 19228
= 19813 19814
+ 19290 1
+ 5 19816
= 19293 19817
all 19818
spec 34 19179 2915
spec 19819 11666 19820
spec 19815 19182 19821
refl 19809
law 19823
subst 19812 19808 19658 19822 19824
spec 19540 19803 19541
subst 19807 19809 19659 19825 19826
* 8815 19238
+ 19545 19828
* 5 19584
* 11676 19584
+ 19830 19831
= 19832 1
+ 19535 19828
+ 19537 19831
= 19835 19538
= 19831 1
* 8815 5
* 8815 8783
+ 19838 19839
* 11676 17
* 11676 19200
+ 19841 19842
= 19843 1
+ 11666 19839
+ 11712 19842
= 19846 11741
= 19842 1
* 112 8783
* 1 19849
* 127 19200
* 5 19851
= 19852 59
= 19851 1
* 805 112
* 13518 127
= 19856 12256
refl 19855
law 19858
subst 19857 805 8783 19556 19859
= 1 19856
* 13518 1
* 127 749
= 19862 19863
spec 12163 17 12164
spec 19864 112 19865
subst 19861 19855 19849 19866 19859
subst 19854 19855 19403 19860 19867
subst 19854 19403 19181 19417 19868
refl 19850
law 19870
subst 19853 19849 19181 19869 19871
* 11676 1
* 5 12178
= 19873 19874
spec 85 112 12212
spec 19875 8783 19876
subst 19848 19850 19182 19872 19877
refl 19845
law 19879
subst 19847 19839 19182 19878 19880
+ 1 19842
= 19843 19882
= 19841 1
* 1 148
* 5 146
= 19886 59
spec 19554 5 19555
refl 19885
law 19889
subst 19887 148 11665 19888 19890
spec 19875 5 19876
subst 19884 19885 11666 19891 19892
refl 19840
law 19894
subst 19883 19838 11666 19893 19895
subst 19844 19845 19803 19881 19896
* 11676 25
+ 19841 19873
= 19898 19899
* 8776 8
* 8776 5
* 8776 1
+ 19902 19903
= 19901 19904
all 19905
spec 74 8815 2915
spec 19906 5 19907
spec 19900 8783 19908
subst 19837 19840 19803 19897 19909
refl 19834
law 19911
subst 19836 19828 19803 19910 19912
+ 1 19831
= 19832 19914
refl 19829
law 19916
subst 19915 19545 19535 19550 19917
subst 19833 19834 19804 19913 19918
* 19654 1
+ 59 19873
= 19920 19921
spec 79 8815 18667
spec 19922 19238 19923
subst 19802 19829 19804 19919 19924
subst 19802 19804 19659 19827 19925
refl 19799
law 19927
subst 19801 19793 19659 19926 19928
+ 1 19796
= 19797 19930
= 19795 1
* 51 8783
+ 237 19933
* 51 19200
+ 4621 19935
= 19936 1
+ 5 19933
+ 17 19935
= 19939 25
spec 56 8783 2915
refl 19938
law 19942
subst 19940 19933 8783 19941 19943
+ 1 19935
= 19936 19945
refl 19934
law 19947
subst 19946 237 5 12500 19948
subst 19937 19938 19238 19944 19949
* 51 25
+ 4621 55
= 19951 19952
spec 12333 5 12334
spec 19953 8783 19954
subst 19932 19934 19238 19950 19955
refl 19794
law 19957
subst 19931 19792 19238 19956 19958
subst 19798 19799 19660 19929 19959
* 19655 1
+ 55 19920
= 19961 19962
spec 11095 19651 11096
spec 19963 19238 19964
subst 19657 19794 19660 19960 19965
subst 19657 19660 19582 19791 19966
* 19652 899
* 19655 19175
= 19969 19961
refl 19968
law 19971
subst 19970 899 19238 19560 19972
* 1 19175
= 19176 19974
= 1101 1
+ 19651 51
+ 19654 51
= 19978 1
+ 51 8815
+ 1 19980
+ 5 231
= 19982 10735
spec 34 1 2915
spec 33 51 19984
spec 19983 8815 19985
+ 8815 51
+ 1 19987
+ 11676 51
+ 5 19989
= 19990 8
+ 11676 1
+ 1 11676
= 19992 19993
spec 15 8815 2915
spec 19994 51 19995
refl 19988
law 19997
subst 19991 19987 19980 19996 19998
+ 19654 1
+ 5 19992
= 20000 20001
spec 22 8815 18543
spec 20002 51 20003
subst 19979 19988 19981 19999 20004
subst 19979 19981 19652 19986 20005
s 19651
= 1 19978
+ 19651 0
s 20009
+ 19654 0
s 20011
= 20012 193
add0 19651
law 20014
refl 20010
law 20016
subst 20013 20009 19651 20015 20017
addS 19651 0
law 20019
subst 19979 20010 20007 20018 20020
refl 19977
law 20022
subst 20008 19977 20007 20021 20023
= 1101 193
= 1004 1
* 19322 1
* 18729 5
= 20028 1
+ 55 749
+ 237 19378
= 20031 1
+ 1 749
+ 5 19378
= 20034 8
spec 19554 1 19555
refl 20033
law 20037
subst 20035 749 8815 20036 20038
+ 1 19378
= 20031 20040
refl 20030
law 20042
subst 20041 55 1 12881 20043
subst 20032 20033 19651 20039 20044
* 18729 1
+ 55 12178
= 20046 20047
spec 11095 112 11096
spec 20048 1 20049
subst 20029 20030 19651 20045 20050
= 1004 64
refl 572
law 20053
subst 20052 256 19322 19528 20054
subst 20026 20027 19651 20051 20055
refl 898
law 20057
subst 20025 572 19651 20056 20058
subst 19976 20007 19977 20024 20059
subst 19976 19977 19652 20006 20060
refl 900
law 20062
subst 19975 898 19652 20061 20063
subst 19650 19968 19653 19973 20064
subst 19650 19653 19582 19967 20065
refl 901
law 20067
subst 19649 900 19582 20066 20068
subst 19178 19583 19188 19648 20069
subst 19178 19188 905 19578 20070
gen 20071
gen 20072
gen 20073
gen 20074
mp 910 19174 20075
intro 20076
imp 879 17998
all 20078
imp 20079 89
all 20080
imp 20081 89
imp 204 20082
all 20083
spec 20083 1 2915
spec 92 1 2915
mp 92 20085 20086
intro 20087
imp 571 17998
all 20089
imp 20090 89
all 20091
imp 20092 89
imp 835 20093
imp 20083 20094
all 20095
imp 255 888
all 20097
imp 20098 89
all 20099
imp 20100 89
imp 97 20101
ind 20083
* 6 112
s 20104
* 20105 1
* 329 0
s 20107
= 20106 20108
imp 20109 89
all 20110
imp 20111 89
imp 255 20112
all 20113
spec 20099 0 2915
spec 181 1 2915
imp 97 186
imp 717 20117
imp 108 14351
imp 1923 20119
all 20120
spec 125 193 2915
spec 20121 0 20122
spec 20118 1 20123
mp 255 20124 2915
mp 97 20125 6363
mp 180 20116 20126
intro 20127
dne 20128
intro 20129
gen 20130
mp 20114 20115 20131
intro 20132
intro 20133
mp 20102 20103 20134
spec 17263 5 17264
mp 102 20136 17266
mp 835 20137 2915
mp 204 2915 20138
* 4844 17
s 20140
= 18008 20141
imp 20142 89
all 20143
imp 20144 89
imp 8188 20145
all 20146
imp 20147 89
all 20148
imp 20149 89
* 840 5
= 20151 18198
imp 20152 89
all 20153
imp 20154 89
imp 20155 89
all 20156
* 954 5
= 20158 18209
imp 20159 89
all 20160
imp 20161 89
imp 20162 89
all 20163
imp 20164 89
imp 8145 20165
imp 7977 20166
imp 16786 20167
imp 16779 20168
imp 16355 16828
imp 740 20170
all 20171
* 1120 5
s 18234
= 20173 20174
imp 20175 89
all 20176
imp 20177 89
imp 20178 89
all 20179
imp 20180 89
imp 835 20181
imp 6054 20182
imp 20172 20183
imp 16824 20184
all 20185
= 231 652
imp 20187 89
all 20188
imp 20189 89
= 59 305
imp 20191 89
all 20192
imp 20193 89
imp 820 20194
imp 740 20195
all 20196
* 1152 5
* 16079 1
s 20199
= 20198 20200
imp 20201 89
all 20202
imp 20203 89
imp 20204 89
all 20205
imp 20206 89
imp 835 20207
imp 831 20208
imp 20197 20209
imp 20190 20210
all 20211
all 20212
spec 856 112 2915
spec 20213 17 20214
spec 20186 17 20215
spec 20169 5 20216
mp 816 20217 2915
mp 827 20218 2915
spec 92 17 2915
mp 7921 20219 20220
mp 1173 20221 2915
* 18326 17
s 20223
= 18354 20224
imp 20225 89
all 20226
imp 20227 89
imp 2765 20228
all 20229
imp 20230 89
all 20231
imp 20232 89
* 17022 1
* 17050 17
s 20235
= 20234 20236
imp 20237 89
all 20238
imp 20239 89
imp 2605 20240
all 20241
imp 20242 89
all 20243
imp 20244 89
* 127 20224
+ 20246 17
* 18326 20247
s 20248
= 18354 20249
imp 20250 89
all 20251
imp 20252 89
imp 2765 20253
all 20254
* 17 18198
+ 20256 1
spec 20243 20257 2915
* 1152 1
= 20259 5
imp 20260 89
all 20261
imp 20262 89
s 18427
* 18056 20264
* 112 20264
+ 20266 5
* 4844 20267
s 20268
= 1 20249
* 18326 1
s 20271
* 127 20272
+ 20273 1
* 18326 20274
s 20275
* 18328 20272
= 20276 20277
* 17050 1
s 20279
* 5 20280
+ 20281 1
* 17050 20282
s 20283
* 17050 5
s 20285
* 20286 20280
= 20284 20287
all 20288
spec 867 4844 2915
spec 20289 112 20290
spec 20278 5 20291
refl 20269
law 20293
subst 20270 20269 20265 20292 20294
imp 6718 89
* 18328 20224
= 18354 20297
imp 20298 89
all 20299
imp 20300 89
* 17050 263
s 20302
= 20259 20303
imp 20304 89
all 20305
imp 20306 89
* 20303 5
= 20259 20308
imp 20309 89
all 20310
imp 20311 89
imp 20307 20312
= 18278 17
imp 20314 89
all 20315
imp 20316 89
= 18278 69
imp 20318 89
all 20319
imp 20320 89
imp 20317 20321
all 20322
* 193 442
s 20324
spec 760 20325 2915
spec 20323 18056 20326
spec 20313 20264 20327
= 20234 20303
imp 20329 89
all 20330
imp 20331 89
imp 2393 20332
spec 20333 1 2915
spec 209 127 5144
spec 762 127 5146
mp 2765 20336 2915
mp 7292 20335 20337
mp 20296 20338 2915
mp 2632 20334 20339
mp 18358 20328 20340
mp 20301 2915 20341
intro 20342
* 17050 112
s 20344
* 20303 20345
= 20234 20346
imp 20347 89
all 20348
imp 20349 89
subst 5194 1 127 2915 5196
* 6083 1
= 20352 5
imp 20353 89
all 20354
imp 20355 89
* 20264 18056
= 1 20297
* 18328 1
* 1 18328
= 20359 20360
spec 66 18056 2915
spec 20361 20264 20362
refl 20265
law 20364
subst 20358 20265 20357 20363 20365
* 5985 1
= 20367 20224
imp 20368 89
all 20369
imp 20370 89
= 20352 20345
imp 20372 89
all 20373
imp 20374 89
* 20345 5
= 20352 20376
imp 20377 89
all 20378
imp 20379 89
imp 20375 20380
* 653 292
s 20382
* 20383 1
= 20384 17
imp 20385 89
all 20386
imp 20387 89
= 20384 69
imp 20389 89
all 20390
imp 20391 89
imp 20388 20392
all 20393
spec 760 2236 2915
spec 20394 20264 20395
spec 20381 18056 20396
* 2236 17
= 20398 20264
spec 20369 17 2915
mp 20399 20400 2915
intro 20401
mp 20371 20397 20402
subst 20356 20357 20265 20366 20403
subst 20350 127 1 20351 20404
mp 20301 2915 20405
intro 20406
mp 20296 20343 20407
intro 20408
dne 20409
subst 20263 20265 20269 20295 20410
intro 20411
gen 20412
mp 20255 20258 20413
intro 20414
mp 20245 2915 20415
intro 20416
gen 20417
mp 20154 2915 20418
intro 20419
dne 20420
mp 20233 2915 20421
intro 20422
gen 20423
mp 20157 20222 20424
intro 20425
dne 20426
mp 20150 2915 20427
intro 20428
gen 20429
mp 20081 20139 20430
intro 20431
dne 20432
intro 20433
intro 20434
gen 20435
mp 20096 20135 20436
mp 20084 20088 20437
intro 20438
intro 20439
gen 20440
gen 20441
mp 897 20077 20442
intro 20443
s 148
* 17 20445
+ 20446 5
* 112 20447
s 20448
= 20449 1
* 17 17
* 5 20451
* 1 20452
+ 12442 8781
+ 20453 20454
+ 51 20455
s 805
* 20457 20445
= 1 20458
= 20458 1
+ 51 8781
+ 51 12442
* 20461 20462
+ 51 8783
+ 51 11665
* 20464 20465
= 20466 1
+ 20453 8781
+ 20462 20468
* 5 19181
+ 20470 8783
+ 20465 20471
= 20472 1
+ 12442 20468
+ 51 20474
+ 11665 20471
+ 51 20476
= 20477 231
+ 20470 1
+ 11665 20479
+ 11665 1
+ 20470 20481
= 20480 20482
+ 11711 8
+ 11711 1
+ 5 20485
= 20484 20486
all 20487
spec 34 12442 2915
spec 20488 20453 20489
spec 20483 8781 20490
refl 20475
law 20492
subst 20478 20474 20455 20491 20493
+ 20465 1
+ 51 20481
= 20495 20496
spec 10737 12442 10738
spec 20497 20468 20498
subst 20473 20475 20456 20494 20499
* 51 20462
* 8781 20462
+ 20501 20502
* 51 20465
* 8783 20465
+ 20504 20505
= 20506 1
+ 20462 20502
+ 20465 20505
= 20509 20495
= 20505 1
+ 8781 20453
+ 8783 1
+ 1 8783
= 20513 20514
spec 15 8781 2915
spec 20515 20453 20516
* 8781 12442
+ 19474 20518
* 8783 51
* 8783 11665
+ 20520 20521
= 20522 1
+ 8781 20518
+ 8783 20521
= 20525 20513
= 20521 1
* 1 20451
* 5 20528
* 5 19180
* 17 20530
= 20531 1
* 64 20451
spec 12399 20451 12400
* 59 20451
* 69 19180
* 1 19180
= 20536 20537
refl 20535
law 20539
subst 20538 59 64 12445 20540
= 1 20536
spec 84 20451 12450
subst 20542 20535 20529 20543 20540
subst 20532 20535 20533 20541 20544
subst 20532 20533 20453 20534 20545
* 17 12442
* 5 20547
* 112 11665
* 17 20549
= 20550 70
= 20549 1
* 12442 17
* 11665 1
* 5 749
= 20554 20555
spec 85 17 12212
spec 20556 17 20557
* 70 17
* 148 112
= 20560 8815
spec 8838 1 8839
refl 20559
law 20563
subst 20561 70 12442 20562 20564
= 1 20560
spec 19414 1 19415
spec 8806 17 20567
subst 20566 20559 20547 20568 20564
subst 20552 20559 20553 20565 20569
subst 20552 20553 20528 20558 20570
refl 20548
law 20572
subst 20551 20547 20528 20571 20573
spec 8849 12442 8850
subst 20527 20548 20529 20574 20575
subst 20527 20529 20453 20546 20576
refl 20524
law 20578
subst 20526 20518 20453 20577 20579
+ 1 20521
= 20522 20581
spec 53 8781 2915
refl 20519
law 20584
subst 20582 19474 8781 20583 20585
subst 20523 20524 20512 20580 20586
* 8783 231
+ 20520 8847
= 20588 20589
* 19200 8
* 19200 5
+ 20592 19408
= 20591 20593
all 20594
spec 74 8781 2915
spec 20595 51 20596
spec 20590 12442 20597
subst 20511 20519 20512 20587 20598
subst 20511 20512 20468 20517 20599
refl 20508
law 20601
subst 20510 20502 20468 20600 20602
+ 1 20505
= 20506 20604
= 20504 1
* 51 51
* 51 12442
+ 20607 20608
* 51 11665
+ 20607 20610
= 20611 1
+ 51 20608
+ 51 20610
= 20614 231
spec 56 12442 2915
refl 20613
law 20617
subst 20615 20608 12442 20616 20618
+ 1 20610
= 20611 20620
spec 56 51 2915
refl 20609
law 20623
subst 20621 20607 51 20622 20624
subst 20612 20613 20462 20619 20625
* 51 231
+ 20607 55
= 20627 20628
spec 12333 51 12334
spec 20629 12442 20630
subst 20606 20609 20462 20626 20631
refl 20503
law 20633
subst 20605 20501 20462 20632 20634
subst 20507 20508 20469 20603 20635
* 20464 1
+ 55 8847
= 20637 20638
spec 11095 8781 11096
spec 20639 20462 20640
subst 20467 20503 20469 20636 20641
subst 20467 20469 20456 20500 20642
* 20461 858
* 20464 20445
= 20645 20637
= 20445 1
+ 12442 51
+ 1 11665
= 20481 20649
spec 15 12442 2915
spec 20650 51 20651
s 12442
+ 11665 51
= 1 20654
= 20654 1
+ 12442 0
s 20657
+ 11665 0
s 20659
= 20660 193
add0 12442
law 20662
refl 20658
law 20664
subst 20661 20657 12442 20663 20665
addS 12442 0
law 20667
subst 20656 20658 20653 20666 20668
refl 20648
law 20670
subst 20655 20648 20653 20669 20671
= 20445 193
refl 858
law 20674
subst 20673 70 12442 20562 20675
subst 20647 20653 20648 20672 20676
subst 20647 20648 20462 20652 20677
refl 20644
law 20679
subst 20646 858 20462 20678 20680
* 1 20445
= 20458 20682
= 20457 1
+ 8781 51
spec 20515 51 20516
s 8781
+ 8783 51
= 1 20688
= 20688 1
+ 8781 0
s 20691
+ 8783 0
s 20693
= 20694 193
add0 8781
law 20696
refl 20692
law 20698
subst 20695 20691 8781 20697 20699
addS 8781 0
law 20701
subst 20690 20692 20687 20700 20702
refl 20685
law 20704
subst 20689 20685 20687 20703 20705
= 20457 193
refl 863
law 20708
subst 20707 69 8781 8840 20709
subst 20684 20687 20685 20706 20710
subst 20684 20685 20461 20686 20711
refl 864
law 20713
subst 20683 863 20461 20712 20714
subst 20460 20644 20463 20681 20715
subst 20460 20463 20456 20643 20716
subst 20459 864 20456 20717 20714
+ 20455 51
+ 11665 8783
+ 20470 20720
+ 20721 51
= 20722 1
+ 51 20454
+ 20453 20724
+ 20470 231
+ 51 20479
= 20726 20727
* 17 19203
+ 20729 8
+ 20729 1
+ 5 20731
= 20730 20732
all 20733
spec 34 20453 2915
spec 20734 51 20735
spec 20728 20454 20736
+ 20454 51
+ 20453 20738
+ 20720 51
+ 20470 20740
= 20741 20479
= 20740 1
+ 12442 20461
+ 11665 231
= 20745 20496
spec 20488 51 20489
spec 20746 8781 20747
+ 12442 20685
+ 11665 20688
= 20750 20481
refl 20749
law 20752
subst 20751 20685 20461 20686 20753
+ 20720 1
+ 11665 20513
= 20755 20756
+ 11711 5
+ 20758 1
= 20759 20484
all 20760
spec 23 12442 2915
spec 20761 8781 20762
spec 20757 51 20763
subst 20743 20749 20744 20754 20764
subst 20743 20744 20724 20748 20765
refl 20739
law 20767
subst 20742 20738 20724 20766 20768
+ 20721 1
+ 20470 20755
= 20770 20771
+ 20729 5
+ 20773 1
= 20774 20730
all 20775
spec 23 20453 2915
spec 20776 20454 20777
spec 20772 51 20778
subst 20723 20739 20725 20769 20779
subst 20723 20725 20456 20737 20780
s 20455
= 1 20722
+ 20455 0
s 20784
+ 20721 0
s 20786
= 20787 193
add0 20455
law 20789
refl 20785
law 20791
subst 20788 20784 20455 20790 20792
addS 20455 0
law 20794
subst 20723 20785 20782 20793 20795
refl 20719
law 20797
subst 20783 20719 20782 20796 20798
= 20449 193
= 20448 1
* 1 8781
+ 20802 5
+ 1 20803
* 17 20804
* 5 8783
+ 20806 17
+ 5 20807
* 112 20808
= 20809 1
* 17 20803
+ 70 20811
* 112 20807
+ 148 20813
= 20814 1
+ 12442 20811
+ 11665 20813
= 20817 20481
= 20813 1
* 17 20802
+ 20820 69
* 112 20806
+ 20822 805
= 20823 1
+ 20453 69
+ 20470 805
= 20826 20479
refl 20825
law 20828
subst 20827 69 8781 8840 20829
+ 1 805
= 20823 20831
= 20822 1
* 17 8781
* 1 20834
* 5 19849
= 20836 59
= 19849 1
* 8781 17
spec 8849 17 8850
* 69 17
= 19855 8815
refl 20841
law 20843
subst 20842 69 8781 8840 20844
= 1 19855
* 805 1
* 112 70
= 20847 20848
spec 19414 5 19415
spec 20849 17 20850
subst 20846 20841 20834 20851 20844
subst 20838 20841 20839 20845 20852
subst 20838 20839 20452 20840 20853
refl 20835
law 20855
subst 20837 20834 20452 20854 20856
* 12442 8781
spec 20556 8781 20557
* 70 8781
* 148 8783
= 20861 19179
refl 20860
law 20863
subst 20862 70 12442 20562 20864
= 1 20861
spec 8806 8781 20567
subst 20866 20860 20820 20867 20864
subst 20833 20860 20858 20865 20868
subst 20833 20858 20835 20859 20869
subst 20833 20835 20453 20857 20870
refl 20821
law 20872
subst 20832 20820 20453 20871 20873
subst 20824 20825 20468 20830 20874
+ 20806 1
* 112 20876
+ 20822 749
= 20877 20878
spec 19381 20802 19382
spec 20879 5 20880
subst 20819 20821 20468 20875 20881
refl 20816
law 20883
subst 20818 20811 20468 20882 20884
+ 1 20813
= 20814 20886
refl 20812
law 20888
subst 20887 70 12442 20562 20889
subst 20815 20816 20474 20885 20890
spec 19381 1 19382
spec 12862 20803 20892
subst 20810 20812 20474 20891 20893
subst 20810 20474 20455 20491 20894
= 20448 749
= 20447 1
+ 20803 1
+ 20807 5
= 20899 1
+ 20802 13
+ 20806 8
+ 5 20876
= 20902 20903
* 17 19200
+ 20905 8
+ 20905 1
+ 5 20907
= 20906 20908
all 20909
spec 34 20802 2915
spec 20910 1 20911
spec 20904 5 20912
+ 20802 8
+ 20806 18
= 20915 20876
refl 20914
law 20917
subst 20916 8 13 18782 20918
+ 20807 1
+ 20806 25
= 20920 20921
+ 20905 5
+ 20923 1
= 20924 20906
all 20925
spec 23 20802 2915
spec 20926 5 20927
spec 20922 1 20928
subst 20900 20914 20901 20919 20929
subst 20900 20901 20804 20913 20930
= 20447 13
= 20446 1
* 5 20462
* 17 20465
= 20935 1
+ 5 20802
spec 17971 20802 17972
* 5 12442
+ 8615 20939
* 17 11665
+ 18596 20941
= 20942 1
+ 5 20939
+ 17 20941
= 20945 25
= 20941 1
* 64 17
spec 12399 17 12400
* 59 17
* 69 112
= 20951 8815
refl 20950
law 20953
subst 20952 59 64 12445 20954
= 1 20951
spec 84 17 12450
subst 20956 20950 20939 20957 20954
subst 20947 20950 20948 20955 20958
subst 20947 20948 20802 20949 20959
refl 20944
law 20961
subst 20946 20939 20802 20960 20962
+ 1 20941
= 20942 20964
refl 20940
law 20966
subst 20965 8615 5 18614 20967
subst 20943 20944 20937 20963 20968
spec 18621 12442 18622
subst 20936 20940 20937 20969 20970
subst 20936 20937 20803 20938 20971
= 20446 70
refl 859
law 20974
subst 20973 858 20462 20678 20975
subst 20933 20934 20803 20972 20976
refl 860
law 20978
subst 20932 859 20803 20977 20979
subst 20897 20898 20804 20931 20980
refl 861
law 20982
subst 20896 860 20804 20981 20983
subst 20801 20805 20455 20895 20984
refl 862
law 20986
subst 20800 861 20455 20985 20987
subst 20450 20782 20719 20799 20988
subst 20450 20719 20456 20781 20989
subst 20450 20456 864 20718 20990
gen 20991
gen 20992
gen 20993
mp 868 20444 20994
intro 20995
* 4648 5
* 2236 1
s 20998
= 20997 20999
imp 21000 89
all 21001
imp 21002 89
imp 21003 89
all 21004
imp 21005 89
= 58 263
imp 21007 89
all 21008
spec 16785 193 2915
spec 235 1 2915
mp 235 21010 21011
imp 1071 186
imp 16656 21013
spec 20121 17 20122
spec 21014 112 21015
+ 193 5
= 21017 17
spec 877 5 2915
+ 6 17
= 21020 1
+ 51 13
+ 168 5
= 1 21023
= 21023 1
+ 51 17
+ 21026 5
= 21027 1
+ 51 18
= 21029 231
refl 10735
law 21031
subst 21030 8 13 18782 21032
+ 21026 1
+ 51 25
= 21034 21035
spec 10737 5 10738
spec 21036 1 21037
subst 21028 10735 21022 21033 21038
= 21023 13
= 168 1
+ 5 51
spec 17971 51 17972
+ 17 51
= 1 21044
= 21044 1
s 8372
s 8374
= 21048 193
refl 21047
law 21050
subst 21049 8372 5 8610 21051
addS 5 0
law 21053
subst 21046 21047 6 21052 21054
refl 21042
law 21056
subst 21045 21042 6 21055 21057
subst 21041 21042 10733 21043 21058
refl 7
law 21060
subst 21040 6 10733 21059 21061
subst 21025 10734 21022 21039 21062
subst 21024 7 21022 21063 21061
+ 231 5
spec 10737 1 10738
spec 10736 5 21066
= 21020 42
= 6 1
+ 1 51
spec 15 1 2915
spec 14 51 21071
= 1 21042
= 21042 1
+ 1 0
s 21075
= 21047 193
add0 1
law 21078
refl 21076
law 21080
subst 21077 21075 1 21079 21081
addS 1 0
law 21083
subst 21074 21076 193 21082 21084
refl 21070
law 21086
subst 21073 21070 193 21085 21087
subst 21069 21070 231 21072 21088
refl 21017
law 21090
subst 21068 193 231 21089 21091
subst 21021 21065 21022 21067 21092
subst 21021 21022 7 21064 21093
subst 21021 7 17 2915 21094
mp 21018 21019 21095
intro 21096
mp 879 21016 21097
mp 1962 21098 2915
mp 8145 21012 21099
* 2295 5
s 20367
= 21101 21102
imp 21103 89
all 21104
imp 21105 89
imp 21106 89
all 21107
imp 21108 89
* 4648 1
* 4647 4647
* 4647 21111
s 21112
= 21110 21113
imp 21114 89
all 21115
= 231 4647
imp 21117 89
all 21118
imp 21119 89
spec 803 836 2915
spec 9722 263 9723
mp 9712 21122 9725
mp 16824 21123 2915
mp 21120 21121 21124
* 2523 5
s 20352
= 21126 21127
imp 21128 89
all 21129
imp 21130 89
imp 21131 89
all 21132
imp 21133 89
* 404 17
* 404 2294
* 21135 21136
+ 21137 5
* 2295 21138
= 21139 21102
imp 21140 89
all 21141
imp 21142 89
* 256 4647
* 13788 21144
+ 21145 1
spec 21132 21146 2915
* 4648 21146
* 2236 21145
s 21149
= 21148 21150
spec 21141 21145 2915
= 21139 1
* 4648 21145
+ 21154 21110
* 2295 21137
+ 21156 21101
= 21157 1
+ 21154 21113
* 2294 2294
* 2294 21160
s 21161
+ 21156 21162
= 21163 1
* 953 21145
s 21165
+ 21154 21166
* 4692 21137
s 21168
+ 21156 21169
= 21170 1
+ 4648 953
* 21172 21145
s 21173
+ 2295 4692
* 21175 21137
s 21176
* 1 21137
s 21178
= 21177 21179
= 1 5985
= 5985 1
+ 256 168
* 21183 442
s 21184
+ 404 256
* 21186 652
s 21187
= 21188 1
+ 4647 953
s 21190
= 1 21175
+ 2295 1
+ 2294 1
s 21194
= 21193 21195
spec 11 4647 2915
spec 21196 953 21197
refl 21172
law 21199
subst 21192 21172 21191 21198 21200
= 21188 193
* 21186 1
+ 1007 572
= 21203 21204
+ 274 5
* 21206 1
+ 9851 59
= 21207 21208
all 21209
spec 80 256 2915
spec 21210 168 21211
spec 21205 442 21212
refl 21185
law 21214
subst 21202 21184 21190 21213 21215
subst 21189 21191 21172 21201 21216
s 9536
= 5985 21218
s 1662
= 1 21186
addS 256 17
law 21222
refl 21183
law 21224
subst 21221 21183 21220 21223 21225
= 274 193
+ 404 112
= 1 21228
refl 1662
law 21230
subst 21229 1662 127 2915 21231
refl 404
law 21233
subst 21227 127 1662 21232 21234
subst 18750 21220 21183 21226 21235
refl 2236
law 21237
subst 21219 404 21183 21236 21238
subst 21182 21185 21172 21217 21239
subst 21181 2236 21172 21240 21238
refl 21174
law 21242
subst 21180 21172 2236 21241 21243
+ 21154 21165
s 21245
+ 21156 21168
s 21247
= 21248 193
= 1 21176
* 21175 1
* 2295 1
* 4692 1
+ 21252 21253
= 21251 21254
+ 2523 5
* 21256 1
* 2523 1
+ 21258 59
= 21257 21259
all 21260
spec 80 4648 2915
spec 21261 953 21262
spec 21255 21145 21263
refl 21173
law 21265
subst 21250 21173 21245 21264 21266
refl 21246
law 21268
subst 21249 21245 21173 21267 21269
addS 21154 21165
law 21271
subst 21171 21246 21174 21270 21272
subst 21171 21174 21150 21244 21273
+ 21156 193
= 21163 21275
= 1 21168
= 21168 1
* 168 13788
* 442 21144
* 21279 21280
* 652 21136
* 1 21282
= 21283 21161
* 256 21135
= 1 21285
= 21285 1
* 256 343
* 404 15296
= 21289 1007
refl 21288
law 21291
subst 21290 343 442 2915 21292
+ 20806 11665
+ 8781 21294
+ 5 21295
= 1 21289
= 21289 1
+ 5 8781
* 19322 21299
* 18729 19183
= 21301 1
+ 21299 21294
+ 19183 1
+ 17 20513
= 21304 21305
spec 18502 8781 18503
spec 21306 21294 21307
* 51 21299
* 112 21299
+ 21309 21310
* 51 19183
* 127 19183
+ 21312 21313
= 21314 1
+ 21299 21310
+ 19183 21313
= 21317 21304
= 21313 1
+ 11665 20806
+ 1 11711
= 20485 21321
spec 15 11665 2915
spec 21322 20806 21323
* 112 8781
+ 148 21325
* 127 8783
+ 146 21327
= 21328 1
+ 11665 21325
+ 11711 21327
= 21331 20485
= 21327 1
* 5 805
* 17 13518
= 21335 70
refl 21334
law 21337
subst 21336 805 8783 19556 21338
* 11665 17
* 11711 1
* 17 12178
= 21341 21342
spec 8807 112 8808
spec 21343 17 21344
* 148 17
* 146 112
= 21347 8815
refl 21346
law 21349
subst 21348 148 11665 19888 21350
= 1 21347
* 146 1
* 127 70
= 21353 21354
spec 12163 5 12164
spec 21355 17 21356
subst 21352 21346 21325 21357 21350
subst 21333 21346 21340 21351 21358
subst 21333 21340 21334 21345 21359
subst 21333 21334 20806 21339 21360
refl 21330
law 21362
subst 21332 21325 20806 21361 21363
+ 1 21327
= 21328 21365
refl 21326
law 21367
subst 21366 148 11665 19888 21368
subst 21329 21330 21320 21364 21369
* 127 25
+ 146 12178
= 21371 21372
* 263 8
+ 8811 12215
= 21374 21375
all 21376
spec 74 112 2915
spec 21377 5 21378
spec 21373 8781 21379
subst 21319 21326 21320 21370 21380
subst 21319 21320 21294 21324 21381
refl 21316
law 21383
subst 21318 21310 21294 21382 21384
+ 1 21313
= 21314 21386
= 21312 1
* 51 8781
+ 237 21389
+ 4621 19933
= 21391 1
+ 5 21389
+ 17 19933
= 21394 25
spec 56 8781 2915
refl 21393
law 21397
subst 21395 21389 8781 21396 21398
+ 1 19933
= 21391 21400
refl 21390
law 21402
subst 21401 237 5 12500 21403
subst 21392 21393 21299 21399 21404
spec 19953 8781 19954
subst 21388 21390 21299 21405 21406
refl 21311
law 21408
subst 21387 21309 21299 21407 21409
subst 21315 21316 21303 21385 21410
spec 20048 21299 20049
subst 21302 21311 21303 21411 21412
subst 21302 21303 21296 21308 21413
* 19322 343
* 18729 15296
= 21416 20046
= 15296 1
* 21026 5
* 19322 17
= 21420 1
+ 237 69
+ 4621 805
= 21423 1
+ 5 69
+ 17 805
= 21426 25
refl 21425
law 21428
subst 21427 69 8781 8840 21429
= 21423 20831
refl 21422
law 21432
subst 21431 237 5 12500 21433
subst 21424 21425 21299 21430 21434
= 20027 20030
spec 11095 17 11096
spec 21436 5 21437
subst 21421 21422 21299 21435 21438
= 15296 12442
= 256 1
spec 16471 51 16472
= 1 19511
= 19511 1
= 19515 193
add0 17
law 21446
refl 21048
law 21448
subst 21445 8374 17 21447 21449
addS 17 0
law 21451
subst 21444 21048 168 21450 21452
refl 21044
law 21454
subst 21443 21044 168 21453 21455
subst 21441 21044 21026 21442 21456
refl 343
law 21458
subst 21440 168 21026 21457 21459
subst 21418 21419 21299 21439 21460
refl 21415
law 21462
subst 21417 343 21299 21461 21463
* 1 15296
= 21289 21465
subst 21466 256 19322 19528 21292
subst 21298 21415 21300 21464 21467
subst 21298 21300 21296 21414 21468
subst 21297 21288 21296 21469 21292
+ 5 11665
* 21026 21471
+ 17 11711
* 19322 21473
= 21474 1
+ 8781 20806
+ 21471 21476
+ 8783 20905
+ 21473 21478
= 21479 1
+ 11665 21476
+ 5 21481
+ 11711 21478
+ 17 21483
= 21484 25
= 21483 1
+ 8781 21320
+ 11711 20905
+ 8783 21488
= 21489 20513
refl 21487
law 21491
subst 21490 21320 21294 21324 21492
+ 11711 20513
+ 8783 20485
= 21494 21495
+ 11667 8
+ 11667 1
+ 5 21498
= 21497 21499
all 21500
spec 34 11665 2915
spec 21501 8781 21502
spec 21496 20806 21503
subst 21486 21487 21295 21493 21504
refl 21482
law 21506
subst 21485 21481 21295 21505 21507
+ 21473 1
+ 17 20485
= 21509 21510
spec 18502 11665 18503
spec 21511 21476 21512
subst 21480 21482 21296 21508 21513
* 51 21471
* 17 21471
+ 21515 21516
* 51 21473
* 112 21473
+ 21518 21519
= 21520 1
+ 21471 21516
+ 21473 21519
= 21523 21509
= 21519 1
+ 69 20941
* 112 11711
+ 805 21527
= 21528 1
+ 8781 20941
+ 8783 21527
= 21531 20513
= 21527 1
* 8781 112
spec 8849 112 8850
* 805 127
= 21536 12256
refl 20951
law 21538
subst 21537 69 8781 8840 21539
= 1 21536
spec 20849 112 20850
subst 21541 20951 20941 21542 21539
subst 21533 20951 21534 21540 21543
subst 21533 21534 20806 21535 21544
refl 21530
law 21546
subst 21532 20941 20806 21545 21547
+ 1 21527
= 21528 21549
refl 21526
law 21551
subst 21550 69 8781 8840 21552
subst 21529 21530 21476 21548 21553
* 112 25
+ 805 749
= 21555 21556
spec 19381 5 19382
spec 21557 11665 21558
subst 21525 21526 21476 21554 21559
refl 21522
law 21561
subst 21524 21516 21476 21560 21562
+ 1 21519
= 21520 21564
= 21518 1
+ 237 20610
* 51 11711
+ 4621 21568
= 21569 1
+ 5 20610
+ 17 21568
= 21572 25
spec 56 11665 2915
refl 21571
law 21575
subst 21573 20610 11665 21574 21576
+ 1 21568
= 21569 21578
refl 21567
law 21580
subst 21579 237 5 12500 21581
subst 21570 21571 21471 21577 21582
spec 19953 11665 19954
subst 21566 21567 21471 21583 21584
refl 21517
law 21586
subst 21565 21515 21471 21585 21587
subst 21521 21522 21477 21563 21588
spec 21436 21471 21437
subst 21475 21517 21477 21589 21590
subst 21475 21477 21296 21514 21591
* 21026 13788
* 19322 21135
= 21594 20027
= 21135 1
* 19322 5
* 18729 17
= 21598 1
+ 237 148
+ 4621 146
= 21601 1
+ 5 148
+ 17 146
= 21604 25
refl 21603
law 21606
subst 21605 148 11665 19888 21607
+ 1 146
= 21601 21609
refl 21600
law 21611
subst 21610 237 5 12500 21612
subst 21602 21603 21471 21608 21613
spec 20048 5 20049
subst 21599 21600 21471 21614 21615
= 21135 12442
refl 13788
law 21618
subst 21617 256 19322 19528 21619
subst 21596 21597 21471 21616 21620
refl 21593
law 21622
subst 21595 13788 21471 21621 21623
* 1 21135
= 21285 21625
refl 21279
law 21627
subst 21626 168 21026 21457 21628
subst 21287 21593 21472 21624 21629
subst 21287 21472 21296 21592 21630
subst 21287 21296 21288 21470 21631
subst 21287 21288 4647 21293 21632
subst 21286 21279 4647 21633 21628
* 2294 1
= 21635 21161
= 1 21282
= 21282 1
* 442 256
* 21639 4647
* 652 404
* 21641 2294
* 1 2294
= 21642 21643
spec 9550 256 9551
refl 21640
law 21646
subst 21644 21639 4647 21645 21647
= 1 21642
* 21641 1
* 652 1007
= 21650 21651
spec 9581 256 9582
spec 21652 4647 21653
subst 21649 21640 21280 21654 21647
subst 21638 21640 21111 21648 21655
refl 21280
law 21657
subst 21637 21280 21111 21656 21658
refl 21112
law 21660
subst 21636 21111 21280 21659 21661
subst 21284 4647 21279 21634 21662
* 21135 1
* 4692 21664
* 21285 8763
= 21665 21666
* 5839 59
* 1004 12715
= 21668 21669
all 21670
* 11008 59
* 1583 70
= 21672 21673
all 21674
all 21675
spec 811 168 2915
spec 21676 442 21677
spec 21671 13788 21678
spec 21667 21144 21679
subst 21278 21281 21112 21663 21680
refl 21165
law 21682
subst 21277 21165 21112 21681 21683
refl 21159
law 21685
subst 21276 21112 21165 21684 21686
subst 21164 21167 21150 21274 21687
+ 21156 1
= 21157 21689
refl 21155
law 21691
subst 21690 21110 21113 2915 21692
subst 21158 21159 21150 21688 21693
+ 21137 1
* 2295 21695
+ 21156 21252
= 21696 21697
* 2523 8
+ 21126 21258
= 21699 21700
all 21701
spec 74 4648 2915
spec 21702 21145 21703
spec 21698 1 21704
subst 21153 21155 21150 21694 21705
mp 21151 21152 21706
intro 21707
mp 21143 21147 21708
intro 21709
mp 21134 2915 21710
intro 21711
gen 21712
mp 21116 21125 21713
intro 21714
dne 21715
mp 21109 2915 21716
intro 21717
gen 21718
mp 21009 21100 21719
intro 21720
dne 21721
mp 21006 2915 21722
intro 21723
gen 21724
mp 834 2915 21725
intro 21726
dne 21727
intro 21728
intro 21729
intro 21730
intro 21731
gen 21732
gen 21733
gen 21734
gen 21735
mp 857 20996 21736
intro 21737
* 13518 69
= 21739 1
* 112 83
* 112 69
* 127 21742
= 21743 1
* 112 12398
* 146 148
= 1 21746
spec 21355 70 21356
refl 807
law 21749
subst 21747 807 21745 21748 21750
= 21743 12178
= 21742 1
* 17 148
= 1 21754
= 21754 1
= 21754 70
refl 12398
law 21758
subst 21757 70 12442 20562 21759
subst 21756 20939 20802 20960 21760
subst 21755 12398 20802 21761 21759
* 17 64
= 21325 1
* 1 69
= 21334 59
refl 21765
law 21767
subst 21766 69 8781 8840 21768
* 12442 5
spec 20556 5 20557
* 70 5
= 21346 12442
refl 21772
law 21774
subst 21773 70 12442 20562 21775
= 1 21346
spec 8806 5 20567
subst 21777 21772 21763 21778 21775
subst 21764 21772 21770 21776 21779
subst 21764 21770 21765 21771 21780
subst 21764 21765 20802 21769 21781
= 21742 749
refl 83
law 21784
subst 21783 59 64 12445 21785
subst 21753 21763 20802 21782 21786
subst 21753 20802 12398 21762 21787
refl 21741
law 21789
subst 21752 83 12398 21788 21790
subst 21744 21745 807 21751 21791
spec 19864 59 19865
subst 21740 21741 807 21792 21793
gen 21794
gen 21795
gen 21796
gen 21797
mp 812 21738 21798
intro 21799
spec 794 1 2915
mp 740 21801 2915
* 17 20451
s 21803
= 1610 21804
imp 21805 89
all 21806
imp 21807 89
s 59
* 6 21809
= 21810 798
spec 21806 21809 2915
s 64
* 193 21813
* 1 1
* 1 21815
s 21816
= 21814 21817
subst 7912 5 193 2915 8174
* 6 5
s 21820
* 15715 21821
= 21822 1
+ 21815 21816
+ 21815 21824
+ 21815 21825
+ 1 21826
+ 1 21827
+ 1 21828
+ 51 21829
+ 51 21830
* 193 193
* 193 21832
s 21833
* 6 6
* 6 21835
s 21836
= 1 21837
= 21837 1
+ 21830 51
+ 796 797
+ 796 21841
+ 796 21842
+ 5 21843
+ 5 21844
+ 5 21845
+ 51 21846
+ 21847 51
= 21848 1
+ 21829 51
+ 51 21850
+ 21846 51
+ 51 21852
= 21853 231
= 21852 1
+ 51 21828
+ 1 21856
spec 19983 21828 19985
+ 21828 51
+ 1 21859
+ 21845 51
+ 5 21861
= 21862 8
= 21861 1
+ 51 21827
+ 1 21865
spec 19983 21827 19985
+ 21827 51
+ 1 21868
+ 21844 51
+ 5 21870
= 21871 8
= 21870 1
+ 51 21826
+ 1 21874
spec 19983 21826 19985
+ 21826 51
+ 1 21877
+ 21843 51
+ 5 21879
= 21880 8
= 21879 1
+ 51 21825
+ 21815 21883
+ 796 231
+ 796 1
+ 51 21886
= 21885 21887
+ 20451 8
+ 20451 1
+ 5 21890
= 21889 21891
all 21892
spec 34 21815 2915
spec 21893 51 21894
spec 21888 21825 21895
+ 21825 51
+ 21815 21897
+ 21842 51
+ 796 21899
= 21900 21886
= 21899 1
+ 51 21824
+ 21815 21903
spec 21888 21824 21895
+ 21824 51
+ 21815 21906
+ 21841 51
+ 796 21908
= 21909 21886
= 21908 1
+ 51 21816
+ 21815 21912
spec 21888 21816 21895
+ 21816 51
+ 21815 21915
+ 797 51
+ 796 21917
= 21918 21886
+ 797 1
+ 1 797
= 21920 21921
spec 15 21816 2915
spec 21922 51 21923
refl 21916
law 21925
subst 21919 21915 21912 21924 21926
+ 21841 1
+ 796 21920
= 21928 21929
+ 20451 5
+ 21931 1
= 21932 21889
all 21933
spec 23 21815 2915
spec 21934 21816 21935
spec 21930 51 21936
subst 21911 21916 21913 21927 21937
subst 21911 21913 21903 21914 21938
refl 21907
law 21940
subst 21910 21906 21903 21939 21941
+ 21842 1
+ 796 21928
= 21943 21944
spec 21934 21824 21935
spec 21945 51 21946
subst 21902 21907 21904 21942 21947
subst 21902 21904 21883 21905 21948
refl 21898
law 21950
subst 21901 21897 21883 21949 21951
+ 21843 1
+ 796 21943
= 21953 21954
spec 21934 21825 21935
spec 21955 51 21956
subst 21882 21898 21884 21952 21957
subst 21882 21884 21874 21896 21958
refl 21878
law 21960
subst 21881 21877 21874 21959 21961
+ 21844 1
+ 5 21953
= 21963 21964
spec 22 21826 18543
spec 21965 51 21966
subst 21873 21878 21875 21962 21967
subst 21873 21875 21865 21876 21968
refl 21869
law 21970
subst 21872 21868 21865 21969 21971
+ 21845 1
+ 5 21963
= 21973 21974
spec 22 21827 18543
spec 21975 51 21976
subst 21864 21869 21866 21972 21977
subst 21864 21866 21856 21867 21978
refl 21860
law 21980
subst 21863 21859 21856 21979 21981
+ 21846 1
+ 5 21973
= 21983 21984
spec 22 21828 18543
spec 21985 51 21986
subst 21855 21860 21857 21982 21987
subst 21855 21857 21830 21858 21988
refl 21851
law 21990
subst 21854 21850 21830 21989 21991
+ 21847 1
+ 51 21983
= 21993 21994
spec 10737 21829 10738
spec 21995 51 21996
subst 21849 21851 21831 21992 21997
s 21830
= 1 21848
+ 21830 0
s 22001
+ 21847 0
s 22003
= 22004 193
add0 21830
law 22006
refl 22002
law 22008
subst 22005 22001 21830 22007 22009
addS 21830 0
law 22011
subst 21849 22002 21999 22010 22012
refl 21840
law 22014
subst 22000 21840 21999 22013 22015
= 21837 193
= 21836 1
+ 1 21815
+ 1 22019
+ 51 22020
* 231 22021
+ 5 796
+ 5 22023
+ 51 22024
* 10733 22025
= 22026 1
+ 1 21825
+ 22021 22028
+ 5 21842
+ 22025 22030
= 22031 1
+ 22020 22028
+ 51 22033
+ 22024 22030
+ 51 22035
= 22036 231
= 22035 1
+ 22019 22028
+ 1 22039
+ 22023 22030
+ 5 22041
= 22042 8
= 22041 1
+ 21815 22028
+ 1 22045
+ 796 22030
+ 5 22047
= 22048 8
+ 796 8
+ 5 21886
= 22050 22051
spec 21893 1 21894
spec 22052 21825 22053
refl 22046
law 22055
subst 22049 22045 21827 22054 22056
+ 22023 1
= 22058 22051
spec 22 21815 18543
spec 22059 22028 22060
subst 22044 22046 21828 22057 22061
refl 22040
law 22063
subst 22043 22039 21828 22062 22064
+ 22024 1
+ 5 22058
= 22066 22067
spec 22 22019 18543
spec 22068 22028 22069
subst 22038 22040 21829 22065 22070
refl 22034
law 22072
subst 22037 22033 21829 22071 22073
+ 22025 1
+ 51 22066
= 22075 22076
spec 10737 22020 10738
spec 22077 22028 22078
subst 22032 22034 21830 22074 22079
* 51 22021
* 1 22021
+ 22081 22082
* 51 22025
* 5 22025
+ 22084 22085
= 22086 1
+ 22021 22082
+ 22025 22085
= 22089 22075
= 22085 1
* 1 22020
+ 52 22092
* 5 22024
+ 8615 22094
= 22095 1
+ 1 22092
+ 5 22094
= 22098 8
= 22094 1
* 1 22019
+ 21815 22101
* 5 22023
+ 796 22103
= 22104 21886
* 5 8
+ 796 59
= 22106 22107
spec 73 1 18642
spec 22108 21815 22109
refl 22102
law 22111
subst 22105 22101 21824 22110 22112
spec 22108 22019 22109
subst 22100 22102 21825 22113 22114
refl 22097
law 22116
subst 22099 22092 21825 22115 22117
+ 1 22094
= 22095 22119
refl 22093
law 22121
subst 22120 52 1 8618 22122
subst 22096 22097 22028 22118 22123
spec 18656 22020 18657
subst 22091 22093 22028 22124 22125
refl 22088
law 22127
subst 22090 22082 22028 22126 22128
+ 1 22085
= 22086 22130
= 22084 1
* 51 22020
+ 20607 22133
* 51 22024
+ 20607 22135
= 22136 1
+ 51 22133
+ 51 22135
= 22139 231
= 22135 1
* 51 22019
+ 55 22142
* 51 22023
+ 237 22144
= 22145 1
+ 1 22142
+ 5 22144
= 22148 8
= 22144 1
* 51 21815
+ 55 22151
* 51 796
+ 237 22153
= 22154 1
+ 1 22151
+ 5 22153
= 22157 8
spec 56 21815 2915
refl 22156
law 22160
subst 22158 22151 21815 22159 22161
+ 1 22153
= 22154 22163
refl 22152
law 22165
subst 22164 55 1 12881 22166
subst 22155 22156 22019 22162 22167
spec 12333 1 12334
spec 12332 21815 22169
subst 22150 22152 22019 22168 22170
refl 22147
law 22172
subst 22149 22142 22019 22171 22173
+ 1 22144
= 22145 22175
refl 22143
law 22177
subst 22176 55 1 12881 22178
subst 22146 22147 22020 22174 22179
spec 12332 22019 22169
subst 22141 22143 22020 22180 22181
refl 22138
law 22183
subst 22140 22133 22020 22182 22184
+ 1 22135
= 22136 22186
refl 22134
law 22188
subst 22187 20607 51 20622 22189
subst 22137 22138 22021 22185 22190
spec 20629 22020 20630
subst 22132 22134 22021 22191 22192
refl 22083
law 22194
subst 22131 22081 22021 22193 22195
subst 22087 22088 22029 22129 22196
spec 11095 1 11096
spec 11094 22021 22198
subst 22027 22083 22029 22197 22199
subst 22027 22029 21830 22080 22200
* 231 21832
* 10733 21835
= 22203 11092
= 21835 1
* 231 231
* 10733 10733
= 22207 1
+ 231 22019
spec 10736 22019 21066
* 1 231
+ 20627 22211
* 51 10733
* 5 10733
+ 22213 22214
= 22215 1
+ 231 22211
+ 10733 22214
= 22218 10734
= 22214 1
+ 52 21815
+ 8615 796
+ 1 796
= 22222 22223
refl 22221
law 22225
subst 22224 52 1 8618 22226
spec 18656 1 18657
subst 22220 22221 22019 22227 22228
refl 22217
law 22230
subst 22219 22211 22019 22229 22231
+ 1 22214
= 22215 22233
= 22213 1
+ 20607 237
= 22236 1
+ 51 55
+ 51 237
= 22239 231
refl 22238
law 22241
subst 22240 55 1 12881 22242
+ 1 237
= 22236 22244
refl 20628
law 22246
subst 22245 20607 51 20622 22247
subst 22237 22238 231 22243 22248
spec 20629 1 20630
subst 22235 20628 231 22249 22250
refl 22212
law 22252
subst 22234 20627 231 22251 22253
subst 22216 22217 22209 22232 22254
spec 11094 231 22198
subst 22208 22212 22209 22255 22256
subst 22208 22209 22021 22210 22257
* 231 193
* 10733 6
= 22260 11092
refl 22259
law 22262
subst 22261 193 231 21089 22263
* 1 6
= 21835 22265
refl 21832
law 22267
subst 22266 193 231 21089 22268
subst 22205 22259 22206 22264 22269
subst 22205 22206 22021 22258 22270
refl 22202
law 22272
subst 22204 21832 22021 22271 22273
* 1 21835
= 21836 22275
refl 21833
law 22277
subst 22276 193 231 21089 22278
subst 22018 22202 22022 22274 22279
subst 22018 22022 21830 22201 22280
refl 21834
law 22282
subst 22017 21833 21830 22281 22283
subst 21839 21999 21840 22016 22284
subst 21839 21840 21831 21998 22285
subst 21838 21834 21831 22286 22283
+ 51 231
+ 51 22019
* 22288 22289
+ 51 10733
+ 51 22023
* 22291 22292
= 22293 1
+ 1 22028
+ 51 22295
+ 22289 22296
+ 5 22030
+ 51 22298
+ 22292 22299
= 22300 1
+ 22019 22296
+ 51 22302
+ 22023 22299
+ 51 22304
= 22305 231
= 22304 1
+ 21815 22296
+ 1 22308
+ 796 22299
+ 5 22310
= 22311 8
= 22310 1
+ 21815 22295
+ 51 22314
+ 796 22298
+ 51 22316
= 22317 231
= 22316 1
spec 22052 22028 22053
subst 22319 22046 21828 22057 22320
refl 22315
law 22322
subst 22318 22314 21828 22321 22323
spec 21888 22295 21895
subst 22313 22315 21856 22324 22325
refl 22309
law 22327
subst 22312 22308 21856 22326 22328
spec 22059 22296 22060
subst 22307 22309 21857 22329 22330
subst 22307 21857 21830 21858 22331
refl 22303
law 22333
subst 22306 22302 21830 22332 22334
+ 22292 1
+ 51 22058
= 22336 22337
spec 10737 22019 10738
spec 22338 22296 22339
subst 22301 22303 21831 22335 22340
* 51 22289
* 231 22289
+ 22342 22343
* 51 22292
* 10733 22292
+ 22345 22346
= 22347 1
+ 22289 22343
+ 22292 22346
= 22350 22336
= 22346 1
+ 1 21824
+ 22289 22353
+ 5 21841
+ 22292 22355
= 22356 1
+ 22019 22353
+ 51 22358
+ 22023 22355
+ 51 22360
= 22361 231
= 22360 1
+ 21815 22353
+ 1 22364
+ 796 22355
+ 5 22366
= 22367 8
spec 22052 21824 22053
refl 22365
law 22370
subst 22368 22364 22028 22369 22371
spec 22059 22353 22060
subst 22363 22365 22295 22372 22373
refl 22359
law 22375
subst 22362 22358 22295 22374 22376
spec 22338 22353 22339
subst 22357 22359 22296 22377 22378
* 1 22289
+ 22342 22380
* 5 22292
+ 22345 22382
= 22383 1
+ 22289 22380
+ 22292 22382
= 22386 22336
= 22382 1
+ 52 22101
+ 8615 22103
= 22390 1
+ 1 22101
+ 5 22103
= 22393 8
refl 22392
law 22395
subst 22394 22101 21824 22110 22396
+ 1 22103
= 22390 22398
refl 22389
law 22400
subst 22399 52 1 8618 22401
subst 22391 22392 22353 22397 22402
spec 18656 22019 18657
subst 22388 22389 22353 22403 22404
refl 22385
law 22406
subst 22387 22380 22353 22405 22407
+ 1 22382
= 22383 22409
= 22345 1
+ 20607 22142
+ 20607 22144
= 22413 1
+ 51 22142
+ 51 22144
= 22416 231
refl 22415
law 22418
subst 22417 22142 22019 22171 22419
= 22413 22175
refl 22412
law 22422
subst 22421 20607 51 20622 22423
subst 22414 22415 22289 22420 22424
spec 20629 22019 20630
subst 22411 22412 22289 22425 22426
refl 22381
law 22428
subst 22410 22342 22289 22427 22429
subst 22384 22385 22354 22408 22430
spec 11094 22289 22198
subst 22352 22381 22354 22431 22432
subst 22352 22354 22296 22379 22433
refl 22349
law 22435
subst 22351 22343 22296 22434 22436
+ 1 22346
= 22347 22438
refl 22344
law 22440
subst 22439 22342 22289 22427 22441
subst 22348 22349 22297 22437 22442
* 22291 1
+ 55 11092
= 22444 22445
spec 11095 231 11096
spec 22446 22289 22447
subst 22294 22344 22297 22443 22448
subst 22294 22297 21831 22341 22449
* 193 1
s 22451
* 22288 22452
* 22291 21821
= 22454 22444
= 21821 1
+ 22019 51
+ 22023 51
= 22458 1
+ 51 21815
+ 1 22460
spec 19983 21815 19985
+ 21815 51
+ 1 22463
+ 796 51
+ 5 22465
= 22466 8
= 21886 22223
spec 15 21815 2915
spec 22468 51 22469
refl 22464
law 22471
subst 22467 22463 22460 22470 22472
spec 22059 51 22060
subst 22459 22464 22461 22473 22474
subst 22459 22461 22289 22462 22475
s 22019
= 1 22458
+ 22019 0
s 22479
+ 22023 0
s 22481
= 22482 193
add0 22019
law 22484
refl 22480
law 22486
subst 22483 22479 22019 22485 22487
addS 22019 0
law 22489
subst 22459 22480 22477 22488 22490
refl 22457
law 22492
subst 22478 22457 22477 22491 22493
= 21821 193
= 21820 1
* 231 1
* 10733 5
= 22498 1
+ 55 21815
+ 237 796
= 22501 22223
refl 22500
law 22503
subst 22502 55 1 12881 22504
spec 11094 1 22198
subst 22499 22500 22019 22505 22506
= 21820 64
refl 22451
law 22509
subst 22508 193 231 21089 22510
subst 22496 22497 22019 22507 22511
refl 22452
law 22513
subst 22495 22451 22019 22512 22514
subst 22456 22477 22457 22494 22515
subst 22456 22457 22289 22476 22516
refl 22453
law 22518
subst 22455 22452 22289 22517 22519
* 1 21821
= 21822 22521
s 193
= 15715 1
+ 231 51
+ 10733 51
= 22526 1
+ 51 21070
+ 51 21042
= 22529 231
refl 22528
law 22531
subst 22530 21070 231 21072 22532
spec 10736 51 21066
subst 22527 22528 22288 22533 22534
s 231
= 1 22526
+ 231 0
s 22538
+ 10733 0
s 22540
= 22541 193
add0 231
law 22543
refl 22539
law 22545
subst 22542 22538 231 22544 22546
addS 231 0
law 22548
subst 22527 22539 22536 22547 22549
refl 22525
law 22551
subst 22537 22525 22536 22550 22552
= 15715 193
refl 22523
law 22555
subst 22554 193 231 21089 22556
subst 22524 22536 22525 22553 22557
subst 22524 22525 22288 22535 22558
* 22523 22452
refl 22560
law 22561
subst 22522 22523 22288 22559 22562
subst 21823 22453 22290 22520 22563
subst 21823 22290 21831 22450 22564
subst 21823 21831 21834 22287 22565
subst 21818 193 5 21819 22566
mp 21811 21812 22567
intro 22568
mp 21808 2915 22569
intro 22570
gen 22571
mp 196 21802 22572
intro 22573
dne 22574
intro 22575
gen 22576
mp 804 21800 22577
intro 22578
spec 8672 1 8673
mp 740 22580 2915
mp 6357 22581 6397
intro 22582
mp 192 6409 22583
intro 22584
gen 22585
mp 795 22579 22586
intro 22587
imp 7237 779
imp 740 22589
all 22590
imp 22591 783
imp 22592 89
imp 22593 89
imp 740 22594
imp 22595 89
imp 22596 89
all 22597
imp 22598 89
imp 791 22599
all 22600
imp 6330 779
imp 740 22602
all 22603
imp 22604 200
imp 22605 89
imp 22606 89
imp 740 22607
imp 22608 89
imp 22609 89
all 22610
imp 22611 89
ind 791
= 59 168
imp 22614 89
all 22615
imp 22616 89
imp 6330 22617
imp 740 22618
all 22619
imp 102 89
imp 22620 22621
imp 22622 89
imp 22623 89
imp 235 22624
imp 22625 89
spec 22610 193 2915
mp 235 2915 21011
= 231 0
imp 22629 89
all 22630
imp 22631 89
spec 181 0 2915
imp 108 740
imp 736 22634
all 22635
spec 125 51 2915
spec 22636 1 22637
spec 22635 0 22638
mp 740 22639 2915
mp 6330 22640 2915
mp 22632 22633 22641
intro 22642
dne 22643
intro 22644
intro 22645
gen 22646
mp 22620 2915 22647
mp 102 22648 17266
intro 22649
mp 22623 22628 22650
intro 22651
mp 22626 22627 22652
intro 22653
mp 22612 22613 22654
= 8 404
imp 22656 89
all 22657
imp 22658 89
imp 22659 779
imp 740 22660
all 22661
imp 1071 89
imp 22662 22663
imp 22664 89
imp 22665 89
imp 740 22666
imp 22667 89
imp 22668 89
all 22669
imp 22670 89
* 5 168
= 231 22672
imp 22673 89
all 22674
imp 22675 89
* 17 256
= 59 22677
imp 22678 89
all 22679
imp 22680 89
imp 7237 22681
imp 740 22682
all 22683
= 113 22672
imp 22685 89
all 22686
imp 22687 89
imp 22688 89
imp 22684 22689
imp 22690 89
imp 22691 89
imp 22676 22692
imp 22693 89
spec 22669 22265 2915
= 231 168
imp 22696 89
all 22697
imp 22698 89
spec 747 1 2915
spec 746 6 22700
mp 740 22701 2915
spec 235 5 2915
mp 22699 22702 22703
mp 22676 2915 22704
= 1 168
imp 22706 89
= 70 112
imp 22708 89
all 22709
imp 22710 89
= 70 148
imp 22712 89
all 22713
imp 22714 89
imp 22711 22715
spec 760 1 2915
spec 759 5 22717
spec 22716 168 22718
imp 820 872
imp 740 22720
spec 22721 1 2915
mp 740 22722 2915
spec 762 17 5146
spec 209 168 5144
mp 7237 22725 2915
mp 22707 22726 2915
mp 571 22724 22727
mp 775 22723 22728
mp 779 22719 22729
mp 22681 2915 22730
intro 22731
= 64 22672
spec 22679 5 2915
= 12442 22677
subst 5194 1 168 2915 5196
* 1 256
= 572 22737
spec 66 168 2915
spec 22738 5 22739
subst 22735 168 1 22736 22740
mp 22733 22734 22741
intro 22742
mp 22681 2915 22743
intro 22744
mp 22707 22732 22745
intro 22746
dne 22747
intro 22748
intro 22749
gen 22750
mp 22684 2915 22751
= 8 22672
imp 22753 89
all 22754
imp 22755 89
spec 16463 1 16464
spec 18099 22265 22757
mp 121 22758 2915
spec 770 1 2915
spec 769 6 22760
mp 22699 22761 22703
mp 22756 22759 22762
mp 22688 22752 22763
intro 22764
mp 22691 22705 22765
intro 22766
mp 22694 22695 22767
intro 22768
intro 22769
mp 121 2915 2915
intro 22771
intro 22772
mp 784 2915 22773
intro 22774
dne 22775
mp 121 22770 22776
intro 22777
mp 782 2915 2915
intro 22779
intro 22780
mp 784 2915 22781
intro 22782
dne 22783
mp 782 22778 22784
intro 22785
mp 785 2915 2915
intro 22787
intro 22788
mp 787 2915 22789
intro 22790
dne 22791
mp 785 22786 22792
intro 22793
mp 787 2915 16634
intro 22795
dne 22796
mp 740 22794 22797
intro 22798
mp 788 22799 2915
mp 22671 2915 22800
intro 22801
gen 22802
mp 790 2915 22803
intro 22804
dne 22805
intro 22806
gen 22807
mp 22601 22655 22808
gen 22809
mp 793 22588 22810
intro 22811
+ 18596 1
= 22813 69
imp 22814 89
all 22815
imp 22816 89
= 25 18596
imp 22818 89
all 22819
imp 22820 89
= 113 19367
imp 22822 89
all 22823
imp 22824 89
+ 19367 1
= 22826 5
imp 22827 89
all 22828
imp 22829 89
imp 22830 121
imp 22825 22831
spec 18100 8615 18101
spec 22832 59 22833
= 5 8615
spec 17952 8615 17953
= 1 18596
refl 8615
law 22838
subst 22837 8615 5 18614 22839
mp 22835 22836 22840
mp 22821 22834 22841
= 22826 148
imp 22843 89
all 22844
imp 22845 89
imp 740 22846
imp 7921 22847
= 147 19378
imp 22849 89
all 22850
imp 22851 89
imp 108 22852
imp 7977 22853
all 22854
= 300 112
imp 22856 89
all 22857
imp 22858 89
+ 8786 1
= 22860 148
imp 22861 89
all 22862
imp 22863 89
imp 108 22864
imp 22859 22865
all 22866
all 22867
spec 157 5 2915
spec 22868 5 22869
spec 22855 51 22870
spec 22848 1 22871
mp 8344 22872 16667
mp 740 22873 2915
mp 22817 22842 22874
intro 22875
gen 22876
gen 22877
mp 771 22812 22878
intro 22879
+ 21044 1
= 22881 21042
imp 22882 89
all 22883
imp 22884 89
= 11167 18
imp 22886 89
all 22887
imp 22888 89
imp 22889 18097
all 22890
spec 166 5 2915
spec 22891 1 22892
spec 164 51 22893
= 169 21042
imp 22895 89
all 22896
imp 22897 89
= 22881 168
imp 22899 89
all 22900
imp 22901 89
+ 19511 1
= 22903 256
imp 22904 89
all 22905
imp 22906 89
= 22903 5
imp 22908 89
all 22909
imp 22910 89
imp 14351 22911
imp 22907 22912
+ 18751 1
= 22914 17
imp 22915 89
all 22916
imp 22917 89
= 22914 5
imp 22919 89
all 22920
imp 22921 89
imp 108 22922
imp 22918 22923
all 22924
spec 125 21042 2915
spec 22925 6 22926
spec 22913 21070 22927
= 21042 6
imp 21046 22911
spec 110 21042 2915
spec 22930 6 22931
refl 6
law 22933
subst 22706 6 10733 21059 22934
subst 21046 10733 6 22935 21043
mp 22929 22932 22936
mp 22902 22928 22937
= 7 21042
imp 22939 89
all 22940
imp 22941 89
= 441 168
imp 22943 89
all 22944
imp 22945 89
imp 186 14351
imp 22946 22947
spec 14356 193 14357
spec 22948 21070 22949
mp 173 22950 2915
= 193 21070
imp 21069 186
spec 110 193 2915
spec 22953 21070 22954
subst 21073 21070 231 21072 21087
subst 21069 231 21070 22956 21089
mp 22952 22955 22957
mp 22942 22951 22958
mp 22898 22938 22959
mp 22885 22894 22960
intro 22961
gen 22962
gen 22963
mp 764 22880 22964
intro 22965
= 12178 805
imp 22967 89
all 22968
imp 22969 89
* 112 64
= 22971 69
spec 22968 64 2915
* 127 8781
= 22974 1
* 749 5
* 19378 17
= 22977 12442
refl 22976
law 22979
subst 22978 749 17 2915 22980
= 1 22977
spec 12163 1 12164
spec 19413 5 22983
subst 22982 22976 22971 22984 22980
subst 22975 22976 69 22981 22985
mp 22972 22973 22986
intro 22987
mp 22970 2915 22988
intro 22989
gen 22990
mp 752 2915 22991
intro 22992
dne 22993
intro 22994
gen 22995
gen 22996
gen 22997
mp 761 22966 22998
intro 22999
+ 20607 1
= 23001 69
imp 23002 89
all 23003
imp 23004 89
= 231 20607
imp 23006 89
all 23007
imp 23008 89
= 23001 5
imp 23010 89
all 23011
imp 23012 89
imp 23013 740
imp 23009 23014
spec 22636 20607 22637
spec 23015 59 23016
= 51 20607
= 51 1
imp 23019 740
spec 110 51 2915
spec 23020 20607 23021
= 1 20607
refl 20607
law 23024
subst 23023 20607 51 20622 23025
mp 23018 23022 23026
mp 23009 23017 23027
= 23001 148
imp 23029 89
all 23030
imp 23031 89
imp 740 23032
imp 934 23033
= 18157 19378
imp 23035 89
all 23036
imp 23037 89
imp 108 23038
imp 816 23039
all 23040
spec 18172 5 18173
spec 23041 51 23042
spec 23034 1 23043
mp 736 23044 2915
mp 740 23045 2915
mp 23005 23028 23046
intro 23047
intro 23048
gen 23049
gen 23050
mp 748 23000 23051
intro 23052
= 51 315
imp 23054 89
all 23055
imp 23056 89
imp 23057 89
imp 314 23058
imp 23059 89
= 51 335
imp 23061 89
all 23062
imp 23063 89
imp 23064 89
imp 333 23065
imp 23066 89
= 51 354
imp 23068 89
all 23069
imp 23070 89
imp 23071 89
imp 352 23072
imp 23073 89
imp 23067 23074
imp 717 23075
all 23076
all 23077
imp 23060 89
imp 23078 23079
imp 23080 89
imp 23081 89
imp 23060 23082
imp 23083 89
imp 23084 89
all 23085
imp 23086 89
spec 730 51 2915
s 20607
= 310 23089
imp 23090 89
all 23091
imp 23092 89
* 1 23089
+ 23094 51
= 51 23095
imp 23096 89
all 23097
imp 23098 89
imp 23099 89
imp 23093 23100
imp 23101 89
* 168 51
s 23103
= 7 23104
imp 23105 89
all 23106
imp 23107 89
* 1 23104
+ 23109 5
= 51 23110
imp 23111 89
all 23112
imp 23113 89
imp 23114 89
imp 23108 23115
imp 23116 89
* 346 51
s 23118
= 345 23119
imp 23120 89
all 23121
imp 23122 89
* 1 23119
+ 23124 343
= 51 23125
imp 23126 89
all 23127
imp 23128 89
imp 23129 89
imp 23123 23130
imp 23131 89
imp 23117 23132
imp 717 23133
all 23134
all 23135
imp 23102 89
imp 23136 23137
imp 23138 89
imp 23139 89
imp 23102 23140
imp 23141 89
spec 23085 51 2915
+ 309 0
= 23144 23089
spec 23091 0 2915
= 23144 1
+ 51 51
= 1 23089
= 23089 1
= 1 23148
= 23148 1
+ 51 0
s 23153
= 23154 193
refl 23154
law 23156
subst 23155 23153 51 8196 23157
addS 51 0
law 23159
subst 23152 23154 309 23158 23160
refl 23148
law 23162
subst 23151 23148 309 23161 23163
= 23089 193
refl 23089
law 23166
subst 23165 20607 51 20622 23167
subst 23150 309 23148 23164 23168
subst 23149 23089 23148 23169 23167
+ 23148 0
add0 23148
law 23172
= 23144 21075
refl 23144
law 23175
subst 23174 309 23148 23164 23176
subst 23147 23171 23148 23173 23177
subst 23147 23148 23089 23170 23178
mp 23145 23146 23179
intro 23180
mp 23093 2915 23181
* 0 23089
+ 23183 51
= 51 23184
spec 23097 0 2915
= 1 23184
= 23184 1
+ 0 51
spec 3 51 2915
= 23184 21070
= 23183 1
* 0 23148
spec 49 23148 2915
= 23183 48
refl 23183
law 23196
subst 23195 23089 23148 23169 23197
subst 23192 23193 0 23194 23198
refl 23184
law 23200
subst 23191 23183 0 23199 23201
subst 23188 23189 51 23190 23202
subst 23187 23184 51 23203 23201
mp 23185 23186 23204
intro 23205
mp 23099 23182 23206
intro 23207
mp 23102 2915 23208
mp 23136 2915 16717
mp 23102 23210 23208
intro 23211
mp 23139 23209 23212
intro 23213
mp 23142 23143 23214
intro 23215
mp 23087 23088 23216
intro 23217
mp 732 23053 23218
intro 23219
mp 607 2915 5830
spec 14356 1 14357
spec 20120 5 23222
mp 186 23223 2915
mp 204 23224 2915
mp 8339 16703 23225
intro 23226
dne 23227
intro 23228
mp 707 23221 23229
intro 23230
intro 23231
gen 23232
gen 23233
mp 713 23220 23234
intro 23235
imp 594 89
all 23237
= 17284 17
imp 23239 89
all 23240
imp 23241 89
imp 23242 89
imp 1052 23243
imp 23244 89
imp 23245 89
all 23246
imp 23247 89
* 193 5
spec 584 23249 2915
spec 23248 17 23250
imp 1060 89
all 23252
imp 23253 89
spec 23252 1 2915
imp 17291 1060
* 837 1
+ 23257 5
= 23258 442
imp 23259 89
all 23260
imp 23261 89
imp 23262 89
imp 4364 23263
imp 23264 89
imp 23265 4373
all 23266
= 587 652
imp 23268 89
all 23269
imp 23270 89
imp 23271 89
imp 333 23272
imp 23273 89
imp 23274 5976
all 23275
all 23276
spec 598 112 2915
spec 23277 17 23278
spec 23267 5 23279
spec 23256 1 23280
mp 594 23281 2915
mp 342 23255 23282
intro 23283
mp 23254 2915 23284
intro 23285
gen 23286
mp 23238 23251 23287
intro 23288
dne 23289
gen 23290
gen 23291
gen 23292
mp 605 23236 23293
intro 23294
mp 593 2915 17414
intro 23296
dne 23297
mp 333 2915 23298
mp 591 2915 2915
intro 23300
intro 23301
mp 593 2915 23302
intro 23303
dne 23304
spec 267 1 2915
= 1 17427
subst 23307 587 127 2915 17435
subst 13751 587 335 17436 23308
mp 336 23306 23309
intro 23310
mp 269 2915 23311
intro 23312
gen 23313
mp 590 23305 23314
intro 23315
dne 23316
mp 339 23299 23317
intro 23318
intro 23319
gen 23320
gen 23321
gen 23322
gen 23323
mp 599 23295 23324
intro 23325
= 573 168
imp 23327 89
all 23328
imp 23329 89
imp 23330 89
imp 571 23331
imp 23332 89
imp 23333 89
all 23334
imp 23335 89
imp 583 23336
all 23337
= 7 168
imp 23339 89
all 23340
imp 23341 89
+ 1610 5
= 23343 0
imp 23344 89
all 23345
imp 23346 89
imp 23347 89
imp 23342 23348
imp 23349 89
imp 23350 89
all 23351
imp 23352 89
ind 583
+ 58 0
= 23355 0
imp 23356 89
all 23357
imp 23358 89
imp 23359 89
imp 235 23360
imp 23361 89
spec 23351 0 2915
* 193 0
+ 23364 0
= 23365 0
spec 23357 0 2915
* 6 0
+ 23368 0
= 23369 1
mul0 193
law 23371
add0 23364
law 23373
subst 23370 23364 0 23372 23374
mp 23366 23367 23375
intro 23376
mp 23359 22628 23377
intro 23378
mp 23362 23363 23379
intro 23380
mp 23353 23354 23381
+ 1007 5
= 23383 256
imp 23384 89
all 23385
imp 23386 89
imp 23387 89
imp 8188 23388
imp 23389 89
imp 23390 89
all 23391
imp 23392 89
mp 577 2915 2915
intro 23394
intro 23395
mp 579 2915 23396
intro 23397
dne 23398
+ 9851 5
= 23400 404
imp 23401 89
all 23402
imp 23403 89
imp 23404 89
imp 2765 23405
imp 23406 89
imp 23407 89
all 23408
imp 23409 89
= 6 256
imp 23411 89
= 7169 404
imp 23413 89
all 23414
imp 23415 89
+ 1007 168
= 23417 256
imp 23418 89
all 23419
imp 23420 89
imp 23421 89
imp 23416 23422
imp 23423 89
spec 23408 6 2915
imp 21041 89
imp 23426 7232
imp 14351 23427
spec 210 6 2915
spec 23428 256 23429
mp 16673 23430 2915
mp 23412 23431 2915
mp 23416 2915 23432
+ 572 6
= 23434 168
spec 23419 1 2915
+ 1004 168
= 23437 1
s 573
s 17457
= 23440 193
refl 23439
law 23442
subst 23441 573 17 2915 23443
addS 572 5
law 23445
subst 23438 23439 168 23444 23446
mp 23435 23436 23447
intro 23448
mp 23421 23433 23449
intro 23450
mp 23424 23425 23451
intro 23452
mp 23410 2915 23453
intro 23454
+ 1007 0
= 23456 256
imp 23457 89
all 23458
imp 23459 89
imp 23460 89
imp 9716 23461
imp 23462 89
spec 23408 0 2915
spec 235 112 2915
mp 9716 2915 23465
* 256 193
+ 23467 0
= 23468 168
spec 23458 193 2915
+ 17860 0
= 23471 1
+ 572 256
= 17705 1
+ 64 1
+ 64 168
= 23475 23476
= 1 404
subst 22706 6 256 2915 22934
refl 256
law 23480
subst 23478 256 6 23479 23481
+ 58 6
refl 23483
law 23484
subst 23477 6 256 23482 23485
subst 23474 23434 168 23447 23486
mulS 256 1
law 23488
add0 23467
law 23490
subst 23472 23467 23473 23489 23491
subst 23472 23473 168 23487 23492
mp 23469 23470 23493
intro 23494
mp 23460 23466 23495
intro 23496
mp 23463 23464 23497
intro 23498
mp 23410 2915 23499
intro 23500
mp 23412 23455 23501
intro 23502
dne 23503
mp 23410 2915 23504
intro 23505
gen 23506
mp 576 23399 23507
intro 23508
dne 23509
intro 23510
mp 579 2915 17596
intro 23512
dne 23513
mp 571 23511 23514
mp 23393 2915 23515
intro 23516
gen 23517
mp 582 2915 23518
intro 23519
dne 23520
intro 23521
gen 23522
mp 23338 23382 23523
gen 23524
mp 585 23326 23525
intro 23526
= 0 244
imp 23528 89
all 23529
imp 23530 89
imp 23531 89
imp 242 23532
imp 23533 89
= 0 265
imp 23535 89
all 23536
imp 23537 89
imp 23538 89
imp 262 23539
imp 23540 89
= 17 127
* 274 292
s 23543
= 169 23544
imp 23545 89
all 23546
imp 23547 89
* 1 23544
+ 23549 17
= 275 23550
imp 23551 89
all 23552
imp 23553 89
imp 23554 89
imp 23548 23555
imp 23556 89
= 3078 263
imp 23558 89
all 23559
imp 23560 89
imp 23561 191
= 300 305
imp 23563 89
all 23564
imp 23565 89
= 306 282
imp 3123 479
imp 23568 89
imp 23569 89
imp 23567 23570
imp 23571 89
imp 23572 89
all 23573
imp 23574 89
imp 23575 89
all 23576
imp 23577 89
imp 23578 89
all 23579
imp 23580 89
imp 23581 89
all 23582
imp 23583 89
imp 23566 23584
imp 23585 89
imp 23562 23586
imp 23587 89
imp 23588 502
imp 23589 89
imp 23590 89
imp 23557 23591
imp 23592 89
imp 23593 89
all 23594
imp 23595 89
imp 23596 89
all 23597
imp 23598 89
imp 23542 23599
imp 23542 89
imp 23601 191
imp 23602 89
imp 23600 23603
imp 23604 89
= 0 530
imp 23606 89
all 23607
imp 23608 89
imp 23609 89
imp 528 23610
imp 23611 89
imp 23612 89
imp 23605 23613
imp 23614 89
imp 23615 89
imp 23541 23616
imp 23617 89
imp 23618 89
all 23619
imp 23620 89
imp 23621 89
all 23622
imp 23623 89
imp 255 23624
all 23625
imp 23626 89
imp 23534 23627
imp 23628 89
imp 23629 89
imp 23534 23630
imp 23631 89
imp 23632 89
all 23633
imp 23634 89
spec 561 0 2915
* 51 0
s 23637
= 231 23638
imp 23639 89
all 23640
imp 23641 89
* 1 23638
+ 23643 0
= 0 23644
imp 23645 89
all 23646
imp 23647 89
imp 23648 89
imp 23642 23649
imp 23650 89
* 256 0
s 23652
= 169 23653
imp 23654 89
all 23655
imp 23656 89
* 1 23653
+ 23658 17
= 0 23659
imp 23660 89
all 23661
imp 23662 89
imp 23663 89
imp 23657 23664
imp 23665 89
* 522 0
s 23667
= 521 23668
imp 23669 89
all 23670
imp 23671 89
* 1 23668
+ 23673 18
= 0 23674
imp 23675 89
all 23676
imp 23677 89
imp 23678 89
imp 23672 23679
imp 23680 89
imp 23681 89
imp 2584 23682
imp 23683 89
imp 23684 89
imp 23666 23685
imp 23686 89
imp 23687 89
all 23688
imp 23689 89
imp 23690 89
all 23691
imp 23692 89
imp 255 23693
all 23694
imp 23695 89
imp 23651 23696
imp 23697 89
imp 23698 89
imp 23651 23699
imp 23700 89
spec 23633 0 2915
spec 235 23637 2915
mp 23642 2915 23703
* 0 23638
+ 23705 0
= 0 23706
spec 23646 0 2915
= 1 23706
= 23706 1
+ 0 0
= 23706 21075
= 23705 1
* 0 51
spec 49 51 2915
= 23705 48
= 23638 193
mul0 51
law 23718
refl 23638
law 23720
subst 23717 23637 0 23719 23721
refl 23705
law 23723
subst 23716 23638 51 23722 23724
subst 23713 23714 0 23715 23725
refl 23706
law 23727
subst 23712 23705 0 23726 23728
subst 23710 23711 0 8274 23729
subst 23709 23706 0 23730 23728
mp 23707 23708 23731
intro 23732
mp 23648 23704 23733
intro 23734
mp 23651 2915 23735
mp 23695 23736 20131
intro 23737
mp 23698 23736 23738
intro 23739
mp 23701 23702 23740
intro 23741
mp 23635 23636 23742
intro 23743
gen 23744
gen 23745
gen 23746
gen 23747
mp 567 23527 23748
intro 23749
imp 97 235
spec 175 0 2915
spec 23751 1 23752
mp 97 23753 6363
gen 23754
mp 236 23750 23755
intro 23756
imp 117 89
= 221 220
* 112 193
= 220 23760
imp 23761 2521
imp 1962 23762
= 23760 221
= 112 5
imp 23764 23765
imp 18097 23766
all 23767
spec 226 5 2915
spec 23768 17 23769
spec 23763 1 23770
imp 22663 820
spec 206 17 2915
spec 23772 5 23773
mp 23758 23774 2915
mp 831 23771 23775
* 112 6
= 1 23777
refl 220
law 23779
subst 23778 220 221 2915 23780
mp 23759 23776 23781
subst 7912 5 17 23782 8174
mp 37 2915 23783
intro 23784
= 23760 220
imp 23786 7276
imp 132 23787
* 127 193
= 23789 221
= 127 5
imp 23790 23791
imp 16460 23792
all 23793
spec 226 17 2915
spec 23794 5 23795
spec 23788 1 23796
mp 117 23797 2915
mp 222 23798 2915
mp 37 2915 23799
intro 23800
mp 23758 23785 23801
intro 23802
dne 23803
intro 23804
gen 23805
gen 23806
gen 23807
mp 230 23757 23808
intro 23809
= 22265 0
= 127 128
= 1 8451
refl 8382
law 23814
subst 23813 8382 112 19518 23815
subst 23812 0 1 6397 23816
subst 8772 113 17 2915 23817
intro 23818
= 23475 0
= 12431 0
imp 23821 191
spec 218 64 2915
spec 23822 1 23823
+ 8781 5
= 23825 1
= 1 22672
mulS 1 5
law 23828
refl 22265
law 23830
subst 23827 22265 23475 23829 23831
subst 23826 22265 0 2915 23832
mp 23820 23824 23833
mp 191 23819 23834
intro 23835
+ 23777 22265
+ 23777 0
= 23837 23838
+ 1 22672
= 23840 21075
= 22672 0
imp 23841 23842
+ 1 22677
= 23844 13
= 22677 5
imp 23845 23846
all 23847
spec 46 22265 2915
spec 23848 0 23849
spec 23843 23777 23850
* 127 168
+ 23852 22672
= 23853 1
* 113 6
* 11166 168
= 23856 1
* 17 6
* 112 168
= 23859 1
+ 23852 0
= 1 23861
add0 23777
law 23863
refl 23838
law 23865
subst 23862 23838 23777 23864 23866
= 1 23852
refl 23777
law 23869
subst 23868 23777 23858 2915 23870
subst 23860 23777 23838 23867 23871
* 1 168
= 23856 23873
refl 23855
law 23875
subst 23874 113 17 2915 23876
subst 23857 23858 23838 23872 23877
+ 11665 112
+ 64 23879
+ 1 23880
= 1 23856
* 16470 10733
+ 5 127
* 23884 21026
= 23885 1
+ 1 64
+ 23887 23879
+ 21299 1
+ 5 12431
= 23889 23890
spec 22 64 18543
spec 23891 23879 23892
* 1 10733
* 112 10733
+ 23894 23895
* 5 21026
* 127 21026
+ 23897 23898
= 23899 1
+ 23887 23895
+ 21299 23898
= 23902 23889
= 23898 1
+ 112 11665
spec 18969 11665 18970
+ 19367 148
* 127 51
+ 23908 146
= 23909 1
+ 112 148
+ 127 146
= 23912 128
refl 23911
law 23914
subst 23913 148 11665 19888 23915
= 23909 21609
spec 53 112 2915
refl 23907
law 23919
subst 23917 19367 112 23918 23920
subst 23910 23911 23905 23916 23921
* 127 231
+ 23908 12178
= 23923 23924
spec 21377 51 21378
spec 23925 5 23926
subst 23904 23907 23905 23922 23927
subst 23904 23905 23879 23906 23928
refl 23901
law 23930
subst 23903 23895 23879 23929 23931
+ 1 23898
= 23899 23933
= 23897 1
+ 52 64
+ 8615 8781
+ 1 8781
= 23937 23938
refl 23936
law 23940
subst 23939 52 1 8618 23941
spec 18656 5 18657
subst 23935 23936 23887 23942 23943
refl 23896
law 23945
subst 23934 23894 23887 23944 23946
subst 23900 23901 23888 23932 23947
* 23884 1
+ 59 12178
= 23949 23950
spec 79 112 18667
spec 23951 10733 23952
subst 23886 23896 23888 23948 23953
subst 23886 23888 23881 23893 23954
* 16470 6
* 23884 168
= 23957 23949
refl 23956
law 23959
subst 23958 6 10733 21059 23960
spec 18969 1 18970
subst 23874 113 16470 23962 23876
subst 23857 23956 23883 23961 23963
subst 23857 23883 23881 23955 23964
subst 23882 23855 23881 23965 23876
+ 23879 23887
+ 11711 127
+ 23968 21299
= 23969 1
+ 64 112
+ 1 23971
+ 11665 23972
+ 8781 127
+ 5 23974
+ 11711 23975
= 23976 1
+ 11665 23971
+ 1 23978
+ 11711 23974
+ 5 23980
= 23981 8
+ 11711 12431
+ 8781 20485
= 23983 23984
spec 21501 64 21502
spec 23985 112 23986
refl 23979
law 23988
subst 23982 23978 23880 23987 23989
spec 21501 1 21502
spec 20487 23971 23991
subst 23977 23979 23881 23990 23992
+ 112 23887
+ 11665 23994
+ 127 21299
+ 11711 23996
= 23997 20485
= 23996 1
+ 112 64
+ 1 24000
+ 127 8781
+ 5 24002
= 24003 8
spec 18969 64 18970
refl 24001
law 24006
subst 24004 24000 23971 24005 24007
spec 18990 64 18991
subst 23999 24001 23972 24008 24009
refl 23995
law 24011
subst 23998 23994 23972 24010 24012
+ 23968 1
+ 11711 128
= 24014 24015
+ 11667 5
+ 24017 1
= 24018 21497
all 24019
spec 23 11665 2915
spec 24020 112 24021
spec 24016 23887 24022
subst 23970 23995 23973 24013 24023
subst 23970 23973 23881 23993 24024
+ 23879 22265
+ 23968 22672
= 24027 24014
= 22672 1
= 22672 59
subst 24030 6 10733 21059 23831
subst 24029 23894 23887 23944 24031
refl 24026
law 24033
subst 24028 22265 23887 24032 24034
= 23853 23840
= 23852 1
= 23852 12178
subst 24038 6 10733 21059 23870
subst 24037 23895 23879 23929 24039
refl 23837
law 24041
subst 24036 23777 23879 24040 24042
subst 23854 24026 23967 24035 24043
subst 23854 23967 23881 24025 24044
subst 23854 23881 23855 23966 24045
subst 23854 23855 23838 23878 24046
mp 23839 23851 24047
mp 23811 23836 24048
mp 7276 2915 24049
intro 24050
gen 24051
mp 116 2915 24052
intro 24053
dne 24054
intro 24055
intro 24056
gen 24057
gen 24058
gen 24059
mp 227 23810 24060
intro 24061
+ 5 193
= 24063 0
= 193 0
imp 24064 24065
imp 217 24066
all 24067
= 21075 0
imp 24069 606
ind 217
mp 24070 24071 5830
= 9 0
nz 8
law 24074
= 520 1
+ 17 6
= 1 24077
addS 5 1
law 24079
refl 24063
law 24081
subst 24078 24063 9 24080 24082
subst 24076 24063 0 2915 24083
mp 24073 24075 24084
intro 24085
dne 24086
intro 24087
intro 24088
gen 24089
mp 24068 24072 24090
gen 24091
mp 219 24062 24092
intro 24093
spec 15696 1 15697
mp 108 24095 2915
mp 187 24096 2915
mp 186 23223 24097
mp 204 24098 2915
mp 8339 16703 24099
intro 24100
dne 24101
intro 24102
intro 24103
gen 24104
gen 24105
mp 215 24094 24106
intro 24107
spec 1955 1 2915
= 7377 1
= 1 133
refl 135
law 24112
subst 24111 135 17 2915 24113
subst 7298 17 135 24114 7300
= 7377 128
+ 51 16470
+ 112 193
+ 127 6
= 1 24119
= 24119 1
+ 112 231
+ 127 10733
= 24123 1
+ 51 113
+ 51 11166
= 24126 231
refl 24125
law 24128
subst 24127 113 16470 23962 24129
+ 127 231
+ 51 128
= 24131 24132
spec 18981 51 18982
spec 24133 1 24134
subst 24124 24125 24117 24130 24135
= 24119 128
refl 24118
law 24138
subst 24137 193 231 21089 24139
subst 24121 24122 24117 24136 24140
subst 24120 24118 24117 24141 24139
+ 19322 1
+ 18729 5
= 24144 1
+ 18729 1
= 24146 24132
spec 10737 112 10738
spec 24147 1 24148
subst 24145 24125 24117 24130 24149
= 7377 13
refl 441
law 24152
subst 24151 256 19322 19528 24153
subst 24110 24143 24117 24150 24154
subst 24110 24117 24118 24142 24155
subst 24116 193 5 21819 24156
subst 24110 135 17 24115 24157
mp 1920 24109 24158
intro 24159
mp 1957 2915 24160
intro 24161
gen 24162
mp 196 6410 24163
intro 24164
dne 24165
mp 1923 2915 24166
intro 24167
= 112 113
= 1 8382
refl 8374
law 24171
subst 24170 8374 17 21447 24172
subst 24169 0 1 6397 24173
subst 7278 25 5 2915 24174
mp 37 2915 24175
intro 24176
dne 24177
mp 1923 2915 24178
intro 24179
mp 192 24168 24180
intro 24181
dne 24182
mp 1923 2915 24183
intro 24184
gen 24185
mp 107 2915 24186
intro 24187
dne 24188
intro 24189
intro 24190
gen 24191
gen 24192
mp 211 24108 24193
intro 24194
imp 1521 7178
all 24196
imp 206 24197
all 24198
imp 97 89
imp 24200 6330
all 24201
ind 206
mp 97 2915 6363
intro 24204
dne 24205
intro 24206
gen 24207
mp 24202 24203 24208
spec 175 1 2915
spec 174 17 24210
spec 23772 1 2915
= 405 6
imp 24213 89
all 24214
imp 24215 89
imp 1071 24216
spec 175 17 2915
spec 24217 1 24218
mp 121 24219 2915
subst 5075 193 5 21819 24220
mp 1923 2915 24221
intro 24222
mp 783 24212 24223
mp 775 24211 24224
subst 22659 193 5 21819 24225
mp 6218 2915 24226
intro 24227
gen 24228
mp 196 6410 24229
intro 24230
dne 24231
mp 7178 2915 24232
intro 24233
spec 97 6 2915
subst 7237 0 1 6397 24235
mp 7178 2915 24236
intro 24237
mp 192 24234 24238
intro 24239
dne 24240
intro 24241
gen 24242
intro 24243
gen 24244
mp 24199 24209 24245
mp 207 24195 24246
intro 24247
imp 24065 89
= 6 193
imp 24250 89
all 24251
imp 24252 89
imp 24249 24253
imp 198 24254
all 24255
imp 606 89
= 0 193
imp 24258 89
all 24259
imp 24260 89
imp 24257 24261
ind 198
mp 606 2915 5829
intro 24264
dne 24265
intro 24266
mp 24262 24263 24267
= 193 193
spec 24251 1 2915
refl 193
law 24271
mp 24269 24270 24272
intro 24273
intro 24274
intro 24275
gen 24276
mp 24256 24268 24277
mp 199 24248 24278
intro 24279
spec 110 1 2915
spec 109 5 24281
subst 7912 5 1 2915 8174
mp 5194 24282 24283
mp 204 23224 24284
mp 8339 16703 24285
intro 24286
intro 24287
gen 24288
gen 24289
mp 190 24280 24290
intro 24291
nz 1
law 24293
= 24063 8372
+ 1 6
= 24296 21075
= 6 0
imp 24297 24298
+ 1 168
= 24300 13
= 168 5
imp 24301 24302
all 24303
spec 46 193 2915
spec 24304 0 24305
spec 24299 5 24306
= 24077 1
= 1 8374
refl 8372
law 24310
subst 24309 8372 5 8610 24311
subst 21025 5 8372 24312 2915
+ 17 10733
= 24314 1
+ 17 231
= 24316 21035
spec 18824 51 18825
spec 24317 1 24318
subst 24315 10735 21022 21033 24319
= 24077 25
subst 24321 193 231 21089 24082
subst 24308 19982 21022 24320 24322
subst 24308 21022 7 21064 24323
subst 24308 7 8372 24313 24324
mp 24295 24307 24325
mp 24065 24294 24326
mp 89 2915 24327
intro 24328
gen 24329
mp 179 2915 24330
intro 24331
dne 24332
intro 24333
gen 24334
mp 182 24292 24335
intro 24336
spec 22944 1 2915
+ 256 5
= 24339 193
= 1 135
refl 25
law 24342
subst 24341 25 5 2915 24343
subst 7912 5 25 24344 8174
= 24339 1
+ 51 42
s 25
= 1 4961
= 4961 1
+ 42 51
+ 5 112
+ 24352 51
= 24353 1
+ 1 21026
spec 19983 17 19985
+ 1 21044
+ 5 19511
= 24358 8
refl 24357
law 24360
subst 24359 21044 21026 21442 24361
+ 24352 1
= 24363 18822
spec 22 17 18543
spec 24364 51 24365
subst 24354 24357 24355 24362 24366
subst 24354 24355 24347 24356 24367
s 42
= 1 24353
+ 42 0
s 24371
+ 24352 0
s 24373
= 24374 193
add0 42
law 24376
refl 24372
law 24378
subst 24375 24371 42 24377 24379
addS 42 0
law 24381
subst 24354 24372 24369 24380 24382
refl 24351
law 24384
subst 24370 24351 24369 24383 24385
= 4961 193
spec 16471 1 16472
refl 24348
law 24389
subst 24387 25 42 24388 24390
subst 24350 24369 24351 24386 24391
subst 24350 24351 24347 24368 24392
subst 24349 24348 24347 24393 24390
+ 19322 5
= 24395 1
+ 51 135
= 24397 231
refl 21035
law 24399
subst 24398 25 42 24388 24400
= 24143 24125
spec 10737 17 10738
spec 24402 1 24403
subst 24396 21035 24347 24401 24404
= 24339 13
refl 169
law 24407
subst 24406 168 21026 21457 24408
subst 24346 21034 24347 24405 24409
subst 24346 24347 24348 24394 24410
subst 24340 25 5 24345 24411
mp 170 24338 24412
intro 24413
mp 22946 2915 24414
intro 24415
gen 24416
mp 107 2915 24417
intro 24418
dne 24419
intro 24420
gen 24421
gen 24422
mp 176 24337 24423
intro 24424
spec 130 1 2915
+ 113 5
= 24427 18
= 11167 113
= 11166 112
imp 24429 24430
= 16166 8
= 16165 5
imp 24432 24433
all 24434
spec 40 113 2915
spec 24435 17 24436
spec 24431 5 24437
+ 11166 17
= 24439 1
+ 1 24352
+ 133 5
= 1 24442
= 24442 1
+ 17 127
+ 24445 5
= 24446 1
+ 5 16470
spec 32 112 18840
+ 17 11166
= 24450 25
refl 18822
law 24452
subst 24451 113 16470 23962 24453
+ 24445 1
+ 17 128
= 24455 24456
spec 18502 112 18503
spec 24457 1 24458
subst 24447 18822 24448 24454 24459
subst 24447 24448 24441 24449 24460
= 24442 13
spec 18969 5 18970
refl 159
law 24464
subst 24462 135 24352 24463 24465
subst 24444 24363 24441 24461 24466
subst 24443 159 24441 24467 24465
+ 16470 5
+ 23884 17
= 24470 1
+ 1 135
+ 5 133
= 24473 8
refl 24472
law 24475
subst 24474 135 24352 24463 24476
+ 23884 1
= 24478 18989
spec 22 112 18543
spec 24479 5 24480
subst 24471 24472 24441 24477 24481
= 24439 42
refl 24427
law 24484
subst 24483 113 16470 23962 24485
subst 24440 24469 24441 24482 24486
subst 24440 24441 159 24468 24487
subst 24440 159 18 2915 24488
mp 24428 24438 24489
mp 114 24426 24490
intro 24491
mp 132 2915 24492
intro 24493
gen 24494
mp 162 2915 24495
intro 24496
dne 24497
intro 24498
gen 24499
gen 24500
gen 24501
mp 167 24425 24502
intro 24503
+ 12167 1
= 24505 146
imp 24506 89
all 24507
imp 24508 89
+ 12169 1
= 24510 12167
imp 24511 89
all 24512
imp 24513 89
+ 11665 12178
+ 12167 24515
= 24516 146
spec 24512 24515 2915
+ 11711 64
+ 12169 24519
= 24520 8815
= 1 18400
refl 916
law 24523
subst 24522 916 127 2915 24524
subst 13702 127 916 24525 13841
* 18400 5
+ 11711 24527
+ 12169 24528
* 18400 1
= 24529 24530
= 1 11166
refl 113
law 24533
subst 24532 113 17 2915 24534
subst 7298 17 113 24535 7300
= 24529 1
+ 11665 11667
+ 12207 24538
+ 64 24539
* 916 113
* 18400 11166
= 1 24542
= 24542 1
+ 5 263
* 24545 16470
+ 17 442
* 24547 23884
= 24548 1
+ 64 11665
+ 12207 11667
+ 24550 24551
+ 8781 11711
+ 9556 11684
+ 24553 24554
= 24555 1
+ 11665 24551
+ 64 24557
+ 11711 24554
+ 8781 24559
= 24560 12431
+ 11711 18474
+ 9556 20485
= 24562 24563
spec 21501 12207 21502
spec 24564 11667 24565
refl 24558
law 24567
subst 24561 24557 24539 24566 24568
+ 24553 1
= 24570 23984
spec 13344 11665 13345
spec 24571 24551 24572
subst 24556 24558 24540 24569 24573
* 5 16470
* 263 16470
+ 24575 24576
* 17 23884
* 442 23884
+ 24578 24579
= 24580 1
+ 24550 24576
+ 24553 24579
= 24583 24570
= 24579 1
+ 12215 12167
+ 9564 12169
= 24587 1
+ 12207 12167
+ 9556 12169
= 24590 18474
refl 24589
law 24592
subst 24591 12167 11667 12172 24593
+ 1 12169
= 24587 24595
refl 24586
law 24597
subst 24596 12215 12207 12220 24598
subst 24588 24589 24551 24594 24599
* 442 8
+ 9564 8764
= 24601 24602
spec 12295 1 12296
spec 24603 112 24604
subst 24585 24586 24551 24600 24605
refl 24582
law 24607
subst 24584 24576 24551 24606 24608
+ 1 24579
= 24580 24610
= 24578 1
+ 59 11665
+ 69 11711
= 24614 21321
refl 24613
law 24616
subst 24615 59 64 12445 24617
spec 72 112 12865
subst 24612 24613 24550 24618 24619
refl 24577
law 24621
subst 24611 24575 24550 24620 24622
subst 24581 24582 24552 24609 24623
* 24547 1
+ 70 8764
= 24625 24626
spec 12479 263 12480
spec 24627 16470 24628
subst 24549 24577 24552 24624 24629
subst 24549 24552 24540 24574 24630
* 24545 113
* 24547 11166
= 24633 24625
refl 24632
law 24635
subst 24634 113 16470 23962 24636
* 1 11166
= 24542 24638
spec 10838 5 10839
refl 24541
law 24641
subst 24639 916 24545 24640 24642
subst 24544 24632 24546 24637 24643
subst 24544 24546 24540 24631 24644
subst 24543 24541 24540 24645 24642
+ 12207 11665
+ 64 24647
+ 11667 24648
+ 9556 11711
+ 8781 24650
+ 11684 24651
= 24652 1
+ 11667 24647
+ 64 24654
+ 11684 24650
+ 8781 24656
= 24657 12431
= 24656 1
+ 11667 11665
+ 12207 24660
+ 11684 11711
+ 9556 24662
= 24663 18474
+ 11684 1
+ 1 11684
= 24665 24666
spec 15 11667 2915
spec 24667 11665 24668
refl 24661
law 24670
subst 24664 24660 24538 24669 24671
+ 11684 18474
+ 9556 24665
= 24673 24674
+ 11705 8
+ 11705 1
+ 5 24677
= 24676 24678
all 24679
spec 34 11667 2915
spec 24680 12207 24681
spec 24675 11665 24682
subst 24659 24661 24539 24672 24683
refl 24655
law 24685
subst 24658 24654 24539 24684 24686
+ 11684 12431
+ 8781 24665
= 24688 24689
spec 24680 64 24681
spec 24690 24647 24691
subst 24653 24655 24540 24687 24692
* 916 1
+ 11665 24694
+ 11667 24695
+ 11684 24528
= 24697 24665
= 24528 1
+ 64 12207
+ 11665 24700
+ 8781 9556
+ 11711 24702
= 24703 1
+ 11665 12207
+ 64 24705
+ 11711 9556
+ 8781 24707
= 24708 12431
spec 21322 12207 21323
refl 24706
law 24711
subst 24709 24705 24647 24710 24712
spec 23985 12207 23986
subst 24704 24706 24648 24713 24714
= 24528 20485
= 24527 1
* 24545 1
* 24547 5
= 24719 1
+ 59 12215
+ 69 9564
= 24722 1
+ 64 12215
+ 8781 9564
= 24725 12431
refl 24724
law 24727
subst 24726 12215 12207 12220 24728
= 24722 12879
refl 24721
law 24731
subst 24730 59 64 12445 24732
subst 24723 24724 24700 24729 24733
spec 24627 1 24628
subst 24720 24721 24700 24734 24735
= 24527 64
refl 24694
law 24738
subst 24737 916 24545 24640 24739
subst 24717 24718 24700 24736 24740
refl 24695
law 24742
subst 24716 24694 24700 24741 24743
subst 24699 24701 24648 24715 24744
refl 24696
law 24746
subst 24698 24695 24648 24745 24747
+ 1 24528
= 24529 24749
+ 12167 24695
refl 24751
law 24752
subst 24750 12167 11667 12172 24753
subst 24537 24696 24649 24748 24754
subst 24537 24649 24540 24693 24755
subst 24537 24540 24541 24646 24756
subst 24531 113 17 24536 24757
subst 24521 916 127 24526 24758
mp 24517 24518 24759
intro 24760
mp 24514 2915 24761
intro 24762
gen 24763
mp 116 2915 24764
intro 24765
dne 24766
mp 24509 2915 24767
intro 24768
gen 24769
mp 131 2915 24770
intro 24771
dne 24772
intro 24773
intro 24774
gen 24775
gen 24776
gen 24777
gen 24778
mp 158 24504 24779
intro 24780
+ 1251 1
= 24782 133
imp 24783 89
all 24784
imp 24785 89
+ 6817 1
= 24787 1251
imp 24788 89
all 24789
imp 24790 89
+ 1251 8
= 24792 133
spec 24789 8 2915
+ 6817 18
= 24795 16470
+ 18400 1
= 24795 24797
= 24795 1
+ 112 263
+ 5 24800
+ 1 24801
+ 916 113
+ 18400 11166
= 1 24804
= 24804 1
+ 24545 16470
+ 24547 23884
= 24808 1
+ 1 24800
+ 5 24810
spec 32 24800 18840
+ 263 16470
+ 5 24813
+ 442 23884
+ 17 24815
= 24816 25
= 24815 1
+ 1 1251
+ 5 6817
= 24820 8
spec 10838 112 10839
refl 24819
law 24823
subst 24821 1251 24800 24822 24824
+ 442 8
+ 5 1318
= 24826 24827
spec 10699 1 10700
spec 24828 112 24829
subst 24818 24819 24810 24825 24830
refl 24814
law 24832
subst 24817 24813 24810 24831 24833
+ 24547 1
+ 17 1318
= 24835 24836
spec 18502 263 18503
spec 24837 16470 24838
subst 24809 24814 24811 24834 24839
subst 24809 24811 24802 24812 24840
+ 24545 113
+ 24547 11166
= 24843 24835
refl 24842
law 24845
subst 24844 113 16470 23962 24846
+ 1 11166
= 24804 24848
refl 24803
law 24850
subst 24849 916 24545 24640 24851
subst 24806 24842 24807 24847 24852
subst 24806 24807 24802 24841 24853
subst 24805 24803 24802 24854 24851
+ 24800 13
+ 127 442
+ 24857 18552
= 24858 1
+ 1 24545
+ 112 24860
+ 5 24547
+ 127 24862
= 24863 1
+ 112 24545
+ 1 24865
+ 127 24547
+ 5 24867
= 24868 8
+ 127 25
= 24870 24456
spec 18981 5 18982
spec 24871 263 24872
refl 24866
law 24874
subst 24869 24865 24801 24873 24875
spec 18990 24545 18991
subst 24864 24866 24802 24876 24877
+ 263 13
+ 112 24879
+ 442 18552
+ 127 24881
= 24882 128
= 24881 1
+ 1 916
+ 5 18400
= 24886 8
refl 24885
law 24888
subst 24887 916 24545 24640 24889
spec 24828 5 24829
subst 24884 24885 24860 24890 24891
refl 24880
law 24893
subst 24883 24879 24860 24892 24894
+ 24857 1
+ 127 1318
= 24896 24897
+ 916 1
= 24899 18978
all 24900
spec 23 112 2915
spec 24901 263 24902
spec 24898 13 24903
subst 24859 24880 24861 24895 24904
subst 24859 24861 24802 24878 24905
+ 24800 8
+ 24857 18
= 24908 24896
refl 24907
law 24910
subst 24909 8 13 18782 24911
+ 1 18
= 24795 24913
refl 24792
law 24915
subst 24914 1251 24800 24822 24916
subst 24799 24907 24856 24912 24917
subst 24799 24856 24802 24906 24918
subst 24799 24802 24803 24855 24919
subst 24798 113 17 24536 24920
subst 24796 916 127 24526 24921
mp 24793 24794 24922
intro 24923
mp 24791 2915 24924
intro 24925
gen 24926
mp 116 2915 24927
intro 24928
dne 24929
mp 24786 2915 24930
intro 24931
gen 24932
mp 131 2915 24933
intro 24934
dne 24935
intro 24936
intro 24937
gen 24938
gen 24939
gen 24940
gen 24941
mp 145 24781 24942
intro 24943
= 11168 17
spec 22857 8 2915
+ 263 18
= 24947 1
= 24947 13
= 1 16165
subst 24950 11166 112 2915 16294
subst 6718 112 11166 24951 6720
+ 1 23884
+ 16165 5
= 1 24954
= 24954 1
+ 16467 5
= 24957 1
+ 5 13817
spec 32 127 18840
+ 17 916
= 24961 25
spec 13324 1 13325
refl 18989
law 24964
subst 24962 128 13817 24963 24965
+ 16467 1
+ 17 300
= 24967 24968
spec 18502 127 18503
spec 24969 1 24970
subst 24958 18989 24959 24966 24971
subst 24958 24959 24953 24960 24972
= 24954 13
spec 13324 5 13325
refl 11167
law 24976
subst 24974 11166 23884 24975 24977
subst 24956 24478 24953 24973 24978
subst 24955 11167 24953 24979 24977
+ 127 13
+ 263 18552
= 24982 1
+ 5 16165
= 24984 8
refl 24848
law 24986
subst 24985 11166 23884 24975 24987
all 24828
spec 34 127 2915
spec 24989 1 24990
spec 18980 5 24991
subst 24983 24848 24953 24988 24992
= 24947 300
refl 11168
law 24995
subst 24994 8 13 18782 24996
subst 24948 24981 24953 24993 24997
subst 24948 24953 11167 24980 24998
subst 24949 11166 112 24952 24999
subst 24948 113 17 24536 25000
mp 24945 24946 25001
intro 25002
mp 22859 2915 25003
intro 25004
gen 25005
mp 116 2915 25006
intro 25007
dne 25008
mp 18097 2915 25009
intro 25010
gen 25011
mp 116 2915 25012
intro 25013
dne 25014
intro 25015
intro 25016
gen 25017
gen 25018
gen 25019
mp 126 24944 25020
intro 25021
= 8372 1
spec 106 0 2915
= 8374 1
subst 25025 5 1 2915 8610
mp 25023 25024 25026
intro 25027
intro 25028
gen 25029
gen 25030
mp 111 25022 25031
intro 25032
= 21070 193
spec 100 51 2915
= 1 6
subst 25036 193 231 21089 24272
subst 21074 231 193 25037 21072
mp 25034 25035 25038
intro 25039
gen 25040
mp 103 25033 25041
intro 25042
spec 95 1 2915
spec 3 1 2915
mp 3 25044 25045
intro 25046
gen 25047
mp 98 25043 25048
intro 25049
= 21075 1
spec 90 0 2915
mp 25051 25052 21079
intro 25053
gen 25054
mp 93 25050 25055
intro 25056
* 69 193
* 17 221
= 25058 25059
imp 84 25060
all 25061
* 1 0
* 5 25063
= 681 25064
ind 84
* 69 0
= 25067 1
* 5 0
* 17 0
= 25070 70
= 1 25069
mul0 1
law 25073
refl 25063
law 25075
subst 25072 25063 0 25074 25076
refl 25069
law 25078
subst 25071 0 25063 25077 25079
= 1 25070
mul0 5
law 25082
subst 25081 25069 0 25083 25079
subst 6357 25069 25064 25080 25084
mul0 59
law 25086
subst 25068 0 25064 25085 25087
mp 25065 25066 25088
* 805 6
= 25090 1
+ 82 69
* 805 5
+ 25093 805
= 25094 1
+ 83 69
+ 21742 805
= 25097 1
+ 59 5
* 17 25099
+ 69 17
* 112 25101
= 25102 749
= 1 23858
mulS 5 1
law 25105
refl 221
law 25107
subst 25104 221 25099 25106 25108
refl 25100
law 25110
subst 25103 25099 221 25109 25111
= 1 25102
+ 69 1
* 112 25114
+ 21742 749
= 25115 25116
spec 19381 59 19382
spec 25117 5 25118
subst 25113 25100 25096 25119 25111
subst 25098 25100 25059 25112 25120
= 25094 20831
refl 25092
law 25123
subst 25122 82 83 2915 25124
subst 25095 25096 25059 25121 25125
mulS 69 1
law 25127
subst 25091 25092 25059 25126 25128
intro 25129
gen 25130
mp 25062 25089 25131
gen 25132
gen 25133
mp 87 25057 25134
intro 25135
* 4419 5
= 25137 1
* 1 18
* 5 4419
= 25140 1
+ 12442 64
+ 11665 8781
= 25143 1
+ 70 64
+ 148 8781
+ 148 1
= 25146 25147
spec 66 1 2915
spec 65 5 25149
refl 25145
law 25151
subst 25148 64 59 25150 25152
= 25143 23938
spec 65 17 25149
refl 25142
law 25156
subst 25154 12442 70 25155 25157
subst 25144 25145 77 25153 25158
* 5 113
+ 11665 59
= 25160 25161
spec 73 17 18642
spec 25162 5 25163
subst 25141 25142 77 25159 25164
* 4419 1
* 1 4419
= 25166 25167
spec 66 18 2915
spec 25168 1 25169
subst 25138 25139 77 25165 25170
gen 25171
gen 25172
gen 25173
mp 81 25136 25174
intro 25175
* 17 24063
+ 69 220
= 25177 25178
imp 72 25179
all 25180
* 5 21075
+ 59 25069
= 25182 25183
ind 72
* 17 8372
= 25186 1
= 69 1
+ 59 0
+ 69 0
= 25190 25114
refl 25189
law 25192
subst 25191 0 25069 25084 25193
= 1 25190
add0 59
law 25196
subst 25195 25189 59 25197 25193
subst 25188 25189 25183 25194 25198
= 25186 70
refl 25182
law 25201
subst 25200 21075 1 21079 25202
subst 25187 59 25183 25199 25203
mp 25184 25185 25204
* 112 24077
= 25206 1
* 17 9
* 112 520
= 25209 1
+ 68 17
* 112 18
+ 25212 112
= 25213 1
+ 71 17
+ 805 148
+ 25216 112
= 25217 1
+ 70 17
+ 69 25219
+ 148 112
+ 805 25221
+ 805 1
= 25222 25223
mulS 17 1
law 25225
subst 23778 220 25219 25226 23780
refl 25220
law 25228
subst 25224 25219 220 25227 25229
+ 25216 1
+ 805 25147
= 25231 25232
+ 13518 5
+ 25234 1
+ 13518 8
= 25235 25236
all 25237
spec 23 69 2915
spec 25238 70 25239
spec 25233 17 25240
subst 25218 25220 25178 25230 25241
= 25213 16470
refl 25211
law 25244
subst 25243 68 71 2915 25245
subst 25214 25215 25178 25242 25246
mulS 17 8
law 25248
subst 25210 25211 25178 25247 25249
= 25206 749
refl 25177
law 25252
subst 25251 24063 9 24080 25253
subst 25207 25208 25178 25250 25254
intro 25255
gen 25256
mp 25181 25205 25257
gen 25258
gen 25259
mp 75 25176 25260
intro 25261
= 221 23249
imp 65 25263
all 25264
= 25063 48
ind 65
= 25069 1
* 0 5
= 1 25269
spec 49 1 2915
refl 48
law 25272
subst 25270 48 0 25271 25273
subst 25268 0 48 25274 25074
mp 25266 25267 25275
= 23858 1
= 25101 1
+ 64 5
= 1 15712
spec 62 1 2915
spec 61 5 25281
refl 23249
law 25283
subst 25280 23249 25279 25282 25284
= 25101 42
refl 25099
law 25287
subst 25286 59 64 2915 25288
subst 25278 25279 23249 25285 25289
subst 25277 25099 23249 25290 25106
intro 25291
gen 25292
mp 25265 25276 25293
gen 25294
mp 67 25262 25295
intro 25296
* 6 193
+ 221 193
= 25298 25299
imp 61 25300
all 25301
+ 25063 0
= 23364 25303
ind 61
= 23368 1
+ 25069 0
= 1 25307
add0 25063
law 25309
refl 25303
law 25311
subst 25308 25303 25063 25310 25312
subst 6357 25063 25303 25313 25077
subst 25306 0 25303 25314 23372
mp 25304 25305 25315
* 168 6
= 25317 1
+ 343 168
= 25319 1
+ 60 6
+ 69 5
+ 25322 168
= 25323 1
+ 60 5
s 25325
+ 25322 17
s 25327
= 25328 1
+ 25099 1
s 25330
+ 25101 5
s 25332
= 25333 1
+ 25099 193
+ 25101 6
= 25336 24296
refl 25335
law 25338
subst 25337 25099 221 25109 25339
= 1 25336
addS 25099 1
law 25342
subst 25341 25335 25331 25343 25339
subst 25334 25335 25299 25340 25344
= 25328 193
+ 25322 1
+ 25114 5
= 25347 25348
+ 899 1
+ 25223 5
= 25350 25351
all 25352
spec 29 59 2915
spec 25353 1 25354
spec 25349 5 25355
refl 25326
law 25357
subst 25346 25325 25330 25356 25358
subst 25329 25331 25299 25345 25359
addS 60 5
law 25361
subst 25324 25326 25299 25360 25362
= 25319 24300
subst 25364 58 60 2915 23485
subst 25320 25321 25299 25363 25365
mulS 6 1
law 25367
subst 25318 23483 25299 25366 25368
intro 25369
gen 25370
mp 25302 25316 25371
gen 25372
mp 63 25297 25373
intro 25374
* 51 193
= 25376 193
imp 56 25377
all 25378
= 23637 0
ind 56
mp 25380 25381 23719
* 51 6
= 25383 1
+ 55 51
+ 237 51
= 25386 1
+ 55 0
s 25388
+ 237 0
s 25390
= 25391 1
s 55
= 238 193
refl 25393
law 25395
subst 25394 55 1 2915 25396
= 25391 193
add0 55
law 25399
refl 25389
law 25401
subst 25398 25388 55 25400 25402
subst 25392 25393 193 25397 25403
addS 55 0
law 25405
subst 25387 25389 193 25404 25406
mulS 51 1
law 25408
subst 25384 25385 193 25407 25409
intro 25410
gen 25411
mp 25379 25382 25412
mp 57 25375 25413
intro 25414
= 8615 1
+ 25063 1
+ 25069 5
= 25418 1
= 25418 13
refl 25417
law 25421
subst 25420 25063 0 25074 25422
subst 25419 2 1 25045 25423
mulS 1 0
law 25425
subst 25416 25417 1 25424 25426
gen 25427
mp 54 25415 25428
intro 25429
* 0 193
= 25431 0
imp 49 25432
all 25433
* 0 0
= 25435 0
ind 49
mul0 0
law 25438
mp 25436 25437 25439
* 0 6
= 25441 1
+ 48 0
+ 25269 0
= 25444 1
add0 48
law 25446
subst 25445 48 0 2915 25447
mulS 0 1
law 25449
subst 25442 25443 0 25448 25450
intro 25451
gen 25452
mp 25434 25440 25453
mp 50 25430 25454
intro 25455
= 113 25
imp 25457 7276
= 128 8
imp 25459 23791
all 25460
spec 40 17 2915
spec 25461 5 25462
spec 25458 1 25463
= 135 1
= 24352 1
spec 14 5 21071
subst 25466 13 8 25467 2915
subst 25465 42 8 25468 24388
mp 36 25464 25469
intro 25470
gen 25471
gen 25472
gen 25473
mp 47 25456 25474
intro 25475
+ 17 193
= 25477 24063
imp 25478 37
imp 38 25479
all 25480
= 8372 21075
imp 25482 104
ind 38
subst 25025 21075 1 21079 2915
subst 8022 8372 1 25485 24312
intro 25486
mp 25483 25484 25487
= 24348 9
inj 25 8
law 25490
+ 112 6
= 25492 1
subst 25493 24063 9 24080 2915
= 1 25492
addS 17 1
law 25496
refl 25477
law 25498
subst 25495 25477 24348 25497 25499
subst 24350 25477 9 25494 25500
mp 25489 25491 25501
mp 36 2915 25502
intro 25503
intro 25504
gen 25505
mp 25481 25488 25506
gen 25507
gen 25508
mp 41 25476 25509
intro 25510
+ 112 18
= 25512 1
+ 4419 5
= 25514 1
+ 18552 1
+ 17 112
+ 25517 1
= 25518 19241
spec 18502 17 18503
spec 25519 1 25520
= 25514 13
spec 16471 5 16472
refl 19
law 25524
subst 25522 18 18552 25523 25525
subst 25515 25516 31 25521 25526
= 1 25514
+ 4419 1
= 25529 19240
spec 11170 5 11171
spec 25530 1 25531
subst 25528 19 20 25532 25525
subst 25513 19 31 25527 25533
gen 25534
gen 25535
gen 25536
mp 35 25511 25537
intro 25538
+ 17 13
+ 135 17
= 1 25541
spec 11170 1 11171
spec 18501 5 25543
refl 26
law 25545
subst 25542 26 25540 25544 25546
= 25512 113
refl 20
law 25549
subst 25548 8 13 18782 25550
subst 25513 25540 26 25547 25551
subst 25515 20 26 25552 25532
gen 25553
gen 25554
gen 25555
mp 30 25539 25556
intro 25557
+ 18 193
+ 17 24063
= 25559 25560
imp 21 25561
all 25562
+ 8 0
+ 5 21075
= 25564 25565
ind 21
+ 18 0
= 25568 1
= 18 25
= 1 8372
refl 21075
law 25572
subst 25571 21075 1 21079 25573
subst 25570 1 21075 25574 8200
add0 8
law 25576
subst 25569 8 25565 25575 25577
mp 25566 25567 25578
+ 4419 6
= 25580 1
s 19
s 25514
= 25583 1
s 20
s 25512
= 25586 1
+ 17 9
+ 112 520
= 25589 113
refl 25588
law 25591
subst 25590 9 24063 24083 25592
= 1 25589
addS 17 8
law 25595
subst 25594 25588 25585 25596 25592
subst 25587 25588 25560 25593 25597
= 25583 193
refl 25582
law 25600
subst 25599 19 20 2915 25601
subst 25584 25585 25560 25598 25602
addS 18 1
law 25604
subst 25581 25582 25560 25603 25605
intro 25606
gen 25607
mp 25563 25579 25608
gen 25609
gen 25610
mp 24 25558 25611
intro 25612
= 24063 21017
imp 14 25614
all 25615
= 21075 2
ind 14
= 1 14751
refl 2
law 25620
subst 25619 2 1 25045 25621
subst 25023 1 2 25622 21079
mp 25617 25618 25623
s 13
= 1 21020
spec 11 1 2915
spec 10 5 25627
subst 25626 21017 25625 25628 21091
= 520 193
refl 9
law 25631
subst 25630 8 13 2915 25632
subst 24076 25625 21017 25629 25633
subst 24308 9 21017 25634 24080
intro 25635
gen 25636
mp 25616 25624 25637
gen 25638
mp 16 25613 25639
intro 25640
+ 6 193
s 24063
= 25642 25643
imp 10 25644
all 25645
+ 193 0
= 25647 21076
ind 10
+ 6 0
= 25650 1
subst 24250 1 21075 25574 24272
add0 193
law 25653
subst 25651 193 21076 25652 25654
mp 25648 25649 25655
+ 168 6
= 25657 1
s 7
s 21023
= 25660 1
s 9
s 520
= 25663 193
refl 25662
law 25665
subst 25664 9 24063 24083 25666
= 25660 193
refl 25659
law 25669
subst 25668 7 9 2915 25670
subst 25661 25662 25643 25667 25671
addS 6 1
law 25673
subst 25658 25659 25643 25672 25674
intro 25675
gen 25676
mp 25646 25656 25677
gen 25678
mp 12 25641 25679
intro 25680
+ 0 193
= 25682 193
imp 3 25683
all 25684
= 23711 0
ind 3
mp 25686 25687 8274
+ 0 6
= 25689 1
s 2
s 14751
= 25692 193
refl 25691
law 25694
subst 25693 2 1 2915 25695
addS 0 1
law 25697
subst 25690 25691 193 25696 25698
intro 25699
gen 25700
mp 25685 25688 25701
mp 4 25681 25702"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 12
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 12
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
noncomputable def part8 := take Peanis.Theory.pa part7.rest 8
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 1
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 1
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 8
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 1
theorem result12 : part12.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part12.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 12 result1
    (link Peanis.Theory.pa target part1.rest 12 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 8 result8
    (link Peanis.Theory.pa target part8.rest 1 result9
    (link Peanis.Theory.pa target part9.rest 1 result10
    (link Peanis.Theory.pa target part10.rest 8 result11
    (link Peanis.Theory.pa target part11.rest 1 result12 bodyOk)))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n8) + n9) = n4) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → (((((((n8 = n3) → ((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n8) * n1))) → False)) → False) → (((∀ n13 : Nat, ((n0 = ((n13 * (Nat.succ ((Nat.succ n8) * n1))) + n11)) → False)) → False) → False)) → False) → ((((((((∀ n13 : Nat, ((((Nat.succ n2) + n13) = n8) → False)) → False) → (n12 = 0)) → ((((∀ n13 : Nat, (((n8 + n13) = n2) → False)) → False) → ((∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((((n8 + n13) = n2) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n19) + n21) = n2) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, ((((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))) → False)) → False) → False)) → False))))) → (((((∀ n19 : Nat, ((((Nat.succ n14) + n19) = (Nat.succ ((Nat.succ n2) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ n2) * n18))) + n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n19) + n21) = n8) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, ((((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))) → False)) → False) → False)) → False))))) → (((((∀ n19 : Nat, ((((Nat.succ n15) + n19) = (Nat.succ ((Nat.succ n8) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ n8) * n18))) + n15)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n19) + n21) = n13) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, ((((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))) → False)) → False) → False)) → False))))) → (((((∀ n19 : Nat, ((((Nat.succ n16) + n19) = (Nat.succ ((Nat.succ n13) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ n13) * n18))) + n16)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n15 * n16) * n12) = n14) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n10 = (n11 * n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → ((((n8 = n3) → False) → (n10 = 0)) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ (n9 + n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 + n10))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)))) ∧ (((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)))) ∧ (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n8) + n9) = n4)) → (∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) ∧ ((((n8 = n3) → (∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n8) * n1)))) ∧ (∃ n13 : Nat, (n0 = ((n13 * (Nat.succ ((Nat.succ n8) * n1))) + n11)))) ∧ ((((∃ n13 : Nat, (((Nat.succ n2) + n13) = n8)) → (n12 = 0)) ∧ ((∃ n13 : Nat, ((n8 + n13) = n2)) → (∃ n13 : Nat, (∃ n14 : Nat, (∃ n15 : Nat, (∃ n16 : Nat, (((n8 + n13) = n2) ∧ ((∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))))) ∧ ((∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n19) + n21) = n2)) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)))) → ((∃ n21 : Nat, (((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))))))))) ∧ ((∃ n19 : Nat, (((Nat.succ n14) + n19) = (Nat.succ ((Nat.succ n2) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ n2) * n18))) + n14)))))))) ∧ ((∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))))) ∧ ((∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n19) + n21) = n8)) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)))) → ((∃ n21 : Nat, (((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))))))))) ∧ ((∃ n19 : Nat, (((Nat.succ n15) + n19) = (Nat.succ ((Nat.succ n8) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ n8) * n18))) + n15)))))))) ∧ ((∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))))) ∧ ((∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n19) + n21) = n13)) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)))) → ((∃ n21 : Nat, (((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))))))))) ∧ ((∃ n19 : Nat, (((Nat.succ n16) + n19) = (Nat.succ ((Nat.succ n13) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ n13) * n18))) + n16)))))))) ∧ (((n15 * n16) * n12) = n14))))))))))) ∧ (n10 = (n11 * n12))))))) ∧ (((n8 = n3) → False) → (n10 = 0))) ∧ ((∃ n11 : Nat, (((Nat.succ (n9 + n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 + n10))))))))))))))))))))) :=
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
