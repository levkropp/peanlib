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
v n2
+ 0 1
v n4
= 2 3
v n5
s 5
v n0
+ 6 7
= 8 3
bot
imp 9 10
all 11
imp 12 10
v n1
z
= 14 15
imp 13 16
+ 3 7
= 18 5
imp 19 10
all 20
imp 21 10
v n7
+ 23 0
v n8
= 24 25
s 15
s 27
+ 28 7
* 27 14
s 30
= 29 31
imp 32 10
all 33
imp 34 10
* 7 31
+ 36 27
= 1 37
imp 38 10
all 39
imp 40 10
imp 41 10
imp 35 42
imp 43 10
s 1
+ 45 7
v n13
= 46 47
imp 48 10
all 49
imp 50 10
s 14
+ 52 7
* 45 0
s 54
= 53 55
imp 56 10
all 57
imp 58 10
* 7 55
+ 60 14
= 3 61
imp 62 10
all 63
imp 64 10
imp 65 10
imp 59 66
imp 67 10
* 45 14
s 69
+ 70 7
s 45
* 72 0
s 73
= 71 74
imp 75 10
all 76
imp 77 10
* 7 74
+ 79 69
= 3 80
imp 81 10
all 82
imp 83 10
imp 84 10
imp 78 85
imp 86 10
imp 68 87
imp 51 88
all 89
all 90
v n11
s 92
* 93 14
s 94
= 8 95
imp 96 10
all 97
imp 98 10
* 7 95
+ 100 5
= 1 101
imp 102 10
all 103
imp 104 10
imp 105 10
imp 99 106
imp 107 10
imp 108 10
imp 91 109
imp 110 10
imp 111 10
imp 44 112
imp 113 10
imp 114 10
all 115
imp 116 10
imp 117 10
all 118
imp 119 10
v n12
= 46 121
imp 122 10
all 123
imp 124 10
imp 125 88
all 126
all 127
s 3
+ 129 7
v n10
s 131
* 132 14
s 133
= 130 134
imp 135 10
all 136
imp 137 10
* 7 134
+ 139 3
= 1 140
imp 141 10
all 142
imp 143 10
imp 144 10
imp 138 145
imp 146 10
imp 147 10
imp 128 148
imp 149 10
imp 150 10
imp 44 151
imp 152 10
imp 153 10
all 154
imp 155 10
imp 156 10
all 157
imp 158 10
= 46 25
imp 160 10
all 161
imp 162 10
imp 163 88
all 164
all 165
s 0
+ 167 7
v n6
s 169
* 170 14
s 171
= 168 172
imp 173 10
all 174
imp 175 10
* 7 172
+ 177 0
= 1 178
imp 179 10
all 180
imp 181 10
imp 182 10
imp 176 183
imp 184 10
imp 185 10
imp 166 186
imp 187 10
imp 188 10
imp 44 189
imp 190 10
imp 191 10
all 192
imp 193 10
imp 194 10
all 195
imp 196 10
* 14 7
* 198 5
= 199 1
imp 200 10
imp 197 201
imp 202 10
imp 203 10
imp 159 204
imp 205 10
imp 206 10
imp 120 207
imp 208 10
imp 209 10
imp 26 210
imp 211 10
imp 212 10
all 213
imp 214 10
imp 215 10
all 216
imp 217 10
imp 218 10
all 219
imp 220 10
imp 221 10
all 222
imp 223 10
imp 22 224
imp 225 10
imp 17 226
imp 227 10
s 6
+ 229 7
= 230 3
imp 231 10
all 232
imp 233 10
= 7 15
imp 234 235
= 18 6
imp 237 10
all 238
imp 239 10
s 25
= 24 241
s 47
= 46 243
imp 244 10
all 245
imp 246 10
imp 247 88
all 248
all 249
s 93
* 251 14
s 252
= 8 253
imp 254 10
all 255
imp 256 10
* 7 253
+ 258 5
= 1 259
imp 260 10
all 261
imp 262 10
imp 263 10
imp 257 264
imp 265 10
imp 266 10
imp 250 267
imp 268 10
imp 269 10
imp 44 270
imp 271 10
imp 272 10
all 273
imp 274 10
imp 275 10
all 276
imp 277 10
* 198 3
= 279 1
imp 280 10
imp 197 281
imp 282 10
imp 283 10
imp 159 284
imp 285 10
imp 286 10
imp 278 287
imp 288 10
imp 289 10
imp 242 290
imp 291 10
imp 292 10
all 293
imp 294 10
imp 295 10
all 296
imp 297 10
imp 298 10
all 299
imp 300 10
imp 301 10
all 302
imp 303 10
imp 240 304
imp 305 10
imp 236 306
imp 307 10
* 45 7
* 129 14
= 309 310
imp 308 311
imp 228 312
imp 4 313
all 314
all 315
all 316
all 317
all 318
+ 14 7
= 1 320
= 8 0
imp 322 10
all 323
imp 324 10
imp 325 235
+ 0 7
= 327 5
imp 328 10
all 329
imp 330 10
+ 169 0
= 332 25
= 46 92
imp 334 10
all 335
imp 336 10
imp 337 88
all 338
all 339
v n9
s 341
* 342 14
s 343
= 130 344
imp 345 10
all 346
imp 347 10
* 7 344
+ 349 3
= 1 350
imp 351 10
all 352
imp 353 10
imp 354 10
imp 348 355
imp 356 10
imp 357 10
imp 340 358
imp 359 10
imp 360 10
imp 44 361
imp 362 10
imp 363 10
all 364
imp 365 10
imp 366 10
all 367
imp 368 10
imp 369 284
imp 370 10
imp 371 10
imp 120 372
imp 373 10
imp 374 10
imp 333 375
imp 376 10
imp 377 10
all 378
imp 379 10
imp 380 10
all 381
imp 382 10
imp 383 10
all 384
imp 385 10
imp 386 10
all 387
imp 388 10
imp 331 389
imp 390 10
imp 326 391
imp 392 10
= 14 7
imp 393 394
imp 228 395
all 396
all 397
imp 321 398
all 399
all 400
all 401
= 320 1
imp 403 10
all 404
imp 405 10
+ 5 7
= 407 169
imp 408 10
all 409
imp 410 10
+ 3 0
= 412 5
imp 411 413
+ 169 7
= 415 5
imp 416 10
all 417
imp 418 10
= 0 15
imp 419 420
imp 421 10
imp 414 422
imp 423 10
+ 170 7
= 425 5
imp 426 10
all 427
imp 428 10
= 1 15
imp 429 430
+ 25 0
= 432 341
v n14
= 46 434
imp 435 10
all 436
imp 437 10
imp 438 88
all 439
all 440
s 121
* 442 14
s 443
= 8 444
imp 445 10
all 446
imp 447 10
* 7 444
+ 449 5
= 1 450
imp 451 10
all 452
imp 453 10
imp 454 10
imp 448 455
imp 456 10
imp 457 10
imp 441 458
imp 459 10
imp 460 10
imp 44 461
imp 462 10
imp 463 10
all 464
imp 465 10
imp 466 10
all 467
imp 468 10
= 130 95
imp 470 10
all 471
imp 472 10
+ 100 3
= 1 474
imp 475 10
all 476
imp 477 10
imp 478 10
imp 473 479
imp 480 10
imp 481 10
imp 91 482
imp 483 10
imp 484 10
imp 44 485
imp 486 10
imp 487 10
all 488
imp 489 10
imp 490 10
all 491
imp 492 10
* 198 169
= 494 1
imp 495 10
imp 197 496
imp 497 10
imp 498 10
imp 493 499
imp 500 10
imp 501 10
imp 469 502
imp 503 10
imp 504 10
imp 433 505
imp 506 10
imp 507 10
all 508
imp 509 10
imp 510 10
all 511
imp 512 10
imp 513 10
all 514
imp 515 10
imp 516 10
all 517
imp 518 10
imp 411 519
imp 520 10
imp 431 521
imp 522 10
= 425 3
imp 524 10
all 525
imp 526 10
imp 527 16
= 18 169
imp 529 10
all 530
imp 531 10
= 24 341
imp 469 207
imp 534 10
imp 535 10
imp 533 536
imp 537 10
imp 538 10
all 539
imp 540 10
imp 541 10
all 542
imp 543 10
imp 544 10
all 545
imp 546 10
imp 547 10
all 548
imp 549 10
imp 532 550
imp 551 10
imp 528 552
imp 553 10
s 170
+ 555 7
= 556 5
imp 557 10
all 558
imp 559 10
imp 560 235
= 407 170
imp 562 10
all 563
imp 564 10
= 432 342
s 434
= 46 567
imp 568 10
all 569
imp 570 10
imp 571 88
all 572
all 573
s 442
* 575 14
s 576
= 8 577
imp 578 10
all 579
imp 580 10
* 7 577
+ 582 5
= 1 583
imp 584 10
all 585
imp 586 10
imp 587 10
imp 581 588
imp 589 10
imp 590 10
imp 574 591
imp 592 10
imp 593 10
imp 44 594
imp 595 10
imp 596 10
all 597
imp 598 10
imp 599 10
all 600
imp 601 10
imp 493 284
imp 603 10
imp 604 10
imp 602 605
imp 606 10
imp 607 10
imp 566 608
imp 609 10
imp 610 10
all 611
imp 612 10
imp 613 10
all 614
imp 615 10
imp 616 10
all 617
imp 618 10
imp 619 10
all 620
imp 621 10
imp 565 622
imp 623 10
imp 561 624
imp 625 10
* 167 7
* 6 14
= 627 628
imp 629 10
imp 626 630
imp 631 10
imp 632 10
imp 554 633
imp 634 10
imp 635 10
imp 523 636
imp 637 10
imp 638 10
imp 424 639
imp 640 10
imp 641 10
all 642
imp 643 10
imp 644 10
all 645
imp 646 10
imp 647 10
all 648
imp 649 10
imp 650 10
all 651
imp 652 10
imp 406 653
all 654
all 655
imp 402 656
imp 319 657"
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
= 25 112
imp 231 89
all 232
imp 233 89
imp 234 201
imp 117 191
imp 236 89
imp 235 237
imp 238 89
imp 239 89
all 240
imp 241 89
all 242
all 243
= 0 0
imp 186 245
+ 127 112
v n5
= 247 248
s 51
+ 250 1
* 51 5
s 252
= 251 253
imp 254 89
all 255
imp 256 89
* 1 253
+ 258 51
= 17 259
imp 260 89
all 261
imp 262 89
imp 263 89
imp 257 264
imp 265 89
v n10
= 169 267
imp 268 89
all 269
imp 270 89
* 168 112
s 272
= 7 273
imp 274 89
all 275
imp 276 89
* 1 273
+ 278 5
= 127 279
imp 280 89
all 281
imp 282 89
imp 283 89
imp 277 284
imp 285 89
* 168 5
s 287
+ 288 1
s 168
* 290 112
s 291
= 289 292
imp 293 89
all 294
imp 295 89
* 1 292
+ 297 287
= 127 298
imp 299 89
all 300
imp 301 89
imp 302 89
imp 296 303
imp 304 89
imp 286 305
imp 271 306
all 307
all 308
s 248
+ 310 1
v n8
s 312
* 313 5
s 314
= 311 315
imp 316 89
all 317
imp 318 89
* 1 315
+ 320 248
= 17 321
imp 322 89
all 323
imp 324 89
imp 325 89
imp 319 326
imp 327 89
imp 328 89
imp 309 329
imp 330 89
imp 331 89
imp 266 332
imp 333 89
imp 334 89
all 335
imp 336 89
imp 337 89
all 338
imp 339 89
v n9
= 169 341
imp 342 89
all 343
imp 344 89
imp 345 306
all 346
all 347
s 127
+ 349 1
v n7
s 351
* 352 5
s 353
= 350 354
imp 355 89
all 356
imp 357 89
* 1 354
+ 359 127
= 17 360
imp 361 89
all 362
imp 363 89
imp 364 89
imp 358 365
imp 366 89
imp 367 89
imp 348 368
imp 369 89
imp 370 89
imp 266 371
imp 372 89
imp 373 89
all 374
imp 375 89
imp 376 89
all 377
imp 378 89
= 169 312
imp 380 89
all 381
imp 382 89
imp 383 306
all 384
all 385
s 112
+ 387 1
v n6
s 389
* 390 5
s 391
= 388 392
imp 393 89
all 394
imp 395 89
* 1 392
+ 397 112
= 17 398
imp 399 89
all 400
imp 401 89
imp 402 89
imp 396 403
imp 404 89
imp 405 89
imp 386 406
imp 407 89
imp 408 89
imp 266 409
imp 410 89
imp 411 89
all 412
imp 413 89
imp 414 89
all 415
imp 416 89
* 59 0
= 418 17
imp 419 89
imp 417 420
imp 421 89
imp 422 89
imp 379 423
imp 424 89
imp 425 89
imp 340 426
imp 427 89
imp 428 89
imp 249 429
imp 430 89
imp 431 89
all 432
imp 433 89
imp 434 89
all 435
imp 436 89
imp 437 89
all 438
imp 439 89
imp 440 89
all 441
imp 442 89
imp 204 443
imp 444 89
imp 246 445
imp 446 89
imp 186 447
all 448
all 449
= 169 0
imp 451 89
all 452
imp 453 89
imp 454 306
all 455
all 456
imp 266 89
imp 457 458
imp 459 89
imp 460 89
imp 266 461
imp 462 89
imp 463 89
all 464
imp 465 89
imp 466 89
all 467
imp 468 89
+ 51 1
= 470 6
imp 471 89
all 472
imp 473 89
all 474
= 470 17
imp 476 89
all 477
imp 478 89
= 470 5
imp 480 89
all 481
imp 482 89
= 470 69
imp 484 89
all 485
imp 486 89
imp 483 487
imp 479 488
all 489
all 490
* 112 1
= 492 17
imp 493 89
all 494
imp 495 89
= 492 69
imp 497 89
all 498
imp 499 89
imp 496 500
all 501
all 502
all 503
imp 173 108
all 505
all 506
= 25 69
imp 508 89
all 509
imp 510 89
imp 483 511
all 512
all 513
= 8 112
imp 515 89
all 516
imp 517 89
= 59 17
imp 519 89
all 520
imp 521 89
imp 518 522
imp 483 523
all 524
imp 121 89
imp 525 526
imp 527 89
imp 528 89
imp 483 529
imp 530 89
imp 531 89
all 532
imp 533 89
all 534
all 535
= 7 387
imp 537 89
all 538
imp 539 89
* 387 1
+ 541 5
= 542 17
imp 543 89
all 544
imp 545 89
imp 546 89
imp 540 547
imp 548 89
imp 549 89
all 550
imp 551 89
all 552
all 553
* 273 1
+ 555 5
= 556 127
imp 557 89
all 558
imp 559 89
imp 560 89
imp 277 561
imp 562 89
imp 563 286
all 564
all 565
all 566
all 567
imp 286 89
all 569
imp 570 89
all 571
all 572
all 573
imp 483 197
all 575
* 5 5
* 5 577
s 578
= 58 579
imp 580 89
all 581
imp 582 89
imp 483 583
all 584
* 112 17
* 586 59
* 148 70
= 587 588
all 589
all 590
all 591
all 592
= 470 127
imp 594 89
all 595
imp 596 89
= 8 127
imp 598 89
all 599
imp 600 89
= 59 248
imp 602 89
all 603
imp 604 89
imp 601 605
imp 483 606
all 607
= 7 17
imp 609 89
all 610
imp 611 89
* 168 248
s 613
* 614 5
* 387 248
s 616
* 617 1
s 618
= 615 619
imp 620 89
all 621
imp 622 89
imp 623 89
all 624
imp 625 89
imp 612 626
imp 234 627
imp 608 628
imp 597 629
all 630
all 631
all 632
all 633
s 70
* 5 635
+ 636 1
* 17 637
s 638
s 69
* 640 635
= 639 641
all 642
all 643
all 644
= 59 112
imp 646 89
all 647
imp 648 89
imp 204 649
imp 483 650
all 651
= 7 112
imp 653 89
all 654
imp 655 89
* 6 127
s 657
* 658 1
* 387 127
s 660
* 661 17
s 662
= 659 663
imp 664 89
all 665
imp 666 89
imp 656 667
all 668
imp 669 89
all 670
imp 671 89
imp 652 672
imp 479 673
all 674
all 675
s 541
+ 586 5
* 677 678
+ 17 679
* 1 678
+ 681 17
* 682 387
+ 683 5
= 680 684
all 685
all 686
all 687
all 688
= 169 661
imp 690 89
all 691
imp 692 89
* 1 661
+ 694 17
= 248 695
imp 696 89
all 697
imp 698 89
imp 699 89
imp 693 700
imp 701 89
* 661 1
= 703 5
imp 704 89
all 705
imp 706 89
+ 248 5
= 708 695
imp 709 89
all 710
imp 711 89
imp 712 89
imp 693 713
imp 714 89
imp 707 715
imp 702 716
all 717
all 718
all 719
all 720
all 721
= 470 112
imp 723 89
all 724
imp 725 89
= 59 127
imp 727 89
all 728
imp 729 89
imp 518 730
imp 483 731
all 732
= 5 695
imp 734 89
all 735
imp 736 89
imp 737 89
imp 693 738
imp 739 89
= 169 248
imp 741 89
all 742
imp 743 89
* 168 389
s 745
= 7 746
imp 747 89
all 748
imp 749 89
* 1 746
+ 751 5
= 351 752
imp 753 89
all 754
imp 755 89
imp 756 89
imp 750 757
imp 758 89
= 112 752
imp 760 89
all 761
imp 762 89
imp 763 89
imp 750 764
imp 765 89
imp 759 766
imp 744 767
all 768
all 769
imp 770 89
imp 740 771
imp 772 89
imp 773 89
all 774
imp 775 89
imp 518 776
imp 733 777
imp 726 778
all 779
all 780
all 781
all 782
imp 286 601
all 784
all 785
all 786
all 787
imp 200 612
all 789
all 790
= 350 310
imp 792 89
all 793
imp 794 89
* 349 5
+ 796 112
= 797 248
* 349 1
+ 799 17
= 800 248
imp 801 204
imp 798 802
imp 795 803
all 804
all 805
all 806
all 807
all 808
all 809
= 169 387
imp 811 89
all 812
imp 813 89
+ 541 17
= 815 127
imp 816 89
all 817
imp 818 89
imp 819 89
imp 814 820
imp 821 89
= 542 127
imp 823 89
all 824
imp 825 89
imp 826 89
imp 540 827
imp 828 89
imp 829 104
imp 822 830
all 831
all 832
all 833
all 834
imp 286 563
all 836
all 837
all 838
all 839
= 7 661
imp 841 89
all 842
imp 843 89
+ 694 5
= 248 845
imp 846 89
all 847
imp 848 89
imp 849 89
imp 844 850
imp 851 89
imp 852 104
imp 702 853
all 854
all 855
all 856
all 857
all 858
= 128 5
imp 860 89
all 861
imp 862 89
* 168 127
s 864
= 7 865
imp 866 89
all 867
imp 868 89
* 1 865
+ 870 5
= 112 871
imp 872 89
all 873
imp 874 89
imp 875 89
imp 869 876
imp 877 89
imp 759 878
imp 744 879
all 880
all 881
imp 882 89
all 883
imp 884 89
imp 863 885
imp 525 886
imp 483 887
all 888
all 889
all 890
all 891
s 796
= 388 893
imp 894 89
all 895
imp 896 89
* 1 893
+ 898 112
= 17 899
imp 900 89
all 901
imp 902 89
imp 903 89
imp 897 904
imp 905 89
= 169 389
imp 907 89
all 908
imp 909 89
* 168 351
s 911
= 7 912
imp 913 89
all 914
imp 915 89
* 1 912
+ 917 5
= 312 918
imp 919 89
all 920
imp 921 89
imp 922 89
imp 916 923
imp 924 89
imp 925 286
imp 910 926
all 927
all 928
imp 929 89
imp 906 930
imp 931 89
imp 932 89
all 933
imp 934 89
imp 935 89
all 936
imp 937 89
all 938
all 939
all 940
all 941
* 168 312
s 943
= 7 944
imp 945 89
all 946
imp 947 89
* 1 944
+ 949 5
= 341 950
imp 951 89
all 952
imp 953 89
imp 954 89
imp 948 955
imp 956 89
imp 957 759
imp 744 958
all 959
all 960
= 169 112
imp 962 89
all 963
imp 964 89
= 248 871
imp 966 89
all 967
imp 968 89
imp 969 89
imp 869 970
imp 971 89
imp 972 759
imp 965 973
imp 961 974
all 975
all 976
all 977
all 978
all 979
all 980
all 981
imp 910 306
all 983
all 984
imp 906 89
imp 985 986
imp 987 89
imp 988 89
imp 266 989
imp 990 89
imp 991 89
all 992
imp 993 89
imp 994 89
all 995
imp 996 89
= 169 390
imp 998 89
all 999
imp 1000 89
imp 1001 306
all 1002
all 1003
* 349 112
s 1005
+ 1006 1
s 349
* 1008 5
s 1009
= 1007 1010
imp 1011 89
all 1012
imp 1013 89
* 1 1010
+ 1015 1005
= 17 1016
imp 1017 89
all 1018
imp 1019 89
imp 1020 89
imp 1014 1021
imp 1022 89
imp 1023 89
imp 1004 1024
imp 1025 89
imp 1026 89
imp 266 1027
imp 1028 89
imp 1029 89
all 1030
imp 1031 89
imp 1032 89
all 1033
imp 1034 89
imp 997 1035
all 1036
all 1037
imp 997 89
all 1039
imp 1040 89
all 1041
+ 248 112
= 1043 389
v n11
= 169 1045
imp 1046 89
all 1047
imp 1048 89
imp 1049 306
all 1050
all 1051
s 341
* 1053 5
s 1054
= 311 1055
imp 1056 89
all 1057
imp 1058 89
* 1 1055
+ 1060 248
= 17 1061
imp 1062 89
all 1063
imp 1064 89
imp 1065 89
imp 1059 1066
imp 1067 89
imp 1068 89
imp 1052 1069
imp 1070 89
imp 1071 89
imp 266 1072
imp 1073 89
imp 1074 89
all 1075
imp 1076 89
imp 1077 89
all 1078
imp 1079 89
= 350 315
imp 1081 89
all 1082
imp 1083 89
+ 320 127
= 17 1085
imp 1086 89
all 1087
imp 1088 89
imp 1089 89
imp 1084 1090
imp 1091 89
imp 1092 89
imp 309 1093
imp 1094 89
imp 1095 89
imp 266 1096
imp 1097 89
imp 1098 89
all 1099
imp 1100 89
imp 1101 89
all 1102
imp 1103 89
* 59 127
= 1105 17
+ 352 1
= 1107 389
imp 1108 89
all 1109
imp 1110 89
= 127 0
imp 1111 1112
+ 389 1
= 1114 351
imp 1115 89
all 1116
imp 1117 89
+ 341 112
= 1119 267
v n15
= 169 1121
imp 1122 89
all 1123
imp 1124 89
imp 1125 306
all 1126
all 1127
v n13
s 1129
* 1130 5
s 1131
= 311 1132
imp 1133 89
all 1134
imp 1135 89
* 1 1132
+ 1137 248
= 17 1138
imp 1139 89
all 1140
imp 1141 89
imp 1142 89
imp 1136 1143
imp 1144 89
imp 1145 89
imp 1128 1146
imp 1147 89
imp 1148 89
imp 266 1149
imp 1150 89
imp 1151 89
all 1152
imp 1153 89
imp 1154 89
all 1155
imp 1156 89
v n14
= 169 1158
imp 1159 89
all 1160
imp 1161 89
imp 1162 306
all 1163
all 1164
v n12
s 1166
* 1167 5
s 1168
= 350 1169
imp 1170 89
all 1171
imp 1172 89
* 1 1169
+ 1174 127
= 17 1175
imp 1176 89
all 1177
imp 1178 89
imp 1179 89
imp 1173 1180
imp 1181 89
imp 1182 89
imp 1165 1183
imp 1184 89
imp 1185 89
imp 266 1186
imp 1187 89
imp 1188 89
all 1189
imp 1190 89
imp 1191 89
all 1192
imp 1193 89
* 59 312
= 1195 17
imp 1196 89
imp 417 1197
imp 1198 89
imp 1199 89
imp 1194 1200
imp 1201 89
imp 1202 89
imp 1157 1203
imp 1204 89
imp 1205 89
imp 1120 1206
imp 1207 89
imp 1208 89
all 1209
imp 1210 89
imp 1211 89
all 1212
imp 1213 89
imp 1214 89
all 1215
imp 1216 89
imp 1217 89
all 1218
imp 1219 89
imp 1118 1220
imp 1221 89
imp 1113 1222
imp 1223 89
imp 1106 1224
imp 417 1225
imp 1104 1226
imp 1080 1227
imp 1044 1228
all 1229
all 1230
all 1231
all 1232
all 1233
all 1234
all 1235
= 7 0
imp 1237 89
all 1238
imp 1239 89
= 51 0
imp 1240 1241
+ 0 112
= 1243 127
= 311 354
imp 1245 89
all 1246
imp 1247 89
+ 359 248
= 17 1249
imp 1250 89
all 1251
imp 1252 89
imp 1253 89
imp 1248 1254
imp 1255 89
imp 1256 89
imp 348 1257
imp 1258 89
imp 1259 89
imp 266 1260
imp 1261 89
imp 1262 89
all 1263
imp 1264 89
imp 1265 89
all 1266
imp 1267 89
= 350 253
imp 1269 89
all 1270
imp 1271 89
+ 258 127
= 17 1273
imp 1274 89
all 1275
imp 1276 89
imp 1277 89
imp 1272 1278
imp 1279 89
imp 1280 89
imp 457 1281
imp 1282 89
imp 1283 89
imp 266 1284
imp 1285 89
imp 1286 89
all 1287
imp 1288 89
imp 1289 89
all 1290
imp 1291 89
* 59 51
= 1293 17
imp 1294 89
imp 417 1295
imp 1296 89
imp 1297 89
imp 1292 1298
imp 1299 89
imp 1300 89
imp 1268 1301
imp 1302 89
imp 1303 89
imp 1244 1304
imp 1305 89
imp 1306 89
all 1307
imp 1308 89
imp 1309 89
all 1310
imp 1311 89
imp 1312 89
all 1313
imp 1314 89
imp 1315 89
all 1316
imp 1317 89
imp 97 1318
imp 1319 89
imp 1242 1320
imp 1321 89
all 1322
imp 186 89
imp 1324 204
all 1325
all 1326
= 388 253
imp 1328 89
all 1329
imp 1330 89
+ 258 112
= 17 1332
imp 1333 89
all 1334
imp 1335 89
imp 1336 89
imp 1331 1337
imp 1338 89
imp 1339 89
imp 457 1340
imp 1341 89
imp 1342 89
imp 266 1343
imp 1344 89
imp 1345 89
all 1346
imp 1347 89
imp 1348 89
all 1349
imp 1350 89
= 1 51
imp 1351 1352
all 1353
= 388 1010
imp 1355 89
all 1356
imp 1357 89
+ 1015 112
= 17 1359
imp 1360 89
all 1361
imp 1362 89
imp 1363 89
imp 1358 1364
imp 1365 89
imp 1366 89
imp 1004 1367
imp 1368 89
imp 1369 89
imp 266 1370
imp 1371 89
imp 1372 89
all 1373
imp 1374 89
imp 1375 89
all 1376
imp 1377 89
= 169 351
imp 1379 89
all 1380
imp 1381 89
imp 1382 306
all 1383
all 1384
* 310 5
s 1386
= 388 1387
imp 1388 89
all 1389
imp 1390 89
* 1 1387
+ 1392 112
= 17 1393
imp 1394 89
all 1395
imp 1396 89
imp 1397 89
imp 1391 1398
imp 1399 89
imp 1400 89
imp 1385 1401
imp 1402 89
imp 1403 89
imp 266 1404
imp 1405 89
imp 1406 89
all 1407
imp 1408 89
imp 1409 89
all 1410
imp 1411 89
* 168 1
= 5 1413
imp 1414 89
imp 1412 1415
imp 1416 89
imp 1417 89
all 1418
imp 1419 89
imp 1378 1420
all 1421
all 1422
= 350 1387
imp 1424 89
all 1425
imp 1426 89
+ 1392 127
= 17 1428
imp 1429 89
all 1430
imp 1431 89
imp 1432 89
imp 1427 1433
imp 1434 89
imp 1435 89
imp 1385 1436
imp 1437 89
imp 1438 89
imp 266 1439
imp 1440 89
imp 1441 89
all 1442
imp 1443 89
imp 1444 89
all 1445
imp 1446 89
imp 1412 104
imp 1447 1448
all 1449
all 1450
all 1451
imp 417 1106
imp 1104 1453
imp 1080 1454
imp 1044 1455
imp 1224 1456
all 1457
all 1458
all 1459
all 1460
all 1461
all 1462
all 1463
+ 387 17
= 1465 127
= 311 127
imp 1467 89
all 1468
imp 1469 89
= 5 0
imp 1470 1471
= 128 248
imp 1473 89
all 1474
imp 1475 89
+ 351 112
= 1477 312
= 169 1129
imp 1479 89
all 1480
imp 1481 89
imp 1482 306
all 1483
all 1484
s 1045
* 1486 5
s 1487
= 311 1488
imp 1489 89
all 1490
imp 1491 89
* 1 1488
+ 1493 248
= 17 1494
imp 1495 89
all 1496
imp 1497 89
imp 1498 89
imp 1492 1499
imp 1500 89
imp 1501 89
imp 1485 1502
imp 1503 89
imp 1504 89
imp 266 1505
imp 1506 89
imp 1507 89
all 1508
imp 1509 89
imp 1510 89
all 1511
imp 1512 89
= 169 1166
imp 1514 89
all 1515
imp 1516 89
imp 1517 306
all 1518
all 1519
s 267
* 1521 5
s 1522
= 350 1523
imp 1524 89
all 1525
imp 1526 89
* 1 1523
+ 1528 127
= 17 1529
imp 1530 89
all 1531
imp 1532 89
imp 1533 89
imp 1527 1534
imp 1535 89
imp 1536 89
imp 1520 1537
imp 1538 89
imp 1539 89
imp 266 1540
imp 1541 89
imp 1542 89
all 1543
imp 1544 89
imp 1545 89
all 1546
imp 1547 89
* 59 248
= 1549 17
imp 1550 89
imp 417 1551
imp 1552 89
imp 1553 89
imp 1548 1554
imp 1555 89
imp 1556 89
imp 1513 1557
imp 1558 89
imp 1559 89
imp 1478 1560
imp 1561 89
imp 1562 89
all 1563
imp 1564 89
imp 1565 89
all 1566
imp 1567 89
imp 1568 89
all 1569
imp 1570 89
imp 1571 89
all 1572
imp 1573 89
imp 1476 1574
imp 1575 89
imp 1472 1576
imp 1577 89
= 311 349
imp 1579 89
all 1580
imp 1581 89
imp 1582 191
= 350 248
imp 1584 89
all 1585
imp 1586 89
+ 352 112
= 1588 312
= 169 1167
imp 1590 89
all 1591
imp 1592 89
imp 1593 306
all 1594
all 1595
s 1521
* 1597 5
s 1598
= 350 1599
imp 1600 89
all 1601
imp 1602 89
* 1 1599
+ 1604 127
= 17 1605
imp 1606 89
all 1607
imp 1608 89
imp 1609 89
imp 1603 1610
imp 1611 89
imp 1612 89
imp 1596 1613
imp 1614 89
imp 1615 89
imp 266 1616
imp 1617 89
imp 1618 89
all 1619
imp 1620 89
imp 1621 89
all 1622
imp 1623 89
imp 1106 89
imp 417 1625
imp 1626 89
imp 1627 89
imp 1624 1628
imp 1629 89
imp 1630 89
imp 1513 1631
imp 1632 89
imp 1633 89
imp 1589 1634
imp 1635 89
imp 1636 89
all 1637
imp 1638 89
imp 1639 89
all 1640
imp 1641 89
imp 1642 89
all 1643
imp 1644 89
imp 1645 89
all 1646
imp 1647 89
imp 1587 1648
imp 1649 89
imp 1583 1650
imp 1651 89
s 310
+ 1653 1
= 1654 349
imp 1655 89
all 1656
imp 1657 89
imp 1658 216
= 1588 313
= 169 1130
imp 1661 89
all 1662
imp 1663 89
imp 1664 306
all 1665
all 1666
s 1486
* 1668 5
s 1669
= 311 1670
imp 1671 89
all 1672
imp 1673 89
* 1 1670
+ 1675 248
= 17 1676
imp 1677 89
all 1678
imp 1679 89
imp 1680 89
imp 1674 1681
imp 1682 89
imp 1683 89
imp 1667 1684
imp 1685 89
imp 1686 89
imp 266 1687
imp 1688 89
imp 1689 89
all 1690
imp 1691 89
imp 1692 89
all 1693
imp 1694 89
+ 248 127
* 59 1696
= 1697 17
imp 1698 89
imp 417 1699
imp 1700 89
imp 1701 89
imp 1624 1702
imp 1703 89
imp 1704 89
imp 1695 1705
imp 1706 89
imp 1707 89
imp 1660 1708
imp 1709 89
imp 1710 89
all 1711
imp 1712 89
imp 1713 89
all 1714
imp 1715 89
imp 1716 89
all 1717
imp 1718 89
imp 1719 89
all 1720
imp 1721 89
imp 795 1722
imp 1723 89
imp 1659 1724
imp 1725 89
imp 1652 1726
imp 1578 1727
imp 1466 1728
all 1729
all 1730
all 1731
all 1732
all 1733
imp 997 483
all 1735
all 1736
= 388 17
imp 1738 89
all 1739
imp 1740 89
imp 1741 191
imp 1104 1628
imp 1743 89
imp 1744 89
imp 1080 1745
imp 1746 89
imp 1747 89
imp 1044 1748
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
imp 1759 89
all 1760
imp 1761 89
imp 234 1762
imp 1763 89
imp 1742 1764
imp 1765 89
imp 1766 191
imp 1741 1767
all 1768
all 1769
all 1770
= 350 112
imp 1772 89
all 1773
imp 1774 89
imp 1775 1471
= 113 127
imp 1777 89
all 1778
imp 1779 89
+ 389 112
= 1781 351
= 311 1523
imp 1783 89
all 1784
imp 1785 89
+ 1528 248
= 17 1787
imp 1788 89
all 1789
imp 1790 89
imp 1791 89
imp 1786 1792
imp 1793 89
imp 1794 89
imp 1520 1795
imp 1796 89
imp 1797 89
imp 266 1798
imp 1799 89
imp 1800 89
all 1801
imp 1802 89
imp 1803 89
all 1804
imp 1805 89
= 350 1055
imp 1807 89
all 1808
imp 1809 89
+ 1060 127
= 17 1811
imp 1812 89
all 1813
imp 1814 89
imp 1815 89
imp 1810 1816
imp 1817 89
imp 1818 89
imp 1052 1819
imp 1820 89
imp 1821 89
imp 266 1822
imp 1823 89
imp 1824 89
all 1825
imp 1826 89
imp 1827 89
all 1828
imp 1829 89
imp 1830 1554
imp 1831 89
imp 1832 89
imp 1806 1833
imp 1834 89
imp 1835 89
imp 1782 1836
imp 1837 89
imp 1838 89
all 1839
imp 1840 89
imp 1841 89
all 1842
imp 1843 89
imp 1844 89
all 1845
imp 1846 89
imp 1847 89
all 1848
imp 1849 89
imp 1780 1850
imp 1851 89
imp 1776 1852
imp 1853 89
imp 1775 191
imp 1830 1628
imp 1856 89
imp 1857 89
imp 1806 1858
imp 1859 89
imp 1860 89
imp 1782 1861
imp 1862 89
imp 1863 89
all 1864
imp 1865 89
imp 1866 89
all 1867
imp 1868 89
imp 1869 89
all 1870
imp 1871 89
imp 1872 89
all 1873
imp 1874 89
imp 1780 1875
imp 1876 89
imp 1855 1877
imp 1878 89
imp 1879 104
imp 1854 1880
all 1881
all 1882
all 1883
all 1884
imp 180 1241
= 247 127
imp 379 1298
imp 1888 89
imp 1889 89
imp 1268 1890
imp 1891 89
imp 1892 89
imp 1887 1893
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
imp 1904 89
all 1905
imp 1906 89
imp 92 1907
imp 1908 89
imp 1886 1909
imp 1910 89
all 1911
= 350 387
imp 1913 89
all 1914
imp 1915 89
imp 1916 191
= 388 127
imp 1918 89
all 1919
imp 1920 89
+ 390 112
= 1922 351
= 169 1486
imp 1924 89
all 1925
imp 1926 89
imp 1927 306
all 1928
all 1929
s 1053
* 1931 5
s 1932
= 350 1933
imp 1934 89
all 1935
imp 1936 89
* 1 1933
+ 1938 127
= 17 1939
imp 1940 89
all 1941
imp 1942 89
imp 1943 89
imp 1937 1944
imp 1945 89
imp 1946 89
imp 1930 1947
imp 1948 89
imp 1949 89
imp 266 1950
imp 1951 89
imp 1952 89
all 1953
imp 1954 89
imp 1955 89
all 1956
imp 1957 89
imp 1958 1628
imp 1959 89
imp 1960 89
imp 1806 1961
imp 1962 89
imp 1963 89
imp 1923 1964
imp 1965 89
imp 1966 89
all 1967
imp 1968 89
imp 1969 89
all 1970
imp 1971 89
imp 1972 89
all 1973
imp 1974 89
imp 1975 89
all 1976
imp 1977 89
imp 1921 1978
imp 1979 89
imp 1917 1980
imp 1981 89
+ 1008 1
= 1983 387
imp 1984 89
all 1985
imp 1986 89
imp 1987 216
= 388 349
imp 1989 89
all 1990
imp 1991 89
= 1922 352
= 311 1599
imp 1994 89
all 1995
imp 1996 89
+ 1604 248
= 17 1998
imp 1999 89
all 2000
imp 2001 89
imp 2002 89
imp 1997 2003
imp 2004 89
imp 2005 89
imp 1596 2006
imp 2007 89
imp 2008 89
imp 266 2009
imp 2010 89
imp 2011 89
all 2012
imp 2013 89
imp 2014 89
all 2015
imp 2016 89
imp 1958 1702
imp 2018 89
imp 2019 89
imp 2017 2020
imp 2021 89
imp 2022 89
imp 1993 2023
imp 2024 89
imp 2025 89
all 2026
imp 2027 89
imp 2028 89
all 2029
imp 2030 89
imp 2031 89
all 2032
imp 2033 89
imp 2034 89
all 2035
imp 2036 89
imp 1992 2037
imp 2038 89
imp 1988 2039
imp 2040 89
imp 1982 2041
imp 1854 2042
all 2043
all 2044
all 2045
all 2046
imp 1766 89
all 2048
imp 2049 89
all 2050
all 2051
+ 112 17
= 2053 127
= 1654 127
imp 2055 89
all 2056
imp 2057 89
imp 2058 191
= 128 310
imp 2060 89
all 2061
imp 2062 89
= 1477 313
imp 1548 1628
imp 2065 89
imp 2066 89
imp 1695 2067
imp 2068 89
imp 2069 89
imp 2064 2070
imp 2071 89
imp 2072 89
all 2073
imp 2074 89
imp 2075 89
all 2076
imp 2077 89
imp 2078 89
all 2079
imp 2080 89
imp 2081 89
all 2082
imp 2083 89
imp 2063 2084
imp 2085 89
imp 2059 2086
imp 2087 89
= 1413 796
imp 2088 2089
imp 1578 2090
imp 2054 2091
all 2092
all 2093
all 2094
all 2095
all 2096
imp 2097 2097
= 17 8
= 311 112
imp 2100 89
all 2101
imp 2102 89
imp 2103 191
= 113 248
imp 2105 89
all 2106
imp 2107 89
= 1781 312
imp 1513 1858
imp 2110 89
imp 2111 89
imp 2109 2112
imp 2113 89
imp 2114 89
all 2115
imp 2116 89
imp 2117 89
all 2118
imp 2119 89
imp 2120 89
all 2121
imp 2122 89
imp 2123 89
all 2124
imp 2125 89
imp 2108 2126
imp 2127 89
imp 2104 2128
imp 2129 89
imp 2130 104
imp 1578 2131
all 2132
all 2133
imp 2099 2134
all 2135
all 2136
all 2137
imp 2138 2138
= 25 127
imp 2140 89
all 2141
imp 2142 89
imp 2143 515
= 128 17
imp 2145 89
all 2146
imp 2147 89
imp 2148 191
imp 2149 89
imp 2144 2150
imp 2151 89
imp 2152 89
all 2153
imp 2154 89
hyp
spec 243 5 2156
spec 2155 1 2157
imp 1118 1044
+ 351 1
= 2160 389
imp 2161 89
all 2162
imp 2163 89
= 112 0
imp 2164 2165
imp 2166 89
imp 2159 2167
imp 2168 89
= 17 0
imp 1111 2170
* 59 389
= 2172 17
imp 2173 89
imp 417 2174
imp 2175 89
imp 2176 89
imp 1194 2177
imp 2178 89
imp 2179 89
imp 1157 2180
imp 2181 89
imp 2182 89
imp 1120 2183
imp 2184 89
imp 2185 89
all 2186
imp 2187 89
imp 2188 89
all 2189
imp 2190 89
imp 2191 89
all 2192
imp 2193 89
imp 2194 89
all 2195
imp 2196 89
imp 1118 2197
imp 2198 89
imp 2171 2199
imp 2200 89
= 1107 127
imp 2202 89
all 2203
imp 2204 89
imp 2205 1471
= 128 351
imp 2207 89
all 2208
imp 2209 89
= 1477 267
imp 1157 1557
imp 2212 89
imp 2213 89
imp 2211 2214
imp 2215 89
imp 2216 89
all 2217
imp 2218 89
imp 2219 89
all 2220
imp 2221 89
imp 2222 89
all 2223
imp 2224 89
imp 2225 89
all 2226
imp 2227 89
imp 2210 2228
imp 2229 89
imp 2206 2230
imp 2231 89
s 352
+ 2233 1
= 2234 389
imp 2235 89
all 2236
imp 2237 89
imp 2238 191
= 1114 352
imp 2240 89
all 2241
imp 2242 89
= 1119 1521
s 1121
= 169 2245
imp 2246 89
all 2247
imp 2248 89
imp 2249 306
all 2250
all 2251
s 1130
* 2253 5
s 2254
= 311 2255
imp 2256 89
all 2257
imp 2258 89
* 1 2255
+ 2260 248
= 17 2261
imp 2262 89
all 2263
imp 2264 89
imp 2265 89
imp 2259 2266
imp 2267 89
imp 2268 89
imp 2252 2269
imp 2270 89
imp 2271 89
imp 266 2272
imp 2273 89
imp 2274 89
all 2275
imp 2276 89
imp 2277 89
all 2278
imp 2279 89
imp 1194 1628
imp 2281 89
imp 2282 89
imp 2280 2283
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
imp 2243 2300
imp 2301 89
imp 2239 2302
imp 2303 89
= 541 391
imp 2305 89
imp 2304 2306
imp 2307 89
imp 2308 89
imp 2232 2309
imp 2310 89
imp 2311 89
imp 2201 2312
imp 2313 89
imp 2314 89
imp 2169 2315
imp 2316 89
imp 2317 89
all 2318
imp 2319 89
imp 2320 89
all 2321
imp 2322 89
imp 2323 89
all 2324
imp 2325 89
imp 2326 89
all 2327
imp 2328 89
imp 1879 89
all 2330
= 311 17
imp 2332 89
all 2333
imp 2334 89
imp 2335 191
= 25 248
imp 2337 89
all 2338
imp 2339 89
= 1043 312
imp 1513 1745
imp 2342 89
imp 2343 89
imp 2341 2344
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
imp 2355 89
all 2356
imp 2357 89
imp 2340 2358
imp 2359 89
imp 2336 2360
imp 2361 89
imp 2362 89
all 2363
imp 2364 89
spec 2051 17 2156
spec 2365 5 2366
= 2160 312
imp 2368 89
all 2369
imp 2370 89
imp 2371 1782
+ 312 1
= 2373 351
imp 2374 89
all 2375
imp 2376 89
imp 2377 2165
imp 2378 89
imp 2372 2379
imp 2380 89
+ 313 1
= 2382 351
imp 2383 89
all 2384
imp 2385 89
imp 2386 2170
+ 267 112
= 2388 1045
v n16
= 169 2390
imp 2391 89
all 2392
imp 2393 89
imp 2394 306
all 2395
all 2396
s 1158
* 2398 5
s 2399
= 311 2400
imp 2401 89
all 2402
imp 2403 89
* 1 2400
+ 2405 248
= 17 2406
imp 2407 89
all 2408
imp 2409 89
imp 2410 89
imp 2404 2411
imp 2412 89
imp 2413 89
imp 2397 2414
imp 2415 89
imp 2416 89
imp 266 2417
imp 2418 89
imp 2419 89
all 2420
imp 2421 89
imp 2422 89
all 2423
imp 2424 89
= 350 1132
imp 2426 89
all 2427
imp 2428 89
+ 1137 127
= 17 2430
imp 2431 89
all 2432
imp 2433 89
imp 2434 89
imp 2429 2435
imp 2436 89
imp 2437 89
imp 1128 2438
imp 2439 89
imp 2440 89
imp 266 2441
imp 2442 89
imp 2443 89
all 2444
imp 2445 89
imp 2446 89
all 2447
imp 2448 89
imp 2449 2177
imp 2450 89
imp 2451 89
imp 2425 2452
imp 2453 89
imp 2454 89
imp 2389 2455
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
imp 2466 89
all 2467
imp 2468 89
imp 2371 2469
imp 2470 89
imp 2387 2471
imp 2472 89
= 2382 127
imp 2474 89
all 2475
imp 2476 89
imp 2477 1471
= 128 312
imp 2479 89
all 2480
imp 2481 89
= 1477 1045
imp 2425 1557
imp 2484 89
imp 2485 89
imp 2483 2486
imp 2487 89
imp 2488 89
all 2489
imp 2490 89
imp 2491 89
all 2492
imp 2493 89
imp 2494 89
all 2495
imp 2496 89
imp 2497 89
all 2498
imp 2499 89
imp 2482 2500
imp 2501 89
imp 2478 2502
imp 2503 89
s 313
+ 2505 1
= 2506 351
imp 2507 89
all 2508
imp 2509 89
imp 2510 191
= 2160 313
imp 2512 89
all 2513
imp 2514 89
= 2388 1486
s 2390
= 169 2517
imp 2518 89
all 2519
imp 2520 89
imp 2521 306
all 2522
all 2523
s 2398
* 2525 5
s 2526
= 311 2527
imp 2528 89
all 2529
imp 2530 89
* 1 2527
+ 2532 248
= 17 2533
imp 2534 89
all 2535
imp 2536 89
imp 2537 89
imp 2531 2538
imp 2539 89
imp 2540 89
imp 2524 2541
imp 2542 89
imp 2543 89
imp 266 2544
imp 2545 89
imp 2546 89
all 2547
imp 2548 89
imp 2549 89
all 2550
imp 2551 89
imp 2449 1628
imp 2553 89
imp 2554 89
imp 2552 2555
imp 2556 89
imp 2557 89
imp 2516 2558
imp 2559 89
imp 2560 89
all 2561
imp 2562 89
imp 2563 89
all 2564
imp 2565 89
imp 2566 89
all 2567
imp 2568 89
imp 2569 89
all 2570
imp 2571 89
imp 2515 2572
imp 2573 89
imp 2511 2574
imp 2575 89
= 541 353
imp 2577 89
imp 2576 2578
imp 2579 89
imp 2580 89
imp 2504 2581
imp 2582 89
imp 2583 89
imp 2473 2584
imp 2585 89
imp 2586 89
imp 2381 2587
imp 2588 89
imp 2589 89
all 2590
imp 2591 89
imp 2592 89
all 2593
imp 2594 89
imp 2595 89
all 2596
imp 2597 89
imp 2598 89
all 2599
imp 2600 89
imp 2130 89
all 2602
+ 390 1
= 2604 17
imp 2605 89
all 2606
imp 2607 89
imp 2608 191
= 25 389
imp 2610 89
all 2611
imp 2612 89
= 1043 341
= 311 1169
imp 2615 89
all 2616
imp 2617 89
+ 1174 248
= 17 2619
imp 2620 89
all 2621
imp 2622 89
imp 2623 89
imp 2618 2624
imp 2625 89
imp 2626 89
imp 1165 2627
imp 2628 89
imp 2629 89
imp 266 2630
imp 2631 89
imp 2632 89
all 2633
imp 2634 89
imp 2635 89
all 2636
imp 2637 89
imp 2638 1745
imp 2639 89
imp 2640 89
imp 2614 2641
imp 2642 89
imp 2643 89
all 2644
imp 2645 89
imp 2646 89
all 2647
imp 2648 89
imp 2649 89
all 2650
imp 2651 89
imp 2652 89
all 2653
imp 2654 89
imp 2613 2655
imp 2656 89
imp 2609 2657
imp 2658 89
imp 2659 89
all 2660
imp 2661 89
spec 2051 112 2156
spec 2662 5 2663
= 2373 341
imp 2665 89
all 2666
imp 2667 89
imp 2668 1478
+ 341 1
= 2670 312
imp 2671 89
all 2672
imp 2673 89
imp 2674 2165
imp 2675 89
imp 2669 2676
imp 2677 89
+ 1053 1
= 2679 312
imp 2680 89
all 2681
imp 2682 89
imp 2683 2170
+ 1045 112
= 2685 1166
v n17
= 169 2687
imp 2688 89
all 2689
imp 2690 89
imp 2691 306
all 2692
all 2693
* 2245 5
s 2695
= 311 2696
imp 2697 89
all 2698
imp 2699 89
* 1 2696
+ 2701 248
= 17 2702
imp 2703 89
all 2704
imp 2705 89
imp 2706 89
imp 2700 2707
imp 2708 89
imp 2709 89
imp 2694 2710
imp 2711 89
imp 2712 89
imp 266 2713
imp 2714 89
imp 2715 89
all 2716
imp 2717 89
imp 2718 89
all 2719
imp 2720 89
= 350 2400
imp 2722 89
all 2723
imp 2724 89
+ 2405 127
= 17 2726
imp 2727 89
all 2728
imp 2729 89
imp 2730 89
imp 2725 2731
imp 2732 89
imp 2733 89
imp 2397 2734
imp 2735 89
imp 2736 89
imp 266 2737
imp 2738 89
imp 2739 89
all 2740
imp 2741 89
imp 2742 89
all 2743
imp 2744 89
imp 2745 2177
imp 2746 89
imp 2747 89
imp 2721 2748
imp 2749 89
imp 2750 89
imp 2686 2751
imp 2752 89
imp 2753 89
all 2754
imp 2755 89
imp 2756 89
all 2757
imp 2758 89
imp 2759 89
all 2760
imp 2761 89
imp 2762 89
all 2763
imp 2764 89
imp 2668 2765
imp 2766 89
imp 2684 2767
imp 2768 89
= 2679 127
imp 2770 89
all 2771
imp 2772 89
imp 2773 1471
= 128 341
imp 2775 89
all 2776
imp 2777 89
= 1477 1166
imp 2721 1557
imp 2780 89
imp 2781 89
imp 2779 2782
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
imp 2778 2796
imp 2797 89
imp 2774 2798
imp 2799 89
+ 1931 1
= 2801 312
imp 2802 89
all 2803
imp 2804 89
imp 2805 191
= 2373 1053
imp 2807 89
all 2808
imp 2809 89
= 2685 1167
s 2687
= 169 2812
imp 2813 89
all 2814
imp 2815 89
imp 2816 306
all 2817
all 2818
s 2245
* 2820 5
s 2821
= 311 2822
imp 2823 89
all 2824
imp 2825 89
* 1 2822
+ 2827 248
= 17 2828
imp 2829 89
all 2830
imp 2831 89
imp 2832 89
imp 2826 2833
imp 2834 89
imp 2835 89
imp 2819 2836
imp 2837 89
imp 2838 89
imp 266 2839
imp 2840 89
imp 2841 89
all 2842
imp 2843 89
imp 2844 89
all 2845
imp 2846 89
imp 2745 1628
imp 2848 89
imp 2849 89
imp 2847 2850
imp 2851 89
imp 2852 89
imp 2811 2853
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
imp 2864 89
all 2865
imp 2866 89
imp 2810 2867
imp 2868 89
imp 2806 2869
imp 2870 89
= 541 314
imp 2872 89
imp 2871 2873
imp 2874 89
imp 2875 89
imp 2800 2876
imp 2877 89
imp 2878 89
imp 2769 2879
imp 2880 89
imp 2881 89
imp 2678 2882
imp 2883 89
imp 2884 89
all 2885
imp 2886 89
imp 2887 89
all 2888
imp 2889 89
imp 2890 89
all 2891
imp 2892 89
imp 2893 89
all 2894
imp 2895 89
s 390
+ 2897 1
= 2898 248
imp 2899 89
all 2900
imp 2901 89
imp 2902 191
+ 248 1
= 2904 390
imp 2905 89
all 2906
imp 2907 89
+ 312 112
= 2909 1053
= 169 2398
imp 2911 89
all 2912
imp 2913 89
imp 2914 306
all 2915
all 2916
s 1167
* 2918 5
s 2919
= 311 2920
imp 2921 89
all 2922
imp 2923 89
* 1 2920
+ 2925 248
= 17 2926
imp 2927 89
all 2928
imp 2929 89
imp 2930 89
imp 2924 2931
imp 2932 89
imp 2933 89
imp 2917 2934
imp 2935 89
imp 2936 89
imp 266 2937
imp 2938 89
imp 2939 89
all 2940
imp 2941 89
imp 2942 89
all 2943
imp 2944 89
= 350 1488
imp 2946 89
all 2947
imp 2948 89
+ 1493 127
= 17 2950
imp 2951 89
all 2952
imp 2953 89
imp 2954 89
imp 2949 2955
imp 2956 89
imp 2957 89
imp 1485 2958
imp 2959 89
imp 2960 89
imp 266 2961
imp 2962 89
imp 2963 89
all 2964
imp 2965 89
imp 2966 89
all 2967
imp 2968 89
imp 2969 1628
imp 2970 89
imp 2971 89
imp 2945 2972
imp 2973 89
imp 2974 89
imp 2910 2975
imp 2976 89
imp 2977 89
all 2978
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
imp 2908 2989
imp 2990 89
imp 2903 2991
imp 2992 89
imp 2993 89
all 2994
= 2234 17
imp 2996 89
all 2997
imp 2998 89
imp 2999 191
= 25 352
imp 3001 89
all 3002
imp 3003 89
= 1043 1521
imp 2280 1745
imp 3006 89
imp 3007 89
imp 3005 3008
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
imp 3004 3022
imp 3023 89
imp 3000 3024
imp 3025 89
imp 3026 89
all 3027
imp 3028 89
spec 2051 349 2156
spec 3029 112 3030
= 2670 267
imp 3032 89
all 3033
imp 3034 89
= 2909 341
imp 3035 3036
+ 267 1
= 3038 341
imp 3039 89
all 3040
imp 3041 89
imp 3042 2165
imp 3043 89
imp 3037 3044
imp 3045 89
+ 1521 1
= 3047 341
imp 3048 89
all 3049
imp 3050 89
imp 3051 2170
+ 1166 112
= 3053 1129
v n18
= 169 3055
imp 3056 89
all 3057
imp 3058 89
imp 3059 306
all 3060
all 3061
* 2517 5
s 3063
= 311 3064
imp 3065 89
all 3066
imp 3067 89
* 1 3064
+ 3069 248
= 17 3070
imp 3071 89
all 3072
imp 3073 89
imp 3074 89
imp 3068 3075
imp 3076 89
imp 3077 89
imp 3062 3078
imp 3079 89
imp 3080 89
imp 266 3081
imp 3082 89
imp 3083 89
all 3084
imp 3085 89
imp 3086 89
all 3087
imp 3088 89
= 350 2696
imp 3090 89
all 3091
imp 3092 89
+ 2701 127
= 17 3094
imp 3095 89
all 3096
imp 3097 89
imp 3098 89
imp 3093 3099
imp 3100 89
imp 3101 89
imp 2694 3102
imp 3103 89
imp 3104 89
imp 266 3105
imp 3106 89
imp 3107 89
all 3108
imp 3109 89
imp 3110 89
all 3111
imp 3112 89
imp 3113 2177
imp 3114 89
imp 3115 89
imp 3089 3116
imp 3117 89
imp 3118 89
imp 3054 3119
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
imp 3035 3133
imp 3134 89
imp 3052 3135
imp 3136 89
= 3047 127
imp 3138 89
all 3139
imp 3140 89
imp 3141 1471
= 128 267
imp 3143 89
all 3144
imp 3145 89
= 1477 1129
imp 3089 1557
imp 3148 89
imp 3149 89
imp 3147 3150
imp 3151 89
imp 3152 89
all 3153
imp 3154 89
imp 3155 89
all 3156
imp 3157 89
imp 3158 89
all 3159
imp 3160 89
imp 3161 89
all 3162
imp 3163 89
imp 3146 3164
imp 3165 89
imp 3142 3166
imp 3167 89
+ 1597 1
= 3169 341
imp 3170 89
all 3171
imp 3172 89
imp 3173 191
= 2670 1521
imp 3175 89
all 3176
imp 3177 89
= 3053 1130
s 3055
= 169 3180
imp 3181 89
all 3182
imp 3183 89
imp 3184 306
all 3185
all 3186
s 2517
* 3188 5
s 3189
= 311 3190
imp 3191 89
all 3192
imp 3193 89
* 1 3190
+ 3195 248
= 17 3196
imp 3197 89
all 3198
imp 3199 89
imp 3200 89
imp 3194 3201
imp 3202 89
imp 3203 89
imp 3187 3204
imp 3205 89
imp 3206 89
imp 266 3207
imp 3208 89
imp 3209 89
all 3210
imp 3211 89
imp 3212 89
all 3213
imp 3214 89
imp 3113 1628
imp 3216 89
imp 3217 89
imp 3215 3218
imp 3219 89
imp 3220 89
imp 3179 3221
imp 3222 89
imp 3223 89
all 3224
imp 3225 89
imp 3226 89
all 3227
imp 3228 89
imp 3229 89
all 3230
imp 3231 89
imp 3232 89
all 3233
imp 3234 89
imp 3178 3235
imp 3236 89
imp 3174 3237
imp 3238 89
= 541 1054
imp 3240 89
imp 3239 3241
imp 3242 89
imp 3243 89
imp 3168 3244
imp 3245 89
imp 3246 89
imp 3137 3247
imp 3248 89
imp 3249 89
imp 3046 3250
imp 3251 89
imp 3252 89
all 3253
imp 3254 89
imp 3255 89
all 3256
imp 3257 89
imp 3258 89
all 3259
imp 3260 89
imp 3261 89
all 3262
imp 3263 89
+ 351 389
= 3265 312
imp 2668 3266
= 389 0
imp 2674 3268
imp 3269 89
imp 3267 3270
imp 3271 89
= 2679 351
imp 3273 89
all 3274
imp 3275 89
imp 3276 1471
= 2160 341
imp 3278 89
all 3279
imp 3280 89
= 2388 1166
imp 2449 1554
imp 3283 89
imp 3284 89
imp 2721 3285
imp 3286 89
imp 3287 89
imp 3282 3288
imp 3289 89
imp 3290 89
all 3291
imp 3292 89
imp 3293 89
all 3294
imp 3295 89
imp 3296 89
all 3297
imp 3298 89
imp 3299 89
all 3300
imp 3301 89
imp 3281 3302
imp 3303 89
imp 3277 3304
imp 3305 89
* 390 1
= 3307 314
imp 3308 89
imp 2871 3309
imp 3310 89
imp 3311 89
imp 3306 3312
imp 3313 89
imp 3314 89
imp 2769 3315
imp 3316 89
imp 3317 89
imp 3272 3318
imp 3319 89
imp 3320 89
all 3321
imp 3322 89
imp 3323 89
all 3324
imp 3325 89
imp 3326 89
all 3327
imp 3328 89
spec 3262 112 2156
+ 389 248
= 3331 351
imp 2371 3332
= 248 0
imp 2377 3334
imp 3335 89
imp 3333 3336
imp 3337 89
imp 2386 1112
imp 2449 1200
imp 3340 89
imp 3341 89
imp 2425 3342
imp 3343 89
imp 3344 89
imp 2389 3345
imp 3346 89
imp 3347 89
all 3348
imp 3349 89
imp 3350 89
all 3351
imp 3352 89
imp 3353 89
all 3354
imp 3355 89
imp 3356 89
all 3357
imp 3358 89
imp 2371 3359
imp 3360 89
imp 3339 3361
imp 3362 89
= 2382 389
imp 3364 89
all 3365
imp 3366 89
imp 3367 1471
= 1114 312
imp 3369 89
all 3370
imp 3371 89
= 1119 1045
imp 1194 1554
imp 3374 89
imp 3375 89
imp 2425 3376
imp 3377 89
imp 3378 89
imp 3373 3379
imp 3380 89
imp 3381 89
all 3382
imp 3383 89
imp 3384 89
all 3385
imp 3386 89
imp 3387 89
all 3388
imp 3389 89
imp 3390 89
all 3391
imp 3392 89
imp 3372 3393
imp 3394 89
imp 3368 3395
imp 3396 89
* 310 1
= 3398 353
imp 3399 89
imp 2576 3400
imp 3401 89
imp 3402 89
imp 3397 3403
imp 3404 89
imp 3405 89
imp 3363 3406
imp 3407 89
imp 3408 89
imp 3338 3409
imp 3410 89
imp 3411 89
all 3412
imp 3413 89
imp 3414 89
all 3415
imp 3416 89
spec 3327 17 2156
= 1696 389
imp 1118 3419
imp 2164 1112
imp 3421 89
imp 3420 3422
imp 3423 89
imp 1111 2165
* 59 351
= 3426 17
imp 3427 89
imp 417 3428
imp 3429 89
imp 3430 89
imp 1194 3431
imp 3432 89
imp 3433 89
imp 1157 3434
imp 3435 89
imp 3436 89
imp 1120 3437
imp 3438 89
imp 3439 89
all 3440
imp 3441 89
imp 3442 89
all 3443
imp 3444 89
imp 3445 89
all 3446
imp 3447 89
imp 3448 89
all 3449
imp 3450 89
imp 1118 3451
imp 3452 89
imp 3425 3453
imp 3454 89
= 1107 248
imp 3456 89
all 3457
imp 3458 89
imp 3459 2170
= 2904 351
imp 3461 89
all 3462
imp 3463 89
= 2909 267
imp 2969 2177
imp 3466 89
imp 3467 89
imp 1157 3468
imp 3469 89
imp 3470 89
imp 3465 3471
imp 3472 89
imp 3473 89
all 3474
imp 3475 89
imp 3476 89
all 3477
imp 3478 89
imp 3479 89
all 3480
imp 3481 89
imp 3482 89
all 3483
imp 3484 89
imp 3464 3485
imp 3486 89
imp 3460 3487
imp 3488 89
* 390 17
= 799 3490
imp 3491 89
imp 2304 3492
imp 3493 89
imp 3494 89
imp 3489 3495
imp 3496 89
imp 3497 89
imp 3455 3498
imp 3499 89
imp 3500 89
imp 3424 3501
imp 3502 89
imp 3503 89
all 3504
imp 3505 89
spec 3415 5 2156
= 2904 389
imp 3508 89
all 3509
imp 3510 89
imp 3511 249
= 1114 248
imp 3513 89
all 3514
imp 3515 89
imp 3516 2165
imp 3517 89
imp 3512 3518
imp 3519 89
= 2604 248
imp 3521 89
all 3522
imp 3523 89
imp 3524 2170
imp 2638 3468
imp 3526 89
imp 3527 89
imp 3036 3528
imp 3529 89
imp 3530 89
all 3531
imp 3532 89
imp 3533 89
all 3534
imp 3535 89
imp 3536 89
all 3537
imp 3538 89
imp 3539 89
all 3540
imp 3541 89
imp 3511 3542
imp 3543 89
imp 3525 3544
imp 3545 89
= 2604 127
imp 3547 89
all 3548
imp 3549 89
imp 3550 1471
= 128 389
imp 3552 89
all 3553
imp 3554 89
= 1477 341
imp 2638 1557
imp 3557 89
imp 3558 89
imp 3556 3559
imp 3560 89
imp 3561 89
all 3562
imp 3563 89
imp 3564 89
all 3565
imp 3566 89
imp 3567 89
all 3568
imp 3569 89
imp 3570 89
all 3571
imp 3572 89
imp 3555 3573
imp 3574 89
imp 3551 3575
imp 3576 89
= 541 1386
imp 3578 89
imp 2993 3579
imp 3580 89
imp 3581 89
imp 3577 3582
imp 3583 89
imp 3584 89
imp 3546 3585
imp 3586 89
imp 3587 89
imp 3520 3588
imp 3589 89
spec 3504 1 2156
mp 3520 2156 2156
mp 3546 2156 2156
mp 3577 2156 2156
mp 2993 2156 2156
= 796 1
* 310 17
= 3307 3490
= 1 112
imp 3459 191
imp 1157 2972
imp 3601 89
imp 3602 89
imp 3465 3603
imp 3604 89
imp 3605 89
all 3606
imp 3607 89
imp 3608 89
all 3609
imp 3610 89
imp 3611 89
all 3612
imp 3613 89
imp 3614 89
all 3615
imp 3616 89
imp 3464 3617
imp 3618 89
imp 3600 3619
imp 3620 89
= 112 1
imp 3621 3622
imp 3455 3623
imp 2386 1471
imp 2425 3285
imp 3626 89
imp 3627 89
imp 2389 3628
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
imp 2371 3642
imp 3643 89
imp 3625 3644
imp 3645 89
imp 3367 191
imp 2425 2283
imp 3648 89
imp 3649 89
imp 3373 3650
imp 3651 89
imp 3652 89
all 3653
imp 3654 89
imp 3655 89
all 3656
imp 3657 89
imp 3658 89
all 3659
imp 3660 89
imp 3661 89
all 3662
imp 3663 89
imp 3372 3664
imp 3665 89
imp 3647 3666
imp 3667 89
imp 3668 104
imp 3646 3669
all 3670
= 248 247
= 389 2904
imp 2683 1471
imp 2745 1554
imp 3675 89
imp 3676 89
imp 2721 3677
imp 3678 89
imp 3679 89
imp 2686 3680
imp 3681 89
imp 3682 89
all 3683
imp 3684 89
imp 3685 89
all 3686
imp 3687 89
imp 3688 89
all 3689
imp 3690 89
imp 3691 89
all 3692
imp 3693 89
imp 2668 3694
imp 3695 89
imp 3674 3696
imp 3697 89
= 2679 112
imp 3699 89
all 3700
imp 3701 89
imp 3702 191
= 113 341
imp 3704 89
all 3705
imp 3706 89
= 1781 1166
imp 2721 1858
imp 3709 89
imp 3710 89
imp 3708 3711
imp 3712 89
imp 3713 89
all 3714
imp 3715 89
imp 3716 89
all 3717
imp 3718 89
imp 3719 89
all 3720
imp 3721 89
imp 3722 89
all 3723
imp 3724 89
imp 3707 3725
imp 3726 89
imp 3703 3727
imp 3728 89
imp 3729 104
imp 3698 3730
all 3731
all 3732
imp 3673 3733
= 351 8
= 3047 112
imp 3736 89
all 3737
imp 3738 89
imp 3739 191
= 113 267
imp 3741 89
all 3742
imp 3743 89
= 1781 1129
imp 3089 1858
imp 3746 89
imp 3747 89
imp 3745 3748
imp 3749 89
imp 3750 89
all 3751
imp 3752 89
imp 3753 89
all 3754
imp 3755 89
imp 3756 89
all 3757
imp 3758 89
imp 3759 89
all 3760
imp 3761 89
imp 3744 3762
imp 3763 89
imp 3740 3764
imp 3765 89
imp 3766 104
imp 3168 3767
all 3768
all 3769
imp 3735 3770
all 3771
mp 2138 2156 2156
spec 2137 248 3773
spec 3772 127 3774
spec 3734 112 3775
= 1 1696
refl 247
law 3778
subst 3777 247 248 2156 3779
mp 3672 3776 3780
spec 3671 17 3781
spec 3624 5 3782
mp 3546 3783 2156
mp 3577 3784 2156
refl 17
law 3786
subst 3599 17 5 3785 3787
refl 1386
law 3789
subst 3598 5 17 3788 3790
* 390 112
= 799 3792
imp 2304 3793
imp 3455 3794
imp 3419 3795
imp 2576 3399
imp 3646 3797
imp 3332 3798
all 3799
+ 351 17
= 3801 312
= 1413 314
imp 2871 3803
imp 3698 3804
imp 3802 3805
all 3806
all 3807
= 2053 341
= 3169 127
imp 3810 89
all 3811
imp 3812 89
imp 3813 191
= 128 1521
imp 3815 89
all 3816
imp 3817 89
= 1477 1130
imp 3215 2067
imp 3820 89
imp 3821 89
imp 3819 3822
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
imp 3818 3836
imp 3837 89
imp 3814 3838
imp 3839 89
= 1413 1054
imp 3840 3841
imp 3168 3842
imp 3809 3843
all 3844
all 3845
all 3846
mp 2097 2156 2156
spec 2096 248 3848
spec 3847 127 3849
spec 3808 112 3850
spec 3800 17 3851
spec 3796 1 3852
mp 249 3853 2156
mp 3546 3854 2156
mp 2993 3855 2156
subst 3596 3597 1386 3791 3856
mp 3578 3595 3857
intro 3858
mp 3581 3594 3859
intro 3860
mp 3584 3593 3861
intro 3862
mp 3587 3592 3863
intro 3864
mp 3590 3591 3865
intro 3866
mp 3506 3507 3867
intro 3868
mp 3417 3418 3869
intro 3870
mp 3329 3330 3871
intro 3872
mp 3264 2156 3873
intro 3874
gen 3875
mp 2995 3031 3876
intro 3877
dne 3878
mp 2896 2156 3879
intro 3880
gen 3881
mp 2603 2664 3882
intro 3883
dne 3884
mp 2601 2156 3885
intro 3886
gen 3887
mp 2331 2367 3888
intro 3889
dne 3890
intro 3891
mp 235 2156 2156
intro 3893
intro 3894
mp 238 2156 3895
intro 3896
dne 3897
mp 234 3898 2156
mp 201 3892 3899
mp 2329 2156 3900
intro 3901
gen 3902
mp 241 2158 3903
intro 3904
dne 3905
intro 3906
gen 3907
gen 3908
intro 3909
intro 3910
intro 3911
intro 2156
mp 2139 3912 3913
intro 3914
mp 2098 3915 3913
intro 3916
s 387
+ 3918 1
= 3919 17
imp 3920 89
all 3921
imp 3922 89
imp 3923 191
= 25 387
imp 3925 89
all 3926
imp 3927 89
= 1043 390
= 311 1933
imp 3930 89
all 3931
imp 3932 89
+ 1938 248
= 17 3934
imp 3935 89
all 3936
imp 3937 89
imp 3938 89
imp 3933 3939
imp 3940 89
imp 3941 89
imp 1930 3942
imp 3943 89
imp 3944 89
imp 266 3945
imp 3946 89
imp 3947 89
all 3948
imp 3949 89
imp 3950 89
all 3951
imp 3952 89
imp 3953 1745
imp 3954 89
imp 3955 89
imp 3929 3956
imp 3957 89
imp 3958 89
all 3959
imp 3960 89
imp 3961 89
all 3962
imp 3963 89
imp 3964 89
all 3965
imp 3966 89
imp 3967 89
all 3968
imp 3969 89
imp 3928 3970
imp 3971 89
imp 3924 3972
imp 3973 89
imp 3974 89
all 3975
imp 3976 89
all 3977
imp 2051 3978
all 3979
imp 479 191
= 25 0
imp 3982 89
all 3983
imp 3984 89
= 1043 0
= 311 253
imp 3987 89
all 3988
imp 3989 89
+ 258 248
= 17 3991
imp 3992 89
all 3993
imp 3994 89
imp 3995 89
imp 3990 3996
imp 3997 89
imp 3998 89
imp 457 3999
imp 4000 89
imp 4001 89
imp 266 4002
imp 4003 89
imp 4004 89
all 4005
imp 4006 89
imp 4007 89
all 4008
imp 4009 89
imp 4010 1745
imp 4011 89
imp 4012 89
imp 3986 4013
imp 4014 89
imp 4015 89
all 4016
imp 4017 89
imp 4018 89
all 4019
imp 4020 89
imp 4021 89
all 4022
imp 4023 89
imp 4024 89
all 4025
imp 4026 89
imp 3985 4027
imp 4028 89
imp 3981 4029
imp 4030 89
imp 4031 89
all 4032
imp 4033 89
all 4034
ind 2051
imp 483 245
imp 216 89
all 4038
imp 4039 89
= 247 0
imp 4010 426
imp 4042 89
imp 4043 89
imp 4041 4044
imp 4045 89
imp 4046 89
all 4047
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
imp 4040 4058
imp 4059 89
imp 4037 4060
imp 4061 89
spec 4032 0 2156
imp 483 4062
spec 449 0 2156
spec 4064 1 4065
= 0 1
imp 4067 89
imp 4068 483
imp 97 4069
spec 210 0 2156
spec 4070 1 4071
spec 97 1 2156
mp 97 4072 4073
refl 0
law 4075
subst 191 0 1 2156 4076
mp 191 2156 4077
intro 4078
mp 4068 4074 4079
mp 483 4066 4080
mp 4062 4063 4081
intro 4082
mp 4034 2156 4083
intro 4084
imp 483 1241
imp 4010 1890
imp 4087 89
imp 4088 89
imp 4041 4089
imp 4090 89
imp 4091 89
all 4092
imp 4093 89
imp 4094 89
all 4095
imp 4096 89
imp 4097 89
all 4098
imp 4099 89
imp 4100 89
all 4101
imp 4102 89
imp 4040 4103
imp 4104 89
imp 4086 4105
imp 4106 89
spec 4032 51 2156
= 1 5
refl 1
law 4110
subst 4109 1 0 2156 4111
spec 1322 0 2156
subst 4107 0 1 4112 4113
mp 4107 4108 4114
intro 4115
mp 4034 2156 4116
intro 4117
mp 192 4085 4118
intro 4119
dne 4120
gen 4121
mp 4035 4036 4122
spec 198 1 2156
mp 192 4124 2156
= 1983 112
imp 4126 89
all 4127
imp 4128 89
imp 4129 191
= 113 349
imp 4131 89
all 4132
imp 4133 89
= 1781 352
imp 2017 1858
imp 4136 89
imp 4137 89
imp 4135 4138
imp 4139 89
imp 4140 89
all 4141
imp 4142 89
imp 4143 89
all 4144
imp 4145 89
imp 4146 89
all 4147
imp 4148 89
imp 4149 89
all 4150
imp 4151 89
imp 4134 4152
imp 4153 89
imp 4130 4154
imp 4155 89
imp 4156 89
all 4157
imp 4158 89
= 350 17
imp 4160 89
all 4161
imp 4162 89
imp 4163 191
= 1043 351
imp 1806 1745
imp 4166 89
imp 4167 89
imp 4165 4168
imp 4169 89
imp 4170 89
all 4171
imp 4172 89
imp 4173 89
all 4174
imp 4175 89
imp 4176 89
all 4177
imp 4178 89
imp 4179 89
all 4180
imp 4181 89
imp 2143 4182
imp 4183 89
imp 4164 4184
imp 4185 89
imp 4186 89
all 4187
spec 2365 1 2156
imp 2088 89
all 4190
imp 4191 89
= 311 387
imp 4193 89
all 4194
imp 4195 89
imp 4196 191
= 388 248
imp 4198 89
all 4199
imp 4200 89
= 1922 312
imp 1513 1961
imp 4203 89
imp 4204 89
imp 4202 4205
imp 4206 89
imp 4207 89
all 4208
imp 4209 89
imp 4210 89
all 4211
imp 4212 89
imp 4213 89
all 4214
imp 4215 89
imp 4216 89
all 4217
imp 4218 89
imp 4201 4219
imp 4220 89
imp 4197 4221
imp 4222 89
imp 4223 89
all 4224
spec 2662 6 2156
imp 2995 89
imp 2058 216
imp 1548 1702
imp 4229 89
imp 4230 89
imp 1695 4231
imp 4232 89
imp 4233 89
imp 2064 4234
imp 4235 89
imp 4236 89
all 4237
imp 4238 89
imp 4239 89
all 4240
imp 4241 89
imp 4242 89
all 4243
imp 4244 89
imp 4245 89
all 4246
imp 4247 89
imp 2063 4248
imp 4249 89
imp 4228 4250
imp 4251 89
spec 2994 8 2156
= 2898 5
imp 4254 89
all 4255
imp 4256 89
= 18 0
imp 4257 4258
= 8 390
imp 4260 89
all 4261
imp 4262 89
= 247 1053
* 59 3331
= 4265 17
imp 4266 89
imp 417 4267
imp 4268 89
imp 4269 89
imp 379 4270
imp 4271 89
imp 4272 89
imp 2945 4273
imp 4274 89
imp 4275 89
imp 4264 4276
imp 4277 89
imp 4278 89
all 4279
imp 4280 89
imp 4281 89
all 4282
imp 4283 89
imp 4284 89
all 4285
imp 4286 89
imp 4287 89
all 4288
imp 4289 89
imp 4263 4290
imp 4291 89
imp 4259 4292
imp 4293 89
= 1 127
refl 112
law 4296
subst 4295 112 168 2156 4297
imp 2103 1471
imp 1513 1833
imp 4300 89
imp 4301 89
imp 2109 4302
imp 4303 89
imp 4304 89
all 4305
imp 4306 89
imp 4307 89
all 4308
imp 4309 89
imp 4310 89
all 4311
imp 4312 89
imp 4313 89
all 4314
imp 4315 89
imp 2108 4316
imp 4317 89
imp 4299 4318
imp 4319 89
imp 3550 2170
imp 1548 2177
imp 4322 89
imp 4323 89
imp 2638 4324
imp 4325 89
imp 4326 89
imp 3556 4327
imp 4328 89
imp 4329 89
all 4330
imp 4331 89
imp 4332 89
all 4333
imp 4334 89
imp 4335 89
all 4336
imp 4337 89
imp 4338 89
all 4339
imp 4340 89
imp 3555 4341
imp 4342 89
imp 4321 4343
imp 4344 89
= 2604 349
imp 4346 89
all 4347
imp 4348 89
imp 4349 191
= 350 389
imp 4351 89
all 4352
imp 4353 89
= 1588 341
imp 2638 1631
imp 4356 89
imp 4357 89
imp 4355 4358
imp 4359 89
imp 4360 89
all 4361
imp 4362 89
imp 4363 89
all 4364
imp 4365 89
imp 4366 89
all 4367
imp 4368 89
imp 4369 89
all 4370
imp 4371 89
imp 4354 4372
imp 4373 89
imp 4350 4374
imp 4375 89
= 2898 349
imp 4377 89
all 4378
imp 4379 89
imp 4380 3982
= 350 390
imp 4382 89
all 4383
imp 4384 89
= 1588 1053
+ 389 127
* 59 4387
= 4388 17
imp 4389 89
imp 417 4390
imp 4391 89
imp 4392 89
imp 1624 4393
imp 4394 89
imp 4395 89
imp 2945 4396
imp 4397 89
imp 4398 89
imp 4386 4399
imp 4400 89
imp 4401 89
all 4402
imp 4403 89
imp 4404 89
all 4405
imp 4406 89
imp 4407 89
all 4408
imp 4409 89
imp 4410 89
all 4411
imp 4412 89
imp 4385 4413
imp 4414 89
imp 4381 4415
imp 4416 89
imp 4376 4417
imp 4345 4418
imp 3459 1471
imp 2969 1554
imp 4421 89
imp 4422 89
imp 1157 4423
imp 4424 89
imp 4425 89
imp 3465 4426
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
imp 4437 89
all 4438
imp 4439 89
imp 3464 4440
imp 4441 89
imp 4420 4442
imp 4443 89
= 1107 310
imp 4445 89
all 4446
imp 4447 89
imp 4448 191
= 311 351
imp 4450 89
all 4451
imp 4452 89
+ 313 112
= 4454 267
= 350 1670
imp 4456 89
all 4457
imp 4458 89
+ 1675 127
= 17 4460
imp 4461 89
all 4462
imp 4463 89
imp 4464 89
imp 4459 4465
imp 4466 89
imp 4467 89
imp 1667 4468
imp 4469 89
imp 4470 89
imp 266 4471
imp 4472 89
imp 4473 89
all 4474
imp 4475 89
imp 4476 89
all 4477
imp 4478 89
imp 4479 1628
imp 4480 89
imp 4481 89
imp 1157 4482
imp 4483 89
imp 4484 89
imp 4455 4485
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
imp 4496 89
all 4497
imp 4498 89
imp 4453 4499
imp 4500 89
imp 4449 4501
imp 4502 89
= 2234 310
imp 4504 89
all 4505
imp 4506 89
imp 4507 216
= 311 352
imp 4509 89
all 4510
imp 4511 89
= 4454 1521
imp 4479 1702
imp 4514 89
imp 4515 89
imp 2280 4516
imp 4517 89
imp 4518 89
imp 4513 4519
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
imp 4512 4533
imp 4534 89
imp 4508 4535
imp 4536 89
imp 4503 4537
imp 4444 4538
all 4539
= 2382 112
imp 4541 89
all 4542
imp 4543 89
imp 4544 1471
= 113 312
imp 4546 89
all 4547
imp 4548 89
= 1781 1045
imp 2425 1833
imp 4551 89
imp 4552 89
imp 4550 4553
imp 4554 89
imp 4555 89
all 4556
imp 4557 89
imp 4558 89
all 4559
imp 4560 89
imp 4561 89
all 4562
imp 4563 89
imp 4564 89
all 4565
imp 4566 89
imp 4549 4567
imp 4568 89
imp 4545 4569
imp 4570 89
= 2382 387
imp 4572 89
all 4573
imp 4574 89
imp 4575 191
= 388 312
imp 4577 89
all 4578
imp 4579 89
= 1922 1045
imp 2425 1961
imp 4582 89
imp 4583 89
imp 4581 4584
imp 4585 89
imp 4586 89
all 4587
imp 4588 89
imp 4589 89
all 4590
imp 4591 89
imp 4592 89
all 4593
imp 4594 89
imp 4595 89
all 4596
imp 4597 89
imp 4580 4598
imp 4599 89
imp 4576 4600
imp 4601 89
= 2506 387
imp 4603 89
all 4604
imp 4605 89
imp 4606 216
= 388 313
imp 4608 89
all 4609
imp 4610 89
= 1922 1486
imp 2552 2020
imp 4613 89
imp 4614 89
imp 4612 4615
imp 4616 89
imp 4617 89
all 4618
imp 4619 89
imp 4620 89
all 4621
imp 4622 89
imp 4623 89
all 4624
imp 4625 89
imp 4626 89
all 4627
imp 4628 89
imp 4611 4629
imp 4630 89
imp 4607 4631
imp 4632 89
imp 4602 4633
imp 4571 4634
all 4635
all 4636
spec 2046 127 2156
spec 4637 17 4638
spec 4540 5 4639
spec 4419 1 4640
mp 4320 4641 2156
mp 4223 4642 2156
subst 4294 168 112 4298 4643
mp 4252 4253 4644
intro 4645
mp 4227 2156 4646
intro 4647
gen 4648
mp 4225 4226 4649
intro 4650
dne 4651
mp 4192 2156 4652
intro 4653
gen 4654
mp 4188 4189 4655
intro 4656
dne 4657
mp 4159 2156 4658
intro 4659
gen 4660
mp 196 4125 4661
intro 4662
dne 4663
mp 3977 2156 4664
intro 4665
+ 290 1
= 4667 5
imp 4668 89
all 4669
imp 4670 89
imp 4671 1241
= 8 168
imp 4673 89
all 4674
imp 4675 89
= 247 310
= 169 1521
imp 4678 89
all 4679
imp 4680 89
imp 4681 306
all 4682
all 4683
* 2505 5
s 4685
= 311 4686
imp 4687 89
all 4688
imp 4689 89
* 1 4686
+ 4691 248
= 17 4692
imp 4693 89
all 4694
imp 4695 89
imp 4696 89
imp 4690 4697
imp 4698 89
imp 4699 89
imp 4684 4700
imp 4701 89
imp 4702 89
imp 266 4703
imp 4704 89
imp 4705 89
all 4706
imp 4707 89
imp 4708 89
all 4709
imp 4710 89
imp 4711 1890
imp 4712 89
imp 4713 89
imp 4677 4714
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
imp 4676 4728
imp 4729 89
imp 4672 4730
imp 4731 89
spec 3975 51 2156
= 3919 5
imp 4734 89
all 4735
imp 4736 89
imp 4737 1241
= 8 387
imp 4739 89
all 4740
imp 4741 89
= 247 390
imp 3953 1890
imp 4744 89
imp 4745 89
imp 4743 4746
imp 4747 89
imp 4748 89
all 4749
imp 4750 89
imp 4751 89
all 4752
imp 4753 89
imp 4754 89
all 4755
imp 4756 89
imp 4757 89
all 4758
imp 4759 89
imp 4742 4760
imp 4761 89
imp 4738 4762
imp 4763 89
spec 1322 6 2156
subst 4764 0 1 4112 4765
mp 4732 4733 4766
intro 4767
mp 3977 2156 4768
intro 4769
mp 192 4666 4770
intro 4771
dne 4772
gen 4773
intro 4774
gen 4775
mp 3980 4123 4776
mp 2052 3917 4777
intro 4778
imp 1775 89
= 112 17
imp 4781 89
= 17 112
imp 4783 89
imp 3622 89
= 350 5
imp 4786 89
all 4787
imp 4788 89
imp 4785 4789
imp 863 4790
spec 210 17 2156
spec 4791 112 4792
= 311 5
imp 4794 89
all 4795
imp 4796 89
imp 4797 89
= 8 248
imp 4799 89
all 4800
imp 4801 89
imp 4798 4802
spec 1326 112 2156
spec 4803 17 4804
mp 4780 4805 2156
mp 1780 4793 4806
subst 3599 17 112 2156 3787
mp 4781 2156 4808
intro 4809
mp 4784 4807 4810
imp 1658 4258
imp 1624 4270
imp 4813 89
imp 4814 89
imp 1695 4815
imp 4816 89
imp 4817 89
imp 1660 4818
imp 4819 89
imp 4820 89
all 4821
imp 4822 89
imp 4823 89
all 4824
imp 4825 89
imp 4826 89
all 4827
imp 4828 89
imp 4829 89
all 4830
imp 4831 89
imp 795 4832
imp 4833 89
imp 4812 4834
imp 4835 89
imp 1582 1471
imp 1624 1554
imp 4838 89
imp 4839 89
imp 1513 4840
imp 4841 89
imp 4842 89
imp 1589 4843
imp 4844 89
imp 4845 89
all 4846
imp 4847 89
imp 4848 89
all 4849
imp 4850 89
imp 4851 89
all 4852
imp 4853 89
imp 4854 89
all 4855
imp 4856 89
imp 1587 4857
imp 4858 89
imp 4837 4859
imp 4860 89
imp 1470 2170
imp 1513 4324
imp 4863 89
imp 4864 89
imp 1478 4865
imp 4866 89
imp 4867 89
all 4868
imp 4869 89
imp 4870 89
all 4871
imp 4872 89
imp 4873 89
all 4874
imp 4875 89
imp 4876 89
all 4877
imp 4878 89
imp 1476 4879
imp 4880 89
imp 4862 4881
imp 4882 89
+ 349 5
= 4884 248
imp 3524 2165
imp 2969 3431
imp 4887 89
imp 4888 89
imp 2638 4889
imp 4890 89
imp 4891 89
imp 3036 4892
imp 4893 89
imp 4894 89
all 4895
imp 4896 89
imp 4897 89
all 4898
imp 4899 89
imp 4900 89
all 4901
imp 4902 89
imp 4903 89
all 4904
imp 4905 89
imp 3511 4906
imp 4907 89
imp 4886 4908
imp 4909 89
= 2604 310
imp 4911 89
all 4912
imp 4913 89
imp 4914 191
= 311 389
imp 4916 89
all 4917
imp 4918 89
= 4454 341
imp 2638 4482
imp 4921 89
imp 4922 89
imp 4920 4923
imp 4924 89
imp 4925 89
all 4926
imp 4927 89
imp 4928 89
all 4929
imp 4930 89
imp 4931 89
all 4932
imp 4933 89
imp 4934 89
all 4935
imp 4936 89
imp 4919 4937
imp 4938 89
imp 4915 4939
imp 4940 89
= 2898 310
imp 4942 89
all 4943
imp 4944 89
= 113 0
imp 4945 4946
= 311 390
imp 4948 89
all 4949
imp 4950 89
= 4454 1053
+ 351 127
* 59 4953
= 4954 17
imp 4955 89
imp 417 4956
imp 4957 89
imp 4958 89
imp 4479 4959
imp 4960 89
imp 4961 89
imp 2945 4962
imp 4963 89
imp 4964 89
imp 4952 4965
imp 4966 89
imp 4967 89
all 4968
imp 4969 89
imp 4970 89
all 4971
imp 4972 89
imp 4973 89
all 4974
imp 4975 89
imp 4976 89
all 4977
imp 4978 89
imp 4951 4979
imp 4980 89
imp 4947 4981
imp 4982 89
imp 4941 4983
imp 4910 4984
imp 4885 4985
+ 310 17
= 4987 389
imp 1111 1471
imp 1157 3376
imp 4990 89
imp 4991 89
imp 1120 4992
imp 4993 89
imp 4994 89
all 4995
imp 4996 89
imp 4997 89
all 4998
imp 4999 89
imp 5000 89
all 5001
imp 5002 89
imp 5003 89
all 5004
imp 5005 89
imp 1118 5006
imp 5007 89
imp 4989 5008
imp 5009 89
= 1107 390
imp 5011 89
all 5012
imp 5013 89
imp 5014 191
= 2604 351
imp 5016 89
all 5017
imp 5018 89
+ 1053 112
= 5020 267
= 350 2920
imp 5022 89
all 5023
imp 5024 89
+ 2925 127
= 17 5026
imp 5027 89
all 5028
imp 5029 89
imp 5030 89
imp 5025 5031
imp 5032 89
imp 5033 89
imp 2917 5034
imp 5035 89
imp 5036 89
imp 266 5037
imp 5038 89
imp 5039 89
all 5040
imp 5041 89
imp 5042 89
all 5043
imp 5044 89
imp 5045 1628
imp 5046 89
imp 5047 89
imp 1157 5048
imp 5049 89
imp 5050 89
imp 5021 5051
imp 5052 89
imp 5053 89
all 5054
imp 5055 89
imp 5056 89
all 5057
imp 5058 89
imp 5059 89
all 5060
imp 5061 89
imp 5062 89
all 5063
imp 5064 89
imp 5019 5065
imp 5066 89
imp 5015 5067
imp 5068 89
= 2234 390
imp 5070 89
all 5071
imp 5072 89
imp 5073 216
= 2604 352
imp 5075 89
all 5076
imp 5077 89
= 5020 1521
imp 5045 1702
imp 5080 89
imp 5081 89
imp 2280 5082
imp 5083 89
imp 5084 89
imp 5079 5085
imp 5086 89
imp 5087 89
all 5088
imp 5089 89
imp 5090 89
all 5091
imp 5092 89
imp 5093 89
all 5094
imp 5095 89
imp 5096 89
all 5097
imp 5098 89
imp 5078 5099
imp 5100 89
imp 5074 5101
imp 5102 89
imp 5069 5103
imp 5010 5104
imp 4988 5105
all 5106
+ 390 17
= 5108 351
= 2382 352
imp 5110 89
all 5111
imp 5112 89
imp 5113 191
= 1107 312
imp 5115 89
all 5116
imp 5117 89
+ 1521 112
= 5119 1045
= 350 2255
imp 5121 89
all 5122
imp 5123 89
+ 2260 127
= 17 5125
imp 5126 89
all 5127
imp 5128 89
imp 5129 89
imp 5124 5130
imp 5131 89
imp 5132 89
imp 2252 5133
imp 5134 89
imp 5135 89
imp 266 5136
imp 5137 89
imp 5138 89
all 5139
imp 5140 89
imp 5141 89
all 5142
imp 5143 89
imp 5144 1628
imp 5145 89
imp 5146 89
imp 2425 5147
imp 5148 89
imp 5149 89
imp 5120 5150
imp 5151 89
imp 5152 89
all 5153
imp 5154 89
imp 5155 89
all 5156
imp 5157 89
imp 5158 89
all 5159
imp 5160 89
imp 5161 89
all 5162
imp 5163 89
imp 5118 5164
imp 5165 89
imp 5114 5166
imp 5167 89
= 2506 352
imp 5169 89
all 5170
imp 5171 89
imp 5172 216
= 1107 313
imp 5174 89
all 5175
imp 5176 89
= 5119 1486
imp 5144 1702
imp 5179 89
imp 5180 89
imp 2552 5181
imp 5182 89
imp 5183 89
imp 5178 5184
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
imp 5177 5198
imp 5199 89
imp 5173 5200
imp 5201 89
imp 5168 5202
imp 3646 5203
imp 5109 5204
all 5205
all 5206
= 1465 312
= 2679 349
imp 5209 89
all 5210
imp 5211 89
imp 5212 191
= 350 341
imp 5214 89
all 5215
imp 5216 89
= 1588 1166
imp 2721 1631
imp 5219 89
imp 5220 89
imp 5218 5221
imp 5222 89
imp 5223 89
all 5224
imp 5225 89
imp 5226 89
all 5227
imp 5228 89
imp 5229 89
all 5230
imp 5231 89
imp 5232 89
all 5233
imp 5234 89
imp 5217 5235
imp 5236 89
imp 5213 5237
imp 5238 89
= 2801 349
imp 5240 89
all 5241
imp 5242 89
imp 5243 216
= 350 1053
imp 5245 89
all 5246
imp 5247 89
= 1588 1167
imp 2847 1705
imp 5250 89
imp 5251 89
imp 5249 5252
imp 5253 89
imp 5254 89
all 5255
imp 5256 89
imp 5257 89
all 5258
imp 5259 89
imp 5260 89
all 5261
imp 5262 89
imp 5263 89
all 5264
imp 5265 89
imp 5248 5266
imp 5267 89
imp 5244 5268
imp 5269 89
imp 5239 5270
imp 2800 5271
imp 5208 5272
all 5273
all 5274
all 5275
spec 1733 127 2156
spec 5276 112 5277
spec 5207 1 5278
spec 5107 17 5279
spec 4986 5 5280
mp 1918 5281 2156
mp 4883 5282 2156
mp 4861 5283 2156
mp 4836 2156 5284
intro 5285
gen 5286
mp 1920 4811 5287
intro 5288
dne 5289
mp 2041 2156 5290
intro 5291
imp 1658 191
imp 1695 1631
imp 5294 89
imp 5295 89
imp 1660 5296
imp 5297 89
imp 5298 89
all 5299
imp 5300 89
imp 5301 89
all 5302
imp 5303 89
imp 5304 89
all 5305
imp 5306 89
imp 5307 89
all 5308
imp 5309 89
imp 795 5310
imp 5311 89
imp 5293 5312
imp 5313 89
= 1 18
= 13 51
= 1 17
= 388 112
imp 5318 89
all 5319
imp 5320 89
imp 5321 1241
= 113 112
imp 5323 89
all 5324
imp 5325 89
= 1781 389
imp 1830 1298
imp 5328 89
imp 5329 89
imp 1080 5330
imp 5331 89
imp 5332 89
imp 5327 5333
imp 5334 89
imp 5335 89
all 5336
imp 5337 89
imp 5338 89
all 5339
imp 5340 89
imp 5341 89
all 5342
imp 5343 89
imp 5344 89
all 5345
imp 5346 89
imp 5326 5347
imp 5348 89
imp 5322 5349
imp 5350 89
imp 5321 1471
imp 1080 1833
imp 5353 89
imp 5354 89
imp 5327 5355
imp 5356 89
imp 5357 89
all 5358
imp 5359 89
imp 5360 89
all 5361
imp 5362 89
imp 5363 89
all 5364
imp 5365 89
imp 5366 89
all 5367
imp 5368 89
imp 5326 5369
imp 5370 89
imp 5352 5371
imp 5372 89
= 350 127
imp 5374 89
all 5375
imp 5376 89
imp 5377 2170
= 128 127
imp 5379 89
all 5380
imp 5381 89
= 1477 351
imp 1806 4324
imp 5384 89
imp 5385 89
imp 5383 5386
imp 5387 89
imp 5388 89
all 5389
imp 5390 89
imp 5391 89
all 5392
imp 5393 89
imp 5394 89
all 5395
imp 5396 89
imp 5397 89
all 5398
imp 5399 89
imp 5382 5400
imp 5401 89
imp 5378 5402
imp 5403 89
imp 5377 191
imp 1806 2067
imp 5406 89
imp 5407 89
imp 5383 5408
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
imp 5382 5422
imp 5423 89
imp 5405 5424
imp 5425 89
= 17 1
imp 5426 5427
imp 5404 5428
= 311 248
imp 5430 89
all 5431
imp 5432 89
imp 5433 1471
= 2904 248
imp 5435 89
all 5436
imp 5437 89
= 2909 312
imp 1513 4423
imp 5440 89
imp 5441 89
imp 5439 5442
imp 5443 89
imp 5444 89
all 5445
imp 5446 89
imp 5447 89
all 5448
imp 5449 89
imp 5450 89
all 5451
imp 5452 89
imp 5453 89
all 5454
imp 5455 89
imp 5438 5456
imp 5457 89
imp 5434 5458
imp 5459 89
imp 5433 191
imp 1513 2972
imp 5462 89
imp 5463 89
imp 5439 5464
imp 5465 89
imp 5466 89
all 5467
imp 5468 89
imp 5469 89
all 5470
imp 5471 89
imp 5472 89
all 5473
imp 5474 89
imp 5475 89
all 5476
imp 5477 89
imp 5438 5478
imp 5479 89
imp 5461 5480
imp 5481 89
imp 5482 104
imp 5460 5483
all 5484
= 2604 112
imp 5486 89
all 5487
imp 5488 89
imp 5489 1471
= 113 389
imp 5491 89
all 5492
imp 5493 89
= 1781 341
imp 2638 1833
imp 5496 89
imp 5497 89
imp 5495 5498
imp 5499 89
imp 5500 89
all 5501
imp 5502 89
imp 5503 89
all 5504
imp 5505 89
imp 5506 89
all 5507
imp 5508 89
imp 5509 89
all 5510
imp 5511 89
imp 5494 5512
imp 5513 89
imp 5490 5514
imp 5515 89
imp 5489 191
imp 2638 1858
imp 5518 89
imp 5519 89
imp 5495 5520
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
imp 5494 5534
imp 5535 89
imp 5517 5536
imp 5537 89
imp 5538 104
imp 5516 5539
all 5540
all 5541
spec 1884 17 2156
spec 5542 17 5543
spec 5485 5 5544
spec 5429 51 5545
= 7 127
imp 5547 89
all 5548
imp 5549 89
imp 5550 2170
= 1477 127
imp 1268 4324
imp 5553 89
imp 5554 89
imp 5552 5555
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
imp 5566 89
all 5567
imp 5568 89
imp 863 5569
imp 5570 89
imp 5551 5571
imp 5572 89
subst 5573 112 17 2156 2156
mp 5373 5546 5574
spec 1911 17 2156
mp 5351 5575 5576
refl 5
law 5578
subst 5317 5 51 5577 5579
= 470 51
imp 1652 191
imp 1582 5582
imp 2659 191
imp 2608 5584
all 5585
spec 1770 112 2156
spec 5586 168 5587
spec 5583 1 5588
= 7 349
imp 5590 89
all 5591
imp 5592 89
subst 4295 112 17 2156 4297
spec 92 168 2156
subst 5593 17 112 5594 5595
mp 1916 5589 5596
mp 1982 5597 2156
subst 4109 1 0 5598 4111
add0 51
law 5600
subst 5581 0 1 5599 5601
subst 5316 51 5 5580 5602
refl 8
law 5604
subst 5315 8 51 5603 5605
imp 5593 1241
= 1588 127
imp 1624 1298
imp 5609 89
imp 5610 89
imp 1268 5611
imp 5612 89
imp 5613 89
imp 5608 5614
imp 5615 89
imp 5616 89
all 5617
imp 5618 89
imp 5619 89
all 5620
imp 5621 89
imp 5622 89
all 5623
imp 5624 89
imp 5625 89
all 5626
imp 5627 89
imp 4789 5628
imp 5629 89
imp 5607 5630
imp 5631 89
= 387 193
refl 168
law 5634
subst 5633 17 112 5594 5635
spec 1911 168 2156
subst 5632 168 387 5636 5637
subst 5314 51 8 5606 5638
mp 2041 2156 5639
intro 5640
mp 4782 5292 5641
intro 5642
dne 5643
mp 2041 2156 5644
intro 5645
= 13 0
imp 1470 191
imp 1513 2067
imp 5649 89
imp 5650 89
imp 1478 5651
imp 5652 89
imp 5653 89
all 5654
imp 5655 89
imp 5656 89
all 5657
imp 5658 89
imp 5659 89
all 5660
imp 5661 89
imp 5662 89
all 5663
imp 5664 89
imp 1476 5665
imp 5666 89
imp 5648 5667
imp 5668 89
imp 5669 191
imp 1470 5670
spec 5586 17 5587
spec 5671 5 5672
mp 1775 5673 2156
mp 1854 5674 2156
subst 5317 5 0 5675 5579
= 2 0
= 113 387
imp 5678 89
all 5679
imp 5680 89
imp 863 4797
imp 1470 5682
= 2604 5
imp 5684 89
all 5685
imp 5686 89
imp 108 5687
imp 2608 5688
all 5689
spec 125 387 2156
spec 5690 17 5691
spec 5683 168 5692
mp 1775 5693 2156
spec 102 17 2156
mp 5681 5694 5695
mp 1916 5589 5696
mp 1982 5697 2156
subst 4109 1 0 5698 4111
add0 0
law 5700
subst 5677 0 1 5699 5701
subst 5647 0 5 5676 5702
subst 5315 8 0 5703 5605
= 1654 5
imp 5705 89
all 5706
imp 5707 89
imp 5708 245
= 8 310
imp 5710 89
all 5711
imp 5712 89
= 247 313
imp 1695 426
imp 5715 89
imp 5716 89
imp 5714 5717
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
imp 5713 5731
imp 5732 89
imp 5709 5733
imp 5734 89
imp 5708 5735
spec 449 387 2156
spec 5736 168 5737
= 1654 6
imp 5739 89
all 5740
imp 5741 89
imp 4797 5742
spec 175 387 2156
spec 5743 17 5744
mp 1775 5745 2156
mp 1987 5738 5746
subst 5314 0 8 5704 5747
mp 2041 2156 5748
intro 5749
mp 4780 5646 5750
intro 5751
dne 5752
intro 5753
intro 5754
gen 5755
gen 5756
gen 5757
gen 5758
mp 2047 4779 5759
intro 5760
spec 1041 1 2156
= 169 17
imp 5763 89
all 5764
imp 5765 89
imp 5766 1241
= 25 17
imp 5768 89
all 5769
imp 5770 89
= 1043 248
imp 1104 1298
imp 5773 89
imp 5774 89
imp 340 5775
imp 5776 89
imp 5777 89
imp 5772 5778
imp 5779 89
imp 5780 89
all 5781
imp 5782 89
imp 5783 89
all 5784
imp 5785 89
imp 5786 89
all 5787
imp 5788 89
imp 5789 89
all 5790
imp 5791 89
imp 5771 5792
imp 5793 89
imp 5767 5794
imp 5795 89
* 52 51
= 5797 1
+ 5 0
= 5799 5
+ 17 0
= 5801 17
= 1293 5
imp 5803 5351
imp 1351 5804
imp 1447 5805
imp 1447 5806
imp 5802 5807
+ 112 0
= 5809 112
= 311 392
imp 5811 89
all 5812
imp 5813 89
+ 397 248
= 17 5815
imp 5816 89
all 5817
imp 5818 89
imp 5819 89
imp 5814 5820
imp 5821 89
imp 5822 89
imp 386 5823
imp 5824 89
imp 5825 89
imp 266 5826
imp 5827 89
imp 5828 89
all 5829
imp 5830 89
imp 5831 89
all 5832
imp 5833 89
= 350 392
imp 5835 89
all 5836
imp 5837 89
+ 397 127
= 17 5839
imp 5840 89
all 5841
imp 5842 89
imp 5843 89
imp 5838 5844
imp 5845 89
imp 5846 89
imp 386 5847
imp 5848 89
imp 5849 89
imp 266 5850
imp 5851 89
imp 5852 89
all 5853
imp 5854 89
imp 5855 89
all 5856
imp 5857 89
imp 5377 1241
imp 1548 1298
imp 5860 89
imp 5861 89
imp 1806 5862
imp 5863 89
imp 5864 89
imp 5383 5865
imp 5866 89
imp 5867 89
all 5868
imp 5869 89
imp 5870 89
all 5871
imp 5872 89
imp 5873 89
all 5874
imp 5875 89
imp 5876 89
all 5877
imp 5878 89
imp 5382 5879
imp 5880 89
imp 5859 5881
imp 5882 89
imp 1294 5883
imp 1351 5884
imp 5858 5885
imp 5834 5886
imp 5810 5887
all 5888
+ 127 0
= 5890 127
imp 5433 1241
imp 2969 1298
imp 5893 89
imp 5894 89
imp 1513 5895
imp 5896 89
imp 5897 89
imp 5439 5898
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
imp 5909 89
all 5910
imp 5911 89
imp 5438 5912
imp 5913 89
imp 5892 5914
imp 5915 89
imp 1294 5916
imp 1351 5917
imp 379 5918
imp 1268 5919
imp 5891 5920
all 5921
all 5922
= 2604 389
imp 5924 89
all 5925
imp 5926 89
imp 5927 1241
= 1114 389
imp 5929 89
all 5930
imp 5931 89
= 1119 341
imp 1194 1298
imp 5934 89
imp 5935 89
imp 2638 5936
imp 5937 89
imp 5938 89
imp 5933 5939
imp 5940 89
imp 5941 89
all 5942
imp 5943 89
imp 5944 89
all 5945
imp 5946 89
imp 5947 89
all 5948
imp 5949 89
imp 5950 89
all 5951
imp 5952 89
imp 5932 5953
imp 5954 89
imp 5928 5955
imp 5956 89
imp 1294 5957
imp 417 5958
imp 1104 5959
imp 340 5960
imp 5772 5961
all 5962
all 5963
all 5964
= 1107 351
imp 5966 89
all 5967
imp 5968 89
imp 5969 1112
= 2160 351
imp 5971 89
all 5972
imp 5973 89
= 2388 267
imp 1157 3342
imp 5976 89
imp 5977 89
imp 5975 5978
imp 5979 89
imp 5980 89
all 5981
imp 5982 89
imp 5983 89
all 5984
imp 5985 89
imp 5986 89
all 5987
imp 5988 89
imp 5989 89
all 5990
imp 5991 89
imp 5974 5992
imp 5993 89
imp 5970 5994
imp 5995 89
imp 1106 5996
imp 417 5997
imp 1830 5998
imp 1080 5999
imp 5327 6000
all 6001
all 6002
all 6003
all 6004
imp 3367 1112
imp 2425 1203
imp 6007 89
imp 6008 89
imp 3373 6009
imp 6010 89
imp 6011 89
all 6012
imp 6013 89
imp 6014 89
all 6015
imp 6016 89
imp 6017 89
all 6018
imp 6019 89
imp 6020 89
all 6021
imp 6022 89
imp 3372 6023
imp 6024 89
imp 6006 6025
imp 6026 89
imp 1106 6027
imp 417 6028
imp 1104 6029
imp 1806 6030
imp 4165 6031
all 6032
all 6033
all 6034
all 6035
all 6036
spec 1235 5 2156
spec 6037 5 6038
spec 6005 51 6039
spec 5965 0 6040
spec 5923 1 6041
spec 5889 1 6042
spec 5808 51 6043
add0 5
law 6045
mp 5800 6044 6046
mp 997 6047 2156
mp 997 6048 2156
mp 469 6049 2156
* 5 51
* 6051 51
= 6052 1
spec 53 1 2156
= 6052 52
refl 5797
law 6056
subst 6055 52 1 6054 6057
subst 6053 52 1 6054 6058
mp 5798 6050 6059
mp 5796 2156 6060
intro 6061
gen 6062
mp 1040 5762 6063
intro 6064
dne 6065
gen 6066
mp 1912 5761 6067
intro 6068
= 388 315
imp 6070 89
all 6071
imp 6072 89
+ 320 112
= 17 6074
imp 6075 89
all 6076
imp 6077 89
imp 6078 89
imp 6073 6079
imp 6080 89
imp 6081 89
imp 309 6082
imp 6083 89
imp 6084 89
imp 266 6085
imp 6086 89
imp 6087 89
all 6088
imp 6089 89
imp 6090 89
all 6091
imp 6092 89
imp 6093 89
all 6094
spec 1041 127 2156
= 127 112
imp 417 89
all 6098
spec 1041 17 2156
= 248 127
= 69 193
imp 6102 89
all 6103
= 59 0
imp 6105 89
spec 198 59 2156
= 0 59
imp 483 4068
spec 189 0 2156
spec 6109 59 6110
= 470 148
imp 6112 89
all 6113
imp 6114 89
imp 483 6115
imp 726 6116
spec 490 5 2156
spec 6117 1 6118
= 388 1523
imp 6120 89
all 6121
imp 6122 89
+ 1528 112
= 17 6124
imp 6125 89
all 6126
imp 6127 89
imp 6128 89
imp 6123 6129
imp 6130 89
imp 6131 89
imp 1520 6132
imp 6133 89
imp 6134 89
imp 266 6135
imp 6136 89
imp 6137 89
all 6138
imp 6139 89
imp 6140 89
all 6141
imp 6142 89
imp 6143 483
spec 1736 389 2156
spec 6144 5 6145
mp 1830 6146 2156
mp 479 6119 6147
= 388 354
imp 6149 89
all 6150
imp 6151 89
+ 359 112
= 17 6153
imp 6154 89
all 6155
imp 6156 89
imp 6157 89
imp 6152 6158
imp 6159 89
imp 6160 89
imp 348 6161
imp 6162 89
imp 6163 89
imp 266 6164
imp 6165 89
imp 6166 89
all 6167
imp 6168 89
imp 6169 89
all 6170
imp 6171 89
imp 6172 483
spec 1736 112 2156
spec 6173 1 6174
mp 417 6175 2156
mp 483 6148 6176
mp 487 6111 6177
= 1 69
refl 59
law 6180
subst 6179 59 0 2156 6181
mp 6108 6178 6182
intro 6183
mp 6106 6107 6184
= 389 248
* 389 193
* 248 193
= 6187 6188
* 351 193
= 6190 6187
= 351 389
imp 6191 6192
* 312 193
= 6194 221
= 312 5
imp 6195 6196
all 6197
spec 229 389 2156
spec 6198 248 6199
spec 6193 1 6200
* 351 1
* 389 1
= 6202 6203
* 351 586
= 6205 1
* 69 389
* 248 69
* 586 351
= 6209 1
= 127 1
* 69 248
* 586 389
= 6213 1
* 17 248
* 5 6215
* 389 586
= 1 6217
= 6217 1
* 5 17
* 248 6220
* 17 112
* 389 6222
= 6223 1
* 248 17
* 5 6225
* 389 112
* 17 6227
= 6228 70
* 1 389
= 6203 6230
spec 66 248 2156
spec 6231 17 6232
refl 6226
law 6234
subst 6229 6225 6215 6233 6235
* 5 248
* 6237 17
* 17 389
* 6239 1
* 17 6203
= 6240 6241
* 148 1
* 112 59
= 6243 6244
all 6245
spec 86 5 2156
spec 6246 248 6247
spec 6242 17 6248
* 248 5
* 6250 17
* 389 17
* 6252 112
* 1 112
= 6253 6254
spec 6231 5 6232
refl 6251
law 6257
subst 6255 6250 6237 6256 6258
= 1 6253
* 6252 1
* 389 70
= 6261 6262
* 351 5
* 6264 1
* 351 59
= 6265 6266
all 6267
spec 86 248 2156
spec 6268 5 6269
spec 6263 17 6270
subst 6260 6251 6221 6271 6258
subst 6224 6251 6238 6259 6272
subst 6224 6238 6226 6249 6273
subst 6224 6226 6216 6236 6274
= 6217 6203
= 492 6254
spec 66 17 2156
spec 6277 5 6278
refl 6208
law 6280
subst 6276 69 6220 6279 6281
subst 6219 6221 6216 6275 6282
subst 6218 6208 6216 6283 6281
* 6220 248
* 6222 1
* 17 492
= 6286 6287
spec 6246 17 6247
spec 6288 248 6289
= 6213 6230
refl 6212
law 6292
subst 6291 69 6220 6279 6293
subst 6214 6285 6216 6290 6294
subst 6214 6216 6208 6284 6295
= 1 6213
= 2604 1488
imp 6298 89
all 6299
imp 6300 89
+ 1493 389
= 17 6302
imp 6303 89
all 6304
imp 6305 89
imp 6306 89
imp 6301 6307
imp 6308 89
imp 6309 89
imp 1485 6310
imp 6311 89
imp 6312 89
imp 266 6313
imp 6314 89
imp 6315 89
all 6316
imp 6317 89
imp 6318 89
all 6319
imp 6320 89
= 4953 312
imp 2683 3334
* 59 341
= 6324 17
imp 6325 89
imp 417 6326
imp 6327 89
imp 6328 89
imp 2745 6329
imp 6330 89
imp 6331 89
imp 2721 6332
imp 6333 89
imp 6334 89
imp 2686 6335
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
imp 6346 89
all 6347
imp 6348 89
imp 2668 6349
imp 6350 89
imp 6323 6351
imp 6352 89
imp 3051 3268
* 59 267
= 6355 17
imp 6356 89
imp 417 6357
imp 6358 89
imp 6359 89
imp 3113 6360
imp 6361 89
imp 6362 89
imp 3089 6363
imp 6364 89
imp 6365 89
imp 3054 6366
imp 6367 89
imp 6368 89
all 6369
imp 6370 89
imp 6371 89
all 6372
imp 6373 89
imp 6374 89
all 6375
imp 6376 89
imp 6377 89
all 6378
imp 6379 89
imp 3035 6380
imp 6381 89
imp 6354 6382
imp 6383 89
+ 312 248
= 6385 341
= 1107 1169
imp 6387 89
all 6388
imp 6389 89
+ 1174 351
= 17 6391
imp 6392 89
all 6393
imp 6394 89
imp 6395 89
imp 6390 6396
imp 6397 89
imp 6398 89
imp 1165 6399
imp 6400 89
imp 6401 89
imp 266 6402
imp 6403 89
imp 6404 89
all 6405
imp 6406 89
imp 6407 89
all 6408
imp 6409 89
* 492 389
= 6411 127
imp 6093 6412
imp 6321 6413
imp 6410 6414
imp 6386 6415
imp 6384 6416
+ 1486 1
= 6418 267
imp 6419 89
all 6420
imp 6421 89
= 351 0
imp 6422 6423
= 3038 1045
imp 6425 89
all 6426
imp 6427 89
+ 1129 112
= 6429 1158
v n19
= 169 6431
imp 6432 89
all 6433
imp 6434 89
imp 6435 306
all 6436
all 6437
* 2812 5
s 6439
= 311 6440
imp 6441 89
all 6442
imp 6443 89
* 1 6440
+ 6445 248
= 17 6446
imp 6447 89
all 6448
imp 6449 89
imp 6450 89
imp 6444 6451
imp 6452 89
imp 6453 89
imp 6438 6454
imp 6455 89
imp 6456 89
imp 266 6457
imp 6458 89
imp 6459 89
all 6460
imp 6461 89
imp 6462 89
all 6463
imp 6464 89
= 350 3064
imp 6466 89
all 6467
imp 6468 89
+ 3069 127
= 17 6470
imp 6471 89
all 6472
imp 6473 89
imp 6474 89
imp 6469 6475
imp 6476 89
imp 6477 89
imp 3062 6478
imp 6479 89
imp 6480 89
imp 266 6481
imp 6482 89
imp 6483 89
all 6484
imp 6485 89
imp 6486 89
all 6487
imp 6488 89
* 59 1045
= 6490 17
imp 6491 89
imp 417 6492
imp 6493 89
imp 6494 89
imp 6489 6495
imp 6496 89
imp 6497 89
imp 6465 6498
imp 6499 89
imp 6500 89
imp 6430 6501
imp 6502 89
imp 6503 89
all 6504
imp 6505 89
imp 6506 89
all 6507
imp 6508 89
imp 6509 89
all 6510
imp 6511 89
imp 6512 89
all 6513
imp 6514 89
imp 6428 6515
imp 6516 89
imp 6424 6517
imp 6518 89
+ 341 389
= 6520 267
= 2382 1132
imp 6522 89
all 6523
imp 6524 89
+ 1137 312
= 17 6526
imp 6527 89
all 6528
imp 6529 89
imp 6530 89
imp 6525 6531
imp 6532 89
imp 6533 89
imp 1128 6534
imp 6535 89
imp 6536 89
imp 266 6537
imp 6538 89
imp 6539 89
all 6540
imp 6541 89
imp 6542 89
all 6543
imp 6544 89
= 388 1055
imp 6546 89
all 6547
imp 6548 89
+ 1060 112
= 17 6550
imp 6551 89
all 6552
imp 6553 89
imp 6554 89
imp 6549 6555
imp 6556 89
imp 6557 89
imp 1052 6558
imp 6559 89
imp 6560 89
imp 266 6561
imp 6562 89
imp 6563 89
all 6564
imp 6565 89
imp 6566 89
all 6567
imp 6568 89
= 3426 248
imp 6569 6570
imp 1194 6571
imp 6545 6572
imp 6521 6573
imp 6519 6574
all 6575
+ 1167 1
= 6577 1045
imp 6578 89
all 6579
imp 6580 89
= 312 0
imp 6581 6582
+ 1045 1
= 6584 1166
imp 6585 89
all 6586
imp 6587 89
+ 1158 112
= 6589 1121
v n20
= 169 6591
imp 6592 89
all 6593
imp 6594 89
imp 6595 306
all 6596
all 6597
* 3180 5
s 6599
= 311 6600
imp 6601 89
all 6602
imp 6603 89
* 1 6600
+ 6605 248
= 17 6606
imp 6607 89
all 6608
imp 6609 89
imp 6610 89
imp 6604 6611
imp 6612 89
imp 6613 89
imp 6598 6614
imp 6615 89
imp 6616 89
imp 266 6617
imp 6618 89
imp 6619 89
all 6620
imp 6621 89
imp 6622 89
all 6623
imp 6624 89
= 350 6440
imp 6626 89
all 6627
imp 6628 89
+ 6445 127
= 17 6630
imp 6631 89
all 6632
imp 6633 89
imp 6634 89
imp 6629 6635
imp 6636 89
imp 6637 89
imp 6438 6638
imp 6639 89
imp 6640 89
imp 266 6641
imp 6642 89
imp 6643 89
all 6644
imp 6645 89
imp 6646 89
all 6647
imp 6648 89
* 59 1166
= 6650 17
imp 6651 89
imp 417 6652
imp 6653 89
imp 6654 89
imp 6649 6655
imp 6656 89
imp 6657 89
imp 6625 6658
imp 6659 89
imp 6660 89
imp 6590 6661
imp 6662 89
imp 6663 89
all 6664
imp 6665 89
imp 6666 89
all 6667
imp 6668 89
imp 6669 89
all 6670
imp 6671 89
imp 6672 89
all 6673
imp 6674 89
imp 6588 6675
imp 6676 89
imp 6583 6677
imp 6678 89
+ 267 351
= 6680 1045
imp 6143 1196
imp 2449 6682
imp 2425 6683
imp 6681 6684
imp 6679 6685
all 6686
all 6687
+ 1130 1
= 6689 1166
imp 6690 89
all 6691
imp 6692 89
= 341 0
imp 6693 6694
+ 1166 1
= 6696 1129
imp 6697 89
all 6698
imp 6699 89
+ 1121 112
= 6701 2390
v n21
= 169 6703
imp 6704 89
all 6705
imp 6706 89
imp 6707 306
all 6708
all 6709
s 6431
* 6711 5
s 6712
= 311 6713
imp 6714 89
all 6715
imp 6716 89
* 1 6713
+ 6718 248
= 17 6719
imp 6720 89
all 6721
imp 6722 89
imp 6723 89
imp 6717 6724
imp 6725 89
imp 6726 89
imp 6710 6727
imp 6728 89
imp 6729 89
imp 266 6730
imp 6731 89
imp 6732 89
all 6733
imp 6734 89
imp 6735 89
all 6736
imp 6737 89
= 350 6600
imp 6739 89
all 6740
imp 6741 89
+ 6605 127
= 17 6743
imp 6744 89
all 6745
imp 6746 89
imp 6747 89
imp 6742 6748
imp 6749 89
imp 6750 89
imp 6598 6751
imp 6752 89
imp 6753 89
imp 266 6754
imp 6755 89
imp 6756 89
all 6757
imp 6758 89
imp 6759 89
all 6760
imp 6761 89
* 59 1129
= 6763 17
imp 6764 89
imp 417 6765
imp 6766 89
imp 6767 89
imp 6762 6768
imp 6769 89
imp 6770 89
imp 6738 6771
imp 6772 89
imp 6773 89
imp 6702 6774
imp 6775 89
imp 6776 89
all 6777
imp 6778 89
imp 6779 89
all 6780
imp 6781 89
imp 6782 89
all 6783
imp 6784 89
imp 6785 89
all 6786
imp 6787 89
imp 6700 6788
imp 6789 89
imp 6695 6790
imp 6791 89
imp 417 6325
imp 2745 6793
imp 2721 6794
imp 2686 6795
imp 6792 6796
all 6797
all 6798
all 6799
+ 2398 1
= 6801 1129
imp 6802 89
all 6803
imp 6804 89
imp 6805 1112
+ 1129 1
= 6807 1158
imp 6808 89
all 6809
imp 6810 89
+ 2390 112
= 6812 2687
v n22
= 169 6814
imp 6815 89
all 6816
imp 6817 89
imp 6818 306
all 6819
all 6820
s 6591
* 6822 5
s 6823
= 311 6824
imp 6825 89
all 6826
imp 6827 89
* 1 6824
+ 6829 248
= 17 6830
imp 6831 89
all 6832
imp 6833 89
imp 6834 89
imp 6828 6835
imp 6836 89
imp 6837 89
imp 6821 6838
imp 6839 89
imp 6840 89
imp 266 6841
imp 6842 89
imp 6843 89
all 6844
imp 6845 89
imp 6846 89
all 6847
imp 6848 89
= 350 6713
imp 6850 89
all 6851
imp 6852 89
+ 6718 127
= 17 6854
imp 6855 89
all 6856
imp 6857 89
imp 6858 89
imp 6853 6859
imp 6860 89
imp 6861 89
imp 6710 6862
imp 6863 89
imp 6864 89
imp 266 6865
imp 6866 89
imp 6867 89
all 6868
imp 6869 89
imp 6870 89
all 6871
imp 6872 89
imp 6873 1200
imp 6874 89
imp 6875 89
imp 6849 6876
imp 6877 89
imp 6878 89
imp 6813 6879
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
imp 6890 89
all 6891
imp 6892 89
imp 6811 6893
imp 6894 89
imp 6806 6895
imp 6896 89
imp 3113 1453
imp 3089 6898
imp 3054 6899
imp 6897 6900
all 6901
all 6902
all 6903
all 6904
+ 2245 1
= 6906 389
imp 6907 89
all 6908
imp 6909 89
imp 6910 1112
= 1114 1121
imp 6912 89
all 6913
imp 6914 89
= 1119 3055
v n23
= 169 6917
imp 6918 89
all 6919
imp 6920 89
imp 6921 306
all 6922
all 6923
s 6703
* 6925 5
s 6926
= 311 6927
imp 6928 89
all 6929
imp 6930 89
* 1 6927
+ 6932 248
= 17 6933
imp 6934 89
all 6935
imp 6936 89
imp 6937 89
imp 6931 6938
imp 6939 89
imp 6940 89
imp 6924 6941
imp 6942 89
imp 6943 89
imp 266 6944
imp 6945 89
imp 6946 89
all 6947
imp 6948 89
imp 6949 89
all 6950
imp 6951 89
imp 6952 1203
imp 6953 89
imp 6954 89
imp 6916 6955
imp 6956 89
imp 6957 89
all 6958
imp 6959 89
imp 6960 89
all 6961
imp 6962 89
imp 6963 89
all 6964
imp 6965 89
imp 6966 89
all 6967
imp 6968 89
imp 6915 6969
imp 6970 89
imp 6911 6971
imp 6972 89
= 1043 1158
imp 6465 1454
imp 6974 6975
imp 6973 6976
all 6977
all 6978
all 6979
all 6980
all 6981
spec 1463 312 2156
spec 6982 351 6983
spec 6905 248 6984
spec 6800 127 6985
spec 6688 112 6986
spec 6576 17 6987
spec 6417 5 6988
mp 6353 6989 2156
mp 6322 6990 2156
mp 6321 6991 2156
mp 1806 6992 2156
mp 379 6993 2156
subst 6297 6212 112 6994 6293
subst 6211 6212 6208 6296 6995
imp 2683 3268
imp 2745 6360
imp 6998 89
imp 6999 89
imp 2721 7000
imp 7001 89
imp 7002 89
imp 2686 7003
imp 7004 89
imp 7005 89
all 7006
imp 7007 89
imp 7008 89
all 7009
imp 7010 89
imp 7011 89
all 7012
imp 7013 89
imp 7014 89
all 7015
imp 7016 89
imp 2668 7017
imp 7018 89
imp 6997 7019
imp 7020 89
imp 3051 6423
imp 3113 6495
imp 7023 89
imp 7024 89
imp 3089 7025
imp 7026 89
imp 7027 89
imp 3054 7028
imp 7029 89
imp 7030 89
all 7031
imp 7032 89
imp 7033 89
all 7034
imp 7035 89
imp 7036 89
all 7037
imp 7038 89
imp 7039 89
all 7040
imp 7041 89
imp 3035 7042
imp 7043 89
imp 7022 7044
imp 7045 89
* 492 351
= 7047 127
imp 6093 7048
imp 6321 7049
imp 6410 7050
imp 6386 7051
imp 7046 7052
imp 6422 6582
imp 6489 6655
imp 7055 89
imp 7056 89
imp 6465 7057
imp 7058 89
imp 7059 89
imp 6430 7060
imp 7061 89
imp 7062 89
all 7063
imp 7064 89
imp 7065 89
all 7066
imp 7067 89
imp 7068 89
all 7069
imp 7070 89
imp 7071 89
all 7072
imp 7073 89
imp 6428 7074
imp 7075 89
imp 7054 7076
imp 7077 89
= 1195 248
imp 6569 7079
imp 1194 7080
imp 6545 7081
imp 6521 7082
imp 7078 7083
all 7084
imp 6581 6694
imp 6649 6768
imp 7087 89
imp 7088 89
imp 6625 7089
imp 7090 89
imp 7091 89
imp 6590 7092
imp 7093 89
imp 7094 89
all 7095
imp 7096 89
imp 7097 89
all 7098
imp 7099 89
imp 7100 89
all 7101
imp 7102 89
imp 7103 89
all 7104
imp 7105 89
imp 6588 7106
imp 7107 89
imp 7086 7108
imp 7109 89
imp 6143 6325
imp 2449 7111
imp 2425 7112
imp 6681 7113
imp 7110 7114
all 7115
all 7116
= 267 0
imp 6693 7118
* 59 1158
= 7120 17
imp 7121 89
imp 417 7122
imp 7123 89
imp 7124 89
imp 6762 7125
imp 7126 89
imp 7127 89
imp 6738 7128
imp 7129 89
imp 7130 89
imp 6702 7131
imp 7132 89
imp 7133 89
all 7134
imp 7135 89
imp 7136 89
all 7137
imp 7138 89
imp 7139 89
all 7140
imp 7141 89
imp 7142 89
all 7143
imp 7144 89
imp 6700 7145
imp 7146 89
imp 7119 7147
imp 7148 89
imp 417 6356
imp 2745 7150
imp 2721 7151
imp 2686 7152
imp 7149 7153
all 7154
all 7155
all 7156
spec 6905 389 6984
spec 7157 127 7158
spec 7117 112 7159
spec 7085 17 7160
spec 7053 5 7161
mp 7021 7162 2156
mp 6322 7163 2156
mp 6321 7164 2156
mp 1806 7165 2156
mp 379 7166 2156
subst 6210 112 6208 6996 7167
* 5 6239
= 1 6209
* 6220 389
spec 6288 389 6289
* 1 351
= 6209 7173
refl 6207
law 7175
subst 7174 69 6220 6279 7176
subst 6210 7171 7169 7172 7177
subst 7170 6207 7169 7178 7176
* 389 6220
* 351 6222
= 7181 1
* 5 6252
* 351 112
* 17 7184
= 7185 70
= 6202 7173
spec 66 389 2156
spec 7187 17 7188
refl 7183
law 7190
subst 7186 6252 6239 7189 7191
* 5 389
* 7193 17
* 17 351
* 7195 1
* 17 6202
= 7196 7197
spec 6246 389 6247
spec 7198 17 7199
* 389 5
* 7201 17
* 351 17
* 7203 112
= 7204 6254
spec 7187 5 7188
refl 7202
law 7207
subst 7205 7201 7193 7206 7208
= 1 7204
* 7203 1
* 351 70
= 7211 7212
* 312 5
* 7214 1
* 312 59
= 7215 7216
all 7217
spec 86 389 2156
spec 7218 5 7219
spec 7213 17 7220
subst 7210 7202 7180 7221 7208
subst 7182 7202 7194 7209 7222
subst 7182 7194 7183 7200 7223
subst 7182 7183 7169 7192 7224
= 6205 6202
* 389 69
refl 7227
law 7228
subst 7226 69 6220 6279 7229
subst 6206 7180 7169 7225 7230
subst 6206 7169 6207 7179 7231
subst 6206 6207 6208 7168 7232
subst 6204 69 193 2156 7233
mp 6189 6201 7234
mp 6186 2156 7235
intro 7236
gen 7237
mp 6104 6185 7238
intro 7239
dne 7240
mp 6101 2156 7241
intro 7242
gen 7243
mp 6099 6100 7244
intro 7245
dne 7246
mp 6097 2156 7247
intro 7248
gen 7249
mp 6095 6096 7250
intro 7251
dne 7252
mp 4781 2156 7253
intro 7254
gen 7255
mp 6095 6096 7256
intro 7257
dne 7258
mp 37 2156 7259
intro 7260
gen 7261
mp 1779 4806 7262
intro 7263
dne 7264
mp 104 2156 7265
intro 7266
spec 5671 1 5672
mp 1775 7268 2156
mp 1879 7269 2156
subst 4109 1 0 7270 4111
subst 5427 0 1 7271 5675
mp 104 2156 7272
intro 7273
mp 4780 7267 7274
intro 7275
dne 7276
intro 7277
intro 7278
gen 7279
gen 7280
gen 7281
gen 7282
mp 1885 6069 7283
intro 7284
mp 1742 2156 2156
intro 7286
intro 7287
mp 1765 2156 7288
intro 7289
dne 7290
mp 1741 7291 2156
intro 7292
intro 7293
gen 7294
gen 7295
gen 7296
mp 1771 7285 7297
intro 7298
imp 1378 483
all 7300
imp 1736 7301
all 7302
imp 1351 483
all 7304
ind 1736
spec 1353 1 2156
mp 1351 7307 2156
subst 4109 1 51 7308 4111
spec 474 0 2156
subst 483 51 1 7309 7310
intro 7311
gen 7312
mp 7305 7306 7313
= 169 352
imp 7315 89
all 7316
imp 7317 89
imp 7318 306
all 7319
all 7320
* 1653 5
s 7322
= 388 7323
imp 7324 89
all 7325
imp 7326 89
* 1 7323
+ 7328 112
= 17 7329
imp 7330 89
all 7331
imp 7332 89
imp 7333 89
imp 7327 7334
imp 7335 89
imp 7336 89
imp 7321 7337
imp 7338 89
imp 7339 89
imp 266 7340
imp 7341 89
imp 7342 89
all 7343
imp 7344 89
imp 7345 89
all 7346
imp 7347 89
= 5 541
imp 7349 89
imp 417 7350
imp 7351 89
imp 7352 89
all 7353
imp 7354 89
imp 7348 7355
spec 1422 5 2156
spec 7356 1 7357
mp 1378 7358 2156
subst 5317 5 1413 2156 5579
= 470 387
imp 7361 89
all 7362
imp 7363 89
= 470 349
imp 7365 89
all 7366
imp 7367 89
= 470 796
imp 7369 89
all 7370
imp 7371 89
imp 483 7372
imp 7368 7373
spec 490 168 2156
spec 7374 1 7375
spec 474 17 2156
mp 7364 7376 7377
imp 417 483
spec 7379 1 2156
mp 1412 7380 2156
mp 483 7378 7381
subst 483 1413 5 7360 7382
intro 7383
mp 1414 2156 2156
intro 7385
intro 7386
mp 1416 2156 7387
intro 7388
dne 7389
mp 1414 7384 7390
intro 7391
mp 1412 2156 2156
intro 7393
intro 7394
mp 1416 2156 7395
intro 7396
dne 7397
mp 1412 7392 7398
intro 7399
mp 1417 7400 2156
mp 479 2156 7401
intro 7402
gen 7403
mp 1419 7359 7404
intro 7405
dne 7406
intro 7407
gen 7408
intro 7409
gen 7410
mp 7303 7314 7411
mp 1737 7299 7412
intro 7413
imp 4945 4258
imp 4479 4270
imp 7416 89
imp 7417 89
imp 2945 7418
imp 7419 89
imp 7420 89
imp 4952 7421
imp 7422 89
imp 7423 89
all 7424
imp 7425 89
imp 7426 89
all 7427
imp 7428 89
imp 7429 89
all 7430
imp 7431 89
imp 7432 89
all 7433
imp 7434 89
imp 4951 7435
imp 7436 89
imp 7415 7437
imp 7438 89
= 2053 0
imp 5073 7440
* 59 3265
= 7442 17
imp 7443 89
imp 417 7444
imp 7445 89
imp 7446 89
imp 5045 7447
imp 7448 89
imp 7449 89
imp 2280 7450
imp 7451 89
imp 7452 89
imp 5079 7453
imp 7454 89
imp 7455 89
all 7456
imp 7457 89
imp 7458 89
all 7459
imp 7460 89
imp 7461 89
all 7462
imp 7463 89
imp 7464 89
all 7465
imp 7466 89
imp 5078 7467
imp 7468 89
imp 7441 7469
imp 7470 89
imp 5172 4041
+ 312 351
* 59 7473
= 7474 17
imp 7475 89
imp 417 7476
imp 7477 89
imp 7478 89
imp 5144 7479
imp 7480 89
imp 7481 89
imp 2552 7482
imp 7483 89
imp 7484 89
imp 5178 7485
imp 7486 89
imp 7487 89
all 7488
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
imp 5177 7499
imp 7500 89
imp 7472 7501
imp 7502 89
* 391 3398
* 7504 247
* 352 17
= 7505 7506
* 313 112
s 7508
+ 7509 1
= 7510 4686
imp 7511 89
all 7512
imp 7513 89
+ 4691 7508
= 17 7515
imp 7516 89
all 7517
imp 7518 89
imp 7519 89
imp 7514 7520
imp 7521 89
imp 7522 89
imp 4684 7523
imp 7524 89
imp 7525 89
imp 266 7526
imp 7527 89
imp 7528 89
all 7529
imp 7530 89
imp 7531 89
all 7532
imp 7533 89
* 1053 127
s 7535
+ 7536 1
= 7537 1933
imp 7538 89
all 7539
imp 7540 89
+ 1938 7535
= 17 7542
imp 7543 89
all 7544
imp 7545 89
imp 7546 89
imp 7541 7547
imp 7548 89
imp 7549 89
imp 1930 7550
imp 7551 89
imp 7552 89
imp 266 7553
imp 7554 89
imp 7555 89
all 7556
imp 7557 89
imp 7558 89
all 7559
imp 7560 89
* 1521 248
s 7562
+ 7563 1
= 7564 1599
imp 7565 89
all 7566
imp 7567 89
+ 1604 7562
= 17 7569
imp 7570 89
all 7571
imp 7572 89
imp 7573 89
imp 7568 7574
imp 7575 89
imp 7576 89
imp 1596 7577
imp 7578 89
imp 7579 89
imp 266 7580
imp 7581 89
imp 7582 89
all 7583
imp 7584 89
imp 7585 89
all 7586
imp 7587 89
+ 390 310
= 7589 352
+ 352 390
= 7591 313
* 1486 389
s 7593
+ 7594 1
= 7595 1670
imp 7596 89
all 7597
imp 7598 89
+ 1675 7593
= 17 7600
imp 7601 89
all 7602
imp 7603 89
imp 7604 89
imp 7599 7605
imp 7606 89
imp 7607 89
imp 1667 7608
imp 7609 89
imp 7610 89
imp 266 7611
imp 7612 89
imp 7613 89
all 7614
imp 7615 89
imp 7616 89
all 7617
imp 7618 89
= 388 1933
imp 7620 89
all 7621
imp 7622 89
+ 1938 112
= 17 7624
imp 7625 89
all 7626
imp 7627 89
imp 7628 89
imp 7623 7629
imp 7630 89
imp 7631 89
imp 1930 7632
imp 7633 89
imp 7634 89
imp 266 7635
imp 7636 89
imp 7637 89
all 7638
imp 7639 89
imp 7640 89
all 7641
imp 7642 89
* 7506 1
* 7644 1696
= 7645 7508
= 2801 313
imp 7647 89
all 7648
imp 7649 89
= 1696 0
imp 7650 7651
= 2382 1053
imp 7653 89
all 7654
imp 7655 89
+ 1486 112
= 7657 1167
= 350 2527
imp 7659 89
all 7660
imp 7661 89
+ 2532 127
= 17 7663
imp 7664 89
all 7665
imp 7666 89
imp 7667 89
imp 7662 7668
imp 7669 89
imp 7670 89
imp 2524 7671
imp 7672 89
imp 7673 89
imp 266 7674
imp 7675 89
imp 7676 89
all 7677
imp 7678 89
imp 7679 89
all 7680
imp 7681 89
+ 341 312
* 59 7683
= 7684 17
imp 7685 89
imp 417 7686
imp 7687 89
imp 7688 89
imp 7682 7689
imp 7690 89
imp 7691 89
imp 2847 7692
imp 7693 89
imp 7694 89
imp 7658 7695
imp 7696 89
imp 7697 89
all 7698
imp 7699 89
imp 7700 89
all 7701
imp 7702 89
imp 7703 89
all 7704
imp 7705 89
imp 7706 89
all 7707
imp 7708 89
imp 7656 7709
imp 7710 89
imp 7652 7711
imp 7712 89
imp 7646 7713
imp 7643 7714
imp 7588 7715
imp 7619 7716
imp 7592 7717
+ 313 352
= 7719 1053
* 1167 351
s 7721
+ 7722 1
= 7723 2920
imp 7724 89
all 7725
imp 7726 89
+ 2925 7721
= 17 7728
imp 7729 89
all 7730
imp 7731 89
imp 7732 89
imp 7727 7733
imp 7734 89
imp 7735 89
imp 2917 7736
imp 7737 89
imp 7738 89
imp 266 7739
imp 7740 89
imp 7741 89
all 7742
imp 7743 89
imp 7744 89
all 7745
imp 7746 89
= 388 1599
imp 7748 89
all 7749
imp 7750 89
+ 1604 112
= 17 7752
imp 7753 89
all 7754
imp 7755 89
imp 7756 89
imp 7751 7757
imp 7758 89
imp 7759 89
imp 1596 7760
imp 7761 89
imp 7762 89
imp 266 7763
imp 7764 89
imp 7765 89
all 7766
imp 7767 89
imp 7768 89
all 7769
imp 7770 89
= 4265 7535
= 3169 1053
imp 7773 89
all 7774
imp 7775 89
= 3331 0
imp 7776 7777
= 2679 1521
imp 7779 89
all 7780
imp 7781 89
+ 1167 112
= 7783 1130
= 350 2822
imp 7785 89
all 7786
imp 7787 89
+ 2827 127
= 17 7789
imp 7790 89
all 7791
imp 7792 89
imp 7793 89
imp 7788 7794
imp 7795 89
imp 7796 89
imp 2819 7797
imp 7798 89
imp 7799 89
imp 266 7800
imp 7801 89
imp 7802 89
all 7803
imp 7804 89
imp 7805 89
all 7806
imp 7807 89
+ 267 341
* 59 7809
= 7810 17
imp 7811 89
imp 417 7812
imp 7813 89
imp 7814 89
imp 7808 7815
imp 7816 89
imp 7817 89
imp 3215 7818
imp 7819 89
imp 7820 89
imp 7784 7821
imp 7822 89
imp 7823 89
all 7824
imp 7825 89
imp 7826 89
all 7827
imp 7828 89
imp 7829 89
all 7830
imp 7831 89
imp 7832 89
all 7833
imp 7834 89
imp 7782 7835
imp 7836 89
imp 7778 7837
imp 7838 89
imp 7772 7839
imp 7771 7840
imp 4479 7841
imp 7747 7842
imp 7720 7843
all 7844
+ 1053 313
= 7846 1521
= 388 1670
imp 7848 89
all 7849
imp 7850 89
+ 1675 112
= 17 7852
imp 7853 89
all 7854
imp 7855 89
imp 7856 89
imp 7851 7857
imp 7858 89
imp 7859 89
imp 1667 7860
imp 7861 89
imp 7862 89
imp 266 7863
imp 7864 89
imp 7865 89
all 7866
imp 7867 89
imp 7868 89
all 7869
imp 7870 89
+ 1668 1
= 7872 1521
imp 7873 89
all 7874
imp 7875 89
= 3265 0
imp 7876 7877
= 3047 1486
imp 7879 89
all 7880
imp 7881 89
+ 1130 112
= 7883 2398
= 169 6711
imp 7885 89
all 7886
imp 7887 89
imp 7888 306
all 7889
all 7890
s 2812
* 7892 5
s 7893
= 311 7894
imp 7895 89
all 7896
imp 7897 89
* 1 7894
+ 7899 248
= 17 7900
imp 7901 89
all 7902
imp 7903 89
imp 7904 89
imp 7898 7905
imp 7906 89
imp 7907 89
imp 7891 7908
imp 7909 89
imp 7910 89
imp 266 7911
imp 7912 89
imp 7913 89
all 7914
imp 7915 89
imp 7916 89
all 7917
imp 7918 89
= 350 3190
imp 7920 89
all 7921
imp 7922 89
+ 3195 127
= 17 7924
imp 7925 89
all 7926
imp 7927 89
imp 7928 89
imp 7923 7929
imp 7930 89
imp 7931 89
imp 3187 7932
imp 7933 89
imp 7934 89
imp 266 7935
imp 7936 89
imp 7937 89
all 7938
imp 7939 89
imp 7940 89
all 7941
imp 7942 89
+ 1045 267
* 59 7944
= 7945 17
imp 7946 89
imp 417 7947
imp 7948 89
imp 7949 89
imp 7943 7950
imp 7951 89
imp 7952 89
imp 7919 7953
imp 7954 89
imp 7955 89
imp 7884 7956
imp 7957 89
imp 7958 89
all 7959
imp 7960 89
imp 7961 89
all 7962
imp 7963 89
imp 7964 89
all 7965
imp 7966 89
imp 7967 89
all 7968
imp 7969 89
imp 7882 7970
imp 7971 89
imp 7878 7972
imp 7973 89
imp 7443 7974
imp 7871 7975
imp 5045 7976
imp 2280 7977
imp 7847 7978
all 7979
all 7980
+ 2918 1
= 7982 1486
imp 7983 89
all 7984
imp 7985 89
= 7473 0
imp 7986 7987
= 6418 1167
imp 7989 89
all 7990
imp 7991 89
+ 2398 112
= 7993 2245
= 169 6822
imp 7995 89
all 7996
imp 7997 89
imp 7998 306
all 7999
all 8000
s 3180
* 8002 5
s 8003
= 311 8004
imp 8005 89
all 8006
imp 8007 89
* 1 8004
+ 8009 248
= 17 8010
imp 8011 89
all 8012
imp 8013 89
imp 8014 89
imp 8008 8015
imp 8016 89
imp 8017 89
imp 8001 8018
imp 8019 89
imp 8020 89
imp 266 8021
imp 8022 89
imp 8023 89
all 8024
imp 8025 89
imp 8026 89
all 8027
imp 8028 89
= 350 7894
imp 8030 89
all 8031
imp 8032 89
+ 7899 127
= 17 8034
imp 8035 89
all 8036
imp 8037 89
imp 8038 89
imp 8033 8039
imp 8040 89
imp 8041 89
imp 7891 8042
imp 8043 89
imp 8044 89
imp 266 8045
imp 8046 89
imp 8047 89
all 8048
imp 8049 89
imp 8050 89
all 8051
imp 8052 89
+ 1166 1045
* 59 8054
= 8055 17
imp 8056 89
imp 417 8057
imp 8058 89
imp 8059 89
imp 8053 8060
imp 8061 89
imp 8062 89
imp 8029 8063
imp 8064 89
imp 8065 89
imp 7994 8066
imp 8067 89
imp 8068 89
all 8069
imp 8070 89
imp 8071 89
all 8072
imp 8073 89
imp 8074 89
all 8075
imp 8076 89
imp 8077 89
all 8078
imp 8079 89
imp 7992 8080
imp 8081 89
imp 7988 8082
imp 8083 89
imp 7475 8084
imp 417 8085
imp 5144 8086
imp 2552 8087
imp 5178 8088
all 8089
all 8090
all 8091
+ 2253 1
= 8093 1167
imp 8094 89
all 8095
imp 8096 89
imp 8097 1112
= 6577 1130
imp 8099 89
all 8100
imp 8101 89
+ 2245 112
= 8103 2517
= 169 6925
imp 8105 89
all 8106
imp 8107 89
imp 8108 306
all 8109
all 8110
s 6711
* 8112 5
s 8113
= 311 8114
imp 8115 89
all 8116
imp 8117 89
* 1 8114
+ 8119 248
= 17 8120
imp 8121 89
all 8122
imp 8123 89
imp 8124 89
imp 8118 8125
imp 8126 89
imp 8127 89
imp 8111 8128
imp 8129 89
imp 8130 89
imp 266 8131
imp 8132 89
imp 8133 89
all 8134
imp 8135 89
imp 8136 89
all 8137
imp 8138 89
= 350 8004
imp 8140 89
all 8141
imp 8142 89
+ 8009 127
= 17 8144
imp 8145 89
all 8146
imp 8147 89
imp 8148 89
imp 8143 8149
imp 8150 89
imp 8151 89
imp 8001 8152
imp 8153 89
imp 8154 89
imp 266 8155
imp 8156 89
imp 8157 89
all 8158
imp 8159 89
imp 8160 89
all 8161
imp 8162 89
imp 8163 1200
imp 8164 89
imp 8165 89
imp 8139 8166
imp 8167 89
imp 8168 89
imp 8104 8169
imp 8170 89
imp 8171 89
all 8172
imp 8173 89
imp 8174 89
all 8175
imp 8176 89
imp 8177 89
all 8178
imp 8179 89
imp 8180 89
all 8181
imp 8182 89
imp 8102 8183
imp 8184 89
imp 8098 8185
imp 8186 89
imp 1106 8187
imp 417 8188
imp 7682 8189
imp 2847 8190
imp 7658 8191
all 8192
all 8193
all 8194
all 8195
= 1043 1130
+ 2525 1
= 8198 389
imp 8199 89
all 8200
imp 8201 89
imp 8202 1112
= 1114 2398
imp 8204 89
all 8205
imp 8206 89
= 1119 2812
s 6814
= 169 8209
imp 8210 89
all 8211
imp 8212 89
imp 8213 306
all 8214
all 8215
s 6822
* 8217 5
s 8218
= 311 8219
imp 8220 89
all 8221
imp 8222 89
* 1 8219
+ 8224 248
= 17 8225
imp 8226 89
all 8227
imp 8228 89
imp 8229 89
imp 8223 8230
imp 8231 89
imp 8232 89
imp 8216 8233
imp 8234 89
imp 8235 89
imp 266 8236
imp 8237 89
imp 8238 89
all 8239
imp 8240 89
imp 8241 89
all 8242
imp 8243 89
imp 8244 1203
imp 8245 89
imp 8246 89
imp 8208 8247
imp 8248 89
imp 8249 89
all 8250
imp 8251 89
imp 8252 89
all 8253
imp 8254 89
imp 8255 89
all 8256
imp 8257 89
imp 8258 89
all 8259
imp 8260 89
imp 8207 8261
imp 8262 89
imp 8203 8263
imp 8264 89
imp 1106 8265
imp 417 8266
imp 1104 8267
imp 3215 8268
imp 8197 8269
all 8270
all 8271
all 8272
all 8273
all 8274
spec 1235 352 2156
spec 8275 390 8276
spec 8196 247 8277
spec 8092 310 8278
spec 7981 7506 8279
spec 7845 391 8280
spec 7718 3398 8281
= 7591 1
+ 390 248
s 8284
+ 352 389
s 8286
= 8287 193
refl 8285
law 8289
subst 8288 8284 351 2156 8290
+ 248 389
+ 51 8292
+ 51 8293
= 1 8287
= 8287 1
+ 8293 51
+ 389 351
+ 51 8298
+ 8299 51
= 8300 1
+ 8292 51
+ 51 8302
+ 8298 51
+ 51 8304
= 8305 470
= 8304 1
+ 51 389
+ 248 8308
+ 389 470
+ 51 1114
= 8310 8311
+ 351 8
+ 5 2160
= 8313 8314
all 8315
spec 34 248 2156
spec 8316 51 8317
spec 8312 389 8318
+ 389 51
+ 248 8320
+ 351 51
+ 389 8322
= 8323 1114
+ 1 351
= 2160 8325
spec 15 389 2156
spec 8326 51 8327
refl 8321
law 8329
subst 8324 8320 8308 8328 8330
+ 8298 1
+ 389 2160
= 8332 8333
+ 351 5
+ 8335 1
= 8336 8313
all 8337
spec 23 248 2156
spec 8338 389 8339
spec 8334 51 8340
subst 8307 8321 8309 8331 8341
subst 8307 8309 8293 8319 8342
refl 8303
law 8344
subst 8306 8302 8293 8343 8345
+ 8299 1
+ 51 8332
= 8347 8348
+ 51 5
+ 8350 1
+ 51 8
= 8351 8352
all 8353
spec 23 51 2156
spec 8354 8292 8355
spec 8349 51 8356
subst 8301 8303 8294 8346 8357
s 8293
= 1 8300
+ 8293 0
s 8361
+ 8299 0
s 8363
= 8364 193
add0 8293
law 8366
refl 8362
law 8368
subst 8365 8361 8293 8367 8369
addS 8293 0
law 8371
subst 8301 8362 8359 8370 8372
refl 8297
law 8374
subst 8360 8297 8359 8373 8375
= 8286 1
+ 8308 248
+ 51 351
+ 8379 389
= 8380 1
+ 51 3331
+ 51 3265
= 8383 470
spec 8326 248 8327
refl 8382
law 8386
subst 8384 3331 8292 8385 8387
+ 8379 1
+ 51 2160
= 8389 8390
spec 8354 389 8355
spec 8391 248 8392
subst 8381 8382 8293 8388 8393
+ 1 389
= 8286 8395
= 352 1
= 1 8322
= 8322 1
+ 389 0
s 8400
+ 351 0
s 8402
= 8403 193
add0 389
law 8405
refl 8401
law 8407
subst 8404 8400 389 8406 8408
addS 389 0
law 8410
subst 8399 8401 390 8409 8411
refl 8320
law 8413
subst 8398 8320 390 8412 8414
subst 8397 8320 8308 8328 8415
refl 8284
law 8417
subst 8396 390 8308 8416 8418
subst 8377 8378 8293 8394 8419
subst 8288 8284 8293 8420 8290
subst 8296 8359 8297 8376 8421
subst 8296 8297 8294 8358 8422
subst 8295 8285 8294 8423 8290
+ 51 248
+ 8308 8425
+ 8379 8308
= 8427 1
+ 389 8425
+ 51 8429
+ 351 8308
+ 51 8431
= 8432 470
= 8431 1
+ 351 470
= 8435 8390
+ 312 8
+ 5 2373
= 8437 8438
all 8439
spec 34 389 2156
spec 8440 51 8441
spec 8436 248 8442
subst 8434 8382 8293 8388 8443
refl 8430
law 8445
subst 8433 8429 8293 8444 8446
spec 8391 8425 8392
subst 8428 8430 8294 8447 8448
+ 8308 310
+ 8379 390
= 8451 8389
= 390 1
+ 248 51
= 1114 8395
spec 15 248 2156
spec 8455 51 8456
= 1 8320
= 8320 1
+ 248 0
s 8460
= 8401 193
add0 248
law 8463
refl 8461
law 8465
subst 8462 8460 248 8464 8466
addS 248 0
law 8468
subst 8459 8461 310 8467 8469
refl 8454
law 8471
subst 8458 8454 310 8470 8472
subst 8453 8454 8425 8457 8473
refl 8450
law 8475
subst 8452 310 8425 8474 8476
+ 1 390
= 7591 8478
refl 7589
law 8480
subst 8479 390 8308 8416 8481
subst 8283 8450 8426 8477 8482
subst 8283 8426 8294 8449 8483
subst 8283 8294 8285 8424 8484
subst 8283 8285 352 8291 8485
mp 7590 8282 8486
= 388 1488
imp 8488 89
all 8489
imp 8490 89
+ 1493 112
= 17 8492
imp 8493 89
all 8494
imp 8495 89
imp 8496 89
imp 8491 8497
imp 8498 89
imp 8499 89
imp 1485 8500
imp 8501 89
imp 8502 89
imp 266 8503
imp 8504 89
imp 8505 89
all 8506
imp 8507 89
imp 8508 89
all 8509
imp 8510 89
* 1486 112
s 8512
+ 8513 1
= 8514 1670
imp 8515 89
all 8516
imp 8517 89
+ 1675 8512
= 17 8519
imp 8520 89
all 8521
imp 8522 89
imp 8523 89
imp 8518 8524
imp 8525 89
imp 8526 89
imp 1667 8527
imp 8528 89
imp 8529 89
imp 266 8530
imp 8531 89
imp 8532 89
all 8533
imp 8534 89
imp 8535 89
all 8536
imp 8537 89
imp 8511 8538
spec 1037 351 2156
spec 8539 17 8540
mp 1806 8541 2156
mp 7588 8487 8542
* 1521 112
s 8544
+ 8545 1
= 8546 1599
imp 8547 89
all 8548
imp 8549 89
+ 1604 8544
= 17 8551
imp 8552 89
all 8553
imp 8554 89
imp 8555 89
imp 8550 8556
imp 8557 89
imp 8558 89
imp 1596 8559
imp 8560 89
imp 8561 89
imp 266 8562
imp 8563 89
imp 8564 89
all 8565
imp 8566 89
imp 8567 89
all 8568
imp 8569 89
imp 6143 8570
spec 1037 389 2156
spec 8571 5 8572
mp 1830 8573 2156
mp 7561 8543 8574
* 1053 112
s 8576
+ 8577 1
= 8578 1933
imp 8579 89
all 8580
imp 8581 89
+ 1938 8576
= 17 8583
imp 8584 89
all 8585
imp 8586 89
imp 8587 89
imp 8582 8588
imp 8589 89
imp 8590 89
imp 1930 8591
imp 8592 89
imp 8593 89
imp 266 8594
imp 8595 89
imp 8596 89
all 8597
imp 8598 89
imp 8599 89
all 8600
imp 8601 89
imp 6569 8602
spec 1037 248 2156
spec 8603 1 8604
mp 6093 8605 2156
mp 7534 8575 8606
* 7506 391
* 8608 1696
= 8609 1
* 5 3398
* 8611 127
* 390 8612
* 391 1
* 8614 112
* 310 8615
+ 8613 8616
* 17 391
* 8618 248
* 352 8619
* 7506 5
* 8621 127
* 390 8622
+ 8620 8623
= 8624 1
+ 3490 3597
* 352 112
+ 8627 3792
* 193 112
= 8628 8629
= 1 312
= 1 8286
subst 8632 8284 351 2156 8418
refl 351
law 8634
subst 8631 351 8284 8633 8635
= 8628 1
+ 6215 6239
+ 17 8638
+ 17 8639
* 8285 17
* 8287 112
= 1 8642
= 8642 1
* 8294 17
+ 51 8299
* 8646 112
= 8647 1
* 51 17
* 8293 17
+ 8649 8650
* 51 112
* 8299 112
+ 8652 8653
= 8654 1
+ 17 8650
+ 112 8653
= 8657 113
= 8653 1
* 8292 17
+ 8649 8660
* 8298 112
+ 8652 8662
= 8663 1
+ 17 8660
+ 112 8662
= 8666 113
= 8662 1
+ 6225 6252
+ 6227 7184
= 8670 1
+ 6215 6252
* 112 389
+ 8673 7184
+ 8673 1
= 8674 8675
refl 8672
law 8677
subst 8676 6252 6239 7189 8678
+ 1 7184
= 8670 8680
refl 8669
law 8682
subst 8681 6225 6215 6233 8683
subst 8671 8672 8638 8679 8684
* 8298 1
+ 6203 6202
= 8686 8687
* 8335 1
+ 6202 59
= 8689 8690
all 8691
spec 80 248 2156
spec 8692 389 8693
spec 8688 17 8694
subst 8668 8669 8638 8685 8695
refl 8665
law 8697
subst 8667 8660 8638 8696 8698
+ 1 8662
= 8663 8700
spec 56 17 2156
refl 8661
law 8703
subst 8701 8649 17 8702 8704
subst 8664 8665 8639 8699 8705
* 8299 1
+ 55 8686
= 8707 8708
* 8350 1
+ 55 59
= 8710 8711
all 8712
spec 80 51 2156
spec 8713 8292 8714
spec 8709 17 8715
subst 8659 8661 8639 8706 8716
refl 8656
law 8718
subst 8658 8650 8639 8717 8719
+ 1 8653
= 8654 8721
refl 8651
law 8723
subst 8722 8649 17 8702 8724
subst 8655 8656 8640 8720 8725
* 8646 1
+ 55 8707
= 8727 8728
spec 8713 8293 8714
spec 8729 17 8730
subst 8648 8651 8640 8726 8731
= 8642 6254
refl 8641
law 8734
subst 8733 8285 8294 8423 8735
subst 8644 8645 8640 8732 8736
subst 8643 8641 8640 8737 8735
+ 17 6239
+ 17 6215
+ 8739 8740
* 112 351
+ 112 8742
+ 112 8673
+ 8743 8744
= 8745 1
+ 6239 8740
+ 17 8747
+ 8742 8744
+ 112 8749
= 8750 113
= 8749 1
+ 6239 6215
+ 17 8753
+ 8742 8673
+ 112 8755
= 8756 113
+ 8742 1
+ 1 8742
= 8758 8759
spec 15 6239 2156
spec 8760 6215 8761
refl 8754
law 8763
subst 8757 8753 8638 8762 8764
+ 8742 113
+ 112 8758
= 8766 8767
* 127 312
+ 8769 8
+ 8769 1
+ 5 8771
= 8770 8772
all 8773
spec 34 6239 2156
spec 8774 17 8775
spec 8768 6215 8776
subst 8752 8754 8639 8765 8777
refl 8748
law 8779
subst 8751 8747 8639 8778 8780
+ 8743 1
= 8782 8767
+ 127 5
+ 8784 1
+ 127 8
= 8785 8786
all 8787
spec 23 17 2156
spec 8788 6239 8789
spec 8783 8740 8790
subst 8746 8748 8640 8781 8791
+ 8739 3597
+ 8743 3792
= 8794 8782
= 3792 1
* 8425 17
* 8308 112
= 8798 1
+ 8649 6225
+ 8652 6227
= 8801 1
+ 17 6225
+ 112 6227
= 8804 113
refl 8803
law 8806
subst 8805 6225 6215 6233 8807
+ 1 6227
= 8801 8809
refl 8800
law 8811
subst 8810 8649 17 8702 8812
subst 8802 8803 8740 8808 8813
* 8308 1
+ 55 6203
= 8815 8816
spec 8713 248 8714
spec 8817 17 8818
subst 8799 8800 8740 8814 8819
= 3792 6254
refl 3597
law 8822
subst 8821 310 8425 8474 8823
subst 8796 8797 8740 8820 8824
refl 8793
law 8826
subst 8795 3597 8740 8825 8827
+ 1 3792
= 8628 8829
= 8627 1
* 8308 17
* 8379 112
= 8833 1
+ 8649 6252
+ 8652 7184
= 8836 1
+ 17 6252
+ 112 7184
= 8839 113
refl 8838
law 8841
subst 8840 6252 6239 7189 8842
= 8836 8680
refl 8835
law 8845
subst 8844 8649 17 8702 8846
subst 8837 8838 8739 8843 8847
* 8379 1
+ 55 6202
= 8849 8850
spec 8713 389 8714
spec 8851 17 8852
subst 8834 8835 8739 8848 8853
= 8627 6254
refl 3490
law 8856
subst 8855 390 8308 8416 8857
subst 8831 8832 8739 8854 8858
refl 8626
law 8860
subst 8830 3490 8739 8859 8861
subst 8637 8793 8741 8828 8862
subst 8637 8741 8640 8792 8863
subst 8637 8640 8641 8738 8864
subst 8630 8284 351 8636 8865
* 352 1
+ 8867 8623
= 8868 8628
= 1 8619
+ 389 310
= 8871 351
+ 351 390
= 8873 312
* 70 248
= 8875 112
imp 7643 8876
imp 1806 8877
imp 6321 8878
imp 8874 8879
imp 6353 8880
+ 312 352
= 8882 341
= 2172 127
imp 7771 8884
imp 2969 8885
imp 6410 8886
imp 8883 8887
imp 6384 8888
all 8889
+ 341 313
= 8891 267
imp 7871 3427
imp 1194 8893
imp 1157 8894
imp 8892 8895
imp 6519 8896
all 8897
all 8898
imp 417 1196
imp 2449 8900
imp 2425 8901
imp 2389 8902
imp 6679 8903
all 8904
all 8905
all 8906
imp 6693 1112
imp 6762 1200
imp 8909 89
imp 8910 89
imp 6738 8911
imp 8912 89
imp 8913 89
imp 6702 8914
imp 8915 89
imp 8916 89
all 8917
imp 8918 89
imp 8919 89
all 8920
imp 8921 89
imp 8922 89
all 8923
imp 8924 89
imp 8925 89
all 8926
imp 8927 89
imp 6700 8928
imp 8929 89
imp 8908 8930
imp 8931 89
imp 2745 1453
imp 2721 8933
imp 2686 8934
imp 8932 8935
all 8936
all 8937
all 8938
all 8939
= 6801 389
imp 8941 89
all 8942
imp 8943 89
imp 8944 1112
= 1114 1158
imp 8946 89
all 8947
imp 8948 89
= 1119 2687
imp 6849 1203
imp 8951 89
imp 8952 89
imp 8950 8953
imp 8954 89
imp 8955 89
all 8956
imp 8957 89
imp 8958 89
all 8959
imp 8960 89
imp 8961 89
all 8962
imp 8963 89
imp 8964 89
all 8965
imp 8966 89
imp 8949 8967
imp 8968 89
imp 8945 8969
imp 8970 89
= 1043 1129
imp 3089 1454
imp 8972 8973
imp 8971 8974
all 8975
all 8976
all 8977
all 8978
all 8979
spec 1463 351 2156
spec 8980 389 8981
spec 8940 127 8982
spec 8907 310 8983
spec 8899 17 8984
spec 8890 5 8985
spec 8881 3398 8986
mp 3363 8987 2156
= 8873 1
subst 8632 8284 8293 8420 8418
= 8873 2160
refl 8871
law 8992
subst 8991 310 8425 8474 8993
subst 8989 8429 8293 8444 8994
subst 8989 8293 8284 8990 8995
subst 8989 8284 351 2156 8996
mp 8872 8988 8997
mp 1806 8998 2156
mp 1830 8999 2156
mp 7534 9000 8606
refl 8612
law 9002
subst 8870 8612 17 9001 9003
+ 8627 3307
= 9005 8628
= 1 8622
= 8284 351
imp 5113 2165
imp 5144 3431
imp 9010 89
imp 9011 89
imp 2425 9012
imp 9013 89
imp 9014 89
imp 5120 9015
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
imp 5118 9029
imp 9030 89
imp 9009 9031
imp 9032 89
= 2679 313
imp 9034 89
all 9035
imp 9036 89
imp 9037 1112
= 2382 341
imp 9039 89
all 9040
imp 9041 89
= 7657 1166
imp 7682 1200
imp 9044 89
imp 9045 89
imp 2721 9046
imp 9047 89
imp 9048 89
imp 9043 9049
imp 9050 89
imp 9051 89
all 9052
imp 9053 89
imp 9054 89
all 9055
imp 9056 89
imp 9057 89
all 9058
imp 9059 89
imp 9060 89
all 9061
imp 9062 89
imp 9042 9063
imp 9064 89
imp 9038 9065
imp 9066 89
= 8286 312
* 7644 127
= 9069 112
imp 6569 9070
imp 7588 9071
imp 6321 9072
imp 9068 9073
imp 9067 9074
= 3047 1053
imp 9076 89
all 9077
imp 9078 89
imp 9079 3334
= 2679 267
imp 9081 89
all 9082
imp 9083 89
= 7783 1129
imp 7808 6329
imp 9086 89
imp 9087 89
imp 3089 9088
imp 9089 89
imp 9090 89
imp 9085 9091
imp 9092 89
imp 9093 89
all 9094
imp 9095 89
imp 9096 89
all 9097
imp 9098 89
imp 9099 89
all 9100
imp 9101 89
imp 9102 89
all 9103
imp 9104 89
imp 9084 9105
imp 9106 89
imp 9080 9107
imp 9108 89
+ 313 351
= 9110 341
= 1549 127
imp 6143 9112
imp 4479 9113
imp 6410 9114
imp 9111 9115
imp 9109 9116
all 9117
= 6418 1521
imp 9119 89
all 9120
imp 9121 89
imp 9122 3268
= 3047 1045
imp 9124 89
all 9125
imp 9126 89
= 7883 1158
imp 7943 6360
imp 9129 89
imp 9130 89
imp 6465 9131
imp 9132 89
imp 9133 89
imp 9128 9134
imp 9135 89
imp 9136 89
all 9137
imp 9138 89
imp 9139 89
all 9140
imp 9141 89
imp 9142 89
all 9143
imp 9144 89
imp 9145 89
all 9146
imp 9147 89
imp 9127 9148
imp 9149 89
imp 9123 9150
imp 9151 89
+ 1053 312
= 9153 267
imp 8511 2173
imp 5045 9155
imp 1157 9156
imp 9154 9157
imp 9152 9158
all 9159
all 9160
= 6577 1486
imp 9162 89
all 9163
imp 9164 89
imp 9165 6423
= 6418 1166
imp 9167 89
all 9168
imp 9169 89
= 7993 1121
imp 8053 6495
imp 9172 89
imp 9173 89
imp 6625 9174
imp 9175 89
imp 9176 89
imp 9171 9177
imp 9178 89
imp 9179 89
all 9180
imp 9181 89
imp 9182 89
all 9183
imp 9184 89
imp 9185 89
all 9186
imp 9187 89
imp 9188 89
all 9189
imp 9190 89
imp 9170 9191
imp 9192 89
imp 9166 9193
imp 9194 89
imp 417 3427
imp 5144 9196
imp 2425 9197
imp 5120 9198
imp 9195 9199
all 9200
all 9201
all 9202
= 6689 1167
imp 9204 89
all 9205
imp 9206 89
imp 9207 1112
= 6577 1129
imp 9209 89
all 9210
imp 9211 89
= 8103 2390
imp 6738 8166
imp 9214 89
imp 9215 89
imp 9213 9216
imp 9217 89
imp 9218 89
all 9219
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
imp 9212 9230
imp 9231 89
imp 9208 9232
imp 9233 89
imp 7682 1453
imp 2721 9235
imp 9043 9236
imp 9234 9237
all 9238
all 9239
all 9240
all 9241
spec 8980 390 8981
spec 9242 112 9243
spec 9203 248 9244
spec 9161 17 9245
spec 9118 391 9246
spec 9075 1 9247
mp 9033 9248 2156
mp 9008 9249 2156
mp 1806 9250 2156
mp 7561 9251 8574
mp 6093 9252 2156
refl 8615
law 9254
subst 9007 8615 17 9253 9255
subst 9006 17 8615 9256 8861
subst 8869 17 8612 9004 9257
subst 8625 8626 7506 8866 9258
* 5 112
* 1 9260
* 112 248
* 5 9262
* 1 9263
* 248 389
* 112 9265
* 5 9266
* 1 9267
* 5 8673
* 1 9269
* 5 127
* 1 9271
* 127 248
* 5 9273
* 1 9274
* 127 9265
* 5 9276
* 1 9277
* 127 389
* 5 9279
* 1 9280
+ 9278 9281
+ 9275 9282
+ 9272 9283
+ 9270 9284
+ 9268 9285
+ 9264 9286
+ 9261 9287
= 1 8624
+ 9268 9270
+ 9264 9290
+ 9261 9291
+ 9284 9292
* 17 9265
* 5 9294
* 389 351
* 248 9296
* 17 9297
* 5 9298
* 248 351
* 17 9300
* 5 9301
+ 9299 9302
+ 9295 9303
+ 6216 9304
* 17 127
* 5 9306
* 17 9279
* 5 9308
* 127 9296
* 17 9310
* 5 9311
* 127 351
* 17 9313
* 5 9314
+ 9312 9315
+ 9309 9316
+ 9307 9317
+ 9305 9318
= 9319 1
+ 9270 9283
+ 9268 9321
+ 9264 9322
+ 9261 9323
+ 9272 9324
+ 9315 9304
+ 9312 9326
+ 9309 9327
+ 9307 9328
+ 6216 9329
= 9330 1
+ 9272 9323
+ 9261 9332
+ 6216 9328
+ 9307 9334
+ 9307 1
= 9335 9336
= 9334 1
+ 9272 9322
+ 9264 9339
+ 6216 9327
+ 9309 9341
+ 9309 1
= 9342 9343
= 9341 1
+ 9272 9321
+ 9268 9346
+ 6216 9326
+ 9312 9348
+ 9312 1
= 9349 9350
+ 9315 1
+ 6216 9352
+ 6216 1
+ 9315 9354
= 9353 9355
* 17 8673
+ 9357 8
+ 9357 1
+ 5 9359
= 9358 9360
all 9361
spec 34 9272 2156
spec 9362 9270 9363
spec 9356 9283 9364
refl 9347
law 9366
subst 9351 9346 9285 9365 9367
+ 6216 9350
+ 9312 9354
= 9369 9370
spec 9362 9268 9363
spec 9371 9321 9372
subst 9345 9347 9286 9368 9373
refl 9340
law 9375
subst 9344 9339 9286 9374 9376
+ 6216 9343
+ 9309 9354
= 9378 9379
spec 9362 9264 9363
spec 9380 9322 9381
subst 9338 9340 9287 9377 9382
refl 9333
law 9384
subst 9337 9332 9287 9383 9385
+ 6216 9336
+ 9307 9354
= 9387 9388
spec 9362 9261 9363
spec 9389 9323 9390
subst 9331 9333 9288 9386 9391
+ 9283 9292
+ 9272 9393
+ 9304 9318
+ 6216 9395
= 9396 9354
= 9395 1
+ 9270 9282
+ 9268 9399
+ 9264 9400
+ 9261 9401
+ 9275 9402
+ 9315 9303
+ 9312 9404
+ 9309 9405
+ 9307 9406
+ 9295 9407
= 9408 1
+ 9275 9401
+ 9261 9410
+ 9295 9406
+ 9307 9412
= 9413 9336
= 9412 1
+ 9275 9400
+ 9264 9416
+ 9295 9405
+ 9309 9418
= 9419 9343
= 9418 1
+ 9275 9399
+ 9268 9422
+ 9295 9404
+ 9312 9424
= 9425 9350
+ 9295 9352
+ 9295 1
+ 9315 9428
= 9427 9429
* 112 9296
* 17 9431
+ 9432 8
+ 9432 1
+ 5 9434
= 9433 9435
all 9436
spec 34 9275 2156
spec 9437 9270 9438
spec 9430 9282 9439
refl 9423
law 9441
subst 9426 9422 9321 9440 9442
+ 9295 9350
+ 9312 9428
= 9444 9445
spec 9437 9268 9438
spec 9446 9399 9447
subst 9421 9423 9322 9443 9448
refl 9417
law 9450
subst 9420 9416 9322 9449 9451
+ 9295 9343
+ 9309 9428
= 9453 9454
spec 9437 9264 9438
spec 9455 9400 9456
subst 9415 9417 9323 9452 9457
refl 9411
law 9459
subst 9414 9410 9323 9458 9460
+ 9295 9336
+ 9307 9428
= 9462 9463
spec 9437 9261 9438
spec 9464 9401 9465
subst 9409 9411 9324 9461 9466
+ 9282 9292
+ 9275 9468
+ 9303 9318
+ 9295 9470
= 9471 9428
= 9470 1
+ 9270 9281
+ 9268 9474
+ 9264 9475
+ 9261 9476
+ 9278 9477
+ 9315 9302
+ 9312 9479
+ 9309 9480
+ 9307 9481
+ 9299 9482
= 9483 1
+ 9278 9476
+ 9261 9485
+ 9299 9481
+ 9307 9487
= 9488 9336
= 9487 1
+ 9278 9475
+ 9264 9491
+ 9299 9480
+ 9309 9493
= 9494 9343
= 9493 1
+ 9278 9474
+ 9268 9497
+ 9299 9479
+ 9312 9499
= 9500 9350
+ 9299 9352
+ 9299 1
+ 9315 9503
= 9502 9504
* 351 312
* 389 9506
* 112 9507
* 17 9508
+ 9509 8
+ 9509 1
+ 5 9511
= 9510 9512
all 9513
spec 34 9278 2156
spec 9514 9270 9515
spec 9505 9281 9516
refl 9498
law 9518
subst 9501 9497 9399 9517 9519
+ 9299 9350
+ 9312 9503
= 9521 9522
spec 9514 9268 9515
spec 9523 9474 9524
subst 9496 9498 9400 9520 9525
refl 9492
law 9527
subst 9495 9491 9400 9526 9528
+ 9299 9343
+ 9309 9503
= 9530 9531
spec 9514 9264 9515
spec 9532 9475 9533
subst 9490 9492 9401 9529 9534
refl 9486
law 9536
subst 9489 9485 9401 9535 9537
+ 9299 9336
+ 9307 9503
= 9539 9540
spec 9514 9261 9515
spec 9541 9476 9542
subst 9484 9486 9402 9538 9543
+ 9281 9292
+ 9278 9545
+ 9302 9318
+ 9299 9547
= 9548 9503
= 9547 1
+ 9281 9291
+ 9261 9551
+ 9302 9317
+ 9307 9553
= 9554 9336
= 9553 1
+ 9281 9290
+ 9264 9557
+ 9302 9316
+ 9309 9559
= 9560 9343
= 9559 1
+ 9281 9270
+ 9268 9563
+ 9302 9315
+ 9312 9565
= 9566 9350
+ 9302 1
+ 1 9302
= 9568 9569
spec 15 9281 2156
spec 9570 9270 9571
refl 9564
law 9573
subst 9567 9563 9474 9572 9574
+ 9302 9350
+ 9312 9568
= 9576 9577
* 389 312
* 112 9579
* 17 9580
+ 9581 8
+ 9581 1
+ 5 9583
= 9582 9584
all 9585
spec 34 9281 2156
spec 9586 9268 9587
spec 9578 9270 9588
subst 9562 9564 9475 9575 9589
refl 9558
law 9591
subst 9561 9557 9475 9590 9592
+ 9302 9343
+ 9309 9568
= 9594 9595
spec 9586 9264 9587
spec 9596 9290 9597
subst 9556 9558 9476 9593 9598
refl 9552
law 9600
subst 9555 9551 9476 9599 9601
+ 9302 9336
+ 9307 9568
= 9603 9604
spec 9586 9261 9587
spec 9605 9291 9606
subst 9550 9552 9477 9602 9607
refl 9546
law 9609
subst 9549 9545 9477 9608 9610
+ 9303 1
+ 9299 9568
= 9612 9613
+ 9509 5
+ 9615 1
= 9616 9510
all 9617
spec 23 9278 2156
spec 9618 9281 9619
spec 9614 9292 9620
subst 9473 9546 9478 9611 9621
subst 9473 9478 9402 9544 9622
refl 9469
law 9624
subst 9472 9468 9402 9623 9625
+ 9304 1
+ 9295 9612
= 9627 9628
+ 9432 5
+ 9630 1
= 9631 9433
all 9632
spec 23 9275 2156
spec 9633 9282 9634
spec 9629 9292 9635
subst 9398 9469 9403 9626 9636
subst 9398 9403 9324 9467 9637
refl 9394
law 9639
subst 9397 9393 9324 9638 9640
+ 9305 1
+ 6216 9627
= 9642 9643
+ 9357 5
+ 9645 1
= 9646 9358
all 9647
spec 23 9272 2156
spec 9648 9283 9649
spec 9644 9292 9650
subst 9320 9394 9325 9641 9651
subst 9320 9325 9288 9392 9652
+ 9284 8616
+ 9305 8623
= 9655 9642
= 8623 1
+ 9261 9270
* 8425 9658
+ 9307 9315
* 8308 9660
= 9661 1
+ 9264 9268
+ 9658 9663
+ 9309 9312
+ 9660 9665
= 9666 1
+ 9270 9663
+ 9261 9668
+ 9315 9665
+ 9307 9670
= 9671 9336
= 9670 1
+ 9270 9268
+ 9264 9674
+ 9315 9312
+ 9309 9676
= 9677 9343
+ 1 9315
= 9352 9679
spec 15 9270 2156
spec 9680 9268 9681
refl 9675
law 9683
subst 9678 9674 9290 9682 9684
+ 9315 9343
+ 9309 9352
= 9686 9687
* 248 312
* 112 9689
* 17 9690
+ 9691 8
+ 9691 1
+ 5 9693
= 9692 9694
all 9695
spec 34 9270 2156
spec 9696 9264 9697
spec 9688 9268 9698
subst 9673 9675 9291 9685 9699
refl 9669
law 9701
subst 9672 9668 9291 9700 9702
+ 9660 1
+ 9307 9352
= 9704 9705
* 17 9262
+ 9707 5
+ 9708 1
+ 9707 8
= 9709 9710
all 9711
spec 23 9261 2156
spec 9712 9270 9713
spec 9706 9663 9714
subst 9667 9669 9292 9703 9715
* 51 9658
* 248 9658
+ 9717 9718
* 51 9660
* 389 9660
+ 9720 9721
= 9722 1
+ 9658 9718
+ 9660 9721
= 9725 9704
= 9721 1
* 248 9261
* 248 9270
+ 9728 9729
* 389 9307
* 389 9315
+ 9731 9732
= 9733 1
+ 9264 9729
+ 9309 9732
= 9736 9343
= 9732 1
* 248 9269
* 1 9739
* 389 9314
* 5 9741
= 9742 59
= 9741 1
* 248 8673
* 5 9745
* 389 9313
* 17 9747
= 9748 70
= 9747 1
* 9262 389
* 9279 1
* 127 6203
= 9752 9753
* 6250 1
* 248 59
= 9755 9756
all 9757
spec 86 112 2156
spec 9758 248 9759
spec 9754 389 9760
* 248 112
* 9762 389
* 389 127
* 9764 351
= 9765 7173
spec 6231 112 6232
refl 9763
law 9768
subst 9766 9762 9262 9767 9769
= 1 9765
* 9764 1
* 127 1
* 389 9773
= 9772 9774
spec 6268 112 6269
spec 9775 389 9776
subst 9771 9763 9745 9777 9769
subst 9750 9763 9751 9770 9778
subst 9750 9751 9266 9761 9779
refl 9746
law 9781
subst 9749 9745 9266 9780 9782
* 6237 8673
spec 6242 8673 6248
* 6250 8673
* 6252 9313
* 1 9313
= 9787 9788
refl 9786
law 9790
subst 9789 6250 6237 6256 9791
= 1 9787
spec 6263 8673 6270
subst 9793 9786 9739 9794 9791
subst 9744 9786 9784 9792 9795
subst 9744 9784 9746 9785 9796
subst 9744 9746 9267 9783 9797
refl 9740
law 9799
subst 9743 9739 9267 9798 9800
* 1 248
* 9802 9269
* 7193 1
* 5 6203
= 9804 9805
spec 86 1 2156
spec 85 248 9807
spec 9806 9269 9808
* 248 1
* 9810 9269
* 7201 9314
* 1 9314
= 9812 9813
spec 6231 1 6232
refl 9811
law 9816
subst 9814 9810 9802 9815 9817
= 1 9812
* 7201 1
* 389 59
= 9820 9821
spec 6268 1 6269
spec 9822 9269 9823
subst 9819 9811 9729 9824 9817
subst 9738 9811 9803 9818 9825
subst 9738 9803 9740 9809 9826
subst 9738 9740 9268 9801 9827
refl 9735
law 9829
subst 9737 9729 9268 9828 9830
+ 1 9732
= 9733 9832
= 9731 1
* 248 9260
* 1 9835
* 389 9306
* 5 9837
= 9838 59
= 9837 1
* 5 9762
* 17 9764
= 9842 70
refl 9841
law 9844
subst 9843 9762 9262 9767 9845
* 6237 112
spec 6242 112 6248
* 6250 112
* 6252 127
* 1 127
= 9850 9851
refl 9849
law 9853
subst 9852 6250 6237 6256 9854
= 1 9850
spec 6263 112 6270
subst 9856 9849 9835 9857 9854
subst 9840 9849 9847 9855 9858
subst 9840 9847 9841 9848 9859
subst 9840 9841 9263 9846 9860
refl 9836
law 9862
subst 9839 9835 9263 9861 9863
* 9802 9260
spec 9806 9260 9808
* 9810 9260
* 7201 9306
* 1 9306
= 9868 9869
refl 9867
law 9871
subst 9870 9810 9802 9815 9872
= 1 9868
spec 9822 9260 9823
subst 9874 9867 9728 9875 9872
subst 9834 9867 9865 9873 9876
subst 9834 9865 9836 9866 9877
subst 9834 9836 9264 9864 9878
refl 9730
law 9880
subst 9833 9728 9264 9879 9881
subst 9734 9735 9663 9831 9882
* 389 9336
+ 9731 6203
= 9884 9885
* 351 8
+ 6264 6202
= 9887 9888
all 9889
spec 74 248 2156
spec 9890 9261 9891
spec 9886 9270 9892
subst 9727 9730 9663 9883 9893
refl 9724
law 9895
subst 9726 9718 9663 9894 9896
+ 1 9721
= 9722 9898
= 9720 1
* 51 9261
* 51 9270
+ 9901 9902
* 51 9307
* 51 9315
+ 9904 9905
= 9906 1
+ 9261 9902
+ 9307 9905
= 9909 9336
spec 56 9270 2156
refl 9908
law 9912
subst 9910 9902 9270 9911 9913
+ 1 9905
= 9906 9915
spec 56 9261 2156
refl 9903
law 9918
subst 9916 9901 9261 9917 9919
subst 9907 9908 9658 9914 9920
* 51 9336
+ 9904 55
= 9922 9923
* 51 8
+ 252 55
= 9925 9926
all 9927
spec 74 51 2156
spec 9928 9261 9929
spec 9924 9270 9930
subst 9900 9903 9658 9921 9931
refl 9719
law 9933
subst 9899 9717 9658 9932 9934
subst 9723 9724 9664 9897 9935
spec 8817 9658 8818
subst 9662 9719 9664 9936 9937
subst 9662 9664 9292 9716 9938
* 8425 8615
* 8308 8622
= 9941 8815
= 8622 1
* 1 7193
+ 64 9944
* 9945 112
* 5 7195
+ 6220 9947
* 9948 127
= 9949 1
* 64 112
* 9944 112
+ 9951 9952
* 6220 127
* 9947 127
+ 9954 9955
= 9956 1
+ 9261 9952
+ 9307 9955
= 9959 9336
= 9955 1
* 7193 112
* 1 9962
* 7195 127
* 5 9964
= 9965 59
= 9964 1
* 5 6227
* 351 127
* 17 9969
= 9970 70
spec 7187 112 7188
refl 9968
law 9973
subst 9971 6227 8673 9972 9974
spec 7198 112 7199
subst 9967 9968 9269 9975 9976
refl 9963
law 9978
subst 9966 9962 9269 9977 9979
* 9947 1
* 5 7196
= 9981 9982
spec 85 7193 9807
spec 9983 112 9984
subst 9961 9963 9270 9980 9985
refl 9958
law 9987
subst 9960 9952 9270 9986 9988
+ 1 9955
= 9956 9990
* 6220 1
* 5 70
= 9992 9993
spec 85 5 9807
spec 9994 112 9995
refl 9953
law 9997
subst 9991 9951 9261 9996 9998
subst 9957 9958 9658 9989 9999
* 9948 1
+ 9992 9981
= 10001 10002
+ 6222 5
* 10004 1
+ 6286 59
= 10005 10006
all 10007
spec 80 64 2156
spec 10008 9944 10009
spec 10003 112 10010
subst 9950 9953 9658 10000 10011
= 8622 9851
= 8621 1
+ 5 7193
* 10015 1
+ 17 7195
* 10017 5
= 10018 1
+ 59 9804
* 7195 5
+ 69 10021
= 10022 1
+ 64 9804
+ 6220 10021
+ 6220 1
= 10025 10026
= 10021 1
* 5 6230
* 5 351
* 17 10030
= 10031 1
* 64 389
spec 9994 389 9995
* 69 351
= 10035 7173
* 1 17
= 70 10037
spec 66 5 2156
spec 10038 1 10039
refl 2172
law 10041
subst 10036 59 64 10040 10042
= 1 10035
spec 6246 1 6247
spec 84 389 10045
subst 10044 2172 10029 10046 10042
subst 10032 2172 10033 10043 10047
subst 10032 10033 9944 10034 10048
* 17 6264
= 10050 70
spec 7187 1 7188
refl 9805
law 10053
subst 10051 6203 6230 10052 10054
spec 7198 1 7199
subst 10028 9805 10029 10055 10056
subst 10028 10029 9944 10049 10057
refl 10024
law 10059
subst 10027 9804 9944 10058 10060
+ 1 10021
= 10022 10062
refl 10020
law 10064
subst 10063 59 64 10040 10065
subst 10023 10024 9945 10061 10066
* 10017 1
+ 70 7196
= 10068 10069
* 135 1
+ 492 59
= 10071 10072
all 10073
spec 80 5 2156
spec 10074 7193 10075
spec 10070 1 10076
subst 10019 10020 9945 10067 10077
= 8621 64
= 7506 1
* 8308 5
* 8379 17
= 10082 1
+ 252 7201
+ 8649 7203
= 10085 1
+ 5 7201
+ 17 7203
= 10088 25
refl 10087
law 10090
subst 10089 7201 7193 7206 10091
+ 1 7203
= 10085 10093
spec 56 5 2156
refl 10084
law 10096
subst 10094 252 5 10095 10097
subst 10086 10087 10015 10092 10098
spec 8851 5 8852
subst 10083 10084 10015 10099 10100
= 7506 10037
refl 391
law 10103
subst 10102 390 8308 8416 10104
subst 10080 10081 10015 10101 10105
refl 8614
law 10107
subst 10079 391 10015 10106 10108
subst 10014 10016 9945 10078 10109
subst 10013 8614 9945 10110 9255
subst 9943 9946 9658 10012 10111
refl 9940
law 10113
subst 9942 8615 9658 10112 10114
* 1 8622
= 8623 10116
refl 8616
law 10118
subst 10117 310 8425 8474 10119
subst 9657 9940 9659 10115 10120
subst 9657 9659 9292 9939 10121
refl 9654
law 10123
subst 9656 8616 9292 10122 10124
+ 1 8623
= 8624 10126
= 8620 1
+ 9272 9275
* 8308 10129
+ 6216 9295
* 8379 10131
= 10132 1
+ 10129 9282
+ 10131 1
+ 6216 9428
= 10135 10136
spec 9648 9275 9649
spec 10137 9282 10138
* 51 10129
* 389 10129
+ 10140 10141
* 51 10131
* 351 10131
+ 10143 10144
= 10145 1
+ 10129 10141
+ 10131 10144
= 10148 10135
= 10144 1
+ 9281 9278
spec 9570 9278 9571
* 389 9272
* 389 9275
+ 10153 10154
* 351 6216
* 351 9295
+ 10156 10157
= 10158 1
+ 9281 10154
+ 9302 10157
= 10161 9568
= 10157 1
* 389 9274
* 1 10164
* 351 9294
* 5 10166
= 10167 59
= 10166 1
* 389 9273
* 5 10170
* 351 9265
* 17 10172
= 10173 70
= 10172 1
* 389 248
* 127 10176
* 351 389
* 248 10178
= 10179 9810
spec 7187 248 7188
refl 10177
law 10182
subst 10180 10176 9265 10181 10183
* 9279 248
* 9300 1
* 248 6202
= 10186 10187
all 9822
spec 86 127 2156
spec 10189 389 10190
spec 10188 248 10191
* 9764 248
* 351 248
* 10194 389
= 10195 6230
spec 7187 127 7188
refl 10193
law 10198
subst 10196 9764 9279 10197 10199
= 1 10195
* 10194 1
* 351 9810
= 10202 10203
spec 7218 127 7219
spec 10204 248 10205
subst 10201 10193 10170 10206 10199
subst 10175 10193 10185 10200 10207
subst 10175 10185 10177 10192 10208
subst 10175 10177 9276 10184 10209
refl 10171
law 10211
subst 10174 10170 9276 10210 10212
* 7193 9273
spec 7198 9273 7199
* 7201 9273
* 7203 9265
* 1 9265
= 10217 10218
refl 10216
law 10220
subst 10219 7201 7193 7206 10221
= 1 10217
spec 7213 9273 7220
subst 10223 10216 10164 10224 10221
subst 10169 10216 10214 10222 10225
subst 10169 10214 10171 10215 10226
subst 10169 10171 9277 10213 10227
refl 10165
law 10229
subst 10168 10164 9277 10228 10230
* 6230 9274
* 10030 1
* 5 6202
= 10233 10234
spec 85 389 9807
spec 10235 9274 10236
* 6203 9274
* 6264 9294
* 1 9294
= 10239 10240
refl 10238
law 10242
subst 10241 6203 6230 10052 10243
= 1 10239
spec 7218 1 7219
spec 6267 9274 10246
subst 10245 10238 10154 10247 10243
subst 10163 10238 10232 10244 10248
subst 10163 10232 10165 10237 10249
subst 10163 10165 9278 10231 10250
refl 10160
law 10252
subst 10162 10154 9278 10251 10253
+ 1 10157
= 10158 10255
= 10156 1
* 389 9271
* 1 10258
* 351 6215
* 5 10260
= 10261 59
= 10260 1
* 5 9764
* 17 10194
= 10265 70
refl 10264
law 10267
subst 10266 9764 9279 10197 10268
* 7193 127
spec 7198 127 7199
* 7201 127
* 7203 248
= 10273 9802
refl 10272
law 10275
subst 10274 7201 7193 7206 10276
= 1 10273
spec 7213 127 7220
subst 10278 10272 10258 10279 10276
subst 10263 10272 10270 10277 10280
subst 10263 10270 10264 10271 10281
subst 10263 10264 9280 10269 10282
refl 10259
law 10284
subst 10262 10258 9280 10283 10285
* 6230 9271
spec 10235 9271 10236
* 6203 9271
* 6264 6215
* 1 6215
= 10290 10291
refl 10289
law 10293
subst 10292 6203 6230 10052 10294
= 1 10290
spec 6267 9271 10246
subst 10296 10289 10153 10297 10294
subst 10257 10289 10287 10295 10298
subst 10257 10287 10259 10288 10299
subst 10257 10259 9281 10286 10300
refl 10155
law 10302
subst 10256 10153 9281 10301 10303
subst 10159 10160 10151 10254 10304
* 351 9354
+ 10156 6202
= 10306 10307
* 312 8
* 312 1
+ 7214 10310
= 10309 10311
all 10312
spec 74 389 2156
spec 10313 9272 10314
spec 10308 9275 10315
subst 10150 10155 10151 10305 10316
subst 10150 10151 9282 10152 10317
refl 10147
law 10319
subst 10149 10141 9282 10318 10320
+ 1 10144
= 10145 10322
= 10143 1
* 51 9272
* 51 9275
+ 10325 10326
* 51 6216
* 51 9295
+ 10328 10329
= 10330 1
+ 9272 10326
+ 6216 10329
= 10333 9354
spec 56 9275 2156
refl 10332
law 10336
subst 10334 10326 9275 10335 10337
+ 1 10329
= 10330 10339
spec 56 9272 2156
refl 10327
law 10342
subst 10340 10325 9272 10341 10343
subst 10331 10332 10129 10338 10344
* 51 9354
+ 10328 55
= 10346 10347
spec 9928 9272 9929
spec 10348 9275 10349
subst 10324 10327 10129 10345 10350
refl 10142
law 10352
subst 10323 10140 10129 10351 10353
subst 10146 10147 10134 10321 10354
spec 8851 10129 8852
subst 10133 10142 10134 10355 10356
subst 10133 10134 9284 10139 10357
* 8308 8612
* 8379 8619
= 10360 8849
= 8619 1
* 1 6237
+ 64 10363
* 10364 127
+ 6220 7169
* 10366 248
= 10367 1
* 64 127
* 10363 127
+ 10369 10370
* 7169 248
+ 6285 10372
= 10373 1
+ 9272 10370
+ 6216 10372
= 10376 9354
= 10372 1
* 6237 127
* 1 10379
* 6239 248
* 5 10381
= 10382 59
= 10381 1
* 248 127
* 5 10385
* 17 10176
= 10387 70
spec 6231 127 6232
refl 10386
law 10390
subst 10388 10385 9273 10389 10391
spec 6242 127 6248
subst 10384 10386 9274 10392 10393
refl 10380
law 10395
subst 10383 10379 9274 10394 10396
* 7169 1
* 5 6240
= 10398 10399
spec 85 6237 9807
spec 10400 127 10401
subst 10378 10380 9275 10397 10402
refl 10375
law 10404
subst 10377 10370 9275 10403 10405
+ 1 10372
= 10373 10407
spec 9994 127 9995
refl 10371
law 10410
subst 10408 10369 9272 10409 10411
subst 10374 10375 10129 10406 10412
* 10366 1
+ 9992 10398
= 10414 10415
spec 10008 10363 10009
spec 10416 127 10417
subst 10368 10371 10129 10413 10418
= 8619 9802
= 8618 1
+ 1 9802
* 5 10422
* 17 10015
= 10424 1
* 5 9802
+ 59 10426
* 17 7193
+ 69 10428
= 10429 1
+ 64 10426
+ 6220 10428
= 10432 10026
= 10428 1
* 64 248
spec 9994 248 9995
= 6207 6230
refl 1549
law 10438
subst 10437 59 64 10040 10439
= 1 6207
spec 84 248 10045
subst 10441 1549 10426 10442 10439
subst 10434 1549 10435 10440 10443
subst 10434 10435 10363 10436 10444
refl 10431
law 10446
subst 10433 10426 10363 10445 10447
+ 1 10428
= 10429 10449
refl 10427
law 10451
subst 10450 59 64 10040 10452
subst 10430 10431 10364 10448 10453
* 112 8
+ 148 492
= 10455 10456
all 10457
spec 74 5 2156
spec 10458 1 10459
spec 72 9802 10460
subst 10425 10427 10364 10454 10461
= 8618 70
= 391 1
* 8425 1
= 10081 1
+ 55 9810
= 10084 1
+ 1 9810
= 10087 8
refl 10469
law 10471
subst 10470 9810 9802 9815 10472
+ 1 7201
= 10084 10474
spec 56 1 2156
refl 10467
law 10477
subst 10475 55 1 10476 10478
subst 10468 10469 10422 10473 10479
spec 8817 1 8818
subst 10466 10467 10422 10480 10481
= 391 64
refl 3398
law 10484
subst 10483 310 8425 8474 10485
subst 10464 10465 10422 10482 10486
refl 8611
law 10488
subst 10463 3398 10422 10487 10489
subst 10421 10423 10364 10462 10490
subst 10420 8611 10364 10491 9003
subst 10362 10365 10129 10419 10492
refl 10359
law 10494
subst 10361 8612 10129 10493 10495
* 1 8619
= 8620 10497
refl 8613
law 10499
subst 10498 390 8308 8416 10500
subst 10128 10359 10130 10496 10501
subst 10128 10130 9284 10358 10502
refl 8617
law 10504
subst 10127 8613 9284 10503 10505
subst 8625 9654 9293 10125 10506
subst 8625 9293 9288 9653 10507
subst 9289 8617 9288 10508 10505
* 5 9265
* 1 10510
+ 10511 9944
+ 10363 10512
+ 64 10513
+ 112 127
* 10514 10515
* 17 9296
* 5 10517
+ 10518 9947
+ 7169 10519
+ 6220 10520
+ 127 248
* 10521 10522
= 10523 1
+ 9261 9272
+ 10525 9323
+ 9307 6216
+ 10527 9328
= 10528 1
+ 10527 1
= 10530 9388
spec 9712 9272 9713
spec 10531 9323 10532
subst 10529 9333 9288 9386 10533
* 64 10515
* 10513 10515
+ 10535 10536
* 6220 10522
* 10520 10522
+ 10538 10539
= 10540 1
+ 10525 10536
+ 10527 10539
= 10543 10530
= 10539 1
+ 9264 9275
+ 10546 9400
+ 9309 9295
+ 10548 9405
= 10549 1
+ 10548 1
= 10551 9454
* 112 9300
* 17 10553
+ 10554 5
+ 10555 1
+ 10554 8
= 10556 10557
all 10558
spec 23 9264 2156
spec 10559 9275 10560
spec 10552 9400 10561
subst 10550 9417 9323 9452 10562
* 10363 10515
* 10512 10515
+ 10564 10565
* 7169 10522
* 10519 10522
+ 10567 10568
= 10569 1
+ 10546 10565
+ 10548 10568
= 10572 10551
= 10568 1
+ 9268 9278
+ 10575 9474
+ 9312 9299
+ 10577 9479
= 10578 1
+ 10577 1
= 10580 9522
* 248 9506
* 112 10582
* 17 10583
+ 10584 5
+ 10585 1
+ 10584 8
= 10586 10587
all 10588
spec 23 9268 2156
spec 10589 9278 10590
spec 10581 9474 10591
subst 10579 9498 9400 9520 10592
* 10511 10515
* 9944 10515
+ 10594 10595
* 10518 10522
* 9947 10522
+ 10597 10598
= 10599 1
+ 10575 10595
+ 10577 10598
= 10602 10580
= 10598 1
* 9944 127
+ 9952 10605
* 9947 248
+ 9955 10607
= 10608 1
+ 9270 10605
+ 9315 10607
= 10611 9352
= 10607 1
* 1 10270
* 7195 248
* 5 10615
= 10616 59
= 10615 1
subst 10618 10264 9280 10269 10271
refl 10614
law 10620
subst 10617 10270 9280 10619 10621
spec 9983 127 9984
subst 10613 10614 9281 10622 10623
refl 10610
law 10625
subst 10612 10605 9281 10624 10626
+ 1 10607
= 10608 10628
refl 10606
law 10630
subst 10629 9952 9270 9986 10631
subst 10609 10610 9474 10627 10632
* 9947 128
+ 9955 9981
= 10634 10635
* 112 312
* 17 10637
* 10638 8
* 10638 5
* 10638 1
+ 10640 10641
= 10639 10642
all 10643
spec 74 9944 2156
spec 10644 112 10645
spec 10636 127 10646
subst 10604 10606 9474 10633 10647
refl 10601
law 10649
subst 10603 10595 9474 10648 10650
+ 1 10598
= 10599 10652
= 10597 1
* 10511 112
* 10511 127
+ 10655 10656
* 10518 127
* 10518 248
+ 10658 10659
= 10660 1
+ 9268 10656
+ 9312 10659
= 10663 9350
= 10659 1
* 10510 127
* 1 10666
* 10517 248
* 5 10668
= 10669 59
= 10668 1
* 9265 127
* 5 10672
* 9296 248
* 17 10674
= 10675 70
= 10674 1
* 248 9279
* 389 9300
= 10679 1
* 9273 389
* 9265 1
* 248 6203
= 10682 10683
spec 10189 248 10190
spec 10684 389 10685
* 10385 389
* 10176 351
= 10688 7173
refl 10687
law 10690
subst 10689 10385 9273 10389 10691
= 1 10688
* 10176 1
* 389 9810
= 10694 10695
spec 6268 127 6269
spec 10696 389 10697
subst 10693 10687 10678 10698 10691
subst 10680 10687 10681 10692 10699
subst 10680 10681 9276 10686 10700
* 248 9764
* 389 10194
= 10703 6203
refl 10702
law 10705
subst 10704 9764 9279 10197 10706
* 9296 1
* 389 6202
= 10708 10709
spec 6268 389 6269
spec 10710 127 10711
subst 10677 10702 10678 10707 10712
subst 10677 10678 9276 10701 10713
refl 10673
law 10715
subst 10676 10672 9276 10714 10716
* 10517 1
* 17 10708
= 10718 10719
spec 6246 9265 6247
spec 10720 127 10721
subst 10671 10673 9277 10717 10722
refl 10667
law 10724
subst 10670 10666 9277 10723 10725
* 10518 1
* 5 10718
= 10727 10728
spec 85 10510 9807
spec 10729 127 10730
subst 10665 10667 9278 10726 10731
refl 10662
law 10733
subst 10664 10656 9278 10732 10734
+ 1 10659
= 10660 10736
= 10658 1
* 10510 112
* 1 10739
* 10517 127
* 5 10741
= 10742 59
= 10741 1
* 9265 112
* 5 10745
* 9296 127
* 17 10747
= 10748 70
= 10747 1
* 248 6227
* 389 9969
= 10752 6203
refl 10751
law 10754
subst 10753 6227 8673 9972 10755
spec 10710 112 10711
subst 10750 10751 9745 10756 10757
subst 10750 9745 9266 9780 10758
refl 10746
law 10760
subst 10749 10745 9266 10759 10761
spec 10720 112 10721
subst 10744 10746 9267 10762 10763
refl 10740
law 10765
subst 10743 10739 9267 10764 10766
spec 10729 112 10730
subst 10738 10740 9268 10767 10768
refl 10657
law 10770
subst 10737 10655 9268 10769 10771
subst 10661 10662 10575 10735 10772
* 10518 128
+ 10658 10727
= 10774 10775
* 112 9506
* 17 10777
* 10778 8
* 10778 5
* 10778 1
+ 10780 10781
= 10779 10782
all 10783
spec 74 10511 2156
spec 10784 112 10785
spec 10776 127 10786
subst 10654 10657 10575 10773 10787
refl 10596
law 10789
subst 10653 10594 10575 10788 10790
subst 10600 10601 10576 10651 10791
* 10519 1
+ 10727 9981
= 10793 10794
+ 10778 5
* 10796 1
+ 10781 59
= 10797 10798
all 10799
spec 80 10511 2156
spec 10800 9944 10801
spec 10795 10515 10802
subst 10574 10596 10576 10792 10803
subst 10574 10576 9400 10593 10804
refl 10571
law 10806
subst 10573 10565 9400 10805 10807
+ 1 10568
= 10569 10809
= 10567 1
* 10363 112
+ 10812 10370
* 7169 127
+ 10814 10372
= 10815 1
+ 9264 10370
+ 9309 10372
= 10818 9343
refl 10817
law 10820
subst 10819 10370 9275 10403 10821
= 10815 10407
= 10814 1
* 1 9847
* 6239 127
* 5 10826
= 10827 59
= 10826 1
subst 10829 9841 9263 9846 9848
refl 10825
law 10831
subst 10828 9847 9263 10830 10832
spec 10400 112 10401
subst 10824 10825 9264 10833 10834
refl 10813
law 10836
subst 10823 10812 9264 10835 10837
subst 10816 10817 10546 10822 10838
* 7169 128
+ 10814 10398
= 10840 10841
* 17 8742
* 10843 8
* 10843 5
* 10843 1
+ 10845 10846
= 10844 10847
all 10848
spec 74 10363 2156
spec 10849 112 10850
spec 10842 127 10851
subst 10811 10813 10546 10839 10852
refl 10566
law 10854
subst 10810 10564 10546 10853 10855
subst 10570 10571 10547 10808 10856
* 10520 1
+ 10398 10793
= 10858 10859
+ 10843 5
* 10861 1
+ 10846 59
= 10862 10863
all 10864
spec 80 10363 2156
spec 10865 10512 10866
spec 10860 10515 10867
subst 10545 10566 10547 10857 10868
subst 10545 10547 9323 10563 10869
refl 10542
law 10871
subst 10544 10536 9323 10870 10872
+ 1 10539
= 10540 10874
= 10538 1
+ 9951 10369
+ 9954 6285
= 10878 1
+ 9261 10369
+ 9307 6285
= 10881 9336
refl 10880
law 10883
subst 10882 10369 9272 10409 10884
+ 1 6285
= 10878 10886
refl 10877
law 10888
subst 10887 9951 9261 9996 10889
subst 10879 10880 10525 10885 10890
* 6220 128
+ 9954 9992
= 10892 10893
* 6222 8
* 6222 5
+ 10896 6286
= 10895 10897
all 10898
spec 74 64 2156
spec 10899 112 10900
spec 10894 127 10901
subst 10876 10877 10525 10891 10902
refl 10537
law 10904
subst 10875 10535 10525 10903 10905
subst 10541 10542 10526 10873 10906
* 10521 1
+ 9992 10858
= 10908 10909
spec 10008 10513 10009
spec 10910 10515 10911
subst 10524 10537 10526 10907 10912
subst 10524 10526 9288 10534 10913
* 10514 247
* 10521 1696
= 10916 10908
+ 1 248
= 2904 10918
spec 15 127 2156
spec 10919 112 10920
refl 10915
law 10922
subst 10917 247 10515 10921 10923
* 1 1696
= 8609 10925
= 8608 1
* 10015 10422
* 10017 10015
= 10929 1
+ 10364 10512
+ 10366 1
+ 7169 1
+ 6220 10933
= 10932 10934
+ 10004 1
+ 6222 8
= 10936 10937
all 10938
spec 23 64 2156
spec 10939 10363 10940
spec 10935 10512 10941
* 7193 10422
+ 10423 10943
* 7195 10015
+ 10424 10945
= 10946 1
+ 10364 10943
+ 10366 10945
= 10949 10932
= 10945 1
+ 9944 10511
+ 9947 1
+ 1 9947
= 10953 10954
spec 15 9944 2156
spec 10955 10511 10956
* 7193 9802
+ 9804 10958
* 7195 7193
+ 10021 10960
= 10961 1
+ 9944 10958
+ 9947 10960
= 10964 10953
= 10960 1
* 5 10218
* 5 9296
* 17 10968
= 10969 1
* 64 9265
spec 9994 9265 9995
* 59 9265
* 69 9296
* 1 9296
= 10974 10975
refl 10973
law 10977
subst 10976 59 64 10040 10978
= 1 10974
spec 84 9265 10045
subst 10980 10973 10967 10981 10978
subst 10970 10973 10971 10979 10982
subst 10970 10971 10511 10972 10983
* 389 9802
* 5 10985
* 351 7193
* 17 10987
= 10988 70
= 10987 1
* 1 10176
* 5 10178
= 10992 59
refl 10991
law 10994
subst 10993 10176 9265 10181 10995
* 6230 248
spec 10235 248 10236
* 6203 248
* 6264 389
= 11000 6230
refl 10999
law 11002
subst 11001 6203 6230 10052 11003
= 1 11000
spec 6267 248 10246
subst 11005 10999 10985 11006 11003
subst 10990 10999 10997 11004 11007
subst 10990 10997 10991 10998 11008
subst 10990 10991 10218 10996 11009
refl 10986
law 11011
subst 10989 10985 10218 11010 11012
spec 7198 9802 7199
subst 10966 10986 10967 11013 11014
subst 10966 10967 10511 10984 11015
refl 10963
law 11017
subst 10965 10958 10511 11016 11018
+ 1 10960
= 10961 11020
refl 10959
law 11022
subst 11021 9804 9944 10058 11023
subst 10962 10963 10952 11019 11024
* 7195 8
+ 10021 7196
= 11026 11027
* 10637 8
* 10637 5
* 10637 1
+ 11030 11031
= 11029 11032
all 11033
spec 74 7193 2156
spec 11034 1 11035
spec 11028 9802 11036
subst 10951 10959 10952 11025 11037
subst 10951 10952 10512 10957 11038
refl 10948
law 11040
subst 10950 10943 10512 11039 11041
+ 1 10945
= 10946 11043
refl 10944
law 11045
subst 11044 10423 10364 10462 11046
subst 10947 10948 10931 11042 11047
spec 10070 10422 10076
subst 10930 10944 10931 11048 11049
subst 10930 10931 10514 10942 11050
* 10015 3398
* 10017 391
= 11053 10068
refl 11052
law 11055
subst 11054 3398 10422 10487 11056
* 1 391
= 8608 11058
refl 7504
law 11060
subst 11059 391 10015 10106 11061
subst 10927 11052 10928 11057 11062
subst 10927 10928 10514 11051 11063
refl 7505
law 11065
subst 10926 7504 10514 11064 11066
subst 8610 10915 10516 10924 11067
subst 8610 10516 9288 10914 11068
subst 8610 9288 8617 10509 11069
subst 8610 8617 7506 9259 11070
mp 7507 8607 11071
mp 7503 2156 11072
intro 11073
gen 11074
mp 6095 6096 11075
intro 11076
dne 11077
mp 7471 2156 11078
intro 11079
gen 11080
mp 6095 6096 11081
intro 11082
dne 11083
mp 7439 2156 11084
intro 11085
gen 11086
mp 6095 6096 11087
intro 11088
dne 11089
intro 11090
intro 11091
intro 11092
gen 11093
gen 11094
gen 11095
gen 11096
gen 11097
mp 1734 7414 11098
intro 11099
mp 1221 2156 2156
intro 11101
intro 11102
mp 1223 2156 11103
intro 11104
dne 11105
spec 1116 112 2156
mp 1044 11107 2156
intro 11108
mp 1118 11106 11109
= 6212 112
= 6213 127
* 127 112
* 11113 351
= 11114 248
* 10385 312
= 11116 389
* 10176 341
= 11118 1
= 1 351
= 2679 1132
imp 11121 89
all 11122
imp 11123 89
+ 1137 341
= 17 11125
imp 11126 89
all 11127
imp 11128 89
imp 11129 89
imp 11124 11130
imp 11131 89
imp 11132 89
imp 1128 11133
imp 11134 89
imp 11135 89
imp 266 11136
imp 11137 89
imp 11138 89
all 11139
imp 11140 89
imp 11141 89
all 11142
imp 11143 89
= 3047 2400
imp 11145 89
all 11146
imp 11147 89
+ 2405 267
= 17 11149
imp 11150 89
all 11151
imp 11152 89
imp 11153 89
imp 11148 11154
imp 11155 89
imp 11156 89
imp 2397 11157
imp 11158 89
imp 11159 89
imp 266 11160
imp 11161 89
imp 11162 89
all 11163
imp 11164 89
imp 11165 89
all 11166
imp 11167 89
= 388 2400
imp 11169 89
all 11170
imp 11171 89
+ 2405 112
= 17 11173
imp 11174 89
all 11175
imp 11176 89
imp 11177 89
imp 11172 11178
imp 11179 89
imp 11180 89
imp 2397 11181
imp 11182 89
imp 11183 89
imp 266 11184
imp 11185 89
imp 11186 89
all 11187
imp 11188 89
imp 11189 89
all 11190
imp 11191 89
= 351 1
imp 11192 11193
imp 11168 11194
= 388 2696
imp 11196 89
all 11197
imp 11198 89
+ 2701 112
= 17 11200
imp 11201 89
all 11202
imp 11203 89
imp 11204 89
imp 11199 11205
imp 11206 89
imp 11207 89
imp 2694 11208
imp 11209 89
imp 11210 89
imp 266 11211
imp 11212 89
imp 11213 89
all 11214
imp 11215 89
imp 11216 89
all 11217
imp 11218 89
imp 11219 104
imp 3113 11220
all 11221
spec 1451 267 2156
spec 11222 389 11223
spec 11195 17 11224
mp 11144 11225 2156
mp 1157 11226 2156
refl 389
law 11228
subst 11120 389 17 11227 11229
* 9802 341
= 11231 112
= 1 389
= 2382 1169
imp 11234 89
all 11235
imp 11236 89
+ 1174 312
= 17 11238
imp 11239 89
all 11240
imp 11241 89
imp 11242 89
imp 11237 11243
imp 11244 89
imp 11245 89
imp 1165 11246
imp 11247 89
imp 11248 89
imp 266 11249
imp 11250 89
imp 11251 89
all 11252
imp 11253 89
imp 11254 89
all 11255
imp 11256 89
= 388 1132
imp 11258 89
all 11259
imp 11260 89
+ 1137 112
= 17 11262
imp 11263 89
all 11264
imp 11265 89
imp 11266 89
imp 11261 11267
imp 11268 89
imp 11269 89
imp 1128 11270
imp 11271 89
imp 11272 89
imp 266 11273
imp 11274 89
imp 11275 89
all 11276
imp 11277 89
imp 11278 89
all 11279
imp 11280 89
= 389 1
imp 11281 11282
imp 11144 11283
imp 11192 104
imp 2745 11285
all 11286
spec 1451 341 2156
spec 11287 248 11288
spec 11284 5 11289
mp 11257 11290 2156
mp 1194 11291 2156
refl 248
law 11293
subst 11233 248 5 11292 11294
* 70 341
= 11296 112
= 1 248
= 1107 1523
imp 11299 89
all 11300
imp 11301 89
+ 1528 351
= 17 11303
imp 11304 89
all 11305
imp 11306 89
imp 11307 89
imp 11302 11308
imp 11309 89
imp 11310 89
imp 1520 11311
imp 11312 89
imp 11313 89
imp 266 11314
imp 11315 89
imp 11316 89
all 11317
imp 11318 89
imp 11319 89
all 11320
imp 11321 89
= 2382 1488
imp 11323 89
all 11324
imp 11325 89
+ 1493 312
= 17 11327
imp 11328 89
all 11329
imp 11330 89
imp 11331 89
imp 11326 11332
imp 11333 89
imp 11334 89
imp 1485 11335
imp 11336 89
imp 11337 89
imp 266 11338
imp 11339 89
imp 11340 89
all 11341
imp 11342 89
imp 11343 89
all 11344
imp 11345 89
= 248 1
imp 8511 11347
imp 11346 11348
= 388 1169
imp 11350 89
all 11351
imp 11352 89
+ 1174 112
= 17 11354
imp 11355 89
all 11356
imp 11357 89
imp 11358 89
imp 11353 11359
imp 11360 89
imp 11361 89
imp 1165 11362
imp 11363 89
imp 11364 89
imp 266 11365
imp 11366 89
imp 11367 89
all 11368
imp 11369 89
imp 11370 89
all 11371
imp 11372 89
imp 11373 104
imp 1194 11374
all 11375
spec 1451 351 2156
spec 11376 127 11377
spec 11349 1 11378
mp 11322 11379 2156
imp 744 306
all 11381
all 11382
* 387 5
s 11384
= 350 11385
imp 11386 89
all 11387
imp 11388 89
* 1 11385
+ 11390 127
= 17 11391
imp 11392 89
all 11393
imp 11394 89
imp 11395 89
imp 11389 11396
imp 11397 89
imp 11398 89
imp 11383 11399
imp 11400 89
imp 11401 89
imp 266 11402
imp 11403 89
imp 11404 89
all 11405
imp 11406 89
imp 11407 89
all 11408
imp 11409 89
+ 341 351
= 1119 11411
+ 1 127
+ 1 312
= 11413 11414
= 127 312
imp 11415 11416
= 10918 13
= 248 5
imp 11418 11419
all 11420
spec 46 112 2156
spec 11421 351 11422
spec 11417 341 11423
+ 267 127
= 11425 1
+ 267 312
= 1 11427
refl 11411
law 11429
subst 11428 11411 267 2156 11430
subst 11426 267 11411 11431 2156
mp 11412 11424 11432
subst 11410 112 351 11433 2156
mp 6143 11380 11434
refl 127
law 11436
subst 11298 127 1 11435 11437
subst 11297 1 127 11438 2156
subst 11232 5 248 11295 11439
subst 11119 17 389 11230 11440
intro 11441
mp 1196 2156 2156
intro 11443
intro 11444
mp 1198 2156 11445
intro 11446
dne 11447
mp 1196 11442 11448
intro 11449
mp 417 2156 2156
intro 11451
intro 11452
mp 1198 2156 11453
intro 11454
dne 11455
mp 417 11450 11456
intro 11457
mp 1199 2156 2156
intro 11459
intro 11460
mp 1201 2156 11461
intro 11462
dne 11463
mp 1199 11458 11464
intro 11465
mp 1194 2156 2156
intro 11467
intro 11468
mp 1201 2156 11469
intro 11470
dne 11471
mp 1194 11466 11472
intro 11473
mp 1202 2156 2156
intro 11475
intro 11476
mp 1204 2156 11477
intro 11478
dne 11479
mp 1202 11474 11480
intro 11481
mp 1157 2156 2156
intro 11483
intro 11484
mp 1204 2156 11485
intro 11486
dne 11487
mp 1157 11482 11488
intro 11489
mp 1205 2156 2156
intro 11491
intro 11492
mp 1207 2156 11493
intro 11494
dne 11495
mp 1205 11490 11496
intro 11497
mp 1120 2156 2156
intro 11499
intro 11500
mp 1207 2156 11501
intro 11502
dne 11503
mp 1120 11498 11504
intro 11505
mp 1208 11506 2156
mp 11117 2156 11507
intro 11508
gen 11509
mp 1210 2156 11510
intro 11511
dne 11512
mp 11115 2156 11513
intro 11514
gen 11515
mp 1213 2156 11516
intro 11517
dne 11518
mp 11112 2156 11519
intro 11520
gen 11521
mp 1216 2156 11522
intro 11523
dne 11524
mp 11111 2156 11525
intro 11526
gen 11527
mp 1219 11110 11528
intro 11529
dne 11530
intro 11531
intro 11532
intro 11533
intro 11534
intro 11535
gen 11536
gen 11537
gen 11538
gen 11539
gen 11540
gen 11541
gen 11542
mp 1464 11100 11543
intro 11544
= 350 7323
imp 11546 89
all 11547
imp 11548 89
+ 7328 127
= 17 11550
imp 11551 89
all 11552
imp 11553 89
imp 11554 89
imp 11549 11555
imp 11556 89
imp 11557 89
imp 7321 11558
imp 11559 89
imp 11560 89
imp 266 11561
imp 11562 89
imp 11563 89
all 11564
imp 11565 89
imp 11566 89
all 11567
imp 11568 89
imp 7348 104
imp 11569 11570
all 11571
all 11572
imp 1451 11573
all 11574
imp 1351 104
imp 1292 11576
all 11577
all 11578
ind 1451
spec 1353 5 2156
mp 1292 11581 2156
subst 5427 51 1 7309 11582
intro 11583
intro 11584
gen 11585
gen 11586
mp 11579 11580 11587
= 17 541
imp 11589 89
imp 417 11590
imp 11591 89
imp 11592 89
all 11593
= 169 313
imp 11595 89
all 11596
imp 11597 89
imp 11598 306
all 11599
all 11600
* 2897 5
s 11602
= 388 11603
imp 11604 89
all 11605
imp 11606 89
* 1 11603
+ 11608 112
= 17 11609
imp 11610 89
all 11611
imp 11612 89
imp 11613 89
imp 11607 11614
imp 11615 89
imp 11616 89
imp 11601 11617
imp 11618 89
imp 11619 89
imp 266 11620
imp 11621 89
imp 11622 89
all 11623
imp 11624 89
imp 11625 89
all 11626
imp 11627 89
= 5 799
imp 11629 89
imp 6172 11630
imp 11631 89
imp 11632 89
all 11633
imp 11634 89
imp 11628 11635
spec 1422 17 2156
spec 11636 5 11637
mp 11569 11638 2156
= 17 799
imp 11640 89
imp 6172 11641
imp 11642 89
imp 11643 89
all 11644
= 350 11603
imp 11646 89
all 11647
imp 11648 89
+ 11608 127
= 17 11650
imp 11651 89
all 11652
imp 11653 89
imp 11654 89
imp 11649 11655
imp 11656 89
imp 11657 89
imp 11601 11658
imp 11659 89
imp 11660 89
imp 266 11661
imp 11662 89
imp 11663 89
all 11664
imp 11665 89
imp 11666 89
all 11667
imp 11668 89
= 169 1053
imp 11670 89
all 11671
imp 11672 89
imp 11673 306
all 11674
all 11675
* 2233 5
s 11677
= 388 11678
imp 11679 89
all 11680
imp 11681 89
* 1 11678
+ 11683 112
= 17 11684
imp 11685 89
all 11686
imp 11687 89
imp 11688 89
imp 11682 11689
imp 11690 89
imp 11691 89
imp 11676 11692
imp 11693 89
imp 11694 89
imp 266 11695
imp 11696 89
imp 11697 89
all 11698
imp 11699 89
imp 11700 89
all 11701
imp 11702 89
= 5 3398
imp 11704 89
imp 6093 11705
imp 11706 89
imp 11707 89
all 11708
imp 11709 89
imp 11703 11710
spec 1422 112 2156
spec 11711 5 11712
mp 11669 11713 2156
= 3597 1
mp 11640 2156 2156
intro 11716
intro 11717
mp 11642 2156 11718
intro 11719
dne 11720
subst 3599 17 799 11721 3787
= 3597 3398
imp 6093 5427
imp 340 11724
imp 6569 104
imp 1830 11726
all 11727
spec 11728 5 2156
spec 11725 1 11729
= 112 796
imp 11731 89
imp 379 11732
mp 379 2156 2156
intro 11734
intro 11735
mp 11733 2156 11736
intro 11737
dne 11738
mp 379 11730 11739
mp 6172 2156 2156
intro 11741
intro 11742
mp 11642 2156 11743
intro 11744
dne 11745
mp 6172 11740 11746
refl 796
law 11748
subst 11723 5 1 11747 11749
subst 11715 799 17 11722 11750
mp 11731 2156 2156
intro 11752
intro 11753
mp 11733 2156 11754
intro 11755
dne 11756
subst 6211 796 17 11751 11757
mp 4781 2156 11758
intro 11759
gen 11760
mp 11645 11714 11761
intro 11762
dne 11763
mp 37 2156 11764
intro 11765
gen 11766
mp 11594 11639 11767
intro 11768
dne 11769
intro 11770
intro 11771
gen 11772
gen 11773
intro 11774
gen 11775
mp 11575 11588 11776
mp 1452 11545 11777
intro 11778
imp 11594 89
= 112 799
imp 11781 89
imp 6172 11782
imp 11783 89
imp 11784 89
all 11785
imp 11786 89
s 3597
= 7 11788
imp 11789 89
all 11790
imp 11791 89
* 1 11788
+ 11793 5
= 112 11794
imp 11795 89
all 11796
imp 11797 89
imp 11798 89
imp 11792 11799
imp 11800 89
imp 11801 89
all 11802
= 248 279
imp 11804 89
all 11805
imp 11806 89
imp 11807 89
imp 277 11808
imp 11809 89
imp 11810 89
all 11811
imp 11812 89
all 11813
spec 573 5 2156
spec 11814 1 11815
spec 571 112 11816
= 127 3398
imp 11818 89
imp 6093 11819
imp 11820 89
imp 11821 89
all 11822
imp 11823 89
spec 11822 1 2156
= 127 259
imp 11826 89
all 11827
imp 11828 89
imp 11829 89
imp 257 11830
imp 11831 89
= 389 279
imp 11833 89
all 11834
imp 11835 89
imp 11836 89
imp 277 11837
imp 11838 89
= 389 298
imp 11840 89
all 11841
imp 11842 89
imp 11843 89
imp 296 11844
imp 11845 89
imp 11839 11846
imp 383 11847
all 11848
all 11849
= 169 392
imp 11851 89
all 11852
imp 11853 89
+ 397 17
= 127 11855
imp 11856 89
all 11857
imp 11858 89
imp 11859 89
imp 11854 11860
imp 11861 89
imp 11862 89
imp 11850 11863
imp 11864 89
imp 11865 89
imp 11832 11866
imp 11867 89
imp 11868 89
all 11869
imp 11870 89
spec 6170 17 2156
s 8649
= 251 11873
imp 11874 89
all 11875
imp 11876 89
* 1 11873
+ 11878 51
= 112 11879
imp 11880 89
all 11881
imp 11882 89
imp 11883 89
imp 11877 11884
imp 11885 89
* 290 127
s 11887
= 289 11888
imp 11889 89
all 11890
imp 11891 89
* 1 11888
+ 11893 287
= 248 11894
imp 11895 89
all 11896
imp 11897 89
imp 11898 89
imp 11892 11899
imp 11900 89
imp 972 11901
imp 1382 11902
all 11903
all 11904
imp 11905 11802
imp 11906 89
imp 11907 89
imp 11886 11908
imp 11909 89
spec 11869 5 2156
mp 11886 2156 2156
= 7 617
imp 11913 89
all 11914
imp 11915 89
* 1 617
+ 11917 5
= 389 11918
imp 11919 89
all 11920
imp 11921 89
imp 11922 89
imp 11916 11923
imp 11924 89
+ 11385 1
* 3918 248
s 11927
= 11926 11928
imp 11929 89
all 11930
imp 11931 89
* 1 11928
+ 11933 11384
= 389 11934
imp 11935 89
all 11936
imp 11937 89
imp 11938 89
imp 11932 11939
imp 11940 89
imp 11925 11941
imp 4611 11942
* 290 389
s 11944
= 289 11945
imp 11946 89
all 11947
imp 11948 89
* 1 11945
+ 11950 287
= 351 11951
imp 11952 89
all 11953
imp 11954 89
imp 11955 89
imp 11949 11956
imp 11957 89
imp 759 11958
imp 11673 11959
all 11960
spec 11961 5 2156
spec 11943 1 11962
= 2160 352
imp 11964 89
all 11965
imp 11966 89
= 2373 5
imp 11968 89
all 11969
imp 11970 89
= 388 5
imp 11972 89
all 11973
imp 11974 89
imp 11971 11975
imp 4580 11976
imp 108 4789
imp 4163 11978
all 11979
spec 125 6 2156
spec 11980 389 11981
spec 11977 390 11982
mp 1382 11983 2156
spec 102 389 2156
mp 11967 11984 11985
mp 7318 11963 11986
mp 972 11987 2156
intro 11988
intro 11989
gen 11990
gen 11991
mp 11905 2156 11992
mp 11801 11993 2156
intro 11994
mp 11907 11912 11995
intro 11996
mp 11910 11911 11997
intro 11998
mp 11871 11872 11999
intro 12000
mp 6172 2156 12001
+ 1387 1
* 1653 17
s 12004
= 12003 12005
imp 12006 89
all 12007
imp 12008 89
* 1 12005
+ 12010 1386
= 112 12011
imp 12012 89
all 12013
imp 12014 89
imp 12015 89
imp 12009 12016
imp 12017 89
= 350 12005
imp 12019 89
all 12020
imp 12021 89
+ 12010 127
= 112 12023
imp 12024 89
all 12025
imp 12026 89
imp 12027 89
imp 12022 12028
imp 12029 89
* 2897 112
s 12031
= 311 12032
imp 12033 89
all 12034
imp 12035 89
* 1 12032
+ 12037 248
= 127 12038
imp 12039 89
all 12040
imp 12041 89
imp 12042 89
imp 12036 12043
imp 12044 89
= 7 12032
imp 12046 89
all 12047
imp 12048 89
+ 12037 5
= 127 12050
imp 12051 89
all 12052
imp 12053 89
imp 12054 89
imp 12049 12055
imp 12056 89
imp 12057 6211
imp 12045 12058
* 2233 127
s 12060
= 169 12061
imp 12062 89
all 12063
imp 12064 89
* 1 12061
+ 12066 17
= 248 12067
imp 12068 89
all 12069
imp 12070 89
imp 12071 89
imp 12065 12072
imp 12073 89
= 7 12061
imp 12075 89
all 12076
imp 12077 89
+ 12066 5
= 248 12079
imp 12080 89
all 12081
imp 12082 89
imp 12083 89
imp 12078 12084
imp 12085 89
imp 12086 104
imp 12074 12087
all 12088
= 169 617
imp 12090 89
all 12091
imp 12092 89
+ 11917 17
= 389 12094
imp 12095 89
all 12096
imp 12097 89
imp 12098 89
imp 12093 12099
imp 12100 89
imp 11925 104
imp 12101 12102
all 12103
all 12104
= 351 695
imp 12106 89
all 12107
imp 12108 89
imp 12109 89
imp 693 12110
imp 12111 89
= 351 845
imp 12113 89
all 12114
imp 12115 89
imp 12116 89
imp 844 12117
imp 12118 89
imp 12119 104
imp 12112 12120
all 12121
all 12122
all 12123
spec 858 17 2156
spec 12124 5 12125
spec 12105 349 12126
spec 12089 112 12127
spec 12059 799 12128
mp 12030 12129 2156
= 311 310
imp 12131 89
all 12132
imp 12133 89
= 2604 390
imp 12135 89
all 12136
imp 12137 89
s 3792
= 7 12139
imp 12140 89
all 12141
imp 12142 89
* 1 12139
+ 12144 5
= 127 12145
imp 12146 89
all 12147
imp 12148 89
imp 12149 89
imp 12143 12150
imp 12151 89
+ 392 1
= 12153 12032
imp 12154 89
all 12155
imp 12156 89
+ 12037 391
= 127 12158
imp 12159 89
all 12160
imp 12161 89
imp 12162 89
imp 12157 12163
imp 12164 89
imp 12152 12165
imp 12138 12166
imp 7318 11902
all 12168
spec 12169 127 2156
spec 12167 1 12170
spec 92 349 2156
mp 12134 12171 12172
mp 11801 12173 2156
mp 12018 12130 12174
mp 11781 12002 12175
intro 12176
mp 11784 11825 12177
intro 12178
mp 11824 2156 12179
intro 12180
gen 12181
mp 11803 11817 12182
intro 12183
dne 12184
intro 12185
mp 1366 2156 2156
intro 12187
intro 12188
mp 1368 2156 12189
intro 12190
dne 12191
mp 1366 12186 12192
intro 12193
mp 1004 2156 2156
intro 12195
intro 12196
mp 1368 2156 12197
intro 12198
dne 12199
mp 1004 12194 12200
intro 12201
mp 1369 2156 2156
intro 12203
intro 12204
mp 1371 2156 12205
intro 12206
dne 12207
mp 1369 12202 12208
intro 12209
mp 266 2156 2156
intro 12211
intro 12212
mp 1371 2156 12213
intro 12214
dne 12215
mp 266 12210 12216
intro 12217
mp 1372 12218 2156
mp 11787 2156 12219
intro 12220
gen 12221
mp 1374 2156 12222
intro 12223
dne 12224
mp 11780 2156 12225
intro 12226
gen 12227
mp 1377 2156 12228
intro 12229
dne 12230
intro 12231
gen 12232
gen 12233
mp 1423 11779 12234
intro 12235
= 5 51
= 17 51
= 350 11873
imp 12239 89
all 12240
imp 12241 89
+ 11878 127
= 112 12243
imp 12244 89
all 12245
imp 12246 89
imp 12247 89
imp 12242 12248
imp 12249 89
= 7 11873
imp 12251 89
all 12252
imp 12253 89
+ 11878 5
= 112 12255
imp 12256 89
all 12257
imp 12258 89
imp 12259 89
imp 12254 12260
imp 12261 89
imp 12262 3622
imp 12250 12263
s 8652
= 169 12265
imp 12266 89
all 12267
imp 12268 89
* 1 12265
+ 12270 17
= 127 12271
imp 12272 89
all 12273
imp 12274 89
imp 12275 89
imp 12269 12276
imp 12277 89
= 7 12265
imp 12279 89
all 12280
imp 12281 89
+ 12270 5
= 127 12283
imp 12284 89
all 12285
imp 12286 89
imp 12287 89
imp 12282 12288
imp 12289 89
imp 12290 104
imp 12278 12291
all 12292
= 389 695
imp 12294 89
all 12295
imp 12296 89
imp 12297 89
imp 693 12298
imp 12299 89
= 389 845
imp 12301 89
all 12302
imp 12303 89
imp 12304 89
imp 844 12305
imp 12306 89
imp 12307 104
imp 12300 12308
all 12309
all 12310
all 12311
spec 858 5 2156
spec 12312 1 12313
spec 856 0 12314
spec 12293 17 12315
spec 12264 51 12316
mp 1339 12317 2156
mp 266 12318 2156
intro 12319
mp 1339 2156 2156
intro 12321
intro 12322
mp 1341 2156 12323
intro 12324
dne 12325
mp 1339 12320 12326
intro 12327
mp 457 2156 2156
intro 12329
intro 12330
mp 1341 2156 12331
intro 12332
dne 12333
mp 457 12328 12334
intro 12335
mp 1342 2156 2156
intro 12337
intro 12338
mp 1344 2156 12339
intro 12340
dne 12341
mp 1342 12336 12342
intro 12343
mp 1344 2156 12213
intro 12345
dne 12346
mp 266 12344 12347
intro 12348
mp 1345 12349 2156
mp 12238 2156 12350
intro 12351
gen 12352
mp 1347 2156 12353
intro 12354
dne 12355
mp 12237 2156 12356
intro 12357
gen 12358
mp 1350 2156 12359
intro 12360
dne 12361
intro 12362
gen 12363
mp 1354 12236 12364
intro 12365
imp 204 89
spec 790 1 2156
spec 789 5 12368
mp 12367 12369 2156
mp 186 2156 12370
intro 12371
dne 12372
intro 12373
gen 12374
gen 12375
mp 1327 12366 12376
intro 12377
imp 454 1241
= 2 17
imp 12380 89
all 12381
imp 12382 89
= 1243 248
imp 340 1301
imp 12385 89
imp 12386 89
imp 12384 12387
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
imp 12383 12401
imp 12402 89
imp 12379 12403
imp 12404 89
* 55 51
= 12406 1
+ 0 5
= 12408 5
+ 0 17
= 12410 17
= 12406 5
= 388 0
imp 12413 89
all 12414
imp 12415 89
imp 12416 1241
= 2 112
imp 12418 89
all 12419
imp 12420 89
= 1243 389
imp 1080 1301
imp 12423 89
imp 12424 89
imp 12422 12425
imp 12426 89
imp 12427 89
all 12428
imp 12429 89
imp 12430 89
all 12431
imp 12432 89
imp 12433 89
all 12434
imp 12435 89
imp 12436 89
all 12437
imp 12438 89
imp 12421 12439
imp 12440 89
imp 12417 12441
imp 12442 89
imp 12412 12443
imp 1412 12444
imp 469 12445
imp 1447 12446
imp 12411 12447
= 1243 112
= 350 0
imp 12450 89
all 12451
imp 12452 89
imp 12453 1241
= 2 127
imp 12455 89
all 12456
imp 12457 89
= 1243 351
imp 1806 1301
imp 12460 89
imp 12461 89
imp 12459 12462
imp 12463 89
imp 12464 89
all 12465
imp 12466 89
imp 12467 89
all 12468
imp 12469 89
imp 12470 89
all 12471
imp 12472 89
imp 12473 89
all 12474
imp 12475 89
imp 12458 12476
imp 12477 89
imp 12454 12478
imp 12479 89
imp 1294 12480
imp 417 12481
imp 1292 12482
imp 5834 12483
imp 12449 12484
all 12485
+ 0 127
= 12487 127
= 311 0
imp 12489 89
all 12490
imp 12491 89
imp 12492 1241
= 2 248
imp 12494 89
all 12495
imp 12496 89
= 1243 312
imp 1513 1301
imp 12499 89
imp 12500 89
imp 12498 12501
imp 12502 89
imp 12503 89
all 12504
imp 12505 89
imp 12506 89
all 12507
imp 12508 89
imp 12509 89
all 12510
imp 12511 89
imp 12512 89
all 12513
imp 12514 89
imp 12497 12515
imp 12516 89
imp 12493 12517
imp 12518 89
imp 1294 12519
imp 6172 12520
imp 1292 12521
imp 1268 12522
imp 12488 12523
all 12524
all 12525
= 2604 0
imp 12527 89
all 12528
imp 12529 89
imp 12530 1241
= 2 389
imp 12532 89
all 12533
imp 12534 89
= 1243 341
imp 2638 1301
imp 12537 89
imp 12538 89
imp 12536 12539
imp 12540 89
imp 12541 89
all 12542
imp 12543 89
imp 12544 89
all 12545
imp 12546 89
imp 12547 89
all 12548
imp 12549 89
imp 12550 89
all 12551
imp 12552 89
imp 12535 12553
imp 12554 89
imp 12531 12555
imp 12556 89
imp 1294 12557
imp 417 12558
imp 1292 12559
imp 340 12560
imp 12384 12561
all 12562
all 12563
all 12564
= 1107 0
imp 12566 89
all 12567
imp 12568 89
imp 12569 1112
= 2 351
imp 12571 89
all 12572
imp 12573 89
= 1243 267
imp 1292 1200
imp 12576 89
imp 12577 89
imp 1157 12578
imp 12579 89
imp 12580 89
imp 12575 12581
imp 12582 89
imp 12583 89
all 12584
imp 12585 89
imp 12586 89
all 12587
imp 12588 89
imp 12589 89
all 12590
imp 12591 89
imp 12592 89
all 12593
imp 12594 89
imp 12574 12595
imp 12596 89
imp 12570 12597
imp 12598 89
imp 1106 12599
imp 417 12600
imp 1292 12601
imp 1080 12602
imp 12422 12603
all 12604
all 12605
all 12606
all 12607
spec 6037 0 6038
spec 12608 51 12609
spec 12565 5 12610
spec 12526 1 12611
spec 12486 51 12612
spec 12448 1 12613
spec 3 5 2156
mp 12409 12614 12615
mp 997 12616 2156
mp 469 12617 2156
mp 997 12618 2156
* 252 51
= 12620 1
= 12620 52
refl 12406
law 12623
subst 12622 55 1 10476 12624
subst 12621 52 1 6054 12625
mp 12407 12619 12626
mp 12405 2156 12627
intro 12628
gen 12629
mp 1040 5762 12630
intro 12631
dne 12632
gen 12633
mp 1323 12378 12634
intro 12635
spec 181 389 2156
= 2160 5
imp 12638 89
all 12639
imp 12640 89
= 2382 5
imp 12642 89
all 12643
imp 12644 89
imp 12641 12645
imp 2386 12646
= 2679 17
imp 12648 89
all 12649
imp 12650 89
= 2679 5
imp 12652 89
all 12653
imp 12654 89
imp 108 12655
imp 12651 12656
all 12657
spec 125 390 2156
spec 12658 248 12659
spec 12647 389 12660
mp 1111 12661 2156
mp 1118 12662 11109
mp 5969 12637 12663
intro 12664
dne 12665
intro 12666
mp 1113 2156 12667
+ 312 389
= 12669 341
imp 6569 3428
imp 12671 89
imp 12672 89
imp 2969 12673
imp 12674 89
imp 12675 89
imp 2638 12676
imp 12677 89
imp 12678 89
imp 12670 12679
imp 12680 89
imp 12681 89
all 12682
imp 12683 89
imp 12684 89
all 12685
imp 12686 89
imp 12687 89
all 12688
imp 12689 89
spec 1218 112 2156
+ 351 248
= 12692 312
= 1107 1488
imp 12694 89
all 12695
imp 12696 89
+ 1493 351
= 17 12698
imp 12699 89
all 12700
imp 12701 89
imp 12702 89
imp 12697 12703
imp 12704 89
imp 12705 89
imp 1485 12706
imp 12707 89
imp 12708 89
imp 266 12709
imp 12710 89
imp 12711 89
all 12712
imp 12713 89
imp 12714 89
all 12715
imp 12716 89
imp 8884 89
imp 6093 12718
imp 12719 89
imp 12720 89
imp 1548 12721
imp 12722 89
imp 12723 89
imp 12717 12724
imp 12725 89
imp 12726 89
imp 12693 12727
imp 12728 89
imp 12729 89
all 12730
imp 12731 89
imp 12732 89
all 12733
imp 12734 89
spec 12688 17 2156
= 4387 351
= 2604 1523
imp 12738 89
all 12739
imp 12740 89
+ 1528 389
= 17 12742
imp 12743 89
all 12744
imp 12745 89
imp 12746 89
imp 12741 12747
imp 12748 89
imp 12749 89
imp 1520 12750
imp 12751 89
imp 12752 89
imp 266 12753
imp 12754 89
imp 12755 89
all 12756
imp 12757 89
imp 12758 89
all 12759
imp 12760 89
imp 8876 89
imp 6172 12762
imp 12763 89
imp 12764 89
imp 1080 12765
imp 12766 89
imp 12767 89
imp 12761 12768
imp 12769 89
imp 12770 89
imp 12737 12771
imp 12772 89
imp 12773 89
all 12774
imp 12775 89
spec 12733 5 2156
spec 12774 1 2156
mp 1044 2156 2156
mp 1080 2156 2156
mp 1104 2156 2156
mp 1106 11451 2156
intro 12782
mp 1627 12781 12783
intro 12784
mp 1744 12780 12785
intro 12786
mp 1747 12779 12787
intro 12788
mp 1750 12778 12789
intro 12790
mp 12776 12777 12791
intro 12792
mp 12735 12736 12793
intro 12794
mp 12690 12691 12795
intro 12796
intro 12797
mp 1221 12668 12798
intro 12799
intro 12800
intro 12801
intro 12802
intro 12803
intro 12804
gen 12805
gen 12806
gen 12807
gen 12808
gen 12809
gen 12810
gen 12811
mp 1236 12636 12812
intro 12813
imp 1378 89
all 12815
imp 12816 89
imp 1041 12817
all 12818
imp 1351 89
all 12820
imp 12821 89
ind 1041
spec 12820 51 2156
mp 469 12824 2156
intro 12825
mp 12822 12823 12826
imp 7348 89
all 12828
imp 12829 89
spec 12828 58 2156
* 310 112
s 12832
+ 12833 1
= 12834 7323
imp 12835 89
all 12836
imp 12837 89
+ 7328 12832
= 17 12839
imp 12840 89
all 12841
imp 12842 89
imp 12843 89
imp 12838 12844
imp 12845 89
imp 12846 89
imp 7321 12847
imp 12848 89
imp 12849 89
imp 266 12850
imp 12851 89
imp 12852 89
all 12853
imp 12854 89
imp 12855 89
all 12856
imp 12857 89
imp 1412 12858
spec 1037 5 2156
spec 12859 1 12860
mp 997 12861 2156
mp 1035 12831 12862
intro 12863
mp 12830 2156 12864
intro 12865
gen 12866
mp 1040 2156 12867
intro 12868
dne 12869
intro 12870
gen 12871
mp 12819 12827 12872
mp 1042 12814 12873
intro 12874
* 310 127
s 12876
+ 12877 1
= 12878 7323
imp 12879 89
all 12880
imp 12881 89
+ 7328 12876
= 17 12883
imp 12884 89
all 12885
imp 12886 89
imp 12887 89
imp 12882 12888
imp 12889 89
imp 12890 89
imp 7321 12891
imp 12892 89
imp 12893 89
imp 266 12894
imp 12895 89
imp 12896 89
all 12897
imp 12898 89
imp 12899 89
all 12900
imp 12901 89
* 390 248
s 12903
+ 12904 1
= 12905 11603
imp 12906 89
all 12907
imp 12908 89
+ 11608 12903
= 17 12910
imp 12911 89
all 12912
imp 12913 89
imp 12914 89
imp 12909 12915
imp 12916 89
imp 12917 89
imp 11601 12918
imp 12919 89
imp 12920 89
imp 266 12921
imp 12922 89
imp 12923 89
all 12924
imp 12925 89
imp 12926 89
all 12927
imp 12928 89
= 7 614
imp 12930 89
all 12931
imp 12932 89
* 1 614
+ 12934 5
= 389 12935
imp 12936 89
all 12937
imp 12938 89
imp 12939 89
imp 12933 12940
imp 12941 89
imp 12942 286
imp 11598 12943
all 12944
all 12945
imp 12946 89
imp 12917 12947
imp 12948 89
imp 12949 89
all 12950
imp 12951 89
imp 12952 89
all 12953
imp 759 286
imp 11673 12955
all 12956
all 12957
imp 12958 89
imp 11691 12959
imp 12960 89
imp 12961 89
all 12962
imp 12963 89
imp 12964 89
all 12965
imp 12966 89
* 387 17
= 341 918
imp 12969 89
all 12970
imp 12971 89
imp 12972 89
imp 916 12973
imp 12974 89
imp 12975 286
imp 910 12976
all 12977
all 12978
imp 12979 89
imp 906 12980
imp 12981 89
imp 12982 89
all 12983
imp 12984 89
imp 12985 89
all 12986
imp 12987 89
all 12988
all 12989
spec 941 5 2156
spec 12990 1 12991
spec 939 387 12992
spec 12967 12968 12993
* 352 389
s 12995
+ 12996 1
= 12997 11678
imp 12998 89
all 12999
imp 13000 89
+ 11683 12995
= 17 13002
imp 13003 89
all 13004
imp 13005 89
imp 13006 89
imp 13001 13007
imp 13008 89
imp 13009 89
imp 11676 13010
imp 13011 89
imp 13012 89
imp 266 13013
imp 13014 89
imp 13015 89
all 13016
imp 13017 89
imp 13018 89
all 13019
imp 13020 89
* 313 351
s 13022
+ 13023 1
= 13024 4686
imp 13025 89
all 13026
imp 13027 89
+ 4691 13022
= 17 13029
imp 13030 89
all 13031
imp 13032 89
imp 13033 89
imp 13028 13034
imp 13035 89
imp 13036 89
imp 4684 13037
imp 13038 89
imp 13039 89
imp 266 13040
imp 13041 89
imp 13042 89
all 13043
imp 13044 89
imp 13045 89
all 13046
imp 13047 89
= 112 259
imp 13049 89
all 13050
imp 13051 89
imp 13052 89
imp 257 13053
imp 13054 89
= 248 298
imp 13056 89
all 13057
imp 13058 89
imp 13059 89
imp 296 13060
imp 13061 89
imp 11810 13062
imp 11673 13063
all 13064
all 13065
= 112 13002
imp 13067 89
all 13068
imp 13069 89
imp 13070 89
imp 13001 13071
imp 13072 89
imp 13073 89
imp 13066 13074
imp 13075 89
imp 13076 89
imp 13055 13077
imp 13078 89
imp 13079 89
all 13080
imp 13081 89
spec 13046 5 2156
spec 13080 1 2156
= 251 12265
imp 13085 89
all 13086
imp 13087 89
+ 12270 51
= 127 13089
imp 13090 89
all 13091
imp 13092 89
imp 13093 89
imp 13088 13094
imp 13095 89
= 470 390
imp 13097 89
all 13098
imp 13099 89
= 470 352
imp 13101 89
all 13102
imp 13103 89
* 51 127
s 13105
= 7 13106
imp 13107 89
all 13108
imp 13109 89
* 1 13106
+ 13111 5
= 248 13112
imp 13113 89
all 13114
imp 13115 89
imp 13116 89
imp 13110 13117
imp 13118 89
imp 13119 12262
imp 13104 13120
spec 12945 0 2156
spec 13121 51 13122
spec 474 248 2156
mp 13100 13123 13124
mp 13096 13125 2156
mp 266 2156 13126
= 5 351
imp 13128 89
* 290 248
s 13130
= 289 13131
imp 13132 89
all 13133
imp 13134 89
* 1 13131
+ 13136 287
= 389 13137
imp 13138 89
all 13139
imp 13140 89
imp 13141 89
imp 13135 13142
imp 13143 89
= 4667 313
imp 13145 89
all 13146
imp 13147 89
= 3919 1053
imp 13149 89
all 13150
imp 13151 89
* 3918 389
s 13153
= 7 13154
imp 13155 89
all 13156
imp 13157 89
* 1 13154
+ 13159 5
= 351 13160
imp 13161 89
all 13162
imp 13163 89
imp 13164 89
imp 13158 13165
imp 13166 89
* 3918 127
s 13168
= 7 13169
imp 13170 89
all 13171
imp 13172 89
* 1 13169
+ 13174 5
= 248 13175
imp 13176 89
all 13177
imp 13178 89
imp 13179 89
imp 13173 13180
imp 13181 89
imp 13167 13182
imp 13152 13183
imp 925 12942
imp 4681 13185
all 13186
spec 13187 6 2156
spec 13184 58 13188
= 3919 6
imp 13190 89
all 13191
imp 13192 89
imp 11975 13193
spec 175 6 2156
spec 13194 351 13195
mp 383 13196 2156
mp 13148 13189 13197
= 388 341
imp 13199 89
all 13200
imp 13201 89
* 387 389
s 13203
= 7 13204
imp 13205 89
all 13206
imp 13207 89
* 1 13204
+ 13209 5
= 351 13210
imp 13211 89
all 13212
imp 13213 89
imp 13214 89
imp 13208 13215
imp 13216 89
= 11926 13154
imp 13218 89
all 13219
imp 13220 89
+ 13159 11384
= 351 13222
imp 13223 89
all 13224
imp 13225 89
imp 13226 89
imp 13221 13227
imp 13228 89
imp 13217 13229
imp 13202 13230
* 290 351
s 13232
= 289 13233
imp 13234 89
all 13235
imp 13236 89
* 1 13233
+ 13238 287
= 312 13239
imp 13240 89
all 13241
imp 13242 89
imp 13243 89
imp 13237 13244
imp 13245 89
imp 925 13246
imp 271 13247
all 13248
spec 13249 5 2156
spec 13231 1 13250
mp 383 13251 2156
all 13187
imp 1927 958
all 13254
all 13255
= 388 1053
imp 13257 89
all 13258
imp 13259 89
imp 852 13217
imp 13260 13261
imp 13256 13262
* 168 341
s 13264
= 7 13265
imp 13266 89
all 13267
imp 13268 89
* 1 13265
+ 13270 5
= 267 13271
imp 13272 89
all 13273
imp 13274 89
imp 13275 89
imp 13269 13276
imp 13277 89
imp 13278 925
imp 1593 13279
all 13280
all 13281
imp 12942 925
imp 4681 13283
imp 13282 13284
all 13285
* 168 267
s 13287
= 7 13288
imp 13289 89
all 13290
imp 13291 89
* 1 13288
+ 13293 5
= 1045 13294
imp 13295 89
all 13296
imp 13297 89
imp 13298 89
imp 13292 13299
imp 13300 89
imp 13301 957
imp 744 13302
all 13303
all 13304
imp 759 957
imp 965 13306
imp 13305 13307
all 13308
all 13309
* 168 1045
s 13311
= 7 13312
imp 13313 89
all 13314
imp 13315 89
* 1 13312
+ 13317 5
= 1166 13318
imp 13319 89
all 13320
imp 13321 89
imp 13322 89
imp 13316 13323
imp 13324 89
= 267 752
imp 13326 89
all 13327
imp 13328 89
imp 13329 89
imp 750 13330
imp 13331 89
imp 13325 13332
imp 744 13333
all 13334
all 13335
= 312 871
imp 13337 89
all 13338
imp 13339 89
imp 13340 89
imp 869 13341
imp 13342 89
imp 13343 13278
imp 965 13344
imp 13336 13345
all 13346
all 13347
all 13348
* 168 1166
s 13350
= 7 13351
imp 13352 89
all 13353
imp 13354 89
* 1 13351
+ 13356 5
= 1129 13357
imp 13358 89
all 13359
imp 13360 89
imp 13361 89
imp 13355 13362
imp 13363 89
imp 13364 759
imp 744 13365
all 13366
all 13367
imp 972 13301
imp 965 13369
imp 13368 13370
all 13371
all 13372
all 13373
all 13374
= 1158 950
imp 13376 89
all 13377
imp 13378 89
imp 13379 89
imp 948 13380
imp 13381 89
imp 13382 759
imp 744 13383
all 13384
all 13385
= 1166 752
imp 13387 89
all 13388
imp 13389 89
imp 13390 89
imp 750 13391
imp 13392 89
imp 972 13393
imp 965 13394
imp 13386 13395
all 13396
all 13397
all 13398
all 13399
all 13400
spec 981 248 2156
spec 13401 127 13402
spec 13375 112 13403
spec 13349 17 13404
spec 13310 352 13405
spec 13286 5 13406
spec 13263 1 13407
mp 13253 13408 2156
mp 11598 13409 2156
mp 286 13410 2156
mp 12942 13252 13411
mp 13144 13198 13412
intro 13413
= 25 312
imp 13415 89
all 13416
imp 13417 89
imp 5427 89
imp 13419 11975
imp 121 13420
spec 210 5 2156
spec 13421 351 13422
= 388 6
imp 13424 89
all 13425
imp 13426 89
imp 13427 121
spec 506 5 2156
spec 13428 351 13429
mp 11598 13430 2156
mp 13418 13423 13431
mp 13129 13432 2156
mp 383 13414 13433
mp 305 2156 13434
intro 13435
* 6 17
s 13437
+ 13438 1
s 6
* 13440 127
s 13441
= 13439 13442
imp 13443 89
all 13444
imp 13445 89
* 1 13442
+ 13447 13437
= 248 13448
imp 13449 89
all 13450
imp 13451 89
imp 13452 89
imp 13446 13453
imp 13454 89
subst 5317 5 351 2156 5579
+ 1055 1
* 1931 127
s 13458
= 13457 13459
imp 13460 89
all 13461
imp 13462 89
* 1 13459
+ 13464 1054
= 248 13465
imp 13466 89
all 13467
imp 13468 89
imp 13469 89
imp 13463 13470
imp 13471 89
= 7 7509
imp 13473 89
all 13474
imp 13475 89
* 1 7509
+ 13477 5
= 127 13478
imp 13479 89
all 13480
imp 13481 89
imp 13482 89
imp 13476 13483
imp 13484 89
= 1107 7509
imp 13486 89
all 13487
imp 13488 89
+ 13477 351
= 127 13490
imp 13491 89
all 13492
imp 13493 89
imp 13494 89
imp 13489 13495
imp 13496 89
= 2382 7536
imp 13498 89
all 13499
imp 13500 89
* 1 7536
+ 13502 312
= 248 13503
imp 13504 89
all 13505
imp 13506 89
imp 13507 89
imp 13501 13508
imp 13509 89
= 7 7536
imp 13511 89
all 13512
imp 13513 89
+ 13502 5
= 248 13515
imp 13516 89
all 13517
imp 13518 89
imp 13519 89
imp 13514 13520
imp 13521 89
imp 13522 11193
imp 13510 13523
= 169 7563
imp 13525 89
all 13526
imp 13527 89
* 1 7563
+ 13529 17
= 389 13530
imp 13531 89
all 13532
imp 13533 89
imp 13534 89
imp 13528 13535
imp 13536 89
= 7 7563
imp 13538 89
all 13539
imp 13540 89
+ 13529 5
= 389 13542
imp 13543 89
all 13544
imp 13545 89
imp 13546 89
imp 13541 13547
imp 13548 89
imp 13549 104
imp 13537 13550
all 13551
= 169 13204
imp 13553 89
all 13554
imp 13555 89
+ 13209 17
= 351 13557
imp 13558 89
all 13559
imp 13560 89
imp 13561 89
imp 13556 13562
imp 13563 89
imp 13217 104
imp 13564 13565
all 13566
all 13567
= 312 695
imp 13569 89
all 13570
imp 13571 89
imp 13572 89
imp 693 13573
imp 13574 89
= 312 845
imp 13576 89
all 13577
imp 13578 89
imp 13579 89
imp 844 13580
imp 13581 89
imp 13582 104
imp 13575 13583
all 13584
all 13585
all 13586
spec 858 112 2156
spec 13587 17 13588
spec 13568 351 13589
spec 13552 389 13590
spec 13524 1 13591
* 313 248
s 13593
= 1107 13594
imp 13595 89
all 13596
imp 13597 89
* 1 13594
+ 13599 351
= 389 13600
imp 13601 89
all 13602
imp 13603 89
imp 13604 89
imp 13598 13605
imp 13606 89
= 2382 313
imp 13608 89
all 13609
imp 13610 89
= 2679 1053
imp 13612 89
all 13613
imp 13614 89
* 1053 389
s 13616
= 7 13617
imp 13618 89
all 13619
imp 13620 89
* 1 13617
+ 13622 5
= 351 13623
imp 13624 89
all 13625
imp 13626 89
imp 13627 89
imp 13621 13628
imp 13629 89
imp 13630 13522
imp 13615 13631
spec 13187 351 2156
spec 13632 389 13633
spec 92 352 2156
mp 13611 13634 13635
mp 13607 13636 2156
mp 13497 13592 13637
= 169 658
imp 13639 89
all 13640
imp 13641 89
* 1 658
+ 13643 17
= 248 13644
imp 13645 89
all 13646
imp 13647 89
imp 13648 89
imp 13642 13649
imp 13650 89
subst 13651 5 351 2156 2156
mp 13485 13638 13652
subst 13472 389 1 13653 2156
subst 13455 351 5 13456 13654
mp 305 2156 13655
intro 13656
mp 13129 13436 13657
intro 13658
dne 13659
intro 13660
intro 13661
gen 13662
gen 13663
mp 11601 2156 13664
mp 12917 13665 2156
intro 13666
mp 12920 13127 13667
intro 13668
mp 12923 13084 13669
intro 13670
mp 13082 13083 13671
intro 13672
intro 13673
mp 12946 2156 2156
intro 13675
intro 13676
mp 12948 2156 13677
intro 13678
dne 13679
mp 12946 13674 13680
intro 13681
mp 12917 2156 2156
intro 13683
intro 13684
mp 12948 2156 13685
intro 13686
dne 13687
mp 12917 13682 13688
intro 13689
mp 12949 13690 2156
mp 13048 2156 13691
intro 13692
gen 13693
mp 12951 2156 13694
intro 13695
dne 13696
mp 13021 2156 13697
intro 13698
gen 13699
mp 12954 12994 13700
intro 13701
dne 13702
intro 13703
mp 906 2156 2156
intro 13705
intro 13706
mp 987 2156 13707
intro 13708
dne 13709
mp 906 13704 13710
intro 13711
mp 985 2156 2156
intro 13713
intro 13714
mp 987 2156 13715
intro 13716
dne 13717
mp 985 13712 13718
intro 13719
mp 988 2156 2156
intro 13721
intro 13722
mp 990 2156 13723
intro 13724
dne 13725
mp 988 13720 13726
intro 13727
mp 990 2156 12213
intro 13729
dne 13730
mp 266 13728 13731
intro 13732
mp 991 13733 2156
mp 12929 2156 13734
intro 13735
gen 13736
mp 993 2156 13737
intro 13738
dne 13739
mp 12902 2156 13740
intro 13741
gen 13742
mp 996 2156 13743
intro 13744
dne 13745
intro 13746
gen 13747
gen 13748
mp 1038 12875 13749
intro 13750
* 387 351
s 13752
= 7 13753
imp 13754 89
all 13755
imp 13756 89
* 1 13753
+ 13758 5
= 312 13759
imp 13760 89
all 13761
imp 13762 89
imp 13763 89
imp 13757 13764
imp 13765 89
imp 13766 89
all 13767
imp 957 89
all 13769
imp 13770 89
= 267 279
imp 13772 89
all 13773
imp 13774 89
imp 13775 89
imp 277 13776
imp 13777 89
imp 13778 89
all 13779
imp 13780 89
all 13781
spec 573 389 2156
spec 13782 248 13783
spec 13771 5 13784
= 169 13753
imp 13786 89
all 13787
imp 13788 89
+ 13758 17
= 312 13790
imp 13791 89
all 13792
imp 13793 89
imp 13794 89
imp 13789 13795
imp 13796 89
* 349 312
s 13798
= 7 13799
imp 13800 89
all 13801
imp 13802 89
* 1 13799
+ 13804 5
= 341 13805
imp 13806 89
all 13807
imp 13808 89
imp 13809 89
imp 13803 13810
imp 13811 89
* 349 389
s 13813
= 169 13814
imp 13815 89
all 13816
imp 13817 89
* 1 13814
+ 13819 17
= 351 13820
imp 13821 89
all 13822
imp 13823 89
imp 13824 89
imp 13818 13825
imp 13826 89
= 7 13814
imp 13828 89
all 13829
imp 13830 89
+ 13819 5
= 351 13832
imp 13833 89
all 13834
imp 13835 89
imp 13836 89
imp 13831 13837
imp 13838 89
imp 13839 104
imp 13827 13840
* 310 351
s 13842
= 169 13843
imp 13844 89
all 13845
imp 13846 89
* 1 13843
+ 13848 17
= 312 13849
imp 13850 89
all 13851
imp 13852 89
imp 13853 89
imp 13847 13854
imp 13855 89
= 7 13843
imp 13857 89
all 13858
imp 13859 89
+ 13848 5
= 312 13861
imp 13862 89
all 13863
imp 13864 89
imp 13865 89
imp 13860 13866
imp 13867 89
imp 13868 104
imp 13856 13869
all 13870
* 387 312
s 13872
= 169 13873
imp 13874 89
all 13875
imp 13876 89
* 1 13873
+ 13878 17
= 341 13879
imp 13880 89
all 13881
imp 13882 89
imp 13883 89
imp 13877 13884
imp 13885 89
= 7 13873
imp 13887 89
all 13888
imp 13889 89
+ 13878 5
= 341 13891
imp 13892 89
all 13893
imp 13894 89
imp 13895 89
imp 13890 13896
imp 13897 89
imp 13898 104
imp 13886 13899
all 13900
all 13901
= 267 695
imp 13903 89
all 13904
imp 13905 89
imp 13906 89
imp 693 13907
imp 13908 89
= 267 845
imp 13910 89
all 13911
imp 13912 89
imp 13913 89
imp 844 13914
imp 13915 89
imp 13916 104
imp 13909 13917
all 13918
all 13919
all 13920
spec 858 248 2156
spec 13921 127 13922
spec 13902 17 13923
spec 13871 1 13924
spec 13841 5 13925
imp 13812 13839
imp 1587 13927
imp 910 13279
all 13929
spec 13930 17 2156
spec 13928 1 13931
mp 1921 13932 2156
mp 13766 13933 2156
mp 11925 13926 13934
mp 12101 13935 2156
subst 13812 1 5 13936 2156
mp 13797 2156 13937
intro 13938
gen 13939
mp 13768 13785 13940
intro 13941
dne 13942
intro 13943
intro 13944
intro 13945
gen 13946
gen 13947
gen 13948
gen 13949
gen 13950
gen 13951
gen 13952
mp 982 13751 13953
intro 13954
imp 601 522
imp 483 13956
all 13957
+ 248 17
+ 13959 1
= 13960 5
imp 13961 89
all 13962
imp 13963 89
imp 13964 89
imp 13958 13965
imp 13966 89
imp 13967 89
imp 483 13968
imp 13969 89
imp 13970 89
all 13971
+ 1781 1
= 13973 5
imp 13974 89
all 13975
imp 13976 89
imp 13977 89
imp 525 13978
imp 13979 89
imp 13980 89
imp 483 13981
imp 13982 89
imp 13983 89
all 13984
imp 13985 89
spec 535 113 2156
spec 13986 5 13987
imp 957 286
imp 1382 13989
all 13990
all 13991
imp 13992 89
imp 1435 13993
imp 13994 89
imp 13995 89
all 13996
imp 13997 89
imp 13998 89
all 13999
imp 14000 89
imp 925 878
imp 910 14002
all 14003
all 14004
imp 14005 89
all 14006
= 2904 5
imp 14008 89
all 14009
imp 14010 89
imp 4802 522
imp 483 14012
all 14013
= 1114 5
imp 14015 89
all 14016
imp 14017 89
imp 957 878
imp 1382 14019
all 14020
all 14021
imp 14022 89
all 14023
imp 14024 89
imp 14018 14025
imp 14014 14026
imp 483 14027
imp 13278 878
imp 744 14029
all 14030
all 14031
imp 14032 89
all 14033
imp 14034 89
imp 12641 14035
imp 525 14036
imp 483 14037
all 14038
= 1045 752
imp 14040 89
all 14041
imp 14042 89
imp 14043 89
imp 750 14044
imp 14045 89
imp 14046 878
imp 744 14047
all 14048
all 14049
imp 14050 89
all 14051
imp 14052 89
imp 11971 14053
imp 525 14054
imp 483 14055
all 14056
all 14057
spec 891 127 2156
spec 14058 112 14059
spec 14039 17 14060
spec 14028 1 14061
mp 483 14062 2156
mp 13958 14063 2156
= 2904 13959
imp 14065 89
all 14066
imp 14067 89
= 1114 1781
imp 14069 89
all 14070
imp 14071 89
imp 13977 14018
imp 14072 14073
= 2160 17
imp 14075 89
all 14076
imp 14077 89
imp 108 12641
imp 14078 14079
all 14080
spec 125 127 2156
spec 14081 8784 14082
spec 14074 1 14083
= 8784 8784
spec 14066 5 2156
refl 8784
law 14087
mp 14085 14086 14088
intro 14089
mp 14068 14084 14090
mp 13964 14091 2156
mp 14011 14064 14092
imp 13278 286
imp 383 14094
all 14095
all 14096
imp 14097 89
imp 5822 14098
imp 14099 89
imp 14100 89
all 14101
imp 14102 89
imp 14103 89
all 14104
imp 14105 89
= 350 12833
imp 14107 89
all 14108
imp 14109 89
* 1 12833
+ 14111 127
= 5 14112
imp 14113 89
all 14114
imp 14115 89
imp 14116 89
imp 14110 14117
imp 14118 89
= 127 12935
imp 14120 89
all 14121
imp 14122 89
imp 14123 89
imp 12933 14124
imp 14125 89
= 112 12935
imp 14127 89
all 14128
imp 14129 89
imp 14130 89
imp 12933 14131
imp 14132 89
imp 14126 14133
imp 1382 14134
all 14135
all 14136
imp 14137 89
imp 14119 14138
imp 14139 89
imp 14140 89
all 14141
imp 4802 649
imp 483 14143
all 14144
= 8 389
imp 14146 89
all 14147
imp 14148 89
imp 14149 730
imp 483 14150
all 14151
* 390 127
s 14153
= 169 14154
imp 14155 89
all 14156
imp 14157 89
* 1 14154
+ 14159 17
= 5 14160
imp 14161 89
all 14162
imp 14163 89
imp 14164 89
imp 14158 14165
imp 14166 89
= 248 752
imp 14168 89
all 14169
imp 14170 89
imp 14171 89
imp 750 14172
imp 14173 89
imp 14174 766
imp 383 14175
all 14176
all 14177
imp 14178 89
imp 14167 14179
imp 14180 89
imp 14181 89
all 14182
imp 14183 89
imp 518 14184
imp 14152 14185
imp 726 14186
imp 518 605
imp 483 14188
all 14189
= 5 12094
imp 14191 89
all 14192
imp 14193 89
imp 14194 89
imp 12093 14195
imp 14196 89
= 389 918
imp 14198 89
all 14199
imp 14200 89
imp 14201 89
imp 916 14202
imp 14203 89
= 112 918
imp 14205 89
all 14206
imp 14207 89
imp 14208 89
imp 916 14209
imp 14210 89
imp 14204 14211
imp 744 14212
all 14213
all 14214
imp 14215 89
imp 14197 14216
imp 14217 89
imp 14218 89
all 14219
imp 14220 89
imp 601 14221
imp 14190 14222
imp 597 14223
all 14224
spec 782 1 2156
spec 781 5 14226
spec 14225 112 14227
spec 14187 17 14228
mp 479 14229 2156
mp 14145 14230 2156
= 13973 17
imp 14232 89
all 14233
imp 14234 89
= 113 1781
imp 14236 89
all 14237
imp 14238 89
= 128 4953
imp 14240 89
all 14241
imp 14242 89
+ 4953 1
= 14244 5
imp 14245 89
all 14246
imp 14247 89
imp 14248 863
imp 14243 14249
= 2904 17
imp 14251 89
all 14252
imp 14253 89
imp 108 14011
imp 14254 14255
all 14256
spec 125 17 2156
spec 14257 13959 14258
spec 14250 5 14259
+ 17 248
= 14261 13959
spec 14237 248 2156
+ 1 112
= 113 14264
spec 15 17 2156
spec 14265 248 14266
mp 14262 14263 14267
intro 14268
mp 14239 14260 14269
mp 14235 14270 2156
mp 117 14231 14271
= 2604 354
imp 14273 89
all 14274
imp 14275 89
+ 359 389
= 17 14277
imp 14278 89
all 14279
imp 14280 89
imp 14281 89
imp 14276 14282
imp 14283 89
imp 13301 286
imp 345 14285
all 14286
all 14287
imp 14288 89
imp 14284 14289
imp 14290 89
imp 14291 89
all 14292
imp 14293 89
imp 14294 89
all 14295
imp 14296 89
spec 14295 1 2156
imp 957 14133
imp 1382 14299
all 14300
all 14301
imp 14302 89
imp 14119 14303
imp 14304 89
spec 14101 17 2156
mp 14119 2156 2156
= 248 13210
imp 14308 89
all 14309
imp 14310 89
imp 14311 89
imp 13208 14312
imp 14313 89
= 127 13210
imp 14315 89
all 14316
imp 14317 89
imp 14318 89
imp 13208 14319
imp 14320 89
imp 14314 14321
imp 4580 14322
= 248 918
imp 14324 89
all 14325
imp 14326 89
imp 14327 89
imp 916 14328
imp 14329 89
imp 14204 14330
imp 345 14331
all 14332
spec 14333 5 2156
spec 14323 1 14334
mp 1382 14335 2156
* 387 341
s 14337
= 7 14338
imp 14339 89
all 14340
imp 14341 89
* 1 14338
+ 14343 5
= 267 14344
imp 14345 89
all 14346
imp 14347 89
imp 14348 89
imp 14342 14349
imp 14350 89
imp 14351 14314
imp 4580 14352
imp 13301 14204
imp 345 14354
all 14355
spec 14356 5 2156
spec 14353 1 14357
mp 1382 14358 2156
mp 957 14359 2156
mp 14126 14336 14360
intro 14361
intro 14362
gen 14363
gen 14364
mp 14302 14307 14365
intro 14366
mp 14305 14306 14367
intro 14368
mp 14103 14298 14369
intro 14370
intro 14371
mp 14137 2156 2156
intro 14373
intro 14374
mp 14139 2156 14375
intro 14376
dne 14377
mp 14137 14372 14378
intro 14379
intro 14307
intro 14381
mp 14139 2156 14382
intro 14383
dne 14384
mp 14119 14380 14385
intro 14386
mp 14140 14387 2156
mp 14297 2156 14388
intro 14389
gen 14390
mp 14142 14272 14391
intro 14392
dne 14393
mp 14106 2156 14394
intro 14395
gen 14396
mp 14007 14093 14397
intro 14398
dne 14399
intro 14400
mp 13964 2156 2156
intro 14402
intro 14403
mp 13966 2156 14404
intro 14405
dne 14406
mp 13964 14401 14407
intro 14408
mp 13958 2156 2156
intro 14410
intro 14411
mp 13966 2156 14412
intro 14413
dne 14414
mp 13958 14409 14415
intro 14416
mp 13967 2156 2156
intro 14418
intro 14419
mp 13969 2156 14420
intro 14421
dne 14422
mp 13967 14417 14423
intro 14424
mp 483 2156 2156
intro 14426
intro 14427
mp 13969 2156 14428
intro 14429
dne 14430
mp 483 14425 14431
intro 14432
mp 13970 14433 2156
mp 14001 2156 14434
intro 14435
gen 14436
mp 13972 13988 14437
intro 14438
dne 14439
gen 14440
gen 14441
gen 14442
gen 14443
mp 942 13955 14444
intro 14445
= 169 127
imp 14447 89
all 14448
imp 14449 89
imp 925 14133
imp 14450 14451
all 14452
all 14453
imp 14454 89
all 14455
imp 14456 89
imp 518 14457
all 14458
spec 14458 5 2156
spec 92 5 2156
mp 5771 14460 14461
intro 14462
= 169 349
imp 14464 89
all 14465
imp 14466 89
imp 14467 14451
all 14468
all 14469
imp 14470 89
all 14471
imp 14472 89
imp 656 14473
imp 14458 14474
all 14475
imp 454 879
all 14477
all 14478
imp 14479 89
all 14480
imp 14481 89
imp 12383 14482
ind 14458
= 0 279
imp 14485 89
all 14486
imp 14487 89
imp 14488 89
imp 277 14489
imp 14490 89
imp 12942 14491
imp 454 14492
all 14493
all 14494
spec 14480 0 2156
spec 181 5 2156
imp 97 11975
imp 12416 14498
spec 11980 0 11981
spec 14499 5 14500
mp 454 14501 2156
spec 97 5 2156
mp 12383 14502 14503
mp 5766 14497 14504
intro 14505
dne 14506
intro 14507
intro 14508
gen 14509
gen 14510
mp 14495 14496 14511
intro 14512
intro 14513
mp 14483 14484 14514
mp 518 2156 2156
= 169 310
imp 14517 89
all 14518
imp 14519 89
imp 957 766
imp 14520 14521
all 14522
all 14523
imp 14524 89
all 14525
imp 14526 89
imp 13217 89
all 14528
imp 925 89
all 14530
imp 14531 89
= 341 279
imp 14533 89
all 14534
imp 14535 89
imp 14536 89
imp 277 14537
imp 14538 89
imp 14539 89
all 14540
imp 14541 89
all 14542
spec 573 248 2156
spec 14543 127 14544
spec 14532 5 14545
imp 13278 14211
imp 1001 14547
all 14548
all 14549
imp 14550 89
all 14551
imp 14552 89
* 349 248
s 14554
= 169 14555
imp 14556 89
all 14557
imp 14558 89
* 1 14555
+ 14560 17
= 5 14561
imp 14562 89
all 14563
imp 14564 89
imp 14565 89
imp 14559 14566
imp 14567 89
imp 14330 14211
imp 910 14569
all 14570
all 14571
imp 14572 89
imp 14568 14573
imp 14574 89
imp 14575 89
all 14576
= 470 248
imp 14578 89
all 14579
imp 14580 89
= 59 389
imp 14582 89
all 14583
imp 14584 89
imp 4802 14585
imp 483 14586
all 14587
* 310 389
s 14589
= 169 14590
imp 14591 89
all 14592
imp 14593 89
* 1 14590
+ 14595 17
= 5 14596
imp 14597 89
all 14598
imp 14599 89
imp 14600 89
imp 14594 14601
imp 14602 89
= 389 950
imp 14604 89
all 14605
imp 14606 89
imp 14607 89
imp 948 14608
imp 14609 89
= 112 950
imp 14611 89
all 14612
imp 14613 89
imp 14614 89
imp 948 14615
imp 14616 89
imp 14610 14617
imp 1382 14618
all 14619
all 14620
imp 14621 89
imp 14603 14622
imp 14623 89
imp 14624 89
all 14625
imp 14626 89
imp 4802 14627
imp 14588 14628
imp 14581 14629
= 470 389
imp 14631 89
all 14632
imp 14633 89
= 59 351
imp 14635 89
all 14636
imp 14637 89
imp 518 14638
imp 483 14639
all 14640
= 5 13790
imp 14642 89
all 14643
imp 14644 89
imp 14645 89
imp 13789 14646
imp 14647 89
= 351 13271
imp 14649 89
all 14650
imp 14651 89
imp 14652 89
imp 13269 14653
imp 14654 89
= 112 13271
imp 14656 89
all 14657
imp 14658 89
imp 14659 89
imp 13269 14660
imp 14661 89
imp 14655 14662
imp 744 14663
all 14664
all 14665
imp 14666 89
imp 14648 14667
imp 14668 89
imp 14669 89
all 14670
imp 14671 89
imp 14149 14672
imp 14641 14673
imp 14634 14674
all 14675
= 312 752
imp 14677 89
all 14678
imp 14679 89
imp 14680 89
imp 750 14681
imp 14682 89
imp 14683 766
imp 744 14684
all 14685
all 14686
imp 14687 89
imp 740 14688
imp 14689 89
imp 14690 89
all 14691
imp 14692 89
imp 518 14693
imp 733 14694
imp 726 14695
all 14696
all 14697
spec 782 5 2156
spec 14698 112 14699
spec 14676 17 14700
spec 14630 1 14701
mp 597 14702 2156
= 8 351
imp 14704 89
all 14705
imp 14706 89
imp 14707 14585
imp 483 14708
spec 14709 1 2156
mp 483 14710 2156
imp 14011 108
imp 2340 14712
spec 125 1 2156
spec 124 112 14714
spec 14713 248 14715
mp 601 14716 2156
mp 3555 14717 2156
mp 14149 14711 14718
intro 14719
intro 14720
gen 14721
mp 608 14703 14722
= 2160 127
imp 14724 89
all 14725
imp 14726 89
imp 11971 108
imp 13418 14728
spec 124 389 14714
spec 14729 112 14730
* 349 351
s 14732
= 7 14733
imp 14734 89
all 14735
imp 14736 89
* 1 14733
+ 14738 5
= 312 14739
imp 14740 89
all 14741
imp 14742 89
imp 14743 89
imp 14737 14744
imp 14745 89
= 8 312
imp 14747 89
all 14748
imp 14749 89
imp 14746 14750
= 8 341
imp 14752 89
all 14753
imp 14754 89
imp 957 14755
all 14756
= 8 267
imp 14758 89
all 14759
imp 14760 89
imp 13778 14761
all 14762
all 14763
spec 787 389 2156
spec 14764 248 14765
spec 14757 17 14766
spec 14751 1 14767
mp 13217 14768 2156
mp 14707 14731 14769
mp 14727 14770 2156
mp 601 14723 14771
imp 13301 14617
imp 7318 14773
all 14774
all 14775
imp 14776 89
all 14777
imp 14778 89
spec 14777 1 2156
= 5 248
imp 14781 89
= 388 351
imp 14783 89
all 14784
imp 14785 89
= 389 13891
imp 14787 89
all 14788
imp 14789 89
imp 14790 89
imp 13890 14791
imp 14792 89
= 127 13891
imp 14794 89
all 14795
imp 14796 89
imp 14797 89
imp 13890 14798
imp 14799 89
imp 14793 14800
imp 14786 14801
= 248 13271
imp 14803 89
all 14804
imp 14805 89
imp 14806 89
imp 13269 14807
imp 14808 89
imp 14655 14809
imp 383 14810
all 14811
spec 14812 5 2156
spec 14802 1 14813
mp 910 14814 2156
* 387 267
s 14816
= 7 14817
imp 14818 89
all 14819
imp 14820 89
* 1 14817
+ 14822 5
= 1045 14823
imp 14824 89
all 14825
imp 14826 89
imp 14827 89
imp 14821 14828
imp 14829 89
imp 14830 14793
imp 14786 14831
imp 13325 14655
imp 383 14833
all 14834
spec 14835 5 2156
spec 14832 1 14836
mp 910 14837 2156
mp 13278 14838 2156
mp 14330 14815 14839
intro 14840
spec 13421 248 13422
spec 13428 248 13429
mp 1001 14843 2156
mp 2613 14842 14844
mp 14782 14845 2156
mp 910 14841 14846
mp 14211 2156 14847
intro 14848
* 6 312
s 14850
= 169 14851
imp 14852 89
all 14853
imp 14854 89
* 1 14851
+ 14856 17
= 127 14857
imp 14858 89
all 14859
imp 14860 89
imp 14861 89
imp 14855 14862
imp 14863 89
subst 5317 5 248 2156 5579
* 390 341
s 14866
= 7 14867
imp 14868 89
all 14869
imp 14870 89
* 1 14867
+ 14872 5
= 267 14873
imp 14874 89
all 14875
imp 14876 89
imp 14877 89
imp 14871 14878
imp 14879 89
* 352 312
s 14881
= 7 14882
imp 14883 89
all 14884
imp 14885 89
* 1 14882
+ 14887 5
= 127 14888
imp 14889 89
all 14890
imp 14891 89
imp 14892 89
imp 14886 14893
imp 14894 89
= 350 14867
imp 14896 89
all 14897
imp 14898 89
+ 14872 127
= 267 14900
imp 14901 89
all 14902
imp 14903 89
imp 14904 89
imp 14899 14905
imp 14906 89
* 352 267
s 14908
= 311 14909
imp 14910 89
all 14911
imp 14912 89
* 1 14909
+ 14914 248
= 1045 14915
imp 14916 89
all 14917
imp 14918 89
imp 14919 89
imp 14913 14920
imp 14921 89
= 7 14909
imp 14923 89
all 14924
imp 14925 89
+ 14914 5
= 1045 14927
imp 14928 89
all 14929
imp 14930 89
imp 14931 89
imp 14926 14932
imp 14933 89
imp 14934 6211
imp 14922 14935
* 313 1045
s 14937
= 169 14938
imp 14939 89
all 14940
imp 14941 89
* 1 14938
+ 14943 17
= 1166 14944
imp 14945 89
all 14946
imp 14947 89
imp 14948 89
imp 14942 14949
imp 14950 89
= 7 14938
imp 14952 89
all 14953
imp 14954 89
+ 14943 5
= 1166 14956
imp 14957 89
all 14958
imp 14959 89
imp 14960 89
imp 14955 14961
imp 14962 89
imp 14963 104
imp 14951 14964
all 14965
* 387 1166
s 14967
= 169 14968
imp 14969 89
all 14970
imp 14971 89
* 1 14968
+ 14973 17
= 1129 14974
imp 14975 89
all 14976
imp 14977 89
imp 14978 89
imp 14972 14979
imp 14980 89
= 7 14968
imp 14982 89
all 14983
imp 14984 89
+ 14973 5
= 1129 14986
imp 14987 89
all 14988
imp 14989 89
imp 14990 89
imp 14985 14991
imp 14992 89
imp 14993 104
imp 14981 14994
all 14995
all 14996
= 1158 695
imp 14998 89
all 14999
imp 15000 89
imp 15001 89
imp 693 15002
imp 15003 89
= 1158 845
imp 15005 89
all 15006
imp 15007 89
imp 15008 89
imp 844 15009
imp 15010 89
imp 15011 104
imp 15004 15012
all 15013
all 15014
all 15015
spec 858 341 2156
spec 15016 312 15017
spec 14997 248 15018
spec 14966 112 15019
spec 14936 1 15020
mp 14907 15021 2156
mp 14880 15022 2156
subst 14895 112 1 15023 2156
intro 15024
* 6 267
s 15026
= 169 15027
imp 15028 89
all 15029
imp 15030 89
* 1 15027
+ 15032 17
= 1045 15033
imp 15034 89
all 15035
imp 15036 89
imp 15037 89
imp 15031 15038
imp 15039 89
subst 11233 248 5 14865 11294
subst 15040 5 248 15041 2156
mp 14880 15025 15042
subst 14864 248 5 14865 15043
mp 14211 2156 15044
intro 15045
mp 14782 14849 15046
intro 15047
dne 15048
intro 15049
intro 15050
gen 15051
gen 15052
mp 14550 14780 15053
intro 15054
intro 15055
mp 14572 2156 2156
intro 15057
intro 15058
mp 14574 2156 15059
intro 15060
dne 15061
mp 14572 15056 15062
intro 15063
mp 14568 2156 2156
intro 15065
intro 15066
mp 14574 2156 15067
intro 15068
dne 15069
mp 14568 15064 15070
intro 15071
mp 14575 15072 2156
mp 14779 2156 15073
intro 15074
gen 15075
mp 14577 14772 15076
intro 15077
dne 15078
mp 14553 2156 15079
intro 15080
gen 15081
mp 14529 14546 15082
intro 15083
dne 15084
mp 14527 2156 15085
intro 15086
gen 15087
mp 14456 14516 15088
intro 15089
dne 15090
intro 15091
= 25 168
imp 15093 89
all 15094
imp 15095 89
imp 186 108
imp 15096 15097
spec 124 193 14714
spec 15098 17 15099
spec 102 1 2156
mp 102 15100 15101
mp 656 15102 2156
mp 518 15092 15103
intro 15104
intro 15105
gen 15106
mp 14476 14515 15107
mp 14459 14463 15108
intro 15109
intro 15110
intro 15111
gen 15112
gen 15113
gen 15114
gen 15115
mp 892 14446 15116
intro 15117
+ 703 5
= 15119 248
imp 15120 89
all 15121
imp 15122 89
imp 15123 89
imp 844 15124
imp 15125 89
+ 703 17
= 15127 248
imp 15128 89
all 15129
imp 15130 89
imp 15131 89
imp 693 15132
imp 15133 89
= 388 14555
imp 15135 89
all 15136
imp 15137 89
* 14555 1
+ 15139 112
= 15140 389
imp 15141 89
all 15142
imp 15143 89
imp 15144 89
imp 15138 15145
imp 15146 89
= 7 14555
imp 15148 89
all 15149
imp 15150 89
+ 15139 5
= 15152 389
imp 15153 89
all 15154
imp 15155 89
imp 15156 89
imp 15151 15157
imp 15158 89
imp 15159 5427
imp 15147 15160
* 14590 1
+ 15162 17
= 15163 351
imp 15164 89
all 15165
imp 15166 89
imp 15167 89
imp 14594 15168
imp 15169 89
= 7 14590
imp 15171 89
all 15172
imp 15173 89
+ 15162 5
= 15175 351
imp 15176 89
all 15177
imp 15178 89
imp 15179 89
imp 15174 15180
imp 15181 89
imp 15182 104
imp 15170 15183
all 15184
= 815 312
imp 15186 89
all 15187
imp 15188 89
imp 15189 89
imp 814 15190
imp 15191 89
= 542 312
imp 15193 89
all 15194
imp 15195 89
imp 15196 89
imp 540 15197
imp 15198 89
imp 15199 104
imp 15192 15200
all 15201
all 15202
spec 834 127 2156
spec 15203 272 15204
spec 15185 5 15205
spec 15161 1 15206
+ 14560 5
= 389 15208
imp 15209 89
all 15210
imp 15211 89
imp 15212 89
imp 15151 15213
imp 15214 89
imp 15215 15159
* 746 1
+ 15217 5
= 15218 351
imp 15219 89
all 15220
imp 15221 89
imp 15222 89
imp 750 15223
imp 15224 89
imp 759 15225
all 15226
= 312 279
imp 15228 89
all 15229
imp 15230 89
imp 15231 89
imp 277 15232
imp 15233 89
= 556 312
imp 15235 89
all 15236
imp 15237 89
imp 15238 89
imp 277 15239
imp 15240 89
imp 15234 15241
all 15242
all 15243
spec 839 127 2156
spec 15244 112 15245
spec 15227 17 15246
spec 15216 5 15247
mp 702 15248 2156
mp 15134 15207 15249
spec 15216 1 15247
mp 852 15251 2156
mp 15126 15250 15252
intro 15253
intro 15254
gen 15255
gen 15256
gen 15257
gen 15258
gen 15259
mp 859 15118 15260
intro 15261
mp 277 2156 2156
intro 15263
intro 15264
mp 285 2156 15265
intro 15266
dne 15267
mp 277 2156 15268
mp 283 2156 2156
intro 15270
intro 15271
mp 285 2156 15272
intro 15273
dne 15274
spec 15129 1 2156
* 661 5
+ 15277 17
= 15278 1
subst 11298 127 279 2156 11437
= 15278 42
= 703 694
spec 66 273 2156
spec 15282 1 15283
refl 556
law 15285
subst 15281 555 278 15284 15286
subst 15279 279 127 15280 15287
mp 557 15276 15288
intro 15289
mp 15131 2156 15290
intro 15291
gen 15292
mp 282 15275 15293
intro 15294
dne 15295
mp 560 15269 15296
intro 15297
intro 15298
gen 15299
gen 15300
gen 15301
gen 15302
mp 840 15262 15303
intro 15304
imp 801 89
all 15306
+ 796 17
= 797 15308
= 11413 14264
imp 15310 6097
spec 11421 17 11422
spec 15311 796 15312
+ 3597 127
= 15314 1
+ 3398 112
+ 3597 112
= 15316 15317
imp 518 5427
imp 121 15319
spec 214 5 2156
spec 15320 1 15321
= 388 310
imp 15323 89
all 15324
imp 15325 89
+ 1386 112
= 15327 389
+ 3398 127
= 15329 389
imp 15330 204
imp 15328 15331
imp 4385 15332
+ 391 127
= 15334 351
+ 3307 248
= 15336 351
imp 15337 204
imp 15335 15338
imp 4512 15339
all 15340
= 2604 313
imp 15342 89
all 15343
imp 15344 89
+ 353 248
= 15346 312
+ 8867 17
= 15348 312
imp 15349 204
imp 15347 15350
imp 15345 15351
all 15352
all 15353
+ 314 112
= 15355 341
* 313 1
+ 15357 17
= 15358 341
imp 15359 204
imp 15356 15360
imp 5248 15361
all 15362
all 15363
all 15364
= 797 267
= 800 267
imp 15367 204
imp 15366 15368
imp 795 15369
all 15370
all 15371
all 15372
all 15373
spec 809 248 2156
spec 15374 127 15375
spec 15365 17 15376
spec 15354 112 15377
spec 15341 1 15378
spec 15333 5 15379
mp 15326 15380 2156
mp 801 15381 2156
mp 798 15382 2156
mp 108 15322 15383
= 15314 389
= 15316 389
imp 15386 518
imp 15385 15387
imp 4951 15388
+ 391 248
= 15390 351
+ 3307 127
= 15392 351
imp 15393 204
imp 15391 15394
imp 5078 15395
all 15396
+ 353 389
= 15398 312
imp 15399 15350
imp 5177 15400
all 15401
all 15402
spec 15365 112 15376
spec 15403 17 15404
spec 15397 5 15405
spec 15389 1 15406
mp 795 15407 2156
mp 798 15408 2156
mp 801 15409 2156
mp 204 15384 15410
subst 5317 5 1 15411 5579
subst 4109 1 5 15412 4111
refl 15308
law 15414
subst 15318 5 1 15413 15415
= 1 15327
refl 800
law 15418
subst 15417 800 248 2156 15419
subst 11282 800 15308 15416 15420
subst 15315 248 15308 15421 2156
mp 15309 15313 15422
mp 4781 2156 15423
intro 15424
gen 15425
mp 15307 2156 15426
intro 15427
dne 15428
mp 37 2156 15429
intro 15430
gen 15431
mp 818 2156 15432
intro 15433
dne 15434
intro 15435
mp 826 2156 2156
intro 15437
intro 15438
mp 828 2156 15439
intro 15440
dne 15441
mp 826 15436 15442
intro 15443
mp 540 2156 2156
intro 15445
intro 15446
mp 828 2156 15447
intro 15448
dne 15449
mp 540 15444 15450
intro 15451
mp 829 15452 2156
intro 15453
mp 819 2156 2156
intro 15455
intro 15456
mp 821 2156 15457
intro 15458
dne 15459
mp 819 15454 15460
intro 15461
mp 814 2156 2156
intro 15463
intro 15464
mp 821 2156 15465
intro 15466
dne 15467
mp 814 15462 15468
intro 15469
mp 822 15470 2156
intro 15471
intro 15472
gen 15473
gen 15474
gen 15475
gen 15476
mp 835 15305 15477
intro 15478
s 15314
+ 15480 1
= 15481 15314
imp 15482 89
all 15483
imp 15484 89
spec 181 797 2156
+ 15327 1
= 15487 15314
imp 15488 89
all 15489
imp 15490 89
= 15481 15327
imp 15492 89
all 15493
imp 15494 89
+ 3792 248
s 15496
+ 15497 1
+ 3490 127
= 15498 15499
imp 15500 89
all 15501
imp 15502 89
+ 15499 1
= 15504 5
imp 15505 89
all 15506
imp 15507 89
= 15498 5
imp 15509 89
all 15510
imp 15511 89
imp 15508 15512
imp 15503 15513
* 352 127
+ 15515 389
s 15516
+ 15517 1
= 15518 17
imp 15519 89
all 15520
imp 15521 89
= 15518 5
imp 15523 89
all 15524
imp 15525 89
imp 108 15526
imp 15522 15527
all 15528
s 797
spec 125 15530 2156
spec 15529 800 15531
spec 15514 797 15532
+ 3597 310
+ 15534 1
= 15535 15327
imp 15536 89
all 15537
imp 15538 89
= 15481 15534
imp 15540 89
all 15541
imp 15542 89
+ 3792 390
= 15498 15544
imp 15545 89
all 15546
imp 15547 89
+ 15544 1
= 15549 5
imp 15550 89
all 15551
imp 15552 89
imp 15553 15512
imp 15548 15554
+ 796 349
spec 15529 15556 15531
spec 15555 800 15557
+ 3597 349
+ 15559 1
= 15560 15534
imp 15561 89
all 15562
imp 15563 89
= 15481 15559
imp 15565 89
all 15566
imp 15567 89
+ 3792 310
= 15498 15569
imp 15570 89
all 15571
imp 15572 89
+ 15569 1
= 15574 5
imp 15575 89
all 15576
imp 15577 89
imp 15578 15512
imp 15573 15579
+ 796 387
spec 15529 15581 15531
spec 15580 15556 15582
= 15530 15581
= 15480 1
imp 15585 15512
spec 110 15530 2156
spec 15586 15581 15587
= 1 15559
addS 796 112
law 15590
refl 15581
law 15592
subst 15589 15581 15530 15591 15593
mp 15584 15588 15594
mp 15568 15583 15595
+ 3597 1
= 15597 3597
imp 15598 89
all 15599
imp 15600 89
+ 3792 1
= 15602 3792
imp 15603 89
all 15604
imp 15605 89
+ 3792 5
= 15574 15607
imp 15608 89
all 15609
imp 15610 89
imp 4797 15611
imp 15606 15612
+ 15515 1
= 15614 15515
imp 15615 89
all 15616
imp 15617 89
+ 15515 17
+ 15619 1
+ 15515 5
= 15620 15621
imp 15622 89
all 15623
imp 15624 89
imp 108 15625
imp 15618 15626
all 15627
+ 13593 1
= 15629 112
imp 15630 89
all 15631
imp 15632 89
+ 13593 17
+ 15634 1
= 15635 135
imp 15636 89
all 15637
imp 15638 89
imp 108 15639
imp 15633 15640
all 15641
all 15642
spec 144 796 2156
spec 15643 796 15644
spec 15628 387 15645
spec 15613 349 15646
spec 92 796 2156
mp 15601 15647 15648
mp 795 15649 2156
mp 15564 15596 15650
mp 15543 15558 15651
+ 1386 1
= 15653 15327
imp 15654 89
all 15655
imp 15656 89
= 15535 1386
imp 15658 89
all 15659
imp 15660 89
= 15549 3490
imp 15662 89
all 15663
imp 15664 89
+ 3490 1
= 15666 5
imp 15667 89
all 15668
imp 15669 89
imp 15670 15553
imp 15665 15671
+ 15515 352
+ 15673 1
= 15674 17
imp 15675 89
all 15676
imp 15677 89
= 15674 5
imp 15679 89
all 15680
imp 15681 89
imp 108 15682
imp 15678 15683
all 15684
spec 125 15556 2156
spec 15685 799 15686
spec 15672 800 15687
* 310 168
+ 15689 1
= 15690 1386
imp 15691 89
all 15692
imp 15693 89
= 15535 15689
imp 15695 89
all 15696
imp 15697 89
* 390 387
= 15549 15699
imp 15700 89
all 15701
imp 15702 89
+ 15699 1
= 15704 5
imp 15705 89
all 15706
imp 15707 89
imp 15708 15553
imp 15703 15709
* 349 6
spec 15685 15711 15686
spec 15710 799 15712
= 15556 15711
= 15534 1
imp 15715 15553
spec 110 15556 2156
spec 15716 15711 15717
= 1 15689
mulS 349 5
law 15720
refl 15711
law 15722
subst 15719 15711 15556 15721 15723
mp 15714 15718 15724
mp 15698 15713 15725
= 15704 391
imp 15727 89
all 15728
imp 15729 89
imp 11975 15730
imp 12138 15731
= 1107 352
imp 15733 89
all 15734
imp 15735 89
+ 7506 1
= 15737 353
imp 15738 89
all 15739
imp 15740 89
imp 108 15741
imp 15736 15742
all 15743
* 313 17
+ 15745 1
= 15746 148
imp 15747 89
all 15748
imp 15749 89
imp 108 15750
imp 4544 15751
all 15752
all 15753
spec 157 349 2156
spec 15754 349 15755
spec 15744 6 15756
spec 15732 1 15757
mp 12134 15758 12172
mp 186 15759 2156
mp 15694 15726 15760
mp 15661 15688 15761
= 800 800
spec 15655 17 2156
mp 15763 15764 15419
intro 15765
mp 15657 15762 15766
mp 15539 15652 15767
mp 15495 15533 15768
= 800 797
= 15327 1
imp 15771 15508
spec 110 800 2156
spec 15772 797 15773
= 1 15314
refl 797
law 15776
subst 15775 797 248 2156 15777
subst 15771 248 797 15778 2156
mp 15770 15774 15779
mp 15491 15769 15780
mp 15485 15486 15781
intro 15782
mp 186 15783 12370
intro 15784
dne 15785
intro 15786
intro 15787
intro 15788
gen 15789
gen 15790
gen 15791
gen 15792
gen 15793
gen 15794
mp 810 15479 15795
intro 15796
imp 4109 89
spec 210 1 2156
spec 209 5 15799
imp 526 518
spec 206 5 2156
spec 15801 1 15802
mp 200 15803 2156
mp 204 15800 15804
imp 5427 121
spec 110 5 2156
spec 15806 1 15807
subst 4109 1 5 2156 4111
mp 104 15808 15809
mp 108 2156 15810
intro 15811
mp 15798 15805 15812
intro 15813
gen 15814
gen 15815
mp 791 15797 15816
intro 15817
+ 5 278
= 15819 127
spec 2338 278 2156
* 5 661
+ 17 15822
= 15823 1
= 25 42
spec 15 5 2156
spec 15825 278 15826
subst 15824 279 127 15280 15827
mp 15820 15821 15828
intro 15829
mp 2340 2156 15830
intro 15831
gen 15832
mp 282 15275 15833
intro 15834
dne 15835
intro 15836
gen 15837
gen 15838
gen 15839
gen 15840
mp 788 15818 15841
intro 15842
* 6 248
s 15844
* 15845 1
* 14555 17
s 15847
= 15846 15848
imp 15849 89
all 15850
imp 15851 89
imp 5550 15852
all 15853
imp 15854 89
all 15855
imp 204 605
imp 483 15857
all 15858
* 6 389
s 15860
* 15861 1
* 13204 17
s 15863
= 15862 15864
imp 15865 89
all 15866
imp 15867 89
imp 656 15868
all 15869
imp 15870 89
all 15871
imp 15872 89
imp 15859 15873
imp 597 15874
spec 675 17 2156
spec 15875 5 15876
mp 726 15877 2156
mp 733 15878 2156
+ 14560 112
= 5 15880
imp 15881 89
all 15882
imp 15883 89
imp 15884 89
imp 15138 15885
imp 15886 89
imp 925 14211
imp 910 15888
all 15889
all 15890
imp 15891 89
imp 15887 15892
imp 15893 89
imp 15894 89
all 15895
imp 15896 89
s 15277
* 660 248
+ 15899 17
* 15898 15900
+ 248 15901
= 15902 695
imp 15903 89
all 15904
imp 15905 89
imp 15906 89
imp 693 15907
imp 15908 89
* 14590 112
s 15910
* 14589 351
+ 15912 127
* 15911 15913
+ 351 15914
= 15915 752
imp 15916 89
all 15917
imp 15918 89
imp 15919 89
imp 750 15920
imp 15921 89
imp 759 15922
imp 744 15923
all 15924
all 15925
imp 15926 89
imp 15909 15927
imp 15928 89
s 555
* 272 127
+ 15931 5
* 15930 15932
+ 127 15933
spec 15895 15934 2156
= 25 660
imp 15936 89
all 15937
imp 15938 89
imp 121 13427
spec 175 5 2156
spec 15940 272 15941
= 128 660
imp 15943 89
all 15944
imp 15945 89
imp 14011 121
imp 2108 15947
imp 108 863
imp 2148 15949
all 15950
spec 125 5 2156
spec 15951 112 15952
spec 15948 272 15953
mp 2143 15954 2156
+ 13105 1
= 15956 660
imp 15957 89
all 15958
imp 15959 89
= 128 13105
imp 15961 89
all 15962
imp 15963 89
* 51 248
= 2904 15965
imp 15966 89
all 15967
imp 15968 89
+ 15965 1
= 15970 5
imp 15971 89
all 15972
imp 15973 89
imp 15974 14011
imp 15969 15975
= 1114 17
imp 15977 89
all 15978
imp 15979 89
imp 108 14018
imp 15980 15981
all 15982
spec 125 112 2156
spec 15983 8652 15984
spec 15976 272 15985
= 112 8652
imp 6211 14011
spec 110 112 2156
spec 15988 8652 15989
= 1 13105
spec 56 112 2156
refl 8652
law 15993
subst 15991 8652 112 15992 15994
mp 15987 15990 15995
mp 15964 15986 15996
= 15970 796
imp 15998 89
all 15999
imp 16000 89
imp 14011 16001
imp 7368 16002
= 470 310
imp 16004 89
all 16005
imp 16006 89
+ 8649 1
= 16008 1386
imp 16009 89
all 16010
imp 16011 89
imp 108 16012
imp 16007 16013
all 16014
= 16008 148
imp 16016 89
all 16017
imp 16018 89
imp 108 16019
imp 726 16020
all 16021
all 16022
spec 157 51 2156
spec 16023 168 16024
spec 16015 112 16025
spec 16003 112 16026
mp 7364 16027 7377
spec 92 112 2156
mp 5382 16028 16029
mp 15960 15997 16030
mp 15946 15955 16031
mp 15939 15942 16032
mp 693 2156 16033
* 1 15932
+ 16035 127
* 16036 273
+ 16037 5
= 15934 16038
spec 15904 16036 2156
s 703
* 16041 15900
+ 248 16042
* 1 15900
+ 16044 248
* 16045 661
+ 16046 17
= 16043 16047
s 15139
* 14554 389
+ 16050 5
* 16049 16051
+ 389 16052
* 1 16051
+ 16054 389
* 16055 14555
+ 16056 5
= 16053 16057
all 16058
s 15162
* 14589 17
+ 16061 5
* 16060 16062
+ 17 16063
* 1 16062
+ 16065 17
* 16066 14590
+ 16067 5
= 16064 16068
all 16069
all 16070
spec 688 272 2156
spec 16071 127 16072
spec 16059 5 16073
spec 16048 1 16074
mp 16039 16040 16075
intro 16076
mp 15906 16034 16077
intro 16078
mp 15909 2156 16079
= 15217 15914
imp 16081 89
all 16082
imp 16083 89
* 13753 1
= 16085 5
imp 16086 89
all 16087
imp 16088 89
+ 312 5
= 16090 13790
imp 16091 89
all 16092
imp 16093 89
imp 16094 89
imp 13789 16095
imp 16096 89
imp 16089 16097
imp 13797 16098
+ 16050 112
* 15848 16100
= 169 13799
imp 16102 89
all 16103
imp 16104 89
+ 13804 17
= 341 16106
imp 16107 89
all 16108
imp 16109 89
imp 16110 89
imp 16105 16111
imp 16112 89
* 13799 1
= 16114 5
imp 16115 89
all 16116
imp 16117 89
+ 341 5
= 16119 16106
imp 16120 89
all 16121
imp 16122 89
imp 16123 89
imp 16105 16124
imp 16125 89
imp 16118 16126
imp 16113 16127
all 16128
= 169 14338
imp 16130 89
all 16131
imp 16132 89
+ 14343 17
= 267 16134
imp 16135 89
all 16136
imp 16137 89
imp 16138 89
imp 16133 16139
imp 16140 89
* 14338 1
= 16142 5
imp 16143 89
all 16144
imp 16145 89
+ 267 5
= 16147 16134
imp 16148 89
all 16149
imp 16150 89
imp 16151 89
imp 16133 16152
imp 16153 89
imp 16146 16154
imp 16141 16155
all 16156
all 16157
= 1045 695
imp 16159 89
all 16160
imp 16161 89
imp 16162 89
imp 693 16163
imp 16164 89
+ 1045 5
= 16166 695
imp 16167 89
all 16168
imp 16169 89
imp 16170 89
imp 693 16171
imp 16172 89
imp 707 16173
imp 16165 16174
all 16175
all 16176
all 16177
spec 721 389 2156
spec 16178 248 16179
spec 16158 5 16180
spec 16129 1 16181
spec 16099 16101 16182
mp 759 16183 2156
= 15217 15911
imp 16185 89
all 16186
imp 16187 89
* 390 351
s 16189
* 16190 127
s 16191
= 16085 16192
imp 16193 89
all 16194
imp 16195 89
* 16192 5
= 16085 16197
imp 16198 89
all 16199
imp 16200 89
imp 16196 16201
= 16114 17
imp 16203 89
all 16204
imp 16205 89
= 16114 69
imp 16207 89
all 16208
imp 16209 89
imp 16206 16210
all 16211
spec 503 15845 2156
spec 16212 15848 16213
spec 16202 16100 16214
= 7 389
imp 16216 89
all 16217
imp 16218 89
* 6 351
s 16220
* 16221 1
= 16222 16192
imp 16223 89
all 16224
imp 16225 89
imp 16219 16226
spec 16227 5 2156
mp 744 16228 2156
mp 16188 16215 16229
mp 16084 16184 16230
intro 16231
intro 16232
gen 16233
gen 16234
mp 15926 16080 16235
intro 16236
mp 15929 15935 16237
intro 16238
mp 15897 2156 16239
intro 16240
gen 16241
mp 15856 15879 16242
intro 16243
dne 16244
intro 16245
intro 16246
intro 16247
gen 16248
gen 16249
gen 16250
gen 16251
mp 783 15843 16252
intro 16253
mp 693 2156 2156
intro 16255
intro 16256
mp 701 2156 16257
intro 16258
dne 16259
mp 693 2156 16260
mp 699 2156 2156
intro 16262
intro 16263
mp 701 2156 16264
intro 16265
dne 16266
+ 389 17
= 16268 15880
imp 16269 89
all 16270
imp 16271 89
= 15139 17
imp 16273 89
all 16274
+ 14595 127
= 1477 16276
imp 16277 89
all 16278
imp 16279 89
* 8 14555
+ 16281 112
= 16268 16282
spec 16278 8 2156
* 18 14590
+ 16285 127
= 14264 16286
* 5 14555
+ 16288 112
subst 11120 389 16289 2156 11229
* 17 14590
+ 16291 127
+ 16292 1
= 16293 16286
* 14590 5
= 1 16295
refl 15139
law 16297
subst 16296 15139 17 2156 16298
subst 3599 17 15139 16299 3787
+ 16292 16295
= 16301 1
* 1 9273
+ 6237 112
+ 9274 16304
+ 5 16305
+ 9802 16306
+ 16303 16307
+ 1 16308
= 1 16286
= 16286 1
+ 9274 6237
+ 5 16312
+ 9802 16313
+ 16303 16314
+ 1 16315
+ 16316 112
+ 9294 6239
+ 17 16318
+ 7193 16319
+ 10510 16320
+ 5 16321
+ 16322 127
= 16323 1
+ 16315 112
+ 1 16325
+ 16321 127
+ 5 16327
= 16328 8
= 16327 1
+ 16314 112
+ 16303 16331
+ 16320 127
+ 10510 16333
+ 10510 1
= 16334 16335
= 16333 1
+ 16313 112
+ 9802 16338
+ 16319 127
+ 7193 16340
+ 7193 1
= 16341 16342
= 16340 1
+ 16312 112
+ 5 16345
+ 16318 127
+ 17 16347
= 16348 25
+ 16318 1
+ 6239 1
+ 9294 16351
= 16350 16352
+ 9431 5
+ 16354 1
+ 9431 8
= 16355 16356
all 16357
spec 23 9274 2156
spec 16358 6237 16359
spec 16353 112 16360
refl 16346
law 16362
subst 16349 16345 16305 16361 16363
+ 16319 1
+ 17 16350
= 16365 16366
+ 112 8
= 159 16368
all 16369
spec 23 5 2156
spec 16370 16312 16371
spec 16367 112 16372
subst 16344 16346 16306 16364 16373
refl 16339
law 16375
subst 16343 16338 16306 16374 16376
+ 16320 1
+ 7193 16365
= 16378 16379
+ 7195 5
+ 16381 1
+ 7195 8
= 16382 16383
all 16384
spec 23 9802 2156
spec 16385 16313 16386
spec 16380 112 16387
subst 16337 16339 16307 16377 16388
refl 16332
law 16390
subst 16336 16331 16307 16389 16391
+ 16321 1
+ 10510 16378
= 16393 16394
+ 10517 5
+ 16396 1
+ 10517 8
= 16397 16398
all 16399
spec 23 16303 2156
spec 16400 16314 16401
spec 16395 112 16402
subst 16330 16332 16308 16392 16403
refl 16326
law 16405
subst 16329 16325 16308 16404 16406
+ 16322 1
+ 5 16393
= 16408 16409
spec 23 1 2156
spec 22 16315 16411
spec 16410 112 16412
subst 16324 16326 16309 16407 16413
= 16286 11413
= 16285 1
+ 9273 248
+ 51 16417
* 13 16418
+ 5 17
+ 9265 389
+ 51 16421
* 16420 16422
= 16423 1
+ 16303 9802
+ 1 16425
+ 16426 16313
+ 10510 7193
+ 5 16428
+ 16429 16319
= 16430 1
+ 16425 16313
+ 1 16432
+ 16428 16319
+ 5 16434
= 16435 8
+ 16428 1
+ 10510 16342
= 16437 16438
spec 16400 9802 16401
spec 16439 16313 16440
refl 16433
law 16442
subst 16436 16432 16315 16441 16443
+ 16429 1
+ 5 16437
= 16445 16446
spec 22 16425 16411
spec 16447 16313 16448
subst 16431 16433 16316 16444 16449
* 1 16418
* 5 16418
+ 16451 16452
* 5 16422
* 17 16422
+ 16454 16455
= 16456 1
+ 16426 16452
+ 16429 16455
= 16459 16445
= 16455 1
* 5 16417
+ 6051 16462
* 17 51
* 17 16421
+ 16464 16465
= 16466 1
+ 5 16462
+ 17 16465
= 16469 25
+ 9265 1
* 17 16471
+ 9294 70
= 16472 16473
spec 10458 9273 10459
spec 16474 248 16475
refl 16468
law 16477
subst 16470 16462 16312 16476 16478
+ 1 16465
= 16466 16480
spec 53 5 2156
refl 16463
law 16483
subst 16481 6051 5 16482 16484
subst 16467 16468 16313 16479 16485
* 17 470
+ 16464 70
= 16487 16488
spec 10458 51 10459
spec 16489 16417 16490
subst 16461 16463 16313 16486 16491
refl 16458
law 16493
subst 16460 16452 16313 16492 16494
+ 1 16455
= 16456 16496
= 16454 1
* 1 16417
+ 52 16499
* 5 16421
+ 6051 16501
= 16502 1
+ 1 16499
+ 5 16501
= 16505 8
* 5 16471
+ 10510 59
= 16507 16508
spec 74 1 2156
spec 73 9273 16510
spec 16509 248 16511
refl 16504
law 16513
subst 16506 16499 16425 16512 16514
+ 1 16501
= 16502 16516
refl 16500
law 16518
subst 16517 52 1 6054 16519
subst 16503 16504 16426 16515 16520
* 5 470
+ 6051 59
= 16522 16523
spec 73 51 16510
spec 16524 16417 16525
subst 16498 16500 16426 16521 16526
refl 16453
law 16528
subst 16497 16451 16426 16527 16529
subst 16457 16458 16427 16495 16530
* 16420 1
+ 59 70
= 16532 16533
spec 80 1 2156
spec 79 5 16535
spec 16534 16418 16536
subst 16424 16453 16427 16531 16537
subst 16424 16427 16316 16450 16538
* 13 14555
* 16420 14590
= 16541 16532
= 14590 1
+ 16417 51
+ 16421 51
= 16545 1
+ 9273 8425
+ 9265 470
+ 51 16471
= 16548 16549
+ 9296 8
+ 9296 1
+ 5 16552
= 16551 16553
all 16554
spec 34 9273 2156
spec 16555 51 16556
spec 16550 248 16557
+ 9273 8454
+ 9265 8320
= 16560 16471
refl 16559
law 16562
subst 16561 8454 8425 8457 16563
+ 16421 1
+ 9265 1114
= 16565 16566
+ 9296 5
+ 16568 1
= 16569 16551
all 16570
spec 23 9273 2156
spec 16571 248 16572
spec 16567 51 16573
subst 16546 16559 16547 16564 16574
subst 16546 16547 16418 16558 16575
s 16417
= 1 16545
+ 16417 0
s 16579
+ 16421 0
s 16581
= 16582 193
add0 16417
law 16584
refl 16580
law 16586
subst 16583 16579 16417 16585 16587
addS 16417 0
law 16589
subst 16546 16580 16577 16588 16590
refl 16544
law 16592
subst 16578 16544 16577 16591 16593
= 14590 193
= 14589 1
+ 51 127
* 16597 248
* 8425 389
= 16599 1
+ 248 9273
spec 8455 9273 8456
+ 15965 9273
* 51 389
+ 16604 9265
+ 1 9265
= 16605 16606
spec 56 248 2156
refl 16603
law 16609
subst 16607 15965 248 16608 16610
= 10465 10467
spec 8713 127 8714
spec 16612 248 16613
subst 16600 16603 16601 16611 16614
subst 16600 16601 16417 16602 16615
= 14589 6230
= 310 1
+ 127 51
spec 10919 51 10920
= 1 8454
= 8454 1
s 5890
= 8461 193
add0 127
law 16625
refl 16623
law 16627
subst 16624 5890 127 16626 16628
addS 127 0
law 16630
subst 16622 16623 349 16629 16631
refl 16619
law 16633
subst 16621 16619 349 16632 16634
subst 16618 16619 16597 16620 16635
refl 14554
law 16637
subst 16617 349 16597 16636 16638
subst 16596 16598 16417 16616 16639
refl 14555
law 16641
subst 16595 14554 16417 16640 16642
subst 16543 16577 16544 16594 16643
subst 16543 16544 16418 16576 16644
refl 16540
law 16646
subst 16542 14555 16418 16645 16647
= 16285 14595
spec 15825 1 15826
refl 16281
law 16651
subst 16649 8 13 16650 16652
subst 16416 16540 16419 16648 16653
subst 16416 16419 16316 16539 16654
refl 16282
law 16656
subst 16415 16281 16316 16655 16657
subst 16311 16317 16309 16414 16658
subst 16310 16282 16309 16659 16657
+ 16306 16426
+ 6239 127
+ 9294 16662
+ 17 16663
+ 16664 16429
= 16665 1
+ 9802 16305
+ 16303 16667
+ 1 16668
+ 5 16669
+ 7193 16663
+ 10510 16671
+ 5 16672
+ 17 16673
= 16674 1
+ 5 16668
+ 1 16676
+ 17 16672
+ 5 16678
= 16679 8
= 16678 1
+ 5 16667
+ 16303 16682
+ 17 16671
+ 10510 16684
= 16685 16335
+ 17 16342
+ 7193 25
= 16687 16688
+ 5 113
= 16368 16690
all 16691
spec 34 5 2156
spec 16692 9802 16693
spec 16689 16305 16694
refl 16683
law 16696
subst 16686 16682 16307 16695 16697
+ 17 16335
+ 10510 25
= 16699 16700
spec 16692 16303 16693
spec 16701 16667 16702
subst 16681 16683 16308 16698 16703
refl 16677
law 16705
subst 16680 16676 16308 16704 16706
spec 16692 1 16693
spec 32 16668 16708
subst 16675 16677 16309 16707 16709
+ 16305 16426
+ 5 16711
+ 16663 16429
+ 17 16713
= 16714 25
= 16713 1
+ 9802 16304
+ 16303 16717
+ 1 16718
+ 9274 16719
+ 7193 16662
+ 10510 16721
+ 5 16722
+ 9294 16723
= 16724 1
+ 9274 16718
+ 1 16726
+ 9294 16722
+ 5 16728
= 16729 8
= 16728 1
+ 9274 16717
+ 16303 16732
+ 9294 16721
+ 10510 16734
= 16735 16335
+ 9294 16342
+ 9294 1
+ 7193 16738
= 16737 16739
+ 9431 1
+ 5 16741
= 16356 16742
all 16743
spec 34 9274 2156
spec 16744 9802 16745
spec 16740 16304 16746
refl 16733
law 16748
subst 16736 16732 16667 16747 16749
+ 9294 16335
+ 10510 16738
= 16751 16752
spec 16744 16303 16745
spec 16753 16717 16754
subst 16731 16733 16668 16750 16755
refl 16727
law 16757
subst 16730 16726 16668 16756 16758
+ 9294 8
+ 5 16738
= 16760 16761
spec 16744 1 16745
spec 16762 16718 16763
subst 16725 16727 16669 16759 16764
+ 16304 16426
+ 9274 16766
+ 16662 16429
+ 9294 16768
= 16769 16738
= 16768 1
+ 9802 112
+ 16303 16772
+ 1 16773
+ 6237 16774
+ 7193 127
+ 10510 16776
+ 5 16777
+ 6239 16778
= 16779 1
+ 6237 16773
+ 1 16781
+ 6239 16777
+ 5 16783
= 16784 8
= 16783 1
+ 6237 16772
+ 16303 16787
+ 6239 16776
+ 10510 16789
= 16790 16335
+ 6239 16342
+ 7193 16351
= 16792 16793
+ 8742 8
+ 5 8758
= 16795 16796
all 16797
spec 34 6237 2156
spec 16798 9802 16799
spec 16794 112 16800
refl 16788
law 16802
subst 16791 16787 16717 16801 16803
+ 6239 16335
+ 10510 16351
= 16805 16806
spec 16798 16303 16799
spec 16807 16772 16808
subst 16786 16788 16718 16804 16809
refl 16782
law 16811
subst 16785 16781 16718 16810 16812
+ 6239 8
+ 5 16351
= 16814 16815
spec 16798 1 16799
spec 16816 16773 16817
subst 16780 16782 16719 16813 16818
+ 112 16426
+ 6237 16820
+ 127 16429
+ 6239 16822
= 16823 16351
= 16822 1
+ 112 16425
+ 1 16826
+ 127 16428
+ 5 16828
= 16829 8
= 16828 1
+ 112 9802
+ 16303 16832
+ 127 7193
+ 10510 16834
= 16835 16335
= 128 11413
spec 15 112 2156
spec 16837 9802 16838
refl 16833
law 16840
subst 16836 16832 16772 16839 16841
+ 127 16335
+ 10510 128
= 16843 16844
+ 248 8
+ 5 2904
= 16846 16847
all 16848
spec 34 112 2156
spec 16849 16303 16850
spec 16845 9802 16851
subst 16831 16833 16773 16842 16852
refl 16827
law 16854
subst 16830 16826 16773 16853 16855
+ 5 128
= 8786 16857
spec 16849 1 16850
spec 16858 16425 16859
subst 16825 16827 16774 16856 16860
refl 16821
law 16862
subst 16824 16820 16774 16861 16863
+ 16662 1
+ 6239 128
= 16865 16866
+ 8742 5
+ 16868 1
= 16869 16795
all 16870
spec 23 6237 2156
spec 16871 112 16872
spec 16867 16426 16873
subst 16771 16821 16775 16864 16874
subst 16771 16775 16719 16819 16875
refl 16767
law 16877
subst 16770 16766 16719 16876 16878
+ 16663 1
+ 9294 16865
= 16880 16881
spec 16358 16304 16359
spec 16882 16426 16883
subst 16716 16767 16720 16879 16884
subst 16716 16720 16669 16765 16885
refl 16712
law 16887
subst 16715 16711 16669 16886 16888
+ 16664 1
+ 17 16880
= 16890 16891
spec 16370 16305 16371
spec 16892 16426 16893
subst 16666 16712 16670 16889 16894
subst 16666 16670 16309 16710 16895
+ 16306 15139
+ 16664 16295
= 16898 16890
= 16295 1
* 16418 1
* 16422 5
= 16902 1
* 16417 1
+ 55 16904
* 16421 5
+ 252 16906
= 16907 1
+ 1 16904
+ 5 16906
= 16910 8
= 16906 1
* 9273 1
+ 16913 9810
* 9265 5
+ 16915 7201
= 16916 1
+ 16303 9810
+ 10510 7201
= 16919 16335
refl 16918
law 16921
subst 16920 9810 9802 9815 16922
= 16916 10474
= 16915 1
* 127 9802
* 248 7193
= 16927 1
* 9851 248
* 6237 1
* 5 9810
= 16930 16931
spec 85 127 9807
spec 16932 248 16933
* 9773 248
* 6250 389
= 16936 6230
= 9810 9802
spec 66 127 2156
spec 16938 1 16939
refl 16935
law 16941
subst 16937 9773 9851 16940 16942
= 1 16936
spec 10189 1 10190
spec 9757 248 16945
subst 16944 16935 16926 16946 16942
subst 16928 16935 16929 16943 16947
subst 16928 16929 16303 16934 16948
* 127 9810
* 248 7201
= 16951 9810
refl 16950
law 16953
subst 16952 9810 9802 9815 16954
spec 10684 1 10685
subst 16925 16950 16926 16955 16956
subst 16925 16926 16303 16949 16957
refl 16914
law 16959
subst 16924 16913 16303 16958 16960
subst 16917 16918 16425 16923 16961
* 16421 1
+ 10682 6203
= 16963 16964
* 16568 1
+ 10708 59
= 16966 16967
all 16968
spec 80 9273 2156
spec 16969 248 16970
spec 16965 1 16971
subst 16912 16914 16425 16962 16972
refl 16909
law 16974
subst 16911 16904 16425 16973 16975
+ 1 16906
= 16907 16977
refl 16905
law 16979
subst 16978 55 1 10476 16980
subst 16908 16909 16426 16976 16981
* 16422 1
+ 55 16963
= 16983 16984
spec 8713 16417 8714
spec 16985 1 16986
subst 16903 16905 16426 16982 16987
= 16295 64
subst 16989 14555 16418 16645 16298
subst 16900 16901 16426 16988 16990
refl 16897
law 16992
subst 16899 15139 16426 16991 16993
+ 1 16295
= 16301 16995
= 16292 1
= 16292 11413
= 16291 1
= 16291 70
refl 16288
law 17001
subst 17000 14555 16418 16645 17002
subst 16999 16452 16313 16492 17003
refl 16289
law 17005
subst 16998 16288 16313 17004 17006
subst 16997 16338 16306 16374 17007
+ 16289 15139
refl 17009
law 17010
subst 16996 16289 16306 17008 17011
subst 16302 16897 16661 16994 17012
subst 16302 16661 16309 16896 17013
subst 16302 16309 16282 16660 17014
subst 16294 15139 17 16300 17015
subst 16287 16289 389 16290 17016
mp 16283 16284 17017
intro 17018
mp 16280 2156 17019
intro 17020
gen 17021
mp 16275 2156 17022
intro 17023
dne 17024
mp 16272 2156 17025
intro 17026
gen 17027
mp 698 16267 17028
intro 17029
dne 17030
mp 712 16261 17031
intro 17032
intro 17033
intro 17034
gen 17035
gen 17036
gen 17037
gen 17038
gen 17039
mp 722 16254 17040
intro 17041
+ 11113 17
* 893 17043
+ 112 17044
= 17045 1
* 1 6222
* 112 112
* 17 17048
* 1 17049
+ 17 6222
+ 5 17051
+ 17050 17052
+ 17047 17053
+ 9261 17054
+ 64 17055
* 5 17043
+ 17057 112
* 17058 349
+ 17059 17
= 1 17060
= 17060 1
+ 17050 17051
+ 17047 17063
+ 9261 17064
+ 64 17065
+ 17066 5
* 112 127
* 5 17068
* 127 127
* 112 17070
* 5 17071
+ 112 17068
+ 17072 17073
+ 17069 17074
+ 9307 17075
+ 6220 17076
+ 17077 17
= 17078 1
+ 17065 5
+ 64 17080
+ 17076 17
+ 6220 17082
= 17083 10026
= 17082 1
+ 17064 5
+ 9261 17086
+ 17075 17
+ 9307 17088
= 17089 9336
= 17088 1
+ 17063 5
+ 17047 17092
+ 17074 17
+ 17069 17094
+ 17069 1
= 17095 17096
= 17094 1
+ 17051 5
+ 17050 17099
+ 17073 17
+ 17072 17101
+ 17072 1
= 17102 17103
= 17101 1
+ 5 6222
+ 17 17106
+ 112 25
+ 17 113
= 17108 17109
all 16858
spec 34 17 2156
spec 17111 5 17112
spec 17110 6222 17113
+ 17 10004
+ 17068 17
+ 112 17116
= 17117 113
+ 17068 1
+ 1 17068
= 17119 17120
spec 15 6222 2156
spec 17121 5 17122
refl 17115
law 17124
subst 17118 10004 17106 17123 17125
+ 17073 1
+ 112 17119
= 17127 17128
spec 8788 6222 8789
spec 17129 5 17130
subst 17105 17115 17107 17126 17131
subst 17105 17107 17052 17114 17132
refl 17100
law 17134
subst 17104 17099 17052 17133 17135
+ 17074 1
+ 17072 17127
= 17137 17138
* 248 248
* 127 17140
* 17 17141
+ 17142 5
+ 17143 1
+ 17142 8
= 17144 17145
all 17146
spec 23 17050 2156
spec 17147 17051 17148
spec 17139 5 17149
subst 17098 17100 17053 17136 17150
refl 17093
law 17152
subst 17097 17092 17053 17151 17153
+ 17075 1
+ 17069 17137
= 17155 17156
* 17 9273
+ 17158 5
+ 17159 1
+ 17158 8
= 17160 17161
all 17162
spec 23 17047 2156
spec 17163 17063 17164
spec 17157 5 17165
subst 17091 17093 17054 17154 17166
refl 17087
law 17168
subst 17090 17086 17054 17167 17169
+ 17076 1
+ 9307 17155
= 17171 17172
spec 9712 17064 9713
spec 17173 5 17174
subst 17085 17087 17055 17170 17175
refl 17081
law 17177
subst 17084 17080 17055 17176 17178
+ 17077 1
+ 6220 17171
= 17180 17181
spec 10939 17065 10940
spec 17182 5 17183
subst 17079 17081 17056 17179 17184
= 17060 42
= 17059 1
+ 17047 17
+ 64 17188
+ 51 112
* 17189 17190
+ 17069 112
+ 6220 17192
* 17193 16597
= 17194 1
+ 64 9261
+ 17196 17064
+ 6220 9307
+ 17198 1
+ 6220 9336
= 17199 17200
spec 10939 9261 10940
spec 17201 17064 17202
* 64 17190
* 17188 17190
+ 17204 17205
* 6220 16597
* 17192 16597
+ 17207 17208
= 17209 1
+ 17196 17205
+ 17198 17208
= 17212 17199
= 17208 1
+ 17047 17050
+ 17215 17051
+ 17069 17072
+ 17217 1
+ 17069 17103
= 17218 17219
spec 17163 17050 17164
spec 17220 17051 17221
* 17047 17190
* 17 17190
+ 17223 17224
* 17069 16597
* 112 16597
+ 17226 17227
= 17228 1
+ 17215 17224
+ 17217 17227
= 17231 17218
= 17227 1
+ 16464 6222
* 112 51
+ 17235 17068
= 17236 17120
spec 53 17 2156
refl 17234
law 17239
subst 17237 16464 17 17238 17240
* 112 470
+ 17235 492
= 17242 17243
* 127 8
* 127 5
+ 17246 9773
= 17245 17247
all 17248
spec 74 17 2156
spec 17249 51 17250
spec 17244 112 17251
subst 17233 17234 17051 17241 17252
refl 17230
law 17254
subst 17232 17224 17051 17253 17255
+ 1 17227
= 17228 17257
= 17226 1
* 17047 51
* 17047 112
+ 17260 17261
* 17069 51
* 17069 127
+ 17263 17264
= 17265 1
+ 17047 17261
+ 17069 17264
= 17268 17096
= 17264 1
* 6222 112
* 1 17271
* 17068 127
* 5 17273
= 17274 59
* 17068 1
* 112 9773
= 17276 17277
* 17246 1
* 127 59
= 17279 17280
all 17281
spec 86 17 2156
spec 17282 112 17283
spec 17278 112 17284
refl 17272
law 17286
subst 17275 17271 17049 17285 17287
* 17069 1
* 5 17276
= 17289 17290
spec 85 6222 9807
spec 17291 112 17292
subst 17270 17272 17050 17288 17293
refl 17267
law 17295
subst 17269 17261 17050 17294 17296
+ 1 17264
= 17265 17298
spec 53 17047 2156
refl 17262
law 17301
subst 17299 17260 17047 17300 17302
subst 17266 17267 17215 17297 17303
* 17069 470
+ 17263 17289
= 17305 17306
* 17158 8
* 17158 5
* 17158 1
+ 17309 17310
= 17308 17311
all 17312
spec 74 17047 2156
spec 17313 51 17314
spec 17307 112 17315
subst 17259 17262 17215 17304 17316
refl 17225
law 17318
subst 17258 17223 17215 17317 17319
subst 17229 17230 17216 17256 17320
* 17192 1
+ 17289 492
= 17322 17323
* 17159 1
+ 17310 59
= 17325 17326
all 17327
spec 80 17047 2156
spec 17328 17 17329
spec 17324 17190 17330
subst 17214 17225 17216 17321 17331
subst 17214 17216 17064 17222 17332
refl 17211
law 17334
subst 17213 17205 17064 17333 17335
+ 1 17208
= 17209 17337
= 17207 1
* 64 51
+ 17340 9951
* 6220 51
+ 17342 9954
= 17343 1
+ 64 9951
+ 6220 9954
= 17346 10026
refl 17345
law 17348
subst 17347 9951 9261 9996 17349
+ 1 9954
= 17343 17351
spec 53 64 2156
refl 17341
law 17354
subst 17352 17340 64 17353 17355
subst 17344 17345 17196 17350 17356
* 6220 470
+ 17342 9992
= 17358 17359
spec 10899 51 10900
spec 17360 112 17361
subst 17339 17341 17196 17357 17362
refl 17206
law 17364
subst 17338 17204 17196 17363 17365
subst 17210 17211 17197 17336 17366
* 17193 1
+ 9992 17322
= 17368 17369
spec 10008 17188 10009
spec 17370 17190 17371
subst 17195 17206 17197 17367 17372
subst 17195 17197 17066 17203 17373
* 17189 387
* 17193 349
= 17376 17368
= 349 1
+ 112 51
spec 16837 51 16838
= 1 16619
= 16619 1
s 5809
= 16623 193
add0 112
law 17385
refl 17383
law 17387
subst 17384 5809 112 17386 17388
addS 112 0
law 17390
subst 17382 17383 387 17389 17391
refl 17379
law 17393
subst 17381 17379 387 17392 17394
subst 17378 17379 17190 17380 17395
refl 17375
law 17397
subst 17377 387 17190 17396 17398
* 1 349
= 17059 17400
= 17058 1
+ 64 17047
+ 17403 17
+ 6220 17069
+ 17405 1
+ 6220 17096
= 17406 17407
spec 10939 17047 10940
spec 17408 17 17409
= 17058 14264
= 17057 1
* 1 17106
* 5 25
+ 6220 59
= 17414 17415
spec 73 5 16510
spec 17416 6222 17417
= 17057 59
= 17043 1
= 17043 42
= 9773 9851
spec 66 112 2156
spec 17422 17 17423
refl 678
law 17425
subst 17421 586 6222 17424 17426
subst 17420 10004 17106 17123 17427
refl 681
law 17429
subst 17419 678 17106 17428 17430
subst 17412 17413 17403 17418 17431
refl 682
law 17433
subst 17411 681 17403 17432 17434
subst 17402 17404 17189 17410 17435
refl 683
law 17437
subst 17401 682 17189 17436 17438
subst 17187 17375 17191 17399 17439
subst 17187 17191 17066 17374 17440
refl 684
law 17442
subst 17186 683 17066 17441 17443
subst 17062 17067 17056 17185 17444
subst 17061 684 17056 17445 17443
+ 17050 17106
+ 17047 17447
+ 9261 17448
+ 64 17449
+ 17 17450
+ 17 17068
+ 17072 17452
+ 17069 17453
+ 9307 17454
+ 6220 17455
+ 112 17456
= 17457 1
+ 17 17449
+ 64 17459
+ 112 17455
+ 6220 17461
= 17462 10026
= 17461 1
+ 17 17448
+ 9261 17465
+ 112 17454
+ 9307 17467
= 17468 9336
= 17467 1
+ 17 17447
+ 17047 17471
+ 112 17453
+ 17069 17473
= 17474 17096
= 17473 1
+ 17050 17107
+ 112 17452
+ 17072 17478
= 17479 17103
refl 17477
law 17481
subst 17480 17107 17052 17114 17482
+ 112 17103
+ 17072 113
= 17484 17485
spec 17111 17050 17112
spec 17486 17106 17487
subst 17476 17477 17053 17483 17488
refl 17472
law 17490
subst 17475 17471 17053 17489 17491
+ 112 17096
+ 17069 113
= 17493 17494
spec 17111 17047 17112
spec 17495 17447 17496
subst 17470 17472 17054 17492 17497
refl 17466
law 17499
subst 17469 17465 17054 17498 17500
+ 112 9336
+ 9307 113
= 17502 17503
spec 17111 9261 17112
spec 17504 17448 17505
subst 17464 17466 17055 17501 17506
refl 17460
law 17508
subst 17463 17459 17055 17507 17509
+ 112 10026
+ 6220 113
= 17511 17512
spec 17111 64 17112
spec 17513 17449 17514
subst 17458 17460 17056 17510 17515
= 17045 113
= 17044 1
+ 1 6254
+ 51 17519
* 17520 17106
+ 5 9271
+ 51 17522
* 17523 17452
= 17524 1
+ 9261 17215
+ 64 17526
+ 17106 17527
+ 9307 17217
+ 6220 17529
+ 17452 17530
= 17531 1
+ 17050 6222
+ 17047 17533
+ 9261 17534
+ 64 17535
+ 5 17536
+ 17072 17068
+ 17069 17538
+ 9307 17539
+ 6220 17540
+ 17 17541
= 17542 1
+ 5 17535
+ 64 17544
+ 17 17540
+ 6220 17546
= 17547 10026
= 17546 1
+ 5 17534
+ 9261 17550
+ 17 17539
+ 9307 17552
= 17553 9336
= 17552 1
+ 5 17533
+ 17047 17556
+ 17 17538
+ 17069 17558
= 17559 17096
+ 17 17103
+ 17072 25
= 17561 17562
spec 16692 17050 16693
spec 17563 6222 17564
refl 17557
law 17566
subst 17560 17556 17447 17565 17567
+ 17 17096
+ 17069 25
= 17569 17570
spec 16692 17047 16693
spec 17571 17533 17572
subst 17555 17557 17448 17568 17573
refl 17551
law 17575
subst 17554 17550 17448 17574 17576
+ 17 9336
+ 9307 25
= 17578 17579
spec 16692 9261 16693
spec 17580 17534 17581
subst 17549 17551 17449 17577 17582
refl 17545
law 17584
subst 17548 17544 17449 17583 17585
+ 17 10026
+ 6220 25
= 17587 17588
spec 16692 64 16693
spec 17589 17535 17590
subst 17543 17545 17450 17586 17591
+ 6222 17527
+ 5 17593
+ 17068 17530
+ 17 17595
= 17596 25
= 17595 1
+ 6222 17526
+ 64 17599
+ 17068 17529
+ 6220 17601
= 17602 10026
= 17601 1
+ 6222 17215
+ 9261 17605
+ 17068 17217
+ 9307 17607
= 17608 9336
= 17607 1
+ 6222 17050
+ 17047 17611
+ 17068 17072
+ 17069 17613
= 17614 17096
spec 17121 17050 17122
refl 17612
law 17617
subst 17615 17611 17533 17616 17618
+ 17068 17096
+ 17069 17119
= 17620 17621
+ 9273 8
+ 9273 1
+ 5 17624
= 17623 17625
all 17626
spec 34 6222 2156
spec 17627 17047 17628
spec 17622 17050 17629
subst 17610 17612 17534 17619 17630
refl 17606
law 17632
subst 17609 17605 17534 17631 17633
+ 17068 9336
+ 9307 17119
= 17635 17636
spec 17627 9261 17628
spec 17637 17215 17638
subst 17604 17606 17535 17634 17639
refl 17600
law 17641
subst 17603 17599 17535 17640 17642
+ 17068 10026
+ 6220 17119
= 17644 17645
spec 17627 64 17628
spec 17646 17526 17647
subst 17598 17600 17536 17643 17648
refl 17594
law 17650
subst 17597 17593 17536 17649 17651
+ 17452 1
+ 17 17119
= 17653 17654
spec 16370 6222 16371
spec 17655 17527 17656
subst 17532 17594 17537 17652 17657
subst 17532 17537 17450 17592 17658
* 51 17106
* 17519 17106
+ 17660 17661
* 51 17452
* 17522 17452
+ 17663 17664
= 17665 1
+ 17106 17661
+ 17452 17664
= 17668 17653
= 17664 1
+ 9261 17050
+ 17403 17671
+ 9307 17072
+ 17405 17673
= 17674 1
+ 17047 17671
+ 64 17676
+ 17069 17673
+ 6220 17678
= 17679 10026
+ 17069 9336
+ 9307 17096
= 17681 17682
+ 17158 1
+ 5 17684
= 17161 17685
all 17686
spec 34 17047 2156
spec 17687 9261 17688
spec 17683 17050 17689
refl 17677
law 17691
subst 17680 17676 17526 17690 17692
spec 17408 17671 17409
subst 17675 17677 17527 17693 17694
* 6254 17106
+ 17413 17696
* 5 17452
* 9271 17452
+ 17698 17699
= 17700 1
+ 17403 17696
+ 17405 17699
= 17703 17406
= 17699 1
* 6254 5
* 6254 6222
+ 17706 17707
* 9271 17
* 9271 17068
+ 17709 17710
= 17711 1
+ 9261 17707
+ 9307 17710
= 17714 9336
= 17710 1
* 112 6222
* 1 17717
* 127 17068
* 5 17719
= 17720 59
= 17719 1
* 586 112
* 11113 127
= 17724 9851
refl 17723
law 17726
subst 17725 586 6222 17424 17727
= 1 17724
* 11113 1
* 127 492
= 17730 17731
spec 9758 17 9759
spec 17732 112 17733
subst 17729 17723 17717 17734 17727
subst 17722 17723 17271 17728 17735
subst 17722 17271 17049 17285 17736
refl 17718
law 17738
subst 17721 17717 17049 17737 17739
* 9271 1
* 5 9773
= 17741 17742
spec 85 112 9807
spec 17743 6222 17744
subst 17716 17718 17050 17740 17745
refl 17713
law 17747
subst 17715 17707 17050 17746 17748
+ 1 17710
= 17711 17750
= 17709 1
* 1 148
* 5 146
= 17754 59
spec 17422 5 17423
refl 17753
law 17757
subst 17755 148 9260 17756 17758
spec 17743 5 17744
subst 17752 17753 9261 17759 17760
refl 17708
law 17762
subst 17751 17706 9261 17761 17763
subst 17712 17713 17671 17749 17764
* 9271 25
+ 17709 17741
= 17766 17767
* 6215 8
* 6215 5
* 6215 1
+ 17770 17771
= 17769 17772
all 17773
spec 74 6254 2156
spec 17774 5 17775
spec 17768 6222 17776
subst 17705 17708 17671 17765 17777
refl 17702
law 17779
subst 17704 17696 17671 17778 17780
+ 1 17699
= 17700 17782
refl 17697
law 17784
subst 17783 17413 17403 17418 17785
subst 17701 17702 17672 17781 17786
* 17522 1
+ 59 17741
= 17788 17789
spec 79 6254 16535
spec 17790 17106 17791
subst 17670 17697 17672 17787 17792
subst 17670 17672 17527 17695 17793
refl 17667
law 17795
subst 17669 17661 17527 17794 17796
+ 1 17664
= 17665 17798
= 17663 1
* 51 6222
+ 252 17801
* 51 17068
+ 8649 17803
= 17804 1
+ 5 17801
+ 17 17803
= 17807 25
spec 56 6222 2156
refl 17806
law 17810
subst 17808 17801 6222 17809 17811
+ 1 17803
= 17804 17813
refl 17802
law 17815
subst 17814 252 5 10095 17816
subst 17805 17806 17106 17812 17817
* 51 25
+ 8649 55
= 17819 17820
spec 9928 5 9929
spec 17821 6222 17822
subst 17800 17802 17106 17818 17823
refl 17662
law 17825
subst 17799 17660 17106 17824 17826
subst 17666 17667 17528 17797 17827
* 17523 1
+ 55 17788
= 17829 17830
spec 8713 17519 8714
spec 17831 17106 17832
subst 17525 17662 17528 17828 17833
subst 17525 17528 17450 17659 17834
* 17520 678
* 17523 17043
= 17837 17829
refl 17836
law 17839
subst 17838 678 17106 17428 17840
* 1 17043
= 17044 17842
= 893 1
+ 17519 51
+ 17522 51
= 17846 1
+ 51 6254
+ 1 17848
+ 5 470
= 17850 8352
spec 34 1 2156
spec 33 51 17852
spec 17851 6254 17853
+ 6254 51
+ 1 17855
+ 9271 51
+ 5 17857
= 17858 8
+ 9271 1
+ 1 9271
= 17860 17861
spec 15 6254 2156
spec 17862 51 17863
refl 17856
law 17865
subst 17859 17855 17848 17864 17866
+ 17522 1
+ 5 17860
= 17868 17869
spec 22 6254 16411
spec 17870 51 17871
subst 17847 17856 17849 17867 17872
subst 17847 17849 17520 17854 17873
s 17519
= 1 17846
+ 17519 0
s 17877
+ 17522 0
s 17879
= 17880 193
add0 17519
law 17882
refl 17878
law 17884
subst 17881 17877 17519 17883 17885
addS 17519 0
law 17887
subst 17847 17878 17875 17886 17888
refl 17845
law 17890
subst 17876 17845 17875 17889 17891
= 893 193
* 17190 1
* 16597 5
= 17895 1
+ 55 492
+ 252 17246
= 17898 1
+ 1 492
+ 5 17246
= 17901 8
spec 17422 1 17423
refl 17900
law 17904
subst 17902 492 6254 17903 17905
+ 1 17246
= 17898 17907
refl 17897
law 17909
subst 17908 55 1 10476 17910
subst 17899 17900 17519 17906 17911
* 16597 1
+ 55 9773
= 17913 17914
spec 8713 112 8714
spec 17915 1 17916
subst 17896 17897 17519 17912 17917
= 796 64
refl 541
law 17920
subst 17919 387 17190 17396 17921
subst 3596 17894 17519 17918 17922
refl 677
law 17924
subst 17893 541 17519 17923 17925
subst 17844 17875 17845 17892 17926
subst 17844 17845 17520 17874 17927
refl 679
law 17929
subst 17843 677 17520 17928 17930
subst 17518 17836 17521 17841 17931
subst 17518 17521 17450 17835 17932
refl 680
law 17934
subst 17517 679 17450 17933 17935
subst 17046 17451 17056 17516 17936
subst 17046 17056 684 17446 17937
gen 17938
gen 17939
gen 17940
gen 17941
mp 689 17042 17942
intro 17943
imp 656 15852
all 17945
imp 17946 89
all 17947
imp 17948 89
imp 204 17949
all 17950
spec 17950 1 2156
spec 92 1 2156
mp 92 17952 17953
intro 17954
imp 540 15852
all 17956
imp 17957 89
all 17958
imp 17959 89
imp 612 17960
imp 17950 17961
all 17962
imp 1240 667
all 17964
imp 17965 89
all 17966
imp 17967 89
imp 97 17968
ind 17950
* 6 112
s 17971
* 17972 1
* 273 0
s 17974
= 17973 17975
imp 17976 89
all 17977
imp 17978 89
imp 1240 17979
all 17980
spec 17966 0 2156
spec 181 1 2156
imp 97 186
imp 454 17984
imp 108 11975
imp 1741 17986
all 17987
spec 125 193 2156
spec 17988 0 17989
spec 17985 1 17990
mp 1240 17991 2156
mp 97 17992 4073
mp 180 17983 17993
intro 17994
dne 17995
intro 17996
gen 17997
mp 17981 17982 17998
intro 17999
intro 18000
mp 17969 17970 18001
spec 15098 5 15099
mp 102 18003 15101
mp 612 18004 2156
mp 204 2156 18005
* 14590 17
s 18007
= 15862 18008
imp 18009 89
all 18010
imp 18011 89
imp 5593 18012
all 18013
imp 18014 89
all 18015
imp 18016 89
* 617 5
= 18018 16049
imp 18019 89
all 18020
imp 18021 89
imp 18022 89
all 18023
* 746 5
= 18025 16060
imp 18026 89
all 18027
imp 18028 89
imp 18029 89
all 18030
imp 18031 89
imp 5550 18032
imp 5382 18033
imp 14588 18034
imp 14581 18035
imp 14149 14638
imp 483 18037
all 18038
* 912 5
s 16085
= 18040 18041
imp 18042 89
all 18043
imp 18044 89
imp 18045 89
all 18046
imp 18047 89
imp 612 18048
imp 2340 18049
imp 18039 18050
imp 14634 18051
all 18052
= 470 351
imp 18054 89
all 18055
imp 18056 89
= 59 312
imp 18058 89
all 18059
imp 18060 89
imp 601 18061
imp 483 18062
all 18063
* 944 5
* 13873 1
s 18066
= 18065 18067
imp 18068 89
all 18069
imp 18070 89
imp 18071 89
all 18072
imp 18073 89
imp 612 18074
imp 234 18075
imp 18064 18076
imp 18057 18077
all 18078
all 18079
spec 633 112 2156
spec 18080 17 18081
spec 18053 17 18082
spec 18036 5 18083
mp 597 18084 2156
mp 608 18085 2156
spec 92 17 2156
mp 5326 18086 18087
mp 965 18088 2156
= 7 310
imp 18090 89
all 18091
imp 18092 89
* 16190 17
s 18094
= 16222 18095
imp 18096 89
all 18097
imp 18098 89
imp 18093 18099
all 18100
imp 18101 89
all 18102
imp 18103 89
= 7 390
imp 18105 89
all 18106
imp 18107 89
* 14851 1
* 14882 17
s 18110
= 18109 18111
imp 18112 89
all 18113
imp 18114 89
imp 18108 18115
all 18116
imp 18117 89
all 18118
imp 18119 89
* 127 18095
+ 18121 17
* 16190 18122
s 18123
= 16222 18124
imp 18125 89
all 18126
imp 18127 89
imp 18093 18128
all 18129
* 17 16049
+ 18131 1
spec 18118 18132 2156
* 944 1
= 18134 5
imp 18135 89
all 18136
imp 18137 89
s 16295
* 15911 18139
* 112 18139
+ 18141 5
* 14590 18142
s 18143
= 1 18124
* 16190 1
s 18146
* 127 18147
+ 18148 1
* 16190 18149
s 18150
* 16192 18147
= 18151 18152
* 14882 1
s 18154
* 5 18155
+ 18156 1
* 14882 18157
s 18158
* 14882 5
s 18160
* 18161 18155
= 18159 18162
all 18163
spec 644 14590 2156
spec 18164 112 18165
spec 18153 5 18166
refl 18144
law 18168
subst 18145 18144 18140 18167 18169
imp 4295 89
* 16192 18095
= 16222 18172
imp 18173 89
all 18174
imp 18175 89
* 14882 248
s 18177
= 18134 18178
imp 18179 89
all 18180
imp 18181 89
* 18178 5
= 18134 18183
imp 18184 89
all 18185
imp 18186 89
imp 18182 18187
= 16142 17
imp 18189 89
all 18190
imp 18191 89
= 16142 69
imp 18193 89
all 18194
imp 18195 89
imp 18192 18196
all 18197
* 193 389
s 18199
spec 503 18200 2156
spec 18198 15911 18201
spec 18188 18139 18202
= 7 248
imp 18204 89
all 18205
imp 18206 89
= 18109 18178
imp 18208 89
all 18209
imp 18210 89
imp 16219 18211
spec 18212 1 2156
spec 209 127 15799
spec 506 1 2156
spec 505 127 18215
mp 18093 18216 2156
mp 4802 18214 18217
mp 18171 18218 2156
mp 18207 18213 18219
mp 16226 18203 18220
mp 18176 2156 18221
intro 18222
* 14882 112
s 18224
* 18178 18225
= 18109 18226
imp 18227 89
all 18228
imp 18229 89
subst 4109 1 127 2156 4111
* 390 312
s 18232
* 18233 1
= 18234 5
imp 18235 89
all 18236
imp 18237 89
* 18139 15911
= 1 18172
* 16192 1
* 1 16192
= 18241 18242
spec 66 15911 2156
spec 18243 18139 18244
refl 18140
law 18246
subst 18240 18140 18239 18245 18247
* 13843 1
= 18249 18095
imp 18250 89
all 18251
imp 18252 89
= 18234 18225
imp 18254 89
all 18255
imp 18256 89
* 18225 5
= 18234 18258
imp 18259 89
all 18260
imp 18261 89
imp 18257 18262
* 352 341
s 18264
* 18265 1
= 18266 17
imp 18267 89
all 18268
imp 18269 89
= 18266 69
imp 18271 89
all 18272
imp 18273 89
imp 18270 18274
all 18275
spec 503 13814 2156
spec 18276 18139 18277
spec 18263 15911 18278
* 13814 17
= 18280 18139
spec 18251 17 2156
mp 18281 18282 2156
intro 18283
mp 18253 18279 18284
subst 18238 18239 18140 18248 18285
subst 18230 127 1 18231 18286
mp 18176 2156 18287
intro 18288
mp 18171 18223 18289
intro 18290
dne 18291
subst 18138 18140 18144 18170 18292
intro 18293
gen 18294
mp 18130 18133 18295
intro 18296
mp 18120 2156 18297
intro 18298
gen 18299
mp 18021 2156 18300
intro 18301
dne 18302
mp 18104 2156 18303
intro 18304
gen 18305
mp 18024 18089 18306
intro 18307
dne 18308
mp 18017 2156 18309
intro 18310
gen 18311
mp 17948 18006 18312
intro 18313
dne 18314
intro 18315
intro 18316
gen 18317
mp 17963 18002 18318
mp 17951 17955 18319
intro 18320
intro 18321
gen 18322
gen 18323
mp 676 17944 18324
intro 18325
s 148
* 17 18327
+ 18328 5
* 112 18329
s 18330
= 18331 1
* 17 17
* 5 18333
* 1 18334
+ 10037 6220
+ 18335 18336
+ 51 18337
s 586
* 18339 18327
= 1 18340
= 18340 1
+ 51 6220
+ 51 10037
* 18343 18344
+ 51 6222
+ 51 9260
* 18346 18347
= 18348 1
+ 18335 6220
+ 18344 18350
* 5 17049
+ 18352 6222
+ 18347 18353
= 18354 1
+ 10037 18350
+ 51 18356
+ 9260 18353
+ 51 18358
= 18359 470
+ 18352 1
+ 9260 18361
+ 9260 1
+ 18352 18363
= 18362 18364
+ 9306 8
+ 9306 1
+ 5 18367
= 18366 18368
all 18369
spec 34 10037 2156
spec 18370 18335 18371
spec 18365 6220 18372
refl 18357
law 18374
subst 18360 18356 18337 18373 18375
+ 18347 1
+ 51 18363
= 18377 18378
spec 8354 10037 8355
spec 18379 18350 18380
subst 18355 18357 18338 18376 18381
* 51 18344
* 6220 18344
+ 18383 18384
* 51 18347
* 6222 18347
+ 18386 18387
= 18388 1
+ 18344 18384
+ 18347 18387
= 18391 18377
= 18387 1
+ 6220 18335
+ 6222 1
+ 1 6222
= 18395 18396
spec 15 6220 2156
spec 18397 18335 18398
* 6220 10037
+ 17342 18400
* 6222 51
* 6222 9260
+ 18402 18403
= 18404 1
+ 6220 18400
+ 6222 18403
= 18407 18395
= 18403 1
* 1 18333
* 5 18410
* 5 17048
* 17 18412
= 18413 1
* 64 18333
spec 9994 18333 9995
* 59 18333
* 69 17048
* 1 17048
= 18418 18419
refl 18417
law 18421
subst 18420 59 64 10040 18422
= 1 18418
spec 84 18333 10045
subst 18424 18417 18411 18425 18422
subst 18414 18417 18415 18423 18426
subst 18414 18415 18335 18416 18427
* 17 10037
* 5 18429
* 112 9260
* 17 18431
= 18432 70
= 18431 1
* 10037 17
* 9260 1
* 5 492
= 18436 18437
spec 85 17 9807
spec 18438 17 18439
* 70 17
* 148 112
= 18442 6254
spec 6277 1 6278
refl 18441
law 18445
subst 18443 70 10037 18444 18446
= 1 18442
spec 17282 1 17283
spec 6245 17 18449
subst 18448 18441 18429 18450 18446
subst 18434 18441 18435 18447 18451
subst 18434 18435 18410 18440 18452
refl 18430
law 18454
subst 18433 18429 18410 18453 18455
spec 6288 10037 6289
subst 18409 18430 18411 18456 18457
subst 18409 18411 18335 18428 18458
refl 18406
law 18460
subst 18408 18400 18335 18459 18461
+ 1 18403
= 18404 18463
spec 53 6220 2156
refl 18401
law 18466
subst 18464 17342 6220 18465 18467
subst 18405 18406 18394 18462 18468
* 6222 470
+ 18402 6286
= 18470 18471
* 17068 8
* 17068 5
+ 18474 17276
= 18473 18475
all 18476
spec 74 6220 2156
spec 18477 51 18478
spec 18472 10037 18479
subst 18393 18401 18394 18469 18480
subst 18393 18394 18350 18399 18481
refl 18390
law 18483
subst 18392 18384 18350 18482 18484
+ 1 18387
= 18388 18486
= 18386 1
* 51 51
* 51 10037
+ 18489 18490
* 51 9260
+ 18489 18492
= 18493 1
+ 51 18490
+ 51 18492
= 18496 470
spec 56 10037 2156
refl 18495
law 18499
subst 18497 18490 10037 18498 18500
+ 1 18492
= 18493 18502
spec 56 51 2156
refl 18491
law 18505
subst 18503 18489 51 18504 18506
subst 18494 18495 18344 18501 18507
* 51 470
+ 18489 55
= 18509 18510
spec 9928 51 9929
spec 18511 10037 18512
subst 18488 18491 18344 18508 18513
refl 18385
law 18515
subst 18487 18383 18344 18514 18516
subst 18389 18390 18351 18485 18517
* 18346 1
+ 55 6286
= 18519 18520
spec 8713 6220 8714
spec 18521 18344 18522
subst 18349 18385 18351 18518 18523
subst 18349 18351 18338 18382 18524
* 18343 635
* 18346 18327
= 18527 18519
= 18327 1
+ 10037 51
+ 1 9260
= 18363 18531
spec 15 10037 2156
spec 18532 51 18533
s 10037
+ 9260 51
= 1 18536
= 18536 1
+ 10037 0
s 18539
+ 9260 0
s 18541
= 18542 193
add0 10037
law 18544
refl 18540
law 18546
subst 18543 18539 10037 18545 18547
addS 10037 0
law 18549
subst 18538 18540 18535 18548 18550
refl 18530
law 18552
subst 18537 18530 18535 18551 18553
= 18327 193
refl 635
law 18556
subst 18555 70 10037 18444 18557
subst 18529 18535 18530 18554 18558
subst 18529 18530 18344 18534 18559
refl 18526
law 18561
subst 18528 635 18344 18560 18562
* 1 18327
= 18340 18564
= 18339 1
+ 6220 51
spec 18397 51 18398
s 6220
+ 6222 51
= 1 18570
= 18570 1
+ 6220 0
s 18573
+ 6222 0
s 18575
= 18576 193
add0 6220
law 18578
refl 18574
law 18580
subst 18577 18573 6220 18579 18581
addS 6220 0
law 18583
subst 18572 18574 18569 18582 18584
refl 18567
law 18586
subst 18571 18567 18569 18585 18587
= 18339 193
refl 640
law 18590
subst 18589 69 6220 6279 18591
subst 18566 18569 18567 18588 18592
subst 18566 18567 18343 18568 18593
refl 641
law 18595
subst 18565 640 18343 18594 18596
subst 18342 18526 18345 18563 18597
subst 18342 18345 18338 18525 18598
subst 18341 641 18338 18599 18596
+ 18337 51
+ 9260 6222
+ 18352 18602
+ 18603 51
= 18604 1
+ 51 18336
+ 18335 18606
+ 18352 470
+ 51 18361
= 18608 18609
* 17 17071
+ 18611 8
+ 18611 1
+ 5 18613
= 18612 18614
all 18615
spec 34 18335 2156
spec 18616 51 18617
spec 18610 18336 18618
+ 18336 51
+ 18335 18620
+ 18602 51
+ 18352 18622
= 18623 18361
= 18622 1
+ 10037 18343
+ 9260 470
= 18627 18378
spec 18370 51 18371
spec 18628 6220 18629
+ 10037 18567
+ 9260 18570
= 18632 18363
refl 18631
law 18634
subst 18633 18567 18343 18568 18635
+ 18602 1
+ 9260 18395
= 18637 18638
+ 9306 5
+ 18640 1
= 18641 18366
all 18642
spec 23 10037 2156
spec 18643 6220 18644
spec 18639 51 18645
subst 18625 18631 18626 18636 18646
subst 18625 18626 18606 18630 18647
refl 18621
law 18649
subst 18624 18620 18606 18648 18650
+ 18603 1
+ 18352 18637
= 18652 18653
+ 18611 5
+ 18655 1
= 18656 18612
all 18657
spec 23 18335 2156
spec 18658 18336 18659
spec 18654 51 18660
subst 18605 18621 18607 18651 18661
subst 18605 18607 18338 18619 18662
s 18337
= 1 18604
+ 18337 0
s 18666
+ 18603 0
s 18668
= 18669 193
add0 18337
law 18671
refl 18667
law 18673
subst 18670 18666 18337 18672 18674
addS 18337 0
law 18676
subst 18605 18667 18664 18675 18677
refl 18601
law 18679
subst 18665 18601 18664 18678 18680
= 18331 193
= 18330 1
* 1 6220
+ 18684 5
+ 1 18685
* 17 18686
* 5 6222
+ 18688 17
+ 5 18689
* 112 18690
= 18691 1
* 17 18685
+ 70 18693
* 112 18689
+ 148 18695
= 18696 1
+ 10037 18693
+ 9260 18695
= 18699 18363
= 18695 1
* 17 18684
+ 18702 69
* 112 18688
+ 18704 586
= 18705 1
+ 18335 69
+ 18352 586
= 18708 18361
refl 18707
law 18710
subst 18709 69 6220 6279 18711
+ 1 586
= 18705 18713
= 18704 1
* 17 6220
* 1 18716
* 5 17717
= 18718 59
= 17717 1
* 6220 17
spec 6288 17 6289
* 69 17
= 17723 6254
refl 18723
law 18725
subst 18724 69 6220 6279 18726
= 1 17723
* 586 1
* 112 70
= 18729 18730
spec 17282 5 17283
spec 18731 17 18732
subst 18728 18723 18716 18733 18726
subst 18720 18723 18721 18727 18734
subst 18720 18721 18334 18722 18735
refl 18717
law 18737
subst 18719 18716 18334 18736 18738
* 10037 6220
spec 18438 6220 18439
* 70 6220
* 148 6222
= 18743 17047
refl 18742
law 18745
subst 18744 70 10037 18444 18746
= 1 18743
spec 6245 6220 18449
subst 18748 18742 18702 18749 18746
subst 18715 18742 18740 18747 18750
subst 18715 18740 18717 18741 18751
subst 18715 18717 18335 18739 18752
refl 18703
law 18754
subst 18714 18702 18335 18753 18755
subst 18706 18707 18350 18712 18756
+ 18688 1
* 112 18758
+ 18704 492
= 18759 18760
spec 17249 18684 17250
spec 18761 5 18762
subst 18701 18703 18350 18757 18763
refl 18698
law 18765
subst 18700 18693 18350 18764 18766
+ 1 18695
= 18696 18768
refl 18694
law 18770
subst 18769 70 10037 18444 18771
subst 18697 18698 18356 18767 18772
spec 17249 1 17250
spec 10457 18685 18774
subst 18692 18694 18356 18773 18775
subst 18692 18356 18337 18373 18776
= 18330 492
= 18329 1
+ 18685 1
+ 18689 5
= 18781 1
+ 18684 13
+ 18688 8
+ 5 18758
= 18784 18785
* 17 17068
+ 18787 8
+ 18787 1
+ 5 18789
= 18788 18790
all 18791
spec 34 18684 2156
spec 18792 1 18793
spec 18786 5 18794
+ 18684 8
+ 18688 18
= 18797 18758
refl 18796
law 18799
subst 18798 8 13 16650 18800
+ 18689 1
+ 18688 25
= 18802 18803
+ 18787 5
+ 18805 1
= 18806 18788
all 18807
spec 23 18684 2156
spec 18808 5 18809
spec 18804 1 18810
subst 18782 18796 18783 18801 18811
subst 18782 18783 18686 18795 18812
= 18329 13
= 18328 1
* 5 18344
* 17 18347
= 18817 1
+ 5 18684
spec 15825 18684 15826
* 5 10037
+ 6051 18821
* 17 9260
+ 16464 18823
= 18824 1
+ 5 18821
+ 17 18823
= 18827 25
= 18823 1
* 64 17
spec 9994 17 9995
* 59 17
* 69 112
= 18833 6254
refl 18832
law 18835
subst 18834 59 64 10040 18836
= 1 18833
spec 84 17 10045
subst 18838 18832 18821 18839 18836
subst 18829 18832 18830 18837 18840
subst 18829 18830 18684 18831 18841
refl 18826
law 18843
subst 18828 18821 18684 18842 18844
+ 1 18823
= 18824 18846
refl 18822
law 18848
subst 18847 6051 5 16482 18849
subst 18825 18826 18819 18845 18850
spec 16489 10037 16490
subst 18818 18822 18819 18851 18852
subst 18818 18819 18685 18820 18853
= 18328 70
refl 636
law 18856
subst 18855 635 18344 18560 18857
subst 18815 18816 18685 18854 18858
refl 637
law 18860
subst 18814 636 18685 18859 18861
subst 18779 18780 18686 18813 18862
refl 638
law 18864
subst 18778 637 18686 18863 18865
subst 18683 18687 18337 18777 18866
refl 639
law 18868
subst 18682 638 18337 18867 18869
subst 18332 18664 18601 18681 18870
subst 18332 18601 18338 18663 18871
subst 18332 18338 641 18600 18872
gen 18873
gen 18874
gen 18875
mp 645 18326 18876
intro 18877
* 13204 5
* 13814 1
s 18880
= 18879 18881
imp 18882 89
all 18883
imp 18884 89
imp 18885 89
all 18886
imp 18887 89
= 58 248
imp 18889 89
all 18890
spec 14587 193 2156
spec 474 1 2156
mp 474 18892 18893
imp 863 186
imp 14450 18895
spec 17988 17 17989
spec 18896 112 18897
+ 193 5
= 18899 17
spec 654 5 2156
+ 6 17
= 18902 1
+ 51 13
+ 168 5
= 1 18905
= 18905 1
+ 51 17
+ 18908 5
= 18909 1
+ 51 18
= 18911 470
refl 8352
law 18913
subst 18912 8 13 16650 18914
+ 18908 1
+ 51 25
= 18916 18917
spec 8354 5 8355
spec 18918 1 18919
subst 18910 8352 18904 18915 18920
= 18905 13
= 168 1
+ 5 51
spec 15825 51 15826
+ 17 51
= 1 18926
= 18926 1
s 5799
s 5801
= 18930 193
refl 18929
law 18932
subst 18931 5799 5 6046 18933
addS 5 0
law 18935
subst 18928 18929 6 18934 18936
refl 18924
law 18938
subst 18927 18924 6 18937 18939
subst 18923 18924 8350 18925 18940
refl 7
law 18942
subst 18922 6 8350 18941 18943
subst 18907 8351 18904 18921 18944
subst 18906 7 18904 18945 18943
+ 470 5
spec 8354 1 8355
spec 8353 5 18948
= 18902 42
= 6 1
+ 1 51
spec 15 1 2156
spec 14 51 18953
= 1 18924
= 18924 1
+ 1 0
s 18957
= 18929 193
add0 1
law 18960
refl 18958
law 18962
subst 18959 18957 1 18961 18963
addS 1 0
law 18965
subst 18956 18958 193 18964 18966
refl 18952
law 18968
subst 18955 18952 193 18967 18969
subst 18951 18952 470 18954 18970
refl 18899
law 18972
subst 18950 193 470 18971 18973
subst 18903 18947 18904 18949 18974
subst 18903 18904 7 18946 18975
subst 18903 7 17 2156 18976
mp 18900 18901 18977
intro 18978
mp 656 18898 18979
mp 1780 18980 2156
mp 5550 18894 18981
* 14733 5
s 18249
= 18983 18984
imp 18985 89
all 18986
imp 18987 89
imp 18988 89
all 18989
imp 18990 89
* 13204 1
* 13203 13203
* 13203 18993
s 18994
= 18992 18995
imp 18996 89
all 18997
= 470 13203
imp 18999 89
all 19000
imp 19001 89
spec 584 613 2156
spec 7374 248 7375
mp 7364 19004 7377
mp 14634 19005 2156
mp 19002 19003 19006
* 310 312
s 19008
* 19009 5
s 18234
= 19010 19011
imp 19012 89
all 19013
imp 19014 89
imp 19015 89
all 19016
imp 19017 89
* 349 17
* 349 14732
* 19019 19020
+ 19021 5
* 14733 19022
= 19023 18984
imp 19024 89
all 19025
imp 19026 89
* 387 13203
* 11384 19028
+ 19029 1
spec 19016 19030 2156
* 13204 19030
* 13814 19029
s 19033
= 19032 19034
spec 19025 19029 2156
= 19023 1
* 13204 19029
+ 19038 18992
* 14733 19021
+ 19040 18983
= 19041 1
+ 19038 18995
* 14732 14732
* 14732 19044
s 19045
+ 19040 19046
= 19047 1
* 745 19029
s 19049
+ 19038 19050
* 13752 19021
s 19052
+ 19040 19053
= 19054 1
+ 13204 745
* 19056 19029
s 19057
+ 14733 13752
* 19059 19021
s 19060
* 1 19021
s 19062
= 19061 19063
= 1 13843
= 13843 1
+ 387 168
* 19067 389
s 19068
+ 349 387
* 19070 351
s 19071
= 19072 1
+ 13203 745
s 19074
= 1 19059
+ 14733 1
+ 14732 1
s 19078
= 19077 19079
spec 11 13203 2156
spec 19080 745 19081
refl 19056
law 19083
subst 19076 19056 19075 19082 19084
= 19072 193
* 19070 1
+ 799 541
= 19087 19088
+ 310 5
* 19090 1
+ 3398 59
= 19091 19092
all 19093
spec 80 387 2156
spec 19094 168 19095
spec 19089 389 19096
refl 19069
law 19098
subst 19086 19068 19074 19097 19099
subst 19073 19075 19056 19085 19100
s 7173
= 13843 19102
s 1465
= 1 19070
addS 387 17
law 19106
refl 19067
law 19108
subst 19105 19067 19104 19107 19109
= 310 193
+ 349 112
= 1 19112
refl 1465
law 19114
subst 19113 1465 127 2156 19115
refl 349
law 19117
subst 19111 127 1465 19116 19118
subst 16618 19104 19067 19110 19119
refl 13814
law 19121
subst 19103 349 19067 19120 19122
subst 19066 19069 19056 19101 19123
subst 19065 13814 19056 19124 19122
refl 19058
law 19126
subst 19064 19056 13814 19125 19127
+ 19038 19049
s 19129
+ 19040 19052
s 19131
= 19132 193
= 1 19060
* 19059 1
* 14733 1
* 13752 1
+ 19136 19137
= 19135 19138
+ 19009 5
* 19140 1
* 19009 1
+ 19142 59
= 19141 19143
all 19144
spec 80 13204 2156
spec 19145 745 19146
spec 19139 19029 19147
refl 19057
law 19149
subst 19134 19057 19129 19148 19150
refl 19130
law 19152
subst 19133 19129 19057 19151 19153
addS 19038 19049
law 19155
subst 19055 19130 19058 19154 19156
subst 19055 19058 19034 19128 19157
+ 19040 193
= 19047 19159
= 1 19052
= 19052 1
* 168 11384
* 389 19028
* 19163 19164
* 351 19020
* 1 19166
= 19167 19045
* 387 19019
= 1 19169
= 19169 1
* 387 287
* 349 12968
= 19173 799
refl 19172
law 19175
subst 19174 287 389 2156 19176
+ 18688 9260
+ 6220 19178
+ 5 19179
= 1 19173
= 19173 1
+ 5 6220
* 17190 19183
* 16597 17051
= 19185 1
+ 19183 19178
+ 17051 1
+ 17 18395
= 19188 19189
spec 16370 6220 16371
spec 19190 19178 19191
* 51 19183
* 112 19183
+ 19193 19194
* 51 17051
* 127 17051
+ 19196 19197
= 19198 1
+ 19183 19194
+ 17051 19197
= 19201 19188
= 19197 1
+ 9260 18688
+ 1 9306
= 18367 19205
spec 15 9260 2156
spec 19206 18688 19207
* 112 6220
+ 148 19209
* 127 6222
+ 146 19211
= 19212 1
+ 9260 19209
+ 9306 19211
= 19215 18367
= 19211 1
* 5 586
* 17 11113
= 19219 70
refl 19218
law 19221
subst 19220 586 6222 17424 19222
* 9260 17
* 9306 1
* 17 9773
= 19225 19226
spec 6246 112 6247
spec 19227 17 19228
* 148 17
* 146 112
= 19231 6254
refl 19230
law 19233
subst 19232 148 9260 17756 19234
= 1 19231
* 146 1
* 127 70
= 19237 19238
spec 9758 5 9759
spec 19239 17 19240
subst 19236 19230 19209 19241 19234
subst 19217 19230 19224 19235 19242
subst 19217 19224 19218 19229 19243
subst 19217 19218 18688 19223 19244
refl 19214
law 19246
subst 19216 19209 18688 19245 19247
+ 1 19211
= 19212 19249
refl 19210
law 19251
subst 19250 148 9260 17756 19252
subst 19213 19214 19204 19248 19253
* 127 25
+ 146 9773
= 19255 19256
* 248 8
+ 6250 9810
= 19258 19259
all 19260
spec 74 112 2156
spec 19261 5 19262
spec 19257 6220 19263
subst 19203 19210 19204 19254 19264
subst 19203 19204 19178 19208 19265
refl 19200
law 19267
subst 19202 19194 19178 19266 19268
+ 1 19197
= 19198 19270
= 19196 1
* 51 6220
+ 252 19273
+ 8649 17801
= 19275 1
+ 5 19273
+ 17 17801
= 19278 25
spec 56 6220 2156
refl 19277
law 19281
subst 19279 19273 6220 19280 19282
+ 1 17801
= 19275 19284
refl 19274
law 19286
subst 19285 252 5 10095 19287
subst 19276 19277 19183 19283 19288
spec 17821 6220 17822
subst 19272 19274 19183 19289 19290
refl 19195
law 19292
subst 19271 19193 19183 19291 19293
subst 19199 19200 19187 19269 19294
spec 17915 19183 17916
subst 19186 19195 19187 19295 19296
subst 19186 19187 19180 19192 19297
* 17190 287
* 16597 12968
= 19300 17913
= 12968 1
* 18908 5
* 17190 17
= 19304 1
+ 252 69
+ 8649 586
= 19307 1
+ 5 69
+ 17 586
= 19310 25
refl 19309
law 19312
subst 19311 69 6220 6279 19313
= 19307 18713
refl 19306
law 19316
subst 19315 252 5 10095 19317
subst 19308 19309 19183 19314 19318
= 17894 17897
spec 8713 17 8714
spec 19320 5 19321
subst 19305 19306 19183 19319 19322
= 12968 10037
= 387 1
spec 14265 51 14266
= 1 17379
= 17379 1
= 17383 193
add0 17
law 19330
refl 18930
law 19332
subst 19329 5801 17 19331 19333
addS 17 0
law 19335
subst 19328 18930 168 19334 19336
refl 18926
law 19338
subst 19327 18926 168 19337 19339
subst 19325 18926 18908 19326 19340
refl 287
law 19342
subst 19324 168 18908 19341 19343
subst 19302 19303 19183 19323 19344
refl 19299
law 19346
subst 19301 287 19183 19345 19347
* 1 12968
= 19173 19349
subst 19350 387 17190 17396 19176
subst 19182 19299 19184 19348 19351
subst 19182 19184 19180 19298 19352
subst 19181 19172 19180 19353 19176
+ 5 9260
* 18908 19355
+ 17 9306
* 17190 19357
= 19358 1
+ 6220 18688
+ 19355 19360
+ 6222 18787
+ 19357 19362
= 19363 1
+ 9260 19360
+ 5 19365
+ 9306 19362
+ 17 19367
= 19368 25
= 19367 1
+ 6220 19204
+ 9306 18787
+ 6222 19372
= 19373 18395
refl 19371
law 19375
subst 19374 19204 19178 19208 19376
+ 9306 18395
+ 6222 18367
= 19378 19379
+ 9262 8
+ 9262 1
+ 5 19382
= 19381 19383
all 19384
spec 34 9260 2156
spec 19385 6220 19386
spec 19380 18688 19387
subst 19370 19371 19179 19377 19388
refl 19366
law 19390
subst 19369 19365 19179 19389 19391
+ 19357 1
+ 17 18367
= 19393 19394
spec 16370 9260 16371
spec 19395 19360 19396
subst 19364 19366 19180 19392 19397
* 51 19355
* 17 19355
+ 19399 19400
* 51 19357
* 112 19357
+ 19402 19403
= 19404 1
+ 19355 19400
+ 19357 19403
= 19407 19393
= 19403 1
+ 69 18823
* 112 9306
+ 586 19411
= 19412 1
+ 6220 18823
+ 6222 19411
= 19415 18395
= 19411 1
* 6220 112
spec 6288 112 6289
* 586 127
= 19420 9851
refl 18833
law 19422
subst 19421 69 6220 6279 19423
= 1 19420
spec 18731 112 18732
subst 19425 18833 18823 19426 19423
subst 19417 18833 19418 19424 19427
subst 19417 19418 18688 19419 19428
refl 19414
law 19430
subst 19416 18823 18688 19429 19431
+ 1 19411
= 19412 19433
refl 19410
law 19435
subst 19434 69 6220 6279 19436
subst 19413 19414 19360 19432 19437
* 112 25
+ 586 492
= 19439 19440
spec 17249 5 17250
spec 19441 9260 19442
subst 19409 19410 19360 19438 19443
refl 19406
law 19445
subst 19408 19400 19360 19444 19446
+ 1 19403
= 19404 19448
= 19402 1
+ 252 18492
* 51 9306
+ 8649 19452
= 19453 1
+ 5 18492
+ 17 19452
= 19456 25
spec 56 9260 2156
refl 19455
law 19459
subst 19457 18492 9260 19458 19460
+ 1 19452
= 19453 19462
refl 19451
law 19464
subst 19463 252 5 10095 19465
subst 19454 19455 19355 19461 19466
spec 17821 9260 17822
subst 19450 19451 19355 19467 19468
refl 19401
law 19470
subst 19449 19399 19355 19469 19471
subst 19405 19406 19361 19447 19472
spec 19320 19355 19321
subst 19359 19401 19361 19473 19474
subst 19359 19361 19180 19398 19475
* 18908 11384
* 17190 19019
= 19478 17894
= 19019 1
* 17190 5
* 16597 17
= 19482 1
+ 252 148
+ 8649 146
= 19485 1
+ 5 148
+ 17 146
= 19488 25
refl 19487
law 19490
subst 19489 148 9260 17756 19491
+ 1 146
= 19485 19493
refl 19484
law 19495
subst 19494 252 5 10095 19496
subst 19486 19487 19355 19492 19497
spec 17915 5 17916
subst 19483 19484 19355 19498 19499
= 19019 10037
refl 11384
law 19502
subst 19501 387 17190 17396 19503
subst 19480 19481 19355 19500 19504
refl 19477
law 19506
subst 19479 11384 19355 19505 19507
* 1 19019
= 19169 19509
refl 19163
law 19511
subst 19510 168 18908 19341 19512
subst 19171 19477 19356 19508 19513
subst 19171 19356 19180 19476 19514
subst 19171 19180 19172 19354 19515
subst 19171 19172 13203 19177 19516
subst 19170 19163 13203 19517 19512
* 14732 1
= 19519 19045
= 1 19166
= 19166 1
* 389 387
* 19523 13203
* 351 349
* 19525 14732
* 1 14732
= 19526 19527
spec 7187 387 7188
refl 19524
law 19530
subst 19528 19523 13203 19529 19531
= 1 19526
* 19525 1
* 351 799
= 19534 19535
spec 7218 387 7219
spec 19536 13203 19537
subst 19533 19524 19164 19538 19531
subst 19522 19524 18993 19532 19539
refl 19164
law 19541
subst 19521 19164 18993 19540 19542
refl 18994
law 19544
subst 19520 18993 19164 19543 19545
subst 19168 13203 19163 19518 19546
* 19019 1
* 13752 19548
* 19169 6202
= 19549 19550
* 13798 59
* 796 10310
= 19552 19553
all 19554
* 3597 59
* 1386 70
= 19556 19557
all 19558
all 19559
spec 592 168 2156
spec 19560 389 19561
spec 19555 11384 19562
spec 19551 19028 19563
subst 19162 19165 18994 19547 19564
refl 19049
law 19566
subst 19161 19049 18994 19565 19567
refl 19043
law 19569
subst 19160 18994 19049 19568 19570
subst 19048 19051 19034 19158 19571
+ 19040 1
= 19041 19573
refl 19039
law 19575
subst 19574 18992 18995 2156 19576
subst 19042 19043 19034 19572 19577
+ 19021 1
* 14733 19579
+ 19040 19136
= 19580 19581
* 19009 8
+ 19010 19142
= 19583 19584
all 19585
spec 74 13204 2156
spec 19586 19029 19587
spec 19582 1 19588
subst 19037 19039 19034 19578 19589
mp 19035 19036 19590
intro 19591
mp 19027 19031 19592
intro 19593
mp 19018 2156 19594
intro 19595
gen 19596
mp 18998 19007 19597
intro 19598
dne 19599
mp 18991 2156 19600
intro 19601
gen 19602
mp 18891 18982 19603
intro 19604
dne 19605
mp 18888 2156 19606
intro 19607
gen 19608
mp 611 2156 19609
intro 19610
dne 19611
intro 19612
intro 19613
intro 19614
intro 19615
gen 19616
gen 19617
gen 19618
gen 19619
mp 634 18878 19620
intro 19621
* 11113 69
= 19623 1
* 112 83
* 112 69
* 127 19626
= 19627 1
* 112 9993
* 146 148
= 1 19630
spec 19239 70 19240
refl 588
law 19633
subst 19631 588 19629 19632 19634
= 19627 9773
= 19626 1
* 17 148
= 1 19638
= 19638 1
= 19638 70
refl 9993
law 19642
subst 19641 70 10037 18444 19643
subst 19640 18821 18684 18842 19644
subst 19639 9993 18684 19645 19643
* 17 64
= 19209 1
* 1 69
= 19218 59
refl 19649
law 19651
subst 19650 69 6220 6279 19652
* 10037 5
spec 18438 5 18439
* 70 5
= 19230 10037
refl 19656
law 19658
subst 19657 70 10037 18444 19659
= 1 19230
spec 6245 5 18449
subst 19661 19656 19647 19662 19659
subst 19648 19656 19654 19660 19663
subst 19648 19654 19649 19655 19664
subst 19648 19649 18684 19653 19665
= 19626 492
refl 83
law 19668
subst 19667 59 64 10040 19669
subst 19637 19647 18684 19666 19670
subst 19637 18684 9993 19646 19671
refl 19625
law 19673
subst 19636 83 9993 19672 19674
subst 19628 19629 588 19635 19675
spec 17732 59 17733
subst 19624 19625 588 19676 19677
gen 19678
gen 19679
gen 19680
gen 19681
mp 593 19622 19682
intro 19683
spec 575 1 2156
mp 483 19685 2156
* 17 18333
s 19687
= 1413 19688
imp 19689 89
all 19690
imp 19691 89
s 59
* 6 19693
= 19694 579
spec 19690 19693 2156
s 64
* 193 19697
* 1 1
* 1 19699
s 19700
= 19698 19701
subst 5317 5 193 2156 5579
* 6 5
s 19704
* 13440 19705
= 19706 1
+ 19699 19700
+ 19699 19708
+ 19699 19709
+ 1 19710
+ 1 19711
+ 1 19712
+ 51 19713
+ 51 19714
* 193 193
* 193 19716
s 19717
* 6 6
* 6 19719
s 19720
= 1 19721
= 19721 1
+ 19714 51
+ 577 578
+ 577 19725
+ 577 19726
+ 5 19727
+ 5 19728
+ 5 19729
+ 51 19730
+ 19731 51
= 19732 1
+ 19713 51
+ 51 19734
+ 19730 51
+ 51 19736
= 19737 470
= 19736 1
+ 51 19712
+ 1 19740
spec 17851 19712 17853
+ 19712 51
+ 1 19743
+ 19729 51
+ 5 19745
= 19746 8
= 19745 1
+ 51 19711
+ 1 19749
spec 17851 19711 17853
+ 19711 51
+ 1 19752
+ 19728 51
+ 5 19754
= 19755 8
= 19754 1
+ 51 19710
+ 1 19758
spec 17851 19710 17853
+ 19710 51
+ 1 19761
+ 19727 51
+ 5 19763
= 19764 8
= 19763 1
+ 51 19709
+ 19699 19767
+ 577 470
+ 577 1
+ 51 19770
= 19769 19771
+ 18333 8
+ 18333 1
+ 5 19774
= 19773 19775
all 19776
spec 34 19699 2156
spec 19777 51 19778
spec 19772 19709 19779
+ 19709 51
+ 19699 19781
+ 19726 51
+ 577 19783
= 19784 19770
= 19783 1
+ 51 19708
+ 19699 19787
spec 19772 19708 19779
+ 19708 51
+ 19699 19790
+ 19725 51
+ 577 19792
= 19793 19770
= 19792 1
+ 51 19700
+ 19699 19796
spec 19772 19700 19779
+ 19700 51
+ 19699 19799
+ 578 51
+ 577 19801
= 19802 19770
+ 578 1
+ 1 578
= 19804 19805
spec 15 19700 2156
spec 19806 51 19807
refl 19800
law 19809
subst 19803 19799 19796 19808 19810
+ 19725 1
+ 577 19804
= 19812 19813
+ 18333 5
+ 19815 1
= 19816 19773
all 19817
spec 23 19699 2156
spec 19818 19700 19819
spec 19814 51 19820
subst 19795 19800 19797 19811 19821
subst 19795 19797 19787 19798 19822
refl 19791
law 19824
subst 19794 19790 19787 19823 19825
+ 19726 1
+ 577 19812
= 19827 19828
spec 19818 19708 19819
spec 19829 51 19830
subst 19786 19791 19788 19826 19831
subst 19786 19788 19767 19789 19832
refl 19782
law 19834
subst 19785 19781 19767 19833 19835
+ 19727 1
+ 577 19827
= 19837 19838
spec 19818 19709 19819
spec 19839 51 19840
subst 19766 19782 19768 19836 19841
subst 19766 19768 19758 19780 19842
refl 19762
law 19844
subst 19765 19761 19758 19843 19845
+ 19728 1
+ 5 19837
= 19847 19848
spec 22 19710 16411
spec 19849 51 19850
subst 19757 19762 19759 19846 19851
subst 19757 19759 19749 19760 19852
refl 19753
law 19854
subst 19756 19752 19749 19853 19855
+ 19729 1
+ 5 19847
= 19857 19858
spec 22 19711 16411
spec 19859 51 19860
subst 19748 19753 19750 19856 19861
subst 19748 19750 19740 19751 19862
refl 19744
law 19864
subst 19747 19743 19740 19863 19865
+ 19730 1
+ 5 19857
= 19867 19868
spec 22 19712 16411
spec 19869 51 19870
subst 19739 19744 19741 19866 19871
subst 19739 19741 19714 19742 19872
refl 19735
law 19874
subst 19738 19734 19714 19873 19875
+ 19731 1
+ 51 19867
= 19877 19878
spec 8354 19713 8355
spec 19879 51 19880
subst 19733 19735 19715 19876 19881
s 19714
= 1 19732
+ 19714 0
s 19885
+ 19731 0
s 19887
= 19888 193
add0 19714
law 19890
refl 19886
law 19892
subst 19889 19885 19714 19891 19893
addS 19714 0
law 19895
subst 19733 19886 19883 19894 19896
refl 19724
law 19898
subst 19884 19724 19883 19897 19899
= 19721 193
= 19720 1
+ 1 19699
+ 1 19903
+ 51 19904
* 470 19905
+ 5 577
+ 5 19907
+ 51 19908
* 8350 19909
= 19910 1
+ 1 19709
+ 19905 19912
+ 5 19726
+ 19909 19914
= 19915 1
+ 19904 19912
+ 51 19917
+ 19908 19914
+ 51 19919
= 19920 470
= 19919 1
+ 19903 19912
+ 1 19923
+ 19907 19914
+ 5 19925
= 19926 8
= 19925 1
+ 19699 19912
+ 1 19929
+ 577 19914
+ 5 19931
= 19932 8
+ 577 8
+ 5 19770
= 19934 19935
spec 19777 1 19778
spec 19936 19709 19937
refl 19930
law 19939
subst 19933 19929 19711 19938 19940
+ 19907 1
= 19942 19935
spec 22 19699 16411
spec 19943 19912 19944
subst 19928 19930 19712 19941 19945
refl 19924
law 19947
subst 19927 19923 19712 19946 19948
+ 19908 1
+ 5 19942
= 19950 19951
spec 22 19903 16411
spec 19952 19912 19953
subst 19922 19924 19713 19949 19954
refl 19918
law 19956
subst 19921 19917 19713 19955 19957
+ 19909 1
+ 51 19950
= 19959 19960
spec 8354 19904 8355
spec 19961 19912 19962
subst 19916 19918 19714 19958 19963
* 51 19905
* 1 19905
+ 19965 19966
* 51 19909
* 5 19909
+ 19968 19969
= 19970 1
+ 19905 19966
+ 19909 19969
= 19973 19959
= 19969 1
* 1 19904
+ 52 19976
* 5 19908
+ 6051 19978
= 19979 1
+ 1 19976
+ 5 19978
= 19982 8
= 19978 1
* 1 19903
+ 19699 19985
* 5 19907
+ 577 19987
= 19988 19770
* 5 8
+ 577 59
= 19990 19991
spec 73 1 16510
spec 19992 19699 19993
refl 19986
law 19995
subst 19989 19985 19708 19994 19996
spec 19992 19903 19993
subst 19984 19986 19709 19997 19998
refl 19981
law 20000
subst 19983 19976 19709 19999 20001
+ 1 19978
= 19979 20003
refl 19977
law 20005
subst 20004 52 1 6054 20006
subst 19980 19981 19912 20002 20007
spec 16524 19904 16525
subst 19975 19977 19912 20008 20009
refl 19972
law 20011
subst 19974 19966 19912 20010 20012
+ 1 19969
= 19970 20014
= 19968 1
* 51 19904
+ 18489 20017
* 51 19908
+ 18489 20019
= 20020 1
+ 51 20017
+ 51 20019
= 20023 470
= 20019 1
* 51 19903
+ 55 20026
* 51 19907
+ 252 20028
= 20029 1
+ 1 20026
+ 5 20028
= 20032 8
= 20028 1
* 51 19699
+ 55 20035
* 51 577
+ 252 20037
= 20038 1
+ 1 20035
+ 5 20037
= 20041 8
spec 56 19699 2156
refl 20040
law 20044
subst 20042 20035 19699 20043 20045
+ 1 20037
= 20038 20047
refl 20036
law 20049
subst 20048 55 1 10476 20050
subst 20039 20040 19903 20046 20051
spec 9928 1 9929
spec 9927 19699 20053
subst 20034 20036 19903 20052 20054
refl 20031
law 20056
subst 20033 20026 19903 20055 20057
+ 1 20028
= 20029 20059
refl 20027
law 20061
subst 20060 55 1 10476 20062
subst 20030 20031 19904 20058 20063
spec 9927 19903 20053
subst 20025 20027 19904 20064 20065
refl 20022
law 20067
subst 20024 20017 19904 20066 20068
+ 1 20019
= 20020 20070
refl 20018
law 20072
subst 20071 18489 51 18504 20073
subst 20021 20022 19905 20069 20074
spec 18511 19904 18512
subst 20016 20018 19905 20075 20076
refl 19967
law 20078
subst 20015 19965 19905 20077 20079
subst 19971 19972 19913 20013 20080
spec 8713 1 8714
spec 8712 19905 20082
subst 19911 19967 19913 20081 20083
subst 19911 19913 19714 19964 20084
* 470 19716
* 8350 19719
= 20087 8710
= 19719 1
* 470 470
* 8350 8350
= 20091 1
+ 470 19903
spec 8353 19903 18948
* 1 470
+ 18509 20095
* 51 8350
* 5 8350
+ 20097 20098
= 20099 1
+ 470 20095
+ 8350 20098
= 20102 8351
= 20098 1
+ 52 19699
+ 6051 577
+ 1 577
= 20106 20107
refl 20105
law 20109
subst 20108 52 1 6054 20110
spec 16524 1 16525
subst 20104 20105 19903 20111 20112
refl 20101
law 20114
subst 20103 20095 19903 20113 20115
+ 1 20098
= 20099 20117
= 20097 1
+ 18489 252
= 20120 1
+ 51 55
+ 51 252
= 20123 470
refl 20122
law 20125
subst 20124 55 1 10476 20126
+ 1 252
= 20120 20128
refl 18510
law 20130
subst 20129 18489 51 18504 20131
subst 20121 20122 470 20127 20132
spec 18511 1 18512
subst 20119 18510 470 20133 20134
refl 20096
law 20136
subst 20118 18509 470 20135 20137
subst 20100 20101 20093 20116 20138
spec 8712 470 20082
subst 20092 20096 20093 20139 20140
subst 20092 20093 19905 20094 20141
* 470 193
* 8350 6
= 20144 8710
refl 20143
law 20146
subst 20145 193 470 18971 20147
* 1 6
= 19719 20149
refl 19716
law 20151
subst 20150 193 470 18971 20152
subst 20089 20143 20090 20148 20153
subst 20089 20090 19905 20142 20154
refl 20086
law 20156
subst 20088 19716 19905 20155 20157
* 1 19719
= 19720 20159
refl 19717
law 20161
subst 20160 193 470 18971 20162
subst 19902 20086 19906 20158 20163
subst 19902 19906 19714 20085 20164
refl 19718
law 20166
subst 19901 19717 19714 20165 20167
subst 19723 19883 19724 19900 20168
subst 19723 19724 19715 19882 20169
subst 19722 19718 19715 20170 20167
+ 51 470
+ 51 19903
* 20172 20173
+ 51 8350
+ 51 19907
* 20175 20176
= 20177 1
+ 1 19912
+ 51 20179
+ 20173 20180
+ 5 19914
+ 51 20182
+ 20176 20183
= 20184 1
+ 19903 20180
+ 51 20186
+ 19907 20183
+ 51 20188
= 20189 470
= 20188 1
+ 19699 20180
+ 1 20192
+ 577 20183
+ 5 20194
= 20195 8
= 20194 1
+ 19699 20179
+ 51 20198
+ 577 20182
+ 51 20200
= 20201 470
= 20200 1
spec 19936 19912 19937
subst 20203 19930 19712 19941 20204
refl 20199
law 20206
subst 20202 20198 19712 20205 20207
spec 19772 20179 19779
subst 20197 20199 19740 20208 20209
refl 20193
law 20211
subst 20196 20192 19740 20210 20212
spec 19943 20180 19944
subst 20191 20193 19741 20213 20214
subst 20191 19741 19714 19742 20215
refl 20187
law 20217
subst 20190 20186 19714 20216 20218
+ 20176 1
+ 51 19942
= 20220 20221
spec 8354 19903 8355
spec 20222 20180 20223
subst 20185 20187 19715 20219 20224
* 51 20173
* 470 20173
+ 20226 20227
* 51 20176
* 8350 20176
+ 20229 20230
= 20231 1
+ 20173 20227
+ 20176 20230
= 20234 20220
= 20230 1
+ 1 19708
+ 20173 20237
+ 5 19725
+ 20176 20239
= 20240 1
+ 19903 20237
+ 51 20242
+ 19907 20239
+ 51 20244
= 20245 470
= 20244 1
+ 19699 20237
+ 1 20248
+ 577 20239
+ 5 20250
= 20251 8
spec 19936 19708 19937
refl 20249
law 20254
subst 20252 20248 19912 20253 20255
spec 19943 20237 19944
subst 20247 20249 20179 20256 20257
refl 20243
law 20259
subst 20246 20242 20179 20258 20260
spec 20222 20237 20223
subst 20241 20243 20180 20261 20262
* 1 20173
+ 20226 20264
* 5 20176
+ 20229 20266
= 20267 1
+ 20173 20264
+ 20176 20266
= 20270 20220
= 20266 1
+ 52 19985
+ 6051 19987
= 20274 1
+ 1 19985
+ 5 19987
= 20277 8
refl 20276
law 20279
subst 20278 19985 19708 19994 20280
+ 1 19987
= 20274 20282
refl 20273
law 20284
subst 20283 52 1 6054 20285
subst 20275 20276 20237 20281 20286
spec 16524 19903 16525
subst 20272 20273 20237 20287 20288
refl 20269
law 20290
subst 20271 20264 20237 20289 20291
+ 1 20266
= 20267 20293
= 20229 1
+ 18489 20026
+ 18489 20028
= 20297 1
+ 51 20026
+ 51 20028
= 20300 470
refl 20299
law 20302
subst 20301 20026 19903 20055 20303
= 20297 20059
refl 20296
law 20306
subst 20305 18489 51 18504 20307
subst 20298 20299 20173 20304 20308
spec 18511 19903 18512
subst 20295 20296 20173 20309 20310
refl 20265
law 20312
subst 20294 20226 20173 20311 20313
subst 20268 20269 20238 20292 20314
spec 8712 20173 20082
subst 20236 20265 20238 20315 20316
subst 20236 20238 20180 20263 20317
refl 20233
law 20319
subst 20235 20227 20180 20318 20320
+ 1 20230
= 20231 20322
refl 20228
law 20324
subst 20323 20226 20173 20311 20325
subst 20232 20233 20181 20321 20326
* 20175 1
+ 55 8710
= 20328 20329
spec 8713 470 8714
spec 20330 20173 20331
subst 20178 20228 20181 20327 20332
subst 20178 20181 19715 20225 20333
* 193 1
s 20335
* 20172 20336
* 20175 19705
= 20338 20328
= 19705 1
+ 19903 51
+ 19907 51
= 20342 1
+ 51 19699
+ 1 20344
spec 17851 19699 17853
+ 19699 51
+ 1 20347
+ 577 51
+ 5 20349
= 20350 8
= 19770 20107
spec 15 19699 2156
spec 20352 51 20353
refl 20348
law 20355
subst 20351 20347 20344 20354 20356
spec 19943 51 19944
subst 20343 20348 20345 20357 20358
subst 20343 20345 20173 20346 20359
s 19903
= 1 20342
+ 19903 0
s 20363
+ 19907 0
s 20365
= 20366 193
add0 19903
law 20368
refl 20364
law 20370
subst 20367 20363 19903 20369 20371
addS 19903 0
law 20373
subst 20343 20364 20361 20372 20374
refl 20341
law 20376
subst 20362 20341 20361 20375 20377
= 19705 193
= 19704 1
* 470 1
* 8350 5
= 20382 1
+ 55 19699
+ 252 577
= 20385 20107
refl 20384
law 20387
subst 20386 55 1 10476 20388
spec 8712 1 20082
subst 20383 20384 19903 20389 20390
= 19704 64
refl 20335
law 20393
subst 20392 193 470 18971 20394
subst 20380 20381 19903 20391 20395
refl 20336
law 20397
subst 20379 20335 19903 20396 20398
subst 20340 20361 20341 20378 20399
subst 20340 20341 20173 20360 20400
refl 20337
law 20402
subst 20339 20336 20173 20401 20403
* 1 19705
= 19706 20405
s 193
= 13440 1
+ 470 51
+ 8350 51
= 20410 1
+ 51 18952
+ 51 18924
= 20413 470
refl 20412
law 20415
subst 20414 18952 470 18954 20416
spec 8353 51 18948
subst 20411 20412 20172 20417 20418
s 470
= 1 20410
+ 470 0
s 20422
+ 8350 0
s 20424
= 20425 193
add0 470
law 20427
refl 20423
law 20429
subst 20426 20422 470 20428 20430
addS 470 0
law 20432
subst 20411 20423 20420 20431 20433
refl 20409
law 20435
subst 20421 20409 20420 20434 20436
= 13440 193
refl 20407
law 20439
subst 20438 193 470 18971 20440
subst 20408 20420 20409 20437 20441
subst 20408 20409 20172 20419 20442
* 20407 20336
refl 20444
law 20445
subst 20406 20407 20172 20443 20446
subst 19707 20337 20174 20404 20447
subst 19707 20174 19715 20334 20448
subst 19707 19715 19718 20171 20449
subst 19702 193 5 19703 20450
mp 19695 19696 20451
intro 20452
mp 19692 2156 20453
intro 20454
gen 20455
mp 196 19686 20456
intro 20457
dne 20458
intro 20459
gen 20460
mp 585 19684 20461
intro 20462
spec 6109 1 6110
mp 483 20464 2156
mp 4067 20465 4112
intro 20466
mp 192 4124 20467
intro 20468
gen 20469
mp 576 20463 20470
intro 20471
imp 563 89
all 20473
= 15119 17
imp 20475 89
all 20476
imp 20477 89
imp 20478 89
imp 844 20479
imp 20480 89
imp 20481 89
all 20482
imp 20483 89
* 193 5
spec 553 20485 2156
spec 20484 17 20486
imp 852 89
all 20488
imp 20489 89
spec 20488 1 2156
imp 15126 852
* 614 1
+ 20493 5
= 20494 389
imp 20495 89
all 20496
imp 20497 89
imp 20498 89
imp 12933 20499
imp 20500 89
imp 20501 12942
all 20502
= 556 351
imp 20504 89
all 20505
imp 20506 89
imp 20507 89
imp 277 20508
imp 20509 89
= 351 279
imp 20511 89
all 20512
imp 20513 89
imp 20514 89
imp 277 20515
imp 20516 89
imp 20510 20517
all 20518
all 20519
spec 567 112 2156
spec 20520 17 20521
spec 20503 5 20522
spec 20492 1 20523
mp 563 20524 2156
mp 286 20491 20525
intro 20526
mp 20490 2156 20527
intro 20528
gen 20529
mp 20474 20487 20530
intro 20531
dne 20532
gen 20533
gen 20534
gen 20535
mp 574 20472 20536
intro 20537
mp 562 2156 15265
intro 20539
dne 20540
mp 277 2156 20541
mp 560 2156 2156
intro 20543
intro 20544
mp 562 2156 20545
intro 20546
dne 20547
spec 697 1 2156
= 1 15278
subst 20550 556 127 2156 15286
subst 11347 556 279 15287 20551
mp 280 20549 20552
intro 20553
mp 699 2156 20554
intro 20555
gen 20556
mp 559 20548 20557
intro 20558
dne 20559
mp 283 20542 20560
intro 20561
intro 20562
gen 20563
gen 20564
gen 20565
gen 20566
mp 568 20538 20567
intro 20568
= 542 168
imp 20570 89
all 20571
imp 20572 89
imp 20573 89
imp 540 20574
imp 20575 89
imp 20576 89
all 20577
imp 20578 89
imp 552 20579
all 20580
= 7 168
imp 20582 89
all 20583
imp 20584 89
+ 1413 5
= 20586 0
imp 20587 89
all 20588
imp 20589 89
imp 20590 89
imp 20585 20591
imp 20592 89
imp 20593 89
all 20594
imp 20595 89
ind 552
+ 58 0
= 20598 0
imp 20599 89
all 20600
imp 20601 89
imp 20602 89
imp 474 20603
imp 20604 89
spec 20594 0 2156
mp 474 2156 18893
* 193 0
+ 20608 0
= 20609 0
spec 20600 0 2156
* 6 0
+ 20612 0
= 20613 1
mul0 193
law 20615
add0 20608
law 20617
subst 20614 20608 0 20616 20618
mp 20610 20611 20619
intro 20620
mp 20602 20607 20621
intro 20622
mp 20605 20606 20623
intro 20624
mp 20596 20597 20625
+ 799 5
= 20627 387
imp 20628 89
all 20629
imp 20630 89
imp 20631 89
imp 5593 20632
imp 20633 89
imp 20634 89
all 20635
imp 20636 89
mp 546 2156 2156
intro 20638
intro 20639
mp 548 2156 20640
intro 20641
dne 20642
+ 3398 5
= 20644 349
imp 20645 89
all 20646
imp 20647 89
imp 20648 89
imp 18093 20649
imp 20650 89
imp 20651 89
all 20652
imp 20653 89
= 6 387
imp 20655 89
= 4667 349
imp 20657 89
all 20658
imp 20659 89
+ 799 168
= 20661 387
imp 20662 89
all 20663
imp 20664 89
imp 20665 89
imp 20660 20666
imp 20667 89
spec 20652 6 2156
imp 18923 89
imp 20670 4737
imp 11975 20671
spec 210 6 2156
spec 20672 387 20673
mp 14467 20674 2156
mp 20656 20675 2156
mp 20660 2156 20676
+ 541 6
= 20678 168
spec 20663 1 2156
+ 796 168
= 20681 1
s 542
s 15308
= 20684 193
refl 20683
law 20686
subst 20685 542 17 2156 20687
addS 541 5
law 20689
subst 20682 20683 168 20688 20690
mp 20679 20680 20691
intro 20692
mp 20665 20677 20693
intro 20694
mp 20668 20669 20695
intro 20696
mp 20654 2156 20697
intro 20698
+ 799 0
= 20700 387
imp 20701 89
all 20702
imp 20703 89
imp 20704 89
imp 7368 20705
imp 20706 89
spec 20652 0 2156
spec 474 112 2156
mp 7368 2156 20709
* 387 193
+ 20711 0
= 20712 168
spec 20702 193 2156
+ 15711 0
= 20715 1
+ 541 387
= 15556 1
+ 64 1
+ 64 168
= 20719 20720
= 1 349
= 1 168
refl 6
law 20724
subst 20723 6 387 2156 20725
refl 387
law 20727
subst 20722 387 6 20726 20728
+ 58 6
refl 20730
law 20731
subst 20721 6 387 20729 20732
subst 20718 20678 168 20691 20733
mulS 387 1
law 20735
add0 20711
law 20737
subst 20716 20711 20717 20736 20738
subst 20716 20717 168 20734 20739
mp 20713 20714 20740
intro 20741
mp 20704 20710 20742
intro 20743
mp 20707 20708 20744
intro 20745
mp 20654 2156 20746
intro 20747
mp 20656 20699 20748
intro 20749
dne 20750
mp 20654 2156 20751
intro 20752
gen 20753
mp 545 20643 20754
intro 20755
dne 20756
intro 20757
mp 548 2156 15447
intro 20759
dne 20760
mp 540 20758 20761
mp 20637 2156 20762
intro 20763
gen 20764
mp 551 2156 20765
intro 20766
dne 20767
intro 20768
gen 20769
mp 20581 20626 20770
gen 20771
mp 554 20569 20772
intro 20773
imp 4742 522
imp 483 20775
all 20776
imp 20777 526
imp 20778 89
imp 20779 89
imp 483 20780
imp 20781 89
imp 20782 89
all 20783
imp 20784 89
imp 534 20785
all 20786
imp 4040 522
imp 483 20788
all 20789
imp 20790 200
imp 20791 89
imp 20792 89
imp 483 20793
imp 20794 89
imp 20795 89
all 20796
imp 20797 89
ind 534
= 59 168
imp 20800 89
all 20801
imp 20802 89
imp 4040 20803
imp 483 20804
all 20805
imp 102 89
imp 20806 20807
imp 20808 89
imp 20809 89
imp 474 20810
imp 20811 89
spec 20796 193 2156
= 470 0
imp 20814 89
all 20815
imp 20816 89
spec 181 0 2156
imp 108 483
imp 479 20819
all 20820
spec 125 51 2156
spec 20821 1 20822
spec 20820 0 20823
mp 483 20824 2156
mp 4040 20825 2156
mp 20817 20818 20826
intro 20827
dne 20828
intro 20829
intro 20830
gen 20831
mp 20806 2156 20832
mp 102 20833 15101
intro 20834
mp 20809 20607 20835
intro 20836
mp 20812 20813 20837
intro 20838
mp 20798 20799 20839
= 8 349
imp 20841 89
all 20842
imp 20843 89
imp 20844 522
imp 483 20845
all 20846
imp 863 89
imp 20847 20848
imp 20849 89
imp 20850 89
imp 483 20851
imp 20852 89
imp 20853 89
all 20854
imp 20855 89
* 5 168
= 470 20857
imp 20858 89
all 20859
imp 20860 89
* 17 387
= 59 20862
imp 20863 89
all 20864
imp 20865 89
imp 4742 20866
imp 483 20867
all 20868
= 113 20857
imp 20870 89
all 20871
imp 20872 89
imp 20873 89
imp 20869 20874
imp 20875 89
imp 20876 89
imp 20861 20877
imp 20878 89
spec 20854 20149 2156
= 470 168
imp 20881 89
all 20882
imp 20883 89
spec 490 1 2156
spec 489 6 20885
mp 483 20886 2156
spec 474 5 2156
mp 20884 20887 20888
mp 20861 2156 20889
imp 20723 89
= 70 112
imp 20892 89
all 20893
imp 20894 89
= 70 148
imp 20896 89
all 20897
imp 20898 89
imp 20895 20899
spec 503 1 2156
spec 502 5 20901
spec 20900 168 20902
imp 601 649
imp 483 20904
spec 20905 1 2156
mp 483 20906 2156
spec 505 17 18215
spec 209 168 15799
mp 4742 20909 2156
mp 20891 20910 2156
mp 540 20908 20911
mp 518 20907 20912
mp 522 20903 20913
mp 20866 2156 20914
intro 20915
= 64 20857
spec 20864 5 2156
= 10037 20862
subst 4109 1 168 2156 4111
* 1 387
= 541 20921
spec 66 168 2156
spec 20922 5 20923
subst 20919 168 1 20920 20924
mp 20917 20918 20925
intro 20926
mp 20866 2156 20927
intro 20928
mp 20891 20916 20929
intro 20930
dne 20931
intro 20932
intro 20933
gen 20934
mp 20869 2156 20935
= 8 20857
imp 20937 89
all 20938
imp 20939 89
spec 14257 1 14258
spec 15950 20149 20941
mp 121 20942 2156
spec 513 1 2156
spec 512 6 20944
mp 20884 20945 20888
mp 20940 20943 20946
mp 20873 20936 20947
intro 20948
mp 20876 20890 20949
intro 20950
mp 20879 20880 20951
intro 20952
intro 20953
mp 121 2156 2156
intro 20955
intro 20956
mp 527 2156 20957
intro 20958
dne 20959
mp 121 20954 20960
intro 20961
mp 525 2156 2156
intro 20963
intro 20964
mp 527 2156 20965
intro 20966
dne 20967
mp 525 20962 20968
intro 20969
mp 528 2156 2156
intro 20971
intro 20972
mp 530 2156 20973
intro 20974
dne 20975
mp 528 20970 20976
intro 20977
mp 530 2156 14428
intro 20979
dne 20980
mp 483 20978 20981
intro 20982
mp 531 20983 2156
mp 20856 2156 20984
intro 20985
gen 20986
mp 533 2156 20987
intro 20988
dne 20989
intro 20990
gen 20991
mp 20787 20840 20992
gen 20993
mp 536 20774 20994
intro 20995
+ 16464 1
= 20997 69
imp 20998 89
all 20999
imp 21000 89
= 25 16464
imp 21002 89
all 21003
imp 21004 89
= 113 17235
imp 21006 89
all 21007
imp 21008 89
+ 17235 1
= 21010 5
imp 21011 89
all 21012
imp 21013 89
imp 21014 121
imp 21009 21015
spec 15951 6051 15952
spec 21016 59 21017
= 5 6051
spec 15806 6051 15807
= 1 16464
refl 6051
law 21022
subst 21021 6051 5 16482 21023
mp 21019 21020 21024
mp 21005 21018 21025
= 21010 148
imp 21027 89
all 21028
imp 21029 89
imp 483 21030
imp 5326 21031
= 147 17246
imp 21033 89
all 21034
imp 21035 89
imp 108 21036
imp 5382 21037
all 21038
= 2904 112
imp 21040 89
all 21041
imp 21042 89
+ 6225 1
= 21044 148
imp 21045 89
all 21046
imp 21047 89
imp 108 21048
imp 21043 21049
all 21050
all 21051
spec 157 5 2156
spec 21052 5 21053
spec 21039 51 21054
spec 21032 1 21055
mp 5771 21056 14461
mp 483 21057 2156
mp 21001 21026 21058
intro 21059
gen 21060
gen 21061
mp 514 20996 21062
intro 21063
+ 18926 1
= 21065 18924
imp 21066 89
all 21067
imp 21068 89
= 8785 18
imp 21070 89
all 21071
imp 21072 89
imp 21073 2148
all 21074
spec 166 5 2156
spec 21075 1 21076
spec 164 51 21077
= 169 18924
imp 21079 89
all 21080
imp 21081 89
= 21065 168
imp 21083 89
all 21084
imp 21085 89
+ 17379 1
= 21087 387
imp 21088 89
all 21089
imp 21090 89
= 21087 5
imp 21092 89
all 21093
imp 21094 89
imp 11975 21095
imp 21091 21096
+ 16619 1
= 21098 17
imp 21099 89
all 21100
imp 21101 89
= 21098 5
imp 21103 89
all 21104
imp 21105 89
imp 108 21106
imp 21102 21107
all 21108
spec 125 18924 2156
spec 21109 6 21110
spec 21097 18952 21111
= 18924 6
imp 18928 21095
spec 110 18924 2156
spec 21114 6 21115
subst 20723 6 8350 18941 20725
subst 18928 8350 6 21117 18925
mp 21113 21116 21118
mp 21086 21112 21119
= 7 18924
imp 21121 89
all 21122
imp 21123 89
= 388 168
imp 21125 89
all 21126
imp 21127 89
imp 186 11975
imp 21128 21129
spec 11980 193 11981
spec 21130 18952 21131
mp 173 21132 2156
= 193 18952
imp 18951 186
spec 110 193 2156
spec 21135 18952 21136
subst 18955 18952 470 18954 18969
subst 18951 470 18952 21138 18971
mp 21134 21137 21139
mp 21124 21133 21140
mp 21082 21120 21141
mp 21069 21078 21142
intro 21143
gen 21144
gen 21145
mp 507 21064 21146
intro 21147
= 9773 586
imp 21149 89
all 21150
imp 21151 89
* 112 64
= 21153 69
spec 21150 64 2156
* 127 6220
= 21156 1
* 492 5
* 17246 17
= 21159 10037
refl 21158
law 21161
subst 21160 492 17 2156 21162
= 1 21159
spec 9758 1 9759
spec 17281 5 21165
subst 21164 21158 21153 21166 21162
subst 21157 21158 69 21163 21167
mp 21154 21155 21168
intro 21169
mp 21152 2156 21170
intro 21171
gen 21172
mp 495 2156 21173
intro 21174
dne 21175
intro 21176
gen 21177
gen 21178
gen 21179
mp 504 21148 21180
intro 21181
+ 18489 1
= 21183 69
imp 21184 89
all 21185
imp 21186 89
= 470 18489
imp 21188 89
all 21189
imp 21190 89
= 21183 5
imp 21192 89
all 21193
imp 21194 89
imp 21195 483
imp 21191 21196
spec 20821 18489 20822
spec 21197 59 21198
= 51 18489
= 51 1
imp 21201 483
spec 110 51 2156
spec 21202 18489 21203
= 1 18489
refl 18489
law 21206
subst 21205 18489 51 18504 21207
mp 21200 21204 21208
mp 21191 21199 21209
= 21183 148
imp 21211 89
all 21212
imp 21213 89
imp 483 21214
imp 726 21215
= 16008 17246
imp 21217 89
all 21218
imp 21219 89
imp 108 21220
imp 597 21221
all 21222
spec 16023 5 16024
spec 21223 51 21224
spec 21216 1 21225
mp 479 21226 2156
mp 483 21227 2156
mp 21187 21210 21228
intro 21229
intro 21230
gen 21231
gen 21232
mp 491 21182 21233
intro 21234
imp 97 474
spec 175 0 2156
spec 21236 1 21237
mp 97 21238 4073
gen 21239
mp 475 21235 21240
intro 21241
= 51 259
imp 21243 89
all 21244
imp 21245 89
imp 21246 89
imp 257 21247
imp 21248 89
= 51 279
imp 21250 89
all 21251
imp 21252 89
imp 21253 89
imp 277 21254
imp 21255 89
= 51 298
imp 21257 89
all 21258
imp 21259 89
imp 21260 89
imp 296 21261
imp 21262 89
imp 21256 21263
imp 454 21264
all 21265
all 21266
imp 21249 89
imp 21267 21268
imp 21269 89
imp 21270 89
imp 21249 21271
imp 21272 89
imp 21273 89
all 21274
imp 21275 89
spec 467 51 2156
s 18489
= 251 21278
imp 21279 89
all 21280
imp 21281 89
* 1 21278
+ 21283 51
= 51 21284
imp 21285 89
all 21286
imp 21287 89
imp 21288 89
imp 21282 21289
imp 21290 89
* 168 51
s 21292
= 7 21293
imp 21294 89
all 21295
imp 21296 89
* 1 21293
+ 21298 5
= 51 21299
imp 21300 89
all 21301
imp 21302 89
imp 21303 89
imp 21297 21304
imp 21305 89
* 290 51
s 21307
= 289 21308
imp 21309 89
all 21310
imp 21311 89
* 1 21308
+ 21313 287
= 51 21314
imp 21315 89
all 21316
imp 21317 89
imp 21318 89
imp 21312 21319
imp 21320 89
imp 21306 21321
imp 454 21322
all 21323
all 21324
imp 21291 89
imp 21325 21326
imp 21327 89
imp 21328 89
imp 21291 21329
imp 21330 89
spec 21274 51 2156
+ 250 0
= 21333 21278
spec 21280 0 2156
= 21333 1
+ 51 51
= 1 21278
= 21278 1
= 1 21337
= 21337 1
+ 51 0
s 21342
= 21343 193
refl 21343
law 21345
subst 21344 21342 51 5601 21346
addS 51 0
law 21348
subst 21341 21343 250 21347 21349
refl 21337
law 21351
subst 21340 21337 250 21350 21352
= 21278 193
refl 21278
law 21355
subst 21354 18489 51 18504 21356
subst 21339 250 21337 21353 21357
subst 21338 21278 21337 21358 21356
+ 21337 0
add0 21337
law 21361
= 21333 18957
refl 21333
law 21364
subst 21363 250 21337 21353 21365
subst 21336 21360 21337 21362 21366
subst 21336 21337 21278 21359 21367
mp 21334 21335 21368
intro 21369
mp 21282 2156 21370
* 0 21278
+ 21372 51
= 51 21373
spec 21286 0 2156
= 1 21373
= 21373 1
+ 0 51
spec 3 51 2156
= 21373 18952
= 21372 1
* 0 21337
spec 49 21337 2156
= 21372 48
refl 21372
law 21385
subst 21384 21278 21337 21358 21386
subst 21381 21382 0 21383 21387
refl 21373
law 21389
subst 21380 21372 0 21388 21390
subst 21377 21378 51 21379 21391
subst 21376 21373 51 21392 21390
mp 21374 21375 21393
intro 21394
mp 21288 21371 21395
intro 21396
mp 21291 2156 21397
mp 21325 2156 14511
mp 21291 21399 21397
intro 21400
mp 21328 21398 21401
intro 21402
mp 21331 21332 21403
intro 21404
mp 21276 21277 21405
intro 21406
mp 469 21242 21407
intro 21408
intro 4076
mp 246 2156 21410
spec 11980 1 11981
spec 17987 5 21412
mp 186 21413 2156
mp 204 21414 2156
mp 5766 14497 21415
intro 21416
dne 21417
intro 21418
mp 444 21411 21419
intro 21420
intro 21421
gen 21422
gen 21423
mp 450 21409 21424
intro 21425
imp 1780 231
imp 132 191
imp 21428 89
imp 21427 21429
imp 21430 89
imp 21431 89
all 21432
imp 21433 89
spec 21432 1 2156
mp 235 2156 3913
mp 117 2156 2156
intro 21437
dne 21438
intro 21439
mp 236 21436 21440
intro 21441
mp 239 21435 21442
intro 21443
mp 21434 2156 21444
intro 21445
gen 21446
mp 203 15804 21447
intro 21448
dne 21449
mp 242 2156 21450
intro 21451
= 18957 5
imp 204 21453
imp 108 245
imp 21455 89
imp 21454 21456
imp 21457 89
spec 240 0 2156
= 5799 1
spec 214 1 2156
spec 213 5 21461
mp 204 21462 2156
mp 108 21463 2156
subst 21460 1 5 21464 18961
intro 21465
mp 21454 2156 21466
mp 21455 21467 21410
intro 21468
mp 21458 21459 21469
intro 21470
mp 242 2156 21471
intro 21472
mp 200 21452 21473
intro 21474
dne 21475
gen 21476
gen 21477
mp 244 21426 21478
intro 21479
imp 117 89
= 221 220
* 112 193
= 220 21483
imp 21484 4783
imp 1780 21485
= 21483 221
= 112 5
imp 21487 21488
imp 2148 21489
all 21490
spec 226 5 2156
spec 21491 17 21492
spec 21486 1 21493
imp 20848 601
spec 206 17 2156
spec 21495 5 21496
mp 21481 21497 2156
mp 234 21494 21498
* 112 6
= 1 21500
refl 220
law 21502
subst 21501 220 221 2156 21503
mp 21482 21499 21504
subst 5317 5 17 21505 5579
mp 37 2156 21506
intro 21507
= 21483 220
imp 21509 4781
imp 132 21510
* 127 193
= 21512 221
= 127 5
imp 21513 21514
imp 14254 21515
all 21516
spec 226 17 2156
spec 21517 5 21518
spec 21511 1 21519
mp 117 21520 2156
mp 222 21521 2156
mp 37 2156 21522
intro 21523
mp 21481 21508 21524
intro 21525
dne 21526
intro 21527
gen 21528
gen 21529
gen 21530
mp 230 21480 21531
intro 21532
= 20149 0
= 127 128
= 1 5890
refl 5809
law 21537
subst 21536 5809 112 17386 21538
subst 21535 0 1 4112 21539
subst 6211 113 17 2156 21540
intro 21541
= 20719 0
= 10026 0
imp 21544 191
spec 218 64 2156
spec 21545 1 21546
+ 6220 5
= 21548 1
= 1 20857
mulS 1 5
law 21551
refl 20149
law 21553
subst 21550 20149 20719 21552 21554
subst 21549 20149 0 2156 21555
mp 21543 21547 21556
mp 191 21542 21557
intro 21558
+ 21500 20149
+ 21500 0
= 21560 21561
+ 1 20857
= 21563 18957
= 20857 0
imp 21564 21565
+ 1 20862
= 21567 13
= 20862 5
imp 21568 21569
all 21570
spec 46 20149 2156
spec 21571 0 21572
spec 21566 21500 21573
* 127 168
+ 21575 20857
= 21576 1
* 113 6
* 8784 168
= 21579 1
* 17 6
* 112 168
= 21582 1
+ 21575 0
= 1 21584
add0 21500
law 21586
refl 21561
law 21588
subst 21585 21561 21500 21587 21589
= 1 21575
refl 21500
law 21592
subst 21591 21500 21581 2156 21593
subst 21583 21500 21561 21590 21594
* 1 168
= 21579 21596
refl 21578
law 21598
subst 21597 113 17 2156 21599
subst 21580 21581 21561 21595 21600
+ 9260 112
+ 64 21602
+ 1 21603
= 1 21579
* 14264 8350
+ 5 127
* 21607 18908
= 21608 1
+ 1 64
+ 21610 21602
+ 19183 1
+ 5 10026
= 21612 21613
spec 22 64 16411
spec 21614 21602 21615
* 1 8350
* 112 8350
+ 21617 21618
* 5 18908
* 127 18908
+ 21620 21621
= 21622 1
+ 21610 21618
+ 19183 21621
= 21625 21612
= 21621 1
+ 112 9260
spec 16837 9260 16838
+ 17235 148
* 127 51
+ 21631 146
= 21632 1
+ 112 148
+ 127 146
= 21635 128
refl 21634
law 21637
subst 21636 148 9260 17756 21638
= 21632 19493
spec 53 112 2156
refl 21630
law 21642
subst 21640 17235 112 21641 21643
subst 21633 21634 21628 21639 21644
* 127 470
+ 21631 9773
= 21646 21647
spec 19261 51 19262
spec 21648 5 21649
subst 21627 21630 21628 21645 21650
subst 21627 21628 21602 21629 21651
refl 21624
law 21653
subst 21626 21618 21602 21652 21654
+ 1 21621
= 21622 21656
= 21620 1
+ 52 64
+ 6051 6220
+ 1 6220
= 21660 21661
refl 21659
law 21663
subst 21662 52 1 6054 21664
spec 16524 5 16525
subst 21658 21659 21610 21665 21666
refl 21619
law 21668
subst 21657 21617 21610 21667 21669
subst 21623 21624 21611 21655 21670
* 21607 1
+ 59 9773
= 21672 21673
spec 79 112 16535
spec 21674 8350 21675
subst 21609 21619 21611 21671 21676
subst 21609 21611 21604 21616 21677
* 14264 6
* 21607 168
= 21680 21672
refl 21679
law 21682
subst 21681 6 8350 18941 21683
spec 16837 1 16838
subst 21597 113 14264 21685 21599
subst 21580 21679 21606 21684 21686
subst 21580 21606 21604 21678 21687
subst 21605 21578 21604 21688 21599
+ 21602 21610
+ 9306 127
+ 21691 19183
= 21692 1
+ 64 112
+ 1 21694
+ 9260 21695
+ 6220 127
+ 5 21697
+ 9306 21698
= 21699 1
+ 9260 21694
+ 1 21701
+ 9306 21697
+ 5 21703
= 21704 8
+ 9306 10026
+ 6220 18367
= 21706 21707
spec 19385 64 19386
spec 21708 112 21709
refl 21702
law 21711
subst 21705 21701 21603 21710 21712
spec 19385 1 19386
spec 18369 21694 21714
subst 21700 21702 21604 21713 21715
+ 112 21610
+ 9260 21717
+ 127 19183
+ 9306 21719
= 21720 18367
= 21719 1
+ 112 64
+ 1 21723
+ 127 6220
+ 5 21725
= 21726 8
spec 16837 64 16838
refl 21724
law 21729
subst 21727 21723 21694 21728 21730
spec 16858 64 16859
subst 21722 21724 21695 21731 21732
refl 21718
law 21734
subst 21721 21717 21695 21733 21735
+ 21691 1
+ 9306 128
= 21737 21738
+ 9262 5
+ 21740 1
= 21741 19381
all 21742
spec 23 9260 2156
spec 21743 112 21744
spec 21739 21610 21745
subst 21693 21718 21696 21736 21746
subst 21693 21696 21604 21716 21747
+ 21602 20149
+ 21691 20857
= 21750 21737
= 20857 1
= 20857 59
subst 21753 6 8350 18941 21554
subst 21752 21617 21610 21667 21754
refl 21749
law 21756
subst 21751 20149 21610 21755 21757
= 21576 21563
= 21575 1
= 21575 9773
subst 21761 6 8350 18941 21593
subst 21760 21618 21602 21652 21762
refl 21560
law 21764
subst 21759 21500 21602 21763 21765
subst 21577 21749 21690 21758 21766
subst 21577 21690 21604 21748 21767
subst 21577 21604 21578 21689 21768
subst 21577 21578 21561 21601 21769
mp 21562 21574 21770
mp 21534 21559 21771
mp 4781 2156 21772
intro 21773
gen 21774
mp 116 2156 21775
intro 21776
dne 21777
intro 21778
intro 21779
gen 21780
gen 21781
gen 21782
mp 227 21533 21783
intro 21784
+ 5 193
= 21786 0
= 193 0
imp 21787 21788
imp 217 21789
all 21790
= 18957 0
imp 21792 245
ind 217
mp 21793 21794 21410
= 9 0
nz 8
law 21797
s 18
= 21799 1
+ 17 6
= 1 21801
addS 5 1
law 21803
refl 21786
law 21805
subst 21802 21786 9 21804 21806
subst 21800 21786 0 2156 21807
mp 21796 21798 21808
intro 21809
dne 21810
intro 21811
intro 21812
gen 21813
mp 21791 21795 21814
gen 21815
mp 219 21785 21816
intro 21817
spec 13421 1 13422
mp 108 21819 2156
mp 187 21820 2156
mp 186 21413 21821
mp 204 21822 2156
mp 5766 14497 21823
intro 21824
dne 21825
intro 21826
intro 21827
gen 21828
gen 21829
mp 215 21818 21830
intro 21831
spec 1773 1 2156
= 4884 1
= 1 133
refl 135
law 21836
subst 21835 135 17 2156 21837
subst 3599 17 135 21838 3787
= 4884 128
+ 51 14264
+ 112 193
+ 127 6
= 1 21843
= 21843 1
+ 112 470
+ 127 8350
= 21847 1
+ 51 113
+ 51 8784
= 21850 470
refl 21849
law 21852
subst 21851 113 14264 21685 21853
+ 127 470
+ 51 128
= 21855 21856
spec 16849 51 16850
spec 21857 1 21858
subst 21848 21849 21841 21854 21859
= 21843 128
refl 21842
law 21862
subst 21861 193 470 18971 21863
subst 21845 21846 21841 21860 21864
subst 21844 21842 21841 21865 21863
+ 17190 1
+ 16597 5
= 21868 1
+ 16597 1
= 21870 21856
spec 8354 112 8355
spec 21871 1 21872
subst 21869 21849 21841 21854 21873
= 4884 13
refl 388
law 21876
subst 21875 387 17190 17396 21877
subst 21834 21867 21841 21874 21878
subst 21834 21841 21842 21866 21879
subst 21840 193 5 19703 21880
subst 21834 135 17 21839 21881
mp 1738 21833 21882
intro 21883
mp 1775 2156 21884
intro 21885
gen 21886
mp 196 4125 21887
intro 21888
dne 21889
mp 1741 2156 21890
intro 21891
= 112 113
= 1 5809
refl 5801
law 21895
subst 21894 5801 17 19331 21896
subst 21893 0 1 4112 21897
subst 3622 25 5 2156 21898
mp 37 2156 21899
intro 21900
dne 21901
mp 1741 2156 21902
intro 21903
mp 192 21892 21904
intro 21905
dne 21906
mp 1741 2156 21907
intro 21908
gen 21909
mp 107 2156 21910
intro 21911
dne 21912
intro 21913
intro 21914
gen 21915
gen 21916
mp 211 21832 21917
intro 21918
imp 1324 4676
all 21920
imp 206 21921
all 21922
imp 97 89
imp 21924 4040
all 21925
ind 206
mp 97 2156 4073
intro 21928
dne 21929
intro 21930
gen 21931
mp 21926 21927 21932
spec 175 1 2156
spec 174 17 21934
spec 21495 1 2156
= 350 6
imp 21937 89
all 21938
imp 21939 89
imp 863 21940
spec 175 17 2156
spec 21941 1 21942
mp 121 21943 2156
subst 4789 193 5 19703 21944
mp 1741 2156 21945
intro 21946
mp 526 21936 21947
mp 518 21935 21948
subst 20844 193 5 19703 21949
mp 3928 2156 21950
intro 21951
gen 21952
mp 196 4125 21953
intro 21954
dne 21955
mp 4676 2156 21956
intro 21957
spec 97 6 2156
subst 4742 0 1 4112 21959
mp 4676 2156 21960
intro 21961
mp 192 21958 21962
intro 21963
dne 21964
intro 21965
gen 21966
intro 21967
gen 21968
mp 21923 21933 21969
mp 207 21919 21970
intro 21971
imp 21788 89
= 6 193
imp 21974 89
all 21975
imp 21976 89
imp 21973 21977
imp 198 21978
all 21979
imp 245 89
= 0 193
imp 21982 89
all 21983
imp 21984 89
imp 21981 21985
ind 198
mp 245 2156 4076
intro 21988
dne 21989
intro 21990
mp 21986 21987 21991
= 193 193
spec 21975 1 2156
refl 193
law 21995
mp 21993 21994 21996
intro 21997
intro 21998
intro 21999
gen 22000
mp 21980 21992 22001
mp 199 21972 22002
intro 22003
spec 110 1 2156
spec 109 5 22005
subst 5317 5 1 2156 5579
mp 4109 22006 22007
mp 204 21414 22008
mp 5766 14497 22009
intro 22010
intro 22011
gen 22012
gen 22013
mp 190 22004 22014
intro 22015
nz 1
law 22017
= 21786 5799
+ 1 6
= 22020 18957
= 6 0
imp 22021 22022
+ 1 168
= 22024 13
= 168 5
imp 22025 22026
all 22027
spec 46 193 2156
spec 22028 0 22029
spec 22023 5 22030
= 21801 1
= 1 5801
refl 5799
law 22034
subst 22033 5799 5 6046 22035
subst 18907 5 5799 22036 2156
+ 17 8350
= 22038 1
+ 17 470
= 22040 18917
spec 16692 51 16693
spec 22041 1 22042
subst 22039 8352 18904 18915 22043
= 21801 25
subst 22045 193 470 18971 21806
subst 22032 17850 18904 22044 22046
subst 22032 18904 7 18946 22047
subst 22032 7 5799 22037 22048
mp 22019 22031 22049
mp 21788 22018 22050
mp 89 2156 22051
intro 22052
gen 22053
mp 179 2156 22054
intro 22055
dne 22056
intro 22057
gen 22058
mp 182 22016 22059
intro 22060
spec 21126 1 2156
+ 387 5
= 22063 193
= 1 135
refl 25
law 22066
subst 22065 25 5 2156 22067
subst 5317 5 25 22068 5579
= 22063 1
+ 51 42
s 25
s 135
= 1 22073
= 22073 1
+ 42 51
+ 5 112
+ 22077 51
= 22078 1
+ 1 18908
spec 17851 17 17853
+ 1 18926
+ 5 17379
= 22083 8
refl 22082
law 22085
subst 22084 18926 18908 19326 22086
+ 22077 1
= 22088 16690
spec 22 17 16411
spec 22089 51 22090
subst 22079 22082 22080 22087 22091
subst 22079 22080 22071 22081 22092
s 42
= 1 22078
+ 42 0
s 22096
+ 22077 0
s 22098
= 22099 193
add0 42
law 22101
refl 22097
law 22103
subst 22100 22096 42 22102 22104
addS 42 0
law 22106
subst 22079 22097 22094 22105 22107
refl 22076
law 22109
subst 22095 22076 22094 22108 22110
= 22073 193
spec 14265 1 14266
refl 22072
law 22114
subst 22112 25 42 22113 22115
subst 22075 22094 22076 22111 22116
subst 22075 22076 22071 22093 22117
subst 22074 22072 22071 22118 22115
+ 17190 5
= 22120 1
+ 51 135
= 22122 470
refl 18917
law 22124
subst 22123 25 42 22113 22125
= 21867 21849
spec 8354 17 8355
spec 22127 1 22128
subst 22121 18917 22071 22126 22129
= 22063 13
refl 169
law 22132
subst 22131 168 18908 19341 22133
subst 22070 18916 22071 22130 22134
subst 22070 22071 22072 22119 22135
subst 22064 25 5 22069 22136
mp 170 22062 22137
intro 22138
mp 21128 2156 22139
intro 22140
gen 22141
mp 107 2156 22142
intro 22143
dne 22144
intro 22145
gen 22146
gen 22147
mp 176 22061 22148
intro 22149
spec 130 1 2156
+ 113 5
= 22152 18
= 8785 113
= 8784 112
imp 22154 22155
= 13960 8
= 13959 5
imp 22157 22158
all 22159
spec 40 113 2156
spec 22160 17 22161
spec 22156 5 22162
+ 8784 17
= 22164 1
+ 1 22077
+ 133 5
= 1 22167
= 22167 1
+ 17 127
+ 22170 5
= 22171 1
+ 5 14264
spec 32 112 16708
+ 17 8784
= 22175 25
refl 16690
law 22177
subst 22176 113 14264 21685 22178
+ 22170 1
+ 17 128
= 22180 22181
spec 16370 112 16371
spec 22182 1 22183
subst 22172 16690 22173 22179 22184
subst 22172 22173 22166 22174 22185
= 22167 13
spec 16837 5 16838
refl 159
law 22189
subst 22187 135 22077 22188 22190
subst 22169 22088 22166 22186 22191
subst 22168 159 22166 22192 22190
+ 14264 5
+ 21607 17
= 22195 1
+ 1 135
+ 5 133
= 22198 8
refl 22197
law 22200
subst 22199 135 22077 22188 22201
+ 21607 1
= 22203 16857
spec 22 112 16411
spec 22204 5 22205
subst 22196 22197 22166 22202 22206
= 22164 42
refl 22152
law 22209
subst 22208 113 14264 21685 22210
subst 22165 22194 22166 22207 22211
subst 22165 22166 159 22193 22212
subst 22165 159 18 2156 22213
mp 22153 22163 22214
mp 114 22151 22215
intro 22216
mp 132 2156 22217
intro 22218
gen 22219
mp 162 2156 22220
intro 22221
dne 22222
intro 22223
gen 22224
gen 22225
gen 22226
mp 167 22150 22227
intro 22228
+ 9762 1
= 22230 146
imp 22231 89
all 22232
imp 22233 89
+ 9764 1
= 22235 9762
imp 22236 89
all 22237
imp 22238 89
+ 9260 9773
+ 9762 22240
= 22241 146
spec 22237 22240 2156
+ 9306 64
+ 9764 22244
= 22245 6254
= 1 16268
refl 708
law 22248
subst 22247 708 127 2156 22249
subst 11298 127 708 22250 11437
* 16268 5
+ 9306 22252
+ 9764 22253
* 16268 1
= 22254 22255
= 1 8784
refl 113
law 22258
subst 22257 113 17 2156 22259
subst 3599 17 113 22260 3787
= 22254 1
+ 9260 9262
+ 9802 22263
+ 64 22264
* 708 113
* 16268 8784
= 1 22267
= 22267 1
+ 5 248
* 22270 14264
+ 17 389
* 22272 21607
= 22273 1
+ 64 9260
+ 9802 9262
+ 22275 22276
+ 6220 9306
+ 7193 9279
+ 22278 22279
= 22280 1
+ 9260 22276
+ 64 22282
+ 9306 22279
+ 6220 22284
= 22285 10026
+ 9306 16342
+ 7193 18367
= 22287 22288
spec 19385 9802 19386
spec 22289 9262 22290
refl 22283
law 22292
subst 22286 22282 22264 22291 22293
+ 22278 1
= 22295 21707
spec 10939 9260 10940
spec 22296 22276 22297
subst 22281 22283 22265 22294 22298
* 5 14264
* 248 14264
+ 22300 22301
* 17 21607
* 389 21607
+ 22303 22304
= 22305 1
+ 22275 22301
+ 22278 22304
= 22308 22295
= 22304 1
+ 9810 9762
+ 7201 9764
= 22312 1
+ 9802 9762
+ 7193 9764
= 22315 16342
refl 22314
law 22317
subst 22316 9762 9262 9767 22318
+ 1 9764
= 22312 22320
refl 22311
law 22322
subst 22321 9810 9802 9815 22323
subst 22313 22314 22276 22319 22324
* 389 8
+ 7201 6203
= 22326 22327
spec 9890 1 9891
spec 22328 112 22329
subst 22310 22311 22276 22325 22330
refl 22307
law 22332
subst 22309 22301 22276 22331 22333
+ 1 22304
= 22305 22335
= 22303 1
+ 59 9260
+ 69 9306
= 22339 19205
refl 22338
law 22341
subst 22340 59 64 10040 22342
spec 72 112 10460
subst 22337 22338 22275 22343 22344
refl 22302
law 22346
subst 22336 22300 22275 22345 22347
subst 22306 22307 22277 22334 22348
* 22272 1
+ 70 6203
= 22350 22351
spec 10074 248 10075
spec 22352 14264 22353
subst 22274 22302 22277 22349 22354
subst 22274 22277 22265 22299 22355
* 22270 113
* 22272 8784
= 22358 22350
refl 22357
law 22360
subst 22359 113 14264 21685 22361
* 1 8784
= 22267 22363
spec 8455 5 8456
refl 22266
law 22366
subst 22364 708 22270 22365 22367
subst 22269 22357 22271 22362 22368
subst 22269 22271 22265 22356 22369
subst 22268 22266 22265 22370 22367
+ 9802 9260
+ 64 22372
+ 9262 22373
+ 7193 9306
+ 6220 22375
+ 9279 22376
= 22377 1
+ 9262 22372
+ 64 22379
+ 9279 22375
+ 6220 22381
= 22382 10026
= 22381 1
+ 9262 9260
+ 9802 22385
+ 9279 9306
+ 7193 22387
= 22388 16342
+ 9279 1
+ 1 9279
= 22390 22391
spec 15 9262 2156
spec 22392 9260 22393
refl 22386
law 22395
subst 22389 22385 22263 22394 22396
+ 9279 16342
+ 7193 22390
= 22398 22399
+ 9300 8
+ 9300 1
+ 5 22402
= 22401 22403
all 22404
spec 34 9262 2156
spec 22405 9802 22406
spec 22400 9260 22407
subst 22384 22386 22264 22397 22408
refl 22380
law 22410
subst 22383 22379 22264 22409 22411
+ 9279 10026
+ 6220 22390
= 22413 22414
spec 22405 64 22406
spec 22415 22372 22416
subst 22378 22380 22265 22412 22417
* 708 1
+ 9260 22419
+ 9262 22420
+ 9279 22253
= 22422 22390
= 22253 1
+ 64 9802
+ 9260 22425
+ 6220 7193
+ 9306 22427
= 22428 1
+ 9260 9802
+ 64 22430
+ 9306 7193
+ 6220 22432
= 22433 10026
spec 19206 9802 19207
refl 22431
law 22436
subst 22434 22430 22372 22435 22437
spec 21708 9802 21709
subst 22429 22431 22373 22438 22439
= 22253 18367
= 22252 1
* 22270 1
* 22272 5
= 22444 1
+ 59 9810
+ 69 7201
= 22447 1
+ 64 9810
+ 6220 7201
= 22450 10026
refl 22449
law 22452
subst 22451 9810 9802 9815 22453
= 22447 10474
refl 22446
law 22456
subst 22455 59 64 10040 22457
subst 22448 22449 22425 22454 22458
spec 22352 1 22353
subst 22445 22446 22425 22459 22460
= 22252 64
refl 22419
law 22463
subst 22462 708 22270 22365 22464
subst 22442 22443 22425 22461 22465
refl 22420
law 22467
subst 22441 22419 22425 22466 22468
subst 22424 22426 22373 22440 22469
refl 22421
law 22471
subst 22423 22420 22373 22470 22472
+ 1 22253
= 22254 22474
+ 9762 22420
refl 22476
law 22477
subst 22475 9762 9262 9767 22478
subst 22262 22421 22374 22473 22479
subst 22262 22374 22265 22418 22480
subst 22262 22265 22266 22371 22481
subst 22256 113 17 22261 22482
subst 22246 708 127 22251 22483
mp 22242 22243 22484
intro 22485
mp 22239 2156 22486
intro 22487
gen 22488
mp 116 2156 22489
intro 22490
dne 22491
mp 22234 2156 22492
intro 22493
gen 22494
mp 131 2156 22495
intro 22496
dne 22497
intro 22498
intro 22499
gen 22500
gen 22501
gen 22502
gen 22503
mp 158 22229 22504
intro 22505
+ 1043 1
= 22507 133
imp 22508 89
all 22509
imp 22510 89
+ 4387 1
= 22512 1043
imp 22513 89
all 22514
imp 22515 89
+ 1043 8
= 22517 133
spec 22514 8 2156
+ 4387 18
= 22520 14264
+ 16268 1
= 22520 22522
= 22520 1
+ 112 248
+ 5 22525
+ 1 22526
+ 708 113
+ 16268 8784
= 1 22529
= 22529 1
+ 22270 14264
+ 22272 21607
= 22533 1
+ 1 22525
+ 5 22535
spec 32 22525 16708
+ 248 14264
+ 5 22538
+ 389 21607
+ 17 22540
= 22541 25
= 22540 1
+ 1 1043
+ 5 4387
= 22545 8
spec 8455 112 8456
refl 22544
law 22548
subst 22546 1043 22525 22547 22549
+ 389 8
+ 5 1114
= 22551 22552
spec 8316 1 8317
spec 22553 112 22554
subst 22543 22544 22535 22550 22555
refl 22539
law 22557
subst 22542 22538 22535 22556 22558
+ 22272 1
+ 17 1114
= 22560 22561
spec 16370 248 16371
spec 22562 14264 22563
subst 22534 22539 22536 22559 22564
subst 22534 22536 22527 22537 22565
+ 22270 113
+ 22272 8784
= 22568 22560
refl 22567
law 22570
subst 22569 113 14264 21685 22571
+ 1 8784
= 22529 22573
refl 22528
law 22575
subst 22574 708 22270 22365 22576
subst 22531 22567 22532 22572 22577
subst 22531 22532 22527 22566 22578
subst 22530 22528 22527 22579 22576
+ 22525 13
+ 127 389
+ 22582 16420
= 22583 1
+ 1 22270
+ 112 22585
+ 5 22272
+ 127 22587
= 22588 1
+ 112 22270
+ 1 22590
+ 127 22272
+ 5 22592
= 22593 8
+ 127 25
= 22595 22181
spec 16849 5 16850
spec 22596 248 22597
refl 22591
law 22599
subst 22594 22590 22526 22598 22600
spec 16858 22270 16859
subst 22589 22591 22527 22601 22602
+ 248 13
+ 112 22604
+ 389 16420
+ 127 22606
= 22607 128
= 22606 1
+ 1 708
+ 5 16268
= 22611 8
refl 22610
law 22613
subst 22612 708 22270 22365 22614
spec 22553 5 22554
subst 22609 22610 22585 22615 22616
refl 22605
law 22618
subst 22608 22604 22585 22617 22619
+ 22582 1
+ 127 1114
= 22621 22622
+ 708 1
= 22624 16846
all 22625
spec 23 112 2156
spec 22626 248 22627
spec 22623 13 22628
subst 22584 22605 22586 22620 22629
subst 22584 22586 22527 22603 22630
+ 22525 8
+ 22582 18
= 22633 22621
refl 22632
law 22635
subst 22634 8 13 16650 22636
+ 1 18
= 22520 22638
refl 22517
law 22640
subst 22639 1043 22525 22547 22641
subst 22524 22632 22581 22637 22642
subst 22524 22581 22527 22631 22643
subst 22524 22527 22528 22580 22644
subst 22523 113 17 22261 22645
subst 22521 708 127 22251 22646
mp 22518 22519 22647
intro 22648
mp 22516 2156 22649
intro 22650
gen 22651
mp 116 2156 22652
intro 22653
dne 22654
mp 22511 2156 22655
intro 22656
gen 22657
mp 131 2156 22658
intro 22659
dne 22660
intro 22661
intro 22662
gen 22663
gen 22664
gen 22665
gen 22666
mp 145 22506 22667
intro 22668
= 8786 17
spec 21041 8 2156
+ 248 18
= 22672 1
= 22672 13
= 1 13959
subst 22675 8784 112 2156 14088
subst 4295 112 8784 22676 4297
+ 1 21607
+ 13959 5
= 1 22679
= 22679 1
+ 14261 5
= 22682 1
+ 5 11413
spec 32 127 16708
+ 17 708
= 22686 25
spec 10919 1 10920
refl 16857
law 22689
subst 22687 128 11413 22688 22690
+ 14261 1
+ 17 2904
= 22692 22693
spec 16370 127 16371
spec 22694 1 22695
subst 22683 16857 22684 22691 22696
subst 22683 22684 22678 22685 22697
= 22679 13
spec 10919 5 10920
refl 8785
law 22701
subst 22699 8784 21607 22700 22702
subst 22681 22203 22678 22698 22703
subst 22680 8785 22678 22704 22702
+ 127 13
+ 248 16420
= 22707 1
+ 5 13959
= 22709 8
refl 22573
law 22711
subst 22710 8784 21607 22700 22712
all 22553
spec 34 127 2156
spec 22714 1 22715
spec 16848 5 22716
subst 22708 22573 22678 22713 22717
= 22672 2904
refl 8786
law 22720
subst 22719 8 13 16650 22721
subst 22673 22706 22678 22718 22722
subst 22673 22678 8785 22705 22723
subst 22674 8784 112 22677 22724
subst 22673 113 17 22261 22725
mp 22670 22671 22726
intro 22727
mp 21043 2156 22728
intro 22729
gen 22730
mp 116 2156 22731
intro 22732
dne 22733
mp 2148 2156 22734
intro 22735
gen 22736
mp 116 2156 22737
intro 22738
dne 22739
intro 22740
intro 22741
gen 22742
gen 22743
gen 22744
mp 126 22669 22745
intro 22746
spec 106 0 2156
= 5801 1
subst 22749 5 1 2156 6046
mp 21460 22748 22750
intro 22751
intro 22752
gen 22753
gen 22754
mp 111 22747 22755
intro 22756
= 18952 193
spec 100 51 2156
= 1 6
subst 22760 193 470 18971 21996
subst 18956 470 193 22761 18954
mp 22758 22759 22762
intro 22763
gen 22764
mp 103 22757 22765
intro 22766
spec 95 1 2156
spec 3 1 2156
mp 3 22768 22769
intro 22770
gen 22771
mp 98 22767 22772
intro 22773
= 18957 1
spec 90 0 2156
mp 22775 22776 18961
intro 22777
gen 22778
mp 93 22774 22779
intro 22780
* 69 193
* 17 221
= 22782 22783
imp 84 22784
all 22785
* 1 0
* 5 22787
= 418 22788
ind 84
* 69 0
= 22791 1
* 5 0
* 17 0
= 22794 70
= 1 22793
mul0 1
law 22797
refl 22787
law 22799
subst 22796 22787 0 22798 22800
refl 22793
law 22802
subst 22795 0 22787 22801 22803
= 1 22794
mul0 5
law 22806
subst 22805 22793 0 22807 22803
subst 4067 22793 22788 22804 22808
mul0 59
law 22810
subst 22792 0 22788 22809 22811
mp 22789 22790 22812
* 586 6
= 22814 1
+ 82 69
* 586 5
+ 22817 586
= 22818 1
+ 83 69
+ 19626 586
= 22821 1
+ 59 5
* 17 22823
+ 69 17
* 112 22825
= 22826 492
= 1 21581
mulS 5 1
law 22829
refl 221
law 22831
subst 22828 221 22823 22830 22832
refl 22824
law 22834
subst 22827 22823 221 22833 22835
= 1 22826
+ 69 1
* 112 22838
+ 19626 492
= 22839 22840
spec 17249 59 17250
spec 22841 5 22842
subst 22837 22824 22820 22843 22835
subst 22822 22824 22783 22836 22844
= 22818 18713
refl 22816
law 22847
subst 22846 82 83 2156 22848
subst 22819 22820 22783 22845 22849
mulS 69 1
law 22851
subst 22815 22816 22783 22850 22852
intro 22853
gen 22854
mp 22786 22813 22855
gen 22856
gen 22857
mp 87 22781 22858
intro 22859
* 2053 5
= 22861 1
* 1 18
* 5 2053
= 22864 1
+ 10037 64
+ 9260 6220
= 22867 1
+ 70 64
+ 148 6220
+ 148 1
= 22870 22871
spec 66 1 2156
spec 65 5 22873
refl 22869
law 22875
subst 22872 64 59 22874 22876
= 22867 21661
spec 65 17 22873
refl 22866
law 22880
subst 22878 10037 70 22879 22881
subst 22868 22869 77 22877 22882
* 5 113
+ 9260 59
= 22884 22885
spec 73 17 16510
spec 22886 5 22887
subst 22865 22866 77 22883 22888
* 2053 1
* 1 2053
= 22890 22891
spec 66 18 2156
spec 22892 1 22893
subst 22862 22863 77 22889 22894
gen 22895
gen 22896
gen 22897
mp 81 22860 22898
intro 22899
* 17 21786
+ 69 220
= 22901 22902
imp 72 22903
all 22904
* 5 18957
+ 59 22793
= 22906 22907
ind 72
* 17 5799
= 22910 1
= 69 1
+ 59 0
+ 69 0
= 22914 22838
refl 22913
law 22916
subst 22915 0 22793 22808 22917
= 1 22914
add0 59
law 22920
subst 22919 22913 59 22921 22917
subst 22912 22913 22907 22918 22922
= 22910 70
refl 22906
law 22925
subst 22924 18957 1 18961 22926
subst 22911 59 22907 22923 22927
mp 22908 22909 22928
* 112 21801
= 22930 1
* 17 9
* 112 21799
= 22933 1
+ 68 17
* 112 18
+ 22936 112
= 22937 1
+ 71 17
+ 586 148
+ 22940 112
= 22941 1
+ 70 17
+ 69 22943
+ 148 112
+ 586 22945
+ 586 1
= 22946 22947
mulS 17 1
law 22949
subst 21501 220 22943 22950 21503
refl 22944
law 22952
subst 22948 22943 220 22951 22953
+ 22940 1
+ 586 22871
= 22955 22956
+ 11113 5
+ 22958 1
+ 11113 8
= 22959 22960
all 22961
spec 23 69 2156
spec 22962 70 22963
spec 22957 17 22964
subst 22942 22944 22902 22954 22965
= 22937 14264
refl 22935
law 22968
subst 22967 68 71 2156 22969
subst 22938 22939 22902 22966 22970
mulS 17 8
law 22972
subst 22934 22935 22902 22971 22973
= 22930 492
refl 22901
law 22976
subst 22975 21786 9 21804 22977
subst 22931 22932 22902 22974 22978
intro 22979
gen 22980
mp 22905 22929 22981
gen 22982
gen 22983
mp 75 22900 22984
intro 22985
= 221 20485
imp 65 22987
all 22988
= 22787 48
ind 65
= 22793 1
* 0 5
= 1 22993
spec 49 1 2156
refl 48
law 22996
subst 22994 48 0 22995 22997
subst 22992 0 48 22998 22798
mp 22990 22991 22999
= 21581 1
= 22825 1
+ 64 5
= 1 13437
spec 62 1 2156
spec 61 5 23005
refl 20485
law 23007
subst 23004 20485 23003 23006 23008
= 22825 42
refl 22823
law 23011
subst 23010 59 64 2156 23012
subst 23002 23003 20485 23009 23013
subst 23001 22823 20485 23014 22830
intro 23015
gen 23016
mp 22989 23000 23017
gen 23018
mp 67 22986 23019
intro 23020
* 6 193
+ 221 193
= 23022 23023
imp 61 23024
all 23025
+ 22787 0
= 20608 23027
ind 61
= 20612 1
+ 22793 0
= 1 23031
add0 22787
law 23033
refl 23027
law 23035
subst 23032 23027 22787 23034 23036
subst 4067 22787 23027 23037 22801
subst 23030 0 23027 23038 20616
mp 23028 23029 23039
* 168 6
= 23041 1
+ 287 168
= 23043 1
+ 60 6
+ 69 5
+ 23046 168
= 23047 1
+ 60 5
s 23049
+ 23046 17
s 23051
= 23052 1
+ 22823 1
s 23054
+ 22825 5
s 23056
= 23057 1
+ 22823 193
+ 22825 6
= 23060 22020
refl 23059
law 23062
subst 23061 22823 221 22833 23063
= 1 23060
addS 22823 1
law 23066
subst 23065 23059 23055 23067 23063
subst 23058 23059 23023 23064 23068
= 23052 193
+ 23046 1
+ 22838 5
= 23071 23072
+ 678 1
+ 22947 5
= 23074 23075
all 23076
spec 29 59 2156
spec 23077 1 23078
spec 23073 5 23079
refl 23050
law 23081
subst 23070 23049 23054 23080 23082
subst 23053 23055 23023 23069 23083
addS 60 5
law 23085
subst 23048 23050 23023 23084 23086
= 23043 22024
subst 23088 58 60 2156 20732
subst 23044 23045 23023 23087 23089
mulS 6 1
law 23091
subst 23042 20730 23023 23090 23092
intro 23093
gen 23094
mp 23026 23040 23095
gen 23096
mp 63 23021 23097
intro 23098
* 51 193
= 23100 193
imp 56 23101
all 23102
* 51 0
= 23104 0
ind 56
mul0 51
law 23107
mp 23105 23106 23108
* 51 6
= 23110 1
+ 55 51
+ 252 51
= 23113 1
+ 55 0
s 23115
+ 252 0
s 23117
= 23118 1
s 55
= 253 193
refl 23120
law 23122
subst 23121 55 1 2156 23123
= 23118 193
add0 55
law 23126
refl 23116
law 23128
subst 23125 23115 55 23127 23129
subst 23119 23120 193 23124 23130
addS 55 0
law 23132
subst 23114 23116 193 23131 23133
mulS 51 1
law 23135
subst 23111 23112 193 23134 23136
intro 23137
gen 23138
mp 23103 23109 23139
mp 57 23099 23140
intro 23141
= 6051 1
+ 22787 1
+ 22793 5
= 23145 1
= 23145 13
refl 23144
law 23148
subst 23147 22787 0 22798 23149
subst 23146 2 1 22769 23150
mulS 1 0
law 23152
subst 23143 23144 1 23151 23153
gen 23154
mp 54 23142 23155
intro 23156
* 0 193
= 23158 0
imp 49 23159
all 23160
* 0 0
= 23162 0
ind 49
mul0 0
law 23165
mp 23163 23164 23166
* 0 6
= 23168 1
+ 48 0
+ 22993 0
= 23171 1
add0 48
law 23173
subst 23172 48 0 2156 23174
mulS 0 1
law 23176
subst 23169 23170 0 23175 23177
intro 23178
gen 23179
mp 23161 23167 23180
mp 50 23157 23181
intro 23182
= 113 25
imp 23184 4781
= 128 8
imp 23186 21514
all 23187
spec 40 17 2156
spec 23188 5 23189
spec 23185 1 23190
= 135 1
= 22077 1
spec 14 5 18953
subst 23193 13 8 23194 2156
subst 23192 42 8 23195 22113
mp 36 23191 23196
intro 23197
gen 23198
gen 23199
gen 23200
mp 47 23183 23201
intro 23202
+ 17 193
= 23204 21786
imp 23205 37
imp 38 23206
all 23207
= 5799 18957
imp 23209 104
ind 38
subst 22749 18957 1 18961 2156
subst 5427 5799 1 23212 22036
intro 23213
mp 23210 23211 23214
= 22072 9
inj 25 8
law 23217
+ 112 6
= 23219 1
subst 23220 21786 9 21804 2156
= 1 23219
addS 17 1
law 23223
refl 23204
law 23225
subst 23222 23204 22072 23224 23226
subst 22075 23204 9 23221 23227
mp 23216 23218 23228
mp 36 2156 23229
intro 23230
intro 23231
gen 23232
mp 23208 23215 23233
gen 23234
gen 23235
mp 41 23203 23236
intro 23237
+ 112 18
= 23239 1
+ 2053 5
= 23241 1
+ 16420 1
+ 17 112
+ 23244 1
= 23245 17109
spec 16370 17 16371
spec 23246 1 23247
= 23241 13
spec 14265 5 14266
refl 19
law 23251
subst 23249 18 16420 23250 23252
subst 23242 23243 31 23248 23253
= 1 23241
+ 2053 1
= 23256 17108
spec 8788 5 8789
spec 23257 1 23258
subst 23255 19 20 23259 23252
subst 23240 19 31 23254 23260
gen 23261
gen 23262
gen 23263
mp 35 23238 23264
intro 23265
+ 17 13
+ 135 17
= 1 23268
spec 8788 1 8789
spec 16369 5 23270
refl 26
law 23272
subst 23269 26 23267 23271 23273
= 23239 113
refl 20
law 23276
subst 23275 8 13 16650 23277
subst 23240 23267 26 23274 23278
subst 23242 20 26 23279 23259
gen 23280
gen 23281
gen 23282
mp 30 23266 23283
intro 23284
+ 18 193
+ 17 21786
= 23286 23287
imp 21 23288
all 23289
+ 8 0
+ 5 18957
= 23291 23292
ind 21
+ 18 0
= 23295 1
= 18 25
= 1 5799
refl 18957
law 23299
subst 23298 18957 1 18961 23300
subst 23297 1 18957 23301 5605
add0 8
law 23303
subst 23296 8 23292 23302 23304
mp 23293 23294 23305
+ 2053 6
= 23307 1
s 19
s 23241
= 23310 1
s 20
s 23239
= 23313 1
+ 17 9
+ 112 21799
= 23316 113
refl 23315
law 23318
subst 23317 9 21786 21807 23319
= 1 23316
addS 17 8
law 23322
subst 23321 23315 23312 23323 23319
subst 23314 23315 23287 23320 23324
= 23310 193
refl 23309
law 23327
subst 23326 19 20 2156 23328
subst 23311 23312 23287 23325 23329
addS 18 1
law 23331
subst 23308 23309 23287 23330 23332
intro 23333
gen 23334
mp 23290 23306 23335
gen 23336
gen 23337
mp 24 23285 23338
intro 23339
= 21786 18899
imp 14 23341
all 23342
= 18957 2
ind 14
= 1 12408
refl 2
law 23347
subst 23346 2 1 22769 23348
subst 21460 1 2 23349 18961
mp 23344 23345 23350
s 13
= 1 18902
spec 11 1 2156
spec 10 5 23354
subst 23353 18899 23352 23355 18973
= 21799 193
refl 9
law 23358
subst 23357 8 13 2156 23359
subst 21800 23352 18899 23356 23360
subst 22032 9 18899 23361 21804
intro 23362
gen 23363
mp 23343 23351 23364
gen 23365
mp 16 23340 23366
intro 23367
+ 6 193
s 21786
= 23369 23370
imp 10 23371
all 23372
+ 193 0
= 23374 18958
ind 10
+ 6 0
= 23377 1
subst 21974 1 18957 23301 21996
add0 193
law 23380
subst 23378 193 18958 23379 23381
mp 23375 23376 23382
+ 168 6
= 23384 1
s 7
s 18905
= 23387 1
s 9
s 21799
= 23390 193
refl 23389
law 23392
subst 23391 9 21786 21807 23393
= 23387 193
refl 23386
law 23396
subst 23395 7 9 2156 23397
subst 23388 23389 23370 23394 23398
addS 6 1
law 23400
subst 23385 23386 23370 23399 23401
intro 23402
gen 23403
mp 23373 23383 23404
gen 23405
mp 12 23368 23406
intro 23407
+ 0 193
= 23409 193
imp 3 23410
all 23411
+ 0 0
= 23413 0
ind 3
mp 23414 23415 5701
+ 0 6
= 23417 1
s 2
s 12408
= 23420 193
refl 23419
law 23422
subst 23421 2 1 2156 23423
addS 0 1
law 23425
subst 23418 23419 193 23424 23426
intro 23427
gen 23428
mp 23412 23416 23429
mp 4 23408 23430"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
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
noncomputable def part8 := take Peanis.Theory.pa part7.rest 8
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 1
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 1
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 8
theorem result11 : part11.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part11.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 8 result8
    (link Peanis.Theory.pa target part8.rest 1 result9
    (link Peanis.Theory.pa target part9.rest 1 result10
    (link Peanis.Theory.pa target part10.rest 8 result11 bodyOk))))))))))))
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((n1 + n2) = n0) → ((((((∀ n5 : Nat, ((((Nat.succ n0) + n5) = n1) → False)) → False) → (n3 = 0)) → ((((∀ n5 : Nat, (((n1 + n5) = n0) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((n1 + n5) = n0) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n0) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ n0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n0) * n10))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n1) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ n1) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n1) * n10))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n5) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n7 * n8) * n3) = n6) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ n0)) + n5) = n1) → False)) → False) → (n4 = 0)) → ((((∀ n5 : Nat, (((n1 + n5) = (Nat.succ n0)) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((n1 + n5) = (Nat.succ n0)) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ n0)) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n10))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n1) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ n1) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n1) * n10))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n5) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n7 * n8) * n4) = n6) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((Nat.succ n2) * n4) = ((Nat.succ n0) * n3)))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((n0 = (n1 + n2)) → (∀ n3 : Nat, (∀ n4 : Nat, ((((((∀ n5 : Nat, ((((Nat.succ n0) + n5) = n1) → False)) → False) → (n3 = 0)) → ((((∀ n5 : Nat, (((n1 + n5) = n0) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((n1 + n5) = n0) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n0) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ n0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n0) * n10))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n1) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ n1) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n1) * n10))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n5) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n7 * n8) * n3) = n6) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n5 : Nat, ((((Nat.succ n0) + n5) = n2) → False)) → False) → (n4 = 0)) → ((((∀ n5 : Nat, (((n2 + n5) = n0) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((n2 + n5) = n0) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n0) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ n0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n0) * n10))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n2) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ n2) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n2) * n10))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n5) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n7 * n8) * n4) = n6) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (n3 = n4))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((n1 + n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, ((((((((∀ n6 : Nat, (((n1 + n6) = n0) → False)) → False) → ((n1 + n2) = n0)) → ((((∀ n6 : Nat, (((n0 + n6) = n1) → False)) → False) → (n2 = 0)) → False)) → False) → ((((((((∀ n6 : Nat, ((((Nat.succ n0) + n6) = n1) → False)) → False) → (n3 = 0)) → ((((∀ n6 : Nat, (((n1 + n6) = n0) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((((n1 + n6) = n0) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n0) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ n0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n0) * n11))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n1) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n1) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n1) * n11))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n6) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n8 * n9) * n3) = n7) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((((∀ n6 : Nat, ((((Nat.succ n0) + n6) = n2) → False)) → False) → (n4 = 0)) → ((((∀ n6 : Nat, (((n2 + n6) = n0) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((((n2 + n6) = n0) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n0) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ n0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n0) * n11))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n2) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n2) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n2) * n11))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n6) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n8 * n9) * n4) = n7) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ n0)) + n6) = n1) → False)) → False) → (n5 = 0)) → ((((∀ n6 : Nat, (((n1 + n6) = (Nat.succ n0)) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((((n1 + n6) = (Nat.succ n0)) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ n0)) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n11))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n1) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n1) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n1) * n11))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n6) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n8 * n9) * n5) = n7) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((Nat.succ n2) * n5) = ((Nat.succ n0) * n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((n1 + n2) = n0) → ((((∃ n5 : Nat, (((Nat.succ n0) + n5) = n1)) → (n3 = 0)) ∧ ((∃ n5 : Nat, ((n1 + n5) = n0)) → (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (((n1 + n5) = n0) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n0)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ n0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n0) * n10))) + n6)))))))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n1)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ n1) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n1) * n10))) + n7)))))))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n5)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)))))))) ∧ (((n7 * n8) * n3) = n6))))))))))) → ((((∃ n5 : Nat, (((Nat.succ (Nat.succ n0)) + n5) = n1)) → (n4 = 0)) ∧ ((∃ n5 : Nat, ((n1 + n5) = (Nat.succ n0))) → (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (((n1 + n5) = (Nat.succ n0)) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ n0))) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n10))) + n6)))))))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n1)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ n1) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n1) * n10))) + n7)))))))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n5)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)))))))) ∧ (((n7 * n8) * n4) = n6))))))))))) → (((Nat.succ n2) * n4) = ((Nat.succ n0) * n3)))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((n0 = (n1 + n2)) → (∀ n3 : Nat, (∀ n4 : Nat, ((((∃ n5 : Nat, (((Nat.succ n0) + n5) = n1)) → (n3 = 0)) ∧ ((∃ n5 : Nat, ((n1 + n5) = n0)) → (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (((n1 + n5) = n0) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n0)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ n0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n0) * n10))) + n6)))))))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n1)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ n1) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n1) * n10))) + n7)))))))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n5)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)))))))) ∧ (((n7 * n8) * n3) = n6))))))))))) → ((((∃ n5 : Nat, (((Nat.succ n0) + n5) = n2)) → (n4 = 0)) ∧ ((∃ n5 : Nat, ((n2 + n5) = n0)) → (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (((n2 + n5) = n0) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n0)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ n0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n0) * n10))) + n6)))))))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n2)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ n2) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n2) * n10))) + n7)))))))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n5)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)))))))) ∧ (((n7 * n8) * n4) = n6))))))))))) → (n3 = n4))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, ((n1 + n2) = n0)) → (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, ((((∃ n6 : Nat, ((n1 + n6) = n0)) → ((n1 + n2) = n0)) ∧ ((∃ n6 : Nat, ((n0 + n6) = n1)) → (n2 = 0))) ∧ ((((∃ n6 : Nat, (((Nat.succ n0) + n6) = n1)) → (n3 = 0)) ∧ ((∃ n6 : Nat, ((n1 + n6) = n0)) → (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (((n1 + n6) = n0) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n0)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ n0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n0) * n11))) + n7)))))))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n1)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n1) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n1) * n11))) + n8)))))))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n6)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)))))))) ∧ (((n8 * n9) * n3) = n7))))))))))) ∧ ((((∃ n6 : Nat, (((Nat.succ n0) + n6) = n2)) → (n4 = 0)) ∧ ((∃ n6 : Nat, ((n2 + n6) = n0)) → (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (((n2 + n6) = n0) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n0)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ n0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n0) * n11))) + n7)))))))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n2)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n2) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n2) * n11))) + n8)))))))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n6)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)))))))) ∧ (((n8 * n9) * n4) = n7))))))))))) ∧ ((((∃ n6 : Nat, (((Nat.succ (Nat.succ n0)) + n6) = n1)) → (n5 = 0)) ∧ ((∃ n6 : Nat, ((n1 + n6) = (Nat.succ n0))) → (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (((n1 + n6) = (Nat.succ n0)) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ n0))) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n11))) + n7)))))))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n1)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n1) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n1) * n11))) + n8)))))))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n6)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)))))))) ∧ (((n8 * n9) * n5) = n7))))))))))) ∧ (((Nat.succ n2) * n5) = ((Nat.succ n0) * n4))))))))))))))) :=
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
