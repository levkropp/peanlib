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


namespace Replay_int_tranche_int_lt_succ_self
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "v n2
v n1
z
+ 1 2
+ 0 3
s 4
v n0
+ 5 6
s 2
+ 0 8
+ 1 9
= 7 10
bot
imp 11 12
all 13
imp 14 12
all 15
all 16"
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
+ 5 25
= 20 26
all 27
all 28
all 29
+ 1 0
+ 5 31
s 32
+ 33 0
s 0
+ 5 35
+ 1 36
= 34 37
+ 5 0
+ 17 39
s 40
+ 41 1
+ 17 35
+ 5 43
= 42 44
bot
imp 45 46
hyp
spec 47 0 48
+ 41 0
= 50 1
+ 35 13
= 1 44
= 44 1
+ 35 5
+ 1 55
+ 35 1
+ 5 57
+ 35 8
= 58 59
spec 29 1 48
spec 28 35 61
spec 60 5 62
= 44 8
+ 1 17
= 25 65
spec 15 5 48
spec 66 35 67
refl 37
law 69
subst 64 36 55 68 70
subst 54 56 52 63 71
subst 53 37 52 72 70
+ 52 0
add0 52
law 75
= 50 31
= 41 1
+ 13 35
+ 5 17
+ 80 35
= 81 1
+ 80 1
= 83 26
spec 23 1 48
spec 22 5 85
spec 84 35 86
subst 82 37 56 71 87
subst 82 56 52 63 88
s 13
= 1 81
+ 13 0
s 92
+ 80 0
s 94
s 1
= 95 96
add0 13
law 98
refl 93
law 100
subst 97 92 13 99 101
addS 13 0
law 103
subst 82 93 90 102 104
refl 79
law 106
subst 91 79 90 105 107
= 41 96
= 40 1
spec 66 1 67
= 40 25
add0 1
law 113
refl 32
law 115
subst 112 31 1 114 116
subst 110 8 13 111 117
refl 33
law 119
subst 109 32 13 118 120
subst 78 90 79 108 121
subst 78 79 52 89 122
refl 34
law 124
subst 77 33 52 123 125
subst 51 74 52 76 126
subst 51 52 37 73 127
mp 38 49 128
intro 129
gen 130
gen 131
intro 132
v n3
+ 134 18
= 135 1
+ 134 17
+ 137 5
= 138 1
+ 17 134
+ 140 1
+ 134 1
+ 17 142
= 141 143
+ 134 5
+ 145 1
+ 134 8
= 146 147
all 148
spec 23 5 48
spec 149 17 150
spec 144 1 151
= 138 13
+ 1 134
= 142 154
spec 15 17 48
spec 155 5 156
refl 19
law 158
subst 153 18 80 157 159
subst 139 83 26 152 160
= 1 138
+ 137 1
+ 134 25
= 163 164
v n4
+ 166 5
+ 167 1
+ 166 8
= 168 169
all 170
spec 23 17 48
spec 171 5 172
spec 165 1 173
subst 162 19 20 174 159
subst 136 19 26 161 175
gen 176
gen 177
gen 178
mp 30 133 179
intro 180
+ 18 96
+ 5 96
+ 17 183
= 182 184
imp 21 185
all 186
+ 8 0
= 188 32
ind 21
+ 18 0
= 191 1
= 18 25
= 1 39
refl 31
law 195
subst 194 31 1 114 196
refl 8
law 198
subst 193 1 31 197 199
add0 8
law 201
subst 192 8 32 200 202
mp 189 190 203
+ 137 6
= 205 1
s 19
s 138
= 208 1
s 20
s 135
= 211 1
+ 17 9
s 18
+ 134 214
= 215 142
+ 17 6
= 1 217
addS 5 1
law 219
refl 183
law 221
subst 218 183 9 220 222
refl 213
law 224
subst 216 9 183 223 225
= 1 215
addS 17 8
law 228
subst 227 213 210 229 225
subst 212 213 184 226 230
= 208 96
refl 207
law 233
subst 232 19 20 48 234
subst 209 210 184 231 235
addS 18 1
law 237
subst 206 207 184 236 238
intro 239
gen 240
mp 187 204 241
gen 242
gen 243
mp 24 181 244
intro 245
+ 96 5
= 183 247
imp 14 248
all 249
= 31 2
ind 14
= 39 1
+ 0 5
= 1 254
spec 3 1 48
refl 2
law 257
subst 255 2 1 256 258
subst 253 1 2 259 114
mp 251 252 260
= 217 1
= 214 1
+ 6 17
= 1 264
spec 11 1 48
spec 10 5 266
refl 247
law 268
subst 265 247 90 267 269
= 214 96
refl 9
law 272
subst 271 8 13 48 273
subst 263 90 247 270 274
subst 262 9 247 275 220
intro 276
gen 277
mp 250 261 278
gen 279
mp 16 246 280
intro 281
+ 6 96
s 183
= 283 284
imp 10 285
all 286
+ 96 0
s 31
= 288 289
ind 10
+ 6 0
= 292 1
= 6 96
refl 96
law 295
subst 294 1 31 197 296
add0 96
law 298
subst 293 96 289 297 299
mp 290 291 300
s 17
+ 302 6
= 303 1
s 7
+ 302 5
s 306
= 307 1
s 9
s 214
= 310 96
refl 309
law 312
subst 311 9 183 223 313
= 307 96
refl 305
law 316
subst 315 7 9 48 317
subst 308 309 284 314 318
addS 6 1
law 320
subst 304 305 284 319 321
intro 322
gen 323
mp 287 301 324
gen 325
mp 12 282 326
intro 327
+ 0 96
= 329 96
imp 3 330
all 331
+ 0 0
= 333 0
ind 3
add0 0
law 336
mp 334 335 337
+ 0 6
= 339 1
s 2
s 254
= 342 96
refl 341
law 344
subst 343 2 1 48 345
addS 0 1
law 347
subst 340 341 96 346 348
intro 349
gen 350
mp 332 338 351
mp 4 328 352"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, ((((Nat.succ (n0 + (n1 + 0))) + n2) = (n1 + (n0 + (Nat.succ 0)))) → False)) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∃ n2 : Nat, (((Nat.succ (n0 + (n1 + 0))) + n2) = (n1 + (n0 + (Nat.succ 0))))))) :=
  Peanis.export_correct verified Peanis.emptyEnv em

#print axioms exportedNegative
#print axioms exported
open Lean in
run_cmd do
  for n in [``exportedNegative, ``exported] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"
end Replay_int_tranche_int_lt_succ_self


namespace Replay_int_tranche_int_neg_eq_neg
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "v n2
v n1
+ 0 1
v n3
v n0
+ 3 4
= 2 5
= 5 2
imp 6 7
all 8
all 9
all 10
all 11"
noncomputable def certificate : Peanis.Proof :=
  peanis_table% "v n0
v n3
v n2
+ 1 2
= 0 3
v n1
+ 2 5
+ 1 0
hyp
refl 6
law 9
subst 4 6 7 8 10
intro 11
gen 12
gen 13
gen 14
gen 15"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((n1 + n2) = (n0 + n3)) → ((n0 + n3) = (n1 + n2))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((n1 + n2) = (n0 + n3)) → ((n0 + n3) = (n1 + n2))))))) :=
  exportedNegative

#print axioms exportedNegative
#print axioms exported
open Lean in
run_cmd do
  for n in [``exportedNegative, ``exported] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"
end Replay_int_tranche_int_neg_eq_neg


namespace Replay_int_tranche_int_neg_nat_succ
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "z
v n0
s 0
+ 1 2
+ 0 3
s 1
+ 0 0
+ 5 6
= 4 7
all 8"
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
s 0
+ 5 17
+ 0 18
= 19 1
+ 17 1
s 1
+ 0 0
+ 22 23
+ 6 23
= 1 25
= 25 1
+ 21 0
add0 21
law 29
+ 21 23
+ 17 5
+ 32 23
+ 32 1
= 33 34
add0 0
law 36
refl 31
law 38
subst 35 23 0 37 39
+ 1 23
= 25 41
= 6 1
+ 1 17
hyp
spec 15 1 45
spec 14 17 46
= 1 18
= 18 1
+ 1 0
s 50
+ 5 0
s 52
= 53 22
add0 1
law 55
refl 51
law 57
subst 54 50 1 56 58
addS 1 0
law 60
subst 49 51 22 59 61
refl 44
law 63
subst 48 44 22 62 64
subst 43 44 21 47 65
refl 24
law 67
subst 42 22 21 66 68
subst 27 31 28 40 69
subst 27 28 21 30 70
subst 26 24 21 71 68
+ 0 21
spec 3 21 45
= 19 2
+ 0 44
refl 76
law 77
subst 75 44 21 47 78
subst 20 73 21 74 79
subst 20 21 24 72 80
gen 81
intro 82
+ 5 22
+ 22 5
= 84 85
imp 14 86
all 87
= 50 2
ind 14
= 52 1
+ 0 5
= 1 92
spec 3 1 45
refl 2
law 95
subst 93 2 1 94 96
subst 91 1 2 97 56
mp 89 90 98
v n2
+ 100 6
= 101 1
+ 100 5
s 103
= 104 1
s 13
+ 6 100
= 1 107
spec 11 1 45
spec 10 5 109
refl 85
law 111
subst 108 85 106 110 112
= 104 22
refl 9
law 115
subst 114 8 13 45 116
subst 105 106 85 113 117
addS 5 1
law 119
subst 102 9 85 118 120
intro 121
gen 122
mp 88 99 123
gen 124
mp 16 83 125
intro 126
+ 6 22
s 84
= 128 129
imp 10 130
all 131
+ 22 0
= 133 51
ind 10
+ 6 0
= 136 1
= 6 22
= 1 52
refl 50
law 140
subst 139 50 1 56 141
refl 22
law 143
subst 138 1 50 142 144
add0 22
law 146
subst 137 22 51 145 147
mp 134 135 148
s 100
+ 150 6
= 151 1
s 7
+ 150 5
s 154
= 155 1
s 9
s 104
= 158 22
= 1 101
refl 84
law 161
subst 160 84 9 120 162
refl 157
law 164
subst 159 9 84 163 165
= 155 22
refl 153
law 168
subst 167 7 9 45 169
subst 156 157 129 166 170
addS 6 1
law 172
subst 152 153 129 171 173
intro 174
gen 175
mp 132 149 176
gen 177
mp 12 127 178
intro 179
+ 0 22
= 181 22
imp 3 182
all 183
= 23 0
ind 3
mp 185 186 37
+ 0 6
= 188 1
s 2
s 92
= 191 22
refl 190
law 193
subst 192 2 1 45 194
addS 0 1
law 196
subst 189 190 22 195 197
intro 198
gen 199
mp 184 187 200
mp 4 180 201"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, ((0 + (n0 + (Nat.succ 0))) = ((Nat.succ n0) + (0 + 0)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported :
    (∀ n0 : Nat, ((0 + (n0 + (Nat.succ 0))) = ((Nat.succ n0) + (0 + 0)))) :=
  exportedNegative

#print axioms exportedNegative
#print axioms exported
open Lean in
run_cmd do
  for n in [``exportedNegative, ``exported] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"
end Replay_int_tranche_int_neg_nat_succ


namespace Replay_int_tranche_int_neg_pred
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "v n0
z
s 1
+ 0 2
v n1
+ 4 1
+ 3 5
+ 5 3
= 6 7
all 8
all 9"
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
+ 5 25
= 20 26
all 27
all 28
all 29
s 0
+ 5 31
+ 17 0
+ 32 33
= 34 1
+ 31 13
+ 5 0
+ 1 31
+ 37 38
+ 33 32
= 1 40
= 40 1
+ 31 1
+ 5 43
+ 31 5
+ 17 45
= 46 1
+ 31 8
+ 31 18
= 49 43
+ 1 17
= 25 51
hyp
spec 15 5 53
spec 52 1 54
refl 48
law 56
subst 50 8 13 55 57
+ 17 43
+ 31 25
= 59 60
v n3
+ 62 8
+ 62 1
+ 5 64
= 63 65
all 66
spec 29 5 53
spec 67 31 68
spec 61 1 69
subst 47 48 36 58 70
+ 5 38
+ 17 32
= 73 25
spec 15 1 53
spec 14 31 75
refl 72
law 77
subst 74 38 43 76 78
+ 1 32
= 40 80
add0 5
law 82
refl 39
law 84
subst 81 37 5 83 85
subst 42 72 44 79 86
subst 42 44 36 71 87
subst 41 39 36 88 85
+ 43 5
+ 45 1
= 91 48
all 92
spec 23 31 53
spec 93 1 94
spec 92 5 95
+ 43 37
+ 45 33
= 98 91
refl 97
law 100
subst 99 37 5 83 101
+ 1 33
= 34 103
+ 38 37
refl 105
law 106
subst 104 38 43 76 107
subst 35 97 90 102 108
subst 35 90 36 96 109
subst 35 36 39 89 110
gen 111
gen 112
intro 113
+ 62 18
= 115 1
+ 62 17
+ 117 5
= 118 1
+ 5 17
+ 120 1
+ 17 62
+ 122 1
+ 17 64
= 123 124
+ 62 5
+ 126 1
= 127 63
all 128
spec 23 5 53
spec 129 17 130
spec 125 1 131
= 118 13
+ 1 62
= 64 134
spec 15 17 53
spec 135 5 136
refl 19
law 138
subst 133 18 120 137 139
subst 119 121 26 132 140
= 1 118
+ 117 1
+ 62 25
= 143 144
v n4
+ 146 5
+ 147 1
+ 146 8
= 148 149
all 150
spec 23 17 53
spec 151 5 152
spec 145 1 153
subst 142 19 20 154 139
subst 116 19 26 141 155
gen 156
gen 157
gen 158
mp 30 114 159
intro 160
s 1
+ 18 162
+ 5 162
+ 17 164
= 163 165
imp 21 166
all 167
+ 8 0
+ 1 0
+ 5 170
= 169 171
ind 21
+ 18 0
= 174 1
= 18 25
= 1 37
add0 1
law 178
refl 170
law 180
subst 177 170 1 179 181
refl 8
law 183
subst 176 1 170 182 184
add0 8
law 186
subst 175 8 171 185 187
mp 172 173 188
+ 117 6
= 190 1
s 19
s 118
= 193 1
s 20
s 115
= 196 1
+ 17 9
s 18
+ 62 199
= 200 64
+ 17 6
= 1 202
addS 5 1
law 204
refl 164
law 206
subst 203 164 9 205 207
refl 198
law 209
subst 201 9 164 208 210
= 1 200
addS 17 8
law 213
subst 212 198 195 214 210
subst 197 198 165 211 215
= 193 162
refl 192
law 218
subst 217 19 20 53 219
subst 194 195 165 216 220
addS 18 1
law 222
subst 191 192 165 221 223
intro 224
gen 225
mp 168 189 226
gen 227
gen 228
mp 24 161 229
intro 230
+ 162 5
= 164 232
imp 14 233
all 234
= 170 2
ind 14
= 37 1
+ 0 5
= 1 239
spec 3 1 53
refl 2
law 242
subst 240 2 1 241 243
subst 238 1 2 244 179
mp 236 237 245
= 202 1
= 199 1
s 13
+ 6 17
= 1 250
spec 11 1 53
spec 10 5 252
refl 232
law 254
subst 251 232 249 253 255
= 199 162
refl 9
law 258
subst 257 8 13 53 259
subst 248 249 232 256 260
subst 247 9 232 261 205
intro 262
gen 263
mp 235 246 264
gen 265
mp 16 231 266
intro 267
+ 6 162
s 164
= 269 270
imp 10 271
all 272
+ 162 0
s 170
= 274 275
ind 10
+ 6 0
= 278 1
= 6 162
refl 162
law 281
subst 280 1 170 182 282
add0 162
law 284
subst 279 162 275 283 285
mp 276 277 286
s 17
+ 288 6
= 289 1
s 7
+ 288 5
s 292
= 293 1
s 9
s 199
= 296 162
refl 295
law 298
subst 297 9 164 208 299
= 293 162
refl 291
law 302
subst 301 7 9 53 303
subst 294 295 270 300 304
addS 6 1
law 306
subst 290 291 270 305 307
intro 308
gen 309
mp 273 287 310
gen 311
mp 12 268 312
intro 313
+ 0 162
= 315 162
imp 3 316
all 317
+ 0 0
= 319 0
ind 3
add0 0
law 322
mp 320 321 323
+ 0 6
= 325 1
s 2
s 239
= 328 162
refl 327
law 330
subst 329 2 1 53 331
addS 0 1
law 333
subst 326 327 162 332 334
intro 335
gen 336
mp 318 324 337
mp 4 314 338"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((n1 + (Nat.succ 0)) + (n0 + 0)) = ((n0 + 0) + (n1 + (Nat.succ 0)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported :
    (∀ n0 : Nat, (∀ n1 : Nat, (((n1 + (Nat.succ 0)) + (n0 + 0)) = ((n0 + 0) + (n1 + (Nat.succ 0)))))) :=
  exportedNegative

#print axioms exportedNegative
#print axioms exported
open Lean in
run_cmd do
  for n in [``exportedNegative, ``exported] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"
end Replay_int_tranche_int_neg_pred


namespace Replay_int_tranche_int_neg_succ
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "v n0
z
+ 0 1
v n1
s 1
+ 3 4
+ 2 5
+ 5 2
= 6 7
all 8
all 9"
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
+ 5 25
= 20 26
all 27
all 28
all 29
+ 5 0
s 0
+ 17 32
+ 31 33
= 34 1
+ 32 13
+ 5 32
+ 1 0
+ 37 38
+ 33 31
= 1 40
= 40 1
+ 32 5
+ 43 1
+ 32 17
+ 45 5
= 46 1
+ 32 8
+ 32 18
+ 32 1
= 49 50
+ 1 17
= 25 52
hyp
spec 15 5 54
spec 53 1 55
refl 48
law 57
subst 51 8 13 56 58
+ 45 1
+ 32 25
= 60 61
= 44 48
all 63
spec 23 32 54
spec 64 5 65
spec 62 1 66
subst 47 48 36 59 67
+ 43 38
+ 45 31
= 70 60
add0 1
law 72
refl 69
law 74
subst 71 38 1 73 75
+ 1 31
= 40 77
spec 53 32 55
refl 39
law 80
subst 78 37 43 79 81
subst 42 69 44 76 82
subst 42 44 36 68 83
subst 41 39 36 84 81
+ 1 43
+ 5 50
= 87 48
spec 29 1 54
spec 28 32 89
spec 88 5 90
+ 1 37
+ 5 33
= 93 8
refl 92
law 95
subst 94 37 43 79 96
+ 1 33
= 34 98
+ 38 37
refl 100
law 101
subst 99 38 1 73 102
subst 35 92 86 97 103
subst 35 86 36 91 104
subst 35 36 39 85 105
gen 106
gen 107
intro 108
v n3
+ 110 18
= 111 1
+ 110 17
+ 113 5
= 114 1
+ 5 17
+ 116 1
+ 17 110
+ 118 1
+ 110 1
+ 17 120
= 119 121
+ 110 5
+ 123 1
+ 110 8
= 124 125
all 126
spec 23 5 54
spec 127 17 128
spec 122 1 129
= 114 13
+ 1 110
= 120 132
spec 15 17 54
spec 133 5 134
refl 19
law 136
subst 131 18 116 135 137
subst 115 117 26 130 138
= 1 114
+ 113 1
+ 110 25
= 141 142
v n4
+ 144 5
+ 145 1
+ 144 8
= 146 147
all 148
spec 23 17 54
spec 149 5 150
spec 143 1 151
subst 140 19 20 152 137
subst 112 19 26 139 153
gen 154
gen 155
gen 156
mp 30 109 157
intro 158
s 1
+ 18 160
+ 5 160
+ 17 162
= 161 163
imp 21 164
all 165
+ 8 0
+ 5 38
= 167 168
ind 21
+ 18 0
= 171 1
= 18 25
= 1 31
refl 38
law 175
subst 174 38 1 73 176
refl 8
law 178
subst 173 1 38 177 179
add0 8
law 181
subst 172 8 168 180 182
mp 169 170 183
+ 113 6
= 185 1
s 19
s 114
= 188 1
s 20
s 111
= 191 1
+ 17 9
s 18
+ 110 194
= 195 120
+ 17 6
= 1 197
addS 5 1
law 199
refl 162
law 201
subst 198 162 9 200 202
refl 193
law 204
subst 196 9 162 203 205
= 1 195
addS 17 8
law 208
subst 207 193 190 209 205
subst 192 193 163 206 210
= 188 160
refl 187
law 213
subst 212 19 20 54 214
subst 189 190 163 211 215
addS 18 1
law 217
subst 186 187 163 216 218
intro 219
gen 220
mp 166 184 221
gen 222
gen 223
mp 24 159 224
intro 225
+ 160 5
= 162 227
imp 14 228
all 229
= 38 2
ind 14
= 31 1
+ 0 5
= 1 234
spec 3 1 54
refl 2
law 237
subst 235 2 1 236 238
subst 233 1 2 239 73
mp 231 232 240
= 197 1
= 194 1
s 13
+ 6 17
= 1 245
spec 11 1 54
spec 10 5 247
refl 227
law 249
subst 246 227 244 248 250
= 194 160
refl 9
law 253
subst 252 8 13 54 254
subst 243 244 227 251 255
subst 242 9 227 256 200
intro 257
gen 258
mp 230 241 259
gen 260
mp 16 226 261
intro 262
+ 6 160
s 162
= 264 265
imp 10 266
all 267
+ 160 0
s 38
= 269 270
ind 10
+ 6 0
= 273 1
= 6 160
refl 160
law 276
subst 275 1 38 177 277
add0 160
law 279
subst 274 160 270 278 280
mp 271 272 281
s 17
+ 283 6
= 284 1
s 7
+ 283 5
s 287
= 288 1
s 9
s 194
= 291 160
refl 290
law 293
subst 292 9 162 203 294
= 288 160
refl 286
law 297
subst 296 7 9 54 298
subst 289 290 265 295 299
addS 6 1
law 301
subst 285 286 265 300 302
intro 303
gen 304
mp 268 282 305
gen 306
mp 12 263 307
intro 308
+ 0 160
= 310 160
imp 3 311
all 312
+ 0 0
= 314 0
ind 3
add0 0
law 317
mp 315 316 318
+ 0 6
= 320 1
s 2
s 234
= 323 160
refl 322
law 325
subst 324 2 1 54 326
addS 0 1
law 328
subst 321 322 160 327 329
intro 330
gen 331
mp 313 319 332
mp 4 309 333"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((n1 + 0) + (n0 + (Nat.succ 0))) = ((n0 + (Nat.succ 0)) + (n1 + 0))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported :
    (∀ n0 : Nat, (∀ n1 : Nat, (((n1 + 0) + (n0 + (Nat.succ 0))) = ((n0 + (Nat.succ 0)) + (n1 + 0))))) :=
  exportedNegative

#print axioms exportedNegative
#print axioms exported
open Lean in
run_cmd do
  for n in [``exportedNegative, ``exported] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"
end Replay_int_tranche_int_neg_succ


namespace Replay_int_tranche_int_nsmul_eq_mul
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "v n2
v n1
* 0 1
z
v n0
* 3 4
+ 2 5
* 3 1
* 0 4
+ 7 8
+ 6 9
+ 9 6
= 10 11
all 12
all 13
all 14"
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
v n3
* 44 17
* 0 5
+ 45 46
* 0 17
* 44 5
+ 48 49
+ 47 50
= 51 1
* 1 17
* 5 17
+ 53 54
* 17 1
+ 46 56
* 17 5
+ 58 31
+ 57 59
+ 50 47
= 1 61
= 61 1
+ 53 59
* 5 44
+ 65 47
+ 65 1
= 66 67
= 47 1
+ 54 0
add0 54
law 71
+ 54 31
* 17 44
+ 74 46
+ 74 1
= 75 76
hyp
spec 32 1 78
refl 73
law 80
subst 77 31 0 79 81
+ 1 46
= 47 83
* 44 1
* 1 44
= 85 86
spec 42 17 78
spec 87 5 88
refl 59
law 90
subst 84 58 54 89 91
subst 69 73 70 82 92
subst 69 70 54 72 93
refl 64
law 95
subst 68 59 54 94 96
+ 1 47
= 61 98
= 50 1
+ 0 53
spec 3 53 78
+ 0 56
+ 0 49
= 104 2
spec 87 1 88
refl 103
law 107
subst 105 56 53 106 108
+ 1 49
= 50 110
spec 32 5 78
refl 57
law 113
subst 111 46 0 112 114
subst 100 103 101 109 115
subst 100 101 53 102 116
refl 60
law 118
subst 99 57 53 117 119
subst 63 64 55 97 120
subst 62 60 55 121 119
+ 54 53
+ 1 74
= 76 124
spec 15 54 78
spec 125 53 126
+ 54 57
+ 74 50
= 129 76
refl 128
law 131
subst 130 57 53 117 132
+ 1 50
= 51 134
+ 59 57
refl 136
law 137
subst 135 59 54 94 138
subst 52 128 123 133 139
subst 52 123 55 127 140
subst 52 55 60 122 141
gen 142
gen 143
gen 144
intro 145
s 1
* 5 147
* 147 5
= 148 149
imp 41 150
all 151
* 1 0
= 153 31
ind 41
* 5 0
= 156 1
= 1 46
refl 31
law 159
subst 158 31 0 79 160
mul0 1
law 162
subst 157 0 31 161 163
mp 154 155 164
* 17 6
= 166 1
+ 35 5
+ 58 17
= 169 1
+ 40 5
* 6 17
= 1 172
spec 38 1 78
spec 37 5 174
refl 149
law 176
subst 173 149 171 175 177
+ 1 17
= 169 179
refl 168
law 181
subst 180 35 40 78 182
subst 170 171 149 178 183
mulS 5 1
law 185
subst 167 168 149 184 186
intro 187
gen 188
mp 152 165 189
gen 190
mp 43 146 191
intro 192
* 6 147
+ 148 147
= 194 195
imp 37 196
all 197
* 147 0
+ 153 0
= 199 200
ind 37
* 6 0
= 203 1
= 0 1
+ 156 0
= 1 206
add0 153
law 208
refl 200
law 210
subst 207 200 153 209 211
= 1 156
refl 153
law 214
subst 213 153 0 163 215
subst 205 153 200 212 216
mul0 147
law 218
subst 204 0 200 217 219
mp 201 202 220
s 17
* 222 6
= 223 1
+ 34 6
* 222 5
+ 226 222
= 227 1
+ 36 6
+ 58 5
+ 230 222
= 231 1
+ 36 5
s 233
+ 230 17
s 235
= 236 1
+ 168 1
s 238
+ 169 5
s 240
= 241 1
+ 168 147
+ 169 6
+ 1 6
= 244 245
= 1 166
refl 148
law 248
subst 247 148 168 186 249
refl 243
law 251
subst 246 168 148 250 252
= 1 244
addS 168 1
law 255
subst 254 243 239 256 252
subst 242 243 195 253 257
= 236 147
+ 230 1
+ 58 1
+ 261 5
= 260 262
+ 45 5
+ 264 1
+ 45 1
+ 266 5
= 265 267
all 268
spec 29 35 78
spec 269 1 270
spec 263 5 271
refl 234
law 273
subst 259 233 238 272 274
subst 237 239 195 258 275
addS 36 5
law 277
subst 232 234 195 276 278
+ 1 222
= 227 280
refl 225
law 282
subst 281 34 36 78 283
subst 228 229 195 279 284
mulS 6 1
law 286
subst 224 225 195 285 287
intro 288
gen 289
mp 198 221 290
gen 291
mp 39 193 292
intro 293
* 0 147
= 295 0
imp 32 296
all 297
* 0 0
= 299 0
ind 32
mul0 0
law 302
mp 300 301 303
* 0 6
= 305 1
+ 31 0
+ 46 0
= 308 1
add0 31
law 310
subst 309 31 0 78 311
mulS 0 1
law 313
subst 306 307 0 312 314
intro 315
gen 316
mp 298 304 317
mp 33 294 318
intro 319
+ 44 17
+ 321 5
= 322 1
+ 44 18
= 324 1
+ 17 13
+ 44 5
+ 327 17
= 1 328
+ 327 1
+ 44 8
= 330 331
v n4
+ 333 5
+ 334 1
+ 333 8
= 335 336
all 337
spec 23 17 78
spec 338 1 339
spec 332 5 340
refl 26
law 342
subst 329 26 326 341 343
+ 44 1
= 324 345
= 25 179
spec 15 5 78
spec 347 1 348
refl 20
law 350
subst 346 8 13 349 351
subst 325 326 26 344 352
+ 321 1
+ 44 25
= 354 355
spec 338 5 339
spec 356 1 357
subst 323 20 26 353 358
gen 359
gen 360
gen 361
mp 30 320 362
intro 363
+ 18 147
+ 5 147
+ 17 366
= 365 367
imp 21 368
all 369
+ 8 0
+ 1 0
+ 5 372
= 371 373
ind 21
+ 18 0
= 376 1
= 18 25
+ 5 0
= 1 379
add0 1
law 381
refl 372
law 383
subst 380 372 1 382 384
refl 8
law 386
subst 378 1 372 385 387
add0 8
law 389
subst 377 8 373 388 390
mp 374 375 391
+ 321 6
= 393 1
s 19
s 322
= 396 1
s 20
s 324
= 399 1
+ 17 9
s 18
+ 44 402
= 403 345
+ 17 6
= 1 405
addS 5 1
law 407
refl 366
law 409
subst 406 366 9 408 410
refl 401
law 412
subst 404 9 366 411 413
= 1 403
addS 17 8
law 416
subst 415 401 398 417 413
subst 400 401 367 414 418
= 396 147
refl 395
law 421
subst 420 19 20 78 422
subst 397 398 367 419 423
addS 18 1
law 425
subst 394 395 367 424 426
intro 427
gen 428
mp 370 392 429
gen 430
gen 431
mp 24 364 432
intro 433
+ 147 5
= 366 435
imp 14 436
all 437
= 372 2
ind 14
= 379 1
+ 0 5
= 1 442
spec 3 1 78
refl 2
law 445
subst 443 2 1 444 446
subst 441 1 2 447 382
mp 439 440 448
= 405 1
= 402 1
s 13
+ 6 17
= 1 453
spec 11 1 78
spec 10 5 455
refl 435
law 457
subst 454 435 452 456 458
= 402 147
refl 9
law 461
subst 460 8 13 78 462
subst 451 452 435 459 463
subst 450 9 435 464 408
intro 465
gen 466
mp 438 449 467
gen 468
mp 16 434 469
intro 470
+ 6 147
s 366
= 472 473
imp 10 474
all 475
+ 147 0
s 372
= 477 478
ind 10
+ 6 0
= 481 1
= 6 147
refl 147
law 484
subst 483 1 372 385 485
add0 147
law 487
subst 482 147 478 486 488
mp 479 480 489
+ 222 6
= 491 1
s 7
+ 222 5
s 494
= 495 1
s 9
s 402
= 498 147
refl 497
law 500
subst 499 9 366 411 501
= 495 147
refl 493
law 504
subst 503 7 9 78 505
subst 496 497 473 502 506
addS 6 1
law 508
subst 492 493 473 507 509
intro 510
gen 511
mp 476 490 512
gen 513
mp 12 471 514
intro 515
+ 0 147
= 517 147
imp 3 518
all 519
+ 0 0
= 521 0
ind 3
add0 0
law 524
mp 522 523 525
+ 0 6
= 527 1
s 2
s 442
= 530 147
refl 529
law 532
subst 531 2 1 78 533
addS 0 1
law 535
subst 528 529 147 534 536
intro 537
gen 538
mp 520 526 539
mp 4 516 540"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((n0 * n1) + (0 * n2)) + ((0 * n1) + (n0 * n2))) = (((0 * n1) + (n0 * n2)) + ((n0 * n1) + (0 * n2))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((n0 * n1) + (0 * n2)) + ((0 * n1) + (n0 * n2))) = (((0 * n1) + (n0 * n2)) + ((n0 * n1) + (0 * n2))))))) :=
  exportedNegative

#print axioms exportedNegative
#print axioms exported
open Lean in
run_cmd do
  for n in [``exportedNegative, ``exported] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"
end Replay_int_tranche_int_nsmul_eq_mul


namespace Replay_int_tranche_int_ofnat_add_negsucc_of_ge
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "v n1
s 0
v n0
+ 1 2
z
+ 3 4
+ 5 4
+ 4 4
+ 7 1
+ 8 2
= 6 9
all 10
all 11"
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
s 17
+ 25 5
+ 26 0
+ 27 0
= 28 1
s 0
+ 30 13
+ 0 0
+ 32 6
+ 33 1
+ 32 25
+ 35 5
= 1 36
= 36 1
+ 30 5
+ 39 1
+ 30 17
+ 41 5
= 42 1
+ 30 8
+ 30 18
+ 30 1
= 45 46
+ 17 1
+ 1 17
= 48 49
hyp
spec 15 5 51
spec 50 1 52
refl 44
law 54
subst 47 8 13 53 55
+ 41 1
+ 30 48
= 57 58
= 40 44
all 60
spec 23 30 51
spec 61 5 62
spec 59 1 63
subst 43 44 31 56 64
= 36 13
= 35 1
+ 0 39
spec 3 39 51
+ 0 6
+ 0 25
= 71 2
= 25 1
+ 5 30
spec 50 30 52
+ 17 30
= 1 76
= 76 1
+ 5 0
s 79
+ 17 0
s 81
s 1
= 82 83
add0 5
law 85
refl 80
law 87
subst 84 79 5 86 88
addS 5 0
law 90
subst 78 80 6 89 91
refl 74
law 93
subst 77 74 6 92 94
subst 73 74 39 75 95
refl 70
law 97
subst 72 6 39 96 98
+ 1 25
= 35 100
add0 0
law 102
refl 33
law 104
subst 101 32 0 103 105
subst 67 70 68 99 106
subst 67 68 39 69 107
refl 34
law 109
subst 66 33 39 108 110
subst 38 40 31 65 111
subst 37 34 31 112 110
+ 31 0
add0 31
law 115
+ 1 0
= 28 117
+ 7 0
= 27 1
= 27 117
= 26 1
= 26 13
refl 7
law 124
subst 123 6 39 96 125
subst 122 40 31 65 126
refl 119
law 128
subst 121 7 31 127 129
subst 120 114 31 116 130
+ 119 0
refl 132
law 133
subst 118 119 31 131 134
subst 29 114 31 116 135
subst 29 31 34 113 136
gen 137
gen 138
intro 139
+ 18 83
+ 5 83
+ 17 142
= 141 143
imp 21 144
all 145
+ 8 0
+ 5 117
= 147 148
ind 21
+ 18 0
= 151 1
= 18 48
= 1 79
add0 1
law 155
refl 117
law 157
subst 154 117 1 156 158
refl 8
law 160
subst 153 1 117 159 161
add0 8
law 163
subst 152 8 148 162 164
mp 149 150 165
v n3
+ 167 17
+ 168 6
= 169 1
s 19
+ 168 5
s 172
= 173 1
s 20
+ 167 18
s 176
= 177 1
+ 17 9
s 18
+ 167 180
+ 167 1
= 181 182
+ 17 6
= 1 184
addS 5 1
law 186
refl 142
law 188
subst 185 142 9 187 189
refl 179
law 191
subst 183 9 142 190 192
= 1 181
addS 17 8
law 195
subst 194 179 175 196 192
subst 178 179 143 193 197
= 173 83
refl 171
law 200
subst 199 19 20 51 201
subst 174 175 143 198 202
addS 18 1
law 204
subst 170 171 143 203 205
intro 206
gen 207
mp 146 166 208
gen 209
gen 210
mp 24 140 211
intro 212
+ 83 5
= 142 214
imp 14 215
all 216
= 117 2
ind 14
= 79 1
+ 0 5
= 1 221
spec 3 1 51
refl 2
law 224
subst 222 2 1 223 225
subst 220 1 2 226 156
mp 218 219 227
= 184 1
= 180 1
s 13
+ 6 17
= 1 232
spec 11 1 51
spec 10 5 234
refl 214
law 236
subst 233 214 231 235 237
= 180 83
refl 9
law 240
subst 239 8 13 51 241
subst 230 231 214 238 242
subst 229 9 214 243 187
intro 244
gen 245
mp 217 228 246
gen 247
mp 16 213 248
intro 249
+ 6 83
s 142
= 251 252
imp 10 253
all 254
+ 83 0
s 117
= 256 257
ind 10
+ 6 0
= 260 1
= 6 83
refl 83
law 263
subst 262 1 117 159 264
add0 83
law 266
subst 261 83 257 265 267
mp 258 259 268
+ 25 6
= 270 1
s 7
s 26
= 273 1
s 9
s 180
= 276 83
refl 275
law 278
subst 277 9 142 190 279
= 273 83
refl 272
law 282
subst 281 7 9 51 283
subst 274 275 252 280 284
addS 6 1
law 286
subst 271 272 252 285 287
intro 288
gen 289
mp 255 269 290
gen 291
mp 12 250 292
intro 293
+ 0 83
= 295 83
imp 3 296
all 297
= 32 0
ind 3
mp 299 300 103
= 70 1
s 2
s 221
= 304 83
refl 303
law 306
subst 305 2 1 51 307
addS 0 1
law 309
subst 302 303 83 308 310
intro 311
gen 312
mp 298 301 313
mp 4 294 314"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((((Nat.succ n0) + n1) + 0) + 0) = (((0 + 0) + (Nat.succ n0)) + n1)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported :
    (∀ n0 : Nat, (∀ n1 : Nat, (((((Nat.succ n0) + n1) + 0) + 0) = (((0 + 0) + (Nat.succ n0)) + n1)))) :=
  exportedNegative

#print axioms exportedNegative
#print axioms exported
open Lean in
run_cmd do
  for n in [``exportedNegative, ``exported] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"
end Replay_int_tranche_int_ofnat_add_negsucc_of_ge


namespace Replay_int_tranche_int_ofnat_injective
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "v n1
z
+ 0 1
v n0
+ 1 3
= 2 4
= 0 3
imp 5 6
all 7
all 8"
noncomputable def certificate : Peanis.Proof :=
  peanis_table% "z
v n0
+ 0 1
= 2 1
all 3
v n2
= 5 1
v n1
+ 7 0
+ 5 0
= 9 1
hyp
spec 3 1 11
subst 10 2 1 12 11
= 1 9
add0 7
law 15
refl 8
law 17
subst 14 8 7 16 18
subst 6 8 1 13 19
intro 20
gen 21
gen 22
intro 23
s 1
+ 0 25
= 26 25
imp 3 27
all 28
+ 0 0
= 30 0
ind 3
add0 0
law 33
mp 31 32 34
s 7
+ 0 36
= 37 1
s 2
+ 0 7
s 40
= 41 25
refl 39
law 43
subst 42 2 1 11 44
addS 0 1
law 46
subst 38 39 25 45 47
intro 48
gen 49
mp 29 35 50
mp 4 24 51"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((n0 + 0) = (0 + n1)) → (n0 = n1)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported :
    (∀ n0 : Nat, (∀ n1 : Nat, (((n0 + 0) = (0 + n1)) → (n0 = n1)))) :=
  exportedNegative

#print axioms exportedNegative
#print axioms exported
open Lean in
run_cmd do
  for n in [``exportedNegative, ``exported] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"
end Replay_int_tranche_int_ofnat_injective


namespace Replay_int_tranche_int_pred_nat_succ
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "v n0
s 0
z
+ 1 2
+ 3 2
s 2
+ 2 5
+ 6 0
= 4 7
all 8"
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
+ 6 0
+ 17 0
= 18 1
s 0
+ 20 1
+ 0 20
+ 22 1
+ 22 5
= 1 24
= 24 13
hyp
spec 3 20 27
refl 23
law 29
subst 26 22 20 28 30
subst 25 23 21 31 30
+ 21 0
add0 21
law 34
+ 1 0
= 18 36
s 1
+ 38 0
= 17 1
= 17 36
= 6 1
+ 1 20
spec 15 1 27
spec 14 20 44
+ 5 20
= 1 46
= 46 1
s 36
+ 5 0
s 50
= 51 38
add0 1
law 53
refl 49
law 55
subst 52 36 1 54 56
addS 1 0
law 58
subst 48 49 38 57 59
refl 43
law 61
subst 47 43 38 60 62
subst 42 43 21 45 63
refl 39
law 65
subst 41 38 21 64 66
subst 40 33 21 35 67
+ 39 0
refl 69
law 70
subst 37 39 21 68 71
subst 19 33 21 35 72
subst 19 21 23 32 73
gen 74
intro 75
+ 5 38
+ 38 5
= 77 78
imp 14 79
all 80
= 36 2
ind 14
= 50 1
+ 0 5
= 1 85
spec 3 1 27
refl 2
law 88
subst 86 2 1 87 89
subst 84 1 2 90 54
mp 82 83 91
v n2
+ 93 6
= 94 1
+ 93 5
s 96
= 97 1
s 13
+ 6 93
= 1 100
spec 11 1 27
spec 10 5 102
refl 78
law 104
subst 101 78 99 103 105
= 97 38
refl 9
law 108
subst 107 8 13 27 109
subst 98 99 78 106 110
addS 5 1
law 112
subst 95 9 78 111 113
intro 114
gen 115
mp 81 92 116
gen 117
mp 16 76 118
intro 119
+ 6 38
s 77
= 121 122
imp 10 123
all 124
= 39 49
ind 10
= 6 38
= 1 50
refl 36
law 130
subst 129 36 1 54 131
refl 38
law 133
subst 128 1 36 132 134
add0 38
law 136
subst 40 38 49 135 137
mp 126 127 138
s 93
+ 140 6
= 141 1
s 7
+ 140 5
s 144
= 145 1
s 9
s 97
= 148 38
= 1 94
refl 77
law 151
subst 150 77 9 113 152
refl 147
law 154
subst 149 9 77 153 155
= 145 38
refl 143
law 158
subst 157 7 9 27 159
subst 146 147 122 156 160
addS 6 1
law 162
subst 142 143 122 161 163
intro 164
gen 165
mp 125 139 166
gen 167
mp 12 120 168
intro 169
+ 0 38
= 171 38
imp 3 172
all 173
+ 0 0
= 175 0
ind 3
add0 0
law 178
mp 176 177 179
+ 0 6
= 181 1
s 2
s 85
= 184 38
refl 183
law 186
subst 185 2 1 27 187
addS 0 1
law 189
subst 182 183 38 188 190
intro 191
gen 192
mp 174 180 193
mp 4 170 194"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, ((((Nat.succ n0) + 0) + 0) = ((0 + (Nat.succ 0)) + n0))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported :
    (∀ n0 : Nat, ((((Nat.succ n0) + 0) + 0) = ((0 + (Nat.succ 0)) + n0))) :=
  exportedNegative

#print axioms exportedNegative
#print axioms exported
open Lean in
run_cmd do
  for n in [``exportedNegative, ``exported] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"
end Replay_int_tranche_int_pred_nat_succ


namespace Replay_int_tranche_int_pred_neg_pred
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "v n0
z
s 1
+ 0 2
+ 3 1
v n1
+ 4 5
+ 5 1
+ 7 2
+ 8 0
= 6 9
all 10
all 11"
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
s 0
+ 5 25
+ 26 0
+ 27 17
= 28 1
+ 25 13
+ 5 0
+ 31 25
+ 32 1
+ 17 0
+ 34 25
+ 35 5
= 1 36
= 36 1
+ 25 5
+ 39 1
+ 25 17
+ 41 5
= 42 1
+ 25 8
+ 25 18
+ 25 1
= 45 46
+ 17 1
+ 1 17
= 48 49
hyp
spec 15 5 51
spec 50 1 52
refl 44
law 54
subst 47 8 13 53 55
+ 41 1
+ 25 48
= 57 58
= 40 44
all 60
spec 23 25 51
spec 61 5 62
spec 59 1 63
subst 43 44 30 56 64
= 36 13
= 35 1
spec 50 25 52
+ 1 25
= 35 69
add0 5
law 71
refl 32
law 73
subst 70 31 5 72 74
subst 67 26 39 68 75
refl 33
law 77
subst 66 32 39 76 78
subst 38 40 30 65 79
subst 37 33 30 80 78
+ 46 5
spec 61 1 62
spec 60 5 83
= 28 49
+ 69 0
= 27 1
+ 46 0
add0 46
law 89
+ 1 0
= 27 91
spec 15 1 51
spec 14 25 93
refl 86
law 95
subst 92 69 46 94 96
subst 87 88 46 90 97
+ 86 5
refl 99
law 100
subst 85 86 46 98 101
subst 29 82 30 84 102
subst 29 30 33 81 103
gen 104
gen 105
intro 106
s 1
+ 18 108
+ 5 108
+ 17 110
= 109 111
imp 21 112
all 113
+ 8 0
+ 5 91
= 115 116
ind 21
+ 18 0
= 119 1
= 18 48
= 1 31
add0 1
law 123
refl 91
law 125
subst 122 91 1 124 126
refl 8
law 128
subst 121 1 91 127 129
add0 8
law 131
subst 120 8 116 130 132
mp 117 118 133
v n3
+ 135 17
+ 136 6
= 137 1
s 19
+ 136 5
s 140
= 141 1
s 20
+ 135 18
s 144
= 145 1
+ 17 9
s 18
+ 135 148
+ 135 1
= 149 150
+ 17 6
= 1 152
addS 5 1
law 154
refl 110
law 156
subst 153 110 9 155 157
refl 147
law 159
subst 151 9 110 158 160
= 1 149
addS 17 8
law 163
subst 162 147 143 164 160
subst 146 147 111 161 165
= 141 108
refl 139
law 168
subst 167 19 20 51 169
subst 142 143 111 166 170
addS 18 1
law 172
subst 138 139 111 171 173
intro 174
gen 175
mp 114 134 176
gen 177
gen 178
mp 24 107 179
intro 180
+ 108 5
= 110 182
imp 14 183
all 184
= 91 2
ind 14
= 31 1
+ 0 5
= 1 189
spec 3 1 51
refl 2
law 192
subst 190 2 1 191 193
subst 188 1 2 194 124
mp 186 187 195
= 152 1
= 148 1
s 13
+ 6 17
= 1 200
spec 11 1 51
spec 10 5 202
refl 182
law 204
subst 201 182 199 203 205
= 148 108
refl 9
law 208
subst 207 8 13 51 209
subst 198 199 182 206 210
subst 197 9 182 211 155
intro 212
gen 213
mp 185 196 214
gen 215
mp 16 181 216
intro 217
+ 6 108
s 110
= 219 220
imp 10 221
all 222
+ 108 0
s 91
= 224 225
ind 10
+ 6 0
= 228 1
= 6 108
refl 108
law 231
subst 230 1 91 127 232
add0 108
law 234
subst 229 108 225 233 235
mp 226 227 236
s 17
+ 238 6
= 239 1
s 7
+ 238 5
s 242
= 243 1
s 9
s 148
= 246 108
refl 245
law 248
subst 247 9 110 158 249
= 243 108
refl 241
law 252
subst 251 7 9 51 253
subst 244 245 220 250 254
addS 6 1
law 256
subst 240 241 220 255 257
intro 258
gen 259
mp 223 237 260
gen 261
mp 12 218 262
intro 263
+ 0 108
= 265 108
imp 3 266
all 267
+ 0 0
= 269 0
ind 3
add0 0
law 272
mp 270 271 273
+ 0 6
= 275 1
s 2
s 189
= 278 108
refl 277
law 280
subst 279 2 1 51 281
addS 0 1
law 283
subst 276 277 108 282 284
intro 285
gen 286
mp 268 274 287
mp 4 264 288"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, ((((n1 + (Nat.succ 0)) + 0) + n0) = (((n0 + 0) + (Nat.succ 0)) + n1)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported :
    (∀ n0 : Nat, (∀ n1 : Nat, ((((n1 + (Nat.succ 0)) + 0) + n0) = (((n0 + 0) + (Nat.succ 0)) + n1)))) :=
  exportedNegative

#print axioms exportedNegative
#print axioms exported
open Lean in
run_cmd do
  for n in [``exportedNegative, ``exported] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"
end Replay_int_tranche_int_pred_neg_pred


namespace Replay_int_tranche_int_pred_self_lt
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "v n2
z
+ 0 1
v n1
+ 2 3
s 4
v n0
+ 5 6
s 1
+ 3 8
+ 9 0
= 7 10
bot
imp 11 12
all 13
imp 14 12
all 15
all 16"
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
+ 5 25
= 20 26
all 27
all 28
all 29
+ 5 0
+ 31 1
s 32
+ 33 0
s 0
+ 1 35
+ 36 5
= 34 37
+ 17 0
+ 39 5
s 40
+ 41 1
+ 5 35
+ 43 17
= 42 44
bot
imp 45 46
hyp
spec 47 0 48
+ 41 0
= 50 1
+ 35 13
= 1 44
= 44 1
+ 35 1
+ 55 5
+ 35 5
+ 57 1
+ 35 8
= 58 59
all 60
spec 23 35 48
spec 61 1 62
spec 60 5 63
+ 1 17
= 44 65
spec 15 1 48
spec 14 35 67
refl 37
law 69
subst 66 36 55 68 70
subst 54 56 52 64 71
subst 53 37 52 72 70
+ 52 0
add0 52
law 75
+ 1 0
= 50 77
= 41 1
+ 13 35
+ 5 17
+ 81 35
= 82 1
+ 1 57
+ 5 55
= 85 59
spec 29 1 48
spec 28 35 87
spec 86 5 88
+ 1 43
+ 17 35
+ 5 91
= 92 8
= 25 65
spec 15 5 48
spec 94 35 95
refl 90
law 97
subst 93 43 57 96 98
+ 81 1
= 100 26
spec 23 1 48
spec 22 5 102
spec 101 35 103
subst 83 90 84 99 104
subst 83 84 52 89 105
s 13
= 1 82
+ 13 0
s 109
+ 81 0
s 111
s 1
= 112 113
add0 13
law 115
refl 110
law 117
subst 114 109 13 116 118
addS 13 0
law 120
subst 83 110 107 119 121
refl 80
law 123
subst 108 80 107 122 124
= 41 113
= 40 1
spec 94 1 95
= 40 13
add0 5
law 130
refl 32
law 132
subst 129 31 5 131 133
subst 127 8 13 128 134
refl 33
law 136
subst 126 32 13 135 137
subst 79 107 80 125 138
subst 79 80 52 106 139
refl 34
law 141
subst 78 33 52 140 142
subst 51 74 52 76 143
subst 51 52 37 73 144
mp 38 49 145
intro 146
gen 147
gen 148
intro 149
v n3
+ 151 18
= 152 1
+ 151 17
+ 154 5
= 155 1
+ 17 151
+ 157 1
+ 151 1
+ 17 159
= 158 160
+ 151 5
+ 162 1
+ 151 8
= 163 164
all 165
spec 23 5 48
spec 166 17 167
spec 161 1 168
= 155 13
+ 1 151
= 159 171
spec 15 17 48
spec 172 5 173
refl 19
law 175
subst 170 18 81 174 176
subst 156 100 26 169 177
= 1 155
+ 154 1
+ 151 25
= 180 181
v n4
+ 183 5
+ 184 1
+ 183 8
= 185 186
all 187
spec 23 17 48
spec 188 5 189
spec 182 1 190
subst 179 19 20 191 176
subst 153 19 26 178 192
gen 193
gen 194
gen 195
mp 30 150 196
intro 197
+ 18 113
+ 5 113
+ 17 200
= 199 201
imp 21 202
all 203
+ 8 0
+ 5 77
= 205 206
ind 21
+ 18 0
= 209 1
= 18 25
= 1 31
add0 1
law 213
refl 77
law 215
subst 212 77 1 214 216
refl 8
law 218
subst 211 1 77 217 219
add0 8
law 221
subst 210 8 206 220 222
mp 207 208 223
+ 154 6
= 225 1
s 19
s 155
= 228 1
s 20
s 152
= 231 1
+ 17 9
s 18
+ 151 234
= 235 159
+ 17 6
= 1 237
addS 5 1
law 239
refl 200
law 241
subst 238 200 9 240 242
refl 233
law 244
subst 236 9 200 243 245
= 1 235
addS 17 8
law 248
subst 247 233 230 249 245
subst 232 233 201 246 250
= 228 113
refl 227
law 253
subst 252 19 20 48 254
subst 229 230 201 251 255
addS 18 1
law 257
subst 226 227 201 256 258
intro 259
gen 260
mp 204 224 261
gen 262
gen 263
mp 24 198 264
intro 265
+ 113 5
= 200 267
imp 14 268
all 269
= 77 2
ind 14
= 31 1
+ 0 5
= 1 274
spec 3 1 48
refl 2
law 277
subst 275 2 1 276 278
subst 273 1 2 279 214
mp 271 272 280
= 237 1
= 234 1
+ 6 17
= 1 284
spec 11 1 48
spec 10 5 286
refl 267
law 288
subst 285 267 107 287 289
= 234 113
refl 9
law 292
subst 291 8 13 48 293
subst 283 107 267 290 294
subst 282 9 267 295 240
intro 296
gen 297
mp 270 281 298
gen 299
mp 16 266 300
intro 301
+ 6 113
s 200
= 303 304
imp 10 305
all 306
+ 113 0
s 77
= 308 309
ind 10
+ 6 0
= 312 1
= 6 113
refl 113
law 315
subst 314 1 77 217 316
add0 113
law 318
subst 313 113 309 317 319
mp 310 311 320
s 17
+ 322 6
= 323 1
s 7
+ 322 5
s 326
= 327 1
s 9
s 234
= 330 113
refl 329
law 332
subst 331 9 200 243 333
= 327 113
refl 325
law 336
subst 335 7 9 48 337
subst 328 329 304 334 338
addS 6 1
law 340
subst 324 325 304 339 341
intro 342
gen 343
mp 307 321 344
gen 345
mp 12 302 346
intro 347
+ 0 113
= 349 113
imp 3 350
all 351
+ 0 0
= 353 0
ind 3
add0 0
law 356
mp 354 355 357
+ 0 6
= 359 1
s 2
s 274
= 362 113
refl 361
law 364
subst 363 2 1 48 365
addS 0 1
law 367
subst 360 361 113 366 368
intro 369
gen 370
mp 352 358 371
mp 4 348 372"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, ((((Nat.succ ((n0 + 0) + n1)) + n2) = ((n1 + (Nat.succ 0)) + n0)) → False)) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∃ n2 : Nat, (((Nat.succ ((n0 + 0) + n1)) + n2) = ((n1 + (Nat.succ 0)) + n0))))) :=
  Peanis.export_correct verified Peanis.emptyEnv em

#print axioms exportedNegative
#print axioms exported
open Lean in
run_cmd do
  for n in [``exportedNegative, ``exported] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"
end Replay_int_tranche_int_pred_self_lt


namespace Replay_int_tranche_int_pred_succ
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "v n1
z
s 1
+ 0 2
+ 3 1
v n0
+ 4 5
+ 5 1
+ 7 2
+ 8 0
= 6 9
all 10
all 11"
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
s 0
+ 17 25
+ 26 0
+ 27 5
= 28 1
+ 25 13
+ 1 0
+ 31 25
+ 32 5
+ 5 0
+ 34 25
+ 35 17
= 1 36
= 36 1
+ 25 1
+ 39 5
+ 25 5
+ 41 1
+ 25 8
= 42 43
all 44
hyp
spec 23 25 46
spec 45 1 47
spec 44 5 48
+ 1 17
= 36 50
= 35 1
+ 1 25
spec 15 1 46
spec 14 25 54
= 35 53
add0 1
law 57
refl 32
law 59
subst 56 31 1 58 60
subst 52 53 39 55 61
refl 33
law 63
subst 51 32 39 62 64
subst 38 40 30 49 65
subst 37 33 30 66 64
+ 25 17
+ 68 5
= 69 1
+ 25 18
= 71 39
+ 17 1
= 73 50
spec 15 5 46
spec 74 1 75
refl 43
law 77
subst 72 8 13 76 78
+ 68 1
+ 25 73
= 80 81
spec 45 5 47
spec 82 1 83
subst 70 43 30 79 84
= 28 13
+ 5 25
+ 87 0
= 27 1
+ 41 0
add0 41
law 91
= 27 31
spec 74 25 75
refl 88
law 95
subst 93 87 41 94 96
subst 89 90 41 92 97
+ 88 1
refl 99
law 100
subst 86 88 41 98 101
subst 29 42 30 85 102
subst 29 30 33 67 103
gen 104
gen 105
intro 106
s 1
+ 18 108
+ 5 108
+ 17 110
= 109 111
imp 21 112
all 113
+ 8 0
+ 5 31
= 115 116
ind 21
+ 18 0
= 119 1
= 18 73
= 1 34
refl 31
law 123
subst 122 31 1 58 124
refl 8
law 126
subst 121 1 31 125 127
add0 8
law 129
subst 120 8 116 128 130
mp 117 118 131
v n3
+ 133 17
+ 134 6
= 135 1
s 19
+ 134 5
s 138
= 139 1
s 20
+ 133 18
s 142
= 143 1
+ 17 9
s 18
+ 133 146
+ 133 1
= 147 148
+ 17 6
= 1 150
addS 5 1
law 152
refl 110
law 154
subst 151 110 9 153 155
refl 145
law 157
subst 149 9 110 156 158
= 1 147
addS 17 8
law 161
subst 160 145 141 162 158
subst 144 145 111 159 163
= 139 108
refl 137
law 166
subst 165 19 20 46 167
subst 140 141 111 164 168
addS 18 1
law 170
subst 136 137 111 169 171
intro 172
gen 173
mp 114 132 174
gen 175
gen 176
mp 24 107 177
intro 178
+ 108 5
= 110 180
imp 14 181
all 182
= 31 2
ind 14
= 34 1
+ 0 5
= 1 187
spec 3 1 46
refl 2
law 190
subst 188 2 1 189 191
subst 186 1 2 192 58
mp 184 185 193
= 150 1
= 146 1
s 13
+ 6 17
= 1 198
spec 11 1 46
spec 10 5 200
refl 180
law 202
subst 199 180 197 201 203
= 146 108
refl 9
law 206
subst 205 8 13 46 207
subst 196 197 180 204 208
subst 195 9 180 209 153
intro 210
gen 211
mp 183 194 212
gen 213
mp 16 179 214
intro 215
+ 6 108
s 110
= 217 218
imp 10 219
all 220
+ 108 0
s 31
= 222 223
ind 10
+ 6 0
= 226 1
= 6 108
refl 108
law 229
subst 228 1 31 125 230
add0 108
law 232
subst 227 108 223 231 233
mp 224 225 234
s 17
+ 236 6
= 237 1
s 7
+ 236 5
s 240
= 241 1
s 9
s 146
= 244 108
refl 243
law 246
subst 245 9 110 156 247
= 241 108
refl 239
law 250
subst 249 7 9 46 251
subst 242 243 218 248 252
addS 6 1
law 254
subst 238 239 218 253 255
intro 256
gen 257
mp 221 235 258
gen 259
mp 12 216 260
intro 261
+ 0 108
= 263 108
imp 3 264
all 265
+ 0 0
= 267 0
ind 3
add0 0
law 270
mp 268 269 271
+ 0 6
= 273 1
s 2
s 187
= 276 108
refl 275
law 278
subst 277 2 1 46 279
addS 0 1
law 281
subst 274 275 108 280 282
intro 283
gen 284
mp 266 272 285
mp 4 262 286"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, ((((n0 + (Nat.succ 0)) + 0) + n1) = (((n1 + 0) + (Nat.succ 0)) + n0)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported :
    (∀ n0 : Nat, (∀ n1 : Nat, ((((n0 + (Nat.succ 0)) + 0) + n1) = (((n1 + 0) + (Nat.succ 0)) + n0)))) :=
  exportedNegative

#print axioms exportedNegative
#print axioms exported
open Lean in
run_cmd do
  for n in [``exportedNegative, ``exported] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"
end Replay_int_tranche_int_pred_succ


namespace Replay_int_tranche_int_succ_natcast_pos
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "z
+ 0 0
+ 0 1
s 2
v n0
+ 3 4
v n1
s 0
+ 6 7
+ 0 8
= 5 9
bot
imp 10 11
all 12
imp 13 11
all 14"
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
+ 0 0
+ 0 17
s 18
+ 19 1
s 0
+ 1 21
+ 0 22
= 20 23
+ 5 21
+ 0 25
= 20 26
bot
imp 27 28
hyp
spec 29 1 30
+ 19 5
= 32 1
+ 21 1
= 1 26
= 26 1
+ 0 34
spec 3 34 30
= 26 2
spec 15 1 30
spec 14 21 40
refl 23
law 42
subst 39 22 34 41 43
subst 36 37 34 38 44
subst 35 23 34 45 43
= 32 13
s 1
= 19 48
= 18 1
add0 0
law 51
= 18 2
refl 18
law 54
subst 53 17 0 52 55
subst 50 17 0 52 56
refl 19
law 58
subst 49 18 0 57 59
refl 20
law 61
subst 47 19 21 60 62
subst 33 34 23 46 63
mp 24 31 64
intro 65
gen 66
intro 67
+ 5 48
+ 48 5
= 69 70
imp 14 71
all 72
+ 1 0
= 74 2
ind 14
+ 5 0
= 77 1
+ 0 5
= 1 79
spec 3 1 30
refl 2
law 82
subst 80 2 1 81 83
add0 1
law 85
subst 78 1 2 84 86
mp 75 76 87
v n2
+ 89 6
= 90 1
+ 89 5
s 92
= 93 1
s 13
+ 6 89
= 1 96
spec 11 1 30
spec 10 5 98
refl 70
law 100
subst 97 70 95 99 101
= 93 48
refl 9
law 104
subst 103 8 13 30 105
subst 94 95 70 102 106
addS 5 1
law 108
subst 91 9 70 107 109
intro 110
gen 111
mp 73 88 112
gen 113
mp 16 68 114
intro 115
+ 6 48
s 69
= 117 118
imp 10 119
all 120
+ 48 0
s 74
= 122 123
ind 10
+ 6 0
= 126 1
= 6 48
= 1 77
refl 74
law 130
subst 129 74 1 86 131
refl 48
law 133
subst 128 1 74 132 134
add0 48
law 136
subst 127 48 123 135 137
mp 124 125 138
s 89
+ 140 6
= 141 1
s 7
+ 140 5
s 144
= 145 1
s 9
s 93
= 148 48
= 1 90
refl 69
law 151
subst 150 69 9 109 152
refl 147
law 154
subst 149 9 69 153 155
= 145 48
refl 143
law 158
subst 157 7 9 30 159
subst 146 147 118 156 160
addS 6 1
law 162
subst 142 143 118 161 163
intro 164
gen 165
mp 121 139 166
gen 167
mp 12 116 168
intro 169
+ 0 48
= 171 48
imp 3 172
all 173
= 17 0
ind 3
mp 175 176 52
+ 0 6
= 178 1
s 2
s 79
= 181 48
refl 180
law 183
subst 182 2 1 30 184
addS 0 1
law 186
subst 179 180 48 185 187
intro 188
gen 189
mp 174 177 190
mp 4 170 191"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, ((∀ n1 : Nat, ((((Nat.succ (0 + (0 + 0))) + n1) = (0 + (n0 + (Nat.succ 0)))) → False)) → False)) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∃ n1 : Nat, (((Nat.succ (0 + (0 + 0))) + n1) = (0 + (n0 + (Nat.succ 0)))))) :=
  Peanis.export_correct verified Peanis.emptyEnv em

#print axioms exportedNegative
#print axioms exported
open Lean in
run_cmd do
  for n in [``exportedNegative, ``exported] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"
end Replay_int_tranche_int_succ_natcast_pos


namespace Replay_int_tranche_int_succ_neg_natcast_succ
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "z
s 0
+ 0 1
v n0
+ 2 3
s 3
+ 5 0
+ 6 0
= 4 7
all 8"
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
s 0
+ 0 17
+ 18 5
= 19 1
+ 17 1
s 1
+ 22 0
+ 23 0
+ 6 0
+ 25 0
= 1 26
= 26 1
+ 21 0
add0 21
law 30
+ 1 0
= 26 32
= 25 1
= 25 32
= 6 1
+ 1 17
hyp
spec 15 1 38
spec 14 17 39
+ 5 17
= 1 41
= 41 1
s 32
+ 5 0
s 45
= 46 22
add0 1
law 48
refl 44
law 50
subst 47 32 1 49 51
addS 1 0
law 53
subst 43 44 22 52 54
refl 37
law 56
subst 42 37 22 55 57
subst 36 37 21 40 58
refl 23
law 60
subst 35 22 21 59 61
subst 34 29 21 31 62
refl 24
law 64
subst 33 23 21 63 65
subst 28 29 21 31 66
subst 27 24 21 67 65
= 19 13
spec 3 17 38
+ 18 1
refl 71
law 72
subst 69 18 17 70 73
subst 20 21 24 68 74
gen 75
intro 76
+ 5 22
+ 22 5
= 78 79
imp 14 80
all 81
= 32 2
ind 14
= 45 1
+ 0 5
= 1 86
spec 3 1 38
refl 2
law 89
subst 87 2 1 88 90
subst 85 1 2 91 49
mp 83 84 92
v n2
+ 94 6
= 95 1
+ 94 5
s 97
= 98 1
s 13
+ 6 94
= 1 101
spec 11 1 38
spec 10 5 103
refl 79
law 105
subst 102 79 100 104 106
= 98 22
refl 9
law 109
subst 108 8 13 38 110
subst 99 100 79 107 111
addS 5 1
law 113
subst 96 9 79 112 114
intro 115
gen 116
mp 82 93 117
gen 118
mp 16 77 119
intro 120
+ 6 22
s 78
= 122 123
imp 10 124
all 125
= 23 44
ind 10
= 6 22
= 1 45
refl 32
law 131
subst 130 32 1 49 132
refl 22
law 134
subst 129 1 32 133 135
add0 22
law 137
subst 34 22 44 136 138
mp 127 128 139
s 94
+ 141 6
= 142 1
s 7
+ 141 5
s 145
= 146 1
s 9
s 98
= 149 22
= 1 95
refl 78
law 152
subst 151 78 9 114 153
refl 148
law 155
subst 150 9 78 154 156
= 146 22
refl 144
law 159
subst 158 7 9 38 160
subst 147 148 123 157 161
addS 6 1
law 163
subst 143 144 123 162 164
intro 165
gen 166
mp 126 140 167
gen 168
mp 12 121 169
intro 170
+ 0 22
= 172 22
imp 3 173
all 174
+ 0 0
= 176 0
ind 3
add0 0
law 179
mp 177 178 180
+ 0 6
= 182 1
s 2
s 86
= 185 22
refl 184
law 187
subst 186 2 1 38 188
addS 0 1
law 190
subst 183 184 22 189 191
intro 192
gen 193
mp 175 181 194
mp 4 171 195"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (((0 + (Nat.succ 0)) + n0) = (((Nat.succ n0) + 0) + 0))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported :
    (∀ n0 : Nat, (((0 + (Nat.succ 0)) + n0) = (((Nat.succ n0) + 0) + 0))) :=
  exportedNegative

#print axioms exportedNegative
#print axioms exported
open Lean in
run_cmd do
  for n in [``exportedNegative, ``exported] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"
end Replay_int_tranche_int_succ_neg_natcast_succ


namespace Replay_int_tranche_int_succ_neg_succ
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "v n0
z
+ 0 1
s 1
+ 2 3
v n1
+ 4 5
+ 5 3
+ 7 1
+ 8 0
= 6 9
all 10
all 11"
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
+ 5 0
s 0
+ 25 26
+ 27 17
= 28 1
+ 26 13
+ 5 26
+ 31 0
+ 32 1
+ 17 26
+ 34 0
+ 35 5
= 1 36
= 36 1
+ 26 5
+ 39 1
+ 26 17
+ 41 5
= 42 1
+ 26 8
+ 26 18
+ 26 1
= 45 46
+ 17 1
+ 1 17
= 48 49
hyp
spec 15 5 51
spec 50 1 52
refl 44
law 54
subst 47 8 13 53 55
+ 41 1
+ 26 48
= 57 58
= 40 44
all 60
spec 23 26 51
spec 61 5 62
spec 59 1 63
subst 43 44 30 56 64
= 36 13
= 35 1
+ 39 0
add0 39
law 69
+ 1 0
= 35 71
spec 50 26 52
refl 32
law 74
subst 72 31 39 73 75
subst 67 68 39 70 76
refl 33
law 78
subst 66 32 39 77 79
subst 38 40 30 65 80
subst 37 33 30 81 79
+ 46 5
spec 61 1 62
spec 60 5 84
= 28 49
+ 71 26
= 27 1
+ 1 26
spec 15 1 51
spec 14 26 90
= 27 89
add0 1
law 93
refl 87
law 95
subst 92 71 1 94 96
subst 88 89 46 91 97
+ 87 5
refl 99
law 100
subst 86 87 46 98 101
subst 29 83 30 85 102
subst 29 30 33 82 103
gen 104
gen 105
intro 106
s 1
+ 18 108
+ 5 108
+ 17 110
= 109 111
imp 21 112
all 113
+ 8 0
+ 5 71
= 115 116
ind 21
+ 18 0
= 119 1
= 18 48
= 1 25
refl 71
law 123
subst 122 71 1 94 124
refl 8
law 126
subst 121 1 71 125 127
add0 8
law 129
subst 120 8 116 128 130
mp 117 118 131
v n3
+ 133 17
+ 134 6
= 135 1
s 19
+ 134 5
s 138
= 139 1
s 20
+ 133 18
s 142
= 143 1
+ 17 9
s 18
+ 133 146
+ 133 1
= 147 148
+ 17 6
= 1 150
addS 5 1
law 152
refl 110
law 154
subst 151 110 9 153 155
refl 145
law 157
subst 149 9 110 156 158
= 1 147
addS 17 8
law 161
subst 160 145 141 162 158
subst 144 145 111 159 163
= 139 108
refl 137
law 166
subst 165 19 20 51 167
subst 140 141 111 164 168
addS 18 1
law 170
subst 136 137 111 169 171
intro 172
gen 173
mp 114 132 174
gen 175
gen 176
mp 24 107 177
intro 178
+ 108 5
= 110 180
imp 14 181
all 182
= 71 2
ind 14
= 25 1
+ 0 5
= 1 187
spec 3 1 51
refl 2
law 190
subst 188 2 1 189 191
subst 186 1 2 192 94
mp 184 185 193
= 150 1
= 146 1
s 13
+ 6 17
= 1 198
spec 11 1 51
spec 10 5 200
refl 180
law 202
subst 199 180 197 201 203
= 146 108
refl 9
law 206
subst 205 8 13 51 207
subst 196 197 180 204 208
subst 195 9 180 209 153
intro 210
gen 211
mp 183 194 212
gen 213
mp 16 179 214
intro 215
+ 6 108
s 110
= 217 218
imp 10 219
all 220
+ 108 0
s 71
= 222 223
ind 10
+ 6 0
= 226 1
= 6 108
refl 108
law 229
subst 228 1 71 125 230
add0 108
law 232
subst 227 108 223 231 233
mp 224 225 234
s 17
+ 236 6
= 237 1
s 7
+ 236 5
s 240
= 241 1
s 9
s 146
= 244 108
refl 243
law 246
subst 245 9 110 156 247
= 241 108
refl 239
law 250
subst 249 7 9 51 251
subst 242 243 218 248 252
addS 6 1
law 254
subst 238 239 218 253 255
intro 256
gen 257
mp 221 235 258
gen 259
mp 12 216 260
intro 261
+ 0 108
= 263 108
imp 3 264
all 265
+ 0 0
= 267 0
ind 3
add0 0
law 270
mp 268 269 271
+ 0 6
= 273 1
s 2
s 187
= 276 108
refl 275
law 278
subst 277 2 1 51 279
addS 0 1
law 281
subst 274 275 108 280 282
intro 283
gen 284
mp 266 272 285
mp 4 262 286"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, ((((n1 + 0) + (Nat.succ 0)) + n0) = (((n0 + (Nat.succ 0)) + 0) + n1)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported :
    (∀ n0 : Nat, (∀ n1 : Nat, ((((n1 + 0) + (Nat.succ 0)) + n0) = (((n0 + (Nat.succ 0)) + 0) + n1)))) :=
  exportedNegative

#print axioms exportedNegative
#print axioms exported
open Lean in
run_cmd do
  for n in [``exportedNegative, ``exported] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"
end Replay_int_tranche_int_succ_neg_succ


namespace Replay_int_tranche_int_succ_pred
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "v n1
z
+ 0 1
s 1
+ 2 3
v n0
+ 4 5
+ 5 3
+ 7 1
+ 8 0
= 6 9
all 10
all 11"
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
+ 17 0
s 0
+ 25 26
+ 27 5
= 28 1
+ 26 13
+ 1 26
+ 31 0
+ 32 5
+ 5 26
+ 34 0
+ 35 17
= 1 36
= 36 1
+ 26 1
+ 39 5
+ 26 5
+ 41 1
+ 26 8
= 42 43
all 44
hyp
spec 23 26 46
spec 45 1 47
spec 44 5 48
+ 1 17
= 36 50
= 35 1
+ 39 0
add0 39
law 54
+ 1 0
= 35 56
spec 15 1 46
spec 14 26 58
refl 32
law 60
subst 57 31 39 59 61
subst 52 53 39 55 62
refl 33
law 64
subst 51 32 39 63 65
subst 38 40 30 49 66
subst 37 33 30 67 65
+ 26 17
+ 69 5
= 70 1
+ 26 18
= 72 39
+ 17 1
= 74 50
spec 15 5 46
spec 75 1 76
refl 43
law 78
subst 73 8 13 77 79
+ 69 1
+ 26 74
= 81 82
spec 45 5 47
spec 83 1 84
subst 71 43 30 80 85
= 28 13
+ 5 0
+ 88 26
= 27 1
spec 75 26 76
= 27 31
add0 5
law 93
refl 89
law 95
subst 92 88 5 94 96
subst 90 34 41 91 97
+ 89 1
refl 99
law 100
subst 87 89 41 98 101
subst 29 42 30 86 102
subst 29 30 33 68 103
gen 104
gen 105
intro 106
s 1
+ 18 108
+ 5 108
+ 17 110
= 109 111
imp 21 112
all 113
+ 8 0
+ 5 56
= 115 116
ind 21
+ 18 0
= 119 1
= 18 74
= 1 88
add0 1
law 123
refl 56
law 125
subst 122 56 1 124 126
refl 8
law 128
subst 121 1 56 127 129
add0 8
law 131
subst 120 8 116 130 132
mp 117 118 133
v n3
+ 135 17
+ 136 6
= 137 1
s 19
+ 136 5
s 140
= 141 1
s 20
+ 135 18
s 144
= 145 1
+ 17 9
s 18
+ 135 148
+ 135 1
= 149 150
+ 17 6
= 1 152
addS 5 1
law 154
refl 110
law 156
subst 153 110 9 155 157
refl 147
law 159
subst 151 9 110 158 160
= 1 149
addS 17 8
law 163
subst 162 147 143 164 160
subst 146 147 111 161 165
= 141 108
refl 139
law 168
subst 167 19 20 46 169
subst 142 143 111 166 170
addS 18 1
law 172
subst 138 139 111 171 173
intro 174
gen 175
mp 114 134 176
gen 177
gen 178
mp 24 107 179
intro 180
+ 108 5
= 110 182
imp 14 183
all 184
= 56 2
ind 14
= 88 1
+ 0 5
= 1 189
spec 3 1 46
refl 2
law 192
subst 190 2 1 191 193
subst 188 1 2 194 124
mp 186 187 195
= 152 1
= 148 1
s 13
+ 6 17
= 1 200
spec 11 1 46
spec 10 5 202
refl 182
law 204
subst 201 182 199 203 205
= 148 108
refl 9
law 208
subst 207 8 13 46 209
subst 198 199 182 206 210
subst 197 9 182 211 155
intro 212
gen 213
mp 185 196 214
gen 215
mp 16 181 216
intro 217
+ 6 108
s 110
= 219 220
imp 10 221
all 222
+ 108 0
s 56
= 224 225
ind 10
+ 6 0
= 228 1
= 6 108
refl 108
law 231
subst 230 1 56 127 232
add0 108
law 234
subst 229 108 225 233 235
mp 226 227 236
s 17
+ 238 6
= 239 1
s 7
+ 238 5
s 242
= 243 1
s 9
s 148
= 246 108
refl 245
law 248
subst 247 9 110 158 249
= 243 108
refl 241
law 252
subst 251 7 9 46 253
subst 244 245 220 250 254
addS 6 1
law 256
subst 240 241 220 255 257
intro 258
gen 259
mp 223 237 260
gen 261
mp 12 218 262
intro 263
+ 0 108
= 265 108
imp 3 266
all 267
+ 0 0
= 269 0
ind 3
add0 0
law 272
mp 270 271 273
+ 0 6
= 275 1
s 2
s 189
= 278 108
refl 277
law 280
subst 279 2 1 46 281
addS 0 1
law 283
subst 276 277 108 282 284
intro 285
gen 286
mp 268 274 287
mp 4 264 288"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, ((((n0 + 0) + (Nat.succ 0)) + n1) = (((n1 + (Nat.succ 0)) + 0) + n0)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported :
    (∀ n0 : Nat, (∀ n1 : Nat, ((((n0 + 0) + (Nat.succ 0)) + n1) = (((n1 + (Nat.succ 0)) + 0) + n0)))) :=
  exportedNegative

#print axioms exportedNegative
#print axioms exported
open Lean in
run_cmd do
  for n in [``exportedNegative, ``exported] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"
end Replay_int_tranche_int_succ_pred


namespace Replay_int_tranche_int_zsmul_eq_mul
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "v n3
v n1
* 0 1
v n2
v n0
* 3 4
+ 2 5
* 3 1
* 0 4
+ 7 8
+ 6 9
+ 9 6
= 10 11
all 12
all 13
all 14
all 15"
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
* 6 1
* 5 1
+ 40 1
= 39 41
all 42
all 43
* 1 5
= 40 45
all 46
all 47
v n4
* 49 17
v n3
* 51 5
+ 50 52
* 51 17
* 49 5
+ 54 55
+ 53 56
= 57 1
* 1 17
* 1 51
* 5 17
* 5 51
+ 61 62
+ 60 63
+ 59 64
* 17 5
* 51 1
+ 66 67
* 17 1
+ 52 69
+ 68 70
+ 56 53
= 1 72
= 72 1
+ 60 61
+ 59 62
+ 75 76
* 5 49
* 17 51
+ 78 79
* 17 49
+ 62 81
+ 80 82
= 83 1
+ 59 63
+ 60 85
+ 62 1
+ 78 87
+ 78 1
+ 62 89
= 88 90
v n5
* 17 92
+ 93 8
+ 93 1
+ 5 95
= 94 96
all 97
hyp
spec 34 60 99
spec 98 59 100
spec 91 63 101
+ 61 76
+ 60 103
+ 79 82
+ 78 105
= 106 89
+ 79 87
+ 79 1
+ 62 109
= 108 110
* 51 49
+ 112 8
+ 112 1
+ 5 114
= 113 115
all 116
spec 34 61 99
spec 117 59 118
spec 111 62 119
refl 104
law 121
subst 107 103 85 120 122
+ 80 1
+ 78 109
= 124 125
+ 93 5
+ 127 1
= 128 94
all 129
spec 23 60 99
spec 130 61 131
spec 126 76 132
subst 84 104 86 123 133
subst 84 86 65 102 134
+ 75 70
+ 80 53
= 137 124
= 53 1
+ 62 59
+ 81 1
+ 1 81
= 141 142
spec 15 62 99
spec 143 59 144
+ 62 69
+ 81 52
= 147 141
= 67 60
spec 47 17 99
spec 149 1 150
refl 146
law 152
subst 148 69 59 151 153
+ 1 52
= 53 155
* 49 1
* 1 49
= 157 158
spec 47 51 99
spec 159 5 160
refl 70
law 162
subst 156 52 62 161 163
subst 139 146 140 154 164
subst 139 140 76 145 165
refl 136
law 167
subst 138 70 76 166 168
+ 1 53
= 72 170
= 56 1
+ 61 60
+ 1 79
= 109 174
spec 15 61 99
spec 175 60 176
+ 61 67
+ 79 55
= 179 109
spec 159 1 160
refl 178
law 182
subst 180 67 60 181 183
+ 1 55
= 56 185
spec 149 5 150
refl 68
law 188
subst 186 66 61 187 189
subst 172 178 173 184 190
subst 172 173 75 177 191
refl 71
law 193
subst 171 68 75 192 194
subst 74 136 77 169 195
subst 74 77 65 135 196
subst 73 71 65 197 194
+ 76 75
+ 82 80
= 200 1
+ 62 75
+ 59 202
+ 81 80
+ 62 204
= 205 87
= 204 1
+ 62 61
+ 60 208
+ 81 79
+ 78 210
= 211 89
spec 143 61 144
refl 209
law 214
subst 212 208 63 213 215
+ 81 89
+ 78 141
= 217 218
* 51 92
+ 220 8
+ 220 1
+ 5 222
= 221 223
all 224
spec 34 62 99
spec 225 60 226
spec 219 61 227
subst 207 209 64 216 228
refl 203
law 230
subst 206 202 64 229 231
+ 82 1
+ 62 141
= 233 234
+ 81 5
+ 236 1
+ 81 8
= 237 238
all 239
spec 23 59 99
spec 240 62 241
spec 235 75 242
subst 201 203 65 232 243
+ 76 68
+ 82 56
= 246 233
refl 245
law 248
subst 247 68 75 192 249
+ 1 56
= 57 251
+ 70 68
refl 253
law 254
subst 252 70 76 166 255
subst 58 245 199 250 256
subst 58 199 65 244 257
subst 58 65 71 198 258
gen 259
gen 260
gen 261
gen 262
intro 263
s 1
* 5 265
* 265 5
= 266 267
imp 46 268
all 269
* 1 0
= 271 36
ind 46
* 5 0
= 274 1
* 0 5
= 1 276
spec 37 1 99
refl 36
law 279
subst 277 36 0 278 280
mul0 1
law 282
subst 275 0 36 281 283
mp 272 273 284
* 17 6
= 286 1
+ 40 5
+ 66 17
= 289 1
+ 45 5
* 6 17
= 1 292
spec 43 1 99
spec 42 5 294
refl 267
law 296
subst 293 267 291 295 297
+ 1 17
= 289 299
refl 288
law 301
subst 300 40 45 99 302
subst 290 291 267 298 303
mulS 5 1
law 305
subst 287 288 267 304 306
intro 307
gen 308
mp 270 285 309
gen 310
mp 48 264 311
intro 312
* 6 265
+ 266 265
= 314 315
imp 42 316
all 317
* 265 0
+ 271 0
= 319 320
ind 42
* 6 0
= 323 1
= 0 1
+ 274 0
= 1 326
add0 271
law 328
refl 320
law 330
subst 327 320 271 329 331
= 1 274
refl 271
law 334
subst 333 271 0 283 335
subst 325 271 320 332 336
mul0 265
law 338
subst 324 0 320 337 339
mp 321 322 340
s 17
* 342 6
= 343 1
+ 39 6
* 342 5
+ 346 342
= 347 1
+ 41 6
+ 66 5
+ 350 342
= 351 1
+ 41 5
s 353
+ 350 17
s 355
= 356 1
+ 288 1
s 358
+ 289 5
s 360
= 361 1
+ 288 265
+ 289 6
+ 1 6
= 364 365
= 1 286
refl 266
law 368
subst 367 266 288 306 369
refl 363
law 371
subst 366 288 266 370 372
= 1 364
addS 288 1
law 375
subst 374 363 359 376 372
subst 362 363 315 373 377
= 356 265
+ 350 1
+ 66 1
+ 381 5
= 380 382
+ 54 5
+ 384 1
+ 54 1
+ 386 5
= 385 387
all 388
spec 29 40 99
spec 389 1 390
spec 383 5 391
refl 354
law 393
subst 379 353 358 392 394
subst 357 359 315 378 395
addS 41 5
law 397
subst 352 354 315 396 398
+ 1 342
= 347 400
refl 345
law 402
subst 401 39 41 99 403
subst 348 349 315 399 404
mulS 6 1
law 406
subst 344 345 315 405 407
intro 408
gen 409
mp 318 341 410
gen 411
mp 44 313 412
intro 413
* 0 265
= 415 0
imp 37 416
all 417
* 0 0
= 419 0
ind 37
mul0 0
law 422
mp 420 421 423
* 0 6
= 425 1
+ 36 0
+ 276 0
= 428 1
add0 36
law 430
subst 429 36 0 99 431
mulS 0 1
law 433
subst 426 427 0 432 434
intro 435
gen 436
mp 418 424 437
mp 38 414 438
intro 439
+ 51 18
= 441 1
+ 51 17
+ 443 5
= 444 1
+ 5 17
+ 446 1
+ 17 51
+ 448 1
+ 51 1
+ 17 450
= 449 451
+ 51 5
+ 453 1
+ 51 8
= 454 455
all 456
spec 23 5 99
spec 457 17 458
spec 452 1 459
= 444 13
+ 1 51
= 450 462
spec 15 17 99
spec 463 5 464
refl 19
law 466
subst 461 18 446 465 467
subst 445 447 31 460 468
= 1 444
+ 443 1
+ 51 25
= 471 472
+ 49 5
+ 474 1
+ 49 8
= 475 476
all 477
spec 23 17 99
spec 478 5 479
spec 473 1 480
subst 470 19 20 481 467
subst 442 19 31 469 482
gen 483
gen 484
gen 485
mp 35 440 486
intro 487
+ 17 13
+ 453 17
= 1 490
spec 478 1 479
spec 456 5 492
refl 26
law 494
subst 491 26 489 493 495
= 441 450
= 25 299
spec 15 5 99
spec 498 1 499
refl 20
law 501
subst 497 8 13 500 502
subst 442 489 26 496 503
subst 445 20 26 504 481
gen 505
gen 506
gen 507
mp 30 488 508
intro 509
+ 18 265
+ 5 265
+ 17 512
= 511 513
imp 21 514
all 515
+ 8 0
+ 1 0
+ 5 518
= 517 519
ind 21
+ 18 0
= 522 1
= 18 25
+ 5 0
= 1 525
add0 1
law 527
refl 518
law 529
subst 526 518 1 528 530
refl 8
law 532
subst 524 1 518 531 533
add0 8
law 535
subst 523 8 519 534 536
mp 520 521 537
+ 443 6
= 539 1
s 19
s 444
= 542 1
s 20
s 441
= 545 1
+ 17 9
s 18
+ 51 548
= 549 450
+ 17 6
= 1 551
addS 5 1
law 553
refl 512
law 555
subst 552 512 9 554 556
refl 547
law 558
subst 550 9 512 557 559
= 1 549
addS 17 8
law 562
subst 561 547 544 563 559
subst 546 547 513 560 564
= 542 265
refl 541
law 567
subst 566 19 20 99 568
subst 543 544 513 565 569
addS 18 1
law 571
subst 540 541 513 570 572
intro 573
gen 574
mp 516 538 575
gen 576
gen 577
mp 24 510 578
intro 579
+ 265 5
= 512 581
imp 14 582
all 583
= 518 2
ind 14
= 525 1
+ 0 5
= 1 588
spec 3 1 99
refl 2
law 591
subst 589 2 1 590 592
subst 587 1 2 593 528
mp 585 586 594
= 551 1
= 548 1
s 13
+ 6 17
= 1 599
spec 11 1 99
spec 10 5 601
refl 581
law 603
subst 600 581 598 602 604
= 548 265
refl 9
law 607
subst 606 8 13 99 608
subst 597 598 581 605 609
subst 596 9 581 610 554
intro 611
gen 612
mp 584 595 613
gen 614
mp 16 580 615
intro 616
+ 6 265
s 512
= 618 619
imp 10 620
all 621
+ 265 0
s 518
= 623 624
ind 10
+ 6 0
= 627 1
= 6 265
refl 265
law 630
subst 629 1 518 531 631
add0 265
law 633
subst 628 265 624 632 634
mp 625 626 635
+ 342 6
= 637 1
s 7
+ 342 5
s 640
= 641 1
s 9
s 548
= 644 265
refl 643
law 646
subst 645 9 512 557 647
= 641 265
refl 639
law 650
subst 649 7 9 99 651
subst 642 643 619 648 652
addS 6 1
law 654
subst 638 639 619 653 655
intro 656
gen 657
mp 622 636 658
gen 659
mp 12 617 660
intro 661
+ 0 265
= 663 265
imp 3 664
all 665
+ 0 0
= 667 0
ind 3
add0 0
law 670
mp 668 669 671
+ 0 6
= 673 1
s 2
s 588
= 676 265
refl 675
law 678
subst 677 2 1 99 679
addS 0 1
law 681
subst 674 675 265 680 682
intro 683
gen 684
mp 666 672 685
mp 4 662 686"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((n0 * n2) + (n1 * n3)) + ((n1 * n2) + (n0 * n3))) = (((n1 * n2) + (n0 * n3)) + ((n0 * n2) + (n1 * n3)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((n0 * n2) + (n1 * n3)) + ((n1 * n2) + (n0 * n3))) = (((n1 * n2) + (n0 * n3)) + ((n0 * n2) + (n1 * n3)))))))) :=
  exportedNegative

#print axioms exportedNegative
#print axioms exported
open Lean in
run_cmd do
  for n in [``exportedNegative, ``exported] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"
end Replay_int_tranche_int_zsmul_eq_mul


namespace Replay_int_tranche_zsmul_int_int
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "v n3
v n1
* 0 1
v n2
v n0
* 3 4
+ 2 5
* 3 1
* 0 4
+ 7 8
+ 6 9
+ 9 6
= 10 11
all 12
all 13
all 14
all 15"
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
* 6 1
* 5 1
+ 40 1
= 39 41
all 42
all 43
* 1 5
= 40 45
all 46
all 47
v n4
* 49 17
v n3
* 51 5
+ 50 52
* 51 17
* 49 5
+ 54 55
+ 53 56
= 57 1
* 1 17
* 1 51
* 5 17
* 5 51
+ 61 62
+ 60 63
+ 59 64
* 17 5
* 51 1
+ 66 67
* 17 1
+ 52 69
+ 68 70
+ 56 53
= 1 72
= 72 1
+ 60 61
+ 59 62
+ 75 76
* 5 49
* 17 51
+ 78 79
* 17 49
+ 62 81
+ 80 82
= 83 1
+ 59 63
+ 60 85
+ 62 1
+ 78 87
+ 78 1
+ 62 89
= 88 90
v n5
* 17 92
+ 93 8
+ 93 1
+ 5 95
= 94 96
all 97
hyp
spec 34 60 99
spec 98 59 100
spec 91 63 101
+ 61 76
+ 60 103
+ 79 82
+ 78 105
= 106 89
+ 79 87
+ 79 1
+ 62 109
= 108 110
* 51 49
+ 112 8
+ 112 1
+ 5 114
= 113 115
all 116
spec 34 61 99
spec 117 59 118
spec 111 62 119
refl 104
law 121
subst 107 103 85 120 122
+ 80 1
+ 78 109
= 124 125
+ 93 5
+ 127 1
= 128 94
all 129
spec 23 60 99
spec 130 61 131
spec 126 76 132
subst 84 104 86 123 133
subst 84 86 65 102 134
+ 75 70
+ 80 53
= 137 124
= 53 1
+ 62 59
+ 81 1
+ 1 81
= 141 142
spec 15 62 99
spec 143 59 144
+ 62 69
+ 81 52
= 147 141
= 67 60
spec 47 17 99
spec 149 1 150
refl 146
law 152
subst 148 69 59 151 153
+ 1 52
= 53 155
* 49 1
* 1 49
= 157 158
spec 47 51 99
spec 159 5 160
refl 70
law 162
subst 156 52 62 161 163
subst 139 146 140 154 164
subst 139 140 76 145 165
refl 136
law 167
subst 138 70 76 166 168
+ 1 53
= 72 170
= 56 1
+ 61 60
+ 1 79
= 109 174
spec 15 61 99
spec 175 60 176
+ 61 67
+ 79 55
= 179 109
spec 159 1 160
refl 178
law 182
subst 180 67 60 181 183
+ 1 55
= 56 185
spec 149 5 150
refl 68
law 188
subst 186 66 61 187 189
subst 172 178 173 184 190
subst 172 173 75 177 191
refl 71
law 193
subst 171 68 75 192 194
subst 74 136 77 169 195
subst 74 77 65 135 196
subst 73 71 65 197 194
+ 76 75
+ 82 80
= 200 1
+ 62 75
+ 59 202
+ 81 80
+ 62 204
= 205 87
= 204 1
+ 62 61
+ 60 208
+ 81 79
+ 78 210
= 211 89
spec 143 61 144
refl 209
law 214
subst 212 208 63 213 215
+ 81 89
+ 78 141
= 217 218
* 51 92
+ 220 8
+ 220 1
+ 5 222
= 221 223
all 224
spec 34 62 99
spec 225 60 226
spec 219 61 227
subst 207 209 64 216 228
refl 203
law 230
subst 206 202 64 229 231
+ 82 1
+ 62 141
= 233 234
+ 81 5
+ 236 1
+ 81 8
= 237 238
all 239
spec 23 59 99
spec 240 62 241
spec 235 75 242
subst 201 203 65 232 243
+ 76 68
+ 82 56
= 246 233
refl 245
law 248
subst 247 68 75 192 249
+ 1 56
= 57 251
+ 70 68
refl 253
law 254
subst 252 70 76 166 255
subst 58 245 199 250 256
subst 58 199 65 244 257
subst 58 65 71 198 258
gen 259
gen 260
gen 261
gen 262
intro 263
s 1
* 5 265
* 265 5
= 266 267
imp 46 268
all 269
* 1 0
= 271 36
ind 46
* 5 0
= 274 1
* 0 5
= 1 276
spec 37 1 99
refl 36
law 279
subst 277 36 0 278 280
mul0 1
law 282
subst 275 0 36 281 283
mp 272 273 284
* 17 6
= 286 1
+ 40 5
+ 66 17
= 289 1
+ 45 5
* 6 17
= 1 292
spec 43 1 99
spec 42 5 294
refl 267
law 296
subst 293 267 291 295 297
+ 1 17
= 289 299
refl 288
law 301
subst 300 40 45 99 302
subst 290 291 267 298 303
mulS 5 1
law 305
subst 287 288 267 304 306
intro 307
gen 308
mp 270 285 309
gen 310
mp 48 264 311
intro 312
* 6 265
+ 266 265
= 314 315
imp 42 316
all 317
* 265 0
+ 271 0
= 319 320
ind 42
* 6 0
= 323 1
= 0 1
+ 274 0
= 1 326
add0 271
law 328
refl 320
law 330
subst 327 320 271 329 331
= 1 274
refl 271
law 334
subst 333 271 0 283 335
subst 325 271 320 332 336
mul0 265
law 338
subst 324 0 320 337 339
mp 321 322 340
s 17
* 342 6
= 343 1
+ 39 6
* 342 5
+ 346 342
= 347 1
+ 41 6
+ 66 5
+ 350 342
= 351 1
+ 41 5
s 353
+ 350 17
s 355
= 356 1
+ 288 1
s 358
+ 289 5
s 360
= 361 1
+ 288 265
+ 289 6
+ 1 6
= 364 365
= 1 286
refl 266
law 368
subst 367 266 288 306 369
refl 363
law 371
subst 366 288 266 370 372
= 1 364
addS 288 1
law 375
subst 374 363 359 376 372
subst 362 363 315 373 377
= 356 265
+ 350 1
+ 66 1
+ 381 5
= 380 382
+ 54 5
+ 384 1
+ 54 1
+ 386 5
= 385 387
all 388
spec 29 40 99
spec 389 1 390
spec 383 5 391
refl 354
law 393
subst 379 353 358 392 394
subst 357 359 315 378 395
addS 41 5
law 397
subst 352 354 315 396 398
+ 1 342
= 347 400
refl 345
law 402
subst 401 39 41 99 403
subst 348 349 315 399 404
mulS 6 1
law 406
subst 344 345 315 405 407
intro 408
gen 409
mp 318 341 410
gen 411
mp 44 313 412
intro 413
* 0 265
= 415 0
imp 37 416
all 417
* 0 0
= 419 0
ind 37
mul0 0
law 422
mp 420 421 423
* 0 6
= 425 1
+ 36 0
+ 276 0
= 428 1
add0 36
law 430
subst 429 36 0 99 431
mulS 0 1
law 433
subst 426 427 0 432 434
intro 435
gen 436
mp 418 424 437
mp 38 414 438
intro 439
+ 51 18
= 441 1
+ 51 17
+ 443 5
= 444 1
+ 5 17
+ 446 1
+ 17 51
+ 448 1
+ 51 1
+ 17 450
= 449 451
+ 51 5
+ 453 1
+ 51 8
= 454 455
all 456
spec 23 5 99
spec 457 17 458
spec 452 1 459
= 444 13
+ 1 51
= 450 462
spec 15 17 99
spec 463 5 464
refl 19
law 466
subst 461 18 446 465 467
subst 445 447 31 460 468
= 1 444
+ 443 1
+ 51 25
= 471 472
+ 49 5
+ 474 1
+ 49 8
= 475 476
all 477
spec 23 17 99
spec 478 5 479
spec 473 1 480
subst 470 19 20 481 467
subst 442 19 31 469 482
gen 483
gen 484
gen 485
mp 35 440 486
intro 487
+ 17 13
+ 453 17
= 1 490
spec 478 1 479
spec 456 5 492
refl 26
law 494
subst 491 26 489 493 495
= 441 450
= 25 299
spec 15 5 99
spec 498 1 499
refl 20
law 501
subst 497 8 13 500 502
subst 442 489 26 496 503
subst 445 20 26 504 481
gen 505
gen 506
gen 507
mp 30 488 508
intro 509
+ 18 265
+ 5 265
+ 17 512
= 511 513
imp 21 514
all 515
+ 8 0
+ 1 0
+ 5 518
= 517 519
ind 21
+ 18 0
= 522 1
= 18 25
+ 5 0
= 1 525
add0 1
law 527
refl 518
law 529
subst 526 518 1 528 530
refl 8
law 532
subst 524 1 518 531 533
add0 8
law 535
subst 523 8 519 534 536
mp 520 521 537
+ 443 6
= 539 1
s 19
s 444
= 542 1
s 20
s 441
= 545 1
+ 17 9
s 18
+ 51 548
= 549 450
+ 17 6
= 1 551
addS 5 1
law 553
refl 512
law 555
subst 552 512 9 554 556
refl 547
law 558
subst 550 9 512 557 559
= 1 549
addS 17 8
law 562
subst 561 547 544 563 559
subst 546 547 513 560 564
= 542 265
refl 541
law 567
subst 566 19 20 99 568
subst 543 544 513 565 569
addS 18 1
law 571
subst 540 541 513 570 572
intro 573
gen 574
mp 516 538 575
gen 576
gen 577
mp 24 510 578
intro 579
+ 265 5
= 512 581
imp 14 582
all 583
= 518 2
ind 14
= 525 1
+ 0 5
= 1 588
spec 3 1 99
refl 2
law 591
subst 589 2 1 590 592
subst 587 1 2 593 528
mp 585 586 594
= 551 1
= 548 1
s 13
+ 6 17
= 1 599
spec 11 1 99
spec 10 5 601
refl 581
law 603
subst 600 581 598 602 604
= 548 265
refl 9
law 607
subst 606 8 13 99 608
subst 597 598 581 605 609
subst 596 9 581 610 554
intro 611
gen 612
mp 584 595 613
gen 614
mp 16 580 615
intro 616
+ 6 265
s 512
= 618 619
imp 10 620
all 621
+ 265 0
s 518
= 623 624
ind 10
+ 6 0
= 627 1
= 6 265
refl 265
law 630
subst 629 1 518 531 631
add0 265
law 633
subst 628 265 624 632 634
mp 625 626 635
+ 342 6
= 637 1
s 7
+ 342 5
s 640
= 641 1
s 9
s 548
= 644 265
refl 643
law 646
subst 645 9 512 557 647
= 641 265
refl 639
law 650
subst 649 7 9 99 651
subst 642 643 619 648 652
addS 6 1
law 654
subst 638 639 619 653 655
intro 656
gen 657
mp 622 636 658
gen 659
mp 12 617 660
intro 661
+ 0 265
= 663 265
imp 3 664
all 665
+ 0 0
= 667 0
ind 3
add0 0
law 670
mp 668 669 671
+ 0 6
= 673 1
s 2
s 588
= 676 265
refl 675
law 678
subst 677 2 1 99 679
addS 0 1
law 681
subst 674 675 265 680 682
intro 683
gen 684
mp 666 672 685
mp 4 662 686"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((n0 * n2) + (n1 * n3)) + ((n1 * n2) + (n0 * n3))) = (((n1 * n2) + (n0 * n3)) + ((n0 * n2) + (n1 * n3)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((n0 * n2) + (n1 * n3)) + ((n1 * n2) + (n0 * n3))) = (((n1 * n2) + (n0 * n3)) + ((n0 * n2) + (n1 * n3)))))))) :=
  exportedNegative

#print axioms exportedNegative
#print axioms exported
open Lean in
run_cmd do
  for n in [``exportedNegative, ``exported] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"
end Replay_int_tranche_zsmul_int_int


namespace Replay_int_tranche_zsmul_int_one
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "v n1
z
s 1
* 0 2
v n0
* 4 1
+ 3 5
+ 6 4
* 4 2
* 0 1
+ 8 9
+ 10 0
= 7 11
all 12
all 13"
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
s 0
* 1 17
= 18 1
all 19
v n2
* 21 17
* 5 0
+ 22 23
+ 24 5
= 25 1
+ 18 23
+ 27 5
* 5 17
* 21 0
+ 29 30
+ 31 21
= 1 32
+ 1 21
= 32 34
= 31 1
+ 1 0
add0 1
law 38
+ 1 23
+ 5 30
= 41 8
mul0 5
law 43
refl 40
law 45
subst 42 23 0 44 46
+ 1 30
= 31 48
hyp
spec 19 1 50
refl 27
law 52
subst 49 18 1 51 53
subst 36 40 37 47 54
subst 36 37 1 39 55
refl 28
law 57
subst 35 27 1 56 58
subst 33 28 13 59 58
+ 21 1
= 61 34
spec 15 5 50
spec 62 1 63
= 25 13
* 1 0
+ 29 66
= 24 1
+ 5 0
add0 5
law 70
+ 5 66
+ 21 23
= 73 61
mul0 1
law 75
refl 72
law 77
subst 74 66 0 76 78
= 24 40
spec 19 5 50
refl 67
law 82
subst 80 29 5 81 83
subst 68 72 69 79 84
subst 68 69 5 71 85
+ 67 1
refl 87
law 88
subst 65 67 5 86 89
subst 26 8 13 64 90
subst 26 13 28 60 91
gen 92
gen 93
intro 94
= 29 1
+ 66 1
+ 23 5
= 98 1
spec 3 1 50
= 98 13
refl 97
law 102
subst 101 66 0 76 103
subst 99 2 1 100 104
mulS 1 0
law 106
subst 96 97 1 105 107
gen 108
mp 20 95 109
intro 110
s 1
+ 5 112
+ 112 5
= 113 114
imp 14 115
all 116
= 37 2
ind 14
= 69 1
+ 0 5
= 1 121
refl 2
law 123
subst 122 2 1 100 124
subst 120 1 2 125 39
mp 118 119 126
+ 21 6
= 128 1
+ 21 5
s 130
= 131 1
s 13
+ 6 21
= 1 134
spec 11 1 50
spec 10 5 136
refl 114
law 138
subst 135 114 133 137 139
= 131 112
refl 9
law 142
subst 141 8 13 50 143
subst 132 133 114 140 144
addS 5 1
law 146
subst 129 9 114 145 147
intro 148
gen 149
mp 117 127 150
gen 151
mp 16 111 152
intro 153
+ 6 112
s 113
= 155 156
imp 10 157
all 158
+ 112 0
s 37
= 160 161
ind 10
+ 6 0
= 164 1
= 6 112
= 1 69
refl 37
law 168
subst 167 37 1 39 169
refl 112
law 171
subst 166 1 37 170 172
add0 112
law 174
subst 165 112 161 173 175
mp 162 163 176
s 21
+ 178 6
= 179 1
s 7
+ 178 5
s 182
= 183 1
s 9
s 131
= 186 112
= 1 128
refl 113
law 189
subst 188 113 9 147 190
refl 185
law 192
subst 187 9 113 191 193
= 183 112
refl 181
law 196
subst 195 7 9 50 197
subst 184 185 156 194 198
addS 6 1
law 200
subst 180 181 156 199 201
intro 202
gen 203
mp 159 177 204
gen 205
mp 12 154 206
intro 207
+ 0 112
= 209 112
imp 3 210
all 211
+ 0 0
= 213 0
ind 3
add0 0
law 216
mp 214 215 217
+ 0 6
= 219 1
s 2
s 121
= 222 112
refl 221
law 224
subst 223 2 1 50 225
addS 0 1
law 227
subst 220 221 112 226 228
intro 229
gen 230
mp 212 218 231
mp 4 208 232"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, ((((n0 * (Nat.succ 0)) + (n1 * 0)) + n1) = (((n1 * (Nat.succ 0)) + (n0 * 0)) + n0)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported :
    (∀ n0 : Nat, (∀ n1 : Nat, ((((n0 * (Nat.succ 0)) + (n1 * 0)) + n1) = (((n1 * (Nat.succ 0)) + (n0 * 0)) + n0)))) :=
  exportedNegative

#print axioms exportedNegative
#print axioms exported
open Lean in
run_cmd do
  for n in [``exportedNegative, ``exported] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"
end Replay_int_tranche_zsmul_int_one
