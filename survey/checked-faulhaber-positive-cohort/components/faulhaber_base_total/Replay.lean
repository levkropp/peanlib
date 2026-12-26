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
v n13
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
v n7
s 72
+ 73 3
v n11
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
= 24 76
imp 104 9
all 105
imp 106 9
imp 107 68
all 108
all 109
v n6
s 111
+ 112 3
v n9
s 114
s 115
* 116 5
s 117
= 113 118
imp 119 9
all 120
imp 121 9
* 3 118
+ 123 111
= 13 124
imp 125 9
all 126
imp 127 9
imp 128 9
imp 122 129
imp 130 9
imp 131 9
imp 110 132
imp 133 9
imp 134 9
imp 22 135
imp 136 9
imp 137 9
all 138
imp 139 9
imp 140 9
all 141
imp 142 9
= 32 0
= 13 0
imp 144 145
+ 1 3
= 147 39
imp 148 9
all 149
imp 150 9
v n5
= 31 152
imp 153 9
all 154
imp 155 9
* 39 32
+ 157 3
= 158 152
imp 159 9
imp 156 160
imp 161 9
imp 162 9
all 163
imp 164 9
imp 151 165
imp 166 9
imp 146 167
imp 168 9
v n8
s 170
+ 171 3
= 172 72
imp 173 9
all 174
imp 175 9
= 5 0
imp 176 177
+ 72 3
= 179 170
imp 180 9
all 181
imp 182 9
v n10
+ 184 32
= 185 75
v n16
= 24 187
imp 188 9
all 189
imp 190 9
imp 191 68
all 192
all 193
s 152
+ 195 3
v n14
s 197
* 198 5
s 199
= 196 200
imp 201 9
all 202
imp 203 9
* 3 200
+ 205 152
= 13 206
imp 207 9
all 208
imp 209 9
imp 210 9
imp 204 211
imp 212 9
imp 213 9
imp 194 214
imp 215 9
imp 216 9
imp 22 217
imp 218 9
imp 219 9
all 220
imp 221 9
imp 222 9
all 223
imp 224 9
v n15
= 24 226
imp 227 9
all 228
imp 229 9
imp 230 68
all 231
all 232
s 39
+ 234 3
s 25
* 236 5
s 237
= 235 238
imp 239 9
all 240
imp 241 9
* 3 238
+ 243 39
= 13 244
imp 245 9
all 246
imp 247 9
imp 248 9
imp 242 249
imp 250 9
imp 251 9
imp 233 252
imp 253 9
imp 254 9
imp 22 255
imp 256 9
imp 257 9
all 258
imp 259 9
imp 260 9
all 261
imp 262 9
= 24 170
imp 264 9
all 265
imp 266 9
imp 267 68
all 268
all 269
s 32
+ 271 3
* 112 5
s 273
= 272 274
imp 275 9
all 276
imp 277 9
* 3 274
+ 279 32
= 13 280
imp 281 9
all 282
imp 283 9
imp 284 9
imp 278 285
imp 286 9
imp 287 9
imp 270 288
imp 289 9
imp 290 9
imp 22 291
imp 292 9
imp 293 9
all 294
imp 295 9
imp 296 9
all 297
imp 298 9
* 5 3
* 300 152
= 301 13
imp 302 9
imp 299 303
imp 304 9
imp 305 9
imp 263 306
imp 307 9
imp 308 9
imp 225 309
imp 310 9
imp 311 9
imp 186 312
imp 313 9
imp 314 9
all 315
imp 316 9
imp 317 9
all 318
imp 319 9
imp 320 9
all 321
imp 322 9
imp 323 9
all 324
imp 325 9
imp 183 326
imp 327 9
imp 178 328
imp 329 9
* 73 184
s 331
= 31 332
imp 333 9
all 334
imp 335 9
* 3 332
+ 337 5
= 75 338
imp 339 9
all 340
imp 341 9
imp 342 9
imp 336 343
imp 344 9
* 13 5
* 346 3
= 152 347
imp 348 9
imp 345 349
imp 350 9
imp 351 9
imp 330 352
imp 353 9
imp 354 9
imp 169 355
imp 356 9
imp 357 9
imp 143 358
imp 359 9
imp 360 9
imp 103 361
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
imp 375 9
all 376
imp 377 9
imp 378 9
all 379
imp 380 9
all 381
all 382
all 383
all 384
all 385
= 24 152
imp 387 9
all 388
imp 389 9
= 24 197
imp 391 9
all 392
imp 393 9
imp 394 68
all 395
all 396
v n12
s 398
* 399 5
s 400
= 74 401
imp 402 9
all 403
imp 404 9
* 3 401
+ 406 72
= 13 407
imp 408 9
all 409
imp 410 9
imp 411 9
imp 405 412
imp 413 9
imp 414 9
imp 397 415
imp 416 9
imp 417 9
imp 22 418
imp 419 9
imp 420 9
all 421
imp 422 9
imp 423 9
all 424
imp 425 9
= 74 72
imp 427 9
all 428
imp 429 9
imp 430 177
= 179 72
imp 432 9
all 433
imp 434 9
= 185 184
= 196 238
imp 437 9
all 438
imp 439 9
+ 243 152
= 13 441
imp 442 9
all 443
imp 444 9
imp 445 9
imp 440 446
imp 447 9
imp 448 9
imp 233 449
imp 450 9
imp 451 9
imp 22 452
imp 453 9
imp 454 9
all 455
imp 456 9
imp 457 9
all 458
imp 459 9
imp 460 309
imp 461 9
imp 462 9
imp 436 463
imp 464 9
imp 465 9
all 466
imp 467 9
imp 468 9
all 469
imp 470 9
imp 471 9
all 472
imp 473 9
imp 474 9
all 475
imp 476 9
imp 435 477
imp 478 9
imp 431 479
imp 480 9
* 73 75
s 482
= 31 483
imp 484 9
all 485
imp 486 9
* 3 483
+ 488 5
= 398 489
imp 490 9
all 491
imp 492 9
imp 493 9
imp 487 494
imp 495 9
imp 496 349
imp 497 9
imp 498 9
imp 481 499
imp 500 9
imp 501 9
imp 169 502
imp 503 9
imp 504 9
imp 143 505
imp 506 9
imp 507 9
imp 426 508
imp 509 9
imp 510 9
all 511
imp 512 9
imp 513 9
all 514
imp 515 9
imp 516 9
all 517
imp 518 9
imp 519 9
all 520
imp 521 9
imp 522 9
all 523
imp 524 9
imp 48 525
imp 390 526
all 527
all 528
imp 529 9
all 530
imp 531 9
imp 532 9
all 533
imp 534 9
all 535
all 536
all 537
imp 386 538"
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
+ 51 1
= 216 6
imp 217 89
all 218
imp 219 89
all 220
= 216 17
imp 222 89
all 223
imp 224 89
= 216 5
imp 226 89
all 227
imp 228 89
= 216 69
imp 230 89
all 231
imp 232 89
imp 229 233
imp 225 234
all 235
all 236
* 112 1
= 238 17
imp 239 89
all 240
imp 241 89
= 238 69
imp 243 89
all 244
imp 245 89
imp 242 246
all 247
all 248
all 249
imp 173 108
all 251
all 252
= 25 69
imp 254 89
all 255
imp 256 89
imp 229 257
all 258
all 259
= 8 112
imp 261 89
all 262
imp 263 89
= 59 17
imp 265 89
all 266
imp 267 89
imp 264 268
imp 229 269
all 270
imp 121 89
imp 271 272
imp 273 89
imp 274 89
imp 229 275
imp 276 89
imp 277 89
all 278
imp 279 89
all 280
all 281
s 112
= 7 283
imp 284 89
all 285
imp 286 89
* 283 1
+ 288 5
= 289 17
imp 290 89
all 291
imp 292 89
imp 293 89
imp 287 294
imp 295 89
imp 296 89
all 297
imp 298 89
all 299
all 300
* 168 112
s 302
= 7 303
imp 304 89
all 305
imp 306 89
* 303 1
+ 308 5
= 309 127
imp 310 89
all 311
imp 312 89
imp 313 89
imp 307 314
imp 315 89
* 1 303
+ 317 5
= 127 318
imp 319 89
all 320
imp 321 89
imp 322 89
imp 307 323
imp 324 89
imp 316 325
all 326
all 327
all 328
all 329
imp 325 89
all 331
imp 332 89
all 333
all 334
all 335
imp 229 197
all 337
* 5 5
* 5 339
s 340
= 58 341
imp 342 89
all 343
imp 344 89
imp 229 345
all 346
* 112 17
* 348 59
* 148 70
= 349 350
all 351
all 352
all 353
all 354
= 216 127
imp 356 89
all 357
imp 358 89
= 8 127
imp 360 89
all 361
imp 362 89
v n5
= 59 364
imp 365 89
all 366
imp 367 89
imp 363 368
imp 229 369
all 370
= 25 112
imp 372 89
all 373
imp 374 89
= 7 17
imp 376 89
all 377
imp 378 89
* 168 364
s 380
* 381 5
* 283 364
s 383
* 384 1
s 385
= 382 386
imp 387 89
all 388
imp 389 89
imp 390 89
all 391
imp 392 89
imp 379 393
imp 375 394
imp 371 395
imp 359 396
all 397
all 398
all 399
all 400
s 70
* 5 402
+ 403 1
* 17 404
s 405
s 69
* 407 402
= 406 408
all 409
all 410
all 411
= 59 112
imp 413 89
all 414
imp 415 89
imp 204 416
imp 229 417
all 418
= 7 112
imp 420 89
all 421
imp 422 89
* 6 127
s 424
* 425 1
* 283 127
s 427
* 428 17
s 429
= 426 430
imp 431 89
all 432
imp 433 89
imp 423 434
all 435
imp 436 89
all 437
imp 438 89
imp 419 439
imp 225 440
all 441
all 442
s 288
+ 348 5
* 444 445
+ 17 446
* 1 445
+ 448 17
* 449 283
+ 450 5
= 447 451
all 452
all 453
all 454
all 455
= 169 428
imp 457 89
all 458
imp 459 89
* 1 428
+ 461 17
= 364 462
imp 463 89
all 464
imp 465 89
imp 466 89
imp 460 467
imp 468 89
* 428 1
= 470 5
imp 471 89
all 472
imp 473 89
+ 364 5
= 475 462
imp 476 89
all 477
imp 478 89
imp 479 89
imp 460 480
imp 481 89
imp 474 482
imp 469 483
all 484
all 485
all 486
all 487
all 488
= 216 112
imp 490 89
all 491
imp 492 89
= 59 127
imp 494 89
all 495
imp 496 89
imp 264 497
imp 229 498
all 499
= 5 462
imp 501 89
all 502
imp 503 89
imp 504 89
imp 460 505
imp 506 89
= 169 364
imp 508 89
all 509
imp 510 89
v n6
* 168 512
s 513
= 7 514
imp 515 89
all 516
imp 517 89
v n7
* 1 514
+ 520 5
= 519 521
imp 522 89
all 523
imp 524 89
imp 525 89
imp 518 526
imp 527 89
= 112 521
imp 529 89
all 530
imp 531 89
imp 532 89
imp 518 533
imp 534 89
imp 528 535
imp 511 536
all 537
all 538
imp 539 89
imp 507 540
imp 541 89
imp 542 89
all 543
imp 544 89
imp 264 545
imp 500 546
imp 493 547
all 548
all 549
all 550
all 551
imp 325 363
all 553
all 554
all 555
all 556
imp 200 379
all 558
all 559
s 127
+ 561 1
s 364
= 562 563
imp 564 89
all 565
imp 566 89
* 561 5
+ 568 112
= 569 364
* 561 1
+ 571 17
= 572 364
imp 573 204
imp 570 574
imp 567 575
all 576
all 577
all 578
all 579
all 580
all 581
= 169 283
imp 583 89
all 584
imp 585 89
+ 288 17
= 587 127
imp 588 89
all 589
imp 590 89
imp 591 89
imp 586 592
imp 593 89
= 289 127
imp 595 89
all 596
imp 597 89
imp 598 89
imp 287 599
imp 600 89
imp 601 104
imp 594 602
all 603
all 604
all 605
all 606
imp 325 316
all 608
all 609
all 610
all 611
= 7 428
imp 613 89
all 614
imp 615 89
+ 461 5
= 364 617
imp 618 89
all 619
imp 620 89
imp 621 89
imp 616 622
imp 623 89
imp 624 104
imp 469 625
all 626
all 627
all 628
all 629
all 630
= 128 5
imp 632 89
all 633
imp 634 89
* 168 127
s 636
= 7 637
imp 638 89
all 639
imp 640 89
* 1 637
+ 642 5
= 112 643
imp 644 89
all 645
imp 646 89
imp 647 89
imp 641 648
imp 649 89
imp 528 650
imp 511 651
all 652
all 653
imp 654 89
all 655
imp 656 89
imp 635 657
imp 271 658
imp 229 659
all 660
all 661
all 662
all 663
+ 283 1
s 568
= 665 666
imp 667 89
all 668
imp 669 89
* 1 666
+ 671 112
= 17 672
imp 673 89
all 674
imp 675 89
imp 676 89
imp 670 677
imp 678 89
= 169 512
imp 680 89
all 681
imp 682 89
* 168 519
s 684
= 7 685
imp 686 89
all 687
imp 688 89
v n8
* 1 685
+ 691 5
= 690 692
imp 693 89
all 694
imp 695 89
imp 696 89
imp 689 697
imp 698 89
imp 699 325
imp 683 700
all 701
all 702
imp 703 89
imp 679 704
imp 705 89
imp 706 89
all 707
imp 708 89
imp 709 89
all 710
imp 711 89
all 712
all 713
all 714
all 715
* 168 690
s 717
= 7 718
imp 719 89
all 720
imp 721 89
v n9
* 1 718
+ 724 5
= 723 725
imp 726 89
all 727
imp 728 89
imp 729 89
imp 722 730
imp 731 89
imp 732 528
imp 511 733
all 734
all 735
= 169 112
imp 737 89
all 738
imp 739 89
= 364 643
imp 741 89
all 742
imp 743 89
imp 744 89
imp 641 745
imp 746 89
imp 747 528
imp 740 748
imp 736 749
all 750
all 751
all 752
all 753
all 754
all 755
all 756
s 51
+ 758 1
* 51 5
s 760
= 759 761
imp 762 89
all 763
imp 764 89
* 1 761
+ 766 51
= 17 767
imp 768 89
all 769
imp 770 89
imp 771 89
imp 765 772
imp 773 89
v n13
= 169 775
imp 776 89
all 777
imp 778 89
* 168 5
s 780
+ 781 1
s 168
* 783 112
s 784
= 782 785
imp 786 89
all 787
imp 788 89
* 1 785
+ 790 780
= 127 791
imp 792 89
all 793
imp 794 89
imp 795 89
imp 789 796
imp 797 89
imp 325 798
imp 779 799
all 800
all 801
s 519
+ 803 1
v n11
s 805
* 806 5
s 807
= 804 808
imp 809 89
all 810
imp 811 89
* 1 808
+ 813 519
= 17 814
imp 815 89
all 816
imp 817 89
imp 818 89
imp 812 819
imp 820 89
imp 821 89
imp 802 822
imp 823 89
imp 824 89
imp 774 825
imp 826 89
imp 827 89
all 828
imp 829 89
imp 830 89
all 831
imp 832 89
= 169 806
imp 834 89
all 835
imp 836 89
imp 837 799
all 838
all 839
s 512
+ 841 1
s 723
s 843
* 844 5
s 845
= 842 846
imp 847 89
all 848
imp 849 89
* 1 846
+ 851 512
= 17 852
imp 853 89
all 854
imp 855 89
imp 856 89
imp 850 857
imp 858 89
imp 859 89
imp 840 860
imp 861 89
imp 862 89
imp 774 863
imp 864 89
imp 865 89
all 866
imp 867 89
imp 868 89
all 869
imp 870 89
= 112 0
= 17 0
imp 872 873
= 7 364
imp 875 89
all 876
imp 877 89
* 127 112
+ 879 1
= 880 364
imp 881 89
imp 878 882
imp 883 89
imp 884 89
all 885
imp 886 89
imp 359 887
imp 888 89
imp 874 889
imp 890 89
= 804 519
imp 892 89
all 893
imp 894 89
= 5 0
imp 895 896
+ 519 1
= 898 519
imp 899 89
all 900
imp 901 89
v n10
+ 903 112
= 904 903
v n15
= 169 906
imp 907 89
all 908
imp 909 89
imp 910 799
all 911
all 912
+ 563 1
s 775
* 915 5
s 916
= 914 917
imp 918 89
all 919
imp 920 89
* 1 917
+ 922 364
= 17 923
imp 924 89
all 925
imp 926 89
imp 927 89
imp 921 928
imp 929 89
imp 930 89
imp 913 931
imp 932 89
imp 933 89
imp 774 934
imp 935 89
imp 936 89
all 937
imp 938 89
imp 939 89
all 940
imp 941 89
= 562 917
imp 943 89
all 944
imp 945 89
+ 922 127
= 17 947
imp 948 89
all 949
imp 950 89
imp 951 89
imp 946 952
imp 953 89
imp 954 89
imp 913 955
imp 956 89
imp 957 89
imp 774 958
imp 959 89
imp 960 89
all 961
imp 962 89
imp 963 89
all 964
imp 965 89
= 169 690
imp 967 89
all 968
imp 969 89
imp 970 799
all 971
all 972
* 841 5
s 974
= 665 975
imp 976 89
all 977
imp 978 89
* 1 975
+ 980 112
= 17 981
imp 982 89
all 983
imp 984 89
imp 985 89
imp 979 986
imp 987 89
imp 988 89
imp 973 989
imp 990 89
imp 991 89
imp 774 992
imp 993 89
imp 994 89
all 995
imp 996 89
imp 997 89
all 998
imp 999 89
* 59 364
= 1001 17
imp 1002 89
imp 1000 1003
imp 1004 89
imp 1005 89
imp 966 1006
imp 1007 89
imp 1008 89
imp 942 1009
imp 1010 89
imp 1011 89
imp 905 1012
imp 1013 89
imp 1014 89
all 1015
imp 1016 89
imp 1017 89
all 1018
imp 1019 89
imp 1020 89
all 1021
imp 1022 89
imp 1023 89
all 1024
imp 1025 89
imp 902 1026
imp 1027 89
imp 897 1028
imp 1029 89
* 803 903
s 1031
= 7 1032
imp 1033 89
all 1034
imp 1035 89
* 1 1032
+ 1037 5
= 805 1038
imp 1039 89
all 1040
imp 1041 89
imp 1042 89
imp 1036 1043
imp 1044 89
= 364 82
imp 1046 89
imp 1045 1047
imp 1048 89
imp 1049 89
imp 1030 1050
imp 1051 89
imp 1052 89
imp 891 1053
imp 1054 89
imp 1055 89
imp 871 1056
imp 1057 89
imp 1058 89
imp 833 1059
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
imp 1073 89
all 1074
imp 1075 89
imp 1076 89
all 1077
imp 1078 89
imp 379 1079
all 1080
= 804 917
imp 1082 89
all 1083
imp 1084 89
+ 922 519
= 17 1086
imp 1087 89
all 1088
imp 1089 89
imp 1090 89
imp 1085 1091
imp 1092 89
imp 1093 89
imp 913 1094
imp 1095 89
imp 1096 89
imp 774 1097
imp 1098 89
imp 1099 89
all 1100
imp 1101 89
imp 1102 89
all 1103
imp 1104 89
v n12
* 803 1106
s 1107
= 7 1108
imp 1109 89
all 1110
imp 1111 89
* 1 1108
+ 1113 5
= 775 1114
imp 1115 89
all 1116
imp 1117 89
imp 1118 89
imp 1112 1119
imp 1120 89
imp 1121 1047
imp 1122 89
imp 1123 89
imp 1030 1124
imp 1125 89
imp 1126 89
imp 891 1127
imp 1128 89
imp 1129 89
imp 871 1130
imp 1131 89
imp 1132 89
imp 1105 1133
imp 1134 89
imp 1135 89
all 1136
imp 1137 89
imp 1138 89
all 1139
imp 1140 89
imp 1141 89
all 1142
imp 1143 89
imp 1144 89
all 1145
imp 1146 89
imp 1147 89
all 1148
imp 1149 89
imp 325 1150
imp 511 1151
all 1152
all 1153
imp 1154 89
all 1155
imp 1156 89
imp 1157 89
all 1158
imp 1159 89
imp 1081 1160
all 1161
all 1162
all 1163
all 1164
s 690
+ 1166 1
= 1167 519
imp 1168 89
all 1169
imp 1170 89
imp 1171 896
= 898 690
imp 1173 89
all 1174
imp 1175 89
= 904 805
v n16
= 169 1178
imp 1179 89
all 1180
imp 1181 89
imp 1182 799
all 1183
all 1184
v n14
s 1186
* 1187 5
s 1188
= 914 1189
imp 1190 89
all 1191
imp 1192 89
* 1 1189
+ 1194 364
= 17 1195
imp 1196 89
all 1197
imp 1198 89
imp 1199 89
imp 1193 1200
imp 1201 89
imp 1202 89
imp 1185 1203
imp 1204 89
imp 1205 89
imp 774 1206
imp 1207 89
imp 1208 89
all 1209
imp 1210 89
imp 1211 89
all 1212
imp 1213 89
imp 1214 1009
imp 1215 89
imp 1216 89
imp 1177 1217
imp 1218 89
imp 1219 89
all 1220
imp 1221 89
imp 1222 89
all 1223
imp 1224 89
imp 1225 89
all 1226
imp 1227 89
imp 1228 89
all 1229
imp 1230 89
imp 1176 1231
imp 1232 89
imp 1172 1233
imp 1234 89
imp 1235 1050
imp 1236 89
imp 1237 89
imp 891 1238
imp 1239 89
imp 1240 89
imp 871 1241
imp 1242 89
imp 1243 89
imp 833 1244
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
imp 1258 89
all 1259
imp 1260 89
imp 1261 89
all 1262
imp 1263 89
all 1264
all 1265
all 1266
all 1267
all 1268
imp 1269 1269
= 169 1106
imp 1271 89
all 1272
imp 1273 89
imp 1274 799
all 1275
all 1276
s 903
* 1278 5
s 1279
= 804 1280
imp 1281 89
all 1282
imp 1283 89
* 1 1280
+ 1285 519
= 17 1286
imp 1287 89
all 1288
imp 1289 89
imp 1290 89
imp 1284 1291
imp 1292 89
imp 1293 89
imp 1277 1294
imp 1295 89
imp 1296 89
imp 774 1297
imp 1298 89
imp 1299 89
all 1300
imp 1301 89
imp 1302 89
all 1303
imp 1304 89
* 803 723
s 1306
= 7 1307
imp 1308 89
all 1309
imp 1310 89
* 1 1307
+ 1312 5
= 903 1313
imp 1314 89
all 1315
imp 1316 89
imp 1317 89
imp 1311 1318
imp 1319 89
imp 1320 1047
imp 1321 89
imp 1322 89
imp 1030 1323
imp 1324 89
imp 1325 89
imp 891 1326
imp 1327 89
imp 1328 89
imp 871 1329
imp 1330 89
imp 1331 89
imp 1305 1332
imp 1333 89
imp 1334 89
all 1335
imp 1336 89
imp 1337 89
all 1338
imp 1339 89
imp 1340 89
all 1341
imp 1342 89
imp 1343 89
all 1344
imp 1345 89
imp 1346 89
all 1347
imp 1348 89
imp 1349 89
all 1350
imp 1351 89
imp 379 1352
all 1353
* 803 805
s 1355
= 7 1356
imp 1357 89
all 1358
imp 1359 89
* 1 1356
+ 1361 5
= 1106 1362
imp 1363 89
all 1364
imp 1365 89
imp 1366 89
imp 1360 1367
imp 1368 89
imp 1369 1047
imp 1370 89
imp 1371 89
imp 1030 1372
imp 1373 89
imp 1374 89
imp 891 1375
imp 1376 89
imp 1377 89
imp 871 1378
imp 1379 89
imp 1380 89
imp 833 1381
imp 1382 89
imp 1383 89
all 1384
imp 1385 89
imp 1386 89
all 1387
imp 1388 89
imp 1389 89
all 1390
imp 1391 89
imp 1392 89
all 1393
imp 1394 89
imp 1395 89
all 1396
imp 1397 89
imp 1398 89
all 1399
imp 1400 89
imp 379 1401
all 1402
* 803 775
s 1404
= 7 1405
imp 1406 89
all 1407
imp 1408 89
* 1 1405
+ 1410 5
= 1186 1411
imp 1412 89
all 1413
imp 1414 89
imp 1415 89
imp 1409 1416
imp 1417 89
imp 1418 1047
imp 1419 89
imp 1420 89
imp 1030 1421
imp 1422 89
imp 1423 89
imp 891 1424
imp 1425 89
imp 1426 89
imp 871 1427
imp 1428 89
imp 1429 89
imp 1105 1430
imp 1431 89
imp 1432 89
all 1433
imp 1434 89
imp 1435 89
all 1436
imp 1437 89
imp 1438 89
all 1439
imp 1440 89
imp 1441 89
all 1442
imp 1443 89
imp 1444 89
all 1445
imp 1446 89
imp 325 1447
imp 511 1448
all 1449
all 1450
imp 1451 89
all 1452
imp 1453 89
imp 1454 89
all 1455
imp 1456 89
imp 1403 1457
all 1458
= 775 1038
imp 1460 89
all 1461
imp 1462 89
imp 1463 89
imp 1036 1464
imp 1465 89
imp 1466 1047
imp 1467 89
imp 1468 89
imp 1030 1469
imp 1470 89
imp 1471 89
imp 891 1472
imp 1473 89
imp 1474 89
imp 871 1475
imp 1476 89
imp 1477 89
imp 833 1478
imp 1479 89
imp 1480 89
all 1481
imp 1482 89
imp 1483 89
all 1484
imp 1485 89
imp 1486 89
all 1487
imp 1488 89
imp 1489 89
all 1490
imp 1491 89
imp 1492 89
all 1493
imp 1494 89
imp 1495 89
all 1496
imp 1497 89
imp 379 1498
all 1499
= 906 1114
imp 1501 89
all 1502
imp 1503 89
imp 1504 89
imp 1112 1505
imp 1506 89
imp 1507 1047
imp 1508 89
imp 1509 89
imp 1030 1510
imp 1511 89
imp 1512 89
imp 891 1513
imp 1514 89
imp 1515 89
imp 871 1516
imp 1517 89
imp 1518 89
imp 1105 1519
imp 1520 89
imp 1521 89
all 1522
imp 1523 89
imp 1524 89
all 1525
imp 1526 89
imp 1527 89
all 1528
imp 1529 89
imp 1530 89
all 1531
imp 1532 89
imp 1533 89
all 1534
imp 1535 89
imp 325 1536
imp 511 1537
all 1538
all 1539
imp 1540 89
all 1541
imp 1542 89
imp 1543 89
all 1544
imp 1545 89
imp 1500 1546
all 1547
all 1548
hyp
spec 1164 17 1550
spec 1549 5 1551
spec 1459 1 1552
spec 1161 1 1553
= 169 1186
imp 1555 89
all 1556
imp 1557 89
imp 1558 799
all 1559
all 1560
s 1106
* 1562 5
s 1563
= 804 1564
imp 1565 89
all 1566
imp 1567 89
* 1 1564
+ 1569 519
= 17 1570
imp 1571 89
all 1572
imp 1573 89
imp 1574 89
imp 1568 1575
imp 1576 89
imp 1577 89
imp 1561 1578
imp 1579 89
imp 1580 89
imp 774 1581
imp 1582 89
imp 1583 89
all 1584
imp 1585 89
imp 1586 89
all 1587
imp 1588 89
imp 1235 1372
imp 1590 89
imp 1591 89
imp 891 1592
imp 1593 89
imp 1594 89
imp 871 1595
imp 1596 89
imp 1597 89
imp 1589 1598
imp 1599 89
imp 1600 89
all 1601
imp 1602 89
imp 1603 89
all 1604
imp 1605 89
imp 1606 89
all 1607
imp 1608 89
imp 1609 89
all 1610
imp 1611 89
imp 1612 89
all 1613
imp 1614 89
imp 1615 89
all 1616
imp 1617 89
all 1618
imp 1235 1124
imp 1620 89
imp 1621 89
imp 891 1622
imp 1623 89
imp 1624 89
imp 871 1625
imp 1626 89
imp 1627 89
imp 833 1628
imp 1629 89
imp 1630 89
all 1631
imp 1632 89
imp 1633 89
all 1634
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
all 1648
all 1649
= 1186 1038
imp 1651 89
all 1652
imp 1653 89
imp 1654 89
imp 1036 1655
imp 1656 89
imp 1657 1047
imp 1658 89
imp 1659 89
imp 1235 1660
imp 1661 89
imp 1662 89
imp 891 1663
imp 1664 89
imp 1665 89
imp 871 1666
imp 1667 89
imp 1668 89
imp 833 1669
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
imp 1680 89
all 1681
imp 1682 89
imp 1683 89
all 1684
imp 1685 89
imp 1686 89
all 1687
imp 1688 89
all 1689
all 1690
all 1691
mp 1269 1550 1550
spec 1268 112 1693
spec 1692 17 1694
spec 1650 5 1695
spec 1619 1 1696
spec 1264 1 1697
intro 1698
gen 1699
mp 1354 1554 1700
gen 1701
gen 1702
gen 1703
intro 1704
intro 1705
intro 1550
mp 1270 1706 1707
intro 1708
= 7 168
imp 1710 89
all 1711
imp 1712 89
imp 1713 1079
all 1714
= 169 563
imp 1716 89
all 1717
imp 1718 89
imp 1719 1151
all 1720
all 1721
imp 1722 89
all 1723
imp 1724 89
imp 1725 89
all 1726
imp 1727 89
imp 1715 1728
imp 1161 1729
all 1730
= 7 0
imp 1732 89
all 1733
imp 1734 89
imp 1735 1352
all 1736
= 169 0
imp 1738 89
all 1739
imp 1740 89
imp 1589 1381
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
imp 1752 89
all 1753
imp 1754 89
imp 1755 89
all 1756
imp 1757 89
imp 325 1758
imp 1741 1759
all 1760
all 1761
imp 1762 89
all 1763
imp 1764 89
imp 1765 89
all 1766
imp 1767 89
imp 1737 1768
ind 1161
= 0 318
imp 1771 89
all 1772
imp 1773 89
imp 1774 89
imp 307 1775
imp 1776 89
imp 1777 1076
imp 1741 1778
all 1779
all 1780
imp 1781 89
all 1782
imp 1783 89
spec 1766 0 1550
* 168 0
s 1786
= 7 1787
imp 1788 89
all 1789
imp 1790 89
* 1 1787
+ 1792 5
= 0 1793
imp 1794 89
all 1795
imp 1796 89
imp 1797 89
imp 1791 1798
imp 1799 89
imp 1800 1349
imp 1741 1801
all 1802
all 1803
spec 1782 0 1550
= 169 17
imp 1806 89
all 1807
imp 1808 89
spec 181 5 1550
= 2 17
imp 1811 89
all 1812
imp 1813 89
= 665 0
imp 1815 89
all 1816
imp 1817 89
= 665 5
imp 1819 89
all 1820
imp 1821 89
imp 97 1822
imp 1818 1823
= 562 17
imp 1825 89
all 1826
imp 1827 89
= 562 5
imp 1829 89
all 1830
imp 1831 89
imp 108 1832
imp 1828 1833
all 1834
spec 125 6 1550
spec 1835 0 1836
spec 1824 5 1837
mp 1741 1838 1550
spec 97 5 1550
mp 1814 1839 1840
mp 1809 1810 1841
intro 1842
dne 1843
intro 1844
intro 1845
gen 1846
gen 1847
mp 1804 1805 1848
intro 1849
mp 1784 1785 1850
intro 1851
intro 1852
mp 1769 1770 1853
imp 1758 89
all 1855
imp 1856 89
imp 287 1857
spec 1858 1 1550
= 25 168
imp 1860 89
all 1861
imp 1862 89
imp 121 186
imp 740 1864
= 665 17
imp 1866 89
all 1867
imp 1868 89
imp 108 1822
imp 1869 1870
all 1871
spec 125 193 1550
spec 1872 5 1873
spec 1865 6 1874
mp 379 1875 1550
spec 102 5 1550
mp 1863 1876 1877
mp 1713 1859 1878
intro 1879
gen 1880
mp 1081 1550 1881
= 169 841
imp 1883 89
all 1884
imp 1885 89
= 804 1189
imp 1887 89
all 1888
imp 1889 89
+ 1194 519
= 17 1891
imp 1892 89
all 1893
imp 1894 89
imp 1895 89
imp 1890 1896
imp 1897 89
imp 1898 89
imp 1185 1899
imp 1900 89
imp 1901 89
imp 774 1902
imp 1903 89
imp 1904 89
all 1905
imp 1906 89
imp 1907 89
all 1908
imp 1909 89
imp 1910 1430
imp 1911 89
imp 1912 89
all 1913
imp 1914 89
imp 1915 89
all 1916
imp 1917 89
imp 1918 89
all 1919
imp 1920 89
imp 1921 89
all 1922
imp 1923 89
imp 1924 89
all 1925
imp 1926 89
imp 325 1927
imp 1886 1928
all 1929
all 1930
imp 1931 89
all 1932
imp 1933 89
imp 1934 89
all 1935
imp 1936 89
= 169 803
imp 1938 89
all 1939
imp 1940 89
v n17
= 169 1942
imp 1943 89
all 1944
imp 1945 89
imp 1946 799
all 1947
all 1948
s 906
* 1950 5
s 1951
= 804 1952
imp 1953 89
all 1954
imp 1955 89
* 1 1952
+ 1957 519
= 17 1958
imp 1959 89
all 1960
imp 1961 89
imp 1962 89
imp 1956 1963
imp 1964 89
imp 1965 89
imp 1949 1966
imp 1967 89
imp 1968 89
imp 774 1969
imp 1970 89
imp 1971 89
all 1972
imp 1973 89
imp 1974 89
all 1975
imp 1976 89
* 803 1186
s 1978
= 7 1979
imp 1980 89
all 1981
imp 1982 89
* 1 1979
+ 1984 5
= 906 1985
imp 1986 89
all 1987
imp 1988 89
imp 1989 89
imp 1983 1990
imp 1991 89
imp 1992 1047
imp 1993 89
imp 1994 89
imp 1030 1995
imp 1996 89
imp 1997 89
imp 891 1998
imp 1999 89
imp 2000 89
imp 871 2001
imp 2002 89
imp 2003 89
imp 1977 2004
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
imp 2015 89
all 2016
imp 2017 89
imp 2018 89
all 2019
imp 2020 89
imp 325 2021
imp 1941 2022
all 2023
all 2024
imp 2025 89
all 2026
imp 2027 89
imp 2028 89
all 2029
imp 2030 89
= 169 915
imp 2032 89
all 2033
imp 2034 89
imp 2035 799
all 2036
all 2037
s 806
* 2039 5
s 2040
= 842 2041
imp 2042 89
all 2043
imp 2044 89
* 1 2041
+ 2046 512
= 17 2047
imp 2048 89
all 2049
imp 2050 89
imp 2051 89
imp 2045 2052
imp 2053 89
imp 2054 89
imp 2038 2055
imp 2056 89
imp 2057 89
imp 774 2058
imp 2059 89
imp 2060 89
all 2061
imp 2062 89
imp 2063 89
all 2064
imp 2065 89
+ 843 1
= 2067 723
imp 2068 89
all 2069
imp 2070 89
imp 2071 896
+ 723 1
= 2073 723
imp 2074 89
all 2075
imp 2076 89
+ 1106 112
= 2078 1106
= 914 1952
imp 2080 89
all 2081
imp 2082 89
+ 1957 364
= 17 2084
imp 2085 89
all 2086
imp 2087 89
imp 2088 89
imp 2083 2089
imp 2090 89
imp 2091 89
imp 1949 2092
imp 2093 89
imp 2094 89
imp 774 2095
imp 2096 89
imp 2097 89
all 2098
imp 2099 89
imp 2100 89
all 2101
imp 2102 89
= 562 1952
imp 2104 89
all 2105
imp 2106 89
+ 1957 127
= 17 2108
imp 2109 89
all 2110
imp 2111 89
imp 2112 89
imp 2107 2113
imp 2114 89
imp 2115 89
imp 1949 2116
imp 2117 89
imp 2118 89
imp 774 2119
imp 2120 89
imp 2121 89
all 2122
imp 2123 89
imp 2124 89
all 2125
imp 2126 89
imp 2127 1006
imp 2128 89
imp 2129 89
imp 2103 2130
imp 2131 89
imp 2132 89
imp 2079 2133
imp 2134 89
imp 2135 89
all 2136
imp 2137 89
imp 2138 89
all 2139
imp 2140 89
imp 2141 89
all 2142
imp 2143 89
imp 2144 89
all 2145
imp 2146 89
imp 2077 2147
imp 2148 89
imp 2072 2149
imp 2150 89
* 843 805
s 2152
= 7 2153
imp 2154 89
all 2155
imp 2156 89
* 1 2153
+ 2158 5
= 1106 2159
imp 2160 89
all 2161
imp 2162 89
imp 2163 89
imp 2157 2164
imp 2165 89
imp 2166 1047
imp 2167 89
imp 2168 89
imp 2151 2169
imp 2170 89
imp 2171 89
imp 891 2172
imp 2173 89
imp 2174 89
imp 2066 2175
imp 2176 89
imp 2177 89
imp 1589 2178
imp 2179 89
imp 2180 89
all 2181
imp 2182 89
imp 2183 89
all 2184
imp 2185 89
imp 2186 89
all 2187
imp 2188 89
imp 2189 89
all 2190
imp 2191 89
imp 2192 89
all 2193
imp 2194 89
imp 2195 89
all 2196
= 665 283
imp 2198 89
all 2199
imp 2200 89
= 7 561
imp 2202 89
all 2203
imp 2204 89
imp 1150 89
all 2206
imp 2207 89
imp 2205 2208
spec 2209 17 1550
spec 92 168 1550
mp 2201 2210 2211
= 169 1166
imp 2213 89
all 2214
imp 2215 89
v n18
= 169 2217
imp 2218 89
all 2219
imp 2220 89
imp 2221 799
all 2222
all 2223
s 1178
* 2225 5
s 2226
= 804 2227
imp 2228 89
all 2229
imp 2230 89
* 1 2227
+ 2232 519
= 17 2233
imp 2234 89
all 2235
imp 2236 89
imp 2237 89
imp 2231 2238
imp 2239 89
imp 2240 89
imp 2224 2241
imp 2242 89
imp 2243 89
imp 774 2244
imp 2245 89
imp 2246 89
all 2247
imp 2248 89
imp 2249 89
all 2250
imp 2251 89
* 803 906
s 2253
= 7 2254
imp 2255 89
all 2256
imp 2257 89
* 1 2254
+ 2259 5
= 1178 2260
imp 2261 89
all 2262
imp 2263 89
imp 2264 89
imp 2258 2265
imp 2266 89
imp 2267 1047
imp 2268 89
imp 2269 89
imp 1030 2270
imp 2271 89
imp 2272 89
imp 891 2273
imp 2274 89
imp 2275 89
imp 871 2276
imp 2277 89
imp 2278 89
imp 2252 2279
imp 2280 89
imp 2281 89
all 2282
imp 2283 89
imp 2284 89
all 2285
imp 2286 89
imp 2287 89
all 2288
imp 2289 89
imp 2290 89
all 2291
imp 2292 89
imp 2293 89
all 2294
imp 2295 89
imp 325 2296
imp 2216 2297
all 2298
all 2299
imp 2300 89
all 2301
imp 2302 89
imp 2303 89
all 2304
imp 2305 89
imp 528 325
imp 970 2307
all 2308
all 2309
imp 2310 89
imp 988 2311
imp 2312 89
imp 2313 89
all 2314
imp 2315 89
imp 2316 89
all 2317
* 803 5
s 2319
= 665 2320
imp 2321 89
all 2322
imp 2323 89
* 1 2320
+ 2325 112
= 17 2326
imp 2327 89
all 2328
imp 2329 89
imp 2330 89
imp 2324 2331
imp 2332 89
= 169 723
imp 2334 89
all 2335
imp 2336 89
imp 2337 700
all 2338
all 2339
imp 2340 89
imp 2333 2341
imp 2342 89
imp 2343 89
all 2344
imp 2345 89
imp 2346 89
all 2347
imp 2348 89
imp 732 325
imp 683 2350
all 2351
all 2352
imp 2353 89
imp 679 2354
imp 2355 89
imp 2356 89
all 2357
imp 2358 89
imp 2359 89
all 2360
imp 2361 89
all 2362
= 903 692
imp 2364 89
all 2365
imp 2366 89
imp 2367 89
imp 689 2368
imp 2369 89
imp 2370 325
imp 683 2371
all 2372
all 2373
imp 2374 89
imp 679 2375
imp 2376 89
imp 2377 89
all 2378
imp 2379 89
imp 2380 89
all 2381
imp 2382 89
all 2383
all 2384
spec 715 17 1550
spec 2385 5 2386
spec 2363 112 2387
spec 2349 1 2388
= 169 843
imp 2390 89
all 2391
imp 2392 89
v n19
= 169 2394
imp 2395 89
all 2396
imp 2397 89
imp 2398 799
all 2399
all 2400
s 1942
* 2402 5
s 2403
= 804 2404
imp 2405 89
all 2406
imp 2407 89
* 1 2404
+ 2409 519
= 17 2410
imp 2411 89
all 2412
imp 2413 89
imp 2414 89
imp 2408 2415
imp 2416 89
imp 2417 89
imp 2401 2418
imp 2419 89
imp 2420 89
imp 774 2421
imp 2422 89
imp 2423 89
all 2424
imp 2425 89
imp 2426 89
all 2427
imp 2428 89
* 803 1178
s 2430
= 7 2431
imp 2432 89
all 2433
imp 2434 89
* 1 2431
+ 2436 5
= 1942 2437
imp 2438 89
all 2439
imp 2440 89
imp 2441 89
imp 2435 2442
imp 2443 89
imp 2444 1047
imp 2445 89
imp 2446 89
imp 1030 2447
imp 2448 89
imp 2449 89
imp 891 2450
imp 2451 89
imp 2452 89
imp 871 2453
imp 2454 89
imp 2455 89
imp 2429 2456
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
imp 2470 89
all 2471
imp 2472 89
imp 325 2473
imp 2393 2474
all 2475
all 2476
imp 2477 89
all 2478
imp 2479 89
imp 2480 89
all 2481
imp 2482 89
= 169 1278
imp 2484 89
all 2485
imp 2486 89
v n20
= 169 2488
imp 2489 89
all 2490
imp 2491 89
imp 2492 799
all 2493
all 2494
s 2217
* 2496 5
s 2497
= 804 2498
imp 2499 89
all 2500
imp 2501 89
* 1 2498
+ 2503 519
= 17 2504
imp 2505 89
all 2506
imp 2507 89
imp 2508 89
imp 2502 2509
imp 2510 89
imp 2511 89
imp 2495 2512
imp 2513 89
imp 2514 89
imp 774 2515
imp 2516 89
imp 2517 89
all 2518
imp 2519 89
imp 2520 89
all 2521
imp 2522 89
* 803 1942
s 2524
= 7 2525
imp 2526 89
all 2527
imp 2528 89
* 1 2525
+ 2530 5
= 2217 2531
imp 2532 89
all 2533
imp 2534 89
imp 2535 89
imp 2529 2536
imp 2537 89
imp 2538 1047
imp 2539 89
imp 2540 89
imp 1030 2541
imp 2542 89
imp 2543 89
imp 891 2544
imp 2545 89
imp 2546 89
imp 871 2547
imp 2548 89
imp 2549 89
imp 2523 2550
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
imp 2564 89
all 2565
imp 2566 89
imp 325 2567
imp 2487 2568
all 2569
all 2570
imp 2571 89
all 2572
imp 2573 89
imp 2574 89
all 2575
imp 2576 89
= 364 318
imp 2578 89
all 2579
imp 2580 89
imp 2581 89
imp 307 2582
imp 2583 89
imp 2584 2473
imp 2393 2585
all 2586
all 2587
imp 2588 89
all 2589
imp 2590 89
spec 2575 5 1550
spec 2589 1 1550
= 5 519
imp 2594 89
= 665 723
imp 2596 89
all 2597
imp 2598 89
* 283 519
s 2600
= 7 2601
imp 2602 89
all 2603
imp 2604 89
* 1 2601
+ 2606 5
= 690 2607
imp 2608 89
all 2609
imp 2610 89
imp 2611 89
imp 2605 2612
imp 2613 89
= 169 1562
imp 2615 89
all 2616
imp 2617 89
imp 2618 799
all 2619
all 2620
s 1278
* 2622 5
s 2623
= 842 2624
imp 2625 89
all 2626
imp 2627 89
* 1 2624
+ 2629 512
= 17 2630
imp 2631 89
all 2632
imp 2633 89
imp 2634 89
imp 2628 2635
imp 2636 89
imp 2637 89
imp 2621 2638
imp 2639 89
imp 2640 89
imp 774 2641
imp 2642 89
imp 2643 89
all 2644
imp 2645 89
imp 2646 89
all 2647
imp 2648 89
= 1167 690
imp 2650 89
all 2651
imp 2652 89
imp 2653 896
+ 690 1
= 2655 690
imp 2656 89
all 2657
imp 2658 89
+ 805 112
= 2660 805
= 562 1189
imp 2662 89
all 2663
imp 2664 89
+ 1194 127
= 17 2666
imp 2667 89
all 2668
imp 2669 89
imp 2670 89
imp 2665 2671
imp 2672 89
imp 2673 89
imp 1185 2674
imp 2675 89
imp 2676 89
imp 774 2677
imp 2678 89
imp 2679 89
all 2680
imp 2681 89
imp 2682 89
all 2683
imp 2684 89
imp 2685 1006
imp 2686 89
imp 2687 89
imp 1214 2688
imp 2689 89
imp 2690 89
imp 2661 2691
imp 2692 89
imp 2693 89
all 2694
imp 2695 89
imp 2696 89
all 2697
imp 2698 89
imp 2699 89
all 2700
imp 2701 89
imp 2702 89
all 2703
imp 2704 89
imp 2659 2705
imp 2706 89
imp 2654 2707
imp 2708 89
* 1166 1178
s 2710
= 7 2711
imp 2712 89
all 2713
imp 2714 89
* 1 2711
+ 2716 5
= 1942 2717
imp 2718 89
all 2719
imp 2720 89
imp 2721 89
imp 2715 2722
imp 2723 89
imp 2724 1047
imp 2725 89
imp 2726 89
imp 2709 2727
imp 2728 89
imp 2729 89
imp 891 2730
imp 2731 89
imp 2732 89
imp 2649 2733
imp 2734 89
imp 2735 89
imp 2429 2736
imp 2737 89
imp 2738 89
all 2739
imp 2740 89
imp 2741 89
all 2742
imp 2743 89
imp 2744 89
all 2745
imp 2746 89
imp 2747 89
all 2748
imp 2749 89
imp 2750 89
all 2751
imp 2752 89
imp 2614 2753
imp 2599 2754
= 169 903
imp 2756 89
all 2757
imp 2758 89
imp 732 2567
imp 2759 2760
all 2761
spec 2762 5 1550
spec 2755 1 2763
mp 970 2764 1550
= 7 381
imp 2766 89
all 2767
imp 2768 89
* 1 381
+ 2770 5
= 512 2771
imp 2772 89
all 2773
imp 2774 89
imp 2775 89
imp 2769 2776
imp 2777 89
imp 732 2778
imp 2759 2779
all 2780
all 2781
= 169 805
imp 2783 89
all 2784
imp 2785 89
* 168 723
s 2787
= 7 2788
imp 2789 89
all 2790
imp 2791 89
* 1 2788
+ 2793 5
= 903 2794
imp 2795 89
all 2796
imp 2797 89
imp 2798 89
imp 2792 2799
imp 2800 89
imp 2801 528
imp 2786 2802
all 2803
all 2804
imp 624 2614
imp 2599 2806
imp 2805 2807
* 168 903
s 2809
= 7 2810
imp 2811 89
all 2812
imp 2813 89
* 1 2810
+ 2815 5
= 805 2816
imp 2817 89
all 2818
imp 2819 89
imp 2820 89
imp 2814 2821
imp 2822 89
imp 2823 699
imp 1274 2824
all 2825
all 2826
imp 2778 732
imp 2759 2828
imp 2827 2829
all 2830
* 168 805
s 2832
= 7 2833
imp 2834 89
all 2835
imp 2836 89
* 1 2833
+ 2838 5
= 1106 2839
imp 2840 89
all 2841
imp 2842 89
imp 2843 89
imp 2837 2844
imp 2845 89
imp 2846 732
imp 511 2847
all 2848
all 2849
imp 528 2801
imp 740 2851
imp 2850 2852
all 2853
all 2854
* 168 1106
s 2856
= 7 2857
imp 2858 89
all 2859
imp 2860 89
* 1 2857
+ 2862 5
= 775 2863
imp 2864 89
all 2865
imp 2866 89
imp 2867 89
imp 2861 2868
imp 2869 89
= 903 521
imp 2871 89
all 2872
imp 2873 89
imp 2874 89
imp 518 2875
imp 2876 89
imp 2870 2877
imp 511 2878
all 2879
all 2880
= 690 643
imp 2882 89
all 2883
imp 2884 89
imp 2885 89
imp 641 2886
imp 2887 89
imp 2888 2823
imp 740 2889
imp 2881 2890
all 2891
all 2892
all 2893
* 168 775
s 2895
= 7 2896
imp 2897 89
all 2898
imp 2899 89
* 1 2896
+ 2901 5
= 1186 2902
imp 2903 89
all 2904
imp 2905 89
imp 2906 89
imp 2900 2907
imp 2908 89
imp 2909 528
imp 511 2910
all 2911
all 2912
imp 747 2846
imp 740 2914
imp 2913 2915
all 2916
all 2917
all 2918
all 2919
= 906 725
imp 2921 89
all 2922
imp 2923 89
imp 2924 89
imp 722 2925
imp 2926 89
imp 2927 528
imp 511 2928
all 2929
all 2930
= 775 521
imp 2932 89
all 2933
imp 2934 89
imp 2935 89
imp 518 2936
imp 2937 89
imp 747 2938
imp 740 2939
imp 2931 2940
all 2941
all 2942
all 2943
all 2944
all 2945
spec 756 512 1550
spec 2946 364 2947
spec 2920 112 2948
spec 2894 17 2949
spec 2855 519 2950
spec 2831 5 2951
spec 2808 1 2952
mp 2782 2953 1550
mp 970 2954 1550
mp 325 2955 1550
mp 528 2765 2956
intro 2957
= 25 690
imp 2959 89
all 2960
imp 2961 89
= 17 1
imp 2963 89
imp 2964 1822
imp 121 2965
spec 210 5 1550
spec 2966 519 2967
= 665 6
imp 2969 89
all 2970
imp 2971 89
imp 2972 121
spec 252 5 1550
spec 2973 519 2974
mp 2216 2975 1550
mp 2962 2968 2976
mp 2595 2977 1550
mp 970 2958 2978
mp 2296 1550 2979
intro 2980
imp 2487 799
all 2982
all 2983
s 1166
* 2985 5
s 2986
= 842 2987
imp 2988 89
all 2989
imp 2990 89
* 1 2987
+ 2992 512
= 17 2993
imp 2994 89
all 2995
imp 2996 89
imp 2997 89
imp 2991 2998
imp 2999 89
imp 3000 89
imp 2984 3001
imp 3002 89
imp 3003 89
imp 774 3004
imp 3005 89
imp 3006 89
all 3007
imp 3008 89
imp 3009 89
all 3010
imp 3011 89
= 842 512
imp 3013 89
all 3014
imp 3015 89
imp 3016 896
+ 512 1
= 3018 512
imp 3019 89
all 3020
imp 3021 89
+ 723 112
= 3023 723
= 914 1564
imp 3025 89
all 3026
imp 3027 89
+ 1569 364
= 17 3029
imp 3030 89
all 3031
imp 3032 89
imp 3033 89
imp 3028 3034
imp 3035 89
imp 3036 89
imp 1561 3037
imp 3038 89
imp 3039 89
imp 774 3040
imp 3041 89
imp 3042 89
all 3043
imp 3044 89
imp 3045 89
all 3046
imp 3047 89
= 562 1564
imp 3049 89
all 3050
imp 3051 89
+ 1569 127
= 17 3053
imp 3054 89
all 3055
imp 3056 89
imp 3057 89
imp 3052 3058
imp 3059 89
imp 3060 89
imp 1561 3061
imp 3062 89
imp 3063 89
imp 774 3064
imp 3065 89
imp 3066 89
all 3067
imp 3068 89
imp 3069 89
all 3070
imp 3071 89
imp 3072 1006
imp 3073 89
imp 3074 89
imp 3048 3075
imp 3076 89
imp 3077 89
imp 3024 3078
imp 3079 89
imp 3080 89
all 3081
imp 3082 89
imp 3083 89
all 3084
imp 3085 89
imp 3086 89
all 3087
imp 3088 89
imp 3089 89
all 3090
imp 3091 89
imp 3022 3092
imp 3093 89
imp 3017 3094
imp 3095 89
* 841 1178
s 3097
= 7 3098
imp 3099 89
all 3100
imp 3101 89
* 1 3098
+ 3103 5
= 1942 3104
imp 3105 89
all 3106
imp 3107 89
imp 3108 89
imp 3102 3109
imp 3110 89
= 512 82
imp 3112 89
imp 3111 3113
imp 3114 89
imp 3115 89
imp 3096 3116
imp 3117 89
imp 3118 89
imp 891 3119
imp 3120 89
imp 3121 89
imp 3012 3122
imp 3123 89
imp 3124 89
imp 2429 3125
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
imp 3136 89
all 3137
imp 3138 89
imp 3139 89
all 3140
imp 3141 89
= 1 17
refl 5
law 3144
subst 3143 5 519 1550 3145
= 169 2496
imp 3147 89
all 3148
imp 3149 89
imp 3150 799
all 3151
all 3152
s 2225
* 3154 5
s 3155
= 842 3156
imp 3157 89
all 3158
imp 3159 89
* 1 3156
+ 3161 512
= 17 3162
imp 3163 89
all 3164
imp 3165 89
imp 3166 89
imp 3160 3167
imp 3168 89
imp 3169 89
imp 3153 3170
imp 3171 89
imp 3172 89
imp 774 3173
imp 3174 89
imp 3175 89
all 3176
imp 3177 89
imp 3178 89
all 3179
imp 3180 89
+ 1187 1
= 3182 1186
imp 3183 89
all 3184
imp 3185 89
imp 3186 896
+ 1186 1
= 3188 1186
imp 3189 89
all 3190
imp 3191 89
+ 1942 112
= 3193 1942
v n22
= 169 3195
imp 3196 89
all 3197
imp 3198 89
imp 3199 799
all 3200
all 3201
s 2488
* 3203 5
s 3204
= 914 3205
imp 3206 89
all 3207
imp 3208 89
* 1 3205
+ 3210 364
= 17 3211
imp 3212 89
all 3213
imp 3214 89
imp 3215 89
imp 3209 3216
imp 3217 89
imp 3218 89
imp 3202 3219
imp 3220 89
imp 3221 89
imp 774 3222
imp 3223 89
imp 3224 89
all 3225
imp 3226 89
imp 3227 89
all 3228
imp 3229 89
= 562 3205
imp 3231 89
all 3232
imp 3233 89
+ 3210 127
= 17 3235
imp 3236 89
all 3237
imp 3238 89
imp 3239 89
imp 3234 3240
imp 3241 89
imp 3242 89
imp 3202 3243
imp 3244 89
imp 3245 89
imp 774 3246
imp 3247 89
imp 3248 89
all 3249
imp 3250 89
imp 3251 89
all 3252
imp 3253 89
imp 3254 1006
imp 3255 89
imp 3256 89
imp 3230 3257
imp 3258 89
imp 3259 89
imp 3194 3260
imp 3261 89
imp 3262 89
all 3263
imp 3264 89
imp 3265 89
all 3266
imp 3267 89
imp 3268 89
all 3269
imp 3270 89
imp 3271 89
all 3272
imp 3273 89
imp 3192 3274
imp 3275 89
imp 3187 3276
imp 3277 89
* 1187 1178
s 3279
= 7 3280
imp 3281 89
all 3282
imp 3283 89
* 1 3280
+ 3285 5
= 1942 3286
imp 3287 89
all 3288
imp 3289 89
imp 3290 89
imp 3284 3291
imp 3292 89
imp 3293 1047
imp 3294 89
imp 3295 89
imp 3278 3296
imp 3297 89
imp 3298 89
imp 891 3299
imp 3300 89
imp 3301 89
imp 3181 3302
imp 3303 89
imp 3304 89
imp 2429 3305
imp 3306 89
imp 3307 89
all 3308
imp 3309 89
imp 3310 89
all 3311
imp 3312 89
imp 3313 89
all 3314
imp 3315 89
imp 3316 89
all 3317
imp 3318 89
imp 3319 89
all 3320
imp 3321 89
* 1166 112
s 3323
= 7 3324
imp 3325 89
all 3326
imp 3327 89
* 1 3324
+ 3329 5
= 127 3330
imp 3331 89
all 3332
imp 3333 89
imp 3334 89
imp 3328 3335
imp 3336 89
= 914 3324
imp 3338 89
all 3339
imp 3340 89
+ 3329 364
= 127 3342
imp 3343 89
all 3344
imp 3345 89
imp 3346 89
imp 3341 3347
imp 3348 89
* 843 127
s 3350
= 842 3351
imp 3352 89
all 3353
imp 3354 89
* 1 3351
+ 3356 512
= 364 3357
imp 3358 89
all 3359
imp 3360 89
imp 3361 89
imp 3355 3362
imp 3363 89
= 7 3351
imp 3365 89
all 3366
imp 3367 89
+ 3356 5
= 364 3369
imp 3370 89
all 3371
imp 3372 89
imp 3373 89
imp 3368 3374
imp 3375 89
= 364 1
imp 3376 3377
imp 3364 3378
* 1278 364
s 3380
= 169 3381
imp 3382 89
all 3383
imp 3384 89
* 1 3381
+ 3386 17
= 512 3387
imp 3388 89
all 3389
imp 3390 89
imp 3391 89
imp 3385 3392
imp 3393 89
= 7 3381
imp 3395 89
all 3396
imp 3397 89
+ 3386 5
= 512 3399
imp 3400 89
all 3401
imp 3402 89
imp 3403 89
imp 3398 3404
imp 3405 89
imp 3406 104
imp 3394 3407
all 3408
* 283 512
s 3410
= 169 3411
imp 3412 89
all 3413
imp 3414 89
* 1 3411
+ 3416 17
= 519 3417
imp 3418 89
all 3419
imp 3420 89
imp 3421 89
imp 3415 3422
imp 3423 89
= 7 3411
imp 3425 89
all 3426
imp 3427 89
+ 3416 5
= 519 3429
imp 3430 89
all 3431
imp 3432 89
imp 3433 89
imp 3428 3434
imp 3435 89
imp 3436 104
imp 3424 3437
all 3438
all 3439
= 690 462
imp 3441 89
all 3442
imp 3443 89
imp 3444 89
imp 460 3445
imp 3446 89
= 690 617
imp 3448 89
all 3449
imp 3450 89
imp 3451 89
imp 616 3452
imp 3453 89
imp 3454 104
imp 3447 3455
all 3456
all 3457
all 3458
spec 630 112 1550
spec 3459 17 3460
spec 3440 519 3461
spec 3409 127 3462
spec 3379 1 3463
mp 3349 3464 1550
= 169 425
imp 3466 89
all 3467
imp 3468 89
* 1 425
+ 3470 17
= 364 3471
imp 3472 89
all 3473
imp 3474 89
imp 3475 89
imp 3469 3476
imp 3477 89
subst 3478 5 519 1550 1550
mp 3337 3465 3479
subst 3322 127 1 3480 1550
subst 3142 519 5 3146 3481
mp 2296 1550 3482
intro 3483
mp 2595 2981 3484
intro 3485
dne 3486
intro 3487
intro 3488
gen 3489
gen 3490
mp 2300 2593 3491
intro 3492
mp 2591 2592 3493
intro 3494
intro 3495
mp 2310 1550 1550
intro 3497
intro 3498
mp 2312 1550 3499
intro 3500
dne 3501
mp 2310 3496 3502
intro 3503
mp 988 1550 1550
intro 3505
intro 3506
mp 2312 1550 3507
intro 3508
dne 3509
mp 988 3504 3510
intro 3511
mp 2313 3512 1550
mp 2577 1550 3513
intro 3514
gen 3515
mp 2315 1550 3516
intro 3517
dne 3518
mp 2483 1550 3519
intro 3520
gen 3521
mp 2318 2389 3522
intro 3523
dne 3524
mp 2306 1550 3525
intro 3526
gen 3527
mp 2197 2212 3528
intro 3529
dne 3530
mp 2031 1550 3531
intro 3532
gen 3533
mp 1156 1550 3534
intro 3535
dne 3536
mp 1937 1550 3537
intro 3538
gen 3539
mp 1159 1882 3540
intro 3541
dne 3542
intro 3543
intro 3544
gen 3545
mp 1731 1854 3546
gen 3547
gen 3548
gen 3549
mp 1165 1709 3550
intro 3551
imp 2614 89
all 3553
imp 732 89
all 3555
imp 3556 89
= 903 318
imp 3558 89
all 3559
imp 3560 89
imp 3561 89
imp 307 3562
imp 3563 89
imp 3564 89
all 3565
imp 3566 89
all 3567
spec 335 512 1550
spec 3568 364 3569
spec 3557 5 3570
= 169 2601
imp 3572 89
all 3573
imp 3574 89
+ 2606 17
= 690 3576
imp 3577 89
all 3578
imp 3579 89
imp 3580 89
imp 3575 3581
imp 3582 89
* 561 690
s 3584
= 7 3585
imp 3586 89
all 3587
imp 3588 89
* 1 3585
+ 3590 5
= 723 3591
imp 3592 89
all 3593
imp 3594 89
imp 3595 89
imp 3589 3596
imp 3597 89
= 169 384
imp 3599 89
all 3600
imp 3601 89
* 1 384
+ 3603 17
= 512 3604
imp 3605 89
all 3606
imp 3607 89
imp 3608 89
imp 3602 3609
imp 3610 89
= 7 384
imp 3612 89
all 3613
imp 3614 89
+ 3603 5
= 512 3616
imp 3617 89
all 3618
imp 3619 89
imp 3620 89
imp 3615 3621
imp 3622 89
* 561 512
s 3624
= 169 3625
imp 3626 89
all 3627
imp 3628 89
* 1 3625
+ 3630 17
= 519 3631
imp 3632 89
all 3633
imp 3634 89
imp 3635 89
imp 3629 3636
imp 3637 89
= 7 3625
imp 3639 89
all 3640
imp 3641 89
+ 3630 5
= 519 3643
imp 3644 89
all 3645
imp 3646 89
imp 3647 89
imp 3642 3648
imp 3649 89
imp 3650 104
imp 3638 3651
* 563 519
s 3653
= 169 3654
imp 3655 89
all 3656
imp 3657 89
* 1 3654
+ 3659 17
= 690 3660
imp 3661 89
all 3662
imp 3663 89
imp 3664 89
imp 3658 3665
imp 3666 89
= 7 3654
imp 3668 89
all 3669
imp 3670 89
+ 3659 5
= 690 3672
imp 3673 89
all 3674
imp 3675 89
imp 3676 89
imp 3671 3677
imp 3678 89
imp 3679 104
imp 3667 3680
all 3681
* 283 690
s 3683
= 169 3684
imp 3685 89
all 3686
imp 3687 89
* 1 3684
+ 3689 17
= 723 3690
imp 3691 89
all 3692
imp 3693 89
imp 3694 89
imp 3688 3695
imp 3696 89
= 7 3684
imp 3698 89
all 3699
imp 3700 89
+ 3689 5
= 723 3702
imp 3703 89
all 3704
imp 3705 89
imp 3706 89
imp 3701 3707
imp 3708 89
imp 3709 104
imp 3697 3710
all 3711
all 3712
= 903 462
imp 3714 89
all 3715
imp 3716 89
imp 3717 89
imp 460 3718
imp 3719 89
= 903 617
imp 3721 89
all 3722
imp 3723 89
imp 3724 89
imp 616 3725
imp 3726 89
imp 3727 104
imp 3720 3728
all 3729
all 3730
all 3731
spec 630 364 1550
spec 3732 127 3733
spec 3713 17 3734
spec 3682 1 3735
spec 3652 5 3736
= 665 127
imp 3738 89
all 3739
imp 3740 89
= 562 364
imp 3742 89
all 3743
imp 3744 89
imp 3598 3650
imp 3745 3746
imp 2801 699
imp 683 3748
all 3749
spec 3750 17 1550
spec 3747 1 3751
mp 3741 3752 1550
mp 2614 3753 1550
mp 3623 3737 3754
mp 3611 3755 1550
subst 3598 1 5 3756 1550
mp 3583 1550 3757
intro 3758
gen 3759
mp 3554 3571 3760
intro 3761
dne 3762
intro 3763
intro 3764
intro 3765
gen 3766
gen 3767
gen 3768
gen 3769
gen 3770
gen 3771
gen 3772
mp 757 3552 3773
intro 3774
imp 363 268
imp 229 3776
all 3777
+ 364 17
+ 3779 1
= 3780 5
imp 3781 89
all 3782
imp 3783 89
imp 3784 89
imp 3778 3785
imp 3786 89
imp 3787 89
imp 229 3788
imp 3789 89
imp 3790 89
all 3791
+ 512 112
+ 3793 1
= 3794 5
imp 3795 89
all 3796
imp 3797 89
imp 3798 89
imp 271 3799
imp 3800 89
imp 3801 89
imp 229 3802
imp 3803 89
imp 3804 89
all 3805
imp 3806 89
spec 281 113 1550
spec 3807 5 3808
* 563 5
s 3810
= 562 3811
imp 3812 89
all 3813
imp 3814 89
* 1 3811
+ 3816 127
= 17 3817
imp 3818 89
all 3819
imp 3820 89
imp 3821 89
imp 3815 3822
imp 3823 89
= 169 519
imp 3825 89
all 3826
imp 3827 89
imp 3828 2350
all 3829
all 3830
imp 3831 89
imp 3824 3832
imp 3833 89
imp 3834 89
all 3835
imp 3836 89
imp 3837 89
all 3838
imp 3839 89
imp 699 650
imp 683 3841
all 3842
all 3843
imp 3844 89
all 3845
+ 364 1
= 3847 5
imp 3848 89
all 3849
imp 3850 89
= 8 364
imp 3852 89
all 3853
imp 3854 89
imp 3855 268
imp 229 3856
all 3857
= 3018 5
imp 3859 89
all 3860
imp 3861 89
imp 732 650
imp 3828 3863
all 3864
all 3865
imp 3866 89
all 3867
imp 3868 89
imp 3862 3869
imp 3858 3870
imp 229 3871
= 898 5
imp 3873 89
all 3874
imp 3875 89
imp 2801 650
imp 511 3877
all 3878
all 3879
imp 3880 89
all 3881
imp 3882 89
imp 3876 3883
imp 271 3884
imp 229 3885
all 3886
= 2655 5
imp 3888 89
all 3889
imp 3890 89
= 805 521
imp 3892 89
all 3893
imp 3894 89
imp 3895 89
imp 518 3896
imp 3897 89
imp 3898 650
imp 511 3899
all 3900
all 3901
imp 3902 89
all 3903
imp 3904 89
imp 3891 3905
imp 271 3906
imp 229 3907
all 3908
all 3909
spec 663 127 1550
spec 3910 112 3911
spec 3887 17 3912
spec 3872 1 3913
mp 229 3914 1550
mp 3778 3915 1550
= 3847 3779
imp 3917 89
all 3918
imp 3919 89
= 3018 3793
imp 3921 89
all 3922
imp 3923 89
imp 3798 3862
imp 3924 3925
= 898 17
imp 3927 89
all 3928
imp 3929 89
imp 108 3876
imp 3930 3931
all 3932
+ 127 5
spec 125 127 1550
spec 3933 3934 3935
spec 3926 1 3936
= 3934 3934
spec 3918 5 1550
refl 3934
law 3940
mp 3938 3939 3941
intro 3942
mp 3920 3937 3943
mp 3784 3944 1550
mp 3851 3916 3945
= 914 975
imp 3947 89
all 3948
imp 3949 89
+ 980 364
= 17 3951
imp 3952 89
all 3953
imp 3954 89
imp 3955 89
imp 3950 3956
imp 3957 89
imp 2801 325
imp 970 3959
all 3960
all 3961
imp 3962 89
imp 3958 3963
imp 3964 89
imp 3965 89
all 3966
imp 3967 89
imp 3968 89
all 3969
imp 3970 89
* 563 112
s 3972
= 562 3973
imp 3974 89
all 3975
imp 3976 89
* 1 3973
+ 3978 127
= 5 3979
imp 3980 89
all 3981
imp 3982 89
imp 3983 89
imp 3977 3984
imp 3985 89
= 127 2771
imp 3987 89
all 3988
imp 3989 89
imp 3990 89
imp 2769 3991
imp 3992 89
= 112 2771
imp 3994 89
all 3995
imp 3996 89
imp 3997 89
imp 2769 3998
imp 3999 89
imp 3993 4000
imp 3828 4001
all 4002
all 4003
imp 4004 89
imp 3986 4005
imp 4006 89
imp 4007 89
all 4008
imp 3855 416
imp 229 4010
all 4011
= 8 512
imp 4013 89
all 4014
imp 4015 89
imp 4016 497
imp 229 4017
all 4018
* 841 127
s 4020
= 169 4021
imp 4022 89
all 4023
imp 4024 89
* 1 4021
+ 4026 17
= 5 4027
imp 4028 89
all 4029
imp 4030 89
imp 4031 89
imp 4025 4032
imp 4033 89
= 364 521
imp 4035 89
all 4036
imp 4037 89
imp 4038 89
imp 518 4039
imp 4040 89
imp 4041 535
imp 970 4042
all 4043
all 4044
imp 4045 89
imp 4034 4046
imp 4047 89
imp 4048 89
all 4049
imp 4050 89
imp 264 4051
imp 4019 4052
imp 493 4053
imp 264 368
imp 229 4055
all 4056
= 5 3604
imp 4058 89
all 4059
imp 4060 89
imp 4061 89
imp 3602 4062
imp 4063 89
= 512 692
imp 4065 89
all 4066
imp 4067 89
imp 4068 89
imp 689 4069
imp 4070 89
= 112 692
imp 4072 89
all 4073
imp 4074 89
imp 4075 89
imp 689 4076
imp 4077 89
imp 4071 4078
imp 511 4079
all 4080
all 4081
imp 4082 89
imp 4064 4083
imp 4084 89
imp 4085 89
all 4086
imp 4087 89
imp 363 4088
imp 4057 4089
imp 359 4090
all 4091
spec 551 1 1550
spec 550 5 4093
spec 4092 112 4094
spec 4054 17 4095
mp 225 4096 1550
mp 4012 4097 1550
= 3794 17
imp 4099 89
all 4100
imp 4101 89
= 113 3793
imp 4103 89
all 4104
imp 4105 89
+ 519 127
= 128 4107
imp 4108 89
all 4109
imp 4110 89
+ 4107 1
= 4112 5
imp 4113 89
all 4114
imp 4115 89
imp 4116 635
imp 4111 4117
= 3847 17
imp 4119 89
all 4120
imp 4121 89
imp 108 3851
imp 4122 4123
all 4124
spec 125 17 1550
spec 4125 3779 4126
spec 4118 5 4127
+ 17 364
= 4129 3779
spec 4104 364 1550
+ 1 112
= 113 4132
spec 15 17 1550
spec 4133 364 4134
mp 4130 4131 4135
intro 4136
mp 4106 4128 4137
mp 4102 4138 1550
mp 117 4098 4139
= 842 2320
imp 4141 89
all 4142
imp 4143 89
+ 2325 512
= 17 4145
imp 4146 89
all 4147
imp 4148 89
imp 4149 89
imp 4144 4150
imp 4151 89
imp 2823 325
imp 2337 4153
all 4154
all 4155
imp 4156 89
imp 4152 4157
imp 4158 89
imp 4159 89
all 4160
imp 4161 89
imp 4162 89
all 4163
imp 4164 89
spec 4163 1 1550
imp 732 4000
imp 3828 4167
all 4168
all 4169
imp 4170 89
imp 3986 4171
imp 4172 89
spec 3966 17 1550
mp 3986 1550 1550
= 665 690
imp 4176 89
all 4177
imp 4178 89
= 364 3429
imp 4180 89
all 4181
imp 4182 89
imp 4183 89
imp 3428 4184
imp 4185 89
= 127 3429
imp 4187 89
all 4188
imp 4189 89
imp 4190 89
imp 3428 4191
imp 4192 89
imp 4186 4193
imp 4179 4194
= 364 692
imp 4196 89
all 4197
imp 4198 89
imp 4199 89
imp 689 4200
imp 4201 89
imp 4071 4202
imp 2337 4203
all 4204
spec 4205 5 1550
spec 4195 1 4206
mp 3828 4207 1550
* 283 723
s 4209
= 7 4210
imp 4211 89
all 4212
imp 4213 89
* 1 4210
+ 4215 5
= 903 4216
imp 4217 89
all 4218
imp 4219 89
imp 4220 89
imp 4214 4221
imp 4222 89
imp 4223 4186
imp 4179 4224
imp 2823 4071
imp 2337 4226
all 4227
spec 4228 5 1550
spec 4225 1 4229
mp 3828 4230 1550
mp 732 4231 1550
mp 3993 4208 4232
intro 4233
intro 4234
gen 4235
gen 4236
mp 4170 4175 4237
intro 4238
mp 4173 4174 4239
intro 4240
mp 3968 4166 4241
intro 4242
intro 4243
mp 4004 1550 1550
intro 4245
intro 4246
mp 4006 1550 4247
intro 4248
dne 4249
mp 4004 4244 4250
intro 4251
intro 4175
intro 4253
mp 4006 1550 4254
intro 4255
dne 4256
mp 3986 4252 4257
intro 4258
mp 4007 4259 1550
mp 4165 1550 4260
intro 4261
gen 4262
mp 4009 4140 4263
intro 4264
dne 4265
mp 3971 1550 4266
intro 4267
gen 4268
mp 3846 3946 4269
intro 4270
dne 4271
intro 4272
mp 3784 1550 1550
intro 4274
intro 4275
mp 3786 1550 4276
intro 4277
dne 4278
mp 3784 4273 4279
intro 4280
mp 3778 1550 1550
intro 4282
intro 4283
mp 3786 1550 4284
intro 4285
dne 4286
mp 3778 4281 4287
intro 4288
mp 3787 1550 1550
intro 4290
intro 4291
mp 3789 1550 4292
intro 4293
dne 4294
mp 3787 4289 4295
intro 4296
mp 229 1550 1550
intro 4298
intro 4299
mp 3789 1550 4300
intro 4301
dne 4302
mp 229 4297 4303
intro 4304
mp 3790 4305 1550
mp 3840 1550 4306
intro 4307
gen 4308
mp 3792 3809 4309
intro 4310
dne 4311
gen 4312
gen 4313
gen 4314
gen 4315
mp 716 3775 4316
intro 4317
= 169 127
imp 4319 89
all 4320
imp 4321 89
imp 699 4000
imp 4322 4323
all 4324
all 4325
imp 4326 89
all 4327
imp 4328 89
imp 264 4329
all 4330
= 25 17
imp 4332 89
all 4333
imp 4334 89
spec 4330 5 1550
spec 92 5 1550
mp 4335 4336 4337
intro 4338
= 169 561
imp 4340 89
all 4341
imp 4342 89
imp 4343 4323
all 4344
all 4345
imp 4346 89
all 4347
imp 4348 89
imp 423 4349
imp 4330 4350
all 4351
imp 1741 651
all 4353
all 4354
imp 4355 89
all 4356
imp 4357 89
imp 1814 4358
ind 4330
imp 2778 1777
imp 1741 4361
all 4362
all 4363
spec 4356 0 1550
mp 4364 4365 1848
intro 4366
intro 4367
mp 4359 4360 4368
mp 264 1550 1550
imp 732 535
imp 1719 4371
all 4372
all 4373
imp 4374 89
all 4375
imp 4376 89
imp 3436 89
all 4378
imp 699 89
all 4380
imp 4381 89
= 723 318
imp 4383 89
all 4384
imp 4385 89
imp 4386 89
imp 307 4387
imp 4388 89
imp 4389 89
all 4390
imp 4391 89
all 4392
spec 335 364 1550
spec 4393 127 4394
spec 4382 5 4395
imp 2801 4078
imp 1886 4397
all 4398
all 4399
imp 4400 89
all 4401
imp 4402 89
* 561 364
s 4404
= 169 4405
imp 4406 89
all 4407
imp 4408 89
* 1 4405
+ 4410 17
= 5 4411
imp 4412 89
all 4413
imp 4414 89
imp 4415 89
imp 4409 4416
imp 4417 89
imp 4202 4078
imp 683 4419
all 4420
all 4421
imp 4422 89
imp 4418 4423
imp 4424 89
imp 4425 89
all 4426
= 216 364
imp 4428 89
all 4429
imp 4430 89
= 59 512
imp 4432 89
all 4433
imp 4434 89
imp 3855 4435
imp 229 4436
all 4437
* 563 512
s 4439
= 169 4440
imp 4441 89
all 4442
imp 4443 89
* 1 4440
+ 4445 17
= 5 4446
imp 4447 89
all 4448
imp 4449 89
imp 4450 89
imp 4444 4451
imp 4452 89
= 512 725
imp 4454 89
all 4455
imp 4456 89
imp 4457 89
imp 722 4458
imp 4459 89
= 112 725
imp 4461 89
all 4462
imp 4463 89
imp 4464 89
imp 722 4465
imp 4466 89
imp 4460 4467
imp 3828 4468
all 4469
all 4470
imp 4471 89
imp 4453 4472
imp 4473 89
imp 4474 89
all 4475
imp 4476 89
imp 3855 4477
imp 4438 4478
imp 4431 4479
= 216 512
imp 4481 89
all 4482
imp 4483 89
= 59 519
imp 4485 89
all 4486
imp 4487 89
imp 264 4488
imp 229 4489
all 4490
= 5 3576
imp 4492 89
all 4493
imp 4494 89
imp 4495 89
imp 3575 4496
imp 4497 89
= 519 2794
imp 4499 89
all 4500
imp 4501 89
imp 4502 89
imp 2792 4503
imp 4504 89
= 112 2794
imp 4506 89
all 4507
imp 4508 89
imp 4509 89
imp 2792 4510
imp 4511 89
imp 4505 4512
imp 511 4513
all 4514
all 4515
imp 4516 89
imp 4498 4517
imp 4518 89
imp 4519 89
all 4520
imp 4521 89
imp 4016 4522
imp 4491 4523
imp 4484 4524
all 4525
= 690 521
imp 4527 89
all 4528
imp 4529 89
imp 4530 89
imp 518 4531
imp 4532 89
imp 4533 535
imp 511 4534
all 4535
all 4536
imp 4537 89
imp 507 4538
imp 4539 89
imp 4540 89
all 4541
imp 4542 89
imp 264 4543
imp 500 4544
imp 493 4545
all 4546
all 4547
spec 551 5 1550
spec 4548 112 4549
spec 4526 17 4550
spec 4480 1 4551
mp 359 4552 1550
= 8 519
imp 4554 89
all 4555
imp 4556 89
imp 4557 4435
imp 229 4558
spec 4559 1 1550
mp 229 4560 1550
= 128 512
imp 4562 89
all 4563
imp 4564 89
= 25 364
imp 4566 89
all 4567
imp 4568 89
imp 3851 108
imp 4569 4570
spec 125 1 1550
spec 124 112 4572
spec 4571 364 4573
mp 363 4574 1550
mp 4565 4575 1550
mp 4016 4561 4576
intro 4577
intro 4578
gen 4579
mp 371 4553 4580
= 898 127
imp 4582 89
all 4583
imp 4584 89
imp 3891 108
imp 2962 4586
spec 124 512 4572
spec 4587 112 4588
* 561 519
s 4590
= 7 4591
imp 4592 89
all 4593
imp 4594 89
* 1 4591
+ 4596 5
= 690 4597
imp 4598 89
all 4599
imp 4600 89
imp 4601 89
imp 4595 4602
imp 4603 89
= 8 690
imp 4605 89
all 4606
imp 4607 89
imp 4604 4608
= 8 723
imp 4610 89
all 4611
imp 4612 89
imp 732 4613
all 4614
= 8 903
imp 4616 89
all 4617
imp 4618 89
imp 3564 4619
all 4620
all 4621
spec 556 512 1550
spec 4622 364 4623
spec 4615 17 4624
spec 4609 1 4625
mp 3436 4626 1550
mp 4557 4589 4627
mp 4585 4628 1550
mp 363 4581 4629
imp 2823 4467
imp 1941 4631
all 4632
all 4633
imp 4634 89
all 4635
imp 4636 89
spec 4635 1 1550
= 5 364
imp 4639 89
= 665 519
imp 4641 89
all 4642
imp 4643 89
= 512 3702
imp 4645 89
all 4646
imp 4647 89
imp 4648 89
imp 3701 4649
imp 4650 89
= 127 3702
imp 4652 89
all 4653
imp 4654 89
imp 4655 89
imp 3701 4656
imp 4657 89
imp 4651 4658
imp 4644 4659
= 364 2794
imp 4661 89
all 4662
imp 4663 89
imp 4664 89
imp 2792 4665
imp 4666 89
imp 4505 4667
imp 970 4668
all 4669
spec 4670 5 1550
spec 4660 1 4671
mp 683 4672 1550
* 283 903
s 4674
= 7 4675
imp 4676 89
all 4677
imp 4678 89
* 1 4675
+ 4680 5
= 805 4681
imp 4682 89
all 4683
imp 4684 89
imp 4685 89
imp 4679 4686
imp 4687 89
imp 4688 4651
imp 4644 4689
imp 2846 4505
imp 970 4691
all 4692
spec 4693 5 1550
spec 4690 1 4694
mp 683 4695 1550
mp 2801 4696 1550
mp 4202 4673 4697
intro 4698
= 25 512
imp 4700 89
all 4701
imp 4702 89
spec 2966 364 2967
spec 2973 364 2974
mp 1886 4705 1550
mp 4703 4704 4706
mp 4640 4707 1550
mp 683 4699 4708
mp 4078 1550 4709
intro 4710
* 6 690
s 4712
= 169 4713
imp 4714 89
all 4715
imp 4716 89
* 1 4713
+ 4718 17
= 127 4719
imp 4720 89
all 4721
imp 4722 89
imp 4723 89
imp 4717 4724
imp 4725 89
subst 3143 5 364 1550 3145
* 841 723
s 4728
= 7 4729
imp 4730 89
all 4731
imp 4732 89
* 1 4729
+ 4734 5
= 903 4735
imp 4736 89
all 4737
imp 4738 89
imp 4739 89
imp 4733 4740
imp 4741 89
* 803 690
s 4743
= 7 4744
imp 4745 89
all 4746
imp 4747 89
* 1 4744
+ 4749 5
= 127 4750
imp 4751 89
all 4752
imp 4753 89
imp 4754 89
imp 4748 4755
imp 4756 89
= 562 4729
imp 4758 89
all 4759
imp 4760 89
+ 4734 127
= 903 4762
imp 4763 89
all 4764
imp 4765 89
imp 4766 89
imp 4761 4767
imp 4768 89
= 914 1032
imp 4770 89
all 4771
imp 4772 89
+ 1037 364
= 805 4774
imp 4775 89
all 4776
imp 4777 89
imp 4778 89
imp 4773 4779
imp 4780 89
= 127 1
imp 1045 4782
imp 4781 4783
* 1166 805
s 4785
= 169 4786
imp 4787 89
all 4788
imp 4789 89
* 1 4786
+ 4791 17
= 1106 4792
imp 4793 89
all 4794
imp 4795 89
imp 4796 89
imp 4790 4797
imp 4798 89
= 7 4786
imp 4800 89
all 4801
imp 4802 89
+ 4791 5
= 1106 4804
imp 4805 89
all 4806
imp 4807 89
imp 4808 89
imp 4803 4809
imp 4810 89
imp 4811 104
imp 4799 4812
all 4813
* 283 1106
s 4815
= 169 4816
imp 4817 89
all 4818
imp 4819 89
* 1 4816
+ 4821 17
= 775 4822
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
= 775 4834
imp 4835 89
all 4836
imp 4837 89
imp 4838 89
imp 4833 4839
imp 4840 89
imp 4841 104
imp 4829 4842
all 4843
all 4844
= 1186 462
imp 4846 89
all 4847
imp 4848 89
imp 4849 89
imp 460 4850
imp 4851 89
= 1186 617
imp 4853 89
all 4854
imp 4855 89
imp 4856 89
imp 616 4857
imp 4858 89
imp 4859 104
imp 4852 4860
all 4861
all 4862
all 4863
spec 630 723 1550
spec 4864 690 4865
spec 4845 364 4866
spec 4814 112 4867
spec 4784 1 4868
mp 4769 4869 1550
mp 4742 4870 1550
subst 4757 112 1 4871 1550
intro 4872
* 6 903
s 4874
= 169 4875
imp 4876 89
all 4877
imp 4878 89
* 1 4875
+ 4880 17
= 805 4881
imp 4882 89
all 4883
imp 4884 89
imp 4885 89
imp 4879 4886
imp 4887 89
= 1 512
refl 364
law 4890
subst 4889 364 5 4727 4891
subst 4888 5 364 4892 1550
mp 4742 4873 4893
subst 4726 364 5 4727 4894
mp 4078 1550 4895
intro 4896
mp 4640 4711 4897
intro 4898
dne 4899
intro 4900
intro 4901
gen 4902
gen 4903
mp 4400 4638 4904
intro 4905
intro 4906
mp 4422 1550 1550
intro 4908
intro 4909
mp 4424 1550 4910
intro 4911
dne 4912
mp 4422 4907 4913
intro 4914
mp 4418 1550 1550
intro 4916
intro 4917
mp 4424 1550 4918
intro 4919
dne 4920
mp 4418 4915 4921
intro 4922
mp 4425 4923 1550
mp 4637 1550 4924
intro 4925
gen 4926
mp 4427 4630 4927
intro 4928
dne 4929
mp 4403 1550 4930
intro 4931
gen 4932
mp 4379 4396 4933
intro 4934
dne 4935
mp 4377 1550 4936
intro 4937
gen 4938
mp 4328 4370 4939
intro 4940
dne 4941
intro 4942
imp 186 108
imp 1863 4944
spec 124 193 4572
spec 4945 17 4946
spec 102 1 1550
mp 102 4947 4948
mp 423 4949 1550
mp 264 4943 4950
intro 4951
intro 4952
gen 4953
mp 4352 4369 4954
mp 4331 4339 4955
intro 4956
intro 4957
intro 4958
gen 4959
gen 4960
gen 4961
gen 4962
mp 664 4318 4963
intro 4964
+ 470 5
= 4966 364
imp 4967 89
all 4968
imp 4969 89
imp 4970 89
imp 616 4971
imp 4972 89
+ 470 17
= 4974 364
imp 4975 89
all 4976
imp 4977 89
imp 4978 89
imp 460 4979
imp 4980 89
= 665 4405
imp 4982 89
all 4983
imp 4984 89
* 4405 1
+ 4986 112
= 4987 512
imp 4988 89
all 4989
imp 4990 89
imp 4991 89
imp 4985 4992
imp 4993 89
= 7 4405
imp 4995 89
all 4996
imp 4997 89
+ 4986 5
= 4999 512
imp 5000 89
all 5001
imp 5002 89
imp 5003 89
imp 4998 5004
imp 5005 89
imp 5006 2963
imp 4994 5007
* 4440 1
+ 5009 17
= 5010 519
imp 5011 89
all 5012
imp 5013 89
imp 5014 89
imp 4444 5015
imp 5016 89
= 7 4440
imp 5018 89
all 5019
imp 5020 89
+ 5009 5
= 5022 519
imp 5023 89
all 5024
imp 5025 89
imp 5026 89
imp 5021 5027
imp 5028 89
imp 5029 104
imp 5017 5030
all 5031
= 587 690
imp 5033 89
all 5034
imp 5035 89
imp 5036 89
imp 586 5037
imp 5038 89
= 289 690
imp 5040 89
all 5041
imp 5042 89
imp 5043 89
imp 287 5044
imp 5045 89
imp 5046 104
imp 5039 5047
all 5048
all 5049
spec 606 127 1550
spec 5050 302 5051
spec 5032 5 5052
spec 5008 1 5053
+ 4410 5
= 512 5055
imp 5056 89
all 5057
imp 5058 89
imp 5059 89
imp 4998 5060
imp 5061 89
imp 5062 5006
* 514 1
+ 5064 5
= 5065 519
imp 5066 89
all 5067
imp 5068 89
imp 5069 89
imp 518 5070
imp 5071 89
imp 528 5072
all 5073
= 690 318
imp 5075 89
all 5076
imp 5077 89
imp 5078 89
imp 307 5079
imp 5080 89
= 309 690
imp 5082 89
all 5083
imp 5084 89
imp 5085 89
imp 307 5086
imp 5087 89
imp 5081 5088
all 5089
all 5090
spec 611 127 1550
spec 5091 112 5092
spec 5074 17 5093
spec 5063 5 5094
mp 469 5095 1550
mp 4981 5054 5096
spec 5063 1 5094
mp 624 5098 1550
mp 4973 5097 5099
intro 5100
intro 5101
gen 5102
gen 5103
gen 5104
gen 5105
gen 5106
mp 631 4965 5107
intro 5108
mp 307 1550 1550
intro 5110
intro 5111
mp 324 1550 5112
intro 5113
dne 5114
mp 307 1550 5115
mp 322 1550 1550
intro 5117
intro 5118
mp 324 1550 5119
intro 5120
dne 5121
spec 4976 1 1550
* 428 5
+ 5124 17
= 5125 1
= 1 364
refl 127
law 5128
subst 5127 127 318 1550 5129
= 5125 42
= 470 461
spec 66 303 1550
spec 5132 1 5133
refl 309
law 5135
subst 5131 308 317 5134 5136
subst 5126 318 127 5130 5137
mp 310 5123 5138
intro 5139
mp 4978 1550 5140
intro 5141
gen 5142
mp 321 5122 5143
intro 5144
dne 5145
mp 313 5116 5146
intro 5147
intro 5148
gen 5149
gen 5150
gen 5151
gen 5152
mp 612 5109 5153
intro 5154
imp 573 89
all 5156
= 112 17
+ 568 17
= 569 5159
+ 1 127
= 5161 4132
= 127 112
imp 5162 5163
+ 1 364
= 5165 13
= 364 5
imp 5166 5167
all 5168
spec 46 112 1550
spec 5169 17 5170
spec 5164 568 5171
* 563 17
+ 5173 127
= 5174 1
= 512 1
* 563 1
+ 5177 112
+ 5173 112
= 5178 5179
= 1 5
imp 264 2963
imp 121 5182
spec 214 5 1550
spec 5183 1 5184
= 665 563
imp 5186 89
all 5187
imp 5188 89
= 562 841
imp 5190 89
all 5191
imp 5192 89
+ 3810 112
= 5194 512
+ 5177 127
= 5196 512
imp 5197 204
imp 5195 5198
imp 5193 5199
= 914 803
imp 5201 89
all 5202
imp 5203 89
+ 974 127
= 5205 519
* 841 1
+ 5207 364
= 5208 519
imp 5209 204
imp 5206 5210
imp 5204 5211
all 5212
= 842 1166
imp 5214 89
all 5215
imp 5216 89
+ 2319 364
= 5218 690
* 803 1
+ 5220 17
= 5221 690
imp 5222 204
imp 5219 5223
imp 5217 5224
all 5225
all 5226
= 562 843
imp 5228 89
all 5229
imp 5230 89
* 1166 5
+ 5232 112
= 5233 723
* 1166 1
+ 5235 17
= 5236 723
imp 5237 204
imp 5234 5238
imp 5231 5239
all 5240
all 5241
all 5242
= 569 903
= 572 903
imp 5245 204
imp 5244 5246
imp 567 5247
all 5248
all 5249
all 5250
all 5251
spec 581 364 1550
spec 5252 127 5253
spec 5243 17 5254
spec 5227 112 5255
spec 5213 1 5256
spec 5200 5 5257
mp 5189 5258 1550
mp 573 5259 1550
mp 570 5260 1550
mp 108 5185 5261
= 914 841
imp 5263 89
all 5264
imp 5265 89
= 5174 512
= 5178 512
imp 5268 264
imp 5267 5269
imp 5266 5270
= 842 803
imp 5272 89
all 5273
imp 5274 89
+ 974 364
= 5276 519
+ 5207 127
= 5278 519
imp 5279 204
imp 5277 5280
imp 5275 5281
all 5282
= 804 1166
imp 5284 89
all 5285
imp 5286 89
+ 2319 512
= 5288 690
imp 5289 5223
imp 5287 5290
all 5291
all 5292
spec 5243 112 5254
spec 5293 17 5294
spec 5283 5 5295
spec 5271 1 5296
mp 567 5297 1550
mp 570 5298 1550
mp 573 5299 1550
mp 204 5262 5300
subst 3143 5 1 5301 3145
refl 1
law 5303
subst 5181 1 5 5302 5304
refl 5159
law 5306
subst 5180 5 1 5305 5307
= 1 5194
refl 572
law 5310
subst 5309 572 364 1550 5311
subst 5176 572 5159 5308 5312
subst 5175 364 5159 5313 1550
mp 5160 5172 5314
mp 5158 1550 5315
intro 5316
gen 5317
mp 5157 1550 5318
intro 5319
dne 5320
mp 37 1550 5321
intro 5322
gen 5323
mp 590 1550 5324
intro 5325
dne 5326
intro 5327
mp 598 1550 1550
intro 5329
intro 5330
mp 600 1550 5331
intro 5332
dne 5333
mp 598 5328 5334
intro 5335
mp 287 1550 1550
intro 5337
intro 5338
mp 600 1550 5339
intro 5340
dne 5341
mp 287 5336 5342
intro 5343
mp 601 5344 1550
intro 5345
mp 591 1550 1550
intro 5347
intro 5348
mp 593 1550 5349
intro 5350
dne 5351
mp 591 5346 5352
intro 5353
mp 586 1550 1550
intro 5355
intro 5356
mp 593 1550 5357
intro 5358
dne 5359
mp 586 5354 5360
intro 5361
mp 594 5362 1550
intro 5363
intro 5364
gen 5365
gen 5366
gen 5367
gen 5368
mp 607 5155 5369
intro 5370
s 5174
+ 5372 1
= 5373 5174
imp 5374 89
all 5375
imp 5376 89
spec 181 569 1550
+ 5194 1
= 5379 5174
imp 5380 89
all 5381
imp 5382 89
= 5373 5194
imp 5384 89
all 5385
imp 5386 89
* 841 112
+ 5388 364
s 5389
+ 5390 1
* 841 17
+ 5392 127
= 5391 5393
imp 5394 89
all 5395
imp 5396 89
+ 5393 1
= 5398 5
imp 5399 89
all 5400
imp 5401 89
= 5391 5
imp 5403 89
all 5404
imp 5405 89
imp 5402 5406
imp 5397 5407
* 803 127
+ 5409 512
s 5410
+ 5411 1
= 5412 17
imp 5413 89
all 5414
imp 5415 89
= 5412 5
imp 5417 89
all 5418
imp 5419 89
imp 108 5420
imp 5416 5421
all 5422
s 569
spec 125 5424 1550
spec 5423 572 5425
spec 5408 569 5426
+ 5173 563
+ 5428 1
= 5429 5194
imp 5430 89
all 5431
imp 5432 89
= 5373 5428
imp 5434 89
all 5435
imp 5436 89
+ 5388 841
= 5391 5438
imp 5439 89
all 5440
imp 5441 89
+ 5438 1
= 5443 5
imp 5444 89
all 5445
imp 5446 89
imp 5447 5406
imp 5442 5448
+ 568 561
spec 5423 5450 5425
spec 5449 572 5451
+ 5173 561
+ 5453 1
= 5454 5428
imp 5455 89
all 5456
imp 5457 89
= 5373 5453
imp 5459 89
all 5460
imp 5461 89
+ 5388 563
= 5391 5463
imp 5464 89
all 5465
imp 5466 89
+ 5463 1
= 5468 5
imp 5469 89
all 5470
imp 5471 89
imp 5472 5406
imp 5467 5473
+ 568 283
spec 5423 5475 5425
spec 5474 5450 5476
= 5424 5475
= 5372 1
imp 5479 5406
spec 110 5424 1550
spec 5480 5475 5481
= 1 5453
addS 568 112
law 5484
refl 5475
law 5486
subst 5483 5475 5424 5485 5487
mp 5478 5482 5488
mp 5462 5477 5489
+ 5173 1
= 5491 5173
imp 5492 89
all 5493
imp 5494 89
+ 5388 1
= 5496 5388
imp 5497 89
all 5498
imp 5499 89
= 914 5
imp 5501 89
all 5502
imp 5503 89
+ 5388 5
= 5468 5505
imp 5506 89
all 5507
imp 5508 89
imp 5504 5509
imp 5500 5510
+ 5409 1
= 5512 5409
imp 5513 89
all 5514
imp 5515 89
+ 5409 17
+ 5517 1
+ 5409 5
= 5518 5519
imp 5520 89
all 5521
imp 5522 89
imp 108 5523
imp 5516 5524
all 5525
* 1166 364
+ 5527 1
= 5528 112
imp 5529 89
all 5530
imp 5531 89
+ 5527 17
+ 5533 1
= 5534 135
imp 5535 89
all 5536
imp 5537 89
imp 108 5538
imp 5532 5539
all 5540
all 5541
spec 144 568 1550
spec 5542 568 5543
spec 5526 283 5544
spec 5511 561 5545
spec 92 568 1550
mp 5495 5546 5547
mp 567 5548 1550
mp 5458 5490 5549
mp 5437 5452 5550
+ 3810 1
= 5552 5194
imp 5553 89
all 5554
imp 5555 89
= 5429 3810
imp 5557 89
all 5558
imp 5559 89
= 5443 5392
imp 5561 89
all 5562
imp 5563 89
+ 5392 1
= 5565 5
imp 5566 89
all 5567
imp 5568 89
imp 5569 5447
imp 5564 5570
+ 5409 803
+ 5572 1
= 5573 17
imp 5574 89
all 5575
imp 5576 89
= 5573 5
imp 5578 89
all 5579
imp 5580 89
imp 108 5581
imp 5577 5582
all 5583
spec 125 5450 1550
spec 5584 571 5585
spec 5571 572 5586
* 563 168
+ 5588 1
= 5589 3810
imp 5590 89
all 5591
imp 5592 89
= 5429 5588
imp 5594 89
all 5595
imp 5596 89
* 841 283
= 5443 5598
imp 5599 89
all 5600
imp 5601 89
+ 5598 1
= 5603 5
imp 5604 89
all 5605
imp 5606 89
imp 5607 5447
imp 5602 5608
* 561 6
spec 5584 5610 5585
spec 5609 571 5611
= 5450 5610
= 5428 1
imp 5614 5447
spec 110 5450 1550
spec 5615 5610 5616
= 1 5588
mulS 561 5
law 5619
refl 5610
law 5621
subst 5618 5610 5450 5620 5622
mp 5613 5617 5623
mp 5597 5612 5624
= 914 563
imp 5626 89
all 5627
imp 5628 89
= 842 841
imp 5630 89
all 5631
imp 5632 89
= 5603 974
imp 5634 89
all 5635
imp 5636 89
imp 1822 5637
imp 5633 5638
= 804 803
imp 5640 89
all 5641
imp 5642 89
* 803 17
+ 5644 1
= 5645 2319
imp 5646 89
all 5647
imp 5648 89
imp 108 5649
imp 5643 5650
all 5651
= 1167 112
imp 5653 89
all 5654
imp 5655 89
* 1166 17
+ 5657 1
= 5658 148
imp 5659 89
all 5660
imp 5661 89
imp 108 5662
imp 5656 5663
all 5664
all 5665
spec 157 561 1550
spec 5666 561 5667
spec 5652 6 5668
spec 5639 1 5669
spec 92 561 1550
mp 5629 5670 5671
mp 186 5672 1550
mp 5593 5625 5673
mp 5560 5587 5674
= 572 572
spec 5554 17 1550
mp 5676 5677 5311
intro 5678
mp 5556 5675 5679
mp 5433 5551 5680
mp 5387 5427 5681
= 572 569
= 5194 1
imp 5684 5402
spec 110 572 1550
spec 5685 569 5686
= 1 5174
refl 569
law 5689
subst 5688 569 364 1550 5690
subst 5684 364 569 5691 1550
mp 5683 5687 5692
mp 5383 5682 5693
mp 5377 5378 5694
intro 5695
imp 204 89
spec 559 1 1550
spec 558 5 5698
mp 5697 5699 1550
mp 186 5696 5700
intro 5701
dne 5702
intro 5703
intro 5704
intro 5705
gen 5706
gen 5707
gen 5708
gen 5709
gen 5710
gen 5711
mp 582 5371 5712
intro 5713
imp 5181 89
spec 210 1 1550
spec 209 5 5716
imp 272 264
spec 206 5 1550
spec 5718 1 5719
mp 200 5720 1550
mp 204 5717 5721
imp 2963 121
spec 110 5 1550
spec 5723 1 5724
subst 5181 1 5 1550 5304
mp 104 5725 5726
mp 108 1550 5727
intro 5728
mp 5715 5722 5729
intro 5730
gen 5731
gen 5732
mp 560 5714 5733
intro 5734
+ 5 317
= 5736 127
spec 4567 317 1550
* 5 428
+ 17 5739
= 5740 1
= 25 42
spec 15 5 1550
spec 5742 317 5743
subst 5741 318 127 5130 5744
mp 5737 5738 5745
intro 5746
mp 4569 1550 5747
intro 5748
gen 5749
mp 321 5122 5750
intro 5751
dne 5752
intro 5753
gen 5754
gen 5755
gen 5756
gen 5757
mp 557 5735 5758
intro 5759
= 7 127
imp 5761 89
all 5762
imp 5763 89
* 6 364
s 5765
* 5766 1
* 4405 17
s 5768
= 5767 5769
imp 5770 89
all 5771
imp 5772 89
imp 5764 5773
all 5774
imp 5775 89
all 5776
imp 204 368
imp 229 5778
all 5779
* 6 512
s 5781
* 5782 1
* 3411 17
s 5784
= 5783 5785
imp 5786 89
all 5787
imp 5788 89
imp 423 5789
all 5790
imp 5791 89
all 5792
imp 5793 89
imp 5780 5794
imp 359 5795
spec 442 17 1550
spec 5796 5 5797
mp 493 5798 1550
mp 500 5799 1550
+ 4410 112
= 5 5801
imp 5802 89
all 5803
imp 5804 89
imp 5805 89
imp 4985 5806
imp 5807 89
imp 699 4078
imp 683 5809
all 5810
all 5811
imp 5812 89
imp 5808 5813
imp 5814 89
imp 5815 89
all 5816
imp 5817 89
s 5124
* 427 364
+ 5820 17
* 5819 5821
+ 364 5822
= 5823 462
imp 5824 89
all 5825
imp 5826 89
imp 5827 89
imp 460 5828
imp 5829 89
* 4440 112
s 5831
* 4439 519
+ 5833 127
* 5832 5834
+ 519 5835
= 5836 521
imp 5837 89
all 5838
imp 5839 89
imp 5840 89
imp 518 5841
imp 5842 89
imp 528 5843
imp 511 5844
all 5845
all 5846
imp 5847 89
imp 5830 5848
imp 5849 89
s 308
* 302 127
+ 5852 5
* 5851 5853
+ 127 5854
spec 5816 5855 1550
= 25 427
imp 5857 89
all 5858
imp 5859 89
imp 121 2972
spec 175 5 1550
spec 5861 302 5862
= 128 427
imp 5864 89
all 5865
imp 5866 89
= 25 127
imp 5868 89
all 5869
imp 5870 89
= 113 364
imp 5872 89
all 5873
imp 5874 89
imp 3851 121
imp 5875 5876
= 128 17
imp 5878 89
all 5879
imp 5880 89
imp 108 635
imp 5881 5882
all 5883
spec 125 5 1550
spec 5884 112 5885
spec 5877 302 5886
mp 5871 5887 1550
* 51 127
+ 5889 1
= 5890 427
imp 5891 89
all 5892
imp 5893 89
= 128 5889
imp 5895 89
all 5896
imp 5897 89
* 51 364
= 3847 5899
imp 5900 89
all 5901
imp 5902 89
+ 5899 1
= 5904 5
imp 5905 89
all 5906
imp 5907 89
imp 5908 3851
imp 5903 5909
= 3018 17
imp 5911 89
all 5912
imp 5913 89
imp 108 3862
imp 5914 5915
all 5916
* 51 112
spec 125 112 1550
spec 5917 5918 5919
spec 5910 302 5920
= 112 5918
imp 4782 3851
spec 110 112 1550
spec 5923 5918 5924
= 1 5889
spec 56 112 1550
refl 5918
law 5928
subst 5926 5918 112 5927 5929
mp 5922 5925 5930
mp 5898 5921 5931
= 128 127
imp 5933 89
all 5934
imp 5935 89
= 216 283
imp 5937 89
all 5938
imp 5939 89
= 216 561
imp 5941 89
all 5942
imp 5943 89
= 5904 568
imp 5945 89
all 5946
imp 5947 89
imp 3851 5948
imp 5944 5949
= 216 563
imp 5951 89
all 5952
imp 5953 89
* 51 17
+ 5955 1
= 5956 3810
imp 5957 89
all 5958
imp 5959 89
imp 108 5960
imp 5954 5961
all 5962
= 5956 148
imp 5964 89
all 5965
imp 5966 89
imp 108 5967
imp 493 5968
all 5969
all 5970
spec 157 51 1550
spec 5971 168 5972
spec 5963 112 5973
spec 5950 112 5974
spec 220 17 1550
mp 5940 5975 5976
spec 92 112 1550
mp 5936 5977 5978
mp 5894 5932 5979
mp 5867 5888 5980
mp 5860 5863 5981
mp 460 1550 5982
* 1 5853
+ 5984 127
* 5985 303
+ 5986 5
= 5855 5987
spec 5825 5985 1550
s 470
* 5990 5821
+ 364 5991
* 1 5821
+ 5993 364
* 5994 428
+ 5995 17
= 5992 5996
s 4986
* 4404 512
+ 5999 5
* 5998 6000
+ 512 6001
* 1 6000
+ 6003 512
* 6004 4405
+ 6005 5
= 6002 6006
all 6007
s 5009
* 4439 17
+ 6010 5
* 6009 6011
+ 17 6012
* 1 6011
+ 6014 17
* 6015 4440
+ 6016 5
= 6013 6017
all 6018
all 6019
spec 455 302 1550
spec 6020 127 6021
spec 6008 5 6022
spec 5997 1 6023
mp 5988 5989 6024
intro 6025
mp 5827 5983 6026
intro 6027
mp 5830 1550 6028
= 5064 5835
imp 6030 89
all 6031
imp 6032 89
* 2601 1
= 6034 5
imp 6035 89
all 6036
imp 6037 89
+ 690 5
= 6039 3576
imp 6040 89
all 6041
imp 6042 89
imp 6043 89
imp 3575 6044
imp 6045 89
imp 6038 6046
imp 3583 6047
+ 5999 112
* 5769 6049
= 169 3585
imp 6051 89
all 6052
imp 6053 89
+ 3590 17
= 723 6055
imp 6056 89
all 6057
imp 6058 89
imp 6059 89
imp 6054 6060
imp 6061 89
* 3585 1
= 6063 5
imp 6064 89
all 6065
imp 6066 89
+ 723 5
= 6068 6055
imp 6069 89
all 6070
imp 6071 89
imp 6072 89
imp 6054 6073
imp 6074 89
imp 6067 6075
imp 6062 6076
all 6077
= 169 4210
imp 6079 89
all 6080
imp 6081 89
+ 4215 17
= 903 6083
imp 6084 89
all 6085
imp 6086 89
imp 6087 89
imp 6082 6088
imp 6089 89
* 4210 1
= 6091 5
imp 6092 89
all 6093
imp 6094 89
+ 903 5
= 6096 6083
imp 6097 89
all 6098
imp 6099 89
imp 6100 89
imp 6082 6101
imp 6102 89
imp 6095 6103
imp 6090 6104
all 6105
all 6106
= 805 462
imp 6108 89
all 6109
imp 6110 89
imp 6111 89
imp 460 6112
imp 6113 89
+ 805 5
= 6115 462
imp 6116 89
all 6117
imp 6118 89
imp 6119 89
imp 460 6120
imp 6121 89
imp 474 6122
imp 6114 6123
all 6124
all 6125
all 6126
spec 488 512 1550
spec 6127 364 6128
spec 6107 5 6129
spec 6078 1 6130
spec 6048 6050 6131
mp 528 6132 1550
= 5064 5832
imp 6134 89
all 6135
imp 6136 89
* 841 519
s 6138
* 6139 127
s 6140
= 6034 6141
imp 6142 89
all 6143
imp 6144 89
* 6141 5
= 6034 6146
imp 6147 89
all 6148
imp 6149 89
imp 6145 6150
= 6063 17
imp 6152 89
all 6153
imp 6154 89
= 6063 69
imp 6156 89
all 6157
imp 6158 89
imp 6155 6159
all 6160
spec 249 5766 1550
spec 6161 5769 6162
spec 6151 6049 6163
= 7 512
imp 6165 89
all 6166
imp 6167 89
* 6 519
s 6169
* 6170 1
= 6171 6141
imp 6172 89
all 6173
imp 6174 89
imp 6168 6175
spec 6176 5 1550
mp 511 6177 1550
mp 6137 6164 6178
mp 6033 6133 6179
intro 6180
intro 6181
gen 6182
gen 6183
mp 5847 6029 6184
intro 6185
mp 5850 5856 6186
intro 6187
mp 5818 1550 6188
intro 6189
gen 6190
mp 5777 5800 6191
intro 6192
dne 6193
intro 6194
intro 6195
intro 6196
gen 6197
gen 6198
gen 6199
gen 6200
mp 552 5760 6201
intro 6202
mp 460 1550 1550
intro 6204
intro 6205
mp 468 1550 6206
intro 6207
dne 6208
mp 460 1550 6209
mp 466 1550 1550
intro 6211
intro 6212
mp 468 1550 6213
intro 6214
dne 6215
+ 512 17
= 6217 5801
imp 6218 89
all 6219
imp 6220 89
= 4986 17
imp 6222 89
all 6223
+ 519 112
+ 4445 127
= 6225 6226
imp 6227 89
all 6228
imp 6229 89
* 8 4405
+ 6231 112
= 6217 6232
spec 6228 8 1550
* 18 4440
+ 6235 127
= 4132 6236
* 5 4405
+ 6238 112
= 1 519
refl 512
law 6241
subst 6240 512 6239 1550 6242
* 17 4440
+ 6244 127
+ 6245 1
= 6246 6236
= 1 112
* 4440 5
= 1 6249
refl 4986
law 6251
subst 6250 4986 17 1550 6252
refl 17
law 6254
subst 6248 17 4986 6253 6255
+ 6245 6249
= 6257 1
* 127 364
* 1 6259
* 1 364
* 5 6259
* 5 364
+ 6263 112
+ 6262 6264
+ 5 6265
+ 6261 6266
+ 6260 6267
+ 1 6268
= 1 6236
= 6236 1
+ 6262 6263
+ 5 6272
+ 6261 6273
+ 6260 6274
+ 1 6275
+ 6276 112
* 364 512
* 5 6278
* 5 512
* 17 6278
* 17 512
+ 6281 6282
+ 17 6283
+ 6280 6284
+ 6279 6285
+ 5 6286
+ 6287 127
= 6288 1
+ 6275 112
+ 1 6290
+ 6286 127
+ 5 6292
= 6293 8
= 6292 1
+ 6274 112
+ 6260 6296
+ 6285 127
+ 6279 6298
+ 6279 1
= 6299 6300
= 6298 1
+ 6273 112
+ 6261 6303
+ 6284 127
+ 6280 6305
+ 6280 1
= 6306 6307
= 6305 1
+ 6272 112
+ 5 6310
+ 6283 127
+ 17 6312
= 6313 25
+ 6283 1
+ 6282 1
+ 6281 6316
= 6315 6317
* 512 519
* 112 6319
+ 6320 5
+ 6321 1
+ 6320 8
= 6322 6323
all 6324
spec 23 6262 1550
spec 6325 6263 6326
spec 6318 112 6327
refl 6311
law 6329
subst 6314 6310 6265 6328 6330
+ 6284 1
+ 17 6315
= 6332 6333
+ 112 8
= 159 6335
all 6336
spec 23 5 1550
spec 6337 6272 6338
spec 6334 112 6339
subst 6309 6311 6266 6331 6340
refl 6304
law 6342
subst 6308 6303 6266 6341 6343
+ 6285 1
+ 6280 6332
= 6345 6346
* 17 519
+ 6348 5
+ 6349 1
+ 6348 8
= 6350 6351
all 6352
spec 23 6261 1550
spec 6353 6273 6354
spec 6347 112 6355
subst 6302 6304 6267 6344 6356
refl 6297
law 6358
subst 6301 6296 6267 6357 6359
+ 6286 1
+ 6279 6345
= 6361 6362
* 17 6319
+ 6364 5
+ 6365 1
+ 6364 8
= 6366 6367
all 6368
spec 23 6260 1550
spec 6369 6274 6370
spec 6363 112 6371
subst 6295 6297 6268 6360 6372
refl 6291
law 6374
subst 6294 6290 6268 6373 6375
+ 6287 1
+ 5 6361
= 6377 6378
spec 23 1 1550
spec 22 6275 6380
spec 6379 112 6381
subst 6289 6291 6269 6376 6382
= 6236 5161
= 6235 1
+ 6259 364
+ 51 6386
* 13 6387
+ 5 17
+ 6278 512
+ 51 6390
* 6389 6391
= 6392 1
+ 6260 6261
+ 1 6394
+ 6395 6273
+ 6279 6280
+ 5 6397
+ 6398 6284
= 6399 1
+ 6394 6273
+ 1 6401
+ 6397 6284
+ 5 6403
= 6404 8
+ 6397 1
+ 6279 6307
= 6406 6407
spec 6369 6261 6370
spec 6408 6273 6409
refl 6402
law 6411
subst 6405 6401 6275 6410 6412
+ 6398 1
+ 5 6406
= 6414 6415
spec 22 6394 6380
spec 6416 6273 6417
subst 6400 6402 6276 6413 6418
* 1 6387
* 5 6387
+ 6420 6421
* 5 6391
* 17 6391
+ 6423 6424
= 6425 1
+ 6395 6421
+ 6398 6424
= 6428 6414
= 6424 1
* 5 51
* 5 6386
+ 6431 6432
* 17 51
* 17 6390
+ 6434 6435
= 6436 1
+ 5 6432
+ 17 6435
= 6439 25
+ 6278 1
* 17 6441
+ 6281 70
= 6442 6443
* 112 8
+ 148 238
= 6445 6446
all 6447
spec 74 5 1550
spec 6448 6259 6449
spec 6444 364 6450
refl 6438
law 6452
subst 6440 6432 6272 6451 6453
+ 1 6435
= 6436 6455
spec 53 5 1550
refl 6433
law 6458
subst 6456 6431 5 6457 6459
subst 6437 6438 6273 6454 6460
* 17 216
+ 6434 70
= 6462 6463
spec 6448 51 6449
spec 6464 6386 6465
subst 6430 6433 6273 6461 6466
refl 6427
law 6468
subst 6429 6421 6273 6467 6469
+ 1 6424
= 6425 6471
= 6423 1
* 1 6386
+ 52 6474
* 5 6390
+ 6431 6476
= 6477 1
+ 1 6474
+ 5 6476
= 6480 8
* 5 6441
+ 6279 59
= 6482 6483
spec 74 1 1550
spec 73 6259 6485
spec 6484 364 6486
refl 6479
law 6488
subst 6481 6474 6394 6487 6489
+ 1 6476
= 6477 6491
spec 53 1 1550
refl 6475
law 6494
subst 6492 52 1 6493 6495
subst 6478 6479 6395 6490 6496
* 5 216
+ 6431 59
= 6498 6499
spec 73 51 6485
spec 6500 6386 6501
subst 6473 6475 6395 6497 6502
refl 6422
law 6504
subst 6472 6420 6395 6503 6505
subst 6426 6427 6396 6470 6506
* 6389 1
+ 59 70
= 6508 6509
spec 80 1 1550
spec 79 5 6511
spec 6510 6387 6512
subst 6393 6422 6396 6507 6513
subst 6393 6396 6276 6419 6514
* 13 4405
* 6389 4440
= 6517 6508
= 4440 1
+ 6386 51
+ 6390 51
= 6521 1
+ 51 364
+ 6259 6523
+ 6278 216
+ 51 6441
= 6525 6526
+ 6319 8
+ 6319 1
+ 5 6529
= 6528 6530
all 6531
spec 34 6259 1550
spec 6532 51 6533
spec 6527 364 6534
+ 364 51
+ 6259 6536
+ 512 51
+ 6278 6538
= 6539 6441
+ 1 512
= 3018 6541
spec 15 364 1550
spec 6542 51 6543
refl 6537
law 6545
subst 6540 6536 6523 6544 6546
+ 6390 1
+ 6278 3018
= 6548 6549
+ 6319 5
+ 6551 1
= 6552 6528
all 6553
spec 23 6259 1550
spec 6554 364 6555
spec 6550 51 6556
subst 6522 6537 6524 6547 6557
subst 6522 6524 6387 6535 6558
s 6386
= 1 6521
+ 6386 0
s 6562
+ 6390 0
s 6564
= 6565 193
add0 6386
law 6567
refl 6563
law 6569
subst 6566 6562 6386 6568 6570
addS 6386 0
law 6572
subst 6522 6563 6560 6571 6573
refl 6520
law 6575
subst 6561 6520 6560 6574 6576
= 4440 193
= 4439 1
+ 51 127
* 6580 364
* 6523 512
= 6582 1
+ 364 6259
spec 6542 6259 6543
+ 5899 6259
* 51 512
+ 6587 6278
+ 1 6278
= 6588 6589
spec 56 364 1550
refl 6586
law 6592
subst 6590 5899 364 6591 6593
* 6523 1
* 364 1
+ 55 6596
= 6595 6597
+ 51 5
* 6599 1
+ 55 59
= 6600 6601
all 6602
spec 80 51 1550
spec 6603 127 6604
spec 6598 364 6605
subst 6583 6586 6584 6594 6606
subst 6583 6584 6386 6585 6607
* 1 512
= 4439 6609
= 563 1
+ 127 51
= 3847 5165
spec 15 127 1550
spec 6613 51 6614
= 1 6536
= 6536 1
+ 127 0
s 6618
+ 364 0
s 6620
= 6621 193
add0 127
law 6623
refl 6619
law 6625
subst 6622 6618 127 6624 6626
addS 127 0
law 6628
subst 6617 6619 561 6627 6629
refl 6612
law 6631
subst 6616 6612 561 6630 6632
subst 6611 6612 6580 6615 6633
refl 4404
law 6635
subst 6610 561 6580 6634 6636
subst 6579 6581 6386 6608 6637
refl 4405
law 6639
subst 6578 4404 6386 6638 6640
subst 6519 6560 6520 6577 6641
subst 6519 6520 6387 6559 6642
refl 6516
law 6644
subst 6518 4405 6387 6643 6645
= 6235 4445
spec 5742 1 5743
refl 6231
law 6649
subst 6647 8 13 6648 6650
subst 6385 6516 6388 6646 6651
subst 6385 6388 6276 6515 6652
refl 6232
law 6654
subst 6384 6231 6276 6653 6655
subst 6271 6277 6269 6383 6656
subst 6270 6232 6269 6657 6655
+ 6266 6395
+ 6282 127
+ 6281 6660
+ 17 6661
+ 6662 6398
= 6663 1
+ 6261 6265
+ 6260 6665
+ 1 6666
+ 5 6667
+ 6280 6661
+ 6279 6669
+ 5 6670
+ 17 6671
= 6672 1
+ 5 6666
+ 1 6674
+ 17 6670
+ 5 6676
= 6677 8
= 6676 1
+ 5 6665
+ 6260 6680
+ 17 6669
+ 6279 6682
= 6683 6300
+ 17 6307
+ 6280 25
= 6685 6686
+ 5 113
= 6335 6688
all 6689
spec 34 5 1550
spec 6690 6261 6691
spec 6687 6265 6692
refl 6681
law 6694
subst 6684 6680 6267 6693 6695
+ 17 6300
+ 6279 25
= 6697 6698
spec 6690 6260 6691
spec 6699 6665 6700
subst 6679 6681 6268 6696 6701
refl 6675
law 6703
subst 6678 6674 6268 6702 6704
spec 6690 1 6691
spec 32 6666 6706
subst 6673 6675 6269 6705 6707
+ 6265 6395
+ 5 6709
+ 6661 6398
+ 17 6711
= 6712 25
= 6711 1
+ 6261 6264
+ 6260 6715
+ 1 6716
+ 6262 6717
+ 6280 6660
+ 6279 6719
+ 5 6720
+ 6281 6721
= 6722 1
+ 6262 6716
+ 1 6724
+ 6281 6720
+ 5 6726
= 6727 8
= 6726 1
+ 6262 6715
+ 6260 6730
+ 6281 6719
+ 6279 6732
= 6733 6300
+ 6281 6307
+ 6281 1
+ 6280 6736
= 6735 6737
+ 6320 1
+ 5 6739
= 6323 6740
all 6741
spec 34 6262 1550
spec 6742 6261 6743
spec 6738 6264 6744
refl 6731
law 6746
subst 6734 6730 6665 6745 6747
+ 6281 6300
+ 6279 6736
= 6749 6750
spec 6742 6260 6743
spec 6751 6715 6752
subst 6729 6731 6666 6748 6753
refl 6725
law 6755
subst 6728 6724 6666 6754 6756
+ 6281 8
+ 5 6736
= 6758 6759
spec 6742 1 6743
spec 6760 6716 6761
subst 6723 6725 6667 6757 6762
+ 6264 6395
+ 6262 6764
+ 6660 6398
+ 6281 6766
= 6767 6736
= 6766 1
+ 6261 112
+ 6260 6770
+ 1 6771
+ 6263 6772
+ 6280 127
+ 6279 6774
+ 5 6775
+ 6282 6776
= 6777 1
+ 6263 6771
+ 1 6779
+ 6282 6775
+ 5 6781
= 6782 8
= 6781 1
+ 6263 6770
+ 6260 6785
+ 6282 6774
+ 6279 6787
= 6788 6300
+ 6282 6307
+ 6280 6316
= 6790 6791
* 112 519
+ 6793 8
+ 6793 1
+ 5 6795
= 6794 6796
all 6797
spec 34 6263 1550
spec 6798 6261 6799
spec 6792 112 6800
refl 6786
law 6802
subst 6789 6785 6715 6801 6803
+ 6282 6300
+ 6279 6316
= 6805 6806
spec 6798 6260 6799
spec 6807 6770 6808
subst 6784 6786 6716 6804 6809
refl 6780
law 6811
subst 6783 6779 6716 6810 6812
+ 6282 8
+ 5 6316
= 6814 6815
spec 6798 1 6799
spec 6816 6771 6817
subst 6778 6780 6717 6813 6818
+ 112 6395
+ 6263 6820
+ 127 6398
+ 6282 6822
= 6823 6316
= 6822 1
+ 112 6394
+ 1 6826
+ 127 6397
+ 5 6828
= 6829 8
= 6828 1
+ 112 6261
+ 6260 6832
+ 127 6280
+ 6279 6834
= 6835 6300
= 128 5161
spec 15 112 1550
spec 6837 6261 6838
refl 6833
law 6840
subst 6836 6832 6770 6839 6841
+ 127 6300
+ 6279 128
= 6843 6844
+ 364 8
+ 5 3847
= 6846 6847
all 6848
spec 34 112 1550
spec 6849 6260 6850
spec 6845 6261 6851
subst 6831 6833 6771 6842 6852
refl 6827
law 6854
subst 6830 6826 6771 6853 6855
+ 127 8
+ 5 128
= 6857 6858
spec 6849 1 6850
spec 6859 6394 6860
subst 6825 6827 6772 6856 6861
refl 6821
law 6863
subst 6824 6820 6772 6862 6864
+ 6660 1
+ 6282 128
= 6866 6867
+ 6793 5
+ 6869 1
= 6870 6794
all 6871
spec 23 6263 1550
spec 6872 112 6873
spec 6868 6395 6874
subst 6769 6821 6773 6865 6875
subst 6769 6773 6717 6819 6876
refl 6765
law 6878
subst 6768 6764 6717 6877 6879
+ 6661 1
+ 6281 6866
= 6881 6882
spec 6325 6264 6326
spec 6883 6395 6884
subst 6714 6765 6718 6880 6885
subst 6714 6718 6667 6763 6886
refl 6710
law 6888
subst 6713 6709 6667 6887 6889
+ 6662 1
+ 17 6881
= 6891 6892
spec 6337 6265 6338
spec 6893 6395 6894
subst 6664 6710 6668 6890 6895
subst 6664 6668 6269 6708 6896
+ 6266 4986
+ 6662 6249
= 6899 6891
= 6249 1
* 6387 1
* 6391 5
= 6903 1
* 6386 1
+ 55 6905
* 6390 5
+ 760 6907
= 6908 1
+ 1 6905
+ 5 6907
= 6911 8
= 6907 1
* 6259 1
+ 6914 6596
* 6278 5
* 512 5
+ 6916 6917
= 6918 1
+ 6260 6596
+ 6279 6917
= 6921 6300
* 512 1
= 6923 6609
spec 66 364 1550
spec 6924 1 6925
refl 6920
law 6927
subst 6922 6596 6261 6926 6928
+ 1 6917
= 6918 6930
= 6916 1
* 127 6261
* 364 6280
= 6934 1
* 1 127
* 6936 364
* 6263 1
* 5 6596
= 6938 6939
spec 86 1 1550
spec 85 127 6941
spec 6940 364 6942
* 127 1
* 6944 364
* 364 5
* 6946 512
= 6947 6609
= 6596 6261
spec 66 127 1550
spec 6949 1 6950
refl 6945
law 6952
subst 6948 6944 6936 6951 6953
= 1 6947
* 6946 1
* 364 59
= 6956 6957
* 6917 1
* 512 59
= 6959 6960
all 6961
spec 86 127 1550
spec 6962 1 6963
spec 6958 364 6964
subst 6955 6945 6933 6965 6953
subst 6935 6945 6937 6954 6966
subst 6935 6937 6260 6943 6967
* 127 6596
* 364 6917
= 6970 6596
refl 6969
law 6972
subst 6971 6596 6261 6926 6973
* 6278 1
* 364 6923
= 6975 6976
spec 6962 364 6963
spec 6977 1 6978
subst 6932 6969 6933 6974 6979
subst 6932 6933 6260 6968 6980
refl 6915
law 6982
subst 6931 6914 6260 6981 6983
subst 6919 6920 6394 6929 6984
* 6390 1
+ 6975 6923
= 6986 6987
* 6551 1
* 6319 1
+ 6990 59
= 6989 6991
all 6992
spec 80 6259 1550
spec 6993 364 6994
spec 6988 1 6995
subst 6913 6915 6394 6985 6996
refl 6910
law 6998
subst 6912 6905 6394 6997 6999
+ 1 6907
= 6908 7001
spec 56 1 1550
refl 6906
law 7004
subst 7002 55 1 7003 7005
subst 6909 6910 6395 7000 7006
* 6391 1
+ 55 6986
= 7008 7009
spec 6603 6386 6604
spec 7010 1 7011
subst 6904 6906 6395 7007 7012
= 6249 64
subst 7014 4405 6387 6643 6252
subst 6901 6902 6395 7013 7015
refl 6898
law 7017
subst 6900 4986 6395 7016 7018
+ 1 6249
= 6257 7020
= 6245 1
= 6245 5161
= 6244 1
= 6244 70
refl 6238
law 7026
subst 7025 4405 6387 6643 7027
subst 7024 6421 6273 6467 7028
refl 6239
law 7030
subst 7023 6238 6273 7029 7031
subst 7022 6303 6266 6341 7032
+ 6239 4986
refl 7034
law 7035
subst 7021 6239 6266 7033 7036
subst 6258 6898 6659 7019 7037
subst 6258 6659 6269 6897 7038
subst 6258 6269 6232 6658 7039
subst 6247 4986 17 6256 7040
subst 6237 6239 512 6243 7041
mp 6233 6234 7042
intro 7043
mp 6230 1550 7044
intro 7045
gen 7046
mp 6224 1550 7047
intro 7048
dne 7049
mp 6221 1550 7050
intro 7051
gen 7052
mp 465 6216 7053
intro 7054
dne 7055
mp 479 6210 7056
intro 7057
intro 7058
intro 7059
gen 7060
gen 7061
gen 7062
gen 7063
gen 7064
mp 489 6203 7065
intro 7066
+ 879 17
* 666 7068
+ 112 7069
= 7070 1
* 5 112
* 1 7072
* 17 112
* 1 7074
* 112 112
* 17 7076
* 1 7077
+ 17 7074
+ 5 7079
+ 7078 7080
+ 7075 7081
+ 7073 7082
+ 64 7083
* 5 7068
+ 7085 112
* 7086 561
+ 7087 17
= 1 7088
= 7088 1
+ 7078 7079
+ 7075 7091
+ 7073 7092
+ 64 7093
+ 7094 5
* 5 17
* 17 127
* 5 7097
* 112 127
* 5 7099
* 127 127
* 112 7101
* 5 7102
+ 112 7099
+ 7103 7104
+ 7100 7105
+ 7098 7106
+ 7096 7107
+ 7108 17
= 7109 1
+ 7093 5
+ 64 7111
+ 7107 17
+ 7096 7113
+ 7096 1
= 7114 7115
= 7113 1
+ 7092 5
+ 7073 7118
+ 7106 17
+ 7098 7120
+ 7098 1
= 7121 7122
= 7120 1
+ 7091 5
+ 7075 7125
+ 7105 17
+ 7100 7127
+ 7100 1
= 7128 7129
= 7127 1
+ 7079 5
+ 7078 7132
+ 7104 17
+ 7103 7134
+ 7103 1
= 7135 7136
= 7134 1
+ 5 7074
+ 17 7139
+ 112 25
+ 17 113
= 7141 7142
all 6859
spec 34 17 1550
spec 7144 5 7145
spec 7143 7074 7146
+ 7074 5
+ 17 7148
+ 7099 17
+ 112 7150
= 7151 113
+ 7099 1
+ 1 7099
= 7153 7154
spec 15 7074 1550
spec 7155 5 7156
refl 7149
law 7158
subst 7152 7148 7139 7157 7159
+ 7104 1
+ 112 7153
= 7161 7162
+ 3934 1
= 7164 6857
all 7165
spec 23 17 1550
spec 7166 7074 7167
spec 7163 5 7168
subst 7138 7149 7140 7160 7169
subst 7138 7140 7080 7147 7170
refl 7133
law 7172
subst 7137 7132 7080 7171 7173
+ 7105 1
+ 7103 7161
= 7175 7176
* 364 364
* 127 7178
* 17 7179
+ 7180 5
+ 7181 1
+ 7180 8
= 7182 7183
all 7184
spec 23 7078 1550
spec 7185 7079 7186
spec 7177 5 7187
subst 7131 7133 7081 7174 7188
refl 7126
law 7190
subst 7130 7125 7081 7189 7191
+ 7106 1
+ 7100 7175
= 7193 7194
* 17 6259
+ 7196 5
+ 7197 1
+ 7196 8
= 7198 7199
all 7200
spec 23 7075 1550
spec 7201 7091 7202
spec 7195 5 7203
subst 7124 7126 7082 7192 7204
refl 7119
law 7206
subst 7123 7118 7082 7205 7207
+ 7107 1
+ 7098 7193
= 7209 7210
* 112 364
* 17 7212
+ 7213 5
+ 7214 1
+ 7213 8
= 7215 7216
all 7217
spec 23 7073 1550
spec 7218 7092 7219
spec 7211 5 7220
subst 7117 7119 7083 7208 7221
refl 7112
law 7223
subst 7116 7111 7083 7222 7224
+ 7108 1
+ 7096 7209
= 7226 7227
+ 7148 1
+ 7074 8
= 7229 7230
all 7231
spec 23 64 1550
spec 7232 7093 7233
spec 7228 5 7234
subst 7110 7112 7084 7225 7235
= 7088 42
= 7087 1
+ 7075 17
+ 64 7239
+ 51 112
* 7240 7241
+ 7100 112
+ 7096 7243
* 7244 6580
= 7245 1
+ 64 7073
+ 7247 7092
+ 7096 7098
+ 7249 1
+ 7096 7122
= 7250 7251
spec 7232 7073 7233
spec 7252 7092 7253
* 64 7241
* 7239 7241
+ 7255 7256
* 7096 6580
* 7243 6580
+ 7258 7259
= 7260 1
+ 7247 7256
+ 7249 7259
= 7263 7250
= 7259 1
+ 7075 7078
+ 7266 7079
+ 7100 7103
+ 7268 1
+ 7100 7136
= 7269 7270
spec 7201 7078 7202
spec 7271 7079 7272
* 7075 7241
* 17 7241
+ 7274 7275
* 7100 6580
* 112 6580
+ 7277 7278
= 7279 1
+ 7266 7275
+ 7268 7278
= 7282 7269
= 7278 1
+ 6434 7074
* 112 51
+ 7286 7099
= 7287 7154
spec 53 17 1550
refl 7285
law 7290
subst 7288 6434 17 7289 7291
* 112 216
+ 7286 238
= 7293 7294
* 127 8
* 127 5
+ 7297 6944
= 7296 7298
all 7299
spec 74 17 1550
spec 7300 51 7301
spec 7295 112 7302
subst 7284 7285 7079 7292 7303
refl 7281
law 7305
subst 7283 7275 7079 7304 7306
+ 1 7278
= 7279 7308
= 7277 1
* 7075 51
* 7075 112
+ 7311 7312
* 7100 51
* 7100 127
+ 7314 7315
= 7316 1
+ 7075 7312
+ 7100 7315
= 7319 7129
= 7315 1
* 7074 112
* 1 7322
* 7099 127
* 5 7324
= 7325 59
* 7099 1
* 112 6944
= 7327 7328
* 7297 1
* 127 59
= 7330 7331
all 7332
spec 86 17 1550
spec 7333 112 7334
spec 7329 112 7335
refl 7323
law 7337
subst 7326 7322 7077 7336 7338
* 7100 1
* 5 7327
= 7340 7341
spec 85 7074 6941
spec 7342 112 7343
subst 7321 7323 7078 7339 7344
refl 7318
law 7346
subst 7320 7312 7078 7345 7347
+ 1 7315
= 7316 7349
spec 53 7075 1550
refl 7313
law 7352
subst 7350 7311 7075 7351 7353
subst 7317 7318 7266 7348 7354
* 7100 216
+ 7314 7340
= 7356 7357
* 7196 8
* 7196 5
* 7196 1
+ 7360 7361
= 7359 7362
all 7363
spec 74 7075 1550
spec 7364 51 7365
spec 7358 112 7366
subst 7310 7313 7266 7355 7367
refl 7276
law 7369
subst 7309 7274 7266 7368 7370
subst 7280 7281 7267 7307 7371
* 7243 1
+ 7340 238
= 7373 7374
* 7197 1
+ 7361 59
= 7376 7377
all 7378
spec 80 7075 1550
spec 7379 17 7380
spec 7375 7241 7381
subst 7265 7276 7267 7372 7382
subst 7265 7267 7092 7273 7383
refl 7262
law 7385
subst 7264 7256 7092 7384 7386
+ 1 7259
= 7260 7388
= 7258 1
* 64 51
* 64 112
+ 7391 7392
* 7096 51
* 7096 127
+ 7394 7395
= 7396 1
+ 64 7392
+ 7096 7395
= 7399 7115
* 7096 1
* 5 70
= 7401 7402
spec 85 5 6941
spec 7403 112 7404
refl 7398
law 7406
subst 7400 7392 7073 7405 7407
+ 1 7395
= 7396 7409
spec 53 64 1550
refl 7393
law 7412
subst 7410 7391 64 7411 7413
subst 7397 7398 7247 7408 7414
* 7096 216
+ 7394 7401
= 7416 7417
* 7074 8
* 7074 5
* 7074 1
+ 7420 7421
= 7419 7422
all 7423
spec 74 64 1550
spec 7424 51 7425
spec 7418 112 7426
subst 7390 7393 7247 7415 7427
refl 7257
law 7429
subst 7389 7255 7247 7428 7430
subst 7261 7262 7248 7387 7431
* 7244 1
+ 7401 7373
= 7433 7434
* 7148 1
+ 7421 59
= 7436 7437
all 7438
spec 80 64 1550
spec 7439 7239 7440
spec 7435 7241 7441
subst 7246 7257 7248 7432 7442
subst 7246 7248 7094 7254 7443
* 7240 283
* 7244 561
= 7446 7433
= 561 1
+ 112 51
spec 6837 51 6838
= 1 6612
= 6612 1
+ 112 0
s 7453
= 6619 193
add0 112
law 7456
refl 7454
law 7458
subst 7455 7453 112 7457 7459
addS 112 0
law 7461
subst 7452 7454 283 7460 7462
refl 7449
law 7464
subst 7451 7449 283 7463 7465
subst 7448 7449 7241 7450 7466
refl 7445
law 7468
subst 7447 283 7241 7467 7469
* 1 561
= 7087 7471
= 7086 1
+ 64 7075
+ 7474 17
+ 7096 7100
+ 7476 1
+ 7096 7129
= 7477 7478
spec 7232 7075 7233
spec 7479 17 7480
= 7086 4132
= 7085 1
* 1 7139
* 5 25
+ 7096 59
= 7485 7486
spec 73 5 6485
spec 7487 7074 7488
= 7085 59
= 7068 1
= 7068 42
= 6944 6936
spec 66 112 1550
spec 7493 17 7494
refl 445
law 7496
subst 7492 348 7074 7495 7497
subst 7491 7148 7139 7157 7498
refl 448
law 7500
subst 7490 445 7139 7499 7501
subst 7483 7484 7474 7489 7502
refl 449
law 7504
subst 7482 448 7474 7503 7505
subst 7473 7475 7240 7481 7506
refl 450
law 7508
subst 7472 449 7240 7507 7509
subst 7238 7445 7242 7470 7510
subst 7238 7242 7094 7444 7511
refl 451
law 7513
subst 7237 450 7094 7512 7514
subst 7090 7095 7084 7236 7515
subst 7089 451 7084 7516 7514
+ 7078 7139
+ 7075 7518
+ 7073 7519
+ 64 7520
+ 17 7521
+ 17 7099
+ 7103 7523
+ 7100 7524
+ 7098 7525
+ 7096 7526
+ 112 7527
= 7528 1
+ 17 7520
+ 64 7530
+ 112 7526
+ 7096 7532
= 7533 7115
= 7532 1
+ 17 7519
+ 7073 7536
+ 112 7525
+ 7098 7538
= 7539 7122
= 7538 1
+ 17 7518
+ 7075 7542
+ 112 7524
+ 7100 7544
= 7545 7129
= 7544 1
+ 7078 7140
+ 112 7523
+ 7103 7549
= 7550 7136
refl 7548
law 7552
subst 7551 7140 7080 7147 7553
+ 112 7136
+ 7103 113
= 7555 7556
spec 7144 7078 7145
spec 7557 7139 7558
subst 7547 7548 7081 7554 7559
refl 7543
law 7561
subst 7546 7542 7081 7560 7562
+ 112 7129
+ 7100 113
= 7564 7565
spec 7144 7075 7145
spec 7566 7518 7567
subst 7541 7543 7082 7563 7568
refl 7537
law 7570
subst 7540 7536 7082 7569 7571
+ 112 7122
+ 7098 113
= 7573 7574
spec 7144 7073 7145
spec 7575 7519 7576
subst 7535 7537 7083 7572 7577
refl 7531
law 7579
subst 7534 7530 7083 7578 7580
+ 112 7115
+ 7096 113
= 7582 7583
spec 7144 64 7145
spec 7584 7520 7585
subst 7529 7531 7084 7581 7586
= 7070 113
= 7069 1
* 1 112
+ 1 7590
+ 51 7591
* 7592 7139
* 5 127
+ 5 7594
+ 51 7595
* 7596 7523
= 7597 1
+ 7073 7266
+ 64 7599
+ 7139 7600
+ 7098 7268
+ 7096 7602
+ 7523 7603
= 7604 1
+ 7078 7074
+ 7075 7606
+ 7073 7607
+ 64 7608
+ 5 7609
+ 7103 7099
+ 7100 7611
+ 7098 7612
+ 7096 7613
+ 17 7614
= 7615 1
+ 5 7608
+ 64 7617
+ 17 7613
+ 7096 7619
= 7620 7115
= 7619 1
+ 5 7607
+ 7073 7623
+ 17 7612
+ 7098 7625
= 7626 7122
= 7625 1
+ 5 7606
+ 7075 7629
+ 17 7611
+ 7100 7631
= 7632 7129
+ 17 7136
+ 7103 25
= 7634 7635
spec 6690 7078 6691
spec 7636 7074 7637
refl 7630
law 7639
subst 7633 7629 7518 7638 7640
+ 17 7129
+ 7100 25
= 7642 7643
spec 6690 7075 6691
spec 7644 7606 7645
subst 7628 7630 7519 7641 7646
refl 7624
law 7648
subst 7627 7623 7519 7647 7649
+ 17 7122
+ 7098 25
= 7651 7652
spec 6690 7073 6691
spec 7653 7607 7654
subst 7622 7624 7520 7650 7655
refl 7618
law 7657
subst 7621 7617 7520 7656 7658
+ 17 7115
+ 7096 25
= 7660 7661
spec 6690 64 6691
spec 7662 7608 7663
subst 7616 7618 7521 7659 7664
+ 7074 7600
+ 5 7666
+ 7099 7603
+ 17 7668
= 7669 25
= 7668 1
+ 7074 7599
+ 64 7672
+ 7099 7602
+ 7096 7674
= 7675 7115
= 7674 1
+ 7074 7266
+ 7073 7678
+ 7099 7268
+ 7098 7680
= 7681 7122
= 7680 1
+ 7074 7078
+ 7075 7684
+ 7099 7103
+ 7100 7686
= 7687 7129
spec 7155 7078 7156
refl 7685
law 7690
subst 7688 7684 7606 7689 7691
+ 7099 7129
+ 7100 7153
= 7693 7694
+ 6259 8
+ 6259 1
+ 5 7697
= 7696 7698
all 7699
spec 34 7074 1550
spec 7700 7075 7701
spec 7695 7078 7702
subst 7683 7685 7607 7692 7703
refl 7679
law 7705
subst 7682 7678 7607 7704 7706
+ 7099 7122
+ 7098 7153
= 7708 7709
spec 7700 7073 7701
spec 7710 7266 7711
subst 7677 7679 7608 7707 7712
refl 7673
law 7714
subst 7676 7672 7608 7713 7715
+ 7099 7115
+ 7096 7153
= 7717 7718
spec 7700 64 7701
spec 7719 7599 7720
subst 7671 7673 7609 7716 7721
refl 7667
law 7723
subst 7670 7666 7609 7722 7724
+ 7523 1
+ 17 7153
= 7726 7727
spec 6337 7074 6338
spec 7728 7600 7729
subst 7605 7667 7610 7725 7730
subst 7605 7610 7521 7665 7731
* 51 7139
* 7591 7139
+ 7733 7734
* 51 7523
* 7595 7523
+ 7736 7737
= 7738 1
+ 7139 7734
+ 7523 7737
= 7741 7726
= 7737 1
+ 7073 7078
+ 7474 7744
+ 7098 7103
+ 7476 7746
= 7747 1
+ 7075 7744
+ 64 7749
+ 7100 7746
+ 7096 7751
= 7752 7115
+ 7100 7122
+ 7098 7129
= 7754 7755
+ 7196 1
+ 5 7757
= 7199 7758
all 7759
spec 34 7075 1550
spec 7760 7073 7761
spec 7756 7078 7762
refl 7750
law 7764
subst 7753 7749 7599 7763 7765
spec 7479 7744 7480
subst 7748 7750 7600 7766 7767
* 7590 7139
+ 7484 7769
* 5 7523
* 7594 7523
+ 7771 7772
= 7773 1
+ 7474 7769
+ 7476 7772
= 7776 7477
= 7772 1
* 7590 5
* 7590 7074
+ 7779 7780
* 7594 17
* 7594 7099
+ 7782 7783
= 7784 1
+ 7073 7780
+ 7098 7783
= 7787 7122
= 7783 1
* 112 7074
* 1 7790
* 127 7099
* 5 7792
= 7793 59
= 7792 1
* 348 112
* 879 127
= 7797 6936
refl 7796
law 7799
subst 7798 348 7074 7495 7800
= 1 7797
* 879 1
* 127 238
= 7803 7804
all 6958
spec 86 112 1550
spec 7806 17 7807
spec 7805 112 7808
subst 7802 7796 7790 7809 7800
subst 7795 7796 7322 7801 7810
subst 7795 7322 7077 7336 7811
refl 7791
law 7813
subst 7794 7790 7077 7812 7814
* 7594 1
* 5 6944
= 7816 7817
spec 85 112 6941
spec 7818 7074 7819
subst 7789 7791 7078 7815 7820
refl 7786
law 7822
subst 7788 7780 7078 7821 7823
+ 1 7783
= 7784 7825
= 7782 1
* 1 148
* 5 146
= 7829 59
spec 7493 5 7494
refl 7828
law 7832
subst 7830 148 7072 7831 7833
spec 7818 5 7819
subst 7827 7828 7073 7834 7835
refl 7781
law 7837
subst 7826 7779 7073 7836 7838
subst 7785 7786 7744 7824 7839
* 7594 25
+ 7782 7816
= 7841 7842
* 17 364
* 7844 8
* 7844 5
* 7844 1
+ 7846 7847
= 7845 7848
all 7849
spec 74 7590 1550
spec 7850 5 7851
spec 7843 7074 7852
subst 7778 7781 7744 7840 7853
refl 7775
law 7855
subst 7777 7769 7744 7854 7856
+ 1 7772
= 7773 7858
refl 7770
law 7860
subst 7859 7484 7474 7489 7861
subst 7774 7775 7745 7857 7862
* 7595 1
+ 59 7816
= 7864 7865
spec 79 7590 6511
spec 7866 7139 7867
subst 7743 7770 7745 7863 7868
subst 7743 7745 7600 7768 7869
refl 7740
law 7871
subst 7742 7734 7600 7870 7872
+ 1 7737
= 7738 7874
= 7736 1
* 51 7074
+ 760 7877
* 51 7099
+ 5955 7879
= 7880 1
+ 5 7877
+ 17 7879
= 7883 25
spec 56 7074 1550
refl 7882
law 7886
subst 7884 7877 7074 7885 7887
+ 1 7879
= 7880 7889
spec 56 5 1550
refl 7878
law 7892
subst 7890 760 5 7891 7893
subst 7881 7882 7139 7888 7894
* 51 25
+ 5955 55
= 7896 7897
* 51 8
+ 760 55
= 7899 7900
all 7901
spec 74 51 1550
spec 7902 5 7903
spec 7898 7074 7904
subst 7876 7878 7139 7895 7905
refl 7735
law 7907
subst 7875 7733 7139 7906 7908
subst 7739 7740 7601 7873 7909
* 7596 1
+ 55 7864
= 7911 7912
spec 6603 7591 6604
spec 7913 7139 7914
subst 7598 7735 7601 7910 7915
subst 7598 7601 7521 7732 7916
* 7592 445
* 7596 7068
= 7919 7911
refl 7918
law 7921
subst 7920 445 7139 7499 7922
* 1 7068
= 7069 7924
= 666 1
+ 7591 51
+ 7595 51
= 7928 1
+ 51 7590
+ 1 7930
+ 5 216
+ 51 8
= 7932 7933
spec 34 1 1550
spec 33 51 7935
spec 7934 7590 7936
+ 7590 51
+ 1 7938
+ 7594 51
+ 5 7940
= 7941 8
+ 7594 1
+ 1 7594
= 7943 7944
spec 15 7590 1550
spec 7945 51 7946
refl 7939
law 7948
subst 7942 7938 7930 7947 7949
+ 7595 1
+ 5 7943
= 7951 7952
spec 22 7590 6380
spec 7953 51 7954
subst 7929 7939 7931 7950 7955
subst 7929 7931 7592 7937 7956
s 7591
= 1 7928
+ 7591 0
s 7960
+ 7595 0
s 7962
= 7963 193
add0 7591
law 7965
refl 7961
law 7967
subst 7964 7960 7591 7966 7968
addS 7591 0
law 7970
subst 7929 7961 7958 7969 7971
refl 7927
law 7973
subst 7959 7927 7958 7972 7974
= 666 193
= 568 1
* 7241 1
* 6580 5
= 7979 1
+ 55 238
+ 760 7297
= 7982 1
+ 1 238
+ 5 7297
= 7985 8
spec 7493 1 7494
refl 7984
law 7988
subst 7986 238 7590 7987 7989
+ 1 7297
= 7982 7991
refl 7981
law 7993
subst 7992 55 1 7003 7994
subst 7983 7984 7591 7990 7995
* 6580 1
+ 55 6944
= 7997 7998
spec 6603 112 6604
spec 7999 1 8000
subst 7980 7981 7591 7996 8001
= 568 64
refl 288
law 8004
subst 8003 283 7241 7467 8005
subst 7977 7978 7591 8002 8006
refl 444
law 8008
subst 7976 288 7591 8007 8009
subst 7926 7958 7927 7975 8010
subst 7926 7927 7592 7957 8011
refl 446
law 8013
subst 7925 444 7592 8012 8014
subst 7589 7918 7593 7923 8015
subst 7589 7593 7521 7917 8016
refl 447
law 8018
subst 7588 446 7521 8017 8019
subst 7071 7522 7084 7587 8020
subst 7071 7084 451 7517 8021
gen 8022
gen 8023
gen 8024
gen 8025
mp 456 7067 8026
intro 8027
imp 423 5773
all 8029
imp 8030 89
all 8031
imp 8032 89
imp 204 8033
all 8034
spec 8034 1 1550
spec 92 1 1550
mp 92 8036 8037
intro 8038
imp 287 5773
all 8040
imp 8041 89
all 8042
imp 8043 89
imp 379 8044
imp 8034 8045
all 8046
imp 1735 434
all 8048
imp 8049 89
all 8050
imp 8051 89
imp 97 8052
ind 8034
* 6 112
s 8055
* 8056 1
* 303 0
s 8058
= 8057 8059
imp 8060 89
all 8061
imp 8062 89
imp 1735 8063
all 8064
spec 8050 0 1550
spec 181 1 1550
imp 97 186
imp 1741 8068
spec 1872 0 1873
spec 8069 1 8070
mp 1735 8071 1550
spec 97 1 1550
mp 97 8072 8073
mp 180 8067 8074
intro 8075
dne 8076
intro 8077
gen 8078
mp 8065 8066 8079
intro 8080
intro 8081
mp 8053 8054 8082
spec 4945 5 4946
mp 102 8084 4948
mp 379 8085 1550
mp 204 1550 8086
* 4440 17
s 8088
= 5783 8089
imp 8090 89
all 8091
imp 8092 89
imp 2205 8093
all 8094
imp 8095 89
all 8096
imp 8097 89
* 384 5
= 8099 5998
imp 8100 89
all 8101
imp 8102 89
imp 8103 89
all 8104
= 113 112
imp 8106 89
all 8107
imp 8108 89
* 514 5
= 8110 6009
imp 8111 89
all 8112
imp 8113 89
imp 8114 89
all 8115
imp 8116 89
imp 5764 8117
imp 5936 8118
imp 4438 8119
imp 4431 8120
imp 4016 4488
imp 229 8122
all 8123
* 685 5
s 6034
= 8125 8126
imp 8127 89
all 8128
imp 8129 89
imp 8130 89
all 8131
imp 8132 89
imp 379 8133
imp 4569 8134
imp 8124 8135
imp 4484 8136
all 8137
= 216 519
imp 8139 89
all 8140
imp 8141 89
= 59 690
imp 8143 89
all 8144
imp 8145 89
imp 363 8146
imp 229 8147
all 8148
* 718 5
* 3684 1
s 8151
= 8150 8152
imp 8153 89
all 8154
imp 8155 89
imp 8156 89
all 8157
imp 8158 89
imp 379 8159
imp 375 8160
imp 8149 8161
imp 8142 8162
all 8163
all 8164
spec 400 112 1550
spec 8165 17 8166
spec 8138 17 8167
spec 8121 5 8168
mp 359 8169 1550
mp 371 8170 1550
spec 92 17 1550
mp 8109 8171 8172
mp 740 8173 1550
= 7 563
imp 8175 89
all 8176
imp 8177 89
* 6139 17
s 8179
= 6171 8180
imp 8181 89
all 8182
imp 8183 89
imp 8178 8184
all 8185
imp 8186 89
all 8187
imp 8188 89
= 7 841
imp 8190 89
all 8191
imp 8192 89
* 4713 1
* 4744 17
s 8195
= 8194 8196
imp 8197 89
all 8198
imp 8199 89
imp 8193 8200
all 8201
imp 8202 89
all 8203
imp 8204 89
* 127 8180
+ 8206 17
* 6139 8207
s 8208
= 6171 8209
imp 8210 89
all 8211
imp 8212 89
imp 8178 8213
all 8214
* 17 5998
+ 8216 1
spec 8203 8217 1550
* 718 1
= 8219 5
imp 8220 89
all 8221
imp 8222 89
s 6249
* 5832 8224
* 112 8224
+ 8226 5
* 4440 8227
s 8228
= 1 8209
* 6139 1
s 8231
* 127 8232
+ 8233 1
* 6139 8234
s 8235
* 6141 8232
= 8236 8237
* 4744 1
s 8239
* 5 8240
+ 8241 1
* 4744 8242
s 8243
* 4744 5
s 8245
* 8246 8240
= 8244 8247
all 8248
spec 411 4440 1550
spec 8249 112 8250
spec 8238 5 8251
refl 8229
law 8253
subst 8230 8229 8225 8252 8254
= 1 127
imp 8256 89
* 6141 8180
= 6171 8258
imp 8259 89
all 8260
imp 8261 89
* 4744 364
s 8263
= 8219 8264
imp 8265 89
all 8266
imp 8267 89
* 8264 5
= 8219 8269
imp 8270 89
all 8271
imp 8272 89
imp 8268 8273
= 6091 17
imp 8275 89
all 8276
imp 8277 89
= 6091 69
imp 8279 89
all 8280
imp 8281 89
imp 8278 8282
all 8283
* 193 512
s 8285
spec 249 8286 1550
spec 8284 5832 8287
spec 8274 8224 8288
= 8194 8264
imp 8290 89
all 8291
imp 8292 89
imp 6168 8293
spec 8294 1 1550
spec 209 127 5716
spec 252 1 1550
spec 251 127 8297
mp 8178 8298 1550
mp 3855 8296 8299
mp 8257 8300 1550
mp 878 8295 8301
mp 6175 8289 8302
mp 8262 1550 8303
intro 8304
* 4744 112
s 8306
* 8264 8307
= 8194 8308
imp 8309 89
all 8310
imp 8311 89
subst 5181 1 127 1550 5304
* 841 690
s 8314
* 8315 1
= 8316 5
imp 8317 89
all 8318
imp 8319 89
* 8224 5832
= 1 8258
* 6141 1
* 1 6141
= 8323 8324
spec 66 5832 1550
spec 8325 8224 8326
refl 8225
law 8328
subst 8322 8225 8321 8327 8329
* 3654 1
= 8331 8180
imp 8332 89
all 8333
imp 8334 89
= 8316 8307
imp 8336 89
all 8337
imp 8338 89
* 8307 5
= 8316 8340
imp 8341 89
all 8342
imp 8343 89
imp 8339 8344
* 1307 1
= 8346 17
imp 8347 89
all 8348
imp 8349 89
= 8346 69
imp 8351 89
all 8352
imp 8353 89
imp 8350 8354
all 8355
spec 249 3625 1550
spec 8356 8224 8357
spec 8345 5832 8358
* 3625 17
= 8360 8224
spec 8333 17 1550
mp 8361 8362 1550
intro 8363
mp 8335 8359 8364
subst 8320 8321 8225 8330 8365
subst 8312 127 1 8313 8366
mp 8262 1550 8367
intro 8368
mp 8257 8305 8369
intro 8370
dne 8371
subst 8223 8225 8229 8255 8372
intro 8373
gen 8374
mp 8215 8218 8375
intro 8376
mp 8205 1550 8377
intro 8378
gen 8379
mp 8102 1550 8380
intro 8381
dne 8382
mp 8189 1550 8383
intro 8384
gen 8385
mp 8105 8174 8386
intro 8387
dne 8388
mp 8098 1550 8389
intro 8390
gen 8391
mp 8032 8087 8392
intro 8393
dne 8394
intro 8395
intro 8396
gen 8397
mp 8047 8083 8398
mp 8035 8039 8399
intro 8400
intro 8401
gen 8402
gen 8403
mp 443 8028 8404
intro 8405
s 148
* 17 8407
+ 8408 5
* 112 8409
s 8410
= 8411 1
* 17 17
* 5 8413
* 1 8414
* 1 17
+ 8416 7096
+ 8415 8417
+ 51 8418
s 348
* 8420 8407
= 1 8421
= 8421 1
+ 51 7096
+ 51 8416
* 8424 8425
+ 51 7074
+ 51 7072
* 8427 8428
= 8429 1
+ 8415 7096
+ 8425 8431
* 5 7077
+ 8433 7074
+ 8428 8434
= 8435 1
+ 8416 8431
+ 51 8437
+ 7072 8434
+ 51 8439
= 8440 216
+ 8433 1
+ 7072 8442
+ 7072 1
+ 8433 8444
= 8443 8445
+ 7097 8
+ 7097 1
+ 5 8448
= 8447 8449
all 8450
spec 34 8416 1550
spec 8451 8415 8452
spec 8446 7096 8453
refl 8438
law 8455
subst 8441 8437 8418 8454 8456
+ 8428 1
+ 51 8444
= 8458 8459
+ 6599 1
= 8461 7933
all 8462
spec 23 51 1550
spec 8463 8416 8464
spec 8460 8431 8465
subst 8436 8438 8419 8457 8466
* 51 8425
* 7096 8425
+ 8468 8469
* 51 8428
* 7074 8428
+ 8471 8472
= 8473 1
+ 8425 8469
+ 8428 8472
= 8476 8458
= 8472 1
+ 7096 8415
+ 7074 1
+ 1 7074
= 8480 8481
spec 15 7096 1550
spec 8482 8415 8483
* 7096 8416
+ 7394 8485
* 7074 51
* 7074 7072
+ 8487 8488
= 8489 1
+ 7096 8485
+ 7074 8488
= 8492 8480
= 8488 1
* 1 8413
* 5 8495
* 5 7076
* 17 8497
= 8498 1
* 64 8413
spec 7403 8413 7404
* 59 8413
* 69 7076
* 1 7076
= 8503 8504
= 70 8416
spec 66 5 1550
spec 8506 1 8507
refl 8502
law 8509
subst 8505 59 64 8508 8510
= 1 8503
* 148 1
* 112 59
= 8513 8514
all 8515
spec 86 5 1550
spec 8516 1 8517
spec 84 8413 8518
subst 8512 8502 8496 8519 8510
subst 8499 8502 8500 8511 8520
subst 8499 8500 8415 8501 8521
* 17 8416
* 5 8523
* 112 7072
* 17 8525
= 8526 70
= 8525 1
* 8416 17
* 7072 1
* 5 238
= 8530 8531
spec 85 17 6941
spec 8532 17 8533
* 70 17
* 148 112
= 8536 7590
= 238 7590
spec 66 17 1550
spec 8538 1 8539
refl 8535
law 8541
subst 8537 70 8416 8540 8542
= 1 8536
spec 7333 1 7334
spec 8515 17 8545
subst 8544 8535 8523 8546 8542
subst 8528 8535 8529 8543 8547
subst 8528 8529 8495 8534 8548
refl 8524
law 8550
subst 8527 8523 8495 8549 8551
* 17 238
= 7421 8553
spec 8516 17 8517
spec 8554 8416 8555
subst 8494 8524 8496 8552 8556
subst 8494 8496 8415 8522 8557
refl 8491
law 8559
subst 8493 8485 8415 8558 8560
+ 1 8488
= 8489 8562
spec 53 7096 1550
refl 8486
law 8565
subst 8563 7394 7096 8564 8566
subst 8490 8491 8479 8561 8567
* 7074 216
+ 8487 7421
= 8569 8570
* 7099 8
* 7099 5
+ 8573 7327
= 8572 8574
all 8575
spec 74 7096 1550
spec 8576 51 8577
spec 8571 8416 8578
subst 8478 8486 8479 8568 8579
subst 8478 8479 8431 8484 8580
refl 8475
law 8582
subst 8477 8469 8431 8581 8583
+ 1 8472
= 8473 8585
= 8471 1
* 51 51
* 51 8416
+ 8588 8589
* 51 7072
+ 8588 8591
= 8592 1
+ 51 8589
+ 51 8591
= 8595 216
spec 56 8416 1550
refl 8594
law 8598
subst 8596 8589 8416 8597 8599
+ 1 8591
= 8592 8601
spec 56 51 1550
refl 8590
law 8604
subst 8602 8588 51 8603 8605
subst 8593 8594 8425 8600 8606
* 51 216
+ 8588 55
= 8608 8609
spec 7902 51 7903
spec 8610 8416 8611
subst 8587 8590 8425 8607 8612
refl 8470
law 8614
subst 8586 8468 8425 8613 8615
subst 8474 8475 8432 8584 8616
* 8427 1
+ 55 7421
= 8618 8619
spec 6603 7096 6604
spec 8620 8425 8621
subst 8430 8470 8432 8617 8622
subst 8430 8432 8419 8467 8623
* 8424 402
* 8427 8407
= 8626 8618
= 8407 1
+ 8416 51
+ 1 7072
= 8444 8630
spec 15 8416 1550
spec 8631 51 8632
s 8416
+ 7072 51
= 1 8635
= 8635 1
+ 8416 0
s 8638
+ 7072 0
s 8640
= 8641 193
add0 8416
law 8643
refl 8639
law 8645
subst 8642 8638 8416 8644 8646
addS 8416 0
law 8648
subst 8637 8639 8634 8647 8649
refl 8629
law 8651
subst 8636 8629 8634 8650 8652
= 8407 193
refl 402
law 8655
subst 8654 70 8416 8540 8656
subst 8628 8634 8629 8653 8657
subst 8628 8629 8425 8633 8658
refl 8625
law 8660
subst 8627 402 8425 8659 8661
* 1 8407
= 8421 8663
= 8420 1
+ 7096 51
spec 8482 51 8483
s 7096
+ 7074 51
= 1 8669
= 8669 1
+ 7096 0
s 8672
+ 7074 0
s 8674
= 8675 193
add0 7096
law 8677
refl 8673
law 8679
subst 8676 8672 7096 8678 8680
addS 7096 0
law 8682
subst 8671 8673 8668 8681 8683
refl 8666
law 8685
subst 8670 8666 8668 8684 8686
= 8420 193
spec 8538 5 8539
refl 407
law 8690
subst 8688 69 7096 8689 8691
subst 8665 8668 8666 8687 8692
subst 8665 8666 8424 8667 8693
refl 408
law 8695
subst 8664 407 8424 8694 8696
subst 8423 8625 8426 8662 8697
subst 8423 8426 8419 8624 8698
subst 8422 408 8419 8699 8696
+ 8418 51
+ 7072 7074
+ 8433 8702
+ 8703 51
= 8704 1
+ 51 8417
+ 8415 8706
+ 8433 216
+ 51 8442
= 8708 8709
* 17 7102
+ 8711 8
+ 8711 1
+ 5 8713
= 8712 8714
all 8715
spec 34 8415 1550
spec 8716 51 8717
spec 8710 8417 8718
+ 8417 51
+ 8415 8720
+ 8702 51
+ 8433 8722
= 8723 8442
= 8722 1
+ 8416 8424
+ 7072 216
= 8727 8459
spec 8451 51 8452
spec 8728 7096 8729
+ 8416 8666
+ 7072 8669
= 8732 8444
refl 8731
law 8734
subst 8733 8666 8424 8667 8735
+ 8702 1
+ 7072 8480
= 8737 8738
+ 7097 5
+ 8740 1
= 8741 8447
all 8742
spec 23 8416 1550
spec 8743 7096 8744
spec 8739 51 8745
subst 8725 8731 8726 8736 8746
subst 8725 8726 8706 8730 8747
refl 8721
law 8749
subst 8724 8720 8706 8748 8750
+ 8703 1
+ 8433 8737
= 8752 8753
+ 8711 5
+ 8755 1
= 8756 8712
all 8757
spec 23 8415 1550
spec 8758 8417 8759
spec 8754 51 8760
subst 8705 8721 8707 8751 8761
subst 8705 8707 8419 8719 8762
s 8418
= 1 8704
+ 8418 0
s 8766
+ 8703 0
s 8768
= 8769 193
add0 8418
law 8771
refl 8767
law 8773
subst 8770 8766 8418 8772 8774
addS 8418 0
law 8776
subst 8705 8767 8764 8775 8777
refl 8701
law 8779
subst 8765 8701 8764 8778 8780
= 8411 193
= 8410 1
* 1 7096
+ 8784 5
+ 1 8785
* 17 8786
* 5 7074
+ 8788 17
+ 5 8789
* 112 8790
= 8791 1
* 17 8785
+ 70 8793
* 112 8789
+ 148 8795
= 8796 1
+ 8416 8793
+ 7072 8795
= 8799 8444
= 8795 1
* 17 8784
+ 8802 69
* 112 8788
+ 8804 348
= 8805 1
+ 8415 69
+ 8433 348
= 8808 8442
refl 8807
law 8810
subst 8809 69 7096 8689 8811
+ 1 348
= 8805 8813
= 8804 1
* 17 7096
* 1 8816
* 5 7790
= 8818 59
= 7790 1
* 7096 17
spec 8554 17 8555
* 69 17
= 7796 7590
refl 8823
law 8825
subst 8824 69 7096 8689 8826
= 1 7796
* 348 1
* 112 70
= 8829 8830
spec 7333 5 7334
spec 8831 17 8832
subst 8828 8823 8816 8833 8826
subst 8820 8823 8821 8827 8834
subst 8820 8821 8414 8822 8835
refl 8817
law 8837
subst 8819 8816 8414 8836 8838
* 8416 7096
spec 8532 7096 8533
* 70 7096
* 148 7074
= 8843 7075
refl 8842
law 8845
subst 8844 70 8416 8540 8846
= 1 8843
spec 8515 7096 8545
subst 8848 8842 8802 8849 8846
subst 8815 8842 8840 8847 8850
subst 8815 8840 8817 8841 8851
subst 8815 8817 8415 8839 8852
refl 8803
law 8854
subst 8814 8802 8415 8853 8855
subst 8806 8807 8431 8812 8856
+ 8788 1
* 112 8858
+ 8804 238
= 8859 8860
spec 7300 8784 7301
spec 8861 5 8862
subst 8801 8803 8431 8857 8863
refl 8798
law 8865
subst 8800 8793 8431 8864 8866
+ 1 8795
= 8796 8868
refl 8794
law 8870
subst 8869 70 8416 8540 8871
subst 8797 8798 8437 8867 8872
spec 7300 1 7301
spec 6447 8785 8874
subst 8792 8794 8437 8873 8875
subst 8792 8437 8418 8454 8876
= 8410 238
= 8409 1
+ 8785 1
+ 8789 5
= 8881 1
+ 8784 13
+ 8788 8
+ 5 8858
= 8884 8885
* 17 7099
+ 8887 8
+ 8887 1
+ 5 8889
= 8888 8890
all 8891
spec 34 8784 1550
spec 8892 1 8893
spec 8886 5 8894
+ 8784 8
+ 8788 18
= 8897 8858
refl 8896
law 8899
subst 8898 8 13 6648 8900
+ 8789 1
+ 8788 25
= 8902 8903
+ 8887 5
+ 8905 1
= 8906 8888
all 8907
spec 23 8784 1550
spec 8908 5 8909
spec 8904 1 8910
subst 8882 8896 8883 8901 8911
subst 8882 8883 8786 8895 8912
= 8409 13
= 8408 1
* 5 8425
* 17 8428
= 8917 1
+ 5 8784
spec 5742 8784 5743
* 5 8416
+ 6431 8921
* 17 7072
+ 6434 8923
= 8924 1
+ 5 8921
+ 17 8923
= 8927 25
= 8923 1
* 64 17
spec 7403 17 7404
* 59 17
* 69 112
= 8933 7590
refl 8932
law 8935
subst 8934 59 64 8508 8936
= 1 8933
spec 84 17 8518
subst 8938 8932 8921 8939 8936
subst 8929 8932 8930 8937 8940
subst 8929 8930 8784 8931 8941
refl 8926
law 8943
subst 8928 8921 8784 8942 8944
+ 1 8923
= 8924 8946
refl 8922
law 8948
subst 8947 6431 5 6457 8949
subst 8925 8926 8919 8945 8950
spec 6464 8416 6465
subst 8918 8922 8919 8951 8952
subst 8918 8919 8785 8920 8953
= 8408 70
refl 403
law 8956
subst 8955 402 8425 8659 8957
subst 8915 8916 8785 8954 8958
refl 404
law 8960
subst 8914 403 8785 8959 8961
subst 8879 8880 8786 8913 8962
refl 405
law 8964
subst 8878 404 8786 8963 8965
subst 8783 8787 8418 8877 8966
refl 406
law 8968
subst 8782 405 8418 8967 8969
subst 8412 8764 8701 8781 8970
subst 8412 8701 8419 8763 8971
subst 8412 8419 408 8700 8972
gen 8973
gen 8974
gen 8975
mp 412 8406 8976
intro 8977
* 3411 5
* 3625 1
s 8980
= 8979 8981
imp 8982 89
all 8983
imp 8984 89
imp 8985 89
all 8986
imp 8987 89
= 58 364
imp 8989 89
all 8990
spec 4437 193 1550
spec 220 1 1550
mp 220 8992 8993
= 113 127
imp 8995 89
all 8996
imp 8997 89
imp 635 186
imp 4322 8999
spec 1872 17 1873
spec 9000 112 9001
+ 193 5
= 9003 17
spec 421 5 1550
+ 6 17
= 9006 1
+ 51 13
+ 168 5
= 1 9009
= 9009 1
+ 51 17
+ 9012 5
= 9013 1
+ 51 18
= 9015 216
refl 7933
law 9017
subst 9016 8 13 6648 9018
+ 9012 1
+ 51 25
= 9020 9021
spec 8463 5 8464
spec 9022 1 9023
subst 9014 7933 9008 9019 9024
= 9009 13
= 168 1
+ 5 51
spec 5742 51 5743
+ 17 51
= 1 9030
= 9030 1
+ 5 0
s 9033
+ 17 0
s 9035
= 9036 193
add0 5
law 9038
refl 9034
law 9040
subst 9037 9033 5 9039 9041
addS 5 0
law 9043
subst 9032 9034 6 9042 9044
refl 9028
law 9046
subst 9031 9028 6 9045 9047
subst 9027 9028 6599 9029 9048
refl 7
law 9050
subst 9026 6 6599 9049 9051
subst 9011 8461 9008 9025 9052
subst 9010 7 9008 9053 9051
+ 216 5
spec 8463 1 8464
spec 8462 5 9056
= 9006 42
= 6 1
+ 1 51
spec 15 1 1550
spec 14 51 9061
= 1 9028
= 9028 1
+ 1 0
s 9065
= 9034 193
add0 1
law 9068
refl 9066
law 9070
subst 9067 9065 1 9069 9071
addS 1 0
law 9073
subst 9064 9066 193 9072 9074
refl 9060
law 9076
subst 9063 9060 193 9075 9077
subst 9059 9060 216 9062 9078
refl 9003
law 9080
subst 9058 193 216 9079 9081
subst 9007 9055 9008 9057 9082
subst 9007 9008 7 9054 9083
subst 9007 7 17 1550 9084
mp 9004 9005 9085
intro 9086
mp 423 9002 9087
mp 8998 9088 1550
mp 5764 8994 9089
* 4591 5
s 8331
= 9091 9092
imp 9093 89
all 9094
imp 9095 89
imp 9096 89
all 9097
imp 9098 89
* 3411 1
* 3410 3410
* 3410 9101
s 9102
= 9100 9103
imp 9104 89
all 9105
= 216 3410
imp 9107 89
all 9108
imp 9109 89
spec 346 380 1550
= 216 568
imp 9112 89
all 9113
imp 9114 89
imp 229 9115
imp 5944 9116
spec 236 168 1550
spec 9117 364 9118
mp 5940 9119 5976
mp 4484 9120 1550
mp 9110 9111 9121
* 563 690
s 9123
* 9124 5
s 8316
= 9125 9126
imp 9127 89
all 9128
imp 9129 89
imp 9130 89
all 9131
imp 9132 89
* 561 17
* 561 4590
* 9134 9135
+ 9136 5
* 4591 9137
= 9138 9092
imp 9139 89
all 9140
imp 9141 89
* 283 5
* 283 3410
* 9143 9144
+ 9145 1
spec 9131 9146 1550
* 3411 9146
* 3625 9145
s 9149
= 9148 9150
spec 9140 9145 1550
= 9138 1
* 3411 9145
+ 9154 9100
* 4591 9136
+ 9156 9091
= 9157 1
+ 9154 9103
* 4590 4590
* 4590 9160
s 9161
+ 9156 9162
= 9163 1
* 513 9145
s 9165
+ 9154 9166
* 2600 9136
s 9168
+ 9156 9169
= 9170 1
+ 3411 513
* 9172 9145
s 9173
+ 4591 2600
* 9175 9136
s 9176
* 1 9136
s 9178
= 9177 9179
= 1 3654
= 3654 1
+ 283 168
* 9183 512
s 9184
+ 561 283
* 9186 519
s 9187
= 9188 1
+ 3410 513
s 9190
= 1 9175
+ 4591 1
+ 4590 1
s 9194
= 9193 9195
spec 11 3410 1550
spec 9196 513 9197
refl 9172
law 9199
subst 9192 9172 9191 9198 9200
= 9188 193
* 9186 1
+ 571 288
= 9203 9204
+ 563 5
* 9206 1
+ 5177 59
= 9207 9208
all 9209
spec 80 283 1550
spec 9210 168 9211
spec 9205 512 9212
refl 9185
law 9214
subst 9202 9184 9190 9213 9215
subst 9189 9191 9172 9201 9216
* 1 519
s 9218
= 3654 9219
+ 283 17
s 9221
= 1 9186
addS 283 17
law 9224
refl 9183
law 9226
subst 9223 9183 9222 9225 9227
= 563 193
+ 561 112
= 1 9230
refl 9221
law 9232
subst 9231 9221 127 1550 9233
refl 561
law 9235
subst 9229 127 9221 9234 9236
subst 6611 9222 9183 9228 9237
refl 3625
law 9239
subst 9220 561 9183 9238 9240
subst 9182 9185 9172 9217 9241
subst 9181 3625 9172 9242 9240
refl 9174
law 9244
subst 9180 9172 3625 9243 9245
+ 9154 9165
s 9247
+ 9156 9168
s 9249
= 9250 193
= 1 9176
* 9175 1
* 4591 1
* 2600 1
+ 9254 9255
= 9253 9256
+ 9124 5
* 9258 1
* 9124 1
+ 9260 59
= 9259 9261
all 9262
spec 80 3411 1550
spec 9263 513 9264
spec 9257 9145 9265
refl 9173
law 9267
subst 9252 9173 9247 9266 9268
refl 9248
law 9270
subst 9251 9247 9173 9269 9271
addS 9154 9165
law 9273
subst 9171 9248 9174 9272 9274
subst 9171 9174 9150 9246 9275
+ 9156 193
= 9163 9277
= 1 9168
= 9168 1
* 168 9143
* 512 9144
* 9281 9282
* 519 9135
* 1 9284
= 9285 9161
* 283 9134
= 1 9287
= 9287 1
* 283 780
* 283 17
* 561 9291
= 9292 571
refl 9290
law 9294
subst 9293 780 512 1550 9295
+ 8788 7072
+ 7096 9297
+ 5 9298
= 1 9292
= 9292 1
+ 5 7096
* 7241 9302
* 6580 7079
= 9304 1
+ 9302 9297
+ 7079 1
+ 17 8480
= 9307 9308
spec 6337 7096 6338
spec 9309 9297 9310
* 51 9302
* 112 9302
+ 9312 9313
* 51 7079
* 127 7079
+ 9315 9316
= 9317 1
+ 9302 9313
+ 7079 9316
= 9320 9307
= 9316 1
+ 7072 8788
+ 1 7097
= 8448 9324
spec 15 7072 1550
spec 9325 8788 9326
* 112 7096
+ 148 9328
* 127 7074
+ 146 9330
= 9331 1
+ 7072 9328
+ 7097 9330
= 9334 8448
= 9330 1
* 5 348
* 17 879
= 9338 70
refl 9337
law 9340
subst 9339 348 7074 7495 9341
* 7072 17
* 7097 1
* 17 6944
= 9344 9345
spec 8516 112 8517
spec 9346 17 9347
* 148 17
* 146 112
= 9350 7590
refl 9349
law 9352
subst 9351 148 7072 7831 9353
= 1 9350
* 146 1
* 127 70
= 9356 9357
spec 7806 5 7807
spec 9358 17 9359
subst 9355 9349 9328 9360 9353
subst 9336 9349 9343 9354 9361
subst 9336 9343 9337 9348 9362
subst 9336 9337 8788 9342 9363
refl 9333
law 9365
subst 9335 9328 8788 9364 9366
+ 1 9330
= 9331 9368
refl 9329
law 9370
subst 9369 148 7072 7831 9371
subst 9332 9333 9323 9367 9372
* 127 25
+ 146 6944
= 9374 9375
* 364 8
+ 6946 6596
= 9377 9378
all 9379
spec 74 112 1550
spec 9380 5 9381
spec 9376 7096 9382
subst 9322 9329 9323 9373 9383
subst 9322 9323 9297 9327 9384
refl 9319
law 9386
subst 9321 9313 9297 9385 9387
+ 1 9316
= 9317 9389
= 9315 1
* 51 7096
+ 760 9392
+ 5955 7877
= 9394 1
+ 5 9392
+ 17 7877
= 9397 25
spec 56 7096 1550
refl 9396
law 9400
subst 9398 9392 7096 9399 9401
+ 1 7877
= 9394 9403
refl 9393
law 9405
subst 9404 760 5 7891 9406
subst 9395 9396 9302 9402 9407
spec 7898 7096 7904
subst 9391 9393 9302 9408 9409
refl 9314
law 9411
subst 9390 9312 9302 9410 9412
subst 9318 9319 9306 9388 9413
spec 7999 9302 8000
subst 9305 9314 9306 9414 9415
subst 9305 9306 9299 9311 9416
* 7241 780
* 6580 9291
= 9419 7997
= 9291 1
* 9012 5
* 7241 17
= 9423 1
+ 760 69
+ 5955 348
= 9426 1
+ 5 69
+ 17 348
= 9429 25
refl 9428
law 9431
subst 9430 69 7096 8689 9432
= 9426 8813
refl 9425
law 9435
subst 9434 760 5 7891 9436
subst 9427 9428 9302 9433 9437
= 7978 7981
spec 6603 17 6604
spec 9439 5 9440
subst 9424 9425 9302 9438 9441
= 9291 8416
= 283 1
spec 4133 51 4134
= 1 7449
= 7449 1
= 7454 193
add0 17
law 9449
refl 9036
law 9451
subst 9448 9035 17 9450 9452
addS 17 0
law 9454
subst 9447 9036 168 9453 9455
refl 9030
law 9457
subst 9446 9030 168 9456 9458
subst 9444 9030 9012 9445 9459
refl 780
law 9461
subst 9443 168 9012 9460 9462
subst 9421 9422 9302 9442 9463
refl 9418
law 9465
subst 9420 780 9302 9464 9466
* 1 9291
= 9292 9468
subst 9469 283 7241 7467 9295
subst 9301 9418 9303 9467 9470
subst 9301 9303 9299 9417 9471
subst 9300 9290 9299 9472 9295
+ 5 7072
* 9012 9474
+ 17 7097
* 7241 9476
= 9477 1
+ 7096 8788
+ 9474 9479
+ 7074 8887
+ 9476 9481
= 9482 1
+ 7072 9479
+ 5 9484
+ 7097 9481
+ 17 9486
= 9487 25
= 9486 1
+ 7096 9323
+ 7097 8887
+ 7074 9491
= 9492 8480
refl 9490
law 9494
subst 9493 9323 9297 9327 9495
+ 7097 8480
+ 7074 8448
= 9497 9498
+ 7212 8
+ 7212 1
+ 5 9501
= 9500 9502
all 9503
spec 34 7072 1550
spec 9504 7096 9505
spec 9499 8788 9506
subst 9489 9490 9298 9496 9507
refl 9485
law 9509
subst 9488 9484 9298 9508 9510
+ 9476 1
+ 17 8448
= 9512 9513
spec 6337 7072 6338
spec 9514 9479 9515
subst 9483 9485 9299 9511 9516
* 51 9474
* 17 9474
+ 9518 9519
* 51 9476
* 112 9476
+ 9521 9522
= 9523 1
+ 9474 9519
+ 9476 9522
= 9526 9512
= 9522 1
+ 69 8923
* 112 7097
+ 348 9530
= 9531 1
+ 7096 8923
+ 7074 9530
= 9534 8480
= 9530 1
* 7096 112
spec 8554 112 8555
* 348 127
= 9539 6936
refl 8933
law 9541
subst 9540 69 7096 8689 9542
= 1 9539
spec 8831 112 8832
subst 9544 8933 8923 9545 9542
subst 9536 8933 9537 9543 9546
subst 9536 9537 8788 9538 9547
refl 9533
law 9549
subst 9535 8923 8788 9548 9550
+ 1 9530
= 9531 9552
refl 9529
law 9554
subst 9553 69 7096 8689 9555
subst 9532 9533 9479 9551 9556
* 112 25
+ 348 238
= 9558 9559
spec 7300 5 7301
spec 9560 7072 9561
subst 9528 9529 9479 9557 9562
refl 9525
law 9564
subst 9527 9519 9479 9563 9565
+ 1 9522
= 9523 9567
= 9521 1
+ 760 8591
* 51 7097
+ 5955 9571
= 9572 1
+ 5 8591
+ 17 9571
= 9575 25
spec 56 7072 1550
refl 9574
law 9578
subst 9576 8591 7072 9577 9579
+ 1 9571
= 9572 9581
refl 9570
law 9583
subst 9582 760 5 7891 9584
subst 9573 9574 9474 9580 9585
spec 7898 7072 7904
subst 9569 9570 9474 9586 9587
refl 9520
law 9589
subst 9568 9518 9474 9588 9590
subst 9524 9525 9480 9566 9591
spec 9439 9474 9440
subst 9478 9520 9480 9592 9593
subst 9478 9480 9299 9517 9594
* 9012 9143
* 7241 9134
= 9597 7978
= 9134 1
* 7241 5
* 6580 17
= 9601 1
+ 760 148
+ 5955 146
= 9604 1
+ 5 148
+ 17 146
= 9607 25
refl 9606
law 9609
subst 9608 148 7072 7831 9610
+ 1 146
= 9604 9612
refl 9603
law 9614
subst 9613 760 5 7891 9615
subst 9605 9606 9474 9611 9616
spec 7999 5 8000
subst 9602 9603 9474 9617 9618
= 9134 8416
refl 9143
law 9621
subst 9620 283 7241 7467 9622
subst 9599 9600 9474 9619 9623
refl 9596
law 9625
subst 9598 9143 9474 9624 9626
* 1 9134
= 9287 9628
refl 9281
law 9630
subst 9629 168 9012 9460 9631
subst 9289 9596 9475 9627 9632
subst 9289 9475 9299 9595 9633
subst 9289 9299 9290 9473 9634
subst 9289 9290 3410 9296 9635
subst 9288 9281 3410 9636 9631
* 4590 1
= 9638 9161
= 1 9284
= 9284 1
* 512 283
* 9642 3410
* 519 561
* 9644 4590
* 1 4590
= 9645 9646
* 519 1
= 9648 9218
spec 66 512 1550
spec 9649 283 9650
refl 9643
law 9652
subst 9647 9642 3410 9651 9653
= 1 9645
* 9644 1
* 519 571
= 9656 9657
* 690 5
* 9659 1
* 690 59
= 9660 9661
all 9662
spec 86 512 1550
spec 9663 283 9664
spec 9658 3410 9665
subst 9655 9643 9282 9666 9653
subst 9641 9643 9101 9654 9667
refl 9282
law 9669
subst 9640 9282 9101 9668 9670
refl 9102
law 9672
subst 9639 9101 9282 9671 9673
subst 9286 3410 9281 9637 9674
* 9134 1
* 2600 9676
* 9287 9648
= 9677 9678
* 3584 59
* 690 1
* 568 9681
= 9680 9682
all 9683
* 5173 59
* 3810 70
= 9685 9686
all 9687
all 9688
spec 354 168 1550
spec 9689 512 9690
spec 9684 9143 9691
spec 9679 9144 9692
subst 9280 9283 9102 9675 9693
refl 9165
law 9695
subst 9279 9165 9102 9694 9696
refl 9159
law 9698
subst 9278 9102 9165 9697 9699
subst 9164 9167 9150 9276 9700
+ 9156 1
= 9157 9702
refl 9155
law 9704
subst 9703 9100 9103 1550 9705
subst 9158 9159 9150 9701 9706
+ 9136 1
* 4591 9708
+ 9156 9254
= 9709 9710
* 9124 8
+ 9125 9260
= 9712 9713
all 9714
spec 74 3411 1550
spec 9715 9145 9716
spec 9711 1 9717
subst 9153 9155 9150 9707 9718
mp 9151 9152 9719
intro 9720
mp 9142 9147 9721
intro 9722
mp 9133 1550 9723
intro 9724
gen 9725
mp 9106 9122 9726
intro 9727
dne 9728
mp 9099 1550 9729
intro 9730
gen 9731
mp 8991 9090 9732
intro 9733
dne 9734
mp 8988 1550 9735
intro 9736
gen 9737
mp 378 1550 9738
intro 9739
dne 9740
intro 9741
intro 9742
intro 9743
intro 9744
gen 9745
gen 9746
gen 9747
gen 9748
mp 401 8978 9749
intro 9750
* 879 69
= 9752 1
* 112 83
* 112 69
* 127 9755
= 9756 1
* 112 7402
* 146 148
= 1 9759
spec 9358 70 9359
refl 350
law 9762
subst 9760 350 9758 9761 9763
= 9756 6944
= 9755 1
* 17 148
= 1 9767
= 9767 1
= 9767 70
refl 7402
law 9771
subst 9770 70 8416 8540 9772
subst 9769 8921 8784 8942 9773
subst 9768 7402 8784 9774 9772
* 17 64
= 9328 1
* 1 69
= 9337 59
refl 9778
law 9780
subst 9779 69 7096 8689 9781
* 8416 5
spec 8532 5 8533
* 70 5
= 9349 8416
refl 9785
law 9787
subst 9786 70 8416 8540 9788
= 1 9349
spec 8515 5 8545
subst 9790 9785 9776 9791 9788
subst 9777 9785 9783 9789 9792
subst 9777 9783 9778 9784 9793
subst 9777 9778 8784 9782 9794
= 9755 238
refl 83
law 9797
subst 9796 59 64 8508 9798
subst 9766 9776 8784 9795 9799
subst 9766 8784 7402 9775 9800
refl 9754
law 9802
subst 9765 83 7402 9801 9803
subst 9757 9758 350 9764 9804
spec 7805 59 7808
subst 9753 9754 350 9805 9806
gen 9807
gen 9808
gen 9809
gen 9810
mp 355 9751 9811
intro 9812
spec 337 1 1550
mp 229 9814 1550
* 168 1
* 17 8413
s 9817
= 9816 9818
imp 9819 89
all 9820
imp 9821 89
s 59
* 6 9823
= 9824 341
spec 9820 9823 1550
s 64
* 193 9827
* 1 1
* 1 9829
s 9830
= 9828 9831
subst 3143 5 193 1550 3145
s 6
* 6 5
s 9835
* 9834 9836
= 9837 1
+ 9829 9830
+ 9829 9839
+ 9829 9840
+ 1 9841
+ 1 9842
+ 1 9843
+ 51 9844
+ 51 9845
* 193 193
* 193 9847
s 9848
* 6 6
* 6 9850
s 9851
= 1 9852
= 9852 1
+ 9845 51
+ 339 340
+ 339 9856
+ 339 9857
+ 5 9858
+ 5 9859
+ 5 9860
+ 51 9861
+ 9862 51
= 9863 1
+ 9844 51
+ 51 9865
+ 9861 51
+ 51 9867
= 9868 216
= 9867 1
+ 51 9843
+ 1 9871
spec 7934 9843 7936
+ 9843 51
+ 1 9874
+ 9860 51
+ 5 9876
= 9877 8
= 9876 1
+ 51 9842
+ 1 9880
spec 7934 9842 7936
+ 9842 51
+ 1 9883
+ 9859 51
+ 5 9885
= 9886 8
= 9885 1
+ 51 9841
+ 1 9889
spec 7934 9841 7936
+ 9841 51
+ 1 9892
+ 9858 51
+ 5 9894
= 9895 8
= 9894 1
+ 51 9840
+ 9829 9898
+ 339 216
+ 339 1
+ 51 9901
= 9900 9902
+ 8413 8
+ 8413 1
+ 5 9905
= 9904 9906
all 9907
spec 34 9829 1550
spec 9908 51 9909
spec 9903 9840 9910
+ 9840 51
+ 9829 9912
+ 9857 51
+ 339 9914
= 9915 9901
= 9914 1
+ 51 9839
+ 9829 9918
spec 9903 9839 9910
+ 9839 51
+ 9829 9921
+ 9856 51
+ 339 9923
= 9924 9901
= 9923 1
+ 51 9830
+ 9829 9927
spec 9903 9830 9910
+ 9830 51
+ 9829 9930
+ 340 51
+ 339 9932
= 9933 9901
+ 340 1
+ 1 340
= 9935 9936
spec 15 9830 1550
spec 9937 51 9938
refl 9931
law 9940
subst 9934 9930 9927 9939 9941
+ 9856 1
+ 339 9935
= 9943 9944
+ 8413 5
+ 9946 1
= 9947 9904
all 9948
spec 23 9829 1550
spec 9949 9830 9950
spec 9945 51 9951
subst 9926 9931 9928 9942 9952
subst 9926 9928 9918 9929 9953
refl 9922
law 9955
subst 9925 9921 9918 9954 9956
+ 9857 1
+ 339 9943
= 9958 9959
spec 9949 9839 9950
spec 9960 51 9961
subst 9917 9922 9919 9957 9962
subst 9917 9919 9898 9920 9963
refl 9913
law 9965
subst 9916 9912 9898 9964 9966
+ 9858 1
+ 339 9958
= 9968 9969
spec 9949 9840 9950
spec 9970 51 9971
subst 9897 9913 9899 9967 9972
subst 9897 9899 9889 9911 9973
refl 9893
law 9975
subst 9896 9892 9889 9974 9976
+ 9859 1
+ 5 9968
= 9978 9979
spec 22 9841 6380
spec 9980 51 9981
subst 9888 9893 9890 9977 9982
subst 9888 9890 9880 9891 9983
refl 9884
law 9985
subst 9887 9883 9880 9984 9986
+ 9860 1
+ 5 9978
= 9988 9989
spec 22 9842 6380
spec 9990 51 9991
subst 9879 9884 9881 9987 9992
subst 9879 9881 9871 9882 9993
refl 9875
law 9995
subst 9878 9874 9871 9994 9996
+ 9861 1
+ 5 9988
= 9998 9999
spec 22 9843 6380
spec 10000 51 10001
subst 9870 9875 9872 9997 10002
subst 9870 9872 9845 9873 10003
refl 9866
law 10005
subst 9869 9865 9845 10004 10006
+ 9862 1
+ 51 9998
= 10008 10009
spec 8463 9844 8464
spec 10010 51 10011
subst 9864 9866 9846 10007 10012
s 9845
= 1 9863
+ 9845 0
s 10016
+ 9862 0
s 10018
= 10019 193
add0 9845
law 10021
refl 10017
law 10023
subst 10020 10016 9845 10022 10024
addS 9845 0
law 10026
subst 9864 10017 10014 10025 10027
refl 9855
law 10029
subst 10015 9855 10014 10028 10030
= 9852 193
= 9851 1
+ 1 9829
+ 1 10034
+ 51 10035
* 216 10036
+ 5 339
+ 5 10038
+ 51 10039
* 6599 10040
= 10041 1
+ 1 9840
+ 10036 10043
+ 5 9857
+ 10040 10045
= 10046 1
+ 10035 10043
+ 51 10048
+ 10039 10045
+ 51 10050
= 10051 216
= 10050 1
+ 10034 10043
+ 1 10054
+ 10038 10045
+ 5 10056
= 10057 8
= 10056 1
+ 9829 10043
+ 1 10060
+ 339 10045
+ 5 10062
= 10063 8
+ 339 8
+ 5 9901
= 10065 10066
spec 9908 1 9909
spec 10067 9840 10068
refl 10061
law 10070
subst 10064 10060 9842 10069 10071
+ 10038 1
= 10073 10066
spec 22 9829 6380
spec 10074 10043 10075
subst 10059 10061 9843 10072 10076
refl 10055
law 10078
subst 10058 10054 9843 10077 10079
+ 10039 1
+ 5 10073
= 10081 10082
spec 22 10034 6380
spec 10083 10043 10084
subst 10053 10055 9844 10080 10085
refl 10049
law 10087
subst 10052 10048 9844 10086 10088
+ 10040 1
+ 51 10081
= 10090 10091
spec 8463 10035 8464
spec 10092 10043 10093
subst 10047 10049 9845 10089 10094
* 51 10036
* 1 10036
+ 10096 10097
* 51 10040
* 5 10040
+ 10099 10100
= 10101 1
+ 10036 10097
+ 10040 10100
= 10104 10090
= 10100 1
* 1 10035
+ 52 10107
* 5 10039
+ 6431 10109
= 10110 1
+ 1 10107
+ 5 10109
= 10113 8
= 10109 1
* 1 10034
+ 9829 10116
* 5 10038
+ 339 10118
= 10119 9901
* 5 8
+ 339 59
= 10121 10122
spec 73 1 6485
spec 10123 9829 10124
refl 10117
law 10126
subst 10120 10116 9839 10125 10127
spec 10123 10034 10124
subst 10115 10117 9840 10128 10129
refl 10112
law 10131
subst 10114 10107 9840 10130 10132
+ 1 10109
= 10110 10134
refl 10108
law 10136
subst 10135 52 1 6493 10137
subst 10111 10112 10043 10133 10138
spec 6500 10035 6501
subst 10106 10108 10043 10139 10140
refl 10103
law 10142
subst 10105 10097 10043 10141 10143
+ 1 10100
= 10101 10145
= 10099 1
* 51 10035
+ 8588 10148
* 51 10039
+ 8588 10150
= 10151 1
+ 51 10148
+ 51 10150
= 10154 216
= 10150 1
* 51 10034
+ 55 10157
* 51 10038
+ 760 10159
= 10160 1
+ 1 10157
+ 5 10159
= 10163 8
= 10159 1
* 51 9829
+ 55 10166
* 51 339
+ 760 10168
= 10169 1
+ 1 10166
+ 5 10168
= 10172 8
spec 56 9829 1550
refl 10171
law 10175
subst 10173 10166 9829 10174 10176
+ 1 10168
= 10169 10178
refl 10167
law 10180
subst 10179 55 1 7003 10181
subst 10170 10171 10034 10177 10182
spec 7902 1 7903
spec 7901 9829 10184
subst 10165 10167 10034 10183 10185
refl 10162
law 10187
subst 10164 10157 10034 10186 10188
+ 1 10159
= 10160 10190
refl 10158
law 10192
subst 10191 55 1 7003 10193
subst 10161 10162 10035 10189 10194
spec 7901 10034 10184
subst 10156 10158 10035 10195 10196
refl 10153
law 10198
subst 10155 10148 10035 10197 10199
+ 1 10150
= 10151 10201
refl 10149
law 10203
subst 10202 8588 51 8603 10204
subst 10152 10153 10036 10200 10205
spec 8610 10035 8611
subst 10147 10149 10036 10206 10207
refl 10098
law 10209
subst 10146 10096 10036 10208 10210
subst 10102 10103 10044 10144 10211
spec 6603 1 6604
spec 6602 10036 10213
subst 10042 10098 10044 10212 10214
subst 10042 10044 9845 10095 10215
* 216 9847
* 6599 9850
= 10218 6600
= 9850 1
* 216 216
* 6599 6599
= 10222 1
+ 216 10034
spec 8462 10034 9056
* 1 216
+ 8608 10226
* 51 6599
* 5 6599
+ 10228 10229
= 10230 1
+ 216 10226
+ 6599 10229
= 10233 8461
= 10229 1
+ 52 9829
+ 6431 339
+ 1 339
= 10237 10238
refl 10236
law 10240
subst 10239 52 1 6493 10241
spec 6500 1 6501
subst 10235 10236 10034 10242 10243
refl 10232
law 10245
subst 10234 10226 10034 10244 10246
+ 1 10229
= 10230 10248
= 10228 1
+ 8588 760
= 10251 1
+ 51 55
+ 51 760
= 10254 216
refl 10253
law 10256
subst 10255 55 1 7003 10257
+ 1 760
= 10251 10259
refl 8609
law 10261
subst 10260 8588 51 8603 10262
subst 10252 10253 216 10258 10263
spec 8610 1 8611
subst 10250 8609 216 10264 10265
refl 10227
law 10267
subst 10249 8608 216 10266 10268
subst 10231 10232 10224 10247 10269
spec 6602 216 10213
subst 10223 10227 10224 10270 10271
subst 10223 10224 10036 10225 10272
* 216 193
* 6599 6
= 10275 6600
refl 10274
law 10277
subst 10276 193 216 9079 10278
* 1 6
= 9850 10280
refl 9847
law 10282
subst 10281 193 216 9079 10283
subst 10220 10274 10221 10279 10284
subst 10220 10221 10036 10273 10285
refl 10217
law 10287
subst 10219 9847 10036 10286 10288
* 1 9850
= 9851 10290
refl 9848
law 10292
subst 10291 193 216 9079 10293
subst 10033 10217 10037 10289 10294
subst 10033 10037 9845 10216 10295
refl 9849
law 10297
subst 10032 9848 9845 10296 10298
subst 9854 10014 9855 10031 10299
subst 9854 9855 9846 10013 10300
subst 9853 9849 9846 10301 10298
+ 51 216
+ 51 10034
* 10303 10304
+ 51 6599
+ 51 10038
* 10306 10307
= 10308 1
+ 1 10043
+ 51 10310
+ 10304 10311
+ 5 10045
+ 51 10313
+ 10307 10314
= 10315 1
+ 10034 10311
+ 51 10317
+ 10038 10314
+ 51 10319
= 10320 216
= 10319 1
+ 9829 10311
+ 1 10323
+ 339 10314
+ 5 10325
= 10326 8
= 10325 1
+ 9829 10310
+ 51 10329
+ 339 10313
+ 51 10331
= 10332 216
= 10331 1
spec 10067 10043 10068
subst 10334 10061 9843 10072 10335
refl 10330
law 10337
subst 10333 10329 9843 10336 10338
spec 9903 10310 9910
subst 10328 10330 9871 10339 10340
refl 10324
law 10342
subst 10327 10323 9871 10341 10343
spec 10074 10311 10075
subst 10322 10324 9872 10344 10345
subst 10322 9872 9845 9873 10346
refl 10318
law 10348
subst 10321 10317 9845 10347 10349
+ 10307 1
+ 51 10073
= 10351 10352
spec 8463 10034 8464
spec 10353 10311 10354
subst 10316 10318 9846 10350 10355
* 51 10304
* 216 10304
+ 10357 10358
* 51 10307
* 6599 10307
+ 10360 10361
= 10362 1
+ 10304 10358
+ 10307 10361
= 10365 10351
= 10361 1
+ 1 9839
+ 10304 10368
+ 5 9856
+ 10307 10370
= 10371 1
+ 10034 10368
+ 51 10373
+ 10038 10370
+ 51 10375
= 10376 216
= 10375 1
+ 9829 10368
+ 1 10379
+ 339 10370
+ 5 10381
= 10382 8
spec 10067 9839 10068
refl 10380
law 10385
subst 10383 10379 10043 10384 10386
spec 10074 10368 10075
subst 10378 10380 10310 10387 10388
refl 10374
law 10390
subst 10377 10373 10310 10389 10391
spec 10353 10368 10354
subst 10372 10374 10311 10392 10393
* 1 10304
+ 10357 10395
* 5 10307
+ 10360 10397
= 10398 1
+ 10304 10395
+ 10307 10397
= 10401 10351
= 10397 1
+ 52 10116
+ 6431 10118
= 10405 1
+ 1 10116
+ 5 10118
= 10408 8
refl 10407
law 10410
subst 10409 10116 9839 10125 10411
+ 1 10118
= 10405 10413
refl 10404
law 10415
subst 10414 52 1 6493 10416
subst 10406 10407 10368 10412 10417
spec 6500 10034 6501
subst 10403 10404 10368 10418 10419
refl 10400
law 10421
subst 10402 10395 10368 10420 10422
+ 1 10397
= 10398 10424
= 10360 1
+ 8588 10157
+ 8588 10159
= 10428 1
+ 51 10157
+ 51 10159
= 10431 216
refl 10430
law 10433
subst 10432 10157 10034 10186 10434
= 10428 10190
refl 10427
law 10437
subst 10436 8588 51 8603 10438
subst 10429 10430 10304 10435 10439
spec 8610 10034 8611
subst 10426 10427 10304 10440 10441
refl 10396
law 10443
subst 10425 10357 10304 10442 10444
subst 10399 10400 10369 10423 10445
spec 6602 10304 10213
subst 10367 10396 10369 10446 10447
subst 10367 10369 10311 10394 10448
refl 10364
law 10450
subst 10366 10358 10311 10449 10451
+ 1 10361
= 10362 10453
refl 10359
law 10455
subst 10454 10357 10304 10442 10456
subst 10363 10364 10312 10452 10457
* 10306 1
+ 55 6600
= 10459 10460
spec 6603 216 6604
spec 10461 10304 10462
subst 10309 10359 10312 10458 10463
subst 10309 10312 9846 10356 10464
* 193 1
s 10466
* 10303 10467
* 10306 9836
= 10469 10459
= 9836 1
+ 10034 51
+ 10038 51
= 10473 1
+ 51 9829
+ 1 10475
spec 7934 9829 7936
+ 9829 51
+ 1 10478
+ 339 51
+ 5 10480
= 10481 8
= 9901 10238
spec 15 9829 1550
spec 10483 51 10484
refl 10479
law 10486
subst 10482 10478 10475 10485 10487
spec 10074 51 10075
subst 10474 10479 10476 10488 10489
subst 10474 10476 10304 10477 10490
s 10034
= 1 10473
+ 10034 0
s 10494
+ 10038 0
s 10496
= 10497 193
add0 10034
law 10499
refl 10495
law 10501
subst 10498 10494 10034 10500 10502
addS 10034 0
law 10504
subst 10474 10495 10492 10503 10505
refl 10472
law 10507
subst 10493 10472 10492 10506 10508
= 9836 193
= 9835 1
* 216 1
* 6599 5
= 10513 1
+ 55 9829
+ 760 339
= 10516 10238
refl 10515
law 10518
subst 10517 55 1 7003 10519
spec 6602 1 10213
subst 10514 10515 10034 10520 10521
= 9835 64
refl 10466
law 10524
subst 10523 193 216 9079 10525
subst 10511 10512 10034 10522 10526
refl 10467
law 10528
subst 10510 10466 10034 10527 10529
subst 10471 10492 10472 10509 10530
subst 10471 10472 10304 10491 10531
refl 10468
law 10533
subst 10470 10467 10304 10532 10534
* 1 9836
= 9837 10536
s 193
= 9834 1
+ 216 51
+ 6599 51
= 10541 1
+ 51 9060
+ 51 9028
= 10544 216
refl 10543
law 10546
subst 10545 9060 216 9062 10547
spec 8462 51 9056
subst 10542 10543 10303 10548 10549
s 216
= 1 10541
+ 216 0
s 10553
+ 6599 0
s 10555
= 10556 193
add0 216
law 10558
refl 10554
law 10560
subst 10557 10553 216 10559 10561
addS 216 0
law 10563
subst 10542 10554 10551 10562 10564
refl 10540
law 10566
subst 10552 10540 10551 10565 10567
= 9834 193
refl 10538
law 10570
subst 10569 193 216 9079 10571
subst 10539 10551 10540 10568 10572
subst 10539 10540 10303 10550 10573
* 10538 10467
refl 10575
law 10576
subst 10537 10538 10303 10574 10577
subst 9838 10468 10305 10535 10578
subst 9838 10305 9846 10465 10579
subst 9838 9846 9849 10302 10580
subst 9832 193 5 9833 10581
mp 9825 9826 10582
intro 10583
mp 9822 1550 10584
intro 10585
gen 10586
mp 196 9815 10587
intro 10588
dne 10589
intro 10590
gen 10591
mp 347 9813 10592
intro 10593
spec 198 1 1550
= 0 1
imp 10596 89
imp 229 10597
spec 189 0 1550
spec 10598 1 10599
mp 229 10600 1550
subst 5181 1 0 1550 5304
mp 10596 10601 10602
intro 10603
mp 192 10595 10604
intro 10605
gen 10606
mp 338 10594 10607
intro 10608
imp 316 89
all 10610
= 4966 17
imp 10612 89
all 10613
imp 10614 89
imp 10615 89
imp 616 10616
imp 10617 89
imp 10618 89
all 10619
imp 10620 89
* 193 5
spec 300 10622 1550
spec 10621 17 10623
imp 624 89
all 10625
imp 10626 89
spec 10625 1 1550
imp 4973 624
* 381 1
+ 10630 5
= 10631 512
imp 10632 89
all 10633
imp 10634 89
imp 10635 89
imp 2769 10636
imp 10637 89
imp 10638 2778
all 10639
= 309 519
imp 10641 89
all 10642
imp 10643 89
imp 10644 89
imp 307 10645
imp 10646 89
= 519 318
imp 10648 89
all 10649
imp 10650 89
imp 10651 89
imp 307 10652
imp 10653 89
imp 10647 10654
all 10655
all 10656
spec 329 112 1550
spec 10657 17 10658
spec 10640 5 10659
spec 10629 1 10660
mp 316 10661 1550
mp 325 10628 10662
intro 10663
mp 10627 1550 10664
intro 10665
gen 10666
mp 10611 10624 10667
intro 10668
dne 10669
gen 10670
gen 10671
gen 10672
mp 336 10609 10673
intro 10674
mp 315 1550 5112
intro 10676
dne 10677
mp 307 1550 10678
mp 313 1550 1550
intro 10680
intro 10681
mp 315 1550 10682
intro 10683
dne 10684
spec 464 1 1550
= 1 5125
subst 10687 309 127 1550 5136
subst 3377 309 318 5137 10688
mp 319 10686 10689
intro 10690
mp 466 1550 10691
intro 10692
gen 10693
mp 312 10685 10694
intro 10695
dne 10696
mp 322 10679 10697
intro 10698
intro 10699
gen 10700
gen 10701
gen 10702
gen 10703
mp 330 10675 10704
intro 10705
= 289 168
imp 10707 89
all 10708
imp 10709 89
imp 10710 89
imp 287 10711
imp 10712 89
imp 10713 89
all 10714
imp 10715 89
imp 299 10716
all 10717
+ 9816 5
= 10719 0
imp 10720 89
all 10721
imp 10722 89
imp 10723 89
imp 1713 10724
imp 10725 89
imp 10726 89
all 10727
imp 10728 89
ind 299
+ 58 0
= 10731 0
imp 10732 89
all 10733
imp 10734 89
imp 10735 89
imp 220 10736
imp 10737 89
spec 10727 0 1550
mp 220 1550 8993
* 193 0
+ 10741 0
= 10742 0
spec 10733 0 1550
* 6 0
+ 10745 0
= 10746 1
mul0 193
law 10748
add0 10741
law 10750
subst 10747 10741 0 10749 10751
mp 10743 10744 10752
intro 10753
mp 10735 10740 10754
intro 10755
mp 10738 10739 10756
intro 10757
mp 10729 10730 10758
+ 571 5
= 10760 283
imp 10761 89
all 10762
imp 10763 89
imp 10764 89
imp 2205 10765
imp 10766 89
imp 10767 89
all 10768
imp 10769 89
mp 293 1550 1550
intro 10771
intro 10772
mp 295 1550 10773
intro 10774
dne 10775
+ 5177 5
= 10777 561
imp 10778 89
all 10779
imp 10780 89
imp 10781 89
imp 8178 10782
imp 10783 89
imp 10784 89
all 10785
imp 10786 89
= 6 283
imp 10788 89
+ 783 1
= 10790 561
imp 10791 89
all 10792
imp 10793 89
+ 571 168
= 10795 283
imp 10796 89
all 10797
imp 10798 89
imp 10799 89
imp 10794 10800
imp 10801 89
spec 10785 6 1550
imp 9027 89
s 283
+ 10805 1
= 10806 5
imp 10807 89
all 10808
imp 10809 89
imp 10804 10810
imp 1822 10811
spec 210 6 1550
spec 10812 283 10813
mp 4343 10814 1550
mp 10789 10815 1550
mp 10794 1550 10816
+ 288 6
= 10818 168
spec 10797 1 1550
+ 568 168
= 10821 1
s 289
s 5159
= 10824 193
refl 10823
law 10826
subst 10825 289 17 1550 10827
addS 288 5
law 10829
subst 10822 10823 168 10828 10830
mp 10819 10820 10831
intro 10832
mp 10799 10817 10833
intro 10834
mp 10802 10803 10835
intro 10836
mp 10787 1550 10837
intro 10838
+ 571 0
= 10840 283
imp 10841 89
all 10842
imp 10843 89
imp 10844 89
imp 5944 10845
imp 10846 89
spec 10785 0 1550
spec 220 112 1550
mp 5944 1550 10849
* 283 193
+ 10851 0
= 10852 168
spec 10842 193 1550
+ 5610 0
= 10855 1
+ 288 283
= 5450 1
+ 64 1
+ 64 168
= 10859 10860
= 1 561
= 1 168
refl 6
law 10864
subst 10863 6 283 1550 10865
refl 283
law 10867
subst 10862 283 6 10866 10868
+ 58 6
refl 10870
law 10871
subst 10861 6 283 10869 10872
subst 10858 10818 168 10831 10873
mulS 283 1
law 10875
add0 10851
law 10877
subst 10856 10851 10857 10876 10878
subst 10856 10857 168 10874 10879
mp 10853 10854 10880
intro 10881
mp 10844 10850 10882
intro 10883
mp 10847 10848 10884
intro 10885
mp 10787 1550 10886
intro 10887
mp 10789 10839 10888
intro 10889
dne 10890
mp 10787 1550 10891
intro 10892
gen 10893
mp 292 10776 10894
intro 10895
dne 10896
intro 10897
mp 295 1550 5339
intro 10899
dne 10900
mp 287 10898 10901
mp 10770 1550 10902
intro 10903
gen 10904
mp 298 1550 10905
intro 10906
dne 10907
intro 10908
gen 10909
mp 10718 10759 10910
gen 10911
mp 301 10706 10912
intro 10913
= 8 283
imp 10915 89
all 10916
imp 10917 89
imp 10918 268
imp 229 10919
all 10920
imp 10921 272
imp 10922 89
imp 10923 89
imp 229 10924
imp 10925 89
imp 10926 89
all 10927
imp 10928 89
imp 280 10929
all 10930
= 8 0
imp 10932 89
all 10933
imp 10934 89
imp 10935 268
imp 229 10936
all 10937
imp 10938 200
imp 10939 89
imp 10940 89
imp 229 10941
imp 10942 89
imp 10943 89
all 10944
imp 10945 89
ind 280
= 59 168
imp 10948 89
all 10949
imp 10950 89
imp 10935 10951
imp 229 10952
all 10953
imp 102 89
imp 10954 10955
imp 10956 89
imp 10957 89
imp 220 10958
imp 10959 89
spec 10944 193 1550
= 216 0
imp 10962 89
all 10963
imp 10964 89
spec 181 0 1550
imp 108 229
imp 225 10967
all 10968
spec 125 51 1550
spec 10969 1 10970
spec 10968 0 10971
mp 229 10972 1550
mp 10935 10973 1550
mp 10965 10966 10974
intro 10975
dne 10976
intro 10977
intro 10978
gen 10979
mp 10954 1550 10980
mp 102 10981 4948
intro 10982
mp 10957 10740 10983
intro 10984
mp 10960 10961 10985
intro 10986
mp 10946 10947 10987
= 8 561
imp 10989 89
all 10990
imp 10991 89
imp 10992 268
imp 229 10993
all 10994
imp 635 89
imp 10995 10996
imp 10997 89
imp 10998 89
imp 229 10999
imp 11000 89
imp 11001 89
all 11002
imp 11003 89
* 5 168
= 216 11005
imp 11006 89
all 11007
imp 11008 89
* 17 283
= 59 11010
imp 11011 89
all 11012
imp 11013 89
imp 10918 11014
imp 229 11015
all 11016
= 113 11005
imp 11018 89
all 11019
imp 11020 89
imp 11021 89
imp 11017 11022
imp 11023 89
imp 11024 89
imp 11009 11025
imp 11026 89
spec 11002 10280 1550
= 216 168
imp 11029 89
all 11030
imp 11031 89
spec 236 1 1550
spec 235 6 11033
mp 229 11034 1550
spec 220 5 1550
mp 11032 11035 11036
mp 11009 1550 11037
imp 10863 89
= 70 112
imp 11040 89
all 11041
imp 11042 89
= 70 148
imp 11044 89
all 11045
imp 11046 89
imp 11043 11047
spec 249 1 1550
spec 248 5 11049
spec 11048 168 11050
imp 363 416
imp 229 11052
spec 11053 1 1550
mp 229 11054 1550
spec 251 17 8297
spec 209 168 5716
mp 10918 11057 1550
mp 11039 11058 1550
mp 287 11056 11059
mp 264 11055 11060
mp 268 11051 11061
mp 11014 1550 11062
intro 11063
= 64 11005
spec 11012 5 1550
= 8416 11010
subst 5181 1 168 1550 5304
* 1 283
= 288 11069
spec 66 168 1550
spec 11070 5 11071
subst 11067 168 1 11068 11072
mp 11065 11066 11073
intro 11074
mp 11014 1550 11075
intro 11076
mp 11039 11064 11077
intro 11078
dne 11079
intro 11080
intro 11081
gen 11082
mp 11017 1550 11083
= 8 11005
imp 11085 89
all 11086
imp 11087 89
spec 4125 1 4126
spec 5883 10280 11089
mp 121 11090 1550
spec 259 1 1550
spec 258 6 11092
mp 11032 11093 11036
mp 11088 11091 11094
mp 11021 11084 11095
intro 11096
mp 11024 11038 11097
intro 11098
mp 11027 11028 11099
intro 11100
intro 11101
mp 121 1550 1550
intro 11103
intro 11104
mp 273 1550 11105
intro 11106
dne 11107
mp 121 11102 11108
intro 11109
mp 271 1550 1550
intro 11111
intro 11112
mp 273 1550 11113
intro 11114
dne 11115
mp 271 11110 11116
intro 11117
mp 274 1550 1550
intro 11119
intro 11120
mp 276 1550 11121
intro 11122
dne 11123
mp 274 11118 11124
intro 11125
mp 276 1550 4300
intro 11127
dne 11128
mp 229 11126 11129
intro 11130
mp 277 11131 1550
mp 11004 1550 11132
intro 11133
gen 11134
mp 279 1550 11135
intro 11136
dne 11137
intro 11138
gen 11139
mp 10931 10988 11140
gen 11141
mp 282 10914 11142
intro 11143
+ 6434 1
= 11145 69
imp 11146 89
all 11147
imp 11148 89
= 25 6434
imp 11150 89
all 11151
imp 11152 89
= 113 7286
imp 11154 89
all 11155
imp 11156 89
+ 7286 1
= 11158 5
imp 11159 89
all 11160
imp 11161 89
imp 11162 121
imp 11157 11163
spec 5884 6431 5885
spec 11164 59 11165
= 5 6431
spec 5723 6431 5724
= 1 6434
refl 6431
law 11170
subst 11169 6431 5 6457 11171
mp 11167 11168 11172
mp 11153 11166 11173
= 11158 148
imp 11175 89
all 11176
imp 11177 89
imp 229 11178
imp 8109 11179
= 147 7297
imp 11181 89
all 11182
imp 11183 89
imp 108 11184
imp 5936 11185
all 11186
= 3847 112
imp 11188 89
all 11189
imp 11190 89
* 364 17
+ 11192 1
= 11193 148
imp 11194 89
all 11195
imp 11196 89
imp 108 11197
imp 11191 11198
all 11199
all 11200
spec 157 5 1550
spec 11201 5 11202
spec 11187 51 11203
spec 11180 1 11204
mp 4335 11205 4337
mp 229 11206 1550
mp 11149 11174 11207
intro 11208
gen 11209
gen 11210
mp 260 11144 11211
intro 11212
+ 9030 1
= 11214 9028
imp 11215 89
all 11216
imp 11217 89
= 7164 18
imp 11219 89
all 11220
imp 11221 89
imp 11222 5881
all 11223
spec 166 5 1550
spec 11224 1 11225
spec 164 51 11226
= 169 9028
imp 11228 89
all 11229
imp 11230 89
= 11214 168
imp 11232 89
all 11233
imp 11234 89
+ 7449 1
= 11236 283
imp 11237 89
all 11238
imp 11239 89
= 11236 5
imp 11241 89
all 11242
imp 11243 89
imp 1822 11244
imp 11240 11245
+ 6612 1
= 11247 17
imp 11248 89
all 11249
imp 11250 89
= 11247 5
imp 11252 89
all 11253
imp 11254 89
imp 108 11255
imp 11251 11256
all 11257
spec 125 9028 1550
spec 11258 6 11259
spec 11246 9060 11260
= 9028 6
imp 9032 11244
spec 110 9028 1550
spec 11263 6 11264
subst 10863 6 6599 9049 10865
subst 9032 6599 6 11266 9029
mp 11262 11265 11267
mp 11235 11261 11268
= 7 9028
imp 11270 89
all 11271
imp 11272 89
= 665 168
imp 11274 89
all 11275
imp 11276 89
imp 186 1822
imp 11277 11278
spec 1835 193 1836
spec 11279 9060 11280
mp 173 11281 1550
= 193 9060
imp 9059 186
spec 110 193 1550
spec 11284 9060 11285
subst 9063 9060 216 9062 9077
subst 9059 216 9060 11287 9079
mp 11283 11286 11288
mp 11273 11282 11289
mp 11231 11269 11290
mp 11218 11227 11291
intro 11292
gen 11293
gen 11294
mp 253 11213 11295
intro 11296
= 6944 348
imp 11298 89
all 11299
imp 11300 89
* 112 64
= 11302 69
spec 11299 64 1550
* 127 7096
= 11305 1
* 238 5
* 7297 17
= 11308 8416
refl 11307
law 11310
subst 11309 238 17 1550 11311
= 1 11308
spec 7806 1 7807
spec 7332 5 11314
subst 11313 11307 11302 11315 11311
subst 11306 11307 69 11312 11316
mp 11303 11304 11317
intro 11318
mp 11301 1550 11319
intro 11320
gen 11321
mp 241 1550 11322
intro 11323
dne 11324
intro 11325
gen 11326
gen 11327
gen 11328
mp 250 11297 11329
intro 11330
+ 8588 1
= 11332 69
imp 11333 89
all 11334
imp 11335 89
= 216 8588
imp 11337 89
all 11338
imp 11339 89
= 11332 5
imp 11341 89
all 11342
imp 11343 89
imp 11344 229
imp 11340 11345
spec 10969 8588 10970
spec 11346 59 11347
= 51 8588
= 51 1
imp 11350 229
spec 110 51 1550
spec 11351 8588 11352
= 1 8588
refl 8588
law 11355
subst 11354 8588 51 8603 11356
mp 11349 11353 11357
mp 11340 11348 11358
= 11332 148
imp 11360 89
all 11361
imp 11362 89
imp 229 11363
imp 493 11364
= 5956 7297
imp 11366 89
all 11367
imp 11368 89
imp 108 11369
imp 359 11370
all 11371
spec 5971 5 5972
spec 11372 51 11373
spec 11365 1 11374
mp 225 11375 1550
mp 229 11376 1550
mp 11336 11359 11377
intro 11378
intro 11379
gen 11380
gen 11381
mp 237 11331 11382
intro 11383
imp 97 220
spec 175 0 1550
spec 11385 1 11386
mp 97 11387 8073
gen 11388
mp 221 11384 11389
intro 11390
spec 1835 1 1836
spec 1871 5 11392
spec 2966 1 2967
mp 108 11394 1550
mp 187 11395 1550
mp 186 11393 11396
mp 204 11397 1550
mp 1809 1810 11398
intro 11399
dne 11400
intro 11401
intro 11402
gen 11403
gen 11404
mp 215 11391 11405
intro 11406
mp 192 10595 1550
= 562 112
imp 11409 89
all 11410
imp 11411 89
spec 11410 1 1550
+ 561 5
= 11414 1
= 1 133
refl 135
law 11417
subst 11416 135 17 1550 11418
subst 6248 17 135 11419 6255
= 11414 128
+ 51 4132
+ 112 193
+ 127 6
= 1 11424
= 11424 1
+ 112 216
+ 127 6599
= 11428 1
+ 51 113
+ 51 3934
= 11431 216
spec 6837 1 6838
refl 11430
law 11434
subst 11432 113 4132 11433 11435
+ 127 216
+ 51 128
= 11437 11438
spec 6849 51 6850
spec 11439 1 11440
subst 11429 11430 11422 11436 11441
= 11424 128
refl 11423
law 11444
subst 11443 193 216 9079 11445
subst 11426 11427 11422 11442 11446
subst 11425 11423 11422 11447 11445
+ 7241 1
+ 6580 5
= 11450 1
+ 6580 1
= 11452 11438
spec 8463 112 8464
spec 11453 1 11454
subst 11451 11430 11422 11436 11455
= 11414 13
refl 665
law 11458
subst 11457 283 7241 7467 11459
subst 11415 11449 11422 11456 11460
subst 11415 11422 11423 11448 11461
subst 11421 193 5 9833 11462
subst 11415 135 17 11420 11463
mp 1866 11413 11464
intro 11465
mp 11412 1550 11466
intro 11467
gen 11468
mp 196 11408 11469
intro 11470
dne 11471
mp 1869 1550 11472
intro 11473
= 112 1
= 112 113
= 1 7453
refl 9035
law 11478
subst 11477 9035 17 9450 11479
subst 11476 0 1 10602 11480
subst 11475 25 5 1550 11481
mp 37 1550 11482
intro 11483
dne 11484
mp 1869 1550 11485
intro 11486
mp 192 11474 11487
intro 11488
dne 11489
mp 1869 1550 11490
intro 11491
gen 11492
mp 107 1550 11493
intro 11494
dne 11495
intro 11496
intro 11497
gen 11498
gen 11499
mp 211 11407 11500
intro 11501
imp 186 89
= 8 168
imp 11504 89
all 11505
imp 11506 89
imp 11503 11507
all 11508
imp 206 11509
all 11510
imp 97 89
imp 11512 10935
all 11513
ind 206
mp 97 1550 8073
intro 11516
dne 11517
intro 11518
gen 11519
mp 11514 11515 11520
= 25 283
imp 11522 89
all 11523
imp 11524 89
spec 175 1 1550
spec 174 17 11526
imp 10996 363
spec 11528 1 1550
= 562 6
imp 11530 89
all 11531
imp 11532 89
imp 635 11533
spec 175 17 1550
spec 11534 1 11535
mp 121 11536 1550
subst 1832 193 5 9833 11537
mp 1869 1550 11538
intro 11539
mp 272 11529 11540
mp 264 11527 11541
subst 10992 193 5 9833 11542
mp 11525 1550 11543
intro 11544
gen 11545
mp 196 11408 11546
intro 11547
dne 11548
mp 11507 1550 11549
intro 11550
spec 97 6 1550
subst 10918 0 1 10602 11552
mp 11507 1550 11553
intro 11554
mp 192 11551 11555
intro 11556
dne 11557
intro 11558
gen 11559
intro 11560
gen 11561
mp 11511 11521 11562
mp 207 11502 11563
intro 11564
= 193 0
imp 11566 89
= 6 193
imp 11568 89
all 11569
imp 11570 89
imp 11567 11571
imp 198 11572
all 11573
= 0 0
imp 11575 89
= 0 193
imp 11577 89
all 11578
imp 11579 89
imp 11576 11580
ind 198
refl 0
law 11583
mp 11575 1550 11584
intro 11585
dne 11586
intro 11587
mp 11581 11582 11588
= 193 193
spec 11569 1 1550
refl 193
law 11592
mp 11590 11591 11593
intro 11594
intro 11595
intro 11596
gen 11597
mp 11574 11589 11598
mp 199 11565 11599
intro 11600
mp 186 11393 1550
spec 110 1 1550
spec 109 5 11603
subst 3143 5 1 1550 3145
mp 5181 11604 11605
mp 204 11602 11606
mp 1809 1810 11607
intro 11608
intro 11609
gen 11610
gen 11611
mp 190 11601 11612
intro 11613
nz 1
law 11615
+ 5 193
= 11617 9033
+ 1 6
= 11619 9065
= 6 0
imp 11620 11621
+ 1 168
= 11623 13
= 168 5
imp 11624 11625
all 11626
spec 46 193 1550
spec 11627 0 11628
spec 11622 5 11629
+ 17 6
= 11631 1
= 1 9035
refl 9033
law 11634
subst 11633 9033 5 9039 11635
subst 9011 5 9033 11636 1550
+ 17 6599
= 11638 1
+ 17 216
= 11640 9021
spec 6690 51 6691
spec 11641 1 11642
subst 11639 7933 9008 9019 11643
= 11631 25
refl 11617
law 11646
subst 11645 193 216 9079 11647
subst 11632 7932 9008 11644 11648
subst 11632 9008 7 9054 11649
subst 11632 7 9033 11637 11650
mp 11618 11630 11651
mp 11566 11616 11652
mp 89 1550 11653
intro 11654
gen 11655
mp 179 1550 11656
intro 11657
dne 11658
intro 11659
gen 11660
mp 182 11614 11661
intro 11662
spec 11275 1 1550
+ 283 5
= 11665 193
= 1 135
refl 25
law 11668
subst 11667 25 5 1550 11669
subst 3143 5 25 11670 3145
= 11665 1
+ 51 42
s 25
s 135
= 1 11675
= 11675 1
+ 42 51
+ 5 112
+ 11679 51
= 11680 1
+ 1 9012
spec 7934 17 7936
+ 1 9030
+ 5 7449
= 11685 8
refl 11684
law 11687
subst 11686 9030 9012 9445 11688
+ 11679 1
= 11690 6688
spec 22 17 6380
spec 11691 51 11692
subst 11681 11684 11682 11689 11693
subst 11681 11682 11673 11683 11694
s 42
= 1 11680
+ 42 0
s 11698
+ 11679 0
s 11700
= 11701 193
add0 42
law 11703
refl 11699
law 11705
subst 11702 11698 42 11704 11706
addS 42 0
law 11708
subst 11681 11699 11696 11707 11709
refl 11678
law 11711
subst 11697 11678 11696 11710 11712
= 11675 193
spec 4133 1 4134
refl 11674
law 11716
subst 11714 25 42 11715 11717
subst 11677 11696 11678 11713 11718
subst 11677 11678 11673 11695 11719
subst 11676 11674 11673 11720 11717
+ 7241 5
= 11722 1
+ 51 135
= 11724 216
refl 9021
law 11726
subst 11725 25 42 11715 11727
= 11449 11430
spec 8463 17 8464
spec 11729 1 11730
subst 11723 9021 11673 11728 11731
= 11665 13
refl 169
law 11734
subst 11733 168 9012 9460 11735
subst 11672 9020 11673 11732 11736
subst 11672 11673 11674 11721 11737
subst 11666 25 5 11671 11738
mp 170 11664 11739
intro 11740
mp 11277 1550 11741
intro 11742
gen 11743
mp 107 1550 11744
intro 11745
dne 11746
intro 11747
gen 11748
gen 11749
mp 176 11663 11750
intro 11751
spec 130 1 1550
+ 113 5
= 11754 18
= 7164 113
= 3934 112
imp 11756 11757
= 3780 8
= 3779 5
imp 11759 11760
all 11761
spec 40 113 1550
spec 11762 17 11763
spec 11758 5 11764
+ 3934 17
= 11766 1
+ 1 11679
+ 133 5
= 1 11769
= 11769 1
+ 17 127
+ 11772 5
= 11773 1
+ 5 4132
spec 32 112 6706
+ 17 3934
= 11777 25
refl 6688
law 11779
subst 11778 113 4132 11433 11780
+ 11772 1
+ 17 128
= 11782 11783
spec 6337 112 6338
spec 11784 1 11785
subst 11774 6688 11775 11781 11786
subst 11774 11775 11768 11776 11787
= 11769 13
spec 6837 5 6838
refl 159
law 11791
subst 11789 135 11679 11790 11792
subst 11771 11690 11768 11788 11793
subst 11770 159 11768 11794 11792
+ 4132 5
+ 5 127
+ 11797 17
= 11798 1
+ 1 135
+ 5 133
= 11801 8
refl 11800
law 11803
subst 11802 135 11679 11790 11804
+ 11797 1
= 11806 6858
spec 22 112 6380
spec 11807 5 11808
subst 11799 11800 11768 11805 11809
= 11766 42
refl 11754
law 11812
subst 11811 113 4132 11433 11813
subst 11767 11796 11768 11810 11814
subst 11767 11768 159 11795 11815
subst 11767 159 18 1550 11816
mp 11755 11765 11817
mp 114 11753 11818
intro 11819
mp 132 1550 11820
intro 11821
gen 11822
mp 162 1550 11823
intro 11824
dne 11825
intro 11826
gen 11827
gen 11828
gen 11829
mp 167 11752 11830
intro 11831
* 364 112
+ 11833 1
= 11834 146
imp 11835 89
all 11836
imp 11837 89
* 512 127
+ 11839 1
= 11840 11833
imp 11841 89
all 11842
imp 11843 89
+ 7072 6944
+ 11833 11845
= 11846 146
spec 11842 11845 1550
+ 7097 64
+ 11839 11849
= 11850 7590
= 1 6217
refl 475
law 11853
subst 11852 475 127 1550 11854
subst 5127 127 475 11855 5129
* 6217 5
+ 7097 11857
+ 11839 11858
* 6217 1
= 11859 11860
= 1 3934
refl 113
law 11863
subst 11862 113 17 1550 11864
subst 6248 17 113 11865 6255
= 11859 1
+ 7072 7212
+ 6261 11868
+ 64 11869
* 475 113
* 6217 3934
= 1 11872
= 11872 1
+ 5 364
* 11875 4132
+ 17 512
* 11877 11797
= 11878 1
+ 64 7072
+ 6261 7212
+ 11880 11881
+ 7096 7097
* 127 512
+ 6280 11884
+ 11883 11885
= 11886 1
+ 7072 11881
+ 64 11888
+ 7097 11885
+ 7096 11890
= 11891 7115
+ 7097 6307
+ 6280 8448
= 11893 11894
spec 9504 6261 9505
spec 11895 7212 11896
refl 11889
law 11898
subst 11892 11888 11869 11897 11899
+ 11883 1
+ 7096 8448
= 11901 11902
spec 7232 7072 7233
spec 11903 11881 11904
subst 11887 11889 11870 11900 11905
* 5 4132
* 364 4132
+ 11907 11908
* 17 11797
* 512 11797
+ 11910 11911
= 11912 1
+ 11880 11908
+ 11883 11911
= 11915 11901
= 11911 1
+ 6596 11833
+ 6917 11839
= 11919 1
+ 6261 11833
+ 6280 11839
= 11922 6307
spec 6924 112 6925
refl 11921
law 11925
subst 11923 11833 7212 11924 11926
+ 1 11839
= 11919 11928
refl 11918
law 11930
subst 11929 6596 6261 6926 11931
subst 11920 11921 11881 11927 11932
* 512 8
+ 6917 6923
= 11934 11935
* 519 8
* 519 5
+ 11938 9648
= 11937 11939
all 11940
spec 74 364 1550
spec 11941 1 11942
spec 11936 112 11943
subst 11917 11918 11881 11933 11944
refl 11914
law 11946
subst 11916 11908 11881 11945 11947
+ 1 11911
= 11912 11949
= 11910 1
+ 59 7072
+ 69 7097
= 11953 9324
refl 11952
law 11955
subst 11954 59 64 8508 11956
spec 6448 1 6449
spec 72 112 11958
subst 11951 11952 11880 11957 11959
refl 11909
law 11961
subst 11950 11907 11880 11960 11962
subst 11913 11914 11882 11948 11963
* 11877 1
+ 70 6923
= 11965 11966
* 135 1
+ 238 59
= 11968 11969
all 11970
spec 80 5 1550
spec 11971 364 11972
spec 11967 4132 11973
subst 11879 11909 11882 11964 11974
subst 11879 11882 11870 11906 11975
* 11875 113
* 11877 3934
= 11978 11965
refl 11977
law 11980
subst 11979 113 4132 11433 11981
* 1 3934
= 11872 11983
spec 6542 5 6543
refl 11871
law 11986
subst 11984 475 11875 11985 11987
subst 11874 11977 11876 11982 11988
subst 11874 11876 11870 11976 11989
subst 11873 11871 11870 11990 11987
+ 6261 7072
+ 64 11992
+ 7212 11993
+ 6280 7097
+ 7096 11995
+ 11884 11996
= 11997 1
+ 7212 11992
+ 64 11999
+ 11884 11995
+ 7096 12001
= 12002 7115
= 12001 1
+ 7212 7072
+ 6261 12005
+ 11884 7097
+ 6280 12007
= 12008 6307
+ 11884 1
+ 1 11884
= 12010 12011
spec 15 7212 1550
spec 12012 7072 12013
refl 12006
law 12015
subst 12009 12005 11868 12014 12016
+ 11884 6307
+ 6280 12010
= 12018 12019
* 364 519
+ 12021 8
+ 12021 1
+ 5 12023
= 12022 12024
all 12025
spec 34 7212 1550
spec 12026 6261 12027
spec 12020 7072 12028
subst 12004 12006 11869 12017 12029
refl 12000
law 12031
subst 12003 11999 11869 12030 12032
+ 11884 7115
+ 7096 12010
= 12034 12035
spec 12026 64 12027
spec 12036 11992 12037
subst 11998 12000 11870 12033 12038
* 475 1
+ 7072 12040
+ 7212 12041
+ 11884 11858
= 12043 12010
= 11858 1
+ 64 6261
+ 7072 12046
+ 7096 6280
+ 7097 12048
= 12049 1
+ 7072 6261
+ 64 12051
+ 7097 6280
+ 7096 12053
= 12054 7115
spec 9325 6261 9326
refl 12052
law 12057
subst 12055 12051 11992 12056 12058
+ 7097 7115
= 12060 11902
spec 9504 64 9505
spec 12061 6261 12062
subst 12050 12052 11993 12059 12063
= 11858 8448
= 11857 1
* 11875 1
* 11877 5
= 12068 1
+ 59 6596
+ 69 6917
= 12071 1
+ 64 6596
+ 7096 6917
= 12074 7115
refl 12073
law 12076
subst 12075 6596 6261 6926 12077
= 12071 6930
refl 12070
law 12080
subst 12079 59 64 8508 12081
subst 12072 12073 12046 12078 12082
spec 11967 1 11973
subst 12069 12070 12046 12083 12084
= 11857 64
refl 12040
law 12087
subst 12086 475 11875 11985 12088
subst 12066 12067 12046 12085 12089
refl 12041
law 12091
subst 12065 12040 12046 12090 12092
subst 12045 12047 11993 12064 12093
refl 12042
law 12095
subst 12044 12041 11993 12094 12096
+ 1 11858
= 11859 12098
+ 11833 12041
refl 12100
law 12101
subst 12099 11833 7212 11924 12102
subst 11867 12042 11994 12097 12103
subst 11867 11994 11870 12039 12104
subst 11867 11870 11871 11991 12105
subst 11861 113 17 11866 12106
subst 11851 475 127 11856 12107
mp 11847 11848 12108
intro 12109
mp 11844 1550 12110
intro 12111
gen 12112
mp 116 1550 12113
intro 12114
dne 12115
mp 11838 1550 12116
intro 12117
gen 12118
mp 131 1550 12119
intro 12120
dne 12121
intro 12122
intro 12123
gen 12124
gen 12125
gen 12126
gen 12127
mp 158 11832 12128
intro 12129
+ 364 112
+ 12131 1
= 12132 133
imp 12133 89
all 12134
imp 12135 89
+ 512 127
+ 12137 1
= 12138 12131
imp 12139 89
all 12140
imp 12141 89
+ 12131 8
= 12143 133
spec 12140 8 1550
+ 12137 18
= 12146 4132
+ 6217 1
= 12146 12148
= 12146 1
+ 112 364
+ 5 12151
+ 1 12152
+ 475 113
+ 6217 3934
= 1 12155
= 12155 1
+ 11875 4132
+ 11877 11797
= 12159 1
+ 1 12151
+ 5 12161
spec 32 12151 6706
+ 364 4132
+ 5 12164
+ 512 11797
+ 17 12166
= 12167 25
= 12166 1
+ 1 12131
+ 5 12137
= 12171 8
spec 6542 112 6543
refl 12170
law 12174
subst 12172 12131 12151 12173 12175
+ 512 8
+ 5 3018
= 12177 12178
+ 519 8
+ 5 898
= 12180 12181
all 12182
spec 34 364 1550
spec 12183 1 12184
spec 12179 112 12185
subst 12169 12170 12161 12176 12186
refl 12165
law 12188
subst 12168 12164 12161 12187 12189
+ 11877 1
+ 17 3018
= 12191 12192
spec 6337 364 6338
spec 12193 4132 12194
subst 12160 12165 12162 12190 12195
subst 12160 12162 12153 12163 12196
+ 11875 113
+ 11877 3934
= 12199 12191
refl 12198
law 12201
subst 12200 113 4132 11433 12202
+ 1 3934
= 12155 12204
refl 12154
law 12206
subst 12205 475 11875 11985 12207
subst 12157 12198 12158 12203 12208
subst 12157 12158 12153 12197 12209
subst 12156 12154 12153 12210 12207
+ 12151 13
+ 127 512
+ 12213 6389
= 12214 1
+ 1 11875
+ 112 12216
+ 5 11877
+ 127 12218
= 12219 1
+ 112 11875
+ 1 12221
+ 127 11877
+ 5 12223
= 12224 8
+ 127 25
= 12226 11783
spec 6849 5 6850
spec 12227 364 12228
refl 12222
law 12230
subst 12225 12221 12152 12229 12231
spec 6859 11875 6860
subst 12220 12222 12153 12232 12233
+ 364 13
+ 112 12235
+ 512 6389
+ 127 12237
= 12238 128
= 12237 1
+ 1 475
+ 5 6217
= 12242 8
refl 12241
law 12244
subst 12243 475 11875 11985 12245
spec 12179 5 12185
subst 12240 12241 12216 12246 12247
refl 12236
law 12249
subst 12239 12235 12216 12248 12250
+ 12213 1
+ 127 3018
= 12252 12253
+ 475 1
= 12255 6846
all 12256
spec 23 112 1550
spec 12257 364 12258
spec 12254 13 12259
subst 12215 12236 12217 12251 12260
subst 12215 12217 12153 12234 12261
+ 12151 8
+ 12213 18
= 12264 12252
refl 12263
law 12266
subst 12265 8 13 6648 12267
+ 1 18
= 12146 12269
refl 12143
law 12271
subst 12270 12131 12151 12173 12272
subst 12150 12263 12212 12268 12273
subst 12150 12212 12153 12262 12274
subst 12150 12153 12154 12211 12275
subst 12149 113 17 11866 12276
subst 12147 475 127 11856 12277
mp 12144 12145 12278
intro 12279
mp 12142 1550 12280
intro 12281
gen 12282
mp 116 1550 12283
intro 12284
dne 12285
mp 12136 1550 12286
intro 12287
gen 12288
mp 131 1550 12289
intro 12290
dne 12291
intro 12292
intro 12293
gen 12294
gen 12295
gen 12296
gen 12297
mp 145 12130 12298
intro 12299
= 6857 17
spec 11189 8 1550
+ 364 18
= 12303 1
= 12303 13
= 1 3779
subst 12306 3934 112 1550 3941
refl 112
law 12308
subst 8256 112 3934 12307 12309
+ 1 11797
+ 3779 5
= 1 12312
= 12312 1
+ 4129 5
= 12315 1
+ 5 5161
spec 32 127 6706
+ 17 475
= 12319 25
spec 6613 1 6614
refl 6858
law 12322
subst 12320 128 5161 12321 12323
+ 4129 1
+ 17 3847
= 12325 12326
spec 6337 127 6338
spec 12327 1 12328
subst 12316 6858 12317 12324 12329
subst 12316 12317 12311 12318 12330
= 12312 13
spec 6613 5 6614
refl 7164
law 12334
subst 12332 3934 11797 12333 12335
subst 12314 11806 12311 12331 12336
subst 12313 7164 12311 12337 12335
+ 127 13
+ 364 6389
= 12340 1
+ 5 3779
= 12342 8
refl 12204
law 12344
subst 12343 3934 11797 12333 12345
all 12179
spec 34 127 1550
spec 12347 1 12348
spec 6848 5 12349
subst 12341 12204 12311 12346 12350
= 12303 3847
refl 6857
law 12353
subst 12352 8 13 6648 12354
subst 12304 12339 12311 12351 12355
subst 12304 12311 7164 12338 12356
subst 12305 3934 112 12310 12357
subst 12304 113 17 11866 12358
mp 12301 12302 12359
intro 12360
mp 11191 1550 12361
intro 12362
gen 12363
mp 116 1550 12364
intro 12365
dne 12366
mp 5881 1550 12367
intro 12368
gen 12369
mp 116 1550 12370
intro 12371
dne 12372
intro 12373
intro 12374
gen 12375
gen 12376
gen 12377
mp 126 12300 12378
intro 12379
= 9033 1
spec 106 0 1550
= 9035 1
subst 12383 5 1 1550 9039
mp 12381 12382 12384
intro 12385
intro 12386
gen 12387
gen 12388
mp 111 12380 12389
intro 12390
= 9060 193
spec 100 51 1550
= 1 6
subst 12394 193 216 9079 11593
subst 9064 216 193 12395 9062
mp 12392 12393 12396
intro 12397
gen 12398
mp 103 12391 12399
intro 12400
spec 95 1 1550
spec 3 1 1550
mp 3 12402 12403
intro 12404
gen 12405
mp 98 12401 12406
intro 12407
= 9065 1
spec 90 0 1550
mp 12409 12410 9069
intro 12411
gen 12412
mp 93 12408 12413
intro 12414
* 69 193
* 5 193
* 17 12417
= 12416 12418
imp 84 12419
all 12420
* 59 0
* 1 0
* 5 12423
= 12422 12424
ind 84
* 69 0
= 12427 1
* 5 0
* 17 0
= 12430 70
= 1 12429
mul0 1
law 12433
refl 12423
law 12435
subst 12432 12423 0 12434 12436
refl 12429
law 12438
subst 12431 0 12423 12437 12439
= 1 12430
mul0 5
law 12442
subst 12441 12429 0 12443 12439
subst 10596 12429 12424 12440 12444
mul0 59
law 12446
subst 12428 0 12424 12445 12447
mp 12425 12426 12448
* 348 6
= 12450 1
+ 82 69
* 348 5
+ 12453 348
= 12454 1
+ 83 69
+ 9755 348
= 12457 1
+ 59 5
* 17 12459
+ 69 17
* 112 12461
= 12462 238
* 17 6
= 1 12464
mulS 5 1
law 12466
refl 12417
law 12468
subst 12465 12417 12459 12467 12469
refl 12460
law 12471
subst 12463 12459 12417 12470 12472
= 1 12462
+ 69 1
* 112 12475
+ 9755 238
= 12476 12477
spec 7300 59 7301
spec 12478 5 12479
subst 12474 12460 12456 12480 12472
subst 12458 12460 12418 12473 12481
= 12454 8813
refl 12452
law 12484
subst 12483 82 83 1550 12485
subst 12455 12456 12418 12482 12486
mulS 69 1
law 12488
subst 12451 12452 12418 12487 12489
intro 12490
gen 12491
mp 12421 12449 12492
gen 12493
gen 12494
mp 87 12415 12495
intro 12496
+ 112 17
* 12498 5
= 12499 1
* 1 18
* 5 12498
= 12502 1
+ 8416 64
+ 7072 7096
= 12505 1
+ 70 64
+ 148 7096
+ 148 1
= 12508 12509
spec 66 1 1550
spec 65 5 12511
refl 12507
law 12513
subst 12510 64 59 12512 12514
+ 1 7096
= 12505 12516
spec 65 17 12511
refl 12504
law 12519
subst 12517 8416 70 12518 12520
subst 12506 12507 77 12515 12521
* 5 113
+ 7072 59
= 12523 12524
spec 73 17 6485
spec 12525 5 12526
subst 12503 12504 77 12522 12527
* 12498 1
* 1 12498
= 12529 12530
spec 66 18 1550
spec 12531 1 12532
subst 12500 12501 77 12528 12533
gen 12534
gen 12535
gen 12536
mp 81 12497 12537
intro 12538
* 17 11617
* 17 193
+ 69 12541
= 12540 12542
imp 72 12543
all 12544
* 5 9065
+ 59 12429
= 12546 12547
ind 72
* 17 9033
= 12550 1
= 69 1
+ 59 0
+ 69 0
= 12554 12475
refl 12553
law 12556
subst 12555 0 12429 12444 12557
= 1 12554
add0 59
law 12560
subst 12559 12553 59 12561 12557
subst 12552 12553 12547 12558 12562
= 12550 70
refl 12546
law 12565
subst 12564 9065 1 9069 12566
subst 12551 59 12547 12563 12567
mp 12548 12549 12568
* 112 11631
= 12570 1
* 17 9
s 18
* 112 12573
= 12574 1
+ 68 17
* 112 18
+ 12577 112
= 12578 1
+ 71 17
+ 348 148
+ 12581 112
= 12582 1
+ 70 17
+ 69 12584
+ 148 112
+ 348 12586
+ 348 1
= 12587 12588
* 112 6
= 1 12590
mulS 17 1
law 12592
refl 12541
law 12594
subst 12591 12541 12584 12593 12595
refl 12585
law 12597
subst 12589 12584 12541 12596 12598
+ 12581 1
+ 348 12509
= 12600 12601
+ 879 5
+ 12603 1
+ 879 8
= 12604 12605
all 12606
spec 23 69 1550
spec 12607 70 12608
spec 12602 17 12609
subst 12583 12585 12542 12599 12610
= 12578 4132
refl 12576
law 12613
subst 12612 68 71 1550 12614
subst 12579 12580 12542 12611 12615
mulS 17 8
law 12617
subst 12575 12576 12542 12616 12618
= 12570 238
addS 5 1
law 12621
refl 12540
law 12623
subst 12620 11617 9 12622 12624
subst 12571 12572 12542 12619 12625
intro 12626
gen 12627
mp 12545 12569 12628
gen 12629
gen 12630
mp 75 12539 12631
intro 12632
= 12417 10622
imp 65 12634
all 12635
= 12423 48
ind 65
= 12429 1
* 0 5
= 1 12640
spec 49 1 1550
refl 48
law 12643
subst 12641 48 0 12642 12644
subst 12639 0 48 12645 12434
mp 12637 12638 12646
= 12464 1
= 12461 1
+ 64 5
* 6 17
= 1 12651
spec 62 1 1550
spec 61 5 12653
refl 10622
law 12655
subst 12652 10622 12650 12654 12656
= 12461 42
refl 12459
law 12659
subst 12658 59 64 1550 12660
subst 12649 12650 10622 12657 12661
subst 12648 12459 10622 12662 12467
intro 12663
gen 12664
mp 12636 12647 12665
gen 12666
mp 67 12633 12667
intro 12668
* 6 193
+ 12417 193
= 12670 12671
imp 61 12672
all 12673
+ 12423 0
= 10741 12675
ind 61
= 10745 1
+ 12429 0
= 1 12679
add0 12423
law 12681
refl 12675
law 12683
subst 12680 12675 12423 12682 12684
subst 10596 12423 12675 12685 12437
subst 12678 0 12675 12686 10749
mp 12676 12677 12687
* 168 6
= 12689 1
+ 780 168
= 12691 1
+ 60 6
+ 69 5
+ 12694 168
= 12695 1
+ 60 5
s 12697
+ 12694 17
s 12699
= 12700 1
+ 12459 1
s 12702
+ 12461 5
s 12704
= 12705 1
+ 12459 193
+ 12461 6
= 12708 11619
refl 12707
law 12710
subst 12709 12459 12417 12470 12711
= 1 12708
addS 12459 1
law 12714
subst 12713 12707 12703 12715 12711
subst 12706 12707 12671 12712 12716
= 12700 193
+ 12694 1
+ 12475 5
= 12719 12720
+ 445 1
+ 12588 5
= 12722 12723
all 12724
spec 29 59 1550
spec 12725 1 12726
spec 12721 5 12727
refl 12698
law 12729
subst 12718 12697 12702 12728 12730
subst 12701 12703 12671 12717 12731
addS 60 5
law 12733
subst 12696 12698 12671 12732 12734
= 12691 11623
subst 12736 58 60 1550 10872
subst 12692 12693 12671 12735 12737
mulS 6 1
law 12739
subst 12690 10870 12671 12738 12740
intro 12741
gen 12742
mp 12674 12688 12743
gen 12744
mp 63 12669 12745
intro 12746
* 51 193
= 12748 193
imp 56 12749
all 12750
* 51 0
= 12752 0
ind 56
mul0 51
law 12755
mp 12753 12754 12756
* 51 6
= 12758 1
+ 55 51
+ 760 51
= 12761 1
+ 55 0
s 12763
+ 760 0
s 12765
= 12766 1
s 55
= 761 193
refl 12768
law 12770
subst 12769 55 1 1550 12771
= 12766 193
add0 55
law 12774
refl 12764
law 12776
subst 12773 12763 55 12775 12777
subst 12767 12768 193 12772 12778
addS 55 0
law 12780
subst 12762 12764 193 12779 12781
mulS 51 1
law 12783
subst 12759 12760 193 12782 12784
intro 12785
gen 12786
mp 12751 12757 12787
mp 57 12747 12788
intro 12789
= 6431 1
+ 12423 1
+ 12429 5
= 12793 1
= 12793 13
refl 12792
law 12796
subst 12795 12423 0 12434 12797
subst 12794 2 1 12403 12798
mulS 1 0
law 12800
subst 12791 12792 1 12799 12801
gen 12802
mp 54 12790 12803
intro 12804
* 0 193
= 12806 0
imp 49 12807
all 12808
* 0 0
= 12810 0
ind 49
mul0 0
law 12813
mp 12811 12812 12814
* 0 6
= 12816 1
+ 48 0
+ 12640 0
= 12819 1
add0 48
law 12821
subst 12820 48 0 1550 12822
mulS 0 1
law 12824
subst 12817 12818 0 12823 12825
intro 12826
gen 12827
mp 12809 12815 12828
mp 50 12805 12829
intro 12830
= 113 25
imp 12832 5158
= 128 8
= 127 5
imp 12834 12835
all 12836
spec 40 17 1550
spec 12837 5 12838
spec 12833 1 12839
= 135 1
= 11679 1
spec 14 5 9061
subst 12842 13 8 12843 1550
subst 12841 42 8 12844 11715
mp 36 12840 12845
intro 12846
gen 12847
gen 12848
gen 12849
mp 47 12831 12850
intro 12851
+ 17 193
= 12853 11617
imp 12854 37
imp 38 12855
all 12856
= 9033 9065
imp 12858 104
ind 38
subst 12383 9065 1 9069 1550
subst 2963 9033 1 12861 11636
intro 12862
mp 12859 12860 12863
= 11674 9
inj 25 8
law 12866
+ 112 6
= 12868 1
subst 12869 11617 9 12622 1550
= 1 12868
addS 17 1
law 12872
refl 12853
law 12874
subst 12871 12853 11674 12873 12875
subst 11677 12853 9 12870 12876
mp 12865 12867 12877
mp 36 1550 12878
intro 12879
intro 12880
gen 12881
mp 12857 12864 12882
gen 12883
gen 12884
mp 41 12852 12885
intro 12886
+ 112 18
= 12888 1
+ 12498 5
= 12890 1
+ 6389 1
+ 17 112
+ 12893 1
= 12894 7142
spec 6337 17 6338
spec 12895 1 12896
= 12890 13
spec 4133 5 4134
refl 19
law 12900
subst 12898 18 6389 12899 12901
subst 12891 12892 31 12897 12902
= 1 12890
+ 12498 1
= 12905 7141
spec 7166 5 7167
spec 12906 1 12907
subst 12904 19 20 12908 12901
subst 12889 19 31 12903 12909
gen 12910
gen 12911
gen 12912
mp 35 12887 12913
intro 12914
+ 17 13
+ 135 17
= 1 12917
spec 7166 1 7167
spec 6336 5 12919
refl 26
law 12921
subst 12918 26 12916 12920 12922
= 12888 113
refl 20
law 12925
subst 12924 8 13 6648 12926
subst 12889 12916 26 12923 12927
subst 12891 20 26 12928 12908
gen 12929
gen 12930
gen 12931
mp 30 12915 12932
intro 12933
+ 18 193
+ 17 11617
= 12935 12936
imp 21 12937
all 12938
+ 8 0
+ 5 9065
= 12940 12941
ind 21
+ 18 0
= 12944 1
= 18 25
= 1 9033
refl 9065
law 12948
subst 12947 9065 1 9069 12949
refl 8
law 12951
subst 12946 1 9065 12950 12952
add0 8
law 12954
subst 12945 8 12941 12953 12955
mp 12942 12943 12956
+ 12498 6
= 12958 1
s 19
s 12890
= 12961 1
s 20
s 12888
= 12964 1
+ 17 9
+ 112 12573
= 12967 113
= 1 11631
subst 12969 11617 9 12622 11647
refl 12966
law 12971
subst 12968 9 11617 12970 12972
= 1 12967
addS 17 8
law 12975
subst 12974 12966 12963 12976 12972
subst 12965 12966 12936 12973 12977
= 12961 193
refl 12960
law 12980
subst 12979 19 20 1550 12981
subst 12962 12963 12936 12978 12982
addS 18 1
law 12984
subst 12959 12960 12936 12983 12985
intro 12986
gen 12987
mp 12939 12957 12988
gen 12989
gen 12990
mp 24 12934 12991
intro 12992
= 11617 9003
imp 14 12994
all 12995
= 9065 2
ind 14
+ 0 5
= 1 12999
refl 2
law 13001
subst 13000 2 1 12403 13002
subst 12381 1 2 13003 9069
mp 12997 12998 13004
= 12573 1
s 13
= 1 9006
spec 11 1 1550
spec 10 5 13009
subst 13008 9003 13007 13010 9081
= 12573 193
refl 9
law 13013
subst 13012 8 13 1550 13014
subst 13006 13007 9003 13011 13015
subst 11632 9 9003 13016 12622
intro 13017
gen 13018
mp 12996 13005 13019
gen 13020
mp 16 12993 13021
intro 13022
+ 6 193
s 11617
= 13024 13025
imp 10 13026
all 13027
+ 193 0
= 13029 9066
ind 10
+ 6 0
= 13032 1
subst 11568 1 9065 12950 11593
add0 193
law 13035
subst 13033 193 9066 13034 13036
mp 13030 13031 13037
+ 168 6
= 13039 1
s 7
s 9009
= 13042 1
s 9
s 12573
= 13045 193
refl 13044
law 13047
subst 13046 9 11617 12970 13048
= 13042 193
refl 13041
law 13051
subst 13050 7 9 1550 13052
subst 13043 13044 13025 13049 13053
addS 6 1
law 13055
subst 13040 13041 13025 13054 13056
intro 13057
gen 13058
mp 13028 13038 13059
gen 13060
mp 12 13023 13061
intro 13062
+ 0 193
= 13064 193
imp 3 13065
all 13066
+ 0 0
= 13068 0
ind 3
add0 0
law 13071
mp 13069 13070 13072
+ 0 6
= 13074 1
s 2
s 12999
= 13077 193
refl 13076
law 13079
subst 13078 2 1 1550 13080
addS 0 1
law 13082
subst 13075 13076 193 13081 13083
intro 13084
gen 13085
mp 13067 13073 13086
mp 4 13063 13087"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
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
noncomputable def part7 := take Peanis.Theory.pa part6.rest 6
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 2
theorem result8 : part8.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part8.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 5 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 1 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 2 result8 bodyOk)))))))))
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n2) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n6) + n13) = (Nat.succ ((Nat.succ n2) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n2) * n12))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ n4)) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n7) + n13) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n12))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((n7 = 0) → (n8 = 0)) → ((((∀ n11 : Nat, ((((Nat.succ 0) + n11) = n7) → False)) → False) → ((∀ n11 : Nat, (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = n7) → False)) → False) → ((((n7 * n8) + n11) = n6) → False)) → False) → False)) → False)) → False)) → False) → ((((((((∀ n11 : Nat, ((((Nat.succ n3) + n11) = n4) → False)) → False) → (n9 = 0)) → ((((∀ n11 : Nat, (((n4 + n11) = n3) → False)) → False) → ((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((((n4 + n11) = n3) → (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = n3) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n12) + n17) = (Nat.succ ((Nat.succ n3) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n3) * n16))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = n4) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n13) + n17) = (Nat.succ ((Nat.succ n4) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n4) * n16))) + n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = n11) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n14) + n17) = (Nat.succ ((Nat.succ n11) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n11) * n16))) + n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n13 * n14) * n9) = n12) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n11 : Nat, ((n0 = ((n11 * (Nat.succ ((Nat.succ n4) * n1))) + n10)) → False)) → False) → False)) → False) → ((n5 = ((n8 * n9) * n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, (((∀ n4 : Nat, ((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n2) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n2) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n7) + n14) = (Nat.succ ((Nat.succ n2) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n2) * n13))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ n5)) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n8) + n14) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n13))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((n8 = 0) → (n9 = 0)) → ((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = n8) → False)) → False) → ((∀ n12 : Nat, (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = n8) → False)) → False) → ((((n8 * n9) + n12) = n7) → False)) → False) → False)) → False)) → False)) → False) → ((((((((∀ n12 : Nat, ((((Nat.succ n5) + n12) = n5) → False)) → False) → (n10 = 0)) → ((((∀ n12 : Nat, (((n5 + n12) = n5) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, (((((n5 + n12) = n5) → (((((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n18) + n20) = n5) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, ((((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))) → False)) → False) → False)) → False))))) → (((((∀ n18 : Nat, ((((Nat.succ n13) + n18) = (Nat.succ ((Nat.succ n5) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n5) * n17))) + n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n18) + n20) = n5) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, ((((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))) → False)) → False) → False)) → False))))) → (((((∀ n18 : Nat, ((((Nat.succ n14) + n18) = (Nat.succ ((Nat.succ n5) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n5) * n17))) + n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n18) + n20) = n12) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, ((((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))) → False)) → False) → False)) → False))))) → (((((∀ n18 : Nat, ((((Nat.succ n15) + n18) = (Nat.succ ((Nat.succ n12) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n12) * n17))) + n15)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n14 * n15) * n10) = n13) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n5) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ n5) * n1))) + n11)) → False)) → False) → False)) → False) → ((n6 = ((n9 * n10) * n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n2)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n6) + n13) = (Nat.succ ((Nat.succ n2) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n2) * n12))) + n6)))))))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ n4))) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n7) + n13) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n12))) + n7)))))))) ∧ ((((n7 = 0) → (n8 = 0)) ∧ ((∃ n11 : Nat, (((Nat.succ 0) + n11) = n7)) → (∃ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n11) + n12) = n7)) ∧ (((n7 * n8) + n11) = n6))))) ∧ ((((∃ n11 : Nat, (((Nat.succ n3) + n11) = n4)) → (n9 = 0)) ∧ ((∃ n11 : Nat, ((n4 + n11) = n3)) → (∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, (((n4 + n11) = n3) ∧ ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = n3)) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n12) + n17) = (Nat.succ ((Nat.succ n3) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n3) * n16))) + n12)))))))) ∧ ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = n4)) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n13) + n17) = (Nat.succ ((Nat.succ n4) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n4) * n16))) + n13)))))))) ∧ ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = n11)) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n14) + n17) = (Nat.succ ((Nat.succ n11) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n11) * n16))) + n14)))))))) ∧ (((n13 * n14) * n9) = n12))))))))))) ∧ (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n11 : Nat, (n0 = ((n11 * (Nat.succ ((Nat.succ n4) * n1))) + n10)))) ∧ (n5 = ((n8 * n9) * n10)))))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n2)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n2)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n7) + n14) = (Nat.succ ((Nat.succ n2) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n2) * n13))) + n7)))))))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ n5))) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n8) + n14) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n13))) + n8)))))))) ∧ ((((n8 = 0) → (n9 = 0)) ∧ ((∃ n12 : Nat, (((Nat.succ 0) + n12) = n8)) → (∃ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n12) + n13) = n8)) ∧ (((n8 * n9) + n12) = n7))))) ∧ ((((∃ n12 : Nat, (((Nat.succ n5) + n12) = n5)) → (n10 = 0)) ∧ ((∃ n12 : Nat, ((n5 + n12) = n5)) → (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, (∃ n15 : Nat, (((n5 + n12) = n5) ∧ ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))))) ∧ ((∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n18) + n20) = n5)) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → ((∃ n20 : Nat, (((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))))))))) ∧ ((∃ n18 : Nat, (((Nat.succ n13) + n18) = (Nat.succ ((Nat.succ n5) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n5) * n17))) + n13)))))))) ∧ ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))))) ∧ ((∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n18) + n20) = n5)) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → ((∃ n20 : Nat, (((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))))))))) ∧ ((∃ n18 : Nat, (((Nat.succ n14) + n18) = (Nat.succ ((Nat.succ n5) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n5) * n17))) + n14)))))))) ∧ ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))))) ∧ ((∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n18) + n20) = n12)) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → ((∃ n20 : Nat, (((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))))))))) ∧ ((∃ n18 : Nat, (((Nat.succ n15) + n18) = (Nat.succ ((Nat.succ n12) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n12) * n17))) + n15)))))))) ∧ (((n14 * n15) * n10) = n13))))))))))) ∧ (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n5) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ n5) * n1))) + n11)))) ∧ (n6 = ((n9 * n10) * n11)))))))))))))))))))))) :=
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
