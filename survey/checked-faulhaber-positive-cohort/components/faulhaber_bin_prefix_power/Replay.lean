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
v n4
s 22
+ 23 2
v n6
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
v n7
= 43 44
imp 45 8
all 46
imp 47 8
s 12
+ 49 2
v n3
s 51
* 52 22
s 53
= 50 54
imp 55 8
all 56
imp 57 8
v n5
* 2 54
+ 60 12
= 59 61
imp 62 8
all 63
imp 64 8
imp 65 8
imp 58 66
imp 67 8
v n11
s 69
+ 70 2
= 71 59
imp 72 8
all 73
imp 74 8
= 4 0
imp 75 76
+ 59 2
= 78 69
imp 79 8
all 80
imp 81 8
v n8
+ 83 51
v n14
= 84 85
s 1
+ 87 2
= 88 6
imp 89 8
all 90
imp 91 8
+ 13 1
= 12 93
imp 94 8
all 95
imp 96 8
imp 97 8
imp 92 98
imp 99 8
v n19
= 50 101
imp 102 8
all 103
imp 104 8
* 49 51
s 106
= 43 107
imp 108 8
all 109
imp 110 8
* 2 107
+ 112 4
= 22 113
imp 114 8
all 115
imp 116 8
imp 117 8
imp 111 118
imp 119 8
* 49 4
s 121
+ 122 2
s 49
* 124 51
s 125
= 123 126
imp 127 8
all 128
imp 129 8
* 2 126
+ 131 121
= 22 132
imp 133 8
all 134
imp 135 8
imp 136 8
imp 130 137
imp 138 8
imp 120 139
imp 105 140
all 141
all 142
s 59
+ 144 2
v n17
s 146
* 147 4
s 148
= 145 149
imp 150 8
all 151
imp 152 8
* 2 149
+ 154 59
= 12 155
imp 156 8
all 157
imp 158 8
imp 159 8
imp 153 160
imp 161 8
imp 162 8
imp 143 163
imp 164 8
imp 165 8
imp 100 166
imp 167 8
imp 168 8
all 169
imp 170 8
imp 171 8
all 172
imp 173 8
v n13
= 50 175
imp 176 8
all 177
imp 178 8
imp 179 140
all 180
all 181
* 70 4
s 183
= 24 184
imp 185 8
all 186
imp 187 8
* 2 184
+ 189 22
= 12 190
imp 191 8
all 192
imp 193 8
imp 194 8
imp 188 195
imp 196 8
imp 197 8
imp 182 198
imp 199 8
imp 200 8
imp 100 201
imp 202 8
imp 203 8
all 204
imp 205 8
imp 206 8
all 207
imp 208 8
= 50 83
imp 210 8
all 211
imp 212 8
imp 213 140
all 214
all 215
+ 52 2
= 217 28
imp 218 8
all 219
imp 220 8
+ 33 51
= 12 222
imp 223 8
all 224
imp 225 8
imp 226 8
imp 221 227
imp 228 8
imp 229 8
imp 216 230
imp 231 8
imp 232 8
imp 100 233
imp 234 8
imp 235 8
all 236
imp 237 8
imp 238 8
all 239
imp 240 8
* 4 2
* 242 59
= 243 12
imp 244 8
imp 241 245
imp 246 8
imp 247 8
imp 209 248
imp 249 8
imp 250 8
imp 174 251
imp 252 8
imp 253 8
imp 86 254
imp 255 8
imp 256 8
all 257
imp 258 8
imp 259 8
all 260
imp 261 8
imp 262 8
all 263
imp 264 8
imp 265 8
all 266
imp 267 8
imp 82 268
imp 269 8
imp 77 270
imp 271 8
v n9
= 50 273
imp 274 8
all 275
imp 276 8
* 4 85
s 278
+ 279 2
= 280 126
imp 281 8
all 282
imp 283 8
+ 131 278
= 22 285
imp 286 8
all 287
imp 288 8
imp 289 8
imp 284 290
imp 291 8
imp 120 292
imp 277 293
all 294
all 295
s 44
* 297 4
s 298
= 217 299
imp 300 8
all 301
imp 302 8
* 2 299
+ 304 51
= 12 305
imp 306 8
all 307
imp 308 8
imp 309 8
imp 303 310
imp 311 8
imp 312 8
imp 296 313
imp 314 8
imp 315 8
imp 100 316
imp 317 8
imp 318 8
all 319
imp 320 8
imp 321 8
all 322
imp 323 8
= 12 242
imp 325 8
imp 324 326
imp 327 8
imp 328 8
imp 272 329
imp 330 8
imp 331 8
all 332
imp 333 8
imp 334 8
all 335
imp 336 8
+ 12 4
s 338
+ 339 2
s 52
* 341 22
s 342
= 340 343
imp 344 8
all 345
imp 346 8
* 2 343
+ 348 338
= 59 349
imp 350 8
all 351
imp 352 8
imp 353 8
imp 347 354
imp 355 8
imp 356 8
imp 337 357
imp 358 8
imp 359 8
imp 68 360
imp 361 8
imp 362 8
all 363
imp 364 8
imp 365 8
all 366
imp 367 8
imp 48 368
all 369
imp 370 8
imp 41 371
imp 372 8
imp 373 8
imp 21 374
imp 375 8
imp 376 8
all 377
imp 378 8
imp 379 8
all 380
imp 381 8
* 4 44
s 383
+ 384 2
= 385 126
imp 386 8
all 387
imp 388 8
+ 131 383
= 22 390
imp 391 8
all 392
imp 393 8
imp 394 8
imp 389 395
imp 396 8
imp 120 397
imp 213 398
all 399
all 400
imp 401 230
imp 402 8
imp 403 8
imp 100 404
imp 405 8
imp 406 8
all 407
imp 408 8
imp 409 8
all 410
imp 411 8
* 4 297
s 413
+ 414 2
= 415 126
imp 416 8
all 417
imp 418 8
+ 131 413
= 22 420
imp 421 8
all 422
imp 423 8
imp 424 8
imp 419 425
imp 426 8
imp 120 427
imp 213 428
all 429
all 430
+ 22 51
s 432
+ 433 2
= 434 28
imp 435 8
all 436
imp 437 8
+ 33 432
= 12 439
imp 440 8
all 441
imp 442 8
imp 443 8
imp 438 444
imp 445 8
imp 446 8
imp 431 447
imp 448 8
imp 449 8
imp 100 450
imp 451 8
imp 452 8
all 453
imp 454 8
imp 455 8
all 456
imp 457 8
imp 412 458
imp 382 459
all 460
all 461
all 462
all 463"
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
= 7 17
imp 231 89
all 232
imp 233 89
imp 200 234
all 235
all 236
s 127
+ 238 1
v n5
s 240
= 239 241
imp 242 89
all 243
imp 244 89
* 238 5
+ 246 112
= 247 240
* 238 1
+ 249 17
= 250 240
imp 251 204
imp 248 252
imp 245 253
all 254
all 255
all 256
all 257
all 258
all 259
s 112
= 169 261
imp 262 89
all 263
imp 264 89
* 261 1
+ 266 17
= 267 127
imp 268 89
all 269
imp 270 89
imp 271 89
imp 265 272
imp 273 89
= 7 261
imp 275 89
all 276
imp 277 89
+ 266 5
= 279 127
imp 280 89
all 281
imp 282 89
imp 283 89
imp 278 284
imp 285 89
imp 286 104
imp 274 287
all 288
all 289
all 290
all 291
* 168 112
s 293
= 7 294
imp 295 89
all 296
imp 297 89
* 1 294
+ 299 5
= 127 300
imp 301 89
all 302
imp 303 89
imp 304 89
imp 298 305
imp 306 89
* 294 1
+ 308 5
= 309 127
imp 310 89
all 311
imp 312 89
imp 313 89
imp 298 314
imp 315 89
imp 307 316
all 317
all 318
all 319
all 320
* 261 127
s 322
= 169 323
imp 324 89
all 325
imp 326 89
* 1 323
+ 328 17
= 240 329
imp 330 89
all 331
imp 332 89
imp 333 89
imp 327 334
imp 335 89
= 7 323
imp 337 89
all 338
imp 339 89
+ 328 5
= 240 341
imp 342 89
all 343
imp 344 89
imp 345 89
imp 340 346
imp 347 89
imp 348 104
imp 336 349
all 350
all 351
all 352
all 353
all 354
+ 51 1
* 51 5
s 357
= 356 358
imp 359 89
all 360
imp 361 89
* 1 358
+ 363 0
= 17 364
imp 365 89
all 366
imp 367 89
imp 368 89
imp 362 369
imp 370 89
+ 261 1
s 238
* 373 5
s 374
= 372 375
imp 376 89
all 377
imp 378 89
* 1 375
+ 380 112
= 17 381
imp 382 89
all 383
imp 384 89
imp 385 89
imp 379 386
imp 387 89
= 7 241
imp 389 89
all 390
imp 391 89
v n11
s 393
+ 394 1
= 395 240
imp 396 89
all 397
imp 398 89
= 5 0
imp 399 400
+ 240 1
= 402 393
imp 403 89
all 404
imp 405 89
v n8
+ 407 112
v n14
= 408 409
s 51
+ 411 1
= 412 358
imp 413 89
all 414
imp 415 89
+ 363 51
= 17 417
imp 418 89
all 419
imp 420 89
imp 421 89
imp 416 422
imp 423 89
v n19
= 169 425
imp 426 89
all 427
imp 428 89
* 168 5
s 430
+ 431 1
s 168
* 433 112
s 434
= 432 435
imp 436 89
all 437
imp 438 89
* 1 435
+ 440 430
= 127 441
imp 442 89
all 443
imp 444 89
imp 445 89
imp 439 446
imp 447 89
imp 307 448
imp 429 449
all 450
all 451
+ 241 1
v n17
s 454
* 455 5
s 456
= 453 457
imp 458 89
all 459
imp 460 89
* 1 457
+ 462 240
= 17 463
imp 464 89
all 465
imp 466 89
imp 467 89
imp 461 468
imp 469 89
imp 470 89
imp 452 471
imp 472 89
imp 473 89
imp 424 474
imp 475 89
imp 476 89
all 477
imp 478 89
imp 479 89
all 480
imp 481 89
v n13
= 169 483
imp 484 89
all 485
imp 486 89
imp 487 449
all 488
all 489
* 394 5
s 491
= 239 492
imp 493 89
all 494
imp 495 89
* 1 492
+ 497 127
= 17 498
imp 499 89
all 500
imp 501 89
imp 502 89
imp 496 503
imp 504 89
imp 505 89
imp 490 506
imp 507 89
imp 508 89
imp 424 509
imp 510 89
imp 511 89
all 512
imp 513 89
imp 514 89
all 515
imp 516 89
= 169 407
imp 518 89
all 519
imp 520 89
imp 521 449
all 522
all 523
v n6
s 525
* 526 5
s 527
= 372 528
imp 529 89
all 530
imp 531 89
* 1 528
+ 533 112
= 17 534
imp 535 89
all 536
imp 537 89
imp 538 89
imp 532 539
imp 540 89
imp 541 89
imp 524 542
imp 543 89
imp 544 89
imp 424 545
imp 546 89
imp 547 89
all 548
imp 549 89
imp 550 89
all 551
imp 552 89
* 59 240
= 554 17
imp 555 89
imp 553 556
imp 557 89
imp 558 89
imp 517 559
imp 560 89
imp 561 89
imp 482 562
imp 563 89
imp 564 89
imp 410 565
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
imp 576 89
all 577
imp 578 89
imp 406 579
imp 580 89
imp 401 581
imp 582 89
v n9
= 169 584
imp 585 89
all 586
imp 587 89
* 5 409
s 589
+ 590 1
= 591 435
imp 592 89
all 593
imp 594 89
+ 440 589
= 127 596
imp 597 89
all 598
imp 599 89
imp 600 89
imp 595 601
imp 602 89
imp 307 603
imp 588 604
all 605
all 606
v n7
s 608
* 609 5
s 610
= 372 611
imp 612 89
all 613
imp 614 89
* 1 611
+ 616 112
= 17 617
imp 618 89
all 619
imp 620 89
imp 621 89
imp 615 622
imp 623 89
imp 624 89
imp 607 625
imp 626 89
imp 627 89
imp 424 628
imp 629 89
imp 630 89
all 631
imp 632 89
imp 633 89
all 634
imp 635 89
= 17 59
imp 637 89
imp 636 638
imp 639 89
imp 640 89
imp 583 641
imp 642 89
imp 643 89
all 644
imp 645 89
imp 646 89
all 647
imp 648 89
s 18
+ 650 1
s 261
* 652 127
s 653
= 651 654
imp 655 89
all 656
imp 657 89
* 1 654
+ 659 18
= 240 660
imp 661 89
all 662
imp 663 89
imp 664 89
imp 658 665
imp 666 89
imp 667 89
imp 649 668
imp 669 89
imp 670 89
imp 336 671
imp 672 89
imp 673 89
all 674
imp 675 89
imp 676 89
all 677
imp 678 89
imp 392 679
all 680
imp 681 89
imp 388 682
imp 683 89
imp 684 89
imp 371 685
imp 686 89
imp 687 89
all 688
imp 689 89
imp 690 89
all 691
imp 692 89
= 239 528
imp 694 89
all 695
imp 696 89
+ 533 127
= 17 698
imp 699 89
all 700
imp 701 89
imp 702 89
imp 697 703
imp 704 89
= 7 608
imp 706 89
all 707
imp 708 89
s 483
+ 710 1
= 711 240
imp 712 89
all 713
imp 714 89
imp 715 400
= 402 483
imp 717 89
all 718
imp 719 89
v n16
= 408 721
v n21
= 169 723
imp 724 89
all 725
imp 726 89
imp 727 449
all 728
all 729
s 425
* 731 5
s 732
= 453 733
imp 734 89
all 735
imp 736 89
* 1 733
+ 738 240
= 17 739
imp 740 89
all 741
imp 742 89
imp 743 89
imp 737 744
imp 745 89
imp 746 89
imp 730 747
imp 748 89
imp 749 89
imp 424 750
imp 751 89
imp 752 89
all 753
imp 754 89
imp 755 89
all 756
imp 757 89
imp 758 562
imp 759 89
imp 760 89
imp 722 761
imp 762 89
imp 763 89
all 764
imp 765 89
imp 766 89
all 767
imp 768 89
imp 769 89
all 770
imp 771 89
imp 772 89
all 773
imp 774 89
imp 720 775
imp 776 89
imp 716 777
imp 778 89
* 5 721
s 780
+ 781 1
= 782 435
imp 783 89
all 784
imp 785 89
+ 440 780
= 127 787
imp 788 89
all 789
imp 790 89
imp 791 89
imp 786 792
imp 793 89
imp 307 794
imp 588 795
all 796
all 797
imp 798 625
imp 799 89
imp 800 89
imp 424 801
imp 802 89
imp 803 89
all 804
imp 805 89
imp 806 89
all 807
imp 808 89
imp 809 638
imp 810 89
imp 811 89
imp 779 812
imp 813 89
imp 814 89
all 815
imp 816 89
imp 817 89
all 818
imp 819 89
imp 820 668
imp 821 89
imp 822 89
imp 336 823
imp 824 89
imp 825 89
all 826
imp 827 89
imp 828 89
all 829
imp 830 89
imp 709 831
all 832
imp 833 89
imp 705 834
imp 835 89
imp 836 89
imp 371 837
imp 838 89
imp 839 89
all 840
imp 841 89
imp 842 89
all 843
imp 844 89
s 407
+ 846 1
= 847 525
imp 848 89
all 849
imp 850 89
imp 851 400
+ 525 1
= 853 407
imp 854 89
all 855
imp 856 89
+ 584 112
= 858 393
= 169 721
imp 860 89
all 861
imp 862 89
imp 863 449
all 864
all 865
s 409
* 867 5
s 868
= 453 869
imp 870 89
all 871
imp 872 89
* 1 869
+ 874 240
= 17 875
imp 876 89
all 877
imp 878 89
imp 879 89
imp 873 880
imp 881 89
imp 882 89
imp 866 883
imp 884 89
imp 885 89
imp 424 886
imp 887 89
imp 888 89
all 889
imp 890 89
imp 891 89
all 892
imp 893 89
= 169 409
imp 895 89
all 896
imp 897 89
imp 898 449
all 899
all 900
v n12
s 902
* 903 5
s 904
= 239 905
imp 906 89
all 907
imp 908 89
* 1 905
+ 910 127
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
imp 424 922
imp 923 89
imp 924 89
all 925
imp 926 89
imp 927 89
all 928
imp 929 89
imp 930 559
imp 931 89
imp 932 89
imp 894 933
imp 934 89
imp 935 89
imp 859 936
imp 937 89
imp 938 89
all 939
imp 940 89
imp 941 89
all 942
imp 943 89
imp 944 89
all 945
imp 946 89
imp 947 89
all 948
imp 949 89
imp 857 950
imp 951 89
imp 852 952
imp 953 89
v n10
= 169 955
imp 956 89
all 957
imp 958 89
* 5 393
s 960
+ 961 1
= 962 435
imp 963 89
all 964
imp 965 89
+ 440 960
= 127 967
imp 968 89
all 969
imp 970 89
imp 971 89
imp 966 972
imp 973 89
imp 307 974
imp 959 975
all 976
all 977
* 846 5
s 979
= 372 980
imp 981 89
all 982
imp 983 89
* 1 980
+ 985 112
= 17 986
imp 987 89
all 988
imp 989 89
imp 990 89
imp 984 991
imp 992 89
imp 993 89
imp 978 994
imp 995 89
imp 996 89
imp 424 997
imp 998 89
imp 999 89
all 1000
imp 1001 89
imp 1002 89
all 1003
imp 1004 89
imp 1005 638
imp 1006 89
imp 1007 89
imp 954 1008
imp 1009 89
imp 1010 89
all 1011
imp 1012 89
imp 1013 89
all 1014
imp 1015 89
= 17 8
imp 1017 89
imp 1016 1018
imp 1019 89
imp 1020 89
imp 845 1021
imp 1022 89
imp 1023 89
all 1024
imp 1025 89
imp 1026 89
all 1027
imp 1028 89
imp 693 1029
all 1030
all 1031
all 1032
all 1033
= 372 358
imp 1035 89
all 1036
imp 1037 89
+ 363 112
= 17 1039
imp 1040 89
all 1041
imp 1042 89
imp 1043 89
imp 1038 1044
imp 1045 89
= 7 0
imp 1047 89
all 1048
imp 1049 89
s 955
+ 1051 1
= 1052 240
imp 1053 89
all 1054
imp 1055 89
imp 1056 400
= 402 955
imp 1058 89
all 1059
imp 1060 89
= 408 483
v n18
= 169 1063
imp 1064 89
all 1065
imp 1066 89
imp 1067 449
all 1068
all 1069
s 721
* 1071 5
s 1072
= 453 1073
imp 1074 89
all 1075
imp 1076 89
* 1 1073
+ 1078 240
= 17 1079
imp 1080 89
all 1081
imp 1082 89
imp 1083 89
imp 1077 1084
imp 1085 89
imp 1086 89
imp 1070 1087
imp 1088 89
imp 1089 89
imp 424 1090
imp 1091 89
imp 1092 89
all 1093
imp 1094 89
imp 1095 89
all 1096
imp 1097 89
imp 1098 562
imp 1099 89
imp 1100 89
imp 1062 1101
imp 1102 89
imp 1103 89
all 1104
imp 1105 89
imp 1106 89
all 1107
imp 1108 89
imp 1109 89
all 1110
imp 1111 89
imp 1112 89
all 1113
imp 1114 89
imp 1061 1115
imp 1116 89
imp 1057 1117
imp 1118 89
* 5 483
s 1120
+ 1121 1
= 1122 435
imp 1123 89
all 1124
imp 1125 89
+ 440 1120
= 127 1127
imp 1128 89
all 1129
imp 1130 89
imp 1131 89
imp 1126 1132
imp 1133 89
imp 307 1134
imp 588 1135
all 1136
all 1137
imp 1138 625
imp 1139 89
imp 1140 89
imp 424 1141
imp 1142 89
imp 1143 89
all 1144
imp 1145 89
imp 1146 89
all 1147
imp 1148 89
imp 1149 638
imp 1150 89
imp 1151 89
imp 1119 1152
imp 1153 89
imp 1154 89
all 1155
imp 1156 89
imp 1157 89
all 1158
imp 1159 89
imp 1160 668
imp 1161 89
imp 1162 89
imp 336 1163
imp 1164 89
imp 1165 89
all 1166
imp 1167 89
imp 1168 89
all 1169
imp 1170 89
imp 1050 1171
all 1172
imp 1173 89
imp 1046 1174
imp 1175 89
imp 1176 89
imp 371 1177
imp 1178 89
imp 1179 89
all 1180
imp 1181 89
imp 1182 89
all 1183
imp 1184 89
imp 1185 191
all 1186
all 1187
all 1188
imp 186 89
imp 1190 204
all 1191
all 1192
= 169 0
imp 1194 89
all 1195
imp 1196 89
imp 1197 449
all 1198
all 1199
imp 424 89
imp 1200 1201
imp 1202 89
imp 1203 89
imp 424 1204
imp 1205 89
imp 1206 89
all 1207
imp 1208 89
imp 1209 89
all 1210
imp 1211 89
= 356 6
imp 1213 89
all 1214
imp 1215 89
all 1216
= 356 17
imp 1218 89
all 1219
imp 1220 89
= 356 5
imp 1222 89
all 1223
imp 1224 89
= 356 69
imp 1226 89
all 1227
imp 1228 89
imp 1225 1229
imp 1221 1230
all 1231
all 1232
* 112 1
= 1234 17
imp 1235 89
all 1236
imp 1237 89
= 1234 69
imp 1239 89
all 1240
imp 1241 89
imp 1238 1242
all 1243
all 1244
all 1245
imp 173 108
all 1247
all 1248
= 25 69
imp 1250 89
all 1251
imp 1252 89
imp 1225 1253
all 1254
all 1255
= 8 112
imp 1257 89
all 1258
imp 1259 89
= 59 17
imp 1261 89
all 1262
imp 1263 89
imp 1260 1264
imp 1225 1265
all 1266
imp 121 89
imp 1267 1268
imp 1269 89
imp 1270 89
imp 1225 1271
imp 1272 89
imp 1273 89
all 1274
imp 1275 89
all 1276
all 1277
= 279 17
imp 1279 89
all 1280
imp 1281 89
imp 1282 89
imp 278 1283
imp 1284 89
imp 1285 89
all 1286
imp 1287 89
all 1288
all 1289
imp 316 307
all 1291
all 1292
all 1293
all 1294
imp 307 89
all 1296
imp 1297 89
all 1298
all 1299
all 1300
imp 1225 197
all 1302
* 5 5
* 5 1304
s 1305
= 58 1306
imp 1307 89
all 1308
imp 1309 89
imp 1225 1310
all 1311
* 112 17
* 1313 59
* 148 70
= 1314 1315
all 1316
all 1317
all 1318
all 1319
= 356 127
imp 1321 89
all 1322
imp 1323 89
= 8 127
imp 1325 89
all 1326
imp 1327 89
= 59 240
imp 1329 89
all 1330
imp 1331 89
imp 1328 1332
imp 1225 1333
all 1334
= 25 112
imp 1336 89
all 1337
imp 1338 89
* 168 240
s 1340
* 1341 5
* 261 240
s 1343
* 1344 1
s 1345
= 1342 1346
imp 1347 89
all 1348
imp 1349 89
imp 1350 89
all 1351
imp 1352 89
imp 234 1353
imp 1339 1354
imp 1335 1355
imp 1324 1356
all 1357
all 1358
all 1359
all 1360
s 70
* 5 1362
+ 1363 1
* 17 1364
s 1365
s 69
* 1367 1362
= 1366 1368
all 1369
all 1370
all 1371
= 59 112
imp 1373 89
all 1374
imp 1375 89
imp 204 1376
imp 1225 1377
all 1378
= 7 112
imp 1380 89
all 1381
imp 1382 89
* 6 127
s 1384
* 1385 1
* 323 17
s 1387
= 1386 1388
imp 1389 89
all 1390
imp 1391 89
imp 1383 1392
all 1393
imp 1394 89
all 1395
imp 1396 89
imp 1379 1397
imp 1221 1398
all 1399
all 1400
s 266
+ 1313 5
* 1402 1403
+ 17 1404
* 1 1403
+ 1406 17
* 1407 261
+ 1408 5
= 1405 1409
all 1410
all 1411
all 1412
all 1413
* 323 1
= 1415 5
imp 1416 89
all 1417
imp 1418 89
+ 240 5
= 1420 329
imp 1421 89
all 1422
imp 1423 89
imp 1424 89
imp 327 1425
imp 1426 89
imp 1419 1427
imp 336 1428
all 1429
all 1430
all 1431
all 1432
all 1433
= 356 112
imp 1435 89
all 1436
imp 1437 89
= 59 127
imp 1439 89
all 1440
imp 1441 89
imp 1260 1442
imp 1225 1443
all 1444
= 5 329
imp 1446 89
all 1447
imp 1448 89
imp 1449 89
imp 327 1450
imp 1451 89
= 169 240
imp 1453 89
all 1454
imp 1455 89
* 168 525
s 1457
= 7 1458
imp 1459 89
all 1460
imp 1461 89
* 1 1458
+ 1463 5
= 608 1464
imp 1465 89
all 1466
imp 1467 89
imp 1468 89
imp 1462 1469
imp 1470 89
= 112 1464
imp 1472 89
all 1473
imp 1474 89
imp 1475 89
imp 1462 1476
imp 1477 89
imp 1471 1478
imp 1456 1479
all 1480
all 1481
imp 1482 89
imp 1452 1483
imp 1484 89
imp 1485 89
all 1486
imp 1487 89
imp 1260 1488
imp 1445 1489
imp 1438 1490
all 1491
all 1492
all 1493
all 1494
imp 307 1328
all 1496
all 1497
all 1498
all 1499
= 128 5
imp 1501 89
all 1502
imp 1503 89
* 168 127
s 1505
= 7 1506
imp 1507 89
all 1508
imp 1509 89
* 1 1506
+ 1511 5
= 112 1512
imp 1513 89
all 1514
imp 1515 89
imp 1516 89
imp 1510 1517
imp 1518 89
imp 1471 1519
imp 1456 1520
all 1521
all 1522
imp 1523 89
all 1524
imp 1525 89
imp 1504 1526
imp 1267 1527
imp 1225 1528
all 1529
all 1530
all 1531
all 1532
s 246
= 372 1534
imp 1535 89
all 1536
imp 1537 89
* 1 1534
+ 1539 112
= 17 1540
imp 1541 89
all 1542
imp 1543 89
imp 1544 89
imp 1538 1545
imp 1546 89
= 169 525
imp 1548 89
all 1549
imp 1550 89
* 168 608
s 1552
= 7 1553
imp 1554 89
all 1555
imp 1556 89
* 1 1553
+ 1558 5
= 407 1559
imp 1560 89
all 1561
imp 1562 89
imp 1563 89
imp 1557 1564
imp 1565 89
imp 1566 307
imp 1551 1567
all 1568
all 1569
imp 1570 89
imp 1547 1571
imp 1572 89
imp 1573 89
all 1574
imp 1575 89
imp 1576 89
all 1577
imp 1578 89
all 1579
all 1580
all 1581
all 1582
* 168 407
s 1584
= 7 1585
imp 1586 89
all 1587
imp 1588 89
* 1 1585
+ 1590 5
= 584 1591
imp 1592 89
all 1593
imp 1594 89
imp 1595 89
imp 1589 1596
imp 1597 89
imp 1598 1471
imp 1456 1599
all 1600
all 1601
= 169 112
imp 1603 89
all 1604
imp 1605 89
= 240 1512
imp 1607 89
all 1608
imp 1609 89
imp 1610 89
imp 1510 1611
imp 1612 89
imp 1613 1471
imp 1606 1614
imp 1602 1615
all 1616
all 1617
all 1618
all 1619
all 1620
all 1621
all 1622
imp 1551 449
all 1624
all 1625
imp 1547 89
imp 1626 1627
imp 1628 89
imp 1629 89
imp 424 1630
imp 1631 89
imp 1632 89
all 1633
imp 1634 89
imp 1635 89
all 1636
imp 1637 89
= 169 526
imp 1639 89
all 1640
imp 1641 89
imp 1642 449
all 1643
all 1644
* 238 112
s 1646
+ 1647 1
= 1648 375
imp 1649 89
all 1650
imp 1651 89
+ 380 1646
= 17 1653
imp 1654 89
all 1655
imp 1656 89
imp 1657 89
imp 1652 1658
imp 1659 89
imp 1660 89
imp 1645 1661
imp 1662 89
imp 1663 89
imp 424 1664
imp 1665 89
imp 1666 89
all 1667
imp 1668 89
imp 1669 89
all 1670
imp 1671 89
imp 1638 1672
all 1673
all 1674
imp 1638 89
all 1676
imp 1677 89
all 1678
imp 1046 89
imp 1200 1680
imp 1681 89
imp 1682 89
imp 424 1683
imp 1684 89
imp 1685 89
all 1686
imp 1687 89
imp 1688 89
all 1689
imp 1690 89
= 1 51
imp 1691 1692
all 1693
imp 388 89
imp 1645 1695
imp 1696 89
imp 1697 89
imp 424 1698
imp 1699 89
imp 1700 89
all 1701
imp 1702 89
imp 1703 89
all 1704
imp 1705 89
= 169 608
imp 1707 89
all 1708
imp 1709 89
imp 1710 449
all 1711
all 1712
* 241 5
s 1714
= 372 1715
imp 1716 89
all 1717
imp 1718 89
* 1 1715
+ 1720 112
= 17 1721
imp 1722 89
all 1723
imp 1724 89
imp 1725 89
imp 1719 1726
imp 1727 89
imp 1728 89
imp 1713 1729
imp 1730 89
imp 1731 89
imp 424 1732
imp 1733 89
imp 1734 89
all 1735
imp 1736 89
imp 1737 89
all 1738
imp 1739 89
* 168 1
= 5 1741
imp 1742 89
imp 1740 1743
imp 1744 89
imp 1745 89
all 1746
imp 1747 89
imp 1706 1748
all 1749
all 1750
imp 1638 1225
all 1752
all 1753
= 239 1715
imp 1755 89
all 1756
imp 1757 89
+ 1720 127
= 17 1759
imp 1760 89
all 1761
imp 1762 89
imp 1763 89
imp 1758 1764
imp 1765 89
imp 1766 89
imp 1713 1767
imp 1768 89
imp 1769 89
imp 424 1770
imp 1771 89
imp 1772 89
all 1773
imp 1774 89
imp 1775 89
all 1776
imp 1777 89
imp 1740 104
imp 1778 1779
all 1780
all 1781
all 1782
+ 609 1
= 1784 525
imp 1785 89
all 1786
imp 1787 89
= 127 0
imp 1788 1789
= 853 608
imp 1791 89
all 1792
imp 1793 89
= 858 955
v n15
= 169 1796
imp 1797 89
all 1798
imp 1799 89
imp 1800 449
all 1801
all 1802
* 710 5
s 1804
= 453 1805
imp 1806 89
all 1807
imp 1808 89
* 1 1805
+ 1810 240
= 17 1811
imp 1812 89
all 1813
imp 1814 89
imp 1815 89
imp 1809 1816
imp 1817 89
imp 1818 89
imp 1803 1819
imp 1820 89
imp 1821 89
imp 424 1822
imp 1823 89
imp 1824 89
all 1825
imp 1826 89
imp 1827 89
all 1828
imp 1829 89
* 59 407
= 1831 17
imp 1832 89
imp 553 1833
imp 1834 89
imp 1835 89
imp 930 1836
imp 1837 89
imp 1838 89
imp 1830 1839
imp 1840 89
imp 1841 89
imp 1795 1842
imp 1843 89
imp 1844 89
all 1845
imp 1846 89
imp 1847 89
all 1848
imp 1849 89
imp 1850 89
all 1851
imp 1852 89
imp 1853 89
all 1854
imp 1855 89
imp 1794 1856
imp 1857 89
imp 1790 1858
imp 1859 89
+ 240 112
= 1861 525
= 169 393
imp 1863 89
all 1864
imp 1865 89
imp 1866 449
all 1867
all 1868
s 584
* 1870 5
s 1871
= 453 1872
imp 1873 89
all 1874
imp 1875 89
* 1 1872
+ 1877 240
= 17 1878
imp 1879 89
all 1880
imp 1881 89
imp 1882 89
imp 1876 1883
imp 1884 89
imp 1885 89
imp 1869 1886
imp 1887 89
imp 1888 89
imp 424 1889
imp 1890 89
imp 1891 89
all 1892
imp 1893 89
imp 1894 89
all 1895
imp 1896 89
imp 959 449
all 1898
all 1899
= 239 980
imp 1901 89
all 1902
imp 1903 89
+ 985 127
= 17 1905
imp 1906 89
all 1907
imp 1908 89
imp 1909 89
imp 1904 1910
imp 1911 89
imp 1912 89
imp 1900 1913
imp 1914 89
imp 1915 89
imp 424 1916
imp 1917 89
imp 1918 89
all 1919
imp 1920 89
imp 1921 89
all 1922
imp 1923 89
* 59 127
= 1925 17
imp 553 1926
imp 1924 1927
imp 1897 1928
imp 1862 1929
imp 1860 1930
all 1931
all 1932
all 1933
all 1934
all 1935
all 1936
all 1937
= 372 17
imp 1939 89
all 1940
imp 1941 89
imp 1942 191
imp 1926 89
imp 553 1944
imp 1945 89
imp 1946 89
imp 1924 1947
imp 1948 89
imp 1949 89
imp 1897 1950
imp 1951 89
imp 1952 89
imp 1862 1953
imp 1954 89
imp 1955 89
all 1956
imp 1957 89
imp 1958 89
all 1959
imp 1960 89
imp 1961 89
all 1962
imp 1963 89
imp 1964 89
all 1965
imp 1966 89
imp 1339 1967
imp 1968 89
imp 1943 1969
imp 1970 89
imp 1971 191
imp 1942 1972
all 1973
all 1974
all 1975
= 239 112
imp 1977 89
all 1978
imp 1979 89
imp 1980 400
= 113 127
imp 1982 89
all 1983
imp 1984 89
+ 525 112
= 1986 608
= 169 902
imp 1988 89
all 1989
imp 1990 89
imp 1991 449
all 1992
all 1993
* 1051 5
s 1995
= 453 1996
imp 1997 89
all 1998
imp 1999 89
* 1 1996
+ 2001 240
= 17 2002
imp 2003 89
all 2004
imp 2005 89
imp 2006 89
imp 2000 2007
imp 2008 89
imp 2009 89
imp 1994 2010
imp 2011 89
imp 2012 89
imp 424 2013
imp 2014 89
imp 2015 89
all 2016
imp 2017 89
imp 2018 89
all 2019
imp 2020 89
= 239 1872
imp 2022 89
all 2023
imp 2024 89
+ 1877 127
= 17 2026
imp 2027 89
all 2028
imp 2029 89
imp 2030 89
imp 2025 2031
imp 2032 89
imp 2033 89
imp 1869 2034
imp 2035 89
imp 2036 89
imp 424 2037
imp 2038 89
imp 2039 89
all 2040
imp 2041 89
imp 2042 89
all 2043
imp 2044 89
imp 2045 559
imp 2046 89
imp 2047 89
imp 2021 2048
imp 2049 89
imp 2050 89
imp 1987 2051
imp 2052 89
imp 2053 89
all 2054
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
imp 1985 2065
imp 2066 89
imp 1981 2067
imp 2068 89
imp 1980 191
imp 2045 1947
imp 2071 89
imp 2072 89
imp 2021 2073
imp 2074 89
imp 2075 89
imp 1987 2076
imp 2077 89
imp 2078 89
all 2079
imp 2080 89
imp 2081 89
all 2082
imp 2083 89
imp 2084 89
all 2085
imp 2086 89
imp 2087 89
all 2088
imp 2089 89
imp 1985 2090
imp 2091 89
imp 2070 2092
imp 2093 89
imp 2094 104
imp 2069 2095
all 2096
all 2097
all 2098
all 2099
imp 1926 1860
imp 553 2101
imp 1924 2102
imp 1897 2103
imp 1862 2104
all 2105
all 2106
all 2107
all 2108
all 2109
all 2110
all 2111
= 51 0
imp 1050 2113
+ 0 112
= 2115 127
imp 588 449
all 2117
all 2118
= 453 611
imp 2120 89
all 2121
imp 2122 89
+ 616 240
= 17 2124
imp 2125 89
all 2126
imp 2127 89
imp 2128 89
imp 2123 2129
imp 2130 89
imp 2131 89
imp 2119 2132
imp 2133 89
imp 2134 89
imp 424 2135
imp 2136 89
imp 2137 89
all 2138
imp 2139 89
imp 2140 89
all 2141
imp 2142 89
= 239 358
imp 2144 89
all 2145
imp 2146 89
+ 363 127
= 17 2148
imp 2149 89
all 2150
imp 2151 89
imp 2152 89
imp 2147 2153
imp 2154 89
imp 2155 89
imp 1200 2156
imp 2157 89
imp 2158 89
imp 424 2159
imp 2160 89
imp 2161 89
all 2162
imp 2163 89
imp 2164 89
all 2165
imp 2166 89
* 59 51
= 2168 17
imp 2169 89
imp 553 2170
imp 2171 89
imp 2172 89
imp 2167 2173
imp 2174 89
imp 2175 89
imp 2143 2176
imp 2177 89
imp 2178 89
imp 2116 2179
imp 2180 89
imp 2181 89
all 2182
imp 2183 89
imp 2184 89
all 2185
imp 2186 89
imp 2187 89
all 2188
imp 2189 89
imp 2190 89
all 2191
imp 2192 89
imp 97 2193
imp 2194 89
imp 2114 2195
imp 2196 89
all 2197
* 5 525
s 2199
+ 2200 1
= 2201 435
imp 2202 89
all 2203
imp 2204 89
+ 440 2199
= 127 2206
imp 2207 89
all 2208
imp 2209 89
imp 2210 89
imp 2205 2211
imp 2212 89
imp 307 2213
imp 1197 2214
all 2215
all 2216
imp 2217 1680
imp 2218 89
imp 2219 89
imp 424 2220
imp 2221 89
imp 2222 89
all 2223
imp 2224 89
imp 2225 89
all 2226
imp 2227 89
imp 2228 1692
all 2229
all 2230
= 453 0
imp 2232 89
all 2233
imp 2234 89
imp 2235 400
= 2 240
imp 2237 89
all 2238
imp 2239 89
= 2115 407
= 453 492
imp 2242 89
all 2243
imp 2244 89
+ 497 240
= 17 2246
imp 2247 89
all 2248
imp 2249 89
imp 2250 89
imp 2245 2251
imp 2252 89
imp 2253 89
imp 490 2254
imp 2255 89
imp 2256 89
imp 424 2257
imp 2258 89
imp 2259 89
all 2260
imp 2261 89
imp 2262 89
all 2263
imp 2264 89
imp 2167 559
imp 2266 89
imp 2267 89
imp 2265 2268
imp 2269 89
imp 2270 89
imp 2241 2271
imp 2272 89
imp 2273 89
all 2274
imp 2275 89
imp 2276 89
all 2277
imp 2278 89
imp 2279 89
all 2280
imp 2281 89
imp 2282 89
all 2283
imp 2284 89
imp 2240 2285
imp 2286 89
imp 2236 2287
imp 2288 89
* 5 407
s 2290
+ 2291 1
= 2292 435
imp 2293 89
all 2294
imp 2295 89
+ 440 2290
= 127 2297
imp 2298 89
all 2299
imp 2300 89
imp 2301 89
imp 2296 2302
imp 2303 89
imp 307 2304
imp 1197 2305
all 2306
all 2307
imp 2308 1680
imp 2309 89
imp 2310 89
imp 424 2311
imp 2312 89
imp 2313 89
all 2314
imp 2315 89
imp 2316 89
all 2317
imp 2318 89
imp 2319 638
imp 2320 89
imp 2321 89
imp 2289 2322
imp 2323 89
imp 2324 89
all 2325
imp 2326 89
imp 2327 89
all 2328
imp 2329 89
imp 2330 1692
all 2331
all 2332
all 2333
* 411 5
s 2335
= 372 2336
imp 2337 89
all 2338
imp 2339 89
* 1 2336
+ 2341 112
= 17 2342
imp 2343 89
all 2344
imp 2345 89
imp 2346 89
imp 2340 2347
imp 2348 89
= 7 51
imp 2350 89
all 2351
imp 2352 89
imp 2353 1171
all 2354
imp 2355 89
imp 2349 2356
imp 2357 89
imp 2358 89
imp 371 2359
imp 2360 89
imp 2361 89
all 2362
imp 2363 89
imp 2364 89
all 2365
imp 2366 89
imp 2367 1692
all 2368
all 2369
all 2370
* 5 240
s 2372
+ 2373 1
= 2374 435
imp 2375 89
all 2376
imp 2377 89
+ 440 2372
= 127 2379
imp 2380 89
all 2381
imp 2382 89
imp 2383 89
imp 2378 2384
imp 2385 89
imp 307 2386
imp 1197 2387
all 2388
all 2389
imp 2390 1201
imp 2391 89
imp 2392 89
imp 424 2393
imp 2394 89
imp 2395 89
all 2396
imp 2397 89
imp 2398 89
all 2399
imp 2400 89
all 2401
+ 1870 1
= 2403 240
imp 2404 89
all 2405
imp 2406 89
imp 2407 400
= 402 584
imp 2409 89
all 2410
imp 2411 89
= 408 902
= 169 454
imp 2414 89
all 2415
imp 2416 89
imp 2417 449
all 2418
all 2419
s 1796
* 2421 5
s 2422
= 453 2423
imp 2424 89
all 2425
imp 2426 89
* 1 2423
+ 2428 240
= 17 2429
imp 2430 89
all 2431
imp 2432 89
imp 2433 89
imp 2427 2434
imp 2435 89
imp 2436 89
imp 2420 2437
imp 2438 89
imp 2439 89
imp 424 2440
imp 2441 89
imp 2442 89
all 2443
imp 2444 89
imp 2445 89
all 2446
imp 2447 89
imp 2448 562
imp 2449 89
imp 2450 89
imp 2413 2451
imp 2452 89
imp 2453 89
all 2454
imp 2455 89
imp 2456 89
all 2457
imp 2458 89
imp 2459 89
all 2460
imp 2461 89
imp 2462 89
all 2463
imp 2464 89
imp 2412 2465
imp 2466 89
imp 2408 2467
imp 2468 89
* 5 902
s 2470
+ 2471 1
= 2472 435
imp 2473 89
all 2474
imp 2475 89
+ 440 2470
= 127 2477
imp 2478 89
all 2479
imp 2480 89
imp 2481 89
imp 2476 2482
imp 2483 89
imp 307 2484
imp 588 2485
all 2486
all 2487
imp 2488 625
imp 2489 89
imp 2490 89
imp 424 2491
imp 2492 89
imp 2493 89
all 2494
imp 2495 89
imp 2496 89
all 2497
imp 2498 89
imp 2499 638
imp 2500 89
imp 2501 89
imp 2469 2502
imp 2503 89
imp 2504 89
all 2505
imp 2506 89
imp 2507 89
all 2508
imp 2509 89
imp 2510 668
imp 2511 89
imp 2512 89
imp 336 2513
imp 2514 89
imp 2515 89
all 2516
imp 2517 89
imp 2518 89
all 2519
imp 2520 89
imp 1050 2521
all 2522
imp 2523 89
imp 371 2524
imp 2525 89
imp 2526 89
imp 371 2527
imp 2528 89
imp 2529 89
all 2530
imp 2531 89
imp 2532 89
all 2533
imp 2534 89
all 2535
all 2536
= 0 0
imp 186 2538
+ 127 112
= 2540 240
= 453 980
imp 2542 89
all 2543
imp 2544 89
+ 985 240
= 17 2546
imp 2547 89
all 2548
imp 2549 89
imp 2550 89
imp 2545 2551
imp 2552 89
imp 2553 89
imp 1900 2554
imp 2555 89
imp 2556 89
imp 424 2557
imp 2558 89
imp 2559 89
all 2560
imp 2561 89
imp 2562 89
all 2563
imp 2564 89
= 239 611
imp 2566 89
all 2567
imp 2568 89
+ 616 127
= 17 2570
imp 2571 89
all 2572
imp 2573 89
imp 2574 89
imp 2569 2575
imp 2576 89
imp 2577 89
imp 2119 2578
imp 2579 89
imp 2580 89
imp 424 2581
imp 2582 89
imp 2583 89
all 2584
imp 2585 89
imp 2586 89
all 2587
imp 2588 89
* 59 0
= 2590 17
imp 2591 89
imp 553 2592
imp 2593 89
imp 2594 89
imp 2589 2595
imp 2596 89
imp 2597 89
imp 2565 2598
imp 2599 89
imp 2600 89
imp 2541 2601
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
imp 204 2615
imp 2616 89
imp 2539 2617
imp 2618 89
imp 186 2619
all 2620
all 2621
+ 261 17
= 2623 127
= 453 127
imp 2625 89
all 2626
imp 2627 89
imp 2628 400
= 128 240
imp 2630 89
all 2631
imp 2632 89
+ 608 112
= 2634 407
= 239 1996
imp 2636 89
all 2637
imp 2638 89
+ 2001 127
= 17 2640
imp 2641 89
all 2642
imp 2643 89
imp 2644 89
imp 2639 2645
imp 2646 89
imp 2647 89
imp 1994 2648
imp 2649 89
imp 2650 89
imp 424 2651
imp 2652 89
imp 2653 89
all 2654
imp 2655 89
imp 2656 89
all 2657
imp 2658 89
imp 2659 559
imp 2660 89
imp 2661 89
imp 2265 2662
imp 2663 89
imp 2664 89
imp 2635 2665
imp 2666 89
imp 2667 89
all 2668
imp 2669 89
imp 2670 89
all 2671
imp 2672 89
imp 2673 89
all 2674
imp 2675 89
imp 2676 89
all 2677
imp 2678 89
imp 2633 2679
imp 2680 89
imp 2629 2681
imp 2682 89
= 453 238
imp 2684 89
all 2685
imp 2686 89
imp 2687 191
= 239 240
imp 2689 89
all 2690
imp 2691 89
+ 609 112
= 2693 407
= 169 903
imp 2695 89
all 2696
imp 2697 89
imp 2698 449
all 2699
all 2700
s 1051
* 2702 5
s 2703
= 239 2704
imp 2705 89
all 2706
imp 2707 89
* 1 2704
+ 2709 127
= 17 2710
imp 2711 89
all 2712
imp 2713 89
imp 2714 89
imp 2708 2715
imp 2716 89
imp 2717 89
imp 2701 2718
imp 2719 89
imp 2720 89
imp 424 2721
imp 2722 89
imp 2723 89
all 2724
imp 2725 89
imp 2726 89
all 2727
imp 2728 89
imp 2729 1947
imp 2730 89
imp 2731 89
imp 2265 2732
imp 2733 89
imp 2734 89
imp 2694 2735
imp 2736 89
imp 2737 89
all 2738
imp 2739 89
imp 2740 89
all 2741
imp 2742 89
imp 2743 89
all 2744
imp 2745 89
imp 2746 89
all 2747
imp 2748 89
imp 2692 2749
imp 2750 89
imp 2688 2751
imp 2752 89
s 241
+ 2754 1
= 2755 238
imp 2756 89
all 2757
imp 2758 89
imp 2759 216
= 2693 846
= 169 710
imp 2762 89
all 2763
imp 2764 89
imp 2765 449
all 2766
all 2767
s 394
* 2769 5
s 2770
= 453 2771
imp 2772 89
all 2773
imp 2774 89
* 1 2771
+ 2776 240
= 17 2777
imp 2778 89
all 2779
imp 2780 89
imp 2781 89
imp 2775 2782
imp 2783 89
imp 2784 89
imp 2768 2785
imp 2786 89
imp 2787 89
imp 424 2788
imp 2789 89
imp 2790 89
all 2791
imp 2792 89
imp 2793 89
all 2794
imp 2795 89
+ 240 127
* 59 2797
= 2798 17
imp 2799 89
imp 553 2800
imp 2801 89
imp 2802 89
imp 2729 2803
imp 2804 89
imp 2805 89
imp 2796 2806
imp 2807 89
imp 2808 89
imp 2761 2809
imp 2810 89
imp 2811 89
all 2812
imp 2813 89
imp 2814 89
all 2815
imp 2816 89
imp 2817 89
all 2818
imp 2819 89
imp 2820 89
all 2821
imp 2822 89
imp 245 2823
imp 2824 89
imp 2760 2825
imp 2826 89
imp 2753 2827
imp 2683 2828
imp 2624 2829
all 2830
all 2831
all 2832
all 2833
all 2834
imp 180 2113
= 2540 127
imp 2589 2173
imp 2838 89
imp 2839 89
imp 2143 2840
imp 2841 89
imp 2842 89
imp 2837 2843
imp 2844 89
imp 2845 89
all 2846
imp 2847 89
imp 2848 89
all 2849
imp 2850 89
imp 2851 89
all 2852
imp 2853 89
imp 2854 89
all 2855
imp 2856 89
imp 92 2857
imp 2858 89
imp 2836 2859
imp 2860 89
all 2861
= 239 261
imp 2863 89
all 2864
imp 2865 89
imp 2866 191
= 372 127
imp 2868 89
all 2869
imp 2870 89
+ 526 112
= 2872 608
= 169 394
imp 2874 89
all 2875
imp 2876 89
imp 2877 449
all 2878
all 2879
s 1870
* 2881 5
s 2882
= 239 2883
imp 2884 89
all 2885
imp 2886 89
* 1 2883
+ 2888 127
= 17 2889
imp 2890 89
all 2891
imp 2892 89
imp 2893 89
imp 2887 2894
imp 2895 89
imp 2896 89
imp 2880 2897
imp 2898 89
imp 2899 89
imp 424 2900
imp 2901 89
imp 2902 89
all 2903
imp 2904 89
imp 2905 89
all 2906
imp 2907 89
imp 2908 1947
imp 2909 89
imp 2910 89
imp 2021 2911
imp 2912 89
imp 2913 89
imp 2873 2914
imp 2915 89
imp 2916 89
all 2917
imp 2918 89
imp 2919 89
all 2920
imp 2921 89
imp 2922 89
all 2923
imp 2924 89
imp 2925 89
all 2926
imp 2927 89
imp 2871 2928
imp 2929 89
imp 2867 2930
imp 2931 89
+ 373 1
= 2933 261
imp 2934 89
all 2935
imp 2936 89
imp 2937 216
= 372 238
imp 2939 89
all 2940
imp 2941 89
= 2872 609
= 453 2704
imp 2944 89
all 2945
imp 2946 89
+ 2709 240
= 17 2948
imp 2949 89
all 2950
imp 2951 89
imp 2952 89
imp 2947 2953
imp 2954 89
imp 2955 89
imp 2701 2956
imp 2957 89
imp 2958 89
imp 424 2959
imp 2960 89
imp 2961 89
all 2962
imp 2963 89
imp 2964 89
all 2965
imp 2966 89
imp 2908 2803
imp 2968 89
imp 2969 89
imp 2967 2970
imp 2971 89
imp 2972 89
imp 2943 2973
imp 2974 89
imp 2975 89
all 2976
imp 2977 89
imp 2978 89
all 2979
imp 2980 89
imp 2981 89
all 2982
imp 2983 89
imp 2984 89
all 2985
imp 2986 89
imp 2942 2987
imp 2988 89
imp 2938 2989
imp 2990 89
imp 2932 2991
imp 2069 2992
all 2993
all 2994
all 2995
all 2996
imp 1971 89
all 2998
imp 2999 89
all 3000
all 3001
* 5 608
s 3003
+ 3004 1
= 3005 435
imp 3006 89
all 3007
imp 3008 89
+ 440 3003
= 127 3010
imp 3011 89
all 3012
imp 3013 89
imp 3014 89
imp 3009 3015
imp 3016 89
imp 307 3017
imp 1551 3018
all 3019
all 3020
imp 3021 1627
imp 3022 89
imp 3023 89
imp 424 3024
imp 3025 89
imp 3026 89
all 3027
imp 3028 89
imp 3029 89
all 3030
imp 3031 89
imp 1642 3018
all 3033
all 3034
* 112 240
s 3036
+ 3037 1
= 3038 375
imp 3039 89
all 3040
imp 3041 89
+ 380 3036
= 17 3043
imp 3044 89
all 3045
imp 3046 89
imp 3047 89
imp 3042 3048
imp 3049 89
imp 3050 89
imp 3035 3051
imp 3052 89
imp 3053 89
imp 424 3054
imp 3055 89
imp 3056 89
all 3057
imp 3058 89
imp 3059 89
all 3060
imp 3061 89
imp 3032 3062
all 3063
all 3064
all 3065
imp 3032 89
all 3067
imp 3068 89
all 3069
all 3070
= 7 525
imp 3072 89
all 3073
imp 3074 89
+ 903 1
= 3076 240
imp 3077 89
all 3078
imp 3079 89
imp 3080 400
= 402 902
imp 3082 89
all 3083
imp 3084 89
= 408 1796
v n20
= 169 3087
imp 3088 89
all 3089
imp 3090 89
imp 3091 449
all 3092
all 3093
s 1063
* 3095 5
s 3096
= 453 3097
imp 3098 89
all 3099
imp 3100 89
* 1 3097
+ 3102 240
= 17 3103
imp 3104 89
all 3105
imp 3106 89
imp 3107 89
imp 3101 3108
imp 3109 89
imp 3110 89
imp 3094 3111
imp 3112 89
imp 3113 89
imp 424 3114
imp 3115 89
imp 3116 89
all 3117
imp 3118 89
imp 3119 89
all 3120
imp 3121 89
imp 3122 562
imp 3123 89
imp 3124 89
imp 3086 3125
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
imp 3085 3139
imp 3140 89
imp 3081 3141
imp 3142 89
* 5 1796
s 3144
+ 3145 1
= 3146 435
imp 3147 89
all 3148
imp 3149 89
+ 440 3144
= 127 3151
imp 3152 89
all 3153
imp 3154 89
imp 3155 89
imp 3150 3156
imp 3157 89
imp 307 3158
imp 588 3159
all 3160
all 3161
imp 3162 625
imp 3163 89
imp 3164 89
imp 424 3165
imp 3166 89
imp 3167 89
all 3168
imp 3169 89
imp 3170 89
all 3171
imp 3172 89
imp 3173 638
imp 3174 89
imp 3175 89
imp 3143 3176
imp 3177 89
imp 3178 89
all 3179
imp 3180 89
imp 3181 89
all 3182
imp 3183 89
imp 3184 668
imp 3185 89
imp 3186 89
imp 336 3187
imp 3188 89
imp 3189 89
all 3190
imp 3191 89
imp 3192 89
all 3193
imp 3194 89
imp 3075 3195
all 3196
imp 3197 89
imp 1766 3198
imp 3199 89
imp 3200 89
imp 371 3201
imp 3202 89
imp 3203 89
all 3204
imp 3205 89
imp 3206 89
all 3207
imp 3208 89
= 1784 240
imp 3210 89
all 3211
imp 3212 89
imp 3213 400
= 402 608
imp 3215 89
all 3216
imp 3217 89
= 408 955
imp 1830 562
imp 3220 89
imp 3221 89
imp 3219 3222
imp 3223 89
imp 3224 89
all 3225
imp 3226 89
imp 3227 89
all 3228
imp 3229 89
imp 3230 89
all 3231
imp 3232 89
imp 3233 89
all 3234
imp 3235 89
imp 3218 3236
imp 3237 89
imp 3214 3238
imp 3239 89
* 5 955
s 3241
+ 3242 1
= 3243 435
imp 3244 89
all 3245
imp 3246 89
+ 440 3241
= 127 3248
imp 3249 89
all 3250
imp 3251 89
imp 3252 89
imp 3247 3253
imp 3254 89
imp 307 3255
imp 588 3256
all 3257
all 3258
imp 3259 625
imp 3260 89
imp 3261 89
imp 424 3262
imp 3263 89
imp 3264 89
all 3265
imp 3266 89
imp 3267 89
all 3268
imp 3269 89
imp 3270 638
imp 3271 89
imp 3272 89
imp 3240 3273
imp 3274 89
imp 3275 89
all 3276
imp 3277 89
imp 3278 89
all 3279
imp 3280 89
s 2540
+ 3282 1
* 2754 5
s 3284
= 3283 3285
imp 3286 89
all 3287
imp 3288 89
* 1 3285
+ 3290 2540
= 17 3291
imp 3292 89
all 3293
imp 3294 89
imp 3295 89
imp 3289 3296
imp 3297 89
= 7 526
imp 3299 89
all 3300
imp 3301 89
imp 3302 3195
all 3303
imp 3304 89
imp 3298 3305
imp 3306 89
imp 3307 89
imp 371 3308
imp 3309 89
imp 3310 89
all 3311
imp 3312 89
imp 3313 89
all 3314
imp 3315 89
imp 3281 3316
imp 3209 3317
all 3318
all 3319
all 3320
all 3321
all 3322
= 7 240
imp 3324 89
all 3325
imp 3326 89
imp 3327 679
all 3328
imp 3329 89
imp 1547 3330
imp 3331 89
imp 3332 89
imp 371 3333
imp 3334 89
imp 3335 89
all 3336
imp 3337 89
imp 3338 89
all 3339
imp 3340 89
imp 3341 89
all 3342
imp 3343 89
all 3344
all 3345
all 3346
= 17 0
imp 2759 3348
* 59 525
= 3350 17
imp 3351 89
imp 553 3352
imp 3353 89
imp 3354 89
imp 2729 3355
imp 3356 89
imp 3357 89
imp 2796 3358
imp 3359 89
imp 3360 89
imp 2761 3361
imp 3362 89
imp 3363 89
all 3364
imp 3365 89
imp 3366 89
all 3367
imp 3368 89
imp 3369 89
all 3370
imp 3371 89
imp 3372 89
all 3373
imp 3374 89
imp 245 3375
imp 3376 89
imp 3349 3377
imp 3378 89
imp 2753 1017
imp 2683 3380
imp 3379 3381
all 3382
all 3383
all 3384
all 3385
all 3386
imp 3035 1695
imp 3388 89
imp 3389 89
imp 424 3390
imp 3391 89
imp 3392 89
all 3393
imp 3394 89
imp 3395 89
all 3396
imp 3397 89
imp 1710 2305
all 3399
all 3400
imp 3401 1729
imp 3402 89
imp 3403 89
imp 424 3404
imp 3405 89
imp 3406 89
all 3407
imp 3408 89
imp 3409 89
all 3410
imp 3411 89
* 1 112
= 5 3413
imp 3414 89
imp 3412 3415
imp 3416 89
imp 3417 89
all 3418
imp 3419 89
imp 3398 3420
all 3421
all 3422
all 3423
imp 3401 1767
imp 3425 89
imp 3426 89
imp 424 3427
imp 3428 89
imp 3429 89
all 3430
imp 3431 89
imp 3432 89
all 3433
imp 3434 89
imp 3412 104
imp 3435 3436
all 3437
all 3438
all 3439
all 3440
= 169 609
imp 3442 89
all 3443
imp 3444 89
imp 3445 2305
all 3446
all 3447
= 372 3285
imp 3449 89
all 3450
imp 3451 89
+ 3290 112
= 17 3453
imp 3454 89
all 3455
imp 3456 89
imp 3457 89
imp 3452 3458
imp 3459 89
imp 3460 89
imp 3448 3461
imp 3462 89
imp 3463 89
imp 424 3464
imp 3465 89
imp 3466 89
all 3467
imp 3468 89
imp 3469 89
all 3470
imp 3471 89
* 5 112
= 1 3473
imp 3472 3474
imp 3435 3475
all 3476
all 3477
all 3478
all 3479
s 846
+ 3481 1
= 3482 526
imp 3483 89
all 3484
imp 3485 89
imp 3486 400
+ 526 1
= 3488 846
imp 3489 89
all 3490
imp 3491 89
+ 1870 112
= 3493 394
= 169 1071
imp 3495 89
all 3496
imp 3497 89
imp 3498 449
all 3499
all 3500
s 867
* 3502 5
s 3503
= 453 3504
imp 3505 89
all 3506
imp 3507 89
* 1 3504
+ 3509 240
= 17 3510
imp 3511 89
all 3512
imp 3513 89
imp 3514 89
imp 3508 3515
imp 3516 89
imp 3517 89
imp 3501 3518
imp 3519 89
imp 3520 89
imp 424 3521
imp 3522 89
imp 3523 89
all 3524
imp 3525 89
imp 3526 89
all 3527
imp 3528 89
= 169 867
imp 3530 89
all 3531
imp 3532 89
imp 3533 449
all 3534
all 3535
s 903
* 3537 5
s 3538
= 239 3539
imp 3540 89
all 3541
imp 3542 89
* 1 3539
+ 3544 127
= 17 3545
imp 3546 89
all 3547
imp 3548 89
imp 3549 89
imp 3543 3550
imp 3551 89
imp 3552 89
imp 3536 3553
imp 3554 89
imp 3555 89
imp 424 3556
imp 3557 89
imp 3558 89
all 3559
imp 3560 89
imp 3561 89
all 3562
imp 3563 89
imp 3564 559
imp 3565 89
imp 3566 89
imp 3529 3567
imp 3568 89
imp 3569 89
imp 3494 3570
imp 3571 89
imp 3572 89
all 3573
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
imp 3492 3584
imp 3585 89
imp 3487 3586
imp 3587 89
= 169 1051
imp 3589 89
all 3590
imp 3591 89
imp 3592 975
all 3593
all 3594
* 3481 5
s 3596
= 372 3597
imp 3598 89
all 3599
imp 3600 89
* 1 3597
+ 3602 112
= 17 3603
imp 3604 89
all 3605
imp 3606 89
imp 3607 89
imp 3601 3608
imp 3609 89
imp 3610 89
imp 3595 3611
imp 3612 89
imp 3613 89
imp 424 3614
imp 3615 89
imp 3616 89
all 3617
imp 3618 89
imp 3619 89
all 3620
imp 3621 89
= 127 59
imp 3623 89
imp 3622 3624
imp 3625 89
imp 3626 89
imp 3588 3627
imp 3628 89
imp 3629 89
all 3630
imp 3631 89
imp 3632 89
all 3633
imp 3634 89
= 847 526
imp 3636 89
all 3637
imp 3638 89
imp 3639 400
= 3488 407
imp 3641 89
all 3642
imp 3643 89
= 3493 393
imp 894 3567
imp 3646 89
imp 3647 89
imp 3645 3648
imp 3649 89
imp 3650 89
all 3651
imp 3652 89
imp 3653 89
all 3654
imp 3655 89
imp 3656 89
all 3657
imp 3658 89
imp 3659 89
all 3660
imp 3661 89
imp 3644 3662
imp 3663 89
imp 3640 3664
imp 3665 89
= 112 59
imp 3667 89
imp 3622 3668
imp 3669 89
imp 3670 89
imp 3666 3671
imp 3672 89
imp 3673 89
all 3674
imp 3675 89
imp 3676 89
all 3677
imp 3678 89
* 127 1
+ 5 3680
= 17 3681
imp 1016 3682
imp 3679 3683
imp 3635 3684
all 3685
all 3686
all 3687
all 3688
all 3689
all 3690
s 526
* 3692 5
s 3693
= 453 3694
imp 3695 89
all 3696
imp 3697 89
* 1 3694
+ 3699 240
= 17 3700
imp 3701 89
all 3702
imp 3703 89
imp 3704 89
imp 3698 3705
imp 3706 89
= 7 609
imp 3708 89
all 3709
imp 3710 89
s 710
+ 3712 1
= 3713 240
imp 3714 89
all 3715
imp 3716 89
imp 3717 400
= 402 710
imp 3719 89
all 3720
imp 3721 89
= 408 1071
s 723
= 169 3724
imp 3725 89
all 3726
imp 3727 89
imp 3728 449
all 3729
all 3730
s 731
* 3732 5
s 3733
= 453 3734
imp 3735 89
all 3736
imp 3737 89
* 1 3734
+ 3739 240
= 17 3740
imp 3741 89
all 3742
imp 3743 89
imp 3744 89
imp 3738 3745
imp 3746 89
imp 3747 89
imp 3731 3748
imp 3749 89
imp 3750 89
imp 424 3751
imp 3752 89
imp 3753 89
all 3754
imp 3755 89
imp 3756 89
all 3757
imp 3758 89
imp 3759 562
imp 3760 89
imp 3761 89
imp 3723 3762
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
imp 3722 3776
imp 3777 89
imp 3718 3778
imp 3779 89
imp 3780 812
imp 3781 89
imp 3782 89
all 3783
imp 3784 89
imp 3785 89
all 3786
imp 3787 89
imp 3788 668
imp 3789 89
imp 3790 89
imp 336 3791
imp 3792 89
imp 3793 89
all 3794
imp 3795 89
imp 3796 89
all 3797
imp 3798 89
imp 3711 3799
all 3800
imp 3801 89
imp 3707 3802
imp 3803 89
imp 3804 89
imp 371 3805
imp 3806 89
imp 3807 89
all 3808
imp 3809 89
imp 3810 89
all 3811
imp 3812 89
= 239 3694
imp 3814 89
all 3815
imp 3816 89
+ 3699 127
= 17 3818
imp 3819 89
all 3820
imp 3821 89
imp 3822 89
imp 3817 3823
imp 3824 89
imp 3711 831
all 3826
imp 3827 89
imp 3825 3828
imp 3829 89
imp 3830 89
imp 371 3831
imp 3832 89
imp 3833 89
all 3834
imp 3835 89
imp 3836 89
all 3837
imp 3838 89
imp 541 834
imp 3840 89
imp 3841 89
imp 371 3842
imp 3843 89
imp 3844 89
all 3845
imp 3846 89
imp 3847 89
all 3848
imp 3849 89
imp 3850 3682
imp 3839 3851
imp 3813 3852
all 3853
all 3854
all 3855
all 3856
all 3857
all 3858
imp 1728 3198
imp 3860 89
imp 3861 89
imp 371 3862
imp 3863 89
imp 3864 89
all 3865
imp 3866 89
imp 3867 89
all 3868
imp 3869 89
imp 3870 104
imp 3209 3871
all 3872
all 3873
all 3874
all 3875
all 3876
= 239 17
imp 3878 89
all 3879
imp 3880 89
= 3488 127
imp 3882 89
all 3883
imp 3884 89
imp 3885 400
= 128 525
imp 3887 89
all 3888
imp 3889 89
= 2634 584
= 453 905
imp 3892 89
all 3893
imp 3894 89
+ 910 240
= 17 3896
imp 3897 89
all 3898
imp 3899 89
imp 3900 89
imp 3895 3901
imp 3902 89
imp 3903 89
imp 901 3904
imp 3905 89
imp 3906 89
imp 424 3907
imp 3908 89
imp 3909 89
all 3910
imp 3911 89
imp 3912 89
all 3913
imp 3914 89
imp 3915 2662
imp 3916 89
imp 3917 89
imp 3891 3918
imp 3919 89
imp 3920 89
all 3921
imp 3922 89
imp 3923 89
all 3924
imp 3925 89
imp 3926 89
all 3927
imp 3928 89
imp 3929 89
all 3930
imp 3931 89
imp 3890 3932
imp 3933 89
imp 3886 3934
imp 3935 89
* 5 584
s 3937
+ 3938 1
= 3939 435
imp 3940 89
all 3941
imp 3942 89
+ 440 3937
= 127 3944
imp 3945 89
all 3946
imp 3947 89
imp 3948 89
imp 3943 3949
imp 3950 89
imp 307 3951
imp 521 3952
all 3953
all 3954
imp 3955 542
imp 3956 89
imp 3957 89
imp 424 3958
imp 3959 89
imp 3960 89
all 3961
imp 3962 89
imp 3963 89
all 3964
imp 3965 89
imp 3966 638
imp 3967 89
imp 3968 89
imp 3936 3969
imp 3970 89
imp 3971 89
all 3972
imp 3973 89
imp 3974 89
all 3975
imp 3976 89
imp 3977 191
imp 3881 3978
all 3979
all 3980
all 3981
all 3982
imp 2469 641
imp 3984 89
imp 3985 89
all 3986
imp 3987 89
imp 3988 89
all 3989
imp 3990 89
imp 3991 668
imp 3992 89
imp 3993 89
imp 336 3994
imp 3995 89
imp 3996 89
all 3997
imp 3998 89
imp 3999 89
all 4000
imp 4001 89
imp 392 4002
all 4003
imp 4004 89
imp 388 4005
imp 4006 89
imp 4007 89
imp 371 4008
imp 4009 89
imp 4010 89
all 4011
imp 4012 89
imp 4013 89
all 4014
imp 4015 89
* 5 609
s 4017
+ 4018 1
= 4019 435
imp 4020 89
all 4021
imp 4022 89
+ 440 4017
= 127 4024
imp 4025 89
all 4026
imp 4027 89
imp 4028 89
imp 4023 4029
imp 4030 89
imp 307 4031
imp 1551 4032
all 4033
all 4034
imp 4035 1627
imp 4036 89
imp 4037 89
imp 424 4038
imp 4039 89
imp 4040 89
all 4041
imp 4042 89
imp 4043 89
all 4044
imp 4045 89
imp 4016 4046
all 4047
all 4048
all 4049
= 169 17
imp 4051 89
all 4052
imp 4053 89
imp 4054 191
= 25 17
imp 4056 89
all 4057
imp 4058 89
= 1861 240
imp 2565 1950
imp 4061 89
imp 4062 89
imp 4060 4063
imp 4064 89
imp 4065 89
all 4066
imp 4067 89
imp 4068 89
all 4069
imp 4070 89
imp 4071 89
all 4072
imp 4073 89
imp 4074 89
all 4075
imp 4076 89
imp 4059 4077
imp 4078 89
imp 4055 4079
imp 4080 89
imp 4081 1692
all 4082
all 4083
imp 521 3018
all 4085
all 4086
imp 4087 542
imp 4088 89
imp 4089 89
imp 424 4090
imp 4091 89
imp 4092 89
all 4093
imp 4094 89
imp 4095 89
all 4096
imp 4097 89
= 3488 525
imp 4099 89
all 4100
imp 4101 89
imp 4102 400
= 853 525
imp 4104 89
all 4105
imp 4106 89
= 858 584
imp 3915 933
imp 4109 89
imp 4110 89
imp 4108 4111
imp 4112 89
imp 4113 89
all 4114
imp 4115 89
imp 4116 89
all 4117
imp 4118 89
imp 4119 89
all 4120
imp 4121 89
imp 4122 89
all 4123
imp 4124 89
imp 4107 4125
imp 4126 89
imp 4103 4127
imp 4128 89
imp 959 3952
all 4130
all 4131
imp 4132 994
imp 4133 89
imp 4134 89
imp 424 4135
imp 4136 89
imp 4137 89
all 4138
imp 4139 89
imp 4140 89
all 4141
imp 4142 89
imp 4143 3668
imp 4144 89
imp 4145 89
imp 4129 4146
imp 4147 89
imp 4148 89
all 4149
imp 4150 89
imp 4151 89
all 4152
imp 4153 89
imp 4154 104
imp 4098 4155
all 4156
all 4157
all 4158
all 4159
imp 1710 2214
all 4161
all 4162
imp 4163 1729
imp 4164 89
imp 4165 89
imp 424 4166
imp 4167 89
imp 4168 89
all 4169
imp 4170 89
imp 4171 89
all 4172
imp 4173 89
= 453 240
imp 4175 89
all 4176
imp 4177 89
imp 4178 400
= 402 240
imp 4180 89
all 4181
imp 4182 89
= 408 407
imp 2265 562
imp 4185 89
imp 4186 89
imp 4184 4187
imp 4188 89
imp 4189 89
all 4190
imp 4191 89
imp 4192 89
all 4193
imp 4194 89
imp 4195 89
all 4196
imp 4197 89
imp 4198 89
all 4199
imp 4200 89
imp 4183 4201
imp 4202 89
imp 4179 4203
imp 4204 89
imp 588 2305
all 4206
all 4207
imp 4208 625
imp 4209 89
imp 4210 89
imp 424 4211
imp 4212 89
imp 4213 89
all 4214
imp 4215 89
imp 4216 89
all 4217
imp 4218 89
imp 4219 638
imp 4220 89
imp 4221 89
imp 4205 4222
imp 4223 89
imp 4224 89
all 4225
imp 4226 89
imp 4227 89
all 4228
imp 4229 89
imp 4174 4230
all 4231
all 4232
all 4233
= 3283 3694
imp 4235 89
all 4236
imp 4237 89
+ 3699 2540
= 17 4239
imp 4240 89
all 4241
imp 4242 89
imp 4243 89
imp 4238 4244
imp 4245 89
imp 3711 679
all 4247
imp 4248 89
imp 4246 4249
imp 4250 89
imp 4251 89
imp 371 4252
imp 4253 89
imp 4254 89
all 4255
imp 4256 89
imp 4257 89
all 4258
imp 4259 89
s 609
* 4261 5
s 4262
= 372 4263
imp 4264 89
all 4265
imp 4266 89
* 1 4263
+ 4268 112
= 17 4269
imp 4270 89
all 4271
imp 4272 89
imp 4273 89
imp 4267 4274
imp 4275 89
= 7 846
imp 4277 89
all 4278
imp 4279 89
imp 4280 3195
all 4281
imp 4282 89
imp 4276 4283
imp 4284 89
imp 4285 89
imp 371 4286
imp 4287 89
imp 4288 89
all 4289
imp 4290 89
imp 4291 89
all 4292
imp 4293 89
* 5 846
s 4295
+ 4296 1
= 4297 435
imp 4298 89
all 4299
imp 4300 89
+ 440 4295
= 127 4302
imp 4303 89
all 4304
imp 4305 89
imp 4306 89
imp 4301 4307
imp 4308 89
imp 307 4309
imp 588 4310
all 4311
all 4312
imp 4313 625
imp 4314 89
imp 4315 89
imp 424 4316
imp 4317 89
imp 4318 89
all 4319
imp 4320 89
imp 4321 89
all 4322
imp 4323 89
imp 4294 4324
imp 2469 812
imp 4326 89
imp 4327 89
all 4328
imp 4329 89
imp 4330 89
all 4331
imp 4332 89
imp 4333 668
imp 4334 89
imp 4335 89
imp 336 4336
imp 4337 89
imp 4338 89
all 4339
imp 4340 89
imp 4341 89
all 4342
imp 4343 89
imp 392 4344
all 4345
imp 4346 89
imp 388 4347
imp 4348 89
imp 4349 89
imp 371 4350
imp 4351 89
imp 4352 89
all 4353
imp 4354 89
imp 4355 89
all 4356
imp 4357 89
* 5 1870
s 4359
+ 4360 1
= 4361 435
imp 4362 89
all 4363
imp 4364 89
+ 440 4359
= 127 4366
imp 4367 89
all 4368
imp 4369 89
imp 4370 89
imp 4365 4371
imp 4372 89
imp 307 4373
imp 1551 4374
all 4375
all 4376
imp 4377 1627
imp 4378 89
imp 4379 89
imp 424 4380
imp 4381 89
imp 4382 89
all 4383
imp 4384 89
imp 4385 89
all 4386
imp 4387 89
imp 4358 4388
all 4389
hyp
spec 4049 17 4391
spec 4390 112 4392
spec 4325 8 4393
imp 4143 638
imp 4395 89
imp 4396 89
imp 4129 4397
imp 4398 89
imp 4399 89
all 4400
imp 4401 89
imp 4402 89
all 4403
imp 4404 89
imp 709 679
all 4406
imp 4407 89
imp 705 4408
imp 4409 89
imp 4410 89
imp 371 4411
imp 4412 89
imp 4413 89
all 4414
imp 4415 89
imp 4416 89
all 4417
imp 4418 89
= 7 407
imp 4420 89
all 4421
imp 4422 89
imp 4423 3195
all 4424
imp 4425 89
imp 2131 4426
imp 4427 89
imp 4428 89
imp 371 4429
imp 4430 89
imp 4431 89
all 4432
imp 4433 89
imp 4434 89
all 4435
imp 4436 89
= 1784 608
imp 4438 89
all 4439
imp 4440 89
imp 4441 400
+ 608 1
= 4443 608
imp 4444 89
all 4445
imp 4446 89
+ 955 112
= 4448 955
= 239 1805
imp 4450 89
all 4451
imp 4452 89
+ 1810 127
= 17 4454
imp 4455 89
all 4456
imp 4457 89
imp 4458 89
imp 4453 4459
imp 4460 89
imp 4461 89
imp 1803 4462
imp 4463 89
imp 4464 89
imp 424 4465
imp 4466 89
imp 4467 89
all 4468
imp 4469 89
imp 4470 89
all 4471
imp 4472 89
imp 4473 559
imp 4474 89
imp 4475 89
imp 1830 4476
imp 4477 89
imp 4478 89
imp 4449 4479
imp 4480 89
imp 4481 89
all 4482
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
imp 4447 4493
imp 4494 89
imp 4442 4495
imp 4496 89
imp 1866 3256
all 4498
all 4499
= 372 1872
imp 4501 89
all 4502
imp 4503 89
+ 1877 112
= 17 4505
imp 4506 89
all 4507
imp 4508 89
imp 4509 89
imp 4504 4510
imp 4511 89
imp 4512 89
imp 4500 4513
imp 4514 89
imp 4515 89
imp 424 4516
imp 4517 89
imp 4518 89
all 4519
imp 4520 89
imp 4521 89
all 4522
imp 4523 89
imp 4524 638
imp 4525 89
imp 4526 89
imp 4497 4527
imp 4528 89
imp 4529 89
all 4530
imp 4531 89
imp 4532 89
all 4533
imp 4534 89
s 1861
+ 4536 1
= 4537 4263
imp 4538 89
all 4539
imp 4540 89
+ 4268 1861
= 17 4542
imp 4543 89
all 4544
imp 4545 89
imp 4546 89
imp 4541 4547
imp 4548 89
imp 4549 4283
imp 4550 89
imp 4551 89
imp 371 4552
imp 4553 89
imp 4554 89
all 4555
imp 4556 89
imp 4557 89
all 4558
imp 4559 89
imp 4535 4560
imp 4437 4561
= 7 584
imp 4563 89
all 4564
imp 4565 89
imp 4566 831
all 4567
imp 4568 89
imp 1912 4569
imp 4570 89
imp 4571 89
imp 371 4572
imp 4573 89
imp 4574 89
all 4575
imp 4576 89
imp 4577 89
all 4578
imp 4579 89
= 847 407
imp 4581 89
all 4582
imp 4583 89
imp 4584 400
+ 407 1
= 4586 407
imp 4587 89
all 4588
imp 4589 89
+ 393 112
= 4591 393
= 239 869
imp 4593 89
all 4594
imp 4595 89
+ 874 127
= 17 4597
imp 4598 89
all 4599
imp 4600 89
imp 4601 89
imp 4596 4602
imp 4603 89
imp 4604 89
imp 866 4605
imp 4606 89
imp 4607 89
imp 424 4608
imp 4609 89
imp 4610 89
all 4611
imp 4612 89
imp 4613 89
all 4614
imp 4615 89
imp 4616 559
imp 4617 89
imp 4618 89
imp 894 4619
imp 4620 89
imp 4621 89
imp 4592 4622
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
all 4634
imp 4635 89
imp 4590 4636
imp 4637 89
imp 4585 4638
imp 4639 89
imp 1991 975
all 4641
all 4642
= 372 1996
imp 4644 89
all 4645
imp 4646 89
+ 2001 112
= 17 4648
imp 4649 89
all 4650
imp 4651 89
imp 4652 89
imp 4647 4653
imp 4654 89
imp 4655 89
imp 4643 4656
imp 4657 89
imp 4658 89
imp 424 4659
imp 4660 89
imp 4661 89
all 4662
imp 4663 89
imp 4664 89
all 4665
imp 4666 89
imp 4667 638
imp 4668 89
imp 4669 89
imp 4640 4670
imp 4671 89
imp 4672 89
all 4673
imp 4674 89
imp 4675 89
all 4676
imp 4677 89
= 3283 3597
imp 4679 89
all 4680
imp 4681 89
+ 3602 2540
= 17 4683
imp 4684 89
all 4685
imp 4686 89
imp 4687 89
imp 4682 4688
imp 4689 89
= 7 1870
imp 4691 89
all 4692
imp 4693 89
imp 4694 831
all 4695
imp 4696 89
imp 4690 4697
imp 4698 89
imp 4699 89
imp 371 4700
imp 4701 89
imp 4702 89
all 4703
imp 4704 89
imp 4705 89
all 4706
imp 4707 89
imp 4678 4708
imp 4580 4709
all 4710
+ 867 1
= 4712 240
imp 4713 89
all 4714
imp 4715 89
imp 4716 400
= 402 409
imp 4718 89
all 4719
imp 4720 89
= 408 454
v n22
= 169 4723
imp 4724 89
all 4725
imp 4726 89
imp 4727 449
all 4728
all 4729
s 3087
* 4731 5
s 4732
= 453 4733
imp 4734 89
all 4735
imp 4736 89
* 1 4733
+ 4738 240
= 17 4739
imp 4740 89
all 4741
imp 4742 89
imp 4743 89
imp 4737 4744
imp 4745 89
imp 4746 89
imp 4730 4747
imp 4748 89
imp 4749 89
imp 424 4750
imp 4751 89
imp 4752 89
all 4753
imp 4754 89
imp 4755 89
all 4756
imp 4757 89
imp 4758 562
imp 4759 89
imp 4760 89
imp 4722 4761
imp 4762 89
imp 4763 89
all 4764
imp 4765 89
imp 4766 89
all 4767
imp 4768 89
imp 4769 89
all 4770
imp 4771 89
imp 4772 89
all 4773
imp 4774 89
imp 4721 4775
imp 4776 89
imp 4717 4777
imp 4778 89
* 5 454
s 4780
+ 4781 1
= 4782 435
imp 4783 89
all 4784
imp 4785 89
+ 440 4780
= 127 4787
imp 4788 89
all 4789
imp 4790 89
imp 4791 89
imp 4786 4792
imp 4793 89
imp 307 4794
imp 588 4795
all 4796
all 4797
imp 4798 625
imp 4799 89
imp 4800 89
imp 424 4801
imp 4802 89
imp 4803 89
all 4804
imp 4805 89
imp 4806 89
all 4807
imp 4808 89
imp 4809 638
imp 4810 89
imp 4811 89
imp 4779 4812
imp 4813 89
imp 4814 89
all 4815
imp 4816 89
imp 4817 89
all 4818
imp 4819 89
imp 4820 668
imp 4821 89
imp 4822 89
imp 336 4823
imp 4824 89
imp 4825 89
all 4826
imp 4827 89
imp 4828 89
all 4829
imp 4830 89
imp 3075 4831
all 4832
imp 4833 89
imp 1766 4834
imp 4835 89
imp 4836 89
imp 371 4837
imp 4838 89
imp 4839 89
all 4840
imp 4841 89
imp 4842 89
all 4843
imp 4844 89
imp 3302 4831
all 4846
imp 4847 89
imp 3298 4848
imp 4849 89
imp 4850 89
imp 371 4851
imp 4852 89
imp 4853 89
all 4854
imp 4855 89
imp 4856 89
all 4857
imp 4858 89
imp 2510 4859
imp 4845 4860
all 4861
all 4862
+ 2421 1
= 4864 240
imp 4865 89
all 4866
imp 4867 89
imp 4868 400
= 402 1796
imp 4870 89
all 4871
imp 4872 89
= 408 1063
v n23
= 169 4875
imp 4876 89
all 4877
imp 4878 89
imp 4879 449
all 4880
all 4881
* 3724 5
s 4883
= 453 4884
imp 4885 89
all 4886
imp 4887 89
* 1 4884
+ 4889 240
= 17 4890
imp 4891 89
all 4892
imp 4893 89
imp 4894 89
imp 4888 4895
imp 4896 89
imp 4897 89
imp 4882 4898
imp 4899 89
imp 4900 89
imp 424 4901
imp 4902 89
imp 4903 89
all 4904
imp 4905 89
imp 4906 89
all 4907
imp 4908 89
imp 4909 562
imp 4910 89
imp 4911 89
imp 4874 4912
imp 4913 89
imp 4914 89
all 4915
imp 4916 89
imp 4917 89
all 4918
imp 4919 89
imp 4920 89
all 4921
imp 4922 89
imp 4923 89
all 4924
imp 4925 89
imp 4873 4926
imp 4927 89
imp 4869 4928
imp 4929 89
imp 4930 3176
imp 4931 89
imp 4932 89
all 4933
imp 4934 89
imp 4935 89
all 4936
imp 4937 89
imp 4938 668
imp 4939 89
imp 4940 89
imp 336 4941
imp 4942 89
imp 4943 89
all 4944
imp 4945 89
imp 4946 89
all 4947
imp 4948 89
imp 3075 4949
all 4950
imp 4951 89
imp 1766 4952
imp 4953 89
imp 4954 89
imp 371 4955
imp 4956 89
imp 4957 89
all 4958
imp 4959 89
imp 4960 89
all 4961
imp 4962 89
imp 1119 3273
imp 4964 89
imp 4965 89
all 4966
imp 4967 89
imp 4968 89
all 4969
imp 4970 89
imp 3302 4949
all 4972
imp 4973 89
imp 3298 4974
imp 4975 89
imp 4976 89
imp 371 4977
imp 4978 89
imp 4979 89
all 4980
imp 4981 89
imp 4982 89
all 4983
imp 4984 89
imp 4971 4985
imp 4963 4986
all 4987
all 4988
all 4989
spec 3322 112 4391
spec 4990 17 4991
spec 4863 112 4992
spec 4711 5 4993
spec 4562 1 4994
mp 4419 4995 4391
imp 4219 4535
imp 959 2214
all 4998
all 4999
imp 5000 994
imp 5001 89
imp 5002 89
imp 424 5003
imp 5004 89
imp 5005 89
all 5006
imp 5007 89
imp 5008 89
all 5009
imp 5010 89
imp 1991 2305
all 5012
all 5013
imp 5014 4656
imp 5015 89
imp 5016 89
imp 424 5017
imp 5018 89
imp 5019 89
all 5020
imp 5021 89
imp 5022 89
all 5023
imp 5024 89
imp 5025 638
imp 5026 89
imp 5027 89
imp 4640 5028
imp 5029 89
imp 5030 89
all 5031
imp 5032 89
imp 5033 89
all 5034
imp 5035 89
imp 5011 5036
all 5037
spec 4233 112 4391
spec 5038 17 5039
spec 4997 1 5040
mp 4098 5041 4391
mp 4405 4996 5042
mp 4260 4394 5043
intro 5044
intro 5045
gen 5046
gen 5047
gen 5048
gen 5049
intro 5050
imp 4405 89
all 5052
= 239 127
imp 5054 89
all 5055
imp 5056 89
imp 5057 191
= 128 127
imp 5059 89
all 5060
imp 5061 89
= 2634 608
imp 2659 1947
imp 5064 89
imp 5065 89
imp 2021 5066
imp 5067 89
imp 5068 89
imp 5063 5069
imp 5070 89
imp 5071 89
all 5072
imp 5073 89
imp 5074 89
all 5075
imp 5076 89
imp 5077 89
all 5078
imp 5079 89
imp 5080 89
all 5081
imp 5082 89
imp 5062 5083
imp 5084 89
imp 5058 5085
imp 5086 89
imp 5087 89
all 5088
= 453 17
imp 5090 89
all 5091
imp 5092 89
imp 5093 191
= 25 240
imp 5095 89
all 5096
imp 5097 89
= 1861 407
imp 2265 1950
imp 5100 89
imp 5101 89
imp 5099 5102
imp 5103 89
imp 5104 89
all 5105
imp 5106 89
imp 5107 89
all 5108
imp 5109 89
imp 5110 89
all 5111
imp 5112 89
imp 5113 89
all 5114
imp 5115 89
imp 5098 5116
imp 5117 89
imp 5094 5118
imp 5119 89
imp 5120 89
all 5121
imp 5122 89
spec 3001 17 4391
spec 5123 17 5124
imp 4535 89
all 5126
imp 5127 89
imp 4219 89
all 5129
imp 1551 3952
all 5131
all 5132
imp 5133 1627
imp 5134 89
imp 5135 89
imp 424 5136
imp 5137 89
imp 5138 89
all 5139
imp 5140 89
imp 5141 89
all 5142
imp 5143 89
imp 5144 89
all 5145
imp 5146 89
spec 3070 17 4391
spec 5147 112 5148
imp 4678 89
all 5150
imp 5151 89
= 1313 59
imp 5153 89
imp 4524 5154
imp 5155 89
imp 5156 89
imp 4497 5157
imp 5158 89
imp 5159 89
all 5160
imp 5161 89
imp 5162 89
all 5163
imp 5164 89
spec 5150 59 4391
imp 4102 3348
imp 930 3355
imp 5168 89
imp 5169 89
imp 3915 5170
imp 5171 89
imp 5172 89
imp 4108 5173
imp 5174 89
imp 5175 89
all 5176
imp 5177 89
imp 5178 89
all 5179
imp 5180 89
imp 5181 89
all 5182
imp 5183 89
imp 5184 89
all 5185
imp 5186 89
imp 4107 5187
imp 5188 89
imp 5167 5189
imp 5190 89
= 69 70
imp 5192 89
imp 4143 5193
imp 5194 89
imp 5195 89
imp 5191 5196
imp 5197 89
imp 5198 89
all 5199
imp 5200 89
spec 5163 5 4391
= 59 59
imp 5203 89
imp 4219 5204
imp 5205 89
imp 5206 89
imp 4205 5207
imp 5208 89
spec 5199 1 4391
mp 4205 4391 4391
mp 4219 4391 4391
refl 59
law 5213
mp 5203 5212 5214
intro 5215
mp 5206 5211 5216
intro 5217
mp 5209 5210 5218
intro 5219
mp 5201 5202 5220
intro 5221
mp 5165 5166 5222
intro 5223
mp 5152 4391 5224
intro 5225
gen 5226
mp 5130 5149 5227
intro 5228
dne 5229
mp 5128 4391 5230
intro 5231
gen 5232
mp 5089 5125 5233
intro 5234
dne 5235
imp 705 89
imp 4087 5237
imp 5238 89
imp 5239 89
imp 424 5240
imp 5241 89
imp 5242 89
all 5243
imp 5244 89
imp 5245 89
all 5246
imp 5247 89
imp 4524 3668
imp 5249 89
imp 5250 89
imp 4497 5251
imp 5252 89
imp 5253 89
all 5254
imp 5255 89
imp 5256 89
all 5257
imp 5258 89
imp 5259 104
imp 4219 5260
imp 4667 3668
imp 5262 89
imp 5263 89
imp 4640 5264
imp 5265 89
imp 5266 89
all 5267
imp 5268 89
imp 5269 89
all 5270
imp 5271 89
imp 5272 104
imp 4143 5273
all 5274
imp 1866 3018
all 5276
all 5277
imp 5278 4513
imp 5279 89
imp 5280 89
imp 424 5281
imp 5282 89
imp 5283 89
all 5284
imp 5285 89
imp 5286 89
all 5287
imp 5288 89
= 2403 584
imp 5290 89
all 5291
imp 5292 89
imp 5293 400
+ 584 1
= 5295 584
imp 5296 89
all 5297
imp 5298 89
+ 902 112
= 5300 902
= 239 2423
imp 5302 89
all 5303
imp 5304 89
+ 2428 127
= 17 5306
imp 5307 89
all 5308
imp 5309 89
imp 5310 89
imp 5305 5311
imp 5312 89
imp 5313 89
imp 2420 5314
imp 5315 89
imp 5316 89
imp 424 5317
imp 5318 89
imp 5319 89
all 5320
imp 5321 89
imp 5322 89
all 5323
imp 5324 89
imp 5325 559
imp 5326 89
imp 5327 89
imp 2448 5328
imp 5329 89
imp 5330 89
imp 5301 5331
imp 5332 89
imp 5333 89
all 5334
imp 5335 89
imp 5336 89
all 5337
imp 5338 89
imp 5339 89
all 5340
imp 5341 89
imp 5342 89
all 5343
imp 5344 89
imp 5299 5345
imp 5346 89
imp 5294 5347
imp 5348 89
imp 487 3952
all 5350
all 5351
= 372 492
imp 5353 89
all 5354
imp 5355 89
+ 497 112
= 17 5357
imp 5358 89
all 5359
imp 5360 89
imp 5361 89
imp 5356 5362
imp 5363 89
imp 5364 89
imp 5352 5365
imp 5366 89
imp 5367 89
imp 424 5368
imp 5369 89
imp 5370 89
all 5371
imp 5372 89
imp 5373 89
all 5374
imp 5375 89
imp 5376 3668
imp 5377 89
imp 5378 89
imp 5349 5379
imp 5380 89
imp 5381 89
all 5382
imp 5383 89
imp 5384 89
all 5385
imp 5386 89
imp 5387 104
imp 5289 5388
all 5389
all 5390
spec 4159 112 4391
spec 5391 17 5392
spec 5275 1 5393
spec 5261 5 5394
mp 5248 5395 4391
mp 4405 5396 4391
subst 4535 1 5 5397 4391
mp 4154 4391 5398
intro 5399
gen 5400
mp 5053 5236 5401
intro 5402
dne 5403
intro 5404
gen 5405
gen 5406
gen 5407
mp 4234 5051 5408
intro 5409
= 112 17
= 127 1
= 64 112
= 1 17
imp 4441 191
imp 4473 1947
imp 5416 89
imp 5417 89
imp 1830 5418
imp 5419 89
imp 5420 89
imp 4449 5421
imp 5422 89
imp 5423 89
all 5424
imp 5425 89
imp 5426 89
all 5427
imp 5428 89
imp 5429 89
all 5430
imp 5431 89
imp 5432 89
all 5433
imp 5434 89
imp 4447 5435
imp 5436 89
imp 5415 5437
imp 5438 89
imp 5439 1692
spec 4083 240 4391
spec 5440 5 5441
mp 4129 5442 4391
refl 5
law 5444
subst 5414 5 51 5443 5445
= 55 112
= 1 5
imp 4132 2554
imp 5449 89
imp 5450 89
imp 424 5451
imp 5452 89
imp 5453 89
all 5454
imp 5455 89
imp 5456 89
all 5457
imp 5458 89
imp 4500 2034
imp 5460 89
imp 5461 89
imp 424 5462
imp 5463 89
imp 5464 89
all 5465
imp 5466 89
imp 5467 89
all 5468
imp 5469 89
imp 4524 104
imp 5470 5471
imp 4643 2648
imp 5473 89
imp 5474 89
imp 424 5475
imp 5476 89
imp 5477 89
all 5478
imp 5479 89
imp 5480 89
all 5481
imp 5482 89
imp 4667 104
imp 5483 5484
all 5485
imp 1710 2485
all 5487
all 5488
imp 5489 1767
imp 5490 89
imp 5491 89
imp 424 5492
imp 5493 89
imp 5494 89
all 5495
imp 5496 89
imp 5497 89
all 5498
imp 5499 89
imp 5489 1729
imp 5501 89
imp 5502 89
imp 424 5503
imp 5504 89
imp 5505 89
all 5506
imp 5507 89
imp 5508 89
all 5509
imp 5510 89
imp 5511 104
imp 5500 5512
all 5513
all 5514
spec 3440 127 4391
spec 5515 240 5516
spec 5486 1 5517
spec 5472 17 5518
mp 4143 5519 4391
mp 5459 5520 4391
refl 1
law 5522
subst 5448 1 17 5521 5523
spec 56 17 4391
subst 5447 17 1 5524 5525
subst 5413 51 5 5446 5526
subst 5412 59 17 5527 4391
intro 5528
mp 3667 4391 4391
intro 5530
intro 5531
mp 4144 4391 5532
intro 5533
dne 5534
mp 3667 5529 5535
intro 5536
mp 4143 4391 4391
intro 5538
intro 5539
mp 4144 4391 5540
intro 5541
dne 5542
mp 4143 5537 5543
intro 5544
mp 4145 4391 4391
intro 5546
intro 5547
mp 4147 4391 5548
intro 5549
dne 5550
mp 4145 5545 5551
intro 5552
mp 4129 4391 4391
intro 5554
intro 5555
mp 4147 4391 5556
intro 5557
dne 5558
mp 4129 5553 5559
intro 5560
mp 4148 5561 4391
mp 5411 4391 5562
intro 5563
gen 5564
mp 4150 4391 5565
intro 5566
dne 5567
mp 37 4391 5568
intro 5569
gen 5570
mp 4153 4391 5571
intro 5572
dne 5573
intro 5574
intro 5575
gen 5576
gen 5577
gen 5578
gen 5579
mp 4160 5410 5580
intro 5581
imp 4054 2113
imp 1924 2173
imp 5584 89
imp 5585 89
imp 2565 5586
imp 5587 89
imp 5588 89
imp 4060 5589
imp 5590 89
imp 5591 89
all 5592
imp 5593 89
imp 5594 89
all 5595
imp 5596 89
imp 5597 89
all 5598
imp 5599 89
imp 5600 89
all 5601
imp 5602 89
imp 4059 5603
imp 5604 89
imp 5583 5605
imp 5606 89
= 372 112
imp 5608 89
all 5609
imp 5610 89
imp 5611 400
= 113 112
imp 5613 89
all 5614
imp 5615 89
= 1986 525
imp 1897 2048
imp 5618 89
imp 5619 89
imp 5617 5620
imp 5621 89
imp 5622 89
all 5623
imp 5624 89
imp 5625 89
all 5626
imp 5627 89
imp 5628 89
all 5629
imp 5630 89
imp 5631 89
all 5632
imp 5633 89
imp 5616 5634
imp 5635 89
imp 5612 5636
imp 5637 89
imp 5611 191
imp 1897 2073
imp 5640 89
imp 5641 89
imp 5617 5642
imp 5643 89
imp 5644 89
all 5645
imp 5646 89
imp 5647 89
all 5648
imp 5649 89
imp 5650 89
all 5651
imp 5652 89
imp 5653 89
all 5654
imp 5655 89
imp 5616 5656
imp 5657 89
imp 5639 5658
imp 5659 89
imp 5660 104
imp 5638 5661
imp 5057 400
imp 2021 2662
imp 5664 89
imp 5665 89
imp 5063 5666
imp 5667 89
imp 5668 89
all 5669
imp 5670 89
imp 5671 89
all 5672
imp 5673 89
imp 5674 89
all 5675
imp 5676 89
imp 5677 89
all 5678
imp 5679 89
imp 5062 5680
imp 5681 89
imp 5663 5682
imp 5683 89
imp 5087 104
imp 5684 5685
all 5686
= 453 112
imp 5688 89
all 5689
imp 5690 89
imp 5691 400
= 113 240
imp 5693 89
all 5694
imp 5695 89
= 1986 407
imp 2265 2048
imp 5698 89
imp 5699 89
imp 5697 5700
imp 5701 89
imp 5702 89
all 5703
imp 5704 89
imp 5705 89
all 5706
imp 5707 89
imp 5708 89
all 5709
imp 5710 89
imp 5711 89
all 5712
imp 5713 89
imp 5696 5714
imp 5715 89
imp 5692 5716
imp 5717 89
imp 5691 191
imp 2265 2073
imp 5720 89
imp 5721 89
imp 5697 5722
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
imp 5696 5736
imp 5737 89
imp 5719 5738
imp 5739 89
imp 5740 104
imp 5718 5741
all 5742
all 5743
spec 2099 5 4391
spec 5744 5 5745
spec 5687 1 5746
spec 5662 51 5747
mp 4081 5748 4391
spec 2861 5 4391
mp 5607 5749 5750
intro 5751
gen 5752
gen 5753
mp 4084 5582 5754
intro 5755
s 373
* 5757 5
s 5758
= 372 5759
imp 5760 89
all 5761
imp 5762 89
* 1 5759
+ 5764 112
= 17 5765
imp 5766 89
all 5767
imp 5768 89
imp 5769 89
imp 5763 5770
imp 5771 89
= 7 2754
imp 5773 89
all 5774
imp 5775 89
+ 2881 1
= 5777 240
imp 5778 89
all 5779
imp 5780 89
imp 5781 400
= 402 1870
imp 5783 89
all 5784
imp 5785 89
= 408 903
= 169 455
imp 5788 89
all 5789
imp 5790 89
imp 5791 449
all 5792
all 5793
s 2421
* 5795 5
s 5796
= 453 5797
imp 5798 89
all 5799
imp 5800 89
* 1 5797
+ 5802 240
= 17 5803
imp 5804 89
all 5805
imp 5806 89
imp 5807 89
imp 5801 5808
imp 5809 89
imp 5810 89
imp 5794 5811
imp 5812 89
imp 5813 89
imp 424 5814
imp 5815 89
imp 5816 89
all 5817
imp 5818 89
imp 5819 89
all 5820
imp 5821 89
imp 5822 562
imp 5823 89
imp 5824 89
imp 5787 5825
imp 5826 89
imp 5827 89
all 5828
imp 5829 89
imp 5830 89
all 5831
imp 5832 89
imp 5833 89
all 5834
imp 5835 89
imp 5836 89
all 5837
imp 5838 89
imp 5786 5839
imp 5840 89
imp 5782 5841
imp 5842 89
imp 5843 641
imp 5844 89
imp 5845 89
all 5846
imp 5847 89
imp 5848 89
all 5849
imp 5850 89
imp 5851 668
imp 5852 89
imp 5853 89
imp 336 5854
imp 5855 89
imp 5856 89
all 5857
imp 5858 89
imp 5859 89
all 5860
imp 5861 89
imp 5776 5862
all 5863
imp 5864 89
imp 5772 5865
imp 5866 89
imp 5867 89
imp 371 5868
imp 5869 89
imp 5870 89
all 5871
imp 5872 89
imp 5873 89
all 5874
imp 5875 89
imp 1642 4032
all 5877
all 5878
imp 5879 1695
imp 5880 89
imp 5881 89
imp 424 5882
imp 5883 89
imp 5884 89
all 5885
imp 5886 89
imp 5887 89
all 5888
imp 5889 89
imp 5876 5890
all 5891
imp 4048 5892
all 5893
= 356 240
imp 5895 89
all 5896
imp 5897 89
imp 5898 400
= 402 0
imp 5900 89
all 5901
imp 5902 89
= 408 0
= 453 358
imp 5905 89
all 5906
imp 5907 89
+ 363 240
= 17 5909
imp 5910 89
all 5911
imp 5912 89
imp 5913 89
imp 5908 5914
imp 5915 89
imp 5916 89
imp 1200 5917
imp 5918 89
imp 5919 89
imp 424 5920
imp 5921 89
imp 5922 89
all 5923
imp 5924 89
imp 5925 89
all 5926
imp 5927 89
imp 5928 562
imp 5929 89
imp 5930 89
imp 5904 5931
imp 5932 89
imp 5933 89
all 5934
imp 5935 89
imp 5936 89
all 5937
imp 5938 89
imp 5939 89
all 5940
imp 5941 89
imp 5942 89
all 5943
imp 5944 89
imp 5903 5945
imp 5946 89
imp 5899 5947
imp 5948 89
imp 5949 1152
imp 5950 89
imp 5951 89
all 5952
imp 5953 89
imp 5954 89
all 5955
imp 5956 89
imp 5957 668
imp 5958 89
imp 5959 89
imp 336 5960
imp 5961 89
imp 5962 89
all 5963
imp 5964 89
imp 5965 89
all 5966
imp 5967 89
imp 2353 5968
all 5969
imp 5970 89
imp 2349 5971
imp 5972 89
imp 5973 89
imp 371 5974
imp 5975 89
imp 5976 89
all 5977
imp 5978 89
imp 5979 89
all 5980
imp 5981 89
* 5 526
s 5983
+ 5984 1
= 5985 435
imp 5986 89
all 5987
imp 5988 89
+ 440 5983
= 127 5990
imp 5991 89
all 5992
imp 5993 89
imp 5994 89
imp 5989 5995
imp 5996 89
imp 307 5997
imp 1197 5998
all 5999
all 6000
imp 6001 1680
imp 6002 89
imp 6003 89
imp 424 6004
imp 6005 89
imp 6006 89
all 6007
imp 6008 89
imp 6009 89
all 6010
imp 6011 89
imp 5982 6012
all 6013
ind 4048
imp 1197 4032
all 6016
all 6017
imp 6018 1680
imp 6019 89
imp 6020 89
imp 424 6021
imp 6022 89
imp 6023 89
all 6024
imp 6025 89
imp 6026 89
all 6027
imp 6028 89
imp 5949 641
imp 6030 89
imp 6031 89
all 6032
imp 6033 89
imp 6034 89
all 6035
imp 6036 89
imp 6037 668
imp 6038 89
imp 6039 89
imp 336 6040
imp 6041 89
imp 6042 89
all 6043
imp 6044 89
imp 6045 89
all 6046
imp 6047 89
imp 2353 6048
all 6049
imp 6050 89
imp 2349 6051
imp 6052 89
imp 6053 89
imp 371 6054
imp 6055 89
imp 6056 89
all 6057
imp 6058 89
imp 6059 89
all 6060
imp 6061 89
imp 6062 1692
imp 5982 1692
all 6064
spec 2370 0 4391
spec 6065 5 6066
spec 6063 1 6067
mp 5982 6068 4391
subst 5448 1 51 6069 5523
spec 2401 6 4391
subst 6029 51 1 6070 6071
intro 6072
gen 6073
mp 6014 6015 6074
imp 1119 3176
imp 6076 89
imp 6077 89
all 6078
imp 6079 89
imp 6080 89
all 6081
imp 6082 89
imp 6083 668
imp 6084 89
imp 6085 89
imp 336 6086
imp 6087 89
imp 6088 89
all 6089
imp 6090 89
imp 6091 89
all 6092
imp 6093 89
imp 3302 6094
all 6095
imp 6096 89
imp 3460 6097
imp 6098 89
imp 6099 89
imp 371 6100
imp 6101 89
imp 6102 89
all 6103
imp 6104 89
imp 6105 89
all 6106
imp 6107 89
imp 6108 89
all 6109
imp 583 812
imp 6111 89
imp 6112 89
all 6113
imp 6114 89
imp 6115 89
all 6116
imp 6117 89
imp 6118 668
imp 6119 89
imp 6120 89
imp 336 6121
imp 6122 89
imp 6123 89
all 6124
imp 6125 89
imp 6126 89
all 6127
imp 6128 89
imp 3327 6129
all 6130
imp 6131 89
imp 1547 6132
imp 6133 89
imp 6134 89
imp 371 6135
imp 6136 89
imp 6137 89
all 6138
imp 6139 89
imp 6140 89
all 6141
imp 6142 89
imp 6143 89
all 6144
imp 6145 89
imp 3143 641
imp 6147 89
imp 6148 89
all 6149
imp 6150 89
imp 6151 89
all 6152
imp 6153 89
imp 6154 668
imp 6155 89
imp 6156 89
imp 336 6157
imp 6158 89
imp 6159 89
all 6160
imp 6161 89
imp 6162 89
all 6163
imp 6164 89
imp 3327 6165
all 6166
imp 6167 89
imp 1547 6168
imp 6169 89
imp 6170 89
imp 371 6171
imp 6172 89
imp 6173 89
all 6174
imp 6175 89
imp 6176 89
all 6177
imp 6178 89
imp 6179 89
all 6180
imp 6181 89
all 6182
spec 3346 5 4391
spec 6183 17 6184
spec 6146 6 6185
imp 3445 4310
all 6187
all 6188
= 239 3285
imp 6190 89
all 6191
imp 6192 89
+ 3290 127
= 17 6194
imp 6195 89
all 6196
imp 6197 89
imp 6198 89
imp 6193 6199
imp 6200 89
imp 6201 89
imp 6189 6202
imp 6203 89
imp 6204 89
imp 424 6205
imp 6206 89
imp 6207 89
all 6208
imp 6209 89
imp 6210 89
all 6211
imp 6212 89
s 3692
* 6214 5
s 6215
= 372 6216
imp 6217 89
all 6218
imp 6219 89
* 1 6216
+ 6221 112
= 17 6222
imp 6223 89
all 6224
imp 6225 89
imp 6226 89
imp 6220 6227
imp 6228 89
= 7 4261
imp 6230 89
all 6231
imp 6232 89
imp 6233 6129
all 6234
imp 6235 89
imp 6229 6236
imp 6237 89
imp 6238 89
imp 371 6239
imp 6240 89
imp 6241 89
all 6242
imp 6243 89
imp 6244 89
all 6245
imp 6246 89
imp 6247 89
all 6248
imp 3143 4812
imp 6250 89
imp 6251 89
all 6252
imp 6253 89
imp 6254 89
all 6255
imp 6256 89
imp 6257 668
imp 6258 89
imp 6259 89
imp 336 6260
imp 6261 89
imp 6262 89
all 6263
imp 6264 89
imp 6265 89
all 6266
imp 6267 89
imp 3327 6268
all 6269
imp 6270 89
imp 1547 6271
imp 6272 89
imp 6273 89
imp 371 6274
imp 6275 89
imp 6276 89
all 6277
imp 6278 89
imp 6279 89
all 6280
imp 6281 89
imp 6282 89
all 6283
imp 6284 89
imp 779 641
imp 6286 89
imp 6287 89
all 6288
imp 6289 89
imp 6290 89
all 6291
imp 6292 89
imp 6293 668
imp 6294 89
imp 6295 89
imp 336 6296
imp 6297 89
imp 6298 89
all 6299
imp 6300 89
imp 6301 89
all 6302
imp 6303 89
imp 3327 6304
all 6305
imp 6306 89
imp 1547 6307
imp 6308 89
imp 6309 89
imp 371 6310
imp 6311 89
imp 6312 89
all 6313
imp 6314 89
imp 6315 89
all 6316
imp 6317 89
imp 6318 89
all 6319
imp 6320 89
all 6321
spec 3346 17 4391
spec 6322 112 6323
spec 6285 433 6324
= 169 846
imp 6326 89
all 6327
imp 6328 89
imp 6329 4374
all 6330
all 6331
imp 3707 89
imp 6332 6333
imp 6334 89
imp 6335 89
imp 424 6336
imp 6337 89
imp 6338 89
all 6339
imp 6340 89
imp 6341 89
all 6342
imp 6343 89
= 239 3597
imp 6345 89
all 6346
imp 6347 89
+ 3602 127
= 17 6349
imp 6350 89
all 6351
imp 6352 89
imp 6353 89
imp 6348 6354
imp 6355 89
* 5 1063
s 6357
+ 6358 1
= 6359 435
imp 6360 89
all 6361
imp 6362 89
+ 440 6357
= 127 6364
imp 6365 89
all 6366
imp 6367 89
imp 6368 89
imp 6363 6369
imp 6370 89
imp 307 6371
imp 588 6372
all 6373
all 6374
imp 6375 625
imp 6376 89
imp 6377 89
imp 424 6378
imp 6379 89
imp 6380 89
all 6381
imp 6382 89
imp 6383 89
all 6384
imp 6385 89
imp 6386 638
imp 6387 89
imp 6388 89
imp 779 6389
imp 6390 89
imp 6391 89
all 6392
imp 6393 89
imp 6394 89
all 6395
imp 6396 89
imp 6397 668
imp 6398 89
imp 6399 89
imp 336 6400
imp 6401 89
imp 6402 89
all 6403
imp 6404 89
imp 6405 89
all 6406
imp 6407 89
imp 4694 6408
all 6409
imp 6410 89
imp 6356 6411
imp 6412 89
imp 6413 89
imp 371 6414
imp 6415 89
imp 6416 89
all 6417
imp 6418 89
imp 6419 89
all 6420
imp 6421 89
= 847 846
imp 6423 89
all 6424
imp 6425 89
imp 6426 400
+ 394 112
= 6428 393
= 239 3504
imp 6430 89
all 6431
imp 6432 89
+ 3509 127
= 17 6434
imp 6435 89
all 6436
imp 6437 89
imp 6438 89
imp 6433 6439
imp 6440 89
imp 6441 89
imp 3501 6442
imp 6443 89
imp 6444 89
imp 424 6445
imp 6446 89
imp 6447 89
all 6448
imp 6449 89
imp 6450 89
all 6451
imp 6452 89
imp 6453 559
imp 6454 89
imp 6455 89
imp 894 6456
imp 6457 89
imp 6458 89
imp 6429 6459
imp 6460 89
imp 6461 89
all 6462
imp 6463 89
imp 6464 89
all 6465
imp 6466 89
imp 6467 89
all 6468
imp 6469 89
imp 6470 89
all 6471
imp 6472 89
imp 4584 6473
imp 6474 89
imp 6427 6475
imp 6476 89
imp 2698 1135
all 6478
all 6479
= 372 2704
imp 6481 89
all 6482
imp 6483 89
+ 2709 112
= 17 6485
imp 6486 89
all 6487
imp 6488 89
imp 6489 89
imp 6484 6490
imp 6491 89
imp 6492 89
imp 6480 6493
imp 6494 89
imp 6495 89
imp 424 6496
imp 6497 89
imp 6498 89
all 6499
imp 6500 89
imp 6501 89
all 6502
imp 6503 89
imp 6504 638
imp 6505 89
imp 6506 89
imp 6477 6507
imp 6508 89
imp 6509 89
all 6510
imp 6511 89
imp 6512 89
all 6513
imp 6514 89
imp 6515 1018
imp 6516 89
imp 6517 89
imp 6422 6518
imp 6519 89
imp 6520 89
all 6521
imp 6522 89
imp 6523 89
all 6524
s 4261
* 6526 5
s 6527
= 372 6528
imp 6529 89
all 6530
imp 6531 89
* 1 6528
+ 6533 112
= 17 6534
imp 6535 89
all 6536
imp 6537 89
imp 6538 89
imp 6532 6539
imp 6540 89
= 7 3481
imp 6542 89
all 6543
imp 6544 89
imp 6545 6268
all 6546
imp 6547 89
imp 6541 6548
imp 6549 89
imp 6550 89
imp 371 6551
imp 6552 89
imp 6553 89
all 6554
imp 6555 89
imp 6556 89
all 6557
imp 6558 89
= 7 1051
imp 6560 89
all 6561
imp 6562 89
* 5 425
s 6564
+ 6565 1
= 6566 435
imp 6567 89
all 6568
imp 6569 89
+ 440 6564
= 127 6571
imp 6572 89
all 6573
imp 6574 89
imp 6575 89
imp 6570 6576
imp 6577 89
imp 307 6578
imp 588 6579
all 6580
all 6581
imp 6582 625
imp 6583 89
imp 6584 89
imp 424 6585
imp 6586 89
imp 6587 89
all 6588
imp 6589 89
imp 6590 89
all 6591
imp 6592 89
imp 6593 638
imp 6594 89
imp 6595 89
imp 4779 6596
imp 6597 89
imp 6598 89
all 6599
imp 6600 89
imp 6601 89
all 6602
imp 6603 89
imp 6604 668
imp 6605 89
imp 6606 89
imp 336 6607
imp 6608 89
imp 6609 89
all 6610
imp 6611 89
imp 6612 89
all 6613
imp 6614 89
imp 6563 6615
all 6616
imp 6617 89
imp 2896 6618
imp 6619 89
imp 6620 89
imp 371 6621
imp 6622 89
imp 6623 89
all 6624
imp 6625 89
imp 6626 89
all 6627
imp 6628 89
= 2403 1870
imp 6630 89
all 6631
imp 6632 89
imp 6633 400
+ 903 112
= 6635 902
= 239 5797
imp 6637 89
all 6638
imp 6639 89
+ 5802 127
= 17 6641
imp 6642 89
all 6643
imp 6644 89
imp 6645 89
imp 6640 6646
imp 6647 89
imp 6648 89
imp 5794 6649
imp 6650 89
imp 6651 89
imp 424 6652
imp 6653 89
imp 6654 89
all 6655
imp 6656 89
imp 6657 89
all 6658
imp 6659 89
imp 6660 559
imp 6661 89
imp 6662 89
imp 2448 6663
imp 6664 89
imp 6665 89
imp 6636 6666
imp 6667 89
imp 6668 89
all 6669
imp 6670 89
imp 6671 89
all 6672
imp 6673 89
imp 6674 89
all 6675
imp 6676 89
imp 6677 89
all 6678
imp 6679 89
imp 5293 6680
imp 6681 89
imp 6634 6682
imp 6683 89
imp 2765 604
all 6685
all 6686
= 372 2771
imp 6688 89
all 6689
imp 6690 89
+ 2776 112
= 17 6692
imp 6693 89
all 6694
imp 6695 89
imp 6696 89
imp 6691 6697
imp 6698 89
imp 6699 89
imp 6687 6700
imp 6701 89
imp 6702 89
imp 424 6703
imp 6704 89
imp 6705 89
all 6706
imp 6707 89
imp 6708 89
all 6709
imp 6710 89
imp 6711 638
imp 6712 89
imp 6713 89
imp 6684 6714
imp 6715 89
imp 6716 89
all 6717
imp 6718 89
imp 6719 89
all 6720
imp 6721 89
imp 6722 1018
imp 6723 89
imp 6724 89
imp 6629 6725
imp 6726 89
imp 6727 89
all 6728
imp 6729 89
imp 6730 89
all 6731
imp 6732 89
imp 6559 6733
imp 392 6408
all 6735
imp 6736 89
imp 388 6737
imp 6738 89
imp 6739 89
imp 371 6740
imp 6741 89
imp 6742 89
all 6743
imp 6744 89
imp 6745 89
all 6746
imp 6747 89
* 5 3087
s 6749
+ 6750 1
= 6751 435
imp 6752 89
all 6753
imp 6754 89
+ 440 6749
= 127 6756
imp 6757 89
all 6758
imp 6759 89
imp 6760 89
imp 6755 6761
imp 6762 89
imp 307 6763
imp 588 6764
all 6765
all 6766
imp 6767 625
imp 6768 89
imp 6769 89
imp 424 6770
imp 6771 89
imp 6772 89
all 6773
imp 6774 89
imp 6775 89
all 6776
imp 6777 89
imp 6778 638
imp 6779 89
imp 6780 89
imp 4930 6781
imp 6782 89
imp 6783 89
all 6784
imp 6785 89
imp 6786 89
all 6787
imp 6788 89
imp 6789 668
imp 6790 89
imp 6791 89
imp 336 6792
imp 6793 89
imp 6794 89
all 6795
imp 6796 89
imp 6797 89
all 6798
imp 6799 89
imp 709 6800
all 6801
imp 6802 89
imp 705 6803
imp 6804 89
imp 6805 89
imp 371 6806
imp 6807 89
imp 6808 89
all 6809
imp 6810 89
imp 6811 89
all 6812
imp 6813 89
= 1052 525
imp 6815 89
all 6816
imp 6817 89
imp 6818 400
= 853 955
imp 6820 89
all 6821
imp 6822 89
= 858 483
imp 1098 933
imp 6825 89
imp 6826 89
imp 6824 6827
imp 6828 89
imp 6829 89
all 6830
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
imp 6823 6841
imp 6842 89
imp 6819 6843
imp 6844 89
imp 959 3159
all 6846
all 6847
imp 6848 994
imp 6849 89
imp 6850 89
imp 424 6851
imp 6852 89
imp 6853 89
all 6854
imp 6855 89
imp 6856 89
all 6857
imp 6858 89
imp 6859 638
imp 6860 89
imp 6861 89
imp 6845 6862
imp 6863 89
imp 6864 89
all 6865
imp 6866 89
imp 6867 89
all 6868
imp 6869 89
imp 6870 1018
imp 6871 89
imp 6872 89
imp 6814 6873
imp 6874 89
imp 6875 89
all 6876
imp 6877 89
imp 6878 89
all 6879
imp 6880 89
imp 6748 6881
all 6882
imp 4779 641
imp 6884 89
imp 6885 89
all 6886
imp 6887 89
imp 6888 89
all 6889
imp 6890 89
imp 6891 668
imp 6892 89
imp 6893 89
imp 336 6894
imp 6895 89
imp 6896 89
all 6897
imp 6898 89
imp 6899 89
all 6900
imp 6901 89
imp 392 6902
all 6903
imp 6904 89
imp 388 6905
imp 6906 89
imp 6907 89
imp 371 6908
imp 6909 89
imp 6910 89
all 6911
imp 6912 89
imp 6913 89
all 6914
imp 6915 89
+ 1071 1
= 6917 240
imp 6918 89
all 6919
imp 6920 89
imp 6921 400
= 402 721
imp 6923 89
all 6924
imp 6925 89
= 408 425
v n24
= 169 6928
imp 6929 89
all 6930
imp 6931 89
imp 6932 449
all 6933
all 6934
s 4723
* 6936 5
s 6937
= 453 6938
imp 6939 89
all 6940
imp 6941 89
* 1 6938
+ 6943 240
= 17 6944
imp 6945 89
all 6946
imp 6947 89
imp 6948 89
imp 6942 6949
imp 6950 89
imp 6951 89
imp 6935 6952
imp 6953 89
imp 6954 89
imp 424 6955
imp 6956 89
imp 6957 89
all 6958
imp 6959 89
imp 6960 89
all 6961
imp 6962 89
imp 6963 562
imp 6964 89
imp 6965 89
imp 6927 6966
imp 6967 89
imp 6968 89
all 6969
imp 6970 89
imp 6971 89
all 6972
imp 6973 89
imp 6974 89
all 6975
imp 6976 89
imp 6977 89
all 6978
imp 6979 89
imp 6926 6980
imp 6981 89
imp 6922 6982
imp 6983 89
imp 6984 812
imp 6985 89
imp 6986 89
all 6987
imp 6988 89
imp 6989 89
all 6990
imp 6991 89
imp 6992 668
imp 6993 89
imp 6994 89
imp 336 6995
imp 6996 89
imp 6997 89
all 6998
imp 6999 89
imp 7000 89
all 7001
imp 7002 89
imp 709 7003
all 7004
imp 7005 89
imp 705 7006
imp 7007 89
imp 7008 89
imp 371 7009
imp 7010 89
imp 7011 89
all 7012
imp 7013 89
imp 7014 89
all 7015
imp 7016 89
= 395 525
imp 7018 89
all 7019
imp 7020 89
imp 7021 400
= 853 393
imp 7023 89
all 7024
imp 7025 89
= 858 409
imp 482 933
imp 7028 89
imp 7029 89
imp 7027 7030
imp 7031 89
imp 7032 89
all 7033
imp 7034 89
imp 7035 89
all 7036
imp 7037 89
imp 7038 89
all 7039
imp 7040 89
imp 7041 89
all 7042
imp 7043 89
imp 7026 7044
imp 7045 89
imp 7022 7046
imp 7047 89
imp 7048 1008
imp 7049 89
imp 7050 89
all 7051
imp 7052 89
imp 7053 89
all 7054
imp 7055 89
imp 7056 1018
imp 7057 89
imp 7058 89
imp 7017 7059
imp 7060 89
imp 7061 89
all 7062
imp 7063 89
imp 7064 89
all 7065
imp 7066 89
imp 6916 7067
all 7068
all 7069
spec 1033 112 4391
spec 7070 127 7071
spec 6883 261 7072
spec 6734 1 7073
mp 6247 7074 4391
= 169 1870
imp 7076 89
all 7077
imp 7078 89
* 5 1051
s 7080
+ 7081 1
= 7082 435
imp 7083 89
all 7084
imp 7085 89
+ 440 7080
= 127 7087
imp 7088 89
all 7089
imp 7090 89
imp 7091 89
imp 7086 7092
imp 7093 89
imp 307 7094
imp 7079 7095
all 7096
all 7097
= 3488 4263
imp 7099 89
all 7100
imp 7101 89
+ 4268 525
= 17 7103
imp 7104 89
all 7105
imp 7106 89
imp 7107 89
imp 7102 7108
imp 7109 89
imp 7110 89
imp 7098 7111
imp 7112 89
imp 7113 89
imp 424 7114
imp 7115 89
imp 7116 89
all 7117
imp 7118 89
imp 7119 89
all 7120
imp 7121 89
* 5 394
s 7123
+ 7124 1
= 7125 435
imp 7126 89
all 7127
imp 7128 89
+ 440 7123
= 127 7130
imp 7131 89
all 7132
imp 7133 89
imp 7134 89
imp 7129 7135
imp 7136 89
imp 307 7137
imp 3592 7138
all 7139
all 7140
= 1784 3597
imp 7142 89
all 7143
imp 7144 89
+ 3602 608
= 17 7146
imp 7147 89
all 7148
imp 7149 89
imp 7150 89
imp 7145 7151
imp 7152 89
imp 7153 89
imp 7141 7154
imp 7155 89
imp 7156 89
imp 424 7157
imp 7158 89
imp 7159 89
all 7160
imp 7161 89
imp 7162 89
all 7163
imp 7164 89
* 5 903
s 7166
+ 7167 1
= 7168 435
imp 7169 89
all 7170
imp 7171 89
+ 440 7166
= 127 7173
imp 7174 89
all 7175
imp 7176 89
imp 7177 89
imp 7172 7178
imp 7179 89
imp 307 7180
imp 2877 7181
all 7182
all 7183
= 372 2883
imp 7185 89
all 7186
imp 7187 89
+ 2888 112
= 17 7189
imp 7190 89
all 7191
imp 7192 89
imp 7193 89
imp 7188 7194
imp 7195 89
imp 7196 89
imp 7184 7197
imp 7198 89
imp 7199 89
imp 424 7200
imp 7201 89
imp 7202 89
all 7203
imp 7204 89
imp 7205 89
all 7206
imp 7207 89
* 112 526
= 1 240
= 240 1
* 525 112
+ 17 7212
* 608 127
+ 112 7214
= 7215 1
+ 112 7212
+ 127 7214
= 7218 1
* 112 525
+ 112 7220
* 127 609
= 1 7222
= 7222 1
+ 51 525
* 112 7225
+ 51 608
* 127 7227
= 7228 1
* 112 51
+ 7230 7220
* 127 51
* 127 608
+ 7232 7233
+ 1 7233
= 7234 7235
spec 53 112 4391
refl 7231
law 7238
subst 7236 7230 112 7237 7239
* 127 356
+ 7232 3680
= 7241 7242
* 240 8
* 240 5
* 240 1
+ 7245 7246
= 7244 7247
all 7248
spec 74 112 4391
spec 7249 51 7250
spec 7243 525 7251
subst 7229 7231 7221 7240 7252
= 7222 3680
= 609 1
+ 525 51
+ 1 608
= 4443 7257
spec 15 525 4391
spec 7258 51 7259
+ 608 51
= 1 7261
= 7261 1
+ 525 0
s 7264
+ 608 0
s 7266
= 7267 193
add0 525
law 7269
refl 7265
law 7271
subst 7268 7264 525 7270 7272
addS 525 0
law 7274
subst 7263 7265 526 7273 7275
refl 7256
law 7277
subst 7262 7256 526 7276 7278
subst 7255 7256 7225 7260 7279
refl 7209
law 7281
subst 7254 526 7225 7280 7282
subst 7224 7226 7221 7253 7283
subst 7223 7209 7221 7284 7282
= 7218 128
* 608 1
* 1 608
= 7287 7288
spec 66 525 4391
spec 7289 112 7290
refl 7217
law 7292
subst 7286 7212 7220 7291 7293
subst 7219 7221 7209 7285 7294
+ 1 7214
= 7215 7296
= 112 1
= 18 1
+ 127 5
= 7300 1
+ 112 0
add0 112
law 7303
= 7300 128
= 3488 526
imp 7306 89
all 7307
imp 7308 89
= 1784 609
imp 7310 89
all 7311
imp 7312 89
imp 6722 191
imp 7313 7314
= 847 17
imp 7316 89
all 7317
imp 7318 89
= 1052 127
imp 7320 89
all 7321
imp 7322 89
imp 7323 400
= 128 955
imp 7325 89
all 7326
imp 7327 89
= 2634 483
imp 1098 2662
imp 7330 89
imp 7331 89
imp 7329 7332
imp 7333 89
imp 7334 89
all 7335
imp 7336 89
imp 7337 89
all 7338
imp 7339 89
imp 7340 89
all 7341
imp 7342 89
imp 7343 89
all 7344
imp 7345 89
imp 7328 7346
imp 7347 89
imp 7324 7348
imp 7349 89
imp 521 3159
all 7351
all 7352
imp 7353 542
imp 7354 89
imp 7355 89
imp 424 7356
imp 7357 89
imp 7358 89
all 7359
imp 7360 89
imp 7361 89
all 7362
imp 7363 89
imp 7364 638
imp 7365 89
imp 7366 89
imp 7350 7367
imp 7368 89
imp 7369 89
all 7370
imp 7371 89
imp 7372 89
all 7373
imp 7374 89
imp 7375 191
imp 7319 7376
all 7377
= 2403 17
imp 7379 89
all 7380
imp 7381 89
= 395 127
imp 7383 89
all 7384
imp 7385 89
imp 7386 400
= 128 393
imp 7388 89
all 7389
imp 7390 89
= 2634 409
imp 482 2662
imp 7393 89
imp 7394 89
imp 7392 7395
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
imp 7406 89
all 7407
imp 7408 89
imp 7391 7409
imp 7410 89
imp 7387 7411
imp 7412 89
imp 7413 3969
imp 7414 89
imp 7415 89
all 7416
imp 7417 89
imp 7418 89
all 7419
imp 7420 89
imp 7421 191
imp 7382 7422
all 7423
all 7424
spec 3982 240 4391
spec 7425 525 7426
spec 7378 241 7427
spec 7315 1 7428
spec 92 241 4391
mp 7309 7429 7430
mp 6515 7431 4391
refl 113
law 7433
subst 7305 1 0 7432 7434
subst 7301 7302 112 7304 7435
= 18 13
= 3488 3597
imp 7438 89
all 7439
imp 7440 89
+ 3602 525
= 17 7442
imp 7443 89
all 7444
imp 7445 89
imp 7446 89
imp 7441 7447
imp 7448 89
imp 7449 6411
imp 7450 89
imp 7451 89
imp 371 7452
imp 7453 89
imp 7454 89
all 7455
imp 7456 89
imp 7457 89
all 7458
imp 7459 89
= 453 2883
imp 7461 89
all 7462
imp 7463 89
+ 2888 240
= 17 7465
imp 7466 89
all 7467
imp 7468 89
imp 7469 89
imp 7464 7470
imp 7471 89
imp 7472 6618
imp 7473 89
imp 7474 89
imp 371 7475
imp 7476 89
imp 7477 89
all 7478
imp 7479 89
imp 7480 89
all 7481
imp 7482 89
imp 7196 6618
imp 7484 89
imp 7485 89
imp 371 7486
imp 7487 89
imp 7488 89
all 7489
imp 7490 89
imp 7491 89
all 7492
imp 7493 89
= 17 1
imp 7494 7495
imp 7483 7496
= 7 394
imp 7498 89
all 7499
imp 7500 89
imp 7501 6800
all 7502
imp 7503 89
imp 2717 7504
imp 7505 89
imp 7506 89
imp 371 7507
imp 7508 89
imp 7509 89
all 7510
imp 7511 89
imp 7512 89
all 7513
imp 7514 89
imp 6492 7504
imp 7516 89
imp 7517 89
imp 371 7518
imp 7519 89
imp 7520 89
all 7521
imp 7522 89
imp 7523 89
all 7524
imp 7525 89
imp 7526 104
imp 7515 7527
all 7528
* 5 723
s 7530
+ 7531 1
= 7532 435
imp 7533 89
all 7534
imp 7535 89
+ 440 7530
= 127 7537
imp 7538 89
all 7539
imp 7540 89
imp 7541 89
imp 7536 7542
imp 7543 89
imp 307 7544
imp 588 7545
all 7546
all 7547
imp 7548 625
imp 7549 89
imp 7550 89
imp 424 7551
imp 7552 89
imp 7553 89
all 7554
imp 7555 89
imp 7556 89
all 7557
imp 7558 89
imp 7559 638
imp 7560 89
imp 7561 89
imp 6984 7562
imp 7563 89
imp 7564 89
all 7565
imp 7566 89
imp 7567 89
all 7568
imp 7569 89
imp 7570 668
imp 7571 89
imp 7572 89
imp 336 7573
imp 7574 89
imp 7575 89
all 7576
imp 7577 89
imp 7578 89
all 7579
imp 7580 89
imp 3075 7581
all 7582
imp 7583 89
imp 1766 7584
imp 7585 89
imp 7586 89
imp 371 7587
imp 7588 89
imp 7589 89
all 7590
imp 7591 89
imp 7592 89
all 7593
imp 7594 89
imp 1728 7584
imp 7596 89
imp 7597 89
imp 371 7598
imp 7599 89
imp 7600 89
all 7601
imp 7602 89
imp 7603 89
all 7604
imp 7605 89
imp 7606 104
imp 7595 7607
all 7608
all 7609
+ 455 1
= 7611 240
imp 7612 89
all 7613
imp 7614 89
imp 7615 400
= 402 454
imp 7617 89
all 7618
imp 7619 89
= 408 3087
v n25
= 169 7622
imp 7623 89
all 7624
imp 7625 89
imp 7626 449
all 7627
all 7628
s 4875
* 7630 5
s 7631
= 453 7632
imp 7633 89
all 7634
imp 7635 89
* 1 7632
+ 7637 240
= 17 7638
imp 7639 89
all 7640
imp 7641 89
imp 7642 89
imp 7636 7643
imp 7644 89
imp 7645 89
imp 7629 7646
imp 7647 89
imp 7648 89
imp 424 7649
imp 7650 89
imp 7651 89
all 7652
imp 7653 89
imp 7654 89
all 7655
imp 7656 89
imp 7657 562
imp 7658 89
imp 7659 89
imp 7621 7660
imp 7661 89
imp 7662 89
all 7663
imp 7664 89
imp 7665 89
all 7666
imp 7667 89
imp 7668 89
all 7669
imp 7670 89
imp 7671 89
all 7672
imp 7673 89
imp 7620 7674
imp 7675 89
imp 7616 7676
imp 7677 89
imp 7678 3176
imp 7679 89
imp 7680 89
all 7681
imp 7682 89
imp 7683 89
all 7684
imp 7685 89
imp 7686 668
imp 7687 89
imp 7688 89
imp 336 7689
imp 7690 89
imp 7691 89
all 7692
imp 7693 89
imp 7694 89
all 7695
imp 7696 89
imp 3075 7697
all 7698
imp 7699 89
imp 1766 7700
imp 7701 89
imp 7702 89
imp 371 7703
imp 7704 89
imp 7705 89
all 7706
imp 7707 89
imp 7708 89
all 7709
imp 7710 89
imp 1728 7700
imp 7712 89
imp 7713 89
imp 371 7714
imp 7715 89
imp 7716 89
all 7717
imp 7718 89
imp 7719 89
all 7720
imp 7721 89
imp 7722 104
imp 7711 7723
all 7724
all 7725
all 7726
spec 3876 240 4391
spec 7727 525 7728
spec 7610 241 7729
spec 7529 5 7730
spec 7497 112 7731
mp 6422 7732 4391
mp 7460 7733 4391
refl 8
law 7735
subst 7437 5 112 7734 7736
subst 7299 113 112 7436 7737
subst 7298 8 112 7738 4391
refl 7213
law 7740
subst 7297 17 112 7739 7741
subst 7216 7217 7209 7295 7742
s 3481
* 7744 5
s 7745
= 453 7746
imp 7747 89
all 7748
imp 7749 89
* 1 7746
+ 7751 240
= 17 7752
imp 7753 89
all 7754
imp 7755 89
imp 7756 89
imp 7750 7757
imp 7758 89
= 7 2881
imp 7760 89
all 7761
imp 7762 89
imp 7763 6408
all 7764
imp 7765 89
imp 7759 7766
imp 7767 89
imp 7768 89
imp 371 7769
imp 7770 89
imp 7771 89
all 7772
imp 7773 89
imp 7774 89
all 7775
imp 7776 89
= 1784 7746
imp 7778 89
all 7779
imp 7780 89
+ 7751 608
= 17 7782
imp 7783 89
all 7784
imp 7785 89
imp 7786 89
imp 7781 7787
imp 7788 89
imp 3780 6389
imp 7790 89
imp 7791 89
all 7792
imp 7793 89
imp 7794 89
all 7795
imp 7796 89
imp 7797 668
imp 7798 89
imp 7799 89
imp 336 7800
imp 7801 89
imp 7802 89
all 7803
imp 7804 89
imp 7805 89
all 7806
imp 7807 89
imp 7763 7808
all 7809
imp 7810 89
imp 7789 7811
imp 7812 89
imp 7813 89
imp 371 7814
imp 7815 89
imp 7816 89
all 7817
imp 7818 89
imp 7819 89
all 7820
imp 7821 89
s 2881
* 7823 5
s 7824
= 847 7825
imp 7826 89
all 7827
imp 7828 89
* 1 7825
+ 7830 407
= 17 7831
imp 7832 89
all 7833
imp 7834 89
imp 7835 89
imp 7829 7836
imp 7837 89
= 7 2702
imp 7839 89
all 7840
imp 7841 89
+ 3502 1
= 7843 240
imp 7844 89
all 7845
imp 7846 89
imp 7847 400
= 402 867
imp 7849 89
all 7850
imp 7851 89
= 408 455
= 169 6936
imp 7854 89
all 7855
imp 7856 89
imp 7857 449
all 7858
all 7859
s 4731
* 7861 5
s 7862
= 453 7863
imp 7864 89
all 7865
imp 7866 89
* 1 7863
+ 7868 240
= 17 7869
imp 7870 89
all 7871
imp 7872 89
imp 7873 89
imp 7867 7874
imp 7875 89
imp 7876 89
imp 7860 7877
imp 7878 89
imp 7879 89
imp 424 7880
imp 7881 89
imp 7882 89
all 7883
imp 7884 89
imp 7885 89
all 7886
imp 7887 89
imp 7888 562
imp 7889 89
imp 7890 89
imp 7853 7891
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
imp 7852 7905
imp 7906 89
imp 7848 7907
imp 7908 89
imp 7909 6596
imp 7910 89
imp 7911 89
all 7912
imp 7913 89
imp 7914 89
all 7915
imp 7916 89
imp 7917 668
imp 7918 89
imp 7919 89
imp 336 7920
imp 7921 89
imp 7922 89
all 7923
imp 7924 89
imp 7925 89
all 7926
imp 7927 89
imp 7842 7928
all 7929
imp 7930 89
imp 7838 7931
imp 7932 89
imp 7933 89
imp 371 7934
imp 7935 89
imp 7936 89
all 7937
imp 7938 89
imp 7939 89
all 7940
imp 7941 89
= 3488 7825
imp 7943 89
all 7944
imp 7945 89
+ 7830 525
= 17 7947
imp 7948 89
all 7949
imp 7950 89
imp 7951 89
imp 7946 7952
imp 7953 89
imp 7842 6615
all 7955
imp 7956 89
imp 7954 7957
imp 7958 89
imp 7959 89
imp 371 7960
imp 7961 89
imp 7962 89
all 7963
imp 7964 89
imp 7965 89
all 7966
imp 7967 89
+ 112 7287
= 240 7969
imp 7494 7970
imp 7968 7971
imp 7942 7972
s 2702
* 7974 5
s 7975
= 2403 7976
imp 7977 89
all 7978
imp 7979 89
* 1 7976
+ 7981 584
= 17 7982
imp 7983 89
all 7984
imp 7985 89
imp 7986 89
imp 7980 7987
imp 7988 89
= 7 2769
imp 7990 89
all 7991
imp 7992 89
+ 5795 1
= 7994 240
imp 7995 89
all 7996
imp 7997 89
imp 7998 400
= 402 2421
imp 8000 89
all 8001
imp 8002 89
= 408 3095
= 169 7630
imp 8005 89
all 8006
imp 8007 89
imp 8008 449
all 8009
all 8010
s 3724
* 8012 5
s 8013
= 453 8014
imp 8015 89
all 8016
imp 8017 89
* 1 8014
+ 8019 240
= 17 8020
imp 8021 89
all 8022
imp 8023 89
imp 8024 89
imp 8018 8025
imp 8026 89
imp 8027 89
imp 8011 8028
imp 8029 89
imp 8030 89
imp 424 8031
imp 8032 89
imp 8033 89
all 8034
imp 8035 89
imp 8036 89
all 8037
imp 8038 89
imp 8039 562
imp 8040 89
imp 8041 89
imp 8004 8042
imp 8043 89
imp 8044 89
all 8045
imp 8046 89
imp 8047 89
all 8048
imp 8049 89
imp 8050 89
all 8051
imp 8052 89
imp 8053 89
all 8054
imp 8055 89
imp 8003 8056
imp 8057 89
imp 7999 8058
imp 8059 89
imp 8060 6781
imp 8061 89
imp 8062 89
all 8063
imp 8064 89
imp 8065 89
all 8066
imp 8067 89
imp 8068 668
imp 8069 89
imp 8070 89
imp 336 8071
imp 8072 89
imp 8073 89
all 8074
imp 8075 89
imp 8076 89
all 8077
imp 8078 89
imp 7993 8079
all 8080
imp 8081 89
imp 7989 8082
imp 8083 89
imp 8084 89
imp 371 8085
imp 8086 89
imp 8087 89
all 8088
imp 8089 89
imp 8090 89
all 8091
imp 8092 89
= 239 7976
imp 8094 89
all 8095
imp 8096 89
+ 7981 127
= 17 8098
imp 8099 89
all 8100
imp 8101 89
imp 8102 89
imp 8097 8103
imp 8104 89
imp 7993 6800
all 8106
imp 8107 89
imp 8105 8108
imp 8109 89
imp 8110 89
imp 371 8111
imp 8112 89
imp 8113 89
all 8114
imp 8115 89
imp 8116 89
all 8117
imp 8118 89
* 407 1
+ 5 8120
= 525 8121
imp 7526 8122
imp 8119 8123
imp 8093 8124
all 8125
s 2769
* 8127 5
s 8128
= 453 8129
imp 8130 89
all 8131
imp 8132 89
* 1 8129
+ 8134 240
= 17 8135
imp 8136 89
all 8137
imp 8138 89
imp 8139 89
imp 8133 8140
imp 8141 89
= 7 3537
imp 8143 89
all 8144
imp 8145 89
s 1071
+ 8147 1
= 8148 240
imp 8149 89
all 8150
imp 8151 89
imp 8152 400
= 402 1071
imp 8154 89
all 8155
imp 8156 89
= 408 731
s 6928
= 169 8159
imp 8160 89
all 8161
imp 8162 89
imp 8163 449
all 8164
all 8165
s 6936
* 8167 5
s 8168
= 453 8169
imp 8170 89
all 8171
imp 8172 89
* 1 8169
+ 8174 240
= 17 8175
imp 8176 89
all 8177
imp 8178 89
imp 8179 89
imp 8173 8180
imp 8181 89
imp 8182 89
imp 8166 8183
imp 8184 89
imp 8185 89
imp 424 8186
imp 8187 89
imp 8188 89
all 8189
imp 8190 89
imp 8191 89
all 8192
imp 8193 89
imp 8194 562
imp 8195 89
imp 8196 89
imp 8158 8197
imp 8198 89
imp 8199 89
all 8200
imp 8201 89
imp 8202 89
all 8203
imp 8204 89
imp 8205 89
all 8206
imp 8207 89
imp 8208 89
all 8209
imp 8210 89
imp 8157 8211
imp 8212 89
imp 8153 8213
imp 8214 89
imp 8215 7562
imp 8216 89
imp 8217 89
all 8218
imp 8219 89
imp 8220 89
all 8221
imp 8222 89
imp 8223 668
imp 8224 89
imp 8225 89
imp 336 8226
imp 8227 89
imp 8228 89
all 8229
imp 8230 89
imp 8231 89
all 8232
imp 8233 89
imp 8146 8234
all 8235
imp 8236 89
imp 8142 8237
imp 8238 89
imp 8239 89
imp 371 8240
imp 8241 89
imp 8242 89
all 8243
imp 8244 89
imp 8245 89
all 8246
imp 8247 89
= 239 8129
imp 8249 89
all 8250
imp 8251 89
+ 8134 127
= 17 8253
imp 8254 89
all 8255
imp 8256 89
imp 8257 89
imp 8252 8258
imp 8259 89
imp 8146 7581
all 8261
imp 8262 89
imp 8260 8263
imp 8264 89
imp 8265 89
imp 371 8266
imp 8267 89
imp 8268 89
all 8269
imp 8270 89
imp 8271 89
all 8272
imp 8273 89
= 7 903
imp 8275 89
all 8276
imp 8277 89
imp 8278 7581
all 8279
imp 8280 89
imp 6699 8281
imp 8282 89
imp 8283 89
imp 371 8284
imp 8285 89
imp 8286 89
all 8287
imp 8288 89
imp 8289 89
all 8290
imp 8291 89
* 584 1
+ 5 8293
= 17 8294
imp 8292 8295
imp 8274 8296
imp 8248 8297
all 8298
all 8299
s 455
+ 8301 1
= 8302 240
imp 8303 89
all 8304
imp 8305 89
imp 8306 400
= 402 455
imp 8308 89
all 8309
imp 8310 89
= 408 4731
s 7622
= 169 8313
imp 8314 89
all 8315
imp 8316 89
imp 8317 449
all 8318
all 8319
s 7630
* 8321 5
s 8322
= 453 8323
imp 8324 89
all 8325
imp 8326 89
* 1 8323
+ 8328 240
= 17 8329
imp 8330 89
all 8331
imp 8332 89
imp 8333 89
imp 8327 8334
imp 8335 89
imp 8336 89
imp 8320 8337
imp 8338 89
imp 8339 89
imp 424 8340
imp 8341 89
imp 8342 89
all 8343
imp 8344 89
imp 8345 89
all 8346
imp 8347 89
imp 8348 562
imp 8349 89
imp 8350 89
imp 8312 8351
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
imp 8311 8365
imp 8366 89
imp 8307 8367
imp 8368 89
* 5 4723
s 8370
+ 8371 1
= 8372 435
imp 8373 89
all 8374
imp 8375 89
+ 440 8370
= 127 8377
imp 8378 89
all 8379
imp 8380 89
imp 8381 89
imp 8376 8382
imp 8383 89
imp 307 8384
imp 588 8385
all 8386
all 8387
imp 8388 625
imp 8389 89
imp 8390 89
imp 424 8391
imp 8392 89
imp 8393 89
all 8394
imp 8395 89
imp 8396 89
all 8397
imp 8398 89
imp 8399 638
imp 8400 89
imp 8401 89
imp 8369 8402
imp 8403 89
imp 8404 89
all 8405
imp 8406 89
imp 8407 89
all 8408
imp 8409 89
imp 8410 668
imp 8411 89
imp 8412 89
imp 336 8413
imp 8414 89
imp 8415 89
all 8416
imp 8417 89
imp 8418 89
all 8419
imp 8420 89
imp 3711 8421
all 8422
imp 8423 89
imp 3707 8424
imp 8425 89
imp 8426 89
imp 371 8427
imp 8428 89
imp 8429 89
all 8430
imp 8431 89
imp 8432 89
all 8433
imp 8434 89
imp 7678 8402
imp 8436 89
imp 8437 89
all 8438
imp 8439 89
imp 8440 89
all 8441
imp 8442 89
imp 8443 668
imp 8444 89
imp 8445 89
imp 336 8446
imp 8447 89
imp 8448 89
all 8449
imp 8450 89
imp 8451 89
all 8452
imp 8453 89
imp 3711 8454
all 8455
imp 8456 89
imp 3825 8457
imp 8458 89
imp 8459 89
imp 371 8460
imp 8461 89
imp 8462 89
all 8463
imp 8464 89
imp 8465 89
all 8466
imp 8467 89
imp 709 8454
all 8469
imp 8470 89
imp 541 8471
imp 8472 89
imp 8473 89
imp 371 8474
imp 8475 89
imp 8476 89
all 8477
imp 8478 89
imp 8479 89
all 8480
imp 8481 89
* 955 1
+ 5 8483
= 17 8484
imp 8482 8485
imp 8468 8486
imp 8435 8487
all 8488
all 8489
all 8490
s 3095
+ 8492 1
= 8493 240
imp 8494 89
all 8495
imp 8496 89
imp 8497 400
= 402 3095
imp 8499 89
all 8500
imp 8501 89
= 408 3724
v n26
s 8504
= 169 8505
imp 8506 89
all 8507
imp 8508 89
imp 8509 449
all 8510
all 8511
s 8159
* 8513 5
s 8514
= 453 8515
imp 8516 89
all 8517
imp 8518 89
* 1 8515
+ 8520 240
= 17 8521
imp 8522 89
all 8523
imp 8524 89
imp 8525 89
imp 8519 8526
imp 8527 89
imp 8528 89
imp 8512 8529
imp 8530 89
imp 8531 89
imp 424 8532
imp 8533 89
imp 8534 89
all 8535
imp 8536 89
imp 8537 89
all 8538
imp 8539 89
imp 8540 562
imp 8541 89
imp 8542 89
imp 8503 8543
imp 8544 89
imp 8545 89
all 8546
imp 8547 89
imp 8548 89
all 8549
imp 8550 89
imp 8551 89
all 8552
imp 8553 89
imp 8554 89
all 8555
imp 8556 89
imp 8502 8557
imp 8558 89
imp 8498 8559
imp 8560 89
imp 8561 812
imp 8562 89
imp 8563 89
all 8564
imp 8565 89
imp 8566 89
all 8567
imp 8568 89
imp 8569 668
imp 8570 89
imp 8571 89
imp 336 8572
imp 8573 89
imp 8574 89
all 8575
imp 8576 89
imp 8577 89
all 8578
imp 8579 89
imp 3711 8580
all 8581
imp 8582 89
imp 3707 8583
imp 8584 89
imp 8585 89
imp 371 8586
imp 8587 89
imp 8588 89
all 8589
imp 8590 89
imp 8591 89
all 8592
imp 8593 89
+ 3095 1
= 8595 240
imp 8596 89
all 8597
imp 8598 89
imp 8599 400
= 402 1063
imp 8601 89
all 8602
imp 8603 89
= 408 723
= 169 8504
imp 8606 89
all 8607
imp 8608 89
imp 8609 449
all 8610
all 8611
* 8159 5
s 8613
= 453 8614
imp 8615 89
all 8616
imp 8617 89
* 1 8614
+ 8619 240
= 17 8620
imp 8621 89
all 8622
imp 8623 89
imp 8624 89
imp 8618 8625
imp 8626 89
imp 8627 89
imp 8612 8628
imp 8629 89
imp 8630 89
imp 424 8631
imp 8632 89
imp 8633 89
all 8634
imp 8635 89
imp 8636 89
all 8637
imp 8638 89
imp 8639 562
imp 8640 89
imp 8641 89
imp 8605 8642
imp 8643 89
imp 8644 89
all 8645
imp 8646 89
imp 8647 89
all 8648
imp 8649 89
imp 8650 89
all 8651
imp 8652 89
imp 8653 89
all 8654
imp 8655 89
imp 8604 8656
imp 8657 89
imp 8600 8658
imp 8659 89
imp 8660 812
imp 8661 89
imp 8662 89
all 8663
imp 8664 89
imp 8665 89
all 8666
imp 8667 89
imp 8668 668
imp 8669 89
imp 8670 89
imp 336 8671
imp 8672 89
imp 8673 89
all 8674
imp 8675 89
imp 8676 89
all 8677
imp 8678 89
imp 3711 8679
all 8680
imp 8681 89
imp 3825 8682
imp 8683 89
imp 8684 89
imp 371 8685
imp 8686 89
imp 8687 89
all 8688
imp 8689 89
imp 8690 89
all 8691
imp 8692 89
imp 709 8679
all 8694
imp 8695 89
imp 541 8696
imp 8697 89
imp 8698 89
imp 371 8699
imp 8700 89
imp 8701 89
all 8702
imp 8703 89
imp 8704 89
all 8705
imp 8706 89
imp 8707 3682
imp 8693 8708
imp 8594 8709
all 8710
all 8711
all 8712
all 8713
spec 3858 240 4391
spec 8714 525 8715
spec 8491 241 8716
spec 8300 127 8717
spec 8126 17 8718
spec 7973 112 8719
mp 7822 8720 4391
mp 7777 8721 4391
mp 7460 8722 4391
subst 7211 7213 7209 7743 8723
refl 127
law 8725
subst 7210 127 7209 8724 8726
imp 959 7138
all 8728
all 8729
= 3488 980
imp 8731 89
all 8732
imp 8733 89
+ 985 525
= 17 8735
imp 8736 89
all 8737
imp 8738 89
imp 8739 89
imp 8734 8740
imp 8741 89
imp 8742 89
imp 8730 8743
imp 8744 89
imp 8745 89
imp 424 8746
imp 8747 89
imp 8748 89
all 8749
imp 8750 89
imp 8751 89
all 8752
imp 8753 89
imp 1866 7181
all 8755
all 8756
imp 8757 4513
imp 8758 89
imp 8759 89
imp 424 8760
imp 8761 89
imp 8762 89
all 8763
imp 8764 89
imp 8765 89
all 8766
imp 8767 89
* 112 1051
s 8769
+ 8770 1
= 8771 2883
imp 8772 89
all 8773
imp 8774 89
+ 2888 8769
= 17 8776
imp 8777 89
all 8778
imp 8779 89
imp 8780 89
imp 8775 8781
imp 8782 89
imp 8783 89
imp 7184 8784
imp 8785 89
imp 8786 89
imp 424 8787
imp 8788 89
imp 8789 89
all 8790
imp 8791 89
imp 8792 89
all 8793
imp 8794 89
imp 8768 8795
* 5 710
s 8797
+ 8798 1
= 8799 435
imp 8800 89
all 8801
imp 8802 89
+ 440 8797
= 127 8804
imp 8805 89
all 8806
imp 8807 89
imp 8808 89
imp 8803 8809
imp 8810 89
imp 307 8811
imp 1551 8812
all 8813
all 8814
imp 8815 1627
imp 8816 89
imp 8817 89
imp 424 8818
imp 8819 89
imp 8820 89
all 8821
imp 8822 89
imp 8823 89
all 8824
imp 8825 89
imp 1642 8812
all 8827
all 8828
* 112 394
s 8830
+ 8831 1
= 8832 375
imp 8833 89
all 8834
imp 8835 89
+ 380 8830
= 17 8837
imp 8838 89
all 8839
imp 8840 89
imp 8841 89
imp 8836 8842
imp 8843 89
imp 8844 89
imp 8829 8845
imp 8846 89
imp 8847 89
imp 424 8848
imp 8849 89
imp 8850 89
all 8851
imp 8852 89
imp 8853 89
all 8854
imp 8855 89
imp 8826 8856
all 8857
spec 3065 526 4391
spec 8858 240 8859
spec 8796 112 8860
imp 7494 8768
spec 8862 112 4391
mp 7460 8863 4391
mp 8754 8861 8864
subst 7208 7209 127 8727 8865
intro 8866
mp 1017 4391 4391
intro 8868
intro 8869
mp 6516 4391 8870
intro 8871
dne 8872
mp 1017 8867 8873
intro 8874
mp 6515 4391 4391
intro 8876
intro 8877
mp 6516 4391 8878
intro 8879
dne 8880
mp 6515 8875 8881
intro 8882
mp 6517 4391 4391
intro 8884
intro 8885
mp 6519 4391 8886
intro 8887
dne 8888
mp 6517 8883 8889
intro 8890
mp 6422 4391 4391
intro 8892
intro 8893
mp 6519 4391 8894
intro 8895
dne 8896
mp 6422 8891 8897
intro 8898
mp 6520 8899 4391
mp 7165 4391 8900
intro 8901
gen 8902
mp 6522 4391 8903
intro 8904
dne 8905
mp 7122 4391 8906
intro 8907
gen 8908
mp 6525 7075 8909
intro 8910
dne 8911
mp 6344 4391 8912
intro 8913
gen 8914
mp 6249 6325 8915
intro 8916
dne 8917
mp 6213 4391 8918
intro 8919
gen 8920
mp 6110 6186 8921
intro 8922
dne 8923
intro 8924
gen 8925
intro 8926
gen 8927
mp 5894 6075 8928
gen 8929
mp 4050 5756 8930
intro 8931
= 69 1
spec 49 1 4391
= 69 64
imp 3213 191
imp 517 1947
imp 8937 89
imp 8938 89
imp 1830 8939
imp 8940 89
imp 8941 89
imp 3219 8942
imp 8943 89
imp 8944 89
all 8945
imp 8946 89
imp 8947 89
all 8948
imp 8949 89
imp 8950 89
all 8951
imp 8952 89
imp 8953 89
all 8954
imp 8955 89
imp 3218 8956
imp 8957 89
imp 8936 8958
imp 8959 89
imp 8960 191
imp 3213 8961
imp 7319 191
= 25 407
imp 8964 89
all 8965
imp 8966 89
= 1861 393
imp 894 1950
imp 8969 89
imp 8970 89
imp 8968 8971
imp 8972 89
imp 8973 89
all 8974
imp 8975 89
imp 8976 89
all 8977
imp 8978 89
imp 8979 89
all 8980
imp 8981 89
imp 8982 89
all 8983
imp 8984 89
imp 8967 8985
imp 8986 89
imp 8963 8987
imp 8988 89
imp 8989 191
imp 7319 8990
all 8991
spec 1975 240 4391
spec 8992 112 8993
spec 8962 5 8994
mp 3885 8995 4391
mp 3936 8996 4391
subst 8935 5 0 8997 5214
subst 8933 48 0 8934 8998
subst 7298 59 0 8999 4391
intro 9000
mp 637 4391 4391
intro 9002
intro 9003
mp 3967 4391 9004
intro 9005
dne 9006
mp 637 9001 9007
intro 9008
mp 3966 4391 4391
intro 9010
intro 9011
mp 3967 4391 9012
intro 9013
dne 9014
mp 3966 9009 9015
intro 9016
mp 3968 4391 4391
intro 9018
intro 9019
mp 3970 4391 9020
intro 9021
dne 9022
mp 3968 9017 9023
intro 9024
mp 3936 4391 4391
intro 9026
intro 9027
mp 3970 4391 9028
intro 9029
dne 9030
mp 3936 9025 9031
intro 9032
mp 3971 9033 4391
mp 3348 4391 9034
intro 9035
gen 9036
mp 3973 4391 9037
intro 9038
dne 9039
mp 400 4391 9040
intro 9041
gen 9042
mp 3976 4391 9043
intro 9044
dne 9045
intro 9046
intro 9047
gen 9048
gen 9049
gen 9050
gen 9051
mp 3983 8932 9052
intro 9053
imp 6201 3305
imp 9055 89
imp 9056 89
imp 371 9057
imp 9058 89
imp 9059 89
all 9060
imp 9061 89
imp 9062 89
all 9063
imp 9064 89
imp 3460 3305
imp 9066 89
imp 9067 89
imp 371 9068
imp 9069 89
imp 9070 89
all 9071
imp 9072 89
imp 9073 89
all 9074
imp 9075 89
imp 9076 104
imp 9065 9077
all 9078
all 9079
imp 3874 9080
all 9081
imp 1050 679
all 9083
imp 9084 89
imp 2155 9085
imp 9086 89
imp 9087 89
imp 371 9088
imp 9089 89
imp 9090 89
all 9091
imp 9092 89
imp 9093 89
all 9094
imp 9095 89
imp 1046 9085
imp 9097 89
imp 9098 89
imp 371 9099
imp 9100 89
imp 9101 89
all 9102
imp 9103 89
imp 9104 89
all 9105
imp 9106 89
imp 9107 104
imp 9096 9108
all 9109
all 9110
ind 3874
imp 1050 3195
all 9113
imp 9114 89
imp 1046 9115
imp 9116 89
imp 9117 89
imp 371 9118
imp 9119 89
imp 9120 89
all 9121
imp 9122 89
imp 9123 89
all 9124
imp 9125 89
imp 9126 191
imp 779 1152
imp 9128 89
imp 9129 89
all 9130
imp 9131 89
imp 9132 89
all 9133
imp 9134 89
imp 9135 668
imp 9136 89
imp 9137 89
imp 336 9138
imp 9139 89
imp 9140 89
all 9141
imp 9142 89
imp 9143 89
all 9144
imp 9145 89
imp 1050 9146
all 9147
imp 9148 89
imp 1046 9149
imp 9150 89
imp 9151 89
imp 371 9152
imp 9153 89
imp 9154 89
all 9155
imp 9156 89
imp 9157 89
all 9158
imp 9159 89
imp 9160 191
all 9161
spec 1188 112 4391
spec 9162 17 9163
spec 9127 1 9164
mp 9107 9165 4391
subst 5448 1 0 9166 5523
spec 9127 5 9164
mp 9096 9168 4391
subst 7495 0 1 9167 9169
intro 9170
intro 9171
gen 9172
gen 9173
mp 9111 9112 9174
imp 4423 4831
all 9176
imp 9177 89
imp 2577 9178
imp 9179 89
imp 9180 89
imp 371 9181
imp 9182 89
imp 9183 89
all 9184
imp 9185 89
imp 9186 89
all 9187
imp 9188 89
= 2403 608
imp 9190 89
all 9191
imp 9192 89
imp 9193 400
= 4443 584
imp 9195 89
all 9196
imp 9197 89
= 4448 902
imp 2448 4476
imp 9200 89
imp 9201 89
imp 9199 9202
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
imp 9198 9216
imp 9217 89
imp 9194 9218
imp 9219 89
imp 1866 2485
all 9221
all 9222
imp 9223 4513
imp 9224 89
imp 9225 89
imp 424 9226
imp 9227 89
imp 9228 89
all 9229
imp 9230 89
imp 9231 89
all 9232
imp 9233 89
imp 9234 638
imp 9235 89
imp 9236 89
imp 9220 9237
imp 9238 89
imp 9239 89
all 9240
imp 9241 89
imp 9242 89
all 9243
imp 9244 89
= 112 8
imp 9246 89
imp 9245 9247
imp 9248 89
imp 9249 89
imp 9189 9250
imp 9251 89
imp 9252 89
all 9253
imp 9254 89
imp 9255 89
all 9256
= 372 3694
imp 9258 89
all 9259
imp 9260 89
+ 3699 112
= 17 9262
imp 9263 89
all 9264
imp 9265 89
imp 9266 89
imp 9261 9267
imp 9268 89
imp 9269 3828
imp 9270 89
imp 9271 89
imp 371 9272
imp 9273 89
imp 9274 89
all 9275
imp 9276 89
imp 9277 89
all 9278
imp 9279 89
imp 4930 6389
imp 9281 89
imp 9282 89
all 9283
imp 9284 89
imp 9285 89
all 9286
imp 9287 89
imp 9288 668
imp 9289 89
imp 9290 89
imp 336 9291
imp 9292 89
imp 9293 89
all 9294
imp 9295 89
imp 9296 89
all 9297
imp 9298 89
imp 4566 9299
all 9300
imp 9301 89
imp 1912 9302
imp 9303 89
imp 9304 89
imp 371 9305
imp 9306 89
imp 9307 89
all 9308
imp 9309 89
imp 9310 89
all 9311
imp 9312 89
= 1052 407
imp 9314 89
all 9315
imp 9316 89
imp 9317 400
= 4586 955
imp 9319 89
all 9320
imp 9321 89
= 4591 483
imp 1098 4619
imp 9324 89
imp 9325 89
imp 9323 9326
imp 9327 89
imp 9328 89
all 9329
imp 9330 89
imp 9331 89
all 9332
imp 9333 89
imp 9334 89
all 9335
imp 9336 89
imp 9337 89
all 9338
imp 9339 89
imp 9322 9340
imp 9341 89
imp 9318 9342
imp 9343 89
imp 1991 1135
all 9345
all 9346
imp 9347 4656
imp 9348 89
imp 9349 89
imp 424 9350
imp 9351 89
imp 9352 89
all 9353
imp 9354 89
imp 9355 89
all 9356
imp 9357 89
imp 9358 638
imp 9359 89
imp 9360 89
imp 9344 9361
imp 9362 89
imp 9363 89
all 9364
imp 9365 89
imp 9366 89
all 9367
imp 9368 89
imp 9369 1018
imp 9370 89
imp 9371 89
imp 9313 9372
imp 9373 89
imp 9374 89
all 9375
imp 9376 89
imp 9377 89
all 9378
imp 9379 89
imp 9280 9380
imp 392 4831
all 9382
imp 9383 89
imp 388 9384
imp 9385 89
imp 9386 89
imp 371 9387
imp 9388 89
imp 9389 89
all 9390
imp 9391 89
imp 9392 89
all 9393
imp 9394 89
imp 6984 6596
imp 9396 89
imp 9397 89
all 9398
imp 9399 89
imp 9400 89
all 9401
imp 9402 89
imp 9403 668
imp 9404 89
imp 9405 89
imp 336 9406
imp 9407 89
imp 9408 89
all 9409
imp 9410 89
imp 9411 89
all 9412
imp 9413 89
imp 709 9414
all 9415
imp 9416 89
imp 705 9417
imp 9418 89
imp 9419 89
imp 371 9420
imp 9421 89
imp 9422 89
all 9423
imp 9424 89
imp 9425 89
all 9426
imp 9427 89
imp 959 604
all 9429
all 9430
imp 9431 994
imp 9432 89
imp 9433 89
imp 424 9434
imp 9435 89
imp 9436 89
all 9437
imp 9438 89
imp 9439 89
all 9440
imp 9441 89
imp 9442 638
imp 9443 89
imp 9444 89
imp 7048 9445
imp 9446 89
imp 9447 89
all 9448
imp 9449 89
imp 9450 89
all 9451
imp 9452 89
imp 9453 1018
imp 9454 89
imp 9455 89
imp 9428 9456
imp 9457 89
imp 9458 89
all 9459
imp 9460 89
imp 9461 89
all 9462
imp 9463 89
imp 9395 9464
all 9465
imp 4930 641
imp 9467 89
imp 9468 89
all 9469
imp 9470 89
imp 9471 89
all 9472
imp 9473 89
imp 9474 668
imp 9475 89
imp 9476 89
imp 336 9477
imp 9478 89
imp 9479 89
all 9480
imp 9481 89
imp 9482 89
all 9483
imp 9484 89
imp 392 9485
all 9486
imp 9487 89
imp 388 9488
imp 9489 89
imp 9490 89
imp 371 9491
imp 9492 89
imp 9493 89
all 9494
imp 9495 89
imp 9496 89
all 9497
imp 9498 89
imp 7678 812
imp 9500 89
imp 9501 89
all 9502
imp 9503 89
imp 9504 89
all 9505
imp 9506 89
imp 9507 668
imp 9508 89
imp 9509 89
imp 336 9510
imp 9511 89
imp 9512 89
all 9513
imp 9514 89
imp 9515 89
all 9516
imp 9517 89
imp 709 9518
all 9519
imp 9520 89
imp 705 9521
imp 9522 89
imp 9523 89
imp 371 9524
imp 9525 89
imp 9526 89
all 9527
imp 9528 89
imp 9529 89
all 9530
imp 9531 89
= 3076 525
imp 9533 89
all 9534
imp 9535 89
imp 9536 400
= 853 902
imp 9538 89
all 9539
imp 9540 89
= 858 1796
imp 3122 933
imp 9543 89
imp 9544 89
imp 9542 9545
imp 9546 89
imp 9547 89
all 9548
imp 9549 89
imp 9550 89
all 9551
imp 9552 89
imp 9553 89
all 9554
imp 9555 89
imp 9556 89
all 9557
imp 9558 89
imp 9541 9559
imp 9560 89
imp 9537 9561
imp 9562 89
imp 9563 1008
imp 9564 89
imp 9565 89
all 9566
imp 9567 89
imp 9568 89
all 9569
imp 9570 89
imp 9571 1018
imp 9572 89
imp 9573 89
imp 9532 9574
imp 9575 89
imp 9576 89
all 9577
imp 9578 89
imp 9579 89
all 9580
imp 9581 89
imp 9499 9582
all 9583
all 9584
spec 1033 127 4391
spec 9585 112 9586
spec 9466 17 9587
spec 9381 5 9588
mp 9065 9589 4391
= 7 955
imp 9591 89
all 9592
imp 9593 89
imp 9594 9414
all 9595
imp 9596 89
imp 2033 9597
imp 9598 89
imp 9599 89
imp 371 9600
imp 9601 89
imp 9602 89
all 9603
imp 9604 89
imp 9605 89
all 9606
imp 9607 89
= 395 584
imp 9609 89
all 9610
imp 9611 89
imp 9612 400
= 5295 393
imp 9614 89
all 9615
imp 9616 89
= 5300 409
imp 482 5328
imp 9619 89
imp 9620 89
imp 9618 9621
imp 9622 89
imp 9623 89
all 9624
imp 9625 89
imp 9626 89
all 9627
imp 9628 89
imp 9629 89
all 9630
imp 9631 89
imp 9632 89
all 9633
imp 9634 89
imp 9617 9635
imp 9636 89
imp 9613 9637
imp 9638 89
imp 487 604
all 9640
all 9641
imp 9642 5365
imp 9643 89
imp 9644 89
imp 424 9645
imp 9646 89
imp 9647 89
all 9648
imp 9649 89
imp 9650 89
all 9651
imp 9652 89
imp 9653 638
imp 9654 89
imp 9655 89
imp 9639 9656
imp 9657 89
imp 9658 89
all 9659
imp 9660 89
imp 9661 89
all 9662
imp 9663 89
= 127 8
imp 9665 89
imp 9664 9666
imp 9667 89
imp 9668 89
imp 9608 9669
imp 9670 89
imp 9671 89
all 9672
imp 9673 89
imp 9674 89
all 9675
= 453 4263
imp 9677 89
all 9678
imp 9679 89
+ 4268 240
= 17 9681
imp 9682 89
all 9683
imp 9684 89
imp 9685 89
imp 9680 9686
imp 9687 89
imp 4280 4831
all 9689
imp 9690 89
imp 9688 9691
imp 9692 89
imp 9693 89
imp 371 9694
imp 9695 89
imp 9696 89
all 9697
imp 9698 89
imp 9699 89
all 9700
imp 9701 89
imp 4694 9299
all 9703
imp 9704 89
imp 3610 9705
imp 9706 89
imp 9707 89
imp 371 9708
imp 9709 89
imp 9710 89
all 9711
imp 9712 89
imp 9713 89
all 9714
imp 9715 89
= 7 393
imp 9717 89
all 9718
imp 9719 89
imp 7678 6781
imp 9721 89
imp 9722 89
all 9723
imp 9724 89
imp 9725 89
all 9726
imp 9727 89
imp 9728 668
imp 9729 89
imp 9730 89
imp 336 9731
imp 9732 89
imp 9733 89
all 9734
imp 9735 89
imp 9736 89
all 9737
imp 9738 89
imp 9720 9739
all 9740
imp 9741 89
imp 2647 9742
imp 9743 89
imp 9744 89
imp 371 9745
imp 9746 89
imp 9747 89
all 9748
imp 9749 89
imp 9750 89
all 9751
imp 9752 89
= 3076 955
imp 9754 89
all 9755
imp 9756 89
imp 9757 400
+ 955 1
= 9759 902
imp 9760 89
all 9761
imp 9762 89
+ 483 112
= 9764 1796
= 239 1073
imp 9766 89
all 9767
imp 9768 89
+ 1078 127
= 17 9770
imp 9771 89
all 9772
imp 9773 89
imp 9774 89
imp 9769 9775
imp 9776 89
imp 9777 89
imp 1070 9778
imp 9779 89
imp 9780 89
imp 424 9781
imp 9782 89
imp 9783 89
all 9784
imp 9785 89
imp 9786 89
all 9787
imp 9788 89
imp 9789 559
imp 9790 89
imp 9791 89
imp 3122 9792
imp 9793 89
imp 9794 89
imp 9765 9795
imp 9796 89
imp 9797 89
all 9798
imp 9799 89
imp 9800 89
all 9801
imp 9802 89
imp 9803 89
all 9804
imp 9805 89
imp 9806 89
all 9807
imp 9808 89
imp 9763 9809
imp 9810 89
imp 9758 9811
imp 9812 89
imp 898 3159
all 9814
all 9815
= 372 905
imp 9817 89
all 9818
imp 9819 89
+ 910 112
= 17 9821
imp 9822 89
all 9823
imp 9824 89
imp 9825 89
imp 9820 9826
imp 9827 89
imp 9828 89
imp 9816 9829
imp 9830 89
imp 9831 89
imp 424 9832
imp 9833 89
imp 9834 89
all 9835
imp 9836 89
imp 9837 89
all 9838
imp 9839 89
imp 9840 638
imp 9841 89
imp 9842 89
imp 9813 9843
imp 9844 89
imp 9845 89
all 9846
imp 9847 89
imp 9848 89
all 9849
imp 9850 89
imp 9851 1018
imp 9852 89
imp 9853 89
imp 9753 9854
imp 9855 89
imp 9856 89
all 9857
imp 9858 89
imp 9859 89
all 9860
imp 9861 89
imp 9716 9862
imp 392 9414
all 9864
imp 9865 89
imp 388 9866
imp 9867 89
imp 9868 89
imp 371 9869
imp 9870 89
imp 9871 89
all 9872
imp 9873 89
imp 9874 89
all 9875
imp 9876 89
imp 8660 7562
imp 9878 89
imp 9879 89
all 9880
imp 9881 89
imp 9882 89
all 9883
imp 9884 89
imp 9885 668
imp 9886 89
imp 9887 89
imp 336 9888
imp 9889 89
imp 9890 89
all 9891
imp 9892 89
imp 9893 89
all 9894
imp 9895 89
imp 709 9896
all 9897
imp 9898 89
imp 705 9899
imp 9900 89
imp 9901 89
imp 371 9902
imp 9903 89
imp 9904 89
all 9905
imp 9906 89
imp 9907 89
all 9908
imp 9909 89
= 711 525
imp 9911 89
all 9912
imp 9913 89
imp 9914 400
= 853 483
imp 9916 89
all 9917
imp 9918 89
= 858 721
imp 758 933
imp 9921 89
imp 9922 89
imp 9920 9923
imp 9924 89
imp 9925 89
all 9926
imp 9927 89
imp 9928 89
all 9929
imp 9930 89
imp 9931 89
all 9932
imp 9933 89
imp 9934 89
all 9935
imp 9936 89
imp 9919 9937
imp 9938 89
imp 9915 9939
imp 9940 89
imp 959 795
all 9942
all 9943
imp 9944 994
imp 9945 89
imp 9946 89
imp 424 9947
imp 9948 89
imp 9949 89
all 9950
imp 9951 89
imp 9952 89
all 9953
imp 9954 89
imp 9955 638
imp 9956 89
imp 9957 89
imp 9941 9958
imp 9959 89
imp 9960 89
all 9961
imp 9962 89
imp 9963 89
all 9964
imp 9965 89
imp 9966 1018
imp 9967 89
imp 9968 89
imp 9910 9969
imp 9970 89
imp 9971 89
all 9972
imp 9973 89
imp 9974 89
all 9975
imp 9976 89
imp 9877 9977
all 9978
imp 7678 641
imp 9980 89
imp 9981 89
all 9982
imp 9983 89
imp 9984 89
all 9985
imp 9986 89
imp 9987 668
imp 9988 89
imp 9989 89
imp 336 9990
imp 9991 89
imp 9992 89
all 9993
imp 9994 89
imp 9995 89
all 9996
imp 9997 89
imp 392 9998
all 9999
imp 10000 89
imp 388 10001
imp 10002 89
imp 10003 89
imp 371 10004
imp 10005 89
imp 10006 89
all 10007
imp 10008 89
imp 10009 89
all 10010
imp 10011 89
+ 731 1
= 10013 240
imp 10014 89
all 10015
imp 10016 89
imp 10017 400
= 402 425
imp 10019 89
all 10020
imp 10021 89
= 408 4723
v n27
= 169 10024
imp 10025 89
all 10026
imp 10027 89
imp 10028 449
all 10029
all 10030
* 8313 5
s 10032
= 453 10033
imp 10034 89
all 10035
imp 10036 89
* 1 10033
+ 10038 240
= 17 10039
imp 10040 89
all 10041
imp 10042 89
imp 10043 89
imp 10037 10044
imp 10045 89
imp 10046 89
imp 10031 10047
imp 10048 89
imp 10049 89
imp 424 10050
imp 10051 89
imp 10052 89
all 10053
imp 10054 89
imp 10055 89
all 10056
imp 10057 89
imp 10058 562
imp 10059 89
imp 10060 89
imp 10023 10061
imp 10062 89
imp 10063 89
all 10064
imp 10065 89
imp 10066 89
all 10067
imp 10068 89
imp 10069 89
all 10070
imp 10071 89
imp 10072 89
all 10073
imp 10074 89
imp 10022 10075
imp 10076 89
imp 10018 10077
imp 10078 89
imp 10079 812
imp 10080 89
imp 10081 89
all 10082
imp 10083 89
imp 10084 89
all 10085
imp 10086 89
imp 10087 668
imp 10088 89
imp 10089 89
imp 336 10090
imp 10091 89
imp 10092 89
all 10093
imp 10094 89
imp 10095 89
all 10096
imp 10097 89
imp 709 10098
all 10099
imp 10100 89
imp 705 10101
imp 10102 89
imp 10103 89
imp 371 10104
imp 10105 89
imp 10106 89
all 10107
imp 10108 89
imp 10109 89
all 10110
imp 10111 89
= 4712 525
imp 10113 89
all 10114
imp 10115 89
imp 10116 400
= 853 409
imp 10118 89
all 10119
imp 10120 89
= 858 454
imp 4758 933
imp 10123 89
imp 10124 89
imp 10122 10125
imp 10126 89
imp 10127 89
all 10128
imp 10129 89
imp 10130 89
all 10131
imp 10132 89
imp 10133 89
all 10134
imp 10135 89
imp 10136 89
all 10137
imp 10138 89
imp 10121 10139
imp 10140 89
imp 10117 10141
imp 10142 89
imp 10143 1008
imp 10144 89
imp 10145 89
all 10146
imp 10147 89
imp 10148 89
all 10149
imp 10150 89
imp 10151 1018
imp 10152 89
imp 10153 89
imp 10112 10154
imp 10155 89
imp 10156 89
all 10157
imp 10158 89
imp 10159 89
all 10160
imp 10161 89
imp 10012 10162
all 10163
all 10164
spec 1033 525 4391
spec 10165 240 10166
spec 9979 127 10167
spec 9863 17 10168
mp 9702 10169 4391
= 127 112
= 240 127
= 525 1
+ 112 17
= 2540 1
subst 7210 127 8 4391 8726
+ 1 112
= 10177 18
= 1 127
= 3488 1872
imp 10180 89
all 10181
imp 10182 89
+ 1877 525
= 17 10184
imp 10185 89
all 10186
imp 10187 89
imp 10188 89
imp 10183 10189
imp 10190 89
imp 10191 9597
imp 10192 89
imp 10193 89
imp 371 10194
imp 10195 89
imp 10196 89
all 10197
imp 10198 89
imp 10199 89
all 10200
imp 10201 89
= 1784 1996
imp 10203 89
all 10204
imp 10205 89
+ 2001 608
= 17 10207
imp 10208 89
all 10209
imp 10210 89
imp 10211 89
imp 10206 10212
imp 10213 89
imp 10214 9742
imp 10215 89
imp 10216 89
imp 371 10217
imp 10218 89
imp 10219 89
all 10220
imp 10221 89
imp 10222 89
all 10223
imp 10224 89
imp 4655 9742
imp 10226 89
imp 10227 89
imp 371 10228
imp 10229 89
imp 10230 89
all 10231
imp 10232 89
imp 10233 89
all 10234
imp 10235 89
imp 10236 5412
imp 10225 10237
= 7 902
imp 10239 89
all 10240
imp 10241 89
imp 10242 9896
all 10243
imp 10244 89
imp 505 10245
imp 10246 89
imp 10247 89
imp 371 10248
imp 10249 89
imp 10250 89
all 10251
imp 10252 89
imp 10253 89
all 10254
imp 10255 89
imp 5364 10245
imp 10257 89
imp 10258 89
imp 371 10259
imp 10260 89
imp 10261 89
all 10262
imp 10263 89
imp 10264 89
all 10265
imp 10266 89
imp 10267 104
imp 10256 10268
all 10269
spec 10270 112 4391
spec 10238 5 10271
mp 10202 10272 4391
mp 9608 10273 4391
refl 112
law 10275
subst 10179 112 5 10274 10276
= 25 18
= 1 112
imp 9653 3624
imp 10280 89
imp 10281 89
imp 9639 10282
imp 10283 89
imp 10284 89
all 10285
imp 10286 89
imp 10287 89
all 10288
= 112 5
= 127 17
= 711 393
imp 10292 89
all 10293
imp 10294 89
imp 10295 400
+ 393 1
= 10297 483
imp 10298 89
all 10299
imp 10300 89
+ 409 112
= 10302 721
= 239 457
imp 10304 89
all 10305
imp 10306 89
+ 462 127
= 17 10308
imp 10309 89
all 10310
imp 10311 89
imp 10312 89
imp 10307 10313
imp 10314 89
imp 10315 89
imp 452 10316
imp 10317 89
imp 10318 89
imp 424 10319
imp 10320 89
imp 10321 89
all 10322
imp 10323 89
imp 10324 89
all 10325
imp 10326 89
imp 10327 559
imp 10328 89
imp 10329 89
imp 758 10330
imp 10331 89
imp 10332 89
imp 10303 10333
imp 10334 89
imp 10335 89
all 10336
imp 10337 89
imp 10338 89
all 10339
imp 10340 89
imp 10341 89
all 10342
imp 10343 89
imp 10344 89
all 10345
imp 10346 89
imp 10301 10347
imp 10348 89
imp 10296 10349
imp 10350 89
imp 1800 795
all 10352
all 10353
= 372 1805
imp 10355 89
all 10356
imp 10357 89
+ 1810 112
= 17 10359
imp 10360 89
all 10361
imp 10362 89
imp 10363 89
imp 10358 10364
imp 10365 89
imp 10366 89
imp 10354 10367
imp 10368 89
imp 10369 89
imp 424 10370
imp 10371 89
imp 10372 89
all 10373
imp 10374 89
imp 10375 89
all 10376
imp 10377 89
imp 10378 3624
imp 10379 89
imp 10380 89
imp 10351 10381
imp 10382 89
imp 10383 89
all 10384
imp 10385 89
imp 10386 89
all 10387
= 240 112
= 525 127
= 608 1
* 127 112
= 10392 1
* 5 17
* 17 112
= 10395 1
subst 7210 127 59 4391 8726
= 10395 70
imp 10354 1819
imp 10399 89
imp 10400 89
imp 424 10401
imp 10402 89
imp 10403 89
all 10404
imp 10405 89
imp 10406 89
all 10407
imp 10408 89
imp 863 4795
all 10410
all 10411
= 3488 869
imp 10413 89
all 10414
imp 10415 89
+ 874 525
= 17 10417
imp 10418 89
all 10419
imp 10420 89
imp 10421 89
imp 10416 10422
imp 10423 89
imp 10424 89
imp 10412 10425
imp 10426 89
imp 10427 89
imp 424 10428
imp 10429 89
imp 10430 89
all 10431
imp 10432 89
imp 10433 89
all 10434
imp 10435 89
= 372 869
imp 10437 89
all 10438
imp 10439 89
+ 874 112
= 17 10441
imp 10442 89
all 10443
imp 10444 89
imp 10445 89
imp 10440 10446
imp 10447 89
imp 10448 89
imp 10412 10449
imp 10450 89
imp 10451 89
imp 424 10452
imp 10453 89
imp 10454 89
all 10455
imp 10456 89
imp 10457 89
all 10458
imp 10459 89
imp 10460 7298
imp 10436 10461
imp 2417 6372
all 10463
all 10464
imp 10465 5314
imp 10466 89
imp 10467 89
imp 424 10468
imp 10469 89
imp 10470 89
all 10471
imp 10472 89
imp 10473 89
all 10474
imp 10475 89
= 372 2423
imp 10477 89
all 10478
imp 10479 89
+ 2428 112
= 17 10481
imp 10482 89
all 10483
imp 10484 89
imp 10485 89
imp 10480 10486
imp 10487 89
imp 10488 89
imp 10465 10489
imp 10490 89
imp 10491 89
imp 424 10492
imp 10493 89
imp 10494 89
all 10495
imp 10496 89
imp 10497 89
all 10498
imp 10499 89
imp 10500 104
imp 10476 10501
all 10502
imp 1710 6579
all 10504
all 10505
imp 10506 1767
imp 10507 89
imp 10508 89
imp 424 10509
imp 10510 89
imp 10511 89
all 10512
imp 10513 89
imp 10514 89
all 10515
imp 10516 89
imp 10506 1729
imp 10518 89
imp 10519 89
imp 424 10520
imp 10521 89
imp 10522 89
all 10523
imp 10524 89
imp 10525 89
all 10526
imp 10527 89
imp 10528 104
imp 10517 10529
all 10530
all 10531
spec 3440 393 4391
spec 10532 955 10533
spec 10503 17 10534
spec 10462 1 10535
mp 10409 10536 4391
mp 10378 10537 4391
refl 10394
law 10539
subst 10398 17 1 10538 10540
subst 10396 59 127 10397 10541
= 10392 3413
= 112 0
imp 10295 10544
* 59 608
= 10546 17
imp 10547 89
imp 553 10548
imp 10549 89
imp 10550 89
imp 10327 10551
imp 10552 89
imp 10553 89
imp 758 10554
imp 10555 89
imp 10556 89
imp 10303 10557
imp 10558 89
imp 10559 89
all 10560
imp 10561 89
imp 10562 89
all 10563
imp 10564 89
imp 10565 89
all 10566
imp 10567 89
imp 10568 89
all 10569
imp 10570 89
imp 10301 10571
imp 10572 89
imp 10545 10573
imp 10574 89
= 4712 902
imp 10576 89
all 10577
imp 10578 89
imp 10579 1789
+ 902 1
= 10581 409
imp 10582 89
all 10583
imp 10584 89
+ 1796 112
= 10586 454
= 239 3097
imp 10588 89
all 10589
imp 10590 89
+ 3102 127
= 17 10592
imp 10593 89
all 10594
imp 10595 89
imp 10596 89
imp 10591 10597
imp 10598 89
imp 10599 89
imp 3094 10600
imp 10601 89
imp 10602 89
imp 424 10603
imp 10604 89
imp 10605 89
all 10606
imp 10607 89
imp 10608 89
all 10609
imp 10610 89
imp 10611 1836
imp 10612 89
imp 10613 89
imp 4758 10614
imp 10615 89
imp 10616 89
imp 10587 10617
imp 10618 89
imp 10619 89
all 10620
imp 10621 89
imp 10622 89
all 10623
imp 10624 89
imp 10625 89
all 10626
imp 10627 89
imp 10628 89
all 10629
imp 10630 89
imp 10585 10631
imp 10632 89
imp 10580 10633
imp 10634 89
imp 10579 191
imp 10611 1947
imp 10637 89
imp 10638 89
imp 4758 10639
imp 10640 89
imp 10641 89
imp 10587 10642
imp 10643 89
imp 10644 89
all 10645
imp 10646 89
imp 10647 89
all 10648
imp 10649 89
imp 10650 89
all 10651
imp 10652 89
imp 10653 89
all 10654
imp 10655 89
imp 10585 10656
imp 10657 89
imp 10636 10658
imp 10659 89
imp 10660 5412
imp 10635 10661
= 4864 483
imp 10663 89
all 10664
imp 10665 89
imp 10666 400
+ 483 1
= 10668 1796
imp 10669 89
all 10670
imp 10671 89
+ 721 112
= 10673 1063
= 239 733
imp 10675 89
all 10676
imp 10677 89
+ 738 127
= 17 10679
imp 10680 89
all 10681
imp 10682 89
imp 10683 89
imp 10678 10684
imp 10685 89
imp 10686 89
imp 730 10687
imp 10688 89
imp 10689 89
imp 424 10690
imp 10691 89
imp 10692 89
all 10693
imp 10694 89
imp 10695 89
all 10696
imp 10697 89
imp 10698 559
imp 10699 89
imp 10700 89
imp 4909 10701
imp 10702 89
imp 10703 89
imp 10674 10704
imp 10705 89
imp 10706 89
all 10707
imp 10708 89
imp 10709 89
all 10710
imp 10711 89
imp 10712 89
all 10713
imp 10714 89
imp 10715 89
all 10716
imp 10717 89
imp 10672 10718
imp 10719 89
imp 10667 10720
imp 10721 89
imp 10666 191
imp 10698 1947
imp 10724 89
imp 10725 89
imp 4909 10726
imp 10727 89
imp 10728 89
imp 10674 10729
imp 10730 89
imp 10731 89
all 10732
imp 10733 89
imp 10734 89
all 10735
imp 10736 89
imp 10737 89
all 10738
imp 10739 89
imp 10740 89
all 10741
imp 10742 89
imp 10672 10743
imp 10744 89
imp 10723 10745
imp 10746 89
imp 10747 104
imp 10722 10748
all 10749
= 6917 112
imp 10751 89
all 10752
imp 10753 89
imp 10754 400
= 113 721
imp 10756 89
all 10757
imp 10758 89
= 1986 425
imp 6963 2048
imp 10761 89
imp 10762 89
imp 10760 10763
imp 10764 89
imp 10765 89
all 10766
imp 10767 89
imp 10768 89
all 10769
imp 10770 89
imp 10771 89
all 10772
imp 10773 89
imp 10774 89
all 10775
imp 10776 89
imp 10759 10777
imp 10778 89
imp 10755 10779
imp 10780 89
imp 10754 191
imp 6963 2073
imp 10783 89
imp 10784 89
imp 10760 10785
imp 10786 89
imp 10787 89
all 10788
imp 10789 89
imp 10790 89
all 10791
imp 10792 89
imp 10793 89
all 10794
imp 10795 89
imp 10796 89
all 10797
imp 10798 89
imp 10759 10799
imp 10800 89
imp 10782 10801
imp 10802 89
imp 10803 104
imp 10781 10804
all 10805
all 10806
spec 2099 902 4391
spec 10807 955 10808
spec 10750 112 10809
spec 10662 5 10810
mp 10575 10811 4391
mp 10351 10812 4391
refl 1313
law 10814
subst 10543 112 5 10813 10815
subst 10393 10394 127 10542 10816
subst 10391 1313 127 10817 4391
intro 10818
mp 3623 4391 4391
intro 10820
intro 10821
mp 10379 4391 10822
intro 10823
dne 10824
mp 3623 10819 10825
intro 10826
mp 10378 4391 4391
intro 10828
intro 10829
mp 10379 4391 10830
intro 10831
dne 10832
mp 10378 10827 10833
intro 10834
mp 10380 4391 4391
intro 10836
intro 10837
mp 10382 4391 10838
intro 10839
dne 10840
mp 10380 10835 10841
intro 10842
mp 10351 4391 4391
intro 10844
intro 10845
mp 10382 4391 10846
intro 10847
dne 10848
mp 10351 10843 10849
intro 10850
mp 10383 10851 4391
mp 10390 4391 10852
intro 10853
gen 10854
mp 10385 4391 10855
intro 10856
dne 10857
mp 10389 4391 10858
intro 10859
gen 10860
mp 10388 4391 10861
intro 10862
dne 10863
intro 10864
mp 10280 4391 10822
intro 10866
dne 10867
mp 3623 10865 10868
intro 10869
mp 9653 4391 4391
intro 10871
intro 10872
mp 10280 4391 10873
intro 10874
dne 10875
mp 9653 10870 10876
intro 10877
mp 10281 4391 4391
intro 10879
intro 10880
mp 10283 4391 10881
intro 10882
dne 10883
mp 10281 10878 10884
intro 10885
mp 9639 4391 4391
intro 10887
intro 10888
mp 10283 4391 10889
intro 10890
dne 10891
mp 9639 10886 10892
intro 10893
mp 10284 10894 4391
mp 10291 4391 10895
intro 10896
gen 10897
mp 10286 4391 10898
intro 10899
dne 10900
mp 10290 4391 10901
intro 10902
gen 10903
mp 10289 4391 10904
intro 10905
dne 10906
refl 17
law 10908
subst 10279 17 1 10907 10909
subst 10278 1 17 10910 7736
subst 10178 5 112 10277 10911
subst 10175 8 127 10176 10912
subst 10173 10174 127 10913 4391
intro 10914
mp 9665 4391 4391
intro 10916
intro 10917
mp 9667 4391 10918
intro 10919
dne 10920
mp 9665 10915 10921
intro 10922
mp 9664 4391 4391
intro 10924
intro 10925
mp 9667 4391 10926
intro 10927
dne 10928
mp 9664 10923 10929
intro 10930
mp 9668 4391 4391
intro 10932
intro 10933
mp 9670 4391 10934
intro 10935
dne 10936
mp 9668 10931 10937
intro 10938
mp 9608 4391 4391
intro 10940
intro 10941
mp 9670 4391 10942
intro 10943
dne 10944
mp 9608 10939 10945
intro 10946
mp 9671 10947 4391
mp 10172 4391 10948
intro 10949
gen 10950
mp 9673 4391 10951
intro 10952
dne 10953
mp 10171 4391 10954
intro 10955
gen 10956
mp 9676 10170 10957
intro 10958
dne 10959
intro 10960
mp 9246 4391 4391
intro 10962
intro 10963
mp 9248 4391 10964
intro 10965
dne 10966
mp 9246 10961 10967
intro 10968
mp 9245 4391 4391
intro 10970
intro 10971
mp 9248 4391 10972
intro 10973
dne 10974
mp 9245 10969 10975
intro 10976
mp 9249 4391 4391
intro 10978
intro 10979
mp 9251 4391 10980
intro 10981
dne 10982
mp 9249 10977 10983
intro 10984
mp 9189 4391 4391
intro 10986
intro 10987
mp 9251 4391 10988
intro 10989
dne 10990
mp 9189 10985 10991
intro 10992
mp 9252 10993 4391
mp 5411 4391 10994
intro 10995
gen 10996
mp 9254 4391 10997
intro 10998
dne 10999
mp 37 4391 11000
intro 11001
gen 11002
mp 9257 9590 11003
intro 11004
dne 11005
intro 11006
intro 11007
gen 11008
gen 11009
intro 11010
gen 11011
mp 9082 9175 11012
gen 11013
gen 11014
mp 3877 9054 11015
intro 11016
= 453 6216
imp 11018 89
all 11019
imp 11020 89
+ 6221 240
= 17 11022
imp 11023 89
all 11024
imp 11025 89
imp 11026 89
imp 11021 11027
imp 11028 89
imp 6233 3799
all 11030
imp 11031 89
imp 11029 11032
imp 11033 89
imp 11034 89
imp 371 11035
imp 11036 89
imp 11037 89
all 11038
imp 11039 89
imp 11040 89
all 11041
imp 11042 89
= 239 6216
imp 11044 89
all 11045
imp 11046 89
+ 6221 127
= 17 11048
imp 11049 89
all 11050
imp 11051 89
imp 11052 89
imp 11047 11053
imp 11054 89
imp 6233 831
all 11056
imp 11057 89
imp 11055 11058
imp 11059 89
imp 11060 89
imp 371 11061
imp 11062 89
imp 11063 89
all 11064
imp 11065 89
imp 11066 89
all 11067
imp 11068 89
imp 9280 3682
imp 11069 11070
imp 11043 11071
all 11072
all 11073
all 11074
imp 3856 11075
all 11076
= 453 2336
imp 11078 89
all 11079
imp 11080 89
+ 2341 240
= 17 11082
imp 11083 89
all 11084
imp 11085 89
imp 11086 89
imp 11081 11087
imp 11088 89
+ 3537 1
= 11090 240
imp 11091 89
all 11092
imp 11093 89
imp 11094 400
= 402 903
imp 11096 89
all 11097
imp 11098 89
= 408 2421
= 169 4731
imp 11101 89
all 11102
imp 11103 89
imp 11104 449
all 11105
all 11106
* 8492 5
s 11108
= 453 11109
imp 11110 89
all 11111
imp 11112 89
* 1 11109
+ 11114 240
= 17 11115
imp 11116 89
all 11117
imp 11118 89
imp 11119 89
imp 11113 11120
imp 11121 89
imp 11122 89
imp 11107 11123
imp 11124 89
imp 11125 89
imp 424 11126
imp 11127 89
imp 11128 89
all 11129
imp 11130 89
imp 11131 89
all 11132
imp 11133 89
imp 11134 562
imp 11135 89
imp 11136 89
imp 11100 11137
imp 11138 89
imp 11139 89
all 11140
imp 11141 89
imp 11142 89
all 11143
imp 11144 89
imp 11145 89
all 11146
imp 11147 89
imp 11148 89
all 11149
imp 11150 89
imp 11099 11151
imp 11152 89
imp 11095 11153
imp 11154 89
imp 11155 3176
imp 11156 89
imp 11157 89
all 11158
imp 11159 89
imp 11160 89
all 11161
imp 11162 89
imp 11163 668
imp 11164 89
imp 11165 89
imp 336 11166
imp 11167 89
imp 11168 89
all 11169
imp 11170 89
imp 11171 89
all 11172
imp 11173 89
imp 2353 11174
all 11175
imp 11176 89
imp 11089 11177
imp 11178 89
imp 11179 89
imp 371 11180
imp 11181 89
imp 11182 89
all 11183
imp 11184 89
imp 11185 89
all 11186
imp 11187 89
= 239 2336
imp 11189 89
all 11190
imp 11191 89
+ 2341 127
= 17 11193
imp 11194 89
all 11195
imp 11196 89
imp 11197 89
imp 11192 11198
imp 11199 89
imp 2353 3195
all 11201
imp 11202 89
imp 11200 11203
imp 11204 89
imp 11205 89
imp 371 11206
imp 11207 89
imp 11208 89
all 11209
imp 11210 89
imp 11211 89
all 11212
imp 11213 89
+ 5 1234
= 17 11215
imp 9126 11216
imp 11214 11217
imp 11188 11218
all 11219
all 11220
all 11221
ind 3856
= 51 1
* 112 0
+ 51 11225
* 127 0
+ 51 11227
= 11228 1
+ 5 11225
+ 17 11227
+ 17 3680
= 11231 11232
imp 1050 831
all 11234
imp 11235 89
imp 1046 11236
imp 11237 89
imp 11238 89
imp 371 11239
imp 11240 89
imp 11241 89
all 11242
imp 11243 89
imp 11244 89
all 11245
imp 11246 89
imp 11247 191
imp 4779 1152
imp 11249 89
imp 11250 89
all 11251
imp 11252 89
imp 11253 89
all 11254
imp 11255 89
imp 11256 668
imp 11257 89
imp 11258 89
imp 336 11259
imp 11260 89
imp 11261 89
all 11262
imp 11263 89
imp 11264 89
all 11265
imp 11266 89
imp 1050 11267
all 11268
imp 11269 89
imp 1046 11270
imp 11271 89
imp 11272 89
imp 371 11273
imp 11274 89
imp 11275 89
all 11276
imp 11277 89
imp 11278 89
all 11279
imp 11280 89
imp 11281 191
all 11282
spec 1188 127 4391
spec 11283 112 11284
spec 11248 1 11285
mp 9126 11286 4391
subst 5448 1 0 11287 5523
refl 11230
law 11289
subst 11233 0 1 11288 11290
+ 1 11227
= 11228 11292
imp 2353 831
all 11294
imp 11295 89
imp 2349 11296
imp 11297 89
imp 11298 89
imp 371 11299
imp 11300 89
imp 11301 89
all 11302
imp 11303 89
imp 11304 89
all 11305
imp 11306 89
imp 11307 1692
imp 2353 11267
all 11309
imp 11310 89
imp 2349 11311
imp 11312 89
imp 11313 89
imp 371 11314
imp 11315 89
imp 11316 89
all 11317
imp 11318 89
imp 11319 89
all 11320
imp 11321 89
imp 11322 1692
all 11323
spec 2370 127 4391
spec 11324 112 11325
spec 11308 5 11326
mp 11214 11327 4391
subst 5414 5 51 11328 5445
refl 11226
law 11330
subst 11293 51 5 11329 11331
subst 11229 11230 11215 11291 11332
= 1 11228
+ 51 0
add0 51
law 11336
= 11228 356
mul0 112
law 11339
subst 11338 11225 0 11340 11331
subst 11229 11335 51 11337 11341
subst 11334 11226 51 11342 11331
subst 11224 11226 11215 11333 11343
imp 2353 3799
all 11345
imp 11346 89
imp 2349 11347
imp 11348 89
imp 11349 89
imp 371 11350
imp 11351 89
imp 11352 89
all 11353
imp 11354 89
imp 11355 89
all 11356
imp 11357 89
imp 11358 1692
imp 7909 1152
imp 11360 89
imp 11361 89
all 11362
imp 11363 89
imp 11364 89
all 11365
imp 11366 89
imp 11367 668
imp 11368 89
imp 11369 89
imp 336 11370
imp 11371 89
imp 11372 89
all 11373
imp 11374 89
imp 11375 89
all 11376
imp 11377 89
imp 2353 11378
all 11379
imp 11380 89
imp 2349 11381
imp 11382 89
imp 11383 89
imp 371 11384
imp 11385 89
imp 11386 89
all 11387
imp 11388 89
imp 11389 89
all 11390
imp 11391 89
imp 11392 1692
all 11393
spec 2370 238 4391
spec 11394 112 11395
spec 11359 17 11396
mp 11188 11397 4391
subst 7298 51 11215 11344 11398
intro 11399
intro 11400
intro 11401
gen 11402
gen 11403
gen 11404
mp 11222 11223 11405
imp 8060 6389
imp 11407 89
imp 11408 89
all 11409
imp 11410 89
imp 11411 89
all 11412
imp 11413 89
imp 11414 668
imp 11415 89
imp 11416 89
imp 336 11417
imp 11418 89
imp 11419 89
all 11420
imp 11421 89
imp 11422 89
all 11423
imp 11424 89
imp 4694 11425
all 11426
imp 11427 89
imp 6356 11428
imp 11429 89
imp 11430 89
imp 371 11431
imp 11432 89
imp 11433 89
all 11434
imp 11435 89
imp 11436 89
all 11437
imp 11438 89
+ 2702 1
= 11440 846
imp 11441 89
all 11442
imp 11443 89
imp 11444 400
= 847 1051
imp 11446 89
all 11447
imp 11448 89
= 6428 710
= 169 3095
imp 11451 89
all 11452
imp 11453 89
imp 11454 449
all 11455
all 11456
* 8147 5
s 11458
= 453 11459
imp 11460 89
all 11461
imp 11462 89
* 1 11459
+ 11464 240
= 17 11465
imp 11466 89
all 11467
imp 11468 89
imp 11469 89
imp 11463 11470
imp 11471 89
imp 11472 89
imp 11457 11473
imp 11474 89
imp 11475 89
imp 424 11476
imp 11477 89
imp 11478 89
all 11479
imp 11480 89
imp 11481 89
all 11482
imp 11483 89
imp 11484 6456
imp 11485 89
imp 11486 89
imp 11450 11487
imp 11488 89
imp 11489 89
all 11490
imp 11491 89
imp 11492 89
all 11493
imp 11494 89
imp 11495 89
all 11496
imp 11497 89
imp 11498 89
all 11499
imp 11500 89
imp 11449 11501
imp 11502 89
imp 11445 11503
imp 11504 89
imp 11505 6507
imp 11506 89
imp 11507 89
all 11508
imp 11509 89
imp 11510 89
all 11511
imp 11512 89
imp 11513 9666
imp 11514 89
imp 11515 89
imp 11439 11516
imp 11517 89
imp 11518 89
all 11519
imp 11520 89
imp 11521 89
all 11522
imp 7909 4812
imp 11524 89
imp 11525 89
all 11526
imp 11527 89
imp 11528 89
all 11529
imp 11530 89
imp 11531 668
imp 11532 89
imp 11533 89
imp 336 11534
imp 11535 89
imp 11536 89
all 11537
imp 11538 89
imp 11539 89
all 11540
imp 11541 89
imp 6545 11542
all 11543
imp 11544 89
imp 6541 11545
imp 11546 89
imp 11547 89
imp 371 11548
imp 11549 89
imp 11550 89
all 11551
imp 11552 89
imp 11553 89
all 11554
imp 11555 89
imp 8215 6596
imp 11557 89
imp 11558 89
all 11559
imp 11560 89
imp 11561 89
all 11562
imp 11563 89
imp 11564 668
imp 11565 89
imp 11566 89
imp 336 11567
imp 11568 89
imp 11569 89
all 11570
imp 11571 89
imp 11572 89
all 11573
imp 11574 89
imp 6563 11575
all 11576
imp 11577 89
imp 2896 11578
imp 11579 89
imp 11580 89
imp 371 11581
imp 11582 89
imp 11583 89
all 11584
imp 11585 89
imp 11586 89
all 11587
imp 11588 89
+ 2769 1
= 11590 1870
imp 11591 89
all 11592
imp 11593 89
imp 11594 400
= 2403 394
imp 11596 89
all 11597
imp 11598 89
= 6635 867
= 169 731
imp 11601 89
all 11602
imp 11603 89
imp 11604 449
all 11605
all 11606
* 8301 5
s 11608
= 453 11609
imp 11610 89
all 11611
imp 11612 89
* 1 11609
+ 11614 240
= 17 11615
imp 11616 89
all 11617
imp 11618 89
imp 11619 89
imp 11613 11620
imp 11621 89
imp 11622 89
imp 11607 11623
imp 11624 89
imp 11625 89
imp 424 11626
imp 11627 89
imp 11628 89
all 11629
imp 11630 89
imp 11631 89
all 11632
imp 11633 89
imp 11634 6663
imp 11635 89
imp 11636 89
imp 11600 11637
imp 11638 89
imp 11639 89
all 11640
imp 11641 89
imp 11642 89
all 11643
imp 11644 89
imp 11645 89
all 11646
imp 11647 89
imp 11648 89
all 11649
imp 11650 89
imp 11599 11651
imp 11652 89
imp 11595 11653
imp 11654 89
imp 11655 6714
imp 11656 89
imp 11657 89
all 11658
imp 11659 89
imp 11660 89
all 11661
imp 11662 89
imp 11663 1018
imp 11664 89
imp 11665 89
imp 11589 11666
imp 11667 89
imp 11668 89
all 11669
imp 11670 89
imp 11671 89
all 11672
imp 11673 89
imp 11556 11674
imp 392 11425
all 11676
imp 11677 89
imp 388 11678
imp 11679 89
imp 11680 89
imp 371 11681
imp 11682 89
imp 11683 89
all 11684
imp 11685 89
imp 11686 89
all 11687
imp 11688 89
imp 8369 6781
imp 11690 89
imp 11691 89
all 11692
imp 11693 89
imp 11694 89
all 11695
imp 11696 89
imp 11697 668
imp 11698 89
imp 11699 89
imp 336 11700
imp 11701 89
imp 11702 89
all 11703
imp 11704 89
imp 11705 89
all 11706
imp 11707 89
imp 709 11708
all 11709
imp 11710 89
imp 705 11711
imp 11712 89
imp 11713 89
imp 371 11714
imp 11715 89
imp 11716 89
all 11717
imp 11718 89
imp 11719 89
all 11720
imp 11721 89
= 11090 525
imp 11723 89
all 11724
imp 11725 89
imp 11726 400
= 853 903
imp 11728 89
all 11729
imp 11730 89
= 858 2421
imp 11134 933
imp 11733 89
imp 11734 89
imp 11732 11735
imp 11736 89
imp 11737 89
all 11738
imp 11739 89
imp 11740 89
all 11741
imp 11742 89
imp 11743 89
all 11744
imp 11745 89
imp 11746 89
all 11747
imp 11748 89
imp 11731 11749
imp 11750 89
imp 11727 11751
imp 11752 89
imp 11753 6862
imp 11754 89
imp 11755 89
all 11756
imp 11757 89
imp 11758 89
all 11759
imp 11760 89
imp 11761 1018
imp 11762 89
imp 11763 89
imp 11722 11764
imp 11765 89
imp 11766 89
all 11767
imp 11768 89
imp 11769 89
all 11770
imp 11771 89
imp 11689 11772
all 11773
imp 8215 641
imp 11775 89
imp 11776 89
all 11777
imp 11778 89
imp 11779 89
all 11780
imp 11781 89
imp 11782 668
imp 11783 89
imp 11784 89
imp 336 11785
imp 11786 89
imp 11787 89
all 11788
imp 11789 89
imp 11790 89
all 11791
imp 11792 89
imp 392 11793
all 11794
imp 11795 89
imp 388 11796
imp 11797 89
imp 11798 89
imp 371 11799
imp 11800 89
imp 11801 89
all 11802
imp 11803 89
imp 11804 89
all 11805
imp 11806 89
imp 709 8580
all 11808
imp 11809 89
imp 705 11810
imp 11811 89
imp 11812 89
imp 371 11813
imp 11814 89
imp 11815 89
all 11816
imp 11817 89
imp 11818 89
all 11819
imp 11820 89
= 3713 525
imp 11822 89
all 11823
imp 11824 89
imp 11825 400
= 853 710
imp 11827 89
all 11828
imp 11829 89
= 858 1071
imp 3759 933
imp 11832 89
imp 11833 89
imp 11831 11834
imp 11835 89
imp 11836 89
all 11837
imp 11838 89
imp 11839 89
all 11840
imp 11841 89
imp 11842 89
all 11843
imp 11844 89
imp 11845 89
all 11846
imp 11847 89
imp 11830 11848
imp 11849 89
imp 11826 11850
imp 11851 89
imp 11852 1008
imp 11853 89
imp 11854 89
all 11855
imp 11856 89
imp 11857 89
all 11858
imp 11859 89
imp 11860 1018
imp 11861 89
imp 11862 89
imp 11821 11863
imp 11864 89
imp 11865 89
all 11866
imp 11867 89
imp 11868 89
all 11869
imp 11870 89
imp 11807 11871
all 11872
all 11873
spec 1033 241 4391
spec 11874 127 11875
spec 11774 261 11876
spec 11675 17 11877
mp 11043 11878 4391
+ 17 7245
= 112 11880
* 525 17
+ 112 11882
= 127 11883
imp 7501 9739
all 11885
imp 11886 89
imp 2717 11887
imp 11888 89
imp 11889 89
imp 371 11890
imp 11891 89
imp 11892 89
all 11893
imp 11894 89
imp 11895 89
all 11896
imp 11897 89
= 3076 1051
imp 11899 89
all 11900
imp 11901 89
imp 11902 400
= 1052 902
imp 11904 89
all 11905
imp 11906 89
+ 710 112
= 11908 1796
= 239 11459
imp 11910 89
all 11911
imp 11912 89
+ 11464 127
= 17 11914
imp 11915 89
all 11916
imp 11917 89
imp 11918 89
imp 11913 11919
imp 11920 89
imp 11921 89
imp 11457 11922
imp 11923 89
imp 11924 89
imp 424 11925
imp 11926 89
imp 11927 89
all 11928
imp 11929 89
imp 11930 89
all 11931
imp 11932 89
imp 11933 559
imp 11934 89
imp 11935 89
imp 3122 11936
imp 11937 89
imp 11938 89
imp 11909 11939
imp 11940 89
imp 11941 89
all 11942
imp 11943 89
imp 11944 89
all 11945
imp 11946 89
imp 11947 89
all 11948
imp 11949 89
imp 11950 89
all 11951
imp 11952 89
imp 11907 11953
imp 11954 89
imp 11903 11955
imp 11956 89
imp 3533 3159
all 11958
all 11959
= 372 3539
imp 11961 89
all 11962
imp 11963 89
+ 3544 112
= 17 11965
imp 11966 89
all 11967
imp 11968 89
imp 11969 89
imp 11964 11970
imp 11971 89
imp 11972 89
imp 11960 11973
imp 11974 89
imp 11975 89
imp 424 11976
imp 11977 89
imp 11978 89
all 11979
imp 11980 89
imp 11981 89
all 11982
imp 11983 89
imp 11984 638
imp 11985 89
imp 11986 89
imp 11957 11987
imp 11988 89
imp 11989 89
all 11990
imp 11991 89
imp 11992 89
all 11993
imp 11994 89
= 240 8
imp 11996 89
imp 11995 11997
imp 11998 89
imp 11999 89
imp 11898 12000
imp 12001 89
imp 12002 89
all 12003
imp 12004 89
imp 12005 89
all 12006
= 3488 7746
imp 12008 89
all 12009
imp 12010 89
+ 7751 525
= 17 12012
imp 12013 89
all 12014
imp 12015 89
imp 12016 89
imp 12011 12017
imp 12018 89
imp 7763 9299
all 12020
imp 12021 89
imp 12019 12022
imp 12023 89
imp 12024 89
imp 371 12025
imp 12026 89
imp 12027 89
all 12028
imp 12029 89
imp 12030 89
all 12031
imp 12032 89
= 372 7825
imp 12034 89
all 12035
imp 12036 89
+ 7830 112
= 17 12038
imp 12039 89
all 12040
imp 12041 89
imp 12042 89
imp 12037 12043
imp 12044 89
imp 7842 9414
all 12046
imp 12047 89
imp 12045 12048
imp 12049 89
imp 12050 89
imp 371 12051
imp 12052 89
imp 12053 89
all 12054
imp 12055 89
imp 12056 89
all 12057
imp 12058 89
= 239 2771
imp 12060 89
all 12061
imp 12062 89
+ 2776 127
= 17 12064
imp 12065 89
all 12066
imp 12067 89
imp 12068 89
imp 12063 12069
imp 12070 89
imp 8278 9896
all 12072
imp 12073 89
imp 12071 12074
imp 12075 89
imp 12076 89
imp 371 12077
imp 12078 89
imp 12079 89
all 12080
imp 12081 89
imp 12082 89
all 12083
imp 12084 89
= 711 394
imp 12086 89
all 12087
imp 12088 89
imp 12089 400
= 395 483
imp 12091 89
all 12092
imp 12093 89
+ 867 112
= 12095 721
= 239 11609
imp 12097 89
all 12098
imp 12099 89
+ 11614 127
= 17 12101
imp 12102 89
all 12103
imp 12104 89
imp 12105 89
imp 12100 12106
imp 12107 89
imp 12108 89
imp 11607 12109
imp 12110 89
imp 12111 89
imp 424 12112
imp 12113 89
imp 12114 89
all 12115
imp 12116 89
imp 12117 89
all 12118
imp 12119 89
imp 12120 559
imp 12121 89
imp 12122 89
imp 758 12123
imp 12124 89
imp 12125 89
imp 12096 12126
imp 12127 89
imp 12128 89
all 12129
imp 12130 89
imp 12131 89
all 12132
imp 12133 89
imp 12134 89
all 12135
imp 12136 89
imp 12137 89
all 12138
imp 12139 89
imp 12094 12140
imp 12141 89
imp 12090 12142
imp 12143 89
= 169 2421
imp 12145 89
all 12146
imp 12147 89
imp 12148 795
all 12149
all 12150
* 3712 5
s 12152
= 372 12153
imp 12154 89
all 12155
imp 12156 89
* 1 12153
+ 12158 112
= 17 12159
imp 12160 89
all 12161
imp 12162 89
imp 12163 89
imp 12157 12164
imp 12165 89
imp 12166 89
imp 12151 12167
imp 12168 89
imp 12169 89
imp 424 12170
imp 12171 89
imp 12172 89
all 12173
imp 12174 89
imp 12175 89
all 12176
imp 12177 89
imp 12178 638
imp 12179 89
imp 12180 89
imp 12144 12181
imp 12182 89
imp 12183 89
all 12184
imp 12185 89
imp 12186 89
all 12187
imp 12188 89
imp 12189 1018
imp 12190 89
imp 12191 89
imp 12085 12192
imp 12193 89
imp 12194 89
all 12195
imp 12196 89
imp 12197 89
all 12198
imp 12199 89
imp 12059 12200
imp 392 9739
all 12202
imp 12203 89
imp 388 12204
imp 12205 89
imp 12206 89
imp 371 12207
imp 12208 89
imp 12209 89
all 12210
imp 12211 89
imp 12212 89
all 12213
imp 12214 89
imp 10079 8402
imp 12216 89
imp 12217 89
all 12218
imp 12219 89
imp 12220 89
all 12221
imp 12222 89
imp 12223 668
imp 12224 89
imp 12225 89
imp 336 12226
imp 12227 89
imp 12228 89
all 12229
imp 12230 89
imp 12231 89
all 12232
imp 12233 89
imp 709 12234
all 12235
imp 12236 89
imp 705 12237
imp 12238 89
imp 12239 89
imp 371 12240
imp 12241 89
imp 12242 89
all 12243
imp 12244 89
imp 12245 89
all 12246
imp 12247 89
imp 959 4795
all 12249
all 12250
imp 12251 994
imp 12252 89
imp 12253 89
imp 424 12254
imp 12255 89
imp 12256 89
all 12257
imp 12258 89
imp 12259 89
all 12260
imp 12261 89
imp 12262 638
imp 12263 89
imp 12264 89
imp 10143 12265
imp 12266 89
imp 12267 89
all 12268
imp 12269 89
imp 12270 89
all 12271
imp 12272 89
imp 12273 1018
imp 12274 89
imp 12275 89
imp 12248 12276
imp 12277 89
imp 12278 89
all 12279
imp 12280 89
imp 12281 89
all 12282
imp 12283 89
imp 12215 12284
all 12285
imp 8660 641
imp 12287 89
imp 12288 89
all 12289
imp 12290 89
imp 12291 89
all 12292
imp 12293 89
imp 12294 668
imp 12295 89
imp 12296 89
imp 336 12297
imp 12298 89
imp 12299 89
all 12300
imp 12301 89
imp 12302 89
all 12303
imp 12304 89
imp 392 12305
all 12306
imp 12307 89
imp 388 12308
imp 12309 89
imp 12310 89
imp 371 12311
imp 12312 89
imp 12313 89
all 12314
imp 12315 89
imp 12316 89
all 12317
imp 12318 89
+ 4731 1
= 12320 240
imp 12321 89
all 12322
imp 12323 89
imp 12324 400
= 402 3087
imp 12326 89
all 12327
imp 12328 89
= 408 4875
v n28
= 169 12331
imp 12332 89
all 12333
imp 12334 89
imp 12335 449
all 12336
all 12337
* 8505 5
s 12339
= 453 12340
imp 12341 89
all 12342
imp 12343 89
* 1 12340
+ 12345 240
= 17 12346
imp 12347 89
all 12348
imp 12349 89
imp 12350 89
imp 12344 12351
imp 12352 89
imp 12353 89
imp 12338 12354
imp 12355 89
imp 12356 89
imp 424 12357
imp 12358 89
imp 12359 89
all 12360
imp 12361 89
imp 12362 89
all 12363
imp 12364 89
imp 12365 562
imp 12366 89
imp 12367 89
imp 12330 12368
imp 12369 89
imp 12370 89
all 12371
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
imp 12329 12382
imp 12383 89
imp 12325 12384
imp 12385 89
imp 12386 812
imp 12387 89
imp 12388 89
all 12389
imp 12390 89
imp 12391 89
all 12392
imp 12393 89
imp 12394 668
imp 12395 89
imp 12396 89
imp 336 12397
imp 12398 89
imp 12399 89
all 12400
imp 12401 89
imp 12402 89
all 12403
imp 12404 89
imp 709 12405
all 12406
imp 12407 89
imp 705 12408
imp 12409 89
imp 12410 89
imp 371 12411
imp 12412 89
imp 12413 89
all 12414
imp 12415 89
imp 12416 89
all 12417
imp 12418 89
= 4864 525
imp 12420 89
all 12421
imp 12422 89
imp 12423 400
= 853 1796
imp 12425 89
all 12426
imp 12427 89
= 858 1063
imp 4909 933
imp 12430 89
imp 12431 89
imp 12429 12432
imp 12433 89
imp 12434 89
all 12435
imp 12436 89
imp 12437 89
all 12438
imp 12439 89
imp 12440 89
all 12441
imp 12442 89
imp 12443 89
all 12444
imp 12445 89
imp 12428 12446
imp 12447 89
imp 12424 12448
imp 12449 89
imp 12450 1008
imp 12451 89
imp 12452 89
all 12453
imp 12454 89
imp 12455 89
all 12456
imp 12457 89
imp 12458 1018
imp 12459 89
imp 12460 89
imp 12419 12461
imp 12462 89
imp 12463 89
all 12464
imp 12465 89
imp 12466 89
all 12467
imp 12468 89
imp 12319 12469
all 12470
all 12471
spec 1033 608 4391
spec 12472 525 12473
spec 12286 241 12474
spec 12201 112 12475
mp 12033 12476 4391
* 608 112
+ 127 12478
= 240 12479
* 407 127
+ 240 12481
= 525 12482
= 7 483
imp 12484 89
all 12485
imp 12486 89
imp 12487 12234
all 12488
imp 12489 89
imp 918 12490
imp 12491 89
imp 12492 89
imp 371 12493
imp 12494 89
imp 12495 89
all 12496
imp 12497 89
imp 12498 89
all 12499
imp 12500 89
imp 10579 400
imp 10611 559
imp 12503 89
imp 12504 89
imp 4758 12505
imp 12506 89
imp 12507 89
imp 10587 12508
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
imp 10585 12522
imp 12523 89
imp 12502 12524
imp 12525 89
imp 10460 638
imp 12527 89
imp 12528 89
imp 12526 12529
imp 12530 89
imp 12531 89
all 12532
imp 12533 89
imp 12534 89
all 12535
imp 12536 89
= 525 8
imp 12538 89
imp 12537 12539
imp 12540 89
imp 12541 89
imp 12501 12542
imp 12543 89
imp 12544 89
all 12545
imp 12546 89
imp 12547 89
all 12548
= 1784 2704
imp 12550 89
all 12551
imp 12552 89
+ 2709 608
= 17 12554
imp 12555 89
all 12556
imp 12557 89
imp 12558 89
imp 12553 12559
imp 12560 89
imp 12561 11887
imp 12562 89
imp 12563 89
imp 371 12564
imp 12565 89
imp 12566 89
all 12567
imp 12568 89
imp 12569 89
all 12570
imp 12571 89
imp 6699 12074
imp 12573 89
imp 12574 89
imp 371 12575
imp 12576 89
imp 12577 89
all 12578
imp 12579 89
imp 12580 89
all 12581
imp 12582 89
= 7 409
imp 12584 89
all 12585
imp 12586 89
* 5 4875
s 12588
+ 12589 1
= 12590 435
imp 12591 89
all 12592
imp 12593 89
+ 440 12588
= 127 12595
imp 12596 89
all 12597
imp 12598 89
imp 12599 89
imp 12594 12600
imp 12601 89
imp 307 12602
imp 588 12603
all 12604
all 12605
imp 12606 625
imp 12607 89
imp 12608 89
imp 424 12609
imp 12610 89
imp 12611 89
all 12612
imp 12613 89
imp 12614 89
all 12615
imp 12616 89
imp 12617 638
imp 12618 89
imp 12619 89
imp 12386 12620
imp 12621 89
imp 12622 89
all 12623
imp 12624 89
imp 12625 89
all 12626
imp 12627 89
imp 12628 668
imp 12629 89
imp 12630 89
imp 336 12631
imp 12632 89
imp 12633 89
all 12634
imp 12635 89
imp 12636 89
all 12637
imp 12638 89
imp 12587 12639
all 12640
imp 12641 89
imp 4461 12642
imp 12643 89
imp 12644 89
imp 371 12645
imp 12646 89
imp 12647 89
all 12648
imp 12649 89
imp 12650 89
all 12651
imp 12652 89
imp 10500 638
imp 12654 89
imp 12655 89
imp 10722 12656
imp 12657 89
imp 12658 89
all 12659
imp 12660 89
imp 12661 89
all 12662
imp 12663 89
imp 12664 1018
imp 12665 89
imp 12666 89
imp 12653 12667
imp 12668 89
imp 12669 89
all 12670
imp 12671 89
imp 12672 89
all 12673
imp 12674 89
imp 12583 12675
imp 392 12234
all 12677
imp 12678 89
imp 388 12679
imp 12680 89
imp 12681 89
imp 371 12682
imp 12683 89
imp 12684 89
all 12685
imp 12686 89
imp 12687 89
all 12688
imp 12689 89
+ 3724 1
= 12691 240
imp 12692 89
all 12693
imp 12694 89
imp 12695 400
= 402 723
imp 12697 89
all 12698
imp 12699 89
= 408 6928
v n29
= 169 12702
imp 12703 89
all 12704
imp 12705 89
imp 12706 449
all 12707
all 12708
s 10024
* 12710 5
s 12711
= 453 12712
imp 12713 89
all 12714
imp 12715 89
* 1 12712
+ 12717 240
= 17 12718
imp 12719 89
all 12720
imp 12721 89
imp 12722 89
imp 12716 12723
imp 12724 89
imp 12725 89
imp 12709 12726
imp 12727 89
imp 12728 89
imp 424 12729
imp 12730 89
imp 12731 89
all 12732
imp 12733 89
imp 12734 89
all 12735
imp 12736 89
imp 12737 562
imp 12738 89
imp 12739 89
imp 12701 12740
imp 12741 89
imp 12742 89
all 12743
imp 12744 89
imp 12745 89
all 12746
imp 12747 89
imp 12748 89
all 12749
imp 12750 89
imp 12751 89
all 12752
imp 12753 89
imp 12700 12754
imp 12755 89
imp 12696 12756
imp 12757 89
* 5 6928
s 12759
+ 12760 1
= 12761 435
imp 12762 89
all 12763
imp 12764 89
+ 440 12759
= 127 12766
imp 12767 89
all 12768
imp 12769 89
imp 12770 89
imp 12765 12771
imp 12772 89
imp 307 12773
imp 588 12774
all 12775
all 12776
imp 12777 625
imp 12778 89
imp 12779 89
imp 424 12780
imp 12781 89
imp 12782 89
all 12783
imp 12784 89
imp 12785 89
all 12786
imp 12787 89
imp 12788 638
imp 12789 89
imp 12790 89
imp 12758 12791
imp 12792 89
imp 12793 89
all 12794
imp 12795 89
imp 12796 89
all 12797
imp 12798 89
imp 12799 668
imp 12800 89
imp 12801 89
imp 336 12802
imp 12803 89
imp 12804 89
all 12805
imp 12806 89
imp 12807 89
all 12808
imp 12809 89
imp 709 12810
all 12811
imp 12812 89
imp 705 12813
imp 12814 89
imp 12815 89
imp 371 12816
imp 12817 89
imp 12818 89
all 12819
imp 12820 89
imp 12821 89
all 12822
imp 12823 89
= 6917 525
imp 12825 89
all 12826
imp 12827 89
imp 12828 400
= 853 721
imp 12830 89
all 12831
imp 12832 89
= 858 425
imp 6963 933
imp 12835 89
imp 12836 89
imp 12834 12837
imp 12838 89
imp 12839 89
all 12840
imp 12841 89
imp 12842 89
all 12843
imp 12844 89
imp 12845 89
all 12846
imp 12847 89
imp 12848 89
all 12849
imp 12850 89
imp 12833 12851
imp 12852 89
imp 12829 12853
imp 12854 89
imp 959 6579
all 12856
all 12857
imp 12858 994
imp 12859 89
imp 12860 89
imp 424 12861
imp 12862 89
imp 12863 89
all 12864
imp 12865 89
imp 12866 89
all 12867
imp 12868 89
imp 12869 638
imp 12870 89
imp 12871 89
imp 12855 12872
imp 12873 89
imp 12874 89
all 12875
imp 12876 89
imp 12877 89
all 12878
imp 12879 89
imp 12880 1018
imp 12881 89
imp 12882 89
imp 12824 12883
imp 12884 89
imp 12885 89
all 12886
imp 12887 89
imp 12888 89
all 12889
imp 12890 89
imp 12690 12891
all 12892
imp 12386 641
imp 12894 89
imp 12895 89
all 12896
imp 12897 89
imp 12898 89
all 12899
imp 12900 89
imp 12901 668
imp 12902 89
imp 12903 89
imp 336 12904
imp 12905 89
imp 12906 89
all 12907
imp 12908 89
imp 12909 89
all 12910
imp 12911 89
imp 392 12912
all 12913
imp 12914 89
imp 388 12915
imp 12916 89
imp 12917 89
imp 371 12918
imp 12919 89
imp 12920 89
all 12921
imp 12922 89
imp 12923 89
all 12924
imp 12925 89
+ 6936 1
= 12927 240
imp 12928 89
all 12929
imp 12930 89
imp 12931 400
= 402 4723
imp 12933 89
all 12934
imp 12935 89
= 408 7622
v n30
= 169 12938
imp 12939 89
all 12940
imp 12941 89
imp 12942 449
all 12943
all 12944
s 12331
* 12946 5
s 12947
= 453 12948
imp 12949 89
all 12950
imp 12951 89
* 1 12948
+ 12953 240
= 17 12954
imp 12955 89
all 12956
imp 12957 89
imp 12958 89
imp 12952 12959
imp 12960 89
imp 12961 89
imp 12945 12962
imp 12963 89
imp 12964 89
imp 424 12965
imp 12966 89
imp 12967 89
all 12968
imp 12969 89
imp 12970 89
all 12971
imp 12972 89
imp 12973 562
imp 12974 89
imp 12975 89
imp 12937 12976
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
imp 12936 12990
imp 12991 89
imp 12932 12992
imp 12993 89
imp 12994 812
imp 12995 89
imp 12996 89
all 12997
imp 12998 89
imp 12999 89
all 13000
imp 13001 89
imp 13002 668
imp 13003 89
imp 13004 89
imp 336 13005
imp 13006 89
imp 13007 89
all 13008
imp 13009 89
imp 13010 89
all 13011
imp 13012 89
imp 709 13013
all 13014
imp 13015 89
imp 705 13016
imp 13017 89
imp 13018 89
imp 371 13019
imp 13020 89
imp 13021 89
all 13022
imp 13023 89
imp 13024 89
all 13025
imp 13026 89
= 7611 525
imp 13028 89
all 13029
imp 13030 89
imp 13031 400
= 853 454
imp 13033 89
all 13034
imp 13035 89
= 858 3087
imp 7657 933
imp 13038 89
imp 13039 89
imp 13037 13040
imp 13041 89
imp 13042 89
all 13043
imp 13044 89
imp 13045 89
all 13046
imp 13047 89
imp 13048 89
all 13049
imp 13050 89
imp 13051 89
all 13052
imp 13053 89
imp 13036 13054
imp 13055 89
imp 13032 13056
imp 13057 89
imp 13058 1008
imp 13059 89
imp 13060 89
all 13061
imp 13062 89
imp 13063 89
all 13064
imp 13065 89
imp 13066 1018
imp 13067 89
imp 13068 89
imp 13027 13069
imp 13070 89
imp 13071 89
all 13072
imp 13073 89
imp 13074 89
all 13075
imp 13076 89
imp 12926 13077
all 13078
all 13079
spec 1033 584 4391
spec 13080 407 13081
spec 12893 608 13082
spec 12676 127 13083
mp 12572 13084 4391
* 584 240
+ 525 13086
= 608 13087
* 955 525
+ 608 13089
= 407 13090
= 584 1
+ 525 240
= 13093 1
* 955 5
+ 112 13095
+ 13096 127
* 393 17
+ 127 13098
+ 13099 240
= 13100 1
+ 17 8483
+ 13096 13102
* 393 5
+ 112 13104
+ 13099 13105
= 13106 1
* 955 8
+ 10174 13108
* 393 18
+ 2540 13110
= 13111 1
+ 608 13108
+ 407 13110
* 393 1
+ 407 13115
= 13114 13116
= 1 608
refl 525
law 13119
subst 13118 525 8 4391 13120
refl 13113
law 13122
subst 13117 8 525 13121 13123
+ 1 13110
= 13111 13125
= 1 407
refl 608
law 13128
subst 13127 608 10174 4391 13129
refl 13109
law 13131
subst 13126 10174 608 13130 13132
subst 13112 13113 13090 13124 13133
* 1 955
+ 17 112
+ 3241 13136
+ 13135 13137
= 1 13111
+ 13135 3241
+ 13136 13140
+ 112 127
* 17 393
+ 960 13143
+ 13142 13144
= 13145 1
+ 3241 112
+ 13135 13147
+ 17 13148
+ 13143 127
+ 960 13150
+ 112 13151
= 13152 1
+ 17 13147
+ 13135 13154
+ 112 13150
+ 960 13156
+ 960 1
= 13157 13158
+ 13143 1
+ 112 13160
+ 13143 113
= 13161 13162
+ 127 8
+ 5 128
= 13164 13165
all 13166
spec 34 17 4391
spec 13167 3241 13168
spec 13163 112 13169
refl 13155
law 13171
subst 13159 13154 13137 13170 13172
+ 112 13158
+ 960 113
= 13174 13175
spec 13167 13135 13168
spec 13176 13147 13177
subst 13153 13155 13138 13173 13178
+ 112 13140
+ 17 13180
+ 127 13144
+ 112 13182
= 13183 113
= 13182 1
+ 112 3241
+ 13135 13186
+ 127 13143
+ 960 13188
= 13189 13158
+ 1 127
= 128 13191
spec 15 112 4391
spec 13192 3241 13193
refl 13187
law 13195
subst 13190 13186 13147 13194 13196
+ 127 13158
+ 960 128
= 13198 13199
+ 240 8
+ 5 402
= 13201 13202
all 13203
spec 34 112 4391
spec 13204 13135 13205
spec 13200 3241 13206
subst 13185 13187 13148 13197 13207
refl 13181
law 13209
subst 13184 13180 13148 13208 13210
+ 13142 1
+ 112 128
= 13212 13213
+ 7300 1
= 13215 13164
all 13216
spec 23 17 4391
spec 13217 112 13218
spec 13214 13140 13219
subst 13146 13181 13149 13211 13220
subst 13146 13149 13138 13179 13221
+ 13136 13108
+ 13142 13110
= 13224 13212
= 13110 1
* 955 13
+ 5 17
* 393 13228
= 13229 1
+ 8483 13095
+ 13104 13098
= 13232 1
+ 13135 13095
+ 960 13098
= 13235 13158
* 1 393
= 13115 13237
spec 66 955 4391
spec 13238 5 13239
refl 13234
law 13241
subst 13236 13095 3241 13240 13242
+ 1 13098
= 13232 13244
spec 13238 1 13239
refl 13231
law 13247
subst 13245 8483 13135 13246 13248
subst 13233 13234 13140 13243 13249
* 393 8
+ 13104 13115
= 13251 13252
* 902 8
* 902 5
* 902 1
+ 13255 13256
= 13254 13257
all 13258
spec 74 955 4391
spec 13259 1 13260
spec 13253 5 13261
subst 13230 13231 13140 13250 13262
= 13110 13115
= 25 42
spec 15 5 4391
spec 13265 1 13266
refl 13108
law 13268
subst 13264 8 13 13267 13269
subst 13226 13227 13140 13263 13270
refl 13223
law 13272
subst 13225 13108 13140 13271 13273
spec 13192 17 13193
subst 13126 10174 13136 13275 13132
subst 13112 13223 13141 13274 13276
subst 13112 13141 13138 13222 13277
subst 13139 13109 13138 13278 13132
+ 13135 17
+ 13147 13280
+ 960 112
+ 13150 13282
= 13283 1
+ 13135 13136
+ 3241 13285
+ 13143 13158
+ 960 13160
= 13287 13288
* 112 902
+ 13290 8
+ 13290 1
+ 5 13292
= 13291 13293
all 13294
spec 34 3241 4391
spec 13295 13135 13296
spec 13289 13136 13297
+ 112 13280
+ 3241 13299
+ 127 13282
+ 13143 13301
= 13302 13160
= 13301 1
+ 13135 10174
+ 960 2540
= 13306 13158
refl 13305
law 13308
subst 13307 10174 13136 13275 13309
spec 13200 17 13206
subst 13304 13305 13285 13310 13311
refl 13300
law 13313
subst 13303 13299 13285 13312 13314
+ 13150 1
+ 13143 128
= 13316 13317
+ 13290 5
+ 13319 1
= 13320 13291
all 13321
spec 23 3241 4391
spec 13322 112 13323
spec 13318 13280 13324
subst 13284 13300 13286 13315 13325
subst 13284 13286 13138 13298 13326
+ 13147 13102
+ 13150 13105
= 13329 13316
= 13105 1
+ 17 13135
= 113 10177
spec 15 17 4391
spec 13333 13135 13334
= 13105 113
refl 13102
law 13337
subst 13336 8483 13135 13246 13338
subst 13331 13332 13280 13335 13339
refl 13328
law 13341
subst 13330 13102 13280 13340 13342
+ 1 13105
= 13106 13344
= 13099 1
= 13099 128
refl 13096
law 13348
subst 13347 13095 3241 13240 13349
subst 13346 13186 13147 13194 13350
refl 13103
law 13352
subst 13345 13096 13147 13351 13353
subst 13107 13328 13281 13343 13354
subst 13107 13281 13138 13327 13355
subst 13107 13138 13109 13279 13356
subst 13107 13109 13090 13134 13357
+ 13099 1
= 13100 13359
= 4712 903
imp 13361 89
all 13362
imp 13363 89
imp 13364 400
= 3076 409
imp 13366 89
all 13367
imp 13368 89
+ 2421 112
= 13370 454
= 239 11109
imp 13372 89
all 13373
imp 13374 89
+ 11114 127
= 17 13376
imp 13377 89
all 13378
imp 13379 89
imp 13380 89
imp 13375 13381
imp 13382 89
imp 13383 89
imp 11107 13384
imp 13385 89
imp 13386 89
imp 424 13387
imp 13388 89
imp 13389 89
all 13390
imp 13391 89
imp 13392 89
all 13393
imp 13394 89
imp 13395 559
imp 13396 89
imp 13397 89
imp 4758 13398
imp 13399 89
imp 13400 89
imp 13371 13401
imp 13402 89
imp 13403 89
all 13404
imp 13405 89
imp 13406 89
all 13407
imp 13408 89
imp 13409 89
all 13410
imp 13411 89
imp 13412 89
all 13413
imp 13414 89
imp 13369 13415
imp 13416 89
imp 13365 13417
imp 13418 89
imp 3498 4795
all 13420
all 13421
= 372 3504
imp 13423 89
all 13424
imp 13425 89
+ 3509 112
= 17 13427
imp 13428 89
all 13429
imp 13430 89
imp 13431 89
imp 13426 13432
imp 13433 89
imp 13434 89
imp 13422 13435
imp 13436 89
imp 13437 89
imp 424 13438
imp 13439 89
imp 13440 89
all 13441
imp 13442 89
imp 13443 89
all 13444
imp 13445 89
imp 13446 3624
imp 13447 89
imp 13448 89
imp 13419 13449
imp 13450 89
imp 13451 89
all 13452
imp 13453 89
imp 13454 89
all 13455
imp 13456 89
= 7843 903
imp 13458 89
all 13459
imp 13460 89
imp 13461 400
= 3076 867
imp 13463 89
all 13464
imp 13465 89
= 13370 455
imp 7888 13398
imp 13468 89
imp 13469 89
imp 13467 13470
imp 13471 89
imp 13472 89
all 13473
imp 13474 89
imp 13475 89
all 13476
imp 13477 89
imp 13478 89
all 13479
imp 13480 89
imp 13481 89
all 13482
imp 13483 89
imp 13466 13484
imp 13485 89
imp 13462 13486
imp 13487 89
= 525 59
imp 13489 89
imp 13446 13490
imp 13491 89
imp 13492 89
imp 13488 13493
imp 13494 89
imp 13495 89
all 13496
imp 13497 89
imp 13498 89
all 13499
imp 13500 89
= 7994 710
imp 13502 89
all 13503
imp 13504 89
imp 13505 400
= 711 2421
imp 13507 89
all 13508
imp 13509 89
+ 1071 112
= 13511 3095
= 239 3734
imp 13513 89
all 13514
imp 13515 89
+ 3739 127
= 17 13517
imp 13518 89
all 13519
imp 13520 89
imp 13521 89
imp 13516 13522
imp 13523 89
imp 13524 89
imp 3731 13525
imp 13526 89
imp 13527 89
imp 424 13528
imp 13529 89
imp 13530 89
all 13531
imp 13532 89
imp 13533 89
all 13534
imp 13535 89
imp 13536 559
imp 13537 89
imp 13538 89
imp 8039 13539
imp 13540 89
imp 13541 89
imp 13512 13542
imp 13543 89
imp 13544 89
all 13545
imp 13546 89
imp 13547 89
all 13548
imp 13549 89
imp 13550 89
all 13551
imp 13552 89
imp 13553 89
all 13554
imp 13555 89
imp 13510 13556
imp 13557 89
imp 13506 13558
imp 13559 89
imp 5791 6372
all 13561
all 13562
= 372 5797
imp 13564 89
all 13565
imp 13566 89
+ 5802 112
= 17 13568
imp 13569 89
all 13570
imp 13571 89
imp 13572 89
imp 13567 13573
imp 13574 89
imp 13575 89
imp 13563 13576
imp 13577 89
imp 13578 89
imp 424 13579
imp 13580 89
imp 13581 89
all 13582
imp 13583 89
imp 13584 89
all 13585
imp 13586 89
= 608 59
imp 13588 89
imp 13587 13589
imp 13590 89
imp 13591 89
imp 13560 13592
imp 13593 89
imp 13594 89
all 13595
imp 13596 89
imp 13597 89
all 13598
imp 13599 89
= 4864 710
imp 13601 89
all 13602
imp 13603 89
imp 13604 400
= 711 1796
imp 13606 89
all 13607
imp 13608 89
= 13511 1063
imp 4909 13539
imp 13611 89
imp 13612 89
imp 13610 13613
imp 13614 89
imp 13615 89
all 13616
imp 13617 89
imp 13618 89
all 13619
imp 13620 89
imp 13621 89
all 13622
imp 13623 89
imp 13624 89
all 13625
imp 13626 89
imp 13609 13627
imp 13628 89
imp 13605 13629
imp 13630 89
= 240 59
imp 13632 89
imp 13587 13633
imp 13634 89
imp 13635 89
imp 13631 13636
imp 13637 89
imp 13638 89
all 13639
imp 13640 89
imp 13641 89
all 13642
imp 13643 89
+ 112 13115
= 240 13645
imp 12664 13646
imp 13644 13647
imp 13600 13648
= 8148 867
imp 13650 89
all 13651
imp 13652 89
imp 13653 400
= 4712 1071
imp 13655 89
all 13656
imp 13657 89
+ 455 112
= 13659 731
= 239 7863
imp 13661 89
all 13662
imp 13663 89
+ 7868 127
= 17 13665
imp 13666 89
all 13667
imp 13668 89
imp 13669 89
imp 13664 13670
imp 13671 89
imp 13672 89
imp 7860 13673
imp 13674 89
imp 13675 89
imp 424 13676
imp 13677 89
imp 13678 89
all 13679
imp 13680 89
imp 13681 89
all 13682
imp 13683 89
imp 13684 559
imp 13685 89
imp 13686 89
imp 8194 13687
imp 13688 89
imp 13689 89
imp 13660 13690
imp 13691 89
imp 13692 89
all 13693
imp 13694 89
imp 13695 89
all 13696
imp 13697 89
imp 13698 89
all 13699
imp 13700 89
imp 13701 89
all 13702
imp 13703 89
imp 13658 13704
imp 13705 89
imp 13654 13706
imp 13707 89
imp 11454 6579
all 13709
all 13710
= 372 11459
imp 13712 89
all 13713
imp 13714 89
+ 11464 112
= 17 13716
imp 13717 89
all 13718
imp 13719 89
imp 13720 89
imp 13715 13721
imp 13722 89
imp 13723 89
imp 13711 13724
imp 13725 89
imp 13726 89
imp 424 13727
imp 13728 89
imp 13729 89
all 13730
imp 13731 89
imp 13732 89
all 13733
imp 13734 89
= 407 59
imp 13736 89
imp 13735 13737
imp 13738 89
imp 13739 89
imp 13708 13740
imp 13741 89
imp 13742 89
all 13743
imp 13744 89
imp 13745 89
all 13746
imp 13747 89
= 6917 867
imp 13749 89
all 13750
imp 13751 89
imp 13752 400
= 4712 721
imp 13754 89
all 13755
imp 13756 89
= 13659 425
imp 6963 13687
imp 13759 89
imp 13760 89
imp 13758 13761
imp 13762 89
imp 13763 89
all 13764
imp 13765 89
imp 13766 89
all 13767
imp 13768 89
imp 13769 89
all 13770
imp 13771 89
imp 13772 89
all 13773
imp 13774 89
imp 13757 13775
imp 13776 89
imp 13753 13777
imp 13778 89
imp 13735 3668
imp 13780 89
imp 13781 89
imp 13779 13782
imp 13783 89
imp 13784 89
all 13785
imp 13786 89
imp 13787 89
all 13788
imp 13789 89
= 6917 409
imp 13791 89
all 13792
imp 13793 89
imp 13794 400
+ 409 1
= 13796 721
imp 13797 89
all 13798
imp 13799 89
+ 454 112
= 13801 425
= 239 4733
imp 13803 89
all 13804
imp 13805 89
+ 4738 127
= 17 13807
imp 13808 89
all 13809
imp 13810 89
imp 13811 89
imp 13806 13812
imp 13813 89
imp 13814 89
imp 4730 13815
imp 13816 89
imp 13817 89
imp 424 13818
imp 13819 89
imp 13820 89
all 13821
imp 13822 89
imp 13823 89
all 13824
imp 13825 89
imp 13826 559
imp 13827 89
imp 13828 89
imp 6963 13829
imp 13830 89
imp 13831 89
imp 13802 13832
imp 13833 89
imp 13834 89
all 13835
imp 13836 89
imp 13837 89
all 13838
imp 13839 89
imp 13840 89
all 13841
imp 13842 89
imp 13843 89
all 13844
imp 13845 89
imp 13800 13846
imp 13847 89
imp 13795 13848
imp 13849 89
imp 1067 6579
all 13851
all 13852
= 372 1073
imp 13854 89
all 13855
imp 13856 89
+ 1078 112
= 17 13858
imp 13859 89
all 13860
imp 13861 89
imp 13862 89
imp 13857 13863
imp 13864 89
imp 13865 89
imp 13853 13866
imp 13867 89
imp 13868 89
imp 424 13869
imp 13870 89
imp 13871 89
all 13872
imp 13873 89
imp 13874 89
all 13875
imp 13876 89
imp 13877 638
imp 13878 89
imp 13879 89
imp 13850 13880
imp 13881 89
imp 13882 89
all 13883
imp 13884 89
imp 13885 89
all 13886
imp 13887 89
+ 5 13256
= 525 13889
imp 13888 13890
imp 13790 13891
imp 13748 13892
all 13893
= 8302 2421
imp 13895 89
all 13896
imp 13897 89
imp 13898 400
= 4864 455
imp 13900 89
all 13901
imp 13902 89
+ 3095 112
= 13904 4731
= 239 8014
imp 13906 89
all 13907
imp 13908 89
+ 8019 127
= 17 13910
imp 13911 89
all 13912
imp 13913 89
imp 13914 89
imp 13909 13915
imp 13916 89
imp 13917 89
imp 8011 13918
imp 13919 89
imp 13920 89
imp 424 13921
imp 13922 89
imp 13923 89
all 13924
imp 13925 89
imp 13926 89
all 13927
imp 13928 89
imp 13929 559
imp 13930 89
imp 13931 89
imp 8348 13932
imp 13933 89
imp 13934 89
imp 13905 13935
imp 13936 89
imp 13937 89
all 13938
imp 13939 89
imp 13940 89
all 13941
imp 13942 89
imp 13943 89
all 13944
imp 13945 89
imp 13946 89
all 13947
imp 13948 89
imp 13903 13949
imp 13950 89
imp 13899 13951
imp 13952 89
imp 11604 6764
all 13954
all 13955
= 372 11609
imp 13957 89
all 13958
imp 13959 89
+ 11614 112
= 17 13961
imp 13962 89
all 13963
imp 13964 89
imp 13965 89
imp 13960 13966
imp 13967 89
imp 13968 89
imp 13956 13969
imp 13970 89
imp 13971 89
imp 424 13972
imp 13973 89
imp 13974 89
all 13975
imp 13976 89
imp 13977 89
all 13978
imp 13979 89
imp 13980 3624
imp 13981 89
imp 13982 89
imp 13953 13983
imp 13984 89
imp 13985 89
all 13986
imp 13987 89
imp 13988 89
all 13989
imp 13990 89
= 7611 2421
imp 13992 89
all 13993
imp 13994 89
imp 13995 400
= 4864 454
imp 13997 89
all 13998
imp 13999 89
= 13904 3087
imp 7657 13932
imp 14002 89
imp 14003 89
imp 14001 14004
imp 14005 89
imp 14006 89
all 14007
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
imp 14000 14018
imp 14019 89
imp 13996 14020
imp 14021 89
imp 13980 3668
imp 14023 89
imp 14024 89
imp 14022 14025
imp 14026 89
imp 14027 89
all 14028
imp 14029 89
imp 14030 89
all 14031
imp 14032 89
= 7611 1796
imp 14034 89
all 14035
imp 14036 89
imp 14037 400
+ 1796 1
= 14039 454
imp 14040 89
all 14041
imp 14042 89
+ 1063 112
= 14044 3087
= 239 4884
imp 14046 89
all 14047
imp 14048 89
+ 4889 127
= 17 14050
imp 14051 89
all 14052
imp 14053 89
imp 14054 89
imp 14049 14055
imp 14056 89
imp 14057 89
imp 4882 14058
imp 14059 89
imp 14060 89
imp 424 14061
imp 14062 89
imp 14063 89
all 14064
imp 14065 89
imp 14066 89
all 14067
imp 14068 89
imp 14069 559
imp 14070 89
imp 14071 89
imp 7657 14072
imp 14073 89
imp 14074 89
imp 14045 14075
imp 14076 89
imp 14077 89
all 14078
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
imp 14043 14089
imp 14090 89
imp 14038 14091
imp 14092 89
imp 429 6764
all 14094
all 14095
= 372 457
imp 14097 89
all 14098
imp 14099 89
+ 462 112
= 17 14101
imp 14102 89
all 14103
imp 14104 89
imp 14105 89
imp 14100 14106
imp 14107 89
imp 14108 89
imp 14096 14109
imp 14110 89
imp 14111 89
imp 424 14112
imp 14113 89
imp 14114 89
all 14115
imp 14116 89
imp 14117 89
all 14118
imp 14119 89
imp 14120 638
imp 14121 89
imp 14122 89
imp 14093 14123
imp 14124 89
imp 14125 89
all 14126
imp 14127 89
imp 14128 89
all 14129
imp 14130 89
* 483 1
+ 5 14132
= 17 14133
imp 14131 14134
imp 14033 14135
imp 13991 14136
all 14137
all 14138
= 8493 526
imp 14140 89
all 14141
imp 14142 89
imp 14143 400
= 3488 3095
imp 14145 89
all 14146
imp 14147 89
= 3493 3724
imp 8540 3567
imp 14150 89
imp 14151 89
imp 14149 14152
imp 14153 89
imp 14154 89
all 14155
imp 14156 89
imp 14157 89
all 14158
imp 14159 89
imp 14160 89
all 14161
imp 14162 89
imp 14163 89
all 14164
imp 14165 89
imp 14148 14166
imp 14167 89
imp 14144 14168
imp 14169 89
imp 3592 7545
all 14171
all 14172
imp 14173 3611
imp 14174 89
imp 14175 89
imp 424 14176
imp 14177 89
imp 14178 89
all 14179
imp 14180 89
imp 14181 89
all 14182
imp 14183 89
imp 14184 3624
imp 14185 89
imp 14186 89
imp 14170 14187
imp 14188 89
imp 14189 89
all 14190
imp 14191 89
imp 14192 89
all 14193
imp 14194 89
= 8595 526
imp 14196 89
all 14197
imp 14198 89
imp 14199 400
= 3488 1063
imp 14201 89
all 14202
imp 14203 89
= 3493 723
imp 8639 3567
imp 14206 89
imp 14207 89
imp 14205 14208
imp 14209 89
imp 14210 89
all 14211
imp 14212 89
imp 14213 89
all 14214
imp 14215 89
imp 14216 89
all 14217
imp 14218 89
imp 14219 89
all 14220
imp 14221 89
imp 14204 14222
imp 14223 89
imp 14200 14224
imp 14225 89
imp 14184 3668
imp 14227 89
imp 14228 89
imp 14226 14229
imp 14230 89
imp 14231 89
all 14232
imp 14233 89
imp 14234 89
all 14235
imp 14236 89
= 8595 525
imp 14238 89
all 14239
imp 14240 89
imp 14241 400
= 853 1063
imp 14243 89
all 14244
imp 14245 89
= 858 723
imp 8639 933
imp 14248 89
imp 14249 89
imp 14247 14250
imp 14251 89
imp 14252 89
all 14253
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
imp 14246 14264
imp 14265 89
imp 14242 14266
imp 14267 89
imp 959 7545
all 14269
all 14270
imp 14271 994
imp 14272 89
imp 14273 89
imp 424 14274
imp 14275 89
imp 14276 89
all 14277
imp 14278 89
imp 14279 89
all 14280
imp 14281 89
imp 14282 638
imp 14283 89
imp 14284 89
imp 14268 14285
imp 14286 89
imp 14287 89
all 14288
imp 14289 89
imp 14290 89
all 14291
imp 14292 89
* 409 1
+ 5 14294
= 17 14295
imp 14293 14296
imp 14237 14297
imp 14195 14298
all 14299
all 14300
all 14301
+ 3732 1
= 14303 526
imp 14304 89
all 14305
imp 14306 89
imp 14307 400
= 3488 731
imp 14309 89
all 14310
imp 14311 89
= 3493 6936
= 169 12710
imp 14314 89
all 14315
imp 14316 89
imp 14317 449
all 14318
all 14319
s 8313
* 14321 5
s 14322
= 453 14323
imp 14324 89
all 14325
imp 14326 89
* 1 14323
+ 14328 240
= 17 14329
imp 14330 89
all 14331
imp 14332 89
imp 14333 89
imp 14327 14334
imp 14335 89
imp 14336 89
imp 14320 14337
imp 14338 89
imp 14339 89
imp 424 14340
imp 14341 89
imp 14342 89
all 14343
imp 14344 89
imp 14345 89
all 14346
imp 14347 89
imp 14348 3567
imp 14349 89
imp 14350 89
imp 14313 14351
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
imp 14312 14365
imp 14366 89
imp 14308 14367
imp 14368 89
imp 14369 3627
imp 14370 89
imp 14371 89
all 14372
imp 14373 89
imp 14374 89
all 14375
imp 14376 89
= 10013 526
imp 14378 89
all 14379
imp 14380 89
imp 14381 400
= 3488 425
imp 14383 89
all 14384
imp 14385 89
= 3493 4723
imp 10058 3567
imp 14388 89
imp 14389 89
imp 14387 14390
imp 14391 89
imp 14392 89
all 14393
imp 14394 89
imp 14395 89
all 14396
imp 14397 89
imp 14398 89
all 14399
imp 14400 89
imp 14401 89
all 14402
imp 14403 89
imp 14386 14404
imp 14405 89
imp 14382 14406
imp 14407 89
imp 14408 3671
imp 14409 89
imp 14410 89
all 14411
imp 14412 89
imp 14413 89
all 14414
imp 14415 89
= 10013 525
imp 14417 89
all 14418
imp 14419 89
imp 14420 400
= 853 425
imp 14422 89
all 14423
imp 14424 89
= 858 4723
imp 10058 933
imp 14427 89
imp 14428 89
imp 14426 14429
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
imp 14440 89
all 14441
imp 14442 89
imp 14425 14443
imp 14444 89
imp 14421 14445
imp 14446 89
imp 14447 1008
imp 14448 89
imp 14449 89
all 14450
imp 14451 89
imp 14452 89
all 14453
imp 14454 89
imp 14455 3682
imp 14416 14456
imp 14377 14457
all 14458
all 14459
all 14460
all 14461
spec 3690 393 4391
spec 14462 955 14463
spec 14302 584 14464
spec 14139 127 14465
spec 13894 17 14466
spec 13649 1 14467
mp 13501 14468 4391
mp 13457 14469 4391
mp 12537 14470 4391
refl 13097
law 14472
subst 13360 127 13102 14471 14473
subst 13101 13103 13090 13358 14474
+ 1 240
= 13093 14476
= 3488 3539
imp 14478 89
all 14479
imp 14480 89
+ 3544 525
= 17 14482
imp 14483 89
all 14484
imp 14485 89
imp 14486 89
imp 14481 14487
imp 14488 89
= 7 710
imp 14490 89
all 14491
imp 14492 89
imp 14493 12234
all 14494
imp 14495 89
imp 14489 14496
imp 14497 89
imp 14498 89
imp 371 14499
imp 14500 89
imp 14501 89
all 14502
imp 14503 89
imp 14504 89
all 14505
imp 14506 89
= 847 3539
imp 14508 89
all 14509
imp 14510 89
+ 3544 407
= 17 14512
imp 14513 89
all 14514
imp 14515 89
imp 14516 89
imp 14511 14517
imp 14518 89
= 14303 240
imp 14520 89
all 14521
imp 14522 89
imp 14523 400
= 402 731
imp 14525 89
all 14526
imp 14527 89
= 408 6936
imp 14348 562
imp 14530 89
imp 14531 89
imp 14529 14532
imp 14533 89
imp 14534 89
all 14535
imp 14536 89
imp 14537 89
all 14538
imp 14539 89
imp 14540 89
all 14541
imp 14542 89
imp 14543 89
all 14544
imp 14545 89
imp 14528 14546
imp 14547 89
imp 14524 14548
imp 14549 89
imp 14550 8402
imp 14551 89
imp 14552 89
all 14553
imp 14554 89
imp 14555 89
all 14556
imp 14557 89
imp 14558 668
imp 14559 89
imp 14560 89
imp 336 14561
imp 14562 89
imp 14563 89
all 14564
imp 14565 89
imp 14566 89
all 14567
imp 14568 89
imp 14493 14569
all 14570
imp 14571 89
imp 14519 14572
imp 14573 89
imp 14574 89
imp 371 14575
imp 14576 89
imp 14577 89
all 14578
imp 14579 89
imp 14580 89
all 14581
imp 14582 89
= 2403 12153
imp 14584 89
all 14585
imp 14586 89
+ 12158 584
= 17 14588
imp 14589 89
all 14590
imp 14591 89
imp 14592 89
imp 14587 14593
imp 14594 89
= 7 867
imp 14596 89
all 14597
imp 14598 89
+ 7861 1
= 14600 240
imp 14601 89
all 14602
imp 14603 89
imp 14604 400
= 402 4731
imp 14606 89
all 14607
imp 14608 89
= 408 7630
= 169 12946
imp 14611 89
all 14612
imp 14613 89
imp 14614 449
all 14615
all 14616
s 8505
* 14618 5
s 14619
= 453 14620
imp 14621 89
all 14622
imp 14623 89
* 1 14620
+ 14625 240
= 17 14626
imp 14627 89
all 14628
imp 14629 89
imp 14630 89
imp 14624 14631
imp 14632 89
imp 14633 89
imp 14617 14634
imp 14635 89
imp 14636 89
imp 424 14637
imp 14638 89
imp 14639 89
all 14640
imp 14641 89
imp 14642 89
all 14643
imp 14644 89
imp 14645 562
imp 14646 89
imp 14647 89
imp 14610 14648
imp 14649 89
imp 14650 89
all 14651
imp 14652 89
imp 14653 89
all 14654
imp 14655 89
imp 14656 89
all 14657
imp 14658 89
imp 14659 89
all 14660
imp 14661 89
imp 14609 14662
imp 14663 89
imp 14605 14664
imp 14665 89
imp 14666 12620
imp 14667 89
imp 14668 89
all 14669
imp 14670 89
imp 14671 89
all 14672
imp 14673 89
imp 14674 668
imp 14675 89
imp 14676 89
imp 336 14677
imp 14678 89
imp 14679 89
all 14680
imp 14681 89
imp 14682 89
all 14683
imp 14684 89
imp 14599 14685
all 14686
imp 14687 89
imp 14595 14688
imp 14689 89
imp 14690 89
imp 371 14691
imp 14692 89
imp 14693 89
all 14694
imp 14695 89
imp 14696 89
all 14697
imp 14698 89
= 1784 12153
imp 14700 89
all 14701
imp 14702 89
+ 12158 608
= 17 14704
imp 14705 89
all 14706
imp 14707 89
imp 14708 89
imp 14703 14709
imp 14710 89
imp 14599 12639
all 14712
imp 14713 89
imp 14711 14714
imp 14715 89
imp 14716 89
imp 371 14717
imp 14718 89
imp 14719 89
all 14720
imp 14721 89
imp 14722 89
all 14723
imp 14724 89
imp 10366 12642
imp 14726 89
imp 14727 89
imp 371 14728
imp 14729 89
imp 14730 89
all 14731
imp 14732 89
imp 14733 89
all 14734
imp 14735 89
+ 127 13115
= 525 14737
imp 14736 14738
imp 14725 14739
imp 14699 14740
= 1052 3504
imp 14742 89
all 14743
imp 14744 89
+ 3509 955
= 17 14746
imp 14747 89
all 14748
imp 14749 89
imp 14750 89
imp 14745 14751
imp 14752 89
= 7 2421
imp 14754 89
all 14755
imp 14756 89
+ 8012 1
= 14758 240
imp 14759 89
all 14760
imp 14761 89
imp 14762 400
= 402 3724
imp 14764 89
all 14765
imp 14766 89
= 408 8159
s 12702
= 169 14769
imp 14770 89
all 14771
imp 14772 89
imp 14773 449
all 14774
all 14775
s 12710
* 14777 5
s 14778
= 453 14779
imp 14780 89
all 14781
imp 14782 89
* 1 14779
+ 14784 240
= 17 14785
imp 14786 89
all 14787
imp 14788 89
imp 14789 89
imp 14783 14790
imp 14791 89
imp 14792 89
imp 14776 14793
imp 14794 89
imp 14795 89
imp 424 14796
imp 14797 89
imp 14798 89
all 14799
imp 14800 89
imp 14801 89
all 14802
imp 14803 89
imp 14804 562
imp 14805 89
imp 14806 89
imp 14768 14807
imp 14808 89
imp 14809 89
all 14810
imp 14811 89
imp 14812 89
all 14813
imp 14814 89
imp 14815 89
all 14816
imp 14817 89
imp 14818 89
all 14819
imp 14820 89
imp 14767 14821
imp 14822 89
imp 14763 14823
imp 14824 89
imp 14825 12791
imp 14826 89
imp 14827 89
all 14828
imp 14829 89
imp 14830 89
all 14831
imp 14832 89
imp 14833 668
imp 14834 89
imp 14835 89
imp 336 14836
imp 14837 89
imp 14838 89
all 14839
imp 14840 89
imp 14841 89
all 14842
imp 14843 89
imp 14757 14844
all 14845
imp 14846 89
imp 14753 14847
imp 14848 89
imp 14849 89
imp 371 14850
imp 14851 89
imp 14852 89
all 14853
imp 14854 89
imp 14855 89
all 14856
imp 14857 89
imp 14757 12810
all 14859
imp 14860 89
imp 6441 14861
imp 14862 89
imp 14863 89
imp 371 14864
imp 14865 89
imp 14866 89
all 14867
imp 14868 89
imp 14869 89
all 14870
imp 14871 89
= 7 1796
imp 14873 89
all 14874
imp 14875 89
imp 14876 12810
all 14877
imp 14878 89
imp 10448 14879
imp 14880 89
imp 14881 89
imp 371 14882
imp 14883 89
imp 14884 89
all 14885
imp 14886 89
imp 14887 89
all 14888
imp 14889 89
= 608 13889
imp 14890 14891
imp 14872 14892
imp 14858 14893
all 14894
= 7 1071
imp 14896 89
all 14897
imp 14898 89
+ 8167 1
= 14900 240
imp 14901 89
all 14902
imp 14903 89
imp 14904 400
= 402 6936
imp 14906 89
all 14907
imp 14908 89
= 408 8313
s 12938
= 169 14911
imp 14912 89
all 14913
imp 14914 89
imp 14915 449
all 14916
all 14917
s 12946
* 14919 5
s 14920
= 453 14921
imp 14922 89
all 14923
imp 14924 89
* 1 14921
+ 14926 240
= 17 14927
imp 14928 89
all 14929
imp 14930 89
imp 14931 89
imp 14925 14932
imp 14933 89
imp 14934 89
imp 14918 14935
imp 14936 89
imp 14937 89
imp 424 14938
imp 14939 89
imp 14940 89
all 14941
imp 14942 89
imp 14943 89
all 14944
imp 14945 89
imp 14946 562
imp 14947 89
imp 14948 89
imp 14910 14949
imp 14950 89
imp 14951 89
all 14952
imp 14953 89
imp 14954 89
all 14955
imp 14956 89
imp 14957 89
all 14958
imp 14959 89
imp 14960 89
all 14961
imp 14962 89
imp 14909 14963
imp 14964 89
imp 14905 14965
imp 14966 89
* 5 7622
s 14968
+ 14969 1
= 14970 435
imp 14971 89
all 14972
imp 14973 89
+ 440 14968
= 127 14975
imp 14976 89
all 14977
imp 14978 89
imp 14979 89
imp 14974 14980
imp 14981 89
imp 307 14982
imp 588 14983
all 14984
all 14985
imp 14986 625
imp 14987 89
imp 14988 89
imp 424 14989
imp 14990 89
imp 14991 89
all 14992
imp 14993 89
imp 14994 89
all 14995
imp 14996 89
imp 14997 638
imp 14998 89
imp 14999 89
imp 14967 15000
imp 15001 89
imp 15002 89
all 15003
imp 15004 89
imp 15005 89
all 15006
imp 15007 89
imp 15008 668
imp 15009 89
imp 15010 89
imp 336 15011
imp 15012 89
imp 15013 89
all 15014
imp 15015 89
imp 15016 89
all 15017
imp 15018 89
imp 14899 15019
all 15020
imp 15021 89
imp 5810 15022
imp 15023 89
imp 15024 89
imp 371 15025
imp 15026 89
imp 15027 89
all 15028
imp 15029 89
imp 15030 89
all 15031
imp 15032 89
imp 12994 15000
imp 15034 89
imp 15035 89
all 15036
imp 15037 89
imp 15038 89
all 15039
imp 15040 89
imp 15041 668
imp 15042 89
imp 15043 89
imp 336 15044
imp 15045 89
imp 15046 89
all 15047
imp 15048 89
imp 15049 89
all 15050
imp 15051 89
imp 14899 15052
all 15053
imp 15054 89
imp 6648 15055
imp 15056 89
imp 15057 89
imp 371 15058
imp 15059 89
imp 15060 89
all 15061
imp 15062 89
imp 15063 89
all 15064
imp 15065 89
= 7 721
imp 15067 89
all 15068
imp 15069 89
imp 15070 15052
all 15071
imp 15072 89
imp 10488 15073
imp 15074 89
imp 15075 89
imp 371 15076
imp 15077 89
imp 15078 89
all 15079
imp 15080 89
imp 15081 89
all 15082
imp 15083 89
imp 15084 14134
imp 15066 15085
imp 15033 15086
all 15087
all 15088
spec 15089 240 4391
spec 14895 112 15090
spec 14741 5 15091
mp 14583 15092 4391
mp 14507 15093 4391
mp 12501 15094 4391
refl 2797
law 15096
subst 14477 240 13096 15095 15097
subst 13094 13097 13090 14475 15098
subst 13092 2797 13090 15099 4391
intro 15100
mp 12538 4391 4391
intro 15102
intro 15103
mp 12540 4391 15104
intro 15105
dne 15106
mp 12538 15101 15107
intro 15108
mp 12537 4391 4391
intro 15110
intro 15111
mp 12540 4391 15112
intro 15113
dne 15114
mp 12537 15109 15115
intro 15116
mp 12541 4391 4391
intro 15118
intro 15119
mp 12543 4391 15120
intro 15121
dne 15122
mp 12541 15117 15123
intro 15124
mp 12501 4391 4391
intro 15126
intro 15127
mp 12543 4391 15128
intro 15129
dne 15130
mp 12501 15125 15131
intro 15132
mp 12544 15133 4391
mp 13091 4391 15134
intro 15135
gen 15136
mp 12546 4391 15137
intro 15138
dne 15139
mp 13088 4391 15140
intro 15141
gen 15142
mp 12549 13085 15143
intro 15144
dne 15145
intro 15146
mp 11996 4391 4391
intro 15148
intro 15149
mp 11998 4391 15150
intro 15151
dne 15152
mp 11996 15147 15153
intro 15154
mp 11995 4391 4391
intro 15156
intro 15157
mp 11998 4391 15158
intro 15159
dne 15160
mp 11995 15155 15161
intro 15162
mp 11999 4391 4391
intro 15164
intro 15165
mp 12001 4391 15166
intro 15167
dne 15168
mp 11999 15163 15169
intro 15170
mp 11898 4391 4391
intro 15172
intro 15173
mp 12001 4391 15174
intro 15175
dne 15176
mp 11898 15171 15177
intro 15178
mp 12002 15179 4391
mp 12483 4391 15180
intro 15181
gen 15182
mp 12004 4391 15183
intro 15184
dne 15185
mp 12480 4391 15186
intro 15187
gen 15188
mp 12007 12477 15189
intro 15190
dne 15191
intro 15192
mp 11514 4391 10918
intro 15194
dne 15195
mp 9665 15193 15196
intro 15197
mp 11513 4391 4391
intro 15199
intro 15200
mp 11514 4391 15201
intro 15202
dne 15203
mp 11513 15198 15204
intro 15205
mp 11515 4391 4391
intro 15207
intro 15208
mp 11517 4391 15209
intro 15210
dne 15211
mp 11515 15206 15212
intro 15213
mp 11439 4391 4391
intro 15215
intro 15216
mp 11517 4391 15217
intro 15218
dne 15219
mp 11439 15214 15220
intro 15221
mp 11518 15222 4391
mp 11884 4391 15223
intro 15224
gen 15225
mp 11520 4391 15226
intro 15227
dne 15228
mp 11881 4391 15229
intro 15230
gen 15231
mp 11523 11879 15232
intro 15233
dne 15234
intro 15235
intro 15236
intro 15237
gen 15238
gen 15239
gen 15240
intro 15241
gen 15242
mp 11077 11406 15243
gen 15244
gen 15245
mp 3859 11017 15246
intro 15247
= 1052 846
imp 15249 89
all 15250
imp 15251 89
imp 15252 400
= 847 955
imp 15254 89
all 15255
imp 15256 89
= 6428 483
imp 1098 6456
imp 15259 89
imp 15260 89
imp 15258 15261
imp 15262 89
imp 15263 89
all 15264
imp 15265 89
imp 15266 89
all 15267
imp 15268 89
imp 15269 89
all 15270
imp 15271 89
imp 15272 89
all 15273
imp 15274 89
imp 15257 15275
imp 15276 89
imp 15253 15277
imp 15278 89
imp 6504 13633
imp 15280 89
imp 15281 89
imp 15279 15282
imp 15283 89
imp 15284 89
all 15285
imp 15286 89
imp 15287 89
all 15288
imp 9840 13490
imp 15290 89
imp 15291 89
imp 9813 15292
imp 15293 89
imp 15294 89
all 15295
imp 15296 89
imp 15297 89
all 15298
* 240 127
* 525 240
= 15301 1
+ 5 112
* 15303 127
+ 17 127
* 15305 240
= 15306 1
* 112 127
* 5 127
+ 15308 15309
* 127 240
* 17 240
+ 15311 15312
= 15313 1
+ 1313 15309
+ 10392 15312
= 15316 1
* 5 13135
+ 1313 15318
* 17 960
+ 10392 15320
= 15321 1
* 955 59
+ 1313 15323
* 393 69
+ 10392 15325
= 15326 1
+ 608 15323
+ 407 15325
= 15329 13116
subst 13118 525 59 4391 13120
refl 15328
law 15332
subst 15330 59 525 15331 15333
+ 1 15325
= 15326 15335
subst 13127 608 1313 4391 13129
refl 15324
law 15338
subst 15336 1313 608 15337 15339
subst 15327 15328 13090 15334 15340
* 1 3241
+ 15342 10395
= 1 15326
+ 10395 15342
+ 15308 1
+ 1 15308
= 15346 15347
spec 15 10395 4391
spec 15348 15342 15349
+ 10395 15323
+ 15308 15325
= 15352 15346
= 15325 1
* 955 64
* 393 10394
= 15356 1
* 1 13095
* 5 13098
= 15359 59
refl 15358
law 15361
subst 15360 13095 3241 13240 15362
* 13135 5
* 960 1
* 5 13115
= 15365 15366
spec 86 1 4391
spec 85 955 15368
spec 15367 5 15369
* 8483 5
* 13104 17
* 1 17
= 15372 15373
refl 15371
law 15375
subst 15374 8483 13135 13246 15376
= 1 15372
* 13104 1
* 393 59
= 15379 15380
* 13255 1
* 902 59
= 15382 15383
all 15384
spec 86 955 4391
spec 15385 1 15386
spec 15381 5 15387
subst 15378 15371 15355 15388 15376
subst 15357 15371 15364 15377 15389
subst 15357 15364 15358 15370 15390
subst 15357 15358 15342 15363 15391
= 15325 13115
= 70 15373
spec 66 5 4391
spec 15394 1 15395
refl 15323
law 15397
subst 15393 59 64 15396 15398
subst 15354 15355 15342 15392 15399
refl 15351
law 15401
subst 15353 15323 15342 15400 15402
* 1 127
= 3680 15404
spec 66 112 4391
spec 15405 17 15406
subst 15336 1313 10395 15407 15339
subst 15327 15351 15345 15403 15408
subst 15327 15345 15343 15350 15409
subst 15344 15324 15343 15410 15339
+ 10395 15318
+ 15308 15320
= 15413 15346
= 15320 1
* 64 955
* 10394 1
* 5 70
= 15417 15418
spec 85 5 15368
spec 15419 955 15420
* 59 955
* 69 393
= 15423 13237
refl 15422
law 15425
subst 15424 59 64 15396 15426
= 1 15423
* 148 1
* 112 59
= 15429 15430
all 15431
spec 86 5 4391
spec 15432 1 15433
spec 84 955 15434
subst 15428 15422 15318 15435 15426
subst 15415 15422 15416 15427 15436
subst 15415 15416 15342 15421 15437
refl 15412
law 15439
subst 15414 15318 15342 15438 15440
+ 1 15320
= 15321 15442
refl 15319
law 15444
subst 15443 1313 10395 15407 15445
subst 15322 15412 15345 15441 15446
subst 15322 15345 15343 15350 15447
subst 15322 15343 15324 15411 15448
subst 15322 15324 13090 15341 15449
+ 10392 70
= 15316 15451
= 1784 3539
imp 15453 89
all 15454
imp 15455 89
+ 3544 608
= 17 15457
imp 15458 89
all 15459
imp 15460 89
imp 15461 89
imp 15456 15462
imp 15463 89
imp 15464 89
imp 11960 15465
imp 15466 89
imp 15467 89
imp 424 15468
imp 15469 89
imp 15470 89
all 15471
imp 15472 89
imp 15473 89
all 15474
imp 15475 89
imp 10354 4462
imp 15477 89
imp 15478 89
imp 424 15479
imp 15480 89
imp 15481 89
all 15482
imp 15483 89
imp 15484 89
all 15485
imp 15486 89
= 1 960
imp 12178 15488
imp 15487 15489
imp 10412 4605
imp 15491 89
imp 15492 89
imp 424 15493
imp 15494 89
imp 15495 89
all 15496
imp 15497 89
imp 15498 89
all 15499
imp 15500 89
= 1 2470
imp 13446 15502
imp 15501 15503
all 15504
imp 1710 6372
all 15506
all 15507
imp 15508 1767
imp 15509 89
imp 15510 89
imp 424 15511
imp 15512 89
imp 15513 89
all 15514
imp 15515 89
imp 15516 89
all 15517
imp 15518 89
imp 3445 6372
all 15520
all 15521
imp 15522 3461
imp 15523 89
imp 15524 89
imp 424 15525
imp 15526 89
imp 15527 89
all 15528
imp 15529 89
imp 15530 89
all 15531
imp 15532 89
= 1 1120
imp 15533 15534
imp 15519 15535
all 15536
all 15537
spec 3479 955 4391
spec 15538 584 15539
spec 15505 1 15540
spec 15490 127 15541
mp 9840 15542 4391
mp 15476 15543 4391
refl 15315
law 15545
subst 15452 127 13135 15544 15546
subst 15317 15319 13090 15450 15547
+ 3680 15312
= 15313 15549
= 453 3539
imp 15551 89
all 15552
imp 15553 89
+ 3544 240
= 17 15555
imp 15556 89
all 15557
imp 15558 89
imp 15559 89
imp 15554 15560
imp 15561 89
imp 15562 89
imp 11960 15563
imp 15564 89
imp 15565 89
imp 424 15566
imp 15567 89
imp 15568 89
all 15569
imp 15570 89
imp 15571 89
all 15572
imp 15573 89
= 847 12153
imp 15575 89
all 15576
imp 15577 89
+ 12158 407
= 17 15579
imp 15580 89
all 15581
imp 15582 89
imp 15583 89
imp 15578 15584
imp 15585 89
imp 15586 89
imp 12151 15587
imp 15588 89
imp 15589 89
imp 424 15590
imp 15591 89
imp 15592 89
all 15593
imp 15594 89
imp 15595 89
all 15596
imp 15597 89
imp 12178 7211
imp 15598 15599
imp 13422 6442
imp 15601 89
imp 15602 89
imp 424 15603
imp 15604 89
imp 15605 89
all 15606
imp 15607 89
imp 15608 89
all 15609
imp 15610 89
imp 13446 104
imp 15611 15612
all 15613
imp 15508 1729
imp 15615 89
imp 15616 89
imp 424 15617
imp 15618 89
imp 15619 89
all 15620
imp 15621 89
imp 15622 89
all 15623
imp 15624 89
imp 15625 104
imp 15519 15626
all 15627
all 15628
spec 3440 955 4391
spec 15629 1870 15630
spec 15614 127 15631
spec 15600 17 15632
mp 15476 15633 4391
mp 15574 15634 4391
refl 15310
law 15636
subst 15550 127 17 15635 15637
subst 15314 15315 13090 15548 15638
+ 15309 15308
= 1 15313
+ 15311 1
+ 1 15311
= 15642 15643
spec 15 15308 4391
spec 15644 15309 15645
subst 15641 15310 15640 15646 15637
* 15305 1
+ 70 3680
= 15648 15649
* 135 1
+ 1234 59
= 15651 15652
all 15653
spec 80 5 4391
spec 15654 112 15655
spec 15650 127 15656
subst 15307 15640 15310 15647 15657
subst 15307 15310 13090 15639 15658
* 1 240
= 15301 15660
imp 11902 10544
imp 11933 10551
imp 15663 89
imp 15664 89
imp 3122 15665
imp 15666 89
imp 15667 89
imp 11909 15668
imp 15669 89
imp 15670 89
all 15671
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
imp 11907 15682
imp 15683 89
imp 15662 15684
imp 15685 89
= 11090 1051
imp 15687 89
all 15688
imp 15689 89
= 240 0
imp 15690 15691
= 1052 903
imp 15693 89
all 15694
imp 15695 89
= 11908 2421
* 59 584
= 15698 17
imp 15699 89
imp 553 15700
imp 15701 89
imp 15702 89
imp 11933 15703
imp 15704 89
imp 15705 89
imp 11134 15706
imp 15707 89
imp 15708 89
imp 15697 15709
imp 15710 89
imp 15711 89
all 15712
imp 15713 89
imp 15714 89
all 15715
imp 15716 89
imp 15717 89
all 15718
imp 15719 89
imp 15720 89
all 15721
imp 15722 89
imp 15696 15723
imp 15724 89
imp 15692 15725
imp 15726 89
= 3713 394
imp 15728 89
all 15729
imp 15730 89
= 525 0
imp 15731 15732
= 395 710
imp 15734 89
all 15735
imp 15736 89
= 12095 1071
= 15422 17
imp 15739 89
imp 553 15740
imp 15741 89
imp 15742 89
imp 12120 15743
imp 15744 89
imp 15745 89
imp 3759 15746
imp 15747 89
imp 15748 89
imp 15738 15749
imp 15750 89
imp 15751 89
all 15752
imp 15753 89
imp 15754 89
all 15755
imp 15756 89
imp 15757 89
all 15758
imp 15759 89
imp 15760 89
all 15761
imp 15762 89
imp 15737 15763
imp 15764 89
imp 15733 15765
imp 15766 89
imp 10295 3348
imp 10327 3355
imp 15769 89
imp 15770 89
imp 758 15771
imp 15772 89
imp 15773 89
imp 10303 15774
imp 15775 89
imp 15776 89
all 15777
imp 15778 89
imp 15779 89
all 15780
imp 15781 89
imp 15782 89
all 15783
imp 15784 89
imp 15785 89
all 15786
imp 15787 89
imp 10301 15788
imp 15789 89
imp 15768 15790
imp 15791 89
imp 12089 191
imp 12120 1947
imp 15794 89
imp 15795 89
imp 758 15796
imp 15797 89
imp 15798 89
imp 12096 15799
imp 15800 89
imp 15801 89
all 15802
imp 15803 89
imp 15804 89
all 15805
imp 15806 89
imp 15807 89
all 15808
imp 15809 89
imp 15810 89
all 15811
imp 15812 89
imp 12094 15813
imp 15814 89
imp 15793 15815
imp 15816 89
= 525 25
imp 15817 15818
imp 15792 15819
imp 15767 15820
= 608 0
imp 13461 15822
* 59 393
= 15824 17
imp 15825 89
imp 553 15826
imp 15827 89
imp 15828 89
imp 13395 15829
imp 15830 89
imp 15831 89
imp 7888 15832
imp 15833 89
imp 15834 89
imp 13467 15835
imp 15836 89
imp 15837 89
all 15838
imp 15839 89
imp 15840 89
all 15841
imp 15842 89
imp 15843 89
all 15844
imp 15845 89
imp 15846 89
all 15847
imp 15848 89
imp 13466 15849
imp 15850 89
imp 15823 15851
imp 15852 89
imp 13364 191
imp 13395 1947
imp 15855 89
imp 15856 89
imp 4758 15857
imp 15858 89
imp 15859 89
imp 13371 15860
imp 15861 89
imp 15862 89
all 15863
imp 15864 89
imp 15865 89
all 15866
imp 15867 89
imp 15868 89
all 15869
imp 15870 89
imp 15871 89
all 15872
imp 15873 89
imp 13369 15874
imp 15875 89
imp 15854 15876
imp 15877 89
= 608 8
imp 15878 15879
imp 12526 15880
imp 15853 15881
all 15882
imp 13505 3348
imp 13536 3355
imp 15885 89
imp 15886 89
imp 8039 15887
imp 15888 89
imp 15889 89
imp 13512 15890
imp 15891 89
imp 15892 89
all 15893
imp 15894 89
imp 15895 89
all 15896
imp 15897 89
imp 15898 89
all 15899
imp 15900 89
imp 15901 89
all 15902
imp 15903 89
imp 13510 15904
imp 15905 89
imp 15884 15906
imp 15907 89
imp 13604 191
imp 13536 1947
imp 15910 89
imp 15911 89
imp 4909 15912
imp 15913 89
imp 15914 89
imp 13610 15915
imp 15916 89
imp 15917 89
all 15918
imp 15919 89
imp 15920 89
all 15921
imp 15922 89
imp 15923 89
all 15924
imp 15925 89
imp 15926 89
all 15927
imp 15928 89
imp 13609 15929
imp 15930 89
imp 15909 15931
imp 15932 89
imp 15933 1017
imp 10722 15934
imp 15908 15935
all 15936
all 15937
= 8148 238
imp 15939 89
all 15940
imp 15941 89
imp 15942 3348
= 239 1071
imp 15944 89
all 15945
imp 15946 89
= 2693 731
imp 8194 3358
imp 15949 89
imp 15950 89
imp 15948 15951
imp 15952 89
imp 15953 89
all 15954
imp 15955 89
imp 15956 89
all 15957
imp 15958 89
imp 15959 89
all 15960
imp 15961 89
imp 15962 89
all 15963
imp 15964 89
imp 15947 15965
imp 15966 89
imp 15943 15967
imp 15968 89
= 6917 127
imp 15970 89
all 15971
imp 15972 89
imp 15973 400
= 128 721
imp 15975 89
all 15976
imp 15977 89
= 2634 425
imp 6963 2662
imp 15980 89
imp 15981 89
imp 15979 15982
imp 15983 89
imp 15984 89
all 15985
imp 15986 89
imp 15987 89
all 15988
imp 15989 89
imp 15990 89
all 15991
imp 15992 89
imp 15993 89
all 15994
imp 15995 89
imp 15978 15996
imp 15997 89
imp 15974 15998
imp 15999 89
= 6917 238
imp 16001 89
all 16002
imp 16003 89
imp 16004 191
= 239 721
imp 16006 89
all 16007
imp 16008 89
= 2693 425
imp 6963 2732
imp 16011 89
imp 16012 89
imp 16010 16013
imp 16014 89
imp 16015 89
all 16016
imp 16017 89
imp 16018 89
all 16019
imp 16020 89
imp 16021 89
all 16022
imp 16023 89
imp 16024 89
all 16025
imp 16026 89
imp 16009 16027
imp 16028 89
imp 16005 16029
imp 16030 89
imp 16031 1017
imp 16000 16032
imp 15969 16033
all 16034
all 16035
all 16036
spec 3386 393 4391
spec 16037 584 16038
spec 15938 240 16039
spec 15883 5 16040
spec 15821 112 16041
mp 15727 16042 4391
mp 9813 16043 4391
mp 15686 16044 4391
refl 15300
law 16046
subst 15661 240 15303 16045 16047
subst 15302 15304 13090 15659 16048
subst 13092 15300 13090 16049 4391
intro 16050
mp 13489 4391 4391
intro 16052
intro 16053
mp 15290 4391 16054
intro 16055
dne 16056
mp 13489 16051 16057
intro 16058
mp 9840 4391 4391
intro 16060
intro 16061
mp 15290 4391 16062
intro 16063
dne 16064
mp 9840 16059 16065
intro 16066
mp 15291 4391 4391
intro 16068
intro 16069
mp 15293 4391 16070
intro 16071
dne 16072
mp 15291 16067 16073
intro 16074
mp 9813 4391 4391
intro 16076
intro 16077
mp 15293 4391 16078
intro 16079
dne 16080
mp 9813 16075 16081
intro 16082
mp 15294 16083 4391
mp 13091 4391 16084
intro 16085
gen 16086
mp 15296 4391 16087
intro 16088
dne 16089
mp 13088 4391 16090
intro 16091
gen 16092
mp 15299 4391 16093
intro 16094
dne 16095
intro 16096
mp 13632 4391 4391
intro 16098
intro 16099
mp 15280 4391 16100
intro 16101
dne 16102
mp 13632 16097 16103
intro 16104
mp 6504 4391 4391
intro 16106
intro 16107
mp 15280 4391 16108
intro 16109
dne 16110
mp 6504 16105 16111
intro 16112
mp 15281 4391 4391
intro 16114
intro 16115
mp 15283 4391 16116
intro 16117
dne 16118
mp 15281 16113 16119
intro 16120
mp 15279 4391 4391
intro 16122
intro 16123
mp 15283 4391 16124
intro 16125
dne 16126
mp 15279 16121 16127
intro 16128
mp 15284 16129 4391
mp 12483 4391 16130
intro 16131
gen 16132
mp 15286 4391 16133
intro 16134
dne 16135
mp 12480 4391 16136
intro 16137
gen 16138
mp 15289 4391 16139
intro 16140
dne 16141
intro 16142
mp 3625 4391 10822
intro 16144
dne 16145
mp 3623 16143 16146
intro 16147
mp 3622 4391 4391
intro 16149
intro 16150
mp 3625 4391 16151
intro 16152
dne 16153
mp 3622 16148 16154
intro 16155
mp 3626 4391 4391
intro 16157
intro 16158
mp 3628 4391 16159
intro 16160
dne 16161
mp 3626 16156 16162
intro 16163
mp 3588 4391 4391
intro 16165
intro 16166
mp 3628 4391 16167
intro 16168
dne 16169
mp 3588 16164 16170
intro 16171
mp 3629 16172 4391
mp 11884 4391 16173
intro 16174
gen 16175
mp 3631 4391 16176
intro 16177
dne 16178
mp 11881 4391 16179
intro 16180
gen 16181
mp 3634 4391 16182
intro 16183
dne 16184
intro 16185
intro 16186
intro 16187
gen 16188
gen 16189
gen 16190
gen 16191
gen 16192
gen 16193
mp 3691 15248 16194
intro 16195
* 127 525
s 16197
+ 16198 1
= 16199 3285
imp 16200 89
all 16201
imp 16202 89
+ 3290 16197
= 17 16204
imp 16205 89
all 16206
imp 16207 89
imp 16208 89
imp 16203 16209
imp 16210 89
imp 16211 89
imp 3448 16212
imp 16213 89
imp 16214 89
imp 424 16215
imp 16216 89
imp 16217 89
all 16218
imp 16219 89
imp 16220 89
all 16221
imp 16222 89
imp 6329 3952
all 16224
all 16225
imp 3825 89
imp 16226 16227
imp 16228 89
imp 16229 89
imp 424 16230
imp 16231 89
imp 16232 89
all 16233
imp 16234 89
imp 16235 89
all 16236
imp 16237 89
imp 9269 89
imp 16226 16239
imp 16240 89
imp 16241 89
imp 424 16242
imp 16243 89
imp 16244 89
all 16245
imp 16246 89
imp 16247 89
all 16248
imp 16249 89
imp 16250 104
imp 16238 16251
imp 7079 3256
all 16253
all 16254
= 239 4263
imp 16256 89
all 16257
imp 16258 89
+ 4268 127
= 17 16260
imp 16261 89
all 16262
imp 16263 89
imp 16264 89
imp 16259 16265
imp 16266 89
imp 16267 89
imp 16255 16268
imp 16269 89
imp 16270 89
imp 424 16271
imp 16272 89
imp 16273 89
all 16274
imp 16275 89
imp 16276 89
all 16277
imp 16278 89
imp 4276 89
imp 16255 16280
imp 16281 89
imp 16282 89
imp 424 16283
imp 16284 89
imp 16285 89
all 16286
imp 16287 89
imp 16288 89
all 16289
imp 16290 89
imp 16291 104
imp 16279 16292
all 16293
imp 1710 975
all 16295
all 16296
imp 16297 1767
imp 16298 89
imp 16299 89
imp 424 16300
imp 16301 89
imp 16302 89
all 16303
imp 16304 89
imp 16305 89
all 16306
imp 16307 89
imp 16297 1729
imp 16309 89
imp 16310 89
imp 424 16311
imp 16312 89
imp 16313 89
all 16314
imp 16315 89
imp 16316 89
all 16317
imp 16318 89
imp 16319 104
imp 16308 16320
all 16321
all 16322
spec 3440 112 4391
spec 16323 168 16324
spec 16294 1 16325
spec 16252 3473 16326
mp 3472 16327 4391
* 112 608
s 16329
+ 16330 1
= 16331 3694
imp 16332 89
all 16333
imp 16334 89
+ 3699 16329
= 17 16336
imp 16337 89
all 16338
imp 16339 89
imp 16340 89
imp 16335 16341
imp 16342 89
imp 16343 89
imp 16226 16344
imp 16345 89
imp 16346 89
imp 424 16347
imp 16348 89
imp 16349 89
all 16350
imp 16351 89
imp 16352 89
all 16353
imp 16354 89
imp 3966 16355
imp 1551 3256
all 16357
all 16358
imp 16359 1627
imp 16360 89
imp 16361 89
imp 424 16362
imp 16363 89
imp 16364 89
all 16365
imp 16366 89
imp 16367 89
all 16368
imp 16369 89
imp 1642 3256
all 16371
all 16372
* 112 407
s 16374
+ 16375 1
= 16376 375
imp 16377 89
all 16378
imp 16379 89
+ 380 16374
= 17 16381
imp 16382 89
all 16383
imp 16384 89
imp 16385 89
imp 16380 16386
imp 16387 89
imp 16388 89
imp 16373 16389
imp 16390 89
imp 16391 89
imp 424 16392
imp 16393 89
imp 16394 89
all 16395
imp 16396 89
imp 16397 89
all 16398
imp 16399 89
imp 16370 16400
all 16401
spec 3065 112 4391
spec 16402 17 16403
spec 16356 5 16404
mp 3435 16405 4391
mp 16223 16328 16406
intro 16407
intro 16408
gen 16409
gen 16410
gen 16411
gen 16412
mp 3480 16196 16413
intro 16414
imp 3448 6202
imp 16416 89
imp 16417 89
imp 424 16418
imp 16419 89
imp 16420 89
all 16421
imp 16422 89
imp 16423 89
all 16424
imp 16425 89
imp 3472 104
imp 16426 16427
all 16428
all 16429
imp 3439 16430
all 16431
imp 1197 3018
all 16433
all 16434
imp 16435 2156
imp 16436 89
imp 16437 89
imp 424 16438
imp 16439 89
imp 16440 89
all 16441
imp 16442 89
imp 16443 89
all 16444
imp 16445 89
imp 16435 1680
imp 16447 89
imp 16448 89
imp 424 16449
imp 16450 89
imp 16451 89
all 16452
imp 16453 89
imp 16454 89
all 16455
imp 16456 89
imp 16457 104
imp 16446 16458
all 16459
all 16460
ind 3439
imp 2319 1692
spec 2230 17 4391
spec 16463 1 16464
mp 16457 16465 4391
subst 5448 1 51 16466 5523
spec 16463 5 16464
mp 16446 16468 4391
subst 7495 51 1 16467 16469
intro 16470
intro 16471
gen 16472
gen 16473
mp 16461 16462 16474
= 17 15404
imp 16476 89
imp 3966 16477
imp 16478 89
imp 16479 89
all 16480
= 5 15660
imp 16482 89
imp 3270 16483
imp 16484 89
imp 16485 89
all 16486
imp 16487 89
imp 16250 16488
imp 16373 1695
imp 16490 89
imp 16491 89
imp 424 16492
imp 16493 89
imp 16494 89
all 16495
imp 16496 89
imp 16497 89
all 16498
imp 16499 89
* 1 525
= 5 16501
imp 16502 89
imp 16319 16503
imp 16504 89
imp 16505 89
all 16506
imp 16507 89
imp 16500 16508
all 16509
spec 3423 112 4391
spec 16510 17 16511
spec 16489 5 16512
mp 16426 16513 4391
= 17 15660
imp 16515 89
imp 3270 16516
imp 16517 89
imp 16518 89
all 16519
imp 1005 16503
imp 16521 89
imp 16522 89
all 16523
imp 16524 89
imp 16291 16525
imp 1642 975
all 16527
all 16528
imp 16529 1695
imp 16530 89
imp 16531 89
imp 424 16532
imp 16533 89
imp 16534 89
all 16535
imp 16536 89
imp 16537 89
all 16538
imp 16539 89
= 5 7288
imp 16541 89
imp 5511 16542
imp 16543 89
imp 16544 89
all 16545
imp 16546 89
imp 16540 16547
all 16548
spec 3423 127 4391
spec 16549 112 16550
spec 16526 5 16551
mp 16238 16552 4391
* 17 525
= 16554 1
mp 16515 4391 4391
intro 16556
intro 16557
mp 16517 4391 16558
intro 16559
dne 16560
subst 10279 17 15660 16561 10909
= 16554 16501
imp 3259 2578
imp 16564 89
imp 16565 89
imp 424 16566
imp 16567 89
imp 16568 89
all 16569
imp 16570 89
imp 16571 89
all 16572
imp 16573 89
imp 978 2554
imp 16575 89
imp 16576 89
imp 424 16577
imp 16578 89
imp 16579 89
all 16580
imp 16581 89
imp 16582 89
all 16583
imp 16584 89
imp 1005 7495
imp 16585 16586
imp 9223 2034
imp 16588 89
imp 16589 89
imp 424 16590
imp 16591 89
imp 16592 89
all 16593
imp 16594 89
imp 16595 89
all 16596
imp 16597 89
imp 9234 104
imp 16598 16599
all 16600
spec 16601 5 4391
spec 16587 1 16602
= 112 2372
imp 16604 89
imp 16574 16605
mp 16574 4391 4391
intro 16607
intro 16608
mp 16606 4391 16609
intro 16610
dne 16611
mp 16574 16603 16612
mp 3270 4391 4391
intro 16614
intro 16615
mp 16517 4391 16616
intro 16617
dne 16618
mp 3270 16613 16619
refl 2372
law 16621
subst 16563 5 1 16620 16622
subst 16555 15660 17 16562 16623
mp 16604 4391 4391
intro 16625
intro 16626
mp 16606 4391 16627
intro 16628
dne 16629
subst 5412 2372 17 16624 16630
mp 5411 4391 16631
intro 16632
gen 16633
mp 16520 16553 16634
intro 16635
dne 16636
mp 37 4391 16637
intro 16638
gen 16639
mp 16481 16514 16640
intro 16641
dne 16642
intro 16643
intro 16644
gen 16645
gen 16646
intro 16647
gen 16648
mp 16432 16475 16649
gen 16650
mp 3441 16415 16651
intro 16652
imp 16481 89
= 112 15660
imp 16655 89
imp 3270 16656
imp 16657 89
imp 16658 89
all 16659
imp 16660 89
* 241 17
s 16662
= 7 16663
imp 16664 89
all 16665
imp 16666 89
* 1 16663
+ 16668 5
= 112 16669
imp 16670 89
all 16671
imp 16672 89
imp 16673 89
imp 16667 16674
imp 16675 89
imp 16676 89
all 16677
= 240 300
imp 16679 89
all 16680
imp 16681 89
imp 16682 89
imp 298 16683
imp 16684 89
imp 16685 89
all 16686
imp 16687 89
all 16688
spec 1300 5 4391
spec 16689 1 16690
spec 1298 112 16691
= 127 16501
imp 16693 89
imp 1005 16694
imp 16695 89
imp 16696 89
all 16697
imp 16698 89
spec 16697 1 4391
= 127 417
imp 16701 89
all 16702
imp 16703 89
imp 16704 89
imp 416 16705
imp 16706 89
= 525 300
imp 16708 89
all 16709
imp 16710 89
imp 16711 89
imp 298 16712
imp 16713 89
= 525 3944
imp 16715 89
all 16716
imp 16717 89
imp 16718 89
imp 3943 16719
imp 16720 89
imp 16714 16721
imp 521 16722
all 16723
all 16724
= 169 528
imp 16726 89
all 16727
imp 16728 89
+ 533 17
= 127 16730
imp 16731 89
all 16732
imp 16733 89
imp 16734 89
imp 16729 16735
imp 16736 89
imp 16737 89
imp 16725 16738
imp 16739 89
imp 16740 89
imp 16707 16741
imp 16742 89
imp 16743 89
all 16744
imp 16745 89
spec 3268 17 4391
* 51 17
s 16748
= 412 16749
imp 16750 89
all 16751
imp 16752 89
* 1 16749
+ 16754 51
= 112 16755
imp 16756 89
all 16757
imp 16758 89
imp 16759 89
imp 16753 16760
imp 16761 89
* 433 127
s 16763
= 2292 16764
imp 16765 89
all 16766
imp 16767 89
* 1 16764
+ 16769 2290
= 240 16770
imp 16771 89
all 16772
imp 16773 89
imp 16774 89
imp 16768 16775
imp 16776 89
imp 1613 16777
imp 1710 16778
all 16779
all 16780
imp 16781 16677
imp 16782 89
imp 16783 89
imp 16762 16784
imp 16785 89
spec 16744 5 4391
mp 16762 4391 4391
= 372 846
imp 16789 89
all 16790
imp 16791 89
= 7 1344
imp 16793 89
all 16794
imp 16795 89
* 1 1344
+ 16797 5
= 525 16798
imp 16799 89
all 16800
imp 16801 89
imp 16802 89
imp 16796 16803
imp 16804 89
* 652 240
s 16806
= 3939 16807
imp 16808 89
all 16809
imp 16810 89
* 1 16807
+ 16812 3937
= 525 16813
imp 16814 89
all 16815
imp 16816 89
imp 16817 89
imp 16811 16818
imp 16819 89
imp 16805 16820
imp 16792 16821
* 433 525
s 16823
= 3243 16824
imp 16825 89
all 16826
imp 16827 89
* 1 16824
+ 16829 3241
= 608 16830
imp 16831 89
all 16832
imp 16833 89
imp 16834 89
imp 16828 16835
imp 16836 89
imp 1471 16837
imp 7079 16838
all 16839
spec 16840 5 4391
spec 16822 1 16841
= 4443 609
imp 16843 89
all 16844
imp 16845 89
= 372 407
imp 16847 89
all 16848
imp 16849 89
= 4586 5
imp 16851 89
all 16852
imp 16853 89
= 372 5
imp 16855 89
all 16856
imp 16857 89
imp 16854 16858
imp 16850 16859
= 239 5
imp 16861 89
all 16862
imp 16863 89
imp 108 16864
imp 3881 16865
all 16866
spec 125 6 4391
spec 16867 525 16868
spec 16860 526 16869
mp 1710 16870 4391
spec 102 525 4391
mp 16846 16871 16872
mp 3445 16842 16873
mp 1613 16874 4391
intro 16875
intro 16876
gen 16877
gen 16878
mp 16781 4391 16879
mp 16676 16880 4391
intro 16881
mp 16783 16788 16882
intro 16883
mp 16786 16787 16884
intro 16885
mp 16746 16747 16886
intro 16887
mp 3270 4391 16888
* 2754 17
s 16890
= 2201 16891
imp 16892 89
all 16893
imp 16894 89
* 1 16891
+ 16896 2199
= 112 16897
imp 16898 89
all 16899
imp 16900 89
imp 16901 89
imp 16895 16902
imp 16903 89
= 239 16891
imp 16905 89
all 16906
imp 16907 89
+ 16896 127
= 112 16909
imp 16910 89
all 16911
imp 16912 89
imp 16913 89
imp 16908 16914
imp 16915 89
* 3692 112
s 16917
= 453 16918
imp 16919 89
all 16920
imp 16921 89
* 1 16918
+ 16923 240
= 127 16924
imp 16925 89
all 16926
imp 16927 89
imp 16928 89
imp 16922 16929
imp 16930 89
= 7 16918
imp 16932 89
all 16933
imp 16934 89
+ 16923 5
= 127 16936
imp 16937 89
all 16938
imp 16939 89
imp 16940 89
imp 16935 16941
imp 16942 89
imp 16943 5412
imp 16931 16944
* 4261 127
s 16946
= 169 16947
imp 16948 89
all 16949
imp 16950 89
* 1 16947
+ 16952 17
= 240 16953
imp 16954 89
all 16955
imp 16956 89
imp 16957 89
imp 16951 16958
imp 16959 89
= 7 16947
imp 16961 89
all 16962
imp 16963 89
+ 16952 5
= 240 16965
imp 16966 89
all 16967
imp 16968 89
imp 16969 89
imp 16964 16970
imp 16971 89
imp 16972 104
imp 16960 16973
all 16974
= 169 1344
imp 16976 89
all 16977
imp 16978 89
+ 16797 17
= 525 16980
imp 16981 89
all 16982
imp 16983 89
imp 16984 89
imp 16979 16985
imp 16986 89
imp 16805 104
imp 16987 16988
all 16989
all 16990
= 608 329
imp 16992 89
all 16993
imp 16994 89
imp 16995 89
imp 327 16996
imp 16997 89
= 608 341
imp 16999 89
all 17000
imp 17001 89
imp 17002 89
imp 340 17003
imp 17004 89
imp 17005 104
imp 16998 17006
all 17007
all 17008
all 17009
spec 354 17 4391
spec 17010 5 17011
spec 16991 238 17012
spec 16975 112 17013
spec 16945 15660 17014
mp 16916 17015 4391
= 453 241
imp 17017 89
all 17018
imp 17019 89
* 526 112
s 17021
= 7 17022
imp 17023 89
all 17024
imp 17025 89
* 1 17022
+ 17027 5
= 127 17028
imp 17029 89
all 17030
imp 17031 89
imp 17032 89
imp 17026 17033
imp 17034 89
= 3005 16918
imp 17036 89
all 17037
imp 17038 89
+ 16923 3003
= 127 17040
imp 17041 89
all 17042
imp 17043 89
imp 17044 89
imp 17039 17045
imp 17046 89
imp 17035 17047
imp 7309 17048
imp 3445 16778
all 17050
spec 17051 127 4391
spec 17049 1 17052
spec 92 238 4391
mp 17020 17053 17054
mp 16676 17055 4391
mp 16904 17016 17056
mp 16655 16889 17057
intro 17058
mp 16658 16700 17059
intro 17060
mp 16699 4391 17061
intro 17062
gen 17063
mp 16678 16692 17064
intro 17065
dne 17066
intro 17067
mp 388 4391 4391
intro 17069
intro 17070
mp 3388 4391 17071
intro 17072
dne 17073
mp 388 17068 17074
intro 17075
mp 3035 4391 4391
intro 17077
intro 17078
mp 3388 4391 17079
intro 17080
dne 17081
mp 3035 17076 17082
intro 17083
mp 3389 4391 4391
intro 17085
intro 17086
mp 3391 4391 17087
intro 17088
dne 17089
mp 3389 17084 17090
intro 17091
mp 424 4391 4391
intro 17093
intro 17094
mp 3391 4391 17095
intro 17096
dne 17097
mp 424 17092 17098
intro 17099
mp 3392 17100 4391
mp 16661 4391 17101
intro 17102
gen 17103
mp 3394 4391 17104
intro 17105
dne 17106
mp 16654 4391 17107
intro 17108
gen 17109
mp 3397 4391 17110
intro 17111
dne 17112
intro 17113
gen 17114
gen 17115
gen 17116
mp 3424 16653 17117
intro 17118
+ 3692 1
= 17120 241
imp 17121 89
all 17122
imp 17123 89
imp 17124 10544
= 453 526
imp 17126 89
all 17127
imp 17128 89
+ 846 112
= 17130 1870
imp 3536 15563
imp 17132 89
imp 17133 89
imp 424 17134
imp 17135 89
imp 17136 89
all 17137
imp 17138 89
imp 17139 89
all 17140
imp 17141 89
imp 12071 89
imp 2768 17143
imp 17144 89
imp 17145 89
imp 424 17146
imp 17147 89
imp 17148 89
all 17149
imp 17150 89
imp 17151 89
all 17152
imp 17153 89
imp 17154 10551
imp 17155 89
imp 17156 89
imp 17142 17157
imp 17158 89
imp 17159 89
imp 17131 17160
imp 17161 89
imp 17162 89
all 17163
imp 17164 89
imp 17165 89
all 17166
imp 17167 89
imp 17168 89
all 17169
imp 17170 89
imp 17171 89
all 17172
imp 17173 89
imp 17129 17174
imp 17175 89
imp 17125 17176
imp 17177 89
imp 17124 191
imp 17154 1947
imp 17180 89
imp 17181 89
imp 17142 17182
imp 17183 89
imp 17184 89
imp 17131 17185
imp 17186 89
imp 17187 89
all 17188
imp 17189 89
imp 17190 89
all 17191
imp 17192 89
imp 17193 89
all 17194
imp 17195 89
imp 17196 89
all 17197
imp 17198 89
imp 17129 17199
imp 17200 89
imp 17179 17201
imp 17202 89
imp 17203 7298
imp 17178 17204
+ 4261 1
= 17206 526
imp 17207 89
all 17208
imp 17209 89
imp 17210 400
= 3488 609
imp 17212 89
all 17213
imp 17214 89
= 3493 1051
imp 12148 449
all 17217
all 17218
= 453 12153
imp 17220 89
all 17221
imp 17222 89
+ 12158 240
= 17 17224
imp 17225 89
all 17226
imp 17227 89
imp 17228 89
imp 17223 17229
imp 17230 89
imp 17231 89
imp 17219 17232
imp 17233 89
imp 17234 89
imp 424 17235
imp 17236 89
imp 17237 89
all 17238
imp 17239 89
imp 17240 89
all 17241
imp 17242 89
imp 17243 3567
imp 17244 89
imp 17245 89
imp 17216 17246
imp 17247 89
imp 17248 89
all 17249
imp 17250 89
imp 17251 89
all 17252
imp 17253 89
imp 17254 89
all 17255
imp 17256 89
imp 17257 89
all 17258
imp 17259 89
imp 17215 17260
imp 17261 89
imp 17211 17262
imp 17263 89
imp 17210 191
imp 3564 1947
imp 17266 89
imp 17267 89
imp 17243 17268
imp 17269 89
imp 17270 89
imp 17216 17271
imp 17272 89
imp 17273 89
all 17274
imp 17275 89
imp 17276 89
all 17277
imp 17278 89
imp 17279 89
all 17280
imp 17281 89
imp 17282 89
all 17283
imp 17284 89
imp 17215 17285
imp 17286 89
imp 17265 17287
imp 17288 89
imp 17289 104
imp 17264 17290
all 17291
= 3482 112
imp 17293 89
all 17294
imp 17295 89
imp 17296 400
= 113 846
imp 17298 89
all 17299
imp 17300 89
= 1986 394
imp 3529 2048
imp 17303 89
imp 17304 89
imp 17302 17305
imp 17306 89
imp 17307 89
all 17308
imp 17309 89
imp 17310 89
all 17311
imp 17312 89
imp 17313 89
all 17314
imp 17315 89
imp 17316 89
all 17317
imp 17318 89
imp 17301 17319
imp 17320 89
imp 17297 17321
imp 17322 89
imp 17296 191
imp 3529 2073
imp 17325 89
imp 17326 89
imp 17302 17327
imp 17328 89
imp 17329 89
all 17330
imp 17331 89
imp 17332 89
all 17333
imp 17334 89
imp 17335 89
all 17336
imp 17337 89
imp 17338 89
all 17339
imp 17340 89
imp 17301 17341
imp 17342 89
imp 17324 17343
imp 17344 89
imp 17345 104
imp 17323 17346
all 17347
all 17348
spec 2099 238 4391
spec 17349 261 17350
spec 17292 17 17351
spec 17205 8 17352
mp 3379 17353 4391
= 3488 240
imp 17355 89
all 17356
imp 17357 89
imp 17358 3348
= 402 525
imp 17360 89
all 17361
imp 17362 89
= 408 584
imp 517 3355
imp 17365 89
imp 17366 89
imp 3915 17367
imp 17368 89
imp 17369 89
imp 17364 17370
imp 17371 89
imp 17372 89
all 17373
imp 17374 89
imp 17375 89
all 17376
imp 17377 89
imp 17378 89
all 17379
imp 17380 89
imp 17381 89
all 17382
imp 17383 89
imp 17363 17384
imp 17385 89
imp 17359 17386
imp 17387 89
= 3488 241
imp 17389 89
all 17390
imp 17391 89
imp 17392 191
= 453 525
imp 17394 89
all 17395
imp 17396 89
= 17130 584
imp 3915 17182
imp 17399 89
imp 17400 89
imp 17398 17401
imp 17402 89
imp 17403 89
all 17404
imp 17405 89
imp 17406 89
all 17407
imp 17408 89
imp 17409 89
all 17410
imp 17411 89
imp 17412 89
all 17413
imp 17414 89
imp 17397 17415
imp 17416 89
imp 17393 17417
imp 17418 89
= 25 0
imp 17124 17420
+ 525 127
* 59 17422
= 17423 17
imp 17424 89
imp 553 17425
imp 17426 89
imp 17427 89
imp 17154 17428
imp 17429 89
imp 17430 89
imp 17142 17431
imp 17432 89
imp 17433 89
imp 17131 17434
imp 17435 89
imp 17436 89
all 17437
imp 17438 89
imp 17439 89
all 17440
imp 17441 89
imp 17442 89
all 17443
imp 17444 89
imp 17445 89
all 17446
imp 17447 89
imp 17129 17448
imp 17449 89
imp 17421 17450
imp 17451 89
imp 17419 17452
imp 17388 17453
imp 1788 400
imp 1830 933
imp 17456 89
imp 17457 89
imp 1795 17458
imp 17459 89
imp 17460 89
all 17461
imp 17462 89
imp 17463 89
all 17464
imp 17465 89
imp 17466 89
all 17467
imp 17468 89
imp 17469 89
all 17470
imp 17471 89
imp 1794 17472
imp 17473 89
imp 17455 17474
imp 17475 89
= 1784 526
imp 17477 89
all 17478
imp 17479 89
imp 17480 191
= 3488 608
imp 17482 89
all 17483
imp 17484 89
= 3493 955
imp 1830 17268
imp 17487 89
imp 17488 89
imp 17486 17489
imp 17490 89
imp 17491 89
all 17492
imp 17493 89
imp 17494 89
all 17495
imp 17496 89
imp 17497 89
all 17498
imp 17499 89
imp 17500 89
all 17501
imp 17502 89
imp 17485 17503
imp 17504 89
imp 17481 17505
imp 17506 89
imp 17210 216
imp 3564 2803
imp 17509 89
imp 17510 89
imp 17243 17511
imp 17512 89
imp 17513 89
imp 17216 17514
imp 17515 89
imp 17516 89
all 17517
imp 17518 89
imp 17519 89
all 17520
imp 17521 89
imp 17522 89
all 17523
imp 17524 89
imp 17525 89
all 17526
imp 17527 89
imp 17215 17528
imp 17529 89
imp 17508 17530
imp 17531 89
imp 17507 17532
imp 17476 17533
all 17534
= 847 112
imp 17536 89
all 17537
imp 17538 89
imp 17539 400
= 113 407
imp 17541 89
all 17542
imp 17543 89
= 1986 393
imp 894 2048
imp 17546 89
imp 17547 89
imp 17545 17548
imp 17549 89
imp 17550 89
all 17551
imp 17552 89
imp 17553 89
all 17554
imp 17555 89
imp 17556 89
all 17557
imp 17558 89
imp 17559 89
all 17560
imp 17561 89
imp 17544 17562
imp 17563 89
imp 17540 17564
imp 17565 89
= 847 261
imp 17567 89
all 17568
imp 17569 89
imp 17570 191
= 2872 393
imp 894 2911
imp 17573 89
imp 17574 89
imp 17572 17575
imp 17576 89
imp 17577 89
all 17578
imp 17579 89
imp 17580 89
all 17581
imp 17582 89
imp 17583 89
all 17584
imp 17585 89
imp 17586 89
all 17587
imp 17588 89
imp 16850 17589
imp 17590 89
imp 17571 17591
imp 17592 89
= 3482 261
imp 17594 89
all 17595
imp 17596 89
imp 17597 216
= 2872 394
imp 3529 2970
imp 17600 89
imp 17601 89
imp 17599 17602
imp 17603 89
imp 17604 89
all 17605
imp 17606 89
imp 17607 89
all 17608
imp 17609 89
imp 17610 89
all 17611
imp 17612 89
imp 17613 89
all 17614
imp 17615 89
imp 16792 17616
imp 17617 89
imp 17598 17618
imp 17619 89
imp 17593 17620
imp 17566 17621
all 17622
all 17623
spec 2996 127 4391
spec 17624 112 17625
spec 17535 5 17626
spec 17454 1 17627
mp 2683 17628 4391
mp 2753 17629 4391
mp 2827 17354 17630
intro 17631
intro 17632
intro 17633
gen 17634
gen 17635
gen 17636
gen 17637
gen 17638
mp 3387 17119 17639
intro 17640
imp 693 89
all 17642
imp 17643 89
imp 3344 17644
all 17645
imp 1185 89
all 17647
imp 17648 89
ind 3344
spec 17647 0 4391
imp 1119 2502
imp 17652 89
imp 17653 89
all 17654
imp 17655 89
imp 17656 89
all 17657
imp 17658 89
imp 17659 668
imp 17660 89
imp 17661 89
imp 336 17662
imp 17663 89
imp 17664 89
all 17665
imp 17666 89
imp 17667 89
all 17668
imp 17669 89
imp 1050 17670
all 17671
imp 17672 89
imp 371 17673
imp 17674 89
imp 17675 89
imp 371 17676
imp 17677 89
imp 17678 89
all 17679
imp 17680 89
imp 17681 89
all 17682
imp 17683 89
spec 2536 5 4391
spec 17684 1 17685
mp 2535 17651 17686
intro 17687
mp 17649 17650 17688
imp 9076 89
all 17690
imp 17691 89
imp 3281 89
all 17693
imp 5740 89
all 17695
= 3488 17
imp 17697 89
all 17698
imp 17699 89
imp 17700 191
= 25 525
imp 17702 89
all 17703
imp 17704 89
= 1861 584
imp 3915 1950
imp 17707 89
imp 17708 89
imp 17706 17709
imp 17710 89
imp 17711 89
all 17712
imp 17713 89
imp 17714 89
all 17715
imp 17716 89
imp 17717 89
all 17718
imp 17719 89
imp 17720 89
all 17721
imp 17722 89
imp 17705 17723
imp 17724 89
imp 17701 17725
imp 17726 89
imp 17727 89
all 17728
imp 17729 89
spec 3001 112 4391
spec 17730 5 17731
imp 1016 89
all 17733
imp 17734 89
imp 3966 89
all 17736
imp 16370 89
all 17738
imp 17739 89
spec 3070 112 4391
spec 17740 17 17741
imp 9245 89
all 17743
imp 17744 89
imp 1005 5154
imp 17746 89
imp 17747 89
imp 954 17748
imp 17749 89
imp 17750 89
all 17751
imp 17752 89
imp 17753 89
all 17754
imp 17755 89
spec 17743 59 4391
imp 3213 3348
imp 1830 17367
imp 17759 89
imp 17760 89
imp 3219 17761
imp 17762 89
imp 17763 89
all 17764
imp 17765 89
imp 17766 89
all 17767
imp 17768 89
imp 17769 89
all 17770
imp 17771 89
imp 17772 89
all 17773
imp 17774 89
imp 3218 17775
imp 17776 89
imp 17758 17777
imp 17778 89
imp 3270 5193
imp 17780 89
imp 17781 89
imp 17779 17782
imp 17783 89
imp 17784 89
all 17785
imp 17786 89
spec 17754 5 4391
imp 3966 5204
imp 17789 89
imp 17790 89
imp 3936 17791
imp 17792 89
spec 17785 1 4391
mp 5203 9010 5214
intro 17795
mp 17790 9026 17796
intro 17797
mp 17793 17794 17798
intro 17799
mp 17787 17788 17800
intro 17801
mp 17756 17757 17802
intro 17803
mp 17745 4391 17804
intro 17805
gen 17806
mp 17737 17742 17807
intro 17808
dne 17809
mp 17735 4391 17810
intro 17811
gen 17812
mp 17696 17732 17813
intro 17814
dne 17815
imp 9280 89
all 17817
imp 17818 89
spec 17817 8 4391
= 453 528
imp 17821 89
all 17822
imp 17823 89
+ 533 240
= 17 17825
imp 17826 89
all 17827
imp 17828 89
imp 17829 89
imp 17824 17830
imp 17831 89
imp 17832 834
imp 17833 89
imp 17834 89
imp 371 17835
imp 17836 89
imp 17837 89
all 17838
imp 17839 89
imp 17840 89
all 17841
imp 17842 89
= 4537 3694
imp 17844 89
all 17845
imp 17846 89
+ 3699 1861
= 17 17848
imp 17849 89
all 17850
imp 17851 89
imp 17852 89
imp 17847 17853
imp 17854 89
imp 17855 3828
imp 17856 89
imp 17857 89
imp 371 17858
imp 17859 89
imp 17860 89
all 17861
imp 17862 89
imp 17863 89
all 17864
imp 17865 89
imp 1016 17866
imp 17843 17867
= 3283 4263
imp 17869 89
all 17870
imp 17871 89
+ 4268 2540
= 17 17873
imp 17874 89
all 17875
imp 17876 89
imp 17877 89
imp 17872 17878
imp 17879 89
imp 17880 9691
imp 17881 89
imp 17882 89
imp 371 17883
imp 17884 89
imp 17885 89
all 17886
imp 17887 89
imp 17888 89
all 17889
imp 17890 89
imp 9245 17891
imp 9189 17892
all 17893
imp 3075 9299
all 17895
imp 17896 89
imp 1766 17897
imp 17898 89
imp 17899 89
imp 371 17900
imp 17901 89
imp 17902 89
all 17903
imp 17904 89
imp 17905 89
all 17906
imp 17907 89
imp 3302 9299
all 17909
imp 17910 89
imp 3298 17911
imp 17912 89
imp 17913 89
imp 371 17914
imp 17915 89
imp 17916 89
all 17917
imp 17918 89
imp 17919 89
all 17920
imp 17921 89
imp 1160 17922
imp 17908 17923
all 17924
all 17925
imp 6984 3176
imp 17927 89
imp 17928 89
all 17929
imp 17930 89
imp 17931 89
all 17932
imp 17933 89
imp 17934 668
imp 17935 89
imp 17936 89
imp 336 17937
imp 17938 89
imp 17939 89
all 17940
imp 17941 89
imp 17942 89
all 17943
imp 17944 89
imp 3075 17945
all 17946
imp 17947 89
imp 1766 17948
imp 17949 89
imp 17950 89
imp 371 17951
imp 17952 89
imp 17953 89
all 17954
imp 17955 89
imp 17956 89
all 17957
imp 17958 89
imp 583 3273
imp 17960 89
imp 17961 89
all 17962
imp 17963 89
imp 17964 89
all 17965
imp 17966 89
imp 3302 17945
all 17968
imp 17969 89
imp 3298 17970
imp 17971 89
imp 17972 89
imp 371 17973
imp 17974 89
imp 17975 89
all 17976
imp 17977 89
imp 17978 89
all 17979
imp 17980 89
imp 17967 17981
imp 17959 17982
all 17983
all 17984
all 17985
spec 3322 127 4391
spec 17986 112 17987
spec 17926 17 17988
spec 17894 5 17989
spec 17868 1 17990
mp 3209 17991 4391
mp 3281 17992 4391
mp 3316 17820 17993
intro 17994
mp 17819 4391 17995
intro 17996
gen 17997
mp 17694 17816 17998
intro 17999
dne 18000
mp 17692 4391 18001
intro 18002
gen 18003
mp 3343 4391 18004
intro 18005
dne 18006
intro 18007
gen 18008
mp 17646 17689 18009
gen 18010
gen 18011
mp 3347 17641 18012
intro 18013
s 2797
+ 18015 1
= 18016 3694
imp 18017 89
all 18018
imp 18019 89
+ 3699 2797
= 17 18021
imp 18022 89
all 18023
imp 18024 89
imp 18025 89
imp 18020 18026
imp 18027 89
imp 18028 3828
imp 18029 89
imp 18030 89
imp 371 18031
imp 18032 89
imp 18033 89
all 18034
imp 18035 89
imp 18036 89
all 18037
imp 18038 89
s 13093
+ 18040 1
= 18041 4263
imp 18042 89
all 18043
imp 18044 89
+ 4268 13093
= 17 18046
imp 18047 89
all 18048
imp 18049 89
imp 18050 89
imp 18045 18051
imp 18052 89
imp 18053 9691
imp 18054 89
imp 18055 89
imp 371 18056
imp 18057 89
imp 18058 89
all 18059
imp 18060 89
imp 18061 89
all 18062
imp 18063 89
= 7 1341
imp 18065 89
all 18066
imp 18067 89
* 1 1341
+ 18069 5
= 525 18070
imp 18071 89
all 18072
imp 18073 89
imp 18074 89
imp 18068 18075
imp 18076 89
imp 18077 307
imp 7079 18078
all 18079
all 18080
imp 18081 89
imp 18053 18082
imp 18083 89
imp 18084 89
all 18085
imp 18086 89
imp 18087 89
all 18088
imp 1471 307
imp 3592 18090
all 18091
all 18092
imp 18093 89
imp 3610 18094
imp 18095 89
imp 18096 89
all 18097
imp 18098 89
imp 18099 89
all 18100
imp 18101 89
= 584 1559
imp 18103 89
all 18104
imp 18105 89
imp 18106 89
imp 1557 18107
imp 18108 89
imp 18109 307
imp 1551 18110
all 18111
all 18112
imp 18113 89
imp 1547 18114
imp 18115 89
imp 18116 89
all 18117
imp 18118 89
imp 18119 89
all 18120
imp 18121 89
all 18122
all 18123
spec 1582 5 4391
spec 18124 1 18125
spec 1580 238 18126
spec 18102 10174 18127
+ 608 525
s 18129
+ 18130 1
= 18131 3597
imp 18132 89
all 18133
imp 18134 89
+ 3602 18129
= 17 18136
imp 18137 89
all 18138
imp 18139 89
imp 18140 89
imp 18135 18141
imp 18142 89
imp 18143 9705
imp 18144 89
imp 18145 89
imp 371 18146
imp 18147 89
imp 18148 89
all 18149
imp 18150 89
imp 18151 89
all 18152
imp 18153 89
+ 407 608
s 18155
+ 18156 1
= 18157 2883
imp 18158 89
all 18159
imp 18160 89
+ 2888 18155
= 17 18162
imp 18163 89
all 18164
imp 18165 89
imp 18166 89
imp 18161 18167
imp 18168 89
imp 6563 9414
all 18170
imp 18171 89
imp 18169 18172
imp 18173 89
imp 18174 89
imp 371 18175
imp 18176 89
imp 18177 89
all 18178
imp 18179 89
imp 18180 89
all 18181
imp 18182 89
= 112 364
imp 18184 89
all 18185
imp 18186 89
imp 18187 89
imp 362 18188
imp 18189 89
= 112 18136
imp 18191 89
all 18192
imp 18193 89
imp 18194 89
imp 18135 18195
imp 18196 89
= 525 329
imp 18198 89
all 18199
imp 18200 89
imp 18201 89
imp 327 18202
imp 18203 89
= 525 660
imp 18205 89
all 18206
imp 18207 89
imp 18208 89
imp 658 18209
imp 18210 89
imp 18211 89
imp 9288 18212
imp 18213 89
imp 18214 89
imp 18204 18215
imp 18216 89
imp 18217 89
all 18218
imp 18219 89
imp 18220 89
all 18221
imp 18222 89
imp 4694 18223
all 18224
imp 18225 89
imp 18197 18226
imp 18227 89
imp 18228 89
imp 18190 18229
imp 18230 89
imp 18231 89
all 18232
imp 18233 89
spec 18181 5 4391
spec 18232 1 4391
* 51 112
s 18237
= 356 18238
imp 18239 89
all 18240
imp 18241 89
* 1 18238
+ 18243 0
= 127 18244
imp 18245 89
all 18246
imp 18247 89
imp 18248 89
imp 18242 18249
imp 18250 89
= 356 609
imp 18252 89
all 18253
imp 18254 89
= 356 846
imp 18256 89
all 18257
imp 18258 89
* 51 127
s 18260
= 7 18261
imp 18262 89
all 18263
imp 18264 89
* 1 18261
+ 18266 5
= 240 18267
imp 18268 89
all 18269
imp 18270 89
imp 18271 89
imp 18265 18272
imp 18273 89
= 7 16749
imp 18275 89
all 18276
imp 18277 89
+ 16754 5
= 112 18279
imp 18280 89
all 18281
imp 18282 89
imp 18283 89
imp 18278 18284
imp 18285 89
imp 18274 18286
imp 18259 18287
spec 18080 0 4391
spec 18288 0 18289
spec 1216 525 4391
mp 18255 18290 18291
mp 18251 18292 4391
mp 371 4391 18293
mp 18053 4391 4391
imp 13118 89
* 261 525
s 18297
= 169 18298
imp 18299 89
all 18300
imp 18301 89
* 1 18298
+ 18303 17
= 608 18304
imp 18305 89
all 18306
imp 18307 89
imp 18308 89
imp 18302 18309
imp 18310 89
* 652 525
s 18312
= 651 18313
imp 18314 89
all 18315
imp 18316 89
* 1 18313
+ 18318 18
= 608 18319
imp 18320 89
all 18321
imp 18322 89
imp 18323 89
imp 18317 18324
imp 18325 89
imp 18326 89
imp 4820 18327
imp 18328 89
imp 18329 89
imp 18311 18330
imp 18331 89
imp 18332 89
all 18333
imp 18334 89
imp 18335 89
all 18336
* 261 608
s 18338
= 169 18339
imp 18340 89
all 18341
imp 18342 89
* 1 18339
+ 18344 17
= 407 18345
imp 18346 89
all 18347
imp 18348 89
imp 18349 89
imp 18343 18350
imp 18351 89
* 652 608
s 18353
= 651 18354
imp 18355 89
all 18356
imp 18357 89
* 1 18354
+ 18359 18
= 407 18360
imp 18361 89
all 18362
imp 18363 89
imp 18364 89
imp 18358 18365
imp 18366 89
imp 18367 89
imp 9288 18368
imp 18369 89
imp 18370 89
imp 18352 18371
imp 18372 89
imp 18373 89
all 18374
imp 18375 89
imp 18376 89
all 18377
imp 18378 89
imp 4566 18379
spec 18380 1 4391
mp 4423 18381 4391
* 238 240
s 18383
= 169 18384
imp 18385 89
all 18386
imp 18387 89
* 1 18384
+ 18389 17
= 525 18390
imp 18391 89
all 18392
imp 18393 89
imp 18394 89
imp 18388 18395
imp 18396 89
imp 959 6372
all 18398
all 18399
imp 18400 994
imp 18401 89
imp 18402 89
imp 424 18403
imp 18404 89
imp 18405 89
all 18406
imp 18407 89
imp 18408 89
all 18409
imp 18410 89
imp 18411 638
imp 18412 89
imp 18413 89
imp 12450 18414
imp 18415 89
imp 18416 89
all 18417
imp 18418 89
imp 18419 89
all 18420
imp 18421 89
* 373 240
s 18423
= 651 18424
imp 18425 89
all 18426
imp 18427 89
* 1 18424
+ 18429 18
= 525 18430
imp 18431 89
all 18432
imp 18433 89
imp 18434 89
imp 18428 18435
imp 18436 89
imp 18437 89
imp 18422 18438
imp 18439 89
imp 18440 89
imp 18397 18441
imp 18442 89
imp 18443 89
all 18444
imp 18445 89
imp 18446 89
all 18447
imp 18448 89
* 241 525
s 18450
= 169 18451
imp 18452 89
all 18453
imp 18454 89
* 1 18451
+ 18456 17
= 608 18457
imp 18458 89
all 18459
imp 18460 89
imp 18461 89
imp 18455 18462
imp 18463 89
= 6917 608
imp 18465 89
all 18466
imp 18467 89
imp 18468 400
= 4443 721
imp 18470 89
all 18471
imp 18472 89
= 4448 425
imp 6963 4476
imp 18475 89
imp 18476 89
imp 18474 18477
imp 18478 89
imp 18479 89
all 18480
imp 18481 89
imp 18482 89
all 18483
imp 18484 89
imp 18485 89
all 18486
imp 18487 89
imp 18488 89
all 18489
imp 18490 89
imp 18473 18491
imp 18492 89
imp 18469 18493
imp 18494 89
imp 1866 6579
all 18496
all 18497
imp 18498 4513
imp 18499 89
imp 18500 89
imp 424 18501
imp 18502 89
imp 18503 89
all 18504
imp 18505 89
imp 18506 89
all 18507
imp 18508 89
imp 18509 638
imp 18510 89
imp 18511 89
imp 18495 18512
imp 18513 89
imp 18514 89
all 18515
imp 18516 89
imp 18517 89
all 18518
imp 18519 89
* 2754 525
s 18521
= 651 18522
imp 18523 89
all 18524
imp 18525 89
* 1 18522
+ 18527 18
= 608 18528
imp 18529 89
all 18530
imp 18531 89
imp 18532 89
imp 18526 18533
imp 18534 89
imp 18535 89
imp 18520 18536
imp 18537 89
imp 18538 89
imp 18464 18539
imp 18540 89
imp 18541 89
all 18542
imp 18543 89
imp 18544 89
all 18545
imp 18546 89
= 372 18384
imp 18548 89
all 18549
imp 18550 89
+ 18389 112
= 525 18552
imp 18553 89
all 18554
imp 18555 89
imp 18556 89
imp 18551 18557
imp 18558 89
s 135
+ 18560 1
= 18561 18424
imp 18562 89
all 18563
imp 18564 89
+ 18429 135
= 525 18566
imp 18567 89
all 18568
imp 18569 89
imp 18570 89
imp 18565 18571
imp 18572 89
imp 18573 89
imp 18422 18574
imp 18575 89
imp 18576 89
imp 18559 18577
imp 18578 89
imp 18579 89
all 18580
imp 18581 89
spec 18545 5 4391
spec 18580 1 4391
= 372 1051
imp 18585 89
all 18586
imp 18587 89
= 239 394
imp 18589 89
all 18590
imp 18591 89
* 238 608
s 18593
= 7 18594
imp 18595 89
all 18596
imp 18597 89
* 1 18594
+ 18599 5
= 407 18600
imp 18601 89
all 18602
imp 18603 89
imp 18604 89
imp 18598 18605
imp 18606 89
= 7 18384
imp 18608 89
all 18609
imp 18610 89
+ 18389 5
= 525 18612
imp 18613 89
all 18614
imp 18615 89
imp 18616 89
imp 18611 18617
imp 18618 89
imp 18607 18619
imp 18592 18620
imp 2698 1599
all 18622
spec 18623 17 4391
spec 18621 5 18624
mp 18588 18625 4391
mp 18311 18626 4391
mp 336 4391 18627
mp 4820 4391 4391
+ 652 1
= 18630 1051
imp 18631 89
all 18632
imp 18633 89
= 2933 394
imp 18635 89
all 18636
imp 18637 89
* 373 608
s 18639
= 7 18640
imp 18641 89
all 18642
imp 18643 89
* 1 18640
+ 18645 5
= 407 18646
imp 18647 89
all 18648
imp 18649 89
imp 18650 89
imp 18644 18651
imp 18652 89
= 7 18424
imp 18654 89
all 18655
imp 18656 89
+ 18429 5
= 525 18658
imp 18659 89
all 18660
imp 18661 89
imp 18662 89
imp 18657 18663
imp 18664 89
imp 18653 18665
imp 18638 18666
spec 18623 168 4391
spec 18667 8 18668
= 372 955
imp 18670 89
all 18671
imp 18672 89
= 2933 6
imp 18674 89
all 18675
imp 18676 89
imp 16864 18677
spec 175 168 4391
spec 18678 584 18679
mp 18673 18680 4391
mp 18634 18669 18681
mp 18326 18682 4391
mp 667 18629 18683
intro 18684
mp 4822 18628 18685
intro 18686
mp 4825 18584 18687
intro 18688
mp 18582 18583 18689
intro 18690
intro 18691
mp 18326 4391 4391
intro 18693
intro 18694
mp 18328 4391 18695
intro 18696
dne 18697
mp 18326 18692 18698
intro 18699
intro 18629
intro 18701
mp 18328 4391 18702
intro 18703
dne 18704
mp 4820 18700 18705
intro 18706
mp 18329 4391 4391
intro 18708
intro 18709
mp 18331 4391 18710
intro 18711
dne 18712
mp 18329 18707 18713
intro 18714
mp 18311 4391 4391
intro 18716
intro 18717
mp 18331 4391 18718
intro 18719
dne 18720
mp 18311 18715 18721
intro 18722
mp 18332 18723 4391
mp 18547 4391 18724
intro 18725
gen 18726
mp 18334 4391 18727
intro 18728
dne 18729
mp 18449 4391 18730
intro 18731
gen 18732
mp 18337 18382 18733
intro 18734
dne 18735
intro 18736
= 8 407
imp 18738 89
all 18739
imp 18740 89
spec 210 1 4391
spec 209 608 18742
spec 1248 1 4391
spec 1247 608 18744
mp 4280 18745 4391
mp 18741 18743 18746
mp 18296 18747 4391
mp 4423 18737 18748
mp 4831 4391 18749
intro 18750
= 651 16807
imp 18752 89
all 18753
imp 18754 89
+ 16812 18
= 525 18756
imp 18757 89
all 18758
imp 18759 89
imp 18760 89
imp 18755 18761
imp 18762 89
imp 18763 89
imp 9288 18764
imp 18765 89
imp 18766 89
imp 16987 18767
imp 18768 89
imp 18769 89
all 18770
imp 18771 89
imp 18772 89
all 18773
imp 18774 89
subst 5448 1 608 4391 5523
* 1870 112
s 18777
= 847 18778
imp 18779 89
all 18780
imp 18781 89
* 1 18778
+ 18783 407
= 127 18784
imp 18785 89
all 18786
imp 18787 89
imp 18788 89
imp 18782 18789
imp 18790 89
imp 10378 638
imp 18792 89
imp 18793 89
imp 10351 18794
imp 18795 89
imp 18796 89
all 18797
imp 18798 89
imp 18799 89
all 18800
imp 18801 89
+ 407 5
s 18803
+ 18804 1
* 2881 112
s 18806
= 18805 18807
imp 18808 89
all 18809
imp 18810 89
* 1 18807
+ 18812 18803
= 127 18813
imp 18814 89
all 18815
imp 18816 89
imp 18817 89
imp 18811 18818
imp 18819 89
imp 18820 89
imp 18802 18821
imp 18822 89
imp 18823 89
imp 18791 18824
imp 18825 89
imp 18826 89
all 18827
imp 18828 89
* 1051 127
s 18830
= 169 18831
imp 18832 89
all 18833
imp 18834 89
* 1 18831
+ 18836 17
= 240 18837
imp 18838 89
all 18839
imp 18840 89
imp 18841 89
imp 18835 18842
imp 18843 89
* 2702 127
s 18845
= 651 18846
imp 18847 89
all 18848
imp 18849 89
* 1 18846
+ 18851 18
= 240 18852
imp 18853 89
all 18854
imp 18855 89
imp 18856 89
imp 18850 18857
imp 18858 89
imp 18859 89
imp 12537 18860
imp 18861 89
imp 18862 89
imp 18844 18863
imp 18864 89
imp 18865 89
all 18866
imp 18867 89
imp 18868 89
spec 18869 525 4391
* 846 17
s 18871
= 1784 18872
imp 18873 89
all 18874
imp 18875 89
* 1 18872
+ 18877 608
= 112 18878
imp 18879 89
all 18880
imp 18881 89
imp 18882 89
imp 18876 18883
imp 18884 89
imp 9840 13589
imp 18886 89
imp 18887 89
imp 9813 18888
imp 18889 89
imp 18890 89
all 18891
imp 18892 89
imp 18893 89
all 18894
imp 18895 89
* 3481 17
s 18897
= 18131 18898
imp 18899 89
all 18900
imp 18901 89
* 1 18898
+ 18903 18129
= 112 18904
imp 18905 89
all 18906
imp 18907 89
imp 18908 89
imp 18902 18909
imp 18910 89
imp 18911 89
imp 18896 18912
imp 18913 89
imp 18914 89
imp 18885 18915
imp 18916 89
spec 18827 240 4391
* 846 127
s 18919
= 1784 18920
imp 18921 89
all 18922
imp 18923 89
* 1 18920
+ 18925 608
= 240 18926
imp 18927 89
all 18928
imp 18929 89
imp 18930 89
imp 18924 18931
imp 18932 89
* 1870 240
s 18934
= 7 18935
imp 18936 89
all 18937
imp 18938 89
* 1 18935
+ 18940 5
= 525 18941
imp 18942 89
all 18943
imp 18944 89
imp 18945 89
imp 18939 18946
imp 18947 89
= 7 18778
imp 18949 89
all 18950
imp 18951 89
+ 18783 5
= 127 18953
imp 18954 89
all 18955
imp 18956 89
imp 18957 89
imp 18952 18958
imp 18959 89
imp 18948 18960
imp 6633 18961
imp 1471 1613
imp 3592 18963
all 18964
spec 18965 608 4391
spec 18962 525 18966
spec 92 609 4391
mp 6426 18967 18968
mp 18933 18969 4391
mp 18885 4391 18970
mp 18896 4391 4391
mp 18911 18972 4391
intro 18973
mp 18914 18971 18974
intro 18975
mp 18917 18918 18976
intro 18977
mp 18829 18870 18978
intro 18979
subst 18775 608 1 18776 18980
mp 4831 4391 18981
intro 18982
mp 18296 18751 18983
intro 18984
dne 18985
intro 18986
gen 18987
mp 9690 18295 18988
intro 18989
mp 18055 18294 18990
intro 18991
mp 18058 18236 18992
intro 18993
mp 18234 18235 18994
intro 18995
intro 18996
mp 18081 4391 4391
intro 18998
intro 18999
mp 18083 4391 19000
intro 19001
dne 19002
mp 18081 18997 19003
intro 19004
intro 18295
intro 19006
mp 18083 4391 19007
intro 19008
dne 19009
mp 18053 19005 19010
intro 19011
mp 18084 19012 4391
mp 18183 4391 19013
intro 19014
gen 19015
mp 18086 4391 19016
intro 19017
dne 19018
mp 18154 4391 19019
intro 19020
gen 19021
mp 18089 18128 19022
intro 19023
dne 19024
intro 19025
mp 3197 4391 4391
intro 19027
intro 19028
mp 3199 4391 19029
intro 19030
dne 19031
mp 3197 19026 19032
intro 19033
mp 1766 4391 4391
intro 19035
intro 19036
mp 3199 4391 19037
intro 19038
dne 19039
mp 1766 19034 19040
intro 19041
mp 3200 4391 4391
intro 19043
intro 19044
mp 3202 4391 19045
intro 19046
dne 19047
mp 3200 19042 19048
intro 19049
mp 371 4391 4391
intro 19051
intro 19052
mp 3202 4391 19053
intro 19054
dne 19055
mp 371 19050 19056
intro 19057
mp 3203 19058 4391
mp 18064 4391 19059
intro 19060
gen 19061
mp 3205 4391 19062
intro 19063
dne 19064
mp 18039 4391 19065
intro 19066
gen 19067
mp 3208 4391 19068
intro 19069
dne 19070
intro 19071
intro 19072
gen 19073
gen 19074
gen 19075
gen 19076
gen 19077
mp 3323 18014 19078
intro 19079
imp 3398 89
all 19081
imp 19082 89
imp 3069 19083
all 19084
imp 2228 89
all 19086
imp 19087 89
ind 3069
spec 19086 51 4391
spec 2401 1 4391
mp 2401 19090 19091
intro 19092
mp 19088 19089 19093
imp 3472 89
all 19095
imp 19096 89
spec 19095 15373 4391
s 7220
+ 19099 1
= 19100 3285
imp 19101 89
all 19102
imp 19103 89
+ 3290 7220
= 17 19105
imp 19106 89
all 19107
imp 19108 89
imp 19109 89
imp 19104 19110
imp 19111 89
imp 19112 89
imp 3448 19113
imp 19114 89
imp 19115 89
imp 424 19116
imp 19117 89
imp 19118 89
all 19119
imp 19120 89
imp 19121 89
all 19122
imp 19123 89
imp 3412 19124
imp 1642 3952
all 19126
all 19127
= 16331 375
imp 19129 89
all 19130
imp 19131 89
+ 380 16329
= 17 19133
imp 19134 89
all 19135
imp 19136 89
imp 19137 89
imp 19132 19138
imp 19139 89
imp 19140 89
imp 19128 19141
imp 19142 89
imp 19143 89
imp 424 19144
imp 19145 89
imp 19146 89
all 19147
imp 19148 89
imp 19149 89
all 19150
imp 19151 89
imp 5144 19152
all 19153
spec 3065 17 4391
spec 19154 5 19155
spec 19125 1 19156
mp 3032 19157 4391
mp 3062 19098 19158
intro 19159
mp 19097 4391 19160
intro 19161
gen 19162
mp 3068 4391 19163
intro 19164
dne 19165
intro 19166
gen 19167
mp 19085 19094 19168
gen 19169
mp 3071 19080 19170
intro 19171
* 240 608
s 19173
+ 19174 1
= 19175 3694
imp 19176 89
all 19177
imp 19178 89
+ 3699 19173
= 17 19180
imp 19181 89
all 19182
imp 19183 89
imp 19184 89
imp 19179 19185
imp 19186 89
imp 19187 89
imp 16226 19188
imp 19189 89
imp 19190 89
imp 424 19191
imp 19192 89
imp 19193 89
all 19194
imp 19195 89
imp 19196 89
all 19197
imp 19198 89
imp 6329 18078
all 19200
all 19201
imp 19202 89
imp 19187 19203
imp 19204 89
imp 19205 89
all 19206
imp 19207 89
imp 19208 89
all 19209
imp 7079 18090
all 19211
all 19212
imp 19213 89
imp 4276 19214
imp 19215 89
imp 19216 89
all 19217
imp 19218 89
imp 19219 89
all 19220
imp 19221 89
* 17 127
spec 1580 261 18126
spec 19222 19223 19224
* 525 407
s 19226
+ 19227 1
= 19228 4263
imp 19229 89
all 19230
imp 19231 89
+ 4268 19226
= 17 19233
imp 19234 89
all 19235
imp 19236 89
imp 19237 89
imp 19232 19238
imp 19239 89
imp 19240 89
imp 16255 19241
imp 19242 89
imp 19243 89
imp 424 19244
imp 19245 89
imp 19246 89
all 19247
imp 19248 89
imp 19249 89
all 19250
imp 19251 89
* 608 584
s 19253
+ 19254 1
= 19255 3597
imp 19256 89
all 19257
imp 19258 89
+ 3602 19253
= 17 19260
imp 19261 89
all 19262
imp 19263 89
imp 19264 89
imp 19259 19265
imp 19266 89
imp 19267 89
imp 3595 19268
imp 19269 89
imp 19270 89
imp 424 19271
imp 19272 89
imp 19273 89
all 19274
imp 19275 89
imp 19276 89
all 19277
imp 19278 89
= 112 417
imp 19280 89
all 19281
imp 19282 89
imp 19283 89
imp 416 19284
imp 19285 89
= 240 3248
imp 19287 89
all 19288
imp 19289 89
imp 19290 89
imp 3247 19291
imp 19292 89
imp 16685 19293
imp 7079 19294
all 19295
all 19296
= 112 19233
imp 19298 89
all 19299
imp 19300 89
imp 19301 89
imp 19232 19302
imp 19303 89
imp 19304 89
imp 19297 19305
imp 19306 89
imp 19307 89
imp 19286 19308
imp 19309 89
imp 19310 89
all 19311
imp 19312 89
spec 19277 5 4391
spec 19311 1 4391
= 412 18238
imp 19316 89
all 19317
imp 19318 89
+ 18243 51
= 127 19320
imp 19321 89
all 19322
imp 19323 89
imp 19324 89
imp 19319 19325
imp 19326 89
= 356 526
imp 19328 89
all 19329
imp 19330 89
imp 18255 18287
spec 19201 0 4391
spec 19332 51 19333
spec 1216 240 4391
mp 19331 19334 19335
mp 19327 19336 4391
mp 424 4391 19337
= 5 608
imp 19339 89
* 433 240
s 19341
= 3939 19342
imp 19343 89
all 19344
imp 19345 89
* 1 19342
+ 19347 3937
= 525 19348
imp 19349 89
all 19350
imp 19351 89
imp 19352 89
imp 19346 19353
imp 19354 89
+ 433 1
= 19356 846
imp 19357 89
all 19358
imp 19359 89
= 18630 1870
imp 19361 89
all 19362
imp 19363 89
= 7 18313
imp 19365 89
all 19366
imp 19367 89
+ 18318 5
= 608 19369
imp 19370 89
all 19371
imp 19372 89
imp 19373 89
imp 19368 19374
imp 19375 89
= 7 654
imp 19377 89
all 19378
imp 19379 89
+ 659 5
= 240 19381
imp 19382 89
all 19383
imp 19384 89
imp 19385 89
imp 19380 19386
imp 19387 89
imp 19376 19388
imp 19364 19389
* 1 407
imp 1566 18077
imp 3592 19392
all 19393
spec 19394 6 4391
spec 19390 19391 19395
= 18630 6
imp 19397 89
all 19398
imp 19399 89
imp 16858 19400
spec 175 6 4391
spec 19401 608 19402
mp 521 19403 4391
mp 19360 19396 19404
= 372 584
imp 19406 89
all 19407
imp 19408 89
= 7 18298
imp 19410 89
all 19411
imp 19412 89
+ 18303 5
= 608 19414
imp 19415 89
all 19416
imp 19417 89
imp 19418 89
imp 19413 19419
imp 19420 89
= 3243 18313
imp 19422 89
all 19423
imp 19424 89
+ 18318 3241
= 608 19426
imp 19427 89
all 19428
imp 19429 89
imp 19430 89
imp 19425 19431
imp 19432 89
imp 19421 19433
imp 19409 19434
* 433 608
s 19436
= 962 19437
imp 19438 89
all 19439
imp 19440 89
* 1 19437
+ 19442 960
= 407 19443
imp 19444 89
all 19445
imp 19446 89
imp 19447 89
imp 19441 19448
imp 19449 89
imp 1566 19450
imp 959 19451
all 19452
spec 19453 5 4391
spec 19435 1 19454
mp 521 19455 4391
all 19394
imp 2877 1599
all 19458
all 19459
= 372 1870
imp 19461 89
all 19462
imp 19463 89
imp 348 19421
imp 19464 19465
imp 19460 19466
* 168 584
s 19468
= 7 19469
imp 19470 89
all 19471
imp 19472 89
* 1 19469
+ 19474 5
= 955 19475
imp 19476 89
all 19477
imp 19478 89
imp 19479 89
imp 19473 19480
imp 19481 89
imp 19482 1566
imp 2698 19483
all 19484
all 19485
imp 18077 1566
imp 3592 19487
imp 19486 19488
all 19489
* 168 955
s 19491
= 7 19492
imp 19493 89
all 19494
imp 19495 89
* 1 19492
+ 19497 5
= 393 19498
imp 19499 89
all 19500
imp 19501 89
imp 19502 89
imp 19496 19503
imp 19504 89
imp 19505 1598
imp 1456 19506
all 19507
all 19508
imp 1471 1598
imp 1606 19510
imp 19509 19511
all 19512
all 19513
* 168 393
s 19515
= 7 19516
imp 19517 89
all 19518
imp 19519 89
* 1 19516
+ 19521 5
= 902 19522
imp 19523 89
all 19524
imp 19525 89
imp 19526 89
imp 19520 19527
imp 19528 89
= 955 1464
imp 19530 89
all 19531
imp 19532 89
imp 19533 89
imp 1462 19534
imp 19535 89
imp 19529 19536
imp 1456 19537
all 19538
all 19539
= 407 1512
imp 19541 89
all 19542
imp 19543 89
imp 19544 89
imp 1510 19545
imp 19546 89
imp 19547 19482
imp 1606 19548
imp 19540 19549
all 19550
all 19551
all 19552
* 168 902
s 19554
= 7 19555
imp 19556 89
all 19557
imp 19558 89
* 1 19555
+ 19560 5
= 483 19561
imp 19562 89
all 19563
imp 19564 89
imp 19565 89
imp 19559 19566
imp 19567 89
imp 19568 1471
imp 1456 19569
all 19570
all 19571
imp 1613 19505
imp 1606 19573
imp 19572 19574
all 19575
all 19576
all 19577
all 19578
= 409 1591
imp 19580 89
all 19581
imp 19582 89
imp 19583 89
imp 1589 19584
imp 19585 89
imp 19586 1471
imp 1456 19587
all 19588
all 19589
= 902 1464
imp 19591 89
all 19592
imp 19593 89
imp 19594 89
imp 1462 19595
imp 19596 89
imp 1613 19597
imp 1606 19598
imp 19590 19599
all 19600
all 19601
all 19602
all 19603
all 19604
spec 1622 240 4391
spec 19605 127 19606
spec 19579 112 19607
spec 19553 17 19608
spec 19514 609 19609
spec 19490 5 19610
spec 19467 1 19611
mp 19457 19612 4391
mp 6329 19613 4391
mp 307 19614 4391
mp 18077 19456 19615
mp 19355 19405 19616
intro 19617
imp 7495 89
imp 19619 16858
imp 121 19620
spec 210 5 4391
spec 19621 608 19622
= 372 6
imp 19624 89
all 19625
imp 19626 89
imp 19627 121
spec 1248 5 4391
spec 19628 608 19629
mp 6329 19630 4391
mp 8967 19623 19631
mp 19340 19632 4391
mp 521 19618 19633
mp 3951 4391 19634
intro 19635
* 17 955
s 19637
+ 19638 1
s 6
* 19640 127
s 19641
= 19639 19642
imp 19643 89
all 19644
imp 19645 89
* 1 19642
+ 19647 19637
= 240 19648
imp 19649 89
all 19650
imp 19651 89
imp 19652 89
imp 19646 19653
imp 19654 89
subst 5414 5 608 4391 5445
* 2881 127
s 19657
= 3243 19658
imp 19659 89
all 19660
imp 19661 89
* 1 19658
+ 19663 3241
= 240 19664
imp 19665 89
all 19666
imp 19667 89
imp 19668 89
imp 19662 19669
imp 19670 89
* 846 112
s 19672
= 7 19673
imp 19674 89
all 19675
imp 19676 89
* 1 19673
+ 19678 5
= 127 19679
imp 19680 89
all 19681
imp 19682 89
imp 19683 89
imp 19677 19684
imp 19685 89
= 1784 19673
imp 19687 89
all 19688
imp 19689 89
+ 19678 608
= 127 19691
imp 19692 89
all 19693
imp 19694 89
imp 19695 89
imp 19690 19696
imp 19697 89
* 1870 127
s 19699
= 847 19700
imp 19701 89
all 19702
imp 19703 89
* 1 19700
+ 19705 407
= 240 19706
imp 19707 89
all 19708
imp 19709 89
imp 19710 89
imp 19704 19711
imp 19712 89
= 7 19700
imp 19714 89
all 19715
imp 19716 89
+ 19705 5
= 240 19718
imp 19719 89
all 19720
imp 19721 89
imp 19722 89
imp 19717 19723
imp 19724 89
imp 19725 10391
imp 19713 19726
* 1051 240
s 19728
= 169 19729
imp 19730 89
all 19731
imp 19732 89
* 1 19729
+ 19734 17
= 525 19735
imp 19736 89
all 19737
imp 19738 89
imp 19739 89
imp 19733 19740
imp 19741 89
= 7 19729
imp 19743 89
all 19744
imp 19745 89
+ 19734 5
= 525 19747
imp 19748 89
all 19749
imp 19750 89
imp 19751 89
imp 19746 19752
imp 19753 89
imp 19754 104
imp 19742 19755
all 19756
imp 19421 104
imp 18311 19758
all 19759
all 19760
= 407 329
imp 19762 89
all 19763
imp 19764 89
imp 19765 89
imp 327 19766
imp 19767 89
= 407 341
imp 19769 89
all 19770
imp 19771 89
imp 19772 89
imp 340 19773
imp 19774 89
imp 19775 104
imp 19768 19776
all 19777
all 19778
all 19779
spec 354 112 4391
spec 19780 17 19781
spec 19761 608 19782
spec 19757 525 19783
spec 19727 1 19784
* 846 240
s 19786
= 1784 19787
imp 19788 89
all 19789
imp 19790 89
* 1 19787
+ 19792 608
= 525 19793
imp 19794 89
all 19795
imp 19796 89
imp 19797 89
imp 19791 19798
imp 19799 89
* 1870 525
s 19801
= 7 19802
imp 19803 89
all 19804
imp 19805 89
* 1 19802
+ 19807 5
= 608 19808
imp 19809 89
all 19810
imp 19811 89
imp 19812 89
imp 19806 19813
imp 19814 89
imp 19815 19725
imp 6633 19816
spec 19394 608 4391
spec 19817 525 19818
mp 6426 19819 18968
mp 19800 19820 4391
mp 19698 19785 19821
= 169 1385
imp 19823 89
all 19824
imp 19825 89
* 1 1385
+ 19827 17
= 240 19828
imp 19829 89
all 19830
imp 19831 89
imp 19832 89
imp 19826 19833
imp 19834 89
subst 19835 5 608 4391 4391
mp 19686 19822 19836
subst 19671 525 1 19837 4391
subst 19655 608 5 19656 19838
mp 3951 4391 19839
intro 19840
mp 19340 19636 19841
intro 19842
dne 19843
intro 19844
intro 19845
gen 19846
gen 19847
mp 16226 4391 19848
mp 19187 19849 4391
intro 19850
mp 19190 19338 19851
intro 19852
mp 19193 19315 19853
intro 19854
mp 19313 19314 19855
intro 19856
intro 19857
mp 19202 4391 4391
intro 19859
intro 19860
mp 19204 4391 19861
intro 19862
dne 19863
mp 19202 19858 19864
intro 19865
mp 19187 4391 4391
intro 19867
intro 19868
mp 19204 4391 19869
intro 19870
dne 19871
mp 19187 19866 19872
intro 19873
mp 19205 19874 4391
mp 19279 4391 19875
intro 19876
gen 19877
mp 19207 4391 19878
intro 19879
dne 19880
mp 19252 4391 19881
intro 19882
gen 19883
mp 19210 19225 19884
intro 19885
dne 19886
intro 19887
mp 1547 4391 4391
intro 19889
intro 19890
mp 3022 4391 19891
intro 19892
dne 19893
mp 1547 19888 19894
intro 19895
mp 3021 4391 4391
intro 19897
intro 19898
mp 3022 4391 19899
intro 19900
dne 19901
mp 3021 19896 19902
intro 19903
mp 3023 4391 4391
intro 19905
intro 19906
mp 3025 4391 19907
intro 19908
dne 19909
mp 3023 19904 19910
intro 19911
mp 3025 4391 17095
intro 19913
dne 19914
mp 424 19912 19915
intro 19916
mp 3026 19917 4391
mp 19199 4391 19918
intro 19919
gen 19920
mp 3028 4391 19921
intro 19922
dne 19923
mp 16223 4391 19924
intro 19925
gen 19926
mp 3031 4391 19927
intro 19928
dne 19929
intro 19930
gen 19931
gen 19932
gen 19933
mp 3066 19172 19934
intro 19935
= 18630 17
imp 19937 89
all 19938
imp 19939 89
imp 19940 191
= 25 261
imp 19942 89
all 19943
imp 19944 89
= 1861 526
imp 7472 89
imp 2880 19947
imp 19948 89
imp 19949 89
imp 424 19950
imp 19951 89
imp 19952 89
all 19953
imp 19954 89
imp 19955 89
all 19956
imp 19957 89
imp 19958 1950
imp 19959 89
imp 19960 89
imp 19946 19961
imp 19962 89
imp 19963 89
all 19964
imp 19965 89
imp 19966 89
all 19967
imp 19968 89
imp 19969 89
all 19970
imp 19971 89
imp 19972 89
all 19973
imp 19974 89
imp 19945 19975
imp 19976 89
imp 19941 19977
imp 19978 89
imp 19979 89
all 19980
imp 19981 89
all 19982
imp 3001 19983
all 19984
imp 1221 191
imp 17420 89
all 19987
imp 19988 89
= 1861 0
imp 5928 1950
imp 19991 89
imp 19992 89
imp 19990 19993
imp 19994 89
imp 19995 89
all 19996
imp 19997 89
imp 19998 89
all 19999
imp 20000 89
imp 20001 89
all 20002
imp 20003 89
imp 20004 89
all 20005
imp 20006 89
imp 19989 20007
imp 20008 89
imp 19986 20009
imp 20010 89
imp 20011 89
all 20012
imp 20013 89
all 20014
ind 3001
imp 1225 2538
imp 216 89
all 20018
imp 20019 89
= 2540 0
imp 5928 2598
imp 20022 89
imp 20023 89
imp 20021 20024
imp 20025 89
imp 20026 89
all 20027
imp 20028 89
imp 20029 89
all 20030
imp 20031 89
imp 20032 89
all 20033
imp 20034 89
imp 20035 89
all 20036
imp 20037 89
imp 20020 20038
imp 20039 89
imp 20017 20040
imp 20041 89
spec 20012 0 4391
imp 1225 20042
spec 2621 0 4391
spec 20044 1 20045
= 0 1
imp 20047 89
imp 20048 1225
imp 97 20049
spec 210 0 4391
spec 20050 1 20051
spec 97 1 4391
mp 97 20052 20053
refl 0
law 20055
subst 191 0 1 4391 20056
mp 191 4391 20057
intro 20058
mp 20048 20054 20059
mp 1225 20046 20060
mp 20042 20043 20061
intro 20062
mp 20014 4391 20063
intro 20064
imp 1225 2113
imp 5928 2840
imp 20067 89
imp 20068 89
imp 20021 20069
imp 20070 89
imp 20071 89
all 20072
imp 20073 89
imp 20074 89
all 20075
imp 20076 89
imp 20077 89
all 20078
imp 20079 89
imp 20080 89
all 20081
imp 20082 89
imp 20020 20083
imp 20084 89
imp 20066 20085
imp 20086 89
spec 20012 51 4391
subst 5448 1 0 4391 5523
spec 2197 0 4391
subst 20087 0 1 20089 20090
mp 20087 20088 20091
intro 20092
mp 20014 4391 20093
intro 20094
mp 192 20065 20095
intro 20096
dne 20097
gen 20098
mp 20015 20016 20099
spec 198 1 4391
mp 192 20101 4391
= 2933 112
imp 20103 89
all 20104
imp 20105 89
imp 20106 191
= 113 238
imp 20108 89
all 20109
imp 20110 89
= 1986 609
imp 2967 2073
imp 20113 89
imp 20114 89
imp 20112 20115
imp 20116 89
imp 20117 89
all 20118
imp 20119 89
imp 20120 89
all 20121
imp 20122 89
imp 20123 89
all 20124
imp 20125 89
imp 20126 89
all 20127
imp 20128 89
imp 20111 20129
imp 20130 89
imp 20107 20131
imp 20132 89
imp 20133 89
all 20134
imp 20135 89
imp 3881 191
= 25 127
imp 20138 89
all 20139
imp 20140 89
= 1861 608
imp 2021 1950
imp 20143 89
imp 20144 89
imp 20142 20145
imp 20146 89
imp 20147 89
all 20148
imp 20149 89
imp 20150 89
all 20151
imp 20152 89
imp 20153 89
all 20154
imp 20155 89
imp 20156 89
all 20157
imp 20158 89
imp 20141 20159
imp 20160 89
imp 20137 20161
imp 20162 89
imp 20163 89
all 20164
spec 5123 1 4391
= 2755 127
imp 20167 89
all 20168
imp 20169 89
imp 20170 191
= 128 241
imp 20172 89
all 20173
imp 20174 89
= 2634 846
imp 2796 5066
imp 20177 89
imp 20178 89
imp 20176 20179
imp 20180 89
imp 20181 89
all 20182
imp 20183 89
imp 20184 89
all 20185
imp 20186 89
imp 20187 89
all 20188
imp 20189 89
imp 20190 89
all 20191
imp 20192 89
imp 20175 20193
imp 20194 89
imp 20171 20195
imp 20196 89
imp 20197 89
all 20198
imp 20199 89
= 453 261
imp 20201 89
all 20202
imp 20203 89
imp 20204 191
= 372 240
imp 20206 89
all 20207
imp 20208 89
= 2872 407
imp 2265 2911
imp 20211 89
imp 20212 89
imp 20210 20213
imp 20214 89
imp 20215 89
all 20216
imp 20217 89
imp 20218 89
all 20219
imp 20220 89
imp 20221 89
all 20222
imp 20223 89
imp 20224 89
all 20225
imp 20226 89
imp 20209 20227
imp 20228 89
imp 20205 20229
imp 20230 89
imp 20231 89
all 20232
spec 17730 6 4391
= 17120 240
imp 20235 89
all 20236
imp 20237 89
imp 20238 191
= 402 526
imp 20240 89
all 20241
imp 20242 89
= 408 1870
imp 17142 8939
imp 20245 89
imp 20246 89
imp 20244 20247
imp 20248 89
imp 20249 89
all 20250
imp 20251 89
imp 20252 89
all 20253
imp 20254 89
imp 20255 89
all 20256
imp 20257 89
imp 20258 89
all 20259
imp 20260 89
imp 20243 20261
imp 20262 89
imp 20239 20263
imp 20264 89
imp 20265 89
all 20266
imp 20267 89
imp 20170 216
imp 2659 2803
imp 20270 89
imp 20271 89
imp 2796 20272
imp 20273 89
imp 20274 89
imp 20176 20275
imp 20276 89
imp 20277 89
all 20278
imp 20279 89
imp 20280 89
all 20281
imp 20282 89
imp 20283 89
all 20284
imp 20285 89
imp 20286 89
all 20287
imp 20288 89
imp 20175 20289
imp 20290 89
imp 20269 20291
imp 20292 89
spec 20266 8 4391
= 17120 5
imp 20295 89
all 20296
imp 20297 89
= 18 0
imp 20298 20299
= 8 526
imp 20301 89
all 20302
imp 20303 89
= 2540 1870
* 59 13093
= 20306 17
imp 20307 89
imp 553 20308
imp 20309 89
imp 20310 89
imp 2589 20311
imp 20312 89
imp 20313 89
imp 17142 20314
imp 20315 89
imp 20316 89
imp 20305 20317
imp 20318 89
imp 20319 89
all 20320
imp 20321 89
imp 20322 89
all 20323
imp 20324 89
imp 20325 89
all 20326
imp 20327 89
imp 20328 89
all 20329
imp 20330 89
imp 20304 20331
imp 20332 89
imp 20300 20333
imp 20334 89
subst 10179 112 168 4391 10276
imp 3885 3348
imp 2659 3355
imp 20338 89
imp 20339 89
imp 3915 20340
imp 20341 89
imp 20342 89
imp 3891 20343
imp 20344 89
imp 20345 89
all 20346
imp 20347 89
imp 20348 89
all 20349
imp 20350 89
imp 20351 89
all 20352
imp 20353 89
imp 20354 89
all 20355
imp 20356 89
imp 3890 20357
imp 20358 89
imp 20337 20359
imp 20360 89
= 3488 238
imp 20362 89
all 20363
imp 20364 89
imp 20365 191
= 239 525
imp 20367 89
all 20368
imp 20369 89
= 2693 584
imp 3915 2732
imp 20372 89
imp 20373 89
imp 20371 20374
imp 20375 89
imp 20376 89
all 20377
imp 20378 89
imp 20379 89
all 20380
imp 20381 89
imp 20382 89
all 20383
imp 20384 89
imp 20385 89
all 20386
imp 20387 89
imp 20370 20388
imp 20389 89
imp 20366 20390
imp 20391 89
= 17120 238
imp 20393 89
all 20394
imp 20395 89
imp 20396 17420
= 239 526
imp 20398 89
all 20399
imp 20400 89
= 2693 1870
imp 2729 17428
imp 20403 89
imp 20404 89
imp 17142 20405
imp 20406 89
imp 20407 89
imp 20402 20408
imp 20409 89
imp 20410 89
all 20411
imp 20412 89
imp 20413 89
all 20414
imp 20415 89
imp 20416 89
all 20417
imp 20418 89
imp 20419 89
all 20420
imp 20421 89
imp 20401 20422
imp 20423 89
imp 20397 20424
imp 20425 89
imp 20392 20426
imp 20361 20427
= 1784 241
imp 20429 89
all 20430
imp 20431 89
imp 20432 191
= 453 608
imp 20434 89
all 20435
imp 20436 89
= 17130 955
imp 1830 17182
imp 20439 89
imp 20440 89
imp 20438 20441
imp 20442 89
imp 20443 89
all 20444
imp 20445 89
imp 20446 89
all 20447
imp 20448 89
imp 20449 89
all 20450
imp 20451 89
imp 20452 89
all 20453
imp 20454 89
imp 20437 20455
imp 20456 89
imp 20433 20457
imp 20458 89
= 17206 241
imp 20460 89
all 20461
imp 20462 89
imp 20463 216
= 453 609
imp 20465 89
all 20466
imp 20467 89
= 17130 1051
imp 17154 2803
imp 20470 89
imp 20471 89
imp 17243 20472
imp 20473 89
imp 20474 89
imp 20469 20475
imp 20476 89
imp 20477 89
all 20478
imp 20479 89
imp 20480 89
all 20481
imp 20482 89
imp 20483 89
all 20484
imp 20485 89
imp 20486 89
all 20487
imp 20488 89
imp 20468 20489
imp 20490 89
imp 20464 20491
imp 20492 89
imp 20459 20493
imp 3240 20494
all 20495
spec 17624 17 17625
spec 20496 5 20497
spec 20428 1 20498
mp 5718 20499 4391
mp 20231 20500 4391
subst 20335 168 112 20336 20501
mp 20293 20294 20502
intro 20503
mp 20268 4391 20504
intro 20505
gen 20506
mp 20233 20234 20507
intro 20508
dne 20509
mp 20200 4391 20510
intro 20511
gen 20512
mp 20165 20166 20513
intro 20514
dne 20515
mp 20136 4391 20516
intro 20517
gen 20518
mp 196 20102 20519
intro 20520
dne 20521
mp 19982 4391 20522
intro 20523
= 19356 5
imp 20525 89
all 20526
imp 20527 89
imp 20528 2113
= 8 168
imp 20530 89
all 20531
imp 20532 89
= 2540 241
imp 3592 449
all 20535
all 20536
= 453 3597
imp 20538 89
all 20539
imp 20540 89
+ 3602 240
= 17 20542
imp 20543 89
all 20544
imp 20545 89
imp 20546 89
imp 20541 20547
imp 20548 89
imp 20549 89
imp 20537 20550
imp 20551 89
imp 20552 89
imp 424 20553
imp 20554 89
imp 20555 89
all 20556
imp 20557 89
imp 20558 89
all 20559
imp 20560 89
imp 20561 2840
imp 20562 89
imp 20563 89
imp 20534 20564
imp 20565 89
imp 20566 89
all 20567
imp 20568 89
imp 20569 89
all 20570
imp 20571 89
imp 20572 89
all 20573
imp 20574 89
imp 20575 89
all 20576
imp 20577 89
imp 20533 20578
imp 20579 89
imp 20529 20580
imp 20581 89
spec 19980 51 4391
= 18630 5
imp 20584 89
all 20585
imp 20586 89
imp 20587 2113
= 8 261
imp 20589 89
all 20590
imp 20591 89
= 2540 526
imp 19958 2840
imp 20594 89
imp 20595 89
imp 20593 20596
imp 20597 89
imp 20598 89
all 20599
imp 20600 89
imp 20601 89
all 20602
imp 20603 89
imp 20604 89
all 20605
imp 20606 89
imp 20607 89
all 20608
imp 20609 89
imp 20592 20610
imp 20611 89
imp 20588 20612
imp 20613 89
spec 2197 6 4391
subst 20614 0 1 20089 20615
mp 20582 20583 20616
intro 20617
mp 19982 4391 20618
intro 20619
mp 192 20524 20620
intro 20621
dne 20622
gen 20623
intro 20624
gen 20625
mp 19985 20100 20626
mp 3002 19936 20627
intro 20628
imp 1980 89
imp 5411 89
= 17 112
imp 20632 89
imp 7298 89
imp 20634 16864
imp 1504 20635
spec 210 17 4391
spec 20636 112 20637
= 453 5
imp 20639 89
all 20640
imp 20641 89
imp 20642 89
= 8 240
imp 20644 89
all 20645
imp 20646 89
imp 20643 20647
spec 1192 112 4391
spec 20648 17 20649
mp 20630 20650 4391
mp 1985 20638 20651
subst 10279 17 112 4391 10909
mp 5411 4391 20653
intro 20654
mp 20633 20652 20655
imp 2759 20299
imp 2729 20311
imp 20658 89
imp 20659 89
imp 2796 20660
imp 20661 89
imp 20662 89
imp 2761 20663
imp 20664 89
imp 20665 89
all 20666
imp 20667 89
imp 20668 89
all 20669
imp 20670 89
imp 20671 89
all 20672
imp 20673 89
imp 20674 89
all 20675
imp 20676 89
imp 245 20677
imp 20678 89
imp 20657 20679
imp 20680 89
imp 2687 400
imp 2729 559
imp 20683 89
imp 20684 89
imp 2265 20685
imp 20686 89
imp 20687 89
imp 2694 20688
imp 20689 89
imp 20690 89
all 20691
imp 20692 89
imp 20693 89
all 20694
imp 20695 89
imp 20696 89
all 20697
imp 20698 89
imp 20699 89
all 20700
imp 20701 89
imp 2692 20702
imp 20703 89
imp 20682 20704
imp 20705 89
imp 2628 3348
imp 2265 20340
imp 20708 89
imp 20709 89
imp 2635 20710
imp 20711 89
imp 20712 89
all 20713
imp 20714 89
imp 20715 89
all 20716
imp 20717 89
imp 20718 89
all 20719
imp 20720 89
imp 20721 89
all 20722
imp 20723 89
imp 2633 20724
imp 20725 89
imp 20707 20726
imp 20727 89
+ 238 5
= 20729 240
imp 17358 10544
imp 517 10551
imp 20732 89
imp 20733 89
imp 3915 20734
imp 20735 89
imp 20736 89
imp 17364 20737
imp 20738 89
imp 20739 89
all 20740
imp 20741 89
imp 20742 89
all 20743
imp 20744 89
imp 20745 89
all 20746
imp 20747 89
imp 20748 89
all 20749
imp 20750 89
imp 17363 20751
imp 20752 89
imp 20731 20753
imp 20754 89
= 113 0
imp 17124 20756
+ 608 127
* 59 20758
= 20759 17
imp 20760 89
imp 553 20761
imp 20762 89
imp 20763 89
imp 17154 20764
imp 20765 89
imp 20766 89
imp 17142 20767
imp 20768 89
imp 20769 89
imp 17131 20770
imp 20771 89
imp 20772 89
all 20773
imp 20774 89
imp 20775 89
all 20776
imp 20777 89
imp 20778 89
all 20779
imp 20780 89
imp 20781 89
all 20782
imp 20783 89
imp 17129 20784
imp 20785 89
imp 20757 20786
imp 20787 89
imp 17419 20788
imp 20755 20789
imp 20730 20790
+ 241 17
= 20792 525
imp 20793 17534
all 20794
+ 526 17
= 20796 608
= 847 608
imp 20798 89
all 20799
imp 20800 89
imp 20801 400
= 4443 407
imp 20803 89
all 20804
imp 20805 89
= 4448 393
imp 894 4476
imp 20808 89
imp 20809 89
imp 20807 20810
imp 20811 89
imp 20812 89
all 20813
imp 20814 89
imp 20815 89
all 20816
imp 20817 89
imp 20818 89
all 20819
imp 20820 89
imp 20821 89
all 20822
imp 20823 89
imp 20806 20824
imp 20825 89
imp 20802 20826
imp 20827 89
= 847 609
imp 20829 89
all 20830
imp 20831 89
imp 20832 191
= 1784 407
imp 20834 89
all 20835
imp 20836 89
+ 1051 112
= 20838 393
= 239 12153
imp 20840 89
all 20841
imp 20842 89
+ 12158 127
= 17 20844
imp 20845 89
all 20846
imp 20847 89
imp 20848 89
imp 20843 20849
imp 20850 89
imp 20851 89
imp 17219 20852
imp 20853 89
imp 20854 89
imp 424 20855
imp 20856 89
imp 20857 89
all 20858
imp 20859 89
imp 20860 89
all 20861
imp 20862 89
imp 20863 1947
imp 20864 89
imp 20865 89
imp 894 20866
imp 20867 89
imp 20868 89
imp 20839 20869
imp 20870 89
imp 20871 89
all 20872
imp 20873 89
imp 20874 89
all 20875
imp 20876 89
imp 20877 89
all 20878
imp 20879 89
imp 20880 89
all 20881
imp 20882 89
imp 20837 20883
imp 20884 89
imp 20833 20885
imp 20886 89
= 3482 609
imp 20888 89
all 20889
imp 20890 89
imp 20891 216
= 1784 846
imp 20893 89
all 20894
imp 20895 89
= 20838 394
imp 20863 2803
imp 20898 89
imp 20899 89
imp 3529 20900
imp 20901 89
imp 20902 89
imp 20897 20903
imp 20904 89
imp 20905 89
all 20906
imp 20907 89
imp 20908 89
all 20909
imp 20910 89
imp 20911 89
all 20912
imp 20913 89
imp 20914 89
all 20915
imp 20916 89
imp 20896 20917
imp 20918 89
imp 20892 20919
imp 20920 89
imp 20887 20921
imp 20828 20922
imp 20797 20923
all 20924
all 20925
= 2623 407
= 2403 127
imp 20928 89
all 20929
imp 20930 89
imp 20931 400
= 128 584
imp 20933 89
all 20934
imp 20935 89
= 2634 902
imp 2448 2662
imp 20938 89
imp 20939 89
imp 20937 20940
imp 20941 89
imp 20942 89
all 20943
imp 20944 89
imp 20945 89
all 20946
imp 20947 89
imp 20948 89
all 20949
imp 20950 89
imp 20951 89
all 20952
imp 20953 89
imp 20936 20954
imp 20955 89
imp 20932 20956
imp 20957 89
= 2403 238
imp 20959 89
all 20960
imp 20961 89
imp 20962 191
= 239 584
imp 20964 89
all 20965
imp 20966 89
= 2693 902
imp 2448 2732
imp 20969 89
imp 20970 89
imp 20968 20971
imp 20972 89
imp 20973 89
all 20974
imp 20975 89
imp 20976 89
all 20977
imp 20978 89
imp 20979 89
all 20980
imp 20981 89
imp 20982 89
all 20983
imp 20984 89
imp 20967 20985
imp 20986 89
imp 20963 20987
imp 20988 89
= 5777 238
imp 20990 89
all 20991
imp 20992 89
imp 20993 216
= 239 1870
imp 20995 89
all 20996
imp 20997 89
= 2693 903
imp 5822 2806
imp 21000 89
imp 21001 89
imp 20999 21002
imp 21003 89
imp 21004 89
all 21005
imp 21006 89
imp 21007 89
all 21008
imp 21009 89
imp 21010 89
all 21011
imp 21012 89
imp 21013 89
all 21014
imp 21015 89
imp 20998 21016
imp 21017 89
imp 20994 21018
imp 21019 89
imp 20989 21020
imp 20958 21021
imp 20927 21022
all 21023
all 21024
all 21025
spec 2834 127 4391
spec 21026 112 21027
spec 20926 1 21028
spec 20795 17 21029
spec 20791 5 21030
mp 2868 21031 4391
mp 20728 21032 4391
mp 20706 21033 4391
mp 20681 4391 21034
intro 21035
gen 21036
mp 2870 20656 21037
intro 21038
dne 21039
mp 2991 4391 21040
intro 21041
imp 2759 191
imp 2796 2732
imp 21044 89
imp 21045 89
imp 2761 21046
imp 21047 89
imp 21048 89
all 21049
imp 21050 89
imp 21051 89
all 21052
imp 21053 89
imp 21054 89
all 21055
imp 21056 89
imp 21057 89
all 21058
imp 21059 89
imp 245 21060
imp 21061 89
imp 21043 21062
imp 21063 89
= 1 18
= 13 51
imp 5611 2113
imp 2045 2173
imp 21068 89
imp 21069 89
imp 1897 21070
imp 21071 89
imp 21072 89
imp 5617 21073
imp 21074 89
imp 21075 89
all 21076
imp 21077 89
imp 21078 89
all 21079
imp 21080 89
imp 21081 89
all 21082
imp 21083 89
imp 21084 89
all 21085
imp 21086 89
imp 5616 21087
imp 21088 89
imp 21067 21089
imp 21090 89
imp 5057 3348
imp 2021 20340
imp 21093 89
imp 21094 89
imp 5063 21095
imp 21096 89
imp 21097 89
all 21098
imp 21099 89
imp 21100 89
all 21101
imp 21102 89
imp 21103 89
all 21104
imp 21105 89
imp 21106 89
all 21107
imp 21108 89
imp 5062 21109
imp 21110 89
imp 21092 21111
imp 21112 89
imp 5087 7495
imp 21113 21114
imp 4178 191
imp 2265 8939
imp 21117 89
imp 21118 89
imp 4184 21119
imp 21120 89
imp 21121 89
all 21122
imp 21123 89
imp 21124 89
all 21125
imp 21126 89
imp 21127 89
all 21128
imp 21129 89
imp 21130 89
all 21131
imp 21132 89
imp 4183 21133
imp 21134 89
imp 21116 21135
imp 21136 89
imp 21137 104
imp 4205 21138
all 21139
= 3488 112
imp 21141 89
all 21142
imp 21143 89
imp 21144 400
= 113 525
imp 21146 89
all 21147
imp 21148 89
= 1986 584
imp 3915 2048
imp 21151 89
imp 21152 89
imp 21150 21153
imp 21154 89
imp 21155 89
all 21156
imp 21157 89
imp 21158 89
all 21159
imp 21160 89
imp 21161 89
all 21162
imp 21163 89
imp 21164 89
all 21165
imp 21166 89
imp 21149 21167
imp 21168 89
imp 21145 21169
imp 21170 89
imp 21144 191
imp 3915 2073
imp 21173 89
imp 21174 89
imp 21150 21175
imp 21176 89
imp 21177 89
all 21178
imp 21179 89
imp 21180 89
all 21181
imp 21182 89
imp 21183 89
all 21184
imp 21185 89
imp 21186 89
all 21187
imp 21188 89
imp 21149 21189
imp 21190 89
imp 21172 21191
imp 21192 89
imp 21193 104
imp 21171 21194
all 21195
all 21196
spec 2099 17 4391
spec 21197 17 21198
spec 21140 5 21199
spec 21115 51 21200
= 7 127
imp 21202 89
all 21203
imp 21204 89
imp 21205 3348
= 2634 127
imp 2143 20340
imp 21208 89
imp 21209 89
imp 21207 21210
imp 21211 89
imp 21212 89
all 21213
imp 21214 89
imp 21215 89
all 21216
imp 21217 89
imp 21218 89
all 21219
imp 21220 89
imp 21221 89
all 21222
imp 21223 89
imp 1504 21224
imp 21225 89
imp 21206 21226
imp 21227 89
subst 21228 112 17 4391 4391
mp 5638 21201 21229
spec 2861 17 4391
mp 21091 21230 21231
subst 5414 5 51 21232 5445
= 356 51
imp 2753 191
imp 2687 21235
imp 17727 191
imp 17700 21237
all 21238
spec 1975 112 4391
spec 21239 168 21240
spec 21236 1 21241
= 7 238
imp 21243 89
all 21244
imp 21245 89
subst 10179 112 17 4391 10276
spec 92 168 4391
subst 21246 17 112 21247 21248
mp 2866 21242 21249
mp 2932 21250 4391
subst 5448 1 0 21251 5523
subst 21234 0 1 21252 11337
subst 21066 51 5 21233 21253
subst 21065 8 51 21254 7736
imp 21246 2113
= 2693 127
imp 2729 2173
imp 21258 89
imp 21259 89
imp 2143 21260
imp 21261 89
imp 21262 89
imp 21257 21263
imp 21264 89
imp 21265 89
all 21266
imp 21267 89
imp 21268 89
all 21269
imp 21270 89
imp 21271 89
all 21272
imp 21273 89
imp 21274 89
all 21275
imp 21276 89
imp 16864 21277
imp 21278 89
imp 21256 21279
imp 21280 89
= 261 193
refl 168
law 21283
subst 21282 17 112 21247 21284
spec 2861 168 4391
subst 21281 168 261 21285 21286
subst 21064 51 8 21255 21287
mp 2991 4391 21288
intro 21289
mp 20631 21042 21290
intro 21291
dne 21292
mp 2991 4391 21293
intro 21294
= 13 0
imp 2628 191
imp 2265 5066
imp 21298 89
imp 21299 89
imp 2635 21300
imp 21301 89
imp 21302 89
all 21303
imp 21304 89
imp 21305 89
all 21306
imp 21307 89
imp 21308 89
all 21309
imp 21310 89
imp 21311 89
all 21312
imp 21313 89
imp 2633 21314
imp 21315 89
imp 21297 21316
imp 21317 89
imp 21318 191
imp 2628 21319
spec 21239 17 21240
spec 21320 5 21321
mp 1980 21322 4391
mp 2069 21323 4391
subst 5414 5 0 21324 5445
= 2 0
= 113 261
imp 21327 89
all 21328
imp 21329 89
imp 1504 20642
imp 2628 21331
= 3488 5
imp 21333 89
all 21334
imp 21335 89
imp 108 21336
imp 17700 21337
all 21338
spec 125 261 4391
spec 21339 17 21340
spec 21332 168 21341
mp 1980 21342 4391
spec 102 17 4391
mp 21330 21343 21344
mp 2866 21242 21345
mp 2932 21346 4391
subst 5448 1 0 21347 5523
add0 0
law 21349
subst 21326 0 1 21348 21350
subst 21296 0 5 21325 21351
subst 21065 8 0 21352 7736
= 2755 5
imp 21354 89
all 21355
imp 21356 89
imp 21357 2538
= 8 241
imp 21359 89
all 21360
imp 21361 89
= 2540 846
imp 2796 2598
imp 21364 89
imp 21365 89
imp 21363 21366
imp 21367 89
imp 21368 89
all 21369
imp 21370 89
imp 21371 89
all 21372
imp 21373 89
imp 21374 89
all 21375
imp 21376 89
imp 21377 89
all 21378
imp 21379 89
imp 21362 21380
imp 21381 89
imp 21358 21382
imp 21383 89
imp 21357 21384
spec 2621 261 4391
spec 21385 168 21386
= 2755 6
imp 21388 89
all 21389
imp 21390 89
imp 20642 21391
spec 175 261 4391
spec 21392 17 21393
mp 1980 21394 4391
mp 2937 21387 21395
subst 21064 0 8 21353 21396
mp 2991 4391 21397
intro 21398
mp 20630 21295 21399
intro 21400
dne 21401
intro 21402
intro 21403
gen 21404
gen 21405
gen 21406
gen 21407
mp 2997 20629 21408
intro 21409
spec 1678 1 4391
* 52 51
= 21412 1
+ 5 0
= 21414 5
+ 17 0
= 21416 17
= 2168 5
imp 21418 21091
imp 1691 21419
imp 1778 21420
imp 1778 21421
imp 21417 21422
= 7302 112
imp 17832 89
imp 524 21425
imp 21426 89
imp 21427 89
imp 424 21428
imp 21429 89
imp 21430 89
all 21431
imp 21432 89
imp 21433 89
all 21434
imp 21435 89
imp 524 5237
imp 21437 89
imp 21438 89
imp 424 21439
imp 21440 89
imp 21441 89
all 21442
imp 21443 89
imp 21444 89
all 21445
imp 21446 89
imp 5057 2113
imp 2659 2173
imp 21449 89
imp 21450 89
imp 2021 21451
imp 21452 89
imp 21453 89
imp 5063 21454
imp 21455 89
imp 21456 89
all 21457
imp 21458 89
imp 21459 89
all 21460
imp 21461 89
imp 21462 89
all 21463
imp 21464 89
imp 21465 89
all 21466
imp 21467 89
imp 5062 21468
imp 21469 89
imp 21448 21470
imp 21471 89
imp 2169 21472
imp 1691 21473
imp 21447 21474
imp 21436 21475
imp 21424 21476
all 21477
+ 127 0
= 21479 127
imp 4178 2113
imp 517 2173
imp 21482 89
imp 21483 89
imp 2265 21484
imp 21485 89
imp 21486 89
imp 4184 21487
imp 21488 89
imp 21489 89
all 21490
imp 21491 89
imp 21492 89
all 21493
imp 21494 89
imp 21495 89
all 21496
imp 21497 89
imp 21498 89
all 21499
imp 21500 89
imp 4183 21501
imp 21502 89
imp 21481 21503
imp 21504 89
imp 2169 21505
imp 1691 21506
imp 2589 21507
imp 2143 21508
imp 21480 21509
all 21510
all 21511
imp 4102 2113
imp 930 2173
imp 21514 89
imp 21515 89
imp 3915 21516
imp 21517 89
imp 21518 89
imp 4108 21519
imp 21520 89
imp 21521 89
all 21522
imp 21523 89
imp 21524 89
all 21525
imp 21526 89
imp 21527 89
all 21528
imp 21529 89
imp 21530 89
all 21531
imp 21532 89
imp 4107 21533
imp 21534 89
imp 21513 21535
imp 21536 89
imp 2169 21537
imp 553 21538
imp 1924 21539
imp 2565 21540
imp 4060 21541
all 21542
all 21543
all 21544
imp 4441 1789
imp 4473 1836
imp 21547 89
imp 21548 89
imp 1830 21549
imp 21550 89
imp 21551 89
imp 4449 21552
imp 21553 89
imp 21554 89
all 21555
imp 21556 89
imp 21557 89
all 21558
imp 21559 89
imp 21560 89
all 21561
imp 21562 89
imp 21563 89
all 21564
imp 21565 89
imp 4447 21566
imp 21567 89
imp 21546 21568
imp 21569 89
imp 1926 21570
imp 553 21571
imp 2045 21572
imp 1897 21573
imp 5617 21574
all 21575
all 21576
all 21577
all 21578
imp 851 1789
imp 894 1839
imp 21581 89
imp 21582 89
imp 859 21583
imp 21584 89
imp 21585 89
all 21586
imp 21587 89
imp 21588 89
all 21589
imp 21590 89
imp 21591 89
all 21592
imp 21593 89
imp 21594 89
all 21595
imp 21596 89
imp 857 21597
imp 21598 89
imp 21580 21599
imp 21600 89
imp 1926 21601
imp 553 21602
imp 1924 21603
imp 2021 21604
imp 20142 21605
all 21606
all 21607
all 21608
all 21609
all 21610
spec 2111 5 4391
spec 21611 5 21612
spec 21579 51 21613
spec 21545 0 21614
spec 21512 1 21615
spec 21478 1 21616
spec 21423 51 21617
add0 5
law 21619
mp 21415 21618 21620
mp 1638 21621 4391
mp 1638 21622 4391
mp 1212 21623 4391
* 5 51
* 21625 51
= 21626 1
spec 53 1 4391
= 21626 52
refl 21412
law 21630
subst 21629 52 1 21628 21631
subst 21627 52 1 21628 21632
mp 21413 21624 21633
mp 5607 4391 21634
intro 21635
gen 21636
mp 1677 21411 21637
intro 21638
dne 21639
gen 21640
mp 2862 21410 21641
intro 21642
imp 1900 994
imp 21644 89
imp 21645 89
imp 424 21646
imp 21647 89
imp 21648 89
all 21649
imp 21650 89
imp 21651 89
all 21652
imp 21653 89
imp 21654 89
all 21655
spec 1678 127 4391
imp 17124 20299
imp 17154 20311
imp 21659 89
imp 21660 89
imp 17142 21661
imp 21662 89
imp 21663 89
imp 17131 21664
imp 21665 89
imp 21666 89
all 21667
imp 21668 89
imp 21669 89
all 21670
imp 21671 89
imp 21672 89
all 21673
imp 21674 89
imp 21675 89
all 21676
imp 21677 89
imp 17129 21678
imp 21679 89
imp 21658 21680
imp 21681 89
= 10174 0
imp 17210 21683
* 59 18129
= 21685 17
imp 21686 89
imp 553 21687
imp 21688 89
imp 21689 89
imp 3564 21690
imp 21691 89
imp 21692 89
imp 17243 21693
imp 21694 89
imp 21695 89
imp 17216 21696
imp 21697 89
imp 21698 89
all 21699
imp 21700 89
imp 21701 89
all 21702
imp 21703 89
imp 21704 89
all 21705
imp 21706 89
imp 21707 89
all 21708
imp 21709 89
imp 17215 21710
imp 21711 89
imp 21684 21712
imp 21713 89
imp 20891 20021
* 59 18155
= 21716 17
imp 21717 89
imp 553 21718
imp 21719 89
imp 21720 89
imp 20863 21721
imp 21722 89
imp 21723 89
imp 3529 21724
imp 21725 89
imp 21726 89
imp 20897 21727
imp 21728 89
imp 21729 89
all 21730
imp 21731 89
imp 21732 89
all 21733
imp 21734 89
imp 21735 89
all 21736
imp 21737 89
imp 21738 89
all 21739
imp 21740 89
imp 20896 21741
imp 21742 89
imp 21715 21743
imp 21744 89
* 241 1
* 527 21746
* 21747 2540
* 609 17
= 21748 21749
+ 19673 1
= 21751 3597
imp 21752 89
all 21753
imp 21754 89
+ 3602 19672
= 17 21756
imp 21757 89
all 21758
imp 21759 89
imp 21760 89
imp 21755 21761
imp 21762 89
imp 21763 89
imp 20537 21764
imp 21765 89
imp 21766 89
imp 424 21767
imp 21768 89
imp 21769 89
all 21770
imp 21771 89
imp 21772 89
all 21773
imp 21774 89
+ 19700 1
= 21776 2883
imp 21777 89
all 21778
imp 21779 89
+ 2888 19699
= 17 21781
imp 21782 89
all 21783
imp 21784 89
imp 21785 89
imp 21780 21786
imp 21787 89
imp 21788 89
imp 2880 21789
imp 21790 89
imp 21791 89
imp 424 21792
imp 21793 89
imp 21794 89
all 21795
imp 21796 89
imp 21797 89
all 21798
imp 21799 89
+ 19729 1
= 21801 2704
imp 21802 89
all 21803
imp 21804 89
+ 2709 19728
= 17 21806
imp 21807 89
all 21808
imp 21809 89
imp 21810 89
imp 21805 21811
imp 21812 89
imp 21813 89
imp 2701 21814
imp 21815 89
imp 21816 89
imp 424 21817
imp 21818 89
imp 21819 89
all 21820
imp 21821 89
imp 21822 89
all 21823
imp 21824 89
+ 526 241
= 21826 609
+ 609 526
= 21828 846
* 394 525
s 21830
+ 21831 1
= 21832 2771
imp 21833 89
all 21834
imp 21835 89
+ 2776 21830
= 17 21837
imp 21838 89
all 21839
imp 21840 89
imp 21841 89
imp 21836 21842
imp 21843 89
imp 21844 89
imp 2768 21845
imp 21846 89
imp 21847 89
imp 424 21848
imp 21849 89
imp 21850 89
all 21851
imp 21852 89
imp 21853 89
all 21854
imp 21855 89
imp 2880 7197
imp 21857 89
imp 21858 89
imp 424 21859
imp 21860 89
imp 21861 89
all 21862
imp 21863 89
imp 21864 89
all 21865
imp 21866 89
* 21749 1
* 21868 2797
= 21869 19672
= 5777 846
imp 21871 89
all 21872
imp 21873 89
= 2797 0
imp 21874 21875
= 847 1870
imp 21877 89
all 21878
imp 21879 89
= 6428 903
+ 584 407
* 59 21882
= 21883 17
imp 21884 89
imp 553 21885
imp 21886 89
imp 21887 89
imp 6453 21888
imp 21889 89
imp 21890 89
imp 5822 21891
imp 21892 89
imp 21893 89
imp 21881 21894
imp 21895 89
imp 21896 89
all 21897
imp 21898 89
imp 21899 89
all 21900
imp 21901 89
imp 21902 89
all 21903
imp 21904 89
imp 21905 89
all 21906
imp 21907 89
imp 21880 21908
imp 21909 89
imp 21876 21910
imp 21911 89
imp 21870 21912
imp 21867 21913
imp 21825 21914
imp 21856 21915
imp 21829 21916
+ 846 609
= 21918 1870
* 903 608
s 21920
+ 21921 1
= 21922 3539
imp 21923 89
all 21924
imp 21925 89
+ 3544 21920
= 17 21927
imp 21928 89
all 21929
imp 21930 89
imp 21931 89
imp 21926 21932
imp 21933 89
imp 21934 89
imp 3536 21935
imp 21936 89
imp 21937 89
imp 424 21938
imp 21939 89
imp 21940 89
all 21941
imp 21942 89
imp 21943 89
all 21944
imp 21945 89
imp 2701 6493
imp 21947 89
imp 21948 89
imp 424 21949
imp 21950 89
imp 21951 89
all 21952
imp 21953 89
imp 21954 89
all 21955
imp 21956 89
= 20306 19699
= 11440 1870
imp 21959 89
all 21960
imp 21961 89
= 13093 0
imp 21962 21963
= 2403 1051
imp 21965 89
all 21966
imp 21967 89
= 6635 710
+ 955 584
* 59 21970
= 21971 17
imp 21972 89
imp 553 21973
imp 21974 89
imp 21975 89
imp 6660 21976
imp 21977 89
imp 21978 89
imp 11484 21979
imp 21980 89
imp 21981 89
imp 21969 21982
imp 21983 89
imp 21984 89
all 21985
imp 21986 89
imp 21987 89
all 21988
imp 21989 89
imp 21990 89
all 21991
imp 21992 89
imp 21993 89
all 21994
imp 21995 89
imp 21968 21996
imp 21997 89
imp 21964 21998
imp 21999 89
imp 21958 22000
imp 21957 22001
imp 17154 22002
imp 21946 22003
imp 21919 22004
all 22005
+ 1870 846
= 22007 1051
imp 2768 6700
imp 22009 89
imp 22010 89
imp 424 22011
imp 22012 89
imp 22013 89
all 22014
imp 22015 89
imp 22016 89
all 22017
imp 22018 89
= 11590 1051
imp 22020 89
all 22021
imp 22022 89
= 18129 0
imp 22023 22024
= 1052 394
imp 22026 89
all 22027
imp 22028 89
= 11908 867
+ 393 955
* 59 22031
= 22032 17
imp 22033 89
imp 553 22034
imp 22035 89
imp 22036 89
imp 11933 22037
imp 22038 89
imp 22039 89
imp 11634 22040
imp 22041 89
imp 22042 89
imp 22030 22043
imp 22044 89
imp 22045 89
all 22046
imp 22047 89
imp 22048 89
all 22049
imp 22050 89
imp 22051 89
all 22052
imp 22053 89
imp 22054 89
all 22055
imp 22056 89
imp 22029 22057
imp 22058 89
imp 22025 22059
imp 22060 89
imp 21686 22061
imp 22019 22062
imp 3564 22063
imp 17243 22064
imp 22008 22065
all 22066
all 22067
= 11090 394
imp 22069 89
all 22070
imp 22071 89
= 18155 0
imp 22072 22073
= 395 903
imp 22075 89
all 22076
imp 22077 89
= 12095 2421
+ 902 393
* 59 22080
= 22081 17
imp 22082 89
imp 553 22083
imp 22084 89
imp 22085 89
imp 12120 22086
imp 22087 89
imp 22088 89
imp 11134 22089
imp 22090 89
imp 22091 89
imp 22079 22092
imp 22093 89
imp 22094 89
all 22095
imp 22096 89
imp 22097 89
all 22098
imp 22099 89
imp 22100 89
all 22101
imp 22102 89
imp 22103 89
all 22104
imp 22105 89
imp 22078 22106
imp 22107 89
imp 22074 22108
imp 22109 89
imp 21717 22110
imp 553 22111
imp 20863 22112
imp 3529 22113
imp 20897 22114
all 22115
all 22116
all 22117
= 3713 903
imp 22119 89
all 22120
imp 22121 89
imp 22122 1789
= 3076 710
imp 22124 89
all 22125
imp 22126 89
= 13370 1071
imp 13395 1836
imp 22129 89
imp 22130 89
imp 3759 22131
imp 22132 89
imp 22133 89
imp 22128 22134
imp 22135 89
imp 22136 89
all 22137
imp 22138 89
imp 22139 89
all 22140
imp 22141 89
imp 22142 89
all 22143
imp 22144 89
imp 22145 89
all 22146
imp 22147 89
imp 22127 22148
imp 22149 89
imp 22123 22150
imp 22151 89
imp 1926 22152
imp 553 22153
imp 6453 22154
imp 5822 22155
imp 21881 22156
all 22157
all 22158
all 22159
all 22160
= 1861 710
= 7843 525
imp 22163 89
all 22164
imp 22165 89
imp 22166 1789
= 853 867
imp 22168 89
all 22169
imp 22170 89
= 858 455
imp 7888 1839
imp 22173 89
imp 22174 89
imp 22172 22175
imp 22176 89
imp 22177 89
all 22178
imp 22179 89
imp 22180 89
all 22181
imp 22182 89
imp 22183 89
all 22184
imp 22185 89
imp 22186 89
all 22187
imp 22188 89
imp 22171 22189
imp 22190 89
imp 22167 22191
imp 22192 89
imp 1926 22193
imp 553 22194
imp 1924 22195
imp 11484 22196
imp 22162 22197
all 22198
all 22199
all 22200
all 22201
all 22202
spec 2111 609 4391
spec 22203 526 22204
spec 22161 2540 22205
spec 22118 241 22206
spec 22068 21749 22207
spec 22006 527 22208
spec 21917 21746 22209
= 21828 1
+ 526 240
s 22212
+ 609 525
s 22214
= 22215 193
refl 22213
law 22217
subst 22216 22212 608 4391 22218
+ 240 525
+ 51 22220
+ 51 22221
= 1 22215
= 22215 1
+ 22221 51
+ 525 608
+ 51 22226
+ 22227 51
= 22228 1
+ 22220 51
+ 51 22230
+ 22226 51
+ 51 22232
= 22233 356
= 22232 1
+ 240 7225
+ 525 356
+ 51 853
= 22237 22238
+ 608 8
+ 5 4443
= 22240 22241
all 22242
spec 34 240 4391
spec 22243 51 22244
spec 22239 525 22245
+ 240 7256
+ 525 7261
= 22248 853
refl 22247
law 22250
subst 22249 7256 7225 7260 22251
+ 22226 1
+ 525 4443
= 22253 22254
+ 608 5
+ 22256 1
= 22257 22240
all 22258
spec 23 240 4391
spec 22259 525 22260
spec 22255 51 22261
subst 22235 22247 22236 22252 22262
subst 22235 22236 22221 22246 22263
refl 22231
law 22265
subst 22234 22230 22221 22264 22266
+ 22227 1
+ 51 22253
= 22268 22269
+ 51 5
+ 22271 1
+ 51 8
= 22272 22273
all 22274
spec 23 51 4391
spec 22275 22220 22276
spec 22270 51 22277
subst 22229 22231 22222 22267 22278
s 22221
= 1 22228
+ 22221 0
s 22282
+ 22227 0
s 22284
= 22285 193
add0 22221
law 22287
refl 22283
law 22289
subst 22286 22282 22221 22288 22290
addS 22221 0
law 22292
subst 22229 22283 22280 22291 22293
refl 22225
law 22295
subst 22281 22225 22280 22294 22296
= 22214 1
+ 7225 240
+ 7227 525
= 22300 1
+ 51 13093
+ 51 18129
= 22303 356
spec 7258 240 7259
refl 22302
law 22306
subst 22304 13093 22220 22305 22307
+ 7227 1
+ 51 4443
= 22309 22310
spec 22275 525 22276
spec 22311 240 22312
subst 22301 22302 22221 22308 22313
+ 1 525
= 22214 22315
refl 22212
law 22317
subst 22316 526 7225 7280 22318
subst 22298 22299 22221 22314 22319
subst 22216 22212 22221 22320 22218
subst 22224 22280 22225 22297 22321
subst 22224 22225 22222 22279 22322
subst 22223 22213 22222 22323 22218
+ 51 240
+ 7225 22325
+ 7227 7225
= 22327 1
+ 525 22325
+ 51 22329
+ 608 7225
+ 51 22331
= 22332 356
= 22331 1
+ 608 356
= 22335 22310
+ 407 8
+ 5 4586
= 22337 22338
all 22339
spec 34 525 4391
spec 22340 51 22341
spec 22336 240 22342
subst 22334 22302 22221 22308 22343
refl 22330
law 22345
subst 22333 22329 22221 22344 22346
spec 22311 22325 22312
subst 22328 22330 22222 22347 22348
+ 7225 241
+ 7227 526
= 22351 22309
= 526 1
+ 240 51
= 853 22315
spec 15 240 4391
spec 22355 51 22356
= 1 7256
= 7256 1
+ 240 0
s 22360
= 7265 193
add0 240
law 22363
refl 22361
law 22365
subst 22362 22360 240 22364 22366
addS 240 0
law 22368
subst 22359 22361 241 22367 22369
refl 22354
law 22371
subst 22358 22354 241 22370 22372
subst 22353 22354 22325 22357 22373
refl 22350
law 22375
subst 22352 241 22325 22374 22376
+ 1 526
= 21828 22378
refl 21826
law 22380
subst 22379 526 7225 7280 22381
subst 22211 22350 22326 22377 22382
subst 22211 22326 22222 22349 22383
subst 22211 22222 22213 22324 22384
subst 22211 22213 609 22219 22385
mp 21827 22210 22386
imp 490 5365
imp 22388 89
imp 22389 89
imp 424 22390
imp 22391 89
imp 22392 89
all 22393
imp 22394 89
imp 22395 89
all 22396
imp 22397 89
* 394 112
s 22399
+ 22400 1
= 22401 2771
imp 22402 89
all 22403
imp 22404 89
+ 2776 22399
= 17 22406
imp 22407 89
all 22408
imp 22409 89
imp 22410 89
imp 22405 22411
imp 22412 89
imp 22413 89
imp 2768 22414
imp 22415 89
imp 22416 89
imp 424 22417
imp 22418 89
imp 22419 89
all 22420
imp 22421 89
imp 22422 89
all 22423
imp 22424 89
imp 22398 22425
spec 1674 608 4391
spec 22426 17 22427
mp 2021 22428 4391
mp 21825 22387 22429
imp 1994 4656
imp 22431 89
imp 22432 89
imp 424 22433
imp 22434 89
imp 22435 89
all 22436
imp 22437 89
imp 22438 89
all 22439
imp 22440 89
* 1051 112
s 22442
+ 22443 1
= 22444 2704
imp 22445 89
all 22446
imp 22447 89
+ 2709 22442
= 17 22449
imp 22450 89
all 22451
imp 22452 89
imp 22453 89
imp 22448 22454
imp 22455 89
imp 22456 89
imp 2701 22457
imp 22458 89
imp 22459 89
imp 424 22460
imp 22461 89
imp 22462 89
all 22463
imp 22464 89
imp 22465 89
all 22466
imp 22467 89
imp 22441 22468
spec 1674 525 4391
spec 22469 5 22470
mp 2045 22471 4391
mp 21800 22430 22472
imp 1869 4513
imp 22474 89
imp 22475 89
imp 424 22476
imp 22477 89
imp 22478 89
all 22479
imp 22480 89
imp 22481 89
all 22482
imp 22483 89
+ 18778 1
= 22485 2883
imp 22486 89
all 22487
imp 22488 89
+ 2888 18777
= 17 22490
imp 22491 89
all 22492
imp 22493 89
imp 22494 89
imp 22489 22495
imp 22496 89
imp 22497 89
imp 2880 22498
imp 22499 89
imp 22500 89
imp 424 22501
imp 22502 89
imp 22503 89
all 22504
imp 22505 89
imp 22506 89
all 22507
imp 22508 89
imp 22484 22509
spec 1674 240 4391
spec 22510 1 22511
mp 21654 22512 4391
mp 21775 22473 22513
* 21749 527
* 22515 2797
= 22516 1
* 5 21746
* 22518 127
* 526 22519
* 527 1
* 22521 112
* 241 22522
+ 22520 22523
* 17 527
* 22525 240
* 609 22526
* 21749 5
* 22528 127
* 526 22529
+ 22527 22530
= 22531 1
* 526 17
+ 22533 16662
* 609 112
+ 22535 17021
* 193 112
= 22536 22537
= 1 22214
subst 22539 22212 608 4391 22318
subst 13127 608 22212 22540 13129
= 22536 1
+ 15312 16554
+ 17 22543
+ 17 22544
* 22213 17
* 22215 112
= 1 22547
= 22547 1
* 22222 17
+ 51 22227
* 22551 112
= 22552 1
* 22221 17
+ 16748 22554
* 22227 112
+ 18237 22556
= 22557 1
+ 17 22554
+ 112 22556
= 22560 113
= 22556 1
* 22220 17
+ 16748 22563
* 22226 112
+ 18237 22565
= 22566 1
+ 17 22563
+ 112 22565
= 22569 113
= 22565 1
* 240 17
+ 22572 11882
+ 7212 12478
= 22574 1
+ 15312 11882
+ 7220 12478
+ 7220 1
= 22577 22578
spec 7289 17 7290
refl 22576
law 22581
subst 22579 11882 16554 22580 22582
+ 1 12478
= 22574 22584
* 525 1
= 22586 16501
spec 66 240 4391
spec 22587 17 22588
refl 22573
law 22590
subst 22585 22572 15312 22589 22591
subst 22575 22576 22543 22583 22592
* 22226 1
+ 22586 7287
= 22594 22595
* 22256 1
+ 7287 59
= 22597 22598
all 22599
spec 80 240 4391
spec 22600 525 22601
spec 22596 17 22602
subst 22571 22573 22543 22593 22603
refl 22568
law 22605
subst 22570 22563 22543 22604 22606
+ 1 22565
= 22566 22608
refl 22564
law 22610
subst 22609 16748 17 5525 22611
subst 22567 22568 22544 22607 22612
* 22227 1
+ 55 22594
= 22614 22615
* 22271 1
+ 55 59
= 22617 22618
all 22619
spec 80 51 4391
spec 22620 22220 22621
spec 22616 17 22622
subst 22562 22564 22544 22613 22623
refl 22559
law 22625
subst 22561 22554 22544 22624 22626
+ 1 22556
= 22557 22628
refl 22555
law 22630
subst 22629 16748 17 5525 22631
subst 22558 22559 22545 22627 22632
* 22551 1
+ 55 22614
= 22634 22635
spec 22620 22221 22621
spec 22636 17 22637
subst 22553 22555 22545 22633 22638
= 22547 3413
refl 22546
law 22641
subst 22640 22213 22222 22323 22642
subst 22549 22550 22545 22639 22643
subst 22548 22546 22545 22644 22642
+ 17 16554
+ 17 15312
+ 22646 22647
+ 112 16329
+ 22649 7221
= 22650 1
+ 16554 22647
+ 17 22652
+ 16329 7221
+ 112 22654
= 22655 113
= 22654 1
+ 16554 15312
+ 17 22658
+ 16329 7220
+ 112 22660
= 22661 113
+ 16329 1
+ 1 16329
= 22663 22664
spec 15 16554 4391
spec 22665 15312 22666
refl 22659
law 22668
subst 22662 22658 22543 22667 22669
+ 16329 113
+ 112 22663
= 22671 22672
* 127 407
+ 22674 8
+ 22674 1
+ 5 22676
= 22675 22677
all 22678
spec 34 16554 4391
spec 22679 17 22680
spec 22673 15312 22681
subst 22657 22659 22544 22670 22682
refl 22653
law 22684
subst 22656 22652 22544 22683 22685
+ 22649 1
= 22687 22672
spec 13217 16554 13218
spec 22688 22647 22689
subst 22651 22653 22545 22686 22690
+ 22646 16662
+ 22649 17021
= 22693 22687
= 17021 1
* 22325 17
* 7225 112
= 22697 1
+ 16748 22572
+ 18237 7212
= 22700 1
+ 17 22572
= 7217 113
refl 22702
law 22704
subst 22703 22572 15312 22589 22705
+ 1 7212
= 22700 22707
refl 22699
law 22709
subst 22708 16748 17 5525 22710
subst 22701 22702 22647 22706 22711
* 7225 1
+ 55 22586
= 22713 22714
spec 22620 240 22621
spec 22715 17 22716
subst 22698 22699 22647 22712 22717
= 17021 3413
refl 16662
law 22720
subst 22719 241 22325 22374 22721
subst 22695 22696 22647 22718 22722
refl 22692
law 22724
subst 22694 16662 22647 22723 22725
+ 1 17021
= 22536 22727
= 22535 1
* 7225 17
* 7227 112
= 22731 1
+ 16748 11882
+ 18237 12478
= 22734 1
+ 17 11882
+ 112 12478
= 22737 113
refl 22736
law 22739
subst 22738 11882 16554 22580 22740
= 22734 22584
refl 22733
law 22743
subst 22742 16748 17 5525 22744
subst 22735 22736 22646 22741 22745
* 7227 1
+ 55 7287
= 22747 22748
spec 22620 525 22621
spec 22749 17 22750
subst 22732 22733 22646 22746 22751
= 22535 3413
refl 22533
law 22754
subst 22753 526 7225 7280 22755
subst 22729 22730 22646 22752 22756
refl 22534
law 22758
subst 22728 22533 22646 22757 22759
subst 22542 22692 22648 22726 22760
subst 22542 22648 22545 22691 22761
subst 22542 22545 22546 22645 22762
subst 22538 22212 608 22541 22763
* 609 1
+ 22765 22530
= 22766 22536
= 1 22526
+ 525 241
= 22769 608
imp 20801 1789
imp 894 21549
imp 22772 89
imp 22773 89
imp 20807 22774
imp 22775 89
imp 22776 89
all 22777
imp 22778 89
imp 22779 89
all 22780
imp 22781 89
imp 22782 89
all 22783
imp 22784 89
imp 22785 89
all 22786
imp 22787 89
imp 20806 22788
imp 22789 89
imp 22771 22790
imp 22791 89
= 2403 407
imp 22793 89
all 22794
imp 22795 89
imp 22796 15691
= 4586 584
imp 22798 89
all 22799
imp 22800 89
= 4591 902
imp 4616 15703
imp 22803 89
imp 22804 89
imp 2448 22805
imp 22806 89
imp 22807 89
imp 22802 22808
imp 22809 89
imp 22810 89
all 22811
imp 22812 89
imp 22813 89
all 22814
imp 22815 89
imp 22816 89
all 22817
imp 22818 89
imp 22819 89
all 22820
imp 22821 89
imp 22801 22822
imp 22823 89
imp 22797 22824
imp 22825 89
+ 608 526
= 22827 407
= 3488 492
imp 22829 89
all 22830
imp 22831 89
+ 497 525
= 17 22833
imp 22834 89
all 22835
imp 22836 89
imp 22837 89
imp 22832 22838
imp 22839 89
imp 22840 89
imp 490 22841
imp 22842 89
imp 22843 89
imp 424 22844
imp 22845 89
imp 22846 89
all 22847
imp 22848 89
imp 22849 89
all 22850
imp 22851 89
* 70 240
= 22853 112
imp 21867 22854
imp 2021 22855
imp 22852 22856
imp 22828 22857
imp 22826 22858
= 1052 584
imp 22860 89
all 22861
imp 22862 89
imp 22863 15732
= 5295 955
imp 22865 89
all 22866
imp 22867 89
= 5300 483
imp 5325 15743
imp 22870 89
imp 22871 89
imp 1098 22872
imp 22873 89
imp 22874 89
imp 22869 22875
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
imp 22868 22889
imp 22890 89
imp 22864 22891
imp 22892 89
+ 407 609
= 22894 584
= 1784 905
imp 22896 89
all 22897
imp 22898 89
+ 910 608
= 17 22900
imp 22901 89
all 22902
imp 22903 89
imp 22904 89
imp 22899 22905
imp 22906 89
imp 22907 89
imp 901 22908
imp 22909 89
imp 22910 89
imp 424 22911
imp 22912 89
imp 22913 89
all 22914
imp 22915 89
imp 22916 89
all 22917
imp 22918 89
= 3350 127
imp 21957 22920
imp 517 22921
imp 22919 22922
imp 22895 22923
imp 22893 22924
all 22925
= 395 955
imp 22927 89
all 22928
imp 22929 89
imp 22930 15822
= 9759 393
imp 22932 89
all 22933
imp 22934 89
= 9764 409
imp 9789 15829
imp 22937 89
imp 22938 89
imp 482 22939
imp 22940 89
imp 22941 89
imp 22936 22942
imp 22943 89
imp 22944 89
all 22945
imp 22946 89
imp 22947 89
all 22948
imp 22949 89
imp 22950 89
all 22951
imp 22952 89
imp 22953 89
all 22954
imp 22955 89
imp 22935 22956
imp 22957 89
imp 22931 22958
imp 22959 89
+ 584 846
= 22961 955
imp 22019 10547
imp 930 22963
imp 1830 22964
imp 22962 22965
imp 22960 22966
all 22967
all 22968
= 3076 393
imp 22970 89
all 22971
imp 22972 89
= 407 0
imp 22973 22974
= 10297 902
imp 22976 89
all 22977
imp 22978 89
= 10302 1796
* 59 902
= 22981 17
imp 22982 89
imp 553 22983
imp 22984 89
imp 22985 89
imp 10327 22986
imp 22987 89
imp 22988 89
imp 3122 22989
imp 22990 89
imp 22991 89
imp 22980 22992
imp 22993 89
imp 22994 89
all 22995
imp 22996 89
imp 22997 89
all 22998
imp 22999 89
imp 23000 89
all 23001
imp 23002 89
imp 23003 89
all 23004
imp 23005 89
imp 22979 23006
imp 23007 89
imp 22975 23008
imp 23009 89
imp 553 1832
imp 4473 23011
imp 894 23012
imp 20807 23013
imp 23010 23014
all 23015
all 23016
all 23017
= 711 902
imp 23019 89
all 23020
imp 23021 89
imp 23022 1789
= 10581 483
imp 23024 89
all 23025
imp 23026 89
= 10586 721
imp 758 10614
imp 23029 89
imp 23030 89
imp 23028 23031
imp 23032 89
imp 23033 89
all 23034
imp 23035 89
imp 23036 89
all 23037
imp 23038 89
imp 23039 89
all 23040
imp 23041 89
imp 23042 89
all 23043
imp 23044 89
imp 23027 23045
imp 23046 89
imp 23023 23047
imp 23048 89
imp 4616 1927
imp 2448 23050
imp 22802 23051
imp 23049 23052
all 23053
all 23054
all 23055
all 23056
imp 10116 1789
imp 4758 1839
imp 23059 89
imp 23060 89
imp 10122 23061
imp 23062 89
imp 23063 89
all 23064
imp 23065 89
imp 23066 89
all 23067
imp 23068 89
imp 23069 89
all 23070
imp 23071 89
imp 23072 89
all 23073
imp 23074 89
imp 10121 23075
imp 23076 89
imp 23058 23077
imp 23078 89
= 1861 483
imp 1098 1928
imp 23080 23081
imp 23079 23082
all 23083
all 23084
all 23085
all 23086
all 23087
spec 1937 608 4391
spec 23088 525 23089
spec 23057 127 23090
spec 23018 241 23091
spec 22969 17 23092
spec 22926 5 23093
spec 22859 21746 23094
mp 22792 23095 4391
= 22827 1
subst 22539 22212 22221 22320 22318
= 22827 4443
refl 22769
law 23100
subst 23099 241 22325 22374 23101
subst 23097 22329 22221 22344 23102
subst 23097 22221 22212 23098 23103
subst 23097 22212 608 4391 23104
mp 22770 23096 23105
mp 2021 23106 4391
mp 2045 23107 4391
mp 21775 23108 22513
refl 22519
law 23110
subst 22768 22519 17 23109 23111
* 526 1
+ 22535 23113
= 23114 22536
= 1 22529
= 22212 608
imp 20832 10544
imp 20863 10551
imp 23119 89
imp 23120 89
imp 894 23121
imp 23122 89
imp 23123 89
imp 20839 23124
imp 23125 89
imp 23126 89
all 23127
imp 23128 89
imp 23129 89
all 23130
imp 23131 89
imp 23132 89
all 23133
imp 23134 89
imp 23135 89
all 23136
imp 23137 89
imp 20837 23138
imp 23139 89
imp 23118 23140
imp 23141 89
= 2403 846
imp 23143 89
all 23144
imp 23145 89
imp 23146 1789
= 847 584
imp 23148 89
all 23149
imp 23150 89
= 6428 902
imp 6453 1836
imp 23153 89
imp 23154 89
imp 2448 23155
imp 23156 89
imp 23157 89
imp 23152 23158
imp 23159 89
imp 23160 89
all 23161
imp 23162 89
imp 23163 89
all 23164
imp 23165 89
imp 23166 89
all 23167
imp 23168 89
imp 23169 89
all 23170
imp 23171 89
imp 23151 23172
imp 23173 89
imp 23147 23174
imp 23175 89
= 22214 407
* 21868 127
= 23178 112
imp 22484 23179
imp 21825 23180
imp 22852 23181
imp 23177 23182
imp 23176 23183
= 1052 1870
imp 23185 89
all 23186
imp 23187 89
imp 23188 15691
= 2403 955
imp 23190 89
all 23191
imp 23192 89
= 6635 483
imp 6660 15703
imp 23195 89
imp 23196 89
imp 1098 23197
imp 23198 89
imp 23199 89
imp 23194 23200
imp 23201 89
imp 23202 89
all 23203
imp 23204 89
imp 23205 89
all 23206
imp 23207 89
imp 23208 89
all 23209
imp 23210 89
imp 23211 89
all 23212
imp 23213 89
imp 23193 23214
imp 23215 89
imp 23189 23216
imp 23217 89
+ 846 608
= 23219 584
= 554 127
imp 22441 23221
imp 17154 23222
imp 22919 23223
imp 23220 23224
imp 23218 23225
all 23226
= 395 1051
imp 23228 89
all 23229
imp 23230 89
imp 23231 15732
= 1052 393
imp 23233 89
all 23234
imp 23235 89
= 11908 409
imp 11933 15743
imp 23238 89
imp 23239 89
imp 482 23240
imp 23241 89
imp 23242 89
imp 23237 23243
imp 23244 89
imp 23245 89
all 23246
imp 23247 89
imp 23248 89
all 23249
imp 23250 89
imp 23251 89
all 23252
imp 23253 89
imp 23254 89
all 23255
imp 23256 89
imp 23236 23257
imp 23258 89
imp 23232 23259
imp 23260 89
+ 1870 407
= 23262 955
imp 22398 3351
imp 3564 23264
imp 1830 23265
imp 23263 23266
imp 23261 23267
all 23268
all 23269
= 3076 394
imp 23271 89
all 23272
imp 23273 89
imp 23274 15822
= 395 902
imp 23276 89
all 23277
imp 23278 89
= 12095 1796
imp 12120 15829
imp 23281 89
imp 23282 89
imp 3122 23283
imp 23284 89
imp 23285 89
imp 23280 23286
imp 23287 89
imp 23288 89
all 23289
imp 23290 89
imp 23291 89
all 23292
imp 23293 89
imp 23294 89
all 23295
imp 23296 89
imp 23297 89
all 23298
imp 23299 89
imp 23279 23300
imp 23301 89
imp 23275 23302
imp 23303 89
imp 553 10547
imp 20863 23305
imp 894 23306
imp 20839 23307
imp 23304 23308
all 23309
all 23310
all 23311
= 711 903
imp 23313 89
all 23314
imp 23315 89
imp 23316 1789
= 3076 483
imp 23318 89
all 23319
imp 23320 89
= 13370 721
imp 758 22131
imp 23323 89
imp 23324 89
imp 23322 23325
imp 23326 89
imp 23327 89
all 23328
imp 23329 89
imp 23330 89
all 23331
imp 23332 89
imp 23333 89
all 23334
imp 23335 89
imp 23336 89
all 23337
imp 23338 89
imp 23321 23339
imp 23340 89
imp 23317 23341
imp 23342 89
imp 6453 1927
imp 2448 23344
imp 23152 23345
imp 23343 23346
all 23347
all 23348
all 23349
all 23350
spec 23088 526 23089
spec 23351 112 23352
spec 23312 240 23353
spec 23270 17 23354
spec 23227 527 23355
spec 23184 1 23356
mp 23142 23357 4391
mp 23117 23358 4391
mp 2021 23359 4391
mp 21800 23360 22472
mp 21654 23361 4391
refl 22522
law 23363
subst 23116 22522 17 23362 23364
subst 23115 17 22522 23365 22759
subst 22767 17 22519 23112 23366
subst 22532 22534 21749 22764 23367
* 1 3473
* 5 3036
* 1 23370
* 240 525
* 112 23372
* 5 23373
* 1 23374
* 5 7220
* 1 23376
* 1 15309
* 5 15311
* 1 23379
* 127 23372
* 5 23381
* 1 23382
* 5 16197
* 1 23384
+ 23383 23385
+ 23380 23386
+ 23378 23387
+ 23377 23388
+ 23375 23389
+ 23371 23390
+ 23369 23391
= 1 22531
+ 23375 23377
+ 23371 23394
+ 23369 23395
+ 23388 23396
* 5 15312
* 17 23372
* 5 23399
* 525 608
* 240 23401
* 17 23402
* 5 23403
* 17 19173
* 5 23405
+ 23404 23406
+ 23400 23407
+ 23398 23408
* 5 19223
* 17 16197
* 5 23411
* 127 23401
* 17 23413
* 5 23414
* 17 7233
* 5 23416
+ 23415 23417
+ 23412 23418
+ 23410 23419
+ 23409 23420
= 23421 1
+ 23377 23387
+ 23375 23423
+ 23371 23424
+ 23369 23425
+ 23378 23426
+ 23417 23408
+ 23415 23428
+ 23412 23429
+ 23410 23430
+ 23398 23431
= 23432 1
+ 23378 23425
+ 23369 23434
+ 23398 23430
+ 23410 23436
+ 23410 1
= 23437 23438
= 23436 1
+ 23378 23424
+ 23371 23441
+ 23398 23429
+ 23412 23443
+ 23412 1
= 23444 23445
= 23443 1
+ 23378 23423
+ 23375 23448
+ 23398 23428
+ 23415 23450
+ 23415 1
= 23451 23452
+ 23417 1
+ 23398 23454
+ 23398 1
+ 23417 23456
= 23455 23457
* 17 7220
+ 23459 8
+ 23459 1
+ 5 23461
= 23460 23462
all 23463
spec 34 23378 4391
spec 23464 23377 23465
spec 23458 23387 23466
refl 23449
law 23468
subst 23453 23448 23389 23467 23469
+ 23398 23452
+ 23415 23456
= 23471 23472
spec 23464 23375 23465
spec 23473 23423 23474
subst 23447 23449 23390 23470 23475
refl 23442
law 23477
subst 23446 23441 23390 23476 23478
+ 23398 23445
+ 23412 23456
= 23480 23481
spec 23464 23371 23465
spec 23482 23424 23483
subst 23440 23442 23391 23479 23484
refl 23435
law 23486
subst 23439 23434 23391 23485 23487
+ 23398 23438
+ 23410 23456
= 23489 23490
spec 23464 23369 23465
spec 23491 23425 23492
subst 23433 23435 23392 23488 23493
+ 23387 23396
+ 23378 23495
+ 23408 23420
+ 23398 23497
= 23498 23456
= 23497 1
+ 23377 23386
+ 23375 23501
+ 23371 23502
+ 23369 23503
+ 23380 23504
+ 23417 23407
+ 23415 23506
+ 23412 23507
+ 23410 23508
+ 23400 23509
= 23510 1
+ 23380 23503
+ 23369 23512
+ 23400 23508
+ 23410 23514
= 23515 23438
= 23514 1
+ 23380 23502
+ 23371 23518
+ 23400 23507
+ 23412 23520
= 23521 23445
= 23520 1
+ 23380 23501
+ 23375 23524
+ 23400 23506
+ 23415 23526
= 23527 23452
+ 23400 23454
+ 23400 1
+ 23417 23530
= 23529 23531
* 112 23401
* 17 23533
+ 23534 8
+ 23534 1
+ 5 23536
= 23535 23537
all 23538
spec 34 23380 4391
spec 23539 23377 23540
spec 23532 23386 23541
refl 23525
law 23543
subst 23528 23524 23423 23542 23544
+ 23400 23452
+ 23415 23530
= 23546 23547
spec 23539 23375 23540
spec 23548 23501 23549
subst 23523 23525 23424 23545 23550
refl 23519
law 23552
subst 23522 23518 23424 23551 23553
+ 23400 23445
+ 23412 23530
= 23555 23556
spec 23539 23371 23540
spec 23557 23502 23558
subst 23517 23519 23425 23554 23559
refl 23513
law 23561
subst 23516 23512 23425 23560 23562
+ 23400 23438
+ 23410 23530
= 23564 23565
spec 23539 23369 23540
spec 23566 23503 23567
subst 23511 23513 23426 23563 23568
+ 23386 23396
+ 23380 23570
+ 23407 23420
+ 23400 23572
= 23573 23530
= 23572 1
+ 23377 23385
+ 23375 23576
+ 23371 23577
+ 23369 23578
+ 23383 23579
+ 23417 23406
+ 23415 23581
+ 23412 23582
+ 23410 23583
+ 23404 23584
= 23585 1
+ 23383 23578
+ 23369 23587
+ 23404 23583
+ 23410 23589
= 23590 23438
= 23589 1
+ 23383 23577
+ 23371 23593
+ 23404 23582
+ 23412 23595
= 23596 23445
= 23595 1
+ 23383 23576
+ 23375 23599
+ 23404 23581
+ 23415 23601
= 23602 23452
+ 23404 23454
+ 23404 1
+ 23417 23605
= 23604 23606
* 608 407
* 525 23608
* 112 23609
* 17 23610
+ 23611 8
+ 23611 1
+ 5 23613
= 23612 23614
all 23615
spec 34 23383 4391
spec 23616 23377 23617
spec 23607 23385 23618
refl 23600
law 23620
subst 23603 23599 23501 23619 23621
+ 23404 23452
+ 23415 23605
= 23623 23624
spec 23616 23375 23617
spec 23625 23576 23626
subst 23598 23600 23502 23622 23627
refl 23594
law 23629
subst 23597 23593 23502 23628 23630
+ 23404 23445
+ 23412 23605
= 23632 23633
spec 23616 23371 23617
spec 23634 23577 23635
subst 23592 23594 23503 23631 23636
refl 23588
law 23638
subst 23591 23587 23503 23637 23639
+ 23404 23438
+ 23410 23605
= 23641 23642
spec 23616 23369 23617
spec 23643 23578 23644
subst 23586 23588 23504 23640 23645
+ 23385 23396
+ 23383 23647
+ 23406 23420
+ 23404 23649
= 23650 23605
= 23649 1
+ 23385 23395
+ 23369 23653
+ 23406 23419
+ 23410 23655
= 23656 23438
= 23655 1
+ 23385 23394
+ 23371 23659
+ 23406 23418
+ 23412 23661
= 23662 23445
= 23661 1
+ 23385 23377
+ 23375 23665
+ 23406 23417
+ 23415 23667
= 23668 23452
+ 23406 1
+ 1 23406
= 23670 23671
spec 15 23385 4391
spec 23672 23377 23673
refl 23666
law 23675
subst 23669 23665 23576 23674 23676
+ 23406 23452
+ 23415 23670
= 23678 23679
* 112 19226
* 17 23681
+ 23682 8
+ 23682 1
+ 5 23684
= 23683 23685
all 23686
spec 34 23385 4391
spec 23687 23375 23688
spec 23680 23377 23689
subst 23664 23666 23577 23677 23690
refl 23660
law 23692
subst 23663 23659 23577 23691 23693
+ 23406 23445
+ 23412 23670
= 23695 23696
spec 23687 23371 23688
spec 23697 23394 23698
subst 23658 23660 23578 23694 23699
refl 23654
law 23701
subst 23657 23653 23578 23700 23702
+ 23406 23438
+ 23410 23670
= 23704 23705
spec 23687 23369 23688
spec 23706 23395 23707
subst 23652 23654 23579 23703 23708
refl 23648
law 23710
subst 23651 23647 23579 23709 23711
+ 23407 1
+ 23404 23670
= 23713 23714
+ 23611 5
+ 23716 1
= 23717 23612
all 23718
spec 23 23383 4391
spec 23719 23385 23720
spec 23715 23396 23721
subst 23575 23648 23580 23712 23722
subst 23575 23580 23504 23646 23723
refl 23571
law 23725
subst 23574 23570 23504 23724 23726
+ 23408 1
+ 23400 23713
= 23728 23729
+ 23534 5
+ 23731 1
= 23732 23535
all 23733
spec 23 23380 4391
spec 23734 23386 23735
spec 23730 23396 23736
subst 23500 23571 23505 23727 23737
subst 23500 23505 23426 23569 23738
refl 23496
law 23740
subst 23499 23495 23426 23739 23741
+ 23409 1
+ 23398 23728
= 23743 23744
+ 23459 5
+ 23746 1
= 23747 23460
all 23748
spec 23 23378 4391
spec 23749 23387 23750
spec 23745 23396 23751
subst 23422 23496 23427 23742 23752
subst 23422 23427 23392 23494 23753
+ 23388 22523
+ 23409 22530
= 23756 23743
= 22530 1
+ 23369 23377
* 22325 23759
+ 23410 23417
* 7225 23761
= 23762 1
+ 23371 23375
+ 23759 23764
+ 23412 23415
+ 23761 23766
= 23767 1
+ 23377 23764
+ 23369 23769
+ 23417 23766
+ 23410 23771
= 23772 23438
= 23771 1
+ 23377 23375
+ 23371 23775
+ 23417 23415
+ 23412 23777
= 23778 23445
+ 1 23417
= 23454 23780
spec 15 23377 4391
spec 23781 23375 23782
refl 23776
law 23784
subst 23779 23775 23394 23783 23785
+ 23417 23445
+ 23412 23454
= 23787 23788
* 240 407
* 112 23790
* 17 23791
+ 23792 8
+ 23792 1
+ 5 23794
= 23793 23795
all 23796
spec 34 23377 4391
spec 23797 23371 23798
spec 23789 23375 23799
subst 23774 23776 23395 23786 23800
refl 23770
law 23802
subst 23773 23769 23395 23801 23803
+ 23761 1
+ 23410 23454
= 23805 23806
* 17 3036
+ 23808 5
+ 23809 1
+ 23808 8
= 23810 23811
all 23812
spec 23 23369 4391
spec 23813 23377 23814
spec 23807 23764 23815
subst 23768 23770 23396 23804 23816
* 51 23759
* 240 23759
+ 23818 23819
* 51 23761
* 525 23761
+ 23821 23822
= 23823 1
+ 23759 23819
+ 23761 23822
= 23826 23805
= 23822 1
* 240 23369
* 240 23377
+ 23829 23830
* 525 23410
* 525 23417
+ 23832 23833
= 23834 1
+ 23371 23830
+ 23412 23833
= 23837 23445
= 23833 1
* 240 23376
* 1 23840
* 525 23416
* 5 23842
= 23843 59
= 23842 1
* 240 7220
* 5 23846
* 525 7233
* 17 23848
= 23849 70
= 23848 1
* 3036 525
* 16197 1
* 127 22586
= 23853 23854
* 7245 1
* 240 59
= 23856 23857
all 23858
spec 86 112 4391
spec 23859 240 23860
spec 23855 525 23861
* 240 112
* 23863 525
* 525 127
* 23865 608
= 23866 7288
spec 22587 112 22588
refl 23864
law 23869
subst 23867 23863 3036 23868 23870
= 1 23866
* 23865 1
* 525 3680
= 23873 23874
* 608 5
* 23876 1
* 608 59
= 23877 23878
all 23879
spec 86 240 4391
spec 23880 112 23881
spec 23875 525 23882
subst 23872 23864 23846 23883 23870
subst 23851 23864 23852 23871 23884
subst 23851 23852 23373 23862 23885
refl 23847
law 23887
subst 23850 23846 23373 23886 23888
* 2372 7220
* 16554 1
* 17 22586
= 23891 23892
spec 15432 240 15433
spec 23893 7220 23894
* 7245 7220
* 11882 7233
* 1 7233
= 23897 23898
spec 22587 5 22588
refl 23896
law 23901
subst 23899 7245 2372 23900 23902
= 1 23897
* 11882 1
* 525 70
= 23905 23906
spec 23880 5 23881
spec 23907 7220 23908
subst 23904 23896 23840 23909 23902
subst 23845 23896 23890 23903 23910
subst 23845 23890 23847 23895 23911
subst 23845 23847 23374 23889 23912
refl 23841
law 23914
subst 23844 23840 23374 23913 23915
* 15660 23376
* 2199 1
* 5 22586
= 23918 23919
spec 85 240 15368
spec 23920 23376 23921
* 7246 23376
* 525 5
* 23924 23416
* 1 23416
= 23925 23926
spec 22587 1 22588
refl 23923
law 23929
subst 23927 7246 15660 23928 23930
= 1 23925
* 23924 1
* 525 59
= 23933 23934
spec 23880 1 23881
spec 23935 23376 23936
subst 23932 23923 23830 23937 23930
subst 23839 23923 23917 23931 23938
subst 23839 23917 23841 23922 23939
subst 23839 23841 23375 23916 23940
refl 23836
law 23942
subst 23838 23830 23375 23941 23943
+ 1 23833
= 23834 23945
= 23832 1
* 240 3473
* 1 23948
* 525 19223
* 5 23950
= 23951 59
= 23950 1
* 5 23863
* 17 23865
= 23955 70
refl 23954
law 23957
subst 23956 23863 3036 23868 23958
* 2372 112
spec 23893 112 23894
* 7245 112
* 11882 127
= 23963 15404
refl 23962
law 23965
subst 23964 7245 2372 23900 23966
= 1 23963
spec 23907 112 23908
subst 23968 23962 23948 23969 23966
subst 23953 23962 23960 23967 23970
subst 23953 23960 23954 23961 23971
subst 23953 23954 23370 23959 23972
refl 23949
law 23974
subst 23952 23948 23370 23973 23975
* 15660 3473
spec 23920 3473 23921
* 7246 3473
* 23924 19223
* 1 19223
= 23980 23981
refl 23979
law 23983
subst 23982 7246 15660 23928 23984
= 1 23980
spec 23935 3473 23936
subst 23986 23979 23829 23987 23984
subst 23947 23979 23977 23985 23988
subst 23947 23977 23949 23978 23989
subst 23947 23949 23371 23976 23990
refl 23831
law 23992
subst 23946 23829 23371 23991 23993
subst 23835 23836 23764 23944 23994
* 525 23438
+ 23832 22586
= 23996 23997
* 608 8
+ 23876 7287
= 23999 24000
all 24001
spec 74 240 4391
spec 24002 23369 24003
spec 23998 23377 24004
subst 23828 23831 23764 23995 24005
refl 23825
law 24007
subst 23827 23819 23764 24006 24008
+ 1 23822
= 23823 24010
= 23821 1
* 51 23369
* 51 23377
+ 24013 24014
* 51 23410
* 51 23417
+ 24016 24017
= 24018 1
+ 23369 24014
+ 23410 24017
= 24021 23438
spec 56 23377 4391
refl 24020
law 24024
subst 24022 24014 23377 24023 24025
+ 1 24017
= 24018 24027
spec 56 23369 4391
refl 24015
law 24030
subst 24028 24013 23369 24029 24031
subst 24019 24020 23759 24026 24032
* 51 23438
+ 24016 55
= 24034 24035
* 51 8
+ 357 55
= 24037 24038
all 24039
spec 74 51 4391
spec 24040 23369 24041
spec 24036 23377 24042
subst 24012 24015 23759 24033 24043
refl 23820
law 24045
subst 24011 23818 23759 24044 24046
subst 23824 23825 23765 24009 24047
spec 22715 23759 22716
subst 23763 23820 23765 24048 24049
subst 23763 23765 23396 23817 24050
* 22325 22522
* 7225 22529
= 24053 22713
= 22529 1
* 1 2199
+ 64 24056
* 24057 112
* 17 608
* 5 24059
+ 10394 24060
* 24061 127
= 24062 1
* 64 112
* 24056 112
+ 24064 24065
* 10394 127
* 24060 127
+ 24067 24068
= 24069 1
+ 23369 24065
+ 23410 24068
= 24072 23438
= 24068 1
* 2199 112
* 1 24075
* 24059 127
* 5 24077
= 24078 59
= 24077 1
* 5 7212
* 17 7214
= 24082 70
refl 24081
law 24084
subst 24083 7212 7220 7291 24085
* 24059 1
* 17 7287
= 24087 24088
spec 15432 525 15433
spec 24089 112 24090
subst 24080 24081 23376 24086 24091
refl 24076
law 24093
subst 24079 24075 23376 24092 24094
* 24060 1
* 5 24087
= 24096 24097
spec 85 2199 15368
spec 24098 112 24099
subst 24074 24076 23377 24095 24100
refl 24071
law 24102
subst 24073 24065 23377 24101 24103
+ 1 24068
= 24069 24105
spec 15419 112 15420
refl 24066
law 24108
subst 24106 24064 23369 24107 24109
subst 24070 24071 23759 24104 24110
* 24061 1
+ 15417 24096
= 24112 24113
+ 10395 5
* 24115 1
* 10395 1
+ 24117 59
= 24116 24118
all 24119
spec 80 64 4391
spec 24120 24056 24121
spec 24114 112 24122
subst 24063 24066 23759 24111 24123
= 22529 15404
= 22528 1
+ 5 2199
* 24127 1
+ 17 24059
* 24129 5
= 24130 1
+ 59 23918
* 24059 5
+ 69 24133
= 24134 1
+ 64 23918
+ 10394 24133
+ 10394 1
= 24137 24138
= 24133 1
* 5 16501
* 17 3003
= 24142 1
* 64 525
spec 15419 525 15420
* 69 608
= 24146 7288
refl 3350
law 24148
subst 24147 59 64 15396 24149
= 1 24146
spec 84 525 15434
subst 24151 3350 24141 24152 24149
subst 24143 3350 24144 24150 24153
subst 24143 24144 24056 24145 24154
* 17 23876
= 24156 70
spec 7289 1 7290
refl 23919
law 24159
subst 24157 22586 16501 24158 24160
spec 24089 1 24090
subst 24140 23919 24141 24161 24162
subst 24140 24141 24056 24155 24163
refl 24136
law 24165
subst 24139 23918 24056 24164 24166
+ 1 24133
= 24134 24168
refl 24132
law 24170
subst 24169 59 64 15396 24171
subst 24135 24136 24057 24167 24172
* 24129 1
+ 70 24087
= 24174 24175
spec 15654 2199 15655
spec 24176 1 24177
subst 24131 24132 24057 24173 24178
= 22528 64
= 21749 1
* 7225 5
* 7227 17
= 24183 1
+ 357 23924
* 608 17
+ 16748 24186
= 24187 1
+ 5 23924
+ 17 24186
= 24190 25
spec 7289 5 7290
refl 24189
law 24193
subst 24191 23924 2199 24192 24194
+ 1 24186
= 24187 24196
spec 56 5 4391
refl 24185
law 24199
subst 24197 357 5 24198 24200
subst 24188 24189 24127 24195 24201
spec 22749 5 22750
subst 24184 24185 24127 24202 24203
= 21749 15373
refl 527
law 24206
subst 24205 526 7225 7280 24207
subst 24181 24182 24127 24204 24208
refl 22521
law 24210
subst 24180 527 24127 24209 24211
subst 24126 24128 24057 24179 24212
subst 24125 22521 24057 24213 23364
subst 24055 24058 23759 24124 24214
refl 24052
law 24216
subst 24054 22522 23759 24215 24217
* 1 22529
= 22530 24219
refl 22523
law 24221
subst 24220 241 22325 22374 24222
subst 23758 24052 23760 24218 24223
subst 23758 23760 23396 24051 24224
refl 23755
law 24226
subst 23757 22523 23396 24225 24227
+ 1 22530
= 22531 24229
= 22527 1
+ 23378 23380
* 7225 24232
+ 23398 23400
* 7227 24234
= 24235 1
+ 24232 23386
+ 24234 1
+ 23398 23530
= 24238 24239
spec 23749 23380 23750
spec 24240 23386 24241
* 51 24232
* 525 24232
+ 24243 24244
* 51 24234
* 608 24234
+ 24246 24247
= 24248 1
+ 24232 24244
+ 24234 24247
= 24251 24238
= 24247 1
+ 23385 23383
spec 23672 23383 23673
* 525 23378
* 525 23380
+ 24256 24257
* 608 23398
* 608 23400
+ 24259 24260
= 24261 1
+ 23385 24257
+ 23406 24260
= 24264 23670
= 24260 1
* 525 23379
* 1 24267
* 608 23399
* 5 24269
= 24270 59
= 24269 1
* 525 15311
* 5 24273
* 608 23372
* 17 24275
= 24276 70
= 24275 1
* 127 15301
* 608 525
* 240 24280
= 24281 7246
spec 7289 240 7290
refl 24279
law 24284
subst 24282 15301 23372 24283 24285
* 16197 240
* 19173 1
* 240 7287
= 24288 24289
all 23935
spec 86 127 4391
spec 24291 525 24292
spec 24290 240 24293
* 23865 240
* 608 240
* 24296 525
= 24297 16501
spec 7289 127 7290
refl 24295
law 24300
subst 24298 23865 16197 24299 24301
= 1 24297
* 24296 1
* 608 7246
= 24304 24305
* 407 5
* 24307 1
* 407 59
= 24308 24309
all 24310
spec 86 525 4391
spec 24311 127 24312
spec 24306 240 24313
subst 24303 24295 24273 24314 24301
subst 24278 24295 24287 24302 24315
subst 24278 24287 24279 24294 24316
subst 24278 24279 23381 24286 24317
refl 24274
law 24319
subst 24277 24273 23381 24318 24320
* 2199 15311
spec 24089 15311 24090
* 23924 15311
* 24186 23372
* 1 23372
= 24325 24326
refl 24324
law 24328
subst 24327 23924 2199 24192 24329
= 1 24325
* 24186 1
* 608 70
= 24332 24333
spec 24311 5 24312
spec 24334 15311 24335
subst 24331 24324 24267 24336 24329
subst 24272 24324 24322 24330 24337
subst 24272 24322 24274 24323 24338
subst 24272 24274 23382 24321 24339
refl 24268
law 24341
subst 24271 24267 23382 24340 24342
* 16501 23379
* 3003 1
* 5 7287
= 24345 24346
spec 85 525 15368
spec 24347 23379 24348
* 22586 23379
* 23876 23399
* 1 23399
= 24351 24352
refl 24350
law 24354
subst 24353 22586 16501 24158 24355
= 1 24351
spec 24311 1 24312
spec 23879 23379 24358
subst 24357 24350 24257 24359 24355
subst 24266 24350 24344 24356 24360
subst 24266 24344 24268 24349 24361
subst 24266 24268 23383 24343 24362
refl 24263
law 24364
subst 24265 24257 23383 24363 24365
+ 1 24260
= 24261 24367
= 24259 1
* 525 15309
* 1 24370
* 608 15312
* 5 24372
= 24373 59
= 24372 1
* 5 23865
* 17 24296
= 24377 70
refl 24376
law 24379
subst 24378 23865 16197 24299 24380
* 2199 127
spec 24089 127 24090
* 23924 127
* 24186 240
= 24385 15660
refl 24384
law 24387
subst 24386 23924 2199 24192 24388
= 1 24385
spec 24334 127 24335
subst 24390 24384 24370 24391 24388
subst 24375 24384 24382 24389 24392
subst 24375 24382 24376 24383 24393
subst 24375 24376 23384 24381 24394
refl 24371
law 24396
subst 24374 24370 23384 24395 24397
* 16501 15309
spec 24347 15309 24348
* 22586 15309
* 23876 15312
* 1 15312
= 24402 24403
refl 24401
law 24405
subst 24404 22586 16501 24158 24406
= 1 24402
spec 23879 15309 24358
subst 24408 24401 24256 24409 24406
subst 24369 24401 24399 24407 24410
subst 24369 24399 24371 24400 24411
subst 24369 24371 23385 24398 24412
refl 24258
law 24414
subst 24368 24256 23385 24413 24415
subst 24262 24263 24254 24366 24416
* 608 23456
+ 24259 7287
= 24418 24419
* 407 8
+ 24307 8120
= 24421 24422
all 24423
spec 74 525 4391
spec 24424 23378 24425
spec 24420 23380 24426
subst 24253 24258 24254 24417 24427
subst 24253 24254 23386 24255 24428
refl 24250
law 24430
subst 24252 24244 23386 24429 24431
+ 1 24247
= 24248 24433
= 24246 1
* 51 23378
* 51 23380
+ 24436 24437
* 51 23398
* 51 23400
+ 24439 24440
= 24441 1
+ 23378 24437
+ 23398 24440
= 24444 23456
spec 56 23380 4391
refl 24443
law 24447
subst 24445 24437 23380 24446 24448
+ 1 24440
= 24441 24450
spec 56 23378 4391
refl 24438
law 24453
subst 24451 24436 23378 24452 24454
subst 24442 24443 24232 24449 24455
* 51 23456
+ 24439 55
= 24457 24458
spec 24040 23378 24041
spec 24459 23380 24460
subst 24435 24438 24232 24456 24461
refl 24245
law 24463
subst 24434 24243 24232 24462 24464
subst 24249 24250 24237 24432 24465
spec 22749 24232 22750
subst 24236 24245 24237 24466 24467
subst 24236 24237 23388 24242 24468
* 7225 22519
* 7227 22526
= 24471 22747
= 22526 1
* 1 2372
+ 64 24474
* 24475 127
* 5 16554
+ 10394 24477
* 24478 240
= 24479 1
* 64 127
* 24474 127
+ 24481 24482
* 10394 240
* 24477 240
+ 24484 24485
= 24486 1
+ 23378 24482
+ 23398 24485
= 24489 23456
= 24485 1
* 2372 127
* 1 24492
* 16554 240
* 5 24494
= 24495 59
= 24494 1
* 5 15300
* 17 15301
= 24499 70
spec 22587 127 22588
refl 24498
law 24502
subst 24500 15300 15311 24501 24503
spec 23893 127 23894
subst 24497 24498 23379 24504 24505
refl 24493
law 24507
subst 24496 24492 23379 24506 24508
* 24477 1
* 5 23891
= 24510 24511
spec 85 2372 15368
spec 24512 127 24513
subst 24491 24493 23380 24509 24514
refl 24488
law 24516
subst 24490 24482 23380 24515 24517
+ 1 24485
= 24486 24519
spec 15419 127 15420
refl 24483
law 24522
subst 24520 24481 23378 24521 24523
subst 24487 24488 24232 24518 24524
* 24478 1
+ 15417 24510
= 24526 24527
spec 24120 24474 24121
spec 24528 127 24529
subst 24480 24483 24232 24525 24530
= 22526 15660
= 22525 1
+ 1 15660
* 5 24534
* 17 24127
= 24536 1
* 5 15660
+ 59 24538
* 17 2199
+ 69 24540
= 24541 1
+ 64 24538
+ 10394 24540
= 24544 24138
= 24540 1
* 64 240
spec 15419 240 15420
* 69 525
= 24549 16501
refl 554
law 24551
subst 24550 59 64 15396 24552
= 1 24549
spec 84 240 15434
subst 24554 554 24538 24555 24552
subst 24546 554 24547 24553 24556
subst 24546 24547 24474 24548 24557
refl 24543
law 24559
subst 24545 24538 24474 24558 24560
+ 1 24540
= 24541 24562
refl 24539
law 24564
subst 24563 59 64 15396 24565
subst 24542 24543 24475 24561 24566
* 112 8
+ 148 1234
= 24568 24569
all 24570
spec 74 5 4391
spec 24571 1 24572
spec 72 15660 24573
subst 24537 24539 24475 24567 24574
= 22525 70
= 527 1
* 22325 1
= 24182 1
+ 55 7246
= 24185 1
+ 1 7246
= 24189 8
refl 24582
law 24584
subst 24583 7246 15660 23928 24585
+ 1 23924
= 24185 24587
spec 56 1 4391
refl 24580
law 24590
subst 24588 55 1 24589 24591
subst 24581 24582 24534 24586 24592
spec 22715 1 22716
subst 24579 24580 24534 24593 24594
= 527 64
refl 21746
law 24597
subst 24596 241 22325 22374 24598
subst 24577 24578 24534 24595 24599
refl 22518
law 24601
subst 24576 21746 24534 24600 24602
subst 24533 24535 24475 24575 24603
subst 24532 22518 24475 24604 23111
subst 24473 24476 24232 24531 24605
refl 24470
law 24607
subst 24472 22519 24232 24606 24608
* 1 22526
= 22527 24610
refl 22520
law 24612
subst 24611 526 7225 7280 24613
subst 24231 24470 24233 24609 24614
subst 24231 24233 23388 24469 24615
refl 22524
law 24617
subst 24230 22520 23388 24616 24618
subst 22532 23755 23397 24228 24619
subst 22532 23397 23392 23754 24620
subst 23393 22524 23392 24621 24618
* 5 23372
* 1 24623
+ 24624 24056
+ 24474 24625
+ 64 24626
* 24627 13142
* 17 23401
* 5 24629
+ 24630 24060
+ 24477 24631
+ 10394 24632
+ 127 240
* 24633 24634
= 24635 1
+ 23369 23378
+ 24637 23425
+ 23410 23398
+ 24639 23430
= 24640 1
+ 24639 1
= 24642 23490
spec 23813 23378 23814
spec 24643 23425 24644
subst 24641 23435 23392 23488 24645
* 64 13142
* 24626 13142
+ 24647 24648
* 10394 24634
* 24632 24634
+ 24650 24651
= 24652 1
+ 24637 24648
+ 24639 24651
= 24655 24642
= 24651 1
+ 23371 23380
+ 24658 23502
+ 23412 23400
+ 24660 23507
= 24661 1
+ 24660 1
= 24663 23556
* 112 19173
* 17 24665
+ 24666 5
+ 24667 1
+ 24666 8
= 24668 24669
all 24670
spec 23 23371 4391
spec 24671 23380 24672
spec 24664 23502 24673
subst 24662 23519 23425 23554 24674
* 24474 13142
* 24625 13142
+ 24676 24677
* 24477 24634
* 24631 24634
+ 24679 24680
= 24681 1
+ 24658 24677
+ 24660 24680
= 24684 24663
= 24680 1
+ 23375 23383
+ 24687 23576
+ 23415 23404
+ 24689 23581
= 24690 1
+ 24689 1
= 24692 23624
* 240 23608
* 112 24694
* 17 24695
+ 24696 5
+ 24697 1
+ 24696 8
= 24698 24699
all 24700
spec 23 23375 4391
spec 24701 23383 24702
spec 24693 23576 24703
subst 24691 23600 23502 23622 24704
* 24624 13142
* 24056 13142
+ 24706 24707
* 24630 24634
* 24060 24634
+ 24709 24710
= 24711 1
+ 24687 24707
+ 24689 24710
= 24714 24692
= 24710 1
* 24056 127
+ 24065 24717
* 24060 240
+ 24068 24719
= 24720 1
+ 23377 24717
+ 23417 24719
= 24723 23454
= 24719 1
* 1 24382
* 24059 240
* 5 24727
= 24728 59
= 24727 1
subst 24730 24376 23384 24381 24383
refl 24726
law 24732
subst 24729 24382 23384 24731 24733
spec 24098 127 24099
subst 24725 24726 23385 24734 24735
refl 24722
law 24737
subst 24724 24717 23385 24736 24738
+ 1 24719
= 24720 24740
refl 24718
law 24742
subst 24741 24065 23377 24101 24743
subst 24721 24722 23576 24739 24744
* 24060 128
+ 24068 24096
= 24746 24747
* 17 16374
* 24749 8
* 24749 5
* 24749 1
+ 24751 24752
= 24750 24753
all 24754
spec 74 24056 4391
spec 24755 112 24756
spec 24748 127 24757
subst 24716 24718 23576 24745 24758
refl 24713
law 24760
subst 24715 24707 23576 24759 24761
+ 1 24710
= 24711 24763
= 24709 1
* 24624 112
* 24624 127
+ 24766 24767
* 24630 127
* 24630 240
+ 24769 24770
= 24771 1
+ 23375 24767
+ 23415 24770
= 24774 23452
= 24770 1
* 24623 127
* 1 24777
* 24629 240
* 5 24779
= 24780 59
= 24779 1
* 23372 127
* 5 24783
* 23401 240
* 17 24785
= 24786 70
= 24785 1
* 240 16197
* 525 19173
= 24790 1
* 15311 525
* 23372 1
* 240 22586
= 24793 24794
spec 24291 240 24292
spec 24795 525 24796
* 15300 525
* 15301 608
= 24799 7288
refl 24798
law 24801
subst 24800 15300 15311 24501 24802
= 1 24799
* 15301 1
* 525 7246
= 24805 24806
spec 23880 127 23881
spec 24807 525 24808
subst 24804 24798 24789 24809 24802
subst 24791 24798 24792 24803 24810
subst 24791 24792 23381 24797 24811
* 240 23865
* 525 24296
= 24814 22586
refl 24813
law 24816
subst 24815 23865 16197 24299 24817
* 23401 1
* 525 7287
= 24819 24820
spec 23880 525 23881
spec 24821 127 24822
subst 24788 24813 24789 24818 24823
subst 24788 24789 23381 24812 24824
refl 24784
law 24826
subst 24787 24783 23381 24825 24827
* 24629 1
* 17 24819
= 24829 24830
spec 15432 23372 15433
spec 24831 127 24832
subst 24782 24784 23382 24828 24833
refl 24778
law 24835
subst 24781 24777 23382 24834 24836
* 24630 1
* 5 24829
= 24838 24839
spec 85 24623 15368
spec 24840 127 24841
subst 24776 24778 23383 24837 24842
refl 24773
law 24844
subst 24775 24767 23383 24843 24845
+ 1 24770
= 24771 24847
= 24769 1
* 24623 112
* 1 24850
* 24629 127
* 5 24852
= 24853 59
= 24852 1
* 23372 112
* 5 24856
* 23401 127
* 17 24858
= 24859 70
= 24858 1
* 240 7212
* 525 7214
= 24863 22586
refl 24862
law 24865
subst 24864 7212 7220 7291 24866
spec 24821 112 24822
subst 24861 24862 23846 24867 24868
subst 24861 23846 23373 23886 24869
refl 24857
law 24871
subst 24860 24856 23373 24870 24872
spec 24831 112 24832
subst 24855 24857 23374 24873 24874
refl 24851
law 24876
subst 24854 24850 23374 24875 24877
spec 24840 112 24841
subst 24849 24851 23375 24878 24879
refl 24768
law 24881
subst 24848 24766 23375 24880 24882
subst 24772 24773 24687 24846 24883
* 24630 128
+ 24769 24838
= 24885 24886
* 112 23608
* 17 24888
* 24889 8
* 24889 5
* 24889 1
+ 24891 24892
= 24890 24893
all 24894
spec 74 24624 4391
spec 24895 112 24896
spec 24887 127 24897
subst 24765 24768 24687 24884 24898
refl 24708
law 24900
subst 24764 24706 24687 24899 24901
subst 24712 24713 24688 24762 24902
* 24631 1
+ 24838 24096
= 24904 24905
+ 24889 5
* 24907 1
+ 24892 59
= 24908 24909
all 24910
spec 80 24624 4391
spec 24911 24056 24912
spec 24906 13142 24913
subst 24686 24708 24688 24903 24914
subst 24686 24688 23502 24705 24915
refl 24683
law 24917
subst 24685 24677 23502 24916 24918
+ 1 24680
= 24681 24920
= 24679 1
* 24474 112
+ 24923 24482
* 24477 127
+ 24925 24485
= 24926 1
+ 23371 24482
+ 23412 24485
= 24929 23445
refl 24928
law 24931
subst 24930 24482 23380 24515 24932
= 24926 24519
= 24925 1
* 1 23960
* 16554 127
* 5 24937
= 24938 59
= 24937 1
subst 24940 23954 23370 23959 23961
refl 24936
law 24942
subst 24939 23960 23370 24941 24943
spec 24512 112 24513
subst 24935 24936 23371 24944 24945
refl 24924
law 24947
subst 24934 24923 23371 24946 24948
subst 24927 24928 24658 24933 24949
* 24477 128
+ 24925 24510
= 24951 24952
* 17 16329
* 24954 8
* 24954 5
* 24954 1
+ 24956 24957
= 24955 24958
all 24959
spec 74 24474 4391
spec 24960 112 24961
spec 24953 127 24962
subst 24922 24924 24658 24950 24963
refl 24678
law 24965
subst 24921 24676 24658 24964 24966
subst 24682 24683 24659 24919 24967
* 24632 1
+ 24510 24904
= 24969 24970
+ 24954 5
* 24972 1
+ 24957 59
= 24973 24974
all 24975
spec 80 24474 4391
spec 24976 24625 24977
spec 24971 13142 24978
subst 24657 24678 24659 24968 24979
subst 24657 24659 23425 24675 24980
refl 24654
law 24982
subst 24656 24648 23425 24981 24983
+ 1 24651
= 24652 24985
= 24650 1
+ 24064 24481
+ 24067 24484
= 24989 1
+ 23369 24481
+ 23410 24484
= 24992 23438
refl 24991
law 24994
subst 24993 24481 23378 24521 24995
+ 1 24484
= 24989 24997
refl 24988
law 24999
subst 24998 24064 23369 24107 25000
subst 24990 24991 24637 24996 25001
* 10394 128
+ 24067 15417
= 25003 25004
* 10395 8
* 10395 5
+ 25007 24117
= 25006 25008
all 25009
spec 74 64 4391
spec 25010 112 25011
spec 25005 127 25012
subst 24987 24988 24637 25002 25013
refl 24649
law 25015
subst 24986 24647 24637 25014 25016
subst 24653 24654 24638 24984 25017
* 24633 1
+ 15417 24969
= 25019 25020
spec 24120 24626 24121
spec 25021 13142 25022
subst 24636 24649 24638 25018 25023
subst 24636 24638 23392 24646 25024
* 24627 2540
* 24633 2797
= 25027 25019
= 402 14476
spec 15 127 4391
spec 25029 112 25030
refl 25026
law 25032
subst 25028 2540 13142 25031 25033
* 1 2797
= 22516 25035
= 22515 1
* 24127 24534
* 24129 24127
= 25039 1
+ 24475 24625
+ 24478 1
+ 24477 1
+ 10394 25043
= 25042 25044
+ 24115 1
+ 10395 8
= 25046 25047
all 25048
spec 23 64 4391
spec 25049 24474 25050
spec 25045 24625 25051
* 2199 24534
+ 24535 25053
* 24059 24127
+ 24536 25055
= 25056 1
+ 24475 25053
+ 24478 25055
= 25059 25042
= 25055 1
+ 24056 24624
+ 24060 1
+ 1 24060
= 25063 25064
spec 15 24056 4391
spec 25065 24624 25066
* 2199 15660
+ 23918 25068
* 24059 2199
+ 24133 25070
= 25071 1
+ 24056 25068
+ 24060 25070
= 25074 25063
= 25070 1
* 5 24326
* 5 23401
* 17 25078
= 25079 1
* 64 23372
spec 15419 23372 15420
* 59 23372
* 69 23401
* 1 23401
= 25084 25085
refl 25083
law 25087
subst 25086 59 64 15396 25088
= 1 25084
spec 84 23372 15434
subst 25090 25083 25077 25091 25088
subst 25080 25083 25081 25089 25092
subst 25080 25081 24624 25082 25093
* 525 15660
* 5 25095
* 608 2199
* 17 25097
= 25098 70
= 25097 1
* 1 15301
* 5 24280
= 25102 59
refl 25101
law 25104
subst 25103 15301 23372 24283 25105
* 16501 240
spec 24347 240 24348
* 22586 240
* 23876 525
= 25110 16501
refl 25109
law 25112
subst 25111 22586 16501 24158 25113
= 1 25110
spec 23879 240 24358
subst 25115 25109 25095 25116 25113
subst 25100 25109 25107 25114 25117
subst 25100 25107 25101 25108 25118
subst 25100 25101 24326 25106 25119
refl 25096
law 25121
subst 25099 25095 24326 25120 25122
spec 24089 15660 24090
subst 25076 25096 25077 25123 25124
subst 25076 25077 24624 25094 25125
refl 25073
law 25127
subst 25075 25068 24624 25126 25128
+ 1 25070
= 25071 25130
refl 25069
law 25132
subst 25131 23918 24056 24164 25133
subst 25072 25073 25062 25129 25134
* 24059 8
+ 24133 24087
= 25136 25137
* 16374 8
* 16374 5
* 16374 1
+ 25140 25141
= 25139 25142
all 25143
spec 74 2199 4391
spec 25144 1 25145
spec 25138 15660 25146
subst 25061 25069 25062 25135 25147
subst 25061 25062 24625 25067 25148
refl 25058
law 25150
subst 25060 25053 24625 25149 25151
+ 1 25055
= 25056 25153
refl 25054
law 25155
subst 25154 24535 24475 24575 25156
subst 25057 25058 25041 25152 25157
spec 24176 24534 24177
subst 25040 25054 25041 25158 25159
subst 25040 25041 24627 25052 25160
* 24127 21746
* 24129 527
= 25163 24174
refl 25162
law 25165
subst 25164 21746 24534 24600 25166
* 1 527
= 22515 25168
refl 21747
law 25170
subst 25169 527 24127 24209 25171
subst 25037 25162 25038 25167 25172
subst 25037 25038 24627 25161 25173
refl 21748
law 25175
subst 25036 21747 24627 25174 25176
subst 22517 25026 24628 25034 25177
subst 22517 24628 23392 25025 25178
subst 22517 23392 22524 24622 25179
subst 22517 22524 21749 23368 25180
mp 21750 22514 25181
mp 21745 4391 25182
intro 25183
gen 25184
mp 21656 21657 25185
intro 25186
dne 25187
mp 21714 4391 25188
intro 25189
gen 25190
mp 21656 21657 25191
intro 25192
dne 25193
mp 21682 4391 25194
intro 25195
gen 25196
mp 21656 21657 25197
intro 25198
dne 25199
intro 25200
intro 25201
intro 25202
gen 25203
gen 25204
gen 25205
gen 25206
gen 25207
mp 2835 21643 25208
intro 25209
intro 20056
mp 2539 4391 25211
spec 181 5 4391
imp 108 16858
imp 1942 25214
spec 16867 1 16868
spec 25215 5 25216
mp 186 25217 4391
mp 204 25218 4391
mp 4054 25213 25219
intro 25220
dne 25221
intro 25222
mp 2616 25212 25223
intro 25224
intro 25225
gen 25226
gen 25227
mp 2622 25210 25228
intro 25229
= 0 364
imp 25231 89
all 25232
imp 25233 89
imp 25234 89
imp 362 25235
imp 25236 89
= 0 329
imp 25238 89
all 25239
imp 25240 89
imp 25241 89
imp 327 25242
imp 25243 89
= 847 240
imp 25245 89
all 25246
imp 25247 89
imp 25248 400
= 402 407
imp 25250 89
all 25251
imp 25252 89
= 408 393
imp 894 562
imp 25255 89
imp 25256 89
imp 25254 25257
imp 25258 89
imp 25259 89
all 25260
imp 25261 89
imp 25262 89
all 25263
imp 25264 89
imp 25265 89
all 25266
imp 25267 89
imp 25268 89
all 25269
imp 25270 89
imp 25253 25271
imp 25272 89
imp 25249 25273
imp 25274 89
imp 588 975
all 25276
all 25277
imp 25278 625
imp 25279 89
imp 25280 89
imp 424 25281
imp 25282 89
imp 25283 89
all 25284
imp 25285 89
imp 25286 89
all 25287
imp 25288 89
imp 25289 638
imp 25290 89
imp 25291 89
imp 25275 25292
imp 25293 89
imp 25294 89
all 25295
imp 25296 89
imp 25297 89
all 25298
imp 25299 89
= 0 660
imp 25301 89
all 25302
imp 25303 89
imp 25304 89
imp 658 25305
imp 25306 89
imp 25307 89
imp 25300 25308
imp 25309 89
imp 25310 89
imp 25244 25311
imp 25312 89
imp 25313 89
all 25314
imp 25315 89
imp 25316 89
all 25317
imp 25318 89
imp 1050 25319
all 25320
imp 25321 89
imp 25237 25322
imp 25323 89
imp 25324 89
imp 25237 25325
imp 25326 89
imp 25327 89
all 25328
imp 25329 89
spec 2533 0 4391
* 51 0
s 25332
= 356 25333
imp 25334 89
all 25335
imp 25336 89
* 1 25333
+ 25338 0
= 0 25339
imp 25340 89
all 25341
imp 25342 89
imp 25343 89
imp 25337 25344
imp 25345 89
* 261 0
s 25347
= 169 25348
imp 25349 89
all 25350
imp 25351 89
* 1 25348
+ 25353 17
= 0 25354
imp 25355 89
all 25356
imp 25357 89
imp 25358 89
imp 25352 25359
imp 25360 89
* 652 0
s 25362
= 651 25363
imp 25364 89
all 25365
imp 25366 89
* 1 25363
+ 25368 18
= 0 25369
imp 25370 89
all 25371
imp 25372 89
imp 25373 89
imp 25367 25374
imp 25375 89
imp 25376 89
imp 3281 25377
imp 25378 89
imp 25379 89
imp 25361 25380
imp 25381 89
imp 25382 89
all 25383
imp 25384 89
imp 25385 89
all 25386
imp 25387 89
imp 1050 25388
all 25389
imp 25390 89
imp 25346 25391
imp 25392 89
imp 25393 89
imp 25346 25394
imp 25395 89
spec 25328 0 4391
spec 1216 25332 4391
mp 25337 4391 25398
* 0 25333
+ 25400 0
= 0 25401
spec 25341 0 4391
= 1 25401
= 25401 1
+ 0 0
+ 1 0
= 25401 25407
= 25400 1
* 0 51
spec 49 51 4391
= 25400 48
= 25333 193
mul0 51
law 25414
refl 25333
law 25416
subst 25413 25332 0 25415 25417
refl 25400
law 25419
subst 25412 25333 51 25418 25420
subst 25409 25410 0 25411 25421
refl 25401
law 25423
subst 25408 25400 0 25422 25424
subst 25405 25406 0 21350 25425
subst 25404 25401 0 25426 25424
mp 25402 25403 25427
intro 25428
mp 25343 25399 25429
intro 25430
mp 25346 4391 25431
spec 181 1 4391
imp 97 186
imp 1197 25434
all 25215
spec 125 193 4391
spec 25436 0 25437
spec 25435 1 25438
mp 1050 25439 4391
mp 97 25440 20053
mp 180 25433 25441
intro 25442
dne 25443
intro 25444
gen 25445
mp 25390 25432 25446
intro 25447
mp 25393 25432 25448
intro 25449
mp 25396 25397 25450
intro 25451
mp 25330 25331 25452
intro 25453
gen 25454
gen 25455
mp 2537 25230 25456
intro 25457
= 51 417
imp 25459 89
all 25460
imp 25461 89
imp 25462 89
imp 416 25463
imp 25464 89
= 51 300
imp 25466 89
all 25467
imp 25468 89
imp 25469 89
imp 298 25470
imp 25471 89
s 15309
+ 25473 1
= 25474 435
imp 25475 89
all 25476
imp 25477 89
+ 440 15309
= 51 25479
imp 25480 89
all 25481
imp 25482 89
imp 25483 89
imp 25478 25484
imp 25485 89
imp 25472 25486
imp 1197 25487
all 25488
all 25489
imp 25465 89
imp 25490 25491
imp 25492 89
imp 25493 89
imp 25465 25494
imp 25495 89
imp 25496 89
all 25497
imp 25498 89
spec 2399 51 4391
* 51 51
s 25501
= 412 25502
imp 25503 89
all 25504
imp 25505 89
* 1 25502
+ 25507 51
= 51 25508
imp 25509 89
all 25510
imp 25511 89
imp 25512 89
imp 25506 25513
imp 25514 89
* 168 51
s 25516
= 7 25517
imp 25518 89
all 25519
imp 25520 89
* 1 25517
+ 25522 5
= 51 25523
imp 25524 89
all 25525
imp 25526 89
imp 25527 89
imp 25521 25528
imp 25529 89
s 3473
+ 25531 1
* 433 51
s 25533
= 25532 25534
imp 25535 89
all 25536
imp 25537 89
* 1 25534
+ 25539 3473
= 51 25540
imp 25541 89
all 25542
imp 25543 89
imp 25544 89
imp 25538 25545
imp 25546 89
imp 25530 25547
imp 1197 25548
all 25549
all 25550
imp 25515 89
imp 25551 25552
imp 25553 89
imp 25554 89
imp 25515 25555
imp 25556 89
spec 25497 51 4391
+ 411 0
= 25559 25502
spec 25504 0 4391
= 25559 1
+ 51 51
= 1 25502
= 25502 1
= 1 25563
= 25563 1
s 11335
= 25568 193
refl 25568
law 25570
subst 25569 11335 51 11337 25571
addS 51 0
law 25573
subst 25567 25568 411 25572 25574
refl 25563
law 25576
subst 25566 25563 411 25575 25577
= 25502 193
spec 56 51 4391
refl 25502
law 25581
subst 25579 25501 51 25580 25582
subst 25565 411 25563 25578 25583
subst 25564 25502 25563 25584 25582
+ 25563 0
add0 25563
law 25587
= 25559 25407
refl 25559
law 25590
subst 25589 411 25563 25578 25591
subst 25562 25586 25563 25588 25592
subst 25562 25563 25502 25585 25593
mp 25560 25561 25594
intro 25595
mp 25506 4391 25596
* 0 25502
+ 25598 51
= 51 25599
spec 25510 0 4391
= 1 25599
= 25599 1
+ 0 51
spec 3 51 4391
+ 1 51
= 25599 25606
= 25598 1
* 0 25563
spec 49 25563 4391
= 25598 48
refl 25598
law 25612
subst 25611 25502 25563 25584 25613
subst 25608 25609 0 25610 25614
refl 25599
law 25616
subst 25607 25598 0 25615 25617
subst 25603 25604 51 25605 25618
subst 25602 25599 51 25619 25617
mp 25600 25601 25620
intro 25621
mp 25512 25597 25622
intro 25623
mp 25515 4391 25624
= 2 17
imp 25626 89
all 25627
imp 25628 89
= 372 0
imp 25630 89
all 25631
imp 25632 89
imp 97 16858
imp 25633 25634
spec 16867 0 16868
spec 25635 5 25636
mp 1197 25637 4391
spec 97 5 4391
mp 25629 25638 25639
mp 4054 25213 25640
intro 25641
dne 25642
intro 25643
intro 25644
gen 25645
gen 25646
mp 25551 4391 25647
mp 25515 25648 25624
intro 25649
mp 25554 25625 25650
intro 25651
mp 25557 25558 25652
intro 25653
mp 25499 25500 25654
intro 25655
gen 25656
mp 2402 25458 25657
intro 25658
imp 2155 9115
imp 25660 89
imp 25661 89
imp 371 25662
imp 25663 89
imp 25664 89
all 25665
imp 25666 89
imp 25667 89
all 25668
imp 25669 89
= 1784 0
imp 25671 89
all 25672
imp 25673 89
imp 25674 400
= 2 608
imp 25676 89
all 25677
imp 25678 89
= 2115 955
imp 1830 2268
imp 25681 89
imp 25682 89
imp 25680 25683
imp 25684 89
imp 25685 89
all 25686
imp 25687 89
imp 25688 89
all 25689
imp 25690 89
imp 25691 89
all 25692
imp 25693 89
imp 25694 89
all 25695
imp 25696 89
imp 25679 25697
imp 25698 89
imp 25675 25699
imp 25700 89
imp 1197 3256
all 25702
all 25703
imp 25704 1680
imp 25705 89
imp 25706 89
imp 424 25707
imp 25708 89
imp 25709 89
all 25710
imp 25711 89
imp 25712 89
all 25713
imp 25714 89
imp 25715 638
imp 25716 89
imp 25717 89
imp 25701 25718
imp 25719 89
imp 25720 89
all 25721
imp 25722 89
imp 25723 89
all 25724
imp 25725 89
imp 25726 1018
imp 25727 89
imp 25728 89
imp 25670 25729
imp 25730 89
imp 25731 89
all 25732
imp 25733 89
imp 25734 89
all 25735
imp 2353 679
all 25737
imp 25738 89
imp 2349 25739
imp 25740 89
imp 25741 89
imp 371 25742
imp 25743 89
imp 25744 89
all 25745
imp 25746 89
imp 25747 89
all 25748
imp 25749 89
imp 2155 11236
imp 25751 89
imp 25752 89
imp 371 25753
imp 25754 89
imp 25755 89
all 25756
imp 25757 89
imp 25758 89
all 25759
imp 25760 89
= 847 0
imp 25762 89
all 25763
imp 25764 89
imp 25765 400
= 2 407
imp 25767 89
all 25768
imp 25769 89
= 2115 393
imp 894 2268
imp 25772 89
imp 25773 89
imp 25771 25774
imp 25775 89
imp 25776 89
all 25777
imp 25778 89
imp 25779 89
all 25780
imp 25781 89
imp 25782 89
all 25783
imp 25784 89
imp 25785 89
all 25786
imp 25787 89
imp 25770 25788
imp 25789 89
imp 25766 25790
imp 25791 89
imp 1197 975
all 25793
all 25794
imp 25795 1680
imp 25796 89
imp 25797 89
imp 424 25798
imp 25799 89
imp 25800 89
all 25801
imp 25802 89
imp 25803 89
all 25804
imp 25805 89
imp 25806 638
imp 25807 89
imp 25808 89
imp 25792 25809
imp 25810 89
imp 25811 89
all 25812
imp 25813 89
imp 25814 89
all 25815
imp 25816 89
imp 25817 1018
imp 25818 89
imp 25819 89
imp 25761 25820
imp 25821 89
imp 25822 89
all 25823
imp 25824 89
imp 25825 89
all 25826
imp 25827 89
imp 25750 25828
imp 392 3195
all 25830
imp 25831 89
imp 388 25832
imp 25833 89
imp 25834 89
imp 371 25835
imp 25836 89
imp 25837 89
all 25838
imp 25839 89
imp 25840 89
all 25841
imp 25842 89
imp 709 4831
all 25844
imp 25845 89
imp 705 25846
imp 25847 89
imp 25848 89
imp 371 25849
imp 25850 89
imp 25851 89
all 25852
imp 25853 89
imp 25854 89
all 25855
imp 25856 89
= 2403 525
imp 25858 89
all 25859
imp 25860 89
imp 25861 400
= 853 584
imp 25863 89
all 25864
imp 25865 89
= 858 902
imp 2448 933
imp 25868 89
imp 25869 89
imp 25867 25870
imp 25871 89
imp 25872 89
all 25873
imp 25874 89
imp 25875 89
all 25876
imp 25877 89
imp 25878 89
all 25879
imp 25880 89
imp 25881 89
all 25882
imp 25883 89
imp 25866 25884
imp 25885 89
imp 25862 25886
imp 25887 89
imp 959 2485
all 25889
all 25890
imp 25891 994
imp 25892 89
imp 25893 89
imp 424 25894
imp 25895 89
imp 25896 89
all 25897
imp 25898 89
imp 25899 89
all 25900
imp 25901 89
imp 25902 638
imp 25903 89
imp 25904 89
imp 25888 25905
imp 25906 89
imp 25907 89
all 25908
imp 25909 89
imp 25910 89
all 25911
imp 25912 89
imp 25913 1018
imp 25914 89
imp 25915 89
imp 25857 25916
imp 25917 89
imp 25918 89
all 25919
imp 25920 89
imp 25921 89
all 25922
imp 25923 89
imp 25843 25924
all 25925
imp 392 6304
all 25927
imp 25928 89
imp 388 25929
imp 25930 89
imp 25931 89
imp 371 25932
imp 25933 89
imp 25934 89
all 25935
imp 25936 89
imp 25937 89
all 25938
imp 25939 89
imp 4930 812
imp 25941 89
imp 25942 89
all 25943
imp 25944 89
imp 25945 89
all 25946
imp 25947 89
imp 25948 668
imp 25949 89
imp 25950 89
imp 336 25951
imp 25952 89
imp 25953 89
all 25954
imp 25955 89
imp 25956 89
all 25957
imp 25958 89
imp 709 25959
all 25960
imp 25961 89
imp 705 25962
imp 25963 89
imp 25964 89
imp 371 25965
imp 25966 89
imp 25967 89
all 25968
imp 25969 89
imp 25970 89
all 25971
imp 25972 89
imp 6845 1008
imp 25974 89
imp 25975 89
all 25976
imp 25977 89
imp 25978 89
all 25979
imp 25980 89
imp 25981 1018
imp 25982 89
imp 25983 89
imp 25973 25984
imp 25985 89
imp 25986 89
all 25987
imp 25988 89
imp 25989 89
all 25990
imp 25991 89
imp 25940 25992
all 25993
all 25994
spec 1033 17 4391
spec 25995 5 25996
spec 25926 0 25997
spec 25829 1 25998
mp 2367 25999 4391
= 5 51
= 17 51
+ 0 5
= 26003 1
= 26003 2
imp 25817 1692
= 2403 0
imp 26007 89
all 26008
imp 26009 89
imp 26010 400
= 2 584
imp 26012 89
all 26013
imp 26014 89
= 2115 902
imp 2448 2268
imp 26017 89
imp 26018 89
imp 26016 26019
imp 26020 89
imp 26021 89
all 26022
imp 26023 89
imp 26024 89
all 26025
imp 26026 89
imp 26027 89
all 26028
imp 26029 89
imp 26030 89
all 26031
imp 26032 89
imp 26015 26033
imp 26034 89
imp 26011 26035
imp 26036 89
imp 26037 2322
imp 26038 89
imp 26039 89
all 26040
imp 26041 89
imp 26042 89
all 26043
imp 26044 89
imp 26045 1692
all 26046
spec 2333 127 4391
spec 26047 112 26048
spec 26006 1 26049
mp 25726 26050 4391
refl 2
law 26052
subst 26005 1 51 26051 26053
subst 26004 25604 51 25605 26054
spec 11248 5 11285
mp 25670 26056 4391
subst 7437 5 0 26057 7736
subst 7299 2 51 26055 26058
subst 7298 8 51 26059 4391
intro 26060
mp 25727 4391 8870
intro 26062
dne 26063
mp 1017 26061 26064
intro 26065
mp 25726 4391 4391
intro 26067
intro 26068
mp 25727 4391 26069
intro 26070
dne 26071
mp 25726 26066 26072
intro 26073
mp 25728 4391 4391
intro 26075
intro 26076
mp 25730 4391 26077
intro 26078
dne 26079
mp 25728 26074 26080
intro 26081
mp 25670 4391 4391
intro 26083
intro 26084
mp 25730 4391 26085
intro 26086
dne 26087
mp 25670 26082 26088
intro 26089
mp 25731 26090 4391
mp 26002 4391 26091
intro 26092
gen 26093
mp 25733 4391 26094
intro 26095
dne 26096
mp 26001 4391 26097
intro 26098
gen 26099
mp 25736 26000 26100
intro 26101
dne 26102
intro 26103
gen 26104
gen 26105
gen 26106
mp 2371 25659 26107
intro 26108
= 357 1
= 357 55
imp 1197 3952
all 26112
all 26113
imp 26114 1680
imp 26115 89
imp 26116 89
imp 424 26117
imp 26118 89
imp 26119 89
all 26120
imp 26121 89
imp 26122 89
all 26123
imp 26124 89
imp 26125 1692
spec 2230 112 4391
spec 26126 1 26127
mp 2319 26128 4391
refl 55
law 26130
subst 26111 1 51 26129 26131
subst 26110 25501 51 25580 26132
imp 2235 2113
imp 2265 2176
imp 26135 89
imp 26136 89
imp 2241 26137
imp 26138 89
imp 26139 89
all 26140
imp 26141 89
imp 26142 89
all 26143
imp 26144 89
imp 26145 89
all 26146
imp 26147 89
imp 26148 89
all 26149
imp 26150 89
imp 2240 26151
imp 26152 89
imp 26134 26153
imp 26154 89
= 3488 0
imp 26156 89
all 26157
imp 26158 89
imp 26159 3348
= 2 525
imp 26161 89
all 26162
imp 26163 89
= 2115 584
imp 2167 3355
imp 26166 89
imp 26167 89
imp 3915 26168
imp 26169 89
imp 26170 89
imp 26165 26171
imp 26172 89
imp 26173 89
all 26174
imp 26175 89
imp 26176 89
all 26177
imp 26178 89
imp 26179 89
all 26180
imp 26181 89
imp 26182 89
all 26183
imp 26184 89
imp 26164 26185
imp 26186 89
imp 26160 26187
imp 26188 89
imp 26159 191
imp 2167 1947
imp 26191 89
imp 26192 89
imp 3915 26193
imp 26194 89
imp 26195 89
imp 26165 26196
imp 26197 89
imp 26198 89
all 26199
imp 26200 89
imp 26201 89
all 26202
imp 26203 89
imp 26204 89
all 26205
imp 26206 89
imp 26207 89
all 26208
imp 26209 89
imp 26164 26210
imp 26211 89
imp 26190 26212
imp 26213 89
imp 26214 7495
imp 26189 26215
imp 25674 191
imp 1830 26193
imp 26218 89
imp 26219 89
imp 25680 26220
imp 26221 89
imp 26222 89
all 26223
imp 26224 89
imp 26225 89
all 26226
imp 26227 89
imp 26228 89
all 26229
imp 26230 89
imp 26231 89
all 26232
imp 26233 89
imp 25679 26234
imp 26235 89
imp 26217 26236
imp 26237 89
imp 26238 104
imp 25701 26239
all 26240
imp 17539 191
imp 894 2073
imp 26243 89
imp 26244 89
imp 17545 26245
imp 26246 89
imp 26247 89
all 26248
imp 26249 89
imp 26250 89
all 26251
imp 26252 89
imp 26253 89
all 26254
imp 26255 89
imp 26256 89
all 26257
imp 26258 89
imp 17544 26259
imp 26260 89
imp 26242 26261
imp 26262 89
imp 26263 104
imp 17566 26264
all 26265
all 26266
spec 2099 127 4391
spec 26267 0 26268
spec 26241 5 26269
spec 26216 51 26270
mp 2289 26271 4391
spec 2197 127 4391
mp 26155 26272 26273
subst 8935 5 51 26274 5214
subst 8933 55 51 26133 26275
subst 7298 59 51 26276 4391
intro 26277
mp 2320 4391 9004
intro 26279
dne 26280
mp 637 26278 26281
intro 26282
mp 2319 4391 4391
intro 26284
intro 26285
mp 2320 4391 26286
intro 26287
dne 26288
mp 2319 26283 26289
intro 26290
mp 2321 4391 4391
intro 26292
intro 26293
mp 2323 4391 26294
intro 26295
dne 26296
mp 2321 26291 26297
intro 26298
mp 2289 4391 4391
intro 26300
intro 26301
mp 2323 4391 26302
intro 26303
dne 26304
mp 2289 26299 26305
intro 26306
mp 2324 26307 4391
mp 26002 4391 26308
intro 26309
gen 26310
mp 2326 4391 26311
intro 26312
dne 26313
mp 26001 4391 26314
intro 26315
gen 26316
mp 2329 4391 26317
intro 26318
dne 26319
intro 26320
gen 26321
gen 26322
gen 26323
mp 2334 26109 26324
intro 26325
= 239 16749
imp 26327 89
all 26328
imp 26329 89
+ 16754 127
= 112 26331
imp 26332 89
all 26333
imp 26334 89
imp 26335 89
imp 26330 26336
imp 26337 89
imp 18286 7298
imp 26338 26339
= 169 18238
imp 26341 89
all 26342
imp 26343 89
+ 18243 17
= 127 26345
imp 26346 89
all 26347
imp 26348 89
imp 26349 89
imp 26344 26350
imp 26351 89
= 7 18238
imp 26353 89
all 26354
imp 26355 89
+ 18243 5
= 127 26357
imp 26358 89
all 26359
imp 26360 89
imp 26361 89
imp 26356 26362
imp 26363 89
imp 26364 104
imp 26352 26365
all 26366
= 525 341
imp 26368 89
all 26369
imp 26370 89
imp 26371 89
imp 340 26372
imp 26373 89
imp 26374 104
imp 18204 26375
all 26376
all 26377
all 26378
spec 354 5 4391
spec 26379 1 26380
spec 352 0 26381
spec 26367 17 26382
spec 26340 51 26383
mp 1046 26384 4391
mp 424 26385 4391
intro 26386
mp 1046 4391 4391
intro 26388
intro 26389
mp 2218 4391 26390
intro 26391
dne 26392
mp 1046 26387 26393
intro 26394
mp 2217 4391 4391
intro 26396
intro 26397
mp 2218 4391 26398
intro 26399
dne 26400
mp 2217 26395 26401
intro 26402
mp 2219 4391 4391
intro 26404
intro 26405
mp 2221 4391 26406
intro 26407
dne 26408
mp 2219 26403 26409
intro 26410
mp 2221 4391 17095
intro 26412
dne 26413
mp 424 26411 26414
intro 26415
mp 2222 26416 4391
mp 26002 4391 26417
intro 26418
gen 26419
mp 2224 4391 26420
intro 26421
dne 26422
mp 26001 4391 26423
intro 26424
gen 26425
mp 2227 4391 26426
intro 26427
dne 26428
intro 26429
gen 26430
gen 26431
mp 2231 26326 26432
intro 26433
imp 1197 2113
= 2115 240
imp 2565 2176
imp 26437 89
imp 26438 89
imp 26436 26439
imp 26440 89
imp 26441 89
all 26442
imp 26443 89
imp 26444 89
all 26445
imp 26446 89
imp 26447 89
all 26448
imp 26449 89
imp 26450 89
all 26451
imp 26452 89
imp 25629 26453
imp 26454 89
imp 26435 26455
imp 26456 89
* 55 51
= 26458 1
= 26003 5
+ 0 17
= 26461 17
= 26458 5
imp 25633 2113
= 2 112
imp 26465 89
all 26466
imp 26467 89
= 2115 525
imp 1897 2176
imp 26470 89
imp 26471 89
imp 26469 26472
imp 26473 89
imp 26474 89
all 26475
imp 26476 89
imp 26477 89
all 26478
imp 26479 89
imp 26480 89
all 26481
imp 26482 89
imp 26483 89
all 26484
imp 26485 89
imp 26468 26486
imp 26487 89
imp 26464 26488
imp 26489 89
imp 26463 26490
imp 1740 26491
imp 1212 26492
imp 1778 26493
imp 26462 26494
= 2115 112
= 239 0
imp 26497 89
all 26498
imp 26499 89
imp 26500 2113
= 2 127
imp 26502 89
all 26503
imp 26504 89
= 2115 608
imp 2021 2176
imp 26507 89
imp 26508 89
imp 26506 26509
imp 26510 89
imp 26511 89
all 26512
imp 26513 89
imp 26514 89
all 26515
imp 26516 89
imp 26517 89
all 26518
imp 26519 89
imp 26520 89
all 26521
imp 26522 89
imp 26505 26523
imp 26524 89
imp 26501 26525
imp 26526 89
imp 2169 26527
imp 553 26528
imp 2167 26529
imp 21436 26530
imp 26496 26531
all 26532
+ 0 127
= 26534 127
imp 2119 625
imp 26536 89
imp 26537 89
imp 424 26538
imp 26539 89
imp 26540 89
all 26541
imp 26542 89
imp 26543 89
all 26544
imp 26545 89
imp 2169 26155
imp 26546 26547
imp 2167 26548
imp 2143 26549
imp 26535 26550
all 26551
all 26552
imp 26159 2113
imp 3915 2176
imp 26555 89
imp 26556 89
imp 26165 26557
imp 26558 89
imp 26559 89
all 26560
imp 26561 89
imp 26562 89
all 26563
imp 26564 89
imp 26565 89
all 26566
imp 26567 89
imp 26568 89
all 26569
imp 26570 89
imp 26164 26571
imp 26572 89
imp 26554 26573
imp 26574 89
imp 2169 26575
imp 553 26576
imp 2167 26577
imp 2565 26578
imp 26436 26579
all 26580
all 26581
all 26582
imp 25674 1789
imp 2167 1836
imp 26585 89
imp 26586 89
imp 1830 26587
imp 26588 89
imp 26589 89
imp 25680 26590
imp 26591 89
imp 26592 89
all 26593
imp 26594 89
imp 26595 89
all 26596
imp 26597 89
imp 26598 89
all 26599
imp 26600 89
imp 26601 89
all 26602
imp 26603 89
imp 25679 26604
imp 26605 89
imp 26584 26606
imp 26607 89
imp 1926 26608
imp 553 26609
imp 2167 26610
imp 1897 26611
imp 26469 26612
all 26613
all 26614
all 26615
all 26616
spec 21611 0 21612
spec 26617 51 26618
spec 26583 5 26619
spec 26553 1 26620
spec 26533 51 26621
spec 26495 1 26622
spec 3 5 4391
mp 26460 26623 26624
mp 1638 26625 4391
mp 1212 26626 4391
mp 1638 26627 4391
* 357 51
= 26629 1
= 26629 52
refl 26458
law 26632
subst 26631 55 1 24589 26633
subst 26630 52 1 21628 26634
mp 26459 26628 26635
mp 26457 4391 26636
intro 26637
gen 26638
mp 1677 21411 26639
intro 26640
dne 26641
gen 26642
mp 2198 26434 26643
intro 26644
spec 181 525 4391
= 4443 5
imp 26647 89
all 26648
imp 26649 89
= 847 5
imp 26651 89
all 26652
imp 26653 89
imp 26650 26654
imp 20801 26655
= 2403 5
imp 26657 89
all 26658
imp 26659 89
imp 108 26660
imp 7382 26661
all 26662
spec 125 526 4391
spec 26663 240 26664
spec 26656 525 26665
mp 1788 26666 4391
spec 1792 112 4391
mp 1862 26668 4391
intro 26669
mp 1794 26667 26670
mp 4441 26646 26671
intro 26672
dne 26673
intro 26674
mp 1790 4391 26675
+ 407 525
= 26677 584
imp 22484 10548
imp 26679 89
imp 26680 89
imp 517 26681
imp 26682 89
imp 26683 89
imp 3915 26684
imp 26685 89
imp 26686 89
imp 26678 26687
imp 26688 89
imp 26689 89
all 26690
imp 26691 89
imp 26692 89
all 26693
imp 26694 89
imp 26695 89
all 26696
imp 26697 89
spec 1854 112 4391
+ 608 240
= 26700 407
= 1784 492
imp 26702 89
all 26703
imp 26704 89
+ 497 608
= 17 26706
imp 26707 89
all 26708
imp 26709 89
imp 26710 89
imp 26705 26711
imp 26712 89
imp 26713 89
imp 490 26714
imp 26715 89
imp 26716 89
imp 424 26717
imp 26718 89
imp 26719 89
all 26720
imp 26721 89
imp 26722 89
all 26723
imp 26724 89
imp 22920 89
imp 21654 26726
imp 26727 89
imp 26728 89
imp 2659 26729
imp 26730 89
imp 26731 89
imp 26725 26732
imp 26733 89
imp 26734 89
imp 26701 26735
imp 26736 89
imp 26737 89
all 26738
imp 26739 89
imp 26740 89
all 26741
imp 26742 89
spec 26696 17 4391
= 17422 608
= 3488 1996
imp 26746 89
all 26747
imp 26748 89
+ 2001 525
= 17 26750
imp 26751 89
all 26752
imp 26753 89
imp 26754 89
imp 26749 26755
imp 26756 89
imp 26757 89
imp 1994 26758
imp 26759 89
imp 26760 89
imp 424 26761
imp 26762 89
imp 26763 89
all 26764
imp 26765 89
imp 26766 89
all 26767
imp 26768 89
imp 22854 89
imp 26546 26770
imp 26771 89
imp 26772 89
imp 1897 26773
imp 26774 89
imp 26775 89
imp 26769 26776
imp 26777 89
imp 26778 89
imp 26745 26779
imp 26780 89
imp 26781 89
all 26782
imp 26783 89
spec 26741 5 4391
spec 26782 1 4391
mp 1862 4391 4391
mp 1897 4391 4391
mp 1924 4391 4391
mp 553 4391 4391
mp 1926 26790 4391
intro 26791
mp 1946 26789 26792
intro 26793
mp 1949 26788 26794
intro 26795
mp 1952 26787 26796
intro 26797
mp 1955 26786 26798
intro 26799
mp 26784 26785 26800
intro 26801
mp 26743 26744 26802
intro 26803
mp 26698 26699 26804
intro 26805
intro 26806
mp 1857 26676 26807
intro 26808
intro 26809
intro 26810
intro 26811
intro 26812
intro 26813
gen 26814
gen 26815
gen 26816
gen 26817
gen 26818
gen 26819
gen 26820
mp 2112 26645 26821
intro 26822
imp 553 89
all 26824
spec 1678 17 4391
= 69 193
imp 26827 89
all 26828
= 59 0
imp 26830 89
spec 198 59 4391
= 0 59
imp 1225 20048
spec 189 0 4391
spec 26834 59 26835
= 356 148
imp 26837 89
all 26838
imp 26839 89
imp 1225 26840
imp 1438 26841
spec 1232 5 4391
spec 26842 1 26843
imp 22441 1225
spec 1753 525 4391
spec 26845 5 26846
mp 2045 26847 4391
mp 1221 26844 26848
imp 26546 1225
spec 1753 112 4391
spec 26850 1 26851
mp 553 26852 4391
mp 1225 26849 26853
mp 1229 26836 26854
= 1 69
subst 26856 59 0 4391 5214
mp 26833 26855 26857
intro 26858
mp 26831 26832 26859
= 525 240
* 525 193
* 240 193
= 26862 26863
* 608 193
= 26865 26862
= 608 525
imp 26866 26867
* 407 193
= 26869 221
= 407 5
imp 26870 26871
all 26872
spec 229 525 4391
spec 26873 240 26874
spec 26868 1 26875
= 7287 22586
* 608 1313
= 26878 1
* 240 69
* 1313 608
= 26881 1
* 69 240
* 1313 525
= 26884 1
* 525 1313
= 1 26886
= 26886 1
* 240 10394
* 525 10395
= 26890 1
* 5 22572
* 17 7212
= 26893 70
refl 26892
law 26895
subst 26894 22572 15312 22589 26896
* 2372 17
spec 23893 17 23894
* 7245 17
* 11882 112
= 26901 3413
refl 26900
law 26903
subst 26902 7245 2372 23900 26904
= 1 26901
spec 23907 17 23908
subst 26906 26900 26889 26907 26904
subst 26891 26900 26898 26905 26908
subst 26891 26898 26892 26899 26909
subst 26891 26892 23398 26897 26910
= 26886 22586
= 1234 3413
spec 66 17 4391
spec 26913 5 26914
refl 26880
law 26916
subst 26912 69 10394 26915 26917
subst 26888 26889 23398 26911 26918
subst 26887 26880 23398 26919 26917
* 17 1234
= 24117 26921
spec 15432 17 15433
spec 26922 240 26923
= 26884 16501
refl 26883
law 26926
subst 26925 69 10394 26915 26927
subst 26885 24484 23398 26924 26928
subst 26885 23398 26880 26920 26929
= 1 26884
= 20758 407
+ 407 240
= 26933 584
* 1234 525
= 26935 127
imp 21654 26936
imp 22852 26937
imp 22919 26938
imp 26934 26939
imp 22893 26940
+ 584 525
= 26942 955
= 847 1805
imp 26944 89
all 26945
imp 26946 89
+ 1810 407
= 17 26948
imp 26949 89
all 26950
imp 26951 89
imp 26952 89
imp 26947 26953
imp 26954 89
imp 26955 89
imp 1803 26956
imp 26957 89
imp 26958 89
imp 424 26959
imp 26960 89
imp 26961 89
all 26962
imp 26963 89
imp 26964 89
all 26965
imp 26966 89
= 10546 240
imp 22484 26968
imp 930 26969
imp 26967 26970
imp 26943 26971
imp 22960 26972
all 26973
+ 955 608
= 26975 393
imp 22441 1832
imp 4473 26977
imp 894 26978
imp 26976 26979
imp 23010 26980
all 26981
all 26982
= 584 0
imp 23022 26984
* 59 483
= 26986 17
imp 26987 89
imp 553 26988
imp 26989 89
imp 26990 89
imp 10611 26991
imp 26992 89
imp 26993 89
imp 758 26994
imp 26995 89
imp 26996 89
imp 23028 26997
imp 26998 89
imp 26999 89
all 27000
imp 27001 89
imp 27002 89
all 27003
imp 27004 89
imp 27005 89
all 27006
imp 27007 89
imp 27008 89
all 27009
imp 27010 89
imp 23027 27011
imp 27012 89
imp 26985 27013
imp 27014 89
imp 553 15699
imp 4616 27016
imp 2448 27017
imp 22802 27018
imp 27015 27019
all 27020
all 27021
all 27022
= 4712 483
imp 27024 89
all 27025
imp 27026 89
imp 27027 1789
= 10668 409
imp 27029 89
all 27030
imp 27031 89
= 10673 454
imp 10698 1836
imp 27034 89
imp 27035 89
imp 4758 27036
imp 27037 89
imp 27038 89
imp 27033 27039
imp 27040 89
imp 27041 89
all 27042
imp 27043 89
imp 27044 89
all 27045
imp 27046 89
imp 27047 89
all 27048
imp 27049 89
imp 27050 89
all 27051
imp 27052 89
imp 27032 27053
imp 27054 89
imp 27028 27055
imp 27056 89
imp 5325 1927
imp 1098 27058
imp 22869 27059
imp 27057 27060
all 27061
all 27062
all 27063
all 27064
imp 12423 1789
imp 4909 1839
imp 27067 89
imp 27068 89
imp 12429 27069
imp 27070 89
imp 27071 89
all 27072
imp 27073 89
imp 27074 89
all 27075
imp 27076 89
imp 27077 89
all 27078
imp 27079 89
imp 27080 89
all 27081
imp 27082 89
imp 12428 27083
imp 27084 89
imp 27066 27085
imp 27086 89
= 1861 409
imp 482 1928
imp 27088 27089
imp 27087 27090
all 27091
all 27092
all 27093
all 27094
all 27095
spec 1937 407 4391
spec 27096 608 27097
spec 27065 240 27098
spec 27023 127 27099
spec 26983 112 27100
spec 26974 17 27101
spec 26941 5 27102
mp 22826 27103 4391
mp 26932 27104 4391
mp 22852 27105 4391
mp 2021 27106 4391
mp 2589 27107 4391
subst 26931 26883 112 27108 26927
subst 5412 26883 26880 26930 27109
imp 22796 15732
imp 4616 15743
imp 27112 89
imp 27113 89
imp 2448 27114
imp 27115 89
imp 27116 89
imp 22802 27117
imp 27118 89
imp 27119 89
all 27120
imp 27121 89
imp 27122 89
all 27123
imp 27124 89
imp 27125 89
all 27126
imp 27127 89
imp 27128 89
all 27129
imp 27130 89
imp 22801 27131
imp 27132 89
imp 27111 27133
imp 27134 89
imp 22863 15822
imp 5325 15829
imp 27137 89
imp 27138 89
imp 1098 27139
imp 27140 89
imp 27141 89
imp 22869 27142
imp 27143 89
imp 27144 89
all 27145
imp 27146 89
imp 27147 89
all 27148
imp 27149 89
imp 27150 89
all 27151
imp 27152 89
imp 27153 89
all 27154
imp 27155 89
imp 22868 27156
imp 27157 89
imp 27136 27158
imp 27159 89
* 1234 608
= 27161 127
imp 21654 27162
imp 22852 27163
imp 22919 27164
imp 26934 27165
imp 27160 27166
imp 22930 22974
imp 9789 22986
imp 27169 89
imp 27170 89
imp 482 27171
imp 27172 89
imp 27173 89
imp 22936 27174
imp 27175 89
imp 27176 89
all 27177
imp 27178 89
imp 27179 89
all 27180
imp 27181 89
imp 27182 89
all 27183
imp 27184 89
imp 27185 89
all 27186
imp 27187 89
imp 22935 27188
imp 27189 89
imp 27168 27190
imp 27191 89
= 1831 240
imp 22484 27193
imp 930 27194
imp 26967 27195
imp 26943 27196
imp 27192 27197
all 27198
imp 22973 26984
imp 10327 26991
imp 27201 89
imp 27202 89
imp 3122 27203
imp 27204 89
imp 27205 89
imp 22980 27206
imp 27207 89
imp 27208 89
all 27209
imp 27210 89
imp 27211 89
all 27212
imp 27213 89
imp 27214 89
all 27215
imp 27216 89
imp 27217 89
all 27218
imp 27219 89
imp 22979 27220
imp 27221 89
imp 27200 27222
imp 27223 89
imp 22441 15699
imp 4473 27225
imp 894 27226
imp 26976 27227
imp 27224 27228
all 27229
all 27230
= 955 0
imp 23022 27232
* 59 409
= 27234 17
imp 27235 89
imp 553 27236
imp 27237 89
imp 27238 89
imp 10611 27239
imp 27240 89
imp 27241 89
imp 758 27242
imp 27243 89
imp 27244 89
imp 23028 27245
imp 27246 89
imp 27247 89
all 27248
imp 27249 89
imp 27250 89
all 27251
imp 27252 89
imp 27253 89
all 27254
imp 27255 89
imp 27256 89
all 27257
imp 27258 89
imp 23027 27259
imp 27260 89
imp 27233 27261
imp 27262 89
imp 553 15739
imp 4616 27264
imp 2448 27265
imp 22802 27266
imp 27263 27267
all 27268
all 27269
all 27270
spec 27065 525 27098
spec 27271 127 27272
spec 27231 112 27273
spec 27199 17 27274
spec 27167 5 27275
mp 27135 27276 4391
mp 26932 27277 4391
mp 22852 27278 4391
mp 2021 27279 4391
mp 2589 27280 4391
subst 26882 112 26880 27110 27281
= 1 26881
* 10394 525
spec 26922 525 26923
= 26881 7288
refl 24549
law 27287
subst 27286 69 10394 26915 27288
subst 26882 27284 24477 27285 27289
subst 27283 24549 24477 27290 27288
* 525 10394
* 608 10395
= 27293 1
* 5 11882
* 17 12478
= 27296 70
refl 27295
law 27298
subst 27297 11882 16554 22580 27299
* 2199 17
spec 24089 17 24090
* 23924 17
* 24186 112
= 27304 3413
refl 27303
law 27306
subst 27305 23924 2199 24192 27307
= 1 27304
spec 24334 17 24335
subst 27309 27303 27292 27310 27307
subst 27294 27303 27301 27308 27311
subst 27294 27301 27295 27302 27312
subst 27294 27295 24477 27300 27313
= 26878 7287
* 525 69
refl 27316
law 27317
subst 27315 69 10394 26915 27318
subst 26879 27292 24477 27314 27319
subst 26879 24477 24549 27291 27320
subst 26879 24549 26880 27282 27321
subst 26877 69 193 4391 27322
mp 26864 26876 27323
mp 26861 4391 27324
intro 27325
gen 27326
mp 26829 26860 27327
intro 27328
dne 27329
mp 10172 4391 27330
intro 27331
gen 27332
mp 26825 26826 27333
intro 27334
dne 27335
mp 10171 4391 27336
intro 27337
gen 27338
mp 21656 21657 27339
intro 27340
dne 27341
mp 5411 4391 27342
intro 27343
gen 27344
mp 21656 21657 27345
intro 27346
dne 27347
mp 37 4391 27348
intro 27349
gen 27350
mp 1984 20651 27351
intro 27352
dne 27353
mp 104 4391 27354
intro 27355
spec 21320 1 21321
mp 1980 27357 4391
mp 2094 27358 4391
subst 5448 1 0 27359 5523
subst 7495 0 1 27360 21324
mp 104 4391 27361
intro 27362
mp 20630 27356 27363
intro 27364
dne 27365
intro 27366
intro 27367
gen 27368
gen 27369
gen 27370
gen 27371
mp 2100 26823 27372
intro 27373
mp 1943 4391 4391
intro 27375
intro 27376
mp 1970 4391 27377
intro 27378
dne 27379
mp 1942 27380 4391
intro 27381
intro 27382
gen 27383
gen 27384
gen 27385
mp 1976 27374 27386
intro 27387
mp 1857 4391 4391
intro 27389
intro 27390
mp 1859 4391 27391
intro 27392
dne 27393
mp 1794 27394 26670
= 26883 112
= 26884 127
* 10392 608
= 27398 240
* 15300 407
= 27400 525
* 15301 584
= 27402 1
= 2403 1805
imp 27404 89
all 27405
imp 27406 89
+ 1810 584
= 17 27408
imp 27409 89
all 27410
imp 27411 89
imp 27412 89
imp 27407 27413
imp 27414 89
imp 27415 89
imp 1803 27416
imp 27417 89
imp 27418 89
imp 424 27419
imp 27420 89
imp 27421 89
all 27422
imp 27423 89
imp 27424 89
all 27425
imp 27426 89
= 1052 869
imp 27428 89
all 27429
imp 27430 89
+ 874 955
= 17 27432
imp 27433 89
all 27434
imp 27435 89
imp 27436 89
imp 27431 27437
imp 27438 89
imp 27439 89
imp 866 27440
imp 27441 89
imp 27442 89
imp 424 27443
imp 27444 89
imp 27445 89
all 27446
imp 27447 89
imp 27448 89
all 27449
imp 27450 89
imp 866 10449
imp 27452 89
imp 27453 89
imp 424 27454
imp 27455 89
imp 27456 89
all 27457
imp 27458 89
imp 27459 89
all 27460
imp 27461 89
imp 27462 10391
imp 27451 27463
imp 2420 10489
imp 27465 89
imp 27466 89
imp 424 27467
imp 27468 89
imp 27469 89
all 27470
imp 27471 89
imp 27472 89
all 27473
imp 27474 89
imp 27475 104
imp 5325 27476
all 27477
spec 1782 955 4391
spec 27478 525 27479
spec 27464 17 27480
mp 27427 27481 4391
mp 1830 27482 4391
subst 13118 525 17 27483 13120
* 15660 584
= 27485 112
= 1 525
= 847 905
imp 27488 89
all 27489
imp 27490 89
+ 910 407
= 17 27492
imp 27493 89
all 27494
imp 27495 89
imp 27496 89
imp 27491 27497
imp 27498 89
imp 27499 89
imp 901 27500
imp 27501 89
imp 27502 89
imp 424 27503
imp 27504 89
imp 27505 89
all 27506
imp 27507 89
imp 27508 89
all 27509
imp 27510 89
imp 1803 10367
imp 27512 89
imp 27513 89
imp 424 27514
imp 27515 89
imp 27516 89
all 27517
imp 27518 89
imp 27519 89
all 27520
imp 27521 89
imp 27522 10173
imp 27427 27523
imp 27462 104
imp 4616 27525
all 27526
spec 1782 584 4391
spec 27527 240 27528
spec 27524 5 27529
mp 27511 27530 4391
mp 930 27531 4391
refl 240
law 27533
subst 27487 240 5 27532 27534
* 70 584
= 27536 112
imp 10214 89
imp 1994 27538
imp 27539 89
imp 27540 89
imp 424 27541
imp 27542 89
imp 27543 89
all 27544
imp 27545 89
imp 27546 89
all 27547
imp 27548 89
= 847 492
imp 27550 89
all 27551
imp 27552 89
+ 497 407
= 17 27554
imp 27555 89
all 27556
imp 27557 89
imp 27558 89
imp 27553 27559
imp 27560 89
imp 27561 89
imp 490 27562
imp 27563 89
imp 27564 89
imp 424 27565
imp 27566 89
imp 27567 89
all 27568
imp 27569 89
imp 27570 89
all 27571
imp 27572 89
imp 22398 7211
imp 27573 27574
imp 901 9829
imp 27576 89
imp 27577 89
imp 424 27578
imp 27579 89
imp 27580 89
all 27581
imp 27582 89
imp 27583 89
all 27584
imp 27585 89
imp 27586 104
imp 930 27587
all 27588
spec 1782 608 4391
spec 27589 127 27590
spec 27575 1 27591
mp 27549 27592 4391
imp 1456 449
all 27594
all 27595
* 261 5
s 27597
= 239 27598
imp 27599 89
all 27600
imp 27601 89
* 1 27598
+ 27603 127
= 17 27604
imp 27605 89
all 27606
imp 27607 89
imp 27608 89
imp 27602 27609
imp 27610 89
imp 27611 89
imp 27596 27612
imp 27613 89
imp 27614 89
imp 424 27615
imp 27616 89
imp 27617 89
all 27618
imp 27619 89
imp 27620 89
all 27621
imp 27622 89
+ 584 608
= 858 27624
+ 1 407
= 13191 27626
= 127 407
imp 27627 27628
= 14476 13
= 240 5
imp 27630 27631
all 27632
spec 46 112 4391
spec 27633 608 27634
spec 27629 584 27635
+ 955 127
= 27637 1
+ 955 407
= 1 27639
refl 27624
law 27641
subst 27640 27624 955 4391 27642
subst 27638 955 27624 27643 4391
mp 27625 27636 27644
subst 27623 112 608 27645 4391
mp 22441 27593 27646
subst 7210 127 1 27647 8726
subst 27537 1 127 27648 4391
subst 27486 5 240 27535 27649
subst 27403 17 525 27484 27650
intro 27651
mp 1832 4391 4391
intro 27653
intro 27654
mp 1834 4391 27655
intro 27656
dne 27657
mp 1832 27652 27658
intro 27659
intro 26790
intro 27661
mp 1834 4391 27662
intro 27663
dne 27664
mp 553 27660 27665
intro 27666
mp 1835 4391 4391
intro 27668
intro 27669
mp 1837 4391 27670
intro 27671
dne 27672
mp 1835 27667 27673
intro 27674
mp 930 4391 4391
intro 27676
intro 27677
mp 1837 4391 27678
intro 27679
dne 27680
mp 930 27675 27681
intro 27682
mp 1838 4391 4391
intro 27684
intro 27685
mp 1840 4391 27686
intro 27687
dne 27688
mp 1838 27683 27689
intro 27690
mp 1830 4391 4391
intro 27692
intro 27693
mp 1840 4391 27694
intro 27695
dne 27696
mp 1830 27691 27697
intro 27698
mp 1841 4391 4391
intro 27700
intro 27701
mp 1843 4391 27702
intro 27703
dne 27704
mp 1841 27699 27705
intro 27706
mp 1795 4391 4391
intro 27708
intro 27709
mp 1843 4391 27710
intro 27711
dne 27712
mp 1795 27707 27713
intro 27714
mp 1844 27715 4391
mp 27401 4391 27716
intro 27717
gen 27718
mp 1846 4391 27719
intro 27720
dne 27721
mp 27399 4391 27722
intro 27723
gen 27724
mp 1849 4391 27725
intro 27726
dne 27727
mp 27397 4391 27728
intro 27729
gen 27730
mp 1852 4391 27731
intro 27732
dne 27733
mp 27396 4391 27734
intro 27735
gen 27736
mp 1855 27395 27737
intro 27738
dne 27739
intro 27740
intro 27741
intro 27742
intro 27743
intro 27744
gen 27745
gen 27746
gen 27747
gen 27748
gen 27749
gen 27750
gen 27751
mp 1938 27388 27752
intro 27753
imp 3445 449
all 27755
all 27756
imp 27757 6202
imp 27758 89
imp 27759 89
imp 424 27760
imp 27761 89
imp 27762 89
all 27763
imp 27764 89
imp 27765 89
all 27766
imp 27767 89
imp 27757 3461
imp 27769 89
imp 27770 89
imp 424 27771
imp 27772 89
imp 27773 89
all 27774
imp 27775 89
imp 27776 89
all 27777
imp 27778 89
imp 27779 104
imp 27768 27780
all 27781
all 27782
imp 1782 27783
all 27784
imp 1691 104
imp 2167 27786
all 27787
all 27788
ind 1782
spec 1693 1 4391
mp 1691 27791 4391
subst 5448 1 51 27792 5523
spec 1693 5 4391
mp 2167 27794 4391
subst 7495 51 1 27793 27795
intro 27796
intro 27797
gen 27798
gen 27799
mp 27789 27790 27800
= 17 266
imp 27802 89
imp 553 27803
imp 27804 89
imp 27805 89
all 27806
imp 6329 449
all 27808
all 27809
imp 27810 16239
imp 27811 89
imp 27812 89
imp 424 27813
imp 27814 89
imp 27815 89
all 27816
imp 27817 89
imp 27818 89
all 27819
imp 27820 89
= 5 249
imp 27822 89
imp 26546 27823
imp 27824 89
imp 27825 89
all 27826
imp 27827 89
imp 27821 27828
spec 1750 17 4391
spec 27829 5 27830
mp 27768 27831 4391
= 17 249
imp 27833 89
imp 26546 27834
imp 27835 89
imp 27836 89
all 27837
imp 27810 16227
imp 27839 89
imp 27840 89
imp 424 27841
imp 27842 89
imp 27843 89
all 27844
imp 27845 89
imp 27846 89
all 27847
imp 27848 89
imp 7079 449
all 27850
all 27851
imp 27852 16280
imp 27853 89
imp 27854 89
imp 424 27855
imp 27856 89
imp 27857 89
all 27858
imp 27859 89
imp 27860 89
all 27861
imp 27862 89
= 5 21746
imp 27864 89
imp 21654 27865
imp 27866 89
imp 27867 89
all 27868
imp 27869 89
imp 27863 27870
spec 1750 112 4391
spec 27871 5 27872
mp 27849 27873 4391
= 16662 1
mp 27833 4391 4391
intro 27876
intro 27877
mp 27835 4391 27878
intro 27879
dne 27880
subst 10279 17 249 27881 10909
= 16662 21746
imp 21654 7495
imp 2565 27884
imp 22484 104
imp 2045 27886
all 27887
spec 27888 5 4391
spec 27885 1 27889
= 112 246
imp 27891 89
imp 2589 27892
mp 2589 4391 4391
intro 27894
intro 27895
mp 27893 4391 27896
intro 27897
dne 27898
mp 2589 27890 27899
mp 26546 4391 4391
intro 27901
intro 27902
mp 27835 4391 27903
intro 27904
dne 27905
mp 26546 27900 27906
refl 246
law 27908
subst 27883 5 1 27907 27909
subst 27875 249 17 27882 27910
mp 27891 4391 4391
intro 27912
intro 27913
mp 27893 4391 27914
intro 27915
dne 27916
subst 5412 246 17 27911 27917
mp 5411 4391 27918
intro 27919
gen 27920
mp 27838 27874 27921
intro 27922
dne 27923
mp 37 4391 27924
intro 27925
gen 27926
mp 27807 27832 27927
intro 27928
dne 27929
intro 27930
intro 27931
gen 27932
gen 27933
intro 27934
gen 27935
mp 27785 27801 27936
mp 1783 27754 27937
intro 27938
imp 1706 1225
all 27940
imp 1753 27941
all 27942
imp 1691 1225
all 27944
ind 1753
spec 1216 0 4391
subst 1225 51 1 27793 27947
intro 27948
gen 27949
mp 27945 27946 27950
= 5 266
imp 27952 89
imp 553 27953
imp 27954 89
imp 27955 89
all 27956
imp 27957 89
imp 27779 27958
spec 1750 5 4391
spec 27959 1 27960
mp 1706 27961 4391
subst 5414 5 1741 4391 5445
= 356 261
imp 27964 89
all 27965
imp 27966 89
= 356 238
imp 27968 89
all 27969
imp 27970 89
= 356 246
imp 27972 89
all 27973
imp 27974 89
imp 1225 27975
imp 27971 27976
spec 1232 168 4391
spec 27977 1 27978
spec 1216 17 4391
mp 27967 27979 27980
imp 553 1225
spec 27982 1 4391
mp 1740 27983 4391
mp 1225 27981 27984
subst 1225 1741 5 27963 27985
intro 27986
mp 1742 4391 4391
intro 27988
intro 27989
mp 1744 4391 27990
intro 27991
dne 27992
mp 1742 27987 27993
intro 27994
mp 1740 4391 4391
intro 27996
intro 27997
mp 1744 4391 27998
intro 27999
dne 28000
mp 1740 27995 28001
intro 28002
mp 1745 28003 4391
mp 1221 4391 28004
intro 28005
gen 28006
mp 1747 27962 28007
intro 28008
dne 28009
intro 28010
gen 28011
intro 28012
gen 28013
mp 27943 27951 28014
mp 1754 27939 28015
intro 28016
imp 27807 89
= 112 249
imp 28019 89
imp 26546 28020
imp 28021 89
imp 28022 89
all 28023
imp 28024 89
= 127 21746
imp 28026 89
imp 21654 28027
imp 28028 89
imp 28029 89
all 28030
imp 28031 89
spec 28030 1 4391
= 525 441
imp 28034 89
all 28035
imp 28036 89
imp 28037 89
imp 439 28038
imp 28039 89
imp 16714 28040
imp 521 28041
all 28042
all 28043
imp 28044 16738
imp 28045 89
imp 28046 89
imp 16707 28047
imp 28048 89
imp 28049 89
all 28050
imp 28051 89
spec 26544 17 4391
= 432 16764
imp 28054 89
all 28055
imp 28056 89
+ 16769 430
= 240 28058
imp 28059 89
all 28060
imp 28061 89
imp 28062 89
imp 28057 28063
imp 28064 89
imp 1613 28065
imp 1710 28066
all 28067
all 28068
imp 28069 16677
imp 28070 89
imp 28071 89
imp 16762 28072
imp 28073 89
spec 28050 5 4391
+ 27598 1
= 28076 16807
imp 28077 89
all 28078
imp 28079 89
+ 16812 27597
= 525 28081
imp 28082 89
all 28083
imp 28084 89
imp 28085 89
imp 28080 28086
imp 28087 89
imp 16805 28088
imp 16792 28089
= 432 16824
imp 28091 89
all 28092
imp 28093 89
+ 16829 430
= 608 28095
imp 28096 89
all 28097
imp 28098 89
imp 28099 89
imp 28094 28100
imp 28101 89
imp 1471 28102
imp 7079 28103
all 28104
spec 28105 5 4391
spec 28090 1 28106
mp 3445 28107 16873
mp 1613 28108 4391
intro 28109
intro 28110
gen 28111
gen 28112
mp 28069 4391 28113
mp 16676 28114 4391
intro 28115
mp 28071 16788 28116
intro 28117
mp 28074 28075 28118
intro 28119
mp 28052 28053 28120
intro 28121
mp 26546 4391 28122
+ 1715 1
= 28124 16891
imp 28125 89
all 28126
imp 28127 89
+ 16896 1714
= 112 28129
imp 28130 89
all 28131
imp 28132 89
imp 28133 89
imp 28128 28134
imp 28135 89
spec 16945 249 17014
mp 16916 28137 4391
+ 528 1
= 28139 16918
imp 28140 89
all 28141
imp 28142 89
+ 16923 527
= 127 28144
imp 28145 89
all 28146
imp 28147 89
imp 28148 89
imp 28143 28149
imp 28150 89
imp 17035 28151
imp 7309 28152
imp 3445 28066
all 28154
spec 28155 127 4391
spec 28153 1 28156
mp 17020 28157 17054
mp 16676 28158 4391
mp 28136 28138 28159
mp 28019 28123 28160
intro 28161
mp 28022 28033 28162
intro 28163
mp 28032 4391 28164
intro 28165
gen 28166
mp 16678 16692 28167
intro 28168
dne 28169
intro 28170
mp 1696 4391 17071
intro 28172
dne 28173
mp 388 28171 28174
intro 28175
mp 1645 4391 4391
intro 28177
intro 28178
mp 1696 4391 28179
intro 28180
dne 28181
mp 1645 28176 28182
intro 28183
mp 1697 4391 4391
intro 28185
intro 28186
mp 1699 4391 28187
intro 28188
dne 28189
mp 1697 28184 28190
intro 28191
mp 1699 4391 17095
intro 28193
dne 28194
mp 424 28192 28195
intro 28196
mp 1700 28197 4391
mp 28025 4391 28198
intro 28199
gen 28200
mp 1702 4391 28201
intro 28202
dne 28203
mp 28018 4391 28204
intro 28205
gen 28206
mp 1705 4391 28207
intro 28208
dne 28209
intro 28210
gen 28211
gen 28212
mp 1751 28017 28213
intro 28214
mp 1681 4391 26390
intro 28216
dne 28217
mp 1046 26387 28218
intro 28219
mp 1200 4391 4391
intro 28221
intro 28222
mp 1681 4391 28223
intro 28224
dne 28225
mp 1200 28220 28226
intro 28227
mp 1682 4391 4391
intro 28229
intro 28230
mp 1684 4391 28231
intro 28232
dne 28233
mp 1682 28228 28234
intro 28235
mp 1684 4391 17095
intro 28237
dne 28238
mp 424 28236 28239
intro 28240
mp 1685 28241 4391
mp 26002 4391 28242
intro 28243
gen 28244
mp 1687 4391 28245
intro 28246
dne 28247
mp 26001 4391 28248
intro 28249
gen 28250
mp 1690 4391 28251
intro 28252
dne 28253
intro 28254
gen 28255
mp 1694 28215 28256
intro 28257
imp 1706 89
all 28259
imp 28260 89
imp 1678 28261
all 28262
imp 1691 89
all 28264
imp 28265 89
ind 1678
spec 28264 51 4391
mp 1212 28268 4391
intro 28269
mp 28266 28267 28270
imp 27779 89
all 28272
imp 28273 89
spec 28272 58 4391
* 241 112
s 28276
+ 28277 1
= 28278 3285
imp 28279 89
all 28280
imp 28281 89
+ 3290 28276
= 17 28283
imp 28284 89
all 28285
imp 28286 89
imp 28287 89
imp 28282 28288
imp 28289 89
imp 28290 89
imp 27757 28291
imp 28292 89
imp 28293 89
imp 424 28294
imp 28295 89
imp 28296 89
all 28297
imp 28298 89
imp 28299 89
all 28300
imp 28301 89
imp 1740 28302
spec 1674 5 4391
spec 28303 1 28304
mp 1638 28305 4391
mp 1672 28275 28306
intro 28307
mp 28274 4391 28308
intro 28309
gen 28310
mp 1677 4391 28311
intro 28312
dne 28313
intro 28314
gen 28315
mp 28263 28271 28316
mp 1679 28258 28317
intro 28318
* 241 127
s 28320
+ 28321 1
= 28322 3285
imp 28323 89
all 28324
imp 28325 89
+ 3290 28320
= 17 28327
imp 28328 89
all 28329
imp 28330 89
imp 28331 89
imp 28326 28332
imp 28333 89
imp 28334 89
imp 27757 28335
imp 28336 89
imp 28337 89
imp 424 28338
imp 28339 89
imp 28340 89
all 28341
imp 28342 89
imp 28343 89
all 28344
imp 28345 89
* 526 240
s 28347
+ 28348 1
= 28349 3694
imp 28350 89
all 28351
imp 28352 89
+ 3699 28347
= 17 28354
imp 28355 89
all 28356
imp 28357 89
imp 28358 89
imp 28353 28359
imp 28360 89
imp 28361 89
imp 27810 28362
imp 28363 89
imp 28364 89
imp 424 28365
imp 28366 89
imp 28367 89
all 28368
imp 28369 89
imp 28370 89
all 28371
imp 28372 89
imp 28361 19203
imp 28374 89
imp 28375 89
all 28376
imp 28377 89
imp 28378 89
all 28379
* 261 17
spec 19222 28381 19224
* 609 525
s 28383
+ 28384 1
= 28385 4263
imp 28386 89
all 28387
imp 28388 89
+ 4268 28383
= 17 28390
imp 28391 89
all 28392
imp 28393 89
imp 28394 89
imp 28389 28395
imp 28396 89
imp 28397 89
imp 27852 28398
imp 28399 89
imp 28400 89
imp 424 28401
imp 28402 89
imp 28403 89
all 28404
imp 28405 89
imp 28406 89
all 28407
imp 28408 89
* 846 608
s 28410
+ 28411 1
= 28412 3597
imp 28413 89
all 28414
imp 28415 89
+ 3602 28410
= 17 28417
imp 28418 89
all 28419
imp 28420 89
imp 28421 89
imp 28416 28422
imp 28423 89
imp 28424 89
imp 20537 28425
imp 28426 89
imp 28427 89
imp 424 28428
imp 28429 89
imp 28430 89
all 28431
imp 28432 89
imp 28433 89
all 28434
imp 28435 89
= 240 441
imp 28437 89
all 28438
imp 28439 89
imp 28440 89
imp 439 28441
imp 28442 89
imp 16685 28443
imp 7079 28444
all 28445
all 28446
= 112 28390
imp 28448 89
all 28449
imp 28450 89
imp 28451 89
imp 28389 28452
imp 28453 89
imp 28454 89
imp 28447 28455
imp 28456 89
imp 28457 89
imp 19286 28458
imp 28459 89
imp 28460 89
all 28461
imp 28462 89
spec 28434 5 4391
spec 28461 1 4391
= 432 19342
imp 28466 89
all 28467
imp 28468 89
+ 19347 430
= 525 28470
imp 28471 89
all 28472
imp 28473 89
imp 28474 89
imp 28469 28475
imp 28476 89
spec 19390 58 19395
mp 19360 28478 19404
= 28076 18313
imp 28480 89
all 28481
imp 28482 89
+ 18318 27597
= 608 28484
imp 28485 89
all 28486
imp 28487 89
imp 28488 89
imp 28483 28489
imp 28490 89
imp 19421 28491
imp 19409 28492
= 432 19437
imp 28494 89
all 28495
imp 28496 89
+ 19442 430
= 407 28498
imp 28499 89
all 28500
imp 28501 89
imp 28502 89
imp 28497 28503
imp 28504 89
imp 1566 28505
imp 959 28506
all 28507
spec 28508 5 4391
spec 28493 1 28509
mp 521 28510 4391
mp 18077 28511 19615
mp 28477 28479 28512
intro 28513
mp 521 28514 19633
mp 448 4391 28515
intro 28516
* 6 17
s 28518
+ 28519 1
= 28520 19642
imp 28521 89
all 28522
imp 28523 89
+ 19647 28518
= 240 28525
imp 28526 89
all 28527
imp 28528 89
imp 28529 89
imp 28524 28530
imp 28531 89
+ 1872 1
= 28533 19658
imp 28534 89
all 28535
imp 28536 89
+ 19663 1871
= 240 28538
imp 28539 89
all 28540
imp 28541 89
imp 28542 89
imp 28537 28543
imp 28544 89
subst 28545 525 1 19837 4391
subst 28532 608 5 19656 28546
mp 448 4391 28547
intro 28548
mp 19340 28517 28549
intro 28550
dne 28551
intro 28552
intro 28553
gen 28554
gen 28555
mp 27810 4391 28556
mp 28361 28557 4391
intro 28558
mp 28364 19338 28559
intro 28560
mp 28367 28465 28561
intro 28562
mp 28463 28464 28563
intro 28564
intro 28565
mp 28374 4391 19861
intro 28567
dne 28568
mp 19202 28566 28569
intro 28570
mp 28361 4391 4391
intro 28572
intro 28573
mp 28374 4391 28574
intro 28575
dne 28576
mp 28361 28571 28577
intro 28578
mp 28375 28579 4391
mp 28436 4391 28580
intro 28581
gen 28582
mp 28377 4391 28583
intro 28584
dne 28585
mp 28409 4391 28586
intro 28587
gen 28588
mp 28380 28382 28589
intro 28590
dne 28591
intro 28592
mp 1628 4391 19891
intro 28594
dne 28595
mp 1547 28593 28596
intro 28597
mp 1626 4391 4391
intro 28599
intro 28600
mp 1628 4391 28601
intro 28602
dne 28603
mp 1626 28598 28604
intro 28605
mp 1629 4391 4391
intro 28607
intro 28608
mp 1631 4391 28609
intro 28610
dne 28611
mp 1629 28606 28612
intro 28613
mp 1631 4391 17095
intro 28615
dne 28616
mp 424 28614 28617
intro 28618
mp 1632 28619 4391
mp 28373 4391 28620
intro 28621
gen 28622
mp 1634 4391 28623
intro 28624
dne 28625
mp 28346 4391 28626
intro 28627
gen 28628
mp 1637 4391 28629
intro 28630
dne 28631
intro 28632
gen 28633
gen 28634
mp 1675 28319 28635
intro 28636
= 7 18339
imp 28638 89
all 28639
imp 28640 89
+ 18344 5
= 407 28642
imp 28643 89
all 28644
imp 28645 89
imp 28646 89
imp 28641 28647
imp 28648 89
imp 28649 89
all 28650
imp 1598 89
all 28652
imp 28653 89
= 955 300
imp 28655 89
all 28656
imp 28657 89
imp 28658 89
imp 298 28659
imp 28660 89
imp 28661 89
all 28662
imp 28663 89
all 28664
spec 1300 525 4391
spec 28665 240 28666
spec 28654 5 28667
* 238 407
s 28669
= 7 28670
imp 28671 89
all 28672
imp 28673 89
* 1 28670
+ 28675 5
= 584 28676
imp 28677 89
all 28678
imp 28679 89
imp 28680 89
imp 28674 28681
imp 28682 89
* 238 525
s 28684
= 169 28685
imp 28686 89
all 28687
imp 28688 89
* 1 28685
+ 28690 17
= 608 28691
imp 28692 89
all 28693
imp 28694 89
imp 28695 89
imp 28689 28696
imp 28697 89
= 7 28685
imp 28699 89
all 28700
imp 28701 89
+ 28690 5
= 608 28703
imp 28704 89
all 28705
imp 28706 89
imp 28707 89
imp 28702 28708
imp 28709 89
imp 28710 104
imp 28698 28711
* 241 608
s 28713
= 169 28714
imp 28715 89
all 28716
imp 28717 89
* 1 28714
+ 28719 17
= 407 28720
imp 28721 89
all 28722
imp 28723 89
imp 28724 89
imp 28718 28725
imp 28726 89
= 7 28714
imp 28728 89
all 28729
imp 28730 89
+ 28719 5
= 407 28732
imp 28733 89
all 28734
imp 28735 89
imp 28736 89
imp 28731 28737
imp 28738 89
imp 28739 104
imp 28727 28740
all 28741
* 261 407
s 28743
= 169 28744
imp 28745 89
all 28746
imp 28747 89
* 1 28744
+ 28749 17
= 584 28750
imp 28751 89
all 28752
imp 28753 89
imp 28754 89
imp 28748 28755
imp 28756 89
= 7 28744
imp 28758 89
all 28759
imp 28760 89
+ 28749 5
= 584 28762
imp 28763 89
all 28764
imp 28765 89
imp 28766 89
imp 28761 28767
imp 28768 89
imp 28769 104
imp 28757 28770
all 28771
all 28772
= 955 329
imp 28774 89
all 28775
imp 28776 89
imp 28777 89
imp 327 28778
imp 28779 89
= 955 341
imp 28781 89
all 28782
imp 28783 89
imp 28784 89
imp 340 28785
imp 28786 89
imp 28787 104
imp 28780 28788
all 28789
all 28790
all 28791
spec 354 240 4391
spec 28792 127 28793
spec 28773 17 28794
spec 28742 1 28795
spec 28712 5 28796
imp 28683 28710
imp 2692 28798
imp 1551 19483
all 28800
spec 28801 17 4391
spec 28799 1 28802
mp 2871 28803 4391
mp 28649 28804 4391
mp 16805 28797 28805
mp 16987 28806 4391
subst 28683 1 5 28807 4391
mp 18352 4391 28808
intro 28809
gen 28810
mp 28651 28668 28811
intro 28812
dne 28813
intro 28814
intro 28815
intro 28816
gen 28817
gen 28818
gen 28819
gen 28820
gen 28821
gen 28822
gen 28823
mp 1623 28637 28824
intro 28825
imp 1328 1264
imp 1225 28827
all 28828
+ 240 17
+ 28830 1
= 28831 5
imp 28832 89
all 28833
imp 28834 89
imp 28835 89
imp 28829 28836
imp 28837 89
imp 28838 89
imp 1225 28839
imp 28840 89
imp 28841 89
all 28842
+ 1986 1
= 28844 5
imp 28845 89
all 28846
imp 28847 89
imp 28848 89
imp 1267 28849
imp 28850 89
imp 28851 89
imp 1225 28852
imp 28853 89
imp 28854 89
all 28855
imp 28856 89
spec 1277 113 4391
spec 28857 5 28858
imp 1598 307
imp 1710 28860
all 28861
all 28862
imp 28863 89
imp 1766 28864
imp 28865 89
imp 28866 89
all 28867
imp 28868 89
imp 28869 89
all 28870
imp 28871 89
imp 1566 1519
imp 1551 28873
all 28874
all 28875
imp 28876 89
all 28877
= 402 5
imp 28879 89
all 28880
imp 28881 89
imp 20647 1264
imp 1225 28883
all 28884
= 853 5
imp 28886 89
all 28887
imp 28888 89
imp 1598 1519
imp 1710 28890
all 28891
all 28892
imp 28893 89
all 28894
imp 28895 89
imp 28889 28896
imp 28885 28897
imp 1225 28898
imp 19482 1519
imp 1456 28900
all 28901
all 28902
imp 28903 89
all 28904
imp 28905 89
imp 26650 28906
imp 1267 28907
imp 1225 28908
all 28909
= 393 1464
imp 28911 89
all 28912
imp 28913 89
imp 28914 89
imp 1462 28915
imp 28916 89
imp 28917 1519
imp 1456 28918
all 28919
all 28920
imp 28921 89
all 28922
imp 28923 89
imp 16854 28924
imp 1267 28925
imp 1225 28926
all 28927
all 28928
spec 1532 127 4391
spec 28929 112 28930
spec 28910 17 28931
spec 28899 1 28932
mp 1225 28933 4391
mp 28829 28934 4391
= 402 28830
imp 28936 89
all 28937
imp 28938 89
= 853 1986
imp 28940 89
all 28941
imp 28942 89
imp 28848 28889
imp 28943 28944
= 4443 17
imp 28946 89
all 28947
imp 28948 89
imp 108 26650
imp 28949 28950
all 28951
spec 125 127 4391
spec 28952 7300 28953
spec 28945 1 28954
= 7300 7300
spec 28937 5 4391
refl 7300
law 28958
mp 28956 28957 28959
intro 28960
mp 28939 28955 28961
mp 28835 28962 4391
mp 28882 28935 28963
imp 19482 307
imp 521 28965
all 28966
all 28967
imp 28968 89
imp 17832 28969
imp 28970 89
imp 28971 89
all 28972
imp 28973 89
imp 28974 89
all 28975
imp 28976 89
= 239 28277
imp 28978 89
all 28979
imp 28980 89
* 1 28277
+ 28982 127
= 5 28983
imp 28984 89
all 28985
imp 28986 89
imp 28987 89
imp 28981 28988
imp 28989 89
= 127 18070
imp 28991 89
all 28992
imp 28993 89
imp 28994 89
imp 18068 28995
imp 28996 89
= 112 18070
imp 28998 89
all 28999
imp 29000 89
imp 29001 89
imp 18068 29002
imp 29003 89
imp 28997 29004
imp 1710 29005
all 29006
all 29007
imp 29008 89
imp 28990 29009
imp 29010 89
imp 29011 89
all 29012
imp 20647 1376
imp 1225 29014
all 29015
= 8 525
imp 29017 89
all 29018
imp 29019 89
imp 29020 1442
imp 1225 29021
all 29022
* 526 127
s 29024
= 169 29025
imp 29026 89
all 29027
imp 29028 89
* 1 29025
+ 29030 17
= 5 29031
imp 29032 89
all 29033
imp 29034 89
imp 29035 89
imp 29029 29036
imp 29037 89
= 240 1464
imp 29039 89
all 29040
imp 29041 89
imp 29042 89
imp 1462 29043
imp 29044 89
imp 29045 1478
imp 521 29046
all 29047
all 29048
imp 29049 89
imp 29038 29050
imp 29051 89
imp 29052 89
all 29053
imp 29054 89
imp 1260 29055
imp 29023 29056
imp 1438 29057
imp 1260 1332
imp 1225 29059
all 29060
= 5 16980
imp 29062 89
all 29063
imp 29064 89
imp 29065 89
imp 16979 29066
imp 29067 89
= 525 1559
imp 29069 89
all 29070
imp 29071 89
imp 29072 89
imp 1557 29073
imp 29074 89
= 112 1559
imp 29076 89
all 29077
imp 29078 89
imp 29079 89
imp 1557 29080
imp 29081 89
imp 29075 29082
imp 1456 29083
all 29084
all 29085
imp 29086 89
imp 29068 29087
imp 29088 89
imp 29089 89
all 29090
imp 29091 89
imp 1328 29092
imp 29061 29093
imp 1324 29094
all 29095
spec 1494 1 4391
spec 1493 5 29097
spec 29096 112 29098
spec 29058 17 29099
mp 1221 29100 4391
mp 29016 29101 4391
= 28844 17
imp 29103 89
all 29104
imp 29105 89
= 113 1986
imp 29107 89
all 29108
imp 29109 89
= 128 20758
imp 29111 89
all 29112
imp 29113 89
+ 20758 1
= 29115 5
imp 29116 89
all 29117
imp 29118 89
imp 29119 1504
imp 29114 29120
= 402 17
imp 29122 89
all 29123
imp 29124 89
imp 108 28882
imp 29125 29126
all 29127
spec 125 17 4391
spec 29128 28830 29129
spec 29121 5 29130
+ 17 240
= 29132 28830
spec 29108 240 4391
spec 13333 240 13334
mp 29133 29134 29135
intro 29136
mp 29110 29131 29137
mp 29106 29138 4391
mp 117 29102 29139
= 3488 611
imp 29141 89
all 29142
imp 29143 89
+ 616 525
= 17 29145
imp 29146 89
all 29147
imp 29148 89
imp 29149 89
imp 29144 29150
imp 29151 89
imp 19505 307
imp 588 29153
all 29154
all 29155
imp 29156 89
imp 29152 29157
imp 29158 89
imp 29159 89
all 29160
imp 29161 89
imp 29162 89
all 29163
imp 29164 89
spec 29163 1 4391
imp 1598 29004
imp 1710 29167
all 29168
all 29169
imp 29170 89
imp 28990 29171
imp 29172 89
spec 28972 17 4391
mp 28990 4391 4391
= 240 19414
imp 29176 89
all 29177
imp 29178 89
imp 29179 89
imp 19413 29180
imp 29181 89
= 127 19414
imp 29183 89
all 29184
imp 29185 89
imp 29186 89
imp 19413 29187
imp 29188 89
imp 29182 29189
imp 16850 29190
= 240 1559
imp 29192 89
all 29193
imp 29194 89
imp 29195 89
imp 1557 29196
imp 29197 89
imp 29075 29198
imp 588 29199
all 29200
spec 29201 5 4391
spec 29191 1 29202
mp 1710 29203 4391
* 261 584
s 29205
= 7 29206
imp 29207 89
all 29208
imp 29209 89
* 1 29206
+ 29211 5
= 955 29212
imp 29213 89
all 29214
imp 29215 89
imp 29216 89
imp 29210 29217
imp 29218 89
imp 29219 29182
imp 16850 29220
imp 19505 29075
imp 588 29222
all 29223
spec 29224 5 4391
spec 29221 1 29225
mp 1710 29226 4391
mp 1598 29227 4391
mp 28997 29204 29228
intro 29229
intro 29230
gen 29231
gen 29232
mp 29170 29175 29233
intro 29234
mp 29173 29174 29235
intro 29236
mp 28974 29166 29237
intro 29238
intro 29239
mp 29008 4391 4391
intro 29241
intro 29242
mp 29010 4391 29243
intro 29244
dne 29245
mp 29008 29240 29246
intro 29247
intro 29175
intro 29249
mp 29010 4391 29250
intro 29251
dne 29252
mp 28990 29248 29253
intro 29254
mp 29011 29255 4391
mp 29165 4391 29256
intro 29257
gen 29258
mp 29013 29140 29259
intro 29260
dne 29261
mp 28977 4391 29262
intro 29263
gen 29264
mp 28878 28964 29265
intro 29266
dne 29267
intro 29268
mp 28835 4391 4391
intro 29270
intro 29271
mp 28837 4391 29272
intro 29273
dne 29274
mp 28835 29269 29275
intro 29276
mp 28829 4391 4391
intro 29278
intro 29279
mp 28837 4391 29280
intro 29281
dne 29282
mp 28829 29277 29283
intro 29284
mp 28838 4391 4391
intro 29286
intro 29287
mp 28840 4391 29288
intro 29289
dne 29290
mp 28838 29285 29291
intro 29292
mp 1225 4391 4391
intro 29294
intro 29295
mp 28840 4391 29296
intro 29297
dne 29298
mp 1225 29293 29299
intro 29300
mp 28841 29301 4391
mp 28872 4391 29302
intro 29303
gen 29304
mp 28843 28859 29305
intro 29306
dne 29307
gen 29308
gen 29309
gen 29310
gen 29311
mp 1583 28826 29312
intro 29313
= 169 127
imp 29315 89
all 29316
imp 29317 89
imp 1566 29004
imp 29318 29319
all 29320
all 29321
imp 29322 89
all 29323
imp 29324 89
imp 1260 29325
all 29326
spec 29326 5 4391
spec 92 5 4391
mp 4059 29328 29329
intro 29330
= 169 238
imp 29332 89
all 29333
imp 29334 89
imp 29335 29319
all 29336
all 29337
imp 29338 89
all 29339
imp 29340 89
imp 1383 29341
imp 29326 29342
all 29343
imp 1197 1520
all 29345
all 29346
imp 29347 89
all 29348
imp 29349 89
imp 25629 29350
ind 29326
= 0 300
imp 29353 89
all 29354
imp 29355 89
imp 29356 89
imp 298 29357
imp 29358 89
imp 18077 29359
imp 1197 29360
all 29361
all 29362
spec 29348 0 4391
mp 29363 29364 25647
intro 29365
intro 29366
mp 29351 29352 29367
mp 1260 4391 4391
= 169 241
imp 29370 89
all 29371
imp 29372 89
imp 1598 1478
imp 29373 29374
all 29375
all 29376
imp 29377 89
all 29378
imp 29379 89
imp 19421 89
all 29381
imp 1566 89
all 29383
imp 29384 89
= 584 300
imp 29386 89
all 29387
imp 29388 89
imp 29389 89
imp 298 29390
imp 29391 89
imp 29392 89
all 29393
imp 29394 89
all 29395
spec 1300 240 4391
spec 29396 127 29397
spec 29385 5 29398
imp 19482 29082
imp 1642 29400
all 29401
all 29402
imp 29403 89
all 29404
imp 29405 89
= 5 18390
imp 29407 89
all 29408
imp 29409 89
imp 29410 89
imp 18388 29411
imp 29412 89
imp 29198 29082
imp 1551 29414
all 29415
all 29416
imp 29417 89
imp 29413 29418
imp 29419 89
imp 29420 89
all 29421
= 59 525
imp 29423 89
all 29424
imp 29425 89
imp 20647 29426
imp 1225 29427
all 29428
= 5 18457
imp 29430 89
all 29431
imp 29432 89
imp 29433 89
imp 18455 29434
imp 29435 89
= 525 1591
imp 29437 89
all 29438
imp 29439 89
imp 29440 89
imp 1589 29441
imp 29442 89
= 112 1591
imp 29444 89
all 29445
imp 29446 89
imp 29447 89
imp 1589 29448
imp 29449 89
imp 29443 29450
imp 1710 29451
all 29452
all 29453
imp 29454 89
imp 29436 29455
imp 29456 89
imp 29457 89
all 29458
imp 29459 89
imp 20647 29460
imp 29429 29461
imp 5898 29462
= 356 525
imp 29464 89
all 29465
imp 29466 89
= 59 608
imp 29468 89
all 29469
imp 29470 89
imp 1260 29471
imp 1225 29472
all 29473
= 5 18345
imp 29475 89
all 29476
imp 29477 89
imp 29478 89
imp 18343 29479
imp 29480 89
= 608 19475
imp 29482 89
all 29483
imp 29484 89
imp 29485 89
imp 19473 29486
imp 29487 89
= 112 19475
imp 29489 89
all 29490
imp 29491 89
imp 29492 89
imp 19473 29493
imp 29494 89
imp 29488 29495
imp 1456 29496
all 29497
all 29498
imp 29499 89
imp 29481 29500
imp 29501 89
imp 29502 89
all 29503
imp 29504 89
imp 29020 29505
imp 29474 29506
imp 29467 29507
all 29508
= 407 1464
imp 29510 89
all 29511
imp 29512 89
imp 29513 89
imp 1462 29514
imp 29515 89
imp 29516 1478
imp 1456 29517
all 29518
all 29519
imp 29520 89
imp 1452 29521
imp 29522 89
imp 29523 89
all 29524
imp 29525 89
imp 1260 29526
imp 1445 29527
imp 1438 29528
all 29529
all 29530
spec 1494 5 4391
spec 29531 112 29532
spec 29509 17 29533
spec 29463 1 29534
mp 1324 29535 4391
= 8 608
imp 29537 89
all 29538
imp 29539 89
imp 29540 29426
imp 1225 29541
spec 29542 1 4391
mp 1225 29543 4391
imp 28882 108
imp 5098 29545
spec 125 1 4391
spec 124 112 29547
spec 29546 240 29548
mp 1328 29549 4391
mp 3890 29550 4391
mp 29020 29544 29551
intro 29552
intro 29553
gen 29554
mp 1335 29536 29555
= 4443 127
imp 29557 89
all 29558
imp 29559 89
imp 16854 108
imp 8967 29561
spec 124 525 29547
spec 29562 112 29563
imp 18607 18741
= 8 584
imp 29566 89
all 29567
imp 29568 89
imp 1598 29569
all 29570
= 8 955
imp 29572 89
all 29573
imp 29574 89
imp 28661 29575
all 29576
all 29577
spec 1499 525 4391
spec 29578 240 29579
spec 29571 17 29580
spec 29565 1 29581
mp 19421 29582 4391
mp 29540 29564 29583
mp 29560 29584 4391
mp 1328 29556 29585
imp 19505 29450
imp 3445 29587
all 29588
all 29589
imp 29590 89
all 29591
imp 29592 89
spec 29591 1 4391
= 5 240
imp 29595 89
= 372 608
imp 29597 89
all 29598
imp 29599 89
= 525 28762
imp 29601 89
all 29602
imp 29603 89
imp 29604 89
imp 28761 29605
imp 29606 89
= 127 28762
imp 29608 89
all 29609
imp 29610 89
imp 29611 89
imp 28761 29612
imp 29613 89
imp 29607 29614
imp 29600 29615
= 240 19475
imp 29617 89
all 29618
imp 29619 89
imp 29620 89
imp 19473 29621
imp 29622 89
imp 29488 29623
imp 521 29624
all 29625
spec 29626 5 4391
spec 29616 1 29627
mp 1551 29628 4391
* 261 955
s 29630
= 7 29631
imp 29632 89
all 29633
imp 29634 89
* 1 29631
+ 29636 5
= 393 29637
imp 29638 89
all 29639
imp 29640 89
imp 29641 89
imp 29635 29642
imp 29643 89
imp 29644 29607
imp 29600 29645
imp 19529 29488
imp 521 29647
all 29648
spec 29649 5 4391
spec 29646 1 29650
mp 1551 29651 4391
mp 19482 29652 4391
mp 29198 29629 29653
intro 29654
spec 19621 240 19622
spec 19628 240 19629
mp 1642 29657 4391
mp 17705 29656 29658
mp 29596 29659 4391
mp 1551 29655 29660
mp 29082 4391 29661
intro 29662
* 6 407
s 29664
= 169 29665
imp 29666 89
all 29667
imp 29668 89
* 1 29665
+ 29670 17
= 127 29671
imp 29672 89
all 29673
imp 29674 89
imp 29675 89
imp 29669 29676
imp 29677 89
subst 5414 5 240 4391 5445
* 526 584
s 29680
= 7 29681
imp 29682 89
all 29683
imp 29684 89
* 1 29681
+ 29686 5
= 955 29687
imp 29688 89
all 29689
imp 29690 89
imp 29691 89
imp 29685 29692
imp 29693 89
* 609 407
s 29695
= 7 29696
imp 29697 89
all 29698
imp 29699 89
* 1 29696
+ 29701 5
= 127 29702
imp 29703 89
all 29704
imp 29705 89
imp 29706 89
imp 29700 29707
imp 29708 89
= 239 29681
imp 29710 89
all 29711
imp 29712 89
+ 29686 127
= 955 29714
imp 29715 89
all 29716
imp 29717 89
imp 29718 89
imp 29713 29719
imp 29720 89
* 609 955
s 29722
= 453 29723
imp 29724 89
all 29725
imp 29726 89
* 1 29723
+ 29728 240
= 393 29729
imp 29730 89
all 29731
imp 29732 89
imp 29733 89
imp 29727 29734
imp 29735 89
= 7 29723
imp 29737 89
all 29738
imp 29739 89
+ 29728 5
= 393 29741
imp 29742 89
all 29743
imp 29744 89
imp 29745 89
imp 29740 29746
imp 29747 89
imp 29748 5412
imp 29736 29749
* 846 393
s 29751
= 169 29752
imp 29753 89
all 29754
imp 29755 89
* 1 29752
+ 29757 17
= 902 29758
imp 29759 89
all 29760
imp 29761 89
imp 29762 89
imp 29756 29763
imp 29764 89
= 7 29752
imp 29766 89
all 29767
imp 29768 89
+ 29757 5
= 902 29770
imp 29771 89
all 29772
imp 29773 89
imp 29774 89
imp 29769 29775
imp 29776 89
imp 29777 104
imp 29765 29778
all 29779
* 261 902
s 29781
= 169 29782
imp 29783 89
all 29784
imp 29785 89
* 1 29782
+ 29787 17
= 483 29788
imp 29789 89
all 29790
imp 29791 89
imp 29792 89
imp 29786 29793
imp 29794 89
= 7 29782
imp 29796 89
all 29797
imp 29798 89
+ 29787 5
= 483 29800
imp 29801 89
all 29802
imp 29803 89
imp 29804 89
imp 29799 29805
imp 29806 89
imp 29807 104
imp 29795 29808
all 29809
all 29810
= 409 329
imp 29812 89
all 29813
imp 29814 89
imp 29815 89
imp 327 29816
imp 29817 89
= 409 341
imp 29819 89
all 29820
imp 29821 89
imp 29822 89
imp 340 29823
imp 29824 89
imp 29825 104
imp 29818 29826
all 29827
all 29828
all 29829
spec 354 584 4391
spec 29830 407 29831
spec 29811 240 29832
spec 29780 112 29833
spec 29750 1 29834
mp 29721 29835 4391
mp 29694 29836 4391
subst 29709 112 1 29837 4391
intro 29838
* 6 955
s 29840
= 169 29841
imp 29842 89
all 29843
imp 29844 89
* 1 29841
+ 29846 17
= 393 29847
imp 29848 89
all 29849
imp 29850 89
imp 29851 89
imp 29845 29852
imp 29853 89
subst 27487 240 5 29679 27534
subst 29854 5 240 29855 4391
mp 29694 29839 29856
subst 29678 240 5 29679 29857
mp 29082 4391 29858
intro 29859
mp 29596 29663 29860
intro 29861
dne 29862
intro 29863
intro 29864
gen 29865
gen 29866
mp 29403 29594 29867
intro 29868
intro 29869
mp 29417 4391 4391
intro 29871
intro 29872
mp 29419 4391 29873
intro 29874
dne 29875
mp 29417 29870 29876
intro 29877
mp 29413 4391 4391
intro 29879
intro 29880
mp 29419 4391 29881
intro 29882
dne 29883
mp 29413 29878 29884
intro 29885
mp 29420 29886 4391
mp 29593 4391 29887
intro 29888
gen 29889
mp 29422 29586 29890
intro 29891
dne 29892
mp 29406 4391 29893
intro 29894
gen 29895
mp 29382 29399 29896
intro 29897
dne 29898
mp 29380 4391 29899
intro 29900
gen 29901
mp 29324 29369 29902
intro 29903
dne 29904
intro 29905
= 25 168
imp 29907 89
all 29908
imp 29909 89
imp 186 108
imp 29910 29911
spec 124 193 29547
spec 29912 17 29913
spec 102 1 4391
mp 102 29914 29915
mp 1383 29916 4391
mp 1260 29906 29917
intro 29918
intro 29919
gen 29920
mp 29344 29368 29921
mp 29327 29331 29922
intro 29923
intro 29924
intro 29925
gen 29926
gen 29927
gen 29928
gen 29929
mp 1533 29314 29930
intro 29931
mp 304 4391 4391
intro 29933
intro 29934
mp 306 4391 29935
intro 29936
dne 29937
+ 5 299
= 29939 127
spec 5096 299 4391
* 5 323
+ 17 29942
= 29943 1
subst 7210 127 300 4391 8726
spec 13265 299 13266
subst 29944 300 127 29945 29946
mp 29940 29941 29947
intro 29948
mp 5098 4391 29949
intro 29950
gen 29951
mp 303 29938 29952
intro 29953
dne 29954
intro 29955
gen 29956
gen 29957
gen 29958
gen 29959
mp 1500 29932 29960
intro 29961
* 6 240
s 29963
* 29964 1
* 18384 17
s 29966
= 29965 29967
imp 29968 89
all 29969
imp 29970 89
imp 21205 29971
all 29972
imp 29973 89
all 29974
imp 204 1332
imp 1225 29976
all 29977
* 6 525
s 29979
* 29980 1
* 18298 17
s 29982
= 29981 29983
imp 29984 89
all 29985
imp 29986 89
imp 1383 29987
all 29988
imp 29989 89
all 29990
imp 29991 89
imp 29978 29992
imp 1324 29993
spec 1400 17 4391
spec 29994 5 29995
mp 1438 29996 4391
mp 1445 29997 4391
= 5 18552
imp 29999 89
all 30000
imp 30001 89
imp 30002 89
imp 18551 30003
imp 30004 89
imp 1566 29082
imp 1551 30006
all 30007
all 30008
imp 30009 89
imp 30005 30010
imp 30011 89
imp 30012 89
all 30013
imp 30014 89
* 323 5
s 30016
* 322 240
+ 30018 17
* 30017 30019
+ 240 30020
= 30021 329
imp 30022 89
all 30023
imp 30024 89
imp 30025 89
imp 327 30026
imp 30027 89
* 18451 112
s 30029
* 18450 608
+ 30031 127
* 30030 30032
+ 608 30033
= 30034 1464
imp 30035 89
all 30036
imp 30037 89
imp 30038 89
imp 1462 30039
imp 30040 89
imp 1471 30041
imp 1456 30042
all 30043
all 30044
imp 30045 89
imp 30028 30046
imp 30047 89
s 308
* 293 127
+ 30050 5
* 30049 30051
+ 127 30052
spec 30013 30053 4391
= 25 322
imp 30055 89
all 30056
imp 30057 89
imp 121 19627
spec 175 5 4391
spec 30059 293 30060
= 128 322
imp 30062 89
all 30063
imp 30064 89
imp 28882 121
imp 5696 30066
= 128 17
imp 30068 89
all 30069
imp 30070 89
imp 108 1504
imp 30071 30072
all 30073
spec 125 5 4391
spec 30074 112 30075
spec 30067 293 30076
mp 20141 30077 4391
+ 18260 1
= 30079 322
imp 30080 89
all 30081
imp 30082 89
= 128 18260
imp 30084 89
all 30085
imp 30086 89
* 51 240
= 402 30088
imp 30089 89
all 30090
imp 30091 89
+ 30088 1
= 30093 5
imp 30094 89
all 30095
imp 30096 89
imp 30097 28882
imp 30092 30098
= 853 17
imp 30100 89
all 30101
imp 30102 89
imp 108 28889
imp 30103 30104
all 30105
spec 125 112 4391
spec 30106 18237 30107
spec 30099 293 30108
= 112 18237
imp 5412 28882
spec 110 112 4391
spec 30111 18237 30112
= 1 18260
spec 56 112 4391
refl 18237
law 30116
subst 30114 18237 112 30115 30117
mp 30110 30113 30118
mp 30087 30109 30119
= 30093 246
imp 30121 89
all 30122
imp 30123 89
imp 28882 30124
imp 27971 30125
= 356 241
imp 30127 89
all 30128
imp 30129 89
+ 16748 1
= 30131 1714
imp 30132 89
all 30133
imp 30134 89
imp 108 30135
imp 30130 30136
all 30137
= 30131 148
imp 30139 89
all 30140
imp 30141 89
imp 108 30142
imp 1438 30143
all 30144
all 30145
spec 157 51 4391
spec 30146 168 30147
spec 30138 112 30148
spec 30126 112 30149
mp 27967 30150 27980
spec 92 112 4391
mp 5062 30151 30152
mp 30083 30120 30153
mp 30065 30078 30154
mp 30058 30061 30155
mp 327 4391 30156
* 1 30051
+ 30158 127
* 30159 294
+ 30160 5
= 30053 30161
spec 30023 30159 4391
s 1415
* 30164 30019
+ 240 30165
* 1 30019
+ 30167 240
* 30168 323
+ 30169 17
= 30166 30170
* 18384 1
s 30172
* 18383 525
+ 30174 5
* 30173 30175
+ 525 30176
* 1 30175
+ 30178 525
* 30179 18384
+ 30180 5
= 30177 30181
all 30182
* 18451 1
s 30184
* 18450 17
+ 30186 5
* 30185 30187
+ 17 30188
* 1 30187
+ 30190 17
* 30191 18451
+ 30192 5
= 30189 30193
all 30194
all 30195
spec 1413 293 4391
spec 30196 127 30197
spec 30183 5 30198
spec 30171 1 30199
mp 30162 30163 30200
intro 30201
mp 30025 30157 30202
intro 30203
mp 30028 4391 30204
* 1458 1
= 30206 30033
imp 30207 89
all 30208
imp 30209 89
* 18339 1
= 30211 5
imp 30212 89
all 30213
imp 30214 89
= 18803 18345
imp 30216 89
all 30217
imp 30218 89
imp 30219 89
imp 18343 30220
imp 30221 89
imp 30215 30222
imp 18352 30223
+ 30174 112
* 29967 30225
= 169 28670
imp 30227 89
all 30228
imp 30229 89
+ 28675 17
= 584 30231
imp 30232 89
all 30233
imp 30234 89
imp 30235 89
imp 30230 30236
imp 30237 89
* 28670 1
= 30239 5
imp 30240 89
all 30241
imp 30242 89
+ 584 5
= 30244 30231
imp 30245 89
all 30246
imp 30247 89
imp 30248 89
imp 30230 30249
imp 30250 89
imp 30243 30251
imp 30238 30252
all 30253
= 169 29206
imp 30255 89
all 30256
imp 30257 89
+ 29211 17
= 955 30259
imp 30260 89
all 30261
imp 30262 89
imp 30263 89
imp 30258 30264
imp 30265 89
* 29206 1
= 30267 5
imp 30268 89
all 30269
imp 30270 89
+ 955 5
= 30272 30259
imp 30273 89
all 30274
imp 30275 89
imp 30276 89
imp 30258 30277
imp 30278 89
imp 30271 30279
imp 30266 30280
all 30281
all 30282
= 393 329
imp 30284 89
all 30285
imp 30286 89
imp 30287 89
imp 327 30288
imp 30289 89
+ 393 5
= 30291 329
imp 30292 89
all 30293
imp 30294 89
imp 30295 89
imp 327 30296
imp 30297 89
imp 1419 30298
imp 30290 30299
all 30300
all 30301
all 30302
spec 1433 525 4391
spec 30303 240 30304
spec 30283 5 30305
spec 30254 1 30306
spec 30224 30226 30307
mp 1471 30308 4391
= 30206 30030
imp 30310 89
all 30311
imp 30312 89
* 526 608
s 30314
* 30315 127
s 30316
= 30211 30317
imp 30318 89
all 30319
imp 30320 89
* 30317 5
= 30211 30322
imp 30323 89
all 30324
imp 30325 89
imp 30321 30326
= 30239 17
imp 30328 89
all 30329
imp 30330 89
= 30239 69
imp 30332 89
all 30333
imp 30334 89
imp 30331 30335
all 30336
spec 1245 29964 4391
spec 30337 29967 30338
spec 30327 30225 30339
* 6 608
s 30341
* 30342 1
= 30343 30317
imp 30344 89
all 30345
imp 30346 89
imp 3075 30347
spec 30348 5 4391
mp 1456 30349 4391
mp 30313 30340 30350
mp 30210 30309 30351
intro 30352
intro 30353
gen 30354
gen 30355
mp 30045 30205 30356
intro 30357
mp 30048 30054 30358
intro 30359
mp 30015 4391 30360
intro 30361
gen 30362
mp 29975 29998 30363
intro 30364
dne 30365
intro 30366
intro 30367
intro 30368
gen 30369
gen 30370
gen 30371
gen 30372
mp 1495 29962 30373
intro 30374
mp 327 4391 4391
intro 30376
intro 30377
mp 335 4391 30378
intro 30379
dne 30380
mp 327 4391 30381
mp 333 4391 4391
intro 30383
intro 30384
mp 335 4391 30385
intro 30386
dne 30387
+ 525 17
= 30389 18552
imp 30390 89
all 30391
imp 30392 89
= 30172 17
imp 30394 89
all 30395
+ 18456 127
= 2634 30397
imp 30398 89
all 30399
imp 30400 89
* 8 18384
+ 30402 112
= 30389 30403
spec 30399 8 4391
* 18 18451
+ 30406 127
= 10177 30407
* 5 18384
+ 30409 112
subst 13118 525 30410 4391 13120
* 17 18451
+ 30412 127
+ 30413 1
= 30414 30407
* 18451 5
= 1 30416
refl 30172
law 30418
subst 30417 30172 17 4391 30419
subst 10279 17 30172 30420 10909
+ 30413 30416
= 30422 1
* 1 15311
+ 2372 112
+ 23379 30425
+ 5 30426
+ 15660 30427
+ 30424 30428
+ 1 30429
= 1 30407
= 30407 1
+ 23379 2372
+ 5 30433
+ 15660 30434
+ 30424 30435
+ 1 30436
+ 30437 112
+ 23399 16554
+ 17 30439
+ 2199 30440
+ 24623 30441
+ 5 30442
+ 30443 127
= 30444 1
+ 30436 112
+ 1 30446
+ 30442 127
+ 5 30448
= 30449 8
= 30448 1
+ 30435 112
+ 30424 30452
+ 30441 127
+ 24623 30454
+ 24623 1
= 30455 30456
= 30454 1
+ 30434 112
+ 15660 30459
+ 30440 127
+ 2199 30461
+ 2199 1
= 30462 30463
= 30461 1
+ 30433 112
+ 5 30466
+ 30439 127
+ 17 30468
= 30469 25
+ 30439 1
+ 16554 1
+ 23399 30472
= 30471 30473
+ 23533 5
+ 30475 1
+ 23533 8
= 30476 30477
all 30478
spec 23 23379 4391
spec 30479 2372 30480
spec 30474 112 30481
refl 30467
law 30483
subst 30470 30466 30426 30482 30484
+ 30440 1
+ 17 30471
= 30486 30487
+ 112 8
= 159 30489
all 30490
spec 23 5 4391
spec 30491 30433 30492
spec 30488 112 30493
subst 30465 30467 30427 30485 30494
refl 30460
law 30496
subst 30464 30459 30427 30495 30497
+ 30441 1
+ 2199 30486
= 30499 30500
+ 24059 5
+ 30502 1
+ 24059 8
= 30503 30504
all 30505
spec 23 15660 4391
spec 30506 30434 30507
spec 30501 112 30508
subst 30458 30460 30428 30498 30509
refl 30453
law 30511
subst 30457 30452 30428 30510 30512
+ 30442 1
+ 24623 30499
= 30514 30515
+ 24629 5
+ 30517 1
+ 24629 8
= 30518 30519
all 30520
spec 23 30424 4391
spec 30521 30435 30522
spec 30516 112 30523
subst 30451 30453 30429 30513 30524
refl 30447
law 30526
subst 30450 30446 30429 30525 30527
+ 30443 1
+ 5 30514
= 30529 30530
spec 23 1 4391
spec 22 30436 30532
spec 30531 112 30533
subst 30445 30447 30430 30528 30534
= 30407 13191
= 30406 1
+ 15311 240
+ 51 30538
* 13 30539
+ 23372 525
+ 51 30541
* 13228 30542
= 30543 1
+ 30424 15660
+ 1 30545
+ 30546 30434
+ 24623 2199
+ 5 30548
+ 30549 30440
= 30550 1
+ 30545 30434
+ 1 30552
+ 30548 30440
+ 5 30554
= 30555 8
+ 30548 1
+ 24623 30463
= 30557 30558
spec 30521 15660 30522
spec 30559 30434 30560
refl 30553
law 30562
subst 30556 30552 30436 30561 30563
+ 30549 1
+ 5 30557
= 30565 30566
spec 22 30545 30532
spec 30567 30434 30568
subst 30551 30553 30437 30564 30569
* 1 30539
* 5 30539
+ 30571 30572
* 5 30542
* 17 30542
+ 30574 30575
= 30576 1
+ 30546 30572
+ 30549 30575
= 30579 30565
= 30575 1
* 5 30538
+ 21625 30582
* 17 51
* 17 30541
+ 30584 30585
= 30586 1
+ 5 30582
+ 17 30585
= 30589 25
+ 23372 1
* 17 30591
+ 23399 70
= 30592 30593
spec 24571 15311 24572
spec 30594 240 30595
refl 30588
law 30597
subst 30590 30582 30433 30596 30598
+ 1 30585
= 30586 30600
spec 53 5 4391
refl 30583
law 30603
subst 30601 21625 5 30602 30604
subst 30587 30588 30434 30599 30605
* 17 356
+ 30584 70
= 30607 30608
spec 24571 51 24572
spec 30609 30538 30610
subst 30581 30583 30434 30606 30611
refl 30578
law 30613
subst 30580 30572 30434 30612 30614
+ 1 30575
= 30576 30616
= 30574 1
* 1 30538
+ 52 30619
* 5 30541
+ 21625 30621
= 30622 1
+ 1 30619
+ 5 30621
= 30625 8
* 5 30591
+ 24623 59
= 30627 30628
spec 74 1 4391
spec 73 15311 30630
spec 30629 240 30631
refl 30624
law 30633
subst 30626 30619 30545 30632 30634
+ 1 30621
= 30622 30636
refl 30620
law 30638
subst 30637 52 1 21628 30639
subst 30623 30624 30546 30635 30640
* 5 356
+ 21625 59
= 30642 30643
spec 73 51 30630
spec 30644 30538 30645
subst 30618 30620 30546 30641 30646
refl 30573
law 30648
subst 30617 30571 30546 30647 30649
subst 30577 30578 30547 30615 30650
* 13228 1
+ 59 70
= 30652 30653
spec 80 1 4391
spec 79 5 30655
spec 30654 30539 30656
subst 30544 30573 30547 30651 30657
subst 30544 30547 30437 30570 30658
* 13 18384
* 13228 18451
= 30661 30652
= 18451 1
+ 30538 51
+ 30541 51
= 30665 1
+ 15311 22325
+ 23372 356
+ 51 30591
= 30668 30669
+ 23401 8
+ 23401 1
+ 5 30672
= 30671 30673
all 30674
spec 34 15311 4391
spec 30675 51 30676
spec 30670 240 30677
+ 15311 22354
+ 23372 7256
= 30680 30591
refl 30679
law 30682
subst 30681 22354 22325 22357 30683
+ 30541 1
+ 23372 853
= 30685 30686
+ 23401 5
+ 30688 1
= 30689 30671
all 30690
spec 23 15311 4391
spec 30691 240 30692
spec 30687 51 30693
subst 30666 30679 30667 30684 30694
subst 30666 30667 30539 30678 30695
s 30538
= 1 30665
+ 30538 0
s 30699
+ 30541 0
s 30701
= 30702 193
add0 30538
law 30704
refl 30700
law 30706
subst 30703 30699 30538 30705 30707
addS 30538 0
law 30709
subst 30666 30700 30697 30708 30710
refl 30664
law 30712
subst 30698 30664 30697 30711 30713
= 18451 193
= 18450 1
+ 51 127
* 30717 240
* 22325 525
= 30719 1
+ 240 15311
spec 22355 15311 22356
+ 30088 15311
* 51 525
+ 30724 23372
+ 1 23372
= 30725 30726
spec 56 240 4391
refl 30723
law 30729
subst 30727 30088 240 30728 30730
= 24578 24580
spec 22620 127 22621
spec 30732 240 30733
subst 30720 30723 30721 30731 30734
subst 30720 30721 30538 30722 30735
= 18450 16501
= 241 1
+ 127 51
spec 25029 51 25030
= 1 22354
= 22354 1
s 21479
= 22361 193
add0 127
law 30745
refl 30743
law 30747
subst 30744 21479 127 30746 30748
addS 127 0
law 30750
subst 30742 30743 238 30749 30751
refl 30739
law 30753
subst 30741 30739 238 30752 30754
subst 30738 30739 30717 30740 30755
refl 18383
law 30757
subst 30737 238 30717 30756 30758
subst 30716 30718 30538 30736 30759
refl 18384
law 30761
subst 30715 18383 30538 30760 30762
subst 30663 30697 30664 30714 30763
subst 30663 30664 30539 30696 30764
refl 30660
law 30766
subst 30662 18384 30539 30765 30767
= 30406 18456
refl 30402
law 30770
subst 30769 8 13 13267 30771
subst 30537 30660 30540 30768 30772
subst 30537 30540 30437 30659 30773
refl 30403
law 30775
subst 30536 30402 30437 30774 30776
subst 30432 30438 30430 30535 30777
subst 30431 30403 30430 30778 30776
+ 30427 30546
+ 16554 127
+ 23399 30781
+ 17 30782
+ 30783 30549
= 30784 1
+ 15660 30426
+ 30424 30786
+ 1 30787
+ 5 30788
+ 2199 30782
+ 24623 30790
+ 5 30791
+ 17 30792
= 30793 1
+ 5 30787
+ 1 30795
+ 17 30791
+ 5 30797
= 30798 8
= 30797 1
+ 5 30786
+ 30424 30801
+ 17 30790
+ 24623 30803
= 30804 30456
+ 17 30463
+ 2199 25
= 30806 30807
+ 5 113
= 30489 30809
all 30810
spec 34 5 4391
spec 30811 15660 30812
spec 30808 30426 30813
refl 30802
law 30815
subst 30805 30801 30428 30814 30816
+ 17 30456
+ 24623 25
= 30818 30819
spec 30811 30424 30812
spec 30820 30786 30821
subst 30800 30802 30429 30817 30822
refl 30796
law 30824
subst 30799 30795 30429 30823 30825
spec 30811 1 30812
spec 32 30787 30827
subst 30794 30796 30430 30826 30828
+ 30426 30546
+ 5 30830
+ 30782 30549
+ 17 30832
= 30833 25
= 30832 1
+ 15660 30425
+ 30424 30836
+ 1 30837
+ 23379 30838
+ 2199 30781
+ 24623 30840
+ 5 30841
+ 23399 30842
= 30843 1
+ 23379 30837
+ 1 30845
+ 23399 30841
+ 5 30847
= 30848 8
= 30847 1
+ 23379 30836
+ 30424 30851
+ 23399 30840
+ 24623 30853
= 30854 30456
+ 23399 30463
+ 23399 1
+ 2199 30857
= 30856 30858
+ 23533 1
+ 5 30860
= 30477 30861
all 30862
spec 34 23379 4391
spec 30863 15660 30864
spec 30859 30425 30865
refl 30852
law 30867
subst 30855 30851 30786 30866 30868
+ 23399 30456
+ 24623 30857
= 30870 30871
spec 30863 30424 30864
spec 30872 30836 30873
subst 30850 30852 30787 30869 30874
refl 30846
law 30876
subst 30849 30845 30787 30875 30877
+ 23399 8
+ 5 30857
= 30879 30880
spec 30863 1 30864
spec 30881 30837 30882
subst 30844 30846 30788 30878 30883
+ 30425 30546
+ 23379 30885
+ 30781 30549
+ 23399 30887
= 30888 30857
= 30887 1
+ 15660 112
+ 30424 30891
+ 1 30892
+ 2372 30893
+ 2199 127
+ 24623 30895
+ 5 30896
+ 16554 30897
= 30898 1
+ 2372 30892
+ 1 30900
+ 16554 30896
+ 5 30902
= 30903 8
= 30902 1
+ 2372 30891
+ 30424 30906
+ 16554 30895
+ 24623 30908
= 30909 30456
+ 16554 30463
+ 2199 30472
= 30911 30912
+ 16329 8
+ 5 22663
= 30914 30915
all 30916
spec 34 2372 4391
spec 30917 15660 30918
spec 30913 112 30919
refl 30907
law 30921
subst 30910 30906 30836 30920 30922
+ 16554 30456
+ 24623 30472
= 30924 30925
spec 30917 30424 30918
spec 30926 30891 30927
subst 30905 30907 30837 30923 30928
refl 30901
law 30930
subst 30904 30900 30837 30929 30931
+ 16554 8
+ 5 30472
= 30933 30934
spec 30917 1 30918
spec 30935 30892 30936
subst 30899 30901 30838 30932 30937
+ 112 30546
+ 2372 30939
+ 127 30549
+ 16554 30941
= 30942 30472
= 30941 1
+ 112 30545
+ 1 30945
+ 127 30548
+ 5 30947
= 30948 8
= 30947 1
+ 112 15660
+ 30424 30951
+ 127 2199
+ 24623 30953
= 30954 30456
spec 13192 15660 13193
refl 30952
law 30957
subst 30955 30951 30891 30956 30958
+ 127 30456
+ 24623 128
= 30960 30961
spec 13204 30424 13205
spec 30962 15660 30963
subst 30950 30952 30892 30959 30964
refl 30946
law 30966
subst 30949 30945 30892 30965 30967
spec 13204 1 13205
spec 13166 30545 30969
subst 30944 30946 30893 30968 30970
refl 30940
law 30972
subst 30943 30939 30893 30971 30973
+ 30781 1
+ 16554 128
= 30975 30976
+ 16329 5
+ 30978 1
= 30979 30914
all 30980
spec 23 2372 4391
spec 30981 112 30982
spec 30977 30546 30983
subst 30890 30940 30894 30974 30984
subst 30890 30894 30838 30938 30985
refl 30886
law 30987
subst 30889 30885 30838 30986 30988
+ 30782 1
+ 23399 30975
= 30990 30991
spec 30479 30425 30480
spec 30992 30546 30993
subst 30835 30886 30839 30989 30994
subst 30835 30839 30788 30884 30995
refl 30831
law 30997
subst 30834 30830 30788 30996 30998
+ 30783 1
+ 17 30990
= 31000 31001
spec 30491 30426 30492
spec 31002 30546 31003
subst 30785 30831 30789 30999 31004
subst 30785 30789 30430 30829 31005
+ 30427 30172
+ 30783 30416
= 31008 31000
= 30416 1
* 30539 1
* 30542 5
= 31012 1
* 30538 1
+ 55 31014
* 30541 5
+ 357 31016
= 31017 1
+ 1 31014
+ 5 31016
= 31020 8
= 31016 1
* 15311 1
+ 31023 7246
* 23372 5
+ 31025 23924
= 31026 1
+ 30424 7246
+ 24623 23924
= 31029 30456
refl 31028
law 31031
subst 31030 7246 15660 23928 31032
= 31026 24587
= 31025 1
* 127 15660
* 240 2199
= 31037 1
* 15404 240
* 2372 1
* 5 7246
= 31040 31041
spec 85 127 15368
spec 31042 240 31043
* 3680 240
* 7245 525
= 31046 16501
= 7246 15660
spec 66 127 4391
spec 31048 1 31049
refl 31045
law 31051
subst 31047 3680 15404 31050 31052
= 1 31046
spec 24291 1 24292
spec 23858 240 31055
subst 31054 31045 31036 31056 31052
subst 31038 31045 31039 31053 31057
subst 31038 31039 30424 31044 31058
* 127 7246
* 240 23924
= 31061 7246
refl 31060
law 31063
subst 31062 7246 15660 23928 31064
spec 24795 1 24796
subst 31035 31060 31036 31065 31066
subst 31035 31036 30424 31059 31067
refl 31024
law 31069
subst 31034 31023 30424 31068 31070
subst 31027 31028 30545 31033 31071
* 30541 1
+ 24793 22586
= 31073 31074
* 30688 1
+ 24819 59
= 31076 31077
all 31078
spec 80 15311 4391
spec 31079 240 31080
spec 31075 1 31081
subst 31022 31024 30545 31072 31082
refl 31019
law 31084
subst 31021 31014 30545 31083 31085
+ 1 31016
= 31017 31087
refl 31015
law 31089
subst 31088 55 1 24589 31090
subst 31018 31019 30546 31086 31091
* 30542 1
+ 55 31073
= 31093 31094
spec 22620 30538 22621
spec 31095 1 31096
subst 31013 31015 30546 31092 31097
= 30416 64
subst 31099 18384 30539 30765 30419
subst 31010 31011 30546 31098 31100
refl 31007
law 31102
subst 31009 30172 30546 31101 31103
+ 1 30416
= 30422 31105
= 30413 1
= 30413 13191
= 30412 1
= 30412 70
refl 30409
law 31111
subst 31110 18384 30539 30765 31112
subst 31109 30572 30434 30612 31113
refl 30410
law 31115
subst 31108 30409 30434 31114 31116
subst 31107 30459 30427 30495 31117
+ 30410 30172
refl 31119
law 31120
subst 31106 30410 30427 31118 31121
subst 30423 31007 30780 31104 31122
subst 30423 30780 30430 31006 31123
subst 30423 30430 30403 30779 31124
subst 30415 30172 17 30421 31125
subst 30408 30410 525 30411 31126
mp 30404 30405 31127
intro 31128
mp 30401 4391 31129
intro 31130
gen 31131
mp 30396 4391 31132
intro 31133
dne 31134
mp 30393 4391 31135
intro 31136
gen 31137
mp 332 30388 31138
intro 31139
dne 31140
mp 1424 30382 31141
intro 31142
intro 31143
intro 31144
gen 31145
gen 31146
gen 31147
gen 31148
gen 31149
mp 1434 30375 31150
intro 31151
+ 10392 17
* 1534 31153
+ 112 31154
= 31155 1
* 1 10395
* 112 112
* 17 31158
* 1 31159
+ 17 10395
+ 5 31161
+ 31160 31162
+ 31157 31163
+ 23369 31164
+ 64 31165
* 5 31153
+ 31167 112
* 31168 238
+ 31169 17
= 1 31170
= 31170 1
+ 31160 31161
+ 31157 31173
+ 23369 31174
+ 64 31175
+ 31176 5
* 5 15308
* 127 127
* 112 31179
* 5 31180
+ 112 15308
+ 31181 31182
+ 31178 31183
+ 23410 31184
+ 10394 31185
+ 31186 17
= 31187 1
+ 31175 5
+ 64 31189
+ 31185 17
+ 10394 31191
= 31192 24138
= 31191 1
+ 31174 5
+ 23369 31195
+ 31184 17
+ 23410 31197
= 31198 23438
= 31197 1
+ 31173 5
+ 31157 31201
+ 31183 17
+ 31178 31203
+ 31178 1
= 31204 31205
= 31203 1
+ 31161 5
+ 31160 31208
+ 31182 17
+ 31181 31210
+ 31181 1
= 31211 31212
= 31210 1
+ 5 10395
+ 17 31215
+ 112 25
+ 17 113
= 31217 31218
spec 13167 5 13168
spec 31219 10395 31220
+ 17 24115
+ 15308 17
+ 112 31223
= 31224 113
spec 15348 5 15349
refl 31222
law 31227
subst 31225 24115 31215 31226 31228
+ 31182 1
+ 112 15346
= 31230 31231
spec 13217 10395 13218
spec 31232 5 31233
subst 31214 31222 31216 31229 31234
subst 31214 31216 31162 31221 31235
refl 31209
law 31237
subst 31213 31208 31162 31236 31238
+ 31183 1
+ 31181 31230
= 31240 31241
* 240 240
* 127 31243
* 17 31244
+ 31245 5
+ 31246 1
+ 31245 8
= 31247 31248
all 31249
spec 23 31160 4391
spec 31250 31161 31251
spec 31242 5 31252
subst 31207 31209 31163 31239 31253
refl 31202
law 31255
subst 31206 31201 31163 31254 31256
+ 31184 1
+ 31178 31240
= 31258 31259
* 17 15311
+ 31261 5
+ 31262 1
+ 31261 8
= 31263 31264
all 31265
spec 23 31157 4391
spec 31266 31173 31267
spec 31260 5 31268
subst 31200 31202 31164 31257 31269
refl 31196
law 31271
subst 31199 31195 31164 31270 31272
+ 31185 1
+ 23410 31258
= 31274 31275
spec 23813 31174 23814
spec 31276 5 31277
subst 31194 31196 31165 31273 31278
refl 31190
law 31280
subst 31193 31189 31165 31279 31281
+ 31186 1
+ 10394 31274
= 31283 31284
spec 25049 31175 25050
spec 31285 5 31286
subst 31188 31190 31166 31282 31287
= 31170 42
= 31169 1
+ 31157 17
+ 64 31291
+ 51 112
* 31292 31293
+ 31178 112
+ 10394 31295
* 31296 30717
= 31297 1
+ 64 23369
+ 31299 31174
+ 10394 23410
+ 31301 1
+ 10394 23438
= 31302 31303
spec 25049 23369 25050
spec 31304 31174 31305
* 64 31293
* 31291 31293
+ 31307 31308
* 10394 30717
* 31295 30717
+ 31310 31311
= 31312 1
+ 31299 31308
+ 31301 31311
= 31315 31302
= 31311 1
+ 31157 31160
+ 31318 31161
+ 31178 31181
+ 31320 1
+ 31178 31212
= 31321 31322
spec 31266 31160 31267
spec 31323 31161 31324
* 31157 31293
* 17 31293
+ 31326 31327
* 31178 30717
* 112 30717
+ 31329 31330
= 31331 1
+ 31318 31327
+ 31320 31330
= 31334 31321
= 31330 1
+ 30584 10395
+ 7230 15308
= 31338 15347
spec 53 17 4391
refl 31337
law 31341
subst 31339 30584 17 31340 31342
* 112 356
+ 7230 1234
= 31344 31345
* 127 8
* 127 5
+ 31348 3680
= 31347 31349
all 31350
spec 74 17 4391
spec 31351 51 31352
spec 31346 112 31353
subst 31336 31337 31161 31343 31354
refl 31333
law 31356
subst 31335 31327 31161 31355 31357
+ 1 31330
= 31331 31359
= 31329 1
* 31157 51
* 31157 112
+ 31362 31363
* 31178 51
* 31178 127
+ 31365 31366
= 31367 1
+ 31157 31363
+ 31178 31366
= 31370 31205
= 31366 1
* 10395 112
* 1 31373
* 15308 127
* 5 31375
= 31376 59
* 15308 1
* 112 3680
= 31378 31379
* 31348 1
* 127 59
= 31381 31382
all 31383
spec 86 17 4391
spec 31384 112 31385
spec 31380 112 31386
refl 31374
law 31388
subst 31377 31373 31159 31387 31389
* 31178 1
* 5 31378
= 31391 31392
spec 85 10395 15368
spec 31393 112 31394
subst 31372 31374 31160 31390 31395
refl 31369
law 31397
subst 31371 31363 31160 31396 31398
+ 1 31366
= 31367 31400
spec 53 31157 4391
refl 31364
law 31403
subst 31401 31362 31157 31402 31404
subst 31368 31369 31318 31399 31405
* 31178 356
+ 31365 31391
= 31407 31408
* 31261 8
* 31261 5
* 31261 1
+ 31411 31412
= 31410 31413
all 31414
spec 74 31157 4391
spec 31415 51 31416
spec 31409 112 31417
subst 31361 31364 31318 31406 31418
refl 31328
law 31420
subst 31360 31326 31318 31419 31421
subst 31332 31333 31319 31358 31422
* 31295 1
+ 31391 1234
= 31424 31425
* 31262 1
+ 31412 59
= 31427 31428
all 31429
spec 80 31157 4391
spec 31430 17 31431
spec 31426 31293 31432
subst 31317 31328 31319 31423 31433
subst 31317 31319 31174 31325 31434
refl 31314
law 31436
subst 31316 31308 31174 31435 31437
+ 1 31311
= 31312 31439
= 31310 1
* 64 51
+ 31442 24064
* 10394 51
+ 31444 24067
= 31445 1
+ 64 24064
+ 10394 24067
= 31448 24138
refl 31447
law 31450
subst 31449 24064 23369 24107 31451
+ 1 24067
= 31445 31453
spec 53 64 4391
refl 31443
law 31456
subst 31454 31442 64 31455 31457
subst 31446 31447 31299 31452 31458
* 10394 356
+ 31444 15417
= 31460 31461
spec 25010 51 25011
spec 31462 112 31463
subst 31441 31443 31299 31459 31464
refl 31309
law 31466
subst 31440 31307 31299 31465 31467
subst 31313 31314 31300 31438 31468
* 31296 1
+ 15417 31424
= 31470 31471
spec 24120 31291 24121
spec 31472 31293 31473
subst 31298 31309 31300 31469 31474
subst 31298 31300 31176 31306 31475
* 31292 261
* 31296 238
= 31478 31470
= 238 1
+ 112 51
spec 13192 51 13193
= 1 30739
= 30739 1
s 7302
= 30743 193
refl 31485
law 31487
subst 31486 7302 112 7304 31488
addS 112 0
law 31490
subst 31484 31485 261 31489 31491
refl 31481
law 31493
subst 31483 31481 261 31492 31494
subst 31480 31481 31293 31482 31495
refl 31477
law 31497
subst 31479 261 31293 31496 31498
* 1 238
= 31169 31500
= 31168 1
+ 64 31157
+ 31503 17
+ 10394 31178
+ 31505 1
+ 10394 31205
= 31506 31507
spec 25049 31157 25050
spec 31508 17 31509
= 31168 10177
= 31167 1
* 1 31215
* 5 25
+ 10394 59
= 31514 31515
spec 73 5 30630
spec 31516 10395 31517
= 31167 59
= 31153 1
= 31153 42
refl 1403
law 31522
subst 31521 1313 10395 15407 31523
subst 31520 24115 31215 31226 31524
refl 1406
law 31526
subst 31519 1403 31215 31525 31527
subst 31512 31513 31503 31518 31528
refl 1407
law 31530
subst 31511 1406 31503 31529 31531
subst 31502 31504 31292 31510 31532
refl 1408
law 31534
subst 31501 1407 31292 31533 31535
subst 31290 31477 31294 31499 31536
subst 31290 31294 31176 31476 31537
refl 1409
law 31539
subst 31289 1408 31176 31538 31540
subst 31172 31177 31166 31288 31541
subst 31171 1409 31166 31542 31540
+ 31160 31215
+ 31157 31544
+ 23369 31545
+ 64 31546
+ 17 31547
+ 17 15308
+ 31181 31549
+ 31178 31550
+ 23410 31551
+ 10394 31552
+ 112 31553
= 31554 1
+ 17 31546
+ 64 31556
+ 112 31552
+ 10394 31558
= 31559 24138
= 31558 1
+ 17 31545
+ 23369 31562
+ 112 31551
+ 23410 31564
= 31565 23438
= 31564 1
+ 17 31544
+ 31157 31568
+ 112 31550
+ 31178 31570
= 31571 31205
= 31570 1
+ 31160 31216
+ 112 31549
+ 31181 31575
= 31576 31212
refl 31574
law 31578
subst 31577 31216 31162 31221 31579
+ 112 31212
+ 31181 113
= 31581 31582
spec 13167 31160 13168
spec 31583 31215 31584
subst 31573 31574 31163 31580 31585
refl 31569
law 31587
subst 31572 31568 31163 31586 31588
+ 112 31205
+ 31178 113
= 31590 31591
spec 13167 31157 13168
spec 31592 31544 31593
subst 31567 31569 31164 31589 31594
refl 31563
law 31596
subst 31566 31562 31164 31595 31597
+ 112 23438
+ 23410 113
= 31599 31600
spec 13167 23369 13168
spec 31601 31545 31602
subst 31561 31563 31165 31598 31603
refl 31557
law 31605
subst 31560 31556 31165 31604 31606
+ 112 24138
+ 10394 113
= 31608 31609
spec 13167 64 13168
spec 31610 31546 31611
subst 31555 31557 31166 31607 31612
= 31155 113
= 31154 1
+ 1 3413
+ 51 31616
* 31617 31215
+ 5 15309
+ 51 31619
* 31620 31549
= 31621 1
+ 23369 31318
+ 64 31623
+ 31215 31624
+ 23410 31320
+ 10394 31626
+ 31549 31627
= 31628 1
+ 31160 10395
+ 31157 31630
+ 23369 31631
+ 64 31632
+ 5 31633
+ 31181 15308
+ 31178 31635
+ 23410 31636
+ 10394 31637
+ 17 31638
= 31639 1
+ 5 31632
+ 64 31641
+ 17 31637
+ 10394 31643
= 31644 24138
= 31643 1
+ 5 31631
+ 23369 31647
+ 17 31636
+ 23410 31649
= 31650 23438
= 31649 1
+ 5 31630
+ 31157 31653
+ 17 31635
+ 31178 31655
= 31656 31205
+ 17 31212
+ 31181 25
= 31658 31659
spec 30811 31160 30812
spec 31660 10395 31661
refl 31654
law 31663
subst 31657 31653 31544 31662 31664
+ 17 31205
+ 31178 25
= 31666 31667
spec 30811 31157 30812
spec 31668 31630 31669
subst 31652 31654 31545 31665 31670
refl 31648
law 31672
subst 31651 31647 31545 31671 31673
+ 17 23438
+ 23410 25
= 31675 31676
spec 30811 23369 30812
spec 31677 31631 31678
subst 31646 31648 31546 31674 31679
refl 31642
law 31681
subst 31645 31641 31546 31680 31682
+ 17 24138
+ 10394 25
= 31684 31685
spec 30811 64 30812
spec 31686 31632 31687
subst 31640 31642 31547 31683 31688
+ 10395 31624
+ 5 31690
+ 15308 31627
+ 17 31692
= 31693 25
= 31692 1
+ 10395 31623
+ 64 31696
+ 15308 31626
+ 10394 31698
= 31699 24138
= 31698 1
+ 10395 31318
+ 23369 31702
+ 15308 31320
+ 23410 31704
= 31705 23438
= 31704 1
+ 10395 31160
+ 31157 31708
+ 15308 31181
+ 31178 31710
= 31711 31205
spec 15348 31160 15349
refl 31709
law 31714
subst 31712 31708 31630 31713 31715
+ 15308 31205
+ 31178 15346
= 31717 31718
+ 15311 8
+ 5 15642
= 31720 31721
all 31722
spec 34 10395 4391
spec 31723 31157 31724
spec 31719 31160 31725
subst 31707 31709 31631 31716 31726
refl 31703
law 31728
subst 31706 31702 31631 31727 31729
+ 15308 23438
+ 23410 15346
= 31731 31732
spec 31723 23369 31724
spec 31733 31318 31734
subst 31701 31703 31632 31730 31735
refl 31697
law 31737
subst 31700 31696 31632 31736 31738
+ 15308 24138
+ 10394 15346
= 31740 31741
spec 31723 64 31724
spec 31742 31623 31743
subst 31695 31697 31633 31739 31744
refl 31691
law 31746
subst 31694 31690 31633 31745 31747
+ 31549 1
+ 17 15346
= 31749 31750
spec 30491 10395 30492
spec 31751 31624 31752
subst 31629 31691 31634 31748 31753
subst 31629 31634 31547 31689 31754
* 51 31215
* 31616 31215
+ 31756 31757
* 51 31549
* 31619 31549
+ 31759 31760
= 31761 1
+ 31215 31757
+ 31549 31760
= 31764 31749
= 31760 1
+ 23369 31160
+ 31503 31767
+ 23410 31181
+ 31505 31769
= 31770 1
+ 31157 31767
+ 64 31772
+ 31178 31769
+ 10394 31774
= 31775 24138
+ 31178 23438
+ 23410 31205
= 31777 31778
+ 31261 1
+ 5 31780
= 31264 31781
all 31782
spec 34 31157 4391
spec 31783 23369 31784
spec 31779 31160 31785
refl 31773
law 31787
subst 31776 31772 31623 31786 31788
spec 31508 31767 31509
subst 31771 31773 31624 31789 31790
* 3413 31215
+ 31513 31792
* 5 31549
* 15309 31549
+ 31794 31795
= 31796 1
+ 31503 31792
+ 31505 31795
= 31799 31506
= 31795 1
* 3413 5
* 3413 10395
+ 31802 31803
* 15309 17
* 15309 15308
+ 31805 31806
= 31807 1
+ 23369 31803
+ 23410 31806
= 31810 23438
= 31806 1
* 112 10395
* 1 31813
* 127 15308
* 5 31815
= 31816 59
= 31815 1
* 1313 112
* 10392 127
= 31820 15404
refl 31819
law 31822
subst 31821 1313 10395 15407 31823
= 1 31820
* 10392 1
* 127 1234
= 31826 31827
spec 23859 17 23860
spec 31828 112 31829
subst 31825 31819 31813 31830 31823
subst 31818 31819 31373 31824 31831
subst 31818 31373 31159 31387 31832
refl 31814
law 31834
subst 31817 31813 31159 31833 31835
* 15309 1
* 5 3680
= 31837 31838
spec 85 112 15368
spec 31839 10395 31840
subst 31812 31814 31160 31836 31841
refl 31809
law 31843
subst 31811 31803 31160 31842 31844
+ 1 31806
= 31807 31846
= 31805 1
* 1 148
* 5 146
= 31850 59
spec 15405 5 15406
refl 31849
law 31853
subst 31851 148 3473 31852 31854
spec 31839 5 31840
subst 31848 31849 23369 31855 31856
refl 31804
law 31858
subst 31847 31802 23369 31857 31859
subst 31808 31809 31767 31845 31860
* 15309 25
+ 31805 31837
= 31862 31863
* 15312 8
* 15312 5
* 15312 1
+ 31866 31867
= 31865 31868
all 31869
spec 74 3413 4391
spec 31870 5 31871
spec 31864 10395 31872
subst 31801 31804 31767 31861 31873
refl 31798
law 31875
subst 31800 31792 31767 31874 31876
+ 1 31795
= 31796 31878
refl 31793
law 31880
subst 31879 31513 31503 31518 31881
subst 31797 31798 31768 31877 31882
* 31619 1
+ 59 31837
= 31884 31885
spec 79 3413 30655
spec 31886 31215 31887
subst 31766 31793 31768 31883 31888
subst 31766 31768 31624 31791 31889
refl 31763
law 31891
subst 31765 31757 31624 31890 31892
+ 1 31760
= 31761 31894
= 31759 1
* 51 10395
+ 357 31897
* 51 15308
+ 16748 31899
= 31900 1
+ 5 31897
+ 17 31899
= 31903 25
spec 56 10395 4391
refl 31902
law 31906
subst 31904 31897 10395 31905 31907
+ 1 31899
= 31900 31909
refl 31898
law 31911
subst 31910 357 5 24198 31912
subst 31901 31902 31215 31908 31913
* 51 25
+ 16748 55
= 31915 31916
spec 24040 5 24041
spec 31917 10395 31918
subst 31896 31898 31215 31914 31919
refl 31758
law 31921
subst 31895 31756 31215 31920 31922
subst 31762 31763 31625 31893 31923
* 31620 1
+ 55 31884
= 31925 31926
spec 22620 31616 22621
spec 31927 31215 31928
subst 31622 31758 31625 31924 31929
subst 31622 31625 31547 31755 31930
* 31617 1403
* 31620 31153
= 31933 31925
refl 31932
law 31935
subst 31934 1403 31215 31525 31936
* 1 31153
= 31154 31938
= 1534 1
+ 31616 51
+ 31619 51
= 31942 1
+ 51 3413
+ 1 31944
+ 5 356
= 31946 22273
spec 34 1 4391
spec 33 51 31948
spec 31947 3413 31949
+ 3413 51
+ 1 31951
+ 15309 51
+ 5 31953
= 31954 8
+ 15309 1
+ 1 15309
= 31956 31957
spec 15 3413 4391
spec 31958 51 31959
refl 31952
law 31961
subst 31955 31951 31944 31960 31962
+ 31619 1
+ 5 31956
= 31964 31965
spec 22 3413 30532
spec 31966 51 31967
subst 31943 31952 31945 31963 31968
subst 31943 31945 31617 31950 31969
s 31616
= 1 31942
+ 31616 0
s 31973
+ 31619 0
s 31975
= 31976 193
add0 31616
law 31978
refl 31974
law 31980
subst 31977 31973 31616 31979 31981
addS 31616 0
law 31983
subst 31943 31974 31971 31982 31984
refl 31941
law 31986
subst 31972 31941 31971 31985 31987
= 1534 193
= 246 1
* 31293 1
* 30717 5
= 31992 1
+ 55 1234
+ 357 31348
= 31995 1
+ 1 1234
+ 5 31348
= 31998 8
spec 15405 1 15406
refl 31997
law 32001
subst 31999 1234 3413 32000 32002
+ 1 31348
= 31995 32004
refl 31994
law 32006
subst 32005 55 1 24589 32007
subst 31996 31997 31616 32003 32008
* 30717 1
+ 55 3680
= 32010 32011
spec 22620 112 22621
spec 32012 1 32013
subst 31993 31994 31616 32009 32014
= 246 64
refl 266
law 32017
subst 32016 261 31293 31496 32018
subst 31990 31991 31616 32015 32019
refl 1402
law 32021
subst 31989 266 31616 32020 32022
subst 31940 31971 31941 31988 32023
subst 31940 31941 31617 31970 32024
refl 1404
law 32026
subst 31939 1402 31617 32025 32027
subst 31615 31932 31618 31937 32028
subst 31615 31618 31547 31931 32029
refl 1405
law 32031
subst 31614 1404 31547 32030 32032
subst 31156 31548 31166 31613 32033
subst 31156 31166 1409 31543 32034
gen 32035
gen 32036
gen 32037
gen 32038
mp 1414 31152 32039
intro 32040
imp 1383 29971
all 32042
imp 32043 89
all 32044
imp 32045 89
imp 204 32046
all 32047
spec 32047 1 4391
spec 92 1 4391
mp 92 32049 32050
intro 32051
imp 278 29971
all 32053
imp 32054 89
all 32055
imp 32056 89
imp 234 32057
imp 32047 32058
all 32059
imp 1050 1392
all 32061
imp 32062 89
all 32063
imp 32064 89
imp 97 32065
ind 32047
* 6 112
s 32068
* 32069 1
* 294 0
s 32071
= 32070 32072
imp 32073 89
all 32074
imp 32075 89
imp 1050 32076
all 32077
spec 32063 0 4391
mp 32078 32079 25446
intro 32080
intro 32081
mp 32066 32067 32082
spec 29912 5 29913
mp 102 32084 29915
mp 234 32085 4391
mp 204 4391 32086
* 18451 17
s 32088
= 29981 32089
imp 32090 89
all 32091
imp 32092 89
imp 21246 32093
all 32094
imp 32095 89
all 32096
imp 32097 89
* 1344 5
= 32099 30173
imp 32100 89
all 32101
imp 32102 89
imp 32103 89
all 32104
* 1458 5
= 32106 30185
imp 32107 89
all 32108
imp 32109 89
imp 32110 89
all 32111
imp 32112 89
imp 21205 32113
imp 5062 32114
imp 29429 32115
imp 5898 32116
imp 29020 29471
imp 1225 32118
all 32119
* 1553 5
s 30211
= 32121 32122
imp 32123 89
all 32124
imp 32125 89
imp 32126 89
all 32127
imp 32128 89
imp 234 32129
imp 5098 32130
imp 32120 32131
imp 29467 32132
all 32133
= 356 608
imp 32135 89
all 32136
imp 32137 89
= 59 407
imp 32139 89
all 32140
imp 32141 89
imp 1328 32142
imp 1225 32143
all 32144
* 1585 5
* 28744 1
s 32147
= 32146 32148
imp 32149 89
all 32150
imp 32151 89
imp 32152 89
all 32153
imp 32154 89
imp 234 32155
imp 1339 32156
imp 32145 32157
imp 32138 32158
all 32159
all 32160
spec 1360 112 4391
spec 32161 17 32162
spec 32134 17 32163
spec 32117 5 32164
mp 1324 32165 4391
mp 1335 32166 4391
spec 92 17 4391
mp 5616 32167 32168
mp 1606 32169 4391
* 30315 17
s 32171
= 30343 32172
imp 32173 89
all 32174
imp 32175 89
imp 392 32176
all 32177
imp 32178 89
all 32179
imp 32180 89
* 29665 1
* 29696 17
s 32183
= 32182 32184
imp 32185 89
all 32186
imp 32187 89
imp 3302 32188
all 32189
imp 32190 89
all 32191
imp 32192 89
* 127 32172
+ 32194 17
* 30315 32195
s 32196
= 30343 32197
imp 32198 89
all 32199
imp 32200 89
imp 392 32201
all 32202
* 17 30173
+ 32204 1
spec 32191 32205 4391
* 1585 1
= 32207 5
imp 32208 89
all 32209
imp 32210 89
s 30416
* 30030 32212
* 112 32212
+ 32214 5
* 18451 32215
s 32216
= 1 32197
* 30315 1
s 32219
* 127 32220
+ 32221 1
* 30315 32222
s 32223
* 30317 32220
= 32224 32225
* 29696 1
s 32227
* 5 32228
+ 32229 1
* 29696 32230
s 32231
* 29696 5
s 32233
* 32234 32228
= 32232 32235
all 32236
spec 1371 18451 4391
spec 32237 112 32238
spec 32226 5 32239
refl 32217
law 32241
subst 32218 32217 32213 32240 32242
imp 10179 89
* 30317 32172
= 30343 32245
imp 32246 89
all 32247
imp 32248 89
* 29696 240
s 32250
= 32207 32251
imp 32252 89
all 32253
imp 32254 89
* 32251 5
= 32207 32256
imp 32257 89
all 32258
imp 32259 89
imp 32255 32260
= 30267 17
imp 32262 89
all 32263
imp 32264 89
= 30267 69
imp 32266 89
all 32267
imp 32268 89
imp 32265 32269
all 32270
* 193 525
s 32272
spec 1245 32273 4391
spec 32271 30030 32274
spec 32261 32212 32275
= 32182 32251
imp 32277 89
all 32278
imp 32279 89
imp 3075 32280
spec 32281 1 4391
spec 209 127 18742
spec 1247 127 18744
mp 392 32284 4391
mp 20647 32283 32285
mp 32244 32286 4391
mp 3327 32282 32287
mp 30347 32276 32288
mp 32249 4391 32289
intro 32290
* 29696 112
s 32292
* 32251 32293
= 32182 32294
imp 32295 89
all 32296
imp 32297 89
subst 5448 1 127 4391 5523
* 526 407
s 32300
* 32301 1
= 32302 5
imp 32303 89
all 32304
imp 32305 89
* 32212 30030
= 1 32245
* 30317 1
* 1 30317
= 32309 32310
spec 66 30030 4391
spec 32311 32212 32312
refl 32213
law 32314
subst 32308 32213 32307 32313 32315
* 28714 1
= 32317 32172
imp 32318 89
all 32319
imp 32320 89
= 32302 32293
imp 32322 89
all 32323
imp 32324 89
* 32293 5
= 32302 32326
imp 32327 89
all 32328
imp 32329 89
imp 32325 32330
* 609 584
s 32332
* 32333 1
= 32334 17
imp 32335 89
all 32336
imp 32337 89
= 32334 69
imp 32339 89
all 32340
imp 32341 89
imp 32338 32342
all 32343
spec 1245 28685 4391
spec 32344 32212 32345
spec 32331 30030 32346
* 28685 17
= 32348 32212
spec 32319 17 4391
mp 32349 32350 4391
intro 32351
mp 32321 32347 32352
subst 32306 32307 32213 32316 32353
subst 32298 127 1 32299 32354
mp 32249 4391 32355
intro 32356
mp 32244 32291 32357
intro 32358
dne 32359
subst 32211 32213 32217 32243 32360
intro 32361
gen 32362
mp 32203 32206 32363
intro 32364
mp 32193 4391 32365
intro 32366
gen 32367
mp 32102 4391 32368
intro 32369
dne 32370
mp 32181 4391 32371
intro 32372
gen 32373
mp 32105 32170 32374
intro 32375
dne 32376
mp 32098 4391 32377
intro 32378
gen 32379
mp 32045 32087 32380
intro 32381
dne 32382
intro 32383
intro 32384
gen 32385
mp 32060 32083 32386
mp 32048 32052 32387
intro 32388
intro 32389
gen 32390
gen 32391
mp 1401 32041 32392
intro 32393
s 148
* 17 32395
+ 32396 5
* 112 32397
s 32398
= 32399 1
* 17 17
* 5 32401
* 1 32402
+ 15373 10394
+ 32403 32404
+ 51 32405
s 1313
* 32407 32395
= 1 32408
= 32408 1
+ 51 10394
+ 51 15373
* 32411 32412
+ 51 10395
+ 51 3473
* 32414 32415
= 32416 1
+ 32403 10394
+ 32412 32418
* 5 31159
+ 32420 10395
+ 32415 32421
= 32422 1
+ 15373 32418
+ 51 32424
+ 3473 32421
+ 51 32426
= 32427 356
+ 32420 1
+ 3473 32429
+ 3473 1
+ 32420 32431
= 32430 32432
+ 19223 8
+ 19223 1
+ 5 32435
= 32434 32436
all 32437
spec 34 15373 4391
spec 32438 32403 32439
spec 32433 10394 32440
refl 32425
law 32442
subst 32428 32424 32405 32441 32443
+ 32415 1
+ 51 32431
= 32445 32446
spec 22275 15373 22276
spec 32447 32418 32448
subst 32423 32425 32406 32444 32449
* 51 32412
* 10394 32412
+ 32451 32452
* 51 32415
* 10395 32415
+ 32454 32455
= 32456 1
+ 32412 32452
+ 32415 32455
= 32459 32445
= 32455 1
+ 10394 32403
+ 10395 1
+ 1 10395
= 32463 32464
spec 15 10394 4391
spec 32465 32403 32466
* 10394 15373
+ 31444 32468
* 10395 51
* 10395 3473
+ 32470 32471
= 32472 1
+ 10394 32468
+ 10395 32471
= 32475 32463
= 32471 1
* 1 32401
* 5 32478
* 5 31158
* 17 32480
= 32481 1
* 64 32401
spec 15419 32401 15420
* 59 32401
* 69 31158
* 1 31158
= 32486 32487
refl 32485
law 32489
subst 32488 59 64 15396 32490
= 1 32486
spec 84 32401 15434
subst 32492 32485 32479 32493 32490
subst 32482 32485 32483 32491 32494
subst 32482 32483 32403 32484 32495
* 17 15373
* 5 32497
* 112 3473
* 17 32499
= 32500 70
= 32499 1
* 15373 17
* 3473 1
* 5 1234
= 32504 32505
spec 85 17 15368
spec 32506 17 32507
* 70 17
* 148 112
= 32510 3413
spec 26913 1 26914
refl 32509
law 32513
subst 32511 70 15373 32512 32514
= 1 32510
spec 31384 1 31385
spec 15431 17 32517
subst 32516 32509 32497 32518 32514
subst 32502 32509 32503 32515 32519
subst 32502 32503 32478 32508 32520
refl 32498
law 32522
subst 32501 32497 32478 32521 32523
spec 26922 15373 26923
subst 32477 32498 32479 32524 32525
subst 32477 32479 32403 32496 32526
refl 32474
law 32528
subst 32476 32468 32403 32527 32529
+ 1 32471
= 32472 32531
spec 53 10394 4391
refl 32469
law 32534
subst 32532 31444 10394 32533 32535
subst 32473 32474 32462 32530 32536
* 10395 356
+ 32470 24117
= 32538 32539
* 15308 8
* 15308 5
+ 32542 31378
= 32541 32543
all 32544
spec 74 10394 4391
spec 32545 51 32546
spec 32540 15373 32547
subst 32461 32469 32462 32537 32548
subst 32461 32462 32418 32467 32549
refl 32458
law 32551
subst 32460 32452 32418 32550 32552
+ 1 32455
= 32456 32554
= 32454 1
* 51 15373
+ 25501 32557
* 51 3473
+ 25501 32559
= 32560 1
+ 51 32557
+ 51 32559
= 32563 356
spec 56 15373 4391
refl 32562
law 32566
subst 32564 32557 15373 32565 32567
+ 1 32559
= 32560 32569
refl 32558
law 32571
subst 32570 25501 51 25580 32572
subst 32561 32562 32412 32568 32573
* 51 356
+ 25501 55
= 32575 32576
spec 24040 51 24041
spec 32577 15373 32578
subst 32556 32558 32412 32574 32579
refl 32453
law 32581
subst 32555 32451 32412 32580 32582
subst 32457 32458 32419 32553 32583
* 32414 1
+ 55 24117
= 32585 32586
spec 22620 10394 22621
spec 32587 32412 32588
subst 32417 32453 32419 32584 32589
subst 32417 32419 32406 32450 32590
* 32411 1362
* 32414 32395
= 32593 32585
= 32395 1
+ 15373 51
+ 1 3473
= 32431 32597
spec 15 15373 4391
spec 32598 51 32599
s 15373
+ 3473 51
= 1 32602
= 32602 1
+ 15373 0
s 32605
+ 3473 0
s 32607
= 32608 193
add0 15373
law 32610
refl 32606
law 32612
subst 32609 32605 15373 32611 32613
addS 15373 0
law 32615
subst 32604 32606 32601 32614 32616
refl 32596
law 32618
subst 32603 32596 32601 32617 32619
= 32395 193
refl 1362
law 32622
subst 32621 70 15373 32512 32623
subst 32595 32601 32596 32620 32624
subst 32595 32596 32412 32600 32625
refl 32592
law 32627
subst 32594 1362 32412 32626 32628
* 1 32395
= 32408 32630
= 32407 1
+ 10394 51
spec 32465 51 32466
s 10394
+ 10395 51
= 1 32636
= 32636 1
+ 10394 0
s 32639
+ 10395 0
s 32641
= 32642 193
add0 10394
law 32644
refl 32640
law 32646
subst 32643 32639 10394 32645 32647
addS 10394 0
law 32649
subst 32638 32640 32635 32648 32650
refl 32633
law 32652
subst 32637 32633 32635 32651 32653
= 32407 193
refl 1367
law 32656
subst 32655 69 10394 26915 32657
subst 32632 32635 32633 32654 32658
subst 32632 32633 32411 32634 32659
refl 1368
law 32661
subst 32631 1367 32411 32660 32662
subst 32410 32592 32413 32629 32663
subst 32410 32413 32406 32591 32664
subst 32409 1368 32406 32665 32662
+ 32405 51
+ 3473 10395
+ 32420 32668
+ 32669 51
= 32670 1
+ 51 32404
+ 32403 32672
+ 32420 356
+ 51 32429
= 32674 32675
* 17 31180
+ 32677 8
+ 32677 1
+ 5 32679
= 32678 32680
all 32681
spec 34 32403 4391
spec 32682 51 32683
spec 32676 32404 32684
+ 32404 51
+ 32403 32686
+ 32668 51
+ 32420 32688
= 32689 32429
= 32688 1
+ 15373 32411
+ 3473 356
= 32693 32446
spec 32438 51 32439
spec 32694 10394 32695
+ 15373 32633
+ 3473 32636
= 32698 32431
refl 32697
law 32700
subst 32699 32633 32411 32634 32701
+ 32668 1
+ 3473 32463
= 32703 32704
+ 19223 5
+ 32706 1
= 32707 32434
all 32708
spec 23 15373 4391
spec 32709 10394 32710
spec 32705 51 32711
subst 32691 32697 32692 32702 32712
subst 32691 32692 32672 32696 32713
refl 32687
law 32715
subst 32690 32686 32672 32714 32716
+ 32669 1
+ 32420 32703
= 32718 32719
+ 32677 5
+ 32721 1
= 32722 32678
all 32723
spec 23 32403 4391
spec 32724 32404 32725
spec 32720 51 32726
subst 32671 32687 32673 32717 32727
subst 32671 32673 32406 32685 32728
s 32405
= 1 32670
+ 32405 0
s 32732
+ 32669 0
s 32734
= 32735 193
add0 32405
law 32737
refl 32733
law 32739
subst 32736 32732 32405 32738 32740
addS 32405 0
law 32742
subst 32671 32733 32730 32741 32743
refl 32667
law 32745
subst 32731 32667 32730 32744 32746
= 32399 193
= 32398 1
* 1 10394
+ 32750 5
+ 1 32751
* 17 32752
* 5 10395
+ 32754 17
+ 5 32755
* 112 32756
= 32757 1
* 17 32751
+ 70 32759
* 112 32755
+ 148 32761
= 32762 1
+ 15373 32759
+ 3473 32761
= 32765 32431
= 32761 1
* 17 32750
+ 32768 69
* 112 32754
+ 32770 1313
= 32771 1
+ 32403 69
+ 32420 1313
= 32774 32429
refl 32773
law 32776
subst 32775 69 10394 26915 32777
+ 1 1313
= 32771 32779
= 32770 1
* 17 10394
* 1 32782
* 5 31813
= 32784 59
= 31813 1
* 10394 17
spec 26922 17 26923
* 69 17
= 31819 3413
refl 32789
law 32791
subst 32790 69 10394 26915 32792
= 1 31819
* 1313 1
* 112 70
= 32795 32796
spec 31384 5 31385
spec 32797 17 32798
subst 32794 32789 32782 32799 32792
subst 32786 32789 32787 32793 32800
subst 32786 32787 32402 32788 32801
refl 32783
law 32803
subst 32785 32782 32402 32802 32804
* 15373 10394
spec 32506 10394 32507
* 70 10394
* 148 10395
= 32809 31157
refl 32808
law 32811
subst 32810 70 15373 32512 32812
= 1 32809
spec 15431 10394 32517
subst 32814 32808 32768 32815 32812
subst 32781 32808 32806 32813 32816
subst 32781 32806 32783 32807 32817
subst 32781 32783 32403 32805 32818
refl 32769
law 32820
subst 32780 32768 32403 32819 32821
subst 32772 32773 32418 32778 32822
+ 32754 1
* 112 32824
+ 32770 1234
= 32825 32826
spec 31351 32750 31352
spec 32827 5 32828
subst 32767 32769 32418 32823 32829
refl 32764
law 32831
subst 32766 32759 32418 32830 32832
+ 1 32761
= 32762 32834
refl 32760
law 32836
subst 32835 70 15373 32512 32837
subst 32763 32764 32424 32833 32838
spec 31351 1 31352
spec 24570 32751 32840
subst 32758 32760 32424 32839 32841
subst 32758 32424 32405 32441 32842
= 32398 1234
= 32397 1
+ 32751 1
+ 32755 5
= 32847 1
+ 32750 13
+ 32754 8
+ 5 32824
= 32850 32851
* 17 15308
+ 32853 8
+ 32853 1
+ 5 32855
= 32854 32856
all 32857
spec 34 32750 4391
spec 32858 1 32859
spec 32852 5 32860
+ 32750 8
+ 32754 18
= 32863 32824
refl 32862
law 32865
subst 32864 8 13 13267 32866
+ 32755 1
+ 32754 25
= 32868 32869
+ 32853 5
+ 32871 1
= 32872 32854
all 32873
spec 23 32750 4391
spec 32874 5 32875
spec 32870 1 32876
subst 32848 32862 32849 32867 32877
subst 32848 32849 32752 32861 32878
= 32397 13
= 32396 1
* 5 32412
* 17 32415
= 32883 1
+ 5 32750
spec 13265 32750 13266
* 5 15373
+ 21625 32887
* 17 3473
+ 30584 32889
= 32890 1
+ 5 32887
+ 17 32889
= 32893 25
= 32889 1
* 64 17
spec 15419 17 15420
* 59 17
* 69 112
= 32899 3413
refl 32898
law 32901
subst 32900 59 64 15396 32902
= 1 32899
spec 84 17 15434
subst 32904 32898 32887 32905 32902
subst 32895 32898 32896 32903 32906
subst 32895 32896 32750 32897 32907
refl 32892
law 32909
subst 32894 32887 32750 32908 32910
+ 1 32889
= 32890 32912
refl 32888
law 32914
subst 32913 21625 5 30602 32915
subst 32891 32892 32885 32911 32916
spec 30609 15373 30610
subst 32884 32888 32885 32917 32918
subst 32884 32885 32751 32886 32919
= 32396 70
refl 1363
law 32922
subst 32921 1362 32412 32626 32923
subst 32881 32882 32751 32920 32924
refl 1364
law 32926
subst 32880 1363 32751 32925 32927
subst 32845 32846 32752 32879 32928
refl 1365
law 32930
subst 32844 1364 32752 32929 32931
subst 32749 32753 32405 32843 32932
refl 1366
law 32934
subst 32748 1365 32405 32933 32935
subst 32400 32730 32667 32747 32936
subst 32400 32667 32406 32729 32937
subst 32400 32406 1368 32666 32938
gen 32939
gen 32940
gen 32941
mp 1372 32394 32942
intro 32943
* 18298 5
* 28685 1
s 32946
= 32945 32947
imp 32948 89
all 32949
imp 32950 89
imp 32951 89
all 32952
imp 32953 89
= 58 240
imp 32955 89
all 32956
spec 29428 193 4391
spec 1216 1 4391
mp 1216 32958 32959
imp 1504 186
imp 29318 32961
spec 25436 17 25437
spec 32962 112 32963
+ 193 5
= 32965 17
spec 1381 5 4391
+ 6 17
= 32968 1
+ 51 13
+ 168 5
= 1 32971
= 32971 1
+ 51 17
+ 32974 5
= 32975 1
+ 51 18
= 32977 356
refl 22273
law 32979
subst 32978 8 13 13267 32980
+ 32974 1
+ 51 25
= 32982 32983
spec 22275 5 22276
spec 32984 1 32985
subst 32976 22273 32970 32981 32986
= 32971 13
= 168 1
+ 5 51
spec 13265 51 13266
+ 17 51
= 1 32992
= 32992 1
s 21414
s 21416
= 32996 193
refl 32995
law 32998
subst 32997 21414 5 21620 32999
addS 5 0
law 33001
subst 32994 32995 6 33000 33002
refl 32990
law 33004
subst 32993 32990 6 33003 33005
subst 32989 32990 22271 32991 33006
refl 7
law 33008
subst 32988 6 22271 33007 33009
subst 32973 22272 32970 32987 33010
subst 32972 7 32970 33011 33009
+ 356 5
spec 22275 1 22276
spec 22274 5 33014
= 32968 42
= 6 1
spec 15 1 4391
spec 14 51 33018
= 1 32990
= 32990 1
s 25407
= 32995 193
add0 1
law 33024
refl 33022
law 33026
subst 33023 25407 1 33025 33027
addS 1 0
law 33029
subst 33021 33022 193 33028 33030
refl 25606
law 33032
subst 33020 25606 193 33031 33033
subst 33017 25606 356 33019 33034
refl 32965
law 33036
subst 33016 193 356 33035 33037
subst 32969 33013 32970 33015 33038
subst 32969 32970 7 33012 33039
subst 32969 7 17 4391 33040
mp 32966 32967 33041
intro 33042
mp 1383 32964 33043
mp 1985 33044 4391
mp 21205 32960 33045
* 18594 5
s 32317
= 33047 33048
imp 33049 89
all 33050
imp 33051 89
imp 33052 89
all 33053
imp 33054 89
* 18298 1
* 18297 18297
* 18297 33057
s 33058
= 33056 33059
imp 33060 89
all 33061
= 356 18297
imp 33063 89
all 33064
imp 33065 89
spec 1311 1340 4391
spec 27977 240 27978
mp 27967 33068 27980
mp 29467 33069 4391
mp 33066 33067 33070
* 241 407
s 33072
* 33073 5
s 32302
= 33074 33075
imp 33076 89
all 33077
imp 33078 89
imp 33079 89
all 33080
imp 33081 89
* 238 17
* 238 18593
* 33083 33084
+ 33085 5
* 18594 33086
= 33087 33048
imp 33088 89
all 33089
imp 33090 89
* 261 18297
* 27597 33092
+ 33093 1
spec 33080 33094 4391
* 18298 33094
* 28685 33093
s 33097
= 33096 33098
spec 33089 33093 4391
= 33087 1
* 18298 33093
+ 33102 33056
* 18594 33085
+ 33104 33047
= 33105 1
+ 33102 33059
* 18593 18593
* 18593 33108
s 33109
+ 33104 33110
= 33111 1
* 1457 33093
s 33113
+ 33102 33114
* 18338 33085
s 33116
+ 33104 33117
= 33118 1
+ 18298 1457
* 33120 33093
s 33121
+ 18594 18338
* 33123 33085
s 33124
* 1 33085
s 33126
= 33125 33127
= 1 28714
= 28714 1
+ 261 168
* 33131 525
s 33132
+ 238 261
* 33134 608
s 33135
= 33136 1
+ 18297 1457
s 33138
= 1 33123
+ 18594 1
+ 18593 1
s 33142
= 33141 33143
spec 11 18297 4391
spec 33144 1457 33145
refl 33120
law 33147
subst 33140 33120 33139 33146 33148
= 33136 193
* 33134 1
+ 249 266
= 33151 33152
+ 241 5
* 33154 1
+ 21746 59
= 33155 33156
all 33157
spec 80 261 4391
spec 33158 168 33159
spec 33153 525 33160
refl 33133
law 33162
subst 33150 33132 33138 33161 33163
subst 33137 33139 33120 33149 33164
s 7288
= 28714 33166
s 2623
= 1 33134
addS 261 17
law 33170
refl 33131
law 33172
subst 33169 33131 33168 33171 33173
= 241 193
+ 238 112
= 1 33176
refl 2623
law 33178
subst 33177 2623 127 4391 33179
refl 238
law 33181
subst 33175 127 2623 33180 33182
subst 30738 33168 33131 33174 33183
refl 28685
law 33185
subst 33167 238 33131 33184 33186
subst 33130 33133 33120 33165 33187
subst 33129 28685 33120 33188 33186
refl 33122
law 33190
subst 33128 33120 28685 33189 33191
+ 33102 33113
s 33193
+ 33104 33116
s 33195
= 33196 193
= 1 33124
* 33123 1
* 18594 1
* 18338 1
+ 33200 33201
= 33199 33202
+ 33073 5
* 33204 1
* 33073 1
+ 33206 59
= 33205 33207
all 33208
spec 80 18298 4391
spec 33209 1457 33210
spec 33203 33093 33211
refl 33121
law 33213
subst 33198 33121 33193 33212 33214
refl 33194
law 33216
subst 33197 33193 33121 33215 33217
addS 33102 33113
law 33219
subst 33119 33194 33122 33218 33220
subst 33119 33122 33098 33192 33221
+ 33104 193
= 33111 33223
= 1 33116
= 33116 1
* 168 27597
* 525 33092
* 33227 33228
* 608 33084
* 1 33230
= 33231 33109
* 261 33083
= 1 33233
= 33233 1
* 261 430
* 238 28381
= 33237 249
refl 33236
law 33239
subst 33238 430 525 4391 33240
+ 32754 3473
+ 10394 33242
+ 5 33243
= 1 33237
= 33237 1
+ 5 10394
* 31293 33247
* 30717 31161
= 33249 1
+ 33247 33242
+ 31161 1
+ 17 32463
= 33252 33253
spec 30491 10394 30492
spec 33254 33242 33255
* 51 33247
* 112 33247
+ 33257 33258
* 51 31161
* 127 31161
+ 33260 33261
= 33262 1
+ 33247 33258
+ 31161 33261
= 33265 33252
= 33261 1
+ 3473 32754
+ 1 19223
= 32435 33269
spec 15 3473 4391
spec 33270 32754 33271
* 112 10394
+ 148 33273
* 127 10395
+ 146 33275
= 33276 1
+ 3473 33273
+ 19223 33275
= 33279 32435
= 33275 1
* 5 1313
* 17 10392
= 33283 70
refl 33282
law 33285
subst 33284 1313 10395 15407 33286
* 3473 17
* 19223 1
* 17 3680
= 33289 33290
spec 15432 112 15433
spec 33291 17 33292
* 148 17
* 146 112
= 33295 3413
refl 33294
law 33297
subst 33296 148 3473 31852 33298
= 1 33295
* 146 1
* 127 70
= 33301 33302
spec 23859 5 23860
spec 33303 17 33304
subst 33300 33294 33273 33305 33298
subst 33281 33294 33288 33299 33306
subst 33281 33288 33282 33293 33307
subst 33281 33282 32754 33287 33308
refl 33278
law 33310
subst 33280 33273 32754 33309 33311
+ 1 33275
= 33276 33313
refl 33274
law 33315
subst 33314 148 3473 31852 33316
subst 33277 33278 33268 33312 33317
* 127 25
+ 146 3680
= 33319 33320
spec 7249 5 7250
spec 33321 10394 33322
subst 33267 33274 33268 33318 33323
subst 33267 33268 33242 33272 33324
refl 33264
law 33326
subst 33266 33258 33242 33325 33327
+ 1 33261
= 33262 33329
= 33260 1
* 51 10394
+ 357 33332
+ 16748 31897
= 33334 1
+ 5 33332
+ 17 31897
= 33337 25
spec 56 10394 4391
refl 33336
law 33340
subst 33338 33332 10394 33339 33341
+ 1 31897
= 33334 33343
refl 33333
law 33345
subst 33344 357 5 24198 33346
subst 33335 33336 33247 33342 33347
spec 31917 10394 31918
subst 33331 33333 33247 33348 33349
refl 33259
law 33351
subst 33330 33257 33247 33350 33352
subst 33263 33264 33251 33328 33353
spec 32012 33247 32013
subst 33250 33259 33251 33354 33355
subst 33250 33251 33244 33256 33356
* 31293 430
* 30717 28381
= 33359 32010
= 28381 1
* 32974 5
* 31293 17
= 33363 1
+ 357 69
+ 16748 1313
= 33366 1
+ 5 69
+ 17 1313
= 33369 25
refl 33368
law 33371
subst 33370 69 10394 26915 33372
= 33366 32779
refl 33365
law 33375
subst 33374 357 5 24198 33376
subst 33367 33368 33247 33373 33377
= 31991 31994
spec 22620 17 22621
spec 33379 5 33380
subst 33364 33365 33247 33378 33381
= 28381 15373
= 261 1
spec 13333 51 13334
= 1 31481
= 31481 1
= 31485 193
add0 17
law 33389
refl 32996
law 33391
subst 33388 21416 17 33390 33392
addS 17 0
law 33394
subst 33387 32996 168 33393 33395
refl 32992
law 33397
subst 33386 32992 168 33396 33398
subst 33384 32992 32974 33385 33399
refl 430
law 33401
subst 33383 168 32974 33400 33402
subst 33361 33362 33247 33382 33403
refl 33358
law 33405
subst 33360 430 33247 33404 33406
* 1 28381
= 33237 33408
subst 33409 261 31293 31496 33240
subst 33246 33358 33248 33407 33410
subst 33246 33248 33244 33357 33411
subst 33245 33236 33244 33412 33240
+ 5 3473
* 32974 33414
+ 17 19223
* 31293 33416
= 33417 1
+ 10394 32754
+ 33414 33419
+ 10395 32853
+ 33416 33421
= 33422 1
+ 3473 33419
+ 5 33424
+ 19223 33421
+ 17 33426
= 33427 25
= 33426 1
+ 10394 33268
+ 19223 32853
+ 10395 33431
= 33432 32463
refl 33430
law 33434
subst 33433 33268 33242 33272 33435
+ 19223 32463
+ 10395 32435
= 33437 33438
+ 3036 8
+ 3036 1
+ 5 33441
= 33440 33442
all 33443
spec 34 3473 4391
spec 33444 10394 33445
spec 33439 32754 33446
subst 33429 33430 33243 33436 33447
refl 33425
law 33449
subst 33428 33424 33243 33448 33450
+ 33416 1
+ 17 32435
= 33452 33453
spec 30491 3473 30492
spec 33454 33419 33455
subst 33423 33425 33244 33451 33456
* 51 33414
* 17 33414
+ 33458 33459
* 51 33416
* 112 33416
+ 33461 33462
= 33463 1
+ 33414 33459
+ 33416 33462
= 33466 33452
= 33462 1
+ 69 32889
* 112 19223
+ 1313 33470
= 33471 1
+ 10394 32889
+ 10395 33470
= 33474 32463
= 33470 1
* 10394 112
spec 26922 112 26923
* 1313 127
= 33479 15404
refl 32899
law 33481
subst 33480 69 10394 26915 33482
= 1 33479
spec 32797 112 32798
subst 33484 32899 32889 33485 33482
subst 33476 32899 33477 33483 33486
subst 33476 33477 32754 33478 33487
refl 33473
law 33489
subst 33475 32889 32754 33488 33490
+ 1 33470
= 33471 33492
refl 33469
law 33494
subst 33493 69 10394 26915 33495
subst 33472 33473 33419 33491 33496
* 112 25
+ 1313 1234
= 33498 33499
spec 31351 5 31352
spec 33500 3473 33501
subst 33468 33469 33419 33497 33502
refl 33465
law 33504
subst 33467 33459 33419 33503 33505
+ 1 33462
= 33463 33507
= 33461 1
+ 357 32559
* 51 19223
+ 16748 33511
= 33512 1
+ 5 32559
+ 17 33511
= 33515 25
spec 56 3473 4391
refl 33514
law 33518
subst 33516 32559 3473 33517 33519
+ 1 33511
= 33512 33521
refl 33510
law 33523
subst 33522 357 5 24198 33524
subst 33513 33514 33414 33520 33525
spec 31917 3473 31918
subst 33509 33510 33414 33526 33527
refl 33460
law 33529
subst 33508 33458 33414 33528 33530
subst 33464 33465 33420 33506 33531
spec 33379 33414 33380
subst 33418 33460 33420 33532 33533
subst 33418 33420 33244 33457 33534
* 32974 27597
* 31293 33083
= 33537 31991
= 33083 1
* 31293 5
* 30717 17
= 33541 1
+ 357 148
+ 16748 146
= 33544 1
+ 5 148
+ 17 146
= 33547 25
refl 33546
law 33549
subst 33548 148 3473 31852 33550
+ 1 146
= 33544 33552
refl 33543
law 33554
subst 33553 357 5 24198 33555
subst 33545 33546 33414 33551 33556
spec 32012 5 32013
subst 33542 33543 33414 33557 33558
= 33083 15373
refl 27597
law 33561
subst 33560 261 31293 31496 33562
subst 33539 33540 33414 33559 33563
refl 33536
law 33565
subst 33538 27597 33414 33564 33566
* 1 33083
= 33233 33568
refl 33227
law 33570
subst 33569 168 32974 33400 33571
subst 33235 33536 33415 33567 33572
subst 33235 33415 33244 33535 33573
subst 33235 33244 33236 33413 33574
subst 33235 33236 18297 33241 33575
subst 33234 33227 18297 33576 33571
* 18593 1
= 33578 33109
= 1 33230
= 33230 1
* 525 261
* 33582 18297
* 608 238
* 33584 18593
* 1 18593
= 33585 33586
spec 7289 261 7290
refl 33583
law 33589
subst 33587 33582 18297 33588 33590
= 1 33585
* 33584 1
* 608 249
= 33593 33594
spec 24311 261 24312
spec 33595 18297 33596
subst 33592 33583 33228 33597 33590
subst 33581 33583 33057 33591 33598
refl 33228
law 33600
subst 33580 33228 33057 33599 33601
refl 33058
law 33603
subst 33579 33057 33228 33602 33604
subst 33232 18297 33227 33577 33605
* 33083 1
* 18338 33607
* 33233 7287
= 33608 33609
* 28669 59
* 246 8120
= 33611 33612
all 33613
* 16662 59
* 1714 70
= 33615 33616
all 33617
all 33618
spec 1319 168 4391
spec 33619 525 33620
spec 33614 27597 33621
spec 33610 33092 33622
subst 33226 33229 33058 33606 33623
refl 33113
law 33625
subst 33225 33113 33058 33624 33626
refl 33107
law 33628
subst 33224 33058 33113 33627 33629
subst 33112 33115 33098 33222 33630
+ 33104 1
= 33105 33632
refl 33103
law 33634
subst 33633 33056 33059 4391 33635
subst 33106 33107 33098 33631 33636
+ 33085 1
* 18594 33638
+ 33104 33200
= 33639 33640
* 33073 8
+ 33074 33206
= 33642 33643
all 33644
spec 74 18298 4391
spec 33645 33093 33646
spec 33641 1 33647
subst 33101 33103 33098 33637 33648
mp 33099 33100 33649
intro 33650
mp 33091 33095 33651
intro 33652
mp 33082 4391 33653
intro 33654
gen 33655
mp 33062 33071 33656
intro 33657
dne 33658
mp 33055 4391 33659
intro 33660
gen 33661
mp 32957 33046 33662
intro 33663
dne 33664
mp 32954 4391 33665
intro 33666
gen 33667
mp 233 4391 33668
intro 33669
dne 33670
intro 33671
intro 33672
intro 33673
intro 33674
gen 33675
gen 33676
gen 33677
gen 33678
mp 1361 32944 33679
intro 33680
* 10392 69
= 33682 1
* 112 83
* 112 69
* 127 33685
= 33686 1
* 112 15418
* 146 148
= 1 33689
spec 33303 70 33304
refl 1315
law 33692
subst 33690 1315 33688 33691 33693
= 33686 3680
= 33685 1
* 17 148
= 1 33697
= 33697 1
= 33697 70
refl 15418
law 33701
subst 33700 70 15373 32512 33702
subst 33699 32887 32750 32908 33703
subst 33698 15418 32750 33704 33702
* 17 64
= 33273 1
* 1 69
= 33282 59
refl 33708
law 33710
subst 33709 69 10394 26915 33711
* 15373 5
spec 32506 5 32507
* 70 5
= 33294 15373
refl 33715
law 33717
subst 33716 70 15373 32512 33718
= 1 33294
spec 15431 5 32517
subst 33720 33715 33706 33721 33718
subst 33707 33715 33713 33719 33722
subst 33707 33713 33708 33714 33723
subst 33707 33708 32750 33712 33724
= 33685 1234
refl 83
law 33727
subst 33726 59 64 15396 33728
subst 33696 33706 32750 33725 33729
subst 33696 32750 15418 33705 33730
refl 33684
law 33732
subst 33695 83 15418 33731 33733
subst 33687 33688 1315 33694 33734
spec 31828 59 31829
subst 33683 33684 1315 33735 33736
gen 33737
gen 33738
gen 33739
gen 33740
mp 1320 33681 33741
intro 33742
spec 1302 1 4391
mp 1225 33744 4391
* 17 32401
s 33746
= 1741 33747
imp 33748 89
all 33749
imp 33750 89
s 59
* 6 33752
= 33753 1306
spec 33749 33752 4391
s 64
* 193 33756
* 1 1
* 1 33758
s 33759
= 33757 33760
subst 5414 5 193 4391 5445
* 6 5
s 33763
* 19640 33764
= 33765 1
+ 33758 33759
+ 33758 33767
+ 33758 33768
+ 1 33769
+ 1 33770
+ 1 33771
+ 51 33772
+ 51 33773
* 193 193
* 193 33775
s 33776
* 6 6
* 6 33778
s 33779
= 1 33780
= 33780 1
+ 33773 51
+ 1304 1305
+ 1304 33784
+ 1304 33785
+ 5 33786
+ 5 33787
+ 5 33788
+ 51 33789
+ 33790 51
= 33791 1
+ 33772 51
+ 51 33793
+ 33789 51
+ 51 33795
= 33796 356
= 33795 1
+ 51 33771
+ 1 33799
spec 31947 33771 31949
+ 33771 51
+ 1 33802
+ 33788 51
+ 5 33804
= 33805 8
= 33804 1
+ 51 33770
+ 1 33808
spec 31947 33770 31949
+ 33770 51
+ 1 33811
+ 33787 51
+ 5 33813
= 33814 8
= 33813 1
+ 51 33769
+ 1 33817
spec 31947 33769 31949
+ 33769 51
+ 1 33820
+ 33786 51
+ 5 33822
= 33823 8
= 33822 1
+ 51 33768
+ 33758 33826
+ 1304 356
+ 1304 1
+ 51 33829
= 33828 33830
+ 32401 8
+ 32401 1
+ 5 33833
= 33832 33834
all 33835
spec 34 33758 4391
spec 33836 51 33837
spec 33831 33768 33838
+ 33768 51
+ 33758 33840
+ 33785 51
+ 1304 33842
= 33843 33829
= 33842 1
+ 51 33767
+ 33758 33846
spec 33831 33767 33838
+ 33767 51
+ 33758 33849
+ 33784 51
+ 1304 33851
= 33852 33829
= 33851 1
+ 51 33759
+ 33758 33855
spec 33831 33759 33838
+ 33759 51
+ 33758 33858
+ 1305 51
+ 1304 33860
= 33861 33829
+ 1305 1
+ 1 1305
= 33863 33864
spec 15 33759 4391
spec 33865 51 33866
refl 33859
law 33868
subst 33862 33858 33855 33867 33869
+ 33784 1
+ 1304 33863
= 33871 33872
+ 32401 5
+ 33874 1
= 33875 33832
all 33876
spec 23 33758 4391
spec 33877 33759 33878
spec 33873 51 33879
subst 33854 33859 33856 33870 33880
subst 33854 33856 33846 33857 33881
refl 33850
law 33883
subst 33853 33849 33846 33882 33884
+ 33785 1
+ 1304 33871
= 33886 33887
spec 33877 33767 33878
spec 33888 51 33889
subst 33845 33850 33847 33885 33890
subst 33845 33847 33826 33848 33891
refl 33841
law 33893
subst 33844 33840 33826 33892 33894
+ 33786 1
+ 1304 33886
= 33896 33897
spec 33877 33768 33878
spec 33898 51 33899
subst 33825 33841 33827 33895 33900
subst 33825 33827 33817 33839 33901
refl 33821
law 33903
subst 33824 33820 33817 33902 33904
+ 33787 1
+ 5 33896
= 33906 33907
spec 22 33769 30532
spec 33908 51 33909
subst 33816 33821 33818 33905 33910
subst 33816 33818 33808 33819 33911
refl 33812
law 33913
subst 33815 33811 33808 33912 33914
+ 33788 1
+ 5 33906
= 33916 33917
spec 22 33770 30532
spec 33918 51 33919
subst 33807 33812 33809 33915 33920
subst 33807 33809 33799 33810 33921
refl 33803
law 33923
subst 33806 33802 33799 33922 33924
+ 33789 1
+ 5 33916
= 33926 33927
spec 22 33771 30532
spec 33928 51 33929
subst 33798 33803 33800 33925 33930
subst 33798 33800 33773 33801 33931
refl 33794
law 33933
subst 33797 33793 33773 33932 33934
+ 33790 1
+ 51 33926
= 33936 33937
spec 22275 33772 22276
spec 33938 51 33939
subst 33792 33794 33774 33935 33940
s 33773
= 1 33791
+ 33773 0
s 33944
+ 33790 0
s 33946
= 33947 193
add0 33773
law 33949
refl 33945
law 33951
subst 33948 33944 33773 33950 33952
addS 33773 0
law 33954
subst 33792 33945 33942 33953 33955
refl 33783
law 33957
subst 33943 33783 33942 33956 33958
= 33780 193
= 33779 1
+ 1 33758
+ 1 33962
+ 51 33963
* 356 33964
+ 5 1304
+ 5 33966
+ 51 33967
* 22271 33968
= 33969 1
+ 1 33768
+ 33964 33971
+ 5 33785
+ 33968 33973
= 33974 1
+ 33963 33971
+ 51 33976
+ 33967 33973
+ 51 33978
= 33979 356
= 33978 1
+ 33962 33971
+ 1 33982
+ 33966 33973
+ 5 33984
= 33985 8
= 33984 1
+ 33758 33971
+ 1 33988
+ 1304 33973
+ 5 33990
= 33991 8
+ 1304 8
+ 5 33829
= 33993 33994
spec 33836 1 33837
spec 33995 33768 33996
refl 33989
law 33998
subst 33992 33988 33770 33997 33999
+ 33966 1
= 34001 33994
spec 22 33758 30532
spec 34002 33971 34003
subst 33987 33989 33771 34000 34004
refl 33983
law 34006
subst 33986 33982 33771 34005 34007
+ 33967 1
+ 5 34001
= 34009 34010
spec 22 33962 30532
spec 34011 33971 34012
subst 33981 33983 33772 34008 34013
refl 33977
law 34015
subst 33980 33976 33772 34014 34016
+ 33968 1
+ 51 34009
= 34018 34019
spec 22275 33963 22276
spec 34020 33971 34021
subst 33975 33977 33773 34017 34022
* 51 33964
* 1 33964
+ 34024 34025
* 51 33968
* 5 33968
+ 34027 34028
= 34029 1
+ 33964 34025
+ 33968 34028
= 34032 34018
= 34028 1
* 1 33963
+ 52 34035
* 5 33967
+ 21625 34037
= 34038 1
+ 1 34035
+ 5 34037
= 34041 8
= 34037 1
* 1 33962
+ 33758 34044
* 5 33966
+ 1304 34046
= 34047 33829
* 5 8
+ 1304 59
= 34049 34050
spec 73 1 30630
spec 34051 33758 34052
refl 34045
law 34054
subst 34048 34044 33767 34053 34055
spec 34051 33962 34052
subst 34043 34045 33768 34056 34057
refl 34040
law 34059
subst 34042 34035 33768 34058 34060
+ 1 34037
= 34038 34062
refl 34036
law 34064
subst 34063 52 1 21628 34065
subst 34039 34040 33971 34061 34066
spec 30644 33963 30645
subst 34034 34036 33971 34067 34068
refl 34031
law 34070
subst 34033 34025 33971 34069 34071
+ 1 34028
= 34029 34073
= 34027 1
* 51 33963
+ 25501 34076
* 51 33967
+ 25501 34078
= 34079 1
+ 51 34076
+ 51 34078
= 34082 356
= 34078 1
* 51 33962
+ 55 34085
* 51 33966
+ 357 34087
= 34088 1
+ 1 34085
+ 5 34087
= 34091 8
= 34087 1
* 51 33758
+ 55 34094
* 51 1304
+ 357 34096
= 34097 1
+ 1 34094
+ 5 34096
= 34100 8
spec 56 33758 4391
refl 34099
law 34103
subst 34101 34094 33758 34102 34104
+ 1 34096
= 34097 34106
refl 34095
law 34108
subst 34107 55 1 24589 34109
subst 34098 34099 33962 34105 34110
spec 24040 1 24041
spec 24039 33758 34112
subst 34093 34095 33962 34111 34113
refl 34090
law 34115
subst 34092 34085 33962 34114 34116
+ 1 34087
= 34088 34118
refl 34086
law 34120
subst 34119 55 1 24589 34121
subst 34089 34090 33963 34117 34122
spec 24039 33962 34112
subst 34084 34086 33963 34123 34124
refl 34081
law 34126
subst 34083 34076 33963 34125 34127
+ 1 34078
= 34079 34129
refl 34077
law 34131
subst 34130 25501 51 25580 34132
subst 34080 34081 33964 34128 34133
spec 32577 33963 32578
subst 34075 34077 33964 34134 34135
refl 34026
law 34137
subst 34074 34024 33964 34136 34138
subst 34030 34031 33972 34072 34139
spec 22620 1 22621
spec 22619 33964 34141
subst 33970 34026 33972 34140 34142
subst 33970 33972 33773 34023 34143
* 356 33775
* 22271 33778
= 34146 22617
= 33778 1
* 356 356
* 22271 22271
= 34150 1
+ 356 33962
spec 22274 33962 33014
* 1 356
+ 32575 34154
* 51 22271
* 5 22271
+ 34156 34157
= 34158 1
+ 356 34154
+ 22271 34157
= 34161 22272
= 34157 1
+ 52 33758
+ 21625 1304
+ 1 1304
= 34165 34166
refl 34164
law 34168
subst 34167 52 1 21628 34169
spec 30644 1 30645
subst 34163 34164 33962 34170 34171
refl 34160
law 34173
subst 34162 34154 33962 34172 34174
+ 1 34157
= 34158 34176
= 34156 1
+ 25501 357
= 34179 1
+ 51 55
+ 51 357
= 34182 356
refl 34181
law 34184
subst 34183 55 1 24589 34185
+ 1 357
= 34179 34187
refl 32576
law 34189
subst 34188 25501 51 25580 34190
subst 34180 34181 356 34186 34191
spec 32577 1 32578
subst 34178 32576 356 34192 34193
refl 34155
law 34195
subst 34177 32575 356 34194 34196
subst 34159 34160 34152 34175 34197
spec 22619 356 34141
subst 34151 34155 34152 34198 34199
subst 34151 34152 33964 34153 34200
* 356 193
* 22271 6
= 34203 22617
refl 34202
law 34205
subst 34204 193 356 33035 34206
* 1 6
= 33778 34208
refl 33775
law 34210
subst 34209 193 356 33035 34211
subst 34148 34202 34149 34207 34212
subst 34148 34149 33964 34201 34213
refl 34145
law 34215
subst 34147 33775 33964 34214 34216
* 1 33778
= 33779 34218
refl 33776
law 34220
subst 34219 193 356 33035 34221
subst 33961 34145 33965 34217 34222
subst 33961 33965 33773 34144 34223
refl 33777
law 34225
subst 33960 33776 33773 34224 34226
subst 33782 33942 33783 33959 34227
subst 33782 33783 33774 33941 34228
subst 33781 33777 33774 34229 34226
+ 51 356
+ 51 33962
* 34231 34232
+ 51 22271
+ 51 33966
* 34234 34235
= 34236 1
+ 1 33971
+ 51 34238
+ 34232 34239
+ 5 33973
+ 51 34241
+ 34235 34242
= 34243 1
+ 33962 34239
+ 51 34245
+ 33966 34242
+ 51 34247
= 34248 356
= 34247 1
+ 33758 34239
+ 1 34251
+ 1304 34242
+ 5 34253
= 34254 8
= 34253 1
+ 33758 34238
+ 51 34257
+ 1304 34241
+ 51 34259
= 34260 356
= 34259 1
spec 33995 33971 33996
subst 34262 33989 33771 34000 34263
refl 34258
law 34265
subst 34261 34257 33771 34264 34266
spec 33831 34238 33838
subst 34256 34258 33799 34267 34268
refl 34252
law 34270
subst 34255 34251 33799 34269 34271
spec 34002 34239 34003
subst 34250 34252 33800 34272 34273
subst 34250 33800 33773 33801 34274
refl 34246
law 34276
subst 34249 34245 33773 34275 34277
+ 34235 1
+ 51 34001
= 34279 34280
spec 22275 33962 22276
spec 34281 34239 34282
subst 34244 34246 33774 34278 34283
* 51 34232
* 356 34232
+ 34285 34286
* 51 34235
* 22271 34235
+ 34288 34289
= 34290 1
+ 34232 34286
+ 34235 34289
= 34293 34279
= 34289 1
+ 1 33767
+ 34232 34296
+ 5 33784
+ 34235 34298
= 34299 1
+ 33962 34296
+ 51 34301
+ 33966 34298
+ 51 34303
= 34304 356
= 34303 1
+ 33758 34296
+ 1 34307
+ 1304 34298
+ 5 34309
= 34310 8
spec 33995 33767 33996
refl 34308
law 34313
subst 34311 34307 33971 34312 34314
spec 34002 34296 34003
subst 34306 34308 34238 34315 34316
refl 34302
law 34318
subst 34305 34301 34238 34317 34319
spec 34281 34296 34282
subst 34300 34302 34239 34320 34321
* 1 34232
+ 34285 34323
* 5 34235
+ 34288 34325
= 34326 1
+ 34232 34323
+ 34235 34325
= 34329 34279
= 34325 1
+ 52 34044
+ 21625 34046
= 34333 1
+ 1 34044
+ 5 34046
= 34336 8
refl 34335
law 34338
subst 34337 34044 33767 34053 34339
+ 1 34046
= 34333 34341
refl 34332
law 34343
subst 34342 52 1 21628 34344
subst 34334 34335 34296 34340 34345
spec 30644 33962 30645
subst 34331 34332 34296 34346 34347
refl 34328
law 34349
subst 34330 34323 34296 34348 34350
+ 1 34325
= 34326 34352
= 34288 1
+ 25501 34085
+ 25501 34087
= 34356 1
+ 51 34085
+ 51 34087
= 34359 356
refl 34358
law 34361
subst 34360 34085 33962 34114 34362
= 34356 34118
refl 34355
law 34365
subst 34364 25501 51 25580 34366
subst 34357 34358 34232 34363 34367
spec 32577 33962 32578
subst 34354 34355 34232 34368 34369
refl 34324
law 34371
subst 34353 34285 34232 34370 34372
subst 34327 34328 34297 34351 34373
spec 22619 34232 34141
subst 34295 34324 34297 34374 34375
subst 34295 34297 34239 34322 34376
refl 34292
law 34378
subst 34294 34286 34239 34377 34379
+ 1 34289
= 34290 34381
refl 34287
law 34383
subst 34382 34285 34232 34370 34384
subst 34291 34292 34240 34380 34385
* 34234 1
+ 55 22617
= 34387 34388
spec 22620 356 22621
spec 34389 34232 34390
subst 34237 34287 34240 34386 34391
subst 34237 34240 33774 34284 34392
* 193 1
s 34394
* 34231 34395
* 34234 33764
= 34397 34387
= 33764 1
+ 33962 51
+ 33966 51
= 34401 1
+ 51 33758
+ 1 34403
spec 31947 33758 31949
+ 33758 51
+ 1 34406
+ 1304 51
+ 5 34408
= 34409 8
= 33829 34166
spec 15 33758 4391
spec 34411 51 34412
refl 34407
law 34414
subst 34410 34406 34403 34413 34415
spec 34002 51 34003
subst 34402 34407 34404 34416 34417
subst 34402 34404 34232 34405 34418
s 33962
= 1 34401
+ 33962 0
s 34422
+ 33966 0
s 34424
= 34425 193
add0 33962
law 34427
refl 34423
law 34429
subst 34426 34422 33962 34428 34430
addS 33962 0
law 34432
subst 34402 34423 34420 34431 34433
refl 34400
law 34435
subst 34421 34400 34420 34434 34436
= 33764 193
= 33763 1
* 356 1
* 22271 5
= 34441 1
+ 55 33758
+ 357 1304
= 34444 34166
refl 34443
law 34446
subst 34445 55 1 24589 34447
spec 22619 1 34141
subst 34442 34443 33962 34448 34449
= 33763 64
refl 34394
law 34452
subst 34451 193 356 33035 34453
subst 34439 34440 33962 34450 34454
refl 34395
law 34456
subst 34438 34394 33962 34455 34457
subst 34399 34420 34400 34437 34458
subst 34399 34400 34232 34419 34459
refl 34396
law 34461
subst 34398 34395 34232 34460 34462
* 1 33764
= 33765 34464
s 193
= 19640 1
+ 356 51
+ 22271 51
= 34469 1
+ 51 25606
+ 51 32990
= 34472 356
refl 34471
law 34474
subst 34473 25606 356 33019 34475
spec 22274 51 33014
subst 34470 34471 34231 34476 34477
s 356
= 1 34469
+ 356 0
s 34481
+ 22271 0
s 34483
= 34484 193
add0 356
law 34486
refl 34482
law 34488
subst 34485 34481 356 34487 34489
addS 356 0
law 34491
subst 34470 34482 34479 34490 34492
refl 34468
law 34494
subst 34480 34468 34479 34493 34495
= 19640 193
refl 34466
law 34498
subst 34497 193 356 33035 34499
subst 34467 34479 34468 34496 34500
subst 34467 34468 34231 34478 34501
* 34466 34395
refl 34503
law 34504
subst 34465 34466 34231 34502 34505
subst 33766 34396 34233 34463 34506
subst 33766 34233 33774 34393 34507
subst 33766 33774 33777 34230 34508
subst 33761 193 5 33762 34509
mp 33754 33755 34510
intro 34511
mp 33751 4391 34512
intro 34513
gen 34514
mp 196 33745 34515
intro 34516
dne 34517
intro 34518
gen 34519
mp 1312 33743 34520
intro 34521
spec 26834 1 26835
mp 1225 34523 4391
mp 20047 34524 20089
intro 34525
mp 192 20101 34526
intro 34527
gen 34528
mp 1303 34522 34529
intro 34530
imp 316 89
all 34532
+ 1415 5
= 34534 17
imp 34535 89
all 34536
imp 34537 89
imp 34538 89
imp 340 34539
imp 34540 89
imp 34541 89
all 34542
imp 34543 89
* 193 5
spec 1289 34545 4391
spec 34544 17 34546
imp 348 89
all 34548
imp 34549 89
spec 34548 1 4391
= 34534 240
imp 34552 89
all 34553
imp 34554 89
imp 34555 89
imp 340 34556
imp 34557 89
imp 34558 348
* 1341 1
+ 34560 5
= 34561 525
imp 34562 89
all 34563
imp 34564 89
imp 34565 89
imp 18068 34566
imp 34567 89
imp 34568 18077
all 34569
= 309 608
imp 34571 89
all 34572
imp 34573 89
imp 34574 89
imp 298 34575
imp 34576 89
= 608 300
imp 34578 89
all 34579
imp 34580 89
imp 34581 89
imp 298 34582
imp 34583 89
imp 34577 34584
all 34585
all 34586
spec 1294 112 4391
spec 34587 17 34588
spec 34570 5 34589
spec 34559 1 34590
mp 316 34591 4391
mp 307 34551 34592
intro 34593
mp 34550 4391 34594
intro 34595
gen 34596
mp 34533 34547 34597
intro 34598
dne 34599
gen 34600
gen 34601
gen 34602
mp 1301 34531 34603
intro 34604
mp 298 4391 4391
intro 34606
intro 34607
mp 315 4391 34608
intro 34609
dne 34610
mp 298 4391 34611
mp 313 4391 4391
intro 34613
intro 34614
mp 315 4391 34615
intro 34616
dne 34617
spec 331 1 4391
+ 30016 17
= 34620 42
= 1415 328
spec 66 294 4391
spec 34622 1 34623
refl 309
law 34625
subst 34621 308 299 34624 34626
= 1 34620
subst 34628 309 127 4391 34626
subst 7211 309 300 34627 34629
mp 301 34619 34630
intro 34631
mp 333 4391 34632
intro 34633
gen 34634
mp 312 34618 34635
intro 34636
dne 34637
mp 304 34612 34638
intro 34639
intro 34640
gen 34641
gen 34642
gen 34643
gen 34644
mp 1295 34605 34645
intro 34646
= 279 168
imp 34648 89
all 34649
imp 34650 89
imp 34651 89
imp 278 34652
imp 34653 89
imp 34654 89
all 34655
imp 34656 89
imp 1288 34657
all 34658
= 7 168
imp 34660 89
all 34661
imp 34662 89
+ 1741 5
= 34664 0
imp 34665 89
all 34666
imp 34667 89
imp 34668 89
imp 34663 34669
imp 34670 89
imp 34671 89
all 34672
imp 34673 89
ind 1288
+ 58 0
= 34676 0
imp 34677 89
all 34678
imp 34679 89
imp 34680 89
imp 1216 34681
imp 34682 89
spec 34672 0 4391
mp 1216 4391 32959
* 193 0
+ 34686 0
= 34687 0
spec 34678 0 4391
* 6 0
+ 34690 0
= 34691 1
mul0 193
law 34693
add0 34686
law 34695
subst 34692 34686 0 34694 34696
mp 34688 34689 34697
intro 34698
mp 34680 34685 34699
intro 34700
mp 34683 34684 34701
intro 34702
mp 34674 34675 34703
+ 249 5
= 34705 261
imp 34706 89
all 34707
imp 34708 89
imp 34709 89
imp 21246 34710
imp 34711 89
imp 34712 89
all 34713
imp 34714 89
mp 1282 4391 4391
intro 34716
intro 34717
mp 1284 4391 34718
intro 34719
dne 34720
+ 21746 5
= 34722 238
imp 34723 89
all 34724
imp 34725 89
imp 34726 89
imp 392 34727
imp 34728 89
imp 34729 89
all 34730
imp 34731 89
= 6 261
imp 34733 89
= 19356 238
imp 34735 89
all 34736
imp 34737 89
+ 249 168
= 34739 261
imp 34740 89
all 34741
imp 34742 89
imp 34743 89
imp 34738 34744
imp 34745 89
spec 34730 6 4391
imp 32989 89
imp 34748 20587
imp 16858 34749
spec 210 6 4391
spec 34750 261 34751
mp 29335 34752 4391
mp 34734 34753 4391
mp 34738 4391 34754
+ 266 6
= 34756 168
spec 34741 1 4391
+ 246 168
= 34759 1
s 279
+ 246 17
s 34762
= 34763 193
refl 34761
law 34765
subst 34764 279 17 4391 34766
addS 266 5
law 34768
subst 34760 34761 168 34767 34769
mp 34757 34758 34770
intro 34771
mp 34743 34755 34772
intro 34773
mp 34746 34747 34774
intro 34775
mp 34732 4391 34776
intro 34777
+ 249 0
= 34779 261
imp 34780 89
all 34781
imp 34782 89
imp 34783 89
imp 27971 34784
imp 34785 89
spec 34730 0 4391
spec 1216 112 4391
mp 27971 4391 34788
* 261 193
+ 34790 0
= 34791 168
spec 34781 193 4391
* 238 6
+ 34794 0
= 34795 1
+ 266 261
+ 246 238
= 34798 1
+ 64 1
+ 64 168
= 34800 34801
= 1 238
= 1 168
refl 6
law 34805
subst 34804 6 261 4391 34806
refl 261
law 34808
subst 34803 261 6 34807 34809
+ 58 6
refl 34811
law 34812
subst 34802 6 261 34810 34813
subst 34799 34756 168 34770 34814
mulS 261 1
law 34816
add0 34790
law 34818
subst 34796 34790 34797 34817 34819
subst 34796 34797 168 34815 34820
mp 34792 34793 34821
intro 34822
mp 34783 34789 34823
intro 34824
mp 34786 34787 34825
intro 34826
mp 34732 4391 34827
intro 34828
mp 34734 34778 34829
intro 34830
dne 34831
mp 34732 4391 34832
intro 34833
gen 34834
mp 1281 34721 34835
intro 34836
dne 34837
intro 34838
mp 278 4391 4391
intro 34840
intro 34841
mp 1284 4391 34842
intro 34843
dne 34844
mp 278 34839 34845
mp 34715 4391 34846
intro 34847
gen 34848
mp 1287 4391 34849
intro 34850
dne 34851
intro 34852
gen 34853
mp 34659 34704 34854
gen 34855
mp 1290 34647 34856
intro 34857
imp 20592 1264
imp 1225 34859
all 34860
imp 34861 1268
imp 34862 89
imp 34863 89
imp 1225 34864
imp 34865 89
imp 34866 89
all 34867
imp 34868 89
imp 1276 34869
all 34870
imp 20020 1264
imp 1225 34872
all 34873
imp 34874 200
imp 34875 89
imp 34876 89
imp 1225 34877
imp 34878 89
imp 34879 89
all 34880
imp 34881 89
ind 1276
= 59 168
imp 34884 89
all 34885
imp 34886 89
imp 20020 34887
imp 1225 34888
all 34889
imp 102 89
imp 34890 34891
imp 34892 89
imp 34893 89
imp 1216 34894
imp 34895 89
spec 34880 193 4391
= 356 0
imp 34898 89
all 34899
imp 34900 89
spec 181 0 4391
imp 108 1225
imp 1221 34903
all 34904
spec 125 51 4391
spec 34905 1 34906
spec 34904 0 34907
mp 1225 34908 4391
mp 20020 34909 4391
mp 34901 34902 34910
intro 34911
dne 34912
intro 34913
intro 34914
gen 34915
mp 34890 4391 34916
mp 102 34917 29915
intro 34918
mp 34893 34685 34919
intro 34920
mp 34896 34897 34921
intro 34922
mp 34882 34883 34923
= 8 238
imp 34925 89
all 34926
imp 34927 89
imp 34928 1264
imp 1225 34929
all 34930
imp 1504 89
imp 34931 34932
imp 34933 89
imp 34934 89
imp 1225 34935
imp 34936 89
imp 34937 89
all 34938
imp 34939 89
* 5 168
= 356 34941
imp 34942 89
all 34943
imp 34944 89
* 17 261
= 59 34946
imp 34947 89
all 34948
imp 34949 89
imp 20592 34950
imp 1225 34951
all 34952
= 113 34941
imp 34954 89
all 34955
imp 34956 89
imp 34957 89
imp 34953 34958
imp 34959 89
imp 34960 89
imp 34945 34961
imp 34962 89
spec 34938 34208 4391
= 356 168
imp 34965 89
all 34966
imp 34967 89
spec 1232 1 4391
spec 1231 6 34969
mp 1225 34970 4391
spec 1216 5 4391
mp 34968 34971 34972
mp 34945 4391 34973
imp 34804 89
= 70 112
imp 34976 89
all 34977
imp 34978 89
= 70 148
imp 34980 89
all 34981
imp 34982 89
imp 34979 34983
spec 1245 1 4391
spec 1244 5 34985
spec 34984 168 34986
imp 1328 1376
imp 1225 34988
spec 34989 1 4391
mp 1225 34990 4391
spec 1247 17 18744
spec 209 168 18742
mp 20592 34993 4391
mp 34975 34994 4391
mp 278 34992 34995
mp 1260 34991 34996
mp 1264 34987 34997
mp 34950 4391 34998
intro 34999
= 64 34941
spec 34948 5 4391
= 15373 34946
subst 5448 1 168 4391 5523
* 1 261
= 266 35005
spec 66 168 4391
spec 35006 5 35007
subst 35003 168 1 35004 35008
mp 35001 35002 35009
intro 35010
mp 34950 4391 35011
intro 35012
mp 34975 35000 35013
intro 35014
dne 35015
intro 35016
intro 35017
gen 35018
mp 34953 4391 35019
= 8 34941
imp 35021 89
all 35022
imp 35023 89
spec 29128 1 29129
spec 30073 34208 35025
mp 121 35026 4391
spec 1255 1 4391
spec 1254 6 35028
mp 34968 35029 34972
mp 35024 35027 35030
mp 34957 35020 35031
intro 35032
mp 34960 34974 35033
intro 35034
mp 34963 34964 35035
intro 35036
intro 35037
mp 121 4391 4391
intro 35039
intro 35040
mp 1269 4391 35041
intro 35042
dne 35043
mp 121 35038 35044
intro 35045
mp 1267 4391 4391
intro 35047
intro 35048
mp 1269 4391 35049
intro 35050
dne 35051
mp 1267 35046 35052
intro 35053
mp 1270 4391 4391
intro 35055
intro 35056
mp 1272 4391 35057
intro 35058
dne 35059
mp 1270 35054 35060
intro 35061
mp 1272 4391 29296
intro 35063
dne 35064
mp 1225 35062 35065
intro 35066
mp 1273 35067 4391
mp 34940 4391 35068
intro 35069
gen 35070
mp 1275 4391 35071
intro 35072
dne 35073
intro 35074
gen 35075
mp 34871 34924 35076
gen 35077
mp 1278 34858 35078
intro 35079
+ 30584 1
= 35081 69
imp 35082 89
all 35083
imp 35084 89
= 25 30584
imp 35086 89
all 35087
imp 35088 89
= 113 7230
imp 35090 89
all 35091
imp 35092 89
+ 7230 1
= 35094 5
imp 35095 89
all 35096
imp 35097 89
imp 35098 121
imp 35093 35099
spec 30074 21625 30075
spec 35100 59 35101
= 5 21625
imp 7495 121
spec 110 5 4391
spec 35104 21625 35105
= 1 30584
refl 21625
law 35108
subst 35107 21625 5 30602 35109
mp 35103 35106 35110
mp 35089 35102 35111
= 35094 148
imp 35113 89
all 35114
imp 35115 89
imp 1225 35116
imp 5616 35117
= 147 31348
imp 35119 89
all 35120
imp 35121 89
imp 108 35122
imp 5062 35123
all 35124
= 402 112
imp 35126 89
all 35127
imp 35128 89
+ 22572 1
= 35130 148
imp 35131 89
all 35132
imp 35133 89
imp 108 35134
imp 35129 35135
all 35136
all 35137
spec 157 5 4391
spec 35138 5 35139
spec 35125 51 35140
spec 35118 1 35141
mp 4059 35142 29329
mp 1225 35143 4391
mp 35085 35112 35144
intro 35145
gen 35146
gen 35147
mp 1256 35080 35148
intro 35149
+ 32992 1
= 35151 32990
imp 35152 89
all 35153
imp 35154 89
= 13215 18
imp 35156 89
all 35157
imp 35158 89
imp 35159 30071
all 35160
spec 166 5 4391
spec 35161 1 35162
spec 164 51 35163
= 169 32990
imp 35165 89
all 35166
imp 35167 89
= 35151 168
imp 35169 89
all 35170
imp 35171 89
+ 31481 1
= 35173 261
imp 35174 89
all 35175
imp 35176 89
= 35173 5
imp 35178 89
all 35179
imp 35180 89
imp 16858 35181
imp 35177 35182
+ 30739 1
= 35184 17
imp 35185 89
all 35186
imp 35187 89
= 35184 5
imp 35189 89
all 35190
imp 35191 89
imp 108 35192
imp 35188 35193
all 35194
spec 125 32990 4391
spec 35195 6 35196
spec 35183 25606 35197
= 32990 6
imp 32994 35181
spec 110 32990 4391
spec 35200 6 35201
subst 34804 6 22271 33007 34806
subst 32994 22271 6 35203 32991
mp 35199 35202 35204
mp 35172 35198 35205
= 7 32990
imp 35207 89
all 35208
imp 35209 89
= 372 168
imp 35211 89
all 35212
imp 35213 89
imp 186 16858
imp 35214 35215
spec 16867 193 16868
spec 35216 25606 35217
mp 173 35218 4391
= 193 25606
imp 33017 186
spec 110 193 4391
spec 35221 25606 35222
subst 33020 25606 356 33019 33033
subst 33017 356 25606 35224 33035
mp 35220 35223 35225
mp 35210 35219 35226
mp 35168 35206 35227
mp 35155 35164 35228
intro 35229
gen 35230
gen 35231
mp 1249 35150 35232
intro 35233
= 3680 1313
imp 35235 89
all 35236
imp 35237 89
* 112 64
= 35239 69
spec 35236 64 4391
* 127 10394
= 35242 1
* 1234 5
* 31348 17
= 35245 15373
refl 35244
law 35247
subst 35246 1234 17 4391 35248
= 1 35245
spec 23859 1 23860
spec 31383 5 35251
subst 35250 35244 35239 35252 35248
subst 35243 35244 69 35249 35253
mp 35240 35241 35254
intro 35255
mp 35238 4391 35256
intro 35257
gen 35258
mp 1237 4391 35259
intro 35260
dne 35261
intro 35262
gen 35263
gen 35264
gen 35265
mp 1246 35234 35266
intro 35267
+ 25501 1
= 35269 69
imp 35270 89
all 35271
imp 35272 89
= 356 25501
imp 35274 89
all 35275
imp 35276 89
= 35269 5
imp 35278 89
all 35279
imp 35280 89
imp 35281 1225
imp 35277 35282
spec 34905 25501 34906
spec 35283 59 35284
= 51 25501
imp 11224 1225
spec 110 51 4391
spec 35287 25501 35288
= 1 25501
refl 25501
law 35291
subst 35290 25501 51 25580 35292
mp 35286 35289 35293
mp 35277 35285 35294
= 35269 148
imp 35296 89
all 35297
imp 35298 89
imp 1225 35299
imp 1438 35300
= 30131 31348
imp 35302 89
all 35303
imp 35304 89
imp 108 35305
imp 1324 35306
all 35307
spec 30146 5 30147
spec 35308 51 35309
spec 35301 1 35310
mp 1221 35311 4391
mp 1225 35312 4391
mp 35273 35295 35313
intro 35314
intro 35315
gen 35316
gen 35317
mp 1233 35268 35318
intro 35319
imp 97 1216
spec 175 0 4391
spec 35321 1 35322
mp 97 35323 20053
gen 35324
mp 1217 35320 35325
intro 35326
= 51 441
imp 35328 89
all 35329
imp 35330 89
imp 35331 89
imp 439 35332
imp 35333 89
imp 25472 35334
imp 1197 35335
all 35336
all 35337
imp 35338 25491
imp 35339 89
imp 35340 89
imp 25465 35341
imp 35342 89
imp 35343 89
all 35344
imp 35345 89
spec 1210 51 4391
= 432 25534
imp 35348 89
all 35349
imp 35350 89
+ 25539 430
= 51 35352
imp 35353 89
all 35354
imp 35355 89
imp 35356 89
imp 35351 35357
imp 35358 89
imp 25530 35359
imp 1197 35360
all 35361
all 35362
imp 35363 25552
imp 35364 89
imp 35365 89
imp 25515 35366
imp 35367 89
spec 35344 51 4391
mp 35363 4391 25647
mp 25515 35370 25624
intro 35371
mp 35365 25625 35372
intro 35373
mp 35368 35369 35374
intro 35375
mp 35346 35347 35376
intro 35377
mp 1212 35327 35378
intro 35379
imp 204 89
spec 236 1 4391
spec 235 5 35382
mp 35381 35383 4391
mp 186 4391 35384
intro 35385
dne 35386
intro 35387
gen 35388
gen 35389
mp 1193 35380 35390
intro 35391
spec 26340 0 26383
mp 1046 35393 4391
mp 371 35394 4391
intro 35395
mp 1173 4391 4391
intro 35397
intro 35398
mp 1175 4391 35399
intro 35400
dne 35401
mp 1173 35396 35402
intro 35403
mp 1175 4391 26390
intro 35405
dne 35406
mp 1046 35404 35407
intro 35408
mp 1176 4391 4391
intro 35410
intro 35411
mp 1178 4391 35412
intro 35413
dne 35414
mp 1176 35409 35415
intro 35416
mp 1178 4391 19053
intro 35418
dne 35419
mp 371 35417 35420
intro 35421
mp 1179 35422 4391
mp 3348 4391 35423
intro 35424
gen 35425
mp 1181 4391 35426
intro 35427
dne 35428
mp 400 4391 35429
intro 35430
gen 35431
mp 1184 4391 35432
intro 35433
dne 35434
intro 35435
gen 35436
gen 35437
gen 35438
mp 1189 35392 35439
intro 35440
imp 9257 89
imp 9369 9666
imp 35443 89
imp 35444 89
imp 9313 35445
imp 35446 89
imp 35447 89
all 35448
imp 35449 89
imp 35450 89
all 35451
imp 35452 89
= 169 17022
imp 35454 89
all 35455
imp 35456 89
+ 17027 17
= 127 35458
imp 35459 89
all 35460
imp 35461 89
imp 35462 89
imp 35457 35463
imp 35464 89
= 651 16918
imp 35466 89
all 35467
imp 35468 89
+ 16923 18
= 127 35470
imp 35471 89
all 35472
imp 35473 89
imp 35474 89
imp 35469 35475
imp 35476 89
imp 35477 89
imp 9369 35478
imp 35479 89
imp 35480 89
imp 35465 35481
imp 35482 89
imp 35483 89
all 35484
imp 35485 89
imp 35486 89
all 35487
= 239 238
imp 35489 89
all 35490
imp 35491 89
spec 680 112 4391
spec 92 261 4391
mp 35492 35493 35494
imp 9664 11997
imp 35496 89
imp 35497 89
imp 9608 35498
imp 35499 89
imp 35500 89
all 35501
imp 35502 89
imp 35503 89
all 35504
imp 35505 89
imp 9851 12539
imp 35507 89
imp 35508 89
imp 9753 35509
imp 35510 89
imp 35511 89
all 35512
imp 35513 89
imp 35514 89
all 35515
imp 35516 89
imp 1885 9597
imp 35518 89
imp 35519 89
imp 371 35520
imp 35521 89
imp 35522 89
all 35523
imp 35524 89
imp 35525 89
all 35526
imp 35527 89
= 240 25
imp 35529 89
imp 9664 35530
imp 35531 89
imp 35532 89
imp 35528 35533
imp 35534 89
imp 35535 89
all 35536
imp 35537 89
spec 35515 5 4391
spec 35536 1 4391
= 240 364
imp 35541 89
all 35542
imp 35543 89
imp 35544 89
imp 362 35545
imp 35546 89
= 240 617
imp 35548 89
all 35549
imp 35550 89
imp 35551 89
imp 615 35552
imp 35553 89
= 407 660
imp 35555 89
all 35556
imp 35557 89
imp 35558 89
imp 658 35559
imp 35560 89
imp 35561 89
imp 4820 35562
imp 35563 89
imp 35564 89
imp 19768 35565
imp 35566 89
imp 35567 89
all 35568
imp 35569 89
imp 35570 89
all 35571
imp 35572 89
imp 4423 35573
all 35574
imp 35575 89
imp 35554 35576
imp 35577 89
imp 35578 89
imp 35547 35579
imp 35580 89
imp 35581 89
all 35582
imp 35583 89
spec 9311 112 4391
imp 820 18327
imp 35586 89
imp 35587 89
imp 18311 35588
imp 35589 89
imp 35590 89
all 35591
imp 35592 89
imp 35593 89
all 35594
imp 35595 89
imp 709 35596
all 35597
imp 35598 89
imp 35465 35599
imp 35600 89
imp 35601 89
imp 18251 35602
imp 35603 89
spec 35582 17 4391
mp 18251 4391 4391
mp 35465 4391 4391
imp 4820 18368
imp 35608 89
imp 35609 89
imp 18352 35610
imp 35611 89
imp 35612 89
all 35613
imp 35614 89
imp 35615 89
all 35616
imp 35617 89
imp 4280 35618
spec 35619 1 4391
imp 16854 186
imp 521 35621
spec 25436 525 25437
spec 35622 526 35623
mp 709 35624 4391
mp 16846 35625 16872
mp 3711 35620 35626
intro 35627
gen 35628
mp 35598 35607 35629
intro 35630
mp 35601 35606 35631
intro 35632
mp 35604 35605 35633
intro 35634
mp 35584 35585 35635
intro 35636
mp 9313 4391 35637
mp 9369 4391 4391
= 3488 16947
imp 35640 89
all 35641
imp 35642 89
+ 16952 525
= 240 35644
imp 35645 89
all 35646
imp 35647 89
imp 35648 89
imp 35643 35649
imp 35650 89
imp 16972 7211
imp 35651 35652
* 3481 240
s 35654
= 169 35655
imp 35656 89
all 35657
imp 35658 89
* 1 35655
+ 35660 17
= 525 35661
imp 35662 89
all 35663
imp 35664 89
imp 35665 89
imp 35659 35666
imp 35667 89
= 7 35655
imp 35669 89
all 35670
imp 35671 89
+ 35660 5
= 525 35673
imp 35674 89
all 35675
imp 35676 89
imp 35677 89
imp 35672 35678
imp 35679 89
imp 35680 104
imp 35668 35681
all 35682
spec 19761 241 19782
spec 35683 127 35684
spec 35653 8 35685
mp 16931 35686 4391
mp 35477 35687 4391
mp 9665 35639 35688
intro 35689
mp 35444 35638 35690
intro 35691
mp 35447 35540 35692
intro 35693
mp 35538 35539 35694
intro 35695
intro 35696
mp 35477 4391 4391
intro 35698
intro 35699
mp 35479 4391 35700
intro 35701
dne 35702
mp 35477 35697 35703
intro 35704
intro 35639
intro 35706
mp 35479 4391 35707
intro 35708
dne 35709
mp 9369 35705 35710
intro 35711
mp 35480 4391 4391
intro 35713
intro 35714
mp 35482 4391 35715
intro 35716
dne 35717
mp 35480 35712 35718
intro 35719
intro 35607
intro 35721
mp 35482 4391 35722
intro 35723
dne 35724
mp 35465 35720 35725
intro 35726
mp 35483 35727 4391
mp 35517 4391 35728
intro 35729
gen 35730
mp 35485 4391 35731
intro 35732
dne 35733
mp 35506 4391 35734
intro 35735
gen 35736
mp 35488 35495 35737
intro 35738
dne 35739
intro 35740
mp 681 4391 4391
intro 35742
intro 35743
mp 683 4391 35744
intro 35745
dne 35746
mp 681 35741 35747
intro 35748
mp 683 4391 17071
intro 35750
dne 35751
mp 388 35749 35752
intro 35753
mp 684 4391 4391
intro 35755
intro 35756
mp 686 4391 35757
intro 35758
dne 35759
mp 684 35754 35760
intro 35761
mp 686 4391 19053
intro 35763
dne 35764
mp 371 35762 35765
intro 35766
mp 687 35767 4391
mp 35453 4391 35768
intro 35769
gen 35770
mp 689 4391 35771
intro 35772
dne 35773
mp 35442 4391 35774
intro 35775
gen 35776
mp 692 4391 35777
intro 35778
dne 35779
intro 35780
gen 35781
gen 35782
gen 35783
gen 35784
mp 1034 35441 35785
intro 35786
+ 1415 17
= 35788 240
imp 35789 89
all 35790
imp 35791 89
imp 35792 89
imp 327 35793
imp 35794 89
+ 30172 112
= 35796 525
imp 35797 89
all 35798
imp 35799 89
imp 35800 89
imp 18551 35801
imp 35802 89
+ 30172 5
= 35804 525
imp 35805 89
all 35806
imp 35807 89
imp 35808 89
imp 18611 35809
imp 35810 89
imp 35811 7495
imp 35803 35812
+ 30184 17
= 35814 608
imp 35815 89
all 35816
imp 35817 89
imp 35818 89
imp 18455 35819
imp 35820 89
= 7 18451
imp 35822 89
all 35823
imp 35824 89
+ 30184 5
= 35826 608
imp 35827 89
all 35828
imp 35829 89
imp 35830 89
imp 35825 35831
imp 35832 89
imp 35833 104
imp 35821 35834
all 35835
= 267 407
imp 35837 89
all 35838
imp 35839 89
imp 35840 89
imp 265 35841
imp 35842 89
= 279 407
imp 35844 89
all 35845
imp 35846 89
imp 35847 89
imp 278 35848
imp 35849 89
imp 35850 104
imp 35843 35851
all 35852
all 35853
spec 291 127 4391
spec 35854 293 35855
spec 35836 5 35856
spec 35813 1 35857
imp 18619 35811
+ 30206 5
= 35860 608
imp 35861 89
all 35862
imp 35863 89
imp 35864 89
imp 1462 35865
imp 35866 89
imp 1471 35867
all 35868
= 407 300
imp 35870 89
all 35871
imp 35872 89
imp 35873 89
imp 298 35874
imp 35875 89
= 309 407
imp 35877 89
all 35878
imp 35879 89
imp 35880 89
imp 298 35881
imp 35882 89
imp 35876 35883
all 35884
all 35885
spec 320 127 4391
spec 35886 112 35887
spec 35869 17 35888
spec 35859 5 35889
mp 336 35890 4391
mp 35795 35858 35891
spec 35859 1 35889
mp 348 35893 4391
mp 34558 35892 35894
intro 35895
intro 35896
gen 35897
gen 35898
gen 35899
gen 35900
gen 35901
mp 355 35787 35902
intro 35903
mp 306 4391 34608
intro 35905
dne 35906
mp 298 4391 35907
spec 35790 1 4391
= 34620 1
subst 35910 300 127 29945 34627
mp 310 35909 35911
intro 35912
mp 35792 4391 35913
intro 35914
gen 35915
mp 303 29938 35916
intro 35917
dne 35918
mp 313 35908 35919
intro 35920
intro 35921
gen 35922
gen 35923
gen 35924
gen 35925
mp 321 35904 35926
intro 35927
imp 251 89
all 35929
= 247 34762
= 13191 10177
imp 35932 10171
spec 27633 17 27634
spec 35933 246 35934
+ 16662 127
= 35936 1
+ 21746 112
+ 16662 112
= 35938 35939
imp 1260 7495
imp 121 35941
spec 214 5 4391
spec 35942 1 35943
= 372 241
imp 35945 89
all 35946
imp 35947 89
+ 1714 112
= 35949 525
+ 21746 127
= 35951 525
imp 35952 204
imp 35950 35953
imp 20401 35954
+ 527 127
= 35956 608
+ 23113 240
= 35958 608
imp 35959 204
imp 35957 35960
imp 20468 35961
all 35962
+ 610 240
= 35964 407
+ 22765 17
= 35966 407
imp 35967 204
imp 35965 35968
imp 3492 35969
all 35970
all 35971
+ 979 112
= 35973 584
* 846 1
+ 35975 17
= 35976 584
imp 35977 204
imp 35974 35978
imp 20998 35979
all 35980
all 35981
all 35982
= 247 955
= 250 955
imp 35985 204
imp 35984 35986
imp 245 35987
all 35988
all 35989
all 35990
all 35991
spec 259 240 4391
spec 35992 127 35993
spec 35983 17 35994
spec 35972 112 35995
spec 35963 1 35996
spec 35955 5 35997
mp 35948 35998 4391
mp 251 35999 4391
mp 248 36000 4391
mp 108 35944 36001
= 35936 525
= 35938 525
imp 36004 1260
imp 36003 36005
imp 17129 36006
+ 527 240
= 36008 608
+ 23113 127
= 36010 608
imp 36011 204
imp 36009 36012
imp 17215 36013
all 36014
+ 610 525
= 36016 407
imp 36017 35968
imp 20896 36018
all 36019
all 36020
spec 35983 112 35994
spec 36021 17 36022
spec 36015 5 36023
spec 36007 1 36024
mp 245 36025 4391
mp 248 36026 4391
mp 251 36027 4391
mp 204 36002 36028
subst 5414 5 1 36029 5445
subst 5448 1 5 36030 5523
refl 34762
law 36032
subst 35940 5 1 36031 36033
= 1 35949
refl 250
law 36036
subst 36035 250 240 4391 36037
subst 10173 250 34762 36034 36038
subst 35937 240 34762 36039 4391
mp 35931 35935 36040
mp 5411 4391 36041
intro 36042
gen 36043
mp 35930 4391 36044
intro 36045
dne 36046
mp 37 4391 36047
intro 36048
gen 36049
mp 270 4391 36050
intro 36051
dne 36052
intro 36053
mp 283 4391 4391
intro 36055
intro 36056
mp 285 4391 36057
intro 36058
dne 36059
mp 283 36054 36060
intro 36061
mp 285 4391 34842
intro 36063
dne 36064
mp 278 36062 36065
intro 36066
mp 286 36067 4391
intro 36068
mp 271 4391 4391
intro 36070
intro 36071
mp 273 4391 36072
intro 36073
dne 36074
mp 271 36069 36075
intro 36076
mp 265 4391 4391
intro 36078
intro 36079
mp 273 4391 36080
intro 36081
dne 36082
mp 265 36077 36083
intro 36084
mp 274 36085 4391
intro 36086
intro 36087
gen 36088
gen 36089
gen 36090
gen 36091
mp 292 35928 36092
intro 36093
s 35936
+ 36095 1
= 36096 35936
imp 36097 89
all 36098
imp 36099 89
spec 181 247 4391
+ 35949 1
= 36102 35936
imp 36103 89
all 36104
imp 36105 89
= 36096 35949
imp 36107 89
all 36108
imp 36109 89
+ 17021 240
s 36111
+ 36112 1
+ 22533 127
= 36113 36114
imp 36115 89
all 36116
imp 36117 89
+ 36114 1
= 36119 5
imp 36120 89
all 36121
imp 36122 89
= 36113 5
imp 36124 89
all 36125
imp 36126 89
imp 36123 36127
imp 36118 36128
* 609 127
+ 36130 525
s 36131
+ 36132 1
= 36133 17
imp 36134 89
all 36135
imp 36136 89
= 36133 5
imp 36138 89
all 36139
imp 36140 89
imp 108 36141
imp 36137 36142
all 36143
s 247
spec 125 36145 4391
spec 36144 250 36146
spec 36129 247 36147
+ 16662 241
+ 36149 1
= 36150 35949
imp 36151 89
all 36152
imp 36153 89
= 36096 36149
imp 36155 89
all 36156
imp 36157 89
+ 17021 526
= 36113 36159
imp 36160 89
all 36161
imp 36162 89
+ 36159 1
= 36164 5
imp 36165 89
all 36166
imp 36167 89
imp 36168 36127
imp 36163 36169
spec 36144 34798 36146
spec 36170 250 36171
+ 16662 238
+ 36173 1
= 36174 36149
imp 36175 89
all 36176
imp 36177 89
= 36096 36173
imp 36179 89
all 36180
imp 36181 89
+ 17021 241
= 36113 36183
imp 36184 89
all 36185
imp 36186 89
+ 36183 1
= 36188 5
imp 36189 89
all 36190
imp 36191 89
imp 36192 36127
imp 36187 36193
+ 246 261
spec 36144 36195 36146
spec 36194 34798 36196
= 36145 36195
= 36095 1
imp 36199 36127
spec 110 36145 4391
spec 36200 36195 36201
= 1 36173
addS 246 112
law 36204
refl 36195
law 36206
subst 36203 36195 36145 36205 36207
mp 36198 36202 36208
mp 36182 36197 36209
+ 16662 1
= 36211 16662
imp 36212 89
all 36213
imp 36214 89
+ 17021 1
= 36216 17021
imp 36217 89
all 36218
imp 36219 89
+ 17021 5
= 36188 36221
imp 36222 89
all 36223
imp 36224 89
imp 20642 36225
imp 36220 36226
+ 36130 1
= 36228 36130
imp 36229 89
all 36230
imp 36231 89
+ 36130 17
+ 36233 1
+ 36130 5
= 36234 36235
imp 36236 89
all 36237
imp 36238 89
imp 108 36239
imp 36232 36240
all 36241
+ 19786 1
= 36243 112
imp 36244 89
all 36245
imp 36246 89
+ 19786 17
+ 36248 1
= 36249 135
imp 36250 89
all 36251
imp 36252 89
imp 108 36253
imp 36247 36254
all 36255
all 36256
spec 144 246 4391
spec 36257 246 36258
spec 36242 261 36259
spec 36227 238 36260
spec 92 246 4391
mp 36215 36261 36262
mp 245 36263 4391
mp 36178 36210 36264
mp 36158 36172 36265
+ 1714 1
= 36267 35949
imp 36268 89
all 36269
imp 36270 89
= 36150 1714
imp 36272 89
all 36273
imp 36274 89
= 36164 22533
imp 36276 89
all 36277
imp 36278 89
+ 22533 1
= 36280 5
imp 36281 89
all 36282
imp 36283 89
imp 36284 36168
imp 36279 36285
+ 36130 609
+ 36287 1
= 36288 17
imp 36289 89
all 36290
imp 36291 89
= 36288 5
imp 36293 89
all 36294
imp 36295 89
imp 108 36296
imp 36292 36297
all 36298
spec 125 34798 4391
spec 36299 249 36300
spec 36286 250 36301
* 241 168
+ 36303 1
= 36304 1714
imp 36305 89
all 36306
imp 36307 89
= 36150 36303
imp 36309 89
all 36310
imp 36311 89
* 526 261
= 36164 36313
imp 36314 89
all 36315
imp 36316 89
+ 36313 1
= 36318 5
imp 36319 89
all 36320
imp 36321 89
imp 36322 36168
imp 36317 36323
spec 36299 34794 36300
spec 36324 249 36325
= 34798 34794
= 36149 1
imp 36328 36168
spec 110 34798 4391
spec 36329 34794 36330
= 1 36303
mulS 238 5
law 36333
refl 34794
law 36335
subst 36332 34794 34798 36334 36336
mp 36327 36331 36337
mp 36312 36326 36338
= 36318 527
imp 36340 89
all 36341
imp 36342 89
imp 16858 36343
imp 7309 36344
+ 21749 1
= 36346 610
imp 36347 89
all 36348
imp 36349 89
imp 108 36350
imp 7313 36351
all 36352
+ 18871 1
= 36354 148
imp 36355 89
all 36356
imp 36357 89
imp 108 36358
imp 17539 36359
all 36360
all 36361
spec 157 238 4391
spec 36362 238 36363
spec 36353 6 36364
spec 36345 1 36365
mp 17020 36366 17054
mp 186 36367 4391
mp 36308 36339 36368
mp 36275 36302 36369
= 250 250
spec 36269 17 4391
mp 36371 36372 36037
intro 36373
mp 36271 36370 36374
mp 36154 36266 36375
mp 36110 36148 36376
= 250 247
= 35949 1
imp 36379 36123
spec 110 250 4391
spec 36380 247 36381
= 1 35936
refl 247
law 36384
subst 36383 247 240 4391 36385
subst 36379 240 247 36386 4391
mp 36378 36382 36387
mp 36106 36377 36388
mp 36100 36101 36389
intro 36390
mp 186 36391 35384
intro 36392
dne 36393
intro 36394
intro 36395
intro 36396
gen 36397
gen 36398
gen 36399
gen 36400
gen 36401
gen 36402
mp 260 36094 36403
intro 36404
imp 5448 89
spec 209 5 18742
imp 1268 1260
spec 206 5 4391
spec 36408 1 36409
mp 200 36410 4391
mp 204 36407 36411
spec 35104 1 35105
subst 5448 1 5 4391 5523
mp 104 36413 36414
mp 108 4391 36415
intro 36416
mp 36406 36412 36417
intro 36418
gen 36419
gen 36420
mp 237 36405 36421
intro 36422
imp 117 89
= 221 220
* 112 193
= 220 36426
imp 36427 20632
imp 1985 36428
= 36426 221
imp 36430 10290
imp 30071 36431
all 36432
spec 226 5 4391
spec 36433 17 36434
spec 36429 1 36435
imp 34932 1328
spec 206 17 4391
spec 36437 5 36438
mp 36424 36439 4391
mp 1339 36436 36440
* 112 6
= 1 36442
refl 220
law 36444
subst 36443 220 221 4391 36445
mp 36425 36441 36446
subst 5414 5 17 36447 5445
mp 37 4391 36448
intro 36449
= 36426 220
imp 36451 5411
imp 132 36452
* 127 193
= 36454 221
= 127 5
imp 36455 36456
imp 29125 36457
all 36458
spec 226 17 4391
spec 36459 5 36460
spec 36453 1 36461
mp 117 36462 4391
mp 222 36463 4391
mp 37 4391 36464
intro 36465
mp 36424 36450 36466
intro 36467
dne 36468
intro 36469
gen 36470
gen 36471
gen 36472
mp 230 36423 36473
intro 36474
= 34208 0
= 127 128
= 1 21479
refl 7302
law 36479
subst 36478 7302 112 7304 36480
subst 36477 0 1 20089 36481
subst 5412 113 17 4391 36482
intro 36483
= 34800 0
= 24138 0
imp 36486 191
spec 218 64 4391
spec 36487 1 36488
+ 10394 5
= 36490 1
= 1 34941
mulS 1 5
law 36493
refl 34208
law 36495
subst 36492 34208 34800 36494 36496
subst 36491 34208 0 4391 36497
mp 36485 36489 36498
mp 191 36484 36499
intro 36500
+ 36442 34208
+ 36442 0
= 36502 36503
+ 1 34941
= 36505 25407
= 34941 0
imp 36506 36507
+ 1 34946
= 36509 13
= 34946 5
imp 36510 36511
all 36512
spec 46 34208 4391
spec 36513 0 36514
spec 36508 36442 36515
* 127 168
+ 36517 34941
= 36518 1
* 113 6
* 7300 168
= 36521 1
* 17 6
* 112 168
= 36524 1
+ 36517 0
= 1 36526
add0 36442
law 36528
refl 36503
law 36530
subst 36527 36503 36442 36529 36531
= 1 36517
refl 36442
law 36534
subst 36533 36442 36523 4391 36535
subst 36525 36442 36503 36532 36536
* 1 168
= 36521 36538
refl 36520
law 36540
subst 36539 113 17 4391 36541
subst 36522 36523 36503 36537 36542
+ 3473 112
+ 64 36544
+ 1 36545
= 1 36521
* 10177 22271
+ 5 127
* 36549 32974
= 36550 1
+ 1 64
+ 36552 36544
+ 33247 1
+ 5 24138
= 36554 36555
spec 22 64 30532
spec 36556 36544 36557
* 1 22271
* 112 22271
+ 36559 36560
* 5 32974
* 127 32974
+ 36562 36563
= 36564 1
+ 36552 36560
+ 33247 36563
= 36567 36554
= 36563 1
+ 112 3473
spec 13192 3473 13193
+ 7230 148
+ 7232 146
= 36573 1
+ 112 148
+ 127 146
= 36576 128
refl 36575
law 36578
subst 36577 148 3473 31852 36579
= 36573 33552
refl 36572
law 36582
subst 36581 7230 112 7237 36583
subst 36574 36575 36570 36580 36584
spec 7243 5 7251
subst 36569 36572 36570 36585 36586
subst 36569 36570 36544 36571 36587
refl 36566
law 36589
subst 36568 36560 36544 36588 36590
+ 1 36563
= 36564 36592
= 36562 1
+ 52 64
+ 21625 10394
+ 1 10394
= 36596 36597
refl 36595
law 36599
subst 36598 52 1 21628 36600
spec 30644 5 30645
subst 36594 36595 36552 36601 36602
refl 36561
law 36604
subst 36593 36559 36552 36603 36605
subst 36565 36566 36553 36591 36606
* 36549 1
+ 59 3680
= 36608 36609
spec 79 112 30655
spec 36610 22271 36611
subst 36551 36561 36553 36607 36612
subst 36551 36553 36546 36558 36613
* 10177 6
* 36549 168
= 36616 36608
refl 36615
law 36618
subst 36617 6 22271 33007 36619
spec 13192 1 13193
subst 36539 113 10177 36621 36541
subst 36522 36615 36548 36620 36622
subst 36522 36548 36546 36614 36623
subst 36547 36520 36546 36624 36541
+ 36544 36552
+ 19223 127
+ 36627 33247
= 36628 1
+ 64 112
+ 1 36630
+ 3473 36631
+ 10394 127
+ 5 36633
+ 19223 36634
= 36635 1
+ 3473 36630
+ 1 36637
+ 19223 36633
+ 5 36639
= 36640 8
+ 19223 24138
+ 10394 32435
= 36642 36643
spec 33444 64 33445
spec 36644 112 36645
refl 36638
law 36647
subst 36641 36637 36545 36646 36648
spec 33444 1 33445
spec 32437 36630 36650
subst 36636 36638 36546 36649 36651
+ 112 36552
+ 3473 36653
+ 127 33247
+ 19223 36655
= 36656 32435
= 36655 1
+ 112 64
+ 1 36659
+ 127 10394
+ 5 36661
= 36662 8
spec 13192 64 13193
refl 36660
law 36665
subst 36663 36659 36630 36664 36666
spec 13166 64 30969
subst 36658 36660 36631 36667 36668
refl 36654
law 36670
subst 36657 36653 36631 36669 36671
+ 36627 1
+ 19223 128
= 36673 36674
+ 3036 5
+ 36676 1
= 36677 33440
all 36678
spec 23 3473 4391
spec 36679 112 36680
spec 36675 36552 36681
subst 36629 36654 36632 36672 36682
subst 36629 36632 36546 36652 36683
+ 36544 34208
+ 36627 34941
= 36686 36673
= 34941 1
= 34941 59
subst 36689 6 22271 33007 36496
subst 36688 36559 36552 36603 36690
refl 36685
law 36692
subst 36687 34208 36552 36691 36693
= 36518 36505
= 36517 1
= 36517 3680
subst 36697 6 22271 33007 36535
subst 36696 36560 36544 36588 36698
refl 36502
law 36700
subst 36695 36442 36544 36699 36701
subst 36519 36685 36626 36694 36702
subst 36519 36626 36546 36684 36703
subst 36519 36546 36520 36625 36704
subst 36519 36520 36503 36543 36705
mp 36504 36516 36706
mp 36476 36501 36707
mp 5411 4391 36708
intro 36709
gen 36710
mp 116 4391 36711
intro 36712
dne 36713
intro 36714
intro 36715
gen 36716
gen 36717
gen 36718
mp 227 36475 36719
intro 36720
+ 5 193
= 36722 0
= 193 0
imp 36723 36724
imp 217 36725
all 36726
= 25407 0
imp 36728 2538
ind 217
mp 36729 36730 25211
= 9 0
nz 8
law 36733
= 650 1
+ 17 6
= 1 36736
addS 5 1
law 36738
refl 36722
law 36740
subst 36737 36722 9 36739 36741
subst 36735 36722 0 4391 36742
mp 36732 36734 36743
intro 36744
dne 36745
intro 36746
intro 36747
gen 36748
mp 36727 36731 36749
gen 36750
mp 219 36721 36751
intro 36752
spec 19621 1 19622
mp 108 36754 4391
mp 187 36755 4391
mp 186 25217 36756
mp 204 36757 4391
mp 4054 25213 36758
intro 36759
dne 36760
intro 36761
intro 36762
gen 36763
gen 36764
mp 215 36753 36765
intro 36766
spec 1978 1 4391
= 20729 1
= 1 133
refl 135
law 36771
subst 36770 135 17 4391 36772
subst 10279 17 135 36773 10909
= 20729 128
+ 51 10177
+ 112 193
+ 127 6
= 1 36778
= 36778 1
+ 112 356
+ 127 22271
= 36782 1
+ 51 113
+ 51 7300
= 36785 356
refl 36784
law 36787
subst 36786 113 10177 36621 36788
+ 127 356
+ 51 128
= 36790 36791
spec 13204 51 13205
spec 36792 1 36793
subst 36783 36784 36776 36789 36794
= 36778 128
refl 36777
law 36797
subst 36796 193 356 33035 36798
subst 36780 36781 36776 36795 36799
subst 36779 36777 36776 36800 36798
+ 31293 1
+ 30717 5
= 36803 1
+ 30717 1
= 36805 36791
spec 22275 112 22276
spec 36806 1 36807
subst 36804 36784 36776 36789 36808
= 20729 13
refl 372
law 36811
subst 36810 261 31293 31496 36812
subst 36769 36802 36776 36809 36813
subst 36769 36776 36777 36801 36814
subst 36775 193 5 33762 36815
subst 36769 135 17 36774 36816
mp 1939 36768 36817
intro 36818
mp 1980 4391 36819
intro 36820
gen 36821
mp 196 20102 36822
intro 36823
dne 36824
mp 1942 4391 36825
intro 36826
= 112 113
= 1 7302
refl 21416
law 36830
subst 36829 21416 17 33390 36831
subst 36828 0 1 20089 36832
subst 7298 25 5 4391 36833
mp 37 4391 36834
intro 36835
dne 36836
mp 1942 4391 36837
intro 36838
mp 192 36827 36839
intro 36840
dne 36841
mp 1942 4391 36842
intro 36843
gen 36844
mp 107 4391 36845
intro 36846
dne 36847
intro 36848
intro 36849
gen 36850
gen 36851
mp 211 36767 36852
intro 36853
imp 1190 20533
all 36855
imp 206 36856
all 36857
imp 97 89
imp 36859 20020
all 36860
ind 206
mp 97 4391 20053
intro 36863
dne 36864
intro 36865
gen 36866
mp 36861 36862 36867
spec 175 1 4391
spec 174 17 36869
spec 36437 1 4391
= 239 6
imp 36872 89
all 36873
imp 36874 89
imp 1504 36875
spec 175 17 4391
spec 36876 1 36877
mp 121 36878 4391
subst 16864 193 5 33762 36879
mp 1942 4391 36880
intro 36881
mp 1268 36871 36882
mp 1260 36870 36883
subst 34928 193 5 33762 36884
mp 19945 4391 36885
intro 36886
gen 36887
mp 196 20102 36888
intro 36889
dne 36890
mp 20533 4391 36891
intro 36892
spec 97 6 4391
subst 20592 0 1 20089 36894
mp 20533 4391 36895
intro 36896
mp 192 36893 36897
intro 36898
dne 36899
intro 36900
gen 36901
intro 36902
gen 36903
mp 36858 36868 36904
mp 207 36854 36905
intro 36906
imp 36724 89
= 6 193
imp 36909 89
all 36910
imp 36911 89
imp 36908 36912
imp 198 36913
all 36914
imp 2538 89
= 0 193
imp 36917 89
all 36918
imp 36919 89
imp 36916 36920
ind 198
mp 2538 4391 20056
intro 36923
dne 36924
intro 36925
mp 36921 36922 36926
= 193 193
spec 36910 1 4391
refl 193
law 36930
mp 36928 36929 36931
intro 36932
intro 36933
intro 36934
gen 36935
mp 36915 36927 36936
mp 199 36907 36937
intro 36938
spec 110 1 4391
spec 109 5 36940
subst 5414 5 1 4391 5445
mp 5448 36941 36942
mp 204 25218 36943
mp 4054 25213 36944
intro 36945
intro 36946
gen 36947
gen 36948
mp 190 36939 36949
intro 36950
nz 1
law 36952
= 36722 21414
+ 1 6
= 36955 25407
= 6 0
imp 36956 36957
+ 1 168
= 36959 13
= 168 5
imp 36960 36961
all 36962
spec 46 193 4391
spec 36963 0 36964
spec 36958 5 36965
= 36736 1
= 1 21416
refl 21414
law 36969
subst 36968 21414 5 21620 36970
subst 32973 5 21414 36971 4391
+ 17 22271
= 36973 1
+ 17 356
= 36975 32983
spec 30811 51 30812
spec 36976 1 36977
subst 36974 22273 32970 32981 36978
= 36736 25
subst 36980 193 356 33035 36741
subst 36967 31946 32970 36979 36981
subst 36967 32970 7 33012 36982
subst 36967 7 21414 36972 36983
mp 36954 36966 36984
mp 36724 36953 36985
mp 89 4391 36986
intro 36987
gen 36988
mp 179 4391 36989
intro 36990
dne 36991
intro 36992
gen 36993
mp 182 36951 36994
intro 36995
spec 35212 1 4391
+ 261 5
= 36998 193
= 1 135
refl 25
law 37001
subst 37000 25 5 4391 37002
subst 5414 5 25 37003 5445
= 36998 1
+ 51 42
s 25
= 1 18560
= 18560 1
+ 42 51
+ 15303 51
= 37011 1
+ 1 32974
spec 31947 17 31949
+ 1 32992
+ 5 31481
= 37016 8
refl 37015
law 37018
subst 37017 32992 32974 33385 37019
+ 15303 1
= 37021 30809
spec 22 17 30532
spec 37022 51 37023
subst 37012 37015 37013 37020 37024
subst 37012 37013 37006 37014 37025
s 42
= 1 37011
+ 42 0
s 37029
+ 15303 0
s 37031
= 37032 193
add0 42
law 37034
refl 37030
law 37036
subst 37033 37029 42 37035 37037
addS 42 0
law 37039
subst 37012 37030 37027 37038 37040
refl 37010
law 37042
subst 37028 37010 37027 37041 37043
= 18560 193
spec 13333 1 13334
refl 37007
law 37047
subst 37045 25 42 37046 37048
subst 37009 37027 37010 37044 37049
subst 37009 37010 37006 37026 37050
subst 37008 37007 37006 37051 37048
+ 31293 5
= 37053 1
+ 51 135
= 37055 356
refl 32983
law 37057
subst 37056 25 42 37046 37058
= 36802 36784
spec 22275 17 22276
spec 37060 1 37061
subst 37054 32983 37006 37059 37062
= 36998 13
refl 169
law 37065
subst 37064 168 32974 33400 37066
subst 37005 32982 37006 37063 37067
subst 37005 37006 37007 37052 37068
subst 36999 25 5 37004 37069
mp 170 36997 37070
intro 37071
mp 35214 4391 37072
intro 37073
gen 37074
mp 107 4391 37075
intro 37076
dne 37077
intro 37078
gen 37079
gen 37080
mp 176 36996 37081
intro 37082
spec 130 1 4391
+ 113 5
= 37085 18
= 13215 113
= 7300 112
imp 37087 37088
= 28831 8
= 28830 5
imp 37090 37091
all 37092
spec 40 113 4391
spec 37093 17 37094
spec 37089 5 37095
+ 7300 17
= 37097 1
+ 1 15303
+ 133 5
= 1 37100
= 37100 1
+ 15305 5
= 37103 1
+ 5 10177
spec 32 112 30827
+ 17 7300
= 37107 25
refl 30809
law 37109
subst 37108 113 10177 36621 37110
+ 15305 1
+ 17 128
= 37112 37113
spec 30491 112 30492
spec 37114 1 37115
subst 37104 30809 37105 37111 37116
subst 37104 37105 37099 37106 37117
= 37100 13
spec 13192 5 13193
refl 159
law 37121
subst 37119 135 15303 37120 37122
subst 37102 37021 37099 37118 37123
subst 37101 159 37099 37124 37122
+ 10177 5
+ 36549 17
= 37127 1
+ 1 135
+ 5 133
= 37130 8
refl 37129
law 37132
subst 37131 135 15303 37120 37133
+ 36549 1
= 37135 13165
spec 22 112 30532
spec 37136 5 37137
subst 37128 37129 37099 37134 37138
= 37097 42
refl 37085
law 37141
subst 37140 113 10177 36621 37142
subst 37098 37126 37099 37139 37143
subst 37098 37099 159 37125 37144
subst 37098 159 18 4391 37145
mp 37086 37096 37146
mp 114 37084 37147
intro 37148
mp 132 4391 37149
intro 37150
gen 37151
mp 162 4391 37152
intro 37153
dne 37154
intro 37155
gen 37156
gen 37157
gen 37158
mp 167 37083 37159
intro 37160
+ 23863 1
= 37162 146
imp 37163 89
all 37164
imp 37165 89
+ 23865 1
= 37167 23863
imp 37168 89
all 37169
imp 37170 89
+ 3473 3680
+ 23863 37172
= 37173 146
spec 37169 37172 4391
+ 19223 64
+ 23865 37176
= 37177 3413
= 1 30389
refl 1420
law 37180
subst 37179 1420 127 4391 37181
subst 7210 127 1420 37182 8726
* 30389 5
+ 19223 37184
+ 23865 37185
* 30389 1
= 37186 37187
= 1 7300
subst 37189 113 17 4391 7434
subst 10279 17 113 37190 10909
= 37186 1
+ 3473 3036
+ 15660 37193
+ 64 37194
* 1420 113
* 30389 7300
= 1 37197
= 37197 1
+ 5 240
* 37200 10177
+ 17 525
* 37202 36549
= 37203 1
+ 64 3473
+ 15660 3036
+ 37205 37206
+ 10394 19223
+ 2199 16197
+ 37208 37209
= 37210 1
+ 3473 37206
+ 64 37212
+ 19223 37209
+ 10394 37214
= 37215 24138
+ 19223 30463
+ 2199 32435
= 37217 37218
spec 33444 15660 33445
spec 37219 3036 37220
refl 37213
law 37222
subst 37216 37212 37194 37221 37223
+ 37208 1
= 37225 36643
spec 25049 3473 25050
spec 37226 37206 37227
subst 37211 37213 37195 37224 37228
* 5 10177
* 240 10177
+ 37230 37231
* 17 36549
* 525 36549
+ 37233 37234
= 37235 1
+ 37205 37231
+ 37208 37234
= 37238 37225
= 37234 1
+ 7246 23863
+ 23924 23865
= 37242 1
+ 15660 23863
+ 2199 23865
= 37245 30463
refl 37244
law 37247
subst 37246 23863 3036 23868 37248
+ 1 23865
= 37242 37250
refl 37241
law 37252
subst 37251 7246 15660 23928 37253
subst 37243 37244 37206 37249 37254
* 525 8
+ 23924 22586
= 37256 37257
spec 24002 1 24003
spec 37258 112 37259
subst 37240 37241 37206 37255 37260
refl 37237
law 37262
subst 37239 37231 37206 37261 37263
+ 1 37234
= 37235 37265
= 37233 1
+ 59 3473
+ 69 19223
= 37269 33269
refl 37268
law 37271
subst 37270 59 64 15396 37272
spec 72 112 24573
subst 37267 37268 37205 37273 37274
refl 37232
law 37276
subst 37266 37230 37205 37275 37277
subst 37236 37237 37207 37264 37278
* 37202 1
+ 70 22586
= 37280 37281
spec 15654 240 15655
spec 37282 10177 37283
subst 37204 37232 37207 37279 37284
subst 37204 37207 37195 37229 37285
* 37200 113
* 37202 7300
= 37288 37280
refl 37287
law 37290
subst 37289 113 10177 36621 37291
* 1 7300
= 37197 37293
spec 22355 5 22356
refl 37196
law 37296
subst 37294 1420 37200 37295 37297
subst 37199 37287 37201 37292 37298
subst 37199 37201 37195 37286 37299
subst 37198 37196 37195 37300 37297
+ 15660 3473
+ 64 37302
+ 3036 37303
+ 2199 19223
+ 10394 37305
+ 16197 37306
= 37307 1
+ 3036 37302
+ 64 37309
+ 16197 37305
+ 10394 37311
= 37312 24138
= 37311 1
+ 3036 3473
+ 15660 37315
+ 16197 19223
+ 2199 37317
= 37318 30463
+ 16197 1
+ 1 16197
= 37320 37321
spec 15 3036 4391
spec 37322 3473 37323
refl 37316
law 37325
subst 37319 37315 37193 37324 37326
+ 16197 30463
+ 2199 37320
= 37328 37329
+ 19173 8
+ 19173 1
+ 5 37332
= 37331 37333
all 37334
spec 34 3036 4391
spec 37335 15660 37336
spec 37330 3473 37337
subst 37314 37316 37194 37327 37338
refl 37310
law 37340
subst 37313 37309 37194 37339 37341
+ 16197 24138
+ 10394 37320
= 37343 37344
spec 37335 64 37336
spec 37345 37302 37346
subst 37308 37310 37195 37342 37347
* 1420 1
+ 3473 37349
+ 3036 37350
+ 16197 37185
= 37352 37320
= 37185 1
+ 64 15660
+ 3473 37355
+ 10394 2199
+ 19223 37357
= 37358 1
+ 3473 15660
+ 64 37360
+ 19223 2199
+ 10394 37362
= 37363 24138
spec 33270 15660 33271
refl 37361
law 37366
subst 37364 37360 37302 37365 37367
spec 36644 15660 36645
subst 37359 37361 37303 37368 37369
= 37185 32435
= 37184 1
* 37200 1
* 37202 5
= 37374 1
+ 59 7246
+ 69 23924
= 37377 1
+ 64 7246
+ 10394 23924
= 37380 24138
refl 37379
law 37382
subst 37381 7246 15660 23928 37383
= 37377 24587
refl 37376
law 37386
subst 37385 59 64 15396 37387
subst 37378 37379 37355 37384 37388
spec 37282 1 37283
subst 37375 37376 37355 37389 37390
= 37184 64
refl 37349
law 37393
subst 37392 1420 37200 37295 37394
subst 37372 37373 37355 37391 37395
refl 37350
law 37397
subst 37371 37349 37355 37396 37398
subst 37354 37356 37303 37370 37399
refl 37351
law 37401
subst 37353 37350 37303 37400 37402
+ 1 37185
= 37186 37404
+ 23863 37350
refl 37406
law 37407
subst 37405 23863 3036 23868 37408
subst 37192 37351 37304 37403 37409
subst 37192 37304 37195 37348 37410
subst 37192 37195 37196 37301 37411
subst 37188 113 17 37191 37412
subst 37178 1420 127 37183 37413
mp 37174 37175 37414
intro 37415
mp 37171 4391 37416
intro 37417
gen 37418
mp 116 4391 37419
intro 37420
dne 37421
mp 37166 4391 37422
intro 37423
gen 37424
mp 131 4391 37425
intro 37426
dne 37427
intro 37428
intro 37429
gen 37430
gen 37431
gen 37432
gen 37433
mp 158 37161 37434
intro 37435
+ 1861 1
= 37437 133
imp 37438 89
all 37439
imp 37440 89
+ 17422 1
= 37442 1861
imp 37443 89
all 37444
imp 37445 89
+ 1861 8
= 37447 133
spec 37444 8 4391
+ 17422 18
= 37450 10177
+ 30389 1
= 37450 37452
= 37450 1
+ 112 240
+ 5 37455
+ 1 37456
+ 1420 113
+ 30389 7300
= 1 37459
= 37459 1
+ 37200 10177
+ 37202 36549
= 37463 1
+ 1 37455
+ 5 37465
spec 32 37455 30827
+ 240 10177
+ 5 37468
+ 525 36549
+ 17 37470
= 37471 25
= 37470 1
+ 1 1861
+ 5 17422
= 37475 8
spec 22355 112 22356
refl 37474
law 37478
subst 37476 1861 37455 37477 37479
+ 525 8
+ 5 853
= 37481 37482
spec 22243 1 22244
spec 37483 112 37484
subst 37473 37474 37465 37480 37485
refl 37469
law 37487
subst 37472 37468 37465 37486 37488
+ 37202 1
+ 17 853
= 37490 37491
spec 30491 240 30492
spec 37492 10177 37493
subst 37464 37469 37466 37489 37494
subst 37464 37466 37457 37467 37495
+ 37200 113
+ 37202 7300
= 37498 37490
refl 37497
law 37500
subst 37499 113 10177 36621 37501
+ 1 7300
= 37459 37503
refl 37458
law 37505
subst 37504 1420 37200 37295 37506
subst 37461 37497 37462 37502 37507
subst 37461 37462 37457 37496 37508
subst 37460 37458 37457 37509 37506
+ 37455 13
+ 127 525
+ 37512 13228
= 37513 1
+ 1 37200
+ 112 37515
+ 5 37202
+ 127 37517
= 37518 1
+ 112 37200
+ 1 37520
+ 127 37202
+ 5 37522
= 37523 8
+ 127 25
= 37525 37113
spec 13204 5 13205
spec 37526 240 37527
refl 37521
law 37529
subst 37524 37520 37456 37528 37530
spec 13166 37200 30969
subst 37519 37521 37457 37531 37532
+ 240 13
+ 112 37534
+ 525 13228
+ 127 37536
= 37537 128
= 37536 1
+ 1 1420
+ 5 30389
= 37541 8
refl 37540
law 37543
subst 37542 1420 37200 37295 37544
spec 37483 5 37484
subst 37539 37540 37515 37545 37546
refl 37535
law 37548
subst 37538 37534 37515 37547 37549
+ 37512 1
+ 127 853
= 37551 37552
+ 1420 1
= 37554 13201
all 37555
spec 23 112 4391
spec 37556 240 37557
spec 37553 13 37558
subst 37514 37535 37516 37550 37559
subst 37514 37516 37457 37533 37560
+ 37455 8
+ 37512 18
= 37563 37551
refl 37562
law 37565
subst 37564 8 13 13267 37566
+ 1 18
= 37450 37568
refl 37447
law 37570
subst 37569 1861 37455 37477 37571
subst 37454 37562 37511 37567 37572
subst 37454 37511 37457 37561 37573
subst 37454 37457 37458 37510 37574
subst 37453 113 17 37191 37575
subst 37451 1420 127 37183 37576
mp 37448 37449 37577
intro 37578
mp 37446 4391 37579
intro 37580
gen 37581
mp 116 4391 37582
intro 37583
dne 37584
mp 37441 4391 37585
intro 37586
gen 37587
mp 131 4391 37588
intro 37589
dne 37590
intro 37591
intro 37592
gen 37593
gen 37594
gen 37595
gen 37596
mp 145 37436 37597
intro 37598
= 13164 17
spec 35127 8 4391
+ 240 18
= 37602 1
= 37602 13
= 1 28830
subst 37605 7300 112 4391 28959
subst 10179 112 7300 37606 10276
+ 1 36549
+ 28830 5
= 1 37609
= 37609 1
+ 29132 5
= 37612 1
+ 5 13191
spec 32 127 30827
+ 17 1420
= 37616 25
spec 25029 1 25030
refl 13165
law 37619
subst 37617 128 13191 37618 37620
+ 29132 1
+ 17 402
= 37622 37623
spec 30491 127 30492
spec 37624 1 37625
subst 37613 13165 37614 37621 37626
subst 37613 37614 37608 37615 37627
= 37609 13
spec 25029 5 25030
refl 13215
law 37631
subst 37629 7300 36549 37630 37632
subst 37611 37135 37608 37628 37633
subst 37610 13215 37608 37634 37632
+ 127 13
+ 240 13228
= 37637 1
+ 5 28830
= 37639 8
refl 37503
law 37641
subst 37640 7300 36549 37630 37642
all 37483
spec 34 127 4391
spec 37644 1 37645
spec 13203 5 37646
subst 37638 37503 37608 37643 37647
= 37602 402
refl 13164
law 37650
subst 37649 8 13 13267 37651
subst 37603 37636 37608 37648 37652
subst 37603 37608 13215 37635 37653
subst 37604 7300 112 37607 37654
subst 37603 113 17 37191 37655
mp 37600 37601 37656
intro 37657
mp 35129 4391 37658
intro 37659
gen 37660
mp 116 4391 37661
intro 37662
dne 37663
mp 30071 4391 37664
intro 37665
gen 37666
mp 116 4391 37667
intro 37668
dne 37669
intro 37670
intro 37671
gen 37672
gen 37673
gen 37674
mp 126 37599 37675
intro 37676
= 21414 1
spec 106 0 4391
= 21416 1
subst 37680 5 1 4391 21620
mp 37678 37679 37681
intro 37682
intro 37683
gen 37684
gen 37685
mp 111 37677 37686
intro 37687
= 25606 193
spec 100 51 4391
= 1 6
subst 37691 193 356 33035 36931
subst 33021 356 193 37692 33019
mp 37689 37690 37693
intro 37694
gen 37695
mp 103 37688 37696
intro 37697
spec 95 1 4391
spec 3 1 4391
mp 3 37699 37700
intro 37701
gen 37702
mp 98 37698 37703
intro 37704
= 25407 1
spec 90 0 4391
mp 37706 37707 33025
intro 37708
gen 37709
mp 93 37705 37710
intro 37711
* 69 193
* 17 221
= 37713 37714
imp 84 37715
all 37716
* 1 0
* 5 37718
= 2590 37719
ind 84
* 69 0
= 37722 1
* 5 0
* 17 0
= 37725 70
= 1 37724
mul0 1
law 37728
refl 37718
law 37730
subst 37727 37718 0 37729 37731
refl 37724
law 37733
subst 37726 0 37718 37732 37734
= 1 37725
mul0 5
law 37737
subst 37736 37724 0 37738 37734
subst 20047 37724 37719 37735 37739
mul0 59
law 37741
subst 37723 0 37719 37740 37742
mp 37720 37721 37743
* 1313 6
= 37745 1
+ 82 69
* 1313 5
+ 37748 1313
= 37749 1
+ 83 69
+ 33685 1313
= 37752 1
+ 59 5
* 17 37754
+ 69 17
* 112 37756
= 37757 1234
= 1 36523
mulS 5 1
law 37760
refl 221
law 37762
subst 37759 221 37754 37761 37763
refl 37755
law 37765
subst 37758 37754 221 37764 37766
= 1 37757
+ 69 1
* 112 37769
+ 33685 1234
= 37770 37771
spec 31351 59 31352
spec 37772 5 37773
subst 37768 37755 37751 37774 37766
subst 37753 37755 37714 37767 37775
= 37749 32779
refl 37747
law 37778
subst 37777 82 83 4391 37779
subst 37750 37751 37714 37776 37780
mulS 69 1
law 37782
subst 37746 37747 37714 37781 37783
intro 37784
gen 37785
mp 37717 37744 37786
gen 37787
gen 37788
mp 87 37712 37789
intro 37790
* 10174 5
= 37792 1
* 1 18
* 5 10174
= 37795 1
+ 15373 64
+ 3473 10394
= 37798 1
+ 70 64
+ 148 10394
+ 148 1
= 37801 37802
spec 66 1 4391
spec 65 5 37804
refl 37800
law 37806
subst 37803 64 59 37805 37807
= 37798 36597
spec 65 17 37804
refl 37797
law 37811
subst 37809 15373 70 37810 37812
subst 37799 37800 77 37808 37813
* 5 113
+ 3473 59
= 37815 37816
spec 73 17 30630
spec 37817 5 37818
subst 37796 37797 77 37814 37819
* 10174 1
* 1 10174
= 37821 37822
spec 66 18 4391
spec 37823 1 37824
subst 37793 37794 77 37820 37825
gen 37826
gen 37827
gen 37828
mp 81 37791 37829
intro 37830
* 17 36722
+ 69 220
= 37832 37833
imp 72 37834
all 37835
* 5 25407
+ 59 37724
= 37837 37838
ind 72
* 17 21414
= 37841 1
+ 59 0
+ 69 0
= 37844 37769
refl 37843
law 37846
subst 37845 0 37724 37739 37847
= 1 37844
add0 59
law 37850
subst 37849 37843 59 37851 37847
subst 8933 37843 37838 37848 37852
= 37841 70
refl 37837
law 37855
subst 37854 25407 1 33025 37856
subst 37842 59 37838 37853 37857
mp 37839 37840 37858
* 112 36736
= 37860 1
* 17 9
* 112 650
= 37863 1
+ 68 17
* 112 18
+ 37866 112
= 37867 1
+ 71 17
+ 1313 148
+ 37870 112
= 37871 1
+ 70 17
+ 69 37873
+ 148 112
+ 1313 37875
+ 1313 1
= 37876 37877
mulS 17 1
law 37879
subst 36443 220 37873 37880 36445
refl 37874
law 37882
subst 37878 37873 220 37881 37883
+ 37870 1
+ 1313 37802
= 37885 37886
+ 10392 5
+ 37888 1
+ 10392 8
= 37889 37890
all 37891
spec 23 69 4391
spec 37892 70 37893
spec 37887 17 37894
subst 37872 37874 37833 37884 37895
= 37867 10177
refl 37865
law 37898
subst 37897 68 71 4391 37899
subst 37868 37869 37833 37896 37900
mulS 17 8
law 37902
subst 37864 37865 37833 37901 37903
= 37860 1234
refl 37832
law 37906
subst 37905 36722 9 36739 37907
subst 37861 37862 37833 37904 37908
intro 37909
gen 37910
mp 37836 37859 37911
gen 37912
gen 37913
mp 75 37831 37914
intro 37915
= 221 34545
imp 65 37917
all 37918
= 37718 48
ind 65
= 37724 1
* 0 5
= 1 37923
refl 48
law 37925
subst 37924 48 0 8934 37926
subst 37922 0 48 37927 37729
mp 37920 37921 37928
= 36523 1
= 37756 1
+ 64 5
= 1 28518
spec 62 1 4391
spec 61 5 37934
refl 34545
law 37936
subst 37933 34545 37932 37935 37937
= 37756 42
refl 37754
law 37940
subst 37939 59 64 4391 37941
subst 37931 37932 34545 37938 37942
subst 37930 37754 34545 37943 37761
intro 37944
gen 37945
mp 37919 37929 37946
gen 37947
mp 67 37916 37948
intro 37949
* 6 193
+ 221 193
= 37951 37952
imp 61 37953
all 37954
+ 37718 0
= 34686 37956
ind 61
= 34690 1
+ 37724 0
= 1 37960
add0 37718
law 37962
refl 37956
law 37964
subst 37961 37956 37718 37963 37965
subst 20047 37718 37956 37966 37732
subst 37959 0 37956 37967 34694
mp 37957 37958 37968
* 168 6
= 37970 1
+ 430 168
= 37972 1
+ 60 6
+ 69 5
+ 37975 168
= 37976 1
+ 60 5
s 37978
+ 37975 17
s 37980
= 37981 1
+ 37754 1
s 37983
+ 37756 5
s 37985
= 37986 1
+ 37754 193
+ 37756 6
= 37989 36955
refl 37988
law 37991
subst 37990 37754 221 37764 37992
= 1 37989
addS 37754 1
law 37995
subst 37994 37988 37984 37996 37992
subst 37987 37988 37952 37993 37997
= 37981 193
+ 37975 1
+ 37769 5
= 38000 38001
+ 1403 1
+ 37877 5
= 38003 38004
all 38005
spec 29 59 4391
spec 38006 1 38007
spec 38002 5 38008
refl 37979
law 38010
subst 37999 37978 37983 38009 38011
subst 37982 37984 37952 37998 38012
addS 60 5
law 38014
subst 37977 37979 37952 38013 38015
= 37972 36959
subst 38017 58 60 4391 34813
subst 37973 37974 37952 38016 38018
mulS 6 1
law 38020
subst 37971 34811 37952 38019 38021
intro 38022
gen 38023
mp 37955 37969 38024
gen 38025
mp 63 37950 38026
intro 38027
* 51 193
= 38029 193
imp 56 38030
all 38031
= 25332 0
ind 56
mp 38033 38034 25415
* 51 6
= 38036 1
+ 55 51
+ 357 51
= 38039 1
+ 55 0
s 38041
+ 357 0
s 38043
= 38044 1
s 55
= 358 193
refl 38046
law 38048
subst 38047 55 1 4391 38049
= 38044 193
add0 55
law 38052
refl 38042
law 38054
subst 38051 38041 55 38053 38055
subst 38045 38046 193 38050 38056
addS 55 0
law 38058
subst 38040 38042 193 38057 38059
mulS 51 1
law 38061
subst 38037 38038 193 38060 38062
intro 38063
gen 38064
mp 38032 38035 38065
mp 57 38028 38066
intro 38067
= 21625 1
+ 37718 1
+ 37724 5
= 38071 1
= 38071 13
refl 38070
law 38074
subst 38073 37718 0 37729 38075
subst 38072 2 1 37700 38076
mulS 1 0
law 38078
subst 38069 38070 1 38077 38079
gen 38080
mp 54 38068 38081
intro 38082
* 0 193
= 38084 0
imp 49 38085
all 38086
* 0 0
= 38088 0
ind 49
mul0 0
law 38091
mp 38089 38090 38092
* 0 6
= 38094 1
+ 48 0
+ 37923 0
= 38097 1
add0 48
law 38099
subst 38098 48 0 4391 38100
mulS 0 1
law 38102
subst 38095 38096 0 38101 38103
intro 38104
gen 38105
mp 38087 38093 38106
mp 50 38083 38107
intro 38108
= 113 25
imp 38110 5411
= 128 8
imp 38112 36456
all 38113
spec 40 17 4391
spec 38114 5 38115
spec 38111 1 38116
= 135 1
= 15303 1
spec 14 5 33018
subst 38119 13 8 38120 4391
subst 38118 42 8 38121 37046
mp 36 38117 38122
intro 38123
gen 38124
gen 38125
gen 38126
mp 47 38109 38127
intro 38128
+ 17 193
= 38130 36722
imp 38131 37
imp 38 38132
all 38133
= 21414 25407
imp 38135 104
ind 38
subst 37680 25407 1 33025 4391
subst 7495 21414 1 38138 36971
intro 38139
mp 38136 38137 38140
= 37007 9
inj 25 8
law 38143
+ 112 6
= 38145 1
subst 38146 36722 9 36739 4391
= 1 38145
addS 17 1
law 38149
refl 38130
law 38151
subst 38148 38130 37007 38150 38152
subst 37009 38130 9 38147 38153
mp 38142 38144 38154
mp 36 4391 38155
intro 38156
intro 38157
gen 38158
mp 38134 38141 38159
gen 38160
gen 38161
mp 41 38129 38162
intro 38163
+ 112 18
= 38165 1
+ 10174 5
= 38167 1
+ 13228 1
+ 13136 1
= 38170 31218
spec 30491 17 30492
spec 38171 1 38172
= 38167 13
spec 13333 5 13334
refl 19
law 38176
subst 38174 18 13228 38175 38177
subst 38168 38169 31 38173 38178
= 1 38167
+ 10174 1
= 38181 31217
spec 13217 5 13218
spec 38182 1 38183
subst 38180 19 20 38184 38177
subst 38166 19 31 38179 38185
gen 38186
gen 38187
gen 38188
mp 35 38164 38189
intro 38190
+ 17 13
+ 135 17
= 1 38193
spec 13217 1 13218
spec 30490 5 38195
refl 26
law 38197
subst 38194 26 38192 38196 38198
= 38165 113
refl 20
law 38201
subst 38200 8 13 13267 38202
subst 38166 38192 26 38199 38203
subst 38168 20 26 38204 38184
gen 38205
gen 38206
gen 38207
mp 30 38191 38208
intro 38209
+ 18 193
+ 17 36722
= 38211 38212
imp 21 38213
all 38214
+ 8 0
+ 5 25407
= 38216 38217
ind 21
+ 18 0
= 38220 1
= 18 25
= 1 21414
refl 25407
law 38224
subst 38223 25407 1 33025 38225
subst 38222 1 25407 38226 7736
add0 8
law 38228
subst 38221 8 38217 38227 38229
mp 38218 38219 38230
+ 10174 6
= 38232 1
s 19
s 38167
= 38235 1
s 20
s 38165
= 38238 1
+ 17 9
+ 112 650
= 38241 113
refl 38240
law 38243
subst 38242 9 36722 36742 38244
= 1 38241
addS 17 8
law 38247
subst 38246 38240 38237 38248 38244
subst 38239 38240 38212 38245 38249
= 38235 193
refl 38234
law 38252
subst 38251 19 20 4391 38253
subst 38236 38237 38212 38250 38254
addS 18 1
law 38256
subst 38233 38234 38212 38255 38257
intro 38258
gen 38259
mp 38215 38231 38260
gen 38261
gen 38262
mp 24 38210 38263
intro 38264
= 36722 32965
imp 14 38266
all 38267
= 25407 2
ind 14
= 1 26003
subst 38271 2 1 37700 26053
subst 37678 1 2 38272 33025
mp 38269 38270 38273
s 13
= 1 32968
spec 11 1 4391
spec 10 5 38277
subst 38276 32965 38275 38278 33037
= 650 193
refl 9
law 38281
subst 38280 8 13 4391 38282
subst 36735 38275 32965 38279 38283
subst 36967 9 32965 38284 36739
intro 38285
gen 38286
mp 38268 38274 38287
gen 38288
mp 16 38265 38289
intro 38290
+ 6 193
s 36722
= 38292 38293
imp 10 38294
all 38295
+ 193 0
= 38297 33022
ind 10
+ 6 0
= 38300 1
subst 36909 1 25407 38226 36931
add0 193
law 38303
subst 38301 193 33022 38302 38304
mp 38298 38299 38305
+ 168 6
= 38307 1
s 7
s 32971
= 38310 1
s 9
s 650
= 38313 193
refl 38312
law 38315
subst 38314 9 36722 36742 38316
= 38310 193
refl 38309
law 38319
subst 38318 7 9 4391 38320
subst 38311 38312 38293 38317 38321
addS 6 1
law 38323
subst 38308 38309 38293 38322 38324
intro 38325
gen 38326
mp 38296 38306 38327
gen 38328
mp 12 38291 38329
intro 38330
+ 0 193
= 38332 193
imp 3 38333
all 38334
= 25406 0
ind 3
mp 38336 38337 21350
+ 0 6
= 38339 1
s 2
s 26003
= 38342 193
refl 38341
law 38344
subst 38343 2 1 4391 38345
addS 0 1
law 38347
subst 38340 38341 193 38346 38348
intro 38349
gen 38350
mp 38335 38338 38351
mp 4 38331 38352"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 12
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 11
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 7
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 2
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 3
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 6
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 6
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 8
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 1
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 5
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 6
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 2
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take Peanis.Theory.pa part14.rest 6
theorem result15 : part15.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part15.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 12 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 7 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 2 result6
    (link Peanis.Theory.pa target part6.rest 3 result7
    (link Peanis.Theory.pa target part7.rest 6 result8
    (link Peanis.Theory.pa target part8.rest 6 result9
    (link Peanis.Theory.pa target part9.rest 8 result10
    (link Peanis.Theory.pa target part10.rest 1 result11
    (link Peanis.Theory.pa target part11.rest 5 result12
    (link Peanis.Theory.pa target part12.rest 6 result13
    (link Peanis.Theory.pa target part13.rest 2 result14
    (link Peanis.Theory.pa target part14.rest 6 result15 bodyOk))))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + n2)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n0) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, ((((((((∀ n11 : Nat, ((((Nat.succ n0) + n11) = n6) → False)) → False) → (n9 = 0)) → ((((∀ n11 : Nat, (((n6 + n11) = n0) → False)) → False) → ((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((((n6 + n11) = n0) → (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = n0) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n12) + n17) = (Nat.succ ((Nat.succ n0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n0) * n16))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = n6) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n13) + n17) = (Nat.succ ((Nat.succ n6) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = n11) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n14) + n17) = (Nat.succ ((Nat.succ n11) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n11) * n16))) + n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n13 * n14) * n9) = n12) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n6) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ (n14 * n1)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n6) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n6) * n12))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n8 = (n9 * n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ (n7 + n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 + n8))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n0) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n1)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n0) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * (Nat.succ n1))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ n1)))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ (n2 + n3)) + n6) = (Nat.succ ((Nat.succ n0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + (n2 + n3))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ (((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + n2)))) ∧ (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n6) + n7) = n0)) → (∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, ((((∃ n11 : Nat, (((Nat.succ n0) + n11) = n6)) → (n9 = 0)) ∧ ((∃ n11 : Nat, ((n6 + n11) = n0)) → (∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, (((n6 + n11) = n0) ∧ ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = n0)) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n12) + n17) = (Nat.succ ((Nat.succ n0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n0) * n16))) + n12)))))))) ∧ ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = n6)) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n13) + n17) = (Nat.succ ((Nat.succ n6) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + n13)))))))) ∧ ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = n11)) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n14) + n17) = (Nat.succ ((Nat.succ n11) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n11) * n16))) + n14)))))))) ∧ (((n13 * n14) * n9) = n12))))))))))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n6)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ (n14 * n1)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 * n1))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n6) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n6) * n12))) + n10)))))))) ∧ (n8 = (n9 * n10)))))) ∧ ((∃ n9 : Nat, (((Nat.succ (n7 + n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 + n8))))))))))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n0)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n1)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n1))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + n3)))))))) → (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n0)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * (Nat.succ n1))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ n1)))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ (n2 + n3)) + n6) = (Nat.succ ((Nat.succ n0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + (n2 + n3))))))))))))))) :=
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
