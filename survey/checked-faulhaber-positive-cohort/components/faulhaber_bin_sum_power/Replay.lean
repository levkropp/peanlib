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
s 26
* 27 4
s 28
= 24 29
imp 30 8
all 31
imp 32 8
* 2 29
+ 34 22
= 12 35
imp 36 8
all 37
imp 38 8
imp 39 8
imp 33 40
imp 41 8
s 4
+ 43 2
v n5
s 45
= 44 46
imp 47 8
all 48
imp 49 8
s 12
+ 51 2
* 23 25
s 53
= 52 54
imp 55 8
all 56
imp 57 8
* 2 54
+ 59 12
= 45 60
imp 61 8
all 62
imp 63 8
imp 64 8
imp 58 65
imp 66 8
v n9
s 68
+ 69 2
= 70 45
imp 71 8
all 72
imp 73 8
= 4 0
imp 74 75
+ 45 2
= 77 68
imp 78 8
all 79
imp 80 8
v n8
+ 82 22
v n12
= 83 84
s 1
+ 86 2
= 87 6
imp 88 8
all 89
imp 90 8
+ 13 1
= 12 92
imp 93 8
all 94
imp 95 8
imp 96 8
imp 91 97
imp 98 8
v n17
= 52 100
imp 101 8
all 102
imp 103 8
* 51 22
s 105
= 44 106
imp 107 8
all 108
imp 109 8
* 2 106
+ 111 4
= 25 112
imp 113 8
all 114
imp 115 8
imp 116 8
imp 110 117
imp 118 8
* 51 4
s 120
+ 121 2
s 51
* 123 22
s 124
= 122 125
imp 126 8
all 127
imp 128 8
* 2 125
+ 130 120
= 25 131
imp 132 8
all 133
imp 134 8
imp 135 8
imp 129 136
imp 137 8
imp 119 138
imp 104 139
all 140
all 141
+ 46 2
v n15
s 144
* 145 4
s 146
= 143 147
imp 148 8
all 149
imp 150 8
* 2 147
+ 152 45
= 12 153
imp 154 8
all 155
imp 156 8
imp 157 8
imp 151 158
imp 159 8
imp 160 8
imp 142 161
imp 162 8
imp 163 8
imp 99 164
imp 165 8
imp 166 8
all 167
imp 168 8
imp 169 8
all 170
imp 171 8
v n13
= 52 173
imp 174 8
all 175
imp 176 8
imp 177 139
all 178
all 179
+ 26 2
v n11
s 182
* 183 4
s 184
= 181 185
imp 186 8
all 187
imp 188 8
* 2 185
+ 190 25
= 12 191
imp 192 8
all 193
imp 194 8
imp 195 8
imp 189 196
imp 197 8
imp 198 8
imp 180 199
imp 200 8
imp 201 8
imp 99 202
imp 203 8
imp 204 8
all 205
imp 206 8
imp 207 8
all 208
imp 209 8
= 52 82
imp 211 8
all 212
imp 213 8
imp 214 139
all 215
all 216
v n6
s 218
* 219 4
s 220
= 24 221
imp 222 8
all 223
imp 224 8
* 2 221
+ 226 22
= 12 227
imp 228 8
all 229
imp 230 8
imp 231 8
imp 225 232
imp 233 8
imp 234 8
imp 217 235
imp 236 8
imp 237 8
imp 99 238
imp 239 8
imp 240 8
all 241
imp 242 8
imp 243 8
all 244
imp 245 8
* 4 2
* 247 45
= 248 12
imp 249 8
imp 246 250
imp 251 8
imp 252 8
imp 210 253
imp 254 8
imp 255 8
imp 172 256
imp 257 8
imp 258 8
imp 85 259
imp 260 8
imp 261 8
all 262
imp 263 8
imp 264 8
all 265
imp 266 8
imp 267 8
all 268
imp 269 8
imp 270 8
all 271
imp 272 8
imp 81 273
imp 274 8
imp 76 275
imp 276 8
= 52 68
imp 278 8
all 279
imp 280 8
v n14
* 4 282
s 283
+ 284 2
= 285 125
imp 286 8
all 287
imp 288 8
+ 130 283
= 25 290
imp 291 8
all 292
imp 293 8
imp 294 8
imp 289 295
imp 296 8
imp 119 297
imp 281 298
all 299
all 300
v n7
s 302
* 303 4
s 304
= 24 305
imp 306 8
all 307
imp 308 8
* 2 305
+ 310 22
= 12 311
imp 312 8
all 313
imp 314 8
imp 315 8
imp 309 316
imp 317 8
imp 318 8
imp 301 319
imp 320 8
imp 321 8
imp 99 322
imp 323 8
imp 324 8
all 325
imp 326 8
imp 327 8
all 328
imp 329 8
= 12 247
imp 331 8
imp 330 332
imp 333 8
imp 334 8
imp 277 335
imp 336 8
imp 337 8
all 338
imp 339 8
imp 340 8
all 341
imp 342 8
+ 12 4
s 344
+ 345 2
s 23
* 347 25
s 348
= 346 349
imp 350 8
all 351
imp 352 8
* 2 349
+ 354 344
= 45 355
imp 356 8
all 357
imp 358 8
imp 359 8
imp 353 360
imp 361 8
imp 362 8
imp 343 363
imp 364 8
imp 365 8
imp 67 366
imp 367 8
imp 368 8
all 369
imp 370 8
imp 371 8
all 372
imp 373 8
imp 50 374
all 375
imp 376 8
imp 42 377
imp 378 8
imp 379 8
imp 21 380
imp 381 8
imp 382 8
all 383
imp 384 8
imp 385 8
all 386
imp 387 8
= 52 218
imp 389 8
all 390
imp 391 8
* 4 303
s 393
+ 394 2
= 395 125
imp 396 8
all 397
imp 398 8
+ 130 393
= 25 400
imp 401 8
all 402
imp 403 8
imp 404 8
imp 399 405
imp 406 8
imp 119 407
imp 392 408
all 409
all 410
* 26 4
s 412
= 24 413
imp 414 8
all 415
imp 416 8
* 2 413
+ 418 22
= 12 419
imp 420 8
all 421
imp 422 8
imp 423 8
imp 417 424
imp 425 8
imp 426 8
imp 411 427
imp 428 8
imp 429 8
imp 99 430
imp 431 8
imp 432 8
all 433
imp 434 8
imp 435 8
all 436
imp 437 8
imp 388 438
all 439
all 440
all 441"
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
s 373
* 4049 5
s 4050
= 372 4051
imp 4052 89
all 4053
imp 4054 89
* 1 4051
+ 4056 112
= 17 4057
imp 4058 89
all 4059
imp 4060 89
imp 4061 89
imp 4055 4062
imp 4063 89
= 7 2754
imp 4065 89
all 4066
imp 4067 89
+ 2881 1
= 4069 240
imp 4070 89
all 4071
imp 4072 89
imp 4073 400
= 402 1870
imp 4075 89
all 4076
imp 4077 89
= 408 903
= 169 455
imp 4080 89
all 4081
imp 4082 89
imp 4083 449
all 4084
all 4085
s 2421
* 4087 5
s 4088
= 453 4089
imp 4090 89
all 4091
imp 4092 89
* 1 4089
+ 4094 240
= 17 4095
imp 4096 89
all 4097
imp 4098 89
imp 4099 89
imp 4093 4100
imp 4101 89
imp 4102 89
imp 4086 4103
imp 4104 89
imp 4105 89
imp 424 4106
imp 4107 89
imp 4108 89
all 4109
imp 4110 89
imp 4111 89
all 4112
imp 4113 89
imp 4114 562
imp 4115 89
imp 4116 89
imp 4079 4117
imp 4118 89
imp 4119 89
all 4120
imp 4121 89
imp 4122 89
all 4123
imp 4124 89
imp 4125 89
all 4126
imp 4127 89
imp 4128 89
all 4129
imp 4130 89
imp 4078 4131
imp 4132 89
imp 4074 4133
imp 4134 89
imp 4135 641
imp 4136 89
imp 4137 89
all 4138
imp 4139 89
imp 4140 89
all 4141
imp 4142 89
imp 4143 668
imp 4144 89
imp 4145 89
imp 336 4146
imp 4147 89
imp 4148 89
all 4149
imp 4150 89
imp 4151 89
all 4152
imp 4153 89
imp 4068 4154
all 4155
imp 4156 89
imp 4064 4157
imp 4158 89
imp 4159 89
imp 371 4160
imp 4161 89
imp 4162 89
all 4163
imp 4164 89
imp 4165 89
all 4166
imp 4167 89
imp 1642 4032
all 4169
all 4170
imp 4171 1695
imp 4172 89
imp 4173 89
imp 424 4174
imp 4175 89
imp 4176 89
all 4177
imp 4178 89
imp 4179 89
all 4180
imp 4181 89
imp 4168 4182
all 4183
imp 4048 4184
all 4185
= 356 240
imp 4187 89
all 4188
imp 4189 89
imp 4190 400
= 402 0
imp 4192 89
all 4193
imp 4194 89
= 408 0
= 453 358
imp 4197 89
all 4198
imp 4199 89
+ 363 240
= 17 4201
imp 4202 89
all 4203
imp 4204 89
imp 4205 89
imp 4200 4206
imp 4207 89
imp 4208 89
imp 1200 4209
imp 4210 89
imp 4211 89
imp 424 4212
imp 4213 89
imp 4214 89
all 4215
imp 4216 89
imp 4217 89
all 4218
imp 4219 89
imp 4220 562
imp 4221 89
imp 4222 89
imp 4196 4223
imp 4224 89
imp 4225 89
all 4226
imp 4227 89
imp 4228 89
all 4229
imp 4230 89
imp 4231 89
all 4232
imp 4233 89
imp 4234 89
all 4235
imp 4236 89
imp 4195 4237
imp 4238 89
imp 4191 4239
imp 4240 89
imp 4241 1152
imp 4242 89
imp 4243 89
all 4244
imp 4245 89
imp 4246 89
all 4247
imp 4248 89
imp 4249 668
imp 4250 89
imp 4251 89
imp 336 4252
imp 4253 89
imp 4254 89
all 4255
imp 4256 89
imp 4257 89
all 4258
imp 4259 89
imp 2353 4260
all 4261
imp 4262 89
imp 2349 4263
imp 4264 89
imp 4265 89
imp 371 4266
imp 4267 89
imp 4268 89
all 4269
imp 4270 89
imp 4271 89
all 4272
imp 4273 89
* 5 526
s 4275
+ 4276 1
= 4277 435
imp 4278 89
all 4279
imp 4280 89
+ 440 4275
= 127 4282
imp 4283 89
all 4284
imp 4285 89
imp 4286 89
imp 4281 4287
imp 4288 89
imp 307 4289
imp 1197 4290
all 4291
all 4292
imp 4293 1680
imp 4294 89
imp 4295 89
imp 424 4296
imp 4297 89
imp 4298 89
all 4299
imp 4300 89
imp 4301 89
all 4302
imp 4303 89
imp 4274 4304
all 4305
ind 4048
imp 1197 4032
all 4308
all 4309
imp 4310 1680
imp 4311 89
imp 4312 89
imp 424 4313
imp 4314 89
imp 4315 89
all 4316
imp 4317 89
imp 4318 89
all 4319
imp 4320 89
= 1 5
imp 4241 641
imp 4323 89
imp 4324 89
all 4325
imp 4326 89
imp 4327 89
all 4328
imp 4329 89
imp 4330 668
imp 4331 89
imp 4332 89
imp 336 4333
imp 4334 89
imp 4335 89
all 4336
imp 4337 89
imp 4338 89
all 4339
imp 4340 89
imp 2353 4341
all 4342
imp 4343 89
imp 2349 4344
imp 4345 89
imp 4346 89
imp 371 4347
imp 4348 89
imp 4349 89
all 4350
imp 4351 89
imp 4352 89
all 4353
imp 4354 89
imp 4355 1692
imp 4274 1692
all 4357
hyp
spec 2370 0 4359
spec 4358 5 4360
spec 4356 1 4361
mp 4274 4362 4359
refl 1
law 4364
subst 4322 1 51 4363 4365
spec 2401 6 4359
subst 4321 51 1 4366 4367
intro 4368
gen 4369
mp 4306 4307 4370
imp 1119 3176
imp 4372 89
imp 4373 89
all 4374
imp 4375 89
imp 4376 89
all 4377
imp 4378 89
imp 4379 668
imp 4380 89
imp 4381 89
imp 336 4382
imp 4383 89
imp 4384 89
all 4385
imp 4386 89
imp 4387 89
all 4388
imp 4389 89
imp 3302 4390
all 4391
imp 4392 89
imp 3460 4393
imp 4394 89
imp 4395 89
imp 371 4396
imp 4397 89
imp 4398 89
all 4399
imp 4400 89
imp 4401 89
all 4402
imp 4403 89
imp 4404 89
all 4405
imp 583 812
imp 4407 89
imp 4408 89
all 4409
imp 4410 89
imp 4411 89
all 4412
imp 4413 89
imp 4414 668
imp 4415 89
imp 4416 89
imp 336 4417
imp 4418 89
imp 4419 89
all 4420
imp 4421 89
imp 4422 89
all 4423
imp 4424 89
imp 3327 4425
all 4426
imp 4427 89
imp 1547 4428
imp 4429 89
imp 4430 89
imp 371 4431
imp 4432 89
imp 4433 89
all 4434
imp 4435 89
imp 4436 89
all 4437
imp 4438 89
imp 4439 89
all 4440
imp 4441 89
imp 3143 641
imp 4443 89
imp 4444 89
all 4445
imp 4446 89
imp 4447 89
all 4448
imp 4449 89
imp 4450 668
imp 4451 89
imp 4452 89
imp 336 4453
imp 4454 89
imp 4455 89
all 4456
imp 4457 89
imp 4458 89
all 4459
imp 4460 89
imp 3327 4461
all 4462
imp 4463 89
imp 1547 4464
imp 4465 89
imp 4466 89
imp 371 4467
imp 4468 89
imp 4469 89
all 4470
imp 4471 89
imp 4472 89
all 4473
imp 4474 89
imp 4475 89
all 4476
imp 4477 89
all 4478
spec 3346 5 4359
spec 4479 17 4480
spec 4442 6 4481
* 5 846
s 4483
+ 4484 1
= 4485 435
imp 4486 89
all 4487
imp 4488 89
+ 440 4483
= 127 4490
imp 4491 89
all 4492
imp 4493 89
imp 4494 89
imp 4489 4495
imp 4496 89
imp 307 4497
imp 3445 4498
all 4499
all 4500
= 239 3285
imp 4502 89
all 4503
imp 4504 89
+ 3290 127
= 17 4506
imp 4507 89
all 4508
imp 4509 89
imp 4510 89
imp 4505 4511
imp 4512 89
imp 4513 89
imp 4501 4514
imp 4515 89
imp 4516 89
imp 424 4517
imp 4518 89
imp 4519 89
all 4520
imp 4521 89
imp 4522 89
all 4523
imp 4524 89
s 3692
* 4526 5
s 4527
= 372 4528
imp 4529 89
all 4530
imp 4531 89
* 1 4528
+ 4533 112
= 17 4534
imp 4535 89
all 4536
imp 4537 89
imp 4538 89
imp 4532 4539
imp 4540 89
s 609
= 7 4542
imp 4543 89
all 4544
imp 4545 89
imp 4546 4425
all 4547
imp 4548 89
imp 4541 4549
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
imp 4560 89
all 4561
* 5 454
s 4563
+ 4564 1
= 4565 435
imp 4566 89
all 4567
imp 4568 89
+ 440 4563
= 127 4570
imp 4571 89
all 4572
imp 4573 89
imp 4574 89
imp 4569 4575
imp 4576 89
imp 307 4577
imp 588 4578
all 4579
all 4580
imp 4581 625
imp 4582 89
imp 4583 89
imp 424 4584
imp 4585 89
imp 4586 89
all 4587
imp 4588 89
imp 4589 89
all 4590
imp 4591 89
imp 4592 638
imp 4593 89
imp 4594 89
imp 3143 4595
imp 4596 89
imp 4597 89
all 4598
imp 4599 89
imp 4600 89
all 4601
imp 4602 89
imp 4603 668
imp 4604 89
imp 4605 89
imp 336 4606
imp 4607 89
imp 4608 89
all 4609
imp 4610 89
imp 4611 89
all 4612
imp 4613 89
imp 3327 4614
all 4615
imp 4616 89
imp 1547 4617
imp 4618 89
imp 4619 89
imp 371 4620
imp 4621 89
imp 4622 89
all 4623
imp 4624 89
imp 4625 89
all 4626
imp 4627 89
imp 4628 89
all 4629
imp 4630 89
imp 779 641
imp 4632 89
imp 4633 89
all 4634
imp 4635 89
imp 4636 89
all 4637
imp 4638 89
imp 4639 668
imp 4640 89
imp 4641 89
imp 336 4642
imp 4643 89
imp 4644 89
all 4645
imp 4646 89
imp 4647 89
all 4648
imp 4649 89
imp 3327 4650
all 4651
imp 4652 89
imp 1547 4653
imp 4654 89
imp 4655 89
imp 371 4656
imp 4657 89
imp 4658 89
all 4659
imp 4660 89
imp 4661 89
all 4662
imp 4663 89
imp 4664 89
all 4665
imp 4666 89
all 4667
spec 3346 17 4359
spec 4668 112 4669
spec 4631 433 4670
= 169 846
imp 4672 89
all 4673
imp 4674 89
* 5 1870
s 4676
+ 4677 1
= 4678 435
imp 4679 89
all 4680
imp 4681 89
+ 440 4676
= 127 4683
imp 4684 89
all 4685
imp 4686 89
imp 4687 89
imp 4682 4688
imp 4689 89
imp 307 4690
imp 4675 4691
all 4692
all 4693
imp 3707 89
imp 4694 4695
imp 4696 89
imp 4697 89
imp 424 4698
imp 4699 89
imp 4700 89
all 4701
imp 4702 89
imp 4703 89
all 4704
imp 4705 89
= 239 3597
imp 4707 89
all 4708
imp 4709 89
+ 3602 127
= 17 4711
imp 4712 89
all 4713
imp 4714 89
imp 4715 89
imp 4710 4716
imp 4717 89
= 7 1870
imp 4719 89
all 4720
imp 4721 89
* 5 1063
s 4723
+ 4724 1
= 4725 435
imp 4726 89
all 4727
imp 4728 89
+ 440 4723
= 127 4730
imp 4731 89
all 4732
imp 4733 89
imp 4734 89
imp 4729 4735
imp 4736 89
imp 307 4737
imp 588 4738
all 4739
all 4740
imp 4741 625
imp 4742 89
imp 4743 89
imp 424 4744
imp 4745 89
imp 4746 89
all 4747
imp 4748 89
imp 4749 89
all 4750
imp 4751 89
imp 4752 638
imp 4753 89
imp 4754 89
imp 779 4755
imp 4756 89
imp 4757 89
all 4758
imp 4759 89
imp 4760 89
all 4761
imp 4762 89
imp 4763 668
imp 4764 89
imp 4765 89
imp 336 4766
imp 4767 89
imp 4768 89
all 4769
imp 4770 89
imp 4771 89
all 4772
imp 4773 89
imp 4722 4774
all 4775
imp 4776 89
imp 4718 4777
imp 4778 89
imp 4779 89
imp 371 4780
imp 4781 89
imp 4782 89
all 4783
imp 4784 89
imp 4785 89
all 4786
imp 4787 89
= 847 846
imp 4789 89
all 4790
imp 4791 89
imp 4792 400
= 847 407
imp 4794 89
all 4795
imp 4796 89
+ 394 112
= 4798 393
= 239 3504
imp 4800 89
all 4801
imp 4802 89
+ 3509 127
= 17 4804
imp 4805 89
all 4806
imp 4807 89
imp 4808 89
imp 4803 4809
imp 4810 89
imp 4811 89
imp 3501 4812
imp 4813 89
imp 4814 89
imp 424 4815
imp 4816 89
imp 4817 89
all 4818
imp 4819 89
imp 4820 89
all 4821
imp 4822 89
imp 4823 559
imp 4824 89
imp 4825 89
imp 894 4826
imp 4827 89
imp 4828 89
imp 4799 4829
imp 4830 89
imp 4831 89
all 4832
imp 4833 89
imp 4834 89
all 4835
imp 4836 89
imp 4837 89
all 4838
imp 4839 89
imp 4840 89
all 4841
imp 4842 89
imp 4797 4843
imp 4844 89
imp 4793 4845
imp 4846 89
imp 2698 1135
all 4848
all 4849
= 372 2704
imp 4851 89
all 4852
imp 4853 89
+ 2709 112
= 17 4855
imp 4856 89
all 4857
imp 4858 89
imp 4859 89
imp 4854 4860
imp 4861 89
imp 4862 89
imp 4850 4863
imp 4864 89
imp 4865 89
imp 424 4866
imp 4867 89
imp 4868 89
all 4869
imp 4870 89
imp 4871 89
all 4872
imp 4873 89
imp 4874 638
imp 4875 89
imp 4876 89
imp 4847 4877
imp 4878 89
imp 4879 89
all 4880
imp 4881 89
imp 4882 89
all 4883
imp 4884 89
imp 4885 1018
imp 4886 89
imp 4887 89
imp 4788 4888
imp 4889 89
imp 4890 89
all 4891
imp 4892 89
imp 4893 89
all 4894
s 4542
* 4896 5
s 4897
= 372 4898
imp 4899 89
all 4900
imp 4901 89
* 1 4898
+ 4903 112
= 17 4904
imp 4905 89
all 4906
imp 4907 89
imp 4908 89
imp 4902 4909
imp 4910 89
= 7 3481
imp 4912 89
all 4913
imp 4914 89
imp 4915 4614
all 4916
imp 4917 89
imp 4911 4918
imp 4919 89
imp 4920 89
imp 371 4921
imp 4922 89
imp 4923 89
all 4924
imp 4925 89
imp 4926 89
all 4927
imp 4928 89
= 7 1051
imp 4930 89
all 4931
imp 4932 89
+ 867 1
= 4934 240
imp 4935 89
all 4936
imp 4937 89
imp 4938 400
= 402 409
imp 4940 89
all 4941
imp 4942 89
= 408 454
v n22
= 169 4945
imp 4946 89
all 4947
imp 4948 89
imp 4949 449
all 4950
all 4951
s 3087
* 4953 5
s 4954
= 453 4955
imp 4956 89
all 4957
imp 4958 89
* 1 4955
+ 4960 240
= 17 4961
imp 4962 89
all 4963
imp 4964 89
imp 4965 89
imp 4959 4966
imp 4967 89
imp 4968 89
imp 4952 4969
imp 4970 89
imp 4971 89
imp 424 4972
imp 4973 89
imp 4974 89
all 4975
imp 4976 89
imp 4977 89
all 4978
imp 4979 89
imp 4980 562
imp 4981 89
imp 4982 89
imp 4944 4983
imp 4984 89
imp 4985 89
all 4986
imp 4987 89
imp 4988 89
all 4989
imp 4990 89
imp 4991 89
all 4992
imp 4993 89
imp 4994 89
all 4995
imp 4996 89
imp 4943 4997
imp 4998 89
imp 4939 4999
imp 5000 89
* 5 425
s 5002
+ 5003 1
= 5004 435
imp 5005 89
all 5006
imp 5007 89
+ 440 5002
= 127 5009
imp 5010 89
all 5011
imp 5012 89
imp 5013 89
imp 5008 5014
imp 5015 89
imp 307 5016
imp 588 5017
all 5018
all 5019
imp 5020 625
imp 5021 89
imp 5022 89
imp 424 5023
imp 5024 89
imp 5025 89
all 5026
imp 5027 89
imp 5028 89
all 5029
imp 5030 89
imp 5031 638
imp 5032 89
imp 5033 89
imp 5001 5034
imp 5035 89
imp 5036 89
all 5037
imp 5038 89
imp 5039 89
all 5040
imp 5041 89
imp 5042 668
imp 5043 89
imp 5044 89
imp 336 5045
imp 5046 89
imp 5047 89
all 5048
imp 5049 89
imp 5050 89
all 5051
imp 5052 89
imp 4933 5053
all 5054
imp 5055 89
imp 2896 5056
imp 5057 89
imp 5058 89
imp 371 5059
imp 5060 89
imp 5061 89
all 5062
imp 5063 89
imp 5064 89
all 5065
imp 5066 89
= 2403 1870
imp 5068 89
all 5069
imp 5070 89
imp 5071 400
= 2403 584
imp 5073 89
all 5074
imp 5075 89
+ 903 112
= 5077 902
= 239 4089
imp 5079 89
all 5080
imp 5081 89
+ 4094 127
= 17 5083
imp 5084 89
all 5085
imp 5086 89
imp 5087 89
imp 5082 5088
imp 5089 89
imp 5090 89
imp 4086 5091
imp 5092 89
imp 5093 89
imp 424 5094
imp 5095 89
imp 5096 89
all 5097
imp 5098 89
imp 5099 89
all 5100
imp 5101 89
imp 5102 559
imp 5103 89
imp 5104 89
imp 2448 5105
imp 5106 89
imp 5107 89
imp 5078 5108
imp 5109 89
imp 5110 89
all 5111
imp 5112 89
imp 5113 89
all 5114
imp 5115 89
imp 5116 89
all 5117
imp 5118 89
imp 5119 89
all 5120
imp 5121 89
imp 5076 5122
imp 5123 89
imp 5072 5124
imp 5125 89
imp 2765 604
all 5127
all 5128
= 372 2771
imp 5130 89
all 5131
imp 5132 89
+ 2776 112
= 17 5134
imp 5135 89
all 5136
imp 5137 89
imp 5138 89
imp 5133 5139
imp 5140 89
imp 5141 89
imp 5129 5142
imp 5143 89
imp 5144 89
imp 424 5145
imp 5146 89
imp 5147 89
all 5148
imp 5149 89
imp 5150 89
all 5151
imp 5152 89
imp 5153 638
imp 5154 89
imp 5155 89
imp 5126 5156
imp 5157 89
imp 5158 89
all 5159
imp 5160 89
imp 5161 89
all 5162
imp 5163 89
imp 5164 1018
imp 5165 89
imp 5166 89
imp 5067 5167
imp 5168 89
imp 5169 89
all 5170
imp 5171 89
imp 5172 89
all 5173
imp 5174 89
imp 4929 5175
imp 392 4774
all 5177
imp 5178 89
imp 388 5179
imp 5180 89
imp 5181 89
imp 371 5182
imp 5183 89
imp 5184 89
all 5185
imp 5186 89
imp 5187 89
all 5188
imp 5189 89
+ 2421 1
= 5191 240
imp 5192 89
all 5193
imp 5194 89
imp 5195 400
= 402 1796
imp 5197 89
all 5198
imp 5199 89
= 408 1063
v n23
= 169 5202
imp 5203 89
all 5204
imp 5205 89
imp 5206 449
all 5207
all 5208
* 3724 5
s 5210
= 453 5211
imp 5212 89
all 5213
imp 5214 89
* 1 5211
+ 5216 240
= 17 5217
imp 5218 89
all 5219
imp 5220 89
imp 5221 89
imp 5215 5222
imp 5223 89
imp 5224 89
imp 5209 5225
imp 5226 89
imp 5227 89
imp 424 5228
imp 5229 89
imp 5230 89
all 5231
imp 5232 89
imp 5233 89
all 5234
imp 5235 89
imp 5236 562
imp 5237 89
imp 5238 89
imp 5201 5239
imp 5240 89
imp 5241 89
all 5242
imp 5243 89
imp 5244 89
all 5245
imp 5246 89
imp 5247 89
all 5248
imp 5249 89
imp 5250 89
all 5251
imp 5252 89
imp 5200 5253
imp 5254 89
imp 5196 5255
imp 5256 89
* 5 3087
s 5258
+ 5259 1
= 5260 435
imp 5261 89
all 5262
imp 5263 89
+ 440 5258
= 127 5265
imp 5266 89
all 5267
imp 5268 89
imp 5269 89
imp 5264 5270
imp 5271 89
imp 307 5272
imp 588 5273
all 5274
all 5275
imp 5276 625
imp 5277 89
imp 5278 89
imp 424 5279
imp 5280 89
imp 5281 89
all 5282
imp 5283 89
imp 5284 89
all 5285
imp 5286 89
imp 5287 638
imp 5288 89
imp 5289 89
imp 5257 5290
imp 5291 89
imp 5292 89
all 5293
imp 5294 89
imp 5295 89
all 5296
imp 5297 89
imp 5298 668
imp 5299 89
imp 5300 89
imp 336 5301
imp 5302 89
imp 5303 89
all 5304
imp 5305 89
imp 5306 89
all 5307
imp 5308 89
imp 709 5309
all 5310
imp 5311 89
imp 705 5312
imp 5313 89
imp 5314 89
imp 371 5315
imp 5316 89
imp 5317 89
all 5318
imp 5319 89
imp 5320 89
all 5321
imp 5322 89
= 1052 525
imp 5324 89
all 5325
imp 5326 89
imp 5327 400
= 853 955
imp 5329 89
all 5330
imp 5331 89
= 858 483
imp 1098 933
imp 5334 89
imp 5335 89
imp 5333 5336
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
imp 5347 89
all 5348
imp 5349 89
imp 5332 5350
imp 5351 89
imp 5328 5352
imp 5353 89
imp 959 3159
all 5355
all 5356
imp 5357 994
imp 5358 89
imp 5359 89
imp 424 5360
imp 5361 89
imp 5362 89
all 5363
imp 5364 89
imp 5365 89
all 5366
imp 5367 89
imp 5368 638
imp 5369 89
imp 5370 89
imp 5354 5371
imp 5372 89
imp 5373 89
all 5374
imp 5375 89
imp 5376 89
all 5377
imp 5378 89
imp 5379 1018
imp 5380 89
imp 5381 89
imp 5323 5382
imp 5383 89
imp 5384 89
all 5385
imp 5386 89
imp 5387 89
all 5388
imp 5389 89
imp 5190 5390
all 5391
imp 5001 641
imp 5393 89
imp 5394 89
all 5395
imp 5396 89
imp 5397 89
all 5398
imp 5399 89
imp 5400 668
imp 5401 89
imp 5402 89
imp 336 5403
imp 5404 89
imp 5405 89
all 5406
imp 5407 89
imp 5408 89
all 5409
imp 5410 89
imp 392 5411
all 5412
imp 5413 89
imp 388 5414
imp 5415 89
imp 5416 89
imp 371 5417
imp 5418 89
imp 5419 89
all 5420
imp 5421 89
imp 5422 89
all 5423
imp 5424 89
+ 1071 1
= 5426 240
imp 5427 89
all 5428
imp 5429 89
imp 5430 400
= 402 721
imp 5432 89
all 5433
imp 5434 89
= 408 425
v n24
= 169 5437
imp 5438 89
all 5439
imp 5440 89
imp 5441 449
all 5442
all 5443
s 4945
* 5445 5
s 5446
= 453 5447
imp 5448 89
all 5449
imp 5450 89
* 1 5447
+ 5452 240
= 17 5453
imp 5454 89
all 5455
imp 5456 89
imp 5457 89
imp 5451 5458
imp 5459 89
imp 5460 89
imp 5444 5461
imp 5462 89
imp 5463 89
imp 424 5464
imp 5465 89
imp 5466 89
all 5467
imp 5468 89
imp 5469 89
all 5470
imp 5471 89
imp 5472 562
imp 5473 89
imp 5474 89
imp 5436 5475
imp 5476 89
imp 5477 89
all 5478
imp 5479 89
imp 5480 89
all 5481
imp 5482 89
imp 5483 89
all 5484
imp 5485 89
imp 5486 89
all 5487
imp 5488 89
imp 5435 5489
imp 5490 89
imp 5431 5491
imp 5492 89
imp 5493 812
imp 5494 89
imp 5495 89
all 5496
imp 5497 89
imp 5498 89
all 5499
imp 5500 89
imp 5501 668
imp 5502 89
imp 5503 89
imp 336 5504
imp 5505 89
imp 5506 89
all 5507
imp 5508 89
imp 5509 89
all 5510
imp 5511 89
imp 709 5512
all 5513
imp 5514 89
imp 705 5515
imp 5516 89
imp 5517 89
imp 371 5518
imp 5519 89
imp 5520 89
all 5521
imp 5522 89
imp 5523 89
all 5524
imp 5525 89
= 395 525
imp 5527 89
all 5528
imp 5529 89
imp 5530 400
= 853 393
imp 5532 89
all 5533
imp 5534 89
= 858 409
imp 482 933
imp 5537 89
imp 5538 89
imp 5536 5539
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
imp 5535 5553
imp 5554 89
imp 5531 5555
imp 5556 89
imp 5557 1008
imp 5558 89
imp 5559 89
all 5560
imp 5561 89
imp 5562 89
all 5563
imp 5564 89
imp 5565 1018
imp 5566 89
imp 5567 89
imp 5526 5568
imp 5569 89
imp 5570 89
all 5571
imp 5572 89
imp 5573 89
all 5574
imp 5575 89
imp 5425 5576
all 5577
all 5578
spec 1033 112 4359
spec 5579 127 5580
spec 5392 261 5581
spec 5176 1 5582
mp 4560 5583 4359
= 169 1870
imp 5585 89
all 5586
imp 5587 89
* 5 1051
s 5589
+ 5590 1
= 5591 435
imp 5592 89
all 5593
imp 5594 89
+ 440 5589
= 127 5596
imp 5597 89
all 5598
imp 5599 89
imp 5600 89
imp 5595 5601
imp 5602 89
imp 307 5603
imp 5588 5604
all 5605
all 5606
* 4542 5
s 5608
= 3488 5609
imp 5610 89
all 5611
imp 5612 89
* 1 5609
+ 5614 525
= 17 5615
imp 5616 89
all 5617
imp 5618 89
imp 5619 89
imp 5613 5620
imp 5621 89
imp 5622 89
imp 5607 5623
imp 5624 89
imp 5625 89
imp 424 5626
imp 5627 89
imp 5628 89
all 5629
imp 5630 89
imp 5631 89
all 5632
imp 5633 89
* 5 394
s 5635
+ 5636 1
= 5637 435
imp 5638 89
all 5639
imp 5640 89
+ 440 5635
= 127 5642
imp 5643 89
all 5644
imp 5645 89
imp 5646 89
imp 5641 5647
imp 5648 89
imp 307 5649
imp 3592 5650
all 5651
all 5652
= 1784 3597
imp 5654 89
all 5655
imp 5656 89
+ 3602 608
= 17 5658
imp 5659 89
all 5660
imp 5661 89
imp 5662 89
imp 5657 5663
imp 5664 89
imp 5665 89
imp 5653 5666
imp 5667 89
imp 5668 89
imp 424 5669
imp 5670 89
imp 5671 89
all 5672
imp 5673 89
imp 5674 89
all 5675
imp 5676 89
* 5 903
s 5678
+ 5679 1
= 5680 435
imp 5681 89
all 5682
imp 5683 89
+ 440 5678
= 127 5685
imp 5686 89
all 5687
imp 5688 89
imp 5689 89
imp 5684 5690
imp 5691 89
imp 307 5692
imp 2877 5693
all 5694
all 5695
= 372 2883
imp 5697 89
all 5698
imp 5699 89
+ 2888 112
= 17 5701
imp 5702 89
all 5703
imp 5704 89
imp 5705 89
imp 5700 5706
imp 5707 89
imp 5708 89
imp 5696 5709
imp 5710 89
imp 5711 89
imp 424 5712
imp 5713 89
imp 5714 89
all 5715
imp 5716 89
imp 5717 89
all 5718
imp 5719 89
* 112 526
= 1 240
= 240 1
* 525 112
+ 17 5724
* 608 127
+ 112 5726
= 5727 1
+ 112 5724
+ 127 5726
= 5730 1
* 112 525
+ 112 5732
* 127 609
= 1 5734
= 5734 1
+ 51 525
* 112 5737
+ 51 608
* 127 5739
= 5740 1
* 112 51
+ 5742 5732
* 127 51
* 127 608
+ 5744 5745
+ 1 5745
= 5746 5747
spec 53 112 4359
refl 5743
law 5750
subst 5748 5742 112 5749 5751
* 127 356
+ 5744 3680
= 5753 5754
* 240 8
* 240 5
* 240 1
+ 5757 5758
= 5756 5759
all 5760
spec 74 112 4359
spec 5761 51 5762
spec 5755 525 5763
subst 5741 5743 5733 5752 5764
= 5734 3680
= 609 1
+ 525 51
+ 608 1
+ 1 608
= 5769 5770
spec 15 525 4359
spec 5771 51 5772
+ 608 51
= 1 5774
= 5774 1
+ 525 0
s 5777
+ 608 0
s 5779
= 5780 193
add0 525
law 5782
refl 5778
law 5784
subst 5781 5777 525 5783 5785
addS 525 0
law 5787
subst 5776 5778 526 5786 5788
refl 5768
law 5790
subst 5775 5768 526 5789 5791
subst 5767 5768 5737 5773 5792
refl 5721
law 5794
subst 5766 526 5737 5793 5795
subst 5736 5738 5733 5765 5796
subst 5735 5721 5733 5797 5795
= 5730 128
* 608 1
* 1 608
= 5800 5801
spec 66 525 4359
spec 5802 112 5803
refl 5729
law 5805
subst 5799 5724 5732 5804 5806
subst 5731 5733 5721 5798 5807
+ 1 5726
= 5727 5809
= 112 1
= 18 1
+ 127 5
= 5813 1
+ 112 0
add0 112
law 5816
= 5813 128
= 3488 526
imp 5819 89
all 5820
imp 5821 89
= 1784 609
imp 5823 89
all 5824
imp 5825 89
imp 5164 191
imp 5826 5827
= 847 17
imp 5829 89
all 5830
imp 5831 89
= 1052 127
imp 5833 89
all 5834
imp 5835 89
imp 5836 400
= 128 955
imp 5838 89
all 5839
imp 5840 89
= 2634 483
imp 1098 2662
imp 5843 89
imp 5844 89
imp 5842 5845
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
imp 5856 89
all 5857
imp 5858 89
imp 5841 5859
imp 5860 89
imp 5837 5861
imp 5862 89
imp 521 3159
all 5864
all 5865
imp 5866 542
imp 5867 89
imp 5868 89
imp 424 5869
imp 5870 89
imp 5871 89
all 5872
imp 5873 89
imp 5874 89
all 5875
imp 5876 89
imp 5877 638
imp 5878 89
imp 5879 89
imp 5863 5880
imp 5881 89
imp 5882 89
all 5883
imp 5884 89
imp 5885 89
all 5886
imp 5887 89
imp 5888 191
imp 5832 5889
all 5890
= 2403 17
imp 5892 89
all 5893
imp 5894 89
= 395 127
imp 5896 89
all 5897
imp 5898 89
imp 5899 400
= 128 393
imp 5901 89
all 5902
imp 5903 89
= 2634 409
imp 482 2662
imp 5906 89
imp 5907 89
imp 5905 5908
imp 5909 89
imp 5910 89
all 5911
imp 5912 89
imp 5913 89
all 5914
imp 5915 89
imp 5916 89
all 5917
imp 5918 89
imp 5919 89
all 5920
imp 5921 89
imp 5904 5922
imp 5923 89
imp 5900 5924
imp 5925 89
imp 5926 3969
imp 5927 89
imp 5928 89
all 5929
imp 5930 89
imp 5931 89
all 5932
imp 5933 89
imp 5934 191
imp 5895 5935
all 5936
all 5937
spec 3982 240 4359
spec 5938 525 5939
spec 5891 241 5940
spec 5828 1 5941
spec 92 241 4359
mp 5822 5942 5943
mp 4885 5944 4359
refl 113
law 5946
subst 5818 1 0 5945 5947
subst 5814 5815 112 5817 5948
= 18 13
= 3488 3597
imp 5951 89
all 5952
imp 5953 89
+ 3602 525
= 17 5955
imp 5956 89
all 5957
imp 5958 89
imp 5959 89
imp 5954 5960
imp 5961 89
imp 5962 4777
imp 5963 89
imp 5964 89
imp 371 5965
imp 5966 89
imp 5967 89
all 5968
imp 5969 89
imp 5970 89
all 5971
imp 5972 89
= 453 2883
imp 5974 89
all 5975
imp 5976 89
+ 2888 240
= 17 5978
imp 5979 89
all 5980
imp 5981 89
imp 5982 89
imp 5977 5983
imp 5984 89
imp 5985 5056
imp 5986 89
imp 5987 89
imp 371 5988
imp 5989 89
imp 5990 89
all 5991
imp 5992 89
imp 5993 89
all 5994
imp 5995 89
imp 5708 5056
imp 5997 89
imp 5998 89
imp 371 5999
imp 6000 89
imp 6001 89
all 6002
imp 6003 89
imp 6004 89
all 6005
imp 6006 89
= 17 1
imp 6007 6008
imp 5996 6009
= 7 394
imp 6011 89
all 6012
imp 6013 89
imp 6014 5309
all 6015
imp 6016 89
imp 2717 6017
imp 6018 89
imp 6019 89
imp 371 6020
imp 6021 89
imp 6022 89
all 6023
imp 6024 89
imp 6025 89
all 6026
imp 6027 89
imp 4862 6017
imp 6029 89
imp 6030 89
imp 371 6031
imp 6032 89
imp 6033 89
all 6034
imp 6035 89
imp 6036 89
all 6037
imp 6038 89
imp 6039 104
imp 6028 6040
all 6041
* 5 723
s 6043
+ 6044 1
= 6045 435
imp 6046 89
all 6047
imp 6048 89
+ 440 6043
= 127 6050
imp 6051 89
all 6052
imp 6053 89
imp 6054 89
imp 6049 6055
imp 6056 89
imp 307 6057
imp 588 6058
all 6059
all 6060
imp 6061 625
imp 6062 89
imp 6063 89
imp 424 6064
imp 6065 89
imp 6066 89
all 6067
imp 6068 89
imp 6069 89
all 6070
imp 6071 89
imp 6072 638
imp 6073 89
imp 6074 89
imp 5493 6075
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
imp 3075 6094
all 6095
imp 6096 89
imp 1766 6097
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
imp 1728 6097
imp 6109 89
imp 6110 89
imp 371 6111
imp 6112 89
imp 6113 89
all 6114
imp 6115 89
imp 6116 89
all 6117
imp 6118 89
imp 6119 104
imp 6108 6120
all 6121
all 6122
+ 455 1
= 6124 240
imp 6125 89
all 6126
imp 6127 89
imp 6128 400
= 402 454
imp 6130 89
all 6131
imp 6132 89
= 408 3087
v n25
= 169 6135
imp 6136 89
all 6137
imp 6138 89
imp 6139 449
all 6140
all 6141
s 5202
* 6143 5
s 6144
= 453 6145
imp 6146 89
all 6147
imp 6148 89
* 1 6145
+ 6150 240
= 17 6151
imp 6152 89
all 6153
imp 6154 89
imp 6155 89
imp 6149 6156
imp 6157 89
imp 6158 89
imp 6142 6159
imp 6160 89
imp 6161 89
imp 424 6162
imp 6163 89
imp 6164 89
all 6165
imp 6166 89
imp 6167 89
all 6168
imp 6169 89
imp 6170 562
imp 6171 89
imp 6172 89
imp 6134 6173
imp 6174 89
imp 6175 89
all 6176
imp 6177 89
imp 6178 89
all 6179
imp 6180 89
imp 6181 89
all 6182
imp 6183 89
imp 6184 89
all 6185
imp 6186 89
imp 6133 6187
imp 6188 89
imp 6129 6189
imp 6190 89
imp 6191 3176
imp 6192 89
imp 6193 89
all 6194
imp 6195 89
imp 6196 89
all 6197
imp 6198 89
imp 6199 668
imp 6200 89
imp 6201 89
imp 336 6202
imp 6203 89
imp 6204 89
all 6205
imp 6206 89
imp 6207 89
all 6208
imp 6209 89
imp 3075 6210
all 6211
imp 6212 89
imp 1766 6213
imp 6214 89
imp 6215 89
imp 371 6216
imp 6217 89
imp 6218 89
all 6219
imp 6220 89
imp 6221 89
all 6222
imp 6223 89
imp 1728 6213
imp 6225 89
imp 6226 89
imp 371 6227
imp 6228 89
imp 6229 89
all 6230
imp 6231 89
imp 6232 89
all 6233
imp 6234 89
imp 6235 104
imp 6224 6236
all 6237
all 6238
all 6239
spec 3876 240 4359
spec 6240 525 6241
spec 6123 241 6242
spec 6042 5 6243
spec 6010 112 6244
mp 4788 6245 4359
mp 5973 6246 4359
refl 8
law 6248
subst 5950 5 112 6247 6249
subst 5812 113 112 5949 6250
subst 5811 8 112 6251 4359
refl 5725
law 6253
subst 5810 17 112 6252 6254
subst 5728 5729 5721 5808 6255
s 3481
* 6257 5
s 6258
= 453 6259
imp 6260 89
all 6261
imp 6262 89
* 1 6259
+ 6264 240
= 17 6265
imp 6266 89
all 6267
imp 6268 89
imp 6269 89
imp 6263 6270
imp 6271 89
= 7 2881
imp 6273 89
all 6274
imp 6275 89
imp 6276 4774
all 6277
imp 6278 89
imp 6272 6279
imp 6280 89
imp 6281 89
imp 371 6282
imp 6283 89
imp 6284 89
all 6285
imp 6286 89
imp 6287 89
all 6288
imp 6289 89
= 1784 6259
imp 6291 89
all 6292
imp 6293 89
+ 6264 608
= 17 6295
imp 6296 89
all 6297
imp 6298 89
imp 6299 89
imp 6294 6300
imp 6301 89
imp 3780 4755
imp 6303 89
imp 6304 89
all 6305
imp 6306 89
imp 6307 89
all 6308
imp 6309 89
imp 6310 668
imp 6311 89
imp 6312 89
imp 336 6313
imp 6314 89
imp 6315 89
all 6316
imp 6317 89
imp 6318 89
all 6319
imp 6320 89
imp 6276 6321
all 6322
imp 6323 89
imp 6302 6324
imp 6325 89
imp 6326 89
imp 371 6327
imp 6328 89
imp 6329 89
all 6330
imp 6331 89
imp 6332 89
all 6333
imp 6334 89
s 2881
* 6336 5
s 6337
= 847 6338
imp 6339 89
all 6340
imp 6341 89
* 1 6338
+ 6343 407
= 17 6344
imp 6345 89
all 6346
imp 6347 89
imp 6348 89
imp 6342 6349
imp 6350 89
= 7 2702
imp 6352 89
all 6353
imp 6354 89
+ 3502 1
= 6356 240
imp 6357 89
all 6358
imp 6359 89
imp 6360 400
= 402 867
imp 6362 89
all 6363
imp 6364 89
= 408 455
= 169 5445
imp 6367 89
all 6368
imp 6369 89
imp 6370 449
all 6371
all 6372
s 4953
* 6374 5
s 6375
= 453 6376
imp 6377 89
all 6378
imp 6379 89
* 1 6376
+ 6381 240
= 17 6382
imp 6383 89
all 6384
imp 6385 89
imp 6386 89
imp 6380 6387
imp 6388 89
imp 6389 89
imp 6373 6390
imp 6391 89
imp 6392 89
imp 424 6393
imp 6394 89
imp 6395 89
all 6396
imp 6397 89
imp 6398 89
all 6399
imp 6400 89
imp 6401 562
imp 6402 89
imp 6403 89
imp 6366 6404
imp 6405 89
imp 6406 89
all 6407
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
imp 6365 6418
imp 6419 89
imp 6361 6420
imp 6421 89
imp 6422 5034
imp 6423 89
imp 6424 89
all 6425
imp 6426 89
imp 6427 89
all 6428
imp 6429 89
imp 6430 668
imp 6431 89
imp 6432 89
imp 336 6433
imp 6434 89
imp 6435 89
all 6436
imp 6437 89
imp 6438 89
all 6439
imp 6440 89
imp 6355 6441
all 6442
imp 6443 89
imp 6351 6444
imp 6445 89
imp 6446 89
imp 371 6447
imp 6448 89
imp 6449 89
all 6450
imp 6451 89
imp 6452 89
all 6453
imp 6454 89
= 3488 6338
imp 6456 89
all 6457
imp 6458 89
+ 6343 525
= 17 6460
imp 6461 89
all 6462
imp 6463 89
imp 6464 89
imp 6459 6465
imp 6466 89
imp 6355 5053
all 6468
imp 6469 89
imp 6467 6470
imp 6471 89
imp 6472 89
imp 371 6473
imp 6474 89
imp 6475 89
all 6476
imp 6477 89
imp 6478 89
all 6479
imp 6480 89
+ 112 5800
= 240 6482
imp 6007 6483
imp 6481 6484
imp 6455 6485
s 2702
* 6487 5
s 6488
= 2403 6489
imp 6490 89
all 6491
imp 6492 89
* 1 6489
+ 6494 584
= 17 6495
imp 6496 89
all 6497
imp 6498 89
imp 6499 89
imp 6493 6500
imp 6501 89
= 7 2769
imp 6503 89
all 6504
imp 6505 89
+ 4087 1
= 6507 240
imp 6508 89
all 6509
imp 6510 89
imp 6511 400
= 402 2421
imp 6513 89
all 6514
imp 6515 89
= 408 3095
= 169 6143
imp 6518 89
all 6519
imp 6520 89
imp 6521 449
all 6522
all 6523
s 3724
* 6525 5
s 6526
= 453 6527
imp 6528 89
all 6529
imp 6530 89
* 1 6527
+ 6532 240
= 17 6533
imp 6534 89
all 6535
imp 6536 89
imp 6537 89
imp 6531 6538
imp 6539 89
imp 6540 89
imp 6524 6541
imp 6542 89
imp 6543 89
imp 424 6544
imp 6545 89
imp 6546 89
all 6547
imp 6548 89
imp 6549 89
all 6550
imp 6551 89
imp 6552 562
imp 6553 89
imp 6554 89
imp 6517 6555
imp 6556 89
imp 6557 89
all 6558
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
imp 6516 6569
imp 6570 89
imp 6512 6571
imp 6572 89
imp 6573 5290
imp 6574 89
imp 6575 89
all 6576
imp 6577 89
imp 6578 89
all 6579
imp 6580 89
imp 6581 668
imp 6582 89
imp 6583 89
imp 336 6584
imp 6585 89
imp 6586 89
all 6587
imp 6588 89
imp 6589 89
all 6590
imp 6591 89
imp 6506 6592
all 6593
imp 6594 89
imp 6502 6595
imp 6596 89
imp 6597 89
imp 371 6598
imp 6599 89
imp 6600 89
all 6601
imp 6602 89
imp 6603 89
all 6604
imp 6605 89
= 239 6489
imp 6607 89
all 6608
imp 6609 89
+ 6494 127
= 17 6611
imp 6612 89
all 6613
imp 6614 89
imp 6615 89
imp 6610 6616
imp 6617 89
imp 6506 5309
all 6619
imp 6620 89
imp 6618 6621
imp 6622 89
imp 6623 89
imp 371 6624
imp 6625 89
imp 6626 89
all 6627
imp 6628 89
imp 6629 89
all 6630
imp 6631 89
* 407 1
+ 5 6633
= 525 6634
imp 6039 6635
imp 6632 6636
imp 6606 6637
all 6638
s 2769
* 6640 5
s 6641
= 453 6642
imp 6643 89
all 6644
imp 6645 89
* 1 6642
+ 6647 240
= 17 6648
imp 6649 89
all 6650
imp 6651 89
imp 6652 89
imp 6646 6653
imp 6654 89
= 7 3537
imp 6656 89
all 6657
imp 6658 89
s 1071
+ 6660 1
= 6661 240
imp 6662 89
all 6663
imp 6664 89
imp 6665 400
= 402 1071
imp 6667 89
all 6668
imp 6669 89
= 408 731
s 5437
= 169 6672
imp 6673 89
all 6674
imp 6675 89
imp 6676 449
all 6677
all 6678
s 5445
* 6680 5
s 6681
= 453 6682
imp 6683 89
all 6684
imp 6685 89
* 1 6682
+ 6687 240
= 17 6688
imp 6689 89
all 6690
imp 6691 89
imp 6692 89
imp 6686 6693
imp 6694 89
imp 6695 89
imp 6679 6696
imp 6697 89
imp 6698 89
imp 424 6699
imp 6700 89
imp 6701 89
all 6702
imp 6703 89
imp 6704 89
all 6705
imp 6706 89
imp 6707 562
imp 6708 89
imp 6709 89
imp 6671 6710
imp 6711 89
imp 6712 89
all 6713
imp 6714 89
imp 6715 89
all 6716
imp 6717 89
imp 6718 89
all 6719
imp 6720 89
imp 6721 89
all 6722
imp 6723 89
imp 6670 6724
imp 6725 89
imp 6666 6726
imp 6727 89
imp 6728 6075
imp 6729 89
imp 6730 89
all 6731
imp 6732 89
imp 6733 89
all 6734
imp 6735 89
imp 6736 668
imp 6737 89
imp 6738 89
imp 336 6739
imp 6740 89
imp 6741 89
all 6742
imp 6743 89
imp 6744 89
all 6745
imp 6746 89
imp 6659 6747
all 6748
imp 6749 89
imp 6655 6750
imp 6751 89
imp 6752 89
imp 371 6753
imp 6754 89
imp 6755 89
all 6756
imp 6757 89
imp 6758 89
all 6759
imp 6760 89
= 239 6642
imp 6762 89
all 6763
imp 6764 89
+ 6647 127
= 17 6766
imp 6767 89
all 6768
imp 6769 89
imp 6770 89
imp 6765 6771
imp 6772 89
imp 6659 6094
all 6774
imp 6775 89
imp 6773 6776
imp 6777 89
imp 6778 89
imp 371 6779
imp 6780 89
imp 6781 89
all 6782
imp 6783 89
imp 6784 89
all 6785
imp 6786 89
= 7 903
imp 6788 89
all 6789
imp 6790 89
imp 6791 6094
all 6792
imp 6793 89
imp 5141 6794
imp 6795 89
imp 6796 89
imp 371 6797
imp 6798 89
imp 6799 89
all 6800
imp 6801 89
imp 6802 89
all 6803
imp 6804 89
* 584 1
+ 5 6806
= 17 6807
imp 6805 6808
imp 6787 6809
imp 6761 6810
all 6811
all 6812
s 455
+ 6814 1
= 6815 240
imp 6816 89
all 6817
imp 6818 89
imp 6819 400
= 402 455
imp 6821 89
all 6822
imp 6823 89
= 408 4953
s 6135
= 169 6826
imp 6827 89
all 6828
imp 6829 89
imp 6830 449
all 6831
all 6832
s 6143
* 6834 5
s 6835
= 453 6836
imp 6837 89
all 6838
imp 6839 89
* 1 6836
+ 6841 240
= 17 6842
imp 6843 89
all 6844
imp 6845 89
imp 6846 89
imp 6840 6847
imp 6848 89
imp 6849 89
imp 6833 6850
imp 6851 89
imp 6852 89
imp 424 6853
imp 6854 89
imp 6855 89
all 6856
imp 6857 89
imp 6858 89
all 6859
imp 6860 89
imp 6861 562
imp 6862 89
imp 6863 89
imp 6825 6864
imp 6865 89
imp 6866 89
all 6867
imp 6868 89
imp 6869 89
all 6870
imp 6871 89
imp 6872 89
all 6873
imp 6874 89
imp 6875 89
all 6876
imp 6877 89
imp 6824 6878
imp 6879 89
imp 6820 6880
imp 6881 89
* 5 4945
s 6883
+ 6884 1
= 6885 435
imp 6886 89
all 6887
imp 6888 89
+ 440 6883
= 127 6890
imp 6891 89
all 6892
imp 6893 89
imp 6894 89
imp 6889 6895
imp 6896 89
imp 307 6897
imp 588 6898
all 6899
all 6900
imp 6901 625
imp 6902 89
imp 6903 89
imp 424 6904
imp 6905 89
imp 6906 89
all 6907
imp 6908 89
imp 6909 89
all 6910
imp 6911 89
imp 6912 638
imp 6913 89
imp 6914 89
imp 6882 6915
imp 6916 89
imp 6917 89
all 6918
imp 6919 89
imp 6920 89
all 6921
imp 6922 89
imp 6923 668
imp 6924 89
imp 6925 89
imp 336 6926
imp 6927 89
imp 6928 89
all 6929
imp 6930 89
imp 6931 89
all 6932
imp 6933 89
imp 3711 6934
all 6935
imp 6936 89
imp 3707 6937
imp 6938 89
imp 6939 89
imp 371 6940
imp 6941 89
imp 6942 89
all 6943
imp 6944 89
imp 6945 89
all 6946
imp 6947 89
imp 6191 6915
imp 6949 89
imp 6950 89
all 6951
imp 6952 89
imp 6953 89
all 6954
imp 6955 89
imp 6956 668
imp 6957 89
imp 6958 89
imp 336 6959
imp 6960 89
imp 6961 89
all 6962
imp 6963 89
imp 6964 89
all 6965
imp 6966 89
imp 3711 6967
all 6968
imp 6969 89
imp 3825 6970
imp 6971 89
imp 6972 89
imp 371 6973
imp 6974 89
imp 6975 89
all 6976
imp 6977 89
imp 6978 89
all 6979
imp 6980 89
imp 709 6967
all 6982
imp 6983 89
imp 541 6984
imp 6985 89
imp 6986 89
imp 371 6987
imp 6988 89
imp 6989 89
all 6990
imp 6991 89
imp 6992 89
all 6993
imp 6994 89
* 955 1
+ 5 6996
= 17 6997
imp 6995 6998
imp 6981 6999
imp 6948 7000
all 7001
all 7002
all 7003
s 3095
+ 7005 1
= 7006 240
imp 7007 89
all 7008
imp 7009 89
imp 7010 400
= 402 3095
imp 7012 89
all 7013
imp 7014 89
= 408 3724
v n26
s 7017
= 169 7018
imp 7019 89
all 7020
imp 7021 89
imp 7022 449
all 7023
all 7024
s 6672
* 7026 5
s 7027
= 453 7028
imp 7029 89
all 7030
imp 7031 89
* 1 7028
+ 7033 240
= 17 7034
imp 7035 89
all 7036
imp 7037 89
imp 7038 89
imp 7032 7039
imp 7040 89
imp 7041 89
imp 7025 7042
imp 7043 89
imp 7044 89
imp 424 7045
imp 7046 89
imp 7047 89
all 7048
imp 7049 89
imp 7050 89
all 7051
imp 7052 89
imp 7053 562
imp 7054 89
imp 7055 89
imp 7016 7056
imp 7057 89
imp 7058 89
all 7059
imp 7060 89
imp 7061 89
all 7062
imp 7063 89
imp 7064 89
all 7065
imp 7066 89
imp 7067 89
all 7068
imp 7069 89
imp 7015 7070
imp 7071 89
imp 7011 7072
imp 7073 89
imp 7074 812
imp 7075 89
imp 7076 89
all 7077
imp 7078 89
imp 7079 89
all 7080
imp 7081 89
imp 7082 668
imp 7083 89
imp 7084 89
imp 336 7085
imp 7086 89
imp 7087 89
all 7088
imp 7089 89
imp 7090 89
all 7091
imp 7092 89
imp 3711 7093
all 7094
imp 7095 89
imp 3707 7096
imp 7097 89
imp 7098 89
imp 371 7099
imp 7100 89
imp 7101 89
all 7102
imp 7103 89
imp 7104 89
all 7105
imp 7106 89
+ 3095 1
= 7108 240
imp 7109 89
all 7110
imp 7111 89
imp 7112 400
= 402 1063
imp 7114 89
all 7115
imp 7116 89
= 408 723
= 169 7017
imp 7119 89
all 7120
imp 7121 89
imp 7122 449
all 7123
all 7124
* 6672 5
s 7126
= 453 7127
imp 7128 89
all 7129
imp 7130 89
* 1 7127
+ 7132 240
= 17 7133
imp 7134 89
all 7135
imp 7136 89
imp 7137 89
imp 7131 7138
imp 7139 89
imp 7140 89
imp 7125 7141
imp 7142 89
imp 7143 89
imp 424 7144
imp 7145 89
imp 7146 89
all 7147
imp 7148 89
imp 7149 89
all 7150
imp 7151 89
imp 7152 562
imp 7153 89
imp 7154 89
imp 7118 7155
imp 7156 89
imp 7157 89
all 7158
imp 7159 89
imp 7160 89
all 7161
imp 7162 89
imp 7163 89
all 7164
imp 7165 89
imp 7166 89
all 7167
imp 7168 89
imp 7117 7169
imp 7170 89
imp 7113 7171
imp 7172 89
imp 7173 812
imp 7174 89
imp 7175 89
all 7176
imp 7177 89
imp 7178 89
all 7179
imp 7180 89
imp 7181 668
imp 7182 89
imp 7183 89
imp 336 7184
imp 7185 89
imp 7186 89
all 7187
imp 7188 89
imp 7189 89
all 7190
imp 7191 89
imp 3711 7192
all 7193
imp 7194 89
imp 3825 7195
imp 7196 89
imp 7197 89
imp 371 7198
imp 7199 89
imp 7200 89
all 7201
imp 7202 89
imp 7203 89
all 7204
imp 7205 89
imp 709 7192
all 7207
imp 7208 89
imp 541 7209
imp 7210 89
imp 7211 89
imp 371 7212
imp 7213 89
imp 7214 89
all 7215
imp 7216 89
imp 7217 89
all 7218
imp 7219 89
imp 7220 3682
imp 7206 7221
imp 7107 7222
all 7223
all 7224
all 7225
all 7226
spec 3858 240 4359
spec 7227 525 7228
spec 7004 241 7229
spec 6813 127 7230
spec 6639 17 7231
spec 6486 112 7232
mp 6335 7233 4359
mp 6290 7234 4359
mp 5973 7235 4359
subst 5723 5725 5721 6256 7236
refl 127
law 7238
subst 5722 127 5721 7237 7239
imp 959 5650
all 7241
all 7242
= 3488 980
imp 7244 89
all 7245
imp 7246 89
+ 985 525
= 17 7248
imp 7249 89
all 7250
imp 7251 89
imp 7252 89
imp 7247 7253
imp 7254 89
imp 7255 89
imp 7243 7256
imp 7257 89
imp 7258 89
imp 424 7259
imp 7260 89
imp 7261 89
all 7262
imp 7263 89
imp 7264 89
all 7265
imp 7266 89
imp 1866 5693
all 7268
all 7269
= 372 1872
imp 7271 89
all 7272
imp 7273 89
+ 1877 112
= 17 7275
imp 7276 89
all 7277
imp 7278 89
imp 7279 89
imp 7274 7280
imp 7281 89
imp 7282 89
imp 7270 7283
imp 7284 89
imp 7285 89
imp 424 7286
imp 7287 89
imp 7288 89
all 7289
imp 7290 89
imp 7291 89
all 7292
imp 7293 89
* 112 1051
s 7295
+ 7296 1
= 7297 2883
imp 7298 89
all 7299
imp 7300 89
+ 2888 7295
= 17 7302
imp 7303 89
all 7304
imp 7305 89
imp 7306 89
imp 7301 7307
imp 7308 89
imp 7309 89
imp 5696 7310
imp 7311 89
imp 7312 89
imp 424 7313
imp 7314 89
imp 7315 89
all 7316
imp 7317 89
imp 7318 89
all 7319
imp 7320 89
imp 7294 7321
* 5 710
s 7323
+ 7324 1
= 7325 435
imp 7326 89
all 7327
imp 7328 89
+ 440 7323
= 127 7330
imp 7331 89
all 7332
imp 7333 89
imp 7334 89
imp 7329 7335
imp 7336 89
imp 307 7337
imp 1551 7338
all 7339
all 7340
imp 7341 1627
imp 7342 89
imp 7343 89
imp 424 7344
imp 7345 89
imp 7346 89
all 7347
imp 7348 89
imp 7349 89
all 7350
imp 7351 89
imp 1642 7338
all 7353
all 7354
* 112 394
s 7356
+ 7357 1
= 7358 375
imp 7359 89
all 7360
imp 7361 89
+ 380 7356
= 17 7363
imp 7364 89
all 7365
imp 7366 89
imp 7367 89
imp 7362 7368
imp 7369 89
imp 7370 89
imp 7355 7371
imp 7372 89
imp 7373 89
imp 424 7374
imp 7375 89
imp 7376 89
all 7377
imp 7378 89
imp 7379 89
all 7380
imp 7381 89
imp 7352 7382
all 7383
spec 3065 526 4359
spec 7384 240 7385
spec 7322 112 7386
imp 6007 7294
spec 7388 112 4359
mp 5973 7389 4359
mp 7267 7387 7390
subst 5720 5721 127 7240 7391
intro 7392
mp 1017 4359 4359
intro 7394
intro 7395
mp 4886 4359 7396
intro 7397
dne 7398
mp 1017 7393 7399
intro 7400
mp 4885 4359 4359
intro 7402
intro 7403
mp 4886 4359 7404
intro 7405
dne 7406
mp 4885 7401 7407
intro 7408
mp 4887 4359 4359
intro 7410
intro 7411
mp 4889 4359 7412
intro 7413
dne 7414
mp 4887 7409 7415
intro 7416
mp 4788 4359 4359
intro 7418
intro 7419
mp 4889 4359 7420
intro 7421
dne 7422
mp 4788 7417 7423
intro 7424
mp 4890 7425 4359
mp 5677 4359 7426
intro 7427
gen 7428
mp 4892 4359 7429
intro 7430
dne 7431
mp 5634 4359 7432
intro 7433
gen 7434
mp 4895 5584 7435
intro 7436
dne 7437
mp 4706 4359 7438
intro 7439
gen 7440
mp 4562 4671 7441
intro 7442
dne 7443
mp 4525 4359 7444
intro 7445
gen 7446
mp 4406 4482 7447
intro 7448
dne 7449
intro 7450
gen 7451
intro 7452
gen 7453
mp 4186 4371 7454
gen 7455
intro 7456
= 69 1
spec 49 1 4359
= 69 64
imp 3213 191
imp 517 1947
imp 7462 89
imp 7463 89
imp 1830 7464
imp 7465 89
imp 7466 89
imp 3219 7467
imp 7468 89
imp 7469 89
all 7470
imp 7471 89
imp 7472 89
all 7473
imp 7474 89
imp 7475 89
all 7476
imp 7477 89
imp 7478 89
all 7479
imp 7480 89
imp 3218 7481
imp 7482 89
imp 7461 7483
imp 7484 89
imp 7485 191
imp 3213 7486
imp 5832 191
= 25 407
imp 7489 89
all 7490
imp 7491 89
= 1861 393
imp 894 1950
imp 7494 89
imp 7495 89
imp 7493 7496
imp 7497 89
imp 7498 89
all 7499
imp 7500 89
imp 7501 89
all 7502
imp 7503 89
imp 7504 89
all 7505
imp 7506 89
imp 7507 89
all 7508
imp 7509 89
imp 7492 7510
imp 7511 89
imp 7488 7512
imp 7513 89
imp 7514 191
imp 5832 7515
all 7516
spec 1975 240 4359
spec 7517 112 7518
spec 7487 5 7519
mp 3885 7520 4359
mp 3936 7521 4359
refl 59
law 7523
subst 7460 5 0 7522 7524
subst 7458 48 0 7459 7525
subst 5811 59 0 7526 4359
intro 7527
mp 637 4359 4359
intro 7529
intro 7530
mp 3967 4359 7531
intro 7532
dne 7533
mp 637 7528 7534
intro 7535
mp 3966 4359 4359
intro 7537
intro 7538
mp 3967 4359 7539
intro 7540
dne 7541
mp 3966 7536 7542
intro 7543
mp 3968 4359 4359
intro 7545
intro 7546
mp 3970 4359 7547
intro 7548
dne 7549
mp 3968 7544 7550
intro 7551
mp 3936 4359 4359
intro 7553
intro 7554
mp 3970 4359 7555
intro 7556
dne 7557
mp 3936 7552 7558
intro 7559
mp 3971 7560 4359
mp 3348 4359 7561
intro 7562
gen 7563
mp 3973 4359 7564
intro 7565
dne 7566
mp 400 4359 7567
intro 7568
gen 7569
mp 3976 4359 7570
intro 7571
dne 7572
intro 7573
intro 7574
gen 7575
gen 7576
gen 7577
gen 7578
mp 3983 7457 7579
intro 7580
imp 4513 3305
imp 7582 89
imp 7583 89
imp 371 7584
imp 7585 89
imp 7586 89
all 7587
imp 7588 89
imp 7589 89
all 7590
imp 7591 89
imp 3460 3305
imp 7593 89
imp 7594 89
imp 371 7595
imp 7596 89
imp 7597 89
all 7598
imp 7599 89
imp 7600 89
all 7601
imp 7602 89
imp 7603 104
imp 7592 7604
all 7605
all 7606
imp 3874 7607
all 7608
imp 1050 679
all 7610
imp 7611 89
imp 2155 7612
imp 7613 89
imp 7614 89
imp 371 7615
imp 7616 89
imp 7617 89
all 7618
imp 7619 89
imp 7620 89
all 7621
imp 7622 89
imp 1046 7612
imp 7624 89
imp 7625 89
imp 371 7626
imp 7627 89
imp 7628 89
all 7629
imp 7630 89
imp 7631 89
all 7632
imp 7633 89
imp 7634 104
imp 7623 7635
all 7636
all 7637
ind 3874
imp 1050 3195
all 7640
imp 7641 89
imp 1046 7642
imp 7643 89
imp 7644 89
imp 371 7645
imp 7646 89
imp 7647 89
all 7648
imp 7649 89
imp 7650 89
all 7651
imp 7652 89
imp 7653 191
imp 779 1152
imp 7655 89
imp 7656 89
all 7657
imp 7658 89
imp 7659 89
all 7660
imp 7661 89
imp 7662 668
imp 7663 89
imp 7664 89
imp 336 7665
imp 7666 89
imp 7667 89
all 7668
imp 7669 89
imp 7670 89
all 7671
imp 7672 89
imp 1050 7673
all 7674
imp 7675 89
imp 1046 7676
imp 7677 89
imp 7678 89
imp 371 7679
imp 7680 89
imp 7681 89
all 7682
imp 7683 89
imp 7684 89
all 7685
imp 7686 89
imp 7687 191
all 7688
spec 1188 112 4359
spec 7689 17 7690
spec 7654 1 7691
mp 7634 7692 4359
subst 4322 1 0 7693 4365
spec 7654 5 7691
mp 7623 7695 4359
subst 6008 0 1 7694 7696
intro 7697
intro 7698
gen 7699
gen 7700
mp 7638 7639 7701
= 7 407
imp 7703 89
all 7704
imp 7705 89
imp 5001 4595
imp 7707 89
imp 7708 89
all 7709
imp 7710 89
imp 7711 89
all 7712
imp 7713 89
imp 7714 668
imp 7715 89
imp 7716 89
imp 336 7717
imp 7718 89
imp 7719 89
all 7720
imp 7721 89
imp 7722 89
all 7723
imp 7724 89
imp 7706 7725
all 7726
imp 7727 89
imp 2577 7728
imp 7729 89
imp 7730 89
imp 371 7731
imp 7732 89
imp 7733 89
all 7734
imp 7735 89
imp 7736 89
all 7737
imp 7738 89
= 2403 608
imp 7740 89
all 7741
imp 7742 89
imp 7743 400
= 5769 584
imp 7745 89
all 7746
imp 7747 89
+ 955 112
= 7749 902
= 239 1805
imp 7751 89
all 7752
imp 7753 89
+ 1810 127
= 17 7755
imp 7756 89
all 7757
imp 7758 89
imp 7759 89
imp 7754 7760
imp 7761 89
imp 7762 89
imp 1803 7763
imp 7764 89
imp 7765 89
imp 424 7766
imp 7767 89
imp 7768 89
all 7769
imp 7770 89
imp 7771 89
all 7772
imp 7773 89
imp 7774 559
imp 7775 89
imp 7776 89
imp 2448 7777
imp 7778 89
imp 7779 89
imp 7750 7780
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
imp 7748 7794
imp 7795 89
imp 7744 7796
imp 7797 89
imp 1866 2485
all 7799
all 7800
imp 7801 7283
imp 7802 89
imp 7803 89
imp 424 7804
imp 7805 89
imp 7806 89
all 7807
imp 7808 89
imp 7809 89
all 7810
imp 7811 89
imp 7812 638
imp 7813 89
imp 7814 89
imp 7798 7815
imp 7816 89
imp 7817 89
all 7818
imp 7819 89
imp 7820 89
all 7821
imp 7822 89
= 112 8
imp 7824 89
imp 7823 7825
imp 7826 89
imp 7827 89
imp 7739 7828
imp 7829 89
imp 7830 89
all 7831
imp 7832 89
imp 7833 89
all 7834
= 372 3694
imp 7836 89
all 7837
imp 7838 89
+ 3699 112
= 17 7840
imp 7841 89
all 7842
imp 7843 89
imp 7844 89
imp 7839 7845
imp 7846 89
imp 7847 3828
imp 7848 89
imp 7849 89
imp 371 7850
imp 7851 89
imp 7852 89
all 7853
imp 7854 89
imp 7855 89
all 7856
imp 7857 89
= 7 584
imp 7859 89
all 7860
imp 7861 89
imp 5257 4755
imp 7863 89
imp 7864 89
all 7865
imp 7866 89
imp 7867 89
all 7868
imp 7869 89
imp 7870 668
imp 7871 89
imp 7872 89
imp 336 7873
imp 7874 89
imp 7875 89
all 7876
imp 7877 89
imp 7878 89
all 7879
imp 7880 89
imp 7862 7881
all 7882
imp 7883 89
imp 1912 7884
imp 7885 89
imp 7886 89
imp 371 7887
imp 7888 89
imp 7889 89
all 7890
imp 7891 89
imp 7892 89
all 7893
imp 7894 89
= 1052 407
imp 7896 89
all 7897
imp 7898 89
imp 7899 400
+ 407 1
= 7901 955
imp 7902 89
all 7903
imp 7904 89
+ 393 112
= 7906 483
= 239 869
imp 7908 89
all 7909
imp 7910 89
+ 874 127
= 17 7912
imp 7913 89
all 7914
imp 7915 89
imp 7916 89
imp 7911 7917
imp 7918 89
imp 7919 89
imp 866 7920
imp 7921 89
imp 7922 89
imp 424 7923
imp 7924 89
imp 7925 89
all 7926
imp 7927 89
imp 7928 89
all 7929
imp 7930 89
imp 7931 559
imp 7932 89
imp 7933 89
imp 1098 7934
imp 7935 89
imp 7936 89
imp 7907 7937
imp 7938 89
imp 7939 89
all 7940
imp 7941 89
imp 7942 89
all 7943
imp 7944 89
imp 7945 89
all 7946
imp 7947 89
imp 7948 89
all 7949
imp 7950 89
imp 7905 7951
imp 7952 89
imp 7900 7953
imp 7954 89
imp 1991 1135
all 7956
all 7957
= 372 1996
imp 7959 89
all 7960
imp 7961 89
+ 2001 112
= 17 7963
imp 7964 89
all 7965
imp 7966 89
imp 7967 89
imp 7962 7968
imp 7969 89
imp 7970 89
imp 7958 7971
imp 7972 89
imp 7973 89
imp 424 7974
imp 7975 89
imp 7976 89
all 7977
imp 7978 89
imp 7979 89
all 7980
imp 7981 89
imp 7982 638
imp 7983 89
imp 7984 89
imp 7955 7985
imp 7986 89
imp 7987 89
all 7988
imp 7989 89
imp 7990 89
all 7991
imp 7992 89
imp 7993 1018
imp 7994 89
imp 7995 89
imp 7895 7996
imp 7997 89
imp 7998 89
all 7999
imp 8000 89
imp 8001 89
all 8002
imp 8003 89
imp 7858 8004
imp 392 7725
all 8006
imp 8007 89
imp 388 8008
imp 8009 89
imp 8010 89
imp 371 8011
imp 8012 89
imp 8013 89
all 8014
imp 8015 89
imp 8016 89
all 8017
imp 8018 89
imp 5493 5034
imp 8020 89
imp 8021 89
all 8022
imp 8023 89
imp 8024 89
all 8025
imp 8026 89
imp 8027 668
imp 8028 89
imp 8029 89
imp 336 8030
imp 8031 89
imp 8032 89
all 8033
imp 8034 89
imp 8035 89
all 8036
imp 8037 89
imp 709 8038
all 8039
imp 8040 89
imp 705 8041
imp 8042 89
imp 8043 89
imp 371 8044
imp 8045 89
imp 8046 89
all 8047
imp 8048 89
imp 8049 89
all 8050
imp 8051 89
imp 959 604
all 8053
all 8054
imp 8055 994
imp 8056 89
imp 8057 89
imp 424 8058
imp 8059 89
imp 8060 89
all 8061
imp 8062 89
imp 8063 89
all 8064
imp 8065 89
imp 8066 638
imp 8067 89
imp 8068 89
imp 5557 8069
imp 8070 89
imp 8071 89
all 8072
imp 8073 89
imp 8074 89
all 8075
imp 8076 89
imp 8077 1018
imp 8078 89
imp 8079 89
imp 8052 8080
imp 8081 89
imp 8082 89
all 8083
imp 8084 89
imp 8085 89
all 8086
imp 8087 89
imp 8019 8088
all 8089
imp 5257 641
imp 8091 89
imp 8092 89
all 8093
imp 8094 89
imp 8095 89
all 8096
imp 8097 89
imp 8098 668
imp 8099 89
imp 8100 89
imp 336 8101
imp 8102 89
imp 8103 89
all 8104
imp 8105 89
imp 8106 89
all 8107
imp 8108 89
imp 392 8109
all 8110
imp 8111 89
imp 388 8112
imp 8113 89
imp 8114 89
imp 371 8115
imp 8116 89
imp 8117 89
all 8118
imp 8119 89
imp 8120 89
all 8121
imp 8122 89
imp 6191 812
imp 8124 89
imp 8125 89
all 8126
imp 8127 89
imp 8128 89
all 8129
imp 8130 89
imp 8131 668
imp 8132 89
imp 8133 89
imp 336 8134
imp 8135 89
imp 8136 89
all 8137
imp 8138 89
imp 8139 89
all 8140
imp 8141 89
imp 709 8142
all 8143
imp 8144 89
imp 705 8145
imp 8146 89
imp 8147 89
imp 371 8148
imp 8149 89
imp 8150 89
all 8151
imp 8152 89
imp 8153 89
all 8154
imp 8155 89
= 3076 525
imp 8157 89
all 8158
imp 8159 89
imp 8160 400
= 853 902
imp 8162 89
all 8163
imp 8164 89
= 858 1796
imp 3122 933
imp 8167 89
imp 8168 89
imp 8166 8169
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
imp 8165 8183
imp 8184 89
imp 8161 8185
imp 8186 89
imp 8187 1008
imp 8188 89
imp 8189 89
all 8190
imp 8191 89
imp 8192 89
all 8193
imp 8194 89
imp 8195 1018
imp 8196 89
imp 8197 89
imp 8156 8198
imp 8199 89
imp 8200 89
all 8201
imp 8202 89
imp 8203 89
all 8204
imp 8205 89
imp 8123 8206
all 8207
all 8208
spec 1033 127 4359
spec 8209 112 8210
spec 8090 17 8211
spec 8005 5 8212
mp 7592 8213 4359
= 112 17
= 7 955
imp 8216 89
all 8217
imp 8218 89
imp 8219 8038
all 8220
imp 8221 89
imp 2033 8222
imp 8223 89
imp 8224 89
imp 371 8225
imp 8226 89
imp 8227 89
all 8228
imp 8229 89
imp 8230 89
all 8231
imp 8232 89
= 395 584
imp 8234 89
all 8235
imp 8236 89
imp 8237 400
+ 584 1
= 8239 393
imp 8240 89
all 8241
imp 8242 89
+ 902 112
= 8244 409
= 239 2423
imp 8246 89
all 8247
imp 8248 89
+ 2428 127
= 17 8250
imp 8251 89
all 8252
imp 8253 89
imp 8254 89
imp 8249 8255
imp 8256 89
imp 8257 89
imp 2420 8258
imp 8259 89
imp 8260 89
imp 424 8261
imp 8262 89
imp 8263 89
all 8264
imp 8265 89
imp 8266 89
all 8267
imp 8268 89
imp 8269 559
imp 8270 89
imp 8271 89
imp 482 8272
imp 8273 89
imp 8274 89
imp 8245 8275
imp 8276 89
imp 8277 89
all 8278
imp 8279 89
imp 8280 89
all 8281
imp 8282 89
imp 8283 89
all 8284
imp 8285 89
imp 8286 89
all 8287
imp 8288 89
imp 8243 8289
imp 8290 89
imp 8238 8291
imp 8292 89
imp 487 604
all 8294
all 8295
= 372 492
imp 8297 89
all 8298
imp 8299 89
+ 497 112
= 17 8301
imp 8302 89
all 8303
imp 8304 89
imp 8305 89
imp 8300 8306
imp 8307 89
imp 8308 89
imp 8296 8309
imp 8310 89
imp 8311 89
imp 424 8312
imp 8313 89
imp 8314 89
all 8315
imp 8316 89
imp 8317 89
all 8318
imp 8319 89
imp 8320 638
imp 8321 89
imp 8322 89
imp 8293 8323
imp 8324 89
imp 8325 89
all 8326
imp 8327 89
imp 8328 89
all 8329
imp 8330 89
= 127 8
imp 8332 89
imp 8331 8333
imp 8334 89
imp 8335 89
imp 8233 8336
imp 8337 89
imp 8338 89
all 8339
imp 8340 89
imp 8341 89
all 8342
= 453 5609
imp 8344 89
all 8345
imp 8346 89
+ 5614 240
= 17 8348
imp 8349 89
all 8350
imp 8351 89
imp 8352 89
imp 8347 8353
imp 8354 89
= 7 846
imp 8356 89
all 8357
imp 8358 89
imp 8359 7725
all 8360
imp 8361 89
imp 8355 8362
imp 8363 89
imp 8364 89
imp 371 8365
imp 8366 89
imp 8367 89
all 8368
imp 8369 89
imp 8370 89
all 8371
imp 8372 89
imp 4722 7881
all 8374
imp 8375 89
imp 3610 8376
imp 8377 89
imp 8378 89
imp 371 8379
imp 8380 89
imp 8381 89
all 8382
imp 8383 89
imp 8384 89
all 8385
imp 8386 89
= 7 393
imp 8388 89
all 8389
imp 8390 89
imp 6191 5290
imp 8392 89
imp 8393 89
all 8394
imp 8395 89
imp 8396 89
all 8397
imp 8398 89
imp 8399 668
imp 8400 89
imp 8401 89
imp 336 8402
imp 8403 89
imp 8404 89
all 8405
imp 8406 89
imp 8407 89
all 8408
imp 8409 89
imp 8391 8410
all 8411
imp 8412 89
imp 2647 8413
imp 8414 89
imp 8415 89
imp 371 8416
imp 8417 89
imp 8418 89
all 8419
imp 8420 89
imp 8421 89
all 8422
imp 8423 89
= 3076 955
imp 8425 89
all 8426
imp 8427 89
imp 8428 400
+ 955 1
= 8430 902
imp 8431 89
all 8432
imp 8433 89
+ 483 112
= 8435 1796
= 239 1073
imp 8437 89
all 8438
imp 8439 89
+ 1078 127
= 17 8441
imp 8442 89
all 8443
imp 8444 89
imp 8445 89
imp 8440 8446
imp 8447 89
imp 8448 89
imp 1070 8449
imp 8450 89
imp 8451 89
imp 424 8452
imp 8453 89
imp 8454 89
all 8455
imp 8456 89
imp 8457 89
all 8458
imp 8459 89
imp 8460 559
imp 8461 89
imp 8462 89
imp 3122 8463
imp 8464 89
imp 8465 89
imp 8436 8466
imp 8467 89
imp 8468 89
all 8469
imp 8470 89
imp 8471 89
all 8472
imp 8473 89
imp 8474 89
all 8475
imp 8476 89
imp 8477 89
all 8478
imp 8479 89
imp 8434 8480
imp 8481 89
imp 8429 8482
imp 8483 89
imp 898 3159
all 8485
all 8486
= 372 905
imp 8488 89
all 8489
imp 8490 89
+ 910 112
= 17 8492
imp 8493 89
all 8494
imp 8495 89
imp 8496 89
imp 8491 8497
imp 8498 89
imp 8499 89
imp 8487 8500
imp 8501 89
imp 8502 89
imp 424 8503
imp 8504 89
imp 8505 89
all 8506
imp 8507 89
imp 8508 89
all 8509
imp 8510 89
imp 8511 638
imp 8512 89
imp 8513 89
imp 8484 8514
imp 8515 89
imp 8516 89
all 8517
imp 8518 89
imp 8519 89
all 8520
imp 8521 89
imp 8522 1018
imp 8523 89
imp 8524 89
imp 8424 8525
imp 8526 89
imp 8527 89
all 8528
imp 8529 89
imp 8530 89
all 8531
imp 8532 89
imp 8387 8533
imp 392 8038
all 8535
imp 8536 89
imp 388 8537
imp 8538 89
imp 8539 89
imp 371 8540
imp 8541 89
imp 8542 89
all 8543
imp 8544 89
imp 8545 89
all 8546
imp 8547 89
imp 7173 6075
imp 8549 89
imp 8550 89
all 8551
imp 8552 89
imp 8553 89
all 8554
imp 8555 89
imp 8556 668
imp 8557 89
imp 8558 89
imp 336 8559
imp 8560 89
imp 8561 89
all 8562
imp 8563 89
imp 8564 89
all 8565
imp 8566 89
imp 709 8567
all 8568
imp 8569 89
imp 705 8570
imp 8571 89
imp 8572 89
imp 371 8573
imp 8574 89
imp 8575 89
all 8576
imp 8577 89
imp 8578 89
all 8579
imp 8580 89
= 711 525
imp 8582 89
all 8583
imp 8584 89
imp 8585 400
= 853 483
imp 8587 89
all 8588
imp 8589 89
= 858 721
imp 758 933
imp 8592 89
imp 8593 89
imp 8591 8594
imp 8595 89
imp 8596 89
all 8597
imp 8598 89
imp 8599 89
all 8600
imp 8601 89
imp 8602 89
all 8603
imp 8604 89
imp 8605 89
all 8606
imp 8607 89
imp 8590 8608
imp 8609 89
imp 8586 8610
imp 8611 89
imp 959 795
all 8613
all 8614
imp 8615 994
imp 8616 89
imp 8617 89
imp 424 8618
imp 8619 89
imp 8620 89
all 8621
imp 8622 89
imp 8623 89
all 8624
imp 8625 89
imp 8626 638
imp 8627 89
imp 8628 89
imp 8612 8629
imp 8630 89
imp 8631 89
all 8632
imp 8633 89
imp 8634 89
all 8635
imp 8636 89
imp 8637 1018
imp 8638 89
imp 8639 89
imp 8581 8640
imp 8641 89
imp 8642 89
all 8643
imp 8644 89
imp 8645 89
all 8646
imp 8647 89
imp 8548 8648
all 8649
imp 6191 641
imp 8651 89
imp 8652 89
all 8653
imp 8654 89
imp 8655 89
all 8656
imp 8657 89
imp 8658 668
imp 8659 89
imp 8660 89
imp 336 8661
imp 8662 89
imp 8663 89
all 8664
imp 8665 89
imp 8666 89
all 8667
imp 8668 89
imp 392 8669
all 8670
imp 8671 89
imp 388 8672
imp 8673 89
imp 8674 89
imp 371 8675
imp 8676 89
imp 8677 89
all 8678
imp 8679 89
imp 8680 89
all 8681
imp 8682 89
+ 731 1
= 8684 240
imp 8685 89
all 8686
imp 8687 89
imp 8688 400
= 402 425
imp 8690 89
all 8691
imp 8692 89
= 408 4945
v n27
= 169 8695
imp 8696 89
all 8697
imp 8698 89
imp 8699 449
all 8700
all 8701
* 6826 5
s 8703
= 453 8704
imp 8705 89
all 8706
imp 8707 89
* 1 8704
+ 8709 240
= 17 8710
imp 8711 89
all 8712
imp 8713 89
imp 8714 89
imp 8708 8715
imp 8716 89
imp 8717 89
imp 8702 8718
imp 8719 89
imp 8720 89
imp 424 8721
imp 8722 89
imp 8723 89
all 8724
imp 8725 89
imp 8726 89
all 8727
imp 8728 89
imp 8729 562
imp 8730 89
imp 8731 89
imp 8694 8732
imp 8733 89
imp 8734 89
all 8735
imp 8736 89
imp 8737 89
all 8738
imp 8739 89
imp 8740 89
all 8741
imp 8742 89
imp 8743 89
all 8744
imp 8745 89
imp 8693 8746
imp 8747 89
imp 8689 8748
imp 8749 89
imp 8750 812
imp 8751 89
imp 8752 89
all 8753
imp 8754 89
imp 8755 89
all 8756
imp 8757 89
imp 8758 668
imp 8759 89
imp 8760 89
imp 336 8761
imp 8762 89
imp 8763 89
all 8764
imp 8765 89
imp 8766 89
all 8767
imp 8768 89
imp 709 8769
all 8770
imp 8771 89
imp 705 8772
imp 8773 89
imp 8774 89
imp 371 8775
imp 8776 89
imp 8777 89
all 8778
imp 8779 89
imp 8780 89
all 8781
imp 8782 89
= 4934 525
imp 8784 89
all 8785
imp 8786 89
imp 8787 400
= 853 409
imp 8789 89
all 8790
imp 8791 89
= 858 454
imp 4980 933
imp 8794 89
imp 8795 89
imp 8793 8796
imp 8797 89
imp 8798 89
all 8799
imp 8800 89
imp 8801 89
all 8802
imp 8803 89
imp 8804 89
all 8805
imp 8806 89
imp 8807 89
all 8808
imp 8809 89
imp 8792 8810
imp 8811 89
imp 8788 8812
imp 8813 89
imp 8814 1008
imp 8815 89
imp 8816 89
all 8817
imp 8818 89
imp 8819 89
all 8820
imp 8821 89
imp 8822 1018
imp 8823 89
imp 8824 89
imp 8783 8825
imp 8826 89
imp 8827 89
all 8828
imp 8829 89
imp 8830 89
all 8831
imp 8832 89
imp 8683 8833
all 8834
all 8835
spec 1033 525 4359
spec 8836 240 8837
spec 8650 127 8838
spec 8534 17 8839
mp 8373 8840 4359
= 127 112
= 240 127
= 525 1
+ 112 17
= 2540 1
subst 5722 127 8 4359 7239
+ 1 112
= 8848 18
= 1 127
= 3488 1872
imp 8851 89
all 8852
imp 8853 89
+ 1877 525
= 17 8855
imp 8856 89
all 8857
imp 8858 89
imp 8859 89
imp 8854 8860
imp 8861 89
imp 8862 8222
imp 8863 89
imp 8864 89
imp 371 8865
imp 8866 89
imp 8867 89
all 8868
imp 8869 89
imp 8870 89
all 8871
imp 8872 89
= 1784 1996
imp 8874 89
all 8875
imp 8876 89
+ 2001 608
= 17 8878
imp 8879 89
all 8880
imp 8881 89
imp 8882 89
imp 8877 8883
imp 8884 89
imp 8885 8413
imp 8886 89
imp 8887 89
imp 371 8888
imp 8889 89
imp 8890 89
all 8891
imp 8892 89
imp 8893 89
all 8894
imp 8895 89
imp 7970 8413
imp 8897 89
imp 8898 89
imp 371 8899
imp 8900 89
imp 8901 89
all 8902
imp 8903 89
imp 8904 89
all 8905
imp 8906 89
= 127 1
imp 8907 8908
imp 8896 8909
= 7 902
imp 8911 89
all 8912
imp 8913 89
imp 8914 8567
all 8915
imp 8916 89
imp 505 8917
imp 8918 89
imp 8919 89
imp 371 8920
imp 8921 89
imp 8922 89
all 8923
imp 8924 89
imp 8925 89
all 8926
imp 8927 89
imp 8308 8917
imp 8929 89
imp 8930 89
imp 371 8931
imp 8932 89
imp 8933 89
all 8934
imp 8935 89
imp 8936 89
all 8937
imp 8938 89
imp 8939 104
imp 8928 8940
all 8941
spec 8942 112 4359
spec 8910 5 8943
mp 8873 8944 4359
mp 8233 8945 4359
refl 112
law 8947
subst 8850 112 5 8946 8948
= 25 18
= 1 112
imp 8320 3624
imp 8952 89
imp 8953 89
imp 8293 8954
imp 8955 89
imp 8956 89
all 8957
imp 8958 89
imp 8959 89
all 8960
= 112 5
= 127 17
= 711 393
imp 8964 89
all 8965
imp 8966 89
imp 8967 400
+ 393 1
= 8969 483
imp 8970 89
all 8971
imp 8972 89
+ 409 112
= 8974 721
= 239 457
imp 8976 89
all 8977
imp 8978 89
+ 462 127
= 17 8980
imp 8981 89
all 8982
imp 8983 89
imp 8984 89
imp 8979 8985
imp 8986 89
imp 8987 89
imp 452 8988
imp 8989 89
imp 8990 89
imp 424 8991
imp 8992 89
imp 8993 89
all 8994
imp 8995 89
imp 8996 89
all 8997
imp 8998 89
imp 8999 559
imp 9000 89
imp 9001 89
imp 758 9002
imp 9003 89
imp 9004 89
imp 8975 9005
imp 9006 89
imp 9007 89
all 9008
imp 9009 89
imp 9010 89
all 9011
imp 9012 89
imp 9013 89
all 9014
imp 9015 89
imp 9016 89
all 9017
imp 9018 89
imp 8973 9019
imp 9020 89
imp 8968 9021
imp 9022 89
imp 1800 795
all 9024
all 9025
= 372 1805
imp 9027 89
all 9028
imp 9029 89
+ 1810 112
= 17 9031
imp 9032 89
all 9033
imp 9034 89
imp 9035 89
imp 9030 9036
imp 9037 89
imp 9038 89
imp 9026 9039
imp 9040 89
imp 9041 89
imp 424 9042
imp 9043 89
imp 9044 89
all 9045
imp 9046 89
imp 9047 89
all 9048
imp 9049 89
imp 9050 3624
imp 9051 89
imp 9052 89
imp 9023 9053
imp 9054 89
imp 9055 89
all 9056
imp 9057 89
imp 9058 89
all 9059
= 240 112
= 525 127
= 608 1
* 127 112
= 9064 1
* 5 17
* 17 112
= 9067 1
subst 5722 127 59 4359 7239
= 9067 70
imp 9026 1819
imp 9071 89
imp 9072 89
imp 424 9073
imp 9074 89
imp 9075 89
all 9076
imp 9077 89
imp 9078 89
all 9079
imp 9080 89
imp 863 4578
all 9082
all 9083
= 3488 869
imp 9085 89
all 9086
imp 9087 89
+ 874 525
= 17 9089
imp 9090 89
all 9091
imp 9092 89
imp 9093 89
imp 9088 9094
imp 9095 89
imp 9096 89
imp 9084 9097
imp 9098 89
imp 9099 89
imp 424 9100
imp 9101 89
imp 9102 89
all 9103
imp 9104 89
imp 9105 89
all 9106
imp 9107 89
= 372 869
imp 9109 89
all 9110
imp 9111 89
+ 874 112
= 17 9113
imp 9114 89
all 9115
imp 9116 89
imp 9117 89
imp 9112 9118
imp 9119 89
imp 9120 89
imp 9084 9121
imp 9122 89
imp 9123 89
imp 424 9124
imp 9125 89
imp 9126 89
all 9127
imp 9128 89
imp 9129 89
all 9130
imp 9131 89
imp 9132 5811
imp 9108 9133
imp 2417 4738
all 9135
all 9136
imp 9137 8258
imp 9138 89
imp 9139 89
imp 424 9140
imp 9141 89
imp 9142 89
all 9143
imp 9144 89
imp 9145 89
all 9146
imp 9147 89
= 372 2423
imp 9149 89
all 9150
imp 9151 89
+ 2428 112
= 17 9153
imp 9154 89
all 9155
imp 9156 89
imp 9157 89
imp 9152 9158
imp 9159 89
imp 9160 89
imp 9137 9161
imp 9162 89
imp 9163 89
imp 424 9164
imp 9165 89
imp 9166 89
all 9167
imp 9168 89
imp 9169 89
all 9170
imp 9171 89
imp 9172 104
imp 9148 9173
all 9174
imp 1710 5017
all 9176
all 9177
imp 9178 1767
imp 9179 89
imp 9180 89
imp 424 9181
imp 9182 89
imp 9183 89
all 9184
imp 9185 89
imp 9186 89
all 9187
imp 9188 89
imp 9178 1729
imp 9190 89
imp 9191 89
imp 424 9192
imp 9193 89
imp 9194 89
all 9195
imp 9196 89
imp 9197 89
all 9198
imp 9199 89
imp 9200 104
imp 9189 9201
all 9202
all 9203
spec 3440 393 4359
spec 9204 955 9205
spec 9175 17 9206
spec 9134 1 9207
mp 9081 9208 4359
mp 9050 9209 4359
refl 9066
law 9211
subst 9070 17 1 9210 9212
subst 9068 59 127 9069 9213
= 9064 3413
= 112 0
imp 8967 9216
* 59 608
= 9218 17
imp 9219 89
imp 553 9220
imp 9221 89
imp 9222 89
imp 8999 9223
imp 9224 89
imp 9225 89
imp 758 9226
imp 9227 89
imp 9228 89
imp 8975 9229
imp 9230 89
imp 9231 89
all 9232
imp 9233 89
imp 9234 89
all 9235
imp 9236 89
imp 9237 89
all 9238
imp 9239 89
imp 9240 89
all 9241
imp 9242 89
imp 8973 9243
imp 9244 89
imp 9217 9245
imp 9246 89
= 4934 902
imp 9248 89
all 9249
imp 9250 89
imp 9251 1789
+ 902 1
= 9253 409
imp 9254 89
all 9255
imp 9256 89
+ 1796 112
= 9258 454
= 239 3097
imp 9260 89
all 9261
imp 9262 89
+ 3102 127
= 17 9264
imp 9265 89
all 9266
imp 9267 89
imp 9268 89
imp 9263 9269
imp 9270 89
imp 9271 89
imp 3094 9272
imp 9273 89
imp 9274 89
imp 424 9275
imp 9276 89
imp 9277 89
all 9278
imp 9279 89
imp 9280 89
all 9281
imp 9282 89
imp 9283 1836
imp 9284 89
imp 9285 89
imp 4980 9286
imp 9287 89
imp 9288 89
imp 9259 9289
imp 9290 89
imp 9291 89
all 9292
imp 9293 89
imp 9294 89
all 9295
imp 9296 89
imp 9297 89
all 9298
imp 9299 89
imp 9300 89
all 9301
imp 9302 89
imp 9257 9303
imp 9304 89
imp 9252 9305
imp 9306 89
imp 9251 191
imp 9283 1947
imp 9309 89
imp 9310 89
imp 4980 9311
imp 9312 89
imp 9313 89
imp 9259 9314
imp 9315 89
imp 9316 89
all 9317
imp 9318 89
imp 9319 89
all 9320
imp 9321 89
imp 9322 89
all 9323
imp 9324 89
imp 9325 89
all 9326
imp 9327 89
imp 9257 9328
imp 9329 89
imp 9308 9330
imp 9331 89
imp 9332 8908
imp 9307 9333
= 5191 483
imp 9335 89
all 9336
imp 9337 89
imp 9338 400
+ 483 1
= 9340 1796
imp 9341 89
all 9342
imp 9343 89
+ 721 112
= 9345 1063
= 239 733
imp 9347 89
all 9348
imp 9349 89
+ 738 127
= 17 9351
imp 9352 89
all 9353
imp 9354 89
imp 9355 89
imp 9350 9356
imp 9357 89
imp 9358 89
imp 730 9359
imp 9360 89
imp 9361 89
imp 424 9362
imp 9363 89
imp 9364 89
all 9365
imp 9366 89
imp 9367 89
all 9368
imp 9369 89
imp 9370 559
imp 9371 89
imp 9372 89
imp 5236 9373
imp 9374 89
imp 9375 89
imp 9346 9376
imp 9377 89
imp 9378 89
all 9379
imp 9380 89
imp 9381 89
all 9382
imp 9383 89
imp 9384 89
all 9385
imp 9386 89
imp 9387 89
all 9388
imp 9389 89
imp 9344 9390
imp 9391 89
imp 9339 9392
imp 9393 89
imp 9338 191
imp 9370 1947
imp 9396 89
imp 9397 89
imp 5236 9398
imp 9399 89
imp 9400 89
imp 9346 9401
imp 9402 89
imp 9403 89
all 9404
imp 9405 89
imp 9406 89
all 9407
imp 9408 89
imp 9409 89
all 9410
imp 9411 89
imp 9412 89
all 9413
imp 9414 89
imp 9344 9415
imp 9416 89
imp 9395 9417
imp 9418 89
imp 9419 104
imp 9394 9420
all 9421
= 5426 112
imp 9423 89
all 9424
imp 9425 89
imp 9426 400
= 113 721
imp 9428 89
all 9429
imp 9430 89
= 1986 425
imp 5472 2048
imp 9433 89
imp 9434 89
imp 9432 9435
imp 9436 89
imp 9437 89
all 9438
imp 9439 89
imp 9440 89
all 9441
imp 9442 89
imp 9443 89
all 9444
imp 9445 89
imp 9446 89
all 9447
imp 9448 89
imp 9431 9449
imp 9450 89
imp 9427 9451
imp 9452 89
imp 9426 191
imp 5472 2073
imp 9455 89
imp 9456 89
imp 9432 9457
imp 9458 89
imp 9459 89
all 9460
imp 9461 89
imp 9462 89
all 9463
imp 9464 89
imp 9465 89
all 9466
imp 9467 89
imp 9468 89
all 9469
imp 9470 89
imp 9431 9471
imp 9472 89
imp 9454 9473
imp 9474 89
imp 9475 104
imp 9453 9476
all 9477
all 9478
spec 2099 902 4359
spec 9479 955 9480
spec 9422 112 9481
spec 9334 5 9482
mp 9247 9483 4359
mp 9023 9484 4359
refl 1313
law 9486
subst 9215 112 5 9485 9487
subst 9065 9066 127 9214 9488
subst 9063 1313 127 9489 4359
intro 9490
mp 3623 4359 4359
intro 9492
intro 9493
mp 9051 4359 9494
intro 9495
dne 9496
mp 3623 9491 9497
intro 9498
mp 9050 4359 4359
intro 9500
intro 9501
mp 9051 4359 9502
intro 9503
dne 9504
mp 9050 9499 9505
intro 9506
mp 9052 4359 4359
intro 9508
intro 9509
mp 9054 4359 9510
intro 9511
dne 9512
mp 9052 9507 9513
intro 9514
mp 9023 4359 4359
intro 9516
intro 9517
mp 9054 4359 9518
intro 9519
dne 9520
mp 9023 9515 9521
intro 9522
mp 9055 9523 4359
mp 9062 4359 9524
intro 9525
gen 9526
mp 9057 4359 9527
intro 9528
dne 9529
mp 9061 4359 9530
intro 9531
gen 9532
mp 9060 4359 9533
intro 9534
dne 9535
intro 9536
mp 8952 4359 9494
intro 9538
dne 9539
mp 3623 9537 9540
intro 9541
mp 8320 4359 4359
intro 9543
intro 9544
mp 8952 4359 9545
intro 9546
dne 9547
mp 8320 9542 9548
intro 9549
mp 8953 4359 4359
intro 9551
intro 9552
mp 8955 4359 9553
intro 9554
dne 9555
mp 8953 9550 9556
intro 9557
mp 8293 4359 4359
intro 9559
intro 9560
mp 8955 4359 9561
intro 9562
dne 9563
mp 8293 9558 9564
intro 9565
mp 8956 9566 4359
mp 8963 4359 9567
intro 9568
gen 9569
mp 8958 4359 9570
intro 9571
dne 9572
mp 8962 4359 9573
intro 9574
gen 9575
mp 8961 4359 9576
intro 9577
dne 9578
refl 17
law 9580
subst 8951 17 1 9579 9581
subst 8950 1 17 9582 6249
subst 8849 5 112 8949 9583
subst 8846 8 127 8847 9584
subst 8844 8845 127 9585 4359
intro 9586
mp 8332 4359 4359
intro 9588
intro 9589
mp 8334 4359 9590
intro 9591
dne 9592
mp 8332 9587 9593
intro 9594
mp 8331 4359 4359
intro 9596
intro 9597
mp 8334 4359 9598
intro 9599
dne 9600
mp 8331 9595 9601
intro 9602
mp 8335 4359 4359
intro 9604
intro 9605
mp 8337 4359 9606
intro 9607
dne 9608
mp 8335 9603 9609
intro 9610
mp 8233 4359 4359
intro 9612
intro 9613
mp 8337 4359 9614
intro 9615
dne 9616
mp 8233 9611 9617
intro 9618
mp 8338 9619 4359
mp 8843 4359 9620
intro 9621
gen 9622
mp 8340 4359 9623
intro 9624
dne 9625
mp 8842 4359 9626
intro 9627
gen 9628
mp 8343 8841 9629
intro 9630
dne 9631
intro 9632
mp 7824 4359 4359
intro 9634
intro 9635
mp 7826 4359 9636
intro 9637
dne 9638
mp 7824 9633 9639
intro 9640
mp 7823 4359 4359
intro 9642
intro 9643
mp 7826 4359 9644
intro 9645
dne 9646
mp 7823 9641 9647
intro 9648
mp 7827 4359 4359
intro 9650
intro 9651
mp 7829 4359 9652
intro 9653
dne 9654
mp 7827 9649 9655
intro 9656
mp 7739 4359 4359
intro 9658
intro 9659
mp 7829 4359 9660
intro 9661
dne 9662
mp 7739 9657 9663
intro 9664
mp 7830 9665 4359
mp 8215 4359 9666
intro 9667
gen 9668
mp 7832 4359 9669
intro 9670
dne 9671
mp 37 4359 9672
intro 9673
gen 9674
mp 7835 8214 9675
intro 9676
dne 9677
intro 9678
intro 9679
gen 9680
gen 9681
intro 9682
gen 9683
mp 7609 7702 9684
gen 9685
gen 9686
mp 3877 7581 9687
intro 9688
= 453 4528
imp 9690 89
all 9691
imp 9692 89
+ 4533 240
= 17 9694
imp 9695 89
all 9696
imp 9697 89
imp 9698 89
imp 9693 9699
imp 9700 89
imp 4546 3799
all 9702
imp 9703 89
imp 9701 9704
imp 9705 89
imp 9706 89
imp 371 9707
imp 9708 89
imp 9709 89
all 9710
imp 9711 89
imp 9712 89
all 9713
imp 9714 89
= 239 4528
imp 9716 89
all 9717
imp 9718 89
+ 4533 127
= 17 9720
imp 9721 89
all 9722
imp 9723 89
imp 9724 89
imp 9719 9725
imp 9726 89
imp 4546 831
all 9728
imp 9729 89
imp 9727 9730
imp 9731 89
imp 9732 89
imp 371 9733
imp 9734 89
imp 9735 89
all 9736
imp 9737 89
imp 9738 89
all 9739
imp 9740 89
imp 7858 3682
imp 9741 9742
imp 9715 9743
all 9744
all 9745
all 9746
imp 3856 9747
all 9748
= 453 2336
imp 9750 89
all 9751
imp 9752 89
+ 2341 240
= 17 9754
imp 9755 89
all 9756
imp 9757 89
imp 9758 89
imp 9753 9759
imp 9760 89
+ 3537 1
= 9762 240
imp 9763 89
all 9764
imp 9765 89
imp 9766 400
= 402 903
imp 9768 89
all 9769
imp 9770 89
= 408 2421
= 169 4953
imp 9773 89
all 9774
imp 9775 89
imp 9776 449
all 9777
all 9778
* 7005 5
s 9780
= 453 9781
imp 9782 89
all 9783
imp 9784 89
* 1 9781
+ 9786 240
= 17 9787
imp 9788 89
all 9789
imp 9790 89
imp 9791 89
imp 9785 9792
imp 9793 89
imp 9794 89
imp 9779 9795
imp 9796 89
imp 9797 89
imp 424 9798
imp 9799 89
imp 9800 89
all 9801
imp 9802 89
imp 9803 89
all 9804
imp 9805 89
imp 9806 562
imp 9807 89
imp 9808 89
imp 9772 9809
imp 9810 89
imp 9811 89
all 9812
imp 9813 89
imp 9814 89
all 9815
imp 9816 89
imp 9817 89
all 9818
imp 9819 89
imp 9820 89
all 9821
imp 9822 89
imp 9771 9823
imp 9824 89
imp 9767 9825
imp 9826 89
imp 9827 3176
imp 9828 89
imp 9829 89
all 9830
imp 9831 89
imp 9832 89
all 9833
imp 9834 89
imp 9835 668
imp 9836 89
imp 9837 89
imp 336 9838
imp 9839 89
imp 9840 89
all 9841
imp 9842 89
imp 9843 89
all 9844
imp 9845 89
imp 2353 9846
all 9847
imp 9848 89
imp 9761 9849
imp 9850 89
imp 9851 89
imp 371 9852
imp 9853 89
imp 9854 89
all 9855
imp 9856 89
imp 9857 89
all 9858
imp 9859 89
= 239 2336
imp 9861 89
all 9862
imp 9863 89
+ 2341 127
= 17 9865
imp 9866 89
all 9867
imp 9868 89
imp 9869 89
imp 9864 9870
imp 9871 89
imp 2353 3195
all 9873
imp 9874 89
imp 9872 9875
imp 9876 89
imp 9877 89
imp 371 9878
imp 9879 89
imp 9880 89
all 9881
imp 9882 89
imp 9883 89
all 9884
imp 9885 89
+ 5 1234
= 17 9887
imp 7653 9888
imp 9886 9889
imp 9860 9890
all 9891
all 9892
all 9893
ind 3856
= 51 1
* 112 0
+ 51 9897
* 127 0
+ 51 9899
= 9900 1
+ 5 9897
+ 17 9899
+ 17 3680
= 9903 9904
imp 1050 831
all 9906
imp 9907 89
imp 1046 9908
imp 9909 89
imp 9910 89
imp 371 9911
imp 9912 89
imp 9913 89
all 9914
imp 9915 89
imp 9916 89
all 9917
imp 9918 89
imp 9919 191
imp 5001 1152
imp 9921 89
imp 9922 89
all 9923
imp 9924 89
imp 9925 89
all 9926
imp 9927 89
imp 9928 668
imp 9929 89
imp 9930 89
imp 336 9931
imp 9932 89
imp 9933 89
all 9934
imp 9935 89
imp 9936 89
all 9937
imp 9938 89
imp 1050 9939
all 9940
imp 9941 89
imp 1046 9942
imp 9943 89
imp 9944 89
imp 371 9945
imp 9946 89
imp 9947 89
all 9948
imp 9949 89
imp 9950 89
all 9951
imp 9952 89
imp 9953 191
all 9954
spec 1188 127 4359
spec 9955 112 9956
spec 9920 1 9957
mp 7653 9958 4359
subst 4322 1 0 9959 4365
refl 9902
law 9961
subst 9905 0 1 9960 9962
+ 1 9899
= 9900 9964
= 1 17
imp 2353 831
all 9967
imp 9968 89
imp 2349 9969
imp 9970 89
imp 9971 89
imp 371 9972
imp 9973 89
imp 9974 89
all 9975
imp 9976 89
imp 9977 89
all 9978
imp 9979 89
imp 9980 1692
imp 2353 9939
all 9982
imp 9983 89
imp 2349 9984
imp 9985 89
imp 9986 89
imp 371 9987
imp 9988 89
imp 9989 89
all 9990
imp 9991 89
imp 9992 89
all 9993
imp 9994 89
imp 9995 1692
all 9996
spec 2370 127 4359
spec 9997 112 9998
spec 9981 5 9999
mp 9886 10000 4359
refl 5
law 10002
subst 9966 5 51 10001 10003
refl 9898
law 10005
subst 9965 51 5 10004 10006
subst 9901 9902 9887 9963 10007
= 1 9900
+ 51 0
add0 51
law 10011
= 9900 356
mul0 112
law 10014
subst 10013 9897 0 10015 10006
subst 9901 10010 51 10012 10016
subst 10009 9898 51 10017 10006
subst 9896 9898 9887 10008 10018
imp 2353 3799
all 10020
imp 10021 89
imp 2349 10022
imp 10023 89
imp 10024 89
imp 371 10025
imp 10026 89
imp 10027 89
all 10028
imp 10029 89
imp 10030 89
all 10031
imp 10032 89
imp 10033 1692
imp 6422 1152
imp 10035 89
imp 10036 89
all 10037
imp 10038 89
imp 10039 89
all 10040
imp 10041 89
imp 10042 668
imp 10043 89
imp 10044 89
imp 336 10045
imp 10046 89
imp 10047 89
all 10048
imp 10049 89
imp 10050 89
all 10051
imp 10052 89
imp 2353 10053
all 10054
imp 10055 89
imp 2349 10056
imp 10057 89
imp 10058 89
imp 371 10059
imp 10060 89
imp 10061 89
all 10062
imp 10063 89
imp 10064 89
all 10065
imp 10066 89
imp 10067 1692
all 10068
spec 2370 238 4359
spec 10069 112 10070
spec 10034 17 10071
mp 9860 10072 4359
subst 5811 51 9887 10019 10073
intro 10074
intro 10075
intro 10076
gen 10077
gen 10078
gen 10079
mp 9894 9895 10080
imp 6573 4755
imp 10082 89
imp 10083 89
all 10084
imp 10085 89
imp 10086 89
all 10087
imp 10088 89
imp 10089 668
imp 10090 89
imp 10091 89
imp 336 10092
imp 10093 89
imp 10094 89
all 10095
imp 10096 89
imp 10097 89
all 10098
imp 10099 89
imp 4722 10100
all 10101
imp 10102 89
imp 4718 10103
imp 10104 89
imp 10105 89
imp 371 10106
imp 10107 89
imp 10108 89
all 10109
imp 10110 89
imp 10111 89
all 10112
imp 10113 89
+ 2702 1
= 10115 846
imp 10116 89
all 10117
imp 10118 89
imp 10119 400
= 847 1051
imp 10121 89
all 10122
imp 10123 89
= 4798 710
= 169 3095
imp 10126 89
all 10127
imp 10128 89
imp 10129 449
all 10130
all 10131
* 6660 5
s 10133
= 453 10134
imp 10135 89
all 10136
imp 10137 89
* 1 10134
+ 10139 240
= 17 10140
imp 10141 89
all 10142
imp 10143 89
imp 10144 89
imp 10138 10145
imp 10146 89
imp 10147 89
imp 10132 10148
imp 10149 89
imp 10150 89
imp 424 10151
imp 10152 89
imp 10153 89
all 10154
imp 10155 89
imp 10156 89
all 10157
imp 10158 89
imp 10159 4826
imp 10160 89
imp 10161 89
imp 10125 10162
imp 10163 89
imp 10164 89
all 10165
imp 10166 89
imp 10167 89
all 10168
imp 10169 89
imp 10170 89
all 10171
imp 10172 89
imp 10173 89
all 10174
imp 10175 89
imp 10124 10176
imp 10177 89
imp 10120 10178
imp 10179 89
imp 10180 4877
imp 10181 89
imp 10182 89
all 10183
imp 10184 89
imp 10185 89
all 10186
imp 10187 89
imp 10188 8333
imp 10189 89
imp 10190 89
imp 10114 10191
imp 10192 89
imp 10193 89
all 10194
imp 10195 89
imp 10196 89
all 10197
imp 6422 4595
imp 10199 89
imp 10200 89
all 10201
imp 10202 89
imp 10203 89
all 10204
imp 10205 89
imp 10206 668
imp 10207 89
imp 10208 89
imp 336 10209
imp 10210 89
imp 10211 89
all 10212
imp 10213 89
imp 10214 89
all 10215
imp 10216 89
imp 4915 10217
all 10218
imp 10219 89
imp 4911 10220
imp 10221 89
imp 10222 89
imp 371 10223
imp 10224 89
imp 10225 89
all 10226
imp 10227 89
imp 10228 89
all 10229
imp 10230 89
imp 6728 5034
imp 10232 89
imp 10233 89
all 10234
imp 10235 89
imp 10236 89
all 10237
imp 10238 89
imp 10239 668
imp 10240 89
imp 10241 89
imp 336 10242
imp 10243 89
imp 10244 89
all 10245
imp 10246 89
imp 10247 89
all 10248
imp 10249 89
imp 4933 10250
all 10251
imp 10252 89
imp 2896 10253
imp 10254 89
imp 10255 89
imp 371 10256
imp 10257 89
imp 10258 89
all 10259
imp 10260 89
imp 10261 89
all 10262
imp 10263 89
+ 2769 1
= 10265 1870
imp 10266 89
all 10267
imp 10268 89
imp 10269 400
= 2403 394
imp 10271 89
all 10272
imp 10273 89
= 5077 867
= 169 731
imp 10276 89
all 10277
imp 10278 89
imp 10279 449
all 10280
all 10281
* 6814 5
s 10283
= 453 10284
imp 10285 89
all 10286
imp 10287 89
* 1 10284
+ 10289 240
= 17 10290
imp 10291 89
all 10292
imp 10293 89
imp 10294 89
imp 10288 10295
imp 10296 89
imp 10297 89
imp 10282 10298
imp 10299 89
imp 10300 89
imp 424 10301
imp 10302 89
imp 10303 89
all 10304
imp 10305 89
imp 10306 89
all 10307
imp 10308 89
imp 10309 5105
imp 10310 89
imp 10311 89
imp 10275 10312
imp 10313 89
imp 10314 89
all 10315
imp 10316 89
imp 10317 89
all 10318
imp 10319 89
imp 10320 89
all 10321
imp 10322 89
imp 10323 89
all 10324
imp 10325 89
imp 10274 10326
imp 10327 89
imp 10270 10328
imp 10329 89
imp 10330 5156
imp 10331 89
imp 10332 89
all 10333
imp 10334 89
imp 10335 89
all 10336
imp 10337 89
imp 10338 1018
imp 10339 89
imp 10340 89
imp 10264 10341
imp 10342 89
imp 10343 89
all 10344
imp 10345 89
imp 10346 89
all 10347
imp 10348 89
imp 10231 10349
imp 392 10100
all 10351
imp 10352 89
imp 388 10353
imp 10354 89
imp 10355 89
imp 371 10356
imp 10357 89
imp 10358 89
all 10359
imp 10360 89
imp 10361 89
all 10362
imp 10363 89
imp 6882 5290
imp 10365 89
imp 10366 89
all 10367
imp 10368 89
imp 10369 89
all 10370
imp 10371 89
imp 10372 668
imp 10373 89
imp 10374 89
imp 336 10375
imp 10376 89
imp 10377 89
all 10378
imp 10379 89
imp 10380 89
all 10381
imp 10382 89
imp 709 10383
all 10384
imp 10385 89
imp 705 10386
imp 10387 89
imp 10388 89
imp 371 10389
imp 10390 89
imp 10391 89
all 10392
imp 10393 89
imp 10394 89
all 10395
imp 10396 89
= 9762 525
imp 10398 89
all 10399
imp 10400 89
imp 10401 400
= 853 903
imp 10403 89
all 10404
imp 10405 89
= 858 2421
imp 9806 933
imp 10408 89
imp 10409 89
imp 10407 10410
imp 10411 89
imp 10412 89
all 10413
imp 10414 89
imp 10415 89
all 10416
imp 10417 89
imp 10418 89
all 10419
imp 10420 89
imp 10421 89
all 10422
imp 10423 89
imp 10406 10424
imp 10425 89
imp 10402 10426
imp 10427 89
imp 10428 5371
imp 10429 89
imp 10430 89
all 10431
imp 10432 89
imp 10433 89
all 10434
imp 10435 89
imp 10436 1018
imp 10437 89
imp 10438 89
imp 10397 10439
imp 10440 89
imp 10441 89
all 10442
imp 10443 89
imp 10444 89
all 10445
imp 10446 89
imp 10364 10447
all 10448
imp 6728 641
imp 10450 89
imp 10451 89
all 10452
imp 10453 89
imp 10454 89
all 10455
imp 10456 89
imp 10457 668
imp 10458 89
imp 10459 89
imp 336 10460
imp 10461 89
imp 10462 89
all 10463
imp 10464 89
imp 10465 89
all 10466
imp 10467 89
imp 392 10468
all 10469
imp 10470 89
imp 388 10471
imp 10472 89
imp 10473 89
imp 371 10474
imp 10475 89
imp 10476 89
all 10477
imp 10478 89
imp 10479 89
all 10480
imp 10481 89
imp 709 7093
all 10483
imp 10484 89
imp 705 10485
imp 10486 89
imp 10487 89
imp 371 10488
imp 10489 89
imp 10490 89
all 10491
imp 10492 89
imp 10493 89
all 10494
imp 10495 89
= 3713 525
imp 10497 89
all 10498
imp 10499 89
imp 10500 400
= 853 710
imp 10502 89
all 10503
imp 10504 89
= 858 1071
imp 3759 933
imp 10507 89
imp 10508 89
imp 10506 10509
imp 10510 89
imp 10511 89
all 10512
imp 10513 89
imp 10514 89
all 10515
imp 10516 89
imp 10517 89
all 10518
imp 10519 89
imp 10520 89
all 10521
imp 10522 89
imp 10505 10523
imp 10524 89
imp 10501 10525
imp 10526 89
imp 10527 1008
imp 10528 89
imp 10529 89
all 10530
imp 10531 89
imp 10532 89
all 10533
imp 10534 89
imp 10535 1018
imp 10536 89
imp 10537 89
imp 10496 10538
imp 10539 89
imp 10540 89
all 10541
imp 10542 89
imp 10543 89
all 10544
imp 10545 89
imp 10482 10546
all 10547
all 10548
spec 1033 241 4359
spec 10549 127 10550
spec 10449 261 10551
spec 10350 17 10552
mp 9715 10553 4359
+ 17 5757
= 112 10555
* 525 17
+ 112 10557
= 127 10558
imp 6014 8410
all 10560
imp 10561 89
imp 2717 10562
imp 10563 89
imp 10564 89
imp 371 10565
imp 10566 89
imp 10567 89
all 10568
imp 10569 89
imp 10570 89
all 10571
imp 10572 89
= 3076 1051
imp 10574 89
all 10575
imp 10576 89
imp 10577 400
= 1052 902
imp 10579 89
all 10580
imp 10581 89
+ 710 112
= 10583 1796
= 239 10134
imp 10585 89
all 10586
imp 10587 89
+ 10139 127
= 17 10589
imp 10590 89
all 10591
imp 10592 89
imp 10593 89
imp 10588 10594
imp 10595 89
imp 10596 89
imp 10132 10597
imp 10598 89
imp 10599 89
imp 424 10600
imp 10601 89
imp 10602 89
all 10603
imp 10604 89
imp 10605 89
all 10606
imp 10607 89
imp 10608 559
imp 10609 89
imp 10610 89
imp 3122 10611
imp 10612 89
imp 10613 89
imp 10584 10614
imp 10615 89
imp 10616 89
all 10617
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
imp 10582 10628
imp 10629 89
imp 10578 10630
imp 10631 89
imp 3533 3159
all 10633
all 10634
= 372 3539
imp 10636 89
all 10637
imp 10638 89
+ 3544 112
= 17 10640
imp 10641 89
all 10642
imp 10643 89
imp 10644 89
imp 10639 10645
imp 10646 89
imp 10647 89
imp 10635 10648
imp 10649 89
imp 10650 89
imp 424 10651
imp 10652 89
imp 10653 89
all 10654
imp 10655 89
imp 10656 89
all 10657
imp 10658 89
imp 10659 638
imp 10660 89
imp 10661 89
imp 10632 10662
imp 10663 89
imp 10664 89
all 10665
imp 10666 89
imp 10667 89
all 10668
imp 10669 89
= 240 8
imp 10671 89
imp 10670 10672
imp 10673 89
imp 10674 89
imp 10573 10675
imp 10676 89
imp 10677 89
all 10678
imp 10679 89
imp 10680 89
all 10681
= 3488 6259
imp 10683 89
all 10684
imp 10685 89
+ 6264 525
= 17 10687
imp 10688 89
all 10689
imp 10690 89
imp 10691 89
imp 10686 10692
imp 10693 89
imp 6276 7881
all 10695
imp 10696 89
imp 10694 10697
imp 10698 89
imp 10699 89
imp 371 10700
imp 10701 89
imp 10702 89
all 10703
imp 10704 89
imp 10705 89
all 10706
imp 10707 89
= 372 6338
imp 10709 89
all 10710
imp 10711 89
+ 6343 112
= 17 10713
imp 10714 89
all 10715
imp 10716 89
imp 10717 89
imp 10712 10718
imp 10719 89
imp 6355 8038
all 10721
imp 10722 89
imp 10720 10723
imp 10724 89
imp 10725 89
imp 371 10726
imp 10727 89
imp 10728 89
all 10729
imp 10730 89
imp 10731 89
all 10732
imp 10733 89
= 239 2771
imp 10735 89
all 10736
imp 10737 89
+ 2776 127
= 17 10739
imp 10740 89
all 10741
imp 10742 89
imp 10743 89
imp 10738 10744
imp 10745 89
imp 6791 8567
all 10747
imp 10748 89
imp 10746 10749
imp 10750 89
imp 10751 89
imp 371 10752
imp 10753 89
imp 10754 89
all 10755
imp 10756 89
imp 10757 89
all 10758
imp 10759 89
= 711 394
imp 10761 89
all 10762
imp 10763 89
imp 10764 400
= 395 483
imp 10766 89
all 10767
imp 10768 89
+ 867 112
= 10770 721
= 239 10284
imp 10772 89
all 10773
imp 10774 89
+ 10289 127
= 17 10776
imp 10777 89
all 10778
imp 10779 89
imp 10780 89
imp 10775 10781
imp 10782 89
imp 10783 89
imp 10282 10784
imp 10785 89
imp 10786 89
imp 424 10787
imp 10788 89
imp 10789 89
all 10790
imp 10791 89
imp 10792 89
all 10793
imp 10794 89
imp 10795 559
imp 10796 89
imp 10797 89
imp 758 10798
imp 10799 89
imp 10800 89
imp 10771 10801
imp 10802 89
imp 10803 89
all 10804
imp 10805 89
imp 10806 89
all 10807
imp 10808 89
imp 10809 89
all 10810
imp 10811 89
imp 10812 89
all 10813
imp 10814 89
imp 10769 10815
imp 10816 89
imp 10765 10817
imp 10818 89
= 169 2421
imp 10820 89
all 10821
imp 10822 89
imp 10823 795
all 10824
all 10825
* 3712 5
s 10827
= 372 10828
imp 10829 89
all 10830
imp 10831 89
* 1 10828
+ 10833 112
= 17 10834
imp 10835 89
all 10836
imp 10837 89
imp 10838 89
imp 10832 10839
imp 10840 89
imp 10841 89
imp 10826 10842
imp 10843 89
imp 10844 89
imp 424 10845
imp 10846 89
imp 10847 89
all 10848
imp 10849 89
imp 10850 89
all 10851
imp 10852 89
imp 10853 638
imp 10854 89
imp 10855 89
imp 10819 10856
imp 10857 89
imp 10858 89
all 10859
imp 10860 89
imp 10861 89
all 10862
imp 10863 89
imp 10864 1018
imp 10865 89
imp 10866 89
imp 10760 10867
imp 10868 89
imp 10869 89
all 10870
imp 10871 89
imp 10872 89
all 10873
imp 10874 89
imp 10734 10875
imp 392 8410
all 10877
imp 10878 89
imp 388 10879
imp 10880 89
imp 10881 89
imp 371 10882
imp 10883 89
imp 10884 89
all 10885
imp 10886 89
imp 10887 89
all 10888
imp 10889 89
imp 8750 6915
imp 10891 89
imp 10892 89
all 10893
imp 10894 89
imp 10895 89
all 10896
imp 10897 89
imp 10898 668
imp 10899 89
imp 10900 89
imp 336 10901
imp 10902 89
imp 10903 89
all 10904
imp 10905 89
imp 10906 89
all 10907
imp 10908 89
imp 709 10909
all 10910
imp 10911 89
imp 705 10912
imp 10913 89
imp 10914 89
imp 371 10915
imp 10916 89
imp 10917 89
all 10918
imp 10919 89
imp 10920 89
all 10921
imp 10922 89
imp 959 4578
all 10924
all 10925
imp 10926 994
imp 10927 89
imp 10928 89
imp 424 10929
imp 10930 89
imp 10931 89
all 10932
imp 10933 89
imp 10934 89
all 10935
imp 10936 89
imp 10937 638
imp 10938 89
imp 10939 89
imp 8814 10940
imp 10941 89
imp 10942 89
all 10943
imp 10944 89
imp 10945 89
all 10946
imp 10947 89
imp 10948 1018
imp 10949 89
imp 10950 89
imp 10923 10951
imp 10952 89
imp 10953 89
all 10954
imp 10955 89
imp 10956 89
all 10957
imp 10958 89
imp 10890 10959
all 10960
imp 7173 641
imp 10962 89
imp 10963 89
all 10964
imp 10965 89
imp 10966 89
all 10967
imp 10968 89
imp 10969 668
imp 10970 89
imp 10971 89
imp 336 10972
imp 10973 89
imp 10974 89
all 10975
imp 10976 89
imp 10977 89
all 10978
imp 10979 89
imp 392 10980
all 10981
imp 10982 89
imp 388 10983
imp 10984 89
imp 10985 89
imp 371 10986
imp 10987 89
imp 10988 89
all 10989
imp 10990 89
imp 10991 89
all 10992
imp 10993 89
+ 4953 1
= 10995 240
imp 10996 89
all 10997
imp 10998 89
imp 10999 400
= 402 3087
imp 11001 89
all 11002
imp 11003 89
= 408 5202
v n28
= 169 11006
imp 11007 89
all 11008
imp 11009 89
imp 11010 449
all 11011
all 11012
* 7018 5
s 11014
= 453 11015
imp 11016 89
all 11017
imp 11018 89
* 1 11015
+ 11020 240
= 17 11021
imp 11022 89
all 11023
imp 11024 89
imp 11025 89
imp 11019 11026
imp 11027 89
imp 11028 89
imp 11013 11029
imp 11030 89
imp 11031 89
imp 424 11032
imp 11033 89
imp 11034 89
all 11035
imp 11036 89
imp 11037 89
all 11038
imp 11039 89
imp 11040 562
imp 11041 89
imp 11042 89
imp 11005 11043
imp 11044 89
imp 11045 89
all 11046
imp 11047 89
imp 11048 89
all 11049
imp 11050 89
imp 11051 89
all 11052
imp 11053 89
imp 11054 89
all 11055
imp 11056 89
imp 11004 11057
imp 11058 89
imp 11000 11059
imp 11060 89
imp 11061 812
imp 11062 89
imp 11063 89
all 11064
imp 11065 89
imp 11066 89
all 11067
imp 11068 89
imp 11069 668
imp 11070 89
imp 11071 89
imp 336 11072
imp 11073 89
imp 11074 89
all 11075
imp 11076 89
imp 11077 89
all 11078
imp 11079 89
imp 709 11080
all 11081
imp 11082 89
imp 705 11083
imp 11084 89
imp 11085 89
imp 371 11086
imp 11087 89
imp 11088 89
all 11089
imp 11090 89
imp 11091 89
all 11092
imp 11093 89
= 5191 525
imp 11095 89
all 11096
imp 11097 89
imp 11098 400
= 853 1796
imp 11100 89
all 11101
imp 11102 89
= 858 1063
imp 5236 933
imp 11105 89
imp 11106 89
imp 11104 11107
imp 11108 89
imp 11109 89
all 11110
imp 11111 89
imp 11112 89
all 11113
imp 11114 89
imp 11115 89
all 11116
imp 11117 89
imp 11118 89
all 11119
imp 11120 89
imp 11103 11121
imp 11122 89
imp 11099 11123
imp 11124 89
imp 11125 1008
imp 11126 89
imp 11127 89
all 11128
imp 11129 89
imp 11130 89
all 11131
imp 11132 89
imp 11133 1018
imp 11134 89
imp 11135 89
imp 11094 11136
imp 11137 89
imp 11138 89
all 11139
imp 11140 89
imp 11141 89
all 11142
imp 11143 89
imp 10994 11144
all 11145
all 11146
spec 1033 608 4359
spec 11147 525 11148
spec 10961 241 11149
spec 10876 112 11150
mp 10708 11151 4359
* 608 112
+ 127 11153
= 240 11154
* 407 127
+ 240 11156
= 525 11157
= 7 483
imp 11159 89
all 11160
imp 11161 89
imp 11162 10909
all 11163
imp 11164 89
imp 918 11165
imp 11166 89
imp 11167 89
imp 371 11168
imp 11169 89
imp 11170 89
all 11171
imp 11172 89
imp 11173 89
all 11174
imp 11175 89
imp 9251 400
imp 9283 559
imp 11178 89
imp 11179 89
imp 4980 11180
imp 11181 89
imp 11182 89
imp 9259 11183
imp 11184 89
imp 11185 89
all 11186
imp 11187 89
imp 11188 89
all 11189
imp 11190 89
imp 11191 89
all 11192
imp 11193 89
imp 11194 89
all 11195
imp 11196 89
imp 9257 11197
imp 11198 89
imp 11177 11199
imp 11200 89
imp 9132 638
imp 11202 89
imp 11203 89
imp 11201 11204
imp 11205 89
imp 11206 89
all 11207
imp 11208 89
imp 11209 89
all 11210
imp 11211 89
= 525 8
imp 11213 89
imp 11212 11214
imp 11215 89
imp 11216 89
imp 11176 11217
imp 11218 89
imp 11219 89
all 11220
imp 11221 89
imp 11222 89
all 11223
= 1784 2704
imp 11225 89
all 11226
imp 11227 89
+ 2709 608
= 17 11229
imp 11230 89
all 11231
imp 11232 89
imp 11233 89
imp 11228 11234
imp 11235 89
imp 11236 10562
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
imp 5141 10749
imp 11248 89
imp 11249 89
imp 371 11250
imp 11251 89
imp 11252 89
all 11253
imp 11254 89
imp 11255 89
all 11256
imp 11257 89
= 7 409
imp 11259 89
all 11260
imp 11261 89
* 5 5202
s 11263
+ 11264 1
= 11265 435
imp 11266 89
all 11267
imp 11268 89
+ 440 11263
= 127 11270
imp 11271 89
all 11272
imp 11273 89
imp 11274 89
imp 11269 11275
imp 11276 89
imp 307 11277
imp 588 11278
all 11279
all 11280
imp 11281 625
imp 11282 89
imp 11283 89
imp 424 11284
imp 11285 89
imp 11286 89
all 11287
imp 11288 89
imp 11289 89
all 11290
imp 11291 89
imp 11292 638
imp 11293 89
imp 11294 89
imp 11061 11295
imp 11296 89
imp 11297 89
all 11298
imp 11299 89
imp 11300 89
all 11301
imp 11302 89
imp 11303 668
imp 11304 89
imp 11305 89
imp 336 11306
imp 11307 89
imp 11308 89
all 11309
imp 11310 89
imp 11311 89
all 11312
imp 11313 89
imp 11262 11314
all 11315
imp 11316 89
imp 7762 11317
imp 11318 89
imp 11319 89
imp 371 11320
imp 11321 89
imp 11322 89
all 11323
imp 11324 89
imp 11325 89
all 11326
imp 11327 89
imp 9172 638
imp 11329 89
imp 11330 89
imp 9394 11331
imp 11332 89
imp 11333 89
all 11334
imp 11335 89
imp 11336 89
all 11337
imp 11338 89
imp 11339 1018
imp 11340 89
imp 11341 89
imp 11328 11342
imp 11343 89
imp 11344 89
all 11345
imp 11346 89
imp 11347 89
all 11348
imp 11349 89
imp 11258 11350
imp 392 10909
all 11352
imp 11353 89
imp 388 11354
imp 11355 89
imp 11356 89
imp 371 11357
imp 11358 89
imp 11359 89
all 11360
imp 11361 89
imp 11362 89
all 11363
imp 11364 89
+ 3724 1
= 11366 240
imp 11367 89
all 11368
imp 11369 89
imp 11370 400
= 402 723
imp 11372 89
all 11373
imp 11374 89
= 408 5437
v n29
= 169 11377
imp 11378 89
all 11379
imp 11380 89
imp 11381 449
all 11382
all 11383
s 8695
* 11385 5
s 11386
= 453 11387
imp 11388 89
all 11389
imp 11390 89
* 1 11387
+ 11392 240
= 17 11393
imp 11394 89
all 11395
imp 11396 89
imp 11397 89
imp 11391 11398
imp 11399 89
imp 11400 89
imp 11384 11401
imp 11402 89
imp 11403 89
imp 424 11404
imp 11405 89
imp 11406 89
all 11407
imp 11408 89
imp 11409 89
all 11410
imp 11411 89
imp 11412 562
imp 11413 89
imp 11414 89
imp 11376 11415
imp 11416 89
imp 11417 89
all 11418
imp 11419 89
imp 11420 89
all 11421
imp 11422 89
imp 11423 89
all 11424
imp 11425 89
imp 11426 89
all 11427
imp 11428 89
imp 11375 11429
imp 11430 89
imp 11371 11431
imp 11432 89
* 5 5437
s 11434
+ 11435 1
= 11436 435
imp 11437 89
all 11438
imp 11439 89
+ 440 11434
= 127 11441
imp 11442 89
all 11443
imp 11444 89
imp 11445 89
imp 11440 11446
imp 11447 89
imp 307 11448
imp 588 11449
all 11450
all 11451
imp 11452 625
imp 11453 89
imp 11454 89
imp 424 11455
imp 11456 89
imp 11457 89
all 11458
imp 11459 89
imp 11460 89
all 11461
imp 11462 89
imp 11463 638
imp 11464 89
imp 11465 89
imp 11433 11466
imp 11467 89
imp 11468 89
all 11469
imp 11470 89
imp 11471 89
all 11472
imp 11473 89
imp 11474 668
imp 11475 89
imp 11476 89
imp 336 11477
imp 11478 89
imp 11479 89
all 11480
imp 11481 89
imp 11482 89
all 11483
imp 11484 89
imp 709 11485
all 11486
imp 11487 89
imp 705 11488
imp 11489 89
imp 11490 89
imp 371 11491
imp 11492 89
imp 11493 89
all 11494
imp 11495 89
imp 11496 89
all 11497
imp 11498 89
= 5426 525
imp 11500 89
all 11501
imp 11502 89
imp 11503 400
= 853 721
imp 11505 89
all 11506
imp 11507 89
= 858 425
imp 5472 933
imp 11510 89
imp 11511 89
imp 11509 11512
imp 11513 89
imp 11514 89
all 11515
imp 11516 89
imp 11517 89
all 11518
imp 11519 89
imp 11520 89
all 11521
imp 11522 89
imp 11523 89
all 11524
imp 11525 89
imp 11508 11526
imp 11527 89
imp 11504 11528
imp 11529 89
imp 959 5017
all 11531
all 11532
imp 11533 994
imp 11534 89
imp 11535 89
imp 424 11536
imp 11537 89
imp 11538 89
all 11539
imp 11540 89
imp 11541 89
all 11542
imp 11543 89
imp 11544 638
imp 11545 89
imp 11546 89
imp 11530 11547
imp 11548 89
imp 11549 89
all 11550
imp 11551 89
imp 11552 89
all 11553
imp 11554 89
imp 11555 1018
imp 11556 89
imp 11557 89
imp 11499 11558
imp 11559 89
imp 11560 89
all 11561
imp 11562 89
imp 11563 89
all 11564
imp 11565 89
imp 11365 11566
all 11567
imp 11061 641
imp 11569 89
imp 11570 89
all 11571
imp 11572 89
imp 11573 89
all 11574
imp 11575 89
imp 11576 668
imp 11577 89
imp 11578 89
imp 336 11579
imp 11580 89
imp 11581 89
all 11582
imp 11583 89
imp 11584 89
all 11585
imp 11586 89
imp 392 11587
all 11588
imp 11589 89
imp 388 11590
imp 11591 89
imp 11592 89
imp 371 11593
imp 11594 89
imp 11595 89
all 11596
imp 11597 89
imp 11598 89
all 11599
imp 11600 89
+ 5445 1
= 11602 240
imp 11603 89
all 11604
imp 11605 89
imp 11606 400
= 402 4945
imp 11608 89
all 11609
imp 11610 89
= 408 6135
v n30
= 169 11613
imp 11614 89
all 11615
imp 11616 89
imp 11617 449
all 11618
all 11619
s 11006
* 11621 5
s 11622
= 453 11623
imp 11624 89
all 11625
imp 11626 89
* 1 11623
+ 11628 240
= 17 11629
imp 11630 89
all 11631
imp 11632 89
imp 11633 89
imp 11627 11634
imp 11635 89
imp 11636 89
imp 11620 11637
imp 11638 89
imp 11639 89
imp 424 11640
imp 11641 89
imp 11642 89
all 11643
imp 11644 89
imp 11645 89
all 11646
imp 11647 89
imp 11648 562
imp 11649 89
imp 11650 89
imp 11612 11651
imp 11652 89
imp 11653 89
all 11654
imp 11655 89
imp 11656 89
all 11657
imp 11658 89
imp 11659 89
all 11660
imp 11661 89
imp 11662 89
all 11663
imp 11664 89
imp 11611 11665
imp 11666 89
imp 11607 11667
imp 11668 89
imp 11669 812
imp 11670 89
imp 11671 89
all 11672
imp 11673 89
imp 11674 89
all 11675
imp 11676 89
imp 11677 668
imp 11678 89
imp 11679 89
imp 336 11680
imp 11681 89
imp 11682 89
all 11683
imp 11684 89
imp 11685 89
all 11686
imp 11687 89
imp 709 11688
all 11689
imp 11690 89
imp 705 11691
imp 11692 89
imp 11693 89
imp 371 11694
imp 11695 89
imp 11696 89
all 11697
imp 11698 89
imp 11699 89
all 11700
imp 11701 89
= 6124 525
imp 11703 89
all 11704
imp 11705 89
imp 11706 400
= 853 454
imp 11708 89
all 11709
imp 11710 89
= 858 3087
imp 6170 933
imp 11713 89
imp 11714 89
imp 11712 11715
imp 11716 89
imp 11717 89
all 11718
imp 11719 89
imp 11720 89
all 11721
imp 11722 89
imp 11723 89
all 11724
imp 11725 89
imp 11726 89
all 11727
imp 11728 89
imp 11711 11729
imp 11730 89
imp 11707 11731
imp 11732 89
imp 11733 1008
imp 11734 89
imp 11735 89
all 11736
imp 11737 89
imp 11738 89
all 11739
imp 11740 89
imp 11741 1018
imp 11742 89
imp 11743 89
imp 11702 11744
imp 11745 89
imp 11746 89
all 11747
imp 11748 89
imp 11749 89
all 11750
imp 11751 89
imp 11601 11752
all 11753
all 11754
spec 1033 584 4359
spec 11755 407 11756
spec 11568 608 11757
spec 11351 127 11758
mp 11247 11759 4359
* 584 240
+ 525 11761
= 608 11762
* 955 525
+ 608 11764
= 407 11765
= 584 1
+ 525 240
= 11768 1
* 955 5
+ 112 11770
+ 11771 127
* 393 17
+ 127 11773
+ 11774 240
= 11775 1
+ 17 6996
+ 11771 11777
* 393 5
+ 112 11779
+ 11774 11780
= 11781 1
* 955 8
+ 8845 11783
* 393 18
+ 2540 11785
= 11786 1
+ 608 11783
+ 407 11785
* 393 1
+ 407 11790
= 11789 11791
= 1 608
refl 525
law 11794
subst 11793 525 8 4359 11795
refl 11788
law 11797
subst 11792 8 525 11796 11798
+ 1 11785
= 11786 11800
= 1 407
refl 608
law 11803
subst 11802 608 8845 4359 11804
refl 11784
law 11806
subst 11801 8845 608 11805 11807
subst 11787 11788 11765 11799 11808
* 1 955
+ 17 112
+ 3241 11811
+ 11810 11812
= 1 11786
+ 11810 3241
+ 11811 11815
+ 112 127
* 17 393
+ 960 11818
+ 11817 11819
= 11820 1
+ 3241 112
+ 11810 11822
+ 17 11823
+ 11818 127
+ 960 11825
+ 112 11826
= 11827 1
+ 17 11822
+ 11810 11829
+ 112 11825
+ 960 11831
+ 960 1
= 11832 11833
+ 11818 1
+ 112 11835
+ 11818 113
= 11836 11837
+ 127 8
+ 5 128
= 11839 11840
all 11841
spec 34 17 4359
spec 11842 3241 11843
spec 11838 112 11844
refl 11830
law 11846
subst 11834 11829 11812 11845 11847
+ 112 11833
+ 960 113
= 11849 11850
spec 11842 11810 11843
spec 11851 11822 11852
subst 11828 11830 11813 11848 11853
+ 112 11815
+ 17 11855
+ 127 11819
+ 112 11857
= 11858 113
= 11857 1
+ 112 3241
+ 11810 11861
+ 127 11818
+ 960 11863
= 11864 11833
+ 1 127
= 128 11866
spec 15 112 4359
spec 11867 3241 11868
refl 11862
law 11870
subst 11865 11861 11822 11869 11871
+ 127 11833
+ 960 128
= 11873 11874
+ 240 8
+ 5 402
= 11876 11877
all 11878
spec 34 112 4359
spec 11879 11810 11880
spec 11875 3241 11881
subst 11860 11862 11823 11872 11882
refl 11856
law 11884
subst 11859 11855 11823 11883 11885
+ 11817 1
+ 112 128
= 11887 11888
+ 5813 1
= 11890 11839
all 11891
spec 23 17 4359
spec 11892 112 11893
spec 11889 11815 11894
subst 11821 11856 11824 11886 11895
subst 11821 11824 11813 11854 11896
+ 11811 11783
+ 11817 11785
= 11899 11887
= 11785 1
* 955 13
+ 5 17
* 393 11903
= 11904 1
+ 6996 11770
+ 11779 11773
= 11907 1
+ 11810 11770
+ 960 11773
= 11910 11833
* 1 393
= 11790 11912
spec 66 955 4359
spec 11913 5 11914
refl 11909
law 11916
subst 11911 11770 3241 11915 11917
+ 1 11773
= 11907 11919
spec 11913 1 11914
refl 11906
law 11922
subst 11920 6996 11810 11921 11923
subst 11908 11909 11815 11918 11924
* 393 8
+ 11779 11790
= 11926 11927
* 902 8
* 902 5
* 902 1
+ 11930 11931
= 11929 11932
all 11933
spec 74 955 4359
spec 11934 1 11935
spec 11928 5 11936
subst 11905 11906 11815 11925 11937
= 11785 11790
= 25 42
spec 15 5 4359
spec 11940 1 11941
refl 11783
law 11943
subst 11939 8 13 11942 11944
subst 11901 11902 11815 11938 11945
refl 11898
law 11947
subst 11900 11783 11815 11946 11948
spec 11867 17 11868
subst 11801 8845 11811 11950 11807
subst 11787 11898 11816 11949 11951
subst 11787 11816 11813 11897 11952
subst 11814 11784 11813 11953 11807
+ 11810 17
+ 11822 11955
+ 960 112
+ 11825 11957
= 11958 1
+ 11810 11811
+ 3241 11960
+ 11818 11833
+ 960 11835
= 11962 11963
* 112 902
+ 11965 8
+ 11965 1
+ 5 11967
= 11966 11968
all 11969
spec 34 3241 4359
spec 11970 11810 11971
spec 11964 11811 11972
+ 112 11955
+ 3241 11974
+ 127 11957
+ 11818 11976
= 11977 11835
= 11976 1
+ 11810 8845
+ 960 2540
= 11981 11833
refl 11980
law 11983
subst 11982 8845 11811 11950 11984
spec 11875 17 11881
subst 11979 11980 11960 11985 11986
refl 11975
law 11988
subst 11978 11974 11960 11987 11989
+ 11825 1
+ 11818 128
= 11991 11992
+ 11965 5
+ 11994 1
= 11995 11966
all 11996
spec 23 3241 4359
spec 11997 112 11998
spec 11993 11955 11999
subst 11959 11975 11961 11990 12000
subst 11959 11961 11813 11973 12001
+ 11822 11777
+ 11825 11780
= 12004 11991
= 11780 1
+ 17 11810
= 113 8848
spec 15 17 4359
spec 12008 11810 12009
= 11780 113
refl 11777
law 12012
subst 12011 6996 11810 11921 12013
subst 12006 12007 11955 12010 12014
refl 12003
law 12016
subst 12005 11777 11955 12015 12017
+ 1 11780
= 11781 12019
= 11774 1
= 11774 128
refl 11771
law 12023
subst 12022 11770 3241 11915 12024
subst 12021 11861 11822 11869 12025
refl 11778
law 12027
subst 12020 11771 11822 12026 12028
subst 11782 12003 11956 12018 12029
subst 11782 11956 11813 12002 12030
subst 11782 11813 11784 11954 12031
subst 11782 11784 11765 11809 12032
+ 11774 1
= 11775 12034
= 4934 903
imp 12036 89
all 12037
imp 12038 89
imp 12039 400
= 3076 409
imp 12041 89
all 12042
imp 12043 89
+ 2421 112
= 12045 454
= 239 9781
imp 12047 89
all 12048
imp 12049 89
+ 9786 127
= 17 12051
imp 12052 89
all 12053
imp 12054 89
imp 12055 89
imp 12050 12056
imp 12057 89
imp 12058 89
imp 9779 12059
imp 12060 89
imp 12061 89
imp 424 12062
imp 12063 89
imp 12064 89
all 12065
imp 12066 89
imp 12067 89
all 12068
imp 12069 89
imp 12070 559
imp 12071 89
imp 12072 89
imp 4980 12073
imp 12074 89
imp 12075 89
imp 12046 12076
imp 12077 89
imp 12078 89
all 12079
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
imp 12044 12090
imp 12091 89
imp 12040 12092
imp 12093 89
imp 3498 4578
all 12095
all 12096
= 372 3504
imp 12098 89
all 12099
imp 12100 89
+ 3509 112
= 17 12102
imp 12103 89
all 12104
imp 12105 89
imp 12106 89
imp 12101 12107
imp 12108 89
imp 12109 89
imp 12097 12110
imp 12111 89
imp 12112 89
imp 424 12113
imp 12114 89
imp 12115 89
all 12116
imp 12117 89
imp 12118 89
all 12119
imp 12120 89
imp 12121 3624
imp 12122 89
imp 12123 89
imp 12094 12124
imp 12125 89
imp 12126 89
all 12127
imp 12128 89
imp 12129 89
all 12130
imp 12131 89
= 6356 903
imp 12133 89
all 12134
imp 12135 89
imp 12136 400
= 3076 867
imp 12138 89
all 12139
imp 12140 89
= 12045 455
imp 6401 12073
imp 12143 89
imp 12144 89
imp 12142 12145
imp 12146 89
imp 12147 89
all 12148
imp 12149 89
imp 12150 89
all 12151
imp 12152 89
imp 12153 89
all 12154
imp 12155 89
imp 12156 89
all 12157
imp 12158 89
imp 12141 12159
imp 12160 89
imp 12137 12161
imp 12162 89
= 525 59
imp 12164 89
imp 12121 12165
imp 12166 89
imp 12167 89
imp 12163 12168
imp 12169 89
imp 12170 89
all 12171
imp 12172 89
imp 12173 89
all 12174
imp 12175 89
= 6507 710
imp 12177 89
all 12178
imp 12179 89
imp 12180 400
= 711 2421
imp 12182 89
all 12183
imp 12184 89
+ 1071 112
= 12186 3095
= 239 3734
imp 12188 89
all 12189
imp 12190 89
+ 3739 127
= 17 12192
imp 12193 89
all 12194
imp 12195 89
imp 12196 89
imp 12191 12197
imp 12198 89
imp 12199 89
imp 3731 12200
imp 12201 89
imp 12202 89
imp 424 12203
imp 12204 89
imp 12205 89
all 12206
imp 12207 89
imp 12208 89
all 12209
imp 12210 89
imp 12211 559
imp 12212 89
imp 12213 89
imp 6552 12214
imp 12215 89
imp 12216 89
imp 12187 12217
imp 12218 89
imp 12219 89
all 12220
imp 12221 89
imp 12222 89
all 12223
imp 12224 89
imp 12225 89
all 12226
imp 12227 89
imp 12228 89
all 12229
imp 12230 89
imp 12185 12231
imp 12232 89
imp 12181 12233
imp 12234 89
imp 4083 4738
all 12236
all 12237
= 372 4089
imp 12239 89
all 12240
imp 12241 89
+ 4094 112
= 17 12243
imp 12244 89
all 12245
imp 12246 89
imp 12247 89
imp 12242 12248
imp 12249 89
imp 12250 89
imp 12238 12251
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
= 608 59
imp 12263 89
imp 12262 12264
imp 12265 89
imp 12266 89
imp 12235 12267
imp 12268 89
imp 12269 89
all 12270
imp 12271 89
imp 12272 89
all 12273
imp 12274 89
= 5191 710
imp 12276 89
all 12277
imp 12278 89
imp 12279 400
= 711 1796
imp 12281 89
all 12282
imp 12283 89
= 12186 1063
imp 5236 12214
imp 12286 89
imp 12287 89
imp 12285 12288
imp 12289 89
imp 12290 89
all 12291
imp 12292 89
imp 12293 89
all 12294
imp 12295 89
imp 12296 89
all 12297
imp 12298 89
imp 12299 89
all 12300
imp 12301 89
imp 12284 12302
imp 12303 89
imp 12280 12304
imp 12305 89
= 240 59
imp 12307 89
imp 12262 12308
imp 12309 89
imp 12310 89
imp 12306 12311
imp 12312 89
imp 12313 89
all 12314
imp 12315 89
imp 12316 89
all 12317
imp 12318 89
+ 112 11790
= 240 12320
imp 11339 12321
imp 12319 12322
imp 12275 12323
= 6661 867
imp 12325 89
all 12326
imp 12327 89
imp 12328 400
= 4934 1071
imp 12330 89
all 12331
imp 12332 89
+ 455 112
= 12334 731
= 239 6376
imp 12336 89
all 12337
imp 12338 89
+ 6381 127
= 17 12340
imp 12341 89
all 12342
imp 12343 89
imp 12344 89
imp 12339 12345
imp 12346 89
imp 12347 89
imp 6373 12348
imp 12349 89
imp 12350 89
imp 424 12351
imp 12352 89
imp 12353 89
all 12354
imp 12355 89
imp 12356 89
all 12357
imp 12358 89
imp 12359 559
imp 12360 89
imp 12361 89
imp 6707 12362
imp 12363 89
imp 12364 89
imp 12335 12365
imp 12366 89
imp 12367 89
all 12368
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
imp 12333 12379
imp 12380 89
imp 12329 12381
imp 12382 89
imp 10129 5017
all 12384
all 12385
= 372 10134
imp 12387 89
all 12388
imp 12389 89
+ 10139 112
= 17 12391
imp 12392 89
all 12393
imp 12394 89
imp 12395 89
imp 12390 12396
imp 12397 89
imp 12398 89
imp 12386 12399
imp 12400 89
imp 12401 89
imp 424 12402
imp 12403 89
imp 12404 89
all 12405
imp 12406 89
imp 12407 89
all 12408
imp 12409 89
= 407 59
imp 12411 89
imp 12410 12412
imp 12413 89
imp 12414 89
imp 12383 12415
imp 12416 89
imp 12417 89
all 12418
imp 12419 89
imp 12420 89
all 12421
imp 12422 89
= 5426 867
imp 12424 89
all 12425
imp 12426 89
imp 12427 400
= 4934 721
imp 12429 89
all 12430
imp 12431 89
= 12334 425
imp 5472 12362
imp 12434 89
imp 12435 89
imp 12433 12436
imp 12437 89
imp 12438 89
all 12439
imp 12440 89
imp 12441 89
all 12442
imp 12443 89
imp 12444 89
all 12445
imp 12446 89
imp 12447 89
all 12448
imp 12449 89
imp 12432 12450
imp 12451 89
imp 12428 12452
imp 12453 89
imp 12410 3668
imp 12455 89
imp 12456 89
imp 12454 12457
imp 12458 89
imp 12459 89
all 12460
imp 12461 89
imp 12462 89
all 12463
imp 12464 89
= 5426 409
imp 12466 89
all 12467
imp 12468 89
imp 12469 400
+ 409 1
= 12471 721
imp 12472 89
all 12473
imp 12474 89
+ 454 112
= 12476 425
= 239 4955
imp 12478 89
all 12479
imp 12480 89
+ 4960 127
= 17 12482
imp 12483 89
all 12484
imp 12485 89
imp 12486 89
imp 12481 12487
imp 12488 89
imp 12489 89
imp 4952 12490
imp 12491 89
imp 12492 89
imp 424 12493
imp 12494 89
imp 12495 89
all 12496
imp 12497 89
imp 12498 89
all 12499
imp 12500 89
imp 12501 559
imp 12502 89
imp 12503 89
imp 5472 12504
imp 12505 89
imp 12506 89
imp 12477 12507
imp 12508 89
imp 12509 89
all 12510
imp 12511 89
imp 12512 89
all 12513
imp 12514 89
imp 12515 89
all 12516
imp 12517 89
imp 12518 89
all 12519
imp 12520 89
imp 12475 12521
imp 12522 89
imp 12470 12523
imp 12524 89
imp 1067 5017
all 12526
all 12527
= 372 1073
imp 12529 89
all 12530
imp 12531 89
+ 1078 112
= 17 12533
imp 12534 89
all 12535
imp 12536 89
imp 12537 89
imp 12532 12538
imp 12539 89
imp 12540 89
imp 12528 12541
imp 12542 89
imp 12543 89
imp 424 12544
imp 12545 89
imp 12546 89
all 12547
imp 12548 89
imp 12549 89
all 12550
imp 12551 89
imp 12552 638
imp 12553 89
imp 12554 89
imp 12525 12555
imp 12556 89
imp 12557 89
all 12558
imp 12559 89
imp 12560 89
all 12561
imp 12562 89
+ 5 11931
= 525 12564
imp 12563 12565
imp 12465 12566
imp 12423 12567
all 12568
= 6815 2421
imp 12570 89
all 12571
imp 12572 89
imp 12573 400
= 5191 455
imp 12575 89
all 12576
imp 12577 89
+ 3095 112
= 12579 4953
= 239 6527
imp 12581 89
all 12582
imp 12583 89
+ 6532 127
= 17 12585
imp 12586 89
all 12587
imp 12588 89
imp 12589 89
imp 12584 12590
imp 12591 89
imp 12592 89
imp 6524 12593
imp 12594 89
imp 12595 89
imp 424 12596
imp 12597 89
imp 12598 89
all 12599
imp 12600 89
imp 12601 89
all 12602
imp 12603 89
imp 12604 559
imp 12605 89
imp 12606 89
imp 6861 12607
imp 12608 89
imp 12609 89
imp 12580 12610
imp 12611 89
imp 12612 89
all 12613
imp 12614 89
imp 12615 89
all 12616
imp 12617 89
imp 12618 89
all 12619
imp 12620 89
imp 12621 89
all 12622
imp 12623 89
imp 12578 12624
imp 12625 89
imp 12574 12626
imp 12627 89
imp 10279 5273
all 12629
all 12630
= 372 10284
imp 12632 89
all 12633
imp 12634 89
+ 10289 112
= 17 12636
imp 12637 89
all 12638
imp 12639 89
imp 12640 89
imp 12635 12641
imp 12642 89
imp 12643 89
imp 12631 12644
imp 12645 89
imp 12646 89
imp 424 12647
imp 12648 89
imp 12649 89
all 12650
imp 12651 89
imp 12652 89
all 12653
imp 12654 89
imp 12655 3624
imp 12656 89
imp 12657 89
imp 12628 12658
imp 12659 89
imp 12660 89
all 12661
imp 12662 89
imp 12663 89
all 12664
imp 12665 89
= 6124 2421
imp 12667 89
all 12668
imp 12669 89
imp 12670 400
= 5191 454
imp 12672 89
all 12673
imp 12674 89
= 12579 3087
imp 6170 12607
imp 12677 89
imp 12678 89
imp 12676 12679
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
imp 12690 89
all 12691
imp 12692 89
imp 12675 12693
imp 12694 89
imp 12671 12695
imp 12696 89
imp 12655 3668
imp 12698 89
imp 12699 89
imp 12697 12700
imp 12701 89
imp 12702 89
all 12703
imp 12704 89
imp 12705 89
all 12706
imp 12707 89
= 6124 1796
imp 12709 89
all 12710
imp 12711 89
imp 12712 400
+ 1796 1
= 12714 454
imp 12715 89
all 12716
imp 12717 89
+ 1063 112
= 12719 3087
= 239 5211
imp 12721 89
all 12722
imp 12723 89
+ 5216 127
= 17 12725
imp 12726 89
all 12727
imp 12728 89
imp 12729 89
imp 12724 12730
imp 12731 89
imp 12732 89
imp 5209 12733
imp 12734 89
imp 12735 89
imp 424 12736
imp 12737 89
imp 12738 89
all 12739
imp 12740 89
imp 12741 89
all 12742
imp 12743 89
imp 12744 559
imp 12745 89
imp 12746 89
imp 6170 12747
imp 12748 89
imp 12749 89
imp 12720 12750
imp 12751 89
imp 12752 89
all 12753
imp 12754 89
imp 12755 89
all 12756
imp 12757 89
imp 12758 89
all 12759
imp 12760 89
imp 12761 89
all 12762
imp 12763 89
imp 12718 12764
imp 12765 89
imp 12713 12766
imp 12767 89
imp 429 5273
all 12769
all 12770
= 372 457
imp 12772 89
all 12773
imp 12774 89
+ 462 112
= 17 12776
imp 12777 89
all 12778
imp 12779 89
imp 12780 89
imp 12775 12781
imp 12782 89
imp 12783 89
imp 12771 12784
imp 12785 89
imp 12786 89
imp 424 12787
imp 12788 89
imp 12789 89
all 12790
imp 12791 89
imp 12792 89
all 12793
imp 12794 89
imp 12795 638
imp 12796 89
imp 12797 89
imp 12768 12798
imp 12799 89
imp 12800 89
all 12801
imp 12802 89
imp 12803 89
all 12804
imp 12805 89
* 483 1
+ 5 12807
= 17 12808
imp 12806 12809
imp 12708 12810
imp 12666 12811
all 12812
all 12813
= 7006 526
imp 12815 89
all 12816
imp 12817 89
imp 12818 400
= 3488 3095
imp 12820 89
all 12821
imp 12822 89
= 3493 3724
imp 7053 3567
imp 12825 89
imp 12826 89
imp 12824 12827
imp 12828 89
imp 12829 89
all 12830
imp 12831 89
imp 12832 89
all 12833
imp 12834 89
imp 12835 89
all 12836
imp 12837 89
imp 12838 89
all 12839
imp 12840 89
imp 12823 12841
imp 12842 89
imp 12819 12843
imp 12844 89
imp 3592 6058
all 12846
all 12847
imp 12848 3611
imp 12849 89
imp 12850 89
imp 424 12851
imp 12852 89
imp 12853 89
all 12854
imp 12855 89
imp 12856 89
all 12857
imp 12858 89
imp 12859 3624
imp 12860 89
imp 12861 89
imp 12845 12862
imp 12863 89
imp 12864 89
all 12865
imp 12866 89
imp 12867 89
all 12868
imp 12869 89
= 7108 526
imp 12871 89
all 12872
imp 12873 89
imp 12874 400
= 3488 1063
imp 12876 89
all 12877
imp 12878 89
= 3493 723
imp 7152 3567
imp 12881 89
imp 12882 89
imp 12880 12883
imp 12884 89
imp 12885 89
all 12886
imp 12887 89
imp 12888 89
all 12889
imp 12890 89
imp 12891 89
all 12892
imp 12893 89
imp 12894 89
all 12895
imp 12896 89
imp 12879 12897
imp 12898 89
imp 12875 12899
imp 12900 89
imp 12859 3668
imp 12902 89
imp 12903 89
imp 12901 12904
imp 12905 89
imp 12906 89
all 12907
imp 12908 89
imp 12909 89
all 12910
imp 12911 89
= 7108 525
imp 12913 89
all 12914
imp 12915 89
imp 12916 400
= 853 1063
imp 12918 89
all 12919
imp 12920 89
= 858 723
imp 7152 933
imp 12923 89
imp 12924 89
imp 12922 12925
imp 12926 89
imp 12927 89
all 12928
imp 12929 89
imp 12930 89
all 12931
imp 12932 89
imp 12933 89
all 12934
imp 12935 89
imp 12936 89
all 12937
imp 12938 89
imp 12921 12939
imp 12940 89
imp 12917 12941
imp 12942 89
imp 959 6058
all 12944
all 12945
imp 12946 994
imp 12947 89
imp 12948 89
imp 424 12949
imp 12950 89
imp 12951 89
all 12952
imp 12953 89
imp 12954 89
all 12955
imp 12956 89
imp 12957 638
imp 12958 89
imp 12959 89
imp 12943 12960
imp 12961 89
imp 12962 89
all 12963
imp 12964 89
imp 12965 89
all 12966
imp 12967 89
* 409 1
+ 5 12969
= 17 12970
imp 12968 12971
imp 12912 12972
imp 12870 12973
all 12974
all 12975
all 12976
+ 3732 1
= 12978 526
imp 12979 89
all 12980
imp 12981 89
imp 12982 400
= 3488 731
imp 12984 89
all 12985
imp 12986 89
= 3493 5445
= 169 11385
imp 12989 89
all 12990
imp 12991 89
imp 12992 449
all 12993
all 12994
s 6826
* 12996 5
s 12997
= 453 12998
imp 12999 89
all 13000
imp 13001 89
* 1 12998
+ 13003 240
= 17 13004
imp 13005 89
all 13006
imp 13007 89
imp 13008 89
imp 13002 13009
imp 13010 89
imp 13011 89
imp 12995 13012
imp 13013 89
imp 13014 89
imp 424 13015
imp 13016 89
imp 13017 89
all 13018
imp 13019 89
imp 13020 89
all 13021
imp 13022 89
imp 13023 3567
imp 13024 89
imp 13025 89
imp 12988 13026
imp 13027 89
imp 13028 89
all 13029
imp 13030 89
imp 13031 89
all 13032
imp 13033 89
imp 13034 89
all 13035
imp 13036 89
imp 13037 89
all 13038
imp 13039 89
imp 12987 13040
imp 13041 89
imp 12983 13042
imp 13043 89
imp 13044 3627
imp 13045 89
imp 13046 89
all 13047
imp 13048 89
imp 13049 89
all 13050
imp 13051 89
= 8684 526
imp 13053 89
all 13054
imp 13055 89
imp 13056 400
= 3488 425
imp 13058 89
all 13059
imp 13060 89
= 3493 4945
imp 8729 3567
imp 13063 89
imp 13064 89
imp 13062 13065
imp 13066 89
imp 13067 89
all 13068
imp 13069 89
imp 13070 89
all 13071
imp 13072 89
imp 13073 89
all 13074
imp 13075 89
imp 13076 89
all 13077
imp 13078 89
imp 13061 13079
imp 13080 89
imp 13057 13081
imp 13082 89
imp 13083 3671
imp 13084 89
imp 13085 89
all 13086
imp 13087 89
imp 13088 89
all 13089
imp 13090 89
= 8684 525
imp 13092 89
all 13093
imp 13094 89
imp 13095 400
= 853 425
imp 13097 89
all 13098
imp 13099 89
= 858 4945
imp 8729 933
imp 13102 89
imp 13103 89
imp 13101 13104
imp 13105 89
imp 13106 89
all 13107
imp 13108 89
imp 13109 89
all 13110
imp 13111 89
imp 13112 89
all 13113
imp 13114 89
imp 13115 89
all 13116
imp 13117 89
imp 13100 13118
imp 13119 89
imp 13096 13120
imp 13121 89
imp 13122 1008
imp 13123 89
imp 13124 89
all 13125
imp 13126 89
imp 13127 89
all 13128
imp 13129 89
imp 13130 3682
imp 13091 13131
imp 13052 13132
all 13133
all 13134
all 13135
all 13136
spec 3690 393 4359
spec 13137 955 13138
spec 12977 584 13139
spec 12814 127 13140
spec 12569 17 13141
spec 12324 1 13142
mp 12176 13143 4359
mp 12132 13144 4359
mp 11212 13145 4359
refl 11772
law 13147
subst 12035 127 11777 13146 13148
subst 11776 11778 11765 12033 13149
+ 1 240
= 11768 13151
= 3488 3539
imp 13153 89
all 13154
imp 13155 89
+ 3544 525
= 17 13157
imp 13158 89
all 13159
imp 13160 89
imp 13161 89
imp 13156 13162
imp 13163 89
= 7 710
imp 13165 89
all 13166
imp 13167 89
imp 13168 10909
all 13169
imp 13170 89
imp 13164 13171
imp 13172 89
imp 13173 89
imp 371 13174
imp 13175 89
imp 13176 89
all 13177
imp 13178 89
imp 13179 89
all 13180
imp 13181 89
= 847 3539
imp 13183 89
all 13184
imp 13185 89
+ 3544 407
= 17 13187
imp 13188 89
all 13189
imp 13190 89
imp 13191 89
imp 13186 13192
imp 13193 89
= 12978 240
imp 13195 89
all 13196
imp 13197 89
imp 13198 400
= 402 731
imp 13200 89
all 13201
imp 13202 89
= 408 5445
imp 13023 562
imp 13205 89
imp 13206 89
imp 13204 13207
imp 13208 89
imp 13209 89
all 13210
imp 13211 89
imp 13212 89
all 13213
imp 13214 89
imp 13215 89
all 13216
imp 13217 89
imp 13218 89
all 13219
imp 13220 89
imp 13203 13221
imp 13222 89
imp 13199 13223
imp 13224 89
imp 13225 6915
imp 13226 89
imp 13227 89
all 13228
imp 13229 89
imp 13230 89
all 13231
imp 13232 89
imp 13233 668
imp 13234 89
imp 13235 89
imp 336 13236
imp 13237 89
imp 13238 89
all 13239
imp 13240 89
imp 13241 89
all 13242
imp 13243 89
imp 13168 13244
all 13245
imp 13246 89
imp 13194 13247
imp 13248 89
imp 13249 89
imp 371 13250
imp 13251 89
imp 13252 89
all 13253
imp 13254 89
imp 13255 89
all 13256
imp 13257 89
= 2403 10828
imp 13259 89
all 13260
imp 13261 89
+ 10833 584
= 17 13263
imp 13264 89
all 13265
imp 13266 89
imp 13267 89
imp 13262 13268
imp 13269 89
= 7 867
imp 13271 89
all 13272
imp 13273 89
+ 6374 1
= 13275 240
imp 13276 89
all 13277
imp 13278 89
imp 13279 400
= 402 4953
imp 13281 89
all 13282
imp 13283 89
= 408 6143
= 169 11621
imp 13286 89
all 13287
imp 13288 89
imp 13289 449
all 13290
all 13291
s 7018
* 13293 5
s 13294
= 453 13295
imp 13296 89
all 13297
imp 13298 89
* 1 13295
+ 13300 240
= 17 13301
imp 13302 89
all 13303
imp 13304 89
imp 13305 89
imp 13299 13306
imp 13307 89
imp 13308 89
imp 13292 13309
imp 13310 89
imp 13311 89
imp 424 13312
imp 13313 89
imp 13314 89
all 13315
imp 13316 89
imp 13317 89
all 13318
imp 13319 89
imp 13320 562
imp 13321 89
imp 13322 89
imp 13285 13323
imp 13324 89
imp 13325 89
all 13326
imp 13327 89
imp 13328 89
all 13329
imp 13330 89
imp 13331 89
all 13332
imp 13333 89
imp 13334 89
all 13335
imp 13336 89
imp 13284 13337
imp 13338 89
imp 13280 13339
imp 13340 89
imp 13341 11295
imp 13342 89
imp 13343 89
all 13344
imp 13345 89
imp 13346 89
all 13347
imp 13348 89
imp 13349 668
imp 13350 89
imp 13351 89
imp 336 13352
imp 13353 89
imp 13354 89
all 13355
imp 13356 89
imp 13357 89
all 13358
imp 13359 89
imp 13274 13360
all 13361
imp 13362 89
imp 13270 13363
imp 13364 89
imp 13365 89
imp 371 13366
imp 13367 89
imp 13368 89
all 13369
imp 13370 89
imp 13371 89
all 13372
imp 13373 89
= 1784 10828
imp 13375 89
all 13376
imp 13377 89
+ 10833 608
= 17 13379
imp 13380 89
all 13381
imp 13382 89
imp 13383 89
imp 13378 13384
imp 13385 89
imp 13274 11314
all 13387
imp 13388 89
imp 13386 13389
imp 13390 89
imp 13391 89
imp 371 13392
imp 13393 89
imp 13394 89
all 13395
imp 13396 89
imp 13397 89
all 13398
imp 13399 89
imp 9038 11317
imp 13401 89
imp 13402 89
imp 371 13403
imp 13404 89
imp 13405 89
all 13406
imp 13407 89
imp 13408 89
all 13409
imp 13410 89
+ 127 11790
= 525 13412
imp 13411 13413
imp 13400 13414
imp 13374 13415
= 1052 3504
imp 13417 89
all 13418
imp 13419 89
+ 3509 955
= 17 13421
imp 13422 89
all 13423
imp 13424 89
imp 13425 89
imp 13420 13426
imp 13427 89
= 7 2421
imp 13429 89
all 13430
imp 13431 89
+ 6525 1
= 13433 240
imp 13434 89
all 13435
imp 13436 89
imp 13437 400
= 402 3724
imp 13439 89
all 13440
imp 13441 89
= 408 6672
s 11377
= 169 13444
imp 13445 89
all 13446
imp 13447 89
imp 13448 449
all 13449
all 13450
s 11385
* 13452 5
s 13453
= 453 13454
imp 13455 89
all 13456
imp 13457 89
* 1 13454
+ 13459 240
= 17 13460
imp 13461 89
all 13462
imp 13463 89
imp 13464 89
imp 13458 13465
imp 13466 89
imp 13467 89
imp 13451 13468
imp 13469 89
imp 13470 89
imp 424 13471
imp 13472 89
imp 13473 89
all 13474
imp 13475 89
imp 13476 89
all 13477
imp 13478 89
imp 13479 562
imp 13480 89
imp 13481 89
imp 13443 13482
imp 13483 89
imp 13484 89
all 13485
imp 13486 89
imp 13487 89
all 13488
imp 13489 89
imp 13490 89
all 13491
imp 13492 89
imp 13493 89
all 13494
imp 13495 89
imp 13442 13496
imp 13497 89
imp 13438 13498
imp 13499 89
imp 13500 11466
imp 13501 89
imp 13502 89
all 13503
imp 13504 89
imp 13505 89
all 13506
imp 13507 89
imp 13508 668
imp 13509 89
imp 13510 89
imp 336 13511
imp 13512 89
imp 13513 89
all 13514
imp 13515 89
imp 13516 89
all 13517
imp 13518 89
imp 13432 13519
all 13520
imp 13521 89
imp 13428 13522
imp 13523 89
imp 13524 89
imp 371 13525
imp 13526 89
imp 13527 89
all 13528
imp 13529 89
imp 13530 89
all 13531
imp 13532 89
imp 13432 11485
all 13534
imp 13535 89
imp 4811 13536
imp 13537 89
imp 13538 89
imp 371 13539
imp 13540 89
imp 13541 89
all 13542
imp 13543 89
imp 13544 89
all 13545
imp 13546 89
= 7 1796
imp 13548 89
all 13549
imp 13550 89
imp 13551 11485
all 13552
imp 13553 89
imp 9120 13554
imp 13555 89
imp 13556 89
imp 371 13557
imp 13558 89
imp 13559 89
all 13560
imp 13561 89
imp 13562 89
all 13563
imp 13564 89
= 608 12564
imp 13565 13566
imp 13547 13567
imp 13533 13568
all 13569
= 7 1071
imp 13571 89
all 13572
imp 13573 89
+ 6680 1
= 13575 240
imp 13576 89
all 13577
imp 13578 89
imp 13579 400
= 402 5445
imp 13581 89
all 13582
imp 13583 89
= 408 6826
s 11613
= 169 13586
imp 13587 89
all 13588
imp 13589 89
imp 13590 449
all 13591
all 13592
s 11621
* 13594 5
s 13595
= 453 13596
imp 13597 89
all 13598
imp 13599 89
* 1 13596
+ 13601 240
= 17 13602
imp 13603 89
all 13604
imp 13605 89
imp 13606 89
imp 13600 13607
imp 13608 89
imp 13609 89
imp 13593 13610
imp 13611 89
imp 13612 89
imp 424 13613
imp 13614 89
imp 13615 89
all 13616
imp 13617 89
imp 13618 89
all 13619
imp 13620 89
imp 13621 562
imp 13622 89
imp 13623 89
imp 13585 13624
imp 13625 89
imp 13626 89
all 13627
imp 13628 89
imp 13629 89
all 13630
imp 13631 89
imp 13632 89
all 13633
imp 13634 89
imp 13635 89
all 13636
imp 13637 89
imp 13584 13638
imp 13639 89
imp 13580 13640
imp 13641 89
* 5 6135
s 13643
+ 13644 1
= 13645 435
imp 13646 89
all 13647
imp 13648 89
+ 440 13643
= 127 13650
imp 13651 89
all 13652
imp 13653 89
imp 13654 89
imp 13649 13655
imp 13656 89
imp 307 13657
imp 588 13658
all 13659
all 13660
imp 13661 625
imp 13662 89
imp 13663 89
imp 424 13664
imp 13665 89
imp 13666 89
all 13667
imp 13668 89
imp 13669 89
all 13670
imp 13671 89
imp 13672 638
imp 13673 89
imp 13674 89
imp 13642 13675
imp 13676 89
imp 13677 89
all 13678
imp 13679 89
imp 13680 89
all 13681
imp 13682 89
imp 13683 668
imp 13684 89
imp 13685 89
imp 336 13686
imp 13687 89
imp 13688 89
all 13689
imp 13690 89
imp 13691 89
all 13692
imp 13693 89
imp 13574 13694
all 13695
imp 13696 89
imp 4102 13697
imp 13698 89
imp 13699 89
imp 371 13700
imp 13701 89
imp 13702 89
all 13703
imp 13704 89
imp 13705 89
all 13706
imp 13707 89
imp 11669 13675
imp 13709 89
imp 13710 89
all 13711
imp 13712 89
imp 13713 89
all 13714
imp 13715 89
imp 13716 668
imp 13717 89
imp 13718 89
imp 336 13719
imp 13720 89
imp 13721 89
all 13722
imp 13723 89
imp 13724 89
all 13725
imp 13726 89
imp 13574 13727
all 13728
imp 13729 89
imp 5090 13730
imp 13731 89
imp 13732 89
imp 371 13733
imp 13734 89
imp 13735 89
all 13736
imp 13737 89
imp 13738 89
all 13739
imp 13740 89
= 7 721
imp 13742 89
all 13743
imp 13744 89
imp 13745 13727
all 13746
imp 13747 89
imp 9160 13748
imp 13749 89
imp 13750 89
imp 371 13751
imp 13752 89
imp 13753 89
all 13754
imp 13755 89
imp 13756 89
all 13757
imp 13758 89
imp 13759 12809
imp 13741 13760
imp 13708 13761
all 13762
all 13763
spec 13764 240 4359
spec 13570 112 13765
spec 13416 5 13766
mp 13258 13767 4359
mp 13182 13768 4359
mp 11176 13769 4359
refl 2797
law 13771
subst 13152 240 11771 13770 13772
subst 11769 11772 11765 13150 13773
subst 11767 2797 11765 13774 4359
intro 13775
mp 11213 4359 4359
intro 13777
intro 13778
mp 11215 4359 13779
intro 13780
dne 13781
mp 11213 13776 13782
intro 13783
mp 11212 4359 4359
intro 13785
intro 13786
mp 11215 4359 13787
intro 13788
dne 13789
mp 11212 13784 13790
intro 13791
mp 11216 4359 4359
intro 13793
intro 13794
mp 11218 4359 13795
intro 13796
dne 13797
mp 11216 13792 13798
intro 13799
mp 11176 4359 4359
intro 13801
intro 13802
mp 11218 4359 13803
intro 13804
dne 13805
mp 11176 13800 13806
intro 13807
mp 11219 13808 4359
mp 11766 4359 13809
intro 13810
gen 13811
mp 11221 4359 13812
intro 13813
dne 13814
mp 11763 4359 13815
intro 13816
gen 13817
mp 11224 11760 13818
intro 13819
dne 13820
intro 13821
mp 10671 4359 4359
intro 13823
intro 13824
mp 10673 4359 13825
intro 13826
dne 13827
mp 10671 13822 13828
intro 13829
mp 10670 4359 4359
intro 13831
intro 13832
mp 10673 4359 13833
intro 13834
dne 13835
mp 10670 13830 13836
intro 13837
mp 10674 4359 4359
intro 13839
intro 13840
mp 10676 4359 13841
intro 13842
dne 13843
mp 10674 13838 13844
intro 13845
mp 10573 4359 4359
intro 13847
intro 13848
mp 10676 4359 13849
intro 13850
dne 13851
mp 10573 13846 13852
intro 13853
mp 10677 13854 4359
mp 11158 4359 13855
intro 13856
gen 13857
mp 10679 4359 13858
intro 13859
dne 13860
mp 11155 4359 13861
intro 13862
gen 13863
mp 10682 11152 13864
intro 13865
dne 13866
intro 13867
mp 10189 4359 9590
intro 13869
dne 13870
mp 8332 13868 13871
intro 13872
mp 10188 4359 4359
intro 13874
intro 13875
mp 10189 4359 13876
intro 13877
dne 13878
mp 10188 13873 13879
intro 13880
mp 10190 4359 4359
intro 13882
intro 13883
mp 10192 4359 13884
intro 13885
dne 13886
mp 10190 13881 13887
intro 13888
mp 10114 4359 4359
intro 13890
intro 13891
mp 10192 4359 13892
intro 13893
dne 13894
mp 10114 13889 13895
intro 13896
mp 10193 13897 4359
mp 10559 4359 13898
intro 13899
gen 13900
mp 10195 4359 13901
intro 13902
dne 13903
mp 10556 4359 13904
intro 13905
gen 13906
mp 10198 10554 13907
intro 13908
dne 13909
intro 13910
intro 13911
intro 13912
gen 13913
gen 13914
gen 13915
intro 13916
gen 13917
mp 9749 10081 13918
gen 13919
gen 13920
mp 3859 9689 13921
intro 13922
= 1052 846
imp 13924 89
all 13925
imp 13926 89
imp 13927 400
= 847 955
imp 13929 89
all 13930
imp 13931 89
= 4798 483
imp 1098 4826
imp 13934 89
imp 13935 89
imp 13933 13936
imp 13937 89
imp 13938 89
all 13939
imp 13940 89
imp 13941 89
all 13942
imp 13943 89
imp 13944 89
all 13945
imp 13946 89
imp 13947 89
all 13948
imp 13949 89
imp 13932 13950
imp 13951 89
imp 13928 13952
imp 13953 89
imp 4874 12308
imp 13955 89
imp 13956 89
imp 13954 13957
imp 13958 89
imp 13959 89
all 13960
imp 13961 89
imp 13962 89
all 13963
imp 8511 12165
imp 13965 89
imp 13966 89
imp 8484 13967
imp 13968 89
imp 13969 89
all 13970
imp 13971 89
imp 13972 89
all 13973
* 240 127
* 525 240
= 13976 1
+ 5 112
* 13978 127
+ 17 127
* 13980 240
= 13981 1
* 112 127
* 5 127
+ 13983 13984
* 127 240
* 17 240
+ 13986 13987
= 13988 1
+ 1313 13984
+ 9064 13987
= 13991 1
* 5 11810
+ 1313 13993
* 17 960
+ 9064 13995
= 13996 1
* 955 59
+ 1313 13998
* 393 69
+ 9064 14000
= 14001 1
+ 608 13998
+ 407 14000
= 14004 11791
subst 11793 525 59 4359 11795
refl 14003
law 14007
subst 14005 59 525 14006 14008
+ 1 14000
= 14001 14010
subst 11802 608 1313 4359 11804
refl 13999
law 14013
subst 14011 1313 608 14012 14014
subst 14002 14003 11765 14009 14015
* 1 3241
+ 14017 9067
= 1 14001
+ 9067 14017
+ 13983 1
+ 1 13983
= 14021 14022
spec 15 9067 4359
spec 14023 14017 14024
+ 9067 13998
+ 13983 14000
= 14027 14021
= 14000 1
* 955 64
* 393 9066
= 14031 1
* 1 11770
* 5 11773
= 14034 59
refl 14033
law 14036
subst 14035 11770 3241 11915 14037
* 11810 5
* 960 1
* 5 11790
= 14040 14041
spec 86 1 4359
spec 85 955 14043
spec 14042 5 14044
* 6996 5
* 11779 17
* 1 17
= 14047 14048
refl 14046
law 14050
subst 14049 6996 11810 11921 14051
= 1 14047
* 11779 1
* 393 59
= 14054 14055
* 11930 1
* 902 59
= 14057 14058
all 14059
spec 86 955 4359
spec 14060 1 14061
spec 14056 5 14062
subst 14053 14046 14030 14063 14051
subst 14032 14046 14039 14052 14064
subst 14032 14039 14033 14045 14065
subst 14032 14033 14017 14038 14066
= 14000 11790
= 70 14048
spec 66 5 4359
spec 14069 1 14070
refl 13998
law 14072
subst 14068 59 64 14071 14073
subst 14029 14030 14017 14067 14074
refl 14026
law 14076
subst 14028 13998 14017 14075 14077
* 1 127
= 3680 14079
spec 66 112 4359
spec 14080 17 14081
subst 14011 1313 9067 14082 14014
subst 14002 14026 14020 14078 14083
subst 14002 14020 14018 14025 14084
subst 14019 13999 14018 14085 14014
+ 9067 13993
+ 13983 13995
= 14088 14021
= 13995 1
* 64 955
* 9066 1
* 5 70
= 14092 14093
spec 85 5 14043
spec 14094 955 14095
* 59 955
* 69 393
= 14098 11912
refl 14097
law 14100
subst 14099 59 64 14071 14101
= 1 14098
* 148 1
* 112 59
= 14104 14105
all 14106
spec 86 5 4359
spec 14107 1 14108
spec 84 955 14109
subst 14103 14097 13993 14110 14101
subst 14090 14097 14091 14102 14111
subst 14090 14091 14017 14096 14112
refl 14087
law 14114
subst 14089 13993 14017 14113 14115
+ 1 13995
= 13996 14117
refl 13994
law 14119
subst 14118 1313 9067 14082 14120
subst 13997 14087 14020 14116 14121
subst 13997 14020 14018 14025 14122
subst 13997 14018 13999 14086 14123
subst 13997 13999 11765 14016 14124
+ 9064 70
= 13991 14126
= 1784 3539
imp 14128 89
all 14129
imp 14130 89
+ 3544 608
= 17 14132
imp 14133 89
all 14134
imp 14135 89
imp 14136 89
imp 14131 14137
imp 14138 89
imp 14139 89
imp 10635 14140
imp 14141 89
imp 14142 89
imp 424 14143
imp 14144 89
imp 14145 89
all 14146
imp 14147 89
imp 14148 89
all 14149
imp 14150 89
imp 9026 7763
imp 14152 89
imp 14153 89
imp 424 14154
imp 14155 89
imp 14156 89
all 14157
imp 14158 89
imp 14159 89
all 14160
imp 14161 89
= 1 960
imp 10853 14163
imp 14162 14164
imp 9084 7920
imp 14166 89
imp 14167 89
imp 424 14168
imp 14169 89
imp 14170 89
all 14171
imp 14172 89
imp 14173 89
all 14174
imp 14175 89
= 1 2470
imp 12121 14177
imp 14176 14178
all 14179
imp 1710 4738
all 14181
all 14182
imp 14183 1767
imp 14184 89
imp 14185 89
imp 424 14186
imp 14187 89
imp 14188 89
all 14189
imp 14190 89
imp 14191 89
all 14192
imp 14193 89
imp 3445 4738
all 14195
all 14196
imp 14197 3461
imp 14198 89
imp 14199 89
imp 424 14200
imp 14201 89
imp 14202 89
all 14203
imp 14204 89
imp 14205 89
all 14206
imp 14207 89
= 1 1120
imp 14208 14209
imp 14194 14210
all 14211
all 14212
spec 3479 955 4359
spec 14213 584 14214
spec 14180 1 14215
spec 14165 127 14216
mp 8511 14217 4359
mp 14151 14218 4359
refl 13990
law 14220
subst 14127 127 11810 14219 14221
subst 13992 13994 11765 14125 14222
+ 3680 13987
= 13988 14224
= 453 3539
imp 14226 89
all 14227
imp 14228 89
+ 3544 240
= 17 14230
imp 14231 89
all 14232
imp 14233 89
imp 14234 89
imp 14229 14235
imp 14236 89
imp 14237 89
imp 10635 14238
imp 14239 89
imp 14240 89
imp 424 14241
imp 14242 89
imp 14243 89
all 14244
imp 14245 89
imp 14246 89
all 14247
imp 14248 89
= 847 10828
imp 14250 89
all 14251
imp 14252 89
+ 10833 407
= 17 14254
imp 14255 89
all 14256
imp 14257 89
imp 14258 89
imp 14253 14259
imp 14260 89
imp 14261 89
imp 10826 14262
imp 14263 89
imp 14264 89
imp 424 14265
imp 14266 89
imp 14267 89
all 14268
imp 14269 89
imp 14270 89
all 14271
imp 14272 89
imp 10853 5723
imp 14273 14274
imp 12097 4812
imp 14276 89
imp 14277 89
imp 424 14278
imp 14279 89
imp 14280 89
all 14281
imp 14282 89
imp 14283 89
all 14284
imp 14285 89
imp 12121 104
imp 14286 14287
all 14288
imp 14183 1729
imp 14290 89
imp 14291 89
imp 424 14292
imp 14293 89
imp 14294 89
all 14295
imp 14296 89
imp 14297 89
all 14298
imp 14299 89
imp 14300 104
imp 14194 14301
all 14302
all 14303
spec 3440 955 4359
spec 14304 1870 14305
spec 14289 127 14306
spec 14275 17 14307
mp 14151 14308 4359
mp 14249 14309 4359
refl 13985
law 14311
subst 14225 127 17 14310 14312
subst 13989 13990 11765 14223 14313
+ 13984 13983
= 1 13988
+ 13986 1
+ 1 13986
= 14317 14318
spec 15 13983 4359
spec 14319 13984 14320
subst 14316 13985 14315 14321 14312
* 13980 1
+ 70 3680
= 14323 14324
* 135 1
+ 1234 59
= 14326 14327
all 14328
spec 80 5 4359
spec 14329 112 14330
spec 14325 127 14331
subst 13982 14315 13985 14322 14332
subst 13982 13985 11765 14314 14333
* 1 240
= 13976 14335
imp 10577 9216
imp 10608 9223
imp 14338 89
imp 14339 89
imp 3122 14340
imp 14341 89
imp 14342 89
imp 10584 14343
imp 14344 89
imp 14345 89
all 14346
imp 14347 89
imp 14348 89
all 14349
imp 14350 89
imp 14351 89
all 14352
imp 14353 89
imp 14354 89
all 14355
imp 14356 89
imp 10582 14357
imp 14358 89
imp 14337 14359
imp 14360 89
= 9762 1051
imp 14362 89
all 14363
imp 14364 89
= 240 0
imp 14365 14366
= 1052 903
imp 14368 89
all 14369
imp 14370 89
= 10583 2421
* 59 584
= 14373 17
imp 14374 89
imp 553 14375
imp 14376 89
imp 14377 89
imp 10608 14378
imp 14379 89
imp 14380 89
imp 9806 14381
imp 14382 89
imp 14383 89
imp 14372 14384
imp 14385 89
imp 14386 89
all 14387
imp 14388 89
imp 14389 89
all 14390
imp 14391 89
imp 14392 89
all 14393
imp 14394 89
imp 14395 89
all 14396
imp 14397 89
imp 14371 14398
imp 14399 89
imp 14367 14400
imp 14401 89
= 3713 394
imp 14403 89
all 14404
imp 14405 89
= 525 0
imp 14406 14407
= 395 710
imp 14409 89
all 14410
imp 14411 89
= 10770 1071
= 14097 17
imp 14414 89
imp 553 14415
imp 14416 89
imp 14417 89
imp 10795 14418
imp 14419 89
imp 14420 89
imp 3759 14421
imp 14422 89
imp 14423 89
imp 14413 14424
imp 14425 89
imp 14426 89
all 14427
imp 14428 89
imp 14429 89
all 14430
imp 14431 89
imp 14432 89
all 14433
imp 14434 89
imp 14435 89
all 14436
imp 14437 89
imp 14412 14438
imp 14439 89
imp 14408 14440
imp 14441 89
imp 8967 3348
imp 8999 3355
imp 14444 89
imp 14445 89
imp 758 14446
imp 14447 89
imp 14448 89
imp 8975 14449
imp 14450 89
imp 14451 89
all 14452
imp 14453 89
imp 14454 89
all 14455
imp 14456 89
imp 14457 89
all 14458
imp 14459 89
imp 14460 89
all 14461
imp 14462 89
imp 8973 14463
imp 14464 89
imp 14443 14465
imp 14466 89
imp 10764 191
imp 10795 1947
imp 14469 89
imp 14470 89
imp 758 14471
imp 14472 89
imp 14473 89
imp 10771 14474
imp 14475 89
imp 14476 89
all 14477
imp 14478 89
imp 14479 89
all 14480
imp 14481 89
imp 14482 89
all 14483
imp 14484 89
imp 14485 89
all 14486
imp 14487 89
imp 10769 14488
imp 14489 89
imp 14468 14490
imp 14491 89
= 525 25
imp 14492 14493
imp 14467 14494
imp 14442 14495
= 608 0
imp 12136 14497
* 59 393
= 14499 17
imp 14500 89
imp 553 14501
imp 14502 89
imp 14503 89
imp 12070 14504
imp 14505 89
imp 14506 89
imp 6401 14507
imp 14508 89
imp 14509 89
imp 12142 14510
imp 14511 89
imp 14512 89
all 14513
imp 14514 89
imp 14515 89
all 14516
imp 14517 89
imp 14518 89
all 14519
imp 14520 89
imp 14521 89
all 14522
imp 14523 89
imp 12141 14524
imp 14525 89
imp 14498 14526
imp 14527 89
imp 12039 191
imp 12070 1947
imp 14530 89
imp 14531 89
imp 4980 14532
imp 14533 89
imp 14534 89
imp 12046 14535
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
imp 14546 89
all 14547
imp 14548 89
imp 12044 14549
imp 14550 89
imp 14529 14551
imp 14552 89
= 608 8
imp 14553 14554
imp 11201 14555
imp 14528 14556
all 14557
imp 12180 3348
imp 12211 3355
imp 14560 89
imp 14561 89
imp 6552 14562
imp 14563 89
imp 14564 89
imp 12187 14565
imp 14566 89
imp 14567 89
all 14568
imp 14569 89
imp 14570 89
all 14571
imp 14572 89
imp 14573 89
all 14574
imp 14575 89
imp 14576 89
all 14577
imp 14578 89
imp 12185 14579
imp 14580 89
imp 14559 14581
imp 14582 89
imp 12279 191
imp 12211 1947
imp 14585 89
imp 14586 89
imp 5236 14587
imp 14588 89
imp 14589 89
imp 12285 14590
imp 14591 89
imp 14592 89
all 14593
imp 14594 89
imp 14595 89
all 14596
imp 14597 89
imp 14598 89
all 14599
imp 14600 89
imp 14601 89
all 14602
imp 14603 89
imp 12284 14604
imp 14605 89
imp 14584 14606
imp 14607 89
imp 14608 1017
imp 9394 14609
imp 14583 14610
all 14611
all 14612
= 6661 238
imp 14614 89
all 14615
imp 14616 89
imp 14617 3348
= 239 1071
imp 14619 89
all 14620
imp 14621 89
= 2693 731
imp 6707 3358
imp 14624 89
imp 14625 89
imp 14623 14626
imp 14627 89
imp 14628 89
all 14629
imp 14630 89
imp 14631 89
all 14632
imp 14633 89
imp 14634 89
all 14635
imp 14636 89
imp 14637 89
all 14638
imp 14639 89
imp 14622 14640
imp 14641 89
imp 14618 14642
imp 14643 89
= 5426 127
imp 14645 89
all 14646
imp 14647 89
imp 14648 400
= 128 721
imp 14650 89
all 14651
imp 14652 89
= 2634 425
imp 5472 2662
imp 14655 89
imp 14656 89
imp 14654 14657
imp 14658 89
imp 14659 89
all 14660
imp 14661 89
imp 14662 89
all 14663
imp 14664 89
imp 14665 89
all 14666
imp 14667 89
imp 14668 89
all 14669
imp 14670 89
imp 14653 14671
imp 14672 89
imp 14649 14673
imp 14674 89
= 5426 238
imp 14676 89
all 14677
imp 14678 89
imp 14679 191
= 239 721
imp 14681 89
all 14682
imp 14683 89
= 2693 425
imp 5472 2732
imp 14686 89
imp 14687 89
imp 14685 14688
imp 14689 89
imp 14690 89
all 14691
imp 14692 89
imp 14693 89
all 14694
imp 14695 89
imp 14696 89
all 14697
imp 14698 89
imp 14699 89
all 14700
imp 14701 89
imp 14684 14702
imp 14703 89
imp 14680 14704
imp 14705 89
imp 14706 1017
imp 14675 14707
imp 14644 14708
all 14709
all 14710
all 14711
spec 3386 393 4359
spec 14712 584 14713
spec 14613 240 14714
spec 14558 5 14715
spec 14496 112 14716
mp 14402 14717 4359
mp 8484 14718 4359
mp 14361 14719 4359
refl 13975
law 14721
subst 14336 240 13978 14720 14722
subst 13977 13979 11765 14334 14723
subst 11767 13975 11765 14724 4359
intro 14725
mp 12164 4359 4359
intro 14727
intro 14728
mp 13965 4359 14729
intro 14730
dne 14731
mp 12164 14726 14732
intro 14733
mp 8511 4359 4359
intro 14735
intro 14736
mp 13965 4359 14737
intro 14738
dne 14739
mp 8511 14734 14740
intro 14741
mp 13966 4359 4359
intro 14743
intro 14744
mp 13968 4359 14745
intro 14746
dne 14747
mp 13966 14742 14748
intro 14749
mp 8484 4359 4359
intro 14751
intro 14752
mp 13968 4359 14753
intro 14754
dne 14755
mp 8484 14750 14756
intro 14757
mp 13969 14758 4359
mp 11766 4359 14759
intro 14760
gen 14761
mp 13971 4359 14762
intro 14763
dne 14764
mp 11763 4359 14765
intro 14766
gen 14767
mp 13974 4359 14768
intro 14769
dne 14770
intro 14771
mp 12307 4359 4359
intro 14773
intro 14774
mp 13955 4359 14775
intro 14776
dne 14777
mp 12307 14772 14778
intro 14779
mp 4874 4359 4359
intro 14781
intro 14782
mp 13955 4359 14783
intro 14784
dne 14785
mp 4874 14780 14786
intro 14787
mp 13956 4359 4359
intro 14789
intro 14790
mp 13958 4359 14791
intro 14792
dne 14793
mp 13956 14788 14794
intro 14795
mp 13954 4359 4359
intro 14797
intro 14798
mp 13958 4359 14799
intro 14800
dne 14801
mp 13954 14796 14802
intro 14803
mp 13959 14804 4359
mp 11158 4359 14805
intro 14806
gen 14807
mp 13961 4359 14808
intro 14809
dne 14810
mp 11155 4359 14811
intro 14812
gen 14813
mp 13964 4359 14814
intro 14815
dne 14816
intro 14817
mp 3625 4359 9494
intro 14819
dne 14820
mp 3623 14818 14821
intro 14822
mp 3622 4359 4359
intro 14824
intro 14825
mp 3625 4359 14826
intro 14827
dne 14828
mp 3622 14823 14829
intro 14830
mp 3626 4359 4359
intro 14832
intro 14833
mp 3628 4359 14834
intro 14835
dne 14836
mp 3626 14831 14837
intro 14838
mp 3588 4359 4359
intro 14840
intro 14841
mp 3628 4359 14842
intro 14843
dne 14844
mp 3588 14839 14845
intro 14846
mp 3629 14847 4359
mp 10559 4359 14848
intro 14849
gen 14850
mp 3631 4359 14851
intro 14852
dne 14853
mp 10556 4359 14854
intro 14855
gen 14856
mp 3634 4359 14857
intro 14858
dne 14859
intro 14860
intro 14861
intro 14862
gen 14863
gen 14864
gen 14865
gen 14866
gen 14867
gen 14868
mp 3691 13923 14869
intro 14870
* 127 525
s 14872
+ 14873 1
= 14874 3285
imp 14875 89
all 14876
imp 14877 89
+ 3290 14872
= 17 14879
imp 14880 89
all 14881
imp 14882 89
imp 14883 89
imp 14878 14884
imp 14885 89
imp 14886 89
imp 3448 14887
imp 14888 89
imp 14889 89
imp 424 14890
imp 14891 89
imp 14892 89
all 14893
imp 14894 89
imp 14895 89
all 14896
imp 14897 89
imp 4675 3952
all 14899
all 14900
imp 3825 89
imp 14901 14902
imp 14903 89
imp 14904 89
imp 424 14905
imp 14906 89
imp 14907 89
all 14908
imp 14909 89
imp 14910 89
all 14911
imp 14912 89
imp 7847 89
imp 14901 14914
imp 14915 89
imp 14916 89
imp 424 14917
imp 14918 89
imp 14919 89
all 14920
imp 14921 89
imp 14922 89
all 14923
imp 14924 89
imp 14925 104
imp 14913 14926
imp 5588 3256
all 14928
all 14929
= 239 5609
imp 14931 89
all 14932
imp 14933 89
+ 5614 127
= 17 14935
imp 14936 89
all 14937
imp 14938 89
imp 14939 89
imp 14934 14940
imp 14941 89
imp 14942 89
imp 14930 14943
imp 14944 89
imp 14945 89
imp 424 14946
imp 14947 89
imp 14948 89
all 14949
imp 14950 89
imp 14951 89
all 14952
imp 14953 89
= 372 5609
imp 14955 89
all 14956
imp 14957 89
+ 5614 112
= 17 14959
imp 14960 89
all 14961
imp 14962 89
imp 14963 89
imp 14958 14964
imp 14965 89
imp 14966 89
imp 14930 14967
imp 14968 89
imp 14969 89
imp 424 14970
imp 14971 89
imp 14972 89
all 14973
imp 14974 89
imp 14975 89
all 14976
imp 14977 89
imp 14978 104
imp 14954 14979
all 14980
imp 1710 975
all 14982
all 14983
imp 14984 1767
imp 14985 89
imp 14986 89
imp 424 14987
imp 14988 89
imp 14989 89
all 14990
imp 14991 89
imp 14992 89
all 14993
imp 14994 89
imp 14984 1729
imp 14996 89
imp 14997 89
imp 424 14998
imp 14999 89
imp 15000 89
all 15001
imp 15002 89
imp 15003 89
all 15004
imp 15005 89
imp 15006 104
imp 14995 15007
all 15008
all 15009
spec 3440 112 4359
spec 15010 168 15011
spec 14981 1 15012
spec 14927 3473 15013
mp 3472 15014 4359
* 112 608
s 15016
+ 15017 1
= 15018 3694
imp 15019 89
all 15020
imp 15021 89
+ 3699 15016
= 17 15023
imp 15024 89
all 15025
imp 15026 89
imp 15027 89
imp 15022 15028
imp 15029 89
imp 15030 89
imp 14901 15031
imp 15032 89
imp 15033 89
imp 424 15034
imp 15035 89
imp 15036 89
all 15037
imp 15038 89
imp 15039 89
all 15040
imp 15041 89
imp 3966 15042
imp 1551 3256
all 15044
all 15045
imp 15046 1627
imp 15047 89
imp 15048 89
imp 424 15049
imp 15050 89
imp 15051 89
all 15052
imp 15053 89
imp 15054 89
all 15055
imp 15056 89
imp 1642 3256
all 15058
all 15059
* 112 407
s 15061
+ 15062 1
= 15063 375
imp 15064 89
all 15065
imp 15066 89
+ 380 15061
= 17 15068
imp 15069 89
all 15070
imp 15071 89
imp 15072 89
imp 15067 15073
imp 15074 89
imp 15075 89
imp 15060 15076
imp 15077 89
imp 15078 89
imp 424 15079
imp 15080 89
imp 15081 89
all 15082
imp 15083 89
imp 15084 89
all 15085
imp 15086 89
imp 15057 15087
all 15088
spec 3065 112 4359
spec 15089 17 15090
spec 15043 5 15091
mp 3435 15092 4359
mp 14898 15015 15093
intro 15094
intro 15095
gen 15096
gen 15097
gen 15098
gen 15099
mp 3480 14871 15100
intro 15101
imp 3448 4514
imp 15103 89
imp 15104 89
imp 424 15105
imp 15106 89
imp 15107 89
all 15108
imp 15109 89
imp 15110 89
all 15111
imp 15112 89
imp 3472 104
imp 15113 15114
all 15115
all 15116
imp 3439 15117
all 15118
imp 1197 3018
all 15120
all 15121
imp 15122 2156
imp 15123 89
imp 15124 89
imp 424 15125
imp 15126 89
imp 15127 89
all 15128
imp 15129 89
imp 15130 89
all 15131
imp 15132 89
imp 15122 1680
imp 15134 89
imp 15135 89
imp 424 15136
imp 15137 89
imp 15138 89
all 15139
imp 15140 89
imp 15141 89
all 15142
imp 15143 89
imp 15144 104
imp 15133 15145
all 15146
all 15147
ind 3439
imp 2319 1692
spec 2230 17 4359
spec 15150 1 15151
mp 15144 15152 4359
subst 4322 1 51 15153 4365
spec 15150 5 15151
mp 15133 15155 4359
subst 6008 51 1 15154 15156
intro 15157
intro 15158
gen 15159
gen 15160
mp 15148 15149 15161
= 17 14079
imp 15163 89
imp 3966 15164
imp 15165 89
imp 15166 89
all 15167
= 5 14335
imp 15169 89
imp 3270 15170
imp 15171 89
imp 15172 89
all 15173
imp 15174 89
imp 14925 15175
imp 15060 1695
imp 15177 89
imp 15178 89
imp 424 15179
imp 15180 89
imp 15181 89
all 15182
imp 15183 89
imp 15184 89
all 15185
imp 15186 89
* 1 525
= 5 15188
imp 15189 89
imp 15006 15190
imp 15191 89
imp 15192 89
all 15193
imp 15194 89
imp 15187 15195
all 15196
spec 3423 112 4359
spec 15197 17 15198
spec 15176 5 15199
mp 15113 15200 4359
= 17 14335
imp 15202 89
imp 3270 15203
imp 15204 89
imp 15205 89
all 15206
imp 1005 15190
imp 15208 89
imp 15209 89
all 15210
imp 15211 89
imp 14978 15212
imp 1642 975
all 15214
all 15215
imp 15216 1695
imp 15217 89
imp 15218 89
imp 424 15219
imp 15220 89
imp 15221 89
all 15222
imp 15223 89
imp 15224 89
all 15225
imp 15226 89
imp 1710 2485
all 15228
all 15229
imp 15230 1729
imp 15231 89
imp 15232 89
imp 424 15233
imp 15234 89
imp 15235 89
all 15236
imp 15237 89
imp 15238 89
all 15239
imp 15240 89
= 5 5801
imp 15242 89
imp 15241 15243
imp 15244 89
imp 15245 89
all 15246
imp 15247 89
imp 15227 15248
all 15249
spec 3423 127 4359
spec 15250 112 15251
spec 15213 5 15252
mp 14913 15253 4359
* 17 525
= 15255 1
mp 15202 4359 4359
intro 15257
intro 15258
mp 15204 4359 15259
intro 15260
dne 15261
subst 8951 17 14335 15262 9581
= 15255 15188
imp 3259 2578
imp 15265 89
imp 15266 89
imp 424 15267
imp 15268 89
imp 15269 89
all 15270
imp 15271 89
imp 15272 89
all 15273
imp 15274 89
imp 978 2554
imp 15276 89
imp 15277 89
imp 424 15278
imp 15279 89
imp 15280 89
all 15281
imp 15282 89
imp 15283 89
all 15284
imp 15285 89
imp 1005 6008
imp 15286 15287
imp 7801 2034
imp 15289 89
imp 15290 89
imp 424 15291
imp 15292 89
imp 15293 89
all 15294
imp 15295 89
imp 15296 89
all 15297
imp 15298 89
imp 7812 104
imp 15299 15300
all 15301
spec 15302 5 4359
spec 15288 1 15303
= 112 2372
imp 15305 89
imp 15275 15306
mp 15275 4359 4359
intro 15308
intro 15309
mp 15307 4359 15310
intro 15311
dne 15312
mp 15275 15304 15313
mp 3270 4359 4359
intro 15315
intro 15316
mp 15204 4359 15317
intro 15318
dne 15319
mp 3270 15314 15320
refl 2372
law 15322
subst 15264 5 1 15321 15323
subst 15256 14335 17 15263 15324
mp 15305 4359 4359
intro 15326
intro 15327
mp 15307 4359 15328
intro 15329
dne 15330
subst 8908 2372 17 15325 15331
mp 8215 4359 15332
intro 15333
gen 15334
mp 15207 15254 15335
intro 15336
dne 15337
mp 37 4359 15338
intro 15339
gen 15340
mp 15168 15201 15341
intro 15342
dne 15343
intro 15344
intro 15345
gen 15346
gen 15347
intro 15348
gen 15349
mp 15119 15162 15350
gen 15351
mp 3441 15102 15352
intro 15353
imp 15168 89
= 112 14335
imp 15356 89
imp 3270 15357
imp 15358 89
imp 15359 89
all 15360
imp 15361 89
* 241 17
s 15363
= 7 15364
imp 15365 89
all 15366
imp 15367 89
* 1 15364
+ 15369 5
= 112 15370
imp 15371 89
all 15372
imp 15373 89
imp 15374 89
imp 15368 15375
imp 15376 89
imp 15377 89
all 15378
= 240 300
imp 15380 89
all 15381
imp 15382 89
imp 15383 89
imp 298 15384
imp 15385 89
imp 15386 89
all 15387
imp 15388 89
all 15389
spec 1300 5 4359
spec 15390 1 15391
spec 1298 112 15392
= 127 15188
imp 15394 89
imp 1005 15395
imp 15396 89
imp 15397 89
all 15398
imp 15399 89
spec 15398 1 4359
= 127 417
imp 15402 89
all 15403
imp 15404 89
imp 15405 89
imp 416 15406
imp 15407 89
= 525 300
imp 15409 89
all 15410
imp 15411 89
imp 15412 89
imp 298 15413
imp 15414 89
= 525 3944
imp 15416 89
all 15417
imp 15418 89
imp 15419 89
imp 3943 15420
imp 15421 89
imp 15415 15422
imp 521 15423
all 15424
all 15425
= 169 528
imp 15427 89
all 15428
imp 15429 89
+ 533 17
= 127 15431
imp 15432 89
all 15433
imp 15434 89
imp 15435 89
imp 15430 15436
imp 15437 89
imp 15438 89
imp 15426 15439
imp 15440 89
imp 15441 89
imp 15408 15442
imp 15443 89
imp 15444 89
all 15445
imp 15446 89
spec 3268 17 4359
* 51 17
s 15449
= 412 15450
imp 15451 89
all 15452
imp 15453 89
* 1 15450
+ 15455 51
= 112 15456
imp 15457 89
all 15458
imp 15459 89
imp 15460 89
imp 15454 15461
imp 15462 89
* 433 127
s 15464
= 2292 15465
imp 15466 89
all 15467
imp 15468 89
* 1 15465
+ 15470 2290
= 240 15471
imp 15472 89
all 15473
imp 15474 89
imp 15475 89
imp 15469 15476
imp 15477 89
imp 1613 15478
imp 1710 15479
all 15480
all 15481
imp 15482 15378
imp 15483 89
imp 15484 89
imp 15463 15485
imp 15486 89
spec 15445 5 4359
mp 15463 4359 4359
= 372 846
imp 15490 89
all 15491
imp 15492 89
= 7 1344
imp 15494 89
all 15495
imp 15496 89
* 1 1344
+ 15498 5
= 525 15499
imp 15500 89
all 15501
imp 15502 89
imp 15503 89
imp 15497 15504
imp 15505 89
* 652 240
s 15507
= 3939 15508
imp 15509 89
all 15510
imp 15511 89
* 1 15508
+ 15513 3937
= 525 15514
imp 15515 89
all 15516
imp 15517 89
imp 15518 89
imp 15512 15519
imp 15520 89
imp 15506 15521
imp 15493 15522
* 433 525
s 15524
= 3243 15525
imp 15526 89
all 15527
imp 15528 89
* 1 15525
+ 15530 3241
= 608 15531
imp 15532 89
all 15533
imp 15534 89
imp 15535 89
imp 15529 15536
imp 15537 89
imp 1471 15538
imp 5588 15539
all 15540
spec 15541 5 4359
spec 15523 1 15542
= 5769 609
imp 15544 89
all 15545
imp 15546 89
= 372 407
imp 15548 89
all 15549
imp 15550 89
= 7901 5
imp 15552 89
all 15553
imp 15554 89
= 372 5
imp 15556 89
all 15557
imp 15558 89
imp 15555 15559
imp 15551 15560
= 239 5
imp 15562 89
all 15563
imp 15564 89
imp 108 15565
imp 3881 15566
all 15567
spec 125 6 4359
spec 15568 525 15569
spec 15561 526 15570
mp 1710 15571 4359
spec 102 525 4359
mp 15547 15572 15573
mp 3445 15543 15574
mp 1613 15575 4359
intro 15576
intro 15577
gen 15578
gen 15579
mp 15482 4359 15580
mp 15377 15581 4359
intro 15582
mp 15484 15489 15583
intro 15584
mp 15487 15488 15585
intro 15586
mp 15447 15448 15587
intro 15588
mp 3270 4359 15589
* 2754 17
s 15591
= 2201 15592
imp 15593 89
all 15594
imp 15595 89
* 1 15592
+ 15597 2199
= 112 15598
imp 15599 89
all 15600
imp 15601 89
imp 15602 89
imp 15596 15603
imp 15604 89
= 239 15592
imp 15606 89
all 15607
imp 15608 89
+ 15597 127
= 112 15610
imp 15611 89
all 15612
imp 15613 89
imp 15614 89
imp 15609 15615
imp 15616 89
* 3692 112
s 15618
= 453 15619
imp 15620 89
all 15621
imp 15622 89
* 1 15619
+ 15624 240
= 127 15625
imp 15626 89
all 15627
imp 15628 89
imp 15629 89
imp 15623 15630
imp 15631 89
= 7 15619
imp 15633 89
all 15634
imp 15635 89
+ 15624 5
= 127 15637
imp 15638 89
all 15639
imp 15640 89
imp 15641 89
imp 15636 15642
imp 15643 89
imp 15644 8908
imp 15632 15645
* 4542 127
s 15647
= 169 15648
imp 15649 89
all 15650
imp 15651 89
* 1 15648
+ 15653 17
= 240 15654
imp 15655 89
all 15656
imp 15657 89
imp 15658 89
imp 15652 15659
imp 15660 89
= 7 15648
imp 15662 89
all 15663
imp 15664 89
+ 15653 5
= 240 15666
imp 15667 89
all 15668
imp 15669 89
imp 15670 89
imp 15665 15671
imp 15672 89
imp 15673 104
imp 15661 15674
all 15675
= 169 1344
imp 15677 89
all 15678
imp 15679 89
+ 15498 17
= 525 15681
imp 15682 89
all 15683
imp 15684 89
imp 15685 89
imp 15680 15686
imp 15687 89
imp 15506 104
imp 15688 15689
all 15690
all 15691
= 608 329
imp 15693 89
all 15694
imp 15695 89
imp 15696 89
imp 327 15697
imp 15698 89
= 608 341
imp 15700 89
all 15701
imp 15702 89
imp 15703 89
imp 340 15704
imp 15705 89
imp 15706 104
imp 15699 15707
all 15708
all 15709
all 15710
spec 354 17 4359
spec 15711 5 15712
spec 15692 238 15713
spec 15676 112 15714
spec 15646 14335 15715
mp 15617 15716 4359
= 453 241
imp 15718 89
all 15719
imp 15720 89
* 526 112
s 15722
= 7 15723
imp 15724 89
all 15725
imp 15726 89
* 1 15723
+ 15728 5
= 127 15729
imp 15730 89
all 15731
imp 15732 89
imp 15733 89
imp 15727 15734
imp 15735 89
= 3005 15619
imp 15737 89
all 15738
imp 15739 89
+ 15624 3003
= 127 15741
imp 15742 89
all 15743
imp 15744 89
imp 15745 89
imp 15740 15746
imp 15747 89
imp 15736 15748
imp 5822 15749
imp 3445 15479
all 15751
spec 15752 127 4359
spec 15750 1 15753
spec 92 238 4359
mp 15721 15754 15755
mp 15377 15756 4359
mp 15605 15717 15757
mp 15356 15590 15758
intro 15759
mp 15359 15401 15760
intro 15761
mp 15400 4359 15762
intro 15763
gen 15764
mp 15379 15393 15765
intro 15766
dne 15767
intro 15768
mp 388 4359 4359
intro 15770
intro 15771
mp 3388 4359 15772
intro 15773
dne 15774
mp 388 15769 15775
intro 15776
mp 3035 4359 4359
intro 15778
intro 15779
mp 3388 4359 15780
intro 15781
dne 15782
mp 3035 15777 15783
intro 15784
mp 3389 4359 4359
intro 15786
intro 15787
mp 3391 4359 15788
intro 15789
dne 15790
mp 3389 15785 15791
intro 15792
mp 424 4359 4359
intro 15794
intro 15795
mp 3391 4359 15796
intro 15797
dne 15798
mp 424 15793 15799
intro 15800
mp 3392 15801 4359
mp 15362 4359 15802
intro 15803
gen 15804
mp 3394 4359 15805
intro 15806
dne 15807
mp 15355 4359 15808
intro 15809
gen 15810
mp 3397 4359 15811
intro 15812
dne 15813
intro 15814
gen 15815
gen 15816
gen 15817
mp 3424 15354 15818
intro 15819
+ 3692 1
= 15821 241
imp 15822 89
all 15823
imp 15824 89
imp 15825 9216
= 453 526
imp 15827 89
all 15828
imp 15829 89
+ 846 112
= 15831 1870
imp 3536 14238
imp 15833 89
imp 15834 89
imp 424 15835
imp 15836 89
imp 15837 89
all 15838
imp 15839 89
imp 15840 89
all 15841
imp 15842 89
imp 10746 89
imp 2768 15844
imp 15845 89
imp 15846 89
imp 424 15847
imp 15848 89
imp 15849 89
all 15850
imp 15851 89
imp 15852 89
all 15853
imp 15854 89
imp 15855 9223
imp 15856 89
imp 15857 89
imp 15843 15858
imp 15859 89
imp 15860 89
imp 15832 15861
imp 15862 89
imp 15863 89
all 15864
imp 15865 89
imp 15866 89
all 15867
imp 15868 89
imp 15869 89
all 15870
imp 15871 89
imp 15872 89
all 15873
imp 15874 89
imp 15830 15875
imp 15876 89
imp 15826 15877
imp 15878 89
imp 15825 191
imp 15855 1947
imp 15881 89
imp 15882 89
imp 15843 15883
imp 15884 89
imp 15885 89
imp 15832 15886
imp 15887 89
imp 15888 89
all 15889
imp 15890 89
imp 15891 89
all 15892
imp 15893 89
imp 15894 89
all 15895
imp 15896 89
imp 15897 89
all 15898
imp 15899 89
imp 15830 15900
imp 15901 89
imp 15880 15902
imp 15903 89
imp 15904 5811
imp 15879 15905
+ 4542 1
= 15907 526
imp 15908 89
all 15909
imp 15910 89
imp 15911 400
= 3488 609
imp 15913 89
all 15914
imp 15915 89
= 3493 1051
imp 10823 449
all 15918
all 15919
= 453 10828
imp 15921 89
all 15922
imp 15923 89
+ 10833 240
= 17 15925
imp 15926 89
all 15927
imp 15928 89
imp 15929 89
imp 15924 15930
imp 15931 89
imp 15932 89
imp 15920 15933
imp 15934 89
imp 15935 89
imp 424 15936
imp 15937 89
imp 15938 89
all 15939
imp 15940 89
imp 15941 89
all 15942
imp 15943 89
imp 15944 3567
imp 15945 89
imp 15946 89
imp 15917 15947
imp 15948 89
imp 15949 89
all 15950
imp 15951 89
imp 15952 89
all 15953
imp 15954 89
imp 15955 89
all 15956
imp 15957 89
imp 15958 89
all 15959
imp 15960 89
imp 15916 15961
imp 15962 89
imp 15912 15963
imp 15964 89
imp 15911 191
imp 3564 1947
imp 15967 89
imp 15968 89
imp 15944 15969
imp 15970 89
imp 15971 89
imp 15917 15972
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
imp 15983 89
all 15984
imp 15985 89
imp 15916 15986
imp 15987 89
imp 15966 15988
imp 15989 89
imp 15990 104
imp 15965 15991
all 15992
= 3482 112
imp 15994 89
all 15995
imp 15996 89
imp 15997 400
= 113 846
imp 15999 89
all 16000
imp 16001 89
= 1986 394
imp 3529 2048
imp 16004 89
imp 16005 89
imp 16003 16006
imp 16007 89
imp 16008 89
all 16009
imp 16010 89
imp 16011 89
all 16012
imp 16013 89
imp 16014 89
all 16015
imp 16016 89
imp 16017 89
all 16018
imp 16019 89
imp 16002 16020
imp 16021 89
imp 15998 16022
imp 16023 89
imp 15997 191
imp 3529 2073
imp 16026 89
imp 16027 89
imp 16003 16028
imp 16029 89
imp 16030 89
all 16031
imp 16032 89
imp 16033 89
all 16034
imp 16035 89
imp 16036 89
all 16037
imp 16038 89
imp 16039 89
all 16040
imp 16041 89
imp 16002 16042
imp 16043 89
imp 16025 16044
imp 16045 89
imp 16046 104
imp 16024 16047
all 16048
all 16049
spec 2099 238 4359
spec 16050 261 16051
spec 15993 17 16052
spec 15906 8 16053
mp 3379 16054 4359
= 3488 240
imp 16056 89
all 16057
imp 16058 89
imp 16059 3348
= 402 525
imp 16061 89
all 16062
imp 16063 89
= 408 584
imp 517 3355
imp 16066 89
imp 16067 89
imp 3915 16068
imp 16069 89
imp 16070 89
imp 16065 16071
imp 16072 89
imp 16073 89
all 16074
imp 16075 89
imp 16076 89
all 16077
imp 16078 89
imp 16079 89
all 16080
imp 16081 89
imp 16082 89
all 16083
imp 16084 89
imp 16064 16085
imp 16086 89
imp 16060 16087
imp 16088 89
= 3488 241
imp 16090 89
all 16091
imp 16092 89
imp 16093 191
= 453 525
imp 16095 89
all 16096
imp 16097 89
= 15831 584
imp 3915 15883
imp 16100 89
imp 16101 89
imp 16099 16102
imp 16103 89
imp 16104 89
all 16105
imp 16106 89
imp 16107 89
all 16108
imp 16109 89
imp 16110 89
all 16111
imp 16112 89
imp 16113 89
all 16114
imp 16115 89
imp 16098 16116
imp 16117 89
imp 16094 16118
imp 16119 89
= 25 0
imp 15825 16121
+ 525 127
* 59 16123
= 16124 17
imp 16125 89
imp 553 16126
imp 16127 89
imp 16128 89
imp 15855 16129
imp 16130 89
imp 16131 89
imp 15843 16132
imp 16133 89
imp 16134 89
imp 15832 16135
imp 16136 89
imp 16137 89
all 16138
imp 16139 89
imp 16140 89
all 16141
imp 16142 89
imp 16143 89
all 16144
imp 16145 89
imp 16146 89
all 16147
imp 16148 89
imp 15830 16149
imp 16150 89
imp 16122 16151
imp 16152 89
imp 16120 16153
imp 16089 16154
imp 1788 400
imp 1830 933
imp 16157 89
imp 16158 89
imp 1795 16159
imp 16160 89
imp 16161 89
all 16162
imp 16163 89
imp 16164 89
all 16165
imp 16166 89
imp 16167 89
all 16168
imp 16169 89
imp 16170 89
all 16171
imp 16172 89
imp 1794 16173
imp 16174 89
imp 16156 16175
imp 16176 89
= 1784 526
imp 16178 89
all 16179
imp 16180 89
imp 16181 191
= 3488 608
imp 16183 89
all 16184
imp 16185 89
= 3493 955
imp 1830 15969
imp 16188 89
imp 16189 89
imp 16187 16190
imp 16191 89
imp 16192 89
all 16193
imp 16194 89
imp 16195 89
all 16196
imp 16197 89
imp 16198 89
all 16199
imp 16200 89
imp 16201 89
all 16202
imp 16203 89
imp 16186 16204
imp 16205 89
imp 16182 16206
imp 16207 89
imp 15911 216
imp 3564 2803
imp 16210 89
imp 16211 89
imp 15944 16212
imp 16213 89
imp 16214 89
imp 15917 16215
imp 16216 89
imp 16217 89
all 16218
imp 16219 89
imp 16220 89
all 16221
imp 16222 89
imp 16223 89
all 16224
imp 16225 89
imp 16226 89
all 16227
imp 16228 89
imp 15916 16229
imp 16230 89
imp 16209 16231
imp 16232 89
imp 16208 16233
imp 16177 16234
all 16235
= 847 112
imp 16237 89
all 16238
imp 16239 89
imp 16240 400
= 113 407
imp 16242 89
all 16243
imp 16244 89
= 1986 393
imp 894 2048
imp 16247 89
imp 16248 89
imp 16246 16249
imp 16250 89
imp 16251 89
all 16252
imp 16253 89
imp 16254 89
all 16255
imp 16256 89
imp 16257 89
all 16258
imp 16259 89
imp 16260 89
all 16261
imp 16262 89
imp 16245 16263
imp 16264 89
imp 16241 16265
imp 16266 89
= 847 261
imp 16268 89
all 16269
imp 16270 89
imp 16271 191
= 2872 393
imp 894 2911
imp 16274 89
imp 16275 89
imp 16273 16276
imp 16277 89
imp 16278 89
all 16279
imp 16280 89
imp 16281 89
all 16282
imp 16283 89
imp 16284 89
all 16285
imp 16286 89
imp 16287 89
all 16288
imp 16289 89
imp 15551 16290
imp 16291 89
imp 16272 16292
imp 16293 89
= 3482 261
imp 16295 89
all 16296
imp 16297 89
imp 16298 216
= 2872 394
imp 3529 2970
imp 16301 89
imp 16302 89
imp 16300 16303
imp 16304 89
imp 16305 89
all 16306
imp 16307 89
imp 16308 89
all 16309
imp 16310 89
imp 16311 89
all 16312
imp 16313 89
imp 16314 89
all 16315
imp 16316 89
imp 15493 16317
imp 16318 89
imp 16299 16319
imp 16320 89
imp 16294 16321
imp 16267 16322
all 16323
all 16324
spec 2996 127 4359
spec 16325 112 16326
spec 16236 5 16327
spec 16155 1 16328
mp 2683 16329 4359
mp 2753 16330 4359
mp 2827 16055 16331
intro 16332
intro 16333
intro 16334
gen 16335
gen 16336
gen 16337
gen 16338
gen 16339
mp 3387 15820 16340
intro 16341
imp 693 89
all 16343
imp 16344 89
imp 3344 16345
all 16346
imp 1185 89
all 16348
imp 16349 89
ind 3344
spec 16348 0 4359
imp 1119 2502
imp 16353 89
imp 16354 89
all 16355
imp 16356 89
imp 16357 89
all 16358
imp 16359 89
imp 16360 668
imp 16361 89
imp 16362 89
imp 336 16363
imp 16364 89
imp 16365 89
all 16366
imp 16367 89
imp 16368 89
all 16369
imp 16370 89
imp 1050 16371
all 16372
imp 16373 89
imp 371 16374
imp 16375 89
imp 16376 89
imp 371 16377
imp 16378 89
imp 16379 89
all 16380
imp 16381 89
imp 16382 89
all 16383
imp 16384 89
spec 2536 5 4359
spec 16385 1 16386
mp 2535 16352 16387
intro 16388
mp 16350 16351 16389
imp 7603 89
all 16391
imp 16392 89
imp 3281 89
all 16394
= 453 112
imp 16396 89
all 16397
imp 16398 89
imp 16399 191
= 113 240
imp 16401 89
all 16402
imp 16403 89
= 1986 407
imp 2265 2073
imp 16406 89
imp 16407 89
imp 16405 16408
imp 16409 89
imp 16410 89
all 16411
imp 16412 89
imp 16413 89
all 16414
imp 16415 89
imp 16416 89
all 16417
imp 16418 89
imp 16419 89
all 16420
imp 16421 89
imp 16404 16422
imp 16423 89
imp 16400 16424
imp 16425 89
imp 16426 89
all 16427
= 3488 17
imp 16429 89
all 16430
imp 16431 89
imp 16432 191
= 25 525
imp 16434 89
all 16435
imp 16436 89
= 1861 584
imp 3915 1950
imp 16439 89
imp 16440 89
imp 16438 16441
imp 16442 89
imp 16443 89
all 16444
imp 16445 89
imp 16446 89
all 16447
imp 16448 89
imp 16449 89
all 16450
imp 16451 89
imp 16452 89
all 16453
imp 16454 89
imp 16437 16455
imp 16456 89
imp 16433 16457
imp 16458 89
imp 16459 89
all 16460
imp 16461 89
spec 3001 112 4359
spec 16462 5 16463
imp 1016 89
all 16465
imp 16466 89
imp 3966 89
all 16468
imp 15057 89
all 16470
imp 16471 89
spec 3070 112 4359
spec 16472 17 16473
imp 7823 89
all 16475
imp 16476 89
= 1313 59
imp 16478 89
imp 1005 16479
imp 16480 89
imp 16481 89
imp 954 16482
imp 16483 89
imp 16484 89
all 16485
imp 16486 89
imp 16487 89
all 16488
imp 16489 89
spec 16475 59 4359
imp 3213 3348
imp 1830 16068
imp 16493 89
imp 16494 89
imp 3219 16495
imp 16496 89
imp 16497 89
all 16498
imp 16499 89
imp 16500 89
all 16501
imp 16502 89
imp 16503 89
all 16504
imp 16505 89
imp 16506 89
all 16507
imp 16508 89
imp 3218 16509
imp 16510 89
imp 16492 16511
imp 16512 89
= 69 70
imp 16514 89
imp 3270 16515
imp 16516 89
imp 16517 89
imp 16513 16518
imp 16519 89
imp 16520 89
all 16521
imp 16522 89
spec 16488 5 4359
= 59 59
imp 16525 89
imp 3966 16526
imp 16527 89
imp 16528 89
imp 3936 16529
imp 16530 89
spec 16521 1 4359
mp 16525 7537 7524
intro 16533
mp 16528 7553 16534
intro 16535
mp 16531 16532 16536
intro 16537
mp 16523 16524 16538
intro 16539
mp 16490 16491 16540
intro 16541
mp 16477 4359 16542
intro 16543
gen 16544
mp 16469 16474 16545
intro 16546
dne 16547
mp 16467 4359 16548
intro 16549
gen 16550
mp 16428 16464 16551
intro 16552
dne 16553
imp 7858 89
all 16555
imp 16556 89
spec 16555 8 4359
= 453 528
imp 16559 89
all 16560
imp 16561 89
+ 533 240
= 17 16563
imp 16564 89
all 16565
imp 16566 89
imp 16567 89
imp 16562 16568
imp 16569 89
imp 16570 834
imp 16571 89
imp 16572 89
imp 371 16573
imp 16574 89
imp 16575 89
all 16576
imp 16577 89
imp 16578 89
all 16579
imp 16580 89
s 1861
+ 16582 1
= 16583 3694
imp 16584 89
all 16585
imp 16586 89
+ 3699 1861
= 17 16588
imp 16589 89
all 16590
imp 16591 89
imp 16592 89
imp 16587 16593
imp 16594 89
imp 16595 3828
imp 16596 89
imp 16597 89
imp 371 16598
imp 16599 89
imp 16600 89
all 16601
imp 16602 89
imp 16603 89
all 16604
imp 16605 89
imp 1016 16606
imp 16581 16607
= 3283 5609
imp 16609 89
all 16610
imp 16611 89
+ 5614 2540
= 17 16613
imp 16614 89
all 16615
imp 16616 89
imp 16617 89
imp 16612 16618
imp 16619 89
imp 16620 8362
imp 16621 89
imp 16622 89
imp 371 16623
imp 16624 89
imp 16625 89
all 16626
imp 16627 89
imp 16628 89
all 16629
imp 16630 89
imp 7823 16631
imp 7739 16632
all 16633
imp 3075 7881
all 16635
imp 16636 89
imp 1766 16637
imp 16638 89
imp 16639 89
imp 371 16640
imp 16641 89
imp 16642 89
all 16643
imp 16644 89
imp 16645 89
all 16646
imp 16647 89
imp 3302 7881
all 16649
imp 16650 89
imp 3298 16651
imp 16652 89
imp 16653 89
imp 371 16654
imp 16655 89
imp 16656 89
all 16657
imp 16658 89
imp 16659 89
all 16660
imp 16661 89
imp 1160 16662
imp 16648 16663
all 16664
all 16665
imp 5493 3176
imp 16667 89
imp 16668 89
all 16669
imp 16670 89
imp 16671 89
all 16672
imp 16673 89
imp 16674 668
imp 16675 89
imp 16676 89
imp 336 16677
imp 16678 89
imp 16679 89
all 16680
imp 16681 89
imp 16682 89
all 16683
imp 16684 89
imp 3075 16685
all 16686
imp 16687 89
imp 1766 16688
imp 16689 89
imp 16690 89
imp 371 16691
imp 16692 89
imp 16693 89
all 16694
imp 16695 89
imp 16696 89
all 16697
imp 16698 89
imp 583 3273
imp 16700 89
imp 16701 89
all 16702
imp 16703 89
imp 16704 89
all 16705
imp 16706 89
imp 3302 16685
all 16708
imp 16709 89
imp 3298 16710
imp 16711 89
imp 16712 89
imp 371 16713
imp 16714 89
imp 16715 89
all 16716
imp 16717 89
imp 16718 89
all 16719
imp 16720 89
imp 16707 16721
imp 16699 16722
all 16723
all 16724
all 16725
spec 3322 127 4359
spec 16726 112 16727
spec 16666 17 16728
spec 16634 5 16729
spec 16608 1 16730
mp 3209 16731 4359
mp 3281 16732 4359
mp 3316 16558 16733
intro 16734
mp 16557 4359 16735
intro 16736
gen 16737
mp 16395 16554 16738
intro 16739
dne 16740
mp 16393 4359 16741
intro 16742
gen 16743
mp 3343 4359 16744
intro 16745
dne 16746
intro 16747
gen 16748
mp 16347 16390 16749
gen 16750
gen 16751
mp 3347 16342 16752
intro 16753
s 2797
+ 16755 1
= 16756 3694
imp 16757 89
all 16758
imp 16759 89
+ 3699 2797
= 17 16761
imp 16762 89
all 16763
imp 16764 89
imp 16765 89
imp 16760 16766
imp 16767 89
imp 16768 3828
imp 16769 89
imp 16770 89
imp 371 16771
imp 16772 89
imp 16773 89
all 16774
imp 16775 89
imp 16776 89
all 16777
imp 16778 89
s 11768
+ 16780 1
= 16781 5609
imp 16782 89
all 16783
imp 16784 89
+ 5614 11768
= 17 16786
imp 16787 89
all 16788
imp 16789 89
imp 16790 89
imp 16785 16791
imp 16792 89
imp 16793 8362
imp 16794 89
imp 16795 89
imp 371 16796
imp 16797 89
imp 16798 89
all 16799
imp 16800 89
imp 16801 89
all 16802
imp 16803 89
= 7 1341
imp 16805 89
all 16806
imp 16807 89
* 1 1341
+ 16809 5
= 525 16810
imp 16811 89
all 16812
imp 16813 89
imp 16814 89
imp 16808 16815
imp 16816 89
imp 16817 307
imp 5588 16818
all 16819
all 16820
imp 16821 89
imp 16793 16822
imp 16823 89
imp 16824 89
all 16825
imp 16826 89
imp 16827 89
all 16828
imp 1471 307
imp 3592 16830
all 16831
all 16832
imp 16833 89
imp 3610 16834
imp 16835 89
imp 16836 89
all 16837
imp 16838 89
imp 16839 89
all 16840
imp 16841 89
= 584 1559
imp 16843 89
all 16844
imp 16845 89
imp 16846 89
imp 1557 16847
imp 16848 89
imp 16849 307
imp 1551 16850
all 16851
all 16852
imp 16853 89
imp 1547 16854
imp 16855 89
imp 16856 89
all 16857
imp 16858 89
imp 16859 89
all 16860
imp 16861 89
all 16862
all 16863
spec 1582 5 4359
spec 16864 1 16865
spec 1580 238 16866
spec 16842 8845 16867
+ 608 525
s 16869
+ 16870 1
= 16871 3597
imp 16872 89
all 16873
imp 16874 89
+ 3602 16869
= 17 16876
imp 16877 89
all 16878
imp 16879 89
imp 16880 89
imp 16875 16881
imp 16882 89
imp 16883 8376
imp 16884 89
imp 16885 89
imp 371 16886
imp 16887 89
imp 16888 89
all 16889
imp 16890 89
imp 16891 89
all 16892
imp 16893 89
+ 407 608
s 16895
+ 16896 1
= 16897 2883
imp 16898 89
all 16899
imp 16900 89
+ 2888 16895
= 17 16902
imp 16903 89
all 16904
imp 16905 89
imp 16906 89
imp 16901 16907
imp 16908 89
imp 4933 8038
all 16910
imp 16911 89
imp 16909 16912
imp 16913 89
imp 16914 89
imp 371 16915
imp 16916 89
imp 16917 89
all 16918
imp 16919 89
imp 16920 89
all 16921
imp 16922 89
= 112 364
imp 16924 89
all 16925
imp 16926 89
imp 16927 89
imp 362 16928
imp 16929 89
= 112 16876
imp 16931 89
all 16932
imp 16933 89
imp 16934 89
imp 16875 16935
imp 16936 89
= 525 329
imp 16938 89
all 16939
imp 16940 89
imp 16941 89
imp 327 16942
imp 16943 89
= 525 660
imp 16945 89
all 16946
imp 16947 89
imp 16948 89
imp 658 16949
imp 16950 89
imp 16951 89
imp 7870 16952
imp 16953 89
imp 16954 89
imp 16944 16955
imp 16956 89
imp 16957 89
all 16958
imp 16959 89
imp 16960 89
all 16961
imp 16962 89
imp 4722 16963
all 16964
imp 16965 89
imp 16937 16966
imp 16967 89
imp 16968 89
imp 16930 16969
imp 16970 89
imp 16971 89
all 16972
imp 16973 89
spec 16921 5 4359
spec 16972 1 4359
* 51 112
s 16977
= 356 16978
imp 16979 89
all 16980
imp 16981 89
* 1 16978
+ 16983 0
= 127 16984
imp 16985 89
all 16986
imp 16987 89
imp 16988 89
imp 16982 16989
imp 16990 89
= 356 609
imp 16992 89
all 16993
imp 16994 89
= 356 846
imp 16996 89
all 16997
imp 16998 89
* 51 127
s 17000
= 7 17001
imp 17002 89
all 17003
imp 17004 89
* 1 17001
+ 17006 5
= 240 17007
imp 17008 89
all 17009
imp 17010 89
imp 17011 89
imp 17005 17012
imp 17013 89
= 7 15450
imp 17015 89
all 17016
imp 17017 89
+ 15455 5
= 112 17019
imp 17020 89
all 17021
imp 17022 89
imp 17023 89
imp 17018 17024
imp 17025 89
imp 17014 17026
imp 16999 17027
spec 16820 0 4359
spec 17028 0 17029
spec 1216 525 4359
mp 16995 17030 17031
mp 16991 17032 4359
mp 371 4359 17033
mp 16793 4359 4359
imp 11793 89
* 261 525
s 17037
= 169 17038
imp 17039 89
all 17040
imp 17041 89
* 1 17038
+ 17043 17
= 608 17044
imp 17045 89
all 17046
imp 17047 89
imp 17048 89
imp 17042 17049
imp 17050 89
* 652 525
s 17052
= 651 17053
imp 17054 89
all 17055
imp 17056 89
* 1 17053
+ 17058 18
= 608 17059
imp 17060 89
all 17061
imp 17062 89
imp 17063 89
imp 17057 17064
imp 17065 89
imp 17066 89
imp 7714 17067
imp 17068 89
imp 17069 89
imp 17051 17070
imp 17071 89
imp 17072 89
all 17073
imp 17074 89
imp 17075 89
all 17076
* 261 608
s 17078
= 169 17079
imp 17080 89
all 17081
imp 17082 89
* 1 17079
+ 17084 17
= 407 17085
imp 17086 89
all 17087
imp 17088 89
imp 17089 89
imp 17083 17090
imp 17091 89
* 652 608
s 17093
= 651 17094
imp 17095 89
all 17096
imp 17097 89
* 1 17094
+ 17099 18
= 407 17100
imp 17101 89
all 17102
imp 17103 89
imp 17104 89
imp 17098 17105
imp 17106 89
imp 17107 89
imp 7870 17108
imp 17109 89
imp 17110 89
imp 17092 17111
imp 17112 89
imp 17113 89
all 17114
imp 17115 89
imp 17116 89
all 17117
imp 17118 89
imp 7862 17119
spec 17120 1 4359
mp 7706 17121 4359
* 238 240
s 17123
= 169 17124
imp 17125 89
all 17126
imp 17127 89
* 1 17124
+ 17129 17
= 525 17130
imp 17131 89
all 17132
imp 17133 89
imp 17134 89
imp 17128 17135
imp 17136 89
imp 959 4738
all 17138
all 17139
imp 17140 994
imp 17141 89
imp 17142 89
imp 424 17143
imp 17144 89
imp 17145 89
all 17146
imp 17147 89
imp 17148 89
all 17149
imp 17150 89
imp 17151 638
imp 17152 89
imp 17153 89
imp 11125 17154
imp 17155 89
imp 17156 89
all 17157
imp 17158 89
imp 17159 89
all 17160
imp 17161 89
* 373 240
s 17163
= 651 17164
imp 17165 89
all 17166
imp 17167 89
* 1 17164
+ 17169 18
= 525 17170
imp 17171 89
all 17172
imp 17173 89
imp 17174 89
imp 17168 17175
imp 17176 89
imp 17177 89
imp 17162 17178
imp 17179 89
imp 17180 89
imp 17137 17181
imp 17182 89
imp 17183 89
all 17184
imp 17185 89
imp 17186 89
all 17187
imp 17188 89
* 241 525
s 17190
= 169 17191
imp 17192 89
all 17193
imp 17194 89
* 1 17191
+ 17196 17
= 608 17197
imp 17198 89
all 17199
imp 17200 89
imp 17201 89
imp 17195 17202
imp 17203 89
= 5426 608
imp 17205 89
all 17206
imp 17207 89
imp 17208 400
= 5769 721
imp 17210 89
all 17211
imp 17212 89
= 7749 425
imp 5472 7777
imp 17215 89
imp 17216 89
imp 17214 17217
imp 17218 89
imp 17219 89
all 17220
imp 17221 89
imp 17222 89
all 17223
imp 17224 89
imp 17225 89
all 17226
imp 17227 89
imp 17228 89
all 17229
imp 17230 89
imp 17213 17231
imp 17232 89
imp 17209 17233
imp 17234 89
imp 1866 5017
all 17236
all 17237
imp 17238 7283
imp 17239 89
imp 17240 89
imp 424 17241
imp 17242 89
imp 17243 89
all 17244
imp 17245 89
imp 17246 89
all 17247
imp 17248 89
imp 17249 638
imp 17250 89
imp 17251 89
imp 17235 17252
imp 17253 89
imp 17254 89
all 17255
imp 17256 89
imp 17257 89
all 17258
imp 17259 89
* 2754 525
s 17261
= 651 17262
imp 17263 89
all 17264
imp 17265 89
* 1 17262
+ 17267 18
= 608 17268
imp 17269 89
all 17270
imp 17271 89
imp 17272 89
imp 17266 17273
imp 17274 89
imp 17275 89
imp 17260 17276
imp 17277 89
imp 17278 89
imp 17204 17279
imp 17280 89
imp 17281 89
all 17282
imp 17283 89
imp 17284 89
all 17285
imp 17286 89
= 372 17124
imp 17288 89
all 17289
imp 17290 89
+ 17129 112
= 525 17292
imp 17293 89
all 17294
imp 17295 89
imp 17296 89
imp 17291 17297
imp 17298 89
s 135
+ 17300 1
= 17301 17164
imp 17302 89
all 17303
imp 17304 89
+ 17169 135
= 525 17306
imp 17307 89
all 17308
imp 17309 89
imp 17310 89
imp 17305 17311
imp 17312 89
imp 17313 89
imp 17162 17314
imp 17315 89
imp 17316 89
imp 17299 17317
imp 17318 89
imp 17319 89
all 17320
imp 17321 89
spec 17285 5 4359
spec 17320 1 4359
= 372 1051
imp 17325 89
all 17326
imp 17327 89
= 239 394
imp 17329 89
all 17330
imp 17331 89
* 238 608
s 17333
= 7 17334
imp 17335 89
all 17336
imp 17337 89
* 1 17334
+ 17339 5
= 407 17340
imp 17341 89
all 17342
imp 17343 89
imp 17344 89
imp 17338 17345
imp 17346 89
= 7 17124
imp 17348 89
all 17349
imp 17350 89
+ 17129 5
= 525 17352
imp 17353 89
all 17354
imp 17355 89
imp 17356 89
imp 17351 17357
imp 17358 89
imp 17347 17359
imp 17332 17360
imp 2698 1599
all 17362
spec 17363 17 4359
spec 17361 5 17364
mp 17328 17365 4359
mp 17051 17366 4359
mp 336 4359 17367
mp 7714 4359 4359
+ 652 1
= 17370 1051
imp 17371 89
all 17372
imp 17373 89
= 2933 394
imp 17375 89
all 17376
imp 17377 89
* 373 608
s 17379
= 7 17380
imp 17381 89
all 17382
imp 17383 89
* 1 17380
+ 17385 5
= 407 17386
imp 17387 89
all 17388
imp 17389 89
imp 17390 89
imp 17384 17391
imp 17392 89
= 7 17164
imp 17394 89
all 17395
imp 17396 89
+ 17169 5
= 525 17398
imp 17399 89
all 17400
imp 17401 89
imp 17402 89
imp 17397 17403
imp 17404 89
imp 17393 17405
imp 17378 17406
spec 17363 168 4359
spec 17407 8 17408
= 372 955
imp 17410 89
all 17411
imp 17412 89
= 2933 6
imp 17414 89
all 17415
imp 17416 89
imp 15565 17417
spec 175 168 4359
spec 17418 584 17419
mp 17413 17420 4359
mp 17374 17409 17421
mp 17066 17422 4359
mp 667 17369 17423
intro 17424
mp 7716 17368 17425
intro 17426
mp 7719 17324 17427
intro 17428
mp 17322 17323 17429
intro 17430
intro 17431
mp 17066 4359 4359
intro 17433
intro 17434
mp 17068 4359 17435
intro 17436
dne 17437
mp 17066 17432 17438
intro 17439
intro 17369
intro 17441
mp 17068 4359 17442
intro 17443
dne 17444
mp 7714 17440 17445
intro 17446
mp 17069 4359 4359
intro 17448
intro 17449
mp 17071 4359 17450
intro 17451
dne 17452
mp 17069 17447 17453
intro 17454
mp 17051 4359 4359
intro 17456
intro 17457
mp 17071 4359 17458
intro 17459
dne 17460
mp 17051 17455 17461
intro 17462
mp 17072 17463 4359
mp 17287 4359 17464
intro 17465
gen 17466
mp 17074 4359 17467
intro 17468
dne 17469
mp 17189 4359 17470
intro 17471
gen 17472
mp 17077 17122 17473
intro 17474
dne 17475
intro 17476
= 8 407
imp 17478 89
all 17479
imp 17480 89
spec 210 1 4359
spec 209 608 17482
spec 1248 1 4359
spec 1247 608 17484
mp 8359 17485 4359
mp 17481 17483 17486
mp 17036 17487 4359
mp 7706 17477 17488
mp 7725 4359 17489
intro 17490
= 651 15508
imp 17492 89
all 17493
imp 17494 89
+ 15513 18
= 525 17496
imp 17497 89
all 17498
imp 17499 89
imp 17500 89
imp 17495 17501
imp 17502 89
imp 17503 89
imp 7870 17504
imp 17505 89
imp 17506 89
imp 15688 17507
imp 17508 89
imp 17509 89
all 17510
imp 17511 89
imp 17512 89
all 17513
imp 17514 89
subst 4322 1 608 4359 4365
* 1870 112
s 17517
= 847 17518
imp 17519 89
all 17520
imp 17521 89
* 1 17518
+ 17523 407
= 127 17524
imp 17525 89
all 17526
imp 17527 89
imp 17528 89
imp 17522 17529
imp 17530 89
imp 9050 638
imp 17532 89
imp 17533 89
imp 9023 17534
imp 17535 89
imp 17536 89
all 17537
imp 17538 89
imp 17539 89
all 17540
imp 17541 89
+ 407 5
s 17543
+ 17544 1
* 2881 112
s 17546
= 17545 17547
imp 17548 89
all 17549
imp 17550 89
* 1 17547
+ 17552 17543
= 127 17553
imp 17554 89
all 17555
imp 17556 89
imp 17557 89
imp 17551 17558
imp 17559 89
imp 17560 89
imp 17542 17561
imp 17562 89
imp 17563 89
imp 17531 17564
imp 17565 89
imp 17566 89
all 17567
imp 17568 89
* 1051 127
s 17570
= 169 17571
imp 17572 89
all 17573
imp 17574 89
* 1 17571
+ 17576 17
= 240 17577
imp 17578 89
all 17579
imp 17580 89
imp 17581 89
imp 17575 17582
imp 17583 89
* 2702 127
s 17585
= 651 17586
imp 17587 89
all 17588
imp 17589 89
* 1 17586
+ 17591 18
= 240 17592
imp 17593 89
all 17594
imp 17595 89
imp 17596 89
imp 17590 17597
imp 17598 89
imp 17599 89
imp 11212 17600
imp 17601 89
imp 17602 89
imp 17584 17603
imp 17604 89
imp 17605 89
all 17606
imp 17607 89
imp 17608 89
spec 17609 525 4359
* 846 17
s 17611
= 1784 17612
imp 17613 89
all 17614
imp 17615 89
* 1 17612
+ 17617 608
= 112 17618
imp 17619 89
all 17620
imp 17621 89
imp 17622 89
imp 17616 17623
imp 17624 89
imp 8511 12264
imp 17626 89
imp 17627 89
imp 8484 17628
imp 17629 89
imp 17630 89
all 17631
imp 17632 89
imp 17633 89
all 17634
imp 17635 89
* 3481 17
s 17637
= 16871 17638
imp 17639 89
all 17640
imp 17641 89
* 1 17638
+ 17643 16869
= 112 17644
imp 17645 89
all 17646
imp 17647 89
imp 17648 89
imp 17642 17649
imp 17650 89
imp 17651 89
imp 17636 17652
imp 17653 89
imp 17654 89
imp 17625 17655
imp 17656 89
spec 17567 240 4359
* 846 127
s 17659
= 1784 17660
imp 17661 89
all 17662
imp 17663 89
* 1 17660
+ 17665 608
= 240 17666
imp 17667 89
all 17668
imp 17669 89
imp 17670 89
imp 17664 17671
imp 17672 89
* 1870 240
s 17674
= 7 17675
imp 17676 89
all 17677
imp 17678 89
* 1 17675
+ 17680 5
= 525 17681
imp 17682 89
all 17683
imp 17684 89
imp 17685 89
imp 17679 17686
imp 17687 89
= 7 17518
imp 17689 89
all 17690
imp 17691 89
+ 17523 5
= 127 17693
imp 17694 89
all 17695
imp 17696 89
imp 17697 89
imp 17692 17698
imp 17699 89
imp 17688 17700
imp 5071 17701
imp 1471 1613
imp 3592 17703
all 17704
spec 17705 608 4359
spec 17702 525 17706
spec 92 609 4359
mp 4792 17707 17708
mp 17673 17709 4359
mp 17625 4359 17710
mp 17636 4359 4359
mp 17651 17712 4359
intro 17713
mp 17654 17711 17714
intro 17715
mp 17657 17658 17716
intro 17717
mp 17569 17610 17718
intro 17719
subst 17515 608 1 17516 17720
mp 7725 4359 17721
intro 17722
mp 17036 17491 17723
intro 17724
dne 17725
intro 17726
gen 17727
mp 8361 17035 17728
intro 17729
mp 16795 17034 17730
intro 17731
mp 16798 16976 17732
intro 17733
mp 16974 16975 17734
intro 17735
intro 17736
mp 16821 4359 4359
intro 17738
intro 17739
mp 16823 4359 17740
intro 17741
dne 17742
mp 16821 17737 17743
intro 17744
intro 17035
intro 17746
mp 16823 4359 17747
intro 17748
dne 17749
mp 16793 17745 17750
intro 17751
mp 16824 17752 4359
mp 16923 4359 17753
intro 17754
gen 17755
mp 16826 4359 17756
intro 17757
dne 17758
mp 16894 4359 17759
intro 17760
gen 17761
mp 16829 16868 17762
intro 17763
dne 17764
intro 17765
mp 3197 4359 4359
intro 17767
intro 17768
mp 3199 4359 17769
intro 17770
dne 17771
mp 3197 17766 17772
intro 17773
mp 1766 4359 4359
intro 17775
intro 17776
mp 3199 4359 17777
intro 17778
dne 17779
mp 1766 17774 17780
intro 17781
mp 3200 4359 4359
intro 17783
intro 17784
mp 3202 4359 17785
intro 17786
dne 17787
mp 3200 17782 17788
intro 17789
mp 371 4359 4359
intro 17791
intro 17792
mp 3202 4359 17793
intro 17794
dne 17795
mp 371 17790 17796
intro 17797
mp 3203 17798 4359
mp 16804 4359 17799
intro 17800
gen 17801
mp 3205 4359 17802
intro 17803
dne 17804
mp 16779 4359 17805
intro 17806
gen 17807
mp 3208 4359 17808
intro 17809
dne 17810
intro 17811
intro 17812
gen 17813
gen 17814
gen 17815
gen 17816
gen 17817
mp 3323 16754 17818
intro 17819
imp 3398 89
all 17821
imp 17822 89
imp 3069 17823
all 17824
imp 2228 89
all 17826
imp 17827 89
ind 3069
spec 17826 51 4359
spec 2401 1 4359
mp 2401 17830 17831
intro 17832
mp 17828 17829 17833
imp 3472 89
all 17835
imp 17836 89
spec 17835 14048 4359
s 5732
+ 17839 1
= 17840 3285
imp 17841 89
all 17842
imp 17843 89
+ 3290 5732
= 17 17845
imp 17846 89
all 17847
imp 17848 89
imp 17849 89
imp 17844 17850
imp 17851 89
imp 17852 89
imp 3448 17853
imp 17854 89
imp 17855 89
imp 424 17856
imp 17857 89
imp 17858 89
all 17859
imp 17860 89
imp 17861 89
all 17862
imp 17863 89
imp 3412 17864
imp 1551 3952
all 17866
all 17867
imp 17868 1627
imp 17869 89
imp 17870 89
imp 424 17871
imp 17872 89
imp 17873 89
all 17874
imp 17875 89
imp 17876 89
all 17877
imp 17878 89
imp 1642 3952
all 17880
all 17881
= 15018 375
imp 17883 89
all 17884
imp 17885 89
+ 380 15016
= 17 17887
imp 17888 89
all 17889
imp 17890 89
imp 17891 89
imp 17886 17892
imp 17893 89
imp 17894 89
imp 17882 17895
imp 17896 89
imp 17897 89
imp 424 17898
imp 17899 89
imp 17900 89
all 17901
imp 17902 89
imp 17903 89
all 17904
imp 17905 89
imp 17879 17906
all 17907
spec 3065 17 4359
spec 17908 5 17909
spec 17865 1 17910
mp 3032 17911 4359
mp 3062 17838 17912
intro 17913
mp 17837 4359 17914
intro 17915
gen 17916
mp 3068 4359 17917
intro 17918
dne 17919
intro 17920
gen 17921
mp 17825 17834 17922
gen 17923
mp 3071 17820 17924
intro 17925
* 240 608
s 17927
+ 17928 1
= 17929 3694
imp 17930 89
all 17931
imp 17932 89
+ 3699 17927
= 17 17934
imp 17935 89
all 17936
imp 17937 89
imp 17938 89
imp 17933 17939
imp 17940 89
imp 17941 89
imp 14901 17942
imp 17943 89
imp 17944 89
imp 424 17945
imp 17946 89
imp 17947 89
all 17948
imp 17949 89
imp 17950 89
all 17951
imp 17952 89
imp 4675 16818
all 17954
all 17955
imp 17956 89
imp 17941 17957
imp 17958 89
imp 17959 89
all 17960
imp 17961 89
imp 17962 89
all 17963
imp 5588 16830
all 17965
all 17966
imp 17967 89
imp 14966 17968
imp 17969 89
imp 17970 89
all 17971
imp 17972 89
imp 17973 89
all 17974
imp 17975 89
* 17 127
spec 1580 261 16866
spec 17976 17977 17978
* 525 407
s 17980
+ 17981 1
= 17982 5609
imp 17983 89
all 17984
imp 17985 89
+ 5614 17980
= 17 17987
imp 17988 89
all 17989
imp 17990 89
imp 17991 89
imp 17986 17992
imp 17993 89
imp 17994 89
imp 14930 17995
imp 17996 89
imp 17997 89
imp 424 17998
imp 17999 89
imp 18000 89
all 18001
imp 18002 89
imp 18003 89
all 18004
imp 18005 89
* 608 584
s 18007
+ 18008 1
= 18009 3597
imp 18010 89
all 18011
imp 18012 89
+ 3602 18007
= 17 18014
imp 18015 89
all 18016
imp 18017 89
imp 18018 89
imp 18013 18019
imp 18020 89
imp 18021 89
imp 3595 18022
imp 18023 89
imp 18024 89
imp 424 18025
imp 18026 89
imp 18027 89
all 18028
imp 18029 89
imp 18030 89
all 18031
imp 18032 89
= 112 417
imp 18034 89
all 18035
imp 18036 89
imp 18037 89
imp 416 18038
imp 18039 89
= 240 3248
imp 18041 89
all 18042
imp 18043 89
imp 18044 89
imp 3247 18045
imp 18046 89
imp 15386 18047
imp 5588 18048
all 18049
all 18050
= 112 17987
imp 18052 89
all 18053
imp 18054 89
imp 18055 89
imp 17986 18056
imp 18057 89
imp 18058 89
imp 18051 18059
imp 18060 89
imp 18061 89
imp 18040 18062
imp 18063 89
imp 18064 89
all 18065
imp 18066 89
spec 18031 5 4359
spec 18065 1 4359
= 412 16978
imp 18070 89
all 18071
imp 18072 89
+ 16983 51
= 127 18074
imp 18075 89
all 18076
imp 18077 89
imp 18078 89
imp 18073 18079
imp 18080 89
= 356 526
imp 18082 89
all 18083
imp 18084 89
imp 16995 17027
spec 17955 0 4359
spec 18086 51 18087
spec 1216 240 4359
mp 18085 18088 18089
mp 18081 18090 4359
mp 424 4359 18091
= 5 608
imp 18093 89
* 433 240
s 18095
= 3939 18096
imp 18097 89
all 18098
imp 18099 89
* 1 18096
+ 18101 3937
= 525 18102
imp 18103 89
all 18104
imp 18105 89
imp 18106 89
imp 18100 18107
imp 18108 89
+ 433 1
= 18110 846
imp 18111 89
all 18112
imp 18113 89
= 17370 1870
imp 18115 89
all 18116
imp 18117 89
= 7 17053
imp 18119 89
all 18120
imp 18121 89
+ 17058 5
= 608 18123
imp 18124 89
all 18125
imp 18126 89
imp 18127 89
imp 18122 18128
imp 18129 89
= 7 654
imp 18131 89
all 18132
imp 18133 89
+ 659 5
= 240 18135
imp 18136 89
all 18137
imp 18138 89
imp 18139 89
imp 18134 18140
imp 18141 89
imp 18130 18142
imp 18118 18143
* 1 407
imp 1566 16817
imp 3592 18146
all 18147
spec 18148 6 4359
spec 18144 18145 18149
= 17370 6
imp 18151 89
all 18152
imp 18153 89
imp 15559 18154
spec 175 6 4359
spec 18155 608 18156
mp 521 18157 4359
mp 18114 18150 18158
= 372 584
imp 18160 89
all 18161
imp 18162 89
= 7 17038
imp 18164 89
all 18165
imp 18166 89
+ 17043 5
= 608 18168
imp 18169 89
all 18170
imp 18171 89
imp 18172 89
imp 18167 18173
imp 18174 89
= 3243 17053
imp 18176 89
all 18177
imp 18178 89
+ 17058 3241
= 608 18180
imp 18181 89
all 18182
imp 18183 89
imp 18184 89
imp 18179 18185
imp 18186 89
imp 18175 18187
imp 18163 18188
* 433 608
s 18190
= 962 18191
imp 18192 89
all 18193
imp 18194 89
* 1 18191
+ 18196 960
= 407 18197
imp 18198 89
all 18199
imp 18200 89
imp 18201 89
imp 18195 18202
imp 18203 89
imp 1566 18204
imp 959 18205
all 18206
spec 18207 5 4359
spec 18189 1 18208
mp 521 18209 4359
all 18148
imp 2877 1599
all 18212
all 18213
= 372 1870
imp 18215 89
all 18216
imp 18217 89
imp 348 18175
imp 18218 18219
imp 18214 18220
* 168 584
s 18222
= 7 18223
imp 18224 89
all 18225
imp 18226 89
* 1 18223
+ 18228 5
= 955 18229
imp 18230 89
all 18231
imp 18232 89
imp 18233 89
imp 18227 18234
imp 18235 89
imp 18236 1566
imp 2698 18237
all 18238
all 18239
imp 16817 1566
imp 3592 18241
imp 18240 18242
all 18243
* 168 955
s 18245
= 7 18246
imp 18247 89
all 18248
imp 18249 89
* 1 18246
+ 18251 5
= 393 18252
imp 18253 89
all 18254
imp 18255 89
imp 18256 89
imp 18250 18257
imp 18258 89
imp 18259 1598
imp 1456 18260
all 18261
all 18262
imp 1471 1598
imp 1606 18264
imp 18263 18265
all 18266
all 18267
* 168 393
s 18269
= 7 18270
imp 18271 89
all 18272
imp 18273 89
* 1 18270
+ 18275 5
= 902 18276
imp 18277 89
all 18278
imp 18279 89
imp 18280 89
imp 18274 18281
imp 18282 89
= 955 1464
imp 18284 89
all 18285
imp 18286 89
imp 18287 89
imp 1462 18288
imp 18289 89
imp 18283 18290
imp 1456 18291
all 18292
all 18293
= 407 1512
imp 18295 89
all 18296
imp 18297 89
imp 18298 89
imp 1510 18299
imp 18300 89
imp 18301 18236
imp 1606 18302
imp 18294 18303
all 18304
all 18305
all 18306
* 168 902
s 18308
= 7 18309
imp 18310 89
all 18311
imp 18312 89
* 1 18309
+ 18314 5
= 483 18315
imp 18316 89
all 18317
imp 18318 89
imp 18319 89
imp 18313 18320
imp 18321 89
imp 18322 1471
imp 1456 18323
all 18324
all 18325
imp 1613 18259
imp 1606 18327
imp 18326 18328
all 18329
all 18330
all 18331
all 18332
= 409 1591
imp 18334 89
all 18335
imp 18336 89
imp 18337 89
imp 1589 18338
imp 18339 89
imp 18340 1471
imp 1456 18341
all 18342
all 18343
= 902 1464
imp 18345 89
all 18346
imp 18347 89
imp 18348 89
imp 1462 18349
imp 18350 89
imp 1613 18351
imp 1606 18352
imp 18344 18353
all 18354
all 18355
all 18356
all 18357
all 18358
spec 1622 240 4359
spec 18359 127 18360
spec 18333 112 18361
spec 18307 17 18362
spec 18268 609 18363
spec 18244 5 18364
spec 18221 1 18365
mp 18211 18366 4359
mp 4675 18367 4359
mp 307 18368 4359
mp 16817 18210 18369
mp 18109 18159 18370
intro 18371
imp 6008 89
imp 18373 15559
imp 121 18374
spec 210 5 4359
spec 18375 608 18376
= 372 6
imp 18378 89
all 18379
imp 18380 89
imp 18381 121
spec 1248 5 4359
spec 18382 608 18383
mp 4675 18384 4359
mp 7492 18377 18385
mp 18094 18386 4359
mp 521 18372 18387
mp 3951 4359 18388
intro 18389
* 17 955
s 18391
+ 18392 1
s 6
* 18394 127
s 18395
= 18393 18396
imp 18397 89
all 18398
imp 18399 89
* 1 18396
+ 18401 18391
= 240 18402
imp 18403 89
all 18404
imp 18405 89
imp 18406 89
imp 18400 18407
imp 18408 89
subst 9966 5 608 4359 10003
* 2881 127
s 18411
= 3243 18412
imp 18413 89
all 18414
imp 18415 89
* 1 18412
+ 18417 3241
= 240 18418
imp 18419 89
all 18420
imp 18421 89
imp 18422 89
imp 18416 18423
imp 18424 89
* 846 112
s 18426
= 7 18427
imp 18428 89
all 18429
imp 18430 89
* 1 18427
+ 18432 5
= 127 18433
imp 18434 89
all 18435
imp 18436 89
imp 18437 89
imp 18431 18438
imp 18439 89
= 1784 18427
imp 18441 89
all 18442
imp 18443 89
+ 18432 608
= 127 18445
imp 18446 89
all 18447
imp 18448 89
imp 18449 89
imp 18444 18450
imp 18451 89
* 1870 127
s 18453
= 847 18454
imp 18455 89
all 18456
imp 18457 89
* 1 18454
+ 18459 407
= 240 18460
imp 18461 89
all 18462
imp 18463 89
imp 18464 89
imp 18458 18465
imp 18466 89
= 7 18454
imp 18468 89
all 18469
imp 18470 89
+ 18459 5
= 240 18472
imp 18473 89
all 18474
imp 18475 89
imp 18476 89
imp 18471 18477
imp 18478 89
imp 18479 9063
imp 18467 18480
* 1051 240
s 18482
= 169 18483
imp 18484 89
all 18485
imp 18486 89
* 1 18483
+ 18488 17
= 525 18489
imp 18490 89
all 18491
imp 18492 89
imp 18493 89
imp 18487 18494
imp 18495 89
= 7 18483
imp 18497 89
all 18498
imp 18499 89
+ 18488 5
= 525 18501
imp 18502 89
all 18503
imp 18504 89
imp 18505 89
imp 18500 18506
imp 18507 89
imp 18508 104
imp 18496 18509
all 18510
imp 18175 104
imp 17051 18512
all 18513
all 18514
= 407 329
imp 18516 89
all 18517
imp 18518 89
imp 18519 89
imp 327 18520
imp 18521 89
= 407 341
imp 18523 89
all 18524
imp 18525 89
imp 18526 89
imp 340 18527
imp 18528 89
imp 18529 104
imp 18522 18530
all 18531
all 18532
all 18533
spec 354 112 4359
spec 18534 17 18535
spec 18515 608 18536
spec 18511 525 18537
spec 18481 1 18538
* 846 240
s 18540
= 1784 18541
imp 18542 89
all 18543
imp 18544 89
* 1 18541
+ 18546 608
= 525 18547
imp 18548 89
all 18549
imp 18550 89
imp 18551 89
imp 18545 18552
imp 18553 89
* 1870 525
s 18555
= 7 18556
imp 18557 89
all 18558
imp 18559 89
* 1 18556
+ 18561 5
= 608 18562
imp 18563 89
all 18564
imp 18565 89
imp 18566 89
imp 18560 18567
imp 18568 89
imp 18569 18479
imp 5071 18570
spec 18148 608 4359
spec 18571 525 18572
mp 4792 18573 17708
mp 18554 18574 4359
mp 18452 18539 18575
= 169 1385
imp 18577 89
all 18578
imp 18579 89
* 1 1385
+ 18581 17
= 240 18582
imp 18583 89
all 18584
imp 18585 89
imp 18586 89
imp 18580 18587
imp 18588 89
subst 18589 5 608 4359 4359
mp 18440 18576 18590
subst 18425 525 1 18591 4359
subst 18409 608 5 18410 18592
mp 3951 4359 18593
intro 18594
mp 18094 18390 18595
intro 18596
dne 18597
intro 18598
intro 18599
gen 18600
gen 18601
mp 14901 4359 18602
mp 17941 18603 4359
intro 18604
mp 17944 18092 18605
intro 18606
mp 17947 18069 18607
intro 18608
mp 18067 18068 18609
intro 18610
intro 18611
mp 17956 4359 4359
intro 18613
intro 18614
mp 17958 4359 18615
intro 18616
dne 18617
mp 17956 18612 18618
intro 18619
mp 17941 4359 4359
intro 18621
intro 18622
mp 17958 4359 18623
intro 18624
dne 18625
mp 17941 18620 18626
intro 18627
mp 17959 18628 4359
mp 18033 4359 18629
intro 18630
gen 18631
mp 17961 4359 18632
intro 18633
dne 18634
mp 18006 4359 18635
intro 18636
gen 18637
mp 17964 17979 18638
intro 18639
dne 18640
intro 18641
mp 1547 4359 4359
intro 18643
intro 18644
mp 3022 4359 18645
intro 18646
dne 18647
mp 1547 18642 18648
intro 18649
mp 3021 4359 4359
intro 18651
intro 18652
mp 3022 4359 18653
intro 18654
dne 18655
mp 3021 18650 18656
intro 18657
mp 3023 4359 4359
intro 18659
intro 18660
mp 3025 4359 18661
intro 18662
dne 18663
mp 3023 18658 18664
intro 18665
mp 3025 4359 15796
intro 18667
dne 18668
mp 424 18666 18669
intro 18670
mp 3026 18671 4359
mp 17953 4359 18672
intro 18673
gen 18674
mp 3028 4359 18675
intro 18676
dne 18677
mp 14898 4359 18678
intro 18679
gen 18680
mp 3031 4359 18681
intro 18682
dne 18683
intro 18684
gen 18685
gen 18686
gen 18687
mp 3066 17926 18688
intro 18689
= 17370 17
imp 18691 89
all 18692
imp 18693 89
imp 18694 191
= 25 261
imp 18696 89
all 18697
imp 18698 89
= 1861 526
imp 5985 89
imp 2880 18701
imp 18702 89
imp 18703 89
imp 424 18704
imp 18705 89
imp 18706 89
all 18707
imp 18708 89
imp 18709 89
all 18710
imp 18711 89
imp 18712 1950
imp 18713 89
imp 18714 89
imp 18700 18715
imp 18716 89
imp 18717 89
all 18718
imp 18719 89
imp 18720 89
all 18721
imp 18722 89
imp 18723 89
all 18724
imp 18725 89
imp 18726 89
all 18727
imp 18728 89
imp 18699 18729
imp 18730 89
imp 18695 18731
imp 18732 89
imp 18733 89
all 18734
imp 18735 89
all 18736
imp 3001 18737
all 18738
imp 1221 191
imp 16121 89
all 18741
imp 18742 89
= 1861 0
imp 4220 1950
imp 18745 89
imp 18746 89
imp 18744 18747
imp 18748 89
imp 18749 89
all 18750
imp 18751 89
imp 18752 89
all 18753
imp 18754 89
imp 18755 89
all 18756
imp 18757 89
imp 18758 89
all 18759
imp 18760 89
imp 18743 18761
imp 18762 89
imp 18740 18763
imp 18764 89
imp 18765 89
all 18766
imp 18767 89
all 18768
ind 3001
imp 1225 2538
imp 216 89
all 18772
imp 18773 89
= 2540 0
imp 4220 2598
imp 18776 89
imp 18777 89
imp 18775 18778
imp 18779 89
imp 18780 89
all 18781
imp 18782 89
imp 18783 89
all 18784
imp 18785 89
imp 18786 89
all 18787
imp 18788 89
imp 18789 89
all 18790
imp 18791 89
imp 18774 18792
imp 18793 89
imp 18771 18794
imp 18795 89
spec 18766 0 4359
imp 1225 18796
spec 2621 0 4359
spec 18798 1 18799
= 0 1
imp 18801 89
imp 18802 1225
imp 97 18803
spec 210 0 4359
spec 18804 1 18805
spec 97 1 4359
mp 97 18806 18807
refl 0
law 18809
subst 191 0 1 4359 18810
mp 191 4359 18811
intro 18812
mp 18802 18808 18813
mp 1225 18800 18814
mp 18796 18797 18815
intro 18816
mp 18768 4359 18817
intro 18818
imp 1225 2113
imp 4220 2840
imp 18821 89
imp 18822 89
imp 18775 18823
imp 18824 89
imp 18825 89
all 18826
imp 18827 89
imp 18828 89
all 18829
imp 18830 89
imp 18831 89
all 18832
imp 18833 89
imp 18834 89
all 18835
imp 18836 89
imp 18774 18837
imp 18838 89
imp 18820 18839
imp 18840 89
spec 18766 51 4359
subst 4322 1 0 4359 4365
spec 2197 0 4359
subst 18841 0 1 18843 18844
mp 18841 18842 18845
intro 18846
mp 18768 4359 18847
intro 18848
mp 192 18819 18849
intro 18850
dne 18851
gen 18852
mp 18769 18770 18853
spec 198 1 4359
mp 192 18855 4359
= 2933 112
imp 18857 89
all 18858
imp 18859 89
imp 18860 191
= 113 238
imp 18862 89
all 18863
imp 18864 89
= 1986 609
imp 2967 2073
imp 18867 89
imp 18868 89
imp 18866 18869
imp 18870 89
imp 18871 89
all 18872
imp 18873 89
imp 18874 89
all 18875
imp 18876 89
imp 18877 89
all 18878
imp 18879 89
imp 18880 89
all 18881
imp 18882 89
imp 18865 18883
imp 18884 89
imp 18861 18885
imp 18886 89
imp 18887 89
all 18888
imp 18889 89
imp 3881 191
= 25 127
imp 18892 89
all 18893
imp 18894 89
= 1861 608
imp 2021 1950
imp 18897 89
imp 18898 89
imp 18896 18899
imp 18900 89
imp 18901 89
all 18902
imp 18903 89
imp 18904 89
all 18905
imp 18906 89
imp 18907 89
all 18908
imp 18909 89
imp 18910 89
all 18911
imp 18912 89
imp 18895 18913
imp 18914 89
imp 18891 18915
imp 18916 89
imp 18917 89
all 18918
= 453 17
imp 18920 89
all 18921
imp 18922 89
imp 18923 191
= 25 240
imp 18925 89
all 18926
imp 18927 89
= 1861 407
imp 2265 1950
imp 18930 89
imp 18931 89
imp 18929 18932
imp 18933 89
imp 18934 89
all 18935
imp 18936 89
imp 18937 89
all 18938
imp 18939 89
imp 18940 89
all 18941
imp 18942 89
imp 18943 89
all 18944
imp 18945 89
imp 18928 18946
imp 18947 89
imp 18924 18948
imp 18949 89
imp 18950 89
all 18951
imp 18952 89
spec 18953 1 4359
= 2755 127
imp 18955 89
all 18956
imp 18957 89
imp 18958 191
= 128 241
imp 18960 89
all 18961
imp 18962 89
= 2634 846
imp 2659 1947
imp 18965 89
imp 18966 89
imp 2796 18967
imp 18968 89
imp 18969 89
imp 18964 18970
imp 18971 89
imp 18972 89
all 18973
imp 18974 89
imp 18975 89
all 18976
imp 18977 89
imp 18978 89
all 18979
imp 18980 89
imp 18981 89
all 18982
imp 18983 89
imp 18963 18984
imp 18985 89
imp 18959 18986
imp 18987 89
imp 18988 89
all 18989
imp 18990 89
= 453 261
imp 18992 89
all 18993
imp 18994 89
imp 18995 191
= 372 240
imp 18997 89
all 18998
imp 18999 89
= 2872 407
imp 2265 2911
imp 19002 89
imp 19003 89
imp 19001 19004
imp 19005 89
imp 19006 89
all 19007
imp 19008 89
imp 19009 89
all 19010
imp 19011 89
imp 19012 89
all 19013
imp 19014 89
imp 19015 89
all 19016
imp 19017 89
imp 19000 19018
imp 19019 89
imp 18996 19020
imp 19021 89
imp 19022 89
all 19023
spec 16462 6 4359
= 15821 240
imp 19026 89
all 19027
imp 19028 89
imp 19029 191
= 402 526
imp 19031 89
all 19032
imp 19033 89
= 408 1870
imp 15843 7464
imp 19036 89
imp 19037 89
imp 19035 19038
imp 19039 89
imp 19040 89
all 19041
imp 19042 89
imp 19043 89
all 19044
imp 19045 89
imp 19046 89
all 19047
imp 19048 89
imp 19049 89
all 19050
imp 19051 89
imp 19034 19052
imp 19053 89
imp 19030 19054
imp 19055 89
imp 19056 89
all 19057
imp 19058 89
imp 18958 216
imp 2659 2803
imp 19061 89
imp 19062 89
imp 2796 19063
imp 19064 89
imp 19065 89
imp 18964 19066
imp 19067 89
imp 19068 89
all 19069
imp 19070 89
imp 19071 89
all 19072
imp 19073 89
imp 19074 89
all 19075
imp 19076 89
imp 19077 89
all 19078
imp 19079 89
imp 18963 19080
imp 19081 89
imp 19060 19082
imp 19083 89
spec 19057 8 4359
= 15821 5
imp 19086 89
all 19087
imp 19088 89
= 18 0
imp 19089 19090
= 8 526
imp 19092 89
all 19093
imp 19094 89
= 2540 1870
* 59 11768
= 19097 17
imp 19098 89
imp 553 19099
imp 19100 89
imp 19101 89
imp 2589 19102
imp 19103 89
imp 19104 89
imp 15843 19105
imp 19106 89
imp 19107 89
imp 19096 19108
imp 19109 89
imp 19110 89
all 19111
imp 19112 89
imp 19113 89
all 19114
imp 19115 89
imp 19116 89
all 19117
imp 19118 89
imp 19119 89
all 19120
imp 19121 89
imp 19095 19122
imp 19123 89
imp 19091 19124
imp 19125 89
subst 8850 112 168 4359 8948
imp 16399 400
imp 2265 2048
imp 19129 89
imp 19130 89
imp 16405 19131
imp 19132 89
imp 19133 89
all 19134
imp 19135 89
imp 19136 89
all 19137
imp 19138 89
imp 19139 89
all 19140
imp 19141 89
imp 19142 89
all 19143
imp 19144 89
imp 16404 19145
imp 19146 89
imp 19128 19147
imp 19148 89
imp 3885 3348
imp 2659 3355
imp 19151 89
imp 19152 89
imp 3915 19153
imp 19154 89
imp 19155 89
imp 3891 19156
imp 19157 89
imp 19158 89
all 19159
imp 19160 89
imp 19161 89
all 19162
imp 19163 89
imp 19164 89
all 19165
imp 19166 89
imp 19167 89
all 19168
imp 19169 89
imp 3890 19170
imp 19171 89
imp 19150 19172
imp 19173 89
= 3488 238
imp 19175 89
all 19176
imp 19177 89
imp 19178 191
= 239 525
imp 19180 89
all 19181
imp 19182 89
= 2693 584
imp 3915 2732
imp 19185 89
imp 19186 89
imp 19184 19187
imp 19188 89
imp 19189 89
all 19190
imp 19191 89
imp 19192 89
all 19193
imp 19194 89
imp 19195 89
all 19196
imp 19197 89
imp 19198 89
all 19199
imp 19200 89
imp 19183 19201
imp 19202 89
imp 19179 19203
imp 19204 89
= 15821 238
imp 19206 89
all 19207
imp 19208 89
imp 19209 16121
= 239 526
imp 19211 89
all 19212
imp 19213 89
= 2693 1870
imp 2729 16129
imp 19216 89
imp 19217 89
imp 15843 19218
imp 19219 89
imp 19220 89
imp 19215 19221
imp 19222 89
imp 19223 89
all 19224
imp 19225 89
imp 19226 89
all 19227
imp 19228 89
imp 19229 89
all 19230
imp 19231 89
imp 19232 89
all 19233
imp 19234 89
imp 19214 19235
imp 19236 89
imp 19210 19237
imp 19238 89
imp 19205 19239
imp 19174 19240
= 1784 241
imp 19242 89
all 19243
imp 19244 89
imp 19245 191
= 453 608
imp 19247 89
all 19248
imp 19249 89
= 15831 955
imp 1830 15883
imp 19252 89
imp 19253 89
imp 19251 19254
imp 19255 89
imp 19256 89
all 19257
imp 19258 89
imp 19259 89
all 19260
imp 19261 89
imp 19262 89
all 19263
imp 19264 89
imp 19265 89
all 19266
imp 19267 89
imp 19250 19268
imp 19269 89
imp 19246 19270
imp 19271 89
= 15907 241
imp 19273 89
all 19274
imp 19275 89
imp 19276 216
= 453 609
imp 19278 89
all 19279
imp 19280 89
= 15831 1051
imp 15855 2803
imp 19283 89
imp 19284 89
imp 15944 19285
imp 19286 89
imp 19287 89
imp 19282 19288
imp 19289 89
imp 19290 89
all 19291
imp 19292 89
imp 19293 89
all 19294
imp 19295 89
imp 19296 89
all 19297
imp 19298 89
imp 19299 89
all 19300
imp 19301 89
imp 19281 19302
imp 19303 89
imp 19277 19304
imp 19305 89
imp 19272 19306
imp 3240 19307
all 19308
spec 16325 17 16326
spec 19309 5 19310
spec 19241 1 19311
mp 19149 19312 4359
mp 19022 19313 4359
subst 19126 168 112 19127 19314
mp 19084 19085 19315
intro 19316
mp 19059 4359 19317
intro 19318
gen 19319
mp 19024 19025 19320
intro 19321
dne 19322
mp 18991 4359 19323
intro 19324
gen 19325
mp 18919 18954 19326
intro 19327
dne 19328
mp 18890 4359 19329
intro 19330
gen 19331
mp 196 18856 19332
intro 19333
dne 19334
mp 18736 4359 19335
intro 19336
= 18110 5
imp 19338 89
all 19339
imp 19340 89
imp 19341 2113
= 8 168
imp 19343 89
all 19344
imp 19345 89
= 2540 241
imp 3592 449
all 19348
all 19349
= 453 3597
imp 19351 89
all 19352
imp 19353 89
+ 3602 240
= 17 19355
imp 19356 89
all 19357
imp 19358 89
imp 19359 89
imp 19354 19360
imp 19361 89
imp 19362 89
imp 19350 19363
imp 19364 89
imp 19365 89
imp 424 19366
imp 19367 89
imp 19368 89
all 19369
imp 19370 89
imp 19371 89
all 19372
imp 19373 89
imp 19374 2840
imp 19375 89
imp 19376 89
imp 19347 19377
imp 19378 89
imp 19379 89
all 19380
imp 19381 89
imp 19382 89
all 19383
imp 19384 89
imp 19385 89
all 19386
imp 19387 89
imp 19388 89
all 19389
imp 19390 89
imp 19346 19391
imp 19392 89
imp 19342 19393
imp 19394 89
spec 18734 51 4359
= 17370 5
imp 19397 89
all 19398
imp 19399 89
imp 19400 2113
= 8 261
imp 19402 89
all 19403
imp 19404 89
= 2540 526
imp 18712 2840
imp 19407 89
imp 19408 89
imp 19406 19409
imp 19410 89
imp 19411 89
all 19412
imp 19413 89
imp 19414 89
all 19415
imp 19416 89
imp 19417 89
all 19418
imp 19419 89
imp 19420 89
all 19421
imp 19422 89
imp 19405 19423
imp 19424 89
imp 19401 19425
imp 19426 89
spec 2197 6 4359
subst 19427 0 1 18843 19428
mp 19395 19396 19429
intro 19430
mp 18736 4359 19431
intro 19432
mp 192 19337 19433
intro 19434
dne 19435
gen 19436
intro 19437
gen 19438
mp 18739 18854 19439
mp 3002 18690 19440
intro 19441
imp 1980 89
imp 8215 89
= 17 112
imp 19445 89
imp 5811 89
imp 19447 15565
imp 1504 19448
spec 210 17 4359
spec 19449 112 19450
= 453 5
imp 19452 89
all 19453
imp 19454 89
imp 19455 89
= 8 240
imp 19457 89
all 19458
imp 19459 89
imp 19456 19460
spec 1192 112 4359
spec 19461 17 19462
mp 19443 19463 4359
mp 1985 19451 19464
subst 8951 17 112 4359 9581
mp 8215 4359 19466
intro 19467
mp 19446 19465 19468
imp 2759 19090
imp 2729 19102
imp 19471 89
imp 19472 89
imp 2796 19473
imp 19474 89
imp 19475 89
imp 2761 19476
imp 19477 89
imp 19478 89
all 19479
imp 19480 89
imp 19481 89
all 19482
imp 19483 89
imp 19484 89
all 19485
imp 19486 89
imp 19487 89
all 19488
imp 19489 89
imp 245 19490
imp 19491 89
imp 19470 19492
imp 19493 89
imp 2687 400
imp 2729 559
imp 19496 89
imp 19497 89
imp 2265 19498
imp 19499 89
imp 19500 89
imp 2694 19501
imp 19502 89
imp 19503 89
all 19504
imp 19505 89
imp 19506 89
all 19507
imp 19508 89
imp 19509 89
all 19510
imp 19511 89
imp 19512 89
all 19513
imp 19514 89
imp 2692 19515
imp 19516 89
imp 19495 19517
imp 19518 89
imp 2628 3348
imp 2265 19153
imp 19521 89
imp 19522 89
imp 2635 19523
imp 19524 89
imp 19525 89
all 19526
imp 19527 89
imp 19528 89
all 19529
imp 19530 89
imp 19531 89
all 19532
imp 19533 89
imp 19534 89
all 19535
imp 19536 89
imp 2633 19537
imp 19538 89
imp 19520 19539
imp 19540 89
+ 238 5
= 19542 240
imp 16059 9216
imp 517 9223
imp 19545 89
imp 19546 89
imp 3915 19547
imp 19548 89
imp 19549 89
imp 16065 19550
imp 19551 89
imp 19552 89
all 19553
imp 19554 89
imp 19555 89
all 19556
imp 19557 89
imp 19558 89
all 19559
imp 19560 89
imp 19561 89
all 19562
imp 19563 89
imp 16064 19564
imp 19565 89
imp 19544 19566
imp 19567 89
= 113 0
imp 15825 19569
+ 608 127
* 59 19571
= 19572 17
imp 19573 89
imp 553 19574
imp 19575 89
imp 19576 89
imp 15855 19577
imp 19578 89
imp 19579 89
imp 15843 19580
imp 19581 89
imp 19582 89
imp 15832 19583
imp 19584 89
imp 19585 89
all 19586
imp 19587 89
imp 19588 89
all 19589
imp 19590 89
imp 19591 89
all 19592
imp 19593 89
imp 19594 89
all 19595
imp 19596 89
imp 15830 19597
imp 19598 89
imp 19570 19599
imp 19600 89
imp 16120 19601
imp 19568 19602
imp 19543 19603
+ 241 17
= 19605 525
imp 19606 16235
all 19607
+ 526 17
= 19609 608
= 847 608
imp 19611 89
all 19612
imp 19613 89
imp 19614 400
= 5769 407
imp 19616 89
all 19617
imp 19618 89
= 7749 393
imp 894 7777
imp 19621 89
imp 19622 89
imp 19620 19623
imp 19624 89
imp 19625 89
all 19626
imp 19627 89
imp 19628 89
all 19629
imp 19630 89
imp 19631 89
all 19632
imp 19633 89
imp 19634 89
all 19635
imp 19636 89
imp 19619 19637
imp 19638 89
imp 19615 19639
imp 19640 89
= 847 609
imp 19642 89
all 19643
imp 19644 89
imp 19645 191
= 1784 407
imp 19647 89
all 19648
imp 19649 89
+ 1051 112
= 19651 393
= 239 10828
imp 19653 89
all 19654
imp 19655 89
+ 10833 127
= 17 19657
imp 19658 89
all 19659
imp 19660 89
imp 19661 89
imp 19656 19662
imp 19663 89
imp 19664 89
imp 15920 19665
imp 19666 89
imp 19667 89
imp 424 19668
imp 19669 89
imp 19670 89
all 19671
imp 19672 89
imp 19673 89
all 19674
imp 19675 89
imp 19676 1947
imp 19677 89
imp 19678 89
imp 894 19679
imp 19680 89
imp 19681 89
imp 19652 19682
imp 19683 89
imp 19684 89
all 19685
imp 19686 89
imp 19687 89
all 19688
imp 19689 89
imp 19690 89
all 19691
imp 19692 89
imp 19693 89
all 19694
imp 19695 89
imp 19650 19696
imp 19697 89
imp 19646 19698
imp 19699 89
= 3482 609
imp 19701 89
all 19702
imp 19703 89
imp 19704 216
= 1784 846
imp 19706 89
all 19707
imp 19708 89
= 19651 394
imp 19676 2803
imp 19711 89
imp 19712 89
imp 3529 19713
imp 19714 89
imp 19715 89
imp 19710 19716
imp 19717 89
imp 19718 89
all 19719
imp 19720 89
imp 19721 89
all 19722
imp 19723 89
imp 19724 89
all 19725
imp 19726 89
imp 19727 89
all 19728
imp 19729 89
imp 19709 19730
imp 19731 89
imp 19705 19732
imp 19733 89
imp 19700 19734
imp 19641 19735
imp 19610 19736
all 19737
all 19738
= 2623 407
= 2403 127
imp 19741 89
all 19742
imp 19743 89
imp 19744 400
= 128 584
imp 19746 89
all 19747
imp 19748 89
= 2634 902
imp 2448 2662
imp 19751 89
imp 19752 89
imp 19750 19753
imp 19754 89
imp 19755 89
all 19756
imp 19757 89
imp 19758 89
all 19759
imp 19760 89
imp 19761 89
all 19762
imp 19763 89
imp 19764 89
all 19765
imp 19766 89
imp 19749 19767
imp 19768 89
imp 19745 19769
imp 19770 89
= 2403 238
imp 19772 89
all 19773
imp 19774 89
imp 19775 191
= 239 584
imp 19777 89
all 19778
imp 19779 89
= 2693 902
imp 2448 2732
imp 19782 89
imp 19783 89
imp 19781 19784
imp 19785 89
imp 19786 89
all 19787
imp 19788 89
imp 19789 89
all 19790
imp 19791 89
imp 19792 89
all 19793
imp 19794 89
imp 19795 89
all 19796
imp 19797 89
imp 19780 19798
imp 19799 89
imp 19776 19800
imp 19801 89
= 4069 238
imp 19803 89
all 19804
imp 19805 89
imp 19806 216
= 239 1870
imp 19808 89
all 19809
imp 19810 89
= 2693 903
imp 4114 2806
imp 19813 89
imp 19814 89
imp 19812 19815
imp 19816 89
imp 19817 89
all 19818
imp 19819 89
imp 19820 89
all 19821
imp 19822 89
imp 19823 89
all 19824
imp 19825 89
imp 19826 89
all 19827
imp 19828 89
imp 19811 19829
imp 19830 89
imp 19807 19831
imp 19832 89
imp 19802 19833
imp 19771 19834
imp 19740 19835
all 19836
all 19837
all 19838
spec 2834 127 4359
spec 19839 112 19840
spec 19739 1 19841
spec 19608 17 19842
spec 19604 5 19843
mp 2868 19844 4359
mp 19541 19845 4359
mp 19519 19846 4359
mp 19494 4359 19847
intro 19848
gen 19849
mp 2870 19469 19850
intro 19851
dne 19852
mp 2991 4359 19853
intro 19854
imp 2759 191
imp 2796 2732
imp 19857 89
imp 19858 89
imp 2761 19859
imp 19860 89
imp 19861 89
all 19862
imp 19863 89
imp 19864 89
all 19865
imp 19866 89
imp 19867 89
all 19868
imp 19869 89
imp 19870 89
all 19871
imp 19872 89
imp 245 19873
imp 19874 89
imp 19856 19875
imp 19876 89
= 1 18
= 13 51
= 372 112
imp 19880 89
all 19881
imp 19882 89
imp 19883 2113
= 113 112
imp 19885 89
all 19886
imp 19887 89
= 1986 525
imp 2045 2173
imp 19890 89
imp 19891 89
imp 1897 19892
imp 19893 89
imp 19894 89
imp 19889 19895
imp 19896 89
imp 19897 89
all 19898
imp 19899 89
imp 19900 89
all 19901
imp 19902 89
imp 19903 89
all 19904
imp 19905 89
imp 19906 89
all 19907
imp 19908 89
imp 19888 19909
imp 19910 89
imp 19884 19911
imp 19912 89
imp 19883 400
imp 1897 2048
imp 19915 89
imp 19916 89
imp 19889 19917
imp 19918 89
imp 19919 89
all 19920
imp 19921 89
imp 19922 89
all 19923
imp 19924 89
imp 19925 89
all 19926
imp 19927 89
imp 19928 89
all 19929
imp 19930 89
imp 19888 19931
imp 19932 89
imp 19914 19933
imp 19934 89
= 239 127
imp 19936 89
all 19937
imp 19938 89
imp 19939 3348
= 128 127
imp 19941 89
all 19942
imp 19943 89
= 2634 608
imp 2021 19153
imp 19946 89
imp 19947 89
imp 19945 19948
imp 19949 89
imp 19950 89
all 19951
imp 19952 89
imp 19953 89
all 19954
imp 19955 89
imp 19956 89
all 19957
imp 19958 89
imp 19959 89
all 19960
imp 19961 89
imp 19944 19962
imp 19963 89
imp 19940 19964
imp 19965 89
imp 19939 191
imp 2021 18967
imp 19968 89
imp 19969 89
imp 19945 19970
imp 19971 89
imp 19972 89
all 19973
imp 19974 89
imp 19975 89
all 19976
imp 19977 89
imp 19978 89
all 19979
imp 19980 89
imp 19981 89
all 19982
imp 19983 89
imp 19944 19984
imp 19985 89
imp 19967 19986
imp 19987 89
imp 19988 6008
imp 19966 19989
= 453 240
imp 19991 89
all 19992
imp 19993 89
imp 19994 400
= 402 240
imp 19996 89
all 19997
imp 19998 89
= 408 407
imp 2265 562
imp 20001 89
imp 20002 89
imp 20000 20003
imp 20004 89
imp 20005 89
all 20006
imp 20007 89
imp 20008 89
all 20009
imp 20010 89
imp 20011 89
all 20012
imp 20013 89
imp 20014 89
all 20015
imp 20016 89
imp 19999 20017
imp 20018 89
imp 19995 20019
imp 20020 89
imp 19994 191
imp 2265 7464
imp 20023 89
imp 20024 89
imp 20000 20025
imp 20026 89
imp 20027 89
all 20028
imp 20029 89
imp 20030 89
all 20031
imp 20032 89
imp 20033 89
all 20034
imp 20035 89
imp 20036 89
all 20037
imp 20038 89
imp 19999 20039
imp 20040 89
imp 20022 20041
imp 20042 89
imp 20043 104
imp 20021 20044
all 20045
= 3488 112
imp 20047 89
all 20048
imp 20049 89
imp 20050 400
= 113 525
imp 20052 89
all 20053
imp 20054 89
= 1986 584
imp 3915 2048
imp 20057 89
imp 20058 89
imp 20056 20059
imp 20060 89
imp 20061 89
all 20062
imp 20063 89
imp 20064 89
all 20065
imp 20066 89
imp 20067 89
all 20068
imp 20069 89
imp 20070 89
all 20071
imp 20072 89
imp 20055 20073
imp 20074 89
imp 20051 20075
imp 20076 89
imp 20050 191
imp 3915 2073
imp 20079 89
imp 20080 89
imp 20056 20081
imp 20082 89
imp 20083 89
all 20084
imp 20085 89
imp 20086 89
all 20087
imp 20088 89
imp 20089 89
all 20090
imp 20091 89
imp 20092 89
all 20093
imp 20094 89
imp 20055 20095
imp 20096 89
imp 20078 20097
imp 20098 89
imp 20099 104
imp 20077 20100
all 20101
all 20102
spec 2099 17 4359
spec 20103 17 20104
spec 20046 5 20105
spec 19990 51 20106
= 7 127
imp 20108 89
all 20109
imp 20110 89
imp 20111 3348
= 2634 127
imp 2143 19153
imp 20114 89
imp 20115 89
imp 20113 20116
imp 20117 89
imp 20118 89
all 20119
imp 20120 89
imp 20121 89
all 20122
imp 20123 89
imp 20124 89
all 20125
imp 20126 89
imp 20127 89
all 20128
imp 20129 89
imp 1504 20130
imp 20131 89
imp 20112 20132
imp 20133 89
subst 20134 112 17 4359 4359
mp 19935 20107 20135
spec 2861 17 4359
mp 19913 20136 20137
subst 9966 5 51 20138 10003
= 356 51
imp 2753 191
imp 2687 20141
imp 16459 191
imp 16432 20143
all 20144
spec 1975 112 4359
spec 20145 168 20146
spec 20142 1 20147
= 7 238
imp 20149 89
all 20150
imp 20151 89
subst 8850 112 17 4359 8948
spec 92 168 4359
subst 20152 17 112 20153 20154
mp 2866 20148 20155
mp 2932 20156 4359
subst 4322 1 0 20157 4365
subst 20140 0 1 20158 10012
subst 19879 51 5 20139 20159
subst 19878 8 51 20160 6249
imp 20152 2113
= 2693 127
imp 2729 2173
imp 20164 89
imp 20165 89
imp 2143 20166
imp 20167 89
imp 20168 89
imp 20163 20169
imp 20170 89
imp 20171 89
all 20172
imp 20173 89
imp 20174 89
all 20175
imp 20176 89
imp 20177 89
all 20178
imp 20179 89
imp 20180 89
all 20181
imp 20182 89
imp 15565 20183
imp 20184 89
imp 20162 20185
imp 20186 89
= 261 193
refl 168
law 20189
subst 20188 17 112 20153 20190
spec 2861 168 4359
subst 20187 168 261 20191 20192
subst 19877 51 8 20161 20193
mp 2991 4359 20194
intro 20195
mp 19444 19855 20196
intro 20197
dne 20198
mp 2991 4359 20199
intro 20200
= 13 0
imp 2628 191
imp 2265 18967
imp 20204 89
imp 20205 89
imp 2635 20206
imp 20207 89
imp 20208 89
all 20209
imp 20210 89
imp 20211 89
all 20212
imp 20213 89
imp 20214 89
all 20215
imp 20216 89
imp 20217 89
all 20218
imp 20219 89
imp 2633 20220
imp 20221 89
imp 20203 20222
imp 20223 89
imp 20224 191
imp 2628 20225
spec 20145 17 20146
spec 20226 5 20227
mp 1980 20228 4359
mp 2069 20229 4359
subst 9966 5 0 20230 10003
= 2 0
= 113 261
imp 20233 89
all 20234
imp 20235 89
imp 1504 19455
imp 2628 20237
= 3488 5
imp 20239 89
all 20240
imp 20241 89
imp 108 20242
imp 16432 20243
all 20244
spec 125 261 4359
spec 20245 17 20246
spec 20238 168 20247
mp 1980 20248 4359
spec 102 17 4359
mp 20236 20249 20250
mp 2866 20148 20251
mp 2932 20252 4359
subst 4322 1 0 20253 4365
add0 0
law 20255
subst 20232 0 1 20254 20256
subst 20202 0 5 20231 20257
subst 19878 8 0 20258 6249
= 2755 5
imp 20260 89
all 20261
imp 20262 89
imp 20263 2538
= 8 241
imp 20265 89
all 20266
imp 20267 89
= 2540 846
imp 2796 2598
imp 20270 89
imp 20271 89
imp 20269 20272
imp 20273 89
imp 20274 89
all 20275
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
imp 20268 20286
imp 20287 89
imp 20264 20288
imp 20289 89
imp 20263 20290
spec 2621 261 4359
spec 20291 168 20292
= 2755 6
imp 20294 89
all 20295
imp 20296 89
imp 19455 20297
spec 175 261 4359
spec 20298 17 20299
mp 1980 20300 4359
mp 2937 20293 20301
subst 19877 0 8 20259 20302
mp 2991 4359 20303
intro 20304
mp 19443 20201 20305
intro 20306
dne 20307
intro 20308
intro 20309
gen 20310
gen 20311
gen 20312
gen 20313
mp 2997 19442 20314
intro 20315
spec 1678 1 4359
= 169 17
imp 20318 89
all 20319
imp 20320 89
imp 20321 2113
= 25 17
imp 20323 89
all 20324
imp 20325 89
= 1861 240
imp 1924 2173
imp 20328 89
imp 20329 89
imp 2565 20330
imp 20331 89
imp 20332 89
imp 20327 20333
imp 20334 89
imp 20335 89
all 20336
imp 20337 89
imp 20338 89
all 20339
imp 20340 89
imp 20341 89
all 20342
imp 20343 89
imp 20344 89
all 20345
imp 20346 89
imp 20326 20347
imp 20348 89
imp 20322 20349
imp 20350 89
* 52 51
= 20352 1
+ 5 0
= 20354 5
+ 17 0
= 20356 17
= 2168 5
imp 20358 19913
imp 1691 20359
imp 1778 20360
imp 1778 20361
imp 20357 20362
= 5815 112
imp 16570 89
imp 524 20365
imp 20366 89
imp 20367 89
imp 424 20368
imp 20369 89
imp 20370 89
all 20371
imp 20372 89
imp 20373 89
all 20374
imp 20375 89
imp 705 89
imp 524 20377
imp 20378 89
imp 20379 89
imp 424 20380
imp 20381 89
imp 20382 89
all 20383
imp 20384 89
imp 20385 89
all 20386
imp 20387 89
imp 19939 2113
imp 2659 2173
imp 20390 89
imp 20391 89
imp 2021 20392
imp 20393 89
imp 20394 89
imp 19945 20395
imp 20396 89
imp 20397 89
all 20398
imp 20399 89
imp 20400 89
all 20401
imp 20402 89
imp 20403 89
all 20404
imp 20405 89
imp 20406 89
all 20407
imp 20408 89
imp 19944 20409
imp 20410 89
imp 20389 20411
imp 20412 89
imp 2169 20413
imp 1691 20414
imp 20388 20415
imp 20376 20416
imp 20364 20417
all 20418
+ 127 0
= 20420 127
imp 19994 2113
imp 517 2173
imp 20423 89
imp 20424 89
imp 2265 20425
imp 20426 89
imp 20427 89
imp 20000 20428
imp 20429 89
imp 20430 89
all 20431
imp 20432 89
imp 20433 89
all 20434
imp 20435 89
imp 20436 89
all 20437
imp 20438 89
imp 20439 89
all 20440
imp 20441 89
imp 19999 20442
imp 20443 89
imp 20422 20444
imp 20445 89
imp 2169 20446
imp 1691 20447
imp 2589 20448
imp 2143 20449
imp 20421 20450
all 20451
all 20452
= 3488 525
imp 20454 89
all 20455
imp 20456 89
imp 20457 2113
= 853 525
imp 20459 89
all 20460
imp 20461 89
= 858 584
imp 930 2173
imp 20464 89
imp 20465 89
imp 3915 20466
imp 20467 89
imp 20468 89
imp 20463 20469
imp 20470 89
imp 20471 89
all 20472
imp 20473 89
imp 20474 89
all 20475
imp 20476 89
imp 20477 89
all 20478
imp 20479 89
imp 20480 89
all 20481
imp 20482 89
imp 20462 20483
imp 20484 89
imp 20458 20485
imp 20486 89
imp 2169 20487
imp 553 20488
imp 1924 20489
imp 2565 20490
imp 20327 20491
all 20492
all 20493
all 20494
= 1784 608
imp 20496 89
all 20497
imp 20498 89
imp 20499 1789
= 5769 608
imp 20501 89
all 20502
imp 20503 89
= 7749 955
imp 7774 1836
imp 20506 89
imp 20507 89
imp 1830 20508
imp 20509 89
imp 20510 89
imp 20505 20511
imp 20512 89
imp 20513 89
all 20514
imp 20515 89
imp 20516 89
all 20517
imp 20518 89
imp 20519 89
all 20520
imp 20521 89
imp 20522 89
all 20523
imp 20524 89
imp 20504 20525
imp 20526 89
imp 20500 20527
imp 20528 89
imp 1926 20529
imp 553 20530
imp 2045 20531
imp 1897 20532
imp 19889 20533
all 20534
all 20535
all 20536
all 20537
imp 851 1789
imp 894 1839
imp 20540 89
imp 20541 89
imp 859 20542
imp 20543 89
imp 20544 89
all 20545
imp 20546 89
imp 20547 89
all 20548
imp 20549 89
imp 20550 89
all 20551
imp 20552 89
imp 20553 89
all 20554
imp 20555 89
imp 857 20556
imp 20557 89
imp 20539 20558
imp 20559 89
imp 1926 20560
imp 553 20561
imp 1924 20562
imp 2021 20563
imp 18896 20564
all 20565
all 20566
all 20567
all 20568
all 20569
spec 2111 5 4359
spec 20570 5 20571
spec 20538 51 20572
spec 20495 0 20573
spec 20453 1 20574
spec 20419 1 20575
spec 20363 51 20576
add0 5
law 20578
mp 20355 20577 20579
mp 1638 20580 4359
mp 1638 20581 4359
mp 1212 20582 4359
* 5 51
* 20584 51
= 20585 1
spec 53 1 4359
= 20585 52
refl 20352
law 20589
subst 20588 52 1 20587 20590
subst 20586 52 1 20587 20591
mp 20353 20583 20592
mp 20351 4359 20593
intro 20594
gen 20595
mp 1677 20317 20596
intro 20597
dne 20598
gen 20599
mp 2862 20316 20600
intro 20601
imp 1900 994
imp 20603 89
imp 20604 89
imp 424 20605
imp 20606 89
imp 20607 89
all 20608
imp 20609 89
imp 20610 89
all 20611
imp 20612 89
imp 20613 89
all 20614
spec 1678 127 4359
imp 15825 19090
imp 15855 19102
imp 20618 89
imp 20619 89
imp 15843 20620
imp 20621 89
imp 20622 89
imp 15832 20623
imp 20624 89
imp 20625 89
all 20626
imp 20627 89
imp 20628 89
all 20629
imp 20630 89
imp 20631 89
all 20632
imp 20633 89
imp 20634 89
all 20635
imp 20636 89
imp 15830 20637
imp 20638 89
imp 20617 20639
imp 20640 89
= 8845 0
imp 15911 20642
* 59 16869
= 20644 17
imp 20645 89
imp 553 20646
imp 20647 89
imp 20648 89
imp 3564 20649
imp 20650 89
imp 20651 89
imp 15944 20652
imp 20653 89
imp 20654 89
imp 15917 20655
imp 20656 89
imp 20657 89
all 20658
imp 20659 89
imp 20660 89
all 20661
imp 20662 89
imp 20663 89
all 20664
imp 20665 89
imp 20666 89
all 20667
imp 20668 89
imp 15916 20669
imp 20670 89
imp 20643 20671
imp 20672 89
imp 19704 18775
* 59 16895
= 20675 17
imp 20676 89
imp 553 20677
imp 20678 89
imp 20679 89
imp 19676 20680
imp 20681 89
imp 20682 89
imp 3529 20683
imp 20684 89
imp 20685 89
imp 19710 20686
imp 20687 89
imp 20688 89
all 20689
imp 20690 89
imp 20691 89
all 20692
imp 20693 89
imp 20694 89
all 20695
imp 20696 89
imp 20697 89
all 20698
imp 20699 89
imp 19709 20700
imp 20701 89
imp 20674 20702
imp 20703 89
* 241 1
* 527 20705
* 20706 2540
* 609 17
= 20707 20708
+ 18427 1
= 20710 3597
imp 20711 89
all 20712
imp 20713 89
+ 3602 18426
= 17 20715
imp 20716 89
all 20717
imp 20718 89
imp 20719 89
imp 20714 20720
imp 20721 89
imp 20722 89
imp 19350 20723
imp 20724 89
imp 20725 89
imp 424 20726
imp 20727 89
imp 20728 89
all 20729
imp 20730 89
imp 20731 89
all 20732
imp 20733 89
+ 18454 1
= 20735 2883
imp 20736 89
all 20737
imp 20738 89
+ 2888 18453
= 17 20740
imp 20741 89
all 20742
imp 20743 89
imp 20744 89
imp 20739 20745
imp 20746 89
imp 20747 89
imp 2880 20748
imp 20749 89
imp 20750 89
imp 424 20751
imp 20752 89
imp 20753 89
all 20754
imp 20755 89
imp 20756 89
all 20757
imp 20758 89
+ 18483 1
= 20760 2704
imp 20761 89
all 20762
imp 20763 89
+ 2709 18482
= 17 20765
imp 20766 89
all 20767
imp 20768 89
imp 20769 89
imp 20764 20770
imp 20771 89
imp 20772 89
imp 2701 20773
imp 20774 89
imp 20775 89
imp 424 20776
imp 20777 89
imp 20778 89
all 20779
imp 20780 89
imp 20781 89
all 20782
imp 20783 89
+ 526 241
= 20785 609
+ 609 526
= 20787 846
* 394 525
s 20789
+ 20790 1
= 20791 2771
imp 20792 89
all 20793
imp 20794 89
+ 2776 20789
= 17 20796
imp 20797 89
all 20798
imp 20799 89
imp 20800 89
imp 20795 20801
imp 20802 89
imp 20803 89
imp 2768 20804
imp 20805 89
imp 20806 89
imp 424 20807
imp 20808 89
imp 20809 89
all 20810
imp 20811 89
imp 20812 89
all 20813
imp 20814 89
imp 2880 5709
imp 20816 89
imp 20817 89
imp 424 20818
imp 20819 89
imp 20820 89
all 20821
imp 20822 89
imp 20823 89
all 20824
imp 20825 89
* 20708 1
* 20827 2797
= 20828 18426
= 4069 846
imp 20830 89
all 20831
imp 20832 89
= 2797 0
imp 20833 20834
= 847 1870
imp 20836 89
all 20837
imp 20838 89
= 4798 903
+ 584 407
* 59 20841
= 20842 17
imp 20843 89
imp 553 20844
imp 20845 89
imp 20846 89
imp 4823 20847
imp 20848 89
imp 20849 89
imp 4114 20850
imp 20851 89
imp 20852 89
imp 20840 20853
imp 20854 89
imp 20855 89
all 20856
imp 20857 89
imp 20858 89
all 20859
imp 20860 89
imp 20861 89
all 20862
imp 20863 89
imp 20864 89
all 20865
imp 20866 89
imp 20839 20867
imp 20868 89
imp 20835 20869
imp 20870 89
imp 20829 20871
imp 20826 20872
imp 20784 20873
imp 20815 20874
imp 20788 20875
+ 846 609
= 20877 1870
* 903 608
s 20879
+ 20880 1
= 20881 3539
imp 20882 89
all 20883
imp 20884 89
+ 3544 20879
= 17 20886
imp 20887 89
all 20888
imp 20889 89
imp 20890 89
imp 20885 20891
imp 20892 89
imp 20893 89
imp 3536 20894
imp 20895 89
imp 20896 89
imp 424 20897
imp 20898 89
imp 20899 89
all 20900
imp 20901 89
imp 20902 89
all 20903
imp 20904 89
imp 2701 4863
imp 20906 89
imp 20907 89
imp 424 20908
imp 20909 89
imp 20910 89
all 20911
imp 20912 89
imp 20913 89
all 20914
imp 20915 89
= 19097 18453
= 10115 1870
imp 20918 89
all 20919
imp 20920 89
= 11768 0
imp 20921 20922
= 2403 1051
imp 20924 89
all 20925
imp 20926 89
= 5077 710
+ 955 584
* 59 20929
= 20930 17
imp 20931 89
imp 553 20932
imp 20933 89
imp 20934 89
imp 5102 20935
imp 20936 89
imp 20937 89
imp 10159 20938
imp 20939 89
imp 20940 89
imp 20928 20941
imp 20942 89
imp 20943 89
all 20944
imp 20945 89
imp 20946 89
all 20947
imp 20948 89
imp 20949 89
all 20950
imp 20951 89
imp 20952 89
all 20953
imp 20954 89
imp 20927 20955
imp 20956 89
imp 20923 20957
imp 20958 89
imp 20917 20959
imp 20916 20960
imp 15855 20961
imp 20905 20962
imp 20878 20963
all 20964
+ 1870 846
= 20966 1051
imp 2768 5142
imp 20968 89
imp 20969 89
imp 424 20970
imp 20971 89
imp 20972 89
all 20973
imp 20974 89
imp 20975 89
all 20976
imp 20977 89
= 10265 1051
imp 20979 89
all 20980
imp 20981 89
= 16869 0
imp 20982 20983
= 1052 394
imp 20985 89
all 20986
imp 20987 89
= 10583 867
+ 393 955
* 59 20990
= 20991 17
imp 20992 89
imp 553 20993
imp 20994 89
imp 20995 89
imp 10608 20996
imp 20997 89
imp 20998 89
imp 10309 20999
imp 21000 89
imp 21001 89
imp 20989 21002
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
imp 20988 21016
imp 21017 89
imp 20984 21018
imp 21019 89
imp 20645 21020
imp 20978 21021
imp 3564 21022
imp 15944 21023
imp 20967 21024
all 21025
all 21026
= 9762 394
imp 21028 89
all 21029
imp 21030 89
= 16895 0
imp 21031 21032
= 395 903
imp 21034 89
all 21035
imp 21036 89
= 10770 2421
+ 902 393
* 59 21039
= 21040 17
imp 21041 89
imp 553 21042
imp 21043 89
imp 21044 89
imp 10795 21045
imp 21046 89
imp 21047 89
imp 9806 21048
imp 21049 89
imp 21050 89
imp 21038 21051
imp 21052 89
imp 21053 89
all 21054
imp 21055 89
imp 21056 89
all 21057
imp 21058 89
imp 21059 89
all 21060
imp 21061 89
imp 21062 89
all 21063
imp 21064 89
imp 21037 21065
imp 21066 89
imp 21033 21067
imp 21068 89
imp 20676 21069
imp 553 21070
imp 19676 21071
imp 3529 21072
imp 19710 21073
all 21074
all 21075
all 21076
= 3713 903
imp 21078 89
all 21079
imp 21080 89
imp 21081 1789
= 3076 710
imp 21083 89
all 21084
imp 21085 89
= 12045 1071
imp 12070 1836
imp 21088 89
imp 21089 89
imp 3759 21090
imp 21091 89
imp 21092 89
imp 21087 21093
imp 21094 89
imp 21095 89
all 21096
imp 21097 89
imp 21098 89
all 21099
imp 21100 89
imp 21101 89
all 21102
imp 21103 89
imp 21104 89
all 21105
imp 21106 89
imp 21086 21107
imp 21108 89
imp 21082 21109
imp 21110 89
imp 1926 21111
imp 553 21112
imp 4823 21113
imp 4114 21114
imp 20840 21115
all 21116
all 21117
all 21118
all 21119
= 1861 710
= 6356 525
imp 21122 89
all 21123
imp 21124 89
imp 21125 1789
= 853 867
imp 21127 89
all 21128
imp 21129 89
= 858 455
imp 6401 1839
imp 21132 89
imp 21133 89
imp 21131 21134
imp 21135 89
imp 21136 89
all 21137
imp 21138 89
imp 21139 89
all 21140
imp 21141 89
imp 21142 89
all 21143
imp 21144 89
imp 21145 89
all 21146
imp 21147 89
imp 21130 21148
imp 21149 89
imp 21126 21150
imp 21151 89
imp 1926 21152
imp 553 21153
imp 1924 21154
imp 10159 21155
imp 21121 21156
all 21157
all 21158
all 21159
all 21160
all 21161
spec 2111 609 4359
spec 21162 526 21163
spec 21120 2540 21164
spec 21077 241 21165
spec 21027 20708 21166
spec 20965 527 21167
spec 20876 20705 21168
= 20787 1
+ 526 240
s 21171
+ 609 525
s 21173
= 21174 193
refl 21172
law 21176
subst 21175 21171 608 4359 21177
+ 240 525
+ 51 21179
+ 51 21180
= 1 21174
= 21174 1
+ 21180 51
+ 525 608
+ 51 21185
+ 21186 51
= 21187 1
+ 21179 51
+ 51 21189
+ 21185 51
+ 51 21191
= 21192 356
= 21191 1
+ 240 5737
+ 525 356
+ 51 853
= 21196 21197
+ 608 8
+ 5 5769
= 21199 21200
all 21201
spec 34 240 4359
spec 21202 51 21203
spec 21198 525 21204
+ 240 5768
+ 525 5774
= 21207 853
refl 21206
law 21209
subst 21208 5768 5737 5773 21210
+ 21185 1
+ 525 5769
= 21212 21213
+ 608 5
+ 21215 1
= 21216 21199
all 21217
spec 23 240 4359
spec 21218 525 21219
spec 21214 51 21220
subst 21194 21206 21195 21211 21221
subst 21194 21195 21180 21205 21222
refl 21190
law 21224
subst 21193 21189 21180 21223 21225
+ 21186 1
+ 51 21212
= 21227 21228
+ 51 5
+ 21230 1
+ 51 8
= 21231 21232
all 21233
spec 23 51 4359
spec 21234 21179 21235
spec 21229 51 21236
subst 21188 21190 21181 21226 21237
s 21180
= 1 21187
+ 21180 0
s 21241
+ 21186 0
s 21243
= 21244 193
add0 21180
law 21246
refl 21242
law 21248
subst 21245 21241 21180 21247 21249
addS 21180 0
law 21251
subst 21188 21242 21239 21250 21252
refl 21184
law 21254
subst 21240 21184 21239 21253 21255
= 21173 1
+ 5737 240
+ 5739 525
= 21259 1
+ 51 11768
+ 51 16869
= 21262 356
spec 5771 240 5772
refl 21261
law 21265
subst 21263 11768 21179 21264 21266
+ 5739 1
+ 51 5769
= 21268 21269
spec 21234 525 21235
spec 21270 240 21271
subst 21260 21261 21180 21267 21272
+ 1 525
= 21173 21274
refl 21171
law 21276
subst 21275 526 5737 5793 21277
subst 21257 21258 21180 21273 21278
subst 21175 21171 21180 21279 21177
subst 21183 21239 21184 21256 21280
subst 21183 21184 21181 21238 21281
subst 21182 21172 21181 21282 21177
+ 51 240
+ 5737 21284
+ 5739 5737
= 21286 1
+ 525 21284
+ 51 21288
+ 608 5737
+ 51 21290
= 21291 356
= 21290 1
+ 608 356
= 21294 21269
+ 407 8
+ 5 7901
= 21296 21297
all 21298
spec 34 525 4359
spec 21299 51 21300
spec 21295 240 21301
subst 21293 21261 21180 21267 21302
refl 21289
law 21304
subst 21292 21288 21180 21303 21305
spec 21270 21284 21271
subst 21287 21289 21181 21306 21307
+ 5737 241
+ 5739 526
= 21310 21268
= 526 1
+ 240 51
= 853 21274
spec 15 240 4359
spec 21314 51 21315
= 1 5768
= 5768 1
+ 240 0
s 21319
= 5778 193
add0 240
law 21322
refl 21320
law 21324
subst 21321 21319 240 21323 21325
addS 240 0
law 21327
subst 21318 21320 241 21326 21328
refl 21313
law 21330
subst 21317 21313 241 21329 21331
subst 21312 21313 21284 21316 21332
refl 21309
law 21334
subst 21311 241 21284 21333 21335
+ 1 526
= 20787 21337
refl 20785
law 21339
subst 21338 526 5737 5793 21340
subst 21170 21309 21285 21336 21341
subst 21170 21285 21181 21308 21342
subst 21170 21181 21172 21283 21343
subst 21170 21172 609 21178 21344
mp 20786 21169 21345
imp 490 8309
imp 21347 89
imp 21348 89
imp 424 21349
imp 21350 89
imp 21351 89
all 21352
imp 21353 89
imp 21354 89
all 21355
imp 21356 89
* 394 112
s 21358
+ 21359 1
= 21360 2771
imp 21361 89
all 21362
imp 21363 89
+ 2776 21358
= 17 21365
imp 21366 89
all 21367
imp 21368 89
imp 21369 89
imp 21364 21370
imp 21371 89
imp 21372 89
imp 2768 21373
imp 21374 89
imp 21375 89
imp 424 21376
imp 21377 89
imp 21378 89
all 21379
imp 21380 89
imp 21381 89
all 21382
imp 21383 89
imp 21357 21384
spec 1674 608 4359
spec 21385 17 21386
mp 2021 21387 4359
mp 20784 21346 21388
imp 1994 7971
imp 21390 89
imp 21391 89
imp 424 21392
imp 21393 89
imp 21394 89
all 21395
imp 21396 89
imp 21397 89
all 21398
imp 21399 89
* 1051 112
s 21401
+ 21402 1
= 21403 2704
imp 21404 89
all 21405
imp 21406 89
+ 2709 21401
= 17 21408
imp 21409 89
all 21410
imp 21411 89
imp 21412 89
imp 21407 21413
imp 21414 89
imp 21415 89
imp 2701 21416
imp 21417 89
imp 21418 89
imp 424 21419
imp 21420 89
imp 21421 89
all 21422
imp 21423 89
imp 21424 89
all 21425
imp 21426 89
imp 21400 21427
spec 1674 525 4359
spec 21428 5 21429
mp 2045 21430 4359
mp 20759 21389 21431
imp 1869 7283
imp 21433 89
imp 21434 89
imp 424 21435
imp 21436 89
imp 21437 89
all 21438
imp 21439 89
imp 21440 89
all 21441
imp 21442 89
+ 17518 1
= 21444 2883
imp 21445 89
all 21446
imp 21447 89
+ 2888 17517
= 17 21449
imp 21450 89
all 21451
imp 21452 89
imp 21453 89
imp 21448 21454
imp 21455 89
imp 21456 89
imp 2880 21457
imp 21458 89
imp 21459 89
imp 424 21460
imp 21461 89
imp 21462 89
all 21463
imp 21464 89
imp 21465 89
all 21466
imp 21467 89
imp 21443 21468
spec 1674 240 4359
spec 21469 1 21470
mp 20613 21471 4359
mp 20734 21432 21472
* 20708 527
* 21474 2797
= 21475 1
* 5 20705
* 21477 127
* 526 21478
* 527 1
* 21480 112
* 241 21481
+ 21479 21482
* 17 527
* 21484 240
* 609 21485
* 20708 5
* 21487 127
* 526 21488
+ 21486 21489
= 21490 1
* 526 17
+ 21492 15363
* 609 112
+ 21494 15722
* 193 112
= 21495 21496
= 1 21173
subst 21498 21171 608 4359 21277
subst 11802 608 21171 21499 11804
= 21495 1
+ 13987 15255
+ 17 21502
+ 17 21503
* 21172 17
* 21174 112
= 1 21506
= 21506 1
* 21181 17
+ 51 21186
* 21510 112
= 21511 1
* 21180 17
+ 15449 21513
* 21186 112
+ 16977 21515
= 21516 1
+ 17 21513
+ 112 21515
= 21519 113
= 21515 1
* 21179 17
+ 15449 21522
* 21185 112
+ 16977 21524
= 21525 1
+ 17 21522
+ 112 21524
= 21528 113
= 21524 1
* 240 17
+ 21531 10557
+ 5724 11153
= 21533 1
+ 13987 10557
+ 5732 11153
+ 5732 1
= 21536 21537
spec 5802 17 5803
refl 21535
law 21540
subst 21538 10557 15255 21539 21541
+ 1 11153
= 21533 21543
* 525 1
= 21545 15188
spec 66 240 4359
spec 21546 17 21547
refl 21532
law 21549
subst 21544 21531 13987 21548 21550
subst 21534 21535 21502 21542 21551
* 21185 1
+ 21545 5800
= 21553 21554
* 21215 1
+ 5800 59
= 21556 21557
all 21558
spec 80 240 4359
spec 21559 525 21560
spec 21555 17 21561
subst 21530 21532 21502 21552 21562
refl 21527
law 21564
subst 21529 21522 21502 21563 21565
+ 1 21524
= 21525 21567
spec 56 17 4359
refl 21523
law 21570
subst 21568 15449 17 21569 21571
subst 21526 21527 21503 21566 21572
* 21186 1
+ 55 21553
= 21574 21575
* 21230 1
+ 55 59
= 21577 21578
all 21579
spec 80 51 4359
spec 21580 21179 21581
spec 21576 17 21582
subst 21521 21523 21503 21573 21583
refl 21518
law 21585
subst 21520 21513 21503 21584 21586
+ 1 21515
= 21516 21588
refl 21514
law 21590
subst 21589 15449 17 21569 21591
subst 21517 21518 21504 21587 21592
* 21510 1
+ 55 21574
= 21594 21595
spec 21580 21180 21581
spec 21596 17 21597
subst 21512 21514 21504 21593 21598
= 21506 3413
refl 21505
law 21601
subst 21600 21172 21181 21282 21602
subst 21508 21509 21504 21599 21603
subst 21507 21505 21504 21604 21602
+ 17 15255
+ 17 13987
+ 21606 21607
+ 112 15016
+ 21609 5733
= 21610 1
+ 15255 21607
+ 17 21612
+ 15016 5733
+ 112 21614
= 21615 113
= 21614 1
+ 15255 13987
+ 17 21618
+ 15016 5732
+ 112 21620
= 21621 113
+ 15016 1
+ 1 15016
= 21623 21624
spec 15 15255 4359
spec 21625 13987 21626
refl 21619
law 21628
subst 21622 21618 21502 21627 21629
+ 15016 113
+ 112 21623
= 21631 21632
* 127 407
+ 21634 8
+ 21634 1
+ 5 21636
= 21635 21637
all 21638
spec 34 15255 4359
spec 21639 17 21640
spec 21633 13987 21641
subst 21617 21619 21503 21630 21642
refl 21613
law 21644
subst 21616 21612 21503 21643 21645
+ 21609 1
= 21647 21632
spec 11892 15255 11893
spec 21648 21607 21649
subst 21611 21613 21504 21646 21650
+ 21606 15363
+ 21609 15722
= 21653 21647
= 15722 1
* 21284 17
* 5737 112
= 21657 1
+ 15449 21531
+ 16977 5724
= 21660 1
+ 17 21531
= 5729 113
refl 21662
law 21664
subst 21663 21531 13987 21548 21665
+ 1 5724
= 21660 21667
refl 21659
law 21669
subst 21668 15449 17 21569 21670
subst 21661 21662 21607 21666 21671
* 5737 1
+ 55 21545
= 21673 21674
spec 21580 240 21581
spec 21675 17 21676
subst 21658 21659 21607 21672 21677
= 15722 3413
refl 15363
law 21680
subst 21679 241 21284 21333 21681
subst 21655 21656 21607 21678 21682
refl 21652
law 21684
subst 21654 15363 21607 21683 21685
+ 1 15722
= 21495 21687
= 21494 1
* 5737 17
* 5739 112
= 21691 1
+ 15449 10557
+ 16977 11153
= 21694 1
+ 17 10557
+ 112 11153
= 21697 113
refl 21696
law 21699
subst 21698 10557 15255 21539 21700
= 21694 21543
refl 21693
law 21703
subst 21702 15449 17 21569 21704
subst 21695 21696 21606 21701 21705
* 5739 1
+ 55 5800
= 21707 21708
spec 21580 525 21581
spec 21709 17 21710
subst 21692 21693 21606 21706 21711
= 21494 3413
refl 21492
law 21714
subst 21713 526 5737 5793 21715
subst 21689 21690 21606 21712 21716
refl 21493
law 21718
subst 21688 21492 21606 21717 21719
subst 21501 21652 21608 21686 21720
subst 21501 21608 21504 21651 21721
subst 21501 21504 21505 21605 21722
subst 21497 21171 608 21500 21723
* 609 1
+ 21725 21489
= 21726 21495
= 1 21485
+ 525 241
= 21729 608
imp 19614 1789
imp 894 20508
imp 21732 89
imp 21733 89
imp 19620 21734
imp 21735 89
imp 21736 89
all 21737
imp 21738 89
imp 21739 89
all 21740
imp 21741 89
imp 21742 89
all 21743
imp 21744 89
imp 21745 89
all 21746
imp 21747 89
imp 19619 21748
imp 21749 89
imp 21731 21750
imp 21751 89
= 2403 407
imp 21753 89
all 21754
imp 21755 89
imp 21756 14366
= 7901 584
imp 21758 89
all 21759
imp 21760 89
= 7906 902
imp 7931 14378
imp 21763 89
imp 21764 89
imp 2448 21765
imp 21766 89
imp 21767 89
imp 21762 21768
imp 21769 89
imp 21770 89
all 21771
imp 21772 89
imp 21773 89
all 21774
imp 21775 89
imp 21776 89
all 21777
imp 21778 89
imp 21779 89
all 21780
imp 21781 89
imp 21761 21782
imp 21783 89
imp 21757 21784
imp 21785 89
+ 608 526
= 21787 407
= 3488 492
imp 21789 89
all 21790
imp 21791 89
+ 497 525
= 17 21793
imp 21794 89
all 21795
imp 21796 89
imp 21797 89
imp 21792 21798
imp 21799 89
imp 21800 89
imp 490 21801
imp 21802 89
imp 21803 89
imp 424 21804
imp 21805 89
imp 21806 89
all 21807
imp 21808 89
imp 21809 89
all 21810
imp 21811 89
* 70 240
= 21813 112
imp 20826 21814
imp 2021 21815
imp 21812 21816
imp 21788 21817
imp 21786 21818
= 1052 584
imp 21820 89
all 21821
imp 21822 89
imp 21823 14407
= 8239 955
imp 21825 89
all 21826
imp 21827 89
= 8244 483
imp 8269 14418
imp 21830 89
imp 21831 89
imp 1098 21832
imp 21833 89
imp 21834 89
imp 21829 21835
imp 21836 89
imp 21837 89
all 21838
imp 21839 89
imp 21840 89
all 21841
imp 21842 89
imp 21843 89
all 21844
imp 21845 89
imp 21846 89
all 21847
imp 21848 89
imp 21828 21849
imp 21850 89
imp 21824 21851
imp 21852 89
+ 407 609
= 21854 584
= 1784 905
imp 21856 89
all 21857
imp 21858 89
+ 910 608
= 17 21860
imp 21861 89
all 21862
imp 21863 89
imp 21864 89
imp 21859 21865
imp 21866 89
imp 21867 89
imp 901 21868
imp 21869 89
imp 21870 89
imp 424 21871
imp 21872 89
imp 21873 89
all 21874
imp 21875 89
imp 21876 89
all 21877
imp 21878 89
= 3350 127
imp 20916 21880
imp 517 21881
imp 21879 21882
imp 21855 21883
imp 21853 21884
all 21885
= 395 955
imp 21887 89
all 21888
imp 21889 89
imp 21890 14497
= 8430 393
imp 21892 89
all 21893
imp 21894 89
= 8435 409
imp 8460 14504
imp 21897 89
imp 21898 89
imp 482 21899
imp 21900 89
imp 21901 89
imp 21896 21902
imp 21903 89
imp 21904 89
all 21905
imp 21906 89
imp 21907 89
all 21908
imp 21909 89
imp 21910 89
all 21911
imp 21912 89
imp 21913 89
all 21914
imp 21915 89
imp 21895 21916
imp 21917 89
imp 21891 21918
imp 21919 89
+ 584 846
= 21921 955
imp 20978 9219
imp 930 21923
imp 1830 21924
imp 21922 21925
imp 21920 21926
all 21927
all 21928
= 3076 393
imp 21930 89
all 21931
imp 21932 89
= 407 0
imp 21933 21934
= 8969 902
imp 21936 89
all 21937
imp 21938 89
= 8974 1796
* 59 902
= 21941 17
imp 21942 89
imp 553 21943
imp 21944 89
imp 21945 89
imp 8999 21946
imp 21947 89
imp 21948 89
imp 3122 21949
imp 21950 89
imp 21951 89
imp 21940 21952
imp 21953 89
imp 21954 89
all 21955
imp 21956 89
imp 21957 89
all 21958
imp 21959 89
imp 21960 89
all 21961
imp 21962 89
imp 21963 89
all 21964
imp 21965 89
imp 21939 21966
imp 21967 89
imp 21935 21968
imp 21969 89
imp 553 1832
imp 7774 21971
imp 894 21972
imp 19620 21973
imp 21970 21974
all 21975
all 21976
all 21977
= 711 902
imp 21979 89
all 21980
imp 21981 89
imp 21982 1789
= 9253 483
imp 21984 89
all 21985
imp 21986 89
= 9258 721
imp 758 9286
imp 21989 89
imp 21990 89
imp 21988 21991
imp 21992 89
imp 21993 89
all 21994
imp 21995 89
imp 21996 89
all 21997
imp 21998 89
imp 21999 89
all 22000
imp 22001 89
imp 22002 89
all 22003
imp 22004 89
imp 21987 22005
imp 22006 89
imp 21983 22007
imp 22008 89
imp 7931 1927
imp 2448 22010
imp 21762 22011
imp 22009 22012
all 22013
all 22014
all 22015
all 22016
imp 8787 1789
imp 4980 1839
imp 22019 89
imp 22020 89
imp 8793 22021
imp 22022 89
imp 22023 89
all 22024
imp 22025 89
imp 22026 89
all 22027
imp 22028 89
imp 22029 89
all 22030
imp 22031 89
imp 22032 89
all 22033
imp 22034 89
imp 8792 22035
imp 22036 89
imp 22018 22037
imp 22038 89
= 1861 483
imp 1098 1928
imp 22040 22041
imp 22039 22042
all 22043
all 22044
all 22045
all 22046
all 22047
spec 1937 608 4359
spec 22048 525 22049
spec 22017 127 22050
spec 21978 241 22051
spec 21929 17 22052
spec 21886 5 22053
spec 21819 20705 22054
mp 21752 22055 4359
= 21787 1
subst 21498 21171 21180 21279 21277
= 21787 5769
refl 21729
law 22060
subst 22059 241 21284 21333 22061
subst 22057 21288 21180 21303 22062
subst 22057 21180 21171 22058 22063
subst 22057 21171 608 4359 22064
mp 21730 22056 22065
mp 2021 22066 4359
mp 2045 22067 4359
mp 20734 22068 21472
refl 21478
law 22070
subst 21728 21478 17 22069 22071
* 526 1
+ 21494 22073
= 22074 21495
= 1 21488
= 21171 608
imp 19645 9216
imp 19676 9223
imp 22079 89
imp 22080 89
imp 894 22081
imp 22082 89
imp 22083 89
imp 19652 22084
imp 22085 89
imp 22086 89
all 22087
imp 22088 89
imp 22089 89
all 22090
imp 22091 89
imp 22092 89
all 22093
imp 22094 89
imp 22095 89
all 22096
imp 22097 89
imp 19650 22098
imp 22099 89
imp 22078 22100
imp 22101 89
= 2403 846
imp 22103 89
all 22104
imp 22105 89
imp 22106 1789
= 847 584
imp 22108 89
all 22109
imp 22110 89
= 4798 902
imp 4823 1836
imp 22113 89
imp 22114 89
imp 2448 22115
imp 22116 89
imp 22117 89
imp 22112 22118
imp 22119 89
imp 22120 89
all 22121
imp 22122 89
imp 22123 89
all 22124
imp 22125 89
imp 22126 89
all 22127
imp 22128 89
imp 22129 89
all 22130
imp 22131 89
imp 22111 22132
imp 22133 89
imp 22107 22134
imp 22135 89
= 21173 407
* 20827 127
= 22138 112
imp 21443 22139
imp 20784 22140
imp 21812 22141
imp 22137 22142
imp 22136 22143
= 1052 1870
imp 22145 89
all 22146
imp 22147 89
imp 22148 14366
= 2403 955
imp 22150 89
all 22151
imp 22152 89
= 5077 483
imp 5102 14378
imp 22155 89
imp 22156 89
imp 1098 22157
imp 22158 89
imp 22159 89
imp 22154 22160
imp 22161 89
imp 22162 89
all 22163
imp 22164 89
imp 22165 89
all 22166
imp 22167 89
imp 22168 89
all 22169
imp 22170 89
imp 22171 89
all 22172
imp 22173 89
imp 22153 22174
imp 22175 89
imp 22149 22176
imp 22177 89
+ 846 608
= 22179 584
= 554 127
imp 21400 22181
imp 15855 22182
imp 21879 22183
imp 22180 22184
imp 22178 22185
all 22186
= 395 1051
imp 22188 89
all 22189
imp 22190 89
imp 22191 14407
= 1052 393
imp 22193 89
all 22194
imp 22195 89
= 10583 409
imp 10608 14418
imp 22198 89
imp 22199 89
imp 482 22200
imp 22201 89
imp 22202 89
imp 22197 22203
imp 22204 89
imp 22205 89
all 22206
imp 22207 89
imp 22208 89
all 22209
imp 22210 89
imp 22211 89
all 22212
imp 22213 89
imp 22214 89
all 22215
imp 22216 89
imp 22196 22217
imp 22218 89
imp 22192 22219
imp 22220 89
+ 1870 407
= 22222 955
imp 21357 3351
imp 3564 22224
imp 1830 22225
imp 22223 22226
imp 22221 22227
all 22228
all 22229
= 3076 394
imp 22231 89
all 22232
imp 22233 89
imp 22234 14497
= 395 902
imp 22236 89
all 22237
imp 22238 89
= 10770 1796
imp 10795 14504
imp 22241 89
imp 22242 89
imp 3122 22243
imp 22244 89
imp 22245 89
imp 22240 22246
imp 22247 89
imp 22248 89
all 22249
imp 22250 89
imp 22251 89
all 22252
imp 22253 89
imp 22254 89
all 22255
imp 22256 89
imp 22257 89
all 22258
imp 22259 89
imp 22239 22260
imp 22261 89
imp 22235 22262
imp 22263 89
imp 553 9219
imp 19676 22265
imp 894 22266
imp 19652 22267
imp 22264 22268
all 22269
all 22270
all 22271
= 711 903
imp 22273 89
all 22274
imp 22275 89
imp 22276 1789
= 3076 483
imp 22278 89
all 22279
imp 22280 89
= 12045 721
imp 758 21090
imp 22283 89
imp 22284 89
imp 22282 22285
imp 22286 89
imp 22287 89
all 22288
imp 22289 89
imp 22290 89
all 22291
imp 22292 89
imp 22293 89
all 22294
imp 22295 89
imp 22296 89
all 22297
imp 22298 89
imp 22281 22299
imp 22300 89
imp 22277 22301
imp 22302 89
imp 4823 1927
imp 2448 22304
imp 22112 22305
imp 22303 22306
all 22307
all 22308
all 22309
all 22310
spec 22048 526 22049
spec 22311 112 22312
spec 22272 240 22313
spec 22230 17 22314
spec 22187 527 22315
spec 22144 1 22316
mp 22102 22317 4359
mp 22077 22318 4359
mp 2021 22319 4359
mp 20759 22320 21431
mp 20613 22321 4359
refl 21481
law 22323
subst 22076 21481 17 22322 22324
subst 22075 17 21481 22325 21719
subst 21727 17 21478 22072 22326
subst 21491 21493 20708 21724 22327
* 1 3473
* 5 3036
* 1 22330
* 240 525
* 112 22332
* 5 22333
* 1 22334
* 5 5732
* 1 22336
* 1 13984
* 5 13986
* 1 22339
* 127 22332
* 5 22341
* 1 22342
* 5 14872
* 1 22344
+ 22343 22345
+ 22340 22346
+ 22338 22347
+ 22337 22348
+ 22335 22349
+ 22331 22350
+ 22329 22351
= 1 21490
+ 22335 22337
+ 22331 22354
+ 22329 22355
+ 22348 22356
* 5 13987
* 17 22332
* 5 22359
* 525 608
* 240 22361
* 17 22362
* 5 22363
* 17 17927
* 5 22365
+ 22364 22366
+ 22360 22367
+ 22358 22368
* 5 17977
* 17 14872
* 5 22371
* 127 22361
* 17 22373
* 5 22374
* 17 5745
* 5 22376
+ 22375 22377
+ 22372 22378
+ 22370 22379
+ 22369 22380
= 22381 1
+ 22337 22347
+ 22335 22383
+ 22331 22384
+ 22329 22385
+ 22338 22386
+ 22377 22368
+ 22375 22388
+ 22372 22389
+ 22370 22390
+ 22358 22391
= 22392 1
+ 22338 22385
+ 22329 22394
+ 22358 22390
+ 22370 22396
+ 22370 1
= 22397 22398
= 22396 1
+ 22338 22384
+ 22331 22401
+ 22358 22389
+ 22372 22403
+ 22372 1
= 22404 22405
= 22403 1
+ 22338 22383
+ 22335 22408
+ 22358 22388
+ 22375 22410
+ 22375 1
= 22411 22412
+ 22377 1
+ 22358 22414
+ 22358 1
+ 22377 22416
= 22415 22417
* 17 5732
+ 22419 8
+ 22419 1
+ 5 22421
= 22420 22422
all 22423
spec 34 22338 4359
spec 22424 22337 22425
spec 22418 22347 22426
refl 22409
law 22428
subst 22413 22408 22349 22427 22429
+ 22358 22412
+ 22375 22416
= 22431 22432
spec 22424 22335 22425
spec 22433 22383 22434
subst 22407 22409 22350 22430 22435
refl 22402
law 22437
subst 22406 22401 22350 22436 22438
+ 22358 22405
+ 22372 22416
= 22440 22441
spec 22424 22331 22425
spec 22442 22384 22443
subst 22400 22402 22351 22439 22444
refl 22395
law 22446
subst 22399 22394 22351 22445 22447
+ 22358 22398
+ 22370 22416
= 22449 22450
spec 22424 22329 22425
spec 22451 22385 22452
subst 22393 22395 22352 22448 22453
+ 22347 22356
+ 22338 22455
+ 22368 22380
+ 22358 22457
= 22458 22416
= 22457 1
+ 22337 22346
+ 22335 22461
+ 22331 22462
+ 22329 22463
+ 22340 22464
+ 22377 22367
+ 22375 22466
+ 22372 22467
+ 22370 22468
+ 22360 22469
= 22470 1
+ 22340 22463
+ 22329 22472
+ 22360 22468
+ 22370 22474
= 22475 22398
= 22474 1
+ 22340 22462
+ 22331 22478
+ 22360 22467
+ 22372 22480
= 22481 22405
= 22480 1
+ 22340 22461
+ 22335 22484
+ 22360 22466
+ 22375 22486
= 22487 22412
+ 22360 22414
+ 22360 1
+ 22377 22490
= 22489 22491
* 112 22361
* 17 22493
+ 22494 8
+ 22494 1
+ 5 22496
= 22495 22497
all 22498
spec 34 22340 4359
spec 22499 22337 22500
spec 22492 22346 22501
refl 22485
law 22503
subst 22488 22484 22383 22502 22504
+ 22360 22412
+ 22375 22490
= 22506 22507
spec 22499 22335 22500
spec 22508 22461 22509
subst 22483 22485 22384 22505 22510
refl 22479
law 22512
subst 22482 22478 22384 22511 22513
+ 22360 22405
+ 22372 22490
= 22515 22516
spec 22499 22331 22500
spec 22517 22462 22518
subst 22477 22479 22385 22514 22519
refl 22473
law 22521
subst 22476 22472 22385 22520 22522
+ 22360 22398
+ 22370 22490
= 22524 22525
spec 22499 22329 22500
spec 22526 22463 22527
subst 22471 22473 22386 22523 22528
+ 22346 22356
+ 22340 22530
+ 22367 22380
+ 22360 22532
= 22533 22490
= 22532 1
+ 22337 22345
+ 22335 22536
+ 22331 22537
+ 22329 22538
+ 22343 22539
+ 22377 22366
+ 22375 22541
+ 22372 22542
+ 22370 22543
+ 22364 22544
= 22545 1
+ 22343 22538
+ 22329 22547
+ 22364 22543
+ 22370 22549
= 22550 22398
= 22549 1
+ 22343 22537
+ 22331 22553
+ 22364 22542
+ 22372 22555
= 22556 22405
= 22555 1
+ 22343 22536
+ 22335 22559
+ 22364 22541
+ 22375 22561
= 22562 22412
+ 22364 22414
+ 22364 1
+ 22377 22565
= 22564 22566
* 608 407
* 525 22568
* 112 22569
* 17 22570
+ 22571 8
+ 22571 1
+ 5 22573
= 22572 22574
all 22575
spec 34 22343 4359
spec 22576 22337 22577
spec 22567 22345 22578
refl 22560
law 22580
subst 22563 22559 22461 22579 22581
+ 22364 22412
+ 22375 22565
= 22583 22584
spec 22576 22335 22577
spec 22585 22536 22586
subst 22558 22560 22462 22582 22587
refl 22554
law 22589
subst 22557 22553 22462 22588 22590
+ 22364 22405
+ 22372 22565
= 22592 22593
spec 22576 22331 22577
spec 22594 22537 22595
subst 22552 22554 22463 22591 22596
refl 22548
law 22598
subst 22551 22547 22463 22597 22599
+ 22364 22398
+ 22370 22565
= 22601 22602
spec 22576 22329 22577
spec 22603 22538 22604
subst 22546 22548 22464 22600 22605
+ 22345 22356
+ 22343 22607
+ 22366 22380
+ 22364 22609
= 22610 22565
= 22609 1
+ 22345 22355
+ 22329 22613
+ 22366 22379
+ 22370 22615
= 22616 22398
= 22615 1
+ 22345 22354
+ 22331 22619
+ 22366 22378
+ 22372 22621
= 22622 22405
= 22621 1
+ 22345 22337
+ 22335 22625
+ 22366 22377
+ 22375 22627
= 22628 22412
+ 22366 1
+ 1 22366
= 22630 22631
spec 15 22345 4359
spec 22632 22337 22633
refl 22626
law 22635
subst 22629 22625 22536 22634 22636
+ 22366 22412
+ 22375 22630
= 22638 22639
* 112 17980
* 17 22641
+ 22642 8
+ 22642 1
+ 5 22644
= 22643 22645
all 22646
spec 34 22345 4359
spec 22647 22335 22648
spec 22640 22337 22649
subst 22624 22626 22537 22637 22650
refl 22620
law 22652
subst 22623 22619 22537 22651 22653
+ 22366 22405
+ 22372 22630
= 22655 22656
spec 22647 22331 22648
spec 22657 22354 22658
subst 22618 22620 22538 22654 22659
refl 22614
law 22661
subst 22617 22613 22538 22660 22662
+ 22366 22398
+ 22370 22630
= 22664 22665
spec 22647 22329 22648
spec 22666 22355 22667
subst 22612 22614 22539 22663 22668
refl 22608
law 22670
subst 22611 22607 22539 22669 22671
+ 22367 1
+ 22364 22630
= 22673 22674
+ 22571 5
+ 22676 1
= 22677 22572
all 22678
spec 23 22343 4359
spec 22679 22345 22680
spec 22675 22356 22681
subst 22535 22608 22540 22672 22682
subst 22535 22540 22464 22606 22683
refl 22531
law 22685
subst 22534 22530 22464 22684 22686
+ 22368 1
+ 22360 22673
= 22688 22689
+ 22494 5
+ 22691 1
= 22692 22495
all 22693
spec 23 22340 4359
spec 22694 22346 22695
spec 22690 22356 22696
subst 22460 22531 22465 22687 22697
subst 22460 22465 22386 22529 22698
refl 22456
law 22700
subst 22459 22455 22386 22699 22701
+ 22369 1
+ 22358 22688
= 22703 22704
+ 22419 5
+ 22706 1
= 22707 22420
all 22708
spec 23 22338 4359
spec 22709 22347 22710
spec 22705 22356 22711
subst 22382 22456 22387 22702 22712
subst 22382 22387 22352 22454 22713
+ 22348 21482
+ 22369 21489
= 22716 22703
= 21489 1
+ 22329 22337
* 21284 22719
+ 22370 22377
* 5737 22721
= 22722 1
+ 22331 22335
+ 22719 22724
+ 22372 22375
+ 22721 22726
= 22727 1
+ 22337 22724
+ 22329 22729
+ 22377 22726
+ 22370 22731
= 22732 22398
= 22731 1
+ 22337 22335
+ 22331 22735
+ 22377 22375
+ 22372 22737
= 22738 22405
+ 1 22377
= 22414 22740
spec 15 22337 4359
spec 22741 22335 22742
refl 22736
law 22744
subst 22739 22735 22354 22743 22745
+ 22377 22405
+ 22372 22414
= 22747 22748
* 240 407
* 112 22750
* 17 22751
+ 22752 8
+ 22752 1
+ 5 22754
= 22753 22755
all 22756
spec 34 22337 4359
spec 22757 22331 22758
spec 22749 22335 22759
subst 22734 22736 22355 22746 22760
refl 22730
law 22762
subst 22733 22729 22355 22761 22763
+ 22721 1
+ 22370 22414
= 22765 22766
* 17 3036
+ 22768 5
+ 22769 1
+ 22768 8
= 22770 22771
all 22772
spec 23 22329 4359
spec 22773 22337 22774
spec 22767 22724 22775
subst 22728 22730 22356 22764 22776
* 51 22719
* 240 22719
+ 22778 22779
* 51 22721
* 525 22721
+ 22781 22782
= 22783 1
+ 22719 22779
+ 22721 22782
= 22786 22765
= 22782 1
* 240 22329
* 240 22337
+ 22789 22790
* 525 22370
* 525 22377
+ 22792 22793
= 22794 1
+ 22331 22790
+ 22372 22793
= 22797 22405
= 22793 1
* 240 22336
* 1 22800
* 525 22376
* 5 22802
= 22803 59
= 22802 1
* 240 5732
* 5 22806
* 525 5745
* 17 22808
= 22809 70
= 22808 1
* 3036 525
* 14872 1
* 127 21545
= 22813 22814
* 5757 1
* 240 59
= 22816 22817
all 22818
spec 86 112 4359
spec 22819 240 22820
spec 22815 525 22821
* 240 112
* 22823 525
* 525 127
* 22825 608
= 22826 5801
spec 21546 112 21547
refl 22824
law 22829
subst 22827 22823 3036 22828 22830
= 1 22826
* 22825 1
* 525 3680
= 22833 22834
* 608 5
* 22836 1
* 608 59
= 22837 22838
all 22839
spec 86 240 4359
spec 22840 112 22841
spec 22835 525 22842
subst 22832 22824 22806 22843 22830
subst 22811 22824 22812 22831 22844
subst 22811 22812 22333 22822 22845
refl 22807
law 22847
subst 22810 22806 22333 22846 22848
* 2372 5732
* 15255 1
* 17 21545
= 22851 22852
spec 14107 240 14108
spec 22853 5732 22854
* 5757 5732
* 10557 5745
* 1 5745
= 22857 22858
spec 21546 5 21547
refl 22856
law 22861
subst 22859 5757 2372 22860 22862
= 1 22857
* 10557 1
* 525 70
= 22865 22866
spec 22840 5 22841
spec 22867 5732 22868
subst 22864 22856 22800 22869 22862
subst 22805 22856 22850 22863 22870
subst 22805 22850 22807 22855 22871
subst 22805 22807 22334 22849 22872
refl 22801
law 22874
subst 22804 22800 22334 22873 22875
* 14335 22336
* 2199 1
* 5 21545
= 22878 22879
spec 85 240 14043
spec 22880 22336 22881
* 5758 22336
* 525 5
* 22884 22376
* 1 22376
= 22885 22886
spec 21546 1 21547
refl 22883
law 22889
subst 22887 5758 14335 22888 22890
= 1 22885
* 22884 1
* 525 59
= 22893 22894
spec 22840 1 22841
spec 22895 22336 22896
subst 22892 22883 22790 22897 22890
subst 22799 22883 22877 22891 22898
subst 22799 22877 22801 22882 22899
subst 22799 22801 22335 22876 22900
refl 22796
law 22902
subst 22798 22790 22335 22901 22903
+ 1 22793
= 22794 22905
= 22792 1
* 240 3473
* 1 22908
* 525 17977
* 5 22910
= 22911 59
= 22910 1
* 5 22823
* 17 22825
= 22915 70
refl 22914
law 22917
subst 22916 22823 3036 22828 22918
* 2372 112
spec 22853 112 22854
* 5757 112
* 10557 127
= 22923 14079
refl 22922
law 22925
subst 22924 5757 2372 22860 22926
= 1 22923
spec 22867 112 22868
subst 22928 22922 22908 22929 22926
subst 22913 22922 22920 22927 22930
subst 22913 22920 22914 22921 22931
subst 22913 22914 22330 22919 22932
refl 22909
law 22934
subst 22912 22908 22330 22933 22935
* 14335 3473
spec 22880 3473 22881
* 5758 3473
* 22884 17977
* 1 17977
= 22940 22941
refl 22939
law 22943
subst 22942 5758 14335 22888 22944
= 1 22940
spec 22895 3473 22896
subst 22946 22939 22789 22947 22944
subst 22907 22939 22937 22945 22948
subst 22907 22937 22909 22938 22949
subst 22907 22909 22331 22936 22950
refl 22791
law 22952
subst 22906 22789 22331 22951 22953
subst 22795 22796 22724 22904 22954
* 525 22398
+ 22792 21545
= 22956 22957
* 608 8
+ 22836 5800
= 22959 22960
all 22961
spec 74 240 4359
spec 22962 22329 22963
spec 22958 22337 22964
subst 22788 22791 22724 22955 22965
refl 22785
law 22967
subst 22787 22779 22724 22966 22968
+ 1 22782
= 22783 22970
= 22781 1
* 51 22329
* 51 22337
+ 22973 22974
* 51 22370
* 51 22377
+ 22976 22977
= 22978 1
+ 22329 22974
+ 22370 22977
= 22981 22398
spec 56 22337 4359
refl 22980
law 22984
subst 22982 22974 22337 22983 22985
+ 1 22977
= 22978 22987
spec 56 22329 4359
refl 22975
law 22990
subst 22988 22973 22329 22989 22991
subst 22979 22980 22719 22986 22992
* 51 22398
+ 22976 55
= 22994 22995
* 51 8
+ 357 55
= 22997 22998
all 22999
spec 74 51 4359
spec 23000 22329 23001
spec 22996 22337 23002
subst 22972 22975 22719 22993 23003
refl 22780
law 23005
subst 22971 22778 22719 23004 23006
subst 22784 22785 22725 22969 23007
spec 21675 22719 21676
subst 22723 22780 22725 23008 23009
subst 22723 22725 22356 22777 23010
* 21284 21481
* 5737 21488
= 23013 21673
= 21488 1
* 1 2199
+ 64 23016
* 23017 112
* 17 608
* 5 23019
+ 9066 23020
* 23021 127
= 23022 1
* 64 112
* 23016 112
+ 23024 23025
* 9066 127
* 23020 127
+ 23027 23028
= 23029 1
+ 22329 23025
+ 22370 23028
= 23032 22398
= 23028 1
* 2199 112
* 1 23035
* 23019 127
* 5 23037
= 23038 59
= 23037 1
* 5 5724
* 17 5726
= 23042 70
refl 23041
law 23044
subst 23043 5724 5732 5804 23045
* 23019 1
* 17 5800
= 23047 23048
spec 14107 525 14108
spec 23049 112 23050
subst 23040 23041 22336 23046 23051
refl 23036
law 23053
subst 23039 23035 22336 23052 23054
* 23020 1
* 5 23047
= 23056 23057
spec 85 2199 14043
spec 23058 112 23059
subst 23034 23036 22337 23055 23060
refl 23031
law 23062
subst 23033 23025 22337 23061 23063
+ 1 23028
= 23029 23065
spec 14094 112 14095
refl 23026
law 23068
subst 23066 23024 22329 23067 23069
subst 23030 23031 22719 23064 23070
* 23021 1
+ 14092 23056
= 23072 23073
+ 9067 5
* 23075 1
* 9067 1
+ 23077 59
= 23076 23078
all 23079
spec 80 64 4359
spec 23080 23016 23081
spec 23074 112 23082
subst 23023 23026 22719 23071 23083
= 21488 14079
= 21487 1
+ 5 2199
* 23087 1
+ 17 23019
* 23089 5
= 23090 1
+ 59 22878
* 23019 5
+ 69 23093
= 23094 1
+ 64 22878
+ 9066 23093
+ 9066 1
= 23097 23098
= 23093 1
* 5 15188
* 17 3003
= 23102 1
* 64 525
spec 14094 525 14095
* 69 608
= 23106 5801
refl 3350
law 23108
subst 23107 59 64 14071 23109
= 1 23106
spec 84 525 14109
subst 23111 3350 23101 23112 23109
subst 23103 3350 23104 23110 23113
subst 23103 23104 23016 23105 23114
* 17 22836
= 23116 70
spec 5802 1 5803
refl 22879
law 23119
subst 23117 21545 15188 23118 23120
spec 23049 1 23050
subst 23100 22879 23101 23121 23122
subst 23100 23101 23016 23115 23123
refl 23096
law 23125
subst 23099 22878 23016 23124 23126
+ 1 23093
= 23094 23128
refl 23092
law 23130
subst 23129 59 64 14071 23131
subst 23095 23096 23017 23127 23132
* 23089 1
+ 70 23047
= 23134 23135
spec 14329 2199 14330
spec 23136 1 23137
subst 23091 23092 23017 23133 23138
= 21487 64
= 20708 1
* 5737 5
* 5739 17
= 23143 1
+ 357 22884
* 608 17
+ 15449 23146
= 23147 1
+ 5 22884
+ 17 23146
= 23150 25
spec 5802 5 5803
refl 23149
law 23153
subst 23151 22884 2199 23152 23154
+ 1 23146
= 23147 23156
spec 56 5 4359
refl 23145
law 23159
subst 23157 357 5 23158 23160
subst 23148 23149 23087 23155 23161
spec 21709 5 21710
subst 23144 23145 23087 23162 23163
= 20708 14048
refl 527
law 23166
subst 23165 526 5737 5793 23167
subst 23141 23142 23087 23164 23168
refl 21480
law 23170
subst 23140 527 23087 23169 23171
subst 23086 23088 23017 23139 23172
subst 23085 21480 23017 23173 22324
subst 23015 23018 22719 23084 23174
refl 23012
law 23176
subst 23014 21481 22719 23175 23177
* 1 21488
= 21489 23179
refl 21482
law 23181
subst 23180 241 21284 21333 23182
subst 22718 23012 22720 23178 23183
subst 22718 22720 22356 23011 23184
refl 22715
law 23186
subst 22717 21482 22356 23185 23187
+ 1 21489
= 21490 23189
= 21486 1
+ 22338 22340
* 5737 23192
+ 22358 22360
* 5739 23194
= 23195 1
+ 23192 22346
+ 23194 1
+ 22358 22490
= 23198 23199
spec 22709 22340 22710
spec 23200 22346 23201
* 51 23192
* 525 23192
+ 23203 23204
* 51 23194
* 608 23194
+ 23206 23207
= 23208 1
+ 23192 23204
+ 23194 23207
= 23211 23198
= 23207 1
+ 22345 22343
spec 22632 22343 22633
* 525 22338
* 525 22340
+ 23216 23217
* 608 22358
* 608 22360
+ 23219 23220
= 23221 1
+ 22345 23217
+ 22366 23220
= 23224 22630
= 23220 1
* 525 22339
* 1 23227
* 608 22359
* 5 23229
= 23230 59
= 23229 1
* 525 13986
* 5 23233
* 608 22332
* 17 23235
= 23236 70
= 23235 1
* 127 13976
* 608 525
* 240 23240
= 23241 5758
spec 5802 240 5803
refl 23239
law 23244
subst 23242 13976 22332 23243 23245
* 14872 240
* 17927 1
* 240 5800
= 23248 23249
all 22895
spec 86 127 4359
spec 23251 525 23252
spec 23250 240 23253
* 22825 240
* 608 240
* 23256 525
= 23257 15188
spec 5802 127 5803
refl 23255
law 23260
subst 23258 22825 14872 23259 23261
= 1 23257
* 23256 1
* 608 5758
= 23264 23265
* 407 5
* 23267 1
* 407 59
= 23268 23269
all 23270
spec 86 525 4359
spec 23271 127 23272
spec 23266 240 23273
subst 23263 23255 23233 23274 23261
subst 23238 23255 23247 23262 23275
subst 23238 23247 23239 23254 23276
subst 23238 23239 22341 23246 23277
refl 23234
law 23279
subst 23237 23233 22341 23278 23280
* 2199 13986
spec 23049 13986 23050
* 22884 13986
* 23146 22332
* 1 22332
= 23285 23286
refl 23284
law 23288
subst 23287 22884 2199 23152 23289
= 1 23285
* 23146 1
* 608 70
= 23292 23293
spec 23271 5 23272
spec 23294 13986 23295
subst 23291 23284 23227 23296 23289
subst 23232 23284 23282 23290 23297
subst 23232 23282 23234 23283 23298
subst 23232 23234 22342 23281 23299
refl 23228
law 23301
subst 23231 23227 22342 23300 23302
* 15188 22339
* 3003 1
* 5 5800
= 23305 23306
spec 85 525 14043
spec 23307 22339 23308
* 21545 22339
* 22836 22359
* 1 22359
= 23311 23312
refl 23310
law 23314
subst 23313 21545 15188 23118 23315
= 1 23311
spec 23271 1 23272
spec 22839 22339 23318
subst 23317 23310 23217 23319 23315
subst 23226 23310 23304 23316 23320
subst 23226 23304 23228 23309 23321
subst 23226 23228 22343 23303 23322
refl 23223
law 23324
subst 23225 23217 22343 23323 23325
+ 1 23220
= 23221 23327
= 23219 1
* 525 13984
* 1 23330
* 608 13987
* 5 23332
= 23333 59
= 23332 1
* 5 22825
* 17 23256
= 23337 70
refl 23336
law 23339
subst 23338 22825 14872 23259 23340
* 2199 127
spec 23049 127 23050
* 22884 127
* 23146 240
= 23345 14335
refl 23344
law 23347
subst 23346 22884 2199 23152 23348
= 1 23345
spec 23294 127 23295
subst 23350 23344 23330 23351 23348
subst 23335 23344 23342 23349 23352
subst 23335 23342 23336 23343 23353
subst 23335 23336 22344 23341 23354
refl 23331
law 23356
subst 23334 23330 22344 23355 23357
* 15188 13984
spec 23307 13984 23308
* 21545 13984
* 22836 13987
* 1 13987
= 23362 23363
refl 23361
law 23365
subst 23364 21545 15188 23118 23366
= 1 23362
spec 22839 13984 23318
subst 23368 23361 23216 23369 23366
subst 23329 23361 23359 23367 23370
subst 23329 23359 23331 23360 23371
subst 23329 23331 22345 23358 23372
refl 23218
law 23374
subst 23328 23216 22345 23373 23375
subst 23222 23223 23214 23326 23376
* 608 22416
+ 23219 5800
= 23378 23379
* 407 8
+ 23267 6633
= 23381 23382
all 23383
spec 74 525 4359
spec 23384 22338 23385
spec 23380 22340 23386
subst 23213 23218 23214 23377 23387
subst 23213 23214 22346 23215 23388
refl 23210
law 23390
subst 23212 23204 22346 23389 23391
+ 1 23207
= 23208 23393
= 23206 1
* 51 22338
* 51 22340
+ 23396 23397
* 51 22358
* 51 22360
+ 23399 23400
= 23401 1
+ 22338 23397
+ 22358 23400
= 23404 22416
spec 56 22340 4359
refl 23403
law 23407
subst 23405 23397 22340 23406 23408
+ 1 23400
= 23401 23410
spec 56 22338 4359
refl 23398
law 23413
subst 23411 23396 22338 23412 23414
subst 23402 23403 23192 23409 23415
* 51 22416
+ 23399 55
= 23417 23418
spec 23000 22338 23001
spec 23419 22340 23420
subst 23395 23398 23192 23416 23421
refl 23205
law 23423
subst 23394 23203 23192 23422 23424
subst 23209 23210 23197 23392 23425
spec 21709 23192 21710
subst 23196 23205 23197 23426 23427
subst 23196 23197 22348 23202 23428
* 5737 21478
* 5739 21485
= 23431 21707
= 21485 1
* 1 2372
+ 64 23434
* 23435 127
* 5 15255
+ 9066 23437
* 23438 240
= 23439 1
* 64 127
* 23434 127
+ 23441 23442
* 9066 240
* 23437 240
+ 23444 23445
= 23446 1
+ 22338 23442
+ 22358 23445
= 23449 22416
= 23445 1
* 2372 127
* 1 23452
* 15255 240
* 5 23454
= 23455 59
= 23454 1
* 5 13975
* 17 13976
= 23459 70
spec 21546 127 21547
refl 23458
law 23462
subst 23460 13975 13986 23461 23463
spec 22853 127 22854
subst 23457 23458 22339 23464 23465
refl 23453
law 23467
subst 23456 23452 22339 23466 23468
* 23437 1
* 5 22851
= 23470 23471
spec 85 2372 14043
spec 23472 127 23473
subst 23451 23453 22340 23469 23474
refl 23448
law 23476
subst 23450 23442 22340 23475 23477
+ 1 23445
= 23446 23479
spec 14094 127 14095
refl 23443
law 23482
subst 23480 23441 22338 23481 23483
subst 23447 23448 23192 23478 23484
* 23438 1
+ 14092 23470
= 23486 23487
spec 23080 23434 23081
spec 23488 127 23489
subst 23440 23443 23192 23485 23490
= 21485 14335
= 21484 1
+ 1 14335
* 5 23494
* 17 23087
= 23496 1
* 5 14335
+ 59 23498
* 17 2199
+ 69 23500
= 23501 1
+ 64 23498
+ 9066 23500
= 23504 23098
= 23500 1
* 64 240
spec 14094 240 14095
* 69 525
= 23509 15188
refl 554
law 23511
subst 23510 59 64 14071 23512
= 1 23509
spec 84 240 14109
subst 23514 554 23498 23515 23512
subst 23506 554 23507 23513 23516
subst 23506 23507 23434 23508 23517
refl 23503
law 23519
subst 23505 23498 23434 23518 23520
+ 1 23500
= 23501 23522
refl 23499
law 23524
subst 23523 59 64 14071 23525
subst 23502 23503 23435 23521 23526
* 112 8
+ 148 1234
= 23528 23529
all 23530
spec 74 5 4359
spec 23531 1 23532
spec 72 14335 23533
subst 23497 23499 23435 23527 23534
= 21484 70
= 527 1
* 21284 1
= 23142 1
+ 55 5758
= 23145 1
+ 1 5758
= 23149 8
refl 23542
law 23544
subst 23543 5758 14335 22888 23545
+ 1 22884
= 23145 23547
spec 56 1 4359
refl 23540
law 23550
subst 23548 55 1 23549 23551
subst 23541 23542 23494 23546 23552
spec 21675 1 21676
subst 23539 23540 23494 23553 23554
= 527 64
refl 20705
law 23557
subst 23556 241 21284 21333 23558
subst 23537 23538 23494 23555 23559
refl 21477
law 23561
subst 23536 20705 23494 23560 23562
subst 23493 23495 23435 23535 23563
subst 23492 21477 23435 23564 22071
subst 23433 23436 23192 23491 23565
refl 23430
law 23567
subst 23432 21478 23192 23566 23568
* 1 21485
= 21486 23570
refl 21479
law 23572
subst 23571 526 5737 5793 23573
subst 23191 23430 23193 23569 23574
subst 23191 23193 22348 23429 23575
refl 21483
law 23577
subst 23190 21479 22348 23576 23578
subst 21491 22715 22357 23188 23579
subst 21491 22357 22352 22714 23580
subst 22353 21483 22352 23581 23578
* 5 22332
* 1 23583
+ 23584 23016
+ 23434 23585
+ 64 23586
* 23587 11817
* 17 22361
* 5 23589
+ 23590 23020
+ 23437 23591
+ 9066 23592
+ 127 240
* 23593 23594
= 23595 1
+ 22329 22338
+ 23597 22385
+ 22370 22358
+ 23599 22390
= 23600 1
+ 23599 1
= 23602 22450
spec 22773 22338 22774
spec 23603 22385 23604
subst 23601 22395 22352 22448 23605
* 64 11817
* 23586 11817
+ 23607 23608
* 9066 23594
* 23592 23594
+ 23610 23611
= 23612 1
+ 23597 23608
+ 23599 23611
= 23615 23602
= 23611 1
+ 22331 22340
+ 23618 22462
+ 22372 22360
+ 23620 22467
= 23621 1
+ 23620 1
= 23623 22516
* 112 17927
* 17 23625
+ 23626 5
+ 23627 1
+ 23626 8
= 23628 23629
all 23630
spec 23 22331 4359
spec 23631 22340 23632
spec 23624 22462 23633
subst 23622 22479 22385 22514 23634
* 23434 11817
* 23585 11817
+ 23636 23637
* 23437 23594
* 23591 23594
+ 23639 23640
= 23641 1
+ 23618 23637
+ 23620 23640
= 23644 23623
= 23640 1
+ 22335 22343
+ 23647 22536
+ 22375 22364
+ 23649 22541
= 23650 1
+ 23649 1
= 23652 22584
* 240 22568
* 112 23654
* 17 23655
+ 23656 5
+ 23657 1
+ 23656 8
= 23658 23659
all 23660
spec 23 22335 4359
spec 23661 22343 23662
spec 23653 22536 23663
subst 23651 22560 22462 22582 23664
* 23584 11817
* 23016 11817
+ 23666 23667
* 23590 23594
* 23020 23594
+ 23669 23670
= 23671 1
+ 23647 23667
+ 23649 23670
= 23674 23652
= 23670 1
* 23016 127
+ 23025 23677
* 23020 240
+ 23028 23679
= 23680 1
+ 22337 23677
+ 22377 23679
= 23683 22414
= 23679 1
* 1 23342
* 23019 240
* 5 23687
= 23688 59
= 23687 1
subst 23690 23336 22344 23341 23343
refl 23686
law 23692
subst 23689 23342 22344 23691 23693
spec 23058 127 23059
subst 23685 23686 22345 23694 23695
refl 23682
law 23697
subst 23684 23677 22345 23696 23698
+ 1 23679
= 23680 23700
refl 23678
law 23702
subst 23701 23025 22337 23061 23703
subst 23681 23682 22536 23699 23704
* 23020 128
+ 23028 23056
= 23706 23707
* 17 15061
* 23709 8
* 23709 5
* 23709 1
+ 23711 23712
= 23710 23713
all 23714
spec 74 23016 4359
spec 23715 112 23716
spec 23708 127 23717
subst 23676 23678 22536 23705 23718
refl 23673
law 23720
subst 23675 23667 22536 23719 23721
+ 1 23670
= 23671 23723
= 23669 1
* 23584 112
* 23584 127
+ 23726 23727
* 23590 127
* 23590 240
+ 23729 23730
= 23731 1
+ 22335 23727
+ 22375 23730
= 23734 22412
= 23730 1
* 23583 127
* 1 23737
* 23589 240
* 5 23739
= 23740 59
= 23739 1
* 22332 127
* 5 23743
* 22361 240
* 17 23745
= 23746 70
= 23745 1
* 240 14872
* 525 17927
= 23750 1
* 13986 525
* 22332 1
* 240 21545
= 23753 23754
spec 23251 240 23252
spec 23755 525 23756
* 13975 525
* 13976 608
= 23759 5801
refl 23758
law 23761
subst 23760 13975 13986 23461 23762
= 1 23759
* 13976 1
* 525 5758
= 23765 23766
spec 22840 127 22841
spec 23767 525 23768
subst 23764 23758 23749 23769 23762
subst 23751 23758 23752 23763 23770
subst 23751 23752 22341 23757 23771
* 240 22825
* 525 23256
= 23774 21545
refl 23773
law 23776
subst 23775 22825 14872 23259 23777
* 22361 1
* 525 5800
= 23779 23780
spec 22840 525 22841
spec 23781 127 23782
subst 23748 23773 23749 23778 23783
subst 23748 23749 22341 23772 23784
refl 23744
law 23786
subst 23747 23743 22341 23785 23787
* 23589 1
* 17 23779
= 23789 23790
spec 14107 22332 14108
spec 23791 127 23792
subst 23742 23744 22342 23788 23793
refl 23738
law 23795
subst 23741 23737 22342 23794 23796
* 23590 1
* 5 23789
= 23798 23799
spec 85 23583 14043
spec 23800 127 23801
subst 23736 23738 22343 23797 23802
refl 23733
law 23804
subst 23735 23727 22343 23803 23805
+ 1 23730
= 23731 23807
= 23729 1
* 23583 112
* 1 23810
* 23589 127
* 5 23812
= 23813 59
= 23812 1
* 22332 112
* 5 23816
* 22361 127
* 17 23818
= 23819 70
= 23818 1
* 240 5724
* 525 5726
= 23823 21545
refl 23822
law 23825
subst 23824 5724 5732 5804 23826
spec 23781 112 23782
subst 23821 23822 22806 23827 23828
subst 23821 22806 22333 22846 23829
refl 23817
law 23831
subst 23820 23816 22333 23830 23832
spec 23791 112 23792
subst 23815 23817 22334 23833 23834
refl 23811
law 23836
subst 23814 23810 22334 23835 23837
spec 23800 112 23801
subst 23809 23811 22335 23838 23839
refl 23728
law 23841
subst 23808 23726 22335 23840 23842
subst 23732 23733 23647 23806 23843
* 23590 128
+ 23729 23798
= 23845 23846
* 112 22568
* 17 23848
* 23849 8
* 23849 5
* 23849 1
+ 23851 23852
= 23850 23853
all 23854
spec 74 23584 4359
spec 23855 112 23856
spec 23847 127 23857
subst 23725 23728 23647 23844 23858
refl 23668
law 23860
subst 23724 23666 23647 23859 23861
subst 23672 23673 23648 23722 23862
* 23591 1
+ 23798 23056
= 23864 23865
+ 23849 5
* 23867 1
+ 23852 59
= 23868 23869
all 23870
spec 80 23584 4359
spec 23871 23016 23872
spec 23866 11817 23873
subst 23646 23668 23648 23863 23874
subst 23646 23648 22462 23665 23875
refl 23643
law 23877
subst 23645 23637 22462 23876 23878
+ 1 23640
= 23641 23880
= 23639 1
* 23434 112
+ 23883 23442
* 23437 127
+ 23885 23445
= 23886 1
+ 22331 23442
+ 22372 23445
= 23889 22405
refl 23888
law 23891
subst 23890 23442 22340 23475 23892
= 23886 23479
= 23885 1
* 1 22920
* 15255 127
* 5 23897
= 23898 59
= 23897 1
subst 23900 22914 22330 22919 22921
refl 23896
law 23902
subst 23899 22920 22330 23901 23903
spec 23472 112 23473
subst 23895 23896 22331 23904 23905
refl 23884
law 23907
subst 23894 23883 22331 23906 23908
subst 23887 23888 23618 23893 23909
* 23437 128
+ 23885 23470
= 23911 23912
* 17 15016
* 23914 8
* 23914 5
* 23914 1
+ 23916 23917
= 23915 23918
all 23919
spec 74 23434 4359
spec 23920 112 23921
spec 23913 127 23922
subst 23882 23884 23618 23910 23923
refl 23638
law 23925
subst 23881 23636 23618 23924 23926
subst 23642 23643 23619 23879 23927
* 23592 1
+ 23470 23864
= 23929 23930
+ 23914 5
* 23932 1
+ 23917 59
= 23933 23934
all 23935
spec 80 23434 4359
spec 23936 23585 23937
spec 23931 11817 23938
subst 23617 23638 23619 23928 23939
subst 23617 23619 22385 23635 23940
refl 23614
law 23942
subst 23616 23608 22385 23941 23943
+ 1 23611
= 23612 23945
= 23610 1
+ 23024 23441
+ 23027 23444
= 23949 1
+ 22329 23441
+ 22370 23444
= 23952 22398
refl 23951
law 23954
subst 23953 23441 22338 23481 23955
+ 1 23444
= 23949 23957
refl 23948
law 23959
subst 23958 23024 22329 23067 23960
subst 23950 23951 23597 23956 23961
* 9066 128
+ 23027 14092
= 23963 23964
* 9067 8
* 9067 5
+ 23967 23077
= 23966 23968
all 23969
spec 74 64 4359
spec 23970 112 23971
spec 23965 127 23972
subst 23947 23948 23597 23962 23973
refl 23609
law 23975
subst 23946 23607 23597 23974 23976
subst 23613 23614 23598 23944 23977
* 23593 1
+ 14092 23929
= 23979 23980
spec 23080 23586 23081
spec 23981 11817 23982
subst 23596 23609 23598 23978 23983
subst 23596 23598 22352 23606 23984
* 23587 2540
* 23593 2797
= 23987 23979
= 402 13151
spec 15 127 4359
spec 23989 112 23990
refl 23986
law 23992
subst 23988 2540 11817 23991 23993
* 1 2797
= 21475 23995
= 21474 1
* 23087 23494
* 23089 23087
= 23999 1
+ 23435 23585
+ 23438 1
+ 23437 1
+ 9066 24003
= 24002 24004
+ 23075 1
+ 9067 8
= 24006 24007
all 24008
spec 23 64 4359
spec 24009 23434 24010
spec 24005 23585 24011
* 2199 23494
+ 23495 24013
* 23019 23087
+ 23496 24015
= 24016 1
+ 23435 24013
+ 23438 24015
= 24019 24002
= 24015 1
+ 23016 23584
+ 23020 1
+ 1 23020
= 24023 24024
spec 15 23016 4359
spec 24025 23584 24026
* 2199 14335
+ 22878 24028
* 23019 2199
+ 23093 24030
= 24031 1
+ 23016 24028
+ 23020 24030
= 24034 24023
= 24030 1
* 5 23286
* 5 22361
* 17 24038
= 24039 1
* 64 22332
spec 14094 22332 14095
* 59 22332
* 69 22361
* 1 22361
= 24044 24045
refl 24043
law 24047
subst 24046 59 64 14071 24048
= 1 24044
spec 84 22332 14109
subst 24050 24043 24037 24051 24048
subst 24040 24043 24041 24049 24052
subst 24040 24041 23584 24042 24053
* 525 14335
* 5 24055
* 608 2199
* 17 24057
= 24058 70
= 24057 1
* 1 13976
* 5 23240
= 24062 59
refl 24061
law 24064
subst 24063 13976 22332 23243 24065
* 15188 240
spec 23307 240 23308
* 21545 240
* 22836 525
= 24070 15188
refl 24069
law 24072
subst 24071 21545 15188 23118 24073
= 1 24070
spec 22839 240 23318
subst 24075 24069 24055 24076 24073
subst 24060 24069 24067 24074 24077
subst 24060 24067 24061 24068 24078
subst 24060 24061 23286 24066 24079
refl 24056
law 24081
subst 24059 24055 23286 24080 24082
spec 23049 14335 23050
subst 24036 24056 24037 24083 24084
subst 24036 24037 23584 24054 24085
refl 24033
law 24087
subst 24035 24028 23584 24086 24088
+ 1 24030
= 24031 24090
refl 24029
law 24092
subst 24091 22878 23016 23124 24093
subst 24032 24033 24022 24089 24094
* 23019 8
+ 23093 23047
= 24096 24097
* 15061 8
* 15061 5
* 15061 1
+ 24100 24101
= 24099 24102
all 24103
spec 74 2199 4359
spec 24104 1 24105
spec 24098 14335 24106
subst 24021 24029 24022 24095 24107
subst 24021 24022 23585 24027 24108
refl 24018
law 24110
subst 24020 24013 23585 24109 24111
+ 1 24015
= 24016 24113
refl 24014
law 24115
subst 24114 23495 23435 23535 24116
subst 24017 24018 24001 24112 24117
spec 23136 23494 23137
subst 24000 24014 24001 24118 24119
subst 24000 24001 23587 24012 24120
* 23087 20705
* 23089 527
= 24123 23134
refl 24122
law 24125
subst 24124 20705 23494 23560 24126
* 1 527
= 21474 24128
refl 20706
law 24130
subst 24129 527 23087 23169 24131
subst 23997 24122 23998 24127 24132
subst 23997 23998 23587 24121 24133
refl 20707
law 24135
subst 23996 20706 23587 24134 24136
subst 21476 23986 23588 23994 24137
subst 21476 23588 22352 23985 24138
subst 21476 22352 21483 23582 24139
subst 21476 21483 20708 22328 24140
mp 20709 21473 24141
mp 20704 4359 24142
intro 24143
gen 24144
mp 20615 20616 24145
intro 24146
dne 24147
mp 20673 4359 24148
intro 24149
gen 24150
mp 20615 20616 24151
intro 24152
dne 24153
mp 20641 4359 24154
intro 24155
gen 24156
mp 20615 20616 24157
intro 24158
dne 24159
intro 24160
intro 24161
intro 24162
gen 24163
gen 24164
gen 24165
gen 24166
gen 24167
mp 2835 20602 24168
intro 24169
intro 18810
mp 2539 4359 24171
spec 181 5 4359
imp 108 15559
imp 1942 24174
spec 15568 1 15569
spec 24175 5 24176
mp 186 24177 4359
mp 204 24178 4359
mp 20321 24173 24179
intro 24180
dne 24181
intro 24182
mp 2616 24172 24183
intro 24184
intro 24185
gen 24186
gen 24187
mp 2622 24170 24188
intro 24189
= 0 364
imp 24191 89
all 24192
imp 24193 89
imp 24194 89
imp 362 24195
imp 24196 89
= 0 329
imp 24198 89
all 24199
imp 24200 89
imp 24201 89
imp 327 24202
imp 24203 89
= 847 240
imp 24205 89
all 24206
imp 24207 89
imp 24208 400
= 402 407
imp 24210 89
all 24211
imp 24212 89
= 408 393
imp 894 562
imp 24215 89
imp 24216 89
imp 24214 24217
imp 24218 89
imp 24219 89
all 24220
imp 24221 89
imp 24222 89
all 24223
imp 24224 89
imp 24225 89
all 24226
imp 24227 89
imp 24228 89
all 24229
imp 24230 89
imp 24213 24231
imp 24232 89
imp 24209 24233
imp 24234 89
imp 588 975
all 24236
all 24237
imp 24238 625
imp 24239 89
imp 24240 89
imp 424 24241
imp 24242 89
imp 24243 89
all 24244
imp 24245 89
imp 24246 89
all 24247
imp 24248 89
imp 24249 638
imp 24250 89
imp 24251 89
imp 24235 24252
imp 24253 89
imp 24254 89
all 24255
imp 24256 89
imp 24257 89
all 24258
imp 24259 89
= 0 660
imp 24261 89
all 24262
imp 24263 89
imp 24264 89
imp 658 24265
imp 24266 89
imp 24267 89
imp 24260 24268
imp 24269 89
imp 24270 89
imp 24204 24271
imp 24272 89
imp 24273 89
all 24274
imp 24275 89
imp 24276 89
all 24277
imp 24278 89
imp 1050 24279
all 24280
imp 24281 89
imp 24197 24282
imp 24283 89
imp 24284 89
imp 24197 24285
imp 24286 89
imp 24287 89
all 24288
imp 24289 89
spec 2533 0 4359
* 51 0
s 24292
= 356 24293
imp 24294 89
all 24295
imp 24296 89
* 1 24293
+ 24298 0
= 0 24299
imp 24300 89
all 24301
imp 24302 89
imp 24303 89
imp 24297 24304
imp 24305 89
* 261 0
s 24307
= 169 24308
imp 24309 89
all 24310
imp 24311 89
* 1 24308
+ 24313 17
= 0 24314
imp 24315 89
all 24316
imp 24317 89
imp 24318 89
imp 24312 24319
imp 24320 89
* 652 0
s 24322
= 651 24323
imp 24324 89
all 24325
imp 24326 89
* 1 24323
+ 24328 18
= 0 24329
imp 24330 89
all 24331
imp 24332 89
imp 24333 89
imp 24327 24334
imp 24335 89
imp 24336 89
imp 3281 24337
imp 24338 89
imp 24339 89
imp 24321 24340
imp 24341 89
imp 24342 89
all 24343
imp 24344 89
imp 24345 89
all 24346
imp 24347 89
imp 1050 24348
all 24349
imp 24350 89
imp 24306 24351
imp 24352 89
imp 24353 89
imp 24306 24354
imp 24355 89
spec 24288 0 4359
spec 1216 24292 4359
mp 24297 4359 24358
* 0 24293
+ 24360 0
= 0 24361
spec 24301 0 4359
= 1 24361
= 24361 1
+ 0 0
+ 1 0
= 24361 24367
= 24360 1
* 0 51
spec 49 51 4359
= 24360 48
= 24293 193
mul0 51
law 24374
refl 24293
law 24376
subst 24373 24292 0 24375 24377
refl 24360
law 24379
subst 24372 24293 51 24378 24380
subst 24369 24370 0 24371 24381
refl 24361
law 24383
subst 24368 24360 0 24382 24384
subst 24365 24366 0 20256 24385
subst 24364 24361 0 24386 24384
mp 24362 24363 24387
intro 24388
mp 24303 24359 24389
intro 24390
mp 24306 4359 24391
spec 181 1 4359
imp 97 186
imp 1197 24394
all 24175
spec 125 193 4359
spec 24396 0 24397
spec 24395 1 24398
mp 1050 24399 4359
mp 97 24400 18807
mp 180 24393 24401
intro 24402
dne 24403
intro 24404
gen 24405
mp 24350 24392 24406
intro 24407
mp 24353 24392 24408
intro 24409
mp 24356 24357 24410
intro 24411
mp 24290 24291 24412
intro 24413
gen 24414
gen 24415
mp 2537 24190 24416
intro 24417
= 51 417
imp 24419 89
all 24420
imp 24421 89
imp 24422 89
imp 416 24423
imp 24424 89
= 51 300
imp 24426 89
all 24427
imp 24428 89
imp 24429 89
imp 298 24430
imp 24431 89
s 13984
+ 24433 1
= 24434 435
imp 24435 89
all 24436
imp 24437 89
+ 440 13984
= 51 24439
imp 24440 89
all 24441
imp 24442 89
imp 24443 89
imp 24438 24444
imp 24445 89
imp 24432 24446
imp 1197 24447
all 24448
all 24449
imp 24425 89
imp 24450 24451
imp 24452 89
imp 24453 89
imp 24425 24454
imp 24455 89
imp 24456 89
all 24457
imp 24458 89
spec 2399 51 4359
* 51 51
s 24461
= 412 24462
imp 24463 89
all 24464
imp 24465 89
* 1 24462
+ 24467 51
= 51 24468
imp 24469 89
all 24470
imp 24471 89
imp 24472 89
imp 24466 24473
imp 24474 89
* 168 51
s 24476
= 7 24477
imp 24478 89
all 24479
imp 24480 89
* 1 24477
+ 24482 5
= 51 24483
imp 24484 89
all 24485
imp 24486 89
imp 24487 89
imp 24481 24488
imp 24489 89
s 3473
+ 24491 1
* 433 51
s 24493
= 24492 24494
imp 24495 89
all 24496
imp 24497 89
* 1 24494
+ 24499 3473
= 51 24500
imp 24501 89
all 24502
imp 24503 89
imp 24504 89
imp 24498 24505
imp 24506 89
imp 24490 24507
imp 1197 24508
all 24509
all 24510
imp 24475 89
imp 24511 24512
imp 24513 89
imp 24514 89
imp 24475 24515
imp 24516 89
spec 24457 51 4359
+ 411 0
= 24519 24462
spec 24464 0 4359
= 24519 1
+ 51 51
= 1 24462
= 24462 1
= 1 24523
= 24523 1
s 10010
= 24528 193
refl 24528
law 24530
subst 24529 10010 51 10012 24531
addS 51 0
law 24533
subst 24527 24528 411 24532 24534
refl 24523
law 24536
subst 24526 24523 411 24535 24537
= 24462 193
spec 56 51 4359
refl 24462
law 24541
subst 24539 24461 51 24540 24542
subst 24525 411 24523 24538 24543
subst 24524 24462 24523 24544 24542
+ 24523 0
add0 24523
law 24547
= 24519 24367
refl 24519
law 24550
subst 24549 411 24523 24538 24551
subst 24522 24546 24523 24548 24552
subst 24522 24523 24462 24545 24553
mp 24520 24521 24554
intro 24555
mp 24466 4359 24556
* 0 24462
+ 24558 51
= 51 24559
spec 24470 0 4359
= 1 24559
= 24559 1
+ 0 51
spec 3 51 4359
+ 1 51
= 24559 24566
= 24558 1
* 0 24523
spec 49 24523 4359
= 24558 48
refl 24558
law 24572
subst 24571 24462 24523 24544 24573
subst 24568 24569 0 24570 24574
refl 24559
law 24576
subst 24567 24558 0 24575 24577
subst 24563 24564 51 24565 24578
subst 24562 24559 51 24579 24577
mp 24560 24561 24580
intro 24581
mp 24472 24557 24582
intro 24583
mp 24475 4359 24584
= 2 17
imp 24586 89
all 24587
imp 24588 89
= 372 0
imp 24590 89
all 24591
imp 24592 89
imp 97 15559
imp 24593 24594
spec 15568 0 15569
spec 24595 5 24596
mp 1197 24597 4359
spec 97 5 4359
mp 24589 24598 24599
mp 20321 24173 24600
intro 24601
dne 24602
intro 24603
intro 24604
gen 24605
gen 24606
mp 24511 4359 24607
mp 24475 24608 24584
intro 24609
mp 24514 24585 24610
intro 24611
mp 24517 24518 24612
intro 24613
mp 24459 24460 24614
intro 24615
gen 24616
mp 2402 24418 24617
intro 24618
imp 2155 7642
imp 24620 89
imp 24621 89
imp 371 24622
imp 24623 89
imp 24624 89
all 24625
imp 24626 89
imp 24627 89
all 24628
imp 24629 89
= 1784 0
imp 24631 89
all 24632
imp 24633 89
imp 24634 400
= 2 608
imp 24636 89
all 24637
imp 24638 89
= 2115 955
imp 1830 2268
imp 24641 89
imp 24642 89
imp 24640 24643
imp 24644 89
imp 24645 89
all 24646
imp 24647 89
imp 24648 89
all 24649
imp 24650 89
imp 24651 89
all 24652
imp 24653 89
imp 24654 89
all 24655
imp 24656 89
imp 24639 24657
imp 24658 89
imp 24635 24659
imp 24660 89
imp 1197 3256
all 24662
all 24663
imp 24664 1680
imp 24665 89
imp 24666 89
imp 424 24667
imp 24668 89
imp 24669 89
all 24670
imp 24671 89
imp 24672 89
all 24673
imp 24674 89
imp 24675 638
imp 24676 89
imp 24677 89
imp 24661 24678
imp 24679 89
imp 24680 89
all 24681
imp 24682 89
imp 24683 89
all 24684
imp 24685 89
imp 24686 1018
imp 24687 89
imp 24688 89
imp 24630 24689
imp 24690 89
imp 24691 89
all 24692
imp 24693 89
imp 24694 89
all 24695
imp 2353 679
all 24697
imp 24698 89
imp 2349 24699
imp 24700 89
imp 24701 89
imp 371 24702
imp 24703 89
imp 24704 89
all 24705
imp 24706 89
imp 24707 89
all 24708
imp 24709 89
imp 2155 9908
imp 24711 89
imp 24712 89
imp 371 24713
imp 24714 89
imp 24715 89
all 24716
imp 24717 89
imp 24718 89
all 24719
imp 24720 89
= 847 0
imp 24722 89
all 24723
imp 24724 89
imp 24725 400
= 2 407
imp 24727 89
all 24728
imp 24729 89
= 2115 393
imp 894 2268
imp 24732 89
imp 24733 89
imp 24731 24734
imp 24735 89
imp 24736 89
all 24737
imp 24738 89
imp 24739 89
all 24740
imp 24741 89
imp 24742 89
all 24743
imp 24744 89
imp 24745 89
all 24746
imp 24747 89
imp 24730 24748
imp 24749 89
imp 24726 24750
imp 24751 89
imp 1197 975
all 24753
all 24754
imp 24755 1680
imp 24756 89
imp 24757 89
imp 424 24758
imp 24759 89
imp 24760 89
all 24761
imp 24762 89
imp 24763 89
all 24764
imp 24765 89
imp 24766 638
imp 24767 89
imp 24768 89
imp 24752 24769
imp 24770 89
imp 24771 89
all 24772
imp 24773 89
imp 24774 89
all 24775
imp 24776 89
imp 24777 1018
imp 24778 89
imp 24779 89
imp 24721 24780
imp 24781 89
imp 24782 89
all 24783
imp 24784 89
imp 24785 89
all 24786
imp 24787 89
imp 24710 24788
imp 392 3195
all 24790
imp 24791 89
imp 388 24792
imp 24793 89
imp 24794 89
imp 371 24795
imp 24796 89
imp 24797 89
all 24798
imp 24799 89
imp 24800 89
all 24801
imp 24802 89
imp 709 7725
all 24804
imp 24805 89
imp 705 24806
imp 24807 89
imp 24808 89
imp 371 24809
imp 24810 89
imp 24811 89
all 24812
imp 24813 89
imp 24814 89
all 24815
imp 24816 89
= 2403 525
imp 24818 89
all 24819
imp 24820 89
imp 24821 400
= 853 584
imp 24823 89
all 24824
imp 24825 89
= 858 902
imp 2448 933
imp 24828 89
imp 24829 89
imp 24827 24830
imp 24831 89
imp 24832 89
all 24833
imp 24834 89
imp 24835 89
all 24836
imp 24837 89
imp 24838 89
all 24839
imp 24840 89
imp 24841 89
all 24842
imp 24843 89
imp 24826 24844
imp 24845 89
imp 24822 24846
imp 24847 89
imp 959 2485
all 24849
all 24850
imp 24851 994
imp 24852 89
imp 24853 89
imp 424 24854
imp 24855 89
imp 24856 89
all 24857
imp 24858 89
imp 24859 89
all 24860
imp 24861 89
imp 24862 638
imp 24863 89
imp 24864 89
imp 24848 24865
imp 24866 89
imp 24867 89
all 24868
imp 24869 89
imp 24870 89
all 24871
imp 24872 89
imp 24873 1018
imp 24874 89
imp 24875 89
imp 24817 24876
imp 24877 89
imp 24878 89
all 24879
imp 24880 89
imp 24881 89
all 24882
imp 24883 89
imp 24803 24884
all 24885
imp 392 4650
all 24887
imp 24888 89
imp 388 24889
imp 24890 89
imp 24891 89
imp 371 24892
imp 24893 89
imp 24894 89
all 24895
imp 24896 89
imp 24897 89
all 24898
imp 24899 89
imp 5257 812
imp 24901 89
imp 24902 89
all 24903
imp 24904 89
imp 24905 89
all 24906
imp 24907 89
imp 24908 668
imp 24909 89
imp 24910 89
imp 336 24911
imp 24912 89
imp 24913 89
all 24914
imp 24915 89
imp 24916 89
all 24917
imp 24918 89
imp 709 24919
all 24920
imp 24921 89
imp 705 24922
imp 24923 89
imp 24924 89
imp 371 24925
imp 24926 89
imp 24927 89
all 24928
imp 24929 89
imp 24930 89
all 24931
imp 24932 89
imp 5354 1008
imp 24934 89
imp 24935 89
all 24936
imp 24937 89
imp 24938 89
all 24939
imp 24940 89
imp 24941 1018
imp 24942 89
imp 24943 89
imp 24933 24944
imp 24945 89
imp 24946 89
all 24947
imp 24948 89
imp 24949 89
all 24950
imp 24951 89
imp 24900 24952
all 24953
all 24954
spec 1033 17 4359
spec 24955 5 24956
spec 24886 0 24957
spec 24789 1 24958
mp 2367 24959 4359
= 5 51
= 17 51
+ 0 5
= 24963 1
= 24963 2
imp 24777 1692
= 2403 0
imp 24967 89
all 24968
imp 24969 89
imp 24970 400
= 2 584
imp 24972 89
all 24973
imp 24974 89
= 2115 902
imp 2448 2268
imp 24977 89
imp 24978 89
imp 24976 24979
imp 24980 89
imp 24981 89
all 24982
imp 24983 89
imp 24984 89
all 24985
imp 24986 89
imp 24987 89
all 24988
imp 24989 89
imp 24990 89
all 24991
imp 24992 89
imp 24975 24993
imp 24994 89
imp 24971 24995
imp 24996 89
imp 24997 2322
imp 24998 89
imp 24999 89
all 25000
imp 25001 89
imp 25002 89
all 25003
imp 25004 89
imp 25005 1692
all 25006
spec 2333 127 4359
spec 25007 112 25008
spec 24966 1 25009
mp 24686 25010 4359
refl 2
law 25012
subst 24965 1 51 25011 25013
subst 24964 24564 51 24565 25014
spec 9920 5 9957
mp 24630 25016 4359
subst 5950 5 0 25017 6249
subst 5812 2 51 25015 25018
subst 5811 8 51 25019 4359
intro 25020
mp 24687 4359 7396
intro 25022
dne 25023
mp 1017 25021 25024
intro 25025
mp 24686 4359 4359
intro 25027
intro 25028
mp 24687 4359 25029
intro 25030
dne 25031
mp 24686 25026 25032
intro 25033
mp 24688 4359 4359
intro 25035
intro 25036
mp 24690 4359 25037
intro 25038
dne 25039
mp 24688 25034 25040
intro 25041
mp 24630 4359 4359
intro 25043
intro 25044
mp 24690 4359 25045
intro 25046
dne 25047
mp 24630 25042 25048
intro 25049
mp 24691 25050 4359
mp 24962 4359 25051
intro 25052
gen 25053
mp 24693 4359 25054
intro 25055
dne 25056
mp 24961 4359 25057
intro 25058
gen 25059
mp 24696 24960 25060
intro 25061
dne 25062
intro 25063
gen 25064
gen 25065
gen 25066
mp 2371 24619 25067
intro 25068
= 357 1
= 357 55
imp 1197 3952
all 25072
all 25073
imp 25074 1680
imp 25075 89
imp 25076 89
imp 424 25077
imp 25078 89
imp 25079 89
all 25080
imp 25081 89
imp 25082 89
all 25083
imp 25084 89
imp 25085 1692
spec 2230 112 4359
spec 25086 1 25087
mp 2319 25088 4359
refl 55
law 25090
subst 25071 1 51 25089 25091
subst 25070 24461 51 24540 25092
imp 2235 2113
imp 2265 2176
imp 25095 89
imp 25096 89
imp 2241 25097
imp 25098 89
imp 25099 89
all 25100
imp 25101 89
imp 25102 89
all 25103
imp 25104 89
imp 25105 89
all 25106
imp 25107 89
imp 25108 89
all 25109
imp 25110 89
imp 2240 25111
imp 25112 89
imp 25094 25113
imp 25114 89
= 3488 0
imp 25116 89
all 25117
imp 25118 89
imp 25119 3348
= 2 525
imp 25121 89
all 25122
imp 25123 89
= 2115 584
imp 2167 3355
imp 25126 89
imp 25127 89
imp 3915 25128
imp 25129 89
imp 25130 89
imp 25125 25131
imp 25132 89
imp 25133 89
all 25134
imp 25135 89
imp 25136 89
all 25137
imp 25138 89
imp 25139 89
all 25140
imp 25141 89
imp 25142 89
all 25143
imp 25144 89
imp 25124 25145
imp 25146 89
imp 25120 25147
imp 25148 89
imp 25119 191
imp 2167 1947
imp 25151 89
imp 25152 89
imp 3915 25153
imp 25154 89
imp 25155 89
imp 25125 25156
imp 25157 89
imp 25158 89
all 25159
imp 25160 89
imp 25161 89
all 25162
imp 25163 89
imp 25164 89
all 25165
imp 25166 89
imp 25167 89
all 25168
imp 25169 89
imp 25124 25170
imp 25171 89
imp 25150 25172
imp 25173 89
imp 25174 6008
imp 25149 25175
imp 24634 191
imp 1830 25153
imp 25178 89
imp 25179 89
imp 24640 25180
imp 25181 89
imp 25182 89
all 25183
imp 25184 89
imp 25185 89
all 25186
imp 25187 89
imp 25188 89
all 25189
imp 25190 89
imp 25191 89
all 25192
imp 25193 89
imp 24639 25194
imp 25195 89
imp 25177 25196
imp 25197 89
imp 25198 104
imp 24661 25199
all 25200
imp 16240 191
imp 894 2073
imp 25203 89
imp 25204 89
imp 16246 25205
imp 25206 89
imp 25207 89
all 25208
imp 25209 89
imp 25210 89
all 25211
imp 25212 89
imp 25213 89
all 25214
imp 25215 89
imp 25216 89
all 25217
imp 25218 89
imp 16245 25219
imp 25220 89
imp 25202 25221
imp 25222 89
imp 25223 104
imp 16267 25224
all 25225
all 25226
spec 2099 127 4359
spec 25227 0 25228
spec 25201 5 25229
spec 25176 51 25230
mp 2289 25231 4359
spec 2197 127 4359
mp 25115 25232 25233
subst 7460 5 51 25234 7524
subst 7458 55 51 25093 25235
subst 5811 59 51 25236 4359
intro 25237
mp 2320 4359 7531
intro 25239
dne 25240
mp 637 25238 25241
intro 25242
mp 2319 4359 4359
intro 25244
intro 25245
mp 2320 4359 25246
intro 25247
dne 25248
mp 2319 25243 25249
intro 25250
mp 2321 4359 4359
intro 25252
intro 25253
mp 2323 4359 25254
intro 25255
dne 25256
mp 2321 25251 25257
intro 25258
mp 2289 4359 4359
intro 25260
intro 25261
mp 2323 4359 25262
intro 25263
dne 25264
mp 2289 25259 25265
intro 25266
mp 2324 25267 4359
mp 24962 4359 25268
intro 25269
gen 25270
mp 2326 4359 25271
intro 25272
dne 25273
mp 24961 4359 25274
intro 25275
gen 25276
mp 2329 4359 25277
intro 25278
dne 25279
intro 25280
gen 25281
gen 25282
gen 25283
mp 2334 25069 25284
intro 25285
= 239 15450
imp 25287 89
all 25288
imp 25289 89
+ 15455 127
= 112 25291
imp 25292 89
all 25293
imp 25294 89
imp 25295 89
imp 25290 25296
imp 25297 89
imp 17026 5811
imp 25298 25299
= 169 16978
imp 25301 89
all 25302
imp 25303 89
+ 16983 17
= 127 25305
imp 25306 89
all 25307
imp 25308 89
imp 25309 89
imp 25304 25310
imp 25311 89
= 7 16978
imp 25313 89
all 25314
imp 25315 89
+ 16983 5
= 127 25317
imp 25318 89
all 25319
imp 25320 89
imp 25321 89
imp 25316 25322
imp 25323 89
imp 25324 104
imp 25312 25325
all 25326
= 525 341
imp 25328 89
all 25329
imp 25330 89
imp 25331 89
imp 340 25332
imp 25333 89
imp 25334 104
imp 16944 25335
all 25336
all 25337
all 25338
spec 354 5 4359
spec 25339 1 25340
spec 352 0 25341
spec 25327 17 25342
spec 25300 51 25343
mp 1046 25344 4359
mp 424 25345 4359
intro 25346
mp 1046 4359 4359
intro 25348
intro 25349
mp 2218 4359 25350
intro 25351
dne 25352
mp 1046 25347 25353
intro 25354
mp 2217 4359 4359
intro 25356
intro 25357
mp 2218 4359 25358
intro 25359
dne 25360
mp 2217 25355 25361
intro 25362
mp 2219 4359 4359
intro 25364
intro 25365
mp 2221 4359 25366
intro 25367
dne 25368
mp 2219 25363 25369
intro 25370
mp 2221 4359 15796
intro 25372
dne 25373
mp 424 25371 25374
intro 25375
mp 2222 25376 4359
mp 24962 4359 25377
intro 25378
gen 25379
mp 2224 4359 25380
intro 25381
dne 25382
mp 24961 4359 25383
intro 25384
gen 25385
mp 2227 4359 25386
intro 25387
dne 25388
intro 25389
gen 25390
gen 25391
mp 2231 25286 25392
intro 25393
imp 1197 2113
= 2115 240
imp 2565 2176
imp 25397 89
imp 25398 89
imp 25396 25399
imp 25400 89
imp 25401 89
all 25402
imp 25403 89
imp 25404 89
all 25405
imp 25406 89
imp 25407 89
all 25408
imp 25409 89
imp 25410 89
all 25411
imp 25412 89
imp 24589 25413
imp 25414 89
imp 25395 25415
imp 25416 89
* 55 51
= 25418 1
= 24963 5
+ 0 17
= 25421 17
= 25418 5
imp 24593 2113
= 2 112
imp 25425 89
all 25426
imp 25427 89
= 2115 525
imp 1897 2176
imp 25430 89
imp 25431 89
imp 25429 25432
imp 25433 89
imp 25434 89
all 25435
imp 25436 89
imp 25437 89
all 25438
imp 25439 89
imp 25440 89
all 25441
imp 25442 89
imp 25443 89
all 25444
imp 25445 89
imp 25428 25446
imp 25447 89
imp 25424 25448
imp 25449 89
imp 25423 25450
imp 1740 25451
imp 1212 25452
imp 1778 25453
imp 25422 25454
= 2115 112
= 239 0
imp 25457 89
all 25458
imp 25459 89
imp 25460 2113
= 2 127
imp 25462 89
all 25463
imp 25464 89
= 2115 608
imp 2021 2176
imp 25467 89
imp 25468 89
imp 25466 25469
imp 25470 89
imp 25471 89
all 25472
imp 25473 89
imp 25474 89
all 25475
imp 25476 89
imp 25477 89
all 25478
imp 25479 89
imp 25480 89
all 25481
imp 25482 89
imp 25465 25483
imp 25484 89
imp 25461 25485
imp 25486 89
imp 2169 25487
imp 553 25488
imp 2167 25489
imp 20376 25490
imp 25456 25491
all 25492
+ 0 127
= 25494 127
imp 2119 625
imp 25496 89
imp 25497 89
imp 424 25498
imp 25499 89
imp 25500 89
all 25501
imp 25502 89
imp 25503 89
all 25504
imp 25505 89
imp 2169 25115
imp 25506 25507
imp 2167 25508
imp 2143 25509
imp 25495 25510
all 25511
all 25512
imp 25119 2113
imp 3915 2176
imp 25515 89
imp 25516 89
imp 25125 25517
imp 25518 89
imp 25519 89
all 25520
imp 25521 89
imp 25522 89
all 25523
imp 25524 89
imp 25525 89
all 25526
imp 25527 89
imp 25528 89
all 25529
imp 25530 89
imp 25124 25531
imp 25532 89
imp 25514 25533
imp 25534 89
imp 2169 25535
imp 553 25536
imp 2167 25537
imp 2565 25538
imp 25396 25539
all 25540
all 25541
all 25542
imp 24634 1789
imp 2167 1836
imp 25545 89
imp 25546 89
imp 1830 25547
imp 25548 89
imp 25549 89
imp 24640 25550
imp 25551 89
imp 25552 89
all 25553
imp 25554 89
imp 25555 89
all 25556
imp 25557 89
imp 25558 89
all 25559
imp 25560 89
imp 25561 89
all 25562
imp 25563 89
imp 24639 25564
imp 25565 89
imp 25544 25566
imp 25567 89
imp 1926 25568
imp 553 25569
imp 2167 25570
imp 1897 25571
imp 25429 25572
all 25573
all 25574
all 25575
all 25576
spec 20570 0 20571
spec 25577 51 25578
spec 25543 5 25579
spec 25513 1 25580
spec 25493 51 25581
spec 25455 1 25582
spec 3 5 4359
mp 25420 25583 25584
mp 1638 25585 4359
mp 1212 25586 4359
mp 1638 25587 4359
* 357 51
= 25589 1
= 25589 52
refl 25418
law 25592
subst 25591 55 1 23549 25593
subst 25590 52 1 20587 25594
mp 25419 25588 25595
mp 25417 4359 25596
intro 25597
gen 25598
mp 1677 20317 25599
intro 25600
dne 25601
gen 25602
mp 2198 25394 25603
intro 25604
spec 181 525 4359
= 5769 5
imp 25607 89
all 25608
imp 25609 89
= 847 5
imp 25611 89
all 25612
imp 25613 89
imp 25610 25614
imp 19614 25615
= 2403 5
imp 25617 89
all 25618
imp 25619 89
imp 108 25620
imp 5895 25621
all 25622
spec 125 526 4359
spec 25623 240 25624
spec 25616 525 25625
mp 1788 25626 4359
spec 1792 112 4359
mp 1862 25628 4359
intro 25629
mp 1794 25627 25630
mp 20499 25606 25631
intro 25632
dne 25633
intro 25634
mp 1790 4359 25635
+ 407 525
= 25637 584
imp 21443 9220
imp 25639 89
imp 25640 89
imp 517 25641
imp 25642 89
imp 25643 89
imp 3915 25644
imp 25645 89
imp 25646 89
imp 25638 25647
imp 25648 89
imp 25649 89
all 25650
imp 25651 89
imp 25652 89
all 25653
imp 25654 89
imp 25655 89
all 25656
imp 25657 89
spec 1854 112 4359
+ 608 240
= 25660 407
= 1784 492
imp 25662 89
all 25663
imp 25664 89
+ 497 608
= 17 25666
imp 25667 89
all 25668
imp 25669 89
imp 25670 89
imp 25665 25671
imp 25672 89
imp 25673 89
imp 490 25674
imp 25675 89
imp 25676 89
imp 424 25677
imp 25678 89
imp 25679 89
all 25680
imp 25681 89
imp 25682 89
all 25683
imp 25684 89
imp 21880 89
imp 20613 25686
imp 25687 89
imp 25688 89
imp 2659 25689
imp 25690 89
imp 25691 89
imp 25685 25692
imp 25693 89
imp 25694 89
imp 25661 25695
imp 25696 89
imp 25697 89
all 25698
imp 25699 89
imp 25700 89
all 25701
imp 25702 89
spec 25656 17 4359
= 16123 608
= 3488 1996
imp 25706 89
all 25707
imp 25708 89
+ 2001 525
= 17 25710
imp 25711 89
all 25712
imp 25713 89
imp 25714 89
imp 25709 25715
imp 25716 89
imp 25717 89
imp 1994 25718
imp 25719 89
imp 25720 89
imp 424 25721
imp 25722 89
imp 25723 89
all 25724
imp 25725 89
imp 25726 89
all 25727
imp 25728 89
imp 21814 89
imp 25506 25730
imp 25731 89
imp 25732 89
imp 1897 25733
imp 25734 89
imp 25735 89
imp 25729 25736
imp 25737 89
imp 25738 89
imp 25705 25739
imp 25740 89
imp 25741 89
all 25742
imp 25743 89
spec 25701 5 4359
spec 25742 1 4359
mp 1862 4359 4359
mp 1897 4359 4359
mp 1924 4359 4359
mp 553 4359 4359
mp 1926 25750 4359
intro 25751
mp 1946 25749 25752
intro 25753
mp 1949 25748 25754
intro 25755
mp 1952 25747 25756
intro 25757
mp 1955 25746 25758
intro 25759
mp 25744 25745 25760
intro 25761
mp 25703 25704 25762
intro 25763
mp 25658 25659 25764
intro 25765
intro 25766
mp 1857 25636 25767
intro 25768
intro 25769
intro 25770
intro 25771
intro 25772
intro 25773
gen 25774
gen 25775
gen 25776
gen 25777
gen 25778
gen 25779
gen 25780
mp 2112 25605 25781
intro 25782
imp 553 89
all 25784
spec 1678 17 4359
= 69 193
imp 25787 89
all 25788
= 59 0
imp 25790 89
spec 198 59 4359
= 0 59
imp 1225 18802
spec 189 0 4359
spec 25794 59 25795
= 356 148
imp 25797 89
all 25798
imp 25799 89
imp 1225 25800
imp 1438 25801
spec 1232 5 4359
spec 25802 1 25803
imp 21400 1225
spec 1753 525 4359
spec 25805 5 25806
mp 2045 25807 4359
mp 1221 25804 25808
imp 25506 1225
spec 1753 112 4359
spec 25810 1 25811
mp 553 25812 4359
mp 1225 25809 25813
mp 1229 25796 25814
= 1 69
subst 25816 59 0 4359 7524
mp 25793 25815 25817
intro 25818
mp 25791 25792 25819
= 525 240
* 525 193
* 240 193
= 25822 25823
* 608 193
= 25825 25822
= 608 525
imp 25826 25827
* 407 193
= 25829 221
= 407 5
imp 25830 25831
all 25832
spec 229 525 4359
spec 25833 240 25834
spec 25828 1 25835
= 5800 21545
* 608 1313
= 25838 1
* 240 69
* 1313 608
= 25841 1
* 69 240
* 1313 525
= 25844 1
* 525 1313
= 1 25846
= 25846 1
* 240 9066
* 525 9067
= 25850 1
* 5 21531
* 17 5724
= 25853 70
refl 25852
law 25855
subst 25854 21531 13987 21548 25856
* 2372 17
spec 22853 17 22854
* 5757 17
* 10557 112
= 25861 3413
refl 25860
law 25863
subst 25862 5757 2372 22860 25864
= 1 25861
spec 22867 17 22868
subst 25866 25860 25849 25867 25864
subst 25851 25860 25858 25865 25868
subst 25851 25858 25852 25859 25869
subst 25851 25852 22358 25857 25870
= 25846 21545
= 1234 3413
spec 66 17 4359
spec 25873 5 25874
refl 25840
law 25876
subst 25872 69 9066 25875 25877
subst 25848 25849 22358 25871 25878
subst 25847 25840 22358 25879 25877
* 17 1234
= 23077 25881
spec 14107 17 14108
spec 25882 240 25883
= 25844 15188
refl 25843
law 25886
subst 25885 69 9066 25875 25887
subst 25845 23444 22358 25884 25888
subst 25845 22358 25840 25880 25889
= 1 25844
= 19571 407
+ 407 240
= 25893 584
* 1234 525
= 25895 127
imp 20613 25896
imp 21812 25897
imp 21879 25898
imp 25894 25899
imp 21853 25900
+ 584 525
= 25902 955
= 847 1805
imp 25904 89
all 25905
imp 25906 89
+ 1810 407
= 17 25908
imp 25909 89
all 25910
imp 25911 89
imp 25912 89
imp 25907 25913
imp 25914 89
imp 25915 89
imp 1803 25916
imp 25917 89
imp 25918 89
imp 424 25919
imp 25920 89
imp 25921 89
all 25922
imp 25923 89
imp 25924 89
all 25925
imp 25926 89
= 9218 240
imp 21443 25928
imp 930 25929
imp 25927 25930
imp 25903 25931
imp 21920 25932
all 25933
+ 955 608
= 25935 393
imp 21400 1832
imp 7774 25937
imp 894 25938
imp 25936 25939
imp 21970 25940
all 25941
all 25942
= 584 0
imp 21982 25944
* 59 483
= 25946 17
imp 25947 89
imp 553 25948
imp 25949 89
imp 25950 89
imp 9283 25951
imp 25952 89
imp 25953 89
imp 758 25954
imp 25955 89
imp 25956 89
imp 21988 25957
imp 25958 89
imp 25959 89
all 25960
imp 25961 89
imp 25962 89
all 25963
imp 25964 89
imp 25965 89
all 25966
imp 25967 89
imp 25968 89
all 25969
imp 25970 89
imp 21987 25971
imp 25972 89
imp 25945 25973
imp 25974 89
imp 553 14374
imp 7931 25976
imp 2448 25977
imp 21762 25978
imp 25975 25979
all 25980
all 25981
all 25982
= 4934 483
imp 25984 89
all 25985
imp 25986 89
imp 25987 1789
= 9340 409
imp 25989 89
all 25990
imp 25991 89
= 9345 454
imp 9370 1836
imp 25994 89
imp 25995 89
imp 4980 25996
imp 25997 89
imp 25998 89
imp 25993 25999
imp 26000 89
imp 26001 89
all 26002
imp 26003 89
imp 26004 89
all 26005
imp 26006 89
imp 26007 89
all 26008
imp 26009 89
imp 26010 89
all 26011
imp 26012 89
imp 25992 26013
imp 26014 89
imp 25988 26015
imp 26016 89
imp 8269 1927
imp 1098 26018
imp 21829 26019
imp 26017 26020
all 26021
all 26022
all 26023
all 26024
imp 11098 1789
imp 5236 1839
imp 26027 89
imp 26028 89
imp 11104 26029
imp 26030 89
imp 26031 89
all 26032
imp 26033 89
imp 26034 89
all 26035
imp 26036 89
imp 26037 89
all 26038
imp 26039 89
imp 26040 89
all 26041
imp 26042 89
imp 11103 26043
imp 26044 89
imp 26026 26045
imp 26046 89
= 1861 409
imp 482 1928
imp 26048 26049
imp 26047 26050
all 26051
all 26052
all 26053
all 26054
all 26055
spec 1937 407 4359
spec 26056 608 26057
spec 26025 240 26058
spec 25983 127 26059
spec 25943 112 26060
spec 25934 17 26061
spec 25901 5 26062
mp 21786 26063 4359
mp 25892 26064 4359
mp 21812 26065 4359
mp 2021 26066 4359
mp 2589 26067 4359
subst 25891 25843 112 26068 25887
subst 8908 25843 25840 25890 26069
imp 21756 14407
imp 7931 14418
imp 26072 89
imp 26073 89
imp 2448 26074
imp 26075 89
imp 26076 89
imp 21762 26077
imp 26078 89
imp 26079 89
all 26080
imp 26081 89
imp 26082 89
all 26083
imp 26084 89
imp 26085 89
all 26086
imp 26087 89
imp 26088 89
all 26089
imp 26090 89
imp 21761 26091
imp 26092 89
imp 26071 26093
imp 26094 89
imp 21823 14497
imp 8269 14504
imp 26097 89
imp 26098 89
imp 1098 26099
imp 26100 89
imp 26101 89
imp 21829 26102
imp 26103 89
imp 26104 89
all 26105
imp 26106 89
imp 26107 89
all 26108
imp 26109 89
imp 26110 89
all 26111
imp 26112 89
imp 26113 89
all 26114
imp 26115 89
imp 21828 26116
imp 26117 89
imp 26096 26118
imp 26119 89
* 1234 608
= 26121 127
imp 20613 26122
imp 21812 26123
imp 21879 26124
imp 25894 26125
imp 26120 26126
imp 21890 21934
imp 8460 21946
imp 26129 89
imp 26130 89
imp 482 26131
imp 26132 89
imp 26133 89
imp 21896 26134
imp 26135 89
imp 26136 89
all 26137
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
imp 21895 26148
imp 26149 89
imp 26128 26150
imp 26151 89
= 1831 240
imp 21443 26153
imp 930 26154
imp 25927 26155
imp 25903 26156
imp 26152 26157
all 26158
imp 21933 25944
imp 8999 25951
imp 26161 89
imp 26162 89
imp 3122 26163
imp 26164 89
imp 26165 89
imp 21940 26166
imp 26167 89
imp 26168 89
all 26169
imp 26170 89
imp 26171 89
all 26172
imp 26173 89
imp 26174 89
all 26175
imp 26176 89
imp 26177 89
all 26178
imp 26179 89
imp 21939 26180
imp 26181 89
imp 26160 26182
imp 26183 89
imp 21400 14374
imp 7774 26185
imp 894 26186
imp 25936 26187
imp 26184 26188
all 26189
all 26190
= 955 0
imp 21982 26192
* 59 409
= 26194 17
imp 26195 89
imp 553 26196
imp 26197 89
imp 26198 89
imp 9283 26199
imp 26200 89
imp 26201 89
imp 758 26202
imp 26203 89
imp 26204 89
imp 21988 26205
imp 26206 89
imp 26207 89
all 26208
imp 26209 89
imp 26210 89
all 26211
imp 26212 89
imp 26213 89
all 26214
imp 26215 89
imp 26216 89
all 26217
imp 26218 89
imp 21987 26219
imp 26220 89
imp 26193 26221
imp 26222 89
imp 553 14414
imp 7931 26224
imp 2448 26225
imp 21762 26226
imp 26223 26227
all 26228
all 26229
all 26230
spec 26025 525 26058
spec 26231 127 26232
spec 26191 112 26233
spec 26159 17 26234
spec 26127 5 26235
mp 26095 26236 4359
mp 25892 26237 4359
mp 21812 26238 4359
mp 2021 26239 4359
mp 2589 26240 4359
subst 25842 112 25840 26070 26241
= 1 25841
* 9066 525
spec 25882 525 25883
= 25841 5801
refl 23509
law 26247
subst 26246 69 9066 25875 26248
subst 25842 26244 23437 26245 26249
subst 26243 23509 23437 26250 26248
* 525 9066
* 608 9067
= 26253 1
* 5 10557
* 17 11153
= 26256 70
refl 26255
law 26258
subst 26257 10557 15255 21539 26259
* 2199 17
spec 23049 17 23050
* 22884 17
* 23146 112
= 26264 3413
refl 26263
law 26266
subst 26265 22884 2199 23152 26267
= 1 26264
spec 23294 17 23295
subst 26269 26263 26252 26270 26267
subst 26254 26263 26261 26268 26271
subst 26254 26261 26255 26262 26272
subst 26254 26255 23437 26260 26273
= 25838 5800
* 525 69
refl 26276
law 26277
subst 26275 69 9066 25875 26278
subst 25839 26252 23437 26274 26279
subst 25839 23437 23509 26251 26280
subst 25839 23509 25840 26242 26281
subst 25837 69 193 4359 26282
mp 25824 25836 26283
mp 25821 4359 26284
intro 26285
gen 26286
mp 25789 25820 26287
intro 26288
dne 26289
mp 8843 4359 26290
intro 26291
gen 26292
mp 25785 25786 26293
intro 26294
dne 26295
mp 8842 4359 26296
intro 26297
gen 26298
mp 20615 20616 26299
intro 26300
dne 26301
mp 8215 4359 26302
intro 26303
gen 26304
mp 20615 20616 26305
intro 26306
dne 26307
mp 37 4359 26308
intro 26309
gen 26310
mp 1984 19464 26311
intro 26312
dne 26313
mp 104 4359 26314
intro 26315
spec 20226 1 20227
mp 1980 26317 4359
mp 2094 26318 4359
subst 4322 1 0 26319 4365
subst 6008 0 1 26320 20230
mp 104 4359 26321
intro 26322
mp 19443 26316 26323
intro 26324
dne 26325
intro 26326
intro 26327
gen 26328
gen 26329
gen 26330
gen 26331
mp 2100 25783 26332
intro 26333
mp 1943 4359 4359
intro 26335
intro 26336
mp 1970 4359 26337
intro 26338
dne 26339
mp 1942 26340 4359
intro 26341
intro 26342
gen 26343
gen 26344
gen 26345
mp 1976 26334 26346
intro 26347
mp 1857 4359 4359
intro 26349
intro 26350
mp 1859 4359 26351
intro 26352
dne 26353
mp 1794 26354 25630
= 25843 112
= 25844 127
* 9064 608
= 26358 240
* 13975 407
= 26360 525
* 13976 584
= 26362 1
= 2403 1805
imp 26364 89
all 26365
imp 26366 89
+ 1810 584
= 17 26368
imp 26369 89
all 26370
imp 26371 89
imp 26372 89
imp 26367 26373
imp 26374 89
imp 26375 89
imp 1803 26376
imp 26377 89
imp 26378 89
imp 424 26379
imp 26380 89
imp 26381 89
all 26382
imp 26383 89
imp 26384 89
all 26385
imp 26386 89
= 1052 869
imp 26388 89
all 26389
imp 26390 89
+ 874 955
= 17 26392
imp 26393 89
all 26394
imp 26395 89
imp 26396 89
imp 26391 26397
imp 26398 89
imp 26399 89
imp 866 26400
imp 26401 89
imp 26402 89
imp 424 26403
imp 26404 89
imp 26405 89
all 26406
imp 26407 89
imp 26408 89
all 26409
imp 26410 89
imp 866 9121
imp 26412 89
imp 26413 89
imp 424 26414
imp 26415 89
imp 26416 89
all 26417
imp 26418 89
imp 26419 89
all 26420
imp 26421 89
imp 26422 9063
imp 26411 26423
imp 2420 9161
imp 26425 89
imp 26426 89
imp 424 26427
imp 26428 89
imp 26429 89
all 26430
imp 26431 89
imp 26432 89
all 26433
imp 26434 89
imp 26435 104
imp 8269 26436
all 26437
spec 1782 955 4359
spec 26438 525 26439
spec 26424 17 26440
mp 26387 26441 4359
mp 1830 26442 4359
subst 11793 525 17 26443 11795
* 14335 584
= 26445 112
= 1 525
= 847 905
imp 26448 89
all 26449
imp 26450 89
+ 910 407
= 17 26452
imp 26453 89
all 26454
imp 26455 89
imp 26456 89
imp 26451 26457
imp 26458 89
imp 26459 89
imp 901 26460
imp 26461 89
imp 26462 89
imp 424 26463
imp 26464 89
imp 26465 89
all 26466
imp 26467 89
imp 26468 89
all 26469
imp 26470 89
imp 1803 9039
imp 26472 89
imp 26473 89
imp 424 26474
imp 26475 89
imp 26476 89
all 26477
imp 26478 89
imp 26479 89
all 26480
imp 26481 89
imp 26482 8844
imp 26387 26483
imp 26422 104
imp 7931 26485
all 26486
spec 1782 584 4359
spec 26487 240 26488
spec 26484 5 26489
mp 26471 26490 4359
mp 930 26491 4359
refl 240
law 26493
subst 26447 240 5 26492 26494
* 70 584
= 26496 112
imp 8885 89
imp 1994 26498
imp 26499 89
imp 26500 89
imp 424 26501
imp 26502 89
imp 26503 89
all 26504
imp 26505 89
imp 26506 89
all 26507
imp 26508 89
= 847 492
imp 26510 89
all 26511
imp 26512 89
+ 497 407
= 17 26514
imp 26515 89
all 26516
imp 26517 89
imp 26518 89
imp 26513 26519
imp 26520 89
imp 26521 89
imp 490 26522
imp 26523 89
imp 26524 89
imp 424 26525
imp 26526 89
imp 26527 89
all 26528
imp 26529 89
imp 26530 89
all 26531
imp 26532 89
imp 21357 5723
imp 26533 26534
imp 901 8500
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
imp 26546 104
imp 930 26547
all 26548
spec 1782 608 4359
spec 26549 127 26550
spec 26535 1 26551
mp 26509 26552 4359
imp 1456 449
all 26554
all 26555
* 261 5
s 26557
= 239 26558
imp 26559 89
all 26560
imp 26561 89
* 1 26558
+ 26563 127
= 17 26564
imp 26565 89
all 26566
imp 26567 89
imp 26568 89
imp 26562 26569
imp 26570 89
imp 26571 89
imp 26556 26572
imp 26573 89
imp 26574 89
imp 424 26575
imp 26576 89
imp 26577 89
all 26578
imp 26579 89
imp 26580 89
all 26581
imp 26582 89
+ 584 608
= 858 26584
+ 1 407
= 11866 26586
= 127 407
imp 26587 26588
= 13151 13
= 240 5
imp 26590 26591
all 26592
spec 46 112 4359
spec 26593 608 26594
spec 26589 584 26595
+ 955 127
= 26597 1
+ 955 407
= 1 26599
refl 26584
law 26601
subst 26600 26584 955 4359 26602
subst 26598 955 26584 26603 4359
mp 26585 26596 26604
subst 26583 112 608 26605 4359
mp 21400 26553 26606
subst 5722 127 1 26607 7239
subst 26497 1 127 26608 4359
subst 26446 5 240 26495 26609
subst 26363 17 525 26444 26610
intro 26611
mp 1832 4359 4359
intro 26613
intro 26614
mp 1834 4359 26615
intro 26616
dne 26617
mp 1832 26612 26618
intro 26619
intro 25750
intro 26621
mp 1834 4359 26622
intro 26623
dne 26624
mp 553 26620 26625
intro 26626
mp 1835 4359 4359
intro 26628
intro 26629
mp 1837 4359 26630
intro 26631
dne 26632
mp 1835 26627 26633
intro 26634
mp 930 4359 4359
intro 26636
intro 26637
mp 1837 4359 26638
intro 26639
dne 26640
mp 930 26635 26641
intro 26642
mp 1838 4359 4359
intro 26644
intro 26645
mp 1840 4359 26646
intro 26647
dne 26648
mp 1838 26643 26649
intro 26650
mp 1830 4359 4359
intro 26652
intro 26653
mp 1840 4359 26654
intro 26655
dne 26656
mp 1830 26651 26657
intro 26658
mp 1841 4359 4359
intro 26660
intro 26661
mp 1843 4359 26662
intro 26663
dne 26664
mp 1841 26659 26665
intro 26666
mp 1795 4359 4359
intro 26668
intro 26669
mp 1843 4359 26670
intro 26671
dne 26672
mp 1795 26667 26673
intro 26674
mp 1844 26675 4359
mp 26361 4359 26676
intro 26677
gen 26678
mp 1846 4359 26679
intro 26680
dne 26681
mp 26359 4359 26682
intro 26683
gen 26684
mp 1849 4359 26685
intro 26686
dne 26687
mp 26357 4359 26688
intro 26689
gen 26690
mp 1852 4359 26691
intro 26692
dne 26693
mp 26356 4359 26694
intro 26695
gen 26696
mp 1855 26355 26697
intro 26698
dne 26699
intro 26700
intro 26701
intro 26702
intro 26703
intro 26704
gen 26705
gen 26706
gen 26707
gen 26708
gen 26709
gen 26710
gen 26711
mp 1938 26348 26712
intro 26713
imp 3445 449
all 26715
all 26716
imp 26717 4514
imp 26718 89
imp 26719 89
imp 424 26720
imp 26721 89
imp 26722 89
all 26723
imp 26724 89
imp 26725 89
all 26726
imp 26727 89
imp 26717 3461
imp 26729 89
imp 26730 89
imp 424 26731
imp 26732 89
imp 26733 89
all 26734
imp 26735 89
imp 26736 89
all 26737
imp 26738 89
imp 26739 104
imp 26728 26740
all 26741
all 26742
imp 1782 26743
all 26744
imp 1691 104
imp 2167 26746
all 26747
all 26748
ind 1782
spec 1693 1 4359
mp 1691 26751 4359
subst 4322 1 51 26752 4365
spec 1693 5 4359
mp 2167 26754 4359
subst 6008 51 1 26753 26755
intro 26756
intro 26757
gen 26758
gen 26759
mp 26749 26750 26760
= 17 266
imp 26762 89
imp 553 26763
imp 26764 89
imp 26765 89
all 26766
imp 4675 449
all 26768
all 26769
imp 26770 14914
imp 26771 89
imp 26772 89
imp 424 26773
imp 26774 89
imp 26775 89
all 26776
imp 26777 89
imp 26778 89
all 26779
imp 26780 89
= 5 249
imp 26782 89
imp 25506 26783
imp 26784 89
imp 26785 89
all 26786
imp 26787 89
imp 26781 26788
spec 1750 17 4359
spec 26789 5 26790
mp 26728 26791 4359
= 17 249
imp 26793 89
imp 25506 26794
imp 26795 89
imp 26796 89
all 26797
imp 26770 14902
imp 26799 89
imp 26800 89
imp 424 26801
imp 26802 89
imp 26803 89
all 26804
imp 26805 89
imp 26806 89
all 26807
imp 26808 89
imp 5588 449
all 26810
all 26811
imp 26812 14967
imp 26813 89
imp 26814 89
imp 424 26815
imp 26816 89
imp 26817 89
all 26818
imp 26819 89
imp 26820 89
all 26821
imp 26822 89
= 5 20705
imp 26824 89
imp 20613 26825
imp 26826 89
imp 26827 89
all 26828
imp 26829 89
imp 26823 26830
spec 1750 112 4359
spec 26831 5 26832
mp 26809 26833 4359
= 15363 1
mp 26793 4359 4359
intro 26836
intro 26837
mp 26795 4359 26838
intro 26839
dne 26840
subst 8951 17 249 26841 9581
= 15363 20705
imp 20613 6008
imp 2565 26844
imp 21443 104
imp 2045 26846
all 26847
spec 26848 5 4359
spec 26845 1 26849
= 112 246
imp 26851 89
imp 2589 26852
mp 2589 4359 4359
intro 26854
intro 26855
mp 26853 4359 26856
intro 26857
dne 26858
mp 2589 26850 26859
mp 25506 4359 4359
intro 26861
intro 26862
mp 26795 4359 26863
intro 26864
dne 26865
mp 25506 26860 26866
refl 246
law 26868
subst 26843 5 1 26867 26869
subst 26835 249 17 26842 26870
mp 26851 4359 4359
intro 26872
intro 26873
mp 26853 4359 26874
intro 26875
dne 26876
subst 8908 246 17 26871 26877
mp 8215 4359 26878
intro 26879
gen 26880
mp 26798 26834 26881
intro 26882
dne 26883
mp 37 4359 26884
intro 26885
gen 26886
mp 26767 26792 26887
intro 26888
dne 26889
intro 26890
intro 26891
gen 26892
gen 26893
intro 26894
gen 26895
mp 26745 26761 26896
mp 1783 26714 26897
intro 26898
imp 1706 1225
all 26900
imp 1753 26901
all 26902
imp 1691 1225
all 26904
ind 1753
spec 1216 0 4359
subst 1225 51 1 26753 26907
intro 26908
gen 26909
mp 26905 26906 26910
= 5 266
imp 26912 89
imp 553 26913
imp 26914 89
imp 26915 89
all 26916
imp 26917 89
imp 26739 26918
spec 1750 5 4359
spec 26919 1 26920
mp 1706 26921 4359
subst 9966 5 1741 4359 10003
= 356 261
imp 26924 89
all 26925
imp 26926 89
= 356 238
imp 26928 89
all 26929
imp 26930 89
= 356 246
imp 26932 89
all 26933
imp 26934 89
imp 1225 26935
imp 26931 26936
spec 1232 168 4359
spec 26937 1 26938
spec 1216 17 4359
mp 26927 26939 26940
imp 553 1225
spec 26942 1 4359
mp 1740 26943 4359
mp 1225 26941 26944
subst 1225 1741 5 26923 26945
intro 26946
mp 1742 4359 4359
intro 26948
intro 26949
mp 1744 4359 26950
intro 26951
dne 26952
mp 1742 26947 26953
intro 26954
mp 1740 4359 4359
intro 26956
intro 26957
mp 1744 4359 26958
intro 26959
dne 26960
mp 1740 26955 26961
intro 26962
mp 1745 26963 4359
mp 1221 4359 26964
intro 26965
gen 26966
mp 1747 26922 26967
intro 26968
dne 26969
intro 26970
gen 26971
intro 26972
gen 26973
mp 26903 26911 26974
mp 1754 26899 26975
intro 26976
imp 26767 89
= 112 249
imp 26979 89
imp 25506 26980
imp 26981 89
imp 26982 89
all 26983
imp 26984 89
= 127 20705
imp 26986 89
imp 20613 26987
imp 26988 89
imp 26989 89
all 26990
imp 26991 89
spec 26990 1 4359
= 525 441
imp 26994 89
all 26995
imp 26996 89
imp 26997 89
imp 439 26998
imp 26999 89
imp 15415 27000
imp 521 27001
all 27002
all 27003
imp 27004 15439
imp 27005 89
imp 27006 89
imp 15408 27007
imp 27008 89
imp 27009 89
all 27010
imp 27011 89
spec 25504 17 4359
= 432 15465
imp 27014 89
all 27015
imp 27016 89
+ 15470 430
= 240 27018
imp 27019 89
all 27020
imp 27021 89
imp 27022 89
imp 27017 27023
imp 27024 89
imp 1613 27025
imp 1710 27026
all 27027
all 27028
imp 27029 15378
imp 27030 89
imp 27031 89
imp 15463 27032
imp 27033 89
spec 27010 5 4359
+ 26558 1
= 27036 15508
imp 27037 89
all 27038
imp 27039 89
+ 15513 26557
= 525 27041
imp 27042 89
all 27043
imp 27044 89
imp 27045 89
imp 27040 27046
imp 27047 89
imp 15506 27048
imp 15493 27049
= 432 15525
imp 27051 89
all 27052
imp 27053 89
+ 15530 430
= 608 27055
imp 27056 89
all 27057
imp 27058 89
imp 27059 89
imp 27054 27060
imp 27061 89
imp 1471 27062
imp 5588 27063
all 27064
spec 27065 5 4359
spec 27050 1 27066
mp 3445 27067 15574
mp 1613 27068 4359
intro 27069
intro 27070
gen 27071
gen 27072
mp 27029 4359 27073
mp 15377 27074 4359
intro 27075
mp 27031 15489 27076
intro 27077
mp 27034 27035 27078
intro 27079
mp 27012 27013 27080
intro 27081
mp 25506 4359 27082
+ 1715 1
= 27084 15592
imp 27085 89
all 27086
imp 27087 89
+ 15597 1714
= 112 27089
imp 27090 89
all 27091
imp 27092 89
imp 27093 89
imp 27088 27094
imp 27095 89
spec 15646 249 15715
mp 15617 27097 4359
+ 528 1
= 27099 15619
imp 27100 89
all 27101
imp 27102 89
+ 15624 527
= 127 27104
imp 27105 89
all 27106
imp 27107 89
imp 27108 89
imp 27103 27109
imp 27110 89
imp 15736 27111
imp 5822 27112
imp 3445 27026
all 27114
spec 27115 127 4359
spec 27113 1 27116
mp 15721 27117 15755
mp 15377 27118 4359
mp 27096 27098 27119
mp 26979 27083 27120
intro 27121
mp 26982 26993 27122
intro 27123
mp 26992 4359 27124
intro 27125
gen 27126
mp 15379 15393 27127
intro 27128
dne 27129
intro 27130
mp 1696 4359 15772
intro 27132
dne 27133
mp 388 27131 27134
intro 27135
mp 1645 4359 4359
intro 27137
intro 27138
mp 1696 4359 27139
intro 27140
dne 27141
mp 1645 27136 27142
intro 27143
mp 1697 4359 4359
intro 27145
intro 27146
mp 1699 4359 27147
intro 27148
dne 27149
mp 1697 27144 27150
intro 27151
mp 1699 4359 15796
intro 27153
dne 27154
mp 424 27152 27155
intro 27156
mp 1700 27157 4359
mp 26985 4359 27158
intro 27159
gen 27160
mp 1702 4359 27161
intro 27162
dne 27163
mp 26978 4359 27164
intro 27165
gen 27166
mp 1705 4359 27167
intro 27168
dne 27169
intro 27170
gen 27171
gen 27172
mp 1751 26977 27173
intro 27174
mp 1681 4359 25350
intro 27176
dne 27177
mp 1046 25347 27178
intro 27179
mp 1200 4359 4359
intro 27181
intro 27182
mp 1681 4359 27183
intro 27184
dne 27185
mp 1200 27180 27186
intro 27187
mp 1682 4359 4359
intro 27189
intro 27190
mp 1684 4359 27191
intro 27192
dne 27193
mp 1682 27188 27194
intro 27195
mp 1684 4359 15796
intro 27197
dne 27198
mp 424 27196 27199
intro 27200
mp 1685 27201 4359
mp 24962 4359 27202
intro 27203
gen 27204
mp 1687 4359 27205
intro 27206
dne 27207
mp 24961 4359 27208
intro 27209
gen 27210
mp 1690 4359 27211
intro 27212
dne 27213
intro 27214
gen 27215
mp 1694 27175 27216
intro 27217
imp 1706 89
all 27219
imp 27220 89
imp 1678 27221
all 27222
imp 1691 89
all 27224
imp 27225 89
ind 1678
spec 27224 51 4359
mp 1212 27228 4359
intro 27229
mp 27226 27227 27230
imp 26739 89
all 27232
imp 27233 89
spec 27232 58 4359
* 241 112
s 27236
+ 27237 1
= 27238 3285
imp 27239 89
all 27240
imp 27241 89
+ 3290 27236
= 17 27243
imp 27244 89
all 27245
imp 27246 89
imp 27247 89
imp 27242 27248
imp 27249 89
imp 27250 89
imp 26717 27251
imp 27252 89
imp 27253 89
imp 424 27254
imp 27255 89
imp 27256 89
all 27257
imp 27258 89
imp 27259 89
all 27260
imp 27261 89
imp 1740 27262
spec 1674 5 4359
spec 27263 1 27264
mp 1638 27265 4359
mp 1672 27235 27266
intro 27267
mp 27234 4359 27268
intro 27269
gen 27270
mp 1677 4359 27271
intro 27272
dne 27273
intro 27274
gen 27275
mp 27223 27231 27276
mp 1679 27218 27277
intro 27278
* 241 127
s 27280
+ 27281 1
= 27282 3285
imp 27283 89
all 27284
imp 27285 89
+ 3290 27280
= 17 27287
imp 27288 89
all 27289
imp 27290 89
imp 27291 89
imp 27286 27292
imp 27293 89
imp 27294 89
imp 26717 27295
imp 27296 89
imp 27297 89
imp 424 27298
imp 27299 89
imp 27300 89
all 27301
imp 27302 89
imp 27303 89
all 27304
imp 27305 89
* 526 240
s 27307
+ 27308 1
= 27309 3694
imp 27310 89
all 27311
imp 27312 89
+ 3699 27307
= 17 27314
imp 27315 89
all 27316
imp 27317 89
imp 27318 89
imp 27313 27319
imp 27320 89
imp 27321 89
imp 26770 27322
imp 27323 89
imp 27324 89
imp 424 27325
imp 27326 89
imp 27327 89
all 27328
imp 27329 89
imp 27330 89
all 27331
imp 27332 89
imp 27321 17957
imp 27334 89
imp 27335 89
all 27336
imp 27337 89
imp 27338 89
all 27339
* 261 17
spec 17976 27341 17978
* 609 525
s 27343
+ 27344 1
= 27345 5609
imp 27346 89
all 27347
imp 27348 89
+ 5614 27343
= 17 27350
imp 27351 89
all 27352
imp 27353 89
imp 27354 89
imp 27349 27355
imp 27356 89
imp 27357 89
imp 26812 27358
imp 27359 89
imp 27360 89
imp 424 27361
imp 27362 89
imp 27363 89
all 27364
imp 27365 89
imp 27366 89
all 27367
imp 27368 89
* 846 608
s 27370
+ 27371 1
= 27372 3597
imp 27373 89
all 27374
imp 27375 89
+ 3602 27370
= 17 27377
imp 27378 89
all 27379
imp 27380 89
imp 27381 89
imp 27376 27382
imp 27383 89
imp 27384 89
imp 19350 27385
imp 27386 89
imp 27387 89
imp 424 27388
imp 27389 89
imp 27390 89
all 27391
imp 27392 89
imp 27393 89
all 27394
imp 27395 89
= 240 441
imp 27397 89
all 27398
imp 27399 89
imp 27400 89
imp 439 27401
imp 27402 89
imp 15386 27403
imp 5588 27404
all 27405
all 27406
= 112 27350
imp 27408 89
all 27409
imp 27410 89
imp 27411 89
imp 27349 27412
imp 27413 89
imp 27414 89
imp 27407 27415
imp 27416 89
imp 27417 89
imp 18040 27418
imp 27419 89
imp 27420 89
all 27421
imp 27422 89
spec 27394 5 4359
spec 27421 1 4359
= 432 18096
imp 27426 89
all 27427
imp 27428 89
+ 18101 430
= 525 27430
imp 27431 89
all 27432
imp 27433 89
imp 27434 89
imp 27429 27435
imp 27436 89
spec 18144 58 18149
mp 18114 27438 18158
= 27036 17053
imp 27440 89
all 27441
imp 27442 89
+ 17058 26557
= 608 27444
imp 27445 89
all 27446
imp 27447 89
imp 27448 89
imp 27443 27449
imp 27450 89
imp 18175 27451
imp 18163 27452
= 432 18191
imp 27454 89
all 27455
imp 27456 89
+ 18196 430
= 407 27458
imp 27459 89
all 27460
imp 27461 89
imp 27462 89
imp 27457 27463
imp 27464 89
imp 1566 27465
imp 959 27466
all 27467
spec 27468 5 4359
spec 27453 1 27469
mp 521 27470 4359
mp 16817 27471 18369
mp 27437 27439 27472
intro 27473
mp 521 27474 18387
mp 448 4359 27475
intro 27476
* 6 17
s 27478
+ 27479 1
= 27480 18396
imp 27481 89
all 27482
imp 27483 89
+ 18401 27478
= 240 27485
imp 27486 89
all 27487
imp 27488 89
imp 27489 89
imp 27484 27490
imp 27491 89
+ 1872 1
= 27493 18412
imp 27494 89
all 27495
imp 27496 89
+ 18417 1871
= 240 27498
imp 27499 89
all 27500
imp 27501 89
imp 27502 89
imp 27497 27503
imp 27504 89
subst 27505 525 1 18591 4359
subst 27492 608 5 18410 27506
mp 448 4359 27507
intro 27508
mp 18094 27477 27509
intro 27510
dne 27511
intro 27512
intro 27513
gen 27514
gen 27515
mp 26770 4359 27516
mp 27321 27517 4359
intro 27518
mp 27324 18092 27519
intro 27520
mp 27327 27425 27521
intro 27522
mp 27423 27424 27523
intro 27524
intro 27525
mp 27334 4359 18615
intro 27527
dne 27528
mp 17956 27526 27529
intro 27530
mp 27321 4359 4359
intro 27532
intro 27533
mp 27334 4359 27534
intro 27535
dne 27536
mp 27321 27531 27537
intro 27538
mp 27335 27539 4359
mp 27396 4359 27540
intro 27541
gen 27542
mp 27337 4359 27543
intro 27544
dne 27545
mp 27369 4359 27546
intro 27547
gen 27548
mp 27340 27342 27549
intro 27550
dne 27551
intro 27552
mp 1628 4359 18645
intro 27554
dne 27555
mp 1547 27553 27556
intro 27557
mp 1626 4359 4359
intro 27559
intro 27560
mp 1628 4359 27561
intro 27562
dne 27563
mp 1626 27558 27564
intro 27565
mp 1629 4359 4359
intro 27567
intro 27568
mp 1631 4359 27569
intro 27570
dne 27571
mp 1629 27566 27572
intro 27573
mp 1631 4359 15796
intro 27575
dne 27576
mp 424 27574 27577
intro 27578
mp 1632 27579 4359
mp 27333 4359 27580
intro 27581
gen 27582
mp 1634 4359 27583
intro 27584
dne 27585
mp 27306 4359 27586
intro 27587
gen 27588
mp 1637 4359 27589
intro 27590
dne 27591
intro 27592
gen 27593
gen 27594
mp 1675 27279 27595
intro 27596
= 7 17079
imp 27598 89
all 27599
imp 27600 89
+ 17084 5
= 407 27602
imp 27603 89
all 27604
imp 27605 89
imp 27606 89
imp 27601 27607
imp 27608 89
imp 27609 89
all 27610
imp 1598 89
all 27612
imp 27613 89
= 955 300
imp 27615 89
all 27616
imp 27617 89
imp 27618 89
imp 298 27619
imp 27620 89
imp 27621 89
all 27622
imp 27623 89
all 27624
spec 1300 525 4359
spec 27625 240 27626
spec 27614 5 27627
* 238 407
s 27629
= 7 27630
imp 27631 89
all 27632
imp 27633 89
* 1 27630
+ 27635 5
= 584 27636
imp 27637 89
all 27638
imp 27639 89
imp 27640 89
imp 27634 27641
imp 27642 89
* 238 525
s 27644
= 169 27645
imp 27646 89
all 27647
imp 27648 89
* 1 27645
+ 27650 17
= 608 27651
imp 27652 89
all 27653
imp 27654 89
imp 27655 89
imp 27649 27656
imp 27657 89
= 7 27645
imp 27659 89
all 27660
imp 27661 89
+ 27650 5
= 608 27663
imp 27664 89
all 27665
imp 27666 89
imp 27667 89
imp 27662 27668
imp 27669 89
imp 27670 104
imp 27658 27671
* 241 608
s 27673
= 169 27674
imp 27675 89
all 27676
imp 27677 89
* 1 27674
+ 27679 17
= 407 27680
imp 27681 89
all 27682
imp 27683 89
imp 27684 89
imp 27678 27685
imp 27686 89
= 7 27674
imp 27688 89
all 27689
imp 27690 89
+ 27679 5
= 407 27692
imp 27693 89
all 27694
imp 27695 89
imp 27696 89
imp 27691 27697
imp 27698 89
imp 27699 104
imp 27687 27700
all 27701
* 261 407
s 27703
= 169 27704
imp 27705 89
all 27706
imp 27707 89
* 1 27704
+ 27709 17
= 584 27710
imp 27711 89
all 27712
imp 27713 89
imp 27714 89
imp 27708 27715
imp 27716 89
= 7 27704
imp 27718 89
all 27719
imp 27720 89
+ 27709 5
= 584 27722
imp 27723 89
all 27724
imp 27725 89
imp 27726 89
imp 27721 27727
imp 27728 89
imp 27729 104
imp 27717 27730
all 27731
all 27732
= 955 329
imp 27734 89
all 27735
imp 27736 89
imp 27737 89
imp 327 27738
imp 27739 89
= 955 341
imp 27741 89
all 27742
imp 27743 89
imp 27744 89
imp 340 27745
imp 27746 89
imp 27747 104
imp 27740 27748
all 27749
all 27750
all 27751
spec 354 240 4359
spec 27752 127 27753
spec 27733 17 27754
spec 27702 1 27755
spec 27672 5 27756
imp 27643 27670
imp 2692 27758
imp 1551 18237
all 27760
spec 27761 17 4359
spec 27759 1 27762
mp 2871 27763 4359
mp 27609 27764 4359
mp 15506 27757 27765
mp 15688 27766 4359
subst 27643 1 5 27767 4359
mp 17092 4359 27768
intro 27769
gen 27770
mp 27611 27628 27771
intro 27772
dne 27773
intro 27774
intro 27775
intro 27776
gen 27777
gen 27778
gen 27779
gen 27780
gen 27781
gen 27782
gen 27783
mp 1623 27597 27784
intro 27785
imp 1328 1264
imp 1225 27787
all 27788
+ 240 17
+ 27790 1
= 27791 5
imp 27792 89
all 27793
imp 27794 89
imp 27795 89
imp 27789 27796
imp 27797 89
imp 27798 89
imp 1225 27799
imp 27800 89
imp 27801 89
all 27802
+ 1986 1
= 27804 5
imp 27805 89
all 27806
imp 27807 89
imp 27808 89
imp 1267 27809
imp 27810 89
imp 27811 89
imp 1225 27812
imp 27813 89
imp 27814 89
all 27815
imp 27816 89
spec 1277 113 4359
spec 27817 5 27818
imp 1598 307
imp 1710 27820
all 27821
all 27822
imp 27823 89
imp 1766 27824
imp 27825 89
imp 27826 89
all 27827
imp 27828 89
imp 27829 89
all 27830
imp 27831 89
imp 1566 1519
imp 1551 27833
all 27834
all 27835
imp 27836 89
all 27837
= 402 5
imp 27839 89
all 27840
imp 27841 89
imp 19460 1264
imp 1225 27843
all 27844
= 853 5
imp 27846 89
all 27847
imp 27848 89
imp 1598 1519
imp 1710 27850
all 27851
all 27852
imp 27853 89
all 27854
imp 27855 89
imp 27849 27856
imp 27845 27857
imp 1225 27858
imp 18236 1519
imp 1456 27860
all 27861
all 27862
imp 27863 89
all 27864
imp 27865 89
imp 25610 27866
imp 1267 27867
imp 1225 27868
all 27869
= 393 1464
imp 27871 89
all 27872
imp 27873 89
imp 27874 89
imp 1462 27875
imp 27876 89
imp 27877 1519
imp 1456 27878
all 27879
all 27880
imp 27881 89
all 27882
imp 27883 89
imp 15555 27884
imp 1267 27885
imp 1225 27886
all 27887
all 27888
spec 1532 127 4359
spec 27889 112 27890
spec 27870 17 27891
spec 27859 1 27892
mp 1225 27893 4359
mp 27789 27894 4359
= 402 27790
imp 27896 89
all 27897
imp 27898 89
= 853 1986
imp 27900 89
all 27901
imp 27902 89
imp 27808 27849
imp 27903 27904
= 5769 17
imp 27906 89
all 27907
imp 27908 89
imp 108 25610
imp 27909 27910
all 27911
spec 125 127 4359
spec 27912 5813 27913
spec 27905 1 27914
= 5813 5813
spec 27897 5 4359
refl 5813
law 27918
mp 27916 27917 27919
intro 27920
mp 27899 27915 27921
mp 27795 27922 4359
mp 27842 27895 27923
imp 18236 307
imp 521 27925
all 27926
all 27927
imp 27928 89
imp 16570 27929
imp 27930 89
imp 27931 89
all 27932
imp 27933 89
imp 27934 89
all 27935
imp 27936 89
= 239 27237
imp 27938 89
all 27939
imp 27940 89
* 1 27237
+ 27942 127
= 5 27943
imp 27944 89
all 27945
imp 27946 89
imp 27947 89
imp 27941 27948
imp 27949 89
= 127 16810
imp 27951 89
all 27952
imp 27953 89
imp 27954 89
imp 16808 27955
imp 27956 89
= 112 16810
imp 27958 89
all 27959
imp 27960 89
imp 27961 89
imp 16808 27962
imp 27963 89
imp 27957 27964
imp 1710 27965
all 27966
all 27967
imp 27968 89
imp 27950 27969
imp 27970 89
imp 27971 89
all 27972
imp 19460 1376
imp 1225 27974
all 27975
= 8 525
imp 27977 89
all 27978
imp 27979 89
imp 27980 1442
imp 1225 27981
all 27982
* 526 127
s 27984
= 169 27985
imp 27986 89
all 27987
imp 27988 89
* 1 27985
+ 27990 17
= 5 27991
imp 27992 89
all 27993
imp 27994 89
imp 27995 89
imp 27989 27996
imp 27997 89
= 240 1464
imp 27999 89
all 28000
imp 28001 89
imp 28002 89
imp 1462 28003
imp 28004 89
imp 28005 1478
imp 521 28006
all 28007
all 28008
imp 28009 89
imp 27998 28010
imp 28011 89
imp 28012 89
all 28013
imp 28014 89
imp 1260 28015
imp 27983 28016
imp 1438 28017
imp 1260 1332
imp 1225 28019
all 28020
= 5 15681
imp 28022 89
all 28023
imp 28024 89
imp 28025 89
imp 15680 28026
imp 28027 89
= 525 1559
imp 28029 89
all 28030
imp 28031 89
imp 28032 89
imp 1557 28033
imp 28034 89
= 112 1559
imp 28036 89
all 28037
imp 28038 89
imp 28039 89
imp 1557 28040
imp 28041 89
imp 28035 28042
imp 1456 28043
all 28044
all 28045
imp 28046 89
imp 28028 28047
imp 28048 89
imp 28049 89
all 28050
imp 28051 89
imp 1328 28052
imp 28021 28053
imp 1324 28054
all 28055
spec 1494 1 4359
spec 1493 5 28057
spec 28056 112 28058
spec 28018 17 28059
mp 1221 28060 4359
mp 27976 28061 4359
= 27804 17
imp 28063 89
all 28064
imp 28065 89
= 113 1986
imp 28067 89
all 28068
imp 28069 89
= 128 19571
imp 28071 89
all 28072
imp 28073 89
+ 19571 1
= 28075 5
imp 28076 89
all 28077
imp 28078 89
imp 28079 1504
imp 28074 28080
= 402 17
imp 28082 89
all 28083
imp 28084 89
imp 108 27842
imp 28085 28086
all 28087
spec 125 17 4359
spec 28088 27790 28089
spec 28081 5 28090
+ 17 240
= 28092 27790
spec 28068 240 4359
spec 12008 240 12009
mp 28093 28094 28095
intro 28096
mp 28070 28091 28097
mp 28066 28098 4359
mp 117 28062 28099
= 3488 611
imp 28101 89
all 28102
imp 28103 89
+ 616 525
= 17 28105
imp 28106 89
all 28107
imp 28108 89
imp 28109 89
imp 28104 28110
imp 28111 89
imp 18259 307
imp 588 28113
all 28114
all 28115
imp 28116 89
imp 28112 28117
imp 28118 89
imp 28119 89
all 28120
imp 28121 89
imp 28122 89
all 28123
imp 28124 89
spec 28123 1 4359
imp 1598 27964
imp 1710 28127
all 28128
all 28129
imp 28130 89
imp 27950 28131
imp 28132 89
spec 27932 17 4359
mp 27950 4359 4359
= 240 18168
imp 28136 89
all 28137
imp 28138 89
imp 28139 89
imp 18167 28140
imp 28141 89
= 127 18168
imp 28143 89
all 28144
imp 28145 89
imp 28146 89
imp 18167 28147
imp 28148 89
imp 28142 28149
imp 15551 28150
= 240 1559
imp 28152 89
all 28153
imp 28154 89
imp 28155 89
imp 1557 28156
imp 28157 89
imp 28035 28158
imp 588 28159
all 28160
spec 28161 5 4359
spec 28151 1 28162
mp 1710 28163 4359
* 261 584
s 28165
= 7 28166
imp 28167 89
all 28168
imp 28169 89
* 1 28166
+ 28171 5
= 955 28172
imp 28173 89
all 28174
imp 28175 89
imp 28176 89
imp 28170 28177
imp 28178 89
imp 28179 28142
imp 15551 28180
imp 18259 28035
imp 588 28182
all 28183
spec 28184 5 4359
spec 28181 1 28185
mp 1710 28186 4359
mp 1598 28187 4359
mp 27957 28164 28188
intro 28189
intro 28190
gen 28191
gen 28192
mp 28130 28135 28193
intro 28194
mp 28133 28134 28195
intro 28196
mp 27934 28126 28197
intro 28198
intro 28199
mp 27968 4359 4359
intro 28201
intro 28202
mp 27970 4359 28203
intro 28204
dne 28205
mp 27968 28200 28206
intro 28207
intro 28135
intro 28209
mp 27970 4359 28210
intro 28211
dne 28212
mp 27950 28208 28213
intro 28214
mp 27971 28215 4359
mp 28125 4359 28216
intro 28217
gen 28218
mp 27973 28100 28219
intro 28220
dne 28221
mp 27937 4359 28222
intro 28223
gen 28224
mp 27838 27924 28225
intro 28226
dne 28227
intro 28228
mp 27795 4359 4359
intro 28230
intro 28231
mp 27797 4359 28232
intro 28233
dne 28234
mp 27795 28229 28235
intro 28236
mp 27789 4359 4359
intro 28238
intro 28239
mp 27797 4359 28240
intro 28241
dne 28242
mp 27789 28237 28243
intro 28244
mp 27798 4359 4359
intro 28246
intro 28247
mp 27800 4359 28248
intro 28249
dne 28250
mp 27798 28245 28251
intro 28252
mp 1225 4359 4359
intro 28254
intro 28255
mp 27800 4359 28256
intro 28257
dne 28258
mp 1225 28253 28259
intro 28260
mp 27801 28261 4359
mp 27832 4359 28262
intro 28263
gen 28264
mp 27803 27819 28265
intro 28266
dne 28267
gen 28268
gen 28269
gen 28270
gen 28271
mp 1583 27786 28272
intro 28273
= 169 127
imp 28275 89
all 28276
imp 28277 89
imp 1566 27964
imp 28278 28279
all 28280
all 28281
imp 28282 89
all 28283
imp 28284 89
imp 1260 28285
all 28286
spec 28286 5 4359
spec 92 5 4359
mp 20326 28288 28289
intro 28290
= 169 238
imp 28292 89
all 28293
imp 28294 89
imp 28295 28279
all 28296
all 28297
imp 28298 89
all 28299
imp 28300 89
imp 1383 28301
imp 28286 28302
all 28303
imp 1197 1520
all 28305
all 28306
imp 28307 89
all 28308
imp 28309 89
imp 24589 28310
ind 28286
= 0 300
imp 28313 89
all 28314
imp 28315 89
imp 28316 89
imp 298 28317
imp 28318 89
imp 16817 28319
imp 1197 28320
all 28321
all 28322
spec 28308 0 4359
mp 28323 28324 24607
intro 28325
intro 28326
mp 28311 28312 28327
mp 1260 4359 4359
= 169 241
imp 28330 89
all 28331
imp 28332 89
imp 1598 1478
imp 28333 28334
all 28335
all 28336
imp 28337 89
all 28338
imp 28339 89
imp 18175 89
all 28341
imp 1566 89
all 28343
imp 28344 89
= 584 300
imp 28346 89
all 28347
imp 28348 89
imp 28349 89
imp 298 28350
imp 28351 89
imp 28352 89
all 28353
imp 28354 89
all 28355
spec 1300 240 4359
spec 28356 127 28357
spec 28345 5 28358
imp 18236 28042
imp 1642 28360
all 28361
all 28362
imp 28363 89
all 28364
imp 28365 89
= 5 17130
imp 28367 89
all 28368
imp 28369 89
imp 28370 89
imp 17128 28371
imp 28372 89
imp 28158 28042
imp 1551 28374
all 28375
all 28376
imp 28377 89
imp 28373 28378
imp 28379 89
imp 28380 89
all 28381
= 59 525
imp 28383 89
all 28384
imp 28385 89
imp 19460 28386
imp 1225 28387
all 28388
= 5 17197
imp 28390 89
all 28391
imp 28392 89
imp 28393 89
imp 17195 28394
imp 28395 89
= 525 1591
imp 28397 89
all 28398
imp 28399 89
imp 28400 89
imp 1589 28401
imp 28402 89
= 112 1591
imp 28404 89
all 28405
imp 28406 89
imp 28407 89
imp 1589 28408
imp 28409 89
imp 28403 28410
imp 1710 28411
all 28412
all 28413
imp 28414 89
imp 28396 28415
imp 28416 89
imp 28417 89
all 28418
imp 28419 89
imp 19460 28420
imp 28389 28421
imp 4190 28422
= 356 525
imp 28424 89
all 28425
imp 28426 89
= 59 608
imp 28428 89
all 28429
imp 28430 89
imp 1260 28431
imp 1225 28432
all 28433
= 5 17085
imp 28435 89
all 28436
imp 28437 89
imp 28438 89
imp 17083 28439
imp 28440 89
= 608 18229
imp 28442 89
all 28443
imp 28444 89
imp 28445 89
imp 18227 28446
imp 28447 89
= 112 18229
imp 28449 89
all 28450
imp 28451 89
imp 28452 89
imp 18227 28453
imp 28454 89
imp 28448 28455
imp 1456 28456
all 28457
all 28458
imp 28459 89
imp 28441 28460
imp 28461 89
imp 28462 89
all 28463
imp 28464 89
imp 27980 28465
imp 28434 28466
imp 28427 28467
all 28468
= 407 1464
imp 28470 89
all 28471
imp 28472 89
imp 28473 89
imp 1462 28474
imp 28475 89
imp 28476 1478
imp 1456 28477
all 28478
all 28479
imp 28480 89
imp 1452 28481
imp 28482 89
imp 28483 89
all 28484
imp 28485 89
imp 1260 28486
imp 1445 28487
imp 1438 28488
all 28489
all 28490
spec 1494 5 4359
spec 28491 112 28492
spec 28469 17 28493
spec 28423 1 28494
mp 1324 28495 4359
= 8 608
imp 28497 89
all 28498
imp 28499 89
imp 28500 28386
imp 1225 28501
spec 28502 1 4359
mp 1225 28503 4359
imp 27842 108
imp 18928 28505
spec 125 1 4359
spec 124 112 28507
spec 28506 240 28508
mp 1328 28509 4359
mp 3890 28510 4359
mp 27980 28504 28511
intro 28512
intro 28513
gen 28514
mp 1335 28496 28515
= 5769 127
imp 28517 89
all 28518
imp 28519 89
imp 15555 108
imp 7492 28521
spec 124 525 28507
spec 28522 112 28523
imp 17347 17481
= 8 584
imp 28526 89
all 28527
imp 28528 89
imp 1598 28529
all 28530
= 8 955
imp 28532 89
all 28533
imp 28534 89
imp 27621 28535
all 28536
all 28537
spec 1499 525 4359
spec 28538 240 28539
spec 28531 17 28540
spec 28525 1 28541
mp 18175 28542 4359
mp 28500 28524 28543
mp 28520 28544 4359
mp 1328 28516 28545
imp 18259 28410
imp 3445 28547
all 28548
all 28549
imp 28550 89
all 28551
imp 28552 89
spec 28551 1 4359
= 5 240
imp 28555 89
= 372 608
imp 28557 89
all 28558
imp 28559 89
= 525 27722
imp 28561 89
all 28562
imp 28563 89
imp 28564 89
imp 27721 28565
imp 28566 89
= 127 27722
imp 28568 89
all 28569
imp 28570 89
imp 28571 89
imp 27721 28572
imp 28573 89
imp 28567 28574
imp 28560 28575
= 240 18229
imp 28577 89
all 28578
imp 28579 89
imp 28580 89
imp 18227 28581
imp 28582 89
imp 28448 28583
imp 521 28584
all 28585
spec 28586 5 4359
spec 28576 1 28587
mp 1551 28588 4359
* 261 955
s 28590
= 7 28591
imp 28592 89
all 28593
imp 28594 89
* 1 28591
+ 28596 5
= 393 28597
imp 28598 89
all 28599
imp 28600 89
imp 28601 89
imp 28595 28602
imp 28603 89
imp 28604 28567
imp 28560 28605
imp 18283 28448
imp 521 28607
all 28608
spec 28609 5 4359
spec 28606 1 28610
mp 1551 28611 4359
mp 18236 28612 4359
mp 28158 28589 28613
intro 28614
spec 18375 240 18376
spec 18382 240 18383
mp 1642 28617 4359
mp 16437 28616 28618
mp 28556 28619 4359
mp 1551 28615 28620
mp 28042 4359 28621
intro 28622
* 6 407
s 28624
= 169 28625
imp 28626 89
all 28627
imp 28628 89
* 1 28625
+ 28630 17
= 127 28631
imp 28632 89
all 28633
imp 28634 89
imp 28635 89
imp 28629 28636
imp 28637 89
subst 9966 5 240 4359 10003
* 526 584
s 28640
= 7 28641
imp 28642 89
all 28643
imp 28644 89
* 1 28641
+ 28646 5
= 955 28647
imp 28648 89
all 28649
imp 28650 89
imp 28651 89
imp 28645 28652
imp 28653 89
* 609 407
s 28655
= 7 28656
imp 28657 89
all 28658
imp 28659 89
* 1 28656
+ 28661 5
= 127 28662
imp 28663 89
all 28664
imp 28665 89
imp 28666 89
imp 28660 28667
imp 28668 89
= 239 28641
imp 28670 89
all 28671
imp 28672 89
+ 28646 127
= 955 28674
imp 28675 89
all 28676
imp 28677 89
imp 28678 89
imp 28673 28679
imp 28680 89
* 609 955
s 28682
= 453 28683
imp 28684 89
all 28685
imp 28686 89
* 1 28683
+ 28688 240
= 393 28689
imp 28690 89
all 28691
imp 28692 89
imp 28693 89
imp 28687 28694
imp 28695 89
= 7 28683
imp 28697 89
all 28698
imp 28699 89
+ 28688 5
= 393 28701
imp 28702 89
all 28703
imp 28704 89
imp 28705 89
imp 28700 28706
imp 28707 89
imp 28708 8908
imp 28696 28709
* 846 393
s 28711
= 169 28712
imp 28713 89
all 28714
imp 28715 89
* 1 28712
+ 28717 17
= 902 28718
imp 28719 89
all 28720
imp 28721 89
imp 28722 89
imp 28716 28723
imp 28724 89
= 7 28712
imp 28726 89
all 28727
imp 28728 89
+ 28717 5
= 902 28730
imp 28731 89
all 28732
imp 28733 89
imp 28734 89
imp 28729 28735
imp 28736 89
imp 28737 104
imp 28725 28738
all 28739
* 261 902
s 28741
= 169 28742
imp 28743 89
all 28744
imp 28745 89
* 1 28742
+ 28747 17
= 483 28748
imp 28749 89
all 28750
imp 28751 89
imp 28752 89
imp 28746 28753
imp 28754 89
= 7 28742
imp 28756 89
all 28757
imp 28758 89
+ 28747 5
= 483 28760
imp 28761 89
all 28762
imp 28763 89
imp 28764 89
imp 28759 28765
imp 28766 89
imp 28767 104
imp 28755 28768
all 28769
all 28770
= 409 329
imp 28772 89
all 28773
imp 28774 89
imp 28775 89
imp 327 28776
imp 28777 89
= 409 341
imp 28779 89
all 28780
imp 28781 89
imp 28782 89
imp 340 28783
imp 28784 89
imp 28785 104
imp 28778 28786
all 28787
all 28788
all 28789
spec 354 584 4359
spec 28790 407 28791
spec 28771 240 28792
spec 28740 112 28793
spec 28710 1 28794
mp 28681 28795 4359
mp 28654 28796 4359
subst 28669 112 1 28797 4359
intro 28798
* 6 955
s 28800
= 169 28801
imp 28802 89
all 28803
imp 28804 89
* 1 28801
+ 28806 17
= 393 28807
imp 28808 89
all 28809
imp 28810 89
imp 28811 89
imp 28805 28812
imp 28813 89
subst 26447 240 5 28639 26494
subst 28814 5 240 28815 4359
mp 28654 28799 28816
subst 28638 240 5 28639 28817
mp 28042 4359 28818
intro 28819
mp 28556 28623 28820
intro 28821
dne 28822
intro 28823
intro 28824
gen 28825
gen 28826
mp 28363 28554 28827
intro 28828
intro 28829
mp 28377 4359 4359
intro 28831
intro 28832
mp 28379 4359 28833
intro 28834
dne 28835
mp 28377 28830 28836
intro 28837
mp 28373 4359 4359
intro 28839
intro 28840
mp 28379 4359 28841
intro 28842
dne 28843
mp 28373 28838 28844
intro 28845
mp 28380 28846 4359
mp 28553 4359 28847
intro 28848
gen 28849
mp 28382 28546 28850
intro 28851
dne 28852
mp 28366 4359 28853
intro 28854
gen 28855
mp 28342 28359 28856
intro 28857
dne 28858
mp 28340 4359 28859
intro 28860
gen 28861
mp 28284 28329 28862
intro 28863
dne 28864
intro 28865
= 25 168
imp 28867 89
all 28868
imp 28869 89
imp 186 108
imp 28870 28871
spec 124 193 28507
spec 28872 17 28873
spec 102 1 4359
mp 102 28874 28875
mp 1383 28876 4359
mp 1260 28866 28877
intro 28878
intro 28879
gen 28880
mp 28304 28328 28881
mp 28287 28291 28882
intro 28883
intro 28884
intro 28885
gen 28886
gen 28887
gen 28888
gen 28889
mp 1533 28274 28890
intro 28891
mp 304 4359 4359
intro 28893
intro 28894
mp 306 4359 28895
intro 28896
dne 28897
+ 5 299
= 28899 127
spec 18926 299 4359
* 5 323
+ 17 28902
= 28903 1
subst 5722 127 300 4359 7239
spec 11940 299 11941
subst 28904 300 127 28905 28906
mp 28900 28901 28907
intro 28908
mp 18928 4359 28909
intro 28910
gen 28911
mp 303 28898 28912
intro 28913
dne 28914
intro 28915
gen 28916
gen 28917
gen 28918
gen 28919
mp 1500 28892 28920
intro 28921
* 6 240
s 28923
* 28924 1
* 17124 17
s 28926
= 28925 28927
imp 28928 89
all 28929
imp 28930 89
imp 20111 28931
all 28932
imp 28933 89
all 28934
imp 204 1332
imp 1225 28936
all 28937
* 6 525
s 28939
* 28940 1
* 17038 17
s 28942
= 28941 28943
imp 28944 89
all 28945
imp 28946 89
imp 1383 28947
all 28948
imp 28949 89
all 28950
imp 28951 89
imp 28938 28952
imp 1324 28953
spec 1400 17 4359
spec 28954 5 28955
mp 1438 28956 4359
mp 1445 28957 4359
= 5 17292
imp 28959 89
all 28960
imp 28961 89
imp 28962 89
imp 17291 28963
imp 28964 89
imp 1566 28042
imp 1551 28966
all 28967
all 28968
imp 28969 89
imp 28965 28970
imp 28971 89
imp 28972 89
all 28973
imp 28974 89
* 323 5
s 28976
* 322 240
+ 28978 17
* 28977 28979
+ 240 28980
= 28981 329
imp 28982 89
all 28983
imp 28984 89
imp 28985 89
imp 327 28986
imp 28987 89
* 17191 112
s 28989
* 17190 608
+ 28991 127
* 28990 28992
+ 608 28993
= 28994 1464
imp 28995 89
all 28996
imp 28997 89
imp 28998 89
imp 1462 28999
imp 29000 89
imp 1471 29001
imp 1456 29002
all 29003
all 29004
imp 29005 89
imp 28988 29006
imp 29007 89
s 308
* 293 127
+ 29010 5
* 29009 29011
+ 127 29012
spec 28973 29013 4359
= 25 322
imp 29015 89
all 29016
imp 29017 89
imp 121 18381
spec 175 5 4359
spec 29019 293 29020
= 128 322
imp 29022 89
all 29023
imp 29024 89
imp 27842 121
imp 16404 29026
= 128 17
imp 29028 89
all 29029
imp 29030 89
imp 108 1504
imp 29031 29032
all 29033
spec 125 5 4359
spec 29034 112 29035
spec 29027 293 29036
mp 18895 29037 4359
+ 17000 1
= 29039 322
imp 29040 89
all 29041
imp 29042 89
= 128 17000
imp 29044 89
all 29045
imp 29046 89
* 51 240
= 402 29048
imp 29049 89
all 29050
imp 29051 89
+ 29048 1
= 29053 5
imp 29054 89
all 29055
imp 29056 89
imp 29057 27842
imp 29052 29058
= 853 17
imp 29060 89
all 29061
imp 29062 89
imp 108 27849
imp 29063 29064
all 29065
spec 125 112 4359
spec 29066 16977 29067
spec 29059 293 29068
= 112 16977
imp 8908 27842
spec 110 112 4359
spec 29071 16977 29072
= 1 17000
spec 56 112 4359
refl 16977
law 29076
subst 29074 16977 112 29075 29077
mp 29070 29073 29078
mp 29047 29069 29079
= 29053 246
imp 29081 89
all 29082
imp 29083 89
imp 27842 29084
imp 26931 29085
= 356 241
imp 29087 89
all 29088
imp 29089 89
+ 15449 1
= 29091 1714
imp 29092 89
all 29093
imp 29094 89
imp 108 29095
imp 29090 29096
all 29097
= 29091 148
imp 29099 89
all 29100
imp 29101 89
imp 108 29102
imp 1438 29103
all 29104
all 29105
spec 157 51 4359
spec 29106 168 29107
spec 29098 112 29108
spec 29086 112 29109
mp 26927 29110 26940
spec 92 112 4359
mp 19944 29111 29112
mp 29043 29080 29113
mp 29025 29038 29114
mp 29018 29021 29115
mp 327 4359 29116
* 1 29011
+ 29118 127
* 29119 294
+ 29120 5
= 29013 29121
spec 28983 29119 4359
s 1415
* 29124 28979
+ 240 29125
* 1 28979
+ 29127 240
* 29128 323
+ 29129 17
= 29126 29130
* 17124 1
s 29132
* 17123 525
+ 29134 5
* 29133 29135
+ 525 29136
* 1 29135
+ 29138 525
* 29139 17124
+ 29140 5
= 29137 29141
all 29142
* 17191 1
s 29144
* 17190 17
+ 29146 5
* 29145 29147
+ 17 29148
* 1 29147
+ 29150 17
* 29151 17191
+ 29152 5
= 29149 29153
all 29154
all 29155
spec 1413 293 4359
spec 29156 127 29157
spec 29143 5 29158
spec 29131 1 29159
mp 29122 29123 29160
intro 29161
mp 28985 29117 29162
intro 29163
mp 28988 4359 29164
* 1458 1
= 29166 28993
imp 29167 89
all 29168
imp 29169 89
* 17079 1
= 29171 5
imp 29172 89
all 29173
imp 29174 89
= 17543 17085
imp 29176 89
all 29177
imp 29178 89
imp 29179 89
imp 17083 29180
imp 29181 89
imp 29175 29182
imp 17092 29183
+ 29134 112
* 28927 29185
= 169 27630
imp 29187 89
all 29188
imp 29189 89
+ 27635 17
= 584 29191
imp 29192 89
all 29193
imp 29194 89
imp 29195 89
imp 29190 29196
imp 29197 89
* 27630 1
= 29199 5
imp 29200 89
all 29201
imp 29202 89
+ 584 5
= 29204 29191
imp 29205 89
all 29206
imp 29207 89
imp 29208 89
imp 29190 29209
imp 29210 89
imp 29203 29211
imp 29198 29212
all 29213
= 169 28166
imp 29215 89
all 29216
imp 29217 89
+ 28171 17
= 955 29219
imp 29220 89
all 29221
imp 29222 89
imp 29223 89
imp 29218 29224
imp 29225 89
* 28166 1
= 29227 5
imp 29228 89
all 29229
imp 29230 89
+ 955 5
= 29232 29219
imp 29233 89
all 29234
imp 29235 89
imp 29236 89
imp 29218 29237
imp 29238 89
imp 29231 29239
imp 29226 29240
all 29241
all 29242
= 393 329
imp 29244 89
all 29245
imp 29246 89
imp 29247 89
imp 327 29248
imp 29249 89
+ 393 5
= 29251 329
imp 29252 89
all 29253
imp 29254 89
imp 29255 89
imp 327 29256
imp 29257 89
imp 1419 29258
imp 29250 29259
all 29260
all 29261
all 29262
spec 1433 525 4359
spec 29263 240 29264
spec 29243 5 29265
spec 29214 1 29266
spec 29184 29186 29267
mp 1471 29268 4359
= 29166 28990
imp 29270 89
all 29271
imp 29272 89
* 526 608
s 29274
* 29275 127
s 29276
= 29171 29277
imp 29278 89
all 29279
imp 29280 89
* 29277 5
= 29171 29282
imp 29283 89
all 29284
imp 29285 89
imp 29281 29286
= 29199 17
imp 29288 89
all 29289
imp 29290 89
= 29199 69
imp 29292 89
all 29293
imp 29294 89
imp 29291 29295
all 29296
spec 1245 28924 4359
spec 29297 28927 29298
spec 29287 29185 29299
* 6 608
s 29301
* 29302 1
= 29303 29277
imp 29304 89
all 29305
imp 29306 89
imp 3075 29307
spec 29308 5 4359
mp 1456 29309 4359
mp 29273 29300 29310
mp 29170 29269 29311
intro 29312
intro 29313
gen 29314
gen 29315
mp 29005 29165 29316
intro 29317
mp 29008 29014 29318
intro 29319
mp 28975 4359 29320
intro 29321
gen 29322
mp 28935 28958 29323
intro 29324
dne 29325
intro 29326
intro 29327
intro 29328
gen 29329
gen 29330
gen 29331
gen 29332
mp 1495 28922 29333
intro 29334
mp 327 4359 4359
intro 29336
intro 29337
mp 335 4359 29338
intro 29339
dne 29340
mp 327 4359 29341
mp 333 4359 4359
intro 29343
intro 29344
mp 335 4359 29345
intro 29346
dne 29347
+ 525 17
= 29349 17292
imp 29350 89
all 29351
imp 29352 89
= 29132 17
imp 29354 89
all 29355
+ 17196 127
= 2634 29357
imp 29358 89
all 29359
imp 29360 89
* 8 17124
+ 29362 112
= 29349 29363
spec 29359 8 4359
* 18 17191
+ 29366 127
= 8848 29367
* 5 17124
+ 29369 112
subst 11793 525 29370 4359 11795
* 17 17191
+ 29372 127
+ 29373 1
= 29374 29367
* 17191 5
= 1 29376
refl 29132
law 29378
subst 29377 29132 17 4359 29379
subst 8951 17 29132 29380 9581
+ 29373 29376
= 29382 1
* 1 13986
+ 2372 112
+ 22339 29385
+ 5 29386
+ 14335 29387
+ 29384 29388
+ 1 29389
= 1 29367
= 29367 1
+ 22339 2372
+ 5 29393
+ 14335 29394
+ 29384 29395
+ 1 29396
+ 29397 112
+ 22359 15255
+ 17 29399
+ 2199 29400
+ 23583 29401
+ 5 29402
+ 29403 127
= 29404 1
+ 29396 112
+ 1 29406
+ 29402 127
+ 5 29408
= 29409 8
= 29408 1
+ 29395 112
+ 29384 29412
+ 29401 127
+ 23583 29414
+ 23583 1
= 29415 29416
= 29414 1
+ 29394 112
+ 14335 29419
+ 29400 127
+ 2199 29421
+ 2199 1
= 29422 29423
= 29421 1
+ 29393 112
+ 5 29426
+ 29399 127
+ 17 29428
= 29429 25
+ 29399 1
+ 15255 1
+ 22359 29432
= 29431 29433
+ 22493 5
+ 29435 1
+ 22493 8
= 29436 29437
all 29438
spec 23 22339 4359
spec 29439 2372 29440
spec 29434 112 29441
refl 29427
law 29443
subst 29430 29426 29386 29442 29444
+ 29400 1
+ 17 29431
= 29446 29447
+ 112 8
= 159 29449
all 29450
spec 23 5 4359
spec 29451 29393 29452
spec 29448 112 29453
subst 29425 29427 29387 29445 29454
refl 29420
law 29456
subst 29424 29419 29387 29455 29457
+ 29401 1
+ 2199 29446
= 29459 29460
+ 23019 5
+ 29462 1
+ 23019 8
= 29463 29464
all 29465
spec 23 14335 4359
spec 29466 29394 29467
spec 29461 112 29468
subst 29418 29420 29388 29458 29469
refl 29413
law 29471
subst 29417 29412 29388 29470 29472
+ 29402 1
+ 23583 29459
= 29474 29475
+ 23589 5
+ 29477 1
+ 23589 8
= 29478 29479
all 29480
spec 23 29384 4359
spec 29481 29395 29482
spec 29476 112 29483
subst 29411 29413 29389 29473 29484
refl 29407
law 29486
subst 29410 29406 29389 29485 29487
+ 29403 1
+ 5 29474
= 29489 29490
spec 23 1 4359
spec 22 29396 29492
spec 29491 112 29493
subst 29405 29407 29390 29488 29494
= 29367 11866
= 29366 1
+ 13986 240
+ 51 29498
* 13 29499
+ 22332 525
+ 51 29501
* 11903 29502
= 29503 1
+ 29384 14335
+ 1 29505
+ 29506 29394
+ 23583 2199
+ 5 29508
+ 29509 29400
= 29510 1
+ 29505 29394
+ 1 29512
+ 29508 29400
+ 5 29514
= 29515 8
+ 29508 1
+ 23583 29423
= 29517 29518
spec 29481 14335 29482
spec 29519 29394 29520
refl 29513
law 29522
subst 29516 29512 29396 29521 29523
+ 29509 1
+ 5 29517
= 29525 29526
spec 22 29505 29492
spec 29527 29394 29528
subst 29511 29513 29397 29524 29529
* 1 29499
* 5 29499
+ 29531 29532
* 5 29502
* 17 29502
+ 29534 29535
= 29536 1
+ 29506 29532
+ 29509 29535
= 29539 29525
= 29535 1
* 5 29498
+ 20584 29542
* 17 51
* 17 29501
+ 29544 29545
= 29546 1
+ 5 29542
+ 17 29545
= 29549 25
+ 22332 1
* 17 29551
+ 22359 70
= 29552 29553
spec 23531 13986 23532
spec 29554 240 29555
refl 29548
law 29557
subst 29550 29542 29393 29556 29558
+ 1 29545
= 29546 29560
spec 53 5 4359
refl 29543
law 29563
subst 29561 20584 5 29562 29564
subst 29547 29548 29394 29559 29565
* 17 356
+ 29544 70
= 29567 29568
spec 23531 51 23532
spec 29569 29498 29570
subst 29541 29543 29394 29566 29571
refl 29538
law 29573
subst 29540 29532 29394 29572 29574
+ 1 29535
= 29536 29576
= 29534 1
* 1 29498
+ 52 29579
* 5 29501
+ 20584 29581
= 29582 1
+ 1 29579
+ 5 29581
= 29585 8
* 5 29551
+ 23583 59
= 29587 29588
spec 74 1 4359
spec 73 13986 29590
spec 29589 240 29591
refl 29584
law 29593
subst 29586 29579 29505 29592 29594
+ 1 29581
= 29582 29596
refl 29580
law 29598
subst 29597 52 1 20587 29599
subst 29583 29584 29506 29595 29600
* 5 356
+ 20584 59
= 29602 29603
spec 73 51 29590
spec 29604 29498 29605
subst 29578 29580 29506 29601 29606
refl 29533
law 29608
subst 29577 29531 29506 29607 29609
subst 29537 29538 29507 29575 29610
* 11903 1
+ 59 70
= 29612 29613
spec 80 1 4359
spec 79 5 29615
spec 29614 29499 29616
subst 29504 29533 29507 29611 29617
subst 29504 29507 29397 29530 29618
* 13 17124
* 11903 17191
= 29621 29612
= 17191 1
+ 29498 51
+ 29501 51
= 29625 1
+ 13986 21284
+ 22332 356
+ 51 29551
= 29628 29629
+ 22361 8
+ 22361 1
+ 5 29632
= 29631 29633
all 29634
spec 34 13986 4359
spec 29635 51 29636
spec 29630 240 29637
+ 13986 21313
+ 22332 5768
= 29640 29551
refl 29639
law 29642
subst 29641 21313 21284 21316 29643
+ 29501 1
+ 22332 853
= 29645 29646
+ 22361 5
+ 29648 1
= 29649 29631
all 29650
spec 23 13986 4359
spec 29651 240 29652
spec 29647 51 29653
subst 29626 29639 29627 29644 29654
subst 29626 29627 29499 29638 29655
s 29498
= 1 29625
+ 29498 0
s 29659
+ 29501 0
s 29661
= 29662 193
add0 29498
law 29664
refl 29660
law 29666
subst 29663 29659 29498 29665 29667
addS 29498 0
law 29669
subst 29626 29660 29657 29668 29670
refl 29624
law 29672
subst 29658 29624 29657 29671 29673
= 17191 193
= 17190 1
+ 51 127
* 29677 240
* 21284 525
= 29679 1
+ 240 13986
spec 21314 13986 21315
+ 29048 13986
* 51 525
+ 29684 22332
+ 1 22332
= 29685 29686
spec 56 240 4359
refl 29683
law 29689
subst 29687 29048 240 29688 29690
= 23538 23540
spec 21580 127 21581
spec 29692 240 29693
subst 29680 29683 29681 29691 29694
subst 29680 29681 29498 29682 29695
= 17190 15188
= 241 1
+ 127 51
spec 23989 51 23990
= 1 21313
= 21313 1
s 20420
= 21320 193
add0 127
law 29705
refl 29703
law 29707
subst 29704 20420 127 29706 29708
addS 127 0
law 29710
subst 29702 29703 238 29709 29711
refl 29699
law 29713
subst 29701 29699 238 29712 29714
subst 29698 29699 29677 29700 29715
refl 17123
law 29717
subst 29697 238 29677 29716 29718
subst 29676 29678 29498 29696 29719
refl 17124
law 29721
subst 29675 17123 29498 29720 29722
subst 29623 29657 29624 29674 29723
subst 29623 29624 29499 29656 29724
refl 29620
law 29726
subst 29622 17124 29499 29725 29727
= 29366 17196
refl 29362
law 29730
subst 29729 8 13 11942 29731
subst 29497 29620 29500 29728 29732
subst 29497 29500 29397 29619 29733
refl 29363
law 29735
subst 29496 29362 29397 29734 29736
subst 29392 29398 29390 29495 29737
subst 29391 29363 29390 29738 29736
+ 29387 29506
+ 15255 127
+ 22359 29741
+ 17 29742
+ 29743 29509
= 29744 1
+ 14335 29386
+ 29384 29746
+ 1 29747
+ 5 29748
+ 2199 29742
+ 23583 29750
+ 5 29751
+ 17 29752
= 29753 1
+ 5 29747
+ 1 29755
+ 17 29751
+ 5 29757
= 29758 8
= 29757 1
+ 5 29746
+ 29384 29761
+ 17 29750
+ 23583 29763
= 29764 29416
+ 17 29423
+ 2199 25
= 29766 29767
+ 5 113
= 29449 29769
all 29770
spec 34 5 4359
spec 29771 14335 29772
spec 29768 29386 29773
refl 29762
law 29775
subst 29765 29761 29388 29774 29776
+ 17 29416
+ 23583 25
= 29778 29779
spec 29771 29384 29772
spec 29780 29746 29781
subst 29760 29762 29389 29777 29782
refl 29756
law 29784
subst 29759 29755 29389 29783 29785
spec 29771 1 29772
spec 32 29747 29787
subst 29754 29756 29390 29786 29788
+ 29386 29506
+ 5 29790
+ 29742 29509
+ 17 29792
= 29793 25
= 29792 1
+ 14335 29385
+ 29384 29796
+ 1 29797
+ 22339 29798
+ 2199 29741
+ 23583 29800
+ 5 29801
+ 22359 29802
= 29803 1
+ 22339 29797
+ 1 29805
+ 22359 29801
+ 5 29807
= 29808 8
= 29807 1
+ 22339 29796
+ 29384 29811
+ 22359 29800
+ 23583 29813
= 29814 29416
+ 22359 29423
+ 22359 1
+ 2199 29817
= 29816 29818
+ 22493 1
+ 5 29820
= 29437 29821
all 29822
spec 34 22339 4359
spec 29823 14335 29824
spec 29819 29385 29825
refl 29812
law 29827
subst 29815 29811 29746 29826 29828
+ 22359 29416
+ 23583 29817
= 29830 29831
spec 29823 29384 29824
spec 29832 29796 29833
subst 29810 29812 29747 29829 29834
refl 29806
law 29836
subst 29809 29805 29747 29835 29837
+ 22359 8
+ 5 29817
= 29839 29840
spec 29823 1 29824
spec 29841 29797 29842
subst 29804 29806 29748 29838 29843
+ 29385 29506
+ 22339 29845
+ 29741 29509
+ 22359 29847
= 29848 29817
= 29847 1
+ 14335 112
+ 29384 29851
+ 1 29852
+ 2372 29853
+ 2199 127
+ 23583 29855
+ 5 29856
+ 15255 29857
= 29858 1
+ 2372 29852
+ 1 29860
+ 15255 29856
+ 5 29862
= 29863 8
= 29862 1
+ 2372 29851
+ 29384 29866
+ 15255 29855
+ 23583 29868
= 29869 29416
+ 15255 29423
+ 2199 29432
= 29871 29872
+ 15016 8
+ 5 21623
= 29874 29875
all 29876
spec 34 2372 4359
spec 29877 14335 29878
spec 29873 112 29879
refl 29867
law 29881
subst 29870 29866 29796 29880 29882
+ 15255 29416
+ 23583 29432
= 29884 29885
spec 29877 29384 29878
spec 29886 29851 29887
subst 29865 29867 29797 29883 29888
refl 29861
law 29890
subst 29864 29860 29797 29889 29891
+ 15255 8
+ 5 29432
= 29893 29894
spec 29877 1 29878
spec 29895 29852 29896
subst 29859 29861 29798 29892 29897
+ 112 29506
+ 2372 29899
+ 127 29509
+ 15255 29901
= 29902 29432
= 29901 1
+ 112 29505
+ 1 29905
+ 127 29508
+ 5 29907
= 29908 8
= 29907 1
+ 112 14335
+ 29384 29911
+ 127 2199
+ 23583 29913
= 29914 29416
spec 11867 14335 11868
refl 29912
law 29917
subst 29915 29911 29851 29916 29918
+ 127 29416
+ 23583 128
= 29920 29921
spec 11879 29384 11880
spec 29922 14335 29923
subst 29910 29912 29852 29919 29924
refl 29906
law 29926
subst 29909 29905 29852 29925 29927
spec 11879 1 11880
spec 11841 29505 29929
subst 29904 29906 29853 29928 29930
refl 29900
law 29932
subst 29903 29899 29853 29931 29933
+ 29741 1
+ 15255 128
= 29935 29936
+ 15016 5
+ 29938 1
= 29939 29874
all 29940
spec 23 2372 4359
spec 29941 112 29942
spec 29937 29506 29943
subst 29850 29900 29854 29934 29944
subst 29850 29854 29798 29898 29945
refl 29846
law 29947
subst 29849 29845 29798 29946 29948
+ 29742 1
+ 22359 29935
= 29950 29951
spec 29439 29385 29440
spec 29952 29506 29953
subst 29795 29846 29799 29949 29954
subst 29795 29799 29748 29844 29955
refl 29791
law 29957
subst 29794 29790 29748 29956 29958
+ 29743 1
+ 17 29950
= 29960 29961
spec 29451 29386 29452
spec 29962 29506 29963
subst 29745 29791 29749 29959 29964
subst 29745 29749 29390 29789 29965
+ 29387 29132
+ 29743 29376
= 29968 29960
= 29376 1
* 29499 1
* 29502 5
= 29972 1
* 29498 1
+ 55 29974
* 29501 5
+ 357 29976
= 29977 1
+ 1 29974
+ 5 29976
= 29980 8
= 29976 1
* 13986 1
+ 29983 5758
* 22332 5
+ 29985 22884
= 29986 1
+ 29384 5758
+ 23583 22884
= 29989 29416
refl 29988
law 29991
subst 29990 5758 14335 22888 29992
= 29986 23547
= 29985 1
* 127 14335
* 240 2199
= 29997 1
* 14079 240
* 2372 1
* 5 5758
= 30000 30001
spec 85 127 14043
spec 30002 240 30003
* 3680 240
* 5757 525
= 30006 15188
= 5758 14335
spec 66 127 4359
spec 30008 1 30009
refl 30005
law 30011
subst 30007 3680 14079 30010 30012
= 1 30006
spec 23251 1 23252
spec 22818 240 30015
subst 30014 30005 29996 30016 30012
subst 29998 30005 29999 30013 30017
subst 29998 29999 29384 30004 30018
* 127 5758
* 240 22884
= 30021 5758
refl 30020
law 30023
subst 30022 5758 14335 22888 30024
spec 23755 1 23756
subst 29995 30020 29996 30025 30026
subst 29995 29996 29384 30019 30027
refl 29984
law 30029
subst 29994 29983 29384 30028 30030
subst 29987 29988 29505 29993 30031
* 29501 1
+ 23753 21545
= 30033 30034
* 29648 1
+ 23779 59
= 30036 30037
all 30038
spec 80 13986 4359
spec 30039 240 30040
spec 30035 1 30041
subst 29982 29984 29505 30032 30042
refl 29979
law 30044
subst 29981 29974 29505 30043 30045
+ 1 29976
= 29977 30047
refl 29975
law 30049
subst 30048 55 1 23549 30050
subst 29978 29979 29506 30046 30051
* 29502 1
+ 55 30033
= 30053 30054
spec 21580 29498 21581
spec 30055 1 30056
subst 29973 29975 29506 30052 30057
= 29376 64
subst 30059 17124 29499 29725 29379
subst 29970 29971 29506 30058 30060
refl 29967
law 30062
subst 29969 29132 29506 30061 30063
+ 1 29376
= 29382 30065
= 29373 1
= 29373 11866
= 29372 1
= 29372 70
refl 29369
law 30071
subst 30070 17124 29499 29725 30072
subst 30069 29532 29394 29572 30073
refl 29370
law 30075
subst 30068 29369 29394 30074 30076
subst 30067 29419 29387 29455 30077
+ 29370 29132
refl 30079
law 30080
subst 30066 29370 29387 30078 30081
subst 29383 29967 29740 30064 30082
subst 29383 29740 29390 29966 30083
subst 29383 29390 29363 29739 30084
subst 29375 29132 17 29381 30085
subst 29368 29370 525 29371 30086
mp 29364 29365 30087
intro 30088
mp 29361 4359 30089
intro 30090
gen 30091
mp 29356 4359 30092
intro 30093
dne 30094
mp 29353 4359 30095
intro 30096
gen 30097
mp 332 29348 30098
intro 30099
dne 30100
mp 1424 29342 30101
intro 30102
intro 30103
intro 30104
gen 30105
gen 30106
gen 30107
gen 30108
gen 30109
mp 1434 29335 30110
intro 30111
+ 9064 17
* 1534 30113
+ 112 30114
= 30115 1
* 1 9067
* 112 112
* 17 30118
* 1 30119
+ 17 9067
+ 5 30121
+ 30120 30122
+ 30117 30123
+ 22329 30124
+ 64 30125
* 5 30113
+ 30127 112
* 30128 238
+ 30129 17
= 1 30130
= 30130 1
+ 30120 30121
+ 30117 30133
+ 22329 30134
+ 64 30135
+ 30136 5
* 5 13983
* 127 127
* 112 30139
* 5 30140
+ 112 13983
+ 30141 30142
+ 30138 30143
+ 22370 30144
+ 9066 30145
+ 30146 17
= 30147 1
+ 30135 5
+ 64 30149
+ 30145 17
+ 9066 30151
= 30152 23098
= 30151 1
+ 30134 5
+ 22329 30155
+ 30144 17
+ 22370 30157
= 30158 22398
= 30157 1
+ 30133 5
+ 30117 30161
+ 30143 17
+ 30138 30163
+ 30138 1
= 30164 30165
= 30163 1
+ 30121 5
+ 30120 30168
+ 30142 17
+ 30141 30170
+ 30141 1
= 30171 30172
= 30170 1
+ 5 9067
+ 17 30175
+ 112 25
+ 17 113
= 30177 30178
spec 11842 5 11843
spec 30179 9067 30180
+ 17 23075
+ 13983 17
+ 112 30183
= 30184 113
spec 14023 5 14024
refl 30182
law 30187
subst 30185 23075 30175 30186 30188
+ 30142 1
+ 112 14021
= 30190 30191
spec 11892 9067 11893
spec 30192 5 30193
subst 30174 30182 30176 30189 30194
subst 30174 30176 30122 30181 30195
refl 30169
law 30197
subst 30173 30168 30122 30196 30198
+ 30143 1
+ 30141 30190
= 30200 30201
* 240 240
* 127 30203
* 17 30204
+ 30205 5
+ 30206 1
+ 30205 8
= 30207 30208
all 30209
spec 23 30120 4359
spec 30210 30121 30211
spec 30202 5 30212
subst 30167 30169 30123 30199 30213
refl 30162
law 30215
subst 30166 30161 30123 30214 30216
+ 30144 1
+ 30138 30200
= 30218 30219
* 17 13986
+ 30221 5
+ 30222 1
+ 30221 8
= 30223 30224
all 30225
spec 23 30117 4359
spec 30226 30133 30227
spec 30220 5 30228
subst 30160 30162 30124 30217 30229
refl 30156
law 30231
subst 30159 30155 30124 30230 30232
+ 30145 1
+ 22370 30218
= 30234 30235
spec 22773 30134 22774
spec 30236 5 30237
subst 30154 30156 30125 30233 30238
refl 30150
law 30240
subst 30153 30149 30125 30239 30241
+ 30146 1
+ 9066 30234
= 30243 30244
spec 24009 30135 24010
spec 30245 5 30246
subst 30148 30150 30126 30242 30247
= 30130 42
= 30129 1
+ 30117 17
+ 64 30251
+ 51 112
* 30252 30253
+ 30138 112
+ 9066 30255
* 30256 29677
= 30257 1
+ 64 22329
+ 30259 30134
+ 9066 22370
+ 30261 1
+ 9066 22398
= 30262 30263
spec 24009 22329 24010
spec 30264 30134 30265
* 64 30253
* 30251 30253
+ 30267 30268
* 9066 29677
* 30255 29677
+ 30270 30271
= 30272 1
+ 30259 30268
+ 30261 30271
= 30275 30262
= 30271 1
+ 30117 30120
+ 30278 30121
+ 30138 30141
+ 30280 1
+ 30138 30172
= 30281 30282
spec 30226 30120 30227
spec 30283 30121 30284
* 30117 30253
* 17 30253
+ 30286 30287
* 30138 29677
* 112 29677
+ 30289 30290
= 30291 1
+ 30278 30287
+ 30280 30290
= 30294 30281
= 30290 1
+ 29544 9067
+ 5742 13983
= 30298 14022
spec 53 17 4359
refl 30297
law 30301
subst 30299 29544 17 30300 30302
* 112 356
+ 5742 1234
= 30304 30305
* 127 8
* 127 5
+ 30308 3680
= 30307 30309
all 30310
spec 74 17 4359
spec 30311 51 30312
spec 30306 112 30313
subst 30296 30297 30121 30303 30314
refl 30293
law 30316
subst 30295 30287 30121 30315 30317
+ 1 30290
= 30291 30319
= 30289 1
* 30117 51
* 30117 112
+ 30322 30323
* 30138 51
* 30138 127
+ 30325 30326
= 30327 1
+ 30117 30323
+ 30138 30326
= 30330 30165
= 30326 1
* 9067 112
* 1 30333
* 13983 127
* 5 30335
= 30336 59
* 13983 1
* 112 3680
= 30338 30339
* 30308 1
* 127 59
= 30341 30342
all 30343
spec 86 17 4359
spec 30344 112 30345
spec 30340 112 30346
refl 30334
law 30348
subst 30337 30333 30119 30347 30349
* 30138 1
* 5 30338
= 30351 30352
spec 85 9067 14043
spec 30353 112 30354
subst 30332 30334 30120 30350 30355
refl 30329
law 30357
subst 30331 30323 30120 30356 30358
+ 1 30326
= 30327 30360
spec 53 30117 4359
refl 30324
law 30363
subst 30361 30322 30117 30362 30364
subst 30328 30329 30278 30359 30365
* 30138 356
+ 30325 30351
= 30367 30368
* 30221 8
* 30221 5
* 30221 1
+ 30371 30372
= 30370 30373
all 30374
spec 74 30117 4359
spec 30375 51 30376
spec 30369 112 30377
subst 30321 30324 30278 30366 30378
refl 30288
law 30380
subst 30320 30286 30278 30379 30381
subst 30292 30293 30279 30318 30382
* 30255 1
+ 30351 1234
= 30384 30385
* 30222 1
+ 30372 59
= 30387 30388
all 30389
spec 80 30117 4359
spec 30390 17 30391
spec 30386 30253 30392
subst 30277 30288 30279 30383 30393
subst 30277 30279 30134 30285 30394
refl 30274
law 30396
subst 30276 30268 30134 30395 30397
+ 1 30271
= 30272 30399
= 30270 1
* 64 51
+ 30402 23024
* 9066 51
+ 30404 23027
= 30405 1
+ 64 23024
+ 9066 23027
= 30408 23098
refl 30407
law 30410
subst 30409 23024 22329 23067 30411
+ 1 23027
= 30405 30413
spec 53 64 4359
refl 30403
law 30416
subst 30414 30402 64 30415 30417
subst 30406 30407 30259 30412 30418
* 9066 356
+ 30404 14092
= 30420 30421
spec 23970 51 23971
spec 30422 112 30423
subst 30401 30403 30259 30419 30424
refl 30269
law 30426
subst 30400 30267 30259 30425 30427
subst 30273 30274 30260 30398 30428
* 30256 1
+ 14092 30384
= 30430 30431
spec 23080 30251 23081
spec 30432 30253 30433
subst 30258 30269 30260 30429 30434
subst 30258 30260 30136 30266 30435
* 30252 261
* 30256 238
= 30438 30430
= 238 1
+ 112 51
spec 11867 51 11868
= 1 29699
= 29699 1
s 5815
= 29703 193
refl 30445
law 30447
subst 30446 5815 112 5817 30448
addS 112 0
law 30450
subst 30444 30445 261 30449 30451
refl 30441
law 30453
subst 30443 30441 261 30452 30454
subst 30440 30441 30253 30442 30455
refl 30437
law 30457
subst 30439 261 30253 30456 30458
* 1 238
= 30129 30460
= 30128 1
+ 64 30117
+ 30463 17
+ 9066 30138
+ 30465 1
+ 9066 30165
= 30466 30467
spec 24009 30117 24010
spec 30468 17 30469
= 30128 8848
= 30127 1
* 1 30175
* 5 25
+ 9066 59
= 30474 30475
spec 73 5 29590
spec 30476 9067 30477
= 30127 59
= 30113 1
= 30113 42
refl 1403
law 30482
subst 30481 1313 9067 14082 30483
subst 30480 23075 30175 30186 30484
refl 1406
law 30486
subst 30479 1403 30175 30485 30487
subst 30472 30473 30463 30478 30488
refl 1407
law 30490
subst 30471 1406 30463 30489 30491
subst 30462 30464 30252 30470 30492
refl 1408
law 30494
subst 30461 1407 30252 30493 30495
subst 30250 30437 30254 30459 30496
subst 30250 30254 30136 30436 30497
refl 1409
law 30499
subst 30249 1408 30136 30498 30500
subst 30132 30137 30126 30248 30501
subst 30131 1409 30126 30502 30500
+ 30120 30175
+ 30117 30504
+ 22329 30505
+ 64 30506
+ 17 30507
+ 17 13983
+ 30141 30509
+ 30138 30510
+ 22370 30511
+ 9066 30512
+ 112 30513
= 30514 1
+ 17 30506
+ 64 30516
+ 112 30512
+ 9066 30518
= 30519 23098
= 30518 1
+ 17 30505
+ 22329 30522
+ 112 30511
+ 22370 30524
= 30525 22398
= 30524 1
+ 17 30504
+ 30117 30528
+ 112 30510
+ 30138 30530
= 30531 30165
= 30530 1
+ 30120 30176
+ 112 30509
+ 30141 30535
= 30536 30172
refl 30534
law 30538
subst 30537 30176 30122 30181 30539
+ 112 30172
+ 30141 113
= 30541 30542
spec 11842 30120 11843
spec 30543 30175 30544
subst 30533 30534 30123 30540 30545
refl 30529
law 30547
subst 30532 30528 30123 30546 30548
+ 112 30165
+ 30138 113
= 30550 30551
spec 11842 30117 11843
spec 30552 30504 30553
subst 30527 30529 30124 30549 30554
refl 30523
law 30556
subst 30526 30522 30124 30555 30557
+ 112 22398
+ 22370 113
= 30559 30560
spec 11842 22329 11843
spec 30561 30505 30562
subst 30521 30523 30125 30558 30563
refl 30517
law 30565
subst 30520 30516 30125 30564 30566
+ 112 23098
+ 9066 113
= 30568 30569
spec 11842 64 11843
spec 30570 30506 30571
subst 30515 30517 30126 30567 30572
= 30115 113
= 30114 1
+ 1 3413
+ 51 30576
* 30577 30175
+ 5 13984
+ 51 30579
* 30580 30509
= 30581 1
+ 22329 30278
+ 64 30583
+ 30175 30584
+ 22370 30280
+ 9066 30586
+ 30509 30587
= 30588 1
+ 30120 9067
+ 30117 30590
+ 22329 30591
+ 64 30592
+ 5 30593
+ 30141 13983
+ 30138 30595
+ 22370 30596
+ 9066 30597
+ 17 30598
= 30599 1
+ 5 30592
+ 64 30601
+ 17 30597
+ 9066 30603
= 30604 23098
= 30603 1
+ 5 30591
+ 22329 30607
+ 17 30596
+ 22370 30609
= 30610 22398
= 30609 1
+ 5 30590
+ 30117 30613
+ 17 30595
+ 30138 30615
= 30616 30165
+ 17 30172
+ 30141 25
= 30618 30619
spec 29771 30120 29772
spec 30620 9067 30621
refl 30614
law 30623
subst 30617 30613 30504 30622 30624
+ 17 30165
+ 30138 25
= 30626 30627
spec 29771 30117 29772
spec 30628 30590 30629
subst 30612 30614 30505 30625 30630
refl 30608
law 30632
subst 30611 30607 30505 30631 30633
+ 17 22398
+ 22370 25
= 30635 30636
spec 29771 22329 29772
spec 30637 30591 30638
subst 30606 30608 30506 30634 30639
refl 30602
law 30641
subst 30605 30601 30506 30640 30642
+ 17 23098
+ 9066 25
= 30644 30645
spec 29771 64 29772
spec 30646 30592 30647
subst 30600 30602 30507 30643 30648
+ 9067 30584
+ 5 30650
+ 13983 30587
+ 17 30652
= 30653 25
= 30652 1
+ 9067 30583
+ 64 30656
+ 13983 30586
+ 9066 30658
= 30659 23098
= 30658 1
+ 9067 30278
+ 22329 30662
+ 13983 30280
+ 22370 30664
= 30665 22398
= 30664 1
+ 9067 30120
+ 30117 30668
+ 13983 30141
+ 30138 30670
= 30671 30165
spec 14023 30120 14024
refl 30669
law 30674
subst 30672 30668 30590 30673 30675
+ 13983 30165
+ 30138 14021
= 30677 30678
+ 13986 8
+ 5 14317
= 30680 30681
all 30682
spec 34 9067 4359
spec 30683 30117 30684
spec 30679 30120 30685
subst 30667 30669 30591 30676 30686
refl 30663
law 30688
subst 30666 30662 30591 30687 30689
+ 13983 22398
+ 22370 14021
= 30691 30692
spec 30683 22329 30684
spec 30693 30278 30694
subst 30661 30663 30592 30690 30695
refl 30657
law 30697
subst 30660 30656 30592 30696 30698
+ 13983 23098
+ 9066 14021
= 30700 30701
spec 30683 64 30684
spec 30702 30583 30703
subst 30655 30657 30593 30699 30704
refl 30651
law 30706
subst 30654 30650 30593 30705 30707
+ 30509 1
+ 17 14021
= 30709 30710
spec 29451 9067 29452
spec 30711 30584 30712
subst 30589 30651 30594 30708 30713
subst 30589 30594 30507 30649 30714
* 51 30175
* 30576 30175
+ 30716 30717
* 51 30509
* 30579 30509
+ 30719 30720
= 30721 1
+ 30175 30717
+ 30509 30720
= 30724 30709
= 30720 1
+ 22329 30120
+ 30463 30727
+ 22370 30141
+ 30465 30729
= 30730 1
+ 30117 30727
+ 64 30732
+ 30138 30729
+ 9066 30734
= 30735 23098
+ 30138 22398
+ 22370 30165
= 30737 30738
+ 30221 1
+ 5 30740
= 30224 30741
all 30742
spec 34 30117 4359
spec 30743 22329 30744
spec 30739 30120 30745
refl 30733
law 30747
subst 30736 30732 30583 30746 30748
spec 30468 30727 30469
subst 30731 30733 30584 30749 30750
* 3413 30175
+ 30473 30752
* 5 30509
* 13984 30509
+ 30754 30755
= 30756 1
+ 30463 30752
+ 30465 30755
= 30759 30466
= 30755 1
* 3413 5
* 3413 9067
+ 30762 30763
* 13984 17
* 13984 13983
+ 30765 30766
= 30767 1
+ 22329 30763
+ 22370 30766
= 30770 22398
= 30766 1
* 112 9067
* 1 30773
* 127 13983
* 5 30775
= 30776 59
= 30775 1
* 1313 112
* 9064 127
= 30780 14079
refl 30779
law 30782
subst 30781 1313 9067 14082 30783
= 1 30780
* 9064 1
* 127 1234
= 30786 30787
spec 22819 17 22820
spec 30788 112 30789
subst 30785 30779 30773 30790 30783
subst 30778 30779 30333 30784 30791
subst 30778 30333 30119 30347 30792
refl 30774
law 30794
subst 30777 30773 30119 30793 30795
* 13984 1
* 5 3680
= 30797 30798
spec 85 112 14043
spec 30799 9067 30800
subst 30772 30774 30120 30796 30801
refl 30769
law 30803
subst 30771 30763 30120 30802 30804
+ 1 30766
= 30767 30806
= 30765 1
* 1 148
* 5 146
= 30810 59
spec 14080 5 14081
refl 30809
law 30813
subst 30811 148 3473 30812 30814
spec 30799 5 30800
subst 30808 30809 22329 30815 30816
refl 30764
law 30818
subst 30807 30762 22329 30817 30819
subst 30768 30769 30727 30805 30820
* 13984 25
+ 30765 30797
= 30822 30823
* 13987 8
* 13987 5
* 13987 1
+ 30826 30827
= 30825 30828
all 30829
spec 74 3413 4359
spec 30830 5 30831
spec 30824 9067 30832
subst 30761 30764 30727 30821 30833
refl 30758
law 30835
subst 30760 30752 30727 30834 30836
+ 1 30755
= 30756 30838
refl 30753
law 30840
subst 30839 30473 30463 30478 30841
subst 30757 30758 30728 30837 30842
* 30579 1
+ 59 30797
= 30844 30845
spec 79 3413 29615
spec 30846 30175 30847
subst 30726 30753 30728 30843 30848
subst 30726 30728 30584 30751 30849
refl 30723
law 30851
subst 30725 30717 30584 30850 30852
+ 1 30720
= 30721 30854
= 30719 1
* 51 9067
+ 357 30857
* 51 13983
+ 15449 30859
= 30860 1
+ 5 30857
+ 17 30859
= 30863 25
spec 56 9067 4359
refl 30862
law 30866
subst 30864 30857 9067 30865 30867
+ 1 30859
= 30860 30869
refl 30858
law 30871
subst 30870 357 5 23158 30872
subst 30861 30862 30175 30868 30873
* 51 25
+ 15449 55
= 30875 30876
spec 23000 5 23001
spec 30877 9067 30878
subst 30856 30858 30175 30874 30879
refl 30718
law 30881
subst 30855 30716 30175 30880 30882
subst 30722 30723 30585 30853 30883
* 30580 1
+ 55 30844
= 30885 30886
spec 21580 30576 21581
spec 30887 30175 30888
subst 30582 30718 30585 30884 30889
subst 30582 30585 30507 30715 30890
* 30577 1403
* 30580 30113
= 30893 30885
refl 30892
law 30895
subst 30894 1403 30175 30485 30896
* 1 30113
= 30114 30898
= 1534 1
+ 30576 51
+ 30579 51
= 30902 1
+ 51 3413
+ 1 30904
+ 5 356
= 30906 21232
spec 34 1 4359
spec 33 51 30908
spec 30907 3413 30909
+ 3413 51
+ 1 30911
+ 13984 51
+ 5 30913
= 30914 8
+ 13984 1
+ 1 13984
= 30916 30917
spec 15 3413 4359
spec 30918 51 30919
refl 30912
law 30921
subst 30915 30911 30904 30920 30922
+ 30579 1
+ 5 30916
= 30924 30925
spec 22 3413 29492
spec 30926 51 30927
subst 30903 30912 30905 30923 30928
subst 30903 30905 30577 30910 30929
s 30576
= 1 30902
+ 30576 0
s 30933
+ 30579 0
s 30935
= 30936 193
add0 30576
law 30938
refl 30934
law 30940
subst 30937 30933 30576 30939 30941
addS 30576 0
law 30943
subst 30903 30934 30931 30942 30944
refl 30901
law 30946
subst 30932 30901 30931 30945 30947
= 1534 193
= 246 1
* 30253 1
* 29677 5
= 30952 1
+ 55 1234
+ 357 30308
= 30955 1
+ 1 1234
+ 5 30308
= 30958 8
spec 14080 1 14081
refl 30957
law 30961
subst 30959 1234 3413 30960 30962
+ 1 30308
= 30955 30964
refl 30954
law 30966
subst 30965 55 1 23549 30967
subst 30956 30957 30576 30963 30968
* 29677 1
+ 55 3680
= 30970 30971
spec 21580 112 21581
spec 30972 1 30973
subst 30953 30954 30576 30969 30974
= 246 64
refl 266
law 30977
subst 30976 261 30253 30456 30978
subst 30950 30951 30576 30975 30979
refl 1402
law 30981
subst 30949 266 30576 30980 30982
subst 30900 30931 30901 30948 30983
subst 30900 30901 30577 30930 30984
refl 1404
law 30986
subst 30899 1402 30577 30985 30987
subst 30575 30892 30578 30897 30988
subst 30575 30578 30507 30891 30989
refl 1405
law 30991
subst 30574 1404 30507 30990 30992
subst 30116 30508 30126 30573 30993
subst 30116 30126 1409 30503 30994
gen 30995
gen 30996
gen 30997
gen 30998
mp 1414 30112 30999
intro 31000
imp 1383 28931
all 31002
imp 31003 89
all 31004
imp 31005 89
imp 204 31006
all 31007
spec 31007 1 4359
spec 92 1 4359
mp 92 31009 31010
intro 31011
imp 278 28931
all 31013
imp 31014 89
all 31015
imp 31016 89
imp 234 31017
imp 31007 31018
all 31019
imp 1050 1392
all 31021
imp 31022 89
all 31023
imp 31024 89
imp 97 31025
ind 31007
* 6 112
s 31028
* 31029 1
* 294 0
s 31031
= 31030 31032
imp 31033 89
all 31034
imp 31035 89
imp 1050 31036
all 31037
spec 31023 0 4359
mp 31038 31039 24406
intro 31040
intro 31041
mp 31026 31027 31042
spec 28872 5 28873
mp 102 31044 28875
mp 234 31045 4359
mp 204 4359 31046
* 17191 17
s 31048
= 28941 31049
imp 31050 89
all 31051
imp 31052 89
imp 20152 31053
all 31054
imp 31055 89
all 31056
imp 31057 89
* 1344 5
= 31059 29133
imp 31060 89
all 31061
imp 31062 89
imp 31063 89
all 31064
* 1458 5
= 31066 29145
imp 31067 89
all 31068
imp 31069 89
imp 31070 89
all 31071
imp 31072 89
imp 20111 31073
imp 19944 31074
imp 28389 31075
imp 4190 31076
imp 27980 28431
imp 1225 31078
all 31079
* 1553 5
s 29171
= 31081 31082
imp 31083 89
all 31084
imp 31085 89
imp 31086 89
all 31087
imp 31088 89
imp 234 31089
imp 18928 31090
imp 31080 31091
imp 28427 31092
all 31093
= 356 608
imp 31095 89
all 31096
imp 31097 89
= 59 407
imp 31099 89
all 31100
imp 31101 89
imp 1328 31102
imp 1225 31103
all 31104
* 1585 5
* 27704 1
s 31107
= 31106 31108
imp 31109 89
all 31110
imp 31111 89
imp 31112 89
all 31113
imp 31114 89
imp 234 31115
imp 1339 31116
imp 31105 31117
imp 31098 31118
all 31119
all 31120
spec 1360 112 4359
spec 31121 17 31122
spec 31094 17 31123
spec 31077 5 31124
mp 1324 31125 4359
mp 1335 31126 4359
spec 92 17 4359
mp 19888 31127 31128
mp 1606 31129 4359
* 29275 17
s 31131
= 29303 31132
imp 31133 89
all 31134
imp 31135 89
imp 392 31136
all 31137
imp 31138 89
all 31139
imp 31140 89
* 28625 1
* 28656 17
s 31143
= 31142 31144
imp 31145 89
all 31146
imp 31147 89
imp 3302 31148
all 31149
imp 31150 89
all 31151
imp 31152 89
* 127 31132
+ 31154 17
* 29275 31155
s 31156
= 29303 31157
imp 31158 89
all 31159
imp 31160 89
imp 392 31161
all 31162
* 17 29133
+ 31164 1
spec 31151 31165 4359
* 1585 1
= 31167 5
imp 31168 89
all 31169
imp 31170 89
s 29376
* 28990 31172
* 112 31172
+ 31174 5
* 17191 31175
s 31176
= 1 31157
* 29275 1
s 31179
* 127 31180
+ 31181 1
* 29275 31182
s 31183
* 29277 31180
= 31184 31185
* 28656 1
s 31187
* 5 31188
+ 31189 1
* 28656 31190
s 31191
* 28656 5
s 31193
* 31194 31188
= 31192 31195
all 31196
spec 1371 17191 4359
spec 31197 112 31198
spec 31186 5 31199
refl 31177
law 31201
subst 31178 31177 31173 31200 31202
imp 8850 89
* 29277 31132
= 29303 31205
imp 31206 89
all 31207
imp 31208 89
* 28656 240
s 31210
= 31167 31211
imp 31212 89
all 31213
imp 31214 89
* 31211 5
= 31167 31216
imp 31217 89
all 31218
imp 31219 89
imp 31215 31220
= 29227 17
imp 31222 89
all 31223
imp 31224 89
= 29227 69
imp 31226 89
all 31227
imp 31228 89
imp 31225 31229
all 31230
* 193 525
s 31232
spec 1245 31233 4359
spec 31231 28990 31234
spec 31221 31172 31235
= 31142 31211
imp 31237 89
all 31238
imp 31239 89
imp 3075 31240
spec 31241 1 4359
spec 209 127 17482
spec 1247 127 17484
mp 392 31244 4359
mp 19460 31243 31245
mp 31204 31246 4359
mp 3327 31242 31247
mp 29307 31236 31248
mp 31209 4359 31249
intro 31250
* 28656 112
s 31252
* 31211 31253
= 31142 31254
imp 31255 89
all 31256
imp 31257 89
subst 4322 1 127 4359 4365
* 526 407
s 31260
* 31261 1
= 31262 5
imp 31263 89
all 31264
imp 31265 89
* 31172 28990
= 1 31205
* 29277 1
* 1 29277
= 31269 31270
spec 66 28990 4359
spec 31271 31172 31272
refl 31173
law 31274
subst 31268 31173 31267 31273 31275
* 27674 1
= 31277 31132
imp 31278 89
all 31279
imp 31280 89
= 31262 31253
imp 31282 89
all 31283
imp 31284 89
* 31253 5
= 31262 31286
imp 31287 89
all 31288
imp 31289 89
imp 31285 31290
* 609 584
s 31292
* 31293 1
= 31294 17
imp 31295 89
all 31296
imp 31297 89
= 31294 69
imp 31299 89
all 31300
imp 31301 89
imp 31298 31302
all 31303
spec 1245 27645 4359
spec 31304 31172 31305
spec 31291 28990 31306
* 27645 17
= 31308 31172
spec 31279 17 4359
mp 31309 31310 4359
intro 31311
mp 31281 31307 31312
subst 31266 31267 31173 31276 31313
subst 31258 127 1 31259 31314
mp 31209 4359 31315
intro 31316
mp 31204 31251 31317
intro 31318
dne 31319
subst 31171 31173 31177 31203 31320
intro 31321
gen 31322
mp 31163 31166 31323
intro 31324
mp 31153 4359 31325
intro 31326
gen 31327
mp 31062 4359 31328
intro 31329
dne 31330
mp 31141 4359 31331
intro 31332
gen 31333
mp 31065 31130 31334
intro 31335
dne 31336
mp 31058 4359 31337
intro 31338
gen 31339
mp 31005 31047 31340
intro 31341
dne 31342
intro 31343
intro 31344
gen 31345
mp 31020 31043 31346
mp 31008 31012 31347
intro 31348
intro 31349
gen 31350
gen 31351
mp 1401 31001 31352
intro 31353
s 148
* 17 31355
+ 31356 5
* 112 31357
s 31358
= 31359 1
* 17 17
* 5 31361
* 1 31362
+ 14048 9066
+ 31363 31364
+ 51 31365
s 1313
* 31367 31355
= 1 31368
= 31368 1
+ 51 9066
+ 51 14048
* 31371 31372
+ 51 9067
+ 51 3473
* 31374 31375
= 31376 1
+ 31363 9066
+ 31372 31378
* 5 30119
+ 31380 9067
+ 31375 31381
= 31382 1
+ 14048 31378
+ 51 31384
+ 3473 31381
+ 51 31386
= 31387 356
+ 31380 1
+ 3473 31389
+ 3473 1
+ 31380 31391
= 31390 31392
+ 17977 8
+ 17977 1
+ 5 31395
= 31394 31396
all 31397
spec 34 14048 4359
spec 31398 31363 31399
spec 31393 9066 31400
refl 31385
law 31402
subst 31388 31384 31365 31401 31403
+ 31375 1
+ 51 31391
= 31405 31406
spec 21234 14048 21235
spec 31407 31378 31408
subst 31383 31385 31366 31404 31409
* 51 31372
* 9066 31372
+ 31411 31412
* 51 31375
* 9067 31375
+ 31414 31415
= 31416 1
+ 31372 31412
+ 31375 31415
= 31419 31405
= 31415 1
+ 9066 31363
+ 9067 1
+ 1 9067
= 31423 31424
spec 15 9066 4359
spec 31425 31363 31426
* 9066 14048
+ 30404 31428
* 9067 51
* 9067 3473
+ 31430 31431
= 31432 1
+ 9066 31428
+ 9067 31431
= 31435 31423
= 31431 1
* 1 31361
* 5 31438
* 5 30118
* 17 31440
= 31441 1
* 64 31361
spec 14094 31361 14095
* 59 31361
* 69 30118
* 1 30118
= 31446 31447
refl 31445
law 31449
subst 31448 59 64 14071 31450
= 1 31446
spec 84 31361 14109
subst 31452 31445 31439 31453 31450
subst 31442 31445 31443 31451 31454
subst 31442 31443 31363 31444 31455
* 17 14048
* 5 31457
* 112 3473
* 17 31459
= 31460 70
= 31459 1
* 14048 17
* 3473 1
* 5 1234
= 31464 31465
spec 85 17 14043
spec 31466 17 31467
* 70 17
* 148 112
= 31470 3413
spec 25873 1 25874
refl 31469
law 31473
subst 31471 70 14048 31472 31474
= 1 31470
spec 30344 1 30345
spec 14106 17 31477
subst 31476 31469 31457 31478 31474
subst 31462 31469 31463 31475 31479
subst 31462 31463 31438 31468 31480
refl 31458
law 31482
subst 31461 31457 31438 31481 31483
spec 25882 14048 25883
subst 31437 31458 31439 31484 31485
subst 31437 31439 31363 31456 31486
refl 31434
law 31488
subst 31436 31428 31363 31487 31489
+ 1 31431
= 31432 31491
spec 53 9066 4359
refl 31429
law 31494
subst 31492 30404 9066 31493 31495
subst 31433 31434 31422 31490 31496
* 9067 356
+ 31430 23077
= 31498 31499
* 13983 8
* 13983 5
+ 31502 30338
= 31501 31503
all 31504
spec 74 9066 4359
spec 31505 51 31506
spec 31500 14048 31507
subst 31421 31429 31422 31497 31508
subst 31421 31422 31378 31427 31509
refl 31418
law 31511
subst 31420 31412 31378 31510 31512
+ 1 31415
= 31416 31514
= 31414 1
* 51 14048
+ 24461 31517
* 51 3473
+ 24461 31519
= 31520 1
+ 51 31517
+ 51 31519
= 31523 356
spec 56 14048 4359
refl 31522
law 31526
subst 31524 31517 14048 31525 31527
+ 1 31519
= 31520 31529
refl 31518
law 31531
subst 31530 24461 51 24540 31532
subst 31521 31522 31372 31528 31533
* 51 356
+ 24461 55
= 31535 31536
spec 23000 51 23001
spec 31537 14048 31538
subst 31516 31518 31372 31534 31539
refl 31413
law 31541
subst 31515 31411 31372 31540 31542
subst 31417 31418 31379 31513 31543
* 31374 1
+ 55 23077
= 31545 31546
spec 21580 9066 21581
spec 31547 31372 31548
subst 31377 31413 31379 31544 31549
subst 31377 31379 31366 31410 31550
* 31371 1362
* 31374 31355
= 31553 31545
= 31355 1
+ 14048 51
+ 1 3473
= 31391 31557
spec 15 14048 4359
spec 31558 51 31559
s 14048
+ 3473 51
= 1 31562
= 31562 1
+ 14048 0
s 31565
+ 3473 0
s 31567
= 31568 193
add0 14048
law 31570
refl 31566
law 31572
subst 31569 31565 14048 31571 31573
addS 14048 0
law 31575
subst 31564 31566 31561 31574 31576
refl 31556
law 31578
subst 31563 31556 31561 31577 31579
= 31355 193
refl 1362
law 31582
subst 31581 70 14048 31472 31583
subst 31555 31561 31556 31580 31584
subst 31555 31556 31372 31560 31585
refl 31552
law 31587
subst 31554 1362 31372 31586 31588
* 1 31355
= 31368 31590
= 31367 1
+ 9066 51
spec 31425 51 31426
s 9066
+ 9067 51
= 1 31596
= 31596 1
+ 9066 0
s 31599
+ 9067 0
s 31601
= 31602 193
add0 9066
law 31604
refl 31600
law 31606
subst 31603 31599 9066 31605 31607
addS 9066 0
law 31609
subst 31598 31600 31595 31608 31610
refl 31593
law 31612
subst 31597 31593 31595 31611 31613
= 31367 193
refl 1367
law 31616
subst 31615 69 9066 25875 31617
subst 31592 31595 31593 31614 31618
subst 31592 31593 31371 31594 31619
refl 1368
law 31621
subst 31591 1367 31371 31620 31622
subst 31370 31552 31373 31589 31623
subst 31370 31373 31366 31551 31624
subst 31369 1368 31366 31625 31622
+ 31365 51
+ 3473 9067
+ 31380 31628
+ 31629 51
= 31630 1
+ 51 31364
+ 31363 31632
+ 31380 356
+ 51 31389
= 31634 31635
* 17 30140
+ 31637 8
+ 31637 1
+ 5 31639
= 31638 31640
all 31641
spec 34 31363 4359
spec 31642 51 31643
spec 31636 31364 31644
+ 31364 51
+ 31363 31646
+ 31628 51
+ 31380 31648
= 31649 31389
= 31648 1
+ 14048 31371
+ 3473 356
= 31653 31406
spec 31398 51 31399
spec 31654 9066 31655
+ 14048 31593
+ 3473 31596
= 31658 31391
refl 31657
law 31660
subst 31659 31593 31371 31594 31661
+ 31628 1
+ 3473 31423
= 31663 31664
+ 17977 5
+ 31666 1
= 31667 31394
all 31668
spec 23 14048 4359
spec 31669 9066 31670
spec 31665 51 31671
subst 31651 31657 31652 31662 31672
subst 31651 31652 31632 31656 31673
refl 31647
law 31675
subst 31650 31646 31632 31674 31676
+ 31629 1
+ 31380 31663
= 31678 31679
+ 31637 5
+ 31681 1
= 31682 31638
all 31683
spec 23 31363 4359
spec 31684 31364 31685
spec 31680 51 31686
subst 31631 31647 31633 31677 31687
subst 31631 31633 31366 31645 31688
s 31365
= 1 31630
+ 31365 0
s 31692
+ 31629 0
s 31694
= 31695 193
add0 31365
law 31697
refl 31693
law 31699
subst 31696 31692 31365 31698 31700
addS 31365 0
law 31702
subst 31631 31693 31690 31701 31703
refl 31627
law 31705
subst 31691 31627 31690 31704 31706
= 31359 193
= 31358 1
* 1 9066
+ 31710 5
+ 1 31711
* 17 31712
* 5 9067
+ 31714 17
+ 5 31715
* 112 31716
= 31717 1
* 17 31711
+ 70 31719
* 112 31715
+ 148 31721
= 31722 1
+ 14048 31719
+ 3473 31721
= 31725 31391
= 31721 1
* 17 31710
+ 31728 69
* 112 31714
+ 31730 1313
= 31731 1
+ 31363 69
+ 31380 1313
= 31734 31389
refl 31733
law 31736
subst 31735 69 9066 25875 31737
+ 1 1313
= 31731 31739
= 31730 1
* 17 9066
* 1 31742
* 5 30773
= 31744 59
= 30773 1
* 9066 17
spec 25882 17 25883
* 69 17
= 30779 3413
refl 31749
law 31751
subst 31750 69 9066 25875 31752
= 1 30779
* 1313 1
* 112 70
= 31755 31756
spec 30344 5 30345
spec 31757 17 31758
subst 31754 31749 31742 31759 31752
subst 31746 31749 31747 31753 31760
subst 31746 31747 31362 31748 31761
refl 31743
law 31763
subst 31745 31742 31362 31762 31764
* 14048 9066
spec 31466 9066 31467
* 70 9066
* 148 9067
= 31769 30117
refl 31768
law 31771
subst 31770 70 14048 31472 31772
= 1 31769
spec 14106 9066 31477
subst 31774 31768 31728 31775 31772
subst 31741 31768 31766 31773 31776
subst 31741 31766 31743 31767 31777
subst 31741 31743 31363 31765 31778
refl 31729
law 31780
subst 31740 31728 31363 31779 31781
subst 31732 31733 31378 31738 31782
+ 31714 1
* 112 31784
+ 31730 1234
= 31785 31786
spec 30311 31710 30312
spec 31787 5 31788
subst 31727 31729 31378 31783 31789
refl 31724
law 31791
subst 31726 31719 31378 31790 31792
+ 1 31721
= 31722 31794
refl 31720
law 31796
subst 31795 70 14048 31472 31797
subst 31723 31724 31384 31793 31798
spec 30311 1 30312
spec 23530 31711 31800
subst 31718 31720 31384 31799 31801
subst 31718 31384 31365 31401 31802
= 31358 1234
= 31357 1
+ 31711 1
+ 31715 5
= 31807 1
+ 31710 13
+ 31714 8
+ 5 31784
= 31810 31811
* 17 13983
+ 31813 8
+ 31813 1
+ 5 31815
= 31814 31816
all 31817
spec 34 31710 4359
spec 31818 1 31819
spec 31812 5 31820
+ 31710 8
+ 31714 18
= 31823 31784
refl 31822
law 31825
subst 31824 8 13 11942 31826
+ 31715 1
+ 31714 25
= 31828 31829
+ 31813 5
+ 31831 1
= 31832 31814
all 31833
spec 23 31710 4359
spec 31834 5 31835
spec 31830 1 31836
subst 31808 31822 31809 31827 31837
subst 31808 31809 31712 31821 31838
= 31357 13
= 31356 1
* 5 31372
* 17 31375
= 31843 1
+ 5 31710
spec 11940 31710 11941
* 5 14048
+ 20584 31847
* 17 3473
+ 29544 31849
= 31850 1
+ 5 31847
+ 17 31849
= 31853 25
= 31849 1
* 64 17
spec 14094 17 14095
* 59 17
* 69 112
= 31859 3413
refl 31858
law 31861
subst 31860 59 64 14071 31862
= 1 31859
spec 84 17 14109
subst 31864 31858 31847 31865 31862
subst 31855 31858 31856 31863 31866
subst 31855 31856 31710 31857 31867
refl 31852
law 31869
subst 31854 31847 31710 31868 31870
+ 1 31849
= 31850 31872
refl 31848
law 31874
subst 31873 20584 5 29562 31875
subst 31851 31852 31845 31871 31876
spec 29569 14048 29570
subst 31844 31848 31845 31877 31878
subst 31844 31845 31711 31846 31879
= 31356 70
refl 1363
law 31882
subst 31881 1362 31372 31586 31883
subst 31841 31842 31711 31880 31884
refl 1364
law 31886
subst 31840 1363 31711 31885 31887
subst 31805 31806 31712 31839 31888
refl 1365
law 31890
subst 31804 1364 31712 31889 31891
subst 31709 31713 31365 31803 31892
refl 1366
law 31894
subst 31708 1365 31365 31893 31895
subst 31360 31690 31627 31707 31896
subst 31360 31627 31366 31689 31897
subst 31360 31366 1368 31626 31898
gen 31899
gen 31900
gen 31901
mp 1372 31354 31902
intro 31903
* 17038 5
* 27645 1
s 31906
= 31905 31907
imp 31908 89
all 31909
imp 31910 89
imp 31911 89
all 31912
imp 31913 89
= 58 240
imp 31915 89
all 31916
spec 28388 193 4359
spec 1216 1 4359
mp 1216 31918 31919
imp 1504 186
imp 28278 31921
spec 24396 17 24397
spec 31922 112 31923
+ 193 5
= 31925 17
spec 1381 5 4359
+ 6 17
= 31928 1
+ 51 13
+ 168 5
= 1 31931
= 31931 1
+ 51 17
+ 31934 5
= 31935 1
+ 51 18
= 31937 356
refl 21232
law 31939
subst 31938 8 13 11942 31940
+ 31934 1
+ 51 25
= 31942 31943
spec 21234 5 21235
spec 31944 1 31945
subst 31936 21232 31930 31941 31946
= 31931 13
= 168 1
+ 5 51
spec 11940 51 11941
+ 17 51
= 1 31952
= 31952 1
s 20354
s 20356
= 31956 193
refl 31955
law 31958
subst 31957 20354 5 20579 31959
addS 5 0
law 31961
subst 31954 31955 6 31960 31962
refl 31950
law 31964
subst 31953 31950 6 31963 31965
subst 31949 31950 21230 31951 31966
refl 7
law 31968
subst 31948 6 21230 31967 31969
subst 31933 21231 31930 31947 31970
subst 31932 7 31930 31971 31969
+ 356 5
spec 21234 1 21235
spec 21233 5 31974
= 31928 42
= 6 1
spec 15 1 4359
spec 14 51 31978
= 1 31950
= 31950 1
s 24367
= 31955 193
add0 1
law 31984
refl 31982
law 31986
subst 31983 24367 1 31985 31987
addS 1 0
law 31989
subst 31981 31982 193 31988 31990
refl 24566
law 31992
subst 31980 24566 193 31991 31993
subst 31977 24566 356 31979 31994
refl 31925
law 31996
subst 31976 193 356 31995 31997
subst 31929 31973 31930 31975 31998
subst 31929 31930 7 31972 31999
subst 31929 7 17 4359 32000
mp 31926 31927 32001
intro 32002
mp 1383 31924 32003
mp 1985 32004 4359
mp 20111 31920 32005
* 17334 5
s 31277
= 32007 32008
imp 32009 89
all 32010
imp 32011 89
imp 32012 89
all 32013
imp 32014 89
* 17038 1
* 17037 17037
* 17037 32017
s 32018
= 32016 32019
imp 32020 89
all 32021
= 356 17037
imp 32023 89
all 32024
imp 32025 89
spec 1311 1340 4359
spec 26937 240 26938
mp 26927 32028 26940
mp 28427 32029 4359
mp 32026 32027 32030
* 241 407
s 32032
* 32033 5
s 31262
= 32034 32035
imp 32036 89
all 32037
imp 32038 89
imp 32039 89
all 32040
imp 32041 89
* 238 17
* 238 17333
* 32043 32044
+ 32045 5
* 17334 32046
= 32047 32008
imp 32048 89
all 32049
imp 32050 89
* 261 17037
* 26557 32052
+ 32053 1
spec 32040 32054 4359
* 17038 32054
* 27645 32053
s 32057
= 32056 32058
spec 32049 32053 4359
= 32047 1
* 17038 32053
+ 32062 32016
* 17334 32045
+ 32064 32007
= 32065 1
+ 32062 32019
* 17333 17333
* 17333 32068
s 32069
+ 32064 32070
= 32071 1
* 1457 32053
s 32073
+ 32062 32074
* 17078 32045
s 32076
+ 32064 32077
= 32078 1
+ 17038 1457
* 32080 32053
s 32081
+ 17334 17078
* 32083 32045
s 32084
* 1 32045
s 32086
= 32085 32087
= 1 27674
= 27674 1
+ 261 168
* 32091 525
s 32092
+ 238 261
* 32094 608
s 32095
= 32096 1
+ 17037 1457
s 32098
= 1 32083
+ 17334 1
+ 17333 1
s 32102
= 32101 32103
spec 11 17037 4359
spec 32104 1457 32105
refl 32080
law 32107
subst 32100 32080 32099 32106 32108
= 32096 193
* 32094 1
+ 249 266
= 32111 32112
+ 241 5
* 32114 1
+ 20705 59
= 32115 32116
all 32117
spec 80 261 4359
spec 32118 168 32119
spec 32113 525 32120
refl 32093
law 32122
subst 32110 32092 32098 32121 32123
subst 32097 32099 32080 32109 32124
s 5801
= 27674 32126
s 2623
= 1 32094
addS 261 17
law 32130
refl 32091
law 32132
subst 32129 32091 32128 32131 32133
= 241 193
+ 238 112
= 1 32136
refl 2623
law 32138
subst 32137 2623 127 4359 32139
refl 238
law 32141
subst 32135 127 2623 32140 32142
subst 29698 32128 32091 32134 32143
refl 27645
law 32145
subst 32127 238 32091 32144 32146
subst 32090 32093 32080 32125 32147
subst 32089 27645 32080 32148 32146
refl 32082
law 32150
subst 32088 32080 27645 32149 32151
+ 32062 32073
s 32153
+ 32064 32076
s 32155
= 32156 193
= 1 32084
* 32083 1
* 17334 1
* 17078 1
+ 32160 32161
= 32159 32162
+ 32033 5
* 32164 1
* 32033 1
+ 32166 59
= 32165 32167
all 32168
spec 80 17038 4359
spec 32169 1457 32170
spec 32163 32053 32171
refl 32081
law 32173
subst 32158 32081 32153 32172 32174
refl 32154
law 32176
subst 32157 32153 32081 32175 32177
addS 32062 32073
law 32179
subst 32079 32154 32082 32178 32180
subst 32079 32082 32058 32152 32181
+ 32064 193
= 32071 32183
= 1 32076
= 32076 1
* 168 26557
* 525 32052
* 32187 32188
* 608 32044
* 1 32190
= 32191 32069
* 261 32043
= 1 32193
= 32193 1
* 261 430
* 238 27341
= 32197 249
refl 32196
law 32199
subst 32198 430 525 4359 32200
+ 31714 3473
+ 9066 32202
+ 5 32203
= 1 32197
= 32197 1
+ 5 9066
* 30253 32207
* 29677 30121
= 32209 1
+ 32207 32202
+ 30121 1
+ 17 31423
= 32212 32213
spec 29451 9066 29452
spec 32214 32202 32215
* 51 32207
* 112 32207
+ 32217 32218
* 51 30121
* 127 30121
+ 32220 32221
= 32222 1
+ 32207 32218
+ 30121 32221
= 32225 32212
= 32221 1
+ 3473 31714
+ 1 17977
= 31395 32229
spec 15 3473 4359
spec 32230 31714 32231
* 112 9066
+ 148 32233
* 127 9067
+ 146 32235
= 32236 1
+ 3473 32233
+ 17977 32235
= 32239 31395
= 32235 1
* 5 1313
* 17 9064
= 32243 70
refl 32242
law 32245
subst 32244 1313 9067 14082 32246
* 3473 17
* 17977 1
* 17 3680
= 32249 32250
spec 14107 112 14108
spec 32251 17 32252
* 148 17
* 146 112
= 32255 3413
refl 32254
law 32257
subst 32256 148 3473 30812 32258
= 1 32255
* 146 1
* 127 70
= 32261 32262
spec 22819 5 22820
spec 32263 17 32264
subst 32260 32254 32233 32265 32258
subst 32241 32254 32248 32259 32266
subst 32241 32248 32242 32253 32267
subst 32241 32242 31714 32247 32268
refl 32238
law 32270
subst 32240 32233 31714 32269 32271
+ 1 32235
= 32236 32273
refl 32234
law 32275
subst 32274 148 3473 30812 32276
subst 32237 32238 32228 32272 32277
* 127 25
+ 146 3680
= 32279 32280
spec 5761 5 5762
spec 32281 9066 32282
subst 32227 32234 32228 32278 32283
subst 32227 32228 32202 32232 32284
refl 32224
law 32286
subst 32226 32218 32202 32285 32287
+ 1 32221
= 32222 32289
= 32220 1
* 51 9066
+ 357 32292
+ 15449 30857
= 32294 1
+ 5 32292
+ 17 30857
= 32297 25
spec 56 9066 4359
refl 32296
law 32300
subst 32298 32292 9066 32299 32301
+ 1 30857
= 32294 32303
refl 32293
law 32305
subst 32304 357 5 23158 32306
subst 32295 32296 32207 32302 32307
spec 30877 9066 30878
subst 32291 32293 32207 32308 32309
refl 32219
law 32311
subst 32290 32217 32207 32310 32312
subst 32223 32224 32211 32288 32313
spec 30972 32207 30973
subst 32210 32219 32211 32314 32315
subst 32210 32211 32204 32216 32316
* 30253 430
* 29677 27341
= 32319 30970
= 27341 1
* 31934 5
* 30253 17
= 32323 1
+ 357 69
+ 15449 1313
= 32326 1
+ 5 69
+ 17 1313
= 32329 25
refl 32328
law 32331
subst 32330 69 9066 25875 32332
= 32326 31739
refl 32325
law 32335
subst 32334 357 5 23158 32336
subst 32327 32328 32207 32333 32337
= 30951 30954
spec 21580 17 21581
spec 32339 5 32340
subst 32324 32325 32207 32338 32341
= 27341 14048
= 261 1
spec 12008 51 12009
= 1 30441
= 30441 1
= 30445 193
add0 17
law 32349
refl 31956
law 32351
subst 32348 20356 17 32350 32352
addS 17 0
law 32354
subst 32347 31956 168 32353 32355
refl 31952
law 32357
subst 32346 31952 168 32356 32358
subst 32344 31952 31934 32345 32359
refl 430
law 32361
subst 32343 168 31934 32360 32362
subst 32321 32322 32207 32342 32363
refl 32318
law 32365
subst 32320 430 32207 32364 32366
* 1 27341
= 32197 32368
subst 32369 261 30253 30456 32200
subst 32206 32318 32208 32367 32370
subst 32206 32208 32204 32317 32371
subst 32205 32196 32204 32372 32200
+ 5 3473
* 31934 32374
+ 17 17977
* 30253 32376
= 32377 1
+ 9066 31714
+ 32374 32379
+ 9067 31813
+ 32376 32381
= 32382 1
+ 3473 32379
+ 5 32384
+ 17977 32381
+ 17 32386
= 32387 25
= 32386 1
+ 9066 32228
+ 17977 31813
+ 9067 32391
= 32392 31423
refl 32390
law 32394
subst 32393 32228 32202 32232 32395
+ 17977 31423
+ 9067 31395
= 32397 32398
+ 3036 8
+ 3036 1
+ 5 32401
= 32400 32402
all 32403
spec 34 3473 4359
spec 32404 9066 32405
spec 32399 31714 32406
subst 32389 32390 32203 32396 32407
refl 32385
law 32409
subst 32388 32384 32203 32408 32410
+ 32376 1
+ 17 31395
= 32412 32413
spec 29451 3473 29452
spec 32414 32379 32415
subst 32383 32385 32204 32411 32416
* 51 32374
* 17 32374
+ 32418 32419
* 51 32376
* 112 32376
+ 32421 32422
= 32423 1
+ 32374 32419
+ 32376 32422
= 32426 32412
= 32422 1
+ 69 31849
* 112 17977
+ 1313 32430
= 32431 1
+ 9066 31849
+ 9067 32430
= 32434 31423
= 32430 1
* 9066 112
spec 25882 112 25883
* 1313 127
= 32439 14079
refl 31859
law 32441
subst 32440 69 9066 25875 32442
= 1 32439
spec 31757 112 31758
subst 32444 31859 31849 32445 32442
subst 32436 31859 32437 32443 32446
subst 32436 32437 31714 32438 32447
refl 32433
law 32449
subst 32435 31849 31714 32448 32450
+ 1 32430
= 32431 32452
refl 32429
law 32454
subst 32453 69 9066 25875 32455
subst 32432 32433 32379 32451 32456
* 112 25
+ 1313 1234
= 32458 32459
spec 30311 5 30312
spec 32460 3473 32461
subst 32428 32429 32379 32457 32462
refl 32425
law 32464
subst 32427 32419 32379 32463 32465
+ 1 32422
= 32423 32467
= 32421 1
+ 357 31519
* 51 17977
+ 15449 32471
= 32472 1
+ 5 31519
+ 17 32471
= 32475 25
spec 56 3473 4359
refl 32474
law 32478
subst 32476 31519 3473 32477 32479
+ 1 32471
= 32472 32481
refl 32470
law 32483
subst 32482 357 5 23158 32484
subst 32473 32474 32374 32480 32485
spec 30877 3473 30878
subst 32469 32470 32374 32486 32487
refl 32420
law 32489
subst 32468 32418 32374 32488 32490
subst 32424 32425 32380 32466 32491
spec 32339 32374 32340
subst 32378 32420 32380 32492 32493
subst 32378 32380 32204 32417 32494
* 31934 26557
* 30253 32043
= 32497 30951
= 32043 1
* 30253 5
* 29677 17
= 32501 1
+ 357 148
+ 15449 146
= 32504 1
+ 5 148
+ 17 146
= 32507 25
refl 32506
law 32509
subst 32508 148 3473 30812 32510
+ 1 146
= 32504 32512
refl 32503
law 32514
subst 32513 357 5 23158 32515
subst 32505 32506 32374 32511 32516
spec 30972 5 30973
subst 32502 32503 32374 32517 32518
= 32043 14048
refl 26557
law 32521
subst 32520 261 30253 30456 32522
subst 32499 32500 32374 32519 32523
refl 32496
law 32525
subst 32498 26557 32374 32524 32526
* 1 32043
= 32193 32528
refl 32187
law 32530
subst 32529 168 31934 32360 32531
subst 32195 32496 32375 32527 32532
subst 32195 32375 32204 32495 32533
subst 32195 32204 32196 32373 32534
subst 32195 32196 17037 32201 32535
subst 32194 32187 17037 32536 32531
* 17333 1
= 32538 32069
= 1 32190
= 32190 1
* 525 261
* 32542 17037
* 608 238
* 32544 17333
* 1 17333
= 32545 32546
spec 5802 261 5803
refl 32543
law 32549
subst 32547 32542 17037 32548 32550
= 1 32545
* 32544 1
* 608 249
= 32553 32554
spec 23271 261 23272
spec 32555 17037 32556
subst 32552 32543 32188 32557 32550
subst 32541 32543 32017 32551 32558
refl 32188
law 32560
subst 32540 32188 32017 32559 32561
refl 32018
law 32563
subst 32539 32017 32188 32562 32564
subst 32192 17037 32187 32537 32565
* 32043 1
* 17078 32567
* 32193 5800
= 32568 32569
* 27629 59
* 246 6633
= 32571 32572
all 32573
* 15363 59
* 1714 70
= 32575 32576
all 32577
all 32578
spec 1319 168 4359
spec 32579 525 32580
spec 32574 26557 32581
spec 32570 32052 32582
subst 32186 32189 32018 32566 32583
refl 32073
law 32585
subst 32185 32073 32018 32584 32586
refl 32067
law 32588
subst 32184 32018 32073 32587 32589
subst 32072 32075 32058 32182 32590
+ 32064 1
= 32065 32592
refl 32063
law 32594
subst 32593 32016 32019 4359 32595
subst 32066 32067 32058 32591 32596
+ 32045 1
* 17334 32598
+ 32064 32160
= 32599 32600
* 32033 8
+ 32034 32166
= 32602 32603
all 32604
spec 74 17038 4359
spec 32605 32053 32606
spec 32601 1 32607
subst 32061 32063 32058 32597 32608
mp 32059 32060 32609
intro 32610
mp 32051 32055 32611
intro 32612
mp 32042 4359 32613
intro 32614
gen 32615
mp 32022 32031 32616
intro 32617
dne 32618
mp 32015 4359 32619
intro 32620
gen 32621
mp 31917 32006 32622
intro 32623
dne 32624
mp 31914 4359 32625
intro 32626
gen 32627
mp 233 4359 32628
intro 32629
dne 32630
intro 32631
intro 32632
intro 32633
intro 32634
gen 32635
gen 32636
gen 32637
gen 32638
mp 1361 31904 32639
intro 32640
* 9064 69
= 32642 1
* 112 83
* 112 69
* 127 32645
= 32646 1
* 112 14093
* 146 148
= 1 32649
spec 32263 70 32264
refl 1315
law 32652
subst 32650 1315 32648 32651 32653
= 32646 3680
= 32645 1
* 17 148
= 1 32657
= 32657 1
= 32657 70
refl 14093
law 32661
subst 32660 70 14048 31472 32662
subst 32659 31847 31710 31868 32663
subst 32658 14093 31710 32664 32662
* 17 64
= 32233 1
* 1 69
= 32242 59
refl 32668
law 32670
subst 32669 69 9066 25875 32671
* 14048 5
spec 31466 5 31467
* 70 5
= 32254 14048
refl 32675
law 32677
subst 32676 70 14048 31472 32678
= 1 32254
spec 14106 5 31477
subst 32680 32675 32666 32681 32678
subst 32667 32675 32673 32679 32682
subst 32667 32673 32668 32674 32683
subst 32667 32668 31710 32672 32684
= 32645 1234
refl 83
law 32687
subst 32686 59 64 14071 32688
subst 32656 32666 31710 32685 32689
subst 32656 31710 14093 32665 32690
refl 32644
law 32692
subst 32655 83 14093 32691 32693
subst 32647 32648 1315 32654 32694
spec 30788 59 30789
subst 32643 32644 1315 32695 32696
gen 32697
gen 32698
gen 32699
gen 32700
mp 1320 32641 32701
intro 32702
spec 1302 1 4359
mp 1225 32704 4359
* 17 31361
s 32706
= 1741 32707
imp 32708 89
all 32709
imp 32710 89
s 59
* 6 32712
= 32713 1306
spec 32709 32712 4359
s 64
* 193 32716
* 1 1
* 1 32718
s 32719
= 32717 32720
subst 9966 5 193 4359 10003
* 6 5
s 32723
* 18394 32724
= 32725 1
+ 32718 32719
+ 32718 32727
+ 32718 32728
+ 1 32729
+ 1 32730
+ 1 32731
+ 51 32732
+ 51 32733
* 193 193
* 193 32735
s 32736
* 6 6
* 6 32738
s 32739
= 1 32740
= 32740 1
+ 32733 51
+ 1304 1305
+ 1304 32744
+ 1304 32745
+ 5 32746
+ 5 32747
+ 5 32748
+ 51 32749
+ 32750 51
= 32751 1
+ 32732 51
+ 51 32753
+ 32749 51
+ 51 32755
= 32756 356
= 32755 1
+ 51 32731
+ 1 32759
spec 30907 32731 30909
+ 32731 51
+ 1 32762
+ 32748 51
+ 5 32764
= 32765 8
= 32764 1
+ 51 32730
+ 1 32768
spec 30907 32730 30909
+ 32730 51
+ 1 32771
+ 32747 51
+ 5 32773
= 32774 8
= 32773 1
+ 51 32729
+ 1 32777
spec 30907 32729 30909
+ 32729 51
+ 1 32780
+ 32746 51
+ 5 32782
= 32783 8
= 32782 1
+ 51 32728
+ 32718 32786
+ 1304 356
+ 1304 1
+ 51 32789
= 32788 32790
+ 31361 8
+ 31361 1
+ 5 32793
= 32792 32794
all 32795
spec 34 32718 4359
spec 32796 51 32797
spec 32791 32728 32798
+ 32728 51
+ 32718 32800
+ 32745 51
+ 1304 32802
= 32803 32789
= 32802 1
+ 51 32727
+ 32718 32806
spec 32791 32727 32798
+ 32727 51
+ 32718 32809
+ 32744 51
+ 1304 32811
= 32812 32789
= 32811 1
+ 51 32719
+ 32718 32815
spec 32791 32719 32798
+ 32719 51
+ 32718 32818
+ 1305 51
+ 1304 32820
= 32821 32789
+ 1305 1
+ 1 1305
= 32823 32824
spec 15 32719 4359
spec 32825 51 32826
refl 32819
law 32828
subst 32822 32818 32815 32827 32829
+ 32744 1
+ 1304 32823
= 32831 32832
+ 31361 5
+ 32834 1
= 32835 32792
all 32836
spec 23 32718 4359
spec 32837 32719 32838
spec 32833 51 32839
subst 32814 32819 32816 32830 32840
subst 32814 32816 32806 32817 32841
refl 32810
law 32843
subst 32813 32809 32806 32842 32844
+ 32745 1
+ 1304 32831
= 32846 32847
spec 32837 32727 32838
spec 32848 51 32849
subst 32805 32810 32807 32845 32850
subst 32805 32807 32786 32808 32851
refl 32801
law 32853
subst 32804 32800 32786 32852 32854
+ 32746 1
+ 1304 32846
= 32856 32857
spec 32837 32728 32838
spec 32858 51 32859
subst 32785 32801 32787 32855 32860
subst 32785 32787 32777 32799 32861
refl 32781
law 32863
subst 32784 32780 32777 32862 32864
+ 32747 1
+ 5 32856
= 32866 32867
spec 22 32729 29492
spec 32868 51 32869
subst 32776 32781 32778 32865 32870
subst 32776 32778 32768 32779 32871
refl 32772
law 32873
subst 32775 32771 32768 32872 32874
+ 32748 1
+ 5 32866
= 32876 32877
spec 22 32730 29492
spec 32878 51 32879
subst 32767 32772 32769 32875 32880
subst 32767 32769 32759 32770 32881
refl 32763
law 32883
subst 32766 32762 32759 32882 32884
+ 32749 1
+ 5 32876
= 32886 32887
spec 22 32731 29492
spec 32888 51 32889
subst 32758 32763 32760 32885 32890
subst 32758 32760 32733 32761 32891
refl 32754
law 32893
subst 32757 32753 32733 32892 32894
+ 32750 1
+ 51 32886
= 32896 32897
spec 21234 32732 21235
spec 32898 51 32899
subst 32752 32754 32734 32895 32900
s 32733
= 1 32751
+ 32733 0
s 32904
+ 32750 0
s 32906
= 32907 193
add0 32733
law 32909
refl 32905
law 32911
subst 32908 32904 32733 32910 32912
addS 32733 0
law 32914
subst 32752 32905 32902 32913 32915
refl 32743
law 32917
subst 32903 32743 32902 32916 32918
= 32740 193
= 32739 1
+ 1 32718
+ 1 32922
+ 51 32923
* 356 32924
+ 5 1304
+ 5 32926
+ 51 32927
* 21230 32928
= 32929 1
+ 1 32728
+ 32924 32931
+ 5 32745
+ 32928 32933
= 32934 1
+ 32923 32931
+ 51 32936
+ 32927 32933
+ 51 32938
= 32939 356
= 32938 1
+ 32922 32931
+ 1 32942
+ 32926 32933
+ 5 32944
= 32945 8
= 32944 1
+ 32718 32931
+ 1 32948
+ 1304 32933
+ 5 32950
= 32951 8
+ 1304 8
+ 5 32789
= 32953 32954
spec 32796 1 32797
spec 32955 32728 32956
refl 32949
law 32958
subst 32952 32948 32730 32957 32959
+ 32926 1
= 32961 32954
spec 22 32718 29492
spec 32962 32931 32963
subst 32947 32949 32731 32960 32964
refl 32943
law 32966
subst 32946 32942 32731 32965 32967
+ 32927 1
+ 5 32961
= 32969 32970
spec 22 32922 29492
spec 32971 32931 32972
subst 32941 32943 32732 32968 32973
refl 32937
law 32975
subst 32940 32936 32732 32974 32976
+ 32928 1
+ 51 32969
= 32978 32979
spec 21234 32923 21235
spec 32980 32931 32981
subst 32935 32937 32733 32977 32982
* 51 32924
* 1 32924
+ 32984 32985
* 51 32928
* 5 32928
+ 32987 32988
= 32989 1
+ 32924 32985
+ 32928 32988
= 32992 32978
= 32988 1
* 1 32923
+ 52 32995
* 5 32927
+ 20584 32997
= 32998 1
+ 1 32995
+ 5 32997
= 33001 8
= 32997 1
* 1 32922
+ 32718 33004
* 5 32926
+ 1304 33006
= 33007 32789
* 5 8
+ 1304 59
= 33009 33010
spec 73 1 29590
spec 33011 32718 33012
refl 33005
law 33014
subst 33008 33004 32727 33013 33015
spec 33011 32922 33012
subst 33003 33005 32728 33016 33017
refl 33000
law 33019
subst 33002 32995 32728 33018 33020
+ 1 32997
= 32998 33022
refl 32996
law 33024
subst 33023 52 1 20587 33025
subst 32999 33000 32931 33021 33026
spec 29604 32923 29605
subst 32994 32996 32931 33027 33028
refl 32991
law 33030
subst 32993 32985 32931 33029 33031
+ 1 32988
= 32989 33033
= 32987 1
* 51 32923
+ 24461 33036
* 51 32927
+ 24461 33038
= 33039 1
+ 51 33036
+ 51 33038
= 33042 356
= 33038 1
* 51 32922
+ 55 33045
* 51 32926
+ 357 33047
= 33048 1
+ 1 33045
+ 5 33047
= 33051 8
= 33047 1
* 51 32718
+ 55 33054
* 51 1304
+ 357 33056
= 33057 1
+ 1 33054
+ 5 33056
= 33060 8
spec 56 32718 4359
refl 33059
law 33063
subst 33061 33054 32718 33062 33064
+ 1 33056
= 33057 33066
refl 33055
law 33068
subst 33067 55 1 23549 33069
subst 33058 33059 32922 33065 33070
spec 23000 1 23001
spec 22999 32718 33072
subst 33053 33055 32922 33071 33073
refl 33050
law 33075
subst 33052 33045 32922 33074 33076
+ 1 33047
= 33048 33078
refl 33046
law 33080
subst 33079 55 1 23549 33081
subst 33049 33050 32923 33077 33082
spec 22999 32922 33072
subst 33044 33046 32923 33083 33084
refl 33041
law 33086
subst 33043 33036 32923 33085 33087
+ 1 33038
= 33039 33089
refl 33037
law 33091
subst 33090 24461 51 24540 33092
subst 33040 33041 32924 33088 33093
spec 31537 32923 31538
subst 33035 33037 32924 33094 33095
refl 32986
law 33097
subst 33034 32984 32924 33096 33098
subst 32990 32991 32932 33032 33099
spec 21580 1 21581
spec 21579 32924 33101
subst 32930 32986 32932 33100 33102
subst 32930 32932 32733 32983 33103
* 356 32735
* 21230 32738
= 33106 21577
= 32738 1
* 356 356
* 21230 21230
= 33110 1
+ 356 32922
spec 21233 32922 31974
* 1 356
+ 31535 33114
* 51 21230
* 5 21230
+ 33116 33117
= 33118 1
+ 356 33114
+ 21230 33117
= 33121 21231
= 33117 1
+ 52 32718
+ 20584 1304
+ 1 1304
= 33125 33126
refl 33124
law 33128
subst 33127 52 1 20587 33129
spec 29604 1 29605
subst 33123 33124 32922 33130 33131
refl 33120
law 33133
subst 33122 33114 32922 33132 33134
+ 1 33117
= 33118 33136
= 33116 1
+ 24461 357
= 33139 1
+ 51 55
+ 51 357
= 33142 356
refl 33141
law 33144
subst 33143 55 1 23549 33145
+ 1 357
= 33139 33147
refl 31536
law 33149
subst 33148 24461 51 24540 33150
subst 33140 33141 356 33146 33151
spec 31537 1 31538
subst 33138 31536 356 33152 33153
refl 33115
law 33155
subst 33137 31535 356 33154 33156
subst 33119 33120 33112 33135 33157
spec 21579 356 33101
subst 33111 33115 33112 33158 33159
subst 33111 33112 32924 33113 33160
* 356 193
* 21230 6
= 33163 21577
refl 33162
law 33165
subst 33164 193 356 31995 33166
* 1 6
= 32738 33168
refl 32735
law 33170
subst 33169 193 356 31995 33171
subst 33108 33162 33109 33167 33172
subst 33108 33109 32924 33161 33173
refl 33105
law 33175
subst 33107 32735 32924 33174 33176
* 1 32738
= 32739 33178
refl 32736
law 33180
subst 33179 193 356 31995 33181
subst 32921 33105 32925 33177 33182
subst 32921 32925 32733 33104 33183
refl 32737
law 33185
subst 32920 32736 32733 33184 33186
subst 32742 32902 32743 32919 33187
subst 32742 32743 32734 32901 33188
subst 32741 32737 32734 33189 33186
+ 51 356
+ 51 32922
* 33191 33192
+ 51 21230
+ 51 32926
* 33194 33195
= 33196 1
+ 1 32931
+ 51 33198
+ 33192 33199
+ 5 32933
+ 51 33201
+ 33195 33202
= 33203 1
+ 32922 33199
+ 51 33205
+ 32926 33202
+ 51 33207
= 33208 356
= 33207 1
+ 32718 33199
+ 1 33211
+ 1304 33202
+ 5 33213
= 33214 8
= 33213 1
+ 32718 33198
+ 51 33217
+ 1304 33201
+ 51 33219
= 33220 356
= 33219 1
spec 32955 32931 32956
subst 33222 32949 32731 32960 33223
refl 33218
law 33225
subst 33221 33217 32731 33224 33226
spec 32791 33198 32798
subst 33216 33218 32759 33227 33228
refl 33212
law 33230
subst 33215 33211 32759 33229 33231
spec 32962 33199 32963
subst 33210 33212 32760 33232 33233
subst 33210 32760 32733 32761 33234
refl 33206
law 33236
subst 33209 33205 32733 33235 33237
+ 33195 1
+ 51 32961
= 33239 33240
spec 21234 32922 21235
spec 33241 33199 33242
subst 33204 33206 32734 33238 33243
* 51 33192
* 356 33192
+ 33245 33246
* 51 33195
* 21230 33195
+ 33248 33249
= 33250 1
+ 33192 33246
+ 33195 33249
= 33253 33239
= 33249 1
+ 1 32727
+ 33192 33256
+ 5 32744
+ 33195 33258
= 33259 1
+ 32922 33256
+ 51 33261
+ 32926 33258
+ 51 33263
= 33264 356
= 33263 1
+ 32718 33256
+ 1 33267
+ 1304 33258
+ 5 33269
= 33270 8
spec 32955 32727 32956
refl 33268
law 33273
subst 33271 33267 32931 33272 33274
spec 32962 33256 32963
subst 33266 33268 33198 33275 33276
refl 33262
law 33278
subst 33265 33261 33198 33277 33279
spec 33241 33256 33242
subst 33260 33262 33199 33280 33281
* 1 33192
+ 33245 33283
* 5 33195
+ 33248 33285
= 33286 1
+ 33192 33283
+ 33195 33285
= 33289 33239
= 33285 1
+ 52 33004
+ 20584 33006
= 33293 1
+ 1 33004
+ 5 33006
= 33296 8
refl 33295
law 33298
subst 33297 33004 32727 33013 33299
+ 1 33006
= 33293 33301
refl 33292
law 33303
subst 33302 52 1 20587 33304
subst 33294 33295 33256 33300 33305
spec 29604 32922 29605
subst 33291 33292 33256 33306 33307
refl 33288
law 33309
subst 33290 33283 33256 33308 33310
+ 1 33285
= 33286 33312
= 33248 1
+ 24461 33045
+ 24461 33047
= 33316 1
+ 51 33045
+ 51 33047
= 33319 356
refl 33318
law 33321
subst 33320 33045 32922 33074 33322
= 33316 33078
refl 33315
law 33325
subst 33324 24461 51 24540 33326
subst 33317 33318 33192 33323 33327
spec 31537 32922 31538
subst 33314 33315 33192 33328 33329
refl 33284
law 33331
subst 33313 33245 33192 33330 33332
subst 33287 33288 33257 33311 33333
spec 21579 33192 33101
subst 33255 33284 33257 33334 33335
subst 33255 33257 33199 33282 33336
refl 33252
law 33338
subst 33254 33246 33199 33337 33339
+ 1 33249
= 33250 33341
refl 33247
law 33343
subst 33342 33245 33192 33330 33344
subst 33251 33252 33200 33340 33345
* 33194 1
+ 55 21577
= 33347 33348
spec 21580 356 21581
spec 33349 33192 33350
subst 33197 33247 33200 33346 33351
subst 33197 33200 32734 33244 33352
* 193 1
s 33354
* 33191 33355
* 33194 32724
= 33357 33347
= 32724 1
+ 32922 51
+ 32926 51
= 33361 1
+ 51 32718
+ 1 33363
spec 30907 32718 30909
+ 32718 51
+ 1 33366
+ 1304 51
+ 5 33368
= 33369 8
= 32789 33126
spec 15 32718 4359
spec 33371 51 33372
refl 33367
law 33374
subst 33370 33366 33363 33373 33375
spec 32962 51 32963
subst 33362 33367 33364 33376 33377
subst 33362 33364 33192 33365 33378
s 32922
= 1 33361
+ 32922 0
s 33382
+ 32926 0
s 33384
= 33385 193
add0 32922
law 33387
refl 33383
law 33389
subst 33386 33382 32922 33388 33390
addS 32922 0
law 33392
subst 33362 33383 33380 33391 33393
refl 33360
law 33395
subst 33381 33360 33380 33394 33396
= 32724 193
= 32723 1
* 356 1
* 21230 5
= 33401 1
+ 55 32718
+ 357 1304
= 33404 33126
refl 33403
law 33406
subst 33405 55 1 23549 33407
spec 21579 1 33101
subst 33402 33403 32922 33408 33409
= 32723 64
refl 33354
law 33412
subst 33411 193 356 31995 33413
subst 33399 33400 32922 33410 33414
refl 33355
law 33416
subst 33398 33354 32922 33415 33417
subst 33359 33380 33360 33397 33418
subst 33359 33360 33192 33379 33419
refl 33356
law 33421
subst 33358 33355 33192 33420 33422
* 1 32724
= 32725 33424
s 193
= 18394 1
+ 356 51
+ 21230 51
= 33429 1
+ 51 24566
+ 51 31950
= 33432 356
refl 33431
law 33434
subst 33433 24566 356 31979 33435
spec 21233 51 31974
subst 33430 33431 33191 33436 33437
s 356
= 1 33429
+ 356 0
s 33441
+ 21230 0
s 33443
= 33444 193
add0 356
law 33446
refl 33442
law 33448
subst 33445 33441 356 33447 33449
addS 356 0
law 33451
subst 33430 33442 33439 33450 33452
refl 33428
law 33454
subst 33440 33428 33439 33453 33455
= 18394 193
refl 33426
law 33458
subst 33457 193 356 31995 33459
subst 33427 33439 33428 33456 33460
subst 33427 33428 33191 33438 33461
* 33426 33355
refl 33463
law 33464
subst 33425 33426 33191 33462 33465
subst 32726 33356 33193 33423 33466
subst 32726 33193 32734 33353 33467
subst 32726 32734 32737 33190 33468
subst 32721 193 5 32722 33469
mp 32714 32715 33470
intro 33471
mp 32711 4359 33472
intro 33473
gen 33474
mp 196 32705 33475
intro 33476
dne 33477
intro 33478
gen 33479
mp 1312 32703 33480
intro 33481
spec 25794 1 25795
mp 1225 33483 4359
mp 18801 33484 18843
intro 33485
mp 192 18855 33486
intro 33487
gen 33488
mp 1303 33482 33489
intro 33490
imp 316 89
all 33492
+ 1415 5
= 33494 17
imp 33495 89
all 33496
imp 33497 89
imp 33498 89
imp 340 33499
imp 33500 89
imp 33501 89
all 33502
imp 33503 89
* 193 5
spec 1289 33505 4359
spec 33504 17 33506
imp 348 89
all 33508
imp 33509 89
spec 33508 1 4359
= 33494 240
imp 33512 89
all 33513
imp 33514 89
imp 33515 89
imp 340 33516
imp 33517 89
imp 33518 348
* 1341 1
+ 33520 5
= 33521 525
imp 33522 89
all 33523
imp 33524 89
imp 33525 89
imp 16808 33526
imp 33527 89
imp 33528 16817
all 33529
= 309 608
imp 33531 89
all 33532
imp 33533 89
imp 33534 89
imp 298 33535
imp 33536 89
= 608 300
imp 33538 89
all 33539
imp 33540 89
imp 33541 89
imp 298 33542
imp 33543 89
imp 33537 33544
all 33545
all 33546
spec 1294 112 4359
spec 33547 17 33548
spec 33530 5 33549
spec 33519 1 33550
mp 316 33551 4359
mp 307 33511 33552
intro 33553
mp 33510 4359 33554
intro 33555
gen 33556
mp 33493 33507 33557
intro 33558
dne 33559
gen 33560
gen 33561
gen 33562
mp 1301 33491 33563
intro 33564
mp 298 4359 4359
intro 33566
intro 33567
mp 315 4359 33568
intro 33569
dne 33570
mp 298 4359 33571
mp 313 4359 4359
intro 33573
intro 33574
mp 315 4359 33575
intro 33576
dne 33577
spec 331 1 4359
+ 28976 17
= 33580 42
= 1415 328
spec 66 294 4359
spec 33582 1 33583
refl 309
law 33585
subst 33581 308 299 33584 33586
= 1 33580
subst 33588 309 127 4359 33586
subst 5723 309 300 33587 33589
mp 301 33579 33590
intro 33591
mp 333 4359 33592
intro 33593
gen 33594
mp 312 33578 33595
intro 33596
dne 33597
mp 304 33572 33598
intro 33599
intro 33600
gen 33601
gen 33602
gen 33603
gen 33604
mp 1295 33565 33605
intro 33606
= 279 168
imp 33608 89
all 33609
imp 33610 89
imp 33611 89
imp 278 33612
imp 33613 89
imp 33614 89
all 33615
imp 33616 89
imp 1288 33617
all 33618
= 7 168
imp 33620 89
all 33621
imp 33622 89
+ 1741 5
= 33624 0
imp 33625 89
all 33626
imp 33627 89
imp 33628 89
imp 33623 33629
imp 33630 89
imp 33631 89
all 33632
imp 33633 89
ind 1288
+ 58 0
= 33636 0
imp 33637 89
all 33638
imp 33639 89
imp 33640 89
imp 1216 33641
imp 33642 89
spec 33632 0 4359
mp 1216 4359 31919
* 193 0
+ 33646 0
= 33647 0
spec 33638 0 4359
* 6 0
+ 33650 0
= 33651 1
mul0 193
law 33653
add0 33646
law 33655
subst 33652 33646 0 33654 33656
mp 33648 33649 33657
intro 33658
mp 33640 33645 33659
intro 33660
mp 33643 33644 33661
intro 33662
mp 33634 33635 33663
+ 249 5
= 33665 261
imp 33666 89
all 33667
imp 33668 89
imp 33669 89
imp 20152 33670
imp 33671 89
imp 33672 89
all 33673
imp 33674 89
mp 1282 4359 4359
intro 33676
intro 33677
mp 1284 4359 33678
intro 33679
dne 33680
+ 20705 5
= 33682 238
imp 33683 89
all 33684
imp 33685 89
imp 33686 89
imp 392 33687
imp 33688 89
imp 33689 89
all 33690
imp 33691 89
= 6 261
imp 33693 89
= 18110 238
imp 33695 89
all 33696
imp 33697 89
+ 249 168
= 33699 261
imp 33700 89
all 33701
imp 33702 89
imp 33703 89
imp 33698 33704
imp 33705 89
spec 33690 6 4359
imp 31949 89
imp 33708 19400
imp 15559 33709
spec 210 6 4359
spec 33710 261 33711
mp 28295 33712 4359
mp 33694 33713 4359
mp 33698 4359 33714
+ 266 6
= 33716 168
spec 33701 1 4359
+ 246 168
= 33719 1
s 279
+ 246 17
s 33722
= 33723 193
refl 33721
law 33725
subst 33724 279 17 4359 33726
addS 266 5
law 33728
subst 33720 33721 168 33727 33729
mp 33717 33718 33730
intro 33731
mp 33703 33715 33732
intro 33733
mp 33706 33707 33734
intro 33735
mp 33692 4359 33736
intro 33737
+ 249 0
= 33739 261
imp 33740 89
all 33741
imp 33742 89
imp 33743 89
imp 26931 33744
imp 33745 89
spec 33690 0 4359
spec 1216 112 4359
mp 26931 4359 33748
* 261 193
+ 33750 0
= 33751 168
spec 33741 193 4359
* 238 6
+ 33754 0
= 33755 1
+ 266 261
+ 246 238
= 33758 1
+ 64 1
+ 64 168
= 33760 33761
= 1 238
= 1 168
refl 6
law 33765
subst 33764 6 261 4359 33766
refl 261
law 33768
subst 33763 261 6 33767 33769
+ 58 6
refl 33771
law 33772
subst 33762 6 261 33770 33773
subst 33759 33716 168 33730 33774
mulS 261 1
law 33776
add0 33750
law 33778
subst 33756 33750 33757 33777 33779
subst 33756 33757 168 33775 33780
mp 33752 33753 33781
intro 33782
mp 33743 33749 33783
intro 33784
mp 33746 33747 33785
intro 33786
mp 33692 4359 33787
intro 33788
mp 33694 33738 33789
intro 33790
dne 33791
mp 33692 4359 33792
intro 33793
gen 33794
mp 1281 33681 33795
intro 33796
dne 33797
intro 33798
mp 278 4359 4359
intro 33800
intro 33801
mp 1284 4359 33802
intro 33803
dne 33804
mp 278 33799 33805
mp 33675 4359 33806
intro 33807
gen 33808
mp 1287 4359 33809
intro 33810
dne 33811
intro 33812
gen 33813
mp 33619 33664 33814
gen 33815
mp 1290 33607 33816
intro 33817
imp 19405 1264
imp 1225 33819
all 33820
imp 33821 1268
imp 33822 89
imp 33823 89
imp 1225 33824
imp 33825 89
imp 33826 89
all 33827
imp 33828 89
imp 1276 33829
all 33830
imp 18774 1264
imp 1225 33832
all 33833
imp 33834 200
imp 33835 89
imp 33836 89
imp 1225 33837
imp 33838 89
imp 33839 89
all 33840
imp 33841 89
ind 1276
= 59 168
imp 33844 89
all 33845
imp 33846 89
imp 18774 33847
imp 1225 33848
all 33849
imp 102 89
imp 33850 33851
imp 33852 89
imp 33853 89
imp 1216 33854
imp 33855 89
spec 33840 193 4359
= 356 0
imp 33858 89
all 33859
imp 33860 89
spec 181 0 4359
imp 108 1225
imp 1221 33863
all 33864
spec 125 51 4359
spec 33865 1 33866
spec 33864 0 33867
mp 1225 33868 4359
mp 18774 33869 4359
mp 33861 33862 33870
intro 33871
dne 33872
intro 33873
intro 33874
gen 33875
mp 33850 4359 33876
mp 102 33877 28875
intro 33878
mp 33853 33645 33879
intro 33880
mp 33856 33857 33881
intro 33882
mp 33842 33843 33883
= 8 238
imp 33885 89
all 33886
imp 33887 89
imp 33888 1264
imp 1225 33889
all 33890
imp 1504 89
imp 33891 33892
imp 33893 89
imp 33894 89
imp 1225 33895
imp 33896 89
imp 33897 89
all 33898
imp 33899 89
* 5 168
= 356 33901
imp 33902 89
all 33903
imp 33904 89
* 17 261
= 59 33906
imp 33907 89
all 33908
imp 33909 89
imp 19405 33910
imp 1225 33911
all 33912
= 113 33901
imp 33914 89
all 33915
imp 33916 89
imp 33917 89
imp 33913 33918
imp 33919 89
imp 33920 89
imp 33905 33921
imp 33922 89
spec 33898 33168 4359
= 356 168
imp 33925 89
all 33926
imp 33927 89
spec 1232 1 4359
spec 1231 6 33929
mp 1225 33930 4359
spec 1216 5 4359
mp 33928 33931 33932
mp 33905 4359 33933
imp 33764 89
= 70 112
imp 33936 89
all 33937
imp 33938 89
= 70 148
imp 33940 89
all 33941
imp 33942 89
imp 33939 33943
spec 1245 1 4359
spec 1244 5 33945
spec 33944 168 33946
imp 1328 1376
imp 1225 33948
spec 33949 1 4359
mp 1225 33950 4359
spec 1247 17 17484
spec 209 168 17482
mp 19405 33953 4359
mp 33935 33954 4359
mp 278 33952 33955
mp 1260 33951 33956
mp 1264 33947 33957
mp 33910 4359 33958
intro 33959
= 64 33901
spec 33908 5 4359
= 14048 33906
subst 4322 1 168 4359 4365
* 1 261
= 266 33965
spec 66 168 4359
spec 33966 5 33967
subst 33963 168 1 33964 33968
mp 33961 33962 33969
intro 33970
mp 33910 4359 33971
intro 33972
mp 33935 33960 33973
intro 33974
dne 33975
intro 33976
intro 33977
gen 33978
mp 33913 4359 33979
= 8 33901
imp 33981 89
all 33982
imp 33983 89
spec 28088 1 28089
spec 29033 33168 33985
mp 121 33986 4359
spec 1255 1 4359
spec 1254 6 33988
mp 33928 33989 33932
mp 33984 33987 33990
mp 33917 33980 33991
intro 33992
mp 33920 33934 33993
intro 33994
mp 33923 33924 33995
intro 33996
intro 33997
mp 121 4359 4359
intro 33999
intro 34000
mp 1269 4359 34001
intro 34002
dne 34003
mp 121 33998 34004
intro 34005
mp 1267 4359 4359
intro 34007
intro 34008
mp 1269 4359 34009
intro 34010
dne 34011
mp 1267 34006 34012
intro 34013
mp 1270 4359 4359
intro 34015
intro 34016
mp 1272 4359 34017
intro 34018
dne 34019
mp 1270 34014 34020
intro 34021
mp 1272 4359 28256
intro 34023
dne 34024
mp 1225 34022 34025
intro 34026
mp 1273 34027 4359
mp 33900 4359 34028
intro 34029
gen 34030
mp 1275 4359 34031
intro 34032
dne 34033
intro 34034
gen 34035
mp 33831 33884 34036
gen 34037
mp 1278 33818 34038
intro 34039
+ 29544 1
= 34041 69
imp 34042 89
all 34043
imp 34044 89
= 25 29544
imp 34046 89
all 34047
imp 34048 89
= 113 5742
imp 34050 89
all 34051
imp 34052 89
+ 5742 1
= 34054 5
imp 34055 89
all 34056
imp 34057 89
imp 34058 121
imp 34053 34059
spec 29034 20584 29035
spec 34060 59 34061
= 5 20584
imp 6008 121
spec 110 5 4359
spec 34064 20584 34065
= 1 29544
refl 20584
law 34068
subst 34067 20584 5 29562 34069
mp 34063 34066 34070
mp 34049 34062 34071
= 34054 148
imp 34073 89
all 34074
imp 34075 89
imp 1225 34076
imp 19888 34077
= 147 30308
imp 34079 89
all 34080
imp 34081 89
imp 108 34082
imp 19944 34083
all 34084
= 402 112
imp 34086 89
all 34087
imp 34088 89
+ 21531 1
= 34090 148
imp 34091 89
all 34092
imp 34093 89
imp 108 34094
imp 34089 34095
all 34096
all 34097
spec 157 5 4359
spec 34098 5 34099
spec 34085 51 34100
spec 34078 1 34101
mp 20326 34102 28289
mp 1225 34103 4359
mp 34045 34072 34104
intro 34105
gen 34106
gen 34107
mp 1256 34040 34108
intro 34109
+ 31952 1
= 34111 31950
imp 34112 89
all 34113
imp 34114 89
= 11890 18
imp 34116 89
all 34117
imp 34118 89
imp 34119 29031
all 34120
spec 166 5 4359
spec 34121 1 34122
spec 164 51 34123
= 169 31950
imp 34125 89
all 34126
imp 34127 89
= 34111 168
imp 34129 89
all 34130
imp 34131 89
+ 30441 1
= 34133 261
imp 34134 89
all 34135
imp 34136 89
= 34133 5
imp 34138 89
all 34139
imp 34140 89
imp 15559 34141
imp 34137 34142
+ 29699 1
= 34144 17
imp 34145 89
all 34146
imp 34147 89
= 34144 5
imp 34149 89
all 34150
imp 34151 89
imp 108 34152
imp 34148 34153
all 34154
spec 125 31950 4359
spec 34155 6 34156
spec 34143 24566 34157
= 31950 6
imp 31954 34141
spec 110 31950 4359
spec 34160 6 34161
subst 33764 6 21230 31967 33766
subst 31954 21230 6 34163 31951
mp 34159 34162 34164
mp 34132 34158 34165
= 7 31950
imp 34167 89
all 34168
imp 34169 89
= 372 168
imp 34171 89
all 34172
imp 34173 89
imp 186 15559
imp 34174 34175
spec 15568 193 15569
spec 34176 24566 34177
mp 173 34178 4359
= 193 24566
imp 31977 186
spec 110 193 4359
spec 34181 24566 34182
subst 31980 24566 356 31979 31993
subst 31977 356 24566 34184 31995
mp 34180 34183 34185
mp 34170 34179 34186
mp 34128 34166 34187
mp 34115 34124 34188
intro 34189
gen 34190
gen 34191
mp 1249 34110 34192
intro 34193
= 3680 1313
imp 34195 89
all 34196
imp 34197 89
* 112 64
= 34199 69
spec 34196 64 4359
* 127 9066
= 34202 1
* 1234 5
* 30308 17
= 34205 14048
refl 34204
law 34207
subst 34206 1234 17 4359 34208
= 1 34205
spec 22819 1 22820
spec 30343 5 34211
subst 34210 34204 34199 34212 34208
subst 34203 34204 69 34209 34213
mp 34200 34201 34214
intro 34215
mp 34198 4359 34216
intro 34217
gen 34218
mp 1237 4359 34219
intro 34220
dne 34221
intro 34222
gen 34223
gen 34224
gen 34225
mp 1246 34194 34226
intro 34227
+ 24461 1
= 34229 69
imp 34230 89
all 34231
imp 34232 89
= 356 24461
imp 34234 89
all 34235
imp 34236 89
= 34229 5
imp 34238 89
all 34239
imp 34240 89
imp 34241 1225
imp 34237 34242
spec 33865 24461 33866
spec 34243 59 34244
= 51 24461
imp 9896 1225
spec 110 51 4359
spec 34247 24461 34248
= 1 24461
refl 24461
law 34251
subst 34250 24461 51 24540 34252
mp 34246 34249 34253
mp 34237 34245 34254
= 34229 148
imp 34256 89
all 34257
imp 34258 89
imp 1225 34259
imp 1438 34260
= 29091 30308
imp 34262 89
all 34263
imp 34264 89
imp 108 34265
imp 1324 34266
all 34267
spec 29106 5 29107
spec 34268 51 34269
spec 34261 1 34270
mp 1221 34271 4359
mp 1225 34272 4359
mp 34233 34255 34273
intro 34274
intro 34275
gen 34276
gen 34277
mp 1233 34228 34278
intro 34279
imp 97 1216
spec 175 0 4359
spec 34281 1 34282
mp 97 34283 18807
gen 34284
mp 1217 34280 34285
intro 34286
= 51 441
imp 34288 89
all 34289
imp 34290 89
imp 34291 89
imp 439 34292
imp 34293 89
imp 24432 34294
imp 1197 34295
all 34296
all 34297
imp 34298 24451
imp 34299 89
imp 34300 89
imp 24425 34301
imp 34302 89
imp 34303 89
all 34304
imp 34305 89
spec 1210 51 4359
= 432 24494
imp 34308 89
all 34309
imp 34310 89
+ 24499 430
= 51 34312
imp 34313 89
all 34314
imp 34315 89
imp 34316 89
imp 34311 34317
imp 34318 89
imp 24490 34319
imp 1197 34320
all 34321
all 34322
imp 34323 24512
imp 34324 89
imp 34325 89
imp 24475 34326
imp 34327 89
spec 34304 51 4359
mp 34323 4359 24607
mp 24475 34330 24584
intro 34331
mp 34325 24585 34332
intro 34333
mp 34328 34329 34334
intro 34335
mp 34306 34307 34336
intro 34337
mp 1212 34287 34338
intro 34339
imp 204 89
spec 236 1 4359
spec 235 5 34342
mp 34341 34343 4359
mp 186 4359 34344
intro 34345
dne 34346
intro 34347
gen 34348
gen 34349
mp 1193 34340 34350
intro 34351
spec 25300 0 25343
mp 1046 34353 4359
mp 371 34354 4359
intro 34355
mp 1173 4359 4359
intro 34357
intro 34358
mp 1175 4359 34359
intro 34360
dne 34361
mp 1173 34356 34362
intro 34363
mp 1175 4359 25350
intro 34365
dne 34366
mp 1046 34364 34367
intro 34368
mp 1176 4359 4359
intro 34370
intro 34371
mp 1178 4359 34372
intro 34373
dne 34374
mp 1176 34369 34375
intro 34376
mp 1178 4359 17793
intro 34378
dne 34379
mp 371 34377 34380
intro 34381
mp 1179 34382 4359
mp 3348 4359 34383
intro 34384
gen 34385
mp 1181 4359 34386
intro 34387
dne 34388
mp 400 4359 34389
intro 34390
gen 34391
mp 1184 4359 34392
intro 34393
dne 34394
intro 34395
gen 34396
gen 34397
gen 34398
mp 1189 34352 34399
intro 34400
imp 7835 89
imp 7993 8333
imp 34403 89
imp 34404 89
imp 7895 34405
imp 34406 89
imp 34407 89
all 34408
imp 34409 89
imp 34410 89
all 34411
imp 34412 89
= 169 15723
imp 34414 89
all 34415
imp 34416 89
+ 15728 17
= 127 34418
imp 34419 89
all 34420
imp 34421 89
imp 34422 89
imp 34417 34423
imp 34424 89
= 651 15619
imp 34426 89
all 34427
imp 34428 89
+ 15624 18
= 127 34430
imp 34431 89
all 34432
imp 34433 89
imp 34434 89
imp 34429 34435
imp 34436 89
imp 34437 89
imp 7993 34438
imp 34439 89
imp 34440 89
imp 34425 34441
imp 34442 89
imp 34443 89
all 34444
imp 34445 89
imp 34446 89
all 34447
= 239 238
imp 34449 89
all 34450
imp 34451 89
spec 680 112 4359
spec 92 261 4359
mp 34452 34453 34454
imp 8331 10672
imp 34456 89
imp 34457 89
imp 8233 34458
imp 34459 89
imp 34460 89
all 34461
imp 34462 89
imp 34463 89
all 34464
imp 34465 89
imp 8522 11214
imp 34467 89
imp 34468 89
imp 8424 34469
imp 34470 89
imp 34471 89
all 34472
imp 34473 89
imp 34474 89
all 34475
imp 34476 89
imp 1885 8222
imp 34478 89
imp 34479 89
imp 371 34480
imp 34481 89
imp 34482 89
all 34483
imp 34484 89
imp 34485 89
all 34486
imp 34487 89
= 240 25
imp 34489 89
imp 8331 34490
imp 34491 89
imp 34492 89
imp 34488 34493
imp 34494 89
imp 34495 89
all 34496
imp 34497 89
spec 34475 5 4359
spec 34496 1 4359
= 240 364
imp 34501 89
all 34502
imp 34503 89
imp 34504 89
imp 362 34505
imp 34506 89
= 240 617
imp 34508 89
all 34509
imp 34510 89
imp 34511 89
imp 615 34512
imp 34513 89
= 407 660
imp 34515 89
all 34516
imp 34517 89
imp 34518 89
imp 658 34519
imp 34520 89
imp 34521 89
imp 7714 34522
imp 34523 89
imp 34524 89
imp 18522 34525
imp 34526 89
imp 34527 89
all 34528
imp 34529 89
imp 34530 89
all 34531
imp 34532 89
imp 7706 34533
all 34534
imp 34535 89
imp 34514 34536
imp 34537 89
imp 34538 89
imp 34507 34539
imp 34540 89
imp 34541 89
all 34542
imp 34543 89
spec 7893 112 4359
imp 820 17067
imp 34546 89
imp 34547 89
imp 17051 34548
imp 34549 89
imp 34550 89
all 34551
imp 34552 89
imp 34553 89
all 34554
imp 34555 89
imp 709 34556
all 34557
imp 34558 89
imp 34425 34559
imp 34560 89
imp 34561 89
imp 16991 34562
imp 34563 89
spec 34542 17 4359
mp 16991 4359 4359
mp 34425 4359 4359
imp 7714 17108
imp 34568 89
imp 34569 89
imp 17092 34570
imp 34571 89
imp 34572 89
all 34573
imp 34574 89
imp 34575 89
all 34576
imp 34577 89
imp 8359 34578
spec 34579 1 4359
imp 15555 186
imp 521 34581
spec 24396 525 24397
spec 34582 526 34583
mp 709 34584 4359
mp 15547 34585 15573
mp 3711 34580 34586
intro 34587
gen 34588
mp 34558 34567 34589
intro 34590
mp 34561 34566 34591
intro 34592
mp 34564 34565 34593
intro 34594
mp 34544 34545 34595
intro 34596
mp 7895 4359 34597
mp 7993 4359 4359
= 3488 15648
imp 34600 89
all 34601
imp 34602 89
+ 15653 525
= 240 34604
imp 34605 89
all 34606
imp 34607 89
imp 34608 89
imp 34603 34609
imp 34610 89
imp 15673 5723
imp 34611 34612
* 3481 240
s 34614
= 169 34615
imp 34616 89
all 34617
imp 34618 89
* 1 34615
+ 34620 17
= 525 34621
imp 34622 89
all 34623
imp 34624 89
imp 34625 89
imp 34619 34626
imp 34627 89
= 7 34615
imp 34629 89
all 34630
imp 34631 89
+ 34620 5
= 525 34633
imp 34634 89
all 34635
imp 34636 89
imp 34637 89
imp 34632 34638
imp 34639 89
imp 34640 104
imp 34628 34641
all 34642
spec 18515 241 18536
spec 34643 127 34644
spec 34613 8 34645
mp 15632 34646 4359
mp 34437 34647 4359
mp 8332 34599 34648
intro 34649
mp 34404 34598 34650
intro 34651
mp 34407 34500 34652
intro 34653
mp 34498 34499 34654
intro 34655
intro 34656
mp 34437 4359 4359
intro 34658
intro 34659
mp 34439 4359 34660
intro 34661
dne 34662
mp 34437 34657 34663
intro 34664
intro 34599
intro 34666
mp 34439 4359 34667
intro 34668
dne 34669
mp 7993 34665 34670
intro 34671
mp 34440 4359 4359
intro 34673
intro 34674
mp 34442 4359 34675
intro 34676
dne 34677
mp 34440 34672 34678
intro 34679
intro 34567
intro 34681
mp 34442 4359 34682
intro 34683
dne 34684
mp 34425 34680 34685
intro 34686
mp 34443 34687 4359
mp 34477 4359 34688
intro 34689
gen 34690
mp 34445 4359 34691
intro 34692
dne 34693
mp 34466 4359 34694
intro 34695
gen 34696
mp 34448 34455 34697
intro 34698
dne 34699
intro 34700
mp 681 4359 4359
intro 34702
intro 34703
mp 683 4359 34704
intro 34705
dne 34706
mp 681 34701 34707
intro 34708
mp 683 4359 15772
intro 34710
dne 34711
mp 388 34709 34712
intro 34713
mp 684 4359 4359
intro 34715
intro 34716
mp 686 4359 34717
intro 34718
dne 34719
mp 684 34714 34720
intro 34721
mp 686 4359 17793
intro 34723
dne 34724
mp 371 34722 34725
intro 34726
mp 687 34727 4359
mp 34413 4359 34728
intro 34729
gen 34730
mp 689 4359 34731
intro 34732
dne 34733
mp 34402 4359 34734
intro 34735
gen 34736
mp 692 4359 34737
intro 34738
dne 34739
intro 34740
gen 34741
gen 34742
gen 34743
gen 34744
mp 1034 34401 34745
intro 34746
+ 1415 17
= 34748 240
imp 34749 89
all 34750
imp 34751 89
imp 34752 89
imp 327 34753
imp 34754 89
+ 29132 112
= 34756 525
imp 34757 89
all 34758
imp 34759 89
imp 34760 89
imp 17291 34761
imp 34762 89
+ 29132 5
= 34764 525
imp 34765 89
all 34766
imp 34767 89
imp 34768 89
imp 17351 34769
imp 34770 89
imp 34771 6008
imp 34763 34772
+ 29144 17
= 34774 608
imp 34775 89
all 34776
imp 34777 89
imp 34778 89
imp 17195 34779
imp 34780 89
= 7 17191
imp 34782 89
all 34783
imp 34784 89
+ 29144 5
= 34786 608
imp 34787 89
all 34788
imp 34789 89
imp 34790 89
imp 34785 34791
imp 34792 89
imp 34793 104
imp 34781 34794
all 34795
= 267 407
imp 34797 89
all 34798
imp 34799 89
imp 34800 89
imp 265 34801
imp 34802 89
= 279 407
imp 34804 89
all 34805
imp 34806 89
imp 34807 89
imp 278 34808
imp 34809 89
imp 34810 104
imp 34803 34811
all 34812
all 34813
spec 291 127 4359
spec 34814 293 34815
spec 34796 5 34816
spec 34773 1 34817
imp 17359 34771
+ 29166 5
= 34820 608
imp 34821 89
all 34822
imp 34823 89
imp 34824 89
imp 1462 34825
imp 34826 89
imp 1471 34827
all 34828
= 407 300
imp 34830 89
all 34831
imp 34832 89
imp 34833 89
imp 298 34834
imp 34835 89
= 309 407
imp 34837 89
all 34838
imp 34839 89
imp 34840 89
imp 298 34841
imp 34842 89
imp 34836 34843
all 34844
all 34845
spec 320 127 4359
spec 34846 112 34847
spec 34829 17 34848
spec 34819 5 34849
mp 336 34850 4359
mp 34755 34818 34851
spec 34819 1 34849
mp 348 34853 4359
mp 33518 34852 34854
intro 34855
intro 34856
gen 34857
gen 34858
gen 34859
gen 34860
gen 34861
mp 355 34747 34862
intro 34863
mp 306 4359 33568
intro 34865
dne 34866
mp 298 4359 34867
spec 34750 1 4359
= 33580 1
subst 34870 300 127 28905 33587
mp 310 34869 34871
intro 34872
mp 34752 4359 34873
intro 34874
gen 34875
mp 303 28898 34876
intro 34877
dne 34878
mp 313 34868 34879
intro 34880
intro 34881
gen 34882
gen 34883
gen 34884
gen 34885
mp 321 34864 34886
intro 34887
imp 251 89
all 34889
= 247 33722
= 11866 8848
imp 34892 8842
spec 26593 17 26594
spec 34893 246 34894
+ 15363 127
= 34896 1
+ 20705 112
+ 15363 112
= 34898 34899
imp 1260 6008
imp 121 34901
spec 214 5 4359
spec 34902 1 34903
= 372 241
imp 34905 89
all 34906
imp 34907 89
+ 1714 112
= 34909 525
+ 20705 127
= 34911 525
imp 34912 204
imp 34910 34913
imp 19214 34914
+ 527 127
= 34916 608
+ 22073 240
= 34918 608
imp 34919 204
imp 34917 34920
imp 19281 34921
all 34922
+ 610 240
= 34924 407
+ 21725 17
= 34926 407
imp 34927 204
imp 34925 34928
imp 3492 34929
all 34930
all 34931
+ 979 112
= 34933 584
* 846 1
+ 34935 17
= 34936 584
imp 34937 204
imp 34934 34938
imp 19811 34939
all 34940
all 34941
all 34942
= 247 955
= 250 955
imp 34945 204
imp 34944 34946
imp 245 34947
all 34948
all 34949
all 34950
all 34951
spec 259 240 4359
spec 34952 127 34953
spec 34943 17 34954
spec 34932 112 34955
spec 34923 1 34956
spec 34915 5 34957
mp 34908 34958 4359
mp 251 34959 4359
mp 248 34960 4359
mp 108 34904 34961
= 34896 525
= 34898 525
imp 34964 1260
imp 34963 34965
imp 15830 34966
+ 527 240
= 34968 608
+ 22073 127
= 34970 608
imp 34971 204
imp 34969 34972
imp 15916 34973
all 34974
+ 610 525
= 34976 407
imp 34977 34928
imp 19709 34978
all 34979
all 34980
spec 34943 112 34954
spec 34981 17 34982
spec 34975 5 34983
spec 34967 1 34984
mp 245 34985 4359
mp 248 34986 4359
mp 251 34987 4359
mp 204 34962 34988
subst 9966 5 1 34989 10003
subst 4322 1 5 34990 4365
refl 33722
law 34992
subst 34900 5 1 34991 34993
= 1 34909
refl 250
law 34996
subst 34995 250 240 4359 34997
subst 8844 250 33722 34994 34998
subst 34897 240 33722 34999 4359
mp 34891 34895 35000
mp 8215 4359 35001
intro 35002
gen 35003
mp 34890 4359 35004
intro 35005
dne 35006
mp 37 4359 35007
intro 35008
gen 35009
mp 270 4359 35010
intro 35011
dne 35012
intro 35013
mp 283 4359 4359
intro 35015
intro 35016
mp 285 4359 35017
intro 35018
dne 35019
mp 283 35014 35020
intro 35021
mp 285 4359 33802
intro 35023
dne 35024
mp 278 35022 35025
intro 35026
mp 286 35027 4359
intro 35028
mp 271 4359 4359
intro 35030
intro 35031
mp 273 4359 35032
intro 35033
dne 35034
mp 271 35029 35035
intro 35036
mp 265 4359 4359
intro 35038
intro 35039
mp 273 4359 35040
intro 35041
dne 35042
mp 265 35037 35043
intro 35044
mp 274 35045 4359
intro 35046
intro 35047
gen 35048
gen 35049
gen 35050
gen 35051
mp 292 34888 35052
intro 35053
s 34896
+ 35055 1
= 35056 34896
imp 35057 89
all 35058
imp 35059 89
spec 181 247 4359
+ 34909 1
= 35062 34896
imp 35063 89
all 35064
imp 35065 89
= 35056 34909
imp 35067 89
all 35068
imp 35069 89
+ 15722 240
s 35071
+ 35072 1
+ 21492 127
= 35073 35074
imp 35075 89
all 35076
imp 35077 89
+ 35074 1
= 35079 5
imp 35080 89
all 35081
imp 35082 89
= 35073 5
imp 35084 89
all 35085
imp 35086 89
imp 35083 35087
imp 35078 35088
* 609 127
+ 35090 525
s 35091
+ 35092 1
= 35093 17
imp 35094 89
all 35095
imp 35096 89
= 35093 5
imp 35098 89
all 35099
imp 35100 89
imp 108 35101
imp 35097 35102
all 35103
s 247
spec 125 35105 4359
spec 35104 250 35106
spec 35089 247 35107
+ 15363 241
+ 35109 1
= 35110 34909
imp 35111 89
all 35112
imp 35113 89
= 35056 35109
imp 35115 89
all 35116
imp 35117 89
+ 15722 526
= 35073 35119
imp 35120 89
all 35121
imp 35122 89
+ 35119 1
= 35124 5
imp 35125 89
all 35126
imp 35127 89
imp 35128 35087
imp 35123 35129
spec 35104 33758 35106
spec 35130 250 35131
+ 15363 238
+ 35133 1
= 35134 35109
imp 35135 89
all 35136
imp 35137 89
= 35056 35133
imp 35139 89
all 35140
imp 35141 89
+ 15722 241
= 35073 35143
imp 35144 89
all 35145
imp 35146 89
+ 35143 1
= 35148 5
imp 35149 89
all 35150
imp 35151 89
imp 35152 35087
imp 35147 35153
+ 246 261
spec 35104 35155 35106
spec 35154 33758 35156
= 35105 35155
= 35055 1
imp 35159 35087
spec 110 35105 4359
spec 35160 35155 35161
= 1 35133
addS 246 112
law 35164
refl 35155
law 35166
subst 35163 35155 35105 35165 35167
mp 35158 35162 35168
mp 35142 35157 35169
+ 15363 1
= 35171 15363
imp 35172 89
all 35173
imp 35174 89
+ 15722 1
= 35176 15722
imp 35177 89
all 35178
imp 35179 89
+ 15722 5
= 35148 35181
imp 35182 89
all 35183
imp 35184 89
imp 19455 35185
imp 35180 35186
+ 35090 1
= 35188 35090
imp 35189 89
all 35190
imp 35191 89
+ 35090 17
+ 35193 1
+ 35090 5
= 35194 35195
imp 35196 89
all 35197
imp 35198 89
imp 108 35199
imp 35192 35200
all 35201
+ 18540 1
= 35203 112
imp 35204 89
all 35205
imp 35206 89
+ 18540 17
+ 35208 1
= 35209 135
imp 35210 89
all 35211
imp 35212 89
imp 108 35213
imp 35207 35214
all 35215
all 35216
spec 144 246 4359
spec 35217 246 35218
spec 35202 261 35219
spec 35187 238 35220
spec 92 246 4359
mp 35175 35221 35222
mp 245 35223 4359
mp 35138 35170 35224
mp 35118 35132 35225
+ 1714 1
= 35227 34909
imp 35228 89
all 35229
imp 35230 89
= 35110 1714
imp 35232 89
all 35233
imp 35234 89
= 35124 21492
imp 35236 89
all 35237
imp 35238 89
+ 21492 1
= 35240 5
imp 35241 89
all 35242
imp 35243 89
imp 35244 35128
imp 35239 35245
+ 35090 609
+ 35247 1
= 35248 17
imp 35249 89
all 35250
imp 35251 89
= 35248 5
imp 35253 89
all 35254
imp 35255 89
imp 108 35256
imp 35252 35257
all 35258
spec 125 33758 4359
spec 35259 249 35260
spec 35246 250 35261
* 241 168
+ 35263 1
= 35264 1714
imp 35265 89
all 35266
imp 35267 89
= 35110 35263
imp 35269 89
all 35270
imp 35271 89
* 526 261
= 35124 35273
imp 35274 89
all 35275
imp 35276 89
+ 35273 1
= 35278 5
imp 35279 89
all 35280
imp 35281 89
imp 35282 35128
imp 35277 35283
spec 35259 33754 35260
spec 35284 249 35285
= 33758 33754
= 35109 1
imp 35288 35128
spec 110 33758 4359
spec 35289 33754 35290
= 1 35263
mulS 238 5
law 35293
refl 33754
law 35295
subst 35292 33754 33758 35294 35296
mp 35287 35291 35297
mp 35272 35286 35298
= 35278 527
imp 35300 89
all 35301
imp 35302 89
imp 15559 35303
imp 5822 35304
+ 20708 1
= 35306 610
imp 35307 89
all 35308
imp 35309 89
imp 108 35310
imp 5826 35311
all 35312
+ 17611 1
= 35314 148
imp 35315 89
all 35316
imp 35317 89
imp 108 35318
imp 16240 35319
all 35320
all 35321
spec 157 238 4359
spec 35322 238 35323
spec 35313 6 35324
spec 35305 1 35325
mp 15721 35326 15755
mp 186 35327 4359
mp 35268 35299 35328
mp 35235 35262 35329
= 250 250
spec 35229 17 4359
mp 35331 35332 34997
intro 35333
mp 35231 35330 35334
mp 35114 35226 35335
mp 35070 35108 35336
= 250 247
= 34909 1
imp 35339 35083
spec 110 250 4359
spec 35340 247 35341
= 1 34896
refl 247
law 35344
subst 35343 247 240 4359 35345
subst 35339 240 247 35346 4359
mp 35338 35342 35347
mp 35066 35337 35348
mp 35060 35061 35349
intro 35350
mp 186 35351 34344
intro 35352
dne 35353
intro 35354
intro 35355
intro 35356
gen 35357
gen 35358
gen 35359
gen 35360
gen 35361
gen 35362
mp 260 35054 35363
intro 35364
imp 4322 89
spec 209 5 17482
imp 1268 1260
spec 206 5 4359
spec 35368 1 35369
mp 200 35370 4359
mp 204 35367 35371
spec 34064 1 34065
subst 4322 1 5 4359 4365
mp 104 35373 35374
mp 108 4359 35375
intro 35376
mp 35366 35372 35377
intro 35378
gen 35379
gen 35380
mp 237 35365 35381
intro 35382
imp 117 89
= 221 220
* 112 193
= 220 35386
imp 35387 19445
imp 1985 35388
= 35386 221
imp 35390 8962
imp 29031 35391
all 35392
spec 226 5 4359
spec 35393 17 35394
spec 35389 1 35395
imp 33892 1328
spec 206 17 4359
spec 35397 5 35398
mp 35384 35399 4359
mp 1339 35396 35400
* 112 6
= 1 35402
refl 220
law 35404
subst 35403 220 221 4359 35405
mp 35385 35401 35406
subst 9966 5 17 35407 10003
mp 37 4359 35408
intro 35409
= 35386 220
imp 35411 8215
imp 132 35412
* 127 193
= 35414 221
= 127 5
imp 35415 35416
imp 28085 35417
all 35418
spec 226 17 4359
spec 35419 5 35420
spec 35413 1 35421
mp 117 35422 4359
mp 222 35423 4359
mp 37 4359 35424
intro 35425
mp 35384 35410 35426
intro 35427
dne 35428
intro 35429
gen 35430
gen 35431
gen 35432
mp 230 35383 35433
intro 35434
= 33168 0
= 127 128
= 1 20420
refl 5815
law 35439
subst 35438 5815 112 5817 35440
subst 35437 0 1 18843 35441
subst 8908 113 17 4359 35442
intro 35443
= 33760 0
= 23098 0
imp 35446 191
spec 218 64 4359
spec 35447 1 35448
+ 9066 5
= 35450 1
= 1 33901
mulS 1 5
law 35453
refl 33168
law 35455
subst 35452 33168 33760 35454 35456
subst 35451 33168 0 4359 35457
mp 35445 35449 35458
mp 191 35444 35459
intro 35460
+ 35402 33168
+ 35402 0
= 35462 35463
+ 1 33901
= 35465 24367
= 33901 0
imp 35466 35467
+ 1 33906
= 35469 13
= 33906 5
imp 35470 35471
all 35472
spec 46 33168 4359
spec 35473 0 35474
spec 35468 35402 35475
* 127 168
+ 35477 33901
= 35478 1
* 113 6
* 5813 168
= 35481 1
* 17 6
* 112 168
= 35484 1
+ 35477 0
= 1 35486
add0 35402
law 35488
refl 35463
law 35490
subst 35487 35463 35402 35489 35491
= 1 35477
refl 35402
law 35494
subst 35493 35402 35483 4359 35495
subst 35485 35402 35463 35492 35496
* 1 168
= 35481 35498
refl 35480
law 35500
subst 35499 113 17 4359 35501
subst 35482 35483 35463 35497 35502
+ 3473 112
+ 64 35504
+ 1 35505
= 1 35481
* 8848 21230
+ 5 127
* 35509 31934
= 35510 1
+ 1 64
+ 35512 35504
+ 32207 1
+ 5 23098
= 35514 35515
spec 22 64 29492
spec 35516 35504 35517
* 1 21230
* 112 21230
+ 35519 35520
* 5 31934
* 127 31934
+ 35522 35523
= 35524 1
+ 35512 35520
+ 32207 35523
= 35527 35514
= 35523 1
+ 112 3473
spec 11867 3473 11868
+ 5742 148
+ 5744 146
= 35533 1
+ 112 148
+ 127 146
= 35536 128
refl 35535
law 35538
subst 35537 148 3473 30812 35539
= 35533 32512
refl 35532
law 35542
subst 35541 5742 112 5749 35543
subst 35534 35535 35530 35540 35544
spec 5755 5 5763
subst 35529 35532 35530 35545 35546
subst 35529 35530 35504 35531 35547
refl 35526
law 35549
subst 35528 35520 35504 35548 35550
+ 1 35523
= 35524 35552
= 35522 1
+ 52 64
+ 20584 9066
+ 1 9066
= 35556 35557
refl 35555
law 35559
subst 35558 52 1 20587 35560
spec 29604 5 29605
subst 35554 35555 35512 35561 35562
refl 35521
law 35564
subst 35553 35519 35512 35563 35565
subst 35525 35526 35513 35551 35566
* 35509 1
+ 59 3680
= 35568 35569
spec 79 112 29615
spec 35570 21230 35571
subst 35511 35521 35513 35567 35572
subst 35511 35513 35506 35518 35573
* 8848 6
* 35509 168
= 35576 35568
refl 35575
law 35578
subst 35577 6 21230 31967 35579
spec 11867 1 11868
subst 35499 113 8848 35581 35501
subst 35482 35575 35508 35580 35582
subst 35482 35508 35506 35574 35583
subst 35507 35480 35506 35584 35501
+ 35504 35512
+ 17977 127
+ 35587 32207
= 35588 1
+ 64 112
+ 1 35590
+ 3473 35591
+ 9066 127
+ 5 35593
+ 17977 35594
= 35595 1
+ 3473 35590
+ 1 35597
+ 17977 35593
+ 5 35599
= 35600 8
+ 17977 23098
+ 9066 31395
= 35602 35603
spec 32404 64 32405
spec 35604 112 35605
refl 35598
law 35607
subst 35601 35597 35505 35606 35608
spec 32404 1 32405
spec 31397 35590 35610
subst 35596 35598 35506 35609 35611
+ 112 35512
+ 3473 35613
+ 127 32207
+ 17977 35615
= 35616 31395
= 35615 1
+ 112 64
+ 1 35619
+ 127 9066
+ 5 35621
= 35622 8
spec 11867 64 11868
refl 35620
law 35625
subst 35623 35619 35590 35624 35626
spec 11841 64 29929
subst 35618 35620 35591 35627 35628
refl 35614
law 35630
subst 35617 35613 35591 35629 35631
+ 35587 1
+ 17977 128
= 35633 35634
+ 3036 5
+ 35636 1
= 35637 32400
all 35638
spec 23 3473 4359
spec 35639 112 35640
spec 35635 35512 35641
subst 35589 35614 35592 35632 35642
subst 35589 35592 35506 35612 35643
+ 35504 33168
+ 35587 33901
= 35646 35633
= 33901 1
= 33901 59
subst 35649 6 21230 31967 35456
subst 35648 35519 35512 35563 35650
refl 35645
law 35652
subst 35647 33168 35512 35651 35653
= 35478 35465
= 35477 1
= 35477 3680
subst 35657 6 21230 31967 35495
subst 35656 35520 35504 35548 35658
refl 35462
law 35660
subst 35655 35402 35504 35659 35661
subst 35479 35645 35586 35654 35662
subst 35479 35586 35506 35644 35663
subst 35479 35506 35480 35585 35664
subst 35479 35480 35463 35503 35665
mp 35464 35476 35666
mp 35436 35461 35667
mp 8215 4359 35668
intro 35669
gen 35670
mp 116 4359 35671
intro 35672
dne 35673
intro 35674
intro 35675
gen 35676
gen 35677
gen 35678
mp 227 35435 35679
intro 35680
+ 5 193
= 35682 0
= 193 0
imp 35683 35684
imp 217 35685
all 35686
= 24367 0
imp 35688 2538
ind 217
mp 35689 35690 24171
= 9 0
nz 8
law 35693
= 650 1
+ 17 6
= 1 35696
addS 5 1
law 35698
refl 35682
law 35700
subst 35697 35682 9 35699 35701
subst 35695 35682 0 4359 35702
mp 35692 35694 35703
intro 35704
dne 35705
intro 35706
intro 35707
gen 35708
mp 35687 35691 35709
gen 35710
mp 219 35681 35711
intro 35712
spec 18375 1 18376
mp 108 35714 4359
mp 187 35715 4359
mp 186 24177 35716
mp 204 35717 4359
mp 20321 24173 35718
intro 35719
dne 35720
intro 35721
intro 35722
gen 35723
gen 35724
mp 215 35713 35725
intro 35726
spec 1978 1 4359
= 19542 1
= 1 133
refl 135
law 35731
subst 35730 135 17 4359 35732
subst 8951 17 135 35733 9581
= 19542 128
+ 51 8848
+ 112 193
+ 127 6
= 1 35738
= 35738 1
+ 112 356
+ 127 21230
= 35742 1
+ 51 113
+ 51 5813
= 35745 356
refl 35744
law 35747
subst 35746 113 8848 35581 35748
+ 127 356
+ 51 128
= 35750 35751
spec 11879 51 11880
spec 35752 1 35753
subst 35743 35744 35736 35749 35754
= 35738 128
refl 35737
law 35757
subst 35756 193 356 31995 35758
subst 35740 35741 35736 35755 35759
subst 35739 35737 35736 35760 35758
+ 30253 1
+ 29677 5
= 35763 1
+ 29677 1
= 35765 35751
spec 21234 112 21235
spec 35766 1 35767
subst 35764 35744 35736 35749 35768
= 19542 13
refl 372
law 35771
subst 35770 261 30253 30456 35772
subst 35729 35762 35736 35769 35773
subst 35729 35736 35737 35761 35774
subst 35735 193 5 32722 35775
subst 35729 135 17 35734 35776
mp 1939 35728 35777
intro 35778
mp 1980 4359 35779
intro 35780
gen 35781
mp 196 18856 35782
intro 35783
dne 35784
mp 1942 4359 35785
intro 35786
= 112 113
= 1 5815
refl 20356
law 35790
subst 35789 20356 17 32350 35791
subst 35788 0 1 18843 35792
subst 5811 25 5 4359 35793
mp 37 4359 35794
intro 35795
dne 35796
mp 1942 4359 35797
intro 35798
mp 192 35787 35799
intro 35800
dne 35801
mp 1942 4359 35802
intro 35803
gen 35804
mp 107 4359 35805
intro 35806
dne 35807
intro 35808
intro 35809
gen 35810
gen 35811
mp 211 35727 35812
intro 35813
imp 1190 19346
all 35815
imp 206 35816
all 35817
imp 97 89
imp 35819 18774
all 35820
ind 206
mp 97 4359 18807
intro 35823
dne 35824
intro 35825
gen 35826
mp 35821 35822 35827
spec 175 1 4359
spec 174 17 35829
spec 35397 1 4359
= 239 6
imp 35832 89
all 35833
imp 35834 89
imp 1504 35835
spec 175 17 4359
spec 35836 1 35837
mp 121 35838 4359
subst 15565 193 5 32722 35839
mp 1942 4359 35840
intro 35841
mp 1268 35831 35842
mp 1260 35830 35843
subst 33888 193 5 32722 35844
mp 18699 4359 35845
intro 35846
gen 35847
mp 196 18856 35848
intro 35849
dne 35850
mp 19346 4359 35851
intro 35852
spec 97 6 4359
subst 19405 0 1 18843 35854
mp 19346 4359 35855
intro 35856
mp 192 35853 35857
intro 35858
dne 35859
intro 35860
gen 35861
intro 35862
gen 35863
mp 35818 35828 35864
mp 207 35814 35865
intro 35866
imp 35684 89
= 6 193
imp 35869 89
all 35870
imp 35871 89
imp 35868 35872
imp 198 35873
all 35874
imp 2538 89
= 0 193
imp 35877 89
all 35878
imp 35879 89
imp 35876 35880
ind 198
mp 2538 4359 18810
intro 35883
dne 35884
intro 35885
mp 35881 35882 35886
= 193 193
spec 35870 1 4359
refl 193
law 35890
mp 35888 35889 35891
intro 35892
intro 35893
intro 35894
gen 35895
mp 35875 35887 35896
mp 199 35867 35897
intro 35898
spec 110 1 4359
spec 109 5 35900
subst 9966 5 1 4359 10003
mp 4322 35901 35902
mp 204 24178 35903
mp 20321 24173 35904
intro 35905
intro 35906
gen 35907
gen 35908
mp 190 35899 35909
intro 35910
nz 1
law 35912
= 35682 20354
+ 1 6
= 35915 24367
= 6 0
imp 35916 35917
+ 1 168
= 35919 13
= 168 5
imp 35920 35921
all 35922
spec 46 193 4359
spec 35923 0 35924
spec 35918 5 35925
= 35696 1
= 1 20356
refl 20354
law 35929
subst 35928 20354 5 20579 35930
subst 31933 5 20354 35931 4359
+ 17 21230
= 35933 1
+ 17 356
= 35935 31943
spec 29771 51 29772
spec 35936 1 35937
subst 35934 21232 31930 31941 35938
= 35696 25
subst 35940 193 356 31995 35701
subst 35927 30906 31930 35939 35941
subst 35927 31930 7 31972 35942
subst 35927 7 20354 35932 35943
mp 35914 35926 35944
mp 35684 35913 35945
mp 89 4359 35946
intro 35947
gen 35948
mp 179 4359 35949
intro 35950
dne 35951
intro 35952
gen 35953
mp 182 35911 35954
intro 35955
spec 34172 1 4359
+ 261 5
= 35958 193
= 1 135
refl 25
law 35961
subst 35960 25 5 4359 35962
subst 9966 5 25 35963 10003
= 35958 1
+ 51 42
s 25
= 1 17300
= 17300 1
+ 42 51
+ 13978 51
= 35971 1
+ 1 31934
spec 30907 17 30909
+ 1 31952
+ 5 30441
= 35976 8
refl 35975
law 35978
subst 35977 31952 31934 32345 35979
+ 13978 1
= 35981 29769
spec 22 17 29492
spec 35982 51 35983
subst 35972 35975 35973 35980 35984
subst 35972 35973 35966 35974 35985
s 42
= 1 35971
+ 42 0
s 35989
+ 13978 0
s 35991
= 35992 193
add0 42
law 35994
refl 35990
law 35996
subst 35993 35989 42 35995 35997
addS 42 0
law 35999
subst 35972 35990 35987 35998 36000
refl 35970
law 36002
subst 35988 35970 35987 36001 36003
= 17300 193
spec 12008 1 12009
refl 35967
law 36007
subst 36005 25 42 36006 36008
subst 35969 35987 35970 36004 36009
subst 35969 35970 35966 35986 36010
subst 35968 35967 35966 36011 36008
+ 30253 5
= 36013 1
+ 51 135
= 36015 356
refl 31943
law 36017
subst 36016 25 42 36006 36018
= 35762 35744
spec 21234 17 21235
spec 36020 1 36021
subst 36014 31943 35966 36019 36022
= 35958 13
refl 169
law 36025
subst 36024 168 31934 32360 36026
subst 35965 31942 35966 36023 36027
subst 35965 35966 35967 36012 36028
subst 35959 25 5 35964 36029
mp 170 35957 36030
intro 36031
mp 34174 4359 36032
intro 36033
gen 36034
mp 107 4359 36035
intro 36036
dne 36037
intro 36038
gen 36039
gen 36040
mp 176 35956 36041
intro 36042
spec 130 1 4359
+ 113 5
= 36045 18
= 11890 113
= 5813 112
imp 36047 36048
= 27791 8
= 27790 5
imp 36050 36051
all 36052
spec 40 113 4359
spec 36053 17 36054
spec 36049 5 36055
+ 5813 17
= 36057 1
+ 1 13978
+ 133 5
= 1 36060
= 36060 1
+ 13980 5
= 36063 1
+ 5 8848
spec 32 112 29787
+ 17 5813
= 36067 25
refl 29769
law 36069
subst 36068 113 8848 35581 36070
+ 13980 1
+ 17 128
= 36072 36073
spec 29451 112 29452
spec 36074 1 36075
subst 36064 29769 36065 36071 36076
subst 36064 36065 36059 36066 36077
= 36060 13
spec 11867 5 11868
refl 159
law 36081
subst 36079 135 13978 36080 36082
subst 36062 35981 36059 36078 36083
subst 36061 159 36059 36084 36082
+ 8848 5
+ 35509 17
= 36087 1
+ 1 135
+ 5 133
= 36090 8
refl 36089
law 36092
subst 36091 135 13978 36080 36093
+ 35509 1
= 36095 11840
spec 22 112 29492
spec 36096 5 36097
subst 36088 36089 36059 36094 36098
= 36057 42
refl 36045
law 36101
subst 36100 113 8848 35581 36102
subst 36058 36086 36059 36099 36103
subst 36058 36059 159 36085 36104
subst 36058 159 18 4359 36105
mp 36046 36056 36106
mp 114 36044 36107
intro 36108
mp 132 4359 36109
intro 36110
gen 36111
mp 162 4359 36112
intro 36113
dne 36114
intro 36115
gen 36116
gen 36117
gen 36118
mp 167 36043 36119
intro 36120
+ 22823 1
= 36122 146
imp 36123 89
all 36124
imp 36125 89
+ 22825 1
= 36127 22823
imp 36128 89
all 36129
imp 36130 89
+ 3473 3680
+ 22823 36132
= 36133 146
spec 36129 36132 4359
+ 17977 64
+ 22825 36136
= 36137 3413
= 1 29349
refl 1420
law 36140
subst 36139 1420 127 4359 36141
subst 5722 127 1420 36142 7239
* 29349 5
+ 17977 36144
+ 22825 36145
* 29349 1
= 36146 36147
= 1 5813
subst 36149 113 17 4359 5947
subst 8951 17 113 36150 9581
= 36146 1
+ 3473 3036
+ 14335 36153
+ 64 36154
* 1420 113
* 29349 5813
= 1 36157
= 36157 1
+ 5 240
* 36160 8848
+ 17 525
* 36162 35509
= 36163 1
+ 64 3473
+ 14335 3036
+ 36165 36166
+ 9066 17977
+ 2199 14872
+ 36168 36169
= 36170 1
+ 3473 36166
+ 64 36172
+ 17977 36169
+ 9066 36174
= 36175 23098
+ 17977 29423
+ 2199 31395
= 36177 36178
spec 32404 14335 32405
spec 36179 3036 36180
refl 36173
law 36182
subst 36176 36172 36154 36181 36183
+ 36168 1
= 36185 35603
spec 24009 3473 24010
spec 36186 36166 36187
subst 36171 36173 36155 36184 36188
* 5 8848
* 240 8848
+ 36190 36191
* 17 35509
* 525 35509
+ 36193 36194
= 36195 1
+ 36165 36191
+ 36168 36194
= 36198 36185
= 36194 1
+ 5758 22823
+ 22884 22825
= 36202 1
+ 14335 22823
+ 2199 22825
= 36205 29423
refl 36204
law 36207
subst 36206 22823 3036 22828 36208
+ 1 22825
= 36202 36210
refl 36201
law 36212
subst 36211 5758 14335 22888 36213
subst 36203 36204 36166 36209 36214
* 525 8
+ 22884 21545
= 36216 36217
spec 22962 1 22963
spec 36218 112 36219
subst 36200 36201 36166 36215 36220
refl 36197
law 36222
subst 36199 36191 36166 36221 36223
+ 1 36194
= 36195 36225
= 36193 1
+ 59 3473
+ 69 17977
= 36229 32229
refl 36228
law 36231
subst 36230 59 64 14071 36232
spec 72 112 23533
subst 36227 36228 36165 36233 36234
refl 36192
law 36236
subst 36226 36190 36165 36235 36237
subst 36196 36197 36167 36224 36238
* 36162 1
+ 70 21545
= 36240 36241
spec 14329 240 14330
spec 36242 8848 36243
subst 36164 36192 36167 36239 36244
subst 36164 36167 36155 36189 36245
* 36160 113
* 36162 5813
= 36248 36240
refl 36247
law 36250
subst 36249 113 8848 35581 36251
* 1 5813
= 36157 36253
spec 21314 5 21315
refl 36156
law 36256
subst 36254 1420 36160 36255 36257
subst 36159 36247 36161 36252 36258
subst 36159 36161 36155 36246 36259
subst 36158 36156 36155 36260 36257
+ 14335 3473
+ 64 36262
+ 3036 36263
+ 2199 17977
+ 9066 36265
+ 14872 36266
= 36267 1
+ 3036 36262
+ 64 36269
+ 14872 36265
+ 9066 36271
= 36272 23098
= 36271 1
+ 3036 3473
+ 14335 36275
+ 14872 17977
+ 2199 36277
= 36278 29423
+ 14872 1
+ 1 14872
= 36280 36281
spec 15 3036 4359
spec 36282 3473 36283
refl 36276
law 36285
subst 36279 36275 36153 36284 36286
+ 14872 29423
+ 2199 36280
= 36288 36289
+ 17927 8
+ 17927 1
+ 5 36292
= 36291 36293
all 36294
spec 34 3036 4359
spec 36295 14335 36296
spec 36290 3473 36297
subst 36274 36276 36154 36287 36298
refl 36270
law 36300
subst 36273 36269 36154 36299 36301
+ 14872 23098
+ 9066 36280
= 36303 36304
spec 36295 64 36296
spec 36305 36262 36306
subst 36268 36270 36155 36302 36307
* 1420 1
+ 3473 36309
+ 3036 36310
+ 14872 36145
= 36312 36280
= 36145 1
+ 64 14335
+ 3473 36315
+ 9066 2199
+ 17977 36317
= 36318 1
+ 3473 14335
+ 64 36320
+ 17977 2199
+ 9066 36322
= 36323 23098
spec 32230 14335 32231
refl 36321
law 36326
subst 36324 36320 36262 36325 36327
spec 35604 14335 35605
subst 36319 36321 36263 36328 36329
= 36145 31395
= 36144 1
* 36160 1
* 36162 5
= 36334 1
+ 59 5758
+ 69 22884
= 36337 1
+ 64 5758
+ 9066 22884
= 36340 23098
refl 36339
law 36342
subst 36341 5758 14335 22888 36343
= 36337 23547
refl 36336
law 36346
subst 36345 59 64 14071 36347
subst 36338 36339 36315 36344 36348
spec 36242 1 36243
subst 36335 36336 36315 36349 36350
= 36144 64
refl 36309
law 36353
subst 36352 1420 36160 36255 36354
subst 36332 36333 36315 36351 36355
refl 36310
law 36357
subst 36331 36309 36315 36356 36358
subst 36314 36316 36263 36330 36359
refl 36311
law 36361
subst 36313 36310 36263 36360 36362
+ 1 36145
= 36146 36364
+ 22823 36310
refl 36366
law 36367
subst 36365 22823 3036 22828 36368
subst 36152 36311 36264 36363 36369
subst 36152 36264 36155 36308 36370
subst 36152 36155 36156 36261 36371
subst 36148 113 17 36151 36372
subst 36138 1420 127 36143 36373
mp 36134 36135 36374
intro 36375
mp 36131 4359 36376
intro 36377
gen 36378
mp 116 4359 36379
intro 36380
dne 36381
mp 36126 4359 36382
intro 36383
gen 36384
mp 131 4359 36385
intro 36386
dne 36387
intro 36388
intro 36389
gen 36390
gen 36391
gen 36392
gen 36393
mp 158 36121 36394
intro 36395
+ 1861 1
= 36397 133
imp 36398 89
all 36399
imp 36400 89
+ 16123 1
= 36402 1861
imp 36403 89
all 36404
imp 36405 89
+ 1861 8
= 36407 133
spec 36404 8 4359
+ 16123 18
= 36410 8848
+ 29349 1
= 36410 36412
= 36410 1
+ 112 240
+ 5 36415
+ 1 36416
+ 1420 113
+ 29349 5813
= 1 36419
= 36419 1
+ 36160 8848
+ 36162 35509
= 36423 1
+ 1 36415
+ 5 36425
spec 32 36415 29787
+ 240 8848
+ 5 36428
+ 525 35509
+ 17 36430
= 36431 25
= 36430 1
+ 1 1861
+ 5 16123
= 36435 8
spec 21314 112 21315
refl 36434
law 36438
subst 36436 1861 36415 36437 36439
+ 525 8
+ 5 853
= 36441 36442
spec 21202 1 21203
spec 36443 112 36444
subst 36433 36434 36425 36440 36445
refl 36429
law 36447
subst 36432 36428 36425 36446 36448
+ 36162 1
+ 17 853
= 36450 36451
spec 29451 240 29452
spec 36452 8848 36453
subst 36424 36429 36426 36449 36454
subst 36424 36426 36417 36427 36455
+ 36160 113
+ 36162 5813
= 36458 36450
refl 36457
law 36460
subst 36459 113 8848 35581 36461
+ 1 5813
= 36419 36463
refl 36418
law 36465
subst 36464 1420 36160 36255 36466
subst 36421 36457 36422 36462 36467
subst 36421 36422 36417 36456 36468
subst 36420 36418 36417 36469 36466
+ 36415 13
+ 127 525
+ 36472 11903
= 36473 1
+ 1 36160
+ 112 36475
+ 5 36162
+ 127 36477
= 36478 1
+ 112 36160
+ 1 36480
+ 127 36162
+ 5 36482
= 36483 8
+ 127 25
= 36485 36073
spec 11879 5 11880
spec 36486 240 36487
refl 36481
law 36489
subst 36484 36480 36416 36488 36490
spec 11841 36160 29929
subst 36479 36481 36417 36491 36492
+ 240 13
+ 112 36494
+ 525 11903
+ 127 36496
= 36497 128
= 36496 1
+ 1 1420
+ 5 29349
= 36501 8
refl 36500
law 36503
subst 36502 1420 36160 36255 36504
spec 36443 5 36444
subst 36499 36500 36475 36505 36506
refl 36495
law 36508
subst 36498 36494 36475 36507 36509
+ 36472 1
+ 127 853
= 36511 36512
+ 1420 1
= 36514 11876
all 36515
spec 23 112 4359
spec 36516 240 36517
spec 36513 13 36518
subst 36474 36495 36476 36510 36519
subst 36474 36476 36417 36493 36520
+ 36415 8
+ 36472 18
= 36523 36511
refl 36522
law 36525
subst 36524 8 13 11942 36526
+ 1 18
= 36410 36528
refl 36407
law 36530
subst 36529 1861 36415 36437 36531
subst 36414 36522 36471 36527 36532
subst 36414 36471 36417 36521 36533
subst 36414 36417 36418 36470 36534
subst 36413 113 17 36151 36535
subst 36411 1420 127 36143 36536
mp 36408 36409 36537
intro 36538
mp 36406 4359 36539
intro 36540
gen 36541
mp 116 4359 36542
intro 36543
dne 36544
mp 36401 4359 36545
intro 36546
gen 36547
mp 131 4359 36548
intro 36549
dne 36550
intro 36551
intro 36552
gen 36553
gen 36554
gen 36555
gen 36556
mp 145 36396 36557
intro 36558
= 11839 17
spec 34087 8 4359
+ 240 18
= 36562 1
= 36562 13
= 1 27790
subst 36565 5813 112 4359 27919
subst 8850 112 5813 36566 8948
+ 1 35509
+ 27790 5
= 1 36569
= 36569 1
+ 28092 5
= 36572 1
+ 5 11866
spec 32 127 29787
+ 17 1420
= 36576 25
spec 23989 1 23990
refl 11840
law 36579
subst 36577 128 11866 36578 36580
+ 28092 1
+ 17 402
= 36582 36583
spec 29451 127 29452
spec 36584 1 36585
subst 36573 11840 36574 36581 36586
subst 36573 36574 36568 36575 36587
= 36569 13
spec 23989 5 23990
refl 11890
law 36591
subst 36589 5813 35509 36590 36592
subst 36571 36095 36568 36588 36593
subst 36570 11890 36568 36594 36592
+ 127 13
+ 240 11903
= 36597 1
+ 5 27790
= 36599 8
refl 36463
law 36601
subst 36600 5813 35509 36590 36602
all 36443
spec 34 127 4359
spec 36604 1 36605
spec 11878 5 36606
subst 36598 36463 36568 36603 36607
= 36562 402
refl 11839
law 36610
subst 36609 8 13 11942 36611
subst 36563 36596 36568 36608 36612
subst 36563 36568 11890 36595 36613
subst 36564 5813 112 36567 36614
subst 36563 113 17 36151 36615
mp 36560 36561 36616
intro 36617
mp 34089 4359 36618
intro 36619
gen 36620
mp 116 4359 36621
intro 36622
dne 36623
mp 29031 4359 36624
intro 36625
gen 36626
mp 116 4359 36627
intro 36628
dne 36629
intro 36630
intro 36631
gen 36632
gen 36633
gen 36634
mp 126 36559 36635
intro 36636
= 20354 1
spec 106 0 4359
= 20356 1
subst 36640 5 1 4359 20579
mp 36638 36639 36641
intro 36642
intro 36643
gen 36644
gen 36645
mp 111 36637 36646
intro 36647
= 24566 193
spec 100 51 4359
= 1 6
subst 36651 193 356 31995 35891
subst 31981 356 193 36652 31979
mp 36649 36650 36653
intro 36654
gen 36655
mp 103 36648 36656
intro 36657
spec 95 1 4359
spec 3 1 4359
mp 3 36659 36660
intro 36661
gen 36662
mp 98 36658 36663
intro 36664
= 24367 1
spec 90 0 4359
mp 36666 36667 31985
intro 36668
gen 36669
mp 93 36665 36670
intro 36671
* 69 193
* 17 221
= 36673 36674
imp 84 36675
all 36676
* 1 0
* 5 36678
= 2590 36679
ind 84
* 69 0
= 36682 1
* 5 0
* 17 0
= 36685 70
= 1 36684
mul0 1
law 36688
refl 36678
law 36690
subst 36687 36678 0 36689 36691
refl 36684
law 36693
subst 36686 0 36678 36692 36694
= 1 36685
mul0 5
law 36697
subst 36696 36684 0 36698 36694
subst 18801 36684 36679 36695 36699
mul0 59
law 36701
subst 36683 0 36679 36700 36702
mp 36680 36681 36703
* 1313 6
= 36705 1
+ 82 69
* 1313 5
+ 36708 1313
= 36709 1
+ 83 69
+ 32645 1313
= 36712 1
+ 59 5
* 17 36714
+ 69 17
* 112 36716
= 36717 1234
= 1 35483
mulS 5 1
law 36720
refl 221
law 36722
subst 36719 221 36714 36721 36723
refl 36715
law 36725
subst 36718 36714 221 36724 36726
= 1 36717
+ 69 1
* 112 36729
+ 32645 1234
= 36730 36731
spec 30311 59 30312
spec 36732 5 36733
subst 36728 36715 36711 36734 36726
subst 36713 36715 36674 36727 36735
= 36709 31739
refl 36707
law 36738
subst 36737 82 83 4359 36739
subst 36710 36711 36674 36736 36740
mulS 69 1
law 36742
subst 36706 36707 36674 36741 36743
intro 36744
gen 36745
mp 36677 36704 36746
gen 36747
gen 36748
mp 87 36672 36749
intro 36750
* 8845 5
= 36752 1
* 1 18
* 5 8845
= 36755 1
+ 14048 64
+ 3473 9066
= 36758 1
+ 70 64
+ 148 9066
+ 148 1
= 36761 36762
spec 66 1 4359
spec 65 5 36764
refl 36760
law 36766
subst 36763 64 59 36765 36767
= 36758 35557
spec 65 17 36764
refl 36757
law 36771
subst 36769 14048 70 36770 36772
subst 36759 36760 77 36768 36773
* 5 113
+ 3473 59
= 36775 36776
spec 73 17 29590
spec 36777 5 36778
subst 36756 36757 77 36774 36779
* 8845 1
* 1 8845
= 36781 36782
spec 66 18 4359
spec 36783 1 36784
subst 36753 36754 77 36780 36785
gen 36786
gen 36787
gen 36788
mp 81 36751 36789
intro 36790
* 17 35682
+ 69 220
= 36792 36793
imp 72 36794
all 36795
* 5 24367
+ 59 36684
= 36797 36798
ind 72
* 17 20354
= 36801 1
+ 59 0
+ 69 0
= 36804 36729
refl 36803
law 36806
subst 36805 0 36684 36699 36807
= 1 36804
add0 59
law 36810
subst 36809 36803 59 36811 36807
subst 7458 36803 36798 36808 36812
= 36801 70
refl 36797
law 36815
subst 36814 24367 1 31985 36816
subst 36802 59 36798 36813 36817
mp 36799 36800 36818
* 112 35696
= 36820 1
* 17 9
* 112 650
= 36823 1
+ 68 17
* 112 18
+ 36826 112
= 36827 1
+ 71 17
+ 1313 148
+ 36830 112
= 36831 1
+ 70 17
+ 69 36833
+ 148 112
+ 1313 36835
+ 1313 1
= 36836 36837
mulS 17 1
law 36839
subst 35403 220 36833 36840 35405
refl 36834
law 36842
subst 36838 36833 220 36841 36843
+ 36830 1
+ 1313 36762
= 36845 36846
+ 9064 5
+ 36848 1
+ 9064 8
= 36849 36850
all 36851
spec 23 69 4359
spec 36852 70 36853
spec 36847 17 36854
subst 36832 36834 36793 36844 36855
= 36827 8848
refl 36825
law 36858
subst 36857 68 71 4359 36859
subst 36828 36829 36793 36856 36860
mulS 17 8
law 36862
subst 36824 36825 36793 36861 36863
= 36820 1234
refl 36792
law 36866
subst 36865 35682 9 35699 36867
subst 36821 36822 36793 36864 36868
intro 36869
gen 36870
mp 36796 36819 36871
gen 36872
gen 36873
mp 75 36791 36874
intro 36875
= 221 33505
imp 65 36877
all 36878
= 36678 48
ind 65
= 36684 1
* 0 5
= 1 36883
refl 48
law 36885
subst 36884 48 0 7459 36886
subst 36882 0 48 36887 36689
mp 36880 36881 36888
= 35483 1
= 36716 1
+ 64 5
= 1 27478
spec 62 1 4359
spec 61 5 36894
refl 33505
law 36896
subst 36893 33505 36892 36895 36897
= 36716 42
refl 36714
law 36900
subst 36899 59 64 4359 36901
subst 36891 36892 33505 36898 36902
subst 36890 36714 33505 36903 36721
intro 36904
gen 36905
mp 36879 36889 36906
gen 36907
mp 67 36876 36908
intro 36909
* 6 193
+ 221 193
= 36911 36912
imp 61 36913
all 36914
+ 36678 0
= 33646 36916
ind 61
= 33650 1
+ 36684 0
= 1 36920
add0 36678
law 36922
refl 36916
law 36924
subst 36921 36916 36678 36923 36925
subst 18801 36678 36916 36926 36692
subst 36919 0 36916 36927 33654
mp 36917 36918 36928
* 168 6
= 36930 1
+ 430 168
= 36932 1
+ 60 6
+ 69 5
+ 36935 168
= 36936 1
+ 60 5
s 36938
+ 36935 17
s 36940
= 36941 1
+ 36714 1
s 36943
+ 36716 5
s 36945
= 36946 1
+ 36714 193
+ 36716 6
= 36949 35915
refl 36948
law 36951
subst 36950 36714 221 36724 36952
= 1 36949
addS 36714 1
law 36955
subst 36954 36948 36944 36956 36952
subst 36947 36948 36912 36953 36957
= 36941 193
+ 36935 1
+ 36729 5
= 36960 36961
+ 1403 1
+ 36837 5
= 36963 36964
all 36965
spec 29 59 4359
spec 36966 1 36967
spec 36962 5 36968
refl 36939
law 36970
subst 36959 36938 36943 36969 36971
subst 36942 36944 36912 36958 36972
addS 60 5
law 36974
subst 36937 36939 36912 36973 36975
= 36932 35919
subst 36977 58 60 4359 33773
subst 36933 36934 36912 36976 36978
mulS 6 1
law 36980
subst 36931 33771 36912 36979 36981
intro 36982
gen 36983
mp 36915 36929 36984
gen 36985
mp 63 36910 36986
intro 36987
* 51 193
= 36989 193
imp 56 36990
all 36991
= 24292 0
ind 56
mp 36993 36994 24375
* 51 6
= 36996 1
+ 55 51
+ 357 51
= 36999 1
+ 55 0
s 37001
+ 357 0
s 37003
= 37004 1
s 55
= 358 193
refl 37006
law 37008
subst 37007 55 1 4359 37009
= 37004 193
add0 55
law 37012
refl 37002
law 37014
subst 37011 37001 55 37013 37015
subst 37005 37006 193 37010 37016
addS 55 0
law 37018
subst 37000 37002 193 37017 37019
mulS 51 1
law 37021
subst 36997 36998 193 37020 37022
intro 37023
gen 37024
mp 36992 36995 37025
mp 57 36988 37026
intro 37027
= 20584 1
+ 36678 1
+ 36684 5
= 37031 1
= 37031 13
refl 37030
law 37034
subst 37033 36678 0 36689 37035
subst 37032 2 1 36660 37036
mulS 1 0
law 37038
subst 37029 37030 1 37037 37039
gen 37040
mp 54 37028 37041
intro 37042
* 0 193
= 37044 0
imp 49 37045
all 37046
* 0 0
= 37048 0
ind 49
mul0 0
law 37051
mp 37049 37050 37052
* 0 6
= 37054 1
+ 48 0
+ 36883 0
= 37057 1
add0 48
law 37059
subst 37058 48 0 4359 37060
mulS 0 1
law 37062
subst 37055 37056 0 37061 37063
intro 37064
gen 37065
mp 37047 37053 37066
mp 50 37043 37067
intro 37068
= 113 25
imp 37070 8215
= 128 8
imp 37072 35416
all 37073
spec 40 17 4359
spec 37074 5 37075
spec 37071 1 37076
= 135 1
= 13978 1
spec 14 5 31978
subst 37079 13 8 37080 4359
subst 37078 42 8 37081 36006
mp 36 37077 37082
intro 37083
gen 37084
gen 37085
gen 37086
mp 47 37069 37087
intro 37088
+ 17 193
= 37090 35682
imp 37091 37
imp 38 37092
all 37093
= 20354 24367
imp 37095 104
ind 38
subst 36640 24367 1 31985 4359
subst 6008 20354 1 37098 35931
intro 37099
mp 37096 37097 37100
= 35967 9
inj 25 8
law 37103
+ 112 6
= 37105 1
subst 37106 35682 9 35699 4359
= 1 37105
addS 17 1
law 37109
refl 37090
law 37111
subst 37108 37090 35967 37110 37112
subst 35969 37090 9 37107 37113
mp 37102 37104 37114
mp 36 4359 37115
intro 37116
intro 37117
gen 37118
mp 37094 37101 37119
gen 37120
gen 37121
mp 41 37089 37122
intro 37123
+ 112 18
= 37125 1
+ 8845 5
= 37127 1
+ 11903 1
+ 11811 1
= 37130 30178
spec 29451 17 29452
spec 37131 1 37132
= 37127 13
spec 12008 5 12009
refl 19
law 37136
subst 37134 18 11903 37135 37137
subst 37128 37129 31 37133 37138
= 1 37127
+ 8845 1
= 37141 30177
spec 11892 5 11893
spec 37142 1 37143
subst 37140 19 20 37144 37137
subst 37126 19 31 37139 37145
gen 37146
gen 37147
gen 37148
mp 35 37124 37149
intro 37150
+ 17 13
+ 135 17
= 1 37153
spec 11892 1 11893
spec 29450 5 37155
refl 26
law 37157
subst 37154 26 37152 37156 37158
= 37125 113
refl 20
law 37161
subst 37160 8 13 11942 37162
subst 37126 37152 26 37159 37163
subst 37128 20 26 37164 37144
gen 37165
gen 37166
gen 37167
mp 30 37151 37168
intro 37169
+ 18 193
+ 17 35682
= 37171 37172
imp 21 37173
all 37174
+ 8 0
+ 5 24367
= 37176 37177
ind 21
+ 18 0
= 37180 1
= 18 25
= 1 20354
refl 24367
law 37184
subst 37183 24367 1 31985 37185
subst 37182 1 24367 37186 6249
add0 8
law 37188
subst 37181 8 37177 37187 37189
mp 37178 37179 37190
+ 8845 6
= 37192 1
s 19
s 37127
= 37195 1
s 20
s 37125
= 37198 1
+ 17 9
+ 112 650
= 37201 113
refl 37200
law 37203
subst 37202 9 35682 35702 37204
= 1 37201
addS 17 8
law 37207
subst 37206 37200 37197 37208 37204
subst 37199 37200 37172 37205 37209
= 37195 193
refl 37194
law 37212
subst 37211 19 20 4359 37213
subst 37196 37197 37172 37210 37214
addS 18 1
law 37216
subst 37193 37194 37172 37215 37217
intro 37218
gen 37219
mp 37175 37191 37220
gen 37221
gen 37222
mp 24 37170 37223
intro 37224
= 35682 31925
imp 14 37226
all 37227
= 24367 2
ind 14
= 1 24963
subst 37231 2 1 36660 25013
subst 36638 1 2 37232 31985
mp 37229 37230 37233
s 13
= 1 31928
spec 11 1 4359
spec 10 5 37237
subst 37236 31925 37235 37238 31997
= 650 193
refl 9
law 37241
subst 37240 8 13 4359 37242
subst 35695 37235 31925 37239 37243
subst 35927 9 31925 37244 35699
intro 37245
gen 37246
mp 37228 37234 37247
gen 37248
mp 16 37225 37249
intro 37250
+ 6 193
s 35682
= 37252 37253
imp 10 37254
all 37255
+ 193 0
= 37257 31982
ind 10
+ 6 0
= 37260 1
subst 35869 1 24367 37186 35891
add0 193
law 37263
subst 37261 193 31982 37262 37264
mp 37258 37259 37265
+ 168 6
= 37267 1
s 7
s 31931
= 37270 1
s 9
s 650
= 37273 193
refl 37272
law 37275
subst 37274 9 35682 35702 37276
= 37270 193
refl 37269
law 37279
subst 37278 7 9 4359 37280
subst 37271 37272 37253 37277 37281
addS 6 1
law 37283
subst 37268 37269 37253 37282 37284
intro 37285
gen 37286
mp 37256 37266 37287
gen 37288
mp 12 37251 37289
intro 37290
+ 0 193
= 37292 193
imp 3 37293
all 37294
= 24366 0
ind 3
mp 37296 37297 20256
+ 0 6
= 37299 1
s 2
s 24963
= 37302 193
refl 37301
law 37304
subst 37303 2 1 4359 37305
addS 0 1
law 37307
subst 37300 37301 193 37306 37308
intro 37309
gen 37310
mp 37295 37298 37311
mp 4 37291 37312"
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
noncomputable def part15 := take Peanis.Theory.pa part14.rest 2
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
    (link Peanis.Theory.pa target part14.rest 2 result15 bodyOk))))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n4))) + n2)) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ n1)) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, ((((((((∀ n10 : Nat, ((((Nat.succ n1) + n10) = n5) → False)) → False) → (n8 = 0)) → ((((∀ n10 : Nat, (((n5 + n10) = n1) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((((n5 + n10) = n1) → (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n1) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n11) + n16) = (Nat.succ ((Nat.succ n1) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n1) * n15))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n5) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n12) + n16) = (Nat.succ ((Nat.succ n5) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n5) * n15))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n10) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n10) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n10) * n15))) + n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n12 * n13) * n8) = n11) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n5) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ (n13 * n0)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n5) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n5) * n11))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n7 = (n8 * n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ (n6 + n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 + n7))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * (Nat.succ n0))) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * (Nat.succ n0)))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)))) ∧ (((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n4))) + n2)))) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ n1))) → (∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, ((((∃ n10 : Nat, (((Nat.succ n1) + n10) = n5)) → (n8 = 0)) ∧ ((∃ n10 : Nat, ((n5 + n10) = n1)) → (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (((n5 + n10) = n1) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n1)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n11) + n16) = (Nat.succ ((Nat.succ n1) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n1) * n15))) + n11)))))))) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n5)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n12) + n16) = (Nat.succ ((Nat.succ n5) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n5) * n15))) + n12)))))))) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n10)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n10) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n10) * n15))) + n13)))))))) ∧ (((n12 * n13) * n8) = n11))))))))))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n5)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ (n13 * n0)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * n0))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n5) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n5) * n11))) + n9)))))))) ∧ (n7 = (n8 * n9)))))) ∧ ((∃ n8 : Nat, (((Nat.succ (n6 + n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 + n7))))))))))))))) → (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * (Nat.succ n0))) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * (Nat.succ n0)))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)))))))))))) :=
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
