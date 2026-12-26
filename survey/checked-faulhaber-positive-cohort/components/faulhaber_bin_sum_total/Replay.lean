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
v n11
s 66
+ 67 2
= 68 44
imp 69 8
all 70
imp 71 8
= 4 0
imp 72 73
+ 44 2
= 75 66
imp 76 8
all 77
imp 78 8
v n8
+ 80 22
v n14
= 81 82
s 1
+ 84 2
= 85 6
imp 86 8
all 87
imp 88 8
+ 13 1
= 12 90
imp 91 8
all 92
imp 93 8
imp 94 8
imp 89 95
imp 96 8
v n19
= 50 98
imp 99 8
all 100
imp 101 8
* 49 22
s 103
= 43 104
imp 105 8
all 106
imp 107 8
* 2 104
+ 109 4
= 25 110
imp 111 8
all 112
imp 113 8
imp 114 8
imp 108 115
imp 116 8
* 49 4
s 118
+ 119 2
s 49
* 121 22
s 122
= 120 123
imp 124 8
all 125
imp 126 8
* 2 123
+ 128 118
= 25 129
imp 130 8
all 131
imp 132 8
imp 133 8
imp 127 134
imp 135 8
imp 117 136
imp 102 137
all 138
all 139
s 44
+ 141 2
v n17
s 143
* 144 4
s 145
= 142 146
imp 147 8
all 148
imp 149 8
* 2 146
+ 151 44
= 12 152
imp 153 8
all 154
imp 155 8
imp 156 8
imp 150 157
imp 158 8
imp 159 8
imp 140 160
imp 161 8
imp 162 8
imp 97 163
imp 164 8
imp 165 8
all 166
imp 167 8
imp 168 8
all 169
imp 170 8
v n13
= 50 172
imp 173 8
all 174
imp 175 8
imp 176 137
all 177
all 178
+ 26 2
* 67 4
s 181
= 180 182
imp 183 8
all 184
imp 185 8
* 2 182
+ 187 25
= 12 188
imp 189 8
all 190
imp 191 8
imp 192 8
imp 186 193
imp 194 8
imp 195 8
imp 179 196
imp 197 8
imp 198 8
imp 97 199
imp 200 8
imp 201 8
all 202
imp 203 8
imp 204 8
all 205
imp 206 8
= 50 80
imp 208 8
all 209
imp 210 8
imp 211 137
all 212
all 213
v n6
s 215
* 216 4
s 217
= 24 218
imp 219 8
all 220
imp 221 8
* 2 218
+ 223 22
= 12 224
imp 225 8
all 226
imp 227 8
imp 228 8
imp 222 229
imp 230 8
imp 231 8
imp 214 232
imp 233 8
imp 234 8
imp 97 235
imp 236 8
imp 237 8
all 238
imp 239 8
imp 240 8
all 241
imp 242 8
* 4 2
* 244 44
= 245 12
imp 246 8
imp 243 247
imp 248 8
imp 249 8
imp 207 250
imp 251 8
imp 252 8
imp 171 253
imp 254 8
imp 255 8
imp 83 256
imp 257 8
imp 258 8
all 259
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
imp 79 270
imp 271 8
imp 74 272
imp 273 8
v n9
= 50 275
imp 276 8
all 277
imp 278 8
* 4 82
s 280
+ 281 2
= 282 123
imp 283 8
all 284
imp 285 8
+ 128 280
= 25 287
imp 288 8
all 289
imp 290 8
imp 291 8
imp 286 292
imp 293 8
imp 117 294
imp 279 295
all 296
all 297
v n7
s 299
* 300 4
s 301
= 24 302
imp 303 8
all 304
imp 305 8
* 2 302
+ 307 22
= 12 308
imp 309 8
all 310
imp 311 8
imp 312 8
imp 306 313
imp 314 8
imp 315 8
imp 298 316
imp 317 8
imp 318 8
imp 97 319
imp 320 8
imp 321 8
all 322
imp 323 8
imp 324 8
all 325
imp 326 8
= 12 244
imp 328 8
imp 327 329
imp 330 8
imp 331 8
imp 274 332
imp 333 8
imp 334 8
all 335
imp 336 8
imp 337 8
all 338
imp 339 8
+ 12 4
s 341
+ 342 2
s 23
* 344 25
s 345
= 343 346
imp 347 8
all 348
imp 349 8
* 2 346
+ 351 341
= 44 352
imp 353 8
all 354
imp 355 8
imp 356 8
imp 350 357
imp 358 8
imp 359 8
imp 340 360
imp 361 8
imp 362 8
imp 65 363
imp 364 8
imp 365 8
all 366
imp 367 8
imp 368 8
all 369
imp 370 8
imp 48 371
all 372
imp 373 8
imp 41 374
imp 375 8
imp 376 8
imp 21 377
imp 378 8
imp 379 8
all 380
imp 381 8
imp 382 8
all 383
imp 384 8
imp 385 8
all 386
imp 387 8
all 388
all 389
all 390"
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
v n9
s 273
+ 274 1
= 275 263
imp 276 89
all 277
imp 278 89
= 5 0
imp 279 280
+ 263 1
= 282 273
imp 283 89
all 284
imp 285 89
v n8
+ 287 112
v n12
= 288 289
s 51
+ 291 1
= 292 238
imp 293 89
all 294
imp 295 89
+ 243 51
= 17 297
imp 298 89
all 299
imp 300 89
imp 301 89
imp 296 302
imp 303 89
v n17
= 169 305
imp 306 89
all 307
imp 308 89
* 168 112
s 310
= 7 311
imp 312 89
all 313
imp 314 89
* 1 311
+ 316 5
= 127 317
imp 318 89
all 319
imp 320 89
imp 321 89
imp 315 322
imp 323 89
* 168 5
s 325
+ 326 1
s 168
* 328 112
s 329
= 327 330
imp 331 89
all 332
imp 333 89
* 1 330
+ 335 325
= 127 336
imp 337 89
all 338
imp 339 89
imp 340 89
imp 334 341
imp 342 89
imp 324 343
imp 309 344
all 345
all 346
s 263
+ 348 1
v n15
s 350
* 351 5
s 352
= 349 353
imp 354 89
all 355
imp 356 89
* 1 353
+ 358 263
= 17 359
imp 360 89
all 361
imp 362 89
imp 363 89
imp 357 364
imp 365 89
imp 366 89
imp 347 367
imp 368 89
imp 369 89
imp 304 370
imp 371 89
imp 372 89
all 373
imp 374 89
imp 375 89
all 376
imp 377 89
v n13
= 169 379
imp 380 89
all 381
imp 382 89
imp 383 344
all 384
all 385
s 127
+ 387 1
v n11
s 389
* 390 5
s 391
= 388 392
imp 393 89
all 394
imp 395 89
* 1 392
+ 397 127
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
imp 304 409
imp 410 89
imp 411 89
all 412
imp 413 89
imp 414 89
all 415
imp 416 89
= 169 287
imp 418 89
all 419
imp 420 89
imp 421 344
all 422
all 423
+ 256 1
v n6
s 426
* 427 5
s 428
= 425 429
imp 430 89
all 431
imp 432 89
* 1 429
+ 434 112
= 17 435
imp 436 89
all 437
imp 438 89
imp 439 89
imp 433 440
imp 441 89
imp 442 89
imp 424 443
imp 444 89
imp 445 89
imp 304 446
imp 447 89
imp 448 89
all 449
imp 450 89
imp 451 89
all 452
imp 453 89
* 59 263
= 455 17
imp 456 89
imp 454 457
imp 458 89
imp 459 89
imp 417 460
imp 461 89
imp 462 89
imp 378 463
imp 464 89
imp 465 89
imp 290 466
imp 467 89
imp 468 89
all 469
imp 470 89
imp 471 89
all 472
imp 473 89
imp 474 89
all 475
imp 476 89
imp 477 89
all 478
imp 479 89
imp 286 480
imp 481 89
imp 281 482
imp 483 89
= 169 273
imp 485 89
all 486
imp 487 89
* 5 289
s 489
+ 490 1
= 491 330
imp 492 89
all 493
imp 494 89
+ 335 489
= 127 496
imp 497 89
all 498
imp 499 89
imp 500 89
imp 495 501
imp 502 89
imp 324 503
imp 488 504
all 505
all 506
v n7
s 508
* 509 5
s 510
= 425 511
imp 512 89
all 513
imp 514 89
* 1 511
+ 516 112
= 17 517
imp 518 89
all 519
imp 520 89
imp 521 89
imp 515 522
imp 523 89
imp 524 89
imp 507 525
imp 526 89
imp 527 89
imp 304 528
imp 529 89
imp 530 89
all 531
imp 532 89
imp 533 89
all 534
imp 535 89
= 17 59
imp 537 89
imp 536 538
imp 539 89
imp 540 89
imp 484 541
imp 542 89
imp 543 89
all 544
imp 545 89
imp 546 89
all 547
imp 548 89
s 18
+ 550 1
s 256
* 552 127
s 553
= 551 554
imp 555 89
all 556
imp 557 89
* 1 554
+ 559 18
= 263 560
imp 561 89
all 562
imp 563 89
imp 564 89
imp 558 565
imp 566 89
imp 567 89
imp 549 568
imp 569 89
imp 570 89
imp 272 571
imp 572 89
imp 573 89
all 574
imp 575 89
imp 576 89
all 577
imp 578 89
imp 255 579
all 580
imp 581 89
imp 251 582
imp 583 89
imp 584 89
imp 251 585
imp 586 89
imp 587 89
all 588
imp 589 89
imp 590 89
all 591
imp 592 89
all 593
all 594
= 0 0
imp 186 596
+ 127 112
= 598 263
v n10
= 169 600
imp 601 89
all 602
imp 603 89
imp 604 344
all 605
all 606
s 287
* 608 5
s 609
= 349 610
imp 611 89
all 612
imp 613 89
* 1 610
+ 615 263
= 17 616
imp 617 89
all 618
imp 619 89
imp 620 89
imp 614 621
imp 622 89
imp 623 89
imp 607 624
imp 625 89
imp 626 89
imp 304 627
imp 628 89
imp 629 89
all 630
imp 631 89
imp 632 89
all 633
imp 634 89
imp 488 344
all 636
all 637
= 388 511
imp 639 89
all 640
imp 641 89
+ 516 127
= 17 643
imp 644 89
all 645
imp 646 89
imp 647 89
imp 642 648
imp 649 89
imp 650 89
imp 638 651
imp 652 89
imp 653 89
imp 304 654
imp 655 89
imp 656 89
all 657
imp 658 89
imp 659 89
all 660
imp 661 89
* 59 0
= 663 17
imp 664 89
imp 454 665
imp 666 89
imp 667 89
imp 662 668
imp 669 89
imp 670 89
imp 635 671
imp 672 89
imp 673 89
imp 599 674
imp 675 89
imp 676 89
all 677
imp 678 89
imp 679 89
all 680
imp 681 89
imp 682 89
all 683
imp 684 89
imp 685 89
all 686
imp 687 89
imp 204 688
imp 689 89
imp 597 690
imp 691 89
imp 186 692
all 693
all 694
= 169 0
imp 696 89
all 697
imp 698 89
imp 699 344
all 700
all 701
imp 304 89
imp 702 703
imp 704 89
imp 705 89
imp 304 706
imp 707 89
imp 708 89
all 709
imp 710 89
imp 711 89
all 712
imp 713 89
= 231 17
imp 715 89
all 716
imp 717 89
= 231 5
imp 719 89
all 720
imp 721 89
= 231 69
imp 723 89
all 724
imp 725 89
imp 722 726
imp 718 727
all 728
all 729
* 112 1
= 731 17
imp 732 89
all 733
imp 734 89
= 731 69
imp 736 89
all 737
imp 738 89
imp 735 739
all 740
all 741
all 742
imp 173 108
all 744
all 745
= 25 69
imp 747 89
all 748
imp 749 89
imp 722 750
all 751
all 752
= 8 112
imp 754 89
all 755
imp 756 89
= 59 17
imp 758 89
all 759
imp 760 89
imp 757 761
imp 722 762
all 763
imp 121 89
imp 764 765
imp 766 89
imp 767 89
imp 722 768
imp 769 89
imp 770 89
all 771
imp 772 89
all 773
all 774
= 7 256
imp 776 89
all 777
imp 778 89
* 256 1
+ 780 5
= 781 17
imp 782 89
all 783
imp 784 89
imp 785 89
imp 779 786
imp 787 89
imp 788 89
all 789
imp 790 89
all 791
all 792
* 311 1
+ 794 5
= 795 127
imp 796 89
all 797
imp 798 89
imp 799 89
imp 315 800
imp 801 89
imp 802 324
all 803
all 804
all 805
all 806
imp 324 89
all 808
imp 809 89
all 810
all 811
all 812
imp 722 197
all 814
* 5 5
* 5 816
s 817
= 58 818
imp 819 89
all 820
imp 821 89
imp 722 822
all 823
* 112 17
* 825 59
* 148 70
= 826 827
all 828
all 829
all 830
all 831
= 231 127
imp 833 89
all 834
imp 835 89
= 8 127
imp 837 89
all 838
imp 839 89
= 59 263
imp 841 89
all 842
imp 843 89
imp 840 844
imp 722 845
all 846
= 25 112
imp 848 89
all 849
imp 850 89
= 7 17
imp 852 89
all 853
imp 854 89
* 168 263
s 856
* 857 5
* 256 263
s 859
* 860 1
s 861
= 858 862
imp 863 89
all 864
imp 865 89
imp 866 89
all 867
imp 868 89
imp 855 869
imp 851 870
imp 847 871
imp 836 872
all 873
all 874
all 875
all 876
s 70
* 5 878
+ 879 1
* 17 880
s 881
s 69
* 883 878
= 882 884
all 885
all 886
all 887
= 59 112
imp 889 89
all 890
imp 891 89
imp 204 892
imp 722 893
all 894
= 7 112
imp 896 89
all 897
imp 898 89
* 6 127
s 900
* 901 1
* 258 17
s 903
= 902 904
imp 905 89
all 906
imp 907 89
imp 899 908
all 909
imp 910 89
all 911
imp 912 89
imp 895 913
imp 718 914
all 915
all 916
s 780
+ 825 5
* 918 919
+ 17 920
* 1 919
+ 922 17
* 923 256
+ 924 5
= 921 925
all 926
all 927
all 928
all 929
* 258 1
= 931 5
imp 932 89
all 933
imp 934 89
+ 263 5
= 936 265
imp 937 89
all 938
imp 939 89
imp 940 89
imp 262 941
imp 942 89
imp 935 943
imp 272 944
all 945
all 946
all 947
all 948
all 949
= 231 112
imp 951 89
all 952
imp 953 89
= 59 127
imp 955 89
all 956
imp 957 89
imp 757 958
imp 722 959
all 960
= 5 265
imp 962 89
all 963
imp 964 89
imp 965 89
imp 262 966
imp 967 89
= 169 263
imp 969 89
all 970
imp 971 89
* 168 426
s 973
= 7 974
imp 975 89
all 976
imp 977 89
* 1 974
+ 979 5
= 508 980
imp 981 89
all 982
imp 983 89
imp 984 89
imp 978 985
imp 986 89
= 112 980
imp 988 89
all 989
imp 990 89
imp 991 89
imp 978 992
imp 993 89
imp 987 994
imp 972 995
all 996
all 997
imp 998 89
imp 968 999
imp 1000 89
imp 1001 89
all 1002
imp 1003 89
imp 757 1004
imp 961 1005
imp 954 1006
all 1007
all 1008
all 1009
all 1010
imp 324 840
all 1012
all 1013
all 1014
all 1015
imp 200 855
all 1017
all 1018
= 388 348
imp 1020 89
all 1021
imp 1022 89
* 387 5
+ 1024 112
= 1025 263
* 387 1
+ 1027 17
= 1028 263
imp 1029 204
imp 1026 1030
imp 1023 1031
all 1032
all 1033
all 1034
all 1035
all 1036
all 1037
= 169 256
imp 1039 89
all 1040
imp 1041 89
+ 780 17
= 1043 127
imp 1044 89
all 1045
imp 1046 89
imp 1047 89
imp 1042 1048
imp 1049 89
= 781 127
imp 1051 89
all 1052
imp 1053 89
imp 1054 89
imp 779 1055
imp 1056 89
imp 1057 104
imp 1050 1058
all 1059
all 1060
all 1061
all 1062
imp 324 802
all 1064
all 1065
all 1066
all 1067
= 7 258
imp 1069 89
all 1070
imp 1071 89
+ 264 5
= 263 1073
imp 1074 89
all 1075
imp 1076 89
imp 1077 89
imp 1072 1078
imp 1079 89
imp 1080 104
imp 272 1081
all 1082
all 1083
all 1084
all 1085
all 1086
= 128 5
imp 1088 89
all 1089
imp 1090 89
* 168 127
s 1092
= 7 1093
imp 1094 89
all 1095
imp 1096 89
* 1 1093
+ 1098 5
= 112 1099
imp 1100 89
all 1101
imp 1102 89
imp 1103 89
imp 1097 1104
imp 1105 89
imp 987 1106
imp 972 1107
all 1108
all 1109
imp 1110 89
all 1111
imp 1112 89
imp 1091 1113
imp 764 1114
imp 722 1115
all 1116
all 1117
all 1118
all 1119
s 1024
= 425 1121
imp 1122 89
all 1123
imp 1124 89
* 1 1121
+ 1126 112
= 17 1127
imp 1128 89
all 1129
imp 1130 89
imp 1131 89
imp 1125 1132
imp 1133 89
= 169 426
imp 1135 89
all 1136
imp 1137 89
* 168 508
s 1139
= 7 1140
imp 1141 89
all 1142
imp 1143 89
* 1 1140
+ 1145 5
= 287 1146
imp 1147 89
all 1148
imp 1149 89
imp 1150 89
imp 1144 1151
imp 1152 89
imp 1153 324
imp 1138 1154
all 1155
all 1156
imp 1157 89
imp 1134 1158
imp 1159 89
imp 1160 89
all 1161
imp 1162 89
imp 1163 89
all 1164
imp 1165 89
all 1166
all 1167
all 1168
all 1169
* 168 287
s 1171
= 7 1172
imp 1173 89
all 1174
imp 1175 89
* 1 1172
+ 1177 5
= 273 1178
imp 1179 89
all 1180
imp 1181 89
imp 1182 89
imp 1176 1183
imp 1184 89
imp 1185 987
imp 972 1186
all 1187
all 1188
= 169 112
imp 1190 89
all 1191
imp 1192 89
= 263 1099
imp 1194 89
all 1195
imp 1196 89
imp 1197 89
imp 1097 1198
imp 1199 89
imp 1200 987
imp 1193 1201
imp 1189 1202
all 1203
all 1204
all 1205
all 1206
all 1207
all 1208
all 1209
imp 1138 344
all 1211
all 1212
imp 1134 89
imp 1213 1214
imp 1215 89
imp 1216 89
imp 304 1217
imp 1218 89
imp 1219 89
all 1220
imp 1221 89
imp 1222 89
all 1223
imp 1224 89
= 169 427
imp 1226 89
all 1227
imp 1228 89
imp 1229 344
all 1230
all 1231
* 387 112
s 1233
+ 1234 1
s 387
* 1236 5
s 1237
= 1235 1238
imp 1239 89
all 1240
imp 1241 89
* 1 1238
+ 1243 1233
= 17 1244
imp 1245 89
all 1246
imp 1247 89
imp 1248 89
imp 1242 1249
imp 1250 89
imp 1251 89
imp 1232 1252
imp 1253 89
imp 1254 89
imp 304 1255
imp 1256 89
imp 1257 89
all 1258
imp 1259 89
imp 1260 89
all 1261
imp 1262 89
imp 1225 1263
all 1264
all 1265
imp 1225 89
all 1267
imp 1268 89
all 1269
+ 263 112
= 1271 426
= 169 389
imp 1273 89
all 1274
imp 1275 89
imp 1276 344
all 1277
all 1278
* 274 5
s 1280
= 349 1281
imp 1282 89
all 1283
imp 1284 89
* 1 1281
+ 1286 263
= 17 1287
imp 1288 89
all 1289
imp 1290 89
imp 1291 89
imp 1285 1292
imp 1293 89
imp 1294 89
imp 1279 1295
imp 1296 89
imp 1297 89
imp 304 1298
imp 1299 89
imp 1300 89
all 1301
imp 1302 89
imp 1303 89
all 1304
imp 1305 89
= 388 610
imp 1307 89
all 1308
imp 1309 89
+ 615 127
= 17 1311
imp 1312 89
all 1313
imp 1314 89
imp 1315 89
imp 1310 1316
imp 1317 89
imp 1318 89
imp 607 1319
imp 1320 89
imp 1321 89
imp 304 1322
imp 1323 89
imp 1324 89
all 1325
imp 1326 89
imp 1327 89
all 1328
imp 1329 89
* 59 127
= 1331 17
+ 509 1
= 1333 426
imp 1334 89
all 1335
imp 1336 89
= 127 0
imp 1337 1338
+ 426 1
= 1340 508
imp 1341 89
all 1342
imp 1343 89
+ 273 112
= 1345 600
= 169 350
imp 1347 89
all 1348
imp 1349 89
imp 1350 344
all 1351
all 1352
s 379
* 1354 5
s 1355
= 349 1356
imp 1357 89
all 1358
imp 1359 89
* 1 1356
+ 1361 263
= 17 1362
imp 1363 89
all 1364
imp 1365 89
imp 1366 89
imp 1360 1367
imp 1368 89
imp 1369 89
imp 1353 1370
imp 1371 89
imp 1372 89
imp 304 1373
imp 1374 89
imp 1375 89
all 1376
imp 1377 89
imp 1378 89
all 1379
imp 1380 89
v n14
= 169 1382
imp 1383 89
all 1384
imp 1385 89
imp 1386 344
all 1387
all 1388
s 289
* 1390 5
s 1391
= 388 1392
imp 1393 89
all 1394
imp 1395 89
* 1 1392
+ 1397 127
= 17 1398
imp 1399 89
all 1400
imp 1401 89
imp 1402 89
imp 1396 1403
imp 1404 89
imp 1405 89
imp 1389 1406
imp 1407 89
imp 1408 89
imp 304 1409
imp 1410 89
imp 1411 89
all 1412
imp 1413 89
imp 1414 89
all 1415
imp 1416 89
* 59 287
= 1418 17
imp 1419 89
imp 454 1420
imp 1421 89
imp 1422 89
imp 1417 1423
imp 1424 89
imp 1425 89
imp 1381 1426
imp 1427 89
imp 1428 89
imp 1346 1429
imp 1430 89
imp 1431 89
all 1432
imp 1433 89
imp 1434 89
all 1435
imp 1436 89
imp 1437 89
all 1438
imp 1439 89
imp 1440 89
all 1441
imp 1442 89
imp 1344 1443
imp 1444 89
imp 1339 1445
imp 1446 89
imp 1332 1447
imp 454 1448
imp 1330 1449
imp 1306 1450
imp 1272 1451
all 1452
all 1453
all 1454
all 1455
all 1456
all 1457
all 1458
= 51 0
imp 255 1460
+ 0 112
= 1462 127
= 349 511
imp 1464 89
all 1465
imp 1466 89
+ 516 263
= 17 1468
imp 1469 89
all 1470
imp 1471 89
imp 1472 89
imp 1467 1473
imp 1474 89
imp 1475 89
imp 638 1476
imp 1477 89
imp 1478 89
imp 304 1479
imp 1480 89
imp 1481 89
all 1482
imp 1483 89
imp 1484 89
all 1485
imp 1486 89
= 388 238
imp 1488 89
all 1489
imp 1490 89
+ 243 127
= 17 1492
imp 1493 89
all 1494
imp 1495 89
imp 1496 89
imp 1491 1497
imp 1498 89
imp 1499 89
imp 702 1500
imp 1501 89
imp 1502 89
imp 304 1503
imp 1504 89
imp 1505 89
all 1506
imp 1507 89
imp 1508 89
all 1509
imp 1510 89
* 59 51
= 1512 17
imp 1513 89
imp 454 1514
imp 1515 89
imp 1516 89
imp 1511 1517
imp 1518 89
imp 1519 89
imp 1487 1520
imp 1521 89
imp 1522 89
imp 1463 1523
imp 1524 89
imp 1525 89
all 1526
imp 1527 89
imp 1528 89
all 1529
imp 1530 89
imp 1531 89
all 1532
imp 1533 89
imp 1534 89
all 1535
imp 1536 89
imp 97 1537
imp 1538 89
imp 1461 1539
imp 1540 89
all 1541
imp 186 89
imp 1543 204
all 1544
all 1545
= 425 238
imp 1547 89
all 1548
imp 1549 89
+ 243 112
= 17 1551
imp 1552 89
all 1553
imp 1554 89
imp 1555 89
imp 1550 1556
imp 1557 89
imp 1558 89
imp 702 1559
imp 1560 89
imp 1561 89
imp 304 1562
imp 1563 89
imp 1564 89
all 1565
imp 1566 89
imp 1567 89
all 1568
imp 1569 89
= 1 51
imp 1570 1571
all 1572
= 425 1238
imp 1574 89
all 1575
imp 1576 89
+ 1243 112
= 17 1578
imp 1579 89
all 1580
imp 1581 89
imp 1582 89
imp 1577 1583
imp 1584 89
imp 1585 89
imp 1232 1586
imp 1587 89
imp 1588 89
imp 304 1589
imp 1590 89
imp 1591 89
all 1592
imp 1593 89
imp 1594 89
all 1595
imp 1596 89
= 169 508
imp 1598 89
all 1599
imp 1600 89
imp 1601 344
all 1602
all 1603
* 348 5
s 1605
= 425 1606
imp 1607 89
all 1608
imp 1609 89
* 1 1606
+ 1611 112
= 17 1612
imp 1613 89
all 1614
imp 1615 89
imp 1616 89
imp 1610 1617
imp 1618 89
imp 1619 89
imp 1604 1620
imp 1621 89
imp 1622 89
imp 304 1623
imp 1624 89
imp 1625 89
all 1626
imp 1627 89
imp 1628 89
all 1629
imp 1630 89
* 168 1
= 5 1632
imp 1633 89
imp 1631 1634
imp 1635 89
imp 1636 89
all 1637
imp 1638 89
imp 1597 1639
all 1640
all 1641
= 388 1606
imp 1643 89
all 1644
imp 1645 89
+ 1611 127
= 17 1647
imp 1648 89
all 1649
imp 1650 89
imp 1651 89
imp 1646 1652
imp 1653 89
imp 1654 89
imp 1604 1655
imp 1656 89
imp 1657 89
imp 304 1658
imp 1659 89
imp 1660 89
all 1661
imp 1662 89
imp 1663 89
all 1664
imp 1665 89
imp 1631 104
imp 1666 1667
all 1668
all 1669
all 1670
imp 454 1332
imp 1330 1672
imp 1306 1673
imp 1272 1674
imp 1447 1675
all 1676
all 1677
all 1678
all 1679
all 1680
all 1681
all 1682
+ 256 17
= 1684 127
= 349 127
imp 1686 89
all 1687
imp 1688 89
imp 1689 280
= 128 263
imp 1691 89
all 1692
imp 1693 89
+ 508 112
= 1695 287
= 349 392
imp 1697 89
all 1698
imp 1699 89
+ 397 263
= 17 1701
imp 1702 89
all 1703
imp 1704 89
imp 1705 89
imp 1700 1706
imp 1707 89
imp 1708 89
imp 386 1709
imp 1710 89
imp 1711 89
imp 304 1712
imp 1713 89
imp 1714 89
all 1715
imp 1716 89
imp 1717 89
all 1718
imp 1719 89
= 169 289
imp 1721 89
all 1722
imp 1723 89
imp 1724 344
all 1725
all 1726
s 600
* 1728 5
s 1729
= 388 1730
imp 1731 89
all 1732
imp 1733 89
* 1 1730
+ 1735 127
= 17 1736
imp 1737 89
all 1738
imp 1739 89
imp 1740 89
imp 1734 1741
imp 1742 89
imp 1743 89
imp 1727 1744
imp 1745 89
imp 1746 89
imp 304 1747
imp 1748 89
imp 1749 89
all 1750
imp 1751 89
imp 1752 89
all 1753
imp 1754 89
imp 1755 460
imp 1756 89
imp 1757 89
imp 1720 1758
imp 1759 89
imp 1760 89
imp 1696 1761
imp 1762 89
imp 1763 89
all 1764
imp 1765 89
imp 1766 89
all 1767
imp 1768 89
imp 1769 89
all 1770
imp 1771 89
imp 1772 89
all 1773
imp 1774 89
imp 1694 1775
imp 1776 89
imp 1690 1777
imp 1778 89
= 349 387
imp 1780 89
all 1781
imp 1782 89
imp 1783 191
= 388 263
imp 1785 89
all 1786
imp 1787 89
+ 509 112
= 1789 287
= 169 1390
imp 1791 89
all 1792
imp 1793 89
imp 1794 344
all 1795
all 1796
s 1728
* 1798 5
s 1799
= 388 1800
imp 1801 89
all 1802
imp 1803 89
* 1 1800
+ 1805 127
= 17 1806
imp 1807 89
all 1808
imp 1809 89
imp 1810 89
imp 1804 1811
imp 1812 89
imp 1813 89
imp 1797 1814
imp 1815 89
imp 1816 89
imp 304 1817
imp 1818 89
imp 1819 89
all 1820
imp 1821 89
imp 1822 89
all 1823
imp 1824 89
imp 1332 89
imp 454 1826
imp 1827 89
imp 1828 89
imp 1825 1829
imp 1830 89
imp 1831 89
imp 1720 1832
imp 1833 89
imp 1834 89
imp 1790 1835
imp 1836 89
imp 1837 89
all 1838
imp 1839 89
imp 1840 89
all 1841
imp 1842 89
imp 1843 89
all 1844
imp 1845 89
imp 1846 89
all 1847
imp 1848 89
imp 1788 1849
imp 1850 89
imp 1784 1851
imp 1852 89
s 348
+ 1854 1
= 1855 387
imp 1856 89
all 1857
imp 1858 89
imp 1859 216
= 1789 608
= 169 1354
imp 1862 89
all 1863
imp 1864 89
imp 1865 344
all 1866
all 1867
s 390
* 1869 5
s 1870
= 349 1871
imp 1872 89
all 1873
imp 1874 89
* 1 1871
+ 1876 263
= 17 1877
imp 1878 89
all 1879
imp 1880 89
imp 1881 89
imp 1875 1882
imp 1883 89
imp 1884 89
imp 1868 1885
imp 1886 89
imp 1887 89
imp 304 1888
imp 1889 89
imp 1890 89
all 1891
imp 1892 89
imp 1893 89
all 1894
imp 1895 89
+ 263 127
* 59 1897
= 1898 17
imp 1899 89
imp 454 1900
imp 1901 89
imp 1902 89
imp 1825 1903
imp 1904 89
imp 1905 89
imp 1896 1906
imp 1907 89
imp 1908 89
imp 1861 1909
imp 1910 89
imp 1911 89
all 1912
imp 1913 89
imp 1914 89
all 1915
imp 1916 89
imp 1917 89
all 1918
imp 1919 89
imp 1920 89
all 1921
imp 1922 89
imp 1023 1923
imp 1924 89
imp 1860 1925
imp 1926 89
imp 1853 1927
imp 1779 1928
imp 1685 1929
all 1930
all 1931
all 1932
all 1933
all 1934
imp 1225 722
all 1936
all 1937
= 425 17
imp 1939 89
all 1940
imp 1941 89
imp 1942 191
imp 1330 1829
imp 1944 89
imp 1945 89
imp 1306 1946
imp 1947 89
imp 1948 89
imp 1272 1949
imp 1950 89
imp 1951 89
all 1952
imp 1953 89
imp 1954 89
all 1955
imp 1956 89
imp 1957 89
all 1958
imp 1959 89
imp 1960 89
all 1961
imp 1962 89
imp 851 1963
imp 1964 89
imp 1943 1965
imp 1966 89
imp 1967 191
imp 1942 1968
all 1969
all 1970
all 1971
= 388 112
imp 1973 89
all 1974
imp 1975 89
imp 1976 280
= 113 127
imp 1978 89
all 1979
imp 1980 89
+ 426 112
= 1982 508
= 349 1730
imp 1984 89
all 1985
imp 1986 89
+ 1735 263
= 17 1988
imp 1989 89
all 1990
imp 1991 89
imp 1992 89
imp 1987 1993
imp 1994 89
imp 1995 89
imp 1727 1996
imp 1997 89
imp 1998 89
imp 304 1999
imp 2000 89
imp 2001 89
all 2002
imp 2003 89
imp 2004 89
all 2005
imp 2006 89
= 388 1281
imp 2008 89
all 2009
imp 2010 89
+ 1286 127
= 17 2012
imp 2013 89
all 2014
imp 2015 89
imp 2016 89
imp 2011 2017
imp 2018 89
imp 2019 89
imp 1279 2020
imp 2021 89
imp 2022 89
imp 304 2023
imp 2024 89
imp 2025 89
all 2026
imp 2027 89
imp 2028 89
all 2029
imp 2030 89
imp 2031 460
imp 2032 89
imp 2033 89
imp 2007 2034
imp 2035 89
imp 2036 89
imp 1983 2037
imp 2038 89
imp 2039 89
all 2040
imp 2041 89
imp 2042 89
all 2043
imp 2044 89
imp 2045 89
all 2046
imp 2047 89
imp 2048 89
all 2049
imp 2050 89
imp 1981 2051
imp 2052 89
imp 1977 2053
imp 2054 89
imp 1976 191
imp 2031 1829
imp 2057 89
imp 2058 89
imp 2007 2059
imp 2060 89
imp 2061 89
imp 1983 2062
imp 2063 89
imp 2064 89
all 2065
imp 2066 89
imp 2067 89
all 2068
imp 2069 89
imp 2070 89
all 2071
imp 2072 89
imp 2073 89
all 2074
imp 2075 89
imp 1981 2076
imp 2077 89
imp 2056 2078
imp 2079 89
imp 2080 104
imp 2055 2081
all 2082
all 2083
all 2084
all 2085
imp 180 1460
= 598 127
imp 662 1517
imp 2089 89
imp 2090 89
imp 1487 2091
imp 2092 89
imp 2093 89
imp 2088 2094
imp 2095 89
imp 2096 89
all 2097
imp 2098 89
imp 2099 89
all 2100
imp 2101 89
imp 2102 89
all 2103
imp 2104 89
imp 2105 89
all 2106
imp 2107 89
imp 92 2108
imp 2109 89
imp 2087 2110
imp 2111 89
all 2112
= 388 256
imp 2114 89
all 2115
imp 2116 89
imp 2117 191
= 425 127
imp 2119 89
all 2120
imp 2121 89
+ 427 112
= 2123 508
= 169 390
imp 2125 89
all 2126
imp 2127 89
imp 2128 344
all 2129
all 2130
s 274
* 2132 5
s 2133
= 388 2134
imp 2135 89
all 2136
imp 2137 89
* 1 2134
+ 2139 127
= 17 2140
imp 2141 89
all 2142
imp 2143 89
imp 2144 89
imp 2138 2145
imp 2146 89
imp 2147 89
imp 2131 2148
imp 2149 89
imp 2150 89
imp 304 2151
imp 2152 89
imp 2153 89
all 2154
imp 2155 89
imp 2156 89
all 2157
imp 2158 89
imp 2159 1829
imp 2160 89
imp 2161 89
imp 2007 2162
imp 2163 89
imp 2164 89
imp 2124 2165
imp 2166 89
imp 2167 89
all 2168
imp 2169 89
imp 2170 89
all 2171
imp 2172 89
imp 2173 89
all 2174
imp 2175 89
imp 2176 89
all 2177
imp 2178 89
imp 2122 2179
imp 2180 89
imp 2118 2181
imp 2182 89
+ 1236 1
= 2184 256
imp 2185 89
all 2186
imp 2187 89
imp 2188 216
= 425 387
imp 2190 89
all 2191
imp 2192 89
= 2123 509
= 349 1800
imp 2195 89
all 2196
imp 2197 89
+ 1805 263
= 17 2199
imp 2200 89
all 2201
imp 2202 89
imp 2203 89
imp 2198 2204
imp 2205 89
imp 2206 89
imp 1797 2207
imp 2208 89
imp 2209 89
imp 304 2210
imp 2211 89
imp 2212 89
all 2213
imp 2214 89
imp 2215 89
all 2216
imp 2217 89
imp 2159 1903
imp 2219 89
imp 2220 89
imp 2218 2221
imp 2222 89
imp 2223 89
imp 2194 2224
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
imp 2193 2238
imp 2239 89
imp 2189 2240
imp 2241 89
imp 2183 2242
imp 2055 2243
all 2244
all 2245
all 2246
all 2247
imp 1967 89
all 2249
imp 2250 89
all 2251
all 2252
* 5 263
s 2254
+ 2255 1
= 2256 330
imp 2257 89
all 2258
imp 2259 89
+ 335 2254
= 127 2261
imp 2262 89
all 2263
imp 2264 89
imp 2265 89
imp 2260 2266
imp 2267 89
imp 324 2268
imp 699 2269
all 2270
all 2271
imp 2272 703
imp 2273 89
imp 2274 89
imp 304 2275
imp 2276 89
imp 2277 89
all 2278
imp 2279 89
imp 2280 89
all 2281
imp 2282 89
all 2283
* 5 508
s 2285
+ 2286 1
= 2287 330
imp 2288 89
all 2289
imp 2290 89
+ 335 2285
= 127 2292
imp 2293 89
all 2294
imp 2295 89
imp 2296 89
imp 2291 2297
imp 2298 89
imp 324 2299
imp 1138 2300
all 2301
all 2302
imp 2303 1214
imp 2304 89
imp 2305 89
imp 304 2306
imp 2307 89
imp 2308 89
all 2309
imp 2310 89
imp 2311 89
all 2312
imp 2313 89
imp 1229 2300
all 2315
all 2316
* 112 263
s 2318
+ 2319 1
= 2320 1238
imp 2321 89
all 2322
imp 2323 89
+ 1243 2318
= 17 2325
imp 2326 89
all 2327
imp 2328 89
imp 2329 89
imp 2324 2330
imp 2331 89
imp 2332 89
imp 2317 2333
imp 2334 89
imp 2335 89
imp 304 2336
imp 2337 89
imp 2338 89
all 2339
imp 2340 89
imp 2341 89
all 2342
imp 2343 89
imp 2314 2344
all 2345
all 2346
all 2347
imp 2314 89
all 2349
imp 2350 89
all 2351
all 2352
= 7 426
imp 2354 89
all 2355
imp 2356 89
+ 1390 1
= 2358 263
imp 2359 89
all 2360
imp 2361 89
imp 2362 280
= 282 289
imp 2364 89
all 2365
imp 2366 89
= 288 350
v n20
= 169 2369
imp 2370 89
all 2371
imp 2372 89
imp 2373 344
all 2374
all 2375
v n18
s 2377
* 2378 5
s 2379
= 349 2380
imp 2381 89
all 2382
imp 2383 89
* 1 2380
+ 2385 263
= 17 2386
imp 2387 89
all 2388
imp 2389 89
imp 2390 89
imp 2384 2391
imp 2392 89
imp 2393 89
imp 2376 2394
imp 2395 89
imp 2396 89
imp 304 2397
imp 2398 89
imp 2399 89
all 2400
imp 2401 89
imp 2402 89
all 2403
imp 2404 89
imp 2405 463
imp 2406 89
imp 2407 89
imp 2368 2408
imp 2409 89
imp 2410 89
all 2411
imp 2412 89
imp 2413 89
all 2414
imp 2415 89
imp 2416 89
all 2417
imp 2418 89
imp 2419 89
all 2420
imp 2421 89
imp 2367 2422
imp 2423 89
imp 2363 2424
imp 2425 89
* 5 350
s 2427
+ 2428 1
= 2429 330
imp 2430 89
all 2431
imp 2432 89
+ 335 2427
= 127 2434
imp 2435 89
all 2436
imp 2437 89
imp 2438 89
imp 2433 2439
imp 2440 89
imp 324 2441
imp 488 2442
all 2443
all 2444
imp 2445 525
imp 2446 89
imp 2447 89
imp 304 2448
imp 2449 89
imp 2450 89
all 2451
imp 2452 89
imp 2453 89
all 2454
imp 2455 89
imp 2456 538
imp 2457 89
imp 2458 89
imp 2426 2459
imp 2460 89
imp 2461 89
all 2462
imp 2463 89
imp 2464 89
all 2465
imp 2466 89
imp 2467 568
imp 2468 89
imp 2469 89
imp 272 2470
imp 2471 89
imp 2472 89
all 2473
imp 2474 89
imp 2475 89
all 2476
imp 2477 89
imp 2357 2478
all 2479
imp 2480 89
imp 1654 2481
imp 2482 89
imp 2483 89
imp 251 2484
imp 2485 89
imp 2486 89
all 2487
imp 2488 89
imp 2489 89
all 2490
imp 2491 89
= 1333 263
imp 2493 89
all 2494
imp 2495 89
imp 2496 280
= 282 508
imp 2498 89
all 2499
imp 2500 89
= 288 600
imp 1381 463
imp 2503 89
imp 2504 89
imp 2502 2505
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
imp 2501 2519
imp 2520 89
imp 2497 2521
imp 2522 89
* 5 600
s 2524
+ 2525 1
= 2526 330
imp 2527 89
all 2528
imp 2529 89
+ 335 2524
= 127 2531
imp 2532 89
all 2533
imp 2534 89
imp 2535 89
imp 2530 2536
imp 2537 89
imp 324 2538
imp 488 2539
all 2540
all 2541
imp 2542 525
imp 2543 89
imp 2544 89
imp 304 2545
imp 2546 89
imp 2547 89
all 2548
imp 2549 89
imp 2550 89
all 2551
imp 2552 89
imp 2553 538
imp 2554 89
imp 2555 89
imp 2523 2556
imp 2557 89
imp 2558 89
all 2559
imp 2560 89
imp 2561 89
all 2562
imp 2563 89
s 598
+ 2565 1
* 1854 5
s 2567
= 2566 2568
imp 2569 89
all 2570
imp 2571 89
* 1 2568
+ 2573 598
= 17 2574
imp 2575 89
all 2576
imp 2577 89
imp 2578 89
imp 2572 2579
imp 2580 89
= 7 427
imp 2582 89
all 2583
imp 2584 89
imp 2585 2478
all 2586
imp 2587 89
imp 2581 2588
imp 2589 89
imp 2590 89
imp 251 2591
imp 2592 89
imp 2593 89
all 2594
imp 2595 89
imp 2596 89
all 2597
imp 2598 89
imp 2564 2599
imp 2492 2600
all 2601
all 2602
all 2603
all 2604
all 2605
= 7 263
imp 2607 89
all 2608
imp 2609 89
+ 390 1
= 2611 263
imp 2612 89
all 2613
imp 2614 89
imp 2615 280
= 282 389
imp 2617 89
all 2618
imp 2619 89
= 288 1382
v n19
= 169 2622
imp 2623 89
all 2624
imp 2625 89
imp 2626 344
all 2627
all 2628
s 305
* 2630 5
s 2631
= 349 2632
imp 2633 89
all 2634
imp 2635 89
* 1 2632
+ 2637 263
= 17 2638
imp 2639 89
all 2640
imp 2641 89
imp 2642 89
imp 2636 2643
imp 2644 89
imp 2645 89
imp 2629 2646
imp 2647 89
imp 2648 89
imp 304 2649
imp 2650 89
imp 2651 89
all 2652
imp 2653 89
imp 2654 89
all 2655
imp 2656 89
imp 2657 463
imp 2658 89
imp 2659 89
imp 2621 2660
imp 2661 89
imp 2662 89
all 2663
imp 2664 89
imp 2665 89
all 2666
imp 2667 89
imp 2668 89
all 2669
imp 2670 89
imp 2671 89
all 2672
imp 2673 89
imp 2620 2674
imp 2675 89
imp 2616 2676
imp 2677 89
* 5 1382
s 2679
+ 2680 1
= 2681 330
imp 2682 89
all 2683
imp 2684 89
+ 335 2679
= 127 2686
imp 2687 89
all 2688
imp 2689 89
imp 2690 89
imp 2685 2691
imp 2692 89
imp 324 2693
imp 488 2694
all 2695
all 2696
imp 2697 525
imp 2698 89
imp 2699 89
imp 304 2700
imp 2701 89
imp 2702 89
all 2703
imp 2704 89
imp 2705 89
all 2706
imp 2707 89
imp 2708 538
imp 2709 89
imp 2710 89
imp 2678 2711
imp 2712 89
imp 2713 89
all 2714
imp 2715 89
imp 2716 89
all 2717
imp 2718 89
imp 2719 568
imp 2720 89
imp 2721 89
imp 272 2722
imp 2723 89
imp 2724 89
all 2725
imp 2726 89
imp 2727 89
all 2728
imp 2729 89
imp 2610 2730
all 2731
imp 2732 89
imp 1134 2733
imp 2734 89
imp 2735 89
imp 251 2736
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
= 7 348
imp 2748 89
all 2749
imp 2750 89
imp 2751 2730
all 2752
imp 2753 89
imp 1585 2754
imp 2755 89
imp 2756 89
imp 251 2757
imp 2758 89
imp 2759 89
all 2760
imp 2761 89
imp 2762 89
all 2763
imp 2764 89
imp 2765 89
all 2766
imp 2767 89
imp 2747 2768
all 2769
+ 1728 1
= 2771 263
imp 2772 89
all 2773
imp 2774 89
imp 2775 280
= 282 600
imp 2777 89
all 2778
imp 2779 89
= 288 379
= 169 2377
imp 2782 89
all 2783
imp 2784 89
imp 2785 344
all 2786
all 2787
v n16
s 2789
* 2790 5
s 2791
= 349 2792
imp 2793 89
all 2794
imp 2795 89
* 1 2792
+ 2797 263
= 17 2798
imp 2799 89
all 2800
imp 2801 89
imp 2802 89
imp 2796 2803
imp 2804 89
imp 2805 89
imp 2788 2806
imp 2807 89
imp 2808 89
imp 304 2809
imp 2810 89
imp 2811 89
all 2812
imp 2813 89
imp 2814 89
all 2815
imp 2816 89
imp 2817 463
imp 2818 89
imp 2819 89
imp 2781 2820
imp 2821 89
imp 2822 89
all 2823
imp 2824 89
imp 2825 89
all 2826
imp 2827 89
imp 2828 89
all 2829
imp 2830 89
imp 2831 89
all 2832
imp 2833 89
imp 2780 2834
imp 2835 89
imp 2776 2836
imp 2837 89
* 5 379
s 2839
+ 2840 1
= 2841 330
imp 2842 89
all 2843
imp 2844 89
+ 335 2839
= 127 2846
imp 2847 89
all 2848
imp 2849 89
imp 2850 89
imp 2845 2851
imp 2852 89
imp 324 2853
imp 488 2854
all 2855
all 2856
imp 2857 525
imp 2858 89
imp 2859 89
imp 304 2860
imp 2861 89
imp 2862 89
all 2863
imp 2864 89
imp 2865 89
all 2866
imp 2867 89
imp 2868 538
imp 2869 89
imp 2870 89
imp 2838 2871
imp 2872 89
imp 2873 89
all 2874
imp 2875 89
imp 2876 89
all 2877
imp 2878 89
imp 2879 568
imp 2880 89
imp 2881 89
imp 272 2882
imp 2883 89
imp 2884 89
all 2885
imp 2886 89
imp 2887 89
all 2888
imp 2889 89
imp 255 2890
all 2891
imp 2892 89
imp 1558 2893
imp 2894 89
imp 2895 89
imp 251 2896
imp 2897 89
imp 2898 89
all 2899
imp 2900 89
imp 2901 89
all 2902
imp 2903 89
imp 2904 89
all 2905
imp 2906 89
ind 2747
hyp
spec 2905 0 2909
imp 2838 541
imp 2911 89
imp 2912 89
all 2913
imp 2914 89
imp 2915 89
all 2916
imp 2917 89
imp 2918 568
imp 2919 89
imp 2920 89
imp 272 2921
imp 2922 89
imp 2923 89
all 2924
imp 2925 89
imp 2926 89
all 2927
imp 2928 89
imp 255 2929
all 2930
imp 2931 89
imp 251 2932
imp 2933 89
imp 2934 89
imp 251 2935
imp 2936 89
imp 2937 89
all 2938
imp 2939 89
imp 2940 89
all 2941
imp 2942 89
spec 594 5 2909
spec 2943 1 2944
mp 593 2910 2945
intro 2946
mp 2907 2908 2947
= 425 2568
imp 2949 89
all 2950
imp 2951 89
+ 2573 112
= 17 2953
imp 2954 89
all 2955
imp 2956 89
imp 2957 89
imp 2952 2958
imp 2959 89
imp 2960 2588
imp 2961 89
imp 2962 89
imp 251 2963
imp 2964 89
imp 2965 89
all 2966
imp 2967 89
imp 2968 89
all 2969
imp 2970 89
imp 2971 89
all 2972
imp 2973 89
imp 2564 89
all 2975
= 349 112
imp 2977 89
all 2978
imp 2979 89
imp 2980 191
= 113 263
imp 2982 89
all 2983
imp 2984 89
= 1982 287
imp 1720 2059
imp 2987 89
imp 2988 89
imp 2986 2989
imp 2990 89
imp 2991 89
all 2992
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
imp 2985 3003
imp 3004 89
imp 2981 3005
imp 3006 89
imp 3007 89
all 3008
+ 427 1
= 3010 17
imp 3011 89
all 3012
imp 3013 89
imp 3014 191
= 25 426
imp 3016 89
all 3017
imp 3018 89
= 1271 273
= 349 1392
imp 3021 89
all 3022
imp 3023 89
+ 1397 263
= 17 3025
imp 3026 89
all 3027
imp 3028 89
imp 3029 89
imp 3024 3030
imp 3031 89
imp 3032 89
imp 1389 3033
imp 3034 89
imp 3035 89
imp 304 3036
imp 3037 89
imp 3038 89
all 3039
imp 3040 89
imp 3041 89
all 3042
imp 3043 89
imp 3044 1946
imp 3045 89
imp 3046 89
imp 3020 3047
imp 3048 89
imp 3049 89
all 3050
imp 3051 89
imp 3052 89
all 3053
imp 3054 89
imp 3055 89
all 3056
imp 3057 89
imp 3058 89
all 3059
imp 3060 89
imp 3019 3061
imp 3062 89
imp 3015 3063
imp 3064 89
imp 3065 89
all 3066
imp 3067 89
spec 2252 112 2909
spec 3068 5 3069
+ 608 1
= 3071 426
imp 3072 89
all 3073
imp 3074 89
imp 3075 280
= 1340 287
imp 3077 89
all 3078
imp 3079 89
= 1345 389
= 169 2789
imp 3082 89
all 3083
imp 3084 89
imp 3085 344
all 3086
all 3087
s 1382
* 3089 5
s 3090
= 349 3091
imp 3092 89
all 3093
imp 3094 89
* 1 3091
+ 3096 263
= 17 3097
imp 3098 89
all 3099
imp 3100 89
imp 3101 89
imp 3095 3102
imp 3103 89
imp 3104 89
imp 3088 3105
imp 3106 89
imp 3107 89
imp 304 3108
imp 3109 89
imp 3110 89
all 3111
imp 3112 89
imp 3113 89
all 3114
imp 3115 89
imp 1417 460
imp 3117 89
imp 3118 89
imp 3116 3119
imp 3120 89
imp 3121 89
imp 3081 3122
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
imp 3133 89
all 3134
imp 3135 89
imp 3080 3136
imp 3137 89
imp 3076 3138
imp 3139 89
* 5 389
s 3141
+ 3142 1
= 3143 330
imp 3144 89
all 3145
imp 3146 89
+ 335 3141
= 127 3148
imp 3149 89
all 3150
imp 3151 89
imp 3152 89
imp 3147 3153
imp 3154 89
imp 324 3155
imp 604 3156
all 3157
all 3158
= 425 610
imp 3160 89
all 3161
imp 3162 89
+ 615 112
= 17 3164
imp 3165 89
all 3166
imp 3167 89
imp 3168 89
imp 3163 3169
imp 3170 89
imp 3171 89
imp 3159 3172
imp 3173 89
imp 3174 89
imp 304 3175
imp 3176 89
imp 3177 89
all 3178
imp 3179 89
imp 3180 89
all 3181
imp 3182 89
imp 3183 538
imp 3184 89
imp 3185 89
imp 3140 3186
imp 3187 89
imp 3188 89
all 3189
imp 3190 89
imp 3191 89
all 3192
imp 3193 89
imp 3194 89
all 3195
imp 3196 89
* 5 273
s 3198
+ 3199 1
= 3200 330
imp 3201 89
all 3202
imp 3203 89
+ 335 3198
= 127 3205
imp 3206 89
all 3207
imp 3208 89
imp 3209 89
imp 3204 3210
imp 3211 89
imp 324 3212
imp 421 3213
all 3214
all 3215
imp 3216 443
imp 3217 89
imp 3218 89
imp 304 3219
imp 3220 89
imp 3221 89
all 3222
imp 3223 89
imp 3224 89
all 3225
imp 3226 89
imp 3227 89
all 3228
imp 1138 2539
all 3230
all 3231
imp 3232 1214
imp 3233 89
imp 3234 89
imp 304 3235
imp 3236 89
imp 3237 89
all 3238
imp 3239 89
imp 3240 89
all 3241
imp 3242 89
imp 3243 89
all 3244
imp 3245 89
spec 2352 112 2909
spec 3246 17 3247
= 275 508
imp 3249 89
all 3250
imp 3251 89
imp 3252 280
+ 508 1
= 3254 273
imp 3255 89
all 3256
imp 3257 89
+ 600 112
= 3259 289
= 388 1356
imp 3261 89
all 3262
imp 3263 89
+ 1361 127
= 17 3265
imp 3266 89
all 3267
imp 3268 89
imp 3269 89
imp 3264 3270
imp 3271 89
imp 3272 89
imp 1353 3273
imp 3274 89
imp 3275 89
imp 304 3276
imp 3277 89
imp 3278 89
all 3279
imp 3280 89
imp 3281 89
all 3282
imp 3283 89
imp 3284 460
imp 3285 89
imp 3286 89
imp 378 3287
imp 3288 89
imp 3289 89
imp 3260 3290
imp 3291 89
imp 3292 89
all 3293
imp 3294 89
imp 3295 89
all 3296
imp 3297 89
imp 3298 89
all 3299
imp 3300 89
imp 3301 89
all 3302
imp 3303 89
imp 3258 3304
imp 3305 89
imp 3253 3306
imp 3307 89
imp 1276 504
all 3309
all 3310
= 425 1281
imp 3312 89
all 3313
imp 3314 89
+ 1286 112
= 17 3316
imp 3317 89
all 3318
imp 3319 89
imp 3320 89
imp 3315 3321
imp 3322 89
imp 3323 89
imp 3311 3324
imp 3325 89
imp 3326 89
imp 304 3327
imp 3328 89
imp 3329 89
all 3330
imp 3331 89
imp 3332 89
all 3333
imp 3334 89
imp 3335 538
imp 3336 89
imp 3337 89
imp 3308 3338
imp 3339 89
imp 3340 89
all 3341
imp 3342 89
imp 3343 89
all 3344
imp 3345 89
imp 3346 89
all 3347
imp 3348 89
= 825 59
imp 3350 89
imp 3183 3351
imp 3352 89
imp 3353 89
imp 3140 3354
imp 3355 89
imp 3356 89
all 3357
imp 3358 89
imp 3359 89
all 3360
imp 3361 89
spec 3347 59 2909
= 17 0
imp 2496 3364
* 59 426
= 3366 17
imp 3367 89
imp 454 3368
imp 3369 89
imp 3370 89
imp 417 3371
imp 3372 89
imp 3373 89
imp 1381 3374
imp 3375 89
imp 3376 89
imp 2502 3377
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
imp 2501 3391
imp 3392 89
imp 3365 3393
imp 3394 89
= 69 70
imp 3396 89
imp 2553 3397
imp 3398 89
imp 3399 89
imp 3395 3400
imp 3401 89
imp 3402 89
all 3403
imp 3404 89
spec 3360 5 2909
= 3010 127
imp 3407 89
all 3408
imp 3409 89
imp 3410 280
= 128 426
imp 3412 89
all 3413
imp 3414 89
= 1695 273
imp 3044 1758
imp 3417 89
imp 3418 89
imp 3416 3419
imp 3420 89
imp 3421 89
all 3422
imp 3423 89
imp 3424 89
all 3425
imp 3426 89
imp 3427 89
all 3428
imp 3429 89
imp 3430 89
all 3431
imp 3432 89
imp 3415 3433
imp 3434 89
imp 3411 3435
imp 3436 89
= 59 59
imp 3438 89
imp 3227 3439
imp 3440 89
imp 3441 89
imp 3437 3442
imp 3443 89
spec 3403 1 2909
mp 3437 2909 2909
mp 3227 2909 2909
refl 59
law 3448
mp 3438 3447 3449
intro 3450
mp 3441 3446 3451
intro 3452
mp 3444 3445 3453
intro 3454
mp 3405 3406 3455
intro 3456
mp 3362 3363 3457
intro 3458
mp 3349 2909 3459
intro 3460
gen 3461
mp 3229 3248 3462
intro 3463
dne 3464
mp 3197 2909 3465
intro 3466
gen 3467
mp 3009 3070 3468
intro 3469
dne 3470
s 427
* 3472 5
s 3473
= 425 3474
imp 3475 89
all 3476
imp 3477 89
* 1 3474
+ 3479 112
= 17 3480
imp 3481 89
all 3482
imp 3483 89
imp 3484 89
imp 3478 3485
imp 3486 89
= 7 509
imp 3488 89
all 3489
imp 3490 89
+ 1354 1
= 3492 263
imp 3493 89
all 3494
imp 3495 89
imp 3496 280
= 282 379
imp 3498 89
all 3499
imp 3500 89
= 288 2789
v n21
= 169 3503
imp 3504 89
all 3505
imp 3506 89
imp 3507 344
all 3508
all 3509
s 2622
* 3511 5
s 3512
= 349 3513
imp 3514 89
all 3515
imp 3516 89
* 1 3513
+ 3518 263
= 17 3519
imp 3520 89
all 3521
imp 3522 89
imp 3523 89
imp 3517 3524
imp 3525 89
imp 3526 89
imp 3510 3527
imp 3528 89
imp 3529 89
imp 304 3530
imp 3531 89
imp 3532 89
all 3533
imp 3534 89
imp 3535 89
all 3536
imp 3537 89
imp 3538 463
imp 3539 89
imp 3540 89
imp 3502 3541
imp 3542 89
imp 3543 89
all 3544
imp 3545 89
imp 3546 89
all 3547
imp 3548 89
imp 3549 89
all 3550
imp 3551 89
imp 3552 89
all 3553
imp 3554 89
imp 3501 3555
imp 3556 89
imp 3497 3557
imp 3558 89
* 5 2789
s 3560
+ 3561 1
= 3562 330
imp 3563 89
all 3564
imp 3565 89
+ 335 3560
= 127 3567
imp 3568 89
all 3569
imp 3570 89
imp 3571 89
imp 3566 3572
imp 3573 89
imp 324 3574
imp 488 3575
all 3576
all 3577
imp 3578 525
imp 3579 89
imp 3580 89
imp 304 3581
imp 3582 89
imp 3583 89
all 3584
imp 3585 89
imp 3586 89
all 3587
imp 3588 89
imp 3589 538
imp 3590 89
imp 3591 89
imp 3559 3592
imp 3593 89
imp 3594 89
all 3595
imp 3596 89
imp 3597 89
all 3598
imp 3599 89
imp 3600 568
imp 3601 89
imp 3602 89
imp 272 3603
imp 3604 89
imp 3605 89
all 3606
imp 3607 89
imp 3608 89
all 3609
imp 3610 89
imp 3491 3611
all 3612
imp 3613 89
imp 3487 3614
imp 3615 89
imp 3616 89
imp 251 3617
imp 3618 89
imp 3619 89
all 3620
imp 3621 89
imp 3622 89
all 3623
imp 3624 89
imp 3625 89
all 3626
imp 3627 89
spec 3626 8 2909
= 349 429
imp 3630 89
all 3631
imp 3632 89
+ 434 263
= 17 3634
imp 3635 89
all 3636
imp 3637 89
imp 3638 89
imp 3633 3639
imp 3640 89
= 7 508
imp 3642 89
all 3643
imp 3644 89
imp 3645 3611
all 3646
imp 3647 89
imp 3641 3648
imp 3649 89
imp 3650 89
imp 251 3651
imp 3652 89
imp 3653 89
all 3654
imp 3655 89
imp 3656 89
all 3657
imp 3658 89
s 1271
+ 3660 1
= 3661 3474
imp 3662 89
all 3663
imp 3664 89
+ 3479 1271
= 17 3666
imp 3667 89
all 3668
imp 3669 89
imp 3670 89
imp 3665 3671
imp 3672 89
imp 3673 3614
imp 3674 89
imp 3675 89
imp 251 3676
imp 3677 89
imp 3678 89
all 3679
imp 3680 89
imp 3681 89
all 3682
imp 3683 89
imp 3194 3684
imp 3659 3685
= 7 287
imp 3687 89
all 3688
imp 3689 89
+ 3089 1
= 3691 263
imp 3692 89
all 3693
imp 3694 89
imp 3695 280
= 282 1382
imp 3697 89
all 3698
imp 3699 89
= 288 305
v n22
= 169 3702
imp 3703 89
all 3704
imp 3705 89
imp 3706 344
all 3707
all 3708
s 2369
* 3710 5
s 3711
= 349 3712
imp 3713 89
all 3714
imp 3715 89
* 1 3712
+ 3717 263
= 17 3718
imp 3719 89
all 3720
imp 3721 89
imp 3722 89
imp 3716 3723
imp 3724 89
imp 3725 89
imp 3709 3726
imp 3727 89
imp 3728 89
imp 304 3729
imp 3730 89
imp 3731 89
all 3732
imp 3733 89
imp 3734 89
all 3735
imp 3736 89
imp 3737 463
imp 3738 89
imp 3739 89
imp 3701 3740
imp 3741 89
imp 3742 89
all 3743
imp 3744 89
imp 3745 89
all 3746
imp 3747 89
imp 3748 89
all 3749
imp 3750 89
imp 3751 89
all 3752
imp 3753 89
imp 3700 3754
imp 3755 89
imp 3696 3756
imp 3757 89
* 5 305
s 3759
+ 3760 1
= 3761 330
imp 3762 89
all 3763
imp 3764 89
+ 335 3759
= 127 3766
imp 3767 89
all 3768
imp 3769 89
imp 3770 89
imp 3765 3771
imp 3772 89
imp 324 3773
imp 488 3774
all 3775
all 3776
imp 3777 525
imp 3778 89
imp 3779 89
imp 304 3780
imp 3781 89
imp 3782 89
all 3783
imp 3784 89
imp 3785 89
all 3786
imp 3787 89
imp 3788 538
imp 3789 89
imp 3790 89
imp 3758 3791
imp 3792 89
imp 3793 89
all 3794
imp 3795 89
imp 3796 89
all 3797
imp 3798 89
imp 3799 568
imp 3800 89
imp 3801 89
imp 272 3802
imp 3803 89
imp 3804 89
all 3805
imp 3806 89
imp 3807 89
all 3808
imp 3809 89
imp 3690 3810
all 3811
imp 3812 89
imp 650 3813
imp 3814 89
imp 3815 89
imp 251 3816
imp 3817 89
imp 3818 89
all 3819
imp 3820 89
imp 3821 89
all 3822
imp 3823 89
s 509
* 3825 5
s 3826
= 2566 3827
imp 3828 89
all 3829
imp 3830 89
* 1 3827
+ 3832 598
= 17 3833
imp 3834 89
all 3835
imp 3836 89
imp 3837 89
imp 3831 3838
imp 3839 89
= 7 608
imp 3841 89
all 3842
imp 3843 89
imp 3844 3810
all 3845
imp 3846 89
imp 3840 3847
imp 3848 89
imp 3849 89
imp 251 3850
imp 3851 89
imp 3852 89
all 3853
imp 3854 89
imp 3855 89
all 3856
imp 3857 89
imp 3346 3858
imp 3824 3859
all 3860
+ 351 1
= 3862 263
imp 3863 89
all 3864
imp 3865 89
imp 3866 280
= 282 350
imp 3868 89
all 3869
imp 3870 89
= 288 2377
v n23
= 169 3873
imp 3874 89
all 3875
imp 3876 89
imp 3877 344
all 3878
all 3879
s 3503
* 3881 5
s 3882
= 349 3883
imp 3884 89
all 3885
imp 3886 89
* 1 3883
+ 3888 263
= 17 3889
imp 3890 89
all 3891
imp 3892 89
imp 3893 89
imp 3887 3894
imp 3895 89
imp 3896 89
imp 3880 3897
imp 3898 89
imp 3899 89
imp 304 3900
imp 3901 89
imp 3902 89
all 3903
imp 3904 89
imp 3905 89
all 3906
imp 3907 89
imp 3908 463
imp 3909 89
imp 3910 89
imp 3872 3911
imp 3912 89
imp 3913 89
all 3914
imp 3915 89
imp 3916 89
all 3917
imp 3918 89
imp 3919 89
all 3920
imp 3921 89
imp 3922 89
all 3923
imp 3924 89
imp 3871 3925
imp 3926 89
imp 3867 3927
imp 3928 89
* 5 2377
s 3930
+ 3931 1
= 3932 330
imp 3933 89
all 3934
imp 3935 89
+ 335 3930
= 127 3937
imp 3938 89
all 3939
imp 3940 89
imp 3941 89
imp 3936 3942
imp 3943 89
imp 324 3944
imp 488 3945
all 3946
all 3947
imp 3948 525
imp 3949 89
imp 3950 89
imp 304 3951
imp 3952 89
imp 3953 89
all 3954
imp 3955 89
imp 3956 89
all 3957
imp 3958 89
imp 3959 538
imp 3960 89
imp 3961 89
imp 3929 3962
imp 3963 89
imp 3964 89
all 3965
imp 3966 89
imp 3967 89
all 3968
imp 3969 89
imp 3970 568
imp 3971 89
imp 3972 89
imp 272 3973
imp 3974 89
imp 3975 89
all 3976
imp 3977 89
imp 3978 89
all 3979
imp 3980 89
imp 2357 3981
all 3982
imp 3983 89
imp 1654 3984
imp 3985 89
imp 3986 89
imp 251 3987
imp 3988 89
imp 3989 89
all 3990
imp 3991 89
imp 3992 89
all 3993
imp 3994 89
imp 2585 3981
all 3996
imp 3997 89
imp 2581 3998
imp 3999 89
imp 4000 89
imp 251 4001
imp 4002 89
imp 4003 89
all 4004
imp 4005 89
imp 4006 89
all 4007
imp 4008 89
imp 2879 4009
imp 3995 4010
all 4011
all 4012
+ 2790 1
= 4014 263
imp 4015 89
all 4016
imp 4017 89
imp 4018 280
= 282 2789
imp 4020 89
all 4021
imp 4022 89
= 288 2622
v n24
= 169 4025
imp 4026 89
all 4027
imp 4028 89
imp 4029 344
all 4030
all 4031
s 3702
* 4033 5
s 4034
= 349 4035
imp 4036 89
all 4037
imp 4038 89
* 1 4035
+ 4040 263
= 17 4041
imp 4042 89
all 4043
imp 4044 89
imp 4045 89
imp 4039 4046
imp 4047 89
imp 4048 89
imp 4032 4049
imp 4050 89
imp 4051 89
imp 304 4052
imp 4053 89
imp 4054 89
all 4055
imp 4056 89
imp 4057 89
all 4058
imp 4059 89
imp 4060 463
imp 4061 89
imp 4062 89
imp 4024 4063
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
imp 4023 4077
imp 4078 89
imp 4019 4079
imp 4080 89
imp 4081 2459
imp 4082 89
imp 4083 89
all 4084
imp 4085 89
imp 4086 89
all 4087
imp 4088 89
imp 4089 568
imp 4090 89
imp 4091 89
imp 272 4092
imp 4093 89
imp 4094 89
all 4095
imp 4096 89
imp 4097 89
all 4098
imp 4099 89
imp 2357 4100
all 4101
imp 4102 89
imp 1654 4103
imp 4104 89
imp 4105 89
imp 251 4106
imp 4107 89
imp 4108 89
all 4109
imp 4110 89
imp 4111 89
all 4112
imp 4113 89
imp 2678 2556
imp 4115 89
imp 4116 89
all 4117
imp 4118 89
imp 4119 89
all 4120
imp 4121 89
imp 2585 4100
all 4123
imp 4124 89
imp 2581 4125
imp 4126 89
imp 4127 89
imp 251 4128
imp 4129 89
imp 4130 89
all 4131
imp 4132 89
imp 4133 89
all 4134
imp 4135 89
imp 4122 4136
imp 4114 4137
all 4138
all 4139
all 4140
spec 2605 127 2909
spec 4141 112 4142
spec 4013 17 4143
spec 3861 5 4144
spec 3686 1 4145
mp 2492 4146 2909
mp 2564 4147 2909
mp 2599 3629 4148
intro 4149
mp 3628 2909 4150
intro 4151
gen 4152
mp 2976 3471 4153
intro 4154
dne 4155
mp 2974 2909 4156
intro 4157
gen 4158
mp 2746 2909 4159
intro 4160
dne 4161
intro 4162
gen 4163
mp 2770 2948 4164
gen 4165
gen 4166
intro 4167
s 1897
+ 4169 1
= 4170 3474
imp 4171 89
all 4172
imp 4173 89
+ 3479 1897
= 17 4175
imp 4176 89
all 4177
imp 4178 89
imp 4179 89
imp 4174 4180
imp 4181 89
imp 4182 3614
imp 4183 89
imp 4184 89
imp 251 4185
imp 4186 89
imp 4187 89
all 4188
imp 4189 89
imp 4190 89
all 4191
imp 4192 89
+ 426 263
s 4194
+ 4195 1
= 4196 3827
imp 4197 89
all 4198
imp 4199 89
+ 3832 4194
= 17 4201
imp 4202 89
all 4203
imp 4204 89
imp 4205 89
imp 4200 4206
imp 4207 89
imp 4208 3847
imp 4209 89
imp 4210 89
imp 251 4211
imp 4212 89
imp 4213 89
all 4214
imp 4215 89
imp 4216 89
all 4217
imp 4218 89
= 169 274
imp 4220 89
all 4221
imp 4222 89
= 7 857
imp 4224 89
all 4225
imp 4226 89
* 1 857
+ 4228 5
= 426 4229
imp 4230 89
all 4231
imp 4232 89
imp 4233 89
imp 4227 4234
imp 4235 89
imp 4236 324
imp 4223 4237
all 4238
all 4239
imp 4240 89
imp 4208 4241
imp 4242 89
imp 4243 89
all 4244
imp 4245 89
imp 4246 89
all 4247
s 608
* 4249 5
s 4250
= 425 4251
imp 4252 89
all 4253
imp 4254 89
* 1 4251
+ 4256 112
= 17 4257
imp 4258 89
all 4259
imp 4260 89
imp 4261 89
imp 4255 4262
imp 4263 89
= 169 1728
imp 4265 89
all 4266
imp 4267 89
imp 987 324
imp 4268 4269
all 4270
all 4271
imp 4272 89
imp 4264 4273
imp 4274 89
imp 4275 89
all 4276
imp 4277 89
imp 4278 89
all 4279
imp 4280 89
+ 112 17
= 273 1146
imp 4283 89
all 4284
imp 4285 89
imp 4286 89
imp 1144 4287
imp 4288 89
imp 4289 324
imp 1138 4290
all 4291
all 4292
imp 4293 89
imp 1134 4294
imp 4295 89
imp 4296 89
all 4297
imp 4298 89
imp 4299 89
all 4300
imp 4301 89
all 4302
all 4303
spec 1169 5 2909
spec 4304 1 4305
spec 1167 387 4306
spec 4281 4282 4307
+ 508 426
s 4309
+ 4310 1
= 4311 4251
imp 4312 89
all 4313
imp 4314 89
+ 4256 4309
= 17 4316
imp 4317 89
all 4318
imp 4319 89
imp 4320 89
imp 4315 4321
imp 4322 89
= 7 274
imp 4324 89
all 4325
imp 4326 89
imp 4327 3981
all 4328
imp 4329 89
imp 4323 4330
imp 4331 89
imp 4332 89
imp 251 4333
imp 4334 89
imp 4335 89
all 4336
imp 4337 89
imp 4338 89
all 4339
imp 4340 89
+ 287 508
s 4342
+ 4343 1
= 4344 2134
imp 4345 89
all 4346
imp 4347 89
+ 2139 4342
= 17 4349
imp 4350 89
all 4351
imp 4352 89
imp 4353 89
imp 4348 4354
imp 4355 89
= 7 1728
imp 4357 89
all 4358
imp 4359 89
* 5 2622
s 4361
+ 4362 1
= 4363 330
imp 4364 89
all 4365
imp 4366 89
+ 335 4361
= 127 4368
imp 4369 89
all 4370
imp 4371 89
imp 4372 89
imp 4367 4373
imp 4374 89
imp 324 4375
imp 488 4376
all 4377
all 4378
imp 4379 525
imp 4380 89
imp 4381 89
imp 304 4382
imp 4383 89
imp 4384 89
all 4385
imp 4386 89
imp 4387 89
all 4388
imp 4389 89
imp 4390 538
imp 4391 89
imp 4392 89
imp 4081 4393
imp 4394 89
imp 4395 89
all 4396
imp 4397 89
imp 4398 89
all 4399
imp 4400 89
imp 4401 568
imp 4402 89
imp 4403 89
imp 272 4404
imp 4405 89
imp 4406 89
all 4407
imp 4408 89
imp 4409 89
all 4410
imp 4411 89
imp 4360 4412
all 4413
imp 4414 89
imp 4356 4415
imp 4416 89
imp 4417 89
imp 251 4418
imp 4419 89
imp 4420 89
all 4421
imp 4422 89
imp 4423 89
all 4424
imp 4425 89
= 112 244
imp 4427 89
all 4428
imp 4429 89
imp 4430 89
imp 242 4431
imp 4432 89
= 112 4316
imp 4434 89
all 4435
imp 4436 89
imp 4437 89
imp 4315 4438
imp 4439 89
= 426 265
imp 4441 89
all 4442
imp 4443 89
imp 4444 89
imp 262 4445
imp 4446 89
= 426 560
imp 4448 89
all 4449
imp 4450 89
imp 4451 89
imp 558 4452
imp 4453 89
imp 4454 89
imp 3970 4455
imp 4456 89
imp 4457 89
imp 4447 4458
imp 4459 89
imp 4460 89
all 4461
imp 4462 89
imp 4463 89
all 4464
imp 4465 89
imp 4327 4466
all 4467
imp 4468 89
imp 4440 4469
imp 4470 89
imp 4471 89
imp 4433 4472
imp 4473 89
imp 4474 89
all 4475
imp 4476 89
spec 4424 5 2909
spec 4475 1 2909
* 51 112
s 4480
= 231 4481
imp 4482 89
all 4483
imp 4484 89
* 1 4481
+ 4486 0
= 127 4487
imp 4488 89
all 4489
imp 4490 89
imp 4491 89
imp 4485 4492
imp 4493 89
= 231 509
imp 4495 89
all 4496
imp 4497 89
= 231 608
imp 4499 89
all 4500
imp 4501 89
* 51 127
s 4503
= 7 4504
imp 4505 89
all 4506
imp 4507 89
* 1 4504
+ 4509 5
= 263 4510
imp 4511 89
all 4512
imp 4513 89
imp 4514 89
imp 4508 4515
imp 4516 89
* 51 17
s 4518
= 7 4519
imp 4520 89
all 4521
imp 4522 89
* 1 4519
+ 4524 5
= 112 4525
imp 4526 89
all 4527
imp 4528 89
imp 4529 89
imp 4523 4530
imp 4531 89
imp 4517 4532
imp 4502 4533
spec 4239 0 2909
spec 4534 0 4535
spec 235 426 2909
mp 4498 4536 4537
mp 4494 4538 2909
mp 251 2909 4539
mp 4208 2909 2909
= 1 508
imp 4542 89
* 256 426
s 4544
= 169 4545
imp 4546 89
all 4547
imp 4548 89
* 1 4545
+ 4550 17
= 508 4551
imp 4552 89
all 4553
imp 4554 89
imp 4555 89
imp 4549 4556
imp 4557 89
* 552 426
s 4559
= 551 4560
imp 4561 89
all 4562
imp 4563 89
* 1 4560
+ 4565 18
= 508 4566
imp 4567 89
all 4568
imp 4569 89
imp 4570 89
imp 4564 4571
imp 4572 89
imp 4573 89
imp 3799 4574
imp 4575 89
imp 4576 89
imp 4558 4577
imp 4578 89
imp 4579 89
all 4580
imp 4581 89
imp 4582 89
all 4583
= 7 273
imp 4585 89
all 4586
imp 4587 89
* 256 508
s 4589
= 169 4590
imp 4591 89
all 4592
imp 4593 89
* 1 4590
+ 4595 17
= 287 4596
imp 4597 89
all 4598
imp 4599 89
imp 4600 89
imp 4594 4601
imp 4602 89
* 552 508
s 4604
= 551 4605
imp 4606 89
all 4607
imp 4608 89
* 1 4605
+ 4610 18
= 287 4611
imp 4612 89
all 4613
imp 4614 89
imp 4615 89
imp 4609 4616
imp 4617 89
imp 4618 89
imp 3970 4619
imp 4620 89
imp 4621 89
imp 4603 4622
imp 4623 89
imp 4624 89
all 4625
imp 4626 89
imp 4627 89
all 4628
imp 4629 89
imp 4588 4630
spec 4631 1 2909
mp 3690 4632 2909
* 387 263
s 4634
= 169 4635
imp 4636 89
all 4637
imp 4638 89
* 1 4635
+ 4640 17
= 426 4641
imp 4642 89
all 4643
imp 4644 89
imp 4645 89
imp 4639 4646
imp 4647 89
= 3862 426
imp 4649 89
all 4650
imp 4651 89
imp 4652 280
= 1340 350
imp 4654 89
all 4655
imp 4656 89
= 1345 2377
imp 3908 3119
imp 4659 89
imp 4660 89
imp 4658 4661
imp 4662 89
imp 4663 89
all 4664
imp 4665 89
imp 4666 89
all 4667
imp 4668 89
imp 4669 89
all 4670
imp 4671 89
imp 4672 89
all 4673
imp 4674 89
imp 4657 4675
imp 4676 89
imp 4653 4677
imp 4678 89
imp 604 3945
all 4680
all 4681
imp 4682 3172
imp 4683 89
imp 4684 89
imp 304 4685
imp 4686 89
imp 4687 89
all 4688
imp 4689 89
imp 4690 89
all 4691
imp 4692 89
imp 4693 538
imp 4694 89
imp 4695 89
imp 4679 4696
imp 4697 89
imp 4698 89
all 4699
imp 4700 89
imp 4701 89
all 4702
imp 4703 89
* 1236 263
s 4705
= 551 4706
imp 4707 89
all 4708
imp 4709 89
* 1 4706
+ 4711 18
= 426 4712
imp 4713 89
all 4714
imp 4715 89
imp 4716 89
imp 4710 4717
imp 4718 89
imp 4719 89
imp 4704 4720
imp 4721 89
imp 4722 89
imp 4648 4723
imp 4724 89
imp 4725 89
all 4726
imp 4727 89
imp 4728 89
all 4729
imp 4730 89
* 348 426
s 4732
= 169 4733
imp 4734 89
all 4735
imp 4736 89
* 1 4733
+ 4738 17
= 508 4739
imp 4740 89
all 4741
imp 4742 89
imp 4743 89
imp 4737 4744
imp 4745 89
= 4014 508
imp 4747 89
all 4748
imp 4749 89
imp 4750 280
= 3254 2789
imp 4752 89
all 4753
imp 4754 89
= 3259 2622
imp 4060 3287
imp 4757 89
imp 4758 89
imp 4756 4759
imp 4760 89
imp 4761 89
all 4762
imp 4763 89
imp 4764 89
all 4765
imp 4766 89
imp 4767 89
all 4768
imp 4769 89
imp 4770 89
all 4771
imp 4772 89
imp 4755 4773
imp 4774 89
imp 4751 4775
imp 4776 89
imp 1276 4376
all 4778
all 4779
imp 4780 3324
imp 4781 89
imp 4782 89
imp 304 4783
imp 4784 89
imp 4785 89
all 4786
imp 4787 89
imp 4788 89
all 4789
imp 4790 89
imp 4791 538
imp 4792 89
imp 4793 89
imp 4777 4794
imp 4795 89
imp 4796 89
all 4797
imp 4798 89
imp 4799 89
all 4800
imp 4801 89
* 1854 426
s 4803
= 551 4804
imp 4805 89
all 4806
imp 4807 89
* 1 4804
+ 4809 18
= 508 4810
imp 4811 89
all 4812
imp 4813 89
imp 4814 89
imp 4808 4815
imp 4816 89
imp 4817 89
imp 4802 4818
imp 4819 89
imp 4820 89
imp 4746 4821
imp 4822 89
imp 4823 89
all 4824
imp 4825 89
imp 4826 89
all 4827
imp 4828 89
= 425 4635
imp 4830 89
all 4831
imp 4832 89
+ 4640 112
= 426 4834
imp 4835 89
all 4836
imp 4837 89
imp 4838 89
imp 4833 4839
imp 4840 89
s 135
+ 4842 1
= 4843 4706
imp 4844 89
all 4845
imp 4846 89
+ 4711 135
= 426 4848
imp 4849 89
all 4850
imp 4851 89
imp 4852 89
imp 4847 4853
imp 4854 89
imp 4855 89
imp 4704 4856
imp 4857 89
imp 4858 89
imp 4841 4859
imp 4860 89
imp 4861 89
all 4862
imp 4863 89
spec 4827 5 2909
spec 4862 1 2909
= 425 1728
imp 4867 89
all 4868
imp 4869 89
= 388 390
imp 4871 89
all 4872
imp 4873 89
* 387 508
s 4875
= 7 4876
imp 4877 89
all 4878
imp 4879 89
* 1 4876
+ 4881 5
= 287 4882
imp 4883 89
all 4884
imp 4885 89
imp 4886 89
imp 4880 4887
imp 4888 89
= 7 4635
imp 4890 89
all 4891
imp 4892 89
+ 4640 5
= 426 4894
imp 4895 89
all 4896
imp 4897 89
imp 4898 89
imp 4893 4899
imp 4900 89
imp 4889 4901
imp 4874 4902
imp 1794 1186
all 4904
spec 4905 17 2909
spec 4903 5 4906
mp 4870 4907 2909
mp 4558 4908 2909
mp 272 2909 4909
mp 3799 2909 2909
+ 552 1
= 4912 1728
imp 4913 89
all 4914
imp 4915 89
= 2184 390
imp 4917 89
all 4918
imp 4919 89
* 1236 508
s 4921
= 7 4922
imp 4923 89
all 4924
imp 4925 89
* 1 4922
+ 4927 5
= 287 4928
imp 4929 89
all 4930
imp 4931 89
imp 4932 89
imp 4926 4933
imp 4934 89
= 7 4706
imp 4936 89
all 4937
imp 4938 89
+ 4711 5
= 426 4940
imp 4941 89
all 4942
imp 4943 89
imp 4944 89
imp 4939 4945
imp 4946 89
imp 4935 4947
imp 4920 4948
spec 4905 168 2909
spec 4949 8 4950
= 425 600
imp 4952 89
all 4953
imp 4954 89
= 388 5
imp 4956 89
all 4957
imp 4958 89
= 2184 6
imp 4960 89
all 4961
imp 4962 89
imp 4959 4963
spec 175 168 2909
spec 4964 273 4965
mp 4955 4966 2909
mp 4916 4951 4967
mp 4573 4968 2909
mp 567 4911 4969
intro 4970
mp 3801 4910 4971
intro 4972
mp 3804 4866 4973
intro 4974
mp 4864 4865 4975
intro 4976
intro 4977
mp 4573 2909 2909
intro 4979
intro 4980
mp 4575 2909 4981
intro 4982
dne 4983
mp 4573 4978 4984
intro 4985
intro 4911
intro 4987
mp 4575 2909 4988
intro 4989
dne 4990
mp 3799 4986 4991
intro 4992
mp 4576 2909 2909
intro 4994
intro 4995
mp 4578 2909 4996
intro 4997
dne 4998
mp 4576 4993 4999
intro 5000
mp 4558 2909 2909
intro 5002
intro 5003
mp 4578 2909 5004
intro 5005
dne 5006
mp 4558 5001 5007
intro 5008
mp 4579 5009 2909
mp 4829 2909 5010
intro 5011
gen 5012
mp 4581 2909 5013
intro 5014
dne 5015
mp 4731 2909 5016
intro 5017
gen 5018
mp 4584 4633 5019
intro 5020
dne 5021
intro 5022
= 8 287
imp 5024 89
all 5025
imp 5026 89
spec 210 1 2909
spec 209 508 5028
spec 745 1 2909
spec 744 508 5030
mp 3844 5031 2909
mp 5027 5029 5032
mp 4543 5033 2909
mp 3690 5023 5034
mp 3810 2909 5035
intro 5036
= 169 860
imp 5038 89
all 5039
imp 5040 89
* 1 860
+ 5042 17
= 426 5043
imp 5044 89
all 5045
imp 5046 89
imp 5047 89
imp 5041 5048
imp 5049 89
* 552 263
s 5051
= 551 5052
imp 5053 89
all 5054
imp 5055 89
* 1 5052
+ 5057 18
= 426 5058
imp 5059 89
all 5060
imp 5061 89
imp 5062 89
imp 5056 5063
imp 5064 89
imp 5065 89
imp 3970 5066
imp 5067 89
imp 5068 89
imp 5050 5069
imp 5070 89
imp 5071 89
all 5072
imp 5073 89
imp 5074 89
all 5075
imp 5076 89
= 1 5
refl 1
law 5079
subst 5078 1 508 2909 5080
* 274 112
s 5082
= 3071 5083
imp 5084 89
all 5085
imp 5086 89
* 1 5083
+ 5088 287
= 127 5089
imp 5090 89
all 5091
imp 5092 89
imp 5093 89
imp 5087 5094
imp 5095 89
= 3492 389
imp 5097 89
all 5098
imp 5099 89
imp 5100 280
+ 389 1
= 5102 379
imp 5103 89
all 5104
imp 5105 89
+ 1382 112
= 5107 2789
= 388 2632
imp 5109 89
all 5110
imp 5111 89
+ 2637 127
= 17 5113
imp 5114 89
all 5115
imp 5116 89
imp 5117 89
imp 5112 5118
imp 5119 89
imp 5120 89
imp 2629 5121
imp 5122 89
imp 5123 89
imp 304 5124
imp 5125 89
imp 5126 89
all 5127
imp 5128 89
imp 5129 89
all 5130
imp 5131 89
imp 5132 460
imp 5133 89
imp 5134 89
imp 3538 5135
imp 5136 89
imp 5137 89
imp 5108 5138
imp 5139 89
imp 5140 89
all 5141
imp 5142 89
imp 5143 89
all 5144
imp 5145 89
imp 5146 89
all 5147
imp 5148 89
imp 5149 89
all 5150
imp 5151 89
imp 5106 5152
imp 5153 89
imp 5101 5154
imp 5155 89
imp 1350 3575
all 5157
all 5158
= 425 1356
imp 5160 89
all 5161
imp 5162 89
+ 1361 112
= 17 5164
imp 5165 89
all 5166
imp 5167 89
imp 5168 89
imp 5163 5169
imp 5170 89
imp 5171 89
imp 5159 5172
imp 5173 89
imp 5174 89
imp 304 5175
imp 5176 89
imp 5177 89
all 5178
imp 5179 89
imp 5180 89
all 5181
imp 5182 89
imp 5183 538
imp 5184 89
imp 5185 89
imp 5156 5186
imp 5187 89
imp 5188 89
all 5189
imp 5190 89
imp 5191 89
all 5192
imp 5193 89
+ 287 5
s 5195
+ 5196 1
* 2132 112
s 5198
= 5197 5199
imp 5200 89
all 5201
imp 5202 89
* 1 5199
+ 5204 5195
= 127 5205
imp 5206 89
all 5207
imp 5208 89
imp 5209 89
imp 5203 5210
imp 5211 89
imp 5212 89
imp 5194 5213
imp 5214 89
imp 5215 89
imp 5096 5216
imp 5217 89
imp 5218 89
all 5219
imp 5220 89
* 1728 127
s 5222
= 169 5223
imp 5224 89
all 5225
imp 5226 89
* 1 5223
+ 5228 17
= 263 5229
imp 5230 89
all 5231
imp 5232 89
imp 5233 89
imp 5227 5234
imp 5235 89
= 3691 289
imp 5237 89
all 5238
imp 5239 89
imp 5240 280
+ 289 1
= 5242 1382
imp 5243 89
all 5244
imp 5245 89
+ 350 112
= 5247 305
= 388 2380
imp 5249 89
all 5250
imp 5251 89
+ 2385 127
= 17 5253
imp 5254 89
all 5255
imp 5256 89
imp 5257 89
imp 5252 5258
imp 5259 89
imp 5260 89
imp 2376 5261
imp 5262 89
imp 5263 89
imp 304 5264
imp 5265 89
imp 5266 89
all 5267
imp 5268 89
imp 5269 89
all 5270
imp 5271 89
imp 5272 460
imp 5273 89
imp 5274 89
imp 3737 5275
imp 5276 89
imp 5277 89
imp 5248 5278
imp 5279 89
imp 5280 89
all 5281
imp 5282 89
imp 5283 89
all 5284
imp 5285 89
imp 5286 89
all 5287
imp 5288 89
imp 5289 89
all 5290
imp 5291 89
imp 5246 5292
imp 5293 89
imp 5241 5294
imp 5295 89
imp 3085 3774
all 5297
all 5298
= 425 3091
imp 5300 89
all 5301
imp 5302 89
+ 3096 112
= 17 5304
imp 5305 89
all 5306
imp 5307 89
imp 5308 89
imp 5303 5309
imp 5310 89
imp 5311 89
imp 5299 5312
imp 5313 89
imp 5314 89
imp 304 5315
imp 5316 89
imp 5317 89
all 5318
imp 5319 89
imp 5320 89
all 5321
imp 5322 89
imp 5323 538
imp 5324 89
imp 5325 89
imp 5296 5326
imp 5327 89
imp 5328 89
all 5329
imp 5330 89
imp 5331 89
all 5332
imp 5333 89
* 1798 127
s 5335
= 551 5336
imp 5337 89
all 5338
imp 5339 89
* 1 5336
+ 5341 18
= 263 5342
imp 5343 89
all 5344
imp 5345 89
imp 5346 89
imp 5340 5347
imp 5348 89
imp 5349 89
imp 5334 5350
imp 5351 89
imp 5352 89
imp 5236 5353
imp 5354 89
imp 5355 89
all 5356
imp 5357 89
imp 5358 89
spec 5359 426 2909
* 608 17
s 5361
= 1333 5362
imp 5363 89
all 5364
imp 5365 89
* 1 5362
+ 5367 508
= 112 5368
imp 5369 89
all 5370
imp 5371 89
imp 5372 89
imp 5366 5373
imp 5374 89
= 2358 600
imp 5376 89
all 5377
imp 5378 89
imp 5379 280
+ 600 1
= 5381 289
imp 5382 89
all 5383
imp 5384 89
+ 379 112
= 5386 350
= 388 2792
imp 5388 89
all 5389
imp 5390 89
+ 2797 127
= 17 5392
imp 5393 89
all 5394
imp 5395 89
imp 5396 89
imp 5391 5397
imp 5398 89
imp 5399 89
imp 2788 5400
imp 5401 89
imp 5402 89
imp 304 5403
imp 5404 89
imp 5405 89
all 5406
imp 5407 89
imp 5408 89
all 5409
imp 5410 89
imp 5411 460
imp 5412 89
imp 5413 89
imp 2405 5414
imp 5415 89
imp 5416 89
imp 5387 5417
imp 5418 89
imp 5419 89
all 5420
imp 5421 89
imp 5422 89
all 5423
imp 5424 89
imp 5425 89
all 5426
imp 5427 89
imp 5428 89
all 5429
imp 5430 89
imp 5385 5431
imp 5432 89
imp 5380 5433
imp 5434 89
imp 1386 2442
all 5436
all 5437
= 425 1392
imp 5439 89
all 5440
imp 5441 89
+ 1397 112
= 17 5443
imp 5444 89
all 5445
imp 5446 89
imp 5447 89
imp 5442 5448
imp 5449 89
imp 5450 89
imp 5438 5451
imp 5452 89
imp 5453 89
imp 304 5454
imp 5455 89
imp 5456 89
all 5457
imp 5458 89
imp 5459 89
all 5460
imp 5461 89
= 508 59
imp 5463 89
imp 5462 5464
imp 5465 89
imp 5466 89
imp 5435 5467
imp 5468 89
imp 5469 89
all 5470
imp 5471 89
imp 5472 89
all 5473
imp 5474 89
* 4249 17
s 5476
= 4311 5477
imp 5478 89
all 5479
imp 5480 89
* 1 5477
+ 5482 4309
= 112 5483
imp 5484 89
all 5485
imp 5486 89
imp 5487 89
imp 5481 5488
imp 5489 89
imp 5490 89
imp 5475 5491
imp 5492 89
imp 5493 89
imp 5375 5494
imp 5495 89
spec 5219 263 2909
* 608 127
s 5498
= 1333 5499
imp 5500 89
all 5501
imp 5502 89
* 1 5499
+ 5504 508
= 263 5505
imp 5506 89
all 5507
imp 5508 89
imp 5509 89
imp 5503 5510
imp 5511 89
= 3071 608
imp 5513 89
all 5514
imp 5515 89
= 275 274
imp 5517 89
all 5518
imp 5519 89
* 274 263
s 5521
= 7 5522
imp 5523 89
all 5524
imp 5525 89
* 1 5522
+ 5527 5
= 426 5528
imp 5529 89
all 5530
imp 5531 89
imp 5532 89
imp 5526 5533
imp 5534 89
= 7 5083
imp 5536 89
all 5537
imp 5538 89
+ 5088 5
= 127 5540
imp 5541 89
all 5542
imp 5543 89
imp 5544 89
imp 5539 5545
imp 5546 89
imp 5535 5547
imp 5520 5548
imp 987 1200
imp 4268 5550
all 5551
spec 5552 508 2909
spec 5549 426 5553
spec 92 509 2909
mp 5516 5554 5555
mp 5512 5556 2909
mp 5375 2909 5557
mp 5475 2909 2909
mp 5490 5559 2909
intro 5560
mp 5493 5558 5561
intro 5562
mp 5496 5497 5563
intro 5564
mp 5221 5360 5565
intro 5566
subst 5077 508 1 5081 5567
mp 3810 2909 5568
intro 5569
mp 4543 5037 5570
intro 5571
dne 5572
intro 5573
gen 5574
mp 3846 4541 5575
intro 5576
mp 4210 4540 5577
intro 5578
mp 4213 4479 5579
intro 5580
mp 4477 4478 5581
intro 5582
intro 5583
mp 4240 2909 2909
intro 5585
intro 5586
mp 4242 2909 5587
intro 5588
dne 5589
mp 4240 5584 5590
intro 5591
intro 4541
intro 5593
mp 4242 2909 5594
intro 5595
dne 5596
mp 4208 5592 5597
intro 5598
mp 4243 5599 2909
mp 4426 2909 5600
intro 5601
gen 5602
mp 4245 2909 5603
intro 5604
dne 5605
mp 4341 2909 5606
intro 5607
gen 5608
mp 4248 4308 5609
intro 5610
dne 5611
intro 5612
mp 2480 2909 2909
intro 5614
intro 5615
mp 2482 2909 5616
intro 5617
dne 5618
mp 2480 5613 5619
intro 5620
mp 1654 2909 2909
intro 5622
intro 5623
mp 2482 2909 5624
intro 5625
dne 5626
mp 1654 5621 5627
intro 5628
mp 2483 2909 2909
intro 5630
intro 5631
mp 2485 2909 5632
intro 5633
dne 5634
mp 2483 5629 5635
intro 5636
mp 251 2909 2909
intro 5638
intro 5639
mp 2485 2909 5640
intro 5641
dne 5642
mp 251 5637 5643
intro 5644
mp 2486 5645 2909
mp 4219 2909 5646
intro 5647
gen 5648
mp 2488 2909 5649
intro 5650
dne 5651
mp 4193 2909 5652
intro 5653
gen 5654
mp 2491 2909 5655
intro 5656
dne 5657
intro 5658
intro 5659
gen 5660
gen 5661
gen 5662
gen 5663
gen 5664
mp 2606 4168 5665
intro 5666
imp 2317 1586
imp 5668 89
imp 5669 89
imp 304 5670
imp 5671 89
imp 5672 89
all 5673
imp 5674 89
imp 5675 89
all 5676
imp 5677 89
imp 5678 89
all 5679
imp 5680 89
imp 2351 5681
all 5682
* 5 426
s 5684
+ 5685 1
= 5686 330
imp 5687 89
all 5688
imp 5689 89
+ 335 5684
= 127 5691
imp 5692 89
all 5693
imp 5694 89
imp 5695 89
imp 5690 5696
imp 5697 89
imp 324 5698
imp 699 5699
all 5700
all 5701
imp 5702 1559
imp 5703 89
imp 5704 89
imp 304 5705
imp 5706 89
imp 5707 89
all 5708
imp 5709 89
imp 5710 89
all 5711
imp 5712 89
imp 5713 89
all 5714
imp 5715 89
ind 2351
spec 5714 51 2909
spec 2283 1 2909
mp 2283 5718 5719
intro 5720
mp 5716 5717 5721
= 169 509
imp 5723 89
all 5724
imp 5725 89
* 5 287
s 5727
+ 5728 1
= 5729 330
imp 5730 89
all 5731
imp 5732 89
+ 335 5727
= 127 5734
imp 5735 89
all 5736
imp 5737 89
imp 5738 89
imp 5733 5739
imp 5740 89
imp 324 5741
imp 5726 5742
all 5743
all 5744
imp 2960 89
imp 5745 5746
imp 5747 89
imp 5748 89
imp 304 5749
imp 5750 89
imp 5751 89
all 5752
imp 5753 89
imp 5754 89
all 5755
imp 5756 89
imp 5757 89
all 5758
imp 5759 89
* 1 17
spec 5758 5761 2909
imp 1601 5742
all 5763
all 5764
imp 5765 1620
imp 5766 89
imp 5767 89
imp 304 5768
imp 5769 89
imp 5770 89
all 5771
imp 5772 89
imp 5773 89
all 5774
imp 5775 89
* 112 426
s 5777
+ 5778 1
= 5779 2568
imp 5780 89
all 5781
imp 5782 89
+ 2573 5777
= 17 5784
imp 5785 89
all 5786
imp 5787 89
imp 5788 89
imp 5783 5789
imp 5790 89
imp 5791 89
imp 5745 5792
imp 5793 89
imp 5794 89
imp 304 5795
imp 5796 89
imp 5797 89
all 5798
imp 5799 89
imp 5800 89
all 5801
imp 5802 89
imp 5776 5803
imp 1138 3213
all 5805
all 5806
imp 5807 1214
imp 5808 89
imp 5809 89
imp 304 5810
imp 5811 89
imp 5812 89
all 5813
imp 5814 89
imp 5815 89
all 5816
imp 5817 89
imp 1229 3213
all 5819
all 5820
* 112 508
s 5822
+ 5823 1
= 5824 1238
imp 5825 89
all 5826
imp 5827 89
+ 1243 5822
= 17 5829
imp 5830 89
all 5831
imp 5832 89
imp 5833 89
imp 5828 5834
imp 5835 89
imp 5836 89
imp 5821 5837
imp 5838 89
imp 5839 89
imp 304 5840
imp 5841 89
imp 5842 89
all 5843
imp 5844 89
imp 5845 89
all 5846
imp 5847 89
imp 5818 5848
all 5849
spec 2347 17 2909
spec 5850 5 5851
spec 5804 1 5852
mp 2314 5853 2909
mp 2344 5762 5854
intro 5855
mp 5760 2909 5856
intro 5857
gen 5858
mp 2350 2909 5859
intro 5860
dne 5861
intro 5862
gen 5863
mp 5683 5722 5864
gen 5865
mp 2353 5667 5866
intro 5867
* 127 426
s 5869
+ 5870 1
= 5871 2568
imp 5872 89
all 5873
imp 5874 89
+ 2573 5869
= 17 5876
imp 5877 89
all 5878
imp 5879 89
imp 5880 89
imp 5875 5881
imp 5882 89
imp 5883 89
imp 5745 5884
imp 5885 89
imp 5886 89
imp 304 5887
imp 5888 89
imp 5889 89
all 5890
imp 5891 89
imp 5892 89
all 5893
imp 5894 89
= 169 608
imp 5896 89
all 5897
imp 5898 89
imp 5899 3213
all 5900
all 5901
* 263 508
s 5903
+ 5904 1
= 5905 3474
imp 5906 89
all 5907
imp 5908 89
+ 3479 5903
= 17 5910
imp 5911 89
all 5912
imp 5913 89
imp 5914 89
imp 5909 5915
imp 5916 89
imp 5917 89
imp 5902 5918
imp 5919 89
imp 5920 89
imp 304 5921
imp 5922 89
imp 5923 89
all 5924
imp 5925 89
imp 5926 89
all 5927
imp 5928 89
imp 5899 4237
all 5930
all 5931
imp 5932 89
imp 5917 5933
imp 5934 89
imp 5935 89
all 5936
imp 5937 89
imp 5938 89
all 5939
= 425 3827
imp 5941 89
all 5942
imp 5943 89
+ 3832 112
= 17 5945
imp 5946 89
all 5947
imp 5948 89
imp 5949 89
imp 5944 5950
imp 5951 89
imp 4223 4269
all 5953
all 5954
imp 5955 89
imp 5952 5956
imp 5957 89
imp 5958 89
all 5959
imp 5960 89
imp 5961 89
all 5962
imp 5963 89
* 17 127
spec 1167 256 4306
spec 5964 5965 5966
imp 4223 2539
all 5968
all 5969
* 426 287
s 5971
+ 5972 1
= 5973 3827
imp 5974 89
all 5975
imp 5976 89
+ 3832 5971
= 17 5978
imp 5979 89
all 5980
imp 5981 89
imp 5982 89
imp 5977 5983
imp 5984 89
imp 5985 89
imp 5970 5986
imp 5987 89
imp 5988 89
imp 304 5989
imp 5990 89
imp 5991 89
all 5992
imp 5993 89
imp 5994 89
all 5995
imp 5996 89
imp 4268 3156
all 5998
all 5999
* 508 273
s 6001
+ 6002 1
= 6003 4251
imp 6004 89
all 6005
imp 6006 89
+ 4256 6001
= 17 6008
imp 6009 89
all 6010
imp 6011 89
imp 6012 89
imp 6007 6013
imp 6014 89
imp 6015 89
imp 6000 6016
imp 6017 89
imp 6018 89
imp 304 6019
imp 6020 89
imp 6021 89
all 6022
imp 6023 89
imp 6024 89
all 6025
imp 6026 89
= 112 297
imp 6028 89
all 6029
imp 6030 89
imp 6031 89
imp 296 6032
imp 6033 89
= 263 317
imp 6035 89
all 6036
imp 6037 89
imp 6038 89
imp 315 6039
imp 6040 89
= 263 2531
imp 6042 89
all 6043
imp 6044 89
imp 6045 89
imp 2530 6046
imp 6047 89
imp 6041 6048
imp 4223 6049
all 6050
all 6051
= 112 5978
imp 6053 89
all 6054
imp 6055 89
imp 6056 89
imp 5977 6057
imp 6058 89
imp 6059 89
imp 6052 6060
imp 6061 89
imp 6062 89
imp 6034 6063
imp 6064 89
imp 6065 89
all 6066
imp 6067 89
spec 6025 5 2909
spec 6066 1 2909
= 292 4481
imp 6071 89
all 6072
imp 6073 89
+ 4486 51
= 127 6075
imp 6076 89
all 6077
imp 6078 89
imp 6079 89
imp 6074 6080
imp 6081 89
= 231 427
imp 6083 89
all 6084
imp 6085 89
imp 4498 4533
spec 5931 0 2909
spec 6087 51 6088
spec 235 263 2909
mp 6086 6089 6090
mp 6082 6091 2909
mp 304 2909 6092
= 5 508
imp 6094 89
* 328 263
s 6096
= 3200 6097
imp 6098 89
all 6099
imp 6100 89
* 1 6097
+ 6102 3198
= 426 6103
imp 6104 89
all 6105
imp 6106 89
imp 6107 89
imp 6101 6108
imp 6109 89
+ 328 1
= 6111 608
imp 6112 89
all 6113
imp 6114 89
= 4912 274
imp 6116 89
all 6117
imp 6118 89
= 7 4560
imp 6120 89
all 6121
imp 6122 89
+ 4565 5
= 508 6124
imp 6125 89
all 6126
imp 6127 89
imp 6128 89
imp 6123 6129
imp 6130 89
= 7 554
imp 6132 89
all 6133
imp 6134 89
+ 559 5
= 263 6136
imp 6137 89
all 6138
imp 6139 89
imp 6140 89
imp 6135 6141
imp 6142 89
imp 6131 6143
imp 6119 6144
* 1 287
imp 1153 4236
imp 4268 6147
all 6148
spec 6149 6 2909
spec 6145 6146 6150
= 425 5
imp 6152 89
all 6153
imp 6154 89
= 4912 6
imp 6156 89
all 6157
imp 6158 89
imp 6155 6159
spec 175 6 2909
spec 6160 508 6161
mp 421 6162 2909
mp 6115 6151 6163
= 425 273
imp 6165 89
all 6166
imp 6167 89
= 7 4545
imp 6169 89
all 6170
imp 6171 89
+ 4550 5
= 508 6173
imp 6174 89
all 6175
imp 6176 89
imp 6177 89
imp 6172 6178
imp 6179 89
= 2526 4560
imp 6181 89
all 6182
imp 6183 89
+ 4565 2524
= 508 6185
imp 6186 89
all 6187
imp 6188 89
imp 6189 89
imp 6184 6190
imp 6191 89
imp 6180 6192
imp 6168 6193
* 328 508
s 6195
= 3143 6196
imp 6197 89
all 6198
imp 6199 89
* 1 6196
+ 6201 3141
= 287 6202
imp 6203 89
all 6204
imp 6205 89
imp 6206 89
imp 6200 6207
imp 6208 89
imp 1153 6209
imp 604 6210
all 6211
spec 6212 5 2909
spec 6194 1 6213
mp 421 6214 2909
all 6149
imp 2128 1186
all 6217
all 6218
= 425 274
imp 6220 89
all 6221
imp 6222 89
imp 1080 6180
imp 6223 6224
imp 6219 6225
* 168 273
s 6227
= 7 6228
imp 6229 89
all 6230
imp 6231 89
* 1 6228
+ 6233 5
= 600 6234
imp 6235 89
all 6236
imp 6237 89
imp 6238 89
imp 6232 6239
imp 6240 89
imp 6241 1153
imp 1794 6242
all 6243
all 6244
imp 4236 1153
imp 4268 6246
imp 6245 6247
all 6248
* 168 600
s 6250
= 7 6251
imp 6252 89
all 6253
imp 6254 89
* 1 6251
+ 6256 5
= 389 6257
imp 6258 89
all 6259
imp 6260 89
imp 6261 89
imp 6255 6262
imp 6263 89
imp 6264 1185
imp 972 6265
all 6266
all 6267
imp 987 1185
imp 1193 6269
imp 6268 6270
all 6271
all 6272
* 168 389
s 6274
= 7 6275
imp 6276 89
all 6277
imp 6278 89
* 1 6275
+ 6280 5
= 289 6281
imp 6282 89
all 6283
imp 6284 89
imp 6285 89
imp 6279 6286
imp 6287 89
= 600 980
imp 6289 89
all 6290
imp 6291 89
imp 6292 89
imp 978 6293
imp 6294 89
imp 6288 6295
imp 972 6296
all 6297
all 6298
= 287 1099
imp 6300 89
all 6301
imp 6302 89
imp 6303 89
imp 1097 6304
imp 6305 89
imp 6306 6241
imp 1193 6307
imp 6299 6308
all 6309
all 6310
all 6311
* 168 289
s 6313
= 7 6314
imp 6315 89
all 6316
imp 6317 89
* 1 6314
+ 6319 5
= 379 6320
imp 6321 89
all 6322
imp 6323 89
imp 6324 89
imp 6318 6325
imp 6326 89
imp 6327 987
imp 972 6328
all 6329
all 6330
imp 1200 6264
imp 1193 6332
imp 6331 6333
all 6334
all 6335
all 6336
all 6337
= 1382 1178
imp 6339 89
all 6340
imp 6341 89
imp 6342 89
imp 1176 6343
imp 6344 89
imp 6345 987
imp 972 6346
all 6347
all 6348
= 289 980
imp 6350 89
all 6351
imp 6352 89
imp 6353 89
imp 978 6354
imp 6355 89
imp 1200 6356
imp 1193 6357
imp 6349 6358
all 6359
all 6360
all 6361
all 6362
all 6363
spec 1209 263 2909
spec 6364 127 6365
spec 6338 112 6366
spec 6312 17 6367
spec 6273 509 6368
spec 6249 5 6369
spec 6226 1 6370
mp 6216 6371 2909
mp 5899 6372 2909
mp 324 6373 2909
mp 4236 6215 6374
mp 6110 6164 6375
intro 6376
= 25 287
imp 6378 89
all 6379
imp 6380 89
= 17 1
imp 6382 89
imp 6383 6155
imp 121 6384
spec 210 5 2909
spec 6385 508 6386
= 425 6
imp 6388 89
all 6389
imp 6390 89
imp 6391 121
spec 745 5 2909
spec 6392 508 6393
mp 5899 6394 2909
mp 6381 6387 6395
mp 6095 6396 2909
mp 421 6377 6397
mp 3212 2909 6398
intro 6399
* 17 600
s 6401
+ 6402 1
s 6
* 6404 127
s 6405
= 6403 6406
imp 6407 89
all 6408
imp 6409 89
* 1 6406
+ 6411 6401
= 263 6412
imp 6413 89
all 6414
imp 6415 89
imp 6416 89
imp 6410 6417
imp 6418 89
= 1 17
refl 5
law 6421
subst 6420 5 508 2909 6422
* 2132 127
s 6424
= 2526 6425
imp 6426 89
all 6427
imp 6428 89
* 1 6425
+ 6430 2524
= 263 6431
imp 6432 89
all 6433
imp 6434 89
imp 6435 89
imp 6429 6436
imp 6437 89
* 608 112
s 6439
= 7 6440
imp 6441 89
all 6442
imp 6443 89
* 1 6440
+ 6445 5
= 127 6446
imp 6447 89
all 6448
imp 6449 89
imp 6450 89
imp 6444 6451
imp 6452 89
= 1333 6440
imp 6454 89
all 6455
imp 6456 89
+ 6445 508
= 127 6458
imp 6459 89
all 6460
imp 6461 89
imp 6462 89
imp 6457 6463
imp 6464 89
* 274 127
s 6466
= 3071 6467
imp 6468 89
all 6469
imp 6470 89
* 1 6467
+ 6472 287
= 263 6473
imp 6474 89
all 6475
imp 6476 89
imp 6477 89
imp 6471 6478
imp 6479 89
= 7 6467
imp 6481 89
all 6482
imp 6483 89
+ 6472 5
= 263 6485
imp 6486 89
all 6487
imp 6488 89
imp 6489 89
imp 6484 6490
imp 6491 89
= 508 1
imp 6492 6493
imp 6480 6494
* 1728 263
s 6496
= 169 6497
imp 6498 89
all 6499
imp 6500 89
* 1 6497
+ 6502 17
= 426 6503
imp 6504 89
all 6505
imp 6506 89
imp 6507 89
imp 6501 6508
imp 6509 89
= 7 6497
imp 6511 89
all 6512
imp 6513 89
+ 6502 5
= 426 6515
imp 6516 89
all 6517
imp 6518 89
imp 6519 89
imp 6514 6520
imp 6521 89
imp 6522 104
imp 6510 6523
all 6524
imp 6180 104
imp 4558 6526
all 6527
all 6528
= 287 265
imp 6530 89
all 6531
imp 6532 89
imp 6533 89
imp 262 6534
imp 6535 89
= 287 1073
imp 6537 89
all 6538
imp 6539 89
imp 6540 89
imp 1072 6541
imp 6542 89
imp 6543 104
imp 6536 6544
all 6545
all 6546
all 6547
spec 1086 112 2909
spec 6548 17 6549
spec 6529 508 6550
spec 6525 426 6551
spec 6495 1 6552
* 608 263
s 6554
= 1333 6555
imp 6556 89
all 6557
imp 6558 89
* 1 6555
+ 6560 508
= 426 6561
imp 6562 89
all 6563
imp 6564 89
imp 6565 89
imp 6559 6566
imp 6567 89
* 274 426
s 6569
= 7 6570
imp 6571 89
all 6572
imp 6573 89
* 1 6570
+ 6575 5
= 508 6576
imp 6577 89
all 6578
imp 6579 89
imp 6580 89
imp 6574 6581
imp 6582 89
imp 6583 6492
imp 5520 6584
spec 6149 508 2909
spec 6585 426 6586
mp 5516 6587 5555
mp 6568 6588 2909
mp 6465 6553 6589
= 169 901
imp 6591 89
all 6592
imp 6593 89
* 1 901
+ 6595 17
= 263 6596
imp 6597 89
all 6598
imp 6599 89
imp 6600 89
imp 6594 6601
imp 6602 89
subst 6603 5 508 2909 2909
mp 6453 6590 6604
subst 6438 426 1 6605 2909
subst 6419 508 5 6423 6606
mp 3212 2909 6607
intro 6608
mp 6095 6400 6609
intro 6610
dne 6611
intro 6612
intro 6613
gen 6614
gen 6615
mp 5902 2909 6616
mp 5917 6617 2909
intro 6618
mp 5920 6093 6619
intro 6620
mp 5923 6070 6621
intro 6622
mp 6068 6069 6623
intro 6624
intro 6625
mp 5932 2909 2909
intro 6627
intro 6628
mp 5934 2909 6629
intro 6630
dne 6631
mp 5932 6626 6632
intro 6633
mp 5917 2909 2909
intro 6635
intro 6636
mp 5934 2909 6637
intro 6638
dne 6639
mp 5917 6634 6640
intro 6641
mp 5935 6642 2909
mp 6027 2909 6643
intro 6644
gen 6645
mp 5937 2909 6646
intro 6647
dne 6648
mp 5997 2909 6649
intro 6650
gen 6651
mp 5940 5967 6652
intro 6653
dne 6654
intro 6655
mp 1134 2909 2909
intro 6657
intro 6658
mp 2304 2909 6659
intro 6660
dne 6661
mp 1134 6656 6662
intro 6663
mp 2303 2909 2909
intro 6665
intro 6666
mp 2304 2909 6667
intro 6668
dne 6669
mp 2303 6664 6670
intro 6671
mp 2305 2909 2909
intro 6673
intro 6674
mp 2307 2909 6675
intro 6676
dne 6677
mp 2305 6672 6678
intro 6679
mp 304 2909 2909
intro 6681
intro 6682
mp 2307 2909 6683
intro 6684
dne 6685
mp 304 6680 6686
intro 6687
mp 2308 6688 2909
mp 5929 2909 6689
intro 6690
gen 6691
mp 2310 2909 6692
intro 6693
dne 6694
mp 5895 2909 6695
intro 6696
gen 6697
mp 2313 2909 6698
intro 6699
dne 6700
intro 6701
gen 6702
gen 6703
gen 6704
mp 2348 5868 6705
intro 6706
= 51 297
imp 6708 89
all 6709
imp 6710 89
imp 6711 89
imp 296 6712
imp 6713 89
= 51 317
imp 6715 89
all 6716
imp 6717 89
imp 6718 89
imp 315 6719
imp 6720 89
* 5 127
s 6722
+ 6723 1
= 6724 330
imp 6725 89
all 6726
imp 6727 89
+ 335 6722
= 51 6729
imp 6730 89
all 6731
imp 6732 89
imp 6733 89
imp 6728 6734
imp 6735 89
imp 6721 6736
imp 699 6737
all 6738
all 6739
imp 6714 89
imp 6740 6741
imp 6742 89
imp 6743 89
imp 6714 6744
imp 6745 89
imp 6746 89
all 6747
imp 6748 89
spec 2281 51 2909
* 51 51
s 6751
= 292 6752
imp 6753 89
all 6754
imp 6755 89
* 1 6752
+ 6757 51
= 51 6758
imp 6759 89
all 6760
imp 6761 89
imp 6762 89
imp 6756 6763
imp 6764 89
* 168 51
s 6766
= 7 6767
imp 6768 89
all 6769
imp 6770 89
* 1 6767
+ 6772 5
= 51 6773
imp 6774 89
all 6775
imp 6776 89
imp 6777 89
imp 6771 6778
imp 6779 89
* 5 112
s 6781
+ 6782 1
* 328 51
s 6784
= 6783 6785
imp 6786 89
all 6787
imp 6788 89
* 1 6785
+ 6790 6781
= 51 6791
imp 6792 89
all 6793
imp 6794 89
imp 6795 89
imp 6789 6796
imp 6797 89
imp 6780 6798
imp 699 6799
all 6800
all 6801
imp 6765 89
imp 6802 6803
imp 6804 89
imp 6805 89
imp 6765 6806
imp 6807 89
spec 6747 51 2909
+ 291 0
= 6810 6752
spec 6754 0 2909
= 6810 1
+ 51 51
= 1 6752
= 6752 1
= 1 6814
= 6814 1
+ 51 0
s 6819
= 6820 193
add0 51
law 6822
refl 6820
law 6824
subst 6821 6819 51 6823 6825
addS 51 0
law 6827
subst 6818 6820 291 6826 6828
refl 6814
law 6830
subst 6817 6814 291 6829 6831
= 6752 193
spec 56 51 2909
refl 6752
law 6835
subst 6833 6751 51 6834 6836
subst 6816 291 6814 6832 6837
subst 6815 6752 6814 6838 6836
+ 6814 0
add0 6814
law 6841
+ 1 0
= 6810 6843
refl 6810
law 6845
subst 6844 291 6814 6832 6846
subst 6813 6840 6814 6842 6847
subst 6813 6814 6752 6839 6848
mp 6811 6812 6849
intro 6850
mp 6756 2909 6851
* 0 6752
+ 6853 51
= 51 6854
spec 6760 0 2909
= 1 6854
= 6854 1
+ 0 51
spec 3 51 2909
+ 1 51
= 6854 6861
= 6853 1
* 0 6814
spec 49 6814 2909
= 6853 48
refl 6853
law 6867
subst 6866 6752 6814 6838 6868
subst 6863 6864 0 6865 6869
refl 6854
law 6871
subst 6862 6853 0 6870 6872
subst 6858 6859 51 6860 6873
subst 6857 6854 51 6874 6872
mp 6855 6856 6875
intro 6876
mp 6762 6852 6877
intro 6878
mp 6765 2909 6879
= 169 17
imp 6881 89
all 6882
imp 6883 89
spec 181 5 2909
= 2 17
imp 6886 89
all 6887
imp 6888 89
= 425 0
imp 6890 89
all 6891
imp 6892 89
imp 97 6155
imp 6893 6894
= 388 17
imp 6896 89
all 6897
imp 6898 89
imp 108 4959
imp 6899 6900
all 6901
spec 125 6 2909
spec 6902 0 6903
spec 6895 5 6904
mp 699 6905 2909
spec 97 5 2909
mp 6889 6906 6907
mp 6884 6885 6908
intro 6909
dne 6910
intro 6911
intro 6912
gen 6913
gen 6914
mp 6802 2909 6915
mp 6765 6916 6879
intro 6917
mp 6805 6880 6918
intro 6919
mp 6808 6809 6920
intro 6921
mp 6749 6750 6922
intro 6923
gen 6924
mp 2284 6707 6925
intro 6926
= 4912 17
imp 6928 89
all 6929
imp 6930 89
imp 6931 191
= 25 256
imp 6933 89
all 6934
imp 6935 89
= 1271 427
= 349 2134
imp 6938 89
all 6939
imp 6940 89
+ 2139 263
= 17 6942
imp 6943 89
all 6944
imp 6945 89
imp 6946 89
imp 6941 6947
imp 6948 89
imp 6949 89
imp 2131 6950
imp 6951 89
imp 6952 89
imp 304 6953
imp 6954 89
imp 6955 89
all 6956
imp 6957 89
imp 6958 89
all 6959
imp 6960 89
imp 6961 1946
imp 6962 89
imp 6963 89
imp 6937 6964
imp 6965 89
imp 6966 89
all 6967
imp 6968 89
imp 6969 89
all 6970
imp 6971 89
imp 6972 89
all 6973
imp 6974 89
imp 6975 89
all 6976
imp 6977 89
imp 6936 6978
imp 6979 89
imp 6932 6980
imp 6981 89
imp 6982 89
all 6983
imp 6984 89
all 6985
imp 2252 6986
all 6987
imp 718 191
= 25 0
imp 6990 89
all 6991
imp 6992 89
= 1271 0
= 349 238
imp 6995 89
all 6996
imp 6997 89
+ 243 263
= 17 6999
imp 7000 89
all 7001
imp 7002 89
imp 7003 89
imp 6998 7004
imp 7005 89
imp 7006 89
imp 702 7007
imp 7008 89
imp 7009 89
imp 304 7010
imp 7011 89
imp 7012 89
all 7013
imp 7014 89
imp 7015 89
all 7016
imp 7017 89
imp 7018 1946
imp 7019 89
imp 7020 89
imp 6994 7021
imp 7022 89
imp 7023 89
all 7024
imp 7025 89
imp 7026 89
all 7027
imp 7028 89
imp 7029 89
all 7030
imp 7031 89
imp 7032 89
all 7033
imp 7034 89
imp 6993 7035
imp 7036 89
imp 6989 7037
imp 7038 89
imp 7039 89
all 7040
imp 7041 89
all 7042
ind 2252
imp 722 596
imp 216 89
all 7046
imp 7047 89
= 598 0
imp 7018 671
imp 7050 89
imp 7051 89
imp 7049 7052
imp 7053 89
imp 7054 89
all 7055
imp 7056 89
imp 7057 89
all 7058
imp 7059 89
imp 7060 89
all 7061
imp 7062 89
imp 7063 89
all 7064
imp 7065 89
imp 7048 7066
imp 7067 89
imp 7045 7068
imp 7069 89
spec 7040 0 2909
imp 722 7070
spec 694 0 2909
spec 7072 1 7073
= 0 1
imp 7075 89
imp 7076 722
imp 97 7077
spec 210 0 2909
spec 7078 1 7079
spec 97 1 2909
mp 97 7080 7081
refl 0
law 7083
subst 191 0 1 2909 7084
mp 191 2909 7085
intro 7086
mp 7076 7082 7087
mp 722 7074 7088
mp 7070 7071 7089
intro 7090
mp 7042 2909 7091
intro 7092
imp 722 1460
imp 7018 2091
imp 7095 89
imp 7096 89
imp 7049 7097
imp 7098 89
imp 7099 89
all 7100
imp 7101 89
imp 7102 89
all 7103
imp 7104 89
imp 7105 89
all 7106
imp 7107 89
imp 7108 89
all 7109
imp 7110 89
imp 7048 7111
imp 7112 89
imp 7094 7113
imp 7114 89
spec 7040 51 2909
subst 5078 1 0 2909 5080
spec 1541 0 2909
subst 7115 0 1 7117 7118
mp 7115 7116 7119
intro 7120
mp 7042 2909 7121
intro 7122
mp 192 7093 7123
intro 7124
dne 7125
gen 7126
mp 7043 7044 7127
spec 198 1 2909
mp 192 7129 2909
= 2184 112
imp 7131 89
all 7132
imp 7133 89
imp 7134 191
= 113 387
imp 7136 89
all 7137
imp 7138 89
= 1982 509
imp 2218 2059
imp 7141 89
imp 7142 89
imp 7140 7143
imp 7144 89
imp 7145 89
all 7146
imp 7147 89
imp 7148 89
all 7149
imp 7150 89
imp 7151 89
all 7152
imp 7153 89
imp 7154 89
all 7155
imp 7156 89
imp 7139 7157
imp 7158 89
imp 7135 7159
imp 7160 89
imp 7161 89
all 7162
imp 7163 89
imp 6899 191
= 25 127
imp 7166 89
all 7167
imp 7168 89
= 1271 508
imp 2007 1946
imp 7171 89
imp 7172 89
imp 7170 7173
imp 7174 89
imp 7175 89
all 7176
imp 7177 89
imp 7178 89
all 7179
imp 7180 89
imp 7181 89
all 7182
imp 7183 89
imp 7184 89
all 7185
imp 7186 89
imp 7169 7187
imp 7188 89
imp 7165 7189
imp 7190 89
imp 7191 89
all 7192
= 349 17
imp 7194 89
all 7195
imp 7196 89
imp 7197 191
= 25 263
imp 7199 89
all 7200
imp 7201 89
= 1271 287
imp 1720 1946
imp 7204 89
imp 7205 89
imp 7203 7206
imp 7207 89
imp 7208 89
all 7209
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
imp 7202 7220
imp 7221 89
imp 7198 7222
imp 7223 89
imp 7224 89
all 7225
imp 7226 89
spec 7227 1 2909
= 1855 127
imp 7229 89
all 7230
imp 7231 89
imp 7232 191
= 128 348
imp 7234 89
all 7235
imp 7236 89
= 1695 608
imp 1755 1829
imp 7239 89
imp 7240 89
imp 1896 7241
imp 7242 89
imp 7243 89
imp 7238 7244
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
imp 7255 89
all 7256
imp 7257 89
imp 7237 7258
imp 7259 89
imp 7233 7260
imp 7261 89
imp 7262 89
all 7263
imp 7264 89
= 349 256
imp 7266 89
all 7267
imp 7268 89
imp 7269 191
= 425 263
imp 7271 89
all 7272
imp 7273 89
= 2123 287
imp 1720 2162
imp 7276 89
imp 7277 89
imp 7275 7278
imp 7279 89
imp 7280 89
all 7281
imp 7282 89
imp 7283 89
all 7284
imp 7285 89
imp 7286 89
all 7287
imp 7288 89
imp 7289 89
all 7290
imp 7291 89
imp 7274 7292
imp 7293 89
imp 7270 7294
imp 7295 89
imp 7296 89
all 7297
spec 3068 6 2909
+ 3472 1
= 7300 263
imp 7301 89
all 7302
imp 7303 89
imp 7304 191
= 282 427
imp 7306 89
all 7307
imp 7308 89
= 288 274
= 169 3089
imp 7311 89
all 7312
imp 7313 89
imp 7314 344
all 7315
all 7316
s 1390
* 7318 5
s 7319
= 349 7320
imp 7321 89
all 7322
imp 7323 89
* 1 7320
+ 7325 263
= 17 7326
imp 7327 89
all 7328
imp 7329 89
imp 7330 89
imp 7324 7331
imp 7332 89
imp 7333 89
imp 7317 7334
imp 7335 89
imp 7336 89
imp 304 7337
imp 7338 89
imp 7339 89
all 7340
imp 7341 89
imp 7342 89
all 7343
imp 7344 89
imp 417 1829
imp 7346 89
imp 7347 89
imp 7345 7348
imp 7349 89
imp 7350 89
imp 7310 7351
imp 7352 89
imp 7353 89
all 7354
imp 7355 89
imp 7356 89
all 7357
imp 7358 89
imp 7359 89
all 7360
imp 7361 89
imp 7362 89
all 7363
imp 7364 89
imp 7309 7365
imp 7366 89
imp 7305 7367
imp 7368 89
imp 7369 89
all 7370
imp 7371 89
imp 7232 216
imp 1755 1903
imp 7374 89
imp 7375 89
imp 1896 7376
imp 7377 89
imp 7378 89
imp 7238 7379
imp 7380 89
imp 7381 89
all 7382
imp 7383 89
imp 7384 89
all 7385
imp 7386 89
imp 7387 89
all 7388
imp 7389 89
imp 7390 89
all 7391
imp 7392 89
imp 7237 7393
imp 7394 89
imp 7373 7395
imp 7396 89
spec 7370 8 2909
= 7300 5
imp 7399 89
all 7400
imp 7401 89
= 18 0
imp 7402 7403
= 8 427
imp 7405 89
all 7406
imp 7407 89
= 598 274
* 59 4194
= 7410 17
imp 7411 89
imp 454 7412
imp 7413 89
imp 7414 89
imp 662 7415
imp 7416 89
imp 7417 89
imp 7345 7418
imp 7419 89
imp 7420 89
imp 7409 7421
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
imp 7408 7435
imp 7436 89
imp 7404 7437
imp 7438 89
= 1 127
refl 112
law 7441
subst 7440 112 168 2909 7442
imp 2980 280
imp 1720 2034
imp 7445 89
imp 7446 89
imp 2986 7447
imp 7448 89
imp 7449 89
all 7450
imp 7451 89
imp 7452 89
all 7453
imp 7454 89
imp 7455 89
all 7456
imp 7457 89
imp 7458 89
all 7459
imp 7460 89
imp 2985 7461
imp 7462 89
imp 7444 7463
imp 7464 89
imp 3410 3364
imp 1755 3371
imp 7467 89
imp 7468 89
imp 3044 7469
imp 7470 89
imp 7471 89
imp 3416 7472
imp 7473 89
imp 7474 89
all 7475
imp 7476 89
imp 7477 89
all 7478
imp 7479 89
imp 7480 89
all 7481
imp 7482 89
imp 7483 89
all 7484
imp 7485 89
imp 3415 7486
imp 7487 89
imp 7466 7488
imp 7489 89
= 3010 387
imp 7491 89
all 7492
imp 7493 89
imp 7494 191
= 388 426
imp 7496 89
all 7497
imp 7498 89
= 1789 273
imp 3044 1832
imp 7501 89
imp 7502 89
imp 7500 7503
imp 7504 89
imp 7505 89
all 7506
imp 7507 89
imp 7508 89
all 7509
imp 7510 89
imp 7511 89
all 7512
imp 7513 89
imp 7514 89
all 7515
imp 7516 89
imp 7499 7517
imp 7518 89
imp 7495 7519
imp 7520 89
= 7300 387
imp 7522 89
all 7523
imp 7524 89
imp 7525 6990
= 388 427
imp 7527 89
all 7528
imp 7529 89
= 1789 274
+ 426 127
* 59 7532
= 7533 17
imp 7534 89
imp 454 7535
imp 7536 89
imp 7537 89
imp 1825 7538
imp 7539 89
imp 7540 89
imp 7345 7541
imp 7542 89
imp 7543 89
imp 7531 7544
imp 7545 89
imp 7546 89
all 7547
imp 7548 89
imp 7549 89
all 7550
imp 7551 89
imp 7552 89
all 7553
imp 7554 89
imp 7555 89
all 7556
imp 7557 89
imp 7530 7558
imp 7559 89
imp 7526 7560
imp 7561 89
imp 7521 7562
imp 7490 7563
= 1333 348
imp 7565 89
all 7566
imp 7567 89
imp 7568 191
= 349 508
imp 7570 89
all 7571
imp 7572 89
+ 608 112
= 7574 600
= 388 1871
imp 7576 89
all 7577
imp 7578 89
+ 1876 127
= 17 7580
imp 7581 89
all 7582
imp 7583 89
imp 7584 89
imp 7579 7585
imp 7586 89
imp 7587 89
imp 1868 7588
imp 7589 89
imp 7590 89
imp 304 7591
imp 7592 89
imp 7593 89
all 7594
imp 7595 89
imp 7596 89
all 7597
imp 7598 89
imp 7599 1829
imp 7600 89
imp 7601 89
imp 1381 7602
imp 7603 89
imp 7604 89
imp 7575 7605
imp 7606 89
imp 7607 89
all 7608
imp 7609 89
imp 7610 89
all 7611
imp 7612 89
imp 7613 89
all 7614
imp 7615 89
imp 7616 89
all 7617
imp 7618 89
imp 7573 7619
imp 7620 89
imp 7569 7621
imp 7622 89
+ 3825 1
= 7624 348
imp 7625 89
all 7626
imp 7627 89
imp 7628 216
= 349 509
imp 7630 89
all 7631
imp 7632 89
= 7574 1728
= 169 351
imp 7635 89
all 7636
imp 7637 89
imp 7638 344
all 7639
all 7640
s 1354
* 7642 5
s 7643
= 349 7644
imp 7645 89
all 7646
imp 7647 89
* 1 7644
+ 7649 263
= 17 7650
imp 7651 89
all 7652
imp 7653 89
imp 7654 89
imp 7648 7655
imp 7656 89
imp 7657 89
imp 7641 7658
imp 7659 89
imp 7660 89
imp 304 7661
imp 7662 89
imp 7663 89
all 7664
imp 7665 89
imp 7666 89
all 7667
imp 7668 89
imp 7599 1903
imp 7670 89
imp 7671 89
imp 7669 7672
imp 7673 89
imp 7674 89
imp 7634 7675
imp 7676 89
imp 7677 89
all 7678
imp 7679 89
imp 7680 89
all 7681
imp 7682 89
imp 7683 89
all 7684
imp 7685 89
imp 7686 89
all 7687
imp 7688 89
imp 7633 7689
imp 7690 89
imp 7629 7691
imp 7692 89
imp 7623 7693
imp 2523 7694
all 7695
= 3071 112
imp 7697 89
all 7698
imp 7699 89
imp 7700 280
= 113 287
imp 7702 89
all 7703
imp 7704 89
= 1982 389
imp 3116 2034
imp 7707 89
imp 7708 89
imp 7706 7709
imp 7710 89
imp 7711 89
all 7712
imp 7713 89
imp 7714 89
all 7715
imp 7716 89
imp 7717 89
all 7718
imp 7719 89
imp 7720 89
all 7721
imp 7722 89
imp 7705 7723
imp 7724 89
imp 7701 7725
imp 7726 89
= 3071 256
imp 7728 89
all 7729
imp 7730 89
imp 7731 191
= 425 287
imp 7733 89
all 7734
imp 7735 89
= 2123 389
imp 3116 2162
imp 7738 89
imp 7739 89
imp 7737 7740
imp 7741 89
imp 7742 89
all 7743
imp 7744 89
imp 7745 89
all 7746
imp 7747 89
imp 7748 89
all 7749
imp 7750 89
imp 7751 89
all 7752
imp 7753 89
imp 7736 7754
imp 7755 89
imp 7732 7756
imp 7757 89
+ 4249 1
= 7759 256
imp 7760 89
all 7761
imp 7762 89
imp 7763 216
= 425 608
imp 7765 89
all 7766
imp 7767 89
= 2123 390
= 169 2790
imp 7770 89
all 7771
imp 7772 89
imp 7773 344
all 7774
all 7775
s 3089
* 7777 5
s 7778
= 349 7779
imp 7780 89
all 7781
imp 7782 89
* 1 7779
+ 7784 263
= 17 7785
imp 7786 89
all 7787
imp 7788 89
imp 7789 89
imp 7783 7790
imp 7791 89
imp 7792 89
imp 7776 7793
imp 7794 89
imp 7795 89
imp 304 7796
imp 7797 89
imp 7798 89
all 7799
imp 7800 89
imp 7801 89
all 7802
imp 7803 89
imp 7804 2221
imp 7805 89
imp 7806 89
imp 7769 7807
imp 7808 89
imp 7809 89
all 7810
imp 7811 89
imp 7812 89
all 7813
imp 7814 89
imp 7815 89
all 7816
imp 7817 89
imp 7818 89
all 7819
imp 7820 89
imp 7768 7821
imp 7822 89
imp 7764 7823
imp 7824 89
imp 7758 7825
imp 7727 7826
all 7827
all 7828
spec 2247 127 2909
spec 7829 17 7830
spec 7696 5 7831
spec 7564 1 7832
mp 7465 7833 2909
mp 7296 7834 2909
subst 7439 168 112 7443 7835
mp 7397 7398 7836
intro 7837
mp 7372 2909 7838
intro 7839
gen 7840
mp 7298 7299 7841
intro 7842
dne 7843
mp 7265 2909 7844
intro 7845
gen 7846
mp 7193 7228 7847
intro 7848
dne 7849
mp 7164 2909 7850
intro 7851
gen 7852
mp 196 7130 7853
intro 7854
dne 7855
mp 6985 2909 7856
intro 7857
= 6111 5
imp 7859 89
all 7860
imp 7861 89
imp 7862 1460
= 8 168
imp 7864 89
all 7865
imp 7866 89
= 598 348
imp 4268 344
all 7869
all 7870
= 349 4251
imp 7872 89
all 7873
imp 7874 89
+ 4256 263
= 17 7876
imp 7877 89
all 7878
imp 7879 89
imp 7880 89
imp 7875 7881
imp 7882 89
imp 7883 89
imp 7871 7884
imp 7885 89
imp 7886 89
imp 304 7887
imp 7888 89
imp 7889 89
all 7890
imp 7891 89
imp 7892 89
all 7893
imp 7894 89
imp 7895 2091
imp 7896 89
imp 7897 89
imp 7868 7898
imp 7899 89
imp 7900 89
all 7901
imp 7902 89
imp 7903 89
all 7904
imp 7905 89
imp 7906 89
all 7907
imp 7908 89
imp 7909 89
all 7910
imp 7911 89
imp 7867 7912
imp 7913 89
imp 7863 7914
imp 7915 89
spec 6983 51 2909
= 4912 5
imp 7918 89
all 7919
imp 7920 89
imp 7921 1460
= 8 256
imp 7923 89
all 7924
imp 7925 89
= 598 427
imp 6961 2091
imp 7928 89
imp 7929 89
imp 7927 7930
imp 7931 89
imp 7932 89
all 7933
imp 7934 89
imp 7935 89
all 7936
imp 7937 89
imp 7938 89
all 7939
imp 7940 89
imp 7941 89
all 7942
imp 7943 89
imp 7926 7944
imp 7945 89
imp 7922 7946
imp 7947 89
spec 1541 6 2909
subst 7948 0 1 7117 7949
mp 7916 7917 7950
intro 7951
mp 6985 2909 7952
intro 7953
mp 192 7858 7954
intro 7955
dne 7956
gen 7957
intro 7958
gen 7959
mp 6988 7128 7960
mp 2253 6927 7961
intro 7962
imp 1976 89
= 112 17
imp 7965 89
= 17 112
imp 7967 89
= 112 1
imp 7969 89
imp 7970 4959
imp 1091 7971
spec 210 17 2909
spec 7972 112 7973
= 349 5
imp 7975 89
all 7976
imp 7977 89
imp 7978 89
= 8 263
imp 7980 89
all 7981
imp 7982 89
imp 7979 7983
spec 1545 112 2909
spec 7984 17 7985
mp 7964 7986 2909
mp 1981 7974 7987
= 1 112
refl 17
law 7990
subst 7989 17 112 2909 7991
mp 7965 2909 7992
intro 7993
mp 7968 7988 7994
imp 1859 7403
imp 1825 7415
imp 7997 89
imp 7998 89
imp 1896 7999
imp 8000 89
imp 8001 89
imp 1861 8002
imp 8003 89
imp 8004 89
all 8005
imp 8006 89
imp 8007 89
all 8008
imp 8009 89
imp 8010 89
all 8011
imp 8012 89
imp 8013 89
all 8014
imp 8015 89
imp 1023 8016
imp 8017 89
imp 7996 8018
imp 8019 89
imp 1783 280
imp 1825 460
imp 8022 89
imp 8023 89
imp 1720 8024
imp 8025 89
imp 8026 89
imp 1790 8027
imp 8028 89
imp 8029 89
all 8030
imp 8031 89
imp 8032 89
all 8033
imp 8034 89
imp 8035 89
all 8036
imp 8037 89
imp 8038 89
all 8039
imp 8040 89
imp 1788 8041
imp 8042 89
imp 8021 8043
imp 8044 89
imp 1689 3364
imp 1720 7469
imp 8047 89
imp 8048 89
imp 1696 8049
imp 8050 89
imp 8051 89
all 8052
imp 8053 89
imp 8054 89
all 8055
imp 8056 89
imp 8057 89
all 8058
imp 8059 89
imp 8060 89
all 8061
imp 8062 89
imp 1694 8063
imp 8064 89
imp 8046 8065
imp 8066 89
+ 387 5
= 8068 263
= 3010 263
imp 8070 89
all 8071
imp 8072 89
= 112 0
imp 8073 8074
= 282 426
imp 8076 89
all 8077
imp 8078 89
= 288 273
* 59 508
= 8081 17
imp 8082 89
imp 454 8083
imp 8084 89
imp 8085 89
imp 417 8086
imp 8087 89
imp 8088 89
imp 3044 8089
imp 8090 89
imp 8091 89
imp 8080 8092
imp 8093 89
imp 8094 89
all 8095
imp 8096 89
imp 8097 89
all 8098
imp 8099 89
imp 8100 89
all 8101
imp 8102 89
imp 8103 89
all 8104
imp 8105 89
imp 8079 8106
imp 8107 89
imp 8075 8108
imp 8109 89
= 3010 348
imp 8111 89
all 8112
imp 8113 89
imp 8114 191
= 349 426
imp 8116 89
all 8117
imp 8118 89
= 7574 273
imp 3044 7602
imp 8121 89
imp 8122 89
imp 8120 8123
imp 8124 89
imp 8125 89
all 8126
imp 8127 89
imp 8128 89
all 8129
imp 8130 89
imp 8131 89
all 8132
imp 8133 89
imp 8134 89
all 8135
imp 8136 89
imp 8119 8137
imp 8138 89
imp 8115 8139
imp 8140 89
= 7300 348
imp 8142 89
all 8143
imp 8144 89
= 113 0
imp 8145 8146
= 349 427
imp 8148 89
all 8149
imp 8150 89
= 7574 274
+ 508 127
* 59 8153
= 8154 17
imp 8155 89
imp 454 8156
imp 8157 89
imp 8158 89
imp 7599 8159
imp 8160 89
imp 8161 89
imp 7345 8162
imp 8163 89
imp 8164 89
imp 8152 8165
imp 8166 89
imp 8167 89
all 8168
imp 8169 89
imp 8170 89
all 8171
imp 8172 89
imp 8173 89
all 8174
imp 8175 89
imp 8176 89
all 8177
imp 8178 89
imp 8151 8179
imp 8180 89
imp 8147 8181
imp 8182 89
imp 8141 8183
imp 8110 8184
imp 8069 8185
+ 348 17
= 8187 426
imp 1337 280
imp 1381 3119
imp 8190 89
imp 8191 89
imp 1346 8192
imp 8193 89
imp 8194 89
all 8195
imp 8196 89
imp 8197 89
all 8198
imp 8199 89
imp 8200 89
all 8201
imp 8202 89
imp 8203 89
all 8204
imp 8205 89
imp 1344 8206
imp 8207 89
imp 8189 8208
imp 8209 89
= 1333 427
imp 8211 89
all 8212
imp 8213 89
imp 8214 191
= 3010 508
imp 8216 89
all 8217
imp 8218 89
+ 274 112
= 8220 600
= 388 7320
imp 8222 89
all 8223
imp 8224 89
+ 7325 127
= 17 8226
imp 8227 89
all 8228
imp 8229 89
imp 8230 89
imp 8225 8231
imp 8232 89
imp 8233 89
imp 7317 8234
imp 8235 89
imp 8236 89
imp 304 8237
imp 8238 89
imp 8239 89
all 8240
imp 8241 89
imp 8242 89
all 8243
imp 8244 89
imp 8245 1829
imp 8246 89
imp 8247 89
imp 1381 8248
imp 8249 89
imp 8250 89
imp 8221 8251
imp 8252 89
imp 8253 89
all 8254
imp 8255 89
imp 8256 89
all 8257
imp 8258 89
imp 8259 89
all 8260
imp 8261 89
imp 8262 89
all 8263
imp 8264 89
imp 8219 8265
imp 8266 89
imp 8215 8267
imp 8268 89
= 7624 427
imp 8270 89
all 8271
imp 8272 89
imp 8273 216
= 3010 509
imp 8275 89
all 8276
imp 8277 89
= 8220 1728
imp 8245 1903
imp 8280 89
imp 8281 89
imp 7669 8282
imp 8283 89
imp 8284 89
imp 8279 8285
imp 8286 89
imp 8287 89
all 8288
imp 8289 89
imp 8290 89
all 8291
imp 8292 89
imp 8293 89
all 8294
imp 8295 89
imp 8296 89
all 8297
imp 8298 89
imp 8278 8299
imp 8300 89
imp 8274 8301
imp 8302 89
imp 8269 8303
imp 8210 8304
imp 8188 8305
all 8306
+ 427 17
= 8308 508
= 3071 508
imp 8310 89
all 8311
imp 8312 89
imp 8313 280
= 3254 287
imp 8315 89
all 8316
imp 8317 89
= 3259 389
imp 3116 3287
imp 8320 89
imp 8321 89
imp 8319 8322
imp 8323 89
imp 8324 89
all 8325
imp 8326 89
imp 8327 89
all 8328
imp 8329 89
imp 8330 89
all 8331
imp 8332 89
imp 8333 89
all 8334
imp 8335 89
imp 8318 8336
imp 8337 89
imp 8314 8338
imp 8339 89
= 3071 509
imp 8341 89
all 8342
imp 8343 89
imp 8344 191
= 1333 287
imp 8346 89
all 8347
imp 8348 89
+ 1728 112
= 8350 389
= 388 7644
imp 8352 89
all 8353
imp 8354 89
+ 7649 127
= 17 8356
imp 8357 89
all 8358
imp 8359 89
imp 8360 89
imp 8355 8361
imp 8362 89
imp 8363 89
imp 7641 8364
imp 8365 89
imp 8366 89
imp 304 8367
imp 8368 89
imp 8369 89
all 8370
imp 8371 89
imp 8372 89
all 8373
imp 8374 89
imp 8375 1829
imp 8376 89
imp 8377 89
imp 3116 8378
imp 8379 89
imp 8380 89
imp 8351 8381
imp 8382 89
imp 8383 89
all 8384
imp 8385 89
imp 8386 89
all 8387
imp 8388 89
imp 8389 89
all 8390
imp 8391 89
imp 8392 89
all 8393
imp 8394 89
imp 8349 8395
imp 8396 89
imp 8345 8397
imp 8398 89
= 7759 509
imp 8400 89
all 8401
imp 8402 89
imp 8403 216
= 1333 608
imp 8405 89
all 8406
imp 8407 89
= 8350 390
imp 8375 1903
imp 8410 89
imp 8411 89
imp 7804 8412
imp 8413 89
imp 8414 89
imp 8409 8415
imp 8416 89
imp 8417 89
all 8418
imp 8419 89
imp 8420 89
all 8421
imp 8422 89
imp 8423 89
all 8424
imp 8425 89
imp 8426 89
all 8427
imp 8428 89
imp 8408 8429
imp 8430 89
imp 8404 8431
imp 8432 89
imp 8399 8433
imp 8340 8434
imp 8309 8435
all 8436
all 8437
= 1684 287
= 275 127
imp 8440 89
all 8441
imp 8442 89
imp 8443 280
= 128 273
imp 8445 89
all 8446
imp 8447 89
= 1695 289
imp 378 1758
imp 8450 89
imp 8451 89
imp 8449 8452
imp 8453 89
imp 8454 89
all 8455
imp 8456 89
imp 8457 89
all 8458
imp 8459 89
imp 8460 89
all 8461
imp 8462 89
imp 8463 89
all 8464
imp 8465 89
imp 8448 8466
imp 8467 89
imp 8444 8468
imp 8469 89
= 275 387
imp 8471 89
all 8472
imp 8473 89
imp 8474 191
= 388 273
imp 8476 89
all 8477
imp 8478 89
= 1789 289
imp 378 1832
imp 8481 89
imp 8482 89
imp 8480 8483
imp 8484 89
imp 8485 89
all 8486
imp 8487 89
imp 8488 89
all 8489
imp 8490 89
imp 8491 89
all 8492
imp 8493 89
imp 8494 89
all 8495
imp 8496 89
imp 8479 8497
imp 8498 89
imp 8475 8499
imp 8500 89
+ 2132 1
= 8502 387
imp 8503 89
all 8504
imp 8505 89
imp 8506 216
= 388 274
imp 8508 89
all 8509
imp 8510 89
= 1789 1390
= 169 2630
imp 8513 89
all 8514
imp 8515 89
imp 8516 344
all 8517
all 8518
s 351
* 8520 5
s 8521
= 349 8522
imp 8523 89
all 8524
imp 8525 89
* 1 8522
+ 8527 263
= 17 8528
imp 8529 89
all 8530
imp 8531 89
imp 8532 89
imp 8526 8533
imp 8534 89
imp 8535 89
imp 8519 8536
imp 8537 89
imp 8538 89
imp 304 8539
imp 8540 89
imp 8541 89
all 8542
imp 8543 89
imp 8544 89
all 8545
imp 8546 89
imp 8547 1906
imp 8548 89
imp 8549 89
imp 8512 8550
imp 8551 89
imp 8552 89
all 8553
imp 8554 89
imp 8555 89
all 8556
imp 8557 89
imp 8558 89
all 8559
imp 8560 89
imp 8561 89
all 8562
imp 8563 89
imp 8511 8564
imp 8565 89
imp 8507 8566
imp 8567 89
imp 8501 8568
imp 8470 8569
imp 8439 8570
all 8571
all 8572
all 8573
spec 1934 127 2909
spec 8574 112 8575
spec 8438 1 8576
spec 8307 17 8577
spec 8186 5 8578
mp 2119 8579 2909
mp 8067 8580 2909
mp 8045 8581 2909
mp 8020 2909 8582
intro 8583
gen 8584
mp 2121 7995 8585
intro 8586
dne 8587
mp 2242 2909 8588
intro 8589
imp 1859 191
imp 1896 1832
imp 8592 89
imp 8593 89
imp 1861 8594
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
imp 1023 8608
imp 8609 89
imp 8591 8610
imp 8611 89
= 1 18
= 13 51
= 425 112
imp 8615 89
all 8616
imp 8617 89
imp 8618 1460
= 113 112
imp 8620 89
all 8621
imp 8622 89
= 1982 426
imp 2031 1517
imp 8625 89
imp 8626 89
imp 1306 8627
imp 8628 89
imp 8629 89
imp 8624 8630
imp 8631 89
imp 8632 89
all 8633
imp 8634 89
imp 8635 89
all 8636
imp 8637 89
imp 8638 89
all 8639
imp 8640 89
imp 8641 89
all 8642
imp 8643 89
imp 8623 8644
imp 8645 89
imp 8619 8646
imp 8647 89
imp 8618 280
imp 1306 2034
imp 8650 89
imp 8651 89
imp 8624 8652
imp 8653 89
imp 8654 89
all 8655
imp 8656 89
imp 8657 89
all 8658
imp 8659 89
imp 8660 89
all 8661
imp 8662 89
imp 8663 89
all 8664
imp 8665 89
imp 8623 8666
imp 8667 89
imp 8649 8668
imp 8669 89
= 388 127
imp 8671 89
all 8672
imp 8673 89
imp 8674 3364
= 128 127
imp 8676 89
all 8677
imp 8678 89
= 1695 508
imp 2007 7469
imp 8681 89
imp 8682 89
imp 8680 8683
imp 8684 89
imp 8685 89
all 8686
imp 8687 89
imp 8688 89
all 8689
imp 8690 89
imp 8691 89
all 8692
imp 8693 89
imp 8694 89
all 8695
imp 8696 89
imp 8679 8697
imp 8698 89
imp 8675 8699
imp 8700 89
imp 8674 191
imp 2007 7241
imp 8703 89
imp 8704 89
imp 8680 8705
imp 8706 89
imp 8707 89
all 8708
imp 8709 89
imp 8710 89
all 8711
imp 8712 89
imp 8713 89
all 8714
imp 8715 89
imp 8716 89
all 8717
imp 8718 89
imp 8679 8719
imp 8720 89
imp 8702 8721
imp 8722 89
imp 8723 6382
imp 8701 8724
= 349 263
imp 8726 89
all 8727
imp 8728 89
imp 8729 280
= 282 263
imp 8731 89
all 8732
imp 8733 89
= 288 287
imp 1720 463
imp 8736 89
imp 8737 89
imp 8735 8738
imp 8739 89
imp 8740 89
all 8741
imp 8742 89
imp 8743 89
all 8744
imp 8745 89
imp 8746 89
all 8747
imp 8748 89
imp 8749 89
all 8750
imp 8751 89
imp 8734 8752
imp 8753 89
imp 8730 8754
imp 8755 89
imp 8729 191
imp 1720 7348
imp 8758 89
imp 8759 89
imp 8735 8760
imp 8761 89
imp 8762 89
all 8763
imp 8764 89
imp 8765 89
all 8766
imp 8767 89
imp 8768 89
all 8769
imp 8770 89
imp 8771 89
all 8772
imp 8773 89
imp 8734 8774
imp 8775 89
imp 8757 8776
imp 8777 89
imp 8778 104
imp 8756 8779
all 8780
= 3010 112
imp 8782 89
all 8783
imp 8784 89
imp 8785 280
= 113 426
imp 8787 89
all 8788
imp 8789 89
= 1982 273
imp 3044 2034
imp 8792 89
imp 8793 89
imp 8791 8794
imp 8795 89
imp 8796 89
all 8797
imp 8798 89
imp 8799 89
all 8800
imp 8801 89
imp 8802 89
all 8803
imp 8804 89
imp 8805 89
all 8806
imp 8807 89
imp 8790 8808
imp 8809 89
imp 8786 8810
imp 8811 89
imp 8785 191
imp 3044 2059
imp 8814 89
imp 8815 89
imp 8791 8816
imp 8817 89
imp 8818 89
all 8819
imp 8820 89
imp 8821 89
all 8822
imp 8823 89
imp 8824 89
all 8825
imp 8826 89
imp 8827 89
all 8828
imp 8829 89
imp 8790 8830
imp 8831 89
imp 8813 8832
imp 8833 89
imp 8834 104
imp 8812 8835
all 8836
all 8837
spec 2085 17 2909
spec 8838 17 8839
spec 8781 5 8840
spec 8725 51 8841
= 7 127
imp 8843 89
all 8844
imp 8845 89
imp 8846 3364
= 1695 127
imp 1487 7469
imp 8849 89
imp 8850 89
imp 8848 8851
imp 8852 89
imp 8853 89
all 8854
imp 8855 89
imp 8856 89
all 8857
imp 8858 89
imp 8859 89
all 8860
imp 8861 89
imp 8862 89
all 8863
imp 8864 89
imp 1091 8865
imp 8866 89
imp 8847 8867
imp 8868 89
subst 8869 112 17 2909 2909
mp 8670 8842 8870
spec 2112 17 2909
mp 8648 8871 8872
subst 6420 5 51 8873 6422
= 231 51
imp 1853 191
imp 1783 8876
imp 3065 191
imp 3014 8878
all 8879
spec 1971 112 2909
spec 8880 168 8881
spec 8877 1 8882
= 7 387
imp 8884 89
all 8885
imp 8886 89
subst 7440 112 17 2909 7442
spec 92 168 2909
subst 8887 17 112 8888 8889
mp 2117 8883 8890
mp 2183 8891 2909
subst 5078 1 0 8892 5080
subst 8875 0 1 8893 6823
subst 8614 51 5 8874 8894
refl 8
law 8896
subst 8613 8 51 8895 8897
imp 8887 1460
= 1789 127
imp 1825 1517
imp 8901 89
imp 8902 89
imp 1487 8903
imp 8904 89
imp 8905 89
imp 8900 8906
imp 8907 89
imp 8908 89
all 8909
imp 8910 89
imp 8911 89
all 8912
imp 8913 89
imp 8914 89
all 8915
imp 8916 89
imp 8917 89
all 8918
imp 8919 89
imp 4959 8920
imp 8921 89
imp 8899 8922
imp 8923 89
= 256 193
refl 168
law 8926
subst 8925 17 112 8888 8927
spec 2112 168 2909
subst 8924 168 256 8928 8929
subst 8612 51 8 8898 8930
mp 2242 2909 8931
intro 8932
mp 7966 8590 8933
intro 8934
dne 8935
mp 2242 2909 8936
intro 8937
= 13 0
imp 1689 191
imp 1720 7241
imp 8941 89
imp 8942 89
imp 1696 8943
imp 8944 89
imp 8945 89
all 8946
imp 8947 89
imp 8948 89
all 8949
imp 8950 89
imp 8951 89
all 8952
imp 8953 89
imp 8954 89
all 8955
imp 8956 89
imp 1694 8957
imp 8958 89
imp 8940 8959
imp 8960 89
imp 8961 191
imp 1689 8962
spec 8880 17 8881
spec 8963 5 8964
mp 1976 8965 2909
mp 2055 8966 2909
subst 6420 5 0 8967 6422
= 2 0
= 113 256
imp 8970 89
all 8971
imp 8972 89
imp 1091 7978
imp 1689 8974
= 3010 5
imp 8976 89
all 8977
imp 8978 89
imp 108 8979
imp 3014 8980
all 8981
spec 125 256 2909
spec 8982 17 8983
spec 8975 168 8984
mp 1976 8985 2909
spec 102 17 2909
mp 8973 8986 8987
mp 2117 8883 8988
mp 2183 8989 2909
subst 5078 1 0 8990 5080
add0 0
law 8992
subst 8969 0 1 8991 8993
subst 8939 0 5 8968 8994
subst 8613 8 0 8995 8897
= 1855 5
imp 8997 89
all 8998
imp 8999 89
imp 9000 596
= 8 348
imp 9002 89
all 9003
imp 9004 89
= 598 608
imp 1896 671
imp 9007 89
imp 9008 89
imp 9006 9009
imp 9010 89
imp 9011 89
all 9012
imp 9013 89
imp 9014 89
all 9015
imp 9016 89
imp 9017 89
all 9018
imp 9019 89
imp 9020 89
all 9021
imp 9022 89
imp 9005 9023
imp 9024 89
imp 9001 9025
imp 9026 89
imp 9000 9027
spec 694 256 2909
spec 9028 168 9029
= 1855 6
imp 9031 89
all 9032
imp 9033 89
imp 7978 9034
spec 175 256 2909
spec 9035 17 9036
mp 1976 9037 2909
mp 2188 9030 9038
subst 8612 0 8 8996 9039
mp 2242 2909 9040
intro 9041
mp 7964 8938 9042
intro 9043
dne 9044
intro 9045
intro 9046
gen 9047
gen 9048
gen 9049
gen 9050
mp 2248 7963 9051
intro 9052
spec 1269 1 2909
imp 6884 1460
= 25 17
imp 9056 89
all 9057
imp 9058 89
= 1271 263
imp 1330 1517
imp 9061 89
imp 9062 89
imp 635 9063
imp 9064 89
imp 9065 89
imp 9060 9066
imp 9067 89
imp 9068 89
all 9069
imp 9070 89
imp 9071 89
all 9072
imp 9073 89
imp 9074 89
all 9075
imp 9076 89
imp 9077 89
all 9078
imp 9079 89
imp 9059 9080
imp 9081 89
imp 9055 9082
imp 9083 89
* 52 51
= 9085 1
+ 5 0
= 9087 5
+ 17 0
= 9089 17
= 1512 5
imp 9091 8648
imp 1570 9092
imp 1666 9093
imp 1666 9094
imp 9090 9095
+ 112 0
= 9097 112
imp 3641 89
imp 424 9099
imp 9100 89
imp 9101 89
imp 304 9102
imp 9103 89
imp 9104 89
all 9105
imp 9106 89
imp 9107 89
all 9108
imp 9109 89
= 388 429
imp 9111 89
all 9112
imp 9113 89
+ 434 127
= 17 9115
imp 9116 89
all 9117
imp 9118 89
imp 9119 89
imp 9114 9120
imp 9121 89
imp 9122 89
imp 424 9123
imp 9124 89
imp 9125 89
imp 304 9126
imp 9127 89
imp 9128 89
all 9129
imp 9130 89
imp 9131 89
all 9132
imp 9133 89
imp 8674 1460
imp 1755 1517
imp 9136 89
imp 9137 89
imp 2007 9138
imp 9139 89
imp 9140 89
imp 8680 9141
imp 9142 89
imp 9143 89
all 9144
imp 9145 89
imp 9146 89
all 9147
imp 9148 89
imp 9149 89
all 9150
imp 9151 89
imp 9152 89
all 9153
imp 9154 89
imp 8679 9155
imp 9156 89
imp 9135 9157
imp 9158 89
imp 1513 9159
imp 1570 9160
imp 9134 9161
imp 9110 9162
imp 9098 9163
all 9164
+ 127 0
= 9166 127
imp 8729 1460
imp 417 1517
imp 9169 89
imp 9170 89
imp 1720 9171
imp 9172 89
imp 9173 89
imp 8735 9174
imp 9175 89
imp 9176 89
all 9177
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
imp 8734 9188
imp 9189 89
imp 9168 9190
imp 9191 89
imp 1513 9192
imp 1570 9193
imp 662 9194
imp 1487 9195
imp 9167 9196
all 9197
all 9198
= 3010 426
imp 9200 89
all 9201
imp 9202 89
imp 9203 1460
= 1340 426
imp 9205 89
all 9206
imp 9207 89
= 1345 273
imp 1417 1517
imp 9210 89
imp 9211 89
imp 3044 9212
imp 9213 89
imp 9214 89
imp 9209 9215
imp 9216 89
imp 9217 89
all 9218
imp 9219 89
imp 9220 89
all 9221
imp 9222 89
imp 9223 89
all 9224
imp 9225 89
imp 9226 89
all 9227
imp 9228 89
imp 9208 9229
imp 9230 89
imp 9204 9231
imp 9232 89
imp 1513 9233
imp 454 9234
imp 1330 9235
imp 635 9236
imp 9060 9237
all 9238
all 9239
all 9240
= 1333 508
imp 9242 89
all 9243
imp 9244 89
imp 9245 1338
= 3254 508
imp 9247 89
all 9248
imp 9249 89
= 3259 600
imp 3284 1423
imp 9252 89
imp 9253 89
imp 1381 9254
imp 9255 89
imp 9256 89
imp 9251 9257
imp 9258 89
imp 9259 89
all 9260
imp 9261 89
imp 9262 89
all 9263
imp 9264 89
imp 9265 89
all 9266
imp 9267 89
imp 9268 89
all 9269
imp 9270 89
imp 9250 9271
imp 9272 89
imp 9246 9273
imp 9274 89
imp 1332 9275
imp 454 9276
imp 2031 9277
imp 1306 9278
imp 8624 9279
all 9280
all 9281
all 9282
all 9283
imp 3075 1338
imp 3116 1426
imp 9286 89
imp 9287 89
imp 3081 9288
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
imp 3080 9302
imp 9303 89
imp 9285 9304
imp 9305 89
imp 1332 9306
imp 454 9307
imp 1330 9308
imp 2007 9309
imp 7170 9310
all 9311
all 9312
all 9313
all 9314
all 9315
spec 1458 5 2909
spec 9316 5 9317
spec 9284 51 9318
spec 9241 0 9319
spec 9199 1 9320
spec 9165 1 9321
spec 9096 51 9322
add0 5
law 9324
mp 9088 9323 9325
mp 1225 9326 2909
mp 1225 9327 2909
mp 714 9328 2909
* 5 51
* 9330 51
= 9331 1
spec 53 1 2909
= 9331 52
refl 9085
law 9335
subst 9334 52 1 9333 9336
subst 9332 52 1 9333 9337
mp 9086 9329 9338
mp 9084 2909 9339
intro 9340
gen 9341
mp 1268 9054 9342
intro 9343
dne 9344
gen 9345
mp 2113 9053 9346
intro 9347
imp 607 3172
imp 9349 89
imp 9350 89
imp 304 9351
imp 9352 89
imp 9353 89
all 9354
imp 9355 89
imp 9356 89
all 9357
imp 9358 89
imp 9359 89
all 9360
spec 1269 127 2909
= 127 112
imp 454 89
all 9364
spec 1269 17 2909
= 263 127
= 69 193
imp 9368 89
all 9369
= 59 0
imp 9371 89
spec 198 59 2909
= 0 59
imp 722 7076
spec 189 0 2909
spec 9375 59 9376
= 231 148
imp 9378 89
all 9379
imp 9380 89
imp 722 9381
imp 954 9382
spec 729 5 2909
spec 9383 1 9384
= 425 1730
imp 9386 89
all 9387
imp 9388 89
+ 1735 112
= 17 9390
imp 9391 89
all 9392
imp 9393 89
imp 9394 89
imp 9389 9395
imp 9396 89
imp 9397 89
imp 1727 9398
imp 9399 89
imp 9400 89
imp 304 9401
imp 9402 89
imp 9403 89
all 9404
imp 9405 89
imp 9406 89
all 9407
imp 9408 89
imp 9409 722
spec 1937 426 2909
spec 9410 5 9411
mp 2031 9412 2909
mp 718 9385 9413
imp 638 525
imp 9415 89
imp 9416 89
imp 304 9417
imp 9418 89
imp 9419 89
all 9420
imp 9421 89
imp 9422 89
all 9423
imp 9424 89
imp 9425 722
spec 1937 112 2909
spec 9426 1 9427
mp 454 9428 2909
mp 722 9414 9429
mp 726 9377 9430
= 1 69
subst 9432 59 0 2909 3449
mp 9374 9431 9433
intro 9434
mp 9372 9373 9435
= 426 263
* 426 193
* 263 193
= 9438 9439
* 508 193
= 9441 9438
= 508 426
imp 9442 9443
* 287 193
= 9445 221
= 287 5
imp 9446 9447
all 9448
spec 229 426 2909
spec 9449 263 9450
spec 9444 1 9451
* 508 1
* 426 1
= 9453 9454
* 508 825
= 9456 1
* 69 426
* 263 69
* 825 508
= 9460 1
= 127 1
* 69 263
* 825 426
= 9464 1
* 17 263
* 5 9466
* 426 825
= 1 9468
= 9468 1
* 5 17
* 263 9471
* 17 112
* 426 9473
= 9474 1
* 263 17
* 5 9476
* 426 112
* 17 9478
= 9479 70
* 1 426
= 9454 9481
spec 66 263 2909
spec 9482 17 9483
refl 9477
law 9485
subst 9480 9476 9466 9484 9486
* 2254 17
* 17 426
* 9489 1
* 17 9454
= 9490 9491
* 148 1
* 112 59
= 9493 9494
all 9495
spec 86 5 2909
spec 9496 263 9497
spec 9492 17 9498
* 263 5
* 9500 17
* 426 17
* 9502 112
* 1 112
= 9503 9504
spec 9482 5 9483
refl 9501
law 9507
subst 9505 9500 2254 9506 9508
= 1 9503
* 9502 1
* 426 70
= 9511 9512
* 508 5
* 9514 1
* 508 59
= 9515 9516
all 9517
spec 86 263 2909
spec 9518 5 9519
spec 9513 17 9520
subst 9510 9501 9472 9521 9508
subst 9475 9501 9488 9509 9522
subst 9475 9488 9477 9499 9523
subst 9475 9477 9467 9487 9524
= 9468 9454
= 731 9504
spec 66 17 2909
spec 9527 5 9528
refl 9459
law 9530
subst 9526 69 9471 9529 9531
subst 9470 9472 9467 9525 9532
subst 9469 9459 9467 9533 9531
* 9471 263
* 9473 1
* 17 731
= 9536 9537
spec 9496 17 9497
spec 9538 263 9539
= 9464 9481
refl 9463
law 9542
subst 9541 69 9471 9529 9543
subst 9465 9535 9467 9540 9544
subst 9465 9467 9459 9534 9545
= 1 9464
= 3010 392
imp 9548 89
all 9549
imp 9550 89
+ 397 426
= 17 9552
imp 9553 89
all 9554
imp 9555 89
imp 9556 89
imp 9551 9557
imp 9558 89
imp 9559 89
imp 386 9560
imp 9561 89
imp 9562 89
imp 304 9563
imp 9564 89
imp 9565 89
all 9566
imp 9567 89
imp 9568 89
all 9569
imp 9570 89
= 8153 287
= 275 287
imp 9573 89
all 9574
imp 9575 89
= 263 0
imp 9576 9577
+ 287 1
= 9579 273
imp 9580 89
all 9581
imp 9582 89
+ 389 112
= 9584 289
= 388 3091
imp 9586 89
all 9587
imp 9588 89
+ 3096 127
= 17 9590
imp 9591 89
all 9592
imp 9593 89
imp 9594 89
imp 9589 9595
imp 9596 89
imp 9597 89
imp 3088 9598
imp 9599 89
imp 9600 89
imp 304 9601
imp 9602 89
imp 9603 89
all 9604
imp 9605 89
imp 9606 89
all 9607
imp 9608 89
* 59 273
= 9610 17
imp 9611 89
imp 454 9612
imp 9613 89
imp 9614 89
imp 9609 9615
imp 9616 89
imp 9617 89
imp 378 9618
imp 9619 89
imp 9620 89
imp 9585 9621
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
imp 9583 9635
imp 9636 89
imp 9578 9637
imp 9638 89
= 2771 273
imp 9640 89
all 9641
imp 9642 89
= 426 0
imp 9643 9644
+ 273 1
= 9646 600
imp 9647 89
all 9648
imp 9649 89
+ 289 112
= 9651 379
= 388 353
imp 9653 89
all 9654
imp 9655 89
+ 358 127
= 17 9657
imp 9658 89
all 9659
imp 9660 89
imp 9661 89
imp 9656 9662
imp 9663 89
imp 9664 89
imp 347 9665
imp 9666 89
imp 9667 89
imp 304 9668
imp 9669 89
imp 9670 89
all 9671
imp 9672 89
imp 9673 89
all 9674
imp 9675 89
* 59 600
= 9677 17
imp 9678 89
imp 454 9679
imp 9680 89
imp 9681 89
imp 9676 9682
imp 9683 89
imp 9684 89
imp 2817 9685
imp 9686 89
imp 9687 89
imp 9652 9688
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
imp 9650 9702
imp 9703 89
imp 9645 9704
imp 9705 89
+ 287 263
= 9707 273
= 1333 1392
imp 9709 89
all 9710
imp 9711 89
+ 1397 508
= 17 9713
imp 9714 89
all 9715
imp 9716 89
imp 9717 89
imp 9712 9718
imp 9719 89
imp 9720 89
imp 1389 9721
imp 9722 89
imp 9723 89
imp 304 9724
imp 9725 89
imp 9726 89
all 9727
imp 9728 89
imp 9729 89
all 9730
imp 9731 89
* 731 426
= 9733 127
imp 9359 9734
imp 9571 9735
imp 9732 9736
imp 9708 9737
imp 9706 9738
= 2611 600
imp 9740 89
all 9741
imp 9742 89
= 508 0
imp 9743 9744
= 5381 389
imp 9746 89
all 9747
imp 9748 89
= 5386 1382
* 59 389
= 9751 17
imp 9752 89
imp 454 9753
imp 9754 89
imp 9755 89
imp 5411 9756
imp 9757 89
imp 9758 89
imp 2657 9759
imp 9760 89
imp 9761 89
imp 9750 9762
imp 9763 89
imp 9764 89
all 9765
imp 9766 89
imp 9767 89
all 9768
imp 9769 89
imp 9770 89
all 9771
imp 9772 89
imp 9773 89
all 9774
imp 9775 89
imp 9749 9776
imp 9777 89
imp 9745 9778
imp 9779 89
+ 273 426
= 9781 600
= 3071 1356
imp 9783 89
all 9784
imp 9785 89
+ 1361 287
= 17 9787
imp 9788 89
all 9789
imp 9790 89
imp 9791 89
imp 9786 9792
imp 9793 89
imp 9794 89
imp 1353 9795
imp 9796 89
imp 9797 89
imp 304 9798
imp 9799 89
imp 9800 89
all 9801
imp 9802 89
imp 9803 89
all 9804
imp 9805 89
imp 1279 3324
imp 9807 89
imp 9808 89
imp 304 9809
imp 9810 89
imp 9811 89
all 9812
imp 9813 89
imp 9814 89
all 9815
imp 9816 89
= 8081 263
imp 9817 9818
imp 1417 9819
imp 9806 9820
imp 9782 9821
imp 9780 9822
all 9823
= 2358 389
imp 9825 89
all 9826
imp 9827 89
= 287 0
imp 9828 9829
= 5102 289
imp 9831 89
all 9832
imp 9833 89
= 5107 350
* 59 289
= 9836 17
imp 9837 89
imp 454 9838
imp 9839 89
imp 9840 89
imp 5132 9841
imp 9842 89
imp 9843 89
imp 2405 9844
imp 9845 89
imp 9846 89
imp 9835 9847
imp 9848 89
imp 9849 89
all 9850
imp 9851 89
imp 9852 89
all 9853
imp 9854 89
imp 9855 89
all 9856
imp 9857 89
imp 9858 89
all 9859
imp 9860 89
imp 9834 9861
imp 9862 89
imp 9830 9863
imp 9864 89
+ 600 508
= 9866 389
imp 9409 1419
imp 3284 9868
imp 3116 9869
imp 9867 9870
imp 9865 9871
all 9872
all 9873
= 3492 289
imp 9875 89
all 9876
imp 9877 89
= 273 0
imp 9878 9879
= 5242 379
imp 9881 89
all 9882
imp 9883 89
= 5247 2789
* 59 379
= 9886 17
imp 9887 89
imp 454 9888
imp 9889 89
imp 9890 89
imp 5272 9891
imp 9892 89
imp 9893 89
imp 3538 9894
imp 9895 89
imp 9896 89
imp 9885 9897
imp 9898 89
imp 9899 89
all 9900
imp 9901 89
imp 9902 89
all 9903
imp 9904 89
imp 9905 89
all 9906
imp 9907 89
imp 9908 89
all 9909
imp 9910 89
imp 9884 9911
imp 9912 89
imp 9880 9913
imp 9914 89
imp 454 9611
imp 9609 9916
imp 378 9917
imp 9585 9918
imp 9915 9919
all 9920
all 9921
all 9922
= 3691 379
imp 9924 89
all 9925
imp 9926 89
imp 9927 1338
+ 379 1
= 9929 1382
imp 9930 89
all 9931
imp 9932 89
+ 2789 112
= 9934 305
= 388 3513
imp 9936 89
all 9937
imp 9938 89
+ 3518 127
= 17 9940
imp 9941 89
all 9942
imp 9943 89
imp 9944 89
imp 9939 9945
imp 9946 89
imp 9947 89
imp 3510 9948
imp 9949 89
imp 9950 89
imp 304 9951
imp 9952 89
imp 9953 89
all 9954
imp 9955 89
imp 9956 89
all 9957
imp 9958 89
imp 9959 1423
imp 9960 89
imp 9961 89
imp 3737 9962
imp 9963 89
imp 9964 89
imp 9935 9965
imp 9966 89
imp 9967 89
all 9968
imp 9969 89
imp 9970 89
all 9971
imp 9972 89
imp 9973 89
all 9974
imp 9975 89
imp 9976 89
all 9977
imp 9978 89
imp 9933 9979
imp 9980 89
imp 9928 9981
imp 9982 89
imp 9676 1672
imp 2817 9984
imp 9652 9985
imp 9983 9986
all 9987
all 9988
all 9989
all 9990
imp 4652 1338
imp 3908 1426
imp 9993 89
imp 9994 89
imp 4658 9995
imp 9996 89
imp 9997 89
all 9998
imp 9999 89
imp 10000 89
all 10001
imp 10002 89
imp 10003 89
all 10004
imp 10005 89
imp 10006 89
all 10007
imp 10008 89
imp 4657 10009
imp 10010 89
imp 9992 10011
imp 10012 89
= 1271 1382
imp 2657 1673
imp 10014 10015
imp 10013 10016
all 10017
all 10018
all 10019
all 10020
all 10021
spec 1682 287 2909
spec 10022 508 10023
spec 9991 263 10024
spec 9923 127 10025
spec 9874 112 10026
spec 9824 17 10027
spec 9739 5 10028
mp 9639 10029 2909
mp 9572 10030 2909
mp 9571 10031 2909
mp 2007 10032 2909
mp 662 10033 2909
subst 9547 9463 112 10034 9543
subst 9462 9463 9459 9546 10035
imp 9576 9644
imp 9609 9682
imp 10038 89
imp 10039 89
imp 378 10040
imp 10041 89
imp 10042 89
imp 9585 10043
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
imp 9583 10057
imp 10058 89
imp 10037 10059
imp 10060 89
imp 9643 9744
imp 9676 9756
imp 10063 89
imp 10064 89
imp 2817 10065
imp 10066 89
imp 10067 89
imp 9652 10068
imp 10069 89
imp 10070 89
all 10071
imp 10072 89
imp 10073 89
all 10074
imp 10075 89
imp 10076 89
all 10077
imp 10078 89
imp 10079 89
all 10080
imp 10081 89
imp 9650 10082
imp 10083 89
imp 10062 10084
imp 10085 89
* 731 508
= 10087 127
imp 9359 10088
imp 9571 10089
imp 9732 10090
imp 9708 10091
imp 10086 10092
imp 9743 9829
imp 5411 9841
imp 10095 89
imp 10096 89
imp 2657 10097
imp 10098 89
imp 10099 89
imp 9750 10100
imp 10101 89
imp 10102 89
all 10103
imp 10104 89
imp 10105 89
all 10106
imp 10107 89
imp 10108 89
all 10109
imp 10110 89
imp 10111 89
all 10112
imp 10113 89
imp 9749 10114
imp 10115 89
imp 10094 10116
imp 10117 89
= 1418 263
imp 9817 10119
imp 1417 10120
imp 9806 10121
imp 9782 10122
imp 10118 10123
all 10124
imp 9828 9879
imp 5132 9891
imp 10127 89
imp 10128 89
imp 2405 10129
imp 10130 89
imp 10131 89
imp 9835 10132
imp 10133 89
imp 10134 89
all 10135
imp 10136 89
imp 10137 89
all 10138
imp 10139 89
imp 10140 89
all 10141
imp 10142 89
imp 10143 89
all 10144
imp 10145 89
imp 9834 10146
imp 10147 89
imp 10126 10148
imp 10149 89
imp 9409 9611
imp 3284 10151
imp 3116 10152
imp 9867 10153
imp 10150 10154
all 10155
all 10156
= 600 0
imp 9878 10158
* 59 1382
= 10160 17
imp 10161 89
imp 454 10162
imp 10163 89
imp 10164 89
imp 5272 10165
imp 10166 89
imp 10167 89
imp 3538 10168
imp 10169 89
imp 10170 89
imp 9885 10171
imp 10172 89
imp 10173 89
all 10174
imp 10175 89
imp 10176 89
all 10177
imp 10178 89
imp 10179 89
all 10180
imp 10181 89
imp 10182 89
all 10183
imp 10184 89
imp 9884 10185
imp 10186 89
imp 10159 10187
imp 10188 89
imp 454 9678
imp 9609 10190
imp 378 10191
imp 9585 10192
imp 10189 10193
all 10194
all 10195
all 10196
spec 9991 426 10024
spec 10197 127 10198
spec 10157 112 10199
spec 10125 17 10200
spec 10093 5 10201
mp 10061 10202 2909
mp 9572 10203 2909
mp 9571 10204 2909
mp 2007 10205 2909
mp 662 10206 2909
subst 9461 112 9459 10036 10207
* 5 9489
= 1 9460
* 9471 426
spec 9538 426 9539
* 1 508
= 9460 10213
refl 9458
law 10215
subst 10214 69 9471 9529 10216
subst 9461 10211 10209 10212 10217
subst 10210 9458 10209 10218 10216
* 426 9471
* 508 9473
= 10221 1
* 5 9502
* 508 112
* 17 10224
= 10225 70
= 9453 10213
spec 66 426 2909
spec 10227 17 10228
refl 10223
law 10230
subst 10226 9502 9489 10229 10231
* 5684 17
* 17 508
* 10234 1
* 17 9453
= 10235 10236
spec 9496 426 9497
spec 10237 17 10238
* 426 5
* 10240 17
* 508 17
* 10242 112
= 10243 9504
spec 10227 5 10228
refl 10241
law 10246
subst 10244 10240 5684 10245 10247
= 1 10243
* 10242 1
* 508 70
= 10250 10251
* 287 5
* 10253 1
* 287 59
= 10254 10255
all 10256
spec 86 426 2909
spec 10257 5 10258
spec 10252 17 10259
subst 10249 10241 10220 10260 10247
subst 10222 10241 10233 10248 10261
subst 10222 10233 10223 10239 10262
subst 10222 10223 10209 10232 10263
= 9456 9453
* 426 69
refl 10266
law 10267
subst 10265 69 9471 9529 10268
subst 9457 10220 10209 10264 10269
subst 9457 10209 9458 10219 10270
subst 9457 9458 9459 10208 10271
subst 9455 69 193 2909 10272
mp 9440 9452 10273
mp 9437 2909 10274
intro 10275
gen 10276
mp 9370 9436 10277
intro 10278
dne 10279
mp 9367 2909 10280
intro 10281
gen 10282
mp 9365 9366 10283
intro 10284
dne 10285
mp 9363 2909 10286
intro 10287
gen 10288
mp 9361 9362 10289
intro 10290
dne 10291
mp 7965 2909 10292
intro 10293
gen 10294
mp 9361 9362 10295
intro 10296
dne 10297
mp 37 2909 10298
intro 10299
gen 10300
mp 1980 7987 10301
intro 10302
dne 10303
mp 104 2909 10304
intro 10305
spec 8963 1 8964
mp 1976 10307 2909
mp 2080 10308 2909
subst 5078 1 0 10309 5080
subst 6382 0 1 10310 8967
mp 104 2909 10311
intro 10312
mp 7964 10306 10313
intro 10314
dne 10315
intro 10316
intro 10317
gen 10318
gen 10319
gen 10320
gen 10321
mp 2086 9348 10322
intro 10323
mp 1943 2909 2909
intro 10325
intro 10326
mp 1966 2909 10327
intro 10328
dne 10329
mp 1942 10330 2909
intro 10331
intro 10332
gen 10333
gen 10334
gen 10335
mp 1972 10324 10336
intro 10337
imp 1597 722
all 10339
imp 1937 10340
all 10341
imp 1570 722
all 10343
ind 1937
spec 1572 1 2909
mp 1570 10346 2909
subst 5078 1 51 10347 5080
spec 235 0 2909
subst 722 51 1 10348 10349
intro 10350
gen 10351
mp 10344 10345 10352
imp 5726 344
all 10354
all 10355
imp 10356 5746
imp 10357 89
imp 10358 89
imp 304 10359
imp 10360 89
imp 10361 89
all 10362
imp 10363 89
imp 10364 89
all 10365
imp 10366 89
= 5 780
imp 10368 89
imp 454 10369
imp 10370 89
imp 10371 89
all 10372
imp 10373 89
imp 10367 10374
spec 1641 5 2909
spec 10375 1 10376
mp 1597 10377 2909
subst 6420 5 1632 2909 6422
= 231 256
imp 10380 89
all 10381
imp 10382 89
= 231 387
imp 10384 89
all 10385
imp 10386 89
= 231 1024
imp 10388 89
all 10389
imp 10390 89
imp 722 10391
imp 10387 10392
spec 729 168 2909
spec 10393 1 10394
spec 235 17 2909
mp 10383 10395 10396
imp 454 722
spec 10398 1 2909
mp 1631 10399 2909
mp 722 10397 10400
subst 722 1632 5 10379 10401
intro 10402
mp 1633 2909 2909
intro 10404
intro 10405
mp 1635 2909 10406
intro 10407
dne 10408
mp 1633 10403 10409
intro 10410
mp 1631 2909 2909
intro 10412
intro 10413
mp 1635 2909 10414
intro 10415
dne 10416
mp 1631 10411 10417
intro 10418
mp 1636 10419 2909
mp 718 2909 10420
intro 10421
gen 10422
mp 1638 10378 10423
intro 10424
dne 10425
intro 10426
gen 10427
intro 10428
gen 10429
mp 10342 10353 10430
mp 1938 10338 10431
intro 10432
imp 8145 7403
imp 7599 7415
imp 10435 89
imp 10436 89
imp 7345 10437
imp 10438 89
imp 10439 89
imp 8152 10440
imp 10441 89
imp 10442 89
all 10443
imp 10444 89
imp 10445 89
all 10446
imp 10447 89
imp 10448 89
all 10449
imp 10450 89
imp 10451 89
all 10452
imp 10453 89
imp 8151 10454
imp 10455 89
imp 10434 10456
imp 10457 89
= 4282 0
imp 8273 10459
* 59 4309
= 10461 17
imp 10462 89
imp 454 10463
imp 10464 89
imp 10465 89
imp 8245 10466
imp 10467 89
imp 10468 89
imp 7669 10469
imp 10470 89
imp 10471 89
imp 8279 10472
imp 10473 89
imp 10474 89
all 10475
imp 10476 89
imp 10477 89
all 10478
imp 10479 89
imp 10480 89
all 10481
imp 10482 89
imp 10483 89
all 10484
imp 10485 89
imp 8278 10486
imp 10487 89
imp 10460 10488
imp 10489 89
imp 8403 7049
* 59 4342
= 10492 17
imp 10493 89
imp 454 10494
imp 10495 89
imp 10496 89
imp 8375 10497
imp 10498 89
imp 10499 89
imp 7804 10500
imp 10501 89
imp 10502 89
imp 8409 10503
imp 10504 89
imp 10505 89
all 10506
imp 10507 89
imp 10508 89
all 10509
imp 10510 89
imp 10511 89
all 10512
imp 10513 89
imp 10514 89
all 10515
imp 10516 89
imp 8408 10517
imp 10518 89
imp 10491 10519
imp 10520 89
* 348 1
* 428 10522
* 10523 598
* 509 17
= 10524 10525
+ 6440 1
= 10527 4251
imp 10528 89
all 10529
imp 10530 89
+ 4256 6439
= 17 10532
imp 10533 89
all 10534
imp 10535 89
imp 10536 89
imp 10531 10537
imp 10538 89
imp 10539 89
imp 7871 10540
imp 10541 89
imp 10542 89
imp 304 10543
imp 10544 89
imp 10545 89
all 10546
imp 10547 89
imp 10548 89
all 10549
imp 10550 89
+ 6467 1
= 10552 2134
imp 10553 89
all 10554
imp 10555 89
+ 2139 6466
= 17 10557
imp 10558 89
all 10559
imp 10560 89
imp 10561 89
imp 10556 10562
imp 10563 89
imp 10564 89
imp 2131 10565
imp 10566 89
imp 10567 89
imp 304 10568
imp 10569 89
imp 10570 89
all 10571
imp 10572 89
imp 10573 89
all 10574
imp 10575 89
+ 6497 1
= 10577 1800
imp 10578 89
all 10579
imp 10580 89
+ 1805 6496
= 17 10582
imp 10583 89
all 10584
imp 10585 89
imp 10586 89
imp 10581 10587
imp 10588 89
imp 10589 89
imp 1797 10590
imp 10591 89
imp 10592 89
imp 304 10593
imp 10594 89
imp 10595 89
all 10596
imp 10597 89
imp 10598 89
all 10599
imp 10600 89
+ 427 348
= 10602 509
+ 509 427
= 10604 608
* 390 426
s 10606
+ 10607 1
= 10608 1871
imp 10609 89
all 10610
imp 10611 89
+ 1876 10606
= 17 10613
imp 10614 89
all 10615
imp 10616 89
imp 10617 89
imp 10612 10618
imp 10619 89
imp 10620 89
imp 1868 10621
imp 10622 89
imp 10623 89
imp 304 10624
imp 10625 89
imp 10626 89
all 10627
imp 10628 89
imp 10629 89
all 10630
imp 10631 89
= 425 2134
imp 10633 89
all 10634
imp 10635 89
+ 2139 112
= 17 10637
imp 10638 89
all 10639
imp 10640 89
imp 10641 89
imp 10636 10642
imp 10643 89
imp 10644 89
imp 2131 10645
imp 10646 89
imp 10647 89
imp 304 10648
imp 10649 89
imp 10650 89
all 10651
imp 10652 89
imp 10653 89
all 10654
imp 10655 89
* 10525 1
* 10657 1897
= 10658 6439
= 8502 608
imp 10660 89
all 10661
imp 10662 89
= 1897 0
imp 10663 10664
= 3071 274
imp 10666 89
all 10667
imp 10668 89
+ 390 112
= 10670 1390
= 388 7779
imp 10672 89
all 10673
imp 10674 89
+ 7784 127
= 17 10676
imp 10677 89
all 10678
imp 10679 89
imp 10680 89
imp 10675 10681
imp 10682 89
imp 10683 89
imp 7776 10684
imp 10685 89
imp 10686 89
imp 304 10687
imp 10688 89
imp 10689 89
all 10690
imp 10691 89
imp 10692 89
all 10693
imp 10694 89
+ 273 287
* 59 10696
= 10697 17
imp 10698 89
imp 454 10699
imp 10700 89
imp 10701 89
imp 10695 10702
imp 10703 89
imp 10704 89
imp 8547 10705
imp 10706 89
imp 10707 89
imp 10671 10708
imp 10709 89
imp 10710 89
all 10711
imp 10712 89
imp 10713 89
all 10714
imp 10715 89
imp 10716 89
all 10717
imp 10718 89
imp 10719 89
all 10720
imp 10721 89
imp 10669 10722
imp 10723 89
imp 10665 10724
imp 10725 89
imp 10659 10726
imp 10656 10727
imp 10601 10728
imp 10632 10729
imp 10605 10730
+ 608 509
= 10732 274
* 1390 508
s 10734
+ 10735 1
= 10736 7320
imp 10737 89
all 10738
imp 10739 89
+ 7325 10734
= 17 10741
imp 10742 89
all 10743
imp 10744 89
imp 10745 89
imp 10740 10746
imp 10747 89
imp 10748 89
imp 7317 10749
imp 10750 89
imp 10751 89
imp 304 10752
imp 10753 89
imp 10754 89
all 10755
imp 10756 89
imp 10757 89
all 10758
imp 10759 89
= 425 1800
imp 10761 89
all 10762
imp 10763 89
+ 1805 112
= 17 10765
imp 10766 89
all 10767
imp 10768 89
imp 10769 89
imp 10764 10770
imp 10771 89
imp 10772 89
imp 1797 10773
imp 10774 89
imp 10775 89
imp 304 10776
imp 10777 89
imp 10778 89
all 10779
imp 10780 89
imp 10781 89
all 10782
imp 10783 89
= 7410 6466
+ 1798 1
= 10786 274
imp 10787 89
all 10788
imp 10789 89
= 4194 0
imp 10790 10791
= 275 1728
imp 10793 89
all 10794
imp 10795 89
+ 1390 112
= 10797 1354
= 169 2378
imp 10799 89
all 10800
imp 10801 89
imp 10802 344
all 10803
all 10804
s 2790
* 10806 5
s 10807
= 349 10808
imp 10809 89
all 10810
imp 10811 89
* 1 10808
+ 10813 263
= 17 10814
imp 10815 89
all 10816
imp 10817 89
imp 10818 89
imp 10812 10819
imp 10820 89
imp 10821 89
imp 10805 10822
imp 10823 89
imp 10824 89
imp 304 10825
imp 10826 89
imp 10827 89
all 10828
imp 10829 89
imp 10830 89
all 10831
imp 10832 89
= 388 8522
imp 10834 89
all 10835
imp 10836 89
+ 8527 127
= 17 10838
imp 10839 89
all 10840
imp 10841 89
imp 10842 89
imp 10837 10843
imp 10844 89
imp 10845 89
imp 8519 10846
imp 10847 89
imp 10848 89
imp 304 10849
imp 10850 89
imp 10851 89
all 10852
imp 10853 89
imp 10854 89
all 10855
imp 10856 89
+ 600 273
* 59 10858
= 10859 17
imp 10860 89
imp 454 10861
imp 10862 89
imp 10863 89
imp 10857 10864
imp 10865 89
imp 10866 89
imp 10833 10867
imp 10868 89
imp 10869 89
imp 10798 10870
imp 10871 89
imp 10872 89
all 10873
imp 10874 89
imp 10875 89
all 10876
imp 10877 89
imp 10878 89
all 10879
imp 10880 89
imp 10881 89
all 10882
imp 10883 89
imp 10796 10884
imp 10885 89
imp 10792 10886
imp 10887 89
imp 10785 10888
imp 10784 10889
imp 7599 10890
imp 10760 10891
imp 10733 10892
all 10893
+ 274 608
= 10895 1728
= 425 1871
imp 10897 89
all 10898
imp 10899 89
+ 1876 112
= 17 10901
imp 10902 89
all 10903
imp 10904 89
imp 10905 89
imp 10900 10906
imp 10907 89
imp 10908 89
imp 1868 10909
imp 10910 89
imp 10911 89
imp 304 10912
imp 10913 89
imp 10914 89
all 10915
imp 10916 89
imp 10917 89
all 10918
imp 10919 89
+ 1869 1
= 10921 1728
imp 10922 89
all 10923
imp 10924 89
= 4309 0
imp 10925 10926
= 2771 390
imp 10928 89
all 10929
imp 10930 89
+ 1354 112
= 10932 3089
= 169 3511
imp 10934 89
all 10935
imp 10936 89
imp 10937 344
all 10938
all 10939
s 2630
* 10941 5
s 10942
= 349 10943
imp 10944 89
all 10945
imp 10946 89
* 1 10943
+ 10948 263
= 17 10949
imp 10950 89
all 10951
imp 10952 89
imp 10953 89
imp 10947 10954
imp 10955 89
imp 10956 89
imp 10940 10957
imp 10958 89
imp 10959 89
imp 304 10960
imp 10961 89
imp 10962 89
all 10963
imp 10964 89
imp 10965 89
all 10966
imp 10967 89
= 388 10808
imp 10969 89
all 10970
imp 10971 89
+ 10813 127
= 17 10973
imp 10974 89
all 10975
imp 10976 89
imp 10977 89
imp 10972 10978
imp 10979 89
imp 10980 89
imp 10805 10981
imp 10982 89
imp 10983 89
imp 304 10984
imp 10985 89
imp 10986 89
all 10987
imp 10988 89
imp 10989 89
all 10990
imp 10991 89
+ 389 600
* 59 10993
= 10994 17
imp 10995 89
imp 454 10996
imp 10997 89
imp 10998 89
imp 10992 10999
imp 11000 89
imp 11001 89
imp 10968 11002
imp 11003 89
imp 11004 89
imp 10933 11005
imp 11006 89
imp 11007 89
all 11008
imp 11009 89
imp 11010 89
all 11011
imp 11012 89
imp 11013 89
all 11014
imp 11015 89
imp 11016 89
all 11017
imp 11018 89
imp 10931 11019
imp 11020 89
imp 10927 11021
imp 11022 89
imp 10462 11023
imp 10920 11024
imp 8245 11025
imp 7669 11026
imp 10896 11027
all 11028
all 11029
+ 7318 1
= 11031 390
imp 11032 89
all 11033
imp 11034 89
= 4342 0
imp 11035 11036
= 2611 1390
imp 11038 89
all 11039
imp 11040 89
+ 3089 112
= 11042 351
= 169 3710
imp 11044 89
all 11045
imp 11046 89
imp 11047 344
all 11048
all 11049
s 2378
* 11051 5
s 11052
= 349 11053
imp 11054 89
all 11055
imp 11056 89
* 1 11053
+ 11058 263
= 17 11059
imp 11060 89
all 11061
imp 11062 89
imp 11063 89
imp 11057 11064
imp 11065 89
imp 11066 89
imp 11050 11067
imp 11068 89
imp 11069 89
imp 304 11070
imp 11071 89
imp 11072 89
all 11073
imp 11074 89
imp 11075 89
all 11076
imp 11077 89
= 388 10943
imp 11079 89
all 11080
imp 11081 89
+ 10948 127
= 17 11083
imp 11084 89
all 11085
imp 11086 89
imp 11087 89
imp 11082 11088
imp 11089 89
imp 11090 89
imp 10940 11091
imp 11092 89
imp 11093 89
imp 304 11094
imp 11095 89
imp 11096 89
all 11097
imp 11098 89
imp 11099 89
all 11100
imp 11101 89
+ 289 389
* 59 11103
= 11104 17
imp 11105 89
imp 454 11106
imp 11107 89
imp 11108 89
imp 11102 11109
imp 11110 89
imp 11111 89
imp 11078 11112
imp 11113 89
imp 11114 89
imp 11043 11115
imp 11116 89
imp 11117 89
all 11118
imp 11119 89
imp 11120 89
all 11121
imp 11122 89
imp 11123 89
all 11124
imp 11125 89
imp 11126 89
all 11127
imp 11128 89
imp 11041 11129
imp 11130 89
imp 11037 11131
imp 11132 89
imp 10493 11133
imp 454 11134
imp 8375 11135
imp 7804 11136
imp 8409 11137
all 11138
all 11139
all 11140
+ 7642 1
= 11142 1390
imp 11143 89
all 11144
imp 11145 89
imp 11146 1338
= 2358 1354
imp 11148 89
all 11149
imp 11150 89
+ 351 112
= 11152 2790
= 169 3881
imp 11154 89
all 11155
imp 11156 89
imp 11157 344
all 11158
all 11159
s 3511
* 11161 5
s 11162
= 349 11163
imp 11164 89
all 11165
imp 11166 89
* 1 11163
+ 11168 263
= 17 11169
imp 11170 89
all 11171
imp 11172 89
imp 11173 89
imp 11167 11174
imp 11175 89
imp 11176 89
imp 11160 11177
imp 11178 89
imp 11179 89
imp 304 11180
imp 11181 89
imp 11182 89
all 11183
imp 11184 89
imp 11185 89
all 11186
imp 11187 89
= 388 11053
imp 11189 89
all 11190
imp 11191 89
+ 11058 127
= 17 11193
imp 11194 89
all 11195
imp 11196 89
imp 11197 89
imp 11192 11198
imp 11199 89
imp 11200 89
imp 11050 11201
imp 11202 89
imp 11203 89
imp 304 11204
imp 11205 89
imp 11206 89
all 11207
imp 11208 89
imp 11209 89
all 11210
imp 11211 89
imp 11212 1423
imp 11213 89
imp 11214 89
imp 11188 11215
imp 11216 89
imp 11217 89
imp 11153 11218
imp 11219 89
imp 11220 89
all 11221
imp 11222 89
imp 11223 89
all 11224
imp 11225 89
imp 11226 89
all 11227
imp 11228 89
imp 11229 89
all 11230
imp 11231 89
imp 11151 11232
imp 11233 89
imp 11147 11234
imp 11235 89
imp 1332 11236
imp 454 11237
imp 10695 11238
imp 8547 11239
imp 10671 11240
all 11241
all 11242
all 11243
all 11244
= 1271 1354
+ 7777 1
= 11247 426
imp 11248 89
all 11249
imp 11250 89
imp 11251 1338
= 1340 3089
imp 11253 89
all 11254
imp 11255 89
= 1345 2630
= 169 4033
imp 11258 89
all 11259
imp 11260 89
imp 11261 344
all 11262
all 11263
s 3710
* 11265 5
s 11266
= 349 11267
imp 11268 89
all 11269
imp 11270 89
* 1 11267
+ 11272 263
= 17 11273
imp 11274 89
all 11275
imp 11276 89
imp 11277 89
imp 11271 11278
imp 11279 89
imp 11280 89
imp 11264 11281
imp 11282 89
imp 11283 89
imp 304 11284
imp 11285 89
imp 11286 89
all 11287
imp 11288 89
imp 11289 89
all 11290
imp 11291 89
imp 11292 1426
imp 11293 89
imp 11294 89
imp 11257 11295
imp 11296 89
imp 11297 89
all 11298
imp 11299 89
imp 11300 89
all 11301
imp 11302 89
imp 11303 89
all 11304
imp 11305 89
imp 11306 89
all 11307
imp 11308 89
imp 11256 11309
imp 11310 89
imp 11252 11311
imp 11312 89
imp 1332 11313
imp 454 11314
imp 1330 11315
imp 10833 11316
imp 11246 11317
all 11318
all 11319
all 11320
all 11321
all 11322
spec 1458 509 2909
spec 11323 427 11324
spec 11245 598 11325
spec 11141 348 11326
spec 11030 10525 11327
spec 10894 428 11328
spec 10731 10522 11329
= 10604 1
+ 427 263
s 11332
+ 509 426
s 11334
= 11335 193
refl 11333
law 11337
subst 11336 11332 508 2909 11338
+ 263 426
+ 51 11340
+ 51 11341
= 1 11335
= 11335 1
+ 11341 51
+ 426 508
+ 51 11346
+ 11347 51
= 11348 1
+ 11340 51
+ 51 11350
+ 11346 51
+ 51 11352
= 11353 231
= 11352 1
+ 51 426
+ 263 11356
+ 426 231
+ 51 1340
= 11358 11359
+ 508 8
+ 5 3254
= 11361 11362
all 11363
spec 34 263 2909
spec 11364 51 11365
spec 11360 426 11366
+ 426 51
+ 263 11368
+ 508 51
+ 426 11370
= 11371 1340
+ 1 508
= 3254 11373
spec 15 426 2909
spec 11374 51 11375
refl 11369
law 11377
subst 11372 11368 11356 11376 11378
+ 11346 1
+ 426 3254
= 11380 11381
+ 508 5
+ 11383 1
= 11384 11361
all 11385
spec 23 263 2909
spec 11386 426 11387
spec 11382 51 11388
subst 11355 11369 11357 11379 11389
subst 11355 11357 11341 11367 11390
refl 11351
law 11392
subst 11354 11350 11341 11391 11393
+ 11347 1
+ 51 11380
= 11395 11396
+ 51 5
+ 11398 1
+ 51 8
= 11399 11400
all 11401
spec 23 51 2909
spec 11402 11340 11403
spec 11397 51 11404
subst 11349 11351 11342 11394 11405
s 11341
= 1 11348
+ 11341 0
s 11409
+ 11347 0
s 11411
= 11412 193
add0 11341
law 11414
refl 11410
law 11416
subst 11413 11409 11341 11415 11417
addS 11341 0
law 11419
subst 11349 11410 11407 11418 11420
refl 11345
law 11422
subst 11408 11345 11407 11421 11423
= 11334 1
+ 11356 263
+ 51 508
+ 11427 426
= 11428 1
+ 51 4194
+ 51 4309
= 11431 231
spec 11374 263 11375
refl 11430
law 11434
subst 11432 4194 11340 11433 11435
+ 11427 1
+ 51 3254
= 11437 11438
spec 11402 426 11403
spec 11439 263 11440
subst 11429 11430 11341 11436 11441
+ 1 426
= 11334 11443
= 509 1
= 1 11370
= 11370 1
+ 426 0
s 11448
+ 508 0
s 11450
= 11451 193
add0 426
law 11453
refl 11449
law 11455
subst 11452 11448 426 11454 11456
addS 426 0
law 11458
subst 11447 11449 427 11457 11459
refl 11368
law 11461
subst 11446 11368 427 11460 11462
subst 11445 11368 11356 11376 11463
refl 11332
law 11465
subst 11444 427 11356 11464 11466
subst 11425 11426 11341 11442 11467
subst 11336 11332 11341 11468 11338
subst 11344 11407 11345 11424 11469
subst 11344 11345 11342 11406 11470
subst 11343 11333 11342 11471 11338
+ 51 263
+ 11356 11473
+ 11427 11356
= 11475 1
+ 426 11473
+ 51 11477
+ 508 11356
+ 51 11479
= 11480 231
= 11479 1
+ 508 231
= 11483 11438
+ 287 8
+ 5 9579
= 11485 11486
all 11487
spec 34 426 2909
spec 11488 51 11489
spec 11484 263 11490
subst 11482 11430 11341 11436 11491
refl 11478
law 11493
subst 11481 11477 11341 11492 11494
spec 11439 11473 11440
subst 11476 11478 11342 11495 11496
+ 11356 348
+ 11427 427
= 11499 11437
= 427 1
+ 263 51
= 1340 11443
spec 15 263 2909
spec 11503 51 11504
= 1 11368
= 11368 1
+ 263 0
s 11508
= 11449 193
add0 263
law 11511
refl 11509
law 11513
subst 11510 11508 263 11512 11514
addS 263 0
law 11516
subst 11507 11509 348 11515 11517
refl 11502
law 11519
subst 11506 11502 348 11518 11520
subst 11501 11502 11473 11505 11521
refl 11498
law 11523
subst 11500 348 11473 11522 11524
+ 1 427
= 10604 11526
refl 10602
law 11528
subst 11527 427 11356 11464 11529
subst 11331 11498 11474 11525 11530
subst 11331 11474 11342 11497 11531
subst 11331 11342 11333 11472 11532
subst 11331 11333 509 11339 11533
mp 10603 11330 11534
= 425 392
imp 11536 89
all 11537
imp 11538 89
+ 397 112
= 17 11540
imp 11541 89
all 11542
imp 11543 89
imp 11544 89
imp 11539 11545
imp 11546 89
imp 11547 89
imp 386 11548
imp 11549 89
imp 11550 89
imp 304 11551
imp 11552 89
imp 11553 89
all 11554
imp 11555 89
imp 11556 89
all 11557
imp 11558 89
* 390 112
s 11560
+ 11561 1
= 11562 1871
imp 11563 89
all 11564
imp 11565 89
+ 1876 11560
= 17 11567
imp 11568 89
all 11569
imp 11570 89
imp 11571 89
imp 11566 11572
imp 11573 89
imp 11574 89
imp 1868 11575
imp 11576 89
imp 11577 89
imp 304 11578
imp 11579 89
imp 11580 89
all 11581
imp 11582 89
imp 11583 89
all 11584
imp 11585 89
imp 11559 11586
spec 1265 508 2909
spec 11587 17 11588
mp 2007 11589 2909
mp 10601 11535 11590
* 1728 112
s 11592
+ 11593 1
= 11594 1800
imp 11595 89
all 11596
imp 11597 89
+ 1805 11592
= 17 11599
imp 11600 89
all 11601
imp 11602 89
imp 11603 89
imp 11598 11604
imp 11605 89
imp 11606 89
imp 1797 11607
imp 11608 89
imp 11609 89
imp 304 11610
imp 11611 89
imp 11612 89
all 11613
imp 11614 89
imp 11615 89
all 11616
imp 11617 89
imp 9409 11618
spec 1265 426 2909
spec 11619 5 11620
mp 2031 11621 2909
mp 10576 11591 11622
+ 5083 1
= 11624 2134
imp 11625 89
all 11626
imp 11627 89
+ 2139 5082
= 17 11629
imp 11630 89
all 11631
imp 11632 89
imp 11633 89
imp 11628 11634
imp 11635 89
imp 11636 89
imp 2131 11637
imp 11638 89
imp 11639 89
imp 304 11640
imp 11641 89
imp 11642 89
all 11643
imp 11644 89
imp 11645 89
all 11646
imp 11647 89
imp 9817 11648
spec 1265 263 2909
spec 11649 1 11650
mp 9359 11651 2909
mp 10551 11623 11652
* 10525 428
* 11654 1897
= 11655 1
* 5 10522
* 11657 127
* 427 11658
* 428 1
* 11660 112
* 348 11661
+ 11659 11662
* 17 428
* 11664 263
* 509 11665
* 10525 5
* 11667 127
* 427 11668
+ 11666 11669
= 11670 1
* 427 17
* 348 17
+ 11672 11673
* 509 112
* 427 112
+ 11675 11676
* 193 112
= 11677 11678
= 1 287
= 1 11334
subst 11681 11332 508 2909 11466
refl 508
law 11683
subst 11680 508 11332 11682 11684
= 11677 1
+ 9466 9489
+ 17 11687
+ 17 11688
* 11333 17
* 11335 112
= 1 11691
= 11691 1
* 11342 17
+ 51 11347
* 11695 112
= 11696 1
* 11341 17
+ 4518 11698
* 11347 112
+ 4480 11700
= 11701 1
+ 17 11698
+ 112 11700
= 11704 113
= 11700 1
* 11340 17
+ 4518 11707
* 11346 112
+ 4480 11709
= 11710 1
+ 17 11707
+ 112 11709
= 11713 113
= 11709 1
+ 9476 9502
+ 9478 10224
= 11717 1
+ 9466 9502
+ 5777 10224
+ 5777 1
= 11720 11721
refl 11719
law 11723
subst 11722 9502 9489 10229 11724
+ 1 10224
= 11717 11726
refl 11716
law 11728
subst 11727 9476 9466 9484 11729
subst 11718 11719 11687 11725 11730
* 11346 1
+ 9454 9453
= 11732 11733
* 11383 1
+ 9453 59
= 11735 11736
all 11737
spec 80 263 2909
spec 11738 426 11739
spec 11734 17 11740
subst 11715 11716 11687 11731 11741
refl 11712
law 11743
subst 11714 11707 11687 11742 11744
+ 1 11709
= 11710 11746
spec 56 17 2909
refl 11708
law 11749
subst 11747 4518 17 11748 11750
subst 11711 11712 11688 11745 11751
* 11347 1
+ 55 11732
= 11753 11754
* 11398 1
+ 55 59
= 11756 11757
all 11758
spec 80 51 2909
spec 11759 11340 11760
spec 11755 17 11761
subst 11706 11708 11688 11752 11762
refl 11703
law 11764
subst 11705 11698 11688 11763 11765
+ 1 11700
= 11701 11767
refl 11699
law 11769
subst 11768 4518 17 11748 11770
subst 11702 11703 11689 11766 11771
* 11695 1
+ 55 11753
= 11773 11774
spec 11759 11341 11760
spec 11775 17 11776
subst 11697 11699 11689 11772 11777
= 11691 9504
refl 11690
law 11780
subst 11779 11333 11342 11471 11781
subst 11693 11694 11689 11778 11782
subst 11692 11690 11689 11783 11781
+ 17 9489
+ 17 9466
+ 11785 11786
+ 112 5822
+ 112 5777
+ 11788 11789
= 11790 1
+ 9489 11786
+ 17 11792
+ 5822 11789
+ 112 11794
= 11795 113
= 11794 1
+ 9489 9466
+ 17 11798
+ 5822 5777
+ 112 11800
= 11801 113
+ 5822 1
+ 1 5822
= 11803 11804
spec 15 9489 2909
spec 11805 9466 11806
refl 11799
law 11808
subst 11802 11798 11687 11807 11809
+ 5822 113
+ 112 11803
= 11811 11812
* 127 287
+ 11814 8
+ 11814 1
+ 5 11816
= 11815 11817
all 11818
spec 34 9489 2909
spec 11819 17 11820
spec 11813 9466 11821
subst 11797 11799 11688 11810 11822
refl 11793
law 11824
subst 11796 11792 11688 11823 11825
+ 11788 1
= 11827 11812
+ 127 5
+ 11829 1
+ 127 8
= 11830 11831
all 11832
spec 23 17 2909
spec 11833 9489 11834
spec 11828 11786 11835
subst 11791 11793 11689 11826 11836
+ 11785 11673
+ 11788 11676
= 11839 11827
= 11676 1
* 11473 17
* 11356 112
= 11843 1
+ 4518 9476
+ 4480 9478
= 11846 1
+ 17 9476
+ 112 9478
= 11849 113
refl 11848
law 11851
subst 11850 9476 9466 9484 11852
+ 1 9478
= 11846 11854
refl 11845
law 11856
subst 11855 4518 17 11748 11857
subst 11847 11848 11786 11853 11858
* 11356 1
+ 55 9454
= 11860 11861
spec 11759 263 11760
spec 11862 17 11863
subst 11844 11845 11786 11859 11864
= 11676 9504
refl 11673
law 11867
subst 11866 348 11473 11522 11868
subst 11841 11842 11786 11865 11869
refl 11838
law 11871
subst 11840 11673 11786 11870 11872
+ 1 11676
= 11677 11874
= 11675 1
* 11356 17
* 11427 112
= 11878 1
+ 4518 9502
+ 4480 10224
= 11881 1
+ 17 9502
+ 112 10224
= 11884 113
refl 11883
law 11886
subst 11885 9502 9489 10229 11887
= 11881 11726
refl 11880
law 11890
subst 11889 4518 17 11748 11891
subst 11882 11883 11785 11888 11892
* 11427 1
+ 55 9453
= 11894 11895
spec 11759 426 11760
spec 11896 17 11897
subst 11879 11880 11785 11893 11898
= 11675 9504
refl 11672
law 11901
subst 11900 427 11356 11464 11902
subst 11876 11877 11785 11899 11903
refl 11674
law 11905
subst 11875 11672 11785 11904 11906
subst 11686 11838 11787 11873 11907
subst 11686 11787 11689 11837 11908
subst 11686 11689 11690 11784 11909
subst 11679 11332 508 11685 11910
* 509 1
+ 11912 11669
= 11913 11677
= 1 11665
+ 426 348
= 11916 508
imp 8313 1338
imp 3116 9254
imp 11919 89
imp 11920 89
imp 8319 11921
imp 11922 89
imp 11923 89
all 11924
imp 11925 89
imp 11926 89
all 11927
imp 11928 89
imp 11929 89
all 11930
imp 11931 89
imp 11932 89
all 11933
imp 11934 89
imp 8318 11935
imp 11936 89
imp 11918 11937
imp 11938 89
+ 508 427
= 11940 287
* 70 263
= 11942 112
imp 10656 11943
imp 2007 11944
imp 9571 11945
imp 11941 11946
imp 9639 11947
+ 287 509
= 11949 273
= 3366 127
imp 10784 11951
imp 417 11952
imp 9732 11953
imp 11950 11954
imp 9706 11955
all 11956
+ 273 608
= 11958 600
imp 10920 8082
imp 1417 11960
imp 1381 11961
imp 11959 11962
imp 9780 11963
all 11964
all 11965
imp 454 1419
imp 3284 11967
imp 3116 11968
imp 8319 11969
imp 9865 11970
all 11971
all 11972
all 11973
imp 9878 1338
imp 5272 1423
imp 11976 89
imp 11977 89
imp 3538 11978
imp 11979 89
imp 11980 89
imp 9885 11981
imp 11982 89
imp 11983 89
all 11984
imp 11985 89
imp 11986 89
all 11987
imp 11988 89
imp 11989 89
all 11990
imp 11991 89
imp 11992 89
all 11993
imp 11994 89
imp 9884 11995
imp 11996 89
imp 11975 11997
imp 11998 89
imp 9609 1672
imp 378 12000
imp 9585 12001
imp 11999 12002
all 12003
all 12004
all 12005
all 12006
= 3691 426
imp 12008 89
all 12009
imp 12010 89
imp 12011 1338
= 1340 1382
imp 12013 89
all 12014
imp 12015 89
= 1345 305
imp 3737 1426
imp 12018 89
imp 12019 89
imp 12017 12020
imp 12021 89
imp 12022 89
all 12023
imp 12024 89
imp 12025 89
all 12026
imp 12027 89
imp 12028 89
all 12029
imp 12030 89
imp 12031 89
all 12032
imp 12033 89
imp 12016 12034
imp 12035 89
imp 12012 12036
imp 12037 89
= 1271 379
imp 2817 1673
imp 12039 12040
imp 12038 12041
all 12042
all 12043
all 12044
all 12045
all 12046
spec 1682 508 2909
spec 12047 426 12048
spec 12007 127 12049
spec 11974 348 12050
spec 11966 17 12051
spec 11957 5 12052
spec 11948 10522 12053
mp 11939 12054 2909
= 11940 1
subst 11681 11332 11341 11468 11466
= 11940 3254
refl 11916
law 12059
subst 12058 348 11473 11522 12060
subst 12056 11477 11341 11492 12061
subst 12056 11341 11332 12057 12062
subst 12056 11332 508 2909 12063
mp 11917 12055 12064
mp 2007 12065 2909
mp 2031 12066 2909
mp 10551 12067 11652
refl 11658
law 12069
subst 11915 11658 17 12068 12070
* 427 1
+ 11675 12072
= 12073 11677
= 1 11668
= 11332 508
imp 8344 8074
imp 8375 8086
imp 12078 89
imp 12079 89
imp 3116 12080
imp 12081 89
imp 12082 89
imp 8351 12083
imp 12084 89
imp 12085 89
all 12086
imp 12087 89
imp 12088 89
all 12089
imp 12090 89
imp 12091 89
all 12092
imp 12093 89
imp 12094 89
all 12095
imp 12096 89
imp 8349 12097
imp 12098 89
imp 12077 12099
imp 12100 89
= 275 608
imp 12102 89
all 12103
imp 12104 89
imp 12105 1338
= 3071 273
imp 12107 89
all 12108
imp 12109 89
= 10670 289
imp 10695 1423
imp 12112 89
imp 12113 89
imp 378 12114
imp 12115 89
imp 12116 89
imp 12111 12117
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
imp 12110 12131
imp 12132 89
imp 12106 12133
imp 12134 89
= 11334 287
* 10657 127
= 12137 112
imp 9817 12138
imp 10601 12139
imp 9571 12140
imp 12136 12141
imp 12135 12142
= 2771 274
imp 12144 89
all 12145
imp 12146 89
imp 12147 9577
= 275 600
imp 12149 89
all 12150
imp 12151 89
= 10797 379
imp 10857 9615
imp 12154 89
imp 12155 89
imp 2817 12156
imp 12157 89
imp 12158 89
imp 12153 12159
imp 12160 89
imp 12161 89
all 12162
imp 12163 89
imp 12164 89
all 12165
imp 12166 89
imp 12167 89
all 12168
imp 12169 89
imp 12170 89
all 12171
imp 12172 89
imp 12152 12173
imp 12174 89
imp 12148 12175
imp 12176 89
+ 608 508
= 12178 273
= 455 127
imp 9409 12180
imp 7599 12181
imp 9732 12182
imp 12179 12183
imp 12177 12184
all 12185
= 2611 1728
imp 12187 89
all 12188
imp 12189 89
imp 12190 9644
= 2771 389
imp 12192 89
all 12193
imp 12194 89
= 10932 1382
imp 10992 9682
imp 12197 89
imp 12198 89
imp 2657 12199
imp 12200 89
imp 12201 89
imp 12196 12202
imp 12203 89
imp 12204 89
all 12205
imp 12206 89
imp 12207 89
all 12208
imp 12209 89
imp 12210 89
all 12211
imp 12212 89
imp 12213 89
all 12214
imp 12215 89
imp 12195 12216
imp 12217 89
imp 12191 12218
imp 12219 89
+ 274 287
= 12221 600
imp 11559 3367
imp 8245 12223
imp 1381 12224
imp 12222 12225
imp 12220 12226
all 12227
all 12228
= 2358 390
imp 12230 89
all 12231
imp 12232 89
imp 12233 9744
= 2611 289
imp 12235 89
all 12236
imp 12237 89
= 11042 350
imp 11102 9756
imp 12240 89
imp 12241 89
imp 2405 12242
imp 12243 89
imp 12244 89
imp 12239 12245
imp 12246 89
imp 12247 89
all 12248
imp 12249 89
imp 12250 89
all 12251
imp 12252 89
imp 12253 89
all 12254
imp 12255 89
imp 12256 89
all 12257
imp 12258 89
imp 12238 12259
imp 12260 89
imp 12234 12261
imp 12262 89
imp 454 8082
imp 8375 12264
imp 3116 12265
imp 8351 12266
imp 12263 12267
all 12268
all 12269
all 12270
= 3492 1390
imp 12272 89
all 12273
imp 12274 89
imp 12275 1338
= 2358 379
imp 12277 89
all 12278
imp 12279 89
= 11152 2789
imp 3538 11215
imp 12282 89
imp 12283 89
imp 12281 12284
imp 12285 89
imp 12286 89
all 12287
imp 12288 89
imp 12289 89
all 12290
imp 12291 89
imp 12292 89
all 12293
imp 12294 89
imp 12295 89
all 12296
imp 12297 89
imp 12280 12298
imp 12299 89
imp 12276 12300
imp 12301 89
imp 10695 1672
imp 378 12303
imp 12111 12304
imp 12302 12305
all 12306
all 12307
all 12308
all 12309
spec 12047 427 12048
spec 12310 112 12311
spec 12271 263 12312
spec 12229 17 12313
spec 12186 428 12314
spec 12143 1 12315
mp 12101 12316 2909
mp 12076 12317 2909
mp 2007 12318 2909
mp 10576 12319 11622
mp 9359 12320 2909
refl 11661
law 12322
subst 12075 11661 17 12321 12323
subst 12074 17 11661 12324 11906
subst 11914 17 11658 12071 12325
subst 11671 11674 10525 11911 12326
* 1 6781
* 5 2318
* 1 12329
* 263 426
* 112 12331
* 5 12332
* 1 12333
* 5 5777
* 1 12335
* 1 6722
* 127 263
* 5 12338
* 1 12339
* 127 12331
* 5 12341
* 1 12342
* 5 5869
* 1 12344
+ 12343 12345
+ 12340 12346
+ 12337 12347
+ 12336 12348
+ 12334 12349
+ 12330 12350
+ 12328 12351
= 1 11670
+ 12334 12336
+ 12330 12354
+ 12328 12355
+ 12348 12356
* 17 12331
* 5 12358
* 426 508
* 263 12360
* 17 12361
* 5 12362
* 17 5903
* 5 12364
+ 12363 12365
+ 12359 12366
+ 9467 12367
* 5 5965
* 17 5869
* 5 12370
* 127 12360
* 17 12372
* 5 12373
* 127 508
* 17 12375
* 5 12376
+ 12374 12377
+ 12371 12378
+ 12369 12379
+ 12368 12380
= 12381 1
+ 12336 12347
+ 12334 12383
+ 12330 12384
+ 12328 12385
+ 12337 12386
+ 12377 12367
+ 12374 12388
+ 12371 12389
+ 12369 12390
+ 9467 12391
= 12392 1
+ 12337 12385
+ 12328 12394
+ 9467 12390
+ 12369 12396
+ 12369 1
= 12397 12398
= 12396 1
+ 12337 12384
+ 12330 12401
+ 9467 12389
+ 12371 12403
+ 12371 1
= 12404 12405
= 12403 1
+ 12337 12383
+ 12334 12408
+ 9467 12388
+ 12374 12410
+ 12374 1
= 12411 12412
+ 12377 1
+ 9467 12414
+ 9467 1
+ 12377 12416
= 12415 12417
* 17 5777
+ 12419 8
+ 12419 1
+ 5 12421
= 12420 12422
all 12423
spec 34 12337 2909
spec 12424 12336 12425
spec 12418 12347 12426
refl 12409
law 12428
subst 12413 12408 12349 12427 12429
+ 9467 12412
+ 12374 12416
= 12431 12432
spec 12424 12334 12425
spec 12433 12383 12434
subst 12407 12409 12350 12430 12435
refl 12402
law 12437
subst 12406 12401 12350 12436 12438
+ 9467 12405
+ 12371 12416
= 12440 12441
spec 12424 12330 12425
spec 12442 12384 12443
subst 12400 12402 12351 12439 12444
refl 12395
law 12446
subst 12399 12394 12351 12445 12447
+ 9467 12398
+ 12369 12416
= 12449 12450
spec 12424 12328 12425
spec 12451 12385 12452
subst 12393 12395 12352 12448 12453
+ 12347 12356
+ 12337 12455
+ 12367 12380
+ 9467 12457
= 12458 12416
= 12457 1
+ 12336 12346
+ 12334 12461
+ 12330 12462
+ 12328 12463
+ 12340 12464
+ 12377 12366
+ 12374 12466
+ 12371 12467
+ 12369 12468
+ 12359 12469
= 12470 1
+ 12340 12463
+ 12328 12472
+ 12359 12468
+ 12369 12474
= 12475 12398
= 12474 1
+ 12340 12462
+ 12330 12478
+ 12359 12467
+ 12371 12480
= 12481 12405
= 12480 1
+ 12340 12461
+ 12334 12484
+ 12359 12466
+ 12374 12486
= 12487 12412
+ 12359 12414
+ 12359 1
+ 12377 12490
= 12489 12491
* 112 12360
* 17 12493
+ 12494 8
+ 12494 1
+ 5 12496
= 12495 12497
all 12498
spec 34 12340 2909
spec 12499 12336 12500
spec 12492 12346 12501
refl 12485
law 12503
subst 12488 12484 12383 12502 12504
+ 12359 12412
+ 12374 12490
= 12506 12507
spec 12499 12334 12500
spec 12508 12461 12509
subst 12483 12485 12384 12505 12510
refl 12479
law 12512
subst 12482 12478 12384 12511 12513
+ 12359 12405
+ 12371 12490
= 12515 12516
spec 12499 12330 12500
spec 12517 12462 12518
subst 12477 12479 12385 12514 12519
refl 12473
law 12521
subst 12476 12472 12385 12520 12522
+ 12359 12398
+ 12369 12490
= 12524 12525
spec 12499 12328 12500
spec 12526 12463 12527
subst 12471 12473 12386 12523 12528
+ 12346 12356
+ 12340 12530
+ 12366 12380
+ 12359 12532
= 12533 12490
= 12532 1
+ 12336 12345
+ 12334 12536
+ 12330 12537
+ 12328 12538
+ 12343 12539
+ 12377 12365
+ 12374 12541
+ 12371 12542
+ 12369 12543
+ 12363 12544
= 12545 1
+ 12343 12538
+ 12328 12547
+ 12363 12543
+ 12369 12549
= 12550 12398
= 12549 1
+ 12343 12537
+ 12330 12553
+ 12363 12542
+ 12371 12555
= 12556 12405
= 12555 1
+ 12343 12536
+ 12334 12559
+ 12363 12541
+ 12374 12561
= 12562 12412
+ 12363 12414
+ 12363 1
+ 12377 12565
= 12564 12566
* 508 287
* 426 12568
* 112 12569
* 17 12570
+ 12571 8
+ 12571 1
+ 5 12573
= 12572 12574
all 12575
spec 34 12343 2909
spec 12576 12336 12577
spec 12567 12345 12578
refl 12560
law 12580
subst 12563 12559 12461 12579 12581
+ 12363 12412
+ 12374 12565
= 12583 12584
spec 12576 12334 12577
spec 12585 12536 12586
subst 12558 12560 12462 12582 12587
refl 12554
law 12589
subst 12557 12553 12462 12588 12590
+ 12363 12405
+ 12371 12565
= 12592 12593
spec 12576 12330 12577
spec 12594 12537 12595
subst 12552 12554 12463 12591 12596
refl 12548
law 12598
subst 12551 12547 12463 12597 12599
+ 12363 12398
+ 12369 12565
= 12601 12602
spec 12576 12328 12577
spec 12603 12538 12604
subst 12546 12548 12464 12600 12605
+ 12345 12356
+ 12343 12607
+ 12365 12380
+ 12363 12609
= 12610 12565
= 12609 1
+ 12345 12355
+ 12328 12613
+ 12365 12379
+ 12369 12615
= 12616 12398
= 12615 1
+ 12345 12354
+ 12330 12619
+ 12365 12378
+ 12371 12621
= 12622 12405
= 12621 1
+ 12345 12336
+ 12334 12625
+ 12365 12377
+ 12374 12627
= 12628 12412
+ 12365 1
+ 1 12365
= 12630 12631
spec 15 12345 2909
spec 12632 12336 12633
refl 12626
law 12635
subst 12629 12625 12536 12634 12636
+ 12365 12412
+ 12374 12630
= 12638 12639
* 112 5971
* 17 12641
+ 12642 8
+ 12642 1
+ 5 12644
= 12643 12645
all 12646
spec 34 12345 2909
spec 12647 12334 12648
spec 12640 12336 12649
subst 12624 12626 12537 12637 12650
refl 12620
law 12652
subst 12623 12619 12537 12651 12653
+ 12365 12405
+ 12371 12630
= 12655 12656
spec 12647 12330 12648
spec 12657 12354 12658
subst 12618 12620 12538 12654 12659
refl 12614
law 12661
subst 12617 12613 12538 12660 12662
+ 12365 12398
+ 12369 12630
= 12664 12665
spec 12647 12328 12648
spec 12666 12355 12667
subst 12612 12614 12539 12663 12668
refl 12608
law 12670
subst 12611 12607 12539 12669 12671
+ 12366 1
+ 12363 12630
= 12673 12674
+ 12571 5
+ 12676 1
= 12677 12572
all 12678
spec 23 12343 2909
spec 12679 12345 12680
spec 12675 12356 12681
subst 12535 12608 12540 12672 12682
subst 12535 12540 12464 12606 12683
refl 12531
law 12685
subst 12534 12530 12464 12684 12686
+ 12367 1
+ 12359 12673
= 12688 12689
+ 12494 5
+ 12691 1
= 12692 12495
all 12693
spec 23 12340 2909
spec 12694 12346 12695
spec 12690 12356 12696
subst 12460 12531 12465 12687 12697
subst 12460 12465 12386 12529 12698
refl 12456
law 12700
subst 12459 12455 12386 12699 12701
+ 12368 1
+ 9467 12688
= 12703 12704
+ 12419 5
+ 12706 1
= 12707 12420
all 12708
spec 23 12337 2909
spec 12709 12347 12710
spec 12705 12356 12711
subst 12382 12456 12387 12702 12712
subst 12382 12387 12352 12454 12713
+ 12348 11662
+ 12368 11669
= 12716 12703
= 11669 1
+ 12328 12336
* 11473 12719
+ 12369 12377
* 11356 12721
= 12722 1
+ 12330 12334
+ 12719 12724
+ 12371 12374
+ 12721 12726
= 12727 1
+ 12336 12724
+ 12328 12729
+ 12377 12726
+ 12369 12731
= 12732 12398
= 12731 1
+ 12336 12334
+ 12330 12735
+ 12377 12374
+ 12371 12737
= 12738 12405
+ 1 12377
= 12414 12740
spec 15 12336 2909
spec 12741 12334 12742
refl 12736
law 12744
subst 12739 12735 12354 12743 12745
+ 12377 12405
+ 12371 12414
= 12747 12748
* 263 287
* 112 12750
* 17 12751
+ 12752 8
+ 12752 1
+ 5 12754
= 12753 12755
all 12756
spec 34 12336 2909
spec 12757 12330 12758
spec 12749 12334 12759
subst 12734 12736 12355 12746 12760
refl 12730
law 12762
subst 12733 12729 12355 12761 12763
+ 12721 1
+ 12369 12414
= 12765 12766
* 17 2318
+ 12768 5
+ 12769 1
+ 12768 8
= 12770 12771
all 12772
spec 23 12328 2909
spec 12773 12336 12774
spec 12767 12724 12775
subst 12728 12730 12356 12764 12776
* 51 12719
* 263 12719
+ 12778 12779
* 51 12721
* 426 12721
+ 12781 12782
= 12783 1
+ 12719 12779
+ 12721 12782
= 12786 12765
= 12782 1
* 263 12328
* 263 12336
+ 12789 12790
* 426 12369
* 426 12377
+ 12792 12793
= 12794 1
+ 12330 12790
+ 12371 12793
= 12797 12405
= 12793 1
* 263 12335
* 1 12800
* 426 12376
* 5 12802
= 12803 59
= 12802 1
* 263 5777
* 5 12806
* 426 12375
* 17 12808
= 12809 70
= 12808 1
* 2318 426
* 5869 1
* 127 9454
= 12813 12814
* 9500 1
* 263 59
= 12816 12817
all 12818
spec 86 112 2909
spec 12819 263 12820
spec 12815 426 12821
* 263 112
* 12823 426
* 426 127
* 12825 508
= 12826 10213
spec 9482 112 9483
refl 12824
law 12829
subst 12827 12823 2318 12828 12830
= 1 12826
* 12825 1
* 127 1
* 426 12834
= 12833 12835
spec 9518 112 9519
spec 12836 426 12837
subst 12832 12824 12806 12838 12830
subst 12811 12824 12812 12831 12839
subst 12811 12812 12332 12822 12840
refl 12807
law 12842
subst 12810 12806 12332 12841 12843
* 2254 5777
spec 9492 5777 9498
* 9500 5777
* 9502 12375
* 1 12375
= 12848 12849
refl 12847
law 12851
subst 12850 9500 2254 9506 12852
= 1 12848
spec 9513 5777 9520
subst 12854 12847 12800 12855 12852
subst 12805 12847 12845 12853 12856
subst 12805 12845 12807 12846 12857
subst 12805 12807 12333 12844 12858
refl 12801
law 12860
subst 12804 12800 12333 12859 12861
* 1 263
* 12863 12335
* 5684 1
* 5 9454
= 12865 12866
spec 86 1 2909
spec 85 263 12868
spec 12867 12335 12869
* 263 1
* 12871 12335
* 10240 12376
* 1 12376
= 12873 12874
spec 9482 1 9483
refl 12872
law 12877
subst 12875 12871 12863 12876 12878
= 1 12873
* 10240 1
* 426 59
= 12881 12882
spec 9518 1 9519
spec 12883 12335 12884
subst 12880 12872 12790 12885 12878
subst 12799 12872 12864 12879 12886
subst 12799 12864 12801 12870 12887
subst 12799 12801 12334 12862 12888
refl 12796
law 12890
subst 12798 12790 12334 12889 12891
+ 1 12793
= 12794 12893
= 12792 1
* 263 6781
* 1 12896
* 426 5965
* 5 12898
= 12899 59
= 12898 1
* 5 12823
* 17 12825
= 12903 70
refl 12902
law 12905
subst 12904 12823 2318 12828 12906
* 2254 112
spec 9492 112 9498
* 9500 112
* 9502 127
* 1 127
= 12911 12912
refl 12910
law 12914
subst 12913 9500 2254 9506 12915
= 1 12911
spec 9513 112 9520
subst 12917 12910 12896 12918 12915
subst 12901 12910 12908 12916 12919
subst 12901 12908 12902 12909 12920
subst 12901 12902 12329 12907 12921
refl 12897
law 12923
subst 12900 12896 12329 12922 12924
* 12863 6781
spec 12867 6781 12869
* 12871 6781
* 10240 5965
* 1 5965
= 12929 12930
refl 12928
law 12932
subst 12931 12871 12863 12876 12933
= 1 12929
spec 12883 6781 12884
subst 12935 12928 12789 12936 12933
subst 12895 12928 12926 12934 12937
subst 12895 12926 12897 12927 12938
subst 12895 12897 12330 12925 12939
refl 12791
law 12941
subst 12894 12789 12330 12940 12942
subst 12795 12796 12724 12892 12943
* 426 12398
+ 12792 9454
= 12945 12946
* 508 8
+ 9514 9453
= 12948 12949
all 12950
spec 74 263 2909
spec 12951 12328 12952
spec 12947 12336 12953
subst 12788 12791 12724 12944 12954
refl 12785
law 12956
subst 12787 12779 12724 12955 12957
+ 1 12782
= 12783 12959
= 12781 1
* 51 12328
* 51 12336
+ 12962 12963
* 51 12369
* 51 12377
+ 12965 12966
= 12967 1
+ 12328 12963
+ 12369 12966
= 12970 12398
spec 56 12336 2909
refl 12969
law 12973
subst 12971 12963 12336 12972 12974
+ 1 12966
= 12967 12976
spec 56 12328 2909
refl 12964
law 12979
subst 12977 12962 12328 12978 12980
subst 12968 12969 12719 12975 12981
* 51 12398
+ 12965 55
= 12983 12984
* 51 8
+ 237 55
= 12986 12987
all 12988
spec 74 51 2909
spec 12989 12328 12990
spec 12985 12336 12991
subst 12961 12964 12719 12982 12992
refl 12780
law 12994
subst 12960 12778 12719 12993 12995
subst 12784 12785 12725 12958 12996
spec 11862 12719 11863
subst 12723 12780 12725 12997 12998
subst 12723 12725 12356 12777 12999
* 11473 11661
* 11356 11668
= 13002 11860
= 11668 1
* 1 5684
+ 64 13005
* 13006 112
* 5 10234
+ 9471 13008
* 13009 127
= 13010 1
* 64 112
* 13005 112
+ 13012 13013
* 9471 127
* 13008 127
+ 13015 13016
= 13017 1
+ 12328 13013
+ 12369 13016
= 13020 12398
= 13016 1
* 5684 112
* 1 13023
* 10234 127
* 5 13025
= 13026 59
= 13025 1
* 5 9478
* 508 127
* 17 13030
= 13031 70
spec 10227 112 10228
refl 13029
law 13034
subst 13032 9478 5777 13033 13035
spec 10237 112 10238
subst 13028 13029 12335 13036 13037
refl 13024
law 13039
subst 13027 13023 12335 13038 13040
* 13008 1
* 5 10235
= 13042 13043
spec 85 5684 12868
spec 13044 112 13045
subst 13022 13024 12336 13041 13046
refl 13019
law 13048
subst 13021 13013 12336 13047 13049
+ 1 13016
= 13017 13051
* 9471 1
* 5 70
= 13053 13054
spec 85 5 12868
spec 13055 112 13056
refl 13014
law 13058
subst 13052 13012 12328 13057 13059
subst 13018 13019 12719 13050 13060
* 13009 1
+ 13053 13042
= 13062 13063
+ 9473 5
* 13065 1
+ 9536 59
= 13066 13067
all 13068
spec 80 64 2909
spec 13069 13005 13070
spec 13064 112 13071
subst 13011 13014 12719 13061 13072
= 11668 12912
= 11667 1
+ 5 5684
* 13076 1
+ 17 10234
* 13078 5
= 13079 1
+ 59 12865
* 10234 5
+ 69 13082
= 13083 1
+ 64 12865
+ 9471 13082
+ 9471 1
= 13086 13087
= 13082 1
* 5 9481
* 17 2285
= 13091 1
* 64 426
spec 13055 426 13056
* 69 508
= 13095 10213
= 70 5761
spec 66 5 2909
spec 13097 1 13098
refl 3366
law 13100
subst 13096 59 64 13099 13101
= 1 13095
spec 9496 1 9497
spec 84 426 13104
subst 13103 3366 13090 13105 13101
subst 13092 3366 13093 13102 13106
subst 13092 13093 13005 13094 13107
* 17 9514
= 13109 70
spec 10227 1 10228
refl 12866
law 13112
subst 13110 9454 9481 13111 13113
spec 10237 1 10238
subst 13089 12866 13090 13114 13115
subst 13089 13090 13005 13108 13116
refl 13085
law 13118
subst 13088 12865 13005 13117 13119
+ 1 13082
= 13083 13121
refl 13081
law 13123
subst 13122 59 64 13099 13124
subst 13084 13085 13006 13120 13125
* 13078 1
+ 70 10235
= 13127 13128
* 135 1
+ 731 59
= 13130 13131
all 13132
spec 80 5 2909
spec 13133 5684 13134
spec 13129 1 13135
subst 13080 13081 13006 13126 13136
= 11667 64
= 10525 1
* 11356 5
* 11427 17
= 13141 1
+ 237 10240
+ 4518 10242
= 13144 1
+ 5 10240
+ 17 10242
= 13147 25
refl 13146
law 13149
subst 13148 10240 5684 10245 13150
+ 1 10242
= 13144 13152
spec 56 5 2909
refl 13143
law 13155
subst 13153 237 5 13154 13156
subst 13145 13146 13076 13151 13157
spec 11896 5 11897
subst 13142 13143 13076 13158 13159
= 10525 5761
refl 428
law 13162
subst 13161 427 11356 11464 13163
subst 13139 13140 13076 13160 13164
refl 11660
law 13166
subst 13138 428 13076 13165 13167
subst 13075 13077 13006 13137 13168
subst 13074 11660 13006 13169 12323
subst 13004 13007 12719 13073 13170
refl 13001
law 13172
subst 13003 11661 12719 13171 13173
* 1 11668
= 11669 13175
refl 11662
law 13177
subst 13176 348 11473 11522 13178
subst 12718 13001 12720 13174 13179
subst 12718 12720 12356 13000 13180
refl 12715
law 13182
subst 12717 11662 12356 13181 13183
+ 1 11669
= 11670 13185
= 11666 1
+ 12337 12340
* 11356 13188
+ 9467 12359
* 11427 13190
= 13191 1
+ 13188 12346
+ 13190 1
+ 9467 12490
= 13194 13195
spec 12709 12340 12710
spec 13196 12346 13197
* 51 13188
* 426 13188
+ 13199 13200
* 51 13190
* 508 13190
+ 13202 13203
= 13204 1
+ 13188 13200
+ 13190 13203
= 13207 13194
= 13203 1
+ 12345 12343
spec 12632 12343 12633
* 426 12337
* 426 12340
+ 13212 13213
* 508 9467
* 508 12359
+ 13215 13216
= 13217 1
+ 12345 13213
+ 12365 13216
= 13220 12630
= 13216 1
* 426 12339
* 1 13223
* 508 12358
* 5 13225
= 13226 59
= 13225 1
* 426 12338
* 5 13229
* 508 12331
* 17 13231
= 13232 70
= 13231 1
* 426 263
* 127 13235
* 508 426
* 263 13237
= 13238 12871
spec 10227 263 10228
refl 13236
law 13241
subst 13239 13235 12331 13240 13242
* 5869 263
* 5903 1
* 263 9453
= 13245 13246
all 12883
spec 86 127 2909
spec 13248 426 13249
spec 13247 263 13250
* 12825 263
* 508 263
* 13253 426
= 13254 9481
spec 10227 127 10228
refl 13252
law 13257
subst 13255 12825 5869 13256 13258
= 1 13254
* 13253 1
* 508 12871
= 13261 13262
spec 10257 127 10258
spec 13263 263 13264
subst 13260 13252 13229 13265 13258
subst 13234 13252 13244 13259 13266
subst 13234 13244 13236 13251 13267
subst 13234 13236 12341 13243 13268
refl 13230
law 13270
subst 13233 13229 12341 13269 13271
* 5684 12338
spec 10237 12338 10238
* 10240 12338
* 10242 12331
* 1 12331
= 13276 13277
refl 13275
law 13279
subst 13278 10240 5684 10245 13280
= 1 13276
spec 10252 12338 10259
subst 13282 13275 13223 13283 13280
subst 13228 13275 13273 13281 13284
subst 13228 13273 13230 13274 13285
subst 13228 13230 12342 13272 13286
refl 13224
law 13288
subst 13227 13223 12342 13287 13289
* 9481 12339
* 2285 1
* 5 9453
= 13292 13293
spec 85 426 12868
spec 13294 12339 13295
* 9454 12339
* 9514 12358
* 1 12358
= 13298 13299
refl 13297
law 13301
subst 13300 9454 9481 13111 13302
= 1 13298
spec 10257 1 10258
spec 9517 12339 13305
subst 13304 13297 13213 13306 13302
subst 13222 13297 13291 13303 13307
subst 13222 13291 13224 13296 13308
subst 13222 13224 12343 13290 13309
refl 13219
law 13311
subst 13221 13213 12343 13310 13312
+ 1 13216
= 13217 13314
= 13215 1
* 426 6722
* 1 13317
* 508 9466
* 5 13319
= 13320 59
= 13319 1
* 5 12825
* 17 13253
= 13324 70
refl 13323
law 13326
subst 13325 12825 5869 13256 13327
* 5684 127
spec 10237 127 10238
* 10240 127
* 10242 263
= 13332 12863
refl 13331
law 13334
subst 13333 10240 5684 10245 13335
= 1 13332
spec 10252 127 10259
subst 13337 13331 13317 13338 13335
subst 13322 13331 13329 13336 13339
subst 13322 13329 13323 13330 13340
subst 13322 13323 12344 13328 13341
refl 13318
law 13343
subst 13321 13317 12344 13342 13344
* 9481 6722
spec 13294 6722 13295
* 9454 6722
* 9514 9466
* 1 9466
= 13349 13350
refl 13348
law 13352
subst 13351 9454 9481 13111 13353
= 1 13349
spec 9517 6722 13305
subst 13355 13348 13212 13356 13353
subst 13316 13348 13346 13354 13357
subst 13316 13346 13318 13347 13358
subst 13316 13318 12345 13345 13359
refl 13214
law 13361
subst 13315 13212 12345 13360 13362
subst 13218 13219 13210 13313 13363
* 508 12416
+ 13215 9453
= 13365 13366
* 287 8
* 287 1
+ 10253 13369
= 13368 13370
all 13371
spec 74 426 2909
spec 13372 12337 13373
spec 13367 12340 13374
subst 13209 13214 13210 13364 13375
subst 13209 13210 12346 13211 13376
refl 13206
law 13378
subst 13208 13200 12346 13377 13379
+ 1 13203
= 13204 13381
= 13202 1
* 51 12337
* 51 12340
+ 13384 13385
* 51 9467
* 51 12359
+ 13387 13388
= 13389 1
+ 12337 13385
+ 9467 13388
= 13392 12416
spec 56 12340 2909
refl 13391
law 13395
subst 13393 13385 12340 13394 13396
+ 1 13388
= 13389 13398
spec 56 12337 2909
refl 13386
law 13401
subst 13399 13384 12337 13400 13402
subst 13390 13391 13188 13397 13403
* 51 12416
+ 13387 55
= 13405 13406
spec 12989 12337 12990
spec 13407 12340 13408
subst 13383 13386 13188 13404 13409
refl 13201
law 13411
subst 13382 13199 13188 13410 13412
subst 13205 13206 13193 13380 13413
spec 11896 13188 11897
subst 13192 13201 13193 13414 13415
subst 13192 13193 12348 13198 13416
* 11356 11658
* 11427 11665
= 13419 11894
= 11665 1
* 1 2254
+ 64 13422
* 13423 127
+ 9471 10209
* 13425 263
= 13426 1
* 64 127
* 13422 127
+ 13428 13429
* 10209 263
+ 9535 13431
= 13432 1
+ 12337 13429
+ 9467 13431
= 13435 12416
= 13431 1
* 2254 127
* 1 13438
* 9489 263
* 5 13440
= 13441 59
= 13440 1
* 263 127
* 5 13444
* 17 13235
= 13446 70
spec 9482 127 9483
refl 13445
law 13449
subst 13447 13444 12338 13448 13450
spec 9492 127 9498
subst 13443 13445 12339 13451 13452
refl 13439
law 13454
subst 13442 13438 12339 13453 13455
* 10209 1
* 5 9490
= 13457 13458
spec 85 2254 12868
spec 13459 127 13460
subst 13437 13439 12340 13456 13461
refl 13434
law 13463
subst 13436 13429 12340 13462 13464
+ 1 13431
= 13432 13466
spec 13055 127 13056
refl 13430
law 13469
subst 13467 13428 12337 13468 13470
subst 13433 13434 13188 13465 13471
* 13425 1
+ 13053 13457
= 13473 13474
spec 13069 13422 13070
spec 13475 127 13476
subst 13427 13430 13188 13472 13477
= 11665 12863
= 11664 1
+ 1 12863
* 5 13481
* 17 13076
= 13483 1
* 5 12863
+ 59 13485
* 17 5684
+ 69 13487
= 13488 1
+ 64 13485
+ 9471 13487
= 13491 13087
= 13487 1
* 64 263
spec 13055 263 13056
= 9458 9481
refl 455
law 13497
subst 13496 59 64 13099 13498
= 1 9458
spec 84 263 13104
subst 13500 455 13485 13501 13498
subst 13493 455 13494 13499 13502
subst 13493 13494 13422 13495 13503
refl 13490
law 13505
subst 13492 13485 13422 13504 13506
+ 1 13487
= 13488 13508
refl 13486
law 13510
subst 13509 59 64 13099 13511
subst 13489 13490 13423 13507 13512
* 112 8
+ 148 731
= 13514 13515
all 13516
spec 74 5 2909
spec 13517 1 13518
spec 72 12863 13519
subst 13484 13486 13423 13513 13520
= 11664 70
= 428 1
* 11473 1
= 13140 1
+ 55 12871
= 13143 1
+ 1 12871
= 13146 8
refl 13528
law 13530
subst 13529 12871 12863 12876 13531
+ 1 10240
= 13143 13533
spec 56 1 2909
refl 13526
law 13536
subst 13534 55 1 13535 13537
subst 13527 13528 13481 13532 13538
spec 11862 1 11863
subst 13525 13526 13481 13539 13540
= 428 64
refl 10522
law 13543
subst 13542 348 11473 11522 13544
subst 13523 13524 13481 13541 13545
refl 11657
law 13547
subst 13522 10522 13481 13546 13548
subst 13480 13482 13423 13521 13549
subst 13479 11657 13423 13550 12070
subst 13421 13424 13188 13478 13551
refl 13418
law 13553
subst 13420 11658 13188 13552 13554
* 1 11665
= 11666 13556
refl 11659
law 13558
subst 13557 427 11356 11464 13559
subst 13187 13418 13189 13555 13560
subst 13187 13189 12348 13417 13561
refl 11663
law 13563
subst 13186 11659 12348 13562 13564
subst 11671 12715 12357 13184 13565
subst 11671 12357 12352 12714 13566
subst 12353 11663 12352 13567 13564
* 5 12331
* 1 13569
+ 13570 13005
+ 13422 13571
+ 64 13572
+ 112 127
* 13573 13574
* 17 12360
* 5 13576
+ 13577 13008
+ 10209 13578
+ 9471 13579
+ 127 263
* 13580 13581
= 13582 1
+ 12328 12337
+ 13584 12385
+ 12369 9467
+ 13586 12390
= 13587 1
+ 13586 1
= 13589 12450
spec 12773 12337 12774
spec 13590 12385 13591
subst 13588 12395 12352 12448 13592
* 64 13574
* 13572 13574
+ 13594 13595
* 9471 13581
* 13579 13581
+ 13597 13598
= 13599 1
+ 13584 13595
+ 13586 13598
= 13602 13589
= 13598 1
+ 12330 12340
+ 13605 12462
+ 12371 12359
+ 13607 12467
= 13608 1
+ 13607 1
= 13610 12516
* 112 5903
* 17 13612
+ 13613 5
+ 13614 1
+ 13613 8
= 13615 13616
all 13617
spec 23 12330 2909
spec 13618 12340 13619
spec 13611 12462 13620
subst 13609 12479 12385 12514 13621
* 13422 13574
* 13571 13574
+ 13623 13624
* 10209 13581
* 13578 13581
+ 13626 13627
= 13628 1
+ 13605 13624
+ 13607 13627
= 13631 13610
= 13627 1
+ 12334 12343
+ 13634 12536
+ 12374 12363
+ 13636 12541
= 13637 1
+ 13636 1
= 13639 12584
* 263 12568
* 112 13641
* 17 13642
+ 13643 5
+ 13644 1
+ 13643 8
= 13645 13646
all 13647
spec 23 12334 2909
spec 13648 12343 13649
spec 13640 12536 13650
subst 13638 12560 12462 12582 13651
* 13570 13574
* 13005 13574
+ 13653 13654
* 13577 13581
* 13008 13581
+ 13656 13657
= 13658 1
+ 13634 13654
+ 13636 13657
= 13661 13639
= 13657 1
* 13005 127
+ 13013 13664
* 13008 263
+ 13016 13666
= 13667 1
+ 12336 13664
+ 12377 13666
= 13670 12414
= 13666 1
* 1 13329
* 10234 263
* 5 13674
= 13675 59
= 13674 1
subst 13677 13323 12344 13328 13330
refl 13673
law 13679
subst 13676 13329 12344 13678 13680
spec 13044 127 13045
subst 13672 13673 12345 13681 13682
refl 13669
law 13684
subst 13671 13664 12345 13683 13685
+ 1 13666
= 13667 13687
refl 13665
law 13689
subst 13688 13013 12336 13047 13690
subst 13668 13669 12536 13686 13691
* 13008 128
+ 13016 13042
= 13693 13694
* 112 287
* 17 13696
* 13697 8
* 13697 5
* 13697 1
+ 13699 13700
= 13698 13701
all 13702
spec 74 13005 2909
spec 13703 112 13704
spec 13695 127 13705
subst 13663 13665 12536 13692 13706
refl 13660
law 13708
subst 13662 13654 12536 13707 13709
+ 1 13657
= 13658 13711
= 13656 1
* 13570 112
* 13570 127
+ 13714 13715
* 13577 127
* 13577 263
+ 13717 13718
= 13719 1
+ 12334 13715
+ 12374 13718
= 13722 12412
= 13718 1
* 13569 127
* 1 13725
* 13576 263
* 5 13727
= 13728 59
= 13727 1
* 12331 127
* 5 13731
* 12360 263
* 17 13733
= 13734 70
= 13733 1
* 263 5869
* 426 5903
= 13738 1
* 12338 426
* 12331 1
* 263 9454
= 13741 13742
spec 13248 263 13249
spec 13743 426 13744
* 13444 426
* 13235 508
= 13747 10213
refl 13746
law 13749
subst 13748 13444 12338 13448 13750
= 1 13747
* 13235 1
* 426 12871
= 13753 13754
spec 9518 127 9519
spec 13755 426 13756
subst 13752 13746 13737 13757 13750
subst 13739 13746 13740 13751 13758
subst 13739 13740 12341 13745 13759
* 263 12825
* 426 13253
= 13762 9454
refl 13761
law 13764
subst 13763 12825 5869 13256 13765
* 12360 1
* 426 9453
= 13767 13768
spec 9518 426 9519
spec 13769 127 13770
subst 13736 13761 13737 13766 13771
subst 13736 13737 12341 13760 13772
refl 13732
law 13774
subst 13735 13731 12341 13773 13775
* 13576 1
* 17 13767
= 13777 13778
spec 9496 12331 9497
spec 13779 127 13780
subst 13730 13732 12342 13776 13781
refl 13726
law 13783
subst 13729 13725 12342 13782 13784
* 13577 1
* 5 13777
= 13786 13787
spec 85 13569 12868
spec 13788 127 13789
subst 13724 13726 12343 13785 13790
refl 13721
law 13792
subst 13723 13715 12343 13791 13793
+ 1 13718
= 13719 13795
= 13717 1
* 13569 112
* 1 13798
* 13576 127
* 5 13800
= 13801 59
= 13800 1
* 12331 112
* 5 13804
* 12360 127
* 17 13806
= 13807 70
= 13806 1
* 263 9478
* 426 13030
= 13811 9454
refl 13810
law 13813
subst 13812 9478 5777 13033 13814
spec 13769 112 13770
subst 13809 13810 12806 13815 13816
subst 13809 12806 12332 12841 13817
refl 13805
law 13819
subst 13808 13804 12332 13818 13820
spec 13779 112 13780
subst 13803 13805 12333 13821 13822
refl 13799
law 13824
subst 13802 13798 12333 13823 13825
spec 13788 112 13789
subst 13797 13799 12334 13826 13827
refl 13716
law 13829
subst 13796 13714 12334 13828 13830
subst 13720 13721 13634 13794 13831
* 13577 128
+ 13717 13786
= 13833 13834
* 112 12568
* 17 13836
* 13837 8
* 13837 5
* 13837 1
+ 13839 13840
= 13838 13841
all 13842
spec 74 13570 2909
spec 13843 112 13844
spec 13835 127 13845
subst 13713 13716 13634 13832 13846
refl 13655
law 13848
subst 13712 13653 13634 13847 13849
subst 13659 13660 13635 13710 13850
* 13578 1
+ 13786 13042
= 13852 13853
+ 13837 5
* 13855 1
+ 13840 59
= 13856 13857
all 13858
spec 80 13570 2909
spec 13859 13005 13860
spec 13854 13574 13861
subst 13633 13655 13635 13851 13862
subst 13633 13635 12462 13652 13863
refl 13630
law 13865
subst 13632 13624 12462 13864 13866
+ 1 13627
= 13628 13868
= 13626 1
* 13422 112
+ 13871 13429
* 10209 127
+ 13873 13431
= 13874 1
+ 12330 13429
+ 12371 13431
= 13877 12405
refl 13876
law 13879
subst 13878 13429 12340 13462 13880
= 13874 13466
= 13873 1
* 1 12908
* 9489 127
* 5 13885
= 13886 59
= 13885 1
subst 13888 12902 12329 12907 12909
refl 13884
law 13890
subst 13887 12908 12329 13889 13891
spec 13459 112 13460
subst 13883 13884 12330 13892 13893
refl 13872
law 13895
subst 13882 13871 12330 13894 13896
subst 13875 13876 13605 13881 13897
* 10209 128
+ 13873 13457
= 13899 13900
* 17 5822
* 13902 8
* 13902 5
* 13902 1
+ 13904 13905
= 13903 13906
all 13907
spec 74 13422 2909
spec 13908 112 13909
spec 13901 127 13910
subst 13870 13872 13605 13898 13911
refl 13625
law 13913
subst 13869 13623 13605 13912 13914
subst 13629 13630 13606 13867 13915
* 13579 1
+ 13457 13852
= 13917 13918
+ 13902 5
* 13920 1
+ 13905 59
= 13921 13922
all 13923
spec 80 13422 2909
spec 13924 13571 13925
spec 13919 13574 13926
subst 13604 13625 13606 13916 13927
subst 13604 13606 12385 13622 13928
refl 13601
law 13930
subst 13603 13595 12385 13929 13931
+ 1 13598
= 13599 13933
= 13597 1
+ 13012 13428
+ 13015 9535
= 13937 1
+ 12328 13428
+ 12369 9535
= 13940 12398
refl 13939
law 13942
subst 13941 13428 12337 13468 13943
+ 1 9535
= 13937 13945
refl 13936
law 13947
subst 13946 13012 12328 13057 13948
subst 13938 13939 13584 13944 13949
* 9471 128
+ 13015 13053
= 13951 13952
* 9473 8
* 9473 5
+ 13955 9536
= 13954 13956
all 13957
spec 74 64 2909
spec 13958 112 13959
spec 13953 127 13960
subst 13935 13936 13584 13950 13961
refl 13596
law 13963
subst 13934 13594 13584 13962 13964
subst 13600 13601 13585 13932 13965
* 13580 1
+ 13053 13917
= 13967 13968
spec 13069 13572 13070
spec 13969 13574 13970
subst 13583 13596 13585 13966 13971
subst 13583 13585 12352 13593 13972
* 13573 598
* 13580 1897
= 13975 13967
+ 1 263
= 282 13977
spec 15 127 2909
spec 13978 112 13979
refl 13974
law 13981
subst 13976 598 13574 13980 13982
* 1 1897
= 11655 13984
= 11654 1
* 13076 13481
* 13078 13076
= 13988 1
+ 13423 13571
+ 13425 1
+ 10209 1
+ 9471 13992
= 13991 13993
+ 13065 1
+ 9473 8
= 13995 13996
all 13997
spec 23 64 2909
spec 13998 13422 13999
spec 13994 13571 14000
* 5684 13481
+ 13482 14002
* 10234 13076
+ 13483 14004
= 14005 1
+ 13423 14002
+ 13425 14004
= 14008 13991
= 14004 1
+ 13005 13570
+ 13008 1
+ 1 13008
= 14012 14013
spec 15 13005 2909
spec 14014 13570 14015
* 5684 12863
+ 12865 14017
* 10234 5684
+ 13082 14019
= 14020 1
+ 13005 14017
+ 13008 14019
= 14023 14012
= 14019 1
* 5 13277
* 5 12360
* 17 14027
= 14028 1
* 64 12331
spec 13055 12331 13056
* 59 12331
* 69 12360
* 1 12360
= 14033 14034
refl 14032
law 14036
subst 14035 59 64 13099 14037
= 1 14033
spec 84 12331 13104
subst 14039 14032 14026 14040 14037
subst 14029 14032 14030 14038 14041
subst 14029 14030 13570 14031 14042
* 426 12863
* 5 14044
* 508 5684
* 17 14046
= 14047 70
= 14046 1
* 1 13235
* 5 13237
= 14051 59
refl 14050
law 14053
subst 14052 13235 12331 13240 14054
* 9481 263
spec 13294 263 13295
* 9454 263
* 9514 426
= 14059 9481
refl 14058
law 14061
subst 14060 9454 9481 13111 14062
= 1 14059
spec 9517 263 13305
subst 14064 14058 14044 14065 14062
subst 14049 14058 14056 14063 14066
subst 14049 14056 14050 14057 14067
subst 14049 14050 13277 14055 14068
refl 14045
law 14070
subst 14048 14044 13277 14069 14071
spec 10237 12863 10238
subst 14025 14045 14026 14072 14073
subst 14025 14026 13570 14043 14074
refl 14022
law 14076
subst 14024 14017 13570 14075 14077
+ 1 14019
= 14020 14079
refl 14018
law 14081
subst 14080 12865 13005 13117 14082
subst 14021 14022 14011 14078 14083
* 10234 8
+ 13082 10235
= 14085 14086
* 13696 8
* 13696 5
* 13696 1
+ 14089 14090
= 14088 14091
all 14092
spec 74 5684 2909
spec 14093 1 14094
spec 14087 12863 14095
subst 14010 14018 14011 14084 14096
subst 14010 14011 13571 14016 14097
refl 14007
law 14099
subst 14009 14002 13571 14098 14100
+ 1 14004
= 14005 14102
refl 14003
law 14104
subst 14103 13482 13423 13521 14105
subst 14006 14007 13990 14101 14106
spec 13129 13481 13135
subst 13989 14003 13990 14107 14108
subst 13989 13990 13573 14001 14109
* 13076 10522
* 13078 428
= 14112 13127
refl 14111
law 14114
subst 14113 10522 13481 13546 14115
* 1 428
= 11654 14117
refl 10523
law 14119
subst 14118 428 13076 13165 14120
subst 13986 14111 13987 14116 14121
subst 13986 13987 13573 14110 14122
refl 10524
law 14124
subst 13985 10523 13573 14123 14125
subst 11656 13974 13575 13983 14126
subst 11656 13575 12352 13973 14127
subst 11656 12352 11663 13568 14128
subst 11656 11663 10525 12327 14129
mp 10526 11653 14130
mp 10521 2909 14131
intro 14132
gen 14133
mp 9361 9362 14134
intro 14135
dne 14136
mp 10490 2909 14137
intro 14138
gen 14139
mp 9361 9362 14140
intro 14141
dne 14142
mp 10458 2909 14143
intro 14144
gen 14145
mp 9361 9362 14146
intro 14147
dne 14148
intro 14149
intro 14150
intro 14151
gen 14152
gen 14153
gen 14154
gen 14155
gen 14156
mp 1935 10433 14157
intro 14158
mp 1444 2909 2909
intro 14160
intro 14161
mp 1446 2909 14162
intro 14163
dne 14164
spec 1342 112 2909
mp 1272 14166 2909
intro 14167
mp 1344 14165 14168
= 9463 112
= 9464 127
* 127 112
* 14172 508
= 14173 263
* 13444 287
= 14175 426
* 13235 273
= 14177 1
= 275 1356
imp 14179 89
all 14180
imp 14181 89
+ 1361 273
= 17 14183
imp 14184 89
all 14185
imp 14186 89
imp 14187 89
imp 14182 14188
imp 14189 89
imp 14190 89
imp 1353 14191
imp 14192 89
imp 14193 89
imp 304 14194
imp 14195 89
imp 14196 89
all 14197
imp 14198 89
imp 14199 89
all 14200
imp 14201 89
= 2771 3091
imp 14203 89
all 14204
imp 14205 89
+ 3096 600
= 17 14207
imp 14208 89
all 14209
imp 14210 89
imp 14211 89
imp 14206 14212
imp 14213 89
imp 14214 89
imp 3088 14215
imp 14216 89
imp 14217 89
imp 304 14218
imp 14219 89
imp 14220 89
all 14221
imp 14222 89
imp 14223 89
all 14224
imp 14225 89
imp 3088 5312
imp 14227 89
imp 14228 89
imp 304 14229
imp 14230 89
imp 14231 89
all 14232
imp 14233 89
imp 14234 89
all 14235
imp 14236 89
imp 14237 6493
imp 14226 14238
= 425 353
imp 14240 89
all 14241
imp 14242 89
+ 358 112
= 17 14244
imp 14245 89
all 14246
imp 14247 89
imp 14248 89
imp 14243 14249
imp 14250 89
imp 14251 89
imp 347 14252
imp 14253 89
imp 14254 89
imp 304 14255
imp 14256 89
imp 14257 89
all 14258
imp 14259 89
imp 14260 89
all 14261
imp 14262 89
imp 14263 104
imp 9676 14264
all 14265
spec 1670 600 2909
spec 14266 426 14267
spec 14239 17 14268
mp 14202 14269 2909
mp 1381 14270 2909
refl 426
law 14272
subst 4542 426 17 14271 14273
* 12863 273
= 14275 112
= 1 426
= 3071 1392
imp 14278 89
all 14279
imp 14280 89
+ 1397 287
= 17 14282
imp 14283 89
all 14284
imp 14285 89
imp 14286 89
imp 14281 14287
imp 14288 89
imp 14289 89
imp 1389 14290
imp 14291 89
imp 14292 89
imp 304 14293
imp 14294 89
imp 14295 89
all 14296
imp 14297 89
imp 14298 89
all 14299
imp 14300 89
imp 1353 5172
imp 14302 89
imp 14303 89
imp 304 14304
imp 14305 89
imp 14306 89
all 14307
imp 14308 89
imp 14309 89
all 14310
imp 14311 89
= 426 1
imp 14312 14313
imp 14202 14314
imp 14237 104
imp 9609 14316
all 14317
spec 1670 273 2909
spec 14318 263 14319
spec 14315 5 14320
mp 14301 14321 2909
mp 1417 14322 2909
refl 263
law 14324
subst 14277 263 5 14323 14325
* 70 273
= 14327 112
= 1 263
= 1333 1730
imp 14330 89
all 14331
imp 14332 89
+ 1735 508
= 17 14334
imp 14335 89
all 14336
imp 14337 89
imp 14338 89
imp 14333 14339
imp 14340 89
imp 14341 89
imp 1727 14342
imp 14343 89
imp 14344 89
imp 304 14345
imp 14346 89
imp 14347 89
all 14348
imp 14349 89
imp 14350 89
all 14351
imp 14352 89
= 3071 392
imp 14354 89
all 14355
imp 14356 89
+ 397 287
= 17 14358
imp 14359 89
all 14360
imp 14361 89
imp 14362 89
imp 14357 14363
imp 14364 89
imp 14365 89
imp 386 14366
imp 14367 89
imp 14368 89
imp 304 14369
imp 14370 89
imp 14371 89
all 14372
imp 14373 89
imp 14374 89
all 14375
imp 14376 89
= 263 1
imp 11559 14378
imp 14377 14379
imp 1389 5451
imp 14381 89
imp 14382 89
imp 304 14383
imp 14384 89
imp 14385 89
all 14386
imp 14387 89
imp 14388 89
all 14389
imp 14390 89
imp 14391 104
imp 1417 14392
all 14393
spec 1670 508 2909
spec 14394 127 14395
spec 14380 1 14396
mp 14353 14397 2909
imp 972 344
all 14399
all 14400
* 256 5
s 14402
= 388 14403
imp 14404 89
all 14405
imp 14406 89
* 1 14403
+ 14408 127
= 17 14409
imp 14410 89
all 14411
imp 14412 89
imp 14413 89
imp 14407 14414
imp 14415 89
imp 14416 89
imp 14401 14417
imp 14418 89
imp 14419 89
imp 304 14420
imp 14421 89
imp 14422 89
all 14423
imp 14424 89
imp 14425 89
all 14426
imp 14427 89
+ 273 508
= 1345 14429
+ 1 127
+ 1 287
= 14431 14432
= 127 287
imp 14433 14434
= 13977 13
= 263 5
imp 14436 14437
all 14438
spec 46 112 2909
spec 14439 508 14440
spec 14435 273 14441
+ 600 127
= 14443 1
+ 600 287
= 1 14445
refl 14429
law 14447
subst 14446 14429 600 2909 14448
subst 14444 600 14429 14449 2909
mp 14430 14442 14450
subst 14428 112 508 14451 2909
mp 9409 14398 14452
refl 127
law 14454
subst 14329 127 1 14453 14455
subst 14328 1 127 14456 2909
subst 14276 5 263 14326 14457
subst 14178 17 426 14274 14458
intro 14459
mp 1419 2909 2909
intro 14461
intro 14462
mp 1421 2909 14463
intro 14464
dne 14465
mp 1419 14460 14466
intro 14467
mp 454 2909 2909
intro 14469
intro 14470
mp 1421 2909 14471
intro 14472
dne 14473
mp 454 14468 14474
intro 14475
mp 1422 2909 2909
intro 14477
intro 14478
mp 1424 2909 14479
intro 14480
dne 14481
mp 1422 14476 14482
intro 14483
mp 1417 2909 2909
intro 14485
intro 14486
mp 1424 2909 14487
intro 14488
dne 14489
mp 1417 14484 14490
intro 14491
mp 1425 2909 2909
intro 14493
intro 14494
mp 1427 2909 14495
intro 14496
dne 14497
mp 1425 14492 14498
intro 14499
mp 1381 2909 2909
intro 14501
intro 14502
mp 1427 2909 14503
intro 14504
dne 14505
mp 1381 14500 14506
intro 14507
mp 1428 2909 2909
intro 14509
intro 14510
mp 1430 2909 14511
intro 14512
dne 14513
mp 1428 14508 14514
intro 14515
mp 1346 2909 2909
intro 14517
intro 14518
mp 1430 2909 14519
intro 14520
dne 14521
mp 1346 14516 14522
intro 14523
mp 1431 14524 2909
mp 14176 2909 14525
intro 14526
gen 14527
mp 1433 2909 14528
intro 14529
dne 14530
mp 14174 2909 14531
intro 14532
gen 14533
mp 1436 2909 14534
intro 14535
dne 14536
mp 14171 2909 14537
intro 14538
gen 14539
mp 1439 2909 14540
intro 14541
dne 14542
mp 14170 2909 14543
intro 14544
gen 14545
mp 1442 14169 14546
intro 14547
dne 14548
intro 14549
intro 14550
intro 14551
intro 14552
intro 14553
gen 14554
gen 14555
gen 14556
gen 14557
gen 14558
gen 14559
gen 14560
mp 1683 14159 14561
intro 14562
= 388 2568
imp 14564 89
all 14565
imp 14566 89
+ 2573 127
= 17 14568
imp 14569 89
all 14570
imp 14571 89
imp 14572 89
imp 14567 14573
imp 14574 89
imp 14575 89
imp 10356 14576
imp 14577 89
imp 14578 89
imp 304 14579
imp 14580 89
imp 14581 89
all 14582
imp 14583 89
imp 14584 89
all 14585
imp 14586 89
imp 10367 104
imp 14587 14588
all 14589
all 14590
imp 1670 14591
all 14592
imp 1570 104
imp 1511 14594
all 14595
all 14596
ind 1670
spec 1572 5 2909
mp 1511 14599 2909
subst 6382 51 1 10348 14600
intro 14601
intro 14602
gen 14603
gen 14604
mp 14597 14598 14605
= 17 780
imp 14607 89
imp 454 14608
imp 14609 89
imp 14610 89
all 14611
imp 5899 344
all 14613
all 14614
imp 3487 89
imp 14615 14616
imp 14617 89
imp 14618 89
imp 304 14619
imp 14620 89
imp 14621 89
all 14622
imp 14623 89
imp 14624 89
all 14625
imp 14626 89
= 5 1027
imp 14628 89
imp 9425 14629
imp 14630 89
imp 14631 89
all 14632
imp 14633 89
imp 14627 14634
spec 1641 17 2909
spec 14635 5 14636
mp 14587 14637 2909
= 17 1027
imp 14639 89
imp 9425 14640
imp 14641 89
imp 14642 89
all 14643
= 388 3474
imp 14645 89
all 14646
imp 14647 89
+ 3479 127
= 17 14649
imp 14650 89
all 14651
imp 14652 89
imp 14653 89
imp 14648 14654
imp 14655 89
imp 14656 89
imp 14615 14657
imp 14658 89
imp 14659 89
imp 304 14660
imp 14661 89
imp 14662 89
all 14663
imp 14664 89
imp 14665 89
all 14666
imp 14667 89
imp 4223 344
all 14669
all 14670
imp 5952 89
imp 14671 14672
imp 14673 89
imp 14674 89
imp 304 14675
imp 14676 89
imp 14677 89
all 14678
imp 14679 89
imp 14680 89
all 14681
imp 14682 89
= 5 10522
imp 14684 89
imp 9359 14685
imp 14686 89
imp 14687 89
all 14688
imp 14689 89
imp 14683 14690
spec 1641 112 2909
spec 14691 5 14692
mp 14668 14693 2909
= 11673 1
mp 14639 2909 2909
intro 14696
intro 14697
mp 14641 2909 14698
intro 14699
dne 14700
subst 7989 17 1027 14701 7991
= 11673 10522
imp 9359 6382
imp 635 14704
imp 9817 104
imp 2031 14706
all 14707
spec 14708 5 2909
spec 14705 1 14709
= 112 1024
imp 14711 89
imp 662 14712
mp 662 2909 2909
intro 14714
intro 14715
mp 14713 2909 14716
intro 14717
dne 14718
mp 662 14710 14719
mp 9425 2909 2909
intro 14721
intro 14722
mp 14641 2909 14723
intro 14724
dne 14725
mp 9425 14720 14726
refl 1024
law 14728
subst 14703 5 1 14727 14729
subst 14695 1027 17 14702 14730
mp 14711 2909 2909
intro 14732
intro 14733
mp 14713 2909 14734
intro 14735
dne 14736
subst 9462 1024 17 14731 14737
mp 7965 2909 14738
intro 14739
gen 14740
mp 14644 14694 14741
intro 14742
dne 14743
mp 37 2909 14744
intro 14745
gen 14746
mp 14612 14638 14747
intro 14748
dne 14749
intro 14750
intro 14751
gen 14752
gen 14753
intro 14754
gen 14755
mp 14593 14606 14756
mp 1671 14563 14757
intro 14758
imp 14612 89
= 112 1027
imp 14761 89
imp 9425 14762
imp 14763 89
imp 14764 89
all 14765
imp 14766 89
s 11673
= 7 14768
imp 14769 89
all 14770
imp 14771 89
* 1 14768
+ 14773 5
= 112 14774
imp 14775 89
all 14776
imp 14777 89
imp 14778 89
imp 14772 14779
imp 14780 89
imp 14781 89
all 14782
imp 6041 89
all 14784
imp 14785 89
all 14786
spec 812 5 2909
spec 14787 1 14788
spec 810 112 14789
= 127 10522
imp 14791 89
imp 9359 14792
imp 14793 89
imp 14794 89
all 14795
imp 14796 89
spec 14795 1 2909
= 127 297
imp 14799 89
all 14800
imp 14801 89
imp 14802 89
imp 296 14803
imp 14804 89
= 426 317
imp 14806 89
all 14807
imp 14808 89
imp 14809 89
imp 315 14810
imp 14811 89
= 426 336
imp 14813 89
all 14814
imp 14815 89
imp 14816 89
imp 334 14817
imp 14818 89
imp 14812 14819
imp 421 14820
all 14821
all 14822
= 169 429
imp 14824 89
all 14825
imp 14826 89
+ 434 17
= 127 14828
imp 14829 89
all 14830
imp 14831 89
imp 14832 89
imp 14827 14833
imp 14834 89
imp 14835 89
imp 14823 14836
imp 14837 89
imp 14838 89
imp 14805 14839
imp 14840 89
imp 14841 89
all 14842
imp 14843 89
spec 9423 17 2909
= 292 4519
imp 14846 89
all 14847
imp 14848 89
+ 4524 51
= 112 14850
imp 14851 89
all 14852
imp 14853 89
imp 14854 89
imp 14849 14855
imp 14856 89
* 328 127
s 14858
= 327 14859
imp 14860 89
all 14861
imp 14862 89
* 1 14859
+ 14864 325
= 263 14865
imp 14866 89
all 14867
imp 14868 89
imp 14869 89
imp 14863 14870
imp 14871 89
imp 1200 14872
imp 1601 14873
all 14874
all 14875
imp 14876 14782
imp 14877 89
imp 14878 89
imp 14857 14879
imp 14880 89
spec 14842 5 2909
mp 14857 2909 2909
= 7 860
imp 14884 89
all 14885
imp 14886 89
+ 5042 5
= 426 14888
imp 14889 89
all 14890
imp 14891 89
imp 14892 89
imp 14887 14893
imp 14894 89
+ 14403 1
= 14896 5052
imp 14897 89
all 14898
imp 14899 89
+ 5057 14402
= 426 14901
imp 14902 89
all 14903
imp 14904 89
imp 14905 89
imp 14900 14906
imp 14907 89
imp 14895 14908
imp 7768 14909
* 328 426
s 14911
= 327 14912
imp 14913 89
all 14914
imp 14915 89
* 1 14912
+ 14917 325
= 508 14918
imp 14919 89
all 14920
imp 14921 89
imp 14922 89
imp 14916 14923
imp 14924 89
imp 987 14925
imp 4223 14926
all 14927
spec 14928 5 2909
spec 14910 1 14929
= 3254 509
imp 14931 89
all 14932
imp 14933 89
= 9579 5
imp 14935 89
all 14936
imp 14937 89
imp 14938 6155
imp 7736 14939
spec 6902 426 6903
spec 14940 427 14941
mp 1601 14942 2909
spec 102 426 2909
mp 14934 14943 14944
mp 5726 14930 14945
mp 1200 14946 2909
intro 14947
intro 14948
gen 14949
gen 14950
mp 14876 2909 14951
mp 14781 14952 2909
intro 14953
mp 14878 14883 14954
intro 14955
mp 14881 14882 14956
intro 14957
mp 14844 14845 14958
intro 14959
mp 9425 2909 14960
+ 1606 1
* 1854 17
s 14963
= 14962 14964
imp 14965 89
all 14966
imp 14967 89
* 1 14964
+ 14969 1605
= 112 14970
imp 14971 89
all 14972
imp 14973 89
imp 14974 89
imp 14968 14975
imp 14976 89
= 388 14964
imp 14978 89
all 14979
imp 14980 89
+ 14969 127
= 112 14982
imp 14983 89
all 14984
imp 14985 89
imp 14986 89
imp 14981 14987
imp 14988 89
* 3472 112
s 14990
= 349 14991
imp 14992 89
all 14993
imp 14994 89
* 1 14991
+ 14996 263
= 127 14997
imp 14998 89
all 14999
imp 15000 89
imp 15001 89
imp 14995 15002
imp 15003 89
= 7 14991
imp 15005 89
all 15006
imp 15007 89
+ 14996 5
= 127 15009
imp 15010 89
all 15011
imp 15012 89
imp 15013 89
imp 15008 15014
imp 15015 89
imp 15016 9462
imp 15004 15017
* 3825 127
s 15019
= 169 15020
imp 15021 89
all 15022
imp 15023 89
* 1 15020
+ 15025 17
= 263 15026
imp 15027 89
all 15028
imp 15029 89
imp 15030 89
imp 15024 15031
imp 15032 89
= 7 15020
imp 15034 89
all 15035
imp 15036 89
+ 15025 5
= 263 15038
imp 15039 89
all 15040
imp 15041 89
imp 15042 89
imp 15037 15043
imp 15044 89
imp 15045 104
imp 15033 15046
all 15047
imp 14895 104
imp 5050 15049
all 15050
all 15051
= 508 265
imp 15053 89
all 15054
imp 15055 89
imp 15056 89
imp 262 15057
imp 15058 89
= 508 1073
imp 15060 89
all 15061
imp 15062 89
imp 15063 89
imp 1072 15064
imp 15065 89
imp 15066 104
imp 15059 15067
all 15068
all 15069
all 15070
spec 1086 17 2909
spec 15071 5 15072
spec 15052 387 15073
spec 15048 112 15074
spec 15018 1027 15075
mp 14989 15076 2909
= 349 348
imp 15078 89
all 15079
imp 15080 89
= 3010 427
imp 15082 89
all 15083
imp 15084 89
s 11676
= 7 15086
imp 15087 89
all 15088
imp 15089 89
* 1 15086
+ 15091 5
= 127 15092
imp 15093 89
all 15094
imp 15095 89
imp 15096 89
imp 15090 15097
imp 15098 89
+ 429 1
= 15100 14991
imp 15101 89
all 15102
imp 15103 89
+ 14996 428
= 127 15105
imp 15106 89
all 15107
imp 15108 89
imp 15109 89
imp 15104 15110
imp 15111 89
imp 15099 15112
imp 15085 15113
imp 5726 14873
all 15115
spec 15116 127 2909
spec 15114 1 15117
spec 92 387 2909
mp 15081 15118 15119
mp 14781 15120 2909
mp 14977 15077 15121
mp 14761 14961 15122
intro 15123
mp 14764 14798 15124
intro 15125
mp 14797 2909 15126
intro 15127
gen 15128
mp 14783 14790 15129
intro 15130
dne 15131
intro 15132
mp 1585 2909 2909
intro 15134
intro 15135
mp 1587 2909 15136
intro 15137
dne 15138
mp 1585 15133 15139
intro 15140
mp 1232 2909 2909
intro 15142
intro 15143
mp 1587 2909 15144
intro 15145
dne 15146
mp 1232 15141 15147
intro 15148
mp 1588 2909 2909
intro 15150
intro 15151
mp 1590 2909 15152
intro 15153
dne 15154
mp 1588 15149 15155
intro 15156
mp 1590 2909 6683
intro 15158
dne 15159
mp 304 15157 15160
intro 15161
mp 1591 15162 2909
mp 14767 2909 15163
intro 15164
gen 15165
mp 1593 2909 15166
intro 15167
dne 15168
mp 14760 2909 15169
intro 15170
gen 15171
mp 1596 2909 15172
intro 15173
dne 15174
intro 15175
gen 15176
gen 15177
mp 1642 14759 15178
intro 15179
= 5 51
= 17 51
= 388 4519
imp 15183 89
all 15184
imp 15185 89
+ 4524 127
= 112 15187
imp 15188 89
all 15189
imp 15190 89
imp 15191 89
imp 15186 15192
imp 15193 89
imp 4532 7969
imp 15194 15195
= 169 4481
imp 15197 89
all 15198
imp 15199 89
+ 4486 17
= 127 15201
imp 15202 89
all 15203
imp 15204 89
imp 15205 89
imp 15200 15206
imp 15207 89
= 7 4481
imp 15209 89
all 15210
imp 15211 89
+ 4486 5
= 127 15213
imp 15214 89
all 15215
imp 15216 89
imp 15217 89
imp 15212 15218
imp 15219 89
imp 15220 104
imp 15208 15221
all 15222
= 426 1073
imp 15224 89
all 15225
imp 15226 89
imp 15227 89
imp 1072 15228
imp 15229 89
imp 15230 104
imp 4447 15231
all 15232
all 15233
all 15234
spec 1086 5 2909
spec 15235 1 15236
spec 1084 0 15237
spec 15223 17 15238
spec 15196 51 15239
mp 1558 15240 2909
mp 304 15241 2909
intro 15242
mp 1558 2909 2909
intro 15244
intro 15245
mp 1560 2909 15246
intro 15247
dne 15248
mp 1558 15243 15249
intro 15250
mp 702 2909 2909
intro 15252
intro 15253
mp 1560 2909 15254
intro 15255
dne 15256
mp 702 15251 15257
intro 15258
mp 1561 2909 2909
intro 15260
intro 15261
mp 1563 2909 15262
intro 15263
dne 15264
mp 1561 15259 15265
intro 15266
mp 1563 2909 6683
intro 15268
dne 15269
mp 304 15267 15270
intro 15271
mp 1564 15272 2909
mp 15182 2909 15273
intro 15274
gen 15275
mp 1566 2909 15276
intro 15277
dne 15278
mp 15181 2909 15279
intro 15280
gen 15281
mp 1569 2909 15282
intro 15283
dne 15284
intro 15285
gen 15286
mp 1573 15180 15287
intro 15288
imp 204 89
spec 1018 1 2909
spec 1017 5 15291
mp 15290 15292 2909
mp 186 2909 15293
intro 15294
dne 15295
intro 15296
gen 15297
gen 15298
mp 1546 15289 15299
intro 15300
imp 699 1460
= 1462 263
imp 635 1520
imp 15304 89
imp 15305 89
imp 15303 15306
imp 15307 89
imp 15308 89
all 15309
imp 15310 89
imp 15311 89
all 15312
imp 15313 89
imp 15314 89
all 15315
imp 15316 89
imp 15317 89
all 15318
imp 15319 89
imp 6889 15320
imp 15321 89
imp 15302 15322
imp 15323 89
* 55 51
= 15325 1
+ 0 5
= 15327 5
+ 0 17
= 15329 17
= 15325 5
imp 6893 1460
= 2 112
imp 15333 89
all 15334
imp 15335 89
= 1462 426
imp 1306 1520
imp 15338 89
imp 15339 89
imp 15337 15340
imp 15341 89
imp 15342 89
all 15343
imp 15344 89
imp 15345 89
all 15346
imp 15347 89
imp 15348 89
all 15349
imp 15350 89
imp 15351 89
all 15352
imp 15353 89
imp 15336 15354
imp 15355 89
imp 15332 15356
imp 15357 89
imp 15331 15358
imp 1631 15359
imp 714 15360
imp 1666 15361
imp 15330 15362
= 1462 112
= 388 0
imp 15365 89
all 15366
imp 15367 89
imp 15368 1460
= 2 127
imp 15370 89
all 15371
imp 15372 89
= 1462 508
imp 2007 1520
imp 15375 89
imp 15376 89
imp 15374 15377
imp 15378 89
imp 15379 89
all 15380
imp 15381 89
imp 15382 89
all 15383
imp 15384 89
imp 15385 89
all 15386
imp 15387 89
imp 15388 89
all 15389
imp 15390 89
imp 15373 15391
imp 15392 89
imp 15369 15393
imp 15394 89
imp 1513 15395
imp 454 15396
imp 1511 15397
imp 9110 15398
imp 15364 15399
all 15400
+ 0 127
= 15402 127
= 349 0
imp 15404 89
all 15405
imp 15406 89
imp 15407 1460
= 2 263
imp 15409 89
all 15410
imp 15411 89
= 1462 287
imp 1720 1520
imp 15414 89
imp 15415 89
imp 15413 15416
imp 15417 89
imp 15418 89
all 15419
imp 15420 89
imp 15421 89
all 15422
imp 15423 89
imp 15424 89
all 15425
imp 15426 89
imp 15427 89
all 15428
imp 15429 89
imp 15412 15430
imp 15431 89
imp 15408 15432
imp 15433 89
imp 1513 15434
imp 9425 15435
imp 1511 15436
imp 1487 15437
imp 15403 15438
all 15439
all 15440
= 3010 0
imp 15442 89
all 15443
imp 15444 89
imp 15445 1460
= 2 426
imp 15447 89
all 15448
imp 15449 89
= 1462 273
imp 3044 1520
imp 15452 89
imp 15453 89
imp 15451 15454
imp 15455 89
imp 15456 89
all 15457
imp 15458 89
imp 15459 89
all 15460
imp 15461 89
imp 15462 89
all 15463
imp 15464 89
imp 15465 89
all 15466
imp 15467 89
imp 15450 15468
imp 15469 89
imp 15446 15470
imp 15471 89
imp 1513 15472
imp 454 15473
imp 1511 15474
imp 635 15475
imp 15303 15476
all 15477
all 15478
all 15479
= 1333 0
imp 15481 89
all 15482
imp 15483 89
imp 15484 1338
= 2 508
imp 15486 89
all 15487
imp 15488 89
= 1462 600
imp 1511 1423
imp 15491 89
imp 15492 89
imp 1381 15493
imp 15494 89
imp 15495 89
imp 15490 15496
imp 15497 89
imp 15498 89
all 15499
imp 15500 89
imp 15501 89
all 15502
imp 15503 89
imp 15504 89
all 15505
imp 15506 89
imp 15507 89
all 15508
imp 15509 89
imp 15489 15510
imp 15511 89
imp 15485 15512
imp 15513 89
imp 1332 15514
imp 454 15515
imp 1511 15516
imp 1306 15517
imp 15337 15518
all 15519
all 15520
all 15521
all 15522
spec 9316 0 9317
spec 15523 51 15524
spec 15480 5 15525
spec 15441 1 15526
spec 15401 51 15527
spec 15363 1 15528
spec 3 5 2909
mp 15328 15529 15530
mp 1225 15531 2909
mp 714 15532 2909
mp 1225 15533 2909
* 237 51
= 15535 1
= 15535 52
refl 15325
law 15538
subst 15537 55 1 13535 15539
subst 15536 52 1 9333 15540
mp 15326 15534 15541
mp 15324 2909 15542
intro 15543
gen 15544
mp 1268 9054 15545
intro 15546
dne 15547
gen 15548
mp 1542 15301 15549
intro 15550
spec 181 426 2909
= 3254 5
imp 15553 89
all 15554
imp 15555 89
= 3071 5
imp 15557 89
all 15558
imp 15559 89
imp 15556 15560
imp 8313 15561
= 275 17
imp 15563 89
all 15564
imp 15565 89
= 275 5
imp 15567 89
all 15568
imp 15569 89
imp 108 15570
imp 15566 15571
all 15572
spec 125 427 2909
spec 15573 263 15574
spec 15562 426 15575
mp 1337 15576 2909
mp 1344 15577 14168
mp 9245 15552 15578
intro 15579
dne 15580
intro 15581
mp 1339 2909 15582
+ 287 426
= 15584 273
imp 9817 8083
imp 15586 89
imp 15587 89
imp 417 15588
imp 15589 89
imp 15590 89
imp 3044 15591
imp 15592 89
imp 15593 89
imp 15585 15594
imp 15595 89
imp 15596 89
all 15597
imp 15598 89
imp 15599 89
all 15600
imp 15601 89
imp 15602 89
all 15603
imp 15604 89
spec 1441 112 2909
+ 508 263
= 15607 287
= 1333 392
imp 15609 89
all 15610
imp 15611 89
+ 397 508
= 17 15613
imp 15614 89
all 15615
imp 15616 89
imp 15617 89
imp 15612 15618
imp 15619 89
imp 15620 89
imp 386 15621
imp 15622 89
imp 15623 89
imp 304 15624
imp 15625 89
imp 15626 89
all 15627
imp 15628 89
imp 15629 89
all 15630
imp 15631 89
imp 11951 89
imp 9359 15633
imp 15634 89
imp 15635 89
imp 1755 15636
imp 15637 89
imp 15638 89
imp 15632 15639
imp 15640 89
imp 15641 89
imp 15608 15642
imp 15643 89
imp 15644 89
all 15645
imp 15646 89
imp 15647 89
all 15648
imp 15649 89
spec 15603 17 2909
= 7532 508
= 3010 1730
imp 15653 89
all 15654
imp 15655 89
+ 1735 426
= 17 15657
imp 15658 89
all 15659
imp 15660 89
imp 15661 89
imp 15656 15662
imp 15663 89
imp 15664 89
imp 1727 15665
imp 15666 89
imp 15667 89
imp 304 15668
imp 15669 89
imp 15670 89
all 15671
imp 15672 89
imp 15673 89
all 15674
imp 15675 89
imp 11943 89
imp 9425 15677
imp 15678 89
imp 15679 89
imp 1306 15680
imp 15681 89
imp 15682 89
imp 15676 15683
imp 15684 89
imp 15685 89
imp 15652 15686
imp 15687 89
imp 15688 89
all 15689
imp 15690 89
spec 15648 5 2909
spec 15689 1 2909
mp 1272 2909 2909
mp 1306 2909 2909
mp 1330 2909 2909
mp 1332 14469 2909
intro 15697
mp 1828 15696 15698
intro 15699
mp 1945 15695 15700
intro 15701
mp 1948 15694 15702
intro 15703
mp 1951 15693 15704
intro 15705
mp 15691 15692 15706
intro 15707
mp 15650 15651 15708
intro 15709
mp 15605 15606 15710
intro 15711
intro 15712
mp 1444 15583 15713
intro 15714
intro 15715
intro 15716
intro 15717
intro 15718
intro 15719
gen 15720
gen 15721
gen 15722
gen 15723
gen 15724
gen 15725
gen 15726
mp 1459 15551 15727
intro 15728
imp 1597 89
all 15730
imp 15731 89
imp 1269 15732
all 15733
imp 1570 89
all 15735
imp 15736 89
ind 1269
spec 15735 51 2909
mp 714 15739 2909
intro 15740
mp 15737 15738 15741
imp 10367 89
all 15743
imp 15744 89
spec 15743 58 2909
* 348 112
s 15747
+ 15748 1
= 15749 2568
imp 15750 89
all 15751
imp 15752 89
+ 2573 15747
= 17 15754
imp 15755 89
all 15756
imp 15757 89
imp 15758 89
imp 15753 15759
imp 15760 89
imp 15761 89
imp 10356 15762
imp 15763 89
imp 15764 89
imp 304 15765
imp 15766 89
imp 15767 89
all 15768
imp 15769 89
imp 15770 89
all 15771
imp 15772 89
imp 1631 15773
spec 1265 5 2909
spec 15774 1 15775
mp 1225 15776 2909
mp 1263 15746 15777
intro 15778
mp 15745 2909 15779
intro 15780
gen 15781
mp 1268 2909 15782
intro 15783
dne 15784
intro 15785
gen 15786
mp 15734 15742 15787
mp 1270 15729 15788
intro 15789
* 348 127
s 15791
+ 15792 1
= 15793 2568
imp 15794 89
all 15795
imp 15796 89
+ 2573 15791
= 17 15798
imp 15799 89
all 15800
imp 15801 89
imp 15802 89
imp 15797 15803
imp 15804 89
imp 15805 89
imp 10356 15806
imp 15807 89
imp 15808 89
imp 304 15809
imp 15810 89
imp 15811 89
all 15812
imp 15813 89
imp 15814 89
all 15815
imp 15816 89
* 427 263
s 15818
+ 15819 1
= 15820 3474
imp 15821 89
all 15822
imp 15823 89
+ 3479 15818
= 17 15825
imp 15826 89
all 15827
imp 15828 89
imp 15829 89
imp 15824 15830
imp 15831 89
imp 15832 89
imp 14615 15833
imp 15834 89
imp 15835 89
imp 304 15836
imp 15837 89
imp 15838 89
all 15839
imp 15840 89
imp 15841 89
all 15842
imp 15843 89
imp 15832 5933
imp 15845 89
imp 15846 89
all 15847
imp 15848 89
imp 15849 89
all 15850
* 256 17
spec 5964 15852 5966
* 509 426
s 15854
+ 15855 1
= 15856 3827
imp 15857 89
all 15858
imp 15859 89
+ 3832 15854
= 17 15861
imp 15862 89
all 15863
imp 15864 89
imp 15865 89
imp 15860 15866
imp 15867 89
imp 15868 89
imp 14671 15869
imp 15870 89
imp 15871 89
imp 304 15872
imp 15873 89
imp 15874 89
all 15875
imp 15876 89
imp 15877 89
all 15878
imp 15879 89
* 608 508
s 15881
+ 15882 1
= 15883 4251
imp 15884 89
all 15885
imp 15886 89
+ 4256 15881
= 17 15888
imp 15889 89
all 15890
imp 15891 89
imp 15892 89
imp 15887 15893
imp 15894 89
imp 15895 89
imp 7871 15896
imp 15897 89
imp 15898 89
imp 304 15899
imp 15900 89
imp 15901 89
all 15902
imp 15903 89
imp 15904 89
all 15905
imp 15906 89
= 263 336
imp 15908 89
all 15909
imp 15910 89
imp 15911 89
imp 334 15912
imp 15913 89
imp 6041 15914
imp 4223 15915
all 15916
all 15917
= 112 15861
imp 15919 89
all 15920
imp 15921 89
imp 15922 89
imp 15860 15923
imp 15924 89
imp 15925 89
imp 15918 15926
imp 15927 89
imp 15928 89
imp 6034 15929
imp 15930 89
imp 15931 89
all 15932
imp 15933 89
spec 15905 5 2909
spec 15932 1 2909
= 327 6097
imp 15937 89
all 15938
imp 15939 89
+ 6102 325
= 426 15941
imp 15942 89
all 15943
imp 15944 89
imp 15945 89
imp 15940 15946
imp 15947 89
spec 6145 58 6150
mp 6115 15949 6163
= 14896 4560
imp 15951 89
all 15952
imp 15953 89
+ 4565 14402
= 508 15955
imp 15956 89
all 15957
imp 15958 89
imp 15959 89
imp 15954 15960
imp 15961 89
imp 6180 15962
imp 6168 15963
= 327 6196
imp 15965 89
all 15966
imp 15967 89
+ 6201 325
= 287 15969
imp 15970 89
all 15971
imp 15972 89
imp 15973 89
imp 15968 15974
imp 15975 89
imp 1153 15976
imp 604 15977
all 15978
spec 15979 5 2909
spec 15964 1 15980
mp 421 15981 2909
mp 4236 15982 6374
mp 15948 15950 15983
intro 15984
mp 421 15985 6397
mp 343 2909 15986
intro 15987
* 6 17
s 15989
+ 15990 1
= 15991 6406
imp 15992 89
all 15993
imp 15994 89
+ 6411 15989
= 263 15996
imp 15997 89
all 15998
imp 15999 89
imp 16000 89
imp 15995 16001
imp 16002 89
+ 1281 1
= 16004 6425
imp 16005 89
all 16006
imp 16007 89
+ 6430 1280
= 263 16009
imp 16010 89
all 16011
imp 16012 89
imp 16013 89
imp 16008 16014
imp 16015 89
subst 16016 426 1 6605 2909
subst 16003 508 5 6423 16017
mp 343 2909 16018
intro 16019
mp 6095 15988 16020
intro 16021
dne 16022
intro 16023
intro 16024
gen 16025
gen 16026
mp 14615 2909 16027
mp 15832 16028 2909
intro 16029
mp 15835 6093 16030
intro 16031
mp 15838 15936 16032
intro 16033
mp 15934 15935 16034
intro 16035
intro 16036
mp 15845 2909 6629
intro 16038
dne 16039
mp 5932 16037 16040
intro 16041
mp 15832 2909 2909
intro 16043
intro 16044
mp 15845 2909 16045
intro 16046
dne 16047
mp 15832 16042 16048
intro 16049
mp 15846 16050 2909
mp 15907 2909 16051
intro 16052
gen 16053
mp 15848 2909 16054
intro 16055
dne 16056
mp 15880 2909 16057
intro 16058
gen 16059
mp 15851 15853 16060
intro 16061
dne 16062
intro 16063
mp 1215 2909 6659
intro 16065
dne 16066
mp 1134 16064 16067
intro 16068
mp 1213 2909 2909
intro 16070
intro 16071
mp 1215 2909 16072
intro 16073
dne 16074
mp 1213 16069 16075
intro 16076
mp 1216 2909 2909
intro 16078
intro 16079
mp 1218 2909 16080
intro 16081
dne 16082
mp 1216 16077 16083
intro 16084
mp 1218 2909 6683
intro 16086
dne 16087
mp 304 16085 16088
intro 16089
mp 1219 16090 2909
mp 15844 2909 16091
intro 16092
gen 16093
mp 1221 2909 16094
intro 16095
dne 16096
mp 15817 2909 16097
intro 16098
gen 16099
mp 1224 2909 16100
intro 16101
dne 16102
intro 16103
gen 16104
gen 16105
mp 1266 15790 16106
intro 16107
= 7 4590
imp 16109 89
all 16110
imp 16111 89
+ 4595 5
= 287 16113
imp 16114 89
all 16115
imp 16116 89
imp 16117 89
imp 16112 16118
imp 16119 89
imp 16120 89
all 16121
imp 1185 89
all 16123
imp 16124 89
= 600 317
imp 16126 89
all 16127
imp 16128 89
imp 16129 89
imp 315 16130
imp 16131 89
imp 16132 89
all 16133
imp 16134 89
all 16135
spec 812 426 2909
spec 16136 263 16137
spec 16125 5 16138
* 387 287
s 16140
= 7 16141
imp 16142 89
all 16143
imp 16144 89
* 1 16141
+ 16146 5
= 273 16147
imp 16148 89
all 16149
imp 16150 89
imp 16151 89
imp 16145 16152
imp 16153 89
* 387 426
s 16155
= 169 16156
imp 16157 89
all 16158
imp 16159 89
* 1 16156
+ 16161 17
= 508 16162
imp 16163 89
all 16164
imp 16165 89
imp 16166 89
imp 16160 16167
imp 16168 89
= 7 16156
imp 16170 89
all 16171
imp 16172 89
+ 16161 5
= 508 16174
imp 16175 89
all 16176
imp 16177 89
imp 16178 89
imp 16173 16179
imp 16180 89
imp 16181 104
imp 16169 16182
* 348 508
s 16184
= 169 16185
imp 16186 89
all 16187
imp 16188 89
* 1 16185
+ 16190 17
= 287 16191
imp 16192 89
all 16193
imp 16194 89
imp 16195 89
imp 16189 16196
imp 16197 89
= 7 16185
imp 16199 89
all 16200
imp 16201 89
+ 16190 5
= 287 16203
imp 16204 89
all 16205
imp 16206 89
imp 16207 89
imp 16202 16208
imp 16209 89
imp 16210 104
imp 16198 16211
all 16212
* 256 287
s 16214
= 169 16215
imp 16216 89
all 16217
imp 16218 89
* 1 16215
+ 16220 17
= 273 16221
imp 16222 89
all 16223
imp 16224 89
imp 16225 89
imp 16219 16226
imp 16227 89
= 7 16215
imp 16229 89
all 16230
imp 16231 89
+ 16220 5
= 273 16233
imp 16234 89
all 16235
imp 16236 89
imp 16237 89
imp 16232 16238
imp 16239 89
imp 16240 104
imp 16228 16241
all 16242
all 16243
= 600 265
imp 16245 89
all 16246
imp 16247 89
imp 16248 89
imp 262 16249
imp 16250 89
= 600 1073
imp 16252 89
all 16253
imp 16254 89
imp 16255 89
imp 1072 16256
imp 16257 89
imp 16258 104
imp 16251 16259
all 16260
all 16261
all 16262
spec 1086 263 2909
spec 16263 127 16264
spec 16244 17 16265
spec 16213 1 16266
spec 16183 5 16267
imp 16154 16181
imp 1788 16269
imp 1138 6242
all 16271
spec 16272 17 2909
spec 16270 1 16273
mp 2122 16274 2909
mp 16120 16275 2909
mp 14895 16268 16276
mp 5050 16277 2909
subst 16154 1 5 16278 2909
mp 4603 2909 16279
intro 16280
gen 16281
mp 16122 16139 16282
intro 16283
dne 16284
intro 16285
intro 16286
intro 16287
gen 16288
gen 16289
gen 16290
gen 16291
gen 16292
gen 16293
gen 16294
mp 1210 16108 16295
intro 16296
imp 840 761
imp 722 16298
all 16299
+ 263 17
+ 16301 1
= 16302 5
imp 16303 89
all 16304
imp 16305 89
imp 16306 89
imp 16300 16307
imp 16308 89
imp 16309 89
imp 722 16310
imp 16311 89
imp 16312 89
all 16313
+ 1982 1
= 16315 5
imp 16316 89
all 16317
imp 16318 89
imp 16319 89
imp 764 16320
imp 16321 89
imp 16322 89
imp 722 16323
imp 16324 89
imp 16325 89
all 16326
imp 16327 89
spec 774 113 2909
spec 16328 5 16329
imp 1185 324
imp 1601 16331
all 16332
all 16333
imp 16334 89
imp 1654 16335
imp 16336 89
imp 16337 89
all 16338
imp 16339 89
imp 16340 89
all 16341
imp 16342 89
imp 1153 1106
imp 1138 16344
all 16345
all 16346
imp 16347 89
all 16348
= 282 5
imp 16350 89
all 16351
imp 16352 89
imp 7983 761
imp 722 16354
all 16355
= 1340 5
imp 16357 89
all 16358
imp 16359 89
imp 1185 1106
imp 1601 16361
all 16362
all 16363
imp 16364 89
all 16365
imp 16366 89
imp 16360 16367
imp 16356 16368
imp 722 16369
imp 6241 1106
imp 972 16371
all 16372
all 16373
imp 16374 89
all 16375
imp 16376 89
imp 15556 16377
imp 764 16378
imp 722 16379
all 16380
= 389 980
imp 16382 89
all 16383
imp 16384 89
imp 16385 89
imp 978 16386
imp 16387 89
imp 16388 1106
imp 972 16389
all 16390
all 16391
imp 16392 89
all 16393
imp 16394 89
imp 14938 16395
imp 764 16396
imp 722 16397
all 16398
all 16399
spec 1119 127 2909
spec 16400 112 16401
spec 16381 17 16402
spec 16370 1 16403
mp 722 16404 2909
mp 16300 16405 2909
= 282 16301
imp 16407 89
all 16408
imp 16409 89
= 1340 1982
imp 16411 89
all 16412
imp 16413 89
imp 16319 16360
imp 16414 16415
= 3254 17
imp 16417 89
all 16418
imp 16419 89
imp 108 15556
imp 16420 16421
all 16422
spec 125 127 2909
spec 16423 11829 16424
spec 16416 1 16425
= 11829 11829
spec 16408 5 2909
refl 11829
law 16429
mp 16427 16428 16430
intro 16431
mp 16410 16426 16432
mp 16306 16433 2909
mp 16353 16406 16434
imp 6241 324
imp 421 16436
all 16437
all 16438
imp 16439 89
imp 3641 16440
imp 16441 89
imp 16442 89
all 16443
imp 16444 89
imp 16445 89
all 16446
imp 16447 89
= 388 15748
imp 16449 89
all 16450
imp 16451 89
* 1 15748
+ 16453 127
= 5 16454
imp 16455 89
all 16456
imp 16457 89
imp 16458 89
imp 16452 16459
imp 16460 89
= 127 4229
imp 16462 89
all 16463
imp 16464 89
imp 16465 89
imp 4227 16466
imp 16467 89
= 112 4229
imp 16469 89
all 16470
imp 16471 89
imp 16472 89
imp 4227 16473
imp 16474 89
imp 16468 16475
imp 1601 16476
all 16477
all 16478
imp 16479 89
imp 16461 16480
imp 16481 89
imp 16482 89
all 16483
imp 7983 892
imp 722 16485
all 16486
= 8 426
imp 16488 89
all 16489
imp 16490 89
imp 16491 958
imp 722 16492
all 16493
* 427 127
s 16495
= 169 16496
imp 16497 89
all 16498
imp 16499 89
* 1 16496
+ 16501 17
= 5 16502
imp 16503 89
all 16504
imp 16505 89
imp 16506 89
imp 16500 16507
imp 16508 89
= 263 980
imp 16510 89
all 16511
imp 16512 89
imp 16513 89
imp 978 16514
imp 16515 89
imp 16516 994
imp 421 16517
all 16518
all 16519
imp 16520 89
imp 16509 16521
imp 16522 89
imp 16523 89
all 16524
imp 16525 89
imp 757 16526
imp 16494 16527
imp 954 16528
imp 757 844
imp 722 16530
all 16531
= 5 5043
imp 16533 89
all 16534
imp 16535 89
imp 16536 89
imp 5041 16537
imp 16538 89
= 426 1146
imp 16540 89
all 16541
imp 16542 89
imp 16543 89
imp 1144 16544
imp 16545 89
= 112 1146
imp 16547 89
all 16548
imp 16549 89
imp 16550 89
imp 1144 16551
imp 16552 89
imp 16546 16553
imp 972 16554
all 16555
all 16556
imp 16557 89
imp 16539 16558
imp 16559 89
imp 16560 89
all 16561
imp 16562 89
imp 840 16563
imp 16532 16564
imp 836 16565
all 16566
spec 1010 1 2909
spec 1009 5 16568
spec 16567 112 16569
spec 16529 17 16570
mp 718 16571 2909
mp 16487 16572 2909
= 16315 17
imp 16574 89
all 16575
imp 16576 89
= 113 1982
imp 16578 89
all 16579
imp 16580 89
= 128 8153
imp 16582 89
all 16583
imp 16584 89
+ 8153 1
= 16586 5
imp 16587 89
all 16588
imp 16589 89
imp 16590 1091
imp 16585 16591
= 282 17
imp 16593 89
all 16594
imp 16595 89
imp 108 16353
imp 16596 16597
all 16598
spec 125 17 2909
spec 16599 16301 16600
spec 16592 5 16601
+ 17 263
= 16603 16301
spec 16579 263 2909
+ 1 112
= 113 16606
spec 15 17 2909
spec 16607 263 16608
mp 16604 16605 16609
intro 16610
mp 16581 16602 16611
mp 16577 16612 2909
mp 117 16573 16613
= 3010 511
imp 16615 89
all 16616
imp 16617 89
+ 516 426
= 17 16619
imp 16620 89
all 16621
imp 16622 89
imp 16623 89
imp 16618 16624
imp 16625 89
imp 6264 324
imp 488 16627
all 16628
all 16629
imp 16630 89
imp 16626 16631
imp 16632 89
imp 16633 89
all 16634
imp 16635 89
imp 16636 89
all 16637
imp 16638 89
spec 16637 1 2909
imp 1185 16475
imp 1601 16641
all 16642
all 16643
imp 16644 89
imp 16461 16645
imp 16646 89
spec 16443 17 2909
mp 16461 2909 2909
= 263 6173
imp 16650 89
all 16651
imp 16652 89
imp 16653 89
imp 6172 16654
imp 16655 89
= 127 6173
imp 16657 89
all 16658
imp 16659 89
imp 16660 89
imp 6172 16661
imp 16662 89
imp 16656 16663
imp 7736 16664
= 263 1146
imp 16666 89
all 16667
imp 16668 89
imp 16669 89
imp 1144 16670
imp 16671 89
imp 16546 16672
imp 488 16673
all 16674
spec 16675 5 2909
spec 16665 1 16676
mp 1601 16677 2909
* 256 273
s 16679
= 7 16680
imp 16681 89
all 16682
imp 16683 89
* 1 16680
+ 16685 5
= 600 16686
imp 16687 89
all 16688
imp 16689 89
imp 16690 89
imp 16684 16691
imp 16692 89
imp 16693 16656
imp 7736 16694
imp 6264 16546
imp 488 16696
all 16697
spec 16698 5 2909
spec 16695 1 16699
mp 1601 16700 2909
mp 1185 16701 2909
mp 16468 16678 16702
intro 16703
intro 16704
gen 16705
gen 16706
mp 16644 16649 16707
intro 16708
mp 16647 16648 16709
intro 16710
mp 16445 16640 16711
intro 16712
intro 16713
mp 16479 2909 2909
intro 16715
intro 16716
mp 16481 2909 16717
intro 16718
dne 16719
mp 16479 16714 16720
intro 16721
intro 16649
intro 16723
mp 16481 2909 16724
intro 16725
dne 16726
mp 16461 16722 16727
intro 16728
mp 16482 16729 2909
mp 16639 2909 16730
intro 16731
gen 16732
mp 16484 16614 16733
intro 16734
dne 16735
mp 16448 2909 16736
intro 16737
gen 16738
mp 16349 16435 16739
intro 16740
dne 16741
intro 16742
mp 16306 2909 2909
intro 16744
intro 16745
mp 16308 2909 16746
intro 16747
dne 16748
mp 16306 16743 16749
intro 16750
mp 16300 2909 2909
intro 16752
intro 16753
mp 16308 2909 16754
intro 16755
dne 16756
mp 16300 16751 16757
intro 16758
mp 16309 2909 2909
intro 16760
intro 16761
mp 16311 2909 16762
intro 16763
dne 16764
mp 16309 16759 16765
intro 16766
mp 722 2909 2909
intro 16768
intro 16769
mp 16311 2909 16770
intro 16771
dne 16772
mp 722 16767 16773
intro 16774
mp 16312 16775 2909
mp 16343 2909 16776
intro 16777
gen 16778
mp 16314 16330 16779
intro 16780
dne 16781
gen 16782
gen 16783
gen 16784
gen 16785
mp 1170 16297 16786
intro 16787
= 169 127
imp 16789 89
all 16790
imp 16791 89
imp 1153 16475
imp 16792 16793
all 16794
all 16795
imp 16796 89
all 16797
imp 16798 89
imp 757 16799
all 16800
spec 16800 5 2909
spec 92 5 2909
mp 9059 16802 16803
intro 16804
= 169 387
imp 16806 89
all 16807
imp 16808 89
imp 16809 16793
all 16810
all 16811
imp 16812 89
all 16813
imp 16814 89
imp 899 16815
imp 16800 16816
all 16817
imp 699 1107
all 16819
all 16820
imp 16821 89
all 16822
imp 16823 89
imp 6889 16824
ind 16800
= 0 317
imp 16827 89
all 16828
imp 16829 89
imp 16830 89
imp 315 16831
imp 16832 89
imp 4236 16833
imp 699 16834
all 16835
all 16836
spec 16822 0 2909
mp 16837 16838 6915
intro 16839
intro 16840
mp 16825 16826 16841
mp 757 2909 2909
= 169 348
imp 16844 89
all 16845
imp 16846 89
imp 1185 994
imp 16847 16848
all 16849
all 16850
imp 16851 89
all 16852
imp 16853 89
imp 6180 89
all 16855
imp 1153 89
all 16857
imp 16858 89
= 273 317
imp 16860 89
all 16861
imp 16862 89
imp 16863 89
imp 315 16864
imp 16865 89
imp 16866 89
all 16867
imp 16868 89
all 16869
spec 812 263 2909
spec 16870 127 16871
spec 16859 5 16872
imp 6241 16553
imp 1229 16874
all 16875
all 16876
imp 16877 89
all 16878
imp 16879 89
= 5 4641
imp 16881 89
all 16882
imp 16883 89
imp 16884 89
imp 4639 16885
imp 16886 89
imp 16672 16553
imp 1138 16888
all 16889
all 16890
imp 16891 89
imp 16887 16892
imp 16893 89
imp 16894 89
all 16895
= 231 263
imp 16897 89
all 16898
imp 16899 89
= 59 426
imp 16901 89
all 16902
imp 16903 89
imp 7983 16904
imp 722 16905
all 16906
= 5 4739
imp 16908 89
all 16909
imp 16910 89
imp 16911 89
imp 4737 16912
imp 16913 89
= 426 1178
imp 16915 89
all 16916
imp 16917 89
imp 16918 89
imp 1176 16919
imp 16920 89
= 112 1178
imp 16922 89
all 16923
imp 16924 89
imp 16925 89
imp 1176 16926
imp 16927 89
imp 16921 16928
imp 1601 16929
all 16930
all 16931
imp 16932 89
imp 16914 16933
imp 16934 89
imp 16935 89
all 16936
imp 16937 89
imp 7983 16938
imp 16907 16939
imp 16900 16940
= 231 426
imp 16942 89
all 16943
imp 16944 89
= 59 508
imp 16946 89
all 16947
imp 16948 89
imp 757 16949
imp 722 16950
all 16951
= 5 4596
imp 16953 89
all 16954
imp 16955 89
imp 16956 89
imp 4594 16957
imp 16958 89
= 508 6234
imp 16960 89
all 16961
imp 16962 89
imp 16963 89
imp 6232 16964
imp 16965 89
= 112 6234
imp 16967 89
all 16968
imp 16969 89
imp 16970 89
imp 6232 16971
imp 16972 89
imp 16966 16973
imp 972 16974
all 16975
all 16976
imp 16977 89
imp 16959 16978
imp 16979 89
imp 16980 89
all 16981
imp 16982 89
imp 16491 16983
imp 16952 16984
imp 16945 16985
all 16986
= 287 980
imp 16988 89
all 16989
imp 16990 89
imp 16991 89
imp 978 16992
imp 16993 89
imp 16994 994
imp 972 16995
all 16996
all 16997
imp 16998 89
imp 968 16999
imp 17000 89
imp 17001 89
all 17002
imp 17003 89
imp 757 17004
imp 961 17005
imp 954 17006
all 17007
all 17008
spec 1010 5 2909
spec 17009 112 17010
spec 16987 17 17011
spec 16941 1 17012
mp 836 17013 2909
= 8 508
imp 17015 89
all 17016
imp 17017 89
imp 17018 16904
imp 722 17019
spec 17020 1 2909
mp 722 17021 2909
imp 16353 108
imp 7202 17023
spec 125 1 2909
spec 124 112 17025
spec 17024 263 17026
mp 840 17027 2909
mp 3415 17028 2909
mp 16491 17022 17029
intro 17030
intro 17031
gen 17032
mp 847 17014 17033
= 3254 127
imp 17035 89
all 17036
imp 17037 89
imp 14938 108
imp 6381 17039
spec 124 426 17025
spec 17040 112 17041
imp 4889 5027
= 8 273
imp 17044 89
all 17045
imp 17046 89
imp 1185 17047
all 17048
= 8 600
imp 17050 89
all 17051
imp 17052 89
imp 16132 17053
all 17054
all 17055
spec 1015 426 2909
spec 17056 263 17057
spec 17049 17 17058
spec 17043 1 17059
mp 6180 17060 2909
mp 17018 17042 17061
mp 17038 17062 2909
mp 840 17034 17063
imp 6264 16928
imp 5726 17065
all 17066
all 17067
imp 17068 89
all 17069
imp 17070 89
spec 17069 1 2909
= 5 263
imp 17073 89
= 425 508
imp 17075 89
all 17076
imp 17077 89
= 426 16233
imp 17079 89
all 17080
imp 17081 89
imp 17082 89
imp 16232 17083
imp 17084 89
= 127 16233
imp 17086 89
all 17087
imp 17088 89
imp 17089 89
imp 16232 17090
imp 17091 89
imp 17085 17092
imp 17078 17093
= 263 6234
imp 17095 89
all 17096
imp 17097 89
imp 17098 89
imp 6232 17099
imp 17100 89
imp 16966 17101
imp 421 17102
all 17103
spec 17104 5 2909
spec 17094 1 17105
mp 1138 17106 2909
* 256 600
s 17108
= 7 17109
imp 17110 89
all 17111
imp 17112 89
* 1 17109
+ 17114 5
= 389 17115
imp 17116 89
all 17117
imp 17118 89
imp 17119 89
imp 17113 17120
imp 17121 89
imp 17122 17085
imp 17078 17123
imp 6288 16966
imp 421 17125
all 17126
spec 17127 5 2909
spec 17124 1 17128
mp 1138 17129 2909
mp 6241 17130 2909
mp 16672 17107 17131
intro 17132
spec 6385 263 6386
spec 6392 263 6393
mp 1229 17135 2909
mp 3019 17134 17136
mp 17074 17137 2909
mp 1138 17133 17138
mp 16553 2909 17139
intro 17140
* 6 287
s 17142
= 169 17143
imp 17144 89
all 17145
imp 17146 89
* 1 17143
+ 17148 17
= 127 17149
imp 17150 89
all 17151
imp 17152 89
imp 17153 89
imp 17147 17154
imp 17155 89
subst 6420 5 263 2909 6422
* 427 273
s 17158
= 7 17159
imp 17160 89
all 17161
imp 17162 89
* 1 17159
+ 17164 5
= 600 17165
imp 17166 89
all 17167
imp 17168 89
imp 17169 89
imp 17163 17170
imp 17171 89
* 509 287
s 17173
= 7 17174
imp 17175 89
all 17176
imp 17177 89
* 1 17174
+ 17179 5
= 127 17180
imp 17181 89
all 17182
imp 17183 89
imp 17184 89
imp 17178 17185
imp 17186 89
= 388 17159
imp 17188 89
all 17189
imp 17190 89
+ 17164 127
= 600 17192
imp 17193 89
all 17194
imp 17195 89
imp 17196 89
imp 17191 17197
imp 17198 89
* 509 600
s 17200
= 349 17201
imp 17202 89
all 17203
imp 17204 89
* 1 17201
+ 17206 263
= 389 17207
imp 17208 89
all 17209
imp 17210 89
imp 17211 89
imp 17205 17212
imp 17213 89
= 7 17201
imp 17215 89
all 17216
imp 17217 89
+ 17206 5
= 389 17219
imp 17220 89
all 17221
imp 17222 89
imp 17223 89
imp 17218 17224
imp 17225 89
imp 17226 9462
imp 17214 17227
* 608 389
s 17229
= 169 17230
imp 17231 89
all 17232
imp 17233 89
* 1 17230
+ 17235 17
= 289 17236
imp 17237 89
all 17238
imp 17239 89
imp 17240 89
imp 17234 17241
imp 17242 89
= 7 17230
imp 17244 89
all 17245
imp 17246 89
+ 17235 5
= 289 17248
imp 17249 89
all 17250
imp 17251 89
imp 17252 89
imp 17247 17253
imp 17254 89
imp 17255 104
imp 17243 17256
all 17257
* 256 289
s 17259
= 169 17260
imp 17261 89
all 17262
imp 17263 89
* 1 17260
+ 17265 17
= 379 17266
imp 17267 89
all 17268
imp 17269 89
imp 17270 89
imp 17264 17271
imp 17272 89
= 7 17260
imp 17274 89
all 17275
imp 17276 89
+ 17265 5
= 379 17278
imp 17279 89
all 17280
imp 17281 89
imp 17282 89
imp 17277 17283
imp 17284 89
imp 17285 104
imp 17273 17286
all 17287
all 17288
= 1382 265
imp 17290 89
all 17291
imp 17292 89
imp 17293 89
imp 262 17294
imp 17295 89
= 1382 1073
imp 17297 89
all 17298
imp 17299 89
imp 17300 89
imp 1072 17301
imp 17302 89
imp 17303 104
imp 17296 17304
all 17305
all 17306
all 17307
spec 1086 273 2909
spec 17308 287 17309
spec 17289 263 17310
spec 17258 112 17311
spec 17228 1 17312
mp 17199 17313 2909
mp 17172 17314 2909
subst 17187 112 1 17315 2909
intro 17316
* 6 600
s 17318
= 169 17319
imp 17320 89
all 17321
imp 17322 89
* 1 17319
+ 17324 17
= 389 17325
imp 17326 89
all 17327
imp 17328 89
imp 17329 89
imp 17323 17330
imp 17331 89
subst 14277 263 5 17157 14325
subst 17332 5 263 17333 2909
mp 17172 17317 17334
subst 17156 263 5 17157 17335
mp 16553 2909 17336
intro 17337
mp 17074 17141 17338
intro 17339
dne 17340
intro 17341
intro 17342
gen 17343
gen 17344
mp 16877 17072 17345
intro 17346
intro 17347
mp 16891 2909 2909
intro 17349
intro 17350
mp 16893 2909 17351
intro 17352
dne 17353
mp 16891 17348 17354
intro 17355
mp 16887 2909 2909
intro 17357
intro 17358
mp 16893 2909 17359
intro 17360
dne 17361
mp 16887 17356 17362
intro 17363
mp 16894 17364 2909
mp 17071 2909 17365
intro 17366
gen 17367
mp 16896 17064 17368
intro 17369
dne 17370
mp 16880 2909 17371
intro 17372
gen 17373
mp 16856 16873 17374
intro 17375
dne 17376
mp 16854 2909 17377
intro 17378
gen 17379
mp 16798 16843 17380
intro 17381
dne 17382
intro 17383
= 25 168
imp 17385 89
all 17386
imp 17387 89
imp 186 108
imp 17388 17389
spec 124 193 17025
spec 17390 17 17391
spec 102 1 2909
mp 102 17392 17393
mp 899 17394 2909
mp 757 17384 17395
intro 17396
intro 17397
gen 17398
mp 16818 16842 17399
mp 16801 16805 17400
intro 17401
intro 17402
intro 17403
gen 17404
gen 17405
gen 17406
gen 17407
mp 1120 16788 17408
intro 17409
+ 931 5
= 17411 263
imp 17412 89
all 17413
imp 17414 89
imp 17415 89
imp 1072 17416
imp 17417 89
+ 931 17
= 17419 263
imp 17420 89
all 17421
imp 17422 89
imp 17423 89
imp 262 17424
imp 17425 89
* 4635 1
+ 17427 112
= 17428 426
imp 17429 89
all 17430
imp 17431 89
imp 17432 89
imp 4833 17433
imp 17434 89
+ 17427 5
= 17436 426
imp 17437 89
all 17438
imp 17439 89
imp 17440 89
imp 4893 17441
imp 17442 89
imp 17443 6382
imp 17435 17444
* 4733 1
+ 17446 17
= 17447 508
imp 17448 89
all 17449
imp 17450 89
imp 17451 89
imp 4737 17452
imp 17453 89
= 7 4733
imp 17455 89
all 17456
imp 17457 89
+ 17446 5
= 17459 508
imp 17460 89
all 17461
imp 17462 89
imp 17463 89
imp 17458 17464
imp 17465 89
imp 17466 104
imp 17454 17467
all 17468
= 1043 287
imp 17470 89
all 17471
imp 17472 89
imp 17473 89
imp 1042 17474
imp 17475 89
= 781 287
imp 17477 89
all 17478
imp 17479 89
imp 17480 89
imp 779 17481
imp 17482 89
imp 17483 104
imp 17476 17484
all 17485
all 17486
spec 1062 127 2909
spec 17487 310 17488
spec 17469 5 17489
spec 17445 1 17490
imp 4901 17443
* 974 1
+ 17493 5
= 17494 508
imp 17495 89
all 17496
imp 17497 89
imp 17498 89
imp 978 17499
imp 17500 89
imp 987 17501
all 17502
= 287 317
imp 17504 89
all 17505
imp 17506 89
imp 17507 89
imp 315 17508
imp 17509 89
= 795 287
imp 17511 89
all 17512
imp 17513 89
imp 17514 89
imp 315 17515
imp 17516 89
imp 17510 17517
all 17518
all 17519
spec 1067 127 2909
spec 17520 112 17521
spec 17503 17 17522
spec 17492 5 17523
mp 272 17524 2909
mp 17426 17491 17525
spec 17492 1 17523
mp 1080 17527 2909
mp 17418 17526 17528
intro 17529
intro 17530
gen 17531
gen 17532
gen 17533
gen 17534
gen 17535
mp 1087 17410 17536
intro 17537
mp 315 2909 2909
intro 17539
intro 17540
mp 323 2909 17541
intro 17542
dne 17543
mp 315 2909 17544
mp 321 2909 2909
intro 17546
intro 17547
mp 323 2909 17548
intro 17549
dne 17550
spec 17421 1 2909
* 258 5
+ 17553 17
= 17554 1
subst 14329 127 317 2909 14455
= 17554 42
= 931 264
spec 66 311 2909
spec 17558 1 17559
refl 795
law 17561
subst 17557 794 316 17560 17562
subst 17555 317 127 17556 17563
mp 796 17552 17564
intro 17565
mp 17423 2909 17566
intro 17567
gen 17568
mp 320 17551 17569
intro 17570
dne 17571
mp 799 17545 17572
intro 17573
intro 17574
gen 17575
gen 17576
gen 17577
gen 17578
mp 1068 17538 17579
intro 17580
imp 1029 89
all 17582
+ 1024 17
= 1025 17584
= 14431 16606
imp 17586 9363
spec 14439 17 14440
spec 17587 1024 17588
+ 11673 127
= 17590 1
+ 10522 112
+ 11673 112
= 17592 17593
imp 757 6382
imp 121 17595
spec 214 5 2909
spec 17596 1 17597
= 425 348
imp 17599 89
all 17600
imp 17601 89
+ 1605 112
= 17603 426
+ 10522 127
= 17605 426
imp 17606 204
imp 17604 17607
imp 7530 17608
+ 428 127
= 17610 508
+ 12072 263
= 17612 508
imp 17613 204
imp 17611 17614
imp 7633 17615
all 17616
= 3010 608
imp 17618 89
all 17619
imp 17620 89
+ 510 263
= 17622 287
+ 11912 17
= 17624 287
imp 17625 204
imp 17623 17626
imp 17621 17627
all 17628
all 17629
+ 609 112
= 17631 273
* 608 1
+ 17633 17
= 17634 273
imp 17635 204
imp 17632 17636
imp 8511 17637
all 17638
all 17639
all 17640
= 1025 600
= 1028 600
imp 17643 204
imp 17642 17644
imp 1023 17645
all 17646
all 17647
all 17648
all 17649
spec 1037 263 2909
spec 17650 127 17651
spec 17641 17 17652
spec 17630 112 17653
spec 17617 1 17654
spec 17609 5 17655
mp 17602 17656 2909
mp 1029 17657 2909
mp 1026 17658 2909
mp 108 17598 17659
= 17590 426
= 17592 426
imp 17662 757
imp 17661 17663
imp 8151 17664
+ 428 263
= 17666 508
+ 12072 127
= 17668 508
imp 17669 204
imp 17667 17670
imp 8278 17671
all 17672
+ 510 426
= 17674 287
imp 17675 17626
imp 8408 17676
all 17677
all 17678
spec 17641 112 17652
spec 17679 17 17680
spec 17673 5 17681
spec 17665 1 17682
mp 1023 17683 2909
mp 1026 17684 2909
mp 1029 17685 2909
mp 204 17660 17686
subst 6420 5 1 17687 6422
subst 5078 1 5 17688 5080
refl 17584
law 17690
subst 17594 5 1 17689 17691
= 1 17603
refl 1028
law 17694
subst 17693 1028 263 2909 17695
subst 14313 1028 17584 17692 17696
subst 17591 263 17584 17697 2909
mp 17585 17589 17698
mp 7965 2909 17699
intro 17700
gen 17701
mp 17583 2909 17702
intro 17703
dne 17704
mp 37 2909 17705
intro 17706
gen 17707
mp 1046 2909 17708
intro 17709
dne 17710
intro 17711
mp 1054 2909 2909
intro 17713
intro 17714
mp 1056 2909 17715
intro 17716
dne 17717
mp 1054 17712 17718
intro 17719
mp 779 2909 2909
intro 17721
intro 17722
mp 1056 2909 17723
intro 17724
dne 17725
mp 779 17720 17726
intro 17727
mp 1057 17728 2909
intro 17729
mp 1047 2909 2909
intro 17731
intro 17732
mp 1049 2909 17733
intro 17734
dne 17735
mp 1047 17730 17736
intro 17737
mp 1042 2909 2909
intro 17739
intro 17740
mp 1049 2909 17741
intro 17742
dne 17743
mp 1042 17738 17744
intro 17745
mp 1050 17746 2909
intro 17747
intro 17748
gen 17749
gen 17750
gen 17751
gen 17752
mp 1063 17581 17753
intro 17754
s 17590
+ 17756 1
= 17757 17590
imp 17758 89
all 17759
imp 17760 89
spec 181 1025 2909
+ 17603 1
= 17763 17590
imp 17764 89
all 17765
imp 17766 89
= 17757 17603
imp 17768 89
all 17769
imp 17770 89
+ 11676 263
s 17772
+ 17773 1
+ 11672 127
= 17774 17775
imp 17776 89
all 17777
imp 17778 89
+ 17775 1
= 17780 5
imp 17781 89
all 17782
imp 17783 89
= 17774 5
imp 17785 89
all 17786
imp 17787 89
imp 17784 17788
imp 17779 17789
* 509 127
+ 17791 426
s 17792
+ 17793 1
= 17794 17
imp 17795 89
all 17796
imp 17797 89
= 17794 5
imp 17799 89
all 17800
imp 17801 89
imp 108 17802
imp 17798 17803
all 17804
s 1025
spec 125 17806 2909
spec 17805 1028 17807
spec 17790 1025 17808
+ 11673 348
+ 17810 1
= 17811 17603
imp 17812 89
all 17813
imp 17814 89
= 17757 17810
imp 17816 89
all 17817
imp 17818 89
+ 11676 427
= 17774 17820
imp 17821 89
all 17822
imp 17823 89
+ 17820 1
= 17825 5
imp 17826 89
all 17827
imp 17828 89
imp 17829 17788
imp 17824 17830
+ 1024 387
spec 17805 17832 17807
spec 17831 1028 17833
+ 11673 387
+ 17835 1
= 17836 17810
imp 17837 89
all 17838
imp 17839 89
= 17757 17835
imp 17841 89
all 17842
imp 17843 89
+ 11676 348
= 17774 17845
imp 17846 89
all 17847
imp 17848 89
+ 17845 1
= 17850 5
imp 17851 89
all 17852
imp 17853 89
imp 17854 17788
imp 17849 17855
+ 1024 256
spec 17805 17857 17807
spec 17856 17832 17858
= 17806 17857
= 17756 1
imp 17861 17788
spec 110 17806 2909
spec 17862 17857 17863
= 1 17835
addS 1024 112
law 17866
refl 17857
law 17868
subst 17865 17857 17806 17867 17869
mp 17860 17864 17870
mp 17844 17859 17871
+ 11673 1
= 17873 11673
imp 17874 89
all 17875
imp 17876 89
+ 11676 1
= 17878 11676
imp 17879 89
all 17880
imp 17881 89
+ 11676 5
= 17850 17883
imp 17884 89
all 17885
imp 17886 89
imp 7978 17887
imp 17882 17888
+ 17791 1
= 17890 17791
imp 17891 89
all 17892
imp 17893 89
+ 17791 17
+ 17895 1
+ 17791 5
= 17896 17897
imp 17898 89
all 17899
imp 17900 89
imp 108 17901
imp 17894 17902
all 17903
+ 6554 1
= 17905 112
imp 17906 89
all 17907
imp 17908 89
+ 6554 17
+ 17910 1
= 17911 135
imp 17912 89
all 17913
imp 17914 89
imp 108 17915
imp 17909 17916
all 17917
all 17918
spec 144 1024 2909
spec 17919 1024 17920
spec 17904 256 17921
spec 17889 387 17922
spec 92 1024 2909
mp 17877 17923 17924
mp 1023 17925 2909
mp 17840 17872 17926
mp 17819 17834 17927
+ 1605 1
= 17929 17603
imp 17930 89
all 17931
imp 17932 89
= 17811 1605
imp 17934 89
all 17935
imp 17936 89
= 17825 11672
imp 17938 89
all 17939
imp 17940 89
+ 11672 1
= 17942 5
imp 17943 89
all 17944
imp 17945 89
imp 17946 17829
imp 17941 17947
+ 17791 509
+ 17949 1
= 17950 17
imp 17951 89
all 17952
imp 17953 89
= 17950 5
imp 17955 89
all 17956
imp 17957 89
imp 108 17958
imp 17954 17959
all 17960
spec 125 17832 2909
spec 17961 1027 17962
spec 17948 1028 17963
* 348 168
+ 17965 1
= 17966 1605
imp 17967 89
all 17968
imp 17969 89
= 17811 17965
imp 17971 89
all 17972
imp 17973 89
* 427 256
= 17825 17975
imp 17976 89
all 17977
imp 17978 89
+ 17975 1
= 17980 5
imp 17981 89
all 17982
imp 17983 89
imp 17984 17829
imp 17979 17985
* 387 6
spec 17961 17987 17962
spec 17986 1027 17988
= 17832 17987
= 17810 1
imp 17991 17829
spec 110 17832 2909
spec 17992 17987 17993
= 1 17965
mulS 387 5
law 17996
refl 17987
law 17998
subst 17995 17987 17832 17997 17999
mp 17990 17994 18000
mp 17974 17989 18001
= 17980 428
imp 18003 89
all 18004
imp 18005 89
imp 6155 18006
imp 15085 18007
= 1333 509
imp 18009 89
all 18010
imp 18011 89
+ 10525 1
= 18013 510
imp 18014 89
all 18015
imp 18016 89
imp 108 18017
imp 18012 18018
all 18019
+ 5361 1
= 18021 148
imp 18022 89
all 18023
imp 18024 89
imp 108 18025
imp 7700 18026
all 18027
all 18028
spec 157 387 2909
spec 18029 387 18030
spec 18020 6 18031
spec 18008 1 18032
mp 15081 18033 15119
mp 186 18034 2909
mp 17970 18002 18035
mp 17937 17964 18036
= 1028 1028
spec 17931 17 2909
mp 18038 18039 17695
intro 18040
mp 17933 18037 18041
mp 17815 17928 18042
mp 17771 17809 18043
= 1028 1025
= 17603 1
imp 18046 17784
spec 110 1028 2909
spec 18047 1025 18048
= 1 17590
refl 1025
law 18051
subst 18050 1025 263 2909 18052
subst 18046 263 1025 18053 2909
mp 18045 18049 18054
mp 17767 18044 18055
mp 17761 17762 18056
intro 18057
mp 186 18058 15293
intro 18059
dne 18060
intro 18061
intro 18062
intro 18063
gen 18064
gen 18065
gen 18066
gen 18067
gen 18068
gen 18069
mp 1038 17755 18070
intro 18071
imp 5078 89
spec 209 5 5028
imp 765 757
spec 206 5 2909
spec 18075 1 18076
mp 200 18077 2909
mp 204 18074 18078
imp 6382 121
spec 110 5 2909
spec 18080 1 18081
subst 5078 1 5 2909 5080
mp 104 18082 18083
mp 108 2909 18084
intro 18085
mp 18073 18079 18086
intro 18087
gen 18088
gen 18089
mp 1019 18072 18090
intro 18091
+ 5 316
= 18093 127
spec 7200 316 2909
* 5 258
+ 17 18096
= 18097 1
= 25 42
spec 15 5 2909
spec 18099 316 18100
subst 18098 317 127 17556 18101
mp 18094 18095 18102
intro 18103
mp 7202 2909 18104
intro 18105
gen 18106
mp 320 17551 18107
intro 18108
dne 18109
intro 18110
gen 18111
gen 18112
gen 18113
gen 18114
mp 1016 18092 18115
intro 18116
* 6 263
s 18118
* 18119 1
* 4635 17
s 18121
= 18120 18122
imp 18123 89
all 18124
imp 18125 89
imp 8846 18126
all 18127
imp 18128 89
all 18129
imp 204 844
imp 722 18131
all 18132
* 6 426
s 18134
* 18135 1
* 4545 17
s 18137
= 18136 18138
imp 18139 89
all 18140
imp 18141 89
imp 899 18142
all 18143
imp 18144 89
all 18145
imp 18146 89
imp 18133 18147
imp 836 18148
spec 916 17 2909
spec 18149 5 18150
mp 954 18151 2909
mp 961 18152 2909
= 5 4834
imp 18154 89
all 18155
imp 18156 89
imp 18157 89
imp 4833 18158
imp 18159 89
imp 1153 16553
imp 1138 18161
all 18162
all 18163
imp 18164 89
imp 18160 18165
imp 18166 89
imp 18167 89
all 18168
imp 18169 89
s 17553
* 257 263
+ 18172 17
* 18171 18173
+ 263 18174
= 18175 265
imp 18176 89
all 18177
imp 18178 89
imp 18179 89
imp 262 18180
imp 18181 89
* 4733 112
s 18183
* 4732 508
+ 18185 127
* 18184 18186
+ 508 18187
= 18188 980
imp 18189 89
all 18190
imp 18191 89
imp 18192 89
imp 978 18193
imp 18194 89
imp 987 18195
imp 972 18196
all 18197
all 18198
imp 18199 89
imp 18182 18200
imp 18201 89
s 794
* 310 127
+ 18204 5
* 18203 18205
+ 127 18206
spec 18168 18207 2909
= 25 257
imp 18209 89
all 18210
imp 18211 89
imp 121 6391
spec 175 5 2909
spec 18213 310 18214
= 128 257
imp 18216 89
all 18217
imp 18218 89
imp 16353 121
imp 2985 18220
= 128 17
imp 18222 89
all 18223
imp 18224 89
imp 108 1091
imp 18225 18226
all 18227
spec 125 5 2909
spec 18228 112 18229
spec 18221 310 18230
mp 7169 18231 2909
+ 4503 1
= 18233 257
imp 18234 89
all 18235
imp 18236 89
= 128 4503
imp 18238 89
all 18239
imp 18240 89
* 51 263
= 282 18242
imp 18243 89
all 18244
imp 18245 89
+ 18242 1
= 18247 5
imp 18248 89
all 18249
imp 18250 89
imp 18251 16353
imp 18246 18252
= 1340 17
imp 18254 89
all 18255
imp 18256 89
imp 108 16360
imp 18257 18258
all 18259
spec 125 112 2909
spec 18260 4480 18261
spec 18253 310 18262
= 112 4480
imp 9462 16353
spec 110 112 2909
spec 18265 4480 18266
= 1 4503
spec 56 112 2909
refl 4480
law 18270
subst 18268 4480 112 18269 18271
mp 18264 18267 18272
mp 18241 18263 18273
= 18247 1024
imp 18275 89
all 18276
imp 18277 89
imp 16353 18278
imp 10387 18279
= 231 348
imp 18281 89
all 18282
imp 18283 89
+ 4518 1
= 18285 1605
imp 18286 89
all 18287
imp 18288 89
imp 108 18289
imp 18284 18290
all 18291
= 18285 148
imp 18293 89
all 18294
imp 18295 89
imp 108 18296
imp 954 18297
all 18298
all 18299
spec 157 51 2909
spec 18300 168 18301
spec 18292 112 18302
spec 18280 112 18303
mp 10383 18304 10396
spec 92 112 2909
mp 8679 18305 18306
mp 18237 18274 18307
mp 18219 18232 18308
mp 18212 18215 18309
mp 262 2909 18310
* 1 18205
+ 18312 127
* 18313 311
+ 18314 5
= 18207 18315
spec 18177 18313 2909
s 931
* 18318 18173
+ 263 18319
* 1 18173
+ 18321 263
* 18322 258
+ 18323 17
= 18320 18324
s 17427
* 4634 426
+ 18327 5
* 18326 18328
+ 426 18329
* 1 18328
+ 18331 426
* 18332 4635
+ 18333 5
= 18330 18334
all 18335
s 17446
* 4732 17
+ 18338 5
* 18337 18339
+ 17 18340
* 1 18339
+ 18342 17
* 18343 4733
+ 18344 5
= 18341 18345
all 18346
all 18347
spec 929 310 2909
spec 18348 127 18349
spec 18336 5 18350
spec 18325 1 18351
mp 18316 18317 18352
intro 18353
mp 18179 18311 18354
intro 18355
mp 18182 2909 18356
= 17493 18187
imp 18358 89
all 18359
imp 18360 89
* 4590 1
= 18362 5
imp 18363 89
all 18364
imp 18365 89
= 5195 4596
imp 18367 89
all 18368
imp 18369 89
imp 18370 89
imp 4594 18371
imp 18372 89
imp 18366 18373
imp 4603 18374
+ 18327 112
* 18122 18376
= 169 16141
imp 18378 89
all 18379
imp 18380 89
+ 16146 17
= 273 18382
imp 18383 89
all 18384
imp 18385 89
imp 18386 89
imp 18381 18387
imp 18388 89
* 16141 1
= 18390 5
imp 18391 89
all 18392
imp 18393 89
+ 273 5
= 18395 18382
imp 18396 89
all 18397
imp 18398 89
imp 18399 89
imp 18381 18400
imp 18401 89
imp 18394 18402
imp 18389 18403
all 18404
= 169 16680
imp 18406 89
all 18407
imp 18408 89
+ 16685 17
= 600 18410
imp 18411 89
all 18412
imp 18413 89
imp 18414 89
imp 18409 18415
imp 18416 89
* 16680 1
= 18418 5
imp 18419 89
all 18420
imp 18421 89
+ 600 5
= 18423 18410
imp 18424 89
all 18425
imp 18426 89
imp 18427 89
imp 18409 18428
imp 18429 89
imp 18422 18430
imp 18417 18431
all 18432
all 18433
= 389 265
imp 18435 89
all 18436
imp 18437 89
imp 18438 89
imp 262 18439
imp 18440 89
+ 389 5
= 18442 265
imp 18443 89
all 18444
imp 18445 89
imp 18446 89
imp 262 18447
imp 18448 89
imp 935 18449
imp 18441 18450
all 18451
all 18452
all 18453
spec 949 426 2909
spec 18454 263 18455
spec 18434 5 18456
spec 18405 1 18457
spec 18375 18377 18458
mp 987 18459 2909
= 17493 18184
imp 18461 89
all 18462
imp 18463 89
* 427 508
s 18465
* 18466 127
s 18467
= 18362 18468
imp 18469 89
all 18470
imp 18471 89
* 18468 5
= 18362 18473
imp 18474 89
all 18475
imp 18476 89
imp 18472 18477
= 18390 17
imp 18479 89
all 18480
imp 18481 89
= 18390 69
imp 18483 89
all 18484
imp 18485 89
imp 18482 18486
all 18487
spec 742 18119 2909
spec 18488 18122 18489
spec 18478 18376 18490
* 6 508
s 18492
* 18493 1
= 18494 18468
imp 18495 89
all 18496
imp 18497 89
imp 2357 18498
spec 18499 5 2909
mp 972 18500 2909
mp 18464 18491 18501
mp 18361 18460 18502
intro 18503
intro 18504
gen 18505
gen 18506
mp 18199 18357 18507
intro 18508
mp 18202 18208 18509
intro 18510
mp 18170 2909 18511
intro 18512
gen 18513
mp 18130 18153 18514
intro 18515
dne 18516
intro 18517
intro 18518
intro 18519
gen 18520
gen 18521
gen 18522
gen 18523
mp 1011 18117 18524
intro 18525
mp 262 2909 2909
intro 18527
intro 18528
mp 271 2909 18529
intro 18530
dne 18531
mp 262 2909 18532
mp 269 2909 2909
intro 18534
intro 18535
mp 271 2909 18536
intro 18537
dne 18538
+ 426 17
= 18540 4834
imp 18541 89
all 18542
imp 18543 89
= 17427 17
imp 18545 89
all 18546
+ 4738 127
= 1695 18548
imp 18549 89
all 18550
imp 18551 89
* 8 4635
+ 18553 112
= 18540 18554
spec 18550 8 2909
* 18 4733
+ 18557 127
= 16606 18558
* 5 4635
+ 18560 112
subst 4542 426 18561 2909 14273
* 17 4733
+ 18563 127
+ 18564 1
= 18565 18558
* 4733 5
= 1 18567
refl 17427
law 18569
subst 18568 17427 17 2909 18570
subst 7989 17 17427 18571 7991
+ 18564 18567
= 18573 1
* 1 12338
+ 2254 112
+ 12339 18576
+ 5 18577
+ 12863 18578
+ 18575 18579
+ 1 18580
= 1 18558
= 18558 1
+ 12339 2254
+ 5 18584
+ 12863 18585
+ 18575 18586
+ 1 18587
+ 18588 112
+ 12358 9489
+ 17 18590
+ 5684 18591
+ 13569 18592
+ 5 18593
+ 18594 127
= 18595 1
+ 18587 112
+ 1 18597
+ 18593 127
+ 5 18599
= 18600 8
= 18599 1
+ 18586 112
+ 18575 18603
+ 18592 127
+ 13569 18605
+ 13569 1
= 18606 18607
= 18605 1
+ 18585 112
+ 12863 18610
+ 18591 127
+ 5684 18612
+ 5684 1
= 18613 18614
= 18612 1
+ 18584 112
+ 5 18617
+ 18590 127
+ 17 18619
= 18620 25
+ 18590 1
+ 9489 1
+ 12358 18623
= 18622 18624
+ 12493 5
+ 18626 1
+ 12493 8
= 18627 18628
all 18629
spec 23 12339 2909
spec 18630 2254 18631
spec 18625 112 18632
refl 18618
law 18634
subst 18621 18617 18577 18633 18635
+ 18591 1
+ 17 18622
= 18637 18638
+ 112 8
= 159 18640
all 18641
spec 23 5 2909
spec 18642 18584 18643
spec 18639 112 18644
subst 18616 18618 18578 18636 18645
refl 18611
law 18647
subst 18615 18610 18578 18646 18648
+ 18592 1
+ 5684 18637
= 18650 18651
+ 10234 5
+ 18653 1
+ 10234 8
= 18654 18655
all 18656
spec 23 12863 2909
spec 18657 18585 18658
spec 18652 112 18659
subst 18609 18611 18579 18649 18660
refl 18604
law 18662
subst 18608 18603 18579 18661 18663
+ 18593 1
+ 13569 18650
= 18665 18666
+ 13576 5
+ 18668 1
+ 13576 8
= 18669 18670
all 18671
spec 23 18575 2909
spec 18672 18586 18673
spec 18667 112 18674
subst 18602 18604 18580 18664 18675
refl 18598
law 18677
subst 18601 18597 18580 18676 18678
+ 18594 1
+ 5 18665
= 18680 18681
spec 23 1 2909
spec 22 18587 18683
spec 18682 112 18684
subst 18596 18598 18581 18679 18685
= 18558 14431
= 18557 1
+ 12338 263
+ 51 18689
* 13 18690
+ 5 17
+ 12331 426
+ 51 18693
* 18692 18694
= 18695 1
+ 18575 12863
+ 1 18697
+ 18698 18585
+ 13569 5684
+ 5 18700
+ 18701 18591
= 18702 1
+ 18697 18585
+ 1 18704
+ 18700 18591
+ 5 18706
= 18707 8
+ 18700 1
+ 13569 18614
= 18709 18710
spec 18672 12863 18673
spec 18711 18585 18712
refl 18705
law 18714
subst 18708 18704 18587 18713 18715
+ 18701 1
+ 5 18709
= 18717 18718
spec 22 18697 18683
spec 18719 18585 18720
subst 18703 18705 18588 18716 18721
* 1 18690
* 5 18690
+ 18723 18724
* 5 18694
* 17 18694
+ 18726 18727
= 18728 1
+ 18698 18724
+ 18701 18727
= 18731 18717
= 18727 1
* 5 18689
+ 9330 18734
* 17 51
* 17 18693
+ 18736 18737
= 18738 1
+ 5 18734
+ 17 18737
= 18741 25
+ 12331 1
* 17 18743
+ 12358 70
= 18744 18745
spec 13517 12338 13518
spec 18746 263 18747
refl 18740
law 18749
subst 18742 18734 18584 18748 18750
+ 1 18737
= 18738 18752
spec 53 5 2909
refl 18735
law 18755
subst 18753 9330 5 18754 18756
subst 18739 18740 18585 18751 18757
* 17 231
+ 18736 70
= 18759 18760
spec 13517 51 13518
spec 18761 18689 18762
subst 18733 18735 18585 18758 18763
refl 18730
law 18765
subst 18732 18724 18585 18764 18766
+ 1 18727
= 18728 18768
= 18726 1
* 1 18689
+ 52 18771
* 5 18693
+ 9330 18773
= 18774 1
+ 1 18771
+ 5 18773
= 18777 8
* 5 18743
+ 13569 59
= 18779 18780
spec 74 1 2909
spec 73 12338 18782
spec 18781 263 18783
refl 18776
law 18785
subst 18778 18771 18697 18784 18786
+ 1 18773
= 18774 18788
refl 18772
law 18790
subst 18789 52 1 9333 18791
subst 18775 18776 18698 18787 18792
* 5 231
+ 9330 59
= 18794 18795
spec 73 51 18782
spec 18796 18689 18797
subst 18770 18772 18698 18793 18798
refl 18725
law 18800
subst 18769 18723 18698 18799 18801
subst 18729 18730 18699 18767 18802
* 18692 1
+ 59 70
= 18804 18805
spec 80 1 2909
spec 79 5 18807
spec 18806 18690 18808
subst 18696 18725 18699 18803 18809
subst 18696 18699 18588 18722 18810
* 13 4635
* 18692 4733
= 18813 18804
= 4733 1
+ 18689 51
+ 18693 51
= 18817 1
+ 12338 11473
+ 12331 231
+ 51 18743
= 18820 18821
+ 12360 8
+ 12360 1
+ 5 18824
= 18823 18825
all 18826
spec 34 12338 2909
spec 18827 51 18828
spec 18822 263 18829
+ 12338 11502
+ 12331 11368
= 18832 18743
refl 18831
law 18834
subst 18833 11502 11473 11505 18835
+ 18693 1
+ 12331 1340
= 18837 18838
+ 12360 5
+ 18840 1
= 18841 18823
all 18842
spec 23 12338 2909
spec 18843 263 18844
spec 18839 51 18845
subst 18818 18831 18819 18836 18846
subst 18818 18819 18690 18830 18847
s 18689
= 1 18817
+ 18689 0
s 18851
+ 18693 0
s 18853
= 18854 193
add0 18689
law 18856
refl 18852
law 18858
subst 18855 18851 18689 18857 18859
addS 18689 0
law 18861
subst 18818 18852 18849 18860 18862
refl 18816
law 18864
subst 18850 18816 18849 18863 18865
= 4733 193
= 4732 1
+ 51 127
* 18869 263
* 11473 426
= 18871 1
+ 263 12338
spec 11503 12338 11504
+ 18242 12338
* 51 426
+ 18876 12331
+ 1 12331
= 18877 18878
spec 56 263 2909
refl 18875
law 18881
subst 18879 18242 263 18880 18882
= 13524 13526
spec 11759 127 11760
spec 18884 263 18885
subst 18872 18875 18873 18883 18886
subst 18872 18873 18689 18874 18887
= 4732 9481
= 348 1
+ 127 51
spec 13978 51 13979
= 1 11502
= 11502 1
s 9166
= 11509 193
add0 127
law 18897
refl 18895
law 18899
subst 18896 9166 127 18898 18900
addS 127 0
law 18902
subst 18894 18895 387 18901 18903
refl 18891
law 18905
subst 18893 18891 387 18904 18906
subst 18890 18891 18869 18892 18907
refl 4634
law 18909
subst 18889 387 18869 18908 18910
subst 18868 18870 18689 18888 18911
refl 4635
law 18913
subst 18867 4634 18689 18912 18914
subst 18815 18849 18816 18866 18915
subst 18815 18816 18690 18848 18916
refl 18812
law 18918
subst 18814 4635 18690 18917 18919
= 18557 4738
spec 18099 1 18100
refl 18553
law 18923
subst 18921 8 13 18922 18924
subst 18688 18812 18691 18920 18925
subst 18688 18691 18588 18811 18926
refl 18554
law 18928
subst 18687 18553 18588 18927 18929
subst 18583 18589 18581 18686 18930
subst 18582 18554 18581 18931 18929
+ 18578 18698
+ 9489 127
+ 12358 18934
+ 17 18935
+ 18936 18701
= 18937 1
+ 12863 18577
+ 18575 18939
+ 1 18940
+ 5 18941
+ 5684 18935
+ 13569 18943
+ 5 18944
+ 17 18945
= 18946 1
+ 5 18940
+ 1 18948
+ 17 18944
+ 5 18950
= 18951 8
= 18950 1
+ 5 18939
+ 18575 18954
+ 17 18943
+ 13569 18956
= 18957 18607
+ 17 18614
+ 5684 25
= 18959 18960
+ 5 113
= 18640 18962
all 18963
spec 34 5 2909
spec 18964 12863 18965
spec 18961 18577 18966
refl 18955
law 18968
subst 18958 18954 18579 18967 18969
+ 17 18607
+ 13569 25
= 18971 18972
spec 18964 18575 18965
spec 18973 18939 18974
subst 18953 18955 18580 18970 18975
refl 18949
law 18977
subst 18952 18948 18580 18976 18978
spec 18964 1 18965
spec 32 18940 18980
subst 18947 18949 18581 18979 18981
+ 18577 18698
+ 5 18983
+ 18935 18701
+ 17 18985
= 18986 25
= 18985 1
+ 12863 18576
+ 18575 18989
+ 1 18990
+ 12339 18991
+ 5684 18934
+ 13569 18993
+ 5 18994
+ 12358 18995
= 18996 1
+ 12339 18990
+ 1 18998
+ 12358 18994
+ 5 19000
= 19001 8
= 19000 1
+ 12339 18989
+ 18575 19004
+ 12358 18993
+ 13569 19006
= 19007 18607
+ 12358 18614
+ 12358 1
+ 5684 19010
= 19009 19011
+ 12493 1
+ 5 19013
= 18628 19014
all 19015
spec 34 12339 2909
spec 19016 12863 19017
spec 19012 18576 19018
refl 19005
law 19020
subst 19008 19004 18939 19019 19021
+ 12358 18607
+ 13569 19010
= 19023 19024
spec 19016 18575 19017
spec 19025 18989 19026
subst 19003 19005 18940 19022 19027
refl 18999
law 19029
subst 19002 18998 18940 19028 19030
+ 12358 8
+ 5 19010
= 19032 19033
spec 19016 1 19017
spec 19034 18990 19035
subst 18997 18999 18941 19031 19036
+ 18576 18698
+ 12339 19038
+ 18934 18701
+ 12358 19040
= 19041 19010
= 19040 1
+ 12863 112
+ 18575 19044
+ 1 19045
+ 2254 19046
+ 5684 127
+ 13569 19048
+ 5 19049
+ 9489 19050
= 19051 1
+ 2254 19045
+ 1 19053
+ 9489 19049
+ 5 19055
= 19056 8
= 19055 1
+ 2254 19044
+ 18575 19059
+ 9489 19048
+ 13569 19061
= 19062 18607
+ 9489 18614
+ 5684 18623
= 19064 19065
+ 5822 8
+ 5 11803
= 19067 19068
all 19069
spec 34 2254 2909
spec 19070 12863 19071
spec 19066 112 19072
refl 19060
law 19074
subst 19063 19059 18989 19073 19075
+ 9489 18607
+ 13569 18623
= 19077 19078
spec 19070 18575 19071
spec 19079 19044 19080
subst 19058 19060 18990 19076 19081
refl 19054
law 19083
subst 19057 19053 18990 19082 19084
+ 9489 8
+ 5 18623
= 19086 19087
spec 19070 1 19071
spec 19088 19045 19089
subst 19052 19054 18991 19085 19090
+ 112 18698
+ 2254 19092
+ 127 18701
+ 9489 19094
= 19095 18623
= 19094 1
+ 112 18697
+ 1 19098
+ 127 18700
+ 5 19100
= 19101 8
= 19100 1
+ 112 12863
+ 18575 19104
+ 127 5684
+ 13569 19106
= 19107 18607
= 128 14431
spec 15 112 2909
spec 19109 12863 19110
refl 19105
law 19112
subst 19108 19104 19044 19111 19113
+ 127 18607
+ 13569 128
= 19115 19116
+ 263 8
+ 5 282
= 19118 19119
all 19120
spec 34 112 2909
spec 19121 18575 19122
spec 19117 12863 19123
subst 19103 19105 19045 19114 19124
refl 19099
law 19126
subst 19102 19098 19045 19125 19127
+ 5 128
= 11831 19129
spec 19121 1 19122
spec 19130 18697 19131
subst 19097 19099 19046 19128 19132
refl 19093
law 19134
subst 19096 19092 19046 19133 19135
+ 18934 1
+ 9489 128
= 19137 19138
+ 5822 5
+ 19140 1
= 19141 19067
all 19142
spec 23 2254 2909
spec 19143 112 19144
spec 19139 18698 19145
subst 19043 19093 19047 19136 19146
subst 19043 19047 18991 19091 19147
refl 19039
law 19149
subst 19042 19038 18991 19148 19150
+ 18935 1
+ 12358 19137
= 19152 19153
spec 18630 18576 18631
spec 19154 18698 19155
subst 18988 19039 18992 19151 19156
subst 18988 18992 18941 19037 19157
refl 18984
law 19159
subst 18987 18983 18941 19158 19160
+ 18936 1
+ 17 19152
= 19162 19163
spec 18642 18577 18643
spec 19164 18698 19165
subst 18938 18984 18942 19161 19166
subst 18938 18942 18581 18982 19167
+ 18578 17427
+ 18936 18567
= 19170 19162
= 18567 1
* 18690 1
* 18694 5
= 19174 1
* 18689 1
+ 55 19176
* 18693 5
+ 237 19178
= 19179 1
+ 1 19176
+ 5 19178
= 19182 8
= 19178 1
* 12338 1
+ 19185 12871
* 12331 5
+ 19187 10240
= 19188 1
+ 18575 12871
+ 13569 10240
= 19191 18607
refl 19190
law 19193
subst 19192 12871 12863 12876 19194
= 19188 13533
= 19187 1
* 127 12863
* 263 5684
= 19199 1
* 12912 263
* 2254 1
* 5 12871
= 19202 19203
spec 85 127 12868
spec 19204 263 19205
* 12834 263
* 9500 426
= 19208 9481
= 12871 12863
spec 66 127 2909
spec 19210 1 19211
refl 19207
law 19213
subst 19209 12834 12912 19212 19214
= 1 19208
spec 13248 1 13249
spec 12818 263 19217
subst 19216 19207 19198 19218 19214
subst 19200 19207 19201 19215 19219
subst 19200 19201 18575 19206 19220
* 127 12871
* 263 10240
= 19223 12871
refl 19222
law 19225
subst 19224 12871 12863 12876 19226
spec 13743 1 13744
subst 19197 19222 19198 19227 19228
subst 19197 19198 18575 19221 19229
refl 19186
law 19231
subst 19196 19185 18575 19230 19232
subst 19189 19190 18697 19195 19233
* 18693 1
+ 13741 9454
= 19235 19236
* 18840 1
+ 13767 59
= 19238 19239
all 19240
spec 80 12338 2909
spec 19241 263 19242
spec 19237 1 19243
subst 19184 19186 18697 19234 19244
refl 19181
law 19246
subst 19183 19176 18697 19245 19247
+ 1 19178
= 19179 19249
refl 19177
law 19251
subst 19250 55 1 13535 19252
subst 19180 19181 18698 19248 19253
* 18694 1
+ 55 19235
= 19255 19256
spec 11759 18689 11760
spec 19257 1 19258
subst 19175 19177 18698 19254 19259
= 18567 64
subst 19261 4635 18690 18917 18570
subst 19172 19173 18698 19260 19262
refl 19169
law 19264
subst 19171 17427 18698 19263 19265
+ 1 18567
= 18573 19267
= 18564 1
= 18564 14431
= 18563 1
= 18563 70
refl 18560
law 19273
subst 19272 4635 18690 18917 19274
subst 19271 18724 18585 18764 19275
refl 18561
law 19277
subst 19270 18560 18585 19276 19278
subst 19269 18610 18578 18646 19279
+ 18561 17427
refl 19281
law 19282
subst 19268 18561 18578 19280 19283
subst 18574 19169 18933 19266 19284
subst 18574 18933 18581 19168 19285
subst 18574 18581 18554 18932 19286
subst 18566 17427 17 18572 19287
subst 18559 18561 426 18562 19288
mp 18555 18556 19289
intro 19290
mp 18552 2909 19291
intro 19292
gen 19293
mp 18547 2909 19294
intro 19295
dne 19296
mp 18544 2909 19297
intro 19298
gen 19299
mp 268 18539 19300
intro 19301
dne 19302
mp 940 18533 19303
intro 19304
intro 19305
intro 19306
gen 19307
gen 19308
gen 19309
gen 19310
gen 19311
mp 950 18526 19312
intro 19313
+ 14172 17
* 1121 19315
+ 112 19316
= 19317 1
* 1 9473
* 112 112
* 17 19320
* 1 19321
+ 17 9473
+ 5 19323
+ 19322 19324
+ 19319 19325
+ 12328 19326
+ 64 19327
* 5 19315
+ 19329 112
* 19330 387
+ 19331 17
= 1 19332
= 19332 1
+ 19322 19323
+ 19319 19335
+ 12328 19336
+ 64 19337
+ 19338 5
* 112 127
* 5 19340
* 127 127
* 112 19342
* 5 19343
+ 112 19340
+ 19344 19345
+ 19341 19346
+ 12369 19347
+ 9471 19348
+ 19349 17
= 19350 1
+ 19337 5
+ 64 19352
+ 19348 17
+ 9471 19354
= 19355 13087
= 19354 1
+ 19336 5
+ 12328 19358
+ 19347 17
+ 12369 19360
= 19361 12398
= 19360 1
+ 19335 5
+ 19319 19364
+ 19346 17
+ 19341 19366
+ 19341 1
= 19367 19368
= 19366 1
+ 19323 5
+ 19322 19371
+ 19345 17
+ 19344 19373
+ 19344 1
= 19374 19375
= 19373 1
+ 5 9473
+ 17 19378
+ 112 25
+ 17 113
= 19380 19381
all 19130
spec 34 17 2909
spec 19383 5 19384
spec 19382 9473 19385
+ 17 13065
+ 19340 17
+ 112 19388
= 19389 113
+ 19340 1
+ 1 19340
= 19391 19392
spec 15 9473 2909
spec 19393 5 19394
refl 19387
law 19396
subst 19390 13065 19378 19395 19397
+ 19345 1
+ 112 19391
= 19399 19400
spec 11833 9473 11834
spec 19401 5 19402
subst 19377 19387 19379 19398 19403
subst 19377 19379 19324 19386 19404
refl 19372
law 19406
subst 19376 19371 19324 19405 19407
+ 19346 1
+ 19344 19399
= 19409 19410
* 263 263
* 127 19412
* 17 19413
+ 19414 5
+ 19415 1
+ 19414 8
= 19416 19417
all 19418
spec 23 19322 2909
spec 19419 19323 19420
spec 19411 5 19421
subst 19370 19372 19325 19408 19422
refl 19365
law 19424
subst 19369 19364 19325 19423 19425
+ 19347 1
+ 19341 19409
= 19427 19428
* 17 12338
+ 19430 5
+ 19431 1
+ 19430 8
= 19432 19433
all 19434
spec 23 19319 2909
spec 19435 19335 19436
spec 19429 5 19437
subst 19363 19365 19326 19426 19438
refl 19359
law 19440
subst 19362 19358 19326 19439 19441
+ 19348 1
+ 12369 19427
= 19443 19444
spec 12773 19336 12774
spec 19445 5 19446
subst 19357 19359 19327 19442 19447
refl 19353
law 19449
subst 19356 19352 19327 19448 19450
+ 19349 1
+ 9471 19443
= 19452 19453
spec 13998 19337 13999
spec 19454 5 19455
subst 19351 19353 19328 19451 19456
= 19332 42
= 19331 1
+ 19319 17
+ 64 19460
+ 51 112
* 19461 19462
+ 19341 112
+ 9471 19464
* 19465 18869
= 19466 1
+ 64 12328
+ 19468 19336
+ 9471 12369
+ 19470 1
+ 9471 12398
= 19471 19472
spec 13998 12328 13999
spec 19473 19336 19474
* 64 19462
* 19460 19462
+ 19476 19477
* 9471 18869
* 19464 18869
+ 19479 19480
= 19481 1
+ 19468 19477
+ 19470 19480
= 19484 19471
= 19480 1
+ 19319 19322
+ 19487 19323
+ 19341 19344
+ 19489 1
+ 19341 19375
= 19490 19491
spec 19435 19322 19436
spec 19492 19323 19493
* 19319 19462
* 17 19462
+ 19495 19496
* 19341 18869
* 112 18869
+ 19498 19499
= 19500 1
+ 19487 19496
+ 19489 19499
= 19503 19490
= 19499 1
+ 18736 9473
* 112 51
+ 19507 19340
= 19508 19392
spec 53 17 2909
refl 19506
law 19511
subst 19509 18736 17 19510 19512
* 112 231
+ 19507 731
= 19514 19515
* 127 8
* 127 5
+ 19518 12834
= 19517 19519
all 19520
spec 74 17 2909
spec 19521 51 19522
spec 19516 112 19523
subst 19505 19506 19323 19513 19524
refl 19502
law 19526
subst 19504 19496 19323 19525 19527
+ 1 19499
= 19500 19529
= 19498 1
* 19319 51
* 19319 112
+ 19532 19533
* 19341 51
* 19341 127
+ 19535 19536
= 19537 1
+ 19319 19533
+ 19341 19536
= 19540 19368
= 19536 1
* 9473 112
* 1 19543
* 19340 127
* 5 19545
= 19546 59
* 19340 1
* 112 12834
= 19548 19549
* 19518 1
* 127 59
= 19551 19552
all 19553
spec 86 17 2909
spec 19554 112 19555
spec 19550 112 19556
refl 19544
law 19558
subst 19547 19543 19321 19557 19559
* 19341 1
* 5 19548
= 19561 19562
spec 85 9473 12868
spec 19563 112 19564
subst 19542 19544 19322 19560 19565
refl 19539
law 19567
subst 19541 19533 19322 19566 19568
+ 1 19536
= 19537 19570
spec 53 19319 2909
refl 19534
law 19573
subst 19571 19532 19319 19572 19574
subst 19538 19539 19487 19569 19575
* 19341 231
+ 19535 19561
= 19577 19578
* 19430 8
* 19430 5
* 19430 1
+ 19581 19582
= 19580 19583
all 19584
spec 74 19319 2909
spec 19585 51 19586
spec 19579 112 19587
subst 19531 19534 19487 19576 19588
refl 19497
law 19590
subst 19530 19495 19487 19589 19591
subst 19501 19502 19488 19528 19592
* 19464 1
+ 19561 731
= 19594 19595
* 19431 1
+ 19582 59
= 19597 19598
all 19599
spec 80 19319 2909
spec 19600 17 19601
spec 19596 19462 19602
subst 19486 19497 19488 19593 19603
subst 19486 19488 19336 19494 19604
refl 19483
law 19606
subst 19485 19477 19336 19605 19607
+ 1 19480
= 19481 19609
= 19479 1
* 64 51
+ 19612 13012
* 9471 51
+ 19614 13015
= 19615 1
+ 64 13012
+ 9471 13015
= 19618 13087
refl 19617
law 19620
subst 19619 13012 12328 13057 19621
+ 1 13015
= 19615 19623
spec 53 64 2909
refl 19613
law 19626
subst 19624 19612 64 19625 19627
subst 19616 19617 19468 19622 19628
* 9471 231
+ 19614 13053
= 19630 19631
spec 13958 51 13959
spec 19632 112 19633
subst 19611 19613 19468 19629 19634
refl 19478
law 19636
subst 19610 19476 19468 19635 19637
subst 19482 19483 19469 19608 19638
* 19465 1
+ 13053 19594
= 19640 19641
spec 13069 19460 13070
spec 19642 19462 19643
subst 19467 19478 19469 19639 19644
subst 19467 19469 19338 19475 19645
* 19461 256
* 19465 387
= 19648 19640
= 387 1
+ 112 51
spec 19109 51 19110
= 1 18891
= 18891 1
s 9097
= 18895 193
add0 112
law 19657
refl 19655
law 19659
subst 19656 9097 112 19658 19660
addS 112 0
law 19662
subst 19654 19655 256 19661 19663
refl 19651
law 19665
subst 19653 19651 256 19664 19666
subst 19650 19651 19462 19652 19667
refl 19647
law 19669
subst 19649 256 19462 19668 19670
* 1 387
= 19331 19672
= 19330 1
+ 64 19319
+ 19675 17
+ 9471 19341
+ 19677 1
+ 9471 19368
= 19678 19679
spec 13998 19319 13999
spec 19680 17 19681
= 19330 16606
= 19329 1
* 1 19378
* 5 25
+ 9471 59
= 19686 19687
spec 73 5 18782
spec 19688 9473 19689
= 19329 59
= 19315 1
= 19315 42
= 12834 12912
spec 66 112 2909
spec 19694 17 19695
refl 919
law 19697
subst 19693 825 9473 19696 19698
subst 19692 13065 19378 19395 19699
refl 922
law 19701
subst 19691 919 19378 19700 19702
subst 19684 19685 19675 19690 19703
refl 923
law 19705
subst 19683 922 19675 19704 19706
subst 19674 19676 19461 19682 19707
refl 924
law 19709
subst 19673 923 19461 19708 19710
subst 19459 19647 19463 19671 19711
subst 19459 19463 19338 19646 19712
refl 925
law 19714
subst 19458 924 19338 19713 19715
subst 19334 19339 19328 19457 19716
subst 19333 925 19328 19717 19715
+ 19322 19378
+ 19319 19719
+ 12328 19720
+ 64 19721
+ 17 19722
+ 17 19340
+ 19344 19724
+ 19341 19725
+ 12369 19726
+ 9471 19727
+ 112 19728
= 19729 1
+ 17 19721
+ 64 19731
+ 112 19727
+ 9471 19733
= 19734 13087
= 19733 1
+ 17 19720
+ 12328 19737
+ 112 19726
+ 12369 19739
= 19740 12398
= 19739 1
+ 17 19719
+ 19319 19743
+ 112 19725
+ 19341 19745
= 19746 19368
= 19745 1
+ 19322 19379
+ 112 19724
+ 19344 19750
= 19751 19375
refl 19749
law 19753
subst 19752 19379 19324 19386 19754
+ 112 19375
+ 19344 113
= 19756 19757
spec 19383 19322 19384
spec 19758 19378 19759
subst 19748 19749 19325 19755 19760
refl 19744
law 19762
subst 19747 19743 19325 19761 19763
+ 112 19368
+ 19341 113
= 19765 19766
spec 19383 19319 19384
spec 19767 19719 19768
subst 19742 19744 19326 19764 19769
refl 19738
law 19771
subst 19741 19737 19326 19770 19772
+ 112 12398
+ 12369 113
= 19774 19775
spec 19383 12328 19384
spec 19776 19720 19777
subst 19736 19738 19327 19773 19778
refl 19732
law 19780
subst 19735 19731 19327 19779 19781
+ 112 13087
+ 9471 113
= 19783 19784
spec 19383 64 19384
spec 19785 19721 19786
subst 19730 19732 19328 19782 19787
= 19317 113
= 19316 1
+ 1 9504
+ 51 19791
* 19792 19378
+ 5 6722
+ 51 19794
* 19795 19724
= 19796 1
+ 12328 19487
+ 64 19798
+ 19378 19799
+ 12369 19489
+ 9471 19801
+ 19724 19802
= 19803 1
+ 19322 9473
+ 19319 19805
+ 12328 19806
+ 64 19807
+ 5 19808
+ 19344 19340
+ 19341 19810
+ 12369 19811
+ 9471 19812
+ 17 19813
= 19814 1
+ 5 19807
+ 64 19816
+ 17 19812
+ 9471 19818
= 19819 13087
= 19818 1
+ 5 19806
+ 12328 19822
+ 17 19811
+ 12369 19824
= 19825 12398
= 19824 1
+ 5 19805
+ 19319 19828
+ 17 19810
+ 19341 19830
= 19831 19368
+ 17 19375
+ 19344 25
= 19833 19834
spec 18964 19322 18965
spec 19835 9473 19836
refl 19829
law 19838
subst 19832 19828 19719 19837 19839
+ 17 19368
+ 19341 25
= 19841 19842
spec 18964 19319 18965
spec 19843 19805 19844
subst 19827 19829 19720 19840 19845
refl 19823
law 19847
subst 19826 19822 19720 19846 19848
+ 17 12398
+ 12369 25
= 19850 19851
spec 18964 12328 18965
spec 19852 19806 19853
subst 19821 19823 19721 19849 19854
refl 19817
law 19856
subst 19820 19816 19721 19855 19857
+ 17 13087
+ 9471 25
= 19859 19860
spec 18964 64 18965
spec 19861 19807 19862
subst 19815 19817 19722 19858 19863
+ 9473 19799
+ 5 19865
+ 19340 19802
+ 17 19867
= 19868 25
= 19867 1
+ 9473 19798
+ 64 19871
+ 19340 19801
+ 9471 19873
= 19874 13087
= 19873 1
+ 9473 19487
+ 12328 19877
+ 19340 19489
+ 12369 19879
= 19880 12398
= 19879 1
+ 9473 19322
+ 19319 19883
+ 19340 19344
+ 19341 19885
= 19886 19368
spec 19393 19322 19394
refl 19884
law 19889
subst 19887 19883 19805 19888 19890
+ 19340 19368
+ 19341 19391
= 19892 19893
+ 12338 8
+ 12338 1
+ 5 19896
= 19895 19897
all 19898
spec 34 9473 2909
spec 19899 19319 19900
spec 19894 19322 19901
subst 19882 19884 19806 19891 19902
refl 19878
law 19904
subst 19881 19877 19806 19903 19905
+ 19340 12398
+ 12369 19391
= 19907 19908
spec 19899 12328 19900
spec 19909 19487 19910
subst 19876 19878 19807 19906 19911
refl 19872
law 19913
subst 19875 19871 19807 19912 19914
+ 19340 13087
+ 9471 19391
= 19916 19917
spec 19899 64 19900
spec 19918 19798 19919
subst 19870 19872 19808 19915 19920
refl 19866
law 19922
subst 19869 19865 19808 19921 19923
+ 19724 1
+ 17 19391
= 19925 19926
spec 18642 9473 18643
spec 19927 19799 19928
subst 19804 19866 19809 19924 19929
subst 19804 19809 19722 19864 19930
* 51 19378
* 19791 19378
+ 19932 19933
* 51 19724
* 19794 19724
+ 19935 19936
= 19937 1
+ 19378 19933
+ 19724 19936
= 19940 19925
= 19936 1
+ 12328 19322
+ 19675 19943
+ 12369 19344
+ 19677 19945
= 19946 1
+ 19319 19943
+ 64 19948
+ 19341 19945
+ 9471 19950
= 19951 13087
+ 19341 12398
+ 12369 19368
= 19953 19954
+ 19430 1
+ 5 19956
= 19433 19957
all 19958
spec 34 19319 2909
spec 19959 12328 19960
spec 19955 19322 19961
refl 19949
law 19963
subst 19952 19948 19798 19962 19964
spec 19680 19943 19681
subst 19947 19949 19799 19965 19966
* 9504 19378
+ 19685 19968
* 5 19724
* 6722 19724
+ 19970 19971
= 19972 1
+ 19675 19968
+ 19677 19971
= 19975 19678
= 19971 1
* 9504 5
* 9504 9473
+ 19978 19979
* 6722 17
* 6722 19340
+ 19981 19982
= 19983 1
+ 12328 19979
+ 12369 19982
= 19986 12398
= 19982 1
* 112 9473
* 1 19989
* 127 19340
* 5 19991
= 19992 59
= 19991 1
* 825 112
* 14172 127
= 19996 12912
refl 19995
law 19998
subst 19997 825 9473 19696 19999
= 1 19996
* 14172 1
* 127 731
= 20002 20003
spec 12819 17 12820
spec 20004 112 20005
subst 20001 19995 19989 20006 19999
subst 19994 19995 19543 20000 20007
subst 19994 19543 19321 19557 20008
refl 19990
law 20010
subst 19993 19989 19321 20009 20011
* 6722 1
* 5 12834
= 20013 20014
spec 85 112 12868
spec 20015 9473 20016
subst 19988 19990 19322 20012 20017
refl 19985
law 20019
subst 19987 19979 19322 20018 20020
+ 1 19982
= 19983 20022
= 19981 1
* 1 148
* 5 146
= 20026 59
spec 19694 5 19695
refl 20025
law 20029
subst 20027 148 6781 20028 20030
spec 20015 5 20016
subst 20024 20025 12328 20031 20032
refl 19980
law 20034
subst 20023 19978 12328 20033 20035
subst 19984 19985 19943 20021 20036
* 6722 25
+ 19981 20013
= 20038 20039
* 9466 8
* 9466 5
* 9466 1
+ 20042 20043
= 20041 20044
all 20045
spec 74 9504 2909
spec 20046 5 20047
spec 20040 9473 20048
subst 19977 19980 19943 20037 20049
refl 19974
law 20051
subst 19976 19968 19943 20050 20052
+ 1 19971
= 19972 20054
refl 19969
law 20056
subst 20055 19685 19675 19690 20057
subst 19973 19974 19944 20053 20058
* 19794 1
+ 59 20013
= 20060 20061
spec 79 9504 18807
spec 20062 19378 20063
subst 19942 19969 19944 20059 20064
subst 19942 19944 19799 19967 20065
refl 19939
law 20067
subst 19941 19933 19799 20066 20068
+ 1 19936
= 19937 20070
= 19935 1
* 51 9473
+ 237 20073
* 51 19340
+ 4518 20075
= 20076 1
+ 5 20073
+ 17 20075
= 20079 25
spec 56 9473 2909
refl 20078
law 20082
subst 20080 20073 9473 20081 20083
+ 1 20075
= 20076 20085
refl 20074
law 20087
subst 20086 237 5 13154 20088
subst 20077 20078 19378 20084 20089
* 51 25
+ 4518 55
= 20091 20092
spec 12989 5 12990
spec 20093 9473 20094
subst 20072 20074 19378 20090 20095
refl 19934
law 20097
subst 20071 19932 19378 20096 20098
subst 19938 19939 19800 20069 20099
* 19795 1
+ 55 20060
= 20101 20102
spec 11759 19791 11760
spec 20103 19378 20104
subst 19797 19934 19800 20100 20105
subst 19797 19800 19722 19931 20106
* 19792 919
* 19795 19315
= 20109 20101
refl 20108
law 20111
subst 20110 919 19378 19700 20112
* 1 19315
= 19316 20114
= 1121 1
+ 19791 51
+ 19794 51
= 20118 1
+ 51 9504
+ 1 20120
+ 5 231
= 20122 11400
spec 34 1 2909
spec 33 51 20124
spec 20123 9504 20125
+ 9504 51
+ 1 20127
+ 6722 51
+ 5 20129
= 20130 8
+ 6722 1
+ 1 6722
= 20132 20133
spec 15 9504 2909
spec 20134 51 20135
refl 20128
law 20137
subst 20131 20127 20120 20136 20138
+ 19794 1
+ 5 20132
= 20140 20141
spec 22 9504 18683
spec 20142 51 20143
subst 20119 20128 20121 20139 20144
subst 20119 20121 19792 20126 20145
s 19791
= 1 20118
+ 19791 0
s 20149
+ 19794 0
s 20151
= 20152 193
add0 19791
law 20154
refl 20150
law 20156
subst 20153 20149 19791 20155 20157
addS 19791 0
law 20159
subst 20119 20150 20147 20158 20160
refl 20117
law 20162
subst 20148 20117 20147 20161 20163
= 1121 193
= 1024 1
* 19462 1
* 18869 5
= 20168 1
+ 55 731
+ 237 19518
= 20171 1
+ 1 731
+ 5 19518
= 20174 8
spec 19694 1 19695
refl 20173
law 20177
subst 20175 731 9504 20176 20178
+ 1 19518
= 20171 20180
refl 20170
law 20182
subst 20181 55 1 13535 20183
subst 20172 20173 19791 20179 20184
* 18869 1
+ 55 12834
= 20186 20187
spec 11759 112 11760
spec 20188 1 20189
subst 20169 20170 19791 20185 20190
= 1024 64
refl 780
law 20193
subst 20192 256 19462 19668 20194
subst 20166 20167 19791 20191 20195
refl 918
law 20197
subst 20165 780 19791 20196 20198
subst 20116 20147 20117 20164 20199
subst 20116 20117 19792 20146 20200
refl 920
law 20202
subst 20115 918 19792 20201 20203
subst 19790 20108 19793 20113 20204
subst 19790 19793 19722 20107 20205
refl 921
law 20207
subst 19789 920 19722 20206 20208
subst 19318 19723 19328 19788 20209
subst 19318 19328 925 19718 20210
gen 20211
gen 20212
gen 20213
gen 20214
mp 930 19314 20215
intro 20216
imp 899 18126
all 20218
imp 20219 89
all 20220
imp 20221 89
imp 204 20222
all 20223
spec 20223 1 2909
spec 92 1 2909
mp 92 20225 20226
intro 20227
imp 779 18126
all 20229
imp 20230 89
all 20231
imp 20232 89
imp 855 20233
imp 20223 20234
all 20235
imp 255 908
all 20237
imp 20238 89
all 20239
imp 20240 89
imp 97 20241
ind 20223
* 6 112
s 20244
* 20245 1
* 311 0
s 20247
= 20246 20248
imp 20249 89
all 20250
imp 20251 89
imp 255 20252
all 20253
spec 20239 0 2909
spec 181 1 2909
imp 97 186
imp 699 20257
imp 108 6155
imp 1942 20259
all 20260
spec 125 193 2909
spec 20261 0 20262
spec 20258 1 20263
mp 255 20264 2909
mp 97 20265 7081
mp 180 20256 20266
intro 20267
dne 20268
intro 20269
gen 20270
mp 20254 20255 20271
intro 20272
intro 20273
mp 20242 20243 20274
spec 17390 5 17391
mp 102 20276 17393
mp 855 20277 2909
mp 204 2909 20278
* 4733 17
s 20280
= 18136 20281
imp 20282 89
all 20283
imp 20284 89
imp 8887 20285
all 20286
imp 20287 89
all 20288
imp 20289 89
* 860 5
= 20291 18326
imp 20292 89
all 20293
imp 20294 89
imp 20295 89
all 20296
* 974 5
= 20298 18337
imp 20299 89
all 20300
imp 20301 89
imp 20302 89
all 20303
imp 20304 89
imp 8846 20305
imp 8679 20306
imp 16907 20307
imp 16900 20308
imp 16491 16949
imp 722 20310
all 20311
* 1140 5
s 18362
= 20313 20314
imp 20315 89
all 20316
imp 20317 89
imp 20318 89
all 20319
imp 20320 89
imp 855 20321
imp 7202 20322
imp 20312 20323
imp 16945 20324
all 20325
= 231 508
imp 20327 89
all 20328
imp 20329 89
= 59 287
imp 20331 89
all 20332
imp 20333 89
imp 840 20334
imp 722 20335
all 20336
* 1172 5
* 16215 1
s 20339
= 20338 20340
imp 20341 89
all 20342
imp 20343 89
imp 20344 89
all 20345
imp 20346 89
imp 855 20347
imp 851 20348
imp 20337 20349
imp 20330 20350
all 20351
all 20352
spec 876 112 2909
spec 20353 17 20354
spec 20326 17 20355
spec 20309 5 20356
mp 836 20357 2909
mp 847 20358 2909
spec 92 17 2909
mp 8623 20359 20360
mp 1193 20361 2909
* 18466 17
s 20363
= 18494 20364
imp 20365 89
all 20366
imp 20367 89
imp 2751 20368
all 20369
imp 20370 89
all 20371
imp 20372 89
* 17143 1
* 17174 17
s 20375
= 20374 20376
imp 20377 89
all 20378
imp 20379 89
imp 2585 20380
all 20381
imp 20382 89
all 20383
imp 20384 89
* 127 20364
+ 20386 17
* 18466 20387
s 20388
= 18494 20389
imp 20390 89
all 20391
imp 20392 89
imp 2751 20393
all 20394
* 17 18326
+ 20396 1
spec 20383 20397 2909
* 1172 1
= 20399 5
imp 20400 89
all 20401
imp 20402 89
s 18567
* 18184 20404
* 112 20404
+ 20406 5
* 4733 20407
s 20408
= 1 20389
* 18466 1
s 20411
* 127 20412
+ 20413 1
* 18466 20414
s 20415
* 18468 20412
= 20416 20417
* 17174 1
s 20419
* 5 20420
+ 20421 1
* 17174 20422
s 20423
* 17174 5
s 20425
* 20426 20420
= 20424 20427
all 20428
spec 887 4733 2909
spec 20429 112 20430
spec 20418 5 20431
refl 20409
law 20433
subst 20410 20409 20405 20432 20434
imp 7440 89
* 18468 20364
= 18494 20437
imp 20438 89
all 20439
imp 20440 89
* 17174 263
s 20442
= 20399 20443
imp 20444 89
all 20445
imp 20446 89
* 20443 5
= 20399 20448
imp 20449 89
all 20450
imp 20451 89
imp 20447 20452
= 18418 17
imp 20454 89
all 20455
imp 20456 89
= 18418 69
imp 20458 89
all 20459
imp 20460 89
imp 20457 20461
all 20462
* 193 426
s 20464
spec 742 20465 2909
spec 20463 18184 20466
spec 20453 20404 20467
= 20374 20443
imp 20469 89
all 20470
imp 20471 89
imp 2357 20472
spec 20473 1 2909
spec 209 127 5028
spec 744 127 5030
mp 2751 20476 2909
mp 7983 20475 20477
mp 20436 20478 2909
mp 2610 20474 20479
mp 18498 20468 20480
mp 20441 2909 20481
intro 20482
* 17174 112
s 20484
* 20443 20485
= 20374 20486
imp 20487 89
all 20488
imp 20489 89
subst 5078 1 127 2909 5080
* 427 287
s 20492
* 20493 1
= 20494 5
imp 20495 89
all 20496
imp 20497 89
* 20404 18184
= 1 20437
* 18468 1
* 1 18468
= 20501 20502
spec 66 18184 2909
spec 20503 20404 20504
refl 20405
law 20506
subst 20500 20405 20499 20505 20507
* 16185 1
= 20509 20364
imp 20510 89
all 20511
imp 20512 89
= 20494 20485
imp 20514 89
all 20515
imp 20516 89
* 20485 5
= 20494 20518
imp 20519 89
all 20520
imp 20521 89
imp 20517 20522
* 509 273
s 20524
* 20525 1
= 20526 17
imp 20527 89
all 20528
imp 20529 89
= 20526 69
imp 20531 89
all 20532
imp 20533 89
imp 20530 20534
all 20535
spec 742 16156 2909
spec 20536 20404 20537
spec 20523 18184 20538
* 16156 17
= 20540 20404
spec 20511 17 2909
mp 20541 20542 2909
intro 20543
mp 20513 20539 20544
subst 20498 20499 20405 20508 20545
subst 20490 127 1 20491 20546
mp 20441 2909 20547
intro 20548
mp 20436 20483 20549
intro 20550
dne 20551
subst 20403 20405 20409 20435 20552
intro 20553
gen 20554
mp 20395 20398 20555
intro 20556
mp 20385 2909 20557
intro 20558
gen 20559
mp 20294 2909 20560
intro 20561
dne 20562
mp 20373 2909 20563
intro 20564
gen 20565
mp 20297 20362 20566
intro 20567
dne 20568
mp 20290 2909 20569
intro 20570
gen 20571
mp 20221 20279 20572
intro 20573
dne 20574
intro 20575
intro 20576
gen 20577
mp 20236 20275 20578
mp 20224 20228 20579
intro 20580
intro 20581
gen 20582
gen 20583
mp 917 20217 20584
intro 20585
s 148
* 17 20587
+ 20588 5
* 112 20589
s 20590
= 20591 1
* 17 17
* 5 20593
* 1 20594
+ 5761 9471
+ 20595 20596
+ 51 20597
s 825
* 20599 20587
= 1 20600
= 20600 1
+ 51 9471
+ 51 5761
* 20603 20604
+ 51 9473
+ 51 6781
* 20606 20607
= 20608 1
+ 20595 9471
+ 20604 20610
* 5 19321
+ 20612 9473
+ 20607 20613
= 20614 1
+ 5761 20610
+ 51 20616
+ 6781 20613
+ 51 20618
= 20619 231
+ 20612 1
+ 6781 20621
+ 6781 1
+ 20612 20623
= 20622 20624
+ 5965 8
+ 5965 1
+ 5 20627
= 20626 20628
all 20629
spec 34 5761 2909
spec 20630 20595 20631
spec 20625 9471 20632
refl 20617
law 20634
subst 20620 20616 20597 20633 20635
+ 20607 1
+ 51 20623
= 20637 20638
spec 11402 5761 11403
spec 20639 20610 20640
subst 20615 20617 20598 20636 20641
* 51 20604
* 9471 20604
+ 20643 20644
* 51 20607
* 9473 20607
+ 20646 20647
= 20648 1
+ 20604 20644
+ 20607 20647
= 20651 20637
= 20647 1
+ 9471 20595
+ 9473 1
+ 1 9473
= 20655 20656
spec 15 9471 2909
spec 20657 20595 20658
* 9471 5761
+ 19614 20660
* 9473 51
* 9473 6781
+ 20662 20663
= 20664 1
+ 9471 20660
+ 9473 20663
= 20667 20655
= 20663 1
* 1 20593
* 5 20670
* 5 19320
* 17 20672
= 20673 1
* 64 20593
spec 13055 20593 13056
* 59 20593
* 69 19320
* 1 19320
= 20678 20679
refl 20677
law 20681
subst 20680 59 64 13099 20682
= 1 20678
spec 84 20593 13104
subst 20684 20677 20671 20685 20682
subst 20674 20677 20675 20683 20686
subst 20674 20675 20595 20676 20687
* 17 5761
* 5 20689
* 112 6781
* 17 20691
= 20692 70
= 20691 1
* 5761 17
* 6781 1
* 5 731
= 20696 20697
spec 85 17 12868
spec 20698 17 20699
* 70 17
* 148 112
= 20702 9504
spec 9527 1 9528
refl 20701
law 20705
subst 20703 70 5761 20704 20706
= 1 20702
spec 19554 1 19555
spec 9495 17 20709
subst 20708 20701 20689 20710 20706
subst 20694 20701 20695 20707 20711
subst 20694 20695 20670 20700 20712
refl 20690
law 20714
subst 20693 20689 20670 20713 20715
spec 9538 5761 9539
subst 20669 20690 20671 20716 20717
subst 20669 20671 20595 20688 20718
refl 20666
law 20720
subst 20668 20660 20595 20719 20721
+ 1 20663
= 20664 20723
spec 53 9471 2909
refl 20661
law 20726
subst 20724 19614 9471 20725 20727
subst 20665 20666 20654 20722 20728
* 9473 231
+ 20662 9536
= 20730 20731
* 19340 8
* 19340 5
+ 20734 19548
= 20733 20735
all 20736
spec 74 9471 2909
spec 20737 51 20738
spec 20732 5761 20739
subst 20653 20661 20654 20729 20740
subst 20653 20654 20610 20659 20741
refl 20650
law 20743
subst 20652 20644 20610 20742 20744
+ 1 20647
= 20648 20746
= 20646 1
* 51 5761
+ 6751 20749
* 51 6781
+ 6751 20751
= 20752 1
+ 51 20749
+ 51 20751
= 20755 231
spec 56 5761 2909
refl 20754
law 20758
subst 20756 20749 5761 20757 20759
+ 1 20751
= 20752 20761
refl 20750
law 20763
subst 20762 6751 51 6834 20764
subst 20753 20754 20604 20760 20765
* 51 231
+ 6751 55
= 20767 20768
spec 12989 51 12990
spec 20769 5761 20770
subst 20748 20750 20604 20766 20771
refl 20645
law 20773
subst 20747 20643 20604 20772 20774
subst 20649 20650 20611 20745 20775
* 20606 1
+ 55 9536
= 20777 20778
spec 11759 9471 11760
spec 20779 20604 20780
subst 20609 20645 20611 20776 20781
subst 20609 20611 20598 20642 20782
* 20603 878
* 20606 20587
= 20785 20777
= 20587 1
+ 5761 51
+ 1 6781
= 20623 20789
spec 15 5761 2909
spec 20790 51 20791
s 5761
+ 6781 51
= 1 20794
= 20794 1
+ 5761 0
s 20797
+ 6781 0
s 20799
= 20800 193
add0 5761
law 20802
refl 20798
law 20804
subst 20801 20797 5761 20803 20805
addS 5761 0
law 20807
subst 20796 20798 20793 20806 20808
refl 20788
law 20810
subst 20795 20788 20793 20809 20811
= 20587 193
refl 878
law 20814
subst 20813 70 5761 20704 20815
subst 20787 20793 20788 20812 20816
subst 20787 20788 20604 20792 20817
refl 20784
law 20819
subst 20786 878 20604 20818 20820
* 1 20587
= 20600 20822
= 20599 1
+ 9471 51
spec 20657 51 20658
s 9471
+ 9473 51
= 1 20828
= 20828 1
+ 9471 0
s 20831
+ 9473 0
s 20833
= 20834 193
add0 9471
law 20836
refl 20832
law 20838
subst 20835 20831 9471 20837 20839
addS 9471 0
law 20841
subst 20830 20832 20827 20840 20842
refl 20825
law 20844
subst 20829 20825 20827 20843 20845
= 20599 193
refl 883
law 20848
subst 20847 69 9471 9529 20849
subst 20824 20827 20825 20846 20850
subst 20824 20825 20603 20826 20851
refl 884
law 20853
subst 20823 883 20603 20852 20854
subst 20602 20784 20605 20821 20855
subst 20602 20605 20598 20783 20856
subst 20601 884 20598 20857 20854
+ 20597 51
+ 6781 9473
+ 20612 20860
+ 20861 51
= 20862 1
+ 51 20596
+ 20595 20864
+ 20612 231
+ 51 20621
= 20866 20867
* 17 19343
+ 20869 8
+ 20869 1
+ 5 20871
= 20870 20872
all 20873
spec 34 20595 2909
spec 20874 51 20875
spec 20868 20596 20876
+ 20596 51
+ 20595 20878
+ 20860 51
+ 20612 20880
= 20881 20621
= 20880 1
+ 5761 20603
+ 6781 231
= 20885 20638
spec 20630 51 20631
spec 20886 9471 20887
+ 5761 20825
+ 6781 20828
= 20890 20623
refl 20889
law 20892
subst 20891 20825 20603 20826 20893
+ 20860 1
+ 6781 20655
= 20895 20896
+ 5965 5
+ 20898 1
= 20899 20626
all 20900
spec 23 5761 2909
spec 20901 9471 20902
spec 20897 51 20903
subst 20883 20889 20884 20894 20904
subst 20883 20884 20864 20888 20905
refl 20879
law 20907
subst 20882 20878 20864 20906 20908
+ 20861 1
+ 20612 20895
= 20910 20911
+ 20869 5
+ 20913 1
= 20914 20870
all 20915
spec 23 20595 2909
spec 20916 20596 20917
spec 20912 51 20918
subst 20863 20879 20865 20909 20919
subst 20863 20865 20598 20877 20920
s 20597
= 1 20862
+ 20597 0
s 20924
+ 20861 0
s 20926
= 20927 193
add0 20597
law 20929
refl 20925
law 20931
subst 20928 20924 20597 20930 20932
addS 20597 0
law 20934
subst 20863 20925 20922 20933 20935
refl 20859
law 20937
subst 20923 20859 20922 20936 20938
= 20591 193
= 20590 1
* 1 9471
+ 20942 5
+ 1 20943
* 17 20944
* 5 9473
+ 20946 17
+ 5 20947
* 112 20948
= 20949 1
* 17 20943
+ 70 20951
* 112 20947
+ 148 20953
= 20954 1
+ 5761 20951
+ 6781 20953
= 20957 20623
= 20953 1
* 17 20942
+ 20960 69
* 112 20946
+ 20962 825
= 20963 1
+ 20595 69
+ 20612 825
= 20966 20621
refl 20965
law 20968
subst 20967 69 9471 9529 20969
+ 1 825
= 20963 20971
= 20962 1
* 17 9471
* 1 20974
* 5 19989
= 20976 59
= 19989 1
* 9471 17
spec 9538 17 9539
* 69 17
= 19995 9504
refl 20981
law 20983
subst 20982 69 9471 9529 20984
= 1 19995
* 825 1
* 112 70
= 20987 20988
spec 19554 5 19555
spec 20989 17 20990
subst 20986 20981 20974 20991 20984
subst 20978 20981 20979 20985 20992
subst 20978 20979 20594 20980 20993
refl 20975
law 20995
subst 20977 20974 20594 20994 20996
* 5761 9471
spec 20698 9471 20699
* 70 9471
* 148 9473
= 21001 19319
refl 21000
law 21003
subst 21002 70 5761 20704 21004
= 1 21001
spec 9495 9471 20709
subst 21006 21000 20960 21007 21004
subst 20973 21000 20998 21005 21008
subst 20973 20998 20975 20999 21009
subst 20973 20975 20595 20997 21010
refl 20961
law 21012
subst 20972 20960 20595 21011 21013
subst 20964 20965 20610 20970 21014
+ 20946 1
* 112 21016
+ 20962 731
= 21017 21018
spec 19521 20942 19522
spec 21019 5 21020
subst 20959 20961 20610 21015 21021
refl 20956
law 21023
subst 20958 20951 20610 21022 21024
+ 1 20953
= 20954 21026
refl 20952
law 21028
subst 21027 70 5761 20704 21029
subst 20955 20956 20616 21025 21030
spec 19521 1 19522
spec 13516 20943 21032
subst 20950 20952 20616 21031 21033
subst 20950 20616 20597 20633 21034
= 20590 731
= 20589 1
+ 20943 1
+ 20947 5
= 21039 1
+ 20942 13
+ 20946 8
+ 5 21016
= 21042 21043
* 17 19340
+ 21045 8
+ 21045 1
+ 5 21047
= 21046 21048
all 21049
spec 34 20942 2909
spec 21050 1 21051
spec 21044 5 21052
+ 20942 8
+ 20946 18
= 21055 21016
refl 21054
law 21057
subst 21056 8 13 18922 21058
+ 20947 1
+ 20946 25
= 21060 21061
+ 21045 5
+ 21063 1
= 21064 21046
all 21065
spec 23 20942 2909
spec 21066 5 21067
spec 21062 1 21068
subst 21040 21054 21041 21059 21069
subst 21040 21041 20944 21053 21070
= 20589 13
= 20588 1
* 5 20604
* 17 20607
= 21075 1
+ 5 20942
spec 18099 20942 18100
* 5 5761
+ 9330 21079
* 17 6781
+ 18736 21081
= 21082 1
+ 5 21079
+ 17 21081
= 21085 25
= 21081 1
* 64 17
spec 13055 17 13056
* 59 17
* 69 112
= 21091 9504
refl 21090
law 21093
subst 21092 59 64 13099 21094
= 1 21091
spec 84 17 13104
subst 21096 21090 21079 21097 21094
subst 21087 21090 21088 21095 21098
subst 21087 21088 20942 21089 21099
refl 21084
law 21101
subst 21086 21079 20942 21100 21102
+ 1 21081
= 21082 21104
refl 21080
law 21106
subst 21105 9330 5 18754 21107
subst 21083 21084 21077 21103 21108
spec 18761 5761 18762
subst 21076 21080 21077 21109 21110
subst 21076 21077 20943 21078 21111
= 20588 70
refl 879
law 21114
subst 21113 878 20604 20818 21115
subst 21073 21074 20943 21112 21116
refl 880
law 21118
subst 21072 879 20943 21117 21119
subst 21037 21038 20944 21071 21120
refl 881
law 21122
subst 21036 880 20944 21121 21123
subst 20941 20945 20597 21035 21124
refl 882
law 21126
subst 20940 881 20597 21125 21127
subst 20592 20922 20859 20939 21128
subst 20592 20859 20598 20921 21129
subst 20592 20598 884 20858 21130
gen 21131
gen 21132
gen 21133
mp 888 20586 21134
intro 21135
* 4545 5
* 16156 1
s 21138
= 21137 21139
imp 21140 89
all 21141
imp 21142 89
imp 21143 89
all 21144
imp 21145 89
= 58 263
imp 21147 89
all 21148
spec 16906 193 2909
spec 235 1 2909
mp 235 21150 21151
imp 1091 186
imp 16792 21153
spec 20261 17 20262
spec 21154 112 21155
+ 193 5
= 21157 17
spec 897 5 2909
+ 6 17
= 21160 1
+ 51 13
+ 168 5
= 1 21163
= 21163 1
+ 51 17
+ 21166 5
= 21167 1
+ 51 18
= 21169 231
refl 11400
law 21171
subst 21170 8 13 18922 21172
+ 21166 1
+ 51 25
= 21174 21175
spec 11402 5 11403
spec 21176 1 21177
subst 21168 11400 21162 21173 21178
= 21163 13
= 168 1
+ 5 51
spec 18099 51 18100
+ 17 51
= 1 21184
= 21184 1
s 9087
s 9089
= 21188 193
refl 21187
law 21190
subst 21189 9087 5 9325 21191
addS 5 0
law 21193
subst 21186 21187 6 21192 21194
refl 21182
law 21196
subst 21185 21182 6 21195 21197
subst 21181 21182 11398 21183 21198
refl 7
law 21200
subst 21180 6 11398 21199 21201
subst 21165 11399 21162 21179 21202
subst 21164 7 21162 21203 21201
+ 231 5
spec 11402 1 11403
spec 11401 5 21206
= 21160 42
= 6 1
spec 15 1 2909
spec 14 51 21210
= 1 21182
= 21182 1
s 6843
= 21187 193
add0 1
law 21216
refl 21214
law 21218
subst 21215 6843 1 21217 21219
addS 1 0
law 21221
subst 21213 21214 193 21220 21222
refl 6861
law 21224
subst 21212 6861 193 21223 21225
subst 21209 6861 231 21211 21226
refl 21157
law 21228
subst 21208 193 231 21227 21229
subst 21161 21205 21162 21207 21230
subst 21161 21162 7 21204 21231
subst 21161 7 17 2909 21232
mp 21158 21159 21233
intro 21234
mp 899 21156 21235
mp 1981 21236 2909
mp 8846 21152 21237
* 4876 5
s 20509
= 21239 21240
imp 21241 89
all 21242
imp 21243 89
imp 21244 89
all 21245
imp 21246 89
* 4545 1
* 4544 4544
* 4544 21249
s 21250
= 21248 21251
imp 21252 89
all 21253
= 231 4544
imp 21255 89
all 21256
imp 21257 89
spec 823 856 2909
spec 10393 263 10394
mp 10383 21260 10396
mp 16945 21261 2909
mp 21258 21259 21262
* 348 287
s 21264
* 21265 5
s 20494
= 21266 21267
imp 21268 89
all 21269
imp 21270 89
imp 21271 89
all 21272
imp 21273 89
* 387 17
* 387 4875
* 21275 21276
+ 21277 5
* 4876 21278
= 21279 21240
imp 21280 89
all 21281
imp 21282 89
* 256 4544
* 14402 21284
+ 21285 1
spec 21272 21286 2909
* 4545 21286
* 16156 21285
s 21289
= 21288 21290
spec 21281 21285 2909
= 21279 1
* 4545 21285
+ 21294 21248
* 4876 21277
+ 21296 21239
= 21297 1
+ 21294 21251
* 4875 4875
* 4875 21300
s 21301
+ 21296 21302
= 21303 1
* 973 21285
s 21305
+ 21294 21306
* 4589 21277
s 21308
+ 21296 21309
= 21310 1
+ 4545 973
* 21312 21285
s 21313
+ 4876 4589
* 21315 21277
s 21316
* 1 21277
s 21318
= 21317 21319
= 1 16185
= 16185 1
+ 256 168
* 21323 426
s 21324
+ 387 256
* 21326 508
s 21327
= 21328 1
+ 4544 973
s 21330
= 1 21315
+ 4876 1
+ 4875 1
s 21334
= 21333 21335
spec 11 4544 2909
spec 21336 973 21337
refl 21312
law 21339
subst 21332 21312 21331 21338 21340
= 21328 193
* 21326 1
+ 1027 780
= 21343 21344
+ 348 5
* 21346 1
+ 10522 59
= 21347 21348
all 21349
spec 80 256 2909
spec 21350 168 21351
spec 21345 426 21352
refl 21325
law 21354
subst 21342 21324 21330 21353 21355
subst 21329 21331 21312 21341 21356
s 10213
= 16185 21358
s 1684
= 1 21326
addS 256 17
law 21362
refl 21323
law 21364
subst 21361 21323 21360 21363 21365
= 348 193
+ 387 112
= 1 21368
refl 1684
law 21370
subst 21369 1684 127 2909 21371
refl 387
law 21373
subst 21367 127 1684 21372 21374
subst 18890 21360 21323 21366 21375
refl 16156
law 21377
subst 21359 387 21323 21376 21378
subst 21322 21325 21312 21357 21379
subst 21321 16156 21312 21380 21378
refl 21314
law 21382
subst 21320 21312 16156 21381 21383
+ 21294 21305
s 21385
+ 21296 21308
s 21387
= 21388 193
= 1 21316
* 21315 1
* 4876 1
* 4589 1
+ 21392 21393
= 21391 21394
+ 21265 5
* 21396 1
* 21265 1
+ 21398 59
= 21397 21399
all 21400
spec 80 4545 2909
spec 21401 973 21402
spec 21395 21285 21403
refl 21313
law 21405
subst 21390 21313 21385 21404 21406
refl 21386
law 21408
subst 21389 21385 21313 21407 21409
addS 21294 21305
law 21411
subst 21311 21386 21314 21410 21412
subst 21311 21314 21290 21384 21413
+ 21296 193
= 21303 21415
= 1 21308
= 21308 1
* 168 14402
* 426 21284
* 21419 21420
* 508 21276
* 1 21422
= 21423 21301
* 256 21275
= 1 21425
= 21425 1
* 256 325
* 387 15852
= 21429 1027
refl 21428
law 21431
subst 21430 325 426 2909 21432
+ 20946 6781
+ 9471 21434
+ 5 21435
= 1 21429
= 21429 1
+ 5 9471
* 19462 21439
* 18869 19323
= 21441 1
+ 21439 21434
+ 19323 1
+ 17 20655
= 21444 21445
spec 18642 9471 18643
spec 21446 21434 21447
* 51 21439
* 112 21439
+ 21449 21450
* 51 19323
* 127 19323
+ 21452 21453
= 21454 1
+ 21439 21450
+ 19323 21453
= 21457 21444
= 21453 1
+ 6781 20946
+ 1 5965
= 20627 21461
spec 15 6781 2909
spec 21462 20946 21463
* 112 9471
+ 148 21465
* 127 9473
+ 146 21467
= 21468 1
+ 6781 21465
+ 5965 21467
= 21471 20627
= 21467 1
* 5 825
* 17 14172
= 21475 70
refl 21474
law 21477
subst 21476 825 9473 19696 21478
* 6781 17
* 5965 1
* 17 12834
= 21481 21482
spec 9496 112 9497
spec 21483 17 21484
* 148 17
* 146 112
= 21487 9504
refl 21486
law 21489
subst 21488 148 6781 20028 21490
= 1 21487
* 146 1
* 127 70
= 21493 21494
spec 12819 5 12820
spec 21495 17 21496
subst 21492 21486 21465 21497 21490
subst 21473 21486 21480 21491 21498
subst 21473 21480 21474 21485 21499
subst 21473 21474 20946 21479 21500
refl 21470
law 21502
subst 21472 21465 20946 21501 21503
+ 1 21467
= 21468 21505
refl 21466
law 21507
subst 21506 148 6781 20028 21508
subst 21469 21470 21460 21504 21509
* 127 25
+ 146 12834
= 21511 21512
* 263 8
+ 9500 12871
= 21514 21515
all 21516
spec 74 112 2909
spec 21517 5 21518
spec 21513 9471 21519
subst 21459 21466 21460 21510 21520
subst 21459 21460 21434 21464 21521
refl 21456
law 21523
subst 21458 21450 21434 21522 21524
+ 1 21453
= 21454 21526
= 21452 1
* 51 9471
+ 237 21529
+ 4518 20073
= 21531 1
+ 5 21529
+ 17 20073
= 21534 25
spec 56 9471 2909
refl 21533
law 21537
subst 21535 21529 9471 21536 21538
+ 1 20073
= 21531 21540
refl 21530
law 21542
subst 21541 237 5 13154 21543
subst 21532 21533 21439 21539 21544
spec 20093 9471 20094
subst 21528 21530 21439 21545 21546
refl 21451
law 21548
subst 21527 21449 21439 21547 21549
subst 21455 21456 21443 21525 21550
spec 20188 21439 20189
subst 21442 21451 21443 21551 21552
subst 21442 21443 21436 21448 21553
* 19462 325
* 18869 15852
= 21556 20186
= 15852 1
* 21166 5
* 19462 17
= 21560 1
+ 237 69
+ 4518 825
= 21563 1
+ 5 69
+ 17 825
= 21566 25
refl 21565
law 21568
subst 21567 69 9471 9529 21569
= 21563 20971
refl 21562
law 21572
subst 21571 237 5 13154 21573
subst 21564 21565 21439 21570 21574
= 20167 20170
spec 11759 17 11760
spec 21576 5 21577
subst 21561 21562 21439 21575 21578
= 15852 5761
= 256 1
spec 16607 51 16608
= 1 19651
= 19651 1
= 19655 193
add0 17
law 21586
refl 21188
law 21588
subst 21585 9089 17 21587 21589
addS 17 0
law 21591
subst 21584 21188 168 21590 21592
refl 21184
law 21594
subst 21583 21184 168 21593 21595
subst 21581 21184 21166 21582 21596
refl 325
law 21598
subst 21580 168 21166 21597 21599
subst 21558 21559 21439 21579 21600
refl 21555
law 21602
subst 21557 325 21439 21601 21603
* 1 15852
= 21429 21605
subst 21606 256 19462 19668 21432
subst 21438 21555 21440 21604 21607
subst 21438 21440 21436 21554 21608
subst 21437 21428 21436 21609 21432
+ 5 6781
* 21166 21611
+ 17 5965
* 19462 21613
= 21614 1
+ 9471 20946
+ 21611 21616
+ 9473 21045
+ 21613 21618
= 21619 1
+ 6781 21616
+ 5 21621
+ 5965 21618
+ 17 21623
= 21624 25
= 21623 1
+ 9471 21460
+ 5965 21045
+ 9473 21628
= 21629 20655
refl 21627
law 21631
subst 21630 21460 21434 21464 21632
+ 5965 20655
+ 9473 20627
= 21634 21635
+ 2318 8
+ 2318 1
+ 5 21638
= 21637 21639
all 21640
spec 34 6781 2909
spec 21641 9471 21642
spec 21636 20946 21643
subst 21626 21627 21435 21633 21644
refl 21622
law 21646
subst 21625 21621 21435 21645 21647
+ 21613 1
+ 17 20627
= 21649 21650
spec 18642 6781 18643
spec 21651 21616 21652
subst 21620 21622 21436 21648 21653
* 51 21611
* 17 21611
+ 21655 21656
* 51 21613
* 112 21613
+ 21658 21659
= 21660 1
+ 21611 21656
+ 21613 21659
= 21663 21649
= 21659 1
+ 69 21081
* 112 5965
+ 825 21667
= 21668 1
+ 9471 21081
+ 9473 21667
= 21671 20655
= 21667 1
* 9471 112
spec 9538 112 9539
* 825 127
= 21676 12912
refl 21091
law 21678
subst 21677 69 9471 9529 21679
= 1 21676
spec 20989 112 20990
subst 21681 21091 21081 21682 21679
subst 21673 21091 21674 21680 21683
subst 21673 21674 20946 21675 21684
refl 21670
law 21686
subst 21672 21081 20946 21685 21687
+ 1 21667
= 21668 21689
refl 21666
law 21691
subst 21690 69 9471 9529 21692
subst 21669 21670 21616 21688 21693
* 112 25
+ 825 731
= 21695 21696
spec 19521 5 19522
spec 21697 6781 21698
subst 21665 21666 21616 21694 21699
refl 21662
law 21701
subst 21664 21656 21616 21700 21702
+ 1 21659
= 21660 21704
= 21658 1
+ 237 20751
* 51 5965
+ 4518 21708
= 21709 1
+ 5 20751
+ 17 21708
= 21712 25
spec 56 6781 2909
refl 21711
law 21715
subst 21713 20751 6781 21714 21716
+ 1 21708
= 21709 21718
refl 21707
law 21720
subst 21719 237 5 13154 21721
subst 21710 21711 21611 21717 21722
spec 20093 6781 20094
subst 21706 21707 21611 21723 21724
refl 21657
law 21726
subst 21705 21655 21611 21725 21727
subst 21661 21662 21617 21703 21728
spec 21576 21611 21577
subst 21615 21657 21617 21729 21730
subst 21615 21617 21436 21654 21731
* 21166 14402
* 19462 21275
= 21734 20167
= 21275 1
* 19462 5
* 18869 17
= 21738 1
+ 237 148
+ 4518 146
= 21741 1
+ 5 148
+ 17 146
= 21744 25
refl 21743
law 21746
subst 21745 148 6781 20028 21747
+ 1 146
= 21741 21749
refl 21740
law 21751
subst 21750 237 5 13154 21752
subst 21742 21743 21611 21748 21753
spec 20188 5 20189
subst 21739 21740 21611 21754 21755
= 21275 5761
refl 14402
law 21758
subst 21757 256 19462 19668 21759
subst 21736 21737 21611 21756 21760
refl 21733
law 21762
subst 21735 14402 21611 21761 21763
* 1 21275
= 21425 21765
refl 21419
law 21767
subst 21766 168 21166 21597 21768
subst 21427 21733 21612 21764 21769
subst 21427 21612 21436 21732 21770
subst 21427 21436 21428 21610 21771
subst 21427 21428 4544 21433 21772
subst 21426 21419 4544 21773 21768
* 4875 1
= 21775 21301
= 1 21422
= 21422 1
* 426 256
* 21779 4544
* 508 387
* 21781 4875
* 1 4875
= 21782 21783
spec 10227 256 10228
refl 21780
law 21786
subst 21784 21779 4544 21785 21787
= 1 21782
* 21781 1
* 508 1027
= 21790 21791
spec 10257 256 10258
spec 21792 4544 21793
subst 21789 21780 21420 21794 21787
subst 21778 21780 21249 21788 21795
refl 21420
law 21797
subst 21777 21420 21249 21796 21798
refl 21250
law 21800
subst 21776 21249 21420 21799 21801
subst 21424 4544 21419 21774 21802
* 21275 1
* 4589 21804
* 21425 9453
= 21805 21806
* 16140 59
* 1024 13369
= 21808 21809
all 21810
* 11673 59
* 1605 70
= 21812 21813
all 21814
all 21815
spec 831 168 2909
spec 21816 426 21817
spec 21811 14402 21818
spec 21807 21284 21819
subst 21418 21421 21250 21803 21820
refl 21305
law 21822
subst 21417 21305 21250 21821 21823
refl 21299
law 21825
subst 21416 21250 21305 21824 21826
subst 21304 21307 21290 21414 21827
+ 21296 1
= 21297 21829
refl 21295
law 21831
subst 21830 21248 21251 2909 21832
subst 21298 21299 21290 21828 21833
+ 21277 1
* 4876 21835
+ 21296 21392
= 21836 21837
* 21265 8
+ 21266 21398
= 21839 21840
all 21841
spec 74 4545 2909
spec 21842 21285 21843
spec 21838 1 21844
subst 21293 21295 21290 21834 21845
mp 21291 21292 21846
intro 21847
mp 21283 21287 21848
intro 21849
mp 21274 2909 21850
intro 21851
gen 21852
mp 21254 21263 21853
intro 21854
dne 21855
mp 21247 2909 21856
intro 21857
gen 21858
mp 21149 21238 21859
intro 21860
dne 21861
mp 21146 2909 21862
intro 21863
gen 21864
mp 854 2909 21865
intro 21866
dne 21867
intro 21868
intro 21869
intro 21870
intro 21871
gen 21872
gen 21873
gen 21874
gen 21875
mp 877 21136 21876
intro 21877
* 14172 69
= 21879 1
* 112 83
* 112 69
* 127 21882
= 21883 1
* 112 13054
* 146 148
= 1 21886
spec 21495 70 21496
refl 827
law 21889
subst 21887 827 21885 21888 21890
= 21883 12834
= 21882 1
* 17 148
= 1 21894
= 21894 1
= 21894 70
refl 13054
law 21898
subst 21897 70 5761 20704 21899
subst 21896 21079 20942 21100 21900
subst 21895 13054 20942 21901 21899
* 17 64
= 21465 1
* 1 69
= 21474 59
refl 21905
law 21907
subst 21906 69 9471 9529 21908
* 5761 5
spec 20698 5 20699
* 70 5
= 21486 5761
refl 21912
law 21914
subst 21913 70 5761 20704 21915
= 1 21486
spec 9495 5 20709
subst 21917 21912 21903 21918 21915
subst 21904 21912 21910 21916 21919
subst 21904 21910 21905 21911 21920
subst 21904 21905 20942 21909 21921
= 21882 731
refl 83
law 21924
subst 21923 59 64 13099 21925
subst 21893 21903 20942 21922 21926
subst 21893 20942 13054 21902 21927
refl 21881
law 21929
subst 21892 83 13054 21928 21930
subst 21884 21885 827 21891 21931
spec 20004 59 20005
subst 21880 21881 827 21932 21933
gen 21934
gen 21935
gen 21936
gen 21937
mp 832 21878 21938
intro 21939
spec 814 1 2909
mp 722 21941 2909
* 17 20593
s 21943
= 1632 21944
imp 21945 89
all 21946
imp 21947 89
s 59
* 6 21949
= 21950 818
spec 21946 21949 2909
s 64
* 193 21953
* 1 1
* 1 21955
s 21956
= 21954 21957
subst 6420 5 193 2909 6422
* 6 5
s 21960
* 6404 21961
= 21962 1
+ 21955 21956
+ 21955 21964
+ 21955 21965
+ 1 21966
+ 1 21967
+ 1 21968
+ 51 21969
+ 51 21970
* 193 193
* 193 21972
s 21973
* 6 6
* 6 21975
s 21976
= 1 21977
= 21977 1
+ 21970 51
+ 816 817
+ 816 21981
+ 816 21982
+ 5 21983
+ 5 21984
+ 5 21985
+ 51 21986
+ 21987 51
= 21988 1
+ 21969 51
+ 51 21990
+ 21986 51
+ 51 21992
= 21993 231
= 21992 1
+ 51 21968
+ 1 21996
spec 20123 21968 20125
+ 21968 51
+ 1 21999
+ 21985 51
+ 5 22001
= 22002 8
= 22001 1
+ 51 21967
+ 1 22005
spec 20123 21967 20125
+ 21967 51
+ 1 22008
+ 21984 51
+ 5 22010
= 22011 8
= 22010 1
+ 51 21966
+ 1 22014
spec 20123 21966 20125
+ 21966 51
+ 1 22017
+ 21983 51
+ 5 22019
= 22020 8
= 22019 1
+ 51 21965
+ 21955 22023
+ 816 231
+ 816 1
+ 51 22026
= 22025 22027
+ 20593 8
+ 20593 1
+ 5 22030
= 22029 22031
all 22032
spec 34 21955 2909
spec 22033 51 22034
spec 22028 21965 22035
+ 21965 51
+ 21955 22037
+ 21982 51
+ 816 22039
= 22040 22026
= 22039 1
+ 51 21964
+ 21955 22043
spec 22028 21964 22035
+ 21964 51
+ 21955 22046
+ 21981 51
+ 816 22048
= 22049 22026
= 22048 1
+ 51 21956
+ 21955 22052
spec 22028 21956 22035
+ 21956 51
+ 21955 22055
+ 817 51
+ 816 22057
= 22058 22026
+ 817 1
+ 1 817
= 22060 22061
spec 15 21956 2909
spec 22062 51 22063
refl 22056
law 22065
subst 22059 22055 22052 22064 22066
+ 21981 1
+ 816 22060
= 22068 22069
+ 20593 5
+ 22071 1
= 22072 22029
all 22073
spec 23 21955 2909
spec 22074 21956 22075
spec 22070 51 22076
subst 22051 22056 22053 22067 22077
subst 22051 22053 22043 22054 22078
refl 22047
law 22080
subst 22050 22046 22043 22079 22081
+ 21982 1
+ 816 22068
= 22083 22084
spec 22074 21964 22075
spec 22085 51 22086
subst 22042 22047 22044 22082 22087
subst 22042 22044 22023 22045 22088
refl 22038
law 22090
subst 22041 22037 22023 22089 22091
+ 21983 1
+ 816 22083
= 22093 22094
spec 22074 21965 22075
spec 22095 51 22096
subst 22022 22038 22024 22092 22097
subst 22022 22024 22014 22036 22098
refl 22018
law 22100
subst 22021 22017 22014 22099 22101
+ 21984 1
+ 5 22093
= 22103 22104
spec 22 21966 18683
spec 22105 51 22106
subst 22013 22018 22015 22102 22107
subst 22013 22015 22005 22016 22108
refl 22009
law 22110
subst 22012 22008 22005 22109 22111
+ 21985 1
+ 5 22103
= 22113 22114
spec 22 21967 18683
spec 22115 51 22116
subst 22004 22009 22006 22112 22117
subst 22004 22006 21996 22007 22118
refl 22000
law 22120
subst 22003 21999 21996 22119 22121
+ 21986 1
+ 5 22113
= 22123 22124
spec 22 21968 18683
spec 22125 51 22126
subst 21995 22000 21997 22122 22127
subst 21995 21997 21970 21998 22128
refl 21991
law 22130
subst 21994 21990 21970 22129 22131
+ 21987 1
+ 51 22123
= 22133 22134
spec 11402 21969 11403
spec 22135 51 22136
subst 21989 21991 21971 22132 22137
s 21970
= 1 21988
+ 21970 0
s 22141
+ 21987 0
s 22143
= 22144 193
add0 21970
law 22146
refl 22142
law 22148
subst 22145 22141 21970 22147 22149
addS 21970 0
law 22151
subst 21989 22142 22139 22150 22152
refl 21980
law 22154
subst 22140 21980 22139 22153 22155
= 21977 193
= 21976 1
+ 1 21955
+ 1 22159
+ 51 22160
* 231 22161
+ 5 816
+ 5 22163
+ 51 22164
* 11398 22165
= 22166 1
+ 1 21965
+ 22161 22168
+ 5 21982
+ 22165 22170
= 22171 1
+ 22160 22168
+ 51 22173
+ 22164 22170
+ 51 22175
= 22176 231
= 22175 1
+ 22159 22168
+ 1 22179
+ 22163 22170
+ 5 22181
= 22182 8
= 22181 1
+ 21955 22168
+ 1 22185
+ 816 22170
+ 5 22187
= 22188 8
+ 816 8
+ 5 22026
= 22190 22191
spec 22033 1 22034
spec 22192 21965 22193
refl 22186
law 22195
subst 22189 22185 21967 22194 22196
+ 22163 1
= 22198 22191
spec 22 21955 18683
spec 22199 22168 22200
subst 22184 22186 21968 22197 22201
refl 22180
law 22203
subst 22183 22179 21968 22202 22204
+ 22164 1
+ 5 22198
= 22206 22207
spec 22 22159 18683
spec 22208 22168 22209
subst 22178 22180 21969 22205 22210
refl 22174
law 22212
subst 22177 22173 21969 22211 22213
+ 22165 1
+ 51 22206
= 22215 22216
spec 11402 22160 11403
spec 22217 22168 22218
subst 22172 22174 21970 22214 22219
* 51 22161
* 1 22161
+ 22221 22222
* 51 22165
* 5 22165
+ 22224 22225
= 22226 1
+ 22161 22222
+ 22165 22225
= 22229 22215
= 22225 1
* 1 22160
+ 52 22232
* 5 22164
+ 9330 22234
= 22235 1
+ 1 22232
+ 5 22234
= 22238 8
= 22234 1
* 1 22159
+ 21955 22241
* 5 22163
+ 816 22243
= 22244 22026
* 5 8
+ 816 59
= 22246 22247
spec 73 1 18782
spec 22248 21955 22249
refl 22242
law 22251
subst 22245 22241 21964 22250 22252
spec 22248 22159 22249
subst 22240 22242 21965 22253 22254
refl 22237
law 22256
subst 22239 22232 21965 22255 22257
+ 1 22234
= 22235 22259
refl 22233
law 22261
subst 22260 52 1 9333 22262
subst 22236 22237 22168 22258 22263
spec 18796 22160 18797
subst 22231 22233 22168 22264 22265
refl 22228
law 22267
subst 22230 22222 22168 22266 22268
+ 1 22225
= 22226 22270
= 22224 1
* 51 22160
+ 6751 22273
* 51 22164
+ 6751 22275
= 22276 1
+ 51 22273
+ 51 22275
= 22279 231
= 22275 1
* 51 22159
+ 55 22282
* 51 22163
+ 237 22284
= 22285 1
+ 1 22282
+ 5 22284
= 22288 8
= 22284 1
* 51 21955
+ 55 22291
* 51 816
+ 237 22293
= 22294 1
+ 1 22291
+ 5 22293
= 22297 8
spec 56 21955 2909
refl 22296
law 22300
subst 22298 22291 21955 22299 22301
+ 1 22293
= 22294 22303
refl 22292
law 22305
subst 22304 55 1 13535 22306
subst 22295 22296 22159 22302 22307
spec 12989 1 12990
spec 12988 21955 22309
subst 22290 22292 22159 22308 22310
refl 22287
law 22312
subst 22289 22282 22159 22311 22313
+ 1 22284
= 22285 22315
refl 22283
law 22317
subst 22316 55 1 13535 22318
subst 22286 22287 22160 22314 22319
spec 12988 22159 22309
subst 22281 22283 22160 22320 22321
refl 22278
law 22323
subst 22280 22273 22160 22322 22324
+ 1 22275
= 22276 22326
refl 22274
law 22328
subst 22327 6751 51 6834 22329
subst 22277 22278 22161 22325 22330
spec 20769 22160 20770
subst 22272 22274 22161 22331 22332
refl 22223
law 22334
subst 22271 22221 22161 22333 22335
subst 22227 22228 22169 22269 22336
spec 11759 1 11760
spec 11758 22161 22338
subst 22167 22223 22169 22337 22339
subst 22167 22169 21970 22220 22340
* 231 21972
* 11398 21975
= 22343 11756
= 21975 1
* 231 231
* 11398 11398
= 22347 1
+ 231 22159
spec 11401 22159 21206
* 1 231
+ 20767 22351
* 51 11398
* 5 11398
+ 22353 22354
= 22355 1
+ 231 22351
+ 11398 22354
= 22358 11399
= 22354 1
+ 52 21955
+ 9330 816
+ 1 816
= 22362 22363
refl 22361
law 22365
subst 22364 52 1 9333 22366
spec 18796 1 18797
subst 22360 22361 22159 22367 22368
refl 22357
law 22370
subst 22359 22351 22159 22369 22371
+ 1 22354
= 22355 22373
= 22353 1
+ 6751 237
= 22376 1
+ 51 55
+ 51 237
= 22379 231
refl 22378
law 22381
subst 22380 55 1 13535 22382
+ 1 237
= 22376 22384
refl 20768
law 22386
subst 22385 6751 51 6834 22387
subst 22377 22378 231 22383 22388
spec 20769 1 20770
subst 22375 20768 231 22389 22390
refl 22352
law 22392
subst 22374 20767 231 22391 22393
subst 22356 22357 22349 22372 22394
spec 11758 231 22338
subst 22348 22352 22349 22395 22396
subst 22348 22349 22161 22350 22397
* 231 193
* 11398 6
= 22400 11756
refl 22399
law 22402
subst 22401 193 231 21227 22403
* 1 6
= 21975 22405
refl 21972
law 22407
subst 22406 193 231 21227 22408
subst 22345 22399 22346 22404 22409
subst 22345 22346 22161 22398 22410
refl 22342
law 22412
subst 22344 21972 22161 22411 22413
* 1 21975
= 21976 22415
refl 21973
law 22417
subst 22416 193 231 21227 22418
subst 22158 22342 22162 22414 22419
subst 22158 22162 21970 22341 22420
refl 21974
law 22422
subst 22157 21973 21970 22421 22423
subst 21979 22139 21980 22156 22424
subst 21979 21980 21971 22138 22425
subst 21978 21974 21971 22426 22423
+ 51 231
+ 51 22159
* 22428 22429
+ 51 11398
+ 51 22163
* 22431 22432
= 22433 1
+ 1 22168
+ 51 22435
+ 22429 22436
+ 5 22170
+ 51 22438
+ 22432 22439
= 22440 1
+ 22159 22436
+ 51 22442
+ 22163 22439
+ 51 22444
= 22445 231
= 22444 1
+ 21955 22436
+ 1 22448
+ 816 22439
+ 5 22450
= 22451 8
= 22450 1
+ 21955 22435
+ 51 22454
+ 816 22438
+ 51 22456
= 22457 231
= 22456 1
spec 22192 22168 22193
subst 22459 22186 21968 22197 22460
refl 22455
law 22462
subst 22458 22454 21968 22461 22463
spec 22028 22435 22035
subst 22453 22455 21996 22464 22465
refl 22449
law 22467
subst 22452 22448 21996 22466 22468
spec 22199 22436 22200
subst 22447 22449 21997 22469 22470
subst 22447 21997 21970 21998 22471
refl 22443
law 22473
subst 22446 22442 21970 22472 22474
+ 22432 1
+ 51 22198
= 22476 22477
spec 11402 22159 11403
spec 22478 22436 22479
subst 22441 22443 21971 22475 22480
* 51 22429
* 231 22429
+ 22482 22483
* 51 22432
* 11398 22432
+ 22485 22486
= 22487 1
+ 22429 22483
+ 22432 22486
= 22490 22476
= 22486 1
+ 1 21964
+ 22429 22493
+ 5 21981
+ 22432 22495
= 22496 1
+ 22159 22493
+ 51 22498
+ 22163 22495
+ 51 22500
= 22501 231
= 22500 1
+ 21955 22493
+ 1 22504
+ 816 22495
+ 5 22506
= 22507 8
spec 22192 21964 22193
refl 22505
law 22510
subst 22508 22504 22168 22509 22511
spec 22199 22493 22200
subst 22503 22505 22435 22512 22513
refl 22499
law 22515
subst 22502 22498 22435 22514 22516
spec 22478 22493 22479
subst 22497 22499 22436 22517 22518
* 1 22429
+ 22482 22520
* 5 22432
+ 22485 22522
= 22523 1
+ 22429 22520
+ 22432 22522
= 22526 22476
= 22522 1
+ 52 22241
+ 9330 22243
= 22530 1
+ 1 22241
+ 5 22243
= 22533 8
refl 22532
law 22535
subst 22534 22241 21964 22250 22536
+ 1 22243
= 22530 22538
refl 22529
law 22540
subst 22539 52 1 9333 22541
subst 22531 22532 22493 22537 22542
spec 18796 22159 18797
subst 22528 22529 22493 22543 22544
refl 22525
law 22546
subst 22527 22520 22493 22545 22547
+ 1 22522
= 22523 22549
= 22485 1
+ 6751 22282
+ 6751 22284
= 22553 1
+ 51 22282
+ 51 22284
= 22556 231
refl 22555
law 22558
subst 22557 22282 22159 22311 22559
= 22553 22315
refl 22552
law 22562
subst 22561 6751 51 6834 22563
subst 22554 22555 22429 22560 22564
spec 20769 22159 20770
subst 22551 22552 22429 22565 22566
refl 22521
law 22568
subst 22550 22482 22429 22567 22569
subst 22524 22525 22494 22548 22570
spec 11758 22429 22338
subst 22492 22521 22494 22571 22572
subst 22492 22494 22436 22519 22573
refl 22489
law 22575
subst 22491 22483 22436 22574 22576
+ 1 22486
= 22487 22578
refl 22484
law 22580
subst 22579 22482 22429 22567 22581
subst 22488 22489 22437 22577 22582
* 22431 1
+ 55 11756
= 22584 22585
spec 11759 231 11760
spec 22586 22429 22587
subst 22434 22484 22437 22583 22588
subst 22434 22437 21971 22481 22589
* 193 1
s 22591
* 22428 22592
* 22431 21961
= 22594 22584
= 21961 1
+ 22159 51
+ 22163 51
= 22598 1
+ 51 21955
+ 1 22600
spec 20123 21955 20125
+ 21955 51
+ 1 22603
+ 816 51
+ 5 22605
= 22606 8
= 22026 22363
spec 15 21955 2909
spec 22608 51 22609
refl 22604
law 22611
subst 22607 22603 22600 22610 22612
spec 22199 51 22200
subst 22599 22604 22601 22613 22614
subst 22599 22601 22429 22602 22615
s 22159
= 1 22598
+ 22159 0
s 22619
+ 22163 0
s 22621
= 22622 193
add0 22159
law 22624
refl 22620
law 22626
subst 22623 22619 22159 22625 22627
addS 22159 0
law 22629
subst 22599 22620 22617 22628 22630
refl 22597
law 22632
subst 22618 22597 22617 22631 22633
= 21961 193
= 21960 1
* 231 1
* 11398 5
= 22638 1
+ 55 21955
+ 237 816
= 22641 22363
refl 22640
law 22643
subst 22642 55 1 13535 22644
spec 11758 1 22338
subst 22639 22640 22159 22645 22646
= 21960 64
refl 22591
law 22649
subst 22648 193 231 21227 22650
subst 22636 22637 22159 22647 22651
refl 22592
law 22653
subst 22635 22591 22159 22652 22654
subst 22596 22617 22597 22634 22655
subst 22596 22597 22429 22616 22656
refl 22593
law 22658
subst 22595 22592 22429 22657 22659
* 1 21961
= 21962 22661
s 193
= 6404 1
+ 231 51
+ 11398 51
= 22666 1
+ 51 6861
+ 51 21182
= 22669 231
refl 22668
law 22671
subst 22670 6861 231 21211 22672
spec 11401 51 21206
subst 22667 22668 22428 22673 22674
s 231
= 1 22666
+ 231 0
s 22678
+ 11398 0
s 22680
= 22681 193
add0 231
law 22683
refl 22679
law 22685
subst 22682 22678 231 22684 22686
addS 231 0
law 22688
subst 22667 22679 22676 22687 22689
refl 22665
law 22691
subst 22677 22665 22676 22690 22692
= 6404 193
refl 22663
law 22695
subst 22694 193 231 21227 22696
subst 22664 22676 22665 22693 22697
subst 22664 22665 22428 22675 22698
* 22663 22592
refl 22700
law 22701
subst 22662 22663 22428 22699 22702
subst 21963 22593 22430 22660 22703
subst 21963 22430 21971 22590 22704
subst 21963 21971 21974 22427 22705
subst 21958 193 5 21959 22706
mp 21951 21952 22707
intro 22708
mp 21948 2909 22709
intro 22710
gen 22711
mp 196 21942 22712
intro 22713
dne 22714
intro 22715
gen 22716
mp 824 21940 22717
intro 22718
spec 9375 1 9376
mp 722 22720 2909
mp 7075 22721 7117
intro 22722
mp 192 7129 22723
intro 22724
gen 22725
mp 815 22719 22726
intro 22727
imp 802 89
all 22729
= 17411 17
imp 22731 89
all 22732
imp 22733 89
imp 22734 89
imp 1072 22735
imp 22736 89
imp 22737 89
all 22738
imp 22739 89
* 193 5
spec 792 22741 2909
spec 22740 17 22742
imp 1080 89
all 22744
imp 22745 89
spec 22744 1 2909
imp 17418 1080
* 857 1
+ 22749 5
= 22750 426
imp 22751 89
all 22752
imp 22753 89
imp 22754 89
imp 4227 22755
imp 22756 89
imp 22757 4236
all 22758
= 795 508
imp 22760 89
all 22761
imp 22762 89
imp 22763 89
imp 315 22764
imp 22765 89
= 508 317
imp 22767 89
all 22768
imp 22769 89
imp 22770 89
imp 315 22771
imp 22772 89
imp 22766 22773
all 22774
all 22775
spec 806 112 2909
spec 22776 17 22777
spec 22759 5 22778
spec 22748 1 22779
mp 802 22780 2909
mp 324 22747 22781
intro 22782
mp 22746 2909 22783
intro 22784
gen 22785
mp 22730 22743 22786
intro 22787
dne 22788
gen 22789
gen 22790
gen 22791
mp 813 22728 22792
intro 22793
mp 801 2909 17541
intro 22795
dne 22796
mp 315 2909 22797
mp 799 2909 2909
intro 22799
intro 22800
mp 801 2909 22801
intro 22802
dne 22803
spec 267 1 2909
= 1 17554
subst 22806 795 127 2909 17562
subst 14378 795 317 17563 22807
mp 318 22805 22808
intro 22809
mp 269 2909 22810
intro 22811
gen 22812
mp 798 22804 22813
intro 22814
dne 22815
mp 321 22798 22816
intro 22817
intro 22818
gen 22819
gen 22820
gen 22821
gen 22822
mp 807 22794 22823
intro 22824
= 781 168
imp 22826 89
all 22827
imp 22828 89
imp 22829 89
imp 779 22830
imp 22831 89
imp 22832 89
all 22833
imp 22834 89
imp 791 22835
all 22836
= 7 168
imp 22838 89
all 22839
imp 22840 89
+ 1632 5
= 22842 0
imp 22843 89
all 22844
imp 22845 89
imp 22846 89
imp 22841 22847
imp 22848 89
imp 22849 89
all 22850
imp 22851 89
ind 791
+ 58 0
= 22854 0
imp 22855 89
all 22856
imp 22857 89
imp 22858 89
imp 235 22859
imp 22860 89
spec 22850 0 2909
mp 235 2909 21151
* 193 0
+ 22864 0
= 22865 0
spec 22856 0 2909
* 6 0
+ 22868 0
= 22869 1
mul0 193
law 22871
add0 22864
law 22873
subst 22870 22864 0 22872 22874
mp 22866 22867 22875
intro 22876
mp 22858 22863 22877
intro 22878
mp 22861 22862 22879
intro 22880
mp 22852 22853 22881
+ 1027 5
= 22883 256
imp 22884 89
all 22885
imp 22886 89
imp 22887 89
imp 8887 22888
imp 22889 89
imp 22890 89
all 22891
imp 22892 89
mp 785 2909 2909
intro 22894
intro 22895
mp 787 2909 22896
intro 22897
dne 22898
+ 10522 5
= 22900 387
imp 22901 89
all 22902
imp 22903 89
imp 22904 89
imp 2751 22905
imp 22906 89
imp 22907 89
all 22908
imp 22909 89
= 6 256
imp 22911 89
= 6111 387
imp 22913 89
all 22914
imp 22915 89
+ 1027 168
= 22917 256
imp 22918 89
all 22919
imp 22920 89
imp 22921 89
imp 22916 22922
imp 22923 89
spec 22908 6 2909
imp 21181 89
imp 22926 7921
imp 6155 22927
spec 210 6 2909
spec 22928 256 22929
mp 16809 22930 2909
mp 22912 22931 2909
mp 22916 2909 22932
+ 780 6
= 22934 168
spec 22919 1 2909
+ 1024 168
= 22937 1
s 781
s 17584
= 22940 193
refl 22939
law 22942
subst 22941 781 17 2909 22943
addS 780 5
law 22945
subst 22938 22939 168 22944 22946
mp 22935 22936 22947
intro 22948
mp 22921 22933 22949
intro 22950
mp 22924 22925 22951
intro 22952
mp 22910 2909 22953
intro 22954
+ 1027 0
= 22956 256
imp 22957 89
all 22958
imp 22959 89
imp 22960 89
imp 10387 22961
imp 22962 89
spec 22908 0 2909
spec 235 112 2909
mp 10387 2909 22965
* 256 193
+ 22967 0
= 22968 168
spec 22958 193 2909
+ 17987 0
= 22971 1
+ 780 256
= 17832 1
+ 64 1
+ 64 168
= 22975 22976
= 1 387
= 1 168
refl 6
law 22980
subst 22979 6 256 2909 22981
refl 256
law 22983
subst 22978 256 6 22982 22984
+ 58 6
refl 22986
law 22987
subst 22977 6 256 22985 22988
subst 22974 22934 168 22947 22989
mulS 256 1
law 22991
add0 22967
law 22993
subst 22972 22967 22973 22992 22994
subst 22972 22973 168 22990 22995
mp 22969 22970 22996
intro 22997
mp 22960 22966 22998
intro 22999
mp 22963 22964 23000
intro 23001
mp 22910 2909 23002
intro 23003
mp 22912 22955 23004
intro 23005
dne 23006
mp 22910 2909 23007
intro 23008
gen 23009
mp 784 22899 23010
intro 23011
dne 23012
intro 23013
mp 787 2909 17723
intro 23015
dne 23016
mp 779 23014 23017
mp 22893 2909 23018
intro 23019
gen 23020
mp 790 2909 23021
intro 23022
dne 23023
intro 23024
gen 23025
mp 22837 22882 23026
gen 23027
mp 793 22825 23028
intro 23029
imp 7926 761
imp 722 23031
all 23032
imp 23033 765
imp 23034 89
imp 23035 89
imp 722 23036
imp 23037 89
imp 23038 89
all 23039
imp 23040 89
imp 773 23041
all 23042
imp 7048 761
imp 722 23044
all 23045
imp 23046 200
imp 23047 89
imp 23048 89
imp 722 23049
imp 23050 89
imp 23051 89
all 23052
imp 23053 89
ind 773
= 59 168
imp 23056 89
all 23057
imp 23058 89
imp 7048 23059
imp 722 23060
all 23061
imp 102 89
imp 23062 23063
imp 23064 89
imp 23065 89
imp 235 23066
imp 23067 89
spec 23052 193 2909
= 231 0
imp 23070 89
all 23071
imp 23072 89
spec 181 0 2909
imp 108 722
imp 718 23075
all 23076
spec 125 51 2909
spec 23077 1 23078
spec 23076 0 23079
mp 722 23080 2909
mp 7048 23081 2909
mp 23073 23074 23082
intro 23083
dne 23084
intro 23085
intro 23086
gen 23087
mp 23062 2909 23088
mp 102 23089 17393
intro 23090
mp 23065 22863 23091
intro 23092
mp 23068 23069 23093
intro 23094
mp 23054 23055 23095
= 8 387
imp 23097 89
all 23098
imp 23099 89
imp 23100 761
imp 722 23101
all 23102
imp 1091 89
imp 23103 23104
imp 23105 89
imp 23106 89
imp 722 23107
imp 23108 89
imp 23109 89
all 23110
imp 23111 89
* 5 168
= 231 23113
imp 23114 89
all 23115
imp 23116 89
* 17 256
= 59 23118
imp 23119 89
all 23120
imp 23121 89
imp 7926 23122
imp 722 23123
all 23124
= 113 23113
imp 23126 89
all 23127
imp 23128 89
imp 23129 89
imp 23125 23130
imp 23131 89
imp 23132 89
imp 23117 23133
imp 23134 89
spec 23110 22405 2909
= 231 168
imp 23137 89
all 23138
imp 23139 89
spec 729 1 2909
spec 728 6 23141
mp 722 23142 2909
spec 235 5 2909
mp 23140 23143 23144
mp 23117 2909 23145
imp 22979 89
= 70 112
imp 23148 89
all 23149
imp 23150 89
= 70 148
imp 23152 89
all 23153
imp 23154 89
imp 23151 23155
spec 742 1 2909
spec 741 5 23157
spec 23156 168 23158
imp 840 892
imp 722 23160
spec 23161 1 2909
mp 722 23162 2909
spec 744 17 5030
spec 209 168 5028
mp 7926 23165 2909
mp 23147 23166 2909
mp 779 23164 23167
mp 757 23163 23168
mp 761 23159 23169
mp 23122 2909 23170
intro 23171
= 64 23113
spec 23120 5 2909
= 5761 23118
subst 5078 1 168 2909 5080
* 1 256
= 780 23177
spec 66 168 2909
spec 23178 5 23179
subst 23175 168 1 23176 23180
mp 23173 23174 23181
intro 23182
mp 23122 2909 23183
intro 23184
mp 23147 23172 23185
intro 23186
dne 23187
intro 23188
intro 23189
gen 23190
mp 23125 2909 23191
= 8 23113
imp 23193 89
all 23194
imp 23195 89
spec 16599 1 16600
spec 18227 22405 23197
mp 121 23198 2909
spec 752 1 2909
spec 751 6 23200
mp 23140 23201 23144
mp 23196 23199 23202
mp 23129 23192 23203
intro 23204
mp 23132 23146 23205
intro 23206
mp 23135 23136 23207
intro 23208
intro 23209
mp 121 2909 2909
intro 23211
intro 23212
mp 766 2909 23213
intro 23214
dne 23215
mp 121 23210 23216
intro 23217
mp 764 2909 2909
intro 23219
intro 23220
mp 766 2909 23221
intro 23222
dne 23223
mp 764 23218 23224
intro 23225
mp 767 2909 2909
intro 23227
intro 23228
mp 769 2909 23229
intro 23230
dne 23231
mp 767 23226 23232
intro 23233
mp 769 2909 16770
intro 23235
dne 23236
mp 722 23234 23237
intro 23238
mp 770 23239 2909
mp 23112 2909 23240
intro 23241
gen 23242
mp 772 2909 23243
intro 23244
dne 23245
intro 23246
gen 23247
mp 23043 23096 23248
gen 23249
mp 775 23030 23250
intro 23251
+ 18736 1
= 23253 69
imp 23254 89
all 23255
imp 23256 89
= 25 18736
imp 23258 89
all 23259
imp 23260 89
= 113 19507
imp 23262 89
all 23263
imp 23264 89
+ 19507 1
= 23266 5
imp 23267 89
all 23268
imp 23269 89
imp 23270 121
imp 23265 23271
spec 18228 9330 18229
spec 23272 59 23273
= 5 9330
spec 18080 9330 18081
= 1 18736
refl 9330
law 23278
subst 23277 9330 5 18754 23279
mp 23275 23276 23280
mp 23261 23274 23281
= 23266 148
imp 23283 89
all 23284
imp 23285 89
imp 722 23286
imp 8623 23287
= 147 19518
imp 23289 89
all 23290
imp 23291 89
imp 108 23292
imp 8679 23293
all 23294
= 282 112
imp 23296 89
all 23297
imp 23298 89
+ 9476 1
= 23300 148
imp 23301 89
all 23302
imp 23303 89
imp 108 23304
imp 23299 23305
all 23306
all 23307
spec 157 5 2909
spec 23308 5 23309
spec 23295 51 23310
spec 23288 1 23311
mp 9059 23312 16803
mp 722 23313 2909
mp 23257 23282 23314
intro 23315
gen 23316
gen 23317
mp 753 23252 23318
intro 23319
+ 21184 1
= 23321 21182
imp 23322 89
all 23323
imp 23324 89
= 11830 18
imp 23326 89
all 23327
imp 23328 89
imp 23329 18225
all 23330
spec 166 5 2909
spec 23331 1 23332
spec 164 51 23333
= 169 21182
imp 23335 89
all 23336
imp 23337 89
= 23321 168
imp 23339 89
all 23340
imp 23341 89
+ 19651 1
= 23343 256
imp 23344 89
all 23345
imp 23346 89
= 23343 5
imp 23348 89
all 23349
imp 23350 89
imp 6155 23351
imp 23347 23352
+ 18891 1
= 23354 17
imp 23355 89
all 23356
imp 23357 89
= 23354 5
imp 23359 89
all 23360
imp 23361 89
imp 108 23362
imp 23358 23363
all 23364
spec 125 21182 2909
spec 23365 6 23366
spec 23353 6861 23367
= 21182 6
imp 21186 23351
spec 110 21182 2909
spec 23370 6 23371
subst 22979 6 11398 21199 22981
subst 21186 11398 6 23373 21183
mp 23369 23372 23374
mp 23342 23368 23375
= 7 21182
imp 23377 89
all 23378
imp 23379 89
= 425 168
imp 23381 89
all 23382
imp 23383 89
imp 186 6155
imp 23384 23385
spec 6902 193 6903
spec 23386 6861 23387
mp 173 23388 2909
= 193 6861
imp 21209 186
spec 110 193 2909
spec 23391 6861 23392
subst 21212 6861 231 21211 21225
subst 21209 231 6861 23394 21227
mp 23390 23393 23395
mp 23380 23389 23396
mp 23338 23376 23397
mp 23325 23334 23398
intro 23399
gen 23400
gen 23401
mp 746 23320 23402
intro 23403
= 12834 825
imp 23405 89
all 23406
imp 23407 89
* 112 64
= 23409 69
spec 23406 64 2909
* 127 9471
= 23412 1
* 731 5
* 19518 17
= 23415 5761
refl 23414
law 23417
subst 23416 731 17 2909 23418
= 1 23415
spec 12819 1 12820
spec 19553 5 23421
subst 23420 23414 23409 23422 23418
subst 23413 23414 69 23419 23423
mp 23410 23411 23424
intro 23425
mp 23408 2909 23426
intro 23427
gen 23428
mp 734 2909 23429
intro 23430
dne 23431
intro 23432
gen 23433
gen 23434
gen 23435
mp 743 23404 23436
intro 23437
+ 6751 1
= 23439 69
imp 23440 89
all 23441
imp 23442 89
= 231 6751
imp 23444 89
all 23445
imp 23446 89
= 23439 5
imp 23448 89
all 23449
imp 23450 89
imp 23451 722
imp 23447 23452
spec 23077 6751 23078
spec 23453 59 23454
= 51 6751
= 51 1
imp 23457 722
spec 110 51 2909
spec 23458 6751 23459
= 1 6751
refl 6751
law 23462
subst 23461 6751 51 6834 23463
mp 23456 23460 23464
mp 23447 23455 23465
= 23439 148
imp 23467 89
all 23468
imp 23469 89
imp 722 23470
imp 954 23471
= 18285 19518
imp 23473 89
all 23474
imp 23475 89
imp 108 23476
imp 836 23477
all 23478
spec 18300 5 18301
spec 23479 51 23480
spec 23472 1 23481
mp 718 23482 2909
mp 722 23483 2909
mp 23443 23466 23484
intro 23485
intro 23486
gen 23487
gen 23488
mp 730 23438 23489
intro 23490
= 51 336
imp 23492 89
all 23493
imp 23494 89
imp 23495 89
imp 334 23496
imp 23497 89
imp 6721 23498
imp 699 23499
all 23500
all 23501
imp 23502 6741
imp 23503 89
imp 23504 89
imp 6714 23505
imp 23506 89
imp 23507 89
all 23508
imp 23509 89
spec 712 51 2909
= 327 6785
imp 23512 89
all 23513
imp 23514 89
+ 6790 325
= 51 23516
imp 23517 89
all 23518
imp 23519 89
imp 23520 89
imp 23515 23521
imp 23522 89
imp 6780 23523
imp 699 23524
all 23525
all 23526
imp 23527 6803
imp 23528 89
imp 23529 89
imp 6765 23530
imp 23531 89
spec 23508 51 2909
mp 23527 2909 6915
mp 6765 23534 6879
intro 23535
mp 23529 6880 23536
intro 23537
mp 23532 23533 23538
intro 23539
mp 23510 23511 23540
intro 23541
mp 714 23491 23542
intro 23543
intro 7084
mp 597 2909 23545
spec 6902 1 6903
spec 20260 5 23547
mp 186 23548 2909
mp 204 23549 2909
mp 6884 6885 23550
intro 23551
dne 23552
intro 23553
mp 689 23546 23554
intro 23555
intro 23556
gen 23557
gen 23558
mp 695 23544 23559
intro 23560
= 0 244
imp 23562 89
all 23563
imp 23564 89
imp 23565 89
imp 242 23566
imp 23567 89
= 0 265
imp 23569 89
all 23570
imp 23571 89
imp 23572 89
imp 262 23573
imp 23574 89
= 3071 263
imp 23576 89
all 23577
imp 23578 89
imp 23579 280
= 282 287
imp 23581 89
all 23582
imp 23583 89
= 288 389
imp 3116 463
imp 23586 89
imp 23587 89
imp 23585 23588
imp 23589 89
imp 23590 89
all 23591
imp 23592 89
imp 23593 89
all 23594
imp 23595 89
imp 23596 89
all 23597
imp 23598 89
imp 23599 89
all 23600
imp 23601 89
imp 23584 23602
imp 23603 89
imp 23580 23604
imp 23605 89
imp 488 3156
all 23607
all 23608
imp 23609 525
imp 23610 89
imp 23611 89
imp 304 23612
imp 23613 89
imp 23614 89
all 23615
imp 23616 89
imp 23617 89
all 23618
imp 23619 89
imp 23620 538
imp 23621 89
imp 23622 89
imp 23606 23623
imp 23624 89
imp 23625 89
all 23626
imp 23627 89
imp 23628 89
all 23629
imp 23630 89
= 0 560
imp 23632 89
all 23633
imp 23634 89
imp 23635 89
imp 558 23636
imp 23637 89
imp 23638 89
imp 23631 23639
imp 23640 89
imp 23641 89
imp 23575 23642
imp 23643 89
imp 23644 89
all 23645
imp 23646 89
imp 23647 89
all 23648
imp 23649 89
imp 255 23650
all 23651
imp 23652 89
imp 23568 23653
imp 23654 89
imp 23655 89
imp 23568 23656
imp 23657 89
imp 23658 89
all 23659
imp 23660 89
spec 591 0 2909
* 51 0
s 23663
= 231 23664
imp 23665 89
all 23666
imp 23667 89
* 1 23664
+ 23669 0
= 0 23670
imp 23671 89
all 23672
imp 23673 89
imp 23674 89
imp 23668 23675
imp 23676 89
* 256 0
s 23678
= 169 23679
imp 23680 89
all 23681
imp 23682 89
* 1 23679
+ 23684 17
= 0 23685
imp 23686 89
all 23687
imp 23688 89
imp 23689 89
imp 23683 23690
imp 23691 89
* 552 0
s 23693
= 551 23694
imp 23695 89
all 23696
imp 23697 89
* 1 23694
+ 23699 18
= 0 23700
imp 23701 89
all 23702
imp 23703 89
imp 23704 89
imp 23698 23705
imp 23706 89
imp 23707 89
imp 2564 23708
imp 23709 89
imp 23710 89
imp 23692 23711
imp 23712 89
imp 23713 89
all 23714
imp 23715 89
imp 23716 89
all 23717
imp 23718 89
imp 255 23719
all 23720
imp 23721 89
imp 23677 23722
imp 23723 89
imp 23724 89
imp 23677 23725
imp 23726 89
spec 23659 0 2909
spec 235 23663 2909
mp 23668 2909 23729
* 0 23664
+ 23731 0
= 0 23732
spec 23672 0 2909
= 1 23732
= 23732 1
+ 0 0
= 23732 6843
= 23731 1
* 0 51
spec 49 51 2909
= 23731 48
= 23664 193
mul0 51
law 23744
refl 23664
law 23746
subst 23743 23663 0 23745 23747
refl 23731
law 23749
subst 23742 23664 51 23748 23750
subst 23739 23740 0 23741 23751
refl 23732
law 23753
subst 23738 23731 0 23752 23754
subst 23736 23737 0 8993 23755
subst 23735 23732 0 23756 23754
mp 23733 23734 23757
intro 23758
mp 23674 23730 23759
intro 23760
mp 23677 2909 23761
mp 23721 23762 20271
intro 23763
mp 23724 23762 23764
intro 23765
mp 23727 23728 23766
intro 23767
mp 23661 23662 23768
intro 23769
gen 23770
gen 23771
mp 595 23561 23772
intro 23773
imp 97 235
spec 175 0 2909
spec 23775 1 23776
mp 97 23777 7081
gen 23778
mp 236 23774 23779
intro 23780
imp 117 89
= 221 220
* 112 193
= 220 23784
imp 23785 7967
imp 1981 23786
= 23784 221
= 112 5
imp 23788 23789
imp 18225 23790
all 23791
spec 226 5 2909
spec 23792 17 23793
spec 23787 1 23794
imp 23104 840
spec 206 17 2909
spec 23796 5 23797
mp 23782 23798 2909
mp 851 23795 23799
* 112 6
= 1 23801
refl 220
law 23803
subst 23802 220 221 2909 23804
mp 23783 23800 23805
subst 6420 5 17 23806 6422
mp 37 2909 23807
intro 23808
= 23784 220
imp 23810 7965
imp 132 23811
* 127 193
= 23813 221
= 127 5
imp 23814 23815
imp 16596 23816
all 23817
spec 226 17 2909
spec 23818 5 23819
spec 23812 1 23820
mp 117 23821 2909
mp 222 23822 2909
mp 37 2909 23823
intro 23824
mp 23782 23809 23825
intro 23826
dne 23827
intro 23828
gen 23829
gen 23830
gen 23831
mp 230 23781 23832
intro 23833
= 22405 0
= 127 128
= 1 9166
refl 9097
law 23838
subst 23837 9097 112 19658 23839
subst 23836 0 1 7117 23840
subst 9462 113 17 2909 23841
intro 23842
= 22975 0
= 13087 0
imp 23845 191
spec 218 64 2909
spec 23846 1 23847
+ 9471 5
= 23849 1
= 1 23113
mulS 1 5
law 23852
refl 22405
law 23854
subst 23851 22405 22975 23853 23855
subst 23850 22405 0 2909 23856
mp 23844 23848 23857
mp 191 23843 23858
intro 23859
+ 23801 22405
+ 23801 0
= 23861 23862
+ 1 23113
= 23864 6843
= 23113 0
imp 23865 23866
+ 1 23118
= 23868 13
= 23118 5
imp 23869 23870
all 23871
spec 46 22405 2909
spec 23872 0 23873
spec 23867 23801 23874
* 127 168
+ 23876 23113
= 23877 1
* 113 6
* 11829 168
= 23880 1
* 17 6
* 112 168
= 23883 1
+ 23876 0
= 1 23885
add0 23801
law 23887
refl 23862
law 23889
subst 23886 23862 23801 23888 23890
= 1 23876
refl 23801
law 23893
subst 23892 23801 23882 2909 23894
subst 23884 23801 23862 23891 23895
* 1 168
= 23880 23897
refl 23879
law 23899
subst 23898 113 17 2909 23900
subst 23881 23882 23862 23896 23901
+ 6781 112
+ 64 23903
+ 1 23904
= 1 23880
* 16606 11398
+ 5 127
* 23908 21166
= 23909 1
+ 1 64
+ 23911 23903
+ 21439 1
+ 5 13087
= 23913 23914
spec 22 64 18683
spec 23915 23903 23916
* 1 11398
* 112 11398
+ 23918 23919
* 5 21166
* 127 21166
+ 23921 23922
= 23923 1
+ 23911 23919
+ 21439 23922
= 23926 23913
= 23922 1
+ 112 6781
spec 19109 6781 19110
+ 19507 148
* 127 51
+ 23932 146
= 23933 1
+ 112 148
+ 127 146
= 23936 128
refl 23935
law 23938
subst 23937 148 6781 20028 23939
= 23933 21749
spec 53 112 2909
refl 23931
law 23943
subst 23941 19507 112 23942 23944
subst 23934 23935 23929 23940 23945
* 127 231
+ 23932 12834
= 23947 23948
spec 21517 51 21518
spec 23949 5 23950
subst 23928 23931 23929 23946 23951
subst 23928 23929 23903 23930 23952
refl 23925
law 23954
subst 23927 23919 23903 23953 23955
+ 1 23922
= 23923 23957
= 23921 1
+ 52 64
+ 9330 9471
+ 1 9471
= 23961 23962
refl 23960
law 23964
subst 23963 52 1 9333 23965
spec 18796 5 18797
subst 23959 23960 23911 23966 23967
refl 23920
law 23969
subst 23958 23918 23911 23968 23970
subst 23924 23925 23912 23956 23971
* 23908 1
+ 59 12834
= 23973 23974
spec 79 112 18807
spec 23975 11398 23976
subst 23910 23920 23912 23972 23977
subst 23910 23912 23905 23917 23978
* 16606 6
* 23908 168
= 23981 23973
refl 23980
law 23983
subst 23982 6 11398 21199 23984
spec 19109 1 19110
subst 23898 113 16606 23986 23900
subst 23881 23980 23907 23985 23987
subst 23881 23907 23905 23979 23988
subst 23906 23879 23905 23989 23900
+ 23903 23911
+ 5965 127
+ 23992 21439
= 23993 1
+ 64 112
+ 1 23995
+ 6781 23996
+ 9471 127
+ 5 23998
+ 5965 23999
= 24000 1
+ 6781 23995
+ 1 24002
+ 5965 23998
+ 5 24004
= 24005 8
+ 5965 13087
+ 9471 20627
= 24007 24008
spec 21641 64 21642
spec 24009 112 24010
refl 24003
law 24012
subst 24006 24002 23904 24011 24013
spec 21641 1 21642
spec 20629 23995 24015
subst 24001 24003 23905 24014 24016
+ 112 23911
+ 6781 24018
+ 127 21439
+ 5965 24020
= 24021 20627
= 24020 1
+ 112 64
+ 1 24024
+ 127 9471
+ 5 24026
= 24027 8
spec 19109 64 19110
refl 24025
law 24030
subst 24028 24024 23995 24029 24031
spec 19130 64 19131
subst 24023 24025 23996 24032 24033
refl 24019
law 24035
subst 24022 24018 23996 24034 24036
+ 23992 1
+ 5965 128
= 24038 24039
+ 2318 5
+ 24041 1
= 24042 21637
all 24043
spec 23 6781 2909
spec 24044 112 24045
spec 24040 23911 24046
subst 23994 24019 23997 24037 24047
subst 23994 23997 23905 24017 24048
+ 23903 22405
+ 23992 23113
= 24051 24038
= 23113 1
= 23113 59
subst 24054 6 11398 21199 23855
subst 24053 23918 23911 23968 24055
refl 24050
law 24057
subst 24052 22405 23911 24056 24058
= 23877 23864
= 23876 1
= 23876 12834
subst 24062 6 11398 21199 23894
subst 24061 23919 23903 23953 24063
refl 23861
law 24065
subst 24060 23801 23903 24064 24066
subst 23878 24050 23991 24059 24067
subst 23878 23991 23905 24049 24068
subst 23878 23905 23879 23990 24069
subst 23878 23879 23862 23902 24070
mp 23863 23875 24071
mp 23835 23860 24072
mp 7965 2909 24073
intro 24074
gen 24075
mp 116 2909 24076
intro 24077
dne 24078
intro 24079
intro 24080
gen 24081
gen 24082
gen 24083
mp 227 23834 24084
intro 24085
+ 5 193
= 24087 0
= 193 0
imp 24088 24089
imp 217 24090
all 24091
= 6843 0
imp 24093 596
ind 217
mp 24094 24095 23545
= 9 0
nz 8
law 24098
= 550 1
+ 17 6
= 1 24101
addS 5 1
law 24103
refl 24087
law 24105
subst 24102 24087 9 24104 24106
subst 24100 24087 0 2909 24107
mp 24097 24099 24108
intro 24109
dne 24110
intro 24111
intro 24112
gen 24113
mp 24092 24096 24114
gen 24115
mp 219 24086 24116
intro 24117
spec 6385 1 6386
mp 108 24119 2909
mp 187 24120 2909
mp 186 23548 24121
mp 204 24122 2909
mp 6884 6885 24123
intro 24124
dne 24125
intro 24126
intro 24127
gen 24128
gen 24129
mp 215 24118 24130
intro 24131
spec 1974 1 2909
= 8068 1
= 1 133
refl 135
law 24136
subst 24135 135 17 2909 24137
subst 7989 17 135 24138 7991
= 8068 128
+ 51 16606
+ 112 193
+ 127 6
= 1 24143
= 24143 1
+ 112 231
+ 127 11398
= 24147 1
+ 51 113
+ 51 11829
= 24150 231
refl 24149
law 24152
subst 24151 113 16606 23986 24153
+ 127 231
+ 51 128
= 24155 24156
spec 19121 51 19122
spec 24157 1 24158
subst 24148 24149 24141 24154 24159
= 24143 128
refl 24142
law 24162
subst 24161 193 231 21227 24163
subst 24145 24146 24141 24160 24164
subst 24144 24142 24141 24165 24163
+ 19462 1
+ 18869 5
= 24168 1
+ 18869 1
= 24170 24156
spec 11402 112 11403
spec 24171 1 24172
subst 24169 24149 24141 24154 24173
= 8068 13
refl 425
law 24176
subst 24175 256 19462 19668 24177
subst 24134 24167 24141 24174 24178
subst 24134 24141 24142 24166 24179
subst 24140 193 5 21959 24180
subst 24134 135 17 24139 24181
mp 1939 24133 24182
intro 24183
mp 1976 2909 24184
intro 24185
gen 24186
mp 196 7130 24187
intro 24188
dne 24189
mp 1942 2909 24190
intro 24191
= 112 113
= 1 9097
refl 9089
law 24195
subst 24194 9089 17 21587 24196
subst 24193 0 1 7117 24197
subst 7969 25 5 2909 24198
mp 37 2909 24199
intro 24200
dne 24201
mp 1942 2909 24202
intro 24203
mp 192 24192 24204
intro 24205
dne 24206
mp 1942 2909 24207
intro 24208
gen 24209
mp 107 2909 24210
intro 24211
dne 24212
intro 24213
intro 24214
gen 24215
gen 24216
mp 211 24132 24217
intro 24218
imp 1543 7867
all 24220
imp 206 24221
all 24222
imp 97 89
imp 24224 7048
all 24225
ind 206
mp 97 2909 7081
intro 24228
dne 24229
intro 24230
gen 24231
mp 24226 24227 24232
spec 175 1 2909
spec 174 17 24234
spec 23796 1 2909
= 388 6
imp 24237 89
all 24238
imp 24239 89
imp 1091 24240
spec 175 17 2909
spec 24241 1 24242
mp 121 24243 2909
subst 4959 193 5 21959 24244
mp 1942 2909 24245
intro 24246
mp 765 24236 24247
mp 757 24235 24248
subst 23100 193 5 21959 24249
mp 6936 2909 24250
intro 24251
gen 24252
mp 196 7130 24253
intro 24254
dne 24255
mp 7867 2909 24256
intro 24257
spec 97 6 2909
subst 7926 0 1 7117 24259
mp 7867 2909 24260
intro 24261
mp 192 24258 24262
intro 24263
dne 24264
intro 24265
gen 24266
intro 24267
gen 24268
mp 24223 24233 24269
mp 207 24219 24270
intro 24271
imp 24089 89
= 6 193
imp 24274 89
all 24275
imp 24276 89
imp 24273 24277
imp 198 24278
all 24279
imp 596 89
= 0 193
imp 24282 89
all 24283
imp 24284 89
imp 24281 24285
ind 198
mp 596 2909 7084
intro 24288
dne 24289
intro 24290
mp 24286 24287 24291
= 193 193
spec 24275 1 2909
refl 193
law 24295
mp 24293 24294 24296
intro 24297
intro 24298
intro 24299
gen 24300
mp 24280 24292 24301
mp 199 24272 24302
intro 24303
spec 110 1 2909
spec 109 5 24305
subst 6420 5 1 2909 6422
mp 5078 24306 24307
mp 204 23549 24308
mp 6884 6885 24309
intro 24310
intro 24311
gen 24312
gen 24313
mp 190 24304 24314
intro 24315
nz 1
law 24317
= 24087 9087
+ 1 6
= 24320 6843
= 6 0
imp 24321 24322
+ 1 168
= 24324 13
= 168 5
imp 24325 24326
all 24327
spec 46 193 2909
spec 24328 0 24329
spec 24323 5 24330
= 24101 1
= 1 9089
refl 9087
law 24334
subst 24333 9087 5 9325 24335
subst 21165 5 9087 24336 2909
+ 17 11398
= 24338 1
+ 17 231
= 24340 21175
spec 18964 51 18965
spec 24341 1 24342
subst 24339 11400 21162 21173 24343
= 24101 25
subst 24345 193 231 21227 24106
subst 24332 20122 21162 24344 24346
subst 24332 21162 7 21204 24347
subst 24332 7 9087 24337 24348
mp 24319 24331 24349
mp 24089 24318 24350
mp 89 2909 24351
intro 24352
gen 24353
mp 179 2909 24354
intro 24355
dne 24356
intro 24357
gen 24358
mp 182 24316 24359
intro 24360
spec 23382 1 2909
+ 256 5
= 24363 193
= 1 135
refl 25
law 24366
subst 24365 25 5 2909 24367
subst 6420 5 25 24368 6422
= 24363 1
+ 51 42
s 25
= 1 4842
= 4842 1
+ 42 51
+ 5 112
+ 24376 51
= 24377 1
+ 1 21166
spec 20123 17 20125
+ 1 21184
+ 5 19651
= 24382 8
refl 24381
law 24384
subst 24383 21184 21166 21582 24385
+ 24376 1
= 24387 18962
spec 22 17 18683
spec 24388 51 24389
subst 24378 24381 24379 24386 24390
subst 24378 24379 24371 24380 24391
s 42
= 1 24377
+ 42 0
s 24395
+ 24376 0
s 24397
= 24398 193
add0 42
law 24400
refl 24396
law 24402
subst 24399 24395 42 24401 24403
addS 42 0
law 24405
subst 24378 24396 24393 24404 24406
refl 24375
law 24408
subst 24394 24375 24393 24407 24409
= 4842 193
spec 16607 1 16608
refl 24372
law 24413
subst 24411 25 42 24412 24414
subst 24374 24393 24375 24410 24415
subst 24374 24375 24371 24392 24416
subst 24373 24372 24371 24417 24414
+ 19462 5
= 24419 1
+ 51 135
= 24421 231
refl 21175
law 24423
subst 24422 25 42 24412 24424
= 24167 24149
spec 11402 17 11403
spec 24426 1 24427
subst 24420 21175 24371 24425 24428
= 24363 13
refl 169
law 24431
subst 24430 168 21166 21597 24432
subst 24370 21174 24371 24429 24433
subst 24370 24371 24372 24418 24434
subst 24364 25 5 24369 24435
mp 170 24362 24436
intro 24437
mp 23384 2909 24438
intro 24439
gen 24440
mp 107 2909 24441
intro 24442
dne 24443
intro 24444
gen 24445
gen 24446
mp 176 24361 24447
intro 24448
spec 130 1 2909
+ 113 5
= 24451 18
= 11830 113
= 11829 112
imp 24453 24454
= 16302 8
= 16301 5
imp 24456 24457
all 24458
spec 40 113 2909
spec 24459 17 24460
spec 24455 5 24461
+ 11829 17
= 24463 1
+ 1 24376
+ 133 5
= 1 24466
= 24466 1
+ 17 127
+ 24469 5
= 24470 1
+ 5 16606
spec 32 112 18980
+ 17 11829
= 24474 25
refl 18962
law 24476
subst 24475 113 16606 23986 24477
+ 24469 1
+ 17 128
= 24479 24480
spec 18642 112 18643
spec 24481 1 24482
subst 24471 18962 24472 24478 24483
subst 24471 24472 24465 24473 24484
= 24466 13
spec 19109 5 19110
refl 159
law 24488
subst 24486 135 24376 24487 24489
subst 24468 24387 24465 24485 24490
subst 24467 159 24465 24491 24489
+ 16606 5
+ 23908 17
= 24494 1
+ 1 135
+ 5 133
= 24497 8
refl 24496
law 24499
subst 24498 135 24376 24487 24500
+ 23908 1
= 24502 19129
spec 22 112 18683
spec 24503 5 24504
subst 24495 24496 24465 24501 24505
= 24463 42
refl 24451
law 24508
subst 24507 113 16606 23986 24509
subst 24464 24493 24465 24506 24510
subst 24464 24465 159 24492 24511
subst 24464 159 18 2909 24512
mp 24452 24462 24513
mp 114 24450 24514
intro 24515
mp 132 2909 24516
intro 24517
gen 24518
mp 162 2909 24519
intro 24520
dne 24521
intro 24522
gen 24523
gen 24524
gen 24525
mp 167 24449 24526
intro 24527
+ 12823 1
= 24529 146
imp 24530 89
all 24531
imp 24532 89
+ 12825 1
= 24534 12823
imp 24535 89
all 24536
imp 24537 89
+ 6781 12834
+ 12823 24539
= 24540 146
spec 24536 24539 2909
+ 5965 64
+ 12825 24543
= 24544 9504
= 1 18540
refl 936
law 24547
subst 24546 936 127 2909 24548
subst 14329 127 936 24549 14455
* 18540 5
+ 5965 24551
+ 12825 24552
* 18540 1
= 24553 24554
= 1 11829
refl 113
law 24557
subst 24556 113 17 2909 24558
subst 7989 17 113 24559 7991
= 24553 1
+ 6781 2318
+ 12863 24562
+ 64 24563
* 936 113
* 18540 11829
= 1 24566
= 24566 1
+ 5 263
* 24569 16606
+ 17 426
* 24571 23908
= 24572 1
+ 64 6781
+ 12863 2318
+ 24574 24575
+ 9471 5965
+ 5684 5869
+ 24577 24578
= 24579 1
+ 6781 24575
+ 64 24581
+ 5965 24578
+ 9471 24583
= 24584 13087
+ 5965 18614
+ 5684 20627
= 24586 24587
spec 21641 12863 21642
spec 24588 2318 24589
refl 24582
law 24591
subst 24585 24581 24563 24590 24592
+ 24577 1
= 24594 24008
spec 13998 6781 13999
spec 24595 24575 24596
subst 24580 24582 24564 24593 24597
* 5 16606
* 263 16606
+ 24599 24600
* 17 23908
* 426 23908
+ 24602 24603
= 24604 1
+ 24574 24600
+ 24577 24603
= 24607 24594
= 24603 1
+ 12871 12823
+ 10240 12825
= 24611 1
+ 12863 12823
+ 5684 12825
= 24614 18614
refl 24613
law 24616
subst 24615 12823 2318 12828 24617
+ 1 12825
= 24611 24619
refl 24610
law 24621
subst 24620 12871 12863 12876 24622
subst 24612 24613 24575 24618 24623
* 426 8
+ 10240 9454
= 24625 24626
spec 12951 1 12952
spec 24627 112 24628
subst 24609 24610 24575 24624 24629
refl 24606
law 24631
subst 24608 24600 24575 24630 24632
+ 1 24603
= 24604 24634
= 24602 1
+ 59 6781
+ 69 5965
= 24638 21461
refl 24637
law 24640
subst 24639 59 64 13099 24641
spec 72 112 13519
subst 24636 24637 24574 24642 24643
refl 24601
law 24645
subst 24635 24599 24574 24644 24646
subst 24605 24606 24576 24633 24647
* 24571 1
+ 70 9454
= 24649 24650
spec 13133 263 13134
spec 24651 16606 24652
subst 24573 24601 24576 24648 24653
subst 24573 24576 24564 24598 24654
* 24569 113
* 24571 11829
= 24657 24649
refl 24656
law 24659
subst 24658 113 16606 23986 24660
* 1 11829
= 24566 24662
spec 11503 5 11504
refl 24565
law 24665
subst 24663 936 24569 24664 24666
subst 24568 24656 24570 24661 24667
subst 24568 24570 24564 24655 24668
subst 24567 24565 24564 24669 24666
+ 12863 6781
+ 64 24671
+ 2318 24672
+ 5684 5965
+ 9471 24674
+ 5869 24675
= 24676 1
+ 2318 24671
+ 64 24678
+ 5869 24674
+ 9471 24680
= 24681 13087
= 24680 1
+ 2318 6781
+ 12863 24684
+ 5869 5965
+ 5684 24686
= 24687 18614
+ 5869 1
+ 1 5869
= 24689 24690
spec 15 2318 2909
spec 24691 6781 24692
refl 24685
law 24694
subst 24688 24684 24562 24693 24695
+ 5869 18614
+ 5684 24689
= 24697 24698
+ 5903 8
+ 5903 1
+ 5 24701
= 24700 24702
all 24703
spec 34 2318 2909
spec 24704 12863 24705
spec 24699 6781 24706
subst 24683 24685 24563 24696 24707
refl 24679
law 24709
subst 24682 24678 24563 24708 24710
+ 5869 13087
+ 9471 24689
= 24712 24713
spec 24704 64 24705
spec 24714 24671 24715
subst 24677 24679 24564 24711 24716
* 936 1
+ 6781 24718
+ 2318 24719
+ 5869 24552
= 24721 24689
= 24552 1
+ 64 12863
+ 6781 24724
+ 9471 5684
+ 5965 24726
= 24727 1
+ 6781 12863
+ 64 24729
+ 5965 5684
+ 9471 24731
= 24732 13087
spec 21462 12863 21463
refl 24730
law 24735
subst 24733 24729 24671 24734 24736
spec 24009 12863 24010
subst 24728 24730 24672 24737 24738
= 24552 20627
= 24551 1
* 24569 1
* 24571 5
= 24743 1
+ 59 12871
+ 69 10240
= 24746 1
+ 64 12871
+ 9471 10240
= 24749 13087
refl 24748
law 24751
subst 24750 12871 12863 12876 24752
= 24746 13533
refl 24745
law 24755
subst 24754 59 64 13099 24756
subst 24747 24748 24724 24753 24757
spec 24651 1 24652
subst 24744 24745 24724 24758 24759
= 24551 64
refl 24718
law 24762
subst 24761 936 24569 24664 24763
subst 24741 24742 24724 24760 24764
refl 24719
law 24766
subst 24740 24718 24724 24765 24767
subst 24723 24725 24672 24739 24768
refl 24720
law 24770
subst 24722 24719 24672 24769 24771
+ 1 24552
= 24553 24773
+ 12823 24719
refl 24775
law 24776
subst 24774 12823 2318 12828 24777
subst 24561 24720 24673 24772 24778
subst 24561 24673 24564 24717 24779
subst 24561 24564 24565 24670 24780
subst 24555 113 17 24560 24781
subst 24545 936 127 24550 24782
mp 24541 24542 24783
intro 24784
mp 24538 2909 24785
intro 24786
gen 24787
mp 116 2909 24788
intro 24789
dne 24790
mp 24533 2909 24791
intro 24792
gen 24793
mp 131 2909 24794
intro 24795
dne 24796
intro 24797
intro 24798
gen 24799
gen 24800
gen 24801
gen 24802
mp 158 24528 24803
intro 24804
+ 1271 1
= 24806 133
imp 24807 89
all 24808
imp 24809 89
+ 7532 1
= 24811 1271
imp 24812 89
all 24813
imp 24814 89
+ 1271 8
= 24816 133
spec 24813 8 2909
+ 7532 18
= 24819 16606
+ 18540 1
= 24819 24821
= 24819 1
+ 112 263
+ 5 24824
+ 1 24825
+ 936 113
+ 18540 11829
= 1 24828
= 24828 1
+ 24569 16606
+ 24571 23908
= 24832 1
+ 1 24824
+ 5 24834
spec 32 24824 18980
+ 263 16606
+ 5 24837
+ 426 23908
+ 17 24839
= 24840 25
= 24839 1
+ 1 1271
+ 5 7532
= 24844 8
spec 11503 112 11504
refl 24843
law 24847
subst 24845 1271 24824 24846 24848
+ 426 8
+ 5 1340
= 24850 24851
spec 11364 1 11365
spec 24852 112 24853
subst 24842 24843 24834 24849 24854
refl 24838
law 24856
subst 24841 24837 24834 24855 24857
+ 24571 1
+ 17 1340
= 24859 24860
spec 18642 263 18643
spec 24861 16606 24862
subst 24833 24838 24835 24858 24863
subst 24833 24835 24826 24836 24864
+ 24569 113
+ 24571 11829
= 24867 24859
refl 24866
law 24869
subst 24868 113 16606 23986 24870
+ 1 11829
= 24828 24872
refl 24827
law 24874
subst 24873 936 24569 24664 24875
subst 24830 24866 24831 24871 24876
subst 24830 24831 24826 24865 24877
subst 24829 24827 24826 24878 24875
+ 24824 13
+ 127 426
+ 24881 18692
= 24882 1
+ 1 24569
+ 112 24884
+ 5 24571
+ 127 24886
= 24887 1
+ 112 24569
+ 1 24889
+ 127 24571
+ 5 24891
= 24892 8
+ 127 25
= 24894 24480
spec 19121 5 19122
spec 24895 263 24896
refl 24890
law 24898
subst 24893 24889 24825 24897 24899
spec 19130 24569 19131
subst 24888 24890 24826 24900 24901
+ 263 13
+ 112 24903
+ 426 18692
+ 127 24905
= 24906 128
= 24905 1
+ 1 936
+ 5 18540
= 24910 8
refl 24909
law 24912
subst 24911 936 24569 24664 24913
spec 24852 5 24853
subst 24908 24909 24884 24914 24915
refl 24904
law 24917
subst 24907 24903 24884 24916 24918
+ 24881 1
+ 127 1340
= 24920 24921
+ 936 1
= 24923 19118
all 24924
spec 23 112 2909
spec 24925 263 24926
spec 24922 13 24927
subst 24883 24904 24885 24919 24928
subst 24883 24885 24826 24902 24929
+ 24824 8
+ 24881 18
= 24932 24920
refl 24931
law 24934
subst 24933 8 13 18922 24935
+ 1 18
= 24819 24937
refl 24816
law 24939
subst 24938 1271 24824 24846 24940
subst 24823 24931 24880 24936 24941
subst 24823 24880 24826 24930 24942
subst 24823 24826 24827 24879 24943
subst 24822 113 17 24560 24944
subst 24820 936 127 24550 24945
mp 24817 24818 24946
intro 24947
mp 24815 2909 24948
intro 24949
gen 24950
mp 116 2909 24951
intro 24952
dne 24953
mp 24810 2909 24954
intro 24955
gen 24956
mp 131 2909 24957
intro 24958
dne 24959
intro 24960
intro 24961
gen 24962
gen 24963
gen 24964
gen 24965
mp 145 24805 24966
intro 24967
= 11831 17
spec 23297 8 2909
+ 263 18
= 24971 1
= 24971 13
= 1 16301
subst 24974 11829 112 2909 16430
subst 7440 112 11829 24975 7442
+ 1 23908
+ 16301 5
= 1 24978
= 24978 1
+ 16603 5
= 24981 1
+ 5 14431
spec 32 127 18980
+ 17 936
= 24985 25
spec 13978 1 13979
refl 19129
law 24988
subst 24986 128 14431 24987 24989
+ 16603 1
+ 17 282
= 24991 24992
spec 18642 127 18643
spec 24993 1 24994
subst 24982 19129 24983 24990 24995
subst 24982 24983 24977 24984 24996
= 24978 13
spec 13978 5 13979
refl 11830
law 25000
subst 24998 11829 23908 24999 25001
subst 24980 24502 24977 24997 25002
subst 24979 11830 24977 25003 25001
+ 127 13
+ 263 18692
= 25006 1
+ 5 16301
= 25008 8
refl 24872
law 25010
subst 25009 11829 23908 24999 25011
all 24852
spec 34 127 2909
spec 25013 1 25014
spec 19120 5 25015
subst 25007 24872 24977 25012 25016
= 24971 282
refl 11831
law 25019
subst 25018 8 13 18922 25020
subst 24972 25005 24977 25017 25021
subst 24972 24977 11830 25004 25022
subst 24973 11829 112 24976 25023
subst 24972 113 17 24560 25024
mp 24969 24970 25025
intro 25026
mp 23299 2909 25027
intro 25028
gen 25029
mp 116 2909 25030
intro 25031
dne 25032
mp 18225 2909 25033
intro 25034
gen 25035
mp 116 2909 25036
intro 25037
dne 25038
intro 25039
intro 25040
gen 25041
gen 25042
gen 25043
mp 126 24968 25044
intro 25045
= 9087 1
spec 106 0 2909
= 9089 1
subst 25049 5 1 2909 9325
mp 25047 25048 25050
intro 25051
intro 25052
gen 25053
gen 25054
mp 111 25046 25055
intro 25056
= 6861 193
spec 100 51 2909
= 1 6
subst 25060 193 231 21227 24296
subst 21213 231 193 25061 21211
mp 25058 25059 25062
intro 25063
gen 25064
mp 103 25057 25065
intro 25066
spec 95 1 2909
spec 3 1 2909
mp 3 25068 25069
intro 25070
gen 25071
mp 98 25067 25072
intro 25073
= 6843 1
spec 90 0 2909
mp 25075 25076 21217
intro 25077
gen 25078
mp 93 25074 25079
intro 25080
* 69 193
* 17 221
= 25082 25083
imp 84 25084
all 25085
* 1 0
* 5 25087
= 663 25088
ind 84
* 69 0
= 25091 1
* 5 0
* 17 0
= 25094 70
= 1 25093
mul0 1
law 25097
refl 25087
law 25099
subst 25096 25087 0 25098 25100
refl 25093
law 25102
subst 25095 0 25087 25101 25103
= 1 25094
mul0 5
law 25106
subst 25105 25093 0 25107 25103
subst 7075 25093 25088 25104 25108
mul0 59
law 25110
subst 25092 0 25088 25109 25111
mp 25089 25090 25112
* 825 6
= 25114 1
+ 82 69
* 825 5
+ 25117 825
= 25118 1
+ 83 69
+ 21882 825
= 25121 1
+ 59 5
* 17 25123
+ 69 17
* 112 25125
= 25126 731
= 1 23882
mulS 5 1
law 25129
refl 221
law 25131
subst 25128 221 25123 25130 25132
refl 25124
law 25134
subst 25127 25123 221 25133 25135
= 1 25126
+ 69 1
* 112 25138
+ 21882 731
= 25139 25140
spec 19521 59 19522
spec 25141 5 25142
subst 25137 25124 25120 25143 25135
subst 25122 25124 25083 25136 25144
= 25118 20971
refl 25116
law 25147
subst 25146 82 83 2909 25148
subst 25119 25120 25083 25145 25149
mulS 69 1
law 25151
subst 25115 25116 25083 25150 25152
intro 25153
gen 25154
mp 25086 25113 25155
gen 25156
gen 25157
mp 87 25081 25158
intro 25159
* 4282 5
= 25161 1
* 1 18
* 5 4282
= 25164 1
+ 5761 64
+ 6781 9471
= 25167 1
+ 70 64
+ 148 9471
+ 148 1
= 25170 25171
spec 66 1 2909
spec 65 5 25173
refl 25169
law 25175
subst 25172 64 59 25174 25176
= 25167 23962
spec 65 17 25173
refl 25166
law 25180
subst 25178 5761 70 25179 25181
subst 25168 25169 77 25177 25182
* 5 113
+ 6781 59
= 25184 25185
spec 73 17 18782
spec 25186 5 25187
subst 25165 25166 77 25183 25188
* 4282 1
* 1 4282
= 25190 25191
spec 66 18 2909
spec 25192 1 25193
subst 25162 25163 77 25189 25194
gen 25195
gen 25196
gen 25197
mp 81 25160 25198
intro 25199
* 17 24087
+ 69 220
= 25201 25202
imp 72 25203
all 25204
* 5 6843
+ 59 25093
= 25206 25207
ind 72
* 17 9087
= 25210 1
= 69 1
+ 59 0
+ 69 0
= 25214 25138
refl 25213
law 25216
subst 25215 0 25093 25108 25217
= 1 25214
add0 59
law 25220
subst 25219 25213 59 25221 25217
subst 25212 25213 25207 25218 25222
= 25210 70
refl 25206
law 25225
subst 25224 6843 1 21217 25226
subst 25211 59 25207 25223 25227
mp 25208 25209 25228
* 112 24101
= 25230 1
* 17 9
* 112 550
= 25233 1
+ 68 17
* 112 18
+ 25236 112
= 25237 1
+ 71 17
+ 825 148
+ 25240 112
= 25241 1
+ 70 17
+ 69 25243
+ 148 112
+ 825 25245
+ 825 1
= 25246 25247
mulS 17 1
law 25249
subst 23802 220 25243 25250 23804
refl 25244
law 25252
subst 25248 25243 220 25251 25253
+ 25240 1
+ 825 25171
= 25255 25256
+ 14172 5
+ 25258 1
+ 14172 8
= 25259 25260
all 25261
spec 23 69 2909
spec 25262 70 25263
spec 25257 17 25264
subst 25242 25244 25202 25254 25265
= 25237 16606
refl 25235
law 25268
subst 25267 68 71 2909 25269
subst 25238 25239 25202 25266 25270
mulS 17 8
law 25272
subst 25234 25235 25202 25271 25273
= 25230 731
refl 25201
law 25276
subst 25275 24087 9 24104 25277
subst 25231 25232 25202 25274 25278
intro 25279
gen 25280
mp 25205 25229 25281
gen 25282
gen 25283
mp 75 25200 25284
intro 25285
= 221 22741
imp 65 25287
all 25288
= 25087 48
ind 65
= 25093 1
* 0 5
= 1 25293
spec 49 1 2909
refl 48
law 25296
subst 25294 48 0 25295 25297
subst 25292 0 48 25298 25098
mp 25290 25291 25299
= 23882 1
= 25125 1
+ 64 5
= 1 15989
spec 62 1 2909
spec 61 5 25305
refl 22741
law 25307
subst 25304 22741 25303 25306 25308
= 25125 42
refl 25123
law 25311
subst 25310 59 64 2909 25312
subst 25302 25303 22741 25309 25313
subst 25301 25123 22741 25314 25130
intro 25315
gen 25316
mp 25289 25300 25317
gen 25318
mp 67 25286 25319
intro 25320
* 6 193
+ 221 193
= 25322 25323
imp 61 25324
all 25325
+ 25087 0
= 22864 25327
ind 61
= 22868 1
+ 25093 0
= 1 25331
add0 25087
law 25333
refl 25327
law 25335
subst 25332 25327 25087 25334 25336
subst 7075 25087 25327 25337 25101
subst 25330 0 25327 25338 22872
mp 25328 25329 25339
* 168 6
= 25341 1
+ 325 168
= 25343 1
+ 60 6
+ 69 5
+ 25346 168
= 25347 1
+ 60 5
s 25349
+ 25346 17
s 25351
= 25352 1
+ 25123 1
s 25354
+ 25125 5
s 25356
= 25357 1
+ 25123 193
+ 25125 6
= 25360 24320
refl 25359
law 25362
subst 25361 25123 221 25133 25363
= 1 25360
addS 25123 1
law 25366
subst 25365 25359 25355 25367 25363
subst 25358 25359 25323 25364 25368
= 25352 193
+ 25346 1
+ 25138 5
= 25371 25372
+ 919 1
+ 25247 5
= 25374 25375
all 25376
spec 29 59 2909
spec 25377 1 25378
spec 25373 5 25379
refl 25350
law 25381
subst 25370 25349 25354 25380 25382
subst 25353 25355 25323 25369 25383
addS 60 5
law 25385
subst 25348 25350 25323 25384 25386
= 25343 24324
subst 25388 58 60 2909 22988
subst 25344 25345 25323 25387 25389
mulS 6 1
law 25391
subst 25342 22986 25323 25390 25392
intro 25393
gen 25394
mp 25326 25340 25395
gen 25396
mp 63 25321 25397
intro 25398
* 51 193
= 25400 193
imp 56 25401
all 25402
= 23663 0
ind 56
mp 25404 25405 23745
* 51 6
= 25407 1
+ 55 51
+ 237 51
= 25410 1
+ 55 0
s 25412
+ 237 0
s 25414
= 25415 1
s 55
= 238 193
refl 25417
law 25419
subst 25418 55 1 2909 25420
= 25415 193
add0 55
law 25423
refl 25413
law 25425
subst 25422 25412 55 25424 25426
subst 25416 25417 193 25421 25427
addS 55 0
law 25429
subst 25411 25413 193 25428 25430
mulS 51 1
law 25432
subst 25408 25409 193 25431 25433
intro 25434
gen 25435
mp 25403 25406 25436
mp 57 25399 25437
intro 25438
= 9330 1
+ 25087 1
+ 25093 5
= 25442 1
= 25442 13
refl 25441
law 25445
subst 25444 25087 0 25098 25446
subst 25443 2 1 25069 25447
mulS 1 0
law 25449
subst 25440 25441 1 25448 25450
gen 25451
mp 54 25439 25452
intro 25453
* 0 193
= 25455 0
imp 49 25456
all 25457
* 0 0
= 25459 0
ind 49
mul0 0
law 25462
mp 25460 25461 25463
* 0 6
= 25465 1
+ 48 0
+ 25293 0
= 25468 1
add0 48
law 25470
subst 25469 48 0 2909 25471
mulS 0 1
law 25473
subst 25466 25467 0 25472 25474
intro 25475
gen 25476
mp 25458 25464 25477
mp 50 25454 25478
intro 25479
= 113 25
imp 25481 7965
= 128 8
imp 25483 23815
all 25484
spec 40 17 2909
spec 25485 5 25486
spec 25482 1 25487
= 135 1
= 24376 1
spec 14 5 21210
subst 25490 13 8 25491 2909
subst 25489 42 8 25492 24412
mp 36 25488 25493
intro 25494
gen 25495
gen 25496
gen 25497
mp 47 25480 25498
intro 25499
+ 17 193
= 25501 24087
imp 25502 37
imp 38 25503
all 25504
= 9087 6843
imp 25506 104
ind 38
subst 25049 6843 1 21217 2909
subst 6382 9087 1 25509 24336
intro 25510
mp 25507 25508 25511
= 24372 9
inj 25 8
law 25514
+ 112 6
= 25516 1
subst 25517 24087 9 24104 2909
= 1 25516
addS 17 1
law 25520
refl 25501
law 25522
subst 25519 25501 24372 25521 25523
subst 24374 25501 9 25518 25524
mp 25513 25515 25525
mp 36 2909 25526
intro 25527
intro 25528
gen 25529
mp 25505 25512 25530
gen 25531
gen 25532
mp 41 25500 25533
intro 25534
+ 112 18
= 25536 1
+ 4282 5
= 25538 1
+ 18692 1
+ 17 112
+ 25541 1
= 25542 19381
spec 18642 17 18643
spec 25543 1 25544
= 25538 13
spec 16607 5 16608
refl 19
law 25548
subst 25546 18 18692 25547 25549
subst 25539 25540 31 25545 25550
= 1 25538
+ 4282 1
= 25553 19380
spec 11833 5 11834
spec 25554 1 25555
subst 25552 19 20 25556 25549
subst 25537 19 31 25551 25557
gen 25558
gen 25559
gen 25560
mp 35 25535 25561
intro 25562
+ 17 13
+ 135 17
= 1 25565
spec 11833 1 11834
spec 18641 5 25567
refl 26
law 25569
subst 25566 26 25564 25568 25570
= 25536 113
refl 20
law 25573
subst 25572 8 13 18922 25574
subst 25537 25564 26 25571 25575
subst 25539 20 26 25576 25556
gen 25577
gen 25578
gen 25579
mp 30 25563 25580
intro 25581
+ 18 193
+ 17 24087
= 25583 25584
imp 21 25585
all 25586
+ 8 0
+ 5 6843
= 25588 25589
ind 21
+ 18 0
= 25592 1
= 18 25
= 1 9087
refl 6843
law 25596
subst 25595 6843 1 21217 25597
subst 25594 1 6843 25598 8897
add0 8
law 25600
subst 25593 8 25589 25599 25601
mp 25590 25591 25602
+ 4282 6
= 25604 1
s 19
s 25538
= 25607 1
s 20
s 25536
= 25610 1
+ 17 9
+ 112 550
= 25613 113
refl 25612
law 25615
subst 25614 9 24087 24107 25616
= 1 25613
addS 17 8
law 25619
subst 25618 25612 25609 25620 25616
subst 25611 25612 25584 25617 25621
= 25607 193
refl 25606
law 25624
subst 25623 19 20 2909 25625
subst 25608 25609 25584 25622 25626
addS 18 1
law 25628
subst 25605 25606 25584 25627 25629
intro 25630
gen 25631
mp 25587 25603 25632
gen 25633
gen 25634
mp 24 25582 25635
intro 25636
= 24087 21157
imp 14 25638
all 25639
= 6843 2
ind 14
= 1 15327
refl 2
law 25644
subst 25643 2 1 25069 25645
subst 25047 1 2 25646 21217
mp 25641 25642 25647
s 13
= 1 21160
spec 11 1 2909
spec 10 5 25651
subst 25650 21157 25649 25652 21229
= 550 193
refl 9
law 25655
subst 25654 8 13 2909 25656
subst 24100 25649 21157 25653 25657
subst 24332 9 21157 25658 24104
intro 25659
gen 25660
mp 25640 25648 25661
gen 25662
mp 16 25637 25663
intro 25664
+ 6 193
s 24087
= 25666 25667
imp 10 25668
all 25669
+ 193 0
= 25671 21214
ind 10
+ 6 0
= 25674 1
subst 24274 1 6843 25598 24296
add0 193
law 25677
subst 25675 193 21214 25676 25678
mp 25672 25673 25679
+ 168 6
= 25681 1
s 7
s 21163
= 25684 1
s 9
s 550
= 25687 193
refl 25686
law 25689
subst 25688 9 24087 24107 25690
= 25684 193
refl 25683
law 25693
subst 25692 7 9 2909 25694
subst 25685 25686 25667 25691 25695
addS 6 1
law 25697
subst 25682 25683 25667 25696 25698
intro 25699
gen 25700
mp 25670 25680 25701
gen 25702
mp 12 25665 25703
intro 25704
+ 0 193
= 25706 193
imp 3 25707
all 25708
= 23737 0
ind 3
mp 25710 25711 8993
+ 0 6
= 25713 1
s 2
s 15327
= 25716 193
refl 25715
law 25718
subst 25717 2 1 2909 25719
addS 0 1
law 25721
subst 25714 25715 193 25720 25722
intro 25723
gen 25724
mp 25709 25712 25725
mp 4 25705 25726"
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
noncomputable def part11 := take Peanis.Theory.pa part10.rest 7
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 3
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
    (link Peanis.Theory.pa target part10.rest 7 result11
    (link Peanis.Theory.pa target part11.rest 3 result12 bodyOk)))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n2) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, ((((((((∀ n11 : Nat, ((((Nat.succ n0) + n11) = n6) → False)) → False) → (n9 = 0)) → ((((∀ n11 : Nat, (((n6 + n11) = n0) → False)) → False) → ((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((((n6 + n11) = n0) → (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = n0) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n12) + n17) = (Nat.succ ((Nat.succ n0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n0) * n16))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = n6) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n13) + n17) = (Nat.succ ((Nat.succ n6) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = n11) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n14) + n17) = (Nat.succ ((Nat.succ n11) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n11) * n16))) + n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n13 * n14) * n9) = n12) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n6) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ (n14 * n1)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n6) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n6) * n12))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n8 = (n9 * n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ (n7 + n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 + n8))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n6) + n7) = n2)) → (∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, ((((∃ n11 : Nat, (((Nat.succ n0) + n11) = n6)) → (n9 = 0)) ∧ ((∃ n11 : Nat, ((n6 + n11) = n0)) → (∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, (((n6 + n11) = n0) ∧ ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = n0)) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n12) + n17) = (Nat.succ ((Nat.succ n0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n0) * n16))) + n12)))))))) ∧ ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = n6)) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n13) + n17) = (Nat.succ ((Nat.succ n6) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + n13)))))))) ∧ ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = n11)) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n14) + n17) = (Nat.succ ((Nat.succ n11) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n11) * n16))) + n14)))))))) ∧ (((n13 * n14) * n9) = n12))))))))))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n6)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ (n14 * n1)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 * n1))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n6) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n6) * n12))) + n10)))))))) ∧ (n8 = (n9 * n10)))))) ∧ ((∃ n9 : Nat, (((Nat.succ (n7 + n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 + n8))))))))))))))))))) :=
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
