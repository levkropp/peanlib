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
v n8
+ 22 66
s 67
+ 68 2
v n10
= 69 70
imp 71 8
all 72
imp 73 8
+ 66 2
v n15
= 75 76
imp 77 8
all 78
imp 79 8
v n7
+ 81 25
v n14
= 82 83
imp 80 84
+ 76 2
= 86 66
imp 87 8
all 88
imp 89 8
= 25 0
imp 90 91
imp 92 8
imp 85 93
imp 94 8
s 76
+ 96 2
= 97 66
imp 98 8
all 99
imp 100 8
= 22 0
imp 101 102
v n11
+ 104 22
v n18
= 105 106
s 1
+ 108 2
= 109 6
imp 110 8
all 111
imp 112 8
+ 13 1
= 12 114
imp 115 8
all 116
imp 117 8
imp 118 8
imp 113 119
imp 120 8
v n23
= 50 122
imp 123 8
all 124
imp 125 8
* 49 22
s 127
= 43 128
imp 129 8
all 130
imp 131 8
* 2 128
+ 133 4
= 25 134
imp 135 8
all 136
imp 137 8
imp 138 8
imp 132 139
imp 140 8
* 49 4
s 142
+ 143 2
s 49
* 145 22
s 146
= 144 147
imp 148 8
all 149
imp 150 8
* 2 147
+ 152 142
= 25 153
imp 154 8
all 155
imp 156 8
imp 157 8
imp 151 158
imp 159 8
imp 141 160
imp 126 161
all 162
all 163
s 44
+ 165 2
v n21
s 167
* 168 4
s 169
= 166 170
imp 171 8
all 172
imp 173 8
* 2 170
+ 175 44
= 12 176
imp 177 8
all 178
imp 179 8
imp 180 8
imp 174 181
imp 182 8
imp 183 8
imp 164 184
imp 185 8
imp 186 8
imp 121 187
imp 188 8
imp 189 8
all 190
imp 191 8
imp 192 8
all 193
imp 194 8
v n16
= 50 196
imp 197 8
all 198
imp 199 8
imp 200 161
all 201
all 202
+ 26 2
s 83
* 205 4
s 206
= 204 207
imp 208 8
all 209
imp 210 8
* 2 207
+ 212 25
= 12 213
imp 214 8
all 215
imp 216 8
imp 217 8
imp 211 218
imp 219 8
imp 220 8
imp 203 221
imp 222 8
imp 223 8
imp 121 224
imp 225 8
imp 226 8
all 227
imp 228 8
imp 229 8
all 230
imp 231 8
= 50 66
imp 233 8
all 234
imp 235 8
imp 236 161
all 237
all 238
v n6
s 240
* 241 4
s 242
= 24 243
imp 244 8
all 245
imp 246 8
* 2 243
+ 248 22
= 12 249
imp 250 8
all 251
imp 252 8
imp 253 8
imp 247 254
imp 255 8
imp 256 8
imp 239 257
imp 258 8
imp 259 8
imp 121 260
imp 261 8
imp 262 8
all 263
imp 264 8
imp 265 8
all 266
imp 267 8
* 4 2
* 269 81
= 270 12
imp 271 8
imp 268 272
imp 273 8
imp 274 8
imp 232 275
imp 276 8
imp 277 8
imp 195 278
imp 279 8
imp 280 8
imp 107 281
imp 282 8
imp 283 8
all 284
imp 285 8
imp 286 8
all 287
imp 288 8
imp 289 8
all 290
imp 291 8
imp 292 8
all 293
imp 294 8
imp 80 295
imp 296 8
imp 103 297
imp 298 8
v n13
= 166 300
imp 301 8
all 302
imp 303 8
= 12 0
imp 304 305
+ 300 2
= 307 44
imp 308 8
all 309
imp 310 8
+ 196 22
= 312 66
= 50 300
imp 314 8
all 315
imp 316 8
imp 317 161
all 318
all 319
s 104
* 321 4
s 322
= 166 323
imp 324 8
all 325
imp 326 8
* 2 323
+ 328 44
= 12 329
imp 330 8
all 331
imp 332 8
imp 333 8
imp 327 334
imp 335 8
imp 336 8
imp 320 337
imp 338 8
imp 339 8
imp 121 340
imp 341 8
imp 342 8
all 343
imp 344 8
imp 345 8
all 346
imp 347 8
= 50 167
imp 349 8
all 350
imp 351 8
imp 352 161
all 353
all 354
v n19
s 356
* 357 4
s 358
= 204 359
imp 360 8
all 361
imp 362 8
* 2 359
+ 364 25
= 12 365
imp 366 8
all 367
imp 368 8
imp 369 8
imp 363 370
imp 371 8
imp 372 8
imp 355 373
imp 374 8
imp 375 8
imp 121 376
imp 377 8
imp 378 8
all 379
imp 380 8
imp 381 8
all 382
imp 383 8
* 269 240
= 385 12
imp 386 8
imp 268 387
imp 388 8
imp 389 8
imp 384 390
imp 391 8
imp 392 8
imp 348 393
imp 394 8
imp 395 8
imp 313 396
imp 397 8
imp 398 8
all 399
imp 400 8
imp 401 8
all 402
imp 403 8
imp 404 8
all 405
imp 406 8
imp 407 8
all 408
imp 409 8
imp 311 410
imp 411 8
imp 306 412
imp 413 8
v n17
= 50 415
imp 416 8
all 417
imp 418 8
* 4 106
s 420
+ 421 2
= 422 147
imp 423 8
all 424
imp 425 8
+ 152 420
= 25 427
imp 428 8
all 429
imp 430 8
imp 431 8
imp 426 432
imp 433 8
imp 141 434
imp 419 435
all 436
all 437
* 96 4
s 439
= 204 440
imp 441 8
all 442
imp 443 8
* 2 440
+ 445 25
= 12 446
imp 447 8
all 448
imp 449 8
imp 450 8
imp 444 451
imp 452 8
imp 453 8
imp 438 454
imp 455 8
imp 456 8
imp 121 457
imp 458 8
imp 459 8
all 460
imp 461 8
imp 462 8
all 463
imp 464 8
s 66
* 466 196
s 467
= 43 468
imp 469 8
all 470
imp 471 8
* 2 468
+ 473 4
= 415 474
imp 475 8
all 476
imp 477 8
imp 478 8
imp 472 479
imp 480 8
* 22 12
* 482 4
* 483 2
= 44 484
imp 485 8
imp 481 486
imp 487 8
imp 488 8
imp 465 489
imp 490 8
imp 491 8
imp 414 492
imp 493 8
imp 494 8
imp 299 495
imp 496 8
imp 497 8
imp 95 498
imp 499 8
imp 500 8
all 501
imp 502 8
imp 503 8
all 504
imp 505 8
imp 506 8
all 507
imp 508 8
imp 509 8
all 510
imp 511 8
imp 512 8
all 513
imp 514 8
imp 74 515
imp 74 8
= 2 0
imp 517 518
imp 519 8
imp 516 520
imp 521 8
+ 12 4
s 523
+ 524 2
s 23
* 526 25
s 527
= 525 528
imp 529 8
all 530
imp 531 8
* 2 528
+ 533 523
= 44 534
imp 535 8
all 536
imp 537 8
imp 538 8
imp 532 539
imp 540 8
imp 541 8
imp 522 542
imp 543 8
imp 544 8
imp 65 545
imp 546 8
imp 547 8
all 548
imp 549 8
imp 550 8
all 551
imp 552 8
imp 48 553
all 554
imp 555 8
imp 41 556
imp 557 8
imp 558 8
imp 21 559
imp 560 8
imp 561 8
all 562
imp 563 8
imp 564 8
all 565
imp 566 8
imp 567 8
all 568
imp 569 8
all 570
all 571
all 572
all 573
all 574
all 575"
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
v n6
+ 112 273
s 274
+ 275 1
v n8
= 276 277
imp 278 89
all 279
imp 280 89
+ 277 1
v n13
= 282 283
imp 284 89
all 285
imp 286 89
v n7
+ 288 127
v n12
= 289 290
imp 287 291
+ 283 1
= 293 277
imp 294 89
all 295
imp 296 89
= 127 0
imp 297 298
imp 299 89
imp 292 300
imp 301 89
s 283
+ 303 1
= 304 277
imp 305 89
all 306
imp 307 89
= 112 0
imp 308 309
v n11
+ 311 112
v n16
= 312 313
s 51
+ 315 1
= 316 238
imp 317 89
all 318
imp 319 89
+ 243 51
= 17 321
imp 322 89
all 323
imp 324 89
imp 325 89
imp 320 326
imp 327 89
v n21
= 169 329
imp 330 89
all 331
imp 332 89
* 168 112
s 334
= 7 335
imp 336 89
all 337
imp 338 89
* 1 335
+ 340 5
= 127 341
imp 342 89
all 343
imp 344 89
imp 345 89
imp 339 346
imp 347 89
* 168 5
s 349
+ 350 1
s 168
* 352 112
s 353
= 351 354
imp 355 89
all 356
imp 357 89
* 1 354
+ 359 349
= 127 360
imp 361 89
all 362
imp 363 89
imp 364 89
imp 358 365
imp 366 89
imp 348 367
imp 333 368
all 369
all 370
s 263
+ 372 1
v n19
s 374
* 375 5
s 376
= 373 377
imp 378 89
all 379
imp 380 89
* 1 377
+ 382 263
= 17 383
imp 384 89
all 385
imp 386 89
imp 387 89
imp 381 388
imp 389 89
imp 390 89
imp 371 391
imp 392 89
imp 393 89
imp 328 394
imp 395 89
imp 396 89
all 397
imp 398 89
imp 399 89
all 400
imp 401 89
= 169 313
imp 403 89
all 404
imp 405 89
imp 406 368
all 407
all 408
s 127
+ 410 1
v n14
s 412
* 413 5
s 414
= 411 415
imp 416 89
all 417
imp 418 89
* 1 415
+ 420 127
= 17 421
imp 422 89
all 423
imp 424 89
imp 425 89
imp 419 426
imp 427 89
imp 428 89
imp 409 429
imp 430 89
imp 431 89
imp 328 432
imp 433 89
imp 434 89
all 435
imp 436 89
imp 437 89
all 438
imp 439 89
= 169 277
imp 441 89
all 442
imp 443 89
imp 444 368
all 445
all 446
+ 256 1
s 273
* 449 5
s 450
= 448 451
imp 452 89
all 453
imp 454 89
* 1 451
+ 456 112
= 17 457
imp 458 89
all 459
imp 460 89
imp 461 89
imp 455 462
imp 463 89
imp 464 89
imp 447 465
imp 466 89
imp 467 89
imp 328 468
imp 469 89
imp 470 89
all 471
imp 472 89
imp 473 89
all 474
imp 475 89
* 59 288
= 477 17
imp 478 89
imp 476 479
imp 480 89
imp 481 89
imp 440 482
imp 483 89
imp 484 89
imp 402 485
imp 486 89
imp 487 89
imp 314 488
imp 489 89
imp 490 89
all 491
imp 492 89
imp 493 89
all 494
imp 495 89
imp 496 89
all 497
imp 498 89
imp 499 89
all 500
imp 501 89
imp 287 502
imp 503 89
imp 310 504
imp 505 89
= 373 311
imp 507 89
all 508
imp 509 89
= 17 0
imp 510 511
+ 311 1
= 513 263
imp 514 89
all 515
imp 516 89
+ 412 112
= 518 277
= 169 283
imp 520 89
all 521
imp 522 89
imp 523 368
all 524
all 525
s 311
* 527 5
s 528
= 373 529
imp 530 89
all 531
imp 532 89
* 1 529
+ 534 263
= 17 535
imp 536 89
all 537
imp 538 89
imp 539 89
imp 533 540
imp 541 89
imp 542 89
imp 526 543
imp 544 89
imp 545 89
imp 328 546
imp 547 89
imp 548 89
all 549
imp 550 89
imp 551 89
all 552
imp 553 89
= 169 374
imp 555 89
all 556
imp 557 89
imp 558 368
all 559
all 560
v n17
s 562
* 563 5
s 564
= 411 565
imp 566 89
all 567
imp 568 89
* 1 565
+ 570 127
= 17 571
imp 572 89
all 573
imp 574 89
imp 575 89
imp 569 576
imp 577 89
imp 578 89
imp 561 579
imp 580 89
imp 581 89
imp 328 582
imp 583 89
imp 584 89
all 585
imp 586 89
imp 587 89
all 588
imp 589 89
* 59 273
= 591 17
imp 592 89
imp 476 593
imp 594 89
imp 595 89
imp 590 596
imp 597 89
imp 598 89
imp 554 599
imp 600 89
imp 601 89
imp 519 602
imp 603 89
imp 604 89
all 605
imp 606 89
imp 607 89
all 608
imp 609 89
imp 610 89
all 611
imp 612 89
imp 613 89
all 614
imp 615 89
imp 517 616
imp 617 89
imp 512 618
imp 619 89
v n15
= 169 621
imp 622 89
all 623
imp 624 89
* 5 313
s 626
+ 627 1
= 628 354
imp 629 89
all 630
imp 631 89
+ 359 626
= 127 633
imp 634 89
all 635
imp 636 89
imp 637 89
imp 632 638
imp 639 89
imp 348 640
imp 625 641
all 642
all 643
* 303 5
s 645
= 411 646
imp 647 89
all 648
imp 649 89
* 1 646
+ 651 127
= 17 652
imp 653 89
all 654
imp 655 89
imp 656 89
imp 650 657
imp 658 89
imp 659 89
imp 644 660
imp 661 89
imp 662 89
imp 328 663
imp 664 89
imp 665 89
all 666
imp 667 89
imp 668 89
all 669
imp 670 89
s 277
* 672 412
s 673
= 7 674
imp 675 89
all 676
imp 677 89
* 1 674
+ 679 5
= 621 680
imp 681 89
all 682
imp 683 89
imp 684 89
imp 678 685
imp 686 89
* 112 17
* 688 5
* 689 1
= 263 690
imp 691 89
imp 687 692
imp 693 89
imp 694 89
imp 671 695
imp 696 89
imp 697 89
imp 620 698
imp 699 89
imp 700 89
imp 506 701
imp 702 89
imp 703 89
imp 302 704
imp 705 89
imp 706 89
all 707
imp 708 89
imp 709 89
all 710
imp 711 89
imp 712 89
all 713
imp 714 89
imp 715 89
all 716
imp 717 89
imp 718 89
all 719
imp 720 89
imp 281 721
imp 281 89
imp 723 191
imp 724 89
imp 722 725
imp 726 89
s 18
+ 728 1
s 256
* 730 127
s 731
= 729 732
imp 733 89
all 734
imp 735 89
* 1 732
+ 737 18
= 263 738
imp 739 89
all 740
imp 741 89
imp 742 89
imp 736 743
imp 744 89
imp 745 89
imp 727 746
imp 747 89
imp 748 89
imp 272 749
imp 750 89
imp 751 89
all 752
imp 753 89
imp 754 89
all 755
imp 756 89
imp 255 757
all 758
imp 759 89
imp 251 760
imp 761 89
imp 762 89
imp 251 763
imp 764 89
imp 765 89
all 766
imp 767 89
imp 768 89
all 769
imp 770 89
all 771
all 772
all 773
all 774
all 775
= 25 112
imp 777 89
all 778
imp 779 89
imp 780 201
imp 117 191
imp 782 89
imp 781 783
imp 784 89
imp 785 89
all 786
imp 787 89
all 788
all 789
= 0 0
imp 186 791
+ 127 112
= 793 263
v n10
= 169 795
imp 796 89
all 797
imp 798 89
imp 799 368
all 800
all 801
* 672 5
s 803
= 373 804
imp 805 89
all 806
imp 807 89
* 1 804
+ 809 263
= 17 810
imp 811 89
all 812
imp 813 89
imp 814 89
imp 808 815
imp 816 89
imp 817 89
imp 802 818
imp 819 89
imp 820 89
imp 328 821
imp 822 89
imp 823 89
all 824
imp 825 89
imp 826 89
all 827
imp 828 89
v n9
= 169 830
imp 831 89
all 832
imp 833 89
imp 834 368
all 835
all 836
s 288
* 838 5
s 839
= 411 840
imp 841 89
all 842
imp 843 89
* 1 840
+ 845 127
= 17 846
imp 847 89
all 848
imp 849 89
imp 850 89
imp 844 851
imp 852 89
imp 853 89
imp 837 854
imp 855 89
imp 856 89
imp 328 857
imp 858 89
imp 859 89
all 860
imp 861 89
imp 862 89
all 863
imp 864 89
* 59 0
= 866 17
imp 867 89
imp 476 868
imp 869 89
imp 870 89
imp 865 871
imp 872 89
imp 873 89
imp 829 874
imp 875 89
imp 876 89
imp 794 877
imp 878 89
imp 879 89
all 880
imp 881 89
imp 882 89
all 883
imp 884 89
imp 885 89
all 886
imp 887 89
imp 888 89
all 889
imp 890 89
imp 204 891
imp 892 89
imp 792 893
imp 894 89
imp 186 895
all 896
all 897
= 169 0
imp 899 89
all 900
imp 901 89
imp 902 368
all 903
all 904
imp 328 89
imp 905 906
imp 907 89
imp 908 89
imp 328 909
imp 910 89
imp 911 89
all 912
imp 913 89
imp 914 89
all 915
imp 916 89
= 231 17
imp 918 89
all 919
imp 920 89
= 231 5
imp 922 89
all 923
imp 924 89
= 231 69
imp 926 89
all 927
imp 928 89
imp 925 929
imp 921 930
all 931
all 932
* 112 1
= 934 17
imp 935 89
all 936
imp 937 89
= 934 69
imp 939 89
all 940
imp 941 89
imp 938 942
all 943
all 944
all 945
imp 173 108
all 947
all 948
= 25 69
imp 950 89
all 951
imp 952 89
imp 925 953
all 954
all 955
= 8 112
imp 957 89
all 958
imp 959 89
= 59 17
imp 961 89
all 962
imp 963 89
imp 960 964
imp 925 965
all 966
imp 121 89
imp 967 968
imp 969 89
imp 970 89
imp 925 971
imp 972 89
imp 973 89
all 974
imp 975 89
all 976
all 977
= 7 256
imp 979 89
all 980
imp 981 89
* 256 1
+ 983 5
= 984 17
imp 985 89
all 986
imp 987 89
imp 988 89
imp 982 989
imp 990 89
imp 991 89
all 992
imp 993 89
all 994
all 995
* 335 1
+ 997 5
= 998 127
imp 999 89
all 1000
imp 1001 89
imp 1002 89
imp 339 1003
imp 1004 89
imp 1005 348
all 1006
all 1007
all 1008
all 1009
imp 348 89
all 1011
imp 1012 89
all 1013
all 1014
all 1015
imp 925 197
all 1017
* 5 5
* 5 1019
s 1020
= 58 1021
imp 1022 89
all 1023
imp 1024 89
imp 925 1025
all 1026
* 688 59
* 148 70
= 1028 1029
all 1030
all 1031
all 1032
all 1033
= 231 127
imp 1035 89
all 1036
imp 1037 89
= 8 127
imp 1039 89
all 1040
imp 1041 89
= 59 263
imp 1043 89
all 1044
imp 1045 89
imp 1042 1046
imp 925 1047
all 1048
= 7 17
imp 1050 89
all 1051
imp 1052 89
* 168 263
s 1054
* 1055 5
* 256 263
s 1057
* 1058 1
s 1059
= 1056 1060
imp 1061 89
all 1062
imp 1063 89
imp 1064 89
all 1065
imp 1066 89
imp 1053 1067
imp 780 1068
imp 1049 1069
imp 1038 1070
all 1071
all 1072
all 1073
all 1074
s 70
* 5 1076
+ 1077 1
* 17 1078
s 1079
s 69
* 1081 1076
= 1080 1082
all 1083
all 1084
all 1085
= 59 112
imp 1087 89
all 1088
imp 1089 89
imp 204 1090
imp 925 1091
all 1092
= 7 112
imp 1094 89
all 1095
imp 1096 89
* 6 127
s 1098
* 1099 1
* 258 17
s 1101
= 1100 1102
imp 1103 89
all 1104
imp 1105 89
imp 1097 1106
all 1107
imp 1108 89
all 1109
imp 1110 89
imp 1093 1111
imp 921 1112
all 1113
all 1114
s 983
+ 688 5
* 1116 1117
+ 17 1118
* 1 1117
+ 1120 17
* 1121 256
+ 1122 5
= 1119 1123
all 1124
all 1125
all 1126
all 1127
* 258 1
= 1129 5
imp 1130 89
all 1131
imp 1132 89
+ 263 5
= 1134 265
imp 1135 89
all 1136
imp 1137 89
imp 1138 89
imp 262 1139
imp 1140 89
imp 1133 1141
imp 272 1142
all 1143
all 1144
all 1145
all 1146
all 1147
= 231 112
imp 1149 89
all 1150
imp 1151 89
= 59 127
imp 1153 89
all 1154
imp 1155 89
imp 960 1156
imp 925 1157
all 1158
= 5 265
imp 1160 89
all 1161
imp 1162 89
imp 1163 89
imp 262 1164
imp 1165 89
= 169 263
imp 1167 89
all 1168
imp 1169 89
* 168 273
s 1171
= 7 1172
imp 1173 89
all 1174
imp 1175 89
* 1 1172
+ 1177 5
= 288 1178
imp 1179 89
all 1180
imp 1181 89
imp 1182 89
imp 1176 1183
imp 1184 89
= 112 1178
imp 1186 89
all 1187
imp 1188 89
imp 1189 89
imp 1176 1190
imp 1191 89
imp 1185 1192
imp 1170 1193
all 1194
all 1195
imp 1196 89
imp 1166 1197
imp 1198 89
imp 1199 89
all 1200
imp 1201 89
imp 960 1202
imp 1159 1203
imp 1152 1204
all 1205
all 1206
all 1207
all 1208
imp 348 1042
all 1210
all 1211
all 1212
all 1213
imp 200 1053
all 1215
all 1216
= 411 372
imp 1218 89
all 1219
imp 1220 89
* 410 5
+ 1222 112
= 1223 263
* 410 1
+ 1225 17
= 1226 263
imp 1227 204
imp 1224 1228
imp 1221 1229
all 1230
all 1231
all 1232
all 1233
all 1234
all 1235
= 169 256
imp 1237 89
all 1238
imp 1239 89
+ 983 17
= 1241 127
imp 1242 89
all 1243
imp 1244 89
imp 1245 89
imp 1240 1246
imp 1247 89
= 984 127
imp 1249 89
all 1250
imp 1251 89
imp 1252 89
imp 982 1253
imp 1254 89
imp 1255 104
imp 1248 1256
all 1257
all 1258
all 1259
all 1260
imp 348 1005
all 1262
all 1263
all 1264
all 1265
= 7 258
imp 1267 89
all 1268
imp 1269 89
+ 264 5
= 263 1271
imp 1272 89
all 1273
imp 1274 89
imp 1275 89
imp 1270 1276
imp 1277 89
imp 1278 104
imp 272 1279
all 1280
all 1281
all 1282
all 1283
all 1284
= 128 5
imp 1286 89
all 1287
imp 1288 89
* 168 127
s 1290
= 7 1291
imp 1292 89
all 1293
imp 1294 89
* 1 1291
+ 1296 5
= 112 1297
imp 1298 89
all 1299
imp 1300 89
imp 1301 89
imp 1295 1302
imp 1303 89
imp 1185 1304
imp 1170 1305
all 1306
all 1307
imp 1308 89
all 1309
imp 1310 89
imp 1289 1311
imp 967 1312
imp 925 1313
all 1314
all 1315
all 1316
all 1317
s 1222
= 448 1319
imp 1320 89
all 1321
imp 1322 89
* 1 1319
+ 1324 112
= 17 1325
imp 1326 89
all 1327
imp 1328 89
imp 1329 89
imp 1323 1330
imp 1331 89
= 169 273
imp 1333 89
all 1334
imp 1335 89
* 168 288
s 1337
= 7 1338
imp 1339 89
all 1340
imp 1341 89
* 1 1338
+ 1343 5
= 277 1344
imp 1345 89
all 1346
imp 1347 89
imp 1348 89
imp 1342 1349
imp 1350 89
imp 1351 348
imp 1336 1352
all 1353
all 1354
imp 1355 89
imp 1332 1356
imp 1357 89
imp 1358 89
all 1359
imp 1360 89
imp 1361 89
all 1362
imp 1363 89
all 1364
all 1365
all 1366
all 1367
* 168 277
s 1369
= 7 1370
imp 1371 89
all 1372
imp 1373 89
* 1 1370
+ 1375 5
= 830 1376
imp 1377 89
all 1378
imp 1379 89
imp 1380 89
imp 1374 1381
imp 1382 89
imp 1383 1185
imp 1170 1384
all 1385
all 1386
= 169 112
imp 1388 89
all 1389
imp 1390 89
= 263 1297
imp 1392 89
all 1393
imp 1394 89
imp 1395 89
imp 1295 1396
imp 1397 89
imp 1398 1185
imp 1391 1399
imp 1387 1400
all 1401
all 1402
all 1403
all 1404
all 1405
all 1406
all 1407
imp 1336 368
all 1409
all 1410
imp 1332 89
imp 1411 1412
imp 1413 89
imp 1414 89
imp 328 1415
imp 1416 89
imp 1417 89
all 1418
imp 1419 89
imp 1420 89
all 1421
imp 1422 89
= 169 449
imp 1424 89
all 1425
imp 1426 89
imp 1427 368
all 1428
all 1429
* 410 112
s 1431
+ 1432 1
s 410
* 1434 5
s 1435
= 1433 1436
imp 1437 89
all 1438
imp 1439 89
* 1 1436
+ 1441 1431
= 17 1442
imp 1443 89
all 1444
imp 1445 89
imp 1446 89
imp 1440 1447
imp 1448 89
imp 1449 89
imp 1430 1450
imp 1451 89
imp 1452 89
imp 328 1453
imp 1454 89
imp 1455 89
all 1456
imp 1457 89
imp 1458 89
all 1459
imp 1460 89
imp 1423 1461
all 1462
all 1463
imp 1423 89
all 1465
imp 1466 89
all 1467
+ 263 112
= 1469 273
= 169 311
imp 1471 89
all 1472
imp 1473 89
imp 1474 368
all 1475
all 1476
s 830
* 1478 5
s 1479
= 373 1480
imp 1481 89
all 1482
imp 1483 89
* 1 1480
+ 1485 263
= 17 1486
imp 1487 89
all 1488
imp 1489 89
imp 1490 89
imp 1484 1491
imp 1492 89
imp 1493 89
imp 1477 1494
imp 1495 89
imp 1496 89
imp 328 1497
imp 1498 89
imp 1499 89
all 1500
imp 1501 89
imp 1502 89
all 1503
imp 1504 89
= 411 804
imp 1506 89
all 1507
imp 1508 89
+ 809 127
= 17 1510
imp 1511 89
all 1512
imp 1513 89
imp 1514 89
imp 1509 1515
imp 1516 89
imp 1517 89
imp 802 1518
imp 1519 89
imp 1520 89
imp 328 1521
imp 1522 89
imp 1523 89
all 1524
imp 1525 89
imp 1526 89
all 1527
imp 1528 89
* 59 127
= 1530 17
+ 838 1
= 1532 273
imp 1533 89
all 1534
imp 1535 89
imp 1536 298
+ 273 1
= 1538 288
imp 1539 89
all 1540
imp 1541 89
+ 830 112
= 1543 795
imp 625 368
all 1545
all 1546
= 373 646
imp 1548 89
all 1549
imp 1550 89
+ 651 263
= 17 1552
imp 1553 89
all 1554
imp 1555 89
imp 1556 89
imp 1551 1557
imp 1558 89
imp 1559 89
imp 1547 1560
imp 1561 89
imp 1562 89
imp 328 1563
imp 1564 89
imp 1565 89
all 1566
imp 1567 89
imp 1568 89
all 1569
imp 1570 89
= 169 412
imp 1572 89
all 1573
imp 1574 89
imp 1575 368
all 1576
all 1577
s 290
* 1579 5
s 1580
= 411 1581
imp 1582 89
all 1583
imp 1584 89
* 1 1581
+ 1586 127
= 17 1587
imp 1588 89
all 1589
imp 1590 89
imp 1591 89
imp 1585 1592
imp 1593 89
imp 1594 89
imp 1578 1595
imp 1596 89
imp 1597 89
imp 328 1598
imp 1599 89
imp 1600 89
all 1601
imp 1602 89
imp 1603 89
all 1604
imp 1605 89
* 59 277
= 1607 17
imp 1608 89
imp 476 1609
imp 1610 89
imp 1611 89
imp 1606 1612
imp 1613 89
imp 1614 89
imp 1571 1615
imp 1616 89
imp 1617 89
imp 1544 1618
imp 1619 89
imp 1620 89
all 1621
imp 1622 89
imp 1623 89
all 1624
imp 1625 89
imp 1626 89
all 1627
imp 1628 89
imp 1629 89
all 1630
imp 1631 89
imp 1542 1632
imp 1633 89
imp 1537 1634
imp 1635 89
imp 1531 1636
imp 476 1637
imp 1529 1638
imp 1505 1639
imp 1470 1640
all 1641
all 1642
all 1643
all 1644
all 1645
all 1646
all 1647
= 51 0
imp 255 1649
+ 0 112
= 1651 127
= 373 840
imp 1653 89
all 1654
imp 1655 89
+ 845 263
= 17 1657
imp 1658 89
all 1659
imp 1660 89
imp 1661 89
imp 1656 1662
imp 1663 89
imp 1664 89
imp 837 1665
imp 1666 89
imp 1667 89
imp 328 1668
imp 1669 89
imp 1670 89
all 1671
imp 1672 89
imp 1673 89
all 1674
imp 1675 89
= 411 238
imp 1677 89
all 1678
imp 1679 89
+ 243 127
= 17 1681
imp 1682 89
all 1683
imp 1684 89
imp 1685 89
imp 1680 1686
imp 1687 89
imp 1688 89
imp 905 1689
imp 1690 89
imp 1691 89
imp 328 1692
imp 1693 89
imp 1694 89
all 1695
imp 1696 89
imp 1697 89
all 1698
imp 1699 89
* 59 51
= 1701 17
imp 1702 89
imp 476 1703
imp 1704 89
imp 1705 89
imp 1700 1706
imp 1707 89
imp 1708 89
imp 1676 1709
imp 1710 89
imp 1711 89
imp 1652 1712
imp 1713 89
imp 1714 89
all 1715
imp 1716 89
imp 1717 89
all 1718
imp 1719 89
imp 1720 89
all 1721
imp 1722 89
imp 1723 89
all 1724
imp 1725 89
imp 97 1726
imp 1727 89
imp 1650 1728
imp 1729 89
all 1730
imp 186 89
imp 1732 204
all 1733
all 1734
= 448 238
imp 1736 89
all 1737
imp 1738 89
+ 243 112
= 17 1740
imp 1741 89
all 1742
imp 1743 89
imp 1744 89
imp 1739 1745
imp 1746 89
imp 1747 89
imp 905 1748
imp 1749 89
imp 1750 89
imp 328 1751
imp 1752 89
imp 1753 89
all 1754
imp 1755 89
imp 1756 89
all 1757
imp 1758 89
= 1 51
imp 1759 1760
all 1761
= 448 1436
imp 1763 89
all 1764
imp 1765 89
+ 1441 112
= 17 1767
imp 1768 89
all 1769
imp 1770 89
imp 1771 89
imp 1766 1772
imp 1773 89
imp 1774 89
imp 1430 1775
imp 1776 89
imp 1777 89
imp 328 1778
imp 1779 89
imp 1780 89
all 1781
imp 1782 89
imp 1783 89
all 1784
imp 1785 89
= 169 288
imp 1787 89
all 1788
imp 1789 89
imp 1790 368
all 1791
all 1792
* 372 5
s 1794
= 448 1795
imp 1796 89
all 1797
imp 1798 89
* 1 1795
+ 1800 112
= 17 1801
imp 1802 89
all 1803
imp 1804 89
imp 1805 89
imp 1799 1806
imp 1807 89
imp 1808 89
imp 1793 1809
imp 1810 89
imp 1811 89
imp 328 1812
imp 1813 89
imp 1814 89
all 1815
imp 1816 89
imp 1817 89
all 1818
imp 1819 89
* 168 1
= 5 1821
imp 1822 89
imp 1820 1823
imp 1824 89
imp 1825 89
all 1826
imp 1827 89
imp 1786 1828
all 1829
all 1830
= 411 1795
imp 1832 89
all 1833
imp 1834 89
+ 1800 127
= 17 1836
imp 1837 89
all 1838
imp 1839 89
imp 1840 89
imp 1835 1841
imp 1842 89
imp 1843 89
imp 1793 1844
imp 1845 89
imp 1846 89
imp 328 1847
imp 1848 89
imp 1849 89
all 1850
imp 1851 89
imp 1852 89
all 1853
imp 1854 89
imp 1820 104
imp 1855 1856
all 1857
all 1858
all 1859
imp 476 1531
imp 1529 1861
imp 1505 1862
imp 1470 1863
imp 1636 1864
all 1865
all 1866
all 1867
all 1868
all 1869
all 1870
all 1871
+ 256 17
= 1873 127
= 373 127
imp 1875 89
all 1876
imp 1877 89
= 5 0
imp 1878 1879
= 128 263
imp 1881 89
all 1882
imp 1883 89
+ 288 112
= 1885 277
= 169 290
imp 1887 89
all 1888
imp 1889 89
imp 1890 368
all 1891
all 1892
s 795
* 1894 5
s 1895
= 411 1896
imp 1897 89
all 1898
imp 1899 89
* 1 1896
+ 1901 127
= 17 1902
imp 1903 89
all 1904
imp 1905 89
imp 1906 89
imp 1900 1907
imp 1908 89
imp 1909 89
imp 1893 1910
imp 1911 89
imp 1912 89
imp 328 1913
imp 1914 89
imp 1915 89
all 1916
imp 1917 89
imp 1918 89
all 1919
imp 1920 89
* 59 263
= 1922 17
imp 1923 89
imp 476 1924
imp 1925 89
imp 1926 89
imp 1921 1927
imp 1928 89
imp 1929 89
imp 554 1930
imp 1931 89
imp 1932 89
imp 1886 1933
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
imp 1944 89
all 1945
imp 1946 89
imp 1884 1947
imp 1948 89
imp 1880 1949
imp 1950 89
= 373 410
imp 1952 89
all 1953
imp 1954 89
imp 1955 191
= 411 263
imp 1957 89
all 1958
imp 1959 89
+ 838 112
= 1961 277
= 169 1579
imp 1963 89
all 1964
imp 1965 89
imp 1966 368
all 1967
all 1968
s 1894
* 1970 5
s 1971
= 411 1972
imp 1973 89
all 1974
imp 1975 89
* 1 1972
+ 1977 127
= 17 1978
imp 1979 89
all 1980
imp 1981 89
imp 1982 89
imp 1976 1983
imp 1984 89
imp 1985 89
imp 1969 1986
imp 1987 89
imp 1988 89
imp 328 1989
imp 1990 89
imp 1991 89
all 1992
imp 1993 89
imp 1994 89
all 1995
imp 1996 89
imp 1531 89
imp 476 1998
imp 1999 89
imp 2000 89
imp 1997 2001
imp 2002 89
imp 2003 89
imp 554 2004
imp 2005 89
imp 2006 89
imp 1962 2007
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
imp 1960 2021
imp 2022 89
imp 1956 2023
imp 2024 89
s 372
+ 2026 1
= 2027 410
imp 2028 89
all 2029
imp 2030 89
imp 2031 216
= 1961 672
= 169 303
imp 2034 89
all 2035
imp 2036 89
imp 2037 368
all 2038
all 2039
s 527
* 2041 5
s 2042
= 373 2043
imp 2044 89
all 2045
imp 2046 89
* 1 2043
+ 2048 263
= 17 2049
imp 2050 89
all 2051
imp 2052 89
imp 2053 89
imp 2047 2054
imp 2055 89
imp 2056 89
imp 2040 2057
imp 2058 89
imp 2059 89
imp 328 2060
imp 2061 89
imp 2062 89
all 2063
imp 2064 89
imp 2065 89
all 2066
imp 2067 89
+ 263 127
* 59 2069
= 2070 17
imp 2071 89
imp 476 2072
imp 2073 89
imp 2074 89
imp 1997 2075
imp 2076 89
imp 2077 89
imp 2068 2078
imp 2079 89
imp 2080 89
imp 2033 2081
imp 2082 89
imp 2083 89
all 2084
imp 2085 89
imp 2086 89
all 2087
imp 2088 89
imp 2089 89
all 2090
imp 2091 89
imp 2092 89
all 2093
imp 2094 89
imp 1221 2095
imp 2096 89
imp 2032 2097
imp 2098 89
imp 2025 2099
imp 1951 2100
imp 1874 2101
all 2102
all 2103
all 2104
all 2105
all 2106
imp 1423 925
all 2108
all 2109
= 448 17
imp 2111 89
all 2112
imp 2113 89
imp 2114 191
imp 1529 2001
imp 2116 89
imp 2117 89
imp 1505 2118
imp 2119 89
imp 2120 89
imp 1470 2121
imp 2122 89
imp 2123 89
all 2124
imp 2125 89
imp 2126 89
all 2127
imp 2128 89
imp 2129 89
all 2130
imp 2131 89
imp 2132 89
all 2133
imp 2134 89
imp 780 2135
imp 2136 89
imp 2115 2137
imp 2138 89
imp 2139 191
imp 2114 2140
all 2141
all 2142
all 2143
= 411 112
imp 2145 89
all 2146
imp 2147 89
imp 2148 1879
= 113 127
imp 2150 89
all 2151
imp 2152 89
+ 273 112
= 2154 288
= 373 1896
imp 2156 89
all 2157
imp 2158 89
+ 1901 263
= 17 2160
imp 2161 89
all 2162
imp 2163 89
imp 2164 89
imp 2159 2165
imp 2166 89
imp 2167 89
imp 1893 2168
imp 2169 89
imp 2170 89
imp 328 2171
imp 2172 89
imp 2173 89
all 2174
imp 2175 89
imp 2176 89
all 2177
imp 2178 89
= 411 1480
imp 2180 89
all 2181
imp 2182 89
+ 1485 127
= 17 2184
imp 2185 89
all 2186
imp 2187 89
imp 2188 89
imp 2183 2189
imp 2190 89
imp 2191 89
imp 1477 2192
imp 2193 89
imp 2194 89
imp 328 2195
imp 2196 89
imp 2197 89
all 2198
imp 2199 89
imp 2200 89
all 2201
imp 2202 89
imp 2203 1927
imp 2204 89
imp 2205 89
imp 2179 2206
imp 2207 89
imp 2208 89
imp 2155 2209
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
imp 2220 89
all 2221
imp 2222 89
imp 2153 2223
imp 2224 89
imp 2149 2225
imp 2226 89
imp 2148 191
imp 2203 2001
imp 2229 89
imp 2230 89
imp 2179 2231
imp 2232 89
imp 2233 89
imp 2155 2234
imp 2235 89
imp 2236 89
all 2237
imp 2238 89
imp 2239 89
all 2240
imp 2241 89
imp 2242 89
all 2243
imp 2244 89
imp 2245 89
all 2246
imp 2247 89
imp 2153 2248
imp 2249 89
imp 2228 2250
imp 2251 89
imp 2252 104
imp 2227 2253
all 2254
all 2255
all 2256
all 2257
imp 180 1649
= 793 127
imp 865 1706
imp 2261 89
imp 2262 89
imp 1676 2263
imp 2264 89
imp 2265 89
imp 2260 2266
imp 2267 89
imp 2268 89
all 2269
imp 2270 89
imp 2271 89
all 2272
imp 2273 89
imp 2274 89
all 2275
imp 2276 89
imp 2277 89
all 2278
imp 2279 89
imp 92 2280
imp 2281 89
imp 2259 2282
imp 2283 89
all 2284
= 411 256
imp 2286 89
all 2287
imp 2288 89
imp 2289 191
= 448 127
imp 2291 89
all 2292
imp 2293 89
+ 449 112
= 2295 288
= 169 527
imp 2297 89
all 2298
imp 2299 89
imp 2300 368
all 2301
all 2302
s 1478
* 2304 5
s 2305
= 411 2306
imp 2307 89
all 2308
imp 2309 89
* 1 2306
+ 2311 127
= 17 2312
imp 2313 89
all 2314
imp 2315 89
imp 2316 89
imp 2310 2317
imp 2318 89
imp 2319 89
imp 2303 2320
imp 2321 89
imp 2322 89
imp 328 2323
imp 2324 89
imp 2325 89
all 2326
imp 2327 89
imp 2328 89
all 2329
imp 2330 89
imp 2331 2001
imp 2332 89
imp 2333 89
imp 2179 2334
imp 2335 89
imp 2336 89
imp 2296 2337
imp 2338 89
imp 2339 89
all 2340
imp 2341 89
imp 2342 89
all 2343
imp 2344 89
imp 2345 89
all 2346
imp 2347 89
imp 2348 89
all 2349
imp 2350 89
imp 2294 2351
imp 2352 89
imp 2290 2353
imp 2354 89
+ 1434 1
= 2356 256
imp 2357 89
all 2358
imp 2359 89
imp 2360 216
= 448 410
imp 2362 89
all 2363
imp 2364 89
= 2295 838
= 373 1972
imp 2367 89
all 2368
imp 2369 89
+ 1977 263
= 17 2371
imp 2372 89
all 2373
imp 2374 89
imp 2375 89
imp 2370 2376
imp 2377 89
imp 2378 89
imp 1969 2379
imp 2380 89
imp 2381 89
imp 328 2382
imp 2383 89
imp 2384 89
all 2385
imp 2386 89
imp 2387 89
all 2388
imp 2389 89
imp 2331 2075
imp 2391 89
imp 2392 89
imp 2390 2393
imp 2394 89
imp 2395 89
imp 2366 2396
imp 2397 89
imp 2398 89
all 2399
imp 2400 89
imp 2401 89
all 2402
imp 2403 89
imp 2404 89
all 2405
imp 2406 89
imp 2407 89
all 2408
imp 2409 89
imp 2365 2410
imp 2411 89
imp 2361 2412
imp 2413 89
imp 2355 2414
imp 2227 2415
all 2416
all 2417
all 2418
all 2419
imp 2139 89
all 2421
imp 2422 89
all 2423
all 2424
* 5 263
s 2426
+ 2427 1
= 2428 354
imp 2429 89
all 2430
imp 2431 89
+ 359 2426
= 127 2433
imp 2434 89
all 2435
imp 2436 89
imp 2437 89
imp 2432 2438
imp 2439 89
imp 348 2440
imp 902 2441
all 2442
all 2443
imp 2444 906
imp 2445 89
imp 2446 89
imp 328 2447
imp 2448 89
imp 2449 89
all 2450
imp 2451 89
imp 2452 89
all 2453
imp 2454 89
all 2455
* 5 288
s 2457
+ 2458 1
= 2459 354
imp 2460 89
all 2461
imp 2462 89
+ 359 2457
= 127 2464
imp 2465 89
all 2466
imp 2467 89
imp 2468 89
imp 2463 2469
imp 2470 89
imp 348 2471
imp 1336 2472
all 2473
all 2474
imp 2475 1412
imp 2476 89
imp 2477 89
imp 328 2478
imp 2479 89
imp 2480 89
all 2481
imp 2482 89
imp 2483 89
all 2484
imp 2485 89
imp 1427 2472
all 2487
all 2488
* 112 263
s 2490
+ 2491 1
= 2492 1436
imp 2493 89
all 2494
imp 2495 89
+ 1441 2490
= 17 2497
imp 2498 89
all 2499
imp 2500 89
imp 2501 89
imp 2496 2502
imp 2503 89
imp 2504 89
imp 2489 2505
imp 2506 89
imp 2507 89
imp 328 2508
imp 2509 89
imp 2510 89
all 2511
imp 2512 89
imp 2513 89
all 2514
imp 2515 89
imp 2486 2516
all 2517
all 2518
all 2519
imp 2486 89
all 2521
imp 2522 89
all 2523
all 2524
+ 112 17
s 2526
+ 2527 1
= 2528 263
imp 2529 89
all 2530
imp 2531 89
= 282 795
imp 2533 89
all 2534
imp 2535 89
= 289 830
imp 2536 2537
+ 795 1
= 2539 277
imp 2540 89
all 2541
imp 2542 89
imp 2543 298
imp 2544 89
imp 2538 2545
imp 2546 89
+ 1894 1
= 2548 277
imp 2549 89
all 2550
imp 2551 89
imp 2552 309
= 312 283
v n18
= 169 2555
imp 2556 89
all 2557
imp 2558 89
imp 2559 368
all 2560
all 2561
s 313
* 2563 5
s 2564
= 373 2565
imp 2566 89
all 2567
imp 2568 89
* 1 2565
+ 2570 263
= 17 2571
imp 2572 89
all 2573
imp 2574 89
imp 2575 89
imp 2569 2576
imp 2577 89
imp 2578 89
imp 2562 2579
imp 2580 89
imp 2581 89
imp 328 2582
imp 2583 89
imp 2584 89
all 2585
imp 2586 89
imp 2587 89
all 2588
imp 2589 89
imp 2590 485
imp 2591 89
imp 2592 89
imp 2554 2593
imp 2594 89
imp 2595 89
all 2596
imp 2597 89
imp 2598 89
all 2599
imp 2600 89
imp 2601 89
all 2602
imp 2603 89
imp 2604 89
all 2605
imp 2606 89
imp 2536 2607
imp 2608 89
imp 2553 2609
imp 2610 89
= 373 288
imp 2612 89
all 2613
imp 2614 89
imp 2615 511
+ 288 1
= 2617 263
imp 2618 89
all 2619
imp 2620 89
+ 795 112
= 2622 277
imp 1547 660
imp 2624 89
imp 2625 89
imp 328 2626
imp 2627 89
imp 2628 89
all 2629
imp 2630 89
imp 2631 89
all 2632
imp 2633 89
imp 2634 596
imp 2635 89
imp 2636 89
imp 554 2637
imp 2638 89
imp 2639 89
imp 2623 2640
imp 2641 89
imp 2642 89
all 2643
imp 2644 89
imp 2645 89
all 2646
imp 2647 89
imp 2648 89
all 2649
imp 2650 89
imp 2651 89
all 2652
imp 2653 89
imp 2621 2654
imp 2655 89
imp 2616 2656
imp 2657 89
* 5 283
s 2659
+ 2660 1
= 2661 354
imp 2662 89
all 2663
imp 2664 89
+ 359 2659
= 127 2666
imp 2667 89
all 2668
imp 2669 89
imp 2670 89
imp 2665 2671
imp 2672 89
imp 348 2673
imp 1474 2674
all 2675
all 2676
imp 2677 2192
imp 2678 89
imp 2679 89
imp 328 2680
imp 2681 89
imp 2682 89
all 2683
imp 2684 89
imp 2685 89
all 2686
imp 2687 89
* 672 311
s 2689
= 7 2690
imp 2691 89
all 2692
imp 2693 89
* 1 2690
+ 2695 5
= 290 2696
imp 2697 89
all 2698
imp 2699 89
imp 2700 89
imp 2694 2701
imp 2702 89
imp 2703 692
imp 2704 89
imp 2705 89
imp 2688 2706
imp 2707 89
imp 2708 89
imp 2658 2709
imp 2710 89
imp 2711 89
imp 2611 2712
imp 2713 89
imp 2714 89
imp 2547 2715
imp 2716 89
imp 2717 89
all 2718
imp 2719 89
imp 2720 89
all 2721
imp 2722 89
imp 2723 89
all 2724
imp 2725 89
imp 2726 89
all 2727
imp 2728 89
imp 2729 89
all 2730
imp 2731 89
imp 2532 2732
imp 2532 89
imp 2734 191
imp 2735 89
imp 2733 2736
imp 2737 89
imp 2738 89
all 2739
imp 2740 89
all 2741
all 2742
all 2743
all 2744
all 2745
all 2746
= 7 273
imp 2748 89
all 2749
imp 2750 89
+ 112 830
s 2752
+ 2753 1
= 2754 311
imp 2755 89
all 2756
imp 2757 89
= 282 313
imp 2759 89
all 2760
imp 2761 89
= 289 621
imp 2762 2763
+ 313 1
= 2765 277
imp 2766 89
all 2767
imp 2768 89
imp 2769 298
imp 2770 89
imp 2764 2771
imp 2772 89
+ 2563 1
= 2774 277
imp 2775 89
all 2776
imp 2777 89
imp 2778 309
= 312 374
v n24
= 169 2781
imp 2782 89
all 2783
imp 2784 89
imp 2785 368
all 2786
all 2787
v n22
s 2789
* 2790 5
s 2791
= 373 2792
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
imp 328 2809
imp 2810 89
imp 2811 89
all 2812
imp 2813 89
imp 2814 89
all 2815
imp 2816 89
imp 2817 485
imp 2818 89
imp 2819 89
imp 2780 2820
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
imp 2762 2834
imp 2835 89
imp 2779 2836
imp 2837 89
= 373 412
imp 2839 89
all 2840
imp 2841 89
imp 2842 511
+ 412 1
= 2844 263
imp 2845 89
all 2846
imp 2847 89
+ 562 112
= 2849 277
= 169 2789
imp 2851 89
all 2852
imp 2853 89
imp 2854 368
all 2855
all 2856
v n20
s 2858
* 2859 5
s 2860
= 411 2861
imp 2862 89
all 2863
imp 2864 89
* 1 2861
+ 2866 127
= 17 2867
imp 2868 89
all 2869
imp 2870 89
imp 2871 89
imp 2865 2872
imp 2873 89
imp 2874 89
imp 2857 2875
imp 2876 89
imp 2877 89
imp 328 2878
imp 2879 89
imp 2880 89
all 2881
imp 2882 89
imp 2883 89
all 2884
imp 2885 89
imp 2886 596
imp 2887 89
imp 2888 89
imp 554 2889
imp 2890 89
imp 2891 89
imp 2850 2892
imp 2893 89
imp 2894 89
all 2895
imp 2896 89
imp 2897 89
all 2898
imp 2899 89
imp 2900 89
all 2901
imp 2902 89
imp 2903 89
all 2904
imp 2905 89
imp 2848 2906
imp 2907 89
imp 2843 2908
imp 2909 89
* 5 374
s 2911
+ 2912 1
= 2913 354
imp 2914 89
all 2915
imp 2916 89
+ 359 2911
= 127 2918
imp 2919 89
all 2920
imp 2921 89
imp 2922 89
imp 2917 2923
imp 2924 89
imp 348 2925
imp 2559 2926
all 2927
all 2928
= 411 2565
imp 2930 89
all 2931
imp 2932 89
+ 2570 127
= 17 2934
imp 2935 89
all 2936
imp 2937 89
imp 2938 89
imp 2933 2939
imp 2940 89
imp 2941 89
imp 2929 2942
imp 2943 89
imp 2944 89
imp 328 2945
imp 2946 89
imp 2947 89
all 2948
imp 2949 89
imp 2950 89
all 2951
imp 2952 89
* 672 562
s 2954
= 7 2955
imp 2956 89
all 2957
imp 2958 89
* 1 2955
+ 2960 5
= 2555 2961
imp 2962 89
all 2963
imp 2964 89
imp 2965 89
imp 2959 2966
imp 2967 89
imp 2968 692
imp 2969 89
imp 2970 89
imp 2953 2971
imp 2972 89
imp 2973 89
imp 2910 2974
imp 2975 89
imp 2976 89
imp 2838 2977
imp 2978 89
imp 2979 89
imp 2773 2980
imp 2981 89
imp 2982 89
all 2983
imp 2984 89
imp 2985 89
all 2986
imp 2987 89
imp 2988 89
all 2989
imp 2990 89
imp 2991 89
all 2992
imp 2993 89
imp 2994 89
all 2995
imp 2996 89
imp 2758 2997
imp 2758 89
imp 2999 191
imp 3000 89
imp 2998 3001
imp 3002 89
imp 3003 746
imp 3004 89
imp 3005 89
imp 272 3006
imp 3007 89
imp 3008 89
all 3009
imp 3010 89
imp 3011 89
all 3012
imp 3013 89
imp 2751 3014
all 3015
imp 3016 89
imp 1843 3017
imp 3018 89
imp 3019 89
imp 251 3020
imp 3021 89
imp 3022 89
all 3023
imp 3024 89
imp 3025 89
all 3026
imp 3027 89
+ 112 127
s 3029
+ 3030 1
= 3031 273
imp 3032 89
all 3033
imp 3034 89
= 282 311
imp 3036 89
all 3037
imp 3038 89
= 289 795
imp 3039 3040
= 513 277
imp 3042 89
all 3043
imp 3044 89
imp 3045 298
imp 3046 89
imp 3041 3047
imp 3048 89
+ 527 1
= 3050 277
imp 3051 89
all 3052
imp 3053 89
imp 3054 309
= 312 412
= 373 565
imp 3057 89
all 3058
imp 3059 89
+ 570 263
= 17 3061
imp 3062 89
all 3063
imp 3064 89
imp 3065 89
imp 3060 3066
imp 3067 89
imp 3068 89
imp 561 3069
imp 3070 89
imp 3071 89
imp 328 3072
imp 3073 89
imp 3074 89
all 3075
imp 3076 89
imp 3077 89
all 3078
imp 3079 89
imp 3080 485
imp 3081 89
imp 3082 89
imp 3056 3083
imp 3084 89
imp 3085 89
all 3086
imp 3087 89
imp 3088 89
all 3089
imp 3090 89
imp 3091 89
all 3092
imp 3093 89
imp 3094 89
all 3095
imp 3096 89
imp 3039 3097
imp 3098 89
imp 3055 3099
imp 3100 89
= 373 830
imp 3102 89
all 3103
imp 3104 89
imp 3105 511
+ 830 1
= 3107 263
imp 3108 89
all 3109
imp 3110 89
+ 290 112
= 3112 277
= 169 562
imp 3114 89
all 3115
imp 3116 89
imp 3117 368
all 3118
all 3119
s 621
* 3121 5
s 3122
= 411 3123
imp 3124 89
all 3125
imp 3126 89
* 1 3123
+ 3128 127
= 17 3129
imp 3130 89
all 3131
imp 3132 89
imp 3133 89
imp 3127 3134
imp 3135 89
imp 3136 89
imp 3120 3137
imp 3138 89
imp 3139 89
imp 328 3140
imp 3141 89
imp 3142 89
all 3143
imp 3144 89
imp 3145 89
all 3146
imp 3147 89
imp 3148 596
imp 3149 89
imp 3150 89
imp 554 3151
imp 3152 89
imp 3153 89
imp 3113 3154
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
imp 3111 3168
imp 3169 89
imp 3106 3170
imp 3171 89
* 5 412
s 3173
+ 3174 1
= 3175 354
imp 3176 89
all 3177
imp 3178 89
+ 359 3173
= 127 3180
imp 3181 89
all 3182
imp 3183 89
imp 3184 89
imp 3179 3185
imp 3186 89
imp 348 3187
imp 523 3188
all 3189
all 3190
= 411 529
imp 3192 89
all 3193
imp 3194 89
+ 534 127
= 17 3196
imp 3197 89
all 3198
imp 3199 89
imp 3200 89
imp 3195 3201
imp 3202 89
imp 3203 89
imp 3191 3204
imp 3205 89
imp 3206 89
imp 328 3207
imp 3208 89
imp 3209 89
all 3210
imp 3211 89
imp 3212 89
all 3213
imp 3214 89
* 672 290
s 3216
= 7 3217
imp 3218 89
all 3219
imp 3220 89
* 1 3217
+ 3222 5
= 283 3223
imp 3224 89
all 3225
imp 3226 89
imp 3227 89
imp 3221 3228
imp 3229 89
imp 3230 692
imp 3231 89
imp 3232 89
imp 3215 3233
imp 3234 89
imp 3235 89
imp 3172 3236
imp 3237 89
imp 3238 89
imp 3101 3239
imp 3240 89
imp 3241 89
imp 3049 3242
imp 3243 89
imp 3244 89
all 3245
imp 3246 89
imp 3247 89
all 3248
imp 3249 89
imp 3250 89
all 3251
imp 3252 89
imp 3253 89
all 3254
imp 3255 89
imp 3256 89
all 3257
imp 3258 89
imp 3035 3259
imp 3035 89
imp 3261 191
imp 3262 89
imp 3260 3263
imp 3264 89
s 793
+ 3266 1
* 2026 5
s 3268
= 3267 3269
imp 3270 89
all 3271
imp 3272 89
* 1 3269
+ 3274 793
= 17 3275
imp 3276 89
all 3277
imp 3278 89
imp 3279 89
imp 3273 3280
imp 3281 89
= 7 449
imp 3283 89
all 3284
imp 3285 89
imp 3286 3014
all 3287
imp 3288 89
imp 3282 3289
imp 3290 89
imp 3291 89
imp 251 3292
imp 3293 89
imp 3294 89
all 3295
imp 3296 89
imp 3297 89
all 3298
imp 3299 89
imp 3265 3300
imp 3028 3301
all 3302
all 3303
all 3304
all 3305
all 3306
all 3307
all 3308
all 3309
= 7 263
imp 3311 89
all 3312
imp 3313 89
+ 112 277
s 3315
+ 3316 1
= 3317 795
imp 3318 89
all 3319
imp 3320 89
= 282 621
imp 3322 89
all 3323
imp 3324 89
= 289 412
imp 3325 3326
+ 621 1
= 3328 277
imp 3329 89
all 3330
imp 3331 89
imp 3332 298
imp 3333 89
imp 3327 3334
imp 3335 89
+ 3121 1
= 3337 277
imp 3338 89
all 3339
imp 3340 89
imp 3341 309
= 312 2555
v n23
= 169 3344
imp 3345 89
all 3346
imp 3347 89
imp 3348 368
all 3349
all 3350
s 329
* 3352 5
s 3353
= 373 3354
imp 3355 89
all 3356
imp 3357 89
* 1 3354
+ 3359 263
= 17 3360
imp 3361 89
all 3362
imp 3363 89
imp 3364 89
imp 3358 3365
imp 3366 89
imp 3367 89
imp 3351 3368
imp 3369 89
imp 3370 89
imp 328 3371
imp 3372 89
imp 3373 89
all 3374
imp 3375 89
imp 3376 89
all 3377
imp 3378 89
imp 3379 485
imp 3380 89
imp 3381 89
imp 3343 3382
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
imp 3393 89
all 3394
imp 3395 89
imp 3325 3396
imp 3397 89
imp 3342 3398
imp 3399 89
= 373 283
imp 3401 89
all 3402
imp 3403 89
imp 3404 511
= 293 263
imp 3406 89
all 3407
imp 3408 89
+ 313 112
= 3410 277
= 411 377
imp 3412 89
all 3413
imp 3414 89
+ 382 127
= 17 3416
imp 3417 89
all 3418
imp 3419 89
imp 3420 89
imp 3415 3421
imp 3422 89
imp 3423 89
imp 371 3424
imp 3425 89
imp 3426 89
imp 328 3427
imp 3428 89
imp 3429 89
all 3430
imp 3431 89
imp 3432 89
all 3433
imp 3434 89
imp 3435 596
imp 3436 89
imp 3437 89
imp 554 3438
imp 3439 89
imp 3440 89
imp 3411 3441
imp 3442 89
imp 3443 89
all 3444
imp 3445 89
imp 3446 89
all 3447
imp 3448 89
imp 3449 89
all 3450
imp 3451 89
imp 3452 89
all 3453
imp 3454 89
imp 3409 3455
imp 3456 89
imp 3405 3457
imp 3458 89
* 5 2555
s 3460
+ 3461 1
= 3462 354
imp 3463 89
all 3464
imp 3465 89
+ 359 3460
= 127 3467
imp 3468 89
all 3469
imp 3470 89
imp 3471 89
imp 3466 3472
imp 3473 89
imp 348 3474
imp 3117 3475
all 3476
all 3477
imp 3478 3137
imp 3479 89
imp 3480 89
imp 328 3481
imp 3482 89
imp 3483 89
all 3484
imp 3485 89
imp 3486 89
all 3487
imp 3488 89
* 672 313
s 3490
= 7 3491
imp 3492 89
all 3493
imp 3494 89
* 1 3491
+ 3496 5
= 562 3497
imp 3498 89
all 3499
imp 3500 89
imp 3501 89
imp 3495 3502
imp 3503 89
imp 3504 692
imp 3505 89
imp 3506 89
imp 3489 3507
imp 3508 89
imp 3509 89
imp 3459 3510
imp 3511 89
imp 3512 89
imp 3400 3513
imp 3514 89
imp 3515 89
imp 3336 3516
imp 3517 89
imp 3518 89
all 3519
imp 3520 89
imp 3521 89
all 3522
imp 3523 89
imp 3524 89
all 3525
imp 3526 89
imp 3527 89
all 3528
imp 3529 89
imp 3530 89
all 3531
imp 3532 89
imp 3321 3533
imp 3321 89
imp 3535 191
imp 3536 89
imp 3534 3537
imp 3538 89
imp 3539 746
imp 3540 89
imp 3541 89
imp 272 3542
imp 3543 89
imp 3544 89
all 3545
imp 3546 89
imp 3547 89
all 3548
imp 3549 89
imp 3314 3550
all 3551
imp 3552 89
imp 1332 3553
imp 3554 89
imp 3555 89
imp 251 3556
imp 3557 89
imp 3558 89
all 3559
imp 3560 89
imp 3561 89
all 3562
imp 3563 89
imp 3564 89
all 3565
imp 3566 89
= 7 372
imp 3568 89
all 3569
imp 3570 89
imp 3571 3550
all 3572
imp 3573 89
imp 1774 3574
imp 3575 89
imp 3576 89
imp 251 3577
imp 3578 89
imp 3579 89
all 3580
imp 3581 89
imp 3582 89
all 3583
imp 3584 89
imp 3585 89
all 3586
imp 3587 89
imp 3567 3588
all 3589
+ 112 288
s 3591
+ 3592 1
= 3593 830
imp 3594 89
all 3595
imp 3596 89
= 282 412
imp 3598 89
all 3599
imp 3600 89
= 289 283
imp 3601 3602
= 2844 277
imp 3604 89
all 3605
imp 3606 89
imp 3607 298
imp 3608 89
imp 3603 3609
imp 3610 89
+ 413 1
= 3612 277
imp 3613 89
all 3614
imp 3615 89
imp 3616 309
= 312 562
= 373 2861
imp 3619 89
all 3620
imp 3621 89
+ 2866 263
= 17 3623
imp 3624 89
all 3625
imp 3626 89
imp 3627 89
imp 3622 3628
imp 3629 89
imp 3630 89
imp 2857 3631
imp 3632 89
imp 3633 89
imp 328 3634
imp 3635 89
imp 3636 89
all 3637
imp 3638 89
imp 3639 89
all 3640
imp 3641 89
imp 3642 485
imp 3643 89
imp 3644 89
imp 3618 3645
imp 3646 89
imp 3647 89
all 3648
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
imp 3601 3659
imp 3660 89
imp 3617 3661
imp 3662 89
= 373 290
imp 3664 89
all 3665
imp 3666 89
imp 3667 511
+ 290 1
= 3669 263
imp 3670 89
all 3671
imp 3672 89
+ 621 112
= 3674 277
= 169 2858
imp 3676 89
all 3677
imp 3678 89
imp 3679 368
all 3680
all 3681
s 2555
* 3683 5
s 3684
= 411 3685
imp 3686 89
all 3687
imp 3688 89
* 1 3685
+ 3690 127
= 17 3691
imp 3692 89
all 3693
imp 3694 89
imp 3695 89
imp 3689 3696
imp 3697 89
imp 3698 89
imp 3682 3699
imp 3700 89
imp 3701 89
imp 328 3702
imp 3703 89
imp 3704 89
all 3705
imp 3706 89
imp 3707 89
all 3708
imp 3709 89
imp 3710 596
imp 3711 89
imp 3712 89
imp 554 3713
imp 3714 89
imp 3715 89
imp 3675 3716
imp 3717 89
imp 3718 89
all 3719
imp 3720 89
imp 3721 89
all 3722
imp 3723 89
imp 3724 89
all 3725
imp 3726 89
imp 3727 89
all 3728
imp 3729 89
imp 3673 3730
imp 3731 89
imp 3668 3732
imp 3733 89
* 5 562
s 3735
+ 3736 1
= 3737 354
imp 3738 89
all 3739
imp 3740 89
+ 359 3735
= 127 3742
imp 3743 89
all 3744
imp 3745 89
imp 3746 89
imp 3741 3747
imp 3748 89
imp 348 3749
imp 406 3750
all 3751
all 3752
imp 3753 429
imp 3754 89
imp 3755 89
imp 328 3756
imp 3757 89
imp 3758 89
all 3759
imp 3760 89
imp 3761 89
all 3762
imp 3763 89
* 672 621
s 3765
= 7 3766
imp 3767 89
all 3768
imp 3769 89
* 1 3766
+ 3771 5
= 313 3772
imp 3773 89
all 3774
imp 3775 89
imp 3776 89
imp 3770 3777
imp 3778 89
imp 3779 692
imp 3780 89
imp 3781 89
imp 3764 3782
imp 3783 89
imp 3784 89
imp 3734 3785
imp 3786 89
imp 3787 89
imp 3663 3788
imp 3789 89
imp 3790 89
imp 3611 3791
imp 3792 89
imp 3793 89
all 3794
imp 3795 89
imp 3796 89
all 3797
imp 3798 89
imp 3799 89
all 3800
imp 3801 89
imp 3802 89
all 3803
imp 3804 89
imp 3805 89
all 3806
imp 3807 89
imp 3597 3808
imp 3597 89
imp 3810 191
imp 3811 89
imp 3809 3812
imp 3813 89
imp 3814 746
imp 3815 89
imp 3816 89
imp 272 3817
imp 3818 89
imp 3819 89
all 3820
imp 3821 89
imp 3822 89
all 3823
imp 3824 89
imp 255 3825
all 3826
imp 3827 89
imp 1747 3828
imp 3829 89
imp 3830 89
imp 251 3831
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
ind 3567
hyp
spec 3840 0 3844
= 276 830
imp 3846 89
all 3847
imp 3848 89
imp 625 3750
all 3850
all 3851
imp 3852 660
imp 3853 89
imp 3854 89
imp 328 3855
imp 3856 89
imp 3857 89
all 3858
imp 3859 89
imp 3860 89
all 3861
imp 3862 89
imp 3863 3782
imp 3864 89
imp 3865 89
imp 620 3866
imp 3867 89
imp 3868 89
imp 3663 3869
imp 3870 89
imp 3871 89
imp 3611 3872
imp 3873 89
imp 3874 89
all 3875
imp 3876 89
imp 3877 89
all 3878
imp 3879 89
imp 3880 89
all 3881
imp 3882 89
imp 3883 89
all 3884
imp 3885 89
imp 3886 89
all 3887
imp 3888 89
imp 3849 3889
imp 3849 89
imp 3891 191
imp 3892 89
imp 3890 3893
imp 3894 89
imp 3895 746
imp 3896 89
imp 3897 89
imp 272 3898
imp 3899 89
imp 3900 89
all 3901
imp 3902 89
imp 3903 89
all 3904
imp 3905 89
imp 255 3906
all 3907
imp 3908 89
imp 251 3909
imp 3910 89
imp 3911 89
imp 251 3912
imp 3913 89
imp 3914 89
all 3915
imp 3916 89
imp 3917 89
all 3918
imp 3919 89
= 276 795
imp 3921 89
all 3922
imp 3923 89
imp 671 3507
imp 3925 89
imp 3926 89
imp 620 3927
imp 3928 89
imp 3929 89
imp 3400 3930
imp 3931 89
imp 3932 89
imp 3336 3933
imp 3934 89
imp 3935 89
all 3936
imp 3937 89
imp 3938 89
all 3939
imp 3940 89
imp 3941 89
all 3942
imp 3943 89
imp 3944 89
all 3945
imp 3946 89
imp 3947 89
all 3948
imp 3949 89
imp 3924 3950
imp 3924 89
imp 3952 191
imp 3953 89
imp 3951 3954
imp 3955 89
imp 3956 746
imp 3957 89
imp 3958 89
imp 272 3959
imp 3960 89
imp 3961 89
all 3962
imp 3963 89
imp 3964 89
all 3965
imp 3966 89
imp 255 3967
all 3968
imp 3969 89
imp 251 3970
imp 3971 89
imp 3972 89
imp 251 3973
imp 3974 89
imp 3975 89
all 3976
imp 3977 89
imp 3978 89
all 3979
imp 3980 89
all 3981
imp 671 2971
imp 3983 89
imp 3984 89
imp 620 3985
imp 3986 89
imp 3987 89
imp 506 3988
imp 3989 89
imp 3990 89
imp 302 3991
imp 3992 89
imp 3993 89
all 3994
imp 3995 89
imp 3996 89
all 3997
imp 3998 89
imp 3999 89
all 4000
imp 4001 89
imp 4002 89
all 4003
imp 4004 89
imp 4005 89
all 4006
imp 4007 89
imp 281 4008
imp 4009 725
imp 4010 89
imp 4011 746
imp 4012 89
imp 4013 89
imp 272 4014
imp 4015 89
imp 4016 89
all 4017
imp 4018 89
imp 4019 89
all 4020
imp 4021 89
imp 255 4022
all 4023
imp 4024 89
imp 251 4025
imp 4026 89
imp 4027 89
imp 251 4028
imp 4029 89
imp 4030 89
all 4031
imp 4032 89
imp 4033 89
all 4034
imp 4035 89
all 4036
all 4037
= 374 680
imp 4039 89
all 4040
imp 4041 89
imp 4042 89
imp 678 4043
imp 4044 89
imp 4045 692
imp 4046 89
imp 4047 89
imp 671 4048
imp 4049 89
imp 4050 89
imp 620 4051
imp 4052 89
imp 4053 89
imp 506 4054
imp 4055 89
imp 4056 89
imp 302 4057
imp 4058 89
imp 4059 89
all 4060
imp 4061 89
imp 4062 89
all 4063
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
imp 281 4074
imp 4075 725
imp 4076 89
imp 4077 746
imp 4078 89
imp 4079 89
imp 272 4080
imp 4081 89
imp 4082 89
all 4083
imp 4084 89
imp 4085 89
all 4086
imp 4087 89
imp 255 4088
all 4089
imp 4090 89
imp 251 4091
imp 4092 89
imp 4093 89
imp 251 4094
imp 4095 89
imp 4096 89
all 4097
imp 4098 89
imp 4099 89
all 4100
imp 4101 89
all 4102
all 4103
all 4104
spec 775 127 3844
spec 4105 112 4106
spec 4038 17 4107
spec 3982 5 4108
spec 3920 1 4109
mp 771 3845 4110
intro 4111
mp 3842 3843 4112
= 448 3269
imp 4114 89
all 4115
imp 4116 89
+ 3274 112
= 17 4118
imp 4119 89
all 4120
imp 4121 89
imp 4122 89
imp 4117 4123
imp 4124 89
imp 4125 3289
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
imp 4136 89
all 4137
imp 4138 89
imp 3265 89
all 4140
s 133
+ 4142 1
= 4143 288
imp 4144 89
all 4145
imp 4146 89
= 3107 290
imp 4148 89
all 4149
imp 4150 89
+ 277 127
= 4152 311
imp 4151 4153
= 3669 830
imp 4155 89
all 4156
imp 4157 89
imp 4158 298
imp 4159 89
imp 4154 4160
imp 4161 89
+ 1579 1
= 4163 830
imp 4164 89
all 4165
imp 4166 89
imp 4167 309
= 3112 621
= 373 3685
imp 4170 89
all 4171
imp 4172 89
+ 3690 263
= 17 4174
imp 4175 89
all 4176
imp 4177 89
imp 4178 89
imp 4173 4179
imp 4180 89
imp 4181 89
imp 3682 4182
imp 4183 89
imp 4184 89
imp 328 4185
imp 4186 89
imp 4187 89
all 4188
imp 4189 89
imp 4190 89
all 4191
imp 4192 89
imp 3148 482
imp 4194 89
imp 4195 89
imp 4193 4196
imp 4197 89
imp 4198 89
imp 4169 4199
imp 4200 89
imp 4201 89
all 4202
imp 4203 89
imp 4204 89
all 4205
imp 4206 89
imp 4207 89
all 4208
imp 4209 89
imp 4210 89
all 4211
imp 4212 89
imp 4151 4213
imp 4214 89
imp 4168 4215
imp 4216 89
* 5 621
s 4218
+ 4219 1
= 4220 354
imp 4221 89
all 4222
imp 4223 89
+ 359 4218
= 127 4225
imp 4226 89
all 4227
imp 4228 89
imp 4229 89
imp 4224 4230
imp 4231 89
imp 348 4232
imp 1474 4233
all 4234
all 4235
imp 4236 2192
imp 4237 89
imp 4238 89
imp 328 4239
imp 4240 89
imp 4241 89
all 4242
imp 4243 89
imp 4244 89
all 4245
imp 4246 89
* 1478 283
s 4248
= 7 4249
imp 4250 89
all 4251
imp 4252 89
* 1 4249
+ 4254 5
= 412 4255
imp 4256 89
all 4257
imp 4258 89
imp 4259 89
imp 4253 4260
imp 4261 89
imp 4262 692
imp 4263 89
imp 4264 89
imp 4247 4265
imp 4266 89
imp 4267 89
imp 2658 4268
imp 4269 89
imp 4270 89
imp 4217 4271
imp 4272 89
imp 4273 89
imp 4162 4274
imp 4275 89
imp 4276 89
all 4277
imp 4278 89
imp 4279 89
all 4280
imp 4281 89
imp 4282 89
all 4283
imp 4284 89
imp 4285 89
all 4286
imp 4287 89
imp 4288 89
all 4289
imp 4290 89
imp 4147 4291
imp 4147 89
imp 4293 191
imp 4294 89
imp 4292 4295
imp 4296 89
imp 4297 89
all 4298
imp 4299 89
= 2528 277
imp 4301 89
all 4302
imp 4303 89
imp 1474 641
all 4305
all 4306
imp 4307 2192
imp 4308 89
imp 4309 89
imp 328 4310
imp 4311 89
imp 4312 89
all 4313
imp 4314 89
imp 4315 89
all 4316
imp 4317 89
imp 4318 695
imp 4319 89
imp 4320 89
imp 2658 4321
imp 4322 89
imp 4323 89
imp 506 4324
imp 4325 89
imp 4326 89
imp 302 4327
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
imp 4341 89
all 4342
imp 4343 89
imp 4304 4344
imp 4304 89
imp 4346 191
imp 4347 89
imp 4345 4348
imp 4349 89
imp 4350 89
all 4351
imp 4352 89
all 4353
= 2528 830
imp 4355 89
all 4356
imp 4357 89
imp 2688 3782
imp 4359 89
imp 4360 89
imp 2658 4361
imp 4362 89
imp 4363 89
imp 3663 4364
imp 4365 89
imp 4366 89
imp 3611 4367
imp 4368 89
imp 4369 89
all 4370
imp 4371 89
imp 4372 89
all 4373
imp 4374 89
imp 4375 89
all 4376
imp 4377 89
imp 4378 89
all 4379
imp 4380 89
imp 4381 89
all 4382
imp 4383 89
imp 4358 4384
imp 4358 89
imp 4386 191
imp 4387 89
imp 4385 4388
imp 4389 89
imp 4390 89
all 4391
imp 4392 89
all 4393
all 4394
imp 2688 3507
imp 4396 89
imp 4397 89
imp 2658 4398
imp 4399 89
imp 4400 89
imp 2611 4401
imp 4402 89
imp 4403 89
imp 2547 4404
imp 4405 89
imp 4406 89
all 4407
imp 4408 89
imp 4409 89
all 4410
imp 4411 89
imp 4412 89
all 4413
imp 4414 89
imp 4415 89
all 4416
imp 4417 89
imp 4418 89
all 4419
imp 4420 89
imp 2532 4421
imp 4422 2736
imp 4423 89
imp 4424 89
all 4425
imp 4426 89
all 4427
all 4428
all 4429
= 2555 2696
imp 4431 89
all 4432
imp 4433 89
imp 4434 89
imp 2694 4435
imp 4436 89
imp 4437 692
imp 4438 89
imp 4439 89
imp 2688 4440
imp 4441 89
imp 4442 89
imp 2658 4443
imp 4444 89
imp 4445 89
imp 2611 4446
imp 4447 89
imp 4448 89
imp 2547 4449
imp 4450 89
imp 4451 89
all 4452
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
all 4464
imp 4465 89
imp 2532 4466
imp 4467 2736
imp 4468 89
imp 4469 89
all 4470
imp 4471 89
all 4472
all 4473
all 4474
all 4475
spec 2746 273 3844
spec 4476 263 4477
spec 4430 127 4478
spec 4395 112 4479
spec 4354 5 4480
spec 4300 17 4481
s 449
* 4483 5
s 4484
= 448 4485
imp 4486 89
all 4487
imp 4488 89
* 1 4485
+ 4490 112
= 17 4491
imp 4492 89
all 4493
imp 4494 89
imp 4495 89
imp 4489 4496
imp 4497 89
= 7 838
imp 4499 89
all 4500
imp 4501 89
+ 112 795
s 4503
+ 4504 1
= 4505 290
imp 4506 89
all 4507
imp 4508 89
= 282 562
imp 4510 89
all 4511
imp 4512 89
= 289 313
imp 4513 4514
+ 562 1
= 4516 277
imp 4517 89
all 4518
imp 4519 89
imp 4520 298
imp 4521 89
imp 4515 4522
imp 4523 89
+ 563 1
= 4525 277
imp 4526 89
all 4527
imp 4528 89
imp 4529 309
= 312 2858
v n25
= 169 4532
imp 4533 89
all 4534
imp 4535 89
imp 4536 368
all 4537
all 4538
s 3344
* 4540 5
s 4541
= 373 4542
imp 4543 89
all 4544
imp 4545 89
* 1 4542
+ 4547 263
= 17 4548
imp 4549 89
all 4550
imp 4551 89
imp 4552 89
imp 4546 4553
imp 4554 89
imp 4555 89
imp 4539 4556
imp 4557 89
imp 4558 89
imp 328 4559
imp 4560 89
imp 4561 89
all 4562
imp 4563 89
imp 4564 89
all 4565
imp 4566 89
imp 4567 485
imp 4568 89
imp 4569 89
imp 4531 4570
imp 4571 89
imp 4572 89
all 4573
imp 4574 89
imp 4575 89
all 4576
imp 4577 89
imp 4578 89
all 4579
imp 4580 89
imp 4581 89
all 4582
imp 4583 89
imp 4513 4584
imp 4585 89
imp 4530 4586
imp 4587 89
= 373 621
imp 4589 89
all 4590
imp 4591 89
imp 4592 511
= 3328 263
imp 4594 89
all 4595
imp 4596 89
+ 2555 112
= 4598 277
= 411 3354
imp 4600 89
all 4601
imp 4602 89
+ 3359 127
= 17 4604
imp 4605 89
all 4606
imp 4607 89
imp 4608 89
imp 4603 4609
imp 4610 89
imp 4611 89
imp 3351 4612
imp 4613 89
imp 4614 89
imp 328 4615
imp 4616 89
imp 4617 89
all 4618
imp 4619 89
imp 4620 89
all 4621
imp 4622 89
imp 4623 596
imp 4624 89
imp 4625 89
imp 554 4626
imp 4627 89
imp 4628 89
imp 4599 4629
imp 4630 89
imp 4631 89
all 4632
imp 4633 89
imp 4634 89
all 4635
imp 4636 89
imp 4637 89
all 4638
imp 4639 89
imp 4640 89
all 4641
imp 4642 89
imp 4597 4643
imp 4644 89
imp 4593 4645
imp 4646 89
* 5 2858
s 4648
+ 4649 1
= 4650 354
imp 4651 89
all 4652
imp 4653 89
+ 359 4648
= 127 4655
imp 4656 89
all 4657
imp 4658 89
imp 4659 89
imp 4654 4660
imp 4661 89
imp 348 4662
imp 558 4663
all 4664
all 4665
imp 4666 579
imp 4667 89
imp 4668 89
imp 328 4669
imp 4670 89
imp 4671 89
all 4672
imp 4673 89
imp 4674 89
all 4675
imp 4676 89
* 672 2555
s 4678
= 7 4679
imp 4680 89
all 4681
imp 4682 89
* 1 4679
+ 4684 5
= 374 4685
imp 4686 89
all 4687
imp 4688 89
imp 4689 89
imp 4683 4690
imp 4691 89
imp 4692 692
imp 4693 89
imp 4694 89
imp 4677 4695
imp 4696 89
imp 4697 89
imp 4647 4698
imp 4699 89
imp 4700 89
imp 4588 4701
imp 4702 89
imp 4703 89
imp 4524 4704
imp 4705 89
imp 4706 89
all 4707
imp 4708 89
imp 4709 89
all 4710
imp 4711 89
imp 4712 89
all 4713
imp 4714 89
imp 4715 89
all 4716
imp 4717 89
imp 4718 89
all 4719
imp 4720 89
imp 4509 4721
imp 4509 89
imp 4723 191
imp 4724 89
imp 4722 4725
imp 4726 89
imp 4727 746
imp 4728 89
imp 4729 89
imp 272 4730
imp 4731 89
imp 4732 89
all 4733
imp 4734 89
imp 4735 89
all 4736
imp 4737 89
imp 4502 4738
all 4739
imp 4740 89
imp 4498 4741
imp 4742 89
imp 4743 89
imp 251 4744
imp 4745 89
imp 4746 89
all 4747
imp 4748 89
imp 4749 89
all 4750
imp 4751 89
imp 4752 89
all 4753
imp 4754 89
spec 4753 8 3844
= 373 451
imp 4757 89
all 4758
imp 4759 89
+ 456 263
= 17 4761
imp 4762 89
all 4763
imp 4764 89
imp 4765 89
imp 4760 4766
imp 4767 89
= 7 288
imp 4769 89
all 4770
imp 4771 89
imp 4772 4738
all 4773
imp 4774 89
imp 4768 4775
imp 4776 89
imp 4777 89
imp 251 4778
imp 4779 89
imp 4780 89
all 4781
imp 4782 89
imp 4783 89
all 4784
imp 4785 89
+ 127 263
s 4787
+ 4788 1
= 4789 288
imp 4790 89
all 4791
imp 4792 89
= 373 795
imp 4794 89
all 4795
imp 4796 89
imp 4797 511
= 2539 263
imp 4799 89
all 4800
imp 4801 89
+ 283 112
= 4803 277
imp 2562 2942
imp 4805 89
imp 4806 89
imp 328 4807
imp 4808 89
imp 4809 89
all 4810
imp 4811 89
imp 4812 89
all 4813
imp 4814 89
imp 4815 596
imp 4816 89
imp 4817 89
imp 554 4818
imp 4819 89
imp 4820 89
imp 4804 4821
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
imp 4832 89
all 4833
imp 4834 89
imp 4802 4835
imp 4836 89
imp 4798 4837
imp 4838 89
imp 1575 4233
all 4840
all 4841
imp 4842 1595
imp 4843 89
imp 4844 89
imp 328 4845
imp 4846 89
imp 4847 89
all 4848
imp 4849 89
imp 4850 89
all 4851
imp 4852 89
imp 4853 4265
imp 4854 89
imp 4855 89
imp 4839 4856
imp 4857 89
imp 4858 89
imp 4217 4859
imp 4860 89
imp 4861 89
imp 4162 4862
imp 4863 89
imp 4864 89
all 4865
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
imp 4793 4879
imp 4793 89
imp 4881 191
imp 4882 89
imp 4880 4883
imp 4884 89
s 1469
+ 4886 1
= 4887 4485
imp 4888 89
all 4889
imp 4890 89
+ 4490 1469
= 17 4892
imp 4893 89
all 4894
imp 4895 89
imp 4896 89
imp 4891 4897
imp 4898 89
imp 4899 4741
imp 4900 89
imp 4901 89
imp 251 4902
imp 4903 89
imp 4904 89
all 4905
imp 4906 89
imp 4907 89
all 4908
imp 4909 89
imp 4885 4910
imp 4786 4911
= 7 277
imp 4913 89
all 4914
imp 4915 89
+ 112 311
s 4917
+ 4918 1
= 4919 283
imp 4920 89
all 4921
imp 4922 89
= 282 2555
imp 4924 89
all 4925
imp 4926 89
= 289 562
imp 4927 4928
+ 2555 1
= 4930 277
imp 4931 89
all 4932
imp 4933 89
imp 4934 298
imp 4935 89
imp 4929 4936
imp 4937 89
+ 3683 1
= 4939 277
imp 4940 89
all 4941
imp 4942 89
imp 4943 309
= 312 329
v n26
= 169 4946
imp 4947 89
all 4948
imp 4949 89
imp 4950 368
all 4951
all 4952
s 2781
* 4954 5
s 4955
= 373 4956
imp 4957 89
all 4958
imp 4959 89
* 1 4956
+ 4961 263
= 17 4962
imp 4963 89
all 4964
imp 4965 89
imp 4966 89
imp 4960 4967
imp 4968 89
imp 4969 89
imp 4953 4970
imp 4971 89
imp 4972 89
imp 328 4973
imp 4974 89
imp 4975 89
all 4976
imp 4977 89
imp 4978 89
all 4979
imp 4980 89
imp 4981 485
imp 4982 89
imp 4983 89
imp 4945 4984
imp 4985 89
imp 4986 89
all 4987
imp 4988 89
imp 4989 89
all 4990
imp 4991 89
imp 4992 89
all 4993
imp 4994 89
imp 4995 89
all 4996
imp 4997 89
imp 4927 4998
imp 4999 89
imp 4944 5000
imp 5001 89
= 373 313
imp 5003 89
all 5004
imp 5005 89
imp 5006 511
= 2765 263
imp 5008 89
all 5009
imp 5010 89
+ 374 112
= 5012 277
= 411 2792
imp 5014 89
all 5015
imp 5016 89
+ 2797 127
= 17 5018
imp 5019 89
all 5020
imp 5021 89
imp 5022 89
imp 5017 5023
imp 5024 89
imp 5025 89
imp 2788 5026
imp 5027 89
imp 5028 89
imp 328 5029
imp 5030 89
imp 5031 89
all 5032
imp 5033 89
imp 5034 89
all 5035
imp 5036 89
imp 5037 596
imp 5038 89
imp 5039 89
imp 554 5040
imp 5041 89
imp 5042 89
imp 5013 5043
imp 5044 89
imp 5045 89
all 5046
imp 5047 89
imp 5048 89
all 5049
imp 5050 89
imp 5051 89
all 5052
imp 5053 89
imp 5054 89
all 5055
imp 5056 89
imp 5011 5057
imp 5058 89
imp 5007 5059
imp 5060 89
* 5 329
s 5062
+ 5063 1
= 5064 354
imp 5065 89
all 5066
imp 5067 89
+ 359 5062
= 127 5069
imp 5070 89
all 5071
imp 5072 89
imp 5073 89
imp 5068 5074
imp 5075 89
imp 348 5076
imp 3679 5077
all 5078
all 5079
imp 5080 3699
imp 5081 89
imp 5082 89
imp 328 5083
imp 5084 89
imp 5085 89
all 5086
imp 5087 89
imp 5088 89
all 5089
imp 5090 89
* 672 374
s 5092
= 7 5093
imp 5094 89
all 5095
imp 5096 89
* 1 5093
+ 5098 5
= 2858 5099
imp 5100 89
all 5101
imp 5102 89
imp 5103 89
imp 5097 5104
imp 5105 89
imp 5106 692
imp 5107 89
imp 5108 89
imp 5091 5109
imp 5110 89
imp 5111 89
imp 5061 5112
imp 5113 89
imp 5114 89
imp 5002 5115
imp 5116 89
imp 5117 89
imp 4938 5118
imp 5119 89
imp 5120 89
all 5121
imp 5122 89
imp 5123 89
all 5124
imp 5125 89
imp 5126 89
all 5127
imp 5128 89
imp 5129 89
all 5130
imp 5131 89
imp 5132 89
all 5133
imp 5134 89
imp 4923 5135
imp 4923 89
imp 5137 191
imp 5138 89
imp 5136 5139
imp 5140 89
imp 5141 746
imp 5142 89
imp 5143 89
imp 272 5144
imp 5145 89
imp 5146 89
all 5147
imp 5148 89
imp 5149 89
all 5150
imp 5151 89
imp 4916 5152
all 5153
imp 5154 89
imp 853 5155
imp 5156 89
imp 5157 89
imp 251 5158
imp 5159 89
imp 5160 89
all 5161
imp 5162 89
imp 5163 89
all 5164
imp 5165 89
+ 263 273
s 5167
+ 5168 1
= 5169 277
imp 5170 89
all 5171
imp 5172 89
= 2539 283
imp 5174 89
all 5175
imp 5176 89
+ 830 127
= 5178 290
imp 5177 5179
= 293 795
imp 5181 89
all 5182
imp 5183 89
imp 5184 298
imp 5185 89
imp 5180 5186
imp 5187 89
= 304 795
imp 5189 89
all 5190
imp 5191 89
imp 5192 309
= 4803 313
imp 4815 482
imp 5195 89
imp 5196 89
imp 402 5197
imp 5198 89
imp 5199 89
imp 5194 5200
imp 5201 89
imp 5202 89
all 5203
imp 5204 89
imp 5205 89
all 5206
imp 5207 89
imp 5208 89
all 5209
imp 5210 89
imp 5211 89
all 5212
imp 5213 89
imp 5177 5214
imp 5215 89
imp 5193 5216
imp 5217 89
* 1894 412
s 5219
= 7 5220
imp 5221 89
all 5222
imp 5223 89
* 1 5220
+ 5225 5
= 621 5226
imp 5227 89
all 5228
imp 5229 89
imp 5230 89
imp 5224 5231
imp 5232 89
imp 5233 692
imp 5234 89
imp 5235 89
imp 671 5236
imp 5237 89
imp 5238 89
imp 620 5239
imp 5240 89
imp 5241 89
imp 5218 5242
imp 5243 89
imp 5244 89
imp 5188 5245
imp 5246 89
imp 5247 89
all 5248
imp 5249 89
imp 5250 89
all 5251
imp 5252 89
imp 5253 89
all 5254
imp 5255 89
imp 5256 89
all 5257
imp 5258 89
imp 5259 89
all 5260
imp 5261 89
imp 5173 5262
imp 5173 89
imp 5264 191
imp 5265 89
imp 5263 5266
imp 5267 89
s 838
* 5269 5
s 5270
= 3267 5271
imp 5272 89
all 5273
imp 5274 89
* 1 5271
+ 5276 793
= 17 5277
imp 5278 89
all 5279
imp 5280 89
imp 5281 89
imp 5275 5282
imp 5283 89
= 7 672
imp 5285 89
all 5286
imp 5287 89
imp 5288 5152
all 5289
imp 5290 89
imp 5284 5291
imp 5292 89
imp 5293 89
imp 251 5294
imp 5295 89
imp 5296 89
all 5297
imp 5298 89
imp 5299 89
all 5300
imp 5301 89
imp 5268 5302
imp 5166 5303
all 5304
+ 112 290
s 5306
+ 5307 1
= 5308 412
imp 5309 89
all 5310
imp 5311 89
= 282 374
imp 5313 89
all 5314
imp 5315 89
= 289 2555
imp 5316 5317
+ 374 1
= 5319 277
imp 5320 89
all 5321
imp 5322 89
imp 5323 298
imp 5324 89
imp 5318 5325
imp 5326 89
+ 375 1
= 5328 277
imp 5329 89
all 5330
imp 5331 89
imp 5332 309
= 312 2789
v n27
= 169 5335
imp 5336 89
all 5337
imp 5338 89
imp 5339 368
all 5340
all 5341
s 4532
* 5343 5
s 5344
= 373 5345
imp 5346 89
all 5347
imp 5348 89
* 1 5345
+ 5350 263
= 17 5351
imp 5352 89
all 5353
imp 5354 89
imp 5355 89
imp 5349 5356
imp 5357 89
imp 5358 89
imp 5342 5359
imp 5360 89
imp 5361 89
imp 328 5362
imp 5363 89
imp 5364 89
all 5365
imp 5366 89
imp 5367 89
all 5368
imp 5369 89
imp 5370 485
imp 5371 89
imp 5372 89
imp 5334 5373
imp 5374 89
imp 5375 89
all 5376
imp 5377 89
imp 5378 89
all 5379
imp 5380 89
imp 5381 89
all 5382
imp 5383 89
imp 5384 89
all 5385
imp 5386 89
imp 5316 5387
imp 5388 89
imp 5333 5389
imp 5390 89
= 373 562
imp 5392 89
all 5393
imp 5394 89
imp 5395 511
= 4516 263
imp 5397 89
all 5398
imp 5399 89
+ 2858 112
= 5401 277
= 411 4542
imp 5403 89
all 5404
imp 5405 89
+ 4547 127
= 17 5407
imp 5408 89
all 5409
imp 5410 89
imp 5411 89
imp 5406 5412
imp 5413 89
imp 5414 89
imp 4539 5415
imp 5416 89
imp 5417 89
imp 328 5418
imp 5419 89
imp 5420 89
all 5421
imp 5422 89
imp 5423 89
all 5424
imp 5425 89
imp 5426 596
imp 5427 89
imp 5428 89
imp 554 5429
imp 5430 89
imp 5431 89
imp 5402 5432
imp 5433 89
imp 5434 89
all 5435
imp 5436 89
imp 5437 89
all 5438
imp 5439 89
imp 5440 89
all 5441
imp 5442 89
imp 5443 89
all 5444
imp 5445 89
imp 5400 5446
imp 5447 89
imp 5396 5448
imp 5449 89
* 5 2789
s 5451
+ 5452 1
= 5453 354
imp 5454 89
all 5455
imp 5456 89
+ 359 5451
= 127 5458
imp 5459 89
all 5460
imp 5461 89
imp 5462 89
imp 5457 5463
imp 5464 89
imp 348 5465
imp 333 5466
all 5467
all 5468
imp 5469 3424
imp 5470 89
imp 5471 89
imp 328 5472
imp 5473 89
imp 5474 89
all 5475
imp 5476 89
imp 5477 89
all 5478
imp 5479 89
* 672 2858
s 5481
= 7 5482
imp 5483 89
all 5484
imp 5485 89
* 1 5482
+ 5487 5
= 329 5488
imp 5489 89
all 5490
imp 5491 89
imp 5492 89
imp 5486 5493
imp 5494 89
imp 5495 692
imp 5496 89
imp 5497 89
imp 5480 5498
imp 5499 89
imp 5500 89
imp 5450 5501
imp 5502 89
imp 5503 89
imp 5391 5504
imp 5505 89
imp 5506 89
imp 5327 5507
imp 5508 89
imp 5509 89
all 5510
imp 5511 89
imp 5512 89
all 5513
imp 5514 89
imp 5515 89
all 5516
imp 5517 89
imp 5518 89
all 5519
imp 5520 89
imp 5521 89
all 5522
imp 5523 89
imp 5312 5524
imp 5312 89
imp 5526 191
imp 5527 89
imp 5525 5528
imp 5529 89
imp 5530 746
imp 5531 89
imp 5532 89
imp 272 5533
imp 5534 89
imp 5535 89
all 5536
imp 5537 89
imp 5538 89
all 5539
imp 5540 89
imp 2751 5541
all 5542
imp 5543 89
imp 1843 5544
imp 5545 89
imp 5546 89
imp 251 5547
imp 5548 89
imp 5549 89
all 5550
imp 5551 89
imp 5552 89
all 5553
imp 5554 89
imp 3286 5541
all 5556
imp 5557 89
imp 3282 5558
imp 5559 89
imp 5560 89
imp 251 5561
imp 5562 89
imp 5563 89
all 5564
imp 5565 89
imp 5566 89
all 5567
imp 5568 89
imp 3814 5569
imp 5555 5570
all 5571
all 5572
= 2754 621
imp 5574 89
all 5575
imp 5576 89
= 282 2858
imp 5578 89
all 5579
imp 5580 89
= 289 374
imp 5581 5582
+ 2858 1
= 5584 277
imp 5585 89
all 5586
imp 5587 89
imp 5588 298
imp 5589 89
imp 5583 5590
imp 5591 89
+ 2859 1
= 5593 277
imp 5594 89
all 5595
imp 5596 89
imp 5597 309
= 312 3344
v n28
= 169 5600
imp 5601 89
all 5602
imp 5603 89
imp 5604 368
all 5605
all 5606
s 4946
* 5608 5
s 5609
= 373 5610
imp 5611 89
all 5612
imp 5613 89
* 1 5610
+ 5615 263
= 17 5616
imp 5617 89
all 5618
imp 5619 89
imp 5620 89
imp 5614 5621
imp 5622 89
imp 5623 89
imp 5607 5624
imp 5625 89
imp 5626 89
imp 328 5627
imp 5628 89
imp 5629 89
all 5630
imp 5631 89
imp 5632 89
all 5633
imp 5634 89
imp 5635 485
imp 5636 89
imp 5637 89
imp 5599 5638
imp 5639 89
imp 5640 89
all 5641
imp 5642 89
imp 5643 89
all 5644
imp 5645 89
imp 5646 89
all 5647
imp 5648 89
imp 5649 89
all 5650
imp 5651 89
imp 5581 5652
imp 5653 89
imp 5598 5654
imp 5655 89
* 5 3344
s 5657
+ 5658 1
= 5659 354
imp 5660 89
all 5661
imp 5662 89
+ 359 5657
= 127 5664
imp 5665 89
all 5666
imp 5667 89
imp 5668 89
imp 5663 5669
imp 5670 89
imp 348 5671
imp 2559 5672
all 5673
all 5674
imp 5675 2942
imp 5676 89
imp 5677 89
imp 328 5678
imp 5679 89
imp 5680 89
all 5681
imp 5682 89
imp 5683 89
all 5684
imp 5685 89
* 672 329
s 5687
= 7 5688
imp 5689 89
all 5690
imp 5691 89
* 1 5688
+ 5693 5
= 2789 5694
imp 5695 89
all 5696
imp 5697 89
imp 5698 89
imp 5692 5699
imp 5700 89
imp 5701 692
imp 5702 89
imp 5703 89
imp 5686 5704
imp 5705 89
imp 5706 89
imp 2910 5707
imp 5708 89
imp 5709 89
imp 5656 5710
imp 5711 89
imp 5712 89
imp 5592 5713
imp 5714 89
imp 5715 89
all 5716
imp 5717 89
imp 5718 89
all 5719
imp 5720 89
imp 5721 89
all 5722
imp 5723 89
imp 5724 89
all 5725
imp 5726 89
imp 5727 89
all 5728
imp 5729 89
imp 5577 5730
imp 5577 89
imp 5732 191
imp 5733 89
imp 5731 5734
imp 5735 89
imp 5736 746
imp 5737 89
imp 5738 89
imp 272 5739
imp 5740 89
imp 5741 89
all 5742
imp 5743 89
imp 5744 89
all 5745
imp 5746 89
imp 2751 5747
all 5748
imp 5749 89
imp 1843 5750
imp 5751 89
imp 5752 89
imp 251 5753
imp 5754 89
imp 5755 89
all 5756
imp 5757 89
imp 5758 89
all 5759
imp 5760 89
= 3031 795
imp 5762 89
all 5763
imp 5764 89
imp 523 3475
all 5766
all 5767
imp 5768 3204
imp 5769 89
imp 5770 89
imp 328 5771
imp 5772 89
imp 5773 89
all 5774
imp 5775 89
imp 5776 89
all 5777
imp 5778 89
imp 5779 3507
imp 5780 89
imp 5781 89
imp 3172 5782
imp 5783 89
imp 5784 89
imp 3400 5785
imp 5786 89
imp 5787 89
imp 3336 5788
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
imp 5799 89
all 5800
imp 5801 89
imp 5802 89
all 5803
imp 5804 89
imp 5765 5805
imp 5765 89
imp 5807 191
imp 5808 89
imp 5806 5809
imp 5810 89
imp 3286 5747
all 5812
imp 5813 89
imp 3282 5814
imp 5815 89
imp 5816 89
imp 251 5817
imp 5818 89
imp 5819 89
all 5820
imp 5821 89
imp 5822 89
all 5823
imp 5824 89
imp 5811 5825
imp 5761 5826
all 5827
all 5828
all 5829
= 2754 313
imp 5831 89
all 5832
imp 5833 89
= 282 329
imp 5835 89
all 5836
imp 5837 89
= 289 2858
imp 5838 5839
+ 329 1
= 5841 277
imp 5842 89
all 5843
imp 5844 89
imp 5845 298
imp 5846 89
imp 5840 5847
imp 5848 89
+ 3352 1
= 5850 277
imp 5851 89
all 5852
imp 5853 89
imp 5854 309
= 312 2781
v n29
= 169 5857
imp 5858 89
all 5859
imp 5860 89
imp 5861 368
all 5862
all 5863
s 5335
* 5865 5
s 5866
= 373 5867
imp 5868 89
all 5869
imp 5870 89
* 1 5867
+ 5872 263
= 17 5873
imp 5874 89
all 5875
imp 5876 89
imp 5877 89
imp 5871 5878
imp 5879 89
imp 5880 89
imp 5864 5881
imp 5882 89
imp 5883 89
imp 328 5884
imp 5885 89
imp 5886 89
all 5887
imp 5888 89
imp 5889 89
all 5890
imp 5891 89
imp 5892 485
imp 5893 89
imp 5894 89
imp 5856 5895
imp 5896 89
imp 5897 89
all 5898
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
imp 5838 5909
imp 5910 89
imp 5855 5911
imp 5912 89
* 672 2789
s 5914
= 7 5915
imp 5916 89
all 5917
imp 5918 89
* 1 5915
+ 5920 5
= 3344 5921
imp 5922 89
all 5923
imp 5924 89
imp 5925 89
imp 5919 5926
imp 5927 89
imp 5928 692
imp 5929 89
imp 5930 89
imp 2953 5931
imp 5932 89
imp 5933 89
imp 2910 5934
imp 5935 89
imp 5936 89
imp 5913 5937
imp 5938 89
imp 5939 89
imp 5849 5940
imp 5941 89
imp 5942 89
all 5943
imp 5944 89
imp 5945 89
all 5946
imp 5947 89
imp 5948 89
all 5949
imp 5950 89
imp 5951 89
all 5952
imp 5953 89
imp 5954 89
all 5955
imp 5956 89
imp 5834 5957
imp 5834 89
imp 5959 191
imp 5960 89
imp 5958 5961
imp 5962 89
imp 5963 746
imp 5964 89
imp 5965 89
imp 272 5966
imp 5967 89
imp 5968 89
all 5969
imp 5970 89
imp 5971 89
all 5972
imp 5973 89
imp 2751 5974
all 5975
imp 5976 89
imp 1843 5977
imp 5978 89
imp 5979 89
imp 251 5980
imp 5981 89
imp 5982 89
all 5983
imp 5984 89
imp 5985 89
all 5986
imp 5987 89
= 3031 311
imp 5989 89
all 5990
imp 5991 89
imp 3215 2971
imp 5993 89
imp 5994 89
imp 3172 5995
imp 5996 89
imp 5997 89
imp 2838 5998
imp 5999 89
imp 6000 89
imp 2773 6001
imp 6002 89
imp 6003 89
all 6004
imp 6005 89
imp 6006 89
all 6007
imp 6008 89
imp 6009 89
all 6010
imp 6011 89
imp 6012 89
all 6013
imp 6014 89
imp 6015 89
all 6016
imp 6017 89
imp 5992 6018
imp 5992 89
imp 6020 191
imp 6021 89
imp 6019 6022
imp 6023 89
imp 3286 5974
all 6025
imp 6026 89
imp 3282 6027
imp 6028 89
imp 6029 89
imp 251 6030
imp 6031 89
imp 6032 89
all 6033
imp 6034 89
imp 6035 89
all 6036
imp 6037 89
imp 6024 6038
imp 5988 6039
all 6040
all 6041
all 6042
all 6043
* 672 3344
s 6045
= 7 6046
imp 6047 89
all 6048
imp 6049 89
* 1 6046
+ 6051 5
= 2781 6052
imp 6053 89
all 6054
imp 6055 89
imp 6056 89
imp 6050 6057
imp 6058 89
imp 6059 692
imp 6060 89
imp 6061 89
imp 2953 6062
imp 6063 89
imp 6064 89
imp 2910 6065
imp 6066 89
imp 6067 89
imp 2838 6068
imp 6069 89
imp 6070 89
imp 2773 6071
imp 6072 89
imp 6073 89
all 6074
imp 6075 89
imp 6076 89
all 6077
imp 6078 89
imp 6079 89
all 6080
imp 6081 89
imp 6082 89
all 6083
imp 6084 89
imp 6085 89
all 6086
imp 6087 89
imp 2758 6088
imp 6089 3001
imp 6090 89
imp 6091 746
imp 6092 89
imp 6093 89
imp 272 6094
imp 6095 89
imp 6096 89
all 6097
imp 6098 89
imp 6099 89
all 6100
imp 6101 89
imp 2751 6102
all 6103
imp 6104 89
imp 1843 6105
imp 6106 89
imp 6107 89
imp 251 6108
imp 6109 89
imp 6110 89
all 6111
imp 6112 89
imp 6113 89
all 6114
imp 6115 89
imp 3215 4695
imp 6117 89
imp 6118 89
imp 3172 6119
imp 6120 89
imp 6121 89
imp 3101 6122
imp 6123 89
imp 6124 89
imp 3049 6125
imp 6126 89
imp 6127 89
all 6128
imp 6129 89
imp 6130 89
all 6131
imp 6132 89
imp 6133 89
all 6134
imp 6135 89
imp 6136 89
all 6137
imp 6138 89
imp 6139 89
all 6140
imp 6141 89
imp 3035 6142
imp 6143 3263
imp 6144 89
imp 3286 6102
all 6146
imp 6147 89
imp 3282 6148
imp 6149 89
imp 6150 89
imp 251 6151
imp 6152 89
imp 6153 89
all 6154
imp 6155 89
imp 6156 89
all 6157
imp 6158 89
imp 6145 6159
imp 6116 6160
all 6161
all 6162
all 6163
all 6164
all 6165
= 4532 2961
imp 6167 89
all 6168
imp 6169 89
imp 6170 89
imp 2959 6171
imp 6172 89
imp 6173 692
imp 6174 89
imp 6175 89
imp 2953 6176
imp 6177 89
imp 6178 89
imp 2910 6179
imp 6180 89
imp 6181 89
imp 2838 6182
imp 6183 89
imp 6184 89
imp 2773 6185
imp 6186 89
imp 6187 89
all 6188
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
imp 2758 6202
imp 6203 3001
imp 6204 89
imp 6205 746
imp 6206 89
imp 6207 89
imp 272 6208
imp 6209 89
imp 6210 89
all 6211
imp 6212 89
imp 6213 89
all 6214
imp 6215 89
imp 2751 6216
all 6217
imp 6218 89
imp 1843 6219
imp 6220 89
imp 6221 89
imp 251 6222
imp 6223 89
imp 6224 89
all 6225
imp 6226 89
imp 6227 89
all 6228
imp 6229 89
= 2858 3223
imp 6231 89
all 6232
imp 6233 89
imp 6234 89
imp 3221 6235
imp 6236 89
imp 6237 692
imp 6238 89
imp 6239 89
imp 3215 6240
imp 6241 89
imp 6242 89
imp 3172 6243
imp 6244 89
imp 6245 89
imp 3101 6246
imp 6247 89
imp 6248 89
imp 3049 6249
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
imp 6260 89
all 6261
imp 6262 89
imp 6263 89
all 6264
imp 6265 89
imp 3035 6266
imp 6267 3263
imp 6268 89
imp 3286 6216
all 6270
imp 6271 89
imp 3282 6272
imp 6273 89
imp 6274 89
imp 251 6275
imp 6276 89
imp 6277 89
all 6278
imp 6279 89
imp 6280 89
all 6281
imp 6282 89
imp 6269 6283
imp 6230 6284
all 6285
all 6286
all 6287
all 6288
all 6289
all 6290
spec 3309 288 3844
spec 6291 273 6292
spec 6166 263 6293
spec 6044 127 6294
spec 5830 112 6295
spec 5573 17 6296
spec 5305 5 6297
spec 4912 1 6298
mp 3028 6299 3844
mp 3265 6300 3844
mp 3300 4756 6301
intro 6302
mp 4755 3844 6303
intro 6304
gen 6305
mp 4141 4482 6306
intro 6307
dne 6308
mp 4139 3844 6309
intro 6310
gen 6311
mp 3566 3844 6312
intro 6313
dne 6314
intro 6315
gen 6316
mp 3590 4113 6317
gen 6318
gen 6319
gen 6320
gen 6321
gen 6322
intro 6323
s 2069
+ 6325 1
= 6326 4485
imp 6327 89
all 6328
imp 6329 89
+ 4490 2069
= 17 6331
imp 6332 89
all 6333
imp 6334 89
imp 6335 89
imp 6330 6336
imp 6337 89
imp 6338 4741
imp 6339 89
imp 6340 89
imp 251 6341
imp 6342 89
imp 6343 89
all 6344
imp 6345 89
imp 6346 89
all 6347
imp 6348 89
+ 273 263
s 6350
+ 6351 1
= 6352 5271
imp 6353 89
all 6354
imp 6355 89
+ 5276 6350
= 17 6357
imp 6358 89
all 6359
imp 6360 89
imp 6361 89
imp 6356 6362
imp 6363 89
imp 6364 5291
imp 6365 89
imp 6366 89
imp 251 6367
imp 6368 89
imp 6369 89
all 6370
imp 6371 89
imp 6372 89
all 6373
imp 6374 89
= 169 1478
imp 6376 89
all 6377
imp 6378 89
= 7 1055
imp 6380 89
all 6381
imp 6382 89
* 1 1055
+ 6384 5
= 273 6385
imp 6386 89
all 6387
imp 6388 89
imp 6389 89
imp 6383 6390
imp 6391 89
imp 6392 348
imp 6379 6393
all 6394
all 6395
imp 6396 89
imp 6364 6397
imp 6398 89
imp 6399 89
all 6400
imp 6401 89
imp 6402 89
all 6403
s 672
* 6405 5
s 6406
= 448 6407
imp 6408 89
all 6409
imp 6410 89
* 1 6407
+ 6412 112
= 17 6413
imp 6414 89
all 6415
imp 6416 89
imp 6417 89
imp 6411 6418
imp 6419 89
= 169 1894
imp 6421 89
all 6422
imp 6423 89
imp 1185 348
imp 6424 6425
all 6426
all 6427
imp 6428 89
imp 6420 6429
imp 6430 89
imp 6431 89
all 6432
imp 6433 89
imp 6434 89
all 6435
imp 6436 89
= 830 1344
imp 6438 89
all 6439
imp 6440 89
imp 6441 89
imp 1342 6442
imp 6443 89
imp 6444 348
imp 1336 6445
all 6446
all 6447
imp 6448 89
imp 1332 6449
imp 6450 89
imp 6451 89
all 6452
imp 6453 89
imp 6454 89
all 6455
imp 6456 89
all 6457
all 6458
spec 1367 5 3844
spec 6459 1 6460
spec 1365 410 6461
spec 6437 2526 6462
+ 288 273
s 6464
+ 6465 1
= 6466 6407
imp 6467 89
all 6468
imp 6469 89
+ 6412 6464
= 17 6471
imp 6472 89
all 6473
imp 6474 89
imp 6475 89
imp 6470 6476
imp 6477 89
= 7 1478
imp 6479 89
all 6480
imp 6481 89
imp 6482 5541
all 6483
imp 6484 89
imp 6478 6485
imp 6486 89
imp 6487 89
imp 251 6488
imp 6489 89
imp 6490 89
all 6491
imp 6492 89
imp 6493 89
all 6494
imp 6495 89
+ 277 288
s 6497
+ 6498 1
= 6499 2306
imp 6500 89
all 6501
imp 6502 89
+ 2311 6497
= 17 6504
imp 6505 89
all 6506
imp 6507 89
imp 6508 89
imp 6503 6509
imp 6510 89
= 7 1894
imp 6512 89
all 6513
imp 6514 89
+ 112 283
s 6516
+ 6517 1
= 6518 621
imp 6519 89
all 6520
imp 6521 89
= 373 2555
imp 6523 89
all 6524
imp 6525 89
imp 6526 511
= 4930 263
imp 6528 89
all 6529
imp 6530 89
+ 329 112
= 6532 277
= 411 4956
imp 6534 89
all 6535
imp 6536 89
+ 4961 127
= 17 6538
imp 6539 89
all 6540
imp 6541 89
imp 6542 89
imp 6537 6543
imp 6544 89
imp 6545 89
imp 4953 6546
imp 6547 89
imp 6548 89
imp 328 6549
imp 6550 89
imp 6551 89
all 6552
imp 6553 89
imp 6554 89
all 6555
imp 6556 89
imp 6557 596
imp 6558 89
imp 6559 89
imp 554 6560
imp 6561 89
imp 6562 89
imp 6533 6563
imp 6564 89
imp 6565 89
all 6566
imp 6567 89
imp 6568 89
all 6569
imp 6570 89
imp 6571 89
all 6572
imp 6573 89
imp 6574 89
all 6575
imp 6576 89
imp 6531 6577
imp 6578 89
imp 6527 6579
imp 6580 89
imp 2854 5672
all 6582
all 6583
imp 6584 2875
imp 6585 89
imp 6586 89
imp 328 6587
imp 6588 89
imp 6589 89
all 6590
imp 6591 89
imp 6592 89
all 6593
imp 6594 89
imp 6595 5704
imp 6596 89
imp 6597 89
imp 6581 6598
imp 6599 89
imp 6600 89
imp 5656 6601
imp 6602 89
imp 6603 89
imp 5592 6604
imp 6605 89
imp 6606 89
all 6607
imp 6608 89
imp 6609 89
all 6610
imp 6611 89
imp 6612 89
all 6613
imp 6614 89
imp 6615 89
all 6616
imp 6617 89
imp 6618 89
all 6619
imp 6620 89
imp 6522 6621
imp 6522 89
imp 6623 191
imp 6624 89
imp 6622 6625
imp 6626 89
imp 6627 746
imp 6628 89
imp 6629 89
imp 272 6630
imp 6631 89
imp 6632 89
all 6633
imp 6634 89
imp 6635 89
all 6636
imp 6637 89
imp 6515 6638
all 6639
imp 6640 89
imp 6511 6641
imp 6642 89
imp 6643 89
imp 251 6644
imp 6645 89
imp 6646 89
all 6647
imp 6648 89
imp 6649 89
all 6650
imp 6651 89
= 112 244
imp 6653 89
all 6654
imp 6655 89
imp 6656 89
imp 242 6657
imp 6658 89
= 112 6471
imp 6660 89
all 6661
imp 6662 89
imp 6663 89
imp 6470 6664
imp 6665 89
= 273 265
imp 6667 89
all 6668
imp 6669 89
imp 6670 89
imp 262 6671
imp 6672 89
= 273 738
imp 6674 89
all 6675
imp 6676 89
imp 6677 89
imp 736 6678
imp 6679 89
imp 6680 89
imp 5530 6681
imp 6682 89
imp 6683 89
imp 6673 6684
imp 6685 89
imp 6686 89
all 6687
imp 6688 89
imp 6689 89
all 6690
imp 6691 89
imp 6482 6692
all 6693
imp 6694 89
imp 6666 6695
imp 6696 89
imp 6697 89
imp 6659 6698
imp 6699 89
imp 6700 89
all 6701
imp 6702 89
spec 6650 5 3844
spec 6701 1 3844
* 51 112
s 6706
= 231 6707
imp 6708 89
all 6709
imp 6710 89
* 1 6707
+ 6712 0
= 127 6713
imp 6714 89
all 6715
imp 6716 89
imp 6717 89
imp 6711 6718
imp 6719 89
= 231 838
imp 6721 89
all 6722
imp 6723 89
= 231 672
imp 6725 89
all 6726
imp 6727 89
* 51 127
s 6729
= 7 6730
imp 6731 89
all 6732
imp 6733 89
* 1 6730
+ 6735 5
= 263 6736
imp 6737 89
all 6738
imp 6739 89
imp 6740 89
imp 6734 6741
imp 6742 89
* 51 17
s 6744
= 7 6745
imp 6746 89
all 6747
imp 6748 89
* 1 6745
+ 6750 5
= 112 6751
imp 6752 89
all 6753
imp 6754 89
imp 6755 89
imp 6749 6756
imp 6757 89
imp 6743 6758
imp 6728 6759
spec 6395 0 3844
spec 6760 0 6761
spec 235 273 3844
mp 6724 6762 6763
mp 6720 6764 3844
mp 251 3844 6765
mp 6364 3844 3844
= 1 288
imp 6768 89
* 256 273
s 6770
= 169 6771
imp 6772 89
all 6773
imp 6774 89
* 1 6771
+ 6776 17
= 288 6777
imp 6778 89
all 6779
imp 6780 89
imp 6781 89
imp 6775 6782
imp 6783 89
* 730 273
s 6785
= 729 6786
imp 6787 89
all 6788
imp 6789 89
* 1 6786
+ 6791 18
= 288 6792
imp 6793 89
all 6794
imp 6795 89
imp 6796 89
imp 6790 6797
imp 6798 89
imp 6799 89
imp 5141 6800
imp 6801 89
imp 6802 89
imp 6784 6803
imp 6804 89
imp 6805 89
all 6806
imp 6807 89
imp 6808 89
all 6809
= 7 830
imp 6811 89
all 6812
imp 6813 89
* 256 288
s 6815
= 169 6816
imp 6817 89
all 6818
imp 6819 89
* 1 6816
+ 6821 17
= 277 6822
imp 6823 89
all 6824
imp 6825 89
imp 6826 89
imp 6820 6827
imp 6828 89
* 730 288
s 6830
= 729 6831
imp 6832 89
all 6833
imp 6834 89
* 1 6831
+ 6836 18
= 277 6837
imp 6838 89
all 6839
imp 6840 89
imp 6841 89
imp 6835 6842
imp 6843 89
imp 6844 89
imp 5530 6845
imp 6846 89
imp 6847 89
imp 6829 6848
imp 6849 89
imp 6850 89
all 6851
imp 6852 89
imp 6853 89
all 6854
imp 6855 89
imp 6814 6856
spec 6857 1 3844
mp 4916 6858 3844
* 410 263
s 6860
= 169 6861
imp 6862 89
all 6863
imp 6864 89
* 1 6861
+ 6866 17
= 273 6867
imp 6868 89
all 6869
imp 6870 89
imp 6871 89
imp 6865 6872
imp 6873 89
+ 127 290
s 6875
+ 6876 1
= 6877 412
imp 6878 89
all 6879
imp 6880 89
= 3107 374
imp 6882 89
all 6883
imp 6884 89
= 4152 2555
imp 6885 6886
= 5319 830
imp 6888 89
all 6889
imp 6890 89
imp 6891 298
imp 6892 89
imp 6887 6893
imp 6894 89
= 5328 830
imp 6896 89
all 6897
imp 6898 89
imp 6899 309
= 3112 2789
imp 5370 4196
imp 6902 89
imp 6903 89
imp 6901 6904
imp 6905 89
imp 6906 89
all 6907
imp 6908 89
imp 6909 89
all 6910
imp 6911 89
imp 6912 89
all 6913
imp 6914 89
imp 6915 89
all 6916
imp 6917 89
imp 6885 6918
imp 6919 89
imp 6900 6920
imp 6921 89
* 1478 2858
s 6923
= 7 6924
imp 6925 89
all 6926
imp 6927 89
* 1 6924
+ 6929 5
= 329 6930
imp 6931 89
all 6932
imp 6933 89
imp 6934 89
imp 6928 6935
imp 6936 89
imp 6937 692
imp 6938 89
imp 6939 89
imp 5480 6940
imp 6941 89
imp 6942 89
imp 5450 6943
imp 6944 89
imp 6945 89
imp 6922 6946
imp 6947 89
imp 6948 89
imp 6895 6949
imp 6950 89
imp 6951 89
all 6952
imp 6953 89
imp 6954 89
all 6955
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
imp 6881 6966
imp 6881 89
imp 6968 191
imp 6969 89
imp 6967 6970
imp 6971 89
* 1434 263
s 6973
= 729 6974
imp 6975 89
all 6976
imp 6977 89
* 1 6974
+ 6979 18
= 273 6980
imp 6981 89
all 6982
imp 6983 89
imp 6984 89
imp 6978 6985
imp 6986 89
imp 6987 89
imp 6972 6988
imp 6989 89
imp 6990 89
imp 6874 6991
imp 6992 89
imp 6993 89
all 6994
imp 6995 89
imp 6996 89
all 6997
imp 6998 89
* 372 273
s 7000
= 169 7001
imp 7002 89
all 7003
imp 7004 89
* 1 7001
+ 7006 17
= 288 7007
imp 7008 89
all 7009
imp 7010 89
imp 7011 89
imp 7005 7012
imp 7013 89
+ 263 283
s 7015
+ 7016 1
= 7017 621
imp 7018 89
all 7019
imp 7020 89
= 2539 2858
imp 7022 89
all 7023
imp 7024 89
= 5178 374
imp 7025 7026
= 5584 795
imp 7028 89
all 7029
imp 7030 89
imp 7031 298
imp 7032 89
imp 7027 7033
imp 7034 89
= 5593 795
imp 7036 89
all 7037
imp 7038 89
imp 7039 309
= 4803 3344
imp 5635 5197
imp 7042 89
imp 7043 89
imp 7041 7044
imp 7045 89
imp 7046 89
all 7047
imp 7048 89
imp 7049 89
all 7050
imp 7051 89
imp 7052 89
all 7053
imp 7054 89
imp 7055 89
all 7056
imp 7057 89
imp 7025 7058
imp 7059 89
imp 7040 7060
imp 7061 89
* 1894 329
s 7063
= 7 7064
imp 7065 89
all 7066
imp 7067 89
* 1 7064
+ 7069 5
= 2789 7070
imp 7071 89
all 7072
imp 7073 89
imp 7074 89
imp 7068 7075
imp 7076 89
imp 7077 692
imp 7078 89
imp 7079 89
imp 6595 7080
imp 7081 89
imp 7082 89
imp 6581 7083
imp 7084 89
imp 7085 89
imp 7062 7086
imp 7087 89
imp 7088 89
imp 7035 7089
imp 7090 89
imp 7091 89
all 7092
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
imp 7021 7106
imp 7021 89
imp 7108 191
imp 7109 89
imp 7107 7110
imp 7111 89
* 2026 273
s 7113
= 729 7114
imp 7115 89
all 7116
imp 7117 89
* 1 7114
+ 7119 18
= 288 7120
imp 7121 89
all 7122
imp 7123 89
imp 7124 89
imp 7118 7125
imp 7126 89
imp 7127 89
imp 7112 7128
imp 7129 89
imp 7130 89
imp 7014 7131
imp 7132 89
imp 7133 89
all 7134
imp 7135 89
imp 7136 89
all 7137
imp 7138 89
= 448 6861
imp 7140 89
all 7141
imp 7142 89
+ 6866 112
= 273 7144
imp 7145 89
all 7146
imp 7147 89
imp 7148 89
imp 7143 7149
imp 7150 89
s 135
+ 7152 1
= 7153 6974
imp 7154 89
all 7155
imp 7156 89
+ 6979 135
= 273 7158
imp 7159 89
all 7160
imp 7161 89
imp 7162 89
imp 7157 7163
imp 7164 89
imp 7165 89
imp 6972 7166
imp 7167 89
imp 7168 89
imp 7151 7169
imp 7170 89
imp 7171 89
all 7172
imp 7173 89
spec 7137 5 3844
spec 7172 1 3844
= 448 1894
imp 7177 89
all 7178
imp 7179 89
= 411 527
imp 7181 89
all 7182
imp 7183 89
* 410 288
s 7185
= 7 7186
imp 7187 89
all 7188
imp 7189 89
* 1 7186
+ 7191 5
= 277 7192
imp 7193 89
all 7194
imp 7195 89
imp 7196 89
imp 7190 7197
imp 7198 89
= 7 6861
imp 7200 89
all 7201
imp 7202 89
+ 6866 5
= 273 7204
imp 7205 89
all 7206
imp 7207 89
imp 7208 89
imp 7203 7209
imp 7210 89
imp 7199 7211
imp 7184 7212
imp 1966 1384
all 7214
spec 7215 17 3844
spec 7213 5 7216
mp 7180 7217 3844
mp 6784 7218 3844
mp 272 3844 7219
mp 5141 3844 3844
+ 730 1
= 7222 1894
imp 7223 89
all 7224
imp 7225 89
= 2356 527
imp 7227 89
all 7228
imp 7229 89
* 1434 288
s 7231
= 7 7232
imp 7233 89
all 7234
imp 7235 89
* 1 7232
+ 7237 5
= 277 7238
imp 7239 89
all 7240
imp 7241 89
imp 7242 89
imp 7236 7243
imp 7244 89
= 7 6974
imp 7246 89
all 7247
imp 7248 89
+ 6979 5
= 273 7250
imp 7251 89
all 7252
imp 7253 89
imp 7254 89
imp 7249 7255
imp 7256 89
imp 7245 7257
imp 7230 7258
spec 7215 168 3844
spec 7259 8 7260
= 448 795
imp 7262 89
all 7263
imp 7264 89
= 411 5
imp 7266 89
all 7267
imp 7268 89
= 2356 6
imp 7270 89
all 7271
imp 7272 89
imp 7269 7273
spec 175 168 3844
spec 7274 830 7275
mp 7265 7276 3844
mp 7226 7261 7277
mp 6799 7278 3844
mp 745 7221 7279
intro 7280
mp 5143 7220 7281
intro 7282
mp 5146 7176 7283
intro 7284
mp 7174 7175 7285
intro 7286
intro 7287
mp 6799 3844 3844
intro 7289
intro 7290
mp 6801 3844 7291
intro 7292
dne 7293
mp 6799 7288 7294
intro 7295
intro 7221
intro 7297
mp 6801 3844 7298
intro 7299
dne 7300
mp 5141 7296 7301
intro 7302
mp 6802 3844 3844
intro 7304
intro 7305
mp 6804 3844 7306
intro 7307
dne 7308
mp 6802 7303 7309
intro 7310
mp 6784 3844 3844
intro 7312
intro 7313
mp 6804 3844 7314
intro 7315
dne 7316
mp 6784 7311 7317
intro 7318
mp 6805 7319 3844
mp 7139 3844 7320
intro 7321
gen 7322
mp 6807 3844 7323
intro 7324
dne 7325
mp 6999 3844 7326
intro 7327
gen 7328
mp 6810 6859 7329
intro 7330
dne 7331
intro 7332
= 8 277
imp 7334 89
all 7335
imp 7336 89
spec 210 1 3844
spec 209 288 7338
spec 948 1 3844
spec 947 288 7340
mp 5288 7341 3844
mp 7337 7339 7342
mp 6769 7343 3844
mp 4916 7333 7344
mp 5152 3844 7345
intro 7346
= 169 1058
imp 7348 89
all 7349
imp 7350 89
* 1 1058
+ 7352 17
= 273 7353
imp 7354 89
all 7355
imp 7356 89
imp 7357 89
imp 7351 7358
imp 7359 89
* 730 263
s 7361
= 729 7362
imp 7363 89
all 7364
imp 7365 89
* 1 7362
+ 7367 18
= 273 7368
imp 7369 89
all 7370
imp 7371 89
imp 7372 89
imp 7366 7373
imp 7374 89
imp 7375 89
imp 5530 7376
imp 7377 89
imp 7378 89
imp 7360 7379
imp 7380 89
imp 7381 89
all 7382
imp 7383 89
imp 7384 89
all 7385
imp 7386 89
= 1 5
refl 1
law 7389
subst 7388 1 288 3844 7390
+ 672 1
* 1478 112
s 7393
= 7392 7394
imp 7395 89
all 7396
imp 7397 89
* 1 7394
+ 7399 277
= 127 7400
imp 7401 89
all 7402
imp 7403 89
imp 7404 89
imp 7398 7405
imp 7406 89
+ 830 795
s 7408
+ 7409 1
= 7410 290
imp 7411 89
all 7412
imp 7413 89
= 2844 562
imp 7415 89
all 7416
imp 7417 89
+ 283 127
= 7419 313
imp 7418 7420
= 4516 412
imp 7422 89
all 7423
imp 7424 89
imp 7425 298
imp 7426 89
imp 7421 7427
imp 7428 89
= 4525 412
imp 7430 89
all 7431
imp 7432 89
imp 7433 309
= 2849 2858
imp 2886 482
imp 7436 89
imp 7437 89
imp 4567 7438
imp 7439 89
imp 7440 89
imp 7435 7441
imp 7442 89
imp 7443 89
all 7444
imp 7445 89
imp 7446 89
all 7447
imp 7448 89
imp 7449 89
all 7450
imp 7451 89
imp 7452 89
all 7453
imp 7454 89
imp 7418 7455
imp 7456 89
imp 7434 7457
imp 7458 89
* 413 2555
s 7460
= 7 7461
imp 7462 89
all 7463
imp 7464 89
* 1 7461
+ 7466 5
= 374 7467
imp 7468 89
all 7469
imp 7470 89
imp 7471 89
imp 7465 7472
imp 7473 89
imp 7474 692
imp 7475 89
imp 7476 89
imp 4677 7477
imp 7478 89
imp 7479 89
imp 4647 7480
imp 7481 89
imp 7482 89
imp 7459 7483
imp 7484 89
imp 7485 89
imp 7429 7486
imp 7487 89
imp 7488 89
all 7489
imp 7490 89
imp 7491 89
all 7492
imp 7493 89
imp 7494 89
all 7495
imp 7496 89
imp 7497 89
all 7498
imp 7499 89
imp 7500 89
all 7501
imp 7502 89
imp 7414 7503
imp 7414 89
imp 7505 191
imp 7506 89
imp 7504 7507
imp 7508 89
+ 277 5
s 7510
+ 7511 1
* 2304 112
s 7513
= 7512 7514
imp 7515 89
all 7516
imp 7517 89
* 1 7514
+ 7519 7510
= 127 7520
imp 7521 89
all 7522
imp 7523 89
imp 7524 89
imp 7518 7525
imp 7526 89
imp 7527 89
imp 7509 7528
imp 7529 89
imp 7530 89
imp 7407 7531
imp 7532 89
imp 7533 89
all 7534
imp 7535 89
* 1894 127
s 7537
= 169 7538
imp 7539 89
all 7540
imp 7541 89
* 1 7538
+ 7543 17
= 263 7544
imp 7545 89
all 7546
imp 7547 89
imp 7548 89
imp 7542 7549
imp 7550 89
+ 795 311
s 7552
+ 7553 1
= 7554 283
imp 7555 89
all 7556
imp 7557 89
= 3328 2555
imp 7559 89
all 7560
imp 7561 89
+ 412 127
= 7563 562
imp 7562 7564
= 4930 621
imp 7566 89
all 7567
imp 7568 89
imp 7569 298
imp 7570 89
imp 7565 7571
imp 7572 89
= 4939 621
imp 7574 89
all 7575
imp 7576 89
imp 7577 309
= 4598 329
imp 4623 482
imp 7580 89
imp 7581 89
imp 4981 7582
imp 7583 89
imp 7584 89
imp 7579 7585
imp 7586 89
imp 7587 89
all 7588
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
imp 7562 7599
imp 7600 89
imp 7578 7601
imp 7602 89
* 3121 374
s 7604
= 7 7605
imp 7606 89
all 7607
imp 7608 89
* 1 7605
+ 7610 5
= 2858 7611
imp 7612 89
all 7613
imp 7614 89
imp 7615 89
imp 7609 7616
imp 7617 89
imp 7618 692
imp 7619 89
imp 7620 89
imp 5091 7621
imp 7622 89
imp 7623 89
imp 5061 7624
imp 7625 89
imp 7626 89
imp 7603 7627
imp 7628 89
imp 7629 89
imp 7573 7630
imp 7631 89
imp 7632 89
all 7633
imp 7634 89
imp 7635 89
all 7636
imp 7637 89
imp 7638 89
all 7639
imp 7640 89
imp 7641 89
all 7642
imp 7643 89
imp 7644 89
all 7645
imp 7646 89
imp 7558 7647
imp 7558 89
imp 7649 191
imp 7650 89
imp 7648 7651
imp 7652 89
* 1970 127
s 7654
= 729 7655
imp 7656 89
all 7657
imp 7658 89
* 1 7655
+ 7660 18
= 263 7661
imp 7662 89
all 7663
imp 7664 89
imp 7665 89
imp 7659 7666
imp 7667 89
imp 7668 89
imp 7653 7669
imp 7670 89
imp 7671 89
imp 7551 7672
imp 7673 89
imp 7674 89
all 7675
imp 7676 89
imp 7677 89
spec 7678 273 3844
* 672 17
s 7680
= 1532 7681
imp 7682 89
all 7683
imp 7684 89
* 1 7681
+ 7686 288
= 112 7687
imp 7688 89
all 7689
imp 7690 89
imp 7691 89
imp 7685 7692
imp 7693 89
+ 277 830
s 7695
+ 7696 1
= 7697 311
imp 7698 89
all 7699
imp 7700 89
= 293 313
imp 7702 89
all 7703
imp 7704 89
+ 290 127
= 7706 621
imp 7705 7707
= 2765 283
imp 7709 89
all 7710
imp 7711 89
imp 7712 298
imp 7713 89
imp 7708 7714
imp 7715 89
= 2774 283
imp 7717 89
all 7718
imp 7719 89
imp 7720 309
= 3410 374
imp 3435 482
imp 7723 89
imp 7724 89
imp 2817 7725
imp 7726 89
imp 7727 89
imp 7722 7728
imp 7729 89
imp 7730 89
all 7731
imp 7732 89
imp 7733 89
all 7734
imp 7735 89
imp 7736 89
all 7737
imp 7738 89
imp 7739 89
all 7740
imp 7741 89
imp 7705 7742
imp 7743 89
imp 7721 7744
imp 7745 89
* 303 562
s 7747
= 7 7748
imp 7749 89
all 7750
imp 7751 89
* 1 7748
+ 7753 5
= 2555 7754
imp 7755 89
all 7756
imp 7757 89
imp 7758 89
imp 7752 7759
imp 7760 89
= 795 690
imp 7762 89
imp 7761 7763
imp 7764 89
imp 7765 89
imp 2953 7766
imp 7767 89
imp 7768 89
imp 2910 7769
imp 7770 89
imp 7771 89
imp 7746 7772
imp 7773 89
imp 7774 89
imp 7716 7775
imp 7776 89
imp 7777 89
all 7778
imp 7779 89
imp 7780 89
all 7781
imp 7782 89
imp 7783 89
all 7784
imp 7785 89
imp 7786 89
all 7787
imp 7788 89
imp 7789 89
all 7790
imp 7791 89
imp 7701 7792
imp 7701 89
= 263 0
imp 7794 7795
imp 7796 89
imp 7793 7797
imp 7798 89
* 6405 17
s 7800
= 6466 7801
imp 7802 89
all 7803
imp 7804 89
* 1 7801
+ 7806 6464
= 112 7807
imp 7808 89
all 7809
imp 7810 89
imp 7811 89
imp 7805 7812
imp 7813 89
imp 7814 89
imp 7799 7815
imp 7816 89
imp 7817 89
imp 7694 7818
imp 7819 89
spec 7534 263 3844
* 672 127
s 7822
= 1532 7823
imp 7824 89
all 7825
imp 7826 89
* 1 7823
+ 7828 288
= 263 7829
imp 7830 89
all 7831
imp 7832 89
imp 7833 89
imp 7827 7834
imp 7835 89
= 7392 672
imp 7837 89
all 7838
imp 7839 89
+ 1478 1
= 7841 1478
imp 7842 89
all 7843
imp 7844 89
* 1478 263
s 7846
= 7 7847
imp 7848 89
all 7849
imp 7850 89
* 1 7847
+ 7852 5
= 273 7853
imp 7854 89
all 7855
imp 7856 89
imp 7857 89
imp 7851 7858
imp 7859 89
= 7 7394
imp 7861 89
all 7862
imp 7863 89
+ 7399 5
= 127 7865
imp 7866 89
all 7867
imp 7868 89
imp 7869 89
imp 7864 7870
imp 7871 89
imp 7860 7872
imp 7845 7873
imp 1185 1398
imp 6424 7875
all 7876
spec 7877 288 3844
spec 7874 273 7878
spec 92 838 3844
mp 7840 7879 7880
mp 7836 7881 3844
mp 7694 3844 7882
mp 7799 3844 3844
mp 7814 7884 3844
intro 7885
mp 7817 7883 7886
intro 7887
mp 7820 7821 7888
intro 7889
mp 7536 7679 7890
intro 7891
subst 7387 288 1 7391 7892
mp 5152 3844 7893
intro 7894
mp 6769 7347 7895
intro 7896
dne 7897
intro 7898
gen 7899
mp 5290 6767 7900
intro 7901
mp 6366 6766 7902
intro 7903
mp 6369 6705 7904
intro 7905
mp 6703 6704 7906
intro 7907
intro 7908
mp 6396 3844 3844
intro 7910
intro 7911
mp 6398 3844 7912
intro 7913
dne 7914
mp 6396 7909 7915
intro 7916
intro 6767
intro 7918
mp 6398 3844 7919
intro 7920
dne 7921
mp 6364 7917 7922
intro 7923
mp 6399 7924 3844
mp 6652 3844 7925
intro 7926
gen 7927
mp 6401 3844 7928
intro 7929
dne 7930
mp 6496 3844 7931
intro 7932
gen 7933
mp 6404 6463 7934
intro 7935
dne 7936
intro 7937
mp 3016 3844 3844
intro 7939
intro 7940
mp 3018 3844 7941
intro 7942
dne 7943
mp 3016 7938 7944
intro 7945
mp 1843 3844 3844
intro 7947
intro 7948
mp 3018 3844 7949
intro 7950
dne 7951
mp 1843 7946 7952
intro 7953
mp 3019 3844 3844
intro 7955
intro 7956
mp 3021 3844 7957
intro 7958
dne 7959
mp 3019 7954 7960
intro 7961
mp 251 3844 3844
intro 7963
intro 7964
mp 3021 3844 7965
intro 7966
dne 7967
mp 251 7962 7968
intro 7969
mp 3022 7970 3844
mp 6375 3844 7971
intro 7972
gen 7973
mp 3024 3844 7974
intro 7975
dne 7976
mp 6349 3844 7977
intro 7978
gen 7979
mp 3027 3844 7980
intro 7981
dne 7982
intro 7983
intro 7984
gen 7985
gen 7986
gen 7987
gen 7988
gen 7989
gen 7990
gen 7991
gen 7992
mp 3310 6324 7993
intro 7994
= 729 127
imp 7996 89
all 7997
imp 7998 89
imp 7999 89
= 2617 830
imp 8001 89
all 8002
imp 8003 89
+ 273 127
= 8005 277
imp 8004 8006
= 3107 288
imp 8008 89
all 8009
imp 8010 89
imp 8011 298
imp 8012 89
imp 8007 8013
imp 8014 89
= 7841 288
imp 8016 89
all 8017
imp 8018 89
imp 8019 309
= 2622 290
= 373 3123
imp 8022 89
all 8023
imp 8024 89
+ 3128 263
= 17 8026
imp 8027 89
all 8028
imp 8029 89
imp 8030 89
imp 8025 8031
imp 8032 89
imp 8033 89
imp 3120 8034
imp 8035 89
imp 8036 89
imp 328 8037
imp 8038 89
imp 8039 89
all 8040
imp 8041 89
imp 8042 89
all 8043
imp 8044 89
imp 2634 482
imp 8046 89
imp 8047 89
imp 8045 8048
imp 8049 89
imp 8050 89
imp 8021 8051
imp 8052 89
imp 8053 89
all 8054
imp 8055 89
imp 8056 89
all 8057
imp 8058 89
imp 8059 89
all 8060
imp 8061 89
imp 8062 89
all 8063
imp 8064 89
imp 8004 8065
imp 8066 89
imp 8020 8067
imp 8068 89
= 373 273
imp 8070 89
all 8071
imp 8072 89
imp 8073 511
= 1538 263
imp 8075 89
all 8076
imp 8077 89
= 1543 277
imp 1606 596
imp 8080 89
imp 8081 89
imp 554 8082
imp 8083 89
imp 8084 89
imp 8079 8085
imp 8086 89
imp 8087 89
all 8088
imp 8089 89
imp 8090 89
all 8091
imp 8092 89
imp 8093 89
all 8094
imp 8095 89
imp 8096 89
all 8097
imp 8098 89
imp 8078 8099
imp 8100 89
imp 8074 8101
imp 8102 89
* 5 290
s 8104
+ 8105 1
= 8106 354
imp 8107 89
all 8108
imp 8109 89
+ 359 8104
= 127 8111
imp 8112 89
all 8113
imp 8114 89
imp 8115 89
imp 8110 8116
imp 8117 89
imp 348 8118
imp 799 8119
all 8120
all 8121
imp 8122 1518
imp 8123 89
imp 8124 89
imp 328 8125
imp 8126 89
imp 8127 89
all 8128
imp 8129 89
imp 8130 89
all 8131
imp 8132 89
* 838 795
s 8134
= 7 8135
imp 8136 89
all 8137
imp 8138 89
* 1 8135
+ 8140 5
= 311 8141
imp 8142 89
all 8143
imp 8144 89
imp 8145 89
imp 8139 8146
imp 8147 89
= 0 690
imp 8149 89
imp 8148 8150
imp 8151 89
imp 8152 89
imp 8133 8153
imp 8154 89
imp 8155 89
imp 8103 8156
imp 8157 89
imp 8158 89
imp 8069 8159
imp 8160 89
imp 8161 89
imp 8015 8162
imp 8163 89
imp 8164 89
all 8165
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
imp 7999 8179
imp 8000 791
imp 8181 89
imp 8180 8182
imp 8183 89
spec 2739 0 3844
mp 7999 3844 3844
intro 8186
dne 8187
intro 8188
mp 8180 3844 8189
refl 0
law 8191
intro 8192
mp 8181 8190 8193
intro 8194
mp 8184 8185 8195
intro 8196
mp 2741 3844 8197
intro 8198
= 113 263
imp 8200 89
all 8201
imp 8202 89
= 25 127
imp 8203 8204
+ 263 1
= 8206 112
imp 8207 89
all 8208
imp 8209 89
imp 8210 191
imp 8211 89
imp 8205 8212
imp 8213 89
imp 8214 89
all 8215
= 25 273
imp 8217 89
all 8218
imp 8219 89
= 8 263
imp 8220 8221
= 1538 17
imp 8223 89
all 8224
imp 8225 89
imp 8226 191
imp 8227 89
imp 8222 8228
imp 8229 89
imp 8230 89
all 8231
imp 8232 89
spec 789 112 3844
spec 8233 5 8234
= 3267 273
imp 8236 89
all 8237
imp 8238 89
= 3107 311
imp 8240 89
all 8241
imp 8242 89
= 4152 795
imp 8243 8244
= 513 830
imp 8246 89
all 8247
imp 8248 89
imp 8249 298
imp 8250 89
imp 8245 8251
imp 8252 89
= 3050 830
imp 8254 89
all 8255
imp 8256 89
imp 8257 309
= 3112 412
imp 3080 4196
imp 8260 89
imp 8261 89
imp 8259 8262
imp 8263 89
imp 8264 89
all 8265
imp 8266 89
imp 8267 89
all 8268
imp 8269 89
imp 8270 89
all 8271
imp 8272 89
imp 8273 89
all 8274
imp 8275 89
imp 8243 8276
imp 8277 89
imp 8258 8278
imp 8279 89
= 373 277
imp 8281 89
all 8282
imp 8283 89
imp 8284 511
= 282 263
imp 8286 89
all 8287
imp 8288 89
= 312 277
imp 440 596
imp 8291 89
imp 8292 89
imp 554 8293
imp 8294 89
imp 8295 89
imp 8290 8296
imp 8297 89
imp 8298 89
all 8299
imp 8300 89
imp 8301 89
all 8302
imp 8303 89
imp 8304 89
all 8305
imp 8306 89
imp 8307 89
all 8308
imp 8309 89
imp 8289 8310
imp 8311 89
imp 8285 8312
imp 8313 89
imp 1890 3188
all 8315
all 8316
imp 8317 1910
imp 8318 89
imp 8319 89
imp 328 8320
imp 8321 89
imp 8322 89
all 8323
imp 8324 89
imp 8325 89
all 8326
imp 8327 89
* 1478 290
s 8329
= 7 8330
imp 8331 89
all 8332
imp 8333 89
* 1 8330
+ 8335 5
= 283 8336
imp 8337 89
all 8338
imp 8339 89
imp 8340 89
imp 8334 8341
imp 8342 89
imp 8343 692
imp 8344 89
imp 8345 89
imp 8328 8346
imp 8347 89
imp 8348 89
imp 8314 8349
imp 8350 89
imp 8351 89
imp 8280 8352
imp 8353 89
imp 8354 89
imp 8253 8355
imp 8356 89
imp 8357 89
all 8358
imp 8359 89
imp 8360 89
all 8361
imp 8362 89
imp 8363 89
all 8364
imp 8365 89
imp 8366 89
all 8367
imp 8368 89
imp 8369 89
all 8370
imp 8371 89
imp 8239 8372
imp 8239 89
imp 8374 191
imp 8375 89
imp 8373 8376
imp 8377 89
imp 8378 89
all 8379
imp 8380 89
+ 449 1
= 8382 127
imp 8383 89
all 8384
imp 8385 89
imp 8386 191
= 128 273
imp 8388 89
all 8389
imp 8390 89
= 1885 830
= 373 1581
imp 8393 89
all 8394
imp 8395 89
+ 1586 263
= 17 8397
imp 8398 89
all 8399
imp 8400 89
imp 8401 89
imp 8396 8402
imp 8403 89
imp 8404 89
imp 1578 8405
imp 8406 89
imp 8407 89
imp 328 8408
imp 8409 89
imp 8410 89
all 8411
imp 8412 89
imp 8413 89
all 8414
imp 8415 89
imp 1921 2001
imp 8417 89
imp 8418 89
imp 8416 8419
imp 8420 89
imp 8421 89
imp 8392 8422
imp 8423 89
imp 8424 89
all 8425
imp 8426 89
imp 8427 89
all 8428
imp 8429 89
imp 8430 89
all 8431
imp 8432 89
imp 8433 89
all 8434
imp 8435 89
imp 8391 8436
imp 8437 89
imp 8387 8438
imp 8439 89
imp 8440 89
all 8441
= 1532 17
imp 8443 89
all 8444
imp 8445 89
imp 8446 191
= 25 288
imp 8448 89
all 8449
imp 8450 89
= 1469 795
imp 1571 2118
imp 8453 89
imp 8454 89
imp 8452 8455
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
imp 8466 89
all 8467
imp 8468 89
imp 8451 8469
imp 8470 89
imp 8447 8471
imp 8472 89
imp 8473 89
all 8474
imp 8475 89
spec 2424 127 3844
spec 8476 17 8477
= 6326 288
imp 8479 89
all 8480
imp 8481 89
= 2539 290
imp 8483 89
all 8484
imp 8485 89
= 5178 311
imp 8486 8487
= 3669 795
imp 8489 89
all 8490
imp 8491 89
imp 8492 298
imp 8493 89
imp 8488 8494
imp 8495 89
= 4163 795
imp 8497 89
all 8498
imp 8499 89
imp 8500 309
= 4803 621
imp 4193 5197
imp 8503 89
imp 8504 89
imp 8502 8505
imp 8506 89
imp 8507 89
all 8508
imp 8509 89
imp 8510 89
all 8511
imp 8512 89
imp 8513 89
all 8514
imp 8515 89
imp 8516 89
all 8517
imp 8518 89
imp 8486 8519
imp 8520 89
imp 8501 8521
imp 8522 89
imp 523 4233
all 8524
all 8525
imp 8526 3204
imp 8527 89
imp 8528 89
imp 328 8529
imp 8530 89
imp 8531 89
all 8532
imp 8533 89
imp 8534 89
all 8535
imp 8536 89
* 1894 283
s 8538
= 7 8539
imp 8540 89
all 8541
imp 8542 89
* 1 8539
+ 8544 5
= 412 8545
imp 8546 89
all 8547
imp 8548 89
imp 8549 89
imp 8543 8550
imp 8551 89
imp 8552 692
imp 8553 89
imp 8554 89
imp 8537 8555
imp 8556 89
imp 8557 89
imp 3172 8558
imp 8559 89
imp 8560 89
imp 8523 8561
imp 8562 89
imp 8563 89
imp 8496 8564
imp 8565 89
imp 8566 89
all 8567
imp 8568 89
imp 8569 89
all 8570
imp 8571 89
imp 8572 89
all 8573
imp 8574 89
imp 8575 89
all 8576
imp 8577 89
imp 8578 89
all 8579
imp 8580 89
imp 8482 8581
imp 8482 89
imp 8583 191
imp 8584 89
imp 8582 8585
imp 8586 89
imp 8587 89
all 8588
imp 8589 89
imp 2294 191
= 1885 273
imp 1505 8419
imp 8593 89
imp 8594 89
imp 8592 8595
imp 8596 89
imp 8597 89
all 8598
imp 8599 89
imp 8600 89
all 8601
imp 8602 89
imp 8603 89
all 8604
imp 8605 89
imp 8606 89
all 8607
imp 8608 89
imp 132 8609
imp 8610 89
imp 8591 8611
imp 8612 89
imp 8613 89
all 8614
= 411 17
imp 8616 89
all 8617
imp 8618 89
imp 8619 191
imp 8204 89
all 8621
imp 8622 89
= 1469 288
imp 2179 2118
imp 8625 89
imp 8626 89
imp 8624 8627
imp 8628 89
imp 8629 89
all 8630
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
imp 8623 8641
imp 8642 89
imp 8620 8643
imp 8644 89
imp 8645 89
all 8646
imp 8647 89
spec 2424 5 3844
spec 8648 17 8649
= 6352 277
imp 8651 89
all 8652
imp 8653 89
= 513 283
imp 8655 89
all 8656
imp 8657 89
+ 795 127
= 8659 290
imp 8658 8660
= 293 311
imp 8662 89
all 8663
imp 8664 89
imp 8665 298
imp 8666 89
imp 8661 8667
imp 8668 89
= 304 311
imp 8670 89
all 8671
imp 8672 89
imp 8673 309
= 518 313
imp 590 482
imp 8676 89
imp 8677 89
imp 402 8678
imp 8679 89
imp 8680 89
imp 8675 8681
imp 8682 89
imp 8683 89
all 8684
imp 8685 89
imp 8686 89
all 8687
imp 8688 89
imp 8689 89
all 8690
imp 8691 89
imp 8692 89
all 8693
imp 8694 89
imp 8658 8695
imp 8696 89
imp 8674 8697
imp 8698 89
imp 1575 641
all 8700
all 8701
imp 8702 1595
imp 8703 89
imp 8704 89
imp 328 8705
imp 8706 89
imp 8707 89
all 8708
imp 8709 89
imp 8710 89
all 8711
imp 8712 89
* 527 412
s 8714
= 7 8715
imp 8716 89
all 8717
imp 8718 89
* 1 8715
+ 8720 5
= 621 8721
imp 8722 89
all 8723
imp 8724 89
imp 8725 89
imp 8719 8726
imp 8727 89
imp 8728 692
imp 8729 89
imp 8730 89
imp 8713 8731
imp 8732 89
imp 8733 89
imp 4839 8734
imp 8735 89
imp 8736 89
imp 8699 8737
imp 8738 89
imp 8739 89
imp 8669 8740
imp 8741 89
imp 8742 89
all 8743
imp 8744 89
imp 8745 89
all 8746
imp 8747 89
imp 8748 89
all 8749
imp 8750 89
imp 8751 89
all 8752
imp 8753 89
imp 8754 89
all 8755
imp 8756 89
imp 8654 8757
imp 8654 89
imp 8759 191
imp 8760 89
imp 8758 8761
imp 8762 89
imp 8763 89
all 8764
imp 8765 89
* 5 311
s 8767
+ 8768 1
= 8769 354
imp 8770 89
all 8771
imp 8772 89
+ 359 8767
= 127 8774
imp 8775 89
all 8776
imp 8777 89
imp 8778 89
imp 8773 8779
imp 8780 89
imp 348 8781
imp 834 8782
all 8783
all 8784
= 448 840
imp 8786 89
all 8787
imp 8788 89
+ 845 112
= 17 8790
imp 8791 89
all 8792
imp 8793 89
imp 8794 89
imp 8789 8795
imp 8796 89
imp 8797 89
imp 8785 8798
imp 8799 89
imp 8800 89
imp 328 8801
imp 8802 89
imp 8803 89
all 8804
imp 8805 89
imp 8806 89
all 8807
imp 8808 89
imp 8809 89
all 8810
imp 1336 8119
all 8812
all 8813
imp 8814 1412
imp 8815 89
imp 8816 89
imp 328 8817
imp 8818 89
imp 8819 89
all 8820
imp 8821 89
imp 8822 89
all 8823
imp 8824 89
imp 8825 89
all 8826
imp 8827 89
spec 2524 263 3844
spec 8828 112 8829
= 6466 830
imp 8831 89
all 8832
imp 8833 89
= 3669 412
imp 8835 89
all 8836
imp 8837 89
+ 311 127
= 8839 283
imp 8838 8840
= 2844 290
imp 8842 89
all 8843
imp 8844 89
imp 8845 298
imp 8846 89
imp 8841 8847
imp 8848 89
= 3612 290
imp 8850 89
all 8851
imp 8852 89
imp 8853 309
= 3674 562
imp 3710 482
imp 8856 89
imp 8857 89
imp 3642 8858
imp 8859 89
imp 8860 89
imp 8855 8861
imp 8862 89
imp 8863 89
all 8864
imp 8865 89
imp 8866 89
all 8867
imp 8868 89
imp 8869 89
all 8870
imp 8871 89
imp 8872 89
all 8873
imp 8874 89
imp 8838 8875
imp 8876 89
imp 8854 8877
imp 8878 89
* 1579 621
s 8880
= 7 8881
imp 8882 89
all 8883
imp 8884 89
* 1 8881
+ 8886 5
= 313 8887
imp 8888 89
all 8889
imp 8890 89
imp 8891 89
imp 8885 8892
imp 8893 89
imp 8894 692
imp 8895 89
imp 8896 89
imp 3863 8897
imp 8898 89
imp 8899 89
imp 620 8900
imp 8901 89
imp 8902 89
imp 8879 8903
imp 8904 89
imp 8905 89
imp 8849 8906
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
imp 8920 89
all 8921
imp 8922 89
imp 8834 8923
imp 8834 89
imp 8925 191
imp 8926 89
imp 8924 8927
imp 8928 89
imp 8929 89
all 8930
imp 8931 89
imp 8148 89
all 8933
* 168 311
s 8935
= 7 8936
imp 8937 89
all 8938
imp 8939 89
* 1 8936
+ 8941 5
= 290 8942
imp 8943 89
all 8944
imp 8945 89
imp 8946 89
imp 8940 8947
imp 8948 89
imp 8949 89
all 8950
imp 8951 89
= 283 341
imp 8953 89
all 8954
imp 8955 89
imp 8956 89
imp 339 8957
imp 8958 89
imp 8959 89
all 8960
imp 8961 89
all 8962
spec 1015 830 3844
spec 8963 277 8964
spec 8952 263 8965
= 6499 795
imp 8967 89
all 8968
imp 8969 89
= 293 621
imp 8971 89
all 8972
imp 8973 89
= 7706 412
imp 8974 8975
= 3328 283
imp 8977 89
all 8978
imp 8979 89
imp 8980 298
imp 8981 89
imp 8976 8982
imp 8983 89
= 3337 283
imp 8985 89
all 8986
imp 8987 89
imp 8988 309
= 3410 2555
imp 3379 7725
imp 8991 89
imp 8992 89
imp 8990 8993
imp 8994 89
imp 8995 89
all 8996
imp 8997 89
imp 8998 89
all 8999
imp 9000 89
imp 9001 89
all 9002
imp 9003 89
imp 9004 89
all 9005
imp 9006 89
imp 8974 9007
imp 9008 89
imp 8989 9009
imp 9010 89
imp 406 3475
all 9012
all 9013
imp 9014 429
imp 9015 89
imp 9016 89
imp 328 9017
imp 9018 89
imp 9019 89
all 9020
imp 9021 89
imp 9022 89
all 9023
imp 9024 89
* 303 313
s 9026
= 7 9027
imp 9028 89
all 9029
imp 9030 89
* 1 9027
+ 9032 5
= 562 9033
imp 9034 89
all 9035
imp 9036 89
imp 9037 89
imp 9031 9038
imp 9039 89
imp 9040 692
imp 9041 89
imp 9042 89
imp 9025 9043
imp 9044 89
imp 9045 89
imp 3734 9046
imp 9047 89
imp 9048 89
imp 9011 9049
imp 9050 89
imp 9051 89
imp 8984 9052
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
imp 9063 89
all 9064
imp 9065 89
imp 9066 89
all 9067
imp 9068 89
imp 8970 9069
imp 8970 89
imp 9071 191
imp 9072 89
imp 9070 9073
imp 9074 89
imp 9075 89
all 9076
imp 9077 89
* 277 288
* 9079 273
* 9080 263
= 9081 690
imp 9082 89
imp 8894 9083
imp 9084 89
imp 9085 89
imp 3863 9086
imp 9087 89
imp 9088 89
imp 620 9089
imp 9090 89
imp 9091 89
imp 8879 9092
imp 9093 89
imp 9094 89
imp 8849 9095
imp 9096 89
imp 9097 89
all 9098
imp 9099 89
imp 9100 89
all 9101
imp 9102 89
imp 9103 89
all 9104
imp 9105 89
imp 9106 89
all 9107
imp 9108 89
imp 9109 89
all 9110
imp 9111 89
imp 8834 9112
= 690 0
imp 8925 9114
imp 9115 89
imp 9113 9116
imp 9117 89
spec 9076 690 3844
+ 795 277
= 9120 290
imp 8658 9121
= 277 0
imp 8665 9123
imp 9124 89
imp 9122 9125
imp 9126 89
= 7841 795
imp 9128 89
all 9129
imp 9130 89
imp 9131 511
= 2539 830
imp 9133 89
all 9134
imp 9135 89
= 4803 290
imp 8045 4818
imp 9138 89
imp 9139 89
imp 9137 9140
imp 9141 89
imp 9142 89
all 9143
imp 9144 89
imp 9145 89
all 9146
imp 9147 89
imp 9148 89
all 9149
imp 9150 89
imp 9151 89
all 9152
imp 9153 89
imp 9136 9154
imp 9155 89
imp 9132 9156
imp 9157 89
* 288 273
* 9159 263
* 9160 127
= 9161 690
imp 9162 89
imp 8728 9163
imp 9164 89
imp 9165 89
imp 8713 9166
imp 9167 89
imp 9168 89
imp 9158 9169
imp 9170 89
imp 9171 89
imp 8699 9172
imp 9173 89
imp 9174 89
imp 9127 9175
imp 9176 89
imp 9177 89
all 9178
imp 9179 89
imp 9180 89
all 9181
imp 9182 89
imp 9183 89
all 9184
imp 9185 89
imp 9186 89
all 9187
imp 9188 89
spec 9110 127 3844
+ 830 288
= 9191 311
imp 8486 9192
= 288 0
imp 8492 9194
imp 9195 89
imp 9193 9196
imp 9197 89
= 273 0
imp 8500 9199
* 59 795
= 9201 17
imp 9202 89
imp 476 9203
imp 9204 89
imp 9205 89
imp 4815 9206
imp 9207 89
imp 9208 89
imp 4193 9209
imp 9210 89
imp 9211 89
imp 8502 9212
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
imp 9223 89
all 9224
imp 9225 89
imp 8486 9226
imp 9227 89
imp 9200 9228
imp 9229 89
= 7392 830
imp 9231 89
all 9232
imp 9233 89
imp 9234 511
= 3107 277
imp 9236 89
all 9237
imp 9238 89
= 3112 311
= 373 415
imp 9241 89
all 9242
imp 9243 89
+ 420 263
= 17 9245
imp 9246 89
all 9247
imp 9248 89
imp 9249 89
imp 9244 9250
imp 9251 89
imp 9252 89
imp 409 9253
imp 9254 89
imp 9255 89
imp 328 9256
imp 9257 89
imp 9258 89
all 9259
imp 9260 89
imp 9261 89
all 9262
imp 9263 89
imp 9264 3151
imp 9265 89
imp 9266 89
imp 9240 9267
imp 9268 89
imp 9269 89
all 9270
imp 9271 89
imp 9272 89
all 9273
imp 9274 89
imp 9275 89
all 9276
imp 9277 89
imp 9278 89
all 9279
imp 9280 89
imp 9239 9281
imp 9282 89
imp 9235 9283
imp 9284 89
* 273 263
* 9286 127
* 9287 112
* 273 17
* 9289 5
* 9290 1
= 9288 9291
imp 9292 89
imp 8552 9293
imp 9294 89
imp 9295 89
imp 8537 9296
imp 9297 89
imp 9298 89
imp 9285 9299
imp 9300 89
imp 9301 89
imp 9230 9302
imp 9303 89
imp 9304 89
imp 9198 9305
imp 9306 89
imp 9307 89
all 9308
imp 9309 89
imp 9310 89
all 9311
imp 9312 89
imp 9313 89
all 9314
imp 9315 89
spec 9187 112 3844
+ 277 273
= 9318 795
imp 8243 9319
imp 8249 9199
imp 9321 89
imp 9320 9322
imp 9323 89
imp 8257 7795
* 59 830
= 9326 17
imp 9327 89
imp 476 9328
imp 9329 89
imp 9330 89
imp 3148 9331
imp 9332 89
imp 9333 89
imp 3080 9334
imp 9335 89
imp 9336 89
imp 8259 9337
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
imp 8243 9351
imp 9352 89
imp 9325 9353
imp 9354 89
= 1532 277
imp 9356 89
all 9357
imp 9358 89
imp 9359 298
= 282 288
imp 9361 89
all 9362
imp 9363 89
= 312 795
imp 440 1612
imp 9366 89
imp 9367 89
imp 1571 9368
imp 9369 89
imp 9370 89
imp 9365 9371
imp 9372 89
imp 9373 89
all 9374
imp 9375 89
imp 9376 89
all 9377
imp 9378 89
imp 9379 89
all 9380
imp 9381 89
imp 9382 89
all 9383
imp 9384 89
imp 9364 9385
imp 9386 89
imp 9360 9387
imp 9388 89
* 263 127
* 9390 112
* 9391 17
* 9390 5
* 9393 1
= 9392 9394
imp 9395 89
imp 8343 9396
imp 9397 89
imp 9398 89
imp 8328 9399
imp 9400 89
imp 9401 89
imp 9389 9402
imp 9403 89
imp 9404 89
imp 9355 9405
imp 9406 89
imp 9407 89
imp 9324 9408
imp 9409 89
imp 9410 89
all 9411
imp 9412 89
imp 9413 89
all 9414
imp 9415 89
spec 9314 17 3844
+ 288 263
= 9418 830
imp 2536 9419
imp 2543 7795
imp 9421 89
imp 9420 9422
imp 9423 89
imp 2552 298
imp 2590 9368
imp 9426 89
imp 9427 89
imp 2554 9428
imp 9429 89
imp 9430 89
all 9431
imp 9432 89
imp 9433 89
all 9434
imp 9435 89
imp 9436 89
all 9437
imp 9438 89
imp 9439 89
all 9440
imp 9441 89
imp 2536 9442
imp 9443 89
imp 9425 9444
imp 9445 89
= 8382 288
imp 9447 89
all 9448
imp 9449 89
imp 9450 309
= 2617 273
imp 9452 89
all 9453
imp 9454 89
= 2622 830
imp 8416 8048
imp 9457 89
imp 9458 89
imp 9456 9459
imp 9460 89
imp 9461 89
all 9462
imp 9463 89
imp 9464 89
all 9465
imp 9466 89
imp 9467 89
all 9468
imp 9469 89
imp 9470 89
all 9471
imp 9472 89
imp 9455 9473
imp 9474 89
imp 9451 9475
imp 9476 89
imp 2677 1494
imp 9478 89
imp 9479 89
imp 328 9480
imp 9481 89
imp 9482 89
all 9483
imp 9484 89
imp 9485 89
all 9486
imp 9487 89
* 127 112
* 9489 17
* 9490 5
* 9490 1
= 9491 9492
imp 9493 89
imp 2703 9494
imp 9495 89
imp 9496 89
imp 9488 9497
imp 9498 89
imp 9499 89
imp 9477 9500
imp 9501 89
imp 9502 89
imp 9446 9503
imp 9504 89
imp 9505 89
imp 9424 9506
imp 9507 89
imp 9508 89
all 9509
imp 9510 89
spec 9414 5 3844
= 690 690
imp 9513 89
imp 8148 9514
imp 9515 89
imp 9516 89
imp 8133 9517
imp 9518 89
imp 9519 89
imp 8103 9520
imp 9521 89
imp 9522 89
imp 8069 9523
imp 9524 89
imp 9525 89
imp 8015 9526
imp 9527 89
spec 9509 1 3844
mp 8015 3844 3844
mp 8069 3844 3844
mp 8103 3844 3844
mp 8133 3844 3844
mp 8148 3844 3844
refl 690
law 9535
mp 9513 9534 9536
intro 9537
mp 9516 9533 9538
intro 9539
mp 9519 9532 9540
intro 9541
mp 9522 9531 9542
intro 9543
mp 9525 9530 9544
intro 9545
mp 9528 9529 9546
intro 9547
mp 9511 9512 9548
intro 9549
mp 9416 9417 9550
intro 9551
mp 9316 9317 9552
intro 9553
mp 9189 9190 9554
intro 9555
intro 9556
mp 9113 3844 9557
mp 8834 3844 3844
intro 9559
dne 9560
intro 9561
mp 9115 9558 9562
intro 9563
mp 9118 9119 9564
intro 9565
mp 9078 3844 9566
intro 9567
gen 9568
mp 8934 8966 9569
intro 9570
dne 9571
mp 8932 3844 9572
intro 9573
gen 9574
mp 8811 8830 9575
intro 9576
dne 9577
mp 8766 3844 9578
intro 9579
gen 9580
mp 8615 8650 9581
intro 9582
dne 9583
mp 8590 3844 9584
intro 9585
gen 9586
mp 8442 8478 9587
intro 9588
dne 9589
mp 8381 3844 9590
intro 9591
gen 9592
mp 8216 8235 9593
intro 9594
dne 9595
mp 2741 3844 9596
intro 9597
mp 8000 8199 9598
intro 9599
dne 9600
gen 9601
gen 9602
gen 9603
gen 9604
gen 9605
gen 9606
mp 2747 7995 9607
intro 9608
imp 2489 1775
imp 9610 89
imp 9611 89
imp 328 9612
imp 9613 89
imp 9614 89
all 9615
imp 9616 89
imp 9617 89
all 9618
imp 9619 89
imp 9620 89
all 9621
imp 9622 89
imp 2523 9623
all 9624
* 5 273
s 9626
+ 9627 1
= 9628 354
imp 9629 89
all 9630
imp 9631 89
+ 359 9626
= 127 9633
imp 9634 89
all 9635
imp 9636 89
imp 9637 89
imp 9632 9638
imp 9639 89
imp 348 9640
imp 902 9641
all 9642
all 9643
imp 9644 1748
imp 9645 89
imp 9646 89
imp 328 9647
imp 9648 89
imp 9649 89
all 9650
imp 9651 89
imp 9652 89
all 9653
imp 9654 89
imp 9655 89
all 9656
imp 9657 89
ind 2523
spec 9656 51 3844
spec 2455 1 3844
mp 2455 9660 9661
intro 9662
mp 9658 9659 9663
= 169 838
imp 9665 89
all 9666
imp 9667 89
* 5 277
s 9669
+ 9670 1
= 9671 354
imp 9672 89
all 9673
imp 9674 89
+ 359 9669
= 127 9676
imp 9677 89
all 9678
imp 9679 89
imp 9680 89
imp 9675 9681
imp 9682 89
imp 348 9683
imp 9668 9684
all 9685
all 9686
imp 4125 89
imp 9687 9688
imp 9689 89
imp 9690 89
imp 328 9691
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
* 1 17
spec 9700 9703 3844
imp 1790 9684
all 9705
all 9706
imp 9707 1809
imp 9708 89
imp 9709 89
imp 328 9710
imp 9711 89
imp 9712 89
all 9713
imp 9714 89
imp 9715 89
all 9716
imp 9717 89
* 112 273
s 9719
+ 9720 1
= 9721 3269
imp 9722 89
all 9723
imp 9724 89
+ 3274 9719
= 17 9726
imp 9727 89
all 9728
imp 9729 89
imp 9730 89
imp 9725 9731
imp 9732 89
imp 9733 89
imp 9687 9734
imp 9735 89
imp 9736 89
imp 328 9737
imp 9738 89
imp 9739 89
all 9740
imp 9741 89
imp 9742 89
all 9743
imp 9744 89
imp 9718 9745
* 5 830
s 9747
+ 9748 1
= 9749 354
imp 9750 89
all 9751
imp 9752 89
+ 359 9747
= 127 9754
imp 9755 89
all 9756
imp 9757 89
imp 9758 89
imp 9753 9759
imp 9760 89
imp 348 9761
imp 1336 9762
all 9763
all 9764
imp 9765 1412
imp 9766 89
imp 9767 89
imp 328 9768
imp 9769 89
imp 9770 89
all 9771
imp 9772 89
imp 9773 89
all 9774
imp 9775 89
imp 1427 9762
all 9777
all 9778
* 112 288
s 9780
+ 9781 1
= 9782 1436
imp 9783 89
all 9784
imp 9785 89
+ 1441 9780
= 17 9787
imp 9788 89
all 9789
imp 9790 89
imp 9791 89
imp 9786 9792
imp 9793 89
imp 9794 89
imp 9779 9795
imp 9796 89
imp 9797 89
imp 328 9798
imp 9799 89
imp 9800 89
all 9801
imp 9802 89
imp 9803 89
all 9804
imp 9805 89
imp 9776 9806
all 9807
spec 2519 17 3844
spec 9808 5 9809
spec 9746 1 9810
mp 2486 9811 3844
mp 2516 9704 9812
intro 9813
mp 9702 3844 9814
intro 9815
gen 9816
mp 2522 3844 9817
intro 9818
dne 9819
intro 9820
gen 9821
mp 9625 9664 9822
gen 9823
mp 2525 9609 9824
intro 9825
* 127 273
s 9827
+ 9828 1
= 9829 3269
imp 9830 89
all 9831
imp 9832 89
+ 3274 9827
= 17 9834
imp 9835 89
all 9836
imp 9837 89
imp 9838 89
imp 9833 9839
imp 9840 89
imp 9841 89
imp 9687 9842
imp 9843 89
imp 9844 89
imp 328 9845
imp 9846 89
imp 9847 89
all 9848
imp 9849 89
imp 9850 89
all 9851
imp 9852 89
= 169 672
imp 9854 89
all 9855
imp 9856 89
imp 9857 9762
all 9858
all 9859
* 263 288
s 9861
+ 9862 1
= 9863 4485
imp 9864 89
all 9865
imp 9866 89
+ 4490 9861
= 17 9868
imp 9869 89
all 9870
imp 9871 89
imp 9872 89
imp 9867 9873
imp 9874 89
imp 9875 89
imp 9860 9876
imp 9877 89
imp 9878 89
imp 328 9879
imp 9880 89
imp 9881 89
all 9882
imp 9883 89
imp 9884 89
all 9885
imp 9886 89
imp 9857 6393
all 9888
all 9889
imp 9890 89
imp 9875 9891
imp 9892 89
imp 9893 89
all 9894
imp 9895 89
imp 9896 89
all 9897
= 448 5271
imp 9899 89
all 9900
imp 9901 89
+ 5276 112
= 17 9903
imp 9904 89
all 9905
imp 9906 89
imp 9907 89
imp 9902 9908
imp 9909 89
imp 6379 6425
all 9911
all 9912
imp 9913 89
imp 9910 9914
imp 9915 89
imp 9916 89
all 9917
imp 9918 89
imp 9919 89
all 9920
imp 9921 89
* 17 127
spec 1365 256 6461
spec 9922 9923 9924
* 5 795
s 9926
+ 9927 1
= 9928 354
imp 9929 89
all 9930
imp 9931 89
+ 359 9926
= 127 9933
imp 9934 89
all 9935
imp 9936 89
imp 9937 89
imp 9932 9938
imp 9939 89
imp 348 9940
imp 6379 9941
all 9942
all 9943
* 273 277
s 9945
+ 9946 1
= 9947 5271
imp 9948 89
all 9949
imp 9950 89
+ 5276 9945
= 17 9952
imp 9953 89
all 9954
imp 9955 89
imp 9956 89
imp 9951 9957
imp 9958 89
imp 9959 89
imp 9944 9960
imp 9961 89
imp 9962 89
imp 328 9963
imp 9964 89
imp 9965 89
all 9966
imp 9967 89
imp 9968 89
all 9969
imp 9970 89
imp 6424 8782
all 9972
all 9973
* 288 830
s 9975
+ 9976 1
= 9977 6407
imp 9978 89
all 9979
imp 9980 89
+ 6412 9975
= 17 9982
imp 9983 89
all 9984
imp 9985 89
imp 9986 89
imp 9981 9987
imp 9988 89
imp 9989 89
imp 9974 9990
imp 9991 89
imp 9992 89
imp 328 9993
imp 9994 89
imp 9995 89
all 9996
imp 9997 89
imp 9998 89
all 9999
imp 10000 89
= 112 321
imp 10002 89
all 10003
imp 10004 89
imp 10005 89
imp 320 10006
imp 10007 89
= 263 341
imp 10009 89
all 10010
imp 10011 89
imp 10012 89
imp 339 10013
imp 10014 89
= 263 9933
imp 10016 89
all 10017
imp 10018 89
imp 10019 89
imp 9932 10020
imp 10021 89
imp 10015 10022
imp 6379 10023
all 10024
all 10025
= 112 9952
imp 10027 89
all 10028
imp 10029 89
imp 10030 89
imp 9951 10031
imp 10032 89
imp 10033 89
imp 10026 10034
imp 10035 89
imp 10036 89
imp 10008 10037
imp 10038 89
imp 10039 89
all 10040
imp 10041 89
spec 9999 5 3844
spec 10040 1 3844
= 316 6707
imp 10045 89
all 10046
imp 10047 89
+ 6712 51
= 127 10049
imp 10050 89
all 10051
imp 10052 89
imp 10053 89
imp 10048 10054
imp 10055 89
= 231 449
imp 10057 89
all 10058
imp 10059 89
imp 6724 6759
spec 9889 0 3844
spec 10061 51 10062
spec 235 263 3844
mp 10060 10063 10064
mp 10056 10065 3844
mp 328 3844 10066
= 5 288
imp 10068 89
* 352 263
s 10070
= 9749 10071
imp 10072 89
all 10073
imp 10074 89
* 1 10071
+ 10076 9747
= 273 10077
imp 10078 89
all 10079
imp 10080 89
imp 10081 89
imp 10075 10082
imp 10083 89
+ 352 1
= 10085 672
imp 10086 89
all 10087
imp 10088 89
= 7222 1478
imp 10090 89
all 10091
imp 10092 89
= 7 6786
imp 10094 89
all 10095
imp 10096 89
+ 6791 5
= 288 10098
imp 10099 89
all 10100
imp 10101 89
imp 10102 89
imp 10097 10103
imp 10104 89
= 7 732
imp 10106 89
all 10107
imp 10108 89
+ 737 5
= 263 10110
imp 10111 89
all 10112
imp 10113 89
imp 10114 89
imp 10109 10115
imp 10116 89
imp 10105 10117
imp 10093 10118
* 1 277
imp 1351 6392
imp 6424 10121
all 10122
spec 10123 6 3844
spec 10119 10120 10124
= 448 5
imp 10126 89
all 10127
imp 10128 89
= 7222 6
imp 10130 89
all 10131
imp 10132 89
imp 10129 10133
spec 175 6 3844
spec 10134 288 10135
mp 444 10136 3844
mp 10089 10125 10137
= 448 830
imp 10139 89
all 10140
imp 10141 89
= 7 6771
imp 10143 89
all 10144
imp 10145 89
+ 6776 5
= 288 10147
imp 10148 89
all 10149
imp 10150 89
imp 10151 89
imp 10146 10152
imp 10153 89
= 9928 6786
imp 10155 89
all 10156
imp 10157 89
+ 6791 9926
= 288 10159
imp 10160 89
all 10161
imp 10162 89
imp 10163 89
imp 10158 10164
imp 10165 89
imp 10154 10166
imp 10142 10167
* 352 288
s 10169
= 8769 10170
imp 10171 89
all 10172
imp 10173 89
* 1 10170
+ 10175 8767
= 277 10176
imp 10177 89
all 10178
imp 10179 89
imp 10180 89
imp 10174 10181
imp 10182 89
imp 1351 10183
imp 799 10184
all 10185
spec 10186 5 3844
spec 10168 1 10187
mp 444 10188 3844
all 10123
imp 2300 1384
all 10191
all 10192
= 448 1478
imp 10194 89
all 10195
imp 10196 89
imp 1278 10154
imp 10197 10198
imp 10193 10199
* 168 830
s 10201
= 7 10202
imp 10203 89
all 10204
imp 10205 89
* 1 10202
+ 10207 5
= 795 10208
imp 10209 89
all 10210
imp 10211 89
imp 10212 89
imp 10206 10213
imp 10214 89
imp 10215 1351
imp 1966 10216
all 10217
all 10218
imp 6392 1351
imp 6424 10220
imp 10219 10221
all 10222
* 168 795
s 10224
= 7 10225
imp 10226 89
all 10227
imp 10228 89
* 1 10225
+ 10230 5
= 311 10231
imp 10232 89
all 10233
imp 10234 89
imp 10235 89
imp 10229 10236
imp 10237 89
imp 10238 1383
imp 1170 10239
all 10240
all 10241
imp 1185 1383
imp 1391 10243
imp 10242 10244
all 10245
all 10246
= 795 1178
imp 10248 89
all 10249
imp 10250 89
imp 10251 89
imp 1176 10252
imp 10253 89
imp 8949 10254
imp 1170 10255
all 10256
all 10257
= 277 1297
imp 10259 89
all 10260
imp 10261 89
imp 10262 89
imp 1295 10263
imp 10264 89
imp 10265 10215
imp 1391 10266
imp 10258 10267
all 10268
all 10269
all 10270
* 168 290
s 10272
= 7 10273
imp 10274 89
all 10275
imp 10276 89
* 1 10273
+ 10278 5
= 283 10279
imp 10280 89
all 10281
imp 10282 89
imp 10283 89
imp 10277 10284
imp 10285 89
imp 10286 1185
imp 1170 10287
all 10288
all 10289
imp 1398 10238
imp 1391 10291
imp 10290 10292
all 10293
all 10294
all 10295
all 10296
= 412 1376
imp 10298 89
all 10299
imp 10300 89
imp 10301 89
imp 1374 10302
imp 10303 89
imp 10304 1185
imp 1170 10305
all 10306
all 10307
= 290 1178
imp 10309 89
all 10310
imp 10311 89
imp 10312 89
imp 1176 10313
imp 10314 89
imp 1398 10315
imp 1391 10316
imp 10308 10317
all 10318
all 10319
all 10320
all 10321
all 10322
spec 1407 263 3844
spec 10323 127 10324
spec 10297 112 10325
spec 10271 17 10326
spec 10247 838 10327
spec 10223 5 10328
spec 10200 1 10329
mp 10190 10330 3844
mp 9857 10331 3844
mp 348 10332 3844
mp 6392 10189 10333
mp 10084 10138 10334
intro 10335
= 25 277
imp 10337 89
all 10338
imp 10339 89
= 17 1
imp 10341 89
imp 10342 10129
imp 121 10343
spec 210 5 3844
spec 10344 288 10345
= 448 6
imp 10347 89
all 10348
imp 10349 89
imp 10350 121
spec 948 5 3844
spec 10351 288 10352
mp 9857 10353 3844
mp 10340 10346 10354
mp 10069 10355 3844
mp 444 10336 10356
mp 9761 3844 10357
intro 10358
* 17 795
s 10360
+ 10361 1
s 6
* 10363 127
s 10364
= 10362 10365
imp 10366 89
all 10367
imp 10368 89
* 1 10365
+ 10370 10360
= 263 10371
imp 10372 89
all 10373
imp 10374 89
imp 10375 89
imp 10369 10376
imp 10377 89
= 1 17
refl 5
law 10380
subst 10379 5 288 3844 10381
* 2304 127
s 10383
= 9928 10384
imp 10385 89
all 10386
imp 10387 89
* 1 10384
+ 10389 9926
= 263 10390
imp 10391 89
all 10392
imp 10393 89
imp 10394 89
imp 10388 10395
imp 10396 89
* 672 112
s 10398
= 7 10399
imp 10400 89
all 10401
imp 10402 89
* 1 10399
+ 10404 5
= 127 10405
imp 10406 89
all 10407
imp 10408 89
imp 10409 89
imp 10403 10410
imp 10411 89
= 1532 10399
imp 10413 89
all 10414
imp 10415 89
+ 10404 288
= 127 10417
imp 10418 89
all 10419
imp 10420 89
imp 10421 89
imp 10416 10422
imp 10423 89
* 1478 127
s 10425
= 7392 10426
imp 10427 89
all 10428
imp 10429 89
* 1 10426
+ 10431 277
= 263 10432
imp 10433 89
all 10434
imp 10435 89
imp 10436 89
imp 10430 10437
imp 10438 89
= 7 10426
imp 10440 89
all 10441
imp 10442 89
+ 10431 5
= 263 10444
imp 10445 89
all 10446
imp 10447 89
imp 10448 89
imp 10443 10449
imp 10450 89
= 288 1
imp 10451 10452
imp 10439 10453
* 1894 263
s 10455
= 169 10456
imp 10457 89
all 10458
imp 10459 89
* 1 10456
+ 10461 17
= 273 10462
imp 10463 89
all 10464
imp 10465 89
imp 10466 89
imp 10460 10467
imp 10468 89
= 7 10456
imp 10470 89
all 10471
imp 10472 89
+ 10461 5
= 273 10474
imp 10475 89
all 10476
imp 10477 89
imp 10478 89
imp 10473 10479
imp 10480 89
imp 10481 104
imp 10469 10482
all 10483
imp 10154 104
imp 6784 10485
all 10486
all 10487
= 277 265
imp 10489 89
all 10490
imp 10491 89
imp 10492 89
imp 262 10493
imp 10494 89
= 277 1271
imp 10496 89
all 10497
imp 10498 89
imp 10499 89
imp 1270 10500
imp 10501 89
imp 10502 104
imp 10495 10503
all 10504
all 10505
all 10506
spec 1284 112 3844
spec 10507 17 10508
spec 10488 288 10509
spec 10484 273 10510
spec 10454 1 10511
* 672 263
s 10513
= 1532 10514
imp 10515 89
all 10516
imp 10517 89
* 1 10514
+ 10519 288
= 273 10520
imp 10521 89
all 10522
imp 10523 89
imp 10524 89
imp 10518 10525
imp 10526 89
* 1478 273
s 10528
= 7 10529
imp 10530 89
all 10531
imp 10532 89
* 1 10529
+ 10534 5
= 288 10535
imp 10536 89
all 10537
imp 10538 89
imp 10539 89
imp 10533 10540
imp 10541 89
imp 10542 10451
imp 7845 10543
spec 10123 288 3844
spec 10544 273 10545
mp 7840 10546 7880
mp 10527 10547 3844
mp 10424 10512 10548
= 169 1099
imp 10550 89
all 10551
imp 10552 89
* 1 1099
+ 10554 17
= 263 10555
imp 10556 89
all 10557
imp 10558 89
imp 10559 89
imp 10553 10560
imp 10561 89
subst 10562 5 288 3844 3844
mp 10412 10549 10563
subst 10397 273 1 10564 3844
subst 10378 288 5 10382 10565
mp 9761 3844 10566
intro 10567
mp 10069 10359 10568
intro 10569
dne 10570
intro 10571
intro 10572
gen 10573
gen 10574
mp 9860 3844 10575
mp 9875 10576 3844
intro 10577
mp 9878 10067 10578
intro 10579
mp 9881 10044 10580
intro 10581
mp 10042 10043 10582
intro 10583
intro 10584
mp 9890 3844 3844
intro 10586
intro 10587
mp 9892 3844 10588
intro 10589
dne 10590
mp 9890 10585 10591
intro 10592
mp 9875 3844 3844
intro 10594
intro 10595
mp 9892 3844 10596
intro 10597
dne 10598
mp 9875 10593 10599
intro 10600
mp 9893 10601 3844
mp 10001 3844 10602
intro 10603
gen 10604
mp 9895 3844 10605
intro 10606
dne 10607
mp 9971 3844 10608
intro 10609
gen 10610
mp 9898 9925 10611
intro 10612
dne 10613
intro 10614
mp 1332 3844 3844
intro 10616
intro 10617
mp 2476 3844 10618
intro 10619
dne 10620
mp 1332 10615 10621
intro 10622
mp 2475 3844 3844
intro 10624
intro 10625
mp 2476 3844 10626
intro 10627
dne 10628
mp 2475 10623 10629
intro 10630
mp 2477 3844 3844
intro 10632
intro 10633
mp 2479 3844 10634
intro 10635
dne 10636
mp 2477 10631 10637
intro 10638
mp 328 3844 3844
intro 10640
intro 10641
mp 2479 3844 10642
intro 10643
dne 10644
mp 328 10639 10645
intro 10646
mp 2480 10647 3844
mp 9887 3844 10648
intro 10649
gen 10650
mp 2482 3844 10651
intro 10652
dne 10653
mp 9853 3844 10654
intro 10655
gen 10656
mp 2485 3844 10657
intro 10658
dne 10659
intro 10660
gen 10661
gen 10662
gen 10663
mp 2520 9826 10664
intro 10665
= 51 321
imp 10667 89
all 10668
imp 10669 89
imp 10670 89
imp 320 10671
imp 10672 89
= 51 341
imp 10674 89
all 10675
imp 10676 89
imp 10677 89
imp 339 10678
imp 10679 89
* 5 127
s 10681
+ 10682 1
= 10683 354
imp 10684 89
all 10685
imp 10686 89
+ 359 10681
= 51 10688
imp 10689 89
all 10690
imp 10691 89
imp 10692 89
imp 10687 10693
imp 10694 89
imp 10680 10695
imp 902 10696
all 10697
all 10698
imp 10673 89
imp 10699 10700
imp 10701 89
imp 10702 89
imp 10673 10703
imp 10704 89
imp 10705 89
all 10706
imp 10707 89
spec 2453 51 3844
* 51 51
s 10710
= 316 10711
imp 10712 89
all 10713
imp 10714 89
* 1 10711
+ 10716 51
= 51 10717
imp 10718 89
all 10719
imp 10720 89
imp 10721 89
imp 10715 10722
imp 10723 89
* 168 51
s 10725
= 7 10726
imp 10727 89
all 10728
imp 10729 89
* 1 10726
+ 10731 5
= 51 10732
imp 10733 89
all 10734
imp 10735 89
imp 10736 89
imp 10730 10737
imp 10738 89
* 5 112
s 10740
+ 10741 1
* 352 51
s 10743
= 10742 10744
imp 10745 89
all 10746
imp 10747 89
* 1 10744
+ 10749 10740
= 51 10750
imp 10751 89
all 10752
imp 10753 89
imp 10754 89
imp 10748 10755
imp 10756 89
imp 10739 10757
imp 902 10758
all 10759
all 10760
imp 10724 89
imp 10761 10762
imp 10763 89
imp 10764 89
imp 10724 10765
imp 10766 89
spec 10706 51 3844
+ 315 0
= 10769 10711
spec 10713 0 3844
= 10769 1
+ 51 51
= 1 10711
= 10711 1
= 1 10773
= 10773 1
+ 51 0
s 10778
= 10779 193
add0 51
law 10781
refl 10779
law 10783
subst 10780 10778 51 10782 10784
addS 51 0
law 10786
subst 10777 10779 315 10785 10787
refl 10773
law 10789
subst 10776 10773 315 10788 10790
= 10711 193
spec 56 51 3844
refl 10711
law 10794
subst 10792 10710 51 10793 10795
subst 10775 315 10773 10791 10796
subst 10774 10711 10773 10797 10795
+ 10773 0
add0 10773
law 10800
+ 1 0
= 10769 10802
refl 10769
law 10804
subst 10803 315 10773 10791 10805
subst 10772 10799 10773 10801 10806
subst 10772 10773 10711 10798 10807
mp 10770 10771 10808
intro 10809
mp 10715 3844 10810
* 0 10711
+ 10812 51
= 51 10813
spec 10719 0 3844
= 1 10813
= 10813 1
+ 0 51
spec 3 51 3844
+ 1 51
= 10813 10820
= 10812 1
* 0 10773
spec 49 10773 3844
= 10812 48
refl 10812
law 10826
subst 10825 10711 10773 10797 10827
subst 10822 10823 0 10824 10828
refl 10813
law 10830
subst 10821 10812 0 10829 10831
subst 10817 10818 51 10819 10832
subst 10816 10813 51 10833 10831
mp 10814 10815 10834
intro 10835
mp 10721 10811 10836
intro 10837
mp 10724 3844 10838
= 169 17
imp 10840 89
all 10841
imp 10842 89
spec 181 5 3844
= 2 17
imp 10845 89
all 10846
imp 10847 89
= 448 0
imp 10849 89
all 10850
imp 10851 89
imp 97 10129
imp 10852 10853
imp 108 7269
imp 8619 10855
all 10856
spec 125 6 3844
spec 10857 0 10858
spec 10854 5 10859
mp 902 10860 3844
spec 97 5 3844
mp 10848 10861 10862
mp 10843 10844 10863
intro 10864
dne 10865
intro 10866
intro 10867
gen 10868
gen 10869
mp 10761 3844 10870
mp 10724 10871 10838
intro 10872
mp 10764 10839 10873
intro 10874
mp 10767 10768 10875
intro 10876
mp 10708 10709 10877
intro 10878
gen 10879
mp 2456 10666 10880
intro 10881
= 7222 17
imp 10883 89
all 10884
imp 10885 89
imp 10886 191
= 25 256
imp 10888 89
all 10889
imp 10890 89
= 1469 449
= 373 2306
imp 10893 89
all 10894
imp 10895 89
+ 2311 263
= 17 10897
imp 10898 89
all 10899
imp 10900 89
imp 10901 89
imp 10896 10902
imp 10903 89
imp 10904 89
imp 2303 10905
imp 10906 89
imp 10907 89
imp 328 10908
imp 10909 89
imp 10910 89
all 10911
imp 10912 89
imp 10913 89
all 10914
imp 10915 89
imp 10916 2118
imp 10917 89
imp 10918 89
imp 10892 10919
imp 10920 89
imp 10921 89
all 10922
imp 10923 89
imp 10924 89
all 10925
imp 10926 89
imp 10927 89
all 10928
imp 10929 89
imp 10930 89
all 10931
imp 10932 89
imp 10891 10933
imp 10934 89
imp 10887 10935
imp 10936 89
imp 10937 89
all 10938
imp 10939 89
all 10940
imp 2424 10941
all 10942
imp 921 191
= 25 0
imp 10945 89
all 10946
imp 10947 89
= 1469 0
= 373 238
imp 10950 89
all 10951
imp 10952 89
+ 243 263
= 17 10954
imp 10955 89
all 10956
imp 10957 89
imp 10958 89
imp 10953 10959
imp 10960 89
imp 10961 89
imp 905 10962
imp 10963 89
imp 10964 89
imp 328 10965
imp 10966 89
imp 10967 89
all 10968
imp 10969 89
imp 10970 89
all 10971
imp 10972 89
imp 10973 2118
imp 10974 89
imp 10975 89
imp 10949 10976
imp 10977 89
imp 10978 89
all 10979
imp 10980 89
imp 10981 89
all 10982
imp 10983 89
imp 10984 89
all 10985
imp 10986 89
imp 10987 89
all 10988
imp 10989 89
imp 10948 10990
imp 10991 89
imp 10944 10992
imp 10993 89
imp 10994 89
all 10995
imp 10996 89
all 10997
ind 2424
imp 925 791
imp 216 89
all 11001
imp 11002 89
= 793 0
imp 10973 874
imp 11005 89
imp 11006 89
imp 11004 11007
imp 11008 89
imp 11009 89
all 11010
imp 11011 89
imp 11012 89
all 11013
imp 11014 89
imp 11015 89
all 11016
imp 11017 89
imp 11018 89
all 11019
imp 11020 89
imp 11003 11021
imp 11022 89
imp 11000 11023
imp 11024 89
spec 10995 0 3844
imp 925 11025
spec 897 0 3844
spec 11027 1 11028
= 0 1
imp 11030 89
imp 11031 925
imp 97 11032
spec 210 0 3844
spec 11033 1 11034
spec 97 1 3844
mp 97 11035 11036
subst 191 0 1 3844 8192
mp 191 3844 11038
intro 11039
mp 11031 11037 11040
mp 925 11029 11041
mp 11025 11026 11042
intro 11043
mp 10997 3844 11044
intro 11045
imp 925 1649
imp 10973 2263
imp 11048 89
imp 11049 89
imp 11004 11050
imp 11051 89
imp 11052 89
all 11053
imp 11054 89
imp 11055 89
all 11056
imp 11057 89
imp 11058 89
all 11059
imp 11060 89
imp 11061 89
all 11062
imp 11063 89
imp 11003 11064
imp 11065 89
imp 11047 11066
imp 11067 89
spec 10995 51 3844
subst 7388 1 0 3844 7390
spec 1730 0 3844
subst 11068 0 1 11070 11071
mp 11068 11069 11072
intro 11073
mp 10997 3844 11074
intro 11075
mp 192 11046 11076
intro 11077
dne 11078
gen 11079
mp 10998 10999 11080
spec 198 1 3844
mp 192 11082 3844
= 2356 112
imp 11084 89
all 11085
imp 11086 89
imp 11087 191
= 113 410
imp 11089 89
all 11090
imp 11091 89
= 2154 838
imp 2390 2231
imp 11094 89
imp 11095 89
imp 11093 11096
imp 11097 89
imp 11098 89
all 11099
imp 11100 89
imp 11101 89
all 11102
imp 11103 89
imp 11104 89
all 11105
imp 11106 89
imp 11107 89
all 11108
imp 11109 89
imp 11092 11110
imp 11111 89
imp 11088 11112
imp 11113 89
imp 11114 89
all 11115
imp 11116 89
= 373 17
imp 11118 89
all 11119
imp 11120 89
imp 11121 191
= 25 263
imp 11123 89
all 11124
imp 11125 89
= 1469 277
imp 554 2118
imp 11128 89
imp 11129 89
imp 11127 11130
imp 11131 89
imp 11132 89
all 11133
imp 11134 89
imp 11135 89
all 11136
imp 11137 89
imp 11138 89
all 11139
imp 11140 89
imp 11141 89
all 11142
imp 11143 89
imp 11126 11144
imp 11145 89
imp 11122 11146
imp 11147 89
imp 11148 89
all 11149
imp 11150 89
spec 11151 1 3844
= 2027 127
imp 11153 89
all 11154
imp 11155 89
imp 11156 191
= 128 372
imp 11158 89
all 11159
imp 11160 89
= 1885 672
imp 2068 8419
imp 11163 89
imp 11164 89
imp 11162 11165
imp 11166 89
imp 11167 89
all 11168
imp 11169 89
imp 11170 89
all 11171
imp 11172 89
imp 11173 89
all 11174
imp 11175 89
imp 11176 89
all 11177
imp 11178 89
imp 11161 11179
imp 11180 89
imp 11157 11181
imp 11182 89
imp 11183 89
all 11184
imp 11185 89
= 373 256
imp 11187 89
all 11188
imp 11189 89
imp 11190 191
= 448 263
imp 11192 89
all 11193
imp 11194 89
= 2295 277
imp 554 2334
imp 11197 89
imp 11198 89
imp 11196 11199
imp 11200 89
imp 11201 89
all 11202
imp 11203 89
imp 11204 89
all 11205
imp 11206 89
imp 11207 89
all 11208
imp 11209 89
imp 11210 89
all 11211
imp 11212 89
imp 11195 11213
imp 11214 89
imp 11191 11215
imp 11216 89
imp 11217 89
all 11218
= 8382 17
imp 11220 89
all 11221
imp 11222 89
imp 11223 191
= 1469 830
imp 8416 2118
imp 11226 89
imp 11227 89
imp 11225 11228
imp 11229 89
imp 11230 89
all 11231
imp 11232 89
imp 11233 89
all 11234
imp 11235 89
imp 11236 89
all 11237
imp 11238 89
imp 11239 89
all 11240
imp 11241 89
imp 8220 11242
imp 11243 89
imp 11224 11244
imp 11245 89
imp 11246 89
all 11247
imp 11248 89
spec 11249 6 3844
+ 4483 1
= 11251 263
imp 11252 89
all 11253
imp 11254 89
imp 11255 191
= 8206 449
imp 11257 89
all 11258
imp 11259 89
+ 277 112
= 11261 1478
= 169 413
imp 11263 89
all 11264
imp 11265 89
imp 11266 368
all 11267
all 11268
s 1579
* 11270 5
s 11271
= 373 11272
imp 11273 89
all 11274
imp 11275 89
* 1 11272
+ 11277 263
= 17 11278
imp 11279 89
all 11280
imp 11281 89
imp 11282 89
imp 11276 11283
imp 11284 89
imp 11285 89
imp 11269 11286
imp 11287 89
imp 11288 89
imp 328 11289
imp 11290 89
imp 11291 89
all 11292
imp 11293 89
imp 11294 89
all 11295
imp 11296 89
imp 526 3204
imp 11298 89
imp 11299 89
imp 328 11300
imp 11301 89
imp 11302 89
all 11303
imp 11304 89
imp 11305 89
all 11306
imp 11307 89
imp 11308 2001
imp 11309 89
imp 11310 89
imp 11297 11311
imp 11312 89
imp 11313 89
imp 11262 11314
imp 11315 89
imp 11316 89
all 11317
imp 11318 89
imp 11319 89
all 11320
imp 11321 89
imp 11322 89
all 11323
imp 11324 89
imp 11325 89
all 11326
imp 11327 89
imp 11260 11328
imp 11329 89
imp 11256 11330
imp 11331 89
imp 11332 89
all 11333
imp 11334 89
imp 11156 216
imp 1921 2075
imp 11337 89
imp 11338 89
imp 2068 11339
imp 11340 89
imp 11341 89
imp 11162 11342
imp 11343 89
imp 11344 89
all 11345
imp 11346 89
imp 11347 89
all 11348
imp 11349 89
imp 11350 89
all 11351
imp 11352 89
imp 11353 89
all 11354
imp 11355 89
imp 11161 11356
imp 11357 89
imp 11336 11358
imp 11359 89
spec 11333 8 3844
= 11251 5
imp 11362 89
all 11363
imp 11364 89
= 18 0
imp 11365 11366
= 8 449
imp 11368 89
all 11369
imp 11370 89
= 793 1478
* 59 6350
= 11373 17
imp 11374 89
imp 476 11375
imp 11376 89
imp 11377 89
imp 865 11378
imp 11379 89
imp 11380 89
imp 11297 11381
imp 11382 89
imp 11383 89
imp 11372 11384
imp 11385 89
imp 11386 89
all 11387
imp 11388 89
imp 11389 89
all 11390
imp 11391 89
imp 11392 89
all 11393
imp 11394 89
imp 11395 89
all 11396
imp 11397 89
imp 11371 11398
imp 11399 89
imp 11367 11400
imp 11401 89
= 1 127
refl 112
law 11404
subst 11403 112 168 3844 11405
= 373 112
imp 11407 89
all 11408
imp 11409 89
imp 11410 1879
= 2154 277
imp 554 2206
imp 11413 89
imp 11414 89
imp 11412 11415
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
imp 8203 11429
imp 11430 89
imp 11411 11431
imp 11432 89
imp 8386 511
imp 1921 596
imp 11435 89
imp 11436 89
imp 8416 11437
imp 11438 89
imp 11439 89
imp 8392 11440
imp 11441 89
imp 11442 89
all 11443
imp 11444 89
imp 11445 89
all 11446
imp 11447 89
imp 11448 89
all 11449
imp 11450 89
imp 11451 89
all 11452
imp 11453 89
imp 8391 11454
imp 11455 89
imp 11434 11456
imp 11457 89
= 8382 410
imp 11459 89
all 11460
imp 11461 89
imp 11462 191
= 411 273
imp 11464 89
all 11465
imp 11466 89
= 1961 830
imp 8416 2004
imp 11469 89
imp 11470 89
imp 11468 11471
imp 11472 89
imp 11473 89
all 11474
imp 11475 89
imp 11476 89
all 11477
imp 11478 89
imp 11479 89
all 11480
imp 11481 89
imp 11482 89
all 11483
imp 11484 89
imp 11467 11485
imp 11486 89
imp 11463 11487
imp 11488 89
= 11251 410
imp 11490 89
all 11491
imp 11492 89
imp 11493 10945
= 411 449
imp 11495 89
all 11496
imp 11497 89
= 1961 1478
* 59 8005
= 11500 17
imp 11501 89
imp 476 11502
imp 11503 89
imp 11504 89
imp 1997 11505
imp 11506 89
imp 11507 89
imp 11297 11508
imp 11509 89
imp 11510 89
imp 11499 11511
imp 11512 89
imp 11513 89
all 11514
imp 11515 89
imp 11516 89
all 11517
imp 11518 89
imp 11519 89
all 11520
imp 11521 89
imp 11522 89
all 11523
imp 11524 89
imp 11498 11525
imp 11526 89
imp 11494 11527
imp 11528 89
imp 11489 11529
imp 11458 11530
= 1532 263
imp 11532 89
all 11533
imp 11534 89
imp 11535 1879
= 8206 288
imp 11537 89
all 11538
imp 11539 89
= 11261 795
imp 11308 1927
imp 11542 89
imp 11543 89
imp 1571 11544
imp 11545 89
imp 11546 89
imp 11541 11547
imp 11548 89
imp 11549 89
all 11550
imp 11551 89
imp 11552 89
all 11553
imp 11554 89
imp 11555 89
all 11556
imp 11557 89
imp 11558 89
all 11559
imp 11560 89
imp 11540 11561
imp 11562 89
imp 11536 11563
imp 11564 89
= 1532 372
imp 11566 89
all 11567
imp 11568 89
imp 11569 191
+ 672 112
= 11571 795
= 411 2043
imp 11573 89
all 11574
imp 11575 89
+ 2048 127
= 17 11577
imp 11578 89
all 11579
imp 11580 89
imp 11581 89
imp 11576 11582
imp 11583 89
imp 11584 89
imp 2040 11585
imp 11586 89
imp 11587 89
imp 328 11588
imp 11589 89
imp 11590 89
all 11591
imp 11592 89
imp 11593 89
all 11594
imp 11595 89
imp 11596 2001
imp 11597 89
imp 11598 89
imp 1571 11599
imp 11600 89
imp 11601 89
imp 11572 11602
imp 11603 89
imp 11604 89
all 11605
imp 11606 89
imp 11607 89
all 11608
imp 11609 89
imp 11610 89
all 11611
imp 11612 89
imp 11613 89
all 11614
imp 11615 89
imp 2615 11616
imp 11617 89
imp 11570 11618
imp 11619 89
+ 5269 1
= 11621 372
imp 11622 89
all 11623
imp 11624 89
imp 11625 216
= 373 838
imp 11627 89
all 11628
imp 11629 89
= 11571 1894
= 169 3121
imp 11632 89
all 11633
imp 11634 89
imp 11635 368
all 11636
all 11637
s 303
* 11639 5
s 11640
= 373 11641
imp 11642 89
all 11643
imp 11644 89
* 1 11641
+ 11646 263
= 17 11647
imp 11648 89
all 11649
imp 11650 89
imp 11651 89
imp 11645 11652
imp 11653 89
imp 11654 89
imp 11638 11655
imp 11656 89
imp 11657 89
imp 328 11658
imp 11659 89
imp 11660 89
all 11661
imp 11662 89
imp 11663 89
all 11664
imp 11665 89
imp 11596 2075
imp 11667 89
imp 11668 89
imp 11666 11669
imp 11670 89
imp 11671 89
imp 11631 11672
imp 11673 89
imp 11674 89
all 11675
imp 11676 89
imp 11677 89
all 11678
imp 11679 89
imp 11680 89
all 11681
imp 11682 89
imp 11683 89
all 11684
imp 11685 89
imp 11630 11686
imp 11687 89
imp 11626 11688
imp 11689 89
imp 11620 11690
imp 11565 11691
all 11692
= 7392 112
imp 11694 89
all 11695
imp 11696 89
imp 11697 1879
= 113 277
imp 11699 89
all 11700
imp 11701 89
= 2154 311
imp 9264 2206
imp 11704 89
imp 11705 89
imp 11703 11706
imp 11707 89
imp 11708 89
all 11709
imp 11710 89
imp 11711 89
all 11712
imp 11713 89
imp 11714 89
all 11715
imp 11716 89
imp 11717 89
all 11718
imp 11719 89
imp 11702 11720
imp 11721 89
imp 11698 11722
imp 11723 89
= 7392 256
imp 11725 89
all 11726
imp 11727 89
imp 11728 191
= 448 277
imp 11730 89
all 11731
imp 11732 89
= 2295 311
imp 9264 2334
imp 11735 89
imp 11736 89
imp 11734 11737
imp 11738 89
imp 11739 89
all 11740
imp 11741 89
imp 11742 89
all 11743
imp 11744 89
imp 11745 89
all 11746
imp 11747 89
imp 11748 89
all 11749
imp 11750 89
imp 11733 11751
imp 11752 89
imp 11729 11753
imp 11754 89
+ 6405 1
= 11756 256
imp 11757 89
all 11758
imp 11759 89
imp 11760 216
= 448 672
imp 11762 89
all 11763
imp 11764 89
= 2295 527
= 169 2563
imp 11767 89
all 11768
imp 11769 89
imp 11770 368
all 11771
all 11772
s 413
* 11774 5
s 11775
= 373 11776
imp 11777 89
all 11778
imp 11779 89
* 1 11776
+ 11781 263
= 17 11782
imp 11783 89
all 11784
imp 11785 89
imp 11786 89
imp 11780 11787
imp 11788 89
imp 11789 89
imp 11773 11790
imp 11791 89
imp 11792 89
imp 328 11793
imp 11794 89
imp 11795 89
all 11796
imp 11797 89
imp 11798 89
all 11799
imp 11800 89
imp 11801 2393
imp 11802 89
imp 11803 89
imp 11766 11804
imp 11805 89
imp 11806 89
all 11807
imp 11808 89
imp 11809 89
all 11810
imp 11811 89
imp 11812 89
all 11813
imp 11814 89
imp 11815 89
all 11816
imp 11817 89
imp 11765 11818
imp 11819 89
imp 11761 11820
imp 11821 89
imp 11755 11822
imp 11724 11823
all 11824
all 11825
spec 2419 127 3844
spec 11826 17 11827
spec 11693 5 11828
spec 11531 1 11829
mp 11433 11830 3844
mp 11217 11831 3844
subst 11402 168 112 11406 11832
mp 11360 11361 11833
intro 11834
mp 11335 3844 11835
intro 11836
gen 11837
mp 11219 11250 11838
intro 11839
dne 11840
mp 11186 3844 11841
intro 11842
gen 11843
mp 8647 11152 11844
intro 11845
dne 11846
mp 11117 3844 11847
intro 11848
gen 11849
mp 196 11083 11850
intro 11851
dne 11852
mp 10940 3844 11853
intro 11854
= 10085 5
imp 11856 89
all 11857
imp 11858 89
imp 11859 1649
= 8 168
imp 11861 89
all 11862
imp 11863 89
= 793 372
imp 6424 368
all 11866
all 11867
= 373 6407
imp 11869 89
all 11870
imp 11871 89
+ 6412 263
= 17 11873
imp 11874 89
all 11875
imp 11876 89
imp 11877 89
imp 11872 11878
imp 11879 89
imp 11880 89
imp 11868 11881
imp 11882 89
imp 11883 89
imp 328 11884
imp 11885 89
imp 11886 89
all 11887
imp 11888 89
imp 11889 89
all 11890
imp 11891 89
imp 11892 2263
imp 11893 89
imp 11894 89
imp 11865 11895
imp 11896 89
imp 11897 89
all 11898
imp 11899 89
imp 11900 89
all 11901
imp 11902 89
imp 11903 89
all 11904
imp 11905 89
imp 11906 89
all 11907
imp 11908 89
imp 11864 11909
imp 11910 89
imp 11860 11911
imp 11912 89
spec 10938 51 3844
= 7222 5
imp 11915 89
all 11916
imp 11917 89
imp 11918 1649
= 8 256
imp 11920 89
all 11921
imp 11922 89
= 793 449
imp 10916 2263
imp 11925 89
imp 11926 89
imp 11924 11927
imp 11928 89
imp 11929 89
all 11930
imp 11931 89
imp 11932 89
all 11933
imp 11934 89
imp 11935 89
all 11936
imp 11937 89
imp 11938 89
all 11939
imp 11940 89
imp 11923 11941
imp 11942 89
imp 11919 11943
imp 11944 89
spec 1730 6 3844
subst 11945 0 1 11070 11946
mp 11913 11914 11947
intro 11948
mp 10940 3844 11949
intro 11950
mp 192 11855 11951
intro 11952
dne 11953
gen 11954
intro 11955
gen 11956
mp 10943 11081 11957
mp 2425 10882 11958
intro 11959
imp 2148 89
= 112 17
imp 11962 89
= 17 112
imp 11964 89
= 112 1
imp 11966 89
imp 11967 7269
imp 1289 11968
spec 210 17 3844
spec 11969 112 11970
= 373 5
imp 11972 89
all 11973
imp 11974 89
imp 11975 89
imp 8221 89
all 11977
imp 11978 89
imp 11976 11979
spec 1734 112 3844
spec 11980 17 11981
mp 11961 11982 3844
mp 2153 11971 11983
= 1 112
refl 17
law 11986
subst 11985 17 112 3844 11987
mp 11962 3844 11988
intro 11989
mp 11965 11984 11990
imp 2031 11366
imp 1997 11378
imp 11993 89
imp 11994 89
imp 2068 11995
imp 11996 89
imp 11997 89
imp 2033 11998
imp 11999 89
imp 12000 89
all 12001
imp 12002 89
imp 12003 89
all 12004
imp 12005 89
imp 12006 89
all 12007
imp 12008 89
imp 12009 89
all 12010
imp 12011 89
imp 1221 12012
imp 12013 89
imp 11992 12014
imp 12015 89
imp 1955 1879
imp 1997 1927
imp 12018 89
imp 12019 89
imp 554 12020
imp 12021 89
imp 12022 89
imp 1962 12023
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
imp 12034 89
all 12035
imp 12036 89
imp 1960 12037
imp 12038 89
imp 12017 12039
imp 12040 89
imp 1878 511
imp 554 11437
imp 12043 89
imp 12044 89
imp 1886 12045
imp 12046 89
imp 12047 89
all 12048
imp 12049 89
imp 12050 89
all 12051
imp 12052 89
imp 12053 89
all 12054
imp 12055 89
imp 12056 89
all 12057
imp 12058 89
imp 1884 12059
imp 12060 89
imp 12042 12061
imp 12062 89
+ 410 5
= 12064 263
= 8382 263
imp 12066 89
all 12067
imp 12068 89
imp 12069 309
= 8206 273
imp 12071 89
all 12072
imp 12073 89
= 11261 830
imp 11308 482
imp 12076 89
imp 12077 89
imp 8416 12078
imp 12079 89
imp 12080 89
imp 12075 12081
imp 12082 89
imp 12083 89
all 12084
imp 12085 89
imp 12086 89
all 12087
imp 12088 89
imp 12089 89
all 12090
imp 12091 89
imp 12092 89
all 12093
imp 12094 89
imp 12074 12095
imp 12096 89
imp 12070 12097
imp 12098 89
= 8382 372
imp 12100 89
all 12101
imp 12102 89
imp 12103 191
= 11571 830
imp 8416 11599
imp 12106 89
imp 12107 89
imp 12105 12108
imp 12109 89
imp 12110 89
all 12111
imp 12112 89
imp 12113 89
all 12114
imp 12115 89
imp 12116 89
all 12117
imp 12118 89
imp 12119 89
all 12120
imp 12121 89
imp 8073 12122
imp 12123 89
imp 12104 12124
imp 12125 89
= 11251 372
imp 12127 89
all 12128
imp 12129 89
= 113 0
imp 12130 12131
= 373 449
imp 12133 89
all 12134
imp 12135 89
= 11571 1478
* 59 289
= 12138 17
imp 12139 89
imp 476 12140
imp 12141 89
imp 12142 89
imp 11596 12143
imp 12144 89
imp 12145 89
imp 11297 12146
imp 12147 89
imp 12148 89
imp 12137 12149
imp 12150 89
imp 12151 89
all 12152
imp 12153 89
imp 12154 89
all 12155
imp 12156 89
imp 12157 89
all 12158
imp 12159 89
imp 12160 89
all 12161
imp 12162 89
imp 12136 12163
imp 12164 89
imp 12132 12165
imp 12166 89
imp 12126 12167
imp 12099 12168
imp 12065 12169
+ 372 17
= 12171 273
imp 1536 1879
imp 1606 1927
imp 12174 89
imp 12175 89
imp 1571 12176
imp 12177 89
imp 12178 89
imp 1544 12179
imp 12180 89
imp 12181 89
all 12182
imp 12183 89
imp 12184 89
all 12185
imp 12186 89
imp 12187 89
all 12188
imp 12189 89
imp 12190 89
all 12191
imp 12192 89
imp 1542 12193
imp 12194 89
imp 12173 12195
imp 12196 89
= 1532 449
imp 12198 89
all 12199
imp 12200 89
imp 12201 191
+ 1478 112
= 12203 795
= 411 11272
imp 12205 89
all 12206
imp 12207 89
+ 11277 127
= 17 12209
imp 12210 89
all 12211
imp 12212 89
imp 12213 89
imp 12208 12214
imp 12215 89
imp 12216 89
imp 11269 12217
imp 12218 89
imp 12219 89
imp 328 12220
imp 12221 89
imp 12222 89
all 12223
imp 12224 89
imp 12225 89
all 12226
imp 12227 89
imp 12228 2001
imp 12229 89
imp 12230 89
imp 1571 12231
imp 12232 89
imp 12233 89
imp 12204 12234
imp 12235 89
imp 12236 89
all 12237
imp 12238 89
imp 12239 89
all 12240
imp 12241 89
imp 12242 89
all 12243
imp 12244 89
imp 12245 89
all 12246
imp 12247 89
imp 9450 12248
imp 12249 89
imp 12202 12250
imp 12251 89
= 11621 449
imp 12253 89
all 12254
imp 12255 89
imp 12256 216
= 8382 838
imp 12258 89
all 12259
imp 12260 89
= 12203 1894
imp 12228 2075
imp 12263 89
imp 12264 89
imp 11666 12265
imp 12266 89
imp 12267 89
imp 12262 12268
imp 12269 89
imp 12270 89
all 12271
imp 12272 89
imp 12273 89
all 12274
imp 12275 89
imp 12276 89
all 12277
imp 12278 89
imp 12279 89
all 12280
imp 12281 89
imp 12261 12282
imp 12283 89
imp 12257 12284
imp 12285 89
imp 12252 12286
imp 12197 12287
imp 12172 12288
all 12289
+ 449 17
= 12291 288
= 7392 288
imp 12293 89
all 12294
imp 12295 89
imp 12296 1879
= 2617 277
imp 12298 89
all 12299
imp 12300 89
= 2622 311
imp 2634 1927
imp 12303 89
imp 12304 89
imp 9264 12305
imp 12306 89
imp 12307 89
imp 12302 12308
imp 12309 89
imp 12310 89
all 12311
imp 12312 89
imp 12313 89
all 12314
imp 12315 89
imp 12316 89
all 12317
imp 12318 89
imp 12319 89
all 12320
imp 12321 89
imp 12301 12322
imp 12323 89
imp 12297 12324
imp 12325 89
= 7392 838
imp 12327 89
all 12328
imp 12329 89
imp 12330 191
+ 1894 112
= 12332 311
= 411 11641
imp 12334 89
all 12335
imp 12336 89
+ 11646 127
= 17 12338
imp 12339 89
all 12340
imp 12341 89
imp 12342 89
imp 12337 12343
imp 12344 89
imp 12345 89
imp 11638 12346
imp 12347 89
imp 12348 89
imp 328 12349
imp 12350 89
imp 12351 89
all 12352
imp 12353 89
imp 12354 89
all 12355
imp 12356 89
imp 12357 2001
imp 12358 89
imp 12359 89
imp 9264 12360
imp 12361 89
imp 12362 89
imp 12333 12363
imp 12364 89
imp 12365 89
all 12366
imp 12367 89
imp 12368 89
all 12369
imp 12370 89
imp 12371 89
all 12372
imp 12373 89
imp 12374 89
all 12375
imp 12376 89
imp 9359 12377
imp 12378 89
imp 12331 12379
imp 12380 89
= 11756 838
imp 12382 89
all 12383
imp 12384 89
imp 12385 216
= 1532 672
imp 12387 89
all 12388
imp 12389 89
= 12332 527
imp 12357 2075
imp 12392 89
imp 12393 89
imp 11801 12394
imp 12395 89
imp 12396 89
imp 12391 12397
imp 12398 89
imp 12399 89
all 12400
imp 12401 89
imp 12402 89
all 12403
imp 12404 89
imp 12405 89
all 12406
imp 12407 89
imp 12408 89
all 12409
imp 12410 89
imp 12390 12411
imp 12412 89
imp 12386 12413
imp 12414 89
imp 12381 12415
imp 12326 12416
imp 12292 12417
all 12418
all 12419
= 1873 277
= 7841 127
imp 12422 89
all 12423
imp 12424 89
imp 12425 1879
= 128 830
imp 12427 89
all 12428
imp 12429 89
= 1885 290
imp 8045 1930
imp 12432 89
imp 12433 89
imp 12431 12434
imp 12435 89
imp 12436 89
all 12437
imp 12438 89
imp 12439 89
all 12440
imp 12441 89
imp 12442 89
all 12443
imp 12444 89
imp 12445 89
all 12446
imp 12447 89
imp 12430 12448
imp 12449 89
imp 12426 12450
imp 12451 89
= 7841 410
imp 12453 89
all 12454
imp 12455 89
imp 12456 191
= 411 830
imp 12458 89
all 12459
imp 12460 89
= 1961 290
imp 8045 2004
imp 12463 89
imp 12464 89
imp 12462 12465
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
imp 12476 89
all 12477
imp 12478 89
imp 12461 12479
imp 12480 89
imp 12457 12481
imp 12482 89
+ 2304 1
= 12484 410
imp 12485 89
all 12486
imp 12487 89
imp 12488 216
= 411 1478
imp 12490 89
all 12491
imp 12492 89
= 1961 1579
= 169 563
imp 12495 89
all 12496
imp 12497 89
imp 12498 368
all 12499
all 12500
s 3121
* 12502 5
s 12503
= 373 12504
imp 12505 89
all 12506
imp 12507 89
* 1 12504
+ 12509 263
= 17 12510
imp 12511 89
all 12512
imp 12513 89
imp 12514 89
imp 12508 12515
imp 12516 89
imp 12517 89
imp 12501 12518
imp 12519 89
imp 12520 89
imp 328 12521
imp 12522 89
imp 12523 89
all 12524
imp 12525 89
imp 12526 89
all 12527
imp 12528 89
imp 12529 2078
imp 12530 89
imp 12531 89
imp 12494 12532
imp 12533 89
imp 12534 89
all 12535
imp 12536 89
imp 12537 89
all 12538
imp 12539 89
imp 12540 89
all 12541
imp 12542 89
imp 12543 89
all 12544
imp 12545 89
imp 12493 12546
imp 12547 89
imp 12489 12548
imp 12549 89
imp 12483 12550
imp 12452 12551
imp 12421 12552
all 12553
all 12554
all 12555
spec 2106 127 3844
spec 12556 112 12557
spec 12420 1 12558
spec 12290 17 12559
spec 12170 5 12560
mp 2291 12561 3844
mp 12063 12562 3844
mp 12041 12563 3844
mp 12016 3844 12564
intro 12565
gen 12566
mp 2293 11991 12567
intro 12568
dne 12569
mp 2414 3844 12570
intro 12571
imp 2031 191
imp 2068 2004
imp 12574 89
imp 12575 89
imp 2033 12576
imp 12577 89
imp 12578 89
all 12579
imp 12580 89
imp 12581 89
all 12582
imp 12583 89
imp 12584 89
all 12585
imp 12586 89
imp 12587 89
all 12588
imp 12589 89
imp 1221 12590
imp 12591 89
imp 12573 12592
imp 12593 89
= 1 18
= 13 51
= 448 112
imp 12597 89
all 12598
imp 12599 89
imp 12600 1649
= 113 112
imp 12602 89
all 12603
imp 12604 89
= 2154 273
imp 2203 1706
imp 12607 89
imp 12608 89
imp 1505 12609
imp 12610 89
imp 12611 89
imp 12606 12612
imp 12613 89
imp 12614 89
all 12615
imp 12616 89
imp 12617 89
all 12618
imp 12619 89
imp 12620 89
all 12621
imp 12622 89
imp 12623 89
all 12624
imp 12625 89
imp 12605 12626
imp 12627 89
imp 12601 12628
imp 12629 89
imp 12600 1879
imp 1505 2206
imp 12632 89
imp 12633 89
imp 12606 12634
imp 12635 89
imp 12636 89
all 12637
imp 12638 89
imp 12639 89
all 12640
imp 12641 89
imp 12642 89
all 12643
imp 12644 89
imp 12645 89
all 12646
imp 12647 89
imp 12605 12648
imp 12649 89
imp 12631 12650
imp 12651 89
= 411 127
imp 12653 89
all 12654
imp 12655 89
imp 12656 511
= 128 127
imp 12658 89
all 12659
imp 12660 89
= 1885 288
imp 2179 11437
imp 12663 89
imp 12664 89
imp 12662 12665
imp 12666 89
imp 12667 89
all 12668
imp 12669 89
imp 12670 89
all 12671
imp 12672 89
imp 12673 89
all 12674
imp 12675 89
imp 12676 89
all 12677
imp 12678 89
imp 12661 12679
imp 12680 89
imp 12657 12681
imp 12682 89
imp 12656 191
imp 2179 8419
imp 12685 89
imp 12686 89
imp 12662 12687
imp 12688 89
imp 12689 89
all 12690
imp 12691 89
imp 12692 89
all 12693
imp 12694 89
imp 12695 89
all 12696
imp 12697 89
imp 12698 89
all 12699
imp 12700 89
imp 12661 12701
imp 12702 89
imp 12684 12703
imp 12704 89
imp 12705 10341
imp 12683 12706
= 373 263
imp 12708 89
all 12709
imp 12710 89
imp 12711 1879
= 8206 263
imp 12713 89
all 12714
imp 12715 89
= 11261 277
imp 554 11544
imp 12718 89
imp 12719 89
imp 12717 12720
imp 12721 89
imp 12722 89
all 12723
imp 12724 89
imp 12725 89
all 12726
imp 12727 89
imp 12728 89
all 12729
imp 12730 89
imp 12731 89
all 12732
imp 12733 89
imp 12716 12734
imp 12735 89
imp 12712 12736
imp 12737 89
imp 12711 191
imp 554 11311
imp 12740 89
imp 12741 89
imp 12717 12742
imp 12743 89
imp 12744 89
all 12745
imp 12746 89
imp 12747 89
all 12748
imp 12749 89
imp 12750 89
all 12751
imp 12752 89
imp 12753 89
all 12754
imp 12755 89
imp 12716 12756
imp 12757 89
imp 12739 12758
imp 12759 89
imp 12760 104
imp 12738 12761
all 12762
= 8382 112
imp 12764 89
all 12765
imp 12766 89
imp 12767 1879
= 113 273
imp 12769 89
all 12770
imp 12771 89
= 2154 830
imp 8416 2206
imp 12774 89
imp 12775 89
imp 12773 12776
imp 12777 89
imp 12778 89
all 12779
imp 12780 89
imp 12781 89
all 12782
imp 12783 89
imp 12784 89
all 12785
imp 12786 89
imp 12787 89
all 12788
imp 12789 89
imp 12772 12790
imp 12791 89
imp 12768 12792
imp 12793 89
imp 12767 191
imp 8416 2231
imp 12796 89
imp 12797 89
imp 12773 12798
imp 12799 89
imp 12800 89
all 12801
imp 12802 89
imp 12803 89
all 12804
imp 12805 89
imp 12806 89
all 12807
imp 12808 89
imp 12809 89
all 12810
imp 12811 89
imp 12772 12812
imp 12813 89
imp 12795 12814
imp 12815 89
imp 12816 104
imp 12794 12817
all 12818
all 12819
spec 2257 17 3844
spec 12820 17 12821
spec 12763 5 12822
spec 12707 51 12823
= 7 127
imp 12825 89
all 12826
imp 12827 89
imp 12828 511
= 1885 127
imp 1676 11437
imp 12831 89
imp 12832 89
imp 12830 12833
imp 12834 89
imp 12835 89
all 12836
imp 12837 89
imp 12838 89
all 12839
imp 12840 89
imp 12841 89
all 12842
imp 12843 89
imp 12844 89
all 12845
imp 12846 89
imp 1289 12847
imp 12848 89
imp 12829 12849
imp 12850 89
subst 12851 112 17 3844 3844
mp 12652 12824 12852
spec 2284 17 3844
mp 12630 12853 12854
subst 10379 5 51 12855 10381
= 231 51
imp 2025 191
imp 1955 12858
imp 11246 191
imp 11223 12860
all 12861
spec 2143 112 3844
spec 12862 168 12863
spec 12859 1 12864
= 7 410
imp 12866 89
all 12867
imp 12868 89
subst 11403 112 17 3844 11405
spec 92 168 3844
subst 12869 17 112 12870 12871
mp 2289 12865 12872
mp 2355 12873 3844
subst 7388 1 0 12874 7390
subst 12857 0 1 12875 10782
subst 12596 51 5 12856 12876
refl 8
law 12878
subst 12595 8 51 12877 12879
imp 12869 1649
= 1961 127
imp 1997 1706
imp 12883 89
imp 12884 89
imp 1676 12885
imp 12886 89
imp 12887 89
imp 12882 12888
imp 12889 89
imp 12890 89
all 12891
imp 12892 89
imp 12893 89
all 12894
imp 12895 89
imp 12896 89
all 12897
imp 12898 89
imp 12899 89
all 12900
imp 12901 89
imp 7269 12902
imp 12903 89
imp 12881 12904
imp 12905 89
= 256 193
refl 168
law 12908
subst 12907 17 112 12870 12909
spec 2284 168 3844
subst 12906 168 256 12910 12911
subst 12594 51 8 12880 12912
mp 2414 3844 12913
intro 12914
mp 11963 12572 12915
intro 12916
dne 12917
mp 2414 3844 12918
intro 12919
= 13 0
imp 1878 191
imp 554 8419
imp 12923 89
imp 12924 89
imp 1886 12925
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
imp 1884 12939
imp 12940 89
imp 12922 12941
imp 12942 89
imp 12943 191
imp 1878 12944
spec 12862 17 12863
spec 12945 5 12946
mp 2148 12947 3844
mp 2227 12948 3844
subst 10379 5 0 12949 10381
= 2 0
= 113 256
imp 12952 89
all 12953
imp 12954 89
imp 1289 11975
imp 1878 12956
= 8382 5
imp 12958 89
all 12959
imp 12960 89
imp 108 12961
imp 11223 12962
all 12963
spec 125 256 3844
spec 12964 17 12965
spec 12957 168 12966
mp 2148 12967 3844
spec 102 17 3844
mp 12955 12968 12969
mp 2289 12865 12970
mp 2355 12971 3844
subst 7388 1 0 12972 7390
add0 0
law 12974
subst 12951 0 1 12973 12975
subst 12921 0 5 12950 12976
subst 12595 8 0 12977 12879
= 2027 5
imp 12979 89
all 12980
imp 12981 89
imp 12982 791
= 8 372
imp 12984 89
all 12985
imp 12986 89
= 793 672
imp 2068 874
imp 12989 89
imp 12990 89
imp 12988 12991
imp 12992 89
imp 12993 89
all 12994
imp 12995 89
imp 12996 89
all 12997
imp 12998 89
imp 12999 89
all 13000
imp 13001 89
imp 13002 89
all 13003
imp 13004 89
imp 12987 13005
imp 13006 89
imp 12983 13007
imp 13008 89
imp 12982 13009
spec 897 256 3844
spec 13010 168 13011
= 2027 6
imp 13013 89
all 13014
imp 13015 89
imp 11975 13016
spec 175 256 3844
spec 13017 17 13018
mp 2148 13019 3844
mp 2360 13012 13020
subst 12594 0 8 12978 13021
mp 2414 3844 13022
intro 13023
mp 11961 12920 13024
intro 13025
dne 13026
intro 13027
intro 13028
gen 13029
gen 13030
gen 13031
gen 13032
mp 2420 11960 13033
intro 13034
spec 1467 1 3844
imp 10843 1649
= 25 17
imp 13038 89
all 13039
imp 13040 89
= 1469 263
imp 1529 1706
imp 13043 89
imp 13044 89
imp 829 13045
imp 13046 89
imp 13047 89
imp 13042 13048
imp 13049 89
imp 13050 89
all 13051
imp 13052 89
imp 13053 89
all 13054
imp 13055 89
imp 13056 89
all 13057
imp 13058 89
imp 13059 89
all 13060
imp 13061 89
imp 13041 13062
imp 13063 89
imp 13037 13064
imp 13065 89
* 52 51
= 13067 1
+ 5 0
= 13069 5
+ 17 0
= 13071 17
= 1701 5
imp 13073 12630
imp 1759 13074
imp 1855 13075
imp 1855 13076
imp 13072 13077
+ 112 0
= 13079 112
imp 4768 89
imp 447 13081
imp 13082 89
imp 13083 89
imp 328 13084
imp 13085 89
imp 13086 89
all 13087
imp 13088 89
imp 13089 89
all 13090
imp 13091 89
= 411 451
imp 13093 89
all 13094
imp 13095 89
+ 456 127
= 17 13097
imp 13098 89
all 13099
imp 13100 89
imp 13101 89
imp 13096 13102
imp 13103 89
imp 13104 89
imp 447 13105
imp 13106 89
imp 13107 89
imp 328 13108
imp 13109 89
imp 13110 89
all 13111
imp 13112 89
imp 13113 89
all 13114
imp 13115 89
imp 12656 1649
imp 1921 1706
imp 13118 89
imp 13119 89
imp 2179 13120
imp 13121 89
imp 13122 89
imp 12662 13123
imp 13124 89
imp 13125 89
all 13126
imp 13127 89
imp 13128 89
all 13129
imp 13130 89
imp 13131 89
all 13132
imp 13133 89
imp 13134 89
all 13135
imp 13136 89
imp 12661 13137
imp 13138 89
imp 13117 13139
imp 13140 89
imp 1702 13141
imp 1759 13142
imp 13116 13143
imp 13092 13144
imp 13080 13145
all 13146
+ 127 0
= 13148 127
imp 12711 1649
imp 11308 1706
imp 13151 89
imp 13152 89
imp 554 13153
imp 13154 89
imp 13155 89
imp 12717 13156
imp 13157 89
imp 13158 89
all 13159
imp 13160 89
imp 13161 89
all 13162
imp 13163 89
imp 13164 89
all 13165
imp 13166 89
imp 13167 89
all 13168
imp 13169 89
imp 12716 13170
imp 13171 89
imp 13150 13172
imp 13173 89
imp 1702 13174
imp 1759 13175
imp 865 13176
imp 1676 13177
imp 13149 13178
all 13179
all 13180
= 8382 273
imp 13182 89
all 13183
imp 13184 89
imp 13185 1649
= 1538 273
imp 13187 89
all 13188
imp 13189 89
= 1543 830
imp 1606 1706
imp 13192 89
imp 13193 89
imp 8416 13194
imp 13195 89
imp 13196 89
imp 13191 13197
imp 13198 89
imp 13199 89
all 13200
imp 13201 89
imp 13202 89
all 13203
imp 13204 89
imp 13205 89
all 13206
imp 13207 89
imp 13208 89
all 13209
imp 13210 89
imp 13190 13211
imp 13212 89
imp 13186 13213
imp 13214 89
imp 1702 13215
imp 476 13216
imp 1529 13217
imp 829 13218
imp 13042 13219
all 13220
all 13221
all 13222
= 1532 288
imp 13224 89
all 13225
imp 13226 89
imp 13227 298
= 2617 288
imp 13229 89
all 13230
imp 13231 89
= 2622 795
imp 2634 1612
imp 13234 89
imp 13235 89
imp 1571 13236
imp 13237 89
imp 13238 89
imp 13233 13239
imp 13240 89
imp 13241 89
all 13242
imp 13243 89
imp 13244 89
all 13245
imp 13246 89
imp 13247 89
all 13248
imp 13249 89
imp 13250 89
all 13251
imp 13252 89
imp 13232 13253
imp 13254 89
imp 13228 13255
imp 13256 89
imp 1531 13257
imp 476 13258
imp 2203 13259
imp 1505 13260
imp 12606 13261
all 13262
all 13263
all 13264
all 13265
= 7392 273
imp 13267 89
all 13268
imp 13269 89
imp 13270 298
= 1538 277
imp 13272 89
all 13273
imp 13274 89
= 1543 311
imp 9264 1615
imp 13277 89
imp 13278 89
imp 13276 13279
imp 13280 89
imp 13281 89
all 13282
imp 13283 89
imp 13284 89
all 13285
imp 13286 89
imp 13287 89
all 13288
imp 13289 89
imp 13290 89
all 13291
imp 13292 89
imp 13275 13293
imp 13294 89
imp 13271 13295
imp 13296 89
imp 1531 13297
imp 476 13298
imp 1529 13299
imp 2179 13300
imp 8624 13301
all 13302
all 13303
all 13304
all 13305
all 13306
spec 1647 5 3844
spec 13307 5 13308
spec 13266 51 13309
spec 13223 0 13310
spec 13181 1 13311
spec 13147 1 13312
spec 13078 51 13313
add0 5
law 13315
mp 13070 13314 13316
mp 1423 13317 3844
mp 1423 13318 3844
mp 917 13319 3844
* 5 51
* 13321 51
= 13322 1
spec 53 1 3844
= 13322 52
refl 13067
law 13326
subst 13325 52 1 13324 13327
subst 13323 52 1 13324 13328
mp 13068 13320 13329
mp 13066 3844 13330
intro 13331
gen 13332
mp 1466 13036 13333
intro 13334
dne 13335
gen 13336
mp 2285 13035 13337
intro 13338
= 448 804
imp 13340 89
all 13341
imp 13342 89
+ 809 112
= 17 13344
imp 13345 89
all 13346
imp 13347 89
imp 13348 89
imp 13343 13349
imp 13350 89
imp 13351 89
imp 802 13352
imp 13353 89
imp 13354 89
imp 328 13355
imp 13356 89
imp 13357 89
all 13358
imp 13359 89
imp 13360 89
all 13361
imp 13362 89
imp 13363 89
all 13364
spec 1467 127 3844
= 127 112
imp 476 89
all 13368
spec 1467 17 3844
= 263 127
= 69 193
imp 13372 89
all 13373
= 59 0
imp 13375 89
spec 198 59 3844
= 0 59
imp 925 11031
spec 189 0 3844
spec 13379 59 13380
= 231 148
imp 13382 89
all 13383
imp 13384 89
imp 925 13385
imp 1152 13386
spec 932 5 3844
spec 13387 1 13388
= 448 1896
imp 13390 89
all 13391
imp 13392 89
+ 1901 112
= 17 13394
imp 13395 89
all 13396
imp 13397 89
imp 13398 89
imp 13393 13399
imp 13400 89
imp 13401 89
imp 1893 13402
imp 13403 89
imp 13404 89
imp 328 13405
imp 13406 89
imp 13407 89
all 13408
imp 13409 89
imp 13410 89
all 13411
imp 13412 89
imp 13413 925
spec 2109 273 3844
spec 13414 5 13415
mp 2203 13416 3844
mp 921 13389 13417
imp 837 8798
imp 13419 89
imp 13420 89
imp 328 13421
imp 13422 89
imp 13423 89
all 13424
imp 13425 89
imp 13426 89
all 13427
imp 13428 89
imp 13429 925
spec 2109 112 3844
spec 13430 1 13431
mp 476 13432 3844
mp 925 13418 13433
mp 929 13381 13434
= 1 69
refl 59
law 13437
subst 13436 59 0 3844 13438
mp 13378 13435 13439
intro 13440
mp 13376 13377 13441
= 273 263
* 273 193
* 263 193
= 13444 13445
* 288 193
= 13447 13444
= 288 273
imp 13448 13449
* 277 193
= 13451 221
= 277 5
imp 13452 13453
all 13454
spec 229 273 3844
spec 13455 263 13456
spec 13450 1 13457
* 288 1
* 273 1
= 13459 13460
* 288 688
= 13462 1
* 69 273
* 263 69
* 688 288
= 13466 1
= 127 1
* 69 263
* 688 273
= 13470 1
* 17 263
* 5 13472
* 273 688
= 1 13474
= 13474 1
* 5 17
* 263 13477
* 17 112
* 273 13479
= 13480 1
* 263 17
* 5 13482
* 273 112
* 17 13484
= 13485 70
* 1 273
= 13460 13487
spec 66 263 3844
spec 13488 17 13489
refl 13483
law 13491
subst 13486 13482 13472 13490 13492
* 2426 17
* 17 273
* 13495 1
* 17 13460
= 13496 13497
* 148 1
* 112 59
= 13499 13500
all 13501
spec 86 5 3844
spec 13502 263 13503
spec 13498 17 13504
* 263 5
* 13506 17
* 9289 112
* 1 112
= 13508 13509
spec 13488 5 13489
refl 13507
law 13512
subst 13510 13506 2426 13511 13513
= 1 13508
* 9289 1
* 273 70
= 13516 13517
* 288 5
* 13519 1
* 288 59
= 13520 13521
all 13522
spec 86 263 3844
spec 13523 5 13524
spec 13518 17 13525
subst 13515 13507 13478 13526 13513
subst 13481 13507 13494 13514 13527
subst 13481 13494 13483 13505 13528
subst 13481 13483 13473 13493 13529
= 13474 13460
= 934 13509
spec 66 17 3844
spec 13532 5 13533
refl 13465
law 13535
subst 13531 69 13477 13534 13536
subst 13476 13478 13473 13530 13537
subst 13475 13465 13473 13538 13536
* 13477 263
* 13479 1
* 17 934
= 13541 13542
spec 13502 17 13503
spec 13543 263 13544
= 13470 13487
refl 13469
law 13547
subst 13546 69 13477 13534 13548
subst 13471 13540 13473 13545 13549
subst 13471 13473 13465 13539 13550
= 1 13470
= 8382 529
imp 13553 89
all 13554
imp 13555 89
+ 534 273
= 17 13557
imp 13558 89
all 13559
imp 13560 89
imp 13561 89
imp 13556 13562
imp 13563 89
imp 13564 89
imp 526 13565
imp 13566 89
imp 13567 89
imp 328 13568
imp 13569 89
imp 13570 89
all 13571
imp 13572 89
imp 13573 89
all 13574
imp 13575 89
= 289 277
= 7841 277
imp 13578 89
all 13579
imp 13580 89
imp 13581 7795
= 282 830
imp 13583 89
all 13584
imp 13585 89
= 312 290
imp 440 9331
imp 13588 89
imp 13589 89
imp 8045 13590
imp 13591 89
imp 13592 89
imp 13587 13593
imp 13594 89
imp 13595 89
all 13596
imp 13597 89
imp 13598 89
all 13599
imp 13600 89
imp 13601 89
all 13602
imp 13603 89
imp 13604 89
all 13605
imp 13606 89
imp 13586 13607
imp 13608 89
imp 13582 13609
imp 13610 89
= 2548 830
imp 13612 89
all 13613
imp 13614 89
imp 13615 9199
= 3107 795
imp 13617 89
all 13618
imp 13619 89
= 3112 283
imp 3148 9206
imp 13622 89
imp 13623 89
imp 2590 13624
imp 13625 89
imp 13626 89
imp 13621 13627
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
imp 13638 89
all 13639
imp 13640 89
imp 13620 13641
imp 13642 89
imp 13616 13643
imp 13644 89
+ 277 263
= 13646 830
= 1532 1581
imp 13648 89
all 13649
imp 13650 89
+ 1586 288
= 17 13652
imp 13653 89
all 13654
imp 13655 89
imp 13656 89
imp 13651 13657
imp 13658 89
imp 13659 89
imp 1578 13660
imp 13661 89
imp 13662 89
imp 328 13663
imp 13664 89
imp 13665 89
all 13666
imp 13667 89
imp 13668 89
all 13669
imp 13670 89
* 934 273
= 13672 127
imp 13363 13673
imp 13576 13674
imp 13671 13675
imp 13647 13676
imp 13645 13677
= 3050 795
imp 13679 89
all 13680
imp 13681 89
imp 13682 9194
= 2539 311
imp 13684 89
all 13685
imp 13686 89
= 4803 412
* 59 311
= 13689 17
imp 13690 89
imp 476 13691
imp 13692 89
imp 13693 89
imp 4815 13694
imp 13695 89
imp 13696 89
imp 3080 13697
imp 13698 89
imp 13699 89
imp 13688 13700
imp 13701 89
imp 13702 89
all 13703
imp 13704 89
imp 13705 89
all 13706
imp 13707 89
imp 13708 89
all 13709
imp 13710 89
imp 13711 89
all 13712
imp 13713 89
imp 13687 13714
imp 13715 89
imp 13683 13716
imp 13717 89
+ 830 273
= 13719 795
= 7392 646
imp 13721 89
all 13722
imp 13723 89
+ 651 277
= 17 13725
imp 13726 89
all 13727
imp 13728 89
imp 13729 89
imp 13724 13730
imp 13731 89
imp 13732 89
imp 1547 13733
imp 13734 89
imp 13735 89
imp 328 13736
imp 13737 89
imp 13738 89
all 13739
imp 13740 89
imp 13741 89
all 13742
imp 13743 89
= 448 1480
imp 13745 89
all 13746
imp 13747 89
+ 1485 112
= 17 13749
imp 13750 89
all 13751
imp 13752 89
imp 13753 89
imp 13748 13754
imp 13755 89
imp 13756 89
imp 1477 13757
imp 13758 89
imp 13759 89
imp 328 13760
imp 13761 89
imp 13762 89
all 13763
imp 13764 89
imp 13765 89
all 13766
imp 13767 89
= 477 263
imp 13768 13769
imp 1606 13770
imp 13744 13771
imp 13720 13772
imp 13718 13773
all 13774
= 4163 311
imp 13776 89
all 13777
imp 13778 89
imp 13779 9123
= 513 290
imp 13781 89
all 13782
imp 13783 89
= 518 621
* 59 290
= 13786 17
imp 13787 89
imp 476 13788
imp 13789 89
imp 13790 89
imp 590 13791
imp 13792 89
imp 13793 89
imp 4193 13794
imp 13795 89
imp 13796 89
imp 13785 13797
imp 13798 89
imp 13799 89
all 13800
imp 13801 89
imp 13802 89
all 13803
imp 13804 89
imp 13805 89
all 13806
imp 13807 89
imp 13808 89
all 13809
imp 13810 89
imp 13784 13811
imp 13812 89
imp 13780 13813
imp 13814 89
+ 795 288
= 13816 311
imp 13413 1608
imp 2634 13818
imp 9264 13819
imp 13817 13820
imp 13815 13821
all 13822
all 13823
= 304 290
imp 13825 89
all 13826
imp 13827 89
= 830 0
imp 13828 13829
= 3669 283
imp 13831 89
all 13832
imp 13833 89
= 3674 313
* 59 283
= 13836 17
imp 13837 89
imp 476 13838
imp 13839 89
imp 13840 89
imp 3710 13841
imp 13842 89
imp 13843 89
imp 402 13844
imp 13845 89
imp 13846 89
imp 13835 13847
imp 13848 89
imp 13849 89
all 13850
imp 13851 89
imp 13852 89
all 13853
imp 13854 89
imp 13855 89
all 13856
imp 13857 89
imp 13858 89
all 13859
imp 13860 89
imp 13834 13861
imp 13862 89
imp 13830 13863
imp 13864 89
imp 476 9327
imp 440 13866
imp 8045 13867
imp 13587 13868
imp 13865 13869
all 13870
all 13871
all 13872
= 3612 283
imp 13874 89
all 13875
imp 13876 89
imp 13877 298
= 293 412
imp 13879 89
all 13880
imp 13881 89
= 3410 562
imp 3435 1612
imp 13884 89
imp 13885 89
imp 3642 13886
imp 13887 89
imp 13888 89
imp 13883 13889
imp 13890 89
imp 13891 89
all 13892
imp 13893 89
imp 13894 89
all 13895
imp 13896 89
imp 13897 89
all 13898
imp 13899 89
imp 13900 89
all 13901
imp 13902 89
imp 13882 13903
imp 13904 89
imp 13878 13905
imp 13906 89
imp 3148 1861
imp 2590 13908
imp 13621 13909
imp 13907 13910
all 13911
all 13912
all 13913
all 13914
= 3337 273
imp 13916 89
all 13917
imp 13918 89
imp 13919 298
= 1538 621
imp 13921 89
all 13922
imp 13923 89
= 1543 2555
imp 3379 1615
imp 13926 89
imp 13927 89
imp 13925 13928
imp 13929 89
imp 13930 89
all 13931
imp 13932 89
imp 13933 89
all 13934
imp 13935 89
imp 13936 89
all 13937
imp 13938 89
imp 13939 89
all 13940
imp 13941 89
imp 13924 13942
imp 13943 89
imp 13920 13944
imp 13945 89
= 1469 412
imp 3080 1862
imp 13947 13948
imp 13946 13949
all 13950
all 13951
all 13952
all 13953
all 13954
spec 1871 277 3844
spec 13955 288 13956
spec 13915 263 13957
spec 13873 127 13958
spec 13824 112 13959
spec 13775 17 13960
spec 13678 5 13961
mp 13611 13962 3844
mp 13577 13963 3844
mp 13576 13964 3844
mp 2179 13965 3844
mp 865 13966 3844
subst 13552 13469 112 13967 13548
subst 13468 13469 13465 13551 13968
imp 13581 9199
imp 440 9206
imp 13971 89
imp 13972 89
imp 8045 13973
imp 13974 89
imp 13975 89
imp 13587 13976
imp 13977 89
imp 13978 89
all 13979
imp 13980 89
imp 13981 89
all 13982
imp 13983 89
imp 13984 89
all 13985
imp 13986 89
imp 13987 89
all 13988
imp 13989 89
imp 13586 13990
imp 13991 89
imp 13970 13992
imp 13993 89
imp 13615 9194
imp 3148 13694
imp 13996 89
imp 13997 89
imp 2590 13998
imp 13999 89
imp 14000 89
imp 13621 14001
imp 14002 89
imp 14003 89
all 14004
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
imp 13620 14015
imp 14016 89
imp 13995 14017
imp 14018 89
* 934 288
= 14020 127
imp 13363 14021
imp 13576 14022
imp 13671 14023
imp 13647 14024
imp 14019 14025
imp 13682 9123
imp 4815 13791
imp 14028 89
imp 14029 89
imp 3080 14030
imp 14031 89
imp 14032 89
imp 13688 14033
imp 14034 89
imp 14035 89
all 14036
imp 14037 89
imp 14038 89
all 14039
imp 14040 89
imp 14041 89
all 14042
imp 14043 89
imp 14044 89
all 14045
imp 14046 89
imp 13687 14047
imp 14048 89
imp 14027 14049
imp 14050 89
= 1607 263
imp 13768 14052
imp 1606 14053
imp 13744 14054
imp 13720 14055
imp 14051 14056
all 14057
imp 13779 13829
imp 590 13841
imp 14060 89
imp 14061 89
imp 4193 14062
imp 14063 89
imp 14064 89
imp 13785 14065
imp 14066 89
imp 14067 89
all 14068
imp 14069 89
imp 14070 89
all 14071
imp 14072 89
imp 14073 89
all 14074
imp 14075 89
imp 14076 89
all 14077
imp 14078 89
imp 13784 14079
imp 14080 89
imp 14059 14081
imp 14082 89
imp 13413 9327
imp 2634 14084
imp 9264 14085
imp 13817 14086
imp 14083 14087
all 14088
all 14089
= 795 0
imp 13828 14091
* 59 412
= 14093 17
imp 14094 89
imp 476 14095
imp 14096 89
imp 14097 89
imp 3710 14098
imp 14099 89
imp 14100 89
imp 402 14101
imp 14102 89
imp 14103 89
imp 13835 14104
imp 14105 89
imp 14106 89
all 14107
imp 14108 89
imp 14109 89
all 14110
imp 14111 89
imp 14112 89
all 14113
imp 14114 89
imp 14115 89
all 14116
imp 14117 89
imp 13834 14118
imp 14119 89
imp 14092 14120
imp 14121 89
imp 476 9202
imp 440 14123
imp 8045 14124
imp 13587 14125
imp 14122 14126
all 14127
all 14128
all 14129
spec 13915 273 13957
spec 14130 127 14131
spec 14090 112 14132
spec 14058 17 14133
spec 14026 5 14134
mp 13994 14135 3844
mp 13577 14136 3844
mp 13576 14137 3844
mp 2179 14138 3844
mp 865 14139 3844
subst 13467 112 13465 13969 14140
* 5 13495
= 1 13466
* 13477 273
spec 13543 273 13544
* 1 288
= 13466 14146
refl 13464
law 14148
subst 14147 69 13477 13534 14149
subst 13467 14144 14142 14145 14150
subst 14143 13464 14142 14151 14149
* 273 13477
* 288 13479
= 14154 1
* 5 9289
* 288 112
* 17 14157
= 14158 70
= 13459 14146
spec 66 273 3844
spec 14160 17 14161
refl 14156
law 14163
subst 14159 9289 13495 14162 14164
* 9626 17
* 17 288
* 14167 1
* 17 13459
= 14168 14169
spec 13502 273 13503
spec 14170 17 14171
* 273 5
* 14173 17
* 288 17
* 14175 112
= 14176 13509
spec 14160 5 14161
refl 14174
law 14179
subst 14177 14173 9626 14178 14180
= 1 14176
* 14175 1
* 288 70
= 14183 14184
* 277 5
* 14186 1
* 277 59
= 14187 14188
all 14189
spec 86 273 3844
spec 14190 5 14191
spec 14185 17 14192
subst 14182 14174 14153 14193 14180
subst 14155 14174 14166 14181 14194
subst 14155 14166 14156 14172 14195
subst 14155 14156 14142 14165 14196
= 13462 13459
* 273 69
refl 14199
law 14200
subst 14198 69 13477 13534 14201
subst 13463 14153 14142 14197 14202
subst 13463 14142 13464 14152 14203
subst 13463 13464 13465 14141 14204
subst 13461 69 193 3844 14205
mp 13446 13458 14206
mp 13443 3844 14207
intro 14208
gen 14209
mp 13374 13442 14210
intro 14211
dne 14212
mp 13371 3844 14213
intro 14214
gen 14215
mp 13369 13370 14216
intro 14217
dne 14218
mp 13367 3844 14219
intro 14220
gen 14221
mp 13365 13366 14222
intro 14223
dne 14224
mp 11962 3844 14225
intro 14226
gen 14227
mp 13365 13366 14228
intro 14229
dne 14230
mp 37 3844 14231
intro 14232
gen 14233
mp 2152 11983 14234
intro 14235
dne 14236
mp 104 3844 14237
intro 14238
spec 12945 1 12946
mp 2148 14240 3844
mp 2252 14241 3844
subst 7388 1 0 14242 7390
subst 10341 0 1 14243 12949
mp 104 3844 14244
intro 14245
mp 11961 14239 14246
intro 14247
dne 14248
intro 14249
intro 14250
gen 14251
gen 14252
gen 14253
gen 14254
mp 2258 13339 14255
intro 14256
mp 2115 3844 3844
intro 14258
intro 14259
mp 2138 3844 14260
intro 14261
dne 14262
mp 2114 14263 3844
intro 14264
intro 14265
gen 14266
gen 14267
gen 14268
mp 2144 14257 14269
intro 14270
imp 1786 925
all 14272
imp 2109 14273
all 14274
imp 1759 925
all 14276
ind 2109
spec 1761 1 3844
mp 1759 14279 3844
subst 7388 1 51 14280 7390
spec 235 0 3844
subst 925 51 1 14281 14282
intro 14283
gen 14284
mp 14277 14278 14285
imp 9668 368
all 14287
all 14288
imp 14289 9688
imp 14290 89
imp 14291 89
imp 328 14292
imp 14293 89
imp 14294 89
all 14295
imp 14296 89
imp 14297 89
all 14298
imp 14299 89
= 5 983
imp 14301 89
imp 476 14302
imp 14303 89
imp 14304 89
all 14305
imp 14306 89
imp 14300 14307
spec 1830 5 3844
spec 14308 1 14309
mp 1786 14310 3844
subst 10379 5 1821 3844 10381
= 231 256
imp 14313 89
all 14314
imp 14315 89
= 231 410
imp 14317 89
all 14318
imp 14319 89
= 231 1222
imp 14321 89
all 14322
imp 14323 89
imp 925 14324
imp 14320 14325
spec 932 168 3844
spec 14326 1 14327
spec 235 17 3844
mp 14316 14328 14329
imp 476 925
spec 14331 1 3844
mp 1820 14332 3844
mp 925 14330 14333
subst 925 1821 5 14312 14334
intro 14335
mp 1822 3844 3844
intro 14337
intro 14338
mp 1824 3844 14339
intro 14340
dne 14341
mp 1822 14336 14342
intro 14343
mp 1820 3844 3844
intro 14345
intro 14346
mp 1824 3844 14347
intro 14348
dne 14349
mp 1820 14344 14350
intro 14351
mp 1825 14352 3844
mp 921 3844 14353
intro 14354
gen 14355
mp 1827 14311 14356
intro 14357
dne 14358
intro 14359
gen 14360
intro 14361
gen 14362
mp 14275 14286 14363
mp 2110 14271 14364
intro 14365
imp 12130 11366
imp 11596 11378
imp 14368 89
imp 14369 89
imp 11297 14370
imp 14371 89
imp 14372 89
imp 12137 14373
imp 14374 89
imp 14375 89
all 14376
imp 14377 89
imp 14378 89
all 14379
imp 14380 89
imp 14381 89
all 14382
imp 14383 89
imp 14384 89
all 14385
imp 14386 89
imp 12136 14387
imp 14388 89
imp 14367 14389
imp 14390 89
= 2526 0
imp 12256 14392
* 59 6464
= 14394 17
imp 14395 89
imp 476 14396
imp 14397 89
imp 14398 89
imp 12228 14399
imp 14400 89
imp 14401 89
imp 11666 14402
imp 14403 89
imp 14404 89
imp 12262 14405
imp 14406 89
imp 14407 89
all 14408
imp 14409 89
imp 14410 89
all 14411
imp 14412 89
imp 14413 89
all 14414
imp 14415 89
imp 14416 89
all 14417
imp 14418 89
imp 12261 14419
imp 14420 89
imp 14393 14421
imp 14422 89
imp 12385 11004
* 59 6497
= 14425 17
imp 14426 89
imp 476 14427
imp 14428 89
imp 14429 89
imp 12357 14430
imp 14431 89
imp 14432 89
imp 11801 14433
imp 14434 89
imp 14435 89
imp 12391 14436
imp 14437 89
imp 14438 89
all 14439
imp 14440 89
imp 14441 89
all 14442
imp 14443 89
imp 14444 89
all 14445
imp 14446 89
imp 14447 89
all 14448
imp 14449 89
imp 12390 14450
imp 14451 89
imp 14424 14452
imp 14453 89
* 372 1
* 450 14455
* 14456 793
* 838 17
= 14457 14458
+ 10399 1
= 14460 6407
imp 14461 89
all 14462
imp 14463 89
+ 6412 10398
= 17 14465
imp 14466 89
all 14467
imp 14468 89
imp 14469 89
imp 14464 14470
imp 14471 89
imp 14472 89
imp 11868 14473
imp 14474 89
imp 14475 89
imp 328 14476
imp 14477 89
imp 14478 89
all 14479
imp 14480 89
imp 14481 89
all 14482
imp 14483 89
+ 10426 1
= 14485 2306
imp 14486 89
all 14487
imp 14488 89
+ 2311 10425
= 17 14490
imp 14491 89
all 14492
imp 14493 89
imp 14494 89
imp 14489 14495
imp 14496 89
imp 14497 89
imp 2303 14498
imp 14499 89
imp 14500 89
imp 328 14501
imp 14502 89
imp 14503 89
all 14504
imp 14505 89
imp 14506 89
all 14507
imp 14508 89
+ 10456 1
= 14510 1972
imp 14511 89
all 14512
imp 14513 89
+ 1977 10455
= 17 14515
imp 14516 89
all 14517
imp 14518 89
imp 14519 89
imp 14514 14520
imp 14521 89
imp 14522 89
imp 1969 14523
imp 14524 89
imp 14525 89
imp 328 14526
imp 14527 89
imp 14528 89
all 14529
imp 14530 89
imp 14531 89
all 14532
imp 14533 89
+ 449 372
= 14535 838
+ 838 449
= 14537 672
* 527 273
s 14539
+ 14540 1
= 14541 2043
imp 14542 89
all 14543
imp 14544 89
+ 2048 14539
= 17 14546
imp 14547 89
all 14548
imp 14549 89
imp 14550 89
imp 14545 14551
imp 14552 89
imp 14553 89
imp 2040 14554
imp 14555 89
imp 14556 89
imp 328 14557
imp 14558 89
imp 14559 89
all 14560
imp 14561 89
imp 14562 89
all 14563
imp 14564 89
= 448 2306
imp 14566 89
all 14567
imp 14568 89
+ 2311 112
= 17 14570
imp 14571 89
all 14572
imp 14573 89
imp 14574 89
imp 14569 14575
imp 14576 89
imp 14577 89
imp 2303 14578
imp 14579 89
imp 14580 89
imp 328 14581
imp 14582 89
imp 14583 89
all 14584
imp 14585 89
imp 14586 89
all 14587
imp 14588 89
* 14458 1
* 14590 2069
= 14591 10398
= 12484 672
imp 14593 89
all 14594
imp 14595 89
= 2069 0
imp 14596 14597
= 7392 1478
imp 14599 89
all 14600
imp 14601 89
+ 527 112
= 14603 1579
= 411 11776
imp 14605 89
all 14606
imp 14607 89
+ 11781 127
= 17 14609
imp 14610 89
all 14611
imp 14612 89
imp 14613 89
imp 14608 14614
imp 14615 89
imp 14616 89
imp 11773 14617
imp 14618 89
imp 14619 89
imp 328 14620
imp 14621 89
imp 14622 89
all 14623
imp 14624 89
imp 14625 89
all 14626
imp 14627 89
+ 830 277
* 59 14629
= 14630 17
imp 14631 89
imp 476 14632
imp 14633 89
imp 14634 89
imp 14628 14635
imp 14636 89
imp 14637 89
imp 12529 14638
imp 14639 89
imp 14640 89
imp 14604 14641
imp 14642 89
imp 14643 89
all 14644
imp 14645 89
imp 14646 89
all 14647
imp 14648 89
imp 14649 89
all 14650
imp 14651 89
imp 14652 89
all 14653
imp 14654 89
imp 14602 14655
imp 14656 89
imp 14598 14657
imp 14658 89
imp 14592 14659
imp 14589 14660
imp 14534 14661
imp 14565 14662
imp 14538 14663
+ 672 838
= 14665 1478
* 1579 288
s 14667
+ 14668 1
= 14669 11272
imp 14670 89
all 14671
imp 14672 89
+ 11277 14667
= 17 14674
imp 14675 89
all 14676
imp 14677 89
imp 14678 89
imp 14673 14679
imp 14680 89
imp 14681 89
imp 11269 14682
imp 14683 89
imp 14684 89
imp 328 14685
imp 14686 89
imp 14687 89
all 14688
imp 14689 89
imp 14690 89
all 14691
imp 14692 89
= 448 1972
imp 14694 89
all 14695
imp 14696 89
+ 1977 112
= 17 14698
imp 14699 89
all 14700
imp 14701 89
imp 14702 89
imp 14697 14703
imp 14704 89
imp 14705 89
imp 1969 14706
imp 14707 89
imp 14708 89
imp 328 14709
imp 14710 89
imp 14711 89
all 14712
imp 14713 89
imp 14714 89
all 14715
imp 14716 89
= 11373 10425
+ 1970 1
= 14719 1478
imp 14720 89
all 14721
imp 14722 89
= 6350 0
imp 14723 14724
= 7841 1894
imp 14726 89
all 14727
imp 14728 89
+ 1579 112
= 14730 303
= 169 3683
imp 14732 89
all 14733
imp 14734 89
imp 14735 368
all 14736
all 14737
s 2563
* 14739 5
s 14740
= 373 14741
imp 14742 89
all 14743
imp 14744 89
* 1 14741
+ 14746 263
= 17 14747
imp 14748 89
all 14749
imp 14750 89
imp 14751 89
imp 14745 14752
imp 14753 89
imp 14754 89
imp 14738 14755
imp 14756 89
imp 14757 89
imp 328 14758
imp 14759 89
imp 14760 89
all 14761
imp 14762 89
imp 14763 89
all 14764
imp 14765 89
= 411 12504
imp 14767 89
all 14768
imp 14769 89
+ 12509 127
= 17 14771
imp 14772 89
all 14773
imp 14774 89
imp 14775 89
imp 14770 14776
imp 14777 89
imp 14778 89
imp 12501 14779
imp 14780 89
imp 14781 89
imp 328 14782
imp 14783 89
imp 14784 89
all 14785
imp 14786 89
imp 14787 89
all 14788
imp 14789 89
+ 795 830
* 59 14791
= 14792 17
imp 14793 89
imp 476 14794
imp 14795 89
imp 14796 89
imp 14790 14797
imp 14798 89
imp 14799 89
imp 14766 14800
imp 14801 89
imp 14802 89
imp 14731 14803
imp 14804 89
imp 14805 89
all 14806
imp 14807 89
imp 14808 89
all 14809
imp 14810 89
imp 14811 89
all 14812
imp 14813 89
imp 14814 89
all 14815
imp 14816 89
imp 14729 14817
imp 14818 89
imp 14725 14819
imp 14820 89
imp 14718 14821
imp 14717 14822
imp 11596 14823
imp 14693 14824
imp 14666 14825
all 14826
+ 1478 672
= 14828 1894
= 448 2043
imp 14830 89
all 14831
imp 14832 89
+ 2048 112
= 17 14834
imp 14835 89
all 14836
imp 14837 89
imp 14838 89
imp 14833 14839
imp 14840 89
imp 14841 89
imp 2040 14842
imp 14843 89
imp 14844 89
imp 328 14845
imp 14846 89
imp 14847 89
all 14848
imp 14849 89
imp 14850 89
all 14851
imp 14852 89
+ 2041 1
= 14854 1894
imp 14855 89
all 14856
imp 14857 89
= 6464 0
imp 14858 14859
= 2548 527
imp 14861 89
all 14862
imp 14863 89
+ 303 112
= 14865 413
= 169 375
imp 14867 89
all 14868
imp 14869 89
imp 14870 368
all 14871
all 14872
s 563
* 14874 5
s 14875
= 373 14876
imp 14877 89
all 14878
imp 14879 89
* 1 14876
+ 14881 263
= 17 14882
imp 14883 89
all 14884
imp 14885 89
imp 14886 89
imp 14880 14887
imp 14888 89
imp 14889 89
imp 14873 14890
imp 14891 89
imp 14892 89
imp 328 14893
imp 14894 89
imp 14895 89
all 14896
imp 14897 89
imp 14898 89
all 14899
imp 14900 89
= 411 14741
imp 14902 89
all 14903
imp 14904 89
+ 14746 127
= 17 14906
imp 14907 89
all 14908
imp 14909 89
imp 14910 89
imp 14905 14911
imp 14912 89
imp 14913 89
imp 14738 14914
imp 14915 89
imp 14916 89
imp 328 14917
imp 14918 89
imp 14919 89
all 14920
imp 14921 89
imp 14922 89
all 14923
imp 14924 89
+ 311 795
* 59 14926
= 14927 17
imp 14928 89
imp 476 14929
imp 14930 89
imp 14931 89
imp 14925 14932
imp 14933 89
imp 14934 89
imp 14901 14935
imp 14936 89
imp 14937 89
imp 14866 14938
imp 14939 89
imp 14940 89
all 14941
imp 14942 89
imp 14943 89
all 14944
imp 14945 89
imp 14946 89
all 14947
imp 14948 89
imp 14949 89
all 14950
imp 14951 89
imp 14864 14952
imp 14953 89
imp 14860 14954
imp 14955 89
imp 14395 14956
imp 14853 14957
imp 12228 14958
imp 11666 14959
imp 14829 14960
all 14961
all 14962
+ 11270 1
= 14964 527
imp 14965 89
all 14966
imp 14967 89
= 6497 0
imp 14968 14969
= 3050 1579
imp 14971 89
all 14972
imp 14973 89
+ 413 112
= 14975 3121
= 169 2859
imp 14977 89
all 14978
imp 14979 89
imp 14980 368
all 14981
all 14982
s 3683
* 14984 5
s 14985
= 373 14986
imp 14987 89
all 14988
imp 14989 89
* 1 14986
+ 14991 263
= 17 14992
imp 14993 89
all 14994
imp 14995 89
imp 14996 89
imp 14990 14997
imp 14998 89
imp 14999 89
imp 14983 15000
imp 15001 89
imp 15002 89
imp 328 15003
imp 15004 89
imp 15005 89
all 15006
imp 15007 89
imp 15008 89
all 15009
imp 15010 89
= 411 14876
imp 15012 89
all 15013
imp 15014 89
+ 14881 127
= 17 15016
imp 15017 89
all 15018
imp 15019 89
imp 15020 89
imp 15015 15021
imp 15022 89
imp 15023 89
imp 14873 15024
imp 15025 89
imp 15026 89
imp 328 15027
imp 15028 89
imp 15029 89
all 15030
imp 15031 89
imp 15032 89
all 15033
imp 15034 89
+ 290 311
* 59 15036
= 15037 17
imp 15038 89
imp 476 15039
imp 15040 89
imp 15041 89
imp 15035 15042
imp 15043 89
imp 15044 89
imp 15011 15045
imp 15046 89
imp 15047 89
imp 14976 15048
imp 15049 89
imp 15050 89
all 15051
imp 15052 89
imp 15053 89
all 15054
imp 15055 89
imp 15056 89
all 15057
imp 15058 89
imp 15059 89
all 15060
imp 15061 89
imp 14974 15062
imp 15063 89
imp 14970 15064
imp 15065 89
imp 14426 15066
imp 476 15067
imp 12357 15068
imp 11801 15069
imp 12391 15070
all 15071
all 15072
all 15073
+ 11639 1
= 15075 1579
imp 15076 89
all 15077
imp 15078 89
imp 15079 298
= 4163 303
imp 15081 89
all 15082
imp 15083 89
+ 3121 112
= 15085 2563
= 169 3352
imp 15087 89
all 15088
imp 15089 89
imp 15090 368
all 15091
all 15092
s 375
* 15094 5
s 15095
= 373 15096
imp 15097 89
all 15098
imp 15099 89
* 1 15096
+ 15101 263
= 17 15102
imp 15103 89
all 15104
imp 15105 89
imp 15106 89
imp 15100 15107
imp 15108 89
imp 15109 89
imp 15093 15110
imp 15111 89
imp 15112 89
imp 328 15113
imp 15114 89
imp 15115 89
all 15116
imp 15117 89
imp 15118 89
all 15119
imp 15120 89
= 411 14986
imp 15122 89
all 15123
imp 15124 89
+ 14991 127
= 17 15126
imp 15127 89
all 15128
imp 15129 89
imp 15130 89
imp 15125 15131
imp 15132 89
imp 15133 89
imp 14983 15134
imp 15135 89
imp 15136 89
imp 328 15137
imp 15138 89
imp 15139 89
all 15140
imp 15141 89
imp 15142 89
all 15143
imp 15144 89
imp 15145 1612
imp 15146 89
imp 15147 89
imp 15121 15148
imp 15149 89
imp 15150 89
imp 15086 15151
imp 15152 89
imp 15153 89
all 15154
imp 15155 89
imp 15156 89
all 15157
imp 15158 89
imp 15159 89
all 15160
imp 15161 89
imp 15162 89
all 15163
imp 15164 89
imp 15084 15165
imp 15166 89
imp 15080 15167
imp 15168 89
imp 1531 15169
imp 476 15170
imp 14628 15171
imp 12529 15172
imp 14604 15173
all 15174
all 15175
all 15176
all 15177
= 1469 303
+ 11774 1
= 15180 273
imp 15181 89
all 15182
imp 15183 89
imp 15184 298
= 1538 413
imp 15186 89
all 15187
imp 15188 89
= 1543 563
= 169 2790
imp 15191 89
all 15192
imp 15193 89
imp 15194 368
all 15195
all 15196
s 2859
* 15198 5
s 15199
= 373 15200
imp 15201 89
all 15202
imp 15203 89
* 1 15200
+ 15205 263
= 17 15206
imp 15207 89
all 15208
imp 15209 89
imp 15210 89
imp 15204 15211
imp 15212 89
imp 15213 89
imp 15197 15214
imp 15215 89
imp 15216 89
imp 328 15217
imp 15218 89
imp 15219 89
all 15220
imp 15221 89
imp 15222 89
all 15223
imp 15224 89
imp 15225 1615
imp 15226 89
imp 15227 89
imp 15190 15228
imp 15229 89
imp 15230 89
all 15231
imp 15232 89
imp 15233 89
all 15234
imp 15235 89
imp 15236 89
all 15237
imp 15238 89
imp 15239 89
all 15240
imp 15241 89
imp 15189 15242
imp 15243 89
imp 15185 15244
imp 15245 89
imp 1531 15246
imp 476 15247
imp 1529 15248
imp 14766 15249
imp 15179 15250
all 15251
all 15252
all 15253
all 15254
all 15255
spec 1647 838 3844
spec 15256 449 15257
spec 15178 793 15258
spec 15074 372 15259
spec 14963 14458 15260
spec 14827 450 15261
spec 14664 14455 15262
= 14537 1
+ 449 263
s 15265
+ 838 273
s 15267
= 15268 193
refl 15266
law 15270
subst 15269 15265 288 3844 15271
+ 51 5167
+ 51 15273
= 1 15268
= 15268 1
+ 15273 51
+ 273 288
+ 51 15278
+ 15279 51
= 15280 1
+ 5167 51
+ 51 15282
+ 15278 51
+ 51 15284
= 15285 231
= 15284 1
+ 51 273
+ 263 15288
+ 273 231
+ 51 1538
= 15290 15291
+ 288 8
+ 5 2617
= 15293 15294
all 15295
spec 34 263 3844
spec 15296 51 15297
spec 15292 273 15298
+ 273 51
+ 263 15300
+ 288 51
+ 273 15302
= 15303 1538
+ 1 288
= 2617 15305
spec 15 273 3844
spec 15306 51 15307
refl 15301
law 15309
subst 15304 15300 15288 15308 15310
+ 15278 1
+ 273 2617
= 15312 15313
+ 288 5
+ 15315 1
= 15316 15293
all 15317
spec 23 263 3844
spec 15318 273 15319
spec 15314 51 15320
subst 15287 15301 15289 15311 15321
subst 15287 15289 15273 15299 15322
refl 15283
law 15324
subst 15286 15282 15273 15323 15325
+ 15279 1
+ 51 15312
= 15327 15328
+ 51 5
+ 15330 1
+ 51 8
= 15331 15332
all 15333
spec 23 51 3844
spec 15334 5167 15335
spec 15329 51 15336
subst 15281 15283 15274 15326 15337
s 15273
= 1 15280
+ 15273 0
s 15341
+ 15279 0
s 15343
= 15344 193
add0 15273
law 15346
refl 15342
law 15348
subst 15345 15341 15273 15347 15349
addS 15273 0
law 15351
subst 15281 15342 15339 15350 15352
refl 15277
law 15354
subst 15340 15277 15339 15353 15355
= 15267 1
+ 15288 263
+ 51 288
+ 15359 273
= 15360 1
+ 51 6350
+ 51 6464
= 15363 231
spec 15306 263 15307
refl 15362
law 15366
subst 15364 6350 5167 15365 15367
+ 15359 1
+ 51 2617
= 15369 15370
spec 15334 273 15335
spec 15371 263 15372
subst 15361 15362 15273 15368 15373
+ 1 273
= 15267 15375
= 838 1
= 1 15302
= 15302 1
+ 273 0
s 15380
+ 288 0
s 15382
= 15383 193
add0 273
law 15385
refl 15381
law 15387
subst 15384 15380 273 15386 15388
addS 273 0
law 15390
subst 15379 15381 449 15389 15391
refl 15300
law 15393
subst 15378 15300 449 15392 15394
subst 15377 15300 15288 15308 15395
refl 15265
law 15397
subst 15376 449 15288 15396 15398
subst 15357 15358 15273 15374 15399
subst 15269 15265 15273 15400 15271
subst 15276 15339 15277 15356 15401
subst 15276 15277 15274 15338 15402
subst 15275 15266 15274 15403 15271
+ 51 263
+ 15288 15405
+ 15359 15288
= 15407 1
+ 273 15405
+ 51 15409
+ 288 15288
+ 51 15411
= 15412 231
= 15411 1
+ 288 231
= 15415 15370
+ 277 8
+ 5 282
= 15417 15418
all 15419
spec 34 273 3844
spec 15420 51 15421
spec 15416 263 15422
subst 15414 15362 15273 15368 15423
refl 15410
law 15425
subst 15413 15409 15273 15424 15426
spec 15371 15405 15372
subst 15408 15410 15274 15427 15428
+ 15288 372
+ 15359 449
= 15431 15369
= 449 1
+ 263 51
= 1538 15375
spec 15 263 3844
spec 15435 51 15436
= 1 15300
= 15300 1
+ 263 0
s 15440
= 15381 193
add0 263
law 15443
refl 15441
law 15445
subst 15442 15440 263 15444 15446
addS 263 0
law 15448
subst 15439 15441 372 15447 15449
refl 15434
law 15451
subst 15438 15434 372 15450 15452
subst 15433 15434 15405 15437 15453
refl 15430
law 15455
subst 15432 372 15405 15454 15456
+ 1 449
= 14537 15458
refl 14535
law 15460
subst 15459 449 15288 15396 15461
subst 15264 15430 15406 15457 15462
subst 15264 15406 15274 15429 15463
subst 15264 15274 15266 15404 15464
subst 15264 15266 838 15272 15465
mp 14536 15263 15466
= 448 529
imp 15468 89
all 15469
imp 15470 89
+ 534 112
= 17 15472
imp 15473 89
all 15474
imp 15475 89
imp 15476 89
imp 15471 15477
imp 15478 89
imp 15479 89
imp 526 15480
imp 15481 89
imp 15482 89
imp 328 15483
imp 15484 89
imp 15485 89
all 15486
imp 15487 89
imp 15488 89
all 15489
imp 15490 89
* 527 112
s 15492
+ 15493 1
= 15494 2043
imp 15495 89
all 15496
imp 15497 89
+ 2048 15492
= 17 15499
imp 15500 89
all 15501
imp 15502 89
imp 15503 89
imp 15498 15504
imp 15505 89
imp 15506 89
imp 2040 15507
imp 15508 89
imp 15509 89
imp 328 15510
imp 15511 89
imp 15512 89
all 15513
imp 15514 89
imp 15515 89
all 15516
imp 15517 89
imp 15491 15518
spec 1463 288 3844
spec 15519 17 15520
mp 2179 15521 3844
mp 14534 15467 15522
* 1894 112
s 15524
+ 15525 1
= 15526 1972
imp 15527 89
all 15528
imp 15529 89
+ 1977 15524
= 17 15531
imp 15532 89
all 15533
imp 15534 89
imp 15535 89
imp 15530 15536
imp 15537 89
imp 15538 89
imp 1969 15539
imp 15540 89
imp 15541 89
imp 328 15542
imp 15543 89
imp 15544 89
all 15545
imp 15546 89
imp 15547 89
all 15548
imp 15549 89
imp 13413 15550
spec 1463 273 3844
spec 15551 5 15552
mp 2203 15553 3844
mp 14509 15523 15554
+ 7394 1
= 15556 2306
imp 15557 89
all 15558
imp 15559 89
+ 2311 7393
= 17 15561
imp 15562 89
all 15563
imp 15564 89
imp 15565 89
imp 15560 15566
imp 15567 89
imp 15568 89
imp 2303 15569
imp 15570 89
imp 15571 89
imp 328 15572
imp 15573 89
imp 15574 89
all 15575
imp 15576 89
imp 15577 89
all 15578
imp 15579 89
imp 13768 15580
spec 1463 263 3844
spec 15581 1 15582
mp 13363 15583 3844
mp 14484 15555 15584
* 14458 450
* 15586 2069
= 15587 1
* 5 14455
* 15589 127
* 449 15590
* 450 1
* 15592 112
* 372 15593
+ 15591 15594
* 17 450
* 15596 263
* 838 15597
* 14458 5
* 15599 127
* 449 15600
+ 15598 15601
= 15602 1
* 449 17
* 372 17
+ 15604 15605
* 838 112
* 449 112
+ 15607 15608
* 193 112
= 15609 15610
= 1 277
= 1 15267
subst 15613 15265 288 3844 15398
refl 288
law 15615
subst 15612 288 15265 15614 15616
= 15609 1
+ 13472 13495
+ 17 15619
+ 17 15620
* 15266 17
* 15268 112
= 1 15623
= 15623 1
* 15274 17
+ 51 15279
* 15627 112
= 15628 1
* 15273 17
+ 6744 15630
* 15279 112
+ 6706 15632
= 15633 1
+ 17 15630
+ 112 15632
= 15636 113
= 15632 1
* 5167 17
+ 6744 15639
* 15278 112
+ 6706 15641
= 15642 1
+ 17 15639
+ 112 15641
= 15645 113
= 15641 1
+ 13482 9289
+ 13484 14157
= 15649 1
+ 13472 9289
+ 9719 14157
+ 9719 1
= 15652 15653
refl 15651
law 15655
subst 15654 9289 13495 14162 15656
+ 1 14157
= 15649 15658
refl 15648
law 15660
subst 15659 13482 13472 13490 15661
subst 15650 15651 15619 15657 15662
* 15278 1
+ 13460 13459
= 15664 15665
* 15315 1
+ 13459 59
= 15667 15668
all 15669
spec 80 263 3844
spec 15670 273 15671
spec 15666 17 15672
subst 15647 15648 15619 15663 15673
refl 15644
law 15675
subst 15646 15639 15619 15674 15676
+ 1 15641
= 15642 15678
spec 56 17 3844
refl 15640
law 15681
subst 15679 6744 17 15680 15682
subst 15643 15644 15620 15677 15683
* 15279 1
+ 55 15664
= 15685 15686
* 15330 1
+ 55 59
= 15688 15689
all 15690
spec 80 51 3844
spec 15691 5167 15692
spec 15687 17 15693
subst 15638 15640 15620 15684 15694
refl 15635
law 15696
subst 15637 15630 15620 15695 15697
+ 1 15632
= 15633 15699
refl 15631
law 15701
subst 15700 6744 17 15680 15702
subst 15634 15635 15621 15698 15703
* 15627 1
+ 55 15685
= 15705 15706
spec 15691 15273 15692
spec 15707 17 15708
subst 15629 15631 15621 15704 15709
= 15623 13509
refl 15622
law 15712
subst 15711 15266 15274 15403 15713
subst 15625 15626 15621 15710 15714
subst 15624 15622 15621 15715 15713
+ 17 13495
+ 17 13472
+ 15717 15718
+ 112 9780
+ 112 9719
+ 15720 15721
= 15722 1
+ 13495 15718
+ 17 15724
+ 9780 15721
+ 112 15726
= 15727 113
= 15726 1
+ 13495 13472
+ 17 15730
+ 9780 9719
+ 112 15732
= 15733 113
+ 9780 1
+ 1 9780
= 15735 15736
spec 15 13495 3844
spec 15737 13472 15738
refl 15731
law 15740
subst 15734 15730 15619 15739 15741
+ 9780 113
+ 112 15735
= 15743 15744
* 127 277
+ 15746 8
+ 15746 1
+ 5 15748
= 15747 15749
all 15750
spec 34 13495 3844
spec 15751 17 15752
spec 15745 13472 15753
subst 15729 15731 15620 15742 15754
refl 15725
law 15756
subst 15728 15724 15620 15755 15757
+ 15720 1
= 15759 15744
+ 127 5
+ 15761 1
+ 127 8
= 15762 15763
all 15764
spec 23 17 3844
spec 15765 13495 15766
spec 15760 15718 15767
subst 15723 15725 15621 15758 15768
+ 15717 15605
+ 15720 15608
= 15771 15759
= 15608 1
* 15405 17
* 15288 112
= 15775 1
+ 6744 13482
+ 6706 13484
= 15778 1
+ 17 13482
+ 112 13484
= 15781 113
refl 15780
law 15783
subst 15782 13482 13472 13490 15784
+ 1 13484
= 15778 15786
refl 15777
law 15788
subst 15787 6744 17 15680 15789
subst 15779 15780 15718 15785 15790
* 15288 1
+ 55 13460
= 15792 15793
spec 15691 263 15692
spec 15794 17 15795
subst 15776 15777 15718 15791 15796
= 15608 13509
refl 15605
law 15799
subst 15798 372 15405 15454 15800
subst 15773 15774 15718 15797 15801
refl 15770
law 15803
subst 15772 15605 15718 15802 15804
+ 1 15608
= 15609 15806
= 15607 1
* 15288 17
* 15359 112
= 15810 1
+ 6744 9289
+ 6706 14157
= 15813 1
+ 17 9289
+ 112 14157
= 15816 113
refl 15815
law 15818
subst 15817 9289 13495 14162 15819
= 15813 15658
refl 15812
law 15822
subst 15821 6744 17 15680 15823
subst 15814 15815 15717 15820 15824
* 15359 1
+ 55 13459
= 15826 15827
spec 15691 273 15692
spec 15828 17 15829
subst 15811 15812 15717 15825 15830
= 15607 13509
refl 15604
law 15833
subst 15832 449 15288 15396 15834
subst 15808 15809 15717 15831 15835
refl 15606
law 15837
subst 15807 15604 15717 15836 15838
subst 15618 15770 15719 15805 15839
subst 15618 15719 15621 15769 15840
subst 15618 15621 15622 15716 15841
subst 15611 15265 288 15617 15842
* 838 1
+ 15844 15601
= 15845 15609
= 1 15597
+ 273 372
= 15848 288
imp 12296 298
imp 9264 13236
imp 15851 89
imp 15852 89
imp 12302 15853
imp 15854 89
imp 15855 89
all 15856
imp 15857 89
imp 15858 89
all 15859
imp 15860 89
imp 15861 89
all 15862
imp 15863 89
imp 15864 89
all 15865
imp 15866 89
imp 12301 15867
imp 15868 89
imp 15850 15869
imp 15870 89
+ 288 449
= 15872 277
* 70 263
= 15874 112
imp 14589 15875
imp 2179 15876
imp 13576 15877
imp 15873 15878
imp 13611 15879
+ 277 838
= 15881 830
= 591 127
imp 14717 15883
imp 11308 15884
imp 13671 15885
imp 15882 15886
imp 13645 15887
all 15888
+ 830 672
= 15890 795
imp 14853 478
imp 1606 15892
imp 1571 15893
imp 15891 15894
imp 13718 15895
all 15896
all 15897
imp 476 1608
imp 2634 15899
imp 9264 15900
imp 12302 15901
imp 13815 15902
all 15903
all 15904
all 15905
imp 13828 298
imp 3710 1612
imp 15908 89
imp 15909 89
imp 402 15910
imp 15911 89
imp 15912 89
imp 13835 15913
imp 15914 89
imp 15915 89
all 15916
imp 15917 89
imp 15918 89
all 15919
imp 15920 89
imp 15921 89
all 15922
imp 15923 89
imp 15924 89
all 15925
imp 15926 89
imp 13834 15927
imp 15928 89
imp 15907 15929
imp 15930 89
imp 440 1861
imp 8045 15932
imp 13587 15933
imp 15931 15934
all 15935
all 15936
all 15937
all 15938
= 3612 273
imp 15940 89
all 15941
imp 15942 89
imp 15943 298
= 1538 412
imp 15945 89
all 15946
imp 15947 89
= 1543 562
imp 3642 1615
imp 15950 89
imp 15951 89
imp 15949 15952
imp 15953 89
imp 15954 89
all 15955
imp 15956 89
imp 15957 89
all 15958
imp 15959 89
imp 15960 89
all 15961
imp 15962 89
imp 15963 89
all 15964
imp 15965 89
imp 15948 15966
imp 15967 89
imp 15944 15968
imp 15969 89
= 1469 283
imp 2590 1862
imp 15971 15972
imp 15970 15973
all 15974
all 15975
all 15976
all 15977
all 15978
spec 1871 288 3844
spec 15979 273 15980
spec 15939 127 15981
spec 15906 372 15982
spec 15898 17 15983
spec 15889 5 15984
spec 15880 14455 15985
mp 15871 15986 3844
= 15872 1
subst 15613 15265 15273 15400 15398
= 15872 2617
refl 15848
law 15991
subst 15990 372 15405 15454 15992
subst 15988 15409 15273 15424 15993
subst 15988 15273 15265 15989 15994
subst 15988 15265 288 3844 15995
mp 15849 15987 15996
mp 2179 15997 3844
mp 2203 15998 3844
mp 14484 15999 15584
refl 15590
law 16001
subst 15847 15590 17 16000 16002
* 449 1
+ 15607 16004
= 16005 15609
= 1 15600
= 15265 288
imp 12330 309
imp 12357 482
imp 16010 89
imp 16011 89
imp 9264 16012
imp 16013 89
imp 16014 89
imp 12333 16015
imp 16016 89
imp 16017 89
all 16018
imp 16019 89
imp 16020 89
all 16021
imp 16022 89
imp 16023 89
all 16024
imp 16025 89
imp 16026 89
all 16027
imp 16028 89
imp 9359 16029
imp 16030 89
imp 16009 16031
imp 16032 89
= 7841 672
imp 16034 89
all 16035
imp 16036 89
imp 16037 298
= 14603 290
imp 14628 1612
imp 16040 89
imp 16041 89
imp 8045 16042
imp 16043 89
imp 16044 89
imp 16039 16045
imp 16046 89
imp 16047 89
all 16048
imp 16049 89
imp 16050 89
all 16051
imp 16052 89
imp 16053 89
all 16054
imp 16055 89
imp 16056 89
all 16057
imp 16058 89
imp 9234 16059
imp 16060 89
imp 16038 16061
imp 16062 89
= 15267 277
* 14590 127
= 16065 112
imp 13768 16066
imp 14534 16067
imp 13576 16068
imp 16064 16069
imp 16063 16070
= 2548 1478
imp 16072 89
all 16073
imp 16074 89
imp 16075 7795
= 14730 283
imp 14790 9331
imp 16078 89
imp 16079 89
imp 2590 16080
imp 16081 89
imp 16082 89
imp 16077 16083
imp 16084 89
imp 16085 89
all 16086
imp 16087 89
imp 16088 89
all 16089
imp 16090 89
imp 16091 89
all 16092
imp 16093 89
imp 16094 89
all 16095
imp 16096 89
imp 9131 16097
imp 16098 89
imp 16076 16099
imp 16100 89
+ 672 288
= 16102 830
= 1922 127
imp 13413 16104
imp 11596 16105
imp 13671 16106
imp 16103 16107
imp 16101 16108
all 16109
= 3050 1894
imp 16111 89
all 16112
imp 16113 89
imp 16114 9199
= 2548 311
imp 16116 89
all 16117
imp 16118 89
= 14865 412
imp 14925 9206
imp 16121 89
imp 16122 89
imp 3080 16123
imp 16124 89
imp 16125 89
imp 16120 16126
imp 16127 89
imp 16128 89
all 16129
imp 16130 89
imp 16131 89
all 16132
imp 16133 89
imp 16134 89
all 16135
imp 16136 89
imp 16137 89
all 16138
imp 16139 89
imp 16119 16140
imp 16141 89
imp 16115 16142
imp 16143 89
+ 1478 277
= 16145 795
imp 15491 592
imp 12228 16147
imp 1571 16148
imp 16146 16149
imp 16144 16150
all 16151
all 16152
= 4163 527
imp 16154 89
all 16155
imp 16156 89
imp 16157 9194
= 3050 290
imp 16159 89
all 16160
imp 16161 89
= 14975 621
imp 15035 13694
imp 16164 89
imp 16165 89
imp 4193 16166
imp 16167 89
imp 16168 89
imp 16163 16169
imp 16170 89
imp 16171 89
all 16172
imp 16173 89
imp 16174 89
all 16175
imp 16176 89
imp 16177 89
all 16178
imp 16179 89
imp 16180 89
all 16181
imp 16182 89
imp 16162 16183
imp 16184 89
imp 16158 16185
imp 16186 89
imp 476 478
imp 12357 16188
imp 9264 16189
imp 12333 16190
imp 16187 16191
all 16192
all 16193
all 16194
= 304 1579
imp 16196 89
all 16197
imp 16198 89
imp 16199 298
= 4163 283
imp 16201 89
all 16202
imp 16203 89
= 15085 313
imp 402 15148
imp 16206 89
imp 16207 89
imp 16205 16208
imp 16209 89
imp 16210 89
all 16211
imp 16212 89
imp 16213 89
all 16214
imp 16215 89
imp 16216 89
all 16217
imp 16218 89
imp 16219 89
all 16220
imp 16221 89
imp 16204 16222
imp 16223 89
imp 16200 16224
imp 16225 89
imp 14628 1861
imp 8045 16227
imp 16039 16228
imp 16226 16229
all 16230
all 16231
all 16232
all 16233
spec 15979 449 15980
spec 16234 112 16235
spec 16195 263 16236
spec 16153 17 16237
spec 16110 450 16238
spec 16071 1 16239
mp 16033 16240 3844
mp 16008 16241 3844
mp 2179 16242 3844
mp 14509 16243 15554
mp 13363 16244 3844
refl 15593
law 16246
subst 16007 15593 17 16245 16247
subst 16006 17 15593 16248 15838
subst 15846 17 15590 16003 16249
subst 15603 15606 14458 15843 16250
* 1 10740
* 5 2490
* 1 16253
* 263 273
* 112 16255
* 5 16256
* 1 16257
* 5 9719
* 1 16259
* 1 10681
* 127 263
* 5 16262
* 1 16263
* 127 16255
* 5 16265
* 1 16266
* 5 9827
* 1 16268
+ 16267 16269
+ 16264 16270
+ 16261 16271
+ 16260 16272
+ 16258 16273
+ 16254 16274
+ 16252 16275
= 1 15602
+ 16258 16260
+ 16254 16278
+ 16252 16279
+ 16272 16280
* 17 16255
* 5 16282
* 273 288
* 263 16284
* 17 16285
* 5 16286
* 17 9861
* 5 16288
+ 16287 16289
+ 16283 16290
+ 13473 16291
* 5 9923
* 17 9827
* 5 16294
* 127 16284
* 17 16296
* 5 16297
* 127 288
* 17 16299
* 5 16300
+ 16298 16301
+ 16295 16302
+ 16293 16303
+ 16292 16304
= 16305 1
+ 16260 16271
+ 16258 16307
+ 16254 16308
+ 16252 16309
+ 16261 16310
+ 16301 16291
+ 16298 16312
+ 16295 16313
+ 16293 16314
+ 13473 16315
= 16316 1
+ 16261 16309
+ 16252 16318
+ 13473 16314
+ 16293 16320
+ 16293 1
= 16321 16322
= 16320 1
+ 16261 16308
+ 16254 16325
+ 13473 16313
+ 16295 16327
+ 16295 1
= 16328 16329
= 16327 1
+ 16261 16307
+ 16258 16332
+ 13473 16312
+ 16298 16334
+ 16298 1
= 16335 16336
+ 16301 1
+ 13473 16338
+ 13473 1
+ 16301 16340
= 16339 16341
* 17 9719
+ 16343 8
+ 16343 1
+ 5 16345
= 16344 16346
all 16347
spec 34 16261 3844
spec 16348 16260 16349
spec 16342 16271 16350
refl 16333
law 16352
subst 16337 16332 16273 16351 16353
+ 13473 16336
+ 16298 16340
= 16355 16356
spec 16348 16258 16349
spec 16357 16307 16358
subst 16331 16333 16274 16354 16359
refl 16326
law 16361
subst 16330 16325 16274 16360 16362
+ 13473 16329
+ 16295 16340
= 16364 16365
spec 16348 16254 16349
spec 16366 16308 16367
subst 16324 16326 16275 16363 16368
refl 16319
law 16370
subst 16323 16318 16275 16369 16371
+ 13473 16322
+ 16293 16340
= 16373 16374
spec 16348 16252 16349
spec 16375 16309 16376
subst 16317 16319 16276 16372 16377
+ 16271 16280
+ 16261 16379
+ 16291 16304
+ 13473 16381
= 16382 16340
= 16381 1
+ 16260 16270
+ 16258 16385
+ 16254 16386
+ 16252 16387
+ 16264 16388
+ 16301 16290
+ 16298 16390
+ 16295 16391
+ 16293 16392
+ 16283 16393
= 16394 1
+ 16264 16387
+ 16252 16396
+ 16283 16392
+ 16293 16398
= 16399 16322
= 16398 1
+ 16264 16386
+ 16254 16402
+ 16283 16391
+ 16295 16404
= 16405 16329
= 16404 1
+ 16264 16385
+ 16258 16408
+ 16283 16390
+ 16298 16410
= 16411 16336
+ 16283 16338
+ 16283 1
+ 16301 16414
= 16413 16415
* 112 16284
* 17 16417
+ 16418 8
+ 16418 1
+ 5 16420
= 16419 16421
all 16422
spec 34 16264 3844
spec 16423 16260 16424
spec 16416 16270 16425
refl 16409
law 16427
subst 16412 16408 16307 16426 16428
+ 16283 16336
+ 16298 16414
= 16430 16431
spec 16423 16258 16424
spec 16432 16385 16433
subst 16407 16409 16308 16429 16434
refl 16403
law 16436
subst 16406 16402 16308 16435 16437
+ 16283 16329
+ 16295 16414
= 16439 16440
spec 16423 16254 16424
spec 16441 16386 16442
subst 16401 16403 16309 16438 16443
refl 16397
law 16445
subst 16400 16396 16309 16444 16446
+ 16283 16322
+ 16293 16414
= 16448 16449
spec 16423 16252 16424
spec 16450 16387 16451
subst 16395 16397 16310 16447 16452
+ 16270 16280
+ 16264 16454
+ 16290 16304
+ 16283 16456
= 16457 16414
= 16456 1
+ 16260 16269
+ 16258 16460
+ 16254 16461
+ 16252 16462
+ 16267 16463
+ 16301 16289
+ 16298 16465
+ 16295 16466
+ 16293 16467
+ 16287 16468
= 16469 1
+ 16267 16462
+ 16252 16471
+ 16287 16467
+ 16293 16473
= 16474 16322
= 16473 1
+ 16267 16461
+ 16254 16477
+ 16287 16466
+ 16295 16479
= 16480 16329
= 16479 1
+ 16267 16460
+ 16258 16483
+ 16287 16465
+ 16298 16485
= 16486 16336
+ 16287 16338
+ 16287 1
+ 16301 16489
= 16488 16490
* 288 277
* 273 16492
* 112 16493
* 17 16494
+ 16495 8
+ 16495 1
+ 5 16497
= 16496 16498
all 16499
spec 34 16267 3844
spec 16500 16260 16501
spec 16491 16269 16502
refl 16484
law 16504
subst 16487 16483 16385 16503 16505
+ 16287 16336
+ 16298 16489
= 16507 16508
spec 16500 16258 16501
spec 16509 16460 16510
subst 16482 16484 16386 16506 16511
refl 16478
law 16513
subst 16481 16477 16386 16512 16514
+ 16287 16329
+ 16295 16489
= 16516 16517
spec 16500 16254 16501
spec 16518 16461 16519
subst 16476 16478 16387 16515 16520
refl 16472
law 16522
subst 16475 16471 16387 16521 16523
+ 16287 16322
+ 16293 16489
= 16525 16526
spec 16500 16252 16501
spec 16527 16462 16528
subst 16470 16472 16388 16524 16529
+ 16269 16280
+ 16267 16531
+ 16289 16304
+ 16287 16533
= 16534 16489
= 16533 1
+ 16269 16279
+ 16252 16537
+ 16289 16303
+ 16293 16539
= 16540 16322
= 16539 1
+ 16269 16278
+ 16254 16543
+ 16289 16302
+ 16295 16545
= 16546 16329
= 16545 1
+ 16269 16260
+ 16258 16549
+ 16289 16301
+ 16298 16551
= 16552 16336
+ 16289 1
+ 1 16289
= 16554 16555
spec 15 16269 3844
spec 16556 16260 16557
refl 16550
law 16559
subst 16553 16549 16460 16558 16560
+ 16289 16336
+ 16298 16554
= 16562 16563
* 112 9945
* 17 16565
+ 16566 8
+ 16566 1
+ 5 16568
= 16567 16569
all 16570
spec 34 16269 3844
spec 16571 16258 16572
spec 16564 16260 16573
subst 16548 16550 16461 16561 16574
refl 16544
law 16576
subst 16547 16543 16461 16575 16577
+ 16289 16329
+ 16295 16554
= 16579 16580
spec 16571 16254 16572
spec 16581 16278 16582
subst 16542 16544 16462 16578 16583
refl 16538
law 16585
subst 16541 16537 16462 16584 16586
+ 16289 16322
+ 16293 16554
= 16588 16589
spec 16571 16252 16572
spec 16590 16279 16591
subst 16536 16538 16463 16587 16592
refl 16532
law 16594
subst 16535 16531 16463 16593 16595
+ 16290 1
+ 16287 16554
= 16597 16598
+ 16495 5
+ 16600 1
= 16601 16496
all 16602
spec 23 16267 3844
spec 16603 16269 16604
spec 16599 16280 16605
subst 16459 16532 16464 16596 16606
subst 16459 16464 16388 16530 16607
refl 16455
law 16609
subst 16458 16454 16388 16608 16610
+ 16291 1
+ 16283 16597
= 16612 16613
+ 16418 5
+ 16615 1
= 16616 16419
all 16617
spec 23 16264 3844
spec 16618 16270 16619
spec 16614 16280 16620
subst 16384 16455 16389 16611 16621
subst 16384 16389 16310 16453 16622
refl 16380
law 16624
subst 16383 16379 16310 16623 16625
+ 16292 1
+ 13473 16612
= 16627 16628
+ 16343 5
+ 16630 1
= 16631 16344
all 16632
spec 23 16261 3844
spec 16633 16271 16634
spec 16629 16280 16635
subst 16306 16380 16311 16626 16636
subst 16306 16311 16276 16378 16637
+ 16272 15594
+ 16292 15601
= 16640 16627
= 15601 1
+ 16252 16260
* 15405 16643
+ 16293 16301
* 15288 16645
= 16646 1
+ 16254 16258
+ 16643 16648
+ 16295 16298
+ 16645 16650
= 16651 1
+ 16260 16648
+ 16252 16653
+ 16301 16650
+ 16293 16655
= 16656 16322
= 16655 1
+ 16260 16258
+ 16254 16659
+ 16301 16298
+ 16295 16661
= 16662 16329
+ 1 16301
= 16338 16664
spec 15 16260 3844
spec 16665 16258 16666
refl 16660
law 16668
subst 16663 16659 16278 16667 16669
+ 16301 16329
+ 16295 16338
= 16671 16672
* 263 277
* 112 16674
* 17 16675
+ 16676 8
+ 16676 1
+ 5 16678
= 16677 16679
all 16680
spec 34 16260 3844
spec 16681 16254 16682
spec 16673 16258 16683
subst 16658 16660 16279 16670 16684
refl 16654
law 16686
subst 16657 16653 16279 16685 16687
+ 16645 1
+ 16293 16338
= 16689 16690
* 17 2490
+ 16692 5
+ 16693 1
+ 16692 8
= 16694 16695
all 16696
spec 23 16252 3844
spec 16697 16260 16698
spec 16691 16648 16699
subst 16652 16654 16280 16688 16700
* 51 16643
* 263 16643
+ 16702 16703
* 51 16645
* 273 16645
+ 16705 16706
= 16707 1
+ 16643 16703
+ 16645 16706
= 16710 16689
= 16706 1
* 263 16252
* 263 16260
+ 16713 16714
* 273 16293
* 273 16301
+ 16716 16717
= 16718 1
+ 16254 16714
+ 16295 16717
= 16721 16329
= 16717 1
* 263 16259
* 1 16724
* 273 16300
* 5 16726
= 16727 59
= 16726 1
* 263 9719
* 5 16730
* 273 16299
* 17 16732
= 16733 70
= 16732 1
* 2490 273
* 9827 1
* 127 13460
= 16737 16738
* 13506 1
* 263 59
= 16740 16741
all 16742
spec 86 112 3844
spec 16743 263 16744
spec 16739 273 16745
* 263 112
* 16747 273
* 273 127
* 16749 288
= 16750 14146
spec 13488 112 13489
refl 16748
law 16753
subst 16751 16747 2490 16752 16754
= 1 16750
* 16749 1
* 127 1
* 273 16758
= 16757 16759
spec 13523 112 13524
spec 16760 273 16761
subst 16756 16748 16730 16762 16754
subst 16735 16748 16736 16755 16763
subst 16735 16736 16256 16746 16764
refl 16731
law 16766
subst 16734 16730 16256 16765 16767
* 2426 9719
spec 13498 9719 13504
* 13506 9719
* 9289 16299
* 1 16299
= 16772 16773
refl 16771
law 16775
subst 16774 13506 2426 13511 16776
= 1 16772
spec 13518 9719 13525
subst 16778 16771 16724 16779 16776
subst 16729 16771 16769 16777 16780
subst 16729 16769 16731 16770 16781
subst 16729 16731 16257 16768 16782
refl 16725
law 16784
subst 16728 16724 16257 16783 16785
* 1 263
* 16787 16259
* 9626 1
* 5 13460
= 16789 16790
spec 86 1 3844
spec 85 263 16792
spec 16791 16259 16793
* 263 1
* 16795 16259
* 14173 16300
* 1 16300
= 16797 16798
spec 13488 1 13489
refl 16796
law 16801
subst 16799 16795 16787 16800 16802
= 1 16797
* 14173 1
* 273 59
= 16805 16806
spec 13523 1 13524
spec 16807 16259 16808
subst 16804 16796 16714 16809 16802
subst 16723 16796 16788 16803 16810
subst 16723 16788 16725 16794 16811
subst 16723 16725 16258 16786 16812
refl 16720
law 16814
subst 16722 16714 16258 16813 16815
+ 1 16717
= 16718 16817
= 16716 1
* 263 10740
* 1 16820
* 273 9923
* 5 16822
= 16823 59
= 16822 1
* 5 16747
* 17 16749
= 16827 70
refl 16826
law 16829
subst 16828 16747 2490 16752 16830
* 2426 112
spec 13498 112 13504
* 13506 112
* 9289 127
* 1 127
= 16835 16836
refl 16834
law 16838
subst 16837 13506 2426 13511 16839
= 1 16835
spec 13518 112 13525
subst 16841 16834 16820 16842 16839
subst 16825 16834 16832 16840 16843
subst 16825 16832 16826 16833 16844
subst 16825 16826 16253 16831 16845
refl 16821
law 16847
subst 16824 16820 16253 16846 16848
* 16787 10740
spec 16791 10740 16793
* 16795 10740
* 14173 9923
* 1 9923
= 16853 16854
refl 16852
law 16856
subst 16855 16795 16787 16800 16857
= 1 16853
spec 16807 10740 16808
subst 16859 16852 16713 16860 16857
subst 16819 16852 16850 16858 16861
subst 16819 16850 16821 16851 16862
subst 16819 16821 16254 16849 16863
refl 16715
law 16865
subst 16818 16713 16254 16864 16866
subst 16719 16720 16648 16816 16867
* 273 16322
+ 16716 13460
= 16869 16870
* 288 8
+ 13519 13459
= 16872 16873
all 16874
spec 74 263 3844
spec 16875 16252 16876
spec 16871 16260 16877
subst 16712 16715 16648 16868 16878
refl 16709
law 16880
subst 16711 16703 16648 16879 16881
+ 1 16706
= 16707 16883
= 16705 1
* 51 16252
* 51 16260
+ 16886 16887
* 51 16293
* 51 16301
+ 16889 16890
= 16891 1
+ 16252 16887
+ 16293 16890
= 16894 16322
spec 56 16260 3844
refl 16893
law 16897
subst 16895 16887 16260 16896 16898
+ 1 16890
= 16891 16900
spec 56 16252 3844
refl 16888
law 16903
subst 16901 16886 16252 16902 16904
subst 16892 16893 16643 16899 16905
* 51 16322
+ 16889 55
= 16907 16908
* 51 8
+ 237 55
= 16910 16911
all 16912
spec 74 51 3844
spec 16913 16252 16914
spec 16909 16260 16915
subst 16885 16888 16643 16906 16916
refl 16704
law 16918
subst 16884 16702 16643 16917 16919
subst 16708 16709 16649 16882 16920
spec 15794 16643 15795
subst 16647 16704 16649 16921 16922
subst 16647 16649 16280 16701 16923
* 15405 15593
* 15288 15600
= 16926 15792
= 15600 1
* 1 9626
+ 64 16929
* 16930 112
* 5 14167
+ 13477 16932
* 16933 127
= 16934 1
* 64 112
* 16929 112
+ 16936 16937
* 13477 127
* 16932 127
+ 16939 16940
= 16941 1
+ 16252 16937
+ 16293 16940
= 16944 16322
= 16940 1
* 9626 112
* 1 16947
* 14167 127
* 5 16949
= 16950 59
= 16949 1
* 5 13484
* 288 127
* 17 16954
= 16955 70
spec 14160 112 14161
refl 16953
law 16958
subst 16956 13484 9719 16957 16959
spec 14170 112 14171
subst 16952 16953 16259 16960 16961
refl 16948
law 16963
subst 16951 16947 16259 16962 16964
* 16932 1
* 5 14168
= 16966 16967
spec 85 9626 16792
spec 16968 112 16969
subst 16946 16948 16260 16965 16970
refl 16943
law 16972
subst 16945 16937 16260 16971 16973
+ 1 16940
= 16941 16975
* 13477 1
* 5 70
= 16977 16978
spec 85 5 16792
spec 16979 112 16980
refl 16938
law 16982
subst 16976 16936 16252 16981 16983
subst 16942 16943 16643 16974 16984
* 16933 1
+ 16977 16966
= 16986 16987
+ 13479 5
* 16989 1
+ 13541 59
= 16990 16991
all 16992
spec 80 64 3844
spec 16993 16929 16994
spec 16988 112 16995
subst 16935 16938 16643 16985 16996
= 15600 16836
= 15599 1
+ 5 9626
* 17000 1
+ 17 14167
* 17002 5
= 17003 1
+ 59 16789
* 14167 5
+ 69 17006
= 17007 1
+ 64 16789
+ 13477 17006
+ 13477 1
= 17010 17011
= 17006 1
* 5 13487
* 17 2457
= 17015 1
* 64 273
spec 16979 273 16980
* 69 288
= 17019 14146
= 70 9703
spec 66 5 3844
spec 17021 1 17022
refl 591
law 17024
subst 17020 59 64 17023 17025
= 1 17019
spec 13502 1 13503
spec 84 273 17028
subst 17027 591 17014 17029 17025
subst 17016 591 17017 17026 17030
subst 17016 17017 16929 17018 17031
* 17 13519
= 17033 70
spec 14160 1 14161
refl 16790
law 17036
subst 17034 13460 13487 17035 17037
spec 14170 1 14171
subst 17013 16790 17014 17038 17039
subst 17013 17014 16929 17032 17040
refl 17009
law 17042
subst 17012 16789 16929 17041 17043
+ 1 17006
= 17007 17045
refl 17005
law 17047
subst 17046 59 64 17023 17048
subst 17008 17009 16930 17044 17049
* 17002 1
+ 70 14168
= 17051 17052
* 135 1
+ 934 59
= 17054 17055
all 17056
spec 80 5 3844
spec 17057 9626 17058
spec 17053 1 17059
subst 17004 17005 16930 17050 17060
= 15599 64
= 14458 1
* 15288 5
* 15359 17
= 17065 1
+ 237 14173
+ 6744 14175
= 17068 1
+ 5 14173
+ 17 14175
= 17071 25
refl 17070
law 17073
subst 17072 14173 9626 14178 17074
+ 1 14175
= 17068 17076
spec 56 5 3844
refl 17067
law 17079
subst 17077 237 5 17078 17080
subst 17069 17070 17000 17075 17081
spec 15828 5 15829
subst 17066 17067 17000 17082 17083
= 14458 9703
refl 450
law 17086
subst 17085 449 15288 15396 17087
subst 17063 17064 17000 17084 17088
refl 15592
law 17090
subst 17062 450 17000 17089 17091
subst 16999 17001 16930 17061 17092
subst 16998 15592 16930 17093 16247
subst 16928 16931 16643 16997 17094
refl 16925
law 17096
subst 16927 15593 16643 17095 17097
* 1 15600
= 15601 17099
refl 15594
law 17101
subst 17100 372 15405 15454 17102
subst 16642 16925 16644 17098 17103
subst 16642 16644 16280 16924 17104
refl 16639
law 17106
subst 16641 15594 16280 17105 17107
+ 1 15601
= 15602 17109
= 15598 1
+ 16261 16264
* 15288 17112
+ 13473 16283
* 15359 17114
= 17115 1
+ 17112 16270
+ 17114 1
+ 13473 16414
= 17118 17119
spec 16633 16264 16634
spec 17120 16270 17121
* 51 17112
* 273 17112
+ 17123 17124
* 51 17114
* 288 17114
+ 17126 17127
= 17128 1
+ 17112 17124
+ 17114 17127
= 17131 17118
= 17127 1
+ 16269 16267
spec 16556 16267 16557
* 273 16261
* 273 16264
+ 17136 17137
* 288 13473
* 288 16283
+ 17139 17140
= 17141 1
+ 16269 17137
+ 16289 17140
= 17144 16554
= 17140 1
* 273 16263
* 1 17147
* 288 16282
* 5 17149
= 17150 59
= 17149 1
* 273 16262
* 5 17153
* 288 16255
* 17 17155
= 17156 70
= 17155 1
* 127 9286
* 263 9159
= 17160 16795
spec 14160 263 14161
refl 17159
law 17163
subst 17161 9286 16255 17162 17164
* 9827 263
* 9861 1
* 263 13459
= 17167 17168
all 16807
spec 86 127 3844
spec 17170 273 17171
spec 17169 263 17172
* 16749 263
* 288 263
* 17175 273
= 17176 13487
spec 14160 127 14161
refl 17174
law 17179
subst 17177 16749 9827 17178 17180
= 1 17176
* 17175 1
* 288 16795
= 17183 17184
spec 14190 127 14191
spec 17185 263 17186
subst 17182 17174 17153 17187 17180
subst 17158 17174 17166 17181 17188
subst 17158 17166 17159 17173 17189
subst 17158 17159 16265 17165 17190
refl 17154
law 17192
subst 17157 17153 16265 17191 17193
* 9626 16262
spec 14170 16262 14171
* 14173 16262
* 14175 16255
* 1 16255
= 17198 17199
refl 17197
law 17201
subst 17200 14173 9626 14178 17202
= 1 17198
spec 14185 16262 14192
subst 17204 17197 17147 17205 17202
subst 17152 17197 17195 17203 17206
subst 17152 17195 17154 17196 17207
subst 17152 17154 16266 17194 17208
refl 17148
law 17210
subst 17151 17147 16266 17209 17211
* 13487 16263
* 2457 1
* 5 13459
= 17214 17215
spec 85 273 16792
spec 17216 16263 17217
* 13460 16263
* 13519 16282
* 1 16282
= 17220 17221
refl 17219
law 17223
subst 17222 13460 13487 17035 17224
= 1 17220
spec 14190 1 14191
spec 13522 16263 17227
subst 17226 17219 17137 17228 17224
subst 17146 17219 17213 17225 17229
subst 17146 17213 17148 17218 17230
subst 17146 17148 16267 17212 17231
refl 17143
law 17233
subst 17145 17137 16267 17232 17234
+ 1 17140
= 17141 17236
= 17139 1
* 273 10681
* 1 17239
* 288 13472
* 5 17241
= 17242 59
= 17241 1
* 5 16749
* 17 17175
= 17246 70
refl 17245
law 17248
subst 17247 16749 9827 17178 17249
* 9626 127
spec 14170 127 14171
* 14173 127
* 14175 263
= 17254 16787
refl 17253
law 17256
subst 17255 14173 9626 14178 17257
= 1 17254
spec 14185 127 14192
subst 17259 17253 17239 17260 17257
subst 17244 17253 17251 17258 17261
subst 17244 17251 17245 17252 17262
subst 17244 17245 16268 17250 17263
refl 17240
law 17265
subst 17243 17239 16268 17264 17266
* 13487 10681
spec 17216 10681 17217
* 13460 10681
* 13519 13472
* 1 13472
= 17271 17272
refl 17270
law 17274
subst 17273 13460 13487 17035 17275
= 1 17271
spec 13522 10681 17227
subst 17277 17270 17136 17278 17275
subst 17238 17270 17268 17276 17279
subst 17238 17268 17240 17269 17280
subst 17238 17240 16269 17267 17281
refl 17138
law 17283
subst 17237 17136 16269 17282 17284
subst 17142 17143 17134 17235 17285
* 288 16340
+ 17139 13459
= 17287 17288
* 277 8
* 277 1
+ 14186 17291
= 17290 17292
all 17293
spec 74 273 3844
spec 17294 16261 17295
spec 17289 16264 17296
subst 17133 17138 17134 17286 17297
subst 17133 17134 16270 17135 17298
refl 17130
law 17300
subst 17132 17124 16270 17299 17301
+ 1 17127
= 17128 17303
= 17126 1
* 51 16261
* 51 16264
+ 17306 17307
* 51 13473
* 51 16283
+ 17309 17310
= 17311 1
+ 16261 17307
+ 13473 17310
= 17314 16340
spec 56 16264 3844
refl 17313
law 17317
subst 17315 17307 16264 17316 17318
+ 1 17310
= 17311 17320
spec 56 16261 3844
refl 17308
law 17323
subst 17321 17306 16261 17322 17324
subst 17312 17313 17112 17319 17325
* 51 16340
+ 17309 55
= 17327 17328
spec 16913 16261 16914
spec 17329 16264 17330
subst 17305 17308 17112 17326 17331
refl 17125
law 17333
subst 17304 17123 17112 17332 17334
subst 17129 17130 17117 17302 17335
spec 15828 17112 15829
subst 17116 17125 17117 17336 17337
subst 17116 17117 16272 17122 17338
* 15288 15590
* 15359 15597
= 17341 15826
= 15597 1
* 1 2426
+ 64 17344
* 17345 127
+ 13477 14142
* 17347 263
= 17348 1
* 64 127
* 17344 127
+ 17350 17351
* 14142 263
+ 13540 17353
= 17354 1
+ 16261 17351
+ 13473 17353
= 17357 16340
= 17353 1
* 2426 127
* 1 17360
* 13495 263
* 5 17362
= 17363 59
= 17362 1
* 5 9390
* 17 9286
= 17367 70
spec 13488 127 13489
refl 17366
law 17370
subst 17368 9390 16262 17369 17371
spec 13498 127 13504
subst 17365 17366 16263 17372 17373
refl 17361
law 17375
subst 17364 17360 16263 17374 17376
* 14142 1
* 5 13496
= 17378 17379
spec 85 2426 16792
spec 17380 127 17381
subst 17359 17361 16264 17377 17382
refl 17356
law 17384
subst 17358 17351 16264 17383 17385
+ 1 17353
= 17354 17387
spec 16979 127 16980
refl 17352
law 17390
subst 17388 17350 16261 17389 17391
subst 17355 17356 17112 17386 17392
* 17347 1
+ 16977 17378
= 17394 17395
spec 16993 17344 16994
spec 17396 127 17397
subst 17349 17352 17112 17393 17398
= 15597 16787
= 15596 1
+ 1 16787
* 5 17402
* 17 17000
= 17404 1
* 5 16787
+ 59 17406
* 17 9626
+ 69 17408
= 17409 1
+ 64 17406
+ 13477 17408
= 17412 17011
= 17408 1
* 64 263
spec 16979 263 16980
= 13464 13487
refl 1922
law 17418
subst 17417 59 64 17023 17419
= 1 13464
spec 84 263 17028
subst 17421 1922 17406 17422 17419
subst 17414 1922 17415 17420 17423
subst 17414 17415 17344 17416 17424
refl 17411
law 17426
subst 17413 17406 17344 17425 17427
+ 1 17408
= 17409 17429
refl 17407
law 17431
subst 17430 59 64 17023 17432
subst 17410 17411 17345 17428 17433
* 112 8
+ 148 934
= 17435 17436
all 17437
spec 74 5 3844
spec 17438 1 17439
spec 72 16787 17440
subst 17405 17407 17345 17434 17441
= 15596 70
= 450 1
* 15405 1
= 17064 1
+ 55 16795
= 17067 1
+ 1 16795
= 17070 8
refl 17449
law 17451
subst 17450 16795 16787 16800 17452
+ 1 14173
= 17067 17454
spec 56 1 3844
refl 17447
law 17457
subst 17455 55 1 17456 17458
subst 17448 17449 17402 17453 17459
spec 15794 1 15795
subst 17446 17447 17402 17460 17461
= 450 64
refl 14455
law 17464
subst 17463 372 15405 15454 17465
subst 17444 17445 17402 17462 17466
refl 15589
law 17468
subst 17443 14455 17402 17467 17469
subst 17401 17403 17345 17442 17470
subst 17400 15589 17345 17471 16002
subst 17343 17346 17112 17399 17472
refl 17340
law 17474
subst 17342 15590 17112 17473 17475
* 1 15597
= 15598 17477
refl 15591
law 17479
subst 17478 449 15288 15396 17480
subst 17111 17340 17113 17476 17481
subst 17111 17113 16272 17339 17482
refl 15595
law 17484
subst 17110 15591 16272 17483 17485
subst 15603 16639 16281 17108 17486
subst 15603 16281 16276 16638 17487
subst 16277 15595 16276 17488 17485
* 5 16255
* 1 17490
+ 17491 16929
+ 17344 17492
+ 64 17493
* 17494 3029
* 17 16284
* 5 17496
+ 17497 16932
+ 14142 17498
+ 13477 17499
* 17500 4787
= 17501 1
+ 16252 16261
+ 17503 16309
+ 16293 13473
+ 17505 16314
= 17506 1
+ 17505 1
= 17508 16374
spec 16697 16261 16698
spec 17509 16309 17510
subst 17507 16319 16276 16372 17511
* 64 3029
* 17493 3029
+ 17513 17514
* 13477 4787
* 17499 4787
+ 17516 17517
= 17518 1
+ 17503 17514
+ 17505 17517
= 17521 17508
= 17517 1
+ 16254 16264
+ 17524 16386
+ 16295 16283
+ 17526 16391
= 17527 1
+ 17526 1
= 17529 16440
* 112 9861
* 17 17531
+ 17532 5
+ 17533 1
+ 17532 8
= 17534 17535
all 17536
spec 23 16254 3844
spec 17537 16264 17538
spec 17530 16386 17539
subst 17528 16403 16309 16438 17540
* 17344 3029
* 17492 3029
+ 17542 17543
* 14142 4787
* 17498 4787
+ 17545 17546
= 17547 1
+ 17524 17543
+ 17526 17546
= 17550 17529
= 17546 1
+ 16258 16267
+ 17553 16460
+ 16298 16287
+ 17555 16465
= 17556 1
+ 17555 1
= 17558 16508
* 263 16492
* 112 17560
* 17 17561
+ 17562 5
+ 17563 1
+ 17562 8
= 17564 17565
all 17566
spec 23 16258 3844
spec 17567 16267 17568
spec 17559 16460 17569
subst 17557 16484 16386 16506 17570
* 17491 3029
* 16929 3029
+ 17572 17573
* 17497 4787
* 16932 4787
+ 17575 17576
= 17577 1
+ 17553 17573
+ 17555 17576
= 17580 17558
= 17576 1
* 16929 127
+ 16937 17583
* 16932 263
+ 16940 17585
= 17586 1
+ 16260 17583
+ 16301 17585
= 17589 16338
= 17585 1
* 1 17251
* 14167 263
* 5 17593
= 17594 59
= 17593 1
subst 17596 17245 16268 17250 17252
refl 17592
law 17598
subst 17595 17251 16268 17597 17599
spec 16968 127 16969
subst 17591 17592 16269 17600 17601
refl 17588
law 17603
subst 17590 17583 16269 17602 17604
+ 1 17585
= 17586 17606
refl 17584
law 17608
subst 17607 16937 16260 16971 17609
subst 17587 17588 16460 17605 17610
* 16932 128
+ 16940 16966
= 17612 17613
* 112 277
* 17 17615
* 17616 8
* 17616 5
* 17616 1
+ 17618 17619
= 17617 17620
all 17621
spec 74 16929 3844
spec 17622 112 17623
spec 17614 127 17624
subst 17582 17584 16460 17611 17625
refl 17579
law 17627
subst 17581 17573 16460 17626 17628
+ 1 17576
= 17577 17630
= 17575 1
* 17491 112
* 17491 127
+ 17633 17634
* 17497 127
* 17497 263
+ 17636 17637
= 17638 1
+ 16258 17634
+ 16298 17637
= 17641 16336
= 17637 1
* 17490 127
* 1 17644
* 17496 263
* 5 17646
= 17647 59
= 17646 1
* 16255 127
* 5 17650
* 16284 263
* 17 17652
= 17653 70
= 17652 1
* 263 9827
* 273 9861
= 17657 1
* 16262 273
* 16255 1
* 263 13460
= 17660 17661
spec 17170 263 17171
spec 17662 273 17663
* 9390 273
* 9286 288
= 17666 14146
refl 17665
law 17668
subst 17667 9390 16262 17369 17669
= 1 17666
* 9286 1
* 273 16795
= 17672 17673
spec 13523 127 13524
spec 17674 273 17675
subst 17671 17665 17656 17676 17669
subst 17658 17665 17659 17670 17677
subst 17658 17659 16265 17664 17678
* 263 16749
* 273 17175
= 17681 13460
refl 17680
law 17683
subst 17682 16749 9827 17178 17684
* 16284 1
* 273 13459
= 17686 17687
spec 13523 273 13524
spec 17688 127 17689
subst 17655 17680 17656 17685 17690
subst 17655 17656 16265 17679 17691
refl 17651
law 17693
subst 17654 17650 16265 17692 17694
* 17496 1
* 17 17686
= 17696 17697
spec 13502 16255 13503
spec 17698 127 17699
subst 17649 17651 16266 17695 17700
refl 17645
law 17702
subst 17648 17644 16266 17701 17703
* 17497 1
* 5 17696
= 17705 17706
spec 85 17490 16792
spec 17707 127 17708
subst 17643 17645 16267 17704 17709
refl 17640
law 17711
subst 17642 17634 16267 17710 17712
+ 1 17637
= 17638 17714
= 17636 1
* 17490 112
* 1 17717
* 17496 127
* 5 17719
= 17720 59
= 17719 1
* 16255 112
* 5 17723
* 16284 127
* 17 17725
= 17726 70
= 17725 1
* 263 13484
* 273 16954
= 17730 13460
refl 17729
law 17732
subst 17731 13484 9719 16957 17733
spec 17688 112 17689
subst 17728 17729 16730 17734 17735
subst 17728 16730 16256 16765 17736
refl 17724
law 17738
subst 17727 17723 16256 17737 17739
spec 17698 112 17699
subst 17722 17724 16257 17740 17741
refl 17718
law 17743
subst 17721 17717 16257 17742 17744
spec 17707 112 17708
subst 17716 17718 16258 17745 17746
refl 17635
law 17748
subst 17715 17633 16258 17747 17749
subst 17639 17640 17553 17713 17750
* 17497 128
+ 17636 17705
= 17752 17753
* 112 16492
* 17 17755
* 17756 8
* 17756 5
* 17756 1
+ 17758 17759
= 17757 17760
all 17761
spec 74 17491 3844
spec 17762 112 17763
spec 17754 127 17764
subst 17632 17635 17553 17751 17765
refl 17574
law 17767
subst 17631 17572 17553 17766 17768
subst 17578 17579 17554 17629 17769
* 17498 1
+ 17705 16966
= 17771 17772
+ 17756 5
* 17774 1
+ 17759 59
= 17775 17776
all 17777
spec 80 17491 3844
spec 17778 16929 17779
spec 17773 3029 17780
subst 17552 17574 17554 17770 17781
subst 17552 17554 16386 17571 17782
refl 17549
law 17784
subst 17551 17543 16386 17783 17785
+ 1 17546
= 17547 17787
= 17545 1
* 17344 112
+ 17790 17351
* 14142 127
+ 17792 17353
= 17793 1
+ 16254 17351
+ 16295 17353
= 17796 16329
refl 17795
law 17798
subst 17797 17351 16264 17383 17799
= 17793 17387
= 17792 1
* 1 16832
* 13495 127
* 5 17804
= 17805 59
= 17804 1
subst 17807 16826 16253 16831 16833
refl 17803
law 17809
subst 17806 16832 16253 17808 17810
spec 17380 112 17381
subst 17802 17803 16254 17811 17812
refl 17791
law 17814
subst 17801 17790 16254 17813 17815
subst 17794 17795 17524 17800 17816
* 14142 128
+ 17792 17378
= 17818 17819
* 17 9780
* 17821 8
* 17821 5
* 17821 1
+ 17823 17824
= 17822 17825
all 17826
spec 74 17344 3844
spec 17827 112 17828
spec 17820 127 17829
subst 17789 17791 17524 17817 17830
refl 17544
law 17832
subst 17788 17542 17524 17831 17833
subst 17548 17549 17525 17786 17834
* 17499 1
+ 17378 17771
= 17836 17837
+ 17821 5
* 17839 1
+ 17824 59
= 17840 17841
all 17842
spec 80 17344 3844
spec 17843 17492 17844
spec 17838 3029 17845
subst 17523 17544 17525 17835 17846
subst 17523 17525 16309 17541 17847
refl 17520
law 17849
subst 17522 17514 16309 17848 17850
+ 1 17517
= 17518 17852
= 17516 1
+ 16936 17350
+ 16939 13540
= 17856 1
+ 16252 17350
+ 16293 13540
= 17859 16322
refl 17858
law 17861
subst 17860 17350 16261 17389 17862
+ 1 13540
= 17856 17864
refl 17855
law 17866
subst 17865 16936 16252 16981 17867
subst 17857 17858 17503 17863 17868
* 13477 128
+ 16939 16977
= 17870 17871
* 13479 8
* 13479 5
+ 17874 13541
= 17873 17875
all 17876
spec 74 64 3844
spec 17877 112 17878
spec 17872 127 17879
subst 17854 17855 17503 17869 17880
refl 17515
law 17882
subst 17853 17513 17503 17881 17883
subst 17519 17520 17504 17851 17884
* 17500 1
+ 16977 17836
= 17886 17887
spec 16993 17493 16994
spec 17888 3029 17889
subst 17502 17515 17504 17885 17890
subst 17502 17504 16276 17512 17891
* 17494 793
* 17500 2069
= 17894 17886
+ 1 263
= 8206 17896
spec 15 127 3844
spec 17897 112 17898
refl 17893
law 17900
subst 17895 793 3029 17899 17901
* 1 2069
= 15587 17903
= 15586 1
* 17000 17402
* 17002 17000
= 17907 1
+ 17345 17492
+ 17347 1
+ 14142 1
+ 13477 17911
= 17910 17912
+ 16989 1
+ 13479 8
= 17914 17915
all 17916
spec 23 64 3844
spec 17917 17344 17918
spec 17913 17492 17919
* 9626 17402
+ 17403 17921
* 14167 17000
+ 17404 17923
= 17924 1
+ 17345 17921
+ 17347 17923
= 17927 17910
= 17923 1
+ 16929 17491
+ 16932 1
+ 1 16932
= 17931 17932
spec 15 16929 3844
spec 17933 17491 17934
* 9626 16787
+ 16789 17936
* 14167 9626
+ 17006 17938
= 17939 1
+ 16929 17936
+ 16932 17938
= 17942 17931
= 17938 1
* 5 17199
* 5 16284
* 17 17946
= 17947 1
* 64 16255
spec 16979 16255 16980
* 59 16255
* 69 16284
* 1 16284
= 17952 17953
refl 17951
law 17955
subst 17954 59 64 17023 17956
= 1 17952
spec 84 16255 17028
subst 17958 17951 17945 17959 17956
subst 17948 17951 17949 17957 17960
subst 17948 17949 17491 17950 17961
* 273 16787
* 5 17963
* 288 9626
* 17 17965
= 17966 70
= 17965 1
* 1 9286
* 5 9159
= 17970 59
refl 17969
law 17972
subst 17971 9286 16255 17162 17973
* 13487 263
spec 17216 263 17217
* 13460 263
* 13519 273
= 17978 13487
refl 17977
law 17980
subst 17979 13460 13487 17035 17981
= 1 17978
spec 13522 263 17227
subst 17983 17977 17963 17984 17981
subst 17968 17977 17975 17982 17985
subst 17968 17975 17969 17976 17986
subst 17968 17969 17199 17974 17987
refl 17964
law 17989
subst 17967 17963 17199 17988 17990
spec 14170 16787 14171
subst 17944 17964 17945 17991 17992
subst 17944 17945 17491 17962 17993
refl 17941
law 17995
subst 17943 17936 17491 17994 17996
+ 1 17938
= 17939 17998
refl 17937
law 18000
subst 17999 16789 16929 17041 18001
subst 17940 17941 17930 17997 18002
* 14167 8
+ 17006 14168
= 18004 18005
* 17615 8
* 17615 5
* 17615 1
+ 18008 18009
= 18007 18010
all 18011
spec 74 9626 3844
spec 18012 1 18013
spec 18006 16787 18014
subst 17929 17937 17930 18003 18015
subst 17929 17930 17492 17935 18016
refl 17926
law 18018
subst 17928 17921 17492 18017 18019
+ 1 17923
= 17924 18021
refl 17922
law 18023
subst 18022 17403 17345 17442 18024
subst 17925 17926 17909 18020 18025
spec 17053 17402 17059
subst 17908 17922 17909 18026 18027
subst 17908 17909 17494 17920 18028
* 17000 14455
* 17002 450
= 18031 17051
refl 18030
law 18033
subst 18032 14455 17402 17467 18034
* 1 450
= 15586 18036
refl 14456
law 18038
subst 18037 450 17000 17089 18039
subst 17905 18030 17906 18035 18040
subst 17905 17906 17494 18029 18041
refl 14457
law 18043
subst 17904 14456 17494 18042 18044
subst 15588 17893 17495 17902 18045
subst 15588 17495 16276 17892 18046
subst 15588 16276 15595 17489 18047
subst 15588 15595 14458 16251 18048
mp 14459 15585 18049
mp 14454 3844 18050
intro 18051
gen 18052
mp 13365 13366 18053
intro 18054
dne 18055
mp 14423 3844 18056
intro 18057
gen 18058
mp 13365 13366 18059
intro 18060
dne 18061
mp 14391 3844 18062
intro 18063
gen 18064
mp 13365 13366 18065
intro 18066
dne 18067
intro 18068
intro 18069
intro 18070
gen 18071
gen 18072
gen 18073
gen 18074
gen 18075
mp 2107 14366 18076
intro 18077
mp 1633 3844 3844
intro 18079
intro 18080
mp 1635 3844 18081
intro 18082
dne 18083
spec 1540 112 3844
mp 1470 18085 3844
intro 18086
mp 1542 18084 18087
= 13469 112
= 13470 127
* 9489 288
= 18091 263
* 9390 277
= 18093 273
* 9286 830
= 18095 1
= 7841 646
imp 18097 89
all 18098
imp 18099 89
+ 651 830
= 17 18101
imp 18102 89
all 18103
imp 18104 89
imp 18105 89
imp 18100 18106
imp 18107 89
imp 18108 89
imp 1547 18109
imp 18110 89
imp 18111 89
imp 328 18112
imp 18113 89
imp 18114 89
all 18115
imp 18116 89
imp 18117 89
all 18118
imp 18119 89
= 2548 415
imp 18121 89
all 18122
imp 18123 89
+ 420 795
= 17 18125
imp 18126 89
all 18127
imp 18128 89
imp 18129 89
imp 18124 18130
imp 18131 89
imp 18132 89
imp 409 18133
imp 18134 89
imp 18135 89
imp 328 18136
imp 18137 89
imp 18138 89
all 18139
imp 18140 89
imp 18141 89
all 18142
imp 18143 89
= 448 415
imp 18145 89
all 18146
imp 18147 89
+ 420 112
= 17 18149
imp 18150 89
all 18151
imp 18152 89
imp 18153 89
imp 18148 18154
imp 18155 89
imp 18156 89
imp 409 18157
imp 18158 89
imp 18159 89
imp 328 18160
imp 18161 89
imp 18162 89
all 18163
imp 18164 89
imp 18165 89
all 18166
imp 18167 89
imp 18168 10452
imp 18144 18169
= 448 3123
imp 18171 89
all 18172
imp 18173 89
+ 3128 112
= 17 18175
imp 18176 89
all 18177
imp 18178 89
imp 18179 89
imp 18174 18180
imp 18181 89
imp 18182 89
imp 3120 18183
imp 18184 89
imp 18185 89
imp 328 18186
imp 18187 89
imp 18188 89
all 18189
imp 18190 89
imp 18191 89
all 18192
imp 18193 89
imp 18194 104
imp 3148 18195
all 18196
spec 1859 795 3844
spec 18197 273 18198
spec 18170 17 18199
mp 18120 18200 3844
mp 1571 18201 3844
refl 273
law 18203
subst 6768 273 17 18202 18204
* 16787 830
= 18206 112
= 1 273
= 7392 1581
imp 18209 89
all 18210
imp 18211 89
+ 1586 277
= 17 18213
imp 18214 89
all 18215
imp 18216 89
imp 18217 89
imp 18212 18218
imp 18219 89
imp 18220 89
imp 1578 18221
imp 18222 89
imp 18223 89
imp 328 18224
imp 18225 89
imp 18226 89
all 18227
imp 18228 89
imp 18229 89
all 18230
imp 18231 89
= 448 646
imp 18233 89
all 18234
imp 18235 89
+ 651 112
= 17 18237
imp 18238 89
all 18239
imp 18240 89
imp 18241 89
imp 18236 18242
imp 18243 89
imp 18244 89
imp 1547 18245
imp 18246 89
imp 18247 89
imp 328 18248
imp 18249 89
imp 18250 89
all 18251
imp 18252 89
imp 18253 89
all 18254
imp 18255 89
= 273 1
imp 18256 18257
imp 18120 18258
imp 18168 104
imp 440 18260
all 18261
spec 1859 830 3844
spec 18262 263 18263
spec 18259 5 18264
mp 18232 18265 3844
mp 1606 18266 3844
refl 263
law 18268
subst 18208 263 5 18267 18269
* 70 830
= 18271 112
= 1 263
= 1532 1896
imp 18274 89
all 18275
imp 18276 89
+ 1901 288
= 17 18278
imp 18279 89
all 18280
imp 18281 89
imp 18282 89
imp 18277 18283
imp 18284 89
imp 18285 89
imp 1893 18286
imp 18287 89
imp 18288 89
imp 328 18289
imp 18290 89
imp 18291 89
all 18292
imp 18293 89
imp 18294 89
all 18295
imp 18296 89
= 7392 529
imp 18298 89
all 18299
imp 18300 89
+ 534 277
= 17 18302
imp 18303 89
all 18304
imp 18305 89
imp 18306 89
imp 18301 18307
imp 18308 89
imp 18309 89
imp 526 18310
imp 18311 89
imp 18312 89
imp 328 18313
imp 18314 89
imp 18315 89
all 18316
imp 18317 89
imp 18318 89
all 18319
imp 18320 89
= 263 1
imp 15491 18322
imp 18321 18323
= 448 1581
imp 18325 89
all 18326
imp 18327 89
+ 1586 112
= 17 18329
imp 18330 89
all 18331
imp 18332 89
imp 18333 89
imp 18328 18334
imp 18335 89
imp 18336 89
imp 1578 18337
imp 18338 89
imp 18339 89
imp 328 18340
imp 18341 89
imp 18342 89
all 18343
imp 18344 89
imp 18345 89
all 18346
imp 18347 89
imp 18348 104
imp 1606 18349
all 18350
spec 1859 288 3844
spec 18351 127 18352
spec 18324 1 18353
mp 18297 18354 3844
imp 1170 368
all 18356
all 18357
* 256 5
s 18359
= 411 18360
imp 18361 89
all 18362
imp 18363 89
* 1 18360
+ 18365 127
= 17 18366
imp 18367 89
all 18368
imp 18369 89
imp 18370 89
imp 18364 18371
imp 18372 89
imp 18373 89
imp 18358 18374
imp 18375 89
imp 18376 89
imp 328 18377
imp 18378 89
imp 18379 89
all 18380
imp 18381 89
imp 18382 89
all 18383
imp 18384 89
= 1543 9191
+ 1 127
+ 1 277
= 18387 18388
= 127 277
imp 18389 18390
= 17896 13
= 263 5
imp 18392 18393
all 18394
spec 46 112 3844
spec 18395 288 18396
spec 18391 830 18397
= 8659 1
= 1 9120
refl 9191
law 18401
subst 18400 9191 795 3844 18402
subst 18399 795 9191 18403 3844
mp 18386 18398 18404
subst 18385 112 288 18405 3844
mp 13413 18355 18406
refl 127
law 18408
subst 18273 127 1 18407 18409
subst 18272 1 127 18410 3844
subst 18207 5 263 18270 18411
subst 18096 17 273 18205 18412
intro 18413
mp 1608 3844 3844
intro 18415
intro 18416
mp 1610 3844 18417
intro 18418
dne 18419
mp 1608 18414 18420
intro 18421
mp 476 3844 3844
intro 18423
intro 18424
mp 1610 3844 18425
intro 18426
dne 18427
mp 476 18422 18428
intro 18429
mp 1611 3844 3844
intro 18431
intro 18432
mp 1613 3844 18433
intro 18434
dne 18435
mp 1611 18430 18436
intro 18437
mp 1606 3844 3844
intro 18439
intro 18440
mp 1613 3844 18441
intro 18442
dne 18443
mp 1606 18438 18444
intro 18445
mp 1614 3844 3844
intro 18447
intro 18448
mp 1616 3844 18449
intro 18450
dne 18451
mp 1614 18446 18452
intro 18453
mp 1571 3844 3844
intro 18455
intro 18456
mp 1616 3844 18457
intro 18458
dne 18459
mp 1571 18454 18460
intro 18461
mp 1617 3844 3844
intro 18463
intro 18464
mp 1619 3844 18465
intro 18466
dne 18467
mp 1617 18462 18468
intro 18469
mp 1544 3844 3844
intro 18471
intro 18472
mp 1619 3844 18473
intro 18474
dne 18475
mp 1544 18470 18476
intro 18477
mp 1620 18478 3844
mp 18094 3844 18479
intro 18480
gen 18481
mp 1622 3844 18482
intro 18483
dne 18484
mp 18092 3844 18485
intro 18486
gen 18487
mp 1625 3844 18488
intro 18489
dne 18490
mp 18090 3844 18491
intro 18492
gen 18493
mp 1628 3844 18494
intro 18495
dne 18496
mp 18089 3844 18497
intro 18498
gen 18499
mp 1631 18088 18500
intro 18501
dne 18502
intro 18503
intro 18504
intro 18505
intro 18506
intro 18507
gen 18508
gen 18509
gen 18510
gen 18511
gen 18512
gen 18513
gen 18514
mp 1872 18078 18515
intro 18516
= 411 3269
imp 18518 89
all 18519
imp 18520 89
+ 3274 127
= 17 18522
imp 18523 89
all 18524
imp 18525 89
imp 18526 89
imp 18521 18527
imp 18528 89
imp 18529 89
imp 14289 18530
imp 18531 89
imp 18532 89
imp 328 18533
imp 18534 89
imp 18535 89
all 18536
imp 18537 89
imp 18538 89
all 18539
imp 18540 89
imp 14300 104
imp 18541 18542
all 18543
all 18544
imp 1859 18545
all 18546
imp 1759 104
imp 1700 18548
all 18549
all 18550
ind 1859
spec 1761 5 3844
mp 1700 18553 3844
subst 10341 51 1 14281 18554
intro 18555
intro 18556
gen 18557
gen 18558
mp 18551 18552 18559
= 17 983
imp 18561 89
imp 476 18562
imp 18563 89
imp 18564 89
all 18565
imp 9857 368
all 18567
all 18568
imp 4498 89
imp 18569 18570
imp 18571 89
imp 18572 89
imp 328 18573
imp 18574 89
imp 18575 89
all 18576
imp 18577 89
imp 18578 89
all 18579
imp 18580 89
= 5 1225
imp 18582 89
imp 13429 18583
imp 18584 89
imp 18585 89
all 18586
imp 18587 89
imp 18581 18588
spec 1830 17 3844
spec 18589 5 18590
mp 18541 18591 3844
= 17 1225
imp 18593 89
imp 13429 18594
imp 18595 89
imp 18596 89
all 18597
= 411 4485
imp 18599 89
all 18600
imp 18601 89
+ 4490 127
= 17 18603
imp 18604 89
all 18605
imp 18606 89
imp 18607 89
imp 18602 18608
imp 18609 89
imp 18610 89
imp 18569 18611
imp 18612 89
imp 18613 89
imp 328 18614
imp 18615 89
imp 18616 89
all 18617
imp 18618 89
imp 18619 89
all 18620
imp 18621 89
imp 6379 368
all 18623
all 18624
imp 9910 89
imp 18625 18626
imp 18627 89
imp 18628 89
imp 328 18629
imp 18630 89
imp 18631 89
all 18632
imp 18633 89
imp 18634 89
all 18635
imp 18636 89
= 5 14455
imp 18638 89
imp 13363 18639
imp 18640 89
imp 18641 89
all 18642
imp 18643 89
imp 18637 18644
spec 1830 112 3844
spec 18645 5 18646
mp 18622 18647 3844
= 15605 1
mp 18593 3844 3844
intro 18650
intro 18651
mp 18595 3844 18652
intro 18653
dne 18654
subst 11985 17 1225 18655 11987
= 15605 14455
imp 13363 10341
imp 829 18658
imp 13768 104
imp 2203 18660
all 18661
spec 18662 5 3844
spec 18659 1 18663
= 112 1222
imp 18665 89
imp 865 18666
mp 865 3844 3844
intro 18668
intro 18669
mp 18667 3844 18670
intro 18671
dne 18672
mp 865 18664 18673
mp 13429 3844 3844
intro 18675
intro 18676
mp 18595 3844 18677
intro 18678
dne 18679
mp 13429 18674 18680
refl 1222
law 18682
subst 18657 5 1 18681 18683
subst 18649 1225 17 18656 18684
mp 18665 3844 3844
intro 18686
intro 18687
mp 18667 3844 18688
intro 18689
dne 18690
subst 13468 1222 17 18685 18691
mp 11962 3844 18692
intro 18693
gen 18694
mp 18598 18648 18695
intro 18696
dne 18697
mp 37 3844 18698
intro 18699
gen 18700
mp 18566 18592 18701
intro 18702
dne 18703
intro 18704
intro 18705
gen 18706
gen 18707
intro 18708
gen 18709
mp 18547 18560 18710
mp 1860 18517 18711
intro 18712
imp 18566 89
= 112 1225
imp 18715 89
imp 13429 18716
imp 18717 89
imp 18718 89
all 18719
imp 18720 89
s 15605
= 7 18722
imp 18723 89
all 18724
imp 18725 89
* 1 18722
+ 18727 5
= 112 18728
imp 18729 89
all 18730
imp 18731 89
imp 18732 89
imp 18726 18733
imp 18734 89
imp 18735 89
all 18736
imp 10015 89
all 18738
imp 18739 89
all 18740
spec 1015 5 3844
spec 18741 1 18742
spec 1013 112 18743
= 127 14455
imp 18745 89
imp 13363 18746
imp 18747 89
imp 18748 89
all 18749
imp 18750 89
spec 18749 1 3844
= 127 321
imp 18753 89
all 18754
imp 18755 89
imp 18756 89
imp 320 18757
imp 18758 89
= 273 341
imp 18760 89
all 18761
imp 18762 89
imp 18763 89
imp 339 18764
imp 18765 89
= 273 360
imp 18767 89
all 18768
imp 18769 89
imp 18770 89
imp 358 18771
imp 18772 89
imp 18766 18773
imp 444 18774
all 18775
all 18776
= 169 451
imp 18778 89
all 18779
imp 18780 89
+ 456 17
= 127 18782
imp 18783 89
all 18784
imp 18785 89
imp 18786 89
imp 18781 18787
imp 18788 89
imp 18789 89
imp 18777 18790
imp 18791 89
imp 18792 89
imp 18759 18793
imp 18794 89
imp 18795 89
all 18796
imp 18797 89
spec 13427 17 3844
= 316 6745
imp 18800 89
all 18801
imp 18802 89
+ 6750 51
= 112 18804
imp 18805 89
all 18806
imp 18807 89
imp 18808 89
imp 18803 18809
imp 18810 89
* 352 127
s 18812
= 351 18813
imp 18814 89
all 18815
imp 18816 89
* 1 18813
+ 18818 349
= 263 18819
imp 18820 89
all 18821
imp 18822 89
imp 18823 89
imp 18817 18824
imp 18825 89
imp 1398 18826
imp 1790 18827
all 18828
all 18829
imp 18830 18736
imp 18831 89
imp 18832 89
imp 18811 18833
imp 18834 89
spec 18796 5 3844
mp 18811 3844 3844
= 7 1058
imp 18838 89
all 18839
imp 18840 89
+ 7352 5
= 273 18842
imp 18843 89
all 18844
imp 18845 89
imp 18846 89
imp 18841 18847
imp 18848 89
+ 18360 1
= 18850 7362
imp 18851 89
all 18852
imp 18853 89
+ 7367 18359
= 273 18855
imp 18856 89
all 18857
imp 18858 89
imp 18859 89
imp 18854 18860
imp 18861 89
imp 18849 18862
imp 11765 18863
* 352 273
s 18865
= 351 18866
imp 18867 89
all 18868
imp 18869 89
* 1 18866
+ 18871 349
= 288 18872
imp 18873 89
all 18874
imp 18875 89
imp 18876 89
imp 18870 18877
imp 18878 89
imp 1185 18879
imp 6379 18880
all 18881
spec 18882 5 3844
spec 18864 1 18883
= 2617 838
imp 18885 89
all 18886
imp 18887 89
= 282 5
imp 18889 89
all 18890
imp 18891 89
imp 18892 10129
imp 11733 18893
spec 10857 273 10858
spec 18894 449 18895
mp 1790 18896 3844
spec 102 273 3844
mp 18888 18897 18898
mp 9668 18884 18899
mp 1398 18900 3844
intro 18901
intro 18902
gen 18903
gen 18904
mp 18830 3844 18905
mp 18735 18906 3844
intro 18907
mp 18832 18837 18908
intro 18909
mp 18835 18836 18910
intro 18911
mp 18798 18799 18912
intro 18913
mp 13429 3844 18914
+ 1795 1
* 2026 17
s 18917
= 18916 18918
imp 18919 89
all 18920
imp 18921 89
* 1 18918
+ 18923 1794
= 112 18924
imp 18925 89
all 18926
imp 18927 89
imp 18928 89
imp 18922 18929
imp 18930 89
= 411 18918
imp 18932 89
all 18933
imp 18934 89
+ 18923 127
= 112 18936
imp 18937 89
all 18938
imp 18939 89
imp 18940 89
imp 18935 18941
imp 18942 89
* 4483 112
s 18944
= 373 18945
imp 18946 89
all 18947
imp 18948 89
* 1 18945
+ 18950 263
= 127 18951
imp 18952 89
all 18953
imp 18954 89
imp 18955 89
imp 18949 18956
imp 18957 89
= 7 18945
imp 18959 89
all 18960
imp 18961 89
+ 18950 5
= 127 18963
imp 18964 89
all 18965
imp 18966 89
imp 18967 89
imp 18962 18968
imp 18969 89
imp 18970 13468
imp 18958 18971
* 5269 127
s 18973
= 169 18974
imp 18975 89
all 18976
imp 18977 89
* 1 18974
+ 18979 17
= 263 18980
imp 18981 89
all 18982
imp 18983 89
imp 18984 89
imp 18978 18985
imp 18986 89
= 7 18974
imp 18988 89
all 18989
imp 18990 89
+ 18979 5
= 263 18992
imp 18993 89
all 18994
imp 18995 89
imp 18996 89
imp 18991 18997
imp 18998 89
imp 18999 104
imp 18987 19000
all 19001
imp 18849 104
imp 7360 19003
all 19004
all 19005
= 288 265
imp 19007 89
all 19008
imp 19009 89
imp 19010 89
imp 262 19011
imp 19012 89
= 288 1271
imp 19014 89
all 19015
imp 19016 89
imp 19017 89
imp 1270 19018
imp 19019 89
imp 19020 104
imp 19013 19021
all 19022
all 19023
all 19024
spec 1284 17 3844
spec 19025 5 19026
spec 19006 410 19027
spec 19002 112 19028
spec 18972 1225 19029
mp 18943 19030 3844
= 373 372
imp 19032 89
all 19033
imp 19034 89
= 8382 449
imp 19036 89
all 19037
imp 19038 89
s 15608
= 7 19040
imp 19041 89
all 19042
imp 19043 89
* 1 19040
+ 19045 5
= 127 19046
imp 19047 89
all 19048
imp 19049 89
imp 19050 89
imp 19044 19051
imp 19052 89
+ 451 1
= 19054 18945
imp 19055 89
all 19056
imp 19057 89
+ 18950 450
= 127 19059
imp 19060 89
all 19061
imp 19062 89
imp 19063 89
imp 19058 19064
imp 19065 89
imp 19053 19066
imp 19039 19067
imp 9668 18827
all 19069
spec 19070 127 3844
spec 19068 1 19071
spec 92 410 3844
mp 19035 19072 19073
mp 18735 19074 3844
mp 18931 19031 19075
mp 18715 18915 19076
intro 19077
mp 18718 18752 19078
intro 19079
mp 18751 3844 19080
intro 19081
gen 19082
mp 18737 18744 19083
intro 19084
dne 19085
intro 19086
mp 1774 3844 3844
intro 19088
intro 19089
mp 1776 3844 19090
intro 19091
dne 19092
mp 1774 19087 19093
intro 19094
mp 1430 3844 3844
intro 19096
intro 19097
mp 1776 3844 19098
intro 19099
dne 19100
mp 1430 19095 19101
intro 19102
mp 1777 3844 3844
intro 19104
intro 19105
mp 1779 3844 19106
intro 19107
dne 19108
mp 1777 19103 19109
intro 19110
mp 1779 3844 10642
intro 19112
dne 19113
mp 328 19111 19114
intro 19115
mp 1780 19116 3844
mp 18721 3844 19117
intro 19118
gen 19119
mp 1782 3844 19120
intro 19121
dne 19122
mp 18714 3844 19123
intro 19124
gen 19125
mp 1785 3844 19126
intro 19127
dne 19128
intro 19129
gen 19130
gen 19131
mp 1831 18713 19132
intro 19133
= 5 51
= 17 51
= 411 6745
imp 19137 89
all 19138
imp 19139 89
+ 6750 127
= 112 19141
imp 19142 89
all 19143
imp 19144 89
imp 19145 89
imp 19140 19146
imp 19147 89
imp 6758 11966
imp 19148 19149
= 169 6707
imp 19151 89
all 19152
imp 19153 89
+ 6712 17
= 127 19155
imp 19156 89
all 19157
imp 19158 89
imp 19159 89
imp 19154 19160
imp 19161 89
= 7 6707
imp 19163 89
all 19164
imp 19165 89
+ 6712 5
= 127 19167
imp 19168 89
all 19169
imp 19170 89
imp 19171 89
imp 19166 19172
imp 19173 89
imp 19174 104
imp 19162 19175
all 19176
= 273 1271
imp 19178 89
all 19179
imp 19180 89
imp 19181 89
imp 1270 19182
imp 19183 89
imp 19184 104
imp 6673 19185
all 19186
all 19187
all 19188
spec 1284 5 3844
spec 19189 1 19190
spec 1282 0 19191
spec 19177 17 19192
spec 19150 51 19193
mp 1747 19194 3844
mp 328 19195 3844
intro 19196
mp 1747 3844 3844
intro 19198
intro 19199
mp 1749 3844 19200
intro 19201
dne 19202
mp 1747 19197 19203
intro 19204
mp 905 3844 3844
intro 19206
intro 19207
mp 1749 3844 19208
intro 19209
dne 19210
mp 905 19205 19211
intro 19212
mp 1750 3844 3844
intro 19214
intro 19215
mp 1752 3844 19216
intro 19217
dne 19218
mp 1750 19213 19219
intro 19220
mp 1752 3844 10642
intro 19222
dne 19223
mp 328 19221 19224
intro 19225
mp 1753 19226 3844
mp 19136 3844 19227
intro 19228
gen 19229
mp 1755 3844 19230
intro 19231
dne 19232
mp 19135 3844 19233
intro 19234
gen 19235
mp 1758 3844 19236
intro 19237
dne 19238
intro 19239
gen 19240
mp 1762 19134 19241
intro 19242
imp 204 89
spec 1216 1 3844
spec 1215 5 19245
mp 19244 19246 3844
mp 186 3844 19247
intro 19248
dne 19249
intro 19250
gen 19251
gen 19252
mp 1735 19243 19253
intro 19254
imp 902 1649
= 1651 263
imp 829 1709
imp 19258 89
imp 19259 89
imp 19257 19260
imp 19261 89
imp 19262 89
all 19263
imp 19264 89
imp 19265 89
all 19266
imp 19267 89
imp 19268 89
all 19269
imp 19270 89
imp 19271 89
all 19272
imp 19273 89
imp 10848 19274
imp 19275 89
imp 19256 19276
imp 19277 89
* 55 51
= 19279 1
+ 0 5
= 19281 5
+ 0 17
= 19283 17
= 19279 5
imp 10852 1649
= 2 112
imp 19287 89
all 19288
imp 19289 89
= 1651 273
imp 1505 1709
imp 19292 89
imp 19293 89
imp 19291 19294
imp 19295 89
imp 19296 89
all 19297
imp 19298 89
imp 19299 89
all 19300
imp 19301 89
imp 19302 89
all 19303
imp 19304 89
imp 19305 89
all 19306
imp 19307 89
imp 19290 19308
imp 19309 89
imp 19286 19310
imp 19311 89
imp 19285 19312
imp 1820 19313
imp 917 19314
imp 1855 19315
imp 19284 19316
= 1651 112
= 411 0
imp 19319 89
all 19320
imp 19321 89
imp 19322 1649
= 2 127
imp 19324 89
all 19325
imp 19326 89
= 1651 288
imp 2179 1709
imp 19329 89
imp 19330 89
imp 19328 19331
imp 19332 89
imp 19333 89
all 19334
imp 19335 89
imp 19336 89
all 19337
imp 19338 89
imp 19339 89
all 19340
imp 19341 89
imp 19342 89
all 19343
imp 19344 89
imp 19327 19345
imp 19346 89
imp 19323 19347
imp 19348 89
imp 1702 19349
imp 476 19350
imp 1700 19351
imp 13092 19352
imp 19318 19353
all 19354
+ 0 127
= 19356 127
= 373 0
imp 19358 89
all 19359
imp 19360 89
imp 19361 1649
= 2 263
imp 19363 89
all 19364
imp 19365 89
= 1651 277
imp 554 1709
imp 19368 89
imp 19369 89
imp 19367 19370
imp 19371 89
imp 19372 89
all 19373
imp 19374 89
imp 19375 89
all 19376
imp 19377 89
imp 19378 89
all 19379
imp 19380 89
imp 19381 89
all 19382
imp 19383 89
imp 19366 19384
imp 19385 89
imp 19362 19386
imp 19387 89
imp 1702 19388
imp 13429 19389
imp 1700 19390
imp 1676 19391
imp 19357 19392
all 19393
all 19394
= 8382 0
imp 19396 89
all 19397
imp 19398 89
imp 19399 1649
= 2 273
imp 19401 89
all 19402
imp 19403 89
= 1651 830
imp 8416 1709
imp 19406 89
imp 19407 89
imp 19405 19408
imp 19409 89
imp 19410 89
all 19411
imp 19412 89
imp 19413 89
all 19414
imp 19415 89
imp 19416 89
all 19417
imp 19418 89
imp 19419 89
all 19420
imp 19421 89
imp 19404 19422
imp 19423 89
imp 19400 19424
imp 19425 89
imp 1702 19426
imp 476 19427
imp 1700 19428
imp 829 19429
imp 19257 19430
all 19431
all 19432
all 19433
= 1532 0
imp 19435 89
all 19436
imp 19437 89
imp 19438 298
= 2 288
imp 19440 89
all 19441
imp 19442 89
= 1651 795
imp 1700 1612
imp 19445 89
imp 19446 89
imp 1571 19447
imp 19448 89
imp 19449 89
imp 19444 19450
imp 19451 89
imp 19452 89
all 19453
imp 19454 89
imp 19455 89
all 19456
imp 19457 89
imp 19458 89
all 19459
imp 19460 89
imp 19461 89
all 19462
imp 19463 89
imp 19443 19464
imp 19465 89
imp 19439 19466
imp 19467 89
imp 1531 19468
imp 476 19469
imp 1700 19470
imp 1505 19471
imp 19291 19472
all 19473
all 19474
all 19475
all 19476
spec 13307 0 13308
spec 19477 51 19478
spec 19434 5 19479
spec 19395 1 19480
spec 19355 51 19481
spec 19317 1 19482
spec 3 5 3844
mp 19282 19483 19484
mp 1423 19485 3844
mp 917 19486 3844
mp 1423 19487 3844
* 237 51
= 19489 1
= 19489 52
refl 19279
law 19492
subst 19491 55 1 17456 19493
subst 19490 52 1 13324 19494
mp 19280 19488 19495
mp 19278 3844 19496
intro 19497
gen 19498
mp 1466 13036 19499
intro 19500
dne 19501
gen 19502
mp 1731 19255 19503
intro 19504
spec 181 273 3844
= 2617 5
imp 19507 89
all 19508
imp 19509 89
= 7392 5
imp 19511 89
all 19512
imp 19513 89
imp 19510 19514
imp 12296 19515
= 7841 17
imp 19517 89
all 19518
imp 19519 89
= 7841 5
imp 19521 89
all 19522
imp 19523 89
imp 108 19524
imp 19520 19525
all 19526
spec 125 449 3844
spec 19527 263 19528
spec 19516 273 19529
mp 1536 19530 3844
mp 1542 19531 18087
mp 13227 19506 19532
intro 19533
dne 19534
intro 19535
mp 1537 3844 19536
= 9318 830
imp 13768 479
imp 19539 89
imp 19540 89
imp 11308 19541
imp 19542 89
imp 19543 89
imp 8416 19544
imp 19545 89
imp 19546 89
imp 19538 19547
imp 19548 89
imp 19549 89
all 19550
imp 19551 89
imp 19552 89
all 19553
imp 19554 89
imp 19555 89
all 19556
imp 19557 89
spec 1630 112 3844
= 9418 277
= 1532 529
imp 19561 89
all 19562
imp 19563 89
+ 534 288
= 17 19565
imp 19566 89
all 19567
imp 19568 89
imp 19569 89
imp 19564 19570
imp 19571 89
imp 19572 89
imp 526 19573
imp 19574 89
imp 19575 89
imp 328 19576
imp 19577 89
imp 19578 89
all 19579
imp 19580 89
imp 19581 89
all 19582
imp 19583 89
imp 15883 89
imp 13363 19585
imp 19586 89
imp 19587 89
imp 1921 19588
imp 19589 89
imp 19590 89
imp 19584 19591
imp 19592 89
imp 19593 89
imp 19560 19594
imp 19595 89
imp 19596 89
all 19597
imp 19598 89
imp 19599 89
all 19600
imp 19601 89
spec 19556 17 3844
= 8005 288
= 8382 1896
imp 19605 89
all 19606
imp 19607 89
+ 1901 273
= 17 19609
imp 19610 89
all 19611
imp 19612 89
imp 19613 89
imp 19608 19614
imp 19615 89
imp 19616 89
imp 1893 19617
imp 19618 89
imp 19619 89
imp 328 19620
imp 19621 89
imp 19622 89
all 19623
imp 19624 89
imp 19625 89
all 19626
imp 19627 89
imp 15875 89
imp 13429 19629
imp 19630 89
imp 19631 89
imp 1505 19632
imp 19633 89
imp 19634 89
imp 19628 19635
imp 19636 89
imp 19637 89
imp 19604 19638
imp 19639 89
imp 19640 89
all 19641
imp 19642 89
spec 19600 5 3844
spec 19641 1 3844
mp 1470 3844 3844
mp 1505 3844 3844
mp 1529 3844 3844
mp 1531 18423 3844
intro 19649
mp 2000 19648 19650
intro 19651
mp 2117 19647 19652
intro 19653
mp 2120 19646 19654
intro 19655
mp 2123 19645 19656
intro 19657
mp 19643 19644 19658
intro 19659
mp 19602 19603 19660
intro 19661
mp 19558 19559 19662
intro 19663
intro 19664
mp 1633 19537 19665
intro 19666
intro 19667
intro 19668
intro 19669
intro 19670
intro 19671
gen 19672
gen 19673
gen 19674
gen 19675
gen 19676
gen 19677
gen 19678
mp 1648 19505 19679
intro 19680
imp 1786 89
all 19682
imp 19683 89
imp 1467 19684
all 19685
imp 1759 89
all 19687
imp 19688 89
ind 1467
spec 19687 51 3844
mp 917 19691 3844
intro 19692
mp 19689 19690 19693
imp 14300 89
all 19695
imp 19696 89
spec 19695 58 3844
* 372 112
s 19699
+ 19700 1
= 19701 3269
imp 19702 89
all 19703
imp 19704 89
+ 3274 19699
= 17 19706
imp 19707 89
all 19708
imp 19709 89
imp 19710 89
imp 19705 19711
imp 19712 89
imp 19713 89
imp 14289 19714
imp 19715 89
imp 19716 89
imp 328 19717
imp 19718 89
imp 19719 89
all 19720
imp 19721 89
imp 19722 89
all 19723
imp 19724 89
imp 1820 19725
spec 1463 5 3844
spec 19726 1 19727
mp 1423 19728 3844
mp 1461 19698 19729
intro 19730
mp 19697 3844 19731
intro 19732
gen 19733
mp 1466 3844 19734
intro 19735
dne 19736
intro 19737
gen 19738
mp 19686 19694 19739
mp 1468 19681 19740
intro 19741
* 372 127
s 19743
+ 19744 1
= 19745 3269
imp 19746 89
all 19747
imp 19748 89
+ 3274 19743
= 17 19750
imp 19751 89
all 19752
imp 19753 89
imp 19754 89
imp 19749 19755
imp 19756 89
imp 19757 89
imp 14289 19758
imp 19759 89
imp 19760 89
imp 328 19761
imp 19762 89
imp 19763 89
all 19764
imp 19765 89
imp 19766 89
all 19767
imp 19768 89
* 449 263
s 19770
+ 19771 1
= 19772 4485
imp 19773 89
all 19774
imp 19775 89
+ 4490 19770
= 17 19777
imp 19778 89
all 19779
imp 19780 89
imp 19781 89
imp 19776 19782
imp 19783 89
imp 19784 89
imp 18569 19785
imp 19786 89
imp 19787 89
imp 328 19788
imp 19789 89
imp 19790 89
all 19791
imp 19792 89
imp 19793 89
all 19794
imp 19795 89
imp 19784 9891
imp 19797 89
imp 19798 89
all 19799
imp 19800 89
imp 19801 89
all 19802
* 256 17
spec 9922 19804 9924
* 838 273
s 19806
+ 19807 1
= 19808 5271
imp 19809 89
all 19810
imp 19811 89
+ 5276 19806
= 17 19813
imp 19814 89
all 19815
imp 19816 89
imp 19817 89
imp 19812 19818
imp 19819 89
imp 19820 89
imp 18625 19821
imp 19822 89
imp 19823 89
imp 328 19824
imp 19825 89
imp 19826 89
all 19827
imp 19828 89
imp 19829 89
all 19830
imp 19831 89
* 672 288
s 19833
+ 19834 1
= 19835 6407
imp 19836 89
all 19837
imp 19838 89
+ 6412 19833
= 17 19840
imp 19841 89
all 19842
imp 19843 89
imp 19844 89
imp 19839 19845
imp 19846 89
imp 19847 89
imp 11868 19848
imp 19849 89
imp 19850 89
imp 328 19851
imp 19852 89
imp 19853 89
all 19854
imp 19855 89
imp 19856 89
all 19857
imp 19858 89
= 263 360
imp 19860 89
all 19861
imp 19862 89
imp 19863 89
imp 358 19864
imp 19865 89
imp 10015 19866
imp 6379 19867
all 19868
all 19869
= 112 19813
imp 19871 89
all 19872
imp 19873 89
imp 19874 89
imp 19812 19875
imp 19876 89
imp 19877 89
imp 19870 19878
imp 19879 89
imp 19880 89
imp 10008 19881
imp 19882 89
imp 19883 89
all 19884
imp 19885 89
spec 19857 5 3844
spec 19884 1 3844
= 351 10071
imp 19889 89
all 19890
imp 19891 89
+ 10076 349
= 273 19893
imp 19894 89
all 19895
imp 19896 89
imp 19897 89
imp 19892 19898
imp 19899 89
spec 10119 58 10124
mp 10089 19901 10137
= 18850 6786
imp 19903 89
all 19904
imp 19905 89
+ 6791 18359
= 288 19907
imp 19908 89
all 19909
imp 19910 89
imp 19911 89
imp 19906 19912
imp 19913 89
imp 10154 19914
imp 10142 19915
= 351 10170
imp 19917 89
all 19918
imp 19919 89
+ 10175 349
= 277 19921
imp 19922 89
all 19923
imp 19924 89
imp 19925 89
imp 19920 19926
imp 19927 89
imp 1351 19928
imp 799 19929
all 19930
spec 19931 5 3844
spec 19916 1 19932
mp 444 19933 3844
mp 6392 19934 10333
mp 19900 19902 19935
intro 19936
mp 444 19937 10356
mp 367 3844 19938
intro 19939
* 6 17
s 19941
+ 19942 1
= 19943 10365
imp 19944 89
all 19945
imp 19946 89
+ 10370 19941
= 263 19948
imp 19949 89
all 19950
imp 19951 89
imp 19952 89
imp 19947 19953
imp 19954 89
+ 1480 1
= 19956 10384
imp 19957 89
all 19958
imp 19959 89
+ 10389 1479
= 263 19961
imp 19962 89
all 19963
imp 19964 89
imp 19965 89
imp 19960 19966
imp 19967 89
subst 19968 273 1 10564 3844
subst 19955 288 5 10382 19969
mp 367 3844 19970
intro 19971
mp 10069 19940 19972
intro 19973
dne 19974
intro 19975
intro 19976
gen 19977
gen 19978
mp 18569 3844 19979
mp 19784 19980 3844
intro 19981
mp 19787 10067 19982
intro 19983
mp 19790 19888 19984
intro 19985
mp 19886 19887 19986
intro 19987
intro 19988
mp 19797 3844 10588
intro 19990
dne 19991
mp 9890 19989 19992
intro 19993
mp 19784 3844 3844
intro 19995
intro 19996
mp 19797 3844 19997
intro 19998
dne 19999
mp 19784 19994 20000
intro 20001
mp 19798 20002 3844
mp 19859 3844 20003
intro 20004
gen 20005
mp 19800 3844 20006
intro 20007
dne 20008
mp 19832 3844 20009
intro 20010
gen 20011
mp 19803 19805 20012
intro 20013
dne 20014
intro 20015
mp 1413 3844 10618
intro 20017
dne 20018
mp 1332 20016 20019
intro 20020
mp 1411 3844 3844
intro 20022
intro 20023
mp 1413 3844 20024
intro 20025
dne 20026
mp 1411 20021 20027
intro 20028
mp 1414 3844 3844
intro 20030
intro 20031
mp 1416 3844 20032
intro 20033
dne 20034
mp 1414 20029 20035
intro 20036
mp 1416 3844 10642
intro 20038
dne 20039
mp 328 20037 20040
intro 20041
mp 1417 20042 3844
mp 19796 3844 20043
intro 20044
gen 20045
mp 1419 3844 20046
intro 20047
dne 20048
mp 19769 3844 20049
intro 20050
gen 20051
mp 1422 3844 20052
intro 20053
dne 20054
intro 20055
gen 20056
gen 20057
mp 1464 19742 20058
intro 20059
= 7 6816
imp 20061 89
all 20062
imp 20063 89
+ 6821 5
= 277 20065
imp 20066 89
all 20067
imp 20068 89
imp 20069 89
imp 20064 20070
imp 20071 89
imp 20072 89
all 20073
imp 1383 89
all 20075
imp 20076 89
= 795 341
imp 20078 89
all 20079
imp 20080 89
imp 20081 89
imp 339 20082
imp 20083 89
imp 20084 89
all 20085
imp 20086 89
all 20087
spec 1015 273 3844
spec 20088 263 20089
spec 20077 5 20090
* 410 277
s 20092
= 7 20093
imp 20094 89
all 20095
imp 20096 89
* 1 20093
+ 20098 5
= 830 20099
imp 20100 89
all 20101
imp 20102 89
imp 20103 89
imp 20097 20104
imp 20105 89
* 410 273
s 20107
= 169 20108
imp 20109 89
all 20110
imp 20111 89
* 1 20108
+ 20113 17
= 288 20114
imp 20115 89
all 20116
imp 20117 89
imp 20118 89
imp 20112 20119
imp 20120 89
= 7 20108
imp 20122 89
all 20123
imp 20124 89
+ 20113 5
= 288 20126
imp 20127 89
all 20128
imp 20129 89
imp 20130 89
imp 20125 20131
imp 20132 89
imp 20133 104
imp 20121 20134
* 372 288
s 20136
= 169 20137
imp 20138 89
all 20139
imp 20140 89
* 1 20137
+ 20142 17
= 277 20143
imp 20144 89
all 20145
imp 20146 89
imp 20147 89
imp 20141 20148
imp 20149 89
= 7 20137
imp 20151 89
all 20152
imp 20153 89
+ 20142 5
= 277 20155
imp 20156 89
all 20157
imp 20158 89
imp 20159 89
imp 20154 20160
imp 20161 89
imp 20162 104
imp 20150 20163
all 20164
* 256 277
s 20166
= 169 20167
imp 20168 89
all 20169
imp 20170 89
* 1 20167
+ 20172 17
= 830 20173
imp 20174 89
all 20175
imp 20176 89
imp 20177 89
imp 20171 20178
imp 20179 89
= 7 20167
imp 20181 89
all 20182
imp 20183 89
+ 20172 5
= 830 20185
imp 20186 89
all 20187
imp 20188 89
imp 20189 89
imp 20184 20190
imp 20191 89
imp 20192 104
imp 20180 20193
all 20194
all 20195
= 795 265
imp 20197 89
all 20198
imp 20199 89
imp 20200 89
imp 262 20201
imp 20202 89
= 795 1271
imp 20204 89
all 20205
imp 20206 89
imp 20207 89
imp 1270 20208
imp 20209 89
imp 20210 104
imp 20203 20211
all 20212
all 20213
all 20214
spec 1284 263 3844
spec 20215 127 20216
spec 20196 17 20217
spec 20165 1 20218
spec 20135 5 20219
imp 20106 20133
imp 1960 20221
imp 1336 10216
all 20223
spec 20224 17 3844
spec 20222 1 20225
mp 2294 20226 3844
mp 20072 20227 3844
mp 18849 20220 20228
mp 7360 20229 3844
subst 20106 1 5 20230 3844
mp 6829 3844 20231
intro 20232
gen 20233
mp 20074 20091 20234
intro 20235
dne 20236
intro 20237
intro 20238
intro 20239
gen 20240
gen 20241
gen 20242
gen 20243
gen 20244
gen 20245
gen 20246
mp 1408 20060 20247
intro 20248
imp 1042 964
imp 925 20250
all 20251
+ 263 17
+ 20253 1
= 20254 5
imp 20255 89
all 20256
imp 20257 89
imp 20258 89
imp 20252 20259
imp 20260 89
imp 20261 89
imp 925 20262
imp 20263 89
imp 20264 89
all 20265
+ 2154 1
= 20267 5
imp 20268 89
all 20269
imp 20270 89
imp 20271 89
imp 967 20272
imp 20273 89
imp 20274 89
imp 925 20275
imp 20276 89
imp 20277 89
all 20278
imp 20279 89
spec 977 113 3844
spec 20280 5 20281
imp 1383 348
imp 1790 20283
all 20284
all 20285
imp 20286 89
imp 1843 20287
imp 20288 89
imp 20289 89
all 20290
imp 20291 89
imp 20292 89
all 20293
imp 20294 89
imp 1351 1304
imp 1336 20296
all 20297
all 20298
imp 20299 89
all 20300
= 8206 5
imp 20302 89
all 20303
imp 20304 89
imp 11979 964
imp 925 20306
all 20307
= 1538 5
imp 20309 89
all 20310
imp 20311 89
imp 1383 1304
imp 1790 20313
all 20314
all 20315
imp 20316 89
all 20317
imp 20318 89
imp 20312 20319
imp 20308 20320
imp 925 20321
imp 10215 1304
imp 1170 20323
all 20324
all 20325
imp 20326 89
all 20327
imp 20328 89
imp 19510 20329
imp 967 20330
imp 925 20331
all 20332
= 311 1178
imp 20334 89
all 20335
imp 20336 89
imp 20337 89
imp 1176 20338
imp 20339 89
imp 20340 1304
imp 1170 20341
all 20342
all 20343
imp 20344 89
all 20345
imp 20346 89
imp 18892 20347
imp 967 20348
imp 925 20349
all 20350
all 20351
spec 1317 127 3844
spec 20352 112 20353
spec 20333 17 20354
spec 20322 1 20355
mp 925 20356 3844
mp 20252 20357 3844
= 8206 20253
imp 20359 89
all 20360
imp 20361 89
= 1538 2154
imp 20363 89
all 20364
imp 20365 89
imp 20271 20312
imp 20366 20367
= 2617 17
imp 20369 89
all 20370
imp 20371 89
imp 108 19510
imp 20372 20373
all 20374
spec 125 127 3844
spec 20375 15761 20376
spec 20368 1 20377
= 15761 15761
spec 20360 5 3844
refl 15761
law 20381
mp 20379 20380 20382
intro 20383
mp 20362 20378 20384
mp 20258 20385 3844
mp 20305 20358 20386
imp 10215 348
imp 444 20388
all 20389
all 20390
imp 20391 89
imp 4768 20392
imp 20393 89
imp 20394 89
all 20395
imp 20396 89
imp 20397 89
all 20398
imp 20399 89
= 411 19700
imp 20401 89
all 20402
imp 20403 89
* 1 19700
+ 20405 127
= 5 20406
imp 20407 89
all 20408
imp 20409 89
imp 20410 89
imp 20404 20411
imp 20412 89
= 127 6385
imp 20414 89
all 20415
imp 20416 89
imp 20417 89
imp 6383 20418
imp 20419 89
= 112 6385
imp 20421 89
all 20422
imp 20423 89
imp 20424 89
imp 6383 20425
imp 20426 89
imp 20420 20427
imp 1790 20428
all 20429
all 20430
imp 20431 89
imp 20413 20432
imp 20433 89
imp 20434 89
all 20435
imp 11979 1090
imp 925 20437
all 20438
= 8 273
imp 20440 89
all 20441
imp 20442 89
imp 20443 1156
imp 925 20444
all 20445
* 449 127
s 20447
= 169 20448
imp 20449 89
all 20450
imp 20451 89
* 1 20448
+ 20453 17
= 5 20454
imp 20455 89
all 20456
imp 20457 89
imp 20458 89
imp 20452 20459
imp 20460 89
= 263 1178
imp 20462 89
all 20463
imp 20464 89
imp 20465 89
imp 1176 20466
imp 20467 89
imp 20468 1192
imp 444 20469
all 20470
all 20471
imp 20472 89
imp 20461 20473
imp 20474 89
imp 20475 89
all 20476
imp 20477 89
imp 960 20478
imp 20446 20479
imp 1152 20480
imp 960 1046
imp 925 20482
all 20483
= 5 7353
imp 20485 89
all 20486
imp 20487 89
imp 20488 89
imp 7351 20489
imp 20490 89
= 273 1344
imp 20492 89
all 20493
imp 20494 89
imp 20495 89
imp 1342 20496
imp 20497 89
= 112 1344
imp 20499 89
all 20500
imp 20501 89
imp 20502 89
imp 1342 20503
imp 20504 89
imp 20498 20505
imp 1170 20506
all 20507
all 20508
imp 20509 89
imp 20491 20510
imp 20511 89
imp 20512 89
all 20513
imp 20514 89
imp 1042 20515
imp 20484 20516
imp 1038 20517
all 20518
spec 1208 1 3844
spec 1207 5 20520
spec 20519 112 20521
spec 20481 17 20522
mp 921 20523 3844
mp 20439 20524 3844
= 20267 17
imp 20526 89
all 20527
imp 20528 89
= 113 2154
imp 20530 89
all 20531
imp 20532 89
= 128 289
imp 20534 89
all 20535
imp 20536 89
+ 289 1
= 20538 5
imp 20539 89
all 20540
imp 20541 89
imp 20542 1289
imp 20537 20543
= 8206 17
imp 20545 89
all 20546
imp 20547 89
imp 108 20305
imp 20548 20549
all 20550
spec 125 17 3844
spec 20551 20253 20552
spec 20544 5 20553
+ 17 263
= 20555 20253
spec 20531 263 3844
+ 1 112
= 113 20558
spec 15 17 3844
spec 20559 263 20560
mp 20556 20557 20561
intro 20562
mp 20533 20554 20563
mp 20529 20564 3844
mp 117 20525 20565
= 8382 840
imp 20567 89
all 20568
imp 20569 89
+ 845 273
= 17 20571
imp 20572 89
all 20573
imp 20574 89
imp 20575 89
imp 20570 20576
imp 20577 89
imp 10238 348
imp 834 20579
all 20580
all 20581
imp 20582 89
imp 20578 20583
imp 20584 89
imp 20585 89
all 20586
imp 20587 89
imp 20588 89
all 20589
imp 20590 89
spec 20589 1 3844
imp 1383 20427
imp 1790 20593
all 20594
all 20595
imp 20596 89
imp 20413 20597
imp 20598 89
spec 20395 17 3844
mp 20413 3844 3844
= 263 10147
imp 20602 89
all 20603
imp 20604 89
imp 20605 89
imp 10146 20606
imp 20607 89
= 127 10147
imp 20609 89
all 20610
imp 20611 89
imp 20612 89
imp 10146 20613
imp 20614 89
imp 20608 20615
imp 11733 20616
= 263 1344
imp 20618 89
all 20619
imp 20620 89
imp 20621 89
imp 1342 20622
imp 20623 89
imp 20498 20624
imp 834 20625
all 20626
spec 20627 5 3844
spec 20617 1 20628
mp 1790 20629 3844
* 256 830
s 20631
= 7 20632
imp 20633 89
all 20634
imp 20635 89
* 1 20632
+ 20637 5
= 795 20638
imp 20639 89
all 20640
imp 20641 89
imp 20642 89
imp 20636 20643
imp 20644 89
imp 20645 20608
imp 11733 20646
imp 10238 20498
imp 834 20648
all 20649
spec 20650 5 3844
spec 20647 1 20651
mp 1790 20652 3844
mp 1383 20653 3844
mp 20420 20630 20654
intro 20655
intro 20656
gen 20657
gen 20658
mp 20596 20601 20659
intro 20660
mp 20599 20600 20661
intro 20662
mp 20397 20592 20663
intro 20664
intro 20665
mp 20431 3844 3844
intro 20667
intro 20668
mp 20433 3844 20669
intro 20670
dne 20671
mp 20431 20666 20672
intro 20673
intro 20601
intro 20675
mp 20433 3844 20676
intro 20677
dne 20678
mp 20413 20674 20679
intro 20680
mp 20434 20681 3844
mp 20591 3844 20682
intro 20683
gen 20684
mp 20436 20566 20685
intro 20686
dne 20687
mp 20400 3844 20688
intro 20689
gen 20690
mp 20301 20387 20691
intro 20692
dne 20693
intro 20694
mp 20258 3844 3844
intro 20696
intro 20697
mp 20260 3844 20698
intro 20699
dne 20700
mp 20258 20695 20701
intro 20702
mp 20252 3844 3844
intro 20704
intro 20705
mp 20260 3844 20706
intro 20707
dne 20708
mp 20252 20703 20709
intro 20710
mp 20261 3844 3844
intro 20712
intro 20713
mp 20263 3844 20714
intro 20715
dne 20716
mp 20261 20711 20717
intro 20718
mp 925 3844 3844
intro 20720
intro 20721
mp 20263 3844 20722
intro 20723
dne 20724
mp 925 20719 20725
intro 20726
mp 20264 20727 3844
mp 20295 3844 20728
intro 20729
gen 20730
mp 20266 20282 20731
intro 20732
dne 20733
gen 20734
gen 20735
gen 20736
gen 20737
mp 1368 20249 20738
intro 20739
= 169 127
imp 20741 89
all 20742
imp 20743 89
imp 1351 20427
imp 20744 20745
all 20746
all 20747
imp 20748 89
all 20749
imp 20750 89
imp 960 20751
all 20752
spec 20752 5 3844
spec 92 5 3844
mp 13041 20754 20755
intro 20756
= 169 410
imp 20758 89
all 20759
imp 20760 89
imp 20761 20745
all 20762
all 20763
imp 20764 89
all 20765
imp 20766 89
imp 1097 20767
imp 20752 20768
all 20769
imp 902 1305
all 20771
all 20772
imp 20773 89
all 20774
imp 20775 89
imp 10848 20776
ind 20752
= 0 341
imp 20779 89
all 20780
imp 20781 89
imp 20782 89
imp 339 20783
imp 20784 89
imp 6392 20785
imp 902 20786
all 20787
all 20788
spec 20774 0 3844
mp 20789 20790 10870
intro 20791
intro 20792
mp 20777 20778 20793
mp 960 3844 3844
= 169 372
imp 20796 89
all 20797
imp 20798 89
imp 1383 1192
imp 20799 20800
all 20801
all 20802
imp 20803 89
all 20804
imp 20805 89
imp 10154 89
all 20807
imp 1351 89
all 20809
imp 20810 89
= 830 341
imp 20812 89
all 20813
imp 20814 89
imp 20815 89
imp 339 20816
imp 20817 89
imp 20818 89
all 20819
imp 20820 89
all 20821
spec 1015 263 3844
spec 20822 127 20823
spec 20811 5 20824
imp 10215 20505
imp 1427 20826
all 20827
all 20828
imp 20829 89
all 20830
imp 20831 89
= 5 6867
imp 20833 89
all 20834
imp 20835 89
imp 20836 89
imp 6865 20837
imp 20838 89
imp 20624 20505
imp 1336 20840
all 20841
all 20842
imp 20843 89
imp 20839 20844
imp 20845 89
imp 20846 89
all 20847
= 231 263
imp 20849 89
all 20850
imp 20851 89
= 59 273
imp 20853 89
all 20854
imp 20855 89
imp 11979 20856
imp 925 20857
all 20858
= 5 7007
imp 20860 89
all 20861
imp 20862 89
imp 20863 89
imp 7005 20864
imp 20865 89
= 273 1376
imp 20867 89
all 20868
imp 20869 89
imp 20870 89
imp 1374 20871
imp 20872 89
= 112 1376
imp 20874 89
all 20875
imp 20876 89
imp 20877 89
imp 1374 20878
imp 20879 89
imp 20873 20880
imp 1790 20881
all 20882
all 20883
imp 20884 89
imp 20866 20885
imp 20886 89
imp 20887 89
all 20888
imp 20889 89
imp 11979 20890
imp 20859 20891
imp 20852 20892
= 231 273
imp 20894 89
all 20895
imp 20896 89
= 59 288
imp 20898 89
all 20899
imp 20900 89
imp 960 20901
imp 925 20902
all 20903
= 5 6822
imp 20905 89
all 20906
imp 20907 89
imp 20908 89
imp 6820 20909
imp 20910 89
= 288 10208
imp 20912 89
all 20913
imp 20914 89
imp 20915 89
imp 10206 20916
imp 20917 89
= 112 10208
imp 20919 89
all 20920
imp 20921 89
imp 20922 89
imp 10206 20923
imp 20924 89
imp 20918 20925
imp 1170 20926
all 20927
all 20928
imp 20929 89
imp 20911 20930
imp 20931 89
imp 20932 89
all 20933
imp 20934 89
imp 20443 20935
imp 20904 20936
imp 20897 20937
all 20938
= 277 1178
imp 20940 89
all 20941
imp 20942 89
imp 20943 89
imp 1176 20944
imp 20945 89
imp 20946 1192
imp 1170 20947
all 20948
all 20949
imp 20950 89
imp 1166 20951
imp 20952 89
imp 20953 89
all 20954
imp 20955 89
imp 960 20956
imp 1159 20957
imp 1152 20958
all 20959
all 20960
spec 1208 5 3844
spec 20961 112 20962
spec 20939 17 20963
spec 20893 1 20964
mp 1038 20965 3844
= 8 288
imp 20967 89
all 20968
imp 20969 89
imp 20970 20856
imp 925 20971
spec 20972 1 3844
mp 925 20973 3844
imp 20305 108
imp 11126 20975
spec 125 1 3844
spec 124 112 20977
spec 20976 263 20978
mp 1042 20979 3844
mp 8391 20980 3844
mp 20443 20974 20981
intro 20982
intro 20983
gen 20984
mp 1049 20966 20985
= 2617 127
imp 20987 89
all 20988
imp 20989 89
imp 18892 108
imp 10340 20991
spec 124 273 20977
spec 20992 112 20993
imp 7199 7337
= 8 830
imp 20996 89
all 20997
imp 20998 89
imp 1383 20999
all 21000
= 8 795
imp 21002 89
all 21003
imp 21004 89
imp 20084 21005
all 21006
all 21007
spec 1213 273 3844
spec 21008 263 21009
spec 21001 17 21010
spec 20995 1 21011
mp 10154 21012 3844
mp 20970 20994 21013
mp 20990 21014 3844
mp 1042 20986 21015
imp 10238 20880
imp 9668 21017
all 21018
all 21019
imp 21020 89
all 21021
imp 21022 89
spec 21021 1 3844
= 5 263
imp 21025 89
= 448 288
imp 21027 89
all 21028
imp 21029 89
= 273 20185
imp 21031 89
all 21032
imp 21033 89
imp 21034 89
imp 20184 21035
imp 21036 89
= 127 20185
imp 21038 89
all 21039
imp 21040 89
imp 21041 89
imp 20184 21042
imp 21043 89
imp 21037 21044
imp 21030 21045
= 263 10208
imp 21047 89
all 21048
imp 21049 89
imp 21050 89
imp 10206 21051
imp 21052 89
imp 20918 21053
imp 444 21054
all 21055
spec 21056 5 3844
spec 21046 1 21057
mp 1336 21058 3844
* 256 795
s 21060
= 7 21061
imp 21062 89
all 21063
imp 21064 89
* 1 21061
+ 21066 5
= 311 21067
imp 21068 89
all 21069
imp 21070 89
imp 21071 89
imp 21065 21072
imp 21073 89
imp 21074 21037
imp 21030 21075
imp 8949 20918
imp 444 21077
all 21078
spec 21079 5 3844
spec 21076 1 21080
mp 1336 21081 3844
mp 10215 21082 3844
mp 20624 21059 21083
intro 21084
spec 10344 263 10345
spec 10351 263 10352
mp 1427 21087 3844
mp 8220 21086 21088
mp 21026 21089 3844
mp 1336 21085 21090
mp 20505 3844 21091
intro 21092
* 6 277
s 21094
= 169 21095
imp 21096 89
all 21097
imp 21098 89
* 1 21095
+ 21100 17
= 127 21101
imp 21102 89
all 21103
imp 21104 89
imp 21105 89
imp 21099 21106
imp 21107 89
subst 10379 5 263 3844 10381
* 449 830
s 21110
= 7 21111
imp 21112 89
all 21113
imp 21114 89
* 1 21111
+ 21116 5
= 795 21117
imp 21118 89
all 21119
imp 21120 89
imp 21121 89
imp 21115 21122
imp 21123 89
* 838 277
s 21125
= 7 21126
imp 21127 89
all 21128
imp 21129 89
* 1 21126
+ 21131 5
= 127 21132
imp 21133 89
all 21134
imp 21135 89
imp 21136 89
imp 21130 21137
imp 21138 89
= 411 21111
imp 21140 89
all 21141
imp 21142 89
+ 21116 127
= 795 21144
imp 21145 89
all 21146
imp 21147 89
imp 21148 89
imp 21143 21149
imp 21150 89
= 373 8135
imp 21152 89
all 21153
imp 21154 89
+ 8140 263
= 311 21156
imp 21157 89
all 21158
imp 21159 89
imp 21160 89
imp 21155 21161
imp 21162 89
imp 8148 13468
imp 21163 21164
= 169 2690
imp 21166 89
all 21167
imp 21168 89
+ 2695 17
= 290 21170
imp 21171 89
all 21172
imp 21173 89
imp 21174 89
imp 21169 21175
imp 21176 89
imp 2703 104
imp 21177 21178
all 21179
* 256 290
s 21181
= 169 21182
imp 21183 89
all 21184
imp 21185 89
* 1 21182
+ 21187 17
= 283 21188
imp 21189 89
all 21190
imp 21191 89
imp 21192 89
imp 21186 21193
imp 21194 89
= 7 21182
imp 21196 89
all 21197
imp 21198 89
+ 21187 5
= 283 21200
imp 21201 89
all 21202
imp 21203 89
imp 21204 89
imp 21199 21205
imp 21206 89
imp 21207 104
imp 21195 21208
all 21209
all 21210
= 412 265
imp 21212 89
all 21213
imp 21214 89
imp 21215 89
imp 262 21216
imp 21217 89
= 412 1271
imp 21219 89
all 21220
imp 21221 89
imp 21222 89
imp 1270 21223
imp 21224 89
imp 21225 104
imp 21218 21226
all 21227
all 21228
all 21229
spec 1284 830 3844
spec 21230 277 21231
spec 21211 263 21232
spec 21180 112 21233
spec 21165 1 21234
mp 21151 21235 3844
mp 21124 21236 3844
subst 21139 112 1 21237 3844
intro 21238
* 6 795
s 21240
= 169 21241
imp 21242 89
all 21243
imp 21244 89
* 1 21241
+ 21246 17
= 311 21247
imp 21248 89
all 21249
imp 21250 89
imp 21251 89
imp 21245 21252
imp 21253 89
subst 18208 263 5 21109 18269
subst 21254 5 263 21255 3844
mp 21124 21239 21256
subst 21108 263 5 21109 21257
mp 20505 3844 21258
intro 21259
mp 21026 21093 21260
intro 21261
dne 21262
intro 21263
intro 21264
gen 21265
gen 21266
mp 20829 21024 21267
intro 21268
intro 21269
mp 20843 3844 3844
intro 21271
intro 21272
mp 20845 3844 21273
intro 21274
dne 21275
mp 20843 21270 21276
intro 21277
mp 20839 3844 3844
intro 21279
intro 21280
mp 20845 3844 21281
intro 21282
dne 21283
mp 20839 21278 21284
intro 21285
mp 20846 21286 3844
mp 21023 3844 21287
intro 21288
gen 21289
mp 20848 21016 21290
intro 21291
dne 21292
mp 20832 3844 21293
intro 21294
gen 21295
mp 20808 20825 21296
intro 21297
dne 21298
mp 20806 3844 21299
intro 21300
gen 21301
mp 20750 20795 21302
intro 21303
dne 21304
intro 21305
= 25 168
imp 21307 89
all 21308
imp 21309 89
imp 186 108
imp 21310 21311
spec 124 193 20977
spec 21312 17 21313
spec 102 1 3844
mp 102 21314 21315
mp 1097 21316 3844
mp 960 21306 21317
intro 21318
intro 21319
gen 21320
mp 20770 20794 21321
mp 20753 20757 21322
intro 21323
intro 21324
intro 21325
gen 21326
gen 21327
gen 21328
gen 21329
mp 1318 20740 21330
intro 21331
+ 1129 5
= 21333 263
imp 21334 89
all 21335
imp 21336 89
imp 21337 89
imp 1270 21338
imp 21339 89
+ 1129 17
= 21341 263
imp 21342 89
all 21343
imp 21344 89
imp 21345 89
imp 262 21346
imp 21347 89
* 6861 1
+ 21349 112
= 21350 273
imp 21351 89
all 21352
imp 21353 89
imp 21354 89
imp 7143 21355
imp 21356 89
+ 21349 5
= 21358 273
imp 21359 89
all 21360
imp 21361 89
imp 21362 89
imp 7203 21363
imp 21364 89
imp 21365 10341
imp 21357 21366
* 7001 1
+ 21368 17
= 21369 288
imp 21370 89
all 21371
imp 21372 89
imp 21373 89
imp 7005 21374
imp 21375 89
= 7 7001
imp 21377 89
all 21378
imp 21379 89
+ 21368 5
= 21381 288
imp 21382 89
all 21383
imp 21384 89
imp 21385 89
imp 21380 21386
imp 21387 89
imp 21388 104
imp 21376 21389
all 21390
= 1241 277
imp 21392 89
all 21393
imp 21394 89
imp 21395 89
imp 1240 21396
imp 21397 89
= 984 277
imp 21399 89
all 21400
imp 21401 89
imp 21402 89
imp 982 21403
imp 21404 89
imp 21405 104
imp 21398 21406
all 21407
all 21408
spec 1260 127 3844
spec 21409 334 21410
spec 21391 5 21411
spec 21367 1 21412
imp 7211 21365
* 1172 1
+ 21415 5
= 21416 288
imp 21417 89
all 21418
imp 21419 89
imp 21420 89
imp 1176 21421
imp 21422 89
imp 1185 21423
all 21424
= 277 341
imp 21426 89
all 21427
imp 21428 89
imp 21429 89
imp 339 21430
imp 21431 89
= 998 277
imp 21433 89
all 21434
imp 21435 89
imp 21436 89
imp 339 21437
imp 21438 89
imp 21432 21439
all 21440
all 21441
spec 1265 127 3844
spec 21442 112 21443
spec 21425 17 21444
spec 21414 5 21445
mp 272 21446 3844
mp 21348 21413 21447
spec 21414 1 21445
mp 1278 21449 3844
mp 21340 21448 21450
intro 21451
intro 21452
gen 21453
gen 21454
gen 21455
gen 21456
gen 21457
mp 1285 21332 21458
intro 21459
mp 339 3844 3844
intro 21461
intro 21462
mp 347 3844 21463
intro 21464
dne 21465
mp 339 3844 21466
mp 345 3844 3844
intro 21468
intro 21469
mp 347 3844 21470
intro 21471
dne 21472
spec 21343 1 3844
* 258 5
+ 21475 17
= 21476 1
subst 18273 127 341 3844 18409
= 21476 42
= 1129 264
spec 66 335 3844
spec 21480 1 21481
refl 998
law 21483
subst 21479 997 340 21482 21484
subst 21477 341 127 21478 21485
mp 999 21474 21486
intro 21487
mp 21345 3844 21488
intro 21489
gen 21490
mp 344 21473 21491
intro 21492
dne 21493
mp 1002 21467 21494
intro 21495
intro 21496
gen 21497
gen 21498
gen 21499
gen 21500
mp 1266 21460 21501
intro 21502
imp 1227 89
all 21504
+ 1222 17
= 1223 21506
= 18387 20558
imp 21508 13367
spec 18395 17 18396
spec 21509 1222 21510
+ 15605 127
= 21512 1
+ 14455 112
+ 15605 112
= 21514 21515
imp 960 10341
imp 121 21517
spec 214 5 3844
spec 21518 1 21519
= 448 372
imp 21521 89
all 21522
imp 21523 89
+ 1794 112
= 21525 273
+ 14455 127
= 21527 273
imp 21528 204
imp 21526 21529
imp 11498 21530
+ 450 127
= 21532 288
+ 16004 263
= 21534 288
imp 21535 204
imp 21533 21536
imp 11630 21537
all 21538
= 8382 672
imp 21540 89
all 21541
imp 21542 89
+ 839 263
= 21544 277
+ 15844 17
= 21546 277
imp 21547 204
imp 21545 21548
imp 21543 21549
all 21550
all 21551
+ 803 112
= 21553 830
* 672 1
+ 21555 17
= 21556 830
imp 21557 204
imp 21554 21558
imp 12493 21559
all 21560
all 21561
all 21562
= 1223 795
= 1226 795
imp 21565 204
imp 21564 21566
imp 1221 21567
all 21568
all 21569
all 21570
all 21571
spec 1235 263 3844
spec 21572 127 21573
spec 21563 17 21574
spec 21552 112 21575
spec 21539 1 21576
spec 21531 5 21577
mp 21524 21578 3844
mp 1227 21579 3844
mp 1224 21580 3844
mp 108 21520 21581
= 21512 273
= 21514 273
imp 21584 960
imp 21583 21585
imp 12136 21586
+ 450 263
= 21588 288
+ 16004 127
= 21590 288
imp 21591 204
imp 21589 21592
imp 12261 21593
all 21594
+ 839 273
= 21596 277
imp 21597 21548
imp 12390 21598
all 21599
all 21600
spec 21563 112 21574
spec 21601 17 21602
spec 21595 5 21603
spec 21587 1 21604
mp 1221 21605 3844
mp 1224 21606 3844
mp 1227 21607 3844
mp 204 21582 21608
subst 10379 5 1 21609 10381
subst 7388 1 5 21610 7390
refl 21506
law 21612
subst 21516 5 1 21611 21613
= 1 21525
refl 1226
law 21616
subst 21615 1226 263 3844 21617
subst 18257 1226 21506 21614 21618
subst 21513 263 21506 21619 3844
mp 21507 21511 21620
mp 11962 3844 21621
intro 21622
gen 21623
mp 21505 3844 21624
intro 21625
dne 21626
mp 37 3844 21627
intro 21628
gen 21629
mp 1244 3844 21630
intro 21631
dne 21632
intro 21633
mp 1252 3844 3844
intro 21635
intro 21636
mp 1254 3844 21637
intro 21638
dne 21639
mp 1252 21634 21640
intro 21641
mp 982 3844 3844
intro 21643
intro 21644
mp 1254 3844 21645
intro 21646
dne 21647
mp 982 21642 21648
intro 21649
mp 1255 21650 3844
intro 21651
mp 1245 3844 3844
intro 21653
intro 21654
mp 1247 3844 21655
intro 21656
dne 21657
mp 1245 21652 21658
intro 21659
mp 1240 3844 3844
intro 21661
intro 21662
mp 1247 3844 21663
intro 21664
dne 21665
mp 1240 21660 21666
intro 21667
mp 1248 21668 3844
intro 21669
intro 21670
gen 21671
gen 21672
gen 21673
gen 21674
mp 1261 21503 21675
intro 21676
s 21512
+ 21678 1
= 21679 21512
imp 21680 89
all 21681
imp 21682 89
spec 181 1223 3844
+ 21525 1
= 21685 21512
imp 21686 89
all 21687
imp 21688 89
= 21679 21525
imp 21690 89
all 21691
imp 21692 89
+ 15608 263
s 21694
+ 21695 1
+ 15604 127
= 21696 21697
imp 21698 89
all 21699
imp 21700 89
+ 21697 1
= 21702 5
imp 21703 89
all 21704
imp 21705 89
= 21696 5
imp 21707 89
all 21708
imp 21709 89
imp 21706 21710
imp 21701 21711
* 838 127
+ 21713 273
s 21714
+ 21715 1
= 21716 17
imp 21717 89
all 21718
imp 21719 89
= 21716 5
imp 21721 89
all 21722
imp 21723 89
imp 108 21724
imp 21720 21725
all 21726
s 1223
spec 125 21728 3844
spec 21727 1226 21729
spec 21712 1223 21730
+ 15605 372
+ 21732 1
= 21733 21525
imp 21734 89
all 21735
imp 21736 89
= 21679 21732
imp 21738 89
all 21739
imp 21740 89
+ 15608 449
= 21696 21742
imp 21743 89
all 21744
imp 21745 89
+ 21742 1
= 21747 5
imp 21748 89
all 21749
imp 21750 89
imp 21751 21710
imp 21746 21752
+ 1222 410
spec 21727 21754 21729
spec 21753 1226 21755
+ 15605 410
+ 21757 1
= 21758 21732
imp 21759 89
all 21760
imp 21761 89
= 21679 21757
imp 21763 89
all 21764
imp 21765 89
+ 15608 372
= 21696 21767
imp 21768 89
all 21769
imp 21770 89
+ 21767 1
= 21772 5
imp 21773 89
all 21774
imp 21775 89
imp 21776 21710
imp 21771 21777
+ 1222 256
spec 21727 21779 21729
spec 21778 21754 21780
= 21728 21779
= 21678 1
imp 21783 21710
spec 110 21728 3844
spec 21784 21779 21785
= 1 21757
addS 1222 112
law 21788
refl 21779
law 21790
subst 21787 21779 21728 21789 21791
mp 21782 21786 21792
mp 21766 21781 21793
+ 15605 1
= 21795 15605
imp 21796 89
all 21797
imp 21798 89
+ 15608 1
= 21800 15608
imp 21801 89
all 21802
imp 21803 89
+ 15608 5
= 21772 21805
imp 21806 89
all 21807
imp 21808 89
imp 11975 21809
imp 21804 21810
+ 21713 1
= 21812 21713
imp 21813 89
all 21814
imp 21815 89
+ 21713 17
+ 21817 1
+ 21713 5
= 21818 21819
imp 21820 89
all 21821
imp 21822 89
imp 108 21823
imp 21816 21824
all 21825
+ 10513 1
= 21827 112
imp 21828 89
all 21829
imp 21830 89
+ 10513 17
+ 21832 1
= 21833 135
imp 21834 89
all 21835
imp 21836 89
imp 108 21837
imp 21831 21838
all 21839
all 21840
spec 144 1222 3844
spec 21841 1222 21842
spec 21826 256 21843
spec 21811 410 21844
spec 92 1222 3844
mp 21799 21845 21846
mp 1221 21847 3844
mp 21762 21794 21848
mp 21741 21756 21849
+ 1794 1
= 21851 21525
imp 21852 89
all 21853
imp 21854 89
= 21733 1794
imp 21856 89
all 21857
imp 21858 89
= 21747 15604
imp 21860 89
all 21861
imp 21862 89
+ 15604 1
= 21864 5
imp 21865 89
all 21866
imp 21867 89
imp 21868 21751
imp 21863 21869
+ 21713 838
+ 21871 1
= 21872 17
imp 21873 89
all 21874
imp 21875 89
= 21872 5
imp 21877 89
all 21878
imp 21879 89
imp 108 21880
imp 21876 21881
all 21882
spec 125 21754 3844
spec 21883 1225 21884
spec 21870 1226 21885
* 372 168
+ 21887 1
= 21888 1794
imp 21889 89
all 21890
imp 21891 89
= 21733 21887
imp 21893 89
all 21894
imp 21895 89
* 449 256
= 21747 21897
imp 21898 89
all 21899
imp 21900 89
+ 21897 1
= 21902 5
imp 21903 89
all 21904
imp 21905 89
imp 21906 21751
imp 21901 21907
* 410 6
spec 21883 21909 21884
spec 21908 1225 21910
= 21754 21909
= 21732 1
imp 21913 21751
spec 110 21754 3844
spec 21914 21909 21915
= 1 21887
mulS 410 5
law 21918
refl 21909
law 21920
subst 21917 21909 21754 21919 21921
mp 21912 21916 21922
mp 21896 21911 21923
= 21902 450
imp 21925 89
all 21926
imp 21927 89
imp 10129 21928
imp 19039 21929
= 1532 838
imp 21931 89
all 21932
imp 21933 89
+ 14458 1
= 21935 839
imp 21936 89
all 21937
imp 21938 89
imp 108 21939
imp 21934 21940
all 21941
+ 7680 1
= 21943 148
imp 21944 89
all 21945
imp 21946 89
imp 108 21947
imp 11697 21948
all 21949
all 21950
spec 157 410 3844
spec 21951 410 21952
spec 21942 6 21953
spec 21930 1 21954
mp 19035 21955 19073
mp 186 21956 3844
mp 21892 21924 21957
mp 21859 21886 21958
= 1226 1226
spec 21853 17 3844
mp 21960 21961 21617
intro 21962
mp 21855 21959 21963
mp 21737 21850 21964
mp 21693 21731 21965
= 1226 1223
= 21525 1
imp 21968 21706
spec 110 1226 3844
spec 21969 1223 21970
= 1 21512
refl 1223
law 21973
subst 21972 1223 263 3844 21974
subst 21968 263 1223 21975 3844
mp 21967 21971 21976
mp 21689 21966 21977
mp 21683 21684 21978
intro 21979
mp 186 21980 19247
intro 21981
dne 21982
intro 21983
intro 21984
intro 21985
gen 21986
gen 21987
gen 21988
gen 21989
gen 21990
gen 21991
mp 1236 21677 21992
intro 21993
imp 7388 89
spec 209 5 7338
imp 968 960
spec 206 5 3844
spec 21997 1 21998
mp 200 21999 3844
mp 204 21996 22000
imp 10341 121
spec 110 5 3844
spec 22002 1 22003
subst 7388 1 5 3844 7390
mp 104 22004 22005
mp 108 3844 22006
intro 22007
mp 21995 22001 22008
intro 22009
gen 22010
gen 22011
mp 1217 21994 22012
intro 22013
+ 5 340
= 22015 127
spec 11124 340 3844
* 5 258
+ 17 22018
= 22019 1
= 25 42
spec 15 5 3844
spec 22021 340 22022
subst 22020 341 127 21478 22023
mp 22016 22017 22024
intro 22025
mp 11126 3844 22026
intro 22027
gen 22028
mp 344 21473 22029
intro 22030
dne 22031
intro 22032
gen 22033
gen 22034
gen 22035
gen 22036
mp 1214 22014 22037
intro 22038
* 6 263
s 22040
* 22041 1
* 6861 17
s 22043
= 22042 22044
imp 22045 89
all 22046
imp 22047 89
imp 12828 22048
all 22049
imp 22050 89
all 22051
imp 204 1046
imp 925 22053
all 22054
* 6 273
s 22056
* 22057 1
* 6771 17
s 22059
= 22058 22060
imp 22061 89
all 22062
imp 22063 89
imp 1097 22064
all 22065
imp 22066 89
all 22067
imp 22068 89
imp 22055 22069
imp 1038 22070
spec 1114 17 3844
spec 22071 5 22072
mp 1152 22073 3844
mp 1159 22074 3844
= 5 7144
imp 22076 89
all 22077
imp 22078 89
imp 22079 89
imp 7143 22080
imp 22081 89
imp 1351 20505
imp 1336 22083
all 22084
all 22085
imp 22086 89
imp 22082 22087
imp 22088 89
imp 22089 89
all 22090
imp 22091 89
s 21475
* 257 263
+ 22094 17
* 22093 22095
+ 263 22096
= 22097 265
imp 22098 89
all 22099
imp 22100 89
imp 22101 89
imp 262 22102
imp 22103 89
* 7001 112
s 22105
* 7000 288
+ 22107 127
* 22106 22108
+ 288 22109
= 22110 1178
imp 22111 89
all 22112
imp 22113 89
imp 22114 89
imp 1176 22115
imp 22116 89
imp 1185 22117
imp 1170 22118
all 22119
all 22120
imp 22121 89
imp 22104 22122
imp 22123 89
s 997
* 334 127
+ 22126 5
* 22125 22127
+ 127 22128
spec 22090 22129 3844
= 25 257
imp 22131 89
all 22132
imp 22133 89
imp 121 10350
spec 175 5 3844
spec 22135 334 22136
= 128 257
imp 22138 89
all 22139
imp 22140 89
imp 20305 121
imp 8203 22142
= 128 17
imp 22144 89
all 22145
imp 22146 89
imp 108 1289
imp 22147 22148
all 22149
spec 125 5 3844
spec 22150 112 22151
spec 22143 334 22152
mp 8623 22153 3844
+ 6729 1
= 22155 257
imp 22156 89
all 22157
imp 22158 89
= 128 6729
imp 22160 89
all 22161
imp 22162 89
* 51 263
= 8206 22164
imp 22165 89
all 22166
imp 22167 89
+ 22164 1
= 22169 5
imp 22170 89
all 22171
imp 22172 89
imp 22173 20305
imp 22168 22174
imp 108 20312
imp 8226 22176
all 22177
spec 125 112 3844
spec 22178 6706 22179
spec 22175 334 22180
= 112 6706
imp 13468 20305
spec 110 112 3844
spec 22183 6706 22184
= 1 6729
spec 56 112 3844
refl 6706
law 22188
subst 22186 6706 112 22187 22189
mp 22182 22185 22190
mp 22163 22181 22191
= 22169 1222
imp 22193 89
all 22194
imp 22195 89
imp 20305 22196
imp 14320 22197
= 231 372
imp 22199 89
all 22200
imp 22201 89
+ 6744 1
= 22203 1794
imp 22204 89
all 22205
imp 22206 89
imp 108 22207
imp 22202 22208
all 22209
= 22203 148
imp 22211 89
all 22212
imp 22213 89
imp 108 22214
imp 1152 22215
all 22216
all 22217
spec 157 51 3844
spec 22218 168 22219
spec 22210 112 22220
spec 22198 112 22221
mp 14316 22222 14329
spec 92 112 3844
mp 12661 22223 22224
mp 22159 22192 22225
mp 22141 22154 22226
mp 22134 22137 22227
mp 262 3844 22228
* 1 22127
+ 22230 127
* 22231 335
+ 22232 5
= 22129 22233
spec 22099 22231 3844
s 1129
* 22236 22095
+ 263 22237
* 1 22095
+ 22239 263
* 22240 258
+ 22241 17
= 22238 22242
s 21349
* 6860 273
+ 22245 5
* 22244 22246
+ 273 22247
* 1 22246
+ 22249 273
* 22250 6861
+ 22251 5
= 22248 22252
all 22253
s 21368
* 7000 17
+ 22256 5
* 22255 22257
+ 17 22258
* 1 22257
+ 22260 17
* 22261 7001
+ 22262 5
= 22259 22263
all 22264
all 22265
spec 1127 334 3844
spec 22266 127 22267
spec 22254 5 22268
spec 22243 1 22269
mp 22234 22235 22270
intro 22271
mp 22101 22229 22272
intro 22273
mp 22104 3844 22274
= 21415 22109
imp 22276 89
all 22277
imp 22278 89
* 6816 1
= 22280 5
imp 22281 89
all 22282
imp 22283 89
= 7510 6822
imp 22285 89
all 22286
imp 22287 89
imp 22288 89
imp 6820 22289
imp 22290 89
imp 22284 22291
imp 6829 22292
+ 22245 112
* 22044 22294
= 169 20093
imp 22296 89
all 22297
imp 22298 89
+ 20098 17
= 830 22300
imp 22301 89
all 22302
imp 22303 89
imp 22304 89
imp 22299 22305
imp 22306 89
* 20093 1
= 22308 5
imp 22309 89
all 22310
imp 22311 89
+ 830 5
= 22313 22300
imp 22314 89
all 22315
imp 22316 89
imp 22317 89
imp 22299 22318
imp 22319 89
imp 22312 22320
imp 22307 22321
all 22322
= 169 20632
imp 22324 89
all 22325
imp 22326 89
+ 20637 17
= 795 22328
imp 22329 89
all 22330
imp 22331 89
imp 22332 89
imp 22327 22333
imp 22334 89
* 20632 1
= 22336 5
imp 22337 89
all 22338
imp 22339 89
+ 795 5
= 22341 22328
imp 22342 89
all 22343
imp 22344 89
imp 22345 89
imp 22327 22346
imp 22347 89
imp 22340 22348
imp 22335 22349
all 22350
all 22351
= 311 265
imp 22353 89
all 22354
imp 22355 89
imp 22356 89
imp 262 22357
imp 22358 89
+ 311 5
= 22360 265
imp 22361 89
all 22362
imp 22363 89
imp 22364 89
imp 262 22365
imp 22366 89
imp 1133 22367
imp 22359 22368
all 22369
all 22370
all 22371
spec 1147 273 3844
spec 22372 263 22373
spec 22352 5 22374
spec 22323 1 22375
spec 22293 22295 22376
mp 1185 22377 3844
= 21415 22106
imp 22379 89
all 22380
imp 22381 89
* 449 288
s 22383
* 22384 127
s 22385
= 22280 22386
imp 22387 89
all 22388
imp 22389 89
* 22386 5
= 22280 22391
imp 22392 89
all 22393
imp 22394 89
imp 22390 22395
= 22308 17
imp 22397 89
all 22398
imp 22399 89
= 22308 69
imp 22401 89
all 22402
imp 22403 89
imp 22400 22404
all 22405
spec 945 22041 3844
spec 22406 22044 22407
spec 22396 22294 22408
* 6 288
s 22410
* 22411 1
= 22412 22386
imp 22413 89
all 22414
imp 22415 89
imp 2751 22416
spec 22417 5 3844
mp 1170 22418 3844
mp 22382 22409 22419
mp 22279 22378 22420
intro 22421
intro 22422
gen 22423
gen 22424
mp 22121 22275 22425
intro 22426
mp 22124 22130 22427
intro 22428
mp 22092 3844 22429
intro 22430
gen 22431
mp 22052 22075 22432
intro 22433
dne 22434
intro 22435
intro 22436
intro 22437
gen 22438
gen 22439
gen 22440
gen 22441
mp 1209 22039 22442
intro 22443
mp 262 3844 3844
intro 22445
intro 22446
mp 271 3844 22447
intro 22448
dne 22449
mp 262 3844 22450
mp 269 3844 3844
intro 22452
intro 22453
mp 271 3844 22454
intro 22455
dne 22456
+ 273 17
= 22458 7144
imp 22459 89
all 22460
imp 22461 89
= 21349 17
imp 22463 89
all 22464
+ 7006 127
= 1885 22466
imp 22467 89
all 22468
imp 22469 89
* 8 6861
+ 22471 112
= 22458 22472
spec 22468 8 3844
* 18 7001
+ 22475 127
= 20558 22476
* 5 6861
+ 22478 112
subst 6768 273 22479 3844 18204
* 17 7001
+ 22481 127
+ 22482 1
= 22483 22476
* 7001 5
= 1 22485
refl 21349
law 22487
subst 22486 21349 17 3844 22488
subst 11985 17 21349 22489 11987
+ 22482 22485
= 22491 1
* 1 16262
+ 2426 112
+ 16263 22494
+ 5 22495
+ 16787 22496
+ 22493 22497
+ 1 22498
= 1 22476
= 22476 1
+ 16263 2426
+ 5 22502
+ 16787 22503
+ 22493 22504
+ 1 22505
+ 22506 112
+ 16282 13495
+ 17 22508
+ 9626 22509
+ 17490 22510
+ 5 22511
+ 22512 127
= 22513 1
+ 22505 112
+ 1 22515
+ 22511 127
+ 5 22517
= 22518 8
= 22517 1
+ 22504 112
+ 22493 22521
+ 22510 127
+ 17490 22523
+ 17490 1
= 22524 22525
= 22523 1
+ 22503 112
+ 16787 22528
+ 22509 127
+ 9626 22530
+ 9626 1
= 22531 22532
= 22530 1
+ 22502 112
+ 5 22535
+ 22508 127
+ 17 22537
= 22538 25
+ 22508 1
+ 13495 1
+ 16282 22541
= 22540 22542
+ 16417 5
+ 22544 1
+ 16417 8
= 22545 22546
all 22547
spec 23 16263 3844
spec 22548 2426 22549
spec 22543 112 22550
refl 22536
law 22552
subst 22539 22535 22495 22551 22553
+ 22509 1
+ 17 22540
= 22555 22556
+ 112 8
= 159 22558
all 22559
spec 23 5 3844
spec 22560 22502 22561
spec 22557 112 22562
subst 22534 22536 22496 22554 22563
refl 22529
law 22565
subst 22533 22528 22496 22564 22566
+ 22510 1
+ 9626 22555
= 22568 22569
+ 14167 5
+ 22571 1
+ 14167 8
= 22572 22573
all 22574
spec 23 16787 3844
spec 22575 22503 22576
spec 22570 112 22577
subst 22527 22529 22497 22567 22578
refl 22522
law 22580
subst 22526 22521 22497 22579 22581
+ 22511 1
+ 17490 22568
= 22583 22584
+ 17496 5
+ 22586 1
+ 17496 8
= 22587 22588
all 22589
spec 23 22493 3844
spec 22590 22504 22591
spec 22585 112 22592
subst 22520 22522 22498 22582 22593
refl 22516
law 22595
subst 22519 22515 22498 22594 22596
+ 22512 1
+ 5 22583
= 22598 22599
spec 23 1 3844
spec 22 22505 22601
spec 22600 112 22602
subst 22514 22516 22499 22597 22603
= 22476 18387
= 22475 1
+ 16262 263
+ 51 22607
* 13 22608
+ 5 17
+ 16255 273
+ 51 22611
* 22610 22612
= 22613 1
+ 22493 16787
+ 1 22615
+ 22616 22503
+ 17490 9626
+ 5 22618
+ 22619 22509
= 22620 1
+ 22615 22503
+ 1 22622
+ 22618 22509
+ 5 22624
= 22625 8
+ 22618 1
+ 17490 22532
= 22627 22628
spec 22590 16787 22591
spec 22629 22503 22630
refl 22623
law 22632
subst 22626 22622 22505 22631 22633
+ 22619 1
+ 5 22627
= 22635 22636
spec 22 22615 22601
spec 22637 22503 22638
subst 22621 22623 22506 22634 22639
* 1 22608
* 5 22608
+ 22641 22642
* 5 22612
* 17 22612
+ 22644 22645
= 22646 1
+ 22616 22642
+ 22619 22645
= 22649 22635
= 22645 1
* 5 22607
+ 13321 22652
* 17 51
* 17 22611
+ 22654 22655
= 22656 1
+ 5 22652
+ 17 22655
= 22659 25
+ 16255 1
* 17 22661
+ 16282 70
= 22662 22663
spec 17438 16262 17439
spec 22664 263 22665
refl 22658
law 22667
subst 22660 22652 22502 22666 22668
+ 1 22655
= 22656 22670
spec 53 5 3844
refl 22653
law 22673
subst 22671 13321 5 22672 22674
subst 22657 22658 22503 22669 22675
* 17 231
+ 22654 70
= 22677 22678
spec 17438 51 17439
spec 22679 22607 22680
subst 22651 22653 22503 22676 22681
refl 22648
law 22683
subst 22650 22642 22503 22682 22684
+ 1 22645
= 22646 22686
= 22644 1
* 1 22607
+ 52 22689
* 5 22611
+ 13321 22691
= 22692 1
+ 1 22689
+ 5 22691
= 22695 8
* 5 22661
+ 17490 59
= 22697 22698
spec 74 1 3844
spec 73 16262 22700
spec 22699 263 22701
refl 22694
law 22703
subst 22696 22689 22615 22702 22704
+ 1 22691
= 22692 22706
refl 22690
law 22708
subst 22707 52 1 13324 22709
subst 22693 22694 22616 22705 22710
* 5 231
+ 13321 59
= 22712 22713
spec 73 51 22700
spec 22714 22607 22715
subst 22688 22690 22616 22711 22716
refl 22643
law 22718
subst 22687 22641 22616 22717 22719
subst 22647 22648 22617 22685 22720
* 22610 1
+ 59 70
= 22722 22723
spec 80 1 3844
spec 79 5 22725
spec 22724 22608 22726
subst 22614 22643 22617 22721 22727
subst 22614 22617 22506 22640 22728
* 13 6861
* 22610 7001
= 22731 22722
= 7001 1
+ 22607 51
+ 22611 51
= 22735 1
+ 16262 15405
+ 16255 231
+ 51 22661
= 22738 22739
+ 16284 8
+ 16284 1
+ 5 22742
= 22741 22743
all 22744
spec 34 16262 3844
spec 22745 51 22746
spec 22740 263 22747
+ 16262 15434
+ 16255 15300
= 22750 22661
refl 22749
law 22752
subst 22751 15434 15405 15437 22753
+ 22611 1
+ 16255 1538
= 22755 22756
+ 16284 5
+ 22758 1
= 22759 22741
all 22760
spec 23 16262 3844
spec 22761 263 22762
spec 22757 51 22763
subst 22736 22749 22737 22754 22764
subst 22736 22737 22608 22748 22765
s 22607
= 1 22735
+ 22607 0
s 22769
+ 22611 0
s 22771
= 22772 193
add0 22607
law 22774
refl 22770
law 22776
subst 22773 22769 22607 22775 22777
addS 22607 0
law 22779
subst 22736 22770 22767 22778 22780
refl 22734
law 22782
subst 22768 22734 22767 22781 22783
= 7001 193
= 7000 1
+ 51 127
* 22787 263
* 15405 273
= 22789 1
+ 263 16262
spec 15435 16262 15436
+ 22164 16262
* 51 273
+ 22794 16255
+ 1 16255
= 22795 22796
spec 56 263 3844
refl 22793
law 22799
subst 22797 22164 263 22798 22800
= 17445 17447
spec 15691 127 15692
spec 22802 263 22803
subst 22790 22793 22791 22801 22804
subst 22790 22791 22607 22792 22805
= 7000 13487
= 372 1
+ 127 51
spec 17897 51 17898
= 1 15434
= 15434 1
s 13148
= 15441 193
add0 127
law 22815
refl 22813
law 22817
subst 22814 13148 127 22816 22818
addS 127 0
law 22820
subst 22812 22813 410 22819 22821
refl 22809
law 22823
subst 22811 22809 410 22822 22824
subst 22808 22809 22787 22810 22825
refl 6860
law 22827
subst 22807 410 22787 22826 22828
subst 22786 22788 22607 22806 22829
refl 6861
law 22831
subst 22785 6860 22607 22830 22832
subst 22733 22767 22734 22784 22833
subst 22733 22734 22608 22766 22834
refl 22730
law 22836
subst 22732 6861 22608 22835 22837
= 22475 7006
spec 22021 1 22022
refl 22471
law 22841
subst 22839 8 13 22840 22842
subst 22606 22730 22609 22838 22843
subst 22606 22609 22506 22729 22844
refl 22472
law 22846
subst 22605 22471 22506 22845 22847
subst 22501 22507 22499 22604 22848
subst 22500 22472 22499 22849 22847
+ 22496 22616
+ 13495 127
+ 16282 22852
+ 17 22853
+ 22854 22619
= 22855 1
+ 16787 22495
+ 22493 22857
+ 1 22858
+ 5 22859
+ 9626 22853
+ 17490 22861
+ 5 22862
+ 17 22863
= 22864 1
+ 5 22858
+ 1 22866
+ 17 22862
+ 5 22868
= 22869 8
= 22868 1
+ 5 22857
+ 22493 22872
+ 17 22861
+ 17490 22874
= 22875 22525
+ 17 22532
+ 9626 25
= 22877 22878
+ 5 113
= 22558 22880
all 22881
spec 34 5 3844
spec 22882 16787 22883
spec 22879 22495 22884
refl 22873
law 22886
subst 22876 22872 22497 22885 22887
+ 17 22525
+ 17490 25
= 22889 22890
spec 22882 22493 22883
spec 22891 22857 22892
subst 22871 22873 22498 22888 22893
refl 22867
law 22895
subst 22870 22866 22498 22894 22896
spec 22882 1 22883
spec 32 22858 22898
subst 22865 22867 22499 22897 22899
+ 22495 22616
+ 5 22901
+ 22853 22619
+ 17 22903
= 22904 25
= 22903 1
+ 16787 22494
+ 22493 22907
+ 1 22908
+ 16263 22909
+ 9626 22852
+ 17490 22911
+ 5 22912
+ 16282 22913
= 22914 1
+ 16263 22908
+ 1 22916
+ 16282 22912
+ 5 22918
= 22919 8
= 22918 1
+ 16263 22907
+ 22493 22922
+ 16282 22911
+ 17490 22924
= 22925 22525
+ 16282 22532
+ 16282 1
+ 9626 22928
= 22927 22929
+ 16417 1
+ 5 22931
= 22546 22932
all 22933
spec 34 16263 3844
spec 22934 16787 22935
spec 22930 22494 22936
refl 22923
law 22938
subst 22926 22922 22857 22937 22939
+ 16282 22525
+ 17490 22928
= 22941 22942
spec 22934 22493 22935
spec 22943 22907 22944
subst 22921 22923 22858 22940 22945
refl 22917
law 22947
subst 22920 22916 22858 22946 22948
+ 16282 8
+ 5 22928
= 22950 22951
spec 22934 1 22935
spec 22952 22908 22953
subst 22915 22917 22859 22949 22954
+ 22494 22616
+ 16263 22956
+ 22852 22619
+ 16282 22958
= 22959 22928
= 22958 1
+ 16787 112
+ 22493 22962
+ 1 22963
+ 2426 22964
+ 9626 127
+ 17490 22966
+ 5 22967
+ 13495 22968
= 22969 1
+ 2426 22963
+ 1 22971
+ 13495 22967
+ 5 22973
= 22974 8
= 22973 1
+ 2426 22962
+ 22493 22977
+ 13495 22966
+ 17490 22979
= 22980 22525
+ 13495 22532
+ 9626 22541
= 22982 22983
+ 9780 8
+ 5 15735
= 22985 22986
all 22987
spec 34 2426 3844
spec 22988 16787 22989
spec 22984 112 22990
refl 22978
law 22992
subst 22981 22977 22907 22991 22993
+ 13495 22525
+ 17490 22541
= 22995 22996
spec 22988 22493 22989
spec 22997 22962 22998
subst 22976 22978 22908 22994 22999
refl 22972
law 23001
subst 22975 22971 22908 23000 23002
+ 13495 8
+ 5 22541
= 23004 23005
spec 22988 1 22989
spec 23006 22963 23007
subst 22970 22972 22909 23003 23008
+ 112 22616
+ 2426 23010
+ 127 22619
+ 13495 23012
= 23013 22541
= 23012 1
+ 112 22615
+ 1 23016
+ 127 22618
+ 5 23018
= 23019 8
= 23018 1
+ 112 16787
+ 22493 23022
+ 127 9626
+ 17490 23024
= 23025 22525
= 128 18387
spec 15 112 3844
spec 23027 16787 23028
refl 23023
law 23030
subst 23026 23022 22962 23029 23031
+ 127 22525
+ 17490 128
= 23033 23034
+ 263 8
+ 5 8206
= 23036 23037
all 23038
spec 34 112 3844
spec 23039 22493 23040
spec 23035 16787 23041
subst 23021 23023 22963 23032 23042
refl 23017
law 23044
subst 23020 23016 22963 23043 23045
+ 5 128
= 15763 23047
spec 23039 1 23040
spec 23048 22615 23049
subst 23015 23017 22964 23046 23050
refl 23011
law 23052
subst 23014 23010 22964 23051 23053
+ 22852 1
+ 13495 128
= 23055 23056
+ 9780 5
+ 23058 1
= 23059 22985
all 23060
spec 23 2426 3844
spec 23061 112 23062
spec 23057 22616 23063
subst 22961 23011 22965 23054 23064
subst 22961 22965 22909 23009 23065
refl 22957
law 23067
subst 22960 22956 22909 23066 23068
+ 22853 1
+ 16282 23055
= 23070 23071
spec 22548 22494 22549
spec 23072 22616 23073
subst 22906 22957 22910 23069 23074
subst 22906 22910 22859 22955 23075
refl 22902
law 23077
subst 22905 22901 22859 23076 23078
+ 22854 1
+ 17 23070
= 23080 23081
spec 22560 22495 22561
spec 23082 22616 23083
subst 22856 22902 22860 23079 23084
subst 22856 22860 22499 22900 23085
+ 22496 21349
+ 22854 22485
= 23088 23080
= 22485 1
* 22608 1
* 22612 5
= 23092 1
* 22607 1
+ 55 23094
* 22611 5
+ 237 23096
= 23097 1
+ 1 23094
+ 5 23096
= 23100 8
= 23096 1
* 16262 1
+ 23103 16795
* 16255 5
+ 23105 14173
= 23106 1
+ 22493 16795
+ 17490 14173
= 23109 22525
refl 23108
law 23111
subst 23110 16795 16787 16800 23112
= 23106 17454
= 23105 1
* 127 16787
* 263 9626
= 23117 1
* 16836 263
* 2426 1
* 5 16795
= 23120 23121
spec 85 127 16792
spec 23122 263 23123
* 16758 263
* 13506 273
= 23126 13487
= 16795 16787
spec 66 127 3844
spec 23128 1 23129
refl 23125
law 23131
subst 23127 16758 16836 23130 23132
= 1 23126
spec 17170 1 17171
spec 16742 263 23135
subst 23134 23125 23116 23136 23132
subst 23118 23125 23119 23133 23137
subst 23118 23119 22493 23124 23138
* 127 16795
* 263 14173
= 23141 16795
refl 23140
law 23143
subst 23142 16795 16787 16800 23144
spec 17662 1 17663
subst 23115 23140 23116 23145 23146
subst 23115 23116 22493 23139 23147
refl 23104
law 23149
subst 23114 23103 22493 23148 23150
subst 23107 23108 22615 23113 23151
* 22611 1
+ 17660 13460
= 23153 23154
* 22758 1
+ 17686 59
= 23156 23157
all 23158
spec 80 16262 3844
spec 23159 263 23160
spec 23155 1 23161
subst 23102 23104 22615 23152 23162
refl 23099
law 23164
subst 23101 23094 22615 23163 23165
+ 1 23096
= 23097 23167
refl 23095
law 23169
subst 23168 55 1 17456 23170
subst 23098 23099 22616 23166 23171
* 22612 1
+ 55 23153
= 23173 23174
spec 15691 22607 15692
spec 23175 1 23176
subst 23093 23095 22616 23172 23177
= 22485 64
subst 23179 6861 22608 22835 22488
subst 23090 23091 22616 23178 23180
refl 23087
law 23182
subst 23089 21349 22616 23181 23183
+ 1 22485
= 22491 23185
= 22482 1
= 22482 18387
= 22481 1
= 22481 70
refl 22478
law 23191
subst 23190 6861 22608 22835 23192
subst 23189 22642 22503 22682 23193
refl 22479
law 23195
subst 23188 22478 22503 23194 23196
subst 23187 22528 22496 22564 23197
+ 22479 21349
refl 23199
law 23200
subst 23186 22479 22496 23198 23201
subst 22492 23087 22851 23184 23202
subst 22492 22851 22499 23086 23203
subst 22492 22499 22472 22850 23204
subst 22484 21349 17 22490 23205
subst 22477 22479 273 22480 23206
mp 22473 22474 23207
intro 23208
mp 22470 3844 23209
intro 23210
gen 23211
mp 22465 3844 23212
intro 23213
dne 23214
mp 22462 3844 23215
intro 23216
gen 23217
mp 268 22457 23218
intro 23219
dne 23220
mp 1138 22451 23221
intro 23222
intro 23223
intro 23224
gen 23225
gen 23226
gen 23227
gen 23228
gen 23229
mp 1148 22444 23230
intro 23231
+ 9489 17
* 1319 23233
+ 112 23234
= 23235 1
* 1 13479
* 112 112
* 17 23238
* 1 23239
+ 17 13479
+ 5 23241
+ 23240 23242
+ 23237 23243
+ 16252 23244
+ 64 23245
* 5 23233
+ 23247 112
* 23248 410
+ 23249 17
= 1 23250
= 23250 1
+ 23240 23241
+ 23237 23253
+ 16252 23254
+ 64 23255
+ 23256 5
* 112 127
* 5 23258
* 127 127
* 112 23260
* 5 23261
+ 112 23258
+ 23262 23263
+ 23259 23264
+ 16293 23265
+ 13477 23266
+ 23267 17
= 23268 1
+ 23255 5
+ 64 23270
+ 23266 17
+ 13477 23272
= 23273 17011
= 23272 1
+ 23254 5
+ 16252 23276
+ 23265 17
+ 16293 23278
= 23279 16322
= 23278 1
+ 23253 5
+ 23237 23282
+ 23264 17
+ 23259 23284
+ 23259 1
= 23285 23286
= 23284 1
+ 23241 5
+ 23240 23289
+ 23263 17
+ 23262 23291
+ 23262 1
= 23292 23293
= 23291 1
+ 5 13479
+ 17 23296
+ 112 25
+ 17 113
= 23298 23299
all 23048
spec 34 17 3844
spec 23301 5 23302
spec 23300 13479 23303
+ 17 16989
+ 23258 17
+ 112 23306
= 23307 113
+ 23258 1
+ 1 23258
= 23309 23310
spec 15 13479 3844
spec 23311 5 23312
refl 23305
law 23314
subst 23308 16989 23296 23313 23315
+ 23263 1
+ 112 23309
= 23317 23318
spec 15765 13479 15766
spec 23319 5 23320
subst 23295 23305 23297 23316 23321
subst 23295 23297 23242 23304 23322
refl 23290
law 23324
subst 23294 23289 23242 23323 23325
+ 23264 1
+ 23262 23317
= 23327 23328
* 263 263
* 127 23330
* 17 23331
+ 23332 5
+ 23333 1
+ 23332 8
= 23334 23335
all 23336
spec 23 23240 3844
spec 23337 23241 23338
spec 23329 5 23339
subst 23288 23290 23243 23326 23340
refl 23283
law 23342
subst 23287 23282 23243 23341 23343
+ 23265 1
+ 23259 23327
= 23345 23346
* 17 16262
+ 23348 5
+ 23349 1
+ 23348 8
= 23350 23351
all 23352
spec 23 23237 3844
spec 23353 23253 23354
spec 23347 5 23355
subst 23281 23283 23244 23344 23356
refl 23277
law 23358
subst 23280 23276 23244 23357 23359
+ 23266 1
+ 16293 23345
= 23361 23362
spec 16697 23254 16698
spec 23363 5 23364
subst 23275 23277 23245 23360 23365
refl 23271
law 23367
subst 23274 23270 23245 23366 23368
+ 23267 1
+ 13477 23361
= 23370 23371
spec 17917 23255 17918
spec 23372 5 23373
subst 23269 23271 23246 23369 23374
= 23250 42
= 23249 1
+ 23237 17
+ 64 23378
+ 51 112
* 23379 23380
+ 23259 112
+ 13477 23382
* 23383 22787
= 23384 1
+ 64 16252
+ 23386 23254
+ 13477 16293
+ 23388 1
+ 13477 16322
= 23389 23390
spec 17917 16252 17918
spec 23391 23254 23392
* 64 23380
* 23378 23380
+ 23394 23395
* 13477 22787
* 23382 22787
+ 23397 23398
= 23399 1
+ 23386 23395
+ 23388 23398
= 23402 23389
= 23398 1
+ 23237 23240
+ 23405 23241
+ 23259 23262
+ 23407 1
+ 23259 23293
= 23408 23409
spec 23353 23240 23354
spec 23410 23241 23411
* 23237 23380
* 17 23380
+ 23413 23414
* 23259 22787
* 112 22787
+ 23416 23417
= 23418 1
+ 23405 23414
+ 23407 23417
= 23421 23408
= 23417 1
+ 22654 13479
* 112 51
+ 23425 23258
= 23426 23310
spec 53 17 3844
refl 23424
law 23429
subst 23427 22654 17 23428 23430
* 112 231
+ 23425 934
= 23432 23433
* 127 8
* 127 5
+ 23436 16758
= 23435 23437
all 23438
spec 74 17 3844
spec 23439 51 23440
spec 23434 112 23441
subst 23423 23424 23241 23431 23442
refl 23420
law 23444
subst 23422 23414 23241 23443 23445
+ 1 23417
= 23418 23447
= 23416 1
* 23237 51
* 23237 112
+ 23450 23451
* 23259 51
* 23259 127
+ 23453 23454
= 23455 1
+ 23237 23451
+ 23259 23454
= 23458 23286
= 23454 1
* 13479 112
* 1 23461
* 23258 127
* 5 23463
= 23464 59
* 23258 1
* 112 16758
= 23466 23467
* 23436 1
* 127 59
= 23469 23470
all 23471
spec 86 17 3844
spec 23472 112 23473
spec 23468 112 23474
refl 23462
law 23476
subst 23465 23461 23239 23475 23477
* 23259 1
* 5 23466
= 23479 23480
spec 85 13479 16792
spec 23481 112 23482
subst 23460 23462 23240 23478 23483
refl 23457
law 23485
subst 23459 23451 23240 23484 23486
+ 1 23454
= 23455 23488
spec 53 23237 3844
refl 23452
law 23491
subst 23489 23450 23237 23490 23492
subst 23456 23457 23405 23487 23493
* 23259 231
+ 23453 23479
= 23495 23496
* 23348 8
* 23348 5
* 23348 1
+ 23499 23500
= 23498 23501
all 23502
spec 74 23237 3844
spec 23503 51 23504
spec 23497 112 23505
subst 23449 23452 23405 23494 23506
refl 23415
law 23508
subst 23448 23413 23405 23507 23509
subst 23419 23420 23406 23446 23510
* 23382 1
+ 23479 934
= 23512 23513
* 23349 1
+ 23500 59
= 23515 23516
all 23517
spec 80 23237 3844
spec 23518 17 23519
spec 23514 23380 23520
subst 23404 23415 23406 23511 23521
subst 23404 23406 23254 23412 23522
refl 23401
law 23524
subst 23403 23395 23254 23523 23525
+ 1 23398
= 23399 23527
= 23397 1
* 64 51
+ 23530 16936
* 13477 51
+ 23532 16939
= 23533 1
+ 64 16936
+ 13477 16939
= 23536 17011
refl 23535
law 23538
subst 23537 16936 16252 16981 23539
+ 1 16939
= 23533 23541
spec 53 64 3844
refl 23531
law 23544
subst 23542 23530 64 23543 23545
subst 23534 23535 23386 23540 23546
* 13477 231
+ 23532 16977
= 23548 23549
spec 17877 51 17878
spec 23550 112 23551
subst 23529 23531 23386 23547 23552
refl 23396
law 23554
subst 23528 23394 23386 23553 23555
subst 23400 23401 23387 23526 23556
* 23383 1
+ 16977 23512
= 23558 23559
spec 16993 23378 16994
spec 23560 23380 23561
subst 23385 23396 23387 23557 23562
subst 23385 23387 23256 23393 23563
* 23379 256
* 23383 410
= 23566 23558
= 410 1
+ 112 51
spec 23027 51 23028
= 1 22809
= 22809 1
s 13079
= 22813 193
add0 112
law 23575
refl 23573
law 23577
subst 23574 13079 112 23576 23578
addS 112 0
law 23580
subst 23572 23573 256 23579 23581
refl 23569
law 23583
subst 23571 23569 256 23582 23584
subst 23568 23569 23380 23570 23585
refl 23565
law 23587
subst 23567 256 23380 23586 23588
* 1 410
= 23249 23590
= 23248 1
+ 64 23237
+ 23593 17
+ 13477 23259
+ 23595 1
+ 13477 23286
= 23596 23597
spec 17917 23237 17918
spec 23598 17 23599
= 23248 20558
= 23247 1
* 1 23296
* 5 25
+ 13477 59
= 23604 23605
spec 73 5 22700
spec 23606 13479 23607
= 23247 59
= 23233 1
= 23233 42
= 16758 16836
spec 66 112 3844
spec 23612 17 23613
refl 1117
law 23615
subst 23611 688 13479 23614 23616
subst 23610 16989 23296 23313 23617
refl 1120
law 23619
subst 23609 1117 23296 23618 23620
subst 23602 23603 23593 23608 23621
refl 1121
law 23623
subst 23601 1120 23593 23622 23624
subst 23592 23594 23379 23600 23625
refl 1122
law 23627
subst 23591 1121 23379 23626 23628
subst 23377 23565 23381 23589 23629
subst 23377 23381 23256 23564 23630
refl 1123
law 23632
subst 23376 1122 23256 23631 23633
subst 23252 23257 23246 23375 23634
subst 23251 1123 23246 23635 23633
+ 23240 23296
+ 23237 23637
+ 16252 23638
+ 64 23639
+ 17 23640
+ 17 23258
+ 23262 23642
+ 23259 23643
+ 16293 23644
+ 13477 23645
+ 112 23646
= 23647 1
+ 17 23639
+ 64 23649
+ 112 23645
+ 13477 23651
= 23652 17011
= 23651 1
+ 17 23638
+ 16252 23655
+ 112 23644
+ 16293 23657
= 23658 16322
= 23657 1
+ 17 23637
+ 23237 23661
+ 112 23643
+ 23259 23663
= 23664 23286
= 23663 1
+ 23240 23297
+ 112 23642
+ 23262 23668
= 23669 23293
refl 23667
law 23671
subst 23670 23297 23242 23304 23672
+ 112 23293
+ 23262 113
= 23674 23675
spec 23301 23240 23302
spec 23676 23296 23677
subst 23666 23667 23243 23673 23678
refl 23662
law 23680
subst 23665 23661 23243 23679 23681
+ 112 23286
+ 23259 113
= 23683 23684
spec 23301 23237 23302
spec 23685 23637 23686
subst 23660 23662 23244 23682 23687
refl 23656
law 23689
subst 23659 23655 23244 23688 23690
+ 112 16322
+ 16293 113
= 23692 23693
spec 23301 16252 23302
spec 23694 23638 23695
subst 23654 23656 23245 23691 23696
refl 23650
law 23698
subst 23653 23649 23245 23697 23699
+ 112 17011
+ 13477 113
= 23701 23702
spec 23301 64 23302
spec 23703 23639 23704
subst 23648 23650 23246 23700 23705
= 23235 113
= 23234 1
+ 1 13509
+ 51 23709
* 23710 23296
+ 5 10681
+ 51 23712
* 23713 23642
= 23714 1
+ 16252 23405
+ 64 23716
+ 23296 23717
+ 16293 23407
+ 13477 23719
+ 23642 23720
= 23721 1
+ 23240 13479
+ 23237 23723
+ 16252 23724
+ 64 23725
+ 5 23726
+ 23262 23258
+ 23259 23728
+ 16293 23729
+ 13477 23730
+ 17 23731
= 23732 1
+ 5 23725
+ 64 23734
+ 17 23730
+ 13477 23736
= 23737 17011
= 23736 1
+ 5 23724
+ 16252 23740
+ 17 23729
+ 16293 23742
= 23743 16322
= 23742 1
+ 5 23723
+ 23237 23746
+ 17 23728
+ 23259 23748
= 23749 23286
+ 17 23293
+ 23262 25
= 23751 23752
spec 22882 23240 22883
spec 23753 13479 23754
refl 23747
law 23756
subst 23750 23746 23637 23755 23757
+ 17 23286
+ 23259 25
= 23759 23760
spec 22882 23237 22883
spec 23761 23723 23762
subst 23745 23747 23638 23758 23763
refl 23741
law 23765
subst 23744 23740 23638 23764 23766
+ 17 16322
+ 16293 25
= 23768 23769
spec 22882 16252 22883
spec 23770 23724 23771
subst 23739 23741 23639 23767 23772
refl 23735
law 23774
subst 23738 23734 23639 23773 23775
+ 17 17011
+ 13477 25
= 23777 23778
spec 22882 64 22883
spec 23779 23725 23780
subst 23733 23735 23640 23776 23781
+ 13479 23717
+ 5 23783
+ 23258 23720
+ 17 23785
= 23786 25
= 23785 1
+ 13479 23716
+ 64 23789
+ 23258 23719
+ 13477 23791
= 23792 17011
= 23791 1
+ 13479 23405
+ 16252 23795
+ 23258 23407
+ 16293 23797
= 23798 16322
= 23797 1
+ 13479 23240
+ 23237 23801
+ 23258 23262
+ 23259 23803
= 23804 23286
spec 23311 23240 23312
refl 23802
law 23807
subst 23805 23801 23723 23806 23808
+ 23258 23286
+ 23259 23309
= 23810 23811
+ 16262 8
+ 16262 1
+ 5 23814
= 23813 23815
all 23816
spec 34 13479 3844
spec 23817 23237 23818
spec 23812 23240 23819
subst 23800 23802 23724 23809 23820
refl 23796
law 23822
subst 23799 23795 23724 23821 23823
+ 23258 16322
+ 16293 23309
= 23825 23826
spec 23817 16252 23818
spec 23827 23405 23828
subst 23794 23796 23725 23824 23829
refl 23790
law 23831
subst 23793 23789 23725 23830 23832
+ 23258 17011
+ 13477 23309
= 23834 23835
spec 23817 64 23818
spec 23836 23716 23837
subst 23788 23790 23726 23833 23838
refl 23784
law 23840
subst 23787 23783 23726 23839 23841
+ 23642 1
+ 17 23309
= 23843 23844
spec 22560 13479 22561
spec 23845 23717 23846
subst 23722 23784 23727 23842 23847
subst 23722 23727 23640 23782 23848
* 51 23296
* 23709 23296
+ 23850 23851
* 51 23642
* 23712 23642
+ 23853 23854
= 23855 1
+ 23296 23851
+ 23642 23854
= 23858 23843
= 23854 1
+ 16252 23240
+ 23593 23861
+ 16293 23262
+ 23595 23863
= 23864 1
+ 23237 23861
+ 64 23866
+ 23259 23863
+ 13477 23868
= 23869 17011
+ 23259 16322
+ 16293 23286
= 23871 23872
+ 23348 1
+ 5 23874
= 23351 23875
all 23876
spec 34 23237 3844
spec 23877 16252 23878
spec 23873 23240 23879
refl 23867
law 23881
subst 23870 23866 23716 23880 23882
spec 23598 23861 23599
subst 23865 23867 23717 23883 23884
* 13509 23296
+ 23603 23886
* 5 23642
* 10681 23642
+ 23888 23889
= 23890 1
+ 23593 23886
+ 23595 23889
= 23893 23596
= 23889 1
* 13509 5
* 13509 13479
+ 23896 23897
* 10681 17
* 10681 23258
+ 23899 23900
= 23901 1
+ 16252 23897
+ 16293 23900
= 23904 16322
= 23900 1
* 112 13479
* 1 23907
* 127 23258
* 5 23909
= 23910 59
= 23909 1
* 688 112
* 9489 127
= 23914 16836
refl 23913
law 23916
subst 23915 688 13479 23614 23917
= 1 23914
* 9489 1
* 127 934
= 23920 23921
spec 16743 17 16744
spec 23922 112 23923
subst 23919 23913 23907 23924 23917
subst 23912 23913 23461 23918 23925
subst 23912 23461 23239 23475 23926
refl 23908
law 23928
subst 23911 23907 23239 23927 23929
* 10681 1
* 5 16758
= 23931 23932
spec 85 112 16792
spec 23933 13479 23934
subst 23906 23908 23240 23930 23935
refl 23903
law 23937
subst 23905 23897 23240 23936 23938
+ 1 23900
= 23901 23940
= 23899 1
* 1 148
* 5 146
= 23944 59
spec 23612 5 23613
refl 23943
law 23947
subst 23945 148 10740 23946 23948
spec 23933 5 23934
subst 23942 23943 16252 23949 23950
refl 23898
law 23952
subst 23941 23896 16252 23951 23953
subst 23902 23903 23861 23939 23954
* 10681 25
+ 23899 23931
= 23956 23957
* 13472 8
* 13472 5
* 13472 1
+ 23960 23961
= 23959 23962
all 23963
spec 74 13509 3844
spec 23964 5 23965
spec 23958 13479 23966
subst 23895 23898 23861 23955 23967
refl 23892
law 23969
subst 23894 23886 23861 23968 23970
+ 1 23889
= 23890 23972
refl 23887
law 23974
subst 23973 23603 23593 23608 23975
subst 23891 23892 23862 23971 23976
* 23712 1
+ 59 23931
= 23978 23979
spec 79 13509 22725
spec 23980 23296 23981
subst 23860 23887 23862 23977 23982
subst 23860 23862 23717 23885 23983
refl 23857
law 23985
subst 23859 23851 23717 23984 23986
+ 1 23854
= 23855 23988
= 23853 1
* 51 13479
+ 237 23991
* 51 23258
+ 6744 23993
= 23994 1
+ 5 23991
+ 17 23993
= 23997 25
spec 56 13479 3844
refl 23996
law 24000
subst 23998 23991 13479 23999 24001
+ 1 23993
= 23994 24003
refl 23992
law 24005
subst 24004 237 5 17078 24006
subst 23995 23996 23296 24002 24007
* 51 25
+ 6744 55
= 24009 24010
spec 16913 5 16914
spec 24011 13479 24012
subst 23990 23992 23296 24008 24013
refl 23852
law 24015
subst 23989 23850 23296 24014 24016
subst 23856 23857 23718 23987 24017
* 23713 1
+ 55 23978
= 24019 24020
spec 15691 23709 15692
spec 24021 23296 24022
subst 23715 23852 23718 24018 24023
subst 23715 23718 23640 23849 24024
* 23710 1117
* 23713 23233
= 24027 24019
refl 24026
law 24029
subst 24028 1117 23296 23618 24030
* 1 23233
= 23234 24032
= 1319 1
+ 23709 51
+ 23712 51
= 24036 1
+ 51 13509
+ 1 24038
+ 5 231
= 24040 15332
spec 34 1 3844
spec 33 51 24042
spec 24041 13509 24043
+ 13509 51
+ 1 24045
+ 10681 51
+ 5 24047
= 24048 8
+ 10681 1
+ 1 10681
= 24050 24051
spec 15 13509 3844
spec 24052 51 24053
refl 24046
law 24055
subst 24049 24045 24038 24054 24056
+ 23712 1
+ 5 24050
= 24058 24059
spec 22 13509 22601
spec 24060 51 24061
subst 24037 24046 24039 24057 24062
subst 24037 24039 23710 24044 24063
s 23709
= 1 24036
+ 23709 0
s 24067
+ 23712 0
s 24069
= 24070 193
add0 23709
law 24072
refl 24068
law 24074
subst 24071 24067 23709 24073 24075
addS 23709 0
law 24077
subst 24037 24068 24065 24076 24078
refl 24035
law 24080
subst 24066 24035 24065 24079 24081
= 1319 193
= 1222 1
* 23380 1
* 22787 5
= 24086 1
+ 55 934
+ 237 23436
= 24089 1
+ 1 934
+ 5 23436
= 24092 8
spec 23612 1 23613
refl 24091
law 24095
subst 24093 934 13509 24094 24096
+ 1 23436
= 24089 24098
refl 24088
law 24100
subst 24099 55 1 17456 24101
subst 24090 24091 23709 24097 24102
* 22787 1
+ 55 16758
= 24104 24105
spec 15691 112 15692
spec 24106 1 24107
subst 24087 24088 23709 24103 24108
= 1222 64
refl 983
law 24111
subst 24110 256 23380 23586 24112
subst 24084 24085 23709 24109 24113
refl 1116
law 24115
subst 24083 983 23709 24114 24116
subst 24034 24065 24035 24082 24117
subst 24034 24035 23710 24064 24118
refl 1118
law 24120
subst 24033 1116 23710 24119 24121
subst 23708 24026 23711 24031 24122
subst 23708 23711 23640 24025 24123
refl 1119
law 24125
subst 23707 1118 23640 24124 24126
subst 23236 23641 23246 23706 24127
subst 23236 23246 1123 23636 24128
gen 24129
gen 24130
gen 24131
gen 24132
mp 1128 23232 24133
intro 24134
imp 1097 22048
all 24136
imp 24137 89
all 24138
imp 24139 89
imp 204 24140
all 24141
spec 24141 1 3844
spec 92 1 3844
mp 92 24143 24144
intro 24145
imp 982 22048
all 24147
imp 24148 89
all 24149
imp 24150 89
imp 1053 24151
imp 24141 24152
all 24153
imp 255 1106
all 24155
imp 24156 89
all 24157
imp 24158 89
imp 97 24159
ind 24141
* 6 112
s 24162
* 24163 1
* 335 0
s 24165
= 24164 24166
imp 24167 89
all 24168
imp 24169 89
imp 255 24170
all 24171
spec 24157 0 3844
spec 181 1 3844
imp 97 186
imp 902 24175
imp 108 10129
imp 2114 24177
all 24178
spec 125 193 3844
spec 24179 0 24180
spec 24176 1 24181
mp 255 24182 3844
mp 97 24183 11036
mp 180 24174 24184
intro 24185
dne 24186
intro 24187
gen 24188
mp 24172 24173 24189
intro 24190
intro 24191
mp 24160 24161 24192
spec 21312 5 21313
mp 102 24194 21315
mp 1053 24195 3844
mp 204 3844 24196
* 7001 17
s 24198
= 22058 24199
imp 24200 89
all 24201
imp 24202 89
imp 12869 24203
all 24204
imp 24205 89
all 24206
imp 24207 89
* 1058 5
= 24209 22244
imp 24210 89
all 24211
imp 24212 89
imp 24213 89
all 24214
* 1172 5
= 24216 22255
imp 24217 89
all 24218
imp 24219 89
imp 24220 89
all 24221
imp 24222 89
imp 12828 24223
imp 12661 24224
imp 20859 24225
imp 20852 24226
imp 20443 20901
imp 925 24228
all 24229
* 1338 5
s 22280
= 24231 24232
imp 24233 89
all 24234
imp 24235 89
imp 24236 89
all 24237
imp 24238 89
imp 1053 24239
imp 11126 24240
imp 24230 24241
imp 20897 24242
all 24243
= 231 288
imp 24245 89
all 24246
imp 24247 89
= 59 277
imp 24249 89
all 24250
imp 24251 89
imp 1042 24252
imp 925 24253
all 24254
* 1370 5
* 20167 1
s 24257
= 24256 24258
imp 24259 89
all 24260
imp 24261 89
imp 24262 89
all 24263
imp 24264 89
imp 1053 24265
imp 780 24266
imp 24255 24267
imp 24248 24268
all 24269
all 24270
spec 1074 112 3844
spec 24271 17 24272
spec 24244 17 24273
spec 24227 5 24274
mp 1038 24275 3844
mp 1049 24276 3844
spec 92 17 3844
mp 12605 24277 24278
mp 1391 24279 3844
* 22384 17
s 24281
= 22412 24282
imp 24283 89
all 24284
imp 24285 89
imp 3571 24286
all 24287
imp 24288 89
all 24289
imp 24290 89
* 21095 1
* 21126 17
s 24293
= 24292 24294
imp 24295 89
all 24296
imp 24297 89
imp 3286 24298
all 24299
imp 24300 89
all 24301
imp 24302 89
* 127 24282
+ 24304 17
* 22384 24305
s 24306
= 22412 24307
imp 24308 89
all 24309
imp 24310 89
imp 3571 24311
all 24312
* 17 22244
+ 24314 1
spec 24301 24315 3844
* 1370 1
= 24317 5
imp 24318 89
all 24319
imp 24320 89
s 22485
* 22106 24322
* 112 24322
+ 24324 5
* 7001 24325
s 24326
= 1 24307
* 22384 1
s 24329
* 127 24330
+ 24331 1
* 22384 24332
s 24333
* 22386 24330
= 24334 24335
* 21126 1
s 24337
* 5 24338
+ 24339 1
* 21126 24340
s 24341
* 21126 5
s 24343
* 24344 24338
= 24342 24345
all 24346
spec 1085 7001 3844
spec 24347 112 24348
spec 24336 5 24349
refl 24327
law 24351
subst 24328 24327 24323 24350 24352
imp 11403 89
* 22386 24282
= 22412 24355
imp 24356 89
all 24357
imp 24358 89
* 21126 263
s 24360
= 24317 24361
imp 24362 89
all 24363
imp 24364 89
* 24361 5
= 24317 24366
imp 24367 89
all 24368
imp 24369 89
imp 24365 24370
= 22336 17
imp 24372 89
all 24373
imp 24374 89
= 22336 69
imp 24376 89
all 24377
imp 24378 89
imp 24375 24379
all 24380
* 193 273
s 24382
spec 945 24383 3844
spec 24381 22106 24384
spec 24371 24322 24385
= 24292 24361
imp 24387 89
all 24388
imp 24389 89
imp 2751 24390
spec 24391 1 3844
spec 209 127 7338
spec 947 127 7340
mp 3571 24394 3844
mp 11979 24393 24395
mp 24354 24396 3844
mp 3314 24392 24397
mp 22416 24386 24398
mp 24359 3844 24399
intro 24400
* 21126 112
s 24402
* 24361 24403
= 24292 24404
imp 24405 89
all 24406
imp 24407 89
subst 7388 1 127 3844 7390
* 449 277
s 24410
* 24411 1
= 24412 5
imp 24413 89
all 24414
imp 24415 89
* 24322 22106
= 1 24355
* 22386 1
* 1 22386
= 24419 24420
spec 66 22106 3844
spec 24421 24322 24422
refl 24323
law 24424
subst 24418 24323 24417 24423 24425
* 20137 1
= 24427 24282
imp 24428 89
all 24429
imp 24430 89
= 24412 24403
imp 24432 89
all 24433
imp 24434 89
* 24403 5
= 24412 24436
imp 24437 89
all 24438
imp 24439 89
imp 24435 24440
* 838 830
s 24442
* 24443 1
= 24444 17
imp 24445 89
all 24446
imp 24447 89
= 24444 69
imp 24449 89
all 24450
imp 24451 89
imp 24448 24452
all 24453
spec 945 20108 3844
spec 24454 24322 24455
spec 24441 22106 24456
* 20108 17
= 24458 24322
spec 24429 17 3844
mp 24459 24460 3844
intro 24461
mp 24431 24457 24462
subst 24416 24417 24323 24426 24463
subst 24408 127 1 24409 24464
mp 24359 3844 24465
intro 24466
mp 24354 24401 24467
intro 24468
dne 24469
subst 24321 24323 24327 24353 24470
intro 24471
gen 24472
mp 24313 24316 24473
intro 24474
mp 24303 3844 24475
intro 24476
gen 24477
mp 24212 3844 24478
intro 24479
dne 24480
mp 24291 3844 24481
intro 24482
gen 24483
mp 24215 24280 24484
intro 24485
dne 24486
mp 24208 3844 24487
intro 24488
gen 24489
mp 24139 24197 24490
intro 24491
dne 24492
intro 24493
intro 24494
gen 24495
mp 24154 24193 24496
mp 24142 24146 24497
intro 24498
intro 24499
gen 24500
gen 24501
mp 1115 24135 24502
intro 24503
s 148
* 17 24505
+ 24506 5
* 112 24507
s 24508
= 24509 1
* 17 17
* 5 24511
* 1 24512
+ 9703 13477
+ 24513 24514
+ 51 24515
s 688
* 24517 24505
= 1 24518
= 24518 1
+ 51 13477
+ 51 9703
* 24521 24522
+ 51 13479
+ 51 10740
* 24524 24525
= 24526 1
+ 24513 13477
+ 24522 24528
* 5 23239
+ 24530 13479
+ 24525 24531
= 24532 1
+ 9703 24528
+ 51 24534
+ 10740 24531
+ 51 24536
= 24537 231
+ 24530 1
+ 10740 24539
+ 10740 1
+ 24530 24541
= 24540 24542
+ 9923 8
+ 9923 1
+ 5 24545
= 24544 24546
all 24547
spec 34 9703 3844
spec 24548 24513 24549
spec 24543 13477 24550
refl 24535
law 24552
subst 24538 24534 24515 24551 24553
+ 24525 1
+ 51 24541
= 24555 24556
spec 15334 9703 15335
spec 24557 24528 24558
subst 24533 24535 24516 24554 24559
* 51 24522
* 13477 24522
+ 24561 24562
* 51 24525
* 13479 24525
+ 24564 24565
= 24566 1
+ 24522 24562
+ 24525 24565
= 24569 24555
= 24565 1
+ 13477 24513
+ 13479 1
+ 1 13479
= 24573 24574
spec 15 13477 3844
spec 24575 24513 24576
* 13477 9703
+ 23532 24578
* 13479 51
* 13479 10740
+ 24580 24581
= 24582 1
+ 13477 24578
+ 13479 24581
= 24585 24573
= 24581 1
* 1 24511
* 5 24588
* 5 23238
* 17 24590
= 24591 1
* 64 24511
spec 16979 24511 16980
* 59 24511
* 69 23238
* 1 23238
= 24596 24597
refl 24595
law 24599
subst 24598 59 64 17023 24600
= 1 24596
spec 84 24511 17028
subst 24602 24595 24589 24603 24600
subst 24592 24595 24593 24601 24604
subst 24592 24593 24513 24594 24605
* 17 9703
* 5 24607
* 112 10740
* 17 24609
= 24610 70
= 24609 1
* 9703 17
* 10740 1
* 5 934
= 24614 24615
spec 85 17 16792
spec 24616 17 24617
* 70 17
* 148 112
= 24620 13509
spec 13532 1 13533
refl 24619
law 24623
subst 24621 70 9703 24622 24624
= 1 24620
spec 23472 1 23473
spec 13501 17 24627
subst 24626 24619 24607 24628 24624
subst 24612 24619 24613 24625 24629
subst 24612 24613 24588 24618 24630
refl 24608
law 24632
subst 24611 24607 24588 24631 24633
spec 13543 9703 13544
subst 24587 24608 24589 24634 24635
subst 24587 24589 24513 24606 24636
refl 24584
law 24638
subst 24586 24578 24513 24637 24639
+ 1 24581
= 24582 24641
spec 53 13477 3844
refl 24579
law 24644
subst 24642 23532 13477 24643 24645
subst 24583 24584 24572 24640 24646
* 13479 231
+ 24580 13541
= 24648 24649
* 23258 8
* 23258 5
+ 24652 23466
= 24651 24653
all 24654
spec 74 13477 3844
spec 24655 51 24656
spec 24650 9703 24657
subst 24571 24579 24572 24647 24658
subst 24571 24572 24528 24577 24659
refl 24568
law 24661
subst 24570 24562 24528 24660 24662
+ 1 24565
= 24566 24664
= 24564 1
* 51 9703
+ 10710 24667
* 51 10740
+ 10710 24669
= 24670 1
+ 51 24667
+ 51 24669
= 24673 231
spec 56 9703 3844
refl 24672
law 24676
subst 24674 24667 9703 24675 24677
+ 1 24669
= 24670 24679
refl 24668
law 24681
subst 24680 10710 51 10793 24682
subst 24671 24672 24522 24678 24683
* 51 231
+ 10710 55
= 24685 24686
spec 16913 51 16914
spec 24687 9703 24688
subst 24666 24668 24522 24684 24689
refl 24563
law 24691
subst 24665 24561 24522 24690 24692
subst 24567 24568 24529 24663 24693
* 24524 1
+ 55 13541
= 24695 24696
spec 15691 13477 15692
spec 24697 24522 24698
subst 24527 24563 24529 24694 24699
subst 24527 24529 24516 24560 24700
* 24521 1076
* 24524 24505
= 24703 24695
= 24505 1
+ 9703 51
+ 1 10740
= 24541 24707
spec 15 9703 3844
spec 24708 51 24709
s 9703
+ 10740 51
= 1 24712
= 24712 1
+ 9703 0
s 24715
+ 10740 0
s 24717
= 24718 193
add0 9703
law 24720
refl 24716
law 24722
subst 24719 24715 9703 24721 24723
addS 9703 0
law 24725
subst 24714 24716 24711 24724 24726
refl 24706
law 24728
subst 24713 24706 24711 24727 24729
= 24505 193
refl 1076
law 24732
subst 24731 70 9703 24622 24733
subst 24705 24711 24706 24730 24734
subst 24705 24706 24522 24710 24735
refl 24702
law 24737
subst 24704 1076 24522 24736 24738
* 1 24505
= 24518 24740
= 24517 1
+ 13477 51
spec 24575 51 24576
s 13477
+ 13479 51
= 1 24746
= 24746 1
+ 13477 0
s 24749
+ 13479 0
s 24751
= 24752 193
add0 13477
law 24754
refl 24750
law 24756
subst 24753 24749 13477 24755 24757
addS 13477 0
law 24759
subst 24748 24750 24745 24758 24760
refl 24743
law 24762
subst 24747 24743 24745 24761 24763
= 24517 193
refl 1081
law 24766
subst 24765 69 13477 13534 24767
subst 24742 24745 24743 24764 24768
subst 24742 24743 24521 24744 24769
refl 1082
law 24771
subst 24741 1081 24521 24770 24772
subst 24520 24702 24523 24739 24773
subst 24520 24523 24516 24701 24774
subst 24519 1082 24516 24775 24772
+ 24515 51
+ 10740 13479
+ 24530 24778
+ 24779 51
= 24780 1
+ 51 24514
+ 24513 24782
+ 24530 231
+ 51 24539
= 24784 24785
* 17 23261
+ 24787 8
+ 24787 1
+ 5 24789
= 24788 24790
all 24791
spec 34 24513 3844
spec 24792 51 24793
spec 24786 24514 24794
+ 24514 51
+ 24513 24796
+ 24778 51
+ 24530 24798
= 24799 24539
= 24798 1
+ 9703 24521
+ 10740 231
= 24803 24556
spec 24548 51 24549
spec 24804 13477 24805
+ 9703 24743
+ 10740 24746
= 24808 24541
refl 24807
law 24810
subst 24809 24743 24521 24744 24811
+ 24778 1
+ 10740 24573
= 24813 24814
+ 9923 5
+ 24816 1
= 24817 24544
all 24818
spec 23 9703 3844
spec 24819 13477 24820
spec 24815 51 24821
subst 24801 24807 24802 24812 24822
subst 24801 24802 24782 24806 24823
refl 24797
law 24825
subst 24800 24796 24782 24824 24826
+ 24779 1
+ 24530 24813
= 24828 24829
+ 24787 5
+ 24831 1
= 24832 24788
all 24833
spec 23 24513 3844
spec 24834 24514 24835
spec 24830 51 24836
subst 24781 24797 24783 24827 24837
subst 24781 24783 24516 24795 24838
s 24515
= 1 24780
+ 24515 0
s 24842
+ 24779 0
s 24844
= 24845 193
add0 24515
law 24847
refl 24843
law 24849
subst 24846 24842 24515 24848 24850
addS 24515 0
law 24852
subst 24781 24843 24840 24851 24853
refl 24777
law 24855
subst 24841 24777 24840 24854 24856
= 24509 193
= 24508 1
* 1 13477
+ 24860 5
+ 1 24861
* 17 24862
* 5 13479
+ 24864 17
+ 5 24865
* 112 24866
= 24867 1
* 17 24861
+ 70 24869
* 112 24865
+ 148 24871
= 24872 1
+ 9703 24869
+ 10740 24871
= 24875 24541
= 24871 1
* 17 24860
+ 24878 69
* 112 24864
+ 24880 688
= 24881 1
+ 24513 69
+ 24530 688
= 24884 24539
refl 24883
law 24886
subst 24885 69 13477 13534 24887
+ 1 688
= 24881 24889
= 24880 1
* 17 13477
* 1 24892
* 5 23907
= 24894 59
= 23907 1
* 13477 17
spec 13543 17 13544
* 69 17
= 23913 13509
refl 24899
law 24901
subst 24900 69 13477 13534 24902
= 1 23913
* 688 1
* 112 70
= 24905 24906
spec 23472 5 23473
spec 24907 17 24908
subst 24904 24899 24892 24909 24902
subst 24896 24899 24897 24903 24910
subst 24896 24897 24512 24898 24911
refl 24893
law 24913
subst 24895 24892 24512 24912 24914
* 9703 13477
spec 24616 13477 24617
* 70 13477
* 148 13479
= 24919 23237
refl 24918
law 24921
subst 24920 70 9703 24622 24922
= 1 24919
spec 13501 13477 24627
subst 24924 24918 24878 24925 24922
subst 24891 24918 24916 24923 24926
subst 24891 24916 24893 24917 24927
subst 24891 24893 24513 24915 24928
refl 24879
law 24930
subst 24890 24878 24513 24929 24931
subst 24882 24883 24528 24888 24932
+ 24864 1
* 112 24934
+ 24880 934
= 24935 24936
spec 23439 24860 23440
spec 24937 5 24938
subst 24877 24879 24528 24933 24939
refl 24874
law 24941
subst 24876 24869 24528 24940 24942
+ 1 24871
= 24872 24944
refl 24870
law 24946
subst 24945 70 9703 24622 24947
subst 24873 24874 24534 24943 24948
spec 23439 1 23440
spec 17437 24861 24950
subst 24868 24870 24534 24949 24951
subst 24868 24534 24515 24551 24952
= 24508 934
= 24507 1
+ 24861 1
+ 24865 5
= 24957 1
+ 24860 13
+ 24864 8
+ 5 24934
= 24960 24961
* 17 23258
+ 24963 8
+ 24963 1
+ 5 24965
= 24964 24966
all 24967
spec 34 24860 3844
spec 24968 1 24969
spec 24962 5 24970
+ 24860 8
+ 24864 18
= 24973 24934
refl 24972
law 24975
subst 24974 8 13 22840 24976
+ 24865 1
+ 24864 25
= 24978 24979
+ 24963 5
+ 24981 1
= 24982 24964
all 24983
spec 23 24860 3844
spec 24984 5 24985
spec 24980 1 24986
subst 24958 24972 24959 24977 24987
subst 24958 24959 24862 24971 24988
= 24507 13
= 24506 1
* 5 24522
* 17 24525
= 24993 1
+ 5 24860
spec 22021 24860 22022
* 5 9703
+ 13321 24997
* 17 10740
+ 22654 24999
= 25000 1
+ 5 24997
+ 17 24999
= 25003 25
= 24999 1
* 64 17
spec 16979 17 16980
* 59 17
* 69 112
= 25009 13509
refl 25008
law 25011
subst 25010 59 64 17023 25012
= 1 25009
spec 84 17 17028
subst 25014 25008 24997 25015 25012
subst 25005 25008 25006 25013 25016
subst 25005 25006 24860 25007 25017
refl 25002
law 25019
subst 25004 24997 24860 25018 25020
+ 1 24999
= 25000 25022
refl 24998
law 25024
subst 25023 13321 5 22672 25025
subst 25001 25002 24995 25021 25026
spec 22679 9703 22680
subst 24994 24998 24995 25027 25028
subst 24994 24995 24861 24996 25029
= 24506 70
refl 1077
law 25032
subst 25031 1076 24522 24736 25033
subst 24991 24992 24861 25030 25034
refl 1078
law 25036
subst 24990 1077 24861 25035 25037
subst 24955 24956 24862 24989 25038
refl 1079
law 25040
subst 24954 1078 24862 25039 25041
subst 24859 24863 24515 24953 25042
refl 1080
law 25044
subst 24858 1079 24515 25043 25045
subst 24510 24840 24777 24857 25046
subst 24510 24777 24516 24839 25047
subst 24510 24516 1082 24776 25048
gen 25049
gen 25050
gen 25051
mp 1086 24504 25052
intro 25053
* 6771 5
* 20108 1
s 25056
= 25055 25057
imp 25058 89
all 25059
imp 25060 89
imp 25061 89
all 25062
imp 25063 89
= 58 263
imp 25065 89
all 25066
spec 20858 193 3844
spec 235 1 3844
mp 235 25068 25069
imp 1289 186
imp 20744 25071
spec 24179 17 24180
spec 25072 112 25073
+ 193 5
= 25075 17
spec 1095 5 3844
+ 6 17
= 25078 1
+ 51 13
+ 168 5
= 1 25081
= 25081 1
+ 51 17
+ 25084 5
= 25085 1
+ 51 18
= 25087 231
refl 15332
law 25089
subst 25088 8 13 22840 25090
+ 25084 1
+ 51 25
= 25092 25093
spec 15334 5 15335
spec 25094 1 25095
subst 25086 15332 25080 25091 25096
= 25081 13
= 168 1
+ 5 51
spec 22021 51 22022
+ 17 51
= 1 25102
= 25102 1
s 13069
s 13071
= 25106 193
refl 25105
law 25108
subst 25107 13069 5 13316 25109
addS 5 0
law 25111
subst 25104 25105 6 25110 25112
refl 25100
law 25114
subst 25103 25100 6 25113 25115
subst 25099 25100 15330 25101 25116
refl 7
law 25118
subst 25098 6 15330 25117 25119
subst 25083 15331 25080 25097 25120
subst 25082 7 25080 25121 25119
+ 231 5
spec 15334 1 15335
spec 15333 5 25124
= 25078 42
= 6 1
spec 15 1 3844
spec 14 51 25128
= 1 25100
= 25100 1
s 10802
= 25105 193
add0 1
law 25134
refl 25132
law 25136
subst 25133 10802 1 25135 25137
addS 1 0
law 25139
subst 25131 25132 193 25138 25140
refl 10820
law 25142
subst 25130 10820 193 25141 25143
subst 25127 10820 231 25129 25144
refl 25075
law 25146
subst 25126 193 231 25145 25147
subst 25079 25123 25080 25125 25148
subst 25079 25080 7 25122 25149
subst 25079 7 17 3844 25150
mp 25076 25077 25151
intro 25152
mp 1097 25074 25153
mp 2153 25154 3844
mp 12828 25070 25155
* 7186 5
s 24427
= 25157 25158
imp 25159 89
all 25160
imp 25161 89
imp 25162 89
all 25163
imp 25164 89
* 6771 1
* 6770 6770
* 6770 25167
s 25168
= 25166 25169
imp 25170 89
all 25171
= 231 6770
imp 25173 89
all 25174
imp 25175 89
spec 1026 1054 3844
spec 14326 263 14327
mp 14316 25178 14329
mp 20897 25179 3844
mp 25176 25177 25180
* 372 277
s 25182
* 25183 5
s 24412
= 25184 25185
imp 25186 89
all 25187
imp 25188 89
imp 25189 89
all 25190
imp 25191 89
* 410 17
* 410 7185
* 25193 25194
+ 25195 5
* 7186 25196
= 25197 25158
imp 25198 89
all 25199
imp 25200 89
* 256 6770
* 18359 25202
+ 25203 1
spec 25190 25204 3844
* 6771 25204
* 20108 25203
s 25207
= 25206 25208
spec 25199 25203 3844
= 25197 1
* 6771 25203
+ 25212 25166
* 7186 25195
+ 25214 25157
= 25215 1
+ 25212 25169
* 7185 7185
* 7185 25218
s 25219
+ 25214 25220
= 25221 1
* 1171 25203
s 25223
+ 25212 25224
* 6815 25195
s 25226
+ 25214 25227
= 25228 1
+ 6771 1171
* 25230 25203
s 25231
+ 7186 6815
* 25233 25195
s 25234
* 1 25195
s 25236
= 25235 25237
= 1 20137
= 20137 1
+ 256 168
* 25241 273
s 25242
+ 410 256
* 25244 288
s 25245
= 25246 1
+ 6770 1171
s 25248
= 1 25233
+ 7186 1
+ 7185 1
s 25252
= 25251 25253
spec 11 6770 3844
spec 25254 1171 25255
refl 25230
law 25257
subst 25250 25230 25249 25256 25258
= 25246 193
* 25244 1
+ 1225 983
= 25261 25262
+ 372 5
* 25264 1
+ 14455 59
= 25265 25266
all 25267
spec 80 256 3844
spec 25268 168 25269
spec 25263 273 25270
refl 25243
law 25272
subst 25260 25242 25248 25271 25273
subst 25247 25249 25230 25259 25274
s 14146
= 20137 25276
s 1873
= 1 25244
addS 256 17
law 25280
refl 25241
law 25282
subst 25279 25241 25278 25281 25283
= 372 193
+ 410 112
= 1 25286
refl 1873
law 25288
subst 25287 1873 127 3844 25289
refl 410
law 25291
subst 25285 127 1873 25290 25292
subst 22808 25278 25241 25284 25293
refl 20108
law 25295
subst 25277 410 25241 25294 25296
subst 25240 25243 25230 25275 25297
subst 25239 20108 25230 25298 25296
refl 25232
law 25300
subst 25238 25230 20108 25299 25301
+ 25212 25223
s 25303
+ 25214 25226
s 25305
= 25306 193
= 1 25234
* 25233 1
* 7186 1
* 6815 1
+ 25310 25311
= 25309 25312
+ 25183 5
* 25314 1
* 25183 1
+ 25316 59
= 25315 25317
all 25318
spec 80 6771 3844
spec 25319 1171 25320
spec 25313 25203 25321
refl 25231
law 25323
subst 25308 25231 25303 25322 25324
refl 25304
law 25326
subst 25307 25303 25231 25325 25327
addS 25212 25223
law 25329
subst 25229 25304 25232 25328 25330
subst 25229 25232 25208 25302 25331
+ 25214 193
= 25221 25333
= 1 25226
= 25226 1
* 168 18359
* 273 25202
* 25337 25338
* 288 25194
* 1 25340
= 25341 25219
* 256 25193
= 1 25343
= 25343 1
* 256 349
* 410 19804
= 25347 1225
refl 25346
law 25349
subst 25348 349 273 3844 25350
+ 24864 10740
+ 13477 25352
+ 5 25353
= 1 25347
= 25347 1
+ 5 13477
* 23380 25357
* 22787 23241
= 25359 1
+ 25357 25352
+ 23241 1
+ 17 24573
= 25362 25363
spec 22560 13477 22561
spec 25364 25352 25365
* 51 25357
* 112 25357
+ 25367 25368
* 51 23241
* 127 23241
+ 25370 25371
= 25372 1
+ 25357 25368
+ 23241 25371
= 25375 25362
= 25371 1
+ 10740 24864
+ 1 9923
= 24545 25379
spec 15 10740 3844
spec 25380 24864 25381
* 112 13477
+ 148 25383
* 127 13479
+ 146 25385
= 25386 1
+ 10740 25383
+ 9923 25385
= 25389 24545
= 25385 1
* 5 688
* 17 9489
= 25393 70
refl 25392
law 25395
subst 25394 688 13479 23614 25396
* 10740 17
* 9923 1
* 17 16758
= 25399 25400
spec 13502 112 13503
spec 25401 17 25402
* 148 17
* 146 112
= 25405 13509
refl 25404
law 25407
subst 25406 148 10740 23946 25408
= 1 25405
* 146 1
* 127 70
= 25411 25412
spec 16743 5 16744
spec 25413 17 25414
subst 25410 25404 25383 25415 25408
subst 25391 25404 25398 25409 25416
subst 25391 25398 25392 25403 25417
subst 25391 25392 24864 25397 25418
refl 25388
law 25420
subst 25390 25383 24864 25419 25421
+ 1 25385
= 25386 25423
refl 25384
law 25425
subst 25424 148 10740 23946 25426
subst 25387 25388 25378 25422 25427
* 127 25
+ 146 16758
= 25429 25430
* 263 8
+ 13506 16795
= 25432 25433
all 25434
spec 74 112 3844
spec 25435 5 25436
spec 25431 13477 25437
subst 25377 25384 25378 25428 25438
subst 25377 25378 25352 25382 25439
refl 25374
law 25441
subst 25376 25368 25352 25440 25442
+ 1 25371
= 25372 25444
= 25370 1
* 51 13477
+ 237 25447
+ 6744 23991
= 25449 1
+ 5 25447
+ 17 23991
= 25452 25
spec 56 13477 3844
refl 25451
law 25455
subst 25453 25447 13477 25454 25456
+ 1 23991
= 25449 25458
refl 25448
law 25460
subst 25459 237 5 17078 25461
subst 25450 25451 25357 25457 25462
spec 24011 13477 24012
subst 25446 25448 25357 25463 25464
refl 25369
law 25466
subst 25445 25367 25357 25465 25467
subst 25373 25374 25361 25443 25468
spec 24106 25357 24107
subst 25360 25369 25361 25469 25470
subst 25360 25361 25354 25366 25471
* 23380 349
* 22787 19804
= 25474 24104
= 19804 1
* 25084 5
* 23380 17
= 25478 1
+ 237 69
+ 6744 688
= 25481 1
+ 5 69
+ 17 688
= 25484 25
refl 25483
law 25486
subst 25485 69 13477 13534 25487
= 25481 24889
refl 25480
law 25490
subst 25489 237 5 17078 25491
subst 25482 25483 25357 25488 25492
= 24085 24088
spec 15691 17 15692
spec 25494 5 25495
subst 25479 25480 25357 25493 25496
= 19804 9703
= 256 1
spec 20559 51 20560
= 1 23569
= 23569 1
= 23573 193
add0 17
law 25504
refl 25106
law 25506
subst 25503 13071 17 25505 25507
addS 17 0
law 25509
subst 25502 25106 168 25508 25510
refl 25102
law 25512
subst 25501 25102 168 25511 25513
subst 25499 25102 25084 25500 25514
refl 349
law 25516
subst 25498 168 25084 25515 25517
subst 25476 25477 25357 25497 25518
refl 25473
law 25520
subst 25475 349 25357 25519 25521
* 1 19804
= 25347 25523
subst 25524 256 23380 23586 25350
subst 25356 25473 25358 25522 25525
subst 25356 25358 25354 25472 25526
subst 25355 25346 25354 25527 25350
+ 5 10740
* 25084 25529
+ 17 9923
* 23380 25531
= 25532 1
+ 13477 24864
+ 25529 25534
+ 13479 24963
+ 25531 25536
= 25537 1
+ 10740 25534
+ 5 25539
+ 9923 25536
+ 17 25541
= 25542 25
= 25541 1
+ 13477 25378
+ 9923 24963
+ 13479 25546
= 25547 24573
refl 25545
law 25549
subst 25548 25378 25352 25382 25550
+ 9923 24573
+ 13479 24545
= 25552 25553
+ 2490 8
+ 2490 1
+ 5 25556
= 25555 25557
all 25558
spec 34 10740 3844
spec 25559 13477 25560
spec 25554 24864 25561
subst 25544 25545 25353 25551 25562
refl 25540
law 25564
subst 25543 25539 25353 25563 25565
+ 25531 1
+ 17 24545
= 25567 25568
spec 22560 10740 22561
spec 25569 25534 25570
subst 25538 25540 25354 25566 25571
* 51 25529
* 17 25529
+ 25573 25574
* 51 25531
* 112 25531
+ 25576 25577
= 25578 1
+ 25529 25574
+ 25531 25577
= 25581 25567
= 25577 1
+ 69 24999
* 112 9923
+ 688 25585
= 25586 1
+ 13477 24999
+ 13479 25585
= 25589 24573
= 25585 1
* 13477 112
spec 13543 112 13544
* 688 127
= 25594 16836
refl 25009
law 25596
subst 25595 69 13477 13534 25597
= 1 25594
spec 24907 112 24908
subst 25599 25009 24999 25600 25597
subst 25591 25009 25592 25598 25601
subst 25591 25592 24864 25593 25602
refl 25588
law 25604
subst 25590 24999 24864 25603 25605
+ 1 25585
= 25586 25607
refl 25584
law 25609
subst 25608 69 13477 13534 25610
subst 25587 25588 25534 25606 25611
* 112 25
+ 688 934
= 25613 25614
spec 23439 5 23440
spec 25615 10740 25616
subst 25583 25584 25534 25612 25617
refl 25580
law 25619
subst 25582 25574 25534 25618 25620
+ 1 25577
= 25578 25622
= 25576 1
+ 237 24669
* 51 9923
+ 6744 25626
= 25627 1
+ 5 24669
+ 17 25626
= 25630 25
spec 56 10740 3844
refl 25629
law 25633
subst 25631 24669 10740 25632 25634
+ 1 25626
= 25627 25636
refl 25625
law 25638
subst 25637 237 5 17078 25639
subst 25628 25629 25529 25635 25640
spec 24011 10740 24012
subst 25624 25625 25529 25641 25642
refl 25575
law 25644
subst 25623 25573 25529 25643 25645
subst 25579 25580 25535 25621 25646
spec 25494 25529 25495
subst 25533 25575 25535 25647 25648
subst 25533 25535 25354 25572 25649
* 25084 18359
* 23380 25193
= 25652 24085
= 25193 1
* 23380 5
* 22787 17
= 25656 1
+ 237 148
+ 6744 146
= 25659 1
+ 5 148
+ 17 146
= 25662 25
refl 25661
law 25664
subst 25663 148 10740 23946 25665
+ 1 146
= 25659 25667
refl 25658
law 25669
subst 25668 237 5 17078 25670
subst 25660 25661 25529 25666 25671
spec 24106 5 24107
subst 25657 25658 25529 25672 25673
= 25193 9703
refl 18359
law 25676
subst 25675 256 23380 23586 25677
subst 25654 25655 25529 25674 25678
refl 25651
law 25680
subst 25653 18359 25529 25679 25681
* 1 25193
= 25343 25683
refl 25337
law 25685
subst 25684 168 25084 25515 25686
subst 25345 25651 25530 25682 25687
subst 25345 25530 25354 25650 25688
subst 25345 25354 25346 25528 25689
subst 25345 25346 6770 25351 25690
subst 25344 25337 6770 25691 25686
* 7185 1
= 25693 25219
= 1 25340
= 25340 1
* 273 256
* 25697 6770
* 288 410
* 25699 7185
* 1 7185
= 25700 25701
spec 14160 256 14161
refl 25698
law 25704
subst 25702 25697 6770 25703 25705
= 1 25700
* 25699 1
* 288 1225
= 25708 25709
spec 14190 256 14191
spec 25710 6770 25711
subst 25707 25698 25338 25712 25705
subst 25696 25698 25167 25706 25713
refl 25338
law 25715
subst 25695 25338 25167 25714 25716
refl 25168
law 25718
subst 25694 25167 25338 25717 25719
subst 25342 6770 25337 25692 25720
* 25193 1
* 6815 25722
* 25343 13459
= 25723 25724
* 20092 59
* 1222 17291
= 25726 25727
all 25728
* 15605 59
* 1794 70
= 25730 25731
all 25732
all 25733
spec 1033 168 3844
spec 25734 273 25735
spec 25729 18359 25736
spec 25725 25202 25737
subst 25336 25339 25168 25721 25738
refl 25223
law 25740
subst 25335 25223 25168 25739 25741
refl 25217
law 25743
subst 25334 25168 25223 25742 25744
subst 25222 25225 25208 25332 25745
+ 25214 1
= 25215 25747
refl 25213
law 25749
subst 25748 25166 25169 3844 25750
subst 25216 25217 25208 25746 25751
+ 25195 1
* 7186 25753
+ 25214 25310
= 25754 25755
* 25183 8
+ 25184 25316
= 25757 25758
all 25759
spec 74 6771 3844
spec 25760 25203 25761
spec 25756 1 25762
subst 25211 25213 25208 25752 25763
mp 25209 25210 25764
intro 25765
mp 25201 25205 25766
intro 25767
mp 25192 3844 25768
intro 25769
gen 25770
mp 25172 25181 25771
intro 25772
dne 25773
mp 25165 3844 25774
intro 25775
gen 25776
mp 25067 25156 25777
intro 25778
dne 25779
mp 25064 3844 25780
intro 25781
gen 25782
mp 1052 3844 25783
intro 25784
dne 25785
intro 25786
intro 25787
intro 25788
intro 25789
gen 25790
gen 25791
gen 25792
gen 25793
mp 1075 25054 25794
intro 25795
* 9489 69
= 25797 1
* 112 83
* 112 69
* 127 25800
= 25801 1
* 112 16978
* 146 148
= 1 25804
spec 25413 70 25414
refl 1029
law 25807
subst 25805 1029 25803 25806 25808
= 25801 16758
= 25800 1
* 17 148
= 1 25812
= 25812 1
= 25812 70
refl 16978
law 25816
subst 25815 70 9703 24622 25817
subst 25814 24997 24860 25018 25818
subst 25813 16978 24860 25819 25817
* 17 64
= 25383 1
* 1 69
= 25392 59
refl 25823
law 25825
subst 25824 69 13477 13534 25826
* 9703 5
spec 24616 5 24617
* 70 5
= 25404 9703
refl 25830
law 25832
subst 25831 70 9703 24622 25833
= 1 25404
spec 13501 5 24627
subst 25835 25830 25821 25836 25833
subst 25822 25830 25828 25834 25837
subst 25822 25828 25823 25829 25838
subst 25822 25823 24860 25827 25839
= 25800 934
refl 83
law 25842
subst 25841 59 64 17023 25843
subst 25811 25821 24860 25840 25844
subst 25811 24860 16978 25820 25845
refl 25799
law 25847
subst 25810 83 16978 25846 25848
subst 25802 25803 1029 25809 25849
spec 23922 59 23923
subst 25798 25799 1029 25850 25851
gen 25852
gen 25853
gen 25854
gen 25855
mp 1034 25796 25856
intro 25857
spec 1017 1 3844
mp 925 25859 3844
* 17 24511
s 25861
= 1821 25862
imp 25863 89
all 25864
imp 25865 89
s 59
* 6 25867
= 25868 1021
spec 25864 25867 3844
s 64
* 193 25871
* 1 1
* 1 25873
s 25874
= 25872 25875
subst 10379 5 193 3844 10381
* 6 5
s 25878
* 10363 25879
= 25880 1
+ 25873 25874
+ 25873 25882
+ 25873 25883
+ 1 25884
+ 1 25885
+ 1 25886
+ 51 25887
+ 51 25888
* 193 193
* 193 25890
s 25891
* 6 6
* 6 25893
s 25894
= 1 25895
= 25895 1
+ 25888 51
+ 1019 1020
+ 1019 25899
+ 1019 25900
+ 5 25901
+ 5 25902
+ 5 25903
+ 51 25904
+ 25905 51
= 25906 1
+ 25887 51
+ 51 25908
+ 25904 51
+ 51 25910
= 25911 231
= 25910 1
+ 51 25886
+ 1 25914
spec 24041 25886 24043
+ 25886 51
+ 1 25917
+ 25903 51
+ 5 25919
= 25920 8
= 25919 1
+ 51 25885
+ 1 25923
spec 24041 25885 24043
+ 25885 51
+ 1 25926
+ 25902 51
+ 5 25928
= 25929 8
= 25928 1
+ 51 25884
+ 1 25932
spec 24041 25884 24043
+ 25884 51
+ 1 25935
+ 25901 51
+ 5 25937
= 25938 8
= 25937 1
+ 51 25883
+ 25873 25941
+ 1019 231
+ 1019 1
+ 51 25944
= 25943 25945
+ 24511 8
+ 24511 1
+ 5 25948
= 25947 25949
all 25950
spec 34 25873 3844
spec 25951 51 25952
spec 25946 25883 25953
+ 25883 51
+ 25873 25955
+ 25900 51
+ 1019 25957
= 25958 25944
= 25957 1
+ 51 25882
+ 25873 25961
spec 25946 25882 25953
+ 25882 51
+ 25873 25964
+ 25899 51
+ 1019 25966
= 25967 25944
= 25966 1
+ 51 25874
+ 25873 25970
spec 25946 25874 25953
+ 25874 51
+ 25873 25973
+ 1020 51
+ 1019 25975
= 25976 25944
+ 1020 1
+ 1 1020
= 25978 25979
spec 15 25874 3844
spec 25980 51 25981
refl 25974
law 25983
subst 25977 25973 25970 25982 25984
+ 25899 1
+ 1019 25978
= 25986 25987
+ 24511 5
+ 25989 1
= 25990 25947
all 25991
spec 23 25873 3844
spec 25992 25874 25993
spec 25988 51 25994
subst 25969 25974 25971 25985 25995
subst 25969 25971 25961 25972 25996
refl 25965
law 25998
subst 25968 25964 25961 25997 25999
+ 25900 1
+ 1019 25986
= 26001 26002
spec 25992 25882 25993
spec 26003 51 26004
subst 25960 25965 25962 26000 26005
subst 25960 25962 25941 25963 26006
refl 25956
law 26008
subst 25959 25955 25941 26007 26009
+ 25901 1
+ 1019 26001
= 26011 26012
spec 25992 25883 25993
spec 26013 51 26014
subst 25940 25956 25942 26010 26015
subst 25940 25942 25932 25954 26016
refl 25936
law 26018
subst 25939 25935 25932 26017 26019
+ 25902 1
+ 5 26011
= 26021 26022
spec 22 25884 22601
spec 26023 51 26024
subst 25931 25936 25933 26020 26025
subst 25931 25933 25923 25934 26026
refl 25927
law 26028
subst 25930 25926 25923 26027 26029
+ 25903 1
+ 5 26021
= 26031 26032
spec 22 25885 22601
spec 26033 51 26034
subst 25922 25927 25924 26030 26035
subst 25922 25924 25914 25925 26036
refl 25918
law 26038
subst 25921 25917 25914 26037 26039
+ 25904 1
+ 5 26031
= 26041 26042
spec 22 25886 22601
spec 26043 51 26044
subst 25913 25918 25915 26040 26045
subst 25913 25915 25888 25916 26046
refl 25909
law 26048
subst 25912 25908 25888 26047 26049
+ 25905 1
+ 51 26041
= 26051 26052
spec 15334 25887 15335
spec 26053 51 26054
subst 25907 25909 25889 26050 26055
s 25888
= 1 25906
+ 25888 0
s 26059
+ 25905 0
s 26061
= 26062 193
add0 25888
law 26064
refl 26060
law 26066
subst 26063 26059 25888 26065 26067
addS 25888 0
law 26069
subst 25907 26060 26057 26068 26070
refl 25898
law 26072
subst 26058 25898 26057 26071 26073
= 25895 193
= 25894 1
+ 1 25873
+ 1 26077
+ 51 26078
* 231 26079
+ 5 1019
+ 5 26081
+ 51 26082
* 15330 26083
= 26084 1
+ 1 25883
+ 26079 26086
+ 5 25900
+ 26083 26088
= 26089 1
+ 26078 26086
+ 51 26091
+ 26082 26088
+ 51 26093
= 26094 231
= 26093 1
+ 26077 26086
+ 1 26097
+ 26081 26088
+ 5 26099
= 26100 8
= 26099 1
+ 25873 26086
+ 1 26103
+ 1019 26088
+ 5 26105
= 26106 8
+ 1019 8
+ 5 25944
= 26108 26109
spec 25951 1 25952
spec 26110 25883 26111
refl 26104
law 26113
subst 26107 26103 25885 26112 26114
+ 26081 1
= 26116 26109
spec 22 25873 22601
spec 26117 26086 26118
subst 26102 26104 25886 26115 26119
refl 26098
law 26121
subst 26101 26097 25886 26120 26122
+ 26082 1
+ 5 26116
= 26124 26125
spec 22 26077 22601
spec 26126 26086 26127
subst 26096 26098 25887 26123 26128
refl 26092
law 26130
subst 26095 26091 25887 26129 26131
+ 26083 1
+ 51 26124
= 26133 26134
spec 15334 26078 15335
spec 26135 26086 26136
subst 26090 26092 25888 26132 26137
* 51 26079
* 1 26079
+ 26139 26140
* 51 26083
* 5 26083
+ 26142 26143
= 26144 1
+ 26079 26140
+ 26083 26143
= 26147 26133
= 26143 1
* 1 26078
+ 52 26150
* 5 26082
+ 13321 26152
= 26153 1
+ 1 26150
+ 5 26152
= 26156 8
= 26152 1
* 1 26077
+ 25873 26159
* 5 26081
+ 1019 26161
= 26162 25944
* 5 8
+ 1019 59
= 26164 26165
spec 73 1 22700
spec 26166 25873 26167
refl 26160
law 26169
subst 26163 26159 25882 26168 26170
spec 26166 26077 26167
subst 26158 26160 25883 26171 26172
refl 26155
law 26174
subst 26157 26150 25883 26173 26175
+ 1 26152
= 26153 26177
refl 26151
law 26179
subst 26178 52 1 13324 26180
subst 26154 26155 26086 26176 26181
spec 22714 26078 22715
subst 26149 26151 26086 26182 26183
refl 26146
law 26185
subst 26148 26140 26086 26184 26186
+ 1 26143
= 26144 26188
= 26142 1
* 51 26078
+ 10710 26191
* 51 26082
+ 10710 26193
= 26194 1
+ 51 26191
+ 51 26193
= 26197 231
= 26193 1
* 51 26077
+ 55 26200
* 51 26081
+ 237 26202
= 26203 1
+ 1 26200
+ 5 26202
= 26206 8
= 26202 1
* 51 25873
+ 55 26209
* 51 1019
+ 237 26211
= 26212 1
+ 1 26209
+ 5 26211
= 26215 8
spec 56 25873 3844
refl 26214
law 26218
subst 26216 26209 25873 26217 26219
+ 1 26211
= 26212 26221
refl 26210
law 26223
subst 26222 55 1 17456 26224
subst 26213 26214 26077 26220 26225
spec 16913 1 16914
spec 16912 25873 26227
subst 26208 26210 26077 26226 26228
refl 26205
law 26230
subst 26207 26200 26077 26229 26231
+ 1 26202
= 26203 26233
refl 26201
law 26235
subst 26234 55 1 17456 26236
subst 26204 26205 26078 26232 26237
spec 16912 26077 26227
subst 26199 26201 26078 26238 26239
refl 26196
law 26241
subst 26198 26191 26078 26240 26242
+ 1 26193
= 26194 26244
refl 26192
law 26246
subst 26245 10710 51 10793 26247
subst 26195 26196 26079 26243 26248
spec 24687 26078 24688
subst 26190 26192 26079 26249 26250
refl 26141
law 26252
subst 26189 26139 26079 26251 26253
subst 26145 26146 26087 26187 26254
spec 15691 1 15692
spec 15690 26079 26256
subst 26085 26141 26087 26255 26257
subst 26085 26087 25888 26138 26258
* 231 25890
* 15330 25893
= 26261 15688
= 25893 1
* 231 231
* 15330 15330
= 26265 1
+ 231 26077
spec 15333 26077 25124
* 1 231
+ 24685 26269
* 51 15330
* 5 15330
+ 26271 26272
= 26273 1
+ 231 26269
+ 15330 26272
= 26276 15331
= 26272 1
+ 52 25873
+ 13321 1019
+ 1 1019
= 26280 26281
refl 26279
law 26283
subst 26282 52 1 13324 26284
spec 22714 1 22715
subst 26278 26279 26077 26285 26286
refl 26275
law 26288
subst 26277 26269 26077 26287 26289
+ 1 26272
= 26273 26291
= 26271 1
+ 10710 237
= 26294 1
+ 51 55
+ 51 237
= 26297 231
refl 26296
law 26299
subst 26298 55 1 17456 26300
+ 1 237
= 26294 26302
refl 24686
law 26304
subst 26303 10710 51 10793 26305
subst 26295 26296 231 26301 26306
spec 24687 1 24688
subst 26293 24686 231 26307 26308
refl 26270
law 26310
subst 26292 24685 231 26309 26311
subst 26274 26275 26267 26290 26312
spec 15690 231 26256
subst 26266 26270 26267 26313 26314
subst 26266 26267 26079 26268 26315
* 231 193
* 15330 6
= 26318 15688
refl 26317
law 26320
subst 26319 193 231 25145 26321
* 1 6
= 25893 26323
refl 25890
law 26325
subst 26324 193 231 25145 26326
subst 26263 26317 26264 26322 26327
subst 26263 26264 26079 26316 26328
refl 26260
law 26330
subst 26262 25890 26079 26329 26331
* 1 25893
= 25894 26333
refl 25891
law 26335
subst 26334 193 231 25145 26336
subst 26076 26260 26080 26332 26337
subst 26076 26080 25888 26259 26338
refl 25892
law 26340
subst 26075 25891 25888 26339 26341
subst 25897 26057 25898 26074 26342
subst 25897 25898 25889 26056 26343
subst 25896 25892 25889 26344 26341
+ 51 231
+ 51 26077
* 26346 26347
+ 51 15330
+ 51 26081
* 26349 26350
= 26351 1
+ 1 26086
+ 51 26353
+ 26347 26354
+ 5 26088
+ 51 26356
+ 26350 26357
= 26358 1
+ 26077 26354
+ 51 26360
+ 26081 26357
+ 51 26362
= 26363 231
= 26362 1
+ 25873 26354
+ 1 26366
+ 1019 26357
+ 5 26368
= 26369 8
= 26368 1
+ 25873 26353
+ 51 26372
+ 1019 26356
+ 51 26374
= 26375 231
= 26374 1
spec 26110 26086 26111
subst 26377 26104 25886 26115 26378
refl 26373
law 26380
subst 26376 26372 25886 26379 26381
spec 25946 26353 25953
subst 26371 26373 25914 26382 26383
refl 26367
law 26385
subst 26370 26366 25914 26384 26386
spec 26117 26354 26118
subst 26365 26367 25915 26387 26388
subst 26365 25915 25888 25916 26389
refl 26361
law 26391
subst 26364 26360 25888 26390 26392
+ 26350 1
+ 51 26116
= 26394 26395
spec 15334 26077 15335
spec 26396 26354 26397
subst 26359 26361 25889 26393 26398
* 51 26347
* 231 26347
+ 26400 26401
* 51 26350
* 15330 26350
+ 26403 26404
= 26405 1
+ 26347 26401
+ 26350 26404
= 26408 26394
= 26404 1
+ 1 25882
+ 26347 26411
+ 5 25899
+ 26350 26413
= 26414 1
+ 26077 26411
+ 51 26416
+ 26081 26413
+ 51 26418
= 26419 231
= 26418 1
+ 25873 26411
+ 1 26422
+ 1019 26413
+ 5 26424
= 26425 8
spec 26110 25882 26111
refl 26423
law 26428
subst 26426 26422 26086 26427 26429
spec 26117 26411 26118
subst 26421 26423 26353 26430 26431
refl 26417
law 26433
subst 26420 26416 26353 26432 26434
spec 26396 26411 26397
subst 26415 26417 26354 26435 26436
* 1 26347
+ 26400 26438
* 5 26350
+ 26403 26440
= 26441 1
+ 26347 26438
+ 26350 26440
= 26444 26394
= 26440 1
+ 52 26159
+ 13321 26161
= 26448 1
+ 1 26159
+ 5 26161
= 26451 8
refl 26450
law 26453
subst 26452 26159 25882 26168 26454
+ 1 26161
= 26448 26456
refl 26447
law 26458
subst 26457 52 1 13324 26459
subst 26449 26450 26411 26455 26460
spec 22714 26077 22715
subst 26446 26447 26411 26461 26462
refl 26443
law 26464
subst 26445 26438 26411 26463 26465
+ 1 26440
= 26441 26467
= 26403 1
+ 10710 26200
+ 10710 26202
= 26471 1
+ 51 26200
+ 51 26202
= 26474 231
refl 26473
law 26476
subst 26475 26200 26077 26229 26477
= 26471 26233
refl 26470
law 26480
subst 26479 10710 51 10793 26481
subst 26472 26473 26347 26478 26482
spec 24687 26077 24688
subst 26469 26470 26347 26483 26484
refl 26439
law 26486
subst 26468 26400 26347 26485 26487
subst 26442 26443 26412 26466 26488
spec 15690 26347 26256
subst 26410 26439 26412 26489 26490
subst 26410 26412 26354 26437 26491
refl 26407
law 26493
subst 26409 26401 26354 26492 26494
+ 1 26404
= 26405 26496
refl 26402
law 26498
subst 26497 26400 26347 26485 26499
subst 26406 26407 26355 26495 26500
* 26349 1
+ 55 15688
= 26502 26503
spec 15691 231 15692
spec 26504 26347 26505
subst 26352 26402 26355 26501 26506
subst 26352 26355 25889 26399 26507
* 193 1
s 26509
* 26346 26510
* 26349 25879
= 26512 26502
= 25879 1
+ 26077 51
+ 26081 51
= 26516 1
+ 51 25873
+ 1 26518
spec 24041 25873 24043
+ 25873 51
+ 1 26521
+ 1019 51
+ 5 26523
= 26524 8
= 25944 26281
spec 15 25873 3844
spec 26526 51 26527
refl 26522
law 26529
subst 26525 26521 26518 26528 26530
spec 26117 51 26118
subst 26517 26522 26519 26531 26532
subst 26517 26519 26347 26520 26533
s 26077
= 1 26516
+ 26077 0
s 26537
+ 26081 0
s 26539
= 26540 193
add0 26077
law 26542
refl 26538
law 26544
subst 26541 26537 26077 26543 26545
addS 26077 0
law 26547
subst 26517 26538 26535 26546 26548
refl 26515
law 26550
subst 26536 26515 26535 26549 26551
= 25879 193
= 25878 1
* 231 1
* 15330 5
= 26556 1
+ 55 25873
+ 237 1019
= 26559 26281
refl 26558
law 26561
subst 26560 55 1 17456 26562
spec 15690 1 26256
subst 26557 26558 26077 26563 26564
= 25878 64
refl 26509
law 26567
subst 26566 193 231 25145 26568
subst 26554 26555 26077 26565 26569
refl 26510
law 26571
subst 26553 26509 26077 26570 26572
subst 26514 26535 26515 26552 26573
subst 26514 26515 26347 26534 26574
refl 26511
law 26576
subst 26513 26510 26347 26575 26577
* 1 25879
= 25880 26579
s 193
= 10363 1
+ 231 51
+ 15330 51
= 26584 1
+ 51 10820
+ 51 25100
= 26587 231
refl 26586
law 26589
subst 26588 10820 231 25129 26590
spec 15333 51 25124
subst 26585 26586 26346 26591 26592
s 231
= 1 26584
+ 231 0
s 26596
+ 15330 0
s 26598
= 26599 193
add0 231
law 26601
refl 26597
law 26603
subst 26600 26596 231 26602 26604
addS 231 0
law 26606
subst 26585 26597 26594 26605 26607
refl 26583
law 26609
subst 26595 26583 26594 26608 26610
= 10363 193
refl 26581
law 26613
subst 26612 193 231 25145 26614
subst 26582 26594 26583 26611 26615
subst 26582 26583 26346 26593 26616
* 26581 26510
refl 26618
law 26619
subst 26580 26581 26346 26617 26620
subst 25881 26511 26348 26578 26621
subst 25881 26348 25889 26508 26622
subst 25881 25889 25892 26345 26623
subst 25876 193 5 25877 26624
mp 25869 25870 26625
intro 26626
mp 25866 3844 26627
intro 26628
gen 26629
mp 196 25860 26630
intro 26631
dne 26632
intro 26633
gen 26634
mp 1027 25858 26635
intro 26636
spec 13379 1 13380
mp 925 26638 3844
mp 11030 26639 11070
intro 26640
mp 192 11082 26641
intro 26642
gen 26643
mp 1018 26637 26644
intro 26645
imp 1005 89
all 26647
= 21333 17
imp 26649 89
all 26650
imp 26651 89
imp 26652 89
imp 1270 26653
imp 26654 89
imp 26655 89
all 26656
imp 26657 89
* 193 5
spec 995 26659 3844
spec 26658 17 26660
imp 1278 89
all 26662
imp 26663 89
spec 26662 1 3844
imp 21340 1278
* 1055 1
+ 26667 5
= 26668 273
imp 26669 89
all 26670
imp 26671 89
imp 26672 89
imp 6383 26673
imp 26674 89
imp 26675 6392
all 26676
= 998 288
imp 26678 89
all 26679
imp 26680 89
imp 26681 89
imp 339 26682
imp 26683 89
= 288 341
imp 26685 89
all 26686
imp 26687 89
imp 26688 89
imp 339 26689
imp 26690 89
imp 26684 26691
all 26692
all 26693
spec 1009 112 3844
spec 26694 17 26695
spec 26677 5 26696
spec 26666 1 26697
mp 1005 26698 3844
mp 348 26665 26699
intro 26700
mp 26664 3844 26701
intro 26702
gen 26703
mp 26648 26661 26704
intro 26705
dne 26706
gen 26707
gen 26708
gen 26709
mp 1016 26646 26710
intro 26711
mp 1004 3844 21463
intro 26713
dne 26714
mp 339 3844 26715
mp 1002 3844 3844
intro 26717
intro 26718
mp 1004 3844 26719
intro 26720
dne 26721
spec 267 1 3844
= 1 21476
subst 26724 998 127 3844 21484
subst 18322 998 341 21485 26725
mp 342 26723 26726
intro 26727
mp 269 3844 26728
intro 26729
gen 26730
mp 1001 26722 26731
intro 26732
dne 26733
mp 345 26716 26734
intro 26735
intro 26736
gen 26737
gen 26738
gen 26739
gen 26740
mp 1010 26712 26741
intro 26742
= 984 168
imp 26744 89
all 26745
imp 26746 89
imp 26747 89
imp 982 26748
imp 26749 89
imp 26750 89
all 26751
imp 26752 89
imp 994 26753
all 26754
= 7 168
imp 26756 89
all 26757
imp 26758 89
+ 1821 5
= 26760 0
imp 26761 89
all 26762
imp 26763 89
imp 26764 89
imp 26759 26765
imp 26766 89
imp 26767 89
all 26768
imp 26769 89
ind 994
+ 58 0
= 26772 0
imp 26773 89
all 26774
imp 26775 89
imp 26776 89
imp 235 26777
imp 26778 89
spec 26768 0 3844
mp 235 3844 25069
* 193 0
+ 26782 0
= 26783 0
spec 26774 0 3844
* 6 0
+ 26786 0
= 26787 1
mul0 193
law 26789
add0 26782
law 26791
subst 26788 26782 0 26790 26792
mp 26784 26785 26793
intro 26794
mp 26776 26781 26795
intro 26796
mp 26779 26780 26797
intro 26798
mp 26770 26771 26799
+ 1225 5
= 26801 256
imp 26802 89
all 26803
imp 26804 89
imp 26805 89
imp 12869 26806
imp 26807 89
imp 26808 89
all 26809
imp 26810 89
mp 988 3844 3844
intro 26812
intro 26813
mp 990 3844 26814
intro 26815
dne 26816
+ 14455 5
= 26818 410
imp 26819 89
all 26820
imp 26821 89
imp 26822 89
imp 3571 26823
imp 26824 89
imp 26825 89
all 26826
imp 26827 89
= 6 256
imp 26829 89
= 10085 410
imp 26831 89
all 26832
imp 26833 89
+ 1225 168
= 26835 256
imp 26836 89
all 26837
imp 26838 89
imp 26839 89
imp 26834 26840
imp 26841 89
spec 26826 6 3844
imp 25099 89
imp 26844 11918
imp 10129 26845
spec 210 6 3844
spec 26846 256 26847
mp 20761 26848 3844
mp 26830 26849 3844
mp 26834 3844 26850
+ 983 6
= 26852 168
spec 26837 1 3844
+ 1222 168
= 26855 1
s 984
s 21506
= 26858 193
refl 26857
law 26860
subst 26859 984 17 3844 26861
addS 983 5
law 26863
subst 26856 26857 168 26862 26864
mp 26853 26854 26865
intro 26866
mp 26839 26851 26867
intro 26868
mp 26842 26843 26869
intro 26870
mp 26828 3844 26871
intro 26872
+ 1225 0
= 26874 256
imp 26875 89
all 26876
imp 26877 89
imp 26878 89
imp 14320 26879
imp 26880 89
spec 26826 0 3844
spec 235 112 3844
mp 14320 3844 26883
* 256 193
+ 26885 0
= 26886 168
spec 26876 193 3844
+ 21909 0
= 26889 1
+ 983 256
= 21754 1
+ 64 1
+ 64 168
= 26893 26894
= 1 410
= 1 168
refl 6
law 26898
subst 26897 6 256 3844 26899
refl 256
law 26901
subst 26896 256 6 26900 26902
+ 58 6
refl 26904
law 26905
subst 26895 6 256 26903 26906
subst 26892 26852 168 26865 26907
mulS 256 1
law 26909
add0 26885
law 26911
subst 26890 26885 26891 26910 26912
subst 26890 26891 168 26908 26913
mp 26887 26888 26914
intro 26915
mp 26878 26884 26916
intro 26917
mp 26881 26882 26918
intro 26919
mp 26828 3844 26920
intro 26921
mp 26830 26873 26922
intro 26923
dne 26924
mp 26828 3844 26925
intro 26926
gen 26927
mp 987 26817 26928
intro 26929
dne 26930
intro 26931
mp 990 3844 21645
intro 26933
dne 26934
mp 982 26932 26935
mp 26811 3844 26936
intro 26937
gen 26938
mp 993 3844 26939
intro 26940
dne 26941
intro 26942
gen 26943
mp 26755 26800 26944
gen 26945
mp 996 26743 26946
intro 26947
imp 11923 964
imp 925 26949
all 26950
imp 26951 968
imp 26952 89
imp 26953 89
imp 925 26954
imp 26955 89
imp 26956 89
all 26957
imp 26958 89
imp 976 26959
all 26960
imp 11003 964
imp 925 26962
all 26963
imp 26964 200
imp 26965 89
imp 26966 89
imp 925 26967
imp 26968 89
imp 26969 89
all 26970
imp 26971 89
ind 976
= 59 168
imp 26974 89
all 26975
imp 26976 89
imp 11003 26977
imp 925 26978
all 26979
imp 102 89
imp 26980 26981
imp 26982 89
imp 26983 89
imp 235 26984
imp 26985 89
spec 26970 193 3844
= 231 0
imp 26988 89
all 26989
imp 26990 89
spec 181 0 3844
imp 108 925
imp 921 26993
all 26994
spec 125 51 3844
spec 26995 1 26996
spec 26994 0 26997
mp 925 26998 3844
mp 11003 26999 3844
mp 26991 26992 27000
intro 27001
dne 27002
intro 27003
intro 27004
gen 27005
mp 26980 3844 27006
mp 102 27007 21315
intro 27008
mp 26983 26781 27009
intro 27010
mp 26986 26987 27011
intro 27012
mp 26972 26973 27013
= 8 410
imp 27015 89
all 27016
imp 27017 89
imp 27018 964
imp 925 27019
all 27020
imp 1289 89
imp 27021 27022
imp 27023 89
imp 27024 89
imp 925 27025
imp 27026 89
imp 27027 89
all 27028
imp 27029 89
* 5 168
= 231 27031
imp 27032 89
all 27033
imp 27034 89
* 17 256
= 59 27036
imp 27037 89
all 27038
imp 27039 89
imp 11923 27040
imp 925 27041
all 27042
= 113 27031
imp 27044 89
all 27045
imp 27046 89
imp 27047 89
imp 27043 27048
imp 27049 89
imp 27050 89
imp 27035 27051
imp 27052 89
spec 27028 26323 3844
= 231 168
imp 27055 89
all 27056
imp 27057 89
spec 932 1 3844
spec 931 6 27059
mp 925 27060 3844
spec 235 5 3844
mp 27058 27061 27062
mp 27035 3844 27063
imp 26897 89
= 70 112
imp 27066 89
all 27067
imp 27068 89
= 70 148
imp 27070 89
all 27071
imp 27072 89
imp 27069 27073
spec 945 1 3844
spec 944 5 27075
spec 27074 168 27076
imp 1042 1090
imp 925 27078
spec 27079 1 3844
mp 925 27080 3844
spec 947 17 7340
spec 209 168 7338
mp 11923 27083 3844
mp 27065 27084 3844
mp 982 27082 27085
mp 960 27081 27086
mp 964 27077 27087
mp 27040 3844 27088
intro 27089
= 64 27031
spec 27038 5 3844
= 9703 27036
subst 7388 1 168 3844 7390
* 1 256
= 983 27095
spec 66 168 3844
spec 27096 5 27097
subst 27093 168 1 27094 27098
mp 27091 27092 27099
intro 27100
mp 27040 3844 27101
intro 27102
mp 27065 27090 27103
intro 27104
dne 27105
intro 27106
intro 27107
gen 27108
mp 27043 3844 27109
= 8 27031
imp 27111 89
all 27112
imp 27113 89
spec 20551 1 20552
spec 22149 26323 27115
mp 121 27116 3844
spec 955 1 3844
spec 954 6 27118
mp 27058 27119 27062
mp 27114 27117 27120
mp 27047 27110 27121
intro 27122
mp 27050 27064 27123
intro 27124
mp 27053 27054 27125
intro 27126
intro 27127
mp 121 3844 3844
intro 27129
intro 27130
mp 969 3844 27131
intro 27132
dne 27133
mp 121 27128 27134
intro 27135
mp 967 3844 3844
intro 27137
intro 27138
mp 969 3844 27139
intro 27140
dne 27141
mp 967 27136 27142
intro 27143
mp 970 3844 3844
intro 27145
intro 27146
mp 972 3844 27147
intro 27148
dne 27149
mp 970 27144 27150
intro 27151
mp 972 3844 20722
intro 27153
dne 27154
mp 925 27152 27155
intro 27156
mp 973 27157 3844
mp 27030 3844 27158
intro 27159
gen 27160
mp 975 3844 27161
intro 27162
dne 27163
intro 27164
gen 27165
mp 26961 27014 27166
gen 27167
mp 978 26948 27168
intro 27169
+ 22654 1
= 27171 69
imp 27172 89
all 27173
imp 27174 89
= 25 22654
imp 27176 89
all 27177
imp 27178 89
= 113 23425
imp 27180 89
all 27181
imp 27182 89
+ 23425 1
= 27184 5
imp 27185 89
all 27186
imp 27187 89
imp 27188 121
imp 27183 27189
spec 22150 13321 22151
spec 27190 59 27191
= 5 13321
spec 22002 13321 22003
= 1 22654
refl 13321
law 27196
subst 27195 13321 5 22672 27197
mp 27193 27194 27198
mp 27179 27192 27199
= 27184 148
imp 27201 89
all 27202
imp 27203 89
imp 925 27204
imp 12605 27205
= 147 23436
imp 27207 89
all 27208
imp 27209 89
imp 108 27210
imp 12661 27211
all 27212
+ 13482 1
= 27214 148
imp 27215 89
all 27216
imp 27217 89
imp 108 27218
imp 8210 27219
all 27220
all 27221
spec 157 5 3844
spec 27222 5 27223
spec 27213 51 27224
spec 27206 1 27225
mp 13041 27226 20755
mp 925 27227 3844
mp 27175 27200 27228
intro 27229
gen 27230
gen 27231
mp 956 27170 27232
intro 27233
+ 25102 1
= 27235 25100
imp 27236 89
all 27237
imp 27238 89
= 15762 18
imp 27240 89
all 27241
imp 27242 89
imp 27243 22147
all 27244
spec 166 5 3844
spec 27245 1 27246
spec 164 51 27247
= 169 25100
imp 27249 89
all 27250
imp 27251 89
= 27235 168
imp 27253 89
all 27254
imp 27255 89
+ 23569 1
= 27257 256
imp 27258 89
all 27259
imp 27260 89
= 27257 5
imp 27262 89
all 27263
imp 27264 89
imp 10129 27265
imp 27261 27266
+ 22809 1
= 27268 17
imp 27269 89
all 27270
imp 27271 89
= 27268 5
imp 27273 89
all 27274
imp 27275 89
imp 108 27276
imp 27272 27277
all 27278
spec 125 25100 3844
spec 27279 6 27280
spec 27267 10820 27281
= 25100 6
imp 25104 27265
spec 110 25100 3844
spec 27284 6 27285
subst 26897 6 15330 25117 26899
subst 25104 15330 6 27287 25101
mp 27283 27286 27288
mp 27256 27282 27289
= 7 25100
imp 27291 89
all 27292
imp 27293 89
= 448 168
imp 27295 89
all 27296
imp 27297 89
imp 186 10129
imp 27298 27299
spec 10857 193 10858
spec 27300 10820 27301
mp 173 27302 3844
= 193 10820
imp 25127 186
spec 110 193 3844
spec 27305 10820 27306
subst 25130 10820 231 25129 25143
subst 25127 231 10820 27308 25145
mp 27304 27307 27309
mp 27294 27303 27310
mp 27252 27290 27311
mp 27239 27248 27312
intro 27313
gen 27314
gen 27315
mp 949 27234 27316
intro 27317
= 16758 688
imp 27319 89
all 27320
imp 27321 89
* 112 64
= 27323 69
spec 27320 64 3844
* 127 13477
= 27326 1
* 934 5
* 23436 17
= 27329 9703
refl 27328
law 27331
subst 27330 934 17 3844 27332
= 1 27329
spec 16743 1 16744
spec 23471 5 27335
subst 27334 27328 27323 27336 27332
subst 27327 27328 69 27333 27337
mp 27324 27325 27338
intro 27339
mp 27322 3844 27340
intro 27341
gen 27342
mp 937 3844 27343
intro 27344
dne 27345
intro 27346
gen 27347
gen 27348
gen 27349
mp 946 27318 27350
intro 27351
+ 10710 1
= 27353 69
imp 27354 89
all 27355
imp 27356 89
= 231 10710
imp 27358 89
all 27359
imp 27360 89
= 27353 5
imp 27362 89
all 27363
imp 27364 89
imp 27365 925
imp 27361 27366
spec 26995 10710 26996
spec 27367 59 27368
= 51 10710
= 51 1
imp 27371 925
spec 110 51 3844
spec 27372 10710 27373
= 1 10710
refl 10710
law 27376
subst 27375 10710 51 10793 27377
mp 27370 27374 27378
mp 27361 27369 27379
= 27353 148
imp 27381 89
all 27382
imp 27383 89
imp 925 27384
imp 1152 27385
= 22203 23436
imp 27387 89
all 27388
imp 27389 89
imp 108 27390
imp 1038 27391
all 27392
spec 22218 5 22219
spec 27393 51 27394
spec 27386 1 27395
mp 921 27396 3844
mp 925 27397 3844
mp 27357 27380 27398
intro 27399
intro 27400
gen 27401
gen 27402
mp 933 27352 27403
intro 27404
= 51 360
imp 27406 89
all 27407
imp 27408 89
imp 27409 89
imp 358 27410
imp 27411 89
imp 10680 27412
imp 902 27413
all 27414
all 27415
imp 27416 10700
imp 27417 89
imp 27418 89
imp 10673 27419
imp 27420 89
imp 27421 89
all 27422
imp 27423 89
spec 915 51 3844
= 351 10744
imp 27426 89
all 27427
imp 27428 89
+ 10749 349
= 51 27430
imp 27431 89
all 27432
imp 27433 89
imp 27434 89
imp 27429 27435
imp 27436 89
imp 10739 27437
imp 902 27438
all 27439
all 27440
imp 27441 10762
imp 27442 89
imp 27443 89
imp 10724 27444
imp 27445 89
spec 27422 51 3844
mp 27441 3844 10870
mp 10724 27448 10838
intro 27449
mp 27443 10839 27450
intro 27451
mp 27446 27447 27452
intro 27453
mp 27424 27425 27454
intro 27455
mp 917 27405 27456
intro 27457
mp 792 3844 8193
spec 10857 1 10858
spec 24178 5 27460
mp 186 27461 3844
mp 204 27462 3844
mp 10843 10844 27463
intro 27464
dne 27465
intro 27466
mp 892 27459 27467
intro 27468
intro 27469
gen 27470
gen 27471
mp 898 27458 27472
intro 27473
imp 2153 777
imp 132 191
imp 27476 89
imp 27475 27477
imp 27478 89
imp 27479 89
all 27480
imp 27481 89
spec 27480 1 3844
intro 3844
mp 781 3844 27484
mp 117 3844 3844
intro 27486
dne 27487
intro 27488
mp 782 27485 27489
intro 27490
mp 785 27483 27491
intro 27492
mp 27482 3844 27493
intro 27494
gen 27495
mp 203 22000 27496
intro 27497
dne 27498
mp 788 3844 27499
intro 27500
= 10802 5
imp 204 27502
imp 108 791
imp 27504 89
imp 27503 27505
imp 27506 89
spec 786 0 3844
= 13069 1
spec 214 1 3844
spec 213 5 27510
mp 204 27511 3844
mp 108 27512 3844
subst 27509 1 5 27513 25135
intro 27514
mp 27503 3844 27515
mp 27504 27516 8193
intro 27517
mp 27507 27508 27518
intro 27519
mp 788 3844 27520
intro 27521
mp 200 27501 27522
intro 27523
dne 27524
gen 27525
gen 27526
mp 790 27474 27527
intro 27528
= 0 244
imp 27530 89
all 27531
imp 27532 89
imp 27533 89
imp 242 27534
imp 27535 89
= 0 265
imp 27537 89
all 27538
imp 27539 89
imp 27540 89
imp 262 27541
imp 27542 89
+ 112 263
s 27544
+ 27545 1
= 27546 288
imp 27547 89
all 27548
imp 27549 89
= 282 290
imp 27551 89
all 27552
imp 27553 89
= 289 311
imp 27554 27555
= 3669 277
imp 27557 89
all 27558
imp 27559 89
imp 27560 298
imp 27561 89
imp 27556 27562
imp 27563 89
= 4163 277
imp 27565 89
all 27566
imp 27567 89
imp 27568 309
= 312 621
imp 4193 485
imp 27571 89
imp 27572 89
imp 27570 27573
imp 27574 89
imp 27575 89
all 27576
imp 27577 89
imp 27578 89
all 27579
imp 27580 89
imp 27581 89
all 27582
imp 27583 89
imp 27584 89
all 27585
imp 27586 89
imp 27554 27587
imp 27588 89
imp 27569 27589
imp 27590 89
* 672 283
s 27592
= 7 27593
imp 27594 89
all 27595
imp 27596 89
* 1 27593
+ 27598 5
= 412 27599
imp 27600 89
all 27601
imp 27602 89
imp 27603 89
imp 27597 27604
imp 27605 89
imp 27606 692
imp 27607 89
imp 27608 89
imp 4853 27609
imp 27610 89
imp 27611 89
imp 4839 27612
imp 27613 89
imp 27614 89
imp 27591 27615
imp 27616 89
imp 27617 89
imp 27564 27618
imp 27619 89
imp 27620 89
all 27621
imp 27622 89
imp 27623 89
all 27624
imp 27625 89
imp 27626 89
all 27627
imp 27628 89
imp 27629 89
all 27630
imp 27631 89
imp 27632 89
all 27633
imp 27634 89
imp 27550 27635
imp 27550 89
imp 27637 191
imp 27638 89
imp 27636 27639
imp 27640 89
= 0 738
imp 27642 89
all 27643
imp 27644 89
imp 27645 89
imp 736 27646
imp 27647 89
imp 27648 89
imp 27641 27649
imp 27650 89
imp 27651 89
imp 27543 27652
imp 27653 89
imp 27654 89
all 27655
imp 27656 89
imp 27657 89
all 27658
imp 27659 89
imp 255 27660
all 27661
imp 27662 89
imp 27536 27663
imp 27664 89
imp 27665 89
imp 27536 27666
imp 27667 89
imp 27668 89
all 27669
imp 27670 89
spec 769 0 3844
* 51 0
s 27673
= 231 27674
imp 27675 89
all 27676
imp 27677 89
* 1 27674
+ 27679 0
= 0 27680
imp 27681 89
all 27682
imp 27683 89
imp 27684 89
imp 27678 27685
imp 27686 89
* 256 0
s 27688
= 169 27689
imp 27690 89
all 27691
imp 27692 89
* 1 27689
+ 27694 17
= 0 27695
imp 27696 89
all 27697
imp 27698 89
imp 27699 89
imp 27693 27700
imp 27701 89
* 730 0
s 27703
= 729 27704
imp 27705 89
all 27706
imp 27707 89
* 1 27704
+ 27709 18
= 0 27710
imp 27711 89
all 27712
imp 27713 89
imp 27714 89
imp 27708 27715
imp 27716 89
imp 27717 89
imp 3265 27718
imp 27719 89
imp 27720 89
imp 27702 27721
imp 27722 89
imp 27723 89
all 27724
imp 27725 89
imp 27726 89
all 27727
imp 27728 89
imp 255 27729
all 27730
imp 27731 89
imp 27687 27732
imp 27733 89
imp 27734 89
imp 27687 27735
imp 27736 89
spec 27669 0 3844
spec 235 27673 3844
mp 27678 3844 27739
* 0 27674
+ 27741 0
= 0 27742
spec 27682 0 3844
= 1 27742
= 27742 1
+ 0 0
= 27742 10802
= 27741 1
* 0 51
spec 49 51 3844
= 27741 48
= 27674 193
mul0 51
law 27754
refl 27674
law 27756
subst 27753 27673 0 27755 27757
refl 27741
law 27759
subst 27752 27674 51 27758 27760
subst 27749 27750 0 27751 27761
refl 27742
law 27763
subst 27748 27741 0 27762 27764
subst 27746 27747 0 12975 27765
subst 27745 27742 0 27766 27764
mp 27743 27744 27767
intro 27768
mp 27684 27740 27769
intro 27770
mp 27687 3844 27771
mp 27731 27772 24189
intro 27773
mp 27734 27772 27774
intro 27775
mp 27737 27738 27776
intro 27777
mp 27671 27672 27778
intro 27779
gen 27780
gen 27781
gen 27782
gen 27783
gen 27784
mp 776 27529 27785
intro 27786
imp 97 235
spec 175 0 3844
spec 27788 1 27789
mp 97 27790 11036
gen 27791
mp 236 27787 27792
intro 27793
imp 117 89
= 221 220
* 112 193
= 220 27797
imp 27798 11964
imp 2153 27799
= 27797 221
= 112 5
imp 27801 27802
imp 22147 27803
all 27804
spec 226 5 3844
spec 27805 17 27806
spec 27800 1 27807
imp 27022 1042
spec 206 17 3844
spec 27809 5 27810
mp 27795 27811 3844
mp 780 27808 27812
* 112 6
= 1 27814
refl 220
law 27816
subst 27815 220 221 3844 27817
mp 27796 27813 27818
subst 10379 5 17 27819 10381
mp 37 3844 27820
intro 27821
= 27797 220
imp 27823 11962
imp 132 27824
* 127 193
= 27826 221
= 127 5
imp 27827 27828
imp 20548 27829
all 27830
spec 226 17 3844
spec 27831 5 27832
spec 27825 1 27833
mp 117 27834 3844
mp 222 27835 3844
mp 37 3844 27836
intro 27837
mp 27795 27822 27838
intro 27839
dne 27840
intro 27841
gen 27842
gen 27843
gen 27844
mp 230 27794 27845
intro 27846
= 26323 0
= 127 128
= 1 13148
refl 13079
law 27851
subst 27850 13079 112 23576 27852
subst 27849 0 1 11070 27853
subst 13468 113 17 3844 27854
intro 27855
= 26893 0
= 17011 0
imp 27858 191
spec 218 64 3844
spec 27859 1 27860
+ 13477 5
= 27862 1
= 1 27031
mulS 1 5
law 27865
refl 26323
law 27867
subst 27864 26323 26893 27866 27868
subst 27863 26323 0 3844 27869
mp 27857 27861 27870
mp 191 27856 27871
intro 27872
+ 27814 26323
+ 27814 0
= 27874 27875
+ 1 27031
= 27877 10802
= 27031 0
imp 27878 27879
+ 1 27036
= 27881 13
= 27036 5
imp 27882 27883
all 27884
spec 46 26323 3844
spec 27885 0 27886
spec 27880 27814 27887
* 127 168
+ 27889 27031
= 27890 1
* 113 6
* 15761 168
= 27893 1
* 17 6
* 112 168
= 27896 1
+ 27889 0
= 1 27898
add0 27814
law 27900
refl 27875
law 27902
subst 27899 27875 27814 27901 27903
= 1 27889
refl 27814
law 27906
subst 27905 27814 27895 3844 27907
subst 27897 27814 27875 27904 27908
* 1 168
= 27893 27910
refl 27892
law 27912
subst 27911 113 17 3844 27913
subst 27894 27895 27875 27909 27914
+ 10740 112
+ 64 27916
+ 1 27917
= 1 27893
* 20558 15330
+ 5 127
* 27921 25084
= 27922 1
+ 1 64
+ 27924 27916
+ 25357 1
+ 5 17011
= 27926 27927
spec 22 64 22601
spec 27928 27916 27929
* 1 15330
* 112 15330
+ 27931 27932
* 5 25084
* 127 25084
+ 27934 27935
= 27936 1
+ 27924 27932
+ 25357 27935
= 27939 27926
= 27935 1
+ 112 10740
spec 23027 10740 23028
+ 23425 148
* 127 51
+ 27945 146
= 27946 1
+ 112 148
+ 127 146
= 27949 128
refl 27948
law 27951
subst 27950 148 10740 23946 27952
= 27946 25667
spec 53 112 3844
refl 27944
law 27956
subst 27954 23425 112 27955 27957
subst 27947 27948 27942 27953 27958
* 127 231
+ 27945 16758
= 27960 27961
spec 25435 51 25436
spec 27962 5 27963
subst 27941 27944 27942 27959 27964
subst 27941 27942 27916 27943 27965
refl 27938
law 27967
subst 27940 27932 27916 27966 27968
+ 1 27935
= 27936 27970
= 27934 1
+ 52 64
+ 13321 13477
+ 1 13477
= 27974 27975
refl 27973
law 27977
subst 27976 52 1 13324 27978
spec 22714 5 22715
subst 27972 27973 27924 27979 27980
refl 27933
law 27982
subst 27971 27931 27924 27981 27983
subst 27937 27938 27925 27969 27984
* 27921 1
+ 59 16758
= 27986 27987
spec 79 112 22725
spec 27988 15330 27989
subst 27923 27933 27925 27985 27990
subst 27923 27925 27918 27930 27991
* 20558 6
* 27921 168
= 27994 27986
refl 27993
law 27996
subst 27995 6 15330 25117 27997
spec 23027 1 23028
subst 27911 113 20558 27999 27913
subst 27894 27993 27920 27998 28000
subst 27894 27920 27918 27992 28001
subst 27919 27892 27918 28002 27913
+ 27916 27924
+ 9923 127
+ 28005 25357
= 28006 1
+ 64 112
+ 1 28008
+ 10740 28009
+ 13477 127
+ 5 28011
+ 9923 28012
= 28013 1
+ 10740 28008
+ 1 28015
+ 9923 28011
+ 5 28017
= 28018 8
+ 9923 17011
+ 13477 24545
= 28020 28021
spec 25559 64 25560
spec 28022 112 28023
refl 28016
law 28025
subst 28019 28015 27917 28024 28026
spec 25559 1 25560
spec 24547 28008 28028
subst 28014 28016 27918 28027 28029
+ 112 27924
+ 10740 28031
+ 127 25357
+ 9923 28033
= 28034 24545
= 28033 1
+ 112 64
+ 1 28037
+ 127 13477
+ 5 28039
= 28040 8
spec 23027 64 23028
refl 28038
law 28043
subst 28041 28037 28008 28042 28044
spec 23048 64 23049
subst 28036 28038 28009 28045 28046
refl 28032
law 28048
subst 28035 28031 28009 28047 28049
+ 28005 1
+ 9923 128
= 28051 28052
+ 2490 5
+ 28054 1
= 28055 25555
all 28056
spec 23 10740 3844
spec 28057 112 28058
spec 28053 27924 28059
subst 28007 28032 28010 28050 28060
subst 28007 28010 27918 28030 28061
+ 27916 26323
+ 28005 27031
= 28064 28051
= 27031 1
= 27031 59
subst 28067 6 15330 25117 27868
subst 28066 27931 27924 27981 28068
refl 28063
law 28070
subst 28065 26323 27924 28069 28071
= 27890 27877
= 27889 1
= 27889 16758
subst 28075 6 15330 25117 27907
subst 28074 27932 27916 27966 28076
refl 27874
law 28078
subst 28073 27814 27916 28077 28079
subst 27891 28063 28004 28072 28080
subst 27891 28004 27918 28062 28081
subst 27891 27918 27892 28003 28082
subst 27891 27892 27875 27915 28083
mp 27876 27888 28084
mp 27848 27873 28085
mp 11962 3844 28086
intro 28087
gen 28088
mp 116 3844 28089
intro 28090
dne 28091
intro 28092
intro 28093
gen 28094
gen 28095
gen 28096
mp 227 27847 28097
intro 28098
+ 5 193
= 28100 0
= 193 0
imp 28101 28102
imp 217 28103
all 28104
= 10802 0
imp 28106 791
ind 217
mp 28107 28108 8193
= 9 0
nz 8
law 28111
= 728 1
+ 17 6
= 1 28114
addS 5 1
law 28116
refl 28100
law 28118
subst 28115 28100 9 28117 28119
subst 28113 28100 0 3844 28120
mp 28110 28112 28121
intro 28122
dne 28123
intro 28124
intro 28125
gen 28126
mp 28105 28109 28127
gen 28128
mp 219 28099 28129
intro 28130
spec 10344 1 10345
mp 108 28132 3844
mp 187 28133 3844
mp 186 27461 28134
mp 204 28135 3844
mp 10843 10844 28136
intro 28137
dne 28138
intro 28139
intro 28140
gen 28141
gen 28142
mp 215 28131 28143
intro 28144
spec 2146 1 3844
= 12064 1
= 1 133
refl 135
law 28149
subst 28148 135 17 3844 28150
subst 11985 17 135 28151 11987
= 12064 128
+ 51 20558
+ 112 193
+ 127 6
= 1 28156
= 28156 1
+ 112 231
+ 127 15330
= 28160 1
+ 51 113
+ 51 15761
= 28163 231
refl 28162
law 28165
subst 28164 113 20558 27999 28166
+ 127 231
+ 51 128
= 28168 28169
spec 23039 51 23040
spec 28170 1 28171
subst 28161 28162 28154 28167 28172
= 28156 128
refl 28155
law 28175
subst 28174 193 231 25145 28176
subst 28158 28159 28154 28173 28177
subst 28157 28155 28154 28178 28176
+ 23380 1
+ 22787 5
= 28181 1
+ 22787 1
= 28183 28169
spec 15334 112 15335
spec 28184 1 28185
subst 28182 28162 28154 28167 28186
= 12064 13
refl 448
law 28189
subst 28188 256 23380 23586 28190
subst 28147 28180 28154 28187 28191
subst 28147 28154 28155 28179 28192
subst 28153 193 5 25877 28193
subst 28147 135 17 28152 28194
mp 2111 28146 28195
intro 28196
mp 2148 3844 28197
intro 28198
gen 28199
mp 196 11083 28200
intro 28201
dne 28202
mp 2114 3844 28203
intro 28204
= 112 113
= 1 13079
refl 13071
law 28208
subst 28207 13071 17 25505 28209
subst 28206 0 1 11070 28210
subst 11966 25 5 3844 28211
mp 37 3844 28212
intro 28213
dne 28214
mp 2114 3844 28215
intro 28216
mp 192 28205 28217
intro 28218
dne 28219
mp 2114 3844 28220
intro 28221
gen 28222
mp 107 3844 28223
intro 28224
dne 28225
intro 28226
intro 28227
gen 28228
gen 28229
mp 211 28145 28230
intro 28231
imp 1732 11864
all 28233
imp 206 28234
all 28235
imp 97 89
imp 28237 11003
all 28238
ind 206
mp 97 3844 11036
intro 28241
dne 28242
intro 28243
gen 28244
mp 28239 28240 28245
spec 175 1 3844
spec 174 17 28247
spec 27809 1 3844
= 411 6
imp 28250 89
all 28251
imp 28252 89
imp 1289 28253
spec 175 17 3844
spec 28254 1 28255
mp 121 28256 3844
subst 7269 193 5 25877 28257
mp 2114 3844 28258
intro 28259
mp 968 28249 28260
mp 960 28248 28261
subst 27018 193 5 25877 28262
mp 10891 3844 28263
intro 28264
gen 28265
mp 196 11083 28266
intro 28267
dne 28268
mp 11864 3844 28269
intro 28270
spec 97 6 3844
subst 11923 0 1 11070 28272
mp 11864 3844 28273
intro 28274
mp 192 28271 28275
intro 28276
dne 28277
intro 28278
gen 28279
intro 28280
gen 28281
mp 28236 28246 28282
mp 207 28232 28283
intro 28284
imp 28102 89
= 6 193
imp 28287 89
all 28288
imp 28289 89
imp 28286 28290
imp 198 28291
all 28292
imp 791 89
= 0 193
imp 28295 89
all 28296
imp 28297 89
imp 28294 28298
ind 198
mp 791 3844 8192
intro 28301
dne 28302
intro 28303
mp 28299 28300 28304
= 193 193
spec 28288 1 3844
refl 193
law 28308
mp 28306 28307 28309
intro 28310
intro 28311
intro 28312
gen 28313
mp 28293 28305 28314
mp 199 28285 28315
intro 28316
spec 110 1 3844
spec 109 5 28318
subst 10379 5 1 3844 10381
mp 7388 28319 28320
mp 204 27462 28321
mp 10843 10844 28322
intro 28323
intro 28324
gen 28325
gen 28326
mp 190 28317 28327
intro 28328
nz 1
law 28330
= 28100 13069
+ 1 6
= 28333 10802
= 6 0
imp 28334 28335
+ 1 168
= 28337 13
= 168 5
imp 28338 28339
all 28340
spec 46 193 3844
spec 28341 0 28342
spec 28336 5 28343
= 28114 1
= 1 13071
refl 13069
law 28347
subst 28346 13069 5 13316 28348
subst 25083 5 13069 28349 3844
+ 17 15330
= 28351 1
+ 17 231
= 28353 25093
spec 22882 51 22883
spec 28354 1 28355
subst 28352 15332 25080 25091 28356
= 28114 25
subst 28358 193 231 25145 28119
subst 28345 24040 25080 28357 28359
subst 28345 25080 7 25122 28360
subst 28345 7 13069 28350 28361
mp 28332 28344 28362
mp 28102 28331 28363
mp 89 3844 28364
intro 28365
gen 28366
mp 179 3844 28367
intro 28368
dne 28369
intro 28370
gen 28371
mp 182 28329 28372
intro 28373
spec 27296 1 3844
+ 256 5
= 28376 193
= 1 135
refl 25
law 28379
subst 28378 25 5 3844 28380
subst 10379 5 25 28381 10381
= 28376 1
+ 51 42
s 25
= 1 7152
= 7152 1
+ 42 51
+ 5 112
+ 28389 51
= 28390 1
+ 1 25084
spec 24041 17 24043
+ 1 25102
+ 5 23569
= 28395 8
refl 28394
law 28397
subst 28396 25102 25084 25500 28398
+ 28389 1
= 28400 22880
spec 22 17 22601
spec 28401 51 28402
subst 28391 28394 28392 28399 28403
subst 28391 28392 28384 28393 28404
s 42
= 1 28390
+ 42 0
s 28408
+ 28389 0
s 28410
= 28411 193
add0 42
law 28413
refl 28409
law 28415
subst 28412 28408 42 28414 28416
addS 42 0
law 28418
subst 28391 28409 28406 28417 28419
refl 28388
law 28421
subst 28407 28388 28406 28420 28422
= 7152 193
spec 20559 1 20560
refl 28385
law 28426
subst 28424 25 42 28425 28427
subst 28387 28406 28388 28423 28428
subst 28387 28388 28384 28405 28429
subst 28386 28385 28384 28430 28427
+ 23380 5
= 28432 1
+ 51 135
= 28434 231
refl 25093
law 28436
subst 28435 25 42 28425 28437
= 28180 28162
spec 15334 17 15335
spec 28439 1 28440
subst 28433 25093 28384 28438 28441
= 28376 13
refl 169
law 28444
subst 28443 168 25084 25515 28445
subst 28383 25092 28384 28442 28446
subst 28383 28384 28385 28431 28447
subst 28377 25 5 28382 28448
mp 170 28375 28449
intro 28450
mp 27298 3844 28451
intro 28452
gen 28453
mp 107 3844 28454
intro 28455
dne 28456
intro 28457
gen 28458
gen 28459
mp 176 28374 28460
intro 28461
spec 130 1 3844
+ 113 5
= 28464 18
= 15762 113
= 15761 112
imp 28466 28467
= 20254 8
= 20253 5
imp 28469 28470
all 28471
spec 40 113 3844
spec 28472 17 28473
spec 28468 5 28474
+ 15761 17
= 28476 1
+ 1 28389
+ 133 5
= 1 28479
= 28479 1
+ 17 127
+ 28482 5
= 28483 1
+ 5 20558
spec 32 112 22898
+ 17 15761
= 28487 25
refl 22880
law 28489
subst 28488 113 20558 27999 28490
+ 28482 1
+ 17 128
= 28492 28493
spec 22560 112 22561
spec 28494 1 28495
subst 28484 22880 28485 28491 28496
subst 28484 28485 28478 28486 28497
= 28479 13
spec 23027 5 23028
refl 159
law 28501
subst 28499 135 28389 28500 28502
subst 28481 28400 28478 28498 28503
subst 28480 159 28478 28504 28502
+ 20558 5
+ 27921 17
= 28507 1
+ 1 135
+ 5 133
= 28510 8
refl 28509
law 28512
subst 28511 135 28389 28500 28513
+ 27921 1
= 28515 23047
spec 22 112 22601
spec 28516 5 28517
subst 28508 28509 28478 28514 28518
= 28476 42
refl 28464
law 28521
subst 28520 113 20558 27999 28522
subst 28477 28506 28478 28519 28523
subst 28477 28478 159 28505 28524
subst 28477 159 18 3844 28525
mp 28465 28475 28526
mp 114 28463 28527
intro 28528
mp 132 3844 28529
intro 28530
gen 28531
mp 162 3844 28532
intro 28533
dne 28534
intro 28535
gen 28536
gen 28537
gen 28538
mp 167 28462 28539
intro 28540
+ 16747 1
= 28542 146
imp 28543 89
all 28544
imp 28545 89
+ 16749 1
= 28547 16747
imp 28548 89
all 28549
imp 28550 89
+ 10740 16758
+ 16747 28552
= 28553 146
spec 28549 28552 3844
+ 9923 64
+ 16749 28556
= 28557 13509
= 1 22458
refl 1134
law 28560
subst 28559 1134 127 3844 28561
subst 18273 127 1134 28562 18409
* 22458 5
+ 9923 28564
+ 16749 28565
* 22458 1
= 28566 28567
= 1 15761
refl 113
law 28570
subst 28569 113 17 3844 28571
subst 11985 17 113 28572 11987
= 28566 1
+ 10740 2490
+ 16787 28575
+ 64 28576
* 1134 113
* 22458 15761
= 1 28579
= 28579 1
+ 5 263
* 28582 20558
+ 17 273
* 28584 27921
= 28585 1
+ 64 10740
+ 16787 2490
+ 28587 28588
+ 13477 9923
+ 9626 9827
+ 28590 28591
= 28592 1
+ 10740 28588
+ 64 28594
+ 9923 28591
+ 13477 28596
= 28597 17011
+ 9923 22532
+ 9626 24545
= 28599 28600
spec 25559 16787 25560
spec 28601 2490 28602
refl 28595
law 28604
subst 28598 28594 28576 28603 28605
+ 28590 1
= 28607 28021
spec 17917 10740 17918
spec 28608 28588 28609
subst 28593 28595 28577 28606 28610
* 5 20558
* 263 20558
+ 28612 28613
* 17 27921
* 273 27921
+ 28615 28616
= 28617 1
+ 28587 28613
+ 28590 28616
= 28620 28607
= 28616 1
+ 16795 16747
+ 14173 16749
= 28624 1
+ 16787 16747
+ 9626 16749
= 28627 22532
refl 28626
law 28629
subst 28628 16747 2490 16752 28630
+ 1 16749
= 28624 28632
refl 28623
law 28634
subst 28633 16795 16787 16800 28635
subst 28625 28626 28588 28631 28636
* 273 8
+ 14173 13460
= 28638 28639
spec 16875 1 16876
spec 28640 112 28641
subst 28622 28623 28588 28637 28642
refl 28619
law 28644
subst 28621 28613 28588 28643 28645
+ 1 28616
= 28617 28647
= 28615 1
+ 59 10740
+ 69 9923
= 28651 25379
refl 28650
law 28653
subst 28652 59 64 17023 28654
spec 72 112 17440
subst 28649 28650 28587 28655 28656
refl 28614
law 28658
subst 28648 28612 28587 28657 28659
subst 28618 28619 28589 28646 28660
* 28584 1
+ 70 13460
= 28662 28663
spec 17057 263 17058
spec 28664 20558 28665
subst 28586 28614 28589 28661 28666
subst 28586 28589 28577 28611 28667
* 28582 113
* 28584 15761
= 28670 28662
refl 28669
law 28672
subst 28671 113 20558 27999 28673
* 1 15761
= 28579 28675
spec 15435 5 15436
refl 28578
law 28678
subst 28676 1134 28582 28677 28679
subst 28581 28669 28583 28674 28680
subst 28581 28583 28577 28668 28681
subst 28580 28578 28577 28682 28679
+ 16787 10740
+ 64 28684
+ 2490 28685
+ 9626 9923
+ 13477 28687
+ 9827 28688
= 28689 1
+ 2490 28684
+ 64 28691
+ 9827 28687
+ 13477 28693
= 28694 17011
= 28693 1
+ 2490 10740
+ 16787 28697
+ 9827 9923
+ 9626 28699
= 28700 22532
+ 9827 1
+ 1 9827
= 28702 28703
spec 15 2490 3844
spec 28704 10740 28705
refl 28698
law 28707
subst 28701 28697 28575 28706 28708
+ 9827 22532
+ 9626 28702
= 28710 28711
+ 9861 8
+ 9861 1
+ 5 28714
= 28713 28715
all 28716
spec 34 2490 3844
spec 28717 16787 28718
spec 28712 10740 28719
subst 28696 28698 28576 28709 28720
refl 28692
law 28722
subst 28695 28691 28576 28721 28723
+ 9827 17011
+ 13477 28702
= 28725 28726
spec 28717 64 28718
spec 28727 28684 28728
subst 28690 28692 28577 28724 28729
* 1134 1
+ 10740 28731
+ 2490 28732
+ 9827 28565
= 28734 28702
= 28565 1
+ 64 16787
+ 10740 28737
+ 13477 9626
+ 9923 28739
= 28740 1
+ 10740 16787
+ 64 28742
+ 9923 9626
+ 13477 28744
= 28745 17011
spec 25380 16787 25381
refl 28743
law 28748
subst 28746 28742 28684 28747 28749
spec 28022 16787 28023
subst 28741 28743 28685 28750 28751
= 28565 24545
= 28564 1
* 28582 1
* 28584 5
= 28756 1
+ 59 16795
+ 69 14173
= 28759 1
+ 64 16795
+ 13477 14173
= 28762 17011
refl 28761
law 28764
subst 28763 16795 16787 16800 28765
= 28759 17454
refl 28758
law 28768
subst 28767 59 64 17023 28769
subst 28760 28761 28737 28766 28770
spec 28664 1 28665
subst 28757 28758 28737 28771 28772
= 28564 64
refl 28731
law 28775
subst 28774 1134 28582 28677 28776
subst 28754 28755 28737 28773 28777
refl 28732
law 28779
subst 28753 28731 28737 28778 28780
subst 28736 28738 28685 28752 28781
refl 28733
law 28783
subst 28735 28732 28685 28782 28784
+ 1 28565
= 28566 28786
+ 16747 28732
refl 28788
law 28789
subst 28787 16747 2490 16752 28790
subst 28574 28733 28686 28785 28791
subst 28574 28686 28577 28730 28792
subst 28574 28577 28578 28683 28793
subst 28568 113 17 28573 28794
subst 28558 1134 127 28563 28795
mp 28554 28555 28796
intro 28797
mp 28551 3844 28798
intro 28799
gen 28800
mp 116 3844 28801
intro 28802
dne 28803
mp 28546 3844 28804
intro 28805
gen 28806
mp 131 3844 28807
intro 28808
dne 28809
intro 28810
intro 28811
gen 28812
gen 28813
gen 28814
gen 28815
mp 158 28541 28816
intro 28817
+ 1469 1
= 28819 133
imp 28820 89
all 28821
imp 28822 89
+ 8005 1
= 28824 1469
imp 28825 89
all 28826
imp 28827 89
+ 1469 8
= 28829 133
spec 28826 8 3844
+ 8005 18
= 28832 20558
+ 22458 1
= 28832 28834
= 28832 1
+ 5 27544
+ 1 28837
+ 1134 113
+ 22458 15761
= 1 28840
= 28840 1
+ 28582 20558
+ 28584 27921
= 28844 1
+ 1 27544
+ 5 28846
spec 32 27544 22898
+ 263 20558
+ 5 28849
+ 273 27921
+ 17 28851
= 28852 25
= 28851 1
+ 1 1469
+ 5 8005
= 28856 8
spec 15435 112 15436
refl 28855
law 28859
subst 28857 1469 27544 28858 28860
+ 273 8
+ 5 1538
= 28862 28863
spec 15296 1 15297
spec 28864 112 28865
subst 28854 28855 28846 28861 28866
refl 28850
law 28868
subst 28853 28849 28846 28867 28869
+ 28584 1
+ 17 1538
= 28871 28872
spec 22560 263 22561
spec 28873 20558 28874
subst 28845 28850 28847 28870 28875
subst 28845 28847 28838 28848 28876
+ 28582 113
+ 28584 15761
= 28879 28871
refl 28878
law 28881
subst 28880 113 20558 27999 28882
+ 1 15761
= 28840 28884
refl 28839
law 28886
subst 28885 1134 28582 28677 28887
subst 28842 28878 28843 28883 28888
subst 28842 28843 28838 28877 28889
subst 28841 28839 28838 28890 28887
+ 27544 13
+ 127 273
+ 28893 22610
= 28894 1
+ 1 28582
+ 112 28896
+ 5 28584
+ 127 28898
= 28899 1
+ 112 28582
+ 1 28901
+ 127 28584
+ 5 28903
= 28904 8
+ 127 25
= 28906 28493
spec 23039 5 23040
spec 28907 263 28908
refl 28902
law 28910
subst 28905 28901 28837 28909 28911
spec 23048 28582 23049
subst 28900 28902 28838 28912 28913
+ 263 13
+ 112 28915
+ 273 22610
+ 127 28917
= 28918 128
= 28917 1
+ 1 1134
+ 5 22458
= 28922 8
refl 28921
law 28924
subst 28923 1134 28582 28677 28925
spec 28864 5 28865
subst 28920 28921 28896 28926 28927
refl 28916
law 28929
subst 28919 28915 28896 28928 28930
+ 28893 1
+ 127 1538
= 28932 28933
+ 1134 1
= 28935 23036
all 28936
spec 23 112 3844
spec 28937 263 28938
spec 28934 13 28939
subst 28895 28916 28897 28931 28940
subst 28895 28897 28838 28914 28941
+ 27544 8
+ 28893 18
= 28944 28932
refl 28943
law 28946
subst 28945 8 13 22840 28947
+ 1 18
= 28832 28949
refl 28829
law 28951
subst 28950 1469 27544 28858 28952
subst 28836 28943 28892 28948 28953
subst 28836 28892 28838 28942 28954
subst 28836 28838 28839 28891 28955
subst 28835 113 17 28573 28956
subst 28833 1134 127 28563 28957
mp 28830 28831 28958
intro 28959
mp 28828 3844 28960
intro 28961
gen 28962
mp 116 3844 28963
intro 28964
dne 28965
mp 28823 3844 28966
intro 28967
gen 28968
mp 131 3844 28969
intro 28970
dne 28971
intro 28972
intro 28973
gen 28974
gen 28975
gen 28976
gen 28977
mp 145 28818 28978
intro 28979
= 15763 17
spec 8208 8 3844
+ 263 18
= 28983 1
= 28983 13
= 1 20253
subst 28986 15761 112 3844 20382
subst 11403 112 15761 28987 11405
+ 1 27921
+ 20253 5
= 1 28990
= 28990 1
+ 20555 5
= 28993 1
+ 5 18387
spec 32 127 22898
+ 17 1134
= 28997 25
spec 17897 1 17898
refl 23047
law 29000
subst 28998 128 18387 28999 29001
+ 20555 1
+ 17 8206
= 29003 29004
spec 22560 127 22561
spec 29005 1 29006
subst 28994 23047 28995 29002 29007
subst 28994 28995 28989 28996 29008
= 28990 13
spec 17897 5 17898
refl 15762
law 29012
subst 29010 15761 27921 29011 29013
subst 28992 28515 28989 29009 29014
subst 28991 15762 28989 29015 29013
+ 127 13
+ 263 22610
= 29018 1
+ 5 20253
= 29020 8
refl 28884
law 29022
subst 29021 15761 27921 29011 29023
all 28864
spec 34 127 3844
spec 29025 1 29026
spec 23038 5 29027
subst 29019 28884 28989 29024 29028
= 28983 8206
refl 15763
law 29031
subst 29030 8 13 22840 29032
subst 28984 29017 28989 29029 29033
subst 28984 28989 15762 29016 29034
subst 28985 15761 112 28988 29035
subst 28984 113 17 28573 29036
mp 28981 28982 29037
intro 29038
mp 8210 3844 29039
intro 29040
gen 29041
mp 116 3844 29042
intro 29043
dne 29044
mp 22147 3844 29045
intro 29046
gen 29047
mp 116 3844 29048
intro 29049
dne 29050
intro 29051
intro 29052
gen 29053
gen 29054
gen 29055
mp 126 28980 29056
intro 29057
spec 106 0 3844
= 13071 1
subst 29060 5 1 3844 13316
mp 27509 29059 29061
intro 29062
intro 29063
gen 29064
gen 29065
mp 111 29058 29066
intro 29067
= 10820 193
spec 100 51 3844
= 1 6
subst 29071 193 231 25145 28309
subst 25131 231 193 29072 25129
mp 29069 29070 29073
intro 29074
gen 29075
mp 103 29068 29076
intro 29077
spec 95 1 3844
spec 3 1 3844
mp 3 29079 29080
intro 29081
gen 29082
mp 98 29078 29083
intro 29084
= 10802 1
spec 90 0 3844
mp 29086 29087 25135
intro 29088
gen 29089
mp 93 29085 29090
intro 29091
* 69 193
* 17 221
= 29093 29094
imp 84 29095
all 29096
* 1 0
* 5 29098
= 866 29099
ind 84
* 69 0
= 29102 1
* 5 0
* 17 0
= 29105 70
= 1 29104
mul0 1
law 29108
refl 29098
law 29110
subst 29107 29098 0 29109 29111
refl 29104
law 29113
subst 29106 0 29098 29112 29114
= 1 29105
mul0 5
law 29117
subst 29116 29104 0 29118 29114
subst 11030 29104 29099 29115 29119
mul0 59
law 29121
subst 29103 0 29099 29120 29122
mp 29100 29101 29123
* 688 6
= 29125 1
+ 82 69
+ 689 688
= 29128 1
+ 83 69
+ 25800 688
= 29131 1
+ 59 5
* 17 29133
+ 69 17
* 112 29135
= 29136 934
= 1 27895
mulS 5 1
law 29139
refl 221
law 29141
subst 29138 221 29133 29140 29142
refl 29134
law 29144
subst 29137 29133 221 29143 29145
= 1 29136
+ 69 1
* 112 29148
+ 25800 934
= 29149 29150
spec 23439 59 23440
spec 29151 5 29152
subst 29147 29134 29130 29153 29145
subst 29132 29134 29094 29146 29154
= 29128 24889
refl 29127
law 29157
subst 29156 82 83 3844 29158
subst 29129 29130 29094 29155 29159
mulS 69 1
law 29161
subst 29126 29127 29094 29160 29162
intro 29163
gen 29164
mp 29097 29124 29165
gen 29166
gen 29167
mp 87 29092 29168
intro 29169
* 2526 5
= 29171 1
* 1 18
* 5 2526
= 29174 1
+ 9703 64
+ 10740 13477
= 29177 1
+ 70 64
+ 148 13477
+ 148 1
= 29180 29181
spec 66 1 3844
spec 65 5 29183
refl 29179
law 29185
subst 29182 64 59 29184 29186
= 29177 27975
spec 65 17 29183
refl 29176
law 29190
subst 29188 9703 70 29189 29191
subst 29178 29179 77 29187 29192
* 5 113
+ 10740 59
= 29194 29195
spec 73 17 22700
spec 29196 5 29197
subst 29175 29176 77 29193 29198
* 2526 1
* 1 2526
= 29200 29201
spec 66 18 3844
spec 29202 1 29203
subst 29172 29173 77 29199 29204
gen 29205
gen 29206
gen 29207
mp 81 29170 29208
intro 29209
* 17 28100
+ 69 220
= 29211 29212
imp 72 29213
all 29214
* 5 10802
+ 59 29104
= 29216 29217
ind 72
* 17 13069
= 29220 1
= 69 1
+ 59 0
+ 69 0
= 29224 29148
refl 29223
law 29226
subst 29225 0 29104 29119 29227
= 1 29224
add0 59
law 29230
subst 29229 29223 59 29231 29227
subst 29222 29223 29217 29228 29232
= 29220 70
refl 29216
law 29235
subst 29234 10802 1 25135 29236
subst 29221 59 29217 29233 29237
mp 29218 29219 29238
* 112 28114
= 29240 1
* 17 9
* 112 728
= 29243 1
+ 68 17
* 112 18
+ 29246 112
= 29247 1
+ 71 17
+ 688 148
+ 29250 112
= 29251 1
+ 70 17
+ 69 29253
+ 148 112
+ 688 29255
+ 688 1
= 29256 29257
mulS 17 1
law 29259
subst 27815 220 29253 29260 27817
refl 29254
law 29262
subst 29258 29253 220 29261 29263
+ 29250 1
+ 688 29181
= 29265 29266
+ 9489 5
+ 29268 1
+ 9489 8
= 29269 29270
all 29271
spec 23 69 3844
spec 29272 70 29273
spec 29267 17 29274
subst 29252 29254 29212 29264 29275
= 29247 20558
refl 29245
law 29278
subst 29277 68 71 3844 29279
subst 29248 29249 29212 29276 29280
mulS 17 8
law 29282
subst 29244 29245 29212 29281 29283
= 29240 934
refl 29211
law 29286
subst 29285 28100 9 28117 29287
subst 29241 29242 29212 29284 29288
intro 29289
gen 29290
mp 29215 29239 29291
gen 29292
gen 29293
mp 75 29210 29294
intro 29295
= 221 26659
imp 65 29297
all 29298
= 29098 48
ind 65
= 29104 1
* 0 5
= 1 29303
spec 49 1 3844
refl 48
law 29306
subst 29304 48 0 29305 29307
subst 29302 0 48 29308 29109
mp 29300 29301 29309
= 27895 1
= 29135 1
+ 64 5
= 1 19941
spec 62 1 3844
spec 61 5 29315
refl 26659
law 29317
subst 29314 26659 29313 29316 29318
= 29135 42
refl 29133
law 29321
subst 29320 59 64 3844 29322
subst 29312 29313 26659 29319 29323
subst 29311 29133 26659 29324 29140
intro 29325
gen 29326
mp 29299 29310 29327
gen 29328
mp 67 29296 29329
intro 29330
* 6 193
+ 221 193
= 29332 29333
imp 61 29334
all 29335
+ 29098 0
= 26782 29337
ind 61
= 26786 1
+ 29104 0
= 1 29341
add0 29098
law 29343
refl 29337
law 29345
subst 29342 29337 29098 29344 29346
subst 11030 29098 29337 29347 29112
subst 29340 0 29337 29348 26790
mp 29338 29339 29349
* 168 6
= 29351 1
+ 349 168
= 29353 1
+ 60 6
+ 69 5
+ 29356 168
= 29357 1
+ 60 5
s 29359
+ 29356 17
s 29361
= 29362 1
+ 29133 1
s 29364
+ 29135 5
s 29366
= 29367 1
+ 29133 193
+ 29135 6
= 29370 28333
refl 29369
law 29372
subst 29371 29133 221 29143 29373
= 1 29370
addS 29133 1
law 29376
subst 29375 29369 29365 29377 29373
subst 29368 29369 29333 29374 29378
= 29362 193
+ 29356 1
+ 29148 5
= 29381 29382
+ 1117 1
+ 29257 5
= 29384 29385
all 29386
spec 29 59 3844
spec 29387 1 29388
spec 29383 5 29389
refl 29360
law 29391
subst 29380 29359 29364 29390 29392
subst 29363 29365 29333 29379 29393
addS 60 5
law 29395
subst 29358 29360 29333 29394 29396
= 29353 28337
subst 29398 58 60 3844 26906
subst 29354 29355 29333 29397 29399
mulS 6 1
law 29401
subst 29352 26904 29333 29400 29402
intro 29403
gen 29404
mp 29336 29350 29405
gen 29406
mp 63 29331 29407
intro 29408
* 51 193
= 29410 193
imp 56 29411
all 29412
= 27673 0
ind 56
mp 29414 29415 27755
* 51 6
= 29417 1
+ 55 51
+ 237 51
= 29420 1
+ 55 0
s 29422
+ 237 0
s 29424
= 29425 1
s 55
= 238 193
refl 29427
law 29429
subst 29428 55 1 3844 29430
= 29425 193
add0 55
law 29433
refl 29423
law 29435
subst 29432 29422 55 29434 29436
subst 29426 29427 193 29431 29437
addS 55 0
law 29439
subst 29421 29423 193 29438 29440
mulS 51 1
law 29442
subst 29418 29419 193 29441 29443
intro 29444
gen 29445
mp 29413 29416 29446
mp 57 29409 29447
intro 29448
= 13321 1
+ 29098 1
+ 29104 5
= 29452 1
= 29452 13
refl 29451
law 29455
subst 29454 29098 0 29109 29456
subst 29453 2 1 29080 29457
mulS 1 0
law 29459
subst 29450 29451 1 29458 29460
gen 29461
mp 54 29449 29462
intro 29463
* 0 193
= 29465 0
imp 49 29466
all 29467
* 0 0
= 29469 0
ind 49
mul0 0
law 29472
mp 29470 29471 29473
* 0 6
= 29475 1
+ 48 0
+ 29303 0
= 29478 1
add0 48
law 29480
subst 29479 48 0 3844 29481
mulS 0 1
law 29483
subst 29476 29477 0 29482 29484
intro 29485
gen 29486
mp 29468 29474 29487
mp 50 29464 29488
intro 29489
= 113 25
imp 29491 11962
= 128 8
imp 29493 27828
all 29494
spec 40 17 3844
spec 29495 5 29496
spec 29492 1 29497
= 135 1
= 28389 1
spec 14 5 25128
subst 29500 13 8 29501 3844
subst 29499 42 8 29502 28425
mp 36 29498 29503
intro 29504
gen 29505
gen 29506
gen 29507
mp 47 29490 29508
intro 29509
+ 17 193
= 29511 28100
imp 29512 37
imp 38 29513
all 29514
= 13069 10802
imp 29516 104
ind 38
subst 29060 10802 1 25135 3844
subst 10341 13069 1 29519 28349
intro 29520
mp 29517 29518 29521
= 28385 9
inj 25 8
law 29524
+ 112 6
= 29526 1
subst 29527 28100 9 28117 3844
= 1 29526
addS 17 1
law 29530
refl 29511
law 29532
subst 29529 29511 28385 29531 29533
subst 28387 29511 9 29528 29534
mp 29523 29525 29535
mp 36 3844 29536
intro 29537
intro 29538
gen 29539
mp 29515 29522 29540
gen 29541
gen 29542
mp 41 29510 29543
intro 29544
+ 112 18
= 29546 1
+ 2526 5
= 29548 1
+ 22610 1
+ 17 112
+ 29551 1
= 29552 23299
spec 22560 17 22561
spec 29553 1 29554
= 29548 13
spec 20559 5 20560
refl 19
law 29558
subst 29556 18 22610 29557 29559
subst 29549 29550 31 29555 29560
= 1 29548
+ 2526 1
= 29563 23298
spec 15765 5 15766
spec 29564 1 29565
subst 29562 19 20 29566 29559
subst 29547 19 31 29561 29567
gen 29568
gen 29569
gen 29570
mp 35 29545 29571
intro 29572
+ 17 13
+ 135 17
= 1 29575
spec 15765 1 15766
spec 22559 5 29577
refl 26
law 29579
subst 29576 26 29574 29578 29580
= 29546 113
refl 20
law 29583
subst 29582 8 13 22840 29584
subst 29547 29574 26 29581 29585
subst 29549 20 26 29586 29566
gen 29587
gen 29588
gen 29589
mp 30 29573 29590
intro 29591
+ 18 193
+ 17 28100
= 29593 29594
imp 21 29595
all 29596
+ 8 0
+ 5 10802
= 29598 29599
ind 21
+ 18 0
= 29602 1
= 18 25
= 1 13069
refl 10802
law 29606
subst 29605 10802 1 25135 29607
subst 29604 1 10802 29608 12879
add0 8
law 29610
subst 29603 8 29599 29609 29611
mp 29600 29601 29612
+ 2526 6
= 29614 1
s 19
s 29548
= 29617 1
s 20
s 29546
= 29620 1
+ 17 9
+ 112 728
= 29623 113
refl 29622
law 29625
subst 29624 9 28100 28120 29626
= 1 29623
addS 17 8
law 29629
subst 29628 29622 29619 29630 29626
subst 29621 29622 29594 29627 29631
= 29617 193
refl 29616
law 29634
subst 29633 19 20 3844 29635
subst 29618 29619 29594 29632 29636
addS 18 1
law 29638
subst 29615 29616 29594 29637 29639
intro 29640
gen 29641
mp 29597 29613 29642
gen 29643
gen 29644
mp 24 29592 29645
intro 29646
= 28100 25075
imp 14 29648
all 29649
= 10802 2
ind 14
= 1 19281
refl 2
law 29654
subst 29653 2 1 29080 29655
subst 27509 1 2 29656 25135
mp 29651 29652 29657
s 13
= 1 25078
spec 11 1 3844
spec 10 5 29661
subst 29660 25075 29659 29662 25147
= 728 193
refl 9
law 29665
subst 29664 8 13 3844 29666
subst 28113 29659 25075 29663 29667
subst 28345 9 25075 29668 28117
intro 29669
gen 29670
mp 29650 29658 29671
gen 29672
mp 16 29647 29673
intro 29674
+ 6 193
s 28100
= 29676 29677
imp 10 29678
all 29679
+ 193 0
= 29681 25132
ind 10
+ 6 0
= 29684 1
subst 28287 1 10802 29608 28309
add0 193
law 29687
subst 29685 193 25132 29686 29688
mp 29682 29683 29689
+ 168 6
= 29691 1
s 7
s 25081
= 29694 1
s 9
s 728
= 29697 193
refl 29696
law 29699
subst 29698 9 28100 28120 29700
= 29694 193
refl 29693
law 29703
subst 29702 7 9 3844 29704
subst 29695 29696 29677 29701 29705
addS 6 1
law 29707
subst 29692 29693 29677 29706 29708
intro 29709
gen 29710
mp 29680 29690 29711
gen 29712
mp 12 29675 29713
intro 29714
+ 0 193
= 29716 193
imp 3 29717
all 29718
= 27747 0
ind 3
mp 29720 29721 12975
+ 0 6
= 29723 1
s 2
s 19281
= 29726 193
refl 29725
law 29728
subst 29727 2 1 3844 29729
addS 0 1
law 29731
subst 29724 29725 193 29730 29732
intro 29733
gen 29734
mp 29719 29722 29735
mp 4 29715 29736"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 12
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 10
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 5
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
noncomputable def part12 := take Peanis.Theory.pa part11.rest 4
theorem result12 : part12.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part12.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 12 result1
    (link Peanis.Theory.pa target part1.rest 10 result2
    (link Peanis.Theory.pa target part2.rest 5 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 8 result8
    (link Peanis.Theory.pa target part8.rest 1 result9
    (link Peanis.Theory.pa target part9.rest 1 result10
    (link Peanis.Theory.pa target part10.rest 7 result11
    (link Peanis.Theory.pa target part11.rest 4 result12 bodyOk)))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n9) + n10) = n5) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((((((∀ n12 : Nat, ((((Nat.succ (n9 + n4)) + n12) = n2) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, ((((((((∀ n17 : Nat, (((n9 + n17) = n2) → False)) → False) → ((n9 + n12) = n2)) → ((((∀ n17 : Nat, (((n2 + n17) = n9) → False)) → False) → (n12 = 0)) → False)) → False) → ((((((((∀ n17 : Nat, ((((Nat.succ n2) + n17) = n9) → False)) → False) → (n13 = 0)) → ((((∀ n17 : Nat, (((n9 + n17) = n2) → False)) → False) → ((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((((n9 + n17) = n2) → (((((∀ n21 : Nat, (((∀ n22 : Nat, (((((((∀ n23 : Nat, ((((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, (∀ n24 : Nat, (((∀ n25 : Nat, ((((Nat.succ n23) + n25) = n2) → False)) → False) → (((((∀ n25 : Nat, ((((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, ((((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))) → False)) → False) → False)) → False))))) → (((((∀ n23 : Nat, ((((Nat.succ n18) + n23) = (Nat.succ ((Nat.succ n2) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ n2) * n22))) + n18)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n21 : Nat, (((∀ n22 : Nat, (((((((∀ n23 : Nat, ((((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, (∀ n24 : Nat, (((∀ n25 : Nat, ((((Nat.succ n23) + n25) = n9) → False)) → False) → (((((∀ n25 : Nat, ((((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, ((((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))) → False)) → False) → False)) → False))))) → (((((∀ n23 : Nat, ((((Nat.succ n19) + n23) = (Nat.succ ((Nat.succ n9) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ n9) * n22))) + n19)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n21 : Nat, (((∀ n22 : Nat, (((((((∀ n23 : Nat, ((((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, (∀ n24 : Nat, (((∀ n25 : Nat, ((((Nat.succ n23) + n25) = n17) → False)) → False) → (((((∀ n25 : Nat, ((((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, ((((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))) → False)) → False) → False)) → False))))) → (((((∀ n23 : Nat, ((((Nat.succ n20) + n23) = (Nat.succ ((Nat.succ n17) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ n17) * n22))) + n20)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n19 * n20) * n13) = n18) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((((∀ n17 : Nat, ((((Nat.succ n12) + n17) = n4) → False)) → False) → (n14 = 0)) → ((((∀ n17 : Nat, (((n4 + n17) = n12) → False)) → False) → ((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((((n4 + n17) = n12) → (((((∀ n21 : Nat, (((∀ n22 : Nat, (((((((∀ n23 : Nat, ((((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, (∀ n24 : Nat, (((∀ n25 : Nat, ((((Nat.succ n23) + n25) = n12) → False)) → False) → (((((∀ n25 : Nat, ((((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, ((((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))) → False)) → False) → False)) → False))))) → (((((∀ n23 : Nat, ((((Nat.succ n18) + n23) = (Nat.succ ((Nat.succ n12) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ n12) * n22))) + n18)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n21 : Nat, (((∀ n22 : Nat, (((((((∀ n23 : Nat, ((((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, (∀ n24 : Nat, (((∀ n25 : Nat, ((((Nat.succ n23) + n25) = n4) → False)) → False) → (((((∀ n25 : Nat, ((((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, ((((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))) → False)) → False) → False)) → False))))) → (((((∀ n23 : Nat, ((((Nat.succ n19) + n23) = (Nat.succ ((Nat.succ n4) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ n4) * n22))) + n19)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n21 : Nat, (((∀ n22 : Nat, (((((((∀ n23 : Nat, ((((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, (∀ n24 : Nat, (((∀ n25 : Nat, ((((Nat.succ n23) + n25) = n17) → False)) → False) → (((((∀ n25 : Nat, ((((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, ((((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))) → False)) → False) → False)) → False))))) → (((((∀ n23 : Nat, ((((Nat.succ n20) + n23) = (Nat.succ ((Nat.succ n17) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ n17) * n22))) + n20)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n19 * n20) * n14) = n18) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n19) + n21) = n4) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, ((((Nat.succ (n20 * n3)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + (n20 * n3))) → False)) → False) → False)) → False))))) → (((((∀ n19 : Nat, ((((Nat.succ n15) + n19) = (Nat.succ ((Nat.succ n4) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ n4) * n18))) + n15)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n9) * n1))) → False)) → False) → (((∀ n17 : Nat, ((n0 = ((n17 * (Nat.succ ((Nat.succ n9) * n1))) + n16)) → False)) → False) → False)) → False) → ((n11 = (((n13 * n14) * n15) * n16)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((∀ n12 : Nat, ((((Nat.succ (n9 + n4)) + n12) = n2) → False)) → False) → False) → (n11 = 0)) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ (n10 + n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 + n11))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)))) ∧ (((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))) ∧ (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n9) + n10) = n5)) → (∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) ∧ ((((∃ n12 : Nat, (((Nat.succ (n9 + n4)) + n12) = n2)) → (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, (∃ n15 : Nat, (∃ n16 : Nat, ((((∃ n17 : Nat, ((n9 + n17) = n2)) → ((n9 + n12) = n2)) ∧ ((∃ n17 : Nat, ((n2 + n17) = n9)) → (n12 = 0))) ∧ ((((∃ n17 : Nat, (((Nat.succ n2) + n17) = n9)) → (n13 = 0)) ∧ ((∃ n17 : Nat, ((n9 + n17) = n2)) → (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (((n9 + n17) = n2) ∧ ((∃ n21 : Nat, (∃ n22 : Nat, (((∃ n23 : Nat, (((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))))) ∧ ((∀ n23 : Nat, (∀ n24 : Nat, ((∃ n25 : Nat, (((Nat.succ n23) + n25) = n2)) → (((∃ n25 : Nat, (((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)))) → ((∃ n25 : Nat, (((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))))))))) ∧ ((∃ n23 : Nat, (((Nat.succ n18) + n23) = (Nat.succ ((Nat.succ n2) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ n2) * n22))) + n18)))))))) ∧ ((∃ n21 : Nat, (∃ n22 : Nat, (((∃ n23 : Nat, (((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))))) ∧ ((∀ n23 : Nat, (∀ n24 : Nat, ((∃ n25 : Nat, (((Nat.succ n23) + n25) = n9)) → (((∃ n25 : Nat, (((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)))) → ((∃ n25 : Nat, (((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))))))))) ∧ ((∃ n23 : Nat, (((Nat.succ n19) + n23) = (Nat.succ ((Nat.succ n9) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ n9) * n22))) + n19)))))))) ∧ ((∃ n21 : Nat, (∃ n22 : Nat, (((∃ n23 : Nat, (((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))))) ∧ ((∀ n23 : Nat, (∀ n24 : Nat, ((∃ n25 : Nat, (((Nat.succ n23) + n25) = n17)) → (((∃ n25 : Nat, (((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)))) → ((∃ n25 : Nat, (((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))))))))) ∧ ((∃ n23 : Nat, (((Nat.succ n20) + n23) = (Nat.succ ((Nat.succ n17) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ n17) * n22))) + n20)))))))) ∧ (((n19 * n20) * n13) = n18))))))))))) ∧ ((((∃ n17 : Nat, (((Nat.succ n12) + n17) = n4)) → (n14 = 0)) ∧ ((∃ n17 : Nat, ((n4 + n17) = n12)) → (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (((n4 + n17) = n12) ∧ ((∃ n21 : Nat, (∃ n22 : Nat, (((∃ n23 : Nat, (((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))))) ∧ ((∀ n23 : Nat, (∀ n24 : Nat, ((∃ n25 : Nat, (((Nat.succ n23) + n25) = n12)) → (((∃ n25 : Nat, (((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)))) → ((∃ n25 : Nat, (((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))))))))) ∧ ((∃ n23 : Nat, (((Nat.succ n18) + n23) = (Nat.succ ((Nat.succ n12) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ n12) * n22))) + n18)))))))) ∧ ((∃ n21 : Nat, (∃ n22 : Nat, (((∃ n23 : Nat, (((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))))) ∧ ((∀ n23 : Nat, (∀ n24 : Nat, ((∃ n25 : Nat, (((Nat.succ n23) + n25) = n4)) → (((∃ n25 : Nat, (((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)))) → ((∃ n25 : Nat, (((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))))))))) ∧ ((∃ n23 : Nat, (((Nat.succ n19) + n23) = (Nat.succ ((Nat.succ n4) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ n4) * n22))) + n19)))))))) ∧ ((∃ n21 : Nat, (∃ n22 : Nat, (((∃ n23 : Nat, (((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))))) ∧ ((∀ n23 : Nat, (∀ n24 : Nat, ((∃ n25 : Nat, (((Nat.succ n23) + n25) = n17)) → (((∃ n25 : Nat, (((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)))) → ((∃ n25 : Nat, (((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))))))))) ∧ ((∃ n23 : Nat, (((Nat.succ n20) + n23) = (Nat.succ ((Nat.succ n17) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ n17) * n22))) + n20)))))))) ∧ (((n19 * n20) * n14) = n18))))))))))) ∧ ((∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))))) ∧ ((∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n19) + n21) = n4)) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)))) → ((∃ n21 : Nat, (((Nat.succ (n20 * n3)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + (n20 * n3))))))))) ∧ ((∃ n19 : Nat, (((Nat.succ n15) + n19) = (Nat.succ ((Nat.succ n4) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ n4) * n18))) + n15)))))))) ∧ (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n9) * n1)))) ∧ (∃ n17 : Nat, (n0 = ((n17 * (Nat.succ ((Nat.succ n9) * n1))) + n16)))) ∧ (n11 = (((n13 * n14) * n15) * n16))))))))))))) ∧ (((∃ n12 : Nat, (((Nat.succ (n9 + n4)) + n12) = n2)) → False) → (n11 = 0))) ∧ ((∃ n12 : Nat, (((Nat.succ (n10 + n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 + n11)))))))))))))))))))))) :=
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
