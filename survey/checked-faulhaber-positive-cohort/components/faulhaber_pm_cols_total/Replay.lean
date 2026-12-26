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
v n10
s 66
* 67 4
s 68
= 24 69
imp 70 8
all 71
imp 72 8
* 2 69
+ 74 22
= 12 75
imp 76 8
all 77
imp 78 8
imp 79 8
imp 73 80
imp 81 8
v n11
= 43 83
imp 84 8
all 85
imp 86 8
v n8
+ 22 88
s 89
+ 90 2
v n15
= 91 92
imp 93 8
all 94
imp 95 8
+ 88 2
v n20
= 97 98
imp 99 8
all 100
imp 101 8
v n7
+ 103 25
v n19
= 104 105
imp 102 106
+ 98 2
= 108 88
imp 109 8
all 110
imp 111 8
= 25 0
imp 112 113
imp 114 8
imp 107 115
imp 116 8
s 98
+ 118 2
= 119 88
imp 120 8
all 121
imp 122 8
= 22 0
imp 123 124
+ 83 22
v n23
= 126 127
s 1
+ 129 2
= 130 6
imp 131 8
all 132
imp 133 8
+ 13 1
= 12 135
imp 136 8
all 137
imp 138 8
imp 139 8
imp 134 140
imp 141 8
v n28
= 50 143
imp 144 8
all 145
imp 146 8
* 49 22
s 148
= 43 149
imp 150 8
all 151
imp 152 8
* 2 149
+ 154 4
= 25 155
imp 156 8
all 157
imp 158 8
imp 159 8
imp 153 160
imp 161 8
* 49 4
s 163
+ 164 2
s 49
* 166 22
s 167
= 165 168
imp 169 8
all 170
imp 171 8
* 2 168
+ 173 163
= 25 174
imp 175 8
all 176
imp 177 8
imp 178 8
imp 172 179
imp 180 8
imp 162 181
imp 147 182
all 183
all 184
s 44
+ 186 2
v n26
s 188
* 189 4
s 190
= 187 191
imp 192 8
all 193
imp 194 8
* 2 191
+ 196 44
= 12 197
imp 198 8
all 199
imp 200 8
imp 201 8
imp 195 202
imp 203 8
imp 204 8
imp 185 205
imp 206 8
imp 207 8
imp 142 208
imp 209 8
imp 210 8
all 211
imp 212 8
imp 213 8
all 214
imp 215 8
v n16
= 50 217
imp 218 8
all 219
imp 220 8
imp 221 182
all 222
all 223
+ 26 2
v n14
s 226
* 227 4
s 228
= 225 229
imp 230 8
all 231
imp 232 8
* 2 229
+ 234 25
= 12 235
imp 236 8
all 237
imp 238 8
imp 239 8
imp 233 240
imp 241 8
imp 242 8
imp 224 243
imp 244 8
imp 245 8
imp 142 246
imp 247 8
imp 248 8
all 249
imp 250 8
imp 251 8
all 252
imp 253 8
= 50 88
imp 255 8
all 256
imp 257 8
imp 258 182
all 259
all 260
v n6
s 262
* 263 4
s 264
= 24 265
imp 266 8
all 267
imp 268 8
* 2 265
+ 270 22
= 12 271
imp 272 8
all 273
imp 274 8
imp 275 8
imp 269 276
imp 277 8
imp 278 8
imp 261 279
imp 280 8
imp 281 8
imp 142 282
imp 283 8
imp 284 8
all 285
imp 286 8
imp 287 8
all 288
imp 289 8
* 4 2
* 291 103
= 292 12
imp 293 8
imp 290 294
imp 295 8
imp 296 8
imp 254 297
imp 298 8
imp 299 8
imp 216 300
imp 301 8
imp 302 8
imp 128 303
imp 304 8
imp 305 8
all 306
imp 307 8
imp 308 8
all 309
imp 310 8
imp 311 8
all 312
imp 313 8
imp 314 8
all 315
imp 316 8
imp 102 317
imp 318 8
imp 125 319
imp 320 8
v n13
= 187 322
imp 323 8
all 324
imp 325 8
= 12 0
imp 326 327
+ 322 2
= 329 44
imp 330 8
all 331
imp 332 8
+ 217 22
= 334 88
= 50 322
imp 336 8
all 337
imp 338 8
imp 339 182
all 340
all 341
s 83
* 343 4
s 344
= 187 345
imp 346 8
all 347
imp 348 8
* 2 345
+ 350 44
= 12 351
imp 352 8
all 353
imp 354 8
imp 355 8
imp 349 356
imp 357 8
imp 358 8
imp 342 359
imp 360 8
imp 361 8
imp 142 362
imp 363 8
imp 364 8
all 365
imp 366 8
imp 367 8
all 368
imp 369 8
v n21
= 50 371
imp 372 8
all 373
imp 374 8
imp 375 182
all 376
all 377
s 105
* 379 4
s 380
= 225 381
imp 382 8
all 383
imp 384 8
* 2 381
+ 386 25
= 12 387
imp 388 8
all 389
imp 390 8
imp 391 8
imp 385 392
imp 393 8
imp 394 8
imp 378 395
imp 396 8
imp 397 8
imp 142 398
imp 399 8
imp 400 8
all 401
imp 402 8
imp 403 8
all 404
imp 405 8
* 291 262
= 407 12
imp 408 8
imp 290 409
imp 410 8
imp 411 8
imp 406 412
imp 413 8
imp 414 8
imp 370 415
imp 416 8
imp 417 8
imp 335 418
imp 419 8
imp 420 8
all 421
imp 422 8
imp 423 8
all 424
imp 425 8
imp 426 8
all 427
imp 428 8
imp 429 8
all 430
imp 431 8
imp 333 432
imp 433 8
imp 328 434
imp 435 8
v n17
= 50 437
imp 438 8
all 439
imp 440 8
* 4 127
s 442
+ 443 2
= 444 168
imp 445 8
all 446
imp 447 8
+ 173 442
= 25 449
imp 450 8
all 451
imp 452 8
imp 453 8
imp 448 454
imp 455 8
imp 162 456
imp 441 457
all 458
all 459
s 92
* 461 4
s 462
= 225 463
imp 464 8
all 465
imp 466 8
* 2 463
+ 468 25
= 12 469
imp 470 8
all 471
imp 472 8
imp 473 8
imp 467 474
imp 475 8
imp 476 8
imp 460 477
imp 478 8
imp 479 8
imp 142 480
imp 481 8
imp 482 8
all 483
imp 484 8
imp 485 8
all 486
imp 487 8
s 88
* 489 371
s 490
= 43 491
imp 492 8
all 493
imp 494 8
v n22
* 2 491
+ 497 4
= 496 498
imp 499 8
all 500
imp 501 8
imp 502 8
imp 495 503
imp 504 8
* 22 12
* 506 4
* 507 2
= 44 508
imp 509 8
imp 505 510
imp 511 8
imp 512 8
imp 488 513
imp 514 8
imp 515 8
imp 436 516
imp 517 8
imp 518 8
imp 321 519
imp 520 8
imp 521 8
imp 117 522
imp 523 8
imp 524 8
all 525
imp 526 8
imp 527 8
all 528
imp 529 8
imp 530 8
all 531
imp 532 8
imp 533 8
all 534
imp 535 8
imp 536 8
all 537
imp 538 8
imp 96 539
imp 96 8
= 2 0
imp 541 542
imp 543 8
imp 540 544
imp 545 8
+ 12 4
s 547
+ 548 2
s 23
* 550 25
s 551
= 549 552
imp 553 8
all 554
imp 555 8
* 2 552
+ 557 547
= 44 558
imp 559 8
all 560
imp 561 8
imp 562 8
imp 556 563
imp 564 8
imp 565 8
imp 546 566
imp 567 8
imp 568 8
imp 65 569
imp 570 8
imp 571 8
all 572
imp 573 8
imp 574 8
all 575
imp 576 8
imp 87 577
all 578
imp 579 8
imp 82 580
imp 581 8
imp 582 8
imp 21 583
imp 584 8
imp 585 8
all 586
imp 587 8
imp 588 8
all 589
imp 590 8
imp 591 566
imp 592 8
imp 593 8
imp 65 594
imp 595 8
imp 596 8
all 597
imp 598 8
imp 599 8
all 600
imp 601 8
imp 48 602
all 603
imp 604 8
imp 41 605
imp 606 8
imp 607 8
imp 21 608
imp 609 8
imp 610 8
all 611
imp 612 8
imp 613 8
all 614
imp 615 8
imp 616 8
all 617
imp 618 8
all 619
all 620
all 621
all 622
all 623
all 624"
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
+ 256 1
v n8
s 274
* 275 5
s 276
= 273 277
imp 278 89
all 279
imp 280 89
* 1 277
+ 282 112
= 17 283
imp 284 89
all 285
imp 286 89
imp 287 89
imp 281 288
imp 289 89
v n9
= 7 291
imp 292 89
all 293
imp 294 89
+ 112 274
s 296
+ 297 1
v n13
= 298 299
imp 300 89
all 301
imp 302 89
+ 274 1
v n18
= 304 305
imp 306 89
all 307
imp 308 89
v n7
+ 310 127
v n17
= 311 312
imp 309 313
+ 305 1
= 315 274
imp 316 89
all 317
imp 318 89
= 127 0
imp 319 320
imp 321 89
imp 314 322
imp 323 89
s 305
+ 325 1
= 326 274
imp 327 89
all 328
imp 329 89
= 112 0
imp 330 331
v n11
+ 333 112
v n21
= 334 335
s 51
+ 337 1
= 338 238
imp 339 89
all 340
imp 341 89
+ 243 51
= 17 343
imp 344 89
all 345
imp 346 89
imp 347 89
imp 342 348
imp 349 89
v n26
= 169 351
imp 352 89
all 353
imp 354 89
* 168 112
s 356
= 7 357
imp 358 89
all 359
imp 360 89
* 1 357
+ 362 5
= 127 363
imp 364 89
all 365
imp 366 89
imp 367 89
imp 361 368
imp 369 89
* 168 5
s 371
+ 372 1
s 168
* 374 112
s 375
= 373 376
imp 377 89
all 378
imp 379 89
* 1 376
+ 381 371
= 127 382
imp 383 89
all 384
imp 385 89
imp 386 89
imp 380 387
imp 388 89
imp 370 389
imp 355 390
all 391
all 392
s 263
+ 394 1
v n24
s 396
* 397 5
s 398
= 395 399
imp 400 89
all 401
imp 402 89
* 1 399
+ 404 263
= 17 405
imp 406 89
all 407
imp 408 89
imp 409 89
imp 403 410
imp 411 89
imp 412 89
imp 393 413
imp 414 89
imp 415 89
imp 350 416
imp 417 89
imp 418 89
all 419
imp 420 89
imp 421 89
all 422
imp 423 89
v n16
= 169 425
imp 426 89
all 427
imp 428 89
imp 429 390
all 430
all 431
s 127
+ 433 1
v n14
s 435
* 436 5
s 437
= 434 438
imp 439 89
all 440
imp 441 89
* 1 438
+ 443 127
= 17 444
imp 445 89
all 446
imp 447 89
imp 448 89
imp 442 449
imp 450 89
imp 451 89
imp 432 452
imp 453 89
imp 454 89
imp 350 455
imp 456 89
imp 457 89
all 458
imp 459 89
imp 460 89
all 461
imp 462 89
= 169 274
imp 464 89
all 465
imp 466 89
imp 467 390
all 468
all 469
v n6
s 471
* 472 5
s 473
= 273 474
imp 475 89
all 476
imp 477 89
* 1 474
+ 479 112
= 17 480
imp 481 89
all 482
imp 483 89
imp 484 89
imp 478 485
imp 486 89
imp 487 89
imp 470 488
imp 489 89
imp 490 89
imp 350 491
imp 492 89
imp 493 89
all 494
imp 495 89
imp 496 89
all 497
imp 498 89
* 59 310
= 500 17
imp 501 89
imp 499 502
imp 503 89
imp 504 89
imp 463 505
imp 506 89
imp 507 89
imp 424 508
imp 509 89
imp 510 89
imp 336 511
imp 512 89
imp 513 89
all 514
imp 515 89
imp 516 89
all 517
imp 518 89
imp 519 89
all 520
imp 521 89
imp 522 89
all 523
imp 524 89
imp 309 525
imp 526 89
imp 332 527
imp 528 89
= 395 299
imp 530 89
all 531
imp 532 89
= 17 0
imp 533 534
+ 299 1
= 536 263
imp 537 89
all 538
imp 539 89
+ 425 112
= 541 274
= 169 299
imp 543 89
all 544
imp 545 89
imp 546 390
all 547
all 548
s 333
* 550 5
s 551
= 395 552
imp 553 89
all 554
imp 555 89
* 1 552
+ 557 263
= 17 558
imp 559 89
all 560
imp 561 89
imp 562 89
imp 556 563
imp 564 89
imp 565 89
imp 549 566
imp 567 89
imp 568 89
imp 350 569
imp 570 89
imp 571 89
all 572
imp 573 89
imp 574 89
all 575
imp 576 89
= 169 335
imp 578 89
all 579
imp 580 89
imp 581 390
all 582
all 583
v n19
s 585
* 586 5
s 587
= 434 588
imp 589 89
all 590
imp 591 89
* 1 588
+ 593 127
= 17 594
imp 595 89
all 596
imp 597 89
imp 598 89
imp 592 599
imp 600 89
imp 601 89
imp 584 602
imp 603 89
imp 604 89
imp 350 605
imp 606 89
imp 607 89
all 608
imp 609 89
imp 610 89
all 611
imp 612 89
* 59 471
= 614 17
imp 615 89
imp 499 616
imp 617 89
imp 618 89
imp 613 619
imp 620 89
imp 621 89
imp 577 622
imp 623 89
imp 624 89
imp 542 625
imp 626 89
imp 627 89
all 628
imp 629 89
imp 630 89
all 631
imp 632 89
imp 633 89
all 634
imp 635 89
imp 636 89
all 637
imp 638 89
imp 540 639
imp 640 89
imp 535 641
imp 642 89
= 169 312
imp 644 89
all 645
imp 646 89
* 5 335
s 648
+ 649 1
= 650 376
imp 651 89
all 652
imp 653 89
+ 381 648
= 127 655
imp 656 89
all 657
imp 658 89
imp 659 89
imp 654 660
imp 661 89
imp 370 662
imp 647 663
all 664
all 665
v n15
s 667
* 668 5
s 669
= 434 670
imp 671 89
all 672
imp 673 89
* 1 670
+ 675 127
= 17 676
imp 677 89
all 678
imp 679 89
imp 680 89
imp 674 681
imp 682 89
imp 683 89
imp 666 684
imp 685 89
imp 686 89
imp 350 687
imp 688 89
imp 689 89
all 690
imp 691 89
imp 692 89
all 693
imp 694 89
* 275 585
s 696
= 7 697
imp 698 89
all 699
imp 700 89
v n20
* 1 697
+ 703 5
= 702 704
imp 705 89
all 706
imp 707 89
imp 708 89
imp 701 709
imp 710 89
* 112 17
* 712 5
* 713 1
= 263 714
imp 715 89
imp 711 716
imp 717 89
imp 718 89
imp 695 719
imp 720 89
imp 721 89
imp 643 722
imp 723 89
imp 724 89
imp 529 725
imp 726 89
imp 727 89
imp 324 728
imp 729 89
imp 730 89
all 731
imp 732 89
imp 733 89
all 734
imp 735 89
imp 736 89
all 737
imp 738 89
imp 739 89
all 740
imp 741 89
imp 742 89
all 743
imp 744 89
imp 303 745
imp 303 89
imp 747 191
imp 748 89
imp 746 749
imp 750 89
s 18
+ 752 1
s 256
* 754 127
s 755
= 753 756
imp 757 89
all 758
imp 759 89
* 1 756
+ 761 18
= 263 762
imp 763 89
all 764
imp 765 89
imp 766 89
imp 760 767
imp 768 89
imp 769 89
imp 751 770
imp 771 89
imp 772 89
imp 272 773
imp 774 89
imp 775 89
all 776
imp 777 89
imp 778 89
all 779
imp 780 89
imp 295 781
all 782
imp 783 89
imp 290 784
imp 785 89
imp 786 89
imp 251 787
imp 788 89
imp 789 89
all 790
imp 791 89
imp 792 89
all 793
imp 794 89
imp 795 770
imp 796 89
imp 797 89
imp 272 798
imp 799 89
imp 800 89
all 801
imp 802 89
imp 803 89
all 804
imp 805 89
imp 255 806
all 807
imp 808 89
imp 251 809
imp 810 89
imp 811 89
imp 251 812
imp 813 89
imp 814 89
all 815
imp 816 89
imp 817 89
all 818
imp 819 89
all 820
all 821
all 822
all 823
all 824
+ 112 471
s 826
+ 827 1
= 828 274
imp 829 89
all 830
imp 831 89
= 304 299
imp 833 89
all 834
imp 835 89
v n12
= 311 837
imp 836 838
= 536 274
imp 840 89
all 841
imp 842 89
imp 843 320
imp 844 89
imp 839 845
imp 846 89
s 299
+ 848 1
= 849 274
imp 850 89
all 851
imp 852 89
imp 853 331
= 334 425
= 395 588
imp 856 89
all 857
imp 858 89
+ 593 263
= 17 860
imp 861 89
all 862
imp 863 89
imp 864 89
imp 859 865
imp 866 89
imp 867 89
imp 584 868
imp 869 89
imp 870 89
imp 350 871
imp 872 89
imp 873 89
all 874
imp 875 89
imp 876 89
all 877
imp 878 89
imp 879 508
imp 880 89
imp 881 89
imp 855 882
imp 883 89
imp 884 89
all 885
imp 886 89
imp 887 89
all 888
imp 889 89
imp 890 89
all 891
imp 892 89
imp 893 89
all 894
imp 895 89
imp 836 896
imp 897 89
imp 854 898
imp 899 89
= 395 333
imp 901 89
all 902
imp 903 89
imp 904 534
+ 333 1
= 906 263
imp 907 89
all 908
imp 909 89
+ 435 112
= 911 274
= 169 585
imp 913 89
all 914
imp 915 89
imp 916 390
all 917
all 918
s 312
* 920 5
s 921
= 434 922
imp 923 89
all 924
imp 925 89
* 1 922
+ 927 127
= 17 928
imp 929 89
all 930
imp 931 89
imp 932 89
imp 926 933
imp 934 89
imp 935 89
imp 919 936
imp 937 89
imp 938 89
imp 350 939
imp 940 89
imp 941 89
all 942
imp 943 89
imp 944 89
all 945
imp 946 89
imp 947 619
imp 948 89
imp 949 89
imp 577 950
imp 951 89
imp 952 89
imp 912 953
imp 954 89
imp 955 89
all 956
imp 957 89
imp 958 89
all 959
imp 960 89
imp 961 89
all 962
imp 963 89
imp 964 89
all 965
imp 966 89
imp 910 967
imp 968 89
imp 905 969
imp 970 89
= 169 667
imp 972 89
all 973
imp 974 89
* 5 425
s 976
+ 977 1
= 978 376
imp 979 89
all 980
imp 981 89
+ 381 976
= 127 983
imp 984 89
all 985
imp 986 89
imp 987 89
imp 982 988
imp 989 89
imp 370 990
imp 975 991
all 992
all 993
* 848 5
s 995
= 434 996
imp 997 89
all 998
imp 999 89
* 1 996
+ 1001 127
= 17 1002
imp 1003 89
all 1004
imp 1005 89
imp 1006 89
imp 1000 1007
imp 1008 89
imp 1009 89
imp 994 1010
imp 1011 89
imp 1012 89
imp 350 1013
imp 1014 89
imp 1015 89
all 1016
imp 1017 89
imp 1018 89
all 1019
imp 1020 89
* 275 435
s 1022
= 7 1023
imp 1024 89
all 1025
imp 1026 89
* 1 1023
+ 1028 5
= 667 1029
imp 1030 89
all 1031
imp 1032 89
imp 1033 89
imp 1027 1034
imp 1035 89
imp 1036 716
imp 1037 89
imp 1038 89
imp 1021 1039
imp 1040 89
imp 1041 89
imp 971 1042
imp 1043 89
imp 1044 89
imp 900 1045
imp 1046 89
imp 1047 89
imp 847 1048
imp 1049 89
imp 1050 89
all 1051
imp 1052 89
imp 1053 89
all 1054
imp 1055 89
imp 1056 89
all 1057
imp 1058 89
imp 1059 89
all 1060
imp 1061 89
imp 1062 89
all 1063
imp 1064 89
imp 832 1065
imp 832 89
imp 1067 191
imp 1068 89
imp 1066 1069
imp 1070 89
imp 1071 770
imp 1072 89
imp 1073 89
imp 272 1074
imp 1075 89
imp 1076 89
all 1077
imp 1078 89
imp 1079 89
all 1080
imp 1081 89
imp 255 1082
all 1083
imp 1084 89
imp 251 1085
imp 1086 89
imp 1087 89
imp 251 1088
imp 1089 89
imp 1090 89
all 1091
imp 1092 89
imp 1093 89
all 1094
imp 1095 89
all 1096
all 1097
all 1098
all 1099
all 1100
= 25 112
imp 1102 89
all 1103
imp 1104 89
imp 1105 201
imp 117 191
imp 1107 89
imp 1106 1108
imp 1109 89
imp 1110 89
all 1111
imp 1112 89
all 1113
all 1114
= 0 0
imp 186 1116
+ 127 112
= 1118 263
v n10
= 169 1120
imp 1121 89
all 1122
imp 1123 89
imp 1124 390
all 1125
all 1126
= 395 277
imp 1128 89
all 1129
imp 1130 89
+ 282 263
= 17 1132
imp 1133 89
all 1134
imp 1135 89
imp 1136 89
imp 1131 1137
imp 1138 89
imp 1139 89
imp 1127 1140
imp 1141 89
imp 1142 89
imp 350 1143
imp 1144 89
imp 1145 89
all 1146
imp 1147 89
imp 1148 89
all 1149
imp 1150 89
= 169 291
imp 1152 89
all 1153
imp 1154 89
imp 1155 390
all 1156
all 1157
s 310
* 1159 5
s 1160
= 434 1161
imp 1162 89
all 1163
imp 1164 89
* 1 1161
+ 1166 127
= 17 1167
imp 1168 89
all 1169
imp 1170 89
imp 1171 89
imp 1165 1172
imp 1173 89
imp 1174 89
imp 1158 1175
imp 1176 89
imp 1177 89
imp 350 1178
imp 1179 89
imp 1180 89
all 1181
imp 1182 89
imp 1183 89
all 1184
imp 1185 89
* 59 0
= 1187 17
imp 1188 89
imp 499 1189
imp 1190 89
imp 1191 89
imp 1186 1192
imp 1193 89
imp 1194 89
imp 1151 1195
imp 1196 89
imp 1197 89
imp 1119 1198
imp 1199 89
imp 1200 89
all 1201
imp 1202 89
imp 1203 89
all 1204
imp 1205 89
imp 1206 89
all 1207
imp 1208 89
imp 1209 89
all 1210
imp 1211 89
imp 204 1212
imp 1213 89
imp 1117 1214
imp 1215 89
imp 186 1216
all 1217
all 1218
= 169 0
imp 1220 89
all 1221
imp 1222 89
imp 1223 390
all 1224
all 1225
imp 350 89
imp 1226 1227
imp 1228 89
imp 1229 89
imp 350 1230
imp 1231 89
imp 1232 89
all 1233
imp 1234 89
imp 1235 89
all 1236
imp 1237 89
= 231 17
imp 1239 89
all 1240
imp 1241 89
= 231 5
imp 1243 89
all 1244
imp 1245 89
= 231 69
imp 1247 89
all 1248
imp 1249 89
imp 1246 1250
imp 1242 1251
all 1252
all 1253
* 112 1
= 1255 17
imp 1256 89
all 1257
imp 1258 89
= 1255 69
imp 1260 89
all 1261
imp 1262 89
imp 1259 1263
all 1264
all 1265
all 1266
imp 173 108
all 1268
all 1269
= 25 69
imp 1271 89
all 1272
imp 1273 89
imp 1246 1274
all 1275
all 1276
= 8 112
imp 1278 89
all 1279
imp 1280 89
= 59 17
imp 1282 89
all 1283
imp 1284 89
imp 1281 1285
imp 1246 1286
all 1287
imp 121 89
imp 1288 1289
imp 1290 89
imp 1291 89
imp 1246 1292
imp 1293 89
imp 1294 89
all 1295
imp 1296 89
all 1297
all 1298
= 7 256
imp 1300 89
all 1301
imp 1302 89
* 256 1
+ 1304 5
= 1305 17
imp 1306 89
all 1307
imp 1308 89
imp 1309 89
imp 1303 1310
imp 1311 89
imp 1312 89
all 1313
imp 1314 89
all 1315
all 1316
* 357 1
+ 1318 5
= 1319 127
imp 1320 89
all 1321
imp 1322 89
imp 1323 89
imp 361 1324
imp 1325 89
imp 1326 370
all 1327
all 1328
all 1329
all 1330
imp 370 89
all 1332
imp 1333 89
all 1334
all 1335
all 1336
imp 1246 197
all 1338
* 5 5
* 5 1340
s 1341
= 58 1342
imp 1343 89
all 1344
imp 1345 89
imp 1246 1346
all 1347
* 712 59
* 148 70
= 1349 1350
all 1351
all 1352
all 1353
all 1354
= 231 127
imp 1356 89
all 1357
imp 1358 89
= 8 127
imp 1360 89
all 1361
imp 1362 89
= 59 263
imp 1364 89
all 1365
imp 1366 89
imp 1363 1367
imp 1246 1368
all 1369
= 7 17
imp 1371 89
all 1372
imp 1373 89
* 168 263
s 1375
* 1376 5
* 256 263
s 1378
* 1379 1
s 1380
= 1377 1381
imp 1382 89
all 1383
imp 1384 89
imp 1385 89
all 1386
imp 1387 89
imp 1374 1388
imp 1105 1389
imp 1370 1390
imp 1359 1391
all 1392
all 1393
all 1394
all 1395
s 70
* 5 1397
+ 1398 1
* 17 1399
s 1400
s 69
* 1402 1397
= 1401 1403
all 1404
all 1405
all 1406
= 59 112
imp 1408 89
all 1409
imp 1410 89
imp 204 1411
imp 1246 1412
all 1413
= 7 112
imp 1415 89
all 1416
imp 1417 89
* 6 127
s 1419
* 1420 1
* 258 17
s 1422
= 1421 1423
imp 1424 89
all 1425
imp 1426 89
imp 1418 1427
all 1428
imp 1429 89
all 1430
imp 1431 89
imp 1414 1432
imp 1242 1433
all 1434
all 1435
s 1304
+ 712 5
* 1437 1438
+ 17 1439
* 1 1438
+ 1441 17
* 1442 256
+ 1443 5
= 1440 1444
all 1445
all 1446
all 1447
all 1448
* 258 1
= 1450 5
imp 1451 89
all 1452
imp 1453 89
+ 263 5
= 1455 265
imp 1456 89
all 1457
imp 1458 89
imp 1459 89
imp 262 1460
imp 1461 89
imp 1454 1462
imp 272 1463
all 1464
all 1465
all 1466
all 1467
all 1468
= 231 112
imp 1470 89
all 1471
imp 1472 89
= 59 127
imp 1474 89
all 1475
imp 1476 89
imp 1281 1477
imp 1246 1478
all 1479
= 5 265
imp 1481 89
all 1482
imp 1483 89
imp 1484 89
imp 262 1485
imp 1486 89
= 169 263
imp 1488 89
all 1489
imp 1490 89
* 168 471
s 1492
= 7 1493
imp 1494 89
all 1495
imp 1496 89
* 1 1493
+ 1498 5
= 310 1499
imp 1500 89
all 1501
imp 1502 89
imp 1503 89
imp 1497 1504
imp 1505 89
= 112 1499
imp 1507 89
all 1508
imp 1509 89
imp 1510 89
imp 1497 1511
imp 1512 89
imp 1506 1513
imp 1491 1514
all 1515
all 1516
imp 1517 89
imp 1487 1518
imp 1519 89
imp 1520 89
all 1521
imp 1522 89
imp 1281 1523
imp 1480 1524
imp 1473 1525
all 1526
all 1527
all 1528
all 1529
imp 370 1363
all 1531
all 1532
all 1533
all 1534
imp 200 1374
all 1536
all 1537
= 434 394
imp 1539 89
all 1540
imp 1541 89
* 433 5
+ 1543 112
= 1544 263
* 433 1
+ 1546 17
= 1547 263
imp 1548 204
imp 1545 1549
imp 1542 1550
all 1551
all 1552
all 1553
all 1554
all 1555
all 1556
= 169 256
imp 1558 89
all 1559
imp 1560 89
+ 1304 17
= 1562 127
imp 1563 89
all 1564
imp 1565 89
imp 1566 89
imp 1561 1567
imp 1568 89
= 1305 127
imp 1570 89
all 1571
imp 1572 89
imp 1573 89
imp 1303 1574
imp 1575 89
imp 1576 104
imp 1569 1577
all 1578
all 1579
all 1580
all 1581
imp 370 1326
all 1583
all 1584
all 1585
all 1586
= 7 258
imp 1588 89
all 1589
imp 1590 89
+ 264 5
= 263 1592
imp 1593 89
all 1594
imp 1595 89
imp 1596 89
imp 1591 1597
imp 1598 89
imp 1599 104
imp 272 1600
all 1601
all 1602
all 1603
all 1604
all 1605
= 128 5
imp 1607 89
all 1608
imp 1609 89
* 168 127
s 1611
= 7 1612
imp 1613 89
all 1614
imp 1615 89
* 1 1612
+ 1617 5
= 112 1618
imp 1619 89
all 1620
imp 1621 89
imp 1622 89
imp 1616 1623
imp 1624 89
imp 1506 1625
imp 1491 1626
all 1627
all 1628
imp 1629 89
all 1630
imp 1631 89
imp 1610 1632
imp 1288 1633
imp 1246 1634
all 1635
all 1636
all 1637
all 1638
s 1543
= 273 1640
imp 1641 89
all 1642
imp 1643 89
* 1 1640
+ 1645 112
= 17 1646
imp 1647 89
all 1648
imp 1649 89
imp 1650 89
imp 1644 1651
imp 1652 89
= 169 471
imp 1654 89
all 1655
imp 1656 89
* 168 310
s 1658
= 7 1659
imp 1660 89
all 1661
imp 1662 89
* 1 1659
+ 1664 5
= 274 1665
imp 1666 89
all 1667
imp 1668 89
imp 1669 89
imp 1663 1670
imp 1671 89
imp 1672 370
imp 1657 1673
all 1674
all 1675
imp 1676 89
imp 1653 1677
imp 1678 89
imp 1679 89
all 1680
imp 1681 89
imp 1682 89
all 1683
imp 1684 89
all 1685
all 1686
all 1687
all 1688
* 168 274
s 1690
= 7 1691
imp 1692 89
all 1693
imp 1694 89
* 1 1691
+ 1696 5
= 291 1697
imp 1698 89
all 1699
imp 1700 89
imp 1701 89
imp 1695 1702
imp 1703 89
imp 1704 1506
imp 1491 1705
all 1706
all 1707
= 169 112
imp 1709 89
all 1710
imp 1711 89
= 263 1618
imp 1713 89
all 1714
imp 1715 89
imp 1716 89
imp 1616 1717
imp 1718 89
imp 1719 1506
imp 1712 1720
imp 1708 1721
all 1722
all 1723
all 1724
all 1725
all 1726
all 1727
all 1728
imp 1657 390
all 1730
all 1731
imp 1653 89
imp 1732 1733
imp 1734 89
imp 1735 89
imp 350 1736
imp 1737 89
imp 1738 89
all 1739
imp 1740 89
imp 1741 89
all 1742
imp 1743 89
= 169 472
imp 1745 89
all 1746
imp 1747 89
imp 1748 390
all 1749
all 1750
* 433 112
s 1752
+ 1753 1
s 433
* 1755 5
s 1756
= 1754 1757
imp 1758 89
all 1759
imp 1760 89
* 1 1757
+ 1762 1752
= 17 1763
imp 1764 89
all 1765
imp 1766 89
imp 1767 89
imp 1761 1768
imp 1769 89
imp 1770 89
imp 1751 1771
imp 1772 89
imp 1773 89
imp 350 1774
imp 1775 89
imp 1776 89
all 1777
imp 1778 89
imp 1779 89
all 1780
imp 1781 89
imp 1744 1782
all 1783
all 1784
imp 1744 89
all 1786
imp 1787 89
all 1788
+ 263 112
= 1790 471
= 169 333
imp 1792 89
all 1793
imp 1794 89
imp 1795 390
all 1796
all 1797
s 291
* 1799 5
s 1800
= 395 1801
imp 1802 89
all 1803
imp 1804 89
* 1 1801
+ 1806 263
= 17 1807
imp 1808 89
all 1809
imp 1810 89
imp 1811 89
imp 1805 1812
imp 1813 89
imp 1814 89
imp 1798 1815
imp 1816 89
imp 1817 89
imp 350 1818
imp 1819 89
imp 1820 89
all 1821
imp 1822 89
imp 1823 89
all 1824
imp 1825 89
= 434 277
imp 1827 89
all 1828
imp 1829 89
+ 282 127
= 17 1831
imp 1832 89
all 1833
imp 1834 89
imp 1835 89
imp 1830 1836
imp 1837 89
imp 1838 89
imp 1127 1839
imp 1840 89
imp 1841 89
imp 350 1842
imp 1843 89
imp 1844 89
all 1845
imp 1846 89
imp 1847 89
all 1848
imp 1849 89
* 59 127
= 1851 17
+ 1159 1
= 1853 471
imp 1854 89
all 1855
imp 1856 89
imp 1857 320
+ 471 1
= 1859 310
imp 1860 89
all 1861
imp 1862 89
+ 291 112
= 1864 1120
imp 975 390
all 1866
all 1867
= 395 996
imp 1869 89
all 1870
imp 1871 89
+ 1001 263
= 17 1873
imp 1874 89
all 1875
imp 1876 89
imp 1877 89
imp 1872 1878
imp 1879 89
imp 1880 89
imp 1868 1881
imp 1882 89
imp 1883 89
imp 350 1884
imp 1885 89
imp 1886 89
all 1887
imp 1888 89
imp 1889 89
all 1890
imp 1891 89
= 169 435
imp 1893 89
all 1894
imp 1895 89
imp 1896 390
all 1897
all 1898
s 837
* 1900 5
s 1901
= 434 1902
imp 1903 89
all 1904
imp 1905 89
* 1 1902
+ 1907 127
= 17 1908
imp 1909 89
all 1910
imp 1911 89
imp 1912 89
imp 1906 1913
imp 1914 89
imp 1915 89
imp 1899 1916
imp 1917 89
imp 1918 89
imp 350 1919
imp 1920 89
imp 1921 89
all 1922
imp 1923 89
imp 1924 89
all 1925
imp 1926 89
* 59 274
= 1928 17
imp 1929 89
imp 499 1930
imp 1931 89
imp 1932 89
imp 1927 1933
imp 1934 89
imp 1935 89
imp 1892 1936
imp 1937 89
imp 1938 89
imp 1865 1939
imp 1940 89
imp 1941 89
all 1942
imp 1943 89
imp 1944 89
all 1945
imp 1946 89
imp 1947 89
all 1948
imp 1949 89
imp 1950 89
all 1951
imp 1952 89
imp 1863 1953
imp 1954 89
imp 1858 1955
imp 1956 89
imp 1852 1957
imp 499 1958
imp 1850 1959
imp 1826 1960
imp 1791 1961
all 1962
all 1963
all 1964
all 1965
all 1966
all 1967
all 1968
= 51 0
imp 255 1970
+ 0 112
= 1972 127
= 395 1161
imp 1974 89
all 1975
imp 1976 89
+ 1166 263
= 17 1978
imp 1979 89
all 1980
imp 1981 89
imp 1982 89
imp 1977 1983
imp 1984 89
imp 1985 89
imp 1158 1986
imp 1987 89
imp 1988 89
imp 350 1989
imp 1990 89
imp 1991 89
all 1992
imp 1993 89
imp 1994 89
all 1995
imp 1996 89
= 434 238
imp 1998 89
all 1999
imp 2000 89
+ 243 127
= 17 2002
imp 2003 89
all 2004
imp 2005 89
imp 2006 89
imp 2001 2007
imp 2008 89
imp 2009 89
imp 1226 2010
imp 2011 89
imp 2012 89
imp 350 2013
imp 2014 89
imp 2015 89
all 2016
imp 2017 89
imp 2018 89
all 2019
imp 2020 89
* 59 51
= 2022 17
imp 2023 89
imp 499 2024
imp 2025 89
imp 2026 89
imp 2021 2027
imp 2028 89
imp 2029 89
imp 1997 2030
imp 2031 89
imp 2032 89
imp 1973 2033
imp 2034 89
imp 2035 89
all 2036
imp 2037 89
imp 2038 89
all 2039
imp 2040 89
imp 2041 89
all 2042
imp 2043 89
imp 2044 89
all 2045
imp 2046 89
imp 97 2047
imp 2048 89
imp 1971 2049
imp 2050 89
all 2051
imp 186 89
imp 2053 204
all 2054
all 2055
= 273 238
imp 2057 89
all 2058
imp 2059 89
+ 243 112
= 17 2061
imp 2062 89
all 2063
imp 2064 89
imp 2065 89
imp 2060 2066
imp 2067 89
imp 2068 89
imp 1226 2069
imp 2070 89
imp 2071 89
imp 350 2072
imp 2073 89
imp 2074 89
all 2075
imp 2076 89
imp 2077 89
all 2078
imp 2079 89
= 1 51
imp 2080 2081
all 2082
= 273 1757
imp 2084 89
all 2085
imp 2086 89
+ 1762 112
= 17 2088
imp 2089 89
all 2090
imp 2091 89
imp 2092 89
imp 2087 2093
imp 2094 89
imp 2095 89
imp 1751 2096
imp 2097 89
imp 2098 89
imp 350 2099
imp 2100 89
imp 2101 89
all 2102
imp 2103 89
imp 2104 89
all 2105
imp 2106 89
= 169 310
imp 2108 89
all 2109
imp 2110 89
imp 2111 390
all 2112
all 2113
* 394 5
s 2115
= 273 2116
imp 2117 89
all 2118
imp 2119 89
* 1 2116
+ 2121 112
= 17 2122
imp 2123 89
all 2124
imp 2125 89
imp 2126 89
imp 2120 2127
imp 2128 89
imp 2129 89
imp 2114 2130
imp 2131 89
imp 2132 89
imp 350 2133
imp 2134 89
imp 2135 89
all 2136
imp 2137 89
imp 2138 89
all 2139
imp 2140 89
* 168 1
= 5 2142
imp 2143 89
imp 2141 2144
imp 2145 89
imp 2146 89
all 2147
imp 2148 89
imp 2107 2149
all 2150
all 2151
= 434 2116
imp 2153 89
all 2154
imp 2155 89
+ 2121 127
= 17 2157
imp 2158 89
all 2159
imp 2160 89
imp 2161 89
imp 2156 2162
imp 2163 89
imp 2164 89
imp 2114 2165
imp 2166 89
imp 2167 89
imp 350 2168
imp 2169 89
imp 2170 89
all 2171
imp 2172 89
imp 2173 89
all 2174
imp 2175 89
imp 2141 104
imp 2176 2177
all 2178
all 2179
all 2180
imp 499 1852
imp 1850 2182
imp 1826 2183
imp 1791 2184
imp 1957 2185
all 2186
all 2187
all 2188
all 2189
all 2190
all 2191
all 2192
+ 256 17
= 2194 127
= 395 127
imp 2196 89
all 2197
imp 2198 89
= 5 0
imp 2199 2200
= 128 263
imp 2202 89
all 2203
imp 2204 89
+ 310 112
= 2206 274
= 169 837
imp 2208 89
all 2209
imp 2210 89
imp 2211 390
all 2212
all 2213
s 1120
* 2215 5
s 2216
= 434 2217
imp 2218 89
all 2219
imp 2220 89
* 1 2217
+ 2222 127
= 17 2223
imp 2224 89
all 2225
imp 2226 89
imp 2227 89
imp 2221 2228
imp 2229 89
imp 2230 89
imp 2214 2231
imp 2232 89
imp 2233 89
imp 350 2234
imp 2235 89
imp 2236 89
all 2237
imp 2238 89
imp 2239 89
all 2240
imp 2241 89
* 59 263
= 2243 17
imp 2244 89
imp 499 2245
imp 2246 89
imp 2247 89
imp 2242 2248
imp 2249 89
imp 2250 89
imp 577 2251
imp 2252 89
imp 2253 89
imp 2207 2254
imp 2255 89
imp 2256 89
all 2257
imp 2258 89
imp 2259 89
all 2260
imp 2261 89
imp 2262 89
all 2263
imp 2264 89
imp 2265 89
all 2266
imp 2267 89
imp 2205 2268
imp 2269 89
imp 2201 2270
imp 2271 89
= 395 433
imp 2273 89
all 2274
imp 2275 89
imp 2276 191
= 434 263
imp 2278 89
all 2279
imp 2280 89
+ 1159 112
= 2282 274
= 169 1900
imp 2284 89
all 2285
imp 2286 89
imp 2287 390
all 2288
all 2289
s 2215
* 2291 5
s 2292
= 434 2293
imp 2294 89
all 2295
imp 2296 89
* 1 2293
+ 2298 127
= 17 2299
imp 2300 89
all 2301
imp 2302 89
imp 2303 89
imp 2297 2304
imp 2305 89
imp 2306 89
imp 2290 2307
imp 2308 89
imp 2309 89
imp 350 2310
imp 2311 89
imp 2312 89
all 2313
imp 2314 89
imp 2315 89
all 2316
imp 2317 89
imp 1852 89
imp 499 2319
imp 2320 89
imp 2321 89
imp 2318 2322
imp 2323 89
imp 2324 89
imp 577 2325
imp 2326 89
imp 2327 89
imp 2283 2328
imp 2329 89
imp 2330 89
all 2331
imp 2332 89
imp 2333 89
all 2334
imp 2335 89
imp 2336 89
all 2337
imp 2338 89
imp 2339 89
all 2340
imp 2341 89
imp 2281 2342
imp 2343 89
imp 2277 2344
imp 2345 89
s 394
+ 2347 1
= 2348 433
imp 2349 89
all 2350
imp 2351 89
imp 2352 216
= 2282 275
= 169 848
imp 2355 89
all 2356
imp 2357 89
imp 2358 390
all 2359
all 2360
s 550
* 2362 5
s 2363
= 395 2364
imp 2365 89
all 2366
imp 2367 89
* 1 2364
+ 2369 263
= 17 2370
imp 2371 89
all 2372
imp 2373 89
imp 2374 89
imp 2368 2375
imp 2376 89
imp 2377 89
imp 2361 2378
imp 2379 89
imp 2380 89
imp 350 2381
imp 2382 89
imp 2383 89
all 2384
imp 2385 89
imp 2386 89
all 2387
imp 2388 89
+ 263 127
* 59 2390
= 2391 17
imp 2392 89
imp 499 2393
imp 2394 89
imp 2395 89
imp 2318 2396
imp 2397 89
imp 2398 89
imp 2389 2399
imp 2400 89
imp 2401 89
imp 2354 2402
imp 2403 89
imp 2404 89
all 2405
imp 2406 89
imp 2407 89
all 2408
imp 2409 89
imp 2410 89
all 2411
imp 2412 89
imp 2413 89
all 2414
imp 2415 89
imp 1542 2416
imp 2417 89
imp 2353 2418
imp 2419 89
imp 2346 2420
imp 2272 2421
imp 2195 2422
all 2423
all 2424
all 2425
all 2426
all 2427
imp 1744 1246
all 2429
all 2430
= 273 17
imp 2432 89
all 2433
imp 2434 89
imp 2435 191
imp 1850 2322
imp 2437 89
imp 2438 89
imp 1826 2439
imp 2440 89
imp 2441 89
imp 1791 2442
imp 2443 89
imp 2444 89
all 2445
imp 2446 89
imp 2447 89
all 2448
imp 2449 89
imp 2450 89
all 2451
imp 2452 89
imp 2453 89
all 2454
imp 2455 89
imp 1105 2456
imp 2457 89
imp 2436 2458
imp 2459 89
imp 2460 191
imp 2435 2461
all 2462
all 2463
all 2464
= 434 112
imp 2466 89
all 2467
imp 2468 89
imp 2469 2200
= 113 127
imp 2471 89
all 2472
imp 2473 89
+ 471 112
= 2475 310
= 395 2217
imp 2477 89
all 2478
imp 2479 89
+ 2222 263
= 17 2481
imp 2482 89
all 2483
imp 2484 89
imp 2485 89
imp 2480 2486
imp 2487 89
imp 2488 89
imp 2214 2489
imp 2490 89
imp 2491 89
imp 350 2492
imp 2493 89
imp 2494 89
all 2495
imp 2496 89
imp 2497 89
all 2498
imp 2499 89
= 434 1801
imp 2501 89
all 2502
imp 2503 89
+ 1806 127
= 17 2505
imp 2506 89
all 2507
imp 2508 89
imp 2509 89
imp 2504 2510
imp 2511 89
imp 2512 89
imp 1798 2513
imp 2514 89
imp 2515 89
imp 350 2516
imp 2517 89
imp 2518 89
all 2519
imp 2520 89
imp 2521 89
all 2522
imp 2523 89
imp 2524 2248
imp 2525 89
imp 2526 89
imp 2500 2527
imp 2528 89
imp 2529 89
imp 2476 2530
imp 2531 89
imp 2532 89
all 2533
imp 2534 89
imp 2535 89
all 2536
imp 2537 89
imp 2538 89
all 2539
imp 2540 89
imp 2541 89
all 2542
imp 2543 89
imp 2474 2544
imp 2545 89
imp 2470 2546
imp 2547 89
imp 2469 191
imp 2524 2322
imp 2550 89
imp 2551 89
imp 2500 2552
imp 2553 89
imp 2554 89
imp 2476 2555
imp 2556 89
imp 2557 89
all 2558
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
imp 2474 2569
imp 2570 89
imp 2549 2571
imp 2572 89
imp 2573 104
imp 2548 2574
all 2575
all 2576
all 2577
all 2578
imp 180 1970
= 1118 127
imp 1186 2027
imp 2582 89
imp 2583 89
imp 1997 2584
imp 2585 89
imp 2586 89
imp 2581 2587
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
imp 92 2601
imp 2602 89
imp 2580 2603
imp 2604 89
all 2605
= 434 256
imp 2607 89
all 2608
imp 2609 89
imp 2610 191
= 273 127
imp 2612 89
all 2613
imp 2614 89
+ 472 112
= 2616 310
= 169 550
imp 2618 89
all 2619
imp 2620 89
imp 2621 390
all 2622
all 2623
s 1799
* 2625 5
s 2626
= 434 2627
imp 2628 89
all 2629
imp 2630 89
* 1 2627
+ 2632 127
= 17 2633
imp 2634 89
all 2635
imp 2636 89
imp 2637 89
imp 2631 2638
imp 2639 89
imp 2640 89
imp 2624 2641
imp 2642 89
imp 2643 89
imp 350 2644
imp 2645 89
imp 2646 89
all 2647
imp 2648 89
imp 2649 89
all 2650
imp 2651 89
imp 2652 2322
imp 2653 89
imp 2654 89
imp 2500 2655
imp 2656 89
imp 2657 89
imp 2617 2658
imp 2659 89
imp 2660 89
all 2661
imp 2662 89
imp 2663 89
all 2664
imp 2665 89
imp 2666 89
all 2667
imp 2668 89
imp 2669 89
all 2670
imp 2671 89
imp 2615 2672
imp 2673 89
imp 2611 2674
imp 2675 89
+ 1755 1
= 2677 256
imp 2678 89
all 2679
imp 2680 89
imp 2681 216
= 273 433
imp 2683 89
all 2684
imp 2685 89
= 2616 1159
= 395 2293
imp 2688 89
all 2689
imp 2690 89
+ 2298 263
= 17 2692
imp 2693 89
all 2694
imp 2695 89
imp 2696 89
imp 2691 2697
imp 2698 89
imp 2699 89
imp 2290 2700
imp 2701 89
imp 2702 89
imp 350 2703
imp 2704 89
imp 2705 89
all 2706
imp 2707 89
imp 2708 89
all 2709
imp 2710 89
imp 2652 2396
imp 2712 89
imp 2713 89
imp 2711 2714
imp 2715 89
imp 2716 89
imp 2687 2717
imp 2718 89
imp 2719 89
all 2720
imp 2721 89
imp 2722 89
all 2723
imp 2724 89
imp 2725 89
all 2726
imp 2727 89
imp 2728 89
all 2729
imp 2730 89
imp 2686 2731
imp 2732 89
imp 2682 2733
imp 2734 89
imp 2676 2735
imp 2548 2736
all 2737
all 2738
all 2739
all 2740
imp 2460 89
all 2742
imp 2743 89
all 2744
all 2745
* 5 263
s 2747
+ 2748 1
= 2749 376
imp 2750 89
all 2751
imp 2752 89
+ 381 2747
= 127 2754
imp 2755 89
all 2756
imp 2757 89
imp 2758 89
imp 2753 2759
imp 2760 89
imp 370 2761
imp 1223 2762
all 2763
all 2764
imp 2765 1227
imp 2766 89
imp 2767 89
imp 350 2768
imp 2769 89
imp 2770 89
all 2771
imp 2772 89
imp 2773 89
all 2774
imp 2775 89
all 2776
* 5 310
s 2778
+ 2779 1
= 2780 376
imp 2781 89
all 2782
imp 2783 89
+ 381 2778
= 127 2785
imp 2786 89
all 2787
imp 2788 89
imp 2789 89
imp 2784 2790
imp 2791 89
imp 370 2792
imp 1657 2793
all 2794
all 2795
imp 2796 1733
imp 2797 89
imp 2798 89
imp 350 2799
imp 2800 89
imp 2801 89
all 2802
imp 2803 89
imp 2804 89
all 2805
imp 2806 89
imp 1748 2793
all 2808
all 2809
* 112 263
s 2811
+ 2812 1
= 2813 1757
imp 2814 89
all 2815
imp 2816 89
+ 1762 2811
= 17 2818
imp 2819 89
all 2820
imp 2821 89
imp 2822 89
imp 2817 2823
imp 2824 89
imp 2825 89
imp 2810 2826
imp 2827 89
imp 2828 89
imp 350 2829
imp 2830 89
imp 2831 89
all 2832
imp 2833 89
imp 2834 89
all 2835
imp 2836 89
imp 2807 2837
all 2838
all 2839
all 2840
imp 2807 89
all 2842
imp 2843 89
all 2844
all 2845
+ 112 17
s 2847
+ 2848 1
= 2849 263
imp 2850 89
all 2851
imp 2852 89
= 304 1120
imp 2854 89
all 2855
imp 2856 89
= 311 291
imp 2857 2858
+ 1120 1
= 2860 274
imp 2861 89
all 2862
imp 2863 89
imp 2864 320
imp 2865 89
imp 2859 2866
imp 2867 89
+ 2215 1
= 2869 274
imp 2870 89
all 2871
imp 2872 89
imp 2873 331
= 334 299
= 169 305
imp 2876 89
all 2877
imp 2878 89
imp 2879 390
all 2880
all 2881
s 425
* 2883 5
s 2884
= 395 2885
imp 2886 89
all 2887
imp 2888 89
* 1 2885
+ 2890 263
= 17 2891
imp 2892 89
all 2893
imp 2894 89
imp 2895 89
imp 2889 2896
imp 2897 89
imp 2898 89
imp 2882 2899
imp 2900 89
imp 2901 89
imp 350 2902
imp 2903 89
imp 2904 89
all 2905
imp 2906 89
imp 2907 89
all 2908
imp 2909 89
imp 2910 508
imp 2911 89
imp 2912 89
imp 2875 2913
imp 2914 89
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
imp 2857 2927
imp 2928 89
imp 2874 2929
imp 2930 89
= 395 310
imp 2932 89
all 2933
imp 2934 89
imp 2935 534
+ 310 1
= 2937 263
imp 2938 89
all 2939
imp 2940 89
+ 1120 112
= 2942 274
imp 1868 1010
imp 2944 89
imp 2945 89
imp 350 2946
imp 2947 89
imp 2948 89
all 2949
imp 2950 89
imp 2951 89
all 2952
imp 2953 89
imp 2954 619
imp 2955 89
imp 2956 89
imp 577 2957
imp 2958 89
imp 2959 89
imp 2943 2960
imp 2961 89
imp 2962 89
all 2963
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
imp 2941 2974
imp 2975 89
imp 2936 2976
imp 2977 89
* 5 299
s 2979
+ 2980 1
= 2981 376
imp 2982 89
all 2983
imp 2984 89
+ 381 2979
= 127 2986
imp 2987 89
all 2988
imp 2989 89
imp 2990 89
imp 2985 2991
imp 2992 89
imp 370 2993
imp 1795 2994
all 2995
all 2996
imp 2997 2513
imp 2998 89
imp 2999 89
imp 350 3000
imp 3001 89
imp 3002 89
all 3003
imp 3004 89
imp 3005 89
all 3006
imp 3007 89
* 275 333
s 3009
= 7 3010
imp 3011 89
all 3012
imp 3013 89
* 1 3010
+ 3015 5
= 837 3016
imp 3017 89
all 3018
imp 3019 89
imp 3020 89
imp 3014 3021
imp 3022 89
imp 3023 716
imp 3024 89
imp 3025 89
imp 3008 3026
imp 3027 89
imp 3028 89
imp 2978 3029
imp 3030 89
imp 3031 89
imp 2931 3032
imp 3033 89
imp 3034 89
imp 2868 3035
imp 3036 89
imp 3037 89
all 3038
imp 3039 89
imp 3040 89
all 3041
imp 3042 89
imp 3043 89
all 3044
imp 3045 89
imp 3046 89
all 3047
imp 3048 89
imp 3049 89
all 3050
imp 3051 89
imp 2853 3052
imp 2853 89
imp 3054 191
imp 3055 89
imp 3053 3056
imp 3057 89
imp 3058 89
all 3059
imp 3060 89
all 3061
all 3062
all 3063
all 3064
all 3065
all 3066
= 7 471
imp 3068 89
all 3069
imp 3070 89
+ 112 291
s 3072
+ 3073 1
= 3074 333
imp 3075 89
all 3076
imp 3077 89
= 304 425
imp 3079 89
all 3080
imp 3081 89
= 311 667
imp 3082 3083
+ 425 1
= 3085 274
imp 3086 89
all 3087
imp 3088 89
imp 3089 320
imp 3090 89
imp 3084 3091
imp 3092 89
+ 2883 1
= 3094 274
imp 3095 89
all 3096
imp 3097 89
imp 3098 331
= 334 585
= 169 396
imp 3101 89
all 3102
imp 3103 89
imp 3104 390
all 3105
all 3106
v n22
s 3108
* 3109 5
s 3110
= 395 3111
imp 3112 89
all 3113
imp 3114 89
* 1 3111
+ 3116 263
= 17 3117
imp 3118 89
all 3119
imp 3120 89
imp 3121 89
imp 3115 3122
imp 3123 89
imp 3124 89
imp 3107 3125
imp 3126 89
imp 3127 89
imp 350 3128
imp 3129 89
imp 3130 89
all 3131
imp 3132 89
imp 3133 89
all 3134
imp 3135 89
imp 3136 508
imp 3137 89
imp 3138 89
imp 3100 3139
imp 3140 89
imp 3141 89
all 3142
imp 3143 89
imp 3144 89
all 3145
imp 3146 89
imp 3147 89
all 3148
imp 3149 89
imp 3150 89
all 3151
imp 3152 89
imp 3082 3153
imp 3154 89
imp 3099 3155
imp 3156 89
= 395 435
imp 3158 89
all 3159
imp 3160 89
imp 3161 534
+ 435 1
= 3163 263
imp 3164 89
all 3165
imp 3166 89
+ 312 112
= 3168 274
= 169 3108
imp 3170 89
all 3171
imp 3172 89
imp 3173 390
all 3174
all 3175
s 702
* 3177 5
s 3178
= 434 3179
imp 3180 89
all 3181
imp 3182 89
* 1 3179
+ 3184 127
= 17 3185
imp 3186 89
all 3187
imp 3188 89
imp 3189 89
imp 3183 3190
imp 3191 89
imp 3192 89
imp 3176 3193
imp 3194 89
imp 3195 89
imp 350 3196
imp 3197 89
imp 3198 89
all 3199
imp 3200 89
imp 3201 89
all 3202
imp 3203 89
imp 3204 619
imp 3205 89
imp 3206 89
imp 577 3207
imp 3208 89
imp 3209 89
imp 3169 3210
imp 3211 89
imp 3212 89
all 3213
imp 3214 89
imp 3215 89
all 3216
imp 3217 89
imp 3218 89
all 3219
imp 3220 89
imp 3221 89
all 3222
imp 3223 89
imp 3167 3224
imp 3225 89
imp 3162 3226
imp 3227 89
* 5 585
s 3229
+ 3230 1
= 3231 376
imp 3232 89
all 3233
imp 3234 89
+ 381 3229
= 127 3236
imp 3237 89
all 3238
imp 3239 89
imp 3240 89
imp 3235 3241
imp 3242 89
imp 370 3243
imp 2879 3244
all 3245
all 3246
= 434 2885
imp 3248 89
all 3249
imp 3250 89
+ 2890 127
= 17 3252
imp 3253 89
all 3254
imp 3255 89
imp 3256 89
imp 3251 3257
imp 3258 89
imp 3259 89
imp 3247 3260
imp 3261 89
imp 3262 89
imp 350 3263
imp 3264 89
imp 3265 89
all 3266
imp 3267 89
imp 3268 89
all 3269
imp 3270 89
* 275 312
s 3272
= 7 3273
imp 3274 89
all 3275
imp 3276 89
* 1 3273
+ 3278 5
= 305 3279
imp 3280 89
all 3281
imp 3282 89
imp 3283 89
imp 3277 3284
imp 3285 89
imp 3286 716
imp 3287 89
imp 3288 89
imp 3271 3289
imp 3290 89
imp 3291 89
imp 3228 3292
imp 3293 89
imp 3294 89
imp 3157 3295
imp 3296 89
imp 3297 89
imp 3093 3298
imp 3299 89
imp 3300 89
all 3301
imp 3302 89
imp 3303 89
all 3304
imp 3305 89
imp 3306 89
all 3307
imp 3308 89
imp 3309 89
all 3310
imp 3311 89
imp 3312 89
all 3313
imp 3314 89
imp 3078 3315
imp 3078 89
imp 3317 191
imp 3318 89
imp 3316 3319
imp 3320 89
imp 3321 770
imp 3322 89
imp 3323 89
imp 272 3324
imp 3325 89
imp 3326 89
all 3327
imp 3328 89
imp 3329 89
all 3330
imp 3331 89
imp 3071 3332
all 3333
imp 3334 89
imp 2164 3335
imp 3336 89
imp 3337 89
imp 251 3338
imp 3339 89
imp 3340 89
all 3341
imp 3342 89
imp 3343 89
all 3344
imp 3345 89
+ 112 127
s 3347
+ 3348 1
= 3349 471
imp 3350 89
all 3351
imp 3352 89
= 304 333
imp 3354 89
all 3355
imp 3356 89
= 311 1120
imp 3357 3358
= 906 274
imp 3360 89
all 3361
imp 3362 89
imp 3363 320
imp 3364 89
imp 3359 3365
imp 3366 89
+ 550 1
= 3368 274
imp 3369 89
all 3370
imp 3371 89
imp 3372 331
= 334 435
= 395 922
imp 3375 89
all 3376
imp 3377 89
+ 927 263
= 17 3379
imp 3380 89
all 3381
imp 3382 89
imp 3383 89
imp 3378 3384
imp 3385 89
imp 3386 89
imp 919 3387
imp 3388 89
imp 3389 89
imp 350 3390
imp 3391 89
imp 3392 89
all 3393
imp 3394 89
imp 3395 89
all 3396
imp 3397 89
imp 3398 508
imp 3399 89
imp 3400 89
imp 3374 3401
imp 3402 89
imp 3403 89
all 3404
imp 3405 89
imp 3406 89
all 3407
imp 3408 89
imp 3409 89
all 3410
imp 3411 89
imp 3412 89
all 3413
imp 3414 89
imp 3357 3415
imp 3416 89
imp 3373 3417
imp 3418 89
= 395 291
imp 3420 89
all 3421
imp 3422 89
imp 3423 534
+ 291 1
= 3425 263
imp 3426 89
all 3427
imp 3428 89
+ 837 112
= 3430 274
imp 647 390
all 3432
all 3433
imp 3434 684
imp 3435 89
imp 3436 89
imp 350 3437
imp 3438 89
imp 3439 89
all 3440
imp 3441 89
imp 3442 89
all 3443
imp 3444 89
imp 3445 619
imp 3446 89
imp 3447 89
imp 577 3448
imp 3449 89
imp 3450 89
imp 3431 3451
imp 3452 89
imp 3453 89
all 3454
imp 3455 89
imp 3456 89
all 3457
imp 3458 89
imp 3459 89
all 3460
imp 3461 89
imp 3462 89
all 3463
imp 3464 89
imp 3429 3465
imp 3466 89
imp 3424 3467
imp 3468 89
* 5 435
s 3470
+ 3471 1
= 3472 376
imp 3473 89
all 3474
imp 3475 89
+ 381 3470
= 127 3477
imp 3478 89
all 3479
imp 3480 89
imp 3481 89
imp 3476 3482
imp 3483 89
imp 370 3484
imp 546 3485
all 3486
all 3487
= 434 552
imp 3489 89
all 3490
imp 3491 89
+ 557 127
= 17 3493
imp 3494 89
all 3495
imp 3496 89
imp 3497 89
imp 3492 3498
imp 3499 89
imp 3500 89
imp 3488 3501
imp 3502 89
imp 3503 89
imp 350 3504
imp 3505 89
imp 3506 89
all 3507
imp 3508 89
imp 3509 89
all 3510
imp 3511 89
* 275 837
s 3513
= 7 3514
imp 3515 89
all 3516
imp 3517 89
* 1 3514
+ 3519 5
= 299 3520
imp 3521 89
all 3522
imp 3523 89
imp 3524 89
imp 3518 3525
imp 3526 89
imp 3527 716
imp 3528 89
imp 3529 89
imp 3512 3530
imp 3531 89
imp 3532 89
imp 3469 3533
imp 3534 89
imp 3535 89
imp 3419 3536
imp 3537 89
imp 3538 89
imp 3367 3539
imp 3540 89
imp 3541 89
all 3542
imp 3543 89
imp 3544 89
all 3545
imp 3546 89
imp 3547 89
all 3548
imp 3549 89
imp 3550 89
all 3551
imp 3552 89
imp 3553 89
all 3554
imp 3555 89
imp 3353 3556
imp 3353 89
imp 3558 191
imp 3559 89
imp 3557 3560
imp 3561 89
s 1118
+ 3563 1
* 2347 5
s 3565
= 3564 3566
imp 3567 89
all 3568
imp 3569 89
* 1 3566
+ 3571 1118
= 17 3572
imp 3573 89
all 3574
imp 3575 89
imp 3576 89
imp 3570 3577
imp 3578 89
= 7 472
imp 3580 89
all 3581
imp 3582 89
imp 3583 3332
all 3584
imp 3585 89
imp 3579 3586
imp 3587 89
imp 3588 89
imp 251 3589
imp 3590 89
imp 3591 89
all 3592
imp 3593 89
imp 3594 89
all 3595
imp 3596 89
imp 3562 3597
imp 3346 3598
all 3599
all 3600
all 3601
all 3602
all 3603
all 3604
all 3605
all 3606
= 7 263
imp 3608 89
all 3609
imp 3610 89
= 298 1120
imp 3612 89
all 3613
imp 3614 89
= 304 667
imp 3616 89
all 3617
imp 3618 89
= 311 435
imp 3619 3620
+ 667 1
= 3622 274
imp 3623 89
all 3624
imp 3625 89
imp 3626 320
imp 3627 89
imp 3621 3628
imp 3629 89
+ 668 1
= 3631 274
imp 3632 89
all 3633
imp 3634 89
imp 3635 331
= 334 305
v n23
= 169 3638
imp 3639 89
all 3640
imp 3641 89
imp 3642 390
all 3643
all 3644
s 335
* 3646 5
s 3647
= 395 3648
imp 3649 89
all 3650
imp 3651 89
* 1 3648
+ 3653 263
= 17 3654
imp 3655 89
all 3656
imp 3657 89
imp 3658 89
imp 3652 3659
imp 3660 89
imp 3661 89
imp 3645 3662
imp 3663 89
imp 3664 89
imp 350 3665
imp 3666 89
imp 3667 89
all 3668
imp 3669 89
imp 3670 89
all 3671
imp 3672 89
imp 3673 508
imp 3674 89
imp 3675 89
imp 3637 3676
imp 3677 89
imp 3678 89
all 3679
imp 3680 89
imp 3681 89
all 3682
imp 3683 89
imp 3684 89
all 3685
imp 3686 89
imp 3687 89
all 3688
imp 3689 89
imp 3619 3690
imp 3691 89
imp 3636 3692
imp 3693 89
* 5 305
s 3695
+ 3696 1
= 3697 376
imp 3698 89
all 3699
imp 3700 89
+ 381 3695
= 127 3702
imp 3703 89
all 3704
imp 3705 89
imp 3706 89
imp 3701 3707
imp 3708 89
imp 370 3709
imp 647 3710
all 3711
all 3712
imp 3713 684
imp 3714 89
imp 3715 89
imp 350 3716
imp 3717 89
imp 3718 89
all 3719
imp 3720 89
imp 3721 89
all 3722
imp 3723 89
* 275 425
s 3725
= 7 3726
imp 3727 89
all 3728
imp 3729 89
* 1 3726
+ 3731 5
= 312 3732
imp 3733 89
all 3734
imp 3735 89
imp 3736 89
imp 3730 3737
imp 3738 89
imp 3739 716
imp 3740 89
imp 3741 89
imp 3724 3742
imp 3743 89
imp 3744 89
imp 643 3745
imp 3746 89
imp 3747 89
imp 3694 3748
imp 3749 89
imp 3750 89
imp 3630 3751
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
imp 3762 89
all 3763
imp 3764 89
imp 3765 89
all 3766
imp 3767 89
imp 3615 3768
imp 3615 89
imp 3770 191
imp 3771 89
imp 3769 3772
imp 3773 89
imp 3774 770
imp 3775 89
imp 3776 89
imp 272 3777
imp 3778 89
imp 3779 89
all 3780
imp 3781 89
imp 3782 89
all 3783
imp 3784 89
imp 3611 3785
all 3786
imp 3787 89
imp 1653 3788
imp 3789 89
imp 3790 89
imp 251 3791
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
all 3802
all 3803
all 3804
all 3805
all 3806
all 3807
= 273 552
imp 3809 89
all 3810
imp 3811 89
+ 557 112
= 17 3813
imp 3814 89
all 3815
imp 3816 89
imp 3817 89
imp 3812 3818
imp 3819 89
= 7 837
imp 3821 89
all 3822
imp 3823 89
= 298 425
imp 3825 89
all 3826
imp 3827 89
= 304 335
imp 3829 89
all 3830
imp 3831 89
= 311 702
imp 3832 3833
+ 335 1
= 3835 274
imp 3836 89
all 3837
imp 3838 89
imp 3839 320
imp 3840 89
imp 3834 3841
imp 3842 89
+ 3646 1
= 3844 274
imp 3845 89
all 3846
imp 3847 89
imp 3848 331
= 334 396
v n29
= 169 3851
imp 3852 89
all 3853
imp 3854 89
imp 3855 390
all 3856
all 3857
v n27
s 3859
* 3860 5
s 3861
= 395 3862
imp 3863 89
all 3864
imp 3865 89
* 1 3862
+ 3867 263
= 17 3868
imp 3869 89
all 3870
imp 3871 89
imp 3872 89
imp 3866 3873
imp 3874 89
imp 3875 89
imp 3858 3876
imp 3877 89
imp 3878 89
imp 350 3879
imp 3880 89
imp 3881 89
all 3882
imp 3883 89
imp 3884 89
all 3885
imp 3886 89
imp 3887 508
imp 3888 89
imp 3889 89
imp 3850 3890
imp 3891 89
imp 3892 89
all 3893
imp 3894 89
imp 3895 89
all 3896
imp 3897 89
imp 3898 89
all 3899
imp 3900 89
imp 3901 89
all 3902
imp 3903 89
imp 3832 3904
imp 3905 89
imp 3849 3906
imp 3907 89
* 5 396
s 3909
+ 3910 1
= 3911 376
imp 3912 89
all 3913
imp 3914 89
+ 381 3909
= 127 3916
imp 3917 89
all 3918
imp 3919 89
imp 3920 89
imp 3915 3921
imp 3922 89
imp 370 3923
imp 647 3924
all 3925
all 3926
imp 3927 684
imp 3928 89
imp 3929 89
imp 350 3930
imp 3931 89
imp 3932 89
all 3933
imp 3934 89
imp 3935 89
all 3936
imp 3937 89
* 275 3108
s 3939
= 7 3940
imp 3941 89
all 3942
imp 3943 89
* 1 3940
+ 3945 5
= 3638 3946
imp 3947 89
all 3948
imp 3949 89
imp 3950 89
imp 3944 3951
imp 3952 89
imp 3953 716
imp 3954 89
imp 3955 89
imp 3938 3956
imp 3957 89
imp 3958 89
imp 643 3959
imp 3960 89
imp 3961 89
imp 3908 3962
imp 3963 89
imp 3964 89
imp 3843 3965
imp 3966 89
imp 3967 89
all 3968
imp 3969 89
imp 3970 89
all 3971
imp 3972 89
imp 3973 89
all 3974
imp 3975 89
imp 3976 89
all 3977
imp 3978 89
imp 3979 89
all 3980
imp 3981 89
imp 3828 3982
imp 3828 89
imp 3984 191
imp 3985 89
imp 3983 3986
imp 3987 89
imp 3988 770
imp 3989 89
imp 3990 89
imp 272 3991
imp 3992 89
imp 3993 89
all 3994
imp 3995 89
imp 3996 89
all 3997
imp 3998 89
imp 3824 3999
all 4000
imp 4001 89
imp 3820 4002
imp 4003 89
imp 4004 89
imp 251 4005
imp 4006 89
imp 4007 89
all 4008
imp 4009 89
imp 4010 89
all 4011
imp 4012 89
imp 4013 770
imp 4014 89
imp 4015 89
imp 272 4016
imp 4017 89
imp 4018 89
all 4019
imp 4020 89
imp 4021 89
all 4022
imp 4023 89
imp 3071 4024
all 4025
imp 4026 89
imp 2164 4027
imp 4028 89
imp 4029 89
imp 251 4030
imp 4031 89
imp 4032 89
all 4033
imp 4034 89
imp 4035 89
all 4036
imp 4037 89
= 7 310
imp 4039 89
all 4040
imp 4041 89
= 298 333
imp 4043 89
all 4044
imp 4045 89
imp 647 3244
all 4047
all 4048
imp 4049 684
imp 4050 89
imp 4051 89
imp 350 4052
imp 4053 89
imp 4054 89
all 4055
imp 4056 89
imp 4057 89
all 4058
imp 4059 89
imp 4060 3289
imp 4061 89
imp 4062 89
imp 643 4063
imp 4064 89
imp 4065 89
imp 3157 4066
imp 4067 89
imp 4068 89
imp 3093 4069
imp 4070 89
imp 4071 89
all 4072
imp 4073 89
imp 4074 89
all 4075
imp 4076 89
imp 4077 89
all 4078
imp 4079 89
imp 4080 89
all 4081
imp 4082 89
imp 4083 89
all 4084
imp 4085 89
imp 4046 4086
imp 4046 89
imp 4088 191
imp 4089 89
imp 4087 4090
imp 4091 89
imp 4092 770
imp 4093 89
imp 4094 89
imp 272 4095
imp 4096 89
imp 4097 89
all 4098
imp 4099 89
imp 4100 89
all 4101
imp 4102 89
imp 4042 4103
all 4104
imp 4105 89
imp 487 4106
imp 4107 89
imp 4108 89
imp 251 4109
imp 4110 89
imp 4111 89
all 4112
imp 4113 89
imp 4114 89
all 4115
imp 4116 89
imp 3583 4024
all 4118
imp 4119 89
imp 3579 4120
imp 4121 89
imp 4122 89
imp 251 4123
imp 4124 89
imp 4125 89
all 4126
imp 4127 89
imp 4128 89
all 4129
imp 4130 89
imp 4117 4131
imp 4038 4132
all 4133
all 4134
all 4135
all 4136
all 4137
all 4138
all 4139
all 4140
= 273 2217
imp 4142 89
all 4143
imp 4144 89
+ 2222 112
= 17 4146
imp 4147 89
all 4148
imp 4149 89
imp 4150 89
imp 4145 4151
imp 4152 89
= 7 333
imp 4154 89
all 4155
imp 4156 89
= 298 667
imp 4158 89
all 4159
imp 4160 89
= 304 702
imp 4162 89
all 4163
imp 4164 89
= 311 585
imp 4165 4166
+ 702 1
= 4168 274
imp 4169 89
all 4170
imp 4171 89
imp 4172 320
imp 4173 89
imp 4167 4174
imp 4175 89
+ 3177 1
= 4177 274
imp 4178 89
all 4179
imp 4180 89
imp 4181 331
= 334 3638
v n28
= 169 4184
imp 4185 89
all 4186
imp 4187 89
imp 4188 390
all 4189
all 4190
s 351
* 4192 5
s 4193
= 395 4194
imp 4195 89
all 4196
imp 4197 89
* 1 4194
+ 4199 263
= 17 4200
imp 4201 89
all 4202
imp 4203 89
imp 4204 89
imp 4198 4205
imp 4206 89
imp 4207 89
imp 4191 4208
imp 4209 89
imp 4210 89
imp 350 4211
imp 4212 89
imp 4213 89
all 4214
imp 4215 89
imp 4216 89
all 4217
imp 4218 89
imp 4219 508
imp 4220 89
imp 4221 89
imp 4183 4222
imp 4223 89
imp 4224 89
all 4225
imp 4226 89
imp 4227 89
all 4228
imp 4229 89
imp 4230 89
all 4231
imp 4232 89
imp 4233 89
all 4234
imp 4235 89
imp 4165 4236
imp 4237 89
imp 4182 4238
imp 4239 89
* 5 3638
s 4241
+ 4242 1
= 4243 376
imp 4244 89
all 4245
imp 4246 89
+ 381 4241
= 127 4248
imp 4249 89
all 4250
imp 4251 89
imp 4252 89
imp 4247 4253
imp 4254 89
imp 370 4255
imp 647 4256
all 4257
all 4258
imp 4259 684
imp 4260 89
imp 4261 89
imp 350 4262
imp 4263 89
imp 4264 89
all 4265
imp 4266 89
imp 4267 89
all 4268
imp 4269 89
* 275 335
s 4271
= 7 4272
imp 4273 89
all 4274
imp 4275 89
* 1 4272
+ 4277 5
= 3108 4278
imp 4279 89
all 4280
imp 4281 89
imp 4282 89
imp 4276 4283
imp 4284 89
imp 4285 716
imp 4286 89
imp 4287 89
imp 4270 4288
imp 4289 89
imp 4290 89
imp 643 4291
imp 4292 89
imp 4293 89
imp 4240 4294
imp 4295 89
imp 4296 89
imp 4176 4297
imp 4298 89
imp 4299 89
all 4300
imp 4301 89
imp 4302 89
all 4303
imp 4304 89
imp 4305 89
all 4306
imp 4307 89
imp 4308 89
all 4309
imp 4310 89
imp 4311 89
all 4312
imp 4313 89
imp 4161 4314
imp 4161 89
imp 4316 191
imp 4317 89
imp 4315 4318
imp 4319 89
imp 4320 770
imp 4321 89
imp 4322 89
imp 272 4323
imp 4324 89
imp 4325 89
all 4326
imp 4327 89
imp 4328 89
all 4329
imp 4330 89
imp 4157 4331
all 4332
imp 4333 89
imp 4153 4334
imp 4335 89
imp 4336 89
imp 251 4337
imp 4338 89
imp 4339 89
all 4340
imp 4341 89
imp 4342 89
all 4343
imp 4344 89
imp 4345 770
imp 4346 89
imp 4347 89
imp 272 4348
imp 4349 89
imp 4350 89
all 4351
imp 4352 89
imp 4353 89
all 4354
imp 4355 89
imp 3611 4356
all 4357
imp 4358 89
imp 1653 4359
imp 4360 89
imp 4361 89
imp 251 4362
imp 4363 89
imp 4364 89
all 4365
imp 4366 89
imp 4367 89
all 4368
imp 4369 89
imp 4370 89
all 4371
imp 4372 89
= 7 394
imp 4374 89
all 4375
imp 4376 89
imp 4377 4356
all 4378
imp 4379 89
imp 2095 4380
imp 4381 89
imp 4382 89
imp 251 4383
imp 4384 89
imp 4385 89
all 4386
imp 4387 89
imp 4388 89
all 4389
imp 4390 89
imp 4391 89
all 4392
imp 4393 89
imp 4373 4394
all 4395
= 273 1801
imp 4397 89
all 4398
imp 4399 89
+ 1806 112
= 17 4401
imp 4402 89
all 4403
imp 4404 89
imp 4405 89
imp 4400 4406
imp 4407 89
= 7 1120
imp 4409 89
all 4410
imp 4411 89
= 298 435
imp 4413 89
all 4414
imp 4415 89
= 304 585
imp 4417 89
all 4418
imp 4419 89
= 311 305
imp 4420 4421
+ 585 1
= 4423 274
imp 4424 89
all 4425
imp 4426 89
imp 4427 320
imp 4428 89
imp 4422 4429
imp 4430 89
+ 586 1
= 4432 274
imp 4433 89
all 4434
imp 4435 89
imp 4436 331
= 334 3108
= 169 3859
imp 4439 89
all 4440
imp 4441 89
imp 4442 390
all 4443
all 4444
v n25
s 4446
* 4447 5
s 4448
= 395 4449
imp 4450 89
all 4451
imp 4452 89
* 1 4449
+ 4454 263
= 17 4455
imp 4456 89
all 4457
imp 4458 89
imp 4459 89
imp 4453 4460
imp 4461 89
imp 4462 89
imp 4445 4463
imp 4464 89
imp 4465 89
imp 350 4466
imp 4467 89
imp 4468 89
all 4469
imp 4470 89
imp 4471 89
all 4472
imp 4473 89
imp 4474 508
imp 4475 89
imp 4476 89
imp 4438 4477
imp 4478 89
imp 4479 89
all 4480
imp 4481 89
imp 4482 89
all 4483
imp 4484 89
imp 4485 89
all 4486
imp 4487 89
imp 4488 89
all 4489
imp 4490 89
imp 4420 4491
imp 4492 89
imp 4437 4493
imp 4494 89
* 5 3108
s 4496
+ 4497 1
= 4498 376
imp 4499 89
all 4500
imp 4501 89
+ 381 4496
= 127 4503
imp 4504 89
all 4505
imp 4506 89
imp 4507 89
imp 4502 4508
imp 4509 89
imp 370 4510
imp 647 4511
all 4512
all 4513
imp 4514 684
imp 4515 89
imp 4516 89
imp 350 4517
imp 4518 89
imp 4519 89
all 4520
imp 4521 89
imp 4522 89
all 4523
imp 4524 89
* 275 702
s 4526
= 7 4527
imp 4528 89
all 4529
imp 4530 89
* 1 4527
+ 4532 5
= 335 4533
imp 4534 89
all 4535
imp 4536 89
imp 4537 89
imp 4531 4538
imp 4539 89
imp 4540 716
imp 4541 89
imp 4542 89
imp 4525 4543
imp 4544 89
imp 4545 89
imp 643 4546
imp 4547 89
imp 4548 89
imp 4495 4549
imp 4550 89
imp 4551 89
imp 4431 4552
imp 4553 89
imp 4554 89
all 4555
imp 4556 89
imp 4557 89
all 4558
imp 4559 89
imp 4560 89
all 4561
imp 4562 89
imp 4563 89
all 4564
imp 4565 89
imp 4566 89
all 4567
imp 4568 89
imp 4416 4569
imp 4416 89
imp 4571 191
imp 4572 89
imp 4570 4573
imp 4574 89
imp 4575 770
imp 4576 89
imp 4577 89
imp 272 4578
imp 4579 89
imp 4580 89
all 4581
imp 4582 89
imp 4583 89
all 4584
imp 4585 89
imp 4412 4586
all 4587
imp 4588 89
imp 4408 4589
imp 4590 89
imp 4591 89
imp 251 4592
imp 4593 89
imp 4594 89
all 4595
imp 4596 89
imp 4597 89
all 4598
imp 4599 89
imp 4600 770
imp 4601 89
imp 4602 89
imp 272 4603
imp 4604 89
imp 4605 89
all 4606
imp 4607 89
imp 4608 89
all 4609
imp 4610 89
imp 255 4611
all 4612
imp 4613 89
imp 2068 4614
imp 4615 89
imp 4616 89
imp 251 4617
imp 4618 89
imp 4619 89
all 4620
imp 4621 89
imp 4622 89
all 4623
imp 4624 89
imp 4625 89
all 4626
imp 4627 89
ind 4373
hyp
spec 4626 0 4630
imp 295 4586
all 4632
imp 4633 89
imp 290 4634
imp 4635 89
imp 4636 89
imp 251 4637
imp 4638 89
imp 4639 89
all 4640
imp 4641 89
imp 4642 89
all 4643
imp 4644 89
imp 4645 770
imp 4646 89
imp 4647 89
imp 272 4648
imp 4649 89
imp 4650 89
all 4651
imp 4652 89
imp 4653 89
all 4654
imp 4655 89
imp 255 4656
all 4657
imp 4658 89
imp 251 4659
imp 4660 89
imp 4661 89
imp 251 4662
imp 4663 89
imp 4664 89
all 4665
imp 4666 89
imp 4667 89
all 4668
imp 4669 89
imp 695 4288
imp 4671 89
imp 4672 89
imp 643 4673
imp 4674 89
imp 4675 89
imp 4240 4676
imp 4677 89
imp 4678 89
imp 4176 4679
imp 4680 89
imp 4681 89
all 4682
imp 4683 89
imp 4684 89
all 4685
imp 4686 89
imp 4687 89
all 4688
imp 4689 89
imp 4690 89
all 4691
imp 4692 89
imp 4693 89
all 4694
imp 4695 89
imp 4161 4696
imp 4697 4318
imp 4698 89
imp 4699 770
imp 4700 89
imp 4701 89
imp 272 4702
imp 4703 89
imp 4704 89
all 4705
imp 4706 89
imp 4707 89
all 4708
imp 4709 89
imp 295 4710
all 4711
imp 4712 89
imp 290 4713
imp 4714 89
imp 4715 89
imp 251 4716
imp 4717 89
imp 4718 89
all 4719
imp 4720 89
imp 4721 89
all 4722
imp 4723 89
imp 4724 770
imp 4725 89
imp 4726 89
imp 272 4727
imp 4728 89
imp 4729 89
all 4730
imp 4731 89
imp 4732 89
all 4733
imp 4734 89
imp 255 4735
all 4736
imp 4737 89
imp 251 4738
imp 4739 89
imp 4740 89
imp 251 4741
imp 4742 89
imp 4743 89
all 4744
imp 4745 89
imp 4746 89
all 4747
imp 4748 89
all 4749
imp 695 3956
imp 4751 89
imp 4752 89
imp 643 4753
imp 4754 89
imp 4755 89
imp 529 4756
imp 4757 89
imp 4758 89
imp 324 4759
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
imp 4773 89
all 4774
imp 4775 89
imp 303 4776
imp 4777 749
imp 4778 89
imp 4779 770
imp 4780 89
imp 4781 89
imp 272 4782
imp 4783 89
imp 4784 89
all 4785
imp 4786 89
imp 4787 89
all 4788
imp 4789 89
imp 295 4790
all 4791
imp 4792 89
imp 290 4793
imp 4794 89
imp 4795 89
imp 251 4796
imp 4797 89
imp 4798 89
all 4799
imp 4800 89
imp 4801 89
all 4802
imp 4803 89
imp 4804 770
imp 4805 89
imp 4806 89
imp 272 4807
imp 4808 89
imp 4809 89
all 4810
imp 4811 89
imp 4812 89
all 4813
imp 4814 89
imp 255 4815
all 4816
imp 4817 89
imp 251 4818
imp 4819 89
imp 4820 89
imp 251 4821
imp 4822 89
imp 4823 89
all 4824
imp 4825 89
imp 4826 89
all 4827
imp 4828 89
all 4829
all 4830
= 396 704
imp 4832 89
all 4833
imp 4834 89
imp 4835 89
imp 701 4836
imp 4837 89
imp 4838 716
imp 4839 89
imp 4840 89
imp 695 4841
imp 4842 89
imp 4843 89
imp 643 4844
imp 4845 89
imp 4846 89
imp 529 4847
imp 4848 89
imp 4849 89
imp 324 4850
imp 4851 89
imp 4852 89
all 4853
imp 4854 89
imp 4855 89
all 4856
imp 4857 89
imp 4858 89
all 4859
imp 4860 89
imp 4861 89
all 4862
imp 4863 89
imp 4864 89
all 4865
imp 4866 89
imp 303 4867
imp 4868 749
imp 4869 89
imp 4870 770
imp 4871 89
imp 4872 89
imp 272 4873
imp 4874 89
imp 4875 89
all 4876
imp 4877 89
imp 4878 89
all 4879
imp 4880 89
imp 295 4881
all 4882
imp 4883 89
imp 290 4884
imp 4885 89
imp 4886 89
imp 251 4887
imp 4888 89
imp 4889 89
all 4890
imp 4891 89
imp 4892 89
all 4893
imp 4894 89
imp 4895 770
imp 4896 89
imp 4897 89
imp 272 4898
imp 4899 89
imp 4900 89
all 4901
imp 4902 89
imp 4903 89
all 4904
imp 4905 89
imp 255 4906
all 4907
imp 4908 89
imp 251 4909
imp 4910 89
imp 4911 89
imp 251 4912
imp 4913 89
imp 4914 89
all 4915
imp 4916 89
imp 4917 89
all 4918
imp 4919 89
all 4920
all 4921
all 4922
spec 824 127 4630
spec 4923 112 4924
spec 4831 17 4925
spec 4750 5 4926
spec 4670 1 4927
mp 820 4631 4928
intro 4929
mp 4628 4629 4930
= 273 3566
imp 4932 89
all 4933
imp 4934 89
+ 3571 112
= 17 4936
imp 4937 89
all 4938
imp 4939 89
imp 4940 89
imp 4935 4941
imp 4942 89
imp 4943 4120
imp 4944 89
imp 4945 89
imp 251 4946
imp 4947 89
imp 4948 89
all 4949
imp 4950 89
imp 4951 89
all 4952
imp 4953 89
imp 4954 89
all 4955
imp 4956 89
imp 4117 89
all 4958
= 3074 837
imp 4960 89
all 4961
imp 4962 89
= 304 312
imp 4964 89
all 4965
imp 4966 89
= 311 425
imp 4967 4968
+ 312 1
= 4970 274
imp 4971 89
all 4972
imp 4973 89
imp 4974 320
imp 4975 89
imp 4969 4976
imp 4977 89
+ 920 1
= 4979 274
imp 4980 89
all 4981
imp 4982 89
imp 4983 331
= 334 702
= 169 4446
imp 4986 89
all 4987
imp 4988 89
imp 4989 390
all 4990
all 4991
s 3638
* 4993 5
s 4994
= 395 4995
imp 4996 89
all 4997
imp 4998 89
* 1 4995
+ 5000 263
= 17 5001
imp 5002 89
all 5003
imp 5004 89
imp 5005 89
imp 4999 5006
imp 5007 89
imp 5008 89
imp 4992 5009
imp 5010 89
imp 5011 89
imp 350 5012
imp 5013 89
imp 5014 89
all 5015
imp 5016 89
imp 5017 89
all 5018
imp 5019 89
imp 5020 508
imp 5021 89
imp 5022 89
imp 4985 5023
imp 5024 89
imp 5025 89
all 5026
imp 5027 89
imp 5028 89
all 5029
imp 5030 89
imp 5031 89
all 5032
imp 5033 89
imp 5034 89
all 5035
imp 5036 89
imp 4967 5037
imp 5038 89
imp 4984 5039
imp 5040 89
* 5 702
s 5042
+ 5043 1
= 5044 376
imp 5045 89
all 5046
imp 5047 89
+ 381 5042
= 127 5049
imp 5050 89
all 5051
imp 5052 89
imp 5053 89
imp 5048 5054
imp 5055 89
imp 370 5056
imp 2879 5057
all 5058
all 5059
imp 5060 3260
imp 5061 89
imp 5062 89
imp 350 5063
imp 5064 89
imp 5065 89
all 5066
imp 5067 89
imp 5068 89
all 5069
imp 5070 89
* 275 305
s 5072
= 7 5073
imp 5074 89
all 5075
imp 5076 89
* 1 5073
+ 5078 5
= 585 5079
imp 5080 89
all 5081
imp 5082 89
imp 5083 89
imp 5077 5084
imp 5085 89
imp 5086 716
imp 5087 89
imp 5088 89
imp 5071 5089
imp 5090 89
imp 5091 89
imp 3228 5092
imp 5093 89
imp 5094 89
imp 5041 5095
imp 5096 89
imp 5097 89
imp 4978 5098
imp 5099 89
imp 5100 89
all 5101
imp 5102 89
imp 5103 89
all 5104
imp 5105 89
imp 5106 89
all 5107
imp 5108 89
imp 5109 89
all 5110
imp 5111 89
imp 5112 89
all 5113
imp 5114 89
imp 4963 5115
imp 4963 89
imp 5117 191
imp 5118 89
imp 5116 5119
imp 5120 89
imp 5121 770
imp 5122 89
imp 5123 89
imp 272 5124
imp 5125 89
imp 5126 89
all 5127
imp 5128 89
imp 5129 89
all 5130
imp 5131 89
imp 3611 5132
all 5133
imp 5134 89
imp 1653 5135
imp 5136 89
imp 5137 89
imp 251 5138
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
imp 3611 781
all 5150
imp 5151 89
imp 1653 5152
imp 5153 89
imp 5154 89
imp 251 5155
imp 5156 89
imp 5157 89
all 5158
imp 5159 89
imp 5160 89
all 5161
imp 5162 89
imp 5163 89
all 5164
imp 5165 89
all 5166
imp 3724 4543
imp 5168 89
imp 5169 89
imp 643 5170
imp 5171 89
imp 5172 89
imp 4495 5173
imp 5174 89
imp 5175 89
imp 4431 5176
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
imp 5187 89
all 5188
imp 5189 89
imp 5190 89
all 5191
imp 5192 89
imp 4416 5193
imp 5194 4573
imp 5195 89
imp 5196 770
imp 5197 89
imp 5198 89
imp 272 5199
imp 5200 89
imp 5201 89
all 5202
imp 5203 89
imp 5204 89
all 5205
imp 5206 89
imp 3611 5207
all 5208
imp 5209 89
imp 1653 5210
imp 5211 89
imp 5212 89
imp 251 5213
imp 5214 89
imp 5215 89
all 5216
imp 5217 89
imp 5218 89
all 5219
imp 5220 89
imp 5221 89
all 5222
imp 5223 89
all 5224
all 5225
imp 3724 4288
imp 5227 89
imp 5228 89
imp 643 5229
imp 5230 89
imp 5231 89
imp 3694 5232
imp 5233 89
imp 5234 89
imp 3630 5235
imp 5236 89
imp 5237 89
all 5238
imp 5239 89
imp 5240 89
all 5241
imp 5242 89
imp 5243 89
all 5244
imp 5245 89
imp 5246 89
all 5247
imp 5248 89
imp 5249 89
all 5250
imp 5251 89
imp 3615 5252
imp 5253 3772
imp 5254 89
imp 5255 770
imp 5256 89
imp 5257 89
imp 272 5258
imp 5259 89
imp 5260 89
all 5261
imp 5262 89
imp 5263 89
all 5264
imp 5265 89
imp 3611 5266
all 5267
imp 5268 89
imp 1653 5269
imp 5270 89
imp 5271 89
imp 251 5272
imp 5273 89
imp 5274 89
all 5275
imp 5276 89
imp 5277 89
all 5278
imp 5279 89
imp 5280 89
all 5281
imp 5282 89
all 5283
all 5284
all 5285
= 3638 3732
imp 5287 89
all 5288
imp 5289 89
imp 5290 89
imp 3730 5291
imp 5292 89
imp 5293 716
imp 5294 89
imp 5295 89
imp 3724 5296
imp 5297 89
imp 5298 89
imp 643 5299
imp 5300 89
imp 5301 89
imp 3694 5302
imp 5303 89
imp 5304 89
imp 3630 5305
imp 5306 89
imp 5307 89
all 5308
imp 5309 89
imp 5310 89
all 5311
imp 5312 89
imp 5313 89
all 5314
imp 5315 89
imp 5316 89
all 5317
imp 5318 89
imp 5319 89
all 5320
imp 5321 89
imp 3615 5322
imp 5323 3772
imp 5324 89
imp 5325 770
imp 5326 89
imp 5327 89
imp 272 5328
imp 5329 89
imp 5330 89
all 5331
imp 5332 89
imp 5333 89
all 5334
imp 5335 89
imp 3611 5336
all 5337
imp 5338 89
imp 1653 5339
imp 5340 89
imp 5341 89
imp 251 5342
imp 5343 89
imp 5344 89
all 5345
imp 5346 89
imp 5347 89
all 5348
imp 5349 89
imp 5350 89
all 5351
imp 5352 89
all 5353
all 5354
all 5355
all 5356
spec 3807 471 4630
spec 5357 263 5358
spec 5286 127 5359
spec 5226 112 5360
spec 5167 5 5361
spec 5149 17 5362
s 472
* 5364 5
s 5365
= 273 5366
imp 5367 89
all 5368
imp 5369 89
* 1 5366
+ 5371 112
= 17 5372
imp 5373 89
all 5374
imp 5375 89
imp 5376 89
imp 5370 5377
imp 5378 89
= 7 1159
imp 5380 89
all 5381
imp 5382 89
= 273 1902
imp 5384 89
all 5385
imp 5386 89
+ 1907 112
= 17 5388
imp 5389 89
all 5390
imp 5391 89
imp 5392 89
imp 5387 5393
imp 5394 89
= 7 299
imp 5396 89
all 5397
imp 5398 89
= 298 312
imp 5400 89
all 5401
imp 5402 89
= 304 3108
imp 5404 89
all 5405
imp 5406 89
= 311 335
imp 5407 5408
+ 3108 1
= 5410 274
imp 5411 89
all 5412
imp 5413 89
imp 5414 320
imp 5415 89
imp 5409 5416
imp 5417 89
+ 3109 1
= 5419 274
imp 5420 89
all 5421
imp 5422 89
imp 5423 331
= 334 4446
v n30
= 169 5426
imp 5427 89
all 5428
imp 5429 89
imp 5430 390
all 5431
all 5432
s 4184
* 5434 5
s 5435
= 395 5436
imp 5437 89
all 5438
imp 5439 89
* 1 5436
+ 5441 263
= 17 5442
imp 5443 89
all 5444
imp 5445 89
imp 5446 89
imp 5440 5447
imp 5448 89
imp 5449 89
imp 5433 5450
imp 5451 89
imp 5452 89
imp 350 5453
imp 5454 89
imp 5455 89
all 5456
imp 5457 89
imp 5458 89
all 5459
imp 5460 89
imp 5461 508
imp 5462 89
imp 5463 89
imp 5425 5464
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
imp 5407 5478
imp 5479 89
imp 5424 5480
imp 5481 89
* 5 4446
s 5483
+ 5484 1
= 5485 376
imp 5486 89
all 5487
imp 5488 89
+ 381 5483
= 127 5490
imp 5491 89
all 5492
imp 5493 89
imp 5494 89
imp 5489 5495
imp 5496 89
imp 370 5497
imp 647 5498
all 5499
all 5500
imp 5501 684
imp 5502 89
imp 5503 89
imp 350 5504
imp 5505 89
imp 5506 89
all 5507
imp 5508 89
imp 5509 89
all 5510
imp 5511 89
* 275 3638
s 5513
= 7 5514
imp 5515 89
all 5516
imp 5517 89
* 1 5514
+ 5519 5
= 396 5520
imp 5521 89
all 5522
imp 5523 89
imp 5524 89
imp 5518 5525
imp 5526 89
imp 5527 716
imp 5528 89
imp 5529 89
imp 5512 5530
imp 5531 89
imp 5532 89
imp 643 5533
imp 5534 89
imp 5535 89
imp 5482 5536
imp 5537 89
imp 5538 89
imp 5418 5539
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
imp 5553 89
all 5554
imp 5555 89
imp 5403 5556
imp 5403 89
imp 5558 191
imp 5559 89
imp 5557 5560
imp 5561 89
imp 5562 770
imp 5563 89
imp 5564 89
imp 272 5565
imp 5566 89
imp 5567 89
all 5568
imp 5569 89
imp 5570 89
all 5571
imp 5572 89
imp 5399 5573
all 5574
imp 5575 89
imp 5395 5576
imp 5577 89
imp 5578 89
imp 251 5579
imp 5580 89
imp 5581 89
all 5582
imp 5583 89
imp 5584 89
all 5585
imp 5586 89
imp 5587 770
imp 5588 89
imp 5589 89
imp 272 5590
imp 5591 89
imp 5592 89
all 5593
imp 5594 89
imp 5595 89
all 5596
imp 5597 89
imp 5383 5598
all 5599
imp 5600 89
imp 5379 5601
imp 5602 89
imp 5603 89
imp 251 5604
imp 5605 89
imp 5606 89
all 5607
imp 5608 89
imp 5609 89
all 5610
imp 5611 89
imp 5612 89
all 5613
imp 5614 89
spec 5613 8 4630
= 395 474
imp 5617 89
all 5618
imp 5619 89
+ 479 263
= 17 5621
imp 5622 89
all 5623
imp 5624 89
imp 5625 89
imp 5620 5626
imp 5627 89
imp 4042 5598
all 5629
imp 5630 89
imp 5628 5631
imp 5632 89
imp 5633 89
imp 251 5634
imp 5635 89
imp 5636 89
all 5637
imp 5638 89
imp 5639 89
all 5640
imp 5641 89
= 273 1161
imp 5643 89
all 5644
imp 5645 89
+ 1166 112
= 17 5647
imp 5648 89
all 5649
imp 5650 89
imp 5651 89
imp 5646 5652
imp 5653 89
= 7 274
imp 5655 89
all 5656
imp 5657 89
imp 5658 5132
all 5659
imp 5660 89
imp 5654 5661
imp 5662 89
imp 5663 89
imp 251 5664
imp 5665 89
imp 5666 89
all 5667
imp 5668 89
imp 5669 89
all 5670
imp 5671 89
s 1790
+ 5673 1
= 5674 5366
imp 5675 89
all 5676
imp 5677 89
+ 5371 1790
= 17 5679
imp 5680 89
all 5681
imp 5682 89
imp 5683 89
imp 5678 5684
imp 5685 89
imp 5686 5601
imp 5687 89
imp 5688 89
imp 251 5689
imp 5690 89
imp 5691 89
all 5692
imp 5693 89
imp 5694 89
all 5695
imp 5696 89
imp 5672 5697
imp 5642 5698
= 273 996
imp 5700 89
all 5701
imp 5702 89
+ 1001 112
= 17 5704
imp 5705 89
all 5706
imp 5707 89
imp 5708 89
imp 5703 5709
imp 5710 89
= 7 435
imp 5712 89
all 5713
imp 5714 89
= 298 305
imp 5716 89
all 5717
imp 5718 89
= 304 3638
imp 5720 89
all 5721
imp 5722 89
= 311 3108
imp 5723 5724
+ 3638 1
= 5726 274
imp 5727 89
all 5728
imp 5729 89
imp 5730 320
imp 5731 89
imp 5725 5732
imp 5733 89
+ 4993 1
= 5735 274
imp 5736 89
all 5737
imp 5738 89
imp 5739 331
= 334 351
v n31
= 169 5742
imp 5743 89
all 5744
imp 5745 89
imp 5746 390
all 5747
all 5748
s 3851
* 5750 5
s 5751
= 395 5752
imp 5753 89
all 5754
imp 5755 89
* 1 5752
+ 5757 263
= 17 5758
imp 5759 89
all 5760
imp 5761 89
imp 5762 89
imp 5756 5763
imp 5764 89
imp 5765 89
imp 5749 5766
imp 5767 89
imp 5768 89
imp 350 5769
imp 5770 89
imp 5771 89
all 5772
imp 5773 89
imp 5774 89
all 5775
imp 5776 89
imp 5777 508
imp 5778 89
imp 5779 89
imp 5741 5780
imp 5781 89
imp 5782 89
all 5783
imp 5784 89
imp 5785 89
all 5786
imp 5787 89
imp 5788 89
all 5789
imp 5790 89
imp 5791 89
all 5792
imp 5793 89
imp 5723 5794
imp 5795 89
imp 5740 5796
imp 5797 89
* 5 351
s 5799
+ 5800 1
= 5801 376
imp 5802 89
all 5803
imp 5804 89
+ 381 5799
= 127 5806
imp 5807 89
all 5808
imp 5809 89
imp 5810 89
imp 5805 5811
imp 5812 89
imp 370 5813
imp 647 5814
all 5815
all 5816
imp 5817 684
imp 5818 89
imp 5819 89
imp 350 5820
imp 5821 89
imp 5822 89
all 5823
imp 5824 89
imp 5825 89
all 5826
imp 5827 89
* 275 396
s 5829
= 7 5830
imp 5831 89
all 5832
imp 5833 89
* 1 5830
+ 5835 5
= 4446 5836
imp 5837 89
all 5838
imp 5839 89
imp 5840 89
imp 5834 5841
imp 5842 89
imp 5843 716
imp 5844 89
imp 5845 89
imp 5828 5846
imp 5847 89
imp 5848 89
imp 643 5849
imp 5850 89
imp 5851 89
imp 5798 5852
imp 5853 89
imp 5854 89
imp 5734 5855
imp 5856 89
imp 5857 89
all 5858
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
imp 5719 5872
imp 5719 89
imp 5874 191
imp 5875 89
imp 5873 5876
imp 5877 89
imp 5878 770
imp 5879 89
imp 5880 89
imp 272 5881
imp 5882 89
imp 5883 89
all 5884
imp 5885 89
imp 5886 89
all 5887
imp 5888 89
imp 5715 5889
all 5890
imp 5891 89
imp 5711 5892
imp 5893 89
imp 5894 89
imp 251 5895
imp 5896 89
imp 5897 89
all 5898
imp 5899 89
imp 5900 89
all 5901
imp 5902 89
imp 5903 770
imp 5904 89
imp 5905 89
imp 272 5906
imp 5907 89
imp 5908 89
all 5909
imp 5910 89
imp 5911 89
all 5912
imp 5913 89
imp 5658 5914
all 5915
imp 5916 89
imp 1174 5917
imp 5918 89
imp 5919 89
imp 251 5920
imp 5921 89
imp 5922 89
all 5923
imp 5924 89
imp 5925 89
all 5926
imp 5927 89
+ 112 1120
s 5929
+ 5930 1
= 5931 299
imp 5932 89
all 5933
imp 5934 89
= 395 667
imp 5936 89
all 5937
imp 5938 89
imp 5939 534
= 3622 263
imp 5941 89
all 5942
imp 5943 89
+ 305 112
= 5945 274
= 434 3648
imp 5947 89
all 5948
imp 5949 89
+ 3653 127
= 17 5951
imp 5952 89
all 5953
imp 5954 89
imp 5955 89
imp 5950 5956
imp 5957 89
imp 5958 89
imp 3645 5959
imp 5960 89
imp 5961 89
imp 350 5962
imp 5963 89
imp 5964 89
all 5965
imp 5966 89
imp 5967 89
all 5968
imp 5969 89
imp 5970 619
imp 5971 89
imp 5972 89
imp 577 5973
imp 5974 89
imp 5975 89
imp 5946 5976
imp 5977 89
imp 5978 89
all 5979
imp 5980 89
imp 5981 89
all 5982
imp 5983 89
imp 5984 89
all 5985
imp 5986 89
imp 5987 89
all 5988
imp 5989 89
imp 5944 5990
imp 5991 89
imp 5940 5992
imp 5993 89
imp 916 663
all 5995
all 5996
imp 5997 936
imp 5998 89
imp 5999 89
imp 350 6000
imp 6001 89
imp 6002 89
all 6003
imp 6004 89
imp 6005 89
all 6006
imp 6007 89
imp 6008 719
imp 6009 89
imp 6010 89
imp 5994 6011
imp 6012 89
imp 6013 89
imp 529 6014
imp 6015 89
imp 6016 89
imp 324 6017
imp 6018 89
imp 6019 89
all 6020
imp 6021 89
imp 6022 89
all 6023
imp 6024 89
imp 6025 89
all 6026
imp 6027 89
imp 6028 89
all 6029
imp 6030 89
imp 6031 89
all 6032
imp 6033 89
imp 5935 6034
imp 5935 89
imp 6036 191
imp 6037 89
imp 6035 6038
imp 6039 89
imp 6040 770
imp 6041 89
imp 6042 89
imp 272 6043
imp 6044 89
imp 6045 89
all 6046
imp 6047 89
imp 6048 89
all 6049
imp 6050 89
imp 295 6051
all 6052
imp 6053 89
imp 290 6054
imp 6055 89
imp 6056 89
imp 251 6057
imp 6058 89
imp 6059 89
all 6060
imp 6061 89
imp 6062 89
all 6063
imp 6064 89
s 1159
* 6066 5
s 6067
= 3564 6068
imp 6069 89
all 6070
imp 6071 89
* 1 6068
+ 6073 1118
= 17 6074
imp 6075 89
all 6076
imp 6077 89
imp 6078 89
imp 6072 6079
imp 6080 89
= 7 275
imp 6082 89
all 6083
imp 6084 89
imp 6085 5914
all 6086
imp 6087 89
imp 6081 6088
imp 6089 89
imp 6090 89
imp 251 6091
imp 6092 89
imp 6093 89
all 6094
imp 6095 89
imp 6096 89
all 6097
imp 6098 89
imp 6065 6099
imp 5928 6100
all 6101
= 273 438
imp 6103 89
all 6104
imp 6105 89
+ 443 112
= 17 6107
imp 6108 89
all 6109
imp 6110 89
imp 6111 89
imp 6106 6112
imp 6113 89
= 7 667
imp 6115 89
all 6116
imp 6117 89
= 298 585
imp 6119 89
all 6120
imp 6121 89
= 304 396
imp 6123 89
all 6124
imp 6125 89
= 311 3638
imp 6126 6127
+ 396 1
= 6129 274
imp 6130 89
all 6131
imp 6132 89
imp 6133 320
imp 6134 89
imp 6128 6135
imp 6136 89
+ 397 1
= 6138 274
imp 6139 89
all 6140
imp 6141 89
imp 6142 331
= 334 3859
v n32
= 169 6145
imp 6146 89
all 6147
imp 6148 89
imp 6149 390
all 6150
all 6151
s 5426
* 6153 5
s 6154
= 395 6155
imp 6156 89
all 6157
imp 6158 89
* 1 6155
+ 6160 263
= 17 6161
imp 6162 89
all 6163
imp 6164 89
imp 6165 89
imp 6159 6166
imp 6167 89
imp 6168 89
imp 6152 6169
imp 6170 89
imp 6171 89
imp 350 6172
imp 6173 89
imp 6174 89
all 6175
imp 6176 89
imp 6177 89
all 6178
imp 6179 89
imp 6180 508
imp 6181 89
imp 6182 89
imp 6144 6183
imp 6184 89
imp 6185 89
all 6186
imp 6187 89
imp 6188 89
all 6189
imp 6190 89
imp 6191 89
all 6192
imp 6193 89
imp 6194 89
all 6195
imp 6196 89
imp 6126 6197
imp 6198 89
imp 6143 6199
imp 6200 89
* 5 3859
s 6202
+ 6203 1
= 6204 376
imp 6205 89
all 6206
imp 6207 89
+ 381 6202
= 127 6209
imp 6210 89
all 6211
imp 6212 89
imp 6213 89
imp 6208 6214
imp 6215 89
imp 370 6216
imp 647 6217
all 6218
all 6219
imp 6220 684
imp 6221 89
imp 6222 89
imp 350 6223
imp 6224 89
imp 6225 89
all 6226
imp 6227 89
imp 6228 89
all 6229
imp 6230 89
* 275 4446
s 6232
= 7 6233
imp 6234 89
all 6235
imp 6236 89
* 1 6233
+ 6238 5
= 351 6239
imp 6240 89
all 6241
imp 6242 89
imp 6243 89
imp 6237 6244
imp 6245 89
imp 6246 716
imp 6247 89
imp 6248 89
imp 6231 6249
imp 6250 89
imp 6251 89
imp 643 6252
imp 6253 89
imp 6254 89
imp 6201 6255
imp 6256 89
imp 6257 89
imp 6137 6258
imp 6259 89
imp 6260 89
all 6261
imp 6262 89
imp 6263 89
all 6264
imp 6265 89
imp 6266 89
all 6267
imp 6268 89
imp 6269 89
all 6270
imp 6271 89
imp 6272 89
all 6273
imp 6274 89
imp 6122 6275
imp 6122 89
imp 6277 191
imp 6278 89
imp 6276 6279
imp 6280 89
imp 6281 770
imp 6282 89
imp 6283 89
imp 272 6284
imp 6285 89
imp 6286 89
all 6287
imp 6288 89
imp 6289 89
all 6290
imp 6291 89
imp 6118 6292
all 6293
imp 6294 89
imp 6114 6295
imp 6296 89
imp 6297 89
imp 251 6298
imp 6299 89
imp 6300 89
all 6301
imp 6302 89
imp 6303 89
all 6304
imp 6305 89
imp 6306 770
imp 6307 89
imp 6308 89
imp 272 6309
imp 6310 89
imp 6311 89
all 6312
imp 6313 89
imp 6314 89
all 6315
imp 6316 89
imp 3071 6317
all 6318
imp 6319 89
imp 2164 6320
imp 6321 89
imp 6322 89
imp 251 6323
imp 6324 89
imp 6325 89
all 6326
imp 6327 89
imp 6328 89
all 6329
imp 6330 89
imp 3583 6317
all 6332
imp 6333 89
imp 3579 6334
imp 6335 89
imp 6336 89
imp 251 6337
imp 6338 89
imp 6339 89
all 6340
imp 6341 89
imp 6342 89
all 6343
imp 6344 89
imp 4600 6345
imp 6331 6346
all 6347
all 6348
= 298 702
imp 6350 89
all 6351
imp 6352 89
= 304 4446
imp 6354 89
all 6355
imp 6356 89
= 311 396
imp 6357 6358
+ 4446 1
= 6360 274
imp 6361 89
all 6362
imp 6363 89
imp 6364 320
imp 6365 89
imp 6359 6366
imp 6367 89
+ 4447 1
= 6369 274
imp 6370 89
all 6371
imp 6372 89
imp 6373 331
= 334 4184
v n33
= 169 6376
imp 6377 89
all 6378
imp 6379 89
imp 6380 390
all 6381
all 6382
s 5742
* 6384 5
s 6385
= 395 6386
imp 6387 89
all 6388
imp 6389 89
* 1 6386
+ 6391 263
= 17 6392
imp 6393 89
all 6394
imp 6395 89
imp 6396 89
imp 6390 6397
imp 6398 89
imp 6399 89
imp 6383 6400
imp 6401 89
imp 6402 89
imp 350 6403
imp 6404 89
imp 6405 89
all 6406
imp 6407 89
imp 6408 89
all 6409
imp 6410 89
imp 6411 508
imp 6412 89
imp 6413 89
imp 6375 6414
imp 6415 89
imp 6416 89
all 6417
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
imp 6357 6428
imp 6429 89
imp 6374 6430
imp 6431 89
* 5 4184
s 6433
+ 6434 1
= 6435 376
imp 6436 89
all 6437
imp 6438 89
+ 381 6433
= 127 6440
imp 6441 89
all 6442
imp 6443 89
imp 6444 89
imp 6439 6445
imp 6446 89
imp 370 6447
imp 647 6448
all 6449
all 6450
imp 6451 684
imp 6452 89
imp 6453 89
imp 350 6454
imp 6455 89
imp 6456 89
all 6457
imp 6458 89
imp 6459 89
all 6460
imp 6461 89
* 275 351
s 6463
= 7 6464
imp 6465 89
all 6466
imp 6467 89
* 1 6464
+ 6469 5
= 3859 6470
imp 6471 89
all 6472
imp 6473 89
imp 6474 89
imp 6468 6475
imp 6476 89
imp 6477 716
imp 6478 89
imp 6479 89
imp 6462 6480
imp 6481 89
imp 6482 89
imp 643 6483
imp 6484 89
imp 6485 89
imp 6432 6486
imp 6487 89
imp 6488 89
imp 6368 6489
imp 6490 89
imp 6491 89
all 6492
imp 6493 89
imp 6494 89
all 6495
imp 6496 89
imp 6497 89
all 6498
imp 6499 89
imp 6500 89
all 6501
imp 6502 89
imp 6503 89
all 6504
imp 6505 89
imp 6353 6506
imp 6353 89
imp 6508 191
imp 6509 89
imp 6507 6510
imp 6511 89
imp 6512 770
imp 6513 89
imp 6514 89
imp 272 6515
imp 6516 89
imp 6517 89
all 6518
imp 6519 89
imp 6520 89
all 6521
imp 6522 89
imp 3824 6523
all 6524
imp 6525 89
imp 3820 6526
imp 6527 89
imp 6528 89
imp 251 6529
imp 6530 89
imp 6531 89
all 6532
imp 6533 89
imp 6534 89
all 6535
imp 6536 89
imp 6537 770
imp 6538 89
imp 6539 89
imp 272 6540
imp 6541 89
imp 6542 89
all 6543
imp 6544 89
imp 6545 89
all 6546
imp 6547 89
imp 3071 6548
all 6549
imp 6550 89
imp 2164 6551
imp 6552 89
imp 6553 89
imp 251 6554
imp 6555 89
imp 6556 89
all 6557
imp 6558 89
imp 6559 89
all 6560
imp 6561 89
imp 4042 4331
all 6563
imp 6564 89
imp 487 6565
imp 6566 89
imp 6567 89
imp 251 6568
imp 6569 89
imp 6570 89
all 6571
imp 6572 89
imp 6573 89
all 6574
imp 6575 89
imp 3583 6548
all 6577
imp 6578 89
imp 3579 6579
imp 6580 89
imp 6581 89
imp 251 6582
imp 6583 89
imp 6584 89
all 6585
imp 6586 89
imp 6587 89
all 6588
imp 6589 89
imp 6576 6590
imp 6562 6591
all 6592
all 6593
all 6594
= 298 335
imp 6596 89
all 6597
imp 6598 89
= 304 351
imp 6600 89
all 6601
imp 6602 89
= 311 4446
imp 6603 6604
+ 351 1
= 6606 274
imp 6607 89
all 6608
imp 6609 89
imp 6610 320
imp 6611 89
imp 6605 6612
imp 6613 89
+ 4192 1
= 6615 274
imp 6616 89
all 6617
imp 6618 89
imp 6619 331
= 334 3851
v n34
= 169 6622
imp 6623 89
all 6624
imp 6625 89
imp 6626 390
all 6627
all 6628
s 6145
* 6630 5
s 6631
= 395 6632
imp 6633 89
all 6634
imp 6635 89
* 1 6632
+ 6637 263
= 17 6638
imp 6639 89
all 6640
imp 6641 89
imp 6642 89
imp 6636 6643
imp 6644 89
imp 6645 89
imp 6629 6646
imp 6647 89
imp 6648 89
imp 350 6649
imp 6650 89
imp 6651 89
all 6652
imp 6653 89
imp 6654 89
all 6655
imp 6656 89
imp 6657 508
imp 6658 89
imp 6659 89
imp 6621 6660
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
imp 6671 89
all 6672
imp 6673 89
imp 6603 6674
imp 6675 89
imp 6620 6676
imp 6677 89
* 275 3859
s 6679
= 7 6680
imp 6681 89
all 6682
imp 6683 89
* 1 6680
+ 6685 5
= 4184 6686
imp 6687 89
all 6688
imp 6689 89
imp 6690 89
imp 6684 6691
imp 6692 89
imp 6693 716
imp 6694 89
imp 6695 89
imp 3938 6696
imp 6697 89
imp 6698 89
imp 643 6699
imp 6700 89
imp 6701 89
imp 6678 6702
imp 6703 89
imp 6704 89
imp 6614 6705
imp 6706 89
imp 6707 89
all 6708
imp 6709 89
imp 6710 89
all 6711
imp 6712 89
imp 6713 89
all 6714
imp 6715 89
imp 6716 89
all 6717
imp 6718 89
imp 6719 89
all 6720
imp 6721 89
imp 6599 6722
imp 6599 89
imp 6724 191
imp 6725 89
imp 6723 6726
imp 6727 89
imp 6728 770
imp 6729 89
imp 6730 89
imp 272 6731
imp 6732 89
imp 6733 89
all 6734
imp 6735 89
imp 6736 89
all 6737
imp 6738 89
imp 3824 6739
all 6740
imp 6741 89
imp 3820 6742
imp 6743 89
imp 6744 89
imp 251 6745
imp 6746 89
imp 6747 89
all 6748
imp 6749 89
imp 6750 89
all 6751
imp 6752 89
imp 6753 770
imp 6754 89
imp 6755 89
imp 272 6756
imp 6757 89
imp 6758 89
all 6759
imp 6760 89
imp 6761 89
all 6762
imp 6763 89
imp 3071 6764
all 6765
imp 6766 89
imp 2164 6767
imp 6768 89
imp 6769 89
imp 251 6770
imp 6771 89
imp 6772 89
all 6773
imp 6774 89
imp 6775 89
all 6776
imp 6777 89
imp 4060 3956
imp 6779 89
imp 6780 89
imp 643 6781
imp 6782 89
imp 6783 89
imp 3908 6784
imp 6785 89
imp 6786 89
imp 3843 6787
imp 6788 89
imp 6789 89
all 6790
imp 6791 89
imp 6792 89
all 6793
imp 6794 89
imp 6795 89
all 6796
imp 6797 89
imp 6798 89
all 6799
imp 6800 89
imp 6801 89
all 6802
imp 6803 89
imp 3828 6804
imp 6805 3986
imp 6806 89
imp 6807 770
imp 6808 89
imp 6809 89
imp 272 6810
imp 6811 89
imp 6812 89
all 6813
imp 6814 89
imp 6815 89
all 6816
imp 6817 89
imp 4042 6818
all 6819
imp 6820 89
imp 487 6821
imp 6822 89
imp 6823 89
imp 251 6824
imp 6825 89
imp 6826 89
all 6827
imp 6828 89
imp 6829 89
all 6830
imp 6831 89
imp 3583 6764
all 6833
imp 6834 89
imp 3579 6835
imp 6836 89
imp 6837 89
imp 251 6838
imp 6839 89
imp 6840 89
all 6841
imp 6842 89
imp 6843 89
all 6844
imp 6845 89
imp 6832 6846
imp 6778 6847
all 6848
all 6849
all 6850
all 6851
* 275 4184
s 6853
= 7 6854
imp 6855 89
all 6856
imp 6857 89
* 1 6854
+ 6859 5
= 3851 6860
imp 6861 89
all 6862
imp 6863 89
imp 6864 89
imp 6858 6865
imp 6866 89
imp 6867 716
imp 6868 89
imp 6869 89
imp 3938 6870
imp 6871 89
imp 6872 89
imp 643 6873
imp 6874 89
imp 6875 89
imp 3908 6876
imp 6877 89
imp 6878 89
imp 3843 6879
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
imp 6893 89
all 6894
imp 6895 89
imp 3828 6896
imp 6897 3986
imp 6898 89
imp 6899 770
imp 6900 89
imp 6901 89
imp 272 6902
imp 6903 89
imp 6904 89
all 6905
imp 6906 89
imp 6907 89
all 6908
imp 6909 89
imp 3824 6910
all 6911
imp 6912 89
imp 3820 6913
imp 6914 89
imp 6915 89
imp 251 6916
imp 6917 89
imp 6918 89
all 6919
imp 6920 89
imp 6921 89
all 6922
imp 6923 89
imp 6924 770
imp 6925 89
imp 6926 89
imp 272 6927
imp 6928 89
imp 6929 89
all 6930
imp 6931 89
imp 6932 89
all 6933
imp 6934 89
imp 3071 6935
all 6936
imp 6937 89
imp 2164 6938
imp 6939 89
imp 6940 89
imp 251 6941
imp 6942 89
imp 6943 89
all 6944
imp 6945 89
imp 6946 89
all 6947
imp 6948 89
imp 4060 5530
imp 6950 89
imp 6951 89
imp 643 6952
imp 6953 89
imp 6954 89
imp 3157 6955
imp 6956 89
imp 6957 89
imp 3093 6958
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
imp 6969 89
all 6970
imp 6971 89
imp 6972 89
all 6973
imp 6974 89
imp 4046 6975
imp 6976 4090
imp 6977 89
imp 6978 770
imp 6979 89
imp 6980 89
imp 272 6981
imp 6982 89
imp 6983 89
all 6984
imp 6985 89
imp 6986 89
all 6987
imp 6988 89
imp 4042 6989
all 6990
imp 6991 89
imp 487 6992
imp 6993 89
imp 6994 89
imp 251 6995
imp 6996 89
imp 6997 89
all 6998
imp 6999 89
imp 7000 89
all 7001
imp 7002 89
imp 3583 6935
all 7004
imp 7005 89
imp 3579 7006
imp 7007 89
imp 7008 89
imp 251 7009
imp 7010 89
imp 7011 89
all 7012
imp 7013 89
imp 7014 89
all 7015
imp 7016 89
imp 7003 7017
imp 6949 7018
all 7019
all 7020
all 7021
all 7022
all 7023
= 5426 3946
imp 7025 89
all 7026
imp 7027 89
imp 7028 89
imp 3944 7029
imp 7030 89
imp 7031 716
imp 7032 89
imp 7033 89
imp 3938 7034
imp 7035 89
imp 7036 89
imp 643 7037
imp 7038 89
imp 7039 89
imp 3908 7040
imp 7041 89
imp 7042 89
imp 3843 7043
imp 7044 89
imp 7045 89
all 7046
imp 7047 89
imp 7048 89
all 7049
imp 7050 89
imp 7051 89
all 7052
imp 7053 89
imp 7054 89
all 7055
imp 7056 89
imp 7057 89
all 7058
imp 7059 89
imp 3828 7060
imp 7061 3986
imp 7062 89
imp 7063 770
imp 7064 89
imp 7065 89
imp 272 7066
imp 7067 89
imp 7068 89
all 7069
imp 7070 89
imp 7071 89
all 7072
imp 7073 89
imp 3824 7074
all 7075
imp 7076 89
imp 3820 7077
imp 7078 89
imp 7079 89
imp 251 7080
imp 7081 89
imp 7082 89
all 7083
imp 7084 89
imp 7085 89
all 7086
imp 7087 89
imp 7088 770
imp 7089 89
imp 7090 89
imp 272 7091
imp 7092 89
imp 7093 89
all 7094
imp 7095 89
imp 7096 89
all 7097
imp 7098 89
imp 3071 7099
all 7100
imp 7101 89
imp 2164 7102
imp 7103 89
imp 7104 89
imp 251 7105
imp 7106 89
imp 7107 89
all 7108
imp 7109 89
imp 7110 89
all 7111
imp 7112 89
= 4446 3279
imp 7114 89
all 7115
imp 7116 89
imp 7117 89
imp 3277 7118
imp 7119 89
imp 7120 716
imp 7121 89
imp 7122 89
imp 4060 7123
imp 7124 89
imp 7125 89
imp 643 7126
imp 7127 89
imp 7128 89
imp 3157 7129
imp 7130 89
imp 7131 89
imp 3093 7132
imp 7133 89
imp 7134 89
all 7135
imp 7136 89
imp 7137 89
all 7138
imp 7139 89
imp 7140 89
all 7141
imp 7142 89
imp 7143 89
all 7144
imp 7145 89
imp 7146 89
all 7147
imp 7148 89
imp 4046 7149
imp 7150 4090
imp 7151 89
imp 7152 770
imp 7153 89
imp 7154 89
imp 272 7155
imp 7156 89
imp 7157 89
all 7158
imp 7159 89
imp 7160 89
all 7161
imp 7162 89
imp 4042 7163
all 7164
imp 7165 89
imp 487 7166
imp 7167 89
imp 7168 89
imp 251 7169
imp 7170 89
imp 7171 89
all 7172
imp 7173 89
imp 7174 89
all 7175
imp 7176 89
imp 3583 7099
all 7178
imp 7179 89
imp 3579 7180
imp 7181 89
imp 7182 89
imp 251 7183
imp 7184 89
imp 7185 89
all 7186
imp 7187 89
imp 7188 89
all 7189
imp 7190 89
imp 7177 7191
imp 7113 7192
all 7193
all 7194
all 7195
all 7196
all 7197
all 7198
spec 4140 310 4630
spec 7199 471 7200
spec 7024 263 7201
spec 6852 127 7202
spec 6595 112 7203
spec 6349 17 7204
spec 6102 5 7205
spec 5699 1 7206
mp 4038 7207 4630
mp 4117 7208 4630
mp 4131 5616 7209
intro 7210
mp 5615 4630 7211
intro 7212
gen 7213
mp 4959 5363 7214
intro 7215
dne 7216
mp 4957 4630 7217
intro 7218
gen 7219
mp 4372 4630 7220
intro 7221
dne 7222
intro 7223
gen 7224
mp 4396 4931 7225
gen 7226
gen 7227
gen 7228
gen 7229
gen 7230
intro 7231
s 2390
+ 7233 1
= 7234 5366
imp 7235 89
all 7236
imp 7237 89
+ 5371 2390
= 17 7239
imp 7240 89
all 7241
imp 7242 89
imp 7243 89
imp 7238 7244
imp 7245 89
imp 7246 5601
imp 7247 89
imp 7248 89
imp 251 7249
imp 7250 89
imp 7251 89
all 7252
imp 7253 89
imp 7254 89
all 7255
imp 7256 89
+ 471 263
s 7258
+ 7259 1
= 7260 6068
imp 7261 89
all 7262
imp 7263 89
+ 6073 7258
= 17 7265
imp 7266 89
all 7267
imp 7268 89
imp 7269 89
imp 7264 7270
imp 7271 89
imp 7272 6088
imp 7273 89
imp 7274 89
imp 251 7275
imp 7276 89
imp 7277 89
all 7278
imp 7279 89
imp 7280 89
all 7281
imp 7282 89
= 169 1799
imp 7284 89
all 7285
imp 7286 89
= 7 1376
imp 7288 89
all 7289
imp 7290 89
* 1 1376
+ 7292 5
= 471 7293
imp 7294 89
all 7295
imp 7296 89
imp 7297 89
imp 7291 7298
imp 7299 89
imp 7300 370
imp 7287 7301
all 7302
all 7303
imp 7304 89
imp 7272 7305
imp 7306 89
imp 7307 89
all 7308
imp 7309 89
imp 7310 89
all 7311
s 275
* 7313 5
s 7314
= 273 7315
imp 7316 89
all 7317
imp 7318 89
* 1 7315
+ 7320 112
= 17 7321
imp 7322 89
all 7323
imp 7324 89
imp 7325 89
imp 7319 7326
imp 7327 89
= 169 2215
imp 7329 89
all 7330
imp 7331 89
imp 1506 370
imp 7332 7333
all 7334
all 7335
imp 7336 89
imp 7328 7337
imp 7338 89
imp 7339 89
all 7340
imp 7341 89
imp 7342 89
all 7343
imp 7344 89
= 291 1665
imp 7346 89
all 7347
imp 7348 89
imp 7349 89
imp 1663 7350
imp 7351 89
imp 7352 370
imp 1657 7353
all 7354
all 7355
imp 7356 89
imp 1653 7357
imp 7358 89
imp 7359 89
all 7360
imp 7361 89
imp 7362 89
all 7363
imp 7364 89
all 7365
all 7366
spec 1688 5 4630
spec 7367 1 7368
spec 1686 433 7369
spec 7345 2847 7370
+ 310 471
s 7372
+ 7373 1
= 7374 7315
imp 7375 89
all 7376
imp 7377 89
+ 7320 7372
= 17 7379
imp 7380 89
all 7381
imp 7382 89
imp 7383 89
imp 7378 7384
imp 7385 89
= 7 1799
imp 7387 89
all 7388
imp 7389 89
imp 7390 6317
all 7391
imp 7392 89
imp 7386 7393
imp 7394 89
imp 7395 89
imp 251 7396
imp 7397 89
imp 7398 89
all 7399
imp 7400 89
imp 7401 89
all 7402
imp 7403 89
+ 274 310
s 7405
+ 7406 1
= 7407 2627
imp 7408 89
all 7409
imp 7410 89
+ 2632 7405
= 17 7412
imp 7413 89
all 7414
imp 7415 89
imp 7416 89
imp 7411 7417
imp 7418 89
= 7 2215
imp 7420 89
all 7421
imp 7422 89
= 273 670
imp 7424 89
all 7425
imp 7426 89
+ 675 112
= 17 7428
imp 7429 89
all 7430
imp 7431 89
imp 7432 89
imp 7427 7433
imp 7434 89
= 7 425
imp 7436 89
all 7437
imp 7438 89
imp 7439 6523
all 7440
imp 7441 89
imp 7435 7442
imp 7443 89
imp 7444 89
imp 251 7445
imp 7446 89
imp 7447 89
all 7448
imp 7449 89
imp 7450 89
all 7451
imp 7452 89
imp 7453 770
imp 7454 89
imp 7455 89
imp 272 7456
imp 7457 89
imp 7458 89
all 7459
imp 7460 89
imp 7461 89
all 7462
imp 7463 89
imp 7423 7464
all 7465
imp 7466 89
imp 7419 7467
imp 7468 89
imp 7469 89
imp 251 7470
imp 7471 89
imp 7472 89
all 7473
imp 7474 89
imp 7475 89
all 7476
imp 7477 89
= 112 244
imp 7479 89
all 7480
imp 7481 89
imp 7482 89
imp 242 7483
imp 7484 89
= 112 7379
imp 7486 89
all 7487
imp 7488 89
imp 7489 89
imp 7378 7490
imp 7491 89
= 471 265
imp 7493 89
all 7494
imp 7495 89
imp 7496 89
imp 262 7497
imp 7498 89
= 471 762
imp 7500 89
all 7501
imp 7502 89
imp 7503 89
imp 760 7504
imp 7505 89
imp 7506 89
imp 6306 7507
imp 7508 89
imp 7509 89
imp 7499 7510
imp 7511 89
imp 7512 89
all 7513
imp 7514 89
imp 7515 89
all 7516
imp 7517 89
imp 7390 7518
all 7519
imp 7520 89
imp 7492 7521
imp 7522 89
imp 7523 89
imp 7485 7524
imp 7525 89
imp 7526 89
all 7527
imp 7528 89
spec 7476 5 4630
spec 7527 1 4630
* 51 112
s 7532
= 231 7533
imp 7534 89
all 7535
imp 7536 89
* 1 7533
+ 7538 0
= 127 7539
imp 7540 89
all 7541
imp 7542 89
imp 7543 89
imp 7537 7544
imp 7545 89
= 231 1159
imp 7547 89
all 7548
imp 7549 89
= 231 275
imp 7551 89
all 7552
imp 7553 89
* 51 127
s 7555
= 7 7556
imp 7557 89
all 7558
imp 7559 89
* 1 7556
+ 7561 5
= 263 7562
imp 7563 89
all 7564
imp 7565 89
imp 7566 89
imp 7560 7567
imp 7568 89
* 51 17
s 7570
= 7 7571
imp 7572 89
all 7573
imp 7574 89
* 1 7571
+ 7576 5
= 112 7577
imp 7578 89
all 7579
imp 7580 89
imp 7581 89
imp 7575 7582
imp 7583 89
imp 7569 7584
imp 7554 7585
spec 7303 0 4630
spec 7586 0 7587
spec 235 471 4630
mp 7550 7588 7589
mp 7546 7590 4630
mp 251 4630 7591
mp 7272 4630 4630
= 1 310
imp 7594 89
* 256 471
s 7596
= 169 7597
imp 7598 89
all 7599
imp 7600 89
* 1 7597
+ 7602 17
= 310 7603
imp 7604 89
all 7605
imp 7606 89
imp 7607 89
imp 7601 7608
imp 7609 89
* 754 471
s 7611
= 753 7612
imp 7613 89
all 7614
imp 7615 89
* 1 7612
+ 7617 18
= 310 7618
imp 7619 89
all 7620
imp 7621 89
imp 7622 89
imp 7616 7623
imp 7624 89
imp 7625 89
imp 5903 7626
imp 7627 89
imp 7628 89
imp 7610 7629
imp 7630 89
imp 7631 89
all 7632
imp 7633 89
imp 7634 89
all 7635
* 256 310
s 7637
= 169 7638
imp 7639 89
all 7640
imp 7641 89
* 1 7638
+ 7643 17
= 274 7644
imp 7645 89
all 7646
imp 7647 89
imp 7648 89
imp 7642 7649
imp 7650 89
* 754 310
s 7652
= 753 7653
imp 7654 89
all 7655
imp 7656 89
* 1 7653
+ 7658 18
= 274 7659
imp 7660 89
all 7661
imp 7662 89
imp 7663 89
imp 7657 7664
imp 7665 89
imp 7666 89
imp 6306 7667
imp 7668 89
imp 7669 89
imp 7651 7670
imp 7671 89
imp 7672 89
all 7673
imp 7674 89
imp 7675 89
all 7676
imp 7677 89
imp 295 7678
spec 7679 1 4630
mp 5658 7680 4630
* 433 263
s 7682
= 169 7683
imp 7684 89
all 7685
imp 7686 89
* 1 7683
+ 7688 17
= 471 7689
imp 7690 89
all 7691
imp 7692 89
imp 7693 89
imp 7687 7694
imp 7695 89
= 3074 585
imp 7697 89
all 7698
imp 7699 89
imp 2879 6217
all 7701
all 7702
imp 7703 3260
imp 7704 89
imp 7705 89
imp 350 7706
imp 7707 89
imp 7708 89
all 7709
imp 7710 89
imp 7711 89
all 7712
imp 7713 89
imp 7714 6249
imp 7715 89
imp 7716 89
imp 3228 7717
imp 7718 89
imp 7719 89
imp 6201 7720
imp 7721 89
imp 7722 89
imp 6137 7723
imp 7724 89
imp 7725 89
all 7726
imp 7727 89
imp 7728 89
all 7729
imp 7730 89
imp 7731 89
all 7732
imp 7733 89
imp 7734 89
all 7735
imp 7736 89
imp 7737 89
all 7738
imp 7739 89
imp 7700 7740
imp 7700 89
imp 7742 191
imp 7743 89
imp 7741 7744
imp 7745 89
imp 7746 770
imp 7747 89
imp 7748 89
imp 272 7749
imp 7750 89
imp 7751 89
all 7752
imp 7753 89
imp 7754 89
all 7755
imp 7756 89
imp 6118 7757
all 7758
imp 7759 89
imp 6114 7760
imp 7761 89
imp 7762 89
imp 251 7763
imp 7764 89
imp 7765 89
all 7766
imp 7767 89
imp 7768 89
all 7769
imp 7770 89
* 1755 263
s 7772
= 753 7773
imp 7774 89
all 7775
imp 7776 89
* 1 7773
+ 7778 18
= 471 7779
imp 7780 89
all 7781
imp 7782 89
imp 7783 89
imp 7777 7784
imp 7785 89
imp 7786 89
imp 7771 7787
imp 7788 89
imp 7789 89
imp 7696 7790
imp 7791 89
imp 7792 89
all 7793
imp 7794 89
imp 7795 89
all 7796
imp 7797 89
* 394 471
s 7799
= 169 7800
imp 7801 89
all 7802
imp 7803 89
* 1 7800
+ 7805 17
= 310 7806
imp 7807 89
all 7808
imp 7809 89
imp 7810 89
imp 7804 7811
imp 7812 89
= 5931 702
imp 7814 89
all 7815
imp 7816 89
imp 916 6448
all 7818
all 7819
imp 7820 936
imp 7821 89
imp 7822 89
imp 350 7823
imp 7824 89
imp 7825 89
all 7826
imp 7827 89
imp 7828 89
all 7829
imp 7830 89
imp 7831 6480
imp 7832 89
imp 7833 89
imp 5994 7834
imp 7835 89
imp 7836 89
imp 6432 7837
imp 7838 89
imp 7839 89
imp 6368 7840
imp 7841 89
imp 7842 89
all 7843
imp 7844 89
imp 7845 89
all 7846
imp 7847 89
imp 7848 89
all 7849
imp 7850 89
imp 7851 89
all 7852
imp 7853 89
imp 7854 89
all 7855
imp 7856 89
imp 7817 7857
imp 7817 89
imp 7859 191
imp 7860 89
imp 7858 7861
imp 7862 89
imp 7863 770
imp 7864 89
imp 7865 89
imp 272 7866
imp 7867 89
imp 7868 89
all 7869
imp 7870 89
imp 7871 89
all 7872
imp 7873 89
imp 7439 7874
all 7875
imp 7876 89
imp 7435 7877
imp 7878 89
imp 7879 89
imp 251 7880
imp 7881 89
imp 7882 89
all 7883
imp 7884 89
imp 7885 89
all 7886
imp 7887 89
* 2347 471
s 7889
= 753 7890
imp 7891 89
all 7892
imp 7893 89
* 1 7890
+ 7895 18
= 310 7896
imp 7897 89
all 7898
imp 7899 89
imp 7900 89
imp 7894 7901
imp 7902 89
imp 7903 89
imp 7888 7904
imp 7905 89
imp 7906 89
imp 7813 7907
imp 7908 89
imp 7909 89
all 7910
imp 7911 89
imp 7912 89
all 7913
imp 7914 89
= 273 7683
imp 7916 89
all 7917
imp 7918 89
+ 7688 112
= 471 7920
imp 7921 89
all 7922
imp 7923 89
imp 7924 89
imp 7919 7925
imp 7926 89
s 135
+ 7928 1
= 7929 7773
imp 7930 89
all 7931
imp 7932 89
+ 7778 135
= 471 7934
imp 7935 89
all 7936
imp 7937 89
imp 7938 89
imp 7933 7939
imp 7940 89
imp 7941 89
imp 7771 7942
imp 7943 89
imp 7944 89
imp 7927 7945
imp 7946 89
imp 7947 89
all 7948
imp 7949 89
spec 7913 5 4630
spec 7948 1 4630
= 273 2215
imp 7953 89
all 7954
imp 7955 89
= 434 550
imp 7957 89
all 7958
imp 7959 89
* 433 310
s 7961
= 7 7962
imp 7963 89
all 7964
imp 7965 89
* 1 7962
+ 7967 5
= 274 7968
imp 7969 89
all 7970
imp 7971 89
imp 7972 89
imp 7966 7973
imp 7974 89
= 7 7683
imp 7976 89
all 7977
imp 7978 89
+ 7688 5
= 471 7980
imp 7981 89
all 7982
imp 7983 89
imp 7984 89
imp 7979 7985
imp 7986 89
imp 7975 7987
imp 7960 7988
imp 2287 1705
all 7990
spec 7991 17 4630
spec 7989 5 7992
mp 7956 7993 4630
mp 7610 7994 4630
mp 272 4630 7995
mp 5903 4630 4630
+ 754 1
= 7998 2215
imp 7999 89
all 8000
imp 8001 89
= 2677 550
imp 8003 89
all 8004
imp 8005 89
* 1755 310
s 8007
= 7 8008
imp 8009 89
all 8010
imp 8011 89
* 1 8008
+ 8013 5
= 274 8014
imp 8015 89
all 8016
imp 8017 89
imp 8018 89
imp 8012 8019
imp 8020 89
= 7 7773
imp 8022 89
all 8023
imp 8024 89
+ 7778 5
= 471 8026
imp 8027 89
all 8028
imp 8029 89
imp 8030 89
imp 8025 8031
imp 8032 89
imp 8021 8033
imp 8006 8034
spec 7991 168 4630
spec 8035 8 8036
= 273 1120
imp 8038 89
all 8039
imp 8040 89
= 434 5
imp 8042 89
all 8043
imp 8044 89
= 2677 6
imp 8046 89
all 8047
imp 8048 89
imp 8045 8049
spec 175 168 4630
spec 8050 291 8051
mp 8041 8052 4630
mp 8002 8037 8053
mp 7625 8054 4630
mp 769 7997 8055
intro 8056
mp 5905 7996 8057
intro 8058
mp 5908 7952 8059
intro 8060
mp 7950 7951 8061
intro 8062
intro 8063
mp 7625 4630 4630
intro 8065
intro 8066
mp 7627 4630 8067
intro 8068
dne 8069
mp 7625 8064 8070
intro 8071
intro 7997
intro 8073
mp 7627 4630 8074
intro 8075
dne 8076
mp 5903 8072 8077
intro 8078
mp 7628 4630 4630
intro 8080
intro 8081
mp 7630 4630 8082
intro 8083
dne 8084
mp 7628 8079 8085
intro 8086
mp 7610 4630 4630
intro 8088
intro 8089
mp 7630 4630 8090
intro 8091
dne 8092
mp 7610 8087 8093
intro 8094
mp 7631 8095 4630
mp 7915 4630 8096
intro 8097
gen 8098
mp 7633 4630 8099
intro 8100
dne 8101
mp 7798 4630 8102
intro 8103
gen 8104
mp 7636 7681 8105
intro 8106
dne 8107
intro 8108
= 8 274
imp 8110 89
all 8111
imp 8112 89
spec 210 1 4630
spec 209 310 8114
spec 1269 1 4630
spec 1268 310 8116
mp 6085 8117 4630
mp 8113 8115 8118
mp 7595 8119 4630
mp 5658 8109 8120
mp 5914 4630 8121
intro 8122
= 169 1379
imp 8124 89
all 8125
imp 8126 89
* 1 1379
+ 8128 17
= 471 8129
imp 8130 89
all 8131
imp 8132 89
imp 8133 89
imp 8127 8134
imp 8135 89
* 754 263
s 8137
= 753 8138
imp 8139 89
all 8140
imp 8141 89
* 1 8138
+ 8143 18
= 471 8144
imp 8145 89
all 8146
imp 8147 89
imp 8148 89
imp 8142 8149
imp 8150 89
imp 8151 89
imp 6306 8152
imp 8153 89
imp 8154 89
imp 8136 8155
imp 8156 89
imp 8157 89
all 8158
imp 8159 89
imp 8160 89
all 8161
imp 8162 89
= 1 5
refl 1
law 8165
subst 8164 1 310 4630 8166
+ 275 1
* 1799 112
s 8169
= 8168 8170
imp 8171 89
all 8172
imp 8173 89
* 1 8170
+ 8175 274
= 127 8176
imp 8177 89
all 8178
imp 8179 89
imp 8180 89
imp 8174 8181
imp 8182 89
+ 112 435
s 8184
+ 8185 1
= 8186 312
imp 8187 89
all 8188
imp 8189 89
= 395 585
imp 8191 89
all 8192
imp 8193 89
imp 8194 534
= 4423 263
imp 8196 89
all 8197
imp 8198 89
+ 3108 112
= 8200 274
= 434 4449
imp 8202 89
all 8203
imp 8204 89
+ 4454 127
= 17 8206
imp 8207 89
all 8208
imp 8209 89
imp 8210 89
imp 8205 8211
imp 8212 89
imp 8213 89
imp 4445 8214
imp 8215 89
imp 8216 89
imp 350 8217
imp 8218 89
imp 8219 89
all 8220
imp 8221 89
imp 8222 89
all 8223
imp 8224 89
imp 8225 619
imp 8226 89
imp 8227 89
imp 577 8228
imp 8229 89
imp 8230 89
imp 8201 8231
imp 8232 89
imp 8233 89
all 8234
imp 8235 89
imp 8236 89
all 8237
imp 8238 89
imp 8239 89
all 8240
imp 8241 89
imp 8242 89
all 8243
imp 8244 89
imp 8199 8245
imp 8246 89
imp 8195 8247
imp 8248 89
imp 3642 5498
all 8250
all 8251
imp 8252 5959
imp 8253 89
imp 8254 89
imp 350 8255
imp 8256 89
imp 8257 89
all 8258
imp 8259 89
imp 8260 89
all 8261
imp 8262 89
imp 8263 5530
imp 8264 89
imp 8265 89
imp 8249 8266
imp 8267 89
imp 8268 89
imp 5482 8269
imp 8270 89
imp 8271 89
imp 5418 8272
imp 8273 89
imp 8274 89
all 8275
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
imp 8190 8289
imp 8190 89
imp 8291 191
imp 8292 89
imp 8290 8293
imp 8294 89
imp 8295 770
imp 8296 89
imp 8297 89
imp 272 8298
imp 8299 89
imp 8300 89
all 8301
imp 8302 89
imp 8303 89
all 8304
imp 8305 89
imp 5399 8306
all 8307
imp 8308 89
imp 5395 8309
imp 8310 89
imp 8311 89
imp 251 8312
imp 8313 89
imp 8314 89
all 8315
imp 8316 89
imp 8317 89
all 8318
imp 8319 89
+ 274 5
s 8321
+ 8322 1
* 2625 112
s 8324
= 8323 8325
imp 8326 89
all 8327
imp 8328 89
* 1 8325
+ 8330 8321
= 127 8331
imp 8332 89
all 8333
imp 8334 89
imp 8335 89
imp 8329 8336
imp 8337 89
imp 8338 89
imp 8320 8339
imp 8340 89
imp 8341 89
imp 8183 8342
imp 8343 89
imp 8344 89
all 8345
imp 8346 89
* 2215 127
s 8348
= 169 8349
imp 8350 89
all 8351
imp 8352 89
* 1 8349
+ 8354 17
= 263 8355
imp 8356 89
all 8357
imp 8358 89
imp 8359 89
imp 8353 8360
imp 8361 89
+ 112 667
s 8363
+ 8364 1
= 8365 305
imp 8366 89
all 8367
imp 8368 89
= 395 702
imp 8370 89
all 8371
imp 8372 89
imp 8373 534
= 4168 263
imp 8375 89
all 8376
imp 8377 89
+ 3638 112
= 8379 274
= 434 4194
imp 8381 89
all 8382
imp 8383 89
+ 4199 127
= 17 8385
imp 8386 89
all 8387
imp 8388 89
imp 8389 89
imp 8384 8390
imp 8391 89
imp 8392 89
imp 4191 8393
imp 8394 89
imp 8395 89
imp 350 8396
imp 8397 89
imp 8398 89
all 8399
imp 8400 89
imp 8401 89
all 8402
imp 8403 89
imp 8404 619
imp 8405 89
imp 8406 89
imp 577 8407
imp 8408 89
imp 8409 89
imp 8380 8410
imp 8411 89
imp 8412 89
all 8413
imp 8414 89
imp 8415 89
all 8416
imp 8417 89
imp 8418 89
all 8419
imp 8420 89
imp 8421 89
all 8422
imp 8423 89
imp 8378 8424
imp 8425 89
imp 8374 8426
imp 8427 89
imp 3104 5814
all 8429
all 8430
= 434 3111
imp 8432 89
all 8433
imp 8434 89
+ 3116 127
= 17 8436
imp 8437 89
all 8438
imp 8439 89
imp 8440 89
imp 8435 8441
imp 8442 89
imp 8443 89
imp 8431 8444
imp 8445 89
imp 8446 89
imp 350 8447
imp 8448 89
imp 8449 89
all 8450
imp 8451 89
imp 8452 89
all 8453
imp 8454 89
imp 8455 5846
imp 8456 89
imp 8457 89
imp 8428 8458
imp 8459 89
imp 8460 89
imp 5798 8461
imp 8462 89
imp 8463 89
imp 5734 8464
imp 8465 89
imp 8466 89
all 8467
imp 8468 89
imp 8469 89
all 8470
imp 8471 89
imp 8472 89
all 8473
imp 8474 89
imp 8475 89
all 8476
imp 8477 89
imp 8478 89
all 8479
imp 8480 89
imp 8369 8481
imp 8369 89
imp 8483 191
imp 8484 89
imp 8482 8485
imp 8486 89
imp 8487 770
imp 8488 89
imp 8489 89
imp 272 8490
imp 8491 89
imp 8492 89
all 8493
imp 8494 89
imp 8495 89
all 8496
imp 8497 89
imp 5715 8498
all 8499
imp 8500 89
imp 5711 8501
imp 8502 89
imp 8503 89
imp 251 8504
imp 8505 89
imp 8506 89
all 8507
imp 8508 89
imp 8509 89
all 8510
imp 8511 89
* 2291 127
s 8513
= 753 8514
imp 8515 89
all 8516
imp 8517 89
* 1 8514
+ 8519 18
= 263 8520
imp 8521 89
all 8522
imp 8523 89
imp 8524 89
imp 8518 8525
imp 8526 89
imp 8527 89
imp 8512 8528
imp 8529 89
imp 8530 89
imp 8362 8531
imp 8532 89
imp 8533 89
all 8534
imp 8535 89
imp 8536 89
spec 8537 471 4630
* 275 17
s 8539
= 1853 8540
imp 8541 89
all 8542
imp 8543 89
* 1 8540
+ 8545 310
= 112 8546
imp 8547 89
all 8548
imp 8549 89
imp 8550 89
imp 8544 8551
imp 8552 89
= 8168 552
imp 8554 89
all 8555
imp 8556 89
+ 557 274
= 17 8558
imp 8559 89
all 8560
imp 8561 89
imp 8562 89
imp 8557 8563
imp 8564 89
+ 112 299
s 8566
+ 8567 1
= 8568 425
imp 8569 89
all 8570
imp 8571 89
= 395 305
imp 8573 89
all 8574
imp 8575 89
imp 8576 534
= 315 263
imp 8578 89
all 8579
imp 8580 89
+ 335 112
= 8582 274
= 434 399
imp 8584 89
all 8585
imp 8586 89
+ 404 127
= 17 8588
imp 8589 89
all 8590
imp 8591 89
imp 8592 89
imp 8587 8593
imp 8594 89
imp 8595 89
imp 393 8596
imp 8597 89
imp 8598 89
imp 350 8599
imp 8600 89
imp 8601 89
all 8602
imp 8603 89
imp 8604 89
all 8605
imp 8606 89
imp 8607 619
imp 8608 89
imp 8609 89
imp 577 8610
imp 8611 89
imp 8612 89
imp 8583 8613
imp 8614 89
imp 8615 89
all 8616
imp 8617 89
imp 8618 89
all 8619
imp 8620 89
imp 8621 89
all 8622
imp 8623 89
imp 8624 89
all 8625
imp 8626 89
imp 8581 8627
imp 8628 89
imp 8577 8629
imp 8630 89
imp 3173 3924
all 8632
all 8633
imp 8634 3193
imp 8635 89
imp 8636 89
imp 350 8637
imp 8638 89
imp 8639 89
all 8640
imp 8641 89
imp 8642 89
all 8643
imp 8644 89
imp 8645 3956
imp 8646 89
imp 8647 89
imp 8631 8648
imp 8649 89
imp 8650 89
imp 3908 8651
imp 8652 89
imp 8653 89
imp 3843 8654
imp 8655 89
imp 8656 89
all 8657
imp 8658 89
imp 8659 89
all 8660
imp 8661 89
imp 8662 89
all 8663
imp 8664 89
imp 8665 89
all 8666
imp 8667 89
imp 8668 89
all 8669
imp 8670 89
imp 8572 8671
imp 8572 89
imp 8673 191
imp 8674 89
imp 8672 8675
imp 8676 89
imp 8677 770
imp 8678 89
imp 8679 89
imp 272 8680
imp 8681 89
imp 8682 89
all 8683
imp 8684 89
imp 8685 89
all 8686
imp 8687 89
imp 3824 8688
all 8689
imp 8690 89
imp 8565 8691
imp 8692 89
imp 8693 89
imp 251 8694
imp 8695 89
imp 8696 89
all 8697
imp 8698 89
imp 8699 89
all 8700
imp 8701 89
* 7313 17
s 8703
= 7374 8704
imp 8705 89
all 8706
imp 8707 89
* 1 8704
+ 8709 7372
= 112 8710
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
imp 8553 8721
imp 8722 89
spec 8345 263 4630
* 275 127
s 8725
= 1853 8726
imp 8727 89
all 8728
imp 8729 89
* 1 8726
+ 8731 310
= 263 8732
imp 8733 89
all 8734
imp 8735 89
imp 8736 89
imp 8730 8737
imp 8738 89
= 8168 275
imp 8740 89
all 8741
imp 8742 89
+ 1799 1
= 8744 1799
imp 8745 89
all 8746
imp 8747 89
* 1799 263
s 8749
= 7 8750
imp 8751 89
all 8752
imp 8753 89
* 1 8750
+ 8755 5
= 471 8756
imp 8757 89
all 8758
imp 8759 89
imp 8760 89
imp 8754 8761
imp 8762 89
= 7 8170
imp 8764 89
all 8765
imp 8766 89
+ 8175 5
= 127 8768
imp 8769 89
all 8770
imp 8771 89
imp 8772 89
imp 8767 8773
imp 8774 89
imp 8763 8775
imp 8748 8776
imp 1506 1719
imp 7332 8778
all 8779
spec 8780 310 4630
spec 8777 471 8781
spec 92 1159 4630
mp 8743 8782 8783
mp 8739 8784 4630
mp 8553 4630 8785
mp 8702 4630 4630
mp 8717 8787 4630
intro 8788
mp 8720 8786 8789
intro 8790
mp 8723 8724 8791
intro 8792
mp 8347 8538 8793
intro 8794
subst 8163 310 1 8167 8795
mp 5914 4630 8796
intro 8797
mp 7595 8123 8798
intro 8799
dne 8800
intro 8801
gen 8802
mp 6087 7593 8803
intro 8804
mp 7274 7592 8805
intro 8806
mp 7277 7531 8807
intro 8808
mp 7529 7530 8809
intro 8810
intro 8811
mp 7304 4630 4630
intro 8813
intro 8814
mp 7306 4630 8815
intro 8816
dne 8817
mp 7304 8812 8818
intro 8819
intro 7593
intro 8821
mp 7306 4630 8822
intro 8823
dne 8824
mp 7272 8820 8825
intro 8826
mp 7307 8827 4630
mp 7478 4630 8828
intro 8829
gen 8830
mp 7309 4630 8831
intro 8832
dne 8833
mp 7404 4630 8834
intro 8835
gen 8836
mp 7312 7371 8837
intro 8838
dne 8839
intro 8840
mp 4026 4630 4630
intro 8842
intro 8843
mp 4028 4630 8844
intro 8845
dne 8846
mp 4026 8841 8847
intro 8848
mp 2164 4630 4630
intro 8850
intro 8851
mp 4028 4630 8852
intro 8853
dne 8854
mp 2164 8849 8855
intro 8856
mp 4029 4630 4630
intro 8858
intro 8859
mp 4031 4630 8860
intro 8861
dne 8862
mp 4029 8857 8863
intro 8864
mp 251 4630 4630
intro 8866
intro 8867
mp 4031 4630 8868
intro 8869
dne 8870
mp 251 8865 8871
intro 8872
mp 4032 8873 4630
mp 7283 4630 8874
intro 8875
gen 8876
mp 4034 4630 8877
intro 8878
dne 8879
mp 7257 4630 8880
intro 8881
gen 8882
mp 4037 4630 8883
intro 8884
dne 8885
intro 8886
intro 8887
gen 8888
gen 8889
gen 8890
gen 8891
gen 8892
gen 8893
gen 8894
gen 8895
mp 4141 7232 8896
intro 8897
imp 4377 3785
all 8899
imp 8900 89
imp 2095 8901
imp 8902 89
imp 8903 89
imp 251 8904
imp 8905 89
imp 8906 89
all 8907
imp 8908 89
imp 8909 89
all 8910
imp 8911 89
imp 8912 89
all 8913
imp 8914 89
imp 3802 8915
all 8916
+ 112 310
s 8918
+ 8919 1
= 8920 291
imp 8921 89
all 8922
imp 8923 89
= 304 435
imp 8925 89
all 8926
imp 8927 89
= 311 299
imp 8928 8929
= 3163 274
imp 8931 89
all 8932
imp 8933 89
imp 8934 320
imp 8935 89
imp 8930 8936
imp 8937 89
+ 436 1
= 8939 274
imp 8940 89
all 8941
imp 8942 89
imp 8943 331
= 334 312
= 395 3179
imp 8946 89
all 8947
imp 8948 89
+ 3184 263
= 17 8950
imp 8951 89
all 8952
imp 8953 89
imp 8954 89
imp 8949 8955
imp 8956 89
imp 8957 89
imp 3176 8958
imp 8959 89
imp 8960 89
imp 350 8961
imp 8962 89
imp 8963 89
all 8964
imp 8965 89
imp 8966 89
all 8967
imp 8968 89
imp 8969 508
imp 8970 89
imp 8971 89
imp 8945 8972
imp 8973 89
imp 8974 89
all 8975
imp 8976 89
imp 8977 89
all 8978
imp 8979 89
imp 8980 89
all 8981
imp 8982 89
imp 8983 89
all 8984
imp 8985 89
imp 8928 8986
imp 8987 89
imp 8944 8988
imp 8989 89
= 395 837
imp 8991 89
all 8992
imp 8993 89
imp 8994 534
+ 837 1
= 8996 263
imp 8997 89
all 8998
imp 8999 89
+ 667 112
= 9001 274
= 169 702
imp 9003 89
all 9004
imp 9005 89
imp 9006 390
all 9007
all 9008
* 325 5
s 9010
= 434 9011
imp 9012 89
all 9013
imp 9014 89
* 1 9011
+ 9016 127
= 17 9017
imp 9018 89
all 9019
imp 9020 89
imp 9021 89
imp 9015 9022
imp 9023 89
imp 9024 89
imp 9009 9025
imp 9026 89
imp 9027 89
imp 350 9028
imp 9029 89
imp 9030 89
all 9031
imp 9032 89
imp 9033 89
all 9034
imp 9035 89
imp 9036 619
imp 9037 89
imp 9038 89
imp 577 9039
imp 9040 89
imp 9041 89
imp 9002 9042
imp 9043 89
imp 9044 89
all 9045
imp 9046 89
imp 9047 89
all 9048
imp 9049 89
imp 9050 89
all 9051
imp 9052 89
imp 9053 89
all 9054
imp 9055 89
imp 9000 9056
imp 9057 89
imp 8995 9058
imp 9059 89
* 5 312
s 9061
+ 9062 1
= 9063 376
imp 9064 89
all 9065
imp 9066 89
+ 381 9061
= 127 9068
imp 9069 89
all 9070
imp 9071 89
imp 9072 89
imp 9067 9073
imp 9074 89
imp 370 9075
imp 429 9076
all 9077
all 9078
imp 9079 452
imp 9080 89
imp 9081 89
imp 350 9082
imp 9083 89
imp 9084 89
all 9085
imp 9086 89
imp 9087 89
all 9088
imp 9089 89
* 275 667
s 9091
= 7 9092
imp 9093 89
all 9094
imp 9095 89
* 1 9092
+ 9097 5
= 425 9098
imp 9099 89
all 9100
imp 9101 89
imp 9102 89
imp 9096 9103
imp 9104 89
imp 9105 716
imp 9106 89
imp 9107 89
imp 9090 9108
imp 9109 89
imp 9110 89
imp 9060 9111
imp 9112 89
imp 9113 89
imp 8990 9114
imp 9115 89
imp 9116 89
imp 8938 9117
imp 9118 89
imp 9119 89
all 9120
imp 9121 89
imp 9122 89
all 9123
imp 9124 89
imp 9125 89
all 9126
imp 9127 89
imp 9128 89
all 9129
imp 9130 89
imp 9131 89
all 9132
imp 9133 89
imp 8924 9134
imp 8924 89
imp 9136 191
imp 9137 89
imp 9135 9138
imp 9139 89
imp 9140 770
imp 9141 89
imp 9142 89
imp 272 9143
imp 9144 89
imp 9145 89
all 9146
imp 9147 89
imp 9148 89
all 9149
imp 9150 89
imp 255 9151
all 9152
imp 9153 89
imp 2068 9154
imp 9155 89
imp 9156 89
imp 251 9157
imp 9158 89
imp 9159 89
all 9160
imp 9161 89
imp 9162 89
all 9163
imp 9164 89
imp 9165 89
all 9166
imp 9167 89
ind 3802
spec 9166 0 4630
= 828 291
imp 9171 89
all 9172
imp 9173 89
imp 975 9076
all 9175
all 9176
imp 9177 1010
imp 9178 89
imp 9179 89
imp 350 9180
imp 9181 89
imp 9182 89
all 9183
imp 9184 89
imp 9185 89
all 9186
imp 9187 89
imp 9188 9108
imp 9189 89
imp 9190 89
imp 971 9191
imp 9192 89
imp 9193 89
imp 8990 9194
imp 9195 89
imp 9196 89
imp 8938 9197
imp 9198 89
imp 9199 89
all 9200
imp 9201 89
imp 9202 89
all 9203
imp 9204 89
imp 9205 89
all 9206
imp 9207 89
imp 9208 89
all 9209
imp 9210 89
imp 9211 89
all 9212
imp 9213 89
imp 9174 9214
imp 9174 89
imp 9216 191
imp 9217 89
imp 9215 9218
imp 9219 89
imp 9220 770
imp 9221 89
imp 9222 89
imp 272 9223
imp 9224 89
imp 9225 89
all 9226
imp 9227 89
imp 9228 89
all 9229
imp 9230 89
imp 255 9231
all 9232
imp 9233 89
imp 251 9234
imp 9235 89
imp 9236 89
imp 251 9237
imp 9238 89
imp 9239 89
all 9240
imp 9241 89
imp 9242 89
all 9243
imp 9244 89
= 828 1120
imp 9246 89
all 9247
imp 9248 89
imp 1021 3742
imp 9250 89
imp 9251 89
imp 971 9252
imp 9253 89
imp 9254 89
imp 3694 9255
imp 9256 89
imp 9257 89
imp 3630 9258
imp 9259 89
imp 9260 89
all 9261
imp 9262 89
imp 9263 89
all 9264
imp 9265 89
imp 9266 89
all 9267
imp 9268 89
imp 9269 89
all 9270
imp 9271 89
imp 9272 89
all 9273
imp 9274 89
imp 9249 9275
imp 9249 89
imp 9277 191
imp 9278 89
imp 9276 9279
imp 9280 89
imp 9281 770
imp 9282 89
imp 9283 89
imp 272 9284
imp 9285 89
imp 9286 89
all 9287
imp 9288 89
imp 9289 89
all 9290
imp 9291 89
imp 255 9292
all 9293
imp 9294 89
imp 251 9295
imp 9296 89
imp 9297 89
imp 251 9298
imp 9299 89
imp 9300 89
all 9301
imp 9302 89
imp 9303 89
all 9304
imp 9305 89
all 9306
imp 1021 3289
imp 9308 89
imp 9309 89
imp 971 9310
imp 9311 89
imp 9312 89
imp 900 9313
imp 9314 89
imp 9315 89
imp 847 9316
imp 9317 89
imp 9318 89
all 9319
imp 9320 89
imp 9321 89
all 9322
imp 9323 89
imp 9324 89
all 9325
imp 9326 89
imp 9327 89
all 9328
imp 9329 89
imp 9330 89
all 9331
imp 9332 89
imp 832 9333
imp 9334 1069
imp 9335 89
imp 9336 770
imp 9337 89
imp 9338 89
imp 272 9339
imp 9340 89
imp 9341 89
all 9342
imp 9343 89
imp 9344 89
all 9345
imp 9346 89
imp 255 9347
all 9348
imp 9349 89
imp 251 9350
imp 9351 89
imp 9352 89
imp 251 9353
imp 9354 89
imp 9355 89
all 9356
imp 9357 89
imp 9358 89
all 9359
imp 9360 89
all 9361
all 9362
= 585 1029
imp 9364 89
all 9365
imp 9366 89
imp 9367 89
imp 1027 9368
imp 9369 89
imp 9370 716
imp 9371 89
imp 9372 89
imp 1021 9373
imp 9374 89
imp 9375 89
imp 971 9376
imp 9377 89
imp 9378 89
imp 900 9379
imp 9380 89
imp 9381 89
imp 847 9382
imp 9383 89
imp 9384 89
all 9385
imp 9386 89
imp 9387 89
all 9388
imp 9389 89
imp 9390 89
all 9391
imp 9392 89
imp 9393 89
all 9394
imp 9395 89
imp 9396 89
all 9397
imp 9398 89
imp 832 9399
imp 9400 1069
imp 9401 89
imp 9402 770
imp 9403 89
imp 9404 89
imp 272 9405
imp 9406 89
imp 9407 89
all 9408
imp 9409 89
imp 9410 89
all 9411
imp 9412 89
imp 255 9413
all 9414
imp 9415 89
imp 251 9416
imp 9417 89
imp 9418 89
imp 251 9419
imp 9420 89
imp 9421 89
all 9422
imp 9423 89
imp 9424 89
all 9425
imp 9426 89
all 9427
all 9428
all 9429
spec 1100 127 4630
spec 9430 112 9431
spec 9363 17 9432
spec 9307 5 9433
spec 9245 1 9434
mp 1096 9170 9435
intro 9436
mp 9168 9169 9437
imp 4943 3586
imp 9439 89
imp 9440 89
imp 251 9441
imp 9442 89
imp 9443 89
all 9444
imp 9445 89
imp 9446 89
all 9447
imp 9448 89
imp 9449 89
all 9450
imp 9451 89
imp 3562 89
all 9453
s 133
+ 9455 1
= 9456 310
imp 9457 89
all 9458
imp 9459 89
= 3425 837
imp 9461 89
all 9462
imp 9463 89
+ 274 127
= 9465 333
imp 9464 9466
= 8996 291
imp 9468 89
all 9469
imp 9470 89
imp 9471 320
imp 9472 89
imp 9467 9473
imp 9474 89
+ 1900 1
= 9476 291
imp 9477 89
all 9478
imp 9479 89
imp 9480 331
= 3430 667
= 395 9011
imp 9483 89
all 9484
imp 9485 89
+ 9016 263
= 17 9487
imp 9488 89
all 9489
imp 9490 89
imp 9491 89
imp 9486 9492
imp 9493 89
imp 9494 89
imp 9009 9495
imp 9496 89
imp 9497 89
imp 350 9498
imp 9499 89
imp 9500 89
all 9501
imp 9502 89
imp 9503 89
all 9504
imp 9505 89
imp 3445 505
imp 9507 89
imp 9508 89
imp 9506 9509
imp 9510 89
imp 9511 89
imp 9482 9512
imp 9513 89
imp 9514 89
all 9515
imp 9516 89
imp 9517 89
all 9518
imp 9519 89
imp 9520 89
all 9521
imp 9522 89
imp 9523 89
all 9524
imp 9525 89
imp 9464 9526
imp 9527 89
imp 9481 9528
imp 9529 89
* 5 667
s 9531
+ 9532 1
= 9533 376
imp 9534 89
all 9535
imp 9536 89
+ 381 9531
= 127 9538
imp 9539 89
all 9540
imp 9541 89
imp 9542 89
imp 9537 9543
imp 9544 89
imp 370 9545
imp 1795 9546
all 9547
all 9548
imp 9549 2513
imp 9550 89
imp 9551 89
imp 350 9552
imp 9553 89
imp 9554 89
all 9555
imp 9556 89
imp 9557 89
all 9558
imp 9559 89
* 1799 299
s 9561
= 7 9562
imp 9563 89
all 9564
imp 9565 89
* 1 9562
+ 9567 5
= 435 9568
imp 9569 89
all 9570
imp 9571 89
imp 9572 89
imp 9566 9573
imp 9574 89
imp 9575 716
imp 9576 89
imp 9577 89
imp 9560 9578
imp 9579 89
imp 9580 89
imp 2978 9581
imp 9582 89
imp 9583 89
imp 9530 9584
imp 9585 89
imp 9586 89
imp 9475 9587
imp 9588 89
imp 9589 89
all 9590
imp 9591 89
imp 9592 89
all 9593
imp 9594 89
imp 9595 89
all 9596
imp 9597 89
imp 9598 89
all 9599
imp 9600 89
imp 9601 89
all 9602
imp 9603 89
imp 9460 9604
imp 9460 89
imp 9606 191
imp 9607 89
imp 9605 9608
imp 9609 89
imp 9610 89
all 9611
imp 9612 89
= 2849 274
imp 9614 89
all 9615
imp 9616 89
imp 1795 991
all 9618
all 9619
imp 9620 2513
imp 9621 89
imp 9622 89
imp 350 9623
imp 9624 89
imp 9625 89
all 9626
imp 9627 89
imp 9628 89
all 9629
imp 9630 89
imp 9631 1039
imp 9632 89
imp 9633 89
imp 2978 9634
imp 9635 89
imp 9636 89
imp 900 9637
imp 9638 89
imp 9639 89
imp 847 9640
imp 9641 89
imp 9642 89
all 9643
imp 9644 89
imp 9645 89
all 9646
imp 9647 89
imp 9648 89
all 9649
imp 9650 89
imp 9651 89
all 9652
imp 9653 89
imp 9654 89
all 9655
imp 9656 89
imp 9617 9657
imp 9617 89
imp 9659 191
imp 9660 89
imp 9658 9661
imp 9662 89
imp 9663 89
all 9664
imp 9665 89
all 9666
= 2849 291
imp 9668 89
all 9669
imp 9670 89
imp 3008 9108
imp 9672 89
imp 9673 89
imp 2978 9674
imp 9675 89
imp 9676 89
imp 8990 9677
imp 9678 89
imp 9679 89
imp 8938 9680
imp 9681 89
imp 9682 89
all 9683
imp 9684 89
imp 9685 89
all 9686
imp 9687 89
imp 9688 89
all 9689
imp 9690 89
imp 9691 89
all 9692
imp 9693 89
imp 9694 89
all 9695
imp 9696 89
imp 9671 9697
imp 9671 89
imp 9699 191
imp 9700 89
imp 9698 9701
imp 9702 89
imp 9703 89
all 9704
imp 9705 89
all 9706
all 9707
imp 3008 3742
imp 9709 89
imp 9710 89
imp 2978 9711
imp 9712 89
imp 9713 89
imp 2931 9714
imp 9715 89
imp 9716 89
imp 2868 9717
imp 9718 89
imp 9719 89
all 9720
imp 9721 89
imp 9722 89
all 9723
imp 9724 89
imp 9725 89
all 9726
imp 9727 89
imp 9728 89
all 9729
imp 9730 89
imp 9731 89
all 9732
imp 9733 89
imp 2853 9734
imp 9735 3056
imp 9736 89
imp 9737 89
all 9738
imp 9739 89
all 9740
all 9741
all 9742
= 305 3016
imp 9744 89
all 9745
imp 9746 89
imp 9747 89
imp 3014 9748
imp 9749 89
imp 9750 716
imp 9751 89
imp 9752 89
imp 3008 9753
imp 9754 89
imp 9755 89
imp 2978 9756
imp 9757 89
imp 9758 89
imp 2931 9759
imp 9760 89
imp 9761 89
imp 2868 9762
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
imp 9776 89
all 9777
imp 9778 89
imp 2853 9779
imp 9780 3056
imp 9781 89
imp 9782 89
all 9783
imp 9784 89
all 9785
all 9786
all 9787
all 9788
spec 3066 471 4630
spec 9789 263 9790
spec 9743 127 9791
spec 9708 112 9792
spec 9667 5 9793
spec 9613 17 9794
= 5931 837
imp 9796 89
all 9797
imp 9798 89
imp 916 5057
all 9800
all 9801
imp 9802 936
imp 9803 89
imp 9804 89
imp 350 9805
imp 9806 89
imp 9807 89
all 9808
imp 9809 89
imp 9810 89
all 9811
imp 9812 89
imp 9813 5089
imp 9814 89
imp 9815 89
imp 5994 9816
imp 9817 89
imp 9818 89
imp 5041 9819
imp 9820 89
imp 9821 89
imp 4978 9822
imp 9823 89
imp 9824 89
all 9825
imp 9826 89
imp 9827 89
all 9828
imp 9829 89
imp 9830 89
all 9831
imp 9832 89
imp 9833 89
all 9834
imp 9835 89
imp 9836 89
all 9837
imp 9838 89
imp 9799 9839
imp 9799 89
imp 9841 191
imp 9842 89
imp 9840 9843
imp 9844 89
imp 9845 770
imp 9846 89
imp 9847 89
imp 272 9848
imp 9849 89
imp 9850 89
all 9851
imp 9852 89
imp 9853 89
all 9854
imp 9855 89
imp 5383 9856
all 9857
imp 9858 89
imp 5379 9859
imp 9860 89
imp 9861 89
imp 251 9862
imp 9863 89
imp 9864 89
all 9865
imp 9866 89
imp 9867 89
all 9868
imp 9869 89
imp 9870 89
all 9871
imp 9872 89
spec 9871 8 4630
imp 4042 9856
all 9875
imp 9876 89
imp 5628 9877
imp 9878 89
imp 9879 89
imp 251 9880
imp 9881 89
imp 9882 89
all 9883
imp 9884 89
imp 9885 89
all 9886
imp 9887 89
+ 127 263
s 9889
+ 9890 1
= 9891 310
imp 9892 89
all 9893
imp 9894 89
= 395 1120
imp 9896 89
all 9897
imp 9898 89
imp 9899 534
= 2860 263
imp 9901 89
all 9902
imp 9903 89
+ 299 112
= 9905 274
imp 2882 3260
imp 9907 89
imp 9908 89
imp 350 9909
imp 9910 89
imp 9911 89
all 9912
imp 9913 89
imp 9914 89
all 9915
imp 9916 89
imp 9917 619
imp 9918 89
imp 9919 89
imp 577 9920
imp 9921 89
imp 9922 89
imp 9906 9923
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
imp 9904 9937
imp 9938 89
imp 9900 9939
imp 9940 89
imp 1896 9546
all 9942
all 9943
imp 9944 1916
imp 9945 89
imp 9946 89
imp 350 9947
imp 9948 89
imp 9949 89
all 9950
imp 9951 89
imp 9952 89
all 9953
imp 9954 89
imp 9955 9578
imp 9956 89
imp 9957 89
imp 9941 9958
imp 9959 89
imp 9960 89
imp 9530 9961
imp 9962 89
imp 9963 89
imp 9475 9964
imp 9965 89
imp 9966 89
all 9967
imp 9968 89
imp 9969 89
all 9970
imp 9971 89
imp 9972 89
all 9973
imp 9974 89
imp 9975 89
all 9976
imp 9977 89
imp 9978 89
all 9979
imp 9980 89
imp 9895 9981
imp 9895 89
imp 9983 191
imp 9984 89
imp 9982 9985
imp 9986 89
imp 5686 9859
imp 9988 89
imp 9989 89
imp 251 9990
imp 9991 89
imp 9992 89
all 9993
imp 9994 89
imp 9995 89
all 9996
imp 9997 89
imp 9987 9998
imp 9888 9999
+ 112 333
s 10001
+ 10002 1
= 10003 299
imp 10004 89
all 10005
imp 10006 89
= 395 425
imp 10008 89
all 10009
imp 10010 89
imp 10011 534
= 3085 263
imp 10013 89
all 10014
imp 10015 89
+ 585 112
= 10017 274
imp 3107 8444
imp 10019 89
imp 10020 89
imp 350 10021
imp 10022 89
imp 10023 89
all 10024
imp 10025 89
imp 10026 89
all 10027
imp 10028 89
imp 10029 619
imp 10030 89
imp 10031 89
imp 577 10032
imp 10033 89
imp 10034 89
imp 10018 10035
imp 10036 89
imp 10037 89
all 10038
imp 10039 89
imp 10040 89
all 10041
imp 10042 89
imp 10043 89
all 10044
imp 10045 89
imp 10046 89
all 10047
imp 10048 89
imp 10016 10049
imp 10050 89
imp 10012 10051
imp 10052 89
imp 9006 663
all 10054
all 10055
imp 10056 9025
imp 10057 89
imp 10058 89
imp 350 10059
imp 10060 89
imp 10061 89
all 10062
imp 10063 89
imp 10064 89
all 10065
imp 10066 89
imp 10067 719
imp 10068 89
imp 10069 89
imp 10053 10070
imp 10071 89
imp 10072 89
imp 529 10073
imp 10074 89
imp 10075 89
imp 324 10076
imp 10077 89
imp 10078 89
all 10079
imp 10080 89
imp 10081 89
all 10082
imp 10083 89
imp 10084 89
all 10085
imp 10086 89
imp 10087 89
all 10088
imp 10089 89
imp 10090 89
all 10091
imp 10092 89
imp 10007 10093
imp 10007 89
imp 10095 191
imp 10096 89
imp 10094 10097
imp 10098 89
imp 10099 770
imp 10100 89
imp 10101 89
imp 272 10102
imp 10103 89
imp 10104 89
all 10105
imp 10106 89
imp 10107 89
all 10108
imp 10109 89
imp 5658 10110
all 10111
imp 10112 89
imp 1174 10113
imp 10114 89
imp 10115 89
imp 251 10116
imp 10117 89
imp 10118 89
all 10119
imp 10120 89
imp 10121 89
all 10122
imp 10123 89
+ 263 471
s 10125
+ 10126 1
= 10127 274
imp 10128 89
all 10129
imp 10130 89
= 2860 299
imp 10132 89
all 10133
imp 10134 89
+ 291 127
= 10136 837
imp 10135 10137
= 536 1120
imp 10139 89
all 10140
imp 10141 89
imp 10142 320
imp 10143 89
imp 10138 10144
imp 10145 89
= 849 1120
imp 10147 89
all 10148
imp 10149 89
imp 10150 331
= 9905 425
imp 9917 505
imp 10153 89
imp 10154 89
imp 879 10155
imp 10156 89
imp 10157 89
imp 10152 10158
imp 10159 89
imp 10160 89
all 10161
imp 10162 89
imp 10163 89
all 10164
imp 10165 89
imp 10166 89
all 10167
imp 10168 89
imp 10169 89
all 10170
imp 10171 89
imp 10135 10172
imp 10173 89
imp 10151 10174
imp 10175 89
* 2215 435
s 10177
= 7 10178
imp 10179 89
all 10180
imp 10181 89
* 1 10178
+ 10183 5
= 667 10184
imp 10185 89
all 10186
imp 10187 89
imp 10188 89
imp 10182 10189
imp 10190 89
imp 10191 716
imp 10192 89
imp 10193 89
imp 1021 10194
imp 10195 89
imp 10196 89
imp 971 10197
imp 10198 89
imp 10199 89
imp 10176 10200
imp 10201 89
imp 10202 89
imp 10146 10203
imp 10204 89
imp 10205 89
all 10206
imp 10207 89
imp 10208 89
all 10209
imp 10210 89
imp 10211 89
all 10212
imp 10213 89
imp 10214 89
all 10215
imp 10216 89
imp 10217 89
all 10218
imp 10219 89
imp 10131 10220
imp 10131 89
imp 10222 191
imp 10223 89
imp 10221 10224
imp 10225 89
imp 6085 10110
all 10227
imp 10228 89
imp 6081 10229
imp 10230 89
imp 10231 89
imp 251 10232
imp 10233 89
imp 10234 89
all 10235
imp 10236 89
imp 10237 89
all 10238
imp 10239 89
imp 10226 10240
imp 10124 10241
all 10242
+ 112 837
s 10244
+ 10245 1
= 10246 435
imp 10247 89
all 10248
imp 10249 89
= 395 312
imp 10251 89
all 10252
imp 10253 89
imp 10254 534
= 4970 263
imp 10256 89
all 10257
imp 10258 89
+ 702 112
= 10260 274
= 434 4995
imp 10262 89
all 10263
imp 10264 89
+ 5000 127
= 17 10266
imp 10267 89
all 10268
imp 10269 89
imp 10270 89
imp 10265 10271
imp 10272 89
imp 10273 89
imp 4992 10274
imp 10275 89
imp 10276 89
imp 350 10277
imp 10278 89
imp 10279 89
all 10280
imp 10281 89
imp 10282 89
all 10283
imp 10284 89
imp 10285 619
imp 10286 89
imp 10287 89
imp 577 10288
imp 10289 89
imp 10290 89
imp 10261 10291
imp 10292 89
imp 10293 89
all 10294
imp 10295 89
imp 10296 89
all 10297
imp 10298 89
imp 10299 89
all 10300
imp 10301 89
imp 10302 89
all 10303
imp 10304 89
imp 10259 10305
imp 10306 89
imp 10255 10307
imp 10308 89
imp 581 4511
all 10310
all 10311
imp 10312 602
imp 10313 89
imp 10314 89
imp 350 10315
imp 10316 89
imp 10317 89
all 10318
imp 10319 89
imp 10320 89
all 10321
imp 10322 89
imp 10323 4543
imp 10324 89
imp 10325 89
imp 10309 10326
imp 10327 89
imp 10328 89
imp 4495 10329
imp 10330 89
imp 10331 89
imp 4431 10332
imp 10333 89
imp 10334 89
all 10335
imp 10336 89
imp 10337 89
all 10338
imp 10339 89
imp 10340 89
all 10341
imp 10342 89
imp 10343 89
all 10344
imp 10345 89
imp 10346 89
all 10347
imp 10348 89
imp 10250 10349
imp 10250 89
imp 10351 191
imp 10352 89
imp 10350 10353
imp 10354 89
imp 10355 770
imp 10356 89
imp 10357 89
imp 272 10358
imp 10359 89
imp 10360 89
all 10361
imp 10362 89
imp 10363 89
all 10364
imp 10365 89
imp 3071 10366
all 10367
imp 10368 89
imp 2164 10369
imp 10370 89
imp 10371 89
imp 251 10372
imp 10373 89
imp 10374 89
all 10375
imp 10376 89
imp 10377 89
all 10378
imp 10379 89
imp 3583 10366
all 10381
imp 10382 89
imp 3579 10383
imp 10384 89
imp 10385 89
imp 251 10386
imp 10387 89
imp 10388 89
all 10389
imp 10390 89
imp 10391 89
all 10392
imp 10393 89
imp 9140 10394
imp 10380 10395
all 10396
all 10397
= 3074 667
imp 10399 89
all 10400
imp 10401 89
imp 2879 4256
all 10403
all 10404
imp 10405 3260
imp 10406 89
imp 10407 89
imp 350 10408
imp 10409 89
imp 10410 89
all 10411
imp 10412 89
imp 10413 89
all 10414
imp 10415 89
imp 10416 4288
imp 10417 89
imp 10418 89
imp 3228 10419
imp 10420 89
imp 10421 89
imp 4240 10422
imp 10423 89
imp 10424 89
imp 4176 10425
imp 10426 89
imp 10427 89
all 10428
imp 10429 89
imp 10430 89
all 10431
imp 10432 89
imp 10433 89
all 10434
imp 10435 89
imp 10436 89
all 10437
imp 10438 89
imp 10439 89
all 10440
imp 10441 89
imp 10402 10442
imp 10402 89
imp 10444 191
imp 10445 89
imp 10443 10446
imp 10447 89
imp 10448 770
imp 10449 89
imp 10450 89
imp 272 10451
imp 10452 89
imp 10453 89
all 10454
imp 10455 89
imp 10456 89
all 10457
imp 10458 89
imp 3071 10459
all 10460
imp 10461 89
imp 2164 10462
imp 10463 89
imp 10464 89
imp 251 10465
imp 10466 89
imp 10467 89
all 10468
imp 10469 89
imp 10470 89
all 10471
imp 10472 89
= 3349 1120
imp 10474 89
all 10475
imp 10476 89
imp 546 3710
all 10478
all 10479
imp 10480 3501
imp 10481 89
imp 10482 89
imp 350 10483
imp 10484 89
imp 10485 89
all 10486
imp 10487 89
imp 10488 89
all 10489
imp 10490 89
imp 10491 3742
imp 10492 89
imp 10493 89
imp 3469 10494
imp 10495 89
imp 10496 89
imp 3694 10497
imp 10498 89
imp 10499 89
imp 3630 10500
imp 10501 89
imp 10502 89
all 10503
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
imp 10477 10517
imp 10477 89
imp 10519 191
imp 10520 89
imp 10518 10521
imp 10522 89
imp 3583 10459
all 10524
imp 10525 89
imp 3579 10526
imp 10527 89
imp 10528 89
imp 251 10529
imp 10530 89
imp 10531 89
all 10532
imp 10533 89
imp 10534 89
all 10535
imp 10536 89
imp 10523 10537
imp 10473 10538
all 10539
all 10540
all 10541
= 3074 425
imp 10543 89
all 10544
imp 10545 89
imp 3271 3956
imp 10547 89
imp 10548 89
imp 3228 10549
imp 10550 89
imp 10551 89
imp 3908 10552
imp 10553 89
imp 10554 89
imp 3843 10555
imp 10556 89
imp 10557 89
all 10558
imp 10559 89
imp 10560 89
all 10561
imp 10562 89
imp 10563 89
all 10564
imp 10565 89
imp 10566 89
all 10567
imp 10568 89
imp 10569 89
all 10570
imp 10571 89
imp 10546 10572
imp 10546 89
imp 10574 191
imp 10575 89
imp 10573 10576
imp 10577 89
imp 10578 770
imp 10579 89
imp 10580 89
imp 272 10581
imp 10582 89
imp 10583 89
all 10584
imp 10585 89
imp 10586 89
all 10587
imp 10588 89
imp 3071 10589
all 10590
imp 10591 89
imp 2164 10592
imp 10593 89
imp 10594 89
imp 251 10595
imp 10596 89
imp 10597 89
all 10598
imp 10599 89
imp 10600 89
all 10601
imp 10602 89
= 3349 333
imp 10604 89
all 10605
imp 10606 89
imp 3512 3289
imp 10608 89
imp 10609 89
imp 3469 10610
imp 10611 89
imp 10612 89
imp 3157 10613
imp 10614 89
imp 10615 89
imp 3093 10616
imp 10617 89
imp 10618 89
all 10619
imp 10620 89
imp 10621 89
all 10622
imp 10623 89
imp 10624 89
all 10625
imp 10626 89
imp 10627 89
all 10628
imp 10629 89
imp 10630 89
all 10631
imp 10632 89
imp 10607 10633
imp 10607 89
imp 10635 191
imp 10636 89
imp 10634 10637
imp 10638 89
imp 3583 10589
all 10640
imp 10641 89
imp 3579 10642
imp 10643 89
imp 10644 89
imp 251 10645
imp 10646 89
imp 10647 89
all 10648
imp 10649 89
imp 10650 89
all 10651
imp 10652 89
imp 10639 10653
imp 10603 10654
all 10655
all 10656
all 10657
all 10658
imp 3271 5530
imp 10660 89
imp 10661 89
imp 3228 10662
imp 10663 89
imp 10664 89
imp 3157 10665
imp 10666 89
imp 10667 89
imp 3093 10668
imp 10669 89
imp 10670 89
all 10671
imp 10672 89
imp 10673 89
all 10674
imp 10675 89
imp 10676 89
all 10677
imp 10678 89
imp 10679 89
all 10680
imp 10681 89
imp 10682 89
all 10683
imp 10684 89
imp 3078 10685
imp 10686 3319
imp 10687 89
imp 10688 770
imp 10689 89
imp 10690 89
imp 272 10691
imp 10692 89
imp 10693 89
all 10694
imp 10695 89
imp 10696 89
all 10697
imp 10698 89
imp 3071 10699
all 10700
imp 10701 89
imp 2164 10702
imp 10703 89
imp 10704 89
imp 251 10705
imp 10706 89
imp 10707 89
all 10708
imp 10709 89
imp 10710 89
all 10711
imp 10712 89
imp 3512 5089
imp 10714 89
imp 10715 89
imp 3469 10716
imp 10717 89
imp 10718 89
imp 3419 10719
imp 10720 89
imp 10721 89
imp 3367 10722
imp 10723 89
imp 10724 89
all 10725
imp 10726 89
imp 10727 89
all 10728
imp 10729 89
imp 10730 89
all 10731
imp 10732 89
imp 10733 89
all 10734
imp 10735 89
imp 10736 89
all 10737
imp 10738 89
imp 3353 10739
imp 10740 3560
imp 10741 89
imp 3583 10699
all 10743
imp 10744 89
imp 3579 10745
imp 10746 89
imp 10747 89
imp 251 10748
imp 10749 89
imp 10750 89
all 10751
imp 10752 89
imp 10753 89
all 10754
imp 10755 89
imp 10742 10756
imp 10713 10757
all 10758
all 10759
all 10760
all 10761
all 10762
imp 3271 7123
imp 10764 89
imp 10765 89
imp 3228 10766
imp 10767 89
imp 10768 89
imp 3157 10769
imp 10770 89
imp 10771 89
imp 3093 10772
imp 10773 89
imp 10774 89
all 10775
imp 10776 89
imp 10777 89
all 10778
imp 10779 89
imp 10780 89
all 10781
imp 10782 89
imp 10783 89
all 10784
imp 10785 89
imp 10786 89
all 10787
imp 10788 89
imp 3078 10789
imp 10790 3319
imp 10791 89
imp 10792 770
imp 10793 89
imp 10794 89
imp 272 10795
imp 10796 89
imp 10797 89
all 10798
imp 10799 89
imp 10800 89
all 10801
imp 10802 89
imp 3071 10803
all 10804
imp 10805 89
imp 2164 10806
imp 10807 89
imp 10808 89
imp 251 10809
imp 10810 89
imp 10811 89
all 10812
imp 10813 89
imp 10814 89
all 10815
imp 10816 89
= 702 3520
imp 10818 89
all 10819
imp 10820 89
imp 10821 89
imp 3518 10822
imp 10823 89
imp 10824 716
imp 10825 89
imp 10826 89
imp 3512 10827
imp 10828 89
imp 10829 89
imp 3469 10830
imp 10831 89
imp 10832 89
imp 3419 10833
imp 10834 89
imp 10835 89
imp 3367 10836
imp 10837 89
imp 10838 89
all 10839
imp 10840 89
imp 10841 89
all 10842
imp 10843 89
imp 10844 89
all 10845
imp 10846 89
imp 10847 89
all 10848
imp 10849 89
imp 10850 89
all 10851
imp 10852 89
imp 3353 10853
imp 10854 3560
imp 10855 89
imp 3583 10803
all 10857
imp 10858 89
imp 3579 10859
imp 10860 89
imp 10861 89
imp 251 10862
imp 10863 89
imp 10864 89
all 10865
imp 10866 89
imp 10867 89
all 10868
imp 10869 89
imp 10856 10870
imp 10817 10871
all 10872
all 10873
all 10874
all 10875
all 10876
all 10877
spec 3606 310 4630
spec 10878 471 10879
spec 10763 263 10880
spec 10659 127 10881
spec 10542 112 10882
spec 10398 17 10883
spec 10243 5 10884
spec 10000 1 10885
mp 3346 10886 4630
mp 3562 10887 4630
mp 3597 9874 10888
intro 10889
mp 9873 4630 10890
intro 10891
gen 10892
mp 9454 9795 10893
intro 10894
dne 10895
mp 9452 4630 10896
intro 10897
gen 10898
mp 3801 4630 10899
intro 10900
dne 10901
intro 10902
gen 10903
mp 8917 9438 10904
gen 10905
gen 10906
gen 10907
gen 10908
gen 10909
mp 3808 8898 10910
intro 10911
imp 7246 9859
imp 10913 89
imp 10914 89
imp 251 10915
imp 10916 89
imp 10917 89
all 10918
imp 10919 89
imp 10920 89
all 10921
imp 10922 89
imp 7272 10229
imp 10924 89
imp 10925 89
imp 251 10926
imp 10927 89
imp 10928 89
all 10929
imp 10930 89
imp 10931 89
all 10932
imp 10933 89
imp 7390 10366
all 10935
imp 10936 89
imp 7386 10937
imp 10938 89
imp 10939 89
imp 251 10940
imp 10941 89
imp 10942 89
all 10943
imp 10944 89
imp 10945 89
all 10946
imp 10947 89
= 8568 667
imp 10949 89
all 10950
imp 10951 89
imp 3173 4256
all 10953
all 10954
imp 10955 3193
imp 10956 89
imp 10957 89
imp 350 10958
imp 10959 89
imp 10960 89
all 10961
imp 10962 89
imp 10963 89
all 10964
imp 10965 89
imp 10966 4288
imp 10967 89
imp 10968 89
imp 8631 10969
imp 10970 89
imp 10971 89
imp 4240 10972
imp 10973 89
imp 10974 89
imp 4176 10975
imp 10976 89
imp 10977 89
all 10978
imp 10979 89
imp 10980 89
all 10981
imp 10982 89
imp 10983 89
all 10984
imp 10985 89
imp 10986 89
all 10987
imp 10988 89
imp 10989 89
all 10990
imp 10991 89
imp 10952 10992
imp 10952 89
imp 10994 191
imp 10995 89
imp 10993 10996
imp 10997 89
imp 10998 770
imp 10999 89
imp 11000 89
imp 272 11001
imp 11002 89
imp 11003 89
all 11004
imp 11005 89
imp 11006 89
all 11007
imp 11008 89
imp 7423 11009
all 11010
imp 11011 89
imp 7419 11012
imp 11013 89
imp 11014 89
imp 251 11015
imp 11016 89
imp 11017 89
all 11018
imp 11019 89
imp 11020 89
all 11021
imp 11022 89
imp 10355 7507
imp 11024 89
imp 11025 89
imp 7499 11026
imp 11027 89
imp 11028 89
all 11029
imp 11030 89
imp 11031 89
all 11032
imp 11033 89
imp 7390 11034
all 11035
imp 11036 89
imp 7492 11037
imp 11038 89
imp 11039 89
imp 7485 11040
imp 11041 89
imp 11042 89
all 11043
imp 11044 89
spec 11021 5 4630
spec 11043 1 4630
imp 10099 7626
imp 11048 89
imp 11049 89
imp 7610 11050
imp 11051 89
imp 11052 89
all 11053
imp 11054 89
imp 11055 89
all 11056
imp 10355 7667
imp 11058 89
imp 11059 89
imp 7651 11060
imp 11061 89
imp 11062 89
all 11063
imp 11064 89
imp 11065 89
all 11066
imp 11067 89
imp 295 11068
spec 11069 1 4630
mp 5658 11070 4630
+ 127 837
s 11072
+ 11073 1
= 11074 435
imp 11075 89
all 11076
imp 11077 89
= 3425 585
imp 11079 89
all 11080
imp 11081 89
= 9465 305
imp 11082 11083
= 4423 291
imp 11085 89
all 11086
imp 11087 89
imp 11088 320
imp 11089 89
imp 11084 11090
imp 11091 89
= 4432 291
imp 11093 89
all 11094
imp 11095 89
imp 11096 331
= 3430 3108
imp 4474 9509
imp 11099 89
imp 11100 89
imp 11098 11101
imp 11102 89
imp 11103 89
all 11104
imp 11105 89
imp 11106 89
all 11107
imp 11108 89
imp 11109 89
all 11110
imp 11111 89
imp 11112 89
all 11113
imp 11114 89
imp 11082 11115
imp 11116 89
imp 11097 11117
imp 11118 89
* 1799 702
s 11120
= 7 11121
imp 11122 89
all 11123
imp 11124 89
* 1 11121
+ 11126 5
= 335 11127
imp 11128 89
all 11129
imp 11130 89
imp 11131 89
imp 11125 11132
imp 11133 89
imp 11134 716
imp 11135 89
imp 11136 89
imp 10323 11137
imp 11138 89
imp 11139 89
imp 10309 11140
imp 11141 89
imp 11142 89
imp 11119 11143
imp 11144 89
imp 11145 89
imp 11092 11146
imp 11147 89
imp 11148 89
all 11149
imp 11150 89
imp 11151 89
all 11152
imp 11153 89
imp 11154 89
all 11155
imp 11156 89
imp 11157 89
all 11158
imp 11159 89
imp 11160 89
all 11161
imp 11162 89
imp 11078 11163
imp 11078 89
imp 11165 191
imp 11166 89
imp 11164 11167
imp 11168 89
imp 11169 7787
imp 11170 89
imp 11171 89
imp 7696 11172
imp 11173 89
imp 11174 89
all 11175
imp 11176 89
imp 11177 89
all 11178
imp 11179 89
+ 263 299
s 11181
+ 11182 1
= 11183 667
imp 11184 89
all 11185
imp 11186 89
= 2860 702
imp 11188 89
all 11189
imp 11190 89
= 10136 585
imp 11191 11192
= 4168 1120
imp 11194 89
all 11195
imp 11196 89
imp 11197 320
imp 11198 89
imp 11193 11199
imp 11200 89
= 4177 1120
imp 11202 89
all 11203
imp 11204 89
imp 11205 331
= 9905 3638
imp 4219 10155
imp 11208 89
imp 11209 89
imp 11207 11210
imp 11211 89
imp 11212 89
all 11213
imp 11214 89
imp 11215 89
all 11216
imp 11217 89
imp 11218 89
all 11219
imp 11220 89
imp 11221 89
all 11222
imp 11223 89
imp 11191 11224
imp 11225 89
imp 11206 11226
imp 11227 89
* 2215 335
s 11229
= 7 11230
imp 11231 89
all 11232
imp 11233 89
* 1 11230
+ 11235 5
= 3108 11236
imp 11237 89
all 11238
imp 11239 89
imp 11240 89
imp 11234 11241
imp 11242 89
imp 11243 716
imp 11244 89
imp 11245 89
imp 10966 11246
imp 11247 89
imp 11248 89
imp 8631 11249
imp 11250 89
imp 11251 89
imp 11228 11252
imp 11253 89
imp 11254 89
imp 11201 11255
imp 11256 89
imp 11257 89
all 11258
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
imp 11187 11272
imp 11187 89
imp 11274 191
imp 11275 89
imp 11273 11276
imp 11277 89
imp 11278 7904
imp 11279 89
imp 11280 89
imp 7813 11281
imp 11282 89
imp 11283 89
all 11284
imp 11285 89
imp 11286 89
all 11287
imp 11288 89
imp 11169 7942
imp 11290 89
imp 11291 89
imp 7927 11292
imp 11293 89
imp 11294 89
all 11295
imp 11296 89
spec 11287 5 4630
spec 11295 1 4630
mp 10099 4630 4630
mp 769 11300 8055
intro 11301
mp 10101 7996 11302
intro 11303
mp 10104 11299 11304
intro 11305
mp 11297 11298 11306
intro 11307
intro 11308
mp 11048 4630 8067
intro 11310
dne 11311
mp 7625 11309 11312
intro 11313
intro 11300
intro 11315
mp 11048 4630 11316
intro 11317
dne 11318
mp 10099 11314 11319
intro 11320
mp 11049 4630 4630
intro 11322
intro 11323
mp 11051 4630 11324
intro 11325
dne 11326
mp 11049 11321 11327
intro 11328
mp 11051 4630 8090
intro 11330
dne 11331
mp 7610 11329 11332
intro 11333
mp 11052 11334 4630
mp 11289 4630 11335
intro 11336
gen 11337
mp 11054 4630 11338
intro 11339
dne 11340
mp 11180 4630 11341
intro 11342
gen 11343
mp 11057 11071 11344
intro 11345
dne 11346
intro 11347
mp 5658 11348 8120
mp 10110 4630 11349
intro 11350
imp 10355 8152
imp 11352 89
imp 11353 89
imp 8136 11354
imp 11355 89
imp 11356 89
all 11357
imp 11358 89
imp 11359 89
all 11360
imp 11361 89
+ 291 1120
s 11363
+ 11364 1
= 11365 837
imp 11366 89
all 11367
imp 11368 89
= 3163 312
imp 11370 89
all 11371
imp 11372 89
+ 299 127
= 11374 425
imp 11373 11375
= 4970 435
imp 11377 89
all 11378
imp 11379 89
imp 11380 320
imp 11381 89
imp 11376 11382
imp 11383 89
= 4979 435
imp 11385 89
all 11386
imp 11387 89
imp 11388 331
= 3168 702
imp 3204 505
imp 11391 89
imp 11392 89
imp 5020 11393
imp 11394 89
imp 11395 89
imp 11390 11396
imp 11397 89
imp 11398 89
all 11399
imp 11400 89
imp 11401 89
all 11402
imp 11403 89
imp 11404 89
all 11405
imp 11406 89
imp 11407 89
all 11408
imp 11409 89
imp 11373 11410
imp 11411 89
imp 11389 11412
imp 11413 89
* 436 305
s 11415
= 7 11416
imp 11417 89
all 11418
imp 11419 89
* 1 11416
+ 11421 5
= 585 11422
imp 11423 89
all 11424
imp 11425 89
imp 11426 89
imp 11420 11427
imp 11428 89
imp 11429 716
imp 11430 89
imp 11431 89
imp 9813 11432
imp 11433 89
imp 11434 89
imp 5994 11435
imp 11436 89
imp 11437 89
imp 11414 11438
imp 11439 89
imp 11440 89
imp 11384 11441
imp 11442 89
imp 11443 89
all 11444
imp 11445 89
imp 11446 89
all 11447
imp 11448 89
imp 11449 89
all 11450
imp 11451 89
imp 11452 89
all 11453
imp 11454 89
imp 11455 89
all 11456
imp 11457 89
imp 11369 11458
imp 11369 89
imp 11460 191
imp 11461 89
imp 11459 11462
imp 11463 89
imp 11464 8339
imp 11465 89
imp 11466 89
imp 8183 11467
imp 11468 89
imp 11469 89
all 11470
imp 11471 89
+ 1120 333
s 11473
+ 11474 1
= 11475 299
imp 11476 89
all 11477
imp 11478 89
= 3622 305
imp 11480 89
all 11481
imp 11482 89
+ 435 127
= 11484 312
imp 11483 11485
= 315 667
imp 11487 89
all 11488
imp 11489 89
imp 11490 320
imp 11491 89
imp 11486 11492
imp 11493 89
= 326 667
imp 11495 89
all 11496
imp 11497 89
imp 11498 331
= 5945 335
imp 5970 505
imp 11501 89
imp 11502 89
imp 424 11503
imp 11504 89
imp 11505 89
imp 11500 11506
imp 11507 89
imp 11508 89
all 11509
imp 11510 89
imp 11511 89
all 11512
imp 11513 89
imp 11514 89
all 11515
imp 11516 89
imp 11517 89
all 11518
imp 11519 89
imp 11483 11520
imp 11521 89
imp 11499 11522
imp 11523 89
* 668 585
s 11525
= 7 11526
imp 11527 89
all 11528
imp 11529 89
* 1 11526
+ 11531 5
= 702 11532
imp 11533 89
all 11534
imp 11535 89
imp 11536 89
imp 11530 11537
imp 11538 89
imp 11539 716
imp 11540 89
imp 11541 89
imp 10067 11542
imp 11543 89
imp 11544 89
imp 10053 11545
imp 11546 89
imp 11547 89
imp 11524 11548
imp 11549 89
imp 11550 89
imp 11494 11551
imp 11552 89
imp 11553 89
all 11554
imp 11555 89
imp 11556 89
all 11557
imp 11558 89
imp 11559 89
all 11560
imp 11561 89
imp 11562 89
all 11563
imp 11564 89
imp 11565 89
all 11566
imp 11567 89
imp 11479 11568
imp 11479 89
imp 11570 191
imp 11571 89
imp 11569 11572
imp 11573 89
imp 11574 8528
imp 11575 89
imp 11576 89
imp 8362 11577
imp 11578 89
imp 11579 89
all 11580
imp 11581 89
imp 11582 89
spec 11583 471 4630
+ 274 291
s 11585
+ 11586 1
= 11587 333
imp 11588 89
all 11589
imp 11590 89
= 536 425
imp 11592 89
all 11593
imp 11594 89
+ 837 127
= 11596 667
imp 11595 11597
= 3085 299
imp 11599 89
all 11600
imp 11601 89
imp 11602 320
imp 11603 89
imp 11598 11604
imp 11605 89
= 3094 299
imp 11607 89
all 11608
imp 11609 89
imp 11610 331
= 541 585
imp 613 505
imp 11613 89
imp 11614 89
imp 3136 11615
imp 11616 89
imp 11617 89
imp 11612 11618
imp 11619 89
imp 11620 89
all 11621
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
imp 11595 11632
imp 11633 89
imp 11611 11634
imp 11635 89
* 848 312
s 11637
= 7 11638
imp 11639 89
all 11640
imp 11641 89
* 1 11638
+ 11643 5
= 305 11644
imp 11645 89
all 11646
imp 11647 89
imp 11648 89
imp 11642 11649
imp 11650 89
= 1120 714
imp 11652 89
imp 11651 11653
imp 11654 89
imp 11655 89
imp 3271 11656
imp 11657 89
imp 11658 89
imp 3228 11659
imp 11660 89
imp 11661 89
imp 11636 11662
imp 11663 89
imp 11664 89
imp 11606 11665
imp 11666 89
imp 11667 89
all 11668
imp 11669 89
imp 11670 89
all 11671
imp 11672 89
imp 11673 89
all 11674
imp 11675 89
imp 11676 89
all 11677
imp 11678 89
imp 11679 89
all 11680
imp 11681 89
imp 11591 11682
imp 11591 89
= 263 0
imp 11684 11685
imp 11686 89
imp 11683 11687
imp 11688 89
imp 11689 8718
imp 11690 89
imp 11691 89
imp 8553 11692
imp 11693 89
spec 11470 263 4630
mp 11689 4630 4630
mp 8717 11696 4630
intro 11697
mp 11691 8786 11698
intro 11699
mp 11694 11695 11700
intro 11701
mp 11472 11584 11702
intro 11703
subst 11362 310 1 8167 11704
mp 10110 4630 11705
intro 11706
mp 7595 11351 11707
intro 11708
dne 11709
intro 11710
gen 11711
mp 10228 7593 11712
intro 11713
mp 10925 7592 11714
intro 11715
mp 10928 11047 11716
intro 11717
mp 11045 11046 11718
intro 11719
intro 11720
mp 7304 11721 8818
intro 11722
mp 7272 11723 8825
intro 11724
mp 7307 11725 4630
mp 11023 4630 11726
intro 11727
gen 11728
mp 7309 4630 11729
intro 11730
dne 11731
mp 10948 4630 11732
intro 11733
gen 11734
mp 7312 7371 11735
intro 11736
dne 11737
intro 11738
mp 3334 4630 4630
intro 11740
intro 11741
mp 3336 4630 11742
intro 11743
dne 11744
mp 3334 11739 11745
intro 11746
mp 3336 4630 8852
intro 11748
dne 11749
mp 2164 11747 11750
intro 11751
mp 3337 4630 4630
intro 11753
intro 11754
mp 3339 4630 11755
intro 11756
dne 11757
mp 3337 11752 11758
intro 11759
mp 3339 4630 8868
intro 11761
dne 11762
mp 251 11760 11763
intro 11764
mp 3340 11765 4630
mp 10934 4630 11766
intro 11767
gen 11768
mp 3342 4630 11769
intro 11770
dne 11771
mp 10923 4630 11772
intro 11773
gen 11774
mp 3345 4630 11775
intro 11776
dne 11777
intro 11778
intro 11779
gen 11780
gen 11781
gen 11782
gen 11783
gen 11784
gen 11785
gen 11786
gen 11787
mp 3607 10912 11788
intro 11789
= 753 127
imp 11791 89
all 11792
imp 11793 89
imp 11794 89
= 2937 291
imp 11796 89
all 11797
imp 11798 89
+ 471 127
= 11800 274
imp 11799 11801
= 3425 310
imp 11803 89
all 11804
imp 11805 89
imp 11806 320
imp 11807 89
imp 11802 11808
imp 11809 89
= 8744 310
imp 11811 89
all 11812
imp 11813 89
imp 11814 331
= 2942 837
= 395 670
imp 11817 89
all 11818
imp 11819 89
+ 675 263
= 17 11821
imp 11822 89
all 11823
imp 11824 89
imp 11825 89
imp 11820 11826
imp 11827 89
imp 11828 89
imp 3434 11829
imp 11830 89
imp 11831 89
imp 350 11832
imp 11833 89
imp 11834 89
all 11835
imp 11836 89
imp 11837 89
all 11838
imp 11839 89
imp 2954 505
imp 11841 89
imp 11842 89
imp 11840 11843
imp 11844 89
imp 11845 89
imp 11816 11846
imp 11847 89
imp 11848 89
all 11849
imp 11850 89
imp 11851 89
all 11852
imp 11853 89
imp 11854 89
all 11855
imp 11856 89
imp 11857 89
all 11858
imp 11859 89
imp 11799 11860
imp 11861 89
imp 11815 11862
imp 11863 89
= 395 471
imp 11865 89
all 11866
imp 11867 89
imp 11868 534
= 1859 263
imp 11870 89
all 11871
imp 11872 89
= 1864 274
imp 1927 619
imp 11875 89
imp 11876 89
imp 577 11877
imp 11878 89
imp 11879 89
imp 11874 11880
imp 11881 89
imp 11882 89
all 11883
imp 11884 89
imp 11885 89
all 11886
imp 11887 89
imp 11888 89
all 11889
imp 11890 89
imp 11891 89
all 11892
imp 11893 89
imp 11873 11894
imp 11895 89
imp 11869 11896
imp 11897 89
* 5 837
s 11899
+ 11900 1
= 11901 376
imp 11902 89
all 11903
imp 11904 89
+ 381 11899
= 127 11906
imp 11907 89
all 11908
imp 11909 89
imp 11910 89
imp 11905 11911
imp 11912 89
imp 370 11913
imp 1124 11914
all 11915
all 11916
imp 11917 1839
imp 11918 89
imp 11919 89
imp 350 11920
imp 11921 89
imp 11922 89
all 11923
imp 11924 89
imp 11925 89
all 11926
imp 11927 89
* 1159 1120
s 11929
= 7 11930
imp 11931 89
all 11932
imp 11933 89
* 1 11930
+ 11935 5
= 333 11936
imp 11937 89
all 11938
imp 11939 89
imp 11940 89
imp 11934 11941
imp 11942 89
= 0 714
imp 11944 89
imp 11943 11945
imp 11946 89
imp 11947 89
imp 11928 11948
imp 11949 89
imp 11950 89
imp 11898 11951
imp 11952 89
imp 11953 89
imp 11864 11954
imp 11955 89
imp 11956 89
imp 11810 11957
imp 11958 89
imp 11959 89
all 11960
imp 11961 89
imp 11962 89
all 11963
imp 11964 89
imp 11965 89
all 11966
imp 11967 89
imp 11968 89
all 11969
imp 11970 89
imp 11971 89
all 11972
imp 11973 89
imp 11794 11974
imp 11795 1116
imp 11976 89
imp 11975 11977
imp 11978 89
spec 3059 0 4630
mp 11794 4630 4630
intro 11981
dne 11982
intro 11983
mp 11975 4630 11984
refl 0
law 11986
intro 11987
mp 11976 11985 11988
intro 11989
mp 11979 11980 11990
intro 11991
mp 3061 4630 11992
intro 11993
= 113 263
imp 11995 89
all 11996
imp 11997 89
= 25 127
imp 11998 11999
+ 263 1
= 12001 112
imp 12002 89
all 12003
imp 12004 89
imp 12005 191
imp 12006 89
imp 12000 12007
imp 12008 89
imp 12009 89
all 12010
= 25 471
imp 12012 89
all 12013
imp 12014 89
= 8 263
imp 12015 12016
= 1859 17
imp 12018 89
all 12019
imp 12020 89
imp 12021 191
imp 12022 89
imp 12017 12023
imp 12024 89
imp 12025 89
all 12026
imp 12027 89
spec 1114 112 4630
spec 12028 5 12029
= 3564 471
imp 12031 89
all 12032
imp 12033 89
= 3425 333
imp 12035 89
all 12036
imp 12037 89
= 9465 1120
imp 12038 12039
= 906 291
imp 12041 89
all 12042
imp 12043 89
imp 12044 320
imp 12045 89
imp 12040 12046
imp 12047 89
= 3368 291
imp 12049 89
all 12050
imp 12051 89
imp 12052 331
= 3430 435
imp 3398 9509
imp 12055 89
imp 12056 89
imp 12054 12057
imp 12058 89
imp 12059 89
all 12060
imp 12061 89
imp 12062 89
all 12063
imp 12064 89
imp 12065 89
all 12066
imp 12067 89
imp 12068 89
all 12069
imp 12070 89
imp 12038 12071
imp 12072 89
imp 12053 12073
imp 12074 89
= 395 274
imp 12076 89
all 12077
imp 12078 89
imp 12079 534
= 304 263
imp 12081 89
all 12082
imp 12083 89
= 334 274
imp 463 619
imp 12086 89
imp 12087 89
imp 577 12088
imp 12089 89
imp 12090 89
imp 12085 12091
imp 12092 89
imp 12093 89
all 12094
imp 12095 89
imp 12096 89
all 12097
imp 12098 89
imp 12099 89
all 12100
imp 12101 89
imp 12102 89
all 12103
imp 12104 89
imp 12084 12105
imp 12106 89
imp 12080 12107
imp 12108 89
imp 2211 3485
all 12110
all 12111
imp 12112 2231
imp 12113 89
imp 12114 89
imp 350 12115
imp 12116 89
imp 12117 89
all 12118
imp 12119 89
imp 12120 89
all 12121
imp 12122 89
* 1799 837
s 12124
= 7 12125
imp 12126 89
all 12127
imp 12128 89
* 1 12125
+ 12130 5
= 299 12131
imp 12132 89
all 12133
imp 12134 89
imp 12135 89
imp 12129 12136
imp 12137 89
imp 12138 716
imp 12139 89
imp 12140 89
imp 12123 12141
imp 12142 89
imp 12143 89
imp 12109 12144
imp 12145 89
imp 12146 89
imp 12075 12147
imp 12148 89
imp 12149 89
imp 12048 12150
imp 12151 89
imp 12152 89
all 12153
imp 12154 89
imp 12155 89
all 12156
imp 12157 89
imp 12158 89
all 12159
imp 12160 89
imp 12161 89
all 12162
imp 12163 89
imp 12164 89
all 12165
imp 12166 89
imp 12034 12167
imp 12034 89
imp 12169 191
imp 12170 89
imp 12168 12171
imp 12172 89
imp 12173 89
all 12174
imp 12175 89
+ 472 1
= 12177 127
imp 12178 89
all 12179
imp 12180 89
imp 12181 191
= 128 471
imp 12183 89
all 12184
imp 12185 89
= 2206 291
= 395 1902
imp 12188 89
all 12189
imp 12190 89
+ 1907 263
= 17 12192
imp 12193 89
all 12194
imp 12195 89
imp 12196 89
imp 12191 12197
imp 12198 89
imp 12199 89
imp 1899 12200
imp 12201 89
imp 12202 89
imp 350 12203
imp 12204 89
imp 12205 89
all 12206
imp 12207 89
imp 12208 89
all 12209
imp 12210 89
imp 2242 2322
imp 12212 89
imp 12213 89
imp 12211 12214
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
imp 12186 12231
imp 12232 89
imp 12182 12233
imp 12234 89
imp 12235 89
all 12236
= 1853 17
imp 12238 89
all 12239
imp 12240 89
imp 12241 191
= 25 310
imp 12243 89
all 12244
imp 12245 89
= 1790 1120
imp 1892 2439
imp 12248 89
imp 12249 89
imp 12247 12250
imp 12251 89
imp 12252 89
all 12253
imp 12254 89
imp 12255 89
all 12256
imp 12257 89
imp 12258 89
all 12259
imp 12260 89
imp 12261 89
all 12262
imp 12263 89
imp 12246 12264
imp 12265 89
imp 12242 12266
imp 12267 89
imp 12268 89
all 12269
imp 12270 89
spec 2745 127 4630
spec 12271 17 12272
= 7234 310
imp 12274 89
all 12275
imp 12276 89
= 2860 837
imp 12278 89
all 12279
imp 12280 89
= 10136 333
imp 12281 12282
= 8996 1120
imp 12284 89
all 12285
imp 12286 89
imp 12287 320
imp 12288 89
imp 12283 12289
imp 12290 89
= 9476 1120
imp 12292 89
all 12293
imp 12294 89
imp 12295 331
= 9905 667
imp 9506 10155
imp 12298 89
imp 12299 89
imp 12297 12300
imp 12301 89
imp 12302 89
all 12303
imp 12304 89
imp 12305 89
all 12306
imp 12307 89
imp 12308 89
all 12309
imp 12310 89
imp 12311 89
all 12312
imp 12313 89
imp 12281 12314
imp 12315 89
imp 12296 12316
imp 12317 89
imp 546 9546
all 12319
all 12320
imp 12321 3501
imp 12322 89
imp 12323 89
imp 350 12324
imp 12325 89
imp 12326 89
all 12327
imp 12328 89
imp 12329 89
all 12330
imp 12331 89
* 2215 299
s 12333
= 7 12334
imp 12335 89
all 12336
imp 12337 89
* 1 12334
+ 12339 5
= 435 12340
imp 12341 89
all 12342
imp 12343 89
imp 12344 89
imp 12338 12345
imp 12346 89
imp 12347 716
imp 12348 89
imp 12349 89
imp 12332 12350
imp 12351 89
imp 12352 89
imp 3469 12353
imp 12354 89
imp 12355 89
imp 12318 12356
imp 12357 89
imp 12358 89
imp 12291 12359
imp 12360 89
imp 12361 89
all 12362
imp 12363 89
imp 12364 89
all 12365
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
imp 12277 12376
imp 12277 89
imp 12378 191
imp 12379 89
imp 12377 12380
imp 12381 89
imp 12382 89
all 12383
imp 12384 89
imp 2615 191
= 2206 471
imp 1826 12214
imp 12388 89
imp 12389 89
imp 12387 12390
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
imp 12401 89
all 12402
imp 12403 89
imp 132 12404
imp 12405 89
imp 12386 12406
imp 12407 89
imp 12408 89
all 12409
= 434 17
imp 12411 89
all 12412
imp 12413 89
imp 12414 191
imp 11999 89
all 12416
imp 12417 89
= 1790 310
imp 2500 2439
imp 12420 89
imp 12421 89
imp 12419 12422
imp 12423 89
imp 12424 89
all 12425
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
imp 12418 12436
imp 12437 89
imp 12415 12438
imp 12439 89
imp 12440 89
all 12441
imp 12442 89
spec 2745 5 4630
spec 12443 17 12444
= 7260 274
imp 12446 89
all 12447
imp 12448 89
= 906 299
imp 12450 89
all 12451
imp 12452 89
+ 1120 127
= 12454 837
imp 12453 12455
= 536 333
imp 12457 89
all 12458
imp 12459 89
imp 12460 320
imp 12461 89
imp 12456 12462
imp 12463 89
= 849 333
imp 12465 89
all 12466
imp 12467 89
imp 12468 331
= 911 425
imp 947 505
imp 12471 89
imp 12472 89
imp 879 12473
imp 12474 89
imp 12475 89
imp 12470 12476
imp 12477 89
imp 12478 89
all 12479
imp 12480 89
imp 12481 89
all 12482
imp 12483 89
imp 12484 89
all 12485
imp 12486 89
imp 12487 89
all 12488
imp 12489 89
imp 12453 12490
imp 12491 89
imp 12469 12492
imp 12493 89
imp 1896 991
all 12495
all 12496
imp 12497 1916
imp 12498 89
imp 12499 89
imp 350 12500
imp 12501 89
imp 12502 89
all 12503
imp 12504 89
imp 12505 89
all 12506
imp 12507 89
* 550 435
s 12509
= 7 12510
imp 12511 89
all 12512
imp 12513 89
* 1 12510
+ 12515 5
= 667 12516
imp 12517 89
all 12518
imp 12519 89
imp 12520 89
imp 12514 12521
imp 12522 89
imp 12523 716
imp 12524 89
imp 12525 89
imp 12508 12526
imp 12527 89
imp 12528 89
imp 9941 12529
imp 12530 89
imp 12531 89
imp 12494 12532
imp 12533 89
imp 12534 89
imp 12464 12535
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
imp 12546 89
all 12547
imp 12548 89
imp 12549 89
all 12550
imp 12551 89
imp 12449 12552
imp 12449 89
imp 12554 191
imp 12555 89
imp 12553 12556
imp 12557 89
imp 12558 89
all 12559
imp 12560 89
* 5 333
s 12562
+ 12563 1
= 12564 376
imp 12565 89
all 12566
imp 12567 89
+ 381 12562
= 127 12569
imp 12570 89
all 12571
imp 12572 89
imp 12573 89
imp 12568 12574
imp 12575 89
imp 370 12576
imp 1155 12577
all 12578
all 12579
imp 5654 89
imp 12580 12581
imp 12582 89
imp 12583 89
imp 350 12584
imp 12585 89
imp 12586 89
all 12587
imp 12588 89
imp 12589 89
all 12590
imp 12591 89
imp 12592 89
all 12593
imp 1657 11914
all 12595
all 12596
imp 12597 1733
imp 12598 89
imp 12599 89
imp 350 12600
imp 12601 89
imp 12602 89
all 12603
imp 12604 89
imp 12605 89
all 12606
imp 12607 89
imp 12608 89
all 12609
imp 12610 89
spec 2845 263 4630
spec 12611 112 12612
= 7374 291
imp 12614 89
all 12615
imp 12616 89
= 8996 435
imp 12618 89
all 12619
imp 12620 89
+ 333 127
= 12622 299
imp 12621 12623
= 3163 837
imp 12625 89
all 12626
imp 12627 89
imp 12628 320
imp 12629 89
imp 12624 12630
imp 12631 89
= 8939 837
imp 12633 89
all 12634
imp 12635 89
imp 12636 331
= 9001 312
imp 9036 505
imp 12639 89
imp 12640 89
imp 8969 12641
imp 12642 89
imp 12643 89
imp 12638 12644
imp 12645 89
imp 12646 89
all 12647
imp 12648 89
imp 12649 89
all 12650
imp 12651 89
imp 12652 89
all 12653
imp 12654 89
imp 12655 89
all 12656
imp 12657 89
imp 12621 12658
imp 12659 89
imp 12637 12660
imp 12661 89
* 1900 667
s 12663
= 7 12664
imp 12665 89
all 12666
imp 12667 89
* 1 12664
+ 12669 5
= 425 12670
imp 12671 89
all 12672
imp 12673 89
imp 12674 89
imp 12668 12675
imp 12676 89
imp 12677 716
imp 12678 89
imp 12679 89
imp 9188 12680
imp 12681 89
imp 12682 89
imp 971 12683
imp 12684 89
imp 12685 89
imp 12662 12686
imp 12687 89
imp 12688 89
imp 12632 12689
imp 12690 89
imp 12691 89
all 12692
imp 12693 89
imp 12694 89
all 12695
imp 12696 89
imp 12697 89
all 12698
imp 12699 89
imp 12700 89
all 12701
imp 12702 89
imp 12703 89
all 12704
imp 12705 89
imp 12617 12706
imp 12617 89
imp 12708 191
imp 12709 89
imp 12707 12710
imp 12711 89
imp 12712 89
all 12713
imp 12714 89
imp 11943 89
all 12716
* 168 333
s 12718
= 7 12719
imp 12720 89
all 12721
imp 12722 89
* 1 12719
+ 12724 5
= 837 12725
imp 12726 89
all 12727
imp 12728 89
imp 12729 89
imp 12723 12730
imp 12731 89
imp 12732 89
all 12733
imp 12734 89
= 299 363
imp 12736 89
all 12737
imp 12738 89
imp 12739 89
imp 361 12740
imp 12741 89
imp 12742 89
all 12743
imp 12744 89
all 12745
spec 1336 291 4630
spec 12746 274 12747
spec 12735 263 12748
= 7407 1120
imp 12750 89
all 12751
imp 12752 89
= 536 667
imp 12754 89
all 12755
imp 12756 89
= 11596 435
imp 12757 12758
= 3622 299
imp 12760 89
all 12761
imp 12762 89
imp 12763 320
imp 12764 89
imp 12759 12765
imp 12766 89
= 3631 299
imp 12768 89
all 12769
imp 12770 89
imp 12771 331
= 541 305
imp 3673 11615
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
imp 12757 12790
imp 12791 89
imp 12772 12792
imp 12793 89
imp 429 3710
all 12795
all 12796
imp 12797 452
imp 12798 89
imp 12799 89
imp 350 12800
imp 12801 89
imp 12802 89
all 12803
imp 12804 89
imp 12805 89
all 12806
imp 12807 89
* 848 425
s 12809
= 7 12810
imp 12811 89
all 12812
imp 12813 89
* 1 12810
+ 12815 5
= 312 12816
imp 12817 89
all 12818
imp 12819 89
imp 12820 89
imp 12814 12821
imp 12822 89
imp 12823 716
imp 12824 89
imp 12825 89
imp 12808 12826
imp 12827 89
imp 12828 89
imp 9060 12829
imp 12830 89
imp 12831 89
imp 12794 12832
imp 12833 89
imp 12834 89
imp 12767 12835
imp 12836 89
imp 12837 89
all 12838
imp 12839 89
imp 12840 89
all 12841
imp 12842 89
imp 12843 89
all 12844
imp 12845 89
imp 12846 89
all 12847
imp 12848 89
imp 12849 89
all 12850
imp 12851 89
imp 12753 12852
imp 12753 89
imp 12854 191
imp 12855 89
imp 12853 12856
imp 12857 89
imp 12858 89
all 12859
imp 12860 89
* 274 310
* 12862 471
* 12863 263
= 12864 714
imp 12865 89
imp 12677 12866
imp 12867 89
imp 12868 89
imp 9188 12869
imp 12870 89
imp 12871 89
imp 971 12872
imp 12873 89
imp 12874 89
imp 12662 12875
imp 12876 89
imp 12877 89
imp 12632 12878
imp 12879 89
imp 12880 89
all 12881
imp 12882 89
imp 12883 89
all 12884
imp 12885 89
imp 12886 89
all 12887
imp 12888 89
imp 12889 89
all 12890
imp 12891 89
imp 12892 89
all 12893
imp 12894 89
imp 12617 12895
= 714 0
imp 12708 12897
imp 12898 89
imp 12896 12899
imp 12900 89
spec 12859 714 4630
+ 1120 274
= 12903 837
imp 12453 12904
= 274 0
imp 12460 12906
imp 12907 89
imp 12905 12908
imp 12909 89
= 8744 1120
imp 12911 89
all 12912
imp 12913 89
imp 12914 534
= 2860 291
imp 12916 89
all 12917
imp 12918 89
= 9905 837
imp 11840 9920
imp 12921 89
imp 12922 89
imp 12920 12923
imp 12924 89
imp 12925 89
all 12926
imp 12927 89
imp 12928 89
all 12929
imp 12930 89
imp 12931 89
all 12932
imp 12933 89
imp 12934 89
all 12935
imp 12936 89
imp 12919 12937
imp 12938 89
imp 12915 12939
imp 12940 89
* 310 471
* 12942 263
* 12943 127
= 12944 714
imp 12945 89
imp 12523 12946
imp 12947 89
imp 12948 89
imp 12508 12949
imp 12950 89
imp 12951 89
imp 12941 12952
imp 12953 89
imp 12954 89
imp 12494 12955
imp 12956 89
imp 12957 89
imp 12910 12958
imp 12959 89
imp 12960 89
all 12961
imp 12962 89
imp 12963 89
all 12964
imp 12965 89
imp 12966 89
all 12967
imp 12968 89
imp 12969 89
all 12970
imp 12971 89
spec 12893 127 4630
+ 291 310
= 12974 333
imp 12281 12975
= 310 0
imp 12287 12977
imp 12978 89
imp 12976 12979
imp 12980 89
= 471 0
imp 12295 12982
* 59 1120
= 12984 17
imp 12985 89
imp 499 12986
imp 12987 89
imp 12988 89
imp 9917 12989
imp 12990 89
imp 12991 89
imp 9506 12992
imp 12993 89
imp 12994 89
imp 12297 12995
imp 12996 89
imp 12997 89
all 12998
imp 12999 89
imp 13000 89
all 13001
imp 13002 89
imp 13003 89
all 13004
imp 13005 89
imp 13006 89
all 13007
imp 13008 89
imp 12281 13009
imp 13010 89
imp 12983 13011
imp 13012 89
= 8168 291
imp 13014 89
all 13015
imp 13016 89
imp 13017 534
= 3425 274
imp 13019 89
all 13020
imp 13021 89
= 3430 333
= 395 438
imp 13024 89
all 13025
imp 13026 89
+ 443 263
= 17 13028
imp 13029 89
all 13030
imp 13031 89
imp 13032 89
imp 13027 13033
imp 13034 89
imp 13035 89
imp 432 13036
imp 13037 89
imp 13038 89
imp 350 13039
imp 13040 89
imp 13041 89
all 13042
imp 13043 89
imp 13044 89
all 13045
imp 13046 89
imp 13047 3448
imp 13048 89
imp 13049 89
imp 13023 13050
imp 13051 89
imp 13052 89
all 13053
imp 13054 89
imp 13055 89
all 13056
imp 13057 89
imp 13058 89
all 13059
imp 13060 89
imp 13061 89
all 13062
imp 13063 89
imp 13022 13064
imp 13065 89
imp 13018 13066
imp 13067 89
* 471 263
* 13069 127
* 13070 112
* 471 17
* 13072 5
* 13073 1
= 13071 13074
imp 13075 89
imp 12347 13076
imp 13077 89
imp 13078 89
imp 12332 13079
imp 13080 89
imp 13081 89
imp 13068 13082
imp 13083 89
imp 13084 89
imp 13013 13085
imp 13086 89
imp 13087 89
imp 12981 13088
imp 13089 89
imp 13090 89
all 13091
imp 13092 89
imp 13093 89
all 13094
imp 13095 89
imp 13096 89
all 13097
imp 13098 89
spec 12970 112 4630
+ 274 471
= 13101 1120
imp 12038 13102
imp 12044 12982
imp 13104 89
imp 13103 13105
imp 13106 89
imp 12052 11685
* 59 291
= 13109 17
imp 13110 89
imp 499 13111
imp 13112 89
imp 13113 89
imp 3445 13114
imp 13115 89
imp 13116 89
imp 3398 13117
imp 13118 89
imp 13119 89
imp 12054 13120
imp 13121 89
imp 13122 89
all 13123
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
imp 12038 13134
imp 13135 89
imp 13108 13136
imp 13137 89
= 1853 274
imp 13139 89
all 13140
imp 13141 89
imp 13142 320
= 304 310
imp 13144 89
all 13145
imp 13146 89
= 334 1120
imp 463 1933
imp 13149 89
imp 13150 89
imp 1892 13151
imp 13152 89
imp 13153 89
imp 13148 13154
imp 13155 89
imp 13156 89
all 13157
imp 13158 89
imp 13159 89
all 13160
imp 13161 89
imp 13162 89
all 13163
imp 13164 89
imp 13165 89
all 13166
imp 13167 89
imp 13147 13168
imp 13169 89
imp 13143 13170
imp 13171 89
* 263 127
* 13173 112
* 13174 17
* 13173 5
* 13176 1
= 13175 13177
imp 13178 89
imp 12138 13179
imp 13180 89
imp 13181 89
imp 12123 13182
imp 13183 89
imp 13184 89
imp 13172 13185
imp 13186 89
imp 13187 89
imp 13138 13188
imp 13189 89
imp 13190 89
imp 13107 13191
imp 13192 89
imp 13193 89
all 13194
imp 13195 89
imp 13196 89
all 13197
imp 13198 89
spec 13097 17 4630
+ 310 263
= 13201 291
imp 2857 13202
imp 2864 11685
imp 13204 89
imp 13203 13205
imp 13206 89
imp 2873 320
imp 2910 13151
imp 13209 89
imp 13210 89
imp 2875 13211
imp 13212 89
imp 13213 89
all 13214
imp 13215 89
imp 13216 89
all 13217
imp 13218 89
imp 13219 89
all 13220
imp 13221 89
imp 13222 89
all 13223
imp 13224 89
imp 2857 13225
imp 13226 89
imp 13208 13227
imp 13228 89
= 12177 310
imp 13230 89
all 13231
imp 13232 89
imp 13233 331
= 2937 471
imp 13235 89
all 13236
imp 13237 89
= 2942 291
imp 12211 11843
imp 13240 89
imp 13241 89
imp 13239 13242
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
imp 13253 89
all 13254
imp 13255 89
imp 13238 13256
imp 13257 89
imp 13234 13258
imp 13259 89
imp 2997 1815
imp 13261 89
imp 13262 89
imp 350 13263
imp 13264 89
imp 13265 89
all 13266
imp 13267 89
imp 13268 89
all 13269
imp 13270 89
* 127 112
* 13272 17
* 13273 5
* 13273 1
= 13274 13275
imp 13276 89
imp 3023 13277
imp 13278 89
imp 13279 89
imp 13271 13280
imp 13281 89
imp 13282 89
imp 13260 13283
imp 13284 89
imp 13285 89
imp 13229 13286
imp 13287 89
imp 13288 89
imp 13207 13289
imp 13290 89
imp 13291 89
all 13292
imp 13293 89
spec 13197 5 4630
= 714 714
imp 13296 89
imp 11943 13297
imp 13298 89
imp 13299 89
imp 11928 13300
imp 13301 89
imp 13302 89
imp 11898 13303
imp 13304 89
imp 13305 89
imp 11864 13306
imp 13307 89
imp 13308 89
imp 11810 13309
imp 13310 89
spec 13292 1 4630
mp 11810 4630 4630
mp 11864 4630 4630
mp 11898 4630 4630
mp 11928 4630 4630
mp 11943 4630 4630
refl 714
law 13318
mp 13296 13317 13319
intro 13320
mp 13299 13316 13321
intro 13322
mp 13302 13315 13323
intro 13324
mp 13305 13314 13325
intro 13326
mp 13308 13313 13327
intro 13328
mp 13311 13312 13329
intro 13330
mp 13294 13295 13331
intro 13332
mp 13199 13200 13333
intro 13334
mp 13099 13100 13335
intro 13336
mp 12972 12973 13337
intro 13338
intro 13339
mp 12896 4630 13340
mp 12617 4630 4630
intro 13342
dne 13343
intro 13344
mp 12898 13341 13345
intro 13346
mp 12901 12902 13347
intro 13348
mp 12861 4630 13349
intro 13350
gen 13351
mp 12717 12749 13352
intro 13353
dne 13354
mp 12715 4630 13355
intro 13356
gen 13357
mp 12594 12613 13358
intro 13359
dne 13360
mp 12561 4630 13361
intro 13362
gen 13363
mp 12410 12445 13364
intro 13365
dne 13366
mp 12385 4630 13367
intro 13368
gen 13369
mp 12237 12273 13370
intro 13371
dne 13372
mp 12176 4630 13373
intro 13374
gen 13375
mp 12011 12030 13376
intro 13377
dne 13378
mp 3061 4630 13379
intro 13380
mp 11795 11994 13381
intro 13382
dne 13383
gen 13384
gen 13385
gen 13386
gen 13387
gen 13388
gen 13389
mp 3067 11790 13390
intro 13391
imp 2810 2096
imp 13393 89
imp 13394 89
imp 350 13395
imp 13396 89
imp 13397 89
all 13398
imp 13399 89
imp 13400 89
all 13401
imp 13402 89
imp 13403 89
all 13404
imp 13405 89
imp 2844 13406
all 13407
* 5 471
s 13409
+ 13410 1
= 13411 376
imp 13412 89
all 13413
imp 13414 89
+ 381 13409
= 127 13416
imp 13417 89
all 13418
imp 13419 89
imp 13420 89
imp 13415 13421
imp 13422 89
imp 370 13423
imp 1223 13424
all 13425
all 13426
imp 13427 2069
imp 13428 89
imp 13429 89
imp 350 13430
imp 13431 89
imp 13432 89
all 13433
imp 13434 89
imp 13435 89
all 13436
imp 13437 89
imp 13438 89
all 13439
imp 13440 89
ind 2844
spec 13439 51 4630
spec 2776 1 4630
mp 2776 13443 13444
intro 13445
mp 13441 13442 13446
= 169 1159
imp 13448 89
all 13449
imp 13450 89
* 5 274
s 13452
+ 13453 1
= 13454 376
imp 13455 89
all 13456
imp 13457 89
+ 381 13452
= 127 13459
imp 13460 89
all 13461
imp 13462 89
imp 13463 89
imp 13458 13464
imp 13465 89
imp 370 13466
imp 13451 13467
all 13468
all 13469
imp 4943 89
imp 13470 13471
imp 13472 89
imp 13473 89
imp 350 13474
imp 13475 89
imp 13476 89
all 13477
imp 13478 89
imp 13479 89
all 13480
imp 13481 89
imp 13482 89
all 13483
imp 13484 89
* 1 17
spec 13483 13486 4630
imp 2111 13467
all 13488
all 13489
imp 13490 2130
imp 13491 89
imp 13492 89
imp 350 13493
imp 13494 89
imp 13495 89
all 13496
imp 13497 89
imp 13498 89
all 13499
imp 13500 89
* 112 471
s 13502
+ 13503 1
= 13504 3566
imp 13505 89
all 13506
imp 13507 89
+ 3571 13502
= 17 13509
imp 13510 89
all 13511
imp 13512 89
imp 13513 89
imp 13508 13514
imp 13515 89
imp 13516 89
imp 13470 13517
imp 13518 89
imp 13519 89
imp 350 13520
imp 13521 89
imp 13522 89
all 13523
imp 13524 89
imp 13525 89
all 13526
imp 13527 89
imp 13501 13528
* 5 291
s 13530
+ 13531 1
= 13532 376
imp 13533 89
all 13534
imp 13535 89
+ 381 13530
= 127 13537
imp 13538 89
all 13539
imp 13540 89
imp 13541 89
imp 13536 13542
imp 13543 89
imp 370 13544
imp 1657 13545
all 13546
all 13547
imp 13548 1733
imp 13549 89
imp 13550 89
imp 350 13551
imp 13552 89
imp 13553 89
all 13554
imp 13555 89
imp 13556 89
all 13557
imp 13558 89
imp 1748 13545
all 13560
all 13561
* 112 310
s 13563
+ 13564 1
= 13565 1757
imp 13566 89
all 13567
imp 13568 89
+ 1762 13563
= 17 13570
imp 13571 89
all 13572
imp 13573 89
imp 13574 89
imp 13569 13575
imp 13576 89
imp 13577 89
imp 13562 13578
imp 13579 89
imp 13580 89
imp 350 13581
imp 13582 89
imp 13583 89
all 13584
imp 13585 89
imp 13586 89
all 13587
imp 13588 89
imp 13559 13589
all 13590
spec 2840 17 4630
spec 13591 5 13592
spec 13529 1 13593
mp 2807 13594 4630
mp 2837 13487 13595
intro 13596
mp 13485 4630 13597
intro 13598
gen 13599
mp 2843 4630 13600
intro 13601
dne 13602
intro 13603
gen 13604
mp 13408 13447 13605
gen 13606
mp 2846 13392 13607
intro 13608
* 127 471
s 13610
+ 13611 1
= 13612 3566
imp 13613 89
all 13614
imp 13615 89
+ 3571 13610
= 17 13617
imp 13618 89
all 13619
imp 13620 89
imp 13621 89
imp 13616 13622
imp 13623 89
imp 13624 89
imp 13470 13625
imp 13626 89
imp 13627 89
imp 350 13628
imp 13629 89
imp 13630 89
all 13631
imp 13632 89
imp 13633 89
all 13634
imp 13635 89
= 169 275
imp 13637 89
all 13638
imp 13639 89
imp 13640 13545
all 13641
all 13642
* 263 310
s 13644
+ 13645 1
= 13646 5366
imp 13647 89
all 13648
imp 13649 89
+ 5371 13644
= 17 13651
imp 13652 89
all 13653
imp 13654 89
imp 13655 89
imp 13650 13656
imp 13657 89
imp 13658 89
imp 13643 13659
imp 13660 89
imp 13661 89
imp 350 13662
imp 13663 89
imp 13664 89
all 13665
imp 13666 89
imp 13667 89
all 13668
imp 13669 89
imp 13640 7301
all 13671
all 13672
imp 13673 89
imp 13658 13674
imp 13675 89
imp 13676 89
all 13677
imp 13678 89
imp 13679 89
all 13680
= 273 6068
imp 13682 89
all 13683
imp 13684 89
+ 6073 112
= 17 13686
imp 13687 89
all 13688
imp 13689 89
imp 13690 89
imp 13685 13691
imp 13692 89
imp 7287 7333
all 13694
all 13695
imp 13696 89
imp 13693 13697
imp 13698 89
imp 13699 89
all 13700
imp 13701 89
imp 13702 89
all 13703
imp 13704 89
* 17 127
spec 1686 256 7369
spec 13705 13706 13707
* 5 1120
s 13709
+ 13710 1
= 13711 376
imp 13712 89
all 13713
imp 13714 89
+ 381 13709
= 127 13716
imp 13717 89
all 13718
imp 13719 89
imp 13720 89
imp 13715 13721
imp 13722 89
imp 370 13723
imp 7287 13724
all 13725
all 13726
* 471 274
s 13728
+ 13729 1
= 13730 6068
imp 13731 89
all 13732
imp 13733 89
+ 6073 13728
= 17 13735
imp 13736 89
all 13737
imp 13738 89
imp 13739 89
imp 13734 13740
imp 13741 89
imp 13742 89
imp 13727 13743
imp 13744 89
imp 13745 89
imp 350 13746
imp 13747 89
imp 13748 89
all 13749
imp 13750 89
imp 13751 89
all 13752
imp 13753 89
imp 7332 12577
all 13755
all 13756
* 310 291
s 13758
+ 13759 1
= 13760 7315
imp 13761 89
all 13762
imp 13763 89
+ 7320 13758
= 17 13765
imp 13766 89
all 13767
imp 13768 89
imp 13769 89
imp 13764 13770
imp 13771 89
imp 13772 89
imp 13757 13773
imp 13774 89
imp 13775 89
imp 350 13776
imp 13777 89
imp 13778 89
all 13779
imp 13780 89
imp 13781 89
all 13782
imp 13783 89
= 112 343
imp 13785 89
all 13786
imp 13787 89
imp 13788 89
imp 342 13789
imp 13790 89
= 263 363
imp 13792 89
all 13793
imp 13794 89
imp 13795 89
imp 361 13796
imp 13797 89
= 263 13716
imp 13799 89
all 13800
imp 13801 89
imp 13802 89
imp 13715 13803
imp 13804 89
imp 13798 13805
imp 7287 13806
all 13807
all 13808
= 112 13735
imp 13810 89
all 13811
imp 13812 89
imp 13813 89
imp 13734 13814
imp 13815 89
imp 13816 89
imp 13809 13817
imp 13818 89
imp 13819 89
imp 13791 13820
imp 13821 89
imp 13822 89
all 13823
imp 13824 89
spec 13782 5 4630
spec 13823 1 4630
= 338 7533
imp 13828 89
all 13829
imp 13830 89
+ 7538 51
= 127 13832
imp 13833 89
all 13834
imp 13835 89
imp 13836 89
imp 13831 13837
imp 13838 89
= 231 472
imp 13840 89
all 13841
imp 13842 89
imp 7550 7585
spec 13672 0 4630
spec 13844 51 13845
spec 235 263 4630
mp 13843 13846 13847
mp 13839 13848 4630
mp 350 4630 13849
= 5 310
imp 13851 89
* 374 263
s 13853
= 13532 13854
imp 13855 89
all 13856
imp 13857 89
* 1 13854
+ 13859 13530
= 471 13860
imp 13861 89
all 13862
imp 13863 89
imp 13864 89
imp 13858 13865
imp 13866 89
+ 374 1
= 13868 275
imp 13869 89
all 13870
imp 13871 89
= 7998 1799
imp 13873 89
all 13874
imp 13875 89
= 7 7612
imp 13877 89
all 13878
imp 13879 89
+ 7617 5
= 310 13881
imp 13882 89
all 13883
imp 13884 89
imp 13885 89
imp 13880 13886
imp 13887 89
= 7 756
imp 13889 89
all 13890
imp 13891 89
+ 761 5
= 263 13893
imp 13894 89
all 13895
imp 13896 89
imp 13897 89
imp 13892 13898
imp 13899 89
imp 13888 13900
imp 13876 13901
* 1 274
imp 1672 7300
imp 7332 13904
all 13905
spec 13906 6 4630
spec 13902 13903 13907
= 273 5
imp 13909 89
all 13910
imp 13911 89
= 7998 6
imp 13913 89
all 13914
imp 13915 89
imp 13912 13916
spec 175 6 4630
spec 13917 310 13918
mp 467 13919 4630
mp 13872 13908 13920
= 273 291
imp 13922 89
all 13923
imp 13924 89
= 7 7597
imp 13926 89
all 13927
imp 13928 89
+ 7602 5
= 310 13930
imp 13931 89
all 13932
imp 13933 89
imp 13934 89
imp 13929 13935
imp 13936 89
= 13711 7612
imp 13938 89
all 13939
imp 13940 89
+ 7617 13709
= 310 13942
imp 13943 89
all 13944
imp 13945 89
imp 13946 89
imp 13941 13947
imp 13948 89
imp 13937 13949
imp 13925 13950
* 374 310
s 13952
= 12564 13953
imp 13954 89
all 13955
imp 13956 89
* 1 13953
+ 13958 12562
= 274 13959
imp 13960 89
all 13961
imp 13962 89
imp 13963 89
imp 13957 13964
imp 13965 89
imp 1672 13966
imp 1124 13967
all 13968
spec 13969 5 4630
spec 13951 1 13970
mp 467 13971 4630
all 13906
imp 2621 1705
all 13974
all 13975
= 273 1799
imp 13977 89
all 13978
imp 13979 89
imp 1599 13937
imp 13980 13981
imp 13976 13982
* 168 291
s 13984
= 7 13985
imp 13986 89
all 13987
imp 13988 89
* 1 13985
+ 13990 5
= 1120 13991
imp 13992 89
all 13993
imp 13994 89
imp 13995 89
imp 13989 13996
imp 13997 89
imp 13998 1672
imp 2287 13999
all 14000
all 14001
imp 7300 1672
imp 7332 14003
imp 14002 14004
all 14005
* 168 1120
s 14007
= 7 14008
imp 14009 89
all 14010
imp 14011 89
* 1 14008
+ 14013 5
= 333 14014
imp 14015 89
all 14016
imp 14017 89
imp 14018 89
imp 14012 14019
imp 14020 89
imp 14021 1704
imp 1491 14022
all 14023
all 14024
imp 1506 1704
imp 1712 14026
imp 14025 14027
all 14028
all 14029
= 1120 1499
imp 14031 89
all 14032
imp 14033 89
imp 14034 89
imp 1497 14035
imp 14036 89
imp 12732 14037
imp 1491 14038
all 14039
all 14040
= 274 1618
imp 14042 89
all 14043
imp 14044 89
imp 14045 89
imp 1616 14046
imp 14047 89
imp 14048 13998
imp 1712 14049
imp 14041 14050
all 14051
all 14052
all 14053
* 168 837
s 14055
= 7 14056
imp 14057 89
all 14058
imp 14059 89
* 1 14056
+ 14061 5
= 299 14062
imp 14063 89
all 14064
imp 14065 89
imp 14066 89
imp 14060 14067
imp 14068 89
imp 14069 1506
imp 1491 14070
all 14071
all 14072
imp 1719 14021
imp 1712 14074
imp 14073 14075
all 14076
all 14077
all 14078
all 14079
= 435 1697
imp 14081 89
all 14082
imp 14083 89
imp 14084 89
imp 1695 14085
imp 14086 89
imp 14087 1506
imp 1491 14088
all 14089
all 14090
= 837 1499
imp 14092 89
all 14093
imp 14094 89
imp 14095 89
imp 1497 14096
imp 14097 89
imp 1719 14098
imp 1712 14099
imp 14091 14100
all 14101
all 14102
all 14103
all 14104
all 14105
spec 1728 263 4630
spec 14106 127 14107
spec 14080 112 14108
spec 14054 17 14109
spec 14030 1159 14110
spec 14006 5 14111
spec 13983 1 14112
mp 13973 14113 4630
mp 13640 14114 4630
mp 370 14115 4630
mp 7300 13972 14116
mp 13867 13921 14117
intro 14118
= 25 274
imp 14120 89
all 14121
imp 14122 89
= 17 1
imp 14124 89
imp 14125 13912
imp 121 14126
spec 210 5 4630
spec 14127 310 14128
= 273 6
imp 14130 89
all 14131
imp 14132 89
imp 14133 121
spec 1269 5 4630
spec 14134 310 14135
mp 13640 14136 4630
mp 14123 14129 14137
mp 13852 14138 4630
mp 467 14119 14139
mp 13544 4630 14140
intro 14141
* 17 1120
s 14143
+ 14144 1
s 6
* 14146 127
s 14147
= 14145 14148
imp 14149 89
all 14150
imp 14151 89
* 1 14148
+ 14153 14143
= 263 14154
imp 14155 89
all 14156
imp 14157 89
imp 14158 89
imp 14152 14159
imp 14160 89
= 1 17
refl 5
law 14163
subst 14162 5 310 4630 14164
* 2625 127
s 14166
= 13711 14167
imp 14168 89
all 14169
imp 14170 89
* 1 14167
+ 14172 13709
= 263 14173
imp 14174 89
all 14175
imp 14176 89
imp 14177 89
imp 14171 14178
imp 14179 89
* 275 112
s 14181
= 7 14182
imp 14183 89
all 14184
imp 14185 89
* 1 14182
+ 14187 5
= 127 14188
imp 14189 89
all 14190
imp 14191 89
imp 14192 89
imp 14186 14193
imp 14194 89
= 1853 14182
imp 14196 89
all 14197
imp 14198 89
+ 14187 310
= 127 14200
imp 14201 89
all 14202
imp 14203 89
imp 14204 89
imp 14199 14205
imp 14206 89
* 1799 127
s 14208
= 8168 14209
imp 14210 89
all 14211
imp 14212 89
* 1 14209
+ 14214 274
= 263 14215
imp 14216 89
all 14217
imp 14218 89
imp 14219 89
imp 14213 14220
imp 14221 89
= 7 14209
imp 14223 89
all 14224
imp 14225 89
+ 14214 5
= 263 14227
imp 14228 89
all 14229
imp 14230 89
imp 14231 89
imp 14226 14232
imp 14233 89
= 310 1
imp 14234 14235
imp 14222 14236
* 2215 263
s 14238
= 169 14239
imp 14240 89
all 14241
imp 14242 89
* 1 14239
+ 14244 17
= 471 14245
imp 14246 89
all 14247
imp 14248 89
imp 14249 89
imp 14243 14250
imp 14251 89
= 7 14239
imp 14253 89
all 14254
imp 14255 89
+ 14244 5
= 471 14257
imp 14258 89
all 14259
imp 14260 89
imp 14261 89
imp 14256 14262
imp 14263 89
imp 14264 104
imp 14252 14265
all 14266
imp 13937 104
imp 7610 14268
all 14269
all 14270
= 274 265
imp 14272 89
all 14273
imp 14274 89
imp 14275 89
imp 262 14276
imp 14277 89
= 274 1592
imp 14279 89
all 14280
imp 14281 89
imp 14282 89
imp 1591 14283
imp 14284 89
imp 14285 104
imp 14278 14286
all 14287
all 14288
all 14289
spec 1605 112 4630
spec 14290 17 14291
spec 14271 310 14292
spec 14267 471 14293
spec 14237 1 14294
* 275 263
s 14296
= 1853 14297
imp 14298 89
all 14299
imp 14300 89
* 1 14297
+ 14302 310
= 471 14303
imp 14304 89
all 14305
imp 14306 89
imp 14307 89
imp 14301 14308
imp 14309 89
* 1799 471
s 14311
= 7 14312
imp 14313 89
all 14314
imp 14315 89
* 1 14312
+ 14317 5
= 310 14318
imp 14319 89
all 14320
imp 14321 89
imp 14322 89
imp 14316 14323
imp 14324 89
imp 14325 14234
imp 8748 14326
spec 13906 310 4630
spec 14327 471 14328
mp 8743 14329 8783
mp 14310 14330 4630
mp 14207 14295 14331
= 169 1420
imp 14333 89
all 14334
imp 14335 89
* 1 1420
+ 14337 17
= 263 14338
imp 14339 89
all 14340
imp 14341 89
imp 14342 89
imp 14336 14343
imp 14344 89
subst 14345 5 310 4630 4630
mp 14195 14332 14346
subst 14180 471 1 14347 4630
subst 14161 310 5 14165 14348
mp 13544 4630 14349
intro 14350
mp 13852 14142 14351
intro 14352
dne 14353
intro 14354
intro 14355
gen 14356
gen 14357
mp 13643 4630 14358
mp 13658 14359 4630
intro 14360
mp 13661 13850 14361
intro 14362
mp 13664 13827 14363
intro 14364
mp 13825 13826 14365
intro 14366
intro 14367
mp 13673 4630 4630
intro 14369
intro 14370
mp 13675 4630 14371
intro 14372
dne 14373
mp 13673 14368 14374
intro 14375
mp 13658 4630 4630
intro 14377
intro 14378
mp 13675 4630 14379
intro 14380
dne 14381
mp 13658 14376 14382
intro 14383
mp 13676 14384 4630
mp 13784 4630 14385
intro 14386
gen 14387
mp 13678 4630 14388
intro 14389
dne 14390
mp 13754 4630 14391
intro 14392
gen 14393
mp 13681 13708 14394
intro 14395
dne 14396
intro 14397
mp 1653 4630 4630
intro 14399
intro 14400
mp 2797 4630 14401
intro 14402
dne 14403
mp 1653 14398 14404
intro 14405
mp 2796 4630 4630
intro 14407
intro 14408
mp 2797 4630 14409
intro 14410
dne 14411
mp 2796 14406 14412
intro 14413
mp 2798 4630 4630
intro 14415
intro 14416
mp 2800 4630 14417
intro 14418
dne 14419
mp 2798 14414 14420
intro 14421
mp 350 4630 4630
intro 14423
intro 14424
mp 2800 4630 14425
intro 14426
dne 14427
mp 350 14422 14428
intro 14429
mp 2801 14430 4630
mp 13670 4630 14431
intro 14432
gen 14433
mp 2803 4630 14434
intro 14435
dne 14436
mp 13636 4630 14437
intro 14438
gen 14439
mp 2806 4630 14440
intro 14441
dne 14442
intro 14443
gen 14444
gen 14445
gen 14446
mp 2841 13609 14447
intro 14448
= 51 343
imp 14450 89
all 14451
imp 14452 89
imp 14453 89
imp 342 14454
imp 14455 89
= 51 363
imp 14457 89
all 14458
imp 14459 89
imp 14460 89
imp 361 14461
imp 14462 89
* 5 127
s 14464
+ 14465 1
= 14466 376
imp 14467 89
all 14468
imp 14469 89
+ 381 14464
= 51 14471
imp 14472 89
all 14473
imp 14474 89
imp 14475 89
imp 14470 14476
imp 14477 89
imp 14463 14478
imp 1223 14479
all 14480
all 14481
imp 14456 89
imp 14482 14483
imp 14484 89
imp 14485 89
imp 14456 14486
imp 14487 89
imp 14488 89
all 14489
imp 14490 89
spec 2774 51 4630
* 51 51
s 14493
= 338 14494
imp 14495 89
all 14496
imp 14497 89
* 1 14494
+ 14499 51
= 51 14500
imp 14501 89
all 14502
imp 14503 89
imp 14504 89
imp 14498 14505
imp 14506 89
* 168 51
s 14508
= 7 14509
imp 14510 89
all 14511
imp 14512 89
* 1 14509
+ 14514 5
= 51 14515
imp 14516 89
all 14517
imp 14518 89
imp 14519 89
imp 14513 14520
imp 14521 89
* 5 112
s 14523
+ 14524 1
* 374 51
s 14526
= 14525 14527
imp 14528 89
all 14529
imp 14530 89
* 1 14527
+ 14532 14523
= 51 14533
imp 14534 89
all 14535
imp 14536 89
imp 14537 89
imp 14531 14538
imp 14539 89
imp 14522 14540
imp 1223 14541
all 14542
all 14543
imp 14507 89
imp 14544 14545
imp 14546 89
imp 14547 89
imp 14507 14548
imp 14549 89
spec 14489 51 4630
+ 337 0
= 14552 14494
spec 14496 0 4630
= 14552 1
+ 51 51
= 1 14494
= 14494 1
= 1 14556
= 14556 1
+ 51 0
s 14561
= 14562 193
add0 51
law 14564
refl 14562
law 14566
subst 14563 14561 51 14565 14567
addS 51 0
law 14569
subst 14560 14562 337 14568 14570
refl 14556
law 14572
subst 14559 14556 337 14571 14573
= 14494 193
spec 56 51 4630
refl 14494
law 14577
subst 14575 14493 51 14576 14578
subst 14558 337 14556 14574 14579
subst 14557 14494 14556 14580 14578
+ 14556 0
add0 14556
law 14583
+ 1 0
= 14552 14585
refl 14552
law 14587
subst 14586 337 14556 14574 14588
subst 14555 14582 14556 14584 14589
subst 14555 14556 14494 14581 14590
mp 14553 14554 14591
intro 14592
mp 14498 4630 14593
* 0 14494
+ 14595 51
= 51 14596
spec 14502 0 4630
= 1 14596
= 14596 1
+ 0 51
spec 3 51 4630
+ 1 51
= 14596 14603
= 14595 1
* 0 14556
spec 49 14556 4630
= 14595 48
refl 14595
law 14609
subst 14608 14494 14556 14580 14610
subst 14605 14606 0 14607 14611
refl 14596
law 14613
subst 14604 14595 0 14612 14614
subst 14600 14601 51 14602 14615
subst 14599 14596 51 14616 14614
mp 14597 14598 14617
intro 14618
mp 14504 14594 14619
intro 14620
mp 14507 4630 14621
= 169 17
imp 14623 89
all 14624
imp 14625 89
spec 181 5 4630
= 2 17
imp 14628 89
all 14629
imp 14630 89
= 273 0
imp 14632 89
all 14633
imp 14634 89
imp 97 13912
imp 14635 14636
imp 108 8045
imp 12414 14638
all 14639
spec 125 6 4630
spec 14640 0 14641
spec 14637 5 14642
mp 1223 14643 4630
spec 97 5 4630
mp 14631 14644 14645
mp 14626 14627 14646
intro 14647
dne 14648
intro 14649
intro 14650
gen 14651
gen 14652
mp 14544 4630 14653
mp 14507 14654 14621
intro 14655
mp 14547 14622 14656
intro 14657
mp 14550 14551 14658
intro 14659
mp 14491 14492 14660
intro 14661
gen 14662
mp 2777 14449 14663
intro 14664
= 7998 17
imp 14666 89
all 14667
imp 14668 89
imp 14669 191
= 25 256
imp 14671 89
all 14672
imp 14673 89
= 1790 472
= 395 2627
imp 14676 89
all 14677
imp 14678 89
+ 2632 263
= 17 14680
imp 14681 89
all 14682
imp 14683 89
imp 14684 89
imp 14679 14685
imp 14686 89
imp 14687 89
imp 2624 14688
imp 14689 89
imp 14690 89
imp 350 14691
imp 14692 89
imp 14693 89
all 14694
imp 14695 89
imp 14696 89
all 14697
imp 14698 89
imp 14699 2439
imp 14700 89
imp 14701 89
imp 14675 14702
imp 14703 89
imp 14704 89
all 14705
imp 14706 89
imp 14707 89
all 14708
imp 14709 89
imp 14710 89
all 14711
imp 14712 89
imp 14713 89
all 14714
imp 14715 89
imp 14674 14716
imp 14717 89
imp 14670 14718
imp 14719 89
imp 14720 89
all 14721
imp 14722 89
all 14723
imp 2745 14724
all 14725
imp 1242 191
= 25 0
imp 14728 89
all 14729
imp 14730 89
= 1790 0
= 395 238
imp 14733 89
all 14734
imp 14735 89
+ 243 263
= 17 14737
imp 14738 89
all 14739
imp 14740 89
imp 14741 89
imp 14736 14742
imp 14743 89
imp 14744 89
imp 1226 14745
imp 14746 89
imp 14747 89
imp 350 14748
imp 14749 89
imp 14750 89
all 14751
imp 14752 89
imp 14753 89
all 14754
imp 14755 89
imp 14756 2439
imp 14757 89
imp 14758 89
imp 14732 14759
imp 14760 89
imp 14761 89
all 14762
imp 14763 89
imp 14764 89
all 14765
imp 14766 89
imp 14767 89
all 14768
imp 14769 89
imp 14770 89
all 14771
imp 14772 89
imp 14731 14773
imp 14774 89
imp 14727 14775
imp 14776 89
imp 14777 89
all 14778
imp 14779 89
all 14780
ind 2745
imp 1246 1116
imp 216 89
all 14784
imp 14785 89
= 1118 0
imp 14756 1195
imp 14788 89
imp 14789 89
imp 14787 14790
imp 14791 89
imp 14792 89
all 14793
imp 14794 89
imp 14795 89
all 14796
imp 14797 89
imp 14798 89
all 14799
imp 14800 89
imp 14801 89
all 14802
imp 14803 89
imp 14786 14804
imp 14805 89
imp 14783 14806
imp 14807 89
spec 14778 0 4630
imp 1246 14808
spec 1218 0 4630
spec 14810 1 14811
= 0 1
imp 14813 89
imp 14814 1246
imp 97 14815
spec 210 0 4630
spec 14816 1 14817
spec 97 1 4630
mp 97 14818 14819
subst 191 0 1 4630 11987
mp 191 4630 14821
intro 14822
mp 14814 14820 14823
mp 1246 14812 14824
mp 14808 14809 14825
intro 14826
mp 14780 4630 14827
intro 14828
imp 1246 1970
imp 14756 2584
imp 14831 89
imp 14832 89
imp 14787 14833
imp 14834 89
imp 14835 89
all 14836
imp 14837 89
imp 14838 89
all 14839
imp 14840 89
imp 14841 89
all 14842
imp 14843 89
imp 14844 89
all 14845
imp 14846 89
imp 14786 14847
imp 14848 89
imp 14830 14849
imp 14850 89
spec 14778 51 4630
subst 8164 1 0 4630 8166
spec 2051 0 4630
subst 14851 0 1 14853 14854
mp 14851 14852 14855
intro 14856
mp 14780 4630 14857
intro 14858
mp 192 14829 14859
intro 14860
dne 14861
gen 14862
mp 14781 14782 14863
spec 198 1 4630
mp 192 14865 4630
= 2677 112
imp 14867 89
all 14868
imp 14869 89
imp 14870 191
= 113 433
imp 14872 89
all 14873
imp 14874 89
= 2475 1159
imp 2711 2552
imp 14877 89
imp 14878 89
imp 14876 14879
imp 14880 89
imp 14881 89
all 14882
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
imp 14875 14893
imp 14894 89
imp 14871 14895
imp 14896 89
imp 14897 89
all 14898
imp 14899 89
= 395 17
imp 14901 89
all 14902
imp 14903 89
imp 14904 191
= 25 263
imp 14906 89
all 14907
imp 14908 89
= 1790 274
imp 577 2439
imp 14911 89
imp 14912 89
imp 14910 14913
imp 14914 89
imp 14915 89
all 14916
imp 14917 89
imp 14918 89
all 14919
imp 14920 89
imp 14921 89
all 14922
imp 14923 89
imp 14924 89
all 14925
imp 14926 89
imp 14909 14927
imp 14928 89
imp 14905 14929
imp 14930 89
imp 14931 89
all 14932
imp 14933 89
spec 14934 1 4630
= 2348 127
imp 14936 89
all 14937
imp 14938 89
imp 14939 191
= 128 394
imp 14941 89
all 14942
imp 14943 89
= 2206 275
imp 2389 12214
imp 14946 89
imp 14947 89
imp 14945 14948
imp 14949 89
imp 14950 89
all 14951
imp 14952 89
imp 14953 89
all 14954
imp 14955 89
imp 14956 89
all 14957
imp 14958 89
imp 14959 89
all 14960
imp 14961 89
imp 14944 14962
imp 14963 89
imp 14940 14964
imp 14965 89
imp 14966 89
all 14967
imp 14968 89
= 395 256
imp 14970 89
all 14971
imp 14972 89
imp 14973 191
= 273 263
imp 14975 89
all 14976
imp 14977 89
= 2616 274
imp 577 2655
imp 14980 89
imp 14981 89
imp 14979 14982
imp 14983 89
imp 14984 89
all 14985
imp 14986 89
imp 14987 89
all 14988
imp 14989 89
imp 14990 89
all 14991
imp 14992 89
imp 14993 89
all 14994
imp 14995 89
imp 14978 14996
imp 14997 89
imp 14974 14998
imp 14999 89
imp 15000 89
all 15001
= 12177 17
imp 15003 89
all 15004
imp 15005 89
imp 15006 191
= 1790 291
imp 12211 2439
imp 15009 89
imp 15010 89
imp 15008 15011
imp 15012 89
imp 15013 89
all 15014
imp 15015 89
imp 15016 89
all 15017
imp 15018 89
imp 15019 89
all 15020
imp 15021 89
imp 15022 89
all 15023
imp 15024 89
imp 12015 15025
imp 15026 89
imp 15007 15027
imp 15028 89
imp 15029 89
all 15030
imp 15031 89
spec 15032 6 4630
+ 5364 1
= 15034 263
imp 15035 89
all 15036
imp 15037 89
imp 15038 191
= 12001 472
imp 15040 89
all 15041
imp 15042 89
+ 274 112
= 15044 1799
= 169 436
imp 15046 89
all 15047
imp 15048 89
imp 15049 390
all 15050
all 15051
s 1900
* 15053 5
s 15054
= 395 15055
imp 15056 89
all 15057
imp 15058 89
* 1 15055
+ 15060 263
= 17 15061
imp 15062 89
all 15063
imp 15064 89
imp 15065 89
imp 15059 15066
imp 15067 89
imp 15068 89
imp 15052 15069
imp 15070 89
imp 15071 89
imp 350 15072
imp 15073 89
imp 15074 89
all 15075
imp 15076 89
imp 15077 89
all 15078
imp 15079 89
imp 549 3501
imp 15081 89
imp 15082 89
imp 350 15083
imp 15084 89
imp 15085 89
all 15086
imp 15087 89
imp 15088 89
all 15089
imp 15090 89
imp 15091 2322
imp 15092 89
imp 15093 89
imp 15080 15094
imp 15095 89
imp 15096 89
imp 15045 15097
imp 15098 89
imp 15099 89
all 15100
imp 15101 89
imp 15102 89
all 15103
imp 15104 89
imp 15105 89
all 15106
imp 15107 89
imp 15108 89
all 15109
imp 15110 89
imp 15043 15111
imp 15112 89
imp 15039 15113
imp 15114 89
imp 15115 89
all 15116
imp 15117 89
imp 14939 216
imp 2242 2396
imp 15120 89
imp 15121 89
imp 2389 15122
imp 15123 89
imp 15124 89
imp 14945 15125
imp 15126 89
imp 15127 89
all 15128
imp 15129 89
imp 15130 89
all 15131
imp 15132 89
imp 15133 89
all 15134
imp 15135 89
imp 15136 89
all 15137
imp 15138 89
imp 14944 15139
imp 15140 89
imp 15119 15141
imp 15142 89
spec 15116 8 4630
= 15034 5
imp 15145 89
all 15146
imp 15147 89
= 18 0
imp 15148 15149
= 8 472
imp 15151 89
all 15152
imp 15153 89
= 1118 1799
* 59 7258
= 15156 17
imp 15157 89
imp 499 15158
imp 15159 89
imp 15160 89
imp 1186 15161
imp 15162 89
imp 15163 89
imp 15080 15164
imp 15165 89
imp 15166 89
imp 15155 15167
imp 15168 89
imp 15169 89
all 15170
imp 15171 89
imp 15172 89
all 15173
imp 15174 89
imp 15175 89
all 15176
imp 15177 89
imp 15178 89
all 15179
imp 15180 89
imp 15154 15181
imp 15182 89
imp 15150 15183
imp 15184 89
= 1 127
refl 112
law 15187
subst 15186 112 168 4630 15188
= 395 112
imp 15190 89
all 15191
imp 15192 89
imp 15193 2200
= 2475 274
imp 577 2527
imp 15196 89
imp 15197 89
imp 15195 15198
imp 15199 89
imp 15200 89
all 15201
imp 15202 89
imp 15203 89
all 15204
imp 15205 89
imp 15206 89
all 15207
imp 15208 89
imp 15209 89
all 15210
imp 15211 89
imp 11998 15212
imp 15213 89
imp 15194 15214
imp 15215 89
imp 12181 534
imp 2242 619
imp 15218 89
imp 15219 89
imp 12211 15220
imp 15221 89
imp 15222 89
imp 12187 15223
imp 15224 89
imp 15225 89
all 15226
imp 15227 89
imp 15228 89
all 15229
imp 15230 89
imp 15231 89
all 15232
imp 15233 89
imp 15234 89
all 15235
imp 15236 89
imp 12186 15237
imp 15238 89
imp 15217 15239
imp 15240 89
= 12177 433
imp 15242 89
all 15243
imp 15244 89
imp 15245 191
= 434 471
imp 15247 89
all 15248
imp 15249 89
= 2282 291
imp 12211 2325
imp 15252 89
imp 15253 89
imp 15251 15254
imp 15255 89
imp 15256 89
all 15257
imp 15258 89
imp 15259 89
all 15260
imp 15261 89
imp 15262 89
all 15263
imp 15264 89
imp 15265 89
all 15266
imp 15267 89
imp 15250 15268
imp 15269 89
imp 15246 15270
imp 15271 89
= 15034 433
imp 15273 89
all 15274
imp 15275 89
imp 15276 14728
= 434 472
imp 15278 89
all 15279
imp 15280 89
= 2282 1799
* 59 11800
= 15283 17
imp 15284 89
imp 499 15285
imp 15286 89
imp 15287 89
imp 2318 15288
imp 15289 89
imp 15290 89
imp 15080 15291
imp 15292 89
imp 15293 89
imp 15282 15294
imp 15295 89
imp 15296 89
all 15297
imp 15298 89
imp 15299 89
all 15300
imp 15301 89
imp 15302 89
all 15303
imp 15304 89
imp 15305 89
all 15306
imp 15307 89
imp 15281 15308
imp 15309 89
imp 15277 15310
imp 15311 89
imp 15272 15312
imp 15241 15313
= 1853 263
imp 15315 89
all 15316
imp 15317 89
imp 15318 2200
= 12001 310
imp 15320 89
all 15321
imp 15322 89
= 15044 1120
imp 15091 2248
imp 15325 89
imp 15326 89
imp 1892 15327
imp 15328 89
imp 15329 89
imp 15324 15330
imp 15331 89
imp 15332 89
all 15333
imp 15334 89
imp 15335 89
all 15336
imp 15337 89
imp 15338 89
all 15339
imp 15340 89
imp 15341 89
all 15342
imp 15343 89
imp 15323 15344
imp 15345 89
imp 15319 15346
imp 15347 89
= 1853 394
imp 15349 89
all 15350
imp 15351 89
imp 15352 191
+ 275 112
= 15354 1120
= 434 2364
imp 15356 89
all 15357
imp 15358 89
+ 2369 127
= 17 15360
imp 15361 89
all 15362
imp 15363 89
imp 15364 89
imp 15359 15365
imp 15366 89
imp 15367 89
imp 2361 15368
imp 15369 89
imp 15370 89
imp 350 15371
imp 15372 89
imp 15373 89
all 15374
imp 15375 89
imp 15376 89
all 15377
imp 15378 89
imp 15379 2322
imp 15380 89
imp 15381 89
imp 1892 15382
imp 15383 89
imp 15384 89
imp 15355 15385
imp 15386 89
imp 15387 89
all 15388
imp 15389 89
imp 15390 89
all 15391
imp 15392 89
imp 15393 89
all 15394
imp 15395 89
imp 15396 89
all 15397
imp 15398 89
imp 2935 15399
imp 15400 89
imp 15353 15401
imp 15402 89
+ 6066 1
= 15404 394
imp 15405 89
all 15406
imp 15407 89
imp 15408 216
= 395 1159
imp 15410 89
all 15411
imp 15412 89
= 15354 2215
= 169 668
imp 15415 89
all 15416
imp 15417 89
imp 15418 390
all 15419
all 15420
s 848
* 15422 5
s 15423
= 395 15424
imp 15425 89
all 15426
imp 15427 89
* 1 15424
+ 15429 263
= 17 15430
imp 15431 89
all 15432
imp 15433 89
imp 15434 89
imp 15428 15435
imp 15436 89
imp 15437 89
imp 15421 15438
imp 15439 89
imp 15440 89
imp 350 15441
imp 15442 89
imp 15443 89
all 15444
imp 15445 89
imp 15446 89
all 15447
imp 15448 89
imp 15379 2396
imp 15450 89
imp 15451 89
imp 15449 15452
imp 15453 89
imp 15454 89
imp 15414 15455
imp 15456 89
imp 15457 89
all 15458
imp 15459 89
imp 15460 89
all 15461
imp 15462 89
imp 15463 89
all 15464
imp 15465 89
imp 15466 89
all 15467
imp 15468 89
imp 15413 15469
imp 15470 89
imp 15409 15471
imp 15472 89
imp 15403 15473
imp 15348 15474
all 15475
= 8168 112
imp 15477 89
all 15478
imp 15479 89
imp 15480 2200
= 113 274
imp 15482 89
all 15483
imp 15484 89
= 2475 333
imp 13047 2527
imp 15487 89
imp 15488 89
imp 15486 15489
imp 15490 89
imp 15491 89
all 15492
imp 15493 89
imp 15494 89
all 15495
imp 15496 89
imp 15497 89
all 15498
imp 15499 89
imp 15500 89
all 15501
imp 15502 89
imp 15485 15503
imp 15504 89
imp 15481 15505
imp 15506 89
= 8168 256
imp 15508 89
all 15509
imp 15510 89
imp 15511 191
= 273 274
imp 15513 89
all 15514
imp 15515 89
= 2616 333
imp 13047 2655
imp 15518 89
imp 15519 89
imp 15517 15520
imp 15521 89
imp 15522 89
all 15523
imp 15524 89
imp 15525 89
all 15526
imp 15527 89
imp 15528 89
all 15529
imp 15530 89
imp 15531 89
all 15532
imp 15533 89
imp 15516 15534
imp 15535 89
imp 15512 15536
imp 15537 89
+ 7313 1
= 15539 256
imp 15540 89
all 15541
imp 15542 89
imp 15543 216
= 273 275
imp 15545 89
all 15546
imp 15547 89
= 2616 550
= 169 2883
imp 15550 89
all 15551
imp 15552 89
imp 15553 390
all 15554
all 15555
s 436
* 15557 5
s 15558
= 395 15559
imp 15560 89
all 15561
imp 15562 89
* 1 15559
+ 15564 263
= 17 15565
imp 15566 89
all 15567
imp 15568 89
imp 15569 89
imp 15563 15570
imp 15571 89
imp 15572 89
imp 15556 15573
imp 15574 89
imp 15575 89
imp 350 15576
imp 15577 89
imp 15578 89
all 15579
imp 15580 89
imp 15581 89
all 15582
imp 15583 89
imp 15584 2714
imp 15585 89
imp 15586 89
imp 15549 15587
imp 15588 89
imp 15589 89
all 15590
imp 15591 89
imp 15592 89
all 15593
imp 15594 89
imp 15595 89
all 15596
imp 15597 89
imp 15598 89
all 15599
imp 15600 89
imp 15548 15601
imp 15602 89
imp 15544 15603
imp 15604 89
imp 15538 15605
imp 15507 15606
all 15607
all 15608
spec 2740 127 4630
spec 15609 17 15610
spec 15476 5 15611
spec 15314 1 15612
mp 15216 15613 4630
mp 15000 15614 4630
subst 15185 168 112 15189 15615
mp 15143 15144 15616
intro 15617
mp 15118 4630 15618
intro 15619
gen 15620
mp 15002 15033 15621
intro 15622
dne 15623
mp 14969 4630 15624
intro 15625
gen 15626
mp 12442 14935 15627
intro 15628
dne 15629
mp 14900 4630 15630
intro 15631
gen 15632
mp 196 14866 15633
intro 15634
dne 15635
mp 14723 4630 15636
intro 15637
= 13868 5
imp 15639 89
all 15640
imp 15641 89
imp 15642 1970
= 8 168
imp 15644 89
all 15645
imp 15646 89
= 1118 394
imp 7332 390
all 15649
all 15650
= 395 7315
imp 15652 89
all 15653
imp 15654 89
+ 7320 263
= 17 15656
imp 15657 89
all 15658
imp 15659 89
imp 15660 89
imp 15655 15661
imp 15662 89
imp 15663 89
imp 15651 15664
imp 15665 89
imp 15666 89
imp 350 15667
imp 15668 89
imp 15669 89
all 15670
imp 15671 89
imp 15672 89
all 15673
imp 15674 89
imp 15675 2584
imp 15676 89
imp 15677 89
imp 15648 15678
imp 15679 89
imp 15680 89
all 15681
imp 15682 89
imp 15683 89
all 15684
imp 15685 89
imp 15686 89
all 15687
imp 15688 89
imp 15689 89
all 15690
imp 15691 89
imp 15647 15692
imp 15693 89
imp 15643 15694
imp 15695 89
spec 14721 51 4630
= 7998 5
imp 15698 89
all 15699
imp 15700 89
imp 15701 1970
= 8 256
imp 15703 89
all 15704
imp 15705 89
= 1118 472
imp 14699 2584
imp 15708 89
imp 15709 89
imp 15707 15710
imp 15711 89
imp 15712 89
all 15713
imp 15714 89
imp 15715 89
all 15716
imp 15717 89
imp 15718 89
all 15719
imp 15720 89
imp 15721 89
all 15722
imp 15723 89
imp 15706 15724
imp 15725 89
imp 15702 15726
imp 15727 89
spec 2051 6 4630
subst 15728 0 1 14853 15729
mp 15696 15697 15730
intro 15731
mp 14723 4630 15732
intro 15733
mp 192 15638 15734
intro 15735
dne 15736
gen 15737
intro 15738
gen 15739
mp 14726 14864 15740
mp 2746 14665 15741
intro 15742
imp 2469 89
= 112 17
imp 15745 89
= 17 112
imp 15747 89
= 112 1
imp 15749 89
imp 15750 8045
imp 1610 15751
spec 210 17 4630
spec 15752 112 15753
= 395 5
imp 15755 89
all 15756
imp 15757 89
imp 15758 89
imp 12016 89
all 15760
imp 15761 89
imp 15759 15762
spec 2055 112 4630
spec 15763 17 15764
mp 15744 15765 4630
mp 2474 15754 15766
= 1 112
refl 17
law 15769
subst 15768 17 112 4630 15770
mp 15745 4630 15771
intro 15772
mp 15748 15767 15773
imp 2352 15149
imp 2318 15161
imp 15776 89
imp 15777 89
imp 2389 15778
imp 15779 89
imp 15780 89
imp 2354 15781
imp 15782 89
imp 15783 89
all 15784
imp 15785 89
imp 15786 89
all 15787
imp 15788 89
imp 15789 89
all 15790
imp 15791 89
imp 15792 89
all 15793
imp 15794 89
imp 1542 15795
imp 15796 89
imp 15775 15797
imp 15798 89
imp 2276 2200
imp 2318 2248
imp 15801 89
imp 15802 89
imp 577 15803
imp 15804 89
imp 15805 89
imp 2283 15806
imp 15807 89
imp 15808 89
all 15809
imp 15810 89
imp 15811 89
all 15812
imp 15813 89
imp 15814 89
all 15815
imp 15816 89
imp 15817 89
all 15818
imp 15819 89
imp 2281 15820
imp 15821 89
imp 15800 15822
imp 15823 89
imp 2199 534
imp 577 15220
imp 15826 89
imp 15827 89
imp 2207 15828
imp 15829 89
imp 15830 89
all 15831
imp 15832 89
imp 15833 89
all 15834
imp 15835 89
imp 15836 89
all 15837
imp 15838 89
imp 15839 89
all 15840
imp 15841 89
imp 2205 15842
imp 15843 89
imp 15825 15844
imp 15845 89
+ 433 5
= 15847 263
= 12177 263
imp 15849 89
all 15850
imp 15851 89
imp 15852 331
= 12001 471
imp 15854 89
all 15855
imp 15856 89
= 15044 291
imp 15091 505
imp 15859 89
imp 15860 89
imp 12211 15861
imp 15862 89
imp 15863 89
imp 15858 15864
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
imp 15875 89
all 15876
imp 15877 89
imp 15857 15878
imp 15879 89
imp 15853 15880
imp 15881 89
= 12177 394
imp 15883 89
all 15884
imp 15885 89
imp 15886 191
= 15354 291
imp 12211 15382
imp 15889 89
imp 15890 89
imp 15888 15891
imp 15892 89
imp 15893 89
all 15894
imp 15895 89
imp 15896 89
all 15897
imp 15898 89
imp 15899 89
all 15900
imp 15901 89
imp 15902 89
all 15903
imp 15904 89
imp 11868 15905
imp 15906 89
imp 15887 15907
imp 15908 89
= 15034 394
imp 15910 89
all 15911
imp 15912 89
= 113 0
imp 15913 15914
= 395 472
imp 15916 89
all 15917
imp 15918 89
= 15354 1799
* 59 311
= 15921 17
imp 15922 89
imp 499 15923
imp 15924 89
imp 15925 89
imp 15379 15926
imp 15927 89
imp 15928 89
imp 15080 15929
imp 15930 89
imp 15931 89
imp 15920 15932
imp 15933 89
imp 15934 89
all 15935
imp 15936 89
imp 15937 89
all 15938
imp 15939 89
imp 15940 89
all 15941
imp 15942 89
imp 15943 89
all 15944
imp 15945 89
imp 15919 15946
imp 15947 89
imp 15915 15948
imp 15949 89
imp 15909 15950
imp 15882 15951
imp 15848 15952
+ 394 17
= 15954 471
imp 1857 2200
imp 1927 2248
imp 15957 89
imp 15958 89
imp 1892 15959
imp 15960 89
imp 15961 89
imp 1865 15962
imp 15963 89
imp 15964 89
all 15965
imp 15966 89
imp 15967 89
all 15968
imp 15969 89
imp 15970 89
all 15971
imp 15972 89
imp 15973 89
all 15974
imp 15975 89
imp 1863 15976
imp 15977 89
imp 15956 15978
imp 15979 89
= 1853 472
imp 15981 89
all 15982
imp 15983 89
imp 15984 191
+ 1799 112
= 15986 1120
= 434 15055
imp 15988 89
all 15989
imp 15990 89
+ 15060 127
= 17 15992
imp 15993 89
all 15994
imp 15995 89
imp 15996 89
imp 15991 15997
imp 15998 89
imp 15999 89
imp 15052 16000
imp 16001 89
imp 16002 89
imp 350 16003
imp 16004 89
imp 16005 89
all 16006
imp 16007 89
imp 16008 89
all 16009
imp 16010 89
imp 16011 2322
imp 16012 89
imp 16013 89
imp 1892 16014
imp 16015 89
imp 16016 89
imp 15987 16017
imp 16018 89
imp 16019 89
all 16020
imp 16021 89
imp 16022 89
all 16023
imp 16024 89
imp 16025 89
all 16026
imp 16027 89
imp 16028 89
all 16029
imp 16030 89
imp 13233 16031
imp 16032 89
imp 15985 16033
imp 16034 89
= 15404 472
imp 16036 89
all 16037
imp 16038 89
imp 16039 216
= 12177 1159
imp 16041 89
all 16042
imp 16043 89
= 15986 2215
imp 16011 2396
imp 16046 89
imp 16047 89
imp 15449 16048
imp 16049 89
imp 16050 89
imp 16045 16051
imp 16052 89
imp 16053 89
all 16054
imp 16055 89
imp 16056 89
all 16057
imp 16058 89
imp 16059 89
all 16060
imp 16061 89
imp 16062 89
all 16063
imp 16064 89
imp 16044 16065
imp 16066 89
imp 16040 16067
imp 16068 89
imp 16035 16069
imp 15980 16070
imp 15955 16071
all 16072
+ 472 17
= 16074 310
= 8168 310
imp 16076 89
all 16077
imp 16078 89
imp 16079 2200
= 2937 274
imp 16081 89
all 16082
imp 16083 89
= 2942 333
imp 2954 2248
imp 16086 89
imp 16087 89
imp 13047 16088
imp 16089 89
imp 16090 89
imp 16085 16091
imp 16092 89
imp 16093 89
all 16094
imp 16095 89
imp 16096 89
all 16097
imp 16098 89
imp 16099 89
all 16100
imp 16101 89
imp 16102 89
all 16103
imp 16104 89
imp 16084 16105
imp 16106 89
imp 16080 16107
imp 16108 89
= 8168 1159
imp 16110 89
all 16111
imp 16112 89
imp 16113 191
+ 2215 112
= 16115 333
= 434 15424
imp 16117 89
all 16118
imp 16119 89
+ 15429 127
= 17 16121
imp 16122 89
all 16123
imp 16124 89
imp 16125 89
imp 16120 16126
imp 16127 89
imp 16128 89
imp 15421 16129
imp 16130 89
imp 16131 89
imp 350 16132
imp 16133 89
imp 16134 89
all 16135
imp 16136 89
imp 16137 89
all 16138
imp 16139 89
imp 16140 2322
imp 16141 89
imp 16142 89
imp 13047 16143
imp 16144 89
imp 16145 89
imp 16116 16146
imp 16147 89
imp 16148 89
all 16149
imp 16150 89
imp 16151 89
all 16152
imp 16153 89
imp 16154 89
all 16155
imp 16156 89
imp 16157 89
all 16158
imp 16159 89
imp 13142 16160
imp 16161 89
imp 16114 16162
imp 16163 89
= 15539 1159
imp 16165 89
all 16166
imp 16167 89
imp 16168 216
= 1853 275
imp 16170 89
all 16171
imp 16172 89
= 16115 550
imp 16140 2396
imp 16175 89
imp 16176 89
imp 15584 16177
imp 16178 89
imp 16179 89
imp 16174 16180
imp 16181 89
imp 16182 89
all 16183
imp 16184 89
imp 16185 89
all 16186
imp 16187 89
imp 16188 89
all 16189
imp 16190 89
imp 16191 89
all 16192
imp 16193 89
imp 16173 16194
imp 16195 89
imp 16169 16196
imp 16197 89
imp 16164 16198
imp 16109 16199
imp 16075 16200
all 16201
all 16202
= 2194 274
= 8744 127
imp 16205 89
all 16206
imp 16207 89
imp 16208 2200
= 128 291
imp 16210 89
all 16211
imp 16212 89
= 2206 837
imp 11840 2251
imp 16215 89
imp 16216 89
imp 16214 16217
imp 16218 89
imp 16219 89
all 16220
imp 16221 89
imp 16222 89
all 16223
imp 16224 89
imp 16225 89
all 16226
imp 16227 89
imp 16228 89
all 16229
imp 16230 89
imp 16213 16231
imp 16232 89
imp 16209 16233
imp 16234 89
= 8744 433
imp 16236 89
all 16237
imp 16238 89
imp 16239 191
= 434 291
imp 16241 89
all 16242
imp 16243 89
= 2282 837
imp 11840 2325
imp 16246 89
imp 16247 89
imp 16245 16248
imp 16249 89
imp 16250 89
all 16251
imp 16252 89
imp 16253 89
all 16254
imp 16255 89
imp 16256 89
all 16257
imp 16258 89
imp 16259 89
all 16260
imp 16261 89
imp 16244 16262
imp 16263 89
imp 16240 16264
imp 16265 89
+ 2625 1
= 16267 433
imp 16268 89
all 16269
imp 16270 89
imp 16271 216
= 434 1799
imp 16273 89
all 16274
imp 16275 89
= 2282 1900
= 169 920
imp 16278 89
all 16279
imp 16280 89
imp 16281 390
all 16282
all 16283
s 668
* 16285 5
s 16286
= 395 16287
imp 16288 89
all 16289
imp 16290 89
* 1 16287
+ 16292 263
= 17 16293
imp 16294 89
all 16295
imp 16296 89
imp 16297 89
imp 16291 16298
imp 16299 89
imp 16300 89
imp 16284 16301
imp 16302 89
imp 16303 89
imp 350 16304
imp 16305 89
imp 16306 89
all 16307
imp 16308 89
imp 16309 89
all 16310
imp 16311 89
imp 16312 2399
imp 16313 89
imp 16314 89
imp 16277 16315
imp 16316 89
imp 16317 89
all 16318
imp 16319 89
imp 16320 89
all 16321
imp 16322 89
imp 16323 89
all 16324
imp 16325 89
imp 16326 89
all 16327
imp 16328 89
imp 16276 16329
imp 16330 89
imp 16272 16331
imp 16332 89
imp 16266 16333
imp 16235 16334
imp 16204 16335
all 16336
all 16337
all 16338
spec 2427 127 4630
spec 16339 112 16340
spec 16203 1 16341
spec 16073 17 16342
spec 15953 5 16343
mp 2612 16344 4630
mp 15846 16345 4630
mp 15824 16346 4630
mp 15799 4630 16347
intro 16348
gen 16349
mp 2614 15774 16350
intro 16351
dne 16352
mp 2735 4630 16353
intro 16354
imp 2352 191
imp 2389 2325
imp 16357 89
imp 16358 89
imp 2354 16359
imp 16360 89
imp 16361 89
all 16362
imp 16363 89
imp 16364 89
all 16365
imp 16366 89
imp 16367 89
all 16368
imp 16369 89
imp 16370 89
all 16371
imp 16372 89
imp 1542 16373
imp 16374 89
imp 16356 16375
imp 16376 89
= 1 18
= 13 51
= 273 112
imp 16380 89
all 16381
imp 16382 89
imp 16383 1970
= 113 112
imp 16385 89
all 16386
imp 16387 89
= 2475 471
imp 2524 2027
imp 16390 89
imp 16391 89
imp 1826 16392
imp 16393 89
imp 16394 89
imp 16389 16395
imp 16396 89
imp 16397 89
all 16398
imp 16399 89
imp 16400 89
all 16401
imp 16402 89
imp 16403 89
all 16404
imp 16405 89
imp 16406 89
all 16407
imp 16408 89
imp 16388 16409
imp 16410 89
imp 16384 16411
imp 16412 89
imp 16383 2200
imp 1826 2527
imp 16415 89
imp 16416 89
imp 16389 16417
imp 16418 89
imp 16419 89
all 16420
imp 16421 89
imp 16422 89
all 16423
imp 16424 89
imp 16425 89
all 16426
imp 16427 89
imp 16428 89
all 16429
imp 16430 89
imp 16388 16431
imp 16432 89
imp 16414 16433
imp 16434 89
= 434 127
imp 16436 89
all 16437
imp 16438 89
imp 16439 534
= 128 127
imp 16441 89
all 16442
imp 16443 89
= 2206 310
imp 2500 15220
imp 16446 89
imp 16447 89
imp 16445 16448
imp 16449 89
imp 16450 89
all 16451
imp 16452 89
imp 16453 89
all 16454
imp 16455 89
imp 16456 89
all 16457
imp 16458 89
imp 16459 89
all 16460
imp 16461 89
imp 16444 16462
imp 16463 89
imp 16440 16464
imp 16465 89
imp 16439 191
imp 2500 12214
imp 16468 89
imp 16469 89
imp 16445 16470
imp 16471 89
imp 16472 89
all 16473
imp 16474 89
imp 16475 89
all 16476
imp 16477 89
imp 16478 89
all 16479
imp 16480 89
imp 16481 89
all 16482
imp 16483 89
imp 16444 16484
imp 16485 89
imp 16467 16486
imp 16487 89
imp 16488 14124
imp 16466 16489
= 395 263
imp 16491 89
all 16492
imp 16493 89
imp 16494 2200
= 12001 263
imp 16496 89
all 16497
imp 16498 89
= 15044 274
imp 577 15327
imp 16501 89
imp 16502 89
imp 16500 16503
imp 16504 89
imp 16505 89
all 16506
imp 16507 89
imp 16508 89
all 16509
imp 16510 89
imp 16511 89
all 16512
imp 16513 89
imp 16514 89
all 16515
imp 16516 89
imp 16499 16517
imp 16518 89
imp 16495 16519
imp 16520 89
imp 16494 191
imp 577 15094
imp 16523 89
imp 16524 89
imp 16500 16525
imp 16526 89
imp 16527 89
all 16528
imp 16529 89
imp 16530 89
all 16531
imp 16532 89
imp 16533 89
all 16534
imp 16535 89
imp 16536 89
all 16537
imp 16538 89
imp 16499 16539
imp 16540 89
imp 16522 16541
imp 16542 89
imp 16543 104
imp 16521 16544
all 16545
= 12177 112
imp 16547 89
all 16548
imp 16549 89
imp 16550 2200
= 113 471
imp 16552 89
all 16553
imp 16554 89
= 2475 291
imp 12211 2527
imp 16557 89
imp 16558 89
imp 16556 16559
imp 16560 89
imp 16561 89
all 16562
imp 16563 89
imp 16564 89
all 16565
imp 16566 89
imp 16567 89
all 16568
imp 16569 89
imp 16570 89
all 16571
imp 16572 89
imp 16555 16573
imp 16574 89
imp 16551 16575
imp 16576 89
imp 16550 191
imp 12211 2552
imp 16579 89
imp 16580 89
imp 16556 16581
imp 16582 89
imp 16583 89
all 16584
imp 16585 89
imp 16586 89
all 16587
imp 16588 89
imp 16589 89
all 16590
imp 16591 89
imp 16592 89
all 16593
imp 16594 89
imp 16555 16595
imp 16596 89
imp 16578 16597
imp 16598 89
imp 16599 104
imp 16577 16600
all 16601
all 16602
spec 2578 17 4630
spec 16603 17 16604
spec 16546 5 16605
spec 16490 51 16606
= 7 127
imp 16608 89
all 16609
imp 16610 89
imp 16611 534
= 2206 127
imp 1997 15220
imp 16614 89
imp 16615 89
imp 16613 16616
imp 16617 89
imp 16618 89
all 16619
imp 16620 89
imp 16621 89
all 16622
imp 16623 89
imp 16624 89
all 16625
imp 16626 89
imp 16627 89
all 16628
imp 16629 89
imp 1610 16630
imp 16631 89
imp 16612 16632
imp 16633 89
subst 16634 112 17 4630 4630
mp 16435 16607 16635
spec 2605 17 4630
mp 16413 16636 16637
subst 14162 5 51 16638 14164
= 231 51
imp 2346 191
imp 2276 16641
imp 15029 191
imp 15006 16643
all 16644
spec 2464 112 4630
spec 16645 168 16646
spec 16642 1 16647
= 7 433
imp 16649 89
all 16650
imp 16651 89
subst 15186 112 17 4630 15188
spec 92 168 4630
subst 16652 17 112 16653 16654
mp 2610 16648 16655
mp 2676 16656 4630
subst 8164 1 0 16657 8166
subst 16640 0 1 16658 14565
subst 16379 51 5 16639 16659
refl 8
law 16661
subst 16378 8 51 16660 16662
imp 16652 1970
= 2282 127
imp 2318 2027
imp 16666 89
imp 16667 89
imp 1997 16668
imp 16669 89
imp 16670 89
imp 16665 16671
imp 16672 89
imp 16673 89
all 16674
imp 16675 89
imp 16676 89
all 16677
imp 16678 89
imp 16679 89
all 16680
imp 16681 89
imp 16682 89
all 16683
imp 16684 89
imp 8045 16685
imp 16686 89
imp 16664 16687
imp 16688 89
= 256 193
refl 168
law 16691
subst 16690 17 112 16653 16692
spec 2605 168 4630
subst 16689 168 256 16693 16694
subst 16377 51 8 16663 16695
mp 2735 4630 16696
intro 16697
mp 15746 16355 16698
intro 16699
dne 16700
mp 2735 4630 16701
intro 16702
= 13 0
imp 2199 191
imp 577 12214
imp 16706 89
imp 16707 89
imp 2207 16708
imp 16709 89
imp 16710 89
all 16711
imp 16712 89
imp 16713 89
all 16714
imp 16715 89
imp 16716 89
all 16717
imp 16718 89
imp 16719 89
all 16720
imp 16721 89
imp 2205 16722
imp 16723 89
imp 16705 16724
imp 16725 89
imp 16726 191
imp 2199 16727
spec 16645 17 16646
spec 16728 5 16729
mp 2469 16730 4630
mp 2548 16731 4630
subst 14162 5 0 16732 14164
= 2 0
= 113 256
imp 16735 89
all 16736
imp 16737 89
imp 1610 15758
imp 2199 16739
= 12177 5
imp 16741 89
all 16742
imp 16743 89
imp 108 16744
imp 15006 16745
all 16746
spec 125 256 4630
spec 16747 17 16748
spec 16740 168 16749
mp 2469 16750 4630
spec 102 17 4630
mp 16738 16751 16752
mp 2610 16648 16753
mp 2676 16754 4630
subst 8164 1 0 16755 8166
add0 0
law 16757
subst 16734 0 1 16756 16758
subst 16704 0 5 16733 16759
subst 16378 8 0 16760 16662
= 2348 5
imp 16762 89
all 16763
imp 16764 89
imp 16765 1116
= 8 394
imp 16767 89
all 16768
imp 16769 89
= 1118 275
imp 2389 1195
imp 16772 89
imp 16773 89
imp 16771 16774
imp 16775 89
imp 16776 89
all 16777
imp 16778 89
imp 16779 89
all 16780
imp 16781 89
imp 16782 89
all 16783
imp 16784 89
imp 16785 89
all 16786
imp 16787 89
imp 16770 16788
imp 16789 89
imp 16766 16790
imp 16791 89
imp 16765 16792
spec 1218 256 4630
spec 16793 168 16794
= 2348 6
imp 16796 89
all 16797
imp 16798 89
imp 15758 16799
spec 175 256 4630
spec 16800 17 16801
mp 2469 16802 4630
mp 2681 16795 16803
subst 16377 0 8 16761 16804
mp 2735 4630 16805
intro 16806
mp 15744 16703 16807
intro 16808
dne 16809
intro 16810
intro 16811
gen 16812
gen 16813
gen 16814
gen 16815
mp 2741 15743 16816
intro 16817
spec 1788 1 4630
imp 14626 1970
= 25 17
imp 16821 89
all 16822
imp 16823 89
= 1790 263
imp 1850 2027
imp 16826 89
imp 16827 89
imp 1151 16828
imp 16829 89
imp 16830 89
imp 16825 16831
imp 16832 89
imp 16833 89
all 16834
imp 16835 89
imp 16836 89
all 16837
imp 16838 89
imp 16839 89
all 16840
imp 16841 89
imp 16842 89
all 16843
imp 16844 89
imp 16824 16845
imp 16846 89
imp 16820 16847
imp 16848 89
* 52 51
= 16850 1
+ 5 0
= 16852 5
+ 17 0
= 16854 17
= 2022 5
imp 16856 16413
imp 2080 16857
imp 2176 16858
imp 2176 16859
imp 16855 16860
+ 112 0
= 16862 112
imp 5628 89
imp 470 16864
imp 16865 89
imp 16866 89
imp 350 16867
imp 16868 89
imp 16869 89
all 16870
imp 16871 89
imp 16872 89
all 16873
imp 16874 89
= 434 474
imp 16876 89
all 16877
imp 16878 89
+ 479 127
= 17 16880
imp 16881 89
all 16882
imp 16883 89
imp 16884 89
imp 16879 16885
imp 16886 89
imp 16887 89
imp 470 16888
imp 16889 89
imp 16890 89
imp 350 16891
imp 16892 89
imp 16893 89
all 16894
imp 16895 89
imp 16896 89
all 16897
imp 16898 89
imp 16439 1970
imp 2242 2027
imp 16901 89
imp 16902 89
imp 2500 16903
imp 16904 89
imp 16905 89
imp 16445 16906
imp 16907 89
imp 16908 89
all 16909
imp 16910 89
imp 16911 89
all 16912
imp 16913 89
imp 16914 89
all 16915
imp 16916 89
imp 16917 89
all 16918
imp 16919 89
imp 16444 16920
imp 16921 89
imp 16900 16922
imp 16923 89
imp 2023 16924
imp 2080 16925
imp 16899 16926
imp 16875 16927
imp 16863 16928
all 16929
+ 127 0
= 16931 127
imp 16494 1970
imp 15091 2027
imp 16934 89
imp 16935 89
imp 577 16936
imp 16937 89
imp 16938 89
imp 16500 16939
imp 16940 89
imp 16941 89
all 16942
imp 16943 89
imp 16944 89
all 16945
imp 16946 89
imp 16947 89
all 16948
imp 16949 89
imp 16950 89
all 16951
imp 16952 89
imp 16499 16953
imp 16954 89
imp 16933 16955
imp 16956 89
imp 2023 16957
imp 2080 16958
imp 1186 16959
imp 1997 16960
imp 16932 16961
all 16962
all 16963
= 12177 471
imp 16965 89
all 16966
imp 16967 89
imp 16968 1970
= 1859 471
imp 16970 89
all 16971
imp 16972 89
= 1864 291
imp 1927 2027
imp 16975 89
imp 16976 89
imp 12211 16977
imp 16978 89
imp 16979 89
imp 16974 16980
imp 16981 89
imp 16982 89
all 16983
imp 16984 89
imp 16985 89
all 16986
imp 16987 89
imp 16988 89
all 16989
imp 16990 89
imp 16991 89
all 16992
imp 16993 89
imp 16973 16994
imp 16995 89
imp 16969 16996
imp 16997 89
imp 2023 16998
imp 499 16999
imp 1850 17000
imp 1151 17001
imp 16825 17002
all 17003
all 17004
all 17005
= 1853 310
imp 17007 89
all 17008
imp 17009 89
imp 17010 320
= 2937 310
imp 17012 89
all 17013
imp 17014 89
= 2942 1120
imp 2954 1933
imp 17017 89
imp 17018 89
imp 1892 17019
imp 17020 89
imp 17021 89
imp 17016 17022
imp 17023 89
imp 17024 89
all 17025
imp 17026 89
imp 17027 89
all 17028
imp 17029 89
imp 17030 89
all 17031
imp 17032 89
imp 17033 89
all 17034
imp 17035 89
imp 17015 17036
imp 17037 89
imp 17011 17038
imp 17039 89
imp 1852 17040
imp 499 17041
imp 2524 17042
imp 1826 17043
imp 16389 17044
all 17045
all 17046
all 17047
all 17048
= 8168 471
imp 17050 89
all 17051
imp 17052 89
imp 17053 320
= 1859 274
imp 17055 89
all 17056
imp 17057 89
= 1864 333
imp 13047 1936
imp 17060 89
imp 17061 89
imp 17059 17062
imp 17063 89
imp 17064 89
all 17065
imp 17066 89
imp 17067 89
all 17068
imp 17069 89
imp 17070 89
all 17071
imp 17072 89
imp 17073 89
all 17074
imp 17075 89
imp 17058 17076
imp 17077 89
imp 17054 17078
imp 17079 89
imp 1852 17080
imp 499 17081
imp 1850 17082
imp 2500 17083
imp 12419 17084
all 17085
all 17086
all 17087
all 17088
all 17089
spec 1968 5 4630
spec 17090 5 17091
spec 17049 51 17092
spec 17006 0 17093
spec 16964 1 17094
spec 16930 1 17095
spec 16861 51 17096
add0 5
law 17098
mp 16853 17097 17099
mp 1744 17100 4630
mp 1744 17101 4630
mp 1238 17102 4630
* 5 51
* 17104 51
= 17105 1
spec 53 1 4630
= 17105 52
refl 16850
law 17109
subst 17108 52 1 17107 17110
subst 17106 52 1 17107 17111
mp 16851 17103 17112
mp 16849 4630 17113
intro 17114
gen 17115
mp 1787 16819 17116
intro 17117
dne 17118
gen 17119
mp 2606 16818 17120
intro 17121
imp 290 89
imp 1127 17123
imp 17124 89
imp 17125 89
imp 350 17126
imp 17127 89
imp 17128 89
all 17129
imp 17130 89
imp 17131 89
all 17132
imp 17133 89
imp 17134 89
all 17135
spec 1788 127 4630
= 127 112
imp 499 89
all 17139
spec 1788 17 4630
= 263 127
= 69 193
imp 17143 89
all 17144
= 59 0
imp 17146 89
spec 198 59 4630
= 0 59
imp 1246 14814
spec 189 0 4630
spec 17150 59 17151
= 231 148
imp 17153 89
all 17154
imp 17155 89
imp 1246 17156
imp 1473 17157
spec 1253 5 4630
spec 17158 1 17159
imp 4153 89
imp 2214 17161
imp 17162 89
imp 17163 89
imp 350 17164
imp 17165 89
imp 17166 89
all 17167
imp 17168 89
imp 17169 89
all 17170
imp 17171 89
imp 17172 1246
spec 2430 471 4630
spec 17173 5 17174
mp 2524 17175 4630
mp 1242 17160 17176
imp 1158 12581
imp 17178 89
imp 17179 89
imp 350 17180
imp 17181 89
imp 17182 89
all 17183
imp 17184 89
imp 17185 89
all 17186
imp 17187 89
imp 17188 1246
spec 2430 112 4630
spec 17189 1 17190
mp 499 17191 4630
mp 1246 17177 17192
mp 1250 17152 17193
= 1 69
refl 59
law 17196
subst 17195 59 0 4630 17197
mp 17149 17194 17198
intro 17199
mp 17147 17148 17200
= 471 263
* 471 193
* 263 193
= 17203 17204
* 310 193
= 17206 17203
= 310 471
imp 17207 17208
* 274 193
= 17210 221
= 274 5
imp 17211 17212
all 17213
spec 229 471 4630
spec 17214 263 17215
spec 17209 1 17216
* 310 1
* 471 1
= 17218 17219
* 310 712
= 17221 1
* 69 471
* 263 69
* 712 310
= 17225 1
= 127 1
* 69 263
* 712 471
= 17229 1
* 17 263
* 5 17231
* 471 712
= 1 17233
= 17233 1
* 5 17
* 263 17236
* 17 112
* 471 17238
= 17239 1
* 263 17
* 5 17241
* 471 112
* 17 17243
= 17244 70
* 1 471
= 17219 17246
spec 66 263 4630
spec 17247 17 17248
refl 17242
law 17250
subst 17245 17241 17231 17249 17251
* 2747 17
* 17 471
* 17254 1
* 17 17219
= 17255 17256
* 148 1
* 112 59
= 17258 17259
all 17260
spec 86 5 4630
spec 17261 263 17262
spec 17257 17 17263
* 263 5
* 17265 17
* 13072 112
* 1 112
= 17267 17268
spec 17247 5 17248
refl 17266
law 17271
subst 17269 17265 2747 17270 17272
= 1 17267
* 13072 1
* 471 70
= 17275 17276
* 310 5
* 17278 1
* 310 59
= 17279 17280
all 17281
spec 86 263 4630
spec 17282 5 17283
spec 17277 17 17284
subst 17274 17266 17237 17285 17272
subst 17240 17266 17253 17273 17286
subst 17240 17253 17242 17264 17287
subst 17240 17242 17232 17252 17288
= 17233 17219
= 1255 17268
spec 66 17 4630
spec 17291 5 17292
refl 17224
law 17294
subst 17290 69 17236 17293 17295
subst 17235 17237 17232 17289 17296
subst 17234 17224 17232 17297 17295
* 17236 263
* 17238 1
* 17 1255
= 17300 17301
spec 17261 17 17262
spec 17302 263 17303
= 17229 17246
refl 17228
law 17306
subst 17305 69 17236 17293 17307
subst 17230 17299 17232 17304 17308
subst 17230 17232 17224 17298 17309
= 1 17229
= 12177 552
imp 17312 89
all 17313
imp 17314 89
+ 557 471
= 17 17316
imp 17317 89
all 17318
imp 17319 89
imp 17320 89
imp 17315 17321
imp 17322 89
imp 17323 89
imp 549 17324
imp 17325 89
imp 17326 89
imp 350 17327
imp 17328 89
imp 17329 89
all 17330
imp 17331 89
imp 17332 89
all 17333
imp 17334 89
= 311 274
= 8744 274
imp 17337 89
all 17338
imp 17339 89
imp 17340 11685
= 304 291
imp 17342 89
all 17343
imp 17344 89
= 334 837
imp 463 13114
imp 17347 89
imp 17348 89
imp 11840 17349
imp 17350 89
imp 17351 89
imp 17346 17352
imp 17353 89
imp 17354 89
all 17355
imp 17356 89
imp 17357 89
all 17358
imp 17359 89
imp 17360 89
all 17361
imp 17362 89
imp 17363 89
all 17364
imp 17365 89
imp 17345 17366
imp 17367 89
imp 17341 17368
imp 17369 89
= 2869 291
imp 17371 89
all 17372
imp 17373 89
imp 17374 12982
= 3425 1120
imp 17376 89
all 17377
imp 17378 89
= 3430 299
imp 3445 12989
imp 17381 89
imp 17382 89
imp 2910 17383
imp 17384 89
imp 17385 89
imp 17380 17386
imp 17387 89
imp 17388 89
all 17389
imp 17390 89
imp 17391 89
all 17392
imp 17393 89
imp 17394 89
all 17395
imp 17396 89
imp 17397 89
all 17398
imp 17399 89
imp 17379 17400
imp 17401 89
imp 17375 17402
imp 17403 89
+ 274 263
= 17405 291
= 1853 1902
imp 17407 89
all 17408
imp 17409 89
+ 1907 310
= 17 17411
imp 17412 89
all 17413
imp 17414 89
imp 17415 89
imp 17410 17416
imp 17417 89
imp 17418 89
imp 1899 17419
imp 17420 89
imp 17421 89
imp 350 17422
imp 17423 89
imp 17424 89
all 17425
imp 17426 89
imp 17427 89
all 17428
imp 17429 89
* 1255 471
= 17431 127
imp 17134 17432
imp 17335 17433
imp 17430 17434
imp 17406 17435
imp 17404 17436
= 3368 1120
imp 17438 89
all 17439
imp 17440 89
imp 17441 12977
= 2860 333
imp 17443 89
all 17444
imp 17445 89
= 9905 435
* 59 333
= 17448 17
imp 17449 89
imp 499 17450
imp 17451 89
imp 17452 89
imp 9917 17453
imp 17454 89
imp 17455 89
imp 3398 17456
imp 17457 89
imp 17458 89
imp 17447 17459
imp 17460 89
imp 17461 89
all 17462
imp 17463 89
imp 17464 89
all 17465
imp 17466 89
imp 17467 89
all 17468
imp 17469 89
imp 17470 89
all 17471
imp 17472 89
imp 17446 17473
imp 17474 89
imp 17442 17475
imp 17476 89
+ 291 471
= 17478 1120
= 8168 996
imp 17480 89
all 17481
imp 17482 89
+ 1001 274
= 17 17484
imp 17485 89
all 17486
imp 17487 89
imp 17488 89
imp 17483 17489
imp 17490 89
imp 17491 89
imp 1868 17492
imp 17493 89
imp 17494 89
imp 350 17495
imp 17496 89
imp 17497 89
all 17498
imp 17499 89
imp 17500 89
all 17501
imp 17502 89
imp 4408 89
imp 1798 17504
imp 17505 89
imp 17506 89
imp 350 17507
imp 17508 89
imp 17509 89
all 17510
imp 17511 89
imp 17512 89
all 17513
imp 17514 89
= 500 263
imp 17515 17516
imp 1927 17517
imp 17503 17518
imp 17479 17519
imp 17477 17520
all 17521
= 9476 333
imp 17523 89
all 17524
imp 17525 89
imp 17526 12906
= 906 837
imp 17528 89
all 17529
imp 17530 89
= 911 667
* 59 837
= 17533 17
imp 17534 89
imp 499 17535
imp 17536 89
imp 17537 89
imp 947 17538
imp 17539 89
imp 17540 89
imp 9506 17541
imp 17542 89
imp 17543 89
imp 17532 17544
imp 17545 89
imp 17546 89
all 17547
imp 17548 89
imp 17549 89
all 17550
imp 17551 89
imp 17552 89
all 17553
imp 17554 89
imp 17555 89
all 17556
imp 17557 89
imp 17531 17558
imp 17559 89
imp 17527 17560
imp 17561 89
+ 1120 310
= 17563 333
imp 17172 1929
imp 2954 17565
imp 13047 17566
imp 17564 17567
imp 17562 17568
all 17569
all 17570
= 849 837
imp 17572 89
all 17573
imp 17574 89
= 291 0
imp 17575 17576
= 8996 299
imp 17578 89
all 17579
imp 17580 89
= 9001 425
* 59 299
= 17583 17
imp 17584 89
imp 499 17585
imp 17586 89
imp 17587 89
imp 9036 17588
imp 17589 89
imp 17590 89
imp 879 17591
imp 17592 89
imp 17593 89
imp 17582 17594
imp 17595 89
imp 17596 89
all 17597
imp 17598 89
imp 17599 89
all 17600
imp 17601 89
imp 17602 89
all 17603
imp 17604 89
imp 17605 89
all 17606
imp 17607 89
imp 17581 17608
imp 17609 89
imp 17577 17610
imp 17611 89
imp 499 13110
imp 463 17613
imp 11840 17614
imp 17346 17615
imp 17612 17616
all 17617
all 17618
all 17619
= 8939 299
imp 17621 89
all 17622
imp 17623 89
imp 17624 320
= 536 435
imp 17626 89
all 17627
imp 17628 89
= 541 312
imp 613 1933
imp 17631 89
imp 17632 89
imp 8969 17633
imp 17634 89
imp 17635 89
imp 17630 17636
imp 17637 89
imp 17638 89
all 17639
imp 17640 89
imp 17641 89
all 17642
imp 17643 89
imp 17644 89
all 17645
imp 17646 89
imp 17647 89
all 17648
imp 17649 89
imp 17629 17650
imp 17651 89
imp 17625 17652
imp 17653 89
imp 3445 2182
imp 2910 17655
imp 17380 17656
imp 17654 17657
all 17658
all 17659
all 17660
all 17661
= 3631 471
imp 17663 89
all 17664
imp 17665 89
imp 17666 320
= 1859 667
imp 17668 89
all 17669
imp 17670 89
= 1864 305
imp 3673 1936
imp 17673 89
imp 17674 89
imp 17672 17675
imp 17676 89
imp 17677 89
all 17678
imp 17679 89
imp 17680 89
all 17681
imp 17682 89
imp 17683 89
all 17684
imp 17685 89
imp 17686 89
all 17687
imp 17688 89
imp 17671 17689
imp 17690 89
imp 17667 17691
imp 17692 89
= 1790 435
imp 3398 2183
imp 17694 17695
imp 17693 17696
all 17697
all 17698
all 17699
all 17700
all 17701
spec 2192 274 4630
spec 17702 310 17703
spec 17662 263 17704
spec 17620 127 17705
spec 17571 112 17706
spec 17522 17 17707
spec 17437 5 17708
mp 17370 17709 4630
mp 17336 17710 4630
mp 17335 17711 4630
mp 2500 17712 4630
mp 1186 17713 4630
subst 17311 17228 112 17714 17307
subst 17227 17228 17224 17310 17715
imp 17340 12982
imp 463 12989
imp 17718 89
imp 17719 89
imp 11840 17720
imp 17721 89
imp 17722 89
imp 17346 17723
imp 17724 89
imp 17725 89
all 17726
imp 17727 89
imp 17728 89
all 17729
imp 17730 89
imp 17731 89
all 17732
imp 17733 89
imp 17734 89
all 17735
imp 17736 89
imp 17345 17737
imp 17738 89
imp 17717 17739
imp 17740 89
imp 17374 12977
imp 3445 17453
imp 17743 89
imp 17744 89
imp 2910 17745
imp 17746 89
imp 17747 89
imp 17380 17748
imp 17749 89
imp 17750 89
all 17751
imp 17752 89
imp 17753 89
all 17754
imp 17755 89
imp 17756 89
all 17757
imp 17758 89
imp 17759 89
all 17760
imp 17761 89
imp 17379 17762
imp 17763 89
imp 17742 17764
imp 17765 89
* 1255 310
= 17767 127
imp 17134 17768
imp 17335 17769
imp 17430 17770
imp 17406 17771
imp 17766 17772
imp 17441 12906
imp 9917 17538
imp 17775 89
imp 17776 89
imp 3398 17777
imp 17778 89
imp 17779 89
imp 17447 17780
imp 17781 89
imp 17782 89
all 17783
imp 17784 89
imp 17785 89
all 17786
imp 17787 89
imp 17788 89
all 17789
imp 17790 89
imp 17791 89
all 17792
imp 17793 89
imp 17446 17794
imp 17795 89
imp 17774 17796
imp 17797 89
= 1928 263
imp 17515 17799
imp 1927 17800
imp 17503 17801
imp 17479 17802
imp 17798 17803
all 17804
imp 17526 17576
imp 947 17588
imp 17807 89
imp 17808 89
imp 9506 17809
imp 17810 89
imp 17811 89
imp 17532 17812
imp 17813 89
imp 17814 89
all 17815
imp 17816 89
imp 17817 89
all 17818
imp 17819 89
imp 17820 89
all 17821
imp 17822 89
imp 17823 89
all 17824
imp 17825 89
imp 17531 17826
imp 17827 89
imp 17806 17828
imp 17829 89
imp 17172 13110
imp 2954 17831
imp 13047 17832
imp 17564 17833
imp 17830 17834
all 17835
all 17836
= 1120 0
imp 17575 17838
* 59 435
= 17840 17
imp 17841 89
imp 499 17842
imp 17843 89
imp 17844 89
imp 9036 17845
imp 17846 89
imp 17847 89
imp 879 17848
imp 17849 89
imp 17850 89
imp 17582 17851
imp 17852 89
imp 17853 89
all 17854
imp 17855 89
imp 17856 89
all 17857
imp 17858 89
imp 17859 89
all 17860
imp 17861 89
imp 17862 89
all 17863
imp 17864 89
imp 17581 17865
imp 17866 89
imp 17839 17867
imp 17868 89
imp 499 12985
imp 463 17870
imp 11840 17871
imp 17346 17872
imp 17869 17873
all 17874
all 17875
all 17876
spec 17662 471 17704
spec 17877 127 17878
spec 17837 112 17879
spec 17805 17 17880
spec 17773 5 17881
mp 17741 17882 4630
mp 17336 17883 4630
mp 17335 17884 4630
mp 2500 17885 4630
mp 1186 17886 4630
subst 17226 112 17224 17716 17887
* 5 17254
= 1 17225
* 17236 471
spec 17302 471 17303
* 1 310
= 17225 17893
refl 17223
law 17895
subst 17894 69 17236 17293 17896
subst 17226 17891 17889 17892 17897
subst 17890 17223 17889 17898 17896
* 471 17236
* 310 17238
= 17901 1
* 5 13072
* 310 112
* 17 17904
= 17905 70
= 17218 17893
spec 66 471 4630
spec 17907 17 17908
refl 17903
law 17910
subst 17906 13072 17254 17909 17911
* 13409 17
* 17 310
* 17914 1
* 17 17218
= 17915 17916
spec 17261 471 17262
spec 17917 17 17918
* 471 5
* 17920 17
* 310 17
* 17922 112
= 17923 17268
spec 17907 5 17908
refl 17921
law 17926
subst 17924 17920 13409 17925 17927
= 1 17923
* 17922 1
* 310 70
= 17930 17931
* 274 5
* 17933 1
* 274 59
= 17934 17935
all 17936
spec 86 471 4630
spec 17937 5 17938
spec 17932 17 17939
subst 17929 17921 17900 17940 17927
subst 17902 17921 17913 17928 17941
subst 17902 17913 17903 17919 17942
subst 17902 17903 17889 17912 17943
= 17221 17218
* 471 69
refl 17946
law 17947
subst 17945 69 17236 17293 17948
subst 17222 17900 17889 17944 17949
subst 17222 17889 17223 17899 17950
subst 17222 17223 17224 17888 17951
subst 17220 69 193 4630 17952
mp 17205 17217 17953
mp 17202 4630 17954
intro 17955
gen 17956
mp 17145 17201 17957
intro 17958
dne 17959
mp 17142 4630 17960
intro 17961
gen 17962
mp 17140 17141 17963
intro 17964
dne 17965
mp 17138 4630 17966
intro 17967
gen 17968
mp 17136 17137 17969
intro 17970
dne 17971
mp 15745 4630 17972
intro 17973
gen 17974
mp 17136 17137 17975
intro 17976
dne 17977
mp 37 4630 17978
intro 17979
gen 17980
mp 2473 15766 17981
intro 17982
dne 17983
mp 104 4630 17984
intro 17985
spec 16728 1 16729
mp 2469 17987 4630
mp 2573 17988 4630
subst 8164 1 0 17989 8166
subst 14124 0 1 17990 16732
mp 104 4630 17991
intro 17992
mp 15744 17986 17993
intro 17994
dne 17995
intro 17996
intro 17997
gen 17998
gen 17999
gen 18000
gen 18001
mp 2579 17122 18002
intro 18003
mp 2436 4630 4630
intro 18005
intro 18006
mp 2459 4630 18007
intro 18008
dne 18009
mp 2435 18010 4630
intro 18011
intro 18012
gen 18013
gen 18014
gen 18015
mp 2465 18004 18016
intro 18017
imp 2107 1246
all 18019
imp 2430 18020
all 18021
imp 2080 1246
all 18023
ind 2430
spec 2082 1 4630
mp 2080 18026 4630
subst 8164 1 51 18027 8166
spec 235 0 4630
subst 1246 51 1 18028 18029
intro 18030
gen 18031
mp 18024 18025 18032
imp 13451 390
all 18034
all 18035
imp 18036 13471
imp 18037 89
imp 18038 89
imp 350 18039
imp 18040 89
imp 18041 89
all 18042
imp 18043 89
imp 18044 89
all 18045
imp 18046 89
= 5 1304
imp 18048 89
imp 499 18049
imp 18050 89
imp 18051 89
all 18052
imp 18053 89
imp 18047 18054
spec 2151 5 4630
spec 18055 1 18056
mp 2107 18057 4630
subst 14162 5 2142 4630 14164
= 231 256
imp 18060 89
all 18061
imp 18062 89
= 231 433
imp 18064 89
all 18065
imp 18066 89
= 231 1543
imp 18068 89
all 18069
imp 18070 89
imp 1246 18071
imp 18067 18072
spec 1253 168 4630
spec 18073 1 18074
spec 235 17 4630
mp 18063 18075 18076
imp 499 1246
spec 18078 1 4630
mp 2141 18079 4630
mp 1246 18077 18080
subst 1246 2142 5 18059 18081
intro 18082
mp 2143 4630 4630
intro 18084
intro 18085
mp 2145 4630 18086
intro 18087
dne 18088
mp 2143 18083 18089
intro 18090
mp 2141 4630 4630
intro 18092
intro 18093
mp 2145 4630 18094
intro 18095
dne 18096
mp 2141 18091 18097
intro 18098
mp 2146 18099 4630
mp 1242 4630 18100
intro 18101
gen 18102
mp 2148 18058 18103
intro 18104
dne 18105
intro 18106
gen 18107
intro 18108
gen 18109
mp 18022 18033 18110
mp 2431 18018 18111
intro 18112
imp 15913 15149
imp 15379 15161
imp 18115 89
imp 18116 89
imp 15080 18117
imp 18118 89
imp 18119 89
imp 15920 18120
imp 18121 89
imp 18122 89
all 18123
imp 18124 89
imp 18125 89
all 18126
imp 18127 89
imp 18128 89
all 18129
imp 18130 89
imp 18131 89
all 18132
imp 18133 89
imp 15919 18134
imp 18135 89
imp 18114 18136
imp 18137 89
= 2847 0
imp 16039 18139
* 59 7372
= 18141 17
imp 18142 89
imp 499 18143
imp 18144 89
imp 18145 89
imp 16011 18146
imp 18147 89
imp 18148 89
imp 15449 18149
imp 18150 89
imp 18151 89
imp 16045 18152
imp 18153 89
imp 18154 89
all 18155
imp 18156 89
imp 18157 89
all 18158
imp 18159 89
imp 18160 89
all 18161
imp 18162 89
imp 18163 89
all 18164
imp 18165 89
imp 16044 18166
imp 18167 89
imp 18140 18168
imp 18169 89
imp 16168 14787
* 59 7405
= 18172 17
imp 18173 89
imp 499 18174
imp 18175 89
imp 18176 89
imp 16140 18177
imp 18178 89
imp 18179 89
imp 15584 18180
imp 18181 89
imp 18182 89
imp 16174 18183
imp 18184 89
imp 18185 89
all 18186
imp 18187 89
imp 18188 89
all 18189
imp 18190 89
imp 18191 89
all 18192
imp 18193 89
imp 18194 89
all 18195
imp 18196 89
imp 16173 18197
imp 18198 89
imp 18171 18199
imp 18200 89
* 394 1
* 473 18202
* 18203 1118
* 1159 17
= 18204 18205
+ 14182 1
= 18207 7315
imp 18208 89
all 18209
imp 18210 89
+ 7320 14181
= 17 18212
imp 18213 89
all 18214
imp 18215 89
imp 18216 89
imp 18211 18217
imp 18218 89
imp 18219 89
imp 15651 18220
imp 18221 89
imp 18222 89
imp 350 18223
imp 18224 89
imp 18225 89
all 18226
imp 18227 89
imp 18228 89
all 18229
imp 18230 89
+ 14209 1
= 18232 2627
imp 18233 89
all 18234
imp 18235 89
+ 2632 14208
= 17 18237
imp 18238 89
all 18239
imp 18240 89
imp 18241 89
imp 18236 18242
imp 18243 89
imp 18244 89
imp 2624 18245
imp 18246 89
imp 18247 89
imp 350 18248
imp 18249 89
imp 18250 89
all 18251
imp 18252 89
imp 18253 89
all 18254
imp 18255 89
+ 14239 1
= 18257 2293
imp 18258 89
all 18259
imp 18260 89
+ 2298 14238
= 17 18262
imp 18263 89
all 18264
imp 18265 89
imp 18266 89
imp 18261 18267
imp 18268 89
imp 18269 89
imp 2290 18270
imp 18271 89
imp 18272 89
imp 350 18273
imp 18274 89
imp 18275 89
all 18276
imp 18277 89
imp 18278 89
all 18279
imp 18280 89
+ 472 394
= 18282 1159
+ 1159 472
= 18284 275
* 550 471
s 18286
+ 18287 1
= 18288 2364
imp 18289 89
all 18290
imp 18291 89
+ 2369 18286
= 17 18293
imp 18294 89
all 18295
imp 18296 89
imp 18297 89
imp 18292 18298
imp 18299 89
imp 18300 89
imp 2361 18301
imp 18302 89
imp 18303 89
imp 350 18304
imp 18305 89
imp 18306 89
all 18307
imp 18308 89
imp 18309 89
all 18310
imp 18311 89
= 273 2627
imp 18313 89
all 18314
imp 18315 89
+ 2632 112
= 17 18317
imp 18318 89
all 18319
imp 18320 89
imp 18321 89
imp 18316 18322
imp 18323 89
imp 18324 89
imp 2624 18325
imp 18326 89
imp 18327 89
imp 350 18328
imp 18329 89
imp 18330 89
all 18331
imp 18332 89
imp 18333 89
all 18334
imp 18335 89
* 18205 1
* 18337 2390
= 18338 14181
= 16267 275
imp 18340 89
all 18341
imp 18342 89
= 2390 0
imp 18343 18344
= 8168 1799
imp 18346 89
all 18347
imp 18348 89
+ 550 112
= 18350 1900
= 434 15559
imp 18352 89
all 18353
imp 18354 89
+ 15564 127
= 17 18356
imp 18357 89
all 18358
imp 18359 89
imp 18360 89
imp 18355 18361
imp 18362 89
imp 18363 89
imp 15556 18364
imp 18365 89
imp 18366 89
imp 350 18367
imp 18368 89
imp 18369 89
all 18370
imp 18371 89
imp 18372 89
all 18373
imp 18374 89
+ 291 274
* 59 18376
= 18377 17
imp 18378 89
imp 499 18379
imp 18380 89
imp 18381 89
imp 18375 18382
imp 18383 89
imp 18384 89
imp 16312 18385
imp 18386 89
imp 18387 89
imp 18351 18388
imp 18389 89
imp 18390 89
all 18391
imp 18392 89
imp 18393 89
all 18394
imp 18395 89
imp 18396 89
all 18397
imp 18398 89
imp 18399 89
all 18400
imp 18401 89
imp 18349 18402
imp 18403 89
imp 18345 18404
imp 18405 89
imp 18339 18406
imp 18336 18407
imp 18281 18408
imp 18312 18409
imp 18285 18410
+ 275 1159
= 18412 1799
* 1900 310
s 18414
+ 18415 1
= 18416 15055
imp 18417 89
all 18418
imp 18419 89
+ 15060 18414
= 17 18421
imp 18422 89
all 18423
imp 18424 89
imp 18425 89
imp 18420 18426
imp 18427 89
imp 18428 89
imp 15052 18429
imp 18430 89
imp 18431 89
imp 350 18432
imp 18433 89
imp 18434 89
all 18435
imp 18436 89
imp 18437 89
all 18438
imp 18439 89
= 273 2293
imp 18441 89
all 18442
imp 18443 89
+ 2298 112
= 17 18445
imp 18446 89
all 18447
imp 18448 89
imp 18449 89
imp 18444 18450
imp 18451 89
imp 18452 89
imp 2290 18453
imp 18454 89
imp 18455 89
imp 350 18456
imp 18457 89
imp 18458 89
all 18459
imp 18460 89
imp 18461 89
all 18462
imp 18463 89
= 15156 14208
+ 2291 1
= 18466 1799
imp 18467 89
all 18468
imp 18469 89
= 7258 0
imp 18470 18471
= 8744 2215
imp 18473 89
all 18474
imp 18475 89
+ 1900 112
= 18477 848
= 169 325
imp 18479 89
all 18480
imp 18481 89
imp 18482 390
all 18483
all 18484
s 2883
* 18486 5
s 18487
= 395 18488
imp 18489 89
all 18490
imp 18491 89
* 1 18488
+ 18493 263
= 17 18494
imp 18495 89
all 18496
imp 18497 89
imp 18498 89
imp 18492 18499
imp 18500 89
imp 18501 89
imp 18485 18502
imp 18503 89
imp 18504 89
imp 350 18505
imp 18506 89
imp 18507 89
all 18508
imp 18509 89
imp 18510 89
all 18511
imp 18512 89
= 434 16287
imp 18514 89
all 18515
imp 18516 89
+ 16292 127
= 17 18518
imp 18519 89
all 18520
imp 18521 89
imp 18522 89
imp 18517 18523
imp 18524 89
imp 18525 89
imp 16284 18526
imp 18527 89
imp 18528 89
imp 350 18529
imp 18530 89
imp 18531 89
all 18532
imp 18533 89
imp 18534 89
all 18535
imp 18536 89
+ 1120 291
* 59 18538
= 18539 17
imp 18540 89
imp 499 18541
imp 18542 89
imp 18543 89
imp 18537 18544
imp 18545 89
imp 18546 89
imp 18513 18547
imp 18548 89
imp 18549 89
imp 18478 18550
imp 18551 89
imp 18552 89
all 18553
imp 18554 89
imp 18555 89
all 18556
imp 18557 89
imp 18558 89
all 18559
imp 18560 89
imp 18561 89
all 18562
imp 18563 89
imp 18476 18564
imp 18565 89
imp 18472 18566
imp 18567 89
imp 18465 18568
imp 18464 18569
imp 15379 18570
imp 18440 18571
imp 18413 18572
all 18573
+ 1799 275
= 18575 2215
= 273 2364
imp 18577 89
all 18578
imp 18579 89
+ 2369 112
= 17 18581
imp 18582 89
all 18583
imp 18584 89
imp 18585 89
imp 18580 18586
imp 18587 89
imp 18588 89
imp 2361 18589
imp 18590 89
imp 18591 89
imp 350 18592
imp 18593 89
imp 18594 89
all 18595
imp 18596 89
imp 18597 89
all 18598
imp 18599 89
+ 2362 1
= 18601 2215
imp 18602 89
all 18603
imp 18604 89
= 7372 0
imp 18605 18606
= 2869 550
imp 18608 89
all 18609
imp 18610 89
+ 848 112
= 18612 436
= 169 586
imp 18614 89
all 18615
imp 18616 89
imp 18617 390
all 18618
all 18619
s 920
* 18621 5
s 18622
= 395 18623
imp 18624 89
all 18625
imp 18626 89
* 1 18623
+ 18628 263
= 17 18629
imp 18630 89
all 18631
imp 18632 89
imp 18633 89
imp 18627 18634
imp 18635 89
imp 18636 89
imp 18620 18637
imp 18638 89
imp 18639 89
imp 350 18640
imp 18641 89
imp 18642 89
all 18643
imp 18644 89
imp 18645 89
all 18646
imp 18647 89
= 434 18488
imp 18649 89
all 18650
imp 18651 89
+ 18493 127
= 17 18653
imp 18654 89
all 18655
imp 18656 89
imp 18657 89
imp 18652 18658
imp 18659 89
imp 18660 89
imp 18485 18661
imp 18662 89
imp 18663 89
imp 350 18664
imp 18665 89
imp 18666 89
all 18667
imp 18668 89
imp 18669 89
all 18670
imp 18671 89
+ 333 1120
* 59 18673
= 18674 17
imp 18675 89
imp 499 18676
imp 18677 89
imp 18678 89
imp 18672 18679
imp 18680 89
imp 18681 89
imp 18648 18682
imp 18683 89
imp 18684 89
imp 18613 18685
imp 18686 89
imp 18687 89
all 18688
imp 18689 89
imp 18690 89
all 18691
imp 18692 89
imp 18693 89
all 18694
imp 18695 89
imp 18696 89
all 18697
imp 18698 89
imp 18611 18699
imp 18700 89
imp 18607 18701
imp 18702 89
imp 18142 18703
imp 18600 18704
imp 16011 18705
imp 15449 18706
imp 18576 18707
all 18708
all 18709
+ 15053 1
= 18711 550
imp 18712 89
all 18713
imp 18714 89
= 7405 0
imp 18715 18716
= 3368 1900
imp 18718 89
all 18719
imp 18720 89
+ 436 112
= 18722 668
= 169 3177
imp 18724 89
all 18725
imp 18726 89
imp 18727 390
all 18728
all 18729
s 325
* 18731 5
s 18732
= 395 18733
imp 18734 89
all 18735
imp 18736 89
* 1 18733
+ 18738 263
= 17 18739
imp 18740 89
all 18741
imp 18742 89
imp 18743 89
imp 18737 18744
imp 18745 89
imp 18746 89
imp 18730 18747
imp 18748 89
imp 18749 89
imp 350 18750
imp 18751 89
imp 18752 89
all 18753
imp 18754 89
imp 18755 89
all 18756
imp 18757 89
= 434 18623
imp 18759 89
all 18760
imp 18761 89
+ 18628 127
= 17 18763
imp 18764 89
all 18765
imp 18766 89
imp 18767 89
imp 18762 18768
imp 18769 89
imp 18770 89
imp 18620 18771
imp 18772 89
imp 18773 89
imp 350 18774
imp 18775 89
imp 18776 89
all 18777
imp 18778 89
imp 18779 89
all 18780
imp 18781 89
+ 837 333
* 59 18783
= 18784 17
imp 18785 89
imp 499 18786
imp 18787 89
imp 18788 89
imp 18782 18789
imp 18790 89
imp 18791 89
imp 18758 18792
imp 18793 89
imp 18794 89
imp 18723 18795
imp 18796 89
imp 18797 89
all 18798
imp 18799 89
imp 18800 89
all 18801
imp 18802 89
imp 18803 89
all 18804
imp 18805 89
imp 18806 89
all 18807
imp 18808 89
imp 18721 18809
imp 18810 89
imp 18717 18811
imp 18812 89
imp 18173 18813
imp 499 18814
imp 16140 18815
imp 15584 18816
imp 16174 18817
all 18818
all 18819
all 18820
+ 15422 1
= 18822 1900
imp 18823 89
all 18824
imp 18825 89
imp 18826 320
= 9476 848
imp 18828 89
all 18829
imp 18830 89
+ 668 112
= 18832 2883
= 169 3646
imp 18834 89
all 18835
imp 18836 89
imp 18837 390
all 18838
all 18839
s 586
* 18841 5
s 18842
= 395 18843
imp 18844 89
all 18845
imp 18846 89
* 1 18843
+ 18848 263
= 17 18849
imp 18850 89
all 18851
imp 18852 89
imp 18853 89
imp 18847 18854
imp 18855 89
imp 18856 89
imp 18840 18857
imp 18858 89
imp 18859 89
imp 350 18860
imp 18861 89
imp 18862 89
all 18863
imp 18864 89
imp 18865 89
all 18866
imp 18867 89
= 434 18733
imp 18869 89
all 18870
imp 18871 89
+ 18738 127
= 17 18873
imp 18874 89
all 18875
imp 18876 89
imp 18877 89
imp 18872 18878
imp 18879 89
imp 18880 89
imp 18730 18881
imp 18882 89
imp 18883 89
imp 350 18884
imp 18885 89
imp 18886 89
all 18887
imp 18888 89
imp 18889 89
all 18890
imp 18891 89
imp 18892 1933
imp 18893 89
imp 18894 89
imp 18868 18895
imp 18896 89
imp 18897 89
imp 18833 18898
imp 18899 89
imp 18900 89
all 18901
imp 18902 89
imp 18903 89
all 18904
imp 18905 89
imp 18906 89
all 18907
imp 18908 89
imp 18909 89
all 18910
imp 18911 89
imp 18831 18912
imp 18913 89
imp 18827 18914
imp 18915 89
imp 1852 18916
imp 499 18917
imp 18375 18918
imp 16312 18919
imp 18351 18920
all 18921
all 18922
all 18923
all 18924
= 1790 848
+ 15557 1
= 18927 471
imp 18928 89
all 18929
imp 18930 89
imp 18931 320
= 1859 436
imp 18933 89
all 18934
imp 18935 89
= 1864 920
= 169 3109
imp 18938 89
all 18939
imp 18940 89
imp 18941 390
all 18942
all 18943
s 3177
* 18945 5
s 18946
= 395 18947
imp 18948 89
all 18949
imp 18950 89
* 1 18947
+ 18952 263
= 17 18953
imp 18954 89
all 18955
imp 18956 89
imp 18957 89
imp 18951 18958
imp 18959 89
imp 18960 89
imp 18944 18961
imp 18962 89
imp 18963 89
imp 350 18964
imp 18965 89
imp 18966 89
all 18967
imp 18968 89
imp 18969 89
all 18970
imp 18971 89
imp 18972 1936
imp 18973 89
imp 18974 89
imp 18937 18975
imp 18976 89
imp 18977 89
all 18978
imp 18979 89
imp 18980 89
all 18981
imp 18982 89
imp 18983 89
all 18984
imp 18985 89
imp 18986 89
all 18987
imp 18988 89
imp 18936 18989
imp 18990 89
imp 18932 18991
imp 18992 89
imp 1852 18993
imp 499 18994
imp 1850 18995
imp 18513 18996
imp 18926 18997
all 18998
all 18999
all 19000
all 19001
all 19002
spec 1968 1159 4630
spec 19003 472 19004
spec 18925 1118 19005
spec 18821 394 19006
spec 18710 18205 19007
spec 18574 473 19008
spec 18411 18202 19009
= 18284 1
+ 472 263
s 19012
+ 1159 471
s 19014
= 19015 193
refl 19013
law 19017
subst 19016 19012 310 4630 19018
+ 51 10125
+ 51 19020
= 1 19015
= 19015 1
+ 19020 51
+ 471 310
+ 51 19025
+ 19026 51
= 19027 1
+ 10125 51
+ 51 19029
+ 19025 51
+ 51 19031
= 19032 231
= 19031 1
+ 51 471
+ 263 19035
+ 471 231
+ 51 1859
= 19037 19038
+ 310 8
+ 5 2937
= 19040 19041
all 19042
spec 34 263 4630
spec 19043 51 19044
spec 19039 471 19045
+ 471 51
+ 263 19047
+ 310 51
+ 471 19049
= 19050 1859
+ 1 310
= 2937 19052
spec 15 471 4630
spec 19053 51 19054
refl 19048
law 19056
subst 19051 19047 19035 19055 19057
+ 19025 1
+ 471 2937
= 19059 19060
+ 310 5
+ 19062 1
= 19063 19040
all 19064
spec 23 263 4630
spec 19065 471 19066
spec 19061 51 19067
subst 19034 19048 19036 19058 19068
subst 19034 19036 19020 19046 19069
refl 19030
law 19071
subst 19033 19029 19020 19070 19072
+ 19026 1
+ 51 19059
= 19074 19075
+ 51 5
+ 19077 1
+ 51 8
= 19078 19079
all 19080
spec 23 51 4630
spec 19081 10125 19082
spec 19076 51 19083
subst 19028 19030 19021 19073 19084
s 19020
= 1 19027
+ 19020 0
s 19088
+ 19026 0
s 19090
= 19091 193
add0 19020
law 19093
refl 19089
law 19095
subst 19092 19088 19020 19094 19096
addS 19020 0
law 19098
subst 19028 19089 19086 19097 19099
refl 19024
law 19101
subst 19087 19024 19086 19100 19102
= 19014 1
+ 19035 263
+ 51 310
+ 19106 471
= 19107 1
+ 51 7258
+ 51 7372
= 19110 231
spec 19053 263 19054
refl 19109
law 19113
subst 19111 7258 10125 19112 19114
+ 19106 1
+ 51 2937
= 19116 19117
spec 19081 471 19082
spec 19118 263 19119
subst 19108 19109 19020 19115 19120
+ 1 471
= 19014 19122
= 1159 1
= 1 19049
= 19049 1
+ 471 0
s 19127
+ 310 0
s 19129
= 19130 193
add0 471
law 19132
refl 19128
law 19134
subst 19131 19127 471 19133 19135
addS 471 0
law 19137
subst 19126 19128 472 19136 19138
refl 19047
law 19140
subst 19125 19047 472 19139 19141
subst 19124 19047 19035 19055 19142
refl 19012
law 19144
subst 19123 472 19035 19143 19145
subst 19104 19105 19020 19121 19146
subst 19016 19012 19020 19147 19018
subst 19023 19086 19024 19103 19148
subst 19023 19024 19021 19085 19149
subst 19022 19013 19021 19150 19018
+ 51 263
+ 19035 19152
+ 19106 19035
= 19154 1
+ 471 19152
+ 51 19156
+ 310 19035
+ 51 19158
= 19159 231
= 19158 1
+ 310 231
= 19162 19117
+ 274 8
+ 5 304
= 19164 19165
all 19166
spec 34 471 4630
spec 19167 51 19168
spec 19163 263 19169
subst 19161 19109 19020 19115 19170
refl 19157
law 19172
subst 19160 19156 19020 19171 19173
spec 19118 19152 19119
subst 19155 19157 19021 19174 19175
+ 19035 394
+ 19106 472
= 19178 19116
= 472 1
+ 263 51
= 1859 19122
spec 15 263 4630
spec 19182 51 19183
= 1 19047
= 19047 1
+ 263 0
s 19187
= 19128 193
add0 263
law 19190
refl 19188
law 19192
subst 19189 19187 263 19191 19193
addS 263 0
law 19195
subst 19186 19188 394 19194 19196
refl 19181
law 19198
subst 19185 19181 394 19197 19199
subst 19180 19181 19152 19184 19200
refl 19177
law 19202
subst 19179 394 19152 19201 19203
+ 1 472
= 18284 19205
refl 18282
law 19207
subst 19206 472 19035 19143 19208
subst 19011 19177 19153 19204 19209
subst 19011 19153 19021 19176 19210
subst 19011 19021 19013 19151 19211
subst 19011 19013 1159 19019 19212
mp 18283 19010 19213
imp 3820 89
imp 549 19215
imp 19216 89
imp 19217 89
imp 350 19218
imp 19219 89
imp 19220 89
all 19221
imp 19222 89
imp 19223 89
all 19224
imp 19225 89
* 550 112
s 19227
+ 19228 1
= 19229 2364
imp 19230 89
all 19231
imp 19232 89
+ 2369 19227
= 17 19234
imp 19235 89
all 19236
imp 19237 89
imp 19238 89
imp 19233 19239
imp 19240 89
imp 19241 89
imp 2361 19242
imp 19243 89
imp 19244 89
imp 350 19245
imp 19246 89
imp 19247 89
all 19248
imp 19249 89
imp 19250 89
all 19251
imp 19252 89
imp 19226 19253
spec 1784 310 4630
spec 19254 17 19255
mp 2500 19256 4630
mp 18281 19214 19257
* 2215 112
s 19259
+ 19260 1
= 19261 2293
imp 19262 89
all 19263
imp 19264 89
+ 2298 19259
= 17 19266
imp 19267 89
all 19268
imp 19269 89
imp 19270 89
imp 19265 19271
imp 19272 89
imp 19273 89
imp 2290 19274
imp 19275 89
imp 19276 89
imp 350 19277
imp 19278 89
imp 19279 89
all 19280
imp 19281 89
imp 19282 89
all 19283
imp 19284 89
imp 17172 19285
spec 1784 471 4630
spec 19286 5 19287
mp 2524 19288 4630
mp 18256 19258 19289
+ 8170 1
= 19291 2627
imp 19292 89
all 19293
imp 19294 89
+ 2632 8169
= 17 19296
imp 19297 89
all 19298
imp 19299 89
imp 19300 89
imp 19295 19301
imp 19302 89
imp 19303 89
imp 2624 19304
imp 19305 89
imp 19306 89
imp 350 19307
imp 19308 89
imp 19309 89
all 19310
imp 19311 89
imp 19312 89
all 19313
imp 19314 89
imp 17515 19315
spec 1784 263 4630
spec 19316 1 19317
mp 17134 19318 4630
mp 18231 19290 19319
* 18205 473
* 19321 2390
= 19322 1
* 5 18202
* 19324 127
* 472 19325
* 473 1
* 19327 112
* 394 19328
+ 19326 19329
* 17 473
* 19331 263
* 1159 19332
* 18205 5
* 19334 127
* 472 19335
+ 19333 19336
= 19337 1
* 472 17
* 394 17
+ 19339 19340
* 1159 112
* 472 112
+ 19342 19343
* 193 112
= 19344 19345
= 1 274
= 1 19014
subst 19348 19012 310 4630 19145
refl 310
law 19350
subst 19347 310 19012 19349 19351
= 19344 1
+ 17231 17254
+ 17 19354
+ 17 19355
* 19013 17
* 19015 112
= 1 19358
= 19358 1
* 19021 17
+ 51 19026
* 19362 112
= 19363 1
* 19020 17
+ 7570 19365
* 19026 112
+ 7532 19367
= 19368 1
+ 17 19365
+ 112 19367
= 19371 113
= 19367 1
* 10125 17
+ 7570 19374
* 19025 112
+ 7532 19376
= 19377 1
+ 17 19374
+ 112 19376
= 19380 113
= 19376 1
+ 17241 13072
+ 17243 17904
= 19384 1
+ 17231 13072
+ 13502 17904
+ 13502 1
= 19387 19388
refl 19386
law 19390
subst 19389 13072 17254 17909 19391
+ 1 17904
= 19384 19393
refl 19383
law 19395
subst 19394 17241 17231 17249 19396
subst 19385 19386 19354 19392 19397
* 19025 1
+ 17219 17218
= 19399 19400
* 19062 1
+ 17218 59
= 19402 19403
all 19404
spec 80 263 4630
spec 19405 471 19406
spec 19401 17 19407
subst 19382 19383 19354 19398 19408
refl 19379
law 19410
subst 19381 19374 19354 19409 19411
+ 1 19376
= 19377 19413
spec 56 17 4630
refl 19375
law 19416
subst 19414 7570 17 19415 19417
subst 19378 19379 19355 19412 19418
* 19026 1
+ 55 19399
= 19420 19421
* 19077 1
+ 55 59
= 19423 19424
all 19425
spec 80 51 4630
spec 19426 10125 19427
spec 19422 17 19428
subst 19373 19375 19355 19419 19429
refl 19370
law 19431
subst 19372 19365 19355 19430 19432
+ 1 19367
= 19368 19434
refl 19366
law 19436
subst 19435 7570 17 19415 19437
subst 19369 19370 19356 19433 19438
* 19362 1
+ 55 19420
= 19440 19441
spec 19426 19020 19427
spec 19442 17 19443
subst 19364 19366 19356 19439 19444
= 19358 17268
refl 19357
law 19447
subst 19446 19013 19021 19150 19448
subst 19360 19361 19356 19445 19449
subst 19359 19357 19356 19450 19448
+ 17 17254
+ 17 17231
+ 19452 19453
+ 112 13563
+ 112 13502
+ 19455 19456
= 19457 1
+ 17254 19453
+ 17 19459
+ 13563 19456
+ 112 19461
= 19462 113
= 19461 1
+ 17254 17231
+ 17 19465
+ 13563 13502
+ 112 19467
= 19468 113
+ 13563 1
+ 1 13563
= 19470 19471
spec 15 17254 4630
spec 19472 17231 19473
refl 19466
law 19475
subst 19469 19465 19354 19474 19476
+ 13563 113
+ 112 19470
= 19478 19479
* 127 274
+ 19481 8
+ 19481 1
+ 5 19483
= 19482 19484
all 19485
spec 34 17254 4630
spec 19486 17 19487
spec 19480 17231 19488
subst 19464 19466 19355 19477 19489
refl 19460
law 19491
subst 19463 19459 19355 19490 19492
+ 19455 1
= 19494 19479
+ 127 5
+ 19496 1
+ 127 8
= 19497 19498
all 19499
spec 23 17 4630
spec 19500 17254 19501
spec 19495 19453 19502
subst 19458 19460 19356 19493 19503
+ 19452 19340
+ 19455 19343
= 19506 19494
= 19343 1
* 19152 17
* 19035 112
= 19510 1
+ 7570 17241
+ 7532 17243
= 19513 1
+ 17 17241
+ 112 17243
= 19516 113
refl 19515
law 19518
subst 19517 17241 17231 17249 19519
+ 1 17243
= 19513 19521
refl 19512
law 19523
subst 19522 7570 17 19415 19524
subst 19514 19515 19453 19520 19525
* 19035 1
+ 55 17219
= 19527 19528
spec 19426 263 19427
spec 19529 17 19530
subst 19511 19512 19453 19526 19531
= 19343 17268
refl 19340
law 19534
subst 19533 394 19152 19201 19535
subst 19508 19509 19453 19532 19536
refl 19505
law 19538
subst 19507 19340 19453 19537 19539
+ 1 19343
= 19344 19541
= 19342 1
* 19035 17
* 19106 112
= 19545 1
+ 7570 13072
+ 7532 17904
= 19548 1
+ 17 13072
+ 112 17904
= 19551 113
refl 19550
law 19553
subst 19552 13072 17254 17909 19554
= 19548 19393
refl 19547
law 19557
subst 19556 7570 17 19415 19558
subst 19549 19550 19452 19555 19559
* 19106 1
+ 55 17218
= 19561 19562
spec 19426 471 19427
spec 19563 17 19564
subst 19546 19547 19452 19560 19565
= 19342 17268
refl 19339
law 19568
subst 19567 472 19035 19143 19569
subst 19543 19544 19452 19566 19570
refl 19341
law 19572
subst 19542 19339 19452 19571 19573
subst 19353 19505 19454 19540 19574
subst 19353 19454 19356 19504 19575
subst 19353 19356 19357 19451 19576
subst 19346 19012 310 19352 19577
* 1159 1
+ 19579 19336
= 19580 19344
= 1 19332
+ 471 394
= 19583 310
imp 16079 320
imp 13047 17019
imp 19586 89
imp 19587 89
imp 16085 19588
imp 19589 89
imp 19590 89
all 19591
imp 19592 89
imp 19593 89
all 19594
imp 19595 89
imp 19596 89
all 19597
imp 19598 89
imp 19599 89
all 19600
imp 19601 89
imp 16084 19602
imp 19603 89
imp 19585 19604
imp 19605 89
+ 310 472
= 19607 274
* 70 263
= 19609 112
imp 18336 19610
imp 2500 19611
imp 17335 19612
imp 19608 19613
imp 17370 19614
+ 274 1159
= 19616 291
= 614 127
imp 18464 19618
imp 15091 19619
imp 17430 19620
imp 19617 19621
imp 17404 19622
all 19623
+ 291 275
= 19625 1120
imp 18600 501
imp 1927 19627
imp 1892 19628
imp 19626 19629
imp 17477 19630
all 19631
all 19632
imp 499 1929
imp 2954 19634
imp 13047 19635
imp 16085 19636
imp 17562 19637
all 19638
all 19639
all 19640
imp 17575 320
imp 9036 1933
imp 19643 89
imp 19644 89
imp 879 19645
imp 19646 89
imp 19647 89
imp 17582 19648
imp 19649 89
imp 19650 89
all 19651
imp 19652 89
imp 19653 89
all 19654
imp 19655 89
imp 19656 89
all 19657
imp 19658 89
imp 19659 89
all 19660
imp 19661 89
imp 17581 19662
imp 19663 89
imp 19642 19664
imp 19665 89
imp 463 2182
imp 11840 19667
imp 17346 19668
imp 19666 19669
all 19670
all 19671
all 19672
all 19673
= 8939 471
imp 19675 89
all 19676
imp 19677 89
imp 19678 320
= 1859 435
imp 19680 89
all 19681
imp 19682 89
= 1864 312
imp 8969 1936
imp 19685 89
imp 19686 89
imp 19684 19687
imp 19688 89
imp 19689 89
all 19690
imp 19691 89
imp 19692 89
all 19693
imp 19694 89
imp 19695 89
all 19696
imp 19697 89
imp 19698 89
all 19699
imp 19700 89
imp 19683 19701
imp 19702 89
imp 19679 19703
imp 19704 89
= 1790 299
imp 2910 2183
imp 19706 19707
imp 19705 19708
all 19709
all 19710
all 19711
all 19712
all 19713
spec 2192 310 4630
spec 19714 471 19715
spec 19674 127 19716
spec 19641 394 19717
spec 19633 17 19718
spec 19624 5 19719
spec 19615 18202 19720
mp 19606 19721 4630
= 19607 1
subst 19348 19012 19020 19147 19145
= 19607 2937
refl 19583
law 19726
subst 19725 394 19152 19201 19727
subst 19723 19156 19020 19171 19728
subst 19723 19020 19012 19724 19729
subst 19723 19012 310 4630 19730
mp 19584 19722 19731
mp 2500 19732 4630
mp 2524 19733 4630
mp 18231 19734 19319
refl 19325
law 19736
subst 19582 19325 17 19735 19737
* 472 1
+ 19342 19739
= 19740 19344
= 1 19335
= 19012 310
imp 16113 331
imp 16140 505
imp 19745 89
imp 19746 89
imp 13047 19747
imp 19748 89
imp 19749 89
imp 16116 19750
imp 19751 89
imp 19752 89
all 19753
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
imp 13142 19764
imp 19765 89
imp 19744 19766
imp 19767 89
= 8744 275
imp 19769 89
all 19770
imp 19771 89
imp 19772 320
= 18350 837
imp 18375 1933
imp 19775 89
imp 19776 89
imp 11840 19777
imp 19778 89
imp 19779 89
imp 19774 19780
imp 19781 89
imp 19782 89
all 19783
imp 19784 89
imp 19785 89
all 19786
imp 19787 89
imp 19788 89
all 19789
imp 19790 89
imp 19791 89
all 19792
imp 19793 89
imp 13017 19794
imp 19795 89
imp 19773 19796
imp 19797 89
= 19014 274
* 18337 127
= 19800 112
imp 17515 19801
imp 18281 19802
imp 17335 19803
imp 19799 19804
imp 19798 19805
= 2869 1799
imp 19807 89
all 19808
imp 19809 89
imp 19810 11685
= 18477 299
imp 18537 13114
imp 19813 89
imp 19814 89
imp 2910 19815
imp 19816 89
imp 19817 89
imp 19812 19818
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
imp 19829 89
all 19830
imp 19831 89
imp 12914 19832
imp 19833 89
imp 19811 19834
imp 19835 89
+ 275 310
= 19837 291
= 2243 127
imp 17172 19839
imp 15379 19840
imp 17430 19841
imp 19838 19842
imp 19836 19843
all 19844
= 3368 2215
imp 19846 89
all 19847
imp 19848 89
imp 19849 12982
= 2869 333
imp 19851 89
all 19852
imp 19853 89
= 18612 435
imp 18672 12989
imp 19856 89
imp 19857 89
imp 3398 19858
imp 19859 89
imp 19860 89
imp 19855 19861
imp 19862 89
imp 19863 89
all 19864
imp 19865 89
imp 19866 89
all 19867
imp 19868 89
imp 19869 89
all 19870
imp 19871 89
imp 19872 89
all 19873
imp 19874 89
imp 19854 19875
imp 19876 89
imp 19850 19877
imp 19878 89
+ 1799 274
= 19880 1120
imp 19226 615
imp 16011 19882
imp 1892 19883
imp 19881 19884
imp 19879 19885
all 19886
all 19887
= 9476 550
imp 19889 89
all 19890
imp 19891 89
imp 19892 12977
= 3368 837
imp 19894 89
all 19895
imp 19896 89
= 18722 667
imp 18782 17453
imp 19899 89
imp 19900 89
imp 9506 19901
imp 19902 89
imp 19903 89
imp 19898 19904
imp 19905 89
imp 19906 89
all 19907
imp 19908 89
imp 19909 89
all 19910
imp 19911 89
imp 19912 89
all 19913
imp 19914 89
imp 19915 89
all 19916
imp 19917 89
imp 19897 19918
imp 19919 89
imp 19893 19920
imp 19921 89
imp 499 501
imp 16140 19923
imp 13047 19924
imp 16116 19925
imp 19922 19926
all 19927
all 19928
all 19929
= 849 1900
imp 19931 89
all 19932
imp 19933 89
imp 19934 320
= 9476 299
imp 19936 89
all 19937
imp 19938 89
= 18832 425
imp 879 18895
imp 19941 89
imp 19942 89
imp 19940 19943
imp 19944 89
imp 19945 89
all 19946
imp 19947 89
imp 19948 89
all 19949
imp 19950 89
imp 19951 89
all 19952
imp 19953 89
imp 19954 89
all 19955
imp 19956 89
imp 19939 19957
imp 19958 89
imp 19935 19959
imp 19960 89
imp 18375 2182
imp 11840 19962
imp 19774 19963
imp 19961 19964
all 19965
all 19966
all 19967
all 19968
spec 19714 472 19715
spec 19969 112 19970
spec 19930 263 19971
spec 19888 17 19972
spec 19845 473 19973
spec 19806 1 19974
mp 19768 19975 4630
mp 19743 19976 4630
mp 2500 19977 4630
mp 18256 19978 19289
mp 17134 19979 4630
refl 19328
law 19981
subst 19742 19328 17 19980 19982
subst 19741 17 19328 19983 19573
subst 19581 17 19325 19738 19984
subst 19338 19341 18205 19578 19985
* 1 14523
* 5 2811
* 1 19988
* 263 471
* 112 19990
* 5 19991
* 1 19992
* 5 13502
* 1 19994
* 1 14464
* 127 263
* 5 19997
* 1 19998
* 127 19990
* 5 20000
* 1 20001
* 5 13610
* 1 20003
+ 20002 20004
+ 19999 20005
+ 19996 20006
+ 19995 20007
+ 19993 20008
+ 19989 20009
+ 19987 20010
= 1 19337
+ 19993 19995
+ 19989 20013
+ 19987 20014
+ 20007 20015
* 17 19990
* 5 20017
* 471 310
* 263 20019
* 17 20020
* 5 20021
* 17 13644
* 5 20023
+ 20022 20024
+ 20018 20025
+ 17232 20026
* 5 13706
* 17 13610
* 5 20029
* 127 20019
* 17 20031
* 5 20032
* 127 310
* 17 20034
* 5 20035
+ 20033 20036
+ 20030 20037
+ 20028 20038
+ 20027 20039
= 20040 1
+ 19995 20006
+ 19993 20042
+ 19989 20043
+ 19987 20044
+ 19996 20045
+ 20036 20026
+ 20033 20047
+ 20030 20048
+ 20028 20049
+ 17232 20050
= 20051 1
+ 19996 20044
+ 19987 20053
+ 17232 20049
+ 20028 20055
+ 20028 1
= 20056 20057
= 20055 1
+ 19996 20043
+ 19989 20060
+ 17232 20048
+ 20030 20062
+ 20030 1
= 20063 20064
= 20062 1
+ 19996 20042
+ 19993 20067
+ 17232 20047
+ 20033 20069
+ 20033 1
= 20070 20071
+ 20036 1
+ 17232 20073
+ 17232 1
+ 20036 20075
= 20074 20076
* 17 13502
+ 20078 8
+ 20078 1
+ 5 20080
= 20079 20081
all 20082
spec 34 19996 4630
spec 20083 19995 20084
spec 20077 20006 20085
refl 20068
law 20087
subst 20072 20067 20008 20086 20088
+ 17232 20071
+ 20033 20075
= 20090 20091
spec 20083 19993 20084
spec 20092 20042 20093
subst 20066 20068 20009 20089 20094
refl 20061
law 20096
subst 20065 20060 20009 20095 20097
+ 17232 20064
+ 20030 20075
= 20099 20100
spec 20083 19989 20084
spec 20101 20043 20102
subst 20059 20061 20010 20098 20103
refl 20054
law 20105
subst 20058 20053 20010 20104 20106
+ 17232 20057
+ 20028 20075
= 20108 20109
spec 20083 19987 20084
spec 20110 20044 20111
subst 20052 20054 20011 20107 20112
+ 20006 20015
+ 19996 20114
+ 20026 20039
+ 17232 20116
= 20117 20075
= 20116 1
+ 19995 20005
+ 19993 20120
+ 19989 20121
+ 19987 20122
+ 19999 20123
+ 20036 20025
+ 20033 20125
+ 20030 20126
+ 20028 20127
+ 20018 20128
= 20129 1
+ 19999 20122
+ 19987 20131
+ 20018 20127
+ 20028 20133
= 20134 20057
= 20133 1
+ 19999 20121
+ 19989 20137
+ 20018 20126
+ 20030 20139
= 20140 20064
= 20139 1
+ 19999 20120
+ 19993 20143
+ 20018 20125
+ 20033 20145
= 20146 20071
+ 20018 20073
+ 20018 1
+ 20036 20149
= 20148 20150
* 112 20019
* 17 20152
+ 20153 8
+ 20153 1
+ 5 20155
= 20154 20156
all 20157
spec 34 19999 4630
spec 20158 19995 20159
spec 20151 20005 20160
refl 20144
law 20162
subst 20147 20143 20042 20161 20163
+ 20018 20071
+ 20033 20149
= 20165 20166
spec 20158 19993 20159
spec 20167 20120 20168
subst 20142 20144 20043 20164 20169
refl 20138
law 20171
subst 20141 20137 20043 20170 20172
+ 20018 20064
+ 20030 20149
= 20174 20175
spec 20158 19989 20159
spec 20176 20121 20177
subst 20136 20138 20044 20173 20178
refl 20132
law 20180
subst 20135 20131 20044 20179 20181
+ 20018 20057
+ 20028 20149
= 20183 20184
spec 20158 19987 20159
spec 20185 20122 20186
subst 20130 20132 20045 20182 20187
+ 20005 20015
+ 19999 20189
+ 20025 20039
+ 20018 20191
= 20192 20149
= 20191 1
+ 19995 20004
+ 19993 20195
+ 19989 20196
+ 19987 20197
+ 20002 20198
+ 20036 20024
+ 20033 20200
+ 20030 20201
+ 20028 20202
+ 20022 20203
= 20204 1
+ 20002 20197
+ 19987 20206
+ 20022 20202
+ 20028 20208
= 20209 20057
= 20208 1
+ 20002 20196
+ 19989 20212
+ 20022 20201
+ 20030 20214
= 20215 20064
= 20214 1
+ 20002 20195
+ 19993 20218
+ 20022 20200
+ 20033 20220
= 20221 20071
+ 20022 20073
+ 20022 1
+ 20036 20224
= 20223 20225
* 310 274
* 471 20227
* 112 20228
* 17 20229
+ 20230 8
+ 20230 1
+ 5 20232
= 20231 20233
all 20234
spec 34 20002 4630
spec 20235 19995 20236
spec 20226 20004 20237
refl 20219
law 20239
subst 20222 20218 20120 20238 20240
+ 20022 20071
+ 20033 20224
= 20242 20243
spec 20235 19993 20236
spec 20244 20195 20245
subst 20217 20219 20121 20241 20246
refl 20213
law 20248
subst 20216 20212 20121 20247 20249
+ 20022 20064
+ 20030 20224
= 20251 20252
spec 20235 19989 20236
spec 20253 20196 20254
subst 20211 20213 20122 20250 20255
refl 20207
law 20257
subst 20210 20206 20122 20256 20258
+ 20022 20057
+ 20028 20224
= 20260 20261
spec 20235 19987 20236
spec 20262 20197 20263
subst 20205 20207 20123 20259 20264
+ 20004 20015
+ 20002 20266
+ 20024 20039
+ 20022 20268
= 20269 20224
= 20268 1
+ 20004 20014
+ 19987 20272
+ 20024 20038
+ 20028 20274
= 20275 20057
= 20274 1
+ 20004 20013
+ 19989 20278
+ 20024 20037
+ 20030 20280
= 20281 20064
= 20280 1
+ 20004 19995
+ 19993 20284
+ 20024 20036
+ 20033 20286
= 20287 20071
+ 20024 1
+ 1 20024
= 20289 20290
spec 15 20004 4630
spec 20291 19995 20292
refl 20285
law 20294
subst 20288 20284 20195 20293 20295
+ 20024 20071
+ 20033 20289
= 20297 20298
* 112 13728
* 17 20300
+ 20301 8
+ 20301 1
+ 5 20303
= 20302 20304
all 20305
spec 34 20004 4630
spec 20306 19993 20307
spec 20299 19995 20308
subst 20283 20285 20196 20296 20309
refl 20279
law 20311
subst 20282 20278 20196 20310 20312
+ 20024 20064
+ 20030 20289
= 20314 20315
spec 20306 19989 20307
spec 20316 20013 20317
subst 20277 20279 20197 20313 20318
refl 20273
law 20320
subst 20276 20272 20197 20319 20321
+ 20024 20057
+ 20028 20289
= 20323 20324
spec 20306 19987 20307
spec 20325 20014 20326
subst 20271 20273 20198 20322 20327
refl 20267
law 20329
subst 20270 20266 20198 20328 20330
+ 20025 1
+ 20022 20289
= 20332 20333
+ 20230 5
+ 20335 1
= 20336 20231
all 20337
spec 23 20002 4630
spec 20338 20004 20339
spec 20334 20015 20340
subst 20194 20267 20199 20331 20341
subst 20194 20199 20123 20265 20342
refl 20190
law 20344
subst 20193 20189 20123 20343 20345
+ 20026 1
+ 20018 20332
= 20347 20348
+ 20153 5
+ 20350 1
= 20351 20154
all 20352
spec 23 19999 4630
spec 20353 20005 20354
spec 20349 20015 20355
subst 20119 20190 20124 20346 20356
subst 20119 20124 20045 20188 20357
refl 20115
law 20359
subst 20118 20114 20045 20358 20360
+ 20027 1
+ 17232 20347
= 20362 20363
+ 20078 5
+ 20365 1
= 20366 20079
all 20367
spec 23 19996 4630
spec 20368 20006 20369
spec 20364 20015 20370
subst 20041 20115 20046 20361 20371
subst 20041 20046 20011 20113 20372
+ 20007 19329
+ 20027 19336
= 20375 20362
= 19336 1
+ 19987 19995
* 19152 20378
+ 20028 20036
* 19035 20380
= 20381 1
+ 19989 19993
+ 20378 20383
+ 20030 20033
+ 20380 20385
= 20386 1
+ 19995 20383
+ 19987 20388
+ 20036 20385
+ 20028 20390
= 20391 20057
= 20390 1
+ 19995 19993
+ 19989 20394
+ 20036 20033
+ 20030 20396
= 20397 20064
+ 1 20036
= 20073 20399
spec 15 19995 4630
spec 20400 19993 20401
refl 20395
law 20403
subst 20398 20394 20013 20402 20404
+ 20036 20064
+ 20030 20073
= 20406 20407
* 263 274
* 112 20409
* 17 20410
+ 20411 8
+ 20411 1
+ 5 20413
= 20412 20414
all 20415
spec 34 19995 4630
spec 20416 19989 20417
spec 20408 19993 20418
subst 20393 20395 20014 20405 20419
refl 20389
law 20421
subst 20392 20388 20014 20420 20422
+ 20380 1
+ 20028 20073
= 20424 20425
* 17 2811
+ 20427 5
+ 20428 1
+ 20427 8
= 20429 20430
all 20431
spec 23 19987 4630
spec 20432 19995 20433
spec 20426 20383 20434
subst 20387 20389 20015 20423 20435
* 51 20378
* 263 20378
+ 20437 20438
* 51 20380
* 471 20380
+ 20440 20441
= 20442 1
+ 20378 20438
+ 20380 20441
= 20445 20424
= 20441 1
* 263 19987
* 263 19995
+ 20448 20449
* 471 20028
* 471 20036
+ 20451 20452
= 20453 1
+ 19989 20449
+ 20030 20452
= 20456 20064
= 20452 1
* 263 19994
* 1 20459
* 471 20035
* 5 20461
= 20462 59
= 20461 1
* 263 13502
* 5 20465
* 471 20034
* 17 20467
= 20468 70
= 20467 1
* 2811 471
* 13610 1
* 127 17219
= 20472 20473
* 17265 1
* 263 59
= 20475 20476
all 20477
spec 86 112 4630
spec 20478 263 20479
spec 20474 471 20480
* 263 112
* 20482 471
* 471 127
* 20484 310
= 20485 17893
spec 17247 112 17248
refl 20483
law 20488
subst 20486 20482 2811 20487 20489
= 1 20485
* 20484 1
* 127 1
* 471 20493
= 20492 20494
spec 17282 112 17283
spec 20495 471 20496
subst 20491 20483 20465 20497 20489
subst 20470 20483 20471 20490 20498
subst 20470 20471 19991 20481 20499
refl 20466
law 20501
subst 20469 20465 19991 20500 20502
* 2747 13502
spec 17257 13502 17263
* 17265 13502
* 13072 20034
* 1 20034
= 20507 20508
refl 20506
law 20510
subst 20509 17265 2747 17270 20511
= 1 20507
spec 17277 13502 17284
subst 20513 20506 20459 20514 20511
subst 20464 20506 20504 20512 20515
subst 20464 20504 20466 20505 20516
subst 20464 20466 19992 20503 20517
refl 20460
law 20519
subst 20463 20459 19992 20518 20520
* 1 263
* 20522 19994
* 13409 1
* 5 17219
= 20524 20525
spec 86 1 4630
spec 85 263 20527
spec 20526 19994 20528
* 263 1
* 20530 19994
* 17920 20035
* 1 20035
= 20532 20533
spec 17247 1 17248
refl 20531
law 20536
subst 20534 20530 20522 20535 20537
= 1 20532
* 17920 1
* 471 59
= 20540 20541
spec 17282 1 17283
spec 20542 19994 20543
subst 20539 20531 20449 20544 20537
subst 20458 20531 20523 20538 20545
subst 20458 20523 20460 20529 20546
subst 20458 20460 19993 20521 20547
refl 20455
law 20549
subst 20457 20449 19993 20548 20550
+ 1 20452
= 20453 20552
= 20451 1
* 263 14523
* 1 20555
* 471 13706
* 5 20557
= 20558 59
= 20557 1
* 5 20482
* 17 20484
= 20562 70
refl 20561
law 20564
subst 20563 20482 2811 20487 20565
* 2747 112
spec 17257 112 17263
* 17265 112
* 13072 127
* 1 127
= 20570 20571
refl 20569
law 20573
subst 20572 17265 2747 17270 20574
= 1 20570
spec 17277 112 17284
subst 20576 20569 20555 20577 20574
subst 20560 20569 20567 20575 20578
subst 20560 20567 20561 20568 20579
subst 20560 20561 19988 20566 20580
refl 20556
law 20582
subst 20559 20555 19988 20581 20583
* 20522 14523
spec 20526 14523 20528
* 20530 14523
* 17920 13706
* 1 13706
= 20588 20589
refl 20587
law 20591
subst 20590 20530 20522 20535 20592
= 1 20588
spec 20542 14523 20543
subst 20594 20587 20448 20595 20592
subst 20554 20587 20585 20593 20596
subst 20554 20585 20556 20586 20597
subst 20554 20556 19989 20584 20598
refl 20450
law 20600
subst 20553 20448 19989 20599 20601
subst 20454 20455 20383 20551 20602
* 471 20057
+ 20451 17219
= 20604 20605
* 310 8
+ 17278 17218
= 20607 20608
all 20609
spec 74 263 4630
spec 20610 19987 20611
spec 20606 19995 20612
subst 20447 20450 20383 20603 20613
refl 20444
law 20615
subst 20446 20438 20383 20614 20616
+ 1 20441
= 20442 20618
= 20440 1
* 51 19987
* 51 19995
+ 20621 20622
* 51 20028
* 51 20036
+ 20624 20625
= 20626 1
+ 19987 20622
+ 20028 20625
= 20629 20057
spec 56 19995 4630
refl 20628
law 20632
subst 20630 20622 19995 20631 20633
+ 1 20625
= 20626 20635
spec 56 19987 4630
refl 20623
law 20638
subst 20636 20621 19987 20637 20639
subst 20627 20628 20378 20634 20640
* 51 20057
+ 20624 55
= 20642 20643
* 51 8
+ 237 55
= 20645 20646
all 20647
spec 74 51 4630
spec 20648 19987 20649
spec 20644 19995 20650
subst 20620 20623 20378 20641 20651
refl 20439
law 20653
subst 20619 20437 20378 20652 20654
subst 20443 20444 20384 20617 20655
spec 19529 20378 19530
subst 20382 20439 20384 20656 20657
subst 20382 20384 20015 20436 20658
* 19152 19328
* 19035 19335
= 20661 19527
= 19335 1
* 1 13409
+ 64 20664
* 20665 112
* 5 17914
+ 17236 20667
* 20668 127
= 20669 1
* 64 112
* 20664 112
+ 20671 20672
* 17236 127
* 20667 127
+ 20674 20675
= 20676 1
+ 19987 20672
+ 20028 20675
= 20679 20057
= 20675 1
* 13409 112
* 1 20682
* 17914 127
* 5 20684
= 20685 59
= 20684 1
* 5 17243
* 310 127
* 17 20689
= 20690 70
spec 17907 112 17908
refl 20688
law 20693
subst 20691 17243 13502 20692 20694
spec 17917 112 17918
subst 20687 20688 19994 20695 20696
refl 20683
law 20698
subst 20686 20682 19994 20697 20699
* 20667 1
* 5 17915
= 20701 20702
spec 85 13409 20527
spec 20703 112 20704
subst 20681 20683 19995 20700 20705
refl 20678
law 20707
subst 20680 20672 19995 20706 20708
+ 1 20675
= 20676 20710
* 17236 1
* 5 70
= 20712 20713
spec 85 5 20527
spec 20714 112 20715
refl 20673
law 20717
subst 20711 20671 19987 20716 20718
subst 20677 20678 20378 20709 20719
* 20668 1
+ 20712 20701
= 20721 20722
+ 17238 5
* 20724 1
+ 17300 59
= 20725 20726
all 20727
spec 80 64 4630
spec 20728 20664 20729
spec 20723 112 20730
subst 20670 20673 20378 20720 20731
= 19335 20571
= 19334 1
+ 5 13409
* 20735 1
+ 17 17914
* 20737 5
= 20738 1
+ 59 20524
* 17914 5
+ 69 20741
= 20742 1
+ 64 20524
+ 17236 20741
+ 17236 1
= 20745 20746
= 20741 1
* 5 17246
* 17 2778
= 20750 1
* 64 471
spec 20714 471 20715
* 69 310
= 20754 17893
= 70 13486
spec 66 5 4630
spec 20756 1 20757
refl 614
law 20759
subst 20755 59 64 20758 20760
= 1 20754
spec 17261 1 17262
spec 84 471 20763
subst 20762 614 20749 20764 20760
subst 20751 614 20752 20761 20765
subst 20751 20752 20664 20753 20766
* 17 17278
= 20768 70
spec 17907 1 17908
refl 20525
law 20771
subst 20769 17219 17246 20770 20772
spec 17917 1 17918
subst 20748 20525 20749 20773 20774
subst 20748 20749 20664 20767 20775
refl 20744
law 20777
subst 20747 20524 20664 20776 20778
+ 1 20741
= 20742 20780
refl 20740
law 20782
subst 20781 59 64 20758 20783
subst 20743 20744 20665 20779 20784
* 20737 1
+ 70 17915
= 20786 20787
* 135 1
+ 1255 59
= 20789 20790
all 20791
spec 80 5 4630
spec 20792 13409 20793
spec 20788 1 20794
subst 20739 20740 20665 20785 20795
= 19334 64
= 18205 1
* 19035 5
* 19106 17
= 20800 1
+ 237 17920
+ 7570 17922
= 20803 1
+ 5 17920
+ 17 17922
= 20806 25
refl 20805
law 20808
subst 20807 17920 13409 17925 20809
+ 1 17922
= 20803 20811
spec 56 5 4630
refl 20802
law 20814
subst 20812 237 5 20813 20815
subst 20804 20805 20735 20810 20816
spec 19563 5 19564
subst 20801 20802 20735 20817 20818
= 18205 13486
refl 473
law 20821
subst 20820 472 19035 19143 20822
subst 20798 20799 20735 20819 20823
refl 19327
law 20825
subst 20797 473 20735 20824 20826
subst 20734 20736 20665 20796 20827
subst 20733 19327 20665 20828 19982
subst 20663 20666 20378 20732 20829
refl 20660
law 20831
subst 20662 19328 20378 20830 20832
* 1 19335
= 19336 20834
refl 19329
law 20836
subst 20835 394 19152 19201 20837
subst 20377 20660 20379 20833 20838
subst 20377 20379 20015 20659 20839
refl 20374
law 20841
subst 20376 19329 20015 20840 20842
+ 1 19336
= 19337 20844
= 19333 1
+ 19996 19999
* 19035 20847
+ 17232 20018
* 19106 20849
= 20850 1
+ 20847 20005
+ 20849 1
+ 17232 20149
= 20853 20854
spec 20368 19999 20369
spec 20855 20005 20856
* 51 20847
* 471 20847
+ 20858 20859
* 51 20849
* 310 20849
+ 20861 20862
= 20863 1
+ 20847 20859
+ 20849 20862
= 20866 20853
= 20862 1
+ 20004 20002
spec 20291 20002 20292
* 471 19996
* 471 19999
+ 20871 20872
* 310 17232
* 310 20018
+ 20874 20875
= 20876 1
+ 20004 20872
+ 20024 20875
= 20879 20289
= 20875 1
* 471 19998
* 1 20882
* 310 20017
* 5 20884
= 20885 59
= 20884 1
* 471 19997
* 5 20888
* 310 19990
* 17 20890
= 20891 70
= 20890 1
* 127 13069
* 263 12942
= 20895 20530
spec 17907 263 17908
refl 20894
law 20898
subst 20896 13069 19990 20897 20899
* 13610 263
* 13644 1
* 263 17218
= 20902 20903
all 20542
spec 86 127 4630
spec 20905 471 20906
spec 20904 263 20907
* 20484 263
* 310 263
* 20910 471
= 20911 17246
spec 17907 127 17908
refl 20909
law 20914
subst 20912 20484 13610 20913 20915
= 1 20911
* 20910 1
* 310 20530
= 20918 20919
spec 17937 127 17938
spec 20920 263 20921
subst 20917 20909 20888 20922 20915
subst 20893 20909 20901 20916 20923
subst 20893 20901 20894 20908 20924
subst 20893 20894 20000 20900 20925
refl 20889
law 20927
subst 20892 20888 20000 20926 20928
* 13409 19997
spec 17917 19997 17918
* 17920 19997
* 17922 19990
* 1 19990
= 20933 20934
refl 20932
law 20936
subst 20935 17920 13409 17925 20937
= 1 20933
spec 17932 19997 17939
subst 20939 20932 20882 20940 20937
subst 20887 20932 20930 20938 20941
subst 20887 20930 20889 20931 20942
subst 20887 20889 20001 20929 20943
refl 20883
law 20945
subst 20886 20882 20001 20944 20946
* 17246 19998
* 2778 1
* 5 17218
= 20949 20950
spec 85 471 20527
spec 20951 19998 20952
* 17219 19998
* 17278 20017
* 1 20017
= 20955 20956
refl 20954
law 20958
subst 20957 17219 17246 20770 20959
= 1 20955
spec 17937 1 17938
spec 17281 19998 20962
subst 20961 20954 20872 20963 20959
subst 20881 20954 20948 20960 20964
subst 20881 20948 20883 20953 20965
subst 20881 20883 20002 20947 20966
refl 20878
law 20968
subst 20880 20872 20002 20967 20969
+ 1 20875
= 20876 20971
= 20874 1
* 471 14464
* 1 20974
* 310 17231
* 5 20976
= 20977 59
= 20976 1
* 5 20484
* 17 20910
= 20981 70
refl 20980
law 20983
subst 20982 20484 13610 20913 20984
* 13409 127
spec 17917 127 17918
* 17920 127
* 17922 263
= 20989 20522
refl 20988
law 20991
subst 20990 17920 13409 17925 20992
= 1 20989
spec 17932 127 17939
subst 20994 20988 20974 20995 20992
subst 20979 20988 20986 20993 20996
subst 20979 20986 20980 20987 20997
subst 20979 20980 20003 20985 20998
refl 20975
law 21000
subst 20978 20974 20003 20999 21001
* 17246 14464
spec 20951 14464 20952
* 17219 14464
* 17278 17231
* 1 17231
= 21006 21007
refl 21005
law 21009
subst 21008 17219 17246 20770 21010
= 1 21006
spec 17281 14464 20962
subst 21012 21005 20871 21013 21010
subst 20973 21005 21003 21011 21014
subst 20973 21003 20975 21004 21015
subst 20973 20975 20004 21002 21016
refl 20873
law 21018
subst 20972 20871 20004 21017 21019
subst 20877 20878 20869 20970 21020
* 310 20075
+ 20874 17218
= 21022 21023
* 274 8
* 274 1
+ 17933 21026
= 21025 21027
all 21028
spec 74 471 4630
spec 21029 19996 21030
spec 21024 19999 21031
subst 20868 20873 20869 21021 21032
subst 20868 20869 20005 20870 21033
refl 20865
law 21035
subst 20867 20859 20005 21034 21036
+ 1 20862
= 20863 21038
= 20861 1
* 51 19996
* 51 19999
+ 21041 21042
* 51 17232
* 51 20018
+ 21044 21045
= 21046 1
+ 19996 21042
+ 17232 21045
= 21049 20075
spec 56 19999 4630
refl 21048
law 21052
subst 21050 21042 19999 21051 21053
+ 1 21045
= 21046 21055
spec 56 19996 4630
refl 21043
law 21058
subst 21056 21041 19996 21057 21059
subst 21047 21048 20847 21054 21060
* 51 20075
+ 21044 55
= 21062 21063
spec 20648 19996 20649
spec 21064 19999 21065
subst 21040 21043 20847 21061 21066
refl 20860
law 21068
subst 21039 20858 20847 21067 21069
subst 20864 20865 20852 21037 21070
spec 19563 20847 19564
subst 20851 20860 20852 21071 21072
subst 20851 20852 20007 20857 21073
* 19035 19325
* 19106 19332
= 21076 19561
= 19332 1
* 1 2747
+ 64 21079
* 21080 127
+ 17236 17889
* 21082 263
= 21083 1
* 64 127
* 21079 127
+ 21085 21086
* 17889 263
+ 17299 21088
= 21089 1
+ 19996 21086
+ 17232 21088
= 21092 20075
= 21088 1
* 2747 127
* 1 21095
* 17254 263
* 5 21097
= 21098 59
= 21097 1
* 5 13173
* 17 13069
= 21102 70
spec 17247 127 17248
refl 21101
law 21105
subst 21103 13173 19997 21104 21106
spec 17257 127 17263
subst 21100 21101 19998 21107 21108
refl 21096
law 21110
subst 21099 21095 19998 21109 21111
* 17889 1
* 5 17255
= 21113 21114
spec 85 2747 20527
spec 21115 127 21116
subst 21094 21096 19999 21112 21117
refl 21091
law 21119
subst 21093 21086 19999 21118 21120
+ 1 21088
= 21089 21122
spec 20714 127 20715
refl 21087
law 21125
subst 21123 21085 19996 21124 21126
subst 21090 21091 20847 21121 21127
* 21082 1
+ 20712 21113
= 21129 21130
spec 20728 21079 20729
spec 21131 127 21132
subst 21084 21087 20847 21128 21133
= 19332 20522
= 19331 1
+ 1 20522
* 5 21137
* 17 20735
= 21139 1
* 5 20522
+ 59 21141
* 17 13409
+ 69 21143
= 21144 1
+ 64 21141
+ 17236 21143
= 21147 20746
= 21143 1
* 64 263
spec 20714 263 20715
= 17223 17246
refl 2243
law 21153
subst 21152 59 64 20758 21154
= 1 17223
spec 84 263 20763
subst 21156 2243 21141 21157 21154
subst 21149 2243 21150 21155 21158
subst 21149 21150 21079 21151 21159
refl 21146
law 21161
subst 21148 21141 21079 21160 21162
+ 1 21143
= 21144 21164
refl 21142
law 21166
subst 21165 59 64 20758 21167
subst 21145 21146 21080 21163 21168
* 112 8
+ 148 1255
= 21170 21171
all 21172
spec 74 5 4630
spec 21173 1 21174
spec 72 20522 21175
subst 21140 21142 21080 21169 21176
= 19331 70
= 473 1
* 19152 1
= 20799 1
+ 55 20530
= 20802 1
+ 1 20530
= 20805 8
refl 21184
law 21186
subst 21185 20530 20522 20535 21187
+ 1 17920
= 20802 21189
spec 56 1 4630
refl 21182
law 21192
subst 21190 55 1 21191 21193
subst 21183 21184 21137 21188 21194
spec 19529 1 19530
subst 21181 21182 21137 21195 21196
= 473 64
refl 18202
law 21199
subst 21198 394 19152 19201 21200
subst 21179 21180 21137 21197 21201
refl 19324
law 21203
subst 21178 18202 21137 21202 21204
subst 21136 21138 21080 21177 21205
subst 21135 19324 21080 21206 19737
subst 21078 21081 20847 21134 21207
refl 21075
law 21209
subst 21077 19325 20847 21208 21210
* 1 19332
= 19333 21212
refl 19326
law 21214
subst 21213 472 19035 19143 21215
subst 20846 21075 20848 21211 21216
subst 20846 20848 20007 21074 21217
refl 19330
law 21219
subst 20845 19326 20007 21218 21220
subst 19338 20374 20016 20843 21221
subst 19338 20016 20011 20373 21222
subst 20012 19330 20011 21223 21220
* 5 19990
* 1 21225
+ 21226 20664
+ 21079 21227
+ 64 21228
* 21229 3347
* 17 20019
* 5 21231
+ 21232 20667
+ 17889 21233
+ 17236 21234
* 21235 9889
= 21236 1
+ 19987 19996
+ 21238 20044
+ 20028 17232
+ 21240 20049
= 21241 1
+ 21240 1
= 21243 20109
spec 20432 19996 20433
spec 21244 20044 21245
subst 21242 20054 20011 20107 21246
* 64 3347
* 21228 3347
+ 21248 21249
* 17236 9889
* 21234 9889
+ 21251 21252
= 21253 1
+ 21238 21249
+ 21240 21252
= 21256 21243
= 21252 1
+ 19989 19999
+ 21259 20121
+ 20030 20018
+ 21261 20126
= 21262 1
+ 21261 1
= 21264 20175
* 112 13644
* 17 21266
+ 21267 5
+ 21268 1
+ 21267 8
= 21269 21270
all 21271
spec 23 19989 4630
spec 21272 19999 21273
spec 21265 20121 21274
subst 21263 20138 20044 20173 21275
* 21079 3347
* 21227 3347
+ 21277 21278
* 17889 9889
* 21233 9889
+ 21280 21281
= 21282 1
+ 21259 21278
+ 21261 21281
= 21285 21264
= 21281 1
+ 19993 20002
+ 21288 20195
+ 20033 20022
+ 21290 20200
= 21291 1
+ 21290 1
= 21293 20243
* 263 20227
* 112 21295
* 17 21296
+ 21297 5
+ 21298 1
+ 21297 8
= 21299 21300
all 21301
spec 23 19993 4630
spec 21302 20002 21303
spec 21294 20195 21304
subst 21292 20219 20121 20241 21305
* 21226 3347
* 20664 3347
+ 21307 21308
* 21232 9889
* 20667 9889
+ 21310 21311
= 21312 1
+ 21288 21308
+ 21290 21311
= 21315 21293
= 21311 1
* 20664 127
+ 20672 21318
* 20667 263
+ 20675 21320
= 21321 1
+ 19995 21318
+ 20036 21320
= 21324 20073
= 21320 1
* 1 20986
* 17914 263
* 5 21328
= 21329 59
= 21328 1
subst 21331 20980 20003 20985 20987
refl 21327
law 21333
subst 21330 20986 20003 21332 21334
spec 20703 127 20704
subst 21326 21327 20004 21335 21336
refl 21323
law 21338
subst 21325 21318 20004 21337 21339
+ 1 21320
= 21321 21341
refl 21319
law 21343
subst 21342 20672 19995 20706 21344
subst 21322 21323 20195 21340 21345
* 20667 128
+ 20675 20701
= 21347 21348
* 112 274
* 17 21350
* 21351 8
* 21351 5
* 21351 1
+ 21353 21354
= 21352 21355
all 21356
spec 74 20664 4630
spec 21357 112 21358
spec 21349 127 21359
subst 21317 21319 20195 21346 21360
refl 21314
law 21362
subst 21316 21308 20195 21361 21363
+ 1 21311
= 21312 21365
= 21310 1
* 21226 112
* 21226 127
+ 21368 21369
* 21232 127
* 21232 263
+ 21371 21372
= 21373 1
+ 19993 21369
+ 20033 21372
= 21376 20071
= 21372 1
* 21225 127
* 1 21379
* 21231 263
* 5 21381
= 21382 59
= 21381 1
* 19990 127
* 5 21385
* 20019 263
* 17 21387
= 21388 70
= 21387 1
* 263 13610
* 471 13644
= 21392 1
* 19997 471
* 19990 1
* 263 17219
= 21395 21396
spec 20905 263 20906
spec 21397 471 21398
* 13173 471
* 13069 310
= 21401 17893
refl 21400
law 21403
subst 21402 13173 19997 21104 21404
= 1 21401
* 13069 1
* 471 20530
= 21407 21408
spec 17282 127 17283
spec 21409 471 21410
subst 21406 21400 21391 21411 21404
subst 21393 21400 21394 21405 21412
subst 21393 21394 20000 21399 21413
* 263 20484
* 471 20910
= 21416 17219
refl 21415
law 21418
subst 21417 20484 13610 20913 21419
* 20019 1
* 471 17218
= 21421 21422
spec 17282 471 17283
spec 21423 127 21424
subst 21390 21415 21391 21420 21425
subst 21390 21391 20000 21414 21426
refl 21386
law 21428
subst 21389 21385 20000 21427 21429
* 21231 1
* 17 21421
= 21431 21432
spec 17261 19990 17262
spec 21433 127 21434
subst 21384 21386 20001 21430 21435
refl 21380
law 21437
subst 21383 21379 20001 21436 21438
* 21232 1
* 5 21431
= 21440 21441
spec 85 21225 20527
spec 21442 127 21443
subst 21378 21380 20002 21439 21444
refl 21375
law 21446
subst 21377 21369 20002 21445 21447
+ 1 21372
= 21373 21449
= 21371 1
* 21225 112
* 1 21452
* 21231 127
* 5 21454
= 21455 59
= 21454 1
* 19990 112
* 5 21458
* 20019 127
* 17 21460
= 21461 70
= 21460 1
* 263 17243
* 471 20689
= 21465 17219
refl 21464
law 21467
subst 21466 17243 13502 20692 21468
spec 21423 112 21424
subst 21463 21464 20465 21469 21470
subst 21463 20465 19991 20500 21471
refl 21459
law 21473
subst 21462 21458 19991 21472 21474
spec 21433 112 21434
subst 21457 21459 19992 21475 21476
refl 21453
law 21478
subst 21456 21452 19992 21477 21479
spec 21442 112 21443
subst 21451 21453 19993 21480 21481
refl 21370
law 21483
subst 21450 21368 19993 21482 21484
subst 21374 21375 21288 21448 21485
* 21232 128
+ 21371 21440
= 21487 21488
* 112 20227
* 17 21490
* 21491 8
* 21491 5
* 21491 1
+ 21493 21494
= 21492 21495
all 21496
spec 74 21226 4630
spec 21497 112 21498
spec 21489 127 21499
subst 21367 21370 21288 21486 21500
refl 21309
law 21502
subst 21366 21307 21288 21501 21503
subst 21313 21314 21289 21364 21504
* 21233 1
+ 21440 20701
= 21506 21507
+ 21491 5
* 21509 1
+ 21494 59
= 21510 21511
all 21512
spec 80 21226 4630
spec 21513 20664 21514
spec 21508 3347 21515
subst 21287 21309 21289 21505 21516
subst 21287 21289 20121 21306 21517
refl 21284
law 21519
subst 21286 21278 20121 21518 21520
+ 1 21281
= 21282 21522
= 21280 1
* 21079 112
+ 21525 21086
* 17889 127
+ 21527 21088
= 21528 1
+ 19989 21086
+ 20030 21088
= 21531 20064
refl 21530
law 21533
subst 21532 21086 19999 21118 21534
= 21528 21122
= 21527 1
* 1 20567
* 17254 127
* 5 21539
= 21540 59
= 21539 1
subst 21542 20561 19988 20566 20568
refl 21538
law 21544
subst 21541 20567 19988 21543 21545
spec 21115 112 21116
subst 21537 21538 19989 21546 21547
refl 21526
law 21549
subst 21536 21525 19989 21548 21550
subst 21529 21530 21259 21535 21551
* 17889 128
+ 21527 21113
= 21553 21554
* 17 13563
* 21556 8
* 21556 5
* 21556 1
+ 21558 21559
= 21557 21560
all 21561
spec 74 21079 4630
spec 21562 112 21563
spec 21555 127 21564
subst 21524 21526 21259 21552 21565
refl 21279
law 21567
subst 21523 21277 21259 21566 21568
subst 21283 21284 21260 21521 21569
* 21234 1
+ 21113 21506
= 21571 21572
+ 21556 5
* 21574 1
+ 21559 59
= 21575 21576
all 21577
spec 80 21079 4630
spec 21578 21227 21579
spec 21573 3347 21580
subst 21258 21279 21260 21570 21581
subst 21258 21260 20044 21276 21582
refl 21255
law 21584
subst 21257 21249 20044 21583 21585
+ 1 21252
= 21253 21587
= 21251 1
+ 20671 21085
+ 20674 17299
= 21591 1
+ 19987 21085
+ 20028 17299
= 21594 20057
refl 21593
law 21596
subst 21595 21085 19996 21124 21597
+ 1 17299
= 21591 21599
refl 21590
law 21601
subst 21600 20671 19987 20716 21602
subst 21592 21593 21238 21598 21603
* 17236 128
+ 20674 20712
= 21605 21606
* 17238 8
* 17238 5
+ 21609 17300
= 21608 21610
all 21611
spec 74 64 4630
spec 21612 112 21613
spec 21607 127 21614
subst 21589 21590 21238 21604 21615
refl 21250
law 21617
subst 21588 21248 21238 21616 21618
subst 21254 21255 21239 21586 21619
* 21235 1
+ 20712 21571
= 21621 21622
spec 20728 21228 20729
spec 21623 3347 21624
subst 21237 21250 21239 21620 21625
subst 21237 21239 20011 21247 21626
* 21229 1118
* 21235 2390
= 21629 21621
+ 1 263
= 12001 21631
spec 15 127 4630
spec 21632 112 21633
refl 21628
law 21635
subst 21630 1118 3347 21634 21636
* 1 2390
= 19322 21638
= 19321 1
* 20735 21137
* 20737 20735
= 21642 1
+ 21080 21227
+ 21082 1
+ 17889 1
+ 17236 21646
= 21645 21647
+ 20724 1
+ 17238 8
= 21649 21650
all 21651
spec 23 64 4630
spec 21652 21079 21653
spec 21648 21227 21654
* 13409 21137
+ 21138 21656
* 17914 20735
+ 21139 21658
= 21659 1
+ 21080 21656
+ 21082 21658
= 21662 21645
= 21658 1
+ 20664 21226
+ 20667 1
+ 1 20667
= 21666 21667
spec 15 20664 4630
spec 21668 21226 21669
* 13409 20522
+ 20524 21671
* 17914 13409
+ 20741 21673
= 21674 1
+ 20664 21671
+ 20667 21673
= 21677 21666
= 21673 1
* 5 20934
* 5 20019
* 17 21681
= 21682 1
* 64 19990
spec 20714 19990 20715
* 59 19990
* 69 20019
* 1 20019
= 21687 21688
refl 21686
law 21690
subst 21689 59 64 20758 21691
= 1 21687
spec 84 19990 20763
subst 21693 21686 21680 21694 21691
subst 21683 21686 21684 21692 21695
subst 21683 21684 21226 21685 21696
* 471 20522
* 5 21698
* 310 13409
* 17 21700
= 21701 70
= 21700 1
* 1 13069
* 5 12942
= 21705 59
refl 21704
law 21707
subst 21706 13069 19990 20897 21708
* 17246 263
spec 20951 263 20952
* 17219 263
* 17278 471
= 21713 17246
refl 21712
law 21715
subst 21714 17219 17246 20770 21716
= 1 21713
spec 17281 263 20962
subst 21718 21712 21698 21719 21716
subst 21703 21712 21710 21717 21720
subst 21703 21710 21704 21711 21721
subst 21703 21704 20934 21709 21722
refl 21699
law 21724
subst 21702 21698 20934 21723 21725
spec 17917 20522 17918
subst 21679 21699 21680 21726 21727
subst 21679 21680 21226 21697 21728
refl 21676
law 21730
subst 21678 21671 21226 21729 21731
+ 1 21673
= 21674 21733
refl 21672
law 21735
subst 21734 20524 20664 20776 21736
subst 21675 21676 21665 21732 21737
* 17914 8
+ 20741 17915
= 21739 21740
* 21350 8
* 21350 5
* 21350 1
+ 21743 21744
= 21742 21745
all 21746
spec 74 13409 4630
spec 21747 1 21748
spec 21741 20522 21749
subst 21664 21672 21665 21738 21750
subst 21664 21665 21227 21670 21751
refl 21661
law 21753
subst 21663 21656 21227 21752 21754
+ 1 21658
= 21659 21756
refl 21657
law 21758
subst 21757 21138 21080 21177 21759
subst 21660 21661 21644 21755 21760
spec 20788 21137 20794
subst 21643 21657 21644 21761 21762
subst 21643 21644 21229 21655 21763
* 20735 18202
* 20737 473
= 21766 20786
refl 21765
law 21768
subst 21767 18202 21137 21202 21769
* 1 473
= 19321 21771
refl 18203
law 21773
subst 21772 473 20735 20824 21774
subst 21640 21765 21641 21770 21775
subst 21640 21641 21229 21764 21776
refl 18204
law 21778
subst 21639 18203 21229 21777 21779
subst 19323 21628 21230 21637 21780
subst 19323 21230 20011 21627 21781
subst 19323 20011 19330 21224 21782
subst 19323 19330 18205 19986 21783
mp 18206 19320 21784
mp 18201 4630 21785
intro 21786
gen 21787
mp 17136 17137 21788
intro 21789
dne 21790
mp 18170 4630 21791
intro 21792
gen 21793
mp 17136 17137 21794
intro 21795
dne 21796
mp 18138 4630 21797
intro 21798
gen 21799
mp 17136 17137 21800
intro 21801
dne 21802
intro 21803
intro 21804
intro 21805
gen 21806
gen 21807
gen 21808
gen 21809
gen 21810
mp 2428 18113 21811
intro 21812
mp 1954 4630 4630
intro 21814
intro 21815
mp 1956 4630 21816
intro 21817
dne 21818
spec 1861 112 4630
mp 1791 21820 4630
intro 21821
mp 1863 21819 21822
= 17228 112
= 17229 127
* 13272 310
= 21826 263
* 13173 274
= 21828 471
* 13069 291
= 21830 1
= 8744 996
imp 21832 89
all 21833
imp 21834 89
+ 1001 291
= 17 21836
imp 21837 89
all 21838
imp 21839 89
imp 21840 89
imp 21835 21841
imp 21842 89
imp 21843 89
imp 1868 21844
imp 21845 89
imp 21846 89
imp 350 21847
imp 21848 89
imp 21849 89
all 21850
imp 21851 89
imp 21852 89
all 21853
imp 21854 89
= 2869 438
imp 21856 89
all 21857
imp 21858 89
+ 443 1120
= 17 21860
imp 21861 89
all 21862
imp 21863 89
imp 21864 89
imp 21859 21865
imp 21866 89
imp 21867 89
imp 432 21868
imp 21869 89
imp 21870 89
imp 350 21871
imp 21872 89
imp 21873 89
all 21874
imp 21875 89
imp 21876 89
all 21877
imp 21878 89
imp 6114 89
imp 432 21880
imp 21881 89
imp 21882 89
imp 350 21883
imp 21884 89
imp 21885 89
all 21886
imp 21887 89
imp 21888 89
all 21889
imp 21890 89
imp 21891 14235
imp 21879 21892
imp 7435 89
imp 3434 21894
imp 21895 89
imp 21896 89
imp 350 21897
imp 21898 89
imp 21899 89
all 21900
imp 21901 89
imp 21902 89
all 21903
imp 21904 89
imp 21905 104
imp 3445 21906
all 21907
spec 2180 1120 4630
spec 21908 471 21909
spec 21893 17 21910
mp 21855 21911 4630
mp 1892 21912 4630
refl 471
law 21914
subst 7594 471 17 21913 21915
* 20522 291
= 21917 112
= 1 471
= 8168 1902
imp 21920 89
all 21921
imp 21922 89
+ 1907 274
= 17 21924
imp 21925 89
all 21926
imp 21927 89
imp 21928 89
imp 21923 21929
imp 21930 89
imp 21931 89
imp 1899 21932
imp 21933 89
imp 21934 89
imp 350 21935
imp 21936 89
imp 21937 89
all 21938
imp 21939 89
imp 21940 89
all 21941
imp 21942 89
imp 5711 89
imp 1868 21944
imp 21945 89
imp 21946 89
imp 350 21947
imp 21948 89
imp 21949 89
all 21950
imp 21951 89
imp 21952 89
all 21953
imp 21954 89
= 471 1
imp 21955 21956
imp 21855 21957
imp 21891 104
imp 463 21959
all 21960
spec 2180 291 4630
spec 21961 263 21962
spec 21958 5 21963
mp 21943 21964 4630
mp 1927 21965 4630
refl 263
law 21967
subst 21919 263 5 21966 21968
* 70 291
= 21970 112
= 1 263
= 1853 2217
imp 21973 89
all 21974
imp 21975 89
+ 2222 310
= 17 21977
imp 21978 89
all 21979
imp 21980 89
imp 21981 89
imp 21976 21982
imp 21983 89
imp 21984 89
imp 2214 21985
imp 21986 89
imp 21987 89
imp 350 21988
imp 21989 89
imp 21990 89
all 21991
imp 21992 89
imp 21993 89
all 21994
imp 21995 89
imp 8565 89
imp 549 21997
imp 21998 89
imp 21999 89
imp 350 22000
imp 22001 89
imp 22002 89
all 22003
imp 22004 89
imp 22005 89
all 22006
imp 22007 89
= 263 1
imp 19226 22009
imp 22008 22010
imp 5395 89
imp 1899 22012
imp 22013 89
imp 22014 89
imp 350 22015
imp 22016 89
imp 22017 89
all 22018
imp 22019 89
imp 22020 89
all 22021
imp 22022 89
imp 22023 104
imp 1927 22024
all 22025
spec 2180 310 4630
spec 22026 127 22027
spec 22011 1 22028
mp 21996 22029 4630
imp 1491 390
all 22031
all 22032
* 256 5
s 22034
= 434 22035
imp 22036 89
all 22037
imp 22038 89
* 1 22035
+ 22040 127
= 17 22041
imp 22042 89
all 22043
imp 22044 89
imp 22045 89
imp 22039 22046
imp 22047 89
imp 22048 89
imp 22033 22049
imp 22050 89
imp 22051 89
imp 350 22052
imp 22053 89
imp 22054 89
all 22055
imp 22056 89
imp 22057 89
all 22058
imp 22059 89
= 1864 12974
+ 1 127
+ 1 274
= 22062 22063
= 127 274
imp 22064 22065
= 21631 13
= 263 5
imp 22067 22068
all 22069
spec 46 112 4630
spec 22070 310 22071
spec 22066 291 22072
= 12454 1
= 1 12903
refl 12974
law 22076
subst 22075 12974 1120 4630 22077
subst 22074 1120 12974 22078 4630
mp 22061 22073 22079
subst 22060 112 310 22080 4630
mp 17172 22030 22081
refl 127
law 22083
subst 21972 127 1 22082 22084
subst 21971 1 127 22085 4630
subst 21918 5 263 21969 22086
subst 21831 17 471 21916 22087
intro 22088
mp 1929 4630 4630
intro 22090
intro 22091
mp 1931 4630 22092
intro 22093
dne 22094
mp 1929 22089 22095
intro 22096
mp 499 4630 4630
intro 22098
intro 22099
mp 1931 4630 22100
intro 22101
dne 22102
mp 499 22097 22103
intro 22104
mp 1932 4630 4630
intro 22106
intro 22107
mp 1934 4630 22108
intro 22109
dne 22110
mp 1932 22105 22111
intro 22112
mp 1927 4630 4630
intro 22114
intro 22115
mp 1934 4630 22116
intro 22117
dne 22118
mp 1927 22113 22119
intro 22120
mp 1935 4630 4630
intro 22122
intro 22123
mp 1937 4630 22124
intro 22125
dne 22126
mp 1935 22121 22127
intro 22128
mp 1892 4630 4630
intro 22130
intro 22131
mp 1937 4630 22132
intro 22133
dne 22134
mp 1892 22129 22135
intro 22136
mp 1938 4630 4630
intro 22138
intro 22139
mp 1940 4630 22140
intro 22141
dne 22142
mp 1938 22137 22143
intro 22144
mp 1865 4630 4630
intro 22146
intro 22147
mp 1940 4630 22148
intro 22149
dne 22150
mp 1865 22145 22151
intro 22152
mp 1941 22153 4630
mp 21829 4630 22154
intro 22155
gen 22156
mp 1943 4630 22157
intro 22158
dne 22159
mp 21827 4630 22160
intro 22161
gen 22162
mp 1946 4630 22163
intro 22164
dne 22165
mp 21825 4630 22166
intro 22167
gen 22168
mp 1949 4630 22169
intro 22170
dne 22171
mp 21824 4630 22172
intro 22173
gen 22174
mp 1952 21823 22175
intro 22176
dne 22177
intro 22178
intro 22179
intro 22180
intro 22181
intro 22182
gen 22183
gen 22184
gen 22185
gen 22186
gen 22187
gen 22188
gen 22189
mp 2193 21813 22190
intro 22191
= 434 3566
imp 22193 89
all 22194
imp 22195 89
+ 3571 127
= 17 22197
imp 22198 89
all 22199
imp 22200 89
imp 22201 89
imp 22196 22202
imp 22203 89
imp 22204 89
imp 18036 22205
imp 22206 89
imp 22207 89
imp 350 22208
imp 22209 89
imp 22210 89
all 22211
imp 22212 89
imp 22213 89
all 22214
imp 22215 89
imp 18047 104
imp 22216 22217
all 22218
all 22219
imp 2180 22220
all 22221
imp 2080 104
imp 2021 22223
all 22224
all 22225
ind 2180
spec 2082 5 4630
mp 2021 22228 4630
subst 14124 51 1 18028 22229
intro 22230
intro 22231
gen 22232
gen 22233
mp 22226 22227 22234
= 17 1304
imp 22236 89
imp 499 22237
imp 22238 89
imp 22239 89
all 22240
imp 13640 390
all 22242
all 22243
imp 5379 89
imp 22244 22245
imp 22246 89
imp 22247 89
imp 350 22248
imp 22249 89
imp 22250 89
all 22251
imp 22252 89
imp 22253 89
all 22254
imp 22255 89
= 5 1546
imp 22257 89
imp 17188 22258
imp 22259 89
imp 22260 89
all 22261
imp 22262 89
imp 22256 22263
spec 2151 17 4630
spec 22264 5 22265
mp 22216 22266 4630
= 17 1546
imp 22268 89
imp 17188 22269
imp 22270 89
imp 22271 89
all 22272
= 434 5366
imp 22274 89
all 22275
imp 22276 89
+ 5371 127
= 17 22278
imp 22279 89
all 22280
imp 22281 89
imp 22282 89
imp 22277 22283
imp 22284 89
imp 22285 89
imp 22244 22286
imp 22287 89
imp 22288 89
imp 350 22289
imp 22290 89
imp 22291 89
all 22292
imp 22293 89
imp 22294 89
all 22295
imp 22296 89
imp 7287 390
all 22298
all 22299
imp 13693 89
imp 22300 22301
imp 22302 89
imp 22303 89
imp 350 22304
imp 22305 89
imp 22306 89
all 22307
imp 22308 89
imp 22309 89
all 22310
imp 22311 89
= 5 18202
imp 22313 89
imp 17134 22314
imp 22315 89
imp 22316 89
all 22317
imp 22318 89
imp 22312 22319
spec 2151 112 4630
spec 22320 5 22321
mp 22297 22322 4630
= 19340 1
mp 22268 4630 4630
intro 22325
intro 22326
mp 22270 4630 22327
intro 22328
dne 22329
subst 15768 17 1546 22330 15770
= 19340 18202
imp 17134 14124
imp 1151 22333
imp 17515 104
imp 2524 22335
all 22336
spec 22337 5 4630
spec 22334 1 22338
= 112 1543
imp 22340 89
imp 1186 22341
mp 1186 4630 4630
intro 22343
intro 22344
mp 22342 4630 22345
intro 22346
dne 22347
mp 1186 22339 22348
mp 17188 4630 4630
intro 22350
intro 22351
mp 22270 4630 22352
intro 22353
dne 22354
mp 17188 22349 22355
refl 1543
law 22357
subst 22332 5 1 22356 22358
subst 22324 1546 17 22331 22359
mp 22340 4630 4630
intro 22361
intro 22362
mp 22342 4630 22363
intro 22364
dne 22365
subst 17227 1543 17 22360 22366
mp 15745 4630 22367
intro 22368
gen 22369
mp 22273 22323 22370
intro 22371
dne 22372
mp 37 4630 22373
intro 22374
gen 22375
mp 22241 22267 22376
intro 22377
dne 22378
intro 22379
intro 22380
gen 22381
gen 22382
intro 22383
gen 22384
mp 22222 22235 22385
mp 2181 22192 22386
intro 22387
imp 22241 89
= 112 1546
imp 22390 89
imp 17188 22391
imp 22392 89
imp 22393 89
all 22394
imp 22395 89
s 19340
= 7 22397
imp 22398 89
all 22399
imp 22400 89
* 1 22397
+ 22402 5
= 112 22403
imp 22404 89
all 22405
imp 22406 89
imp 22407 89
imp 22401 22408
imp 22409 89
imp 22410 89
all 22411
imp 13798 89
all 22413
imp 22414 89
all 22415
spec 1336 5 4630
spec 22416 1 22417
spec 1334 112 22418
= 127 18202
imp 22420 89
imp 17134 22421
imp 22422 89
imp 22423 89
all 22424
imp 22425 89
spec 22424 1 4630
= 127 343
imp 22428 89
all 22429
imp 22430 89
imp 22431 89
imp 342 22432
imp 22433 89
= 471 363
imp 22435 89
all 22436
imp 22437 89
imp 22438 89
imp 361 22439
imp 22440 89
= 471 382
imp 22442 89
all 22443
imp 22444 89
imp 22445 89
imp 380 22446
imp 22447 89
imp 22441 22448
imp 467 22449
all 22450
all 22451
= 169 474
imp 22453 89
all 22454
imp 22455 89
+ 479 17
= 127 22457
imp 22458 89
all 22459
imp 22460 89
imp 22461 89
imp 22456 22462
imp 22463 89
imp 22464 89
imp 22452 22465
imp 22466 89
imp 22467 89
imp 22434 22468
imp 22469 89
imp 22470 89
all 22471
imp 22472 89
spec 17186 17 4630
= 338 7571
imp 22475 89
all 22476
imp 22477 89
+ 7576 51
= 112 22479
imp 22480 89
all 22481
imp 22482 89
imp 22483 89
imp 22478 22484
imp 22485 89
* 374 127
s 22487
= 373 22488
imp 22489 89
all 22490
imp 22491 89
* 1 22488
+ 22493 371
= 263 22494
imp 22495 89
all 22496
imp 22497 89
imp 22498 89
imp 22492 22499
imp 22500 89
imp 1719 22501
imp 2111 22502
all 22503
all 22504
imp 22505 22411
imp 22506 89
imp 22507 89
imp 22486 22508
imp 22509 89
spec 22471 5 4630
mp 22486 4630 4630
= 7 1379
imp 22513 89
all 22514
imp 22515 89
+ 8128 5
= 471 22517
imp 22518 89
all 22519
imp 22520 89
imp 22521 89
imp 22516 22522
imp 22523 89
+ 22035 1
= 22525 8138
imp 22526 89
all 22527
imp 22528 89
+ 8143 22034
= 471 22530
imp 22531 89
all 22532
imp 22533 89
imp 22534 89
imp 22529 22535
imp 22536 89
imp 22524 22537
imp 15548 22538
* 374 471
s 22540
= 373 22541
imp 22542 89
all 22543
imp 22544 89
* 1 22541
+ 22546 371
= 310 22547
imp 22548 89
all 22549
imp 22550 89
imp 22551 89
imp 22545 22552
imp 22553 89
imp 1506 22554
imp 7287 22555
all 22556
spec 22557 5 4630
spec 22539 1 22558
= 2937 1159
imp 22560 89
all 22561
imp 22562 89
= 304 5
imp 22564 89
all 22565
imp 22566 89
imp 22567 13912
imp 15516 22568
spec 14640 471 14641
spec 22569 472 22570
mp 2111 22571 4630
spec 102 471 4630
mp 22563 22572 22573
mp 13451 22559 22574
mp 1719 22575 4630
intro 22576
intro 22577
gen 22578
gen 22579
mp 22505 4630 22580
mp 22410 22581 4630
intro 22582
mp 22507 22512 22583
intro 22584
mp 22510 22511 22585
intro 22586
mp 22473 22474 22587
intro 22588
mp 17188 4630 22589
+ 2116 1
* 2347 17
s 22592
= 22591 22593
imp 22594 89
all 22595
imp 22596 89
* 1 22593
+ 22598 2115
= 112 22599
imp 22600 89
all 22601
imp 22602 89
imp 22603 89
imp 22597 22604
imp 22605 89
= 434 22593
imp 22607 89
all 22608
imp 22609 89
+ 22598 127
= 112 22611
imp 22612 89
all 22613
imp 22614 89
imp 22615 89
imp 22610 22616
imp 22617 89
* 5364 112
s 22619
= 395 22620
imp 22621 89
all 22622
imp 22623 89
* 1 22620
+ 22625 263
= 127 22626
imp 22627 89
all 22628
imp 22629 89
imp 22630 89
imp 22624 22631
imp 22632 89
= 7 22620
imp 22634 89
all 22635
imp 22636 89
+ 22625 5
= 127 22638
imp 22639 89
all 22640
imp 22641 89
imp 22642 89
imp 22637 22643
imp 22644 89
imp 22645 17227
imp 22633 22646
* 6066 127
s 22648
= 169 22649
imp 22650 89
all 22651
imp 22652 89
* 1 22649
+ 22654 17
= 263 22655
imp 22656 89
all 22657
imp 22658 89
imp 22659 89
imp 22653 22660
imp 22661 89
= 7 22649
imp 22663 89
all 22664
imp 22665 89
+ 22654 5
= 263 22667
imp 22668 89
all 22669
imp 22670 89
imp 22671 89
imp 22666 22672
imp 22673 89
imp 22674 104
imp 22662 22675
all 22676
imp 22524 104
imp 8136 22678
all 22679
all 22680
= 310 265
imp 22682 89
all 22683
imp 22684 89
imp 22685 89
imp 262 22686
imp 22687 89
= 310 1592
imp 22689 89
all 22690
imp 22691 89
imp 22692 89
imp 1591 22693
imp 22694 89
imp 22695 104
imp 22688 22696
all 22697
all 22698
all 22699
spec 1605 17 4630
spec 22700 5 22701
spec 22681 433 22702
spec 22677 112 22703
spec 22647 1546 22704
mp 22618 22705 4630
= 395 394
imp 22707 89
all 22708
imp 22709 89
= 12177 472
imp 22711 89
all 22712
imp 22713 89
s 19343
= 7 22715
imp 22716 89
all 22717
imp 22718 89
* 1 22715
+ 22720 5
= 127 22721
imp 22722 89
all 22723
imp 22724 89
imp 22725 89
imp 22719 22726
imp 22727 89
+ 474 1
= 22729 22620
imp 22730 89
all 22731
imp 22732 89
+ 22625 473
= 127 22734
imp 22735 89
all 22736
imp 22737 89
imp 22738 89
imp 22733 22739
imp 22740 89
imp 22728 22741
imp 22714 22742
imp 13451 22502
all 22744
spec 22745 127 4630
spec 22743 1 22746
spec 92 433 4630
mp 22710 22747 22748
mp 22410 22749 4630
mp 22606 22706 22750
mp 22390 22590 22751
intro 22752
mp 22393 22427 22753
intro 22754
mp 22426 4630 22755
intro 22756
gen 22757
mp 22412 22419 22758
intro 22759
dne 22760
intro 22761
mp 2095 4630 4630
intro 22763
intro 22764
mp 2097 4630 22765
intro 22766
dne 22767
mp 2095 22762 22768
intro 22769
mp 1751 4630 4630
intro 22771
intro 22772
mp 2097 4630 22773
intro 22774
dne 22775
mp 1751 22770 22776
intro 22777
mp 2098 4630 4630
intro 22779
intro 22780
mp 2100 4630 22781
intro 22782
dne 22783
mp 2098 22778 22784
intro 22785
mp 2100 4630 14425
intro 22787
dne 22788
mp 350 22786 22789
intro 22790
mp 2101 22791 4630
mp 22396 4630 22792
intro 22793
gen 22794
mp 2103 4630 22795
intro 22796
dne 22797
mp 22389 4630 22798
intro 22799
gen 22800
mp 2106 4630 22801
intro 22802
dne 22803
intro 22804
gen 22805
gen 22806
mp 2152 22388 22807
intro 22808
= 5 51
= 17 51
= 434 7571
imp 22812 89
all 22813
imp 22814 89
+ 7576 127
= 112 22816
imp 22817 89
all 22818
imp 22819 89
imp 22820 89
imp 22815 22821
imp 22822 89
imp 7584 15749
imp 22823 22824
= 169 7533
imp 22826 89
all 22827
imp 22828 89
+ 7538 17
= 127 22830
imp 22831 89
all 22832
imp 22833 89
imp 22834 89
imp 22829 22835
imp 22836 89
= 7 7533
imp 22838 89
all 22839
imp 22840 89
+ 7538 5
= 127 22842
imp 22843 89
all 22844
imp 22845 89
imp 22846 89
imp 22841 22847
imp 22848 89
imp 22849 104
imp 22837 22850
all 22851
= 471 1592
imp 22853 89
all 22854
imp 22855 89
imp 22856 89
imp 1591 22857
imp 22858 89
imp 22859 104
imp 7499 22860
all 22861
all 22862
all 22863
spec 1605 5 4630
spec 22864 1 22865
spec 1603 0 22866
spec 22852 17 22867
spec 22825 51 22868
mp 2068 22869 4630
mp 350 22870 4630
intro 22871
mp 2068 4630 4630
intro 22873
intro 22874
mp 2070 4630 22875
intro 22876
dne 22877
mp 2068 22872 22878
intro 22879
mp 1226 4630 4630
intro 22881
intro 22882
mp 2070 4630 22883
intro 22884
dne 22885
mp 1226 22880 22886
intro 22887
mp 2071 4630 4630
intro 22889
intro 22890
mp 2073 4630 22891
intro 22892
dne 22893
mp 2071 22888 22894
intro 22895
mp 2073 4630 14425
intro 22897
dne 22898
mp 350 22896 22899
intro 22900
mp 2074 22901 4630
mp 22811 4630 22902
intro 22903
gen 22904
mp 2076 4630 22905
intro 22906
dne 22907
mp 22810 4630 22908
intro 22909
gen 22910
mp 2079 4630 22911
intro 22912
dne 22913
intro 22914
gen 22915
mp 2083 22809 22916
intro 22917
imp 204 89
spec 1537 1 4630
spec 1536 5 22920
mp 22919 22921 4630
mp 186 4630 22922
intro 22923
dne 22924
intro 22925
gen 22926
gen 22927
mp 2056 22918 22928
intro 22929
imp 1223 1970
= 1972 263
imp 1151 2030
imp 22933 89
imp 22934 89
imp 22932 22935
imp 22936 89
imp 22937 89
all 22938
imp 22939 89
imp 22940 89
all 22941
imp 22942 89
imp 22943 89
all 22944
imp 22945 89
imp 22946 89
all 22947
imp 22948 89
imp 14631 22949
imp 22950 89
imp 22931 22951
imp 22952 89
* 55 51
= 22954 1
+ 0 5
= 22956 5
+ 0 17
= 22958 17
= 22954 5
imp 14635 1970
= 2 112
imp 22962 89
all 22963
imp 22964 89
= 1972 471
imp 1826 2030
imp 22967 89
imp 22968 89
imp 22966 22969
imp 22970 89
imp 22971 89
all 22972
imp 22973 89
imp 22974 89
all 22975
imp 22976 89
imp 22977 89
all 22978
imp 22979 89
imp 22980 89
all 22981
imp 22982 89
imp 22965 22983
imp 22984 89
imp 22961 22985
imp 22986 89
imp 22960 22987
imp 2141 22988
imp 1238 22989
imp 2176 22990
imp 22959 22991
= 1972 112
= 434 0
imp 22994 89
all 22995
imp 22996 89
imp 22997 1970
= 2 127
imp 22999 89
all 23000
imp 23001 89
= 1972 310
imp 2500 2030
imp 23004 89
imp 23005 89
imp 23003 23006
imp 23007 89
imp 23008 89
all 23009
imp 23010 89
imp 23011 89
all 23012
imp 23013 89
imp 23014 89
all 23015
imp 23016 89
imp 23017 89
all 23018
imp 23019 89
imp 23002 23020
imp 23021 89
imp 22998 23022
imp 23023 89
imp 2023 23024
imp 499 23025
imp 2021 23026
imp 16875 23027
imp 22993 23028
all 23029
+ 0 127
= 23031 127
= 395 0
imp 23033 89
all 23034
imp 23035 89
imp 23036 1970
= 2 263
imp 23038 89
all 23039
imp 23040 89
= 1972 274
imp 577 2030
imp 23043 89
imp 23044 89
imp 23042 23045
imp 23046 89
imp 23047 89
all 23048
imp 23049 89
imp 23050 89
all 23051
imp 23052 89
imp 23053 89
all 23054
imp 23055 89
imp 23056 89
all 23057
imp 23058 89
imp 23041 23059
imp 23060 89
imp 23037 23061
imp 23062 89
imp 2023 23063
imp 17188 23064
imp 2021 23065
imp 1997 23066
imp 23032 23067
all 23068
all 23069
= 12177 0
imp 23071 89
all 23072
imp 23073 89
imp 23074 1970
= 2 471
imp 23076 89
all 23077
imp 23078 89
= 1972 291
imp 12211 2030
imp 23081 89
imp 23082 89
imp 23080 23083
imp 23084 89
imp 23085 89
all 23086
imp 23087 89
imp 23088 89
all 23089
imp 23090 89
imp 23091 89
all 23092
imp 23093 89
imp 23094 89
all 23095
imp 23096 89
imp 23079 23097
imp 23098 89
imp 23075 23099
imp 23100 89
imp 2023 23101
imp 499 23102
imp 2021 23103
imp 1151 23104
imp 22932 23105
all 23106
all 23107
all 23108
= 1853 0
imp 23110 89
all 23111
imp 23112 89
imp 23113 320
= 2 310
imp 23115 89
all 23116
imp 23117 89
= 1972 1120
imp 2021 1933
imp 23120 89
imp 23121 89
imp 1892 23122
imp 23123 89
imp 23124 89
imp 23119 23125
imp 23126 89
imp 23127 89
all 23128
imp 23129 89
imp 23130 89
all 23131
imp 23132 89
imp 23133 89
all 23134
imp 23135 89
imp 23136 89
all 23137
imp 23138 89
imp 23118 23139
imp 23140 89
imp 23114 23141
imp 23142 89
imp 1852 23143
imp 499 23144
imp 2021 23145
imp 1826 23146
imp 22966 23147
all 23148
all 23149
all 23150
all 23151
spec 17090 0 17091
spec 23152 51 23153
spec 23109 5 23154
spec 23070 1 23155
spec 23030 51 23156
spec 22992 1 23157
spec 3 5 4630
mp 22957 23158 23159
mp 1744 23160 4630
mp 1238 23161 4630
mp 1744 23162 4630
* 237 51
= 23164 1
= 23164 52
refl 22954
law 23167
subst 23166 55 1 21191 23168
subst 23165 52 1 17107 23169
mp 22955 23163 23170
mp 22953 4630 23171
intro 23172
gen 23173
mp 1787 16819 23174
intro 23175
dne 23176
gen 23177
mp 2052 22930 23178
intro 23179
spec 181 471 4630
= 2937 5
imp 23182 89
all 23183
imp 23184 89
= 8168 5
imp 23186 89
all 23187
imp 23188 89
imp 23185 23189
imp 16079 23190
= 8744 17
imp 23192 89
all 23193
imp 23194 89
= 8744 5
imp 23196 89
all 23197
imp 23198 89
imp 108 23199
imp 23195 23200
all 23201
spec 125 472 4630
spec 23202 263 23203
spec 23191 471 23204
mp 1857 23205 4630
mp 1863 23206 21822
mp 17010 23181 23207
intro 23208
dne 23209
intro 23210
mp 1858 4630 23211
= 13101 291
imp 17515 502
imp 23214 89
imp 23215 89
imp 15091 23216
imp 23217 89
imp 23218 89
imp 12211 23219
imp 23220 89
imp 23221 89
imp 23213 23222
imp 23223 89
imp 23224 89
all 23225
imp 23226 89
imp 23227 89
all 23228
imp 23229 89
imp 23230 89
all 23231
imp 23232 89
spec 1951 112 4630
= 13201 274
= 1853 552
imp 23236 89
all 23237
imp 23238 89
+ 557 310
= 17 23240
imp 23241 89
all 23242
imp 23243 89
imp 23244 89
imp 23239 23245
imp 23246 89
imp 23247 89
imp 549 23248
imp 23249 89
imp 23250 89
imp 350 23251
imp 23252 89
imp 23253 89
all 23254
imp 23255 89
imp 23256 89
all 23257
imp 23258 89
imp 19618 89
imp 17134 23260
imp 23261 89
imp 23262 89
imp 2242 23263
imp 23264 89
imp 23265 89
imp 23259 23266
imp 23267 89
imp 23268 89
imp 23235 23269
imp 23270 89
imp 23271 89
all 23272
imp 23273 89
imp 23274 89
all 23275
imp 23276 89
spec 23231 17 4630
= 11800 310
= 12177 2217
imp 23280 89
all 23281
imp 23282 89
+ 2222 471
= 17 23284
imp 23285 89
all 23286
imp 23287 89
imp 23288 89
imp 23283 23289
imp 23290 89
imp 23291 89
imp 2214 23292
imp 23293 89
imp 23294 89
imp 350 23295
imp 23296 89
imp 23297 89
all 23298
imp 23299 89
imp 23300 89
all 23301
imp 23302 89
imp 19610 89
imp 17188 23304
imp 23305 89
imp 23306 89
imp 1826 23307
imp 23308 89
imp 23309 89
imp 23303 23310
imp 23311 89
imp 23312 89
imp 23279 23313
imp 23314 89
imp 23315 89
all 23316
imp 23317 89
spec 23275 5 4630
spec 23316 1 4630
mp 1791 4630 4630
mp 1826 4630 4630
mp 1850 4630 4630
mp 1852 22098 4630
intro 23324
mp 2321 23323 23325
intro 23326
mp 2438 23322 23327
intro 23328
mp 2441 23321 23329
intro 23330
mp 2444 23320 23331
intro 23332
mp 23318 23319 23333
intro 23334
mp 23277 23278 23335
intro 23336
mp 23233 23234 23337
intro 23338
intro 23339
mp 1954 23212 23340
intro 23341
intro 23342
intro 23343
intro 23344
intro 23345
intro 23346
gen 23347
gen 23348
gen 23349
gen 23350
gen 23351
gen 23352
gen 23353
mp 1969 23180 23354
intro 23355
imp 2107 89
all 23357
imp 23358 89
imp 1788 23359
all 23360
imp 2080 89
all 23362
imp 23363 89
ind 1788
spec 23362 51 4630
mp 1238 23366 4630
intro 23367
mp 23364 23365 23368
imp 18047 89
all 23370
imp 23371 89
spec 23370 58 4630
* 394 112
s 23374
+ 23375 1
= 23376 3566
imp 23377 89
all 23378
imp 23379 89
+ 3571 23374
= 17 23381
imp 23382 89
all 23383
imp 23384 89
imp 23385 89
imp 23380 23386
imp 23387 89
imp 23388 89
imp 18036 23389
imp 23390 89
imp 23391 89
imp 350 23392
imp 23393 89
imp 23394 89
all 23395
imp 23396 89
imp 23397 89
all 23398
imp 23399 89
imp 2141 23400
spec 1784 5 4630
spec 23401 1 23402
mp 1744 23403 4630
mp 1782 23373 23404
intro 23405
mp 23372 4630 23406
intro 23407
gen 23408
mp 1787 4630 23409
intro 23410
dne 23411
intro 23412
gen 23413
mp 23361 23369 23414
mp 1789 23356 23415
intro 23416
* 394 127
s 23418
+ 23419 1
= 23420 3566
imp 23421 89
all 23422
imp 23423 89
+ 3571 23418
= 17 23425
imp 23426 89
all 23427
imp 23428 89
imp 23429 89
imp 23424 23430
imp 23431 89
imp 23432 89
imp 18036 23433
imp 23434 89
imp 23435 89
imp 350 23436
imp 23437 89
imp 23438 89
all 23439
imp 23440 89
imp 23441 89
all 23442
imp 23443 89
* 472 263
s 23445
+ 23446 1
= 23447 5366
imp 23448 89
all 23449
imp 23450 89
+ 5371 23445
= 17 23452
imp 23453 89
all 23454
imp 23455 89
imp 23456 89
imp 23451 23457
imp 23458 89
imp 23459 89
imp 22244 23460
imp 23461 89
imp 23462 89
imp 350 23463
imp 23464 89
imp 23465 89
all 23466
imp 23467 89
imp 23468 89
all 23469
imp 23470 89
imp 23459 13674
imp 23472 89
imp 23473 89
all 23474
imp 23475 89
imp 23476 89
all 23477
* 256 17
spec 13705 23479 13707
* 1159 471
s 23481
+ 23482 1
= 23483 6068
imp 23484 89
all 23485
imp 23486 89
+ 6073 23481
= 17 23488
imp 23489 89
all 23490
imp 23491 89
imp 23492 89
imp 23487 23493
imp 23494 89
imp 23495 89
imp 22300 23496
imp 23497 89
imp 23498 89
imp 350 23499
imp 23500 89
imp 23501 89
all 23502
imp 23503 89
imp 23504 89
all 23505
imp 23506 89
* 275 310
s 23508
+ 23509 1
= 23510 7315
imp 23511 89
all 23512
imp 23513 89
+ 7320 23508
= 17 23515
imp 23516 89
all 23517
imp 23518 89
imp 23519 89
imp 23514 23520
imp 23521 89
imp 23522 89
imp 15651 23523
imp 23524 89
imp 23525 89
imp 350 23526
imp 23527 89
imp 23528 89
all 23529
imp 23530 89
imp 23531 89
all 23532
imp 23533 89
= 263 382
imp 23535 89
all 23536
imp 23537 89
imp 23538 89
imp 380 23539
imp 23540 89
imp 13798 23541
imp 7287 23542
all 23543
all 23544
= 112 23488
imp 23546 89
all 23547
imp 23548 89
imp 23549 89
imp 23487 23550
imp 23551 89
imp 23552 89
imp 23545 23553
imp 23554 89
imp 23555 89
imp 13791 23556
imp 23557 89
imp 23558 89
all 23559
imp 23560 89
spec 23532 5 4630
spec 23559 1 4630
= 373 13854
imp 23564 89
all 23565
imp 23566 89
+ 13859 371
= 471 23568
imp 23569 89
all 23570
imp 23571 89
imp 23572 89
imp 23567 23573
imp 23574 89
spec 13902 58 13907
mp 13872 23576 13920
= 22525 7612
imp 23578 89
all 23579
imp 23580 89
+ 7617 22034
= 310 23582
imp 23583 89
all 23584
imp 23585 89
imp 23586 89
imp 23581 23587
imp 23588 89
imp 13937 23589
imp 13925 23590
= 373 13953
imp 23592 89
all 23593
imp 23594 89
+ 13958 371
= 274 23596
imp 23597 89
all 23598
imp 23599 89
imp 23600 89
imp 23595 23601
imp 23602 89
imp 1672 23603
imp 1124 23604
all 23605
spec 23606 5 4630
spec 23591 1 23607
mp 467 23608 4630
mp 7300 23609 14116
mp 23575 23577 23610
intro 23611
mp 467 23612 14139
mp 389 4630 23613
intro 23614
* 6 17
s 23616
+ 23617 1
= 23618 14148
imp 23619 89
all 23620
imp 23621 89
+ 14153 23616
= 263 23623
imp 23624 89
all 23625
imp 23626 89
imp 23627 89
imp 23622 23628
imp 23629 89
+ 1801 1
= 23631 14167
imp 23632 89
all 23633
imp 23634 89
+ 14172 1800
= 263 23636
imp 23637 89
all 23638
imp 23639 89
imp 23640 89
imp 23635 23641
imp 23642 89
subst 23643 471 1 14347 4630
subst 23630 310 5 14165 23644
mp 389 4630 23645
intro 23646
mp 13852 23615 23647
intro 23648
dne 23649
intro 23650
intro 23651
gen 23652
gen 23653
mp 22244 4630 23654
mp 23459 23655 4630
intro 23656
mp 23462 13850 23657
intro 23658
mp 23465 23563 23659
intro 23660
mp 23561 23562 23661
intro 23662
intro 23663
mp 23472 4630 14371
intro 23665
dne 23666
mp 13673 23664 23667
intro 23668
mp 23459 4630 4630
intro 23670
intro 23671
mp 23472 4630 23672
intro 23673
dne 23674
mp 23459 23669 23675
intro 23676
mp 23473 23677 4630
mp 23534 4630 23678
intro 23679
gen 23680
mp 23475 4630 23681
intro 23682
dne 23683
mp 23507 4630 23684
intro 23685
gen 23686
mp 23478 23480 23687
intro 23688
dne 23689
intro 23690
mp 1734 4630 14401
intro 23692
dne 23693
mp 1653 23691 23694
intro 23695
mp 1732 4630 4630
intro 23697
intro 23698
mp 1734 4630 23699
intro 23700
dne 23701
mp 1732 23696 23702
intro 23703
mp 1735 4630 4630
intro 23705
intro 23706
mp 1737 4630 23707
intro 23708
dne 23709
mp 1735 23704 23710
intro 23711
mp 1737 4630 14425
intro 23713
dne 23714
mp 350 23712 23715
intro 23716
mp 1738 23717 4630
mp 23471 4630 23718
intro 23719
gen 23720
mp 1740 4630 23721
intro 23722
dne 23723
mp 23444 4630 23724
intro 23725
gen 23726
mp 1743 4630 23727
intro 23728
dne 23729
intro 23730
gen 23731
gen 23732
mp 1785 23417 23733
intro 23734
= 7 7638
imp 23736 89
all 23737
imp 23738 89
+ 7643 5
= 274 23740
imp 23741 89
all 23742
imp 23743 89
imp 23744 89
imp 23739 23745
imp 23746 89
imp 23747 89
all 23748
imp 1704 89
all 23750
imp 23751 89
= 1120 363
imp 23753 89
all 23754
imp 23755 89
imp 23756 89
imp 361 23757
imp 23758 89
imp 23759 89
all 23760
imp 23761 89
all 23762
spec 1336 471 4630
spec 23763 263 23764
spec 23752 5 23765
* 433 274
s 23767
= 7 23768
imp 23769 89
all 23770
imp 23771 89
* 1 23768
+ 23773 5
= 291 23774
imp 23775 89
all 23776
imp 23777 89
imp 23778 89
imp 23772 23779
imp 23780 89
* 433 471
s 23782
= 169 23783
imp 23784 89
all 23785
imp 23786 89
* 1 23783
+ 23788 17
= 310 23789
imp 23790 89
all 23791
imp 23792 89
imp 23793 89
imp 23787 23794
imp 23795 89
= 7 23783
imp 23797 89
all 23798
imp 23799 89
+ 23788 5
= 310 23801
imp 23802 89
all 23803
imp 23804 89
imp 23805 89
imp 23800 23806
imp 23807 89
imp 23808 104
imp 23796 23809
* 394 310
s 23811
= 169 23812
imp 23813 89
all 23814
imp 23815 89
* 1 23812
+ 23817 17
= 274 23818
imp 23819 89
all 23820
imp 23821 89
imp 23822 89
imp 23816 23823
imp 23824 89
= 7 23812
imp 23826 89
all 23827
imp 23828 89
+ 23817 5
= 274 23830
imp 23831 89
all 23832
imp 23833 89
imp 23834 89
imp 23829 23835
imp 23836 89
imp 23837 104
imp 23825 23838
all 23839
* 256 274
s 23841
= 169 23842
imp 23843 89
all 23844
imp 23845 89
* 1 23842
+ 23847 17
= 291 23848
imp 23849 89
all 23850
imp 23851 89
imp 23852 89
imp 23846 23853
imp 23854 89
= 7 23842
imp 23856 89
all 23857
imp 23858 89
+ 23847 5
= 291 23860
imp 23861 89
all 23862
imp 23863 89
imp 23864 89
imp 23859 23865
imp 23866 89
imp 23867 104
imp 23855 23868
all 23869
all 23870
= 1120 265
imp 23872 89
all 23873
imp 23874 89
imp 23875 89
imp 262 23876
imp 23877 89
= 1120 1592
imp 23879 89
all 23880
imp 23881 89
imp 23882 89
imp 1591 23883
imp 23884 89
imp 23885 104
imp 23878 23886
all 23887
all 23888
all 23889
spec 1605 263 4630
spec 23890 127 23891
spec 23871 17 23892
spec 23840 1 23893
spec 23810 5 23894
imp 23781 23808
imp 2281 23896
imp 1657 13999
all 23898
spec 23899 17 4630
spec 23897 1 23900
mp 2615 23901 4630
mp 23747 23902 4630
mp 22524 23895 23903
mp 8136 23904 4630
subst 23781 1 5 23905 4630
mp 7651 4630 23906
intro 23907
gen 23908
mp 23749 23766 23909
intro 23910
dne 23911
intro 23912
intro 23913
intro 23914
gen 23915
gen 23916
gen 23917
gen 23918
gen 23919
gen 23920
gen 23921
mp 1729 23735 23922
intro 23923
imp 1363 1285
imp 1246 23925
all 23926
+ 263 17
+ 23928 1
= 23929 5
imp 23930 89
all 23931
imp 23932 89
imp 23933 89
imp 23927 23934
imp 23935 89
imp 23936 89
imp 1246 23937
imp 23938 89
imp 23939 89
all 23940
+ 2475 1
= 23942 5
imp 23943 89
all 23944
imp 23945 89
imp 23946 89
imp 1288 23947
imp 23948 89
imp 23949 89
imp 1246 23950
imp 23951 89
imp 23952 89
all 23953
imp 23954 89
spec 1298 113 4630
spec 23955 5 23956
imp 1704 370
imp 2111 23958
all 23959
all 23960
imp 23961 89
imp 2164 23962
imp 23963 89
imp 23964 89
all 23965
imp 23966 89
imp 23967 89
all 23968
imp 23969 89
imp 1672 1625
imp 1657 23971
all 23972
all 23973
imp 23974 89
all 23975
= 12001 5
imp 23977 89
all 23978
imp 23979 89
imp 15762 1285
imp 1246 23981
all 23982
= 1859 5
imp 23984 89
all 23985
imp 23986 89
imp 1704 1625
imp 2111 23988
all 23989
all 23990
imp 23991 89
all 23992
imp 23993 89
imp 23987 23994
imp 23983 23995
imp 1246 23996
imp 13998 1625
imp 1491 23998
all 23999
all 24000
imp 24001 89
all 24002
imp 24003 89
imp 23185 24004
imp 1288 24005
imp 1246 24006
all 24007
= 333 1499
imp 24009 89
all 24010
imp 24011 89
imp 24012 89
imp 1497 24013
imp 24014 89
imp 24015 1625
imp 1491 24016
all 24017
all 24018
imp 24019 89
all 24020
imp 24021 89
imp 22567 24022
imp 1288 24023
imp 1246 24024
all 24025
all 24026
spec 1638 127 4630
spec 24027 112 24028
spec 24008 17 24029
spec 23997 1 24030
mp 1246 24031 4630
mp 23927 24032 4630
= 12001 23928
imp 24034 89
all 24035
imp 24036 89
= 1859 2475
imp 24038 89
all 24039
imp 24040 89
imp 23946 23987
imp 24041 24042
= 2937 17
imp 24044 89
all 24045
imp 24046 89
imp 108 23185
imp 24047 24048
all 24049
spec 125 127 4630
spec 24050 19496 24051
spec 24043 1 24052
= 19496 19496
spec 24035 5 4630
refl 19496
law 24056
mp 24054 24055 24057
intro 24058
mp 24037 24053 24059
mp 23933 24060 4630
mp 23980 24033 24061
imp 13998 370
imp 467 24063
all 24064
all 24065
imp 24066 89
imp 5628 24067
imp 24068 89
imp 24069 89
all 24070
imp 24071 89
imp 24072 89
all 24073
imp 24074 89
= 434 23375
imp 24076 89
all 24077
imp 24078 89
* 1 23375
+ 24080 127
= 5 24081
imp 24082 89
all 24083
imp 24084 89
imp 24085 89
imp 24079 24086
imp 24087 89
= 127 7293
imp 24089 89
all 24090
imp 24091 89
imp 24092 89
imp 7291 24093
imp 24094 89
= 112 7293
imp 24096 89
all 24097
imp 24098 89
imp 24099 89
imp 7291 24100
imp 24101 89
imp 24095 24102
imp 2111 24103
all 24104
all 24105
imp 24106 89
imp 24088 24107
imp 24108 89
imp 24109 89
all 24110
imp 15762 1411
imp 1246 24112
all 24113
= 8 471
imp 24115 89
all 24116
imp 24117 89
imp 24118 1477
imp 1246 24119
all 24120
* 472 127
s 24122
= 169 24123
imp 24124 89
all 24125
imp 24126 89
* 1 24123
+ 24128 17
= 5 24129
imp 24130 89
all 24131
imp 24132 89
imp 24133 89
imp 24127 24134
imp 24135 89
= 263 1499
imp 24137 89
all 24138
imp 24139 89
imp 24140 89
imp 1497 24141
imp 24142 89
imp 24143 1513
imp 467 24144
all 24145
all 24146
imp 24147 89
imp 24136 24148
imp 24149 89
imp 24150 89
all 24151
imp 24152 89
imp 1281 24153
imp 24121 24154
imp 1473 24155
imp 1281 1367
imp 1246 24157
all 24158
= 5 8129
imp 24160 89
all 24161
imp 24162 89
imp 24163 89
imp 8127 24164
imp 24165 89
= 471 1665
imp 24167 89
all 24168
imp 24169 89
imp 24170 89
imp 1663 24171
imp 24172 89
= 112 1665
imp 24174 89
all 24175
imp 24176 89
imp 24177 89
imp 1663 24178
imp 24179 89
imp 24173 24180
imp 1491 24181
all 24182
all 24183
imp 24184 89
imp 24166 24185
imp 24186 89
imp 24187 89
all 24188
imp 24189 89
imp 1363 24190
imp 24159 24191
imp 1359 24192
all 24193
spec 1529 1 4630
spec 1528 5 24195
spec 24194 112 24196
spec 24156 17 24197
mp 1242 24198 4630
mp 24114 24199 4630
= 23942 17
imp 24201 89
all 24202
imp 24203 89
= 113 2475
imp 24205 89
all 24206
imp 24207 89
= 128 311
imp 24209 89
all 24210
imp 24211 89
+ 311 1
= 24213 5
imp 24214 89
all 24215
imp 24216 89
imp 24217 1610
imp 24212 24218
= 12001 17
imp 24220 89
all 24221
imp 24222 89
imp 108 23980
imp 24223 24224
all 24225
spec 125 17 4630
spec 24226 23928 24227
spec 24219 5 24228
+ 17 263
= 24230 23928
spec 24206 263 4630
+ 1 112
= 113 24233
spec 15 17 4630
spec 24234 263 24235
mp 24231 24232 24236
intro 24237
mp 24208 24229 24238
mp 24204 24239 4630
mp 117 24200 24240
= 12177 1161
imp 24242 89
all 24243
imp 24244 89
+ 1166 471
= 17 24246
imp 24247 89
all 24248
imp 24249 89
imp 24250 89
imp 24245 24251
imp 24252 89
imp 14021 370
imp 1155 24254
all 24255
all 24256
imp 24257 89
imp 24253 24258
imp 24259 89
imp 24260 89
all 24261
imp 24262 89
imp 24263 89
all 24264
imp 24265 89
spec 24264 1 4630
imp 1704 24102
imp 2111 24268
all 24269
all 24270
imp 24271 89
imp 24088 24272
imp 24273 89
spec 24070 17 4630
mp 24088 4630 4630
= 263 13930
imp 24277 89
all 24278
imp 24279 89
imp 24280 89
imp 13929 24281
imp 24282 89
= 127 13930
imp 24284 89
all 24285
imp 24286 89
imp 24287 89
imp 13929 24288
imp 24289 89
imp 24283 24290
imp 15516 24291
= 263 1665
imp 24293 89
all 24294
imp 24295 89
imp 24296 89
imp 1663 24297
imp 24298 89
imp 24173 24299
imp 1155 24300
all 24301
spec 24302 5 4630
spec 24292 1 24303
mp 2111 24304 4630
* 256 291
s 24306
= 7 24307
imp 24308 89
all 24309
imp 24310 89
* 1 24307
+ 24312 5
= 1120 24313
imp 24314 89
all 24315
imp 24316 89
imp 24317 89
imp 24311 24318
imp 24319 89
imp 24320 24283
imp 15516 24321
imp 14021 24173
imp 1155 24323
all 24324
spec 24325 5 4630
spec 24322 1 24326
mp 2111 24327 4630
mp 1704 24328 4630
mp 24095 24305 24329
intro 24330
intro 24331
gen 24332
gen 24333
mp 24271 24276 24334
intro 24335
mp 24274 24275 24336
intro 24337
mp 24072 24267 24338
intro 24339
intro 24340
mp 24106 4630 4630
intro 24342
intro 24343
mp 24108 4630 24344
intro 24345
dne 24346
mp 24106 24341 24347
intro 24348
intro 24276
intro 24350
mp 24108 4630 24351
intro 24352
dne 24353
mp 24088 24349 24354
intro 24355
mp 24109 24356 4630
mp 24266 4630 24357
intro 24358
gen 24359
mp 24111 24241 24360
intro 24361
dne 24362
mp 24075 4630 24363
intro 24364
gen 24365
mp 23976 24062 24366
intro 24367
dne 24368
intro 24369
mp 23933 4630 4630
intro 24371
intro 24372
mp 23935 4630 24373
intro 24374
dne 24375
mp 23933 24370 24376
intro 24377
mp 23927 4630 4630
intro 24379
intro 24380
mp 23935 4630 24381
intro 24382
dne 24383
mp 23927 24378 24384
intro 24385
mp 23936 4630 4630
intro 24387
intro 24388
mp 23938 4630 24389
intro 24390
dne 24391
mp 23936 24386 24392
intro 24393
mp 1246 4630 4630
intro 24395
intro 24396
mp 23938 4630 24397
intro 24398
dne 24399
mp 1246 24394 24400
intro 24401
mp 23939 24402 4630
mp 23970 4630 24403
intro 24404
gen 24405
mp 23941 23957 24406
intro 24407
dne 24408
gen 24409
gen 24410
gen 24411
gen 24412
mp 1689 23924 24413
intro 24414
= 169 127
imp 24416 89
all 24417
imp 24418 89
imp 1672 24102
imp 24419 24420
all 24421
all 24422
imp 24423 89
all 24424
imp 24425 89
imp 1281 24426
all 24427
spec 24427 5 4630
spec 92 5 4630
mp 16824 24429 24430
intro 24431
= 169 433
imp 24433 89
all 24434
imp 24435 89
imp 24436 24420
all 24437
all 24438
imp 24439 89
all 24440
imp 24441 89
imp 1418 24442
imp 24427 24443
all 24444
imp 1223 1626
all 24446
all 24447
imp 24448 89
all 24449
imp 24450 89
imp 14631 24451
ind 24427
= 0 363
imp 24454 89
all 24455
imp 24456 89
imp 24457 89
imp 361 24458
imp 24459 89
imp 7300 24460
imp 1223 24461
all 24462
all 24463
spec 24449 0 4630
mp 24464 24465 14653
intro 24466
intro 24467
mp 24452 24453 24468
mp 1281 4630 4630
= 169 394
imp 24471 89
all 24472
imp 24473 89
imp 1704 1513
imp 24474 24475
all 24476
all 24477
imp 24478 89
all 24479
imp 24480 89
imp 13937 89
all 24482
imp 1672 89
all 24484
imp 24485 89
= 291 363
imp 24487 89
all 24488
imp 24489 89
imp 24490 89
imp 361 24491
imp 24492 89
imp 24493 89
all 24494
imp 24495 89
all 24496
spec 1336 263 4630
spec 24497 127 24498
spec 24486 5 24499
imp 13998 24180
imp 1748 24501
all 24502
all 24503
imp 24504 89
all 24505
imp 24506 89
= 5 7689
imp 24508 89
all 24509
imp 24510 89
imp 24511 89
imp 7687 24512
imp 24513 89
imp 24299 24180
imp 1657 24515
all 24516
all 24517
imp 24518 89
imp 24514 24519
imp 24520 89
imp 24521 89
all 24522
= 231 263
imp 24524 89
all 24525
imp 24526 89
= 59 471
imp 24528 89
all 24529
imp 24530 89
imp 15762 24531
imp 1246 24532
all 24533
= 5 7806
imp 24535 89
all 24536
imp 24537 89
imp 24538 89
imp 7804 24539
imp 24540 89
= 471 1697
imp 24542 89
all 24543
imp 24544 89
imp 24545 89
imp 1695 24546
imp 24547 89
= 112 1697
imp 24549 89
all 24550
imp 24551 89
imp 24552 89
imp 1695 24553
imp 24554 89
imp 24548 24555
imp 2111 24556
all 24557
all 24558
imp 24559 89
imp 24541 24560
imp 24561 89
imp 24562 89
all 24563
imp 24564 89
imp 15762 24565
imp 24534 24566
imp 24527 24567
= 231 471
imp 24569 89
all 24570
imp 24571 89
= 59 310
imp 24573 89
all 24574
imp 24575 89
imp 1281 24576
imp 1246 24577
all 24578
= 5 7644
imp 24580 89
all 24581
imp 24582 89
imp 24583 89
imp 7642 24584
imp 24585 89
= 310 13991
imp 24587 89
all 24588
imp 24589 89
imp 24590 89
imp 13989 24591
imp 24592 89
= 112 13991
imp 24594 89
all 24595
imp 24596 89
imp 24597 89
imp 13989 24598
imp 24599 89
imp 24593 24600
imp 1491 24601
all 24602
all 24603
imp 24604 89
imp 24586 24605
imp 24606 89
imp 24607 89
all 24608
imp 24609 89
imp 24118 24610
imp 24579 24611
imp 24572 24612
all 24613
= 274 1499
imp 24615 89
all 24616
imp 24617 89
imp 24618 89
imp 1497 24619
imp 24620 89
imp 24621 1513
imp 1491 24622
all 24623
all 24624
imp 24625 89
imp 1487 24626
imp 24627 89
imp 24628 89
all 24629
imp 24630 89
imp 1281 24631
imp 1480 24632
imp 1473 24633
all 24634
all 24635
spec 1529 5 4630
spec 24636 112 24637
spec 24614 17 24638
spec 24568 1 24639
mp 1359 24640 4630
= 8 310
imp 24642 89
all 24643
imp 24644 89
imp 24645 24531
imp 1246 24646
spec 24647 1 4630
mp 1246 24648 4630
imp 23980 108
imp 14909 24650
spec 125 1 4630
spec 124 112 24652
spec 24651 263 24653
mp 1363 24654 4630
mp 12186 24655 4630
mp 24118 24649 24656
intro 24657
intro 24658
gen 24659
mp 1370 24641 24660
= 2937 127
imp 24662 89
all 24663
imp 24664 89
imp 22567 108
imp 14123 24666
spec 124 471 24652
spec 24667 112 24668
imp 7975 8113
= 8 291
imp 24671 89
all 24672
imp 24673 89
imp 1704 24674
all 24675
= 8 1120
imp 24677 89
all 24678
imp 24679 89
imp 23759 24680
all 24681
all 24682
spec 1534 471 4630
spec 24683 263 24684
spec 24676 17 24685
spec 24670 1 24686
mp 13937 24687 4630
mp 24645 24669 24688
mp 24665 24689 4630
mp 1363 24661 24690
imp 14021 24555
imp 13451 24692
all 24693
all 24694
imp 24695 89
all 24696
imp 24697 89
spec 24696 1 4630
= 5 263
imp 24700 89
= 273 310
imp 24702 89
all 24703
imp 24704 89
= 471 23860
imp 24706 89
all 24707
imp 24708 89
imp 24709 89
imp 23859 24710
imp 24711 89
= 127 23860
imp 24713 89
all 24714
imp 24715 89
imp 24716 89
imp 23859 24717
imp 24718 89
imp 24712 24719
imp 24705 24720
= 263 13991
imp 24722 89
all 24723
imp 24724 89
imp 24725 89
imp 13989 24726
imp 24727 89
imp 24593 24728
imp 467 24729
all 24730
spec 24731 5 4630
spec 24721 1 24732
mp 1657 24733 4630
* 256 1120
s 24735
= 7 24736
imp 24737 89
all 24738
imp 24739 89
* 1 24736
+ 24741 5
= 333 24742
imp 24743 89
all 24744
imp 24745 89
imp 24746 89
imp 24740 24747
imp 24748 89
imp 24749 24712
imp 24705 24750
imp 12732 24593
imp 467 24752
all 24753
spec 24754 5 4630
spec 24751 1 24755
mp 1657 24756 4630
mp 13998 24757 4630
mp 24299 24734 24758
intro 24759
spec 14127 263 14128
spec 14134 263 14135
mp 1748 24762 4630
mp 12015 24761 24763
mp 24701 24764 4630
mp 1657 24760 24765
mp 24180 4630 24766
intro 24767
* 6 274
s 24769
= 169 24770
imp 24771 89
all 24772
imp 24773 89
* 1 24770
+ 24775 17
= 127 24776
imp 24777 89
all 24778
imp 24779 89
imp 24780 89
imp 24774 24781
imp 24782 89
subst 14162 5 263 4630 14164
* 472 291
s 24785
= 7 24786
imp 24787 89
all 24788
imp 24789 89
* 1 24786
+ 24791 5
= 1120 24792
imp 24793 89
all 24794
imp 24795 89
imp 24796 89
imp 24790 24797
imp 24798 89
* 1159 274
s 24800
= 7 24801
imp 24802 89
all 24803
imp 24804 89
* 1 24801
+ 24806 5
= 127 24807
imp 24808 89
all 24809
imp 24810 89
imp 24811 89
imp 24805 24812
imp 24813 89
= 434 24786
imp 24815 89
all 24816
imp 24817 89
+ 24791 127
= 1120 24819
imp 24820 89
all 24821
imp 24822 89
imp 24823 89
imp 24818 24824
imp 24825 89
= 395 11930
imp 24827 89
all 24828
imp 24829 89
+ 11935 263
= 333 24831
imp 24832 89
all 24833
imp 24834 89
imp 24835 89
imp 24830 24836
imp 24837 89
imp 11943 17227
imp 24838 24839
= 169 3010
imp 24841 89
all 24842
imp 24843 89
+ 3015 17
= 837 24845
imp 24846 89
all 24847
imp 24848 89
imp 24849 89
imp 24844 24850
imp 24851 89
imp 3023 104
imp 24852 24853
all 24854
* 256 837
s 24856
= 169 24857
imp 24858 89
all 24859
imp 24860 89
* 1 24857
+ 24862 17
= 299 24863
imp 24864 89
all 24865
imp 24866 89
imp 24867 89
imp 24861 24868
imp 24869 89
= 7 24857
imp 24871 89
all 24872
imp 24873 89
+ 24862 5
= 299 24875
imp 24876 89
all 24877
imp 24878 89
imp 24879 89
imp 24874 24880
imp 24881 89
imp 24882 104
imp 24870 24883
all 24884
all 24885
= 435 265
imp 24887 89
all 24888
imp 24889 89
imp 24890 89
imp 262 24891
imp 24892 89
= 435 1592
imp 24894 89
all 24895
imp 24896 89
imp 24897 89
imp 1591 24898
imp 24899 89
imp 24900 104
imp 24893 24901
all 24902
all 24903
all 24904
spec 1605 291 4630
spec 24905 274 24906
spec 24886 263 24907
spec 24855 112 24908
spec 24840 1 24909
mp 24826 24910 4630
mp 24799 24911 4630
subst 24814 112 1 24912 4630
intro 24913
* 6 1120
s 24915
= 169 24916
imp 24917 89
all 24918
imp 24919 89
* 1 24916
+ 24921 17
= 333 24922
imp 24923 89
all 24924
imp 24925 89
imp 24926 89
imp 24920 24927
imp 24928 89
subst 21919 263 5 24784 21968
subst 24929 5 263 24930 4630
mp 24799 24914 24931
subst 24783 263 5 24784 24932
mp 24180 4630 24933
intro 24934
mp 24701 24768 24935
intro 24936
dne 24937
intro 24938
intro 24939
gen 24940
gen 24941
mp 24504 24699 24942
intro 24943
intro 24944
mp 24518 4630 4630
intro 24946
intro 24947
mp 24520 4630 24948
intro 24949
dne 24950
mp 24518 24945 24951
intro 24952
mp 24514 4630 4630
intro 24954
intro 24955
mp 24520 4630 24956
intro 24957
dne 24958
mp 24514 24953 24959
intro 24960
mp 24521 24961 4630
mp 24698 4630 24962
intro 24963
gen 24964
mp 24523 24691 24965
intro 24966
dne 24967
mp 24507 4630 24968
intro 24969
gen 24970
mp 24483 24500 24971
intro 24972
dne 24973
mp 24481 4630 24974
intro 24975
gen 24976
mp 24425 24470 24977
intro 24978
dne 24979
intro 24980
= 25 168
imp 24982 89
all 24983
imp 24984 89
imp 186 108
imp 24985 24986
spec 124 193 24652
spec 24987 17 24988
spec 102 1 4630
mp 102 24989 24990
mp 1418 24991 4630
mp 1281 24981 24992
intro 24993
intro 24994
gen 24995
mp 24445 24469 24996
mp 24428 24432 24997
intro 24998
intro 24999
intro 25000
gen 25001
gen 25002
gen 25003
gen 25004
mp 1639 24415 25005
intro 25006
+ 1450 5
= 25008 263
imp 25009 89
all 25010
imp 25011 89
imp 25012 89
imp 1591 25013
imp 25014 89
+ 1450 17
= 25016 263
imp 25017 89
all 25018
imp 25019 89
imp 25020 89
imp 262 25021
imp 25022 89
* 7683 1
+ 25024 112
= 25025 471
imp 25026 89
all 25027
imp 25028 89
imp 25029 89
imp 7919 25030
imp 25031 89
+ 25024 5
= 25033 471
imp 25034 89
all 25035
imp 25036 89
imp 25037 89
imp 7979 25038
imp 25039 89
imp 25040 14124
imp 25032 25041
* 7800 1
+ 25043 17
= 25044 310
imp 25045 89
all 25046
imp 25047 89
imp 25048 89
imp 7804 25049
imp 25050 89
= 7 7800
imp 25052 89
all 25053
imp 25054 89
+ 25043 5
= 25056 310
imp 25057 89
all 25058
imp 25059 89
imp 25060 89
imp 25055 25061
imp 25062 89
imp 25063 104
imp 25051 25064
all 25065
= 1562 274
imp 25067 89
all 25068
imp 25069 89
imp 25070 89
imp 1561 25071
imp 25072 89
= 1305 274
imp 25074 89
all 25075
imp 25076 89
imp 25077 89
imp 1303 25078
imp 25079 89
imp 25080 104
imp 25073 25081
all 25082
all 25083
spec 1581 127 4630
spec 25084 356 25085
spec 25066 5 25086
spec 25042 1 25087
imp 7987 25040
* 1493 1
+ 25090 5
= 25091 310
imp 25092 89
all 25093
imp 25094 89
imp 25095 89
imp 1497 25096
imp 25097 89
imp 1506 25098
all 25099
= 274 363
imp 25101 89
all 25102
imp 25103 89
imp 25104 89
imp 361 25105
imp 25106 89
= 1319 274
imp 25108 89
all 25109
imp 25110 89
imp 25111 89
imp 361 25112
imp 25113 89
imp 25107 25114
all 25115
all 25116
spec 1586 127 4630
spec 25117 112 25118
spec 25100 17 25119
spec 25089 5 25120
mp 272 25121 4630
mp 25023 25088 25122
spec 25089 1 25120
mp 1599 25124 4630
mp 25015 25123 25125
intro 25126
intro 25127
gen 25128
gen 25129
gen 25130
gen 25131
gen 25132
mp 1606 25007 25133
intro 25134
mp 361 4630 4630
intro 25136
intro 25137
mp 369 4630 25138
intro 25139
dne 25140
mp 361 4630 25141
mp 367 4630 4630
intro 25143
intro 25144
mp 369 4630 25145
intro 25146
dne 25147
spec 25018 1 4630
* 258 5
+ 25150 17
= 25151 1
subst 21972 127 363 4630 22084
= 25151 42
= 1450 264
spec 66 357 4630
spec 25155 1 25156
refl 1319
law 25158
subst 25154 1318 362 25157 25159
subst 25152 363 127 25153 25160
mp 1320 25149 25161
intro 25162
mp 25020 4630 25163
intro 25164
gen 25165
mp 366 25148 25166
intro 25167
dne 25168
mp 1323 25142 25169
intro 25170
intro 25171
gen 25172
gen 25173
gen 25174
gen 25175
mp 1587 25135 25176
intro 25177
imp 1548 89
all 25179
+ 1543 17
= 1544 25181
= 22062 24233
imp 25183 17138
spec 22070 17 22071
spec 25184 1543 25185
+ 19340 127
= 25187 1
+ 18202 112
+ 19340 112
= 25189 25190
imp 1281 14124
imp 121 25192
spec 214 5 4630
spec 25193 1 25194
= 273 394
imp 25196 89
all 25197
imp 25198 89
+ 2115 112
= 25200 471
+ 18202 127
= 25202 471
imp 25203 204
imp 25201 25204
imp 15281 25205
+ 473 127
= 25207 310
+ 19739 263
= 25209 310
imp 25210 204
imp 25208 25211
imp 15413 25212
all 25213
= 12177 275
imp 25215 89
all 25216
imp 25217 89
+ 1160 263
= 25219 274
+ 19579 17
= 25221 274
imp 25222 204
imp 25220 25223
imp 25218 25224
all 25225
all 25226
+ 276 112
= 25228 291
* 275 1
+ 25230 17
= 25231 291
imp 25232 204
imp 25229 25233
imp 16276 25234
all 25235
all 25236
all 25237
= 1544 1120
= 1547 1120
imp 25240 204
imp 25239 25241
imp 1542 25242
all 25243
all 25244
all 25245
all 25246
spec 1556 263 4630
spec 25247 127 25248
spec 25238 17 25249
spec 25227 112 25250
spec 25214 1 25251
spec 25206 5 25252
mp 25199 25253 4630
mp 1548 25254 4630
mp 1545 25255 4630
mp 108 25195 25256
= 25187 471
= 25189 471
imp 25259 1281
imp 25258 25260
imp 15919 25261
+ 473 263
= 25263 310
+ 19739 127
= 25265 310
imp 25266 204
imp 25264 25267
imp 16044 25268
all 25269
+ 1160 471
= 25271 274
imp 25272 25223
imp 16173 25273
all 25274
all 25275
spec 25238 112 25249
spec 25276 17 25277
spec 25270 5 25278
spec 25262 1 25279
mp 1542 25280 4630
mp 1545 25281 4630
mp 1548 25282 4630
mp 204 25257 25283
subst 14162 5 1 25284 14164
subst 8164 1 5 25285 8166
refl 25181
law 25287
subst 25191 5 1 25286 25288
= 1 25200
refl 1547
law 25291
subst 25290 1547 263 4630 25292
subst 21956 1547 25181 25289 25293
subst 25188 263 25181 25294 4630
mp 25182 25186 25295
mp 15745 4630 25296
intro 25297
gen 25298
mp 25180 4630 25299
intro 25300
dne 25301
mp 37 4630 25302
intro 25303
gen 25304
mp 1565 4630 25305
intro 25306
dne 25307
intro 25308
mp 1573 4630 4630
intro 25310
intro 25311
mp 1575 4630 25312
intro 25313
dne 25314
mp 1573 25309 25315
intro 25316
mp 1303 4630 4630
intro 25318
intro 25319
mp 1575 4630 25320
intro 25321
dne 25322
mp 1303 25317 25323
intro 25324
mp 1576 25325 4630
intro 25326
mp 1566 4630 4630
intro 25328
intro 25329
mp 1568 4630 25330
intro 25331
dne 25332
mp 1566 25327 25333
intro 25334
mp 1561 4630 4630
intro 25336
intro 25337
mp 1568 4630 25338
intro 25339
dne 25340
mp 1561 25335 25341
intro 25342
mp 1569 25343 4630
intro 25344
intro 25345
gen 25346
gen 25347
gen 25348
gen 25349
mp 1582 25178 25350
intro 25351
s 25187
+ 25353 1
= 25354 25187
imp 25355 89
all 25356
imp 25357 89
spec 181 1544 4630
+ 25200 1
= 25360 25187
imp 25361 89
all 25362
imp 25363 89
= 25354 25200
imp 25365 89
all 25366
imp 25367 89
+ 19343 263
s 25369
+ 25370 1
+ 19339 127
= 25371 25372
imp 25373 89
all 25374
imp 25375 89
+ 25372 1
= 25377 5
imp 25378 89
all 25379
imp 25380 89
= 25371 5
imp 25382 89
all 25383
imp 25384 89
imp 25381 25385
imp 25376 25386
* 1159 127
+ 25388 471
s 25389
+ 25390 1
= 25391 17
imp 25392 89
all 25393
imp 25394 89
= 25391 5
imp 25396 89
all 25397
imp 25398 89
imp 108 25399
imp 25395 25400
all 25401
s 1544
spec 125 25403 4630
spec 25402 1547 25404
spec 25387 1544 25405
+ 19340 394
+ 25407 1
= 25408 25200
imp 25409 89
all 25410
imp 25411 89
= 25354 25407
imp 25413 89
all 25414
imp 25415 89
+ 19343 472
= 25371 25417
imp 25418 89
all 25419
imp 25420 89
+ 25417 1
= 25422 5
imp 25423 89
all 25424
imp 25425 89
imp 25426 25385
imp 25421 25427
+ 1543 433
spec 25402 25429 25404
spec 25428 1547 25430
+ 19340 433
+ 25432 1
= 25433 25407
imp 25434 89
all 25435
imp 25436 89
= 25354 25432
imp 25438 89
all 25439
imp 25440 89
+ 19343 394
= 25371 25442
imp 25443 89
all 25444
imp 25445 89
+ 25442 1
= 25447 5
imp 25448 89
all 25449
imp 25450 89
imp 25451 25385
imp 25446 25452
+ 1543 256
spec 25402 25454 25404
spec 25453 25429 25455
= 25403 25454
= 25353 1
imp 25458 25385
spec 110 25403 4630
spec 25459 25454 25460
= 1 25432
addS 1543 112
law 25463
refl 25454
law 25465
subst 25462 25454 25403 25464 25466
mp 25457 25461 25467
mp 25441 25456 25468
+ 19340 1
= 25470 19340
imp 25471 89
all 25472
imp 25473 89
+ 19343 1
= 25475 19343
imp 25476 89
all 25477
imp 25478 89
+ 19343 5
= 25447 25480
imp 25481 89
all 25482
imp 25483 89
imp 15758 25484
imp 25479 25485
+ 25388 1
= 25487 25388
imp 25488 89
all 25489
imp 25490 89
+ 25388 17
+ 25492 1
+ 25388 5
= 25493 25494
imp 25495 89
all 25496
imp 25497 89
imp 108 25498
imp 25491 25499
all 25500
+ 14296 1
= 25502 112
imp 25503 89
all 25504
imp 25505 89
+ 14296 17
+ 25507 1
= 25508 135
imp 25509 89
all 25510
imp 25511 89
imp 108 25512
imp 25506 25513
all 25514
all 25515
spec 144 1543 4630
spec 25516 1543 25517
spec 25501 256 25518
spec 25486 433 25519
spec 92 1543 4630
mp 25474 25520 25521
mp 1542 25522 4630
mp 25437 25469 25523
mp 25416 25431 25524
+ 2115 1
= 25526 25200
imp 25527 89
all 25528
imp 25529 89
= 25408 2115
imp 25531 89
all 25532
imp 25533 89
= 25422 19339
imp 25535 89
all 25536
imp 25537 89
+ 19339 1
= 25539 5
imp 25540 89
all 25541
imp 25542 89
imp 25543 25426
imp 25538 25544
+ 25388 1159
+ 25546 1
= 25547 17
imp 25548 89
all 25549
imp 25550 89
= 25547 5
imp 25552 89
all 25553
imp 25554 89
imp 108 25555
imp 25551 25556
all 25557
spec 125 25429 4630
spec 25558 1546 25559
spec 25545 1547 25560
* 394 168
+ 25562 1
= 25563 2115
imp 25564 89
all 25565
imp 25566 89
= 25408 25562
imp 25568 89
all 25569
imp 25570 89
* 472 256
= 25422 25572
imp 25573 89
all 25574
imp 25575 89
+ 25572 1
= 25577 5
imp 25578 89
all 25579
imp 25580 89
imp 25581 25426
imp 25576 25582
* 433 6
spec 25558 25584 25559
spec 25583 1546 25585
= 25429 25584
= 25407 1
imp 25588 25426
spec 110 25429 4630
spec 25589 25584 25590
= 1 25562
mulS 433 5
law 25593
refl 25584
law 25595
subst 25592 25584 25429 25594 25596
mp 25587 25591 25597
mp 25571 25586 25598
= 25577 473
imp 25600 89
all 25601
imp 25602 89
imp 13912 25603
imp 22714 25604
= 1853 1159
imp 25606 89
all 25607
imp 25608 89
+ 18205 1
= 25610 1160
imp 25611 89
all 25612
imp 25613 89
imp 108 25614
imp 25609 25615
all 25616
+ 8539 1
= 25618 148
imp 25619 89
all 25620
imp 25621 89
imp 108 25622
imp 15480 25623
all 25624
all 25625
spec 157 433 4630
spec 25626 433 25627
spec 25617 6 25628
spec 25605 1 25629
mp 22710 25630 22748
mp 186 25631 4630
mp 25567 25599 25632
mp 25534 25561 25633
= 1547 1547
spec 25528 17 4630
mp 25635 25636 25292
intro 25637
mp 25530 25634 25638
mp 25412 25525 25639
mp 25368 25406 25640
= 1547 1544
= 25200 1
imp 25643 25381
spec 110 1547 4630
spec 25644 1544 25645
= 1 25187
refl 1544
law 25648
subst 25647 1544 263 4630 25649
subst 25643 263 1544 25650 4630
mp 25642 25646 25651
mp 25364 25641 25652
mp 25358 25359 25653
intro 25654
mp 186 25655 22922
intro 25656
dne 25657
intro 25658
intro 25659
intro 25660
gen 25661
gen 25662
gen 25663
gen 25664
gen 25665
gen 25666
mp 1557 25352 25667
intro 25668
imp 8164 89
spec 209 5 8114
imp 1289 1281
spec 206 5 4630
spec 25672 1 25673
mp 200 25674 4630
mp 204 25671 25675
imp 14124 121
spec 110 5 4630
spec 25677 1 25678
subst 8164 1 5 4630 8166
mp 104 25679 25680
mp 108 4630 25681
intro 25682
mp 25670 25676 25683
intro 25684
gen 25685
gen 25686
mp 1538 25669 25687
intro 25688
+ 5 362
= 25690 127
spec 14907 362 4630
* 5 258
+ 17 25693
= 25694 1
= 25 42
spec 15 5 4630
spec 25696 362 25697
subst 25695 363 127 25153 25698
mp 25691 25692 25699
intro 25700
mp 14909 4630 25701
intro 25702
gen 25703
mp 366 25148 25704
intro 25705
dne 25706
intro 25707
gen 25708
gen 25709
gen 25710
gen 25711
mp 1535 25689 25712
intro 25713
* 6 263
s 25715
* 25716 1
* 7683 17
s 25718
= 25717 25719
imp 25720 89
all 25721
imp 25722 89
imp 16611 25723
all 25724
imp 25725 89
all 25726
imp 204 1367
imp 1246 25728
all 25729
* 6 471
s 25731
* 25732 1
* 7597 17
s 25734
= 25733 25735
imp 25736 89
all 25737
imp 25738 89
imp 1418 25739
all 25740
imp 25741 89
all 25742
imp 25743 89
imp 25730 25744
imp 1359 25745
spec 1435 17 4630
spec 25746 5 25747
mp 1473 25748 4630
mp 1480 25749 4630
= 5 7920
imp 25751 89
all 25752
imp 25753 89
imp 25754 89
imp 7919 25755
imp 25756 89
imp 1672 24180
imp 1657 25758
all 25759
all 25760
imp 25761 89
imp 25757 25762
imp 25763 89
imp 25764 89
all 25765
imp 25766 89
s 25150
* 257 263
+ 25769 17
* 25768 25770
+ 263 25771
= 25772 265
imp 25773 89
all 25774
imp 25775 89
imp 25776 89
imp 262 25777
imp 25778 89
* 7800 112
s 25780
* 7799 310
+ 25782 127
* 25781 25783
+ 310 25784
= 25785 1499
imp 25786 89
all 25787
imp 25788 89
imp 25789 89
imp 1497 25790
imp 25791 89
imp 1506 25792
imp 1491 25793
all 25794
all 25795
imp 25796 89
imp 25779 25797
imp 25798 89
s 1318
* 356 127
+ 25801 5
* 25800 25802
+ 127 25803
spec 25765 25804 4630
= 25 257
imp 25806 89
all 25807
imp 25808 89
imp 121 14133
spec 175 5 4630
spec 25810 356 25811
= 128 257
imp 25813 89
all 25814
imp 25815 89
imp 23980 121
imp 11998 25817
= 128 17
imp 25819 89
all 25820
imp 25821 89
imp 108 1610
imp 25822 25823
all 25824
spec 125 5 4630
spec 25825 112 25826
spec 25818 356 25827
mp 12418 25828 4630
+ 7555 1
= 25830 257
imp 25831 89
all 25832
imp 25833 89
= 128 7555
imp 25835 89
all 25836
imp 25837 89
* 51 263
= 12001 25839
imp 25840 89
all 25841
imp 25842 89
+ 25839 1
= 25844 5
imp 25845 89
all 25846
imp 25847 89
imp 25848 23980
imp 25843 25849
imp 108 23987
imp 12021 25851
all 25852
spec 125 112 4630
spec 25853 7532 25854
spec 25850 356 25855
= 112 7532
imp 17227 23980
spec 110 112 4630
spec 25858 7532 25859
= 1 7555
spec 56 112 4630
refl 7532
law 25863
subst 25861 7532 112 25862 25864
mp 25857 25860 25865
mp 25838 25856 25866
= 25844 1543
imp 25868 89
all 25869
imp 25870 89
imp 23980 25871
imp 18067 25872
= 231 394
imp 25874 89
all 25875
imp 25876 89
+ 7570 1
= 25878 2115
imp 25879 89
all 25880
imp 25881 89
imp 108 25882
imp 25877 25883
all 25884
= 25878 148
imp 25886 89
all 25887
imp 25888 89
imp 108 25889
imp 1473 25890
all 25891
all 25892
spec 157 51 4630
spec 25893 168 25894
spec 25885 112 25895
spec 25873 112 25896
mp 18063 25897 18076
spec 92 112 4630
mp 16444 25898 25899
mp 25834 25867 25900
mp 25816 25829 25901
mp 25809 25812 25902
mp 262 4630 25903
* 1 25802
+ 25905 127
* 25906 357
+ 25907 5
= 25804 25908
spec 25774 25906 4630
s 1450
* 25911 25770
+ 263 25912
* 1 25770
+ 25914 263
* 25915 258
+ 25916 17
= 25913 25917
s 25024
* 7682 471
+ 25920 5
* 25919 25921
+ 471 25922
* 1 25921
+ 25924 471
* 25925 7683
+ 25926 5
= 25923 25927
all 25928
s 25043
* 7799 17
+ 25931 5
* 25930 25932
+ 17 25933
* 1 25932
+ 25935 17
* 25936 7800
+ 25937 5
= 25934 25938
all 25939
all 25940
spec 1448 356 4630
spec 25941 127 25942
spec 25929 5 25943
spec 25918 1 25944
mp 25909 25910 25945
intro 25946
mp 25776 25904 25947
intro 25948
mp 25779 4630 25949
= 25090 25784
imp 25951 89
all 25952
imp 25953 89
* 7638 1
= 25955 5
imp 25956 89
all 25957
imp 25958 89
= 8321 7644
imp 25960 89
all 25961
imp 25962 89
imp 25963 89
imp 7642 25964
imp 25965 89
imp 25959 25966
imp 7651 25967
+ 25920 112
* 25719 25969
= 169 23768
imp 25971 89
all 25972
imp 25973 89
+ 23773 17
= 291 25975
imp 25976 89
all 25977
imp 25978 89
imp 25979 89
imp 25974 25980
imp 25981 89
* 23768 1
= 25983 5
imp 25984 89
all 25985
imp 25986 89
+ 291 5
= 25988 25975
imp 25989 89
all 25990
imp 25991 89
imp 25992 89
imp 25974 25993
imp 25994 89
imp 25987 25995
imp 25982 25996
all 25997
= 169 24307
imp 25999 89
all 26000
imp 26001 89
+ 24312 17
= 1120 26003
imp 26004 89
all 26005
imp 26006 89
imp 26007 89
imp 26002 26008
imp 26009 89
* 24307 1
= 26011 5
imp 26012 89
all 26013
imp 26014 89
+ 1120 5
= 26016 26003
imp 26017 89
all 26018
imp 26019 89
imp 26020 89
imp 26002 26021
imp 26022 89
imp 26015 26023
imp 26010 26024
all 26025
all 26026
= 333 265
imp 26028 89
all 26029
imp 26030 89
imp 26031 89
imp 262 26032
imp 26033 89
+ 333 5
= 26035 265
imp 26036 89
all 26037
imp 26038 89
imp 26039 89
imp 262 26040
imp 26041 89
imp 1454 26042
imp 26034 26043
all 26044
all 26045
all 26046
spec 1468 471 4630
spec 26047 263 26048
spec 26027 5 26049
spec 25998 1 26050
spec 25968 25970 26051
mp 1506 26052 4630
= 25090 25781
imp 26054 89
all 26055
imp 26056 89
* 472 310
s 26058
* 26059 127
s 26060
= 25955 26061
imp 26062 89
all 26063
imp 26064 89
* 26061 5
= 25955 26066
imp 26067 89
all 26068
imp 26069 89
imp 26065 26070
= 25983 17
imp 26072 89
all 26073
imp 26074 89
= 25983 69
imp 26076 89
all 26077
imp 26078 89
imp 26075 26079
all 26080
spec 1266 25716 4630
spec 26081 25719 26082
spec 26071 25969 26083
* 6 310
s 26085
* 26086 1
= 26087 26061
imp 26088 89
all 26089
imp 26090 89
imp 3071 26091
spec 26092 5 4630
mp 1491 26093 4630
mp 26057 26084 26094
mp 25954 26053 26095
intro 26096
intro 26097
gen 26098
gen 26099
mp 25796 25950 26100
intro 26101
mp 25799 25805 26102
intro 26103
mp 25767 4630 26104
intro 26105
gen 26106
mp 25727 25750 26107
intro 26108
dne 26109
intro 26110
intro 26111
intro 26112
gen 26113
gen 26114
gen 26115
gen 26116
mp 1530 25714 26117
intro 26118
mp 262 4630 4630
intro 26120
intro 26121
mp 271 4630 26122
intro 26123
dne 26124
mp 262 4630 26125
mp 269 4630 4630
intro 26127
intro 26128
mp 271 4630 26129
intro 26130
dne 26131
+ 471 17
= 26133 7920
imp 26134 89
all 26135
imp 26136 89
= 25024 17
imp 26138 89
all 26139
+ 7805 127
= 2206 26141
imp 26142 89
all 26143
imp 26144 89
* 8 7683
+ 26146 112
= 26133 26147
spec 26143 8 4630
* 18 7800
+ 26150 127
= 24233 26151
* 5 7683
+ 26153 112
subst 7594 471 26154 4630 21915
* 17 7800
+ 26156 127
+ 26157 1
= 26158 26151
* 7800 5
= 1 26160
refl 25024
law 26162
subst 26161 25024 17 4630 26163
subst 15768 17 25024 26164 15770
+ 26157 26160
= 26166 1
* 1 19997
+ 2747 112
+ 19998 26169
+ 5 26170
+ 20522 26171
+ 26168 26172
+ 1 26173
= 1 26151
= 26151 1
+ 19998 2747
+ 5 26177
+ 20522 26178
+ 26168 26179
+ 1 26180
+ 26181 112
+ 20017 17254
+ 17 26183
+ 13409 26184
+ 21225 26185
+ 5 26186
+ 26187 127
= 26188 1
+ 26180 112
+ 1 26190
+ 26186 127
+ 5 26192
= 26193 8
= 26192 1
+ 26179 112
+ 26168 26196
+ 26185 127
+ 21225 26198
+ 21225 1
= 26199 26200
= 26198 1
+ 26178 112
+ 20522 26203
+ 26184 127
+ 13409 26205
+ 13409 1
= 26206 26207
= 26205 1
+ 26177 112
+ 5 26210
+ 26183 127
+ 17 26212
= 26213 25
+ 26183 1
+ 17254 1
+ 20017 26216
= 26215 26217
+ 20152 5
+ 26219 1
+ 20152 8
= 26220 26221
all 26222
spec 23 19998 4630
spec 26223 2747 26224
spec 26218 112 26225
refl 26211
law 26227
subst 26214 26210 26170 26226 26228
+ 26184 1
+ 17 26215
= 26230 26231
+ 112 8
= 159 26233
all 26234
spec 23 5 4630
spec 26235 26177 26236
spec 26232 112 26237
subst 26209 26211 26171 26229 26238
refl 26204
law 26240
subst 26208 26203 26171 26239 26241
+ 26185 1
+ 13409 26230
= 26243 26244
+ 17914 5
+ 26246 1
+ 17914 8
= 26247 26248
all 26249
spec 23 20522 4630
spec 26250 26178 26251
spec 26245 112 26252
subst 26202 26204 26172 26242 26253
refl 26197
law 26255
subst 26201 26196 26172 26254 26256
+ 26186 1
+ 21225 26243
= 26258 26259
+ 21231 5
+ 26261 1
+ 21231 8
= 26262 26263
all 26264
spec 23 26168 4630
spec 26265 26179 26266
spec 26260 112 26267
subst 26195 26197 26173 26257 26268
refl 26191
law 26270
subst 26194 26190 26173 26269 26271
+ 26187 1
+ 5 26258
= 26273 26274
spec 23 1 4630
spec 22 26180 26276
spec 26275 112 26277
subst 26189 26191 26174 26272 26278
= 26151 22062
= 26150 1
+ 19997 263
+ 51 26282
* 13 26283
+ 5 17
+ 19990 471
+ 51 26286
* 26285 26287
= 26288 1
+ 26168 20522
+ 1 26290
+ 26291 26178
+ 21225 13409
+ 5 26293
+ 26294 26184
= 26295 1
+ 26290 26178
+ 1 26297
+ 26293 26184
+ 5 26299
= 26300 8
+ 26293 1
+ 21225 26207
= 26302 26303
spec 26265 20522 26266
spec 26304 26178 26305
refl 26298
law 26307
subst 26301 26297 26180 26306 26308
+ 26294 1
+ 5 26302
= 26310 26311
spec 22 26290 26276
spec 26312 26178 26313
subst 26296 26298 26181 26309 26314
* 1 26283
* 5 26283
+ 26316 26317
* 5 26287
* 17 26287
+ 26319 26320
= 26321 1
+ 26291 26317
+ 26294 26320
= 26324 26310
= 26320 1
* 5 26282
+ 17104 26327
* 17 51
* 17 26286
+ 26329 26330
= 26331 1
+ 5 26327
+ 17 26330
= 26334 25
+ 19990 1
* 17 26336
+ 20017 70
= 26337 26338
spec 21173 19997 21174
spec 26339 263 26340
refl 26333
law 26342
subst 26335 26327 26177 26341 26343
+ 1 26330
= 26331 26345
spec 53 5 4630
refl 26328
law 26348
subst 26346 17104 5 26347 26349
subst 26332 26333 26178 26344 26350
* 17 231
+ 26329 70
= 26352 26353
spec 21173 51 21174
spec 26354 26282 26355
subst 26326 26328 26178 26351 26356
refl 26323
law 26358
subst 26325 26317 26178 26357 26359
+ 1 26320
= 26321 26361
= 26319 1
* 1 26282
+ 52 26364
* 5 26286
+ 17104 26366
= 26367 1
+ 1 26364
+ 5 26366
= 26370 8
* 5 26336
+ 21225 59
= 26372 26373
spec 74 1 4630
spec 73 19997 26375
spec 26374 263 26376
refl 26369
law 26378
subst 26371 26364 26290 26377 26379
+ 1 26366
= 26367 26381
refl 26365
law 26383
subst 26382 52 1 17107 26384
subst 26368 26369 26291 26380 26385
* 5 231
+ 17104 59
= 26387 26388
spec 73 51 26375
spec 26389 26282 26390
subst 26363 26365 26291 26386 26391
refl 26318
law 26393
subst 26362 26316 26291 26392 26394
subst 26322 26323 26292 26360 26395
* 26285 1
+ 59 70
= 26397 26398
spec 80 1 4630
spec 79 5 26400
spec 26399 26283 26401
subst 26289 26318 26292 26396 26402
subst 26289 26292 26181 26315 26403
* 13 7683
* 26285 7800
= 26406 26397
= 7800 1
+ 26282 51
+ 26286 51
= 26410 1
+ 19997 19152
+ 19990 231
+ 51 26336
= 26413 26414
+ 20019 8
+ 20019 1
+ 5 26417
= 26416 26418
all 26419
spec 34 19997 4630
spec 26420 51 26421
spec 26415 263 26422
+ 19997 19181
+ 19990 19047
= 26425 26336
refl 26424
law 26427
subst 26426 19181 19152 19184 26428
+ 26286 1
+ 19990 1859
= 26430 26431
+ 20019 5
+ 26433 1
= 26434 26416
all 26435
spec 23 19997 4630
spec 26436 263 26437
spec 26432 51 26438
subst 26411 26424 26412 26429 26439
subst 26411 26412 26283 26423 26440
s 26282
= 1 26410
+ 26282 0
s 26444
+ 26286 0
s 26446
= 26447 193
add0 26282
law 26449
refl 26445
law 26451
subst 26448 26444 26282 26450 26452
addS 26282 0
law 26454
subst 26411 26445 26442 26453 26455
refl 26409
law 26457
subst 26443 26409 26442 26456 26458
= 7800 193
= 7799 1
+ 51 127
* 26462 263
* 19152 471
= 26464 1
+ 263 19997
spec 19182 19997 19183
+ 25839 19997
* 51 471
+ 26469 19990
+ 1 19990
= 26470 26471
spec 56 263 4630
refl 26468
law 26474
subst 26472 25839 263 26473 26475
= 21180 21182
spec 19426 127 19427
spec 26477 263 26478
subst 26465 26468 26466 26476 26479
subst 26465 26466 26282 26467 26480
= 7799 17246
= 394 1
+ 127 51
spec 21632 51 21633
= 1 19181
= 19181 1
s 16931
= 19188 193
add0 127
law 26490
refl 26488
law 26492
subst 26489 16931 127 26491 26493
addS 127 0
law 26495
subst 26487 26488 433 26494 26496
refl 26484
law 26498
subst 26486 26484 433 26497 26499
subst 26483 26484 26462 26485 26500
refl 7682
law 26502
subst 26482 433 26462 26501 26503
subst 26461 26463 26282 26481 26504
refl 7683
law 26506
subst 26460 7682 26282 26505 26507
subst 26408 26442 26409 26459 26508
subst 26408 26409 26283 26441 26509
refl 26405
law 26511
subst 26407 7683 26283 26510 26512
= 26150 7805
spec 25696 1 25697
refl 26146
law 26516
subst 26514 8 13 26515 26517
subst 26281 26405 26284 26513 26518
subst 26281 26284 26181 26404 26519
refl 26147
law 26521
subst 26280 26146 26181 26520 26522
subst 26176 26182 26174 26279 26523
subst 26175 26147 26174 26524 26522
+ 26171 26291
+ 17254 127
+ 20017 26527
+ 17 26528
+ 26529 26294
= 26530 1
+ 20522 26170
+ 26168 26532
+ 1 26533
+ 5 26534
+ 13409 26528
+ 21225 26536
+ 5 26537
+ 17 26538
= 26539 1
+ 5 26533
+ 1 26541
+ 17 26537
+ 5 26543
= 26544 8
= 26543 1
+ 5 26532
+ 26168 26547
+ 17 26536
+ 21225 26549
= 26550 26200
+ 17 26207
+ 13409 25
= 26552 26553
+ 5 113
= 26233 26555
all 26556
spec 34 5 4630
spec 26557 20522 26558
spec 26554 26170 26559
refl 26548
law 26561
subst 26551 26547 26172 26560 26562
+ 17 26200
+ 21225 25
= 26564 26565
spec 26557 26168 26558
spec 26566 26532 26567
subst 26546 26548 26173 26563 26568
refl 26542
law 26570
subst 26545 26541 26173 26569 26571
spec 26557 1 26558
spec 32 26533 26573
subst 26540 26542 26174 26572 26574
+ 26170 26291
+ 5 26576
+ 26528 26294
+ 17 26578
= 26579 25
= 26578 1
+ 20522 26169
+ 26168 26582
+ 1 26583
+ 19998 26584
+ 13409 26527
+ 21225 26586
+ 5 26587
+ 20017 26588
= 26589 1
+ 19998 26583
+ 1 26591
+ 20017 26587
+ 5 26593
= 26594 8
= 26593 1
+ 19998 26582
+ 26168 26597
+ 20017 26586
+ 21225 26599
= 26600 26200
+ 20017 26207
+ 20017 1
+ 13409 26603
= 26602 26604
+ 20152 1
+ 5 26606
= 26221 26607
all 26608
spec 34 19998 4630
spec 26609 20522 26610
spec 26605 26169 26611
refl 26598
law 26613
subst 26601 26597 26532 26612 26614
+ 20017 26200
+ 21225 26603
= 26616 26617
spec 26609 26168 26610
spec 26618 26582 26619
subst 26596 26598 26533 26615 26620
refl 26592
law 26622
subst 26595 26591 26533 26621 26623
+ 20017 8
+ 5 26603
= 26625 26626
spec 26609 1 26610
spec 26627 26583 26628
subst 26590 26592 26534 26624 26629
+ 26169 26291
+ 19998 26631
+ 26527 26294
+ 20017 26633
= 26634 26603
= 26633 1
+ 20522 112
+ 26168 26637
+ 1 26638
+ 2747 26639
+ 13409 127
+ 21225 26641
+ 5 26642
+ 17254 26643
= 26644 1
+ 2747 26638
+ 1 26646
+ 17254 26642
+ 5 26648
= 26649 8
= 26648 1
+ 2747 26637
+ 26168 26652
+ 17254 26641
+ 21225 26654
= 26655 26200
+ 17254 26207
+ 13409 26216
= 26657 26658
+ 13563 8
+ 5 19470
= 26660 26661
all 26662
spec 34 2747 4630
spec 26663 20522 26664
spec 26659 112 26665
refl 26653
law 26667
subst 26656 26652 26582 26666 26668
+ 17254 26200
+ 21225 26216
= 26670 26671
spec 26663 26168 26664
spec 26672 26637 26673
subst 26651 26653 26583 26669 26674
refl 26647
law 26676
subst 26650 26646 26583 26675 26677
+ 17254 8
+ 5 26216
= 26679 26680
spec 26663 1 26664
spec 26681 26638 26682
subst 26645 26647 26584 26678 26683
+ 112 26291
+ 2747 26685
+ 127 26294
+ 17254 26687
= 26688 26216
= 26687 1
+ 112 26290
+ 1 26691
+ 127 26293
+ 5 26693
= 26694 8
= 26693 1
+ 112 20522
+ 26168 26697
+ 127 13409
+ 21225 26699
= 26700 26200
= 128 22062
spec 15 112 4630
spec 26702 20522 26703
refl 26698
law 26705
subst 26701 26697 26637 26704 26706
+ 127 26200
+ 21225 128
= 26708 26709
+ 263 8
+ 5 12001
= 26711 26712
all 26713
spec 34 112 4630
spec 26714 26168 26715
spec 26710 20522 26716
subst 26696 26698 26638 26707 26717
refl 26692
law 26719
subst 26695 26691 26638 26718 26720
+ 5 128
= 19498 26722
spec 26714 1 26715
spec 26723 26290 26724
subst 26690 26692 26639 26721 26725
refl 26686
law 26727
subst 26689 26685 26639 26726 26728
+ 26527 1
+ 17254 128
= 26730 26731
+ 13563 5
+ 26733 1
= 26734 26660
all 26735
spec 23 2747 4630
spec 26736 112 26737
spec 26732 26291 26738
subst 26636 26686 26640 26729 26739
subst 26636 26640 26584 26684 26740
refl 26632
law 26742
subst 26635 26631 26584 26741 26743
+ 26528 1
+ 20017 26730
= 26745 26746
spec 26223 26169 26224
spec 26747 26291 26748
subst 26581 26632 26585 26744 26749
subst 26581 26585 26534 26630 26750
refl 26577
law 26752
subst 26580 26576 26534 26751 26753
+ 26529 1
+ 17 26745
= 26755 26756
spec 26235 26170 26236
spec 26757 26291 26758
subst 26531 26577 26535 26754 26759
subst 26531 26535 26174 26575 26760
+ 26171 25024
+ 26529 26160
= 26763 26755
= 26160 1
* 26283 1
* 26287 5
= 26767 1
* 26282 1
+ 55 26769
* 26286 5
+ 237 26771
= 26772 1
+ 1 26769
+ 5 26771
= 26775 8
= 26771 1
* 19997 1
+ 26778 20530
* 19990 5
+ 26780 17920
= 26781 1
+ 26168 20530
+ 21225 17920
= 26784 26200
refl 26783
law 26786
subst 26785 20530 20522 20535 26787
= 26781 21189
= 26780 1
* 127 20522
* 263 13409
= 26792 1
* 20571 263
* 2747 1
* 5 20530
= 26795 26796
spec 85 127 20527
spec 26797 263 26798
* 20493 263
* 17265 471
= 26801 17246
= 20530 20522
spec 66 127 4630
spec 26803 1 26804
refl 26800
law 26806
subst 26802 20493 20571 26805 26807
= 1 26801
spec 20905 1 20906
spec 20477 263 26810
subst 26809 26800 26791 26811 26807
subst 26793 26800 26794 26808 26812
subst 26793 26794 26168 26799 26813
* 127 20530
* 263 17920
= 26816 20530
refl 26815
law 26818
subst 26817 20530 20522 20535 26819
spec 21397 1 21398
subst 26790 26815 26791 26820 26821
subst 26790 26791 26168 26814 26822
refl 26779
law 26824
subst 26789 26778 26168 26823 26825
subst 26782 26783 26290 26788 26826
* 26286 1
+ 21395 17219
= 26828 26829
* 26433 1
+ 21421 59
= 26831 26832
all 26833
spec 80 19997 4630
spec 26834 263 26835
spec 26830 1 26836
subst 26777 26779 26290 26827 26837
refl 26774
law 26839
subst 26776 26769 26290 26838 26840
+ 1 26771
= 26772 26842
refl 26770
law 26844
subst 26843 55 1 21191 26845
subst 26773 26774 26291 26841 26846
* 26287 1
+ 55 26828
= 26848 26849
spec 19426 26282 19427
spec 26850 1 26851
subst 26768 26770 26291 26847 26852
= 26160 64
subst 26854 7683 26283 26510 26163
subst 26765 26766 26291 26853 26855
refl 26762
law 26857
subst 26764 25024 26291 26856 26858
+ 1 26160
= 26166 26860
= 26157 1
= 26157 22062
= 26156 1
= 26156 70
refl 26153
law 26866
subst 26865 7683 26283 26510 26867
subst 26864 26317 26178 26357 26868
refl 26154
law 26870
subst 26863 26153 26178 26869 26871
subst 26862 26203 26171 26239 26872
+ 26154 25024
refl 26874
law 26875
subst 26861 26154 26171 26873 26876
subst 26167 26762 26526 26859 26877
subst 26167 26526 26174 26761 26878
subst 26167 26174 26147 26525 26879
subst 26159 25024 17 26165 26880
subst 26152 26154 471 26155 26881
mp 26148 26149 26882
intro 26883
mp 26145 4630 26884
intro 26885
gen 26886
mp 26140 4630 26887
intro 26888
dne 26889
mp 26137 4630 26890
intro 26891
gen 26892
mp 268 26132 26893
intro 26894
dne 26895
mp 1459 26126 26896
intro 26897
intro 26898
intro 26899
gen 26900
gen 26901
gen 26902
gen 26903
gen 26904
mp 1469 26119 26905
intro 26906
+ 13272 17
* 1640 26908
+ 112 26909
= 26910 1
* 1 17238
* 112 112
* 17 26913
* 1 26914
+ 17 17238
+ 5 26916
+ 26915 26917
+ 26912 26918
+ 19987 26919
+ 64 26920
* 5 26908
+ 26922 112
* 26923 433
+ 26924 17
= 1 26925
= 26925 1
+ 26915 26916
+ 26912 26928
+ 19987 26929
+ 64 26930
+ 26931 5
* 112 127
* 5 26933
* 127 127
* 112 26935
* 5 26936
+ 112 26933
+ 26937 26938
+ 26934 26939
+ 20028 26940
+ 17236 26941
+ 26942 17
= 26943 1
+ 26930 5
+ 64 26945
+ 26941 17
+ 17236 26947
= 26948 20746
= 26947 1
+ 26929 5
+ 19987 26951
+ 26940 17
+ 20028 26953
= 26954 20057
= 26953 1
+ 26928 5
+ 26912 26957
+ 26939 17
+ 26934 26959
+ 26934 1
= 26960 26961
= 26959 1
+ 26916 5
+ 26915 26964
+ 26938 17
+ 26937 26966
+ 26937 1
= 26967 26968
= 26966 1
+ 5 17238
+ 17 26971
+ 112 25
+ 17 113
= 26973 26974
all 26723
spec 34 17 4630
spec 26976 5 26977
spec 26975 17238 26978
+ 17 20724
+ 26933 17
+ 112 26981
= 26982 113
+ 26933 1
+ 1 26933
= 26984 26985
spec 15 17238 4630
spec 26986 5 26987
refl 26980
law 26989
subst 26983 20724 26971 26988 26990
+ 26938 1
+ 112 26984
= 26992 26993
spec 19500 17238 19501
spec 26994 5 26995
subst 26970 26980 26972 26991 26996
subst 26970 26972 26917 26979 26997
refl 26965
law 26999
subst 26969 26964 26917 26998 27000
+ 26939 1
+ 26937 26992
= 27002 27003
* 263 263
* 127 27005
* 17 27006
+ 27007 5
+ 27008 1
+ 27007 8
= 27009 27010
all 27011
spec 23 26915 4630
spec 27012 26916 27013
spec 27004 5 27014
subst 26963 26965 26918 27001 27015
refl 26958
law 27017
subst 26962 26957 26918 27016 27018
+ 26940 1
+ 26934 27002
= 27020 27021
* 17 19997
+ 27023 5
+ 27024 1
+ 27023 8
= 27025 27026
all 27027
spec 23 26912 4630
spec 27028 26928 27029
spec 27022 5 27030
subst 26956 26958 26919 27019 27031
refl 26952
law 27033
subst 26955 26951 26919 27032 27034
+ 26941 1
+ 20028 27020
= 27036 27037
spec 20432 26929 20433
spec 27038 5 27039
subst 26950 26952 26920 27035 27040
refl 26946
law 27042
subst 26949 26945 26920 27041 27043
+ 26942 1
+ 17236 27036
= 27045 27046
spec 21652 26930 21653
spec 27047 5 27048
subst 26944 26946 26921 27044 27049
= 26925 42
= 26924 1
+ 26912 17
+ 64 27053
+ 51 112
* 27054 27055
+ 26934 112
+ 17236 27057
* 27058 26462
= 27059 1
+ 64 19987
+ 27061 26929
+ 17236 20028
+ 27063 1
+ 17236 20057
= 27064 27065
spec 21652 19987 21653
spec 27066 26929 27067
* 64 27055
* 27053 27055
+ 27069 27070
* 17236 26462
* 27057 26462
+ 27072 27073
= 27074 1
+ 27061 27070
+ 27063 27073
= 27077 27064
= 27073 1
+ 26912 26915
+ 27080 26916
+ 26934 26937
+ 27082 1
+ 26934 26968
= 27083 27084
spec 27028 26915 27029
spec 27085 26916 27086
* 26912 27055
* 17 27055
+ 27088 27089
* 26934 26462
* 112 26462
+ 27091 27092
= 27093 1
+ 27080 27089
+ 27082 27092
= 27096 27083
= 27092 1
+ 26329 17238
* 112 51
+ 27100 26933
= 27101 26985
spec 53 17 4630
refl 27099
law 27104
subst 27102 26329 17 27103 27105
* 112 231
+ 27100 1255
= 27107 27108
* 127 8
* 127 5
+ 27111 20493
= 27110 27112
all 27113
spec 74 17 4630
spec 27114 51 27115
spec 27109 112 27116
subst 27098 27099 26916 27106 27117
refl 27095
law 27119
subst 27097 27089 26916 27118 27120
+ 1 27092
= 27093 27122
= 27091 1
* 26912 51
* 26912 112
+ 27125 27126
* 26934 51
* 26934 127
+ 27128 27129
= 27130 1
+ 26912 27126
+ 26934 27129
= 27133 26961
= 27129 1
* 17238 112
* 1 27136
* 26933 127
* 5 27138
= 27139 59
* 26933 1
* 112 20493
= 27141 27142
* 27111 1
* 127 59
= 27144 27145
all 27146
spec 86 17 4630
spec 27147 112 27148
spec 27143 112 27149
refl 27137
law 27151
subst 27140 27136 26914 27150 27152
* 26934 1
* 5 27141
= 27154 27155
spec 85 17238 20527
spec 27156 112 27157
subst 27135 27137 26915 27153 27158
refl 27132
law 27160
subst 27134 27126 26915 27159 27161
+ 1 27129
= 27130 27163
spec 53 26912 4630
refl 27127
law 27166
subst 27164 27125 26912 27165 27167
subst 27131 27132 27080 27162 27168
* 26934 231
+ 27128 27154
= 27170 27171
* 27023 8
* 27023 5
* 27023 1
+ 27174 27175
= 27173 27176
all 27177
spec 74 26912 4630
spec 27178 51 27179
spec 27172 112 27180
subst 27124 27127 27080 27169 27181
refl 27090
law 27183
subst 27123 27088 27080 27182 27184
subst 27094 27095 27081 27121 27185
* 27057 1
+ 27154 1255
= 27187 27188
* 27024 1
+ 27175 59
= 27190 27191
all 27192
spec 80 26912 4630
spec 27193 17 27194
spec 27189 27055 27195
subst 27079 27090 27081 27186 27196
subst 27079 27081 26929 27087 27197
refl 27076
law 27199
subst 27078 27070 26929 27198 27200
+ 1 27073
= 27074 27202
= 27072 1
* 64 51
+ 27205 20671
* 17236 51
+ 27207 20674
= 27208 1
+ 64 20671
+ 17236 20674
= 27211 20746
refl 27210
law 27213
subst 27212 20671 19987 20716 27214
+ 1 20674
= 27208 27216
spec 53 64 4630
refl 27206
law 27219
subst 27217 27205 64 27218 27220
subst 27209 27210 27061 27215 27221
* 17236 231
+ 27207 20712
= 27223 27224
spec 21612 51 21613
spec 27225 112 27226
subst 27204 27206 27061 27222 27227
refl 27071
law 27229
subst 27203 27069 27061 27228 27230
subst 27075 27076 27062 27201 27231
* 27058 1
+ 20712 27187
= 27233 27234
spec 20728 27053 20729
spec 27235 27055 27236
subst 27060 27071 27062 27232 27237
subst 27060 27062 26931 27068 27238
* 27054 256
* 27058 433
= 27241 27233
= 433 1
+ 112 51
spec 26702 51 26703
= 1 26484
= 26484 1
s 16862
= 26488 193
add0 112
law 27250
refl 27248
law 27252
subst 27249 16862 112 27251 27253
addS 112 0
law 27255
subst 27247 27248 256 27254 27256
refl 27244
law 27258
subst 27246 27244 256 27257 27259
subst 27243 27244 27055 27245 27260
refl 27240
law 27262
subst 27242 256 27055 27261 27263
* 1 433
= 26924 27265
= 26923 1
+ 64 26912
+ 27268 17
+ 17236 26934
+ 27270 1
+ 17236 26961
= 27271 27272
spec 21652 26912 21653
spec 27273 17 27274
= 26923 24233
= 26922 1
* 1 26971
* 5 25
+ 17236 59
= 27279 27280
spec 73 5 26375
spec 27281 17238 27282
= 26922 59
= 26908 1
= 26908 42
= 20493 20571
spec 66 112 4630
spec 27287 17 27288
refl 1438
law 27290
subst 27286 712 17238 27289 27291
subst 27285 20724 26971 26988 27292
refl 1441
law 27294
subst 27284 1438 26971 27293 27295
subst 27277 27278 27268 27283 27296
refl 1442
law 27298
subst 27276 1441 27268 27297 27299
subst 27267 27269 27054 27275 27300
refl 1443
law 27302
subst 27266 1442 27054 27301 27303
subst 27052 27240 27056 27264 27304
subst 27052 27056 26931 27239 27305
refl 1444
law 27307
subst 27051 1443 26931 27306 27308
subst 26927 26932 26921 27050 27309
subst 26926 1444 26921 27310 27308
+ 26915 26971
+ 26912 27312
+ 19987 27313
+ 64 27314
+ 17 27315
+ 17 26933
+ 26937 27317
+ 26934 27318
+ 20028 27319
+ 17236 27320
+ 112 27321
= 27322 1
+ 17 27314
+ 64 27324
+ 112 27320
+ 17236 27326
= 27327 20746
= 27326 1
+ 17 27313
+ 19987 27330
+ 112 27319
+ 20028 27332
= 27333 20057
= 27332 1
+ 17 27312
+ 26912 27336
+ 112 27318
+ 26934 27338
= 27339 26961
= 27338 1
+ 26915 26972
+ 112 27317
+ 26937 27343
= 27344 26968
refl 27342
law 27346
subst 27345 26972 26917 26979 27347
+ 112 26968
+ 26937 113
= 27349 27350
spec 26976 26915 26977
spec 27351 26971 27352
subst 27341 27342 26918 27348 27353
refl 27337
law 27355
subst 27340 27336 26918 27354 27356
+ 112 26961
+ 26934 113
= 27358 27359
spec 26976 26912 26977
spec 27360 27312 27361
subst 27335 27337 26919 27357 27362
refl 27331
law 27364
subst 27334 27330 26919 27363 27365
+ 112 20057
+ 20028 113
= 27367 27368
spec 26976 19987 26977
spec 27369 27313 27370
subst 27329 27331 26920 27366 27371
refl 27325
law 27373
subst 27328 27324 26920 27372 27374
+ 112 20746
+ 17236 113
= 27376 27377
spec 26976 64 26977
spec 27378 27314 27379
subst 27323 27325 26921 27375 27380
= 26910 113
= 26909 1
+ 1 17268
+ 51 27384
* 27385 26971
+ 5 14464
+ 51 27387
* 27388 27317
= 27389 1
+ 19987 27080
+ 64 27391
+ 26971 27392
+ 20028 27082
+ 17236 27394
+ 27317 27395
= 27396 1
+ 26915 17238
+ 26912 27398
+ 19987 27399
+ 64 27400
+ 5 27401
+ 26937 26933
+ 26934 27403
+ 20028 27404
+ 17236 27405
+ 17 27406
= 27407 1
+ 5 27400
+ 64 27409
+ 17 27405
+ 17236 27411
= 27412 20746
= 27411 1
+ 5 27399
+ 19987 27415
+ 17 27404
+ 20028 27417
= 27418 20057
= 27417 1
+ 5 27398
+ 26912 27421
+ 17 27403
+ 26934 27423
= 27424 26961
+ 17 26968
+ 26937 25
= 27426 27427
spec 26557 26915 26558
spec 27428 17238 27429
refl 27422
law 27431
subst 27425 27421 27312 27430 27432
+ 17 26961
+ 26934 25
= 27434 27435
spec 26557 26912 26558
spec 27436 27398 27437
subst 27420 27422 27313 27433 27438
refl 27416
law 27440
subst 27419 27415 27313 27439 27441
+ 17 20057
+ 20028 25
= 27443 27444
spec 26557 19987 26558
spec 27445 27399 27446
subst 27414 27416 27314 27442 27447
refl 27410
law 27449
subst 27413 27409 27314 27448 27450
+ 17 20746
+ 17236 25
= 27452 27453
spec 26557 64 26558
spec 27454 27400 27455
subst 27408 27410 27315 27451 27456
+ 17238 27392
+ 5 27458
+ 26933 27395
+ 17 27460
= 27461 25
= 27460 1
+ 17238 27391
+ 64 27464
+ 26933 27394
+ 17236 27466
= 27467 20746
= 27466 1
+ 17238 27080
+ 19987 27470
+ 26933 27082
+ 20028 27472
= 27473 20057
= 27472 1
+ 17238 26915
+ 26912 27476
+ 26933 26937
+ 26934 27478
= 27479 26961
spec 26986 26915 26987
refl 27477
law 27482
subst 27480 27476 27398 27481 27483
+ 26933 26961
+ 26934 26984
= 27485 27486
+ 19997 8
+ 19997 1
+ 5 27489
= 27488 27490
all 27491
spec 34 17238 4630
spec 27492 26912 27493
spec 27487 26915 27494
subst 27475 27477 27399 27484 27495
refl 27471
law 27497
subst 27474 27470 27399 27496 27498
+ 26933 20057
+ 20028 26984
= 27500 27501
spec 27492 19987 27493
spec 27502 27080 27503
subst 27469 27471 27400 27499 27504
refl 27465
law 27506
subst 27468 27464 27400 27505 27507
+ 26933 20746
+ 17236 26984
= 27509 27510
spec 27492 64 27493
spec 27511 27391 27512
subst 27463 27465 27401 27508 27513
refl 27459
law 27515
subst 27462 27458 27401 27514 27516
+ 27317 1
+ 17 26984
= 27518 27519
spec 26235 17238 26236
spec 27520 27392 27521
subst 27397 27459 27402 27517 27522
subst 27397 27402 27315 27457 27523
* 51 26971
* 27384 26971
+ 27525 27526
* 51 27317
* 27387 27317
+ 27528 27529
= 27530 1
+ 26971 27526
+ 27317 27529
= 27533 27518
= 27529 1
+ 19987 26915
+ 27268 27536
+ 20028 26937
+ 27270 27538
= 27539 1
+ 26912 27536
+ 64 27541
+ 26934 27538
+ 17236 27543
= 27544 20746
+ 26934 20057
+ 20028 26961
= 27546 27547
+ 27023 1
+ 5 27549
= 27026 27550
all 27551
spec 34 26912 4630
spec 27552 19987 27553
spec 27548 26915 27554
refl 27542
law 27556
subst 27545 27541 27391 27555 27557
spec 27273 27536 27274
subst 27540 27542 27392 27558 27559
* 17268 26971
+ 27278 27561
* 5 27317
* 14464 27317
+ 27563 27564
= 27565 1
+ 27268 27561
+ 27270 27564
= 27568 27271
= 27564 1
* 17268 5
* 17268 17238
+ 27571 27572
* 14464 17
* 14464 26933
+ 27574 27575
= 27576 1
+ 19987 27572
+ 20028 27575
= 27579 20057
= 27575 1
* 112 17238
* 1 27582
* 127 26933
* 5 27584
= 27585 59
= 27584 1
* 712 112
* 13272 127
= 27589 20571
refl 27588
law 27591
subst 27590 712 17238 27289 27592
= 1 27589
* 13272 1
* 127 1255
= 27595 27596
spec 20478 17 20479
spec 27597 112 27598
subst 27594 27588 27582 27599 27592
subst 27587 27588 27136 27593 27600
subst 27587 27136 26914 27150 27601
refl 27583
law 27603
subst 27586 27582 26914 27602 27604
* 14464 1
* 5 20493
= 27606 27607
spec 85 112 20527
spec 27608 17238 27609
subst 27581 27583 26915 27605 27610
refl 27578
law 27612
subst 27580 27572 26915 27611 27613
+ 1 27575
= 27576 27615
= 27574 1
* 1 148
* 5 146
= 27619 59
spec 27287 5 27288
refl 27618
law 27622
subst 27620 148 14523 27621 27623
spec 27608 5 27609
subst 27617 27618 19987 27624 27625
refl 27573
law 27627
subst 27616 27571 19987 27626 27628
subst 27577 27578 27536 27614 27629
* 14464 25
+ 27574 27606
= 27631 27632
* 17231 8
* 17231 5
* 17231 1
+ 27635 27636
= 27634 27637
all 27638
spec 74 17268 4630
spec 27639 5 27640
spec 27633 17238 27641
subst 27570 27573 27536 27630 27642
refl 27567
law 27644
subst 27569 27561 27536 27643 27645
+ 1 27564
= 27565 27647
refl 27562
law 27649
subst 27648 27278 27268 27283 27650
subst 27566 27567 27537 27646 27651
* 27387 1
+ 59 27606
= 27653 27654
spec 79 17268 26400
spec 27655 26971 27656
subst 27535 27562 27537 27652 27657
subst 27535 27537 27392 27560 27658
refl 27532
law 27660
subst 27534 27526 27392 27659 27661
+ 1 27529
= 27530 27663
= 27528 1
* 51 17238
+ 237 27666
* 51 26933
+ 7570 27668
= 27669 1
+ 5 27666
+ 17 27668
= 27672 25
spec 56 17238 4630
refl 27671
law 27675
subst 27673 27666 17238 27674 27676
+ 1 27668
= 27669 27678
refl 27667
law 27680
subst 27679 237 5 20813 27681
subst 27670 27671 26971 27677 27682
* 51 25
+ 7570 55
= 27684 27685
spec 20648 5 20649
spec 27686 17238 27687
subst 27665 27667 26971 27683 27688
refl 27527
law 27690
subst 27664 27525 26971 27689 27691
subst 27531 27532 27393 27662 27692
* 27388 1
+ 55 27653
= 27694 27695
spec 19426 27384 19427
spec 27696 26971 27697
subst 27390 27527 27393 27693 27698
subst 27390 27393 27315 27524 27699
* 27385 1438
* 27388 26908
= 27702 27694
refl 27701
law 27704
subst 27703 1438 26971 27293 27705
* 1 26908
= 26909 27707
= 1640 1
+ 27384 51
+ 27387 51
= 27711 1
+ 51 17268
+ 1 27713
+ 5 231
= 27715 19079
spec 34 1 4630
spec 33 51 27717
spec 27716 17268 27718
+ 17268 51
+ 1 27720
+ 14464 51
+ 5 27722
= 27723 8
+ 14464 1
+ 1 14464
= 27725 27726
spec 15 17268 4630
spec 27727 51 27728
refl 27721
law 27730
subst 27724 27720 27713 27729 27731
+ 27387 1
+ 5 27725
= 27733 27734
spec 22 17268 26276
spec 27735 51 27736
subst 27712 27721 27714 27732 27737
subst 27712 27714 27385 27719 27738
s 27384
= 1 27711
+ 27384 0
s 27742
+ 27387 0
s 27744
= 27745 193
add0 27384
law 27747
refl 27743
law 27749
subst 27746 27742 27384 27748 27750
addS 27384 0
law 27752
subst 27712 27743 27740 27751 27753
refl 27710
law 27755
subst 27741 27710 27740 27754 27756
= 1640 193
= 1543 1
* 27055 1
* 26462 5
= 27761 1
+ 55 1255
+ 237 27111
= 27764 1
+ 1 1255
+ 5 27111
= 27767 8
spec 27287 1 27288
refl 27766
law 27770
subst 27768 1255 17268 27769 27771
+ 1 27111
= 27764 27773
refl 27763
law 27775
subst 27774 55 1 21191 27776
subst 27765 27766 27384 27772 27777
* 26462 1
+ 55 20493
= 27779 27780
spec 19426 112 19427
spec 27781 1 27782
subst 27762 27763 27384 27778 27783
= 1543 64
refl 1304
law 27786
subst 27785 256 27055 27261 27787
subst 27759 27760 27384 27784 27788
refl 1437
law 27790
subst 27758 1304 27384 27789 27791
subst 27709 27740 27710 27757 27792
subst 27709 27710 27385 27739 27793
refl 1439
law 27795
subst 27708 1437 27385 27794 27796
subst 27383 27701 27386 27706 27797
subst 27383 27386 27315 27700 27798
refl 1440
law 27800
subst 27382 1439 27315 27799 27801
subst 26911 27316 26921 27381 27802
subst 26911 26921 1444 27311 27803
gen 27804
gen 27805
gen 27806
gen 27807
mp 1449 26907 27808
intro 27809
imp 1418 25723
all 27811
imp 27812 89
all 27813
imp 27814 89
imp 204 27815
all 27816
spec 27816 1 4630
spec 92 1 4630
mp 92 27818 27819
intro 27820
imp 1303 25723
all 27822
imp 27823 89
all 27824
imp 27825 89
imp 1374 27826
imp 27816 27827
all 27828
imp 255 1427
all 27830
imp 27831 89
all 27832
imp 27833 89
imp 97 27834
ind 27816
* 6 112
s 27837
* 27838 1
* 357 0
s 27840
= 27839 27841
imp 27842 89
all 27843
imp 27844 89
imp 255 27845
all 27846
spec 27832 0 4630
spec 181 1 4630
imp 97 186
imp 1223 27850
imp 108 13912
imp 2435 27852
all 27853
spec 125 193 4630
spec 27854 0 27855
spec 27851 1 27856
mp 255 27857 4630
mp 97 27858 14819
mp 180 27849 27859
intro 27860
dne 27861
intro 27862
gen 27863
mp 27847 27848 27864
intro 27865
intro 27866
mp 27835 27836 27867
spec 24987 5 24988
mp 102 27869 24990
mp 1374 27870 4630
mp 204 4630 27871
* 7800 17
s 27873
= 25733 27874
imp 27875 89
all 27876
imp 27877 89
imp 16652 27878
all 27879
imp 27880 89
all 27881
imp 27882 89
* 1379 5
= 27884 25919
imp 27885 89
all 27886
imp 27887 89
imp 27888 89
all 27889
* 1493 5
= 27891 25930
imp 27892 89
all 27893
imp 27894 89
imp 27895 89
all 27896
imp 27897 89
imp 16611 27898
imp 16444 27899
imp 24534 27900
imp 24527 27901
imp 24118 24576
imp 1246 27903
all 27904
* 1659 5
s 25955
= 27906 27907
imp 27908 89
all 27909
imp 27910 89
imp 27911 89
all 27912
imp 27913 89
imp 1374 27914
imp 14909 27915
imp 27905 27916
imp 24572 27917
all 27918
= 231 310
imp 27920 89
all 27921
imp 27922 89
= 59 274
imp 27924 89
all 27925
imp 27926 89
imp 1363 27927
imp 1246 27928
all 27929
* 1691 5
* 23842 1
s 27932
= 27931 27933
imp 27934 89
all 27935
imp 27936 89
imp 27937 89
all 27938
imp 27939 89
imp 1374 27940
imp 1105 27941
imp 27930 27942
imp 27923 27943
all 27944
all 27945
spec 1395 112 4630
spec 27946 17 27947
spec 27919 17 27948
spec 27902 5 27949
mp 1359 27950 4630
mp 1370 27951 4630
spec 92 17 4630
mp 16388 27952 27953
mp 1712 27954 4630
* 26059 17
s 27956
= 26087 27957
imp 27958 89
all 27959
imp 27960 89
imp 4377 27961
all 27962
imp 27963 89
all 27964
imp 27965 89
* 24770 1
* 24801 17
s 27968
= 27967 27969
imp 27970 89
all 27971
imp 27972 89
imp 3583 27973
all 27974
imp 27975 89
all 27976
imp 27977 89
* 127 27957
+ 27979 17
* 26059 27980
s 27981
= 26087 27982
imp 27983 89
all 27984
imp 27985 89
imp 4377 27986
all 27987
* 17 25919
+ 27989 1
spec 27976 27990 4630
* 1691 1
= 27992 5
imp 27993 89
all 27994
imp 27995 89
s 26160
* 25781 27997
* 112 27997
+ 27999 5
* 7800 28000
s 28001
= 1 27982
* 26059 1
s 28004
* 127 28005
+ 28006 1
* 26059 28007
s 28008
* 26061 28005
= 28009 28010
* 24801 1
s 28012
* 5 28013
+ 28014 1
* 24801 28015
s 28016
* 24801 5
s 28018
* 28019 28013
= 28017 28020
all 28021
spec 1406 7800 4630
spec 28022 112 28023
spec 28011 5 28024
refl 28002
law 28026
subst 28003 28002 27998 28025 28027
imp 15186 89
* 26061 27957
= 26087 28030
imp 28031 89
all 28032
imp 28033 89
* 24801 263
s 28035
= 27992 28036
imp 28037 89
all 28038
imp 28039 89
* 28036 5
= 27992 28041
imp 28042 89
all 28043
imp 28044 89
imp 28040 28045
= 26011 17
imp 28047 89
all 28048
imp 28049 89
= 26011 69
imp 28051 89
all 28052
imp 28053 89
imp 28050 28054
all 28055
* 193 471
s 28057
spec 1266 28058 4630
spec 28056 25781 28059
spec 28046 27997 28060
= 27967 28036
imp 28062 89
all 28063
imp 28064 89
imp 3071 28065
spec 28066 1 4630
spec 209 127 8114
spec 1268 127 8116
mp 4377 28069 4630
mp 15762 28068 28070
mp 28029 28071 4630
mp 3611 28067 28072
mp 26091 28061 28073
mp 28034 4630 28074
intro 28075
* 24801 112
s 28077
* 28036 28078
= 27967 28079
imp 28080 89
all 28081
imp 28082 89
subst 8164 1 127 4630 8166
* 472 274
s 28085
* 28086 1
= 28087 5
imp 28088 89
all 28089
imp 28090 89
* 27997 25781
= 1 28030
* 26061 1
* 1 26061
= 28094 28095
spec 66 25781 4630
spec 28096 27997 28097
refl 27998
law 28099
subst 28093 27998 28092 28098 28100
* 23812 1
= 28102 27957
imp 28103 89
all 28104
imp 28105 89
= 28087 28078
imp 28107 89
all 28108
imp 28109 89
* 28078 5
= 28087 28111
imp 28112 89
all 28113
imp 28114 89
imp 28110 28115
* 1159 291
s 28117
* 28118 1
= 28119 17
imp 28120 89
all 28121
imp 28122 89
= 28119 69
imp 28124 89
all 28125
imp 28126 89
imp 28123 28127
all 28128
spec 1266 23783 4630
spec 28129 27997 28130
spec 28116 25781 28131
* 23783 17
= 28133 27997
spec 28104 17 4630
mp 28134 28135 4630
intro 28136
mp 28106 28132 28137
subst 28091 28092 27998 28101 28138
subst 28083 127 1 28084 28139
mp 28034 4630 28140
intro 28141
mp 28029 28076 28142
intro 28143
dne 28144
subst 27996 27998 28002 28028 28145
intro 28146
gen 28147
mp 27988 27991 28148
intro 28149
mp 27978 4630 28150
intro 28151
gen 28152
mp 27887 4630 28153
intro 28154
dne 28155
mp 27966 4630 28156
intro 28157
gen 28158
mp 27890 27955 28159
intro 28160
dne 28161
mp 27883 4630 28162
intro 28163
gen 28164
mp 27814 27872 28165
intro 28166
dne 28167
intro 28168
intro 28169
gen 28170
mp 27829 27868 28171
mp 27817 27821 28172
intro 28173
intro 28174
gen 28175
gen 28176
mp 1436 27810 28177
intro 28178
s 148
* 17 28180
+ 28181 5
* 112 28182
s 28183
= 28184 1
* 17 17
* 5 28186
* 1 28187
+ 13486 17236
+ 28188 28189
+ 51 28190
s 712
* 28192 28180
= 1 28193
= 28193 1
+ 51 17236
+ 51 13486
* 28196 28197
+ 51 17238
+ 51 14523
* 28199 28200
= 28201 1
+ 28188 17236
+ 28197 28203
* 5 26914
+ 28205 17238
+ 28200 28206
= 28207 1
+ 13486 28203
+ 51 28209
+ 14523 28206
+ 51 28211
= 28212 231
+ 28205 1
+ 14523 28214
+ 14523 1
+ 28205 28216
= 28215 28217
+ 13706 8
+ 13706 1
+ 5 28220
= 28219 28221
all 28222
spec 34 13486 4630
spec 28223 28188 28224
spec 28218 17236 28225
refl 28210
law 28227
subst 28213 28209 28190 28226 28228
+ 28200 1
+ 51 28216
= 28230 28231
spec 19081 13486 19082
spec 28232 28203 28233
subst 28208 28210 28191 28229 28234
* 51 28197
* 17236 28197
+ 28236 28237
* 51 28200
* 17238 28200
+ 28239 28240
= 28241 1
+ 28197 28237
+ 28200 28240
= 28244 28230
= 28240 1
+ 17236 28188
+ 17238 1
+ 1 17238
= 28248 28249
spec 15 17236 4630
spec 28250 28188 28251
* 17236 13486
+ 27207 28253
* 17238 51
* 17238 14523
+ 28255 28256
= 28257 1
+ 17236 28253
+ 17238 28256
= 28260 28248
= 28256 1
* 1 28186
* 5 28263
* 5 26913
* 17 28265
= 28266 1
* 64 28186
spec 20714 28186 20715
* 59 28186
* 69 26913
* 1 26913
= 28271 28272
refl 28270
law 28274
subst 28273 59 64 20758 28275
= 1 28271
spec 84 28186 20763
subst 28277 28270 28264 28278 28275
subst 28267 28270 28268 28276 28279
subst 28267 28268 28188 28269 28280
* 17 13486
* 5 28282
* 112 14523
* 17 28284
= 28285 70
= 28284 1
* 13486 17
* 14523 1
* 5 1255
= 28289 28290
spec 85 17 20527
spec 28291 17 28292
* 70 17
* 148 112
= 28295 17268
spec 17291 1 17292
refl 28294
law 28298
subst 28296 70 13486 28297 28299
= 1 28295
spec 27147 1 27148
spec 17260 17 28302
subst 28301 28294 28282 28303 28299
subst 28287 28294 28288 28300 28304
subst 28287 28288 28263 28293 28305
refl 28283
law 28307
subst 28286 28282 28263 28306 28308
spec 17302 13486 17303
subst 28262 28283 28264 28309 28310
subst 28262 28264 28188 28281 28311
refl 28259
law 28313
subst 28261 28253 28188 28312 28314
+ 1 28256
= 28257 28316
spec 53 17236 4630
refl 28254
law 28319
subst 28317 27207 17236 28318 28320
subst 28258 28259 28247 28315 28321
* 17238 231
+ 28255 17300
= 28323 28324
* 26933 8
* 26933 5
+ 28327 27141
= 28326 28328
all 28329
spec 74 17236 4630
spec 28330 51 28331
spec 28325 13486 28332
subst 28246 28254 28247 28322 28333
subst 28246 28247 28203 28252 28334
refl 28243
law 28336
subst 28245 28237 28203 28335 28337
+ 1 28240
= 28241 28339
= 28239 1
* 51 13486
+ 14493 28342
* 51 14523
+ 14493 28344
= 28345 1
+ 51 28342
+ 51 28344
= 28348 231
spec 56 13486 4630
refl 28347
law 28351
subst 28349 28342 13486 28350 28352
+ 1 28344
= 28345 28354
refl 28343
law 28356
subst 28355 14493 51 14576 28357
subst 28346 28347 28197 28353 28358
* 51 231
+ 14493 55
= 28360 28361
spec 20648 51 20649
spec 28362 13486 28363
subst 28341 28343 28197 28359 28364
refl 28238
law 28366
subst 28340 28236 28197 28365 28367
subst 28242 28243 28204 28338 28368
* 28199 1
+ 55 17300
= 28370 28371
spec 19426 17236 19427
spec 28372 28197 28373
subst 28202 28238 28204 28369 28374
subst 28202 28204 28191 28235 28375
* 28196 1397
* 28199 28180
= 28378 28370
= 28180 1
+ 13486 51
+ 1 14523
= 28216 28382
spec 15 13486 4630
spec 28383 51 28384
s 13486
+ 14523 51
= 1 28387
= 28387 1
+ 13486 0
s 28390
+ 14523 0
s 28392
= 28393 193
add0 13486
law 28395
refl 28391
law 28397
subst 28394 28390 13486 28396 28398
addS 13486 0
law 28400
subst 28389 28391 28386 28399 28401
refl 28381
law 28403
subst 28388 28381 28386 28402 28404
= 28180 193
refl 1397
law 28407
subst 28406 70 13486 28297 28408
subst 28380 28386 28381 28405 28409
subst 28380 28381 28197 28385 28410
refl 28377
law 28412
subst 28379 1397 28197 28411 28413
* 1 28180
= 28193 28415
= 28192 1
+ 17236 51
spec 28250 51 28251
s 17236
+ 17238 51
= 1 28421
= 28421 1
+ 17236 0
s 28424
+ 17238 0
s 28426
= 28427 193
add0 17236
law 28429
refl 28425
law 28431
subst 28428 28424 17236 28430 28432
addS 17236 0
law 28434
subst 28423 28425 28420 28433 28435
refl 28418
law 28437
subst 28422 28418 28420 28436 28438
= 28192 193
refl 1402
law 28441
subst 28440 69 17236 17293 28442
subst 28417 28420 28418 28439 28443
subst 28417 28418 28196 28419 28444
refl 1403
law 28446
subst 28416 1402 28196 28445 28447
subst 28195 28377 28198 28414 28448
subst 28195 28198 28191 28376 28449
subst 28194 1403 28191 28450 28447
+ 28190 51
+ 14523 17238
+ 28205 28453
+ 28454 51
= 28455 1
+ 51 28189
+ 28188 28457
+ 28205 231
+ 51 28214
= 28459 28460
* 17 26936
+ 28462 8
+ 28462 1
+ 5 28464
= 28463 28465
all 28466
spec 34 28188 4630
spec 28467 51 28468
spec 28461 28189 28469
+ 28189 51
+ 28188 28471
+ 28453 51
+ 28205 28473
= 28474 28214
= 28473 1
+ 13486 28196
+ 14523 231
= 28478 28231
spec 28223 51 28224
spec 28479 17236 28480
+ 13486 28418
+ 14523 28421
= 28483 28216
refl 28482
law 28485
subst 28484 28418 28196 28419 28486
+ 28453 1
+ 14523 28248
= 28488 28489
+ 13706 5
+ 28491 1
= 28492 28219
all 28493
spec 23 13486 4630
spec 28494 17236 28495
spec 28490 51 28496
subst 28476 28482 28477 28487 28497
subst 28476 28477 28457 28481 28498
refl 28472
law 28500
subst 28475 28471 28457 28499 28501
+ 28454 1
+ 28205 28488
= 28503 28504
+ 28462 5
+ 28506 1
= 28507 28463
all 28508
spec 23 28188 4630
spec 28509 28189 28510
spec 28505 51 28511
subst 28456 28472 28458 28502 28512
subst 28456 28458 28191 28470 28513
s 28190
= 1 28455
+ 28190 0
s 28517
+ 28454 0
s 28519
= 28520 193
add0 28190
law 28522
refl 28518
law 28524
subst 28521 28517 28190 28523 28525
addS 28190 0
law 28527
subst 28456 28518 28515 28526 28528
refl 28452
law 28530
subst 28516 28452 28515 28529 28531
= 28184 193
= 28183 1
* 1 17236
+ 28535 5
+ 1 28536
* 17 28537
* 5 17238
+ 28539 17
+ 5 28540
* 112 28541
= 28542 1
* 17 28536
+ 70 28544
* 112 28540
+ 148 28546
= 28547 1
+ 13486 28544
+ 14523 28546
= 28550 28216
= 28546 1
* 17 28535
+ 28553 69
* 112 28539
+ 28555 712
= 28556 1
+ 28188 69
+ 28205 712
= 28559 28214
refl 28558
law 28561
subst 28560 69 17236 17293 28562
+ 1 712
= 28556 28564
= 28555 1
* 17 17236
* 1 28567
* 5 27582
= 28569 59
= 27582 1
* 17236 17
spec 17302 17 17303
* 69 17
= 27588 17268
refl 28574
law 28576
subst 28575 69 17236 17293 28577
= 1 27588
* 712 1
* 112 70
= 28580 28581
spec 27147 5 27148
spec 28582 17 28583
subst 28579 28574 28567 28584 28577
subst 28571 28574 28572 28578 28585
subst 28571 28572 28187 28573 28586
refl 28568
law 28588
subst 28570 28567 28187 28587 28589
* 13486 17236
spec 28291 17236 28292
* 70 17236
* 148 17238
= 28594 26912
refl 28593
law 28596
subst 28595 70 13486 28297 28597
= 1 28594
spec 17260 17236 28302
subst 28599 28593 28553 28600 28597
subst 28566 28593 28591 28598 28601
subst 28566 28591 28568 28592 28602
subst 28566 28568 28188 28590 28603
refl 28554
law 28605
subst 28565 28553 28188 28604 28606
subst 28557 28558 28203 28563 28607
+ 28539 1
* 112 28609
+ 28555 1255
= 28610 28611
spec 27114 28535 27115
spec 28612 5 28613
subst 28552 28554 28203 28608 28614
refl 28549
law 28616
subst 28551 28544 28203 28615 28617
+ 1 28546
= 28547 28619
refl 28545
law 28621
subst 28620 70 13486 28297 28622
subst 28548 28549 28209 28618 28623
spec 27114 1 27115
spec 21172 28536 28625
subst 28543 28545 28209 28624 28626
subst 28543 28209 28190 28226 28627
= 28183 1255
= 28182 1
+ 28536 1
+ 28540 5
= 28632 1
+ 28535 13
+ 28539 8
+ 5 28609
= 28635 28636
* 17 26933
+ 28638 8
+ 28638 1
+ 5 28640
= 28639 28641
all 28642
spec 34 28535 4630
spec 28643 1 28644
spec 28637 5 28645
+ 28535 8
+ 28539 18
= 28648 28609
refl 28647
law 28650
subst 28649 8 13 26515 28651
+ 28540 1
+ 28539 25
= 28653 28654
+ 28638 5
+ 28656 1
= 28657 28639
all 28658
spec 23 28535 4630
spec 28659 5 28660
spec 28655 1 28661
subst 28633 28647 28634 28652 28662
subst 28633 28634 28537 28646 28663
= 28182 13
= 28181 1
* 5 28197
* 17 28200
= 28668 1
+ 5 28535
spec 25696 28535 25697
* 5 13486
+ 17104 28672
* 17 14523
+ 26329 28674
= 28675 1
+ 5 28672
+ 17 28674
= 28678 25
= 28674 1
* 64 17
spec 20714 17 20715
* 59 17
* 69 112
= 28684 17268
refl 28683
law 28686
subst 28685 59 64 20758 28687
= 1 28684
spec 84 17 20763
subst 28689 28683 28672 28690 28687
subst 28680 28683 28681 28688 28691
subst 28680 28681 28535 28682 28692
refl 28677
law 28694
subst 28679 28672 28535 28693 28695
+ 1 28674
= 28675 28697
refl 28673
law 28699
subst 28698 17104 5 26347 28700
subst 28676 28677 28670 28696 28701
spec 26354 13486 26355
subst 28669 28673 28670 28702 28703
subst 28669 28670 28536 28671 28704
= 28181 70
refl 1398
law 28707
subst 28706 1397 28197 28411 28708
subst 28666 28667 28536 28705 28709
refl 1399
law 28711
subst 28665 1398 28536 28710 28712
subst 28630 28631 28537 28664 28713
refl 1400
law 28715
subst 28629 1399 28537 28714 28716
subst 28534 28538 28190 28628 28717
refl 1401
law 28719
subst 28533 1400 28190 28718 28720
subst 28185 28515 28452 28532 28721
subst 28185 28452 28191 28514 28722
subst 28185 28191 1403 28451 28723
gen 28724
gen 28725
gen 28726
mp 1407 28179 28727
intro 28728
* 7597 5
* 23783 1
s 28731
= 28730 28732
imp 28733 89
all 28734
imp 28735 89
imp 28736 89
all 28737
imp 28738 89
= 58 263
imp 28740 89
all 28741
spec 24533 193 4630
spec 235 1 4630
mp 235 28743 28744
imp 1610 186
imp 24419 28746
spec 27854 17 27855
spec 28747 112 28748
+ 193 5
= 28750 17
spec 1416 5 4630
+ 6 17
= 28753 1
+ 51 13
+ 168 5
= 1 28756
= 28756 1
+ 51 17
+ 28759 5
= 28760 1
+ 51 18
= 28762 231
refl 19079
law 28764
subst 28763 8 13 26515 28765
+ 28759 1
+ 51 25
= 28767 28768
spec 19081 5 19082
spec 28769 1 28770
subst 28761 19079 28755 28766 28771
= 28756 13
= 168 1
+ 5 51
spec 25696 51 25697
+ 17 51
= 1 28777
= 28777 1
s 16852
s 16854
= 28781 193
refl 28780
law 28783
subst 28782 16852 5 17099 28784
addS 5 0
law 28786
subst 28779 28780 6 28785 28787
refl 28775
law 28789
subst 28778 28775 6 28788 28790
subst 28774 28775 19077 28776 28791
refl 7
law 28793
subst 28773 6 19077 28792 28794
subst 28758 19078 28755 28772 28795
subst 28757 7 28755 28796 28794
+ 231 5
spec 19081 1 19082
spec 19080 5 28799
= 28753 42
= 6 1
spec 15 1 4630
spec 14 51 28803
= 1 28775
= 28775 1
s 14585
= 28780 193
add0 1
law 28809
refl 28807
law 28811
subst 28808 14585 1 28810 28812
addS 1 0
law 28814
subst 28806 28807 193 28813 28815
refl 14603
law 28817
subst 28805 14603 193 28816 28818
subst 28802 14603 231 28804 28819
refl 28750
law 28821
subst 28801 193 231 28820 28822
subst 28754 28798 28755 28800 28823
subst 28754 28755 7 28797 28824
subst 28754 7 17 4630 28825
mp 28751 28752 28826
intro 28827
mp 1418 28749 28828
mp 2474 28829 4630
mp 16611 28745 28830
* 7962 5
s 28102
= 28832 28833
imp 28834 89
all 28835
imp 28836 89
imp 28837 89
all 28838
imp 28839 89
* 7597 1
* 7596 7596
* 7596 28842
s 28843
= 28841 28844
imp 28845 89
all 28846
= 231 7596
imp 28848 89
all 28849
imp 28850 89
spec 1347 1375 4630
spec 18073 263 18074
mp 18063 28853 18076
mp 24572 28854 4630
mp 28851 28852 28855
* 394 274
s 28857
* 28858 5
s 28087
= 28859 28860
imp 28861 89
all 28862
imp 28863 89
imp 28864 89
all 28865
imp 28866 89
* 433 17
* 433 7961
* 28868 28869
+ 28870 5
* 7962 28871
= 28872 28833
imp 28873 89
all 28874
imp 28875 89
* 256 7596
* 22034 28877
+ 28878 1
spec 28865 28879 4630
* 7597 28879
* 23783 28878
s 28882
= 28881 28883
spec 28874 28878 4630
= 28872 1
* 7597 28878
+ 28887 28841
* 7962 28870
+ 28889 28832
= 28890 1
+ 28887 28844
* 7961 7961
* 7961 28893
s 28894
+ 28889 28895
= 28896 1
* 1492 28878
s 28898
+ 28887 28899
* 7637 28870
s 28901
+ 28889 28902
= 28903 1
+ 7597 1492
* 28905 28878
s 28906
+ 7962 7637
* 28908 28870
s 28909
* 1 28870
s 28911
= 28910 28912
= 1 23812
= 23812 1
+ 256 168
* 28916 471
s 28917
+ 433 256
* 28919 310
s 28920
= 28921 1
+ 7596 1492
s 28923
= 1 28908
+ 7962 1
+ 7961 1
s 28927
= 28926 28928
spec 11 7596 4630
spec 28929 1492 28930
refl 28905
law 28932
subst 28925 28905 28924 28931 28933
= 28921 193
* 28919 1
+ 1546 1304
= 28936 28937
+ 394 5
* 28939 1
+ 18202 59
= 28940 28941
all 28942
spec 80 256 4630
spec 28943 168 28944
spec 28938 471 28945
refl 28918
law 28947
subst 28935 28917 28923 28946 28948
subst 28922 28924 28905 28934 28949
s 17893
= 23812 28951
s 2194
= 1 28919
addS 256 17
law 28955
refl 28916
law 28957
subst 28954 28916 28953 28956 28958
= 394 193
+ 433 112
= 1 28961
refl 2194
law 28963
subst 28962 2194 127 4630 28964
refl 433
law 28966
subst 28960 127 2194 28965 28967
subst 26483 28953 28916 28959 28968
refl 23783
law 28970
subst 28952 433 28916 28969 28971
subst 28915 28918 28905 28950 28972
subst 28914 23783 28905 28973 28971
refl 28907
law 28975
subst 28913 28905 23783 28974 28976
+ 28887 28898
s 28978
+ 28889 28901
s 28980
= 28981 193
= 1 28909
* 28908 1
* 7962 1
* 7637 1
+ 28985 28986
= 28984 28987
+ 28858 5
* 28989 1
* 28858 1
+ 28991 59
= 28990 28992
all 28993
spec 80 7597 4630
spec 28994 1492 28995
spec 28988 28878 28996
refl 28906
law 28998
subst 28983 28906 28978 28997 28999
refl 28979
law 29001
subst 28982 28978 28906 29000 29002
addS 28887 28898
law 29004
subst 28904 28979 28907 29003 29005
subst 28904 28907 28883 28977 29006
+ 28889 193
= 28896 29008
= 1 28901
= 28901 1
* 168 22034
* 471 28877
* 29012 29013
* 310 28869
* 1 29015
= 29016 28894
* 256 28868
= 1 29018
= 29018 1
* 256 371
* 433 23479
= 29022 1546
refl 29021
law 29024
subst 29023 371 471 4630 29025
+ 28539 14523
+ 17236 29027
+ 5 29028
= 1 29022
= 29022 1
+ 5 17236
* 27055 29032
* 26462 26916
= 29034 1
+ 29032 29027
+ 26916 1
+ 17 28248
= 29037 29038
spec 26235 17236 26236
spec 29039 29027 29040
* 51 29032
* 112 29032
+ 29042 29043
* 51 26916
* 127 26916
+ 29045 29046
= 29047 1
+ 29032 29043
+ 26916 29046
= 29050 29037
= 29046 1
+ 14523 28539
+ 1 13706
= 28220 29054
spec 15 14523 4630
spec 29055 28539 29056
* 112 17236
+ 148 29058
* 127 17238
+ 146 29060
= 29061 1
+ 14523 29058
+ 13706 29060
= 29064 28220
= 29060 1
* 5 712
* 17 13272
= 29068 70
refl 29067
law 29070
subst 29069 712 17238 27289 29071
* 14523 17
* 13706 1
* 17 20493
= 29074 29075
spec 17261 112 17262
spec 29076 17 29077
* 148 17
* 146 112
= 29080 17268
refl 29079
law 29082
subst 29081 148 14523 27621 29083
= 1 29080
* 146 1
* 127 70
= 29086 29087
spec 20478 5 20479
spec 29088 17 29089
subst 29085 29079 29058 29090 29083
subst 29066 29079 29073 29084 29091
subst 29066 29073 29067 29078 29092
subst 29066 29067 28539 29072 29093
refl 29063
law 29095
subst 29065 29058 28539 29094 29096
+ 1 29060
= 29061 29098
refl 29059
law 29100
subst 29099 148 14523 27621 29101
subst 29062 29063 29053 29097 29102
* 127 25
+ 146 20493
= 29104 29105
* 263 8
+ 17265 20530
= 29107 29108
all 29109
spec 74 112 4630
spec 29110 5 29111
spec 29106 17236 29112
subst 29052 29059 29053 29103 29113
subst 29052 29053 29027 29057 29114
refl 29049
law 29116
subst 29051 29043 29027 29115 29117
+ 1 29046
= 29047 29119
= 29045 1
* 51 17236
+ 237 29122
+ 7570 27666
= 29124 1
+ 5 29122
+ 17 27666
= 29127 25
spec 56 17236 4630
refl 29126
law 29130
subst 29128 29122 17236 29129 29131
+ 1 27666
= 29124 29133
refl 29123
law 29135
subst 29134 237 5 20813 29136
subst 29125 29126 29032 29132 29137
spec 27686 17236 27687
subst 29121 29123 29032 29138 29139
refl 29044
law 29141
subst 29120 29042 29032 29140 29142
subst 29048 29049 29036 29118 29143
spec 27781 29032 27782
subst 29035 29044 29036 29144 29145
subst 29035 29036 29029 29041 29146
* 27055 371
* 26462 23479
= 29149 27779
= 23479 1
* 28759 5
* 27055 17
= 29153 1
+ 237 69
+ 7570 712
= 29156 1
+ 5 69
+ 17 712
= 29159 25
refl 29158
law 29161
subst 29160 69 17236 17293 29162
= 29156 28564
refl 29155
law 29165
subst 29164 237 5 20813 29166
subst 29157 29158 29032 29163 29167
= 27760 27763
spec 19426 17 19427
spec 29169 5 29170
subst 29154 29155 29032 29168 29171
= 23479 13486
= 256 1
spec 24234 51 24235
= 1 27244
= 27244 1
= 27248 193
add0 17
law 29179
refl 28781
law 29181
subst 29178 16854 17 29180 29182
addS 17 0
law 29184
subst 29177 28781 168 29183 29185
refl 28777
law 29187
subst 29176 28777 168 29186 29188
subst 29174 28777 28759 29175 29189
refl 371
law 29191
subst 29173 168 28759 29190 29192
subst 29151 29152 29032 29172 29193
refl 29148
law 29195
subst 29150 371 29032 29194 29196
* 1 23479
= 29022 29198
subst 29199 256 27055 27261 29025
subst 29031 29148 29033 29197 29200
subst 29031 29033 29029 29147 29201
subst 29030 29021 29029 29202 29025
+ 5 14523
* 28759 29204
+ 17 13706
* 27055 29206
= 29207 1
+ 17236 28539
+ 29204 29209
+ 17238 28638
+ 29206 29211
= 29212 1
+ 14523 29209
+ 5 29214
+ 13706 29211
+ 17 29216
= 29217 25
= 29216 1
+ 17236 29053
+ 13706 28638
+ 17238 29221
= 29222 28248
refl 29220
law 29224
subst 29223 29053 29027 29057 29225
+ 13706 28248
+ 17238 28220
= 29227 29228
+ 2811 8
+ 2811 1
+ 5 29231
= 29230 29232
all 29233
spec 34 14523 4630
spec 29234 17236 29235
spec 29229 28539 29236
subst 29219 29220 29028 29226 29237
refl 29215
law 29239
subst 29218 29214 29028 29238 29240
+ 29206 1
+ 17 28220
= 29242 29243
spec 26235 14523 26236
spec 29244 29209 29245
subst 29213 29215 29029 29241 29246
* 51 29204
* 17 29204
+ 29248 29249
* 51 29206
* 112 29206
+ 29251 29252
= 29253 1
+ 29204 29249
+ 29206 29252
= 29256 29242
= 29252 1
+ 69 28674
* 112 13706
+ 712 29260
= 29261 1
+ 17236 28674
+ 17238 29260
= 29264 28248
= 29260 1
* 17236 112
spec 17302 112 17303
* 712 127
= 29269 20571
refl 28684
law 29271
subst 29270 69 17236 17293 29272
= 1 29269
spec 28582 112 28583
subst 29274 28684 28674 29275 29272
subst 29266 28684 29267 29273 29276
subst 29266 29267 28539 29268 29277
refl 29263
law 29279
subst 29265 28674 28539 29278 29280
+ 1 29260
= 29261 29282
refl 29259
law 29284
subst 29283 69 17236 17293 29285
subst 29262 29263 29209 29281 29286
* 112 25
+ 712 1255
= 29288 29289
spec 27114 5 27115
spec 29290 14523 29291
subst 29258 29259 29209 29287 29292
refl 29255
law 29294
subst 29257 29249 29209 29293 29295
+ 1 29252
= 29253 29297
= 29251 1
+ 237 28344
* 51 13706
+ 7570 29301
= 29302 1
+ 5 28344
+ 17 29301
= 29305 25
spec 56 14523 4630
refl 29304
law 29308
subst 29306 28344 14523 29307 29309
+ 1 29301
= 29302 29311
refl 29300
law 29313
subst 29312 237 5 20813 29314
subst 29303 29304 29204 29310 29315
spec 27686 14523 27687
subst 29299 29300 29204 29316 29317
refl 29250
law 29319
subst 29298 29248 29204 29318 29320
subst 29254 29255 29210 29296 29321
spec 29169 29204 29170
subst 29208 29250 29210 29322 29323
subst 29208 29210 29029 29247 29324
* 28759 22034
* 27055 28868
= 29327 27760
= 28868 1
* 27055 5
* 26462 17
= 29331 1
+ 237 148
+ 7570 146
= 29334 1
+ 5 148
+ 17 146
= 29337 25
refl 29336
law 29339
subst 29338 148 14523 27621 29340
+ 1 146
= 29334 29342
refl 29333
law 29344
subst 29343 237 5 20813 29345
subst 29335 29336 29204 29341 29346
spec 27781 5 27782
subst 29332 29333 29204 29347 29348
= 28868 13486
refl 22034
law 29351
subst 29350 256 27055 27261 29352
subst 29329 29330 29204 29349 29353
refl 29326
law 29355
subst 29328 22034 29204 29354 29356
* 1 28868
= 29018 29358
refl 29012
law 29360
subst 29359 168 28759 29190 29361
subst 29020 29326 29205 29357 29362
subst 29020 29205 29029 29325 29363
subst 29020 29029 29021 29203 29364
subst 29020 29021 7596 29026 29365
subst 29019 29012 7596 29366 29361
* 7961 1
= 29368 28894
= 1 29015
= 29015 1
* 471 256
* 29372 7596
* 310 433
* 29374 7961
* 1 7961
= 29375 29376
spec 17907 256 17908
refl 29373
law 29379
subst 29377 29372 7596 29378 29380
= 1 29375
* 29374 1
* 310 1546
= 29383 29384
spec 17937 256 17938
spec 29385 7596 29386
subst 29382 29373 29013 29387 29380
subst 29371 29373 28842 29381 29388
refl 29013
law 29390
subst 29370 29013 28842 29389 29391
refl 28843
law 29393
subst 29369 28842 29013 29392 29394
subst 29017 7596 29012 29367 29395
* 28868 1
* 7637 29397
* 29018 17218
= 29398 29399
* 23767 59
* 1543 21026
= 29401 29402
all 29403
* 19340 59
* 2115 70
= 29405 29406
all 29407
all 29408
spec 1354 168 4630
spec 29409 471 29410
spec 29404 22034 29411
spec 29400 28877 29412
subst 29011 29014 28843 29396 29413
refl 28898
law 29415
subst 29010 28898 28843 29414 29416
refl 28892
law 29418
subst 29009 28843 28898 29417 29419
subst 28897 28900 28883 29007 29420
+ 28889 1
= 28890 29422
refl 28888
law 29424
subst 29423 28841 28844 4630 29425
subst 28891 28892 28883 29421 29426
+ 28870 1
* 7962 29428
+ 28889 28985
= 29429 29430
* 28858 8
+ 28859 28991
= 29432 29433
all 29434
spec 74 7597 4630
spec 29435 28878 29436
spec 29431 1 29437
subst 28886 28888 28883 29427 29438
mp 28884 28885 29439
intro 29440
mp 28876 28880 29441
intro 29442
mp 28867 4630 29443
intro 29444
gen 29445
mp 28847 28856 29446
intro 29447
dne 29448
mp 28840 4630 29449
intro 29450
gen 29451
mp 28742 28831 29452
intro 29453
dne 29454
mp 28739 4630 29455
intro 29456
gen 29457
mp 1373 4630 29458
intro 29459
dne 29460
intro 29461
intro 29462
intro 29463
intro 29464
gen 29465
gen 29466
gen 29467
gen 29468
mp 1396 28729 29469
intro 29470
* 13272 69
= 29472 1
* 112 83
* 112 69
* 127 29475
= 29476 1
* 112 20713
* 146 148
= 1 29479
spec 29088 70 29089
refl 1350
law 29482
subst 29480 1350 29478 29481 29483
= 29476 20493
= 29475 1
* 17 148
= 1 29487
= 29487 1
= 29487 70
refl 20713
law 29491
subst 29490 70 13486 28297 29492
subst 29489 28672 28535 28693 29493
subst 29488 20713 28535 29494 29492
* 17 64
= 29058 1
* 1 69
= 29067 59
refl 29498
law 29500
subst 29499 69 17236 17293 29501
* 13486 5
spec 28291 5 28292
* 70 5
= 29079 13486
refl 29505
law 29507
subst 29506 70 13486 28297 29508
= 1 29079
spec 17260 5 28302
subst 29510 29505 29496 29511 29508
subst 29497 29505 29503 29509 29512
subst 29497 29503 29498 29504 29513
subst 29497 29498 28535 29502 29514
= 29475 1255
refl 83
law 29517
subst 29516 59 64 20758 29518
subst 29486 29496 28535 29515 29519
subst 29486 28535 20713 29495 29520
refl 29474
law 29522
subst 29485 83 20713 29521 29523
subst 29477 29478 1350 29484 29524
spec 27597 59 27598
subst 29473 29474 1350 29525 29526
gen 29527
gen 29528
gen 29529
gen 29530
mp 1355 29471 29531
intro 29532
spec 1338 1 4630
mp 1246 29534 4630
* 17 28186
s 29536
= 2142 29537
imp 29538 89
all 29539
imp 29540 89
s 59
* 6 29542
= 29543 1342
spec 29539 29542 4630
s 64
* 193 29546
* 1 1
* 1 29548
s 29549
= 29547 29550
subst 14162 5 193 4630 14164
* 6 5
s 29553
* 14146 29554
= 29555 1
+ 29548 29549
+ 29548 29557
+ 29548 29558
+ 1 29559
+ 1 29560
+ 1 29561
+ 51 29562
+ 51 29563
* 193 193
* 193 29565
s 29566
* 6 6
* 6 29568
s 29569
= 1 29570
= 29570 1
+ 29563 51
+ 1340 1341
+ 1340 29574
+ 1340 29575
+ 5 29576
+ 5 29577
+ 5 29578
+ 51 29579
+ 29580 51
= 29581 1
+ 29562 51
+ 51 29583
+ 29579 51
+ 51 29585
= 29586 231
= 29585 1
+ 51 29561
+ 1 29589
spec 27716 29561 27718
+ 29561 51
+ 1 29592
+ 29578 51
+ 5 29594
= 29595 8
= 29594 1
+ 51 29560
+ 1 29598
spec 27716 29560 27718
+ 29560 51
+ 1 29601
+ 29577 51
+ 5 29603
= 29604 8
= 29603 1
+ 51 29559
+ 1 29607
spec 27716 29559 27718
+ 29559 51
+ 1 29610
+ 29576 51
+ 5 29612
= 29613 8
= 29612 1
+ 51 29558
+ 29548 29616
+ 1340 231
+ 1340 1
+ 51 29619
= 29618 29620
+ 28186 8
+ 28186 1
+ 5 29623
= 29622 29624
all 29625
spec 34 29548 4630
spec 29626 51 29627
spec 29621 29558 29628
+ 29558 51
+ 29548 29630
+ 29575 51
+ 1340 29632
= 29633 29619
= 29632 1
+ 51 29557
+ 29548 29636
spec 29621 29557 29628
+ 29557 51
+ 29548 29639
+ 29574 51
+ 1340 29641
= 29642 29619
= 29641 1
+ 51 29549
+ 29548 29645
spec 29621 29549 29628
+ 29549 51
+ 29548 29648
+ 1341 51
+ 1340 29650
= 29651 29619
+ 1341 1
+ 1 1341
= 29653 29654
spec 15 29549 4630
spec 29655 51 29656
refl 29649
law 29658
subst 29652 29648 29645 29657 29659
+ 29574 1
+ 1340 29653
= 29661 29662
+ 28186 5
+ 29664 1
= 29665 29622
all 29666
spec 23 29548 4630
spec 29667 29549 29668
spec 29663 51 29669
subst 29644 29649 29646 29660 29670
subst 29644 29646 29636 29647 29671
refl 29640
law 29673
subst 29643 29639 29636 29672 29674
+ 29575 1
+ 1340 29661
= 29676 29677
spec 29667 29557 29668
spec 29678 51 29679
subst 29635 29640 29637 29675 29680
subst 29635 29637 29616 29638 29681
refl 29631
law 29683
subst 29634 29630 29616 29682 29684
+ 29576 1
+ 1340 29676
= 29686 29687
spec 29667 29558 29668
spec 29688 51 29689
subst 29615 29631 29617 29685 29690
subst 29615 29617 29607 29629 29691
refl 29611
law 29693
subst 29614 29610 29607 29692 29694
+ 29577 1
+ 5 29686
= 29696 29697
spec 22 29559 26276
spec 29698 51 29699
subst 29606 29611 29608 29695 29700
subst 29606 29608 29598 29609 29701
refl 29602
law 29703
subst 29605 29601 29598 29702 29704
+ 29578 1
+ 5 29696
= 29706 29707
spec 22 29560 26276
spec 29708 51 29709
subst 29597 29602 29599 29705 29710
subst 29597 29599 29589 29600 29711
refl 29593
law 29713
subst 29596 29592 29589 29712 29714
+ 29579 1
+ 5 29706
= 29716 29717
spec 22 29561 26276
spec 29718 51 29719
subst 29588 29593 29590 29715 29720
subst 29588 29590 29563 29591 29721
refl 29584
law 29723
subst 29587 29583 29563 29722 29724
+ 29580 1
+ 51 29716
= 29726 29727
spec 19081 29562 19082
spec 29728 51 29729
subst 29582 29584 29564 29725 29730
s 29563
= 1 29581
+ 29563 0
s 29734
+ 29580 0
s 29736
= 29737 193
add0 29563
law 29739
refl 29735
law 29741
subst 29738 29734 29563 29740 29742
addS 29563 0
law 29744
subst 29582 29735 29732 29743 29745
refl 29573
law 29747
subst 29733 29573 29732 29746 29748
= 29570 193
= 29569 1
+ 1 29548
+ 1 29752
+ 51 29753
* 231 29754
+ 5 1340
+ 5 29756
+ 51 29757
* 19077 29758
= 29759 1
+ 1 29558
+ 29754 29761
+ 5 29575
+ 29758 29763
= 29764 1
+ 29753 29761
+ 51 29766
+ 29757 29763
+ 51 29768
= 29769 231
= 29768 1
+ 29752 29761
+ 1 29772
+ 29756 29763
+ 5 29774
= 29775 8
= 29774 1
+ 29548 29761
+ 1 29778
+ 1340 29763
+ 5 29780
= 29781 8
+ 1340 8
+ 5 29619
= 29783 29784
spec 29626 1 29627
spec 29785 29558 29786
refl 29779
law 29788
subst 29782 29778 29560 29787 29789
+ 29756 1
= 29791 29784
spec 22 29548 26276
spec 29792 29761 29793
subst 29777 29779 29561 29790 29794
refl 29773
law 29796
subst 29776 29772 29561 29795 29797
+ 29757 1
+ 5 29791
= 29799 29800
spec 22 29752 26276
spec 29801 29761 29802
subst 29771 29773 29562 29798 29803
refl 29767
law 29805
subst 29770 29766 29562 29804 29806
+ 29758 1
+ 51 29799
= 29808 29809
spec 19081 29753 19082
spec 29810 29761 29811
subst 29765 29767 29563 29807 29812
* 51 29754
* 1 29754
+ 29814 29815
* 51 29758
* 5 29758
+ 29817 29818
= 29819 1
+ 29754 29815
+ 29758 29818
= 29822 29808
= 29818 1
* 1 29753
+ 52 29825
* 5 29757
+ 17104 29827
= 29828 1
+ 1 29825
+ 5 29827
= 29831 8
= 29827 1
* 1 29752
+ 29548 29834
* 5 29756
+ 1340 29836
= 29837 29619
* 5 8
+ 1340 59
= 29839 29840
spec 73 1 26375
spec 29841 29548 29842
refl 29835
law 29844
subst 29838 29834 29557 29843 29845
spec 29841 29752 29842
subst 29833 29835 29558 29846 29847
refl 29830
law 29849
subst 29832 29825 29558 29848 29850
+ 1 29827
= 29828 29852
refl 29826
law 29854
subst 29853 52 1 17107 29855
subst 29829 29830 29761 29851 29856
spec 26389 29753 26390
subst 29824 29826 29761 29857 29858
refl 29821
law 29860
subst 29823 29815 29761 29859 29861
+ 1 29818
= 29819 29863
= 29817 1
* 51 29753
+ 14493 29866
* 51 29757
+ 14493 29868
= 29869 1
+ 51 29866
+ 51 29868
= 29872 231
= 29868 1
* 51 29752
+ 55 29875
* 51 29756
+ 237 29877
= 29878 1
+ 1 29875
+ 5 29877
= 29881 8
= 29877 1
* 51 29548
+ 55 29884
* 51 1340
+ 237 29886
= 29887 1
+ 1 29884
+ 5 29886
= 29890 8
spec 56 29548 4630
refl 29889
law 29893
subst 29891 29884 29548 29892 29894
+ 1 29886
= 29887 29896
refl 29885
law 29898
subst 29897 55 1 21191 29899
subst 29888 29889 29752 29895 29900
spec 20648 1 20649
spec 20647 29548 29902
subst 29883 29885 29752 29901 29903
refl 29880
law 29905
subst 29882 29875 29752 29904 29906
+ 1 29877
= 29878 29908
refl 29876
law 29910
subst 29909 55 1 21191 29911
subst 29879 29880 29753 29907 29912
spec 20647 29752 29902
subst 29874 29876 29753 29913 29914
refl 29871
law 29916
subst 29873 29866 29753 29915 29917
+ 1 29868
= 29869 29919
refl 29867
law 29921
subst 29920 14493 51 14576 29922
subst 29870 29871 29754 29918 29923
spec 28362 29753 28363
subst 29865 29867 29754 29924 29925
refl 29816
law 29927
subst 29864 29814 29754 29926 29928
subst 29820 29821 29762 29862 29929
spec 19426 1 19427
spec 19425 29754 29931
subst 29760 29816 29762 29930 29932
subst 29760 29762 29563 29813 29933
* 231 29565
* 19077 29568
= 29936 19423
= 29568 1
* 231 231
* 19077 19077
= 29940 1
+ 231 29752
spec 19080 29752 28799
* 1 231
+ 28360 29944
* 51 19077
* 5 19077
+ 29946 29947
= 29948 1
+ 231 29944
+ 19077 29947
= 29951 19078
= 29947 1
+ 52 29548
+ 17104 1340
+ 1 1340
= 29955 29956
refl 29954
law 29958
subst 29957 52 1 17107 29959
spec 26389 1 26390
subst 29953 29954 29752 29960 29961
refl 29950
law 29963
subst 29952 29944 29752 29962 29964
+ 1 29947
= 29948 29966
= 29946 1
+ 14493 237
= 29969 1
+ 51 55
+ 51 237
= 29972 231
refl 29971
law 29974
subst 29973 55 1 21191 29975
+ 1 237
= 29969 29977
refl 28361
law 29979
subst 29978 14493 51 14576 29980
subst 29970 29971 231 29976 29981
spec 28362 1 28363
subst 29968 28361 231 29982 29983
refl 29945
law 29985
subst 29967 28360 231 29984 29986
subst 29949 29950 29942 29965 29987
spec 19425 231 29931
subst 29941 29945 29942 29988 29989
subst 29941 29942 29754 29943 29990
* 231 193
* 19077 6
= 29993 19423
refl 29992
law 29995
subst 29994 193 231 28820 29996
* 1 6
= 29568 29998
refl 29565
law 30000
subst 29999 193 231 28820 30001
subst 29938 29992 29939 29997 30002
subst 29938 29939 29754 29991 30003
refl 29935
law 30005
subst 29937 29565 29754 30004 30006
* 1 29568
= 29569 30008
refl 29566
law 30010
subst 30009 193 231 28820 30011
subst 29751 29935 29755 30007 30012
subst 29751 29755 29563 29934 30013
refl 29567
law 30015
subst 29750 29566 29563 30014 30016
subst 29572 29732 29573 29749 30017
subst 29572 29573 29564 29731 30018
subst 29571 29567 29564 30019 30016
+ 51 231
+ 51 29752
* 30021 30022
+ 51 19077
+ 51 29756
* 30024 30025
= 30026 1
+ 1 29761
+ 51 30028
+ 30022 30029
+ 5 29763
+ 51 30031
+ 30025 30032
= 30033 1
+ 29752 30029
+ 51 30035
+ 29756 30032
+ 51 30037
= 30038 231
= 30037 1
+ 29548 30029
+ 1 30041
+ 1340 30032
+ 5 30043
= 30044 8
= 30043 1
+ 29548 30028
+ 51 30047
+ 1340 30031
+ 51 30049
= 30050 231
= 30049 1
spec 29785 29761 29786
subst 30052 29779 29561 29790 30053
refl 30048
law 30055
subst 30051 30047 29561 30054 30056
spec 29621 30028 29628
subst 30046 30048 29589 30057 30058
refl 30042
law 30060
subst 30045 30041 29589 30059 30061
spec 29792 30029 29793
subst 30040 30042 29590 30062 30063
subst 30040 29590 29563 29591 30064
refl 30036
law 30066
subst 30039 30035 29563 30065 30067
+ 30025 1
+ 51 29791
= 30069 30070
spec 19081 29752 19082
spec 30071 30029 30072
subst 30034 30036 29564 30068 30073
* 51 30022
* 231 30022
+ 30075 30076
* 51 30025
* 19077 30025
+ 30078 30079
= 30080 1
+ 30022 30076
+ 30025 30079
= 30083 30069
= 30079 1
+ 1 29557
+ 30022 30086
+ 5 29574
+ 30025 30088
= 30089 1
+ 29752 30086
+ 51 30091
+ 29756 30088
+ 51 30093
= 30094 231
= 30093 1
+ 29548 30086
+ 1 30097
+ 1340 30088
+ 5 30099
= 30100 8
spec 29785 29557 29786
refl 30098
law 30103
subst 30101 30097 29761 30102 30104
spec 29792 30086 29793
subst 30096 30098 30028 30105 30106
refl 30092
law 30108
subst 30095 30091 30028 30107 30109
spec 30071 30086 30072
subst 30090 30092 30029 30110 30111
* 1 30022
+ 30075 30113
* 5 30025
+ 30078 30115
= 30116 1
+ 30022 30113
+ 30025 30115
= 30119 30069
= 30115 1
+ 52 29834
+ 17104 29836
= 30123 1
+ 1 29834
+ 5 29836
= 30126 8
refl 30125
law 30128
subst 30127 29834 29557 29843 30129
+ 1 29836
= 30123 30131
refl 30122
law 30133
subst 30132 52 1 17107 30134
subst 30124 30125 30086 30130 30135
spec 26389 29752 26390
subst 30121 30122 30086 30136 30137
refl 30118
law 30139
subst 30120 30113 30086 30138 30140
+ 1 30115
= 30116 30142
= 30078 1
+ 14493 29875
+ 14493 29877
= 30146 1
+ 51 29875
+ 51 29877
= 30149 231
refl 30148
law 30151
subst 30150 29875 29752 29904 30152
= 30146 29908
refl 30145
law 30155
subst 30154 14493 51 14576 30156
subst 30147 30148 30022 30153 30157
spec 28362 29752 28363
subst 30144 30145 30022 30158 30159
refl 30114
law 30161
subst 30143 30075 30022 30160 30162
subst 30117 30118 30087 30141 30163
spec 19425 30022 29931
subst 30085 30114 30087 30164 30165
subst 30085 30087 30029 30112 30166
refl 30082
law 30168
subst 30084 30076 30029 30167 30169
+ 1 30079
= 30080 30171
refl 30077
law 30173
subst 30172 30075 30022 30160 30174
subst 30081 30082 30030 30170 30175
* 30024 1
+ 55 19423
= 30177 30178
spec 19426 231 19427
spec 30179 30022 30180
subst 30027 30077 30030 30176 30181
subst 30027 30030 29564 30074 30182
* 193 1
s 30184
* 30021 30185
* 30024 29554
= 30187 30177
= 29554 1
+ 29752 51
+ 29756 51
= 30191 1
+ 51 29548
+ 1 30193
spec 27716 29548 27718
+ 29548 51
+ 1 30196
+ 1340 51
+ 5 30198
= 30199 8
= 29619 29956
spec 15 29548 4630
spec 30201 51 30202
refl 30197
law 30204
subst 30200 30196 30193 30203 30205
spec 29792 51 29793
subst 30192 30197 30194 30206 30207
subst 30192 30194 30022 30195 30208
s 29752
= 1 30191
+ 29752 0
s 30212
+ 29756 0
s 30214
= 30215 193
add0 29752
law 30217
refl 30213
law 30219
subst 30216 30212 29752 30218 30220
addS 29752 0
law 30222
subst 30192 30213 30210 30221 30223
refl 30190
law 30225
subst 30211 30190 30210 30224 30226
= 29554 193
= 29553 1
* 231 1
* 19077 5
= 30231 1
+ 55 29548
+ 237 1340
= 30234 29956
refl 30233
law 30236
subst 30235 55 1 21191 30237
spec 19425 1 29931
subst 30232 30233 29752 30238 30239
= 29553 64
refl 30184
law 30242
subst 30241 193 231 28820 30243
subst 30229 30230 29752 30240 30244
refl 30185
law 30246
subst 30228 30184 29752 30245 30247
subst 30189 30210 30190 30227 30248
subst 30189 30190 30022 30209 30249
refl 30186
law 30251
subst 30188 30185 30022 30250 30252
* 1 29554
= 29555 30254
s 193
= 14146 1
+ 231 51
+ 19077 51
= 30259 1
+ 51 14603
+ 51 28775
= 30262 231
refl 30261
law 30264
subst 30263 14603 231 28804 30265
spec 19080 51 28799
subst 30260 30261 30021 30266 30267
s 231
= 1 30259
+ 231 0
s 30271
+ 19077 0
s 30273
= 30274 193
add0 231
law 30276
refl 30272
law 30278
subst 30275 30271 231 30277 30279
addS 231 0
law 30281
subst 30260 30272 30269 30280 30282
refl 30258
law 30284
subst 30270 30258 30269 30283 30285
= 14146 193
refl 30256
law 30288
subst 30287 193 231 28820 30289
subst 30257 30269 30258 30286 30290
subst 30257 30258 30021 30268 30291
* 30256 30185
refl 30293
law 30294
subst 30255 30256 30021 30292 30295
subst 29556 30186 30023 30253 30296
subst 29556 30023 29564 30183 30297
subst 29556 29564 29567 30020 30298
subst 29551 193 5 29552 30299
mp 29544 29545 30300
intro 30301
mp 29541 4630 30302
intro 30303
gen 30304
mp 196 29535 30305
intro 30306
dne 30307
intro 30308
gen 30309
mp 1348 29533 30310
intro 30311
spec 17150 1 17151
mp 1246 30313 4630
mp 14813 30314 14853
intro 30315
mp 192 14865 30316
intro 30317
gen 30318
mp 1339 30312 30319
intro 30320
imp 1326 89
all 30322
= 25008 17
imp 30324 89
all 30325
imp 30326 89
imp 30327 89
imp 1591 30328
imp 30329 89
imp 30330 89
all 30331
imp 30332 89
* 193 5
spec 1316 30334 4630
spec 30333 17 30335
imp 1599 89
all 30337
imp 30338 89
spec 30337 1 4630
imp 25015 1599
* 1376 1
+ 30342 5
= 30343 471
imp 30344 89
all 30345
imp 30346 89
imp 30347 89
imp 7291 30348
imp 30349 89
imp 30350 7300
all 30351
= 1319 310
imp 30353 89
all 30354
imp 30355 89
imp 30356 89
imp 361 30357
imp 30358 89
= 310 363
imp 30360 89
all 30361
imp 30362 89
imp 30363 89
imp 361 30364
imp 30365 89
imp 30359 30366
all 30367
all 30368
spec 1330 112 4630
spec 30369 17 30370
spec 30352 5 30371
spec 30341 1 30372
mp 1326 30373 4630
mp 370 30340 30374
intro 30375
mp 30339 4630 30376
intro 30377
gen 30378
mp 30323 30336 30379
intro 30380
dne 30381
gen 30382
gen 30383
gen 30384
mp 1337 30321 30385
intro 30386
mp 1325 4630 25138
intro 30388
dne 30389
mp 361 4630 30390
mp 1323 4630 4630
intro 30392
intro 30393
mp 1325 4630 30394
intro 30395
dne 30396
spec 267 1 4630
= 1 25151
subst 30399 1319 127 4630 25159
subst 22009 1319 363 25160 30400
mp 364 30398 30401
intro 30402
mp 269 4630 30403
intro 30404
gen 30405
mp 1322 30397 30406
intro 30407
dne 30408
mp 367 30391 30409
intro 30410
intro 30411
gen 30412
gen 30413
gen 30414
gen 30415
mp 1331 30387 30416
intro 30417
= 1305 168
imp 30419 89
all 30420
imp 30421 89
imp 30422 89
imp 1303 30423
imp 30424 89
imp 30425 89
all 30426
imp 30427 89
imp 1315 30428
all 30429
= 7 168
imp 30431 89
all 30432
imp 30433 89
+ 2142 5
= 30435 0
imp 30436 89
all 30437
imp 30438 89
imp 30439 89
imp 30434 30440
imp 30441 89
imp 30442 89
all 30443
imp 30444 89
ind 1315
+ 58 0
= 30447 0
imp 30448 89
all 30449
imp 30450 89
imp 30451 89
imp 235 30452
imp 30453 89
spec 30443 0 4630
mp 235 4630 28744
* 193 0
+ 30457 0
= 30458 0
spec 30449 0 4630
* 6 0
+ 30461 0
= 30462 1
mul0 193
law 30464
add0 30457
law 30466
subst 30463 30457 0 30465 30467
mp 30459 30460 30468
intro 30469
mp 30451 30456 30470
intro 30471
mp 30454 30455 30472
intro 30473
mp 30445 30446 30474
+ 1546 5
= 30476 256
imp 30477 89
all 30478
imp 30479 89
imp 30480 89
imp 16652 30481
imp 30482 89
imp 30483 89
all 30484
imp 30485 89
mp 1309 4630 4630
intro 30487
intro 30488
mp 1311 4630 30489
intro 30490
dne 30491
+ 18202 5
= 30493 433
imp 30494 89
all 30495
imp 30496 89
imp 30497 89
imp 4377 30498
imp 30499 89
imp 30500 89
all 30501
imp 30502 89
= 6 256
imp 30504 89
= 13868 433
imp 30506 89
all 30507
imp 30508 89
+ 1546 168
= 30510 256
imp 30511 89
all 30512
imp 30513 89
imp 30514 89
imp 30509 30515
imp 30516 89
spec 30501 6 4630
imp 28774 89
imp 30519 15701
imp 13912 30520
spec 210 6 4630
spec 30521 256 30522
mp 24436 30523 4630
mp 30505 30524 4630
mp 30509 4630 30525
+ 1304 6
= 30527 168
spec 30512 1 4630
+ 1543 168
= 30530 1
s 1305
s 25181
= 30533 193
refl 30532
law 30535
subst 30534 1305 17 4630 30536
addS 1304 5
law 30538
subst 30531 30532 168 30537 30539
mp 30528 30529 30540
intro 30541
mp 30514 30526 30542
intro 30543
mp 30517 30518 30544
intro 30545
mp 30503 4630 30546
intro 30547
+ 1546 0
= 30549 256
imp 30550 89
all 30551
imp 30552 89
imp 30553 89
imp 18067 30554
imp 30555 89
spec 30501 0 4630
spec 235 112 4630
mp 18067 4630 30558
* 256 193
+ 30560 0
= 30561 168
spec 30551 193 4630
+ 25584 0
= 30564 1
+ 1304 256
= 25429 1
+ 64 1
+ 64 168
= 30568 30569
= 1 433
= 1 168
refl 6
law 30573
subst 30572 6 256 4630 30574
refl 256
law 30576
subst 30571 256 6 30575 30577
+ 58 6
refl 30579
law 30580
subst 30570 6 256 30578 30581
subst 30567 30527 168 30540 30582
mulS 256 1
law 30584
add0 30560
law 30586
subst 30565 30560 30566 30585 30587
subst 30565 30566 168 30583 30588
mp 30562 30563 30589
intro 30590
mp 30553 30559 30591
intro 30592
mp 30556 30557 30593
intro 30594
mp 30503 4630 30595
intro 30596
mp 30505 30548 30597
intro 30598
dne 30599
mp 30503 4630 30600
intro 30601
gen 30602
mp 1308 30492 30603
intro 30604
dne 30605
intro 30606
mp 1311 4630 25320
intro 30608
dne 30609
mp 1303 30607 30610
mp 30486 4630 30611
intro 30612
gen 30613
mp 1314 4630 30614
intro 30615
dne 30616
intro 30617
gen 30618
mp 30430 30475 30619
gen 30620
mp 1317 30418 30621
intro 30622
imp 15706 1285
imp 1246 30624
all 30625
imp 30626 1289
imp 30627 89
imp 30628 89
imp 1246 30629
imp 30630 89
imp 30631 89
all 30632
imp 30633 89
imp 1297 30634
all 30635
imp 14786 1285
imp 1246 30637
all 30638
imp 30639 200
imp 30640 89
imp 30641 89
imp 1246 30642
imp 30643 89
imp 30644 89
all 30645
imp 30646 89
ind 1297
= 59 168
imp 30649 89
all 30650
imp 30651 89
imp 14786 30652
imp 1246 30653
all 30654
imp 102 89
imp 30655 30656
imp 30657 89
imp 30658 89
imp 235 30659
imp 30660 89
spec 30645 193 4630
= 231 0
imp 30663 89
all 30664
imp 30665 89
spec 181 0 4630
imp 108 1246
imp 1242 30668
all 30669
spec 125 51 4630
spec 30670 1 30671
spec 30669 0 30672
mp 1246 30673 4630
mp 14786 30674 4630
mp 30666 30667 30675
intro 30676
dne 30677
intro 30678
intro 30679
gen 30680
mp 30655 4630 30681
mp 102 30682 24990
intro 30683
mp 30658 30456 30684
intro 30685
mp 30661 30662 30686
intro 30687
mp 30647 30648 30688
= 8 433
imp 30690 89
all 30691
imp 30692 89
imp 30693 1285
imp 1246 30694
all 30695
imp 1610 89
imp 30696 30697
imp 30698 89
imp 30699 89
imp 1246 30700
imp 30701 89
imp 30702 89
all 30703
imp 30704 89
* 5 168
= 231 30706
imp 30707 89
all 30708
imp 30709 89
* 17 256
= 59 30711
imp 30712 89
all 30713
imp 30714 89
imp 15706 30715
imp 1246 30716
all 30717
= 113 30706
imp 30719 89
all 30720
imp 30721 89
imp 30722 89
imp 30718 30723
imp 30724 89
imp 30725 89
imp 30710 30726
imp 30727 89
spec 30703 29998 4630
= 231 168
imp 30730 89
all 30731
imp 30732 89
spec 1253 1 4630
spec 1252 6 30734
mp 1246 30735 4630
spec 235 5 4630
mp 30733 30736 30737
mp 30710 4630 30738
imp 30572 89
= 70 112
imp 30741 89
all 30742
imp 30743 89
= 70 148
imp 30745 89
all 30746
imp 30747 89
imp 30744 30748
spec 1266 1 4630
spec 1265 5 30750
spec 30749 168 30751
imp 1363 1411
imp 1246 30753
spec 30754 1 4630
mp 1246 30755 4630
spec 1268 17 8116
spec 209 168 8114
mp 15706 30758 4630
mp 30740 30759 4630
mp 1303 30757 30760
mp 1281 30756 30761
mp 1285 30752 30762
mp 30715 4630 30763
intro 30764
= 64 30706
spec 30713 5 4630
= 13486 30711
subst 8164 1 168 4630 8166
* 1 256
= 1304 30770
spec 66 168 4630
spec 30771 5 30772
subst 30768 168 1 30769 30773
mp 30766 30767 30774
intro 30775
mp 30715 4630 30776
intro 30777
mp 30740 30765 30778
intro 30779
dne 30780
intro 30781
intro 30782
gen 30783
mp 30718 4630 30784
= 8 30706
imp 30786 89
all 30787
imp 30788 89
spec 24226 1 24227
spec 25824 29998 30790
mp 121 30791 4630
spec 1276 1 4630
spec 1275 6 30793
mp 30733 30794 30737
mp 30789 30792 30795
mp 30722 30785 30796
intro 30797
mp 30725 30739 30798
intro 30799
mp 30728 30729 30800
intro 30801
intro 30802
mp 121 4630 4630
intro 30804
intro 30805
mp 1290 4630 30806
intro 30807
dne 30808
mp 121 30803 30809
intro 30810
mp 1288 4630 4630
intro 30812
intro 30813
mp 1290 4630 30814
intro 30815
dne 30816
mp 1288 30811 30817
intro 30818
mp 1291 4630 4630
intro 30820
intro 30821
mp 1293 4630 30822
intro 30823
dne 30824
mp 1291 30819 30825
intro 30826
mp 1293 4630 24397
intro 30828
dne 30829
mp 1246 30827 30830
intro 30831
mp 1294 30832 4630
mp 30705 4630 30833
intro 30834
gen 30835
mp 1296 4630 30836
intro 30837
dne 30838
intro 30839
gen 30840
mp 30636 30689 30841
gen 30842
mp 1299 30623 30843
intro 30844
+ 26329 1
= 30846 69
imp 30847 89
all 30848
imp 30849 89
= 25 26329
imp 30851 89
all 30852
imp 30853 89
= 113 27100
imp 30855 89
all 30856
imp 30857 89
+ 27100 1
= 30859 5
imp 30860 89
all 30861
imp 30862 89
imp 30863 121
imp 30858 30864
spec 25825 17104 25826
spec 30865 59 30866
= 5 17104
spec 25677 17104 25678
= 1 26329
refl 17104
law 30871
subst 30870 17104 5 26347 30872
mp 30868 30869 30873
mp 30854 30867 30874
= 30859 148
imp 30876 89
all 30877
imp 30878 89
imp 1246 30879
imp 16388 30880
= 147 27111
imp 30882 89
all 30883
imp 30884 89
imp 108 30885
imp 16444 30886
all 30887
+ 17241 1
= 30889 148
imp 30890 89
all 30891
imp 30892 89
imp 108 30893
imp 12005 30894
all 30895
all 30896
spec 157 5 4630
spec 30897 5 30898
spec 30888 51 30899
spec 30881 1 30900
mp 16824 30901 24430
mp 1246 30902 4630
mp 30850 30875 30903
intro 30904
gen 30905
gen 30906
mp 1277 30845 30907
intro 30908
+ 28777 1
= 30910 28775
imp 30911 89
all 30912
imp 30913 89
= 19497 18
imp 30915 89
all 30916
imp 30917 89
imp 30918 25822
all 30919
spec 166 5 4630
spec 30920 1 30921
spec 164 51 30922
= 169 28775
imp 30924 89
all 30925
imp 30926 89
= 30910 168
imp 30928 89
all 30929
imp 30930 89
+ 27244 1
= 30932 256
imp 30933 89
all 30934
imp 30935 89
= 30932 5
imp 30937 89
all 30938
imp 30939 89
imp 13912 30940
imp 30936 30941
+ 26484 1
= 30943 17
imp 30944 89
all 30945
imp 30946 89
= 30943 5
imp 30948 89
all 30949
imp 30950 89
imp 108 30951
imp 30947 30952
all 30953
spec 125 28775 4630
spec 30954 6 30955
spec 30942 14603 30956
= 28775 6
imp 28779 30940
spec 110 28775 4630
spec 30959 6 30960
subst 30572 6 19077 28792 30574
subst 28779 19077 6 30962 28776
mp 30958 30961 30963
mp 30931 30957 30964
= 7 28775
imp 30966 89
all 30967
imp 30968 89
= 273 168
imp 30970 89
all 30971
imp 30972 89
imp 186 13912
imp 30973 30974
spec 14640 193 14641
spec 30975 14603 30976
mp 173 30977 4630
= 193 14603
imp 28802 186
spec 110 193 4630
spec 30980 14603 30981
subst 28805 14603 231 28804 28818
subst 28802 231 14603 30983 28820
mp 30979 30982 30984
mp 30969 30978 30985
mp 30927 30965 30986
mp 30914 30923 30987
intro 30988
gen 30989
gen 30990
mp 1270 30909 30991
intro 30992
= 20493 712
imp 30994 89
all 30995
imp 30996 89
* 112 64
= 30998 69
spec 30995 64 4630
* 127 17236
= 31001 1
* 1255 5
* 27111 17
= 31004 13486
refl 31003
law 31006
subst 31005 1255 17 4630 31007
= 1 31004
spec 20478 1 20479
spec 27146 5 31010
subst 31009 31003 30998 31011 31007
subst 31002 31003 69 31008 31012
mp 30999 31000 31013
intro 31014
mp 30997 4630 31015
intro 31016
gen 31017
mp 1258 4630 31018
intro 31019
dne 31020
intro 31021
gen 31022
gen 31023
gen 31024
mp 1267 30993 31025
intro 31026
+ 14493 1
= 31028 69
imp 31029 89
all 31030
imp 31031 89
= 231 14493
imp 31033 89
all 31034
imp 31035 89
= 31028 5
imp 31037 89
all 31038
imp 31039 89
imp 31040 1246
imp 31036 31041
spec 30670 14493 30671
spec 31042 59 31043
= 51 14493
= 51 1
imp 31046 1246
spec 110 51 4630
spec 31047 14493 31048
= 1 14493
refl 14493
law 31051
subst 31050 14493 51 14576 31052
mp 31045 31049 31053
mp 31036 31044 31054
= 31028 148
imp 31056 89
all 31057
imp 31058 89
imp 1246 31059
imp 1473 31060
= 25878 27111
imp 31062 89
all 31063
imp 31064 89
imp 108 31065
imp 1359 31066
all 31067
spec 25893 5 25894
spec 31068 51 31069
spec 31061 1 31070
mp 1242 31071 4630
mp 1246 31072 4630
mp 31032 31055 31073
intro 31074
intro 31075
gen 31076
gen 31077
mp 1254 31027 31078
intro 31079
= 51 382
imp 31081 89
all 31082
imp 31083 89
imp 31084 89
imp 380 31085
imp 31086 89
imp 14463 31087
imp 1223 31088
all 31089
all 31090
imp 31091 14483
imp 31092 89
imp 31093 89
imp 14456 31094
imp 31095 89
imp 31096 89
all 31097
imp 31098 89
spec 1236 51 4630
= 373 14527
imp 31101 89
all 31102
imp 31103 89
+ 14532 371
= 51 31105
imp 31106 89
all 31107
imp 31108 89
imp 31109 89
imp 31104 31110
imp 31111 89
imp 14522 31112
imp 1223 31113
all 31114
all 31115
imp 31116 14545
imp 31117 89
imp 31118 89
imp 14507 31119
imp 31120 89
spec 31097 51 4630
mp 31116 4630 14653
mp 14507 31123 14621
intro 31124
mp 31118 14622 31125
intro 31126
mp 31121 31122 31127
intro 31128
mp 31099 31100 31129
intro 31130
mp 1238 31080 31131
intro 31132
mp 1117 4630 11988
spec 14640 1 14641
spec 27853 5 31135
mp 186 31136 4630
mp 204 31137 4630
mp 14626 14627 31138
intro 31139
dne 31140
intro 31141
mp 1213 31134 31142
intro 31143
intro 31144
gen 31145
gen 31146
mp 1219 31133 31147
intro 31148
imp 2474 1102
imp 132 191
imp 31151 89
imp 31150 31152
imp 31153 89
imp 31154 89
all 31155
imp 31156 89
spec 31155 1 4630
intro 4630
mp 1106 4630 31159
mp 117 4630 4630
intro 31161
dne 31162
intro 31163
mp 1107 31160 31164
intro 31165
mp 1110 31158 31166
intro 31167
mp 31157 4630 31168
intro 31169
gen 31170
mp 203 25675 31171
intro 31172
dne 31173
mp 1113 4630 31174
intro 31175
= 14585 5
imp 204 31177
imp 108 1116
imp 31179 89
imp 31178 31180
imp 31181 89
spec 1111 0 4630
= 16852 1
spec 214 1 4630
spec 213 5 31185
mp 204 31186 4630
mp 108 31187 4630
subst 31184 1 5 31188 28810
intro 31189
mp 31178 4630 31190
mp 31179 31191 11988
intro 31192
mp 31182 31183 31193
intro 31194
mp 1113 4630 31195
intro 31196
mp 200 31176 31197
intro 31198
dne 31199
gen 31200
gen 31201
mp 1115 31149 31202
intro 31203
= 0 244
imp 31205 89
all 31206
imp 31207 89
imp 31208 89
imp 242 31209
imp 31210 89
= 0 265
imp 31212 89
all 31213
imp 31214 89
imp 31215 89
imp 262 31216
imp 31217 89
+ 112 263
s 31219
+ 31220 1
= 31221 310
imp 31222 89
all 31223
imp 31224 89
= 304 837
imp 31226 89
all 31227
imp 31228 89
= 311 333
imp 31229 31230
= 8996 274
imp 31232 89
all 31233
imp 31234 89
imp 31235 320
imp 31236 89
imp 31231 31237
imp 31238 89
= 9476 274
imp 31240 89
all 31241
imp 31242 89
imp 31243 331
= 334 667
imp 9506 508
imp 31246 89
imp 31247 89
imp 31245 31248
imp 31249 89
imp 31250 89
all 31251
imp 31252 89
imp 31253 89
all 31254
imp 31255 89
imp 31256 89
all 31257
imp 31258 89
imp 31259 89
all 31260
imp 31261 89
imp 31229 31262
imp 31263 89
imp 31244 31264
imp 31265 89
* 275 299
s 31267
= 7 31268
imp 31269 89
all 31270
imp 31271 89
* 1 31268
+ 31273 5
= 435 31274
imp 31275 89
all 31276
imp 31277 89
imp 31278 89
imp 31272 31279
imp 31280 89
imp 31281 716
imp 31282 89
imp 31283 89
imp 9955 31284
imp 31285 89
imp 31286 89
imp 9941 31287
imp 31288 89
imp 31289 89
imp 31266 31290
imp 31291 89
imp 31292 89
imp 31239 31293
imp 31294 89
imp 31295 89
all 31296
imp 31297 89
imp 31298 89
all 31299
imp 31300 89
imp 31301 89
all 31302
imp 31303 89
imp 31304 89
all 31305
imp 31306 89
imp 31307 89
all 31308
imp 31309 89
imp 31225 31310
imp 31225 89
imp 31312 191
imp 31313 89
imp 31311 31314
imp 31315 89
= 0 762
imp 31317 89
all 31318
imp 31319 89
imp 31320 89
imp 760 31321
imp 31322 89
imp 31323 89
imp 31316 31324
imp 31325 89
imp 31326 89
imp 31218 31327
imp 31328 89
imp 31329 89
all 31330
imp 31331 89
imp 31332 89
all 31333
imp 31334 89
imp 255 31335
all 31336
imp 31337 89
imp 31211 31338
imp 31339 89
imp 31340 89
imp 31211 31341
imp 31342 89
imp 31343 89
all 31344
imp 31345 89
spec 1094 0 4630
* 51 0
s 31348
= 231 31349
imp 31350 89
all 31351
imp 31352 89
* 1 31349
+ 31354 0
= 0 31355
imp 31356 89
all 31357
imp 31358 89
imp 31359 89
imp 31353 31360
imp 31361 89
* 256 0
s 31363
= 169 31364
imp 31365 89
all 31366
imp 31367 89
* 1 31364
+ 31369 17
= 0 31370
imp 31371 89
all 31372
imp 31373 89
imp 31374 89
imp 31368 31375
imp 31376 89
* 754 0
s 31378
= 753 31379
imp 31380 89
all 31381
imp 31382 89
* 1 31379
+ 31384 18
= 0 31385
imp 31386 89
all 31387
imp 31388 89
imp 31389 89
imp 31383 31390
imp 31391 89
imp 31392 89
imp 3562 31393
imp 31394 89
imp 31395 89
imp 31377 31396
imp 31397 89
imp 31398 89
all 31399
imp 31400 89
imp 31401 89
all 31402
imp 31403 89
imp 255 31404
all 31405
imp 31406 89
imp 31362 31407
imp 31408 89
imp 31409 89
imp 31362 31410
imp 31411 89
spec 31344 0 4630
spec 235 31348 4630
mp 31353 4630 31414
* 0 31349
+ 31416 0
= 0 31417
spec 31357 0 4630
= 1 31417
= 31417 1
+ 0 0
= 31417 14585
= 31416 1
* 0 51
spec 49 51 4630
= 31416 48
= 31349 193
mul0 51
law 31429
refl 31349
law 31431
subst 31428 31348 0 31430 31432
refl 31416
law 31434
subst 31427 31349 51 31433 31435
subst 31424 31425 0 31426 31436
refl 31417
law 31438
subst 31423 31416 0 31437 31439
subst 31421 31422 0 16758 31440
subst 31420 31417 0 31441 31439
mp 31418 31419 31442
intro 31443
mp 31359 31415 31444
intro 31445
mp 31362 4630 31446
mp 31406 31447 27864
intro 31448
mp 31409 31447 31449
intro 31450
mp 31412 31413 31451
intro 31452
mp 31346 31347 31453
intro 31454
gen 31455
gen 31456
gen 31457
gen 31458
gen 31459
mp 1101 31204 31460
intro 31461
= 298 837
imp 31463 89
all 31464
imp 31465 89
imp 647 5057
all 31467
all 31468
imp 31469 684
imp 31470 89
imp 31471 89
imp 350 31472
imp 31473 89
imp 31474 89
all 31475
imp 31476 89
imp 31477 89
all 31478
imp 31479 89
imp 31480 5089
imp 31481 89
imp 31482 89
imp 643 31483
imp 31484 89
imp 31485 89
imp 5041 31486
imp 31487 89
imp 31488 89
imp 4978 31489
imp 31490 89
imp 31491 89
all 31492
imp 31493 89
imp 31494 89
all 31495
imp 31496 89
imp 31497 89
all 31498
imp 31499 89
imp 31500 89
all 31501
imp 31502 89
imp 31503 89
all 31504
imp 31505 89
imp 31466 31506
imp 31466 89
imp 31508 191
imp 31509 89
imp 31507 31510
imp 31511 89
imp 31512 770
imp 31513 89
imp 31514 89
imp 272 31515
imp 31516 89
imp 31517 89
all 31518
imp 31519 89
imp 31520 89
all 31521
imp 31522 89
imp 5658 31523
all 31524
imp 31525 89
imp 5654 31526
imp 31527 89
imp 31528 89
imp 251 31529
imp 31530 89
imp 31531 89
all 31532
imp 31533 89
imp 31534 89
all 31535
imp 31536 89
imp 31537 31324
imp 31538 89
imp 31539 89
imp 31218 31540
imp 31541 89
imp 31542 89
all 31543
imp 31544 89
imp 31545 89
all 31546
imp 31547 89
imp 255 31548
all 31549
imp 31550 89
imp 31211 31551
imp 31552 89
imp 31553 89
imp 31211 31554
imp 31555 89
imp 31556 89
all 31557
imp 31558 89
spec 818 0 4630
imp 4117 31393
imp 31561 89
imp 31562 89
imp 31377 31563
imp 31564 89
imp 31565 89
all 31566
imp 31567 89
imp 31568 89
all 31569
imp 31570 89
imp 255 31571
all 31572
imp 31573 89
imp 31362 31574
imp 31575 89
imp 31576 89
imp 31362 31577
imp 31578 89
spec 31557 0 4630
mp 31573 31447 27864
intro 31581
mp 31576 31447 31582
intro 31583
mp 31579 31580 31584
intro 31585
mp 31559 31560 31586
intro 31587
gen 31588
gen 31589
gen 31590
gen 31591
gen 31592
mp 825 31462 31593
intro 31594
imp 97 235
spec 175 0 4630
spec 31596 1 31597
mp 97 31598 14819
gen 31599
mp 236 31595 31600
intro 31601
imp 117 89
= 221 220
* 112 193
= 220 31605
imp 31606 15747
imp 2474 31607
= 31605 221
= 112 5
imp 31609 31610
imp 25822 31611
all 31612
spec 226 5 4630
spec 31613 17 31614
spec 31608 1 31615
imp 30697 1363
spec 206 17 4630
spec 31617 5 31618
mp 31603 31619 4630
mp 1105 31616 31620
* 112 6
= 1 31622
refl 220
law 31624
subst 31623 220 221 4630 31625
mp 31604 31621 31626
subst 14162 5 17 31627 14164
mp 37 4630 31628
intro 31629
= 31605 220
imp 31631 15745
imp 132 31632
* 127 193
= 31634 221
= 127 5
imp 31635 31636
imp 24223 31637
all 31638
spec 226 17 4630
spec 31639 5 31640
spec 31633 1 31641
mp 117 31642 4630
mp 222 31643 4630
mp 37 4630 31644
intro 31645
mp 31603 31630 31646
intro 31647
dne 31648
intro 31649
gen 31650
gen 31651
gen 31652
mp 230 31602 31653
intro 31654
= 29998 0
= 127 128
= 1 16931
refl 16862
law 31659
subst 31658 16862 112 27251 31660
subst 31657 0 1 14853 31661
subst 17227 113 17 4630 31662
intro 31663
= 30568 0
= 20746 0
imp 31666 191
spec 218 64 4630
spec 31667 1 31668
+ 17236 5
= 31670 1
= 1 30706
mulS 1 5
law 31673
refl 29998
law 31675
subst 31672 29998 30568 31674 31676
subst 31671 29998 0 4630 31677
mp 31665 31669 31678
mp 191 31664 31679
intro 31680
+ 31622 29998
+ 31622 0
= 31682 31683
+ 1 30706
= 31685 14585
= 30706 0
imp 31686 31687
+ 1 30711
= 31689 13
= 30711 5
imp 31690 31691
all 31692
spec 46 29998 4630
spec 31693 0 31694
spec 31688 31622 31695
* 127 168
+ 31697 30706
= 31698 1
* 113 6
* 19496 168
= 31701 1
* 17 6
* 112 168
= 31704 1
+ 31697 0
= 1 31706
add0 31622
law 31708
refl 31683
law 31710
subst 31707 31683 31622 31709 31711
= 1 31697
refl 31622
law 31714
subst 31713 31622 31703 4630 31715
subst 31705 31622 31683 31712 31716
* 1 168
= 31701 31718
refl 31700
law 31720
subst 31719 113 17 4630 31721
subst 31702 31703 31683 31717 31722
+ 14523 112
+ 64 31724
+ 1 31725
= 1 31701
* 24233 19077
+ 5 127
* 31729 28759
= 31730 1
+ 1 64
+ 31732 31724
+ 29032 1
+ 5 20746
= 31734 31735
spec 22 64 26276
spec 31736 31724 31737
* 1 19077
* 112 19077
+ 31739 31740
* 5 28759
* 127 28759
+ 31742 31743
= 31744 1
+ 31732 31740
+ 29032 31743
= 31747 31734
= 31743 1
+ 112 14523
spec 26702 14523 26703
+ 27100 148
* 127 51
+ 31753 146
= 31754 1
+ 112 148
+ 127 146
= 31757 128
refl 31756
law 31759
subst 31758 148 14523 27621 31760
= 31754 29342
spec 53 112 4630
refl 31752
law 31764
subst 31762 27100 112 31763 31765
subst 31755 31756 31750 31761 31766
* 127 231
+ 31753 20493
= 31768 31769
spec 29110 51 29111
spec 31770 5 31771
subst 31749 31752 31750 31767 31772
subst 31749 31750 31724 31751 31773
refl 31746
law 31775
subst 31748 31740 31724 31774 31776
+ 1 31743
= 31744 31778
= 31742 1
+ 52 64
+ 17104 17236
+ 1 17236
= 31782 31783
refl 31781
law 31785
subst 31784 52 1 17107 31786
spec 26389 5 26390
subst 31780 31781 31732 31787 31788
refl 31741
law 31790
subst 31779 31739 31732 31789 31791
subst 31745 31746 31733 31777 31792
* 31729 1
+ 59 20493
= 31794 31795
spec 79 112 26400
spec 31796 19077 31797
subst 31731 31741 31733 31793 31798
subst 31731 31733 31726 31738 31799
* 24233 6
* 31729 168
= 31802 31794
refl 31801
law 31804
subst 31803 6 19077 28792 31805
spec 26702 1 26703
subst 31719 113 24233 31807 31721
subst 31702 31801 31728 31806 31808
subst 31702 31728 31726 31800 31809
subst 31727 31700 31726 31810 31721
+ 31724 31732
+ 13706 127
+ 31813 29032
= 31814 1
+ 64 112
+ 1 31816
+ 14523 31817
+ 17236 127
+ 5 31819
+ 13706 31820
= 31821 1
+ 14523 31816
+ 1 31823
+ 13706 31819
+ 5 31825
= 31826 8
+ 13706 20746
+ 17236 28220
= 31828 31829
spec 29234 64 29235
spec 31830 112 31831
refl 31824
law 31833
subst 31827 31823 31725 31832 31834
spec 29234 1 29235
spec 28222 31816 31836
subst 31822 31824 31726 31835 31837
+ 112 31732
+ 14523 31839
+ 127 29032
+ 13706 31841
= 31842 28220
= 31841 1
+ 112 64
+ 1 31845
+ 127 17236
+ 5 31847
= 31848 8
spec 26702 64 26703
refl 31846
law 31851
subst 31849 31845 31816 31850 31852
spec 26723 64 26724
subst 31844 31846 31817 31853 31854
refl 31840
law 31856
subst 31843 31839 31817 31855 31857
+ 31813 1
+ 13706 128
= 31859 31860
+ 2811 5
+ 31862 1
= 31863 29230
all 31864
spec 23 14523 4630
spec 31865 112 31866
spec 31861 31732 31867
subst 31815 31840 31818 31858 31868
subst 31815 31818 31726 31838 31869
+ 31724 29998
+ 31813 30706
= 31872 31859
= 30706 1
= 30706 59
subst 31875 6 19077 28792 31676
subst 31874 31739 31732 31789 31876
refl 31871
law 31878
subst 31873 29998 31732 31877 31879
= 31698 31685
= 31697 1
= 31697 20493
subst 31883 6 19077 28792 31715
subst 31882 31740 31724 31774 31884
refl 31682
law 31886
subst 31881 31622 31724 31885 31887
subst 31699 31871 31812 31880 31888
subst 31699 31812 31726 31870 31889
subst 31699 31726 31700 31811 31890
subst 31699 31700 31683 31723 31891
mp 31684 31696 31892
mp 31656 31681 31893
mp 15745 4630 31894
intro 31895
gen 31896
mp 116 4630 31897
intro 31898
dne 31899
intro 31900
intro 31901
gen 31902
gen 31903
gen 31904
mp 227 31655 31905
intro 31906
+ 5 193
= 31908 0
= 193 0
imp 31909 31910
imp 217 31911
all 31912
= 14585 0
imp 31914 1116
ind 217
mp 31915 31916 11988
= 9 0
nz 8
law 31919
= 752 1
+ 17 6
= 1 31922
addS 5 1
law 31924
refl 31908
law 31926
subst 31923 31908 9 31925 31927
subst 31921 31908 0 4630 31928
mp 31918 31920 31929
intro 31930
dne 31931
intro 31932
intro 31933
gen 31934
mp 31913 31917 31935
gen 31936
mp 219 31907 31937
intro 31938
spec 14127 1 14128
mp 108 31940 4630
mp 187 31941 4630
mp 186 31136 31942
mp 204 31943 4630
mp 14626 14627 31944
intro 31945
dne 31946
intro 31947
intro 31948
gen 31949
gen 31950
mp 215 31939 31951
intro 31952
spec 2467 1 4630
= 15847 1
= 1 133
refl 135
law 31957
subst 31956 135 17 4630 31958
subst 15768 17 135 31959 15770
= 15847 128
+ 51 24233
+ 112 193
+ 127 6
= 1 31964
= 31964 1
+ 112 231
+ 127 19077
= 31968 1
+ 51 113
+ 51 19496
= 31971 231
refl 31970
law 31973
subst 31972 113 24233 31807 31974
+ 127 231
+ 51 128
= 31976 31977
spec 26714 51 26715
spec 31978 1 31979
subst 31969 31970 31962 31975 31980
= 31964 128
refl 31963
law 31983
subst 31982 193 231 28820 31984
subst 31966 31967 31962 31981 31985
subst 31965 31963 31962 31986 31984
+ 27055 1
+ 26462 5
= 31989 1
+ 26462 1
= 31991 31977
spec 19081 112 19082
spec 31992 1 31993
subst 31990 31970 31962 31975 31994
= 15847 13
refl 273
law 31997
subst 31996 256 27055 27261 31998
subst 31955 31988 31962 31995 31999
subst 31955 31962 31963 31987 32000
subst 31961 193 5 29552 32001
subst 31955 135 17 31960 32002
mp 2432 31954 32003
intro 32004
mp 2469 4630 32005
intro 32006
gen 32007
mp 196 14866 32008
intro 32009
dne 32010
mp 2435 4630 32011
intro 32012
= 112 113
= 1 16862
refl 16854
law 32016
subst 32015 16854 17 29180 32017
subst 32014 0 1 14853 32018
subst 15749 25 5 4630 32019
mp 37 4630 32020
intro 32021
dne 32022
mp 2435 4630 32023
intro 32024
mp 192 32013 32025
intro 32026
dne 32027
mp 2435 4630 32028
intro 32029
gen 32030
mp 107 4630 32031
intro 32032
dne 32033
intro 32034
intro 32035
gen 32036
gen 32037
mp 211 31953 32038
intro 32039
imp 2053 15647
all 32041
imp 206 32042
all 32043
imp 97 89
imp 32045 14786
all 32046
ind 206
mp 97 4630 14819
intro 32049
dne 32050
intro 32051
gen 32052
mp 32047 32048 32053
spec 175 1 4630
spec 174 17 32055
spec 31617 1 4630
= 434 6
imp 32058 89
all 32059
imp 32060 89
imp 1610 32061
spec 175 17 4630
spec 32062 1 32063
mp 121 32064 4630
subst 8045 193 5 29552 32065
mp 2435 4630 32066
intro 32067
mp 1289 32057 32068
mp 1281 32056 32069
subst 30693 193 5 29552 32070
mp 14674 4630 32071
intro 32072
gen 32073
mp 196 14866 32074
intro 32075
dne 32076
mp 15647 4630 32077
intro 32078
spec 97 6 4630
subst 15706 0 1 14853 32080
mp 15647 4630 32081
intro 32082
mp 192 32079 32083
intro 32084
dne 32085
intro 32086
gen 32087
intro 32088
gen 32089
mp 32044 32054 32090
mp 207 32040 32091
intro 32092
imp 31910 89
= 6 193
imp 32095 89
all 32096
imp 32097 89
imp 32094 32098
imp 198 32099
all 32100
imp 1116 89
= 0 193
imp 32103 89
all 32104
imp 32105 89
imp 32102 32106
ind 198
mp 1116 4630 11987
intro 32109
dne 32110
intro 32111
mp 32107 32108 32112
= 193 193
spec 32096 1 4630
refl 193
law 32116
mp 32114 32115 32117
intro 32118
intro 32119
intro 32120
gen 32121
mp 32101 32113 32122
mp 199 32093 32123
intro 32124
spec 110 1 4630
spec 109 5 32126
subst 14162 5 1 4630 14164
mp 8164 32127 32128
mp 204 31137 32129
mp 14626 14627 32130
intro 32131
intro 32132
gen 32133
gen 32134
mp 190 32125 32135
intro 32136
nz 1
law 32138
= 31908 16852
+ 1 6
= 32141 14585
= 6 0
imp 32142 32143
+ 1 168
= 32145 13
= 168 5
imp 32146 32147
all 32148
spec 46 193 4630
spec 32149 0 32150
spec 32144 5 32151
= 31922 1
= 1 16854
refl 16852
law 32155
subst 32154 16852 5 17099 32156
subst 28758 5 16852 32157 4630
+ 17 19077
= 32159 1
+ 17 231
= 32161 28768
spec 26557 51 26558
spec 32162 1 32163
subst 32160 19079 28755 28766 32164
= 31922 25
subst 32166 193 231 28820 31927
subst 32153 27715 28755 32165 32167
subst 32153 28755 7 28797 32168
subst 32153 7 16852 32158 32169
mp 32140 32152 32170
mp 31910 32139 32171
mp 89 4630 32172
intro 32173
gen 32174
mp 179 4630 32175
intro 32176
dne 32177
intro 32178
gen 32179
mp 182 32137 32180
intro 32181
spec 30971 1 4630
+ 256 5
= 32184 193
= 1 135
refl 25
law 32187
subst 32186 25 5 4630 32188
subst 14162 5 25 32189 14164
= 32184 1
+ 51 42
s 25
= 1 7928
= 7928 1
+ 42 51
+ 5 112
+ 32197 51
= 32198 1
+ 1 28759
spec 27716 17 27718
+ 1 28777
+ 5 27244
= 32203 8
refl 32202
law 32205
subst 32204 28777 28759 29175 32206
+ 32197 1
= 32208 26555
spec 22 17 26276
spec 32209 51 32210
subst 32199 32202 32200 32207 32211
subst 32199 32200 32192 32201 32212
s 42
= 1 32198
+ 42 0
s 32216
+ 32197 0
s 32218
= 32219 193
add0 42
law 32221
refl 32217
law 32223
subst 32220 32216 42 32222 32224
addS 42 0
law 32226
subst 32199 32217 32214 32225 32227
refl 32196
law 32229
subst 32215 32196 32214 32228 32230
= 7928 193
spec 24234 1 24235
refl 32193
law 32234
subst 32232 25 42 32233 32235
subst 32195 32214 32196 32231 32236
subst 32195 32196 32192 32213 32237
subst 32194 32193 32192 32238 32235
+ 27055 5
= 32240 1
+ 51 135
= 32242 231
refl 28768
law 32244
subst 32243 25 42 32233 32245
= 31988 31970
spec 19081 17 19082
spec 32247 1 32248
subst 32241 28768 32192 32246 32249
= 32184 13
refl 169
law 32252
subst 32251 168 28759 29190 32253
subst 32191 28767 32192 32250 32254
subst 32191 32192 32193 32239 32255
subst 32185 25 5 32190 32256
mp 170 32183 32257
intro 32258
mp 30973 4630 32259
intro 32260
gen 32261
mp 107 4630 32262
intro 32263
dne 32264
intro 32265
gen 32266
gen 32267
mp 176 32182 32268
intro 32269
spec 130 1 4630
+ 113 5
= 32272 18
= 19497 113
= 19496 112
imp 32274 32275
= 23929 8
= 23928 5
imp 32277 32278
all 32279
spec 40 113 4630
spec 32280 17 32281
spec 32276 5 32282
+ 19496 17
= 32284 1
+ 1 32197
+ 133 5
= 1 32287
= 32287 1
+ 17 127
+ 32290 5
= 32291 1
+ 5 24233
spec 32 112 26573
+ 17 19496
= 32295 25
refl 26555
law 32297
subst 32296 113 24233 31807 32298
+ 32290 1
+ 17 128
= 32300 32301
spec 26235 112 26236
spec 32302 1 32303
subst 32292 26555 32293 32299 32304
subst 32292 32293 32286 32294 32305
= 32287 13
spec 26702 5 26703
refl 159
law 32309
subst 32307 135 32197 32308 32310
subst 32289 32208 32286 32306 32311
subst 32288 159 32286 32312 32310
+ 24233 5
+ 31729 17
= 32315 1
+ 1 135
+ 5 133
= 32318 8
refl 32317
law 32320
subst 32319 135 32197 32308 32321
+ 31729 1
= 32323 26722
spec 22 112 26276
spec 32324 5 32325
subst 32316 32317 32286 32322 32326
= 32284 42
refl 32272
law 32329
subst 32328 113 24233 31807 32330
subst 32285 32314 32286 32327 32331
subst 32285 32286 159 32313 32332
subst 32285 159 18 4630 32333
mp 32273 32283 32334
mp 114 32271 32335
intro 32336
mp 132 4630 32337
intro 32338
gen 32339
mp 162 4630 32340
intro 32341
dne 32342
intro 32343
gen 32344
gen 32345
gen 32346
mp 167 32270 32347
intro 32348
+ 20482 1
= 32350 146
imp 32351 89
all 32352
imp 32353 89
+ 20484 1
= 32355 20482
imp 32356 89
all 32357
imp 32358 89
+ 14523 20493
+ 20482 32360
= 32361 146
spec 32357 32360 4630
+ 13706 64
+ 20484 32364
= 32365 17268
= 1 26133
refl 1455
law 32368
subst 32367 1455 127 4630 32369
subst 21972 127 1455 32370 22084
* 26133 5
+ 13706 32372
+ 20484 32373
* 26133 1
= 32374 32375
= 1 19496
refl 113
law 32378
subst 32377 113 17 4630 32379
subst 15768 17 113 32380 15770
= 32374 1
+ 14523 2811
+ 20522 32383
+ 64 32384
* 1455 113
* 26133 19496
= 1 32387
= 32387 1
+ 5 263
* 32390 24233
+ 17 471
* 32392 31729
= 32393 1
+ 64 14523
+ 20522 2811
+ 32395 32396
+ 17236 13706
+ 13409 13610
+ 32398 32399
= 32400 1
+ 14523 32396
+ 64 32402
+ 13706 32399
+ 17236 32404
= 32405 20746
+ 13706 26207
+ 13409 28220
= 32407 32408
spec 29234 20522 29235
spec 32409 2811 32410
refl 32403
law 32412
subst 32406 32402 32384 32411 32413
+ 32398 1
= 32415 31829
spec 21652 14523 21653
spec 32416 32396 32417
subst 32401 32403 32385 32414 32418
* 5 24233
* 263 24233
+ 32420 32421
* 17 31729
* 471 31729
+ 32423 32424
= 32425 1
+ 32395 32421
+ 32398 32424
= 32428 32415
= 32424 1
+ 20530 20482
+ 17920 20484
= 32432 1
+ 20522 20482
+ 13409 20484
= 32435 26207
refl 32434
law 32437
subst 32436 20482 2811 20487 32438
+ 1 20484
= 32432 32440
refl 32431
law 32442
subst 32441 20530 20522 20535 32443
subst 32433 32434 32396 32439 32444
* 471 8
+ 17920 17219
= 32446 32447
spec 20610 1 20611
spec 32448 112 32449
subst 32430 32431 32396 32445 32450
refl 32427
law 32452
subst 32429 32421 32396 32451 32453
+ 1 32424
= 32425 32455
= 32423 1
+ 59 14523
+ 69 13706
= 32459 29054
refl 32458
law 32461
subst 32460 59 64 20758 32462
spec 72 112 21175
subst 32457 32458 32395 32463 32464
refl 32422
law 32466
subst 32456 32420 32395 32465 32467
subst 32426 32427 32397 32454 32468
* 32392 1
+ 70 17219
= 32470 32471
spec 20792 263 20793
spec 32472 24233 32473
subst 32394 32422 32397 32469 32474
subst 32394 32397 32385 32419 32475
* 32390 113
* 32392 19496
= 32478 32470
refl 32477
law 32480
subst 32479 113 24233 31807 32481
* 1 19496
= 32387 32483
spec 19182 5 19183
refl 32386
law 32486
subst 32484 1455 32390 32485 32487
subst 32389 32477 32391 32482 32488
subst 32389 32391 32385 32476 32489
subst 32388 32386 32385 32490 32487
+ 20522 14523
+ 64 32492
+ 2811 32493
+ 13409 13706
+ 17236 32495
+ 13610 32496
= 32497 1
+ 2811 32492
+ 64 32499
+ 13610 32495
+ 17236 32501
= 32502 20746
= 32501 1
+ 2811 14523
+ 20522 32505
+ 13610 13706
+ 13409 32507
= 32508 26207
+ 13610 1
+ 1 13610
= 32510 32511
spec 15 2811 4630
spec 32512 14523 32513
refl 32506
law 32515
subst 32509 32505 32383 32514 32516
+ 13610 26207
+ 13409 32510
= 32518 32519
+ 13644 8
+ 13644 1
+ 5 32522
= 32521 32523
all 32524
spec 34 2811 4630
spec 32525 20522 32526
spec 32520 14523 32527
subst 32504 32506 32384 32517 32528
refl 32500
law 32530
subst 32503 32499 32384 32529 32531
+ 13610 20746
+ 17236 32510
= 32533 32534
spec 32525 64 32526
spec 32535 32492 32536
subst 32498 32500 32385 32532 32537
* 1455 1
+ 14523 32539
+ 2811 32540
+ 13610 32373
= 32542 32510
= 32373 1
+ 64 20522
+ 14523 32545
+ 17236 13409
+ 13706 32547
= 32548 1
+ 14523 20522
+ 64 32550
+ 13706 13409
+ 17236 32552
= 32553 20746
spec 29055 20522 29056
refl 32551
law 32556
subst 32554 32550 32492 32555 32557
spec 31830 20522 31831
subst 32549 32551 32493 32558 32559
= 32373 28220
= 32372 1
* 32390 1
* 32392 5
= 32564 1
+ 59 20530
+ 69 17920
= 32567 1
+ 64 20530
+ 17236 17920
= 32570 20746
refl 32569
law 32572
subst 32571 20530 20522 20535 32573
= 32567 21189
refl 32566
law 32576
subst 32575 59 64 20758 32577
subst 32568 32569 32545 32574 32578
spec 32472 1 32473
subst 32565 32566 32545 32579 32580
= 32372 64
refl 32539
law 32583
subst 32582 1455 32390 32485 32584
subst 32562 32563 32545 32581 32585
refl 32540
law 32587
subst 32561 32539 32545 32586 32588
subst 32544 32546 32493 32560 32589
refl 32541
law 32591
subst 32543 32540 32493 32590 32592
+ 1 32373
= 32374 32594
+ 20482 32540
refl 32596
law 32597
subst 32595 20482 2811 20487 32598
subst 32382 32541 32494 32593 32599
subst 32382 32494 32385 32538 32600
subst 32382 32385 32386 32491 32601
subst 32376 113 17 32381 32602
subst 32366 1455 127 32371 32603
mp 32362 32363 32604
intro 32605
mp 32359 4630 32606
intro 32607
gen 32608
mp 116 4630 32609
intro 32610
dne 32611
mp 32354 4630 32612
intro 32613
gen 32614
mp 131 4630 32615
intro 32616
dne 32617
intro 32618
intro 32619
gen 32620
gen 32621
gen 32622
gen 32623
mp 158 32349 32624
intro 32625
+ 1790 1
= 32627 133
imp 32628 89
all 32629
imp 32630 89
+ 11800 1
= 32632 1790
imp 32633 89
all 32634
imp 32635 89
+ 1790 8
= 32637 133
spec 32634 8 4630
+ 11800 18
= 32640 24233
+ 26133 1
= 32640 32642
= 32640 1
+ 5 31219
+ 1 32645
+ 1455 113
+ 26133 19496
= 1 32648
= 32648 1
+ 32390 24233
+ 32392 31729
= 32652 1
+ 1 31219
+ 5 32654
spec 32 31219 26573
+ 263 24233
+ 5 32657
+ 471 31729
+ 17 32659
= 32660 25
= 32659 1
+ 1 1790
+ 5 11800
= 32664 8
spec 19182 112 19183
refl 32663
law 32667
subst 32665 1790 31219 32666 32668
+ 471 8
+ 5 1859
= 32670 32671
spec 19043 1 19044
spec 32672 112 32673
subst 32662 32663 32654 32669 32674
refl 32658
law 32676
subst 32661 32657 32654 32675 32677
+ 32392 1
+ 17 1859
= 32679 32680
spec 26235 263 26236
spec 32681 24233 32682
subst 32653 32658 32655 32678 32683
subst 32653 32655 32646 32656 32684
+ 32390 113
+ 32392 19496
= 32687 32679
refl 32686
law 32689
subst 32688 113 24233 31807 32690
+ 1 19496
= 32648 32692
refl 32647
law 32694
subst 32693 1455 32390 32485 32695
subst 32650 32686 32651 32691 32696
subst 32650 32651 32646 32685 32697
subst 32649 32647 32646 32698 32695
+ 31219 13
+ 127 471
+ 32701 26285
= 32702 1
+ 1 32390
+ 112 32704
+ 5 32392
+ 127 32706
= 32707 1
+ 112 32390
+ 1 32709
+ 127 32392
+ 5 32711
= 32712 8
+ 127 25
= 32714 32301
spec 26714 5 26715
spec 32715 263 32716
refl 32710
law 32718
subst 32713 32709 32645 32717 32719
spec 26723 32390 26724
subst 32708 32710 32646 32720 32721
+ 263 13
+ 112 32723
+ 471 26285
+ 127 32725
= 32726 128
= 32725 1
+ 1 1455
+ 5 26133
= 32730 8
refl 32729
law 32732
subst 32731 1455 32390 32485 32733
spec 32672 5 32673
subst 32728 32729 32704 32734 32735
refl 32724
law 32737
subst 32727 32723 32704 32736 32738
+ 32701 1
+ 127 1859
= 32740 32741
+ 1455 1
= 32743 26711
all 32744
spec 23 112 4630
spec 32745 263 32746
spec 32742 13 32747
subst 32703 32724 32705 32739 32748
subst 32703 32705 32646 32722 32749
+ 31219 8
+ 32701 18
= 32752 32740
refl 32751
law 32754
subst 32753 8 13 26515 32755
+ 1 18
= 32640 32757
refl 32637
law 32759
subst 32758 1790 31219 32666 32760
subst 32644 32751 32700 32756 32761
subst 32644 32700 32646 32750 32762
subst 32644 32646 32647 32699 32763
subst 32643 113 17 32381 32764
subst 32641 1455 127 32371 32765
mp 32638 32639 32766
intro 32767
mp 32636 4630 32768
intro 32769
gen 32770
mp 116 4630 32771
intro 32772
dne 32773
mp 32631 4630 32774
intro 32775
gen 32776
mp 131 4630 32777
intro 32778
dne 32779
intro 32780
intro 32781
gen 32782
gen 32783
gen 32784
gen 32785
mp 145 32626 32786
intro 32787
= 19498 17
spec 12003 8 4630
+ 263 18
= 32791 1
= 32791 13
= 1 23928
subst 32794 19496 112 4630 24057
subst 15186 112 19496 32795 15188
+ 1 31729
+ 23928 5
= 1 32798
= 32798 1
+ 24230 5
= 32801 1
+ 5 22062
spec 32 127 26573
+ 17 1455
= 32805 25
spec 21632 1 21633
refl 26722
law 32808
subst 32806 128 22062 32807 32809
+ 24230 1
+ 17 12001
= 32811 32812
spec 26235 127 26236
spec 32813 1 32814
subst 32802 26722 32803 32810 32815
subst 32802 32803 32797 32804 32816
= 32798 13
spec 21632 5 21633
refl 19497
law 32820
subst 32818 19496 31729 32819 32821
subst 32800 32323 32797 32817 32822
subst 32799 19497 32797 32823 32821
+ 127 13
+ 263 26285
= 32826 1
+ 5 23928
= 32828 8
refl 32692
law 32830
subst 32829 19496 31729 32819 32831
all 32672
spec 34 127 4630
spec 32833 1 32834
spec 26713 5 32835
subst 32827 32692 32797 32832 32836
= 32791 12001
refl 19498
law 32839
subst 32838 8 13 26515 32840
subst 32792 32825 32797 32837 32841
subst 32792 32797 19497 32824 32842
subst 32793 19496 112 32796 32843
subst 32792 113 17 32381 32844
mp 32789 32790 32845
intro 32846
mp 12005 4630 32847
intro 32848
gen 32849
mp 116 4630 32850
intro 32851
dne 32852
mp 25822 4630 32853
intro 32854
gen 32855
mp 116 4630 32856
intro 32857
dne 32858
intro 32859
intro 32860
gen 32861
gen 32862
gen 32863
mp 126 32788 32864
intro 32865
spec 106 0 4630
= 16854 1
subst 32868 5 1 4630 17099
mp 31184 32867 32869
intro 32870
intro 32871
gen 32872
gen 32873
mp 111 32866 32874
intro 32875
= 14603 193
spec 100 51 4630
= 1 6
subst 32879 193 231 28820 32117
subst 28806 231 193 32880 28804
mp 32877 32878 32881
intro 32882
gen 32883
mp 103 32876 32884
intro 32885
spec 95 1 4630
spec 3 1 4630
mp 3 32887 32888
intro 32889
gen 32890
mp 98 32886 32891
intro 32892
= 14585 1
spec 90 0 4630
mp 32894 32895 28810
intro 32896
gen 32897
mp 93 32893 32898
intro 32899
* 69 193
* 17 221
= 32901 32902
imp 84 32903
all 32904
* 1 0
* 5 32906
= 1187 32907
ind 84
* 69 0
= 32910 1
* 5 0
* 17 0
= 32913 70
= 1 32912
mul0 1
law 32916
refl 32906
law 32918
subst 32915 32906 0 32917 32919
refl 32912
law 32921
subst 32914 0 32906 32920 32922
= 1 32913
mul0 5
law 32925
subst 32924 32912 0 32926 32922
subst 14813 32912 32907 32923 32927
mul0 59
law 32929
subst 32911 0 32907 32928 32930
mp 32908 32909 32931
* 712 6
= 32933 1
+ 82 69
+ 713 712
= 32936 1
+ 83 69
+ 29475 712
= 32939 1
+ 59 5
* 17 32941
+ 69 17
* 112 32943
= 32944 1255
= 1 31703
mulS 5 1
law 32947
refl 221
law 32949
subst 32946 221 32941 32948 32950
refl 32942
law 32952
subst 32945 32941 221 32951 32953
= 1 32944
+ 69 1
* 112 32956
+ 29475 1255
= 32957 32958
spec 27114 59 27115
spec 32959 5 32960
subst 32955 32942 32938 32961 32953
subst 32940 32942 32902 32954 32962
= 32936 28564
refl 32935
law 32965
subst 32964 82 83 4630 32966
subst 32937 32938 32902 32963 32967
mulS 69 1
law 32969
subst 32934 32935 32902 32968 32970
intro 32971
gen 32972
mp 32905 32932 32973
gen 32974
gen 32975
mp 87 32900 32976
intro 32977
* 2847 5
= 32979 1
* 1 18
* 5 2847
= 32982 1
+ 13486 64
+ 14523 17236
= 32985 1
+ 70 64
+ 148 17236
+ 148 1
= 32988 32989
spec 66 1 4630
spec 65 5 32991
refl 32987
law 32993
subst 32990 64 59 32992 32994
= 32985 31783
spec 65 17 32991
refl 32984
law 32998
subst 32996 13486 70 32997 32999
subst 32986 32987 77 32995 33000
* 5 113
+ 14523 59
= 33002 33003
spec 73 17 26375
spec 33004 5 33005
subst 32983 32984 77 33001 33006
* 2847 1
* 1 2847
= 33008 33009
spec 66 18 4630
spec 33010 1 33011
subst 32980 32981 77 33007 33012
gen 33013
gen 33014
gen 33015
mp 81 32978 33016
intro 33017
* 17 31908
+ 69 220
= 33019 33020
imp 72 33021
all 33022
* 5 14585
+ 59 32912
= 33024 33025
ind 72
* 17 16852
= 33028 1
= 69 1
+ 59 0
+ 69 0
= 33032 32956
refl 33031
law 33034
subst 33033 0 32912 32927 33035
= 1 33032
add0 59
law 33038
subst 33037 33031 59 33039 33035
subst 33030 33031 33025 33036 33040
= 33028 70
refl 33024
law 33043
subst 33042 14585 1 28810 33044
subst 33029 59 33025 33041 33045
mp 33026 33027 33046
* 112 31922
= 33048 1
* 17 9
* 112 752
= 33051 1
+ 68 17
* 112 18
+ 33054 112
= 33055 1
+ 71 17
+ 712 148
+ 33058 112
= 33059 1
+ 70 17
+ 69 33061
+ 148 112
+ 712 33063
+ 712 1
= 33064 33065
mulS 17 1
law 33067
subst 31623 220 33061 33068 31625
refl 33062
law 33070
subst 33066 33061 220 33069 33071
+ 33058 1
+ 712 32989
= 33073 33074
+ 13272 5
+ 33076 1
+ 13272 8
= 33077 33078
all 33079
spec 23 69 4630
spec 33080 70 33081
spec 33075 17 33082
subst 33060 33062 33020 33072 33083
= 33055 24233
refl 33053
law 33086
subst 33085 68 71 4630 33087
subst 33056 33057 33020 33084 33088
mulS 17 8
law 33090
subst 33052 33053 33020 33089 33091
= 33048 1255
refl 33019
law 33094
subst 33093 31908 9 31925 33095
subst 33049 33050 33020 33092 33096
intro 33097
gen 33098
mp 33023 33047 33099
gen 33100
gen 33101
mp 75 33018 33102
intro 33103
= 221 30334
imp 65 33105
all 33106
= 32906 48
ind 65
= 32912 1
* 0 5
= 1 33111
spec 49 1 4630
refl 48
law 33114
subst 33112 48 0 33113 33115
subst 33110 0 48 33116 32917
mp 33108 33109 33117
= 31703 1
= 32943 1
+ 64 5
= 1 23616
spec 62 1 4630
spec 61 5 33123
refl 30334
law 33125
subst 33122 30334 33121 33124 33126
= 32943 42
refl 32941
law 33129
subst 33128 59 64 4630 33130
subst 33120 33121 30334 33127 33131
subst 33119 32941 30334 33132 32948
intro 33133
gen 33134
mp 33107 33118 33135
gen 33136
mp 67 33104 33137
intro 33138
* 6 193
+ 221 193
= 33140 33141
imp 61 33142
all 33143
+ 32906 0
= 30457 33145
ind 61
= 30461 1
+ 32912 0
= 1 33149
add0 32906
law 33151
refl 33145
law 33153
subst 33150 33145 32906 33152 33154
subst 14813 32906 33145 33155 32920
subst 33148 0 33145 33156 30465
mp 33146 33147 33157
* 168 6
= 33159 1
+ 371 168
= 33161 1
+ 60 6
+ 69 5
+ 33164 168
= 33165 1
+ 60 5
s 33167
+ 33164 17
s 33169
= 33170 1
+ 32941 1
s 33172
+ 32943 5
s 33174
= 33175 1
+ 32941 193
+ 32943 6
= 33178 32141
refl 33177
law 33180
subst 33179 32941 221 32951 33181
= 1 33178
addS 32941 1
law 33184
subst 33183 33177 33173 33185 33181
subst 33176 33177 33141 33182 33186
= 33170 193
+ 33164 1
+ 32956 5
= 33189 33190
+ 1438 1
+ 33065 5
= 33192 33193
all 33194
spec 29 59 4630
spec 33195 1 33196
spec 33191 5 33197
refl 33168
law 33199
subst 33188 33167 33172 33198 33200
subst 33171 33173 33141 33187 33201
addS 60 5
law 33203
subst 33166 33168 33141 33202 33204
= 33161 32145
subst 33206 58 60 4630 30581
subst 33162 33163 33141 33205 33207
mulS 6 1
law 33209
subst 33160 30579 33141 33208 33210
intro 33211
gen 33212
mp 33144 33158 33213
gen 33214
mp 63 33139 33215
intro 33216
* 51 193
= 33218 193
imp 56 33219
all 33220
= 31348 0
ind 56
mp 33222 33223 31430
* 51 6
= 33225 1
+ 55 51
+ 237 51
= 33228 1
+ 55 0
s 33230
+ 237 0
s 33232
= 33233 1
s 55
= 238 193
refl 33235
law 33237
subst 33236 55 1 4630 33238
= 33233 193
add0 55
law 33241
refl 33231
law 33243
subst 33240 33230 55 33242 33244
subst 33234 33235 193 33239 33245
addS 55 0
law 33247
subst 33229 33231 193 33246 33248
mulS 51 1
law 33250
subst 33226 33227 193 33249 33251
intro 33252
gen 33253
mp 33221 33224 33254
mp 57 33217 33255
intro 33256
= 17104 1
+ 32906 1
+ 32912 5
= 33260 1
= 33260 13
refl 33259
law 33263
subst 33262 32906 0 32917 33264
subst 33261 2 1 32888 33265
mulS 1 0
law 33267
subst 33258 33259 1 33266 33268
gen 33269
mp 54 33257 33270
intro 33271
* 0 193
= 33273 0
imp 49 33274
all 33275
* 0 0
= 33277 0
ind 49
mul0 0
law 33280
mp 33278 33279 33281
* 0 6
= 33283 1
+ 48 0
+ 33111 0
= 33286 1
add0 48
law 33288
subst 33287 48 0 4630 33289
mulS 0 1
law 33291
subst 33284 33285 0 33290 33292
intro 33293
gen 33294
mp 33276 33282 33295
mp 50 33272 33296
intro 33297
= 113 25
imp 33299 15745
= 128 8
imp 33301 31636
all 33302
spec 40 17 4630
spec 33303 5 33304
spec 33300 1 33305
= 135 1
= 32197 1
spec 14 5 28803
subst 33308 13 8 33309 4630
subst 33307 42 8 33310 32233
mp 36 33306 33311
intro 33312
gen 33313
gen 33314
gen 33315
mp 47 33298 33316
intro 33317
+ 17 193
= 33319 31908
imp 33320 37
imp 38 33321
all 33322
= 16852 14585
imp 33324 104
ind 38
subst 32868 14585 1 28810 4630
subst 14124 16852 1 33327 32157
intro 33328
mp 33325 33326 33329
= 32193 9
inj 25 8
law 33332
+ 112 6
= 33334 1
subst 33335 31908 9 31925 4630
= 1 33334
addS 17 1
law 33338
refl 33319
law 33340
subst 33337 33319 32193 33339 33341
subst 32195 33319 9 33336 33342
mp 33331 33333 33343
mp 36 4630 33344
intro 33345
intro 33346
gen 33347
mp 33323 33330 33348
gen 33349
gen 33350
mp 41 33318 33351
intro 33352
+ 112 18
= 33354 1
+ 2847 5
= 33356 1
+ 26285 1
+ 17 112
+ 33359 1
= 33360 26974
spec 26235 17 26236
spec 33361 1 33362
= 33356 13
spec 24234 5 24235
refl 19
law 33366
subst 33364 18 26285 33365 33367
subst 33357 33358 31 33363 33368
= 1 33356
+ 2847 1
= 33371 26973
spec 19500 5 19501
spec 33372 1 33373
subst 33370 19 20 33374 33367
subst 33355 19 31 33369 33375
gen 33376
gen 33377
gen 33378
mp 35 33353 33379
intro 33380
+ 17 13
+ 135 17
= 1 33383
spec 19500 1 19501
spec 26234 5 33385
refl 26
law 33387
subst 33384 26 33382 33386 33388
= 33354 113
refl 20
law 33391
subst 33390 8 13 26515 33392
subst 33355 33382 26 33389 33393
subst 33357 20 26 33394 33374
gen 33395
gen 33396
gen 33397
mp 30 33381 33398
intro 33399
+ 18 193
+ 17 31908
= 33401 33402
imp 21 33403
all 33404
+ 8 0
+ 5 14585
= 33406 33407
ind 21
+ 18 0
= 33410 1
= 18 25
= 1 16852
refl 14585
law 33414
subst 33413 14585 1 28810 33415
subst 33412 1 14585 33416 16662
add0 8
law 33418
subst 33411 8 33407 33417 33419
mp 33408 33409 33420
+ 2847 6
= 33422 1
s 19
s 33356
= 33425 1
s 20
s 33354
= 33428 1
+ 17 9
+ 112 752
= 33431 113
refl 33430
law 33433
subst 33432 9 31908 31928 33434
= 1 33431
addS 17 8
law 33437
subst 33436 33430 33427 33438 33434
subst 33429 33430 33402 33435 33439
= 33425 193
refl 33424
law 33442
subst 33441 19 20 4630 33443
subst 33426 33427 33402 33440 33444
addS 18 1
law 33446
subst 33423 33424 33402 33445 33447
intro 33448
gen 33449
mp 33405 33421 33450
gen 33451
gen 33452
mp 24 33400 33453
intro 33454
= 31908 28750
imp 14 33456
all 33457
= 14585 2
ind 14
= 1 22956
refl 2
law 33462
subst 33461 2 1 32888 33463
subst 31184 1 2 33464 28810
mp 33459 33460 33465
s 13
= 1 28753
spec 11 1 4630
spec 10 5 33469
subst 33468 28750 33467 33470 28822
= 752 193
refl 9
law 33473
subst 33472 8 13 4630 33474
subst 31921 33467 28750 33471 33475
subst 32153 9 28750 33476 31925
intro 33477
gen 33478
mp 33458 33466 33479
gen 33480
mp 16 33455 33481
intro 33482
+ 6 193
s 31908
= 33484 33485
imp 10 33486
all 33487
+ 193 0
= 33489 28807
ind 10
+ 6 0
= 33492 1
subst 32095 1 14585 33416 32117
add0 193
law 33495
subst 33493 193 28807 33494 33496
mp 33490 33491 33497
+ 168 6
= 33499 1
s 7
s 28756
= 33502 1
s 9
s 752
= 33505 193
refl 33504
law 33507
subst 33506 9 31908 31928 33508
= 33502 193
refl 33501
law 33511
subst 33510 7 9 4630 33512
subst 33503 33504 33485 33509 33513
addS 6 1
law 33515
subst 33500 33501 33485 33514 33516
intro 33517
gen 33518
mp 33488 33498 33519
gen 33520
mp 12 33483 33521
intro 33522
+ 0 193
= 33524 193
imp 3 33525
all 33526
= 31422 0
ind 3
mp 33528 33529 16758
+ 0 6
= 33531 1
s 2
s 22956
= 33534 193
refl 33533
law 33536
subst 33535 2 1 4630 33537
addS 0 1
law 33539
subst 33532 33533 193 33538 33540
intro 33541
gen 33542
mp 33527 33530 33543
mp 4 33523 33544"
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
noncomputable def part6 := take Peanis.Theory.pa part5.rest 1
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 5
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 6
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 8
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 1
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 1
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 7
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 5
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 1
theorem result14 : part14.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part14.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 12 result1
    (link Peanis.Theory.pa target part1.rest 10 result2
    (link Peanis.Theory.pa target part2.rest 5 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 1 result6
    (link Peanis.Theory.pa target part6.rest 5 result7
    (link Peanis.Theory.pa target part7.rest 6 result8
    (link Peanis.Theory.pa target part8.rest 8 result9
    (link Peanis.Theory.pa target part9.rest 1 result10
    (link Peanis.Theory.pa target part10.rest 1 result11
    (link Peanis.Theory.pa target part11.rest 7 result12
    (link Peanis.Theory.pa target part12.rest 5 result13
    (link Peanis.Theory.pa target part13.rest 1 result14 bodyOk)))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n9) + n10) = n5) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ 0) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n14 : Nat, ((((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n4) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n4) * n13))) + n11)) → False)) → False) → False)) → False) → ((∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n14) + n15) = n4) → False)) → False) → ((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n17 : Nat, ((n12 = ((n17 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((((((∀ n17 : Nat, ((((Nat.succ (n14 + n9)) + n17) = n2) → False)) → False) → ((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, ((((((((∀ n22 : Nat, (((n14 + n22) = n2) → False)) → False) → ((n14 + n17) = n2)) → ((((∀ n22 : Nat, (((n2 + n22) = n14) → False)) → False) → (n17 = 0)) → False)) → False) → ((((((((∀ n22 : Nat, ((((Nat.succ n2) + n22) = n14) → False)) → False) → (n18 = 0)) → ((((∀ n22 : Nat, (((n14 + n22) = n2) → False)) → False) → ((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((((n14 + n22) = n2) → (((((∀ n26 : Nat, (((∀ n27 : Nat, (((((((∀ n28 : Nat, ((((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, (∀ n29 : Nat, (((∀ n30 : Nat, ((((Nat.succ n28) + n30) = n2) → False)) → False) → (((((∀ n30 : Nat, ((((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)) → False)) → False) → False)) → False) → ((((∀ n30 : Nat, ((((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))) → False)) → False) → False)) → False))))) → (((((∀ n28 : Nat, ((((Nat.succ n23) + n28) = (Nat.succ ((Nat.succ n2) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ n2) * n27))) + n23)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n26 : Nat, (((∀ n27 : Nat, (((((((∀ n28 : Nat, ((((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, (∀ n29 : Nat, (((∀ n30 : Nat, ((((Nat.succ n28) + n30) = n14) → False)) → False) → (((((∀ n30 : Nat, ((((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)) → False)) → False) → False)) → False) → ((((∀ n30 : Nat, ((((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))) → False)) → False) → False)) → False))))) → (((((∀ n28 : Nat, ((((Nat.succ n24) + n28) = (Nat.succ ((Nat.succ n14) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ n14) * n27))) + n24)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n26 : Nat, (((∀ n27 : Nat, (((((((∀ n28 : Nat, ((((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, (∀ n29 : Nat, (((∀ n30 : Nat, ((((Nat.succ n28) + n30) = n22) → False)) → False) → (((((∀ n30 : Nat, ((((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)) → False)) → False) → False)) → False) → ((((∀ n30 : Nat, ((((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))) → False)) → False) → False)) → False))))) → (((((∀ n28 : Nat, ((((Nat.succ n25) + n28) = (Nat.succ ((Nat.succ n22) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ n22) * n27))) + n25)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n24 * n25) * n18) = n23) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((((∀ n22 : Nat, ((((Nat.succ n17) + n22) = n9) → False)) → False) → (n19 = 0)) → ((((∀ n22 : Nat, (((n9 + n22) = n17) → False)) → False) → ((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((((n9 + n22) = n17) → (((((∀ n26 : Nat, (((∀ n27 : Nat, (((((((∀ n28 : Nat, ((((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, (∀ n29 : Nat, (((∀ n30 : Nat, ((((Nat.succ n28) + n30) = n17) → False)) → False) → (((((∀ n30 : Nat, ((((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)) → False)) → False) → False)) → False) → ((((∀ n30 : Nat, ((((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))) → False)) → False) → False)) → False))))) → (((((∀ n28 : Nat, ((((Nat.succ n23) + n28) = (Nat.succ ((Nat.succ n17) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ n17) * n27))) + n23)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n26 : Nat, (((∀ n27 : Nat, (((((((∀ n28 : Nat, ((((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, (∀ n29 : Nat, (((∀ n30 : Nat, ((((Nat.succ n28) + n30) = n9) → False)) → False) → (((((∀ n30 : Nat, ((((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)) → False)) → False) → False)) → False) → ((((∀ n30 : Nat, ((((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))) → False)) → False) → False)) → False))))) → (((((∀ n28 : Nat, ((((Nat.succ n24) + n28) = (Nat.succ ((Nat.succ n9) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ n9) * n27))) + n24)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n26 : Nat, (((∀ n27 : Nat, (((((((∀ n28 : Nat, ((((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, (∀ n29 : Nat, (((∀ n30 : Nat, ((((Nat.succ n28) + n30) = n22) → False)) → False) → (((((∀ n30 : Nat, ((((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)) → False)) → False) → False)) → False) → ((((∀ n30 : Nat, ((((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))) → False)) → False) → False)) → False))))) → (((((∀ n28 : Nat, ((((Nat.succ n25) + n28) = (Nat.succ ((Nat.succ n22) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ n22) * n27))) + n25)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n24 * n25) * n19) = n23) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n22 : Nat, (((∀ n23 : Nat, (((((((∀ n24 : Nat, ((((Nat.succ (Nat.succ 0)) + n24) = (Nat.succ ((Nat.succ 0) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n24 : Nat, (∀ n25 : Nat, (((∀ n26 : Nat, ((((Nat.succ n24) + n26) = n9) → False)) → False) → (((((∀ n26 : Nat, ((((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n24) * n23))) → False)) → False) → (((∀ n26 : Nat, ((n22 = ((n26 * (Nat.succ ((Nat.succ n24) * n23))) + n25)) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, ((((Nat.succ (n25 * n3)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) → False)) → False) → (((∀ n26 : Nat, ((n22 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + (n25 * n3))) → False)) → False) → False)) → False))))) → (((((∀ n24 : Nat, ((((Nat.succ n20) + n24) = (Nat.succ ((Nat.succ n9) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ n9) * n23))) + n20)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((∀ n22 : Nat, ((((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n14) * n1))) → False)) → False) → (((∀ n22 : Nat, ((n0 = ((n22 * (Nat.succ ((Nat.succ n14) * n1))) + n21)) → False)) → False) → False)) → False) → ((n16 = (((n18 * n19) * n20) * n21)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((∀ n17 : Nat, ((((Nat.succ (n14 + n9)) + n17) = n2) → False)) → False) → False) → (n16 = 0)) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ (n15 + n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n17 : Nat, ((n12 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 + n16))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ (n10 + n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 + n11))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)))) ∧ (((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))) ∧ (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n9) + n10) = n5)) → (∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ 0) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + 0)))) ∧ (((∃ n14 : Nat, (((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n4) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n4) * n13))) + n11)))) ∧ (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n14) + n15) = n4)) → (∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n17 : Nat, (n12 = ((n17 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) ∧ ((((∃ n17 : Nat, (((Nat.succ (n14 + n9)) + n17) = n2)) → (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, ((((∃ n22 : Nat, ((n14 + n22) = n2)) → ((n14 + n17) = n2)) ∧ ((∃ n22 : Nat, ((n2 + n22) = n14)) → (n17 = 0))) ∧ ((((∃ n22 : Nat, (((Nat.succ n2) + n22) = n14)) → (n18 = 0)) ∧ ((∃ n22 : Nat, ((n14 + n22) = n2)) → (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (((n14 + n22) = n2) ∧ ((∃ n26 : Nat, (∃ n27 : Nat, (((∃ n28 : Nat, (((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))))) ∧ ((∀ n28 : Nat, (∀ n29 : Nat, ((∃ n30 : Nat, (((Nat.succ n28) + n30) = n2)) → (((∃ n30 : Nat, (((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)))) → ((∃ n30 : Nat, (((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))))))))) ∧ ((∃ n28 : Nat, (((Nat.succ n23) + n28) = (Nat.succ ((Nat.succ n2) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ n2) * n27))) + n23)))))))) ∧ ((∃ n26 : Nat, (∃ n27 : Nat, (((∃ n28 : Nat, (((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))))) ∧ ((∀ n28 : Nat, (∀ n29 : Nat, ((∃ n30 : Nat, (((Nat.succ n28) + n30) = n14)) → (((∃ n30 : Nat, (((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)))) → ((∃ n30 : Nat, (((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))))))))) ∧ ((∃ n28 : Nat, (((Nat.succ n24) + n28) = (Nat.succ ((Nat.succ n14) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ n14) * n27))) + n24)))))))) ∧ ((∃ n26 : Nat, (∃ n27 : Nat, (((∃ n28 : Nat, (((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))))) ∧ ((∀ n28 : Nat, (∀ n29 : Nat, ((∃ n30 : Nat, (((Nat.succ n28) + n30) = n22)) → (((∃ n30 : Nat, (((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)))) → ((∃ n30 : Nat, (((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))))))))) ∧ ((∃ n28 : Nat, (((Nat.succ n25) + n28) = (Nat.succ ((Nat.succ n22) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ n22) * n27))) + n25)))))))) ∧ (((n24 * n25) * n18) = n23))))))))))) ∧ ((((∃ n22 : Nat, (((Nat.succ n17) + n22) = n9)) → (n19 = 0)) ∧ ((∃ n22 : Nat, ((n9 + n22) = n17)) → (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (((n9 + n22) = n17) ∧ ((∃ n26 : Nat, (∃ n27 : Nat, (((∃ n28 : Nat, (((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))))) ∧ ((∀ n28 : Nat, (∀ n29 : Nat, ((∃ n30 : Nat, (((Nat.succ n28) + n30) = n17)) → (((∃ n30 : Nat, (((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)))) → ((∃ n30 : Nat, (((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))))))))) ∧ ((∃ n28 : Nat, (((Nat.succ n23) + n28) = (Nat.succ ((Nat.succ n17) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ n17) * n27))) + n23)))))))) ∧ ((∃ n26 : Nat, (∃ n27 : Nat, (((∃ n28 : Nat, (((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))))) ∧ ((∀ n28 : Nat, (∀ n29 : Nat, ((∃ n30 : Nat, (((Nat.succ n28) + n30) = n9)) → (((∃ n30 : Nat, (((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)))) → ((∃ n30 : Nat, (((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))))))))) ∧ ((∃ n28 : Nat, (((Nat.succ n24) + n28) = (Nat.succ ((Nat.succ n9) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ n9) * n27))) + n24)))))))) ∧ ((∃ n26 : Nat, (∃ n27 : Nat, (((∃ n28 : Nat, (((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))))) ∧ ((∀ n28 : Nat, (∀ n29 : Nat, ((∃ n30 : Nat, (((Nat.succ n28) + n30) = n22)) → (((∃ n30 : Nat, (((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)))) → ((∃ n30 : Nat, (((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))))))))) ∧ ((∃ n28 : Nat, (((Nat.succ n25) + n28) = (Nat.succ ((Nat.succ n22) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ n22) * n27))) + n25)))))))) ∧ (((n24 * n25) * n19) = n23))))))))))) ∧ ((∃ n22 : Nat, (∃ n23 : Nat, (((∃ n24 : Nat, (((Nat.succ (Nat.succ 0)) + n24) = (Nat.succ ((Nat.succ 0) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (Nat.succ 0))))) ∧ ((∀ n24 : Nat, (∀ n25 : Nat, ((∃ n26 : Nat, (((Nat.succ n24) + n26) = n9)) → (((∃ n26 : Nat, (((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n24) * n23)))) ∧ (∃ n26 : Nat, (n22 = ((n26 * (Nat.succ ((Nat.succ n24) * n23))) + n25)))) → ((∃ n26 : Nat, (((Nat.succ (n25 * n3)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23)))) ∧ (∃ n26 : Nat, (n22 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + (n25 * n3))))))))) ∧ ((∃ n24 : Nat, (((Nat.succ n20) + n24) = (Nat.succ ((Nat.succ n9) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ n9) * n23))) + n20)))))))) ∧ (((∃ n22 : Nat, (((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n14) * n1)))) ∧ (∃ n22 : Nat, (n0 = ((n22 * (Nat.succ ((Nat.succ n14) * n1))) + n21)))) ∧ (n16 = (((n18 * n19) * n20) * n21))))))))))))) ∧ (((∃ n17 : Nat, (((Nat.succ (n14 + n9)) + n17) = n2)) → False) → (n16 = 0))) ∧ ((∃ n17 : Nat, (((Nat.succ (n15 + n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n17 : Nat, (n12 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 + n16))))))))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ (n10 + n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 + n11)))))))))))))))))))))) :=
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
