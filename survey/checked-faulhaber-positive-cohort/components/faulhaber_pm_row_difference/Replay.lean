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
all 390
s 81
+ 392 2
v n10
= 393 394
imp 395 8
all 396
imp 397 8
+ 172 2
v n15
= 399 400
imp 401 8
all 402
imp 403 8
v n12
+ 405 25
= 406 82
imp 404 407
+ 400 2
= 409 172
imp 410 8
all 411
imp 412 8
= 25 0
imp 413 414
imp 415 8
imp 408 416
imp 417 8
s 400
+ 419 2
= 420 172
imp 421 8
all 422
imp 423 8
= 22 0
imp 424 425
v n16
+ 427 22
v n18
= 428 429
v n23
= 50 431
imp 432 8
all 433
imp 434 8
imp 435 137
all 436
all 437
v n21
s 439
* 440 4
s 441
= 142 442
imp 443 8
all 444
imp 445 8
* 2 442
+ 447 44
= 12 448
imp 449 8
all 450
imp 451 8
imp 452 8
imp 446 453
imp 454 8
imp 455 8
imp 438 456
imp 457 8
imp 458 8
imp 97 459
imp 460 8
imp 461 8
all 462
imp 463 8
imp 464 8
all 465
imp 466 8
= 50 439
imp 468 8
all 469
imp 470 8
imp 471 137
all 472
all 473
s 98
* 475 4
s 476
= 180 477
imp 478 8
all 479
imp 480 8
* 2 477
+ 482 25
= 12 483
imp 484 8
all 485
imp 486 8
imp 487 8
imp 481 488
imp 489 8
imp 490 8
imp 474 491
imp 492 8
imp 493 8
imp 97 494
imp 495 8
imp 496 8
all 497
imp 498 8
imp 499 8
all 500
imp 501 8
* 244 299
= 503 12
imp 504 8
imp 243 505
imp 506 8
imp 507 8
imp 502 508
imp 509 8
imp 510 8
imp 467 511
imp 512 8
imp 513 8
imp 430 514
imp 515 8
imp 516 8
all 517
imp 518 8
imp 519 8
all 520
imp 521 8
imp 522 8
all 523
imp 524 8
imp 525 8
all 526
imp 527 8
imp 404 528
imp 529 8
imp 426 530
imp 531 8
= 142 80
imp 533 8
all 534
imp 535 8
= 12 0
imp 536 537
+ 80 2
= 539 44
imp 540 8
all 541
imp 542 8
+ 66 22
= 544 80
= 142 182
imp 546 8
all 547
imp 548 8
+ 187 44
= 12 550
imp 551 8
all 552
imp 553 8
imp 554 8
imp 549 555
imp 556 8
imp 557 8
imp 179 558
imp 559 8
imp 560 8
imp 97 561
imp 562 8
imp 563 8
all 564
imp 565 8
imp 566 8
all 567
imp 568 8
= 50 427
imp 570 8
all 571
imp 572 8
imp 573 137
all 574
all 575
s 82
* 577 4
s 578
= 180 579
imp 580 8
all 581
imp 582 8
* 2 579
+ 584 25
= 12 585
imp 586 8
all 587
imp 588 8
imp 589 8
imp 583 590
imp 591 8
imp 592 8
imp 576 593
imp 594 8
imp 595 8
imp 97 596
imp 597 8
imp 598 8
all 599
imp 600 8
imp 601 8
all 602
imp 603 8
* 244 215
= 605 12
imp 606 8
imp 243 607
imp 608 8
imp 609 8
imp 604 610
imp 611 8
imp 612 8
imp 569 613
imp 614 8
imp 615 8
imp 545 616
imp 617 8
imp 618 8
all 619
imp 620 8
imp 621 8
all 622
imp 623 8
imp 624 8
all 625
imp 626 8
imp 627 8
all 628
imp 629 8
imp 543 630
imp 631 8
imp 538 632
imp 633 8
= 50 405
imp 635 8
all 636
imp 637 8
* 4 429
s 639
+ 640 2
= 641 123
imp 642 8
all 643
imp 644 8
+ 128 639
= 25 646
imp 647 8
all 648
imp 649 8
imp 650 8
imp 645 651
imp 652 8
imp 117 653
imp 638 654
all 655
all 656
s 394
* 658 4
s 659
= 180 660
imp 661 8
all 662
imp 663 8
* 2 660
+ 665 25
= 12 666
imp 667 8
all 668
imp 669 8
imp 670 8
imp 664 671
imp 672 8
imp 673 8
imp 657 674
imp 675 8
imp 676 8
imp 97 677
imp 678 8
imp 679 8
all 680
imp 681 8
imp 682 8
all 683
imp 684 8
s 172
* 686 427
s 687
= 43 688
imp 689 8
all 690
imp 691 8
* 2 688
+ 693 4
= 143 694
imp 695 8
all 696
imp 697 8
imp 698 8
imp 692 699
imp 700 8
* 22 12
* 702 4
* 703 2
= 44 704
imp 705 8
imp 701 706
imp 707 8
imp 708 8
imp 685 709
imp 710 8
imp 711 8
imp 634 712
imp 713 8
imp 714 8
imp 532 715
imp 716 8
imp 717 8
imp 418 718
imp 719 8
imp 720 8
all 721
imp 722 8
imp 723 8
all 724
imp 725 8
imp 726 8
all 727
imp 728 8
imp 729 8
all 730
imp 731 8
imp 732 8
all 733
imp 734 8
imp 398 735
imp 398 8
= 2 0
imp 737 738
imp 739 8
imp 736 740
imp 741 8
imp 742 360
imp 743 8
imp 744 8
imp 65 745
imp 746 8
imp 747 8
all 748
imp 749 8
imp 750 8
all 751
imp 752 8
imp 48 753
all 754
imp 755 8
imp 41 756
imp 757 8
imp 758 8
imp 21 759
imp 760 8
imp 761 8
all 762
imp 763 8
imp 764 8
all 765
imp 766 8
imp 767 8
all 768
imp 769 8
all 770
all 771
all 772
all 773
all 774
all 775
+ 215 2
= 777 80
imp 778 8
all 779
imp 780 8
+ 44 25
= 782 299
imp 781 783
= 539 215
imp 785 8
all 786
imp 787 8
imp 788 414
imp 789 8
imp 784 790
imp 791 8
s 80
+ 793 2
= 794 215
imp 795 8
all 796
imp 797 8
imp 798 425
+ 275 22
= 800 66
= 142 579
imp 802 8
all 803
imp 804 8
+ 584 44
= 12 806
imp 807 8
all 808
imp 809 8
imp 810 8
imp 805 811
imp 812 8
imp 813 8
imp 576 814
imp 815 8
imp 816 8
imp 97 817
imp 818 8
imp 819 8
all 820
imp 821 8
imp 822 8
all 823
imp 824 8
= 50 82
imp 826 8
all 827
imp 828 8
imp 829 137
all 830
all 831
s 405
* 833 4
s 834
= 180 835
imp 836 8
all 837
imp 838 8
* 2 835
+ 840 25
= 12 841
imp 842 8
all 843
imp 844 8
imp 845 8
imp 839 846
imp 847 8
imp 848 8
imp 832 849
imp 850 8
imp 851 8
imp 97 852
imp 853 8
imp 854 8
all 855
imp 856 8
imp 857 8
all 858
imp 859 8
imp 860 508
imp 861 8
imp 862 8
imp 825 863
imp 864 8
imp 865 8
imp 801 866
imp 867 8
imp 868 8
all 869
imp 870 8
imp 871 8
all 872
imp 873 8
imp 874 8
all 875
imp 876 8
imp 877 8
all 878
imp 879 8
imp 781 880
imp 881 8
imp 799 882
imp 883 8
* 216 275
s 885
= 24 886
imp 887 8
all 888
imp 889 8
* 2 886
+ 891 22
= 394 892
imp 893 8
all 894
imp 895 8
imp 896 8
imp 890 897
imp 898 8
* 4 66
s 900
+ 901 2
= 902 123
imp 903 8
all 904
imp 905 8
+ 128 900
= 25 907
imp 908 8
all 909
imp 910 8
imp 911 8
imp 906 912
imp 913 8
imp 117 914
imp 279 915
all 916
all 917
= 180 302
imp 919 8
all 920
imp 921 8
+ 307 25
= 12 923
imp 924 8
all 925
imp 926 8
imp 927 8
imp 922 928
imp 929 8
imp 930 8
imp 918 931
imp 932 8
imp 933 8
imp 97 934
imp 935 8
imp 936 8
all 937
imp 938 8
imp 939 8
all 940
imp 941 8
+ 394 2
= 943 405
imp 944 8
all 945
imp 946 8
imp 947 801
+ 405 2
= 949 394
imp 950 8
all 951
imp 952 8
imp 953 425
imp 954 8
imp 948 955
imp 956 8
* 658 172
s 958
= 24 959
imp 960 8
all 961
imp 962 8
* 2 959
+ 964 22
= 82 965
imp 966 8
all 967
imp 968 8
imp 969 8
imp 963 970
imp 971 8
+ 833 2
= 973 394
imp 974 8
all 975
imp 976 8
imp 977 73
+ 172 22
= 979 400
v n20
= 50 981
imp 982 8
all 983
imp 984 8
imp 985 137
all 986
all 987
s 429
* 989 4
s 990
= 142 991
imp 992 8
all 993
imp 994 8
* 2 991
+ 996 44
= 12 997
imp 998 8
all 999
imp 1000 8
imp 1001 8
imp 995 1002
imp 1003 8
imp 1004 8
imp 988 1005
imp 1006 8
imp 1007 8
imp 97 1008
imp 1009 8
imp 1010 8
all 1011
imp 1012 8
imp 1013 8
all 1014
imp 1015 8
= 50 429
imp 1017 8
all 1018
imp 1019 8
imp 1020 137
all 1021
all 1022
s 427
* 1024 4
s 1025
= 180 1026
imp 1027 8
all 1028
imp 1029 8
* 2 1026
+ 1031 25
= 12 1032
imp 1033 8
all 1034
imp 1035 8
imp 1036 8
imp 1030 1037
imp 1038 8
imp 1039 8
imp 1023 1040
imp 1041 8
imp 1042 8
imp 97 1043
imp 1044 8
imp 1045 8
all 1046
imp 1047 8
imp 1048 8
all 1049
imp 1050 8
imp 1051 250
imp 1052 8
imp 1053 8
imp 1016 1054
imp 1055 8
imp 1056 8
imp 980 1057
imp 1058 8
imp 1059 8
all 1060
imp 1061 8
imp 1062 8
all 1063
imp 1064 8
imp 1065 8
all 1066
imp 1067 8
imp 1068 8
all 1069
imp 1070 8
imp 947 1071
imp 1072 8
imp 978 1073
imp 1074 8
* 4 400
s 1076
+ 1077 2
= 1078 123
imp 1079 8
all 1080
imp 1081 8
+ 128 1076
= 25 1083
imp 1084 8
all 1085
imp 1086 8
imp 1087 8
imp 1082 1088
imp 1089 8
imp 117 1090
imp 211 1091
all 1092
all 1093
imp 1094 232
imp 1095 8
imp 1096 8
imp 97 1097
imp 1098 8
imp 1099 8
all 1100
imp 1101 8
imp 1102 8
all 1103
imp 1104 8
* 12 4
* 1106 2
= 25 1107
imp 1108 8
imp 1105 1109
imp 1110 8
imp 1111 8
imp 1075 1112
imp 1113 8
imp 1114 8
imp 972 1115
imp 1116 8
imp 1117 8
imp 957 1118
imp 1119 8
imp 1120 8
all 1121
imp 1122 8
imp 1123 8
all 1124
imp 1125 8
imp 1126 8
all 1127
imp 1128 8
imp 1129 8
all 1130
imp 1131 8
= 2 703
imp 1132 1133
imp 942 1134
imp 899 1135
imp 884 1136
imp 792 1137
all 1138
all 1139
all 1140
all 1141
all 1142
all 1143
all 1144
all 1145
all 1146
all 1147
= 180 218
imp 1149 8
all 1150
imp 1151 8
+ 223 25
= 12 1153
imp 1154 8
all 1155
imp 1156 8
imp 1157 8
imp 1152 1158
imp 1159 8
= 43 299
imp 1161 8
all 1162
imp 1163 8
imp 1164 371
all 1165
imp 1166 8
imp 1160 1167
imp 1168 8
imp 1169 8
imp 21 1170
imp 1171 8
imp 1172 8
all 1173
imp 1174 8
imp 1175 8
all 1176
imp 1177 8
* 4 299
s 1179
+ 1180 2
= 1181 123
imp 1182 8
all 1183
imp 1184 8
+ 128 1179
= 25 1186
imp 1187 8
all 1188
imp 1189 8
imp 1190 8
imp 1185 1191
imp 1192 8
imp 117 1193
imp 211 1194
all 1195
all 1196
imp 1197 232
imp 1198 8
imp 1199 8
imp 97 1200
imp 1201 8
imp 1202 8
all 1203
imp 1204 8
imp 1205 8
all 1206
imp 1207 8
* 4 300
s 1209
+ 1210 2
= 1211 123
imp 1212 8
all 1213
imp 1214 8
+ 128 1209
= 25 1216
imp 1217 8
all 1218
imp 1219 8
imp 1220 8
imp 1215 1221
imp 1222 8
imp 117 1223
imp 211 1224
all 1225
all 1226
+ 25 22
s 1228
+ 1229 2
= 1230 218
imp 1231 8
all 1232
imp 1233 8
+ 223 1228
= 12 1235
imp 1236 8
all 1237
imp 1238 8
imp 1239 8
imp 1234 1240
imp 1241 8
imp 1242 8
imp 1227 1243
imp 1244 8
imp 1245 8
imp 97 1246
imp 1247 8
imp 1248 8
all 1249
imp 1250 8
imp 1251 8
all 1252
imp 1253 8
imp 1208 1254
imp 1178 1255
all 1256
all 1257
all 1258
all 1259
= 43 80
imp 1261 8
all 1262
imp 1263 8
s 544
+ 1265 2
= 1266 172
imp 1267 8
all 1268
imp 1269 8
+ 427 2
= 1271 429
imp 1272 8
all 1273
imp 1274 8
+ 400 25
= 1276 143
imp 1275 1277
+ 429 2
= 1279 427
imp 1280 8
all 1281
imp 1282 8
imp 1283 414
imp 1284 8
imp 1278 1285
imp 1286 8
+ 989 2
= 1288 427
imp 1289 8
all 1290
imp 1291 8
imp 1292 425
+ 98 22
= 1294 439
v n26
= 50 1296
imp 1297 8
all 1298
imp 1299 8
imp 1300 137
all 1301
all 1302
v n24
s 1304
* 1305 4
s 1306
= 142 1307
imp 1308 8
all 1309
imp 1310 8
* 2 1307
+ 1312 44
= 12 1313
imp 1314 8
all 1315
imp 1316 8
imp 1317 8
imp 1311 1318
imp 1319 8
imp 1320 8
imp 1303 1321
imp 1322 8
imp 1323 8
imp 97 1324
imp 1325 8
imp 1326 8
all 1327
imp 1328 8
imp 1329 8
all 1330
imp 1331 8
= 50 1304
imp 1333 8
all 1334
imp 1335 8
imp 1336 137
all 1337
all 1338
v n22
s 1340
* 1341 4
s 1342
= 180 1343
imp 1344 8
all 1345
imp 1346 8
* 2 1343
+ 1348 25
= 12 1349
imp 1350 8
all 1351
imp 1352 8
imp 1353 8
imp 1347 1354
imp 1355 8
imp 1356 8
imp 1339 1357
imp 1358 8
imp 1359 8
imp 97 1360
imp 1361 8
imp 1362 8
all 1363
imp 1364 8
imp 1365 8
all 1366
imp 1367 8
imp 1368 508
imp 1369 8
imp 1370 8
imp 1332 1371
imp 1372 8
imp 1373 8
imp 1295 1374
imp 1375 8
imp 1376 8
all 1377
imp 1378 8
imp 1379 8
all 1380
imp 1381 8
imp 1382 8
all 1383
imp 1384 8
imp 1385 8
all 1386
imp 1387 8
imp 1275 1388
imp 1389 8
imp 1293 1390
imp 1391 8
* 4 439
s 1393
+ 1394 2
= 1395 123
imp 1396 8
all 1397
imp 1398 8
+ 128 1393
= 25 1400
imp 1401 8
all 1402
imp 1403 8
imp 1404 8
imp 1399 1405
imp 1406 8
imp 117 1407
imp 638 1408
all 1409
all 1410
imp 1411 674
imp 1412 8
imp 1413 8
imp 97 1414
imp 1415 8
imp 1416 8
all 1417
imp 1418 8
imp 1419 8
all 1420
imp 1421 8
* 1024 98
s 1423
= 43 1424
imp 1425 8
all 1426
imp 1427 8
* 2 1424
+ 1429 4
= 981 1430
imp 1431 8
all 1432
imp 1433 8
imp 1434 8
imp 1428 1435
imp 1436 8
imp 1437 706
imp 1438 8
imp 1439 8
imp 1422 1440
imp 1441 8
imp 1442 8
imp 634 1443
imp 1444 8
imp 1445 8
imp 1392 1446
imp 1447 8
imp 1448 8
imp 1287 1449
imp 1450 8
imp 1451 8
all 1452
imp 1453 8
imp 1454 8
all 1455
imp 1456 8
imp 1457 8
all 1458
imp 1459 8
imp 1460 8
all 1461
imp 1462 8
imp 1463 8
all 1464
imp 1465 8
imp 1270 1466
imp 1270 8
imp 1468 738
imp 1469 8
imp 1467 1470
imp 1471 8
imp 1472 360
imp 1473 8
imp 1474 8
imp 65 1475
imp 1476 8
imp 1477 8
all 1478
imp 1479 8
imp 1480 8
all 1481
imp 1482 8
imp 1264 1483
all 1484
imp 1485 8
imp 930 1486
imp 1487 8
imp 1488 8
imp 21 1489
imp 1490 8
imp 1491 8
all 1492
imp 1493 8
imp 1494 8
all 1495
imp 1496 8
= 973 44
imp 1498 8
all 1499
imp 1500 8
imp 1501 73
= 75 405
imp 1503 8
all 1504
imp 1505 8
= 81 400
imp 1016 253
imp 1508 8
imp 1509 8
imp 1507 1510
imp 1511 8
imp 1512 8
all 1513
imp 1514 8
imp 1515 8
all 1516
imp 1517 8
imp 1518 8
all 1519
imp 1520 8
imp 1521 8
all 1522
imp 1523 8
imp 1506 1524
imp 1525 8
imp 1502 1526
imp 1527 8
imp 279 654
all 1529
all 1530
imp 1531 316
imp 1532 8
imp 1533 8
imp 97 1534
imp 1535 8
imp 1536 8
all 1537
imp 1538 8
imp 1539 8
all 1540
imp 1541 8
imp 1542 329
imp 1543 8
imp 1544 8
imp 1528 1545
imp 1546 8
imp 1547 8
all 1548
imp 1549 8
imp 1550 8
all 1551
imp 1552 8
imp 1553 360
imp 1554 8
imp 1555 8
imp 65 1556
imp 1557 8
imp 1558 8
all 1559
imp 1560 8
imp 1561 8
all 1562
imp 1563 8
imp 1264 1564
all 1565
imp 1566 8
imp 315 1567
imp 1568 8
imp 1569 8
imp 21 1570
imp 1571 8
imp 1572 8
all 1573
imp 1574 8
imp 1575 8
all 1576
imp 1577 8
* 702 2
= 4 1579
imp 1578 1580
imp 1497 1581
imp 899 1582
imp 884 1583
imp 792 1584
imp 783 1585
all 1586
all 1587
all 1588
all 1589
all 1590
all 1591
all 1592
all 1593
all 1594
all 1595
+ 22 12
= 1597 44
* 793 4
s 1599
= 180 1600
imp 1601 8
all 1602
imp 1603 8
* 2 1600
+ 1605 25
= 12 1606
imp 1607 8
all 1608
imp 1609 8
imp 1610 8
imp 1604 1611
imp 1612 8
= 43 275
imp 1614 8
all 1615
imp 1616 8
s 800
+ 1618 2
= 1619 66
imp 1620 8
all 1621
imp 1622 8
+ 82 2
= 1624 427
imp 1625 8
all 1626
imp 1627 8
+ 172 25
= 1629 400
imp 1628 1630
= 1271 82
imp 1632 8
all 1633
imp 1634 8
imp 1635 414
imp 1636 8
imp 1631 1637
imp 1638 8
+ 1024 2
= 1640 82
imp 1641 8
all 1642
imp 1643 8
imp 1644 425
+ 143 22
= 1646 98
= 142 1343
imp 1648 8
all 1649
imp 1650 8
+ 1348 44
= 12 1652
imp 1653 8
all 1654
imp 1655 8
imp 1656 8
imp 1651 1657
imp 1658 8
imp 1659 8
imp 1339 1660
imp 1661 8
imp 1662 8
imp 97 1663
imp 1664 8
imp 1665 8
all 1666
imp 1667 8
imp 1668 8
all 1669
imp 1670 8
= 50 1340
imp 1672 8
all 1673
imp 1674 8
imp 1675 137
all 1676
all 1677
s 981
* 1679 4
s 1680
= 180 1681
imp 1682 8
all 1683
imp 1684 8
* 2 1681
+ 1686 25
= 12 1687
imp 1688 8
all 1689
imp 1690 8
imp 1691 8
imp 1685 1692
imp 1693 8
imp 1694 8
imp 1678 1695
imp 1696 8
imp 1697 8
imp 97 1698
imp 1699 8
imp 1700 8
all 1701
imp 1702 8
imp 1703 8
all 1704
imp 1705 8
imp 1706 508
imp 1707 8
imp 1708 8
imp 1671 1709
imp 1710 8
imp 1711 8
imp 1647 1712
imp 1713 8
imp 1714 8
all 1715
imp 1716 8
imp 1717 8
all 1718
imp 1719 8
imp 1720 8
all 1721
imp 1722 8
imp 1723 8
all 1724
imp 1725 8
imp 1628 1726
imp 1727 8
imp 1645 1728
imp 1729 8
* 4 98
s 1731
+ 1732 2
= 1733 123
imp 1734 8
all 1735
imp 1736 8
+ 128 1731
= 25 1738
imp 1739 8
all 1740
imp 1741 8
imp 1742 8
imp 1737 1743
imp 1744 8
imp 117 1745
imp 638 1746
all 1747
all 1748
imp 1749 674
imp 1750 8
imp 1751 8
imp 97 1752
imp 1753 8
imp 1754 8
all 1755
imp 1756 8
imp 1757 8
all 1758
imp 1759 8
* 577 143
s 1761
= 43 1762
imp 1763 8
all 1764
imp 1765 8
* 2 1762
+ 1767 4
= 429 1768
imp 1769 8
all 1770
imp 1771 8
imp 1772 8
imp 1766 1773
imp 1774 8
imp 1775 706
imp 1776 8
imp 1777 8
imp 1760 1778
imp 1779 8
imp 1780 8
imp 634 1781
imp 1782 8
imp 1783 8
imp 1730 1784
imp 1785 8
imp 1786 8
imp 1639 1787
imp 1788 8
imp 1789 8
all 1790
imp 1791 8
imp 1792 8
all 1793
imp 1794 8
imp 1795 8
all 1796
imp 1797 8
imp 1798 8
all 1799
imp 1800 8
imp 1801 8
all 1802
imp 1803 8
imp 1623 1804
imp 1623 8
imp 1806 738
imp 1807 8
imp 1805 1808
imp 1809 8
imp 1810 360
imp 1811 8
imp 1812 8
imp 65 1813
imp 1814 8
imp 1815 8
all 1816
imp 1817 8
imp 1818 8
all 1819
imp 1820 8
imp 1617 1821
all 1822
imp 1823 8
imp 1613 1824
imp 1825 8
imp 1826 8
imp 21 1827
imp 1828 8
imp 1829 8
all 1830
imp 1831 8
imp 1832 8
all 1833
imp 1834 8
* 141 4
s 1836
= 24 1837
imp 1838 8
all 1839
imp 1840 8
* 2 1837
+ 1842 22
= 12 1843
imp 1844 8
all 1845
imp 1846 8
imp 1847 8
imp 1841 1848
imp 1849 8
= 43 215
imp 1851 8
all 1852
imp 1853 8
imp 1854 1821
all 1855
imp 1856 8
imp 1850 1857
imp 1858 8
imp 1859 8
imp 21 1860
imp 1861 8
imp 1862 8
all 1863
imp 1864 8
imp 1865 8
all 1866
imp 1867 8
= 4 2
imp 1868 1869
imp 1835 1870
imp 1598 1871
all 1872
all 1873
all 1874
all 1875
all 1876
all 1877
all 1878
all 1879
= 180 215
imp 1881 8
all 1882
imp 1883 8
= 539 394
imp 1885 8
all 1886
imp 1887 8
+ 299 22
= 1889 275
imp 1888 1890
= 943 80
imp 1892 8
all 1893
imp 1894 8
imp 1895 425
imp 1896 8
imp 1891 1897
imp 1898 8
* 793 66
s 1900
= 24 1901
imp 1902 8
all 1903
imp 1904 8
* 2 1901
+ 1906 22
= 405 1907
imp 1908 8
all 1909
imp 1910 8
imp 1911 8
imp 1905 1912
imp 1913 8
+ 658 2
= 1915 80
imp 1916 8
all 1917
imp 1918 8
imp 1919 73
= 544 172
= 142 1026
imp 1922 8
all 1923
imp 1924 8
+ 1031 44
= 12 1926
imp 1927 8
all 1928
imp 1929 8
imp 1930 8
imp 1925 1931
imp 1932 8
imp 1933 8
imp 1023 1934
imp 1935 8
imp 1936 8
imp 97 1937
imp 1938 8
imp 1939 8
all 1940
imp 1941 8
imp 1942 8
all 1943
imp 1944 8
imp 604 250
imp 1946 8
imp 1947 8
imp 1945 1948
imp 1949 8
imp 1950 8
imp 1921 1951
imp 1952 8
imp 1953 8
all 1954
imp 1955 8
imp 1956 8
all 1957
imp 1958 8
imp 1959 8
all 1960
imp 1961 8
imp 1962 8
all 1963
imp 1964 8
imp 1888 1965
imp 1966 8
imp 1920 1967
imp 1968 8
* 4 172
s 1970
+ 1971 2
= 1972 123
imp 1973 8
all 1974
imp 1975 8
+ 128 1970
= 25 1977
imp 1978 8
all 1979
imp 1980 8
imp 1981 8
imp 1976 1982
imp 1983 8
imp 117 1984
imp 211 1985
all 1986
all 1987
imp 1988 232
imp 1989 8
imp 1990 8
imp 97 1991
imp 1992 8
imp 1993 8
all 1994
imp 1995 8
imp 1996 8
all 1997
imp 1998 8
= 215 1107
imp 2000 8
imp 1999 2001
imp 2002 8
imp 2003 8
imp 1969 2004
imp 2005 8
imp 2006 8
imp 1914 2007
imp 2008 8
imp 2009 8
imp 1899 2010
imp 2011 8
imp 2012 8
all 2013
imp 2014 8
imp 2015 8
all 2016
imp 2017 8
imp 2018 8
all 2019
imp 2020 8
imp 2021 8
all 2022
imp 2023 8
* 4 686
s 2025
+ 2026 2
= 2027 123
imp 2028 8
all 2029
imp 2030 8
+ 128 2025
= 25 2032
imp 2033 8
all 2034
imp 2035 8
imp 2036 8
imp 2031 2037
imp 2038 8
imp 117 2039
imp 211 2040
all 2041
all 2042
imp 2043 232
imp 2044 8
imp 2045 8
imp 97 2046
imp 2047 8
imp 2048 8
all 2049
imp 2050 8
imp 2051 8
all 2052
imp 2053 8
= 44 1107
imp 2055 8
imp 2054 2056
imp 2057 8
imp 2058 8
imp 1969 2059
imp 2060 8
imp 2061 8
imp 1914 2062
imp 2063 8
imp 2064 8
imp 1899 2065
imp 2066 8
imp 2067 8
all 2068
imp 2069 8
imp 2070 8
all 2071
imp 2072 8
imp 2073 8
all 2074
imp 2075 8
imp 2076 8
all 2077
imp 2078 8
= 24 1600
imp 2080 8
all 2081
imp 2082 8
+ 1605 22
= 12 2084
imp 2085 8
all 2086
imp 2087 8
imp 2088 8
imp 2083 2089
imp 2090 8
imp 2091 1824
imp 2092 8
imp 2093 8
imp 21 2094
imp 2095 8
imp 2096 8
all 2097
imp 2098 8
imp 2099 8
all 2100
imp 2101 8
+ 12 2
= 4 2103
imp 2102 2104
imp 2079 2105
imp 2024 2106
imp 1884 2107
all 2108
all 2109
all 2110
all 2111
all 2112
all 2113
all 2114
all 2115
imp 1880 2116
imp 1596 2117
imp 1260 2118
imp 1148 2119
imp 776 2120
imp 391 2121"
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
* 5 248
s 2053
+ 2054 1
= 2055 292
imp 2056 89
all 2057
imp 2058 89
+ 297 2053
= 127 2060
imp 2061 89
all 2062
imp 2063 89
imp 2064 89
imp 2059 2065
imp 2066 89
imp 286 2067
imp 454 2068
all 2069
all 2070
imp 2071 458
imp 2072 89
imp 2073 89
imp 266 2074
imp 2075 89
imp 2076 89
all 2077
imp 2078 89
imp 2079 89
all 2080
imp 2081 89
all 2082
* 5 351
s 2084
+ 2085 1
= 2086 292
imp 2087 89
all 2088
imp 2089 89
+ 297 2084
= 127 2091
imp 2092 89
all 2093
imp 2094 89
imp 2095 89
imp 2090 2096
imp 2097 89
imp 286 2098
imp 910 2099
all 2100
all 2101
imp 2102 986
imp 2103 89
imp 2104 89
imp 266 2105
imp 2106 89
imp 2107 89
all 2108
imp 2109 89
imp 2110 89
all 2111
imp 2112 89
imp 1001 2099
all 2114
all 2115
* 112 248
s 2117
+ 2118 1
= 2119 1010
imp 2120 89
all 2121
imp 2122 89
+ 1015 2117
= 17 2124
imp 2125 89
all 2126
imp 2127 89
imp 2128 89
imp 2123 2129
imp 2130 89
imp 2131 89
imp 2116 2132
imp 2133 89
imp 2134 89
imp 266 2135
imp 2136 89
imp 2137 89
all 2138
imp 2139 89
imp 2140 89
all 2141
imp 2142 89
imp 2113 2143
all 2144
all 2145
all 2146
imp 2113 89
all 2148
imp 2149 89
all 2150
all 2151
= 470 253
imp 2153 89
all 2154
imp 2155 89
+ 258 0
= 17 2157
imp 2158 89
all 2159
imp 2160 89
imp 2161 89
imp 2156 2162
imp 2163 89
= 7 248
imp 2165 89
all 2166
imp 2167 89
+ 1486 1
= 2169 248
imp 2170 89
all 2171
imp 2172 89
imp 2173 1471
+ 248 1
= 2175 1045
imp 2176 89
all 2177
imp 2178 89
+ 312 112
= 2180 1158
v n19
= 169 2182
imp 2183 89
all 2184
imp 2185 89
imp 2186 306
all 2187
all 2188
v n17
s 2190
* 2191 5
s 2192
= 311 2193
imp 2194 89
all 2195
imp 2196 89
* 1 2193
+ 2198 248
= 17 2199
imp 2200 89
all 2201
imp 2202 89
imp 2203 89
imp 2197 2204
imp 2205 89
imp 2206 89
imp 2189 2207
imp 2208 89
imp 2209 89
imp 266 2210
imp 2211 89
imp 2212 89
all 2213
imp 2214 89
imp 2215 89
all 2216
imp 2217 89
= 350 1488
imp 2219 89
all 2220
imp 2221 89
+ 1493 127
= 17 2223
imp 2224 89
all 2225
imp 2226 89
imp 2227 89
imp 2222 2228
imp 2229 89
imp 2230 89
imp 1485 2231
imp 2232 89
imp 2233 89
imp 266 2234
imp 2235 89
imp 2236 89
all 2237
imp 2238 89
imp 2239 89
all 2240
imp 2241 89
imp 2242 1554
imp 2243 89
imp 2244 89
imp 2218 2245
imp 2246 89
imp 2247 89
imp 2181 2248
imp 2249 89
imp 2250 89
all 2251
imp 2252 89
imp 2253 89
all 2254
imp 2255 89
imp 2256 89
all 2257
imp 2258 89
imp 2259 89
all 2260
imp 2261 89
imp 2179 2262
imp 2263 89
imp 2174 2264
imp 2265 89
* 5 1158
s 2267
+ 2268 1
= 2269 292
imp 2270 89
all 2271
imp 2272 89
+ 297 2267
= 127 2274
imp 2275 89
all 2276
imp 2277 89
imp 2278 89
imp 2273 2279
imp 2280 89
imp 286 2281
imp 345 2282
all 2283
all 2284
= 388 354
imp 2286 89
all 2287
imp 2288 89
+ 359 112
= 17 2290
imp 2291 89
all 2292
imp 2293 89
imp 2294 89
imp 2289 2295
imp 2296 89
imp 2297 89
imp 2285 2298
imp 2299 89
imp 2300 89
imp 266 2301
imp 2302 89
imp 2303 89
all 2304
imp 2305 89
imp 2306 89
all 2307
imp 2308 89
= 17 59
imp 2310 89
imp 2309 2311
imp 2312 89
imp 2313 89
imp 2266 2314
imp 2315 89
imp 2316 89
all 2317
imp 2318 89
imp 2319 89
all 2320
imp 2321 89
s 18
+ 2323 1
s 387
* 2325 127
s 2326
= 2324 2327
imp 2328 89
all 2329
imp 2330 89
* 1 2327
+ 2332 18
= 248 2333
imp 2334 89
all 2335
imp 2336 89
imp 2337 89
imp 2331 2338
imp 2339 89
imp 2340 89
imp 2322 2341
imp 2342 89
imp 2343 89
imp 702 2344
imp 2345 89
imp 2346 89
all 2347
imp 2348 89
imp 2349 89
all 2350
imp 2351 89
imp 2168 2352
all 2353
imp 2354 89
imp 906 2355
imp 2356 89
imp 2357 89
imp 2164 2358
imp 2359 89
imp 2360 89
all 2361
imp 2362 89
imp 2363 89
all 2364
imp 2365 89
imp 2366 89
all 2367
imp 2368 89
all 2369
all 2370
all 2371
imp 2372 2372
s 2180
+ 2374 1
= 2375 267
imp 2376 89
all 2377
imp 2378 89
+ 1129 1
= 2380 1121
imp 2381 89
all 2382
imp 2383 89
+ 1166 127
= 2385 1158
imp 2384 2386
+ 1121 1
= 2388 1129
imp 2389 89
all 2390
imp 2391 89
imp 2392 1112
imp 2393 89
imp 2387 2394
imp 2395 89
s 1121
+ 2397 1
= 2398 1129
imp 2399 89
all 2400
imp 2401 89
= 112 0
imp 2402 2403
v n16
+ 2405 112
v n18
= 2406 2407
v n23
= 169 2409
imp 2410 89
all 2411
imp 2412 89
imp 2413 306
all 2414
all 2415
v n21
s 2417
* 2418 5
s 2419
= 311 2420
imp 2421 89
all 2422
imp 2423 89
* 1 2420
+ 2425 248
= 17 2426
imp 2427 89
all 2428
imp 2429 89
imp 2430 89
imp 2424 2431
imp 2432 89
imp 2433 89
imp 2416 2434
imp 2435 89
imp 2436 89
imp 266 2437
imp 2438 89
imp 2439 89
all 2440
imp 2441 89
imp 2442 89
all 2443
imp 2444 89
= 169 2417
imp 2446 89
all 2447
imp 2448 89
imp 2449 306
all 2450
all 2451
s 2182
* 2453 5
s 2454
= 350 2455
imp 2456 89
all 2457
imp 2458 89
* 1 2455
+ 2460 127
= 17 2461
imp 2462 89
all 2463
imp 2464 89
imp 2465 89
imp 2459 2466
imp 2467 89
imp 2468 89
imp 2452 2469
imp 2470 89
imp 2471 89
imp 266 2472
imp 2473 89
imp 2474 89
all 2475
imp 2476 89
imp 2477 89
all 2478
imp 2479 89
* 59 351
= 2481 17
imp 2482 89
imp 417 2483
imp 2484 89
imp 2485 89
imp 2480 2486
imp 2487 89
imp 2488 89
imp 2445 2489
imp 2490 89
imp 2491 89
imp 2408 2492
imp 2493 89
imp 2494 89
all 2495
imp 2496 89
imp 2497 89
all 2498
imp 2499 89
imp 2500 89
all 2501
imp 2502 89
imp 2503 89
all 2504
imp 2505 89
imp 2384 2506
imp 2507 89
imp 2404 2508
imp 2509 89
= 311 312
imp 2511 89
all 2512
imp 2513 89
= 17 0
imp 2514 2515
+ 312 1
= 2517 248
imp 2518 89
all 2519
imp 2520 89
+ 1045 112
= 2522 312
= 169 2405
imp 2524 89
all 2525
imp 2526 89
imp 2527 306
all 2528
all 2529
s 1158
* 2531 5
s 2532
= 350 2533
imp 2534 89
all 2535
imp 2536 89
* 1 2533
+ 2538 127
= 17 2539
imp 2540 89
all 2541
imp 2542 89
imp 2543 89
imp 2537 2544
imp 2545 89
imp 2546 89
imp 2530 2547
imp 2548 89
imp 2549 89
imp 266 2550
imp 2551 89
imp 2552 89
all 2553
imp 2554 89
imp 2555 89
all 2556
imp 2557 89
* 59 389
= 2559 17
imp 2560 89
imp 417 2561
imp 2562 89
imp 2563 89
imp 2558 2564
imp 2565 89
imp 2566 89
imp 1513 2567
imp 2568 89
imp 2569 89
imp 2523 2570
imp 2571 89
imp 2572 89
all 2573
imp 2574 89
imp 2575 89
all 2576
imp 2577 89
imp 2578 89
all 2579
imp 2580 89
imp 2581 89
all 2582
imp 2583 89
imp 2521 2584
imp 2585 89
imp 2516 2586
imp 2587 89
* 5 2407
s 2589
+ 2590 1
= 2591 292
imp 2592 89
all 2593
imp 2594 89
+ 297 2589
= 127 2596
imp 2597 89
all 2598
imp 2599 89
imp 2600 89
imp 2595 2601
imp 2602 89
imp 286 2603
imp 1517 2604
all 2605
all 2606
imp 2607 1537
imp 2608 89
imp 2609 89
imp 266 2610
imp 2611 89
imp 2612 89
all 2613
imp 2614 89
imp 2615 89
all 2616
imp 2617 89
* 1130 2405
s 2619
= 7 2620
imp 2621 89
all 2622
imp 2623 89
* 1 2620
+ 2625 5
= 2190 2626
imp 2627 89
all 2628
imp 2629 89
imp 2630 89
imp 2624 2631
imp 2632 89
* 586 5
* 2634 1
= 248 2635
imp 2636 89
imp 2633 2637
imp 2638 89
imp 2639 89
imp 2618 2640
imp 2641 89
imp 2642 89
imp 2588 2643
imp 2644 89
imp 2645 89
imp 2510 2646
imp 2647 89
imp 2648 89
imp 2396 2649
imp 2650 89
imp 2651 89
all 2652
imp 2653 89
imp 2654 89
all 2655
imp 2656 89
imp 2657 89
all 2658
imp 2659 89
imp 2660 89
all 2661
imp 2662 89
imp 2663 89
all 2664
imp 2665 89
imp 2379 2666
imp 2379 89
imp 2668 191
imp 2669 89
imp 2667 2670
imp 2671 89
imp 2672 2341
imp 2673 89
imp 2674 89
imp 702 2675
imp 2676 89
imp 2677 89
all 2678
imp 2679 89
imp 2680 89
all 2681
imp 2682 89
imp 2168 2683
all 2684
imp 2685 89
imp 906 2686
imp 2687 89
imp 2688 89
imp 2164 2689
imp 2690 89
imp 2691 89
all 2692
imp 2693 89
imp 2694 89
all 2695
imp 2696 89
imp 2697 89
all 2698
imp 2699 89
all 2700
all 2701
all 2702
all 2703
all 2704
all 2705
imp 2706 2706
= 1114 312
imp 2708 89
all 2709
imp 2710 89
= 1696 351
imp 2711 2712
= 2517 389
imp 2714 89
all 2715
imp 2716 89
imp 2717 1112
imp 2718 89
imp 2713 2719
imp 2720 89
+ 313 1
= 2722 389
imp 2723 89
all 2724
imp 2725 89
imp 2726 2403
= 1119 1045
= 311 2533
imp 2729 89
all 2730
imp 2731 89
+ 2538 248
= 17 2733
imp 2734 89
all 2735
imp 2736 89
imp 2737 89
imp 2732 2738
imp 2739 89
imp 2740 89
imp 2530 2741
imp 2742 89
imp 2743 89
imp 266 2744
imp 2745 89
imp 2746 89
all 2747
imp 2748 89
imp 2749 89
all 2750
imp 2751 89
imp 1194 2486
imp 2753 89
imp 2754 89
imp 2752 2755
imp 2756 89
imp 2757 89
imp 2728 2758
imp 2759 89
imp 2760 89
all 2761
imp 2762 89
imp 2763 89
all 2764
imp 2765 89
imp 2766 89
all 2767
imp 2768 89
imp 2769 89
all 2770
imp 2771 89
imp 2711 2772
imp 2773 89
imp 2727 2774
imp 2775 89
* 390 341
s 2777
= 388 2778
imp 2779 89
all 2780
imp 2781 89
* 1 2778
+ 2783 112
= 267 2784
imp 2785 89
all 2786
imp 2787 89
imp 2788 89
imp 2782 2789
imp 2790 89
* 5 1045
s 2792
+ 2793 1
= 2794 292
imp 2795 89
all 2796
imp 2797 89
+ 297 2792
= 127 2799
imp 2800 89
all 2801
imp 2802 89
imp 2803 89
imp 2798 2804
imp 2805 89
imp 286 2806
imp 345 2807
all 2808
all 2809
imp 2810 368
imp 2811 89
imp 2812 89
imp 266 2813
imp 2814 89
imp 2815 89
all 2816
imp 2817 89
imp 2818 89
all 2819
imp 2820 89
+ 267 1
= 2822 1166
imp 2823 89
all 2824
imp 2825 89
imp 2826 2728
+ 1166 1
= 2828 267
imp 2829 89
all 2830
imp 2831 89
imp 2832 2403
imp 2833 89
imp 2827 2834
imp 2835 89
* 1521 1129
s 2837
= 388 2838
imp 2839 89
all 2840
imp 2841 89
* 1 2838
+ 2843 112
= 1158 2844
imp 2845 89
all 2846
imp 2847 89
imp 2848 89
imp 2842 2849
imp 2850 89
+ 1167 1
= 2852 267
imp 2853 89
all 2854
imp 2855 89
imp 2856 1471
+ 1129 112
= 2858 1121
v n20
= 169 2860
imp 2861 89
all 2862
imp 2863 89
imp 2864 306
all 2865
all 2866
s 2407
* 2868 5
s 2869
= 311 2870
imp 2871 89
all 2872
imp 2873 89
* 1 2870
+ 2875 248
= 17 2876
imp 2877 89
all 2878
imp 2879 89
imp 2880 89
imp 2874 2881
imp 2882 89
imp 2883 89
imp 2867 2884
imp 2885 89
imp 2886 89
imp 266 2887
imp 2888 89
imp 2889 89
all 2890
imp 2891 89
imp 2892 89
all 2893
imp 2894 89
= 169 2407
imp 2896 89
all 2897
imp 2898 89
imp 2899 306
all 2900
all 2901
s 2405
* 2903 5
s 2904
= 350 2905
imp 2906 89
all 2907
imp 2908 89
* 1 2905
+ 2910 127
= 17 2911
imp 2912 89
all 2913
imp 2914 89
imp 2915 89
imp 2909 2916
imp 2917 89
imp 2918 89
imp 2902 2919
imp 2920 89
imp 2921 89
imp 266 2922
imp 2923 89
imp 2924 89
all 2925
imp 2926 89
imp 2927 89
all 2928
imp 2929 89
imp 2930 1554
imp 2931 89
imp 2932 89
imp 2895 2933
imp 2934 89
imp 2935 89
imp 2859 2936
imp 2937 89
imp 2938 89
all 2939
imp 2940 89
imp 2941 89
all 2942
imp 2943 89
imp 2944 89
all 2945
imp 2946 89
imp 2947 89
all 2948
imp 2949 89
imp 2826 2950
imp 2951 89
imp 2857 2952
imp 2953 89
* 5 1121
s 2955
+ 2956 1
= 2957 292
imp 2958 89
all 2959
imp 2960 89
+ 297 2955
= 127 2962
imp 2963 89
all 2964
imp 2965 89
imp 2966 89
imp 2961 2967
imp 2968 89
imp 286 2969
imp 383 2970
all 2971
all 2972
imp 2973 406
imp 2974 89
imp 2975 89
imp 266 2976
imp 2977 89
imp 2978 89
all 2979
imp 2980 89
imp 2981 89
all 2982
imp 2983 89
= 127 82
imp 2985 89
imp 2984 2986
imp 2987 89
imp 2988 89
imp 2954 2989
imp 2990 89
imp 2991 89
imp 2851 2992
imp 2993 89
imp 2994 89
imp 2836 2995
imp 2996 89
imp 2997 89
all 2998
imp 2999 89
imp 3000 89
all 3001
imp 3002 89
imp 3003 89
all 3004
imp 3005 89
imp 3006 89
all 3007
imp 3008 89
= 1 2634
imp 3009 3010
imp 2821 3011
imp 2791 3012
imp 2776 3013
imp 2721 3014
all 3015
all 3016
all 3017
all 3018
all 3019
all 3020
all 3021
all 3022
all 3023
all 3024
imp 3025 3025
= 350 392
imp 3027 89
all 3028
imp 3029 89
+ 397 127
= 17 3031
imp 3032 89
all 3033
imp 3034 89
imp 3035 89
imp 3030 3036
imp 3037 89
= 7 351
imp 3039 89
all 3040
imp 3041 89
imp 3042 2352
all 3043
imp 3044 89
imp 3038 3045
imp 3046 89
imp 3047 89
imp 2164 3048
imp 3049 89
imp 3050 89
all 3051
imp 3052 89
imp 3053 89
all 3054
imp 3055 89
imp 383 2099
all 3057
all 3058
imp 3059 406
imp 3060 89
imp 3061 89
imp 266 3062
imp 3063 89
imp 3064 89
all 3065
imp 3066 89
imp 3067 89
all 3068
imp 3069 89
* 5 352
s 3071
+ 3072 1
= 3073 292
imp 3074 89
all 3075
imp 3076 89
+ 297 3071
= 127 3078
imp 3079 89
all 3080
imp 3081 89
imp 3082 89
imp 3077 3083
imp 3084 89
imp 286 3085
imp 383 3086
all 3087
all 3088
s 247
+ 3090 1
= 3091 392
imp 3092 89
all 3093
imp 3094 89
+ 397 247
= 17 3096
imp 3097 89
all 3098
imp 3099 89
imp 3100 89
imp 3095 3101
imp 3102 89
imp 3103 89
imp 3089 3104
imp 3105 89
imp 3106 89
imp 266 3107
imp 3108 89
imp 3109 89
all 3110
imp 3111 89
imp 3112 89
all 3113
imp 3114 89
imp 3070 3115
imp 3056 3116
all 3117
all 3118
all 3119
all 3120
imp 3121 3121
= 7 312
imp 3123 89
all 3124
imp 3125 89
s 2522
+ 3127 1
= 3128 1129
imp 3129 89
all 3130
imp 3131 89
+ 2405 1
= 3133 2407
imp 3134 89
all 3135
imp 3136 89
+ 1121 127
= 3138 2190
imp 3137 3139
+ 2407 1
= 3141 2405
imp 3142 89
all 3143
imp 3144 89
imp 3145 1112
imp 3146 89
imp 3140 3147
imp 3148 89
+ 2868 1
= 3150 2405
imp 3151 89
all 3152
imp 3153 89
imp 3154 2403
+ 2182 112
= 3156 2417
v n26
= 169 3158
imp 3159 89
all 3160
imp 3161 89
imp 3162 306
all 3163
all 3164
v n24
s 3166
* 3167 5
s 3168
= 311 3169
imp 3170 89
all 3171
imp 3172 89
* 1 3169
+ 3174 248
= 17 3175
imp 3176 89
all 3177
imp 3178 89
imp 3179 89
imp 3173 3180
imp 3181 89
imp 3182 89
imp 3165 3183
imp 3184 89
imp 3185 89
imp 266 3186
imp 3187 89
imp 3188 89
all 3189
imp 3190 89
imp 3191 89
all 3192
imp 3193 89
= 169 3166
imp 3195 89
all 3196
imp 3197 89
imp 3198 306
all 3199
all 3200
v n22
s 3202
* 3203 5
s 3204
= 350 3205
imp 3206 89
all 3207
imp 3208 89
* 1 3205
+ 3210 127
= 17 3211
imp 3212 89
all 3213
imp 3214 89
imp 3215 89
imp 3209 3216
imp 3217 89
imp 3218 89
imp 3201 3219
imp 3220 89
imp 3221 89
imp 266 3222
imp 3223 89
imp 3224 89
all 3225
imp 3226 89
imp 3227 89
all 3228
imp 3229 89
imp 3230 2486
imp 3231 89
imp 3232 89
imp 3194 3233
imp 3234 89
imp 3235 89
imp 3157 3236
imp 3237 89
imp 3238 89
all 3239
imp 3240 89
imp 3241 89
all 3242
imp 3243 89
imp 3244 89
all 3245
imp 3246 89
imp 3247 89
all 3248
imp 3249 89
imp 3137 3250
imp 3251 89
imp 3155 3252
imp 3253 89
* 5 2417
s 3255
+ 3256 1
= 3257 292
imp 3258 89
all 3259
imp 3260 89
+ 297 3255
= 127 3262
imp 3263 89
all 3264
imp 3265 89
imp 3266 89
imp 3261 3267
imp 3268 89
imp 286 3269
imp 1517 3270
all 3271
all 3272
imp 3273 1537
imp 3274 89
imp 3275 89
imp 266 3276
imp 3277 89
imp 3278 89
all 3279
imp 3280 89
imp 3281 89
all 3282
imp 3283 89
* 2903 2182
s 3285
= 7 3286
imp 3287 89
all 3288
imp 3289 89
* 1 3286
+ 3291 5
= 2860 3292
imp 3293 89
all 3294
imp 3295 89
imp 3296 89
imp 3290 3297
imp 3298 89
imp 3299 2637
imp 3300 89
imp 3301 89
imp 3284 3302
imp 3303 89
imp 3304 89
imp 2588 3305
imp 3306 89
imp 3307 89
imp 3254 3308
imp 3309 89
imp 3310 89
imp 3149 3311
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
imp 3322 89
all 3323
imp 3324 89
imp 3325 89
all 3326
imp 3327 89
imp 3132 3328
imp 3132 89
imp 3330 191
imp 3331 89
imp 3329 3332
imp 3333 89
imp 3334 2341
imp 3335 89
imp 3336 89
imp 702 3337
imp 3338 89
imp 3339 89
all 3340
imp 3341 89
imp 3342 89
all 3343
imp 3344 89
imp 3126 3345
all 3346
imp 3347 89
imp 367 3348
imp 3349 89
imp 3350 89
imp 2164 3351
imp 3352 89
imp 3353 89
all 3354
imp 3355 89
imp 3356 89
all 3357
imp 3358 89
= 2852 248
imp 3360 89
all 3361
imp 3362 89
imp 3363 1471
= 2175 1166
imp 3365 89
all 3366
imp 3367 89
= 2180 1121
imp 2895 2245
imp 3370 89
imp 3371 89
imp 3369 3372
imp 3373 89
imp 3374 89
all 3375
imp 3376 89
imp 3377 89
all 3378
imp 3379 89
imp 3380 89
all 3381
imp 3382 89
imp 3383 89
all 3384
imp 3385 89
imp 3368 3386
imp 3387 89
imp 3364 3388
imp 3389 89
imp 345 2604
all 3391
all 3392
imp 3393 2298
imp 3394 89
imp 3395 89
imp 266 3396
imp 3397 89
imp 3398 89
all 3399
imp 3400 89
imp 3401 89
all 3402
imp 3403 89
imp 3404 2311
imp 3405 89
imp 3406 89
imp 3390 3407
imp 3408 89
imp 3409 89
all 3410
imp 3411 89
imp 3412 89
all 3413
imp 3414 89
imp 3415 2341
imp 3416 89
imp 3417 89
imp 702 3418
imp 3419 89
imp 3420 89
all 3421
imp 3422 89
imp 3423 89
all 3424
imp 3425 89
imp 3126 3426
all 3427
imp 3428 89
imp 2297 3429
imp 3430 89
imp 3431 89
imp 2164 3432
imp 3433 89
imp 3434 89
all 3435
imp 3436 89
imp 3437 89
all 3438
imp 3439 89
* 586 1
= 5 3441
imp 3440 3442
imp 3359 3443
imp 2791 3444
imp 2776 3445
imp 2721 3446
imp 2712 3447
all 3448
all 3449
all 3450
all 3451
all 3452
all 3453
all 3454
all 3455
all 3456
all 3457
imp 3458 3458
+ 112 17
= 3460 248
= 7 341
imp 3462 89
all 3463
imp 3464 89
s 1119
+ 3466 1
= 3467 1045
imp 3468 89
all 3469
imp 3470 89
+ 1158 1
= 3472 2405
imp 3473 89
all 3474
imp 3475 89
+ 1129 127
= 3477 1121
imp 3476 3478
= 3133 1158
imp 3480 89
all 3481
imp 3482 89
imp 3483 1112
imp 3484 89
imp 3479 3485
imp 3486 89
+ 2903 1
= 3488 1158
imp 3489 89
all 3490
imp 3491 89
imp 3492 2403
+ 2190 112
= 3494 2182
= 311 3205
imp 3496 89
all 3497
imp 3498 89
+ 3210 248
= 17 3500
imp 3501 89
all 3502
imp 3503 89
imp 3504 89
imp 3499 3505
imp 3506 89
imp 3507 89
imp 3201 3508
imp 3509 89
imp 3510 89
imp 266 3511
imp 3512 89
imp 3513 89
all 3514
imp 3515 89
imp 3516 89
all 3517
imp 3518 89
= 169 3202
imp 3520 89
all 3521
imp 3522 89
imp 3523 306
all 3524
all 3525
s 2860
* 3527 5
s 3528
= 350 3529
imp 3530 89
all 3531
imp 3532 89
* 1 3529
+ 3534 127
= 17 3535
imp 3536 89
all 3537
imp 3538 89
imp 3539 89
imp 3533 3540
imp 3541 89
imp 3542 89
imp 3526 3543
imp 3544 89
imp 3545 89
imp 266 3546
imp 3547 89
imp 3548 89
all 3549
imp 3550 89
imp 3551 89
all 3552
imp 3553 89
imp 3554 2486
imp 3555 89
imp 3556 89
imp 3519 3557
imp 3558 89
imp 3559 89
imp 3495 3560
imp 3561 89
imp 3562 89
all 3563
imp 3564 89
imp 3565 89
all 3566
imp 3567 89
imp 3568 89
all 3569
imp 3570 89
imp 3571 89
all 3572
imp 3573 89
imp 3476 3574
imp 3575 89
imp 3493 3576
imp 3577 89
* 5 2182
s 3579
+ 3580 1
= 3581 292
imp 3582 89
all 3583
imp 3584 89
+ 297 3579
= 127 3586
imp 3587 89
all 3588
imp 3589 89
imp 3590 89
imp 3585 3591
imp 3592 89
imp 286 3593
imp 1517 3594
all 3595
all 3596
imp 3597 1537
imp 3598 89
imp 3599 89
imp 266 3600
imp 3601 89
imp 3602 89
all 3603
imp 3604 89
imp 3605 89
all 3606
imp 3607 89
* 2531 2190
s 3609
= 7 3610
imp 3611 89
all 3612
imp 3613 89
* 1 3610
+ 3615 5
= 2407 3616
imp 3617 89
all 3618
imp 3619 89
imp 3620 89
imp 3614 3621
imp 3622 89
imp 3623 2637
imp 3624 89
imp 3625 89
imp 3608 3626
imp 3627 89
imp 3628 89
imp 2588 3629
imp 3630 89
imp 3631 89
imp 3578 3632
imp 3633 89
imp 3634 89
imp 3487 3635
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
imp 3646 89
all 3647
imp 3648 89
imp 3649 89
all 3650
imp 3651 89
imp 3471 3652
imp 3471 89
imp 3654 191
imp 3655 89
imp 3653 3656
imp 3657 89
imp 3658 2341
imp 3659 89
imp 3660 89
imp 702 3661
imp 3662 89
imp 3663 89
all 3664
imp 3665 89
imp 3666 89
all 3667
imp 3668 89
imp 3465 3669
all 3670
imp 3671 89
imp 1092 3672
imp 3673 89
imp 3674 89
imp 2164 3675
imp 3676 89
imp 3677 89
all 3678
imp 3679 89
imp 3680 89
all 3681
imp 3682 89
= 7 389
imp 3684 89
all 3685
imp 3686 89
imp 3687 3669
all 3688
imp 3689 89
imp 1400 3690
imp 3691 89
imp 3692 89
imp 2164 3693
imp 3694 89
imp 3695 89
all 3696
imp 3697 89
imp 3698 89
all 3699
imp 3700 89
imp 3701 104
imp 3683 3702
imp 3461 3703
all 3704
all 3705
all 3706
all 3707
all 3708
all 3709
all 3710
all 3711
imp 3712 3712
= 2175 351
imp 3714 89
all 3715
imp 3716 89
= 128 389
imp 3717 3718
+ 351 1
= 3720 248
imp 3721 89
all 3722
imp 3723 89
imp 3724 191
imp 3725 89
imp 3719 3726
imp 3727 89
imp 3728 89
all 3729
= 25 312
imp 3731 89
all 3732
imp 3733 89
= 8 351
imp 3734 3735
= 2517 17
imp 3737 89
all 3738
imp 3739 89
imp 3740 191
imp 3741 89
imp 3736 3742
imp 3743 89
imp 3744 89
all 3745
imp 3746 89
hyp
spec 243 248 3748
spec 3747 112 3749
= 17 135
imp 2726 191
imp 1194 1628
imp 3753 89
imp 3754 89
imp 2752 3755
imp 3756 89
imp 3757 89
imp 2728 3758
imp 3759 89
imp 3760 89
all 3761
imp 3762 89
imp 3763 89
all 3764
imp 3765 89
imp 3766 89
all 3767
imp 3768 89
imp 3769 89
all 3770
imp 3771 89
imp 2711 3772
imp 3773 89
imp 3752 3774
imp 3775 89
imp 3776 89
all 3777
+ 1053 1
= 3779 17
imp 3780 89
all 3781
imp 3782 89
imp 3783 191
= 25 341
imp 3785 89
all 3786
imp 3787 89
= 1043 1166
= 169 2190
imp 3790 89
all 3791
imp 3792 89
imp 3793 306
all 3794
all 3795
* 2397 5
s 3797
= 311 3798
imp 3799 89
all 3800
imp 3801 89
* 1 3798
+ 3803 248
= 17 3804
imp 3805 89
all 3806
imp 3807 89
imp 3808 89
imp 3802 3809
imp 3810 89
imp 3811 89
imp 3796 3812
imp 3813 89
imp 3814 89
imp 266 3815
imp 3816 89
imp 3817 89
all 3818
imp 3819 89
imp 3820 89
all 3821
imp 3822 89
imp 3823 1745
imp 3824 89
imp 3825 89
imp 3789 3826
imp 3827 89
imp 3828 89
all 3829
imp 3830 89
imp 3831 89
all 3832
imp 3833 89
imp 3834 89
all 3835
imp 3836 89
imp 3837 89
all 3838
imp 3839 89
imp 3788 3840
imp 3841 89
imp 3784 3842
imp 3843 89
imp 3844 89
all 3845
imp 3846 89
spec 2051 389 3748
spec 3847 127 3848
= 112 133
* 352 267
s 3851
= 7 3852
imp 3853 89
all 3854
imp 3855 89
* 1 3852
+ 3857 5
= 1045 3858
imp 3859 89
all 3860
imp 3861 89
imp 3862 89
imp 3856 3863
imp 3864 89
imp 3865 89
all 3866
* 168 1045
s 3868
= 7 3869
imp 3870 89
all 3871
imp 3872 89
* 1 3869
+ 3874 5
= 1166 3875
imp 3876 89
all 3877
imp 3878 89
imp 3879 89
imp 3873 3880
imp 3881 89
imp 3882 89
all 3883
imp 3884 89
= 1129 279
imp 3886 89
all 3887
imp 3888 89
imp 3889 89
imp 277 3890
imp 3891 89
imp 3892 89
all 3893
imp 3894 89
all 3895
spec 573 341 3748
spec 3896 312 3897
spec 3885 248 3898
= 127 1043
* 5 1129
s 3901
+ 3902 1
= 3903 292
imp 3904 89
all 3905
imp 3906 89
+ 297 3901
= 127 3908
imp 3909 89
all 3910
imp 3911 89
imp 3912 89
imp 3907 3913
imp 3914 89
imp 286 3915
imp 383 3916
all 3917
all 3918
imp 3919 406
imp 3920 89
imp 3921 89
imp 266 3922
imp 3923 89
imp 3924 89
all 3925
imp 3926 89
imp 3927 89
all 3928
imp 3929 89
imp 3930 89
all 3931
imp 910 2282
all 3933
all 3934
imp 3935 986
imp 3936 89
imp 3937 89
imp 266 3938
imp 3939 89
imp 3940 89
all 3941
imp 3942 89
imp 3943 89
all 3944
imp 3945 89
imp 3946 89
all 3947
imp 3948 89
spec 2151 351 3748
spec 3949 17 3950
+ 389 127
= 248 3952
imp 345 3270
all 3954
all 3955
imp 3956 2298
imp 3957 89
imp 3958 89
imp 266 3959
imp 3960 89
imp 3961 89
all 3962
imp 3963 89
imp 3964 89
all 3965
imp 3966 89
imp 3967 2311
imp 3968 89
imp 3969 89
imp 3390 3970
imp 3971 89
imp 3972 89
all 3973
imp 3974 89
imp 3975 89
all 3976
imp 3977 89
imp 3978 2341
imp 3979 89
imp 3980 89
imp 702 3981
imp 3982 89
imp 3983 89
all 3984
imp 3985 89
imp 3986 89
all 3987
imp 3988 89
imp 3126 3989
all 3990
imp 3991 89
imp 2297 3992
imp 3993 89
imp 3994 89
imp 2164 3995
imp 3996 89
imp 3997 89
all 3998
imp 3999 89
imp 4000 89
all 4001
imp 4002 89
imp 4003 89
all 4004
+ 1130 1
= 4006 248
imp 4007 89
all 4008
imp 4009 89
imp 4010 1471
= 2175 1129
imp 4012 89
all 4013
imp 4014 89
= 2180 2405
= 311 2455
imp 4017 89
all 4018
imp 4019 89
+ 2460 248
= 17 4021
imp 4022 89
all 4023
imp 4024 89
imp 4025 89
imp 4020 4026
imp 4027 89
imp 4028 89
imp 2452 4029
imp 4030 89
imp 4031 89
imp 266 4032
imp 4033 89
imp 4034 89
all 4035
imp 4036 89
imp 4037 89
all 4038
imp 4039 89
imp 4040 2245
imp 4041 89
imp 4042 89
imp 4016 4043
imp 4044 89
imp 4045 89
all 4046
imp 4047 89
imp 4048 89
all 4049
imp 4050 89
imp 4051 89
all 4052
imp 4053 89
imp 4054 89
all 4055
imp 4056 89
imp 4015 4057
imp 4058 89
imp 4011 4059
imp 4060 89
* 5 3202
s 4062
+ 4063 1
= 4064 292
imp 4065 89
all 4066
imp 4067 89
+ 297 4062
= 127 4069
imp 4070 89
all 4071
imp 4072 89
imp 4073 89
imp 4068 4074
imp 4075 89
imp 286 4076
imp 345 4077
all 4078
all 4079
imp 4080 2298
imp 4081 89
imp 4082 89
imp 266 4083
imp 4084 89
imp 4085 89
all 4086
imp 4087 89
imp 4088 89
all 4089
imp 4090 89
imp 4091 2311
imp 4092 89
imp 4093 89
imp 4061 4094
imp 4095 89
imp 4096 89
all 4097
imp 4098 89
imp 4099 89
all 4100
imp 4101 89
imp 4102 2341
imp 4103 89
imp 4104 89
imp 702 4105
imp 4106 89
imp 4107 89
all 4108
imp 4109 89
imp 4110 89
all 4111
imp 4112 89
imp 2168 4113
all 4114
imp 4115 89
imp 906 4116
imp 4117 89
imp 4118 89
imp 2164 4119
imp 4120 89
imp 4121 89
all 4122
imp 4123 89
imp 4124 89
all 4125
imp 4126 89
imp 4127 89
all 4128
imp 4129 89
+ 2531 1
= 4131 248
imp 4132 89
all 4133
imp 4134 89
imp 4135 1471
= 2175 1158
imp 4137 89
all 4138
imp 4139 89
= 2180 2190
= 311 3529
imp 4142 89
all 4143
imp 4144 89
+ 3534 248
= 17 4146
imp 4147 89
all 4148
imp 4149 89
imp 4150 89
imp 4145 4151
imp 4152 89
imp 4153 89
imp 3526 4154
imp 4155 89
imp 4156 89
imp 266 4157
imp 4158 89
imp 4159 89
all 4160
imp 4161 89
imp 4162 89
all 4163
imp 4164 89
imp 4165 2245
imp 4166 89
imp 4167 89
imp 4141 4168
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
imp 4140 4182
imp 4183 89
imp 4136 4184
imp 4185 89
imp 4186 2314
imp 4187 89
imp 4188 89
all 4189
imp 4190 89
imp 4191 89
all 4192
imp 4193 89
imp 4194 2341
imp 4195 89
imp 4196 89
imp 702 4197
imp 4198 89
imp 4199 89
all 4200
imp 4201 89
imp 4202 89
all 4203
imp 4204 89
imp 2168 4205
all 4206
imp 4207 89
imp 906 4208
imp 4209 89
imp 4210 89
imp 2164 4211
imp 4212 89
imp 4213 89
all 4214
imp 4215 89
imp 4216 89
all 4217
imp 4218 89
imp 4219 89
all 4220
imp 4221 89
all 4222
mp 2372 3748 3748
spec 2371 112 4224
spec 4223 312 4225
spec 4130 112 4226
+ 351 248
= 389 4228
= 388 315
imp 4230 89
all 4231
imp 4232 89
+ 320 112
= 17 4234
imp 4235 89
all 4236
imp 4237 89
imp 4238 89
imp 4233 4239
imp 4240 89
+ 1121 112
s 4242
+ 4243 1
= 4244 2190
imp 4245 89
all 4246
imp 4247 89
+ 2860 1
= 4249 3202
imp 4250 89
all 4251
imp 4252 89
+ 2182 127
= 4254 2417
imp 4253 4255
+ 3202 1
= 4257 2860
imp 4258 89
all 4259
imp 4260 89
imp 4261 1112
imp 4262 89
imp 4256 4263
imp 4264 89
+ 3203 1
= 4266 2860
imp 4267 89
all 4268
imp 4269 89
imp 4270 2403
+ 2409 112
v n25
= 4272 4273
v n30
= 169 4275
imp 4276 89
all 4277
imp 4278 89
imp 4279 306
all 4280
all 4281
v n28
s 4283
* 4284 5
s 4285
= 311 4286
imp 4287 89
all 4288
imp 4289 89
* 1 4286
+ 4291 248
= 17 4292
imp 4293 89
all 4294
imp 4295 89
imp 4296 89
imp 4290 4297
imp 4298 89
imp 4299 89
imp 4282 4300
imp 4301 89
imp 4302 89
imp 266 4303
imp 4304 89
imp 4305 89
all 4306
imp 4307 89
imp 4308 89
all 4309
imp 4310 89
= 169 4283
imp 4312 89
all 4313
imp 4314 89
imp 4315 306
all 4316
all 4317
s 3158
* 4319 5
s 4320
= 350 4321
imp 4322 89
all 4323
imp 4324 89
* 1 4321
+ 4326 127
= 17 4327
imp 4328 89
all 4329
imp 4330 89
imp 4331 89
imp 4325 4332
imp 4333 89
imp 4334 89
imp 4318 4335
imp 4336 89
imp 4337 89
imp 266 4338
imp 4339 89
imp 4340 89
all 4341
imp 4342 89
imp 4343 89
all 4344
imp 4345 89
imp 4346 2486
imp 4347 89
imp 4348 89
imp 4311 4349
imp 4350 89
imp 4351 89
imp 4274 4352
imp 4353 89
imp 4354 89
all 4355
imp 4356 89
imp 4357 89
all 4358
imp 4359 89
imp 4360 89
all 4361
imp 4362 89
imp 4363 89
all 4364
imp 4365 89
imp 4253 4366
imp 4367 89
imp 4271 4368
imp 4369 89
* 5 4273
s 4371
+ 4372 1
= 4373 292
imp 4374 89
all 4375
imp 4376 89
+ 297 4371
= 127 4378
imp 4379 89
all 4380
imp 4381 89
imp 4382 89
imp 4377 4383
imp 4384 89
imp 286 4385
imp 1517 4386
all 4387
all 4388
imp 4389 1537
imp 4390 89
imp 4391 89
imp 266 4392
imp 4393 89
imp 4394 89
all 4395
imp 4396 89
imp 4397 89
all 4398
imp 4399 89
* 3527 2409
s 4401
= 7 4402
imp 4403 89
all 4404
imp 4405 89
* 1 4402
+ 4407 5
= 3166 4408
imp 4409 89
all 4410
imp 4411 89
imp 4412 89
imp 4406 4413
imp 4414 89
imp 4415 2637
imp 4416 89
imp 4417 89
imp 4400 4418
imp 4419 89
imp 4420 89
imp 2588 4421
imp 4422 89
imp 4423 89
imp 4370 4424
imp 4425 89
imp 4426 89
imp 4265 4427
imp 4428 89
imp 4429 89
all 4430
imp 4431 89
imp 4432 89
all 4433
imp 4434 89
imp 4435 89
all 4436
imp 4437 89
imp 4438 89
all 4439
imp 4440 89
imp 4441 89
all 4442
imp 4443 89
imp 4248 4444
imp 4248 89
imp 4446 191
imp 4447 89
imp 4445 4448
imp 4449 89
imp 4450 2341
imp 4451 89
imp 4452 89
imp 702 4453
imp 4454 89
imp 4455 89
all 4456
imp 4457 89
imp 4458 89
all 4459
imp 4460 89
imp 3465 4461
all 4462
imp 4463 89
imp 4241 4464
imp 4465 89
imp 4466 89
imp 2164 4467
imp 4468 89
imp 4469 89
all 4470
imp 4471 89
imp 4472 89
all 4473
imp 4474 89
imp 4475 89
all 4476
s 2406
+ 4478 1
= 4479 2407
imp 4480 89
all 4481
imp 4482 89
+ 2417 1
= 4484 2409
imp 4485 89
all 4486
imp 4487 89
+ 2860 127
= 4489 3202
imp 4488 4490
+ 2409 1
= 4492 2417
imp 4493 89
all 4494
imp 4495 89
imp 4496 1112
imp 4497 89
imp 4491 4498
imp 4499 89
s 2409
+ 4501 1
= 4502 2417
imp 4503 89
all 4504
imp 4505 89
imp 4506 2403
+ 3166 112
= 4508 3158
v n31
= 169 4510
imp 4511 89
all 4512
imp 4513 89
imp 4514 306
all 4515
all 4516
v n29
s 4518
* 4519 5
s 4520
= 311 4521
imp 4522 89
all 4523
imp 4524 89
* 1 4521
+ 4526 248
= 17 4527
imp 4528 89
all 4529
imp 4530 89
imp 4531 89
imp 4525 4532
imp 4533 89
imp 4534 89
imp 4517 4535
imp 4536 89
imp 4537 89
imp 266 4538
imp 4539 89
imp 4540 89
all 4541
imp 4542 89
imp 4543 89
all 4544
imp 4545 89
= 169 4518
imp 4547 89
all 4548
imp 4549 89
imp 4550 306
all 4551
all 4552
v n27
s 4554
* 4555 5
s 4556
= 350 4557
imp 4558 89
all 4559
imp 4560 89
* 1 4557
+ 4562 127
= 17 4563
imp 4564 89
all 4565
imp 4566 89
imp 4567 89
imp 4561 4568
imp 4569 89
imp 4570 89
imp 4553 4571
imp 4572 89
imp 4573 89
imp 266 4574
imp 4575 89
imp 4576 89
all 4577
imp 4578 89
imp 4579 89
all 4580
imp 4581 89
imp 4582 2486
imp 4583 89
imp 4584 89
imp 4546 4585
imp 4586 89
imp 4587 89
imp 4509 4588
imp 4589 89
imp 4590 89
all 4591
imp 4592 89
imp 4593 89
all 4594
imp 4595 89
imp 4596 89
all 4597
imp 4598 89
imp 4599 89
all 4600
imp 4601 89
imp 4488 4602
imp 4603 89
imp 4507 4604
imp 4605 89
* 5 3158
s 4607
+ 4608 1
= 4609 292
imp 4610 89
all 4611
imp 4612 89
+ 297 4607
= 127 4614
imp 4615 89
all 4616
imp 4617 89
imp 4618 89
imp 4613 4619
imp 4620 89
imp 286 4621
imp 1517 4622
all 4623
all 4624
imp 4625 1537
imp 4626 89
imp 4627 89
imp 266 4628
imp 4629 89
imp 4630 89
all 4631
imp 4632 89
imp 4633 89
all 4634
imp 4635 89
* 2418 3166
s 4637
= 7 4638
imp 4639 89
all 4640
imp 4641 89
* 1 4638
+ 4643 5
= 4273 4644
imp 4645 89
all 4646
imp 4647 89
imp 4648 89
imp 4642 4649
imp 4650 89
imp 4651 2637
imp 4652 89
imp 4653 89
imp 4636 4654
imp 4655 89
imp 4656 89
imp 2588 4657
imp 4658 89
imp 4659 89
imp 4606 4660
imp 4661 89
imp 4662 89
imp 4500 4663
imp 4664 89
imp 4665 89
all 4666
imp 4667 89
imp 4668 89
all 4669
imp 4670 89
imp 4671 89
all 4672
imp 4673 89
imp 4674 89
all 4675
imp 4676 89
imp 4677 89
all 4678
imp 4679 89
imp 4483 4680
imp 4483 89
imp 4682 191
imp 4683 89
imp 4681 4684
imp 4685 89
imp 4686 2341
imp 4687 89
imp 4688 89
imp 702 4689
imp 4690 89
imp 4691 89
all 4692
imp 4693 89
imp 4694 89
all 4695
imp 4696 89
imp 2168 4697
all 4698
imp 4699 89
imp 906 4700
imp 4701 89
imp 4702 89
imp 2164 4703
imp 4704 89
imp 4705 89
all 4706
imp 4707 89
imp 4708 89
all 4709
imp 4710 89
imp 4711 89
all 4712
imp 4713 89
= 2375 2182
imp 4715 89
all 4716
imp 4717 89
= 2380 3166
imp 4719 89
all 4720
imp 4721 89
= 2385 2409
imp 4722 4723
+ 3166 1
= 4725 1129
imp 4726 89
all 4727
imp 4728 89
imp 4729 1112
imp 4730 89
imp 4724 4731
imp 4732 89
+ 3167 1
= 4734 1129
imp 4735 89
all 4736
imp 4737 89
imp 4738 2403
= 2406 4554
v n32
= 169 4741
imp 4742 89
all 4743
imp 4744 89
imp 4745 306
all 4746
all 4747
s 4275
* 4749 5
s 4750
= 311 4751
imp 4752 89
all 4753
imp 4754 89
* 1 4751
+ 4756 248
= 17 4757
imp 4758 89
all 4759
imp 4760 89
imp 4761 89
imp 4755 4762
imp 4763 89
imp 4764 89
imp 4748 4765
imp 4766 89
imp 4767 89
imp 266 4768
imp 4769 89
imp 4770 89
all 4771
imp 4772 89
imp 4773 89
all 4774
imp 4775 89
imp 4776 2489
imp 4777 89
imp 4778 89
imp 4740 4779
imp 4780 89
imp 4781 89
all 4782
imp 4783 89
imp 4784 89
all 4785
imp 4786 89
imp 4787 89
all 4788
imp 4789 89
imp 4790 89
all 4791
imp 4792 89
imp 4722 4793
imp 4794 89
imp 4739 4795
imp 4796 89
* 5 4554
s 4798
+ 4799 1
= 4800 292
imp 4801 89
all 4802
imp 4803 89
+ 297 4798
= 127 4805
imp 4806 89
all 4807
imp 4808 89
imp 4809 89
imp 4804 4810
imp 4811 89
imp 286 4812
imp 1517 4813
all 4814
all 4815
imp 4816 1537
imp 4817 89
imp 4818 89
imp 266 4819
imp 4820 89
imp 4821 89
all 4822
imp 4823 89
imp 4824 89
all 4825
imp 4826 89
* 1130 4273
s 4828
= 7 4829
imp 4830 89
all 4831
imp 4832 89
* 1 4829
+ 4834 5
= 3158 4835
imp 4836 89
all 4837
imp 4838 89
imp 4839 89
imp 4833 4840
imp 4841 89
imp 4842 2637
imp 4843 89
imp 4844 89
imp 4827 4845
imp 4846 89
imp 4847 89
imp 2588 4848
imp 4849 89
imp 4850 89
imp 4797 4851
imp 4852 89
imp 4853 89
imp 4733 4854
imp 4855 89
imp 4856 89
all 4857
imp 4858 89
imp 4859 89
all 4860
imp 4861 89
imp 4862 89
all 4863
imp 4864 89
imp 4865 89
all 4866
imp 4867 89
imp 4868 89
all 4869
imp 4870 89
imp 4718 4871
imp 4718 89
imp 4873 191
imp 4874 89
imp 4872 4875
imp 4876 89
imp 4877 2341
imp 4878 89
imp 4879 89
imp 702 4880
imp 4881 89
imp 4882 89
all 4883
imp 4884 89
imp 4885 89
all 4886
imp 4887 89
imp 2168 4888
all 4889
imp 4890 89
imp 906 4891
imp 4892 89
imp 4893 89
imp 2164 4894
imp 4895 89
imp 4896 89
all 4897
imp 4898 89
imp 4899 89
all 4900
imp 4901 89
imp 4902 89
all 4903
imp 4904 89
all 4905
= 2375 2860
imp 4907 89
all 4908
imp 4909 89
= 2380 4273
imp 4911 89
all 4912
imp 4913 89
= 2385 3166
imp 4914 4915
+ 4273 1
= 4917 1129
imp 4918 89
all 4919
imp 4920 89
imp 4921 1112
imp 4922 89
imp 4916 4923
imp 4924 89
s 4273
+ 4926 1
= 4927 1129
imp 4928 89
all 4929
imp 4930 89
imp 4931 2403
= 2406 4283
v n33
= 169 4934
imp 4935 89
all 4936
imp 4937 89
imp 4938 306
all 4939
all 4940
s 4510
* 4942 5
s 4943
= 311 4944
imp 4945 89
all 4946
imp 4947 89
* 1 4944
+ 4949 248
= 17 4950
imp 4951 89
all 4952
imp 4953 89
imp 4954 89
imp 4948 4955
imp 4956 89
imp 4957 89
imp 4941 4958
imp 4959 89
imp 4960 89
imp 266 4961
imp 4962 89
imp 4963 89
all 4964
imp 4965 89
imp 4966 89
all 4967
imp 4968 89
imp 4969 2489
imp 4970 89
imp 4971 89
imp 4933 4972
imp 4973 89
imp 4974 89
all 4975
imp 4976 89
imp 4977 89
all 4978
imp 4979 89
imp 4980 89
all 4981
imp 4982 89
imp 4983 89
all 4984
imp 4985 89
imp 4914 4986
imp 4987 89
imp 4932 4988
imp 4989 89
* 1130 3158
s 4991
= 7 4992
imp 4993 89
all 4994
imp 4995 89
* 1 4992
+ 4997 5
= 4554 4998
imp 4999 89
all 5000
imp 5001 89
imp 5002 89
imp 4996 5003
imp 5004 89
imp 5005 2637
imp 5006 89
imp 5007 89
imp 2618 5008
imp 5009 89
imp 5010 89
imp 2588 5011
imp 5012 89
imp 5013 89
imp 4990 5014
imp 5015 89
imp 5016 89
imp 4925 5017
imp 5018 89
imp 5019 89
all 5020
imp 5021 89
imp 5022 89
all 5023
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
imp 4910 5034
imp 4910 89
imp 5036 191
imp 5037 89
imp 5035 5038
imp 5039 89
imp 5040 2341
imp 5041 89
imp 5042 89
imp 702 5043
imp 5044 89
imp 5045 89
all 5046
imp 5047 89
imp 5048 89
all 5049
imp 5050 89
imp 2168 5051
all 5052
imp 5053 89
imp 906 5054
imp 5055 89
imp 5056 89
imp 2164 5057
imp 5058 89
imp 5059 89
all 5060
imp 5061 89
imp 5062 89
all 5063
imp 5064 89
imp 5065 89
all 5066
imp 5067 89
all 5068
all 5069
* 1130 4554
s 5071
= 7 5072
imp 5073 89
all 5074
imp 5075 89
* 1 5072
+ 5077 5
= 4283 5078
imp 5079 89
all 5080
imp 5081 89
imp 5082 89
imp 5076 5083
imp 5084 89
imp 5085 2637
imp 5086 89
imp 5087 89
imp 2618 5088
imp 5089 89
imp 5090 89
imp 2588 5091
imp 5092 89
imp 5093 89
imp 2510 5094
imp 5095 89
imp 5096 89
imp 2396 5097
imp 5098 89
imp 5099 89
all 5100
imp 5101 89
imp 5102 89
all 5103
imp 5104 89
imp 5105 89
all 5106
imp 5107 89
imp 5108 89
all 5109
imp 5110 89
imp 5111 89
all 5112
imp 5113 89
imp 2379 5114
imp 5115 2670
imp 5116 89
imp 5117 2341
imp 5118 89
imp 5119 89
imp 702 5120
imp 5121 89
imp 5122 89
all 5123
imp 5124 89
imp 5125 89
all 5126
imp 5127 89
imp 2168 5128
all 5129
imp 5130 89
imp 906 5131
imp 5132 89
imp 5133 89
imp 2164 5134
imp 5135 89
imp 5136 89
all 5137
imp 5138 89
imp 5139 89
all 5140
imp 5141 89
imp 5142 89
all 5143
imp 5144 89
all 5145
all 5146
all 5147
= 4518 2626
imp 5149 89
all 5150
imp 5151 89
imp 5152 89
imp 2624 5153
imp 5154 89
imp 5155 2637
imp 5156 89
imp 5157 89
imp 2618 5158
imp 5159 89
imp 5160 89
imp 2588 5161
imp 5162 89
imp 5163 89
imp 2510 5164
imp 5165 89
imp 5166 89
imp 2396 5167
imp 5168 89
imp 5169 89
all 5170
imp 5171 89
imp 5172 89
all 5173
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
imp 2379 5184
imp 5185 2670
imp 5186 89
imp 5187 2341
imp 5188 89
imp 5189 89
imp 702 5190
imp 5191 89
imp 5192 89
all 5193
imp 5194 89
imp 5195 89
all 5196
imp 5197 89
imp 2168 5198
all 5199
imp 5200 89
imp 906 5201
imp 5202 89
imp 5203 89
imp 2164 5204
imp 5205 89
imp 5206 89
all 5207
imp 5208 89
imp 5209 89
all 5210
imp 5211 89
imp 5212 89
all 5213
imp 5214 89
all 5215
all 5216
all 5217
all 5218
mp 2706 3748 3748
spec 2705 1166 5220
spec 5219 1045 5221
spec 5148 267 5222
spec 5070 341 5223
spec 4906 312 5224
spec 4714 127 5225
+ 312 389
= 351 5227
= 312 1
* 127 112
+ 5 17
* 5230 5231
* 248 127
+ 17 112
* 5233 5234
= 5235 1
* 5230 17
* 5230 5
+ 5237 5238
* 5233 112
* 5233 17
+ 5240 5241
= 5242 1
+ 341 1
+ 341 351
= 5244 5245
= 1 5
= 1 351
= 3779 2533
imp 5249 89
all 5250
imp 5251 89
+ 2538 341
= 17 5253
imp 5254 89
all 5255
imp 5256 89
imp 5257 89
imp 5252 5258
imp 5259 89
= 7 1121
imp 5261 89
all 5262
imp 5263 89
imp 5264 4461
all 5265
imp 5266 89
imp 5260 5267
imp 5268 89
imp 5269 89
imp 2164 5270
imp 5271 89
imp 5272 89
all 5273
imp 5274 89
imp 5275 89
all 5276
imp 5277 89
+ 341 248
= 5279 1045
+ 267 389
= 5281 1166
+ 1521 1
= 5283 3798
imp 5284 89
all 5285
imp 5286 89
+ 3803 267
= 17 5288
imp 5289 89
all 5290
imp 5291 89
imp 5292 89
imp 5287 5293
imp 5294 89
= 7 2405
imp 5296 89
all 5297
imp 5298 89
imp 5299 4697
all 5300
imp 5301 89
imp 5295 5302
imp 5303 89
imp 5304 89
imp 2164 5305
imp 5306 89
imp 5307 89
all 5308
imp 5309 89
imp 5310 89
all 5311
imp 5312 89
= 388 1055
imp 5314 89
all 5315
imp 5316 89
+ 1060 112
= 17 5318
imp 5319 89
all 5320
imp 5321 89
imp 5322 89
imp 5317 5323
imp 5324 89
= 7 267
imp 5326 89
all 5327
imp 5328 89
imp 5329 4697
all 5330
imp 5331 89
imp 5325 5332
imp 5333 89
imp 5334 89
imp 2164 5335
imp 5336 89
imp 5337 89
all 5338
imp 5339 89
imp 5340 89
all 5341
imp 5342 89
= 351 1
imp 5343 5344
imp 5313 5345
imp 5282 5346
+ 1045 351
= 5348 1129
= 7 2190
imp 5350 89
all 5351
imp 5352 89
s 3494
+ 5354 1
= 5355 2182
imp 5356 89
all 5357
imp 5358 89
= 4257 3166
imp 5360 89
all 5361
imp 5362 89
+ 2417 127
= 5364 2409
imp 5363 5365
= 4725 3202
imp 5367 89
all 5368
imp 5369 89
imp 5370 1112
imp 5371 89
imp 5366 5372
imp 5373 89
= 4734 3202
imp 5375 89
all 5376
imp 5377 89
imp 5378 2403
+ 4273 112
= 5380 4554
= 350 4286
imp 5382 89
all 5383
imp 5384 89
+ 4291 127
= 17 5386
imp 5387 89
all 5388
imp 5389 89
imp 5390 89
imp 5385 5391
imp 5392 89
imp 5393 89
imp 4282 5394
imp 5395 89
imp 5396 89
imp 266 5397
imp 5398 89
imp 5399 89
all 5400
imp 5401 89
imp 5402 89
all 5403
imp 5404 89
imp 5405 2486
imp 5406 89
imp 5407 89
imp 4776 5408
imp 5409 89
imp 5410 89
imp 5381 5411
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
imp 5422 89
all 5423
imp 5424 89
imp 5363 5425
imp 5426 89
imp 5379 5427
imp 5428 89
* 3203 4273
s 5430
= 7 5431
imp 5432 89
all 5433
imp 5434 89
* 1 5431
+ 5436 5
= 3158 5437
imp 5438 89
all 5439
imp 5440 89
imp 5441 89
imp 5435 5442
imp 5443 89
imp 5444 2637
imp 5445 89
imp 5446 89
imp 4827 5447
imp 5448 89
imp 5449 89
imp 2588 5450
imp 5451 89
imp 5452 89
imp 5429 5453
imp 5454 89
imp 5455 89
imp 5374 5456
imp 5457 89
imp 5458 89
all 5459
imp 5460 89
imp 5461 89
all 5462
imp 5463 89
imp 5464 89
all 5465
imp 5466 89
imp 5467 89
all 5468
imp 5469 89
imp 5470 89
all 5471
imp 5472 89
imp 5359 5473
imp 5359 89
imp 5475 191
imp 5476 89
imp 5474 5477
imp 5478 89
imp 5479 2341
imp 5480 89
imp 5481 89
imp 702 5482
imp 5483 89
imp 5484 89
all 5485
imp 5486 89
imp 5487 89
all 5488
imp 5489 89
imp 5353 5490
all 5491
imp 5492 89
imp 2918 5493
imp 5494 89
imp 5495 89
imp 2164 5496
imp 5497 89
imp 5498 89
all 5499
imp 5500 89
imp 5501 89
all 5502
imp 5503 89
= 388 1523
imp 5505 89
all 5506
imp 5507 89
+ 1528 112
= 17 5509
imp 5510 89
all 5511
imp 5512 89
imp 5513 89
imp 5508 5514
imp 5515 89
= 7 1045
imp 5517 89
all 5518
imp 5519 89
imp 5520 5490
all 5521
imp 5522 89
imp 5516 5523
imp 5524 89
imp 5525 89
imp 2164 5526
imp 5527 89
imp 5528 89
all 5529
imp 5530 89
imp 5531 89
all 5532
imp 5533 89
imp 5534 104
imp 5504 5535
imp 5349 5536
all 5537
+ 1166 17
= 5539 1158
= 350 2193
imp 5541 89
all 5542
imp 5543 89
+ 2198 127
= 17 5545
imp 5546 89
all 5547
imp 5548 89
imp 5549 89
imp 5544 5550
imp 5551 89
= 7 2407
imp 5553 89
all 5554
imp 5555 89
+ 2407 112
s 5557
+ 5558 1
= 5559 2860
imp 5560 89
all 5561
imp 5562 89
= 4492 4273
imp 5564 89
all 5565
imp 5566 89
+ 3202 127
= 5568 3166
imp 5567 5569
= 4917 2409
imp 5571 89
all 5572
imp 5573 89
imp 5574 1112
imp 5575 89
imp 5570 5576
imp 5577 89
= 4927 2409
imp 5579 89
all 5580
imp 5581 89
imp 5582 2403
+ 3158 112
= 5584 4283
= 350 4521
imp 5586 89
all 5587
imp 5588 89
+ 4526 127
= 17 5590
imp 5591 89
all 5592
imp 5593 89
imp 5594 89
imp 5589 5595
imp 5596 89
imp 5597 89
imp 4517 5598
imp 5599 89
imp 5600 89
imp 266 5601
imp 5602 89
imp 5603 89
all 5604
imp 5605 89
imp 5606 89
all 5607
imp 5608 89
imp 5609 2486
imp 5610 89
imp 5611 89
imp 4969 5612
imp 5613 89
imp 5614 89
imp 5585 5615
imp 5616 89
imp 5617 89
all 5618
imp 5619 89
imp 5620 89
all 5621
imp 5622 89
imp 5623 89
all 5624
imp 5625 89
imp 5626 89
all 5627
imp 5628 89
imp 5567 5629
imp 5630 89
imp 5583 5631
imp 5632 89
* 5 4283
s 5634
+ 5635 1
= 5636 292
imp 5637 89
all 5638
imp 5639 89
+ 297 5634
= 127 5641
imp 5642 89
all 5643
imp 5644 89
imp 5645 89
imp 5640 5646
imp 5647 89
imp 286 5648
imp 1517 5649
all 5650
all 5651
imp 5652 1537
imp 5653 89
imp 5654 89
imp 266 5655
imp 5656 89
imp 5657 89
all 5658
imp 5659 89
imp 5660 89
all 5661
imp 5662 89
* 4501 3158
s 5664
= 7 5665
imp 5666 89
all 5667
imp 5668 89
* 1 5665
+ 5670 5
= 4554 5671
imp 5672 89
all 5673
imp 5674 89
imp 5675 89
imp 5669 5676
imp 5677 89
imp 5678 2637
imp 5679 89
imp 5680 89
imp 5663 5681
imp 5682 89
imp 5683 89
imp 2588 5684
imp 5685 89
imp 5686 89
imp 5633 5687
imp 5688 89
imp 5689 89
imp 5578 5690
imp 5691 89
imp 5692 89
all 5693
imp 5694 89
imp 5695 89
all 5696
imp 5697 89
imp 5698 89
all 5699
imp 5700 89
imp 5701 89
all 5702
imp 5703 89
imp 5704 89
all 5705
imp 5706 89
imp 5563 5707
imp 5563 89
imp 5709 191
imp 5710 89
imp 5708 5711
imp 5712 89
imp 5713 2341
imp 5714 89
imp 5715 89
imp 702 5716
imp 5717 89
imp 5718 89
all 5719
imp 5720 89
imp 5721 89
all 5722
imp 5723 89
imp 5556 5724
all 5725
imp 5726 89
imp 5552 5727
imp 5728 89
imp 5729 89
imp 2164 5730
imp 5731 89
imp 5732 89
all 5733
imp 5734 89
imp 5735 89
all 5736
imp 5737 89
imp 3687 5724
all 5739
imp 5740 89
imp 1400 5741
imp 5742 89
imp 5743 89
imp 2164 5744
imp 5745 89
imp 5746 89
all 5747
imp 5748 89
imp 5749 89
all 5750
imp 5751 89
imp 5752 104
imp 5738 5753
imp 5540 5754
all 5755
all 5756
= 3460 1121
= 350 2870
imp 5759 89
all 5760
imp 5761 89
+ 2875 127
= 17 5763
imp 5764 89
all 5765
imp 5766 89
imp 5767 89
imp 5762 5768
imp 5769 89
= 7 2182
imp 5771 89
all 5772
imp 5773 89
= 3467 2417
imp 5775 89
all 5776
imp 5777 89
= 3472 3158
imp 5779 89
all 5780
imp 5781 89
= 3477 4273
imp 5782 5783
+ 3158 1
= 5785 1158
imp 5786 89
all 5787
imp 5788 89
imp 5789 1112
imp 5790 89
imp 5784 5791
imp 5792 89
+ 4319 1
= 5794 1158
imp 5795 89
all 5796
imp 5797 89
imp 5798 2403
= 3494 4518
v n34
= 169 5801
imp 5802 89
all 5803
imp 5804 89
imp 5805 306
all 5806
all 5807
s 4741
* 5809 5
s 5810
= 311 5811
imp 5812 89
all 5813
imp 5814 89
* 1 5811
+ 5816 248
= 17 5817
imp 5818 89
all 5819
imp 5820 89
imp 5821 89
imp 5815 5822
imp 5823 89
imp 5824 89
imp 5808 5825
imp 5826 89
imp 5827 89
imp 266 5828
imp 5829 89
imp 5830 89
all 5831
imp 5832 89
imp 5833 89
all 5834
imp 5835 89
imp 5836 3557
imp 5837 89
imp 5838 89
imp 5800 5839
imp 5840 89
imp 5841 89
all 5842
imp 5843 89
imp 5844 89
all 5845
imp 5846 89
imp 5847 89
all 5848
imp 5849 89
imp 5850 89
all 5851
imp 5852 89
imp 5782 5853
imp 5854 89
imp 5799 5855
imp 5856 89
* 5 4518
s 5858
+ 5859 1
= 5860 292
imp 5861 89
all 5862
imp 5863 89
+ 297 5858
= 127 5865
imp 5866 89
all 5867
imp 5868 89
imp 5869 89
imp 5864 5870
imp 5871 89
imp 286 5872
imp 1517 5873
all 5874
all 5875
imp 5876 1537
imp 5877 89
imp 5878 89
imp 266 5879
imp 5880 89
imp 5881 89
all 5882
imp 5883 89
imp 5884 89
all 5885
imp 5886 89
* 2531 4554
s 5888
= 7 5889
imp 5890 89
all 5891
imp 5892 89
* 1 5889
+ 5894 5
= 4283 5895
imp 5896 89
all 5897
imp 5898 89
imp 5899 89
imp 5893 5900
imp 5901 89
imp 5902 2637
imp 5903 89
imp 5904 89
imp 5887 5905
imp 5906 89
imp 5907 89
imp 2588 5908
imp 5909 89
imp 5910 89
imp 5857 5911
imp 5912 89
imp 5913 89
imp 5793 5914
imp 5915 89
imp 5916 89
all 5917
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
imp 5928 89
all 5929
imp 5930 89
imp 5778 5931
imp 5778 89
imp 5933 191
imp 5934 89
imp 5932 5935
imp 5936 89
imp 5937 2341
imp 5938 89
imp 5939 89
imp 702 5940
imp 5941 89
imp 5942 89
all 5943
imp 5944 89
imp 5945 89
all 5946
imp 5947 89
imp 5774 5948
all 5949
imp 5950 89
imp 5770 5951
imp 5952 89
imp 5953 89
imp 2164 5954
imp 5955 89
imp 5956 89
all 5957
imp 5958 89
imp 5959 89
all 5960
imp 5961 89
imp 3687 5948
all 5963
imp 5964 89
imp 1400 5965
imp 5966 89
imp 5967 89
imp 2164 5968
imp 5969 89
imp 5970 89
all 5971
imp 5972 89
imp 5973 89
all 5974
imp 5975 89
imp 5976 104
imp 5962 5977
imp 5758 5978
all 5979
all 5980
all 5981
= 3460 2405
= 7 2860
imp 5984 89
all 5985
imp 5986 89
= 3467 3202
imp 5988 89
all 5989
imp 5990 89
= 3472 4554
imp 5992 89
all 5993
imp 5994 89
= 3477 3158
imp 5995 5996
+ 4554 1
= 5998 1158
imp 5999 89
all 6000
imp 6001 89
imp 6002 1112
imp 6003 89
imp 5997 6004
imp 6005 89
+ 4555 1
= 6007 1158
imp 6008 89
all 6009
imp 6010 89
imp 6011 2403
= 3494 4275
v n35
= 169 6014
imp 6015 89
all 6016
imp 6017 89
imp 6018 306
all 6019
all 6020
s 4934
* 6022 5
s 6023
= 311 6024
imp 6025 89
all 6026
imp 6027 89
* 1 6024
+ 6029 248
= 17 6030
imp 6031 89
all 6032
imp 6033 89
imp 6034 89
imp 6028 6035
imp 6036 89
imp 6037 89
imp 6021 6038
imp 6039 89
imp 6040 89
imp 266 6041
imp 6042 89
imp 6043 89
all 6044
imp 6045 89
imp 6046 89
all 6047
imp 6048 89
imp 6049 3557
imp 6050 89
imp 6051 89
imp 6013 6052
imp 6053 89
imp 6054 89
all 6055
imp 6056 89
imp 6057 89
all 6058
imp 6059 89
imp 6060 89
all 6061
imp 6062 89
imp 6063 89
all 6064
imp 6065 89
imp 5995 6066
imp 6067 89
imp 6012 6068
imp 6069 89
* 2531 4283
s 6071
= 7 6072
imp 6073 89
all 6074
imp 6075 89
* 1 6072
+ 6077 5
= 4518 6078
imp 6079 89
all 6080
imp 6081 89
imp 6082 89
imp 6076 6083
imp 6084 89
imp 6085 2637
imp 6086 89
imp 6087 89
imp 3608 6088
imp 6089 89
imp 6090 89
imp 2588 6091
imp 6092 89
imp 6093 89
imp 6070 6094
imp 6095 89
imp 6096 89
imp 6006 6097
imp 6098 89
imp 6099 89
all 6100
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
imp 5991 6114
imp 5991 89
imp 6116 191
imp 6117 89
imp 6115 6118
imp 6119 89
imp 6120 2341
imp 6121 89
imp 6122 89
imp 702 6123
imp 6124 89
imp 6125 89
all 6126
imp 6127 89
imp 6128 89
all 6129
imp 6130 89
imp 5987 6131
all 6132
imp 6133 89
imp 2468 6134
imp 6135 89
imp 6136 89
imp 2164 6137
imp 6138 89
imp 6139 89
all 6140
imp 6141 89
imp 6142 89
all 6143
imp 6144 89
imp 3687 6131
all 6146
imp 6147 89
imp 1400 6148
imp 6149 89
imp 6150 89
imp 2164 6151
imp 6152 89
imp 6153 89
all 6154
imp 6155 89
imp 6156 89
all 6157
imp 6158 89
imp 6159 104
imp 6145 6160
imp 5983 6161
all 6162
all 6163
all 6164
all 6165
* 2531 4518
s 6167
= 7 6168
imp 6169 89
all 6170
imp 6171 89
* 1 6168
+ 6173 5
= 4275 6174
imp 6175 89
all 6176
imp 6177 89
imp 6178 89
imp 6172 6179
imp 6180 89
imp 6181 2637
imp 6182 89
imp 6183 89
imp 3608 6184
imp 6185 89
imp 6186 89
imp 2588 6187
imp 6188 89
imp 6189 89
imp 3578 6190
imp 6191 89
imp 6192 89
imp 3487 6193
imp 6194 89
imp 6195 89
all 6196
imp 6197 89
imp 6198 89
all 6199
imp 6200 89
imp 6201 89
all 6202
imp 6203 89
imp 6204 89
all 6205
imp 6206 89
imp 6207 89
all 6208
imp 6209 89
imp 3471 6210
imp 6211 3656
imp 6212 89
imp 6213 2341
imp 6214 89
imp 6215 89
imp 702 6216
imp 6217 89
imp 6218 89
all 6219
imp 6220 89
imp 6221 89
all 6222
imp 6223 89
imp 3465 6224
all 6225
imp 6226 89
imp 1092 6227
imp 6228 89
imp 6229 89
imp 2164 6230
imp 6231 89
imp 6232 89
all 6233
imp 6234 89
imp 6235 89
all 6236
imp 6237 89
imp 3687 6224
all 6239
imp 6240 89
imp 1400 6241
imp 6242 89
imp 6243 89
imp 2164 6244
imp 6245 89
imp 6246 89
all 6247
imp 6248 89
imp 6249 89
all 6250
imp 6251 89
imp 6252 104
imp 6238 6253
imp 3461 6254
all 6255
all 6256
all 6257
all 6258
all 6259
= 4510 3616
imp 6261 89
all 6262
imp 6263 89
imp 6264 89
imp 3614 6265
imp 6266 89
imp 6267 2637
imp 6268 89
imp 6269 89
imp 3608 6270
imp 6271 89
imp 6272 89
imp 2588 6273
imp 6274 89
imp 6275 89
imp 3578 6276
imp 6277 89
imp 6278 89
imp 3487 6279
imp 6280 89
imp 6281 89
all 6282
imp 6283 89
imp 6284 89
all 6285
imp 6286 89
imp 6287 89
all 6288
imp 6289 89
imp 6290 89
all 6291
imp 6292 89
imp 6293 89
all 6294
imp 6295 89
imp 3471 6296
imp 6297 3656
imp 6298 89
imp 6299 2341
imp 6300 89
imp 6301 89
imp 702 6302
imp 6303 89
imp 6304 89
all 6305
imp 6306 89
imp 6307 89
all 6308
imp 6309 89
imp 3465 6310
all 6311
imp 6312 89
imp 1092 6313
imp 6314 89
imp 6315 89
imp 2164 6316
imp 6317 89
imp 6318 89
all 6319
imp 6320 89
imp 6321 89
all 6322
imp 6323 89
imp 3687 6310
all 6325
imp 6326 89
imp 1400 6327
imp 6328 89
imp 6329 89
imp 2164 6330
imp 6331 89
imp 6332 89
all 6333
imp 6334 89
imp 6335 89
all 6336
imp 6337 89
imp 6338 104
imp 6324 6339
imp 3461 6340
all 6341
all 6342
all 6343
all 6344
all 6345
all 6346
mp 3712 3748 3748
spec 3711 1129 6348
spec 6347 1166 6349
spec 6260 1045 6350
spec 6166 267 6351
spec 5982 341 6352
spec 5757 248 6353
spec 5538 389 6354
spec 5347 1 6355
mp 5280 6356 3748
mp 5278 6357 3748
mp 4475 6358 3748
refl 389
law 6360
subst 5248 389 1 6359 6361
refl 1
law 6363
subst 5247 1 389 6362 6364
refl 5227
law 6366
subst 5246 389 1 6365 6367
+ 1 5241
+ 341 5
= 6369 6370
= 1 5240
= 1 341
imp 3476 2859
imp 3483 2403
imp 6375 89
imp 6374 6376
imp 6377 89
= 388 3610
imp 6379 89
all 6380
imp 6381 89
+ 3615 112
= 2407 6383
imp 6384 89
all 6385
imp 6386 89
imp 6387 89
imp 6382 6388
imp 6389 89
imp 3492 1471
imp 3554 1554
imp 6392 89
imp 6393 89
imp 3519 6394
imp 6395 89
imp 6396 89
imp 3495 6397
imp 6398 89
imp 6399 89
all 6400
imp 6401 89
imp 6402 89
all 6403
imp 6404 89
imp 6405 89
all 6406
imp 6407 89
imp 6408 89
all 6409
imp 6410 89
imp 3476 6411
imp 6412 89
imp 6391 6413
imp 6414 89
imp 383 3594
all 6416
all 6417
imp 6418 406
imp 6419 89
imp 6420 89
imp 266 6421
imp 6422 89
imp 6423 89
all 6424
imp 6425 89
imp 6426 89
all 6427
imp 6428 89
= 1166 82
imp 6430 89
imp 6429 6431
imp 6432 89
imp 6433 89
imp 6415 6434
imp 6435 89
imp 6436 89
imp 6390 6437
imp 6438 89
imp 6439 89
imp 6378 6440
imp 6441 89
imp 6442 89
all 6443
imp 6444 89
imp 6445 89
all 6446
imp 6447 89
imp 6448 89
all 6449
imp 6450 89
imp 6451 89
all 6452
imp 6453 89
imp 271 2970
all 6455
all 6456
imp 6457 329
imp 6458 89
imp 6459 89
imp 266 6460
imp 6461 89
imp 6462 89
all 6463
imp 6464 89
imp 6465 89
all 6466
imp 6467 89
= 350 2838
imp 6469 89
all 6470
imp 6471 89
+ 2843 127
= 1158 6473
imp 6474 89
all 6475
imp 6476 89
imp 6477 89
imp 6472 6478
imp 6479 89
imp 2856 1112
imp 2930 1200
imp 6482 89
imp 6483 89
imp 2895 6484
imp 6485 89
imp 6486 89
imp 2859 6487
imp 6488 89
imp 6489 89
all 6490
imp 6491 89
imp 6492 89
all 6493
imp 6494 89
imp 6495 89
all 6496
imp 6497 89
imp 6498 89
all 6499
imp 6500 89
imp 2826 6501
imp 6502 89
imp 6481 6503
imp 6504 89
imp 2826 5280
= 248 0
imp 2832 6507
imp 6508 89
imp 6506 6509
imp 6510 89
+ 1045 1
= 6512 1129
imp 6513 89
all 6514
imp 6515 89
imp 6516 5282
= 2380 1045
imp 6518 89
all 6519
imp 6520 89
= 389 0
imp 6521 6522
imp 6523 89
imp 6517 6524
imp 6525 89
= 4006 1045
imp 6527 89
all 6528
imp 6529 89
imp 6530 6507
+ 1158 112
= 6532 2405
imp 5552 89
imp 2189 6534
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
* 59 341
= 6546 17
imp 6547 89
imp 417 6548
imp 6549 89
imp 6550 89
imp 6545 6551
imp 6552 89
imp 6553 89
imp 4040 6554
imp 6555 89
imp 6556 89
imp 6533 6557
imp 6558 89
imp 6559 89
all 6560
imp 6561 89
imp 6562 89
all 6563
imp 6564 89
imp 6565 89
all 6566
imp 6567 89
imp 6568 89
all 6569
imp 6570 89
imp 6516 6571
imp 6572 89
imp 6531 6573
imp 6574 89
* 1486 1158
s 6576
= 311 6577
imp 6578 89
all 6579
imp 6580 89
* 1 6577
+ 6582 248
= 1121 6583
imp 6584 89
all 6585
imp 6586 89
imp 6587 89
imp 6581 6588
imp 6589 89
* 5 2405
s 6591
+ 6592 1
= 6593 292
imp 6594 89
all 6595
imp 6596 89
+ 297 6591
= 127 6598
imp 6599 89
all 6600
imp 6601 89
imp 6602 89
imp 6597 6603
imp 6604 89
imp 286 6605
imp 1049 6606
all 6607
all 6608
+ 390 1
= 6610 1055
imp 6611 89
all 6612
imp 6613 89
+ 1060 389
= 17 6615
imp 6616 89
all 6617
imp 6618 89
imp 6619 89
imp 6614 6620
imp 6621 89
imp 6622 89
imp 6609 6623
imp 6624 89
imp 6625 89
imp 266 6626
imp 6627 89
imp 6628 89
all 6629
imp 6630 89
imp 6631 89
all 6632
imp 6633 89
= 2388 2190
imp 6635 89
all 6636
imp 6637 89
imp 6638 6533
+ 2190 1
= 6640 1121
imp 6641 89
all 6642
imp 6643 89
imp 6644 2403
imp 6645 89
imp 6639 6646
imp 6647 89
* 2397 2407
s 6649
= 388 6650
imp 6651 89
all 6652
imp 6653 89
* 1 6650
+ 6655 112
= 2182 6656
imp 6657 89
all 6658
imp 6659 89
imp 6660 89
imp 6654 6661
imp 6662 89
+ 2191 1
= 6664 1121
imp 6665 89
all 6666
imp 6667 89
imp 6668 1471
= 5557 2860
= 169 4273
imp 6671 89
all 6672
imp 6673 89
imp 6674 306
all 6675
all 6676
* 4501 5
s 6678
= 311 6679
imp 6680 89
all 6681
imp 6682 89
* 1 6679
+ 6684 248
= 17 6685
imp 6686 89
all 6687
imp 6688 89
imp 6689 89
imp 6683 6690
imp 6691 89
imp 6692 89
imp 6677 6693
imp 6694 89
imp 6695 89
imp 266 6696
imp 6697 89
imp 6698 89
all 6699
imp 6700 89
imp 6701 89
all 6702
imp 6703 89
= 350 2420
imp 6705 89
all 6706
imp 6707 89
+ 2425 127
= 17 6709
imp 6710 89
all 6711
imp 6712 89
imp 6713 89
imp 6708 6714
imp 6715 89
imp 6716 89
imp 2416 6717
imp 6718 89
imp 6719 89
imp 266 6720
imp 6721 89
imp 6722 89
all 6723
imp 6724 89
imp 6725 89
all 6726
imp 6727 89
imp 6728 1554
imp 6729 89
imp 6730 89
imp 6704 6731
imp 6732 89
imp 6733 89
imp 6670 6734
imp 6735 89
imp 6736 89
all 6737
imp 6738 89
imp 6739 89
all 6740
imp 6741 89
imp 6742 89
all 6743
imp 6744 89
imp 6745 89
all 6746
imp 6747 89
imp 6638 6748
imp 6749 89
imp 6669 6750
imp 6751 89
* 5 2860
s 6753
+ 6754 1
= 6755 292
imp 6756 89
all 6757
imp 6758 89
+ 297 6753
= 127 6760
imp 6761 89
all 6762
imp 6763 89
imp 6764 89
imp 6759 6765
imp 6766 89
imp 286 6767
imp 383 6768
all 6769
all 6770
imp 6771 406
imp 6772 89
imp 6773 89
imp 266 6774
imp 6775 89
imp 6776 89
all 6777
imp 6778 89
imp 6779 89
all 6780
imp 6781 89
imp 6782 2986
imp 6783 89
imp 6784 89
imp 6752 6785
imp 6786 89
imp 6787 89
imp 6663 6788
imp 6789 89
imp 6790 89
imp 6648 6791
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
imp 6802 89
all 6803
imp 6804 89
imp 6805 6372
imp 6634 6806
imp 6590 6807
imp 6575 6808
imp 6526 6809
= 2828 1158
imp 6811 89
all 6812
imp 6813 89
imp 6814 5349
= 3472 1166
imp 6816 89
all 6817
imp 6818 89
= 351 0
imp 6819 6820
imp 6821 89
imp 6815 6822
imp 6823 89
= 4131 1166
imp 6825 89
all 6826
imp 6827 89
imp 6828 6522
= 4242 2190
imp 5770 89
imp 2867 6831
imp 6832 89
imp 6833 89
imp 266 6834
imp 6835 89
imp 6836 89
all 6837
imp 6838 89
imp 6839 89
all 6840
imp 6841 89
* 59 267
= 6843 17
imp 6844 89
imp 417 6845
imp 6846 89
imp 6847 89
imp 6842 6848
imp 6849 89
imp 6850 89
imp 4165 6851
imp 6852 89
imp 6853 89
imp 6830 6854
imp 6855 89
imp 6856 89
all 6857
imp 6858 89
imp 6859 89
all 6860
imp 6861 89
imp 6862 89
all 6863
imp 6864 89
imp 6865 89
all 6866
imp 6867 89
imp 6814 6868
imp 6869 89
imp 6829 6870
imp 6871 89
* 1167 1121
s 6873
= 6610 6874
imp 6875 89
all 6876
imp 6877 89
* 1 6874
+ 6879 389
= 2405 6880
imp 6881 89
all 6882
imp 6883 89
imp 6884 89
imp 6878 6885
imp 6886 89
* 5 2190
s 6888
+ 6889 1
= 6890 292
imp 6891 89
all 6892
imp 6893 89
+ 297 6888
= 127 6895
imp 6896 89
all 6897
imp 6898 89
imp 6899 89
imp 6894 6900
imp 6901 89
imp 286 6902
imp 1517 6903
all 6904
all 6905
imp 6906 1537
imp 6907 89
imp 6908 89
imp 266 6909
imp 6910 89
imp 6911 89
all 6912
imp 6913 89
imp 6914 89
all 6915
imp 6916 89
imp 3137 6830
imp 3145 2403
imp 6919 89
imp 6918 6920
imp 6921 89
= 388 3286
imp 6923 89
all 6924
imp 6925 89
+ 3291 112
= 2860 6927
imp 6928 89
all 6929
imp 6930 89
imp 6931 89
imp 6926 6932
imp 6933 89
imp 3154 1471
imp 3230 1554
imp 6936 89
imp 6937 89
imp 3194 6938
imp 6939 89
imp 6940 89
imp 3157 6941
imp 6942 89
imp 6943 89
all 6944
imp 6945 89
imp 6946 89
all 6947
imp 6948 89
imp 6949 89
all 6950
imp 6951 89
imp 6952 89
all 6953
imp 6954 89
imp 3137 6955
imp 6956 89
imp 6935 6957
imp 6958 89
imp 383 3270
all 6960
all 6961
imp 6962 406
imp 6963 89
imp 6964 89
imp 266 6965
imp 6966 89
imp 6967 89
all 6968
imp 6969 89
imp 6970 89
all 6971
imp 6972 89
imp 6973 2986
imp 6974 89
imp 6975 89
imp 6959 6976
imp 6977 89
imp 6978 89
imp 6934 6979
imp 6980 89
imp 6981 89
imp 6922 6982
imp 6983 89
imp 6984 89
all 6985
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
* 389 248
* 6997 5
= 1 6998
imp 6996 6999
imp 6917 7000
imp 6887 7001
imp 6872 7002
imp 6824 7003
all 7004
+ 1166 312
= 7006 1158
imp 2384 7007
= 312 0
imp 2392 7009
imp 7010 89
imp 7008 7011
imp 7012 89
imp 2402 6820
* 59 1045
= 7015 17
imp 7016 89
imp 417 7017
imp 7018 89
imp 7019 89
imp 2480 7020
imp 7021 89
imp 7022 89
imp 2445 7023
imp 7024 89
imp 7025 89
imp 2408 7026
imp 7027 89
imp 7028 89
all 7029
imp 7030 89
imp 7031 89
all 7032
imp 7033 89
imp 7034 89
all 7035
imp 7036 89
imp 7037 89
all 7038
imp 7039 89
imp 2384 7040
imp 7041 89
imp 7014 7042
imp 7043 89
= 388 2620
imp 7045 89
all 7046
imp 7047 89
+ 2625 112
= 2190 7049
imp 7050 89
all 7051
imp 7052 89
imp 7053 89
imp 7048 7054
imp 7055 89
imp 1482 2604
all 7057
all 7058
imp 7059 2231
imp 7060 89
imp 7061 89
imp 266 7062
imp 7063 89
imp 7064 89
all 7065
imp 7066 89
imp 7067 89
all 7068
imp 7069 89
= 6640 2182
imp 7071 89
all 7072
imp 7073 89
imp 7074 2408
+ 2182 1
= 7076 2190
imp 7077 89
all 7078
imp 7079 89
imp 7080 2403
imp 7081 89
imp 7075 7082
imp 7083 89
* 2191 2860
s 7085
= 388 7086
imp 7087 89
all 7088
imp 7089 89
* 1 7086
+ 7091 112
= 2417 7092
imp 7093 89
all 7094
imp 7095 89
imp 7096 89
imp 7090 7097
imp 7098 89
+ 2453 1
= 7100 2190
imp 7101 89
all 7102
imp 7103 89
imp 7104 1471
+ 2860 112
= 7106 3202
= 169 4554
imp 7108 89
all 7109
imp 7110 89
imp 7111 306
all 7112
all 7113
* 4926 5
s 7115
= 311 7116
imp 7117 89
all 7118
imp 7119 89
* 1 7116
+ 7121 248
= 17 7122
imp 7123 89
all 7124
imp 7125 89
imp 7126 89
imp 7120 7127
imp 7128 89
imp 7129 89
imp 7114 7130
imp 7131 89
imp 7132 89
imp 266 7133
imp 7134 89
imp 7135 89
all 7136
imp 7137 89
imp 7138 89
all 7139
imp 7140 89
= 350 6679
imp 7142 89
all 7143
imp 7144 89
+ 6684 127
= 17 7146
imp 7147 89
all 7148
imp 7149 89
imp 7150 89
imp 7145 7151
imp 7152 89
imp 7153 89
imp 6677 7154
imp 7155 89
imp 7156 89
imp 266 7157
imp 7158 89
imp 7159 89
all 7160
imp 7161 89
imp 7162 89
all 7163
imp 7164 89
imp 7165 1554
imp 7166 89
imp 7167 89
imp 7141 7168
imp 7169 89
imp 7170 89
imp 7107 7171
imp 7172 89
imp 7173 89
all 7174
imp 7175 89
imp 7176 89
all 7177
imp 7178 89
imp 7179 89
all 7180
imp 7181 89
imp 7182 89
all 7183
imp 7184 89
imp 7074 7185
imp 7186 89
imp 7105 7187
imp 7188 89
imp 383 4077
all 7190
all 7191
imp 7192 406
imp 7193 89
imp 7194 89
imp 266 7195
imp 7196 89
imp 7197 89
all 7198
imp 7199 89
imp 7200 89
all 7201
imp 7202 89
imp 7203 2986
imp 7204 89
imp 7205 89
imp 7189 7206
imp 7207 89
imp 7208 89
imp 7099 7209
imp 7210 89
imp 7211 89
imp 7084 7212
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
imp 7223 89
all 7224
imp 7225 89
* 351 17
* 7227 5
= 1 7228
imp 7226 7229
imp 7070 7230
imp 7056 7231
imp 7044 7232
imp 7013 7233
all 7234
all 7235
+ 1129 341
= 7237 1121
imp 3476 7238
= 341 0
imp 3483 7240
imp 7241 89
imp 7239 7242
imp 7243 89
imp 1162 3594
all 7245
all 7246
imp 7247 1183
imp 7248 89
imp 7249 89
imp 266 7250
imp 7251 89
imp 7252 89
all 7253
imp 7254 89
imp 7255 89
all 7256
imp 7257 89
= 3141 2860
imp 7259 89
all 7260
imp 7261 89
imp 7262 3495
= 4249 2407
imp 7264 89
all 7265
imp 7266 89
imp 7267 2403
imp 7268 89
imp 7263 7269
imp 7270 89
* 2868 2417
s 7272
= 388 7273
imp 7274 89
all 7275
imp 7276 89
* 1 7273
+ 7278 112
= 3202 7279
imp 7280 89
all 7281
imp 7282 89
imp 7283 89
imp 7277 7284
imp 7285 89
+ 3527 1
= 7287 2407
imp 7288 89
all 7289
imp 7290 89
imp 7291 1471
+ 2417 112
= 7293 2409
= 311 4321
imp 7295 89
all 7296
imp 7297 89
+ 4326 248
= 17 7299
imp 7300 89
all 7301
imp 7302 89
imp 7303 89
imp 7298 7304
imp 7305 89
imp 7306 89
imp 4318 7307
imp 7308 89
imp 7309 89
imp 266 7310
imp 7311 89
imp 7312 89
all 7313
imp 7314 89
imp 7315 89
all 7316
imp 7317 89
= 350 3169
imp 7319 89
all 7320
imp 7321 89
+ 3174 127
= 17 7323
imp 7324 89
all 7325
imp 7326 89
imp 7327 89
imp 7322 7328
imp 7329 89
imp 7330 89
imp 3165 7331
imp 7332 89
imp 7333 89
imp 266 7334
imp 7335 89
imp 7336 89
all 7337
imp 7338 89
imp 7339 89
all 7340
imp 7341 89
imp 7342 1554
imp 7343 89
imp 7344 89
imp 7318 7345
imp 7346 89
imp 7347 89
imp 7294 7348
imp 7349 89
imp 7350 89
all 7351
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
imp 7262 7362
imp 7363 89
imp 7292 7364
imp 7365 89
* 5 2409
s 7367
+ 7368 1
= 7369 292
imp 7370 89
all 7371
imp 7372 89
+ 297 7367
= 127 7374
imp 7375 89
all 7376
imp 7377 89
imp 7378 89
imp 7373 7379
imp 7380 89
imp 286 7381
imp 383 7382
all 7383
all 7384
imp 7385 406
imp 7386 89
imp 7387 89
imp 266 7388
imp 7389 89
imp 7390 89
all 7391
imp 7392 89
imp 7393 89
all 7394
imp 7395 89
imp 7396 2986
imp 7397 89
imp 7398 89
imp 7366 7399
imp 7400 89
imp 7401 89
imp 7286 7402
imp 7403 89
imp 7404 89
imp 7271 7405
imp 7406 89
imp 7407 89
all 7408
imp 7409 89
imp 7410 89
all 7411
imp 7412 89
imp 7413 89
all 7414
imp 7415 89
imp 7416 89
all 7417
imp 7418 89
imp 7419 3010
imp 7258 7420
imp 6390 7421
imp 3578 7422
imp 7244 7423
all 7424
all 7425
all 7426
+ 1158 127
= 7428 2405
imp 6638 7429
imp 6644 1112
imp 7431 89
imp 7430 7432
imp 7433 89
imp 6668 2403
imp 6728 2486
imp 7436 89
imp 7437 89
imp 6704 7438
imp 7439 89
imp 7440 89
imp 6670 7441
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
imp 6638 7455
imp 7456 89
imp 7435 7457
imp 7458 89
imp 345 6768
all 7460
all 7461
imp 7462 368
imp 7463 89
imp 7464 89
imp 266 7465
imp 7466 89
imp 7467 89
all 7468
imp 7469 89
imp 7470 89
all 7471
imp 7472 89
= 7076 2417
imp 7474 89
all 7475
imp 7476 89
imp 7477 6670
= 4484 2182
imp 7479 89
all 7480
imp 7481 89
imp 7482 2403
imp 7483 89
imp 7478 7484
imp 7485 89
* 2453 3202
s 7487
= 388 7488
imp 7489 89
all 7490
imp 7491 89
* 1 7488
+ 7493 112
= 2409 7494
imp 7495 89
all 7496
imp 7497 89
imp 7498 89
imp 7492 7499
imp 7500 89
+ 2418 1
= 7502 2182
imp 7503 89
all 7504
imp 7505 89
imp 7506 1471
+ 3202 112
= 7508 3166
= 311 4557
imp 7510 89
all 7511
imp 7512 89
+ 4562 248
= 17 7514
imp 7515 89
all 7516
imp 7517 89
imp 7518 89
imp 7513 7519
imp 7520 89
imp 7521 89
imp 4553 7522
imp 7523 89
imp 7524 89
imp 266 7525
imp 7526 89
imp 7527 89
all 7528
imp 7529 89
imp 7530 89
all 7531
imp 7532 89
= 350 7116
imp 7534 89
all 7535
imp 7536 89
+ 7121 127
= 17 7538
imp 7539 89
all 7540
imp 7541 89
imp 7542 89
imp 7537 7543
imp 7544 89
imp 7545 89
imp 7114 7546
imp 7547 89
imp 7548 89
imp 266 7549
imp 7550 89
imp 7551 89
all 7552
imp 7553 89
imp 7554 89
all 7555
imp 7556 89
imp 7557 1554
imp 7558 89
imp 7559 89
imp 7533 7560
imp 7561 89
imp 7562 89
imp 7509 7563
imp 7564 89
imp 7565 89
all 7566
imp 7567 89
imp 7568 89
all 7569
imp 7570 89
imp 7571 89
all 7572
imp 7573 89
imp 7574 89
all 7575
imp 7576 89
imp 7477 7577
imp 7578 89
imp 7507 7579
imp 7580 89
* 5 3166
s 7582
+ 7583 1
= 7584 292
imp 7585 89
all 7586
imp 7587 89
+ 297 7582
= 127 7589
imp 7590 89
all 7591
imp 7592 89
imp 7593 89
imp 7588 7594
imp 7595 89
imp 286 7596
imp 383 7597
all 7598
all 7599
imp 7600 406
imp 7601 89
imp 7602 89
imp 266 7603
imp 7604 89
imp 7605 89
all 7606
imp 7607 89
imp 7608 89
all 7609
imp 7610 89
imp 7611 2986
imp 7612 89
imp 7613 89
imp 7581 7614
imp 7615 89
imp 7616 89
imp 7501 7617
imp 7618 89
imp 7619 89
imp 7486 7620
imp 7621 89
imp 7622 89
all 7623
imp 7624 89
imp 7625 89
all 7626
imp 7627 89
imp 7628 89
all 7629
imp 7630 89
imp 7631 89
all 7632
imp 7633 89
imp 7634 3010
imp 7473 7635
imp 6663 7636
imp 7459 7637
imp 7434 7638
all 7639
all 7640
all 7641
all 7642
= 1114 2407
imp 7644 89
all 7645
imp 7646 89
= 1696 2190
imp 7647 7648
= 3141 389
imp 7650 89
all 7651
imp 7652 89
imp 7653 1112
imp 7654 89
imp 7649 7655
imp 7656 89
= 3150 389
imp 7658 89
all 7659
imp 7660 89
imp 7661 2403
= 1119 2417
imp 3194 2755
imp 7664 89
imp 7665 89
imp 7663 7666
imp 7667 89
imp 7668 89
all 7669
imp 7670 89
imp 7671 89
all 7672
imp 7673 89
imp 7674 89
all 7675
imp 7676 89
imp 7677 89
all 7678
imp 7679 89
imp 7647 7680
imp 7681 89
imp 7662 7682
imp 7683 89
* 390 2182
s 7685
= 388 7686
imp 7687 89
all 7688
imp 7689 89
* 1 7686
+ 7691 112
= 2860 7692
imp 7693 89
all 7694
imp 7695 89
imp 7696 89
imp 7690 7697
imp 7698 89
imp 3956 368
imp 7700 89
imp 7701 89
imp 266 7702
imp 7703 89
imp 7704 89
all 7705
imp 7706 89
imp 7707 89
all 7708
imp 7709 89
= 2822 3202
imp 7711 89
all 7712
imp 7713 89
imp 7714 7663
= 4257 267
imp 7716 89
all 7717
imp 7718 89
imp 7719 2403
imp 7720 89
imp 7715 7721
imp 7722 89
* 1521 2409
s 7724
= 388 7725
imp 7726 89
all 7727
imp 7728 89
* 1 7725
+ 7730 112
= 3166 7731
imp 7732 89
all 7733
imp 7734 89
imp 7735 89
imp 7729 7736
imp 7737 89
= 4266 267
imp 7739 89
all 7740
imp 7741 89
imp 7742 1471
= 2858 4273
imp 4311 2933
imp 7745 89
imp 7746 89
imp 7744 7747
imp 7748 89
imp 7749 89
all 7750
imp 7751 89
imp 7752 89
all 7753
imp 7754 89
imp 7755 89
all 7756
imp 7757 89
imp 7758 89
all 7759
imp 7760 89
imp 7714 7761
imp 7762 89
imp 7743 7763
imp 7764 89
imp 383 4386
all 7766
all 7767
imp 7768 406
imp 7769 89
imp 7770 89
imp 266 7771
imp 7772 89
imp 7773 89
all 7774
imp 7775 89
imp 7776 89
all 7777
imp 7778 89
imp 7779 2986
imp 7780 89
imp 7781 89
imp 7765 7782
imp 7783 89
imp 7784 89
imp 7738 7785
imp 7786 89
imp 7787 89
imp 7723 7788
imp 7789 89
imp 7790 89
all 7791
imp 7792 89
imp 7793 89
all 7794
imp 7795 89
imp 7796 89
all 7797
imp 7798 89
imp 7799 89
all 7800
imp 7801 89
imp 7802 3010
imp 7710 7803
imp 7699 7804
imp 7684 7805
imp 7657 7806
all 7807
all 7808
all 7809
all 7810
all 7811
= 1114 2182
imp 7813 89
all 7814
imp 7815 89
= 1696 2407
imp 7816 7817
= 7076 389
imp 7819 89
all 7820
imp 7821 89
imp 7822 1112
imp 7823 89
imp 7818 7824
imp 7825 89
= 7100 389
imp 7827 89
all 7828
imp 7829 89
imp 7830 2403
= 1119 3202
imp 7141 2755
imp 7833 89
imp 7834 89
imp 7832 7835
imp 7836 89
imp 7837 89
all 7838
imp 7839 89
imp 7840 89
all 7841
imp 7842 89
imp 7843 89
all 7844
imp 7845 89
imp 7846 89
all 7847
imp 7848 89
imp 7816 7849
imp 7850 89
imp 7831 7851
imp 7852 89
* 390 2860
s 7854
= 388 7855
imp 7856 89
all 7857
imp 7858 89
* 1 7855
+ 7860 112
= 2417 7861
imp 7862 89
all 7863
imp 7864 89
imp 7865 89
imp 7859 7866
imp 7867 89
= 2822 2409
imp 7869 89
all 7870
imp 7871 89
imp 7872 7832
= 4492 267
imp 7874 89
all 7875
imp 7876 89
imp 7877 2403
imp 7878 89
imp 7873 7879
imp 7880 89
* 1521 3166
s 7882
= 388 7883
imp 7884 89
all 7885
imp 7886 89
* 1 7883
+ 7888 112
= 4273 7889
imp 7890 89
all 7891
imp 7892 89
imp 7893 89
imp 7887 7894
imp 7895 89
= 4502 267
imp 7897 89
all 7898
imp 7899 89
imp 7900 1471
= 2858 3158
imp 4546 2933
imp 7903 89
imp 7904 89
imp 7902 7905
imp 7906 89
imp 7907 89
all 7908
imp 7909 89
imp 7910 89
all 7911
imp 7912 89
imp 7913 89
all 7914
imp 7915 89
imp 7916 89
all 7917
imp 7918 89
imp 7872 7919
imp 7920 89
imp 7901 7921
imp 7922 89
imp 7923 2989
imp 7924 89
imp 7925 89
imp 7896 7926
imp 7927 89
imp 7928 89
imp 7881 7929
imp 7930 89
imp 7931 89
all 7932
imp 7933 89
imp 7934 89
all 7935
imp 7936 89
imp 7937 89
all 7938
imp 7939 89
imp 7940 89
all 7941
imp 7942 89
imp 7943 3010
imp 2821 7944
imp 7868 7945
imp 7853 7946
imp 7826 7947
all 7948
all 7949
all 7950
all 7951
all 7952
all 7953
* 390 2417
s 7955
= 388 7956
imp 7957 89
all 7958
imp 7959 89
* 1 7956
+ 7961 112
= 3202 7962
imp 7963 89
all 7964
imp 7965 89
imp 7966 89
imp 7960 7967
imp 7968 89
* 1521 4273
s 7970
= 388 7971
imp 7972 89
all 7973
imp 7974 89
* 1 7971
+ 7976 112
= 3158 7977
imp 7978 89
all 7979
imp 7980 89
imp 7981 89
imp 7975 7982
imp 7983 89
imp 7984 2992
imp 7985 89
imp 7986 89
imp 2836 7987
imp 7988 89
imp 7989 89
all 7990
imp 7991 89
imp 7992 89
all 7993
imp 7994 89
imp 7995 89
all 7996
imp 7997 89
imp 7998 89
all 7999
imp 8000 89
imp 8001 3010
imp 2821 8002
imp 7969 8003
imp 2776 8004
imp 2721 8005
all 8006
all 8007
all 8008
all 8009
all 8010
all 8011
all 8012
= 2409 2784
imp 8014 89
all 8015
imp 8016 89
imp 8017 89
imp 2782 8018
imp 8019 89
= 4554 2844
imp 8021 89
all 8022
imp 8023 89
imp 8024 89
imp 2842 8025
imp 8026 89
imp 8027 2992
imp 8028 89
imp 8029 89
imp 2836 8030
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
imp 8041 89
all 8042
imp 8043 89
imp 8044 3010
imp 2821 8045
imp 8020 8046
imp 2776 8047
imp 2721 8048
all 8049
all 8050
all 8051
all 8052
all 8053
all 8054
all 8055
all 8056
mp 3025 3748 3748
spec 3024 1129 8058
spec 8057 1166 8059
spec 8013 1045 8060
spec 7954 267 8061
spec 7812 341 8062
spec 7643 248 8063
spec 7427 127 8064
spec 7236 112 8065
spec 7005 17 8066
spec 6810 312 8067
mp 6511 8068 3748
mp 6505 8069 3748
mp 6480 8070 3748
mp 6468 8071 3748
mp 6454 8072 3748
refl 312
law 8074
subst 6373 312 5237 8073 8075
refl 5237
law 8077
subst 6372 5237 312 8076 8078
= 5244 6370
= 1 5241
imp 3465 4113
all 8082
imp 8083 89
imp 1092 8084
imp 8085 89
imp 8086 89
imp 2164 8087
imp 8088 89
imp 8089 89
all 8090
imp 8091 89
imp 8092 89
all 8093
imp 8094 89
imp 1818 5332
imp 8096 89
imp 8097 89
imp 2164 8098
imp 8099 89
imp 8100 89
all 8101
imp 8102 89
imp 8103 89
all 8104
imp 8105 89
imp 345 7382
all 8107
all 8108
imp 8109 2298
imp 8110 89
imp 8111 89
imp 266 8112
imp 8113 89
imp 8114 89
all 8115
imp 8116 89
imp 8117 89
all 8118
imp 8119 89
imp 8120 2311
imp 8121 89
imp 8122 89
imp 4186 8123
imp 8124 89
imp 8125 89
all 8126
imp 8127 89
imp 8128 89
all 8129
imp 8130 89
imp 8131 2341
imp 8132 89
imp 8133 89
imp 702 8134
imp 8135 89
imp 8136 89
all 8137
imp 8138 89
imp 8139 89
all 8140
imp 8141 89
imp 5329 8142
all 8143
imp 8144 89
imp 5325 8145
imp 8146 89
imp 8147 89
imp 2164 8148
imp 8149 89
imp 8150 89
all 8151
imp 8152 89
imp 8153 89
all 8154
imp 8155 89
* 5233 1
= 5 8157
imp 8156 8158
imp 8106 8159
imp 6590 8160
imp 6575 8161
imp 6526 8162
imp 5282 8163
imp 1536 5523
imp 8165 89
imp 8166 89
imp 2164 8167
imp 8168 89
imp 8169 89
all 8170
imp 8171 89
imp 8172 89
all 8173
imp 8174 89
= 2398 248
imp 8176 89
all 8177
imp 8178 89
imp 8179 1471
= 2175 1121
imp 8181 89
all 8182
imp 8183 89
= 2180 2407
imp 2445 2245
imp 8186 89
imp 8187 89
imp 8185 8188
imp 8189 89
imp 8190 89
all 8191
imp 8192 89
imp 8193 89
all 8194
imp 8195 89
imp 8196 89
all 8197
imp 8198 89
imp 8199 89
all 8200
imp 8201 89
imp 8184 8202
imp 8203 89
imp 8180 8204
imp 8205 89
imp 345 7597
all 8207
all 8208
imp 8209 2298
imp 8210 89
imp 8211 89
imp 266 8212
imp 8213 89
imp 8214 89
all 8215
imp 8216 89
imp 8217 89
all 8218
imp 8219 89
imp 8220 2311
imp 8221 89
imp 8222 89
imp 8206 8223
imp 8224 89
imp 8225 89
all 8226
imp 8227 89
imp 8228 89
all 8229
imp 8230 89
imp 8231 2341
imp 8232 89
imp 8233 89
imp 702 8234
imp 8235 89
imp 8236 89
all 8237
imp 8238 89
imp 8239 89
all 8240
imp 8241 89
imp 5520 8242
all 8243
imp 8244 89
imp 5516 8245
imp 8246 89
imp 8247 89
imp 2164 8248
imp 8249 89
imp 8250 89
all 8251
imp 8252 89
imp 8253 89
all 8254
imp 8255 89
* 6997 1
= 5 8257
imp 8256 8258
imp 8175 8259
imp 6887 8260
imp 6872 8261
imp 6824 8262
imp 5349 8263
all 8264
= 7 1166
imp 8266 89
all 8267
imp 8268 89
imp 8269 5724
all 8270
imp 8271 89
imp 2230 8272
imp 8273 89
imp 8274 89
imp 2164 8275
imp 8276 89
imp 8277 89
all 8278
imp 8279 89
imp 8280 89
all 8281
imp 8282 89
= 388 1488
imp 8284 89
all 8285
imp 8286 89
+ 1493 112
= 17 8288
imp 8289 89
all 8290
imp 8291 89
imp 8292 89
imp 8287 8293
imp 8294 89
= 3488 248
imp 8296 89
all 8297
imp 8298 89
imp 8299 1471
= 2175 2405
imp 8301 89
all 8302
imp 8303 89
= 2180 2182
imp 3519 2245
imp 8306 89
imp 8307 89
imp 8305 8308
imp 8309 89
imp 8310 89
all 8311
imp 8312 89
imp 8313 89
all 8314
imp 8315 89
imp 8316 89
all 8317
imp 8318 89
imp 8319 89
all 8320
imp 8321 89
imp 8304 8322
imp 8323 89
imp 8300 8324
imp 8325 89
imp 345 4386
all 8327
all 8328
imp 8329 2298
imp 8330 89
imp 8331 89
imp 266 8332
imp 8333 89
imp 8334 89
all 8335
imp 8336 89
imp 8337 89
all 8338
imp 8339 89
imp 8340 2311
imp 8341 89
imp 8342 89
imp 8326 8343
imp 8344 89
imp 8345 89
all 8346
imp 8347 89
imp 8348 89
all 8349
imp 8350 89
imp 8351 2341
imp 8352 89
imp 8353 89
imp 702 8354
imp 8355 89
imp 8356 89
all 8357
imp 8358 89
imp 8359 89
all 8360
imp 8361 89
imp 8269 8362
all 8363
imp 8364 89
imp 8295 8365
imp 8366 89
imp 8367 89
imp 2164 8368
imp 8369 89
imp 8370 89
all 8371
imp 8372 89
imp 8373 89
all 8374
imp 8375 89
* 7227 1
= 5 8377
imp 8376 8378
imp 8283 8379
imp 7056 8380
imp 7044 8381
imp 7013 8382
imp 7007 8383
all 8384
all 8385
= 7 1129
imp 8387 89
all 8388
imp 8389 89
s 3156
+ 8391 1
= 8392 2417
imp 8393 89
all 8394
imp 8395 89
= 4725 3158
imp 8397 89
all 8398
imp 8399 89
+ 2409 127
= 8401 4273
imp 8400 8402
= 5785 3166
imp 8404 89
all 8405
imp 8406 89
imp 8407 1112
imp 8408 89
imp 8403 8409
imp 8410 89
= 5794 3166
imp 8412 89
all 8413
imp 8414 89
imp 8415 2403
+ 4554 112
= 8417 4518
= 350 4751
imp 8419 89
all 8420
imp 8421 89
+ 4756 127
= 17 8423
imp 8424 89
all 8425
imp 8426 89
imp 8427 89
imp 8422 8428
imp 8429 89
imp 8430 89
imp 4748 8431
imp 8432 89
imp 8433 89
imp 266 8434
imp 8435 89
imp 8436 89
all 8437
imp 8438 89
imp 8439 89
all 8440
imp 8441 89
imp 8442 2486
imp 8443 89
imp 8444 89
imp 5836 8445
imp 8446 89
imp 8447 89
imp 8418 8448
imp 8449 89
imp 8450 89
all 8451
imp 8452 89
imp 8453 89
all 8454
imp 8455 89
imp 8456 89
all 8457
imp 8458 89
imp 8459 89
all 8460
imp 8461 89
imp 8400 8462
imp 8463 89
imp 8416 8464
imp 8465 89
* 3167 4554
s 8467
= 7 8468
imp 8469 89
all 8470
imp 8471 89
* 1 8468
+ 8473 5
= 4283 8474
imp 8475 89
all 8476
imp 8477 89
imp 8478 89
imp 8472 8479
imp 8480 89
imp 8481 2637
imp 8482 89
imp 8483 89
imp 5887 8484
imp 8485 89
imp 8486 89
imp 2588 8487
imp 8488 89
imp 8489 89
imp 8466 8490
imp 8491 89
imp 8492 89
imp 8411 8493
imp 8494 89
imp 8495 89
all 8496
imp 8497 89
imp 8498 89
all 8499
imp 8500 89
imp 8501 89
all 8502
imp 8503 89
imp 8504 89
all 8505
imp 8506 89
imp 8507 89
all 8508
imp 8509 89
imp 8396 8510
imp 8396 89
imp 8512 191
imp 8513 89
imp 8511 8514
imp 8515 89
imp 8516 2341
imp 8517 89
imp 8518 89
imp 702 8519
imp 8520 89
imp 8521 89
all 8522
imp 8523 89
imp 8524 89
all 8525
imp 8526 89
imp 8390 8527
all 8528
imp 8529 89
imp 1182 8530
imp 8531 89
imp 8532 89
imp 2164 8533
imp 8534 89
imp 8535 89
all 8536
imp 8537 89
imp 8538 89
all 8539
imp 8540 89
= 388 1169
imp 8542 89
all 8543
imp 8544 89
+ 1174 112
= 17 8546
imp 8547 89
all 8548
imp 8549 89
imp 8550 89
imp 8545 8551
imp 8552 89
= 6664 248
imp 8554 89
all 8555
imp 8556 89
imp 8557 1471
= 2175 2190
imp 8559 89
all 8560
imp 8561 89
= 2180 2860
imp 6704 2245
imp 8564 89
imp 8565 89
imp 8563 8566
imp 8567 89
imp 8568 89
all 8569
imp 8570 89
imp 8571 89
all 8572
imp 8573 89
imp 8574 89
all 8575
imp 8576 89
imp 8577 89
all 8578
imp 8579 89
imp 8562 8580
imp 8581 89
imp 8558 8582
imp 8583 89
imp 345 4622
all 8585
all 8586
imp 8587 2298
imp 8588 89
imp 8589 89
imp 266 8590
imp 8591 89
imp 8592 89
all 8593
imp 8594 89
imp 8595 89
all 8596
imp 8597 89
imp 8598 2311
imp 8599 89
imp 8600 89
imp 8584 8601
imp 8602 89
imp 8603 89
all 8604
imp 8605 89
imp 8606 89
all 8607
imp 8608 89
imp 8609 2341
imp 8610 89
imp 8611 89
imp 702 8612
imp 8613 89
imp 8614 89
all 8615
imp 8616 89
imp 8617 89
all 8618
imp 8619 89
imp 8390 8620
all 8621
imp 8622 89
imp 8553 8623
imp 8624 89
imp 8625 89
imp 2164 8626
imp 8627 89
imp 8628 89
all 8629
imp 8630 89
imp 8631 89
all 8632
imp 8633 89
imp 8634 3442
imp 8541 8635
imp 6390 8636
imp 3578 8637
imp 7244 8638
imp 7238 8639
all 8640
all 8641
all 8642
s 7106
+ 8644 1
= 8645 3202
imp 8646 89
all 8647
imp 8648 89
= 4917 4554
imp 8650 89
all 8651
imp 8652 89
+ 3166 127
= 8654 3158
imp 8653 8655
= 5998 4273
imp 8657 89
all 8658
imp 8659 89
imp 8660 1112
imp 8661 89
imp 8656 8662
imp 8663 89
= 6007 4273
imp 8665 89
all 8666
imp 8667 89
imp 8668 2403
+ 4283 112
= 8670 4275
= 350 4944
imp 8672 89
all 8673
imp 8674 89
+ 4949 127
= 17 8676
imp 8677 89
all 8678
imp 8679 89
imp 8680 89
imp 8675 8681
imp 8682 89
imp 8683 89
imp 4941 8684
imp 8685 89
imp 8686 89
imp 266 8687
imp 8688 89
imp 8689 89
all 8690
imp 8691 89
imp 8692 89
all 8693
imp 8694 89
imp 8695 2486
imp 8696 89
imp 8697 89
imp 6049 8698
imp 8699 89
imp 8700 89
imp 8671 8701
imp 8702 89
imp 8703 89
all 8704
imp 8705 89
imp 8706 89
all 8707
imp 8708 89
imp 8709 89
all 8710
imp 8711 89
imp 8712 89
all 8713
imp 8714 89
imp 8653 8715
imp 8716 89
imp 8669 8717
imp 8718 89
* 5 4275
s 8720
+ 8721 1
= 8722 292
imp 8723 89
all 8724
imp 8725 89
+ 297 8720
= 127 8727
imp 8728 89
all 8729
imp 8730 89
imp 8731 89
imp 8726 8732
imp 8733 89
imp 286 8734
imp 1517 8735
all 8736
all 8737
imp 8738 1537
imp 8739 89
imp 8740 89
imp 266 8741
imp 8742 89
imp 8743 89
all 8744
imp 8745 89
imp 8746 89
all 8747
imp 8748 89
* 4926 4283
s 8750
= 7 8751
imp 8752 89
all 8753
imp 8754 89
* 1 8751
+ 8756 5
= 4518 8757
imp 8758 89
all 8759
imp 8760 89
imp 8761 89
imp 8755 8762
imp 8763 89
imp 8764 2637
imp 8765 89
imp 8766 89
imp 8749 8767
imp 8768 89
imp 8769 89
imp 2588 8770
imp 8771 89
imp 8772 89
imp 8719 8773
imp 8774 89
imp 8775 89
imp 8664 8776
imp 8777 89
imp 8778 89
all 8779
imp 8780 89
imp 8781 89
all 8782
imp 8783 89
imp 8784 89
all 8785
imp 8786 89
imp 8787 89
all 8788
imp 8789 89
imp 8790 89
all 8791
imp 8792 89
imp 8649 8793
imp 8649 89
imp 8795 191
imp 8796 89
imp 8794 8797
imp 8798 89
imp 8799 2341
imp 8800 89
imp 8801 89
imp 702 8802
imp 8803 89
imp 8804 89
all 8805
imp 8806 89
imp 8807 89
all 8808
imp 8809 89
imp 3126 8810
all 8811
imp 8812 89
imp 367 8813
imp 8814 89
imp 8815 89
imp 2164 8816
imp 8817 89
imp 8818 89
all 8819
imp 8820 89
imp 8821 89
all 8822
imp 8823 89
imp 345 4813
all 8825
all 8826
imp 8827 2298
imp 8828 89
imp 8829 89
imp 266 8830
imp 8831 89
imp 8832 89
all 8833
imp 8834 89
imp 8835 89
all 8836
imp 8837 89
imp 8838 2311
imp 8839 89
imp 8840 89
imp 3390 8841
imp 8842 89
imp 8843 89
all 8844
imp 8845 89
imp 8846 89
all 8847
imp 8848 89
imp 8849 2341
imp 8850 89
imp 8851 89
imp 702 8852
imp 8853 89
imp 8854 89
all 8855
imp 8856 89
imp 8857 89
all 8858
imp 8859 89
imp 3126 8860
all 8861
imp 8862 89
imp 2297 8863
imp 8864 89
imp 8865 89
imp 2164 8866
imp 8867 89
imp 8868 89
all 8869
imp 8870 89
imp 8871 89
all 8872
imp 8873 89
imp 8874 3442
imp 8824 8875
imp 6663 8876
imp 7459 8877
imp 7434 8878
imp 7429 8879
all 8880
all 8881
all 8882
all 8883
= 3128 2409
imp 8885 89
all 8886
imp 8887 89
= 3133 4283
imp 8889 89
all 8890
imp 8891 89
= 3138 4554
imp 8892 8893
+ 4283 1
= 8895 2405
imp 8896 89
all 8897
imp 8898 89
imp 8899 1112
imp 8900 89
imp 8894 8901
imp 8902 89
+ 4284 1
= 8904 2405
imp 8905 89
all 8906
imp 8907 89
imp 8908 2403
= 3156 4510
v n36
= 169 8911
imp 8912 89
all 8913
imp 8914 89
imp 8915 306
all 8916
all 8917
s 5801
* 8919 5
s 8920
= 311 8921
imp 8922 89
all 8923
imp 8924 89
* 1 8921
+ 8926 248
= 17 8927
imp 8928 89
all 8929
imp 8930 89
imp 8931 89
imp 8925 8932
imp 8933 89
imp 8934 89
imp 8918 8935
imp 8936 89
imp 8937 89
imp 266 8938
imp 8939 89
imp 8940 89
all 8941
imp 8942 89
imp 8943 89
all 8944
imp 8945 89
imp 8946 3233
imp 8947 89
imp 8948 89
imp 8910 8949
imp 8950 89
imp 8951 89
all 8952
imp 8953 89
imp 8954 89
all 8955
imp 8956 89
imp 8957 89
all 8958
imp 8959 89
imp 8960 89
all 8961
imp 8962 89
imp 8892 8963
imp 8964 89
imp 8909 8965
imp 8966 89
* 5 4510
s 8968
+ 8969 1
= 8970 292
imp 8971 89
all 8972
imp 8973 89
+ 297 8968
= 127 8975
imp 8976 89
all 8977
imp 8978 89
imp 8979 89
imp 8974 8980
imp 8981 89
imp 286 8982
imp 1517 8983
all 8984
all 8985
imp 8986 1537
imp 8987 89
imp 8988 89
imp 266 8989
imp 8990 89
imp 8991 89
all 8992
imp 8993 89
imp 8994 89
all 8995
imp 8996 89
* 2903 4518
s 8998
= 7 8999
imp 9000 89
all 9001
imp 9002 89
* 1 8999
+ 9004 5
= 4275 9005
imp 9006 89
all 9007
imp 9008 89
imp 9009 89
imp 9003 9010
imp 9011 89
imp 9012 2637
imp 9013 89
imp 9014 89
imp 8997 9015
imp 9016 89
imp 9017 89
imp 2588 9018
imp 9019 89
imp 9020 89
imp 8967 9021
imp 9022 89
imp 9023 89
imp 8903 9024
imp 9025 89
imp 9026 89
all 9027
imp 9028 89
imp 9029 89
all 9030
imp 9031 89
imp 9032 89
all 9033
imp 9034 89
imp 9035 89
all 9036
imp 9037 89
imp 9038 89
all 9039
imp 9040 89
imp 8888 9041
imp 8888 89
imp 9043 191
imp 9044 89
imp 9042 9045
imp 9046 89
imp 9047 2341
imp 9048 89
imp 9049 89
imp 702 9050
imp 9051 89
imp 9052 89
all 9053
imp 9054 89
imp 9055 89
all 9056
imp 9057 89
imp 3126 9058
all 9059
imp 9060 89
imp 367 9061
imp 9062 89
imp 9063 89
imp 2164 9064
imp 9065 89
imp 9066 89
all 9067
imp 9068 89
imp 9069 89
all 9070
imp 9071 89
imp 345 5649
all 9073
all 9074
imp 9075 2298
imp 9076 89
imp 9077 89
imp 266 9078
imp 9079 89
imp 9080 89
all 9081
imp 9082 89
imp 9083 89
all 9084
imp 9085 89
imp 9086 2311
imp 9087 89
imp 9088 89
imp 3390 9089
imp 9090 89
imp 9091 89
all 9092
imp 9093 89
imp 9094 89
all 9095
imp 9096 89
imp 9097 2341
imp 9098 89
imp 9099 89
imp 702 9100
imp 9101 89
imp 9102 89
all 9103
imp 9104 89
imp 9105 89
all 9106
imp 9107 89
imp 3126 9108
all 9109
imp 9110 89
imp 2297 9111
imp 9112 89
imp 9113 89
imp 2164 9114
imp 9115 89
imp 9116 89
all 9117
imp 9118 89
imp 9119 89
all 9120
imp 9121 89
imp 9122 3442
imp 9072 9123
imp 7699 9124
imp 7684 9125
imp 7657 9126
imp 7648 9127
all 9128
all 9129
all 9130
all 9131
all 9132
= 3128 3166
imp 9134 89
all 9135
imp 9136 89
= 3133 4518
imp 9138 89
all 9139
imp 9140 89
= 3138 4283
imp 9141 9142
+ 4518 1
= 9144 2405
imp 9145 89
all 9146
imp 9147 89
imp 9148 1112
imp 9149 89
imp 9143 9150
imp 9151 89
+ 4519 1
= 9153 2405
imp 9154 89
all 9155
imp 9156 89
imp 9157 2403
= 3156 4741
v n37
= 169 9160
imp 9161 89
all 9162
imp 9163 89
imp 9164 306
all 9165
all 9166
s 6014
* 9168 5
s 9169
= 311 9170
imp 9171 89
all 9172
imp 9173 89
* 1 9170
+ 9175 248
= 17 9176
imp 9177 89
all 9178
imp 9179 89
imp 9180 89
imp 9174 9181
imp 9182 89
imp 9183 89
imp 9167 9184
imp 9185 89
imp 9186 89
imp 266 9187
imp 9188 89
imp 9189 89
all 9190
imp 9191 89
imp 9192 89
all 9193
imp 9194 89
imp 9195 3233
imp 9196 89
imp 9197 89
imp 9159 9198
imp 9199 89
imp 9200 89
all 9201
imp 9202 89
imp 9203 89
all 9204
imp 9205 89
imp 9206 89
all 9207
imp 9208 89
imp 9209 89
all 9210
imp 9211 89
imp 9141 9212
imp 9213 89
imp 9158 9214
imp 9215 89
* 2903 4275
s 9217
= 7 9218
imp 9219 89
all 9220
imp 9221 89
* 1 9218
+ 9223 5
= 4510 9224
imp 9225 89
all 9226
imp 9227 89
imp 9228 89
imp 9222 9229
imp 9230 89
imp 9231 2637
imp 9232 89
imp 9233 89
imp 3284 9234
imp 9235 89
imp 9236 89
imp 2588 9237
imp 9238 89
imp 9239 89
imp 9216 9240
imp 9241 89
imp 9242 89
imp 9152 9243
imp 9244 89
imp 9245 89
all 9246
imp 9247 89
imp 9248 89
all 9249
imp 9250 89
imp 9251 89
all 9252
imp 9253 89
imp 9254 89
all 9255
imp 9256 89
imp 9257 89
all 9258
imp 9259 89
imp 9137 9260
imp 9137 89
imp 9262 191
imp 9263 89
imp 9261 9264
imp 9265 89
imp 9266 2341
imp 9267 89
imp 9268 89
imp 702 9269
imp 9270 89
imp 9271 89
all 9272
imp 9273 89
imp 9274 89
all 9275
imp 9276 89
imp 3126 9277
all 9278
imp 9279 89
imp 367 9280
imp 9281 89
imp 9282 89
imp 2164 9283
imp 9284 89
imp 9285 89
all 9286
imp 9287 89
imp 9288 89
all 9289
imp 9290 89
imp 9291 3443
imp 7868 9292
imp 7853 9293
imp 7826 9294
imp 7817 9295
all 9296
all 9297
all 9298
all 9299
all 9300
all 9301
* 2903 4510
s 9303
= 7 9304
imp 9305 89
all 9306
imp 9307 89
* 1 9304
+ 9309 5
= 4741 9310
imp 9311 89
all 9312
imp 9313 89
imp 9314 89
imp 9308 9315
imp 9316 89
imp 9317 2637
imp 9318 89
imp 9319 89
imp 3284 9320
imp 9321 89
imp 9322 89
imp 2588 9323
imp 9324 89
imp 9325 89
imp 3254 9326
imp 9327 89
imp 9328 89
imp 3149 9329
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
imp 9340 89
all 9341
imp 9342 89
imp 9343 89
all 9344
imp 9345 89
imp 3132 9346
imp 9347 3332
imp 9348 89
imp 9349 2341
imp 9350 89
imp 9351 89
imp 702 9352
imp 9353 89
imp 9354 89
all 9355
imp 9356 89
imp 9357 89
all 9358
imp 9359 89
imp 3126 9360
all 9361
imp 9362 89
imp 367 9363
imp 9364 89
imp 9365 89
imp 2164 9366
imp 9367 89
imp 9368 89
all 9369
imp 9370 89
imp 9371 89
all 9372
imp 9373 89
imp 9374 3443
imp 7969 9375
imp 2776 9376
imp 2721 9377
imp 2712 9378
all 9379
all 9380
all 9381
all 9382
all 9383
all 9384
all 9385
= 4934 3292
imp 9387 89
all 9388
imp 9389 89
imp 9390 89
imp 3290 9391
imp 9392 89
imp 9393 2637
imp 9394 89
imp 9395 89
imp 3284 9396
imp 9397 89
imp 9398 89
imp 2588 9399
imp 9400 89
imp 9401 89
imp 3254 9402
imp 9403 89
imp 9404 89
imp 3149 9405
imp 9406 89
imp 9407 89
all 9408
imp 9409 89
imp 9410 89
all 9411
imp 9412 89
imp 9413 89
all 9414
imp 9415 89
imp 9416 89
all 9417
imp 9418 89
imp 9419 89
all 9420
imp 9421 89
imp 3132 9422
imp 9423 3332
imp 9424 89
imp 9425 2341
imp 9426 89
imp 9427 89
imp 702 9428
imp 9429 89
imp 9430 89
all 9431
imp 9432 89
imp 9433 89
all 9434
imp 9435 89
imp 3126 9436
all 9437
imp 9438 89
imp 367 9439
imp 9440 89
imp 9441 89
imp 2164 9442
imp 9443 89
imp 9444 89
all 9445
imp 9446 89
imp 9447 89
all 9448
imp 9449 89
imp 9450 3443
imp 8020 9451
imp 2776 9452
imp 2721 9453
imp 2712 9454
all 9455
all 9456
all 9457
all 9458
all 9459
all 9460
all 9461
all 9462
mp 3458 3748 3748
spec 3457 1129 9464
spec 9463 1166 9465
spec 9386 1045 9466
spec 9302 267 9467
spec 9133 341 9468
spec 8884 248 9469
spec 8643 127 9470
spec 8386 112 9471
spec 8265 1 9472
spec 8164 5 9473
mp 5280 9474 3748
mp 6511 9475 3748
mp 6505 9476 3748
mp 6480 9477 3748
mp 4475 9478 3748
mp 8095 9479 3748
subst 5247 1 5238 9480 6364
refl 5238
law 9482
subst 8081 5238 1 9481 9483
refl 2517
law 9485
subst 8080 1 5238 9484 9486
subst 6371 312 5237 8079 9487
subst 5243 2517 5227 6368 9488
* 112 127
* 5 9490
* 17 9490
+ 9491 9492
= 1 5242
+ 9492 9491
* 127 248
* 112 9496
+ 9497 1
+ 1 9497
= 9498 9499
spec 15 9492 3748
spec 9500 9491 9501
+ 9492 5238
+ 9497 5241
= 9504 9498
= 5241 1
* 9490 5
* 9496 17
= 9508 1
* 5 127
* 112 9510
* 17 248
* 127 9512
= 9513 1
* 5 112
* 9515 127
* 17 127
* 9517 1
* 127 1
* 17 9519
= 9518 9520
* 148 1
* 112 59
= 9522 9523
all 9524
spec 86 5 3748
spec 9525 112 9526
spec 9521 127 9527
* 148 127
* 146 248
* 1 248
= 9530 9531
* 1 127
= 9519 9533
spec 66 112 3748
spec 9534 5 9535
refl 9529
law 9537
subst 9532 148 9515 9536 9538
= 1 9530
* 146 1
* 127 70
= 9541 9542
* 248 5
* 9544 1
* 248 59
= 9545 9546
all 9547
spec 86 112 3748
spec 9548 5 9549
spec 9543 127 9550
subst 9540 9529 9511 9551 9538
subst 9514 9529 9516 9539 9552
subst 9514 9516 9491 9528 9553
* 127 5
* 112 9555
* 248 17
* 127 9557
= 9558 9519
* 248 1
= 9560 9531
spec 66 127 3748
spec 9561 5 9562
refl 9556
law 9564
subst 9559 9555 9510 9563 9565
* 9496 1
* 127 9560
= 9567 9568
spec 9548 127 9549
spec 9569 5 9570
subst 9509 9556 9511 9566 9571
subst 9509 9511 9491 9554 9572
* 1 17
= 5241 9574
spec 9561 112 9562
subst 9575 5230 9490 9576 9483
subst 9506 9507 9491 9573 9577
refl 9503
law 9579
subst 9505 5238 9491 9578 9580
= 5242 6369
= 5240 1
* 9490 17
* 9496 112
= 9585 1
* 112 9517
* 127 2117
= 9588 1
* 17 112
* 9590 127
* 9490 1
* 112 9519
= 9592 9593
* 9555 1
* 127 59
= 9595 9596
all 9597
spec 86 17 3748
spec 9598 112 9599
spec 9594 127 9600
* 586 127
* 5230 248
= 9603 9531
spec 9534 17 9535
refl 9602
law 9606
subst 9604 586 9590 9605 9607
= 1 9603
* 5230 1
* 127 492
= 9610 9611
spec 9548 17 9549
spec 9612 127 9613
subst 9609 9602 9587 9614 9607
subst 9589 9602 9591 9608 9615
subst 9589 9591 9492 9601 9616
* 112 146
* 248 112
* 127 9619
= 9620 9519
spec 9561 17 9562
refl 9618
law 9623
subst 9621 146 9517 9622 9624
spec 9569 17 9570
subst 9586 9618 9587 9625 9626
subst 9586 9587 9492 9617 9627
* 1 112
= 5240 9629
subst 9630 5230 9490 9576 8078
subst 9583 9584 9492 9628 9631
refl 5239
law 9633
subst 9582 5237 9492 9632 9634
subst 5243 9503 9495 9581 9635
subst 5243 9495 9493 9502 9636
subst 9494 5239 9493 9637 9634
* 9490 5231
* 9496 5234
= 9640 1
+ 9507 9584
+ 9508 9585
= 9643 1
+ 9491 9584
* 17 9496
+ 9646 9585
+ 9646 1
= 9647 9648
refl 9645
law 9650
subst 9649 9584 9492 9628 9651
+ 1 9585
= 9643 9653
refl 9642
law 9655
subst 9654 9507 9491 9573 9656
subst 9644 9645 9493 9652 9657
* 9496 25
+ 9508 9567
= 9659 9660
* 248 389
* 9662 8
* 9662 5
* 9662 1
+ 9664 9665
= 9663 9666
all 9667
spec 74 9490 3748
spec 9668 5 9669
spec 9661 17 9670
subst 9641 9642 9493 9658 9671
* 1 5234
= 5235 9673
refl 5232
law 9675
subst 9674 5230 9490 9576 9676
subst 5236 9639 9493 9672 9677
subst 5236 9493 5239 9638 9678
subst 5236 5239 5227 9489 9679
* 5 2453
s 9681
+ 9682 1
= 9683 292
imp 9684 89
all 9685
imp 9686 89
+ 297 9681
= 127 9688
imp 9689 89
all 9690
imp 9691 89
imp 9692 89
imp 9687 9693
imp 9694 89
imp 286 9695
imp 383 9696
all 9697
all 9698
imp 9699 406
imp 9700 89
imp 9701 89
imp 266 9702
imp 9703 89
imp 9704 89
all 9705
imp 9706 89
imp 9707 89
all 9708
imp 9709 89
= 1045 82
imp 9711 89
imp 9710 9712
imp 9713 89
imp 9714 89
imp 6415 9715
imp 9716 89
imp 9717 89
imp 6390 9718
imp 9719 89
imp 9720 89
imp 6378 9721
imp 9722 89
imp 9723 89
all 9724
imp 9725 89
imp 9726 89
all 9727
imp 9728 89
imp 9729 89
all 9730
imp 9731 89
imp 9732 89
all 9733
imp 9734 89
* 5 2397
s 9736
+ 9737 1
= 9738 292
imp 9739 89
all 9740
imp 9741 89
+ 297 9736
= 127 9743
imp 9744 89
all 9745
imp 9746 89
imp 9747 89
imp 9742 9748
imp 9749 89
imp 286 9750
imp 271 9751
all 9752
all 9753
+ 127 248
s 9755
+ 9756 1
= 9757 315
imp 9758 89
all 9759
imp 9760 89
+ 320 9755
= 17 9762
imp 9763 89
all 9764
imp 9765 89
imp 9766 89
imp 9761 9767
imp 9768 89
imp 9769 89
imp 9754 9770
imp 9771 89
imp 9772 89
imp 266 9773
imp 9774 89
imp 9775 89
all 9776
imp 9777 89
imp 9778 89
all 9779
imp 9780 89
* 5 2903
s 9782
+ 9783 1
= 9784 292
imp 9785 89
all 9786
imp 9787 89
+ 297 9782
= 127 9789
imp 9790 89
all 9791
imp 9792 89
imp 9793 89
imp 9788 9794
imp 9795 89
imp 286 9796
imp 1049 9797
all 9798
all 9799
+ 248 389
s 9801
+ 9802 1
= 9803 1055
imp 9804 89
all 9805
imp 9806 89
+ 1060 9801
= 17 9808
imp 9809 89
all 9810
imp 9811 89
imp 9812 89
imp 9807 9813
imp 9814 89
imp 9815 89
imp 9800 9816
imp 9817 89
imp 9818 89
imp 266 9819
imp 9820 89
imp 9821 89
all 9822
imp 9823 89
imp 9824 89
all 9825
imp 9826 89
* 5 3527
s 9828
+ 9829 1
= 9830 292
imp 9831 89
all 9832
imp 9833 89
+ 297 9828
= 127 9835
imp 9836 89
all 9837
imp 9838 89
imp 9839 89
imp 9834 9840
imp 9841 89
imp 286 9842
imp 383 9843
all 9844
all 9845
imp 9846 406
imp 9847 89
imp 9848 89
imp 266 9849
imp 9850 89
imp 9851 89
all 9852
imp 9853 89
imp 9854 89
all 9855
imp 9856 89
imp 9857 2986
imp 9858 89
imp 9859 89
imp 6752 9860
imp 9861 89
imp 9862 89
imp 6663 9863
imp 9864 89
imp 9865 89
imp 6648 9866
imp 9867 89
imp 9868 89
all 9869
imp 9870 89
imp 9871 89
all 9872
imp 9873 89
imp 9874 89
all 9875
imp 9876 89
imp 9877 89
all 9878
imp 9879 89
= 1 5235
imp 9880 9881
imp 9827 9882
imp 6590 9883
imp 6575 9884
imp 6526 9885
* 5 2191
s 9887
+ 9888 1
= 9889 292
imp 9890 89
all 9891
imp 9892 89
+ 297 9887
= 127 9894
imp 9895 89
all 9896
imp 9897 89
imp 9898 89
imp 9893 9899
imp 9900 89
imp 286 9901
imp 1517 9902
all 9903
all 9904
imp 9905 1537
imp 9906 89
imp 9907 89
imp 266 9908
imp 9909 89
imp 9910 89
all 9911
imp 9912 89
imp 9913 89
all 9914
imp 9915 89
* 5 2418
s 9917
+ 9918 1
= 9919 292
imp 9920 89
all 9921
imp 9922 89
+ 297 9917
= 127 9924
imp 9925 89
all 9926
imp 9927 89
imp 9928 89
imp 9923 9929
imp 9930 89
imp 286 9931
imp 383 9932
all 9933
all 9934
imp 9935 406
imp 9936 89
imp 9937 89
imp 266 9938
imp 9939 89
imp 9940 89
all 9941
imp 9942 89
imp 9943 89
all 9944
imp 9945 89
imp 9946 2986
imp 9947 89
imp 9948 89
imp 6959 9949
imp 9950 89
imp 9951 89
imp 6934 9952
imp 9953 89
imp 9954 89
imp 6922 9955
imp 9956 89
imp 9957 89
all 9958
imp 9959 89
imp 9960 89
all 9961
imp 9962 89
imp 9963 89
all 9964
imp 9965 89
imp 9966 89
all 9967
imp 9968 89
imp 9969 6999
imp 9916 9970
imp 6887 9971
imp 6872 9972
imp 6824 9973
all 9974
* 5 2868
s 9976
+ 9977 1
= 9978 292
imp 9979 89
all 9980
imp 9981 89
+ 297 9976
= 127 9983
imp 9984 89
all 9985
imp 9986 89
imp 9987 89
imp 9982 9988
imp 9989 89
imp 286 9990
imp 1482 9991
all 9992
all 9993
imp 9994 2231
imp 9995 89
imp 9996 89
imp 266 9997
imp 9998 89
imp 9999 89
all 10000
imp 10001 89
imp 10002 89
all 10003
imp 10004 89
* 5 3203
s 10006
+ 10007 1
= 10008 292
imp 10009 89
all 10010
imp 10011 89
+ 297 10006
= 127 10013
imp 10014 89
all 10015
imp 10016 89
imp 10017 89
imp 10012 10018
imp 10019 89
imp 286 10020
imp 383 10021
all 10022
all 10023
imp 10024 406
imp 10025 89
imp 10026 89
imp 266 10027
imp 10028 89
imp 10029 89
all 10030
imp 10031 89
imp 10032 89
all 10033
imp 10034 89
imp 10035 2986
imp 10036 89
imp 10037 89
imp 7189 10038
imp 10039 89
imp 10040 89
imp 7099 10041
imp 10042 89
imp 10043 89
imp 7084 10044
imp 10045 89
imp 10046 89
all 10047
imp 10048 89
imp 10049 89
all 10050
imp 10051 89
imp 10052 89
all 10053
imp 10054 89
imp 10055 89
all 10056
imp 10057 89
imp 10058 7229
imp 10005 10059
imp 7056 10060
imp 7044 10061
imp 7013 10062
all 10063
all 10064
imp 1162 9696
all 10066
all 10067
imp 10068 1183
imp 10069 89
imp 10070 89
imp 266 10071
imp 10072 89
imp 10073 89
all 10074
imp 10075 89
imp 10076 89
all 10077
imp 10078 89
* 5 4501
s 10080
+ 10081 1
= 10082 292
imp 10083 89
all 10084
imp 10085 89
+ 297 10080
= 127 10087
imp 10088 89
all 10089
imp 10090 89
imp 10091 89
imp 10086 10092
imp 10093 89
imp 286 10094
imp 383 10095
all 10096
all 10097
imp 10098 406
imp 10099 89
imp 10100 89
imp 266 10101
imp 10102 89
imp 10103 89
all 10104
imp 10105 89
imp 10106 89
all 10107
imp 10108 89
imp 10109 2986
imp 10110 89
imp 10111 89
imp 7366 10112
imp 10113 89
imp 10114 89
imp 7286 10115
imp 10116 89
imp 10117 89
imp 7271 10118
imp 10119 89
imp 10120 89
all 10121
imp 10122 89
imp 10123 89
all 10124
imp 10125 89
imp 10126 89
all 10127
imp 10128 89
imp 10129 89
all 10130
imp 10131 89
imp 10132 3010
imp 10079 10133
imp 6390 10134
imp 3578 10135
imp 7244 10136
all 10137
all 10138
all 10139
imp 345 9843
all 10141
all 10142
imp 10143 368
imp 10144 89
imp 10145 89
imp 266 10146
imp 10147 89
imp 10148 89
all 10149
imp 10150 89
imp 10151 89
all 10152
imp 10153 89
* 5 3167
s 10155
+ 10156 1
= 10157 292
imp 10158 89
all 10159
imp 10160 89
+ 297 10155
= 127 10162
imp 10163 89
all 10164
imp 10165 89
imp 10166 89
imp 10161 10167
imp 10168 89
imp 286 10169
imp 383 10170
all 10171
all 10172
imp 10173 406
imp 10174 89
imp 10175 89
imp 266 10176
imp 10177 89
imp 10178 89
all 10179
imp 10180 89
imp 10181 89
all 10182
imp 10183 89
imp 10184 2986
imp 10185 89
imp 10186 89
imp 7581 10187
imp 10188 89
imp 10189 89
imp 7501 10190
imp 10191 89
imp 10192 89
imp 7486 10193
imp 10194 89
imp 10195 89
all 10196
imp 10197 89
imp 10198 89
all 10199
imp 10200 89
imp 10201 89
all 10202
imp 10203 89
imp 10204 89
all 10205
imp 10206 89
imp 10207 3010
imp 10154 10208
imp 6663 10209
imp 7459 10210
imp 7434 10211
all 10212
all 10213
all 10214
all 10215
imp 345 9932
all 10217
all 10218
imp 10219 368
imp 10220 89
imp 10221 89
imp 266 10222
imp 10223 89
imp 10224 89
all 10225
imp 10226 89
imp 10227 89
all 10228
imp 10229 89
* 5 4926
s 10231
+ 10232 1
= 10233 292
imp 10234 89
all 10235
imp 10236 89
+ 297 10231
= 127 10238
imp 10239 89
all 10240
imp 10241 89
imp 10242 89
imp 10237 10243
imp 10244 89
imp 286 10245
imp 383 10246
all 10247
all 10248
imp 10249 406
imp 10250 89
imp 10251 89
imp 266 10252
imp 10253 89
imp 10254 89
all 10255
imp 10256 89
imp 10257 89
all 10258
imp 10259 89
imp 10260 2986
imp 10261 89
imp 10262 89
imp 7765 10263
imp 10264 89
imp 10265 89
imp 7738 10266
imp 10267 89
imp 10268 89
imp 7723 10269
imp 10270 89
imp 10271 89
all 10272
imp 10273 89
imp 10274 89
all 10275
imp 10276 89
imp 10277 89
all 10278
imp 10279 89
imp 10280 89
all 10281
imp 10282 89
imp 10283 3010
imp 10230 10284
imp 7699 10285
imp 7684 10286
imp 7657 10287
all 10288
all 10289
all 10290
all 10291
all 10292
spec 7954 1521 8061
spec 10293 341 10294
spec 10216 248 10295
spec 10140 127 10296
spec 10065 112 10297
spec 9975 5231 10298
spec 9886 351 10299
mp 6511 10300 3748
mp 6505 10301 3748
mp 6480 10302 3748
imp 1068 8145
imp 10304 89
imp 10305 89
imp 2164 10306
imp 10307 89
imp 10308 89
all 10309
imp 10310 89
imp 10311 89
all 10312
imp 10313 89
imp 5325 89
imp 6609 10315
imp 10316 89
imp 10317 89
imp 266 10318
imp 10319 89
imp 10320 89
all 10321
imp 10322 89
imp 10323 89
all 10324
imp 10325 89
s 1043
+ 10327 1
= 10328 1055
imp 10329 89
all 10330
imp 10331 89
+ 1060 1043
= 17 10333
imp 10334 89
all 10335
imp 10336 89
imp 10337 89
imp 10332 10338
imp 10339 89
imp 10340 89
imp 9800 10341
imp 10342 89
imp 10343 89
imp 266 10344
imp 10345 89
imp 10346 89
all 10347
imp 10348 89
imp 10349 89
all 10350
imp 10351 89
imp 10326 10352
imp 10314 10353
imp 1536 8245
imp 10355 89
imp 10356 89
imp 2164 10357
imp 10358 89
imp 10359 89
all 10360
imp 10361 89
imp 10362 89
all 10363
imp 10364 89
imp 5516 89
imp 6906 10366
imp 10367 89
imp 10368 89
imp 266 10369
imp 10370 89
imp 10371 89
all 10372
imp 10373 89
imp 10374 89
all 10375
imp 10376 89
= 3091 1523
imp 10378 89
all 10379
imp 10380 89
+ 1528 247
= 17 10382
imp 10383 89
all 10384
imp 10385 89
imp 10386 89
imp 10381 10387
imp 10388 89
imp 10389 89
imp 9905 10390
imp 10391 89
imp 10392 89
imp 266 10393
imp 10394 89
imp 10395 89
all 10396
imp 10397 89
imp 10398 89
all 10399
imp 10400 89
imp 10377 10401
imp 10365 10402
all 10403
imp 8326 2314
imp 10405 89
imp 10406 89
all 10407
imp 10408 89
imp 10409 89
all 10410
imp 10411 89
imp 10412 2341
imp 10413 89
imp 10414 89
imp 702 10415
imp 10416 89
imp 10417 89
all 10418
imp 10419 89
imp 10420 89
all 10421
imp 10422 89
imp 8269 10423
all 10424
imp 10425 89
imp 2230 10426
imp 10427 89
imp 10428 89
imp 2164 10429
imp 10430 89
imp 10431 89
all 10432
imp 10433 89
imp 10434 89
all 10435
imp 10436 89
imp 1482 2099
all 10438
all 10439
imp 8295 89
imp 10440 10441
imp 10442 89
imp 10443 89
imp 266 10444
imp 10445 89
imp 10446 89
all 10447
imp 10448 89
imp 10449 89
all 10450
imp 10451 89
imp 1482 3086
all 10453
all 10454
= 3091 1488
imp 10456 89
all 10457
imp 10458 89
+ 1493 247
= 17 10460
imp 10461 89
all 10462
imp 10463 89
imp 10464 89
imp 10459 10465
imp 10466 89
imp 10467 89
imp 10455 10468
imp 10469 89
imp 10470 89
imp 266 10471
imp 10472 89
imp 10473 89
all 10474
imp 10475 89
imp 10476 89
all 10477
imp 10478 89
imp 10452 10479
imp 10437 10480
all 10481
all 10482
mp 3121 3748 3748
spec 3120 248 10484
spec 10483 267 10485
spec 10404 5 10486
spec 10354 17 10487
mp 8095 10488 3748
mp 6468 10489 3748
mp 9781 10303 10490
mp 9735 10491 3748
subst 5229 5232 5227 9680 10492
mp 5228 3748 10493
intro 10494
gen 10495
mp 4477 5226 10496
intro 10497
dne 10498
mp 4229 3748 10499
intro 10500
gen 10501
mp 4005 4227 10502
intro 10503
dne 10504
mp 3953 3748 10505
intro 10506
gen 10507
mp 3932 3951 10508
intro 10509
dne 10510
mp 3900 3748 10511
intro 10512
gen 10513
mp 3867 3899 10514
intro 10515
dne 10516
mp 3850 3748 10517
intro 10518
gen 10519
mp 3778 3849 10520
intro 10521
dne 10522
intro 10523
mp 3719 3748 3748
intro 10525
intro 10526
mp 3727 3748 10527
intro 10528
dne 10529
= 311 351
imp 10531 89
all 10532
imp 10533 89
= 2175 310
imp 10535 89
all 10536
imp 10537 89
= 1114 390
imp 10539 89
all 10540
imp 10541 89
= 6610 5
imp 10543 89
all 10544
imp 10545 89
= 1114 5
imp 10547 89
all 10548
imp 10549 89
imp 10546 10550
imp 10542 10551
= 3720 17
imp 10553 89
all 10554
imp 10555 89
= 3720 5
imp 10557 89
all 10558
imp 10559 89
imp 108 10560
imp 10556 10561
all 10562
spec 125 127 3748
spec 10563 349 10564
spec 10552 389 10565
spec 102 127 3748
mp 10538 10566 10567
mp 10534 10568 3748
mp 3717 10530 10569
mp 3718 10524 10570
mp 3751 3748 10571
intro 10572
gen 10573
mp 3730 3750 10574
intro 10575
dne 10576
intro 10577
intro 10578
intro 10579
intro 10580
gen 10581
gen 10582
gen 10583
gen 10584
gen 10585
gen 10586
gen 10587
gen 10588
intro 10589
intro 10590
intro 10591
intro 10592
intro 10593
intro 10594
intro 10595
intro 3748
mp 3713 10596 10597
intro 10598
mp 3459 10599 10597
intro 10600
mp 3122 10601 10597
intro 10602
mp 3026 10603 10597
intro 10604
mp 2707 10605 10597
intro 10606
mp 2373 10607 10597
intro 10608
imp 2116 1367
imp 10610 89
imp 10611 89
imp 266 10612
imp 10613 89
imp 10614 89
all 10615
imp 10616 89
imp 10617 89
all 10618
imp 10619 89
imp 10620 89
all 10621
imp 10622 89
imp 2150 10623
all 10624
* 5 389
s 10626
+ 10627 1
= 10628 292
imp 10629 89
all 10630
imp 10631 89
+ 297 10626
= 127 10633
imp 10634 89
all 10635
imp 10636 89
imp 10637 89
imp 10632 10638
imp 10639 89
imp 286 10640
imp 454 10641
all 10642
all 10643
imp 10644 1340
imp 10645 89
imp 10646 89
imp 266 10647
imp 10648 89
imp 10649 89
all 10650
imp 10651 89
imp 10652 89
all 10653
imp 10654 89
imp 10655 89
all 10656
imp 10657 89
ind 2150
spec 10656 51 3748
spec 2082 1 3748
mp 2082 10660 10661
intro 10662
mp 10658 10659 10663
= 169 352
imp 10665 89
all 10666
imp 10667 89
* 5 312
s 10669
+ 10670 1
= 10671 292
imp 10672 89
all 10673
imp 10674 89
+ 297 10669
= 127 10676
imp 10677 89
all 10678
imp 10679 89
imp 10680 89
imp 10675 10681
imp 10682 89
imp 286 10683
imp 10668 10684
all 10685
all 10686
* 1653 5
s 10688
= 388 10689
imp 10690 89
all 10691
imp 10692 89
* 1 10689
+ 10694 112
= 17 10695
imp 10696 89
all 10697
imp 10698 89
imp 10699 89
imp 10693 10700
imp 10701 89
imp 10702 89
imp 10687 10703
imp 10704 89
imp 10705 89
imp 266 10706
imp 10707 89
imp 10708 89
all 10709
imp 10710 89
imp 10711 89
all 10712
imp 10713 89
imp 10714 89
all 10715
imp 10716 89
spec 10715 9574 3748
imp 1382 10684
all 10719
all 10720
imp 10721 1401
imp 10722 89
imp 10723 89
imp 266 10724
imp 10725 89
imp 10726 89
all 10727
imp 10728 89
imp 10729 89
all 10730
imp 10731 89
* 112 389
s 10733
+ 10734 1
= 10735 10689
imp 10736 89
all 10737
imp 10738 89
+ 10694 10733
= 17 10740
imp 10741 89
all 10742
imp 10743 89
imp 10744 89
imp 10739 10745
imp 10746 89
imp 10747 89
imp 10687 10748
imp 10749 89
imp 10750 89
imp 266 10751
imp 10752 89
imp 10753 89
all 10754
imp 10755 89
imp 10756 89
all 10757
imp 10758 89
imp 10732 10759
* 5 341
s 10761
+ 10762 1
= 10763 292
imp 10764 89
all 10765
imp 10766 89
+ 297 10761
= 127 10768
imp 10769 89
all 10770
imp 10771 89
imp 10772 89
imp 10767 10773
imp 10774 89
imp 286 10775
imp 910 10776
all 10777
all 10778
imp 10779 986
imp 10780 89
imp 10781 89
imp 266 10782
imp 10783 89
imp 10784 89
all 10785
imp 10786 89
imp 10787 89
all 10788
imp 10789 89
imp 1001 10776
all 10791
all 10792
* 112 351
s 10794
+ 10795 1
= 10796 1010
imp 10797 89
all 10798
imp 10799 89
+ 1015 10794
= 17 10801
imp 10802 89
all 10803
imp 10804 89
imp 10805 89
imp 10800 10806
imp 10807 89
imp 10808 89
imp 10793 10809
imp 10810 89
imp 10811 89
imp 266 10812
imp 10813 89
imp 10814 89
all 10815
imp 10816 89
imp 10817 89
all 10818
imp 10819 89
imp 10790 10820
all 10821
spec 2146 17 3748
spec 10822 5 10823
spec 10760 1 10824
mp 2113 10825 3748
mp 2143 10718 10826
intro 10827
mp 10717 3748 10828
intro 10829
gen 10830
mp 2149 3748 10831
intro 10832
dne 10833
intro 10834
gen 10835
mp 10625 10664 10836
gen 10837
mp 2152 10609 10838
intro 10839
* 127 389
s 10841
+ 10842 1
= 10843 10689
imp 10844 89
all 10845
imp 10846 89
+ 10694 10841
= 17 10848
imp 10849 89
all 10850
imp 10851 89
imp 10852 89
imp 10847 10853
imp 10854 89
imp 10855 89
imp 10687 10856
imp 10857 89
imp 10858 89
imp 266 10859
imp 10860 89
imp 10861 89
all 10862
imp 10863 89
imp 10864 89
all 10865
imp 10866 89
= 169 313
imp 10868 89
all 10869
imp 10870 89
imp 10871 10776
all 10872
all 10873
* 248 351
s 10875
+ 10876 1
s 390
* 10878 5
s 10879
= 10877 10880
imp 10881 89
all 10882
imp 10883 89
* 1 10880
+ 10885 10875
= 17 10886
imp 10887 89
all 10888
imp 10889 89
imp 10890 89
imp 10884 10891
imp 10892 89
imp 10893 89
imp 10874 10894
imp 10895 89
imp 10896 89
imp 266 10897
imp 10898 89
imp 10899 89
all 10900
imp 10901 89
imp 10902 89
all 10903
imp 10904 89
= 7 614
imp 10906 89
all 10907
imp 10908 89
* 1 614
+ 10910 5
= 389 10911
imp 10912 89
all 10913
imp 10914 89
imp 10915 89
imp 10909 10916
imp 10917 89
imp 10918 286
imp 10871 10919
all 10920
all 10921
imp 10922 89
imp 10893 10923
imp 10924 89
imp 10925 89
all 10926
imp 10927 89
imp 10928 89
all 10929
s 352
* 10931 5
s 10932
= 388 10933
imp 10934 89
all 10935
imp 10936 89
* 1 10933
+ 10938 112
= 17 10939
imp 10940 89
all 10941
imp 10942 89
imp 10943 89
imp 10937 10944
imp 10945 89
= 169 1053
imp 10947 89
all 10948
imp 10949 89
imp 759 286
imp 10950 10951
all 10952
all 10953
imp 10954 89
imp 10946 10955
imp 10956 89
imp 10957 89
all 10958
imp 10959 89
imp 10960 89
all 10961
imp 10962 89
= 341 918
imp 10964 89
all 10965
imp 10966 89
imp 10967 89
imp 916 10968
imp 10969 89
imp 10970 286
imp 910 10971
all 10972
all 10973
imp 10974 89
imp 906 10975
imp 10976 89
imp 10977 89
all 10978
imp 10979 89
imp 10980 89
all 10981
imp 10982 89
all 10983
all 10984
spec 941 5 3748
spec 10985 1 10986
spec 939 387 10987
spec 10963 9517 10988
* 5 267
s 10990
+ 10991 1
= 10992 292
imp 10993 89
all 10994
imp 10995 89
+ 297 10990
= 127 10997
imp 10998 89
all 10999
imp 11000 89
imp 11001 89
imp 10996 11002
imp 11003 89
imp 286 11004
imp 10950 11005
all 11006
all 11007
* 389 312
s 11009
+ 11010 1
= 11011 10933
imp 11012 89
all 11013
imp 11014 89
+ 10938 11009
= 17 11016
imp 11017 89
all 11018
imp 11019 89
imp 11020 89
imp 11015 11021
imp 11022 89
imp 11023 89
imp 11008 11024
imp 11025 89
imp 11026 89
imp 266 11027
imp 11028 89
imp 11029 89
all 11030
imp 11031 89
imp 11032 89
all 11033
imp 11034 89
= 169 1521
imp 11036 89
all 11037
imp 11038 89
imp 11039 2807
all 11040
all 11041
* 351 341
s 11043
+ 11044 1
s 313
* 11046 5
s 11047
= 11045 11048
imp 11049 89
all 11050
imp 11051 89
* 1 11048
+ 11053 11043
= 17 11054
imp 11055 89
all 11056
imp 11057 89
imp 11058 89
imp 11052 11059
imp 11060 89
imp 11061 89
imp 11042 11062
imp 11063 89
imp 11064 89
imp 266 11065
imp 11066 89
imp 11067 89
all 11068
imp 11069 89
imp 11070 89
all 11071
imp 11072 89
= 112 259
imp 11074 89
all 11075
imp 11076 89
imp 11077 89
imp 257 11078
imp 11079 89
= 248 279
imp 11081 89
all 11082
imp 11083 89
imp 11084 89
imp 277 11085
imp 11086 89
= 248 10997
imp 11088 89
all 11089
imp 11090 89
imp 11091 89
imp 10996 11092
imp 11093 89
imp 11087 11094
imp 10950 11095
all 11096
all 11097
= 112 11016
imp 11099 89
all 11100
imp 11101 89
imp 11102 89
imp 11015 11103
imp 11104 89
imp 11105 89
imp 11098 11106
imp 11107 89
imp 11108 89
imp 11080 11109
imp 11110 89
imp 11111 89
all 11112
imp 11113 89
spec 11071 5 3748
spec 11112 1 3748
* 51 112
s 11117
= 251 11118
imp 11119 89
all 11120
imp 11121 89
* 1 11118
+ 11123 51
= 127 11124
imp 11125 89
all 11126
imp 11127 89
imp 11128 89
imp 11122 11129
imp 11130 89
= 470 390
imp 11132 89
all 11133
imp 11134 89
= 470 352
imp 11136 89
all 11137
imp 11138 89
* 51 127
s 11140
= 7 11141
imp 11142 89
all 11143
imp 11144 89
* 1 11141
+ 11146 5
= 248 11147
imp 11148 89
all 11149
imp 11150 89
imp 11151 89
imp 11145 11152
imp 11153 89
* 51 17
s 11155
= 7 11156
imp 11157 89
all 11158
imp 11159 89
* 1 11156
+ 11161 5
= 112 11162
imp 11163 89
all 11164
imp 11165 89
imp 11166 89
imp 11160 11167
imp 11168 89
imp 11154 11169
imp 11139 11170
spec 10921 0 3748
spec 11171 51 11172
spec 474 248 3748
mp 11135 11173 11174
mp 11131 11175 3748
mp 266 3748 11176
= 5 351
imp 11178 89
* 290 248
s 11180
= 10763 11181
imp 11182 89
all 11183
imp 11184 89
* 1 11181
+ 11186 10761
= 389 11187
imp 11188 89
all 11189
imp 11190 89
imp 11191 89
imp 11185 11192
imp 11193 89
+ 290 1
= 11195 313
imp 11196 89
all 11197
imp 11198 89
+ 2325 1
= 11200 1053
imp 11201 89
all 11202
imp 11203 89
* 2325 389
s 11205
= 7 11206
imp 11207 89
all 11208
imp 11209 89
* 1 11206
+ 11211 5
= 351 11212
imp 11213 89
all 11214
imp 11215 89
imp 11216 89
imp 11210 11217
imp 11218 89
= 7 2327
imp 11220 89
all 11221
imp 11222 89
+ 2332 5
= 248 11224
imp 11225 89
all 11226
imp 11227 89
imp 11228 89
imp 11223 11229
imp 11230 89
imp 11219 11231
imp 11204 11232
* 1 312
imp 925 10918
imp 11039 11235
all 11236
spec 11237 6 3748
spec 11233 11234 11238
= 388 5
imp 11240 89
all 11241
imp 11242 89
= 11200 6
imp 11244 89
all 11245
imp 11246 89
imp 11243 11247
spec 175 6 3748
spec 11248 351 11249
mp 383 11250 3748
mp 11199 11239 11251
= 388 341
imp 11253 89
all 11254
imp 11255 89
* 387 389
s 11257
= 7 11258
imp 11259 89
all 11260
imp 11261 89
* 1 11258
+ 11263 5
= 351 11264
imp 11265 89
all 11266
imp 11267 89
imp 11268 89
imp 11262 11269
imp 11270 89
= 10992 11206
imp 11272 89
all 11273
imp 11274 89
+ 11211 10990
= 351 11276
imp 11277 89
all 11278
imp 11279 89
imp 11280 89
imp 11275 11281
imp 11282 89
imp 11271 11283
imp 11256 11284
* 290 351
s 11286
= 2794 11287
imp 11288 89
all 11289
imp 11290 89
* 1 11287
+ 11292 2792
= 312 11293
imp 11294 89
all 11295
imp 11296 89
imp 11297 89
imp 11291 11298
imp 11299 89
imp 925 11300
imp 271 11301
all 11302
spec 11303 5 3748
spec 11285 1 11304
mp 383 11305 3748
all 11237
imp 1927 958
all 11308
all 11309
= 388 1053
imp 11311 89
all 11312
imp 11313 89
imp 852 11271
imp 11314 11315
imp 11310 11316
* 168 341
s 11318
= 7 11319
imp 11320 89
all 11321
imp 11322 89
* 1 11319
+ 11324 5
= 267 11325
imp 11326 89
all 11327
imp 11328 89
imp 11329 89
imp 11323 11330
imp 11331 89
imp 11332 925
imp 1593 11333
all 11334
all 11335
imp 10918 925
imp 11039 11337
imp 11336 11338
all 11339
* 168 267
s 11341
= 7 11342
imp 11343 89
all 11344
imp 11345 89
* 1 11342
+ 11347 5
= 1045 11348
imp 11349 89
all 11350
imp 11351 89
imp 11352 89
imp 11346 11353
imp 11354 89
imp 11355 957
imp 744 11356
all 11357
all 11358
imp 759 957
imp 965 11360
imp 11359 11361
all 11362
all 11363
= 267 752
imp 11365 89
all 11366
imp 11367 89
imp 11368 89
imp 750 11369
imp 11370 89
imp 3882 11371
imp 744 11372
all 11373
all 11374
= 312 871
imp 11376 89
all 11377
imp 11378 89
imp 11379 89
imp 869 11380
imp 11381 89
imp 11382 11332
imp 965 11383
imp 11375 11384
all 11385
all 11386
all 11387
* 168 1166
s 11389
= 7 11390
imp 11391 89
all 11392
imp 11393 89
* 1 11390
+ 11395 5
= 1129 11396
imp 11397 89
all 11398
imp 11399 89
imp 11400 89
imp 11394 11401
imp 11402 89
imp 11403 759
imp 744 11404
all 11405
all 11406
imp 972 11355
imp 965 11408
imp 11407 11409
all 11410
all 11411
all 11412
all 11413
= 1158 950
imp 11415 89
all 11416
imp 11417 89
imp 11418 89
imp 948 11419
imp 11420 89
imp 11421 759
imp 744 11422
all 11423
all 11424
= 1166 752
imp 11426 89
all 11427
imp 11428 89
imp 11429 89
imp 750 11430
imp 11431 89
imp 972 11432
imp 965 11433
imp 11425 11434
all 11435
all 11436
all 11437
all 11438
all 11439
spec 981 248 3748
spec 11440 127 11441
spec 11414 112 11442
spec 11388 17 11443
spec 11364 352 11444
spec 11340 5 11445
spec 11317 1 11446
mp 11307 11447 3748
mp 10871 11448 3748
mp 286 11449 3748
mp 10918 11306 11450
mp 11194 11252 11451
intro 11452
= 17 1
imp 11454 89
imp 11455 11243
imp 121 11456
spec 210 5 3748
spec 11457 351 11458
= 388 6
imp 11460 89
all 11461
imp 11462 89
imp 11463 121
spec 506 5 3748
spec 11464 351 11465
mp 10871 11466 3748
mp 3734 11459 11467
mp 11179 11468 3748
mp 383 11453 11469
mp 10775 3748 11470
intro 11471
* 17 267
s 11473
+ 11474 1
s 6
* 11476 127
s 11477
= 11475 11478
imp 11479 89
all 11480
imp 11481 89
* 1 11478
+ 11483 11473
= 248 11484
imp 11485 89
all 11486
imp 11487 89
imp 11488 89
imp 11482 11489
imp 11490 89
= 1 17
refl 5
law 11493
subst 11492 5 351 3748 11494
* 1931 127
s 11496
= 10992 11497
imp 11498 89
all 11499
imp 11500 89
* 1 11497
+ 11502 10990
= 248 11503
imp 11504 89
all 11505
imp 11506 89
imp 11507 89
imp 11501 11508
imp 11509 89
* 313 112
s 11511
= 7 11512
imp 11513 89
all 11514
imp 11515 89
* 1 11512
+ 11517 5
= 127 11518
imp 11519 89
all 11520
imp 11521 89
imp 11522 89
imp 11516 11523
imp 11524 89
= 1107 11512
imp 11526 89
all 11527
imp 11528 89
+ 11517 351
= 127 11530
imp 11531 89
all 11532
imp 11533 89
imp 11534 89
imp 11529 11535
imp 11536 89
* 1053 127
s 11538
= 2722 11539
imp 11540 89
all 11541
imp 11542 89
* 1 11539
+ 11544 312
= 248 11545
imp 11546 89
all 11547
imp 11548 89
imp 11549 89
imp 11543 11550
imp 11551 89
= 7 11539
imp 11553 89
all 11554
imp 11555 89
+ 11544 5
= 248 11557
imp 11558 89
all 11559
imp 11560 89
imp 11561 89
imp 11556 11562
imp 11563 89
imp 11564 5344
imp 11552 11565
* 1521 248
s 11567
= 169 11568
imp 11569 89
all 11570
imp 11571 89
* 1 11568
+ 11573 17
= 389 11574
imp 11575 89
all 11576
imp 11577 89
imp 11578 89
imp 11572 11579
imp 11580 89
= 7 11568
imp 11582 89
all 11583
imp 11584 89
+ 11573 5
= 389 11586
imp 11587 89
all 11588
imp 11589 89
imp 11590 89
imp 11585 11591
imp 11592 89
imp 11593 104
imp 11581 11594
all 11595
= 169 11258
imp 11597 89
all 11598
imp 11599 89
+ 11263 17
= 351 11601
imp 11602 89
all 11603
imp 11604 89
imp 11605 89
imp 11600 11606
imp 11607 89
imp 11271 104
imp 11608 11609
all 11610
all 11611
= 312 695
imp 11613 89
all 11614
imp 11615 89
imp 11616 89
imp 693 11617
imp 11618 89
= 312 845
imp 11620 89
all 11621
imp 11622 89
imp 11623 89
imp 844 11624
imp 11625 89
imp 11626 104
imp 11619 11627
all 11628
all 11629
all 11630
spec 858 112 3748
spec 11631 17 11632
spec 11612 351 11633
spec 11596 389 11634
spec 11566 1 11635
* 313 248
s 11637
= 1107 11638
imp 11639 89
all 11640
imp 11641 89
* 1 11638
+ 11643 351
= 389 11644
imp 11645 89
all 11646
imp 11647 89
imp 11648 89
imp 11642 11649
imp 11650 89
= 2722 313
imp 11652 89
all 11653
imp 11654 89
= 3779 1053
imp 11656 89
all 11657
imp 11658 89
* 1053 389
s 11660
= 7 11661
imp 11662 89
all 11663
imp 11664 89
* 1 11661
+ 11666 5
= 351 11667
imp 11668 89
all 11669
imp 11670 89
imp 11671 89
imp 11665 11672
imp 11673 89
imp 11674 11564
imp 11659 11675
spec 11237 351 3748
spec 11676 389 11677
spec 92 352 3748
mp 11655 11678 11679
mp 11651 11680 3748
mp 11537 11636 11681
= 169 658
imp 11683 89
all 11684
imp 11685 89
* 1 658
+ 11687 17
= 248 11688
imp 11689 89
all 11690
imp 11691 89
imp 11692 89
imp 11686 11693
imp 11694 89
subst 11695 5 351 3748 3748
mp 11525 11682 11696
subst 11510 389 1 11697 3748
subst 11491 351 5 11495 11698
mp 10775 3748 11699
intro 11700
mp 11179 11472 11701
intro 11702
dne 11703
intro 11704
intro 11705
gen 11706
gen 11707
mp 10874 3748 11708
mp 10893 11709 3748
intro 11710
mp 10896 11177 11711
intro 11712
mp 10899 11116 11713
intro 11714
mp 11114 11115 11715
intro 11716
intro 11717
mp 10922 3748 3748
intro 11719
intro 11720
mp 10924 3748 11721
intro 11722
dne 11723
mp 10922 11718 11724
intro 11725
mp 10893 3748 3748
intro 11727
intro 11728
mp 10924 3748 11729
intro 11730
dne 11731
mp 10893 11726 11732
intro 11733
mp 10925 11734 3748
mp 11073 3748 11735
intro 11736
gen 11737
mp 10927 3748 11738
intro 11739
dne 11740
mp 11035 3748 11741
intro 11742
gen 11743
mp 10930 10989 11744
intro 11745
dne 11746
intro 11747
mp 906 3748 3748
intro 11749
intro 11750
mp 2103 3748 11751
intro 11752
dne 11753
mp 906 11748 11754
intro 11755
mp 2102 3748 3748
intro 11757
intro 11758
mp 2103 3748 11759
intro 11760
dne 11761
mp 2102 11756 11762
intro 11763
mp 2104 3748 3748
intro 11765
intro 11766
mp 2106 3748 11767
intro 11768
dne 11769
mp 2104 11764 11770
intro 11771
mp 266 3748 3748
intro 11773
intro 11774
mp 2106 3748 11775
intro 11776
dne 11777
mp 266 11772 11778
intro 11779
mp 2107 11780 3748
mp 10905 3748 11781
intro 11782
gen 11783
mp 2109 3748 11784
intro 11785
dne 11786
mp 10867 3748 11787
intro 11788
gen 11789
mp 2112 3748 11790
intro 11791
dne 11792
intro 11793
gen 11794
gen 11795
gen 11796
mp 2147 10840 11797
intro 11798
= 51 259
imp 11800 89
all 11801
imp 11802 89
imp 11803 89
imp 257 11804
imp 11805 89
= 51 279
imp 11807 89
all 11808
imp 11809 89
imp 11810 89
imp 277 11811
imp 11812 89
s 9510
+ 11814 1
= 11815 292
imp 11816 89
all 11817
imp 11818 89
+ 297 9510
= 51 11820
imp 11821 89
all 11822
imp 11823 89
imp 11824 89
imp 11819 11825
imp 11826 89
imp 11813 11827
imp 454 11828
all 11829
all 11830
imp 11806 89
imp 11831 11832
imp 11833 89
imp 11834 89
imp 11806 11835
imp 11836 89
imp 11837 89
all 11838
imp 11839 89
spec 2080 51 3748
* 51 51
s 11842
= 251 11843
imp 11844 89
all 11845
imp 11846 89
* 1 11843
+ 11848 51
= 51 11849
imp 11850 89
all 11851
imp 11852 89
imp 11853 89
imp 11847 11854
imp 11855 89
* 168 51
s 11857
= 7 11858
imp 11859 89
all 11860
imp 11861 89
* 1 11858
+ 11863 5
= 51 11864
imp 11865 89
all 11866
imp 11867 89
imp 11868 89
imp 11862 11869
imp 11870 89
s 9515
+ 11872 1
* 290 51
s 11874
= 11873 11875
imp 11876 89
all 11877
imp 11878 89
* 1 11875
+ 11880 9515
= 51 11881
imp 11882 89
all 11883
imp 11884 89
imp 11885 89
imp 11879 11886
imp 11887 89
imp 11871 11888
imp 454 11889
all 11890
all 11891
imp 11856 89
imp 11892 11893
imp 11894 89
imp 11895 89
imp 11856 11896
imp 11897 89
spec 11838 51 3748
+ 250 0
= 11900 11843
spec 11845 0 3748
= 11900 1
+ 51 51
= 1 11843
= 11843 1
= 1 11904
= 11904 1
+ 51 0
s 11909
= 11910 193
add0 51
law 11912
refl 11910
law 11914
subst 11911 11909 51 11913 11915
addS 51 0
law 11917
subst 11908 11910 250 11916 11918
refl 11904
law 11920
subst 11907 11904 250 11919 11921
= 11843 193
spec 56 51 3748
refl 11843
law 11925
subst 11923 11842 51 11924 11926
subst 11906 250 11904 11922 11927
subst 11905 11843 11904 11928 11926
+ 11904 0
add0 11904
law 11931
+ 1 0
= 11900 11933
refl 11900
law 11935
subst 11934 250 11904 11922 11936
subst 11903 11930 11904 11932 11937
subst 11903 11904 11843 11929 11938
mp 11901 11902 11939
intro 11940
mp 11847 3748 11941
* 0 11843
+ 11943 51
= 51 11944
spec 11851 0 3748
= 1 11944
= 11944 1
+ 0 51
spec 3 51 3748
+ 1 51
= 11944 11951
= 11943 1
* 0 11904
spec 49 11904 3748
= 11943 48
refl 11943
law 11957
subst 11956 11843 11904 11928 11958
subst 11953 11954 0 11955 11959
refl 11944
law 11961
subst 11952 11943 0 11960 11962
subst 11948 11949 51 11950 11963
subst 11947 11944 51 11964 11962
mp 11945 11946 11965
intro 11966
mp 11853 11942 11967
intro 11968
mp 11856 3748 11969
= 169 17
imp 11971 89
all 11972
imp 11973 89
spec 181 5 3748
= 2 17
imp 11976 89
all 11977
imp 11978 89
= 388 0
imp 11980 89
all 11981
imp 11982 89
imp 97 11243
imp 11983 11984
= 350 17
imp 11986 89
all 11987
imp 11988 89
= 350 5
imp 11990 89
all 11991
imp 11992 89
imp 108 11993
imp 11989 11994
all 11995
spec 125 6 3748
spec 11996 0 11997
spec 11985 5 11998
mp 454 11999 3748
spec 97 5 3748
mp 11979 12000 12001
mp 11974 11975 12002
intro 12003
dne 12004
intro 12005
intro 12006
gen 12007
gen 12008
mp 11892 3748 12009
mp 11856 12010 11969
intro 12011
mp 11895 11970 12012
intro 12013
mp 11898 11899 12014
intro 12015
mp 11840 11841 12016
intro 12017
gen 12018
mp 2083 11799 12019
intro 12020
= 11200 17
imp 12022 89
all 12023
imp 12024 89
imp 12025 191
= 25 387
imp 12027 89
all 12028
imp 12029 89
= 1043 390
= 311 1933
imp 12032 89
all 12033
imp 12034 89
+ 1938 248
= 17 12036
imp 12037 89
all 12038
imp 12039 89
imp 12040 89
imp 12035 12041
imp 12042 89
imp 12043 89
imp 1930 12044
imp 12045 89
imp 12046 89
imp 266 12047
imp 12048 89
imp 12049 89
all 12050
imp 12051 89
imp 12052 89
all 12053
imp 12054 89
imp 12055 1745
imp 12056 89
imp 12057 89
imp 12031 12058
imp 12059 89
imp 12060 89
all 12061
imp 12062 89
imp 12063 89
all 12064
imp 12065 89
imp 12066 89
all 12067
imp 12068 89
imp 12069 89
all 12070
imp 12071 89
imp 12030 12072
imp 12073 89
imp 12026 12074
imp 12075 89
imp 12076 89
all 12077
imp 12078 89
all 12079
imp 2051 12080
all 12081
imp 479 191
= 25 0
imp 12084 89
all 12085
imp 12086 89
= 1043 0
= 311 253
imp 12089 89
all 12090
imp 12091 89
+ 258 248
= 17 12093
imp 12094 89
all 12095
imp 12096 89
imp 12097 89
imp 12092 12098
imp 12099 89
imp 12100 89
imp 457 12101
imp 12102 89
imp 12103 89
imp 266 12104
imp 12105 89
imp 12106 89
all 12107
imp 12108 89
imp 12109 89
all 12110
imp 12111 89
imp 12112 1745
imp 12113 89
imp 12114 89
imp 12088 12115
imp 12116 89
imp 12117 89
all 12118
imp 12119 89
imp 12120 89
all 12121
imp 12122 89
imp 12123 89
all 12124
imp 12125 89
imp 12126 89
all 12127
imp 12128 89
imp 12087 12129
imp 12130 89
imp 12083 12131
imp 12132 89
imp 12133 89
all 12134
imp 12135 89
all 12136
ind 2051
imp 483 245
imp 216 89
all 12140
imp 12141 89
= 247 0
imp 12112 426
imp 12144 89
imp 12145 89
imp 12143 12146
imp 12147 89
imp 12148 89
all 12149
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
imp 12142 12160
imp 12161 89
imp 12139 12162
imp 12163 89
spec 12134 0 3748
imp 483 12164
spec 449 0 3748
spec 12166 1 12167
= 0 1
imp 12169 89
imp 12170 483
imp 97 12171
spec 210 0 3748
spec 12172 1 12173
spec 97 1 3748
mp 97 12174 12175
refl 0
law 12177
subst 191 0 1 3748 12178
mp 191 3748 12179
intro 12180
mp 12170 12176 12181
mp 483 12168 12182
mp 12164 12165 12183
intro 12184
mp 12136 3748 12185
intro 12186
imp 483 1241
imp 12112 1890
imp 12189 89
imp 12190 89
imp 12143 12191
imp 12192 89
imp 12193 89
all 12194
imp 12195 89
imp 12196 89
all 12197
imp 12198 89
imp 12199 89
all 12200
imp 12201 89
imp 12202 89
all 12203
imp 12204 89
imp 12142 12205
imp 12206 89
imp 12188 12207
imp 12208 89
spec 12134 51 3748
subst 5247 1 0 3748 6364
spec 1322 0 3748
subst 12209 0 1 12211 12212
mp 12209 12210 12213
intro 12214
mp 12136 3748 12215
intro 12216
mp 192 12187 12217
intro 12218
dne 12219
gen 12220
mp 12137 12138 12221
spec 198 1 3748
mp 192 12223 3748
= 1983 112
imp 12225 89
all 12226
imp 12227 89
imp 12228 191
= 113 349
imp 12230 89
all 12231
imp 12232 89
= 1781 352
imp 2017 1858
imp 12235 89
imp 12236 89
imp 12234 12237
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
imp 12248 89
all 12249
imp 12250 89
imp 12233 12251
imp 12252 89
imp 12229 12253
imp 12254 89
imp 12255 89
all 12256
imp 12257 89
imp 11989 191
= 25 127
imp 12260 89
all 12261
imp 12262 89
= 1043 351
imp 1806 1745
imp 12265 89
imp 12266 89
imp 12264 12267
imp 12268 89
imp 12269 89
all 12270
imp 12271 89
imp 12272 89
all 12273
imp 12274 89
imp 12275 89
all 12276
imp 12277 89
imp 12278 89
all 12279
imp 12280 89
imp 12263 12281
imp 12282 89
imp 12259 12283
imp 12284 89
imp 12285 89
all 12286
= 311 17
imp 12288 89
all 12289
imp 12290 89
imp 12291 191
= 25 248
imp 12293 89
all 12294
imp 12295 89
= 1043 312
imp 1513 1745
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
imp 12296 12314
imp 12315 89
imp 12292 12316
imp 12317 89
imp 12318 89
all 12319
imp 12320 89
spec 12321 1 3748
= 1654 127
imp 12323 89
all 12324
imp 12325 89
imp 12326 191
= 128 310
imp 12328 89
all 12329
imp 12330 89
= 1477 313
imp 1548 1628
imp 12333 89
imp 12334 89
imp 1695 12335
imp 12336 89
imp 12337 89
imp 12332 12338
imp 12339 89
imp 12340 89
all 12341
imp 12342 89
imp 12343 89
all 12344
imp 12345 89
imp 12346 89
all 12347
imp 12348 89
imp 12349 89
all 12350
imp 12351 89
imp 12331 12352
imp 12353 89
imp 12327 12354
imp 12355 89
imp 12356 89
all 12357
imp 12358 89
= 311 387
imp 12360 89
all 12361
imp 12362 89
imp 12363 191
= 388 248
imp 12365 89
all 12366
imp 12367 89
= 1922 312
imp 1513 1961
imp 12370 89
imp 12371 89
imp 12369 12372
imp 12373 89
imp 12374 89
all 12375
imp 12376 89
imp 12377 89
all 12378
imp 12379 89
imp 12380 89
all 12381
imp 12382 89
imp 12383 89
all 12384
imp 12385 89
imp 12368 12386
imp 12387 89
imp 12364 12388
imp 12389 89
imp 12390 89
all 12391
= 6610 17
imp 12393 89
all 12394
imp 12395 89
imp 12396 191
= 25 389
imp 12398 89
all 12399
imp 12400 89
= 1043 341
= 311 1169
imp 12403 89
all 12404
imp 12405 89
+ 1174 248
= 17 12407
imp 12408 89
all 12409
imp 12410 89
imp 12411 89
imp 12406 12412
imp 12413 89
imp 12414 89
imp 1165 12415
imp 12416 89
imp 12417 89
imp 266 12418
imp 12419 89
imp 12420 89
all 12421
imp 12422 89
imp 12423 89
all 12424
imp 12425 89
imp 12426 1745
imp 12427 89
imp 12428 89
imp 12402 12429
imp 12430 89
imp 12431 89
all 12432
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
imp 12401 12443
imp 12444 89
imp 12397 12445
imp 12446 89
imp 12447 89
all 12448
imp 12449 89
spec 12450 6 3748
+ 10878 1
= 12452 248
imp 12453 89
all 12454
imp 12455 89
imp 12456 191
= 2175 390
imp 12458 89
all 12459
imp 12460 89
= 2180 1053
= 169 2531
imp 12463 89
all 12464
imp 12465 89
imp 12466 306
all 12467
all 12468
s 1167
* 12470 5
s 12471
= 311 12472
imp 12473 89
all 12474
imp 12475 89
* 1 12472
+ 12477 248
= 17 12478
imp 12479 89
all 12480
imp 12481 89
imp 12482 89
imp 12476 12483
imp 12484 89
imp 12485 89
imp 12469 12486
imp 12487 89
imp 12488 89
imp 266 12489
imp 12490 89
imp 12491 89
all 12492
imp 12493 89
imp 12494 89
all 12495
imp 12496 89
imp 2242 1628
imp 12498 89
imp 12499 89
imp 12497 12500
imp 12501 89
imp 12502 89
imp 12462 12503
imp 12504 89
imp 12505 89
all 12506
imp 12507 89
imp 12508 89
all 12509
imp 12510 89
imp 12511 89
all 12512
imp 12513 89
imp 12514 89
all 12515
imp 12516 89
imp 12461 12517
imp 12518 89
imp 12457 12519
imp 12520 89
imp 12521 89
all 12522
imp 12523 89
imp 12326 216
imp 1548 1702
imp 12526 89
imp 12527 89
imp 1695 12528
imp 12529 89
imp 12530 89
imp 12332 12531
imp 12532 89
imp 12533 89
all 12534
imp 12535 89
imp 12536 89
all 12537
imp 12538 89
imp 12539 89
all 12540
imp 12541 89
imp 12542 89
all 12543
imp 12544 89
imp 12331 12545
imp 12546 89
imp 12525 12547
imp 12548 89
spec 12522 8 3748
= 12452 5
imp 12551 89
all 12552
imp 12553 89
= 18 0
imp 12554 12555
= 8 390
imp 12557 89
all 12558
imp 12559 89
= 247 1053
+ 389 248
* 59 12562
= 12563 17
imp 12564 89
imp 417 12565
imp 12566 89
imp 12567 89
imp 379 12568
imp 12569 89
imp 12570 89
imp 12497 12571
imp 12572 89
imp 12573 89
imp 12561 12574
imp 12575 89
imp 12576 89
all 12577
imp 12578 89
imp 12579 89
all 12580
imp 12581 89
imp 12582 89
all 12583
imp 12584 89
imp 12585 89
all 12586
imp 12587 89
imp 12560 12588
imp 12589 89
imp 12556 12590
imp 12591 89
= 1 127
refl 112
law 12594
subst 12593 112 168 3748 12595
= 311 112
imp 12597 89
all 12598
imp 12599 89
imp 12600 1471
= 113 248
imp 12602 89
all 12603
imp 12604 89
= 1781 312
imp 1513 1833
imp 12607 89
imp 12608 89
imp 12606 12609
imp 12610 89
imp 12611 89
all 12612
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
imp 12605 12623
imp 12624 89
imp 12601 12625
imp 12626 89
= 6610 127
imp 12628 89
all 12629
imp 12630 89
imp 12631 2515
imp 3718 89
all 12633
imp 12634 89
= 1477 341
imp 1548 2564
imp 12637 89
imp 12638 89
imp 12426 12639
imp 12640 89
imp 12641 89
imp 12636 12642
imp 12643 89
imp 12644 89
all 12645
imp 12646 89
imp 12647 89
all 12648
imp 12649 89
imp 12650 89
all 12651
imp 12652 89
imp 12653 89
all 12654
imp 12655 89
imp 12635 12656
imp 12657 89
imp 12632 12658
imp 12659 89
= 6610 349
imp 12661 89
all 12662
imp 12663 89
imp 12664 191
= 350 389
imp 12666 89
all 12667
imp 12668 89
= 1588 341
imp 12426 1631
imp 12671 89
imp 12672 89
imp 12670 12673
imp 12674 89
imp 12675 89
all 12676
imp 12677 89
imp 12678 89
all 12679
imp 12680 89
imp 12681 89
all 12682
imp 12683 89
imp 12684 89
all 12685
imp 12686 89
imp 12669 12687
imp 12688 89
imp 12665 12689
imp 12690 89
= 12452 349
imp 12692 89
all 12693
imp 12694 89
imp 12695 12084
= 350 390
imp 12697 89
all 12698
imp 12699 89
= 1588 1053
* 59 3952
= 12702 17
imp 12703 89
imp 417 12704
imp 12705 89
imp 12706 89
imp 1624 12707
imp 12708 89
imp 12709 89
imp 12497 12710
imp 12711 89
imp 12712 89
imp 12701 12713
imp 12714 89
imp 12715 89
all 12716
imp 12717 89
imp 12718 89
all 12719
imp 12720 89
imp 12721 89
all 12722
imp 12723 89
imp 12724 89
all 12725
imp 12726 89
imp 12700 12727
imp 12728 89
imp 12696 12729
imp 12730 89
imp 12691 12731
imp 12660 12732
= 1107 248
imp 12734 89
all 12735
imp 12736 89
imp 12737 1471
= 2180 267
imp 1157 2245
imp 12740 89
imp 12741 89
imp 12739 12742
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
imp 3717 12756
imp 12757 89
imp 12738 12758
imp 12759 89
= 1107 310
imp 12761 89
all 12762
imp 12763 89
imp 12764 191
+ 313 112
= 12766 267
= 350 1670
imp 12768 89
all 12769
imp 12770 89
+ 1675 127
= 17 12772
imp 12773 89
all 12774
imp 12775 89
imp 12776 89
imp 12771 12777
imp 12778 89
imp 12779 89
imp 1667 12780
imp 12781 89
imp 12782 89
imp 266 12783
imp 12784 89
imp 12785 89
all 12786
imp 12787 89
imp 12788 89
all 12789
imp 12790 89
imp 12791 1628
imp 12792 89
imp 12793 89
imp 1157 12794
imp 12795 89
imp 12796 89
imp 12767 12797
imp 12798 89
imp 12799 89
all 12800
imp 12801 89
imp 12802 89
all 12803
imp 12804 89
imp 12805 89
all 12806
imp 12807 89
imp 12808 89
all 12809
imp 12810 89
imp 10534 12811
imp 12812 89
imp 12765 12813
imp 12814 89
+ 10931 1
= 12816 310
imp 12817 89
all 12818
imp 12819 89
imp 12820 216
= 311 352
imp 12822 89
all 12823
imp 12824 89
= 12766 1521
= 169 2397
imp 12827 89
all 12828
imp 12829 89
imp 12830 306
all 12831
all 12832
s 1130
* 12834 5
s 12835
= 311 12836
imp 12837 89
all 12838
imp 12839 89
* 1 12836
+ 12841 248
= 17 12842
imp 12843 89
all 12844
imp 12845 89
imp 12846 89
imp 12840 12847
imp 12848 89
imp 12849 89
imp 12833 12850
imp 12851 89
imp 12852 89
imp 266 12853
imp 12854 89
imp 12855 89
all 12856
imp 12857 89
imp 12858 89
all 12859
imp 12860 89
imp 12791 1702
imp 12862 89
imp 12863 89
imp 12861 12864
imp 12865 89
imp 12866 89
imp 12826 12867
imp 12868 89
imp 12869 89
all 12870
imp 12871 89
imp 12872 89
all 12873
imp 12874 89
imp 12875 89
all 12876
imp 12877 89
imp 12878 89
all 12879
imp 12880 89
imp 12825 12881
imp 12882 89
imp 12821 12883
imp 12884 89
imp 12815 12885
imp 12760 12886
all 12887
= 2722 112
imp 12889 89
all 12890
imp 12891 89
imp 12892 1471
= 113 312
imp 12894 89
all 12895
imp 12896 89
= 1781 1045
imp 2752 1833
imp 12899 89
imp 12900 89
imp 12898 12901
imp 12902 89
imp 12903 89
all 12904
imp 12905 89
imp 12906 89
all 12907
imp 12908 89
imp 12909 89
all 12910
imp 12911 89
imp 12912 89
all 12913
imp 12914 89
imp 12897 12915
imp 12916 89
imp 12893 12917
imp 12918 89
= 2722 387
imp 12920 89
all 12921
imp 12922 89
imp 12923 191
= 388 312
imp 12925 89
all 12926
imp 12927 89
= 1922 1045
imp 2752 1961
imp 12930 89
imp 12931 89
imp 12929 12932
imp 12933 89
imp 12934 89
all 12935
imp 12936 89
imp 12937 89
all 12938
imp 12939 89
imp 12940 89
all 12941
imp 12942 89
imp 12943 89
all 12944
imp 12945 89
imp 12928 12946
imp 12947 89
imp 12924 12948
imp 12949 89
+ 11046 1
= 12951 387
imp 12952 89
all 12953
imp 12954 89
imp 12955 216
= 388 313
imp 12957 89
all 12958
imp 12959 89
= 1922 1486
= 169 2903
imp 12962 89
all 12963
imp 12964 89
imp 12965 306
all 12966
all 12967
s 2531
* 12969 5
s 12970
= 311 12971
imp 12972 89
all 12973
imp 12974 89
* 1 12971
+ 12976 248
= 17 12977
imp 12978 89
all 12979
imp 12980 89
imp 12981 89
imp 12975 12982
imp 12983 89
imp 12984 89
imp 12968 12985
imp 12986 89
imp 12987 89
imp 266 12988
imp 12989 89
imp 12990 89
all 12991
imp 12992 89
imp 12993 89
all 12994
imp 12995 89
imp 12996 2020
imp 12997 89
imp 12998 89
imp 12961 12999
imp 13000 89
imp 13001 89
all 13002
imp 13003 89
imp 13004 89
all 13005
imp 13006 89
imp 13007 89
all 13008
imp 13009 89
imp 13010 89
all 13011
imp 13012 89
imp 12960 13013
imp 13014 89
imp 12956 13015
imp 13016 89
imp 12950 13017
imp 12919 13018
all 13019
all 13020
spec 2046 127 3748
spec 13021 17 13022
spec 12888 5 13023
spec 12733 1 13024
mp 12627 13025 3748
mp 12390 13026 3748
subst 12592 168 112 12596 13027
mp 12549 12550 13028
intro 13029
mp 12524 3748 13030
intro 13031
gen 13032
mp 12392 12451 13033
intro 13034
dne 13035
mp 12359 3748 13036
intro 13037
gen 13038
mp 12287 12322 13039
intro 13040
dne 13041
mp 12258 3748 13042
intro 13043
gen 13044
mp 196 12224 13045
intro 13046
dne 13047
mp 12079 3748 13048
intro 13049
= 11195 5
imp 13051 89
all 13052
imp 13053 89
imp 13054 1241
= 8 168
imp 13056 89
all 13057
imp 13058 89
= 247 310
imp 11039 306
all 13061
all 13062
= 311 11048
imp 13064 89
all 13065
imp 13066 89
+ 11053 248
= 17 13068
imp 13069 89
all 13070
imp 13071 89
imp 13072 89
imp 13067 13073
imp 13074 89
imp 13075 89
imp 13063 13076
imp 13077 89
imp 13078 89
imp 266 13079
imp 13080 89
imp 13081 89
all 13082
imp 13083 89
imp 13084 89
all 13085
imp 13086 89
imp 13087 1890
imp 13088 89
imp 13089 89
imp 13060 13090
imp 13091 89
imp 13092 89
all 13093
imp 13094 89
imp 13095 89
all 13096
imp 13097 89
imp 13098 89
all 13099
imp 13100 89
imp 13101 89
all 13102
imp 13103 89
imp 13059 13104
imp 13105 89
imp 13055 13106
imp 13107 89
spec 12077 51 3748
= 11200 5
imp 13110 89
all 13111
imp 13112 89
imp 13113 1241
= 8 387
imp 13115 89
all 13116
imp 13117 89
= 247 390
imp 12055 1890
imp 13120 89
imp 13121 89
imp 13119 13122
imp 13123 89
imp 13124 89
all 13125
imp 13126 89
imp 13127 89
all 13128
imp 13129 89
imp 13130 89
all 13131
imp 13132 89
imp 13133 89
all 13134
imp 13135 89
imp 13118 13136
imp 13137 89
imp 13114 13138
imp 13139 89
spec 1322 6 3748
subst 13140 0 1 12211 13141
mp 13108 13109 13142
intro 13143
mp 12079 3748 13144
intro 13145
mp 192 13050 13146
intro 13147
dne 13148
gen 13149
intro 13150
gen 13151
mp 12082 12222 13152
mp 2052 12021 13153
intro 13154
imp 1775 89
= 112 17
imp 13157 89
= 17 112
imp 13159 89
= 112 1
imp 13161 89
imp 13162 11993
imp 863 13163
spec 210 17 3748
spec 13164 112 13165
= 311 5
imp 13167 89
all 13168
imp 13169 89
imp 13170 89
= 8 248
imp 13172 89
all 13173
imp 13174 89
imp 13171 13175
spec 1326 112 3748
spec 13176 17 13177
mp 13156 13178 3748
mp 1780 13166 13179
= 1 112
refl 17
law 13182
subst 13181 17 112 3748 13183
mp 13157 3748 13184
intro 13185
mp 13160 13180 13186
imp 1658 12555
imp 1624 12568
imp 13189 89
imp 13190 89
imp 1695 13191
imp 13192 89
imp 13193 89
imp 1660 13194
imp 13195 89
imp 13196 89
all 13197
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
imp 795 13208
imp 13209 89
imp 13188 13210
imp 13211 89
imp 1582 1471
imp 1624 1554
imp 13214 89
imp 13215 89
imp 1513 13216
imp 13217 89
imp 13218 89
imp 1589 13219
imp 13220 89
imp 13221 89
all 13222
imp 13223 89
imp 13224 89
all 13225
imp 13226 89
imp 13227 89
all 13228
imp 13229 89
imp 13230 89
all 13231
imp 13232 89
imp 1587 13233
imp 13234 89
imp 13213 13235
imp 13236 89
imp 1470 2515
imp 1513 12639
imp 13239 89
imp 13240 89
imp 1478 13241
imp 13242 89
imp 13243 89
all 13244
imp 13245 89
imp 13246 89
all 13247
imp 13248 89
imp 13249 89
all 13250
imp 13251 89
imp 13252 89
all 13253
imp 13254 89
imp 1476 13255
imp 13256 89
imp 13238 13257
imp 13258 89
+ 349 5
= 13260 248
= 6610 248
imp 13262 89
all 13263
imp 13264 89
imp 13265 2403
= 2175 389
imp 13267 89
all 13268
imp 13269 89
= 2180 341
imp 2242 2486
imp 13272 89
imp 13273 89
imp 12426 13274
imp 13275 89
imp 13276 89
imp 13271 13277
imp 13278 89
imp 13279 89
all 13280
imp 13281 89
imp 13282 89
all 13283
imp 13284 89
imp 13285 89
all 13286
imp 13287 89
imp 13288 89
all 13289
imp 13290 89
imp 13270 13291
imp 13292 89
imp 13266 13293
imp 13294 89
= 6610 310
imp 13296 89
all 13297
imp 13298 89
imp 13299 191
= 311 389
imp 13301 89
all 13302
imp 13303 89
= 12766 341
imp 12426 12794
imp 13306 89
imp 13307 89
imp 13305 13308
imp 13309 89
imp 13310 89
all 13311
imp 13312 89
imp 13313 89
all 13314
imp 13315 89
imp 13316 89
all 13317
imp 13318 89
imp 13319 89
all 13320
imp 13321 89
imp 13304 13322
imp 13323 89
imp 13300 13324
imp 13325 89
= 12452 310
imp 13327 89
all 13328
imp 13329 89
= 113 0
imp 13330 13331
= 311 390
imp 13333 89
all 13334
imp 13335 89
= 12766 1053
+ 351 127
* 59 13338
= 13339 17
imp 13340 89
imp 417 13341
imp 13342 89
imp 13343 89
imp 12791 13344
imp 13345 89
imp 13346 89
imp 12497 13347
imp 13348 89
imp 13349 89
imp 13337 13350
imp 13351 89
imp 13352 89
all 13353
imp 13354 89
imp 13355 89
all 13356
imp 13357 89
imp 13358 89
all 13359
imp 13360 89
imp 13361 89
all 13362
imp 13363 89
imp 13336 13364
imp 13365 89
imp 13332 13366
imp 13367 89
imp 13326 13368
imp 13295 13369
imp 13261 13370
+ 310 17
= 13372 389
imp 1111 1471
imp 1194 1554
imp 13375 89
imp 13376 89
imp 1157 13377
imp 13378 89
imp 13379 89
imp 1120 13380
imp 13381 89
imp 13382 89
all 13383
imp 13384 89
imp 13385 89
all 13386
imp 13387 89
imp 13388 89
all 13389
imp 13390 89
imp 13391 89
all 13392
imp 13393 89
imp 1118 13394
imp 13395 89
imp 13374 13396
imp 13397 89
= 1107 390
imp 13399 89
all 13400
imp 13401 89
imp 13402 191
= 6610 351
imp 13404 89
all 13405
imp 13406 89
+ 1053 112
= 13408 267
= 350 12472
imp 13410 89
all 13411
imp 13412 89
+ 12477 127
= 17 13414
imp 13415 89
all 13416
imp 13417 89
imp 13418 89
imp 13413 13419
imp 13420 89
imp 13421 89
imp 12469 13422
imp 13423 89
imp 13424 89
imp 266 13425
imp 13426 89
imp 13427 89
all 13428
imp 13429 89
imp 13430 89
all 13431
imp 13432 89
imp 13433 1628
imp 13434 89
imp 13435 89
imp 1157 13436
imp 13437 89
imp 13438 89
imp 13409 13439
imp 13440 89
imp 13441 89
all 13442
imp 13443 89
imp 13444 89
all 13445
imp 13446 89
imp 13447 89
all 13448
imp 13449 89
imp 13450 89
all 13451
imp 13452 89
imp 13407 13453
imp 13454 89
imp 13403 13455
imp 13456 89
= 12816 390
imp 13458 89
all 13459
imp 13460 89
imp 13461 216
= 6610 352
imp 13463 89
all 13464
imp 13465 89
= 13408 1521
imp 13433 1702
imp 13468 89
imp 13469 89
imp 12861 13470
imp 13471 89
imp 13472 89
imp 13467 13473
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
imp 13484 89
all 13485
imp 13486 89
imp 13466 13487
imp 13488 89
imp 13462 13489
imp 13490 89
imp 13457 13491
imp 13398 13492
imp 13373 13493
all 13494
+ 390 17
= 13496 351
= 2722 351
imp 13498 89
all 13499
imp 13500 89
imp 13501 1471
= 3720 312
imp 13503 89
all 13504
imp 13505 89
+ 267 112
= 13507 1045
= 350 1132
imp 13509 89
all 13510
imp 13511 89
+ 1137 127
= 17 13513
imp 13514 89
all 13515
imp 13516 89
imp 13517 89
imp 13512 13518
imp 13519 89
imp 13520 89
imp 1128 13521
imp 13522 89
imp 13523 89
imp 266 13524
imp 13525 89
imp 13526 89
all 13527
imp 13528 89
imp 13529 89
all 13530
imp 13531 89
imp 13532 1554
imp 13533 89
imp 13534 89
imp 2752 13535
imp 13536 89
imp 13537 89
imp 13508 13538
imp 13539 89
imp 13540 89
all 13541
imp 13542 89
imp 13543 89
all 13544
imp 13545 89
imp 13546 89
all 13547
imp 13548 89
imp 13549 89
all 13550
imp 13551 89
imp 13506 13552
imp 13553 89
imp 13502 13554
imp 13555 89
= 2722 352
imp 13557 89
all 13558
imp 13559 89
imp 13560 191
= 1107 312
imp 13562 89
all 13563
imp 13564 89
+ 1521 112
= 13566 1045
= 350 12836
imp 13568 89
all 13569
imp 13570 89
+ 12841 127
= 17 13572
imp 13573 89
all 13574
imp 13575 89
imp 13576 89
imp 13571 13577
imp 13578 89
imp 13579 89
imp 12833 13580
imp 13581 89
imp 13582 89
imp 266 13583
imp 13584 89
imp 13585 89
all 13586
imp 13587 89
imp 13588 89
all 13589
imp 13590 89
imp 13591 1628
imp 13592 89
imp 13593 89
imp 2752 13594
imp 13595 89
imp 13596 89
imp 13567 13597
imp 13598 89
imp 13599 89
all 13600
imp 13601 89
imp 13602 89
all 13603
imp 13604 89
imp 13605 89
all 13606
imp 13607 89
imp 13608 89
all 13609
imp 13610 89
imp 13565 13611
imp 13612 89
imp 13561 13613
imp 13614 89
= 12951 352
imp 13616 89
all 13617
imp 13618 89
imp 13619 216
= 1107 313
imp 13621 89
all 13622
imp 13623 89
= 13566 1486
imp 13591 1702
imp 13626 89
imp 13627 89
imp 12996 13628
imp 13629 89
imp 13630 89
imp 13625 13631
imp 13632 89
imp 13633 89
all 13634
imp 13635 89
imp 13636 89
all 13637
imp 13638 89
imp 13639 89
all 13640
imp 13641 89
imp 13642 89
all 13643
imp 13644 89
imp 13624 13645
imp 13646 89
imp 13620 13647
imp 13648 89
imp 13615 13649
imp 13556 13650
imp 13497 13651
all 13652
all 13653
= 1465 312
= 3779 127
imp 13656 89
all 13657
imp 13658 89
imp 13659 1471
= 128 341
imp 13661 89
all 13662
imp 13663 89
= 1477 1166
imp 3823 1557
imp 13666 89
imp 13667 89
imp 13665 13668
imp 13669 89
imp 13670 89
all 13671
imp 13672 89
imp 13673 89
all 13674
imp 13675 89
imp 13676 89
all 13677
imp 13678 89
imp 13679 89
all 13680
imp 13681 89
imp 13664 13682
imp 13683 89
imp 13660 13684
imp 13685 89
= 3779 349
imp 13687 89
all 13688
imp 13689 89
imp 13690 191
= 350 341
imp 13692 89
all 13693
imp 13694 89
= 1588 1166
imp 3823 1631
imp 13697 89
imp 13698 89
imp 13696 13699
imp 13700 89
imp 13701 89
all 13702
imp 13703 89
imp 13704 89
all 13705
imp 13706 89
imp 13707 89
all 13708
imp 13709 89
imp 13710 89
all 13711
imp 13712 89
imp 13695 13713
imp 13714 89
imp 13691 13715
imp 13716 89
+ 1931 1
= 13718 349
imp 13719 89
all 13720
imp 13721 89
imp 13722 216
= 350 1053
imp 13724 89
all 13725
imp 13726 89
= 1588 1167
= 169 2191
imp 13729 89
all 13730
imp 13731 89
imp 13732 306
all 13733
all 13734
s 2397
* 13736 5
s 13737
= 311 13738
imp 13739 89
all 13740
imp 13741 89
* 1 13738
+ 13743 248
= 17 13744
imp 13745 89
all 13746
imp 13747 89
imp 13748 89
imp 13742 13749
imp 13750 89
imp 13751 89
imp 13735 13752
imp 13753 89
imp 13754 89
imp 266 13755
imp 13756 89
imp 13757 89
all 13758
imp 13759 89
imp 13760 89
all 13761
imp 13762 89
imp 13763 1705
imp 13764 89
imp 13765 89
imp 13728 13766
imp 13767 89
imp 13768 89
all 13769
imp 13770 89
imp 13771 89
all 13772
imp 13773 89
imp 13774 89
all 13775
imp 13776 89
imp 13777 89
all 13778
imp 13779 89
imp 13727 13780
imp 13781 89
imp 13723 13782
imp 13783 89
imp 13717 13784
imp 13686 13785
imp 13655 13786
all 13787
all 13788
all 13789
spec 1733 127 3748
spec 13790 112 13791
spec 13654 1 13792
spec 13495 17 13793
spec 13371 5 13794
mp 1918 13795 3748
mp 13259 13796 3748
mp 13237 13797 3748
mp 13212 3748 13798
intro 13799
gen 13800
mp 1920 13187 13801
intro 13802
dne 13803
mp 2041 3748 13804
intro 13805
imp 1658 191
imp 1695 1631
imp 13808 89
imp 13809 89
imp 1660 13810
imp 13811 89
imp 13812 89
all 13813
imp 13814 89
imp 13815 89
all 13816
imp 13817 89
imp 13818 89
all 13819
imp 13820 89
imp 13821 89
all 13822
imp 13823 89
imp 795 13824
imp 13825 89
imp 13807 13826
imp 13827 89
= 1 18
= 13 51
= 388 112
imp 13831 89
all 13832
imp 13833 89
imp 13834 1241
= 113 112
imp 13836 89
all 13837
imp 13838 89
= 1781 389
imp 1830 1298
imp 13841 89
imp 13842 89
imp 1080 13843
imp 13844 89
imp 13845 89
imp 13840 13846
imp 13847 89
imp 13848 89
all 13849
imp 13850 89
imp 13851 89
all 13852
imp 13853 89
imp 13854 89
all 13855
imp 13856 89
imp 13857 89
all 13858
imp 13859 89
imp 13839 13860
imp 13861 89
imp 13835 13862
imp 13863 89
imp 13834 1471
imp 1080 1833
imp 13866 89
imp 13867 89
imp 13840 13868
imp 13869 89
imp 13870 89
all 13871
imp 13872 89
imp 13873 89
all 13874
imp 13875 89
imp 13876 89
all 13877
imp 13878 89
imp 13879 89
all 13880
imp 13881 89
imp 13839 13882
imp 13883 89
imp 13865 13884
imp 13885 89
= 350 127
imp 13887 89
all 13888
imp 13889 89
imp 13890 2515
= 128 127
imp 13892 89
all 13893
imp 13894 89
= 1477 351
imp 1806 12639
imp 13897 89
imp 13898 89
imp 13896 13899
imp 13900 89
imp 13901 89
all 13902
imp 13903 89
imp 13904 89
all 13905
imp 13906 89
imp 13907 89
all 13908
imp 13909 89
imp 13910 89
all 13911
imp 13912 89
imp 13895 13913
imp 13914 89
imp 13891 13915
imp 13916 89
imp 13890 191
imp 1806 12335
imp 13919 89
imp 13920 89
imp 13896 13921
imp 13922 89
imp 13923 89
all 13924
imp 13925 89
imp 13926 89
all 13927
imp 13928 89
imp 13929 89
all 13930
imp 13931 89
imp 13932 89
all 13933
imp 13934 89
imp 13895 13935
imp 13936 89
imp 13918 13937
imp 13938 89
imp 13939 11454
imp 13917 13940
= 311 248
imp 13942 89
all 13943
imp 13944 89
imp 13945 1471
= 2175 248
imp 13947 89
all 13948
imp 13949 89
= 2180 312
imp 1513 2245
imp 13952 89
imp 13953 89
imp 13951 13954
imp 13955 89
imp 13956 89
all 13957
imp 13958 89
imp 13959 89
all 13960
imp 13961 89
imp 13962 89
all 13963
imp 13964 89
imp 13965 89
all 13966
imp 13967 89
imp 13950 13968
imp 13969 89
imp 13946 13970
imp 13971 89
imp 13945 191
imp 1513 12500
imp 13974 89
imp 13975 89
imp 13951 13976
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
imp 13950 13990
imp 13991 89
imp 13973 13992
imp 13993 89
imp 13994 104
imp 13972 13995
all 13996
= 6610 112
imp 13998 89
all 13999
imp 14000 89
imp 14001 1471
= 113 389
imp 14003 89
all 14004
imp 14005 89
= 1781 341
imp 12426 1833
imp 14008 89
imp 14009 89
imp 14007 14010
imp 14011 89
imp 14012 89
all 14013
imp 14014 89
imp 14015 89
all 14016
imp 14017 89
imp 14018 89
all 14019
imp 14020 89
imp 14021 89
all 14022
imp 14023 89
imp 14006 14024
imp 14025 89
imp 14002 14026
imp 14027 89
imp 14001 191
imp 12426 1858
imp 14030 89
imp 14031 89
imp 14007 14032
imp 14033 89
imp 14034 89
all 14035
imp 14036 89
imp 14037 89
all 14038
imp 14039 89
imp 14040 89
all 14041
imp 14042 89
imp 14043 89
all 14044
imp 14045 89
imp 14006 14046
imp 14047 89
imp 14029 14048
imp 14049 89
imp 14050 104
imp 14028 14051
all 14052
all 14053
spec 1884 17 3748
spec 14054 17 14055
spec 13997 5 14056
spec 13941 51 14057
= 7 127
imp 14059 89
all 14060
imp 14061 89
imp 14062 2515
= 1477 127
imp 1268 12639
imp 14065 89
imp 14066 89
imp 14064 14067
imp 14068 89
imp 14069 89
all 14070
imp 14071 89
imp 14072 89
all 14073
imp 14074 89
imp 14075 89
all 14076
imp 14077 89
imp 14078 89
all 14079
imp 14080 89
imp 863 14081
imp 14082 89
imp 14063 14083
imp 14084 89
subst 14085 112 17 3748 3748
mp 13886 14058 14086
spec 1911 17 3748
mp 13864 14087 14088
subst 11492 5 51 14089 11494
= 470 51
imp 1652 191
imp 1582 14092
imp 12447 191
imp 12396 14094
all 14095
spec 1770 112 3748
spec 14096 168 14097
spec 14093 1 14098
= 7 349
imp 14100 89
all 14101
imp 14102 89
subst 12593 112 17 3748 12595
spec 92 168 3748
subst 14103 17 112 14104 14105
mp 1916 14099 14106
mp 1982 14107 3748
subst 5247 1 0 14108 6364
subst 14091 0 1 14109 11913
subst 13830 51 5 14090 14110
refl 8
law 14112
subst 13829 8 51 14111 14113
imp 14103 1241
= 1588 127
imp 1624 1298
imp 14117 89
imp 14118 89
imp 1268 14119
imp 14120 89
imp 14121 89
imp 14116 14122
imp 14123 89
imp 14124 89
all 14125
imp 14126 89
imp 14127 89
all 14128
imp 14129 89
imp 14130 89
all 14131
imp 14132 89
imp 14133 89
all 14134
imp 14135 89
imp 11993 14136
imp 14137 89
imp 14115 14138
imp 14139 89
= 387 193
refl 168
law 14142
subst 14141 17 112 14104 14143
spec 1911 168 3748
subst 14140 168 387 14144 14145
subst 13828 51 8 14114 14146
mp 2041 3748 14147
intro 14148
mp 13158 13806 14149
intro 14150
dne 14151
mp 2041 3748 14152
intro 14153
= 13 0
imp 1470 191
imp 1513 12335
imp 14157 89
imp 14158 89
imp 1478 14159
imp 14160 89
imp 14161 89
all 14162
imp 14163 89
imp 14164 89
all 14165
imp 14166 89
imp 14167 89
all 14168
imp 14169 89
imp 14170 89
all 14171
imp 14172 89
imp 1476 14173
imp 14174 89
imp 14156 14175
imp 14176 89
imp 14177 191
imp 1470 14178
spec 14096 17 14097
spec 14179 5 14180
mp 1775 14181 3748
mp 1854 14182 3748
subst 11492 5 0 14183 11494
= 2 0
= 113 387
imp 14186 89
all 14187
imp 14188 89
imp 863 13170
imp 1470 14190
imp 108 10546
imp 12396 14192
all 14193
spec 125 387 3748
spec 14194 17 14195
spec 14191 168 14196
mp 1775 14197 3748
spec 102 17 3748
mp 14189 14198 14199
mp 1916 14099 14200
mp 1982 14201 3748
subst 5247 1 0 14202 6364
add0 0
law 14204
subst 14185 0 1 14203 14205
subst 14155 0 5 14184 14206
subst 13829 8 0 14207 14113
= 1654 5
imp 14209 89
all 14210
imp 14211 89
imp 14212 245
= 8 310
imp 14214 89
all 14215
imp 14216 89
= 247 313
imp 1695 426
imp 14219 89
imp 14220 89
imp 14218 14221
imp 14222 89
imp 14223 89
all 14224
imp 14225 89
imp 14226 89
all 14227
imp 14228 89
imp 14229 89
all 14230
imp 14231 89
imp 14232 89
all 14233
imp 14234 89
imp 14217 14235
imp 14236 89
imp 14213 14237
imp 14238 89
imp 14212 14239
spec 449 387 3748
spec 14240 168 14241
= 1654 6
imp 14243 89
all 14244
imp 14245 89
imp 13170 14246
spec 175 387 3748
spec 14247 17 14248
mp 1775 14249 3748
mp 1987 14242 14250
subst 13828 0 8 14208 14251
mp 2041 3748 14252
intro 14253
mp 13156 14154 14254
intro 14255
dne 14256
intro 14257
intro 14258
gen 14259
gen 14260
gen 14261
gen 14262
mp 2047 13155 14263
intro 14264
spec 1041 1 3748
imp 11974 1241
= 25 17
imp 14268 89
all 14269
imp 14270 89
= 1043 248
imp 1104 1298
imp 14273 89
imp 14274 89
imp 340 14275
imp 14276 89
imp 14277 89
imp 14272 14278
imp 14279 89
imp 14280 89
all 14281
imp 14282 89
imp 14283 89
all 14284
imp 14285 89
imp 14286 89
all 14287
imp 14288 89
imp 14289 89
all 14290
imp 14291 89
imp 14271 14292
imp 14293 89
imp 14267 14294
imp 14295 89
* 52 51
= 14297 1
+ 5 0
= 14299 5
+ 17 0
= 14301 17
= 1293 5
imp 14303 13864
imp 1351 14304
imp 1447 14305
imp 1447 14306
imp 14302 14307
+ 112 0
= 14309 112
= 311 392
imp 14311 89
all 14312
imp 14313 89
+ 397 248
= 17 14315
imp 14316 89
all 14317
imp 14318 89
imp 14319 89
imp 14314 14320
imp 14321 89
imp 14322 89
imp 386 14323
imp 14324 89
imp 14325 89
imp 266 14326
imp 14327 89
imp 14328 89
all 14329
imp 14330 89
imp 14331 89
all 14332
imp 14333 89
imp 3038 89
imp 386 14335
imp 14336 89
imp 14337 89
imp 266 14338
imp 14339 89
imp 14340 89
all 14341
imp 14342 89
imp 14343 89
all 14344
imp 14345 89
imp 13890 1241
imp 1548 1298
imp 14348 89
imp 14349 89
imp 1806 14350
imp 14351 89
imp 14352 89
imp 13896 14353
imp 14354 89
imp 14355 89
all 14356
imp 14357 89
imp 14358 89
all 14359
imp 14360 89
imp 14361 89
all 14362
imp 14363 89
imp 14364 89
all 14365
imp 14366 89
imp 13895 14367
imp 14368 89
imp 14347 14369
imp 14370 89
imp 1294 14371
imp 1351 14372
imp 14346 14373
imp 14334 14374
imp 14310 14375
all 14376
+ 127 0
= 14378 127
imp 13945 1241
imp 2242 1298
imp 14381 89
imp 14382 89
imp 1513 14383
imp 14384 89
imp 14385 89
imp 13951 14386
imp 14387 89
imp 14388 89
all 14389
imp 14390 89
imp 14391 89
all 14392
imp 14393 89
imp 14394 89
all 14395
imp 14396 89
imp 14397 89
all 14398
imp 14399 89
imp 13950 14400
imp 14401 89
imp 14380 14402
imp 14403 89
imp 1294 14404
imp 1351 14405
imp 379 14406
imp 1268 14407
imp 14379 14408
all 14409
all 14410
= 6610 389
imp 14412 89
all 14413
imp 14414 89
imp 14415 1241
= 1114 389
imp 14417 89
all 14418
imp 14419 89
= 1119 341
imp 1194 1298
imp 14422 89
imp 14423 89
imp 12426 14424
imp 14425 89
imp 14426 89
imp 14421 14427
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
imp 14438 89
all 14439
imp 14440 89
imp 14420 14441
imp 14442 89
imp 14416 14443
imp 14444 89
imp 1294 14445
imp 417 14446
imp 1104 14447
imp 340 14448
imp 14272 14449
all 14450
all 14451
all 14452
= 1107 351
imp 14454 89
all 14455
imp 14456 89
imp 14457 1112
= 3720 351
imp 14459 89
all 14460
imp 14461 89
= 13507 267
imp 13532 1200
imp 14464 89
imp 14465 89
imp 1157 14466
imp 14467 89
imp 14468 89
imp 14463 14469
imp 14470 89
imp 14471 89
all 14472
imp 14473 89
imp 14474 89
all 14475
imp 14476 89
imp 14477 89
all 14478
imp 14479 89
imp 14480 89
all 14481
imp 14482 89
imp 14462 14483
imp 14484 89
imp 14458 14485
imp 14486 89
imp 1106 14487
imp 417 14488
imp 1830 14489
imp 1080 14490
imp 13840 14491
all 14492
all 14493
all 14494
all 14495
imp 2726 1112
imp 2752 1203
imp 14498 89
imp 14499 89
imp 2728 14500
imp 14501 89
imp 14502 89
all 14503
imp 14504 89
imp 14505 89
all 14506
imp 14507 89
imp 14508 89
all 14509
imp 14510 89
imp 14511 89
all 14512
imp 14513 89
imp 2711 14514
imp 14515 89
imp 14497 14516
imp 14517 89
imp 1106 14518
imp 417 14519
imp 1104 14520
imp 1806 14521
imp 12264 14522
all 14523
all 14524
all 14525
all 14526
all 14527
spec 1235 5 3748
spec 14528 5 14529
spec 14496 51 14530
spec 14453 0 14531
spec 14411 1 14532
spec 14377 1 14533
spec 14308 51 14534
add0 5
law 14536
mp 14300 14535 14537
mp 997 14538 3748
mp 997 14539 3748
mp 469 14540 3748
* 5 51
* 14542 51
= 14543 1
spec 53 1 3748
= 14543 52
refl 14297
law 14547
subst 14546 52 1 14545 14548
subst 14544 52 1 14545 14549
mp 14298 14541 14550
mp 14296 3748 14551
intro 14552
gen 14553
mp 1040 14266 14554
intro 14555
dne 14556
gen 14557
mp 1912 14265 14558
intro 14559
imp 4241 89
imp 309 14561
imp 14562 89
imp 14563 89
imp 266 14564
imp 14565 89
imp 14566 89
all 14567
imp 14568 89
imp 14569 89
all 14570
imp 14571 89
imp 14572 89
all 14573
spec 1041 127 3748
= 127 112
imp 417 89
all 14577
spec 1041 17 3748
= 248 127
= 69 193
imp 14581 89
all 14582
= 59 0
imp 14584 89
spec 198 59 3748
= 0 59
imp 483 12170
spec 189 0 3748
spec 14588 59 14589
= 470 148
imp 14591 89
all 14592
imp 14593 89
imp 483 14594
imp 726 14595
spec 490 5 3748
spec 14596 1 14597
imp 1520 10366
imp 14599 89
imp 14600 89
imp 266 14601
imp 14602 89
imp 14603 89
all 14604
imp 14605 89
imp 14606 89
all 14607
imp 14608 89
imp 14609 483
spec 1736 389 3748
spec 14610 5 14611
mp 1830 14612 3748
mp 479 14598 14613
imp 348 2298
imp 14615 89
imp 14616 89
imp 266 14617
imp 14618 89
imp 14619 89
all 14620
imp 14621 89
imp 14622 89
all 14623
imp 14624 89
imp 14625 483
spec 1736 112 3748
spec 14626 1 14627
mp 417 14628 3748
mp 483 14614 14629
mp 487 14590 14630
= 1 69
refl 59
law 14633
subst 14632 59 0 3748 14634
mp 14587 14631 14635
intro 14636
mp 14585 14586 14637
= 389 248
* 389 193
* 248 193
= 14640 14641
* 351 193
= 14643 14640
= 351 389
imp 14644 14645
* 312 193
= 14647 221
= 312 5
imp 14648 14649
all 14650
spec 229 389 3748
spec 14651 248 14652
spec 14646 1 14653
* 351 1
* 389 1
= 14655 14656
* 351 586
= 14658 1
* 69 389
* 248 69
* 586 351
= 14662 1
= 127 1
* 69 248
* 586 389
= 14666 1
* 5 9512
* 389 586
= 1 14669
= 14669 1
* 5 17
* 248 14672
* 389 9590
= 14674 1
* 5 9557
* 389 112
* 17 14677
= 14678 70
* 1 389
= 14656 14680
spec 66 248 3748
spec 14681 17 14682
refl 14676
law 14684
subst 14679 9557 9512 14683 14685
* 2053 17
* 17 389
* 14688 1
* 17 14656
= 14689 14690
spec 9525 248 9526
spec 14691 17 14692
* 9544 17
* 389 17
* 14695 112
= 14696 9629
spec 14681 5 14682
refl 14694
law 14699
subst 14697 9544 2053 14698 14700
= 1 14696
* 14695 1
* 389 70
= 14703 14704
* 351 5
* 14706 1
* 351 59
= 14707 14708
all 14709
spec 86 248 3748
spec 14710 5 14711
spec 14705 17 14712
subst 14702 14694 14673 14713 14700
subst 14675 14694 14687 14701 14714
subst 14675 14687 14676 14693 14715
subst 14675 14676 14668 14686 14716
= 14669 14656
= 492 9629
spec 66 17 3748
spec 14719 5 14720
refl 14661
law 14722
subst 14718 69 14672 14721 14723
subst 14671 14673 14668 14717 14724
subst 14670 14661 14668 14725 14723
* 14672 248
* 9590 1
* 17 492
= 14728 14729
spec 9525 17 9526
spec 14730 248 14731
= 14666 14680
refl 14665
law 14734
subst 14733 69 14672 14721 14735
subst 14667 14727 14668 14732 14736
subst 14667 14668 14661 14726 14737
= 1 14666
= 6610 1488
imp 14740 89
all 14741
imp 14742 89
+ 1493 389
= 17 14744
imp 14745 89
all 14746
imp 14747 89
imp 14748 89
imp 14743 14749
imp 14750 89
imp 14751 89
imp 1485 14752
imp 14753 89
imp 14754 89
imp 266 14755
imp 14756 89
imp 14757 89
all 14758
imp 14759 89
imp 14760 89
all 14761
imp 14762 89
= 13338 312
= 3779 312
imp 14765 89
all 14766
imp 14767 89
imp 14768 6507
= 2517 341
imp 14770 89
all 14771
imp 14772 89
= 2522 1166
imp 2558 6551
imp 14775 89
imp 14776 89
imp 3823 14777
imp 14778 89
imp 14779 89
imp 14774 14780
imp 14781 89
imp 14782 89
all 14783
imp 14784 89
imp 14785 89
all 14786
imp 14787 89
imp 14788 89
all 14789
imp 14790 89
imp 14791 89
all 14792
imp 14793 89
imp 14773 14794
imp 14795 89
imp 14769 14796
imp 14797 89
= 5283 341
imp 14799 89
all 14800
imp 14801 89
imp 14802 6522
= 5244 267
imp 14804 89
all 14805
imp 14806 89
+ 1166 112
= 14808 1129
= 311 2905
imp 14810 89
all 14811
imp 14812 89
+ 2910 248
= 17 14814
imp 14815 89
all 14816
imp 14817 89
imp 14818 89
imp 14813 14819
imp 14820 89
imp 14821 89
imp 2902 14822
imp 14823 89
imp 14824 89
imp 266 14825
imp 14826 89
imp 14827 89
all 14828
imp 14829 89
imp 14830 89
all 14831
imp 14832 89
= 350 3798
imp 14834 89
all 14835
imp 14836 89
+ 3803 127
= 17 14838
imp 14839 89
all 14840
imp 14841 89
imp 14842 89
imp 14837 14843
imp 14844 89
imp 14845 89
imp 3796 14846
imp 14847 89
imp 14848 89
imp 266 14849
imp 14850 89
imp 14851 89
all 14852
imp 14853 89
imp 14854 89
all 14855
imp 14856 89
imp 14857 6848
imp 14858 89
imp 14859 89
imp 14833 14860
imp 14861 89
imp 14862 89
imp 14809 14863
imp 14864 89
imp 14865 89
all 14866
imp 14867 89
imp 14868 89
all 14869
imp 14870 89
imp 14871 89
all 14872
imp 14873 89
imp 14874 89
all 14875
imp 14876 89
imp 14807 14877
imp 14878 89
imp 14803 14879
imp 14880 89
+ 312 248
= 14882 341
= 1107 1169
imp 14884 89
all 14885
imp 14886 89
+ 1174 351
= 17 14888
imp 14889 89
all 14890
imp 14891 89
imp 14892 89
imp 14887 14893
imp 14894 89
imp 14895 89
imp 1165 14896
imp 14897 89
imp 14898 89
imp 266 14899
imp 14900 89
imp 14901 89
all 14902
imp 14903 89
imp 14904 89
all 14905
imp 14906 89
* 492 389
= 14908 127
imp 14572 14909
imp 14763 14910
imp 14907 14911
imp 14883 14912
imp 14881 14913
= 2169 267
imp 14915 89
all 14916
imp 14917 89
imp 14918 6820
= 2822 1045
imp 14920 89
all 14921
imp 14922 89
= 2858 1158
imp 2930 7020
imp 14925 89
imp 14926 89
imp 2218 14927
imp 14928 89
imp 14929 89
imp 14924 14930
imp 14931 89
imp 14932 89
all 14933
imp 14934 89
imp 14935 89
all 14936
imp 14937 89
imp 14938 89
all 14939
imp 14940 89
imp 14941 89
all 14942
imp 14943 89
imp 14923 14944
imp 14945 89
imp 14919 14946
imp 14947 89
+ 341 389
= 14949 267
= 2722 1132
imp 14951 89
all 14952
imp 14953 89
+ 1137 312
= 17 14955
imp 14956 89
all 14957
imp 14958 89
imp 14959 89
imp 14954 14960
imp 14961 89
imp 14962 89
imp 1128 14963
imp 14964 89
imp 14965 89
imp 266 14966
imp 14967 89
imp 14968 89
all 14969
imp 14970 89
imp 14971 89
all 14972
imp 14973 89
imp 1052 10315
imp 14975 89
imp 14976 89
imp 266 14977
imp 14978 89
imp 14979 89
all 14980
imp 14981 89
imp 14982 89
all 14983
imp 14984 89
= 2481 248
imp 14985 14986
imp 1194 14987
imp 14974 14988
imp 14950 14989
imp 14948 14990
all 14991
= 2852 1045
imp 14993 89
all 14994
imp 14995 89
imp 14996 7009
= 6512 1166
imp 14998 89
all 14999
imp 15000 89
= 6532 1121
* 59 1166
= 15003 17
imp 15004 89
imp 417 15005
imp 15006 89
imp 15007 89
imp 6545 15008
imp 15009 89
imp 15010 89
imp 2895 15011
imp 15012 89
imp 15013 89
imp 15002 15014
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
imp 15025 89
all 15026
imp 15027 89
imp 15001 15028
imp 15029 89
imp 14997 15030
imp 15031 89
+ 267 351
= 15033 1045
imp 14609 1196
imp 13532 15035
imp 2752 15036
imp 15034 15037
imp 15032 15038
all 15039
all 15040
= 4006 1166
imp 15042 89
all 15043
imp 15044 89
imp 15045 7240
= 2828 1129
imp 15047 89
all 15048
imp 15049 89
= 4242 2405
* 59 1129
= 15052 17
imp 15053 89
imp 417 15054
imp 15055 89
imp 15056 89
imp 6842 15057
imp 15058 89
imp 15059 89
imp 4040 15060
imp 15061 89
imp 15062 89
imp 15051 15063
imp 15064 89
imp 15065 89
all 15066
imp 15067 89
imp 15068 89
all 15069
imp 15070 89
imp 15071 89
all 15072
imp 15073 89
imp 15074 89
all 15075
imp 15076 89
imp 15050 15077
imp 15078 89
imp 15046 15079
imp 15080 89
imp 417 6547
imp 2558 15082
imp 3823 15083
imp 14774 15084
imp 15081 15085
all 15086
all 15087
all 15088
= 4131 1129
imp 15090 89
all 15091
imp 15092 89
imp 15093 1112
= 2380 1158
imp 15095 89
all 15096
imp 15097 89
= 2406 2190
imp 2480 1200
imp 15100 89
imp 15101 89
imp 4165 15102
imp 15103 89
imp 15104 89
imp 15099 15105
imp 15106 89
imp 15107 89
all 15108
imp 15109 89
imp 15110 89
all 15111
imp 15112 89
imp 15113 89
all 15114
imp 15115 89
imp 15116 89
all 15117
imp 15118 89
imp 15098 15119
imp 15120 89
imp 15094 15121
imp 15122 89
imp 14857 1453
imp 14833 15124
imp 14809 15125
imp 15123 15126
all 15127
all 15128
all 15129
all 15130
= 2398 389
imp 15132 89
all 15133
imp 15134 89
imp 15135 1112
= 1114 1121
imp 15137 89
all 15138
imp 15139 89
= 1119 2407
imp 2445 1203
imp 15142 89
imp 15143 89
imp 15141 15144
imp 15145 89
imp 15146 89
all 15147
imp 15148 89
imp 15149 89
all 15150
imp 15151 89
imp 15152 89
all 15153
imp 15154 89
imp 15155 89
all 15156
imp 15157 89
imp 15140 15158
imp 15159 89
imp 15136 15160
imp 15161 89
= 1043 1158
imp 2218 1454
imp 15163 15164
imp 15162 15165
all 15166
all 15167
all 15168
all 15169
all 15170
spec 1463 312 3748
spec 15171 351 15172
spec 15131 248 15173
spec 15089 127 15174
spec 15041 112 15175
spec 14992 17 15176
spec 14914 5 15177
mp 14798 15178 3748
mp 14764 15179 3748
mp 14763 15180 3748
mp 1806 15181 3748
mp 379 15182 3748
subst 14739 14665 112 15183 14735
subst 14664 14665 14661 14738 15184
imp 14768 6522
imp 2558 6848
imp 15187 89
imp 15188 89
imp 3823 15189
imp 15190 89
imp 15191 89
imp 14774 15192
imp 15193 89
imp 15194 89
all 15195
imp 15196 89
imp 15197 89
all 15198
imp 15199 89
imp 15200 89
all 15201
imp 15202 89
imp 15203 89
all 15204
imp 15205 89
imp 14773 15206
imp 15207 89
imp 15186 15208
imp 15209 89
imp 14802 6820
imp 14857 7020
imp 15212 89
imp 15213 89
imp 14833 15214
imp 15215 89
imp 15216 89
imp 14809 15217
imp 15218 89
imp 15219 89
all 15220
imp 15221 89
imp 15222 89
all 15223
imp 15224 89
imp 15225 89
all 15226
imp 15227 89
imp 15228 89
all 15229
imp 15230 89
imp 14807 15231
imp 15232 89
imp 15211 15233
imp 15234 89
* 492 351
= 15236 127
imp 14572 15237
imp 14763 15238
imp 14907 15239
imp 14883 15240
imp 15235 15241
imp 14918 7009
imp 2930 15008
imp 15244 89
imp 15245 89
imp 2218 15246
imp 15247 89
imp 15248 89
imp 14924 15249
imp 15250 89
imp 15251 89
all 15252
imp 15253 89
imp 15254 89
all 15255
imp 15256 89
imp 15257 89
all 15258
imp 15259 89
imp 15260 89
all 15261
imp 15262 89
imp 14923 15263
imp 15264 89
imp 15243 15265
imp 15266 89
= 1195 248
imp 14985 15268
imp 1194 15269
imp 14974 15270
imp 14950 15271
imp 15267 15272
all 15273
imp 14996 7240
imp 6545 15057
imp 15276 89
imp 15277 89
imp 2895 15278
imp 15279 89
imp 15280 89
imp 15002 15281
imp 15282 89
imp 15283 89
all 15284
imp 15285 89
imp 15286 89
all 15287
imp 15288 89
imp 15289 89
all 15290
imp 15291 89
imp 15292 89
all 15293
imp 15294 89
imp 15001 15295
imp 15296 89
imp 15275 15297
imp 15298 89
imp 14609 6547
imp 13532 15300
imp 2752 15301
imp 15034 15302
imp 15299 15303
all 15304
all 15305
= 267 0
imp 15045 15307
* 59 1158
= 15309 17
imp 15310 89
imp 417 15311
imp 15312 89
imp 15313 89
imp 6842 15314
imp 15315 89
imp 15316 89
imp 4040 15317
imp 15318 89
imp 15319 89
imp 15051 15320
imp 15321 89
imp 15322 89
all 15323
imp 15324 89
imp 15325 89
all 15326
imp 15327 89
imp 15328 89
all 15329
imp 15330 89
imp 15331 89
all 15332
imp 15333 89
imp 15050 15334
imp 15335 89
imp 15308 15336
imp 15337 89
imp 417 6844
imp 2558 15339
imp 3823 15340
imp 14774 15341
imp 15338 15342
all 15343
all 15344
all 15345
spec 15131 389 15173
spec 15346 127 15347
spec 15306 112 15348
spec 15274 17 15349
spec 15242 5 15350
mp 15210 15351 3748
mp 14764 15352 3748
mp 14763 15353 3748
mp 1806 15354 3748
mp 379 15355 3748
subst 14663 112 14661 15185 15356
* 5 14688
= 1 14662
* 14672 389
spec 14730 389 14731
* 1 351
= 14662 15362
refl 14660
law 15364
subst 15363 69 14672 14721 15365
subst 14663 15360 15358 15361 15366
subst 15359 14660 15358 15367 15365
* 389 14672
* 351 9590
= 15370 1
* 5 14695
* 351 112
* 17 15373
= 15374 70
= 14655 15362
spec 66 389 3748
spec 15376 17 15377
refl 15372
law 15379
subst 15375 14695 14688 15378 15380
* 10626 17
* 17 351
* 15383 1
* 17 14655
= 15384 15385
spec 9525 389 9526
spec 15386 17 15387
* 389 5
* 15389 17
* 7227 112
= 15391 9629
spec 15376 5 15377
refl 15390
law 15394
subst 15392 15389 10626 15393 15395
= 1 15391
* 351 70
= 8377 15398
* 312 5
* 15400 1
* 312 59
= 15401 15402
all 15403
spec 86 389 3748
spec 15404 5 15405
spec 15399 17 15406
subst 15397 15390 15369 15407 15395
subst 15371 15390 15382 15396 15408
subst 15371 15382 15372 15388 15409
subst 15371 15372 15358 15381 15410
= 14658 14655
* 389 69
refl 15413
law 15414
subst 15412 69 14672 14721 15415
subst 14659 15369 15358 15411 15416
subst 14659 15358 14660 15368 15417
subst 14659 14660 14661 15357 15418
subst 14657 69 193 3748 15419
mp 14642 14654 15420
mp 14639 3748 15421
intro 15422
gen 15423
mp 14583 14638 15424
intro 15425
dne 15426
mp 14580 3748 15427
intro 15428
gen 15429
mp 14578 14579 15430
intro 15431
dne 15432
mp 14576 3748 15433
intro 15434
gen 15435
mp 14574 14575 15436
intro 15437
dne 15438
mp 13157 3748 15439
intro 15440
gen 15441
mp 14574 14575 15442
intro 15443
dne 15444
mp 37 3748 15445
intro 15446
gen 15447
mp 1779 13179 15448
intro 15449
dne 15450
mp 104 3748 15451
intro 15452
spec 14179 1 14180
mp 1775 15454 3748
mp 1879 15455 3748
subst 5247 1 0 15456 6364
subst 11454 0 1 15457 14183
mp 104 3748 15458
intro 15459
mp 13156 15453 15460
intro 15461
dne 15462
intro 15463
intro 15464
gen 15465
gen 15466
gen 15467
gen 15468
mp 1885 14560 15469
intro 15470
mp 1742 3748 3748
intro 15472
intro 15473
mp 1765 3748 15474
intro 15475
dne 15476
mp 1741 15477 3748
intro 15478
intro 15479
gen 15480
gen 15481
gen 15482
mp 1771 15471 15483
intro 15484
imp 1378 483
all 15486
imp 1736 15487
all 15488
imp 1351 483
all 15490
ind 1736
spec 1353 1 3748
mp 1351 15493 3748
subst 5247 1 51 15494 6364
spec 474 0 3748
subst 483 51 1 15495 15496
intro 15497
gen 15498
mp 15491 15492 15499
imp 10668 306
all 15501
all 15502
imp 15503 10703
imp 15504 89
imp 15505 89
imp 266 15506
imp 15507 89
imp 15508 89
all 15509
imp 15510 89
imp 15511 89
all 15512
imp 15513 89
= 5 541
imp 15515 89
imp 417 15516
imp 15517 89
imp 15518 89
all 15519
imp 15520 89
imp 15514 15521
spec 1422 5 3748
spec 15522 1 15523
mp 1378 15524 3748
subst 11492 5 1413 3748 11494
= 470 387
imp 15527 89
all 15528
imp 15529 89
= 470 349
imp 15531 89
all 15532
imp 15533 89
= 470 796
imp 15535 89
all 15536
imp 15537 89
imp 483 15538
imp 15534 15539
spec 490 168 3748
spec 15540 1 15541
spec 474 17 3748
mp 15530 15542 15543
imp 417 483
spec 15545 1 3748
mp 1412 15546 3748
mp 483 15544 15547
subst 483 1413 5 15526 15548
intro 15549
mp 1414 3748 3748
intro 15551
intro 15552
mp 1416 3748 15553
intro 15554
dne 15555
mp 1414 15550 15556
intro 15557
mp 1412 3748 3748
intro 15559
intro 15560
mp 1416 3748 15561
intro 15562
dne 15563
mp 1412 15558 15564
intro 15565
mp 1417 15566 3748
mp 479 3748 15567
intro 15568
gen 15569
mp 1419 15525 15570
intro 15571
dne 15572
intro 15573
gen 15574
intro 15575
gen 15576
mp 15489 15500 15577
mp 1737 15485 15578
intro 15579
imp 13330 12555
imp 12791 12568
imp 15582 89
imp 15583 89
imp 12497 15584
imp 15585 89
imp 15586 89
imp 13337 15587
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
imp 13336 15601
imp 15602 89
imp 15581 15603
imp 15604 89
= 3460 0
imp 13461 15606
+ 351 389
* 59 15608
= 15609 17
imp 15610 89
imp 417 15611
imp 15612 89
imp 15613 89
imp 13433 15614
imp 15615 89
imp 15616 89
imp 12861 15617
imp 15618 89
imp 15619 89
imp 13467 15620
imp 15621 89
imp 15622 89
all 15623
imp 15624 89
imp 15625 89
all 15626
imp 15627 89
imp 15628 89
all 15629
imp 15630 89
imp 15631 89
all 15632
imp 15633 89
imp 13466 15634
imp 15635 89
imp 15607 15636
imp 15637 89
imp 13619 12143
+ 312 351
* 59 15640
= 15641 17
imp 15642 89
imp 417 15643
imp 15644 89
imp 15645 89
imp 13591 15646
imp 15647 89
imp 15648 89
imp 12996 15649
imp 15650 89
imp 15651 89
imp 13625 15652
imp 15653 89
imp 15654 89
all 15655
imp 15656 89
imp 15657 89
all 15658
imp 15659 89
imp 15660 89
all 15661
imp 15662 89
imp 15663 89
all 15664
imp 15665 89
imp 13624 15666
imp 15667 89
imp 15639 15668
imp 15669 89
* 310 1
* 391 15671
* 15672 247
* 352 17
= 15673 15674
+ 11512 1
= 15676 11048
imp 15677 89
all 15678
imp 15679 89
+ 11053 11511
= 17 15681
imp 15682 89
all 15683
imp 15684 89
imp 15685 89
imp 15680 15686
imp 15687 89
imp 15688 89
imp 13063 15689
imp 15690 89
imp 15691 89
imp 266 15692
imp 15693 89
imp 15694 89
all 15695
imp 15696 89
imp 15697 89
all 15698
imp 15699 89
+ 11539 1
= 15701 1933
imp 15702 89
all 15703
imp 15704 89
+ 1938 11538
= 17 15706
imp 15707 89
all 15708
imp 15709 89
imp 15710 89
imp 15705 15711
imp 15712 89
imp 15713 89
imp 1930 15714
imp 15715 89
imp 15716 89
imp 266 15717
imp 15718 89
imp 15719 89
all 15720
imp 15721 89
imp 15722 89
all 15723
imp 15724 89
+ 11568 1
= 15726 1599
imp 15727 89
all 15728
imp 15729 89
+ 1604 11567
= 17 15731
imp 15732 89
all 15733
imp 15734 89
imp 15735 89
imp 15730 15736
imp 15737 89
imp 15738 89
imp 1596 15739
imp 15740 89
imp 15741 89
imp 266 15742
imp 15743 89
imp 15744 89
all 15745
imp 15746 89
imp 15747 89
all 15748
imp 15749 89
+ 390 310
= 15751 352
+ 352 390
= 15753 313
* 1486 389
s 15755
+ 15756 1
= 15757 1670
imp 15758 89
all 15759
imp 15760 89
+ 1675 15755
= 17 15762
imp 15763 89
all 15764
imp 15765 89
imp 15766 89
imp 15761 15767
imp 15768 89
imp 15769 89
imp 1667 15770
imp 15771 89
imp 15772 89
imp 266 15773
imp 15774 89
imp 15775 89
all 15776
imp 15777 89
imp 15778 89
all 15779
imp 15780 89
= 388 1933
imp 15782 89
all 15783
imp 15784 89
+ 1938 112
= 17 15786
imp 15787 89
all 15788
imp 15789 89
imp 15790 89
imp 15785 15791
imp 15792 89
imp 15793 89
imp 1930 15794
imp 15795 89
imp 15796 89
imp 266 15797
imp 15798 89
imp 15799 89
all 15800
imp 15801 89
imp 15802 89
all 15803
imp 15804 89
* 15674 1
* 15806 1696
= 15807 11511
= 13718 313
imp 15809 89
all 15810
imp 15811 89
= 1696 0
imp 15812 15813
= 2722 1053
imp 15815 89
all 15816
imp 15817 89
+ 1486 112
= 15819 1167
= 350 12971
imp 15821 89
all 15822
imp 15823 89
+ 12976 127
= 17 15825
imp 15826 89
all 15827
imp 15828 89
imp 15829 89
imp 15824 15830
imp 15831 89
imp 15832 89
imp 12968 15833
imp 15834 89
imp 15835 89
imp 266 15836
imp 15837 89
imp 15838 89
all 15839
imp 15840 89
imp 15841 89
all 15842
imp 15843 89
+ 341 312
* 59 15845
= 15846 17
imp 15847 89
imp 417 15848
imp 15849 89
imp 15850 89
imp 15844 15851
imp 15852 89
imp 15853 89
imp 13763 15854
imp 15855 89
imp 15856 89
imp 15820 15857
imp 15858 89
imp 15859 89
all 15860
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
imp 15818 15871
imp 15872 89
imp 15814 15873
imp 15874 89
imp 15808 15875
imp 15805 15876
imp 15750 15877
imp 15781 15878
imp 15754 15879
+ 313 352
= 15881 1053
* 1167 351
s 15883
+ 15884 1
= 15885 12472
imp 15886 89
all 15887
imp 15888 89
+ 12477 15883
= 17 15890
imp 15891 89
all 15892
imp 15893 89
imp 15894 89
imp 15889 15895
imp 15896 89
imp 15897 89
imp 12469 15898
imp 15899 89
imp 15900 89
imp 266 15901
imp 15902 89
imp 15903 89
all 15904
imp 15905 89
imp 15906 89
all 15907
imp 15908 89
= 388 1599
imp 15910 89
all 15911
imp 15912 89
+ 1604 112
= 17 15914
imp 15915 89
all 15916
imp 15917 89
imp 15918 89
imp 15913 15919
imp 15920 89
imp 15921 89
imp 1596 15922
imp 15923 89
imp 15924 89
imp 266 15925
imp 15926 89
imp 15927 89
all 15928
imp 15929 89
imp 15930 89
all 15931
imp 15932 89
= 12563 11538
+ 1597 1
= 15935 1053
imp 15936 89
all 15937
imp 15938 89
= 12562 0
imp 15939 15940
= 3779 1521
imp 15942 89
all 15943
imp 15944 89
+ 1167 112
= 15946 1130
= 169 2868
imp 15948 89
all 15949
imp 15950 89
imp 15951 306
all 15952
all 15953
s 2903
* 15955 5
s 15956
= 311 15957
imp 15958 89
all 15959
imp 15960 89
* 1 15957
+ 15962 248
= 17 15963
imp 15964 89
all 15965
imp 15966 89
imp 15967 89
imp 15961 15968
imp 15969 89
imp 15970 89
imp 15954 15971
imp 15972 89
imp 15973 89
imp 266 15974
imp 15975 89
imp 15976 89
all 15977
imp 15978 89
imp 15979 89
all 15980
imp 15981 89
= 350 13738
imp 15983 89
all 15984
imp 15985 89
+ 13743 127
= 17 15987
imp 15988 89
all 15989
imp 15990 89
imp 15991 89
imp 15986 15992
imp 15993 89
imp 15994 89
imp 13735 15995
imp 15996 89
imp 15997 89
imp 266 15998
imp 15999 89
imp 16000 89
all 16001
imp 16002 89
imp 16003 89
all 16004
imp 16005 89
+ 267 341
* 59 16007
= 16008 17
imp 16009 89
imp 417 16010
imp 16011 89
imp 16012 89
imp 16006 16013
imp 16014 89
imp 16015 89
imp 15982 16016
imp 16017 89
imp 16018 89
imp 15947 16019
imp 16020 89
imp 16021 89
all 16022
imp 16023 89
imp 16024 89
all 16025
imp 16026 89
imp 16027 89
all 16028
imp 16029 89
imp 16030 89
all 16031
imp 16032 89
imp 15945 16033
imp 16034 89
imp 15941 16035
imp 16036 89
imp 15934 16037
imp 15933 16038
imp 12791 16039
imp 15909 16040
imp 15882 16041
all 16042
+ 1053 313
= 16044 1521
= 388 1670
imp 16046 89
all 16047
imp 16048 89
+ 1675 112
= 17 16050
imp 16051 89
all 16052
imp 16053 89
imp 16054 89
imp 16049 16055
imp 16056 89
imp 16057 89
imp 1667 16058
imp 16059 89
imp 16060 89
imp 266 16061
imp 16062 89
imp 16063 89
all 16064
imp 16065 89
imp 16066 89
all 16067
imp 16068 89
+ 1668 1
= 16070 1521
imp 16071 89
all 16072
imp 16073 89
= 15608 0
imp 16074 16075
= 5283 1486
imp 16077 89
all 16078
imp 16079 89
+ 1130 112
= 16081 2531
= 169 2453
imp 16083 89
all 16084
imp 16085 89
imp 16086 306
all 16087
all 16088
s 2191
* 16090 5
s 16091
= 311 16092
imp 16093 89
all 16094
imp 16095 89
* 1 16092
+ 16097 248
= 17 16098
imp 16099 89
all 16100
imp 16101 89
imp 16102 89
imp 16096 16103
imp 16104 89
imp 16105 89
imp 16089 16106
imp 16107 89
imp 16108 89
imp 266 16109
imp 16110 89
imp 16111 89
all 16112
imp 16113 89
imp 16114 89
all 16115
imp 16116 89
= 350 15957
imp 16118 89
all 16119
imp 16120 89
+ 15962 127
= 17 16122
imp 16123 89
all 16124
imp 16125 89
imp 16126 89
imp 16121 16127
imp 16128 89
imp 16129 89
imp 15954 16130
imp 16131 89
imp 16132 89
imp 266 16133
imp 16134 89
imp 16135 89
all 16136
imp 16137 89
imp 16138 89
all 16139
imp 16140 89
+ 1045 267
* 59 16142
= 16143 17
imp 16144 89
imp 417 16145
imp 16146 89
imp 16147 89
imp 16141 16148
imp 16149 89
imp 16150 89
imp 16117 16151
imp 16152 89
imp 16153 89
imp 16082 16154
imp 16155 89
imp 16156 89
all 16157
imp 16158 89
imp 16159 89
all 16160
imp 16161 89
imp 16162 89
all 16163
imp 16164 89
imp 16165 89
all 16166
imp 16167 89
imp 16080 16168
imp 16169 89
imp 16076 16170
imp 16171 89
imp 15610 16172
imp 16069 16173
imp 13433 16174
imp 12861 16175
imp 16045 16176
all 16177
all 16178
+ 12470 1
= 16180 1486
imp 16181 89
all 16182
imp 16183 89
= 15640 0
imp 16184 16185
= 2169 1167
imp 16187 89
all 16188
imp 16189 89
+ 2531 112
= 16191 2397
= 169 3527
imp 16193 89
all 16194
imp 16195 89
imp 16196 306
all 16197
all 16198
s 2868
* 16200 5
s 16201
= 311 16202
imp 16203 89
all 16204
imp 16205 89
* 1 16202
+ 16207 248
= 17 16208
imp 16209 89
all 16210
imp 16211 89
imp 16212 89
imp 16206 16213
imp 16214 89
imp 16215 89
imp 16199 16216
imp 16217 89
imp 16218 89
imp 266 16219
imp 16220 89
imp 16221 89
all 16222
imp 16223 89
imp 16224 89
all 16225
imp 16226 89
= 350 16092
imp 16228 89
all 16229
imp 16230 89
+ 16097 127
= 17 16232
imp 16233 89
all 16234
imp 16235 89
imp 16236 89
imp 16231 16237
imp 16238 89
imp 16239 89
imp 16089 16240
imp 16241 89
imp 16242 89
imp 266 16243
imp 16244 89
imp 16245 89
all 16246
imp 16247 89
imp 16248 89
all 16249
imp 16250 89
+ 1166 1045
* 59 16252
= 16253 17
imp 16254 89
imp 417 16255
imp 16256 89
imp 16257 89
imp 16251 16258
imp 16259 89
imp 16260 89
imp 16227 16261
imp 16262 89
imp 16263 89
imp 16192 16264
imp 16265 89
imp 16266 89
all 16267
imp 16268 89
imp 16269 89
all 16270
imp 16271 89
imp 16272 89
all 16273
imp 16274 89
imp 16275 89
all 16276
imp 16277 89
imp 16190 16278
imp 16279 89
imp 16186 16280
imp 16281 89
imp 15642 16282
imp 417 16283
imp 13591 16284
imp 12996 16285
imp 13625 16286
all 16287
all 16288
all 16289
+ 12834 1
= 16291 1167
imp 16292 89
all 16293
imp 16294 89
imp 16295 1112
= 2852 1130
imp 16297 89
all 16298
imp 16299 89
+ 2397 112
= 16301 2903
= 169 2418
imp 16303 89
all 16304
imp 16305 89
imp 16306 306
all 16307
all 16308
s 2453
* 16310 5
s 16311
= 311 16312
imp 16313 89
all 16314
imp 16315 89
* 1 16312
+ 16317 248
= 17 16318
imp 16319 89
all 16320
imp 16321 89
imp 16322 89
imp 16316 16323
imp 16324 89
imp 16325 89
imp 16309 16326
imp 16327 89
imp 16328 89
imp 266 16329
imp 16330 89
imp 16331 89
all 16332
imp 16333 89
imp 16334 89
all 16335
imp 16336 89
= 350 16202
imp 16338 89
all 16339
imp 16340 89
+ 16207 127
= 17 16342
imp 16343 89
all 16344
imp 16345 89
imp 16346 89
imp 16341 16347
imp 16348 89
imp 16349 89
imp 16199 16350
imp 16351 89
imp 16352 89
imp 266 16353
imp 16354 89
imp 16355 89
all 16356
imp 16357 89
imp 16358 89
all 16359
imp 16360 89
imp 16361 1200
imp 16362 89
imp 16363 89
imp 16337 16364
imp 16365 89
imp 16366 89
imp 16302 16367
imp 16368 89
imp 16369 89
all 16370
imp 16371 89
imp 16372 89
all 16373
imp 16374 89
imp 16375 89
all 16376
imp 16377 89
imp 16378 89
all 16379
imp 16380 89
imp 16300 16381
imp 16382 89
imp 16296 16383
imp 16384 89
imp 1106 16385
imp 417 16386
imp 15844 16387
imp 13763 16388
imp 15820 16389
all 16390
all 16391
all 16392
all 16393
= 1043 1130
+ 12969 1
= 16396 389
imp 16397 89
all 16398
imp 16399 89
imp 16400 1112
= 1114 2531
imp 16402 89
all 16403
imp 16404 89
= 1119 2191
= 169 3203
imp 16407 89
all 16408
imp 16409 89
imp 16410 306
all 16411
all 16412
s 3527
* 16414 5
s 16415
= 311 16416
imp 16417 89
all 16418
imp 16419 89
* 1 16416
+ 16421 248
= 17 16422
imp 16423 89
all 16424
imp 16425 89
imp 16426 89
imp 16420 16427
imp 16428 89
imp 16429 89
imp 16413 16430
imp 16431 89
imp 16432 89
imp 266 16433
imp 16434 89
imp 16435 89
all 16436
imp 16437 89
imp 16438 89
all 16439
imp 16440 89
imp 16441 1203
imp 16442 89
imp 16443 89
imp 16406 16444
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
imp 16455 89
all 16456
imp 16457 89
imp 16405 16458
imp 16459 89
imp 16401 16460
imp 16461 89
imp 1106 16462
imp 417 16463
imp 1104 16464
imp 15982 16465
imp 16395 16466
all 16467
all 16468
all 16469
all 16470
all 16471
spec 1235 352 3748
spec 16472 390 16473
spec 16394 247 16474
spec 16290 310 16475
spec 16179 15674 16476
spec 16043 391 16477
spec 15880 15671 16478
= 15753 1
+ 390 248
s 16481
+ 352 389
s 16483
= 16484 193
refl 16482
law 16486
subst 16485 16481 351 3748 16487
+ 51 9801
+ 51 16489
= 1 16484
= 16484 1
+ 16489 51
+ 389 351
+ 51 16494
+ 16495 51
= 16496 1
+ 9801 51
+ 51 16498
+ 16494 51
+ 51 16500
= 16501 470
= 16500 1
+ 51 389
+ 248 16504
+ 389 470
+ 51 1114
= 16506 16507
+ 351 8
+ 5 3720
= 16509 16510
all 16511
spec 34 248 3748
spec 16512 51 16513
spec 16508 389 16514
+ 389 51
+ 248 16516
+ 351 51
+ 389 16518
= 16519 1114
+ 1 351
= 3720 16521
spec 15 389 3748
spec 16522 51 16523
refl 16517
law 16525
subst 16520 16516 16504 16524 16526
+ 16494 1
+ 389 3720
= 16528 16529
+ 351 5
+ 16531 1
= 16532 16509
all 16533
spec 23 248 3748
spec 16534 389 16535
spec 16530 51 16536
subst 16503 16517 16505 16527 16537
subst 16503 16505 16489 16515 16538
refl 16499
law 16540
subst 16502 16498 16489 16539 16541
+ 16495 1
+ 51 16528
= 16543 16544
+ 51 5
+ 16546 1
+ 51 8
= 16547 16548
all 16549
spec 23 51 3748
spec 16550 9801 16551
spec 16545 51 16552
subst 16497 16499 16490 16542 16553
s 16489
= 1 16496
+ 16489 0
s 16557
+ 16495 0
s 16559
= 16560 193
add0 16489
law 16562
refl 16558
law 16564
subst 16561 16557 16489 16563 16565
addS 16489 0
law 16567
subst 16497 16558 16555 16566 16568
refl 16493
law 16570
subst 16556 16493 16555 16569 16571
= 16483 1
+ 16504 248
+ 51 351
+ 16575 389
= 16576 1
+ 51 12562
+ 51 15608
= 16579 470
spec 16522 248 16523
refl 16578
law 16582
subst 16580 12562 9801 16581 16583
+ 16575 1
+ 51 3720
= 16585 16586
spec 16550 389 16551
spec 16587 248 16588
subst 16577 16578 16489 16584 16589
+ 1 389
= 16483 16591
= 352 1
= 1 16518
= 16518 1
+ 389 0
s 16596
+ 351 0
s 16598
= 16599 193
add0 389
law 16601
refl 16597
law 16603
subst 16600 16596 389 16602 16604
addS 389 0
law 16606
subst 16595 16597 390 16605 16607
refl 16516
law 16609
subst 16594 16516 390 16608 16610
subst 16593 16516 16504 16524 16611
refl 16481
law 16613
subst 16592 390 16504 16612 16614
subst 16573 16574 16489 16590 16615
subst 16485 16481 16489 16616 16487
subst 16492 16555 16493 16572 16617
subst 16492 16493 16490 16554 16618
subst 16491 16482 16490 16619 16487
+ 51 248
+ 16504 16621
+ 16575 16504
= 16623 1
+ 389 16621
+ 51 16625
+ 351 16504
+ 51 16627
= 16628 470
= 16627 1
+ 351 470
= 16631 16586
+ 312 8
+ 5 2517
= 16633 16634
all 16635
spec 34 389 3748
spec 16636 51 16637
spec 16632 248 16638
subst 16630 16578 16489 16584 16639
refl 16626
law 16641
subst 16629 16625 16489 16640 16642
spec 16587 16621 16588
subst 16624 16626 16490 16643 16644
+ 16504 310
+ 16575 390
= 16647 16585
= 390 1
+ 248 51
= 1114 16591
spec 15 248 3748
spec 16651 51 16652
= 1 16516
= 16516 1
+ 248 0
s 16656
= 16597 193
add0 248
law 16659
refl 16657
law 16661
subst 16658 16656 248 16660 16662
addS 248 0
law 16664
subst 16655 16657 310 16663 16665
refl 16650
law 16667
subst 16654 16650 310 16666 16668
subst 16649 16650 16621 16653 16669
refl 16646
law 16671
subst 16648 310 16621 16670 16672
+ 1 390
= 15753 16674
refl 15751
law 16676
subst 16675 390 16504 16612 16677
subst 16480 16646 16622 16673 16678
subst 16480 16622 16490 16645 16679
subst 16480 16490 16482 16620 16680
subst 16480 16482 352 16488 16681
mp 15752 16479 16682
imp 1485 10441
imp 16684 89
imp 16685 89
imp 266 16686
imp 16687 89
imp 16688 89
all 16689
imp 16690 89
imp 16691 89
all 16692
imp 16693 89
* 1486 112
s 16695
+ 16696 1
= 16697 1670
imp 16698 89
all 16699
imp 16700 89
+ 1675 16695
= 17 16702
imp 16703 89
all 16704
imp 16705 89
imp 16706 89
imp 16701 16707
imp 16708 89
imp 16709 89
imp 1667 16710
imp 16711 89
imp 16712 89
imp 266 16713
imp 16714 89
imp 16715 89
all 16716
imp 16717 89
imp 16718 89
all 16719
imp 16720 89
imp 16694 16721
spec 1037 351 3748
spec 16722 17 16723
mp 1806 16724 3748
mp 15750 16683 16725
* 1521 112
s 16727
+ 16728 1
= 16729 1599
imp 16730 89
all 16731
imp 16732 89
+ 1604 16727
= 17 16734
imp 16735 89
all 16736
imp 16737 89
imp 16738 89
imp 16733 16739
imp 16740 89
imp 16741 89
imp 1596 16742
imp 16743 89
imp 16744 89
imp 266 16745
imp 16746 89
imp 16747 89
all 16748
imp 16749 89
imp 16750 89
all 16751
imp 16752 89
imp 14609 16753
spec 1037 389 3748
spec 16754 5 16755
mp 1830 16756 3748
mp 15725 16726 16757
* 1053 112
s 16759
+ 16760 1
= 16761 1933
imp 16762 89
all 16763
imp 16764 89
+ 1938 16759
= 17 16766
imp 16767 89
all 16768
imp 16769 89
imp 16770 89
imp 16765 16771
imp 16772 89
imp 16773 89
imp 1930 16774
imp 16775 89
imp 16776 89
imp 266 16777
imp 16778 89
imp 16779 89
all 16780
imp 16781 89
imp 16782 89
all 16783
imp 16784 89
imp 14985 16785
spec 1037 248 3748
spec 16786 1 16787
mp 14572 16788 3748
mp 15700 16758 16789
* 15674 391
* 16791 1696
= 16792 1
* 5 15671
* 16794 127
* 390 16795
* 391 1
* 16797 112
* 310 16798
+ 16796 16799
* 17 391
* 16801 248
* 352 16802
* 15674 5
* 16804 127
* 390 16805
+ 16803 16806
= 16807 1
* 390 17
* 310 17
+ 16809 16810
* 352 112
* 390 112
+ 16812 16813
* 193 112
= 16814 16815
= 1 312
= 1 16483
subst 16818 16481 351 3748 16614
refl 351
law 16820
subst 16817 351 16481 16819 16821
= 16814 1
+ 9512 14688
+ 17 16824
+ 17 16825
* 16482 17
* 16484 112
= 1 16828
= 16828 1
* 16490 17
+ 51 16495
* 16832 112
= 16833 1
* 16489 17
+ 11155 16835
* 16495 112
+ 11117 16837
= 16838 1
+ 17 16835
+ 112 16837
= 16841 113
= 16837 1
* 9801 17
+ 11155 16844
* 16494 112
+ 11117 16846
= 16847 1
+ 17 16844
+ 112 16846
= 16850 113
= 16846 1
+ 9557 14695
+ 14677 15373
= 16854 1
+ 9512 14695
+ 10733 15373
+ 10733 1
= 16857 16858
refl 16856
law 16860
subst 16859 14695 14688 15378 16861
+ 1 15373
= 16854 16863
refl 16853
law 16865
subst 16864 9557 9512 14683 16866
subst 16855 16856 16824 16862 16867
* 16494 1
+ 14656 14655
= 16869 16870
* 16531 1
+ 14655 59
= 16872 16873
all 16874
spec 80 248 3748
spec 16875 389 16876
spec 16871 17 16877
subst 16852 16853 16824 16868 16878
refl 16849
law 16880
subst 16851 16844 16824 16879 16881
+ 1 16846
= 16847 16883
spec 56 17 3748
refl 16845
law 16886
subst 16884 11155 17 16885 16887
subst 16848 16849 16825 16882 16888
* 16495 1
+ 55 16869
= 16890 16891
* 16546 1
+ 55 59
= 16893 16894
all 16895
spec 80 51 3748
spec 16896 9801 16897
spec 16892 17 16898
subst 16843 16845 16825 16889 16899
refl 16840
law 16901
subst 16842 16835 16825 16900 16902
+ 1 16837
= 16838 16904
refl 16836
law 16906
subst 16905 11155 17 16885 16907
subst 16839 16840 16826 16903 16908
* 16832 1
+ 55 16890
= 16910 16911
spec 16896 16489 16897
spec 16912 17 16913
subst 16834 16836 16826 16909 16914
= 16828 9629
refl 16827
law 16917
subst 16916 16482 16490 16619 16918
subst 16830 16831 16826 16915 16919
subst 16829 16827 16826 16920 16918
+ 17 14688
+ 17 9512
+ 16922 16923
+ 112 10794
+ 112 10733
+ 16925 16926
= 16927 1
+ 14688 16923
+ 17 16929
+ 10794 16926
+ 112 16931
= 16932 113
= 16931 1
+ 14688 9512
+ 17 16935
+ 10794 10733
+ 112 16937
= 16938 113
+ 10794 1
+ 1 10794
= 16940 16941
spec 15 14688 3748
spec 16942 9512 16943
refl 16936
law 16945
subst 16939 16935 16824 16944 16946
+ 10794 113
+ 112 16940
= 16948 16949
* 127 312
+ 16951 8
+ 16951 1
+ 5 16953
= 16952 16954
all 16955
spec 34 14688 3748
spec 16956 17 16957
spec 16950 9512 16958
subst 16934 16936 16825 16947 16959
refl 16930
law 16961
subst 16933 16929 16825 16960 16962
+ 16925 1
= 16964 16949
+ 127 5
+ 16966 1
+ 127 8
= 16967 16968
all 16969
spec 23 17 3748
spec 16970 14688 16971
spec 16965 16923 16972
subst 16928 16930 16826 16963 16973
+ 16922 16810
+ 16925 16813
= 16976 16964
= 16813 1
* 16621 17
* 16504 112
= 16980 1
+ 11155 9557
+ 11117 14677
= 16983 1
+ 17 9557
+ 112 14677
= 16986 113
refl 16985
law 16988
subst 16987 9557 9512 14683 16989
+ 1 14677
= 16983 16991
refl 16982
law 16993
subst 16992 11155 17 16885 16994
subst 16984 16985 16923 16990 16995
* 16504 1
+ 55 14656
= 16997 16998
spec 16896 248 16897
spec 16999 17 17000
subst 16981 16982 16923 16996 17001
= 16813 9629
refl 16810
law 17004
subst 17003 310 16621 16670 17005
subst 16978 16979 16923 17002 17006
refl 16975
law 17008
subst 16977 16810 16923 17007 17009
+ 1 16813
= 16814 17011
= 16812 1
* 16504 17
* 16575 112
= 17015 1
+ 11155 14695
+ 11117 15373
= 17018 1
+ 17 14695
+ 112 15373
= 17021 113
refl 17020
law 17023
subst 17022 14695 14688 15378 17024
= 17018 16863
refl 17017
law 17027
subst 17026 11155 17 16885 17028
subst 17019 17020 16922 17025 17029
* 16575 1
+ 55 14655
= 17031 17032
spec 16896 389 16897
spec 17033 17 17034
subst 17016 17017 16922 17030 17035
= 16812 9629
refl 16809
law 17038
subst 17037 390 16504 16612 17039
subst 17013 17014 16922 17036 17040
refl 16811
law 17042
subst 17012 16809 16922 17041 17043
subst 16823 16975 16924 17010 17044
subst 16823 16924 16826 16974 17045
subst 16823 16826 16827 16921 17046
subst 16816 16481 351 16822 17047
* 352 1
+ 17049 16806
= 17050 16814
= 1 16802
+ 389 310
= 17053 351
imp 13501 1112
imp 2752 14466
imp 17056 89
imp 17057 89
imp 13508 17058
imp 17059 89
imp 17060 89
all 17061
imp 17062 89
imp 17063 89
all 17064
imp 17065 89
imp 17066 89
all 17067
imp 17068 89
imp 17069 89
all 17070
imp 17071 89
imp 13506 17072
imp 17073 89
imp 17055 17074
imp 17075 89
+ 351 390
= 17077 312
* 70 248
= 17079 112
imp 15805 17080
imp 1806 17081
imp 14763 17082
imp 17078 17083
imp 14798 17084
+ 312 352
= 17086 341
= 2559 127
imp 15933 17088
imp 2242 17089
imp 14907 17090
imp 17087 17091
imp 14881 17092
all 17093
+ 341 313
= 17095 267
imp 16069 2482
imp 1194 17097
imp 1157 17098
imp 17096 17099
imp 14948 17100
all 17101
all 17102
imp 417 1196
imp 13532 17104
imp 2752 17105
imp 13508 17106
imp 15032 17107
all 17108
all 17109
all 17110
imp 15045 1112
imp 6842 1200
imp 17113 89
imp 17114 89
imp 4040 17115
imp 17116 89
imp 17117 89
imp 15051 17118
imp 17119 89
imp 17120 89
all 17121
imp 17122 89
imp 17123 89
all 17124
imp 17125 89
imp 17126 89
all 17127
imp 17128 89
imp 17129 89
all 17130
imp 17131 89
imp 15050 17132
imp 17133 89
imp 17112 17134
imp 17135 89
imp 2558 1453
imp 3823 17137
imp 14774 17138
imp 17136 17139
all 17140
all 17141
all 17142
all 17143
= 4131 389
imp 17145 89
all 17146
imp 17147 89
imp 17148 1112
= 1114 1158
imp 17150 89
all 17151
imp 17152 89
= 1119 2190
imp 4165 1203
imp 17155 89
imp 17156 89
imp 17154 17157
imp 17158 89
imp 17159 89
all 17160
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
imp 17153 17171
imp 17172 89
imp 17149 17173
imp 17174 89
= 1043 1129
imp 14833 1454
imp 17176 17177
imp 17175 17178
all 17179
all 17180
all 17181
all 17182
all 17183
spec 1463 351 3748
spec 17184 389 17185
spec 17144 127 17186
spec 17111 310 17187
spec 17103 17 17188
spec 17094 5 17189
spec 17085 15671 17190
mp 17076 17191 3748
= 17077 1
subst 16818 16481 16489 16616 16614
= 17077 3720
refl 17053
law 17196
subst 17195 310 16621 16670 17197
subst 17193 16625 16489 16640 17198
subst 17193 16489 16481 17194 17199
subst 17193 16481 351 3748 17200
mp 17054 17192 17201
mp 1806 17202 3748
mp 1830 17203 3748
mp 15700 17204 16789
refl 16795
law 17206
subst 17052 16795 17 17205 17207
* 390 1
+ 16812 17209
= 17210 16814
= 1 16805
= 16481 351
imp 13560 2403
imp 13591 2486
imp 17215 89
imp 17216 89
imp 2752 17217
imp 17218 89
imp 17219 89
imp 13567 17220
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
imp 17231 89
all 17232
imp 17233 89
imp 13565 17234
imp 17235 89
imp 17214 17236
imp 17237 89
= 3779 313
imp 17239 89
all 17240
imp 17241 89
imp 17242 1112
= 2722 341
imp 17244 89
all 17245
imp 17246 89
= 15819 1166
imp 15844 1200
imp 17249 89
imp 17250 89
imp 3823 17251
imp 17252 89
imp 17253 89
imp 17248 17254
imp 17255 89
imp 17256 89
all 17257
imp 17258 89
imp 17259 89
all 17260
imp 17261 89
imp 17262 89
all 17263
imp 17264 89
imp 17265 89
all 17266
imp 17267 89
imp 17247 17268
imp 17269 89
imp 17243 17270
imp 17271 89
= 16483 312
* 15806 127
= 17274 112
imp 14985 17275
imp 15750 17276
imp 14763 17277
imp 17273 17278
imp 17272 17279
= 5283 1053
imp 17281 89
all 17282
imp 17283 89
imp 17284 6507
= 3779 267
imp 17286 89
all 17287
imp 17288 89
= 15946 1129
imp 16006 6551
imp 17291 89
imp 17292 89
imp 14833 17293
imp 17294 89
imp 17295 89
imp 17290 17296
imp 17297 89
imp 17298 89
all 17299
imp 17300 89
imp 17301 89
all 17302
imp 17303 89
imp 17304 89
all 17305
imp 17306 89
imp 17307 89
all 17308
imp 17309 89
imp 17289 17310
imp 17311 89
imp 17285 17312
imp 17313 89
+ 313 351
= 17315 341
= 1549 127
imp 14609 17317
imp 12791 17318
imp 14907 17319
imp 17316 17320
imp 17314 17321
all 17322
= 2169 1521
imp 17324 89
all 17325
imp 17326 89
imp 17327 6522
= 5283 1045
imp 17329 89
all 17330
imp 17331 89
= 16081 1158
imp 16141 6848
imp 17334 89
imp 17335 89
imp 2218 17336
imp 17337 89
imp 17338 89
imp 17333 17339
imp 17340 89
imp 17341 89
all 17342
imp 17343 89
imp 17344 89
all 17345
imp 17346 89
imp 17347 89
all 17348
imp 17349 89
imp 17350 89
all 17351
imp 17352 89
imp 17332 17353
imp 17354 89
imp 17328 17355
imp 17356 89
+ 1053 312
= 17358 267
imp 16694 2560
imp 13433 17360
imp 1157 17361
imp 17359 17362
imp 17357 17363
all 17364
all 17365
= 2852 1486
imp 17367 89
all 17368
imp 17369 89
imp 17370 6820
= 2169 1166
imp 17372 89
all 17373
imp 17374 89
= 16191 1121
imp 16251 7020
imp 17377 89
imp 17378 89
imp 2895 17379
imp 17380 89
imp 17381 89
imp 17376 17382
imp 17383 89
imp 17384 89
all 17385
imp 17386 89
imp 17387 89
all 17388
imp 17389 89
imp 17390 89
all 17391
imp 17392 89
imp 17393 89
all 17394
imp 17395 89
imp 17375 17396
imp 17397 89
imp 17371 17398
imp 17399 89
imp 417 2482
imp 13591 17401
imp 2752 17402
imp 13567 17403
imp 17400 17404
all 17405
all 17406
all 17407
= 4006 1167
imp 17409 89
all 17410
imp 17411 89
imp 17412 1112
= 2852 1129
imp 17414 89
all 17415
imp 17416 89
= 16301 2405
imp 4040 16364
imp 17419 89
imp 17420 89
imp 17418 17421
imp 17422 89
imp 17423 89
all 17424
imp 17425 89
imp 17426 89
all 17427
imp 17428 89
imp 17429 89
all 17430
imp 17431 89
imp 17432 89
all 17433
imp 17434 89
imp 17417 17435
imp 17436 89
imp 17413 17437
imp 17438 89
imp 15844 1453
imp 3823 17440
imp 17248 17441
imp 17439 17442
all 17443
all 17444
all 17445
all 17446
spec 17184 390 17185
spec 17447 112 17448
spec 17408 248 17449
spec 17366 17 17450
spec 17323 391 17451
spec 17280 1 17452
mp 17238 17453 3748
mp 17213 17454 3748
mp 1806 17455 3748
mp 15725 17456 16757
mp 14572 17457 3748
refl 16798
law 17459
subst 17212 16798 17 17458 17460
subst 17211 17 16798 17461 17043
subst 17051 17 16795 17208 17462
subst 16808 16811 15674 17048 17463
* 1 9515
* 5 2117
* 1 17466
* 112 9662
* 5 17468
* 1 17469
* 5 10733
* 1 17471
* 1 9510
* 5 9496
* 1 17474
* 127 9662
* 5 17476
* 1 17477
* 5 10841
* 1 17479
+ 17478 17480
+ 17475 17481
+ 17473 17482
+ 17472 17483
+ 17470 17484
+ 17467 17485
+ 17465 17486
= 1 16807
+ 17470 17472
+ 17467 17489
+ 17465 17490
+ 17483 17491
* 17 9662
* 5 17493
* 389 351
* 248 17495
* 17 17496
* 5 17497
* 17 10875
* 5 17499
+ 17498 17500
+ 17494 17501
+ 14668 17502
* 5 9517
* 17 10841
* 5 17505
* 127 17495
* 17 17507
* 5 17508
* 127 351
* 17 17510
* 5 17511
+ 17509 17512
+ 17506 17513
+ 17504 17514
+ 17503 17515
= 17516 1
+ 17472 17482
+ 17470 17518
+ 17467 17519
+ 17465 17520
+ 17473 17521
+ 17512 17502
+ 17509 17523
+ 17506 17524
+ 17504 17525
+ 14668 17526
= 17527 1
+ 17473 17520
+ 17465 17529
+ 14668 17525
+ 17504 17531
+ 17504 1
= 17532 17533
= 17531 1
+ 17473 17519
+ 17467 17536
+ 14668 17524
+ 17506 17538
+ 17506 1
= 17539 17540
= 17538 1
+ 17473 17518
+ 17470 17543
+ 14668 17523
+ 17509 17545
+ 17509 1
= 17546 17547
+ 17512 1
+ 14668 17549
+ 14668 1
+ 17512 17551
= 17550 17552
* 17 10733
+ 17554 8
+ 17554 1
+ 5 17556
= 17555 17557
all 17558
spec 34 17473 3748
spec 17559 17472 17560
spec 17553 17482 17561
refl 17544
law 17563
subst 17548 17543 17484 17562 17564
+ 14668 17547
+ 17509 17551
= 17566 17567
spec 17559 17470 17560
spec 17568 17518 17569
subst 17542 17544 17485 17565 17570
refl 17537
law 17572
subst 17541 17536 17485 17571 17573
+ 14668 17540
+ 17506 17551
= 17575 17576
spec 17559 17467 17560
spec 17577 17519 17578
subst 17535 17537 17486 17574 17579
refl 17530
law 17581
subst 17534 17529 17486 17580 17582
+ 14668 17533
+ 17504 17551
= 17584 17585
spec 17559 17465 17560
spec 17586 17520 17587
subst 17528 17530 17487 17583 17588
+ 17482 17491
+ 17473 17590
+ 17502 17515
+ 14668 17592
= 17593 17551
= 17592 1
+ 17472 17481
+ 17470 17596
+ 17467 17597
+ 17465 17598
+ 17475 17599
+ 17512 17501
+ 17509 17601
+ 17506 17602
+ 17504 17603
+ 17494 17604
= 17605 1
+ 17475 17598
+ 17465 17607
+ 17494 17603
+ 17504 17609
= 17610 17533
= 17609 1
+ 17475 17597
+ 17467 17613
+ 17494 17602
+ 17506 17615
= 17616 17540
= 17615 1
+ 17475 17596
+ 17470 17619
+ 17494 17601
+ 17509 17621
= 17622 17547
+ 17494 17549
+ 17494 1
+ 17512 17625
= 17624 17626
* 112 17495
* 17 17628
+ 17629 8
+ 17629 1
+ 5 17631
= 17630 17632
all 17633
spec 34 17475 3748
spec 17634 17472 17635
spec 17627 17481 17636
refl 17620
law 17638
subst 17623 17619 17518 17637 17639
+ 17494 17547
+ 17509 17625
= 17641 17642
spec 17634 17470 17635
spec 17643 17596 17644
subst 17618 17620 17519 17640 17645
refl 17614
law 17647
subst 17617 17613 17519 17646 17648
+ 17494 17540
+ 17506 17625
= 17650 17651
spec 17634 17467 17635
spec 17652 17597 17653
subst 17612 17614 17520 17649 17654
refl 17608
law 17656
subst 17611 17607 17520 17655 17657
+ 17494 17533
+ 17504 17625
= 17659 17660
spec 17634 17465 17635
spec 17661 17598 17662
subst 17606 17608 17521 17658 17663
+ 17481 17491
+ 17475 17665
+ 17501 17515
+ 17494 17667
= 17668 17625
= 17667 1
+ 17472 17480
+ 17470 17671
+ 17467 17672
+ 17465 17673
+ 17478 17674
+ 17512 17500
+ 17509 17676
+ 17506 17677
+ 17504 17678
+ 17498 17679
= 17680 1
+ 17478 17673
+ 17465 17682
+ 17498 17678
+ 17504 17684
= 17685 17533
= 17684 1
+ 17478 17672
+ 17467 17688
+ 17498 17677
+ 17506 17690
= 17691 17540
= 17690 1
+ 17478 17671
+ 17470 17694
+ 17498 17676
+ 17509 17696
= 17697 17547
+ 17498 17549
+ 17498 1
+ 17512 17700
= 17699 17701
* 351 312
* 389 17703
* 112 17704
* 17 17705
+ 17706 8
+ 17706 1
+ 5 17708
= 17707 17709
all 17710
spec 34 17478 3748
spec 17711 17472 17712
spec 17702 17480 17713
refl 17695
law 17715
subst 17698 17694 17596 17714 17716
+ 17498 17547
+ 17509 17700
= 17718 17719
spec 17711 17470 17712
spec 17720 17671 17721
subst 17693 17695 17597 17717 17722
refl 17689
law 17724
subst 17692 17688 17597 17723 17725
+ 17498 17540
+ 17506 17700
= 17727 17728
spec 17711 17467 17712
spec 17729 17672 17730
subst 17687 17689 17598 17726 17731
refl 17683
law 17733
subst 17686 17682 17598 17732 17734
+ 17498 17533
+ 17504 17700
= 17736 17737
spec 17711 17465 17712
spec 17738 17673 17739
subst 17681 17683 17599 17735 17740
+ 17480 17491
+ 17478 17742
+ 17500 17515
+ 17498 17744
= 17745 17700
= 17744 1
+ 17480 17490
+ 17465 17748
+ 17500 17514
+ 17504 17750
= 17751 17533
= 17750 1
+ 17480 17489
+ 17467 17754
+ 17500 17513
+ 17506 17756
= 17757 17540
= 17756 1
+ 17480 17472
+ 17470 17760
+ 17500 17512
+ 17509 17762
= 17763 17547
+ 17500 1
+ 1 17500
= 17765 17766
spec 15 17480 3748
spec 17767 17472 17768
refl 17761
law 17770
subst 17764 17760 17671 17769 17771
+ 17500 17547
+ 17509 17765
= 17773 17774
* 112 11009
* 17 17776
+ 17777 8
+ 17777 1
+ 5 17779
= 17778 17780
all 17781
spec 34 17480 3748
spec 17782 17470 17783
spec 17775 17472 17784
subst 17759 17761 17672 17772 17785
refl 17755
law 17787
subst 17758 17754 17672 17786 17788
+ 17500 17540
+ 17506 17765
= 17790 17791
spec 17782 17467 17783
spec 17792 17489 17793
subst 17753 17755 17673 17789 17794
refl 17749
law 17796
subst 17752 17748 17673 17795 17797
+ 17500 17533
+ 17504 17765
= 17799 17800
spec 17782 17465 17783
spec 17801 17490 17802
subst 17747 17749 17674 17798 17803
refl 17743
law 17805
subst 17746 17742 17674 17804 17806
+ 17501 1
+ 17498 17765
= 17808 17809
+ 17706 5
+ 17811 1
= 17812 17707
all 17813
spec 23 17478 3748
spec 17814 17480 17815
spec 17810 17491 17816
subst 17670 17743 17675 17807 17817
subst 17670 17675 17599 17741 17818
refl 17666
law 17820
subst 17669 17665 17599 17819 17821
+ 17502 1
+ 17494 17808
= 17823 17824
+ 17629 5
+ 17826 1
= 17827 17630
all 17828
spec 23 17475 3748
spec 17829 17481 17830
spec 17825 17491 17831
subst 17595 17666 17600 17822 17832
subst 17595 17600 17521 17664 17833
refl 17591
law 17835
subst 17594 17590 17521 17834 17836
+ 17503 1
+ 14668 17823
= 17838 17839
+ 17554 5
+ 17841 1
= 17842 17555
all 17843
spec 23 17473 3748
spec 17844 17482 17845
spec 17840 17491 17846
subst 17517 17591 17522 17837 17847
subst 17517 17522 17487 17589 17848
+ 17483 16799
+ 17503 16806
= 17851 17838
= 16806 1
+ 17465 17472
* 16621 17854
+ 17504 17512
* 16504 17856
= 17857 1
+ 17467 17470
+ 17854 17859
+ 17506 17509
+ 17856 17861
= 17862 1
+ 17472 17859
+ 17465 17864
+ 17512 17861
+ 17504 17866
= 17867 17533
= 17866 1
+ 17472 17470
+ 17467 17870
+ 17512 17509
+ 17506 17872
= 17873 17540
+ 1 17512
= 17549 17875
spec 15 17472 3748
spec 17876 17470 17877
refl 17871
law 17879
subst 17874 17870 17489 17878 17880
+ 17512 17540
+ 17506 17549
= 17882 17883
* 248 312
* 112 17885
* 17 17886
+ 17887 8
+ 17887 1
+ 5 17889
= 17888 17890
all 17891
spec 34 17472 3748
spec 17892 17467 17893
spec 17884 17470 17894
subst 17869 17871 17490 17881 17895
refl 17865
law 17897
subst 17868 17864 17490 17896 17898
+ 17856 1
+ 17504 17549
= 17900 17901
* 17 2117
+ 17903 5
+ 17904 1
+ 17903 8
= 17905 17906
all 17907
spec 23 17465 3748
spec 17908 17472 17909
spec 17902 17859 17910
subst 17863 17865 17491 17899 17911
* 51 17854
* 248 17854
+ 17913 17914
* 51 17856
* 389 17856
+ 17916 17917
= 17918 1
+ 17854 17914
+ 17856 17917
= 17921 17900
= 17917 1
* 248 17465
* 248 17472
+ 17924 17925
* 389 17504
* 389 17512
+ 17927 17928
= 17929 1
+ 17467 17925
+ 17506 17928
= 17932 17540
= 17928 1
* 248 17471
* 1 17935
* 389 17511
* 5 17937
= 17938 59
= 17937 1
* 248 10733
* 5 17941
* 389 17510
* 17 17943
= 17944 70
= 17943 1
* 2117 389
* 10841 1
* 127 14656
= 17948 17949
spec 9548 248 9549
spec 17950 389 17951
* 9619 389
* 389 127
* 17954 351
= 17955 15362
spec 14681 112 14682
refl 17953
law 17958
subst 17956 9619 2117 17957 17959
= 1 17955
* 17954 1
* 389 9519
= 17962 17963
spec 14710 112 14711
spec 17964 389 17965
subst 17961 17953 17941 17966 17959
subst 17946 17953 17947 17960 17967
subst 17946 17947 17468 17952 17968
refl 17942
law 17970
subst 17945 17941 17468 17969 17971
* 2053 10733
spec 14691 10733 14692
* 9544 10733
* 14695 17510
* 1 17510
= 17976 17977
refl 17975
law 17979
subst 17978 9544 2053 14698 17980
= 1 17976
spec 14705 10733 14712
subst 17982 17975 17935 17983 17980
subst 17940 17975 17973 17981 17984
subst 17940 17973 17942 17974 17985
subst 17940 17942 17469 17972 17986
refl 17936
law 17988
subst 17939 17935 17469 17987 17989
* 9531 17471
* 10626 1
* 5 14656
= 17992 17993
spec 86 1 3748
spec 85 248 17995
spec 17994 17471 17996
* 9560 17471
* 15389 17511
* 1 17511
= 17999 18000
spec 14681 1 14682
refl 17998
law 18003
subst 18001 9560 9531 18002 18004
= 1 17999
* 15389 1
* 389 59
= 18007 18008
spec 14710 1 14711
spec 18009 17471 18010
subst 18006 17998 17925 18011 18004
subst 17934 17998 17991 18005 18012
subst 17934 17991 17936 17997 18013
subst 17934 17936 17470 17990 18014
refl 17931
law 18016
subst 17933 17925 17470 18015 18017
+ 1 17928
= 17929 18019
= 17927 1
* 248 9515
* 1 18022
* 389 9517
* 5 18024
= 18025 59
= 18024 1
* 5 9619
* 17 17954
= 18029 70
refl 18028
law 18031
subst 18030 9619 2117 17957 18032
* 2053 112
spec 14691 112 14692
* 9544 112
* 14695 127
= 18037 9533
refl 18036
law 18039
subst 18038 9544 2053 14698 18040
= 1 18037
spec 14705 112 14712
subst 18042 18036 18022 18043 18040
subst 18027 18036 18034 18041 18044
subst 18027 18034 18028 18035 18045
subst 18027 18028 17466 18033 18046
refl 18023
law 18048
subst 18026 18022 17466 18047 18049
* 9531 9515
spec 17994 9515 17996
* 9560 9515
* 15389 9517
* 1 9517
= 18054 18055
refl 18053
law 18057
subst 18056 9560 9531 18002 18058
= 1 18054
spec 18009 9515 18010
subst 18060 18053 17924 18061 18058
subst 18021 18053 18051 18059 18062
subst 18021 18051 18023 18052 18063
subst 18021 18023 17467 18050 18064
refl 17926
law 18066
subst 18020 17924 17467 18065 18067
subst 17930 17931 17859 18018 18068
* 389 17533
+ 17927 14656
= 18070 18071
* 351 8
+ 14706 14655
= 18073 18074
all 18075
spec 74 248 3748
spec 18076 17465 18077
spec 18072 17472 18078
subst 17923 17926 17859 18069 18079
refl 17920
law 18081
subst 17922 17914 17859 18080 18082
+ 1 17917
= 17918 18084
= 17916 1
* 51 17465
* 51 17472
+ 18087 18088
* 51 17504
* 51 17512
+ 18090 18091
= 18092 1
+ 17465 18088
+ 17504 18091
= 18095 17533
spec 56 17472 3748
refl 18094
law 18098
subst 18096 18088 17472 18097 18099
+ 1 18091
= 18092 18101
spec 56 17465 3748
refl 18089
law 18104
subst 18102 18087 17465 18103 18105
subst 18093 18094 17854 18100 18106
* 51 17533
+ 18090 55
= 18108 18109
* 51 8
+ 252 55
= 18111 18112
all 18113
spec 74 51 3748
spec 18114 17465 18115
spec 18110 17472 18116
subst 18086 18089 17854 18107 18117
refl 17915
law 18119
subst 18085 17913 17854 18118 18120
subst 17919 17920 17860 18083 18121
spec 16999 17854 17000
subst 17858 17915 17860 18122 18123
subst 17858 17860 17491 17912 18124
* 16621 16798
* 16504 16805
= 18127 16997
= 16805 1
* 1 10626
+ 64 18130
* 18131 112
* 5 15383
+ 14672 18133
* 18134 127
= 18135 1
* 64 112
* 18130 112
+ 18137 18138
* 14672 127
* 18133 127
+ 18140 18141
= 18142 1
+ 17465 18138
+ 17504 18141
= 18145 17533
= 18141 1
* 10626 112
* 1 18148
* 15383 127
* 5 18150
= 18151 59
= 18150 1
* 5 14677
* 351 127
* 17 18155
= 18156 70
spec 15376 112 15377
refl 18154
law 18159
subst 18157 14677 10733 18158 18160
spec 15386 112 15387
subst 18153 18154 17471 18161 18162
refl 18149
law 18164
subst 18152 18148 17471 18163 18165
* 18133 1
* 5 15384
= 18167 18168
spec 85 10626 17995
spec 18169 112 18170
subst 18147 18149 17472 18166 18171
refl 18144
law 18173
subst 18146 18138 17472 18172 18174
+ 1 18141
= 18142 18176
* 14672 1
* 5 70
= 18178 18179
spec 85 5 17995
spec 18180 112 18181
refl 18139
law 18183
subst 18177 18137 17465 18182 18184
subst 18143 18144 17854 18175 18185
* 18134 1
+ 18178 18167
= 18187 18188
+ 9590 5
* 18190 1
+ 14728 59
= 18191 18192
all 18193
spec 80 64 3748
spec 18194 18130 18195
spec 18189 112 18196
subst 18136 18139 17854 18186 18197
= 16805 9533
= 16804 1
+ 5 10626
* 18201 1
+ 17 15383
* 18203 5
= 18204 1
+ 59 17992
* 15383 5
+ 69 18207
= 18208 1
+ 64 17992
+ 14672 18207
+ 14672 1
= 18211 18212
= 18207 1
* 5 14680
* 17 2084
= 18216 1
* 64 389
spec 18180 389 18181
* 69 351
= 18220 15362
= 70 9574
spec 66 5 3748
spec 18222 1 18223
refl 2559
law 18225
subst 18221 59 64 18224 18226
= 1 18220
spec 9525 1 9526
spec 84 389 18229
subst 18228 2559 18215 18230 18226
subst 18217 2559 18218 18227 18231
subst 18217 18218 18130 18219 18232
* 17 14706
= 18234 70
spec 15376 1 15377
refl 17993
law 18237
subst 18235 14656 14680 18236 18238
spec 15386 1 15387
subst 18214 17993 18215 18239 18240
subst 18214 18215 18130 18233 18241
refl 18210
law 18243
subst 18213 17992 18130 18242 18244
+ 1 18207
= 18208 18246
refl 18206
law 18248
subst 18247 59 64 18224 18249
subst 18209 18210 18131 18245 18250
* 18203 1
+ 70 15384
= 18252 18253
* 135 1
+ 492 59
= 18255 18256
all 18257
spec 80 5 3748
spec 18258 10626 18259
spec 18254 1 18260
subst 18205 18206 18131 18251 18261
= 16804 64
= 15674 1
* 16504 5
* 16575 17
= 18266 1
+ 252 15389
+ 11155 7227
= 18269 1
+ 5 15389
+ 17 7227
= 18272 25
refl 18271
law 18274
subst 18273 15389 10626 15393 18275
+ 1 7227
= 18269 18277
spec 56 5 3748
refl 18268
law 18280
subst 18278 252 5 18279 18281
subst 18270 18271 18201 18276 18282
spec 17033 5 17034
subst 18267 18268 18201 18283 18284
= 15674 9574
refl 391
law 18287
subst 18286 390 16504 16612 18288
subst 18264 18265 18201 18285 18289
refl 16797
law 18291
subst 18263 391 18201 18290 18292
subst 18200 18202 18131 18262 18293
subst 18199 16797 18131 18294 17460
subst 18129 18132 17854 18198 18295
refl 18126
law 18297
subst 18128 16798 17854 18296 18298
* 1 16805
= 16806 18300
refl 16799
law 18302
subst 18301 310 16621 16670 18303
subst 17853 18126 17855 18299 18304
subst 17853 17855 17491 18125 18305
refl 17850
law 18307
subst 17852 16799 17491 18306 18308
+ 1 16806
= 16807 18310
= 16803 1
+ 17473 17475
* 16504 18313
+ 14668 17494
* 16575 18315
= 18316 1
+ 18313 17481
+ 18315 1
+ 14668 17625
= 18319 18320
spec 17844 17475 17845
spec 18321 17481 18322
* 51 18313
* 389 18313
+ 18324 18325
* 51 18315
* 351 18315
+ 18327 18328
= 18329 1
+ 18313 18325
+ 18315 18328
= 18332 18319
= 18328 1
+ 17480 17478
spec 17767 17478 17768
* 389 17473
* 389 17475
+ 18337 18338
* 351 14668
* 351 17494
+ 18340 18341
= 18342 1
+ 17480 18338
+ 17500 18341
= 18345 17765
= 18341 1
* 389 17474
* 1 18348
* 351 17493
* 5 18350
= 18351 59
= 18350 1
* 389 9496
* 5 18354
* 351 9662
* 17 18356
= 18357 70
= 18356 1
* 127 6997
* 351 389
* 248 18361
= 18362 9560
spec 15376 248 15377
refl 18360
law 18365
subst 18363 6997 9662 18364 18366
* 10841 248
* 10875 1
* 248 14655
= 18369 18370
all 18009
spec 86 127 3748
spec 18372 389 18373
spec 18371 248 18374
* 17954 248
* 351 248
* 18377 389
= 18378 14680
spec 15376 127 15377
refl 18376
law 18381
subst 18379 17954 10841 18380 18382
= 1 18378
* 18377 1
* 351 9560
= 18385 18386
spec 15404 127 15405
spec 18387 248 18388
subst 18384 18376 18354 18389 18382
subst 18359 18376 18368 18383 18390
subst 18359 18368 18360 18375 18391
subst 18359 18360 17476 18367 18392
refl 18355
law 18394
subst 18358 18354 17476 18393 18395
* 10626 9496
spec 15386 9496 15387
* 15389 9496
* 7227 9662
* 1 9662
= 18400 18401
refl 18399
law 18403
subst 18402 15389 10626 15393 18404
= 1 18400
spec 15399 9496 15406
subst 18406 18399 18348 18407 18404
subst 18353 18399 18397 18405 18408
subst 18353 18397 18355 18398 18409
subst 18353 18355 17477 18396 18410
refl 18349
law 18412
subst 18352 18348 17477 18411 18413
* 14680 17474
* 2084 1
* 5 14655
= 18416 18417
spec 85 389 17995
spec 18418 17474 18419
* 14656 17474
* 14706 17493
* 1 17493
= 18422 18423
refl 18421
law 18425
subst 18424 14656 14680 18236 18426
= 1 18422
spec 15404 1 15405
spec 14709 17474 18429
subst 18428 18421 18338 18430 18426
subst 18347 18421 18415 18427 18431
subst 18347 18415 18349 18420 18432
subst 18347 18349 17478 18414 18433
refl 18344
law 18435
subst 18346 18338 17478 18434 18436
+ 1 18341
= 18342 18438
= 18340 1
* 389 9510
* 1 18441
* 351 9512
* 5 18443
= 18444 59
= 18443 1
* 5 17954
* 17 18377
= 18448 70
refl 18447
law 18450
subst 18449 17954 10841 18380 18451
* 10626 127
spec 15386 127 15387
* 15389 127
* 7227 248
= 18456 9531
refl 18455
law 18458
subst 18457 15389 10626 15393 18459
= 1 18456
spec 15399 127 15406
subst 18461 18455 18441 18462 18459
subst 18446 18455 18453 18460 18463
subst 18446 18453 18447 18454 18464
subst 18446 18447 17479 18452 18465
refl 18442
law 18467
subst 18445 18441 17479 18466 18468
* 14680 9510
spec 18418 9510 18419
* 14656 9510
* 14706 9512
* 1 9512
= 18473 18474
refl 18472
law 18476
subst 18475 14656 14680 18236 18477
= 1 18473
spec 14709 9510 18429
subst 18479 18472 18337 18480 18477
subst 18440 18472 18470 18478 18481
subst 18440 18470 18442 18471 18482
subst 18440 18442 17480 18469 18483
refl 18339
law 18485
subst 18439 18337 17480 18484 18486
subst 18343 18344 18335 18437 18487
* 351 17551
+ 18340 14655
= 18489 18490
* 312 8
* 312 1
+ 15400 18493
= 18492 18494
all 18495
spec 74 389 3748
spec 18496 17473 18497
spec 18491 17475 18498
subst 18334 18339 18335 18488 18499
subst 18334 18335 17481 18336 18500
refl 18331
law 18502
subst 18333 18325 17481 18501 18503
+ 1 18328
= 18329 18505
= 18327 1
* 51 17473
* 51 17475
+ 18508 18509
* 51 14668
* 51 17494
+ 18511 18512
= 18513 1
+ 17473 18509
+ 14668 18512
= 18516 17551
spec 56 17475 3748
refl 18515
law 18519
subst 18517 18509 17475 18518 18520
+ 1 18512
= 18513 18522
spec 56 17473 3748
refl 18510
law 18525
subst 18523 18508 17473 18524 18526
subst 18514 18515 18313 18521 18527
* 51 17551
+ 18511 55
= 18529 18530
spec 18114 17473 18115
spec 18531 17475 18532
subst 18507 18510 18313 18528 18533
refl 18326
law 18535
subst 18506 18324 18313 18534 18536
subst 18330 18331 18318 18504 18537
spec 17033 18313 17034
subst 18317 18326 18318 18538 18539
subst 18317 18318 17483 18323 18540
* 16504 16795
* 16575 16802
= 18543 17031
= 16802 1
* 1 2053
+ 64 18546
* 18547 127
+ 14672 15358
* 18549 248
= 18550 1
* 64 127
* 18546 127
+ 18552 18553
* 15358 248
+ 14727 18555
= 18556 1
+ 17473 18553
+ 14668 18555
= 18559 17551
= 18555 1
* 2053 127
* 1 18562
* 14688 248
* 5 18564
= 18565 59
= 18564 1
* 5 5233
* 17 6997
= 18569 70
spec 14681 127 14682
refl 18568
law 18572
subst 18570 5233 9496 18571 18573
spec 14691 127 14692
subst 18567 18568 17474 18574 18575
refl 18563
law 18577
subst 18566 18562 17474 18576 18578
* 15358 1
* 5 14689
= 18580 18581
spec 85 2053 17995
spec 18582 127 18583
subst 18561 18563 17475 18579 18584
refl 18558
law 18586
subst 18560 18553 17475 18585 18587
+ 1 18555
= 18556 18589
spec 18180 127 18181
refl 18554
law 18592
subst 18590 18552 17473 18591 18593
subst 18557 18558 18313 18588 18594
* 18549 1
+ 18178 18580
= 18596 18597
spec 18194 18546 18195
spec 18598 127 18599
subst 18551 18554 18313 18595 18600
= 16802 9531
= 16801 1
+ 1 9531
* 5 18604
* 17 18201
= 18606 1
* 5 9531
+ 59 18608
* 17 10626
+ 69 18610
= 18611 1
+ 64 18608
+ 14672 18610
= 18614 18212
= 18610 1
* 64 248
spec 18180 248 18181
= 14660 14680
refl 1549
law 18620
subst 18619 59 64 18224 18621
= 1 14660
spec 84 248 18229
subst 18623 1549 18608 18624 18621
subst 18616 1549 18617 18622 18625
subst 18616 18617 18546 18618 18626
refl 18613
law 18628
subst 18615 18608 18546 18627 18629
+ 1 18610
= 18611 18631
refl 18609
law 18633
subst 18632 59 64 18224 18634
subst 18612 18613 18547 18630 18635
* 112 8
+ 148 492
= 18637 18638
all 18639
spec 74 5 3748
spec 18640 1 18641
spec 72 9531 18642
subst 18607 18609 18547 18636 18643
= 16801 70
= 391 1
* 16621 1
= 18265 1
+ 55 9560
= 18268 1
+ 1 9560
= 18271 8
refl 18651
law 18653
subst 18652 9560 9531 18002 18654
+ 1 15389
= 18268 18656
spec 56 1 3748
refl 18649
law 18659
subst 18657 55 1 18658 18660
subst 18650 18651 18604 18655 18661
spec 16999 1 17000
subst 18648 18649 18604 18662 18663
= 391 64
refl 15671
law 18666
subst 18665 310 16621 16670 18667
subst 18646 18647 18604 18664 18668
refl 16794
law 18670
subst 18645 15671 18604 18669 18671
subst 18603 18605 18547 18644 18672
subst 18602 16794 18547 18673 17207
subst 18545 18548 18313 18601 18674
refl 18542
law 18676
subst 18544 16795 18313 18675 18677
* 1 16802
= 16803 18679
refl 16796
law 18681
subst 18680 390 16504 16612 18682
subst 18312 18542 18314 18678 18683
subst 18312 18314 17483 18541 18684
refl 16800
law 18686
subst 18311 16796 17483 18685 18687
subst 16808 17850 17492 18309 18688
subst 16808 17492 17487 17849 18689
subst 17488 16800 17487 18690 18687
* 5 9662
* 1 18692
+ 18693 18130
+ 18546 18694
+ 64 18695
+ 112 127
* 18696 18697
* 17 17495
* 5 18699
+ 18700 18133
+ 15358 18701
+ 14672 18702
* 18703 9755
= 18704 1
+ 17465 17473
+ 18706 17520
+ 17504 14668
+ 18708 17525
= 18709 1
+ 18708 1
= 18711 17585
spec 17908 17473 17909
spec 18712 17520 18713
subst 18710 17530 17487 17583 18714
* 64 18697
* 18695 18697
+ 18716 18717
* 14672 9755
* 18702 9755
+ 18719 18720
= 18721 1
+ 18706 18717
+ 18708 18720
= 18724 18711
= 18720 1
+ 17467 17475
+ 18727 17597
+ 17506 17494
+ 18729 17602
= 18730 1
+ 18729 1
= 18732 17651
* 112 10875
* 17 18734
+ 18735 5
+ 18736 1
+ 18735 8
= 18737 18738
all 18739
spec 23 17467 3748
spec 18740 17475 18741
spec 18733 17597 18742
subst 18731 17614 17520 17649 18743
* 18546 18697
* 18694 18697
+ 18745 18746
* 15358 9755
* 18701 9755
+ 18748 18749
= 18750 1
+ 18727 18746
+ 18729 18749
= 18753 18732
= 18749 1
+ 17470 17478
+ 18756 17671
+ 17509 17498
+ 18758 17676
= 18759 1
+ 18758 1
= 18761 17719
* 248 17703
* 112 18763
* 17 18764
+ 18765 5
+ 18766 1
+ 18765 8
= 18767 18768
all 18769
spec 23 17470 3748
spec 18770 17478 18771
spec 18762 17671 18772
subst 18760 17695 17597 17717 18773
* 18693 18697
* 18130 18697
+ 18775 18776
* 18700 9755
* 18133 9755
+ 18778 18779
= 18780 1
+ 18756 18776
+ 18758 18779
= 18783 18761
= 18779 1
* 18130 127
+ 18138 18786
* 18133 248
+ 18141 18788
= 18789 1
+ 17472 18786
+ 17512 18788
= 18792 17549
= 18788 1
* 1 18453
* 15383 248
* 5 18796
= 18797 59
= 18796 1
subst 18799 18447 17479 18452 18454
refl 18795
law 18801
subst 18798 18453 17479 18800 18802
spec 18169 127 18170
subst 18794 18795 17480 18803 18804
refl 18791
law 18806
subst 18793 18786 17480 18805 18807
+ 1 18788
= 18789 18809
refl 18787
law 18811
subst 18810 18138 17472 18172 18812
subst 18790 18791 17671 18808 18813
* 18133 128
+ 18141 18167
= 18815 18816
* 112 312
* 17 18818
* 18819 8
* 18819 5
* 18819 1
+ 18821 18822
= 18820 18823
all 18824
spec 74 18130 3748
spec 18825 112 18826
spec 18817 127 18827
subst 18785 18787 17671 18814 18828
refl 18782
law 18830
subst 18784 18776 17671 18829 18831
+ 1 18779
= 18780 18833
= 18778 1
* 18693 112
* 18693 127
+ 18836 18837
* 18700 127
* 18700 248
+ 18839 18840
= 18841 1
+ 17470 18837
+ 17509 18840
= 18844 17547
= 18840 1
* 18692 127
* 1 18847
* 18699 248
* 5 18849
= 18850 59
= 18849 1
* 9662 127
* 5 18853
* 17495 248
* 17 18855
= 18856 70
= 18855 1
* 248 10841
* 389 10875
= 18860 1
* 9496 389
* 248 14656
= 9665 18863
spec 18372 248 18373
spec 18864 389 18865
* 5233 389
* 6997 351
= 18868 15362
refl 18867
law 18870
subst 18869 5233 9496 18571 18871
= 1 18868
* 389 9560
= 8257 18874
spec 14710 127 14711
spec 18875 389 18876
subst 18873 18867 18859 18877 18871
subst 18861 18867 18862 18872 18878
subst 18861 18862 17476 18866 18879
* 248 17954
* 389 18377
= 18882 14656
refl 18881
law 18884
subst 18883 17954 10841 18380 18885
* 17495 1
* 389 14655
= 18887 18888
spec 14710 389 14711
spec 18889 127 18890
subst 18858 18881 18859 18886 18891
subst 18858 18859 17476 18880 18892
refl 18854
law 18894
subst 18857 18853 17476 18893 18895
* 18699 1
* 17 18887
= 18897 18898
spec 9525 9662 9526
spec 18899 127 18900
subst 18852 18854 17477 18896 18901
refl 18848
law 18903
subst 18851 18847 17477 18902 18904
* 18700 1
* 5 18897
= 18906 18907
spec 85 18692 17995
spec 18908 127 18909
subst 18846 18848 17478 18905 18910
refl 18843
law 18912
subst 18845 18837 17478 18911 18913
+ 1 18840
= 18841 18915
= 18839 1
* 18692 112
* 1 18918
* 18699 127
* 5 18920
= 18921 59
= 18920 1
* 9662 112
* 5 18924
* 17495 127
* 17 18926
= 18927 70
= 18926 1
* 248 14677
* 389 18155
= 18931 14656
refl 18930
law 18933
subst 18932 14677 10733 18158 18934
spec 18889 112 18890
subst 18929 18930 17941 18935 18936
subst 18929 17941 17468 17969 18937
refl 18925
law 18939
subst 18928 18924 17468 18938 18940
spec 18899 112 18900
subst 18923 18925 17469 18941 18942
refl 18919
law 18944
subst 18922 18918 17469 18943 18945
spec 18908 112 18909
subst 18917 18919 17470 18946 18947
refl 18838
law 18949
subst 18916 18836 17470 18948 18950
subst 18842 18843 18756 18914 18951
* 18700 128
+ 18839 18906
= 18953 18954
* 112 17703
* 17 18956
* 18957 8
* 18957 5
* 18957 1
+ 18959 18960
= 18958 18961
all 18962
spec 74 18693 3748
spec 18963 112 18964
spec 18955 127 18965
subst 18835 18838 18756 18952 18966
refl 18777
law 18968
subst 18834 18775 18756 18967 18969
subst 18781 18782 18757 18832 18970
* 18701 1
+ 18906 18167
= 18972 18973
+ 18957 5
* 18975 1
+ 18960 59
= 18976 18977
all 18978
spec 80 18693 3748
spec 18979 18130 18980
spec 18974 18697 18981
subst 18755 18777 18757 18971 18982
subst 18755 18757 17597 18774 18983
refl 18752
law 18985
subst 18754 18746 17597 18984 18986
+ 1 18749
= 18750 18988
= 18748 1
* 18546 112
+ 18991 18553
* 15358 127
+ 18993 18555
= 18994 1
+ 17467 18553
+ 17506 18555
= 18997 17540
refl 18996
law 18999
subst 18998 18553 17475 18585 19000
= 18994 18589
= 18993 1
* 1 18034
* 14688 127
* 5 19005
= 19006 59
= 19005 1
subst 19008 18028 17466 18033 18035
refl 19004
law 19010
subst 19007 18034 17466 19009 19011
spec 18582 112 18583
subst 19003 19004 17467 19012 19013
refl 18992
law 19015
subst 19002 18991 17467 19014 19016
subst 18995 18996 18727 19001 19017
* 15358 128
+ 18993 18580
= 19019 19020
* 17 10794
* 19022 8
* 19022 5
* 19022 1
+ 19024 19025
= 19023 19026
all 19027
spec 74 18546 3748
spec 19028 112 19029
spec 19021 127 19030
subst 18990 18992 18727 19018 19031
refl 18747
law 19033
subst 18989 18745 18727 19032 19034
subst 18751 18752 18728 18987 19035
* 18702 1
+ 18580 18972
= 19037 19038
+ 19022 5
* 19040 1
+ 19025 59
= 19041 19042
all 19043
spec 80 18546 3748
spec 19044 18694 19045
spec 19039 18697 19046
subst 18726 18747 18728 19036 19047
subst 18726 18728 17520 18744 19048
refl 18723
law 19050
subst 18725 18717 17520 19049 19051
+ 1 18720
= 18721 19053
= 18719 1
+ 18137 18552
+ 18140 14727
= 19057 1
+ 17465 18552
+ 17504 14727
= 19060 17533
refl 19059
law 19062
subst 19061 18552 17473 18591 19063
+ 1 14727
= 19057 19065
refl 19056
law 19067
subst 19066 18137 17465 18182 19068
subst 19058 19059 18706 19064 19069
* 14672 128
+ 18140 18178
= 19071 19072
* 9590 8
* 9590 5
+ 19075 14728
= 19074 19076
all 19077
spec 74 64 3748
spec 19078 112 19079
spec 19073 127 19080
subst 19055 19056 18706 19070 19081
refl 18718
law 19083
subst 19054 18716 18706 19082 19084
subst 18722 18723 18707 19052 19085
* 18703 1
+ 18178 19037
= 19087 19088
spec 18194 18695 18195
spec 19089 18697 19090
subst 18705 18718 18707 19086 19091
subst 18705 18707 17487 18715 19092
* 18696 247
* 18703 1696
= 19095 19087
+ 1 248
= 2175 19097
spec 15 127 3748
spec 19098 112 19099
refl 19094
law 19101
subst 19096 247 18697 19100 19102
* 1 1696
= 16792 19104
= 16791 1
* 18201 18604
* 18203 18201
= 19108 1
+ 18547 18694
+ 18549 1
+ 15358 1
+ 14672 19112
= 19111 19113
+ 18190 1
+ 9590 8
= 19115 19116
all 19117
spec 23 64 3748
spec 19118 18546 19119
spec 19114 18694 19120
* 10626 18604
+ 18605 19122
* 15383 18201
+ 18606 19124
= 19125 1
+ 18547 19122
+ 18549 19124
= 19128 19111
= 19124 1
+ 18130 18693
+ 18133 1
+ 1 18133
= 19132 19133
spec 15 18130 3748
spec 19134 18693 19135
* 10626 9531
+ 17992 19137
* 15383 10626
+ 18207 19139
= 19140 1
+ 18130 19137
+ 18133 19139
= 19143 19132
= 19139 1
* 5 18401
* 5 17495
* 17 19147
= 19148 1
* 64 9662
spec 18180 9662 18181
* 59 9662
* 69 17495
* 1 17495
= 19153 19154
refl 19152
law 19156
subst 19155 59 64 18224 19157
= 1 19153
spec 84 9662 18229
subst 19159 19152 19146 19160 19157
subst 19149 19152 19150 19158 19161
subst 19149 19150 18693 19151 19162
* 389 9531
* 5 19164
* 351 10626
* 17 19166
= 19167 70
= 19166 1
* 1 6997
* 5 18361
= 19171 59
refl 19170
law 19173
subst 19172 6997 9662 18364 19174
* 14680 248
spec 18418 248 18419
* 14656 248
* 14706 389
= 19179 14680
refl 19178
law 19181
subst 19180 14656 14680 18236 19182
= 1 19179
spec 14709 248 18429
subst 19184 19178 19164 19185 19182
subst 19169 19178 19176 19183 19186
subst 19169 19176 19170 19177 19187
subst 19169 19170 18401 19175 19188
refl 19165
law 19190
subst 19168 19164 18401 19189 19191
spec 15386 9531 15387
subst 19145 19165 19146 19192 19193
subst 19145 19146 18693 19163 19194
refl 19142
law 19196
subst 19144 19137 18693 19195 19197
+ 1 19139
= 19140 19199
refl 19138
law 19201
subst 19200 17992 18130 18242 19202
subst 19141 19142 19131 19198 19203
* 15383 8
+ 18207 15384
= 19205 19206
* 18818 8
* 18818 5
* 18818 1
+ 19209 19210
= 19208 19211
all 19212
spec 74 10626 3748
spec 19213 1 19214
spec 19207 9531 19215
subst 19130 19138 19131 19204 19216
subst 19130 19131 18694 19136 19217
refl 19127
law 19219
subst 19129 19122 18694 19218 19220
+ 1 19124
= 19125 19222
refl 19123
law 19224
subst 19223 18605 18547 18644 19225
subst 19126 19127 19110 19221 19226
spec 18254 18604 18260
subst 19109 19123 19110 19227 19228
subst 19109 19110 18696 19121 19229
* 18201 15671
* 18203 391
= 19232 18252
refl 19231
law 19234
subst 19233 15671 18604 18669 19235
* 1 391
= 16791 19237
refl 15672
law 19239
subst 19238 391 18201 18290 19240
subst 19106 19231 19107 19236 19241
subst 19106 19107 18696 19230 19242
refl 15673
law 19244
subst 19105 15672 18696 19243 19245
subst 16793 19094 18698 19103 19246
subst 16793 18698 17487 19093 19247
subst 16793 17487 16800 18691 19248
subst 16793 16800 15674 17464 19249
mp 15675 16790 19250
mp 15670 3748 19251
intro 19252
gen 19253
mp 14574 14575 19254
intro 19255
dne 19256
mp 15638 3748 19257
intro 19258
gen 19259
mp 14574 14575 19260
intro 19261
dne 19262
mp 15605 3748 19263
intro 19264
gen 19265
mp 14574 14575 19266
intro 19267
dne 19268
intro 19269
intro 19270
intro 19271
gen 19272
gen 19273
gen 19274
gen 19275
gen 19276
mp 1734 15580 19277
intro 19278
mp 1221 3748 3748
intro 19280
intro 19281
mp 1223 3748 19282
intro 19283
dne 19284
spec 1116 112 3748
mp 1044 19286 3748
intro 19287
mp 1118 19285 19288
= 14665 112
= 14666 127
* 5230 351
= 19292 248
* 5233 312
= 19294 389
* 6997 341
= 19296 1
= 3779 1132
imp 19298 89
all 19299
imp 19300 89
+ 1137 341
= 17 19302
imp 19303 89
all 19304
imp 19305 89
imp 19306 89
imp 19301 19307
imp 19308 89
imp 19309 89
imp 1128 19310
imp 19311 89
imp 19312 89
imp 266 19313
imp 19314 89
imp 19315 89
all 19316
imp 19317 89
imp 19318 89
all 19319
imp 19320 89
= 5283 2533
imp 19322 89
all 19323
imp 19324 89
+ 2538 267
= 17 19326
imp 19327 89
all 19328
imp 19329 89
imp 19330 89
imp 19325 19331
imp 19332 89
imp 19333 89
imp 2530 19334
imp 19335 89
imp 19336 89
imp 266 19337
imp 19338 89
imp 19339 89
all 19340
imp 19341 89
imp 19342 89
all 19343
imp 19344 89
= 388 2533
imp 19346 89
all 19347
imp 19348 89
+ 2538 112
= 17 19350
imp 19351 89
all 19352
imp 19353 89
imp 19354 89
imp 19349 19355
imp 19356 89
imp 19357 89
imp 2530 19358
imp 19359 89
imp 19360 89
imp 266 19361
imp 19362 89
imp 19363 89
all 19364
imp 19365 89
imp 19366 89
all 19367
imp 19368 89
imp 19369 5344
imp 19345 19370
= 388 3798
imp 19372 89
all 19373
imp 19374 89
+ 3803 112
= 17 19376
imp 19377 89
all 19378
imp 19379 89
imp 19380 89
imp 19375 19381
imp 19382 89
imp 19383 89
imp 3796 19384
imp 19385 89
imp 19386 89
imp 266 19387
imp 19388 89
imp 19389 89
all 19390
imp 19391 89
imp 19392 89
all 19393
imp 19394 89
imp 19395 104
imp 14857 19396
all 19397
spec 1451 267 3748
spec 19398 389 19399
spec 19371 17 19400
mp 19321 19401 3748
mp 1157 19402 3748
subst 5248 389 17 19403 6361
* 9531 341
= 19405 112
= 1 389
= 2722 1169
imp 19408 89
all 19409
imp 19410 89
+ 1174 312
= 17 19412
imp 19413 89
all 19414
imp 19415 89
imp 19416 89
imp 19411 19417
imp 19418 89
imp 19419 89
imp 1165 19420
imp 19421 89
imp 19422 89
imp 266 19423
imp 19424 89
imp 19425 89
all 19426
imp 19427 89
imp 19428 89
all 19429
imp 19430 89
= 388 1132
imp 19432 89
all 19433
imp 19434 89
+ 1137 112
= 17 19436
imp 19437 89
all 19438
imp 19439 89
imp 19440 89
imp 19435 19441
imp 19442 89
imp 19443 89
imp 1128 19444
imp 19445 89
imp 19446 89
imp 266 19447
imp 19448 89
imp 19449 89
all 19450
imp 19451 89
imp 19452 89
all 19453
imp 19454 89
= 389 1
imp 19455 19456
imp 19321 19457
imp 19369 104
imp 2558 19459
all 19460
spec 1451 341 3748
spec 19461 248 19462
spec 19458 5 19463
mp 19431 19464 3748
mp 1194 19465 3748
refl 248
law 19467
subst 19407 248 5 19466 19468
* 70 341
= 19470 112
= 1 248
= 1107 1523
imp 19473 89
all 19474
imp 19475 89
+ 1528 351
= 17 19477
imp 19478 89
all 19479
imp 19480 89
imp 19481 89
imp 19476 19482
imp 19483 89
imp 19484 89
imp 1520 19485
imp 19486 89
imp 19487 89
imp 266 19488
imp 19489 89
imp 19490 89
all 19491
imp 19492 89
imp 19493 89
all 19494
imp 19495 89
= 2722 1488
imp 19497 89
all 19498
imp 19499 89
+ 1493 312
= 17 19501
imp 19502 89
all 19503
imp 19504 89
imp 19505 89
imp 19500 19506
imp 19507 89
imp 19508 89
imp 1485 19509
imp 19510 89
imp 19511 89
imp 266 19512
imp 19513 89
imp 19514 89
all 19515
imp 19516 89
imp 19517 89
all 19518
imp 19519 89
= 248 1
imp 16694 19521
imp 19520 19522
imp 8553 89
imp 1165 19524
imp 19525 89
imp 19526 89
imp 266 19527
imp 19528 89
imp 19529 89
all 19530
imp 19531 89
imp 19532 89
all 19533
imp 19534 89
imp 19535 104
imp 1194 19536
all 19537
spec 1451 351 3748
spec 19538 127 19539
spec 19523 1 19540
mp 19496 19541 3748
imp 744 306
all 19543
all 19544
* 387 5
s 19546
= 350 19547
imp 19548 89
all 19549
imp 19550 89
* 1 19547
+ 19552 127
= 17 19553
imp 19554 89
all 19555
imp 19556 89
imp 19557 89
imp 19551 19558
imp 19559 89
imp 19560 89
imp 19545 19561
imp 19562 89
imp 19563 89
imp 266 19564
imp 19565 89
imp 19566 89
all 19567
imp 19568 89
imp 19569 89
all 19570
imp 19571 89
= 1119 5245
+ 1 127
+ 1 312
= 19574 19575
= 127 312
imp 19576 19577
= 19097 13
= 248 5
imp 19579 19580
all 19581
spec 46 112 3748
spec 19582 351 19583
spec 19578 341 19584
+ 267 127
= 19586 1
+ 267 312
= 1 19588
refl 5245
law 19590
subst 19589 5245 267 3748 19591
subst 19587 267 5245 19592 3748
mp 19573 19585 19593
subst 19572 112 351 19594 3748
mp 14609 19542 19595
refl 127
law 19597
subst 19472 127 1 19596 19598
subst 19471 1 127 19599 3748
subst 19406 5 248 19469 19600
subst 19297 17 389 19404 19601
intro 19602
mp 1196 3748 3748
intro 19604
intro 19605
mp 1198 3748 19606
intro 19607
dne 19608
mp 1196 19603 19609
intro 19610
mp 417 3748 3748
intro 19612
intro 19613
mp 1198 3748 19614
intro 19615
dne 19616
mp 417 19611 19617
intro 19618
mp 1199 3748 3748
intro 19620
intro 19621
mp 1201 3748 19622
intro 19623
dne 19624
mp 1199 19619 19625
intro 19626
mp 1194 3748 3748
intro 19628
intro 19629
mp 1201 3748 19630
intro 19631
dne 19632
mp 1194 19627 19633
intro 19634
mp 1202 3748 3748
intro 19636
intro 19637
mp 1204 3748 19638
intro 19639
dne 19640
mp 1202 19635 19641
intro 19642
mp 1157 3748 3748
intro 19644
intro 19645
mp 1204 3748 19646
intro 19647
dne 19648
mp 1157 19643 19649
intro 19650
mp 1205 3748 3748
intro 19652
intro 19653
mp 1207 3748 19654
intro 19655
dne 19656
mp 1205 19651 19657
intro 19658
mp 1120 3748 3748
intro 19660
intro 19661
mp 1207 3748 19662
intro 19663
dne 19664
mp 1120 19659 19665
intro 19666
mp 1208 19667 3748
mp 19295 3748 19668
intro 19669
gen 19670
mp 1210 3748 19671
intro 19672
dne 19673
mp 19293 3748 19674
intro 19675
gen 19676
mp 1213 3748 19677
intro 19678
dne 19679
mp 19291 3748 19680
intro 19681
gen 19682
mp 1216 3748 19683
intro 19684
dne 19685
mp 19290 3748 19686
intro 19687
gen 19688
mp 1219 19289 19689
intro 19690
dne 19691
intro 19692
intro 19693
intro 19694
intro 19695
intro 19696
gen 19697
gen 19698
gen 19699
gen 19700
gen 19701
gen 19702
gen 19703
mp 1464 19279 19704
intro 19705
= 350 10689
imp 19707 89
all 19708
imp 19709 89
+ 10694 127
= 17 19711
imp 19712 89
all 19713
imp 19714 89
imp 19715 89
imp 19710 19716
imp 19717 89
imp 19718 89
imp 15503 19719
imp 19720 89
imp 19721 89
imp 266 19722
imp 19723 89
imp 19724 89
all 19725
imp 19726 89
imp 19727 89
all 19728
imp 19729 89
imp 15514 104
imp 19730 19731
all 19732
all 19733
imp 1451 19734
all 19735
imp 1351 104
imp 1292 19737
all 19738
all 19739
ind 1451
spec 1353 5 3748
mp 1292 19742 3748
subst 11454 51 1 15495 19743
intro 19744
intro 19745
gen 19746
gen 19747
mp 19740 19741 19748
= 17 541
imp 19750 89
imp 417 19751
imp 19752 89
imp 19753 89
all 19754
imp 10871 306
all 19756
all 19757
= 388 10880
imp 19759 89
all 19760
imp 19761 89
+ 10885 112
= 17 19763
imp 19764 89
all 19765
imp 19766 89
imp 19767 89
imp 19762 19768
imp 19769 89
imp 19770 89
imp 19758 19771
imp 19772 89
imp 19773 89
imp 266 19774
imp 19775 89
imp 19776 89
all 19777
imp 19778 89
imp 19779 89
all 19780
imp 19781 89
= 5 799
imp 19783 89
imp 14625 19784
imp 19785 89
imp 19786 89
all 19787
imp 19788 89
imp 19782 19789
spec 1422 17 3748
spec 19790 5 19791
mp 19730 19792 3748
= 17 799
imp 19794 89
imp 14625 19795
imp 19796 89
imp 19797 89
all 19798
= 350 10880
imp 19800 89
all 19801
imp 19802 89
+ 10885 127
= 17 19804
imp 19805 89
all 19806
imp 19807 89
imp 19808 89
imp 19803 19809
imp 19810 89
imp 19811 89
imp 19758 19812
imp 19813 89
imp 19814 89
imp 266 19815
imp 19816 89
imp 19817 89
all 19818
imp 19819 89
imp 19820 89
all 19821
imp 19822 89
imp 10950 306
all 19824
all 19825
imp 10946 89
imp 19826 19827
imp 19828 89
imp 19829 89
imp 266 19830
imp 19831 89
imp 19832 89
all 19833
imp 19834 89
imp 19835 89
all 19836
imp 19837 89
= 5 15671
imp 19839 89
imp 14572 19840
imp 19841 89
imp 19842 89
all 19843
imp 19844 89
imp 19838 19845
spec 1422 112 3748
spec 19846 5 19847
mp 19823 19848 3748
= 16810 1
mp 19794 3748 3748
intro 19851
intro 19852
mp 19796 3748 19853
intro 19854
dne 19855
subst 13181 17 799 19856 13183
= 16810 15671
imp 14572 11454
imp 340 19859
imp 14985 104
imp 1830 19861
all 19862
spec 19863 5 3748
spec 19860 1 19864
= 112 796
imp 19866 89
imp 379 19867
mp 379 3748 3748
intro 19869
intro 19870
mp 19868 3748 19871
intro 19872
dne 19873
mp 379 19865 19874
mp 14625 3748 3748
intro 19876
intro 19877
mp 19796 3748 19878
intro 19879
dne 19880
mp 14625 19875 19881
refl 796
law 19883
subst 19858 5 1 19882 19884
subst 19850 799 17 19857 19885
mp 19866 3748 3748
intro 19887
intro 19888
mp 19868 3748 19889
intro 19890
dne 19891
subst 14664 796 17 19886 19892
mp 13157 3748 19893
intro 19894
gen 19895
mp 19799 19849 19896
intro 19897
dne 19898
mp 37 3748 19899
intro 19900
gen 19901
mp 19755 19793 19902
intro 19903
dne 19904
intro 19905
intro 19906
gen 19907
gen 19908
intro 19909
gen 19910
mp 19736 19749 19911
mp 1452 19706 19912
intro 19913
imp 19755 89
= 112 799
imp 19916 89
imp 14625 19917
imp 19918 89
imp 19919 89
all 19920
imp 19921 89
s 16810
= 7 19923
imp 19924 89
all 19925
imp 19926 89
* 1 19923
+ 19928 5
= 112 19929
imp 19930 89
all 19931
imp 19932 89
imp 19933 89
imp 19927 19934
imp 19935 89
imp 19936 89
all 19937
imp 11087 89
all 19939
imp 19940 89
all 19941
spec 573 5 3748
spec 19942 1 19943
spec 571 112 19944
= 127 15671
imp 19946 89
imp 14572 19947
imp 19948 89
imp 19949 89
all 19950
imp 19951 89
spec 19950 1 3748
= 127 259
imp 19954 89
all 19955
imp 19956 89
imp 19957 89
imp 257 19958
imp 19959 89
= 389 279
imp 19961 89
all 19962
imp 19963 89
imp 19964 89
imp 277 19965
imp 19966 89
= 389 298
imp 19968 89
all 19969
imp 19970 89
imp 19971 89
imp 296 19972
imp 19973 89
imp 19967 19974
imp 383 19975
all 19976
all 19977
= 169 392
imp 19979 89
all 19980
imp 19981 89
+ 397 17
= 127 19983
imp 19984 89
all 19985
imp 19986 89
imp 19987 89
imp 19982 19988
imp 19989 89
imp 19990 89
imp 19978 19991
imp 19992 89
imp 19993 89
imp 19960 19994
imp 19995 89
imp 19996 89
all 19997
imp 19998 89
spec 14623 17 3748
= 251 11156
imp 20001 89
all 20002
imp 20003 89
+ 11161 51
= 112 20005
imp 20006 89
all 20007
imp 20008 89
imp 20009 89
imp 20004 20010
imp 20011 89
* 290 127
s 20013
= 289 20014
imp 20015 89
all 20016
imp 20017 89
* 1 20014
+ 20019 287
= 248 20020
imp 20021 89
all 20022
imp 20023 89
imp 20024 89
imp 20018 20025
imp 20026 89
imp 972 20027
imp 1382 20028
all 20029
all 20030
imp 20031 19937
imp 20032 89
imp 20033 89
imp 20012 20034
imp 20035 89
spec 19997 5 3748
mp 20012 3748 3748
= 7 617
imp 20039 89
all 20040
imp 20041 89
* 1 617
+ 20043 5
= 389 20044
imp 20045 89
all 20046
imp 20047 89
imp 20048 89
imp 20042 20049
imp 20050 89
+ 19547 1
* 2325 248
s 20053
= 20052 20054
imp 20055 89
all 20056
imp 20057 89
* 1 20054
+ 20059 19546
= 389 20060
imp 20061 89
all 20062
imp 20063 89
imp 20064 89
imp 20058 20065
imp 20066 89
imp 20051 20067
imp 12960 20068
* 290 389
s 20070
= 289 20071
imp 20072 89
all 20073
imp 20074 89
* 1 20071
+ 20076 287
= 351 20077
imp 20078 89
all 20079
imp 20080 89
imp 20081 89
imp 20075 20082
imp 20083 89
imp 759 20084
imp 10950 20085
all 20086
spec 20087 5 3748
spec 20069 1 20088
= 3720 352
imp 20090 89
all 20091
imp 20092 89
= 2517 5
imp 20094 89
all 20095
imp 20096 89
imp 20097 11243
imp 12928 20098
spec 11996 389 11997
spec 20099 390 20100
mp 1382 20101 3748
spec 102 389 3748
mp 20093 20102 20103
mp 10668 20089 20104
mp 972 20105 3748
intro 20106
intro 20107
gen 20108
gen 20109
mp 20031 3748 20110
mp 19936 20111 3748
intro 20112
mp 20033 20038 20113
intro 20114
mp 20036 20037 20115
intro 20116
mp 19999 20000 20117
intro 20118
mp 14625 3748 20119
+ 1387 1
* 1653 17
s 20122
= 20121 20123
imp 20124 89
all 20125
imp 20126 89
* 1 20123
+ 20128 1386
= 112 20129
imp 20130 89
all 20131
imp 20132 89
imp 20133 89
imp 20127 20134
imp 20135 89
= 350 20123
imp 20137 89
all 20138
imp 20139 89
+ 20128 127
= 112 20141
imp 20142 89
all 20143
imp 20144 89
imp 20145 89
imp 20140 20146
imp 20147 89
* 10878 112
s 20149
= 311 20150
imp 20151 89
all 20152
imp 20153 89
* 1 20150
+ 20155 248
= 127 20156
imp 20157 89
all 20158
imp 20159 89
imp 20160 89
imp 20154 20161
imp 20162 89
= 7 20150
imp 20164 89
all 20165
imp 20166 89
+ 20155 5
= 127 20168
imp 20169 89
all 20170
imp 20171 89
imp 20172 89
imp 20167 20173
imp 20174 89
imp 20175 14664
imp 20163 20176
* 10931 127
s 20178
= 169 20179
imp 20180 89
all 20181
imp 20182 89
* 1 20179
+ 20184 17
= 248 20185
imp 20186 89
all 20187
imp 20188 89
imp 20189 89
imp 20183 20190
imp 20191 89
= 7 20179
imp 20193 89
all 20194
imp 20195 89
+ 20184 5
= 248 20197
imp 20198 89
all 20199
imp 20200 89
imp 20201 89
imp 20196 20202
imp 20203 89
imp 20204 104
imp 20192 20205
all 20206
= 169 617
imp 20208 89
all 20209
imp 20210 89
+ 20043 17
= 389 20212
imp 20213 89
all 20214
imp 20215 89
imp 20216 89
imp 20211 20217
imp 20218 89
imp 20051 104
imp 20219 20220
all 20221
all 20222
= 351 695
imp 20224 89
all 20225
imp 20226 89
imp 20227 89
imp 693 20228
imp 20229 89
= 351 845
imp 20231 89
all 20232
imp 20233 89
imp 20234 89
imp 844 20235
imp 20236 89
imp 20237 104
imp 20230 20238
all 20239
all 20240
all 20241
spec 858 17 3748
spec 20242 5 20243
spec 20223 349 20244
spec 20207 112 20245
spec 20177 799 20246
mp 20148 20247 3748
= 311 310
imp 20249 89
all 20250
imp 20251 89
= 6610 390
imp 20253 89
all 20254
imp 20255 89
s 16813
= 7 20257
imp 20258 89
all 20259
imp 20260 89
* 1 20257
+ 20262 5
= 127 20263
imp 20264 89
all 20265
imp 20266 89
imp 20267 89
imp 20261 20268
imp 20269 89
+ 392 1
= 20271 20150
imp 20272 89
all 20273
imp 20274 89
+ 20155 391
= 127 20276
imp 20277 89
all 20278
imp 20279 89
imp 20280 89
imp 20275 20281
imp 20282 89
imp 20270 20283
imp 20256 20284
imp 10668 20028
all 20286
spec 20287 127 3748
spec 20285 1 20288
spec 92 349 3748
mp 20252 20289 20290
mp 19936 20291 3748
mp 20136 20248 20292
mp 19916 20120 20293
intro 20294
mp 19919 19953 20295
intro 20296
mp 19952 3748 20297
intro 20298
gen 20299
mp 19938 19945 20300
intro 20301
dne 20302
intro 20303
mp 1366 3748 3748
intro 20305
intro 20306
mp 1368 3748 20307
intro 20308
dne 20309
mp 1366 20304 20310
intro 20311
mp 1004 3748 3748
intro 20313
intro 20314
mp 1368 3748 20315
intro 20316
dne 20317
mp 1004 20312 20318
intro 20319
mp 1369 3748 3748
intro 20321
intro 20322
mp 1371 3748 20323
intro 20324
dne 20325
mp 1369 20320 20326
intro 20327
mp 1371 3748 11775
intro 20329
dne 20330
mp 266 20328 20331
intro 20332
mp 1372 20333 3748
mp 19922 3748 20334
intro 20335
gen 20336
mp 1374 3748 20337
intro 20338
dne 20339
mp 19915 3748 20340
intro 20341
gen 20342
mp 1377 3748 20343
intro 20344
dne 20345
intro 20346
gen 20347
gen 20348
mp 1423 19914 20349
intro 20350
= 5 51
= 17 51
= 350 11156
imp 20354 89
all 20355
imp 20356 89
+ 11161 127
= 112 20358
imp 20359 89
all 20360
imp 20361 89
imp 20362 89
imp 20357 20363
imp 20364 89
imp 11169 13161
imp 20365 20366
= 169 11118
imp 20368 89
all 20369
imp 20370 89
+ 11123 17
= 127 20372
imp 20373 89
all 20374
imp 20375 89
imp 20376 89
imp 20371 20377
imp 20378 89
= 7 11118
imp 20380 89
all 20381
imp 20382 89
+ 11123 5
= 127 20384
imp 20385 89
all 20386
imp 20387 89
imp 20388 89
imp 20383 20389
imp 20390 89
imp 20391 104
imp 20379 20392
all 20393
= 389 695
imp 20395 89
all 20396
imp 20397 89
imp 20398 89
imp 693 20399
imp 20400 89
= 389 845
imp 20402 89
all 20403
imp 20404 89
imp 20405 89
imp 844 20406
imp 20407 89
imp 20408 104
imp 20401 20409
all 20410
all 20411
all 20412
spec 858 5 3748
spec 20413 1 20414
spec 856 0 20415
spec 20394 17 20416
spec 20367 51 20417
mp 1339 20418 3748
mp 266 20419 3748
intro 20420
mp 1339 3748 3748
intro 20422
intro 20423
mp 1341 3748 20424
intro 20425
dne 20426
mp 1339 20421 20427
intro 20428
mp 457 3748 3748
intro 20430
intro 20431
mp 1341 3748 20432
intro 20433
dne 20434
mp 457 20429 20435
intro 20436
mp 1342 3748 3748
intro 20438
intro 20439
mp 1344 3748 20440
intro 20441
dne 20442
mp 1342 20437 20443
intro 20444
mp 1344 3748 11775
intro 20446
dne 20447
mp 266 20445 20448
intro 20449
mp 1345 20450 3748
mp 20353 3748 20451
intro 20452
gen 20453
mp 1347 3748 20454
intro 20455
dne 20456
mp 20352 3748 20457
intro 20458
gen 20459
mp 1350 3748 20460
intro 20461
dne 20462
intro 20463
gen 20464
mp 1354 20351 20465
intro 20466
imp 204 89
spec 790 1 3748
spec 789 5 20469
mp 20468 20470 3748
mp 186 3748 20471
intro 20472
dne 20473
intro 20474
gen 20475
gen 20476
mp 1327 20467 20477
intro 20478
imp 454 1241
= 1243 248
imp 340 1301
imp 20482 89
imp 20483 89
imp 20481 20484
imp 20485 89
imp 20486 89
all 20487
imp 20488 89
imp 20489 89
all 20490
imp 20491 89
imp 20492 89
all 20493
imp 20494 89
imp 20495 89
all 20496
imp 20497 89
imp 11979 20498
imp 20499 89
imp 20480 20500
imp 20501 89
* 55 51
= 20503 1
+ 0 5
= 20505 5
+ 0 17
= 20507 17
= 20503 5
imp 11983 1241
= 2 112
imp 20511 89
all 20512
imp 20513 89
= 1243 389
imp 1080 1301
imp 20516 89
imp 20517 89
imp 20515 20518
imp 20519 89
imp 20520 89
all 20521
imp 20522 89
imp 20523 89
all 20524
imp 20525 89
imp 20526 89
all 20527
imp 20528 89
imp 20529 89
all 20530
imp 20531 89
imp 20514 20532
imp 20533 89
imp 20510 20534
imp 20535 89
imp 20509 20536
imp 1412 20537
imp 469 20538
imp 1447 20539
imp 20508 20540
= 1243 112
= 350 0
imp 20543 89
all 20544
imp 20545 89
imp 20546 1241
= 2 127
imp 20548 89
all 20549
imp 20550 89
= 1243 351
imp 1806 1301
imp 20553 89
imp 20554 89
imp 20552 20555
imp 20556 89
imp 20557 89
all 20558
imp 20559 89
imp 20560 89
all 20561
imp 20562 89
imp 20563 89
all 20564
imp 20565 89
imp 20566 89
all 20567
imp 20568 89
imp 20551 20569
imp 20570 89
imp 20547 20571
imp 20572 89
imp 1294 20573
imp 417 20574
imp 1292 20575
imp 14334 20576
imp 20542 20577
all 20578
+ 0 127
= 20580 127
= 311 0
imp 20582 89
all 20583
imp 20584 89
imp 20585 1241
= 2 248
imp 20587 89
all 20588
imp 20589 89
= 1243 312
imp 1513 1301
imp 20592 89
imp 20593 89
imp 20591 20594
imp 20595 89
imp 20596 89
all 20597
imp 20598 89
imp 20599 89
all 20600
imp 20601 89
imp 20602 89
all 20603
imp 20604 89
imp 20605 89
all 20606
imp 20607 89
imp 20590 20608
imp 20609 89
imp 20586 20610
imp 20611 89
imp 1294 20612
imp 14625 20613
imp 1292 20614
imp 1268 20615
imp 20581 20616
all 20617
all 20618
= 6610 0
imp 20620 89
all 20621
imp 20622 89
imp 20623 1241
= 2 389
imp 20625 89
all 20626
imp 20627 89
= 1243 341
imp 12426 1301
imp 20630 89
imp 20631 89
imp 20629 20632
imp 20633 89
imp 20634 89
all 20635
imp 20636 89
imp 20637 89
all 20638
imp 20639 89
imp 20640 89
all 20641
imp 20642 89
imp 20643 89
all 20644
imp 20645 89
imp 20628 20646
imp 20647 89
imp 20624 20648
imp 20649 89
imp 1294 20650
imp 417 20651
imp 1292 20652
imp 340 20653
imp 20481 20654
all 20655
all 20656
all 20657
= 1107 0
imp 20659 89
all 20660
imp 20661 89
imp 20662 1112
= 2 351
imp 20664 89
all 20665
imp 20666 89
= 1243 267
imp 1292 1200
imp 20669 89
imp 20670 89
imp 1157 20671
imp 20672 89
imp 20673 89
imp 20668 20674
imp 20675 89
imp 20676 89
all 20677
imp 20678 89
imp 20679 89
all 20680
imp 20681 89
imp 20682 89
all 20683
imp 20684 89
imp 20685 89
all 20686
imp 20687 89
imp 20667 20688
imp 20689 89
imp 20663 20690
imp 20691 89
imp 1106 20692
imp 417 20693
imp 1292 20694
imp 1080 20695
imp 20515 20696
all 20697
all 20698
all 20699
all 20700
spec 14528 0 14529
spec 20701 51 20702
spec 20658 5 20703
spec 20619 1 20704
spec 20579 51 20705
spec 20541 1 20706
spec 3 5 3748
mp 20506 20707 20708
mp 997 20709 3748
mp 469 20710 3748
mp 997 20711 3748
* 252 51
= 20713 1
= 20713 52
refl 20503
law 20716
subst 20715 55 1 18658 20717
subst 20714 52 1 14545 20718
mp 20504 20712 20719
mp 20502 3748 20720
intro 20721
gen 20722
mp 1040 14266 20723
intro 20724
dne 20725
gen 20726
mp 1323 20479 20727
intro 20728
spec 181 389 3748
= 2722 5
imp 20731 89
all 20732
imp 20733 89
imp 10560 20734
imp 13501 20735
= 3779 5
imp 20737 89
all 20738
imp 20739 89
imp 108 20740
imp 3783 20741
all 20742
spec 125 390 3748
spec 20743 248 20744
spec 20736 389 20745
mp 1111 20746 3748
mp 1118 20747 19288
mp 14457 20730 20748
intro 20749
dne 20750
intro 20751
mp 1113 3748 20752
= 5227 341
imp 14985 2483
imp 20755 89
imp 20756 89
imp 2242 20757
imp 20758 89
imp 20759 89
imp 12426 20760
imp 20761 89
imp 20762 89
imp 20754 20763
imp 20764 89
imp 20765 89
all 20766
imp 20767 89
imp 20768 89
all 20769
imp 20770 89
imp 20771 89
all 20772
imp 20773 89
spec 1218 112 3748
= 4228 312
= 1107 1488
imp 20777 89
all 20778
imp 20779 89
+ 1493 351
= 17 20781
imp 20782 89
all 20783
imp 20784 89
imp 20785 89
imp 20780 20786
imp 20787 89
imp 20788 89
imp 1485 20789
imp 20790 89
imp 20791 89
imp 266 20792
imp 20793 89
imp 20794 89
all 20795
imp 20796 89
imp 20797 89
all 20798
imp 20799 89
imp 17088 89
imp 14572 20801
imp 20802 89
imp 20803 89
imp 1548 20804
imp 20805 89
imp 20806 89
imp 20800 20807
imp 20808 89
imp 20809 89
imp 20776 20810
imp 20811 89
imp 20812 89
all 20813
imp 20814 89
imp 20815 89
all 20816
imp 20817 89
spec 20772 17 3748
= 3952 351
= 6610 1523
imp 20821 89
all 20822
imp 20823 89
+ 1528 389
= 17 20825
imp 20826 89
all 20827
imp 20828 89
imp 20829 89
imp 20824 20830
imp 20831 89
imp 20832 89
imp 1520 20833
imp 20834 89
imp 20835 89
imp 266 20836
imp 20837 89
imp 20838 89
all 20839
imp 20840 89
imp 20841 89
all 20842
imp 20843 89
imp 17080 89
imp 14625 20845
imp 20846 89
imp 20847 89
imp 1080 20848
imp 20849 89
imp 20850 89
imp 20844 20851
imp 20852 89
imp 20853 89
imp 20820 20854
imp 20855 89
imp 20856 89
all 20857
imp 20858 89
spec 20816 5 3748
spec 20857 1 3748
mp 1044 3748 3748
mp 1080 3748 3748
mp 1104 3748 3748
mp 1106 19612 3748
intro 20865
mp 1627 20864 20866
intro 20867
mp 1744 20863 20868
intro 20869
mp 1747 20862 20870
intro 20871
mp 1750 20861 20872
intro 20873
mp 20859 20860 20874
intro 20875
mp 20818 20819 20876
intro 20877
mp 20774 20775 20878
intro 20879
intro 20880
mp 1221 20753 20881
intro 20882
intro 20883
intro 20884
intro 20885
intro 20886
intro 20887
gen 20888
gen 20889
gen 20890
gen 20891
gen 20892
gen 20893
gen 20894
mp 1236 20729 20895
intro 20896
imp 1378 89
all 20898
imp 20899 89
imp 1041 20900
all 20901
imp 1351 89
all 20903
imp 20904 89
ind 1041
spec 20903 51 3748
mp 469 20907 3748
intro 20908
mp 20905 20906 20909
imp 15514 89
all 20911
imp 20912 89
spec 20911 58 3748
* 310 112
s 20915
+ 20916 1
= 20917 10689
imp 20918 89
all 20919
imp 20920 89
+ 10694 20915
= 17 20922
imp 20923 89
all 20924
imp 20925 89
imp 20926 89
imp 20921 20927
imp 20928 89
imp 20929 89
imp 15503 20930
imp 20931 89
imp 20932 89
imp 266 20933
imp 20934 89
imp 20935 89
all 20936
imp 20937 89
imp 20938 89
all 20939
imp 20940 89
imp 1412 20941
spec 1037 5 3748
spec 20942 1 20943
mp 997 20944 3748
mp 1035 20914 20945
intro 20946
mp 20913 3748 20947
intro 20948
gen 20949
mp 1040 3748 20950
intro 20951
dne 20952
intro 20953
gen 20954
mp 20902 20910 20955
mp 1042 20897 20956
intro 20957
* 310 127
s 20959
+ 20960 1
= 20961 10689
imp 20962 89
all 20963
imp 20964 89
+ 10694 20959
= 17 20966
imp 20967 89
all 20968
imp 20969 89
imp 20970 89
imp 20965 20971
imp 20972 89
imp 20973 89
imp 15503 20974
imp 20975 89
imp 20976 89
imp 266 20977
imp 20978 89
imp 20979 89
all 20980
imp 20981 89
imp 20982 89
all 20983
imp 20984 89
* 390 248
s 20986
+ 20987 1
= 20988 10880
imp 20989 89
all 20990
imp 20991 89
+ 10885 20986
= 17 20993
imp 20994 89
all 20995
imp 20996 89
imp 20997 89
imp 20992 20998
imp 20999 89
imp 21000 89
imp 19758 21001
imp 21002 89
imp 21003 89
imp 266 21004
imp 21005 89
imp 21006 89
all 21007
imp 21008 89
imp 21009 89
all 21010
imp 21011 89
imp 21000 10923
imp 21013 89
imp 21014 89
all 21015
imp 21016 89
imp 21017 89
all 21018
* 387 17
spec 10963 21020 10988
* 352 389
s 21022
+ 21023 1
= 21024 10933
imp 21025 89
all 21026
imp 21027 89
+ 10938 21022
= 17 21029
imp 21030 89
all 21031
imp 21032 89
imp 21033 89
imp 21028 21034
imp 21035 89
imp 21036 89
imp 19826 21037
imp 21038 89
imp 21039 89
imp 266 21040
imp 21041 89
imp 21042 89
all 21043
imp 21044 89
imp 21045 89
all 21046
imp 21047 89
* 313 351
s 21049
+ 21050 1
= 21051 11048
imp 21052 89
all 21053
imp 21054 89
+ 11053 21049
= 17 21056
imp 21057 89
all 21058
imp 21059 89
imp 21060 89
imp 21055 21061
imp 21062 89
imp 21063 89
imp 13063 21064
imp 21065 89
imp 21066 89
imp 266 21067
imp 21068 89
imp 21069 89
all 21070
imp 21071 89
imp 21072 89
all 21073
imp 21074 89
= 248 298
imp 21076 89
all 21077
imp 21078 89
imp 21079 89
imp 296 21080
imp 21081 89
imp 11087 21082
imp 10950 21083
all 21084
all 21085
= 112 21029
imp 21087 89
all 21088
imp 21089 89
imp 21090 89
imp 21028 21091
imp 21092 89
imp 21093 89
imp 21086 21094
imp 21095 89
imp 21096 89
imp 11080 21097
imp 21098 89
imp 21099 89
all 21100
imp 21101 89
spec 21073 5 3748
spec 21100 1 3748
= 289 11181
imp 21105 89
all 21106
imp 21107 89
+ 11186 287
= 389 21109
imp 21110 89
all 21111
imp 21112 89
imp 21113 89
imp 21108 21114
imp 21115 89
spec 11233 58 11238
mp 11199 21117 11251
= 20052 11206
imp 21119 89
all 21120
imp 21121 89
+ 11211 19546
= 351 21123
imp 21124 89
all 21125
imp 21126 89
imp 21127 89
imp 21122 21128
imp 21129 89
imp 11271 21130
imp 11256 21131
= 289 11287
imp 21133 89
all 21134
imp 21135 89
+ 11292 287
= 312 21137
imp 21138 89
all 21139
imp 21140 89
imp 21141 89
imp 21136 21142
imp 21143 89
imp 925 21144
imp 271 21145
all 21146
spec 21147 5 3748
spec 21132 1 21148
mp 383 21149 3748
mp 10918 21150 11450
mp 21116 21118 21151
intro 21152
mp 383 21153 11469
mp 305 3748 21154
intro 21155
* 6 17
s 21157
+ 21158 1
= 21159 11478
imp 21160 89
all 21161
imp 21162 89
+ 11483 21157
= 248 21164
imp 21165 89
all 21166
imp 21167 89
imp 21168 89
imp 21163 21169
imp 21170 89
+ 1055 1
= 21172 11497
imp 21173 89
all 21174
imp 21175 89
+ 11502 1054
= 248 21177
imp 21178 89
all 21179
imp 21180 89
imp 21181 89
imp 21176 21182
imp 21183 89
subst 21184 389 1 11697 3748
subst 21171 351 5 11495 21185
mp 305 3748 21186
intro 21187
mp 11179 21156 21188
intro 21189
dne 21190
intro 21191
intro 21192
gen 21193
gen 21194
mp 19758 3748 21195
mp 21000 21196 3748
intro 21197
mp 21003 11177 21198
intro 21199
mp 21006 21104 21200
intro 21201
mp 21102 21103 21202
intro 21203
intro 21204
mp 21013 3748 11721
intro 21206
dne 21207
mp 10922 21205 21208
intro 21209
mp 21000 3748 3748
intro 21211
intro 21212
mp 21013 3748 21213
intro 21214
dne 21215
mp 21000 21210 21216
intro 21217
mp 21014 21218 3748
mp 21075 3748 21219
intro 21220
gen 21221
mp 21016 3748 21222
intro 21223
dne 21224
mp 21048 3748 21225
intro 21226
gen 21227
mp 21019 21021 21228
intro 21229
dne 21230
intro 21231
mp 987 3748 11751
intro 21233
dne 21234
mp 906 21232 21235
intro 21236
mp 985 3748 3748
intro 21238
intro 21239
mp 987 3748 21240
intro 21241
dne 21242
mp 985 21237 21243
intro 21244
mp 988 3748 3748
intro 21246
intro 21247
mp 990 3748 21248
intro 21249
dne 21250
mp 988 21245 21251
intro 21252
mp 990 3748 11775
intro 21254
dne 21255
mp 266 21253 21256
intro 21257
mp 991 21258 3748
mp 21012 3748 21259
intro 21260
gen 21261
mp 993 3748 21262
intro 21263
dne 21264
mp 20985 3748 21265
intro 21266
gen 21267
mp 996 3748 21268
intro 21269
dne 21270
intro 21271
gen 21272
gen 21273
mp 1038 20958 21274
intro 21275
* 387 351
s 21277
= 7 21278
imp 21279 89
all 21280
imp 21281 89
* 1 21278
+ 21283 5
= 312 21284
imp 21285 89
all 21286
imp 21287 89
imp 21288 89
imp 21282 21289
imp 21290 89
imp 21291 89
all 21292
imp 957 89
all 21294
imp 21295 89
= 267 279
imp 21297 89
all 21298
imp 21299 89
imp 21300 89
imp 277 21301
imp 21302 89
imp 21303 89
all 21304
imp 21305 89
all 21306
spec 573 389 3748
spec 21307 248 21308
spec 21296 5 21309
= 169 21278
imp 21311 89
all 21312
imp 21313 89
+ 21283 17
= 312 21315
imp 21316 89
all 21317
imp 21318 89
imp 21319 89
imp 21314 21320
imp 21321 89
* 349 312
s 21323
= 7 21324
imp 21325 89
all 21326
imp 21327 89
* 1 21324
+ 21329 5
= 341 21330
imp 21331 89
all 21332
imp 21333 89
imp 21334 89
imp 21328 21335
imp 21336 89
* 349 389
s 21338
= 169 21339
imp 21340 89
all 21341
imp 21342 89
* 1 21339
+ 21344 17
= 351 21345
imp 21346 89
all 21347
imp 21348 89
imp 21349 89
imp 21343 21350
imp 21351 89
= 7 21339
imp 21353 89
all 21354
imp 21355 89
+ 21344 5
= 351 21357
imp 21358 89
all 21359
imp 21360 89
imp 21361 89
imp 21356 21362
imp 21363 89
imp 21364 104
imp 21352 21365
* 310 351
s 21367
= 169 21368
imp 21369 89
all 21370
imp 21371 89
* 1 21368
+ 21373 17
= 312 21374
imp 21375 89
all 21376
imp 21377 89
imp 21378 89
imp 21372 21379
imp 21380 89
= 7 21368
imp 21382 89
all 21383
imp 21384 89
+ 21373 5
= 312 21386
imp 21387 89
all 21388
imp 21389 89
imp 21390 89
imp 21385 21391
imp 21392 89
imp 21393 104
imp 21381 21394
all 21395
* 387 312
s 21397
= 169 21398
imp 21399 89
all 21400
imp 21401 89
* 1 21398
+ 21403 17
= 341 21404
imp 21405 89
all 21406
imp 21407 89
imp 21408 89
imp 21402 21409
imp 21410 89
= 7 21398
imp 21412 89
all 21413
imp 21414 89
+ 21403 5
= 341 21416
imp 21417 89
all 21418
imp 21419 89
imp 21420 89
imp 21415 21421
imp 21422 89
imp 21423 104
imp 21411 21424
all 21425
all 21426
= 267 695
imp 21428 89
all 21429
imp 21430 89
imp 21431 89
imp 693 21432
imp 21433 89
= 267 845
imp 21435 89
all 21436
imp 21437 89
imp 21438 89
imp 844 21439
imp 21440 89
imp 21441 104
imp 21434 21442
all 21443
all 21444
all 21445
spec 858 248 3748
spec 21446 127 21447
spec 21427 17 21448
spec 21396 1 21449
spec 21366 5 21450
imp 21337 21364
imp 1587 21452
imp 910 11333
all 21454
spec 21455 17 3748
spec 21453 1 21456
mp 1921 21457 3748
mp 21291 21458 3748
mp 20051 21451 21459
mp 20219 21460 3748
subst 21337 1 5 21461 3748
mp 21322 3748 21462
intro 21463
gen 21464
mp 21293 21310 21465
intro 21466
dne 21467
intro 21468
intro 21469
intro 21470
gen 21471
gen 21472
gen 21473
gen 21474
gen 21475
gen 21476
gen 21477
mp 982 21276 21478
intro 21479
imp 601 522
imp 483 21481
all 21482
+ 248 17
+ 21484 1
= 21485 5
imp 21486 89
all 21487
imp 21488 89
imp 21489 89
imp 21483 21490
imp 21491 89
imp 21492 89
imp 483 21493
imp 21494 89
imp 21495 89
all 21496
+ 1781 1
= 21498 5
imp 21499 89
all 21500
imp 21501 89
imp 21502 89
imp 525 21503
imp 21504 89
imp 21505 89
imp 483 21506
imp 21507 89
imp 21508 89
all 21509
imp 21510 89
spec 535 113 3748
spec 21511 5 21512
imp 957 286
imp 1382 21514
all 21515
all 21516
imp 21517 89
imp 1435 21518
imp 21519 89
imp 21520 89
all 21521
imp 21522 89
imp 21523 89
all 21524
imp 21525 89
imp 925 878
imp 910 21527
all 21528
all 21529
imp 21530 89
all 21531
= 2175 5
imp 21533 89
all 21534
imp 21535 89
imp 13175 522
imp 483 21537
all 21538
imp 957 878
imp 1382 21540
all 21541
all 21542
imp 21543 89
all 21544
imp 21545 89
imp 10550 21546
imp 21539 21547
imp 483 21548
imp 11332 878
imp 744 21550
all 21551
all 21552
imp 21553 89
all 21554
imp 21555 89
imp 10560 21556
imp 525 21557
imp 483 21558
all 21559
= 1045 752
imp 21561 89
all 21562
imp 21563 89
imp 21564 89
imp 750 21565
imp 21566 89
imp 21567 878
imp 744 21568
all 21569
all 21570
imp 21571 89
all 21572
imp 21573 89
imp 20097 21574
imp 525 21575
imp 483 21576
all 21577
all 21578
spec 891 127 3748
spec 21579 112 21580
spec 21560 17 21581
spec 21549 1 21582
mp 483 21583 3748
mp 21483 21584 3748
= 2175 21484
imp 21586 89
all 21587
imp 21588 89
= 1114 1781
imp 21590 89
all 21591
imp 21592 89
imp 21502 10550
imp 21593 21594
spec 10563 16966 10564
spec 21595 1 21596
= 16966 16966
spec 21587 5 3748
refl 16966
law 21600
mp 21598 21599 21601
intro 21602
mp 21589 21597 21603
mp 21489 21604 3748
mp 21536 21585 21605
imp 11332 286
imp 383 21607
all 21608
all 21609
imp 21610 89
imp 14322 21611
imp 21612 89
imp 21613 89
all 21614
imp 21615 89
imp 21616 89
all 21617
imp 21618 89
= 350 20916
imp 21620 89
all 21621
imp 21622 89
* 1 20916
+ 21624 127
= 5 21625
imp 21626 89
all 21627
imp 21628 89
imp 21629 89
imp 21623 21630
imp 21631 89
= 127 10911
imp 21633 89
all 21634
imp 21635 89
imp 21636 89
imp 10909 21637
imp 21638 89
= 112 10911
imp 21640 89
all 21641
imp 21642 89
imp 21643 89
imp 10909 21644
imp 21645 89
imp 21639 21646
imp 1382 21647
all 21648
all 21649
imp 21650 89
imp 21632 21651
imp 21652 89
imp 21653 89
all 21654
imp 13175 649
imp 483 21656
all 21657
= 8 389
imp 21659 89
all 21660
imp 21661 89
imp 21662 730
imp 483 21663
all 21664
* 390 127
s 21666
= 169 21667
imp 21668 89
all 21669
imp 21670 89
* 1 21667
+ 21672 17
= 5 21673
imp 21674 89
all 21675
imp 21676 89
imp 21677 89
imp 21671 21678
imp 21679 89
= 248 752
imp 21681 89
all 21682
imp 21683 89
imp 21684 89
imp 750 21685
imp 21686 89
imp 21687 766
imp 383 21688
all 21689
all 21690
imp 21691 89
imp 21680 21692
imp 21693 89
imp 21694 89
all 21695
imp 21696 89
imp 518 21697
imp 21665 21698
imp 726 21699
imp 518 605
imp 483 21701
all 21702
= 5 20212
imp 21704 89
all 21705
imp 21706 89
imp 21707 89
imp 20211 21708
imp 21709 89
= 389 918
imp 21711 89
all 21712
imp 21713 89
imp 21714 89
imp 916 21715
imp 21716 89
= 112 918
imp 21718 89
all 21719
imp 21720 89
imp 21721 89
imp 916 21722
imp 21723 89
imp 21717 21724
imp 744 21725
all 21726
all 21727
imp 21728 89
imp 21710 21729
imp 21730 89
imp 21731 89
all 21732
imp 21733 89
imp 601 21734
imp 21703 21735
imp 597 21736
all 21737
spec 782 1 3748
spec 781 5 21739
spec 21738 112 21740
spec 21700 17 21741
mp 479 21742 3748
mp 21658 21743 3748
= 21498 17
imp 21745 89
all 21746
imp 21747 89
= 113 1781
imp 21749 89
all 21750
imp 21751 89
= 128 13338
imp 21753 89
all 21754
imp 21755 89
+ 13338 1
= 21757 5
imp 21758 89
all 21759
imp 21760 89
imp 21761 863
imp 21756 21762
= 2175 17
imp 21764 89
all 21765
imp 21766 89
imp 108 21536
imp 21767 21768
all 21769
spec 125 17 3748
spec 21770 21484 21771
spec 21763 5 21772
+ 17 248
= 21774 21484
spec 21750 248 3748
+ 1 112
= 113 21777
spec 15 17 3748
spec 21778 248 21779
mp 21775 21776 21780
intro 21781
mp 21752 21773 21782
mp 21748 21783 3748
mp 117 21744 21784
= 6610 354
imp 21786 89
all 21787
imp 21788 89
+ 359 389
= 17 21790
imp 21791 89
all 21792
imp 21793 89
imp 21794 89
imp 21789 21795
imp 21796 89
imp 11355 286
imp 345 21798
all 21799
all 21800
imp 21801 89
imp 21797 21802
imp 21803 89
imp 21804 89
all 21805
imp 21806 89
imp 21807 89
all 21808
imp 21809 89
spec 21808 1 3748
imp 957 21646
imp 1382 21812
all 21813
all 21814
imp 21815 89
imp 21632 21816
imp 21817 89
spec 21614 17 3748
mp 21632 3748 3748
= 248 11264
imp 21821 89
all 21822
imp 21823 89
imp 21824 89
imp 11262 21825
imp 21826 89
= 127 11264
imp 21828 89
all 21829
imp 21830 89
imp 21831 89
imp 11262 21832
imp 21833 89
imp 21827 21834
imp 12928 21835
= 248 918
imp 21837 89
all 21838
imp 21839 89
imp 21840 89
imp 916 21841
imp 21842 89
imp 21717 21843
imp 345 21844
all 21845
spec 21846 5 3748
spec 21836 1 21847
mp 1382 21848 3748
* 387 341
s 21850
= 7 21851
imp 21852 89
all 21853
imp 21854 89
* 1 21851
+ 21856 5
= 267 21857
imp 21858 89
all 21859
imp 21860 89
imp 21861 89
imp 21855 21862
imp 21863 89
imp 21864 21827
imp 12928 21865
imp 11355 21717
imp 345 21867
all 21868
spec 21869 5 3748
spec 21866 1 21870
mp 1382 21871 3748
mp 957 21872 3748
mp 21639 21849 21873
intro 21874
intro 21875
gen 21876
gen 21877
mp 21815 21820 21878
intro 21879
mp 21818 21819 21880
intro 21881
mp 21616 21811 21882
intro 21883
intro 21884
mp 21650 3748 3748
intro 21886
intro 21887
mp 21652 3748 21888
intro 21889
dne 21890
mp 21650 21885 21891
intro 21892
intro 21820
intro 21894
mp 21652 3748 21895
intro 21896
dne 21897
mp 21632 21893 21898
intro 21899
mp 21653 21900 3748
mp 21810 3748 21901
intro 21902
gen 21903
mp 21655 21785 21904
intro 21905
dne 21906
mp 21619 3748 21907
intro 21908
gen 21909
mp 21532 21606 21910
intro 21911
dne 21912
intro 21913
mp 21489 3748 3748
intro 21915
intro 21916
mp 21491 3748 21917
intro 21918
dne 21919
mp 21489 21914 21920
intro 21921
mp 21483 3748 3748
intro 21923
intro 21924
mp 21491 3748 21925
intro 21926
dne 21927
mp 21483 21922 21928
intro 21929
mp 21492 3748 3748
intro 21931
intro 21932
mp 21494 3748 21933
intro 21934
dne 21935
mp 21492 21930 21936
intro 21937
mp 483 3748 3748
intro 21939
intro 21940
mp 21494 3748 21941
intro 21942
dne 21943
mp 483 21938 21944
intro 21945
mp 21495 21946 3748
mp 21526 3748 21947
intro 21948
gen 21949
mp 21497 21513 21950
intro 21951
dne 21952
gen 21953
gen 21954
gen 21955
gen 21956
mp 942 21480 21957
intro 21958
= 169 127
imp 21960 89
all 21961
imp 21962 89
imp 925 21646
imp 21963 21964
all 21965
all 21966
imp 21967 89
all 21968
imp 21969 89
imp 518 21970
all 21971
spec 21971 5 3748
spec 92 5 3748
mp 14271 21973 21974
intro 21975
= 169 349
imp 21977 89
all 21978
imp 21979 89
imp 21980 21964
all 21981
all 21982
imp 21983 89
all 21984
imp 21985 89
imp 656 21986
imp 21971 21987
all 21988
imp 454 879
all 21990
all 21991
imp 21992 89
all 21993
imp 21994 89
imp 11979 21995
ind 21971
= 0 279
imp 21998 89
all 21999
imp 22000 89
imp 22001 89
imp 277 22002
imp 22003 89
imp 10918 22004
imp 454 22005
all 22006
all 22007
spec 21993 0 3748
mp 22008 22009 12009
intro 22010
intro 22011
mp 21996 21997 22012
mp 518 3748 3748
= 169 310
imp 22015 89
all 22016
imp 22017 89
imp 957 766
imp 22018 22019
all 22020
all 22021
imp 22022 89
all 22023
imp 22024 89
imp 11271 89
all 22026
imp 925 89
all 22028
imp 22029 89
= 341 279
imp 22031 89
all 22032
imp 22033 89
imp 22034 89
imp 277 22035
imp 22036 89
imp 22037 89
all 22038
imp 22039 89
all 22040
spec 573 248 3748
spec 22041 127 22042
spec 22030 5 22043
imp 11332 21724
imp 1001 22045
all 22046
all 22047
imp 22048 89
all 22049
imp 22050 89
* 349 248
s 22052
= 169 22053
imp 22054 89
all 22055
imp 22056 89
* 1 22053
+ 22058 17
= 5 22059
imp 22060 89
all 22061
imp 22062 89
imp 22063 89
imp 22057 22064
imp 22065 89
imp 21843 21724
imp 910 22067
all 22068
all 22069
imp 22070 89
imp 22066 22071
imp 22072 89
imp 22073 89
all 22074
= 470 248
imp 22076 89
all 22077
imp 22078 89
= 59 389
imp 22080 89
all 22081
imp 22082 89
imp 13175 22083
imp 483 22084
all 22085
* 310 389
s 22087
= 169 22088
imp 22089 89
all 22090
imp 22091 89
* 1 22088
+ 22093 17
= 5 22094
imp 22095 89
all 22096
imp 22097 89
imp 22098 89
imp 22092 22099
imp 22100 89
= 389 950
imp 22102 89
all 22103
imp 22104 89
imp 22105 89
imp 948 22106
imp 22107 89
= 112 950
imp 22109 89
all 22110
imp 22111 89
imp 22112 89
imp 948 22113
imp 22114 89
imp 22108 22115
imp 1382 22116
all 22117
all 22118
imp 22119 89
imp 22101 22120
imp 22121 89
imp 22122 89
all 22123
imp 22124 89
imp 13175 22125
imp 22086 22126
imp 22079 22127
= 470 389
imp 22129 89
all 22130
imp 22131 89
= 59 351
imp 22133 89
all 22134
imp 22135 89
imp 518 22136
imp 483 22137
all 22138
= 5 21315
imp 22140 89
all 22141
imp 22142 89
imp 22143 89
imp 21314 22144
imp 22145 89
= 351 11325
imp 22147 89
all 22148
imp 22149 89
imp 22150 89
imp 11323 22151
imp 22152 89
= 112 11325
imp 22154 89
all 22155
imp 22156 89
imp 22157 89
imp 11323 22158
imp 22159 89
imp 22153 22160
imp 744 22161
all 22162
all 22163
imp 22164 89
imp 22146 22165
imp 22166 89
imp 22167 89
all 22168
imp 22169 89
imp 21662 22170
imp 22139 22171
imp 22132 22172
all 22173
= 312 752
imp 22175 89
all 22176
imp 22177 89
imp 22178 89
imp 750 22179
imp 22180 89
imp 22181 766
imp 744 22182
all 22183
all 22184
imp 22185 89
imp 740 22186
imp 22187 89
imp 22188 89
all 22189
imp 22190 89
imp 518 22191
imp 733 22192
imp 726 22193
all 22194
all 22195
spec 782 5 3748
spec 22196 112 22197
spec 22174 17 22198
spec 22128 1 22199
mp 597 22200 3748
imp 3735 89
all 22202
imp 22203 89
imp 22204 22083
imp 483 22205
spec 22206 1 3748
mp 483 22207 3748
imp 21536 108
imp 12296 22209
spec 125 1 3748
spec 124 112 22211
spec 22210 248 22212
mp 601 22213 3748
mp 12635 22214 3748
mp 21662 22208 22215
intro 22216
intro 22217
gen 22218
mp 608 22201 22219
= 3720 127
imp 22221 89
all 22222
imp 22223 89
imp 20097 108
imp 3734 22225
spec 124 389 22211
spec 22226 112 22227
* 349 351
s 22229
= 7 22230
imp 22231 89
all 22232
imp 22233 89
* 1 22230
+ 22235 5
= 312 22236
imp 22237 89
all 22238
imp 22239 89
imp 22240 89
imp 22234 22241
imp 22242 89
= 8 312
imp 22244 89
all 22245
imp 22246 89
imp 22243 22247
= 8 341
imp 22249 89
all 22250
imp 22251 89
imp 957 22252
all 22253
= 8 267
imp 22255 89
all 22256
imp 22257 89
imp 21303 22258
all 22259
all 22260
spec 787 389 3748
spec 22261 248 22262
spec 22254 17 22263
spec 22248 1 22264
mp 11271 22265 3748
mp 22204 22228 22266
mp 22224 22267 3748
mp 601 22220 22268
imp 11355 22115
imp 10668 22270
all 22271
all 22272
imp 22273 89
all 22274
imp 22275 89
spec 22274 1 3748
= 5 248
imp 22278 89
= 388 351
imp 22280 89
all 22281
imp 22282 89
= 389 21416
imp 22284 89
all 22285
imp 22286 89
imp 22287 89
imp 21415 22288
imp 22289 89
= 127 21416
imp 22291 89
all 22292
imp 22293 89
imp 22294 89
imp 21415 22295
imp 22296 89
imp 22290 22297
imp 22283 22298
= 248 11325
imp 22300 89
all 22301
imp 22302 89
imp 22303 89
imp 11323 22304
imp 22305 89
imp 22153 22306
imp 383 22307
all 22308
spec 22309 5 3748
spec 22299 1 22310
mp 910 22311 3748
* 387 267
s 22313
= 7 22314
imp 22315 89
all 22316
imp 22317 89
* 1 22314
+ 22319 5
= 1045 22320
imp 22321 89
all 22322
imp 22323 89
imp 22324 89
imp 22318 22325
imp 22326 89
imp 22327 22290
imp 22283 22328
imp 3882 22153
imp 383 22330
all 22331
spec 22332 5 3748
spec 22329 1 22333
mp 910 22334 3748
mp 11332 22335 3748
mp 21843 22312 22336
intro 22337
spec 11457 248 11458
spec 11464 248 11465
mp 1001 22340 3748
mp 12401 22339 22341
mp 22279 22342 3748
mp 910 22338 22343
mp 21724 3748 22344
intro 22345
* 6 312
s 22347
= 169 22348
imp 22349 89
all 22350
imp 22351 89
* 1 22348
+ 22353 17
= 127 22354
imp 22355 89
all 22356
imp 22357 89
imp 22358 89
imp 22352 22359
imp 22360 89
subst 11492 5 248 3748 11494
= 7 2778
imp 22363 89
all 22364
imp 22365 89
+ 2783 5
= 267 22367
imp 22368 89
all 22369
imp 22370 89
imp 22371 89
imp 22366 22372
imp 22373 89
* 352 312
s 22375
= 7 22376
imp 22377 89
all 22378
imp 22379 89
* 1 22376
+ 22381 5
= 127 22382
imp 22383 89
all 22384
imp 22385 89
imp 22386 89
imp 22380 22387
imp 22388 89
= 350 2778
imp 22390 89
all 22391
imp 22392 89
+ 2783 127
= 267 22394
imp 22395 89
all 22396
imp 22397 89
imp 22398 89
imp 22393 22399
imp 22400 89
= 311 3852
imp 22402 89
all 22403
imp 22404 89
+ 3857 248
= 1045 22406
imp 22407 89
all 22408
imp 22409 89
imp 22410 89
imp 22405 22411
imp 22412 89
imp 3865 14664
imp 22413 22414
* 313 1045
s 22416
= 169 22417
imp 22418 89
all 22419
imp 22420 89
* 1 22417
+ 22422 17
= 1166 22423
imp 22424 89
all 22425
imp 22426 89
imp 22427 89
imp 22421 22428
imp 22429 89
= 7 22417
imp 22431 89
all 22432
imp 22433 89
+ 22422 5
= 1166 22435
imp 22436 89
all 22437
imp 22438 89
imp 22439 89
imp 22434 22440
imp 22441 89
imp 22442 104
imp 22430 22443
all 22444
* 387 1166
s 22446
= 169 22447
imp 22448 89
all 22449
imp 22450 89
* 1 22447
+ 22452 17
= 1129 22453
imp 22454 89
all 22455
imp 22456 89
imp 22457 89
imp 22451 22458
imp 22459 89
= 7 22447
imp 22461 89
all 22462
imp 22463 89
+ 22452 5
= 1129 22465
imp 22466 89
all 22467
imp 22468 89
imp 22469 89
imp 22464 22470
imp 22471 89
imp 22472 104
imp 22460 22473
all 22474
all 22475
= 1158 695
imp 22477 89
all 22478
imp 22479 89
imp 22480 89
imp 693 22481
imp 22482 89
= 1158 845
imp 22484 89
all 22485
imp 22486 89
imp 22487 89
imp 844 22488
imp 22489 89
imp 22490 104
imp 22483 22491
all 22492
all 22493
all 22494
spec 858 341 3748
spec 22495 312 22496
spec 22476 248 22497
spec 22445 112 22498
spec 22415 1 22499
mp 22401 22500 3748
mp 22374 22501 3748
subst 22389 112 1 22502 3748
intro 22503
* 6 267
s 22505
= 169 22506
imp 22507 89
all 22508
imp 22509 89
* 1 22506
+ 22511 17
= 1045 22512
imp 22513 89
all 22514
imp 22515 89
imp 22516 89
imp 22510 22517
imp 22518 89
subst 19407 248 5 22362 19468
subst 22519 5 248 22520 3748
mp 22374 22504 22521
subst 22361 248 5 22362 22522
mp 21724 3748 22523
intro 22524
mp 22279 22346 22525
intro 22526
dne 22527
intro 22528
intro 22529
gen 22530
gen 22531
mp 22048 22277 22532
intro 22533
intro 22534
mp 22070 3748 3748
intro 22536
intro 22537
mp 22072 3748 22538
intro 22539
dne 22540
mp 22070 22535 22541
intro 22542
mp 22066 3748 3748
intro 22544
intro 22545
mp 22072 3748 22546
intro 22547
dne 22548
mp 22066 22543 22549
intro 22550
mp 22073 22551 3748
mp 22276 3748 22552
intro 22553
gen 22554
mp 22075 22269 22555
intro 22556
dne 22557
mp 22051 3748 22558
intro 22559
gen 22560
mp 22027 22044 22561
intro 22562
dne 22563
mp 22025 3748 22564
intro 22565
gen 22566
mp 21969 22014 22567
intro 22568
dne 22569
intro 22570
= 25 168
imp 22572 89
all 22573
imp 22574 89
imp 186 108
imp 22575 22576
spec 124 193 22211
spec 22577 17 22578
spec 102 1 3748
mp 102 22579 22580
mp 656 22581 3748
mp 518 22571 22582
intro 22583
intro 22584
gen 22585
mp 21989 22013 22586
mp 21972 21976 22587
intro 22588
intro 22589
intro 22590
gen 22591
gen 22592
gen 22593
gen 22594
mp 892 21959 22595
intro 22596
+ 703 5
= 22598 248
imp 22599 89
all 22600
imp 22601 89
imp 22602 89
imp 844 22603
imp 22604 89
+ 703 17
= 22606 248
imp 22607 89
all 22608
imp 22609 89
imp 22610 89
imp 693 22611
imp 22612 89
= 388 22053
imp 22614 89
all 22615
imp 22616 89
* 22053 1
+ 22618 112
= 22619 389
imp 22620 89
all 22621
imp 22622 89
imp 22623 89
imp 22617 22624
imp 22625 89
= 7 22053
imp 22627 89
all 22628
imp 22629 89
+ 22618 5
= 22631 389
imp 22632 89
all 22633
imp 22634 89
imp 22635 89
imp 22630 22636
imp 22637 89
imp 22638 11454
imp 22626 22639
* 22088 1
+ 22641 17
= 22642 351
imp 22643 89
all 22644
imp 22645 89
imp 22646 89
imp 22092 22647
imp 22648 89
= 7 22088
imp 22650 89
all 22651
imp 22652 89
+ 22641 5
= 22654 351
imp 22655 89
all 22656
imp 22657 89
imp 22658 89
imp 22653 22659
imp 22660 89
imp 22661 104
imp 22649 22662
all 22663
= 815 312
imp 22665 89
all 22666
imp 22667 89
imp 22668 89
imp 814 22669
imp 22670 89
= 542 312
imp 22672 89
all 22673
imp 22674 89
imp 22675 89
imp 540 22676
imp 22677 89
imp 22678 104
imp 22671 22679
all 22680
all 22681
spec 834 127 3748
spec 22682 272 22683
spec 22664 5 22684
spec 22640 1 22685
+ 22058 5
= 389 22687
imp 22688 89
all 22689
imp 22690 89
imp 22691 89
imp 22630 22692
imp 22693 89
imp 22694 22638
* 746 1
+ 22696 5
= 22697 351
imp 22698 89
all 22699
imp 22700 89
imp 22701 89
imp 750 22702
imp 22703 89
imp 759 22704
all 22705
= 312 279
imp 22707 89
all 22708
imp 22709 89
imp 22710 89
imp 277 22711
imp 22712 89
= 556 312
imp 22714 89
all 22715
imp 22716 89
imp 22717 89
imp 277 22718
imp 22719 89
imp 22713 22720
all 22721
all 22722
spec 839 127 3748
spec 22723 112 22724
spec 22706 17 22725
spec 22695 5 22726
mp 702 22727 3748
mp 22613 22686 22728
spec 22695 1 22726
mp 852 22730 3748
mp 22605 22729 22731
intro 22732
intro 22733
gen 22734
gen 22735
gen 22736
gen 22737
gen 22738
mp 859 22597 22739
intro 22740
mp 277 3748 3748
intro 22742
intro 22743
mp 285 3748 22744
intro 22745
dne 22746
mp 277 3748 22747
mp 283 3748 3748
intro 22749
intro 22750
mp 285 3748 22751
intro 22752
dne 22753
spec 22608 1 3748
* 661 5
+ 22756 17
= 22757 1
subst 19472 127 279 3748 19598
= 22757 42
= 703 694
spec 66 273 3748
spec 22761 1 22762
refl 556
law 22764
subst 22760 555 278 22763 22765
subst 22758 279 127 22759 22766
mp 557 22755 22767
intro 22768
mp 22610 3748 22769
intro 22770
gen 22771
mp 282 22754 22772
intro 22773
dne 22774
mp 560 22748 22775
intro 22776
intro 22777
gen 22778
gen 22779
gen 22780
gen 22781
mp 840 22741 22782
intro 22783
imp 801 89
all 22785
+ 796 17
= 797 22787
= 19574 21777
imp 22789 14576
spec 19582 17 19583
spec 22790 796 22791
+ 16810 127
= 22793 1
+ 15671 112
+ 16810 112
= 22795 22796
imp 518 11454
imp 121 22798
spec 214 5 3748
spec 22799 1 22800
= 388 310
imp 22802 89
all 22803
imp 22804 89
+ 1386 112
= 22806 389
+ 15671 127
= 22808 389
imp 22809 204
imp 22807 22810
imp 12700 22811
+ 391 127
= 22813 351
+ 17209 248
= 22815 351
imp 22816 204
imp 22814 22817
imp 12825 22818
all 22819
= 6610 313
imp 22821 89
all 22822
imp 22823 89
+ 353 248
= 22825 312
+ 17049 17
= 22827 312
imp 22828 204
imp 22826 22829
imp 22824 22830
all 22831
all 22832
+ 314 112
= 22834 341
* 313 1
+ 22836 17
= 22837 341
imp 22838 204
imp 22835 22839
imp 13727 22840
all 22841
all 22842
all 22843
= 797 267
= 800 267
imp 22846 204
imp 22845 22847
imp 795 22848
all 22849
all 22850
all 22851
all 22852
spec 809 248 3748
spec 22853 127 22854
spec 22844 17 22855
spec 22833 112 22856
spec 22820 1 22857
spec 22812 5 22858
mp 22805 22859 3748
mp 801 22860 3748
mp 798 22861 3748
mp 108 22801 22862
= 22793 389
= 22795 389
imp 22865 518
imp 22864 22866
imp 13336 22867
+ 391 248
= 22869 351
+ 17209 127
= 22871 351
imp 22872 204
imp 22870 22873
imp 13466 22874
all 22875
+ 353 389
= 22877 312
imp 22878 22829
imp 13624 22879
all 22880
all 22881
spec 22844 112 22855
spec 22882 17 22883
spec 22876 5 22884
spec 22868 1 22885
mp 795 22886 3748
mp 798 22887 3748
mp 801 22888 3748
mp 204 22863 22889
subst 11492 5 1 22890 11494
subst 5247 1 5 22891 6364
refl 22787
law 22893
subst 22797 5 1 22892 22894
= 1 22806
refl 800
law 22897
subst 22896 800 248 3748 22898
subst 19456 800 22787 22895 22899
subst 22794 248 22787 22900 3748
mp 22788 22792 22901
mp 13157 3748 22902
intro 22903
gen 22904
mp 22786 3748 22905
intro 22906
dne 22907
mp 37 3748 22908
intro 22909
gen 22910
mp 818 3748 22911
intro 22912
dne 22913
intro 22914
mp 826 3748 3748
intro 22916
intro 22917
mp 828 3748 22918
intro 22919
dne 22920
mp 826 22915 22921
intro 22922
mp 540 3748 3748
intro 22924
intro 22925
mp 828 3748 22926
intro 22927
dne 22928
mp 540 22923 22929
intro 22930
mp 829 22931 3748
intro 22932
mp 819 3748 3748
intro 22934
intro 22935
mp 821 3748 22936
intro 22937
dne 22938
mp 819 22933 22939
intro 22940
mp 814 3748 3748
intro 22942
intro 22943
mp 821 3748 22944
intro 22945
dne 22946
mp 814 22941 22947
intro 22948
mp 822 22949 3748
intro 22950
intro 22951
gen 22952
gen 22953
gen 22954
gen 22955
mp 835 22784 22956
intro 22957
s 22793
+ 22959 1
= 22960 22793
imp 22961 89
all 22962
imp 22963 89
spec 181 797 3748
+ 22806 1
= 22966 22793
imp 22967 89
all 22968
imp 22969 89
= 22960 22806
imp 22971 89
all 22972
imp 22973 89
+ 16813 248
s 22975
+ 22976 1
+ 16809 127
= 22977 22978
imp 22979 89
all 22980
imp 22981 89
+ 22978 1
= 22983 5
imp 22984 89
all 22985
imp 22986 89
= 22977 5
imp 22988 89
all 22989
imp 22990 89
imp 22987 22991
imp 22982 22992
* 352 127
+ 22994 389
s 22995
+ 22996 1
= 22997 17
imp 22998 89
all 22999
imp 23000 89
= 22997 5
imp 23002 89
all 23003
imp 23004 89
imp 108 23005
imp 23001 23006
all 23007
s 797
spec 125 23009 3748
spec 23008 800 23010
spec 22993 797 23011
+ 16810 310
+ 23013 1
= 23014 22806
imp 23015 89
all 23016
imp 23017 89
= 22960 23013
imp 23019 89
all 23020
imp 23021 89
+ 16813 390
= 22977 23023
imp 23024 89
all 23025
imp 23026 89
+ 23023 1
= 23028 5
imp 23029 89
all 23030
imp 23031 89
imp 23032 22991
imp 23027 23033
+ 796 349
spec 23008 23035 23010
spec 23034 800 23036
+ 16810 349
+ 23038 1
= 23039 23013
imp 23040 89
all 23041
imp 23042 89
= 22960 23038
imp 23044 89
all 23045
imp 23046 89
+ 16813 310
= 22977 23048
imp 23049 89
all 23050
imp 23051 89
+ 23048 1
= 23053 5
imp 23054 89
all 23055
imp 23056 89
imp 23057 22991
imp 23052 23058
+ 796 387
spec 23008 23060 23010
spec 23059 23035 23061
= 23009 23060
= 22959 1
imp 23064 22991
spec 110 23009 3748
spec 23065 23060 23066
= 1 23038
addS 796 112
law 23069
refl 23060
law 23071
subst 23068 23060 23009 23070 23072
mp 23063 23067 23073
mp 23047 23062 23074
+ 16810 1
= 23076 16810
imp 23077 89
all 23078
imp 23079 89
+ 16813 1
= 23081 16813
imp 23082 89
all 23083
imp 23084 89
+ 16813 5
= 23053 23086
imp 23087 89
all 23088
imp 23089 89
imp 13170 23090
imp 23085 23091
+ 22994 1
= 23093 22994
imp 23094 89
all 23095
imp 23096 89
+ 22994 17
+ 23098 1
+ 22994 5
= 23099 23100
imp 23101 89
all 23102
imp 23103 89
imp 108 23104
imp 23097 23105
all 23106
+ 11637 1
= 23108 112
imp 23109 89
all 23110
imp 23111 89
+ 11637 17
+ 23113 1
= 23114 135
imp 23115 89
all 23116
imp 23117 89
imp 108 23118
imp 23112 23119
all 23120
all 23121
spec 144 796 3748
spec 23122 796 23123
spec 23107 387 23124
spec 23092 349 23125
spec 92 796 3748
mp 23080 23126 23127
mp 795 23128 3748
mp 23043 23075 23129
mp 23022 23037 23130
+ 1386 1
= 23132 22806
imp 23133 89
all 23134
imp 23135 89
= 23014 1386
imp 23137 89
all 23138
imp 23139 89
= 23028 16809
imp 23141 89
all 23142
imp 23143 89
+ 16809 1
= 23145 5
imp 23146 89
all 23147
imp 23148 89
imp 23149 23032
imp 23144 23150
+ 22994 352
+ 23152 1
= 23153 17
imp 23154 89
all 23155
imp 23156 89
= 23153 5
imp 23158 89
all 23159
imp 23160 89
imp 108 23161
imp 23157 23162
all 23163
spec 125 23035 3748
spec 23164 799 23165
spec 23151 800 23166
* 310 168
+ 23168 1
= 23169 1386
imp 23170 89
all 23171
imp 23172 89
= 23014 23168
imp 23174 89
all 23175
imp 23176 89
* 390 387
= 23028 23178
imp 23179 89
all 23180
imp 23181 89
+ 23178 1
= 23183 5
imp 23184 89
all 23185
imp 23186 89
imp 23187 23032
imp 23182 23188
* 349 6
spec 23164 23190 23165
spec 23189 799 23191
= 23035 23190
= 23013 1
imp 23194 23032
spec 110 23035 3748
spec 23195 23190 23196
= 1 23168
mulS 349 5
law 23199
refl 23190
law 23201
subst 23198 23190 23035 23200 23202
mp 23193 23197 23203
mp 23177 23192 23204
= 23183 391
imp 23206 89
all 23207
imp 23208 89
imp 11243 23209
imp 20256 23210
= 1107 352
imp 23212 89
all 23213
imp 23214 89
+ 15674 1
= 23216 353
imp 23217 89
all 23218
imp 23219 89
imp 108 23220
imp 23215 23221
all 23222
* 313 17
+ 23224 1
= 23225 148
imp 23226 89
all 23227
imp 23228 89
imp 108 23229
imp 12892 23230
all 23231
all 23232
spec 157 349 3748
spec 23233 349 23234
spec 23223 6 23235
spec 23211 1 23236
mp 20252 23237 20290
mp 186 23238 3748
mp 23173 23205 23239
mp 23140 23167 23240
= 800 800
spec 23134 17 3748
mp 23242 23243 22898
intro 23244
mp 23136 23241 23245
mp 23018 23131 23246
mp 22974 23012 23247
= 800 797
= 22806 1
imp 23250 22987
spec 110 800 3748
spec 23251 797 23252
= 1 22793
refl 797
law 23255
subst 23254 797 248 3748 23256
subst 23250 248 797 23257 3748
mp 23249 23253 23258
mp 22970 23248 23259
mp 22964 22965 23260
intro 23261
mp 186 23262 20471
intro 23263
dne 23264
intro 23265
intro 23266
intro 23267
gen 23268
gen 23269
gen 23270
gen 23271
gen 23272
gen 23273
mp 810 22958 23274
intro 23275
imp 5247 89
spec 210 1 3748
spec 209 5 23278
imp 526 518
spec 206 5 3748
spec 23280 1 23281
mp 200 23282 3748
mp 204 23279 23283
imp 11454 121
spec 110 5 3748
spec 23285 1 23286
subst 5247 1 5 3748 6364
mp 104 23287 23288
mp 108 3748 23289
intro 23290
mp 23277 23284 23291
intro 23292
gen 23293
gen 23294
mp 791 23276 23295
intro 23296
+ 5 278
= 23298 127
spec 12294 278 3748
* 5 661
+ 17 23301
= 23302 1
= 25 42
spec 15 5 3748
spec 23304 278 23305
subst 23303 279 127 22759 23306
mp 23299 23300 23307
intro 23308
mp 12296 3748 23309
intro 23310
gen 23311
mp 282 22754 23312
intro 23313
dne 23314
intro 23315
gen 23316
gen 23317
gen 23318
gen 23319
mp 788 23297 23320
intro 23321
* 6 248
s 23323
* 23324 1
* 22053 17
s 23326
= 23325 23327
imp 23328 89
all 23329
imp 23330 89
imp 14062 23331
all 23332
imp 23333 89
all 23334
imp 204 605
imp 483 23336
all 23337
* 6 389
s 23339
* 23340 1
* 11258 17
s 23342
= 23341 23343
imp 23344 89
all 23345
imp 23346 89
imp 656 23347
all 23348
imp 23349 89
all 23350
imp 23351 89
imp 23338 23352
imp 597 23353
spec 675 17 3748
spec 23354 5 23355
mp 726 23356 3748
mp 733 23357 3748
+ 22058 112
= 5 23359
imp 23360 89
all 23361
imp 23362 89
imp 23363 89
imp 22617 23364
imp 23365 89
imp 925 21724
imp 910 23367
all 23368
all 23369
imp 23370 89
imp 23366 23371
imp 23372 89
imp 23373 89
all 23374
imp 23375 89
s 22756
* 660 248
+ 23378 17
* 23377 23379
+ 248 23380
= 23381 695
imp 23382 89
all 23383
imp 23384 89
imp 23385 89
imp 693 23386
imp 23387 89
* 22088 112
s 23389
* 22087 351
+ 23391 127
* 23390 23392
+ 351 23393
= 23394 752
imp 23395 89
all 23396
imp 23397 89
imp 23398 89
imp 750 23399
imp 23400 89
imp 759 23401
imp 744 23402
all 23403
all 23404
imp 23405 89
imp 23388 23406
imp 23407 89
s 555
* 272 127
+ 23410 5
* 23409 23411
+ 127 23412
spec 23374 23413 3748
= 25 660
imp 23415 89
all 23416
imp 23417 89
imp 121 11463
spec 175 5 3748
spec 23419 272 23420
= 128 660
imp 23422 89
all 23423
imp 23424 89
imp 21536 121
imp 12605 23426
= 128 17
imp 23428 89
all 23429
imp 23430 89
imp 108 863
imp 23431 23432
all 23433
spec 125 5 3748
spec 23434 112 23435
spec 23427 272 23436
mp 12263 23437 3748
+ 11140 1
= 23439 660
imp 23440 89
all 23441
imp 23442 89
= 128 11140
imp 23444 89
all 23445
imp 23446 89
* 51 248
= 2175 23448
imp 23449 89
all 23450
imp 23451 89
+ 23448 1
= 23453 5
imp 23454 89
all 23455
imp 23456 89
imp 23457 21536
imp 23452 23458
= 1114 17
imp 23460 89
all 23461
imp 23462 89
imp 108 10550
imp 23463 23464
all 23465
spec 125 112 3748
spec 23466 11117 23467
spec 23459 272 23468
= 112 11117
imp 14664 21536
spec 110 112 3748
spec 23471 11117 23472
= 1 11140
spec 56 112 3748
refl 11117
law 23476
subst 23474 11117 112 23475 23477
mp 23470 23473 23478
mp 23447 23469 23479
= 23453 796
imp 23481 89
all 23482
imp 23483 89
imp 21536 23484
imp 15534 23485
= 470 310
imp 23487 89
all 23488
imp 23489 89
+ 11155 1
= 23491 1386
imp 23492 89
all 23493
imp 23494 89
imp 108 23495
imp 23490 23496
all 23497
= 23491 148
imp 23499 89
all 23500
imp 23501 89
imp 108 23502
imp 726 23503
all 23504
all 23505
spec 157 51 3748
spec 23506 168 23507
spec 23498 112 23508
spec 23486 112 23509
mp 15530 23510 15543
spec 92 112 3748
mp 13895 23511 23512
mp 23443 23480 23513
mp 23425 23438 23514
mp 23418 23421 23515
mp 693 3748 23516
* 1 23411
+ 23518 127
* 23519 273
+ 23520 5
= 23413 23521
spec 23383 23519 3748
s 703
* 23524 23379
+ 248 23525
* 1 23379
+ 23527 248
* 23528 661
+ 23529 17
= 23526 23530
s 22618
* 22052 389
+ 23533 5
* 23532 23534
+ 389 23535
* 1 23534
+ 23537 389
* 23538 22053
+ 23539 5
= 23536 23540
all 23541
s 22641
* 22087 17
+ 23544 5
* 23543 23545
+ 17 23546
* 1 23545
+ 23548 17
* 23549 22088
+ 23550 5
= 23547 23551
all 23552
all 23553
spec 688 272 3748
spec 23554 127 23555
spec 23542 5 23556
spec 23531 1 23557
mp 23522 23523 23558
intro 23559
mp 23385 23517 23560
intro 23561
mp 23388 3748 23562
= 22696 23393
imp 23564 89
all 23565
imp 23566 89
* 21278 1
= 23568 5
imp 23569 89
all 23570
imp 23571 89
+ 312 5
= 23573 21315
imp 23574 89
all 23575
imp 23576 89
imp 23577 89
imp 21314 23578
imp 23579 89
imp 23572 23580
imp 21322 23581
+ 23533 112
* 23327 23583
= 169 21324
imp 23585 89
all 23586
imp 23587 89
+ 21329 17
= 341 23589
imp 23590 89
all 23591
imp 23592 89
imp 23593 89
imp 23588 23594
imp 23595 89
* 21324 1
= 23597 5
imp 23598 89
all 23599
imp 23600 89
= 6370 23589
imp 23602 89
all 23603
imp 23604 89
imp 23605 89
imp 23588 23606
imp 23607 89
imp 23601 23608
imp 23596 23609
all 23610
= 169 21851
imp 23612 89
all 23613
imp 23614 89
+ 21856 17
= 267 23616
imp 23617 89
all 23618
imp 23619 89
imp 23620 89
imp 23615 23621
imp 23622 89
* 21851 1
= 23624 5
imp 23625 89
all 23626
imp 23627 89
+ 267 5
= 23629 23616
imp 23630 89
all 23631
imp 23632 89
imp 23633 89
imp 23615 23634
imp 23635 89
imp 23628 23636
imp 23623 23637
all 23638
all 23639
= 1045 695
imp 23641 89
all 23642
imp 23643 89
imp 23644 89
imp 693 23645
imp 23646 89
+ 1045 5
= 23648 695
imp 23649 89
all 23650
imp 23651 89
imp 23652 89
imp 693 23653
imp 23654 89
imp 707 23655
imp 23647 23656
all 23657
all 23658
all 23659
spec 721 389 3748
spec 23660 248 23661
spec 23640 5 23662
spec 23611 1 23663
spec 23582 23584 23664
mp 759 23665 3748
= 22696 23390
imp 23667 89
all 23668
imp 23669 89
* 390 351
s 23671
* 23672 127
s 23673
= 23568 23674
imp 23675 89
all 23676
imp 23677 89
* 23674 5
= 23568 23679
imp 23680 89
all 23681
imp 23682 89
imp 23678 23683
= 23597 17
imp 23685 89
all 23686
imp 23687 89
= 23597 69
imp 23689 89
all 23690
imp 23691 89
imp 23688 23692
all 23693
spec 503 23324 3748
spec 23694 23327 23695
spec 23684 23583 23696
* 6 351
s 23698
* 23699 1
= 23700 23674
imp 23701 89
all 23702
imp 23703 89
imp 3687 23704
spec 23705 5 3748
mp 744 23706 3748
mp 23670 23697 23707
mp 23567 23666 23708
intro 23709
intro 23710
gen 23711
gen 23712
mp 23405 23563 23713
intro 23714
mp 23408 23414 23715
intro 23716
mp 23376 3748 23717
intro 23718
gen 23719
mp 23335 23358 23720
intro 23721
dne 23722
intro 23723
intro 23724
intro 23725
gen 23726
gen 23727
gen 23728
gen 23729
mp 783 23322 23730
intro 23731
mp 693 3748 3748
intro 23733
intro 23734
mp 701 3748 23735
intro 23736
dne 23737
mp 693 3748 23738
mp 699 3748 3748
intro 23740
intro 23741
mp 701 3748 23742
intro 23743
dne 23744
+ 389 17
= 23746 23359
imp 23747 89
all 23748
imp 23749 89
= 22618 17
imp 23751 89
all 23752
+ 22093 127
= 1477 23754
imp 23755 89
all 23756
imp 23757 89
* 8 22053
+ 23759 112
= 23746 23760
spec 23756 8 3748
* 18 22088
+ 23763 127
= 21777 23764
* 5 22053
+ 23766 112
subst 5248 389 23767 3748 6361
* 17 22088
+ 23769 127
+ 23770 1
= 23771 23764
* 22088 5
= 1 23773
refl 22618
law 23775
subst 23774 22618 17 3748 23776
subst 13181 17 22618 23777 13183
+ 23770 23773
= 23779 1
* 1 9496
+ 2053 112
+ 17474 23782
+ 5 23783
+ 9531 23784
+ 23781 23785
+ 1 23786
= 1 23764
= 23764 1
+ 17474 2053
+ 5 23790
+ 9531 23791
+ 23781 23792
+ 1 23793
+ 23794 112
+ 17493 14688
+ 17 23796
+ 10626 23797
+ 18692 23798
+ 5 23799
+ 23800 127
= 23801 1
+ 23793 112
+ 1 23803
+ 23799 127
+ 5 23805
= 23806 8
= 23805 1
+ 23792 112
+ 23781 23809
+ 23798 127
+ 18692 23811
+ 18692 1
= 23812 23813
= 23811 1
+ 23791 112
+ 9531 23816
+ 23797 127
+ 10626 23818
+ 10626 1
= 23819 23820
= 23818 1
+ 23790 112
+ 5 23823
+ 23796 127
+ 17 23825
= 23826 25
+ 23796 1
+ 14688 1
+ 17493 23829
= 23828 23830
+ 17628 5
+ 23832 1
+ 17628 8
= 23833 23834
all 23835
spec 23 17474 3748
spec 23836 2053 23837
spec 23831 112 23838
refl 23824
law 23840
subst 23827 23823 23783 23839 23841
+ 23797 1
+ 17 23828
= 23843 23844
+ 112 8
= 159 23846
all 23847
spec 23 5 3748
spec 23848 23790 23849
spec 23845 112 23850
subst 23822 23824 23784 23842 23851
refl 23817
law 23853
subst 23821 23816 23784 23852 23854
+ 23798 1
+ 10626 23843
= 23856 23857
+ 15383 5
+ 23859 1
+ 15383 8
= 23860 23861
all 23862
spec 23 9531 3748
spec 23863 23791 23864
spec 23858 112 23865
subst 23815 23817 23785 23855 23866
refl 23810
law 23868
subst 23814 23809 23785 23867 23869
+ 23799 1
+ 18692 23856
= 23871 23872
+ 18699 5
+ 23874 1
+ 18699 8
= 23875 23876
all 23877
spec 23 23781 3748
spec 23878 23792 23879
spec 23873 112 23880
subst 23808 23810 23786 23870 23881
refl 23804
law 23883
subst 23807 23803 23786 23882 23884
+ 23800 1
+ 5 23871
= 23886 23887
spec 23 1 3748
spec 22 23793 23889
spec 23888 112 23890
subst 23802 23804 23787 23885 23891
= 23764 19574
= 23763 1
+ 9496 248
+ 51 23895
* 13 23896
+ 9662 389
+ 51 23898
* 5231 23899
= 23900 1
+ 23781 9531
+ 1 23902
+ 23903 23791
+ 18692 10626
+ 5 23905
+ 23906 23797
= 23907 1
+ 23902 23791
+ 1 23909
+ 23905 23797
+ 5 23911
= 23912 8
+ 23905 1
+ 18692 23820
= 23914 23915
spec 23878 9531 23879
spec 23916 23791 23917
refl 23910
law 23919
subst 23913 23909 23793 23918 23920
+ 23906 1
+ 5 23914
= 23922 23923
spec 22 23902 23889
spec 23924 23791 23925
subst 23908 23910 23794 23921 23926
* 1 23896
* 5 23896
+ 23928 23929
* 5 23899
* 17 23899
+ 23931 23932
= 23933 1
+ 23903 23929
+ 23906 23932
= 23936 23922
= 23932 1
* 5 23895
+ 14542 23939
* 17 51
* 17 23898
+ 23941 23942
= 23943 1
+ 5 23939
+ 17 23942
= 23946 25
+ 9662 1
* 17 23948
+ 17493 70
= 23949 23950
spec 18640 9496 18641
spec 23951 248 23952
refl 23945
law 23954
subst 23947 23939 23790 23953 23955
+ 1 23942
= 23943 23957
spec 53 5 3748
refl 23940
law 23960
subst 23958 14542 5 23959 23961
subst 23944 23945 23791 23956 23962
* 17 470
+ 23941 70
= 23964 23965
spec 18640 51 18641
spec 23966 23895 23967
subst 23938 23940 23791 23963 23968
refl 23935
law 23970
subst 23937 23929 23791 23969 23971
+ 1 23932
= 23933 23973
= 23931 1
* 1 23895
+ 52 23976
* 5 23898
+ 14542 23978
= 23979 1
+ 1 23976
+ 5 23978
= 23982 8
* 5 23948
+ 18692 59
= 23984 23985
spec 74 1 3748
spec 73 9496 23987
spec 23986 248 23988
refl 23981
law 23990
subst 23983 23976 23902 23989 23991
+ 1 23978
= 23979 23993
refl 23977
law 23995
subst 23994 52 1 14545 23996
subst 23980 23981 23903 23992 23997
* 5 470
+ 14542 59
= 23999 24000
spec 73 51 23987
spec 24001 23895 24002
subst 23975 23977 23903 23998 24003
refl 23930
law 24005
subst 23974 23928 23903 24004 24006
subst 23934 23935 23904 23972 24007
* 5231 1
+ 59 70
= 24009 24010
spec 80 1 3748
spec 79 5 24012
spec 24011 23896 24013
subst 23901 23930 23904 24008 24014
subst 23901 23904 23794 23927 24015
* 13 22053
* 5231 22088
= 24018 24009
= 22088 1
+ 23895 51
+ 23898 51
= 24022 1
+ 9496 16621
+ 9662 470
+ 51 23948
= 24025 24026
+ 17495 8
+ 17495 1
+ 5 24029
= 24028 24030
all 24031
spec 34 9496 3748
spec 24032 51 24033
spec 24027 248 24034
+ 9496 16650
+ 9662 16516
= 24037 23948
refl 24036
law 24039
subst 24038 16650 16621 16653 24040
+ 23898 1
+ 9662 1114
= 24042 24043
+ 17495 5
+ 24045 1
= 24046 24028
all 24047
spec 23 9496 3748
spec 24048 248 24049
spec 24044 51 24050
subst 24023 24036 24024 24041 24051
subst 24023 24024 23896 24035 24052
s 23895
= 1 24022
+ 23895 0
s 24056
+ 23898 0
s 24058
= 24059 193
add0 23895
law 24061
refl 24057
law 24063
subst 24060 24056 23895 24062 24064
addS 23895 0
law 24066
subst 24023 24057 24054 24065 24067
refl 24021
law 24069
subst 24055 24021 24054 24068 24070
= 22088 193
= 22087 1
+ 51 127
* 24074 248
* 16621 389
= 24076 1
+ 248 9496
spec 16651 9496 16652
+ 23448 9496
* 51 389
+ 24081 9662
+ 1 9662
= 24082 24083
spec 56 248 3748
refl 24080
law 24086
subst 24084 23448 248 24085 24087
= 18647 18649
spec 16896 127 16897
spec 24089 248 24090
subst 24077 24080 24078 24088 24091
subst 24077 24078 23895 24079 24092
= 22087 14680
= 310 1
+ 127 51
spec 19098 51 19099
= 1 16650
= 16650 1
s 14378
= 16657 193
add0 127
law 24102
refl 24100
law 24104
subst 24101 14378 127 24103 24105
addS 127 0
law 24107
subst 24099 24100 349 24106 24108
refl 24096
law 24110
subst 24098 24096 349 24109 24111
subst 24095 24096 24074 24097 24112
refl 22052
law 24114
subst 24094 349 24074 24113 24115
subst 24073 24075 23895 24093 24116
refl 22053
law 24118
subst 24072 22052 23895 24117 24119
subst 24020 24054 24021 24071 24120
subst 24020 24021 23896 24053 24121
refl 24017
law 24123
subst 24019 22053 23896 24122 24124
= 23763 22093
spec 23304 1 23305
refl 23759
law 24128
subst 24126 8 13 24127 24129
subst 23894 24017 23897 24125 24130
subst 23894 23897 23794 24016 24131
refl 23760
law 24133
subst 23893 23759 23794 24132 24134
subst 23789 23795 23787 23892 24135
subst 23788 23760 23787 24136 24134
+ 23784 23903
+ 14688 127
+ 17493 24139
+ 17 24140
+ 24141 23906
= 24142 1
+ 9531 23783
+ 23781 24144
+ 1 24145
+ 5 24146
+ 10626 24140
+ 18692 24148
+ 5 24149
+ 17 24150
= 24151 1
+ 5 24145
+ 1 24153
+ 17 24149
+ 5 24155
= 24156 8
= 24155 1
+ 5 24144
+ 23781 24159
+ 17 24148
+ 18692 24161
= 24162 23813
+ 17 23820
+ 10626 25
= 24164 24165
+ 5 113
= 23846 24167
all 24168
spec 34 5 3748
spec 24169 9531 24170
spec 24166 23783 24171
refl 24160
law 24173
subst 24163 24159 23785 24172 24174
+ 17 23813
+ 18692 25
= 24176 24177
spec 24169 23781 24170
spec 24178 24144 24179
subst 24158 24160 23786 24175 24180
refl 24154
law 24182
subst 24157 24153 23786 24181 24183
spec 24169 1 24170
spec 32 24145 24185
subst 24152 24154 23787 24184 24186
+ 23783 23903
+ 5 24188
+ 24140 23906
+ 17 24190
= 24191 25
= 24190 1
+ 9531 23782
+ 23781 24194
+ 1 24195
+ 17474 24196
+ 10626 24139
+ 18692 24198
+ 5 24199
+ 17493 24200
= 24201 1
+ 17474 24195
+ 1 24203
+ 17493 24199
+ 5 24205
= 24206 8
= 24205 1
+ 17474 24194
+ 23781 24209
+ 17493 24198
+ 18692 24211
= 24212 23813
+ 17493 23820
+ 17493 1
+ 10626 24215
= 24214 24216
+ 17628 1
+ 5 24218
= 23834 24219
all 24220
spec 34 17474 3748
spec 24221 9531 24222
spec 24217 23782 24223
refl 24210
law 24225
subst 24213 24209 24144 24224 24226
+ 17493 23813
+ 18692 24215
= 24228 24229
spec 24221 23781 24222
spec 24230 24194 24231
subst 24208 24210 24145 24227 24232
refl 24204
law 24234
subst 24207 24203 24145 24233 24235
+ 17493 8
+ 5 24215
= 24237 24238
spec 24221 1 24222
spec 24239 24195 24240
subst 24202 24204 24146 24236 24241
+ 23782 23903
+ 17474 24243
+ 24139 23906
+ 17493 24245
= 24246 24215
= 24245 1
+ 9531 112
+ 23781 24249
+ 1 24250
+ 2053 24251
+ 10626 127
+ 18692 24253
+ 5 24254
+ 14688 24255
= 24256 1
+ 2053 24250
+ 1 24258
+ 14688 24254
+ 5 24260
= 24261 8
= 24260 1
+ 2053 24249
+ 23781 24264
+ 14688 24253
+ 18692 24266
= 24267 23813
+ 14688 23820
+ 10626 23829
= 24269 24270
+ 10794 8
+ 5 16940
= 24272 24273
all 24274
spec 34 2053 3748
spec 24275 9531 24276
spec 24271 112 24277
refl 24265
law 24279
subst 24268 24264 24194 24278 24280
+ 14688 23813
+ 18692 23829
= 24282 24283
spec 24275 23781 24276
spec 24284 24249 24285
subst 24263 24265 24195 24281 24286
refl 24259
law 24288
subst 24262 24258 24195 24287 24289
+ 14688 8
+ 5 23829
= 24291 24292
spec 24275 1 24276
spec 24293 24250 24294
subst 24257 24259 24196 24290 24295
+ 112 23903
+ 2053 24297
+ 127 23906
+ 14688 24299
= 24300 23829
= 24299 1
+ 112 23902
+ 1 24303
+ 127 23905
+ 5 24305
= 24306 8
= 24305 1
+ 112 9531
+ 23781 24309
+ 127 10626
+ 18692 24311
= 24312 23813
= 128 19574
spec 15 112 3748
spec 24314 9531 24315
refl 24310
law 24317
subst 24313 24309 24249 24316 24318
+ 127 23813
+ 18692 128
= 24320 24321
+ 248 8
+ 5 2175
= 24323 24324
all 24325
spec 34 112 3748
spec 24326 23781 24327
spec 24322 9531 24328
subst 24308 24310 24250 24319 24329
refl 24304
law 24331
subst 24307 24303 24250 24330 24332
+ 5 128
= 16968 24334
spec 24326 1 24327
spec 24335 23902 24336
subst 24302 24304 24251 24333 24337
refl 24298
law 24339
subst 24301 24297 24251 24338 24340
+ 24139 1
+ 14688 128
= 24342 24343
+ 10794 5
+ 24345 1
= 24346 24272
all 24347
spec 23 2053 3748
spec 24348 112 24349
spec 24344 23903 24350
subst 24248 24298 24252 24341 24351
subst 24248 24252 24196 24296 24352
refl 24244
law 24354
subst 24247 24243 24196 24353 24355
+ 24140 1
+ 17493 24342
= 24357 24358
spec 23836 23782 23837
spec 24359 23903 24360
subst 24193 24244 24197 24356 24361
subst 24193 24197 24146 24242 24362
refl 24189
law 24364
subst 24192 24188 24146 24363 24365
+ 24141 1
+ 17 24357
= 24367 24368
spec 23848 23783 23849
spec 24369 23903 24370
subst 24143 24189 24147 24366 24371
subst 24143 24147 23787 24187 24372
+ 23784 22618
+ 24141 23773
= 24375 24367
= 23773 1
* 23896 1
* 23899 5
= 24379 1
* 23895 1
+ 55 24381
* 23898 5
+ 252 24383
= 24384 1
+ 1 24381
+ 5 24383
= 24387 8
= 24383 1
+ 9567 9560
+ 9664 15389
= 24391 1
+ 23781 9560
+ 18692 15389
= 24394 23813
refl 24393
law 24396
subst 24395 9560 9531 18002 24397
= 24391 18656
= 9664 1
* 127 9531
* 248 10626
= 24402 1
* 9533 248
* 2053 1
* 5 9560
= 24405 24406
spec 85 127 17995
spec 24407 248 24408
* 9519 248
* 9544 389
= 24411 14680
spec 9561 1 9562
refl 24410
law 24414
subst 24412 9519 9533 24413 24415
= 1 24411
spec 18372 1 18373
spec 9547 248 24418
subst 24417 24410 24401 24419 24415
subst 24403 24410 24404 24416 24420
subst 24403 24404 23781 24409 24421
* 248 15389
= 24423 9560
refl 9568
law 24425
subst 24424 9560 9531 18002 24426
spec 18864 1 18865
subst 24400 9568 24401 24427 24428
subst 24400 24401 23781 24422 24429
refl 24390
law 24431
subst 24399 9567 23781 24430 24432
subst 24392 24393 23902 24398 24433
* 23898 1
+ 9665 14656
= 24435 24436
* 24045 1
+ 18887 59
= 24438 24439
all 24440
spec 80 9496 3748
spec 24441 248 24442
spec 24437 1 24443
subst 24389 24390 23902 24434 24444
refl 24386
law 24446
subst 24388 24381 23902 24445 24447
+ 1 24383
= 24384 24449
refl 24382
law 24451
subst 24450 55 1 18658 24452
subst 24385 24386 23903 24448 24453
* 23899 1
+ 55 24435
= 24455 24456
spec 16896 23895 16897
spec 24457 1 24458
subst 24380 24382 23903 24454 24459
= 23773 64
subst 24461 22053 23896 24122 23776
subst 24377 24378 23903 24460 24462
refl 24374
law 24464
subst 24376 22618 23903 24463 24465
+ 1 23773
= 23779 24467
= 23770 1
= 23770 19574
= 23769 1
= 23769 70
refl 23766
law 24473
subst 24472 22053 23896 24122 24474
subst 24471 23929 23791 23969 24475
refl 23767
law 24477
subst 24470 23766 23791 24476 24478
subst 24469 23816 23784 23852 24479
+ 23767 22618
refl 24481
law 24482
subst 24468 23767 23784 24480 24483
subst 23780 24374 24138 24466 24484
subst 23780 24138 23787 24373 24485
subst 23780 23787 23760 24137 24486
subst 23772 22618 17 23778 24487
subst 23765 23767 389 23768 24488
mp 23761 23762 24489
intro 24490
mp 23758 3748 24491
intro 24492
gen 24493
mp 23753 3748 24494
intro 24495
dne 24496
mp 23750 3748 24497
intro 24498
gen 24499
mp 698 23745 24500
intro 24501
dne 24502
mp 712 23739 24503
intro 24504
intro 24505
intro 24506
gen 24507
gen 24508
gen 24509
gen 24510
gen 24511
mp 722 23732 24512
intro 24513
+ 5230 17
* 893 24515
+ 112 24516
= 24517 1
* 1 9590
* 112 112
* 17 24520
* 1 24521
+ 17 9590
+ 5 24523
+ 24522 24524
+ 24519 24525
+ 17465 24526
+ 64 24527
* 5 24515
+ 24529 112
* 24530 349
+ 24531 17
= 1 24532
= 24532 1
+ 24522 24523
+ 24519 24535
+ 17465 24536
+ 64 24537
+ 24538 5
* 127 127
* 112 24540
* 5 24541
+ 112 9490
+ 24542 24543
+ 9491 24544
+ 17504 24545
+ 14672 24546
+ 24547 17
= 24548 1
+ 24537 5
+ 64 24550
+ 24546 17
+ 14672 24552
= 24553 18212
= 24552 1
+ 24536 5
+ 17465 24556
+ 24545 17
+ 17504 24558
= 24559 17533
= 24558 1
+ 24535 5
+ 24519 24562
+ 24544 17
+ 9491 24564
+ 9491 1
= 24565 24566
= 24564 1
+ 24523 5
+ 24522 24569
+ 24543 17
+ 24542 24571
+ 24542 1
= 24572 24573
= 24571 1
+ 5 9590
+ 17 24576
+ 112 25
+ 17 113
= 24578 24579
all 24335
spec 34 17 3748
spec 24581 5 24582
spec 24580 9590 24583
+ 17 18190
+ 9490 17
+ 112 24586
= 24587 113
+ 9490 1
+ 1 9490
= 24589 24590
spec 15 9590 3748
spec 24591 5 24592
refl 24585
law 24594
subst 24588 18190 24576 24593 24595
+ 24543 1
+ 112 24589
= 24597 24598
spec 16970 9590 16971
spec 24599 5 24600
subst 24575 24585 24577 24596 24601
subst 24575 24577 24524 24584 24602
refl 24570
law 24604
subst 24574 24569 24524 24603 24605
+ 24544 1
+ 24542 24597
= 24607 24608
* 248 248
* 127 24610
* 17 24611
+ 24612 5
+ 24613 1
+ 24612 8
= 24614 24615
all 24616
spec 23 24522 3748
spec 24617 24523 24618
spec 24609 5 24619
subst 24568 24570 24525 24606 24620
refl 24563
law 24622
subst 24567 24562 24525 24621 24623
+ 24545 1
+ 9491 24607
= 24625 24626
+ 9646 5
+ 24628 1
+ 9646 8
= 24629 24630
all 24631
spec 23 24519 3748
spec 24632 24535 24633
spec 24627 5 24634
subst 24561 24563 24526 24624 24635
refl 24557
law 24637
subst 24560 24556 24526 24636 24638
+ 24546 1
+ 17504 24625
= 24640 24641
spec 17908 24536 17909
spec 24642 5 24643
subst 24555 24557 24527 24639 24644
refl 24551
law 24646
subst 24554 24550 24527 24645 24647
+ 24547 1
+ 14672 24640
= 24649 24650
spec 19118 24537 19119
spec 24651 5 24652
subst 24549 24551 24528 24648 24653
= 24532 42
= 24531 1
+ 24519 17
+ 64 24657
+ 51 112
* 24658 24659
+ 9491 112
+ 14672 24661
* 24662 24074
= 24663 1
+ 64 17465
+ 24665 24536
+ 14672 17504
+ 24667 1
+ 14672 17533
= 24668 24669
spec 19118 17465 19119
spec 24670 24536 24671
* 64 24659
* 24657 24659
+ 24673 24674
* 14672 24074
* 24661 24074
+ 24676 24677
= 24678 1
+ 24665 24674
+ 24667 24677
= 24681 24668
= 24677 1
+ 24519 24522
+ 24684 24523
+ 9491 24542
+ 24686 1
+ 9491 24573
= 24687 24688
spec 24632 24522 24633
spec 24689 24523 24690
* 24519 24659
* 17 24659
+ 24692 24693
* 9491 24074
* 112 24074
+ 24695 24696
= 24697 1
+ 24684 24693
+ 24686 24696
= 24700 24687
= 24696 1
+ 23941 9590
* 112 51
+ 24704 9490
= 24705 24590
spec 53 17 3748
refl 24703
law 24708
subst 24706 23941 17 24707 24709
* 112 470
+ 24704 492
= 24711 24712
* 127 8
+ 9555 9519
= 24714 24715
all 24716
spec 74 17 3748
spec 24717 51 24718
spec 24713 112 24719
subst 24702 24703 24523 24710 24720
refl 24699
law 24722
subst 24701 24693 24523 24721 24723
+ 1 24696
= 24697 24725
= 24695 1
* 24519 51
* 24519 112
+ 24728 24729
* 9491 51
* 9491 127
+ 24731 24732
= 24733 1
+ 24519 24729
+ 9491 24732
= 24736 24566
= 24732 1
* 9590 112
* 1 24739
* 9490 127
* 5 24741
= 24742 59
spec 9594 112 9600
refl 24740
law 24745
subst 24743 24739 24521 24744 24746
* 9491 1
* 5 9592
= 24748 24749
spec 85 9590 17995
spec 24750 112 24751
subst 24738 24740 24522 24747 24752
refl 24735
law 24754
subst 24737 24729 24522 24753 24755
+ 1 24732
= 24733 24757
spec 53 24519 3748
refl 24730
law 24760
subst 24758 24728 24519 24759 24761
subst 24734 24735 24684 24756 24762
* 9491 470
+ 24731 24748
= 24764 24765
* 9646 8
* 9646 5
* 9646 1
+ 24768 24769
= 24767 24770
all 24771
spec 74 24519 3748
spec 24772 51 24773
spec 24766 112 24774
subst 24727 24730 24684 24763 24775
refl 24694
law 24777
subst 24726 24692 24684 24776 24778
subst 24698 24699 24685 24724 24779
* 24661 1
+ 24748 492
= 24781 24782
* 24628 1
+ 24769 59
= 24784 24785
all 24786
spec 80 24519 3748
spec 24787 17 24788
spec 24783 24659 24789
subst 24683 24694 24685 24780 24790
subst 24683 24685 24536 24691 24791
refl 24680
law 24793
subst 24682 24674 24536 24792 24794
+ 1 24677
= 24678 24796
= 24676 1
* 64 51
+ 24799 18137
* 14672 51
+ 24801 18140
= 24802 1
+ 64 18137
+ 14672 18140
= 24805 18212
refl 24804
law 24807
subst 24806 18137 17465 18182 24808
+ 1 18140
= 24802 24810
spec 53 64 3748
refl 24800
law 24813
subst 24811 24799 64 24812 24814
subst 24803 24804 24665 24809 24815
* 14672 470
+ 24801 18178
= 24817 24818
spec 19078 51 19079
spec 24819 112 24820
subst 24798 24800 24665 24816 24821
refl 24675
law 24823
subst 24797 24673 24665 24822 24824
subst 24679 24680 24666 24795 24825
* 24662 1
+ 18178 24781
= 24827 24828
spec 18194 24657 18195
spec 24829 24659 24830
subst 24664 24675 24666 24826 24831
subst 24664 24666 24538 24672 24832
* 24658 387
* 24662 349
= 24835 24827
= 349 1
+ 112 51
spec 24314 51 24315
= 1 24096
= 24096 1
s 14309
= 24100 193
add0 112
law 24844
refl 24842
law 24846
subst 24843 14309 112 24845 24847
addS 112 0
law 24849
subst 24841 24842 387 24848 24850
refl 24838
law 24852
subst 24840 24838 387 24851 24853
subst 24837 24838 24659 24839 24854
refl 24834
law 24856
subst 24836 387 24659 24855 24857
* 1 349
= 24531 24859
= 24530 1
+ 64 24519
+ 24862 17
+ 14672 9491
+ 24864 1
+ 14672 24566
= 24865 24866
spec 19118 24519 19119
spec 24867 17 24868
= 24530 21777
= 24529 1
* 1 24576
* 5 25
+ 14672 59
= 24873 24874
spec 73 5 23987
spec 24875 9590 24876
= 24529 59
= 24515 1
= 24515 42
refl 678
law 24881
subst 24880 586 9590 9605 24882
subst 24879 18190 24576 24593 24883
refl 681
law 24885
subst 24878 678 24576 24884 24886
subst 24871 24872 24862 24877 24887
refl 682
law 24889
subst 24870 681 24862 24888 24890
subst 24861 24863 24658 24869 24891
refl 683
law 24893
subst 24860 682 24658 24892 24894
subst 24656 24834 24660 24858 24895
subst 24656 24660 24538 24833 24896
refl 684
law 24898
subst 24655 683 24538 24897 24899
subst 24534 24539 24528 24654 24900
subst 24533 684 24528 24901 24899
+ 24522 24576
+ 24519 24903
+ 17465 24904
+ 64 24905
+ 17 24906
+ 17 9490
+ 24542 24908
+ 9491 24909
+ 17504 24910
+ 14672 24911
+ 112 24912
= 24913 1
+ 17 24905
+ 64 24915
+ 112 24911
+ 14672 24917
= 24918 18212
= 24917 1
+ 17 24904
+ 17465 24921
+ 112 24910
+ 17504 24923
= 24924 17533
= 24923 1
+ 17 24903
+ 24519 24927
+ 112 24909
+ 9491 24929
= 24930 24566
= 24929 1
+ 24522 24577
+ 112 24908
+ 24542 24934
= 24935 24573
refl 24933
law 24937
subst 24936 24577 24524 24584 24938
+ 112 24573
+ 24542 113
= 24940 24941
spec 24581 24522 24582
spec 24942 24576 24943
subst 24932 24933 24525 24939 24944
refl 24928
law 24946
subst 24931 24927 24525 24945 24947
+ 112 24566
+ 9491 113
= 24949 24950
spec 24581 24519 24582
spec 24951 24903 24952
subst 24926 24928 24526 24948 24953
refl 24922
law 24955
subst 24925 24921 24526 24954 24956
+ 112 17533
+ 17504 113
= 24958 24959
spec 24581 17465 24582
spec 24960 24904 24961
subst 24920 24922 24527 24957 24962
refl 24916
law 24964
subst 24919 24915 24527 24963 24965
+ 112 18212
+ 14672 113
= 24967 24968
spec 24581 64 24582
spec 24969 24905 24970
subst 24914 24916 24528 24966 24971
= 24517 113
= 24516 1
+ 1 9629
+ 51 24975
* 24976 24576
+ 5 9510
+ 51 24978
* 24979 24908
= 24980 1
+ 17465 24684
+ 64 24982
+ 24576 24983
+ 17504 24686
+ 14672 24985
+ 24908 24986
= 24987 1
+ 24522 9590
+ 24519 24989
+ 17465 24990
+ 64 24991
+ 5 24992
+ 24542 9490
+ 9491 24994
+ 17504 24995
+ 14672 24996
+ 17 24997
= 24998 1
+ 5 24991
+ 64 25000
+ 17 24996
+ 14672 25002
= 25003 18212
= 25002 1
+ 5 24990
+ 17465 25006
+ 17 24995
+ 17504 25008
= 25009 17533
= 25008 1
+ 5 24989
+ 24519 25012
+ 17 24994
+ 9491 25014
= 25015 24566
+ 17 24573
+ 24542 25
= 25017 25018
spec 24169 24522 24170
spec 25019 9590 25020
refl 25013
law 25022
subst 25016 25012 24903 25021 25023
+ 17 24566
+ 9491 25
= 25025 25026
spec 24169 24519 24170
spec 25027 24989 25028
subst 25011 25013 24904 25024 25029
refl 25007
law 25031
subst 25010 25006 24904 25030 25032
+ 17 17533
+ 17504 25
= 25034 25035
spec 24169 17465 24170
spec 25036 24990 25037
subst 25005 25007 24905 25033 25038
refl 25001
law 25040
subst 25004 25000 24905 25039 25041
+ 17 18212
+ 14672 25
= 25043 25044
spec 24169 64 24170
spec 25045 24991 25046
subst 24999 25001 24906 25042 25047
+ 9590 24983
+ 5 25049
+ 9490 24986
+ 17 25051
= 25052 25
= 25051 1
+ 9590 24982
+ 64 25055
+ 9490 24985
+ 14672 25057
= 25058 18212
= 25057 1
+ 9590 24684
+ 17465 25061
+ 9490 24686
+ 17504 25063
= 25064 17533
= 25063 1
+ 9590 24522
+ 24519 25067
+ 9490 24542
+ 9491 25069
= 25070 24566
spec 24591 24522 24592
refl 25068
law 25073
subst 25071 25067 24989 25072 25074
+ 9490 24566
+ 9491 24589
= 25076 25077
+ 9496 8
+ 9496 1
+ 5 25080
= 25079 25081
all 25082
spec 34 9590 3748
spec 25083 24519 25084
spec 25078 24522 25085
subst 25066 25068 24990 25075 25086
refl 25062
law 25088
subst 25065 25061 24990 25087 25089
+ 9490 17533
+ 17504 24589
= 25091 25092
spec 25083 17465 25084
spec 25093 24684 25094
subst 25060 25062 24991 25090 25095
refl 25056
law 25097
subst 25059 25055 24991 25096 25098
+ 9490 18212
+ 14672 24589
= 25100 25101
spec 25083 64 25084
spec 25102 24982 25103
subst 25054 25056 24992 25099 25104
refl 25050
law 25106
subst 25053 25049 24992 25105 25107
+ 24908 1
+ 17 24589
= 25109 25110
spec 23848 9590 23849
spec 25111 24983 25112
subst 24988 25050 24993 25108 25113
subst 24988 24993 24906 25048 25114
* 51 24576
* 24975 24576
+ 25116 25117
* 51 24908
* 24978 24908
+ 25119 25120
= 25121 1
+ 24576 25117
+ 24908 25120
= 25124 25109
= 25120 1
+ 17465 24522
+ 24862 25127
+ 17504 24542
+ 24864 25129
= 25130 1
+ 24519 25127
+ 64 25132
+ 9491 25129
+ 14672 25134
= 25135 18212
+ 9491 17533
+ 17504 24566
= 25137 25138
+ 5 9648
= 24630 25140
all 25141
spec 34 24519 3748
spec 25142 17465 25143
spec 25139 24522 25144
refl 25133
law 25146
subst 25136 25132 24982 25145 25147
spec 24867 25127 24868
subst 25131 25133 24983 25148 25149
* 9629 24576
+ 24872 25151
* 5 24908
* 9510 24908
+ 25153 25154
= 25155 1
+ 24862 25151
+ 24864 25154
= 25158 24865
= 25154 1
* 9629 5
* 9629 9590
+ 25161 25162
* 9510 17
* 9510 9490
+ 25164 25165
= 25166 1
+ 17465 25162
+ 17504 25165
= 25169 17533
= 25165 1
* 112 9590
* 1 25172
* 127 9490
* 5 25174
= 25175 59
= 25174 1
* 586 112
* 5230 127
= 25179 9533
refl 25178
law 25181
subst 25180 586 9590 9605 25182
= 1 25179
spec 9612 112 9613
subst 25184 25178 25172 25185 25182
subst 25177 25178 24739 25183 25186
subst 25177 24739 24521 24744 25187
refl 25173
law 25189
subst 25176 25172 24521 25188 25190
* 9510 1
* 5 9519
= 25192 25193
spec 85 112 17995
spec 25194 9590 25195
subst 25171 25173 24522 25191 25196
refl 25168
law 25198
subst 25170 25162 24522 25197 25199
+ 1 25165
= 25166 25201
= 25164 1
* 1 148
* 5 146
= 25205 59
refl 25204
law 25207
subst 25206 148 9515 9536 25208
spec 25194 5 25195
subst 25203 25204 17465 25209 25210
refl 25163
law 25212
subst 25202 25161 17465 25211 25213
subst 25167 25168 25127 25200 25214
* 9510 25
+ 25164 25192
= 25216 25217
* 9512 8
* 9512 5
* 9512 1
+ 25220 25221
= 25219 25222
all 25223
spec 74 9629 3748
spec 25224 5 25225
spec 25218 9590 25226
subst 25160 25163 25127 25215 25227
refl 25157
law 25229
subst 25159 25151 25127 25228 25230
+ 1 25154
= 25155 25232
refl 25152
law 25234
subst 25233 24872 24862 24877 25235
subst 25156 25157 25128 25231 25236
* 24978 1
+ 59 25192
= 25238 25239
spec 79 9629 24012
spec 25240 24576 25241
subst 25126 25152 25128 25237 25242
subst 25126 25128 24983 25150 25243
refl 25123
law 25245
subst 25125 25117 24983 25244 25246
+ 1 25120
= 25121 25248
= 25119 1
* 51 9590
+ 252 25251
* 51 9490
+ 11155 25253
= 25254 1
+ 5 25251
+ 17 25253
= 25257 25
spec 56 9590 3748
refl 25256
law 25260
subst 25258 25251 9590 25259 25261
+ 1 25253
= 25254 25263
refl 25252
law 25265
subst 25264 252 5 18279 25266
subst 25255 25256 24576 25262 25267
* 51 25
+ 11155 55
= 25269 25270
spec 18114 5 18115
spec 25271 9590 25272
subst 25250 25252 24576 25268 25273
refl 25118
law 25275
subst 25249 25116 24576 25274 25276
subst 25122 25123 24984 25247 25277
* 24979 1
+ 55 25238
= 25279 25280
spec 16896 24975 16897
spec 25281 24576 25282
subst 24981 25118 24984 25278 25283
subst 24981 24984 24906 25115 25284
* 24976 678
* 24979 24515
= 25287 25279
refl 25286
law 25289
subst 25288 678 24576 24884 25290
* 1 24515
= 24516 25292
= 893 1
+ 24975 51
+ 24978 51
= 25296 1
+ 51 9629
+ 1 25298
+ 5 470
= 25300 16548
spec 34 1 3748
spec 33 51 25302
spec 25301 9629 25303
+ 9629 51
+ 1 25305
+ 9510 51
+ 5 25307
= 25308 8
+ 9510 1
+ 1 9510
= 25310 25311
spec 15 9629 3748
spec 25312 51 25313
refl 25306
law 25315
subst 25309 25305 25298 25314 25316
+ 24978 1
+ 5 25310
= 25318 25319
spec 22 9629 23889
spec 25320 51 25321
subst 25297 25306 25299 25317 25322
subst 25297 25299 24976 25304 25323
s 24975
= 1 25296
+ 24975 0
s 25327
+ 24978 0
s 25329
= 25330 193
add0 24975
law 25332
refl 25328
law 25334
subst 25331 25327 24975 25333 25335
addS 24975 0
law 25337
subst 25297 25328 25325 25336 25338
refl 25295
law 25340
subst 25326 25295 25325 25339 25341
= 893 193
= 796 1
* 24659 1
* 24074 5
= 25346 1
+ 55 492
+ 252 9555
= 25349 1
+ 1 492
+ 5 9555
= 25352 8
spec 9534 1 9535
refl 25351
law 25355
subst 25353 492 9629 25354 25356
+ 1 9555
= 25349 25358
refl 25348
law 25360
subst 25359 55 1 18658 25361
subst 25350 25351 24975 25357 25362
* 24074 1
+ 55 9519
= 25364 25365
spec 16896 112 16897
spec 25366 1 25367
subst 25347 25348 24975 25363 25368
= 796 64
refl 541
law 25371
subst 25370 387 24659 24855 25372
subst 25344 25345 24975 25369 25373
refl 677
law 25375
subst 25343 541 24975 25374 25376
subst 25294 25325 25295 25342 25377
subst 25294 25295 24976 25324 25378
refl 679
law 25380
subst 25293 677 24976 25379 25381
subst 24974 25286 24977 25291 25382
subst 24974 24977 24906 25285 25383
refl 680
law 25385
subst 24973 679 24906 25384 25386
subst 24518 24907 24528 24972 25387
subst 24518 24528 684 24902 25388
gen 25389
gen 25390
gen 25391
gen 25392
mp 689 24514 25393
intro 25394
imp 656 23331
all 25396
imp 25397 89
all 25398
imp 25399 89
imp 204 25400
all 25401
spec 25401 1 3748
spec 92 1 3748
mp 92 25403 25404
intro 25405
imp 540 23331
all 25407
imp 25408 89
all 25409
imp 25410 89
imp 612 25411
imp 25401 25412
all 25413
imp 1240 667
all 25415
imp 25416 89
all 25417
imp 25418 89
imp 97 25419
ind 25401
* 6 112
s 25422
* 25423 1
* 273 0
s 25425
= 25424 25426
imp 25427 89
all 25428
imp 25429 89
imp 1240 25430
all 25431
spec 25417 0 3748
spec 181 1 3748
imp 97 186
imp 454 25435
imp 108 11243
imp 1741 25437
all 25438
spec 125 193 3748
spec 25439 0 25440
spec 25436 1 25441
mp 1240 25442 3748
mp 97 25443 12175
mp 180 25434 25444
intro 25445
dne 25446
intro 25447
gen 25448
mp 25432 25433 25449
intro 25450
intro 25451
mp 25420 25421 25452
spec 22577 5 22578
mp 102 25454 22580
mp 612 25455 3748
mp 204 3748 25456
* 22088 17
s 25458
= 23341 25459
imp 25460 89
all 25461
imp 25462 89
imp 14103 25463
all 25464
imp 25465 89
all 25466
imp 25467 89
* 617 5
= 25469 23532
imp 25470 89
all 25471
imp 25472 89
imp 25473 89
all 25474
* 746 5
= 25476 23543
imp 25477 89
all 25478
imp 25479 89
imp 25480 89
all 25481
imp 25482 89
imp 14062 25483
imp 13895 25484
imp 22086 25485
imp 22079 25486
imp 21662 22136
imp 483 25488
all 25489
* 912 5
s 23568
= 25491 25492
imp 25493 89
all 25494
imp 25495 89
imp 25496 89
all 25497
imp 25498 89
imp 612 25499
imp 12296 25500
imp 25490 25501
imp 22132 25502
all 25503
= 470 351
imp 25505 89
all 25506
imp 25507 89
= 59 312
imp 25509 89
all 25510
imp 25511 89
imp 601 25512
imp 483 25513
all 25514
* 944 5
* 21398 1
s 25517
= 25516 25518
imp 25519 89
all 25520
imp 25521 89
imp 25522 89
all 25523
imp 25524 89
imp 612 25525
imp 234 25526
imp 25515 25527
imp 25508 25528
all 25529
all 25530
spec 633 112 3748
spec 25531 17 25532
spec 25504 17 25533
spec 25487 5 25534
mp 597 25535 3748
mp 608 25536 3748
spec 92 17 3748
mp 13839 25537 25538
mp 965 25539 3748
= 7 310
imp 25541 89
all 25542
imp 25543 89
* 23672 17
s 25545
= 23700 25546
imp 25547 89
all 25548
imp 25549 89
imp 25544 25550
all 25551
imp 25552 89
all 25553
imp 25554 89
= 7 390
imp 25556 89
all 25557
imp 25558 89
* 22348 1
* 22376 17
s 25561
= 25560 25562
imp 25563 89
all 25564
imp 25565 89
imp 25559 25566
all 25567
imp 25568 89
all 25569
imp 25570 89
* 127 25546
+ 25572 17
* 23672 25573
s 25574
= 23700 25575
imp 25576 89
all 25577
imp 25578 89
imp 25544 25579
all 25580
* 17 23532
+ 25582 1
spec 25569 25583 3748
* 944 1
= 25585 5
imp 25586 89
all 25587
imp 25588 89
s 23773
* 23390 25590
* 112 25590
+ 25592 5
* 22088 25593
s 25594
= 1 25575
* 23672 1
s 25597
* 127 25598
+ 25599 1
* 23672 25600
s 25601
* 23674 25598
= 25602 25603
* 22376 1
s 25605
* 5 25606
+ 25607 1
* 22376 25608
s 25609
* 22376 5
s 25611
* 25612 25606
= 25610 25613
all 25614
spec 644 22088 3748
spec 25615 112 25616
spec 25604 5 25617
refl 25595
law 25619
subst 25596 25595 25591 25618 25620
imp 12593 89
* 23674 25546
= 23700 25623
imp 25624 89
all 25625
imp 25626 89
* 22376 248
s 25628
= 25585 25629
imp 25630 89
all 25631
imp 25632 89
* 25629 5
= 25585 25634
imp 25635 89
all 25636
imp 25637 89
imp 25633 25638
= 23624 17
imp 25640 89
all 25641
imp 25642 89
= 23624 69
imp 25644 89
all 25645
imp 25646 89
imp 25643 25647
all 25648
* 193 389
s 25650
spec 503 25651 3748
spec 25649 23390 25652
spec 25639 25590 25653
= 25560 25629
imp 25655 89
all 25656
imp 25657 89
imp 3687 25658
spec 25659 1 3748
spec 209 127 23278
spec 506 1 3748
spec 505 127 25662
mp 25544 25663 3748
mp 13175 25661 25664
mp 25622 25665 3748
mp 2168 25660 25666
mp 23704 25654 25667
mp 25627 3748 25668
intro 25669
* 22376 112
s 25671
* 25629 25672
= 25560 25673
imp 25674 89
all 25675
imp 25676 89
subst 5247 1 127 3748 6364
* 390 312
s 25679
* 25680 1
= 25681 5
imp 25682 89
all 25683
imp 25684 89
* 25590 23390
= 1 25623
* 23674 1
* 1 23674
= 25688 25689
spec 66 23390 3748
spec 25690 25590 25691
refl 25591
law 25693
subst 25687 25591 25686 25692 25694
* 21368 1
= 25696 25546
imp 25697 89
all 25698
imp 25699 89
= 25681 25672
imp 25701 89
all 25702
imp 25703 89
* 25672 5
= 25681 25705
imp 25706 89
all 25707
imp 25708 89
imp 25704 25709
* 352 341
s 25711
* 25712 1
= 25713 17
imp 25714 89
all 25715
imp 25716 89
= 25713 69
imp 25718 89
all 25719
imp 25720 89
imp 25717 25721
all 25722
spec 503 21339 3748
spec 25723 25590 25724
spec 25710 23390 25725
* 21339 17
= 25727 25590
spec 25698 17 3748
mp 25728 25729 3748
intro 25730
mp 25700 25726 25731
subst 25685 25686 25591 25695 25732
subst 25677 127 1 25678 25733
mp 25627 3748 25734
intro 25735
mp 25622 25670 25736
intro 25737
dne 25738
subst 25589 25591 25595 25621 25739
intro 25740
gen 25741
mp 25581 25584 25742
intro 25743
mp 25571 3748 25744
intro 25745
gen 25746
mp 25472 3748 25747
intro 25748
dne 25749
mp 25555 3748 25750
intro 25751
gen 25752
mp 25475 25540 25753
intro 25754
dne 25755
mp 25468 3748 25756
intro 25757
gen 25758
mp 25399 25457 25759
intro 25760
dne 25761
intro 25762
intro 25763
gen 25764
mp 25414 25453 25765
mp 25402 25406 25766
intro 25767
intro 25768
gen 25769
gen 25770
mp 676 25395 25771
intro 25772
s 148
* 17 25774
+ 25775 5
* 112 25776
s 25777
= 25778 1
* 17 17
* 5 25780
* 1 25781
+ 9574 14672
+ 25782 25783
+ 51 25784
s 586
* 25786 25774
= 1 25787
= 25787 1
+ 51 14672
+ 51 9574
* 25790 25791
+ 51 9590
+ 51 9515
* 25793 25794
= 25795 1
+ 25782 14672
+ 25791 25797
* 5 24521
+ 25799 9590
+ 25794 25800
= 25801 1
+ 9574 25797
+ 51 25803
+ 9515 25800
+ 51 25805
= 25806 470
+ 25799 1
+ 9515 25808
+ 9515 1
+ 25799 25810
= 25809 25811
+ 9517 8
+ 9517 1
+ 5 25814
= 25813 25815
all 25816
spec 34 9574 3748
spec 25817 25782 25818
spec 25812 14672 25819
refl 25804
law 25821
subst 25807 25803 25784 25820 25822
+ 25794 1
+ 51 25810
= 25824 25825
spec 16550 9574 16551
spec 25826 25797 25827
subst 25802 25804 25785 25823 25828
* 51 25791
* 14672 25791
+ 25830 25831
* 51 25794
* 9590 25794
+ 25833 25834
= 25835 1
+ 25791 25831
+ 25794 25834
= 25838 25824
= 25834 1
+ 14672 25782
+ 9590 1
+ 1 9590
= 25842 25843
spec 15 14672 3748
spec 25844 25782 25845
* 14672 9574
+ 24801 25847
* 9590 51
* 9590 9515
+ 25849 25850
= 25851 1
+ 14672 25847
+ 9590 25850
= 25854 25842
= 25850 1
* 1 25780
* 5 25857
* 5 24520
* 17 25859
= 25860 1
* 64 25780
spec 18180 25780 18181
* 59 25780
* 69 24520
* 1 24520
= 25865 25866
refl 25864
law 25868
subst 25867 59 64 18224 25869
= 1 25865
spec 84 25780 18229
subst 25871 25864 25858 25872 25869
subst 25861 25864 25862 25870 25873
subst 25861 25862 25782 25863 25874
* 17 9574
* 5 25876
* 112 9515
* 17 25878
= 25879 70
= 25878 1
* 9574 17
* 9515 1
* 5 492
= 25883 25884
spec 85 17 17995
spec 25885 17 25886
* 70 17
* 148 112
= 25889 9629
spec 14719 1 14720
refl 25888
law 25892
subst 25890 70 9574 25891 25893
= 1 25889
spec 9598 1 9599
spec 9524 17 25896
subst 25895 25888 25876 25897 25893
subst 25881 25888 25882 25894 25898
subst 25881 25882 25857 25887 25899
refl 25877
law 25901
subst 25880 25876 25857 25900 25902
spec 14730 9574 14731
subst 25856 25877 25858 25903 25904
subst 25856 25858 25782 25875 25905
refl 25853
law 25907
subst 25855 25847 25782 25906 25908
+ 1 25850
= 25851 25910
spec 53 14672 3748
refl 25848
law 25913
subst 25911 24801 14672 25912 25914
subst 25852 25853 25841 25909 25915
* 9590 470
+ 25849 14728
= 25917 25918
* 9490 8
+ 9507 9592
= 25920 25921
all 25922
spec 74 14672 3748
spec 25923 51 25924
spec 25919 9574 25925
subst 25840 25848 25841 25916 25926
subst 25840 25841 25797 25846 25927
refl 25837
law 25929
subst 25839 25831 25797 25928 25930
+ 1 25834
= 25835 25932
= 25833 1
* 51 9574
+ 11842 25935
* 51 9515
+ 11842 25937
= 25938 1
+ 51 25935
+ 51 25937
= 25941 470
spec 56 9574 3748
refl 25940
law 25944
subst 25942 25935 9574 25943 25945
+ 1 25937
= 25938 25947
refl 25936
law 25949
subst 25948 11842 51 11924 25950
subst 25939 25940 25791 25946 25951
* 51 470
+ 11842 55
= 25953 25954
spec 18114 51 18115
spec 25955 9574 25956
subst 25934 25936 25791 25952 25957
refl 25832
law 25959
subst 25933 25830 25791 25958 25960
subst 25836 25837 25798 25931 25961
* 25793 1
+ 55 14728
= 25963 25964
spec 16896 14672 16897
spec 25965 25791 25966
subst 25796 25832 25798 25962 25967
subst 25796 25798 25785 25829 25968
* 25790 635
* 25793 25774
= 25971 25963
= 25774 1
+ 9574 51
+ 1 9515
= 25810 25975
spec 15 9574 3748
spec 25976 51 25977
s 9574
+ 9515 51
= 1 25980
= 25980 1
+ 9574 0
s 25983
+ 9515 0
s 25985
= 25986 193
add0 9574
law 25988
refl 25984
law 25990
subst 25987 25983 9574 25989 25991
addS 9574 0
law 25993
subst 25982 25984 25979 25992 25994
refl 25974
law 25996
subst 25981 25974 25979 25995 25997
= 25774 193
refl 635
law 26000
subst 25999 70 9574 25891 26001
subst 25973 25979 25974 25998 26002
subst 25973 25974 25791 25978 26003
refl 25970
law 26005
subst 25972 635 25791 26004 26006
* 1 25774
= 25787 26008
= 25786 1
+ 14672 51
spec 25844 51 25845
s 14672
+ 9590 51
= 1 26014
= 26014 1
+ 14672 0
s 26017
+ 9590 0
s 26019
= 26020 193
add0 14672
law 26022
refl 26018
law 26024
subst 26021 26017 14672 26023 26025
addS 14672 0
law 26027
subst 26016 26018 26013 26026 26028
refl 26011
law 26030
subst 26015 26011 26013 26029 26031
= 25786 193
refl 640
law 26034
subst 26033 69 14672 14721 26035
subst 26010 26013 26011 26032 26036
subst 26010 26011 25790 26012 26037
refl 641
law 26039
subst 26009 640 25790 26038 26040
subst 25789 25970 25792 26007 26041
subst 25789 25792 25785 25969 26042
subst 25788 641 25785 26043 26040
+ 25784 51
+ 9515 9590
+ 25799 26046
+ 26047 51
= 26048 1
+ 51 25783
+ 25782 26050
+ 25799 470
+ 51 25808
= 26052 26053
* 17 24541
+ 26055 8
+ 26055 1
+ 5 26057
= 26056 26058
all 26059
spec 34 25782 3748
spec 26060 51 26061
spec 26054 25783 26062
+ 25783 51
+ 25782 26064
+ 26046 51
+ 25799 26066
= 26067 25808
= 26066 1
+ 9574 25790
+ 9515 470
= 26071 25825
spec 25817 51 25818
spec 26072 14672 26073
+ 9574 26011
+ 9515 26014
= 26076 25810
refl 26075
law 26078
subst 26077 26011 25790 26012 26079
+ 26046 1
+ 9515 25842
= 26081 26082
+ 9517 5
+ 26084 1
= 26085 25813
all 26086
spec 23 9574 3748
spec 26087 14672 26088
spec 26083 51 26089
subst 26069 26075 26070 26080 26090
subst 26069 26070 26050 26074 26091
refl 26065
law 26093
subst 26068 26064 26050 26092 26094
+ 26047 1
+ 25799 26081
= 26096 26097
+ 26055 5
+ 26099 1
= 26100 26056
all 26101
spec 23 25782 3748
spec 26102 25783 26103
spec 26098 51 26104
subst 26049 26065 26051 26095 26105
subst 26049 26051 25785 26063 26106
s 25784
= 1 26048
+ 25784 0
s 26110
+ 26047 0
s 26112
= 26113 193
add0 25784
law 26115
refl 26111
law 26117
subst 26114 26110 25784 26116 26118
addS 25784 0
law 26120
subst 26049 26111 26108 26119 26121
refl 26045
law 26123
subst 26109 26045 26108 26122 26124
= 25778 193
= 25777 1
* 1 14672
+ 26128 5
+ 1 26129
* 17 26130
* 5 9590
+ 26132 17
+ 5 26133
* 112 26134
= 26135 1
* 17 26129
+ 70 26137
* 112 26133
+ 148 26139
= 26140 1
+ 9574 26137
+ 9515 26139
= 26143 25810
= 26139 1
* 17 26128
+ 26146 69
* 112 26132
+ 26148 586
= 26149 1
+ 25782 69
+ 25799 586
= 26152 25808
refl 26151
law 26154
subst 26153 69 14672 14721 26155
+ 1 586
= 26149 26157
= 26148 1
* 17 14672
* 1 26160
* 5 25172
= 26162 59
= 25172 1
* 14672 17
spec 14730 17 14731
* 69 17
= 25178 9629
refl 26167
law 26169
subst 26168 69 14672 14721 26170
= 1 25178
* 112 70
= 3441 26173
spec 9598 5 9599
spec 26174 17 26175
subst 26172 26167 26160 26176 26170
subst 26164 26167 26165 26171 26177
subst 26164 26165 25781 26166 26178
refl 26161
law 26180
subst 26163 26160 25781 26179 26181
* 9574 14672
spec 25885 14672 25886
* 70 14672
* 148 9590
= 26186 24519
refl 26185
law 26188
subst 26187 70 9574 25891 26189
= 1 26186
spec 9524 14672 25896
subst 26191 26185 26146 26192 26189
subst 26159 26185 26183 26190 26193
subst 26159 26183 26161 26184 26194
subst 26159 26161 25782 26182 26195
refl 26147
law 26197
subst 26158 26146 25782 26196 26198
subst 26150 26151 25797 26156 26199
+ 26132 1
* 112 26201
+ 26148 492
= 26202 26203
spec 24717 26128 24718
spec 26204 5 26205
subst 26145 26147 25797 26200 26206
refl 26142
law 26208
subst 26144 26137 25797 26207 26209
+ 1 26139
= 26140 26211
refl 26138
law 26213
subst 26212 70 9574 25891 26214
subst 26141 26142 25803 26210 26215
spec 24717 1 24718
spec 18639 26129 26217
subst 26136 26138 25803 26216 26218
subst 26136 25803 25784 25820 26219
= 25777 492
= 25776 1
+ 26129 1
+ 26133 5
= 26224 1
+ 26128 13
+ 26132 8
+ 5 26201
= 26227 26228
+ 9492 8
+ 9492 1
+ 5 26231
= 26230 26232
all 26233
spec 34 26128 3748
spec 26234 1 26235
spec 26229 5 26236
+ 26128 8
+ 26132 18
= 26239 26201
refl 26238
law 26241
subst 26240 8 13 24127 26242
+ 26133 1
+ 26132 25
= 26244 26245
+ 9492 5
+ 26247 1
= 26248 26230
all 26249
spec 23 26128 3748
spec 26250 5 26251
spec 26246 1 26252
subst 26225 26238 26226 26243 26253
subst 26225 26226 26130 26237 26254
= 25776 13
= 25775 1
* 5 25791
* 17 25794
= 26259 1
+ 5 26128
spec 23304 26128 23305
* 5 9574
+ 14542 26263
* 17 9515
+ 23941 26265
= 26266 1
+ 5 26263
+ 17 26265
= 26269 25
= 26265 1
* 64 17
spec 18180 17 18181
* 59 17
* 69 112
= 26275 9629
refl 26274
law 26277
subst 26276 59 64 18224 26278
= 1 26275
spec 84 17 18229
subst 26280 26274 26263 26281 26278
subst 26271 26274 26272 26279 26282
subst 26271 26272 26128 26273 26283
refl 26268
law 26285
subst 26270 26263 26128 26284 26286
+ 1 26265
= 26266 26288
refl 26264
law 26290
subst 26289 14542 5 23959 26291
subst 26267 26268 26261 26287 26292
spec 23966 9574 23967
subst 26260 26264 26261 26293 26294
subst 26260 26261 26129 26262 26295
= 25775 70
refl 636
law 26298
subst 26297 635 25791 26004 26299
subst 26257 26258 26129 26296 26300
refl 637
law 26302
subst 26256 636 26129 26301 26303
subst 26222 26223 26130 26255 26304
refl 638
law 26306
subst 26221 637 26130 26305 26307
subst 26127 26131 25784 26220 26308
refl 639
law 26310
subst 26126 638 25784 26309 26311
subst 25779 26108 26045 26125 26312
subst 25779 26045 25785 26107 26313
subst 25779 25785 641 26044 26314
gen 26315
gen 26316
gen 26317
mp 645 25773 26318
intro 26319
* 11258 5
* 21339 1
s 26322
= 26321 26323
imp 26324 89
all 26325
imp 26326 89
imp 26327 89
all 26328
imp 26329 89
= 58 248
imp 26331 89
all 26332
spec 22085 193 3748
spec 474 1 3748
mp 474 26334 26335
imp 863 186
imp 21963 26337
spec 25439 17 25440
spec 26338 112 26339
+ 193 5
= 26341 17
spec 654 5 3748
+ 6 17
= 26344 1
+ 51 13
+ 168 5
= 1 26347
= 26347 1
+ 51 17
+ 26350 5
= 26351 1
+ 51 18
= 26353 470
refl 16548
law 26355
subst 26354 8 13 24127 26356
+ 26350 1
+ 51 25
= 26358 26359
spec 16550 5 16551
spec 26360 1 26361
subst 26352 16548 26346 26357 26362
= 26347 13
= 168 1
+ 5 51
spec 23304 51 23305
+ 17 51
= 1 26368
= 26368 1
s 14299
s 14301
= 26372 193
refl 26371
law 26374
subst 26373 14299 5 14537 26375
addS 5 0
law 26377
subst 26370 26371 6 26376 26378
refl 26366
law 26380
subst 26369 26366 6 26379 26381
subst 26365 26366 16546 26367 26382
refl 7
law 26384
subst 26364 6 16546 26383 26385
subst 26349 16547 26346 26363 26386
subst 26348 7 26346 26387 26385
+ 470 5
spec 16550 1 16551
spec 16549 5 26390
= 26344 42
= 6 1
spec 15 1 3748
spec 14 51 26394
= 1 26366
= 26366 1
s 11933
= 26371 193
add0 1
law 26400
refl 26398
law 26402
subst 26399 11933 1 26401 26403
addS 1 0
law 26405
subst 26397 26398 193 26404 26406
refl 11951
law 26408
subst 26396 11951 193 26407 26409
subst 26393 11951 470 26395 26410
refl 26341
law 26412
subst 26392 193 470 26411 26413
subst 26345 26389 26346 26391 26414
subst 26345 26346 7 26388 26415
subst 26345 7 17 3748 26416
mp 26342 26343 26417
intro 26418
mp 656 26340 26419
mp 1780 26420 3748
mp 14062 26336 26421
* 22230 5
s 25696
= 26423 26424
imp 26425 89
all 26426
imp 26427 89
imp 26428 89
all 26429
imp 26430 89
* 11258 1
* 11257 11257
* 11257 26433
s 26434
= 26432 26435
imp 26436 89
all 26437
= 470 11257
imp 26439 89
all 26440
imp 26441 89
spec 584 613 3748
spec 15540 248 15541
mp 15530 26444 15543
mp 22132 26445 3748
mp 26442 26443 26446
* 310 312
s 26448
* 26449 5
s 25681
= 26450 26451
imp 26452 89
all 26453
imp 26454 89
imp 26455 89
all 26456
imp 26457 89
* 349 17
* 349 22229
* 26459 26460
+ 26461 5
* 22230 26462
= 26463 26424
imp 26464 89
all 26465
imp 26466 89
* 387 11257
* 19546 26468
+ 26469 1
spec 26456 26470 3748
* 11258 26470
* 21339 26469
s 26473
= 26472 26474
spec 26465 26469 3748
= 26463 1
* 11258 26469
+ 26478 26432
* 22230 26461
+ 26480 26423
= 26481 1
+ 26478 26435
* 22229 22229
* 22229 26484
s 26485
+ 26480 26486
= 26487 1
* 745 26469
s 26489
+ 26478 26490
* 21277 26461
s 26492
+ 26480 26493
= 26494 1
+ 11258 745
* 26496 26469
s 26497
+ 22230 21277
* 26499 26461
s 26500
* 1 26461
s 26502
= 26501 26503
= 1 21368
= 21368 1
+ 387 168
* 26507 389
s 26508
+ 349 387
* 26510 351
s 26511
= 26512 1
+ 11257 745
s 26514
= 1 26499
+ 22230 1
+ 22229 1
s 26518
= 26517 26519
spec 11 11257 3748
spec 26520 745 26521
refl 26496
law 26523
subst 26516 26496 26515 26522 26524
= 26512 193
* 26510 1
+ 799 541
= 26527 26528
+ 310 5
* 26530 1
+ 15671 59
= 26531 26532
all 26533
spec 80 387 3748
spec 26534 168 26535
spec 26529 389 26536
refl 26509
law 26538
subst 26526 26508 26514 26537 26539
subst 26513 26515 26496 26525 26540
s 15362
= 21368 26542
s 1465
= 1 26510
addS 387 17
law 26546
refl 26507
law 26548
subst 26545 26507 26544 26547 26549
= 310 193
+ 349 112
= 1 26552
refl 1465
law 26554
subst 26553 1465 127 3748 26555
refl 349
law 26557
subst 26551 127 1465 26556 26558
subst 24095 26544 26507 26550 26559
refl 21339
law 26561
subst 26543 349 26507 26560 26562
subst 26506 26509 26496 26541 26563
subst 26505 21339 26496 26564 26562
refl 26498
law 26566
subst 26504 26496 21339 26565 26567
+ 26478 26489
s 26569
+ 26480 26492
s 26571
= 26572 193
= 1 26500
* 26499 1
* 22230 1
* 21277 1
+ 26576 26577
= 26575 26578
+ 26449 5
* 26580 1
* 26449 1
+ 26582 59
= 26581 26583
all 26584
spec 80 11258 3748
spec 26585 745 26586
spec 26579 26469 26587
refl 26497
law 26589
subst 26574 26497 26569 26588 26590
refl 26570
law 26592
subst 26573 26569 26497 26591 26593
addS 26478 26489
law 26595
subst 26495 26570 26498 26594 26596
subst 26495 26498 26474 26568 26597
+ 26480 193
= 26487 26599
= 1 26492
= 26492 1
* 168 19546
* 389 26468
* 26603 26604
* 351 26460
* 1 26606
= 26607 26485
* 387 26459
= 1 26609
= 26609 1
* 387 287
* 349 21020
= 26613 799
refl 26612
law 26615
subst 26614 287 389 3748 26616
+ 26132 9515
+ 14672 26618
+ 5 26619
= 1 26613
= 26613 1
+ 5 14672
* 24659 26623
* 24074 24523
= 26625 1
+ 26623 26618
+ 24523 1
+ 17 25842
= 26628 26629
spec 23848 14672 23849
spec 26630 26618 26631
* 51 26623
* 112 26623
+ 26633 26634
* 51 24523
* 127 24523
+ 26636 26637
= 26638 1
+ 26623 26634
+ 24523 26637
= 26641 26628
= 26637 1
+ 9515 26132
+ 1 9517
= 25814 26645
spec 15 9515 3748
spec 26646 26132 26647
* 112 14672
+ 148 26649
* 127 9590
+ 146 26651
= 26652 1
+ 9515 26649
+ 9517 26651
= 26655 25814
= 26651 1
* 5 586
* 17 5230
= 26659 70
refl 26658
law 26661
subst 26660 586 9590 9605 26662
* 9515 17
spec 9521 17 9527
* 148 17
* 146 112
= 26667 9629
refl 26666
law 26669
subst 26668 148 9515 9536 26670
= 1 26667
spec 9543 17 9550
subst 26672 26666 26649 26673 26670
subst 26657 26666 26664 26671 26674
subst 26657 26664 26658 26665 26675
subst 26657 26658 26132 26663 26676
refl 26654
law 26678
subst 26656 26649 26132 26677 26679
+ 1 26651
= 26652 26681
refl 26650
law 26683
subst 26682 148 9515 9536 26684
subst 26653 26654 26644 26680 26685
* 127 25
+ 146 9519
= 26687 26688
* 248 8
+ 9544 9560
= 26690 26691
all 26692
spec 74 112 3748
spec 26693 5 26694
spec 26689 14672 26695
subst 26643 26650 26644 26686 26696
subst 26643 26644 26618 26648 26697
refl 26640
law 26699
subst 26642 26634 26618 26698 26700
+ 1 26637
= 26638 26702
= 26636 1
* 51 14672
+ 252 26705
+ 11155 25251
= 26707 1
+ 5 26705
+ 17 25251
= 26710 25
spec 56 14672 3748
refl 26709
law 26713
subst 26711 26705 14672 26712 26714
+ 1 25251
= 26707 26716
refl 26706
law 26718
subst 26717 252 5 18279 26719
subst 26708 26709 26623 26715 26720
spec 25271 14672 25272
subst 26704 26706 26623 26721 26722
refl 26635
law 26724
subst 26703 26633 26623 26723 26725
subst 26639 26640 26627 26701 26726
spec 25366 26623 25367
subst 26626 26635 26627 26727 26728
subst 26626 26627 26620 26632 26729
* 24659 287
* 24074 21020
= 26732 25364
= 21020 1
* 26350 5
* 24659 17
= 26736 1
+ 252 69
+ 11155 586
= 26739 1
+ 5 69
+ 17 586
= 26742 25
refl 26741
law 26744
subst 26743 69 14672 14721 26745
= 26739 26157
refl 26738
law 26748
subst 26747 252 5 18279 26749
subst 26740 26741 26623 26746 26750
= 25345 25348
spec 16896 17 16897
spec 26752 5 26753
subst 26737 26738 26623 26751 26754
= 21020 9574
= 387 1
spec 21778 51 21779
= 1 24838
= 24838 1
= 24842 193
add0 17
law 26762
refl 26372
law 26764
subst 26761 14301 17 26763 26765
addS 17 0
law 26767
subst 26760 26372 168 26766 26768
refl 26368
law 26770
subst 26759 26368 168 26769 26771
subst 26757 26368 26350 26758 26772
refl 287
law 26774
subst 26756 168 26350 26773 26775
subst 26734 26735 26623 26755 26776
refl 26731
law 26778
subst 26733 287 26623 26777 26779
* 1 21020
= 26613 26781
subst 26782 387 24659 24855 26616
subst 26622 26731 26624 26780 26783
subst 26622 26624 26620 26730 26784
subst 26621 26612 26620 26785 26616
+ 5 9515
* 26350 26787
+ 17 9517
* 24659 26789
= 26790 1
+ 14672 26132
+ 26787 26792
+ 9590 9492
+ 26789 26794
= 26795 1
+ 9515 26792
+ 5 26797
+ 9517 26794
+ 17 26799
= 26800 25
= 26799 1
+ 14672 26644
+ 9517 9492
+ 9590 26804
= 26805 25842
refl 26803
law 26807
subst 26806 26644 26618 26648 26808
+ 9517 25842
+ 9590 25814
= 26810 26811
+ 2117 8
+ 2117 1
+ 5 26814
= 26813 26815
all 26816
spec 34 9515 3748
spec 26817 14672 26818
spec 26812 26132 26819
subst 26802 26803 26619 26809 26820
refl 26798
law 26822
subst 26801 26797 26619 26821 26823
+ 26789 1
+ 17 25814
= 26825 26826
spec 23848 9515 23849
spec 26827 26792 26828
subst 26796 26798 26620 26824 26829
* 51 26787
* 17 26787
+ 26831 26832
* 51 26789
* 112 26789
+ 26834 26835
= 26836 1
+ 26787 26832
+ 26789 26835
= 26839 26825
= 26835 1
+ 69 26265
+ 586 9587
= 26843 1
+ 14672 26265
+ 9590 9587
= 26846 25842
= 9587 1
* 14672 112
spec 14730 112 14731
= 9602 9533
refl 26275
law 26852
subst 26851 69 14672 14721 26853
= 1 9602
spec 26174 112 26175
subst 26855 26275 26265 26856 26853
subst 26848 26275 26849 26854 26857
subst 26848 26849 26132 26850 26858
refl 26845
law 26860
subst 26847 26265 26132 26859 26861
+ 1 9587
= 26843 26863
refl 26842
law 26865
subst 26864 69 14672 14721 26866
subst 26844 26845 26792 26862 26867
* 112 25
+ 586 492
= 26869 26870
spec 24717 5 24718
spec 26871 9515 26872
subst 26841 26842 26792 26868 26873
refl 26838
law 26875
subst 26840 26832 26792 26874 26876
+ 1 26835
= 26836 26878
= 26834 1
+ 252 25937
* 51 9517
+ 11155 26882
= 26883 1
+ 5 25937
+ 17 26882
= 26886 25
spec 56 9515 3748
refl 26885
law 26889
subst 26887 25937 9515 26888 26890
+ 1 26882
= 26883 26892
refl 26881
law 26894
subst 26893 252 5 18279 26895
subst 26884 26885 26787 26891 26896
spec 25271 9515 25272
subst 26880 26881 26787 26897 26898
refl 26833
law 26900
subst 26879 26831 26787 26899 26901
subst 26837 26838 26793 26877 26902
spec 26752 26787 26753
subst 26791 26833 26793 26903 26904
subst 26791 26793 26620 26830 26905
* 26350 19546
* 24659 26459
= 26908 25345
= 26459 1
* 24659 5
* 24074 17
= 26912 1
+ 252 148
+ 11155 146
= 26915 1
+ 5 148
+ 17 146
= 26918 25
refl 26917
law 26920
subst 26919 148 9515 9536 26921
+ 1 146
= 26915 26923
refl 26914
law 26925
subst 26924 252 5 18279 26926
subst 26916 26917 26787 26922 26927
spec 25366 5 25367
subst 26913 26914 26787 26928 26929
= 26459 9574
refl 19546
law 26932
subst 26931 387 24659 24855 26933
subst 26910 26911 26787 26930 26934
refl 26907
law 26936
subst 26909 19546 26787 26935 26937
* 1 26459
= 26609 26939
refl 26603
law 26941
subst 26940 168 26350 26773 26942
subst 26611 26907 26788 26938 26943
subst 26611 26788 26620 26906 26944
subst 26611 26620 26612 26786 26945
subst 26611 26612 11257 26617 26946
subst 26610 26603 11257 26947 26942
* 22229 1
= 26949 26485
= 1 26606
= 26606 1
* 389 387
* 26953 11257
* 351 349
* 26955 22229
* 1 22229
= 26956 26957
spec 15376 387 15377
refl 26954
law 26960
subst 26958 26953 11257 26959 26961
= 1 26956
* 26955 1
* 351 799
= 26964 26965
spec 15404 387 15405
spec 26966 11257 26967
subst 26963 26954 26604 26968 26961
subst 26952 26954 26433 26962 26969
refl 26604
law 26971
subst 26951 26604 26433 26970 26972
refl 26434
law 26974
subst 26950 26433 26604 26973 26975
subst 26608 11257 26603 26948 26976
* 26459 1
* 21277 26978
* 26609 14655
= 26979 26980
* 21323 59
* 796 18493
= 26982 26983
all 26984
* 16810 59
* 1386 70
= 26986 26987
all 26988
all 26989
spec 592 168 3748
spec 26990 389 26991
spec 26985 19546 26992
spec 26981 26468 26993
subst 26602 26605 26434 26977 26994
refl 26489
law 26996
subst 26601 26489 26434 26995 26997
refl 26483
law 26999
subst 26600 26434 26489 26998 27000
subst 26488 26491 26474 26598 27001
+ 26480 1
= 26481 27003
refl 26479
law 27005
subst 27004 26432 26435 3748 27006
subst 26482 26483 26474 27002 27007
+ 26461 1
* 22230 27009
+ 26480 26576
= 27010 27011
* 26449 8
+ 26450 26582
= 27013 27014
all 27015
spec 74 11258 3748
spec 27016 26469 27017
spec 27012 1 27018
subst 26477 26479 26474 27008 27019
mp 26475 26476 27020
intro 27021
mp 26467 26471 27022
intro 27023
mp 26458 3748 27024
intro 27025
gen 27026
mp 26438 26447 27027
intro 27028
dne 27029
mp 26431 3748 27030
intro 27031
gen 27032
mp 26333 26422 27033
intro 27034
dne 27035
mp 26330 3748 27036
intro 27037
gen 27038
mp 611 3748 27039
intro 27040
dne 27041
intro 27042
intro 27043
intro 27044
intro 27045
gen 27046
gen 27047
gen 27048
gen 27049
mp 634 26320 27050
intro 27051
* 5230 69
= 27053 1
* 112 83
* 112 69
* 127 27056
= 27057 1
* 112 18179
* 146 148
= 1 27060
spec 9543 70 9550
refl 588
law 27063
subst 27061 588 27059 27062 27064
= 27057 9519
= 27056 1
* 17 148
= 1 27068
= 27068 1
= 27068 70
refl 18179
law 27072
subst 27071 70 9574 25891 27073
subst 27070 26263 26128 26284 27074
subst 27069 18179 26128 27075 27073
* 17 64
= 26649 1
* 1 69
= 26658 59
refl 27079
law 27081
subst 27080 69 14672 14721 27082
* 9574 5
spec 25885 5 25886
* 70 5
= 26666 9574
refl 27086
law 27088
subst 27087 70 9574 25891 27089
= 1 26666
spec 9524 5 25896
subst 27091 27086 27077 27092 27089
subst 27078 27086 27084 27090 27093
subst 27078 27084 27079 27085 27094
subst 27078 27079 26128 27083 27095
= 27056 492
refl 83
law 27098
subst 27097 59 64 18224 27099
subst 27067 27077 26128 27096 27100
subst 27067 26128 18179 27076 27101
refl 27055
law 27103
subst 27066 83 18179 27102 27104
subst 27058 27059 588 27065 27105
spec 9612 59 9613
subst 27054 27055 588 27106 27107
gen 27108
gen 27109
gen 27110
gen 27111
mp 593 27052 27112
intro 27113
spec 575 1 3748
mp 483 27115 3748
* 17 25780
s 27117
= 1413 27118
imp 27119 89
all 27120
imp 27121 89
s 59
* 6 27123
= 27124 579
spec 27120 27123 3748
s 64
* 193 27127
* 1 1
* 1 27129
s 27130
= 27128 27131
subst 11492 5 193 3748 11494
* 6 5
s 27134
* 11476 27135
= 27136 1
+ 27129 27130
+ 27129 27138
+ 27129 27139
+ 1 27140
+ 1 27141
+ 1 27142
+ 51 27143
+ 51 27144
* 193 193
* 193 27146
s 27147
* 6 6
* 6 27149
s 27150
= 1 27151
= 27151 1
+ 27144 51
+ 577 578
+ 577 27155
+ 577 27156
+ 5 27157
+ 5 27158
+ 5 27159
+ 51 27160
+ 27161 51
= 27162 1
+ 27143 51
+ 51 27164
+ 27160 51
+ 51 27166
= 27167 470
= 27166 1
+ 51 27142
+ 1 27170
spec 25301 27142 25303
+ 27142 51
+ 1 27173
+ 27159 51
+ 5 27175
= 27176 8
= 27175 1
+ 51 27141
+ 1 27179
spec 25301 27141 25303
+ 27141 51
+ 1 27182
+ 27158 51
+ 5 27184
= 27185 8
= 27184 1
+ 51 27140
+ 1 27188
spec 25301 27140 25303
+ 27140 51
+ 1 27191
+ 27157 51
+ 5 27193
= 27194 8
= 27193 1
+ 51 27139
+ 27129 27197
+ 577 470
+ 577 1
+ 51 27200
= 27199 27201
+ 25780 8
+ 25780 1
+ 5 27204
= 27203 27205
all 27206
spec 34 27129 3748
spec 27207 51 27208
spec 27202 27139 27209
+ 27139 51
+ 27129 27211
+ 27156 51
+ 577 27213
= 27214 27200
= 27213 1
+ 51 27138
+ 27129 27217
spec 27202 27138 27209
+ 27138 51
+ 27129 27220
+ 27155 51
+ 577 27222
= 27223 27200
= 27222 1
+ 51 27130
+ 27129 27226
spec 27202 27130 27209
+ 27130 51
+ 27129 27229
+ 578 51
+ 577 27231
= 27232 27200
+ 578 1
+ 1 578
= 27234 27235
spec 15 27130 3748
spec 27236 51 27237
refl 27230
law 27239
subst 27233 27229 27226 27238 27240
+ 27155 1
+ 577 27234
= 27242 27243
+ 25780 5
+ 27245 1
= 27246 27203
all 27247
spec 23 27129 3748
spec 27248 27130 27249
spec 27244 51 27250
subst 27225 27230 27227 27241 27251
subst 27225 27227 27217 27228 27252
refl 27221
law 27254
subst 27224 27220 27217 27253 27255
+ 27156 1
+ 577 27242
= 27257 27258
spec 27248 27138 27249
spec 27259 51 27260
subst 27216 27221 27218 27256 27261
subst 27216 27218 27197 27219 27262
refl 27212
law 27264
subst 27215 27211 27197 27263 27265
+ 27157 1
+ 577 27257
= 27267 27268
spec 27248 27139 27249
spec 27269 51 27270
subst 27196 27212 27198 27266 27271
subst 27196 27198 27188 27210 27272
refl 27192
law 27274
subst 27195 27191 27188 27273 27275
+ 27158 1
+ 5 27267
= 27277 27278
spec 22 27140 23889
spec 27279 51 27280
subst 27187 27192 27189 27276 27281
subst 27187 27189 27179 27190 27282
refl 27183
law 27284
subst 27186 27182 27179 27283 27285
+ 27159 1
+ 5 27277
= 27287 27288
spec 22 27141 23889
spec 27289 51 27290
subst 27178 27183 27180 27286 27291
subst 27178 27180 27170 27181 27292
refl 27174
law 27294
subst 27177 27173 27170 27293 27295
+ 27160 1
+ 5 27287
= 27297 27298
spec 22 27142 23889
spec 27299 51 27300
subst 27169 27174 27171 27296 27301
subst 27169 27171 27144 27172 27302
refl 27165
law 27304
subst 27168 27164 27144 27303 27305
+ 27161 1
+ 51 27297
= 27307 27308
spec 16550 27143 16551
spec 27309 51 27310
subst 27163 27165 27145 27306 27311
s 27144
= 1 27162
+ 27144 0
s 27315
+ 27161 0
s 27317
= 27318 193
add0 27144
law 27320
refl 27316
law 27322
subst 27319 27315 27144 27321 27323
addS 27144 0
law 27325
subst 27163 27316 27313 27324 27326
refl 27154
law 27328
subst 27314 27154 27313 27327 27329
= 27151 193
= 27150 1
+ 1 27129
+ 1 27333
+ 51 27334
* 470 27335
+ 5 577
+ 5 27337
+ 51 27338
* 16546 27339
= 27340 1
+ 1 27139
+ 27335 27342
+ 5 27156
+ 27339 27344
= 27345 1
+ 27334 27342
+ 51 27347
+ 27338 27344
+ 51 27349
= 27350 470
= 27349 1
+ 27333 27342
+ 1 27353
+ 27337 27344
+ 5 27355
= 27356 8
= 27355 1
+ 27129 27342
+ 1 27359
+ 577 27344
+ 5 27361
= 27362 8
+ 577 8
+ 5 27200
= 27364 27365
spec 27207 1 27208
spec 27366 27139 27367
refl 27360
law 27369
subst 27363 27359 27141 27368 27370
+ 27337 1
= 27372 27365
spec 22 27129 23889
spec 27373 27342 27374
subst 27358 27360 27142 27371 27375
refl 27354
law 27377
subst 27357 27353 27142 27376 27378
+ 27338 1
+ 5 27372
= 27380 27381
spec 22 27333 23889
spec 27382 27342 27383
subst 27352 27354 27143 27379 27384
refl 27348
law 27386
subst 27351 27347 27143 27385 27387
+ 27339 1
+ 51 27380
= 27389 27390
spec 16550 27334 16551
spec 27391 27342 27392
subst 27346 27348 27144 27388 27393
* 51 27335
* 1 27335
+ 27395 27396
* 51 27339
* 5 27339
+ 27398 27399
= 27400 1
+ 27335 27396
+ 27339 27399
= 27403 27389
= 27399 1
* 1 27334
+ 52 27406
* 5 27338
+ 14542 27408
= 27409 1
+ 1 27406
+ 5 27408
= 27412 8
= 27408 1
* 1 27333
+ 27129 27415
* 5 27337
+ 577 27417
= 27418 27200
* 5 8
+ 577 59
= 27420 27421
spec 73 1 23987
spec 27422 27129 27423
refl 27416
law 27425
subst 27419 27415 27138 27424 27426
spec 27422 27333 27423
subst 27414 27416 27139 27427 27428
refl 27411
law 27430
subst 27413 27406 27139 27429 27431
+ 1 27408
= 27409 27433
refl 27407
law 27435
subst 27434 52 1 14545 27436
subst 27410 27411 27342 27432 27437
spec 24001 27334 24002
subst 27405 27407 27342 27438 27439
refl 27402
law 27441
subst 27404 27396 27342 27440 27442
+ 1 27399
= 27400 27444
= 27398 1
* 51 27334
+ 11842 27447
* 51 27338
+ 11842 27449
= 27450 1
+ 51 27447
+ 51 27449
= 27453 470
= 27449 1
* 51 27333
+ 55 27456
* 51 27337
+ 252 27458
= 27459 1
+ 1 27456
+ 5 27458
= 27462 8
= 27458 1
* 51 27129
+ 55 27465
* 51 577
+ 252 27467
= 27468 1
+ 1 27465
+ 5 27467
= 27471 8
spec 56 27129 3748
refl 27470
law 27474
subst 27472 27465 27129 27473 27475
+ 1 27467
= 27468 27477
refl 27466
law 27479
subst 27478 55 1 18658 27480
subst 27469 27470 27333 27476 27481
spec 18114 1 18115
spec 18113 27129 27483
subst 27464 27466 27333 27482 27484
refl 27461
law 27486
subst 27463 27456 27333 27485 27487
+ 1 27458
= 27459 27489
refl 27457
law 27491
subst 27490 55 1 18658 27492
subst 27460 27461 27334 27488 27493
spec 18113 27333 27483
subst 27455 27457 27334 27494 27495
refl 27452
law 27497
subst 27454 27447 27334 27496 27498
+ 1 27449
= 27450 27500
refl 27448
law 27502
subst 27501 11842 51 11924 27503
subst 27451 27452 27335 27499 27504
spec 25955 27334 25956
subst 27446 27448 27335 27505 27506
refl 27397
law 27508
subst 27445 27395 27335 27507 27509
subst 27401 27402 27343 27443 27510
spec 16896 1 16897
spec 16895 27335 27512
subst 27341 27397 27343 27511 27513
subst 27341 27343 27144 27394 27514
* 470 27146
* 16546 27149
= 27517 16893
= 27149 1
* 470 470
* 16546 16546
= 27521 1
+ 470 27333
spec 16549 27333 26390
* 1 470
+ 25953 27525
* 51 16546
* 5 16546
+ 27527 27528
= 27529 1
+ 470 27525
+ 16546 27528
= 27532 16547
= 27528 1
+ 52 27129
+ 14542 577
+ 1 577
= 27536 27537
refl 27535
law 27539
subst 27538 52 1 14545 27540
spec 24001 1 24002
subst 27534 27535 27333 27541 27542
refl 27531
law 27544
subst 27533 27525 27333 27543 27545
+ 1 27528
= 27529 27547
= 27527 1
+ 11842 252
= 27550 1
+ 51 55
+ 51 252
= 27553 470
refl 27552
law 27555
subst 27554 55 1 18658 27556
+ 1 252
= 27550 27558
refl 25954
law 27560
subst 27559 11842 51 11924 27561
subst 27551 27552 470 27557 27562
spec 25955 1 25956
subst 27549 25954 470 27563 27564
refl 27526
law 27566
subst 27548 25953 470 27565 27567
subst 27530 27531 27523 27546 27568
spec 16895 470 27512
subst 27522 27526 27523 27569 27570
subst 27522 27523 27335 27524 27571
* 470 193
* 16546 6
= 27574 16893
refl 27573
law 27576
subst 27575 193 470 26411 27577
* 1 6
= 27149 27579
refl 27146
law 27581
subst 27580 193 470 26411 27582
subst 27519 27573 27520 27578 27583
subst 27519 27520 27335 27572 27584
refl 27516
law 27586
subst 27518 27146 27335 27585 27587
* 1 27149
= 27150 27589
refl 27147
law 27591
subst 27590 193 470 26411 27592
subst 27332 27516 27336 27588 27593
subst 27332 27336 27144 27515 27594
refl 27148
law 27596
subst 27331 27147 27144 27595 27597
subst 27153 27313 27154 27330 27598
subst 27153 27154 27145 27312 27599
subst 27152 27148 27145 27600 27597
+ 51 470
+ 51 27333
* 27602 27603
+ 51 16546
+ 51 27337
* 27605 27606
= 27607 1
+ 1 27342
+ 51 27609
+ 27603 27610
+ 5 27344
+ 51 27612
+ 27606 27613
= 27614 1
+ 27333 27610
+ 51 27616
+ 27337 27613
+ 51 27618
= 27619 470
= 27618 1
+ 27129 27610
+ 1 27622
+ 577 27613
+ 5 27624
= 27625 8
= 27624 1
+ 27129 27609
+ 51 27628
+ 577 27612
+ 51 27630
= 27631 470
= 27630 1
spec 27366 27342 27367
subst 27633 27360 27142 27371 27634
refl 27629
law 27636
subst 27632 27628 27142 27635 27637
spec 27202 27609 27209
subst 27627 27629 27170 27638 27639
refl 27623
law 27641
subst 27626 27622 27170 27640 27642
spec 27373 27610 27374
subst 27621 27623 27171 27643 27644
subst 27621 27171 27144 27172 27645
refl 27617
law 27647
subst 27620 27616 27144 27646 27648
+ 27606 1
+ 51 27372
= 27650 27651
spec 16550 27333 16551
spec 27652 27610 27653
subst 27615 27617 27145 27649 27654
* 51 27603
* 470 27603
+ 27656 27657
* 51 27606
* 16546 27606
+ 27659 27660
= 27661 1
+ 27603 27657
+ 27606 27660
= 27664 27650
= 27660 1
+ 1 27138
+ 27603 27667
+ 5 27155
+ 27606 27669
= 27670 1
+ 27333 27667
+ 51 27672
+ 27337 27669
+ 51 27674
= 27675 470
= 27674 1
+ 27129 27667
+ 1 27678
+ 577 27669
+ 5 27680
= 27681 8
spec 27366 27138 27367
refl 27679
law 27684
subst 27682 27678 27342 27683 27685
spec 27373 27667 27374
subst 27677 27679 27609 27686 27687
refl 27673
law 27689
subst 27676 27672 27609 27688 27690
spec 27652 27667 27653
subst 27671 27673 27610 27691 27692
* 1 27603
+ 27656 27694
* 5 27606
+ 27659 27696
= 27697 1
+ 27603 27694
+ 27606 27696
= 27700 27650
= 27696 1
+ 52 27415
+ 14542 27417
= 27704 1
+ 1 27415
+ 5 27417
= 27707 8
refl 27706
law 27709
subst 27708 27415 27138 27424 27710
+ 1 27417
= 27704 27712
refl 27703
law 27714
subst 27713 52 1 14545 27715
subst 27705 27706 27667 27711 27716
spec 24001 27333 24002
subst 27702 27703 27667 27717 27718
refl 27699
law 27720
subst 27701 27694 27667 27719 27721
+ 1 27696
= 27697 27723
= 27659 1
+ 11842 27456
+ 11842 27458
= 27727 1
+ 51 27456
+ 51 27458
= 27730 470
refl 27729
law 27732
subst 27731 27456 27333 27485 27733
= 27727 27489
refl 27726
law 27736
subst 27735 11842 51 11924 27737
subst 27728 27729 27603 27734 27738
spec 25955 27333 25956
subst 27725 27726 27603 27739 27740
refl 27695
law 27742
subst 27724 27656 27603 27741 27743
subst 27698 27699 27668 27722 27744
spec 16895 27603 27512
subst 27666 27695 27668 27745 27746
subst 27666 27668 27610 27693 27747
refl 27663
law 27749
subst 27665 27657 27610 27748 27750
+ 1 27660
= 27661 27752
refl 27658
law 27754
subst 27753 27656 27603 27741 27755
subst 27662 27663 27611 27751 27756
* 27605 1
+ 55 16893
= 27758 27759
spec 16896 470 16897
spec 27760 27603 27761
subst 27608 27658 27611 27757 27762
subst 27608 27611 27145 27655 27763
* 193 1
s 27765
* 27602 27766
* 27605 27135
= 27768 27758
= 27135 1
+ 27333 51
+ 27337 51
= 27772 1
+ 51 27129
+ 1 27774
spec 25301 27129 25303
+ 27129 51
+ 1 27777
+ 577 51
+ 5 27779
= 27780 8
= 27200 27537
spec 15 27129 3748
spec 27782 51 27783
refl 27778
law 27785
subst 27781 27777 27774 27784 27786
spec 27373 51 27374
subst 27773 27778 27775 27787 27788
subst 27773 27775 27603 27776 27789
s 27333
= 1 27772
+ 27333 0
s 27793
+ 27337 0
s 27795
= 27796 193
add0 27333
law 27798
refl 27794
law 27800
subst 27797 27793 27333 27799 27801
addS 27333 0
law 27803
subst 27773 27794 27791 27802 27804
refl 27771
law 27806
subst 27792 27771 27791 27805 27807
= 27135 193
= 27134 1
* 470 1
* 16546 5
= 27812 1
+ 55 27129
+ 252 577
= 27815 27537
refl 27814
law 27817
subst 27816 55 1 18658 27818
spec 16895 1 27512
subst 27813 27814 27333 27819 27820
= 27134 64
refl 27765
law 27823
subst 27822 193 470 26411 27824
subst 27810 27811 27333 27821 27825
refl 27766
law 27827
subst 27809 27765 27333 27826 27828
subst 27770 27791 27771 27808 27829
subst 27770 27771 27603 27790 27830
refl 27767
law 27832
subst 27769 27766 27603 27831 27833
* 1 27135
= 27136 27835
s 193
= 11476 1
+ 470 51
+ 16546 51
= 27840 1
+ 51 11951
+ 51 26366
= 27843 470
refl 27842
law 27845
subst 27844 11951 470 26395 27846
spec 16549 51 26390
subst 27841 27842 27602 27847 27848
s 470
= 1 27840
+ 470 0
s 27852
+ 16546 0
s 27854
= 27855 193
add0 470
law 27857
refl 27853
law 27859
subst 27856 27852 470 27858 27860
addS 470 0
law 27862
subst 27841 27853 27850 27861 27863
refl 27839
law 27865
subst 27851 27839 27850 27864 27866
= 11476 193
refl 27837
law 27869
subst 27868 193 470 26411 27870
subst 27838 27850 27839 27867 27871
subst 27838 27839 27602 27849 27872
* 27837 27766
refl 27874
law 27875
subst 27836 27837 27602 27873 27876
subst 27137 27767 27604 27834 27877
subst 27137 27604 27145 27764 27878
subst 27137 27145 27148 27601 27879
subst 27132 193 5 27133 27880
mp 27125 27126 27881
intro 27882
mp 27122 3748 27883
intro 27884
gen 27885
mp 196 27116 27886
intro 27887
dne 27888
intro 27889
gen 27890
mp 585 27114 27891
intro 27892
spec 14588 1 14589
mp 483 27894 3748
mp 12169 27895 12211
intro 27896
mp 192 12223 27897
intro 27898
gen 27899
mp 576 27893 27900
intro 27901
imp 563 89
all 27903
= 22598 17
imp 27905 89
all 27906
imp 27907 89
imp 27908 89
imp 844 27909
imp 27910 89
imp 27911 89
all 27912
imp 27913 89
* 193 5
spec 553 27915 3748
spec 27914 17 27916
imp 852 89
all 27918
imp 27919 89
spec 27918 1 3748
imp 22605 852
* 614 1
+ 27923 5
= 27924 389
imp 27925 89
all 27926
imp 27927 89
imp 27928 89
imp 10909 27929
imp 27930 89
imp 27931 10918
all 27932
= 556 351
imp 27934 89
all 27935
imp 27936 89
imp 27937 89
imp 277 27938
imp 27939 89
= 351 279
imp 27941 89
all 27942
imp 27943 89
imp 27944 89
imp 277 27945
imp 27946 89
imp 27940 27947
all 27948
all 27949
spec 567 112 3748
spec 27950 17 27951
spec 27933 5 27952
spec 27922 1 27953
mp 563 27954 3748
mp 286 27921 27955
intro 27956
mp 27920 3748 27957
intro 27958
gen 27959
mp 27904 27917 27960
intro 27961
dne 27962
gen 27963
gen 27964
gen 27965
mp 574 27902 27966
intro 27967
mp 562 3748 22744
intro 27969
dne 27970
mp 277 3748 27971
mp 560 3748 3748
intro 27973
intro 27974
mp 562 3748 27975
intro 27976
dne 27977
spec 697 1 3748
= 1 22757
subst 27980 556 127 3748 22765
subst 19521 556 279 22766 27981
mp 280 27979 27982
intro 27983
mp 699 3748 27984
intro 27985
gen 27986
mp 559 27978 27987
intro 27988
dne 27989
mp 283 27972 27990
intro 27991
intro 27992
gen 27993
gen 27994
gen 27995
gen 27996
mp 568 27968 27997
intro 27998
= 542 168
imp 28000 89
all 28001
imp 28002 89
imp 28003 89
imp 540 28004
imp 28005 89
imp 28006 89
all 28007
imp 28008 89
imp 552 28009
all 28010
= 7 168
imp 28012 89
all 28013
imp 28014 89
+ 1413 5
= 28016 0
imp 28017 89
all 28018
imp 28019 89
imp 28020 89
imp 28015 28021
imp 28022 89
imp 28023 89
all 28024
imp 28025 89
ind 552
+ 58 0
= 28028 0
imp 28029 89
all 28030
imp 28031 89
imp 28032 89
imp 474 28033
imp 28034 89
spec 28024 0 3748
mp 474 3748 26335
* 193 0
+ 28038 0
= 28039 0
spec 28030 0 3748
* 6 0
+ 28042 0
= 28043 1
mul0 193
law 28045
add0 28038
law 28047
subst 28044 28038 0 28046 28048
mp 28040 28041 28049
intro 28050
mp 28032 28037 28051
intro 28052
mp 28035 28036 28053
intro 28054
mp 28026 28027 28055
+ 799 5
= 28057 387
imp 28058 89
all 28059
imp 28060 89
imp 28061 89
imp 14103 28062
imp 28063 89
imp 28064 89
all 28065
imp 28066 89
mp 546 3748 3748
intro 28068
intro 28069
mp 548 3748 28070
intro 28071
dne 28072
+ 15671 5
= 28074 349
imp 28075 89
all 28076
imp 28077 89
imp 28078 89
imp 25544 28079
imp 28080 89
imp 28081 89
all 28082
imp 28083 89
= 6 387
imp 28085 89
= 11195 349
imp 28087 89
all 28088
imp 28089 89
+ 799 168
= 28091 387
imp 28092 89
all 28093
imp 28094 89
imp 28095 89
imp 28090 28096
imp 28097 89
spec 28082 6 3748
imp 26365 89
imp 28100 13113
imp 11243 28101
spec 210 6 3748
spec 28102 387 28103
mp 21980 28104 3748
mp 28086 28105 3748
mp 28090 3748 28106
+ 541 6
= 28108 168
spec 28093 1 3748
+ 796 168
= 28111 1
s 542
s 22787
= 28114 193
refl 28113
law 28116
subst 28115 542 17 3748 28117
addS 541 5
law 28119
subst 28112 28113 168 28118 28120
mp 28109 28110 28121
intro 28122
mp 28095 28107 28123
intro 28124
mp 28098 28099 28125
intro 28126
mp 28084 3748 28127
intro 28128
+ 799 0
= 28130 387
imp 28131 89
all 28132
imp 28133 89
imp 28134 89
imp 15534 28135
imp 28136 89
spec 28082 0 3748
spec 474 112 3748
mp 15534 3748 28139
* 387 193
+ 28141 0
= 28142 168
spec 28132 193 3748
+ 23190 0
= 28145 1
+ 541 387
= 23035 1
+ 64 1
+ 64 168
= 28149 28150
= 1 349
= 1 168
refl 6
law 28154
subst 28153 6 387 3748 28155
refl 387
law 28157
subst 28152 387 6 28156 28158
+ 58 6
refl 28160
law 28161
subst 28151 6 387 28159 28162
subst 28148 28108 168 28121 28163
mulS 387 1
law 28165
add0 28141
law 28167
subst 28146 28141 28147 28166 28168
subst 28146 28147 168 28164 28169
mp 28143 28144 28170
intro 28171
mp 28134 28140 28172
intro 28173
mp 28137 28138 28174
intro 28175
mp 28084 3748 28176
intro 28177
mp 28086 28129 28178
intro 28179
dne 28180
mp 28084 3748 28181
intro 28182
gen 28183
mp 545 28073 28184
intro 28185
dne 28186
intro 28187
mp 548 3748 22926
intro 28189
dne 28190
mp 540 28188 28191
mp 28067 3748 28192
intro 28193
gen 28194
mp 551 3748 28195
intro 28196
dne 28197
intro 28198
gen 28199
mp 28011 28056 28200
gen 28201
mp 554 27999 28202
intro 28203
imp 13118 522
imp 483 28205
all 28206
imp 28207 526
imp 28208 89
imp 28209 89
imp 483 28210
imp 28211 89
imp 28212 89
all 28213
imp 28214 89
imp 534 28215
all 28216
imp 12142 522
imp 483 28218
all 28219
imp 28220 200
imp 28221 89
imp 28222 89
imp 483 28223
imp 28224 89
imp 28225 89
all 28226
imp 28227 89
ind 534
= 59 168
imp 28230 89
all 28231
imp 28232 89
imp 12142 28233
imp 483 28234
all 28235
imp 102 89
imp 28236 28237
imp 28238 89
imp 28239 89
imp 474 28240
imp 28241 89
spec 28226 193 3748
= 470 0
imp 28244 89
all 28245
imp 28246 89
spec 181 0 3748
imp 108 483
imp 479 28249
all 28250
spec 125 51 3748
spec 28251 1 28252
spec 28250 0 28253
mp 483 28254 3748
mp 12142 28255 3748
mp 28247 28248 28256
intro 28257
dne 28258
intro 28259
intro 28260
gen 28261
mp 28236 3748 28262
mp 102 28263 22580
intro 28264
mp 28239 28037 28265
intro 28266
mp 28242 28243 28267
intro 28268
mp 28228 28229 28269
= 8 349
imp 28271 89
all 28272
imp 28273 89
imp 28274 522
imp 483 28275
all 28276
imp 863 89
imp 28277 28278
imp 28279 89
imp 28280 89
imp 483 28281
imp 28282 89
imp 28283 89
all 28284
imp 28285 89
* 5 168
= 470 28287
imp 28288 89
all 28289
imp 28290 89
* 17 387
= 59 28292
imp 28293 89
all 28294
imp 28295 89
imp 13118 28296
imp 483 28297
all 28298
= 113 28287
imp 28300 89
all 28301
imp 28302 89
imp 28303 89
imp 28299 28304
imp 28305 89
imp 28306 89
imp 28291 28307
imp 28308 89
spec 28284 27579 3748
= 470 168
imp 28311 89
all 28312
imp 28313 89
spec 490 1 3748
spec 489 6 28315
mp 483 28316 3748
spec 474 5 3748
mp 28314 28317 28318
mp 28291 3748 28319
imp 28153 89
= 70 112
imp 28322 89
all 28323
imp 28324 89
= 70 148
imp 28326 89
all 28327
imp 28328 89
imp 28325 28329
spec 503 1 3748
spec 502 5 28331
spec 28330 168 28332
imp 601 649
imp 483 28334
spec 28335 1 3748
mp 483 28336 3748
spec 505 17 25662
spec 209 168 23278
mp 13118 28339 3748
mp 28321 28340 3748
mp 540 28338 28341
mp 518 28337 28342
mp 522 28333 28343
mp 28296 3748 28344
intro 28345
= 64 28287
spec 28294 5 3748
= 9574 28292
subst 5247 1 168 3748 6364
* 1 387
= 541 28351
spec 66 168 3748
spec 28352 5 28353
subst 28349 168 1 28350 28354
mp 28347 28348 28355
intro 28356
mp 28296 3748 28357
intro 28358
mp 28321 28346 28359
intro 28360
dne 28361
intro 28362
intro 28363
gen 28364
mp 28299 3748 28365
= 8 28287
imp 28367 89
all 28368
imp 28369 89
spec 21770 1 21771
spec 23433 27579 28371
mp 121 28372 3748
spec 513 1 3748
spec 512 6 28374
mp 28314 28375 28318
mp 28370 28373 28376
mp 28303 28366 28377
intro 28378
mp 28306 28320 28379
intro 28380
mp 28309 28310 28381
intro 28382
intro 28383
mp 121 3748 3748
intro 28385
intro 28386
mp 527 3748 28387
intro 28388
dne 28389
mp 121 28384 28390
intro 28391
mp 525 3748 3748
intro 28393
intro 28394
mp 527 3748 28395
intro 28396
dne 28397
mp 525 28392 28398
intro 28399
mp 528 3748 3748
intro 28401
intro 28402
mp 530 3748 28403
intro 28404
dne 28405
mp 528 28400 28406
intro 28407
mp 530 3748 21941
intro 28409
dne 28410
mp 483 28408 28411
intro 28412
mp 531 28413 3748
mp 28286 3748 28414
intro 28415
gen 28416
mp 533 3748 28417
intro 28418
dne 28419
intro 28420
gen 28421
mp 28217 28270 28422
gen 28423
mp 536 28204 28424
intro 28425
+ 23941 1
= 28427 69
imp 28428 89
all 28429
imp 28430 89
= 25 23941
imp 28432 89
all 28433
imp 28434 89
= 113 24704
imp 28436 89
all 28437
imp 28438 89
+ 24704 1
= 28440 5
imp 28441 89
all 28442
imp 28443 89
imp 28444 121
imp 28439 28445
spec 23434 14542 23435
spec 28446 59 28447
= 5 14542
spec 23285 14542 23286
= 1 23941
refl 14542
law 28452
subst 28451 14542 5 23959 28453
mp 28449 28450 28454
mp 28435 28448 28455
= 28440 148
imp 28457 89
all 28458
imp 28459 89
imp 483 28460
imp 13839 28461
= 147 9555
imp 28463 89
all 28464
imp 28465 89
imp 108 28466
imp 13895 28467
all 28468
= 2175 112
imp 28470 89
all 28471
imp 28472 89
+ 9557 1
= 28474 148
imp 28475 89
all 28476
imp 28477 89
imp 108 28478
imp 28473 28479
all 28480
all 28481
spec 157 5 3748
spec 28482 5 28483
spec 28469 51 28484
spec 28462 1 28485
mp 14271 28486 21974
mp 483 28487 3748
mp 28431 28456 28488
intro 28489
gen 28490
gen 28491
mp 514 28426 28492
intro 28493
+ 26368 1
= 28495 26366
imp 28496 89
all 28497
imp 28498 89
= 16967 18
imp 28500 89
all 28501
imp 28502 89
imp 28503 23431
all 28504
spec 166 5 3748
spec 28505 1 28506
spec 164 51 28507
= 169 26366
imp 28509 89
all 28510
imp 28511 89
= 28495 168
imp 28513 89
all 28514
imp 28515 89
+ 24838 1
= 28517 387
imp 28518 89
all 28519
imp 28520 89
= 28517 5
imp 28522 89
all 28523
imp 28524 89
imp 11243 28525
imp 28521 28526
+ 24096 1
= 28528 17
imp 28529 89
all 28530
imp 28531 89
= 28528 5
imp 28533 89
all 28534
imp 28535 89
imp 108 28536
imp 28532 28537
all 28538
spec 125 26366 3748
spec 28539 6 28540
spec 28527 11951 28541
= 26366 6
imp 26370 28525
spec 110 26366 3748
spec 28544 6 28545
subst 28153 6 16546 26383 28155
subst 26370 16546 6 28547 26367
mp 28543 28546 28548
mp 28516 28542 28549
= 7 26366
imp 28551 89
all 28552
imp 28553 89
= 388 168
imp 28555 89
all 28556
imp 28557 89
imp 186 11243
imp 28558 28559
spec 11996 193 11997
spec 28560 11951 28561
mp 173 28562 3748
= 193 11951
imp 26393 186
spec 110 193 3748
spec 28565 11951 28566
subst 26396 11951 470 26395 26409
subst 26393 470 11951 28568 26411
mp 28564 28567 28569
mp 28554 28563 28570
mp 28512 28550 28571
mp 28499 28508 28572
intro 28573
gen 28574
gen 28575
mp 507 28494 28576
intro 28577
= 9519 586
imp 28579 89
all 28580
imp 28581 89
* 112 64
= 28583 69
spec 28580 64 3748
* 127 14672
= 28586 1
* 492 5
* 9555 17
= 28589 9574
refl 28588
law 28591
subst 28590 492 17 3748 28592
= 1 28589
spec 9548 1 9549
spec 9597 5 28595
subst 28594 28588 28583 28596 28592
subst 28587 28588 69 28593 28597
mp 28584 28585 28598
intro 28599
mp 28582 3748 28600
intro 28601
gen 28602
mp 495 3748 28603
intro 28604
dne 28605
intro 28606
gen 28607
gen 28608
gen 28609
mp 504 28578 28610
intro 28611
+ 11842 1
= 28613 69
imp 28614 89
all 28615
imp 28616 89
= 470 11842
imp 28618 89
all 28619
imp 28620 89
= 28613 5
imp 28622 89
all 28623
imp 28624 89
imp 28625 483
imp 28621 28626
spec 28251 11842 28252
spec 28627 59 28628
= 51 11842
= 51 1
imp 28631 483
spec 110 51 3748
spec 28632 11842 28633
= 1 11842
refl 11842
law 28636
subst 28635 11842 51 11924 28637
mp 28630 28634 28638
mp 28621 28629 28639
= 28613 148
imp 28641 89
all 28642
imp 28643 89
imp 483 28644
imp 726 28645
= 23491 9555
imp 28647 89
all 28648
imp 28649 89
imp 108 28650
imp 597 28651
all 28652
spec 23506 5 23507
spec 28653 51 28654
spec 28646 1 28655
mp 479 28656 3748
mp 483 28657 3748
mp 28617 28640 28658
intro 28659
intro 28660
gen 28661
gen 28662
mp 491 28612 28663
intro 28664
imp 97 474
spec 175 0 3748
spec 28666 1 28667
mp 97 28668 12175
gen 28669
mp 475 28665 28670
intro 28671
= 51 298
imp 28673 89
all 28674
imp 28675 89
imp 28676 89
imp 296 28677
imp 28678 89
imp 11813 28679
imp 454 28680
all 28681
all 28682
imp 28683 11832
imp 28684 89
imp 28685 89
imp 11806 28686
imp 28687 89
imp 28688 89
all 28689
imp 28690 89
spec 467 51 3748
= 289 11875
imp 28693 89
all 28694
imp 28695 89
+ 11880 287
= 51 28697
imp 28698 89
all 28699
imp 28700 89
imp 28701 89
imp 28696 28702
imp 28703 89
imp 11871 28704
imp 454 28705
all 28706
all 28707
imp 28708 11893
imp 28709 89
imp 28710 89
imp 11856 28711
imp 28712 89
spec 28689 51 3748
mp 28708 3748 12009
mp 11856 28715 11969
intro 28716
mp 28710 11970 28717
intro 28718
mp 28713 28714 28719
intro 28720
mp 28691 28692 28721
intro 28722
mp 469 28672 28723
intro 28724
intro 12178
mp 246 3748 28726
spec 11996 1 11997
spec 25438 5 28728
mp 186 28729 3748
mp 204 28730 3748
mp 11974 11975 28731
intro 28732
dne 28733
intro 28734
mp 444 28727 28735
intro 28736
intro 28737
gen 28738
gen 28739
mp 450 28725 28740
intro 28741
imp 1780 231
imp 132 191
imp 28744 89
imp 28743 28745
imp 28746 89
imp 28747 89
all 28748
imp 28749 89
spec 28748 1 3748
mp 235 3748 10597
mp 117 3748 3748
intro 28753
dne 28754
intro 28755
mp 236 28752 28756
intro 28757
mp 239 28751 28758
intro 28759
mp 28750 3748 28760
intro 28761
gen 28762
mp 203 23283 28763
intro 28764
dne 28765
mp 242 3748 28766
intro 28767
= 11933 5
imp 204 28769
imp 108 245
imp 28771 89
imp 28770 28772
imp 28773 89
spec 240 0 3748
= 14299 1
spec 214 1 3748
spec 213 5 28777
mp 204 28778 3748
mp 108 28779 3748
subst 28776 1 5 28780 26401
intro 28781
mp 28770 3748 28782
mp 28771 28783 28726
intro 28784
mp 28774 28775 28785
intro 28786
mp 242 3748 28787
intro 28788
mp 200 28768 28789
intro 28790
dne 28791
gen 28792
gen 28793
mp 244 28742 28794
intro 28795
imp 117 89
= 221 220
* 112 193
= 220 28799
imp 28800 13159
imp 1780 28801
= 28799 221
= 112 5
imp 28803 28804
imp 23431 28805
all 28806
spec 226 5 3748
spec 28807 17 28808
spec 28802 1 28809
imp 28278 601
spec 206 17 3748
spec 28811 5 28812
mp 28797 28813 3748
mp 234 28810 28814
* 112 6
= 1 28816
refl 220
law 28818
subst 28817 220 221 3748 28819
mp 28798 28815 28820
subst 11492 5 17 28821 11494
mp 37 3748 28822
intro 28823
= 28799 220
imp 28825 13157
imp 132 28826
* 127 193
= 28828 221
= 127 5
imp 28829 28830
imp 21767 28831
all 28832
spec 226 17 3748
spec 28833 5 28834
spec 28827 1 28835
mp 117 28836 3748
mp 222 28837 3748
mp 37 3748 28838
intro 28839
mp 28797 28824 28840
intro 28841
dne 28842
intro 28843
gen 28844
gen 28845
gen 28846
mp 230 28796 28847
intro 28848
= 27579 0
= 127 128
= 1 14378
refl 14309
law 28853
subst 28852 14309 112 24845 28854
subst 28851 0 1 12211 28855
subst 14664 113 17 3748 28856
intro 28857
= 28149 0
= 18212 0
imp 28860 191
spec 218 64 3748
spec 28861 1 28862
+ 14672 5
= 28864 1
= 1 28287
mulS 1 5
law 28867
refl 27579
law 28869
subst 28866 27579 28149 28868 28870
subst 28865 27579 0 3748 28871
mp 28859 28863 28872
mp 191 28858 28873
intro 28874
+ 28816 27579
+ 28816 0
= 28876 28877
+ 1 28287
= 28879 11933
= 28287 0
imp 28880 28881
+ 1 28292
= 28883 13
= 28292 5
imp 28884 28885
all 28886
spec 46 27579 3748
spec 28887 0 28888
spec 28882 28816 28889
* 127 168
+ 28891 28287
= 28892 1
* 113 6
* 16966 168
= 28895 1
* 17 6
* 112 168
= 28898 1
+ 28891 0
= 1 28900
add0 28816
law 28902
refl 28877
law 28904
subst 28901 28877 28816 28903 28905
= 1 28891
refl 28816
law 28908
subst 28907 28816 28897 3748 28909
subst 28899 28816 28877 28906 28910
* 1 168
= 28895 28912
refl 28894
law 28914
subst 28913 113 17 3748 28915
subst 28896 28897 28877 28911 28916
+ 9515 112
+ 64 28918
+ 1 28919
= 1 28895
* 21777 16546
+ 5 127
* 28923 26350
= 28924 1
+ 1 64
+ 28926 28918
+ 26623 1
+ 5 18212
= 28928 28929
spec 22 64 23889
spec 28930 28918 28931
* 1 16546
* 112 16546
+ 28933 28934
* 5 26350
* 127 26350
+ 28936 28937
= 28938 1
+ 28926 28934
+ 26623 28937
= 28941 28928
= 28937 1
+ 112 9515
spec 24314 9515 24315
+ 24704 148
* 127 51
+ 28947 146
= 28948 1
+ 112 148
+ 127 146
= 28951 128
refl 28950
law 28953
subst 28952 148 9515 9536 28954
= 28948 26923
spec 53 112 3748
refl 28946
law 28958
subst 28956 24704 112 28957 28959
subst 28949 28950 28944 28955 28960
* 127 470
+ 28947 9519
= 28962 28963
spec 26693 51 26694
spec 28964 5 28965
subst 28943 28946 28944 28961 28966
subst 28943 28944 28918 28945 28967
refl 28940
law 28969
subst 28942 28934 28918 28968 28970
+ 1 28937
= 28938 28972
= 28936 1
+ 52 64
+ 14542 14672
+ 1 14672
= 28976 28977
refl 28975
law 28979
subst 28978 52 1 14545 28980
spec 24001 5 24002
subst 28974 28975 28926 28981 28982
refl 28935
law 28984
subst 28973 28933 28926 28983 28985
subst 28939 28940 28927 28971 28986
* 28923 1
+ 59 9519
= 28988 28989
spec 79 112 24012
spec 28990 16546 28991
subst 28925 28935 28927 28987 28992
subst 28925 28927 28920 28932 28993
* 21777 6
* 28923 168
= 28996 28988
refl 28995
law 28998
subst 28997 6 16546 26383 28999
spec 24314 1 24315
subst 28913 113 21777 29001 28915
subst 28896 28995 28922 29000 29002
subst 28896 28922 28920 28994 29003
subst 28921 28894 28920 29004 28915
+ 28918 28926
+ 9517 127
+ 29007 26623
= 29008 1
+ 64 112
+ 1 29010
+ 9515 29011
+ 14672 127
+ 5 29013
+ 9517 29014
= 29015 1
+ 9515 29010
+ 1 29017
+ 9517 29013
+ 5 29019
= 29020 8
+ 9517 18212
+ 14672 25814
= 29022 29023
spec 26817 64 26818
spec 29024 112 29025
refl 29018
law 29027
subst 29021 29017 28919 29026 29028
spec 26817 1 26818
spec 25816 29010 29030
subst 29016 29018 28920 29029 29031
+ 112 28926
+ 9515 29033
+ 127 26623
+ 9517 29035
= 29036 25814
= 29035 1
+ 112 64
+ 1 29039
+ 127 14672
+ 5 29041
= 29042 8
spec 24314 64 24315
refl 29040
law 29045
subst 29043 29039 29010 29044 29046
spec 24335 64 24336
subst 29038 29040 29011 29047 29048
refl 29034
law 29050
subst 29037 29033 29011 29049 29051
+ 29007 1
+ 9517 128
= 29053 29054
+ 2117 5
+ 29056 1
= 29057 26813
all 29058
spec 23 9515 3748
spec 29059 112 29060
spec 29055 28926 29061
subst 29009 29034 29012 29052 29062
subst 29009 29012 28920 29032 29063
+ 28918 27579
+ 29007 28287
= 29066 29053
= 28287 1
= 28287 59
subst 29069 6 16546 26383 28870
subst 29068 28933 28926 28983 29070
refl 29065
law 29072
subst 29067 27579 28926 29071 29073
= 28892 28879
= 28891 1
= 28891 9519
subst 29077 6 16546 26383 28909
subst 29076 28934 28918 28968 29078
refl 28876
law 29080
subst 29075 28816 28918 29079 29081
subst 28893 29065 29006 29074 29082
subst 28893 29006 28920 29064 29083
subst 28893 28920 28894 29005 29084
subst 28893 28894 28877 28917 29085
mp 28878 28890 29086
mp 28850 28875 29087
mp 13157 3748 29088
intro 29089
gen 29090
mp 116 3748 29091
intro 29092
dne 29093
intro 29094
intro 29095
gen 29096
gen 29097
gen 29098
mp 227 28849 29099
intro 29100
+ 5 193
= 29102 0
= 193 0
imp 29103 29104
imp 217 29105
all 29106
= 11933 0
imp 29108 245
ind 217
mp 29109 29110 28726
= 9 0
nz 8
law 29113
= 2323 1
+ 17 6
= 1 29116
addS 5 1
law 29118
refl 29102
law 29120
subst 29117 29102 9 29119 29121
subst 29115 29102 0 3748 29122
mp 29112 29114 29123
intro 29124
dne 29125
intro 29126
intro 29127
gen 29128
mp 29107 29111 29129
gen 29130
mp 219 29101 29131
intro 29132
spec 11457 1 11458
mp 108 29134 3748
mp 187 29135 3748
mp 186 28729 29136
mp 204 29137 3748
mp 11974 11975 29138
intro 29139
dne 29140
intro 29141
intro 29142
gen 29143
gen 29144
mp 215 29133 29145
intro 29146
spec 1773 1 3748
= 13260 1
= 1 133
refl 135
law 29151
subst 29150 135 17 3748 29152
subst 13181 17 135 29153 13183
= 13260 128
+ 51 21777
+ 112 193
+ 127 6
= 1 29158
= 29158 1
+ 112 470
+ 127 16546
= 29162 1
+ 51 113
+ 51 16966
= 29165 470
refl 29164
law 29167
subst 29166 113 21777 29001 29168
+ 127 470
+ 51 128
= 29170 29171
spec 24326 51 24327
spec 29172 1 29173
subst 29163 29164 29156 29169 29174
= 29158 128
refl 29157
law 29177
subst 29176 193 470 26411 29178
subst 29160 29161 29156 29175 29179
subst 29159 29157 29156 29180 29178
+ 24659 1
+ 24074 5
= 29183 1
+ 24074 1
= 29185 29171
spec 16550 112 16551
spec 29186 1 29187
subst 29184 29164 29156 29169 29188
= 13260 13
refl 388
law 29191
subst 29190 387 24659 24855 29192
subst 29149 29182 29156 29189 29193
subst 29149 29156 29157 29181 29194
subst 29155 193 5 27133 29195
subst 29149 135 17 29154 29196
mp 1738 29148 29197
intro 29198
mp 1775 3748 29199
intro 29200
gen 29201
mp 196 12224 29202
intro 29203
dne 29204
mp 1741 3748 29205
intro 29206
= 112 113
= 1 14309
refl 14301
law 29210
subst 29209 14301 17 26763 29211
subst 29208 0 1 12211 29212
subst 13161 25 5 3748 29213
mp 37 3748 29214
intro 29215
dne 29216
mp 1741 3748 29217
intro 29218
mp 192 29207 29219
intro 29220
dne 29221
mp 1741 3748 29222
intro 29223
gen 29224
mp 107 3748 29225
intro 29226
dne 29227
intro 29228
intro 29229
gen 29230
gen 29231
mp 211 29147 29232
intro 29233
imp 1324 13059
all 29235
imp 206 29236
all 29237
imp 97 89
imp 29239 12142
all 29240
ind 206
mp 97 3748 12175
intro 29243
dne 29244
intro 29245
gen 29246
mp 29241 29242 29247
spec 175 1 3748
spec 174 17 29249
spec 28811 1 3748
= 350 6
imp 29252 89
all 29253
imp 29254 89
imp 863 29255
spec 175 17 3748
spec 29256 1 29257
mp 121 29258 3748
subst 11993 193 5 27133 29259
mp 1741 3748 29260
intro 29261
mp 526 29251 29262
mp 518 29250 29263
subst 28274 193 5 27133 29264
mp 12030 3748 29265
intro 29266
gen 29267
mp 196 12224 29268
intro 29269
dne 29270
mp 13059 3748 29271
intro 29272
spec 97 6 3748
subst 13118 0 1 12211 29274
mp 13059 3748 29275
intro 29276
mp 192 29273 29277
intro 29278
dne 29279
intro 29280
gen 29281
intro 29282
gen 29283
mp 29238 29248 29284
mp 207 29234 29285
intro 29286
imp 29104 89
= 6 193
imp 29289 89
all 29290
imp 29291 89
imp 29288 29292
imp 198 29293
all 29294
imp 245 89
= 0 193
imp 29297 89
all 29298
imp 29299 89
imp 29296 29300
ind 198
mp 245 3748 12178
intro 29303
dne 29304
intro 29305
mp 29301 29302 29306
= 193 193
spec 29290 1 3748
refl 193
law 29310
mp 29308 29309 29311
intro 29312
intro 29313
intro 29314
gen 29315
mp 29295 29307 29316
mp 199 29287 29317
intro 29318
spec 110 1 3748
spec 109 5 29320
subst 11492 5 1 3748 11494
mp 5247 29321 29322
mp 204 28730 29323
mp 11974 11975 29324
intro 29325
intro 29326
gen 29327
gen 29328
mp 190 29319 29329
intro 29330
nz 1
law 29332
= 29102 14299
+ 1 6
= 29335 11933
= 6 0
imp 29336 29337
+ 1 168
= 29339 13
= 168 5
imp 29340 29341
all 29342
spec 46 193 3748
spec 29343 0 29344
spec 29338 5 29345
= 29116 1
= 1 14301
refl 14299
law 29349
subst 29348 14299 5 14537 29350
subst 26349 5 14299 29351 3748
+ 17 16546
= 29353 1
+ 17 470
= 29355 26359
spec 24169 51 24170
spec 29356 1 29357
subst 29354 16548 26346 26357 29358
= 29116 25
subst 29360 193 470 26411 29121
subst 29347 25300 26346 29359 29361
subst 29347 26346 7 26388 29362
subst 29347 7 14299 29352 29363
mp 29334 29346 29364
mp 29104 29333 29365
mp 89 3748 29366
intro 29367
gen 29368
mp 179 3748 29369
intro 29370
dne 29371
intro 29372
gen 29373
mp 182 29331 29374
intro 29375
spec 28556 1 3748
+ 387 5
= 29378 193
= 1 135
refl 25
law 29381
subst 29380 25 5 3748 29382
subst 11492 5 25 29383 11494
= 29378 1
+ 51 42
s 25
s 135
= 1 29388
= 29388 1
+ 42 51
+ 5 112
+ 29392 51
= 29393 1
+ 1 26350
spec 25301 17 25303
+ 1 26368
+ 5 24838
= 29398 8
refl 29397
law 29400
subst 29399 26368 26350 26758 29401
+ 29392 1
= 29403 24167
spec 22 17 23889
spec 29404 51 29405
subst 29394 29397 29395 29402 29406
subst 29394 29395 29386 29396 29407
s 42
= 1 29393
+ 42 0
s 29411
+ 29392 0
s 29413
= 29414 193
add0 42
law 29416
refl 29412
law 29418
subst 29415 29411 42 29417 29419
addS 42 0
law 29421
subst 29394 29412 29409 29420 29422
refl 29391
law 29424
subst 29410 29391 29409 29423 29425
= 29388 193
spec 21778 1 21779
refl 29387
law 29429
subst 29427 25 42 29428 29430
subst 29390 29409 29391 29426 29431
subst 29390 29391 29386 29408 29432
subst 29389 29387 29386 29433 29430
+ 24659 5
= 29435 1
+ 51 135
= 29437 470
refl 26359
law 29439
subst 29438 25 42 29428 29440
= 29182 29164
spec 16550 17 16551
spec 29442 1 29443
subst 29436 26359 29386 29441 29444
= 29378 13
refl 169
law 29447
subst 29446 168 26350 26773 29448
subst 29385 26358 29386 29445 29449
subst 29385 29386 29387 29434 29450
subst 29379 25 5 29384 29451
mp 170 29377 29452
intro 29453
mp 28558 3748 29454
intro 29455
gen 29456
mp 107 3748 29457
intro 29458
dne 29459
intro 29460
gen 29461
gen 29462
mp 176 29376 29463
intro 29464
spec 130 1 3748
+ 113 5
= 29467 18
= 16967 113
= 16966 112
imp 29469 29470
= 21485 8
= 21484 5
imp 29472 29473
all 29474
spec 40 113 3748
spec 29475 17 29476
spec 29471 5 29477
+ 16966 17
= 29479 1
+ 1 29392
+ 133 5
= 1 29482
= 29482 1
+ 17 127
+ 29485 5
= 29486 1
+ 5 21777
spec 32 112 24185
+ 17 16966
= 29490 25
refl 24167
law 29492
subst 29491 113 21777 29001 29493
+ 29485 1
+ 17 128
= 29495 29496
spec 23848 112 23849
spec 29497 1 29498
subst 29487 24167 29488 29494 29499
subst 29487 29488 29481 29489 29500
= 29482 13
spec 24314 5 24315
refl 159
law 29504
subst 29502 135 29392 29503 29505
subst 29484 29403 29481 29501 29506
subst 29483 159 29481 29507 29505
+ 21777 5
+ 28923 17
= 29510 1
+ 1 135
+ 5 133
= 29513 8
refl 29512
law 29515
subst 29514 135 29392 29503 29516
+ 28923 1
= 29518 24334
spec 22 112 23889
spec 29519 5 29520
subst 29511 29512 29481 29517 29521
= 29479 42
refl 29467
law 29524
subst 29523 113 21777 29001 29525
subst 29480 29509 29481 29522 29526
subst 29480 29481 159 29508 29527
subst 29480 159 18 3748 29528
mp 29468 29478 29529
mp 114 29466 29530
intro 29531
mp 132 3748 29532
intro 29533
gen 29534
mp 162 3748 29535
intro 29536
dne 29537
intro 29538
gen 29539
gen 29540
gen 29541
mp 167 29465 29542
intro 29543
+ 9619 1
= 29545 146
imp 29546 89
all 29547
imp 29548 89
+ 17954 1
= 29550 9619
imp 29551 89
all 29552
imp 29553 89
+ 9515 9519
+ 9619 29555
= 29556 146
spec 29552 29555 3748
+ 9517 64
+ 17954 29559
= 29560 9629
= 1 23746
refl 708
law 29563
subst 29562 708 127 3748 29564
subst 19472 127 708 29565 19598
* 23746 5
+ 9517 29567
+ 17954 29568
* 23746 1
= 29569 29570
= 1 16966
refl 113
law 29573
subst 29572 113 17 3748 29574
subst 13181 17 113 29575 13183
= 29569 1
+ 9515 2117
+ 9531 29578
+ 64 29579
* 708 113
* 23746 16966
= 1 29582
= 29582 1
+ 5 248
* 29585 21777
+ 17 389
* 29587 28923
= 29588 1
+ 64 9515
+ 9531 2117
+ 29590 29591
+ 14672 9517
+ 10626 10841
+ 29593 29594
= 29595 1
+ 9515 29591
+ 64 29597
+ 9517 29594
+ 14672 29599
= 29600 18212
+ 9517 23820
+ 10626 25814
= 29602 29603
spec 26817 9531 26818
spec 29604 2117 29605
refl 29598
law 29607
subst 29601 29597 29579 29606 29608
+ 29593 1
= 29610 29023
spec 19118 9515 19119
spec 29611 29591 29612
subst 29596 29598 29580 29609 29613
* 5 21777
* 248 21777
+ 29615 29616
* 17 28923
* 389 28923
+ 29618 29619
= 29620 1
+ 29590 29616
+ 29593 29619
= 29623 29610
= 29619 1
+ 9560 9619
+ 15389 17954
= 29627 1
+ 9531 9619
+ 10626 17954
= 29630 23820
refl 29629
law 29632
subst 29631 9619 2117 17957 29633
+ 1 17954
= 29627 29635
refl 29626
law 29637
subst 29636 9560 9531 18002 29638
subst 29628 29629 29591 29634 29639
* 389 8
+ 15389 14656
= 29641 29642
spec 18076 1 18077
spec 29643 112 29644
subst 29625 29626 29591 29640 29645
refl 29622
law 29647
subst 29624 29616 29591 29646 29648
+ 1 29619
= 29620 29650
= 29618 1
+ 59 9515
+ 69 9517
= 29654 26645
refl 29653
law 29656
subst 29655 59 64 18224 29657
spec 72 112 18642
subst 29652 29653 29590 29658 29659
refl 29617
law 29661
subst 29651 29615 29590 29660 29662
subst 29621 29622 29592 29649 29663
* 29587 1
+ 70 14656
= 29665 29666
spec 18258 248 18259
spec 29667 21777 29668
subst 29589 29617 29592 29664 29669
subst 29589 29592 29580 29614 29670
* 29585 113
* 29587 16966
= 29673 29665
refl 29672
law 29675
subst 29674 113 21777 29001 29676
* 1 16966
= 29582 29678
spec 16651 5 16652
refl 29581
law 29681
subst 29679 708 29585 29680 29682
subst 29584 29672 29586 29677 29683
subst 29584 29586 29580 29671 29684
subst 29583 29581 29580 29685 29682
+ 9531 9515
+ 64 29687
+ 2117 29688
+ 10626 9517
+ 14672 29690
+ 10841 29691
= 29692 1
+ 2117 29687
+ 64 29694
+ 10841 29690
+ 14672 29696
= 29697 18212
= 29696 1
+ 2117 9515
+ 9531 29700
+ 10841 9517
+ 10626 29702
= 29703 23820
+ 10841 1
+ 1 10841
= 29705 29706
spec 15 2117 3748
spec 29707 9515 29708
refl 29701
law 29710
subst 29704 29700 29578 29709 29711
+ 10841 23820
+ 10626 29705
= 29713 29714
+ 10875 8
+ 10875 1
+ 5 29717
= 29716 29718
all 29719
spec 34 2117 3748
spec 29720 9531 29721
spec 29715 9515 29722
subst 29699 29701 29579 29712 29723
refl 29695
law 29725
subst 29698 29694 29579 29724 29726
+ 10841 18212
+ 14672 29705
= 29728 29729
spec 29720 64 29721
spec 29730 29687 29731
subst 29693 29695 29580 29727 29732
* 708 1
+ 9515 29734
+ 2117 29735
+ 10841 29568
= 29737 29705
= 29568 1
+ 64 9531
+ 9515 29740
+ 14672 10626
+ 9517 29742
= 29743 1
+ 9515 9531
+ 64 29745
+ 9517 10626
+ 14672 29747
= 29748 18212
spec 26646 9531 26647
refl 29746
law 29751
subst 29749 29745 29687 29750 29752
spec 29024 9531 29025
subst 29744 29746 29688 29753 29754
= 29568 25814
= 29567 1
* 29585 1
* 29587 5
= 29759 1
+ 59 9560
+ 69 15389
= 29762 1
+ 64 9560
+ 14672 15389
= 29765 18212
refl 29764
law 29767
subst 29766 9560 9531 18002 29768
= 29762 18656
refl 29761
law 29771
subst 29770 59 64 18224 29772
subst 29763 29764 29740 29769 29773
spec 29667 1 29668
subst 29760 29761 29740 29774 29775
= 29567 64
refl 29734
law 29778
subst 29777 708 29585 29680 29779
subst 29757 29758 29740 29776 29780
refl 29735
law 29782
subst 29756 29734 29740 29781 29783
subst 29739 29741 29688 29755 29784
refl 29736
law 29786
subst 29738 29735 29688 29785 29787
+ 1 29568
= 29569 29789
+ 9619 29735
refl 29791
law 29792
subst 29790 9619 2117 17957 29793
subst 29577 29736 29689 29788 29794
subst 29577 29689 29580 29733 29795
subst 29577 29580 29581 29686 29796
subst 29571 113 17 29576 29797
subst 29561 708 127 29566 29798
mp 29557 29558 29799
intro 29800
mp 29554 3748 29801
intro 29802
gen 29803
mp 116 3748 29804
intro 29805
dne 29806
mp 29549 3748 29807
intro 29808
gen 29809
mp 131 3748 29810
intro 29811
dne 29812
intro 29813
intro 29814
gen 29815
gen 29816
gen 29817
gen 29818
mp 158 29544 29819
intro 29820
+ 1043 1
= 29822 133
imp 29823 89
all 29824
imp 29825 89
+ 3952 1
= 29827 1043
imp 29828 89
all 29829
imp 29830 89
+ 1043 8
= 29832 133
spec 29829 8 3748
+ 3952 18
= 29835 21777
+ 23746 1
= 29835 29837
= 29835 1
+ 112 248
+ 5 29840
+ 1 29841
+ 708 113
+ 23746 16966
= 1 29844
= 29844 1
+ 29585 21777
+ 29587 28923
= 29848 1
+ 1 29840
+ 5 29850
spec 32 29840 24185
+ 248 21777
+ 5 29853
+ 389 28923
+ 17 29855
= 29856 25
= 29855 1
+ 1 1043
+ 5 3952
= 29860 8
spec 16651 112 16652
refl 29859
law 29863
subst 29861 1043 29840 29862 29864
+ 389 8
+ 5 1114
= 29866 29867
spec 16512 1 16513
spec 29868 112 29869
subst 29858 29859 29850 29865 29870
refl 29854
law 29872
subst 29857 29853 29850 29871 29873
+ 29587 1
+ 17 1114
= 29875 29876
spec 23848 248 23849
spec 29877 21777 29878
subst 29849 29854 29851 29874 29879
subst 29849 29851 29842 29852 29880
+ 29585 113
+ 29587 16966
= 29883 29875
refl 29882
law 29885
subst 29884 113 21777 29001 29886
+ 1 16966
= 29844 29888
refl 29843
law 29890
subst 29889 708 29585 29680 29891
subst 29846 29882 29847 29887 29892
subst 29846 29847 29842 29881 29893
subst 29845 29843 29842 29894 29891
+ 29840 13
+ 127 389
+ 29897 5231
= 29898 1
+ 1 29585
+ 112 29900
+ 5 29587
+ 127 29902
= 29903 1
+ 112 29585
+ 1 29905
+ 127 29587
+ 5 29907
= 29908 8
+ 127 25
= 29910 29496
spec 24326 5 24327
spec 29911 248 29912
refl 29906
law 29914
subst 29909 29905 29841 29913 29915
spec 24335 29585 24336
subst 29904 29906 29842 29916 29917
+ 248 13
+ 112 29919
+ 389 5231
+ 127 29921
= 29922 128
= 29921 1
+ 1 708
+ 5 23746
= 29926 8
refl 29925
law 29928
subst 29927 708 29585 29680 29929
spec 29868 5 29869
subst 29924 29925 29900 29930 29931
refl 29920
law 29933
subst 29923 29919 29900 29932 29934
+ 29897 1
+ 127 1114
= 29936 29937
+ 708 1
= 29939 24323
all 29940
spec 23 112 3748
spec 29941 248 29942
spec 29938 13 29943
subst 29899 29920 29901 29935 29944
subst 29899 29901 29842 29918 29945
+ 29840 8
+ 29897 18
= 29948 29936
refl 29947
law 29950
subst 29949 8 13 24127 29951
+ 1 18
= 29835 29953
refl 29832
law 29955
subst 29954 1043 29840 29862 29956
subst 29839 29947 29896 29952 29957
subst 29839 29896 29842 29946 29958
subst 29839 29842 29843 29895 29959
subst 29838 113 17 29576 29960
subst 29836 708 127 29566 29961
mp 29833 29834 29962
intro 29963
mp 29831 3748 29964
intro 29965
gen 29966
mp 116 3748 29967
intro 29968
dne 29969
mp 29826 3748 29970
intro 29971
gen 29972
mp 131 3748 29973
intro 29974
dne 29975
intro 29976
intro 29977
gen 29978
gen 29979
gen 29980
gen 29981
mp 145 29821 29982
intro 29983
= 16968 17
spec 28471 8 3748
+ 248 18
= 29987 1
= 29987 13
= 1 21484
subst 29990 16966 112 3748 21601
subst 12593 112 16966 29991 12595
+ 1 28923
+ 21484 5
= 1 29994
= 29994 1
+ 21774 5
= 29997 1
+ 5 19574
spec 32 127 24185
+ 17 708
= 30001 25
spec 19098 1 19099
refl 24334
law 30004
subst 30002 128 19574 30003 30005
+ 21774 1
+ 17 2175
= 30007 30008
spec 23848 127 23849
spec 30009 1 30010
subst 29998 24334 29999 30006 30011
subst 29998 29999 29993 30000 30012
= 29994 13
spec 19098 5 19099
refl 16967
law 30016
subst 30014 16966 28923 30015 30017
subst 29996 29518 29993 30013 30018
subst 29995 16967 29993 30019 30017
+ 127 13
+ 248 5231
= 30022 1
+ 5 21484
= 30024 8
refl 29888
law 30026
subst 30025 16966 28923 30015 30027
all 29868
spec 34 127 3748
spec 30029 1 30030
spec 24325 5 30031
subst 30023 29888 29993 30028 30032
= 29987 2175
refl 16968
law 30035
subst 30034 8 13 24127 30036
subst 29988 30021 29993 30033 30037
subst 29988 29993 16967 30020 30038
subst 29989 16966 112 29992 30039
subst 29988 113 17 29576 30040
mp 29985 29986 30041
intro 30042
mp 28473 3748 30043
intro 30044
gen 30045
mp 116 3748 30046
intro 30047
dne 30048
mp 23431 3748 30049
intro 30050
gen 30051
mp 116 3748 30052
intro 30053
dne 30054
intro 30055
intro 30056
gen 30057
gen 30058
gen 30059
mp 126 29984 30060
intro 30061
spec 106 0 3748
= 14301 1
subst 30064 5 1 3748 14537
mp 28776 30063 30065
intro 30066
intro 30067
gen 30068
gen 30069
mp 111 30062 30070
intro 30071
= 11951 193
spec 100 51 3748
= 1 6
subst 30075 193 470 26411 29311
subst 26397 470 193 30076 26395
mp 30073 30074 30077
intro 30078
gen 30079
mp 103 30072 30080
intro 30081
spec 95 1 3748
spec 3 1 3748
mp 3 30083 30084
intro 30085
gen 30086
mp 98 30082 30087
intro 30088
= 11933 1
spec 90 0 3748
mp 30090 30091 26401
intro 30092
gen 30093
mp 93 30089 30094
intro 30095
* 69 193
* 17 221
= 30097 30098
imp 84 30099
all 30100
* 1 0
* 5 30102
= 418 30103
ind 84
* 69 0
= 30106 1
* 5 0
* 17 0
= 30109 70
= 1 30108
mul0 1
law 30112
refl 30102
law 30114
subst 30111 30102 0 30113 30115
refl 30108
law 30117
subst 30110 0 30102 30116 30118
= 1 30109
mul0 5
law 30121
subst 30120 30108 0 30122 30118
subst 12169 30108 30103 30119 30123
mul0 59
law 30125
subst 30107 0 30103 30124 30126
mp 30104 30105 30127
* 586 6
= 30129 1
+ 82 69
+ 2634 586
= 30132 1
+ 83 69
+ 27056 586
= 30135 1
+ 59 5
* 17 30137
+ 69 17
* 112 30139
= 30140 492
= 1 28897
mulS 5 1
law 30143
refl 221
law 30145
subst 30142 221 30137 30144 30146
refl 30138
law 30148
subst 30141 30137 221 30147 30149
= 1 30140
+ 69 1
* 112 30152
+ 27056 492
= 30153 30154
spec 24717 59 24718
spec 30155 5 30156
subst 30151 30138 30134 30157 30149
subst 30136 30138 30098 30150 30158
= 30132 26157
refl 30131
law 30161
subst 30160 82 83 3748 30162
subst 30133 30134 30098 30159 30163
mulS 69 1
law 30165
subst 30130 30131 30098 30164 30166
intro 30167
gen 30168
mp 30101 30128 30169
gen 30170
gen 30171
mp 87 30096 30172
intro 30173
* 3460 5
= 30175 1
* 1 18
* 5 3460
= 30178 1
+ 9574 64
+ 9515 14672
= 30181 1
+ 70 64
+ 148 14672
+ 148 1
= 30184 30185
spec 66 1 3748
spec 65 5 30187
refl 30183
law 30189
subst 30186 64 59 30188 30190
= 30181 28977
spec 65 17 30187
refl 30180
law 30194
subst 30192 9574 70 30193 30195
subst 30182 30183 77 30191 30196
* 5 113
+ 9515 59
= 30198 30199
spec 73 17 23987
spec 30200 5 30201
subst 30179 30180 77 30197 30202
* 3460 1
* 1 3460
= 30204 30205
spec 66 18 3748
spec 30206 1 30207
subst 30176 30177 77 30203 30208
gen 30209
gen 30210
gen 30211
mp 81 30174 30212
intro 30213
* 17 29102
+ 69 220
= 30215 30216
imp 72 30217
all 30218
* 5 11933
+ 59 30108
= 30220 30221
ind 72
* 17 14299
= 30224 1
= 69 1
+ 59 0
+ 69 0
= 30228 30152
refl 30227
law 30230
subst 30229 0 30108 30123 30231
= 1 30228
add0 59
law 30234
subst 30233 30227 59 30235 30231
subst 30226 30227 30221 30232 30236
= 30224 70
refl 30220
law 30239
subst 30238 11933 1 26401 30240
subst 30225 59 30221 30237 30241
mp 30222 30223 30242
* 112 29116
= 30244 1
* 17 9
* 112 2323
= 30247 1
+ 68 17
* 112 18
+ 30250 112
= 30251 1
+ 71 17
+ 586 148
+ 30254 112
= 30255 1
+ 70 17
+ 69 30257
+ 148 112
+ 586 30259
+ 586 1
= 30260 30261
mulS 17 1
law 30263
subst 28817 220 30257 30264 28819
refl 30258
law 30266
subst 30262 30257 220 30265 30267
+ 30254 1
+ 586 30185
= 30269 30270
+ 5230 5
+ 30272 1
+ 5230 8
= 30273 30274
all 30275
spec 23 69 3748
spec 30276 70 30277
spec 30271 17 30278
subst 30256 30258 30216 30268 30279
= 30251 21777
refl 30249
law 30282
subst 30281 68 71 3748 30283
subst 30252 30253 30216 30280 30284
mulS 17 8
law 30286
subst 30248 30249 30216 30285 30287
= 30244 492
refl 30215
law 30290
subst 30289 29102 9 29119 30291
subst 30245 30246 30216 30288 30292
intro 30293
gen 30294
mp 30219 30243 30295
gen 30296
gen 30297
mp 75 30214 30298
intro 30299
= 221 27915
imp 65 30301
all 30302
= 30102 48
ind 65
= 30108 1
* 0 5
= 1 30307
spec 49 1 3748
refl 48
law 30310
subst 30308 48 0 30309 30311
subst 30306 0 48 30312 30113
mp 30304 30305 30313
= 28897 1
= 30139 1
+ 64 5
= 1 21157
spec 62 1 3748
spec 61 5 30319
refl 27915
law 30321
subst 30318 27915 30317 30320 30322
= 30139 42
refl 30137
law 30325
subst 30324 59 64 3748 30326
subst 30316 30317 27915 30323 30327
subst 30315 30137 27915 30328 30144
intro 30329
gen 30330
mp 30303 30314 30331
gen 30332
mp 67 30300 30333
intro 30334
* 6 193
+ 221 193
= 30336 30337
imp 61 30338
all 30339
+ 30102 0
= 28038 30341
ind 61
= 28042 1
+ 30108 0
= 1 30345
add0 30102
law 30347
refl 30341
law 30349
subst 30346 30341 30102 30348 30350
subst 12169 30102 30341 30351 30116
subst 30344 0 30341 30352 28046
mp 30342 30343 30353
* 168 6
= 30355 1
+ 287 168
= 30357 1
+ 60 6
+ 69 5
+ 30360 168
= 30361 1
+ 60 5
s 30363
+ 30360 17
s 30365
= 30366 1
+ 30137 1
s 30368
+ 30139 5
s 30370
= 30371 1
+ 30137 193
+ 30139 6
= 30374 29335
refl 30373
law 30376
subst 30375 30137 221 30147 30377
= 1 30374
addS 30137 1
law 30380
subst 30379 30373 30369 30381 30377
subst 30372 30373 30337 30378 30382
= 30366 193
+ 30360 1
+ 30152 5
= 30385 30386
+ 678 1
+ 30261 5
= 30388 30389
all 30390
spec 29 59 3748
spec 30391 1 30392
spec 30387 5 30393
refl 30364
law 30395
subst 30384 30363 30368 30394 30396
subst 30367 30369 30337 30383 30397
addS 60 5
law 30399
subst 30362 30364 30337 30398 30400
= 30357 29339
subst 30402 58 60 3748 28162
subst 30358 30359 30337 30401 30403
mulS 6 1
law 30405
subst 30356 28160 30337 30404 30406
intro 30407
gen 30408
mp 30340 30354 30409
gen 30410
mp 63 30335 30411
intro 30412
* 51 193
= 30414 193
imp 56 30415
all 30416
* 51 0
= 30418 0
ind 56
mul0 51
law 30421
mp 30419 30420 30422
* 51 6
= 30424 1
+ 55 51
+ 252 51
= 30427 1
+ 55 0
s 30429
+ 252 0
s 30431
= 30432 1
s 55
= 253 193
refl 30434
law 30436
subst 30435 55 1 3748 30437
= 30432 193
add0 55
law 30440
refl 30430
law 30442
subst 30439 30429 55 30441 30443
subst 30433 30434 193 30438 30444
addS 55 0
law 30446
subst 30428 30430 193 30445 30447
mulS 51 1
law 30449
subst 30425 30426 193 30448 30450
intro 30451
gen 30452
mp 30417 30423 30453
mp 57 30413 30454
intro 30455
= 14542 1
+ 30102 1
+ 30108 5
= 30459 1
= 30459 13
refl 30458
law 30462
subst 30461 30102 0 30113 30463
subst 30460 2 1 30084 30464
mulS 1 0
law 30466
subst 30457 30458 1 30465 30467
gen 30468
mp 54 30456 30469
intro 30470
* 0 193
= 30472 0
imp 49 30473
all 30474
* 0 0
= 30476 0
ind 49
mul0 0
law 30479
mp 30477 30478 30480
* 0 6
= 30482 1
+ 48 0
+ 30307 0
= 30485 1
add0 48
law 30487
subst 30486 48 0 3748 30488
mulS 0 1
law 30490
subst 30483 30484 0 30489 30491
intro 30492
gen 30493
mp 30475 30481 30494
mp 50 30471 30495
intro 30496
= 113 25
imp 30498 13157
= 128 8
imp 30500 28830
all 30501
spec 40 17 3748
spec 30502 5 30503
spec 30499 1 30504
= 135 1
= 29392 1
spec 14 5 26394
subst 30507 13 8 30508 3748
subst 30506 42 8 30509 29428
mp 36 30505 30510
intro 30511
gen 30512
gen 30513
gen 30514
mp 47 30497 30515
intro 30516
+ 17 193
= 30518 29102
imp 30519 37
imp 38 30520
all 30521
= 14299 11933
imp 30523 104
ind 38
subst 30064 11933 1 26401 3748
subst 11454 14299 1 30526 29351
intro 30527
mp 30524 30525 30528
= 29387 9
inj 25 8
law 30531
+ 112 6
= 30533 1
subst 30534 29102 9 29119 3748
= 1 30533
addS 17 1
law 30537
refl 30518
law 30539
subst 30536 30518 29387 30538 30540
subst 29390 30518 9 30535 30541
mp 30530 30532 30542
mp 36 3748 30543
intro 30544
intro 30545
gen 30546
mp 30522 30529 30547
gen 30548
gen 30549
mp 41 30517 30550
intro 30551
+ 112 18
= 30553 1
+ 3460 5
= 30555 1
+ 5231 1
+ 5234 1
= 30558 24579
spec 23848 17 23849
spec 30559 1 30560
= 30555 13
spec 21778 5 21779
refl 19
law 30564
subst 30562 18 5231 30563 30565
subst 30556 30557 31 30561 30566
= 1 30555
+ 3460 1
= 30569 24578
spec 16970 5 16971
spec 30570 1 30571
subst 30568 19 20 30572 30565
subst 30554 19 31 30567 30573
gen 30574
gen 30575
gen 30576
mp 35 30552 30577
intro 30578
+ 17 13
+ 135 17
= 1 30581
spec 16970 1 16971
spec 23847 5 30583
refl 26
law 30585
subst 30582 26 30580 30584 30586
= 30553 113
refl 20
law 30589
subst 30588 8 13 24127 30590
subst 30554 30580 26 30587 30591
subst 30556 20 26 30592 30572
gen 30593
gen 30594
gen 30595
mp 30 30579 30596
intro 30597
+ 18 193
+ 17 29102
= 30599 30600
imp 21 30601
all 30602
+ 8 0
+ 5 11933
= 30604 30605
ind 21
+ 18 0
= 30608 1
= 18 25
= 1 14299
refl 11933
law 30612
subst 30611 11933 1 26401 30613
subst 30610 1 11933 30614 14113
add0 8
law 30616
subst 30609 8 30605 30615 30617
mp 30606 30607 30618
+ 3460 6
= 30620 1
s 19
s 30555
= 30623 1
s 20
s 30553
= 30626 1
+ 17 9
+ 112 2323
= 30629 113
refl 30628
law 30631
subst 30630 9 29102 29122 30632
= 1 30629
addS 17 8
law 30635
subst 30634 30628 30625 30636 30632
subst 30627 30628 30600 30633 30637
= 30623 193
refl 30622
law 30640
subst 30639 19 20 3748 30641
subst 30624 30625 30600 30638 30642
addS 18 1
law 30644
subst 30621 30622 30600 30643 30645
intro 30646
gen 30647
mp 30603 30619 30648
gen 30649
gen 30650
mp 24 30598 30651
intro 30652
= 29102 26341
imp 14 30654
all 30655
= 11933 2
ind 14
= 1 20505
refl 2
law 30660
subst 30659 2 1 30084 30661
subst 28776 1 2 30662 26401
mp 30657 30658 30663
s 13
= 1 26344
spec 11 1 3748
spec 10 5 30667
subst 30666 26341 30665 30668 26413
= 2323 193
refl 9
law 30671
subst 30670 8 13 3748 30672
subst 29115 30665 26341 30669 30673
subst 29347 9 26341 30674 29119
intro 30675
gen 30676
mp 30656 30664 30677
gen 30678
mp 16 30653 30679
intro 30680
+ 6 193
s 29102
= 30682 30683
imp 10 30684
all 30685
+ 193 0
= 30687 26398
ind 10
+ 6 0
= 30690 1
subst 29289 1 11933 30614 29311
add0 193
law 30693
subst 30691 193 26398 30692 30694
mp 30688 30689 30695
+ 168 6
= 30697 1
s 7
s 26347
= 30700 1
s 9
s 2323
= 30703 193
refl 30702
law 30705
subst 30704 9 29102 29122 30706
= 30700 193
refl 30699
law 30709
subst 30708 7 9 3748 30710
subst 30701 30702 30683 30707 30711
addS 6 1
law 30713
subst 30698 30699 30683 30712 30714
intro 30715
gen 30716
mp 30686 30696 30717
gen 30718
mp 12 30681 30719
intro 30720
+ 0 193
= 30722 193
imp 3 30723
all 30724
+ 0 0
= 30726 0
ind 3
mp 30727 30728 14205
+ 0 6
= 30730 1
s 2
s 20505
= 30733 193
refl 30732
law 30735
subst 30734 2 1 3748 30736
addS 0 1
law 30738
subst 30731 30732 193 30737 30739
intro 30740
gen 30741
mp 30725 30729 30742
mp 4 30721 30743"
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
noncomputable def part11 := take Peanis.Theory.pa part10.rest 7
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 8
theorem result12 : part12.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part12.rest := by decide +kernel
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
    (link Peanis.Theory.pa target part10.rest 7 result11
    (link Peanis.Theory.pa target part11.rest 8 result12 bodyOk)))))))))))))
theorem exportedNegative :
    (Peanis.negative target).denote Peanis.emptyEnv :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (Peanis.translate target).denote Peanis.emptyEnv :=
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
