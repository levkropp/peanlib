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
+ 66 22
s 67
+ 68 2
v n10
= 69 70
imp 71 8
all 72
imp 73 8
v n13
+ 75 2
v n15
= 76 77
imp 78 8
all 79
imp 80 8
v n12
+ 82 25
v n14
= 83 84
imp 81 85
+ 77 2
= 87 75
imp 88 8
all 89
imp 90 8
= 25 0
imp 91 92
imp 93 8
imp 86 94
imp 95 8
s 77
+ 97 2
= 98 75
imp 99 8
all 100
imp 101 8
= 22 0
imp 102 103
v n16
+ 105 22
v n18
= 106 107
s 1
+ 109 2
= 110 6
imp 111 8
all 112
imp 113 8
+ 13 1
= 12 115
imp 116 8
all 117
imp 118 8
imp 119 8
imp 114 120
imp 121 8
v n23
= 50 123
imp 124 8
all 125
imp 126 8
* 49 22
s 128
= 43 129
imp 130 8
all 131
imp 132 8
* 2 129
+ 134 4
= 25 135
imp 136 8
all 137
imp 138 8
imp 139 8
imp 133 140
imp 141 8
* 49 4
s 143
+ 144 2
s 49
* 146 22
s 147
= 145 148
imp 149 8
all 150
imp 151 8
* 2 148
+ 153 143
= 25 154
imp 155 8
all 156
imp 157 8
imp 158 8
imp 152 159
imp 160 8
imp 142 161
imp 127 162
all 163
all 164
s 44
+ 166 2
v n21
s 168
* 169 4
s 170
= 167 171
imp 172 8
all 173
imp 174 8
* 2 171
+ 176 44
= 12 177
imp 178 8
all 179
imp 180 8
imp 181 8
imp 175 182
imp 183 8
imp 184 8
imp 165 185
imp 186 8
imp 187 8
imp 122 188
imp 189 8
imp 190 8
all 191
imp 192 8
imp 193 8
all 194
imp 195 8
= 50 168
imp 197 8
all 198
imp 199 8
imp 200 162
all 201
all 202
+ 26 2
v n19
s 205
* 206 4
s 207
= 204 208
imp 209 8
all 210
imp 211 8
* 2 208
+ 213 25
= 12 214
imp 215 8
all 216
imp 217 8
imp 218 8
imp 212 219
imp 220 8
imp 221 8
imp 203 222
imp 223 8
imp 224 8
imp 122 225
imp 226 8
imp 227 8
all 228
imp 229 8
imp 230 8
all 231
imp 232 8
= 50 66
imp 234 8
all 235
imp 236 8
imp 237 162
all 238
all 239
v n6
s 241
* 242 4
s 243
= 24 244
imp 245 8
all 246
imp 247 8
* 2 244
+ 249 22
= 12 250
imp 251 8
all 252
imp 253 8
imp 254 8
imp 248 255
imp 256 8
imp 257 8
imp 240 258
imp 259 8
imp 260 8
imp 122 261
imp 262 8
imp 263 8
all 264
imp 265 8
imp 266 8
all 267
imp 268 8
* 4 2
v n7
* 270 271
= 272 12
imp 273 8
imp 269 274
imp 275 8
imp 276 8
imp 233 277
imp 278 8
imp 279 8
imp 196 280
imp 281 8
imp 282 8
imp 108 283
imp 284 8
imp 285 8
all 286
imp 287 8
imp 288 8
all 289
imp 290 8
imp 291 8
all 292
imp 293 8
imp 294 8
all 295
imp 296 8
imp 81 297
imp 298 8
imp 104 299
imp 300 8
= 167 66
imp 302 8
all 303
imp 304 8
= 12 0
imp 305 306
+ 66 2
= 308 44
imp 309 8
all 310
imp 311 8
v n11
+ 313 22
= 314 66
= 50 75
imp 316 8
all 317
imp 318 8
imp 319 162
all 320
all 321
s 313
* 323 4
s 324
= 167 325
imp 326 8
all 327
imp 328 8
* 2 325
+ 330 44
= 12 331
imp 332 8
all 333
imp 334 8
imp 335 8
imp 329 336
imp 337 8
imp 338 8
imp 322 339
imp 340 8
imp 341 8
imp 122 342
imp 343 8
imp 344 8
all 345
imp 346 8
imp 347 8
all 348
imp 349 8
= 50 105
imp 351 8
all 352
imp 353 8
imp 354 162
all 355
all 356
s 84
* 358 4
s 359
= 204 360
imp 361 8
all 362
imp 363 8
* 2 360
+ 365 25
= 12 366
imp 367 8
all 368
imp 369 8
imp 370 8
imp 364 371
imp 372 8
imp 373 8
imp 357 374
imp 375 8
imp 376 8
imp 122 377
imp 378 8
imp 379 8
all 380
imp 381 8
imp 382 8
all 383
imp 384 8
* 270 241
= 386 12
imp 387 8
imp 269 388
imp 389 8
imp 390 8
imp 385 391
imp 392 8
imp 393 8
imp 350 394
imp 395 8
imp 396 8
imp 315 397
imp 398 8
imp 399 8
all 400
imp 401 8
imp 402 8
all 403
imp 404 8
imp 405 8
all 406
imp 407 8
imp 408 8
all 409
imp 410 8
imp 312 411
imp 412 8
imp 307 413
imp 414 8
= 50 82
imp 416 8
all 417
imp 418 8
* 4 107
s 420
+ 421 2
= 422 148
imp 423 8
all 424
imp 425 8
+ 153 420
= 25 427
imp 428 8
all 429
imp 430 8
imp 431 8
imp 426 432
imp 433 8
imp 142 434
imp 419 435
all 436
all 437
s 70
* 439 4
s 440
= 204 441
imp 442 8
all 443
imp 444 8
* 2 441
+ 446 25
= 12 447
imp 448 8
all 449
imp 450 8
imp 451 8
imp 445 452
imp 453 8
imp 454 8
imp 438 455
imp 456 8
imp 457 8
imp 122 458
imp 459 8
imp 460 8
all 461
imp 462 8
imp 463 8
all 464
imp 465 8
s 75
* 467 105
s 468
= 43 469
imp 470 8
all 471
imp 472 8
v n17
* 2 469
+ 475 4
= 474 476
imp 477 8
all 478
imp 479 8
imp 480 8
imp 473 481
imp 482 8
* 22 12
* 484 4
* 485 2
= 44 486
imp 487 8
imp 483 488
imp 489 8
imp 490 8
imp 466 491
imp 492 8
imp 493 8
imp 415 494
imp 495 8
imp 496 8
imp 301 497
imp 498 8
imp 499 8
imp 96 500
imp 501 8
imp 502 8
all 503
imp 504 8
imp 505 8
all 506
imp 507 8
imp 508 8
all 509
imp 510 8
imp 511 8
all 512
imp 513 8
imp 514 8
all 515
imp 516 8
imp 74 517
imp 74 8
= 2 0
imp 519 520
imp 521 8
imp 518 522
imp 523 8
+ 12 4
s 525
+ 526 2
s 23
* 528 25
s 529
= 527 530
imp 531 8
all 532
imp 533 8
* 2 530
+ 535 525
= 44 536
imp 537 8
all 538
imp 539 8
imp 540 8
imp 534 541
imp 542 8
imp 543 8
imp 524 544
imp 545 8
imp 546 8
imp 65 547
imp 548 8
imp 549 8
all 550
imp 551 8
imp 552 8
all 553
imp 554 8
imp 48 555
all 556
imp 557 8
imp 41 558
imp 559 8
imp 560 8
imp 21 561
imp 562 8
imp 563 8
all 564
imp 565 8
imp 566 8
all 567
imp 568 8
imp 569 8
all 570
imp 571 8
all 572
all 573
all 574
all 575
all 576
all 577"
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
+ 273 112
s 274
+ 275 1
v n8
= 276 277
imp 278 89
all 279
imp 280 89
v n11
+ 282 1
v n13
= 283 284
imp 285 89
all 286
imp 287 89
v n10
+ 289 127
v n12
= 290 291
imp 288 292
+ 284 1
= 294 282
imp 295 89
all 296
imp 297 89
= 127 0
imp 298 299
imp 300 89
imp 293 301
imp 302 89
s 284
+ 304 1
= 305 282
imp 306 89
all 307
imp 308 89
= 112 0
imp 309 310
v n14
+ 312 112
v n16
= 313 314
s 51
+ 316 1
= 317 238
imp 318 89
all 319
imp 320 89
+ 243 51
= 17 322
imp 323 89
all 324
imp 325 89
imp 326 89
imp 321 327
imp 328 89
v n21
= 169 330
imp 331 89
all 332
imp 333 89
* 168 112
s 335
= 7 336
imp 337 89
all 338
imp 339 89
* 1 336
+ 341 5
= 127 342
imp 343 89
all 344
imp 345 89
imp 346 89
imp 340 347
imp 348 89
* 168 5
s 350
+ 351 1
s 168
* 353 112
s 354
= 352 355
imp 356 89
all 357
imp 358 89
* 1 355
+ 360 350
= 127 361
imp 362 89
all 363
imp 364 89
imp 365 89
imp 359 366
imp 367 89
imp 349 368
imp 334 369
all 370
all 371
s 263
+ 373 1
v n19
s 375
* 376 5
s 377
= 374 378
imp 379 89
all 380
imp 381 89
* 1 378
+ 383 263
= 17 384
imp 385 89
all 386
imp 387 89
imp 388 89
imp 382 389
imp 390 89
imp 391 89
imp 372 392
imp 393 89
imp 394 89
imp 329 395
imp 396 89
imp 397 89
all 398
imp 399 89
imp 400 89
all 401
imp 402 89
= 169 375
imp 404 89
all 405
imp 406 89
imp 407 369
all 408
all 409
s 127
+ 411 1
v n17
s 413
* 414 5
s 415
= 412 416
imp 417 89
all 418
imp 419 89
* 1 416
+ 421 127
= 17 422
imp 423 89
all 424
imp 425 89
imp 426 89
imp 420 427
imp 428 89
imp 429 89
imp 410 430
imp 431 89
imp 432 89
imp 329 433
imp 434 89
imp 435 89
all 436
imp 437 89
imp 438 89
all 439
imp 440 89
= 169 277
imp 442 89
all 443
imp 444 89
imp 445 369
all 446
all 447
+ 256 1
s 273
* 450 5
s 451
= 449 452
imp 453 89
all 454
imp 455 89
* 1 452
+ 457 112
= 17 458
imp 459 89
all 460
imp 461 89
imp 462 89
imp 456 463
imp 464 89
imp 465 89
imp 448 466
imp 467 89
imp 468 89
imp 329 469
imp 470 89
imp 471 89
all 472
imp 473 89
imp 474 89
all 475
imp 476 89
v n7
* 59 478
= 479 17
imp 480 89
imp 477 481
imp 482 89
imp 483 89
imp 441 484
imp 485 89
imp 486 89
imp 403 487
imp 488 89
imp 489 89
imp 315 490
imp 491 89
imp 492 89
all 493
imp 494 89
imp 495 89
all 496
imp 497 89
imp 498 89
all 499
imp 500 89
imp 501 89
all 502
imp 503 89
imp 288 504
imp 505 89
imp 311 506
imp 507 89
= 374 277
imp 509 89
all 510
imp 511 89
= 17 0
imp 512 513
+ 277 1
= 515 263
imp 516 89
all 517
imp 518 89
+ 282 112
= 520 277
= 169 284
imp 522 89
all 523
imp 524 89
imp 525 369
all 526
all 527
s 282
* 529 5
s 530
= 374 531
imp 532 89
all 533
imp 534 89
* 1 531
+ 536 263
= 17 537
imp 538 89
all 539
imp 540 89
imp 541 89
imp 535 542
imp 543 89
imp 544 89
imp 528 545
imp 546 89
imp 547 89
imp 329 548
imp 549 89
imp 550 89
all 551
imp 552 89
imp 553 89
all 554
imp 555 89
= 169 314
imp 557 89
all 558
imp 559 89
imp 560 369
all 561
all 562
s 312
* 564 5
s 565
= 412 566
imp 567 89
all 568
imp 569 89
* 1 566
+ 571 127
= 17 572
imp 573 89
all 574
imp 575 89
imp 576 89
imp 570 577
imp 578 89
imp 579 89
imp 563 580
imp 581 89
imp 582 89
imp 329 583
imp 584 89
imp 585 89
all 586
imp 587 89
imp 588 89
all 589
imp 590 89
* 59 273
= 592 17
imp 593 89
imp 477 594
imp 595 89
imp 596 89
imp 591 597
imp 598 89
imp 599 89
imp 556 600
imp 601 89
imp 602 89
imp 521 603
imp 604 89
imp 605 89
all 606
imp 607 89
imp 608 89
all 609
imp 610 89
imp 611 89
all 612
imp 613 89
imp 614 89
all 615
imp 616 89
imp 519 617
imp 618 89
imp 514 619
imp 620 89
= 169 291
imp 622 89
all 623
imp 624 89
* 5 314
s 626
+ 627 1
= 628 355
imp 629 89
all 630
imp 631 89
+ 360 626
= 127 633
imp 634 89
all 635
imp 636 89
imp 637 89
imp 632 638
imp 639 89
imp 349 640
imp 625 641
all 642
all 643
s 289
* 645 5
s 646
= 412 647
imp 648 89
all 649
imp 650 89
* 1 647
+ 652 127
= 17 653
imp 654 89
all 655
imp 656 89
imp 657 89
imp 651 658
imp 659 89
imp 660 89
imp 644 661
imp 662 89
imp 663 89
imp 329 664
imp 665 89
imp 666 89
all 667
imp 668 89
imp 669 89
all 670
imp 671 89
* 529 312
s 673
= 7 674
imp 675 89
all 676
imp 677 89
v n15
* 1 674
+ 680 5
= 679 681
imp 682 89
all 683
imp 684 89
imp 685 89
imp 678 686
imp 687 89
* 112 17
* 689 5
* 690 1
= 263 691
imp 692 89
imp 688 693
imp 694 89
imp 695 89
imp 672 696
imp 697 89
imp 698 89
imp 621 699
imp 700 89
imp 701 89
imp 508 702
imp 703 89
imp 704 89
imp 303 705
imp 706 89
imp 707 89
all 708
imp 709 89
imp 710 89
all 711
imp 712 89
imp 713 89
all 714
imp 715 89
imp 716 89
all 717
imp 718 89
imp 719 89
all 720
imp 721 89
imp 281 722
imp 281 89
imp 724 191
imp 725 89
imp 723 726
imp 727 89
s 18
+ 729 1
s 256
* 731 127
s 732
= 730 733
imp 734 89
all 735
imp 736 89
* 1 733
+ 738 18
= 263 739
imp 740 89
all 741
imp 742 89
imp 743 89
imp 737 744
imp 745 89
imp 746 89
imp 728 747
imp 748 89
imp 749 89
imp 272 750
imp 751 89
imp 752 89
all 753
imp 754 89
imp 755 89
all 756
imp 757 89
imp 255 758
all 759
imp 760 89
imp 251 761
imp 762 89
imp 763 89
imp 251 764
imp 765 89
imp 766 89
all 767
imp 768 89
imp 769 89
all 770
imp 771 89
all 772
all 773
all 774
all 775
all 776
= 25 112
imp 778 89
all 779
imp 780 89
imp 781 201
imp 117 191
imp 783 89
imp 782 784
imp 785 89
imp 786 89
all 787
imp 788 89
all 789
all 790
= 0 0
imp 186 792
+ 127 112
= 794 263
= 169 289
imp 796 89
all 797
imp 798 89
imp 799 369
all 800
all 801
s 277
* 803 5
s 804
= 374 805
imp 806 89
all 807
imp 808 89
* 1 805
+ 810 263
= 17 811
imp 812 89
all 813
imp 814 89
imp 815 89
imp 809 816
imp 817 89
imp 818 89
imp 802 819
imp 820 89
imp 821 89
imp 329 822
imp 823 89
imp 824 89
all 825
imp 826 89
imp 827 89
all 828
imp 829 89
v n9
= 169 831
imp 832 89
all 833
imp 834 89
imp 835 369
all 836
all 837
s 478
* 839 5
s 840
= 412 841
imp 842 89
all 843
imp 844 89
* 1 841
+ 846 127
= 17 847
imp 848 89
all 849
imp 850 89
imp 851 89
imp 845 852
imp 853 89
imp 854 89
imp 838 855
imp 856 89
imp 857 89
imp 329 858
imp 859 89
imp 860 89
all 861
imp 862 89
imp 863 89
all 864
imp 865 89
* 59 0
= 867 17
imp 868 89
imp 477 869
imp 870 89
imp 871 89
imp 866 872
imp 873 89
imp 874 89
imp 830 875
imp 876 89
imp 877 89
imp 795 878
imp 879 89
imp 880 89
all 881
imp 882 89
imp 883 89
all 884
imp 885 89
imp 886 89
all 887
imp 888 89
imp 889 89
all 890
imp 891 89
imp 204 892
imp 893 89
imp 793 894
imp 895 89
imp 186 896
all 897
all 898
= 169 0
imp 900 89
all 901
imp 902 89
imp 903 369
all 904
all 905
imp 329 89
imp 906 907
imp 908 89
imp 909 89
imp 329 910
imp 911 89
imp 912 89
all 913
imp 914 89
imp 915 89
all 916
imp 917 89
= 231 17
imp 919 89
all 920
imp 921 89
= 231 5
imp 923 89
all 924
imp 925 89
= 231 69
imp 927 89
all 928
imp 929 89
imp 926 930
imp 922 931
all 932
all 933
* 112 1
= 935 17
imp 936 89
all 937
imp 938 89
= 935 69
imp 940 89
all 941
imp 942 89
imp 939 943
all 944
all 945
all 946
imp 173 108
all 948
all 949
= 25 69
imp 951 89
all 952
imp 953 89
imp 926 954
all 955
all 956
= 8 112
imp 958 89
all 959
imp 960 89
= 59 17
imp 962 89
all 963
imp 964 89
imp 961 965
imp 926 966
all 967
imp 121 89
imp 968 969
imp 970 89
imp 971 89
imp 926 972
imp 973 89
imp 974 89
all 975
imp 976 89
all 977
all 978
= 7 256
imp 980 89
all 981
imp 982 89
* 256 1
+ 984 5
= 985 17
imp 986 89
all 987
imp 988 89
imp 989 89
imp 983 990
imp 991 89
imp 992 89
all 993
imp 994 89
all 995
all 996
* 336 1
+ 998 5
= 999 127
imp 1000 89
all 1001
imp 1002 89
imp 1003 89
imp 340 1004
imp 1005 89
imp 1006 349
all 1007
all 1008
all 1009
all 1010
imp 349 89
all 1012
imp 1013 89
all 1014
all 1015
all 1016
imp 926 197
all 1018
* 5 5
* 5 1020
s 1021
= 58 1022
imp 1023 89
all 1024
imp 1025 89
imp 926 1026
all 1027
* 689 59
* 148 70
= 1029 1030
all 1031
all 1032
all 1033
all 1034
= 231 127
imp 1036 89
all 1037
imp 1038 89
= 8 127
imp 1040 89
all 1041
imp 1042 89
= 59 263
imp 1044 89
all 1045
imp 1046 89
imp 1043 1047
imp 926 1048
all 1049
= 7 17
imp 1051 89
all 1052
imp 1053 89
* 168 263
s 1055
* 1056 5
* 256 263
s 1058
* 1059 1
s 1060
= 1057 1061
imp 1062 89
all 1063
imp 1064 89
imp 1065 89
all 1066
imp 1067 89
imp 1054 1068
imp 781 1069
imp 1050 1070
imp 1039 1071
all 1072
all 1073
all 1074
all 1075
s 70
* 5 1077
+ 1078 1
* 17 1079
s 1080
s 69
* 1082 1077
= 1081 1083
all 1084
all 1085
all 1086
= 59 112
imp 1088 89
all 1089
imp 1090 89
imp 204 1091
imp 926 1092
all 1093
= 7 112
imp 1095 89
all 1096
imp 1097 89
* 6 127
s 1099
* 1100 1
* 258 17
s 1102
= 1101 1103
imp 1104 89
all 1105
imp 1106 89
imp 1098 1107
all 1108
imp 1109 89
all 1110
imp 1111 89
imp 1094 1112
imp 922 1113
all 1114
all 1115
s 984
+ 689 5
* 1117 1118
+ 17 1119
* 1 1118
+ 1121 17
* 1122 256
+ 1123 5
= 1120 1124
all 1125
all 1126
all 1127
all 1128
* 258 1
= 1130 5
imp 1131 89
all 1132
imp 1133 89
+ 263 5
= 1135 265
imp 1136 89
all 1137
imp 1138 89
imp 1139 89
imp 262 1140
imp 1141 89
imp 1134 1142
imp 272 1143
all 1144
all 1145
all 1146
all 1147
all 1148
= 231 112
imp 1150 89
all 1151
imp 1152 89
= 59 127
imp 1154 89
all 1155
imp 1156 89
imp 961 1157
imp 926 1158
all 1159
= 5 265
imp 1161 89
all 1162
imp 1163 89
imp 1164 89
imp 262 1165
imp 1166 89
= 169 263
imp 1168 89
all 1169
imp 1170 89
* 168 273
s 1172
= 7 1173
imp 1174 89
all 1175
imp 1176 89
* 1 1173
+ 1178 5
= 478 1179
imp 1180 89
all 1181
imp 1182 89
imp 1183 89
imp 1177 1184
imp 1185 89
= 112 1179
imp 1187 89
all 1188
imp 1189 89
imp 1190 89
imp 1177 1191
imp 1192 89
imp 1186 1193
imp 1171 1194
all 1195
all 1196
imp 1197 89
imp 1167 1198
imp 1199 89
imp 1200 89
all 1201
imp 1202 89
imp 961 1203
imp 1160 1204
imp 1153 1205
all 1206
all 1207
all 1208
all 1209
imp 349 1043
all 1211
all 1212
all 1213
all 1214
imp 200 1054
all 1216
all 1217
= 412 373
imp 1219 89
all 1220
imp 1221 89
* 411 5
+ 1223 112
= 1224 263
* 411 1
+ 1226 17
= 1227 263
imp 1228 204
imp 1225 1229
imp 1222 1230
all 1231
all 1232
all 1233
all 1234
all 1235
all 1236
= 169 256
imp 1238 89
all 1239
imp 1240 89
+ 984 17
= 1242 127
imp 1243 89
all 1244
imp 1245 89
imp 1246 89
imp 1241 1247
imp 1248 89
= 985 127
imp 1250 89
all 1251
imp 1252 89
imp 1253 89
imp 983 1254
imp 1255 89
imp 1256 104
imp 1249 1257
all 1258
all 1259
all 1260
all 1261
imp 349 1006
all 1263
all 1264
all 1265
all 1266
= 7 258
imp 1268 89
all 1269
imp 1270 89
+ 264 5
= 263 1272
imp 1273 89
all 1274
imp 1275 89
imp 1276 89
imp 1271 1277
imp 1278 89
imp 1279 104
imp 272 1280
all 1281
all 1282
all 1283
all 1284
all 1285
= 128 5
imp 1287 89
all 1288
imp 1289 89
* 168 127
s 1291
= 7 1292
imp 1293 89
all 1294
imp 1295 89
* 1 1292
+ 1297 5
= 112 1298
imp 1299 89
all 1300
imp 1301 89
imp 1302 89
imp 1296 1303
imp 1304 89
imp 1186 1305
imp 1171 1306
all 1307
all 1308
imp 1309 89
all 1310
imp 1311 89
imp 1290 1312
imp 968 1313
imp 926 1314
all 1315
all 1316
all 1317
all 1318
s 1223
= 449 1320
imp 1321 89
all 1322
imp 1323 89
* 1 1320
+ 1325 112
= 17 1326
imp 1327 89
all 1328
imp 1329 89
imp 1330 89
imp 1324 1331
imp 1332 89
= 169 273
imp 1334 89
all 1335
imp 1336 89
* 168 478
s 1338
= 7 1339
imp 1340 89
all 1341
imp 1342 89
* 1 1339
+ 1344 5
= 277 1345
imp 1346 89
all 1347
imp 1348 89
imp 1349 89
imp 1343 1350
imp 1351 89
imp 1352 349
imp 1337 1353
all 1354
all 1355
imp 1356 89
imp 1333 1357
imp 1358 89
imp 1359 89
all 1360
imp 1361 89
imp 1362 89
all 1363
imp 1364 89
all 1365
all 1366
all 1367
all 1368
* 168 277
s 1370
= 7 1371
imp 1372 89
all 1373
imp 1374 89
* 1 1371
+ 1376 5
= 831 1377
imp 1378 89
all 1379
imp 1380 89
imp 1381 89
imp 1375 1382
imp 1383 89
imp 1384 1186
imp 1171 1385
all 1386
all 1387
= 169 112
imp 1389 89
all 1390
imp 1391 89
= 263 1298
imp 1393 89
all 1394
imp 1395 89
imp 1396 89
imp 1296 1397
imp 1398 89
imp 1399 1186
imp 1392 1400
imp 1388 1401
all 1402
all 1403
all 1404
all 1405
all 1406
all 1407
all 1408
imp 1337 369
all 1410
all 1411
imp 1333 89
imp 1412 1413
imp 1414 89
imp 1415 89
imp 329 1416
imp 1417 89
imp 1418 89
all 1419
imp 1420 89
imp 1421 89
all 1422
imp 1423 89
= 169 450
imp 1425 89
all 1426
imp 1427 89
imp 1428 369
all 1429
all 1430
* 411 112
s 1432
+ 1433 1
s 411
* 1435 5
s 1436
= 1434 1437
imp 1438 89
all 1439
imp 1440 89
* 1 1437
+ 1442 1432
= 17 1443
imp 1444 89
all 1445
imp 1446 89
imp 1447 89
imp 1441 1448
imp 1449 89
imp 1450 89
imp 1431 1451
imp 1452 89
imp 1453 89
imp 329 1454
imp 1455 89
imp 1456 89
all 1457
imp 1458 89
imp 1459 89
all 1460
imp 1461 89
imp 1424 1462
all 1463
all 1464
imp 1424 89
all 1466
imp 1467 89
all 1468
+ 263 112
= 1470 273
= 169 282
imp 1472 89
all 1473
imp 1474 89
imp 1475 369
all 1476
all 1477
s 831
* 1479 5
s 1480
= 374 1481
imp 1482 89
all 1483
imp 1484 89
* 1 1481
+ 1486 263
= 17 1487
imp 1488 89
all 1489
imp 1490 89
imp 1491 89
imp 1485 1492
imp 1493 89
imp 1494 89
imp 1478 1495
imp 1496 89
imp 1497 89
imp 329 1498
imp 1499 89
imp 1500 89
all 1501
imp 1502 89
imp 1503 89
all 1504
imp 1505 89
= 412 805
imp 1507 89
all 1508
imp 1509 89
+ 810 127
= 17 1511
imp 1512 89
all 1513
imp 1514 89
imp 1515 89
imp 1510 1516
imp 1517 89
imp 1518 89
imp 802 1519
imp 1520 89
imp 1521 89
imp 329 1522
imp 1523 89
imp 1524 89
all 1525
imp 1526 89
imp 1527 89
all 1528
imp 1529 89
* 59 127
= 1531 17
+ 839 1
= 1533 273
imp 1534 89
all 1535
imp 1536 89
imp 1537 299
+ 273 1
= 1539 478
imp 1540 89
all 1541
imp 1542 89
+ 831 112
= 1544 289
= 169 679
imp 1546 89
all 1547
imp 1548 89
imp 1549 369
all 1550
all 1551
* 304 5
s 1553
= 374 1554
imp 1555 89
all 1556
imp 1557 89
* 1 1554
+ 1559 263
= 17 1560
imp 1561 89
all 1562
imp 1563 89
imp 1564 89
imp 1558 1565
imp 1566 89
imp 1567 89
imp 1552 1568
imp 1569 89
imp 1570 89
imp 329 1571
imp 1572 89
imp 1573 89
all 1574
imp 1575 89
imp 1576 89
all 1577
imp 1578 89
= 169 312
imp 1580 89
all 1581
imp 1582 89
imp 1583 369
all 1584
all 1585
s 291
* 1587 5
s 1588
= 412 1589
imp 1590 89
all 1591
imp 1592 89
* 1 1589
+ 1594 127
= 17 1595
imp 1596 89
all 1597
imp 1598 89
imp 1599 89
imp 1593 1600
imp 1601 89
imp 1602 89
imp 1586 1603
imp 1604 89
imp 1605 89
imp 329 1606
imp 1607 89
imp 1608 89
all 1609
imp 1610 89
imp 1611 89
all 1612
imp 1613 89
* 59 277
= 1615 17
imp 1616 89
imp 477 1617
imp 1618 89
imp 1619 89
imp 1614 1620
imp 1621 89
imp 1622 89
imp 1579 1623
imp 1624 89
imp 1625 89
imp 1545 1626
imp 1627 89
imp 1628 89
all 1629
imp 1630 89
imp 1631 89
all 1632
imp 1633 89
imp 1634 89
all 1635
imp 1636 89
imp 1637 89
all 1638
imp 1639 89
imp 1543 1640
imp 1641 89
imp 1538 1642
imp 1643 89
imp 1532 1644
imp 477 1645
imp 1530 1646
imp 1506 1647
imp 1471 1648
all 1649
all 1650
all 1651
all 1652
all 1653
all 1654
all 1655
= 51 0
imp 255 1657
+ 0 112
= 1659 127
= 374 841
imp 1661 89
all 1662
imp 1663 89
+ 846 263
= 17 1665
imp 1666 89
all 1667
imp 1668 89
imp 1669 89
imp 1664 1670
imp 1671 89
imp 1672 89
imp 838 1673
imp 1674 89
imp 1675 89
imp 329 1676
imp 1677 89
imp 1678 89
all 1679
imp 1680 89
imp 1681 89
all 1682
imp 1683 89
= 412 238
imp 1685 89
all 1686
imp 1687 89
+ 243 127
= 17 1689
imp 1690 89
all 1691
imp 1692 89
imp 1693 89
imp 1688 1694
imp 1695 89
imp 1696 89
imp 906 1697
imp 1698 89
imp 1699 89
imp 329 1700
imp 1701 89
imp 1702 89
all 1703
imp 1704 89
imp 1705 89
all 1706
imp 1707 89
* 59 51
= 1709 17
imp 1710 89
imp 477 1711
imp 1712 89
imp 1713 89
imp 1708 1714
imp 1715 89
imp 1716 89
imp 1684 1717
imp 1718 89
imp 1719 89
imp 1660 1720
imp 1721 89
imp 1722 89
all 1723
imp 1724 89
imp 1725 89
all 1726
imp 1727 89
imp 1728 89
all 1729
imp 1730 89
imp 1731 89
all 1732
imp 1733 89
imp 97 1734
imp 1735 89
imp 1658 1736
imp 1737 89
all 1738
imp 186 89
imp 1740 204
all 1741
all 1742
= 449 238
imp 1744 89
all 1745
imp 1746 89
+ 243 112
= 17 1748
imp 1749 89
all 1750
imp 1751 89
imp 1752 89
imp 1747 1753
imp 1754 89
imp 1755 89
imp 906 1756
imp 1757 89
imp 1758 89
imp 329 1759
imp 1760 89
imp 1761 89
all 1762
imp 1763 89
imp 1764 89
all 1765
imp 1766 89
= 1 51
imp 1767 1768
all 1769
= 449 1437
imp 1771 89
all 1772
imp 1773 89
+ 1442 112
= 17 1775
imp 1776 89
all 1777
imp 1778 89
imp 1779 89
imp 1774 1780
imp 1781 89
imp 1782 89
imp 1431 1783
imp 1784 89
imp 1785 89
imp 329 1786
imp 1787 89
imp 1788 89
all 1789
imp 1790 89
imp 1791 89
all 1792
imp 1793 89
= 169 478
imp 1795 89
all 1796
imp 1797 89
imp 1798 369
all 1799
all 1800
* 373 5
s 1802
= 449 1803
imp 1804 89
all 1805
imp 1806 89
* 1 1803
+ 1808 112
= 17 1809
imp 1810 89
all 1811
imp 1812 89
imp 1813 89
imp 1807 1814
imp 1815 89
imp 1816 89
imp 1801 1817
imp 1818 89
imp 1819 89
imp 329 1820
imp 1821 89
imp 1822 89
all 1823
imp 1824 89
imp 1825 89
all 1826
imp 1827 89
* 168 1
= 5 1829
imp 1830 89
imp 1828 1831
imp 1832 89
imp 1833 89
all 1834
imp 1835 89
imp 1794 1836
all 1837
all 1838
= 412 1803
imp 1840 89
all 1841
imp 1842 89
+ 1808 127
= 17 1844
imp 1845 89
all 1846
imp 1847 89
imp 1848 89
imp 1843 1849
imp 1850 89
imp 1851 89
imp 1801 1852
imp 1853 89
imp 1854 89
imp 329 1855
imp 1856 89
imp 1857 89
all 1858
imp 1859 89
imp 1860 89
all 1861
imp 1862 89
imp 1828 104
imp 1863 1864
all 1865
all 1866
all 1867
imp 477 1532
imp 1530 1869
imp 1506 1870
imp 1471 1871
imp 1644 1872
all 1873
all 1874
all 1875
all 1876
all 1877
all 1878
all 1879
+ 256 17
= 1881 127
= 374 127
imp 1883 89
all 1884
imp 1885 89
= 5 0
imp 1886 1887
= 128 263
imp 1889 89
all 1890
imp 1891 89
+ 478 112
= 1893 277
imp 625 369
all 1895
all 1896
imp 1897 661
imp 1898 89
imp 1899 89
imp 329 1900
imp 1901 89
imp 1902 89
all 1903
imp 1904 89
imp 1905 89
all 1906
imp 1907 89
* 59 263
= 1909 17
imp 1910 89
imp 477 1911
imp 1912 89
imp 1913 89
imp 1908 1914
imp 1915 89
imp 1916 89
imp 556 1917
imp 1918 89
imp 1919 89
imp 1894 1920
imp 1921 89
imp 1922 89
all 1923
imp 1924 89
imp 1925 89
all 1926
imp 1927 89
imp 1928 89
all 1929
imp 1930 89
imp 1931 89
all 1932
imp 1933 89
imp 1892 1934
imp 1935 89
imp 1888 1936
imp 1937 89
= 374 411
imp 1939 89
all 1940
imp 1941 89
imp 1942 191
= 412 263
imp 1944 89
all 1945
imp 1946 89
+ 839 112
= 1948 277
= 169 1587
imp 1950 89
all 1951
imp 1952 89
imp 1953 369
all 1954
all 1955
s 645
* 1957 5
s 1958
= 412 1959
imp 1960 89
all 1961
imp 1962 89
* 1 1959
+ 1964 127
= 17 1965
imp 1966 89
all 1967
imp 1968 89
imp 1969 89
imp 1963 1970
imp 1971 89
imp 1972 89
imp 1956 1973
imp 1974 89
imp 1975 89
imp 329 1976
imp 1977 89
imp 1978 89
all 1979
imp 1980 89
imp 1981 89
all 1982
imp 1983 89
imp 1532 89
imp 477 1985
imp 1986 89
imp 1987 89
imp 1984 1988
imp 1989 89
imp 1990 89
imp 556 1991
imp 1992 89
imp 1993 89
imp 1949 1994
imp 1995 89
imp 1996 89
all 1997
imp 1998 89
imp 1999 89
all 2000
imp 2001 89
imp 2002 89
all 2003
imp 2004 89
imp 2005 89
all 2006
imp 2007 89
imp 1947 2008
imp 2009 89
imp 1943 2010
imp 2011 89
s 373
+ 2013 1
= 2014 411
imp 2015 89
all 2016
imp 2017 89
imp 2018 216
= 1948 803
= 169 304
imp 2021 89
all 2022
imp 2023 89
imp 2024 369
all 2025
all 2026
s 529
* 2028 5
s 2029
= 374 2030
imp 2031 89
all 2032
imp 2033 89
* 1 2030
+ 2035 263
= 17 2036
imp 2037 89
all 2038
imp 2039 89
imp 2040 89
imp 2034 2041
imp 2042 89
imp 2043 89
imp 2027 2044
imp 2045 89
imp 2046 89
imp 329 2047
imp 2048 89
imp 2049 89
all 2050
imp 2051 89
imp 2052 89
all 2053
imp 2054 89
+ 263 127
* 59 2056
= 2057 17
imp 2058 89
imp 477 2059
imp 2060 89
imp 2061 89
imp 1984 2062
imp 2063 89
imp 2064 89
imp 2055 2065
imp 2066 89
imp 2067 89
imp 2020 2068
imp 2069 89
imp 2070 89
all 2071
imp 2072 89
imp 2073 89
all 2074
imp 2075 89
imp 2076 89
all 2077
imp 2078 89
imp 2079 89
all 2080
imp 2081 89
imp 1222 2082
imp 2083 89
imp 2019 2084
imp 2085 89
imp 2012 2086
imp 1938 2087
imp 1882 2088
all 2089
all 2090
all 2091
all 2092
all 2093
imp 1424 926
all 2095
all 2096
= 449 17
imp 2098 89
all 2099
imp 2100 89
imp 2101 191
imp 1530 1988
imp 2103 89
imp 2104 89
imp 1506 2105
imp 2106 89
imp 2107 89
imp 1471 2108
imp 2109 89
imp 2110 89
all 2111
imp 2112 89
imp 2113 89
all 2114
imp 2115 89
imp 2116 89
all 2117
imp 2118 89
imp 2119 89
all 2120
imp 2121 89
imp 781 2122
imp 2123 89
imp 2102 2124
imp 2125 89
imp 2126 191
imp 2101 2127
all 2128
all 2129
all 2130
= 412 112
imp 2132 89
all 2133
imp 2134 89
imp 2135 1887
= 113 127
imp 2137 89
all 2138
imp 2139 89
= 274 478
= 374 647
imp 2142 89
all 2143
imp 2144 89
+ 652 263
= 17 2146
imp 2147 89
all 2148
imp 2149 89
imp 2150 89
imp 2145 2151
imp 2152 89
imp 2153 89
imp 1897 2154
imp 2155 89
imp 2156 89
imp 329 2157
imp 2158 89
imp 2159 89
all 2160
imp 2161 89
imp 2162 89
all 2163
imp 2164 89
= 412 1481
imp 2166 89
all 2167
imp 2168 89
+ 1486 127
= 17 2170
imp 2171 89
all 2172
imp 2173 89
imp 2174 89
imp 2169 2175
imp 2176 89
imp 2177 89
imp 1478 2178
imp 2179 89
imp 2180 89
imp 329 2181
imp 2182 89
imp 2183 89
all 2184
imp 2185 89
imp 2186 89
all 2187
imp 2188 89
imp 2189 1914
imp 2190 89
imp 2191 89
imp 2165 2192
imp 2193 89
imp 2194 89
imp 2141 2195
imp 2196 89
imp 2197 89
all 2198
imp 2199 89
imp 2200 89
all 2201
imp 2202 89
imp 2203 89
all 2204
imp 2205 89
imp 2206 89
all 2207
imp 2208 89
imp 2140 2209
imp 2210 89
imp 2136 2211
imp 2212 89
imp 2135 191
imp 2189 1988
imp 2215 89
imp 2216 89
imp 2165 2217
imp 2218 89
imp 2219 89
imp 2141 2220
imp 2221 89
imp 2222 89
all 2223
imp 2224 89
imp 2225 89
all 2226
imp 2227 89
imp 2228 89
all 2229
imp 2230 89
imp 2231 89
all 2232
imp 2233 89
imp 2140 2234
imp 2235 89
imp 2214 2236
imp 2237 89
imp 2238 104
imp 2213 2239
all 2240
all 2241
all 2242
all 2243
imp 180 1657
= 794 127
imp 866 1714
imp 2247 89
imp 2248 89
imp 1684 2249
imp 2250 89
imp 2251 89
imp 2246 2252
imp 2253 89
imp 2254 89
all 2255
imp 2256 89
imp 2257 89
all 2258
imp 2259 89
imp 2260 89
all 2261
imp 2262 89
imp 2263 89
all 2264
imp 2265 89
imp 92 2266
imp 2267 89
imp 2245 2268
imp 2269 89
all 2270
= 412 256
imp 2272 89
all 2273
imp 2274 89
imp 2275 191
= 449 127
imp 2277 89
all 2278
imp 2279 89
+ 450 112
= 2281 478
= 169 529
imp 2283 89
all 2284
imp 2285 89
imp 2286 369
all 2287
all 2288
s 1479
* 2290 5
s 2291
= 412 2292
imp 2293 89
all 2294
imp 2295 89
* 1 2292
+ 2297 127
= 17 2298
imp 2299 89
all 2300
imp 2301 89
imp 2302 89
imp 2296 2303
imp 2304 89
imp 2305 89
imp 2289 2306
imp 2307 89
imp 2308 89
imp 329 2309
imp 2310 89
imp 2311 89
all 2312
imp 2313 89
imp 2314 89
all 2315
imp 2316 89
imp 2317 1988
imp 2318 89
imp 2319 89
imp 2165 2320
imp 2321 89
imp 2322 89
imp 2282 2323
imp 2324 89
imp 2325 89
all 2326
imp 2327 89
imp 2328 89
all 2329
imp 2330 89
imp 2331 89
all 2332
imp 2333 89
imp 2334 89
all 2335
imp 2336 89
imp 2280 2337
imp 2338 89
imp 2276 2339
imp 2340 89
+ 1435 1
= 2342 256
imp 2343 89
all 2344
imp 2345 89
imp 2346 216
= 449 411
imp 2348 89
all 2349
imp 2350 89
= 2281 839
= 374 1959
imp 2353 89
all 2354
imp 2355 89
+ 1964 263
= 17 2357
imp 2358 89
all 2359
imp 2360 89
imp 2361 89
imp 2356 2362
imp 2363 89
imp 2364 89
imp 1956 2365
imp 2366 89
imp 2367 89
imp 329 2368
imp 2369 89
imp 2370 89
all 2371
imp 2372 89
imp 2373 89
all 2374
imp 2375 89
imp 2317 2062
imp 2377 89
imp 2378 89
imp 2376 2379
imp 2380 89
imp 2381 89
imp 2352 2382
imp 2383 89
imp 2384 89
all 2385
imp 2386 89
imp 2387 89
all 2388
imp 2389 89
imp 2390 89
all 2391
imp 2392 89
imp 2393 89
all 2394
imp 2395 89
imp 2351 2396
imp 2397 89
imp 2347 2398
imp 2399 89
imp 2341 2400
imp 2213 2401
all 2402
all 2403
all 2404
all 2405
imp 2126 89
all 2407
imp 2408 89
all 2409
all 2410
* 5 263
s 2412
+ 2413 1
= 2414 355
imp 2415 89
all 2416
imp 2417 89
+ 360 2412
= 127 2419
imp 2420 89
all 2421
imp 2422 89
imp 2423 89
imp 2418 2424
imp 2425 89
imp 349 2426
imp 903 2427
all 2428
all 2429
imp 2430 907
imp 2431 89
imp 2432 89
imp 329 2433
imp 2434 89
imp 2435 89
all 2436
imp 2437 89
imp 2438 89
all 2439
imp 2440 89
all 2441
* 5 478
s 2443
+ 2444 1
= 2445 355
imp 2446 89
all 2447
imp 2448 89
+ 360 2443
= 127 2450
imp 2451 89
all 2452
imp 2453 89
imp 2454 89
imp 2449 2455
imp 2456 89
imp 349 2457
imp 1337 2458
all 2459
all 2460
imp 2461 1413
imp 2462 89
imp 2463 89
imp 329 2464
imp 2465 89
imp 2466 89
all 2467
imp 2468 89
imp 2469 89
all 2470
imp 2471 89
imp 1428 2458
all 2473
all 2474
* 112 263
s 2476
+ 2477 1
= 2478 1437
imp 2479 89
all 2480
imp 2481 89
+ 1442 2476
= 17 2483
imp 2484 89
all 2485
imp 2486 89
imp 2487 89
imp 2482 2488
imp 2489 89
imp 2490 89
imp 2475 2491
imp 2492 89
imp 2493 89
imp 329 2494
imp 2495 89
imp 2496 89
all 2497
imp 2498 89
imp 2499 89
all 2500
imp 2501 89
imp 2472 2502
all 2503
all 2504
all 2505
imp 2472 89
all 2507
imp 2508 89
all 2509
all 2510
+ 112 17
s 2512
+ 2513 1
= 2514 263
imp 2515 89
all 2516
imp 2517 89
= 515 289
imp 2519 89
all 2520
imp 2521 89
+ 478 127
= 2523 831
imp 2522 2524
+ 289 1
= 2526 277
imp 2527 89
all 2528
imp 2529 89
imp 2530 299
imp 2531 89
imp 2525 2532
imp 2533 89
+ 645 1
= 2535 277
imp 2536 89
all 2537
imp 2538 89
imp 2539 310
= 520 284
v n18
= 169 2542
imp 2543 89
all 2544
imp 2545 89
imp 2546 369
all 2547
all 2548
s 314
* 2550 5
s 2551
= 374 2552
imp 2553 89
all 2554
imp 2555 89
* 1 2552
+ 2557 263
= 17 2558
imp 2559 89
all 2560
imp 2561 89
imp 2562 89
imp 2556 2563
imp 2564 89
imp 2565 89
imp 2549 2566
imp 2567 89
imp 2568 89
imp 329 2569
imp 2570 89
imp 2571 89
all 2572
imp 2573 89
imp 2574 89
all 2575
imp 2576 89
imp 591 484
imp 2578 89
imp 2579 89
imp 2577 2580
imp 2581 89
imp 2582 89
imp 2541 2583
imp 2584 89
imp 2585 89
all 2586
imp 2587 89
imp 2588 89
all 2589
imp 2590 89
imp 2591 89
all 2592
imp 2593 89
imp 2594 89
all 2595
imp 2596 89
imp 2522 2597
imp 2598 89
imp 2540 2599
imp 2600 89
= 374 478
imp 2602 89
all 2603
imp 2604 89
imp 2605 513
+ 478 1
= 2607 263
imp 2608 89
all 2609
imp 2610 89
+ 289 112
= 2612 277
= 412 1554
imp 2614 89
all 2615
imp 2616 89
+ 1559 127
= 17 2618
imp 2619 89
all 2620
imp 2621 89
imp 2622 89
imp 2617 2623
imp 2624 89
imp 2625 89
imp 1552 2626
imp 2627 89
imp 2628 89
imp 329 2629
imp 2630 89
imp 2631 89
all 2632
imp 2633 89
imp 2634 89
all 2635
imp 2636 89
imp 2637 597
imp 2638 89
imp 2639 89
imp 556 2640
imp 2641 89
imp 2642 89
imp 2613 2643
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
imp 2654 89
all 2655
imp 2656 89
imp 2611 2657
imp 2658 89
imp 2606 2659
imp 2660 89
* 5 284
s 2662
+ 2663 1
= 2664 355
imp 2665 89
all 2666
imp 2667 89
+ 360 2662
= 127 2669
imp 2670 89
all 2671
imp 2672 89
imp 2673 89
imp 2668 2674
imp 2675 89
imp 349 2676
imp 1475 2677
all 2678
all 2679
imp 2680 2178
imp 2681 89
imp 2682 89
imp 329 2683
imp 2684 89
imp 2685 89
all 2686
imp 2687 89
imp 2688 89
all 2689
imp 2690 89
* 803 282
s 2692
= 7 2693
imp 2694 89
all 2695
imp 2696 89
* 1 2693
+ 2698 5
= 291 2699
imp 2700 89
all 2701
imp 2702 89
imp 2703 89
imp 2697 2704
imp 2705 89
imp 2706 693
imp 2707 89
imp 2708 89
imp 2691 2709
imp 2710 89
imp 2711 89
imp 2661 2712
imp 2713 89
imp 2714 89
imp 2601 2715
imp 2716 89
imp 2717 89
imp 2534 2718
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
imp 2732 89
all 2733
imp 2734 89
imp 2518 2735
imp 2518 89
imp 2737 191
imp 2738 89
imp 2736 2739
imp 2740 89
imp 2741 89
all 2742
imp 2743 89
all 2744
all 2745
all 2746
all 2747
all 2748
all 2749
= 7 273
imp 2751 89
all 2752
imp 2753 89
s 1544
+ 2755 1
= 2756 282
imp 2757 89
all 2758
imp 2759 89
+ 312 1
= 2761 314
imp 2762 89
all 2763
imp 2764 89
+ 284 127
= 2766 679
imp 2765 2767
+ 314 1
= 2769 312
imp 2770 89
all 2771
imp 2772 89
imp 2773 299
imp 2774 89
imp 2768 2775
imp 2776 89
+ 2550 1
= 2778 312
imp 2779 89
all 2780
imp 2781 89
imp 2782 310
+ 413 112
= 2784 375
v n24
= 169 2786
imp 2787 89
all 2788
imp 2789 89
imp 2790 369
all 2791
all 2792
v n22
s 2794
* 2795 5
s 2796
= 374 2797
imp 2798 89
all 2799
imp 2800 89
* 1 2797
+ 2802 263
= 17 2803
imp 2804 89
all 2805
imp 2806 89
imp 2807 89
imp 2801 2808
imp 2809 89
imp 2810 89
imp 2793 2811
imp 2812 89
imp 2813 89
imp 329 2814
imp 2815 89
imp 2816 89
all 2817
imp 2818 89
imp 2819 89
all 2820
imp 2821 89
= 169 2794
imp 2823 89
all 2824
imp 2825 89
imp 2826 369
all 2827
all 2828
v n20
s 2830
* 2831 5
s 2832
= 412 2833
imp 2834 89
all 2835
imp 2836 89
* 1 2833
+ 2838 127
= 17 2839
imp 2840 89
all 2841
imp 2842 89
imp 2843 89
imp 2837 2844
imp 2845 89
imp 2846 89
imp 2829 2847
imp 2848 89
imp 2849 89
imp 329 2850
imp 2851 89
imp 2852 89
all 2853
imp 2854 89
imp 2855 89
all 2856
imp 2857 89
imp 2858 484
imp 2859 89
imp 2860 89
imp 2822 2861
imp 2862 89
imp 2863 89
imp 2785 2864
imp 2865 89
imp 2866 89
all 2867
imp 2868 89
imp 2869 89
all 2870
imp 2871 89
imp 2872 89
all 2873
imp 2874 89
imp 2875 89
all 2876
imp 2877 89
imp 2765 2878
imp 2879 89
imp 2783 2880
imp 2881 89
* 5 375
s 2883
+ 2884 1
= 2885 355
imp 2886 89
all 2887
imp 2888 89
+ 360 2883
= 127 2890
imp 2891 89
all 2892
imp 2893 89
imp 2894 89
imp 2889 2895
imp 2896 89
imp 349 2897
imp 625 2898
all 2899
all 2900
imp 2901 661
imp 2902 89
imp 2903 89
imp 329 2904
imp 2905 89
imp 2906 89
all 2907
imp 2908 89
imp 2909 89
all 2910
imp 2911 89
* 564 413
s 2913
= 7 2914
imp 2915 89
all 2916
imp 2917 89
* 1 2914
+ 2919 5
= 2542 2920
imp 2921 89
all 2922
imp 2923 89
imp 2924 89
imp 2918 2925
imp 2926 89
imp 2927 693
imp 2928 89
imp 2929 89
imp 2912 2930
imp 2931 89
imp 2932 89
imp 621 2933
imp 2934 89
imp 2935 89
imp 2882 2936
imp 2937 89
imp 2938 89
imp 2777 2939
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
imp 2950 89
all 2951
imp 2952 89
imp 2953 89
all 2954
imp 2955 89
imp 2760 2956
imp 2760 89
imp 2958 191
imp 2959 89
imp 2957 2960
imp 2961 89
imp 2962 747
imp 2963 89
imp 2964 89
imp 272 2965
imp 2966 89
imp 2967 89
all 2968
imp 2969 89
imp 2970 89
all 2971
imp 2972 89
imp 2754 2973
all 2974
imp 2975 89
imp 1851 2976
imp 2977 89
imp 2978 89
imp 251 2979
imp 2980 89
imp 2981 89
all 2982
imp 2983 89
imp 2984 89
all 2985
imp 2986 89
s 794
+ 2988 1
= 2989 273
imp 2990 89
all 2991
imp 2992 89
+ 831 1
= 2994 282
imp 2995 89
all 2996
imp 2997 89
+ 277 127
= 2999 289
imp 2998 3000
= 283 831
imp 3002 89
all 3003
imp 3004 89
imp 3005 299
imp 3006 89
imp 3001 3007
imp 3008 89
+ 529 1
= 3010 831
imp 3011 89
all 3012
imp 3013 89
imp 3014 310
+ 291 112
= 3016 312
= 374 416
imp 3018 89
all 3019
imp 3020 89
+ 421 263
= 17 3022
imp 3023 89
all 3024
imp 3025 89
imp 3026 89
imp 3021 3027
imp 3028 89
imp 3029 89
imp 410 3030
imp 3031 89
imp 3032 89
imp 329 3033
imp 3034 89
imp 3035 89
all 3036
imp 3037 89
imp 3038 89
all 3039
imp 3040 89
= 169 413
imp 3042 89
all 3043
imp 3044 89
imp 3045 369
all 3046
all 3047
s 679
* 3049 5
s 3050
= 412 3051
imp 3052 89
all 3053
imp 3054 89
* 1 3051
+ 3056 127
= 17 3057
imp 3058 89
all 3059
imp 3060 89
imp 3061 89
imp 3055 3062
imp 3063 89
imp 3064 89
imp 3048 3065
imp 3066 89
imp 3067 89
imp 329 3068
imp 3069 89
imp 3070 89
all 3071
imp 3072 89
imp 3073 89
all 3074
imp 3075 89
imp 3076 484
imp 3077 89
imp 3078 89
imp 3041 3079
imp 3080 89
imp 3081 89
imp 3017 3082
imp 3083 89
imp 3084 89
all 3085
imp 3086 89
imp 3087 89
all 3088
imp 3089 89
imp 3090 89
all 3091
imp 3092 89
imp 3093 89
all 3094
imp 3095 89
imp 2998 3096
imp 3097 89
imp 3015 3098
imp 3099 89
* 5 312
s 3101
+ 3102 1
= 3103 355
imp 3104 89
all 3105
imp 3106 89
+ 360 3101
= 127 3108
imp 3109 89
all 3110
imp 3111 89
imp 3112 89
imp 3107 3113
imp 3114 89
imp 349 3115
imp 625 3116
all 3117
all 3118
imp 3119 661
imp 3120 89
imp 3121 89
imp 329 3122
imp 3123 89
imp 3124 89
all 3125
imp 3126 89
imp 3127 89
all 3128
imp 3129 89
* 1479 291
s 3131
= 7 3132
imp 3133 89
all 3134
imp 3135 89
* 1 3132
+ 3137 5
= 284 3138
imp 3139 89
all 3140
imp 3141 89
imp 3142 89
imp 3136 3143
imp 3144 89
imp 3145 693
imp 3146 89
imp 3147 89
imp 3130 3148
imp 3149 89
imp 3150 89
imp 621 3151
imp 3152 89
imp 3153 89
imp 3100 3154
imp 3155 89
imp 3156 89
imp 3009 3157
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
imp 3168 89
all 3169
imp 3170 89
imp 3171 89
all 3172
imp 3173 89
imp 2993 3174
imp 2993 89
imp 3176 191
imp 3177 89
imp 3175 3178
imp 3179 89
* 2013 5
s 3181
= 2989 3182
imp 3183 89
all 3184
imp 3185 89
* 1 3182
+ 3187 794
= 17 3188
imp 3189 89
all 3190
imp 3191 89
imp 3192 89
imp 3186 3193
imp 3194 89
= 7 450
imp 3196 89
all 3197
imp 3198 89
imp 3199 2973
all 3200
imp 3201 89
imp 3195 3202
imp 3203 89
imp 3204 89
imp 251 3205
imp 3206 89
imp 3207 89
all 3208
imp 3209 89
imp 3210 89
all 3211
imp 3212 89
imp 3180 3213
imp 2987 3214
all 3215
all 3216
all 3217
all 3218
all 3219
all 3220
all 3221
all 3222
= 7 263
imp 3224 89
all 3225
imp 3226 89
+ 277 112
s 3228
+ 3229 1
= 3230 289
imp 3231 89
all 3232
imp 3233 89
= 294 679
imp 3235 89
all 3236
imp 3237 89
+ 291 127
= 3239 312
imp 3238 3240
+ 679 1
= 3242 284
imp 3243 89
all 3244
imp 3245 89
imp 3246 299
imp 3247 89
imp 3241 3248
imp 3249 89
+ 3049 1
= 3251 284
imp 3252 89
all 3253
imp 3254 89
imp 3255 310
+ 314 112
= 3257 2542
v n23
= 169 3259
imp 3260 89
all 3261
imp 3262 89
imp 3263 369
all 3264
all 3265
s 330
* 3267 5
s 3268
= 374 3269
imp 3270 89
all 3271
imp 3272 89
* 1 3269
+ 3274 263
= 17 3275
imp 3276 89
all 3277
imp 3278 89
imp 3279 89
imp 3273 3280
imp 3281 89
imp 3282 89
imp 3266 3283
imp 3284 89
imp 3285 89
imp 329 3286
imp 3287 89
imp 3288 89
all 3289
imp 3290 89
imp 3291 89
all 3292
imp 3293 89
= 412 378
imp 3295 89
all 3296
imp 3297 89
+ 383 127
= 17 3299
imp 3300 89
all 3301
imp 3302 89
imp 3303 89
imp 3298 3304
imp 3305 89
imp 3306 89
imp 372 3307
imp 3308 89
imp 3309 89
imp 329 3310
imp 3311 89
imp 3312 89
all 3313
imp 3314 89
imp 3315 89
all 3316
imp 3317 89
imp 3318 484
imp 3319 89
imp 3320 89
imp 3294 3321
imp 3322 89
imp 3323 89
imp 3258 3324
imp 3325 89
imp 3326 89
all 3327
imp 3328 89
imp 3329 89
all 3330
imp 3331 89
imp 3332 89
all 3333
imp 3334 89
imp 3335 89
all 3336
imp 3337 89
imp 3238 3338
imp 3339 89
imp 3256 3340
imp 3341 89
* 5 2542
s 3343
+ 3344 1
= 3345 355
imp 3346 89
all 3347
imp 3348 89
+ 360 3343
= 127 3350
imp 3351 89
all 3352
imp 3353 89
imp 3354 89
imp 3349 3355
imp 3356 89
imp 349 3357
imp 625 3358
all 3359
all 3360
imp 3361 661
imp 3362 89
imp 3363 89
imp 329 3364
imp 3365 89
imp 3366 89
all 3367
imp 3368 89
imp 3369 89
all 3370
imp 3371 89
* 304 314
s 3373
= 7 3374
imp 3375 89
all 3376
imp 3377 89
* 1 3374
+ 3379 5
= 413 3380
imp 3381 89
all 3382
imp 3383 89
imp 3384 89
imp 3378 3385
imp 3386 89
imp 3387 693
imp 3388 89
imp 3389 89
imp 3372 3390
imp 3391 89
imp 3392 89
imp 621 3393
imp 3394 89
imp 3395 89
imp 3342 3396
imp 3397 89
imp 3398 89
imp 3250 3399
imp 3400 89
imp 3401 89
all 3402
imp 3403 89
imp 3404 89
all 3405
imp 3406 89
imp 3407 89
all 3408
imp 3409 89
imp 3410 89
all 3411
imp 3412 89
imp 3413 89
all 3414
imp 3415 89
imp 3234 3416
imp 3234 89
imp 3418 191
imp 3419 89
imp 3417 3420
imp 3421 89
imp 3422 747
imp 3423 89
imp 3424 89
imp 272 3425
imp 3426 89
imp 3427 89
all 3428
imp 3429 89
imp 3430 89
all 3431
imp 3432 89
imp 3227 3433
all 3434
imp 3435 89
imp 1333 3436
imp 3437 89
imp 3438 89
imp 251 3439
imp 3440 89
imp 3441 89
all 3442
imp 3443 89
imp 3444 89
all 3445
imp 3446 89
imp 3447 89
all 3448
imp 3449 89
= 7 373
imp 3451 89
all 3452
imp 3453 89
imp 3454 3433
all 3455
imp 3456 89
imp 1782 3457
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
imp 3468 89
all 3469
imp 3470 89
imp 3450 3471
all 3472
s 1893
+ 3474 1
= 3475 831
imp 3476 89
all 3477
imp 3478 89
+ 291 1
= 3480 312
imp 3481 89
all 3482
imp 3483 89
+ 282 127
= 3485 284
imp 3484 3486
= 2761 291
imp 3488 89
all 3489
imp 3490 89
imp 3491 299
imp 3492 89
imp 3487 3493
imp 3494 89
+ 564 1
= 3496 291
imp 3497 89
all 3498
imp 3499 89
imp 3500 310
+ 679 112
= 3502 413
= 374 2833
imp 3504 89
all 3505
imp 3506 89
+ 2838 263
= 17 3508
imp 3509 89
all 3510
imp 3511 89
imp 3512 89
imp 3507 3513
imp 3514 89
imp 3515 89
imp 2829 3516
imp 3517 89
imp 3518 89
imp 329 3519
imp 3520 89
imp 3521 89
all 3522
imp 3523 89
imp 3524 89
all 3525
imp 3526 89
= 169 2830
imp 3528 89
all 3529
imp 3530 89
imp 3531 369
all 3532
all 3533
s 2542
* 3535 5
s 3536
= 412 3537
imp 3538 89
all 3539
imp 3540 89
* 1 3537
+ 3542 127
= 17 3543
imp 3544 89
all 3545
imp 3546 89
imp 3547 89
imp 3541 3548
imp 3549 89
imp 3550 89
imp 3534 3551
imp 3552 89
imp 3553 89
imp 329 3554
imp 3555 89
imp 3556 89
all 3557
imp 3558 89
imp 3559 89
all 3560
imp 3561 89
imp 3562 484
imp 3563 89
imp 3564 89
imp 3527 3565
imp 3566 89
imp 3567 89
imp 3503 3568
imp 3569 89
imp 3570 89
all 3571
imp 3572 89
imp 3573 89
all 3574
imp 3575 89
imp 3576 89
all 3577
imp 3578 89
imp 3579 89
all 3580
imp 3581 89
imp 3484 3582
imp 3583 89
imp 3501 3584
imp 3585 89
* 5 413
s 3587
+ 3588 1
= 3589 355
imp 3590 89
all 3591
imp 3592 89
+ 360 3587
= 127 3594
imp 3595 89
all 3596
imp 3597 89
imp 3598 89
imp 3593 3599
imp 3600 89
imp 349 3601
imp 625 3602
all 3603
all 3604
imp 3605 661
imp 3606 89
imp 3607 89
imp 329 3608
imp 3609 89
imp 3610 89
all 3611
imp 3612 89
imp 3613 89
all 3614
imp 3615 89
* 1587 679
s 3617
= 7 3618
imp 3619 89
all 3620
imp 3621 89
* 1 3618
+ 3623 5
= 314 3624
imp 3625 89
all 3626
imp 3627 89
imp 3628 89
imp 3622 3629
imp 3630 89
imp 3631 693
imp 3632 89
imp 3633 89
imp 3616 3634
imp 3635 89
imp 3636 89
imp 621 3637
imp 3638 89
imp 3639 89
imp 3586 3640
imp 3641 89
imp 3642 89
imp 3495 3643
imp 3644 89
imp 3645 89
all 3646
imp 3647 89
imp 3648 89
all 3649
imp 3650 89
imp 3651 89
all 3652
imp 3653 89
imp 3654 89
all 3655
imp 3656 89
imp 3657 89
all 3658
imp 3659 89
imp 3479 3660
imp 3479 89
imp 3662 191
imp 3663 89
imp 3661 3664
imp 3665 89
imp 3666 747
imp 3667 89
imp 3668 89
imp 272 3669
imp 3670 89
imp 3671 89
all 3672
imp 3673 89
imp 3674 89
all 3675
imp 3676 89
imp 255 3677
all 3678
imp 3679 89
imp 1755 3680
imp 3681 89
imp 3682 89
imp 251 3683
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
ind 3450
hyp
spec 3692 0 3696
= 276 831
imp 3698 89
all 3699
imp 3700 89
= 283 312
imp 3702 89
all 3703
imp 3704 89
= 290 284
imp 3705 3706
= 2761 282
imp 3708 89
all 3709
imp 3710 89
imp 3711 299
imp 3712 89
imp 3707 3713
imp 3714 89
= 3496 282
imp 3716 89
all 3717
imp 3718 89
imp 3719 310
= 313 413
imp 3527 487
imp 3722 89
imp 3723 89
imp 3721 3724
imp 3725 89
imp 3726 89
all 3727
imp 3728 89
imp 3729 89
all 3730
imp 3731 89
imp 3732 89
all 3733
imp 3734 89
imp 3735 89
all 3736
imp 3737 89
imp 3705 3738
imp 3739 89
imp 3720 3740
imp 3741 89
* 529 679
s 3743
= 7 3744
imp 3745 89
all 3746
imp 3747 89
* 1 3744
+ 3749 5
= 314 3750
imp 3751 89
all 3752
imp 3753 89
imp 3754 89
imp 3748 3755
imp 3756 89
imp 3757 693
imp 3758 89
imp 3759 89
imp 3616 3760
imp 3761 89
imp 3762 89
imp 621 3763
imp 3764 89
imp 3765 89
imp 3742 3766
imp 3767 89
imp 3768 89
imp 3715 3769
imp 3770 89
imp 3771 89
all 3772
imp 3773 89
imp 3774 89
all 3775
imp 3776 89
imp 3777 89
all 3778
imp 3779 89
imp 3780 89
all 3781
imp 3782 89
imp 3783 89
all 3784
imp 3785 89
imp 3701 3786
imp 3701 89
imp 3788 191
imp 3789 89
imp 3787 3790
imp 3791 89
imp 3792 747
imp 3793 89
imp 3794 89
imp 272 3795
imp 3796 89
imp 3797 89
all 3798
imp 3799 89
imp 3800 89
all 3801
imp 3802 89
imp 255 3803
all 3804
imp 3805 89
imp 251 3806
imp 3807 89
imp 3808 89
imp 251 3809
imp 3810 89
imp 3811 89
all 3812
imp 3813 89
imp 3814 89
all 3815
imp 3816 89
= 276 289
imp 3818 89
all 3819
imp 3820 89
= 283 679
imp 3822 89
all 3823
imp 3824 89
= 290 312
imp 3825 3826
= 3242 282
imp 3828 89
all 3829
imp 3830 89
imp 3831 299
imp 3832 89
imp 3827 3833
imp 3834 89
= 3251 282
imp 3836 89
all 3837
imp 3838 89
imp 3839 310
= 313 2542
imp 3294 487
imp 3842 89
imp 3843 89
imp 3841 3844
imp 3845 89
imp 3846 89
all 3847
imp 3848 89
imp 3849 89
all 3850
imp 3851 89
imp 3852 89
all 3853
imp 3854 89
imp 3855 89
all 3856
imp 3857 89
imp 3825 3858
imp 3859 89
imp 3840 3860
imp 3861 89
* 529 314
s 3863
= 7 3864
imp 3865 89
all 3866
imp 3867 89
* 1 3864
+ 3869 5
= 413 3870
imp 3871 89
all 3872
imp 3873 89
imp 3874 89
imp 3868 3875
imp 3876 89
imp 3877 693
imp 3878 89
imp 3879 89
imp 672 3880
imp 3881 89
imp 3882 89
imp 621 3883
imp 3884 89
imp 3885 89
imp 3862 3886
imp 3887 89
imp 3888 89
imp 3835 3889
imp 3890 89
imp 3891 89
all 3892
imp 3893 89
imp 3894 89
all 3895
imp 3896 89
imp 3897 89
all 3898
imp 3899 89
imp 3900 89
all 3901
imp 3902 89
imp 3903 89
all 3904
imp 3905 89
imp 3821 3906
imp 3821 89
imp 3908 191
imp 3909 89
imp 3907 3910
imp 3911 89
imp 3912 747
imp 3913 89
imp 3914 89
imp 272 3915
imp 3916 89
imp 3917 89
all 3918
imp 3919 89
imp 3920 89
all 3921
imp 3922 89
imp 255 3923
all 3924
imp 3925 89
imp 251 3926
imp 3927 89
imp 3928 89
imp 251 3929
imp 3930 89
imp 3931 89
all 3932
imp 3933 89
imp 3934 89
all 3935
imp 3936 89
all 3937
* 529 413
s 3939
= 7 3940
imp 3941 89
all 3942
imp 3943 89
* 1 3940
+ 3945 5
= 2542 3946
imp 3947 89
all 3948
imp 3949 89
imp 3950 89
imp 3944 3951
imp 3952 89
imp 3953 693
imp 3954 89
imp 3955 89
imp 672 3956
imp 3957 89
imp 3958 89
imp 621 3959
imp 3960 89
imp 3961 89
imp 508 3962
imp 3963 89
imp 3964 89
imp 303 3965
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
imp 281 3982
imp 3983 726
imp 3984 89
imp 3985 747
imp 3986 89
imp 3987 89
imp 272 3988
imp 3989 89
imp 3990 89
all 3991
imp 3992 89
imp 3993 89
all 3994
imp 3995 89
imp 255 3996
all 3997
imp 3998 89
imp 251 3999
imp 4000 89
imp 4001 89
imp 251 4002
imp 4003 89
imp 4004 89
all 4005
imp 4006 89
imp 4007 89
all 4008
imp 4009 89
all 4010
all 4011
= 375 681
imp 4013 89
all 4014
imp 4015 89
imp 4016 89
imp 678 4017
imp 4018 89
imp 4019 693
imp 4020 89
imp 4021 89
imp 672 4022
imp 4023 89
imp 4024 89
imp 621 4025
imp 4026 89
imp 4027 89
imp 508 4028
imp 4029 89
imp 4030 89
imp 303 4031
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
imp 4045 89
all 4046
imp 4047 89
imp 281 4048
imp 4049 726
imp 4050 89
imp 4051 747
imp 4052 89
imp 4053 89
imp 272 4054
imp 4055 89
imp 4056 89
all 4057
imp 4058 89
imp 4059 89
all 4060
imp 4061 89
imp 255 4062
all 4063
imp 4064 89
imp 251 4065
imp 4066 89
imp 4067 89
imp 251 4068
imp 4069 89
imp 4070 89
all 4071
imp 4072 89
imp 4073 89
all 4074
imp 4075 89
all 4076
all 4077
all 4078
spec 776 127 3696
spec 4079 112 4080
spec 4012 17 4081
spec 3938 5 4082
spec 3817 1 4083
mp 772 3697 4084
intro 4085
mp 3694 3695 4086
= 449 3182
imp 4088 89
all 4089
imp 4090 89
+ 3187 112
= 17 4092
imp 4093 89
all 4094
imp 4095 89
imp 4096 89
imp 4091 4097
imp 4098 89
imp 4099 3202
imp 4100 89
imp 4101 89
imp 251 4102
imp 4103 89
imp 4104 89
all 4105
imp 4106 89
imp 4107 89
all 4108
imp 4109 89
imp 4110 89
all 4111
imp 4112 89
imp 3180 89
all 4114
+ 263 17
s 4116
+ 4117 1
= 4118 478
imp 4119 89
all 4120
imp 4121 89
= 2526 291
imp 4123 89
all 4124
imp 4125 89
+ 831 127
= 4127 282
imp 4126 4128
= 3480 289
imp 4130 89
all 4131
imp 4132 89
imp 4133 299
imp 4134 89
imp 4129 4135
imp 4136 89
+ 1587 1
= 4138 289
imp 4139 89
all 4140
imp 4141 89
imp 4142 310
+ 284 112
= 4144 679
= 374 3537
imp 4146 89
all 4147
imp 4148 89
+ 3542 263
= 17 4150
imp 4151 89
all 4152
imp 4153 89
imp 4154 89
imp 4149 4155
imp 4156 89
imp 4157 89
imp 3534 4158
imp 4159 89
imp 4160 89
imp 329 4161
imp 4162 89
imp 4163 89
all 4164
imp 4165 89
imp 4166 89
all 4167
imp 4168 89
= 412 2552
imp 4170 89
all 4171
imp 4172 89
+ 2557 127
= 17 4174
imp 4175 89
all 4176
imp 4177 89
imp 4178 89
imp 4173 4179
imp 4180 89
imp 4181 89
imp 2549 4182
imp 4183 89
imp 4184 89
imp 329 4185
imp 4186 89
imp 4187 89
all 4188
imp 4189 89
imp 4190 89
all 4191
imp 4192 89
imp 4193 484
imp 4194 89
imp 4195 89
imp 4169 4196
imp 4197 89
imp 4198 89
imp 4145 4199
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
imp 4126 4213
imp 4214 89
imp 4143 4215
imp 4216 89
* 5 679
s 4218
+ 4219 1
= 4220 355
imp 4221 89
all 4222
imp 4223 89
+ 360 4218
= 127 4225
imp 4226 89
all 4227
imp 4228 89
imp 4229 89
imp 4224 4230
imp 4231 89
imp 349 4232
imp 1475 4233
all 4234
all 4235
imp 4236 2178
imp 4237 89
imp 4238 89
imp 329 4239
imp 4240 89
imp 4241 89
all 4242
imp 4243 89
imp 4244 89
all 4245
imp 4246 89
* 645 284
s 4248
= 7 4249
imp 4250 89
all 4251
imp 4252 89
* 1 4249
+ 4254 5
= 312 4255
imp 4256 89
all 4257
imp 4258 89
imp 4259 89
imp 4253 4260
imp 4261 89
imp 4262 693
imp 4263 89
imp 4264 89
imp 4247 4265
imp 4266 89
imp 4267 89
imp 2661 4268
imp 4269 89
imp 4270 89
imp 4217 4271
imp 4272 89
imp 4273 89
imp 4137 4274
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
imp 4122 4291
imp 4122 89
imp 4293 191
imp 4294 89
imp 4292 4295
imp 4296 89
imp 4297 89
all 4298
imp 4299 89
= 2514 277
imp 4301 89
all 4302
imp 4303 89
= 515 284
imp 4305 89
all 4306
imp 4307 89
= 2523 291
imp 4308 4309
= 294 277
imp 4311 89
all 4312
imp 4313 89
imp 4314 299
imp 4315 89
imp 4310 4316
imp 4317 89
= 305 277
imp 4319 89
all 4320
imp 4321 89
imp 4322 310
= 520 314
imp 403 2580
imp 4325 89
imp 4326 89
imp 4324 4327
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
imp 4308 4341
imp 4342 89
imp 4323 4343
imp 4344 89
imp 1475 641
all 4346
all 4347
imp 4348 2178
imp 4349 89
imp 4350 89
imp 329 4351
imp 4352 89
imp 4353 89
all 4354
imp 4355 89
imp 4356 89
all 4357
imp 4358 89
* 803 312
s 4360
= 7 4361
imp 4362 89
all 4363
imp 4364 89
* 1 4361
+ 4366 5
= 679 4367
imp 4368 89
all 4369
imp 4370 89
imp 4371 89
imp 4365 4372
imp 4373 89
imp 4374 693
imp 4375 89
imp 4376 89
imp 4359 4377
imp 4378 89
imp 4379 89
imp 2661 4380
imp 4381 89
imp 4382 89
imp 4345 4383
imp 4384 89
imp 4385 89
imp 4318 4386
imp 4387 89
imp 4388 89
all 4389
imp 4390 89
imp 4391 89
all 4392
imp 4393 89
imp 4394 89
all 4395
imp 4396 89
imp 4397 89
all 4398
imp 4399 89
imp 4400 89
all 4401
imp 4402 89
imp 4304 4403
imp 4304 89
imp 4405 191
imp 4406 89
imp 4404 4407
imp 4408 89
imp 4409 89
all 4410
imp 4411 89
all 4412
= 2514 831
imp 4414 89
all 4415
imp 4416 89
= 515 312
imp 4418 89
all 4419
imp 4420 89
= 2523 284
imp 4421 4422
= 2761 277
imp 4424 89
all 4425
imp 4426 89
imp 4427 299
imp 4428 89
imp 4423 4429
imp 4430 89
= 3496 277
imp 4432 89
all 4433
imp 4434 89
imp 4435 310
= 520 413
imp 3527 2580
imp 4438 89
imp 4439 89
imp 4437 4440
imp 4441 89
imp 4442 89
all 4443
imp 4444 89
imp 4445 89
all 4446
imp 4447 89
imp 4448 89
all 4449
imp 4450 89
imp 4451 89
all 4452
imp 4453 89
imp 4421 4454
imp 4455 89
imp 4436 4456
imp 4457 89
* 803 679
s 4459
= 7 4460
imp 4461 89
all 4462
imp 4463 89
* 1 4460
+ 4465 5
= 314 4466
imp 4467 89
all 4468
imp 4469 89
imp 4470 89
imp 4464 4471
imp 4472 89
imp 4473 693
imp 4474 89
imp 4475 89
imp 2691 4476
imp 4477 89
imp 4478 89
imp 2661 4479
imp 4480 89
imp 4481 89
imp 4458 4482
imp 4483 89
imp 4484 89
imp 4431 4485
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
imp 4499 89
all 4500
imp 4501 89
imp 4417 4502
imp 4417 89
imp 4504 191
imp 4505 89
imp 4503 4506
imp 4507 89
imp 4508 89
all 4509
imp 4510 89
all 4511
all 4512
* 803 314
s 4514
= 7 4515
imp 4516 89
all 4517
imp 4518 89
* 1 4515
+ 4520 5
= 413 4521
imp 4522 89
all 4523
imp 4524 89
imp 4525 89
imp 4519 4526
imp 4527 89
imp 4528 693
imp 4529 89
imp 4530 89
imp 2691 4531
imp 4532 89
imp 4533 89
imp 2661 4534
imp 4535 89
imp 4536 89
imp 2601 4537
imp 4538 89
imp 4539 89
imp 2534 4540
imp 4541 89
imp 4542 89
all 4543
imp 4544 89
imp 4545 89
all 4546
imp 4547 89
imp 4548 89
all 4549
imp 4550 89
imp 4551 89
all 4552
imp 4553 89
imp 4554 89
all 4555
imp 4556 89
imp 2518 4557
imp 4558 2739
imp 4559 89
imp 4560 89
all 4561
imp 4562 89
all 4563
all 4564
all 4565
= 2542 2699
imp 4567 89
all 4568
imp 4569 89
imp 4570 89
imp 2697 4571
imp 4572 89
imp 4573 693
imp 4574 89
imp 4575 89
imp 2691 4576
imp 4577 89
imp 4578 89
imp 2661 4579
imp 4580 89
imp 4581 89
imp 2601 4582
imp 4583 89
imp 4584 89
imp 2534 4585
imp 4586 89
imp 4587 89
all 4588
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
imp 2518 4602
imp 4603 2739
imp 4604 89
imp 4605 89
all 4606
imp 4607 89
all 4608
all 4609
all 4610
all 4611
spec 2749 273 3696
spec 4612 263 4613
spec 4566 127 4614
spec 4513 112 4615
spec 4413 17 4616
spec 4300 5 4617
s 450
* 4619 5
s 4620
= 449 4621
imp 4622 89
all 4623
imp 4624 89
* 1 4621
+ 4626 112
= 17 4627
imp 4628 89
all 4629
imp 4630 89
imp 4631 89
imp 4625 4632
imp 4633 89
= 7 839
imp 4635 89
all 4636
imp 4637 89
s 2612
+ 4639 1
= 4640 291
imp 4641 89
all 4642
imp 4643 89
= 3242 413
imp 4645 89
all 4646
imp 4647 89
+ 312 127
= 4649 314
imp 4648 4650
+ 413 1
= 4652 679
imp 4653 89
all 4654
imp 4655 89
imp 4656 299
imp 4657 89
imp 4651 4658
imp 4659 89
+ 414 1
= 4661 679
imp 4662 89
all 4663
imp 4664 89
imp 4665 310
+ 2542 112
= 4667 2830
v n25
= 169 4669
imp 4670 89
all 4671
imp 4672 89
imp 4673 369
all 4674
all 4675
s 3259
* 4677 5
s 4678
= 374 4679
imp 4680 89
all 4681
imp 4682 89
* 1 4679
+ 4684 263
= 17 4685
imp 4686 89
all 4687
imp 4688 89
imp 4689 89
imp 4683 4690
imp 4691 89
imp 4692 89
imp 4676 4693
imp 4694 89
imp 4695 89
imp 329 4696
imp 4697 89
imp 4698 89
all 4699
imp 4700 89
imp 4701 89
all 4702
imp 4703 89
= 412 3269
imp 4705 89
all 4706
imp 4707 89
+ 3274 127
= 17 4709
imp 4710 89
all 4711
imp 4712 89
imp 4713 89
imp 4708 4714
imp 4715 89
imp 4716 89
imp 3266 4717
imp 4718 89
imp 4719 89
imp 329 4720
imp 4721 89
imp 4722 89
all 4723
imp 4724 89
imp 4725 89
all 4726
imp 4727 89
imp 4728 484
imp 4729 89
imp 4730 89
imp 4704 4731
imp 4732 89
imp 4733 89
imp 4668 4734
imp 4735 89
imp 4736 89
all 4737
imp 4738 89
imp 4739 89
all 4740
imp 4741 89
imp 4742 89
all 4743
imp 4744 89
imp 4745 89
all 4746
imp 4747 89
imp 4648 4748
imp 4749 89
imp 4666 4750
imp 4751 89
* 5 2830
s 4753
+ 4754 1
= 4755 355
imp 4756 89
all 4757
imp 4758 89
+ 360 4753
= 127 4760
imp 4761 89
all 4762
imp 4763 89
imp 4764 89
imp 4759 4765
imp 4766 89
imp 349 4767
imp 625 4768
all 4769
all 4770
imp 4771 661
imp 4772 89
imp 4773 89
imp 329 4774
imp 4775 89
imp 4776 89
all 4777
imp 4778 89
imp 4779 89
all 4780
imp 4781 89
* 3049 2542
s 4783
= 7 4784
imp 4785 89
all 4786
imp 4787 89
* 1 4784
+ 4789 5
= 375 4790
imp 4791 89
all 4792
imp 4793 89
imp 4794 89
imp 4788 4795
imp 4796 89
imp 4797 693
imp 4798 89
imp 4799 89
imp 4782 4800
imp 4801 89
imp 4802 89
imp 621 4803
imp 4804 89
imp 4805 89
imp 4752 4806
imp 4807 89
imp 4808 89
imp 4660 4809
imp 4810 89
imp 4811 89
all 4812
imp 4813 89
imp 4814 89
all 4815
imp 4816 89
imp 4817 89
all 4818
imp 4819 89
imp 4820 89
all 4821
imp 4822 89
imp 4823 89
all 4824
imp 4825 89
imp 4644 4826
imp 4644 89
imp 4828 191
imp 4829 89
imp 4827 4830
imp 4831 89
imp 4832 747
imp 4833 89
imp 4834 89
imp 272 4835
imp 4836 89
imp 4837 89
all 4838
imp 4839 89
imp 4840 89
all 4841
imp 4842 89
imp 4638 4843
all 4844
imp 4845 89
imp 4634 4846
imp 4847 89
imp 4848 89
imp 251 4849
imp 4850 89
imp 4851 89
all 4852
imp 4853 89
imp 4854 89
all 4855
imp 4856 89
imp 4857 89
all 4858
imp 4859 89
spec 4858 8 3696
= 374 452
imp 4862 89
all 4863
imp 4864 89
+ 457 263
= 17 4866
imp 4867 89
all 4868
imp 4869 89
imp 4870 89
imp 4865 4871
imp 4872 89
= 7 478
imp 4874 89
all 4875
imp 4876 89
imp 4877 4843
all 4878
imp 4879 89
imp 4873 4880
imp 4881 89
imp 4882 89
imp 251 4883
imp 4884 89
imp 4885 89
all 4886
imp 4887 89
imp 4888 89
all 4889
imp 4890 89
s 2056
+ 4892 1
= 4893 478
imp 4894 89
all 4895
imp 4896 89
= 374 831
imp 4898 89
all 4899
imp 4900 89
imp 4901 513
= 2994 263
imp 4903 89
all 4904
imp 4905 89
= 3016 277
imp 3076 597
imp 4908 89
imp 4909 89
imp 556 4910
imp 4911 89
imp 4912 89
imp 4907 4913
imp 4914 89
imp 4915 89
all 4916
imp 4917 89
imp 4918 89
all 4919
imp 4920 89
imp 4921 89
all 4922
imp 4923 89
imp 4924 89
all 4925
imp 4926 89
imp 4906 4927
imp 4928 89
imp 4902 4929
imp 4930 89
imp 525 4233
all 4932
all 4933
= 412 531
imp 4935 89
all 4936
imp 4937 89
+ 536 127
= 17 4939
imp 4940 89
all 4941
imp 4942 89
imp 4943 89
imp 4938 4944
imp 4945 89
imp 4946 89
imp 4934 4947
imp 4948 89
imp 4949 89
imp 329 4950
imp 4951 89
imp 4952 89
all 4953
imp 4954 89
imp 4955 89
all 4956
imp 4957 89
imp 4958 4265
imp 4959 89
imp 4960 89
imp 4931 4961
imp 4962 89
imp 4963 89
imp 4217 4964
imp 4965 89
imp 4966 89
imp 4137 4967
imp 4968 89
imp 4969 89
all 4970
imp 4971 89
imp 4972 89
all 4973
imp 4974 89
imp 4975 89
all 4976
imp 4977 89
imp 4978 89
all 4979
imp 4980 89
imp 4981 89
all 4982
imp 4983 89
imp 4897 4984
imp 4897 89
imp 4986 191
imp 4987 89
imp 4985 4988
imp 4989 89
s 1470
+ 4991 1
= 4992 4621
imp 4993 89
all 4994
imp 4995 89
+ 4626 1470
= 17 4997
imp 4998 89
all 4999
imp 5000 89
imp 5001 89
imp 4996 5002
imp 5003 89
imp 5004 4846
imp 5005 89
imp 5006 89
imp 251 5007
imp 5008 89
imp 5009 89
all 5010
imp 5011 89
imp 5012 89
all 5013
imp 5014 89
imp 4990 5015
imp 4891 5016
= 7 277
imp 5018 89
all 5019
imp 5020 89
s 520
+ 5022 1
= 5023 284
imp 5024 89
all 5025
imp 5026 89
= 2769 2542
imp 5028 89
all 5029
imp 5030 89
+ 679 127
= 5032 413
imp 5031 5033
+ 2542 1
= 5035 314
imp 5036 89
all 5037
imp 5038 89
imp 5039 299
imp 5040 89
imp 5034 5041
imp 5042 89
+ 3535 1
= 5044 314
imp 5045 89
all 5046
imp 5047 89
imp 5048 310
+ 375 112
= 5050 330
v n26
= 169 5052
imp 5053 89
all 5054
imp 5055 89
imp 5056 369
all 5057
all 5058
s 2786
* 5060 5
s 5061
= 374 5062
imp 5063 89
all 5064
imp 5065 89
* 1 5062
+ 5067 263
= 17 5068
imp 5069 89
all 5070
imp 5071 89
imp 5072 89
imp 5066 5073
imp 5074 89
imp 5075 89
imp 5059 5076
imp 5077 89
imp 5078 89
imp 329 5079
imp 5080 89
imp 5081 89
all 5082
imp 5083 89
imp 5084 89
all 5085
imp 5086 89
= 412 2797
imp 5088 89
all 5089
imp 5090 89
+ 2802 127
= 17 5092
imp 5093 89
all 5094
imp 5095 89
imp 5096 89
imp 5091 5097
imp 5098 89
imp 5099 89
imp 2793 5100
imp 5101 89
imp 5102 89
imp 329 5103
imp 5104 89
imp 5105 89
all 5106
imp 5107 89
imp 5108 89
all 5109
imp 5110 89
imp 5111 484
imp 5112 89
imp 5113 89
imp 5087 5114
imp 5115 89
imp 5116 89
imp 5051 5117
imp 5118 89
imp 5119 89
all 5120
imp 5121 89
imp 5122 89
all 5123
imp 5124 89
imp 5125 89
all 5126
imp 5127 89
imp 5128 89
all 5129
imp 5130 89
imp 5031 5131
imp 5132 89
imp 5049 5133
imp 5134 89
* 5 330
s 5136
+ 5137 1
= 5138 355
imp 5139 89
all 5140
imp 5141 89
+ 360 5136
= 127 5143
imp 5144 89
all 5145
imp 5146 89
imp 5147 89
imp 5142 5148
imp 5149 89
imp 349 5150
imp 625 5151
all 5152
all 5153
imp 5154 661
imp 5155 89
imp 5156 89
imp 329 5157
imp 5158 89
imp 5159 89
all 5160
imp 5161 89
imp 5162 89
all 5163
imp 5164 89
* 2550 375
s 5166
= 7 5167
imp 5168 89
all 5169
imp 5170 89
* 1 5167
+ 5172 5
= 2830 5173
imp 5174 89
all 5175
imp 5176 89
imp 5177 89
imp 5171 5178
imp 5179 89
imp 5180 693
imp 5181 89
imp 5182 89
imp 5165 5183
imp 5184 89
imp 5185 89
imp 621 5186
imp 5187 89
imp 5188 89
imp 5135 5189
imp 5190 89
imp 5191 89
imp 5043 5192
imp 5193 89
imp 5194 89
all 5195
imp 5196 89
imp 5197 89
all 5198
imp 5199 89
imp 5200 89
all 5201
imp 5202 89
imp 5203 89
all 5204
imp 5205 89
imp 5206 89
all 5207
imp 5208 89
imp 5027 5209
imp 5027 89
imp 5211 191
imp 5212 89
imp 5210 5213
imp 5214 89
imp 5215 747
imp 5216 89
imp 5217 89
imp 272 5218
imp 5219 89
imp 5220 89
all 5221
imp 5222 89
imp 5223 89
all 5224
imp 5225 89
imp 5021 5226
all 5227
imp 5228 89
imp 854 5229
imp 5230 89
imp 5231 89
imp 251 5232
imp 5233 89
imp 5234 89
all 5235
imp 5236 89
imp 5237 89
all 5238
imp 5239 89
+ 273 263
s 5241
+ 5242 1
= 5243 277
imp 5244 89
all 5245
imp 5246 89
= 374 289
imp 5248 89
all 5249
imp 5250 89
imp 5251 513
= 2526 263
imp 5253 89
all 5254
imp 5255 89
= 4144 277
imp 4193 597
imp 5258 89
imp 5259 89
imp 556 5260
imp 5261 89
imp 5262 89
imp 5257 5263
imp 5264 89
imp 5265 89
all 5266
imp 5267 89
imp 5268 89
all 5269
imp 5270 89
imp 5271 89
all 5272
imp 5273 89
imp 5274 89
all 5275
imp 5276 89
imp 5256 5277
imp 5278 89
imp 5252 5279
imp 5280 89
imp 1583 641
all 5282
all 5283
imp 5284 1603
imp 5285 89
imp 5286 89
imp 329 5287
imp 5288 89
imp 5289 89
all 5290
imp 5291 89
imp 5292 89
all 5293
imp 5294 89
imp 5295 696
imp 5296 89
imp 5297 89
imp 5281 5298
imp 5299 89
imp 5300 89
imp 508 5301
imp 5302 89
imp 5303 89
imp 303 5304
imp 5305 89
imp 5306 89
all 5307
imp 5308 89
imp 5309 89
all 5310
imp 5311 89
imp 5312 89
all 5313
imp 5314 89
imp 5315 89
all 5316
imp 5317 89
imp 5318 89
all 5319
imp 5320 89
imp 5247 5321
imp 5247 89
imp 5323 191
imp 5324 89
imp 5322 5325
imp 5326 89
s 839
* 5328 5
s 5329
= 2989 5330
imp 5331 89
all 5332
imp 5333 89
* 1 5330
+ 5335 794
= 17 5336
imp 5337 89
all 5338
imp 5339 89
imp 5340 89
imp 5334 5341
imp 5342 89
= 7 803
imp 5344 89
all 5345
imp 5346 89
imp 5347 5226
all 5348
imp 5349 89
imp 5343 5350
imp 5351 89
imp 5352 89
imp 251 5353
imp 5354 89
imp 5355 89
all 5356
imp 5357 89
imp 5358 89
all 5359
imp 5360 89
imp 5327 5361
imp 5240 5362
all 5363
s 3016
+ 5365 1
= 5366 312
imp 5367 89
all 5368
imp 5369 89
= 4652 375
imp 5371 89
all 5372
imp 5373 89
+ 314 127
= 5375 2542
imp 5374 5376
+ 375 1
= 5378 413
imp 5379 89
all 5380
imp 5381 89
imp 5382 299
imp 5383 89
imp 5377 5384
imp 5385 89
+ 376 1
= 5387 413
imp 5388 89
all 5389
imp 5390 89
imp 5391 310
+ 2830 112
= 5393 2794
v n27
= 169 5395
imp 5396 89
all 5397
imp 5398 89
imp 5399 369
all 5400
all 5401
s 4669
* 5403 5
s 5404
= 374 5405
imp 5406 89
all 5407
imp 5408 89
* 1 5405
+ 5410 263
= 17 5411
imp 5412 89
all 5413
imp 5414 89
imp 5415 89
imp 5409 5416
imp 5417 89
imp 5418 89
imp 5402 5419
imp 5420 89
imp 5421 89
imp 329 5422
imp 5423 89
imp 5424 89
all 5425
imp 5426 89
imp 5427 89
all 5428
imp 5429 89
= 412 4679
imp 5431 89
all 5432
imp 5433 89
+ 4684 127
= 17 5435
imp 5436 89
all 5437
imp 5438 89
imp 5439 89
imp 5434 5440
imp 5441 89
imp 5442 89
imp 4676 5443
imp 5444 89
imp 5445 89
imp 329 5446
imp 5447 89
imp 5448 89
all 5449
imp 5450 89
imp 5451 89
all 5452
imp 5453 89
imp 5454 484
imp 5455 89
imp 5456 89
imp 5430 5457
imp 5458 89
imp 5459 89
imp 5394 5460
imp 5461 89
imp 5462 89
all 5463
imp 5464 89
imp 5465 89
all 5466
imp 5467 89
imp 5468 89
all 5469
imp 5470 89
imp 5471 89
all 5472
imp 5473 89
imp 5374 5474
imp 5475 89
imp 5392 5476
imp 5477 89
* 5 2794
s 5479
+ 5480 1
= 5481 355
imp 5482 89
all 5483
imp 5484 89
+ 360 5479
= 127 5486
imp 5487 89
all 5488
imp 5489 89
imp 5490 89
imp 5485 5491
imp 5492 89
imp 349 5493
imp 625 5494
all 5495
all 5496
imp 5497 661
imp 5498 89
imp 5499 89
imp 329 5500
imp 5501 89
imp 5502 89
all 5503
imp 5504 89
imp 5505 89
all 5506
imp 5507 89
* 414 2830
s 5509
= 7 5510
imp 5511 89
all 5512
imp 5513 89
* 1 5510
+ 5515 5
= 330 5516
imp 5517 89
all 5518
imp 5519 89
imp 5520 89
imp 5514 5521
imp 5522 89
imp 5523 693
imp 5524 89
imp 5525 89
imp 5508 5526
imp 5527 89
imp 5528 89
imp 621 5529
imp 5530 89
imp 5531 89
imp 5478 5532
imp 5533 89
imp 5534 89
imp 5386 5535
imp 5536 89
imp 5537 89
all 5538
imp 5539 89
imp 5540 89
all 5541
imp 5542 89
imp 5543 89
all 5544
imp 5545 89
imp 5546 89
all 5547
imp 5548 89
imp 5549 89
all 5550
imp 5551 89
imp 5370 5552
imp 5370 89
imp 5554 191
imp 5555 89
imp 5553 5556
imp 5557 89
imp 5558 747
imp 5559 89
imp 5560 89
imp 272 5561
imp 5562 89
imp 5563 89
all 5564
imp 5565 89
imp 5566 89
all 5567
imp 5568 89
imp 2754 5569
all 5570
imp 5571 89
imp 1851 5572
imp 5573 89
imp 5574 89
imp 251 5575
imp 5576 89
imp 5577 89
all 5578
imp 5579 89
imp 5580 89
all 5581
imp 5582 89
imp 3199 5569
all 5584
imp 5585 89
imp 3195 5586
imp 5587 89
imp 5588 89
imp 251 5589
imp 5590 89
imp 5591 89
all 5592
imp 5593 89
imp 5594 89
all 5595
imp 5596 89
imp 3666 5597
imp 5583 5598
all 5599
all 5600
= 2756 679
imp 5602 89
all 5603
imp 5604 89
= 2761 2830
imp 5606 89
all 5607
imp 5608 89
= 2766 375
imp 5609 5610
+ 2830 1
= 5612 312
imp 5613 89
all 5614
imp 5615 89
imp 5616 299
imp 5617 89
imp 5611 5618
imp 5619 89
+ 2831 1
= 5621 312
imp 5622 89
all 5623
imp 5624 89
imp 5625 310
= 2784 3259
v n28
= 169 5628
imp 5629 89
all 5630
imp 5631 89
imp 5632 369
all 5633
all 5634
s 5052
* 5636 5
s 5637
= 374 5638
imp 5639 89
all 5640
imp 5641 89
* 1 5638
+ 5643 263
= 17 5644
imp 5645 89
all 5646
imp 5647 89
imp 5648 89
imp 5642 5649
imp 5650 89
imp 5651 89
imp 5635 5652
imp 5653 89
imp 5654 89
imp 329 5655
imp 5656 89
imp 5657 89
all 5658
imp 5659 89
imp 5660 89
all 5661
imp 5662 89
imp 5663 2861
imp 5664 89
imp 5665 89
imp 5627 5666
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
imp 5609 5680
imp 5681 89
imp 5626 5682
imp 5683 89
* 5 3259
s 5685
+ 5686 1
= 5687 355
imp 5688 89
all 5689
imp 5690 89
+ 360 5685
= 127 5692
imp 5693 89
all 5694
imp 5695 89
imp 5696 89
imp 5691 5697
imp 5698 89
imp 349 5699
imp 625 5700
all 5701
all 5702
imp 5703 661
imp 5704 89
imp 5705 89
imp 329 5706
imp 5707 89
imp 5708 89
all 5709
imp 5710 89
imp 5711 89
all 5712
imp 5713 89
* 564 330
s 5715
= 7 5716
imp 5717 89
all 5718
imp 5719 89
* 1 5716
+ 5721 5
= 2794 5722
imp 5723 89
all 5724
imp 5725 89
imp 5726 89
imp 5720 5727
imp 5728 89
imp 5729 693
imp 5730 89
imp 5731 89
imp 5714 5732
imp 5733 89
imp 5734 89
imp 621 5735
imp 5736 89
imp 5737 89
imp 5684 5738
imp 5739 89
imp 5740 89
imp 5620 5741
imp 5742 89
imp 5743 89
all 5744
imp 5745 89
imp 5746 89
all 5747
imp 5748 89
imp 5749 89
all 5750
imp 5751 89
imp 5752 89
all 5753
imp 5754 89
imp 5755 89
all 5756
imp 5757 89
imp 5605 5758
imp 5605 89
imp 5760 191
imp 5761 89
imp 5759 5762
imp 5763 89
imp 5764 747
imp 5765 89
imp 5766 89
imp 272 5767
imp 5768 89
imp 5769 89
all 5770
imp 5771 89
imp 5772 89
all 5773
imp 5774 89
imp 2754 5775
all 5776
imp 5777 89
imp 1851 5778
imp 5779 89
imp 5780 89
imp 251 5781
imp 5782 89
imp 5783 89
all 5784
imp 5785 89
imp 5786 89
all 5787
imp 5788 89
= 2989 289
imp 5790 89
all 5791
imp 5792 89
= 2994 679
imp 5794 89
all 5795
imp 5796 89
= 2999 312
imp 5797 5798
= 3242 831
imp 5800 89
all 5801
imp 5802 89
imp 5803 299
imp 5804 89
imp 5799 5805
imp 5806 89
= 3251 831
imp 5808 89
all 5809
imp 5810 89
imp 5811 310
= 3016 2542
imp 3294 3079
imp 5814 89
imp 5815 89
imp 5813 5816
imp 5817 89
imp 5818 89
all 5819
imp 5820 89
imp 5821 89
all 5822
imp 5823 89
imp 5824 89
all 5825
imp 5826 89
imp 5827 89
all 5828
imp 5829 89
imp 5797 5830
imp 5831 89
imp 5812 5832
imp 5833 89
* 1479 314
s 5835
= 7 5836
imp 5837 89
all 5838
imp 5839 89
* 1 5836
+ 5841 5
= 413 5842
imp 5843 89
all 5844
imp 5845 89
imp 5846 89
imp 5840 5847
imp 5848 89
imp 5849 693
imp 5850 89
imp 5851 89
imp 3372 5852
imp 5853 89
imp 5854 89
imp 621 5855
imp 5856 89
imp 5857 89
imp 5834 5858
imp 5859 89
imp 5860 89
imp 5807 5861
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
imp 5872 89
all 5873
imp 5874 89
imp 5875 89
all 5876
imp 5877 89
imp 5793 5878
imp 5793 89
imp 5880 191
imp 5881 89
imp 5879 5882
imp 5883 89
imp 3199 5775
all 5885
imp 5886 89
imp 3195 5887
imp 5888 89
imp 5889 89
imp 251 5890
imp 5891 89
imp 5892 89
all 5893
imp 5894 89
imp 5895 89
all 5896
imp 5897 89
imp 5884 5898
imp 5789 5899
all 5900
all 5901
all 5902
= 2756 314
imp 5904 89
all 5905
imp 5906 89
= 2761 330
imp 5908 89
all 5909
imp 5910 89
= 2766 2830
imp 5911 5912
+ 330 1
= 5914 312
imp 5915 89
all 5916
imp 5917 89
imp 5918 299
imp 5919 89
imp 5913 5920
imp 5921 89
+ 3267 1
= 5923 312
imp 5924 89
all 5925
imp 5926 89
imp 5927 310
= 2784 2786
v n29
= 169 5930
imp 5931 89
all 5932
imp 5933 89
imp 5934 369
all 5935
all 5936
s 5395
* 5938 5
s 5939
= 374 5940
imp 5941 89
all 5942
imp 5943 89
* 1 5940
+ 5945 263
= 17 5946
imp 5947 89
all 5948
imp 5949 89
imp 5950 89
imp 5944 5951
imp 5952 89
imp 5953 89
imp 5937 5954
imp 5955 89
imp 5956 89
imp 329 5957
imp 5958 89
imp 5959 89
all 5960
imp 5961 89
imp 5962 89
all 5963
imp 5964 89
imp 5965 2861
imp 5966 89
imp 5967 89
imp 5929 5968
imp 5969 89
imp 5970 89
all 5971
imp 5972 89
imp 5973 89
all 5974
imp 5975 89
imp 5976 89
all 5977
imp 5978 89
imp 5979 89
all 5980
imp 5981 89
imp 5911 5982
imp 5983 89
imp 5928 5984
imp 5985 89
* 564 2794
s 5987
= 7 5988
imp 5989 89
all 5990
imp 5991 89
* 1 5988
+ 5993 5
= 3259 5994
imp 5995 89
all 5996
imp 5997 89
imp 5998 89
imp 5992 5999
imp 6000 89
imp 6001 693
imp 6002 89
imp 6003 89
imp 2912 6004
imp 6005 89
imp 6006 89
imp 621 6007
imp 6008 89
imp 6009 89
imp 5986 6010
imp 6011 89
imp 6012 89
imp 5922 6013
imp 6014 89
imp 6015 89
all 6016
imp 6017 89
imp 6018 89
all 6019
imp 6020 89
imp 6021 89
all 6022
imp 6023 89
imp 6024 89
all 6025
imp 6026 89
imp 6027 89
all 6028
imp 6029 89
imp 5907 6030
imp 5907 89
imp 6032 191
imp 6033 89
imp 6031 6034
imp 6035 89
imp 6036 747
imp 6037 89
imp 6038 89
imp 272 6039
imp 6040 89
imp 6041 89
all 6042
imp 6043 89
imp 6044 89
all 6045
imp 6046 89
imp 2754 6047
all 6048
imp 6049 89
imp 1851 6050
imp 6051 89
imp 6052 89
imp 251 6053
imp 6054 89
imp 6055 89
all 6056
imp 6057 89
imp 6058 89
all 6059
imp 6060 89
= 2989 282
imp 6062 89
all 6063
imp 6064 89
= 2994 314
imp 6066 89
all 6067
imp 6068 89
= 2999 679
imp 6069 6070
= 2769 831
imp 6072 89
all 6073
imp 6074 89
imp 6075 299
imp 6076 89
imp 6071 6077
imp 6078 89
= 2778 831
imp 6080 89
all 6081
imp 6082 89
imp 6083 310
= 3016 375
imp 2822 3079
imp 6086 89
imp 6087 89
imp 6085 6088
imp 6089 89
imp 6090 89
all 6091
imp 6092 89
imp 6093 89
all 6094
imp 6095 89
imp 6096 89
all 6097
imp 6098 89
imp 6099 89
all 6100
imp 6101 89
imp 6069 6102
imp 6103 89
imp 6084 6104
imp 6105 89
* 1479 413
s 6107
= 7 6108
imp 6109 89
all 6110
imp 6111 89
* 1 6108
+ 6113 5
= 2542 6114
imp 6115 89
all 6116
imp 6117 89
imp 6118 89
imp 6112 6119
imp 6120 89
imp 6121 693
imp 6122 89
imp 6123 89
imp 3130 6124
imp 6125 89
imp 6126 89
imp 621 6127
imp 6128 89
imp 6129 89
imp 6106 6130
imp 6131 89
imp 6132 89
imp 6079 6133
imp 6134 89
imp 6135 89
all 6136
imp 6137 89
imp 6138 89
all 6139
imp 6140 89
imp 6141 89
all 6142
imp 6143 89
imp 6144 89
all 6145
imp 6146 89
imp 6147 89
all 6148
imp 6149 89
imp 6065 6150
imp 6065 89
imp 6152 191
imp 6153 89
imp 6151 6154
imp 6155 89
imp 3199 6047
all 6157
imp 6158 89
imp 3195 6159
imp 6160 89
imp 6161 89
imp 251 6162
imp 6163 89
imp 6164 89
all 6165
imp 6166 89
imp 6167 89
all 6168
imp 6169 89
imp 6156 6170
imp 6061 6171
all 6172
all 6173
all 6174
all 6175
* 564 3259
s 6177
= 7 6178
imp 6179 89
all 6180
imp 6181 89
* 1 6178
+ 6183 5
= 2786 6184
imp 6185 89
all 6186
imp 6187 89
imp 6188 89
imp 6182 6189
imp 6190 89
imp 6191 693
imp 6192 89
imp 6193 89
imp 2912 6194
imp 6195 89
imp 6196 89
imp 621 6197
imp 6198 89
imp 6199 89
imp 2882 6200
imp 6201 89
imp 6202 89
imp 2777 6203
imp 6204 89
imp 6205 89
all 6206
imp 6207 89
imp 6208 89
all 6209
imp 6210 89
imp 6211 89
all 6212
imp 6213 89
imp 6214 89
all 6215
imp 6216 89
imp 6217 89
all 6218
imp 6219 89
imp 2760 6220
imp 6221 2960
imp 6222 89
imp 6223 747
imp 6224 89
imp 6225 89
imp 272 6226
imp 6227 89
imp 6228 89
all 6229
imp 6230 89
imp 6231 89
all 6232
imp 6233 89
imp 2754 6234
all 6235
imp 6236 89
imp 1851 6237
imp 6238 89
imp 6239 89
imp 251 6240
imp 6241 89
imp 6242 89
all 6243
imp 6244 89
imp 6245 89
all 6246
imp 6247 89
* 1479 2542
s 6249
= 7 6250
imp 6251 89
all 6252
imp 6253 89
* 1 6250
+ 6255 5
= 375 6256
imp 6257 89
all 6258
imp 6259 89
imp 6260 89
imp 6254 6261
imp 6262 89
imp 6263 693
imp 6264 89
imp 6265 89
imp 3130 6266
imp 6267 89
imp 6268 89
imp 621 6269
imp 6270 89
imp 6271 89
imp 3100 6272
imp 6273 89
imp 6274 89
imp 3009 6275
imp 6276 89
imp 6277 89
all 6278
imp 6279 89
imp 6280 89
all 6281
imp 6282 89
imp 6283 89
all 6284
imp 6285 89
imp 6286 89
all 6287
imp 6288 89
imp 6289 89
all 6290
imp 6291 89
imp 2993 6292
imp 6293 3178
imp 6294 89
imp 3199 6234
all 6296
imp 6297 89
imp 3195 6298
imp 6299 89
imp 6300 89
imp 251 6301
imp 6302 89
imp 6303 89
all 6304
imp 6305 89
imp 6306 89
all 6307
imp 6308 89
imp 6295 6309
imp 6248 6310
all 6311
all 6312
all 6313
all 6314
all 6315
= 4669 2920
imp 6317 89
all 6318
imp 6319 89
imp 6320 89
imp 2918 6321
imp 6322 89
imp 6323 693
imp 6324 89
imp 6325 89
imp 2912 6326
imp 6327 89
imp 6328 89
imp 621 6329
imp 6330 89
imp 6331 89
imp 2882 6332
imp 6333 89
imp 6334 89
imp 2777 6335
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
imp 6349 89
all 6350
imp 6351 89
imp 2760 6352
imp 6353 2960
imp 6354 89
imp 6355 747
imp 6356 89
imp 6357 89
imp 272 6358
imp 6359 89
imp 6360 89
all 6361
imp 6362 89
imp 6363 89
all 6364
imp 6365 89
imp 2754 6366
all 6367
imp 6368 89
imp 1851 6369
imp 6370 89
imp 6371 89
imp 251 6372
imp 6373 89
imp 6374 89
all 6375
imp 6376 89
imp 6377 89
all 6378
imp 6379 89
= 2830 3138
imp 6381 89
all 6382
imp 6383 89
imp 6384 89
imp 3136 6385
imp 6386 89
imp 6387 693
imp 6388 89
imp 6389 89
imp 3130 6390
imp 6391 89
imp 6392 89
imp 621 6393
imp 6394 89
imp 6395 89
imp 3100 6396
imp 6397 89
imp 6398 89
imp 3009 6399
imp 6400 89
imp 6401 89
all 6402
imp 6403 89
imp 6404 89
all 6405
imp 6406 89
imp 6407 89
all 6408
imp 6409 89
imp 6410 89
all 6411
imp 6412 89
imp 6413 89
all 6414
imp 6415 89
imp 2993 6416
imp 6417 3178
imp 6418 89
imp 3199 6366
all 6420
imp 6421 89
imp 3195 6422
imp 6423 89
imp 6424 89
imp 251 6425
imp 6426 89
imp 6427 89
all 6428
imp 6429 89
imp 6430 89
all 6431
imp 6432 89
imp 6419 6433
imp 6380 6434
all 6435
all 6436
all 6437
all 6438
all 6439
all 6440
spec 3222 478 3696
spec 6441 273 6442
spec 6316 263 6443
spec 6176 127 6444
spec 5903 112 6445
spec 5601 17 6446
spec 5364 5 6447
spec 5017 1 6448
mp 2987 6449 3696
mp 3180 6450 3696
mp 3213 4861 6451
intro 6452
mp 4860 3696 6453
intro 6454
gen 6455
mp 4115 4618 6456
intro 6457
dne 6458
mp 4113 3696 6459
intro 6460
gen 6461
mp 3449 3696 6462
intro 6463
dne 6464
intro 6465
gen 6466
mp 3473 4087 6467
gen 6468
gen 6469
gen 6470
gen 6471
gen 6472
intro 6473
= 4893 4621
imp 6475 89
all 6476
imp 6477 89
+ 4626 2056
= 17 6479
imp 6480 89
all 6481
imp 6482 89
imp 6483 89
imp 6478 6484
imp 6485 89
imp 6486 4846
imp 6487 89
imp 6488 89
imp 251 6489
imp 6490 89
imp 6491 89
all 6492
imp 6493 89
imp 6494 89
all 6495
imp 6496 89
= 5243 5330
imp 6498 89
all 6499
imp 6500 89
+ 5335 5241
= 17 6502
imp 6503 89
all 6504
imp 6505 89
imp 6506 89
imp 6501 6507
imp 6508 89
imp 6509 5350
imp 6510 89
imp 6511 89
imp 251 6512
imp 6513 89
imp 6514 89
all 6515
imp 6516 89
imp 6517 89
all 6518
imp 6519 89
= 169 1479
imp 6521 89
all 6522
imp 6523 89
= 7 1056
imp 6525 89
all 6526
imp 6527 89
* 1 1056
+ 6529 5
= 273 6530
imp 6531 89
all 6532
imp 6533 89
imp 6534 89
imp 6528 6535
imp 6536 89
imp 6537 349
imp 6524 6538
all 6539
all 6540
imp 6541 89
imp 6509 6542
imp 6543 89
imp 6544 89
all 6545
imp 6546 89
imp 6547 89
all 6548
s 803
* 6550 5
s 6551
= 449 6552
imp 6553 89
all 6554
imp 6555 89
* 1 6552
+ 6557 112
= 17 6558
imp 6559 89
all 6560
imp 6561 89
imp 6562 89
imp 6556 6563
imp 6564 89
= 169 645
imp 6566 89
all 6567
imp 6568 89
imp 1186 349
imp 6569 6570
all 6571
all 6572
imp 6573 89
imp 6565 6574
imp 6575 89
imp 6576 89
all 6577
imp 6578 89
imp 6579 89
all 6580
imp 6581 89
= 831 1345
imp 6583 89
all 6584
imp 6585 89
imp 6586 89
imp 1343 6587
imp 6588 89
imp 6589 349
imp 1337 6590
all 6591
all 6592
imp 6593 89
imp 1333 6594
imp 6595 89
imp 6596 89
all 6597
imp 6598 89
imp 6599 89
all 6600
imp 6601 89
all 6602
all 6603
spec 1368 5 3696
spec 6604 1 6605
spec 1366 411 6606
spec 6582 2512 6607
+ 478 273
s 6609
+ 6610 1
= 6611 6552
imp 6612 89
all 6613
imp 6614 89
+ 6557 6609
= 17 6616
imp 6617 89
all 6618
imp 6619 89
imp 6620 89
imp 6615 6621
imp 6622 89
= 7 1479
imp 6624 89
all 6625
imp 6626 89
imp 6627 5569
all 6628
imp 6629 89
imp 6623 6630
imp 6631 89
imp 6632 89
imp 251 6633
imp 6634 89
imp 6635 89
all 6636
imp 6637 89
imp 6638 89
all 6639
imp 6640 89
+ 277 478
s 6642
+ 6643 1
= 6644 2292
imp 6645 89
all 6646
imp 6647 89
+ 2297 6642
= 17 6649
imp 6650 89
all 6651
imp 6652 89
imp 6653 89
imp 6648 6654
imp 6655 89
= 7 645
imp 6657 89
all 6658
imp 6659 89
s 4144
+ 6661 1
= 6662 679
imp 6663 89
all 6664
imp 6665 89
= 5035 2830
imp 6667 89
all 6668
imp 6669 89
+ 413 127
= 6671 375
imp 6670 6672
= 5612 2542
imp 6674 89
all 6675
imp 6676 89
imp 6677 299
imp 6678 89
imp 6673 6679
imp 6680 89
= 5621 2542
imp 6682 89
all 6683
imp 6684 89
imp 6685 310
+ 330 112
= 6687 3259
= 412 5062
imp 6689 89
all 6690
imp 6691 89
+ 5067 127
= 17 6693
imp 6694 89
all 6695
imp 6696 89
imp 6697 89
imp 6692 6698
imp 6699 89
imp 6700 89
imp 5059 6701
imp 6702 89
imp 6703 89
imp 329 6704
imp 6705 89
imp 6706 89
all 6707
imp 6708 89
imp 6709 89
all 6710
imp 6711 89
imp 6712 484
imp 6713 89
imp 6714 89
imp 5663 6715
imp 6716 89
imp 6717 89
imp 6688 6718
imp 6719 89
imp 6720 89
all 6721
imp 6722 89
imp 6723 89
all 6724
imp 6725 89
imp 6726 89
all 6727
imp 6728 89
imp 6729 89
all 6730
imp 6731 89
imp 6670 6732
imp 6733 89
imp 6686 6734
imp 6735 89
* 3535 330
s 6737
= 7 6738
imp 6739 89
all 6740
imp 6741 89
* 1 6738
+ 6743 5
= 2794 6744
imp 6745 89
all 6746
imp 6747 89
imp 6748 89
imp 6742 6749
imp 6750 89
imp 6751 693
imp 6752 89
imp 6753 89
imp 5714 6754
imp 6755 89
imp 6756 89
imp 621 6757
imp 6758 89
imp 6759 89
imp 6736 6760
imp 6761 89
imp 6762 89
imp 6681 6763
imp 6764 89
imp 6765 89
all 6766
imp 6767 89
imp 6768 89
all 6769
imp 6770 89
imp 6771 89
all 6772
imp 6773 89
imp 6774 89
all 6775
imp 6776 89
imp 6777 89
all 6778
imp 6779 89
imp 6666 6780
imp 6666 89
imp 6782 191
imp 6783 89
imp 6781 6784
imp 6785 89
imp 6786 747
imp 6787 89
imp 6788 89
imp 272 6789
imp 6790 89
imp 6791 89
all 6792
imp 6793 89
imp 6794 89
all 6795
imp 6796 89
imp 6660 6797
all 6798
imp 6799 89
imp 6656 6800
imp 6801 89
imp 6802 89
imp 251 6803
imp 6804 89
imp 6805 89
all 6806
imp 6807 89
imp 6808 89
all 6809
imp 6810 89
= 112 244
imp 6812 89
all 6813
imp 6814 89
imp 6815 89
imp 242 6816
imp 6817 89
= 112 6616
imp 6819 89
all 6820
imp 6821 89
imp 6822 89
imp 6615 6823
imp 6824 89
= 273 265
imp 6826 89
all 6827
imp 6828 89
imp 6829 89
imp 262 6830
imp 6831 89
= 273 739
imp 6833 89
all 6834
imp 6835 89
imp 6836 89
imp 737 6837
imp 6838 89
imp 6839 89
imp 5558 6840
imp 6841 89
imp 6842 89
imp 6832 6843
imp 6844 89
imp 6845 89
all 6846
imp 6847 89
imp 6848 89
all 6849
imp 6850 89
imp 6627 6851
all 6852
imp 6853 89
imp 6825 6854
imp 6855 89
imp 6856 89
imp 6818 6857
imp 6858 89
imp 6859 89
all 6860
imp 6861 89
spec 6809 5 3696
spec 6860 1 3696
* 51 112
s 6865
= 231 6866
imp 6867 89
all 6868
imp 6869 89
* 1 6866
+ 6871 0
= 127 6872
imp 6873 89
all 6874
imp 6875 89
imp 6876 89
imp 6870 6877
imp 6878 89
= 231 839
imp 6880 89
all 6881
imp 6882 89
= 231 803
imp 6884 89
all 6885
imp 6886 89
* 51 127
s 6888
= 7 6889
imp 6890 89
all 6891
imp 6892 89
* 1 6889
+ 6894 5
= 263 6895
imp 6896 89
all 6897
imp 6898 89
imp 6899 89
imp 6893 6900
imp 6901 89
* 51 17
s 6903
= 7 6904
imp 6905 89
all 6906
imp 6907 89
* 1 6904
+ 6909 5
= 112 6910
imp 6911 89
all 6912
imp 6913 89
imp 6914 89
imp 6908 6915
imp 6916 89
imp 6902 6917
imp 6887 6918
spec 6540 0 3696
spec 6919 0 6920
spec 235 273 3696
mp 6883 6921 6922
mp 6879 6923 3696
mp 251 3696 6924
mp 6509 3696 3696
= 1 478
imp 6927 89
* 256 273
s 6929
= 169 6930
imp 6931 89
all 6932
imp 6933 89
* 1 6930
+ 6935 17
= 478 6936
imp 6937 89
all 6938
imp 6939 89
imp 6940 89
imp 6934 6941
imp 6942 89
* 731 273
s 6944
= 730 6945
imp 6946 89
all 6947
imp 6948 89
* 1 6945
+ 6950 18
= 478 6951
imp 6952 89
all 6953
imp 6954 89
imp 6955 89
imp 6949 6956
imp 6957 89
imp 6958 89
imp 5215 6959
imp 6960 89
imp 6961 89
imp 6943 6962
imp 6963 89
imp 6964 89
all 6965
imp 6966 89
imp 6967 89
all 6968
= 7 831
imp 6970 89
all 6971
imp 6972 89
* 256 478
s 6974
= 169 6975
imp 6976 89
all 6977
imp 6978 89
* 1 6975
+ 6980 17
= 277 6981
imp 6982 89
all 6983
imp 6984 89
imp 6985 89
imp 6979 6986
imp 6987 89
* 731 478
s 6989
= 730 6990
imp 6991 89
all 6992
imp 6993 89
* 1 6990
+ 6995 18
= 277 6996
imp 6997 89
all 6998
imp 6999 89
imp 7000 89
imp 6994 7001
imp 7002 89
imp 7003 89
imp 5558 7004
imp 7005 89
imp 7006 89
imp 6988 7007
imp 7008 89
imp 7009 89
all 7010
imp 7011 89
imp 7012 89
all 7013
imp 7014 89
imp 6973 7015
spec 7016 1 3696
mp 5021 7017 3696
* 411 263
s 7019
= 169 7020
imp 7021 89
all 7022
imp 7023 89
* 1 7020
+ 7025 17
= 273 7026
imp 7027 89
all 7028
imp 7029 89
imp 7030 89
imp 7024 7031
imp 7032 89
s 3239
+ 7034 1
= 7035 312
imp 7036 89
all 7037
imp 7038 89
imp 525 5494
all 7040
all 7041
imp 7042 4947
imp 7043 89
imp 7044 89
imp 329 7045
imp 7046 89
imp 7047 89
all 7048
imp 7049 89
imp 7050 89
all 7051
imp 7052 89
imp 7053 5526
imp 7054 89
imp 7055 89
imp 4931 7056
imp 7057 89
imp 7058 89
imp 5478 7059
imp 7060 89
imp 7061 89
imp 5386 7062
imp 7063 89
imp 7064 89
all 7065
imp 7066 89
imp 7067 89
all 7068
imp 7069 89
imp 7070 89
all 7071
imp 7072 89
imp 7073 89
all 7074
imp 7075 89
imp 7076 89
all 7077
imp 7078 89
imp 7039 7079
imp 7039 89
imp 7081 191
imp 7082 89
imp 7080 7083
imp 7084 89
* 1435 263
s 7086
= 730 7087
imp 7088 89
all 7089
imp 7090 89
* 1 7087
+ 7092 18
= 273 7093
imp 7094 89
all 7095
imp 7096 89
imp 7097 89
imp 7091 7098
imp 7099 89
imp 7100 89
imp 7085 7101
imp 7102 89
imp 7103 89
imp 7033 7104
imp 7105 89
imp 7106 89
all 7107
imp 7108 89
imp 7109 89
all 7110
imp 7111 89
* 373 273
s 7113
= 169 7114
imp 7115 89
all 7116
imp 7117 89
* 1 7114
+ 7119 17
= 478 7120
imp 7121 89
all 7122
imp 7123 89
imp 7124 89
imp 7118 7125
imp 7126 89
+ 284 263
s 7128
+ 7129 1
= 7130 679
imp 7131 89
all 7132
imp 7133 89
imp 1583 5700
all 7135
all 7136
imp 7137 1603
imp 7138 89
imp 7139 89
imp 329 7140
imp 7141 89
imp 7142 89
all 7143
imp 7144 89
imp 7145 89
all 7146
imp 7147 89
imp 7148 6754
imp 7149 89
imp 7150 89
imp 5281 7151
imp 7152 89
imp 7153 89
imp 6736 7154
imp 7155 89
imp 7156 89
imp 6681 7157
imp 7158 89
imp 7159 89
all 7160
imp 7161 89
imp 7162 89
all 7163
imp 7164 89
imp 7165 89
all 7166
imp 7167 89
imp 7168 89
all 7169
imp 7170 89
imp 7171 89
all 7172
imp 7173 89
imp 7134 7174
imp 7134 89
imp 7176 191
imp 7177 89
imp 7175 7178
imp 7179 89
* 2013 273
s 7181
= 730 7182
imp 7183 89
all 7184
imp 7185 89
* 1 7182
+ 7187 18
= 478 7188
imp 7189 89
all 7190
imp 7191 89
imp 7192 89
imp 7186 7193
imp 7194 89
imp 7195 89
imp 7180 7196
imp 7197 89
imp 7198 89
imp 7127 7199
imp 7200 89
imp 7201 89
all 7202
imp 7203 89
imp 7204 89
all 7205
imp 7206 89
= 449 7020
imp 7208 89
all 7209
imp 7210 89
+ 7025 112
= 273 7212
imp 7213 89
all 7214
imp 7215 89
imp 7216 89
imp 7211 7217
imp 7218 89
s 135
+ 7220 1
= 7221 7087
imp 7222 89
all 7223
imp 7224 89
+ 7092 135
= 273 7226
imp 7227 89
all 7228
imp 7229 89
imp 7230 89
imp 7225 7231
imp 7232 89
imp 7233 89
imp 7085 7234
imp 7235 89
imp 7236 89
imp 7219 7237
imp 7238 89
imp 7239 89
all 7240
imp 7241 89
spec 7205 5 3696
spec 7240 1 3696
= 449 645
imp 7245 89
all 7246
imp 7247 89
= 412 529
imp 7249 89
all 7250
imp 7251 89
* 411 478
s 7253
= 7 7254
imp 7255 89
all 7256
imp 7257 89
* 1 7254
+ 7259 5
= 277 7260
imp 7261 89
all 7262
imp 7263 89
imp 7264 89
imp 7258 7265
imp 7266 89
= 7 7020
imp 7268 89
all 7269
imp 7270 89
+ 7025 5
= 273 7272
imp 7273 89
all 7274
imp 7275 89
imp 7276 89
imp 7271 7277
imp 7278 89
imp 7267 7279
imp 7252 7280
imp 1953 1385
all 7282
spec 7283 17 3696
spec 7281 5 7284
mp 7248 7285 3696
mp 6943 7286 3696
mp 272 3696 7287
mp 5215 3696 3696
+ 731 1
= 7290 645
imp 7291 89
all 7292
imp 7293 89
= 2342 529
imp 7295 89
all 7296
imp 7297 89
* 1435 478
s 7299
= 7 7300
imp 7301 89
all 7302
imp 7303 89
* 1 7300
+ 7305 5
= 277 7306
imp 7307 89
all 7308
imp 7309 89
imp 7310 89
imp 7304 7311
imp 7312 89
= 7 7087
imp 7314 89
all 7315
imp 7316 89
+ 7092 5
= 273 7318
imp 7319 89
all 7320
imp 7321 89
imp 7322 89
imp 7317 7323
imp 7324 89
imp 7313 7325
imp 7298 7326
spec 7283 168 3696
spec 7327 8 7328
= 449 289
imp 7330 89
all 7331
imp 7332 89
= 412 5
imp 7334 89
all 7335
imp 7336 89
= 2342 6
imp 7338 89
all 7339
imp 7340 89
imp 7337 7341
spec 175 168 3696
spec 7342 831 7343
mp 7333 7344 3696
mp 7294 7329 7345
mp 6958 7346 3696
mp 746 7289 7347
intro 7348
mp 5217 7288 7349
intro 7350
mp 5220 7244 7351
intro 7352
mp 7242 7243 7353
intro 7354
intro 7355
mp 6958 3696 3696
intro 7357
intro 7358
mp 6960 3696 7359
intro 7360
dne 7361
mp 6958 7356 7362
intro 7363
intro 7289
intro 7365
mp 6960 3696 7366
intro 7367
dne 7368
mp 5215 7364 7369
intro 7370
mp 6961 3696 3696
intro 7372
intro 7373
mp 6963 3696 7374
intro 7375
dne 7376
mp 6961 7371 7377
intro 7378
mp 6943 3696 3696
intro 7380
intro 7381
mp 6963 3696 7382
intro 7383
dne 7384
mp 6943 7379 7385
intro 7386
mp 6964 7387 3696
mp 7207 3696 7388
intro 7389
gen 7390
mp 6966 3696 7391
intro 7392
dne 7393
mp 7112 3696 7394
intro 7395
gen 7396
mp 6969 7018 7397
intro 7398
dne 7399
intro 7400
= 8 277
imp 7402 89
all 7403
imp 7404 89
spec 210 1 3696
spec 209 478 7406
spec 949 1 3696
spec 948 478 7408
mp 5347 7409 3696
mp 7405 7407 7410
mp 6928 7411 3696
mp 5021 7401 7412
mp 5226 3696 7413
intro 7414
= 169 1059
imp 7416 89
all 7417
imp 7418 89
* 1 1059
+ 7420 17
= 273 7421
imp 7422 89
all 7423
imp 7424 89
imp 7425 89
imp 7419 7426
imp 7427 89
* 731 263
s 7429
= 730 7430
imp 7431 89
all 7432
imp 7433 89
* 1 7430
+ 7435 18
= 273 7436
imp 7437 89
all 7438
imp 7439 89
imp 7440 89
imp 7434 7441
imp 7442 89
imp 7443 89
imp 5558 7444
imp 7445 89
imp 7446 89
imp 7428 7447
imp 7448 89
imp 7449 89
all 7450
imp 7451 89
imp 7452 89
all 7453
imp 7454 89
= 1 5
refl 1
law 7457
subst 7456 1 478 3696 7458
+ 803 1
* 1479 112
s 7461
= 7460 7462
imp 7463 89
all 7464
imp 7465 89
* 1 7462
+ 7467 277
= 127 7468
imp 7469 89
all 7470
imp 7471 89
imp 7472 89
imp 7466 7473
imp 7474 89
+ 289 831
s 7476
+ 7477 1
= 7478 291
imp 7479 89
all 7480
imp 7481 89
= 374 312
imp 7483 89
all 7484
imp 7485 89
imp 7486 513
= 2761 263
imp 7488 89
all 7489
imp 7490 89
= 2784 277
imp 2858 597
imp 7493 89
imp 7494 89
imp 556 7495
imp 7496 89
imp 7497 89
imp 7492 7498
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
imp 7509 89
all 7510
imp 7511 89
imp 7491 7512
imp 7513 89
imp 7487 7514
imp 7515 89
imp 2546 4768
all 7517
all 7518
imp 7519 4182
imp 7520 89
imp 7521 89
imp 329 7522
imp 7523 89
imp 7524 89
all 7525
imp 7526 89
imp 7527 89
all 7528
imp 7529 89
imp 7530 4800
imp 7531 89
imp 7532 89
imp 7516 7533
imp 7534 89
imp 7535 89
imp 4752 7536
imp 7537 89
imp 7538 89
imp 4660 7539
imp 7540 89
imp 7541 89
all 7542
imp 7543 89
imp 7544 89
all 7545
imp 7546 89
imp 7547 89
all 7548
imp 7549 89
imp 7550 89
all 7551
imp 7552 89
imp 7553 89
all 7554
imp 7555 89
imp 7482 7556
imp 7482 89
imp 7558 191
imp 7559 89
imp 7557 7560
imp 7561 89
+ 277 5
s 7563
+ 7564 1
* 2290 112
s 7566
= 7565 7567
imp 7568 89
all 7569
imp 7570 89
* 1 7567
+ 7572 7563
= 127 7573
imp 7574 89
all 7575
imp 7576 89
imp 7577 89
imp 7571 7578
imp 7579 89
imp 7580 89
imp 7562 7581
imp 7582 89
imp 7583 89
imp 7475 7584
imp 7585 89
imp 7586 89
all 7587
imp 7588 89
* 645 127
s 7590
= 169 7591
imp 7592 89
all 7593
imp 7594 89
* 1 7591
+ 7596 17
= 263 7597
imp 7598 89
all 7599
imp 7600 89
imp 7601 89
imp 7595 7602
imp 7603 89
+ 282 289
s 7605
+ 7606 1
= 7607 284
imp 7608 89
all 7609
imp 7610 89
= 374 679
imp 7612 89
all 7613
imp 7614 89
imp 7615 513
= 3242 263
imp 7617 89
all 7618
imp 7619 89
= 4667 277
imp 4728 597
imp 7622 89
imp 7623 89
imp 556 7624
imp 7625 89
imp 7626 89
imp 7621 7627
imp 7628 89
imp 7629 89
all 7630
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
imp 7620 7641
imp 7642 89
imp 7616 7643
imp 7644 89
imp 407 5151
all 7646
all 7647
imp 7648 430
imp 7649 89
imp 7650 89
imp 329 7651
imp 7652 89
imp 7653 89
all 7654
imp 7655 89
imp 7656 89
all 7657
imp 7658 89
imp 7659 5183
imp 7660 89
imp 7661 89
imp 7645 7662
imp 7663 89
imp 7664 89
imp 5135 7665
imp 7666 89
imp 7667 89
imp 5043 7668
imp 7669 89
imp 7670 89
all 7671
imp 7672 89
imp 7673 89
all 7674
imp 7675 89
imp 7676 89
all 7677
imp 7678 89
imp 7679 89
all 7680
imp 7681 89
imp 7682 89
all 7683
imp 7684 89
imp 7611 7685
imp 7611 89
imp 7687 191
imp 7688 89
imp 7686 7689
imp 7690 89
* 1957 127
s 7692
= 730 7693
imp 7694 89
all 7695
imp 7696 89
* 1 7693
+ 7698 18
= 263 7699
imp 7700 89
all 7701
imp 7702 89
imp 7703 89
imp 7697 7704
imp 7705 89
imp 7706 89
imp 7691 7707
imp 7708 89
imp 7709 89
imp 7604 7710
imp 7711 89
imp 7712 89
all 7713
imp 7714 89
imp 7715 89
spec 7716 273 3696
* 803 17
s 7718
= 1533 7719
imp 7720 89
all 7721
imp 7722 89
* 1 7719
+ 7724 478
= 112 7725
imp 7726 89
all 7727
imp 7728 89
imp 7729 89
imp 7723 7730
imp 7731 89
+ 831 277
s 7733
+ 7734 1
= 7735 282
imp 7736 89
all 7737
imp 7738 89
= 374 284
imp 7740 89
all 7741
imp 7742 89
imp 7743 513
= 294 263
imp 7745 89
all 7746
imp 7747 89
= 3257 277
imp 3318 597
imp 7750 89
imp 7751 89
imp 556 7752
imp 7753 89
imp 7754 89
imp 7749 7755
imp 7756 89
imp 7757 89
all 7758
imp 7759 89
imp 7760 89
all 7761
imp 7762 89
imp 7763 89
all 7764
imp 7765 89
imp 7766 89
all 7767
imp 7768 89
imp 7748 7769
imp 7770 89
imp 7744 7771
imp 7772 89
imp 3045 2898
all 7774
all 7775
imp 7776 3065
imp 7777 89
imp 7778 89
imp 329 7779
imp 7780 89
imp 7781 89
all 7782
imp 7783 89
imp 7784 89
all 7785
imp 7786 89
= 289 691
imp 7788 89
imp 2927 7789
imp 7790 89
imp 7791 89
imp 7787 7792
imp 7793 89
imp 7794 89
imp 7773 7795
imp 7796 89
imp 7797 89
imp 2882 7798
imp 7799 89
imp 7800 89
imp 2777 7801
imp 7802 89
imp 7803 89
all 7804
imp 7805 89
imp 7806 89
all 7807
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
imp 7739 7818
imp 7739 89
= 263 0
imp 7820 7821
imp 7822 89
imp 7819 7823
imp 7824 89
* 6550 17
s 7826
= 6611 7827
imp 7828 89
all 7829
imp 7830 89
* 1 7827
+ 7832 6609
= 112 7833
imp 7834 89
all 7835
imp 7836 89
imp 7837 89
imp 7831 7838
imp 7839 89
imp 7840 89
imp 7825 7841
imp 7842 89
imp 7843 89
imp 7732 7844
imp 7845 89
spec 7587 263 3696
* 803 127
s 7848
= 1533 7849
imp 7850 89
all 7851
imp 7852 89
* 1 7849
+ 7854 478
= 263 7855
imp 7856 89
all 7857
imp 7858 89
imp 7859 89
imp 7853 7860
imp 7861 89
= 7460 803
imp 7863 89
all 7864
imp 7865 89
+ 1479 1
= 7867 1479
imp 7868 89
all 7869
imp 7870 89
* 1479 263
s 7872
= 7 7873
imp 7874 89
all 7875
imp 7876 89
* 1 7873
+ 7878 5
= 273 7879
imp 7880 89
all 7881
imp 7882 89
imp 7883 89
imp 7877 7884
imp 7885 89
= 7 7462
imp 7887 89
all 7888
imp 7889 89
+ 7467 5
= 127 7891
imp 7892 89
all 7893
imp 7894 89
imp 7895 89
imp 7890 7896
imp 7897 89
imp 7886 7898
imp 7871 7899
imp 1186 1399
imp 6569 7901
all 7902
spec 7903 478 3696
spec 7900 273 7904
spec 92 839 3696
mp 7866 7905 7906
mp 7862 7907 3696
mp 7732 3696 7908
mp 7825 3696 3696
mp 7840 7910 3696
intro 7911
mp 7843 7909 7912
intro 7913
mp 7846 7847 7914
intro 7915
mp 7589 7717 7916
intro 7917
subst 7455 478 1 7459 7918
mp 5226 3696 7919
intro 7920
mp 6928 7415 7921
intro 7922
dne 7923
intro 7924
gen 7925
mp 5349 6926 7926
intro 7927
mp 6511 6925 7928
intro 7929
mp 6514 6864 7930
intro 7931
mp 6862 6863 7932
intro 7933
intro 7934
mp 6541 3696 3696
intro 7936
intro 7937
mp 6543 3696 7938
intro 7939
dne 7940
mp 6541 7935 7941
intro 7942
intro 6926
intro 7944
mp 6543 3696 7945
intro 7946
dne 7947
mp 6509 7943 7948
intro 7949
mp 6544 7950 3696
mp 6811 3696 7951
intro 7952
gen 7953
mp 6546 3696 7954
intro 7955
dne 7956
mp 6641 3696 7957
intro 7958
gen 7959
mp 6549 6608 7960
intro 7961
dne 7962
intro 7963
mp 2975 3696 3696
intro 7965
intro 7966
mp 2977 3696 7967
intro 7968
dne 7969
mp 2975 7964 7970
intro 7971
mp 1851 3696 3696
intro 7973
intro 7974
mp 2977 3696 7975
intro 7976
dne 7977
mp 1851 7972 7978
intro 7979
mp 2978 3696 3696
intro 7981
intro 7982
mp 2980 3696 7983
intro 7984
dne 7985
mp 2978 7980 7986
intro 7987
mp 251 3696 3696
intro 7989
intro 7990
mp 2980 3696 7991
intro 7992
dne 7993
mp 251 7988 7994
intro 7995
mp 2981 7996 3696
mp 6520 3696 7997
intro 7998
gen 7999
mp 2983 3696 8000
intro 8001
dne 8002
mp 6497 3696 8003
intro 8004
gen 8005
mp 2986 3696 8006
intro 8007
dne 8008
intro 8009
intro 8010
gen 8011
gen 8012
gen 8013
gen 8014
gen 8015
gen 8016
gen 8017
gen 8018
mp 3223 6474 8019
intro 8020
= 730 127
imp 8022 89
all 8023
imp 8024 89
imp 8025 89
= 2607 831
imp 8027 89
all 8028
imp 8029 89
+ 273 127
= 8031 277
imp 8030 8032
= 2994 478
imp 8034 89
all 8035
imp 8036 89
imp 8037 299
imp 8038 89
imp 8033 8039
imp 8040 89
= 7867 478
imp 8042 89
all 8043
imp 8044 89
imp 8045 310
= 2612 291
= 374 3051
imp 8048 89
all 8049
imp 8050 89
+ 3056 263
= 17 8052
imp 8053 89
all 8054
imp 8055 89
imp 8056 89
imp 8051 8057
imp 8058 89
imp 8059 89
imp 3048 8060
imp 8061 89
imp 8062 89
imp 329 8063
imp 8064 89
imp 8065 89
all 8066
imp 8067 89
imp 8068 89
all 8069
imp 8070 89
imp 2637 484
imp 8072 89
imp 8073 89
imp 8071 8074
imp 8075 89
imp 8076 89
imp 8047 8077
imp 8078 89
imp 8079 89
all 8080
imp 8081 89
imp 8082 89
all 8083
imp 8084 89
imp 8085 89
all 8086
imp 8087 89
imp 8088 89
all 8089
imp 8090 89
imp 8030 8091
imp 8092 89
imp 8046 8093
imp 8094 89
= 374 273
imp 8096 89
all 8097
imp 8098 89
imp 8099 513
= 1539 263
imp 8101 89
all 8102
imp 8103 89
= 1544 277
imp 1614 597
imp 8106 89
imp 8107 89
imp 556 8108
imp 8109 89
imp 8110 89
imp 8105 8111
imp 8112 89
imp 8113 89
all 8114
imp 8115 89
imp 8116 89
all 8117
imp 8118 89
imp 8119 89
all 8120
imp 8121 89
imp 8122 89
all 8123
imp 8124 89
imp 8104 8125
imp 8126 89
imp 8100 8127
imp 8128 89
* 5 291
s 8130
+ 8131 1
= 8132 355
imp 8133 89
all 8134
imp 8135 89
+ 360 8130
= 127 8137
imp 8138 89
all 8139
imp 8140 89
imp 8141 89
imp 8136 8142
imp 8143 89
imp 349 8144
imp 799 8145
all 8146
all 8147
imp 8148 1519
imp 8149 89
imp 8150 89
imp 329 8151
imp 8152 89
imp 8153 89
all 8154
imp 8155 89
imp 8156 89
all 8157
imp 8158 89
* 839 289
s 8160
= 7 8161
imp 8162 89
all 8163
imp 8164 89
* 1 8161
+ 8166 5
= 282 8167
imp 8168 89
all 8169
imp 8170 89
imp 8171 89
imp 8165 8172
imp 8173 89
= 0 691
imp 8175 89
imp 8174 8176
imp 8177 89
imp 8178 89
imp 8159 8179
imp 8180 89
imp 8181 89
imp 8129 8182
imp 8183 89
imp 8184 89
imp 8095 8185
imp 8186 89
imp 8187 89
imp 8041 8188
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
imp 8202 89
all 8203
imp 8204 89
imp 8025 8205
imp 8026 792
imp 8207 89
imp 8206 8208
imp 8209 89
spec 2742 0 3696
mp 8025 3696 3696
intro 8212
dne 8213
intro 8214
mp 8206 3696 8215
refl 0
law 8217
intro 8218
mp 8207 8216 8219
intro 8220
mp 8210 8211 8221
intro 8222
mp 2744 3696 8223
intro 8224
= 113 263
imp 8226 89
all 8227
imp 8228 89
= 25 127
imp 8229 8230
+ 263 1
= 8232 112
imp 8233 89
all 8234
imp 8235 89
imp 8236 191
imp 8237 89
imp 8231 8238
imp 8239 89
imp 8240 89
all 8241
= 25 273
imp 8243 89
all 8244
imp 8245 89
= 8 263
imp 8246 8247
= 1539 17
imp 8249 89
all 8250
imp 8251 89
imp 8252 191
imp 8253 89
imp 8248 8254
imp 8255 89
imp 8256 89
all 8257
imp 8258 89
spec 790 112 3696
spec 8259 5 8260
imp 4115 89
+ 450 1
= 8263 127
imp 8264 89
all 8265
imp 8266 89
imp 8267 191
= 128 273
imp 8269 89
all 8270
imp 8271 89
= 1893 831
= 374 1589
imp 8274 89
all 8275
imp 8276 89
+ 1594 263
= 17 8278
imp 8279 89
all 8280
imp 8281 89
imp 8282 89
imp 8277 8283
imp 8284 89
imp 8285 89
imp 1586 8286
imp 8287 89
imp 8288 89
imp 329 8289
imp 8290 89
imp 8291 89
all 8292
imp 8293 89
imp 8294 89
all 8295
imp 8296 89
imp 1908 1988
imp 8298 89
imp 8299 89
imp 8297 8300
imp 8301 89
imp 8302 89
imp 8273 8303
imp 8304 89
imp 8305 89
all 8306
imp 8307 89
imp 8308 89
all 8309
imp 8310 89
imp 8311 89
all 8312
imp 8313 89
imp 8314 89
all 8315
imp 8316 89
imp 8272 8317
imp 8318 89
imp 8268 8319
imp 8320 89
imp 8321 89
all 8322
= 1533 17
imp 8324 89
all 8325
imp 8326 89
imp 8327 191
= 25 478
imp 8329 89
all 8330
imp 8331 89
= 1470 289
imp 1579 2105
imp 8334 89
imp 8335 89
imp 8333 8336
imp 8337 89
imp 8338 89
all 8339
imp 8340 89
imp 8341 89
all 8342
imp 8343 89
imp 8344 89
all 8345
imp 8346 89
imp 8347 89
all 8348
imp 8349 89
imp 8332 8350
imp 8351 89
imp 8328 8352
imp 8353 89
imp 8354 89
all 8355
imp 8356 89
spec 2410 127 3696
spec 8357 17 8358
imp 4990 89
all 8360
imp 8361 89
imp 2280 191
= 1893 273
imp 1506 8300
imp 8365 89
imp 8366 89
imp 8364 8367
imp 8368 89
imp 8369 89
all 8370
imp 8371 89
imp 8372 89
all 8373
imp 8374 89
imp 8375 89
all 8376
imp 8377 89
imp 8378 89
all 8379
imp 8380 89
imp 132 8381
imp 8382 89
imp 8363 8383
imp 8384 89
imp 8385 89
all 8386
= 412 17
imp 8388 89
all 8389
imp 8390 89
imp 8391 191
imp 8230 89
all 8393
imp 8394 89
= 1470 478
imp 2165 2105
imp 8397 89
imp 8398 89
imp 8396 8399
imp 8400 89
imp 8401 89
all 8402
imp 8403 89
imp 8404 89
all 8405
imp 8406 89
imp 8407 89
all 8408
imp 8409 89
imp 8410 89
all 8411
imp 8412 89
imp 8395 8413
imp 8414 89
imp 8392 8415
imp 8416 89
imp 8417 89
all 8418
imp 8419 89
spec 2410 5 3696
spec 8420 17 8421
imp 5327 89
all 8423
imp 8424 89
* 5 282
s 8426
+ 8427 1
= 8428 355
imp 8429 89
all 8430
imp 8431 89
+ 360 8426
= 127 8433
imp 8434 89
all 8435
imp 8436 89
imp 8437 89
imp 8432 8438
imp 8439 89
imp 349 8440
imp 835 8441
all 8442
all 8443
= 449 841
imp 8445 89
all 8446
imp 8447 89
+ 846 112
= 17 8449
imp 8450 89
all 8451
imp 8452 89
imp 8453 89
imp 8448 8454
imp 8455 89
imp 8456 89
imp 8444 8457
imp 8458 89
imp 8459 89
imp 329 8460
imp 8461 89
imp 8462 89
all 8463
imp 8464 89
imp 8465 89
all 8466
imp 8467 89
imp 8468 89
all 8469
imp 1337 8145
all 8471
all 8472
imp 8473 1413
imp 8474 89
imp 8475 89
imp 329 8476
imp 8477 89
imp 8478 89
all 8479
imp 8480 89
imp 8481 89
all 8482
imp 8483 89
imp 8484 89
all 8485
imp 8486 89
spec 2510 263 3696
spec 8487 112 8488
= 6611 831
imp 8490 89
all 8491
imp 8492 89
= 374 282
imp 8494 89
all 8495
imp 8496 89
imp 8497 513
= 283 263
imp 8499 89
all 8500
imp 8501 89
= 313 277
imp 441 597
imp 8504 89
imp 8505 89
imp 556 8506
imp 8507 89
imp 8508 89
imp 8503 8509
imp 8510 89
imp 8511 89
all 8512
imp 8513 89
imp 8514 89
all 8515
imp 8516 89
imp 8517 89
all 8518
imp 8519 89
imp 8520 89
all 8521
imp 8522 89
imp 8502 8523
imp 8524 89
imp 8498 8525
imp 8526 89
imp 1549 3602
all 8528
all 8529
imp 8530 2626
imp 8531 89
imp 8532 89
imp 329 8533
imp 8534 89
imp 8535 89
all 8536
imp 8537 89
imp 8538 89
all 8539
imp 8540 89
imp 8541 3634
imp 8542 89
imp 8543 89
imp 8527 8544
imp 8545 89
imp 8546 89
imp 3586 8547
imp 8548 89
imp 8549 89
imp 3495 8550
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
imp 8564 89
all 8565
imp 8566 89
imp 8493 8567
imp 8493 89
imp 8569 191
imp 8570 89
imp 8568 8571
imp 8572 89
imp 8573 89
all 8574
imp 8575 89
imp 8174 89
all 8577
* 168 282
s 8579
= 7 8580
imp 8581 89
all 8582
imp 8583 89
* 1 8580
+ 8585 5
= 291 8586
imp 8587 89
all 8588
imp 8589 89
imp 8590 89
imp 8584 8591
imp 8592 89
imp 8593 89
all 8594
imp 8595 89
= 284 342
imp 8597 89
all 8598
imp 8599 89
imp 8600 89
imp 340 8601
imp 8602 89
imp 8603 89
all 8604
imp 8605 89
all 8606
spec 1016 831 3696
spec 8607 277 8608
spec 8596 263 8609
= 6644 289
imp 8611 89
all 8612
imp 8613 89
= 374 291
imp 8615 89
all 8616
imp 8617 89
imp 8618 513
= 3480 263
imp 8620 89
all 8621
imp 8622 89
= 3502 277
imp 3562 597
imp 8625 89
imp 8626 89
imp 556 8627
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
imp 560 3358
all 8649
all 8650
imp 8651 580
imp 8652 89
imp 8653 89
imp 329 8654
imp 8655 89
imp 8656 89
all 8657
imp 8658 89
imp 8659 89
all 8660
imp 8661 89
imp 8662 3390
imp 8663 89
imp 8664 89
imp 8648 8665
imp 8666 89
imp 8667 89
imp 3342 8668
imp 8669 89
imp 8670 89
imp 3250 8671
imp 8672 89
imp 8673 89
all 8674
imp 8675 89
imp 8676 89
all 8677
imp 8678 89
imp 8679 89
all 8680
imp 8681 89
imp 8682 89
all 8683
imp 8684 89
imp 8685 89
all 8686
imp 8687 89
imp 8614 8688
imp 8614 89
imp 8690 191
imp 8691 89
imp 8689 8692
imp 8693 89
imp 8694 89
all 8695
imp 8696 89
* 277 478
* 8698 273
* 8699 263
= 8700 691
imp 8701 89
imp 3631 8702
imp 8703 89
imp 8704 89
imp 8541 8705
imp 8706 89
imp 8707 89
imp 8527 8708
imp 8709 89
imp 8710 89
imp 3586 8711
imp 8712 89
imp 8713 89
imp 3495 8714
imp 8715 89
imp 8716 89
all 8717
imp 8718 89
imp 8719 89
all 8720
imp 8721 89
imp 8722 89
all 8723
imp 8724 89
imp 8725 89
all 8726
imp 8727 89
imp 8728 89
all 8729
imp 8730 89
imp 8493 8731
= 691 0
imp 8569 8733
imp 8734 89
imp 8732 8735
imp 8736 89
spec 8695 691 3696
+ 289 277
= 8739 291
imp 288 8740
= 277 0
imp 298 8742
imp 8743 89
imp 8741 8744
imp 8745 89
= 7867 289
imp 8747 89
all 8748
imp 8749 89
imp 8750 513
= 2526 831
imp 8752 89
all 8753
imp 8754 89
= 4144 291
imp 8071 5260
imp 8757 89
imp 8758 89
imp 8756 8759
imp 8760 89
imp 8761 89
all 8762
imp 8763 89
imp 8764 89
all 8765
imp 8766 89
imp 8767 89
all 8768
imp 8769 89
imp 8770 89
all 8771
imp 8772 89
imp 8755 8773
imp 8774 89
imp 8751 8775
imp 8776 89
* 478 273
* 8778 263
* 8779 127
= 8780 691
imp 8781 89
imp 688 8782
imp 8783 89
imp 8784 89
imp 5295 8785
imp 8786 89
imp 8787 89
imp 8777 8788
imp 8789 89
imp 8790 89
imp 508 8791
imp 8792 89
imp 8793 89
imp 8746 8794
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
spec 8729 127 3696
+ 831 478
= 8810 282
imp 4126 8811
= 478 0
imp 4133 8813
imp 8814 89
imp 8812 8815
imp 8816 89
= 273 0
imp 4142 8818
* 59 289
= 8820 17
imp 8821 89
imp 477 8822
imp 8823 89
imp 8824 89
imp 4193 8825
imp 8826 89
imp 8827 89
imp 4169 8828
imp 8829 89
imp 8830 89
imp 4145 8831
imp 8832 89
imp 8833 89
all 8834
imp 8835 89
imp 8836 89
all 8837
imp 8838 89
imp 8839 89
all 8840
imp 8841 89
imp 8842 89
all 8843
imp 8844 89
imp 4126 8845
imp 8846 89
imp 8819 8847
imp 8848 89
= 7460 831
imp 8850 89
all 8851
imp 8852 89
imp 8853 513
= 2994 277
imp 8855 89
all 8856
imp 8857 89
= 3016 282
= 374 566
imp 8860 89
all 8861
imp 8862 89
+ 571 263
= 17 8864
imp 8865 89
all 8866
imp 8867 89
imp 8868 89
imp 8863 8869
imp 8870 89
imp 8871 89
imp 563 8872
imp 8873 89
imp 8874 89
imp 329 8875
imp 8876 89
imp 8877 89
all 8878
imp 8879 89
imp 8880 89
all 8881
imp 8882 89
imp 8883 4910
imp 8884 89
imp 8885 89
imp 8859 8886
imp 8887 89
imp 8888 89
all 8889
imp 8890 89
imp 8891 89
all 8892
imp 8893 89
imp 8894 89
all 8895
imp 8896 89
imp 8897 89
all 8898
imp 8899 89
imp 8858 8900
imp 8901 89
imp 8854 8902
imp 8903 89
* 273 263
* 8905 127
* 8906 112
* 273 17
* 8908 5
* 8909 1
= 8907 8910
imp 8911 89
imp 4262 8912
imp 8913 89
imp 8914 89
imp 4958 8915
imp 8916 89
imp 8917 89
imp 8904 8918
imp 8919 89
imp 8920 89
imp 8849 8921
imp 8922 89
imp 8923 89
imp 8817 8924
imp 8925 89
imp 8926 89
all 8927
imp 8928 89
imp 8929 89
all 8930
imp 8931 89
imp 8932 89
all 8933
imp 8934 89
spec 8806 112 3696
+ 277 273
= 8937 289
imp 2998 8938
imp 3005 8818
imp 8940 89
imp 8939 8941
imp 8942 89
imp 3014 7821
* 59 831
= 8945 17
imp 8946 89
imp 477 8947
imp 8948 89
imp 8949 89
imp 3076 8950
imp 8951 89
imp 8952 89
imp 3041 8953
imp 8954 89
imp 8955 89
imp 3017 8956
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
imp 8967 89
all 8968
imp 8969 89
imp 2998 8970
imp 8971 89
imp 8944 8972
imp 8973 89
= 1533 277
imp 8975 89
all 8976
imp 8977 89
imp 8978 299
= 515 478
imp 8980 89
all 8981
imp 8982 89
= 520 289
imp 591 1620
imp 8985 89
imp 8986 89
imp 1579 8987
imp 8988 89
imp 8989 89
imp 8984 8990
imp 8991 89
imp 8992 89
all 8993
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
imp 8983 9004
imp 9005 89
imp 8979 9006
imp 9007 89
* 263 127
* 9009 112
* 9010 17
* 9009 5
* 9012 1
= 9011 9013
imp 9014 89
imp 3145 9015
imp 9016 89
imp 9017 89
imp 3130 9018
imp 9019 89
imp 9020 89
imp 9008 9021
imp 9022 89
imp 9023 89
imp 8974 9024
imp 9025 89
imp 9026 89
imp 8943 9027
imp 9028 89
imp 9029 89
all 9030
imp 9031 89
imp 9032 89
all 9033
imp 9034 89
spec 8933 17 3696
+ 478 263
= 9037 831
imp 2522 9038
imp 2530 7821
imp 9040 89
imp 9039 9041
imp 9042 89
imp 2539 299
imp 2577 8987
imp 9045 89
imp 9046 89
imp 2541 9047
imp 9048 89
imp 9049 89
all 9050
imp 9051 89
imp 9052 89
all 9053
imp 9054 89
imp 9055 89
all 9056
imp 9057 89
imp 9058 89
all 9059
imp 9060 89
imp 2522 9061
imp 9062 89
imp 9044 9063
imp 9064 89
= 8263 478
imp 9066 89
all 9067
imp 9068 89
imp 9069 310
= 2607 273
imp 9071 89
all 9072
imp 9073 89
= 2612 831
imp 8297 8074
imp 9076 89
imp 9077 89
imp 9075 9078
imp 9079 89
imp 9080 89
all 9081
imp 9082 89
imp 9083 89
all 9084
imp 9085 89
imp 9086 89
all 9087
imp 9088 89
imp 9089 89
all 9090
imp 9091 89
imp 9074 9092
imp 9093 89
imp 9070 9094
imp 9095 89
imp 2680 1495
imp 9097 89
imp 9098 89
imp 329 9099
imp 9100 89
imp 9101 89
all 9102
imp 9103 89
imp 9104 89
all 9105
imp 9106 89
* 127 112
* 9108 17
* 9109 5
* 9109 1
= 9110 9111
imp 9112 89
imp 2706 9113
imp 9114 89
imp 9115 89
imp 9107 9116
imp 9117 89
imp 9118 89
imp 9096 9119
imp 9120 89
imp 9121 89
imp 9065 9122
imp 9123 89
imp 9124 89
imp 9043 9125
imp 9126 89
imp 9127 89
all 9128
imp 9129 89
spec 9033 5 3696
= 691 691
imp 9132 89
imp 8174 9133
imp 9134 89
imp 9135 89
imp 8159 9136
imp 9137 89
imp 9138 89
imp 8129 9139
imp 9140 89
imp 9141 89
imp 8095 9142
imp 9143 89
imp 9144 89
imp 8041 9145
imp 9146 89
spec 9128 1 3696
mp 8041 3696 3696
mp 8095 3696 3696
mp 8129 3696 3696
mp 8159 3696 3696
mp 8174 3696 3696
refl 691
law 9154
mp 9132 9153 9155
intro 9156
mp 9135 9152 9157
intro 9158
mp 9138 9151 9159
intro 9160
mp 9141 9150 9161
intro 9162
mp 9144 9149 9163
intro 9164
mp 9147 9148 9165
intro 9166
mp 9130 9131 9167
intro 9168
mp 9035 9036 9169
intro 9170
mp 8935 8936 9171
intro 9172
mp 8808 8809 9173
intro 9174
intro 9175
mp 8732 3696 9176
mp 8493 3696 3696
intro 9178
dne 9179
intro 9180
mp 8734 9177 9181
intro 9182
mp 8737 8738 9183
intro 9184
mp 8697 3696 9185
intro 9186
gen 9187
mp 8578 8610 9188
intro 9189
dne 9190
mp 8576 3696 9191
intro 9192
gen 9193
mp 8470 8489 9194
intro 9195
dne 9196
mp 8425 3696 9197
intro 9198
gen 9199
mp 8387 8422 9200
intro 9201
dne 9202
mp 8362 3696 9203
intro 9204
gen 9205
mp 8323 8359 9206
intro 9207
dne 9208
mp 8262 3696 9209
intro 9210
gen 9211
mp 8242 8261 9212
intro 9213
dne 9214
mp 2744 3696 9215
intro 9216
mp 8026 8225 9217
intro 9218
dne 9219
gen 9220
gen 9221
gen 9222
gen 9223
gen 9224
gen 9225
mp 2750 8021 9226
intro 9227
imp 2475 1783
imp 9229 89
imp 9230 89
imp 329 9231
imp 9232 89
imp 9233 89
all 9234
imp 9235 89
imp 9236 89
all 9237
imp 9238 89
imp 9239 89
all 9240
imp 9241 89
imp 2509 9242
all 9243
* 5 273
s 9245
+ 9246 1
= 9247 355
imp 9248 89
all 9249
imp 9250 89
+ 360 9245
= 127 9252
imp 9253 89
all 9254
imp 9255 89
imp 9256 89
imp 9251 9257
imp 9258 89
imp 349 9259
imp 903 9260
all 9261
all 9262
imp 9263 1756
imp 9264 89
imp 9265 89
imp 329 9266
imp 9267 89
imp 9268 89
all 9269
imp 9270 89
imp 9271 89
all 9272
imp 9273 89
imp 9274 89
all 9275
imp 9276 89
ind 2509
spec 9275 51 3696
spec 2441 1 3696
mp 2441 9279 9280
intro 9281
mp 9277 9278 9282
= 169 839
imp 9284 89
all 9285
imp 9286 89
* 5 277
s 9288
+ 9289 1
= 9290 355
imp 9291 89
all 9292
imp 9293 89
+ 360 9288
= 127 9295
imp 9296 89
all 9297
imp 9298 89
imp 9299 89
imp 9294 9300
imp 9301 89
imp 349 9302
imp 9287 9303
all 9304
all 9305
imp 4099 89
imp 9306 9307
imp 9308 89
imp 9309 89
imp 329 9310
imp 9311 89
imp 9312 89
all 9313
imp 9314 89
imp 9315 89
all 9316
imp 9317 89
imp 9318 89
all 9319
imp 9320 89
* 1 17
spec 9319 9322 3696
imp 1798 9303
all 9324
all 9325
imp 9326 1817
imp 9327 89
imp 9328 89
imp 329 9329
imp 9330 89
imp 9331 89
all 9332
imp 9333 89
imp 9334 89
all 9335
imp 9336 89
* 112 273
s 9338
+ 9339 1
= 9340 3182
imp 9341 89
all 9342
imp 9343 89
+ 3187 9338
= 17 9345
imp 9346 89
all 9347
imp 9348 89
imp 9349 89
imp 9344 9350
imp 9351 89
imp 9352 89
imp 9306 9353
imp 9354 89
imp 9355 89
imp 329 9356
imp 9357 89
imp 9358 89
all 9359
imp 9360 89
imp 9361 89
all 9362
imp 9363 89
imp 9337 9364
* 5 831
s 9366
+ 9367 1
= 9368 355
imp 9369 89
all 9370
imp 9371 89
+ 360 9366
= 127 9373
imp 9374 89
all 9375
imp 9376 89
imp 9377 89
imp 9372 9378
imp 9379 89
imp 349 9380
imp 1337 9381
all 9382
all 9383
imp 9384 1413
imp 9385 89
imp 9386 89
imp 329 9387
imp 9388 89
imp 9389 89
all 9390
imp 9391 89
imp 9392 89
all 9393
imp 9394 89
imp 1428 9381
all 9396
all 9397
* 112 478
s 9399
+ 9400 1
= 9401 1437
imp 9402 89
all 9403
imp 9404 89
+ 1442 9399
= 17 9406
imp 9407 89
all 9408
imp 9409 89
imp 9410 89
imp 9405 9411
imp 9412 89
imp 9413 89
imp 9398 9414
imp 9415 89
imp 9416 89
imp 329 9417
imp 9418 89
imp 9419 89
all 9420
imp 9421 89
imp 9422 89
all 9423
imp 9424 89
imp 9395 9425
all 9426
spec 2505 17 3696
spec 9427 5 9428
spec 9365 1 9429
mp 2472 9430 3696
mp 2502 9323 9431
intro 9432
mp 9321 3696 9433
intro 9434
gen 9435
mp 2508 3696 9436
intro 9437
dne 9438
intro 9439
gen 9440
mp 9244 9283 9441
gen 9442
mp 2511 9228 9443
intro 9444
* 127 273
s 9446
+ 9447 1
= 9448 3182
imp 9449 89
all 9450
imp 9451 89
+ 3187 9446
= 17 9453
imp 9454 89
all 9455
imp 9456 89
imp 9457 89
imp 9452 9458
imp 9459 89
imp 9460 89
imp 9306 9461
imp 9462 89
imp 9463 89
imp 329 9464
imp 9465 89
imp 9466 89
all 9467
imp 9468 89
imp 9469 89
all 9470
imp 9471 89
= 169 803
imp 9473 89
all 9474
imp 9475 89
imp 9476 9381
all 9477
all 9478
* 263 478
s 9480
+ 9481 1
= 9482 4621
imp 9483 89
all 9484
imp 9485 89
+ 4626 9480
= 17 9487
imp 9488 89
all 9489
imp 9490 89
imp 9491 89
imp 9486 9492
imp 9493 89
imp 9494 89
imp 9479 9495
imp 9496 89
imp 9497 89
imp 329 9498
imp 9499 89
imp 9500 89
all 9501
imp 9502 89
imp 9503 89
all 9504
imp 9505 89
imp 9476 6538
all 9507
all 9508
imp 9509 89
imp 9494 9510
imp 9511 89
imp 9512 89
all 9513
imp 9514 89
imp 9515 89
all 9516
= 449 5330
imp 9518 89
all 9519
imp 9520 89
+ 5335 112
= 17 9522
imp 9523 89
all 9524
imp 9525 89
imp 9526 89
imp 9521 9527
imp 9528 89
imp 6524 6570
all 9530
all 9531
imp 9532 89
imp 9529 9533
imp 9534 89
imp 9535 89
all 9536
imp 9537 89
imp 9538 89
all 9539
imp 9540 89
* 17 127
spec 1366 256 6606
spec 9541 9542 9543
* 5 289
s 9545
+ 9546 1
= 9547 355
imp 9548 89
all 9549
imp 9550 89
+ 360 9545
= 127 9552
imp 9553 89
all 9554
imp 9555 89
imp 9556 89
imp 9551 9557
imp 9558 89
imp 349 9559
imp 6524 9560
all 9561
all 9562
* 273 277
s 9564
+ 9565 1
= 9566 5330
imp 9567 89
all 9568
imp 9569 89
+ 5335 9564
= 17 9571
imp 9572 89
all 9573
imp 9574 89
imp 9575 89
imp 9570 9576
imp 9577 89
imp 9578 89
imp 9563 9579
imp 9580 89
imp 9581 89
imp 329 9582
imp 9583 89
imp 9584 89
all 9585
imp 9586 89
imp 9587 89
all 9588
imp 9589 89
imp 6569 8441
all 9591
all 9592
* 478 831
s 9594
+ 9595 1
= 9596 6552
imp 9597 89
all 9598
imp 9599 89
+ 6557 9594
= 17 9601
imp 9602 89
all 9603
imp 9604 89
imp 9605 89
imp 9600 9606
imp 9607 89
imp 9608 89
imp 9593 9609
imp 9610 89
imp 9611 89
imp 329 9612
imp 9613 89
imp 9614 89
all 9615
imp 9616 89
imp 9617 89
all 9618
imp 9619 89
= 112 322
imp 9621 89
all 9622
imp 9623 89
imp 9624 89
imp 321 9625
imp 9626 89
= 263 342
imp 9628 89
all 9629
imp 9630 89
imp 9631 89
imp 340 9632
imp 9633 89
= 263 9552
imp 9635 89
all 9636
imp 9637 89
imp 9638 89
imp 9551 9639
imp 9640 89
imp 9634 9641
imp 6524 9642
all 9643
all 9644
= 112 9571
imp 9646 89
all 9647
imp 9648 89
imp 9649 89
imp 9570 9650
imp 9651 89
imp 9652 89
imp 9645 9653
imp 9654 89
imp 9655 89
imp 9627 9656
imp 9657 89
imp 9658 89
all 9659
imp 9660 89
spec 9618 5 3696
spec 9659 1 3696
= 317 6866
imp 9664 89
all 9665
imp 9666 89
+ 6871 51
= 127 9668
imp 9669 89
all 9670
imp 9671 89
imp 9672 89
imp 9667 9673
imp 9674 89
= 231 450
imp 9676 89
all 9677
imp 9678 89
imp 6883 6918
spec 9508 0 3696
spec 9680 51 9681
spec 235 263 3696
mp 9679 9682 9683
mp 9675 9684 3696
mp 329 3696 9685
= 5 478
imp 9687 89
* 353 263
s 9689
= 9368 9690
imp 9691 89
all 9692
imp 9693 89
* 1 9690
+ 9695 9366
= 273 9696
imp 9697 89
all 9698
imp 9699 89
imp 9700 89
imp 9694 9701
imp 9702 89
+ 353 1
= 9704 803
imp 9705 89
all 9706
imp 9707 89
= 7290 1479
imp 9709 89
all 9710
imp 9711 89
= 7 6945
imp 9713 89
all 9714
imp 9715 89
+ 6950 5
= 478 9717
imp 9718 89
all 9719
imp 9720 89
imp 9721 89
imp 9716 9722
imp 9723 89
= 7 733
imp 9725 89
all 9726
imp 9727 89
+ 738 5
= 263 9729
imp 9730 89
all 9731
imp 9732 89
imp 9733 89
imp 9728 9734
imp 9735 89
imp 9724 9736
imp 9712 9737
* 1 277
imp 1352 6537
imp 6569 9740
all 9741
spec 9742 6 3696
spec 9738 9739 9743
= 449 5
imp 9745 89
all 9746
imp 9747 89
= 7290 6
imp 9749 89
all 9750
imp 9751 89
imp 9748 9752
spec 175 6 3696
spec 9753 478 9754
mp 445 9755 3696
mp 9708 9744 9756
= 449 831
imp 9758 89
all 9759
imp 9760 89
= 7 6930
imp 9762 89
all 9763
imp 9764 89
+ 6935 5
= 478 9766
imp 9767 89
all 9768
imp 9769 89
imp 9770 89
imp 9765 9771
imp 9772 89
= 9547 6945
imp 9774 89
all 9775
imp 9776 89
+ 6950 9545
= 478 9778
imp 9779 89
all 9780
imp 9781 89
imp 9782 89
imp 9777 9783
imp 9784 89
imp 9773 9785
imp 9761 9786
* 353 478
s 9788
= 8428 9789
imp 9790 89
all 9791
imp 9792 89
* 1 9789
+ 9794 8426
= 277 9795
imp 9796 89
all 9797
imp 9798 89
imp 9799 89
imp 9793 9800
imp 9801 89
imp 1352 9802
imp 799 9803
all 9804
spec 9805 5 3696
spec 9787 1 9806
mp 445 9807 3696
all 9742
imp 2286 1385
all 9810
all 9811
= 449 1479
imp 9813 89
all 9814
imp 9815 89
imp 1279 9773
imp 9816 9817
imp 9812 9818
* 168 831
s 9820
= 7 9821
imp 9822 89
all 9823
imp 9824 89
* 1 9821
+ 9826 5
= 289 9827
imp 9828 89
all 9829
imp 9830 89
imp 9831 89
imp 9825 9832
imp 9833 89
imp 9834 1352
imp 1953 9835
all 9836
all 9837
imp 6537 1352
imp 6569 9839
imp 9838 9840
all 9841
* 168 289
s 9843
= 7 9844
imp 9845 89
all 9846
imp 9847 89
* 1 9844
+ 9849 5
= 282 9850
imp 9851 89
all 9852
imp 9853 89
imp 9854 89
imp 9848 9855
imp 9856 89
imp 9857 1384
imp 1171 9858
all 9859
all 9860
imp 1186 1384
imp 1392 9862
imp 9861 9863
all 9864
all 9865
= 289 1179
imp 9867 89
all 9868
imp 9869 89
imp 9870 89
imp 1177 9871
imp 9872 89
imp 8593 9873
imp 1171 9874
all 9875
all 9876
= 277 1298
imp 9878 89
all 9879
imp 9880 89
imp 9881 89
imp 1296 9882
imp 9883 89
imp 9884 9834
imp 1392 9885
imp 9877 9886
all 9887
all 9888
all 9889
* 168 291
s 9891
= 7 9892
imp 9893 89
all 9894
imp 9895 89
* 1 9892
+ 9897 5
= 284 9898
imp 9899 89
all 9900
imp 9901 89
imp 9902 89
imp 9896 9903
imp 9904 89
imp 9905 1186
imp 1171 9906
all 9907
all 9908
imp 1399 9857
imp 1392 9910
imp 9909 9911
all 9912
all 9913
all 9914
all 9915
= 312 1377
imp 9917 89
all 9918
imp 9919 89
imp 9920 89
imp 1375 9921
imp 9922 89
imp 9923 1186
imp 1171 9924
all 9925
all 9926
= 291 1179
imp 9928 89
all 9929
imp 9930 89
imp 9931 89
imp 1177 9932
imp 9933 89
imp 1399 9934
imp 1392 9935
imp 9927 9936
all 9937
all 9938
all 9939
all 9940
all 9941
spec 1408 263 3696
spec 9942 127 9943
spec 9916 112 9944
spec 9890 17 9945
spec 9866 839 9946
spec 9842 5 9947
spec 9819 1 9948
mp 9809 9949 3696
mp 9476 9950 3696
mp 349 9951 3696
mp 6537 9808 9952
mp 9703 9757 9953
intro 9954
= 25 277
imp 9956 89
all 9957
imp 9958 89
= 17 1
imp 9960 89
imp 9961 9748
imp 121 9962
spec 210 5 3696
spec 9963 478 9964
= 449 6
imp 9966 89
all 9967
imp 9968 89
imp 9969 121
spec 949 5 3696
spec 9970 478 9971
mp 9476 9972 3696
mp 9959 9965 9973
mp 9688 9974 3696
mp 445 9955 9975
mp 9380 3696 9976
intro 9977
* 17 289
s 9979
+ 9980 1
s 6
* 9982 127
s 9983
= 9981 9984
imp 9985 89
all 9986
imp 9987 89
* 1 9984
+ 9989 9979
= 263 9990
imp 9991 89
all 9992
imp 9993 89
imp 9994 89
imp 9988 9995
imp 9996 89
= 1 17
refl 5
law 9999
subst 9998 5 478 3696 10000
* 2290 127
s 10002
= 9547 10003
imp 10004 89
all 10005
imp 10006 89
* 1 10003
+ 10008 9545
= 263 10009
imp 10010 89
all 10011
imp 10012 89
imp 10013 89
imp 10007 10014
imp 10015 89
* 803 112
s 10017
= 7 10018
imp 10019 89
all 10020
imp 10021 89
* 1 10018
+ 10023 5
= 127 10024
imp 10025 89
all 10026
imp 10027 89
imp 10028 89
imp 10022 10029
imp 10030 89
= 1533 10018
imp 10032 89
all 10033
imp 10034 89
+ 10023 478
= 127 10036
imp 10037 89
all 10038
imp 10039 89
imp 10040 89
imp 10035 10041
imp 10042 89
* 1479 127
s 10044
= 7460 10045
imp 10046 89
all 10047
imp 10048 89
* 1 10045
+ 10050 277
= 263 10051
imp 10052 89
all 10053
imp 10054 89
imp 10055 89
imp 10049 10056
imp 10057 89
= 7 10045
imp 10059 89
all 10060
imp 10061 89
+ 10050 5
= 263 10063
imp 10064 89
all 10065
imp 10066 89
imp 10067 89
imp 10062 10068
imp 10069 89
= 478 1
imp 10070 10071
imp 10058 10072
* 645 263
s 10074
= 169 10075
imp 10076 89
all 10077
imp 10078 89
* 1 10075
+ 10080 17
= 273 10081
imp 10082 89
all 10083
imp 10084 89
imp 10085 89
imp 10079 10086
imp 10087 89
= 7 10075
imp 10089 89
all 10090
imp 10091 89
+ 10080 5
= 273 10093
imp 10094 89
all 10095
imp 10096 89
imp 10097 89
imp 10092 10098
imp 10099 89
imp 10100 104
imp 10088 10101
all 10102
imp 9773 104
imp 6943 10104
all 10105
all 10106
= 277 265
imp 10108 89
all 10109
imp 10110 89
imp 10111 89
imp 262 10112
imp 10113 89
= 277 1272
imp 10115 89
all 10116
imp 10117 89
imp 10118 89
imp 1271 10119
imp 10120 89
imp 10121 104
imp 10114 10122
all 10123
all 10124
all 10125
spec 1285 112 3696
spec 10126 17 10127
spec 10107 478 10128
spec 10103 273 10129
spec 10073 1 10130
* 803 263
s 10132
= 1533 10133
imp 10134 89
all 10135
imp 10136 89
* 1 10133
+ 10138 478
= 273 10139
imp 10140 89
all 10141
imp 10142 89
imp 10143 89
imp 10137 10144
imp 10145 89
* 1479 273
s 10147
= 7 10148
imp 10149 89
all 10150
imp 10151 89
* 1 10148
+ 10153 5
= 478 10154
imp 10155 89
all 10156
imp 10157 89
imp 10158 89
imp 10152 10159
imp 10160 89
imp 10161 10070
imp 7871 10162
spec 9742 478 3696
spec 10163 273 10164
mp 7866 10165 7906
mp 10146 10166 3696
mp 10043 10131 10167
= 169 1100
imp 10169 89
all 10170
imp 10171 89
* 1 1100
+ 10173 17
= 263 10174
imp 10175 89
all 10176
imp 10177 89
imp 10178 89
imp 10172 10179
imp 10180 89
subst 10181 5 478 3696 3696
mp 10031 10168 10182
subst 10016 273 1 10183 3696
subst 9997 478 5 10001 10184
mp 9380 3696 10185
intro 10186
mp 9688 9978 10187
intro 10188
dne 10189
intro 10190
intro 10191
gen 10192
gen 10193
mp 9479 3696 10194
mp 9494 10195 3696
intro 10196
mp 9497 9686 10197
intro 10198
mp 9500 9663 10199
intro 10200
mp 9661 9662 10201
intro 10202
intro 10203
mp 9509 3696 3696
intro 10205
intro 10206
mp 9511 3696 10207
intro 10208
dne 10209
mp 9509 10204 10210
intro 10211
mp 9494 3696 3696
intro 10213
intro 10214
mp 9511 3696 10215
intro 10216
dne 10217
mp 9494 10212 10218
intro 10219
mp 9512 10220 3696
mp 9620 3696 10221
intro 10222
gen 10223
mp 9514 3696 10224
intro 10225
dne 10226
mp 9590 3696 10227
intro 10228
gen 10229
mp 9517 9544 10230
intro 10231
dne 10232
intro 10233
mp 1333 3696 3696
intro 10235
intro 10236
mp 2462 3696 10237
intro 10238
dne 10239
mp 1333 10234 10240
intro 10241
mp 2461 3696 3696
intro 10243
intro 10244
mp 2462 3696 10245
intro 10246
dne 10247
mp 2461 10242 10248
intro 10249
mp 2463 3696 3696
intro 10251
intro 10252
mp 2465 3696 10253
intro 10254
dne 10255
mp 2463 10250 10256
intro 10257
mp 329 3696 3696
intro 10259
intro 10260
mp 2465 3696 10261
intro 10262
dne 10263
mp 329 10258 10264
intro 10265
mp 2466 10266 3696
mp 9506 3696 10267
intro 10268
gen 10269
mp 2468 3696 10270
intro 10271
dne 10272
mp 9472 3696 10273
intro 10274
gen 10275
mp 2471 3696 10276
intro 10277
dne 10278
intro 10279
gen 10280
gen 10281
gen 10282
mp 2506 9445 10283
intro 10284
= 51 322
imp 10286 89
all 10287
imp 10288 89
imp 10289 89
imp 321 10290
imp 10291 89
= 51 342
imp 10293 89
all 10294
imp 10295 89
imp 10296 89
imp 340 10297
imp 10298 89
* 5 127
s 10300
+ 10301 1
= 10302 355
imp 10303 89
all 10304
imp 10305 89
+ 360 10300
= 51 10307
imp 10308 89
all 10309
imp 10310 89
imp 10311 89
imp 10306 10312
imp 10313 89
imp 10299 10314
imp 903 10315
all 10316
all 10317
imp 10292 89
imp 10318 10319
imp 10320 89
imp 10321 89
imp 10292 10322
imp 10323 89
imp 10324 89
all 10325
imp 10326 89
spec 2439 51 3696
* 51 51
s 10329
= 317 10330
imp 10331 89
all 10332
imp 10333 89
* 1 10330
+ 10335 51
= 51 10336
imp 10337 89
all 10338
imp 10339 89
imp 10340 89
imp 10334 10341
imp 10342 89
* 168 51
s 10344
= 7 10345
imp 10346 89
all 10347
imp 10348 89
* 1 10345
+ 10350 5
= 51 10351
imp 10352 89
all 10353
imp 10354 89
imp 10355 89
imp 10349 10356
imp 10357 89
* 5 112
s 10359
+ 10360 1
* 353 51
s 10362
= 10361 10363
imp 10364 89
all 10365
imp 10366 89
* 1 10363
+ 10368 10359
= 51 10369
imp 10370 89
all 10371
imp 10372 89
imp 10373 89
imp 10367 10374
imp 10375 89
imp 10358 10376
imp 903 10377
all 10378
all 10379
imp 10343 89
imp 10380 10381
imp 10382 89
imp 10383 89
imp 10343 10384
imp 10385 89
spec 10325 51 3696
+ 316 0
= 10388 10330
spec 10332 0 3696
= 10388 1
+ 51 51
= 1 10330
= 10330 1
= 1 10392
= 10392 1
+ 51 0
s 10397
= 10398 193
add0 51
law 10400
refl 10398
law 10402
subst 10399 10397 51 10401 10403
addS 51 0
law 10405
subst 10396 10398 316 10404 10406
refl 10392
law 10408
subst 10395 10392 316 10407 10409
= 10330 193
spec 56 51 3696
refl 10330
law 10413
subst 10411 10329 51 10412 10414
subst 10394 316 10392 10410 10415
subst 10393 10330 10392 10416 10414
+ 10392 0
add0 10392
law 10419
+ 1 0
= 10388 10421
refl 10388
law 10423
subst 10422 316 10392 10410 10424
subst 10391 10418 10392 10420 10425
subst 10391 10392 10330 10417 10426
mp 10389 10390 10427
intro 10428
mp 10334 3696 10429
* 0 10330
+ 10431 51
= 51 10432
spec 10338 0 3696
= 1 10432
= 10432 1
+ 0 51
spec 3 51 3696
+ 1 51
= 10432 10439
= 10431 1
* 0 10392
spec 49 10392 3696
= 10431 48
refl 10431
law 10445
subst 10444 10330 10392 10416 10446
subst 10441 10442 0 10443 10447
refl 10432
law 10449
subst 10440 10431 0 10448 10450
subst 10436 10437 51 10438 10451
subst 10435 10432 51 10452 10450
mp 10433 10434 10453
intro 10454
mp 10340 10430 10455
intro 10456
mp 10343 3696 10457
= 169 17
imp 10459 89
all 10460
imp 10461 89
spec 181 5 3696
= 2 17
imp 10464 89
all 10465
imp 10466 89
= 449 0
imp 10468 89
all 10469
imp 10470 89
imp 97 9748
imp 10471 10472
imp 108 7337
imp 8391 10474
all 10475
spec 125 6 3696
spec 10476 0 10477
spec 10473 5 10478
mp 903 10479 3696
spec 97 5 3696
mp 10467 10480 10481
mp 10462 10463 10482
intro 10483
dne 10484
intro 10485
intro 10486
gen 10487
gen 10488
mp 10380 3696 10489
mp 10343 10490 10457
intro 10491
mp 10383 10458 10492
intro 10493
mp 10386 10387 10494
intro 10495
mp 10327 10328 10496
intro 10497
gen 10498
mp 2442 10285 10499
intro 10500
= 7290 17
imp 10502 89
all 10503
imp 10504 89
imp 10505 191
= 25 256
imp 10507 89
all 10508
imp 10509 89
= 1470 450
= 374 2292
imp 10512 89
all 10513
imp 10514 89
+ 2297 263
= 17 10516
imp 10517 89
all 10518
imp 10519 89
imp 10520 89
imp 10515 10521
imp 10522 89
imp 10523 89
imp 2289 10524
imp 10525 89
imp 10526 89
imp 329 10527
imp 10528 89
imp 10529 89
all 10530
imp 10531 89
imp 10532 89
all 10533
imp 10534 89
imp 10535 2105
imp 10536 89
imp 10537 89
imp 10511 10538
imp 10539 89
imp 10540 89
all 10541
imp 10542 89
imp 10543 89
all 10544
imp 10545 89
imp 10546 89
all 10547
imp 10548 89
imp 10549 89
all 10550
imp 10551 89
imp 10510 10552
imp 10553 89
imp 10506 10554
imp 10555 89
imp 10556 89
all 10557
imp 10558 89
all 10559
imp 2410 10560
all 10561
imp 922 191
= 25 0
imp 10564 89
all 10565
imp 10566 89
= 1470 0
= 374 238
imp 10569 89
all 10570
imp 10571 89
+ 243 263
= 17 10573
imp 10574 89
all 10575
imp 10576 89
imp 10577 89
imp 10572 10578
imp 10579 89
imp 10580 89
imp 906 10581
imp 10582 89
imp 10583 89
imp 329 10584
imp 10585 89
imp 10586 89
all 10587
imp 10588 89
imp 10589 89
all 10590
imp 10591 89
imp 10592 2105
imp 10593 89
imp 10594 89
imp 10568 10595
imp 10596 89
imp 10597 89
all 10598
imp 10599 89
imp 10600 89
all 10601
imp 10602 89
imp 10603 89
all 10604
imp 10605 89
imp 10606 89
all 10607
imp 10608 89
imp 10567 10609
imp 10610 89
imp 10563 10611
imp 10612 89
imp 10613 89
all 10614
imp 10615 89
all 10616
ind 2410
imp 926 792
imp 216 89
all 10620
imp 10621 89
= 794 0
imp 10592 875
imp 10624 89
imp 10625 89
imp 10623 10626
imp 10627 89
imp 10628 89
all 10629
imp 10630 89
imp 10631 89
all 10632
imp 10633 89
imp 10634 89
all 10635
imp 10636 89
imp 10637 89
all 10638
imp 10639 89
imp 10622 10640
imp 10641 89
imp 10619 10642
imp 10643 89
spec 10614 0 3696
imp 926 10644
spec 898 0 3696
spec 10646 1 10647
= 0 1
imp 10649 89
imp 10650 926
imp 97 10651
spec 210 0 3696
spec 10652 1 10653
spec 97 1 3696
mp 97 10654 10655
subst 191 0 1 3696 8218
mp 191 3696 10657
intro 10658
mp 10650 10656 10659
mp 926 10648 10660
mp 10644 10645 10661
intro 10662
mp 10616 3696 10663
intro 10664
imp 926 1657
imp 10592 2249
imp 10667 89
imp 10668 89
imp 10623 10669
imp 10670 89
imp 10671 89
all 10672
imp 10673 89
imp 10674 89
all 10675
imp 10676 89
imp 10677 89
all 10678
imp 10679 89
imp 10680 89
all 10681
imp 10682 89
imp 10622 10683
imp 10684 89
imp 10666 10685
imp 10686 89
spec 10614 51 3696
subst 7456 1 0 3696 7458
spec 1738 0 3696
subst 10687 0 1 10689 10690
mp 10687 10688 10691
intro 10692
mp 10616 3696 10693
intro 10694
mp 192 10665 10695
intro 10696
dne 10697
gen 10698
mp 10617 10618 10699
spec 198 1 3696
mp 192 10701 3696
= 2342 112
imp 10703 89
all 10704
imp 10705 89
imp 10706 191
= 113 411
imp 10708 89
all 10709
imp 10710 89
= 274 839
imp 2376 2217
imp 10713 89
imp 10714 89
imp 10712 10715
imp 10716 89
imp 10717 89
all 10718
imp 10719 89
imp 10720 89
all 10721
imp 10722 89
imp 10723 89
all 10724
imp 10725 89
imp 10726 89
all 10727
imp 10728 89
imp 10711 10729
imp 10730 89
imp 10707 10731
imp 10732 89
imp 10733 89
all 10734
imp 10735 89
= 374 17
imp 10737 89
all 10738
imp 10739 89
imp 10740 191
= 25 263
imp 10742 89
all 10743
imp 10744 89
= 1470 277
imp 556 2105
imp 10747 89
imp 10748 89
imp 10746 10749
imp 10750 89
imp 10751 89
all 10752
imp 10753 89
imp 10754 89
all 10755
imp 10756 89
imp 10757 89
all 10758
imp 10759 89
imp 10760 89
all 10761
imp 10762 89
imp 10745 10763
imp 10764 89
imp 10741 10765
imp 10766 89
imp 10767 89
all 10768
imp 10769 89
spec 10770 1 3696
= 2014 127
imp 10772 89
all 10773
imp 10774 89
imp 10775 191
= 128 373
imp 10777 89
all 10778
imp 10779 89
= 1893 803
imp 2055 8300
imp 10782 89
imp 10783 89
imp 10781 10784
imp 10785 89
imp 10786 89
all 10787
imp 10788 89
imp 10789 89
all 10790
imp 10791 89
imp 10792 89
all 10793
imp 10794 89
imp 10795 89
all 10796
imp 10797 89
imp 10780 10798
imp 10799 89
imp 10776 10800
imp 10801 89
imp 10802 89
all 10803
imp 10804 89
= 374 256
imp 10806 89
all 10807
imp 10808 89
imp 10809 191
= 449 263
imp 10811 89
all 10812
imp 10813 89
= 2281 277
imp 556 2320
imp 10816 89
imp 10817 89
imp 10815 10818
imp 10819 89
imp 10820 89
all 10821
imp 10822 89
imp 10823 89
all 10824
imp 10825 89
imp 10826 89
all 10827
imp 10828 89
imp 10829 89
all 10830
imp 10831 89
imp 10814 10832
imp 10833 89
imp 10810 10834
imp 10835 89
imp 10836 89
all 10837
= 8263 17
imp 10839 89
all 10840
imp 10841 89
imp 10842 191
= 1470 831
imp 8297 2105
imp 10845 89
imp 10846 89
imp 10844 10847
imp 10848 89
imp 10849 89
all 10850
imp 10851 89
imp 10852 89
all 10853
imp 10854 89
imp 10855 89
all 10856
imp 10857 89
imp 10858 89
all 10859
imp 10860 89
imp 8246 10861
imp 10862 89
imp 10843 10863
imp 10864 89
imp 10865 89
all 10866
imp 10867 89
spec 10868 6 3696
+ 4619 1
= 10870 263
imp 10871 89
all 10872
imp 10873 89
imp 10874 191
= 8232 450
imp 10876 89
all 10877
imp 10878 89
= 3228 1479
= 169 564
imp 10881 89
all 10882
imp 10883 89
imp 10884 369
all 10885
all 10886
s 1587
* 10888 5
s 10889
= 374 10890
imp 10891 89
all 10892
imp 10893 89
* 1 10890
+ 10895 263
= 17 10896
imp 10897 89
all 10898
imp 10899 89
imp 10900 89
imp 10894 10901
imp 10902 89
imp 10903 89
imp 10887 10904
imp 10905 89
imp 10906 89
imp 329 10907
imp 10908 89
imp 10909 89
all 10910
imp 10911 89
imp 10912 89
all 10913
imp 10914 89
imp 528 4947
imp 10916 89
imp 10917 89
imp 329 10918
imp 10919 89
imp 10920 89
all 10921
imp 10922 89
imp 10923 89
all 10924
imp 10925 89
imp 10926 1988
imp 10927 89
imp 10928 89
imp 10915 10929
imp 10930 89
imp 10931 89
imp 10880 10932
imp 10933 89
imp 10934 89
all 10935
imp 10936 89
imp 10937 89
all 10938
imp 10939 89
imp 10940 89
all 10941
imp 10942 89
imp 10943 89
all 10944
imp 10945 89
imp 10879 10946
imp 10947 89
imp 10875 10948
imp 10949 89
imp 10950 89
all 10951
imp 10952 89
imp 10775 216
imp 1908 2062
imp 10955 89
imp 10956 89
imp 2055 10957
imp 10958 89
imp 10959 89
imp 10781 10960
imp 10961 89
imp 10962 89
all 10963
imp 10964 89
imp 10965 89
all 10966
imp 10967 89
imp 10968 89
all 10969
imp 10970 89
imp 10971 89
all 10972
imp 10973 89
imp 10780 10974
imp 10975 89
imp 10954 10976
imp 10977 89
spec 10951 8 3696
= 10870 5
imp 10980 89
all 10981
imp 10982 89
= 18 0
imp 10983 10984
= 8 450
imp 10986 89
all 10987
imp 10988 89
= 794 1479
* 59 5241
= 10991 17
imp 10992 89
imp 477 10993
imp 10994 89
imp 10995 89
imp 866 10996
imp 10997 89
imp 10998 89
imp 10915 10999
imp 11000 89
imp 11001 89
imp 10990 11002
imp 11003 89
imp 11004 89
all 11005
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
imp 10989 11016
imp 11017 89
imp 10985 11018
imp 11019 89
= 1 127
refl 112
law 11022
subst 11021 112 168 3696 11023
= 374 112
imp 11025 89
all 11026
imp 11027 89
imp 11028 1887
= 274 277
imp 556 2192
imp 11031 89
imp 11032 89
imp 11030 11033
imp 11034 89
imp 11035 89
all 11036
imp 11037 89
imp 11038 89
all 11039
imp 11040 89
imp 11041 89
all 11042
imp 11043 89
imp 11044 89
all 11045
imp 11046 89
imp 8229 11047
imp 11048 89
imp 11029 11049
imp 11050 89
imp 8267 513
imp 1908 597
imp 11053 89
imp 11054 89
imp 8297 11055
imp 11056 89
imp 11057 89
imp 8273 11058
imp 11059 89
imp 11060 89
all 11061
imp 11062 89
imp 11063 89
all 11064
imp 11065 89
imp 11066 89
all 11067
imp 11068 89
imp 11069 89
all 11070
imp 11071 89
imp 8272 11072
imp 11073 89
imp 11052 11074
imp 11075 89
= 8263 411
imp 11077 89
all 11078
imp 11079 89
imp 11080 191
= 412 273
imp 11082 89
all 11083
imp 11084 89
= 1948 831
imp 8297 1991
imp 11087 89
imp 11088 89
imp 11086 11089
imp 11090 89
imp 11091 89
all 11092
imp 11093 89
imp 11094 89
all 11095
imp 11096 89
imp 11097 89
all 11098
imp 11099 89
imp 11100 89
all 11101
imp 11102 89
imp 11085 11103
imp 11104 89
imp 11081 11105
imp 11106 89
= 10870 411
imp 11108 89
all 11109
imp 11110 89
imp 11111 10564
= 412 450
imp 11113 89
all 11114
imp 11115 89
= 1948 1479
* 59 8031
= 11118 17
imp 11119 89
imp 477 11120
imp 11121 89
imp 11122 89
imp 1984 11123
imp 11124 89
imp 11125 89
imp 10915 11126
imp 11127 89
imp 11128 89
imp 11117 11129
imp 11130 89
imp 11131 89
all 11132
imp 11133 89
imp 11134 89
all 11135
imp 11136 89
imp 11137 89
all 11138
imp 11139 89
imp 11140 89
all 11141
imp 11142 89
imp 11116 11143
imp 11144 89
imp 11112 11145
imp 11146 89
imp 11107 11147
imp 11076 11148
= 1533 263
imp 11150 89
all 11151
imp 11152 89
imp 11153 1887
= 8232 478
imp 11155 89
all 11156
imp 11157 89
= 3228 289
imp 10926 1914
imp 11160 89
imp 11161 89
imp 1579 11162
imp 11163 89
imp 11164 89
imp 11159 11165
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
imp 11158 11179
imp 11180 89
imp 11154 11181
imp 11182 89
= 1533 373
imp 11184 89
all 11185
imp 11186 89
imp 11187 191
+ 803 112
= 11189 289
= 412 2030
imp 11191 89
all 11192
imp 11193 89
+ 2035 127
= 17 11195
imp 11196 89
all 11197
imp 11198 89
imp 11199 89
imp 11194 11200
imp 11201 89
imp 11202 89
imp 2027 11203
imp 11204 89
imp 11205 89
imp 329 11206
imp 11207 89
imp 11208 89
all 11209
imp 11210 89
imp 11211 89
all 11212
imp 11213 89
imp 11214 1988
imp 11215 89
imp 11216 89
imp 1579 11217
imp 11218 89
imp 11219 89
imp 11190 11220
imp 11221 89
imp 11222 89
all 11223
imp 11224 89
imp 11225 89
all 11226
imp 11227 89
imp 11228 89
all 11229
imp 11230 89
imp 11231 89
all 11232
imp 11233 89
imp 2605 11234
imp 11235 89
imp 11188 11236
imp 11237 89
+ 5328 1
= 11239 373
imp 11240 89
all 11241
imp 11242 89
imp 11243 216
= 374 839
imp 11245 89
all 11246
imp 11247 89
= 11189 645
= 169 3049
imp 11250 89
all 11251
imp 11252 89
imp 11253 369
all 11254
all 11255
s 304
* 11257 5
s 11258
= 374 11259
imp 11260 89
all 11261
imp 11262 89
* 1 11259
+ 11264 263
= 17 11265
imp 11266 89
all 11267
imp 11268 89
imp 11269 89
imp 11263 11270
imp 11271 89
imp 11272 89
imp 11256 11273
imp 11274 89
imp 11275 89
imp 329 11276
imp 11277 89
imp 11278 89
all 11279
imp 11280 89
imp 11281 89
all 11282
imp 11283 89
imp 11214 2062
imp 11285 89
imp 11286 89
imp 11284 11287
imp 11288 89
imp 11289 89
imp 11249 11290
imp 11291 89
imp 11292 89
all 11293
imp 11294 89
imp 11295 89
all 11296
imp 11297 89
imp 11298 89
all 11299
imp 11300 89
imp 11301 89
all 11302
imp 11303 89
imp 11248 11304
imp 11305 89
imp 11244 11306
imp 11307 89
imp 11238 11308
imp 11183 11309
all 11310
= 7460 112
imp 11312 89
all 11313
imp 11314 89
imp 11315 1887
= 113 277
imp 11317 89
all 11318
imp 11319 89
= 274 282
imp 8883 2192
imp 11322 89
imp 11323 89
imp 11321 11324
imp 11325 89
imp 11326 89
all 11327
imp 11328 89
imp 11329 89
all 11330
imp 11331 89
imp 11332 89
all 11333
imp 11334 89
imp 11335 89
all 11336
imp 11337 89
imp 11320 11338
imp 11339 89
imp 11316 11340
imp 11341 89
= 7460 256
imp 11343 89
all 11344
imp 11345 89
imp 11346 191
= 449 277
imp 11348 89
all 11349
imp 11350 89
= 2281 282
imp 8883 2320
imp 11353 89
imp 11354 89
imp 11352 11355
imp 11356 89
imp 11357 89
all 11358
imp 11359 89
imp 11360 89
all 11361
imp 11362 89
imp 11363 89
all 11364
imp 11365 89
imp 11366 89
all 11367
imp 11368 89
imp 11351 11369
imp 11370 89
imp 11347 11371
imp 11372 89
+ 6550 1
= 11374 256
imp 11375 89
all 11376
imp 11377 89
imp 11378 216
= 449 803
imp 11380 89
all 11381
imp 11382 89
= 2281 529
= 169 2550
imp 11385 89
all 11386
imp 11387 89
imp 11388 369
all 11389
all 11390
s 564
* 11392 5
s 11393
= 374 11394
imp 11395 89
all 11396
imp 11397 89
* 1 11394
+ 11399 263
= 17 11400
imp 11401 89
all 11402
imp 11403 89
imp 11404 89
imp 11398 11405
imp 11406 89
imp 11407 89
imp 11391 11408
imp 11409 89
imp 11410 89
imp 329 11411
imp 11412 89
imp 11413 89
all 11414
imp 11415 89
imp 11416 89
all 11417
imp 11418 89
imp 11419 2379
imp 11420 89
imp 11421 89
imp 11384 11422
imp 11423 89
imp 11424 89
all 11425
imp 11426 89
imp 11427 89
all 11428
imp 11429 89
imp 11430 89
all 11431
imp 11432 89
imp 11433 89
all 11434
imp 11435 89
imp 11383 11436
imp 11437 89
imp 11379 11438
imp 11439 89
imp 11373 11440
imp 11342 11441
all 11442
all 11443
spec 2405 127 3696
spec 11444 17 11445
spec 11311 5 11446
spec 11149 1 11447
mp 11051 11448 3696
mp 10836 11449 3696
subst 11020 168 112 11024 11450
mp 10978 10979 11451
intro 11452
mp 10953 3696 11453
intro 11454
gen 11455
mp 10838 10869 11456
intro 11457
dne 11458
mp 10805 3696 11459
intro 11460
gen 11461
mp 8419 10771 11462
intro 11463
dne 11464
mp 10736 3696 11465
intro 11466
gen 11467
mp 196 10702 11468
intro 11469
dne 11470
mp 10559 3696 11471
intro 11472
= 9704 5
imp 11474 89
all 11475
imp 11476 89
imp 11477 1657
= 8 168
imp 11479 89
all 11480
imp 11481 89
= 794 373
imp 6569 369
all 11484
all 11485
= 374 6552
imp 11487 89
all 11488
imp 11489 89
+ 6557 263
= 17 11491
imp 11492 89
all 11493
imp 11494 89
imp 11495 89
imp 11490 11496
imp 11497 89
imp 11498 89
imp 11486 11499
imp 11500 89
imp 11501 89
imp 329 11502
imp 11503 89
imp 11504 89
all 11505
imp 11506 89
imp 11507 89
all 11508
imp 11509 89
imp 11510 2249
imp 11511 89
imp 11512 89
imp 11483 11513
imp 11514 89
imp 11515 89
all 11516
imp 11517 89
imp 11518 89
all 11519
imp 11520 89
imp 11521 89
all 11522
imp 11523 89
imp 11524 89
all 11525
imp 11526 89
imp 11482 11527
imp 11528 89
imp 11478 11529
imp 11530 89
spec 10557 51 3696
= 7290 5
imp 11533 89
all 11534
imp 11535 89
imp 11536 1657
= 8 256
imp 11538 89
all 11539
imp 11540 89
= 794 450
imp 10535 2249
imp 11543 89
imp 11544 89
imp 11542 11545
imp 11546 89
imp 11547 89
all 11548
imp 11549 89
imp 11550 89
all 11551
imp 11552 89
imp 11553 89
all 11554
imp 11555 89
imp 11556 89
all 11557
imp 11558 89
imp 11541 11559
imp 11560 89
imp 11537 11561
imp 11562 89
spec 1738 6 3696
subst 11563 0 1 10689 11564
mp 11531 11532 11565
intro 11566
mp 10559 3696 11567
intro 11568
mp 192 11473 11569
intro 11570
dne 11571
gen 11572
intro 11573
gen 11574
mp 10562 10700 11575
mp 2411 10501 11576
intro 11577
imp 2135 89
= 112 17
imp 11580 89
= 17 112
imp 11582 89
= 112 1
imp 11584 89
imp 11585 7337
imp 1290 11586
spec 210 17 3696
spec 11587 112 11588
= 374 5
imp 11590 89
all 11591
imp 11592 89
imp 11593 89
imp 8247 89
all 11595
imp 11596 89
imp 11594 11597
spec 1742 112 3696
spec 11598 17 11599
mp 11579 11600 3696
mp 2140 11589 11601
= 1 112
refl 17
law 11604
subst 11603 17 112 3696 11605
mp 11580 3696 11606
intro 11607
mp 11583 11602 11608
imp 2018 10984
imp 1984 10996
imp 11611 89
imp 11612 89
imp 2055 11613
imp 11614 89
imp 11615 89
imp 2020 11616
imp 11617 89
imp 11618 89
all 11619
imp 11620 89
imp 11621 89
all 11622
imp 11623 89
imp 11624 89
all 11625
imp 11626 89
imp 11627 89
all 11628
imp 11629 89
imp 1222 11630
imp 11631 89
imp 11610 11632
imp 11633 89
imp 1942 1887
imp 1984 1914
imp 11636 89
imp 11637 89
imp 556 11638
imp 11639 89
imp 11640 89
imp 1949 11641
imp 11642 89
imp 11643 89
all 11644
imp 11645 89
imp 11646 89
all 11647
imp 11648 89
imp 11649 89
all 11650
imp 11651 89
imp 11652 89
all 11653
imp 11654 89
imp 1947 11655
imp 11656 89
imp 11635 11657
imp 11658 89
imp 1886 513
imp 556 11055
imp 11661 89
imp 11662 89
imp 1894 11663
imp 11664 89
imp 11665 89
all 11666
imp 11667 89
imp 11668 89
all 11669
imp 11670 89
imp 11671 89
all 11672
imp 11673 89
imp 11674 89
all 11675
imp 11676 89
imp 1892 11677
imp 11678 89
imp 11660 11679
imp 11680 89
+ 411 5
= 11682 263
= 8263 263
imp 11684 89
all 11685
imp 11686 89
imp 11687 310
= 8232 273
imp 11689 89
all 11690
imp 11691 89
= 3228 831
imp 10926 484
imp 11694 89
imp 11695 89
imp 8297 11696
imp 11697 89
imp 11698 89
imp 11693 11699
imp 11700 89
imp 11701 89
all 11702
imp 11703 89
imp 11704 89
all 11705
imp 11706 89
imp 11707 89
all 11708
imp 11709 89
imp 11710 89
all 11711
imp 11712 89
imp 11692 11713
imp 11714 89
imp 11688 11715
imp 11716 89
= 8263 373
imp 11718 89
all 11719
imp 11720 89
imp 11721 191
= 11189 831
imp 8297 11217
imp 11724 89
imp 11725 89
imp 11723 11726
imp 11727 89
imp 11728 89
all 11729
imp 11730 89
imp 11731 89
all 11732
imp 11733 89
imp 11734 89
all 11735
imp 11736 89
imp 11737 89
all 11738
imp 11739 89
imp 8099 11740
imp 11741 89
imp 11722 11742
imp 11743 89
= 10870 373
imp 11745 89
all 11746
imp 11747 89
= 113 0
imp 11748 11749
= 374 450
imp 11751 89
all 11752
imp 11753 89
= 11189 1479
* 59 2523
= 11756 17
imp 11757 89
imp 477 11758
imp 11759 89
imp 11760 89
imp 11214 11761
imp 11762 89
imp 11763 89
imp 10915 11764
imp 11765 89
imp 11766 89
imp 11755 11767
imp 11768 89
imp 11769 89
all 11770
imp 11771 89
imp 11772 89
all 11773
imp 11774 89
imp 11775 89
all 11776
imp 11777 89
imp 11778 89
all 11779
imp 11780 89
imp 11754 11781
imp 11782 89
imp 11750 11783
imp 11784 89
imp 11744 11785
imp 11717 11786
imp 11683 11787
+ 373 17
= 11789 273
imp 1537 1887
imp 1614 1914
imp 11792 89
imp 11793 89
imp 1579 11794
imp 11795 89
imp 11796 89
imp 1545 11797
imp 11798 89
imp 11799 89
all 11800
imp 11801 89
imp 11802 89
all 11803
imp 11804 89
imp 11805 89
all 11806
imp 11807 89
imp 11808 89
all 11809
imp 11810 89
imp 1543 11811
imp 11812 89
imp 11791 11813
imp 11814 89
= 1533 450
imp 11816 89
all 11817
imp 11818 89
imp 11819 191
+ 1479 112
= 11821 289
= 412 10890
imp 11823 89
all 11824
imp 11825 89
+ 10895 127
= 17 11827
imp 11828 89
all 11829
imp 11830 89
imp 11831 89
imp 11826 11832
imp 11833 89
imp 11834 89
imp 10887 11835
imp 11836 89
imp 11837 89
imp 329 11838
imp 11839 89
imp 11840 89
all 11841
imp 11842 89
imp 11843 89
all 11844
imp 11845 89
imp 11846 1988
imp 11847 89
imp 11848 89
imp 1579 11849
imp 11850 89
imp 11851 89
imp 11822 11852
imp 11853 89
imp 11854 89
all 11855
imp 11856 89
imp 11857 89
all 11858
imp 11859 89
imp 11860 89
all 11861
imp 11862 89
imp 11863 89
all 11864
imp 11865 89
imp 9069 11866
imp 11867 89
imp 11820 11868
imp 11869 89
= 11239 450
imp 11871 89
all 11872
imp 11873 89
imp 11874 216
= 8263 839
imp 11876 89
all 11877
imp 11878 89
= 11821 645
imp 11846 2062
imp 11881 89
imp 11882 89
imp 11284 11883
imp 11884 89
imp 11885 89
imp 11880 11886
imp 11887 89
imp 11888 89
all 11889
imp 11890 89
imp 11891 89
all 11892
imp 11893 89
imp 11894 89
all 11895
imp 11896 89
imp 11897 89
all 11898
imp 11899 89
imp 11879 11900
imp 11901 89
imp 11875 11902
imp 11903 89
imp 11870 11904
imp 11815 11905
imp 11790 11906
all 11907
+ 450 17
= 11909 478
= 7460 478
imp 11911 89
all 11912
imp 11913 89
imp 11914 1887
= 2607 277
imp 11916 89
all 11917
imp 11918 89
= 2612 282
imp 2637 1914
imp 11921 89
imp 11922 89
imp 8883 11923
imp 11924 89
imp 11925 89
imp 11920 11926
imp 11927 89
imp 11928 89
all 11929
imp 11930 89
imp 11931 89
all 11932
imp 11933 89
imp 11934 89
all 11935
imp 11936 89
imp 11937 89
all 11938
imp 11939 89
imp 11919 11940
imp 11941 89
imp 11915 11942
imp 11943 89
= 7460 839
imp 11945 89
all 11946
imp 11947 89
imp 11948 191
+ 645 112
= 11950 282
= 412 11259
imp 11952 89
all 11953
imp 11954 89
+ 11264 127
= 17 11956
imp 11957 89
all 11958
imp 11959 89
imp 11960 89
imp 11955 11961
imp 11962 89
imp 11963 89
imp 11256 11964
imp 11965 89
imp 11966 89
imp 329 11967
imp 11968 89
imp 11969 89
all 11970
imp 11971 89
imp 11972 89
all 11973
imp 11974 89
imp 11975 1988
imp 11976 89
imp 11977 89
imp 8883 11978
imp 11979 89
imp 11980 89
imp 11951 11981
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
imp 8978 11995
imp 11996 89
imp 11949 11997
imp 11998 89
= 11374 839
imp 12000 89
all 12001
imp 12002 89
imp 12003 216
= 1533 803
imp 12005 89
all 12006
imp 12007 89
= 11950 529
imp 11975 2062
imp 12010 89
imp 12011 89
imp 11419 12012
imp 12013 89
imp 12014 89
imp 12009 12015
imp 12016 89
imp 12017 89
all 12018
imp 12019 89
imp 12020 89
all 12021
imp 12022 89
imp 12023 89
all 12024
imp 12025 89
imp 12026 89
all 12027
imp 12028 89
imp 12008 12029
imp 12030 89
imp 12004 12031
imp 12032 89
imp 11999 12033
imp 11944 12034
imp 11910 12035
all 12036
all 12037
= 1881 277
= 7867 127
imp 12040 89
all 12041
imp 12042 89
imp 12043 1887
= 128 831
imp 12045 89
all 12046
imp 12047 89
= 1893 291
imp 8071 1917
imp 12050 89
imp 12051 89
imp 12049 12052
imp 12053 89
imp 12054 89
all 12055
imp 12056 89
imp 12057 89
all 12058
imp 12059 89
imp 12060 89
all 12061
imp 12062 89
imp 12063 89
all 12064
imp 12065 89
imp 12048 12066
imp 12067 89
imp 12044 12068
imp 12069 89
= 7867 411
imp 12071 89
all 12072
imp 12073 89
imp 12074 191
= 412 831
imp 12076 89
all 12077
imp 12078 89
= 1948 291
imp 8071 1991
imp 12081 89
imp 12082 89
imp 12080 12083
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
imp 12079 12097
imp 12098 89
imp 12075 12099
imp 12100 89
+ 2290 1
= 12102 411
imp 12103 89
all 12104
imp 12105 89
imp 12106 216
= 412 1479
imp 12108 89
all 12109
imp 12110 89
= 1948 1587
= 169 414
imp 12113 89
all 12114
imp 12115 89
imp 12116 369
all 12117
all 12118
s 3049
* 12120 5
s 12121
= 374 12122
imp 12123 89
all 12124
imp 12125 89
* 1 12122
+ 12127 263
= 17 12128
imp 12129 89
all 12130
imp 12131 89
imp 12132 89
imp 12126 12133
imp 12134 89
imp 12135 89
imp 12119 12136
imp 12137 89
imp 12138 89
imp 329 12139
imp 12140 89
imp 12141 89
all 12142
imp 12143 89
imp 12144 89
all 12145
imp 12146 89
imp 12147 2065
imp 12148 89
imp 12149 89
imp 12112 12150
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
imp 12111 12164
imp 12165 89
imp 12107 12166
imp 12167 89
imp 12101 12168
imp 12070 12169
imp 12039 12170
all 12171
all 12172
all 12173
spec 2093 127 3696
spec 12174 112 12175
spec 12038 1 12176
spec 11908 17 12177
spec 11788 5 12178
mp 2277 12179 3696
mp 11681 12180 3696
mp 11659 12181 3696
mp 11634 3696 12182
intro 12183
gen 12184
mp 2279 11609 12185
intro 12186
dne 12187
mp 2400 3696 12188
intro 12189
imp 2018 191
imp 2055 1991
imp 12192 89
imp 12193 89
imp 2020 12194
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
imp 12205 89
all 12206
imp 12207 89
imp 1222 12208
imp 12209 89
imp 12191 12210
imp 12211 89
= 1 18
= 13 51
= 449 112
imp 12215 89
all 12216
imp 12217 89
imp 12218 1657
= 113 112
imp 12220 89
all 12221
imp 12222 89
= 274 273
imp 2189 1714
imp 12225 89
imp 12226 89
imp 1506 12227
imp 12228 89
imp 12229 89
imp 12224 12230
imp 12231 89
imp 12232 89
all 12233
imp 12234 89
imp 12235 89
all 12236
imp 12237 89
imp 12238 89
all 12239
imp 12240 89
imp 12241 89
all 12242
imp 12243 89
imp 12223 12244
imp 12245 89
imp 12219 12246
imp 12247 89
imp 12218 1887
imp 1506 2192
imp 12250 89
imp 12251 89
imp 12224 12252
imp 12253 89
imp 12254 89
all 12255
imp 12256 89
imp 12257 89
all 12258
imp 12259 89
imp 12260 89
all 12261
imp 12262 89
imp 12263 89
all 12264
imp 12265 89
imp 12223 12266
imp 12267 89
imp 12249 12268
imp 12269 89
= 412 127
imp 12271 89
all 12272
imp 12273 89
imp 12274 513
= 128 127
imp 12276 89
all 12277
imp 12278 89
= 1893 478
imp 2165 11055
imp 12281 89
imp 12282 89
imp 12280 12283
imp 12284 89
imp 12285 89
all 12286
imp 12287 89
imp 12288 89
all 12289
imp 12290 89
imp 12291 89
all 12292
imp 12293 89
imp 12294 89
all 12295
imp 12296 89
imp 12279 12297
imp 12298 89
imp 12275 12299
imp 12300 89
imp 12274 191
imp 2165 8300
imp 12303 89
imp 12304 89
imp 12280 12305
imp 12306 89
imp 12307 89
all 12308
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
imp 12279 12319
imp 12320 89
imp 12302 12321
imp 12322 89
imp 12323 9960
imp 12301 12324
= 374 263
imp 12326 89
all 12327
imp 12328 89
imp 12329 1887
= 8232 263
imp 12331 89
all 12332
imp 12333 89
= 3228 277
imp 556 11162
imp 12336 89
imp 12337 89
imp 12335 12338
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
imp 12334 12352
imp 12353 89
imp 12330 12354
imp 12355 89
imp 12329 191
imp 556 10929
imp 12358 89
imp 12359 89
imp 12335 12360
imp 12361 89
imp 12362 89
all 12363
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
imp 12334 12374
imp 12375 89
imp 12357 12376
imp 12377 89
imp 12378 104
imp 12356 12379
all 12380
= 8263 112
imp 12382 89
all 12383
imp 12384 89
imp 12385 1887
= 113 273
imp 12387 89
all 12388
imp 12389 89
= 274 831
imp 8297 2192
imp 12392 89
imp 12393 89
imp 12391 12394
imp 12395 89
imp 12396 89
all 12397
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
imp 12390 12408
imp 12409 89
imp 12386 12410
imp 12411 89
imp 12385 191
imp 8297 2217
imp 12414 89
imp 12415 89
imp 12391 12416
imp 12417 89
imp 12418 89
all 12419
imp 12420 89
imp 12421 89
all 12422
imp 12423 89
imp 12424 89
all 12425
imp 12426 89
imp 12427 89
all 12428
imp 12429 89
imp 12390 12430
imp 12431 89
imp 12413 12432
imp 12433 89
imp 12434 104
imp 12412 12435
all 12436
all 12437
spec 2243 17 3696
spec 12438 17 12439
spec 12381 5 12440
spec 12325 51 12441
= 7 127
imp 12443 89
all 12444
imp 12445 89
imp 12446 513
= 1893 127
imp 1684 11055
imp 12449 89
imp 12450 89
imp 12448 12451
imp 12452 89
imp 12453 89
all 12454
imp 12455 89
imp 12456 89
all 12457
imp 12458 89
imp 12459 89
all 12460
imp 12461 89
imp 12462 89
all 12463
imp 12464 89
imp 1290 12465
imp 12466 89
imp 12447 12467
imp 12468 89
subst 12469 112 17 3696 3696
mp 12270 12442 12470
spec 2270 17 3696
mp 12248 12471 12472
subst 9998 5 51 12473 10000
= 231 51
imp 2012 191
imp 1942 12476
imp 10865 191
imp 10842 12478
all 12479
spec 2130 112 3696
spec 12480 168 12481
spec 12477 1 12482
= 7 411
imp 12484 89
all 12485
imp 12486 89
subst 11021 112 17 3696 11023
spec 92 168 3696
subst 12487 17 112 12488 12489
mp 2275 12483 12490
mp 2341 12491 3696
subst 7456 1 0 12492 7458
subst 12475 0 1 12493 10401
subst 12214 51 5 12474 12494
refl 8
law 12496
subst 12213 8 51 12495 12497
imp 12487 1657
= 1948 127
imp 1984 1714
imp 12501 89
imp 12502 89
imp 1684 12503
imp 12504 89
imp 12505 89
imp 12500 12506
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
imp 12517 89
all 12518
imp 12519 89
imp 7337 12520
imp 12521 89
imp 12499 12522
imp 12523 89
= 256 193
refl 168
law 12526
subst 12525 17 112 12488 12527
spec 2270 168 3696
subst 12524 168 256 12528 12529
subst 12212 51 8 12498 12530
mp 2400 3696 12531
intro 12532
mp 11581 12190 12533
intro 12534
dne 12535
mp 2400 3696 12536
intro 12537
= 13 0
imp 1886 191
imp 556 8300
imp 12541 89
imp 12542 89
imp 1894 12543
imp 12544 89
imp 12545 89
all 12546
imp 12547 89
imp 12548 89
all 12549
imp 12550 89
imp 12551 89
all 12552
imp 12553 89
imp 12554 89
all 12555
imp 12556 89
imp 1892 12557
imp 12558 89
imp 12540 12559
imp 12560 89
imp 12561 191
imp 1886 12562
spec 12480 17 12481
spec 12563 5 12564
mp 2135 12565 3696
mp 2213 12566 3696
subst 9998 5 0 12567 10000
= 2 0
= 113 256
imp 12570 89
all 12571
imp 12572 89
imp 1290 11593
imp 1886 12574
= 8263 5
imp 12576 89
all 12577
imp 12578 89
imp 108 12579
imp 10842 12580
all 12581
spec 125 256 3696
spec 12582 17 12583
spec 12575 168 12584
mp 2135 12585 3696
spec 102 17 3696
mp 12573 12586 12587
mp 2275 12483 12588
mp 2341 12589 3696
subst 7456 1 0 12590 7458
add0 0
law 12592
subst 12569 0 1 12591 12593
subst 12539 0 5 12568 12594
subst 12213 8 0 12595 12497
= 2014 5
imp 12597 89
all 12598
imp 12599 89
imp 12600 792
= 8 373
imp 12602 89
all 12603
imp 12604 89
= 794 803
imp 2055 875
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
imp 12600 12627
spec 898 256 3696
spec 12628 168 12629
= 2014 6
imp 12631 89
all 12632
imp 12633 89
imp 11593 12634
spec 175 256 3696
spec 12635 17 12636
mp 2135 12637 3696
mp 2346 12630 12638
subst 12212 0 8 12596 12639
mp 2400 3696 12640
intro 12641
mp 11579 12538 12642
intro 12643
dne 12644
intro 12645
intro 12646
gen 12647
gen 12648
gen 12649
gen 12650
mp 2406 11578 12651
intro 12652
spec 1468 1 3696
imp 10462 1657
= 25 17
imp 12656 89
all 12657
imp 12658 89
= 1470 263
imp 1530 1714
imp 12661 89
imp 12662 89
imp 830 12663
imp 12664 89
imp 12665 89
imp 12660 12666
imp 12667 89
imp 12668 89
all 12669
imp 12670 89
imp 12671 89
all 12672
imp 12673 89
imp 12674 89
all 12675
imp 12676 89
imp 12677 89
all 12678
imp 12679 89
imp 12659 12680
imp 12681 89
imp 12655 12682
imp 12683 89
* 52 51
= 12685 1
+ 5 0
= 12687 5
+ 17 0
= 12689 17
= 1709 5
imp 12691 12248
imp 1767 12692
imp 1863 12693
imp 1863 12694
imp 12690 12695
+ 112 0
= 12697 112
imp 4873 89
imp 448 12699
imp 12700 89
imp 12701 89
imp 329 12702
imp 12703 89
imp 12704 89
all 12705
imp 12706 89
imp 12707 89
all 12708
imp 12709 89
= 412 452
imp 12711 89
all 12712
imp 12713 89
+ 457 127
= 17 12715
imp 12716 89
all 12717
imp 12718 89
imp 12719 89
imp 12714 12720
imp 12721 89
imp 12722 89
imp 448 12723
imp 12724 89
imp 12725 89
imp 329 12726
imp 12727 89
imp 12728 89
all 12729
imp 12730 89
imp 12731 89
all 12732
imp 12733 89
imp 12274 1657
imp 1908 1714
imp 12736 89
imp 12737 89
imp 2165 12738
imp 12739 89
imp 12740 89
imp 12280 12741
imp 12742 89
imp 12743 89
all 12744
imp 12745 89
imp 12746 89
all 12747
imp 12748 89
imp 12749 89
all 12750
imp 12751 89
imp 12752 89
all 12753
imp 12754 89
imp 12279 12755
imp 12756 89
imp 12735 12757
imp 12758 89
imp 1710 12759
imp 1767 12760
imp 12734 12761
imp 12710 12762
imp 12698 12763
all 12764
+ 127 0
= 12766 127
imp 12329 1657
imp 10926 1714
imp 12769 89
imp 12770 89
imp 556 12771
imp 12772 89
imp 12773 89
imp 12335 12774
imp 12775 89
imp 12776 89
all 12777
imp 12778 89
imp 12779 89
all 12780
imp 12781 89
imp 12782 89
all 12783
imp 12784 89
imp 12785 89
all 12786
imp 12787 89
imp 12334 12788
imp 12789 89
imp 12768 12790
imp 12791 89
imp 1710 12792
imp 1767 12793
imp 866 12794
imp 1684 12795
imp 12767 12796
all 12797
all 12798
= 8263 273
imp 12800 89
all 12801
imp 12802 89
imp 12803 1657
= 1539 273
imp 12805 89
all 12806
imp 12807 89
= 1544 831
imp 1614 1714
imp 12810 89
imp 12811 89
imp 8297 12812
imp 12813 89
imp 12814 89
imp 12809 12815
imp 12816 89
imp 12817 89
all 12818
imp 12819 89
imp 12820 89
all 12821
imp 12822 89
imp 12823 89
all 12824
imp 12825 89
imp 12826 89
all 12827
imp 12828 89
imp 12808 12829
imp 12830 89
imp 12804 12831
imp 12832 89
imp 1710 12833
imp 477 12834
imp 1530 12835
imp 830 12836
imp 12660 12837
all 12838
all 12839
all 12840
= 1533 478
imp 12842 89
all 12843
imp 12844 89
imp 12845 299
= 2607 478
imp 12847 89
all 12848
imp 12849 89
= 2612 289
imp 2637 1620
imp 12852 89
imp 12853 89
imp 1579 12854
imp 12855 89
imp 12856 89
imp 12851 12857
imp 12858 89
imp 12859 89
all 12860
imp 12861 89
imp 12862 89
all 12863
imp 12864 89
imp 12865 89
all 12866
imp 12867 89
imp 12868 89
all 12869
imp 12870 89
imp 12850 12871
imp 12872 89
imp 12846 12873
imp 12874 89
imp 1532 12875
imp 477 12876
imp 2189 12877
imp 1506 12878
imp 12224 12879
all 12880
all 12881
all 12882
all 12883
= 7460 273
imp 12885 89
all 12886
imp 12887 89
imp 12888 299
= 1539 277
imp 12890 89
all 12891
imp 12892 89
= 1544 282
imp 8883 1623
imp 12895 89
imp 12896 89
imp 12894 12897
imp 12898 89
imp 12899 89
all 12900
imp 12901 89
imp 12902 89
all 12903
imp 12904 89
imp 12905 89
all 12906
imp 12907 89
imp 12908 89
all 12909
imp 12910 89
imp 12893 12911
imp 12912 89
imp 12889 12913
imp 12914 89
imp 1532 12915
imp 477 12916
imp 1530 12917
imp 2165 12918
imp 8396 12919
all 12920
all 12921
all 12922
all 12923
all 12924
spec 1655 5 3696
spec 12925 5 12926
spec 12884 51 12927
spec 12841 0 12928
spec 12799 1 12929
spec 12765 1 12930
spec 12696 51 12931
add0 5
law 12933
mp 12688 12932 12934
mp 1424 12935 3696
mp 1424 12936 3696
mp 918 12937 3696
* 5 51
* 12939 51
= 12940 1
spec 53 1 3696
= 12940 52
refl 12685
law 12944
subst 12943 52 1 12942 12945
subst 12941 52 1 12942 12946
mp 12686 12938 12947
mp 12684 3696 12948
intro 12949
gen 12950
mp 1467 12654 12951
intro 12952
dne 12953
gen 12954
mp 2271 12653 12955
intro 12956
= 449 805
imp 12958 89
all 12959
imp 12960 89
+ 810 112
= 17 12962
imp 12963 89
all 12964
imp 12965 89
imp 12966 89
imp 12961 12967
imp 12968 89
imp 12969 89
imp 802 12970
imp 12971 89
imp 12972 89
imp 329 12973
imp 12974 89
imp 12975 89
all 12976
imp 12977 89
imp 12978 89
all 12979
imp 12980 89
imp 12981 89
all 12982
spec 1468 127 3696
= 127 112
imp 477 89
all 12986
spec 1468 17 3696
= 263 127
= 69 193
imp 12990 89
all 12991
= 59 0
imp 12993 89
spec 198 59 3696
= 0 59
imp 926 10650
spec 189 0 3696
spec 12997 59 12998
= 231 148
imp 13000 89
all 13001
imp 13002 89
imp 926 13003
imp 1153 13004
spec 933 5 3696
spec 13005 1 13006
= 449 647
imp 13008 89
all 13009
imp 13010 89
+ 652 112
= 17 13012
imp 13013 89
all 13014
imp 13015 89
imp 13016 89
imp 13011 13017
imp 13018 89
imp 13019 89
imp 1897 13020
imp 13021 89
imp 13022 89
imp 329 13023
imp 13024 89
imp 13025 89
all 13026
imp 13027 89
imp 13028 89
all 13029
imp 13030 89
imp 13031 926
spec 2096 273 3696
spec 13032 5 13033
mp 2189 13034 3696
mp 922 13007 13035
imp 838 8457
imp 13037 89
imp 13038 89
imp 329 13039
imp 13040 89
imp 13041 89
all 13042
imp 13043 89
imp 13044 89
all 13045
imp 13046 89
imp 13047 926
spec 2096 112 3696
spec 13048 1 13049
mp 477 13050 3696
mp 926 13036 13051
mp 930 12999 13052
= 1 69
refl 59
law 13055
subst 13054 59 0 3696 13056
mp 12996 13053 13057
intro 13058
mp 12994 12995 13059
= 273 263
* 273 193
* 263 193
= 13062 13063
* 478 193
= 13065 13062
= 478 273
imp 13066 13067
* 277 193
= 13069 221
= 277 5
imp 13070 13071
all 13072
spec 229 273 3696
spec 13073 263 13074
spec 13068 1 13075
* 478 1
* 273 1
= 13077 13078
* 478 689
= 13080 1
* 69 273
* 263 69
* 689 478
= 13084 1
= 127 1
* 69 263
* 689 273
= 13088 1
* 17 263
* 5 13090
* 273 689
= 1 13092
= 13092 1
* 5 17
* 263 13095
* 17 112
* 273 13097
= 13098 1
* 263 17
* 5 13100
* 273 112
* 17 13102
= 13103 70
* 1 273
= 13078 13105
spec 66 263 3696
spec 13106 17 13107
refl 13101
law 13109
subst 13104 13100 13090 13108 13110
* 2412 17
* 17 273
* 13113 1
* 17 13078
= 13114 13115
* 148 1
* 112 59
= 13117 13118
all 13119
spec 86 5 3696
spec 13120 263 13121
spec 13116 17 13122
* 263 5
* 13124 17
* 8908 112
* 1 112
= 13126 13127
spec 13106 5 13107
refl 13125
law 13130
subst 13128 13124 2412 13129 13131
= 1 13126
* 8908 1
* 273 70
= 13134 13135
* 478 5
* 13137 1
* 478 59
= 13138 13139
all 13140
spec 86 263 3696
spec 13141 5 13142
spec 13136 17 13143
subst 13133 13125 13096 13144 13131
subst 13099 13125 13112 13132 13145
subst 13099 13112 13101 13123 13146
subst 13099 13101 13091 13111 13147
= 13092 13078
= 935 13127
spec 66 17 3696
spec 13150 5 13151
refl 13083
law 13153
subst 13149 69 13095 13152 13154
subst 13094 13096 13091 13148 13155
subst 13093 13083 13091 13156 13154
* 13095 263
* 13097 1
* 17 935
= 13159 13160
spec 13120 17 13121
spec 13161 263 13162
= 13088 13105
refl 13087
law 13165
subst 13164 69 13095 13152 13166
subst 13089 13158 13091 13163 13167
subst 13089 13091 13083 13157 13168
= 1 13088
= 8263 531
imp 13171 89
all 13172
imp 13173 89
+ 536 273
= 17 13175
imp 13176 89
all 13177
imp 13178 89
imp 13179 89
imp 13174 13180
imp 13181 89
imp 13182 89
imp 528 13183
imp 13184 89
imp 13185 89
imp 329 13186
imp 13187 89
imp 13188 89
all 13189
imp 13190 89
imp 13191 89
all 13192
imp 13193 89
= 2523 277
= 7867 277
imp 13196 89
all 13197
imp 13198 89
imp 13199 7821
= 515 831
imp 13201 89
all 13202
imp 13203 89
= 520 291
imp 591 8950
imp 13206 89
imp 13207 89
imp 8071 13208
imp 13209 89
imp 13210 89
imp 13205 13211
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
imp 13204 13225
imp 13226 89
imp 13200 13227
imp 13228 89
= 2535 831
imp 13230 89
all 13231
imp 13232 89
imp 13233 8818
= 2994 289
imp 13235 89
all 13236
imp 13237 89
= 3016 284
imp 3076 8825
imp 13240 89
imp 13241 89
imp 2577 13242
imp 13243 89
imp 13244 89
imp 13239 13245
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
imp 13256 89
all 13257
imp 13258 89
imp 13238 13259
imp 13260 89
imp 13234 13261
imp 13262 89
+ 277 263
= 13264 831
= 1533 1589
imp 13266 89
all 13267
imp 13268 89
+ 1594 478
= 17 13270
imp 13271 89
all 13272
imp 13273 89
imp 13274 89
imp 13269 13275
imp 13276 89
imp 13277 89
imp 1586 13278
imp 13279 89
imp 13280 89
imp 329 13281
imp 13282 89
imp 13283 89
all 13284
imp 13285 89
imp 13286 89
all 13287
imp 13288 89
* 935 273
= 13290 127
imp 12981 13291
imp 13194 13292
imp 13289 13293
imp 13265 13294
imp 13263 13295
= 3010 289
imp 13297 89
all 13298
imp 13299 89
imp 13300 8813
= 2526 282
imp 13302 89
all 13303
imp 13304 89
= 4144 312
* 59 282
= 13307 17
imp 13308 89
imp 477 13309
imp 13310 89
imp 13311 89
imp 4193 13312
imp 13313 89
imp 13314 89
imp 3041 13315
imp 13316 89
imp 13317 89
imp 13306 13318
imp 13319 89
imp 13320 89
all 13321
imp 13322 89
imp 13323 89
all 13324
imp 13325 89
imp 13326 89
all 13327
imp 13328 89
imp 13329 89
all 13330
imp 13331 89
imp 13305 13332
imp 13333 89
imp 13301 13334
imp 13335 89
+ 831 273
= 13337 289
= 7460 1554
imp 13339 89
all 13340
imp 13341 89
+ 1559 277
= 17 13343
imp 13344 89
all 13345
imp 13346 89
imp 13347 89
imp 13342 13348
imp 13349 89
imp 13350 89
imp 1552 13351
imp 13352 89
imp 13353 89
imp 329 13354
imp 13355 89
imp 13356 89
all 13357
imp 13358 89
imp 13359 89
all 13360
imp 13361 89
= 449 1481
imp 13363 89
all 13364
imp 13365 89
+ 1486 112
= 17 13367
imp 13368 89
all 13369
imp 13370 89
imp 13371 89
imp 13366 13372
imp 13373 89
imp 13374 89
imp 1478 13375
imp 13376 89
imp 13377 89
imp 329 13378
imp 13379 89
imp 13380 89
all 13381
imp 13382 89
imp 13383 89
all 13384
imp 13385 89
= 479 263
imp 13386 13387
imp 1614 13388
imp 13362 13389
imp 13338 13390
imp 13336 13391
all 13392
= 4138 282
imp 13394 89
all 13395
imp 13396 89
imp 13397 8742
= 283 291
imp 13399 89
all 13400
imp 13401 89
= 313 679
* 59 291
= 13404 17
imp 13405 89
imp 477 13406
imp 13407 89
imp 13408 89
imp 441 13409
imp 13410 89
imp 13411 89
imp 4169 13412
imp 13413 89
imp 13414 89
imp 13403 13415
imp 13416 89
imp 13417 89
all 13418
imp 13419 89
imp 13420 89
all 13421
imp 13422 89
imp 13423 89
all 13424
imp 13425 89
imp 13426 89
all 13427
imp 13428 89
imp 13402 13429
imp 13430 89
imp 13398 13431
imp 13432 89
+ 289 478
= 13434 282
imp 13031 1616
imp 2637 13436
imp 8883 13437
imp 13435 13438
imp 13433 13439
all 13440
all 13441
= 305 291
imp 13443 89
all 13444
imp 13445 89
= 831 0
imp 13446 13447
= 3480 284
imp 13449 89
all 13450
imp 13451 89
= 3502 314
* 59 284
= 13454 17
imp 13455 89
imp 477 13456
imp 13457 89
imp 13458 89
imp 3562 13459
imp 13460 89
imp 13461 89
imp 403 13462
imp 13463 89
imp 13464 89
imp 13453 13465
imp 13466 89
imp 13467 89
all 13468
imp 13469 89
imp 13470 89
all 13471
imp 13472 89
imp 13473 89
all 13474
imp 13475 89
imp 13476 89
all 13477
imp 13478 89
imp 13452 13479
imp 13480 89
imp 13448 13481
imp 13482 89
imp 477 8946
imp 591 13484
imp 8071 13485
imp 13205 13486
imp 13483 13487
all 13488
all 13489
all 13490
= 3496 284
imp 13492 89
all 13493
imp 13494 89
imp 13495 299
= 294 312
imp 13497 89
all 13498
imp 13499 89
= 3257 413
imp 3318 1620
imp 13502 89
imp 13503 89
imp 3527 13504
imp 13505 89
imp 13506 89
imp 13501 13507
imp 13508 89
imp 13509 89
all 13510
imp 13511 89
imp 13512 89
all 13513
imp 13514 89
imp 13515 89
all 13516
imp 13517 89
imp 13518 89
all 13519
imp 13520 89
imp 13500 13521
imp 13522 89
imp 13496 13523
imp 13524 89
imp 3076 1869
imp 2577 13526
imp 13239 13527
imp 13525 13528
all 13529
all 13530
all 13531
all 13532
= 3251 273
imp 13534 89
all 13535
imp 13536 89
imp 13537 299
= 1539 679
imp 13539 89
all 13540
imp 13541 89
= 1544 2542
imp 3294 1623
imp 13544 89
imp 13545 89
imp 13543 13546
imp 13547 89
imp 13548 89
all 13549
imp 13550 89
imp 13551 89
all 13552
imp 13553 89
imp 13554 89
all 13555
imp 13556 89
imp 13557 89
all 13558
imp 13559 89
imp 13542 13560
imp 13561 89
imp 13538 13562
imp 13563 89
= 1470 312
imp 3041 1870
imp 13565 13566
imp 13564 13567
all 13568
all 13569
all 13570
all 13571
all 13572
spec 1879 277 3696
spec 13573 478 13574
spec 13533 263 13575
spec 13491 127 13576
spec 13442 112 13577
spec 13393 17 13578
spec 13296 5 13579
mp 13229 13580 3696
mp 13195 13581 3696
mp 13194 13582 3696
mp 2165 13583 3696
mp 866 13584 3696
subst 13170 13087 112 13585 13166
subst 13086 13087 13083 13169 13586
imp 13199 8818
imp 591 8825
imp 13589 89
imp 13590 89
imp 8071 13591
imp 13592 89
imp 13593 89
imp 13205 13594
imp 13595 89
imp 13596 89
all 13597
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
imp 13204 13608
imp 13609 89
imp 13588 13610
imp 13611 89
imp 13233 8813
imp 3076 13312
imp 13614 89
imp 13615 89
imp 2577 13616
imp 13617 89
imp 13618 89
imp 13239 13619
imp 13620 89
imp 13621 89
all 13622
imp 13623 89
imp 13624 89
all 13625
imp 13626 89
imp 13627 89
all 13628
imp 13629 89
imp 13630 89
all 13631
imp 13632 89
imp 13238 13633
imp 13634 89
imp 13613 13635
imp 13636 89
* 935 478
= 13638 127
imp 12981 13639
imp 13194 13640
imp 13289 13641
imp 13265 13642
imp 13637 13643
imp 13300 8742
imp 4193 13409
imp 13646 89
imp 13647 89
imp 3041 13648
imp 13649 89
imp 13650 89
imp 13306 13651
imp 13652 89
imp 13653 89
all 13654
imp 13655 89
imp 13656 89
all 13657
imp 13658 89
imp 13659 89
all 13660
imp 13661 89
imp 13662 89
all 13663
imp 13664 89
imp 13305 13665
imp 13666 89
imp 13645 13667
imp 13668 89
= 1615 263
imp 13386 13670
imp 1614 13671
imp 13362 13672
imp 13338 13673
imp 13669 13674
all 13675
imp 13397 13447
imp 441 13459
imp 13678 89
imp 13679 89
imp 4169 13680
imp 13681 89
imp 13682 89
imp 13403 13683
imp 13684 89
imp 13685 89
all 13686
imp 13687 89
imp 13688 89
all 13689
imp 13690 89
imp 13691 89
all 13692
imp 13693 89
imp 13694 89
all 13695
imp 13696 89
imp 13402 13697
imp 13698 89
imp 13677 13699
imp 13700 89
imp 13031 8946
imp 2637 13702
imp 8883 13703
imp 13435 13704
imp 13701 13705
all 13706
all 13707
= 289 0
imp 13446 13709
* 59 312
= 13711 17
imp 13712 89
imp 477 13713
imp 13714 89
imp 13715 89
imp 3562 13716
imp 13717 89
imp 13718 89
imp 403 13719
imp 13720 89
imp 13721 89
imp 13453 13722
imp 13723 89
imp 13724 89
all 13725
imp 13726 89
imp 13727 89
all 13728
imp 13729 89
imp 13730 89
all 13731
imp 13732 89
imp 13733 89
all 13734
imp 13735 89
imp 13452 13736
imp 13737 89
imp 13710 13738
imp 13739 89
imp 477 8821
imp 591 13741
imp 8071 13742
imp 13205 13743
imp 13740 13744
all 13745
all 13746
all 13747
spec 13533 273 13575
spec 13748 127 13749
spec 13708 112 13750
spec 13676 17 13751
spec 13644 5 13752
mp 13612 13753 3696
mp 13195 13754 3696
mp 13194 13755 3696
mp 2165 13756 3696
mp 866 13757 3696
subst 13085 112 13083 13587 13758
* 5 13113
= 1 13084
* 13095 273
spec 13161 273 13162
* 1 478
= 13084 13764
refl 13082
law 13766
subst 13765 69 13095 13152 13767
subst 13085 13762 13760 13763 13768
subst 13761 13082 13760 13769 13767
* 273 13095
* 478 13097
= 13772 1
* 5 8908
* 478 112
* 17 13775
= 13776 70
= 13077 13764
spec 66 273 3696
spec 13778 17 13779
refl 13774
law 13781
subst 13777 8908 13113 13780 13782
* 9245 17
* 17 478
* 13785 1
* 17 13077
= 13786 13787
spec 13120 273 13121
spec 13788 17 13789
* 273 5
* 13791 17
* 478 17
* 13793 112
= 13794 13127
spec 13778 5 13779
refl 13792
law 13797
subst 13795 13791 9245 13796 13798
= 1 13794
* 13793 1
* 478 70
= 13801 13802
* 277 5
* 13804 1
* 277 59
= 13805 13806
all 13807
spec 86 273 3696
spec 13808 5 13809
spec 13803 17 13810
subst 13800 13792 13771 13811 13798
subst 13773 13792 13784 13799 13812
subst 13773 13784 13774 13790 13813
subst 13773 13774 13760 13783 13814
= 13080 13077
* 273 69
refl 13817
law 13818
subst 13816 69 13095 13152 13819
subst 13081 13771 13760 13815 13820
subst 13081 13760 13082 13770 13821
subst 13081 13082 13083 13759 13822
subst 13079 69 193 3696 13823
mp 13064 13076 13824
mp 13061 3696 13825
intro 13826
gen 13827
mp 12992 13060 13828
intro 13829
dne 13830
mp 12989 3696 13831
intro 13832
gen 13833
mp 12987 12988 13834
intro 13835
dne 13836
mp 12985 3696 13837
intro 13838
gen 13839
mp 12983 12984 13840
intro 13841
dne 13842
mp 11580 3696 13843
intro 13844
gen 13845
mp 12983 12984 13846
intro 13847
dne 13848
mp 37 3696 13849
intro 13850
gen 13851
mp 2139 11601 13852
intro 13853
dne 13854
mp 104 3696 13855
intro 13856
spec 12563 1 12564
mp 2135 13858 3696
mp 2238 13859 3696
subst 7456 1 0 13860 7458
subst 9960 0 1 13861 12567
mp 104 3696 13862
intro 13863
mp 11579 13857 13864
intro 13865
dne 13866
intro 13867
intro 13868
gen 13869
gen 13870
gen 13871
gen 13872
mp 2244 12957 13873
intro 13874
mp 2102 3696 3696
intro 13876
intro 13877
mp 2125 3696 13878
intro 13879
dne 13880
mp 2101 13881 3696
intro 13882
intro 13883
gen 13884
gen 13885
gen 13886
mp 2131 13875 13887
intro 13888
imp 1794 926
all 13890
imp 2096 13891
all 13892
imp 1767 926
all 13894
ind 2096
spec 1769 1 3696
mp 1767 13897 3696
subst 7456 1 51 13898 7458
spec 235 0 3696
subst 926 51 1 13899 13900
intro 13901
gen 13902
mp 13895 13896 13903
imp 9287 369
all 13905
all 13906
imp 13907 9307
imp 13908 89
imp 13909 89
imp 329 13910
imp 13911 89
imp 13912 89
all 13913
imp 13914 89
imp 13915 89
all 13916
imp 13917 89
= 5 984
imp 13919 89
imp 477 13920
imp 13921 89
imp 13922 89
all 13923
imp 13924 89
imp 13918 13925
spec 1838 5 3696
spec 13926 1 13927
mp 1794 13928 3696
subst 9998 5 1829 3696 10000
= 231 256
imp 13931 89
all 13932
imp 13933 89
= 231 411
imp 13935 89
all 13936
imp 13937 89
= 231 1223
imp 13939 89
all 13940
imp 13941 89
imp 926 13942
imp 13938 13943
spec 933 168 3696
spec 13944 1 13945
spec 235 17 3696
mp 13934 13946 13947
imp 477 926
spec 13949 1 3696
mp 1828 13950 3696
mp 926 13948 13951
subst 926 1829 5 13930 13952
intro 13953
mp 1830 3696 3696
intro 13955
intro 13956
mp 1832 3696 13957
intro 13958
dne 13959
mp 1830 13954 13960
intro 13961
mp 1828 3696 3696
intro 13963
intro 13964
mp 1832 3696 13965
intro 13966
dne 13967
mp 1828 13962 13968
intro 13969
mp 1833 13970 3696
mp 922 3696 13971
intro 13972
gen 13973
mp 1835 13929 13974
intro 13975
dne 13976
intro 13977
gen 13978
intro 13979
gen 13980
mp 13893 13904 13981
mp 2097 13889 13982
intro 13983
imp 11748 10984
imp 11214 10996
imp 13986 89
imp 13987 89
imp 10915 13988
imp 13989 89
imp 13990 89
imp 11755 13991
imp 13992 89
imp 13993 89
all 13994
imp 13995 89
imp 13996 89
all 13997
imp 13998 89
imp 13999 89
all 14000
imp 14001 89
imp 14002 89
all 14003
imp 14004 89
imp 11754 14005
imp 14006 89
imp 13985 14007
imp 14008 89
= 2512 0
imp 11874 14010
* 59 6609
= 14012 17
imp 14013 89
imp 477 14014
imp 14015 89
imp 14016 89
imp 11846 14017
imp 14018 89
imp 14019 89
imp 11284 14020
imp 14021 89
imp 14022 89
imp 11880 14023
imp 14024 89
imp 14025 89
all 14026
imp 14027 89
imp 14028 89
all 14029
imp 14030 89
imp 14031 89
all 14032
imp 14033 89
imp 14034 89
all 14035
imp 14036 89
imp 11879 14037
imp 14038 89
imp 14011 14039
imp 14040 89
imp 12003 10623
* 59 6642
= 14043 17
imp 14044 89
imp 477 14045
imp 14046 89
imp 14047 89
imp 11975 14048
imp 14049 89
imp 14050 89
imp 11419 14051
imp 14052 89
imp 14053 89
imp 12009 14054
imp 14055 89
imp 14056 89
all 14057
imp 14058 89
imp 14059 89
all 14060
imp 14061 89
imp 14062 89
all 14063
imp 14064 89
imp 14065 89
all 14066
imp 14067 89
imp 12008 14068
imp 14069 89
imp 14042 14070
imp 14071 89
* 373 1
* 451 14073
* 14074 794
* 839 17
= 14075 14076
+ 10018 1
= 14078 6552
imp 14079 89
all 14080
imp 14081 89
+ 6557 10017
= 17 14083
imp 14084 89
all 14085
imp 14086 89
imp 14087 89
imp 14082 14088
imp 14089 89
imp 14090 89
imp 11486 14091
imp 14092 89
imp 14093 89
imp 329 14094
imp 14095 89
imp 14096 89
all 14097
imp 14098 89
imp 14099 89
all 14100
imp 14101 89
+ 10045 1
= 14103 2292
imp 14104 89
all 14105
imp 14106 89
+ 2297 10044
= 17 14108
imp 14109 89
all 14110
imp 14111 89
imp 14112 89
imp 14107 14113
imp 14114 89
imp 14115 89
imp 2289 14116
imp 14117 89
imp 14118 89
imp 329 14119
imp 14120 89
imp 14121 89
all 14122
imp 14123 89
imp 14124 89
all 14125
imp 14126 89
+ 10075 1
= 14128 1959
imp 14129 89
all 14130
imp 14131 89
+ 1964 10074
= 17 14133
imp 14134 89
all 14135
imp 14136 89
imp 14137 89
imp 14132 14138
imp 14139 89
imp 14140 89
imp 1956 14141
imp 14142 89
imp 14143 89
imp 329 14144
imp 14145 89
imp 14146 89
all 14147
imp 14148 89
imp 14149 89
all 14150
imp 14151 89
+ 450 373
= 14153 839
+ 839 450
= 14155 803
* 529 273
s 14157
+ 14158 1
= 14159 2030
imp 14160 89
all 14161
imp 14162 89
+ 2035 14157
= 17 14164
imp 14165 89
all 14166
imp 14167 89
imp 14168 89
imp 14163 14169
imp 14170 89
imp 14171 89
imp 2027 14172
imp 14173 89
imp 14174 89
imp 329 14175
imp 14176 89
imp 14177 89
all 14178
imp 14179 89
imp 14180 89
all 14181
imp 14182 89
= 449 2292
imp 14184 89
all 14185
imp 14186 89
+ 2297 112
= 17 14188
imp 14189 89
all 14190
imp 14191 89
imp 14192 89
imp 14187 14193
imp 14194 89
imp 14195 89
imp 2289 14196
imp 14197 89
imp 14198 89
imp 329 14199
imp 14200 89
imp 14201 89
all 14202
imp 14203 89
imp 14204 89
all 14205
imp 14206 89
* 14076 1
* 14208 2056
= 14209 10017
= 12102 803
imp 14211 89
all 14212
imp 14213 89
= 2056 0
imp 14214 14215
= 7460 1479
imp 14217 89
all 14218
imp 14219 89
+ 529 112
= 14221 1587
= 412 11394
imp 14223 89
all 14224
imp 14225 89
+ 11399 127
= 17 14227
imp 14228 89
all 14229
imp 14230 89
imp 14231 89
imp 14226 14232
imp 14233 89
imp 14234 89
imp 11391 14235
imp 14236 89
imp 14237 89
imp 329 14238
imp 14239 89
imp 14240 89
all 14241
imp 14242 89
imp 14243 89
all 14244
imp 14245 89
* 59 7733
= 14247 17
imp 14248 89
imp 477 14249
imp 14250 89
imp 14251 89
imp 14246 14252
imp 14253 89
imp 14254 89
imp 12147 14255
imp 14256 89
imp 14257 89
imp 14222 14258
imp 14259 89
imp 14260 89
all 14261
imp 14262 89
imp 14263 89
all 14264
imp 14265 89
imp 14266 89
all 14267
imp 14268 89
imp 14269 89
all 14270
imp 14271 89
imp 14220 14272
imp 14273 89
imp 14216 14274
imp 14275 89
imp 14210 14276
imp 14207 14277
imp 14152 14278
imp 14183 14279
imp 14156 14280
+ 803 839
= 14282 1479
* 1587 478
s 14284
+ 14285 1
= 14286 10890
imp 14287 89
all 14288
imp 14289 89
+ 10895 14284
= 17 14291
imp 14292 89
all 14293
imp 14294 89
imp 14295 89
imp 14290 14296
imp 14297 89
imp 14298 89
imp 10887 14299
imp 14300 89
imp 14301 89
imp 329 14302
imp 14303 89
imp 14304 89
all 14305
imp 14306 89
imp 14307 89
all 14308
imp 14309 89
= 449 1959
imp 14311 89
all 14312
imp 14313 89
+ 1964 112
= 17 14315
imp 14316 89
all 14317
imp 14318 89
imp 14319 89
imp 14314 14320
imp 14321 89
imp 14322 89
imp 1956 14323
imp 14324 89
imp 14325 89
imp 329 14326
imp 14327 89
imp 14328 89
all 14329
imp 14330 89
imp 14331 89
all 14332
imp 14333 89
= 10991 10044
+ 1957 1
= 14336 1479
imp 14337 89
all 14338
imp 14339 89
= 5241 0
imp 14340 14341
= 7867 645
imp 14343 89
all 14344
imp 14345 89
+ 1587 112
= 14347 304
= 169 3535
imp 14349 89
all 14350
imp 14351 89
imp 14352 369
all 14353
all 14354
s 2550
* 14356 5
s 14357
= 374 14358
imp 14359 89
all 14360
imp 14361 89
* 1 14358
+ 14363 263
= 17 14364
imp 14365 89
all 14366
imp 14367 89
imp 14368 89
imp 14362 14369
imp 14370 89
imp 14371 89
imp 14355 14372
imp 14373 89
imp 14374 89
imp 329 14375
imp 14376 89
imp 14377 89
all 14378
imp 14379 89
imp 14380 89
all 14381
imp 14382 89
= 412 12122
imp 14384 89
all 14385
imp 14386 89
+ 12127 127
= 17 14388
imp 14389 89
all 14390
imp 14391 89
imp 14392 89
imp 14387 14393
imp 14394 89
imp 14395 89
imp 12119 14396
imp 14397 89
imp 14398 89
imp 329 14399
imp 14400 89
imp 14401 89
all 14402
imp 14403 89
imp 14404 89
all 14405
imp 14406 89
* 59 7476
= 14408 17
imp 14409 89
imp 477 14410
imp 14411 89
imp 14412 89
imp 14407 14413
imp 14414 89
imp 14415 89
imp 14383 14416
imp 14417 89
imp 14418 89
imp 14348 14419
imp 14420 89
imp 14421 89
all 14422
imp 14423 89
imp 14424 89
all 14425
imp 14426 89
imp 14427 89
all 14428
imp 14429 89
imp 14430 89
all 14431
imp 14432 89
imp 14346 14433
imp 14434 89
imp 14342 14435
imp 14436 89
imp 14335 14437
imp 14334 14438
imp 11214 14439
imp 14310 14440
imp 14283 14441
all 14442
+ 1479 803
= 14444 645
= 449 2030
imp 14446 89
all 14447
imp 14448 89
+ 2035 112
= 17 14450
imp 14451 89
all 14452
imp 14453 89
imp 14454 89
imp 14449 14455
imp 14456 89
imp 14457 89
imp 2027 14458
imp 14459 89
imp 14460 89
imp 329 14461
imp 14462 89
imp 14463 89
all 14464
imp 14465 89
imp 14466 89
all 14467
imp 14468 89
+ 2028 1
= 14470 645
imp 14471 89
all 14472
imp 14473 89
= 6609 0
imp 14474 14475
= 2535 529
imp 14477 89
all 14478
imp 14479 89
+ 304 112
= 14481 564
= 169 376
imp 14483 89
all 14484
imp 14485 89
imp 14486 369
all 14487
all 14488
s 414
* 14490 5
s 14491
= 374 14492
imp 14493 89
all 14494
imp 14495 89
* 1 14492
+ 14497 263
= 17 14498
imp 14499 89
all 14500
imp 14501 89
imp 14502 89
imp 14496 14503
imp 14504 89
imp 14505 89
imp 14489 14506
imp 14507 89
imp 14508 89
imp 329 14509
imp 14510 89
imp 14511 89
all 14512
imp 14513 89
imp 14514 89
all 14515
imp 14516 89
= 412 14358
imp 14518 89
all 14519
imp 14520 89
+ 14363 127
= 17 14522
imp 14523 89
all 14524
imp 14525 89
imp 14526 89
imp 14521 14527
imp 14528 89
imp 14529 89
imp 14355 14530
imp 14531 89
imp 14532 89
imp 329 14533
imp 14534 89
imp 14535 89
all 14536
imp 14537 89
imp 14538 89
all 14539
imp 14540 89
* 59 7605
= 14542 17
imp 14543 89
imp 477 14544
imp 14545 89
imp 14546 89
imp 14541 14547
imp 14548 89
imp 14549 89
imp 14517 14550
imp 14551 89
imp 14552 89
imp 14482 14553
imp 14554 89
imp 14555 89
all 14556
imp 14557 89
imp 14558 89
all 14559
imp 14560 89
imp 14561 89
all 14562
imp 14563 89
imp 14564 89
all 14565
imp 14566 89
imp 14480 14567
imp 14568 89
imp 14476 14569
imp 14570 89
imp 14013 14571
imp 14469 14572
imp 11846 14573
imp 11284 14574
imp 14445 14575
all 14576
all 14577
+ 10888 1
= 14579 529
imp 14580 89
all 14581
imp 14582 89
= 6642 0
imp 14583 14584
= 3010 1587
imp 14586 89
all 14587
imp 14588 89
+ 564 112
= 14590 3049
= 169 2831
imp 14592 89
all 14593
imp 14594 89
imp 14595 369
all 14596
all 14597
s 3535
* 14599 5
s 14600
= 374 14601
imp 14602 89
all 14603
imp 14604 89
* 1 14601
+ 14606 263
= 17 14607
imp 14608 89
all 14609
imp 14610 89
imp 14611 89
imp 14605 14612
imp 14613 89
imp 14614 89
imp 14598 14615
imp 14616 89
imp 14617 89
imp 329 14618
imp 14619 89
imp 14620 89
all 14621
imp 14622 89
imp 14623 89
all 14624
imp 14625 89
= 412 14492
imp 14627 89
all 14628
imp 14629 89
+ 14497 127
= 17 14631
imp 14632 89
all 14633
imp 14634 89
imp 14635 89
imp 14630 14636
imp 14637 89
imp 14638 89
imp 14489 14639
imp 14640 89
imp 14641 89
imp 329 14642
imp 14643 89
imp 14644 89
all 14645
imp 14646 89
imp 14647 89
all 14648
imp 14649 89
+ 291 282
* 59 14651
= 14652 17
imp 14653 89
imp 477 14654
imp 14655 89
imp 14656 89
imp 14650 14657
imp 14658 89
imp 14659 89
imp 14626 14660
imp 14661 89
imp 14662 89
imp 14591 14663
imp 14664 89
imp 14665 89
all 14666
imp 14667 89
imp 14668 89
all 14669
imp 14670 89
imp 14671 89
all 14672
imp 14673 89
imp 14674 89
all 14675
imp 14676 89
imp 14589 14677
imp 14678 89
imp 14585 14679
imp 14680 89
imp 14044 14681
imp 477 14682
imp 11975 14683
imp 11419 14684
imp 12009 14685
all 14686
all 14687
all 14688
+ 11257 1
= 14690 1587
imp 14691 89
all 14692
imp 14693 89
imp 14694 299
= 4138 304
imp 14696 89
all 14697
imp 14698 89
+ 3049 112
= 14700 2550
= 169 3267
imp 14702 89
all 14703
imp 14704 89
imp 14705 369
all 14706
all 14707
s 376
* 14709 5
s 14710
= 374 14711
imp 14712 89
all 14713
imp 14714 89
* 1 14711
+ 14716 263
= 17 14717
imp 14718 89
all 14719
imp 14720 89
imp 14721 89
imp 14715 14722
imp 14723 89
imp 14724 89
imp 14708 14725
imp 14726 89
imp 14727 89
imp 329 14728
imp 14729 89
imp 14730 89
all 14731
imp 14732 89
imp 14733 89
all 14734
imp 14735 89
= 412 14601
imp 14737 89
all 14738
imp 14739 89
+ 14606 127
= 17 14741
imp 14742 89
all 14743
imp 14744 89
imp 14745 89
imp 14740 14746
imp 14747 89
imp 14748 89
imp 14598 14749
imp 14750 89
imp 14751 89
imp 329 14752
imp 14753 89
imp 14754 89
all 14755
imp 14756 89
imp 14757 89
all 14758
imp 14759 89
imp 14760 1620
imp 14761 89
imp 14762 89
imp 14736 14763
imp 14764 89
imp 14765 89
imp 14701 14766
imp 14767 89
imp 14768 89
all 14769
imp 14770 89
imp 14771 89
all 14772
imp 14773 89
imp 14774 89
all 14775
imp 14776 89
imp 14777 89
all 14778
imp 14779 89
imp 14699 14780
imp 14781 89
imp 14695 14782
imp 14783 89
imp 1532 14784
imp 477 14785
imp 14246 14786
imp 12147 14787
imp 14222 14788
all 14789
all 14790
all 14791
all 14792
= 1470 304
+ 11392 1
= 14795 273
imp 14796 89
all 14797
imp 14798 89
imp 14799 299
= 1539 564
imp 14801 89
all 14802
imp 14803 89
= 1544 414
= 169 2795
imp 14806 89
all 14807
imp 14808 89
imp 14809 369
all 14810
all 14811
s 2831
* 14813 5
s 14814
= 374 14815
imp 14816 89
all 14817
imp 14818 89
* 1 14815
+ 14820 263
= 17 14821
imp 14822 89
all 14823
imp 14824 89
imp 14825 89
imp 14819 14826
imp 14827 89
imp 14828 89
imp 14812 14829
imp 14830 89
imp 14831 89
imp 329 14832
imp 14833 89
imp 14834 89
all 14835
imp 14836 89
imp 14837 89
all 14838
imp 14839 89
imp 14840 1623
imp 14841 89
imp 14842 89
imp 14805 14843
imp 14844 89
imp 14845 89
all 14846
imp 14847 89
imp 14848 89
all 14849
imp 14850 89
imp 14851 89
all 14852
imp 14853 89
imp 14854 89
all 14855
imp 14856 89
imp 14804 14857
imp 14858 89
imp 14800 14859
imp 14860 89
imp 1532 14861
imp 477 14862
imp 1530 14863
imp 14383 14864
imp 14794 14865
all 14866
all 14867
all 14868
all 14869
all 14870
spec 1655 839 3696
spec 14871 450 14872
spec 14793 794 14873
spec 14689 373 14874
spec 14578 14076 14875
spec 14443 451 14876
spec 14281 14073 14877
= 14155 1
+ 450 263
s 14880
+ 839 273
s 14882
= 14883 193
refl 14881
law 14885
subst 14884 14880 478 3696 14886
+ 263 273
+ 51 14888
+ 51 14889
= 1 14883
= 14883 1
+ 14889 51
+ 273 478
+ 51 14894
+ 14895 51
= 14896 1
+ 14888 51
+ 51 14898
+ 14894 51
+ 51 14900
= 14901 231
= 14900 1
+ 51 273
+ 263 14904
+ 273 231
+ 51 1539
= 14906 14907
+ 478 8
+ 5 2607
= 14909 14910
all 14911
spec 34 263 3696
spec 14912 51 14913
spec 14908 273 14914
+ 273 51
+ 263 14916
+ 478 51
+ 273 14918
= 14919 1539
+ 1 478
= 2607 14921
spec 15 273 3696
spec 14922 51 14923
refl 14917
law 14925
subst 14920 14916 14904 14924 14926
+ 14894 1
+ 273 2607
= 14928 14929
+ 478 5
+ 14931 1
= 14932 14909
all 14933
spec 23 263 3696
spec 14934 273 14935
spec 14930 51 14936
subst 14903 14917 14905 14927 14937
subst 14903 14905 14889 14915 14938
refl 14899
law 14940
subst 14902 14898 14889 14939 14941
+ 14895 1
+ 51 14928
= 14943 14944
+ 51 5
+ 14946 1
+ 51 8
= 14947 14948
all 14949
spec 23 51 3696
spec 14950 14888 14951
spec 14945 51 14952
subst 14897 14899 14890 14942 14953
s 14889
= 1 14896
+ 14889 0
s 14957
+ 14895 0
s 14959
= 14960 193
add0 14889
law 14962
refl 14958
law 14964
subst 14961 14957 14889 14963 14965
addS 14889 0
law 14967
subst 14897 14958 14955 14966 14968
refl 14893
law 14970
subst 14956 14893 14955 14969 14971
= 14882 1
+ 14904 263
+ 51 478
+ 14975 273
= 14976 1
+ 51 5241
+ 51 6609
= 14979 231
spec 14922 263 14923
refl 14978
law 14982
subst 14980 5241 14888 14981 14983
+ 14975 1
+ 51 2607
= 14985 14986
spec 14950 273 14951
spec 14987 263 14988
subst 14977 14978 14889 14984 14989
+ 1 273
= 14882 14991
= 839 1
= 1 14918
= 14918 1
+ 273 0
s 14996
+ 478 0
s 14998
= 14999 193
add0 273
law 15001
refl 14997
law 15003
subst 15000 14996 273 15002 15004
addS 273 0
law 15006
subst 14995 14997 450 15005 15007
refl 14916
law 15009
subst 14994 14916 450 15008 15010
subst 14993 14916 14904 14924 15011
refl 14880
law 15013
subst 14992 450 14904 15012 15014
subst 14973 14974 14889 14990 15015
subst 14884 14880 14889 15016 14886
subst 14892 14955 14893 14972 15017
subst 14892 14893 14890 14954 15018
subst 14891 14881 14890 15019 14886
+ 51 263
+ 14904 15021
+ 14975 14904
= 15023 1
+ 273 15021
+ 51 15025
+ 478 14904
+ 51 15027
= 15028 231
= 15027 1
+ 478 231
= 15031 14986
+ 277 8
+ 5 515
= 15033 15034
all 15035
spec 34 273 3696
spec 15036 51 15037
spec 15032 263 15038
subst 15030 14978 14889 14984 15039
refl 15026
law 15041
subst 15029 15025 14889 15040 15042
spec 14987 15021 14988
subst 15024 15026 14890 15043 15044
+ 14904 373
+ 14975 450
= 15047 14985
= 450 1
+ 263 51
= 1539 14991
spec 15 263 3696
spec 15051 51 15052
= 1 14916
= 14916 1
+ 263 0
s 15056
= 14997 193
add0 263
law 15059
refl 15057
law 15061
subst 15058 15056 263 15060 15062
addS 263 0
law 15064
subst 15055 15057 373 15063 15065
refl 15050
law 15067
subst 15054 15050 373 15066 15068
subst 15049 15050 15021 15053 15069
refl 15046
law 15071
subst 15048 373 15021 15070 15072
+ 1 450
= 14155 15074
refl 14153
law 15076
subst 15075 450 14904 15012 15077
subst 14879 15046 15022 15073 15078
subst 14879 15022 14890 15045 15079
subst 14879 14890 14881 15020 15080
subst 14879 14881 839 14887 15081
mp 14154 14878 15082
= 449 531
imp 15084 89
all 15085
imp 15086 89
+ 536 112
= 17 15088
imp 15089 89
all 15090
imp 15091 89
imp 15092 89
imp 15087 15093
imp 15094 89
imp 15095 89
imp 528 15096
imp 15097 89
imp 15098 89
imp 329 15099
imp 15100 89
imp 15101 89
all 15102
imp 15103 89
imp 15104 89
all 15105
imp 15106 89
* 529 112
s 15108
+ 15109 1
= 15110 2030
imp 15111 89
all 15112
imp 15113 89
+ 2035 15108
= 17 15115
imp 15116 89
all 15117
imp 15118 89
imp 15119 89
imp 15114 15120
imp 15121 89
imp 15122 89
imp 2027 15123
imp 15124 89
imp 15125 89
imp 329 15126
imp 15127 89
imp 15128 89
all 15129
imp 15130 89
imp 15131 89
all 15132
imp 15133 89
imp 15107 15134
spec 1464 478 3696
spec 15135 17 15136
mp 2165 15137 3696
mp 14152 15083 15138
* 645 112
s 15140
+ 15141 1
= 15142 1959
imp 15143 89
all 15144
imp 15145 89
+ 1964 15140
= 17 15147
imp 15148 89
all 15149
imp 15150 89
imp 15151 89
imp 15146 15152
imp 15153 89
imp 15154 89
imp 1956 15155
imp 15156 89
imp 15157 89
imp 329 15158
imp 15159 89
imp 15160 89
all 15161
imp 15162 89
imp 15163 89
all 15164
imp 15165 89
imp 13031 15166
spec 1464 273 3696
spec 15167 5 15168
mp 2189 15169 3696
mp 14127 15139 15170
+ 7462 1
= 15172 2292
imp 15173 89
all 15174
imp 15175 89
+ 2297 7461
= 17 15177
imp 15178 89
all 15179
imp 15180 89
imp 15181 89
imp 15176 15182
imp 15183 89
imp 15184 89
imp 2289 15185
imp 15186 89
imp 15187 89
imp 329 15188
imp 15189 89
imp 15190 89
all 15191
imp 15192 89
imp 15193 89
all 15194
imp 15195 89
imp 13386 15196
spec 1464 263 3696
spec 15197 1 15198
mp 12981 15199 3696
mp 14102 15171 15200
* 14076 451
* 15202 2056
= 15203 1
* 5 14073
* 15205 127
* 450 15206
* 451 1
* 15208 112
* 373 15209
+ 15207 15210
* 17 451
* 15212 263
* 839 15213
* 14076 5
* 15215 127
* 450 15216
+ 15214 15217
= 15218 1
* 450 17
* 373 17
+ 15220 15221
* 839 112
* 450 112
+ 15223 15224
* 193 112
= 15225 15226
= 1 277
= 1 14882
subst 15229 14880 478 3696 15014
refl 478
law 15231
subst 15228 478 14880 15230 15232
= 15225 1
+ 13090 13113
+ 17 15235
+ 17 15236
* 14881 17
* 14883 112
= 1 15239
= 15239 1
* 14890 17
+ 51 14895
* 15243 112
= 15244 1
* 14889 17
+ 6903 15246
* 14895 112
+ 6865 15248
= 15249 1
+ 17 15246
+ 112 15248
= 15252 113
= 15248 1
* 14888 17
+ 6903 15255
* 14894 112
+ 6865 15257
= 15258 1
+ 17 15255
+ 112 15257
= 15261 113
= 15257 1
+ 13100 8908
+ 13102 13775
= 15265 1
+ 13090 8908
+ 9338 13775
+ 9338 1
= 15268 15269
refl 15267
law 15271
subst 15270 8908 13113 13780 15272
+ 1 13775
= 15265 15274
refl 15264
law 15276
subst 15275 13100 13090 13108 15277
subst 15266 15267 15235 15273 15278
* 14894 1
+ 13078 13077
= 15280 15281
* 14931 1
+ 13077 59
= 15283 15284
all 15285
spec 80 263 3696
spec 15286 273 15287
spec 15282 17 15288
subst 15263 15264 15235 15279 15289
refl 15260
law 15291
subst 15262 15255 15235 15290 15292
+ 1 15257
= 15258 15294
spec 56 17 3696
refl 15256
law 15297
subst 15295 6903 17 15296 15298
subst 15259 15260 15236 15293 15299
* 14895 1
+ 55 15280
= 15301 15302
* 14946 1
+ 55 59
= 15304 15305
all 15306
spec 80 51 3696
spec 15307 14888 15308
spec 15303 17 15309
subst 15254 15256 15236 15300 15310
refl 15251
law 15312
subst 15253 15246 15236 15311 15313
+ 1 15248
= 15249 15315
refl 15247
law 15317
subst 15316 6903 17 15296 15318
subst 15250 15251 15237 15314 15319
* 15243 1
+ 55 15301
= 15321 15322
spec 15307 14889 15308
spec 15323 17 15324
subst 15245 15247 15237 15320 15325
= 15239 13127
refl 15238
law 15328
subst 15327 14881 14890 15019 15329
subst 15241 15242 15237 15326 15330
subst 15240 15238 15237 15331 15329
+ 17 13113
+ 17 13090
+ 15333 15334
+ 112 9399
+ 112 9338
+ 15336 15337
= 15338 1
+ 13113 15334
+ 17 15340
+ 9399 15337
+ 112 15342
= 15343 113
= 15342 1
+ 13113 13090
+ 17 15346
+ 9399 9338
+ 112 15348
= 15349 113
+ 9399 1
+ 1 9399
= 15351 15352
spec 15 13113 3696
spec 15353 13090 15354
refl 15347
law 15356
subst 15350 15346 15235 15355 15357
+ 9399 113
+ 112 15351
= 15359 15360
* 127 277
+ 15362 8
+ 15362 1
+ 5 15364
= 15363 15365
all 15366
spec 34 13113 3696
spec 15367 17 15368
spec 15361 13090 15369
subst 15345 15347 15236 15358 15370
refl 15341
law 15372
subst 15344 15340 15236 15371 15373
+ 15336 1
= 15375 15360
+ 127 5
+ 15377 1
+ 127 8
= 15378 15379
all 15380
spec 23 17 3696
spec 15381 13113 15382
spec 15376 15334 15383
subst 15339 15341 15237 15374 15384
+ 15333 15221
+ 15336 15224
= 15387 15375
= 15224 1
* 15021 17
* 14904 112
= 15391 1
+ 6903 13100
+ 6865 13102
= 15394 1
+ 17 13100
+ 112 13102
= 15397 113
refl 15396
law 15399
subst 15398 13100 13090 13108 15400
+ 1 13102
= 15394 15402
refl 15393
law 15404
subst 15403 6903 17 15296 15405
subst 15395 15396 15334 15401 15406
* 14904 1
+ 55 13078
= 15408 15409
spec 15307 263 15308
spec 15410 17 15411
subst 15392 15393 15334 15407 15412
= 15224 13127
refl 15221
law 15415
subst 15414 373 15021 15070 15416
subst 15389 15390 15334 15413 15417
refl 15386
law 15419
subst 15388 15221 15334 15418 15420
+ 1 15224
= 15225 15422
= 15223 1
* 14904 17
* 14975 112
= 15426 1
+ 6903 8908
+ 6865 13775
= 15429 1
+ 17 8908
+ 112 13775
= 15432 113
refl 15431
law 15434
subst 15433 8908 13113 13780 15435
= 15429 15274
refl 15428
law 15438
subst 15437 6903 17 15296 15439
subst 15430 15431 15333 15436 15440
* 14975 1
+ 55 13077
= 15442 15443
spec 15307 273 15308
spec 15444 17 15445
subst 15427 15428 15333 15441 15446
= 15223 13127
refl 15220
law 15449
subst 15448 450 14904 15012 15450
subst 15424 15425 15333 15447 15451
refl 15222
law 15453
subst 15423 15220 15333 15452 15454
subst 15234 15386 15335 15421 15455
subst 15234 15335 15237 15385 15456
subst 15234 15237 15238 15332 15457
subst 15227 14880 478 15233 15458
* 839 1
+ 15460 15217
= 15461 15225
= 1 15213
+ 273 373
= 15464 478
imp 11914 299
imp 8883 12854
imp 15467 89
imp 15468 89
imp 11920 15469
imp 15470 89
imp 15471 89
all 15472
imp 15473 89
imp 15474 89
all 15475
imp 15476 89
imp 15477 89
all 15478
imp 15479 89
imp 15480 89
all 15481
imp 15482 89
imp 11919 15483
imp 15484 89
imp 15466 15485
imp 15486 89
+ 478 450
= 15488 277
* 70 263
= 15490 112
imp 14207 15491
imp 2165 15492
imp 13194 15493
imp 15489 15494
imp 13229 15495
+ 277 839
= 15497 831
= 592 127
imp 14334 15499
imp 10926 15500
imp 13289 15501
imp 15498 15502
imp 13263 15503
all 15504
+ 831 803
= 15506 289
imp 14469 480
imp 1614 15508
imp 1579 15509
imp 15507 15510
imp 13336 15511
all 15512
all 15513
imp 477 1616
imp 2637 15515
imp 8883 15516
imp 11920 15517
imp 13433 15518
all 15519
all 15520
all 15521
imp 13446 299
imp 3562 1620
imp 15524 89
imp 15525 89
imp 403 15526
imp 15527 89
imp 15528 89
imp 13453 15529
imp 15530 89
imp 15531 89
all 15532
imp 15533 89
imp 15534 89
all 15535
imp 15536 89
imp 15537 89
all 15538
imp 15539 89
imp 15540 89
all 15541
imp 15542 89
imp 13452 15543
imp 15544 89
imp 15523 15545
imp 15546 89
imp 591 1869
imp 8071 15548
imp 13205 15549
imp 15547 15550
all 15551
all 15552
all 15553
all 15554
= 3496 273
imp 15556 89
all 15557
imp 15558 89
imp 15559 299
= 1539 312
imp 15561 89
all 15562
imp 15563 89
= 1544 413
imp 3527 1623
imp 15566 89
imp 15567 89
imp 15565 15568
imp 15569 89
imp 15570 89
all 15571
imp 15572 89
imp 15573 89
all 15574
imp 15575 89
imp 15576 89
all 15577
imp 15578 89
imp 15579 89
all 15580
imp 15581 89
imp 15564 15582
imp 15583 89
imp 15560 15584
imp 15585 89
= 1470 284
imp 2577 1870
imp 15587 15588
imp 15586 15589
all 15590
all 15591
all 15592
all 15593
all 15594
spec 1879 478 3696
spec 15595 273 15596
spec 15555 127 15597
spec 15522 373 15598
spec 15514 17 15599
spec 15505 5 15600
spec 15496 14073 15601
mp 15487 15602 3696
= 15488 1
subst 15229 14880 14889 15016 15014
= 15488 2607
refl 15464
law 15607
subst 15606 373 15021 15070 15608
subst 15604 15025 14889 15040 15609
subst 15604 14889 14880 15605 15610
subst 15604 14880 478 3696 15611
mp 15465 15603 15612
mp 2165 15613 3696
mp 2189 15614 3696
mp 14102 15615 15200
refl 15206
law 15617
subst 15463 15206 17 15616 15618
* 450 1
+ 15223 15620
= 15621 15225
= 1 15216
= 14880 478
imp 11948 310
imp 11975 484
imp 15626 89
imp 15627 89
imp 8883 15628
imp 15629 89
imp 15630 89
imp 11951 15631
imp 15632 89
imp 15633 89
all 15634
imp 15635 89
imp 15636 89
all 15637
imp 15638 89
imp 15639 89
all 15640
imp 15641 89
imp 15642 89
all 15643
imp 15644 89
imp 8978 15645
imp 15646 89
imp 15625 15647
imp 15648 89
= 7867 803
imp 15650 89
all 15651
imp 15652 89
imp 15653 299
= 14221 291
imp 14246 1620
imp 15656 89
imp 15657 89
imp 8071 15658
imp 15659 89
imp 15660 89
imp 15655 15661
imp 15662 89
imp 15663 89
all 15664
imp 15665 89
imp 15666 89
all 15667
imp 15668 89
imp 15669 89
all 15670
imp 15671 89
imp 15672 89
all 15673
imp 15674 89
imp 8853 15675
imp 15676 89
imp 15654 15677
imp 15678 89
= 14882 277
* 14208 127
= 15681 112
imp 13386 15682
imp 14152 15683
imp 13194 15684
imp 15680 15685
imp 15679 15686
= 2535 1479
imp 15688 89
all 15689
imp 15690 89
imp 15691 7821
= 14347 284
imp 14407 8950
imp 15694 89
imp 15695 89
imp 2577 15696
imp 15697 89
imp 15698 89
imp 15693 15699
imp 15700 89
imp 15701 89
all 15702
imp 15703 89
imp 15704 89
all 15705
imp 15706 89
imp 15707 89
all 15708
imp 15709 89
imp 15710 89
all 15711
imp 15712 89
imp 8750 15713
imp 15714 89
imp 15692 15715
imp 15716 89
+ 803 478
= 15718 831
= 1909 127
imp 13031 15720
imp 11214 15721
imp 13289 15722
imp 15719 15723
imp 15717 15724
all 15725
= 3010 645
imp 15727 89
all 15728
imp 15729 89
imp 15730 8818
= 2535 282
imp 15732 89
all 15733
imp 15734 89
= 14481 312
imp 14541 8825
imp 15737 89
imp 15738 89
imp 3041 15739
imp 15740 89
imp 15741 89
imp 15736 15742
imp 15743 89
imp 15744 89
all 15745
imp 15746 89
imp 15747 89
all 15748
imp 15749 89
imp 15750 89
all 15751
imp 15752 89
imp 15753 89
all 15754
imp 15755 89
imp 15735 15756
imp 15757 89
imp 15731 15758
imp 15759 89
+ 1479 277
= 15761 289
imp 15107 593
imp 11846 15763
imp 1579 15764
imp 15762 15765
imp 15760 15766
all 15767
all 15768
= 4138 529
imp 15770 89
all 15771
imp 15772 89
imp 15773 8813
= 3010 291
imp 15775 89
all 15776
imp 15777 89
= 14590 679
imp 14650 13312
imp 15780 89
imp 15781 89
imp 4169 15782
imp 15783 89
imp 15784 89
imp 15779 15785
imp 15786 89
imp 15787 89
all 15788
imp 15789 89
imp 15790 89
all 15791
imp 15792 89
imp 15793 89
all 15794
imp 15795 89
imp 15796 89
all 15797
imp 15798 89
imp 15778 15799
imp 15800 89
imp 15774 15801
imp 15802 89
imp 477 480
imp 11975 15804
imp 8883 15805
imp 11951 15806
imp 15803 15807
all 15808
all 15809
all 15810
= 305 1587
imp 15812 89
all 15813
imp 15814 89
imp 15815 299
= 4138 284
imp 15817 89
all 15818
imp 15819 89
= 14700 314
imp 403 14763
imp 15822 89
imp 15823 89
imp 15821 15824
imp 15825 89
imp 15826 89
all 15827
imp 15828 89
imp 15829 89
all 15830
imp 15831 89
imp 15832 89
all 15833
imp 15834 89
imp 15835 89
all 15836
imp 15837 89
imp 15820 15838
imp 15839 89
imp 15816 15840
imp 15841 89
imp 14246 1869
imp 8071 15843
imp 15655 15844
imp 15842 15845
all 15846
all 15847
all 15848
all 15849
spec 15595 450 15596
spec 15850 112 15851
spec 15811 263 15852
spec 15769 17 15853
spec 15726 451 15854
spec 15687 1 15855
mp 15649 15856 3696
mp 15624 15857 3696
mp 2165 15858 3696
mp 14127 15859 15170
mp 12981 15860 3696
refl 15209
law 15862
subst 15623 15209 17 15861 15863
subst 15622 17 15209 15864 15454
subst 15462 17 15206 15619 15865
subst 15219 15222 14076 15459 15866
* 1 10359
* 5 2476
* 1 15869
* 263 273
* 112 15871
* 5 15872
* 1 15873
* 5 9338
* 1 15875
* 1 10300
* 127 263
* 5 15878
* 1 15879
* 127 15871
* 5 15881
* 1 15882
* 5 9446
* 1 15884
+ 15883 15885
+ 15880 15886
+ 15877 15887
+ 15876 15888
+ 15874 15889
+ 15870 15890
+ 15868 15891
= 1 15218
+ 15874 15876
+ 15870 15894
+ 15868 15895
+ 15888 15896
* 17 15871
* 5 15898
* 273 478
* 263 15900
* 17 15901
* 5 15902
* 17 9480
* 5 15904
+ 15903 15905
+ 15899 15906
+ 13091 15907
* 5 9542
* 17 9446
* 5 15910
* 127 15900
* 17 15912
* 5 15913
* 127 478
* 17 15915
* 5 15916
+ 15914 15917
+ 15911 15918
+ 15909 15919
+ 15908 15920
= 15921 1
+ 15876 15887
+ 15874 15923
+ 15870 15924
+ 15868 15925
+ 15877 15926
+ 15917 15907
+ 15914 15928
+ 15911 15929
+ 15909 15930
+ 13091 15931
= 15932 1
+ 15877 15925
+ 15868 15934
+ 13091 15930
+ 15909 15936
+ 15909 1
= 15937 15938
= 15936 1
+ 15877 15924
+ 15870 15941
+ 13091 15929
+ 15911 15943
+ 15911 1
= 15944 15945
= 15943 1
+ 15877 15923
+ 15874 15948
+ 13091 15928
+ 15914 15950
+ 15914 1
= 15951 15952
+ 15917 1
+ 13091 15954
+ 13091 1
+ 15917 15956
= 15955 15957
* 17 9338
+ 15959 8
+ 15959 1
+ 5 15961
= 15960 15962
all 15963
spec 34 15877 3696
spec 15964 15876 15965
spec 15958 15887 15966
refl 15949
law 15968
subst 15953 15948 15889 15967 15969
+ 13091 15952
+ 15914 15956
= 15971 15972
spec 15964 15874 15965
spec 15973 15923 15974
subst 15947 15949 15890 15970 15975
refl 15942
law 15977
subst 15946 15941 15890 15976 15978
+ 13091 15945
+ 15911 15956
= 15980 15981
spec 15964 15870 15965
spec 15982 15924 15983
subst 15940 15942 15891 15979 15984
refl 15935
law 15986
subst 15939 15934 15891 15985 15987
+ 13091 15938
+ 15909 15956
= 15989 15990
spec 15964 15868 15965
spec 15991 15925 15992
subst 15933 15935 15892 15988 15993
+ 15887 15896
+ 15877 15995
+ 15907 15920
+ 13091 15997
= 15998 15956
= 15997 1
+ 15876 15886
+ 15874 16001
+ 15870 16002
+ 15868 16003
+ 15880 16004
+ 15917 15906
+ 15914 16006
+ 15911 16007
+ 15909 16008
+ 15899 16009
= 16010 1
+ 15880 16003
+ 15868 16012
+ 15899 16008
+ 15909 16014
= 16015 15938
= 16014 1
+ 15880 16002
+ 15870 16018
+ 15899 16007
+ 15911 16020
= 16021 15945
= 16020 1
+ 15880 16001
+ 15874 16024
+ 15899 16006
+ 15914 16026
= 16027 15952
+ 15899 15954
+ 15899 1
+ 15917 16030
= 16029 16031
* 112 15900
* 17 16033
+ 16034 8
+ 16034 1
+ 5 16036
= 16035 16037
all 16038
spec 34 15880 3696
spec 16039 15876 16040
spec 16032 15886 16041
refl 16025
law 16043
subst 16028 16024 15923 16042 16044
+ 15899 15952
+ 15914 16030
= 16046 16047
spec 16039 15874 16040
spec 16048 16001 16049
subst 16023 16025 15924 16045 16050
refl 16019
law 16052
subst 16022 16018 15924 16051 16053
+ 15899 15945
+ 15911 16030
= 16055 16056
spec 16039 15870 16040
spec 16057 16002 16058
subst 16017 16019 15925 16054 16059
refl 16013
law 16061
subst 16016 16012 15925 16060 16062
+ 15899 15938
+ 15909 16030
= 16064 16065
spec 16039 15868 16040
spec 16066 16003 16067
subst 16011 16013 15926 16063 16068
+ 15886 15896
+ 15880 16070
+ 15906 15920
+ 15899 16072
= 16073 16030
= 16072 1
+ 15876 15885
+ 15874 16076
+ 15870 16077
+ 15868 16078
+ 15883 16079
+ 15917 15905
+ 15914 16081
+ 15911 16082
+ 15909 16083
+ 15903 16084
= 16085 1
+ 15883 16078
+ 15868 16087
+ 15903 16083
+ 15909 16089
= 16090 15938
= 16089 1
+ 15883 16077
+ 15870 16093
+ 15903 16082
+ 15911 16095
= 16096 15945
= 16095 1
+ 15883 16076
+ 15874 16099
+ 15903 16081
+ 15914 16101
= 16102 15952
+ 15903 15954
+ 15903 1
+ 15917 16105
= 16104 16106
* 478 277
* 273 16108
* 112 16109
* 17 16110
+ 16111 8
+ 16111 1
+ 5 16113
= 16112 16114
all 16115
spec 34 15883 3696
spec 16116 15876 16117
spec 16107 15885 16118
refl 16100
law 16120
subst 16103 16099 16001 16119 16121
+ 15903 15952
+ 15914 16105
= 16123 16124
spec 16116 15874 16117
spec 16125 16076 16126
subst 16098 16100 16002 16122 16127
refl 16094
law 16129
subst 16097 16093 16002 16128 16130
+ 15903 15945
+ 15911 16105
= 16132 16133
spec 16116 15870 16117
spec 16134 16077 16135
subst 16092 16094 16003 16131 16136
refl 16088
law 16138
subst 16091 16087 16003 16137 16139
+ 15903 15938
+ 15909 16105
= 16141 16142
spec 16116 15868 16117
spec 16143 16078 16144
subst 16086 16088 16004 16140 16145
+ 15885 15896
+ 15883 16147
+ 15905 15920
+ 15903 16149
= 16150 16105
= 16149 1
+ 15885 15895
+ 15868 16153
+ 15905 15919
+ 15909 16155
= 16156 15938
= 16155 1
+ 15885 15894
+ 15870 16159
+ 15905 15918
+ 15911 16161
= 16162 15945
= 16161 1
+ 15885 15876
+ 15874 16165
+ 15905 15917
+ 15914 16167
= 16168 15952
+ 15905 1
+ 1 15905
= 16170 16171
spec 15 15885 3696
spec 16172 15876 16173
refl 16166
law 16175
subst 16169 16165 16076 16174 16176
+ 15905 15952
+ 15914 16170
= 16178 16179
* 112 9564
* 17 16181
+ 16182 8
+ 16182 1
+ 5 16184
= 16183 16185
all 16186
spec 34 15885 3696
spec 16187 15874 16188
spec 16180 15876 16189
subst 16164 16166 16077 16177 16190
refl 16160
law 16192
subst 16163 16159 16077 16191 16193
+ 15905 15945
+ 15911 16170
= 16195 16196
spec 16187 15870 16188
spec 16197 15894 16198
subst 16158 16160 16078 16194 16199
refl 16154
law 16201
subst 16157 16153 16078 16200 16202
+ 15905 15938
+ 15909 16170
= 16204 16205
spec 16187 15868 16188
spec 16206 15895 16207
subst 16152 16154 16079 16203 16208
refl 16148
law 16210
subst 16151 16147 16079 16209 16211
+ 15906 1
+ 15903 16170
= 16213 16214
+ 16111 5
+ 16216 1
= 16217 16112
all 16218
spec 23 15883 3696
spec 16219 15885 16220
spec 16215 15896 16221
subst 16075 16148 16080 16212 16222
subst 16075 16080 16004 16146 16223
refl 16071
law 16225
subst 16074 16070 16004 16224 16226
+ 15907 1
+ 15899 16213
= 16228 16229
+ 16034 5
+ 16231 1
= 16232 16035
all 16233
spec 23 15880 3696
spec 16234 15886 16235
spec 16230 15896 16236
subst 16000 16071 16005 16227 16237
subst 16000 16005 15926 16069 16238
refl 15996
law 16240
subst 15999 15995 15926 16239 16241
+ 15908 1
+ 13091 16228
= 16243 16244
+ 15959 5
+ 16246 1
= 16247 15960
all 16248
spec 23 15877 3696
spec 16249 15887 16250
spec 16245 15896 16251
subst 15922 15996 15927 16242 16252
subst 15922 15927 15892 15994 16253
+ 15888 15210
+ 15908 15217
= 16256 16243
= 15217 1
+ 15868 15876
* 15021 16259
+ 15909 15917
* 14904 16261
= 16262 1
+ 15870 15874
+ 16259 16264
+ 15911 15914
+ 16261 16266
= 16267 1
+ 15876 16264
+ 15868 16269
+ 15917 16266
+ 15909 16271
= 16272 15938
= 16271 1
+ 15876 15874
+ 15870 16275
+ 15917 15914
+ 15911 16277
= 16278 15945
+ 1 15917
= 15954 16280
spec 15 15876 3696
spec 16281 15874 16282
refl 16276
law 16284
subst 16279 16275 15894 16283 16285
+ 15917 15945
+ 15911 15954
= 16287 16288
* 263 277
* 112 16290
* 17 16291
+ 16292 8
+ 16292 1
+ 5 16294
= 16293 16295
all 16296
spec 34 15876 3696
spec 16297 15870 16298
spec 16289 15874 16299
subst 16274 16276 15895 16286 16300
refl 16270
law 16302
subst 16273 16269 15895 16301 16303
+ 16261 1
+ 15909 15954
= 16305 16306
* 17 2476
+ 16308 5
+ 16309 1
+ 16308 8
= 16310 16311
all 16312
spec 23 15868 3696
spec 16313 15876 16314
spec 16307 16264 16315
subst 16268 16270 15896 16304 16316
* 51 16259
* 263 16259
+ 16318 16319
* 51 16261
* 273 16261
+ 16321 16322
= 16323 1
+ 16259 16319
+ 16261 16322
= 16326 16305
= 16322 1
* 263 15868
* 263 15876
+ 16329 16330
* 273 15909
* 273 15917
+ 16332 16333
= 16334 1
+ 15870 16330
+ 15911 16333
= 16337 15945
= 16333 1
* 263 15875
* 1 16340
* 273 15916
* 5 16342
= 16343 59
= 16342 1
* 263 9338
* 5 16346
* 273 15915
* 17 16348
= 16349 70
= 16348 1
* 2476 273
* 9446 1
* 127 13078
= 16353 16354
* 13124 1
* 263 59
= 16356 16357
all 16358
spec 86 112 3696
spec 16359 263 16360
spec 16355 273 16361
* 263 112
* 16363 273
* 273 127
* 16365 478
= 16366 13764
spec 13106 112 13107
refl 16364
law 16369
subst 16367 16363 2476 16368 16370
= 1 16366
* 16365 1
* 127 1
* 273 16374
= 16373 16375
spec 13141 112 13142
spec 16376 273 16377
subst 16372 16364 16346 16378 16370
subst 16351 16364 16352 16371 16379
subst 16351 16352 15872 16362 16380
refl 16347
law 16382
subst 16350 16346 15872 16381 16383
* 2412 9338
spec 13116 9338 13122
* 13124 9338
* 8908 15915
* 1 15915
= 16388 16389
refl 16387
law 16391
subst 16390 13124 2412 13129 16392
= 1 16388
spec 13136 9338 13143
subst 16394 16387 16340 16395 16392
subst 16345 16387 16385 16393 16396
subst 16345 16385 16347 16386 16397
subst 16345 16347 15873 16384 16398
refl 16341
law 16400
subst 16344 16340 15873 16399 16401
* 1 263
* 16403 15875
* 9245 1
* 5 13078
= 16405 16406
spec 86 1 3696
spec 85 263 16408
spec 16407 15875 16409
* 263 1
* 16411 15875
* 13791 15916
* 1 15916
= 16413 16414
spec 13106 1 13107
refl 16412
law 16417
subst 16415 16411 16403 16416 16418
= 1 16413
* 13791 1
* 273 59
= 16421 16422
spec 13141 1 13142
spec 16423 15875 16424
subst 16420 16412 16330 16425 16418
subst 16339 16412 16404 16419 16426
subst 16339 16404 16341 16410 16427
subst 16339 16341 15874 16402 16428
refl 16336
law 16430
subst 16338 16330 15874 16429 16431
+ 1 16333
= 16334 16433
= 16332 1
* 263 10359
* 1 16436
* 273 9542
* 5 16438
= 16439 59
= 16438 1
* 5 16363
* 17 16365
= 16443 70
refl 16442
law 16445
subst 16444 16363 2476 16368 16446
* 2412 112
spec 13116 112 13122
* 13124 112
* 8908 127
* 1 127
= 16451 16452
refl 16450
law 16454
subst 16453 13124 2412 13129 16455
= 1 16451
spec 13136 112 13143
subst 16457 16450 16436 16458 16455
subst 16441 16450 16448 16456 16459
subst 16441 16448 16442 16449 16460
subst 16441 16442 15869 16447 16461
refl 16437
law 16463
subst 16440 16436 15869 16462 16464
* 16403 10359
spec 16407 10359 16409
* 16411 10359
* 13791 9542
* 1 9542
= 16469 16470
refl 16468
law 16472
subst 16471 16411 16403 16416 16473
= 1 16469
spec 16423 10359 16424
subst 16475 16468 16329 16476 16473
subst 16435 16468 16466 16474 16477
subst 16435 16466 16437 16467 16478
subst 16435 16437 15870 16465 16479
refl 16331
law 16481
subst 16434 16329 15870 16480 16482
subst 16335 16336 16264 16432 16483
* 273 15938
+ 16332 13078
= 16485 16486
* 478 8
+ 13137 13077
= 16488 16489
all 16490
spec 74 263 3696
spec 16491 15868 16492
spec 16487 15876 16493
subst 16328 16331 16264 16484 16494
refl 16325
law 16496
subst 16327 16319 16264 16495 16497
+ 1 16322
= 16323 16499
= 16321 1
* 51 15868
* 51 15876
+ 16502 16503
* 51 15909
* 51 15917
+ 16505 16506
= 16507 1
+ 15868 16503
+ 15909 16506
= 16510 15938
spec 56 15876 3696
refl 16509
law 16513
subst 16511 16503 15876 16512 16514
+ 1 16506
= 16507 16516
spec 56 15868 3696
refl 16504
law 16519
subst 16517 16502 15868 16518 16520
subst 16508 16509 16259 16515 16521
* 51 15938
+ 16505 55
= 16523 16524
* 51 8
+ 237 55
= 16526 16527
all 16528
spec 74 51 3696
spec 16529 15868 16530
spec 16525 15876 16531
subst 16501 16504 16259 16522 16532
refl 16320
law 16534
subst 16500 16318 16259 16533 16535
subst 16324 16325 16265 16498 16536
spec 15410 16259 15411
subst 16263 16320 16265 16537 16538
subst 16263 16265 15896 16317 16539
* 15021 15209
* 14904 15216
= 16542 15408
= 15216 1
* 1 9245
+ 64 16545
* 16546 112
* 5 13785
+ 13095 16548
* 16549 127
= 16550 1
* 64 112
* 16545 112
+ 16552 16553
* 13095 127
* 16548 127
+ 16555 16556
= 16557 1
+ 15868 16553
+ 15909 16556
= 16560 15938
= 16556 1
* 9245 112
* 1 16563
* 13785 127
* 5 16565
= 16566 59
= 16565 1
* 5 13102
* 478 127
* 17 16570
= 16571 70
spec 13778 112 13779
refl 16569
law 16574
subst 16572 13102 9338 16573 16575
spec 13788 112 13789
subst 16568 16569 15875 16576 16577
refl 16564
law 16579
subst 16567 16563 15875 16578 16580
* 16548 1
* 5 13786
= 16582 16583
spec 85 9245 16408
spec 16584 112 16585
subst 16562 16564 15876 16581 16586
refl 16559
law 16588
subst 16561 16553 15876 16587 16589
+ 1 16556
= 16557 16591
* 13095 1
* 5 70
= 16593 16594
spec 85 5 16408
spec 16595 112 16596
refl 16554
law 16598
subst 16592 16552 15868 16597 16599
subst 16558 16559 16259 16590 16600
* 16549 1
+ 16593 16582
= 16602 16603
+ 13097 5
* 16605 1
+ 13159 59
= 16606 16607
all 16608
spec 80 64 3696
spec 16609 16545 16610
spec 16604 112 16611
subst 16551 16554 16259 16601 16612
= 15216 16452
= 15215 1
+ 5 9245
* 16616 1
+ 17 13785
* 16618 5
= 16619 1
+ 59 16405
* 13785 5
+ 69 16622
= 16623 1
+ 64 16405
+ 13095 16622
+ 13095 1
= 16626 16627
= 16622 1
* 5 13105
* 17 2443
= 16631 1
* 64 273
spec 16595 273 16596
* 69 478
= 16635 13764
= 70 9322
spec 66 5 3696
spec 16637 1 16638
refl 592
law 16640
subst 16636 59 64 16639 16641
= 1 16635
spec 13120 1 13121
spec 84 273 16644
subst 16643 592 16630 16645 16641
subst 16632 592 16633 16642 16646
subst 16632 16633 16545 16634 16647
* 17 13137
= 16649 70
spec 13778 1 13779
refl 16406
law 16652
subst 16650 13078 13105 16651 16653
spec 13788 1 13789
subst 16629 16406 16630 16654 16655
subst 16629 16630 16545 16648 16656
refl 16625
law 16658
subst 16628 16405 16545 16657 16659
+ 1 16622
= 16623 16661
refl 16621
law 16663
subst 16662 59 64 16639 16664
subst 16624 16625 16546 16660 16665
* 16618 1
+ 70 13786
= 16667 16668
* 135 1
+ 935 59
= 16670 16671
all 16672
spec 80 5 3696
spec 16673 9245 16674
spec 16669 1 16675
subst 16620 16621 16546 16666 16676
= 15215 64
= 14076 1
* 14904 5
* 14975 17
= 16681 1
+ 237 13791
+ 6903 13793
= 16684 1
+ 5 13791
+ 17 13793
= 16687 25
refl 16686
law 16689
subst 16688 13791 9245 13796 16690
+ 1 13793
= 16684 16692
spec 56 5 3696
refl 16683
law 16695
subst 16693 237 5 16694 16696
subst 16685 16686 16616 16691 16697
spec 15444 5 15445
subst 16682 16683 16616 16698 16699
= 14076 9322
refl 451
law 16702
subst 16701 450 14904 15012 16703
subst 16679 16680 16616 16700 16704
refl 15208
law 16706
subst 16678 451 16616 16705 16707
subst 16615 16617 16546 16677 16708
subst 16614 15208 16546 16709 15863
subst 16544 16547 16259 16613 16710
refl 16541
law 16712
subst 16543 15209 16259 16711 16713
* 1 15216
= 15217 16715
refl 15210
law 16717
subst 16716 373 15021 15070 16718
subst 16258 16541 16260 16714 16719
subst 16258 16260 15896 16540 16720
refl 16255
law 16722
subst 16257 15210 15896 16721 16723
+ 1 15217
= 15218 16725
= 15214 1
+ 15877 15880
* 14904 16728
+ 13091 15899
* 14975 16730
= 16731 1
+ 16728 15886
+ 16730 1
+ 13091 16030
= 16734 16735
spec 16249 15880 16250
spec 16736 15886 16737
* 51 16728
* 273 16728
+ 16739 16740
* 51 16730
* 478 16730
+ 16742 16743
= 16744 1
+ 16728 16740
+ 16730 16743
= 16747 16734
= 16743 1
+ 15885 15883
spec 16172 15883 16173
* 273 15877
* 273 15880
+ 16752 16753
* 478 13091
* 478 15899
+ 16755 16756
= 16757 1
+ 15885 16753
+ 15905 16756
= 16760 16170
= 16756 1
* 273 15879
* 1 16763
* 478 15898
* 5 16765
= 16766 59
= 16765 1
* 273 15878
* 5 16769
* 478 15871
* 17 16771
= 16772 70
= 16771 1
* 127 8905
* 263 8778
= 16776 16411
spec 13778 263 13779
refl 16775
law 16779
subst 16777 8905 15871 16778 16780
* 9446 263
* 9480 1
* 263 13077
= 16783 16784
all 16423
spec 86 127 3696
spec 16786 273 16787
spec 16785 263 16788
* 16365 263
* 478 263
* 16791 273
= 16792 13105
spec 13778 127 13779
refl 16790
law 16795
subst 16793 16365 9446 16794 16796
= 1 16792
* 16791 1
* 478 16411
= 16799 16800
spec 13808 127 13809
spec 16801 263 16802
subst 16798 16790 16769 16803 16796
subst 16774 16790 16782 16797 16804
subst 16774 16782 16775 16789 16805
subst 16774 16775 15881 16781 16806
refl 16770
law 16808
subst 16773 16769 15881 16807 16809
* 9245 15878
spec 13788 15878 13789
* 13791 15878
* 13793 15871
* 1 15871
= 16814 16815
refl 16813
law 16817
subst 16816 13791 9245 13796 16818
= 1 16814
spec 13803 15878 13810
subst 16820 16813 16763 16821 16818
subst 16768 16813 16811 16819 16822
subst 16768 16811 16770 16812 16823
subst 16768 16770 15882 16810 16824
refl 16764
law 16826
subst 16767 16763 15882 16825 16827
* 13105 15879
* 2443 1
* 5 13077
= 16830 16831
spec 85 273 16408
spec 16832 15879 16833
* 13078 15879
* 13137 15898
* 1 15898
= 16836 16837
refl 16835
law 16839
subst 16838 13078 13105 16651 16840
= 1 16836
spec 13808 1 13809
spec 13140 15879 16843
subst 16842 16835 16753 16844 16840
subst 16762 16835 16829 16841 16845
subst 16762 16829 16764 16834 16846
subst 16762 16764 15883 16828 16847
refl 16759
law 16849
subst 16761 16753 15883 16848 16850
+ 1 16756
= 16757 16852
= 16755 1
* 273 10300
* 1 16855
* 478 13090
* 5 16857
= 16858 59
= 16857 1
* 5 16365
* 17 16791
= 16862 70
refl 16861
law 16864
subst 16863 16365 9446 16794 16865
* 9245 127
spec 13788 127 13789
* 13791 127
* 13793 263
= 16870 16403
refl 16869
law 16872
subst 16871 13791 9245 13796 16873
= 1 16870
spec 13803 127 13810
subst 16875 16869 16855 16876 16873
subst 16860 16869 16867 16874 16877
subst 16860 16867 16861 16868 16878
subst 16860 16861 15884 16866 16879
refl 16856
law 16881
subst 16859 16855 15884 16880 16882
* 13105 10300
spec 16832 10300 16833
* 13078 10300
* 13137 13090
* 1 13090
= 16887 16888
refl 16886
law 16890
subst 16889 13078 13105 16651 16891
= 1 16887
spec 13140 10300 16843
subst 16893 16886 16752 16894 16891
subst 16854 16886 16884 16892 16895
subst 16854 16884 16856 16885 16896
subst 16854 16856 15885 16883 16897
refl 16754
law 16899
subst 16853 16752 15885 16898 16900
subst 16758 16759 16750 16851 16901
* 478 15956
+ 16755 13077
= 16903 16904
* 277 8
* 277 1
+ 13804 16907
= 16906 16908
all 16909
spec 74 273 3696
spec 16910 15877 16911
spec 16905 15880 16912
subst 16749 16754 16750 16902 16913
subst 16749 16750 15886 16751 16914
refl 16746
law 16916
subst 16748 16740 15886 16915 16917
+ 1 16743
= 16744 16919
= 16742 1
* 51 15877
* 51 15880
+ 16922 16923
* 51 13091
* 51 15899
+ 16925 16926
= 16927 1
+ 15877 16923
+ 13091 16926
= 16930 15956
spec 56 15880 3696
refl 16929
law 16933
subst 16931 16923 15880 16932 16934
+ 1 16926
= 16927 16936
spec 56 15877 3696
refl 16924
law 16939
subst 16937 16922 15877 16938 16940
subst 16928 16929 16728 16935 16941
* 51 15956
+ 16925 55
= 16943 16944
spec 16529 15877 16530
spec 16945 15880 16946
subst 16921 16924 16728 16942 16947
refl 16741
law 16949
subst 16920 16739 16728 16948 16950
subst 16745 16746 16733 16918 16951
spec 15444 16728 15445
subst 16732 16741 16733 16952 16953
subst 16732 16733 15888 16738 16954
* 14904 15206
* 14975 15213
= 16957 15442
= 15213 1
* 1 2412
+ 64 16960
* 16961 127
+ 13095 13760
* 16963 263
= 16964 1
* 64 127
* 16960 127
+ 16966 16967
* 13760 263
+ 13158 16969
= 16970 1
+ 15877 16967
+ 13091 16969
= 16973 15956
= 16969 1
* 2412 127
* 1 16976
* 13113 263
* 5 16978
= 16979 59
= 16978 1
* 5 9009
* 17 8905
= 16983 70
spec 13106 127 13107
refl 16982
law 16986
subst 16984 9009 15878 16985 16987
spec 13116 127 13122
subst 16981 16982 15879 16988 16989
refl 16977
law 16991
subst 16980 16976 15879 16990 16992
* 13760 1
* 5 13114
= 16994 16995
spec 85 2412 16408
spec 16996 127 16997
subst 16975 16977 15880 16993 16998
refl 16972
law 17000
subst 16974 16967 15880 16999 17001
+ 1 16969
= 16970 17003
spec 16595 127 16596
refl 16968
law 17006
subst 17004 16966 15877 17005 17007
subst 16971 16972 16728 17002 17008
* 16963 1
+ 16593 16994
= 17010 17011
spec 16609 16960 16610
spec 17012 127 17013
subst 16965 16968 16728 17009 17014
= 15213 16403
= 15212 1
+ 1 16403
* 5 17018
* 17 16616
= 17020 1
* 5 16403
+ 59 17022
* 17 9245
+ 69 17024
= 17025 1
+ 64 17022
+ 13095 17024
= 17028 16627
= 17024 1
* 64 263
spec 16595 263 16596
= 13082 13105
refl 1909
law 17034
subst 17033 59 64 16639 17035
= 1 13082
spec 84 263 16644
subst 17037 1909 17022 17038 17035
subst 17030 1909 17031 17036 17039
subst 17030 17031 16960 17032 17040
refl 17027
law 17042
subst 17029 17022 16960 17041 17043
+ 1 17024
= 17025 17045
refl 17023
law 17047
subst 17046 59 64 16639 17048
subst 17026 17027 16961 17044 17049
* 112 8
+ 148 935
= 17051 17052
all 17053
spec 74 5 3696
spec 17054 1 17055
spec 72 16403 17056
subst 17021 17023 16961 17050 17057
= 15212 70
= 451 1
* 15021 1
= 16680 1
+ 55 16411
= 16683 1
+ 1 16411
= 16686 8
refl 17065
law 17067
subst 17066 16411 16403 16416 17068
+ 1 13791
= 16683 17070
spec 56 1 3696
refl 17063
law 17073
subst 17071 55 1 17072 17074
subst 17064 17065 17018 17069 17075
spec 15410 1 15411
subst 17062 17063 17018 17076 17077
= 451 64
refl 14073
law 17080
subst 17079 373 15021 15070 17081
subst 17060 17061 17018 17078 17082
refl 15205
law 17084
subst 17059 14073 17018 17083 17085
subst 17017 17019 16961 17058 17086
subst 17016 15205 16961 17087 15618
subst 16959 16962 16728 17015 17088
refl 16956
law 17090
subst 16958 15206 16728 17089 17091
* 1 15213
= 15214 17093
refl 15207
law 17095
subst 17094 450 14904 15012 17096
subst 16727 16956 16729 17092 17097
subst 16727 16729 15888 16955 17098
refl 15211
law 17100
subst 16726 15207 15888 17099 17101
subst 15219 16255 15897 16724 17102
subst 15219 15897 15892 16254 17103
subst 15893 15211 15892 17104 17101
* 5 15871
* 1 17106
+ 17107 16545
+ 16960 17108
+ 64 17109
+ 112 127
* 17110 17111
* 17 15900
* 5 17113
+ 17114 16548
+ 13760 17115
+ 13095 17116
+ 127 263
* 17117 17118
= 17119 1
+ 15868 15877
+ 17121 15925
+ 15909 13091
+ 17123 15930
= 17124 1
+ 17123 1
= 17126 15990
spec 16313 15877 16314
spec 17127 15925 17128
subst 17125 15935 15892 15988 17129
* 64 17111
* 17109 17111
+ 17131 17132
* 13095 17118
* 17116 17118
+ 17134 17135
= 17136 1
+ 17121 17132
+ 17123 17135
= 17139 17126
= 17135 1
+ 15870 15880
+ 17142 16002
+ 15911 15899
+ 17144 16007
= 17145 1
+ 17144 1
= 17147 16056
* 112 9480
* 17 17149
+ 17150 5
+ 17151 1
+ 17150 8
= 17152 17153
all 17154
spec 23 15870 3696
spec 17155 15880 17156
spec 17148 16002 17157
subst 17146 16019 15925 16054 17158
* 16960 17111
* 17108 17111
+ 17160 17161
* 13760 17118
* 17115 17118
+ 17163 17164
= 17165 1
+ 17142 17161
+ 17144 17164
= 17168 17147
= 17164 1
+ 15874 15883
+ 17171 16076
+ 15914 15903
+ 17173 16081
= 17174 1
+ 17173 1
= 17176 16124
* 263 16108
* 112 17178
* 17 17179
+ 17180 5
+ 17181 1
+ 17180 8
= 17182 17183
all 17184
spec 23 15874 3696
spec 17185 15883 17186
spec 17177 16076 17187
subst 17175 16100 16002 16122 17188
* 17107 17111
* 16545 17111
+ 17190 17191
* 17114 17118
* 16548 17118
+ 17193 17194
= 17195 1
+ 17171 17191
+ 17173 17194
= 17198 17176
= 17194 1
* 16545 127
+ 16553 17201
* 16548 263
+ 16556 17203
= 17204 1
+ 15876 17201
+ 15917 17203
= 17207 15954
= 17203 1
* 1 16867
* 13785 263
* 5 17211
= 17212 59
= 17211 1
subst 17214 16861 15884 16866 16868
refl 17210
law 17216
subst 17213 16867 15884 17215 17217
spec 16584 127 16585
subst 17209 17210 15885 17218 17219
refl 17206
law 17221
subst 17208 17201 15885 17220 17222
+ 1 17203
= 17204 17224
refl 17202
law 17226
subst 17225 16553 15876 16587 17227
subst 17205 17206 16076 17223 17228
* 16548 128
+ 16556 16582
= 17230 17231
* 112 277
* 17 17233
* 17234 8
* 17234 5
* 17234 1
+ 17236 17237
= 17235 17238
all 17239
spec 74 16545 3696
spec 17240 112 17241
spec 17232 127 17242
subst 17200 17202 16076 17229 17243
refl 17197
law 17245
subst 17199 17191 16076 17244 17246
+ 1 17194
= 17195 17248
= 17193 1
* 17107 112
* 17107 127
+ 17251 17252
* 17114 127
* 17114 263
+ 17254 17255
= 17256 1
+ 15874 17252
+ 15914 17255
= 17259 15952
= 17255 1
* 17106 127
* 1 17262
* 17113 263
* 5 17264
= 17265 59
= 17264 1
* 15871 127
* 5 17268
* 15900 263
* 17 17270
= 17271 70
= 17270 1
* 263 9446
* 273 9480
= 17275 1
* 15878 273
* 15871 1
* 263 13078
= 17278 17279
spec 16786 263 16787
spec 17280 273 17281
* 9009 273
* 8905 478
= 17284 13764
refl 17283
law 17286
subst 17285 9009 15878 16985 17287
= 1 17284
* 8905 1
* 273 16411
= 17290 17291
spec 13141 127 13142
spec 17292 273 17293
subst 17289 17283 17274 17294 17287
subst 17276 17283 17277 17288 17295
subst 17276 17277 15881 17282 17296
* 263 16365
* 273 16791
= 17299 13078
refl 17298
law 17301
subst 17300 16365 9446 16794 17302
* 15900 1
* 273 13077
= 17304 17305
spec 13141 273 13142
spec 17306 127 17307
subst 17273 17298 17274 17303 17308
subst 17273 17274 15881 17297 17309
refl 17269
law 17311
subst 17272 17268 15881 17310 17312
* 17113 1
* 17 17304
= 17314 17315
spec 13120 15871 13121
spec 17316 127 17317
subst 17267 17269 15882 17313 17318
refl 17263
law 17320
subst 17266 17262 15882 17319 17321
* 17114 1
* 5 17314
= 17323 17324
spec 85 17106 16408
spec 17325 127 17326
subst 17261 17263 15883 17322 17327
refl 17258
law 17329
subst 17260 17252 15883 17328 17330
+ 1 17255
= 17256 17332
= 17254 1
* 17106 112
* 1 17335
* 17113 127
* 5 17337
= 17338 59
= 17337 1
* 15871 112
* 5 17341
* 15900 127
* 17 17343
= 17344 70
= 17343 1
* 263 13102
* 273 16570
= 17348 13078
refl 17347
law 17350
subst 17349 13102 9338 16573 17351
spec 17306 112 17307
subst 17346 17347 16346 17352 17353
subst 17346 16346 15872 16381 17354
refl 17342
law 17356
subst 17345 17341 15872 17355 17357
spec 17316 112 17317
subst 17340 17342 15873 17358 17359
refl 17336
law 17361
subst 17339 17335 15873 17360 17362
spec 17325 112 17326
subst 17334 17336 15874 17363 17364
refl 17253
law 17366
subst 17333 17251 15874 17365 17367
subst 17257 17258 17171 17331 17368
* 17114 128
+ 17254 17323
= 17370 17371
* 112 16108
* 17 17373
* 17374 8
* 17374 5
* 17374 1
+ 17376 17377
= 17375 17378
all 17379
spec 74 17107 3696
spec 17380 112 17381
spec 17372 127 17382
subst 17250 17253 17171 17369 17383
refl 17192
law 17385
subst 17249 17190 17171 17384 17386
subst 17196 17197 17172 17247 17387
* 17115 1
+ 17323 16582
= 17389 17390
+ 17374 5
* 17392 1
+ 17377 59
= 17393 17394
all 17395
spec 80 17107 3696
spec 17396 16545 17397
spec 17391 17111 17398
subst 17170 17192 17172 17388 17399
subst 17170 17172 16002 17189 17400
refl 17167
law 17402
subst 17169 17161 16002 17401 17403
+ 1 17164
= 17165 17405
= 17163 1
* 16960 112
+ 17408 16967
* 13760 127
+ 17410 16969
= 17411 1
+ 15870 16967
+ 15911 16969
= 17414 15945
refl 17413
law 17416
subst 17415 16967 15880 16999 17417
= 17411 17003
= 17410 1
* 1 16448
* 13113 127
* 5 17422
= 17423 59
= 17422 1
subst 17425 16442 15869 16447 16449
refl 17421
law 17427
subst 17424 16448 15869 17426 17428
spec 16996 112 16997
subst 17420 17421 15870 17429 17430
refl 17409
law 17432
subst 17419 17408 15870 17431 17433
subst 17412 17413 17142 17418 17434
* 13760 128
+ 17410 16994
= 17436 17437
* 17 9399
* 17439 8
* 17439 5
* 17439 1
+ 17441 17442
= 17440 17443
all 17444
spec 74 16960 3696
spec 17445 112 17446
spec 17438 127 17447
subst 17407 17409 17142 17435 17448
refl 17162
law 17450
subst 17406 17160 17142 17449 17451
subst 17166 17167 17143 17404 17452
* 17116 1
+ 16994 17389
= 17454 17455
+ 17439 5
* 17457 1
+ 17442 59
= 17458 17459
all 17460
spec 80 16960 3696
spec 17461 17108 17462
spec 17456 17111 17463
subst 17141 17162 17143 17453 17464
subst 17141 17143 15925 17159 17465
refl 17138
law 17467
subst 17140 17132 15925 17466 17468
+ 1 17135
= 17136 17470
= 17134 1
+ 16552 16966
+ 16555 13158
= 17474 1
+ 15868 16966
+ 15909 13158
= 17477 15938
refl 17476
law 17479
subst 17478 16966 15877 17005 17480
+ 1 13158
= 17474 17482
refl 17473
law 17484
subst 17483 16552 15868 16597 17485
subst 17475 17476 17121 17481 17486
* 13095 128
+ 16555 16593
= 17488 17489
* 13097 8
* 13097 5
+ 17492 13159
= 17491 17493
all 17494
spec 74 64 3696
spec 17495 112 17496
spec 17490 127 17497
subst 17472 17473 17121 17487 17498
refl 17133
law 17500
subst 17471 17131 17121 17499 17501
subst 17137 17138 17122 17469 17502
* 17117 1
+ 16593 17454
= 17504 17505
spec 16609 17109 16610
spec 17506 17111 17507
subst 17120 17133 17122 17503 17508
subst 17120 17122 15892 17130 17509
* 17110 794
* 17117 2056
= 17512 17504
+ 1 263
= 8232 17514
spec 15 127 3696
spec 17515 112 17516
refl 17511
law 17518
subst 17513 794 17111 17517 17519
* 1 2056
= 15203 17521
= 15202 1
* 16616 17018
* 16618 16616
= 17525 1
+ 16961 17108
+ 16963 1
+ 13760 1
+ 13095 17529
= 17528 17530
+ 16605 1
+ 13097 8
= 17532 17533
all 17534
spec 23 64 3696
spec 17535 16960 17536
spec 17531 17108 17537
* 9245 17018
+ 17019 17539
* 13785 16616
+ 17020 17541
= 17542 1
+ 16961 17539
+ 16963 17541
= 17545 17528
= 17541 1
+ 16545 17107
+ 16548 1
+ 1 16548
= 17549 17550
spec 15 16545 3696
spec 17551 17107 17552
* 9245 16403
+ 16405 17554
* 13785 9245
+ 16622 17556
= 17557 1
+ 16545 17554
+ 16548 17556
= 17560 17549
= 17556 1
* 5 16815
* 5 15900
* 17 17564
= 17565 1
* 64 15871
spec 16595 15871 16596
* 59 15871
* 69 15900
* 1 15900
= 17570 17571
refl 17569
law 17573
subst 17572 59 64 16639 17574
= 1 17570
spec 84 15871 16644
subst 17576 17569 17563 17577 17574
subst 17566 17569 17567 17575 17578
subst 17566 17567 17107 17568 17579
* 273 16403
* 5 17581
* 478 9245
* 17 17583
= 17584 70
= 17583 1
* 1 8905
* 5 8778
= 17588 59
refl 17587
law 17590
subst 17589 8905 15871 16778 17591
* 13105 263
spec 16832 263 16833
* 13078 263
* 13137 273
= 17596 13105
refl 17595
law 17598
subst 17597 13078 13105 16651 17599
= 1 17596
spec 13140 263 16843
subst 17601 17595 17581 17602 17599
subst 17586 17595 17593 17600 17603
subst 17586 17593 17587 17594 17604
subst 17586 17587 16815 17592 17605
refl 17582
law 17607
subst 17585 17581 16815 17606 17608
spec 13788 16403 13789
subst 17562 17582 17563 17609 17610
subst 17562 17563 17107 17580 17611
refl 17559
law 17613
subst 17561 17554 17107 17612 17614
+ 1 17556
= 17557 17616
refl 17555
law 17618
subst 17617 16405 16545 16657 17619
subst 17558 17559 17548 17615 17620
* 13785 8
+ 16622 13786
= 17622 17623
* 17233 8
* 17233 5
* 17233 1
+ 17626 17627
= 17625 17628
all 17629
spec 74 9245 3696
spec 17630 1 17631
spec 17624 16403 17632
subst 17547 17555 17548 17621 17633
subst 17547 17548 17108 17553 17634
refl 17544
law 17636
subst 17546 17539 17108 17635 17637
+ 1 17541
= 17542 17639
refl 17540
law 17641
subst 17640 17019 16961 17058 17642
subst 17543 17544 17527 17638 17643
spec 16669 17018 16675
subst 17526 17540 17527 17644 17645
subst 17526 17527 17110 17538 17646
* 16616 14073
* 16618 451
= 17649 16667
refl 17648
law 17651
subst 17650 14073 17018 17083 17652
* 1 451
= 15202 17654
refl 14074
law 17656
subst 17655 451 16616 16705 17657
subst 17523 17648 17524 17653 17658
subst 17523 17524 17110 17647 17659
refl 14075
law 17661
subst 17522 14074 17110 17660 17662
subst 15204 17511 17112 17520 17663
subst 15204 17112 15892 17510 17664
subst 15204 15892 15211 17105 17665
subst 15204 15211 14076 15867 17666
mp 14077 15201 17667
mp 14072 3696 17668
intro 17669
gen 17670
mp 12983 12984 17671
intro 17672
dne 17673
mp 14041 3696 17674
intro 17675
gen 17676
mp 12983 12984 17677
intro 17678
dne 17679
mp 14009 3696 17680
intro 17681
gen 17682
mp 12983 12984 17683
intro 17684
dne 17685
intro 17686
intro 17687
intro 17688
gen 17689
gen 17690
gen 17691
gen 17692
gen 17693
mp 2094 13984 17694
intro 17695
mp 1641 3696 3696
intro 17697
intro 17698
mp 1643 3696 17699
intro 17700
dne 17701
spec 1541 112 3696
mp 1471 17703 3696
intro 17704
mp 1543 17702 17705
= 13087 112
= 13088 127
* 9108 478
= 17709 263
* 9009 277
= 17711 273
* 8905 831
= 17713 1
= 7867 1554
imp 17715 89
all 17716
imp 17717 89
+ 1559 831
= 17 17719
imp 17720 89
all 17721
imp 17722 89
imp 17723 89
imp 17718 17724
imp 17725 89
imp 17726 89
imp 1552 17727
imp 17728 89
imp 17729 89
imp 329 17730
imp 17731 89
imp 17732 89
all 17733
imp 17734 89
imp 17735 89
all 17736
imp 17737 89
= 2535 566
imp 17739 89
all 17740
imp 17741 89
+ 571 289
= 17 17743
imp 17744 89
all 17745
imp 17746 89
imp 17747 89
imp 17742 17748
imp 17749 89
imp 17750 89
imp 563 17751
imp 17752 89
imp 17753 89
imp 329 17754
imp 17755 89
imp 17756 89
all 17757
imp 17758 89
imp 17759 89
all 17760
imp 17761 89
= 449 566
imp 17763 89
all 17764
imp 17765 89
+ 571 112
= 17 17767
imp 17768 89
all 17769
imp 17770 89
imp 17771 89
imp 17766 17772
imp 17773 89
imp 17774 89
imp 563 17775
imp 17776 89
imp 17777 89
imp 329 17778
imp 17779 89
imp 17780 89
all 17781
imp 17782 89
imp 17783 89
all 17784
imp 17785 89
imp 17786 10071
imp 17762 17787
= 449 3051
imp 17789 89
all 17790
imp 17791 89
+ 3056 112
= 17 17793
imp 17794 89
all 17795
imp 17796 89
imp 17797 89
imp 17792 17798
imp 17799 89
imp 17800 89
imp 3048 17801
imp 17802 89
imp 17803 89
imp 329 17804
imp 17805 89
imp 17806 89
all 17807
imp 17808 89
imp 17809 89
all 17810
imp 17811 89
imp 17812 104
imp 3076 17813
all 17814
spec 1867 289 3696
spec 17815 273 17816
spec 17788 17 17817
mp 17738 17818 3696
mp 1579 17819 3696
refl 273
law 17821
subst 6927 273 17 17820 17822
* 16403 831
= 17824 112
= 1 273
= 7460 1589
imp 17827 89
all 17828
imp 17829 89
+ 1594 277
= 17 17831
imp 17832 89
all 17833
imp 17834 89
imp 17835 89
imp 17830 17836
imp 17837 89
imp 17838 89
imp 1586 17839
imp 17840 89
imp 17841 89
imp 329 17842
imp 17843 89
imp 17844 89
all 17845
imp 17846 89
imp 17847 89
all 17848
imp 17849 89
= 449 1554
imp 17851 89
all 17852
imp 17853 89
+ 1559 112
= 17 17855
imp 17856 89
all 17857
imp 17858 89
imp 17859 89
imp 17854 17860
imp 17861 89
imp 17862 89
imp 1552 17863
imp 17864 89
imp 17865 89
imp 329 17866
imp 17867 89
imp 17868 89
all 17869
imp 17870 89
imp 17871 89
all 17872
imp 17873 89
= 273 1
imp 17874 17875
imp 17738 17876
imp 17786 104
imp 591 17878
all 17879
spec 1867 831 3696
spec 17880 263 17881
spec 17877 5 17882
mp 17850 17883 3696
mp 1614 17884 3696
refl 263
law 17886
subst 17826 263 5 17885 17887
* 70 831
= 17889 112
= 1 263
= 1533 647
imp 17892 89
all 17893
imp 17894 89
+ 652 478
= 17 17896
imp 17897 89
all 17898
imp 17899 89
imp 17900 89
imp 17895 17901
imp 17902 89
imp 17903 89
imp 1897 17904
imp 17905 89
imp 17906 89
imp 329 17907
imp 17908 89
imp 17909 89
all 17910
imp 17911 89
imp 17912 89
all 17913
imp 17914 89
= 7460 531
imp 17916 89
all 17917
imp 17918 89
+ 536 277
= 17 17920
imp 17921 89
all 17922
imp 17923 89
imp 17924 89
imp 17919 17925
imp 17926 89
imp 17927 89
imp 528 17928
imp 17929 89
imp 17930 89
imp 329 17931
imp 17932 89
imp 17933 89
all 17934
imp 17935 89
imp 17936 89
all 17937
imp 17938 89
= 263 1
imp 15107 17940
imp 17939 17941
= 449 1589
imp 17943 89
all 17944
imp 17945 89
+ 1594 112
= 17 17947
imp 17948 89
all 17949
imp 17950 89
imp 17951 89
imp 17946 17952
imp 17953 89
imp 17954 89
imp 1586 17955
imp 17956 89
imp 17957 89
imp 329 17958
imp 17959 89
imp 17960 89
all 17961
imp 17962 89
imp 17963 89
all 17964
imp 17965 89
imp 17966 104
imp 1614 17967
all 17968
spec 1867 478 3696
spec 17969 127 17970
spec 17942 1 17971
mp 17915 17972 3696
imp 1171 369
all 17974
all 17975
* 256 5
s 17977
= 412 17978
imp 17979 89
all 17980
imp 17981 89
* 1 17978
+ 17983 127
= 17 17984
imp 17985 89
all 17986
imp 17987 89
imp 17988 89
imp 17982 17989
imp 17990 89
imp 17991 89
imp 17976 17992
imp 17993 89
imp 17994 89
imp 329 17995
imp 17996 89
imp 17997 89
all 17998
imp 17999 89
imp 18000 89
all 18001
imp 18002 89
= 1544 8810
+ 1 127
+ 1 277
= 18005 18006
= 127 277
imp 18007 18008
= 17514 13
= 263 5
imp 18010 18011
all 18012
spec 46 112 3696
spec 18013 478 18014
spec 18009 831 18015
= 290 1
= 1 8739
refl 8810
law 18019
subst 18018 8810 289 3696 18020
subst 18017 289 8810 18021 3696
mp 18004 18016 18022
subst 18003 112 478 18023 3696
mp 13031 17973 18024
refl 127
law 18026
subst 17891 127 1 18025 18027
subst 17890 1 127 18028 3696
subst 17825 5 263 17888 18029
subst 17714 17 273 17823 18030
intro 18031
mp 1616 3696 3696
intro 18033
intro 18034
mp 1618 3696 18035
intro 18036
dne 18037
mp 1616 18032 18038
intro 18039
mp 477 3696 3696
intro 18041
intro 18042
mp 1618 3696 18043
intro 18044
dne 18045
mp 477 18040 18046
intro 18047
mp 1619 3696 3696
intro 18049
intro 18050
mp 1621 3696 18051
intro 18052
dne 18053
mp 1619 18048 18054
intro 18055
mp 1614 3696 3696
intro 18057
intro 18058
mp 1621 3696 18059
intro 18060
dne 18061
mp 1614 18056 18062
intro 18063
mp 1622 3696 3696
intro 18065
intro 18066
mp 1624 3696 18067
intro 18068
dne 18069
mp 1622 18064 18070
intro 18071
mp 1579 3696 3696
intro 18073
intro 18074
mp 1624 3696 18075
intro 18076
dne 18077
mp 1579 18072 18078
intro 18079
mp 1625 3696 3696
intro 18081
intro 18082
mp 1627 3696 18083
intro 18084
dne 18085
mp 1625 18080 18086
intro 18087
mp 1545 3696 3696
intro 18089
intro 18090
mp 1627 3696 18091
intro 18092
dne 18093
mp 1545 18088 18094
intro 18095
mp 1628 18096 3696
mp 17712 3696 18097
intro 18098
gen 18099
mp 1630 3696 18100
intro 18101
dne 18102
mp 17710 3696 18103
intro 18104
gen 18105
mp 1633 3696 18106
intro 18107
dne 18108
mp 17708 3696 18109
intro 18110
gen 18111
mp 1636 3696 18112
intro 18113
dne 18114
mp 17707 3696 18115
intro 18116
gen 18117
mp 1639 17706 18118
intro 18119
dne 18120
intro 18121
intro 18122
intro 18123
intro 18124
intro 18125
gen 18126
gen 18127
gen 18128
gen 18129
gen 18130
gen 18131
gen 18132
mp 1880 17696 18133
intro 18134
= 412 3182
imp 18136 89
all 18137
imp 18138 89
+ 3187 127
= 17 18140
imp 18141 89
all 18142
imp 18143 89
imp 18144 89
imp 18139 18145
imp 18146 89
imp 18147 89
imp 13907 18148
imp 18149 89
imp 18150 89
imp 329 18151
imp 18152 89
imp 18153 89
all 18154
imp 18155 89
imp 18156 89
all 18157
imp 18158 89
imp 13918 104
imp 18159 18160
all 18161
all 18162
imp 1867 18163
all 18164
imp 1767 104
imp 1708 18166
all 18167
all 18168
ind 1867
spec 1769 5 3696
mp 1708 18171 3696
subst 9960 51 1 13899 18172
intro 18173
intro 18174
gen 18175
gen 18176
mp 18169 18170 18177
= 17 984
imp 18179 89
imp 477 18180
imp 18181 89
imp 18182 89
all 18183
imp 9476 369
all 18185
all 18186
imp 4634 89
imp 18187 18188
imp 18189 89
imp 18190 89
imp 329 18191
imp 18192 89
imp 18193 89
all 18194
imp 18195 89
imp 18196 89
all 18197
imp 18198 89
= 5 1226
imp 18200 89
imp 13047 18201
imp 18202 89
imp 18203 89
all 18204
imp 18205 89
imp 18199 18206
spec 1838 17 3696
spec 18207 5 18208
mp 18159 18209 3696
= 17 1226
imp 18211 89
imp 13047 18212
imp 18213 89
imp 18214 89
all 18215
= 412 4621
imp 18217 89
all 18218
imp 18219 89
+ 4626 127
= 17 18221
imp 18222 89
all 18223
imp 18224 89
imp 18225 89
imp 18220 18226
imp 18227 89
imp 18228 89
imp 18187 18229
imp 18230 89
imp 18231 89
imp 329 18232
imp 18233 89
imp 18234 89
all 18235
imp 18236 89
imp 18237 89
all 18238
imp 18239 89
imp 6524 369
all 18241
all 18242
imp 9529 89
imp 18243 18244
imp 18245 89
imp 18246 89
imp 329 18247
imp 18248 89
imp 18249 89
all 18250
imp 18251 89
imp 18252 89
all 18253
imp 18254 89
= 5 14073
imp 18256 89
imp 12981 18257
imp 18258 89
imp 18259 89
all 18260
imp 18261 89
imp 18255 18262
spec 1838 112 3696
spec 18263 5 18264
mp 18240 18265 3696
= 15221 1
mp 18211 3696 3696
intro 18268
intro 18269
mp 18213 3696 18270
intro 18271
dne 18272
subst 11603 17 1226 18273 11605
= 15221 14073
imp 12981 9960
imp 830 18276
imp 13386 104
imp 2189 18278
all 18279
spec 18280 5 3696
spec 18277 1 18281
= 112 1223
imp 18283 89
imp 866 18284
mp 866 3696 3696
intro 18286
intro 18287
mp 18285 3696 18288
intro 18289
dne 18290
mp 866 18282 18291
mp 13047 3696 3696
intro 18293
intro 18294
mp 18213 3696 18295
intro 18296
dne 18297
mp 13047 18292 18298
refl 1223
law 18300
subst 18275 5 1 18299 18301
subst 18267 1226 17 18274 18302
mp 18283 3696 3696
intro 18304
intro 18305
mp 18285 3696 18306
intro 18307
dne 18308
subst 13086 1223 17 18303 18309
mp 11580 3696 18310
intro 18311
gen 18312
mp 18216 18266 18313
intro 18314
dne 18315
mp 37 3696 18316
intro 18317
gen 18318
mp 18184 18210 18319
intro 18320
dne 18321
intro 18322
intro 18323
gen 18324
gen 18325
intro 18326
gen 18327
mp 18165 18178 18328
mp 1868 18135 18329
intro 18330
imp 18184 89
= 112 1226
imp 18333 89
imp 13047 18334
imp 18335 89
imp 18336 89
all 18337
imp 18338 89
s 15221
= 7 18340
imp 18341 89
all 18342
imp 18343 89
* 1 18340
+ 18345 5
= 112 18346
imp 18347 89
all 18348
imp 18349 89
imp 18350 89
imp 18344 18351
imp 18352 89
imp 18353 89
all 18354
imp 9634 89
all 18356
imp 18357 89
all 18358
spec 1016 5 3696
spec 18359 1 18360
spec 1014 112 18361
= 127 14073
imp 18363 89
imp 12981 18364
imp 18365 89
imp 18366 89
all 18367
imp 18368 89
spec 18367 1 3696
= 127 322
imp 18371 89
all 18372
imp 18373 89
imp 18374 89
imp 321 18375
imp 18376 89
= 273 342
imp 18378 89
all 18379
imp 18380 89
imp 18381 89
imp 340 18382
imp 18383 89
= 273 361
imp 18385 89
all 18386
imp 18387 89
imp 18388 89
imp 359 18389
imp 18390 89
imp 18384 18391
imp 445 18392
all 18393
all 18394
= 169 452
imp 18396 89
all 18397
imp 18398 89
+ 457 17
= 127 18400
imp 18401 89
all 18402
imp 18403 89
imp 18404 89
imp 18399 18405
imp 18406 89
imp 18407 89
imp 18395 18408
imp 18409 89
imp 18410 89
imp 18377 18411
imp 18412 89
imp 18413 89
all 18414
imp 18415 89
spec 13045 17 3696
= 317 6904
imp 18418 89
all 18419
imp 18420 89
+ 6909 51
= 112 18422
imp 18423 89
all 18424
imp 18425 89
imp 18426 89
imp 18421 18427
imp 18428 89
* 353 127
s 18430
= 352 18431
imp 18432 89
all 18433
imp 18434 89
* 1 18431
+ 18436 350
= 263 18437
imp 18438 89
all 18439
imp 18440 89
imp 18441 89
imp 18435 18442
imp 18443 89
imp 1399 18444
imp 1798 18445
all 18446
all 18447
imp 18448 18354
imp 18449 89
imp 18450 89
imp 18429 18451
imp 18452 89
spec 18414 5 3696
mp 18429 3696 3696
= 7 1059
imp 18456 89
all 18457
imp 18458 89
+ 7420 5
= 273 18460
imp 18461 89
all 18462
imp 18463 89
imp 18464 89
imp 18459 18465
imp 18466 89
+ 17978 1
= 18468 7430
imp 18469 89
all 18470
imp 18471 89
+ 7435 17977
= 273 18473
imp 18474 89
all 18475
imp 18476 89
imp 18477 89
imp 18472 18478
imp 18479 89
imp 18467 18480
imp 11383 18481
* 353 273
s 18483
= 352 18484
imp 18485 89
all 18486
imp 18487 89
* 1 18484
+ 18489 350
= 478 18490
imp 18491 89
all 18492
imp 18493 89
imp 18494 89
imp 18488 18495
imp 18496 89
imp 1186 18497
imp 6524 18498
all 18499
spec 18500 5 3696
spec 18482 1 18501
= 2607 839
imp 18503 89
all 18504
imp 18505 89
= 515 5
imp 18507 89
all 18508
imp 18509 89
imp 18510 9748
imp 11351 18511
spec 10476 273 10477
spec 18512 450 18513
mp 1798 18514 3696
spec 102 273 3696
mp 18506 18515 18516
mp 9287 18502 18517
mp 1399 18518 3696
intro 18519
intro 18520
gen 18521
gen 18522
mp 18448 3696 18523
mp 18353 18524 3696
intro 18525
mp 18450 18455 18526
intro 18527
mp 18453 18454 18528
intro 18529
mp 18416 18417 18530
intro 18531
mp 13047 3696 18532
+ 1803 1
* 2013 17
s 18535
= 18534 18536
imp 18537 89
all 18538
imp 18539 89
* 1 18536
+ 18541 1802
= 112 18542
imp 18543 89
all 18544
imp 18545 89
imp 18546 89
imp 18540 18547
imp 18548 89
= 412 18536
imp 18550 89
all 18551
imp 18552 89
+ 18541 127
= 112 18554
imp 18555 89
all 18556
imp 18557 89
imp 18558 89
imp 18553 18559
imp 18560 89
* 4619 112
s 18562
= 374 18563
imp 18564 89
all 18565
imp 18566 89
* 1 18563
+ 18568 263
= 127 18569
imp 18570 89
all 18571
imp 18572 89
imp 18573 89
imp 18567 18574
imp 18575 89
= 7 18563
imp 18577 89
all 18578
imp 18579 89
+ 18568 5
= 127 18581
imp 18582 89
all 18583
imp 18584 89
imp 18585 89
imp 18580 18586
imp 18587 89
imp 18588 13086
imp 18576 18589
* 5328 127
s 18591
= 169 18592
imp 18593 89
all 18594
imp 18595 89
* 1 18592
+ 18597 17
= 263 18598
imp 18599 89
all 18600
imp 18601 89
imp 18602 89
imp 18596 18603
imp 18604 89
= 7 18592
imp 18606 89
all 18607
imp 18608 89
+ 18597 5
= 263 18610
imp 18611 89
all 18612
imp 18613 89
imp 18614 89
imp 18609 18615
imp 18616 89
imp 18617 104
imp 18605 18618
all 18619
imp 18467 104
imp 7428 18621
all 18622
all 18623
= 478 265
imp 18625 89
all 18626
imp 18627 89
imp 18628 89
imp 262 18629
imp 18630 89
= 478 1272
imp 18632 89
all 18633
imp 18634 89
imp 18635 89
imp 1271 18636
imp 18637 89
imp 18638 104
imp 18631 18639
all 18640
all 18641
all 18642
spec 1285 17 3696
spec 18643 5 18644
spec 18624 411 18645
spec 18620 112 18646
spec 18590 1226 18647
mp 18561 18648 3696
= 374 373
imp 18650 89
all 18651
imp 18652 89
= 8263 450
imp 18654 89
all 18655
imp 18656 89
s 15224
= 7 18658
imp 18659 89
all 18660
imp 18661 89
* 1 18658
+ 18663 5
= 127 18664
imp 18665 89
all 18666
imp 18667 89
imp 18668 89
imp 18662 18669
imp 18670 89
+ 452 1
= 18672 18563
imp 18673 89
all 18674
imp 18675 89
+ 18568 451
= 127 18677
imp 18678 89
all 18679
imp 18680 89
imp 18681 89
imp 18676 18682
imp 18683 89
imp 18671 18684
imp 18657 18685
imp 9287 18445
all 18687
spec 18688 127 3696
spec 18686 1 18689
spec 92 411 3696
mp 18653 18690 18691
mp 18353 18692 3696
mp 18549 18649 18693
mp 18333 18533 18694
intro 18695
mp 18336 18370 18696
intro 18697
mp 18369 3696 18698
intro 18699
gen 18700
mp 18355 18362 18701
intro 18702
dne 18703
intro 18704
mp 1782 3696 3696
intro 18706
intro 18707
mp 1784 3696 18708
intro 18709
dne 18710
mp 1782 18705 18711
intro 18712
mp 1431 3696 3696
intro 18714
intro 18715
mp 1784 3696 18716
intro 18717
dne 18718
mp 1431 18713 18719
intro 18720
mp 1785 3696 3696
intro 18722
intro 18723
mp 1787 3696 18724
intro 18725
dne 18726
mp 1785 18721 18727
intro 18728
mp 1787 3696 10261
intro 18730
dne 18731
mp 329 18729 18732
intro 18733
mp 1788 18734 3696
mp 18339 3696 18735
intro 18736
gen 18737
mp 1790 3696 18738
intro 18739
dne 18740
mp 18332 3696 18741
intro 18742
gen 18743
mp 1793 3696 18744
intro 18745
dne 18746
intro 18747
gen 18748
gen 18749
mp 1839 18331 18750
intro 18751
= 5 51
= 17 51
= 412 6904
imp 18755 89
all 18756
imp 18757 89
+ 6909 127
= 112 18759
imp 18760 89
all 18761
imp 18762 89
imp 18763 89
imp 18758 18764
imp 18765 89
imp 6917 11584
imp 18766 18767
= 169 6866
imp 18769 89
all 18770
imp 18771 89
+ 6871 17
= 127 18773
imp 18774 89
all 18775
imp 18776 89
imp 18777 89
imp 18772 18778
imp 18779 89
= 7 6866
imp 18781 89
all 18782
imp 18783 89
+ 6871 5
= 127 18785
imp 18786 89
all 18787
imp 18788 89
imp 18789 89
imp 18784 18790
imp 18791 89
imp 18792 104
imp 18780 18793
all 18794
= 273 1272
imp 18796 89
all 18797
imp 18798 89
imp 18799 89
imp 1271 18800
imp 18801 89
imp 18802 104
imp 6832 18803
all 18804
all 18805
all 18806
spec 1285 5 3696
spec 18807 1 18808
spec 1283 0 18809
spec 18795 17 18810
spec 18768 51 18811
mp 1755 18812 3696
mp 329 18813 3696
intro 18814
mp 1755 3696 3696
intro 18816
intro 18817
mp 1757 3696 18818
intro 18819
dne 18820
mp 1755 18815 18821
intro 18822
mp 906 3696 3696
intro 18824
intro 18825
mp 1757 3696 18826
intro 18827
dne 18828
mp 906 18823 18829
intro 18830
mp 1758 3696 3696
intro 18832
intro 18833
mp 1760 3696 18834
intro 18835
dne 18836
mp 1758 18831 18837
intro 18838
mp 1760 3696 10261
intro 18840
dne 18841
mp 329 18839 18842
intro 18843
mp 1761 18844 3696
mp 18754 3696 18845
intro 18846
gen 18847
mp 1763 3696 18848
intro 18849
dne 18850
mp 18753 3696 18851
intro 18852
gen 18853
mp 1766 3696 18854
intro 18855
dne 18856
intro 18857
gen 18858
mp 1770 18752 18859
intro 18860
imp 204 89
spec 1217 1 3696
spec 1216 5 18863
mp 18862 18864 3696
mp 186 3696 18865
intro 18866
dne 18867
intro 18868
gen 18869
gen 18870
mp 1743 18861 18871
intro 18872
imp 903 1657
= 1659 263
imp 830 1717
imp 18876 89
imp 18877 89
imp 18875 18878
imp 18879 89
imp 18880 89
all 18881
imp 18882 89
imp 18883 89
all 18884
imp 18885 89
imp 18886 89
all 18887
imp 18888 89
imp 18889 89
all 18890
imp 18891 89
imp 10467 18892
imp 18893 89
imp 18874 18894
imp 18895 89
* 55 51
= 18897 1
+ 0 5
= 18899 5
+ 0 17
= 18901 17
= 18897 5
imp 10471 1657
= 2 112
imp 18905 89
all 18906
imp 18907 89
= 1659 273
imp 1506 1717
imp 18910 89
imp 18911 89
imp 18909 18912
imp 18913 89
imp 18914 89
all 18915
imp 18916 89
imp 18917 89
all 18918
imp 18919 89
imp 18920 89
all 18921
imp 18922 89
imp 18923 89
all 18924
imp 18925 89
imp 18908 18926
imp 18927 89
imp 18904 18928
imp 18929 89
imp 18903 18930
imp 1828 18931
imp 918 18932
imp 1863 18933
imp 18902 18934
= 1659 112
= 412 0
imp 18937 89
all 18938
imp 18939 89
imp 18940 1657
= 2 127
imp 18942 89
all 18943
imp 18944 89
= 1659 478
imp 2165 1717
imp 18947 89
imp 18948 89
imp 18946 18949
imp 18950 89
imp 18951 89
all 18952
imp 18953 89
imp 18954 89
all 18955
imp 18956 89
imp 18957 89
all 18958
imp 18959 89
imp 18960 89
all 18961
imp 18962 89
imp 18945 18963
imp 18964 89
imp 18941 18965
imp 18966 89
imp 1710 18967
imp 477 18968
imp 1708 18969
imp 12710 18970
imp 18936 18971
all 18972
+ 0 127
= 18974 127
= 374 0
imp 18976 89
all 18977
imp 18978 89
imp 18979 1657
= 2 263
imp 18981 89
all 18982
imp 18983 89
= 1659 277
imp 556 1717
imp 18986 89
imp 18987 89
imp 18985 18988
imp 18989 89
imp 18990 89
all 18991
imp 18992 89
imp 18993 89
all 18994
imp 18995 89
imp 18996 89
all 18997
imp 18998 89
imp 18999 89
all 19000
imp 19001 89
imp 18984 19002
imp 19003 89
imp 18980 19004
imp 19005 89
imp 1710 19006
imp 13047 19007
imp 1708 19008
imp 1684 19009
imp 18975 19010
all 19011
all 19012
= 8263 0
imp 19014 89
all 19015
imp 19016 89
imp 19017 1657
= 2 273
imp 19019 89
all 19020
imp 19021 89
= 1659 831
imp 8297 1717
imp 19024 89
imp 19025 89
imp 19023 19026
imp 19027 89
imp 19028 89
all 19029
imp 19030 89
imp 19031 89
all 19032
imp 19033 89
imp 19034 89
all 19035
imp 19036 89
imp 19037 89
all 19038
imp 19039 89
imp 19022 19040
imp 19041 89
imp 19018 19042
imp 19043 89
imp 1710 19044
imp 477 19045
imp 1708 19046
imp 830 19047
imp 18875 19048
all 19049
all 19050
all 19051
= 1533 0
imp 19053 89
all 19054
imp 19055 89
imp 19056 299
= 2 478
imp 19058 89
all 19059
imp 19060 89
= 1659 289
imp 1708 1620
imp 19063 89
imp 19064 89
imp 1579 19065
imp 19066 89
imp 19067 89
imp 19062 19068
imp 19069 89
imp 19070 89
all 19071
imp 19072 89
imp 19073 89
all 19074
imp 19075 89
imp 19076 89
all 19077
imp 19078 89
imp 19079 89
all 19080
imp 19081 89
imp 19061 19082
imp 19083 89
imp 19057 19084
imp 19085 89
imp 1532 19086
imp 477 19087
imp 1708 19088
imp 1506 19089
imp 18909 19090
all 19091
all 19092
all 19093
all 19094
spec 12925 0 12926
spec 19095 51 19096
spec 19052 5 19097
spec 19013 1 19098
spec 18973 51 19099
spec 18935 1 19100
spec 3 5 3696
mp 18900 19101 19102
mp 1424 19103 3696
mp 918 19104 3696
mp 1424 19105 3696
* 237 51
= 19107 1
= 19107 52
refl 18897
law 19110
subst 19109 55 1 17072 19111
subst 19108 52 1 12942 19112
mp 18898 19106 19113
mp 18896 3696 19114
intro 19115
gen 19116
mp 1467 12654 19117
intro 19118
dne 19119
gen 19120
mp 1739 18873 19121
intro 19122
spec 181 273 3696
= 2607 5
imp 19125 89
all 19126
imp 19127 89
= 7460 5
imp 19129 89
all 19130
imp 19131 89
imp 19128 19132
imp 11914 19133
= 7867 17
imp 19135 89
all 19136
imp 19137 89
= 7867 5
imp 19139 89
all 19140
imp 19141 89
imp 108 19142
imp 19138 19143
all 19144
spec 125 450 3696
spec 19145 263 19146
spec 19134 273 19147
mp 1537 19148 3696
mp 1543 19149 17705
mp 12845 19124 19150
intro 19151
dne 19152
intro 19153
mp 1538 3696 19154
= 8937 831
imp 13386 481
imp 19157 89
imp 19158 89
imp 10926 19159
imp 19160 89
imp 19161 89
imp 8297 19162
imp 19163 89
imp 19164 89
imp 19156 19165
imp 19166 89
imp 19167 89
all 19168
imp 19169 89
imp 19170 89
all 19171
imp 19172 89
imp 19173 89
all 19174
imp 19175 89
spec 1638 112 3696
= 9037 277
= 1533 531
imp 19179 89
all 19180
imp 19181 89
+ 536 478
= 17 19183
imp 19184 89
all 19185
imp 19186 89
imp 19187 89
imp 19182 19188
imp 19189 89
imp 19190 89
imp 528 19191
imp 19192 89
imp 19193 89
imp 329 19194
imp 19195 89
imp 19196 89
all 19197
imp 19198 89
imp 19199 89
all 19200
imp 19201 89
imp 15499 89
imp 12981 19203
imp 19204 89
imp 19205 89
imp 1908 19206
imp 19207 89
imp 19208 89
imp 19202 19209
imp 19210 89
imp 19211 89
imp 19178 19212
imp 19213 89
imp 19214 89
all 19215
imp 19216 89
imp 19217 89
all 19218
imp 19219 89
spec 19174 17 3696
= 8031 478
= 8263 647
imp 19223 89
all 19224
imp 19225 89
+ 652 273
= 17 19227
imp 19228 89
all 19229
imp 19230 89
imp 19231 89
imp 19226 19232
imp 19233 89
imp 19234 89
imp 1897 19235
imp 19236 89
imp 19237 89
imp 329 19238
imp 19239 89
imp 19240 89
all 19241
imp 19242 89
imp 19243 89
all 19244
imp 19245 89
imp 15491 89
imp 13047 19247
imp 19248 89
imp 19249 89
imp 1506 19250
imp 19251 89
imp 19252 89
imp 19246 19253
imp 19254 89
imp 19255 89
imp 19222 19256
imp 19257 89
imp 19258 89
all 19259
imp 19260 89
spec 19218 5 3696
spec 19259 1 3696
mp 1471 3696 3696
mp 1506 3696 3696
mp 1530 3696 3696
mp 1532 18041 3696
intro 19267
mp 1987 19266 19268
intro 19269
mp 2104 19265 19270
intro 19271
mp 2107 19264 19272
intro 19273
mp 2110 19263 19274
intro 19275
mp 19261 19262 19276
intro 19277
mp 19220 19221 19278
intro 19279
mp 19176 19177 19280
intro 19281
intro 19282
mp 1641 19155 19283
intro 19284
intro 19285
intro 19286
intro 19287
intro 19288
intro 19289
gen 19290
gen 19291
gen 19292
gen 19293
gen 19294
gen 19295
gen 19296
mp 1656 19123 19297
intro 19298
imp 1794 89
all 19300
imp 19301 89
imp 1468 19302
all 19303
imp 1767 89
all 19305
imp 19306 89
ind 1468
spec 19305 51 3696
mp 918 19309 3696
intro 19310
mp 19307 19308 19311
imp 13918 89
all 19313
imp 19314 89
spec 19313 58 3696
* 373 112
s 19317
+ 19318 1
= 19319 3182
imp 19320 89
all 19321
imp 19322 89
+ 3187 19317
= 17 19324
imp 19325 89
all 19326
imp 19327 89
imp 19328 89
imp 19323 19329
imp 19330 89
imp 19331 89
imp 13907 19332
imp 19333 89
imp 19334 89
imp 329 19335
imp 19336 89
imp 19337 89
all 19338
imp 19339 89
imp 19340 89
all 19341
imp 19342 89
imp 1828 19343
spec 1464 5 3696
spec 19344 1 19345
mp 1424 19346 3696
mp 1462 19316 19347
intro 19348
mp 19315 3696 19349
intro 19350
gen 19351
mp 1467 3696 19352
intro 19353
dne 19354
intro 19355
gen 19356
mp 19304 19312 19357
mp 1469 19299 19358
intro 19359
* 373 127
s 19361
+ 19362 1
= 19363 3182
imp 19364 89
all 19365
imp 19366 89
+ 3187 19361
= 17 19368
imp 19369 89
all 19370
imp 19371 89
imp 19372 89
imp 19367 19373
imp 19374 89
imp 19375 89
imp 13907 19376
imp 19377 89
imp 19378 89
imp 329 19379
imp 19380 89
imp 19381 89
all 19382
imp 19383 89
imp 19384 89
all 19385
imp 19386 89
* 450 263
s 19388
+ 19389 1
= 19390 4621
imp 19391 89
all 19392
imp 19393 89
+ 4626 19388
= 17 19395
imp 19396 89
all 19397
imp 19398 89
imp 19399 89
imp 19394 19400
imp 19401 89
imp 19402 89
imp 18187 19403
imp 19404 89
imp 19405 89
imp 329 19406
imp 19407 89
imp 19408 89
all 19409
imp 19410 89
imp 19411 89
all 19412
imp 19413 89
imp 19402 9510
imp 19415 89
imp 19416 89
all 19417
imp 19418 89
imp 19419 89
all 19420
* 256 17
spec 9541 19422 9543
* 839 273
s 19424
+ 19425 1
= 19426 5330
imp 19427 89
all 19428
imp 19429 89
+ 5335 19424
= 17 19431
imp 19432 89
all 19433
imp 19434 89
imp 19435 89
imp 19430 19436
imp 19437 89
imp 19438 89
imp 18243 19439
imp 19440 89
imp 19441 89
imp 329 19442
imp 19443 89
imp 19444 89
all 19445
imp 19446 89
imp 19447 89
all 19448
imp 19449 89
* 803 478
s 19451
+ 19452 1
= 19453 6552
imp 19454 89
all 19455
imp 19456 89
+ 6557 19451
= 17 19458
imp 19459 89
all 19460
imp 19461 89
imp 19462 89
imp 19457 19463
imp 19464 89
imp 19465 89
imp 11486 19466
imp 19467 89
imp 19468 89
imp 329 19469
imp 19470 89
imp 19471 89
all 19472
imp 19473 89
imp 19474 89
all 19475
imp 19476 89
= 263 361
imp 19478 89
all 19479
imp 19480 89
imp 19481 89
imp 359 19482
imp 19483 89
imp 9634 19484
imp 6524 19485
all 19486
all 19487
= 112 19431
imp 19489 89
all 19490
imp 19491 89
imp 19492 89
imp 19430 19493
imp 19494 89
imp 19495 89
imp 19488 19496
imp 19497 89
imp 19498 89
imp 9627 19499
imp 19500 89
imp 19501 89
all 19502
imp 19503 89
spec 19475 5 3696
spec 19502 1 3696
= 352 9690
imp 19507 89
all 19508
imp 19509 89
+ 9695 350
= 273 19511
imp 19512 89
all 19513
imp 19514 89
imp 19515 89
imp 19510 19516
imp 19517 89
spec 9738 58 9743
mp 9708 19519 9756
= 18468 6945
imp 19521 89
all 19522
imp 19523 89
+ 6950 17977
= 478 19525
imp 19526 89
all 19527
imp 19528 89
imp 19529 89
imp 19524 19530
imp 19531 89
imp 9773 19532
imp 9761 19533
= 352 9789
imp 19535 89
all 19536
imp 19537 89
+ 9794 350
= 277 19539
imp 19540 89
all 19541
imp 19542 89
imp 19543 89
imp 19538 19544
imp 19545 89
imp 1352 19546
imp 799 19547
all 19548
spec 19549 5 3696
spec 19534 1 19550
mp 445 19551 3696
mp 6537 19552 9952
mp 19518 19520 19553
intro 19554
mp 445 19555 9975
mp 368 3696 19556
intro 19557
* 6 17
s 19559
+ 19560 1
= 19561 9984
imp 19562 89
all 19563
imp 19564 89
+ 9989 19559
= 263 19566
imp 19567 89
all 19568
imp 19569 89
imp 19570 89
imp 19565 19571
imp 19572 89
+ 1481 1
= 19574 10003
imp 19575 89
all 19576
imp 19577 89
+ 10008 1480
= 263 19579
imp 19580 89
all 19581
imp 19582 89
imp 19583 89
imp 19578 19584
imp 19585 89
subst 19586 273 1 10183 3696
subst 19573 478 5 10001 19587
mp 368 3696 19588
intro 19589
mp 9688 19558 19590
intro 19591
dne 19592
intro 19593
intro 19594
gen 19595
gen 19596
mp 18187 3696 19597
mp 19402 19598 3696
intro 19599
mp 19405 9686 19600
intro 19601
mp 19408 19506 19602
intro 19603
mp 19504 19505 19604
intro 19605
intro 19606
mp 19415 3696 10207
intro 19608
dne 19609
mp 9509 19607 19610
intro 19611
mp 19402 3696 3696
intro 19613
intro 19614
mp 19415 3696 19615
intro 19616
dne 19617
mp 19402 19612 19618
intro 19619
mp 19416 19620 3696
mp 19477 3696 19621
intro 19622
gen 19623
mp 19418 3696 19624
intro 19625
dne 19626
mp 19450 3696 19627
intro 19628
gen 19629
mp 19421 19423 19630
intro 19631
dne 19632
intro 19633
mp 1414 3696 10237
intro 19635
dne 19636
mp 1333 19634 19637
intro 19638
mp 1412 3696 3696
intro 19640
intro 19641
mp 1414 3696 19642
intro 19643
dne 19644
mp 1412 19639 19645
intro 19646
mp 1415 3696 3696
intro 19648
intro 19649
mp 1417 3696 19650
intro 19651
dne 19652
mp 1415 19647 19653
intro 19654
mp 1417 3696 10261
intro 19656
dne 19657
mp 329 19655 19658
intro 19659
mp 1418 19660 3696
mp 19414 3696 19661
intro 19662
gen 19663
mp 1420 3696 19664
intro 19665
dne 19666
mp 19387 3696 19667
intro 19668
gen 19669
mp 1423 3696 19670
intro 19671
dne 19672
intro 19673
gen 19674
gen 19675
mp 1465 19360 19676
intro 19677
= 7 6975
imp 19679 89
all 19680
imp 19681 89
+ 6980 5
= 277 19683
imp 19684 89
all 19685
imp 19686 89
imp 19687 89
imp 19682 19688
imp 19689 89
imp 19690 89
all 19691
imp 1384 89
all 19693
imp 19694 89
= 289 342
imp 19696 89
all 19697
imp 19698 89
imp 19699 89
imp 340 19700
imp 19701 89
imp 19702 89
all 19703
imp 19704 89
all 19705
spec 1016 273 3696
spec 19706 263 19707
spec 19695 5 19708
* 411 277
s 19710
= 7 19711
imp 19712 89
all 19713
imp 19714 89
* 1 19711
+ 19716 5
= 831 19717
imp 19718 89
all 19719
imp 19720 89
imp 19721 89
imp 19715 19722
imp 19723 89
* 411 273
s 19725
= 169 19726
imp 19727 89
all 19728
imp 19729 89
* 1 19726
+ 19731 17
= 478 19732
imp 19733 89
all 19734
imp 19735 89
imp 19736 89
imp 19730 19737
imp 19738 89
= 7 19726
imp 19740 89
all 19741
imp 19742 89
+ 19731 5
= 478 19744
imp 19745 89
all 19746
imp 19747 89
imp 19748 89
imp 19743 19749
imp 19750 89
imp 19751 104
imp 19739 19752
* 373 478
s 19754
= 169 19755
imp 19756 89
all 19757
imp 19758 89
* 1 19755
+ 19760 17
= 277 19761
imp 19762 89
all 19763
imp 19764 89
imp 19765 89
imp 19759 19766
imp 19767 89
= 7 19755
imp 19769 89
all 19770
imp 19771 89
+ 19760 5
= 277 19773
imp 19774 89
all 19775
imp 19776 89
imp 19777 89
imp 19772 19778
imp 19779 89
imp 19780 104
imp 19768 19781
all 19782
* 256 277
s 19784
= 169 19785
imp 19786 89
all 19787
imp 19788 89
* 1 19785
+ 19790 17
= 831 19791
imp 19792 89
all 19793
imp 19794 89
imp 19795 89
imp 19789 19796
imp 19797 89
= 7 19785
imp 19799 89
all 19800
imp 19801 89
+ 19790 5
= 831 19803
imp 19804 89
all 19805
imp 19806 89
imp 19807 89
imp 19802 19808
imp 19809 89
imp 19810 104
imp 19798 19811
all 19812
all 19813
= 289 265
imp 19815 89
all 19816
imp 19817 89
imp 19818 89
imp 262 19819
imp 19820 89
= 289 1272
imp 19822 89
all 19823
imp 19824 89
imp 19825 89
imp 1271 19826
imp 19827 89
imp 19828 104
imp 19821 19829
all 19830
all 19831
all 19832
spec 1285 263 3696
spec 19833 127 19834
spec 19814 17 19835
spec 19783 1 19836
spec 19753 5 19837
imp 19724 19751
imp 1947 19839
imp 1337 9835
all 19841
spec 19842 17 3696
spec 19840 1 19843
mp 2280 19844 3696
mp 19690 19845 3696
mp 18467 19838 19846
mp 7428 19847 3696
subst 19724 1 5 19848 3696
mp 6988 3696 19849
intro 19850
gen 19851
mp 19692 19709 19852
intro 19853
dne 19854
intro 19855
intro 19856
intro 19857
gen 19858
gen 19859
gen 19860
gen 19861
gen 19862
gen 19863
gen 19864
mp 1409 19678 19865
intro 19866
imp 1043 965
imp 926 19868
all 19869
+ 4116 1
= 19871 5
imp 19872 89
all 19873
imp 19874 89
imp 19875 89
imp 19870 19876
imp 19877 89
imp 19878 89
imp 926 19879
imp 19880 89
imp 19881 89
all 19882
+ 274 1
= 19884 5
imp 19885 89
all 19886
imp 19887 89
imp 19888 89
imp 968 19889
imp 19890 89
imp 19891 89
imp 926 19892
imp 19893 89
imp 19894 89
all 19895
imp 19896 89
spec 978 113 3696
spec 19897 5 19898
imp 1384 349
imp 1798 19900
all 19901
all 19902
imp 19903 89
imp 1851 19904
imp 19905 89
imp 19906 89
all 19907
imp 19908 89
imp 19909 89
all 19910
imp 19911 89
imp 1352 1305
imp 1337 19913
all 19914
all 19915
imp 19916 89
all 19917
= 8232 5
imp 19919 89
all 19920
imp 19921 89
imp 11597 965
imp 926 19923
all 19924
= 1539 5
imp 19926 89
all 19927
imp 19928 89
imp 1384 1305
imp 1798 19930
all 19931
all 19932
imp 19933 89
all 19934
imp 19935 89
imp 19929 19936
imp 19925 19937
imp 926 19938
imp 9834 1305
imp 1171 19940
all 19941
all 19942
imp 19943 89
all 19944
imp 19945 89
imp 19128 19946
imp 968 19947
imp 926 19948
all 19949
= 282 1179
imp 19951 89
all 19952
imp 19953 89
imp 19954 89
imp 1177 19955
imp 19956 89
imp 19957 1305
imp 1171 19958
all 19959
all 19960
imp 19961 89
all 19962
imp 19963 89
imp 18510 19964
imp 968 19965
imp 926 19966
all 19967
all 19968
spec 1318 127 3696
spec 19969 112 19970
spec 19950 17 19971
spec 19939 1 19972
mp 926 19973 3696
mp 19870 19974 3696
= 8232 4116
imp 19976 89
all 19977
imp 19978 89
= 1539 274
imp 19980 89
all 19981
imp 19982 89
imp 19888 19929
imp 19983 19984
= 2607 17
imp 19986 89
all 19987
imp 19988 89
imp 108 19128
imp 19989 19990
all 19991
spec 125 127 3696
spec 19992 15377 19993
spec 19985 1 19994
= 15377 15377
spec 19977 5 3696
refl 15377
law 19998
mp 19996 19997 19999
intro 20000
mp 19979 19995 20001
mp 19875 20002 3696
mp 19922 19975 20003
imp 9834 349
imp 445 20005
all 20006
all 20007
imp 20008 89
imp 4873 20009
imp 20010 89
imp 20011 89
all 20012
imp 20013 89
imp 20014 89
all 20015
imp 20016 89
= 412 19318
imp 20018 89
all 20019
imp 20020 89
* 1 19318
+ 20022 127
= 5 20023
imp 20024 89
all 20025
imp 20026 89
imp 20027 89
imp 20021 20028
imp 20029 89
= 127 6530
imp 20031 89
all 20032
imp 20033 89
imp 20034 89
imp 6528 20035
imp 20036 89
= 112 6530
imp 20038 89
all 20039
imp 20040 89
imp 20041 89
imp 6528 20042
imp 20043 89
imp 20037 20044
imp 1798 20045
all 20046
all 20047
imp 20048 89
imp 20030 20049
imp 20050 89
imp 20051 89
all 20052
imp 11597 1091
imp 926 20054
all 20055
= 8 273
imp 20057 89
all 20058
imp 20059 89
imp 20060 1157
imp 926 20061
all 20062
* 450 127
s 20064
= 169 20065
imp 20066 89
all 20067
imp 20068 89
* 1 20065
+ 20070 17
= 5 20071
imp 20072 89
all 20073
imp 20074 89
imp 20075 89
imp 20069 20076
imp 20077 89
= 263 1179
imp 20079 89
all 20080
imp 20081 89
imp 20082 89
imp 1177 20083
imp 20084 89
imp 20085 1193
imp 445 20086
all 20087
all 20088
imp 20089 89
imp 20078 20090
imp 20091 89
imp 20092 89
all 20093
imp 20094 89
imp 961 20095
imp 20063 20096
imp 1153 20097
imp 961 1047
imp 926 20099
all 20100
= 5 7421
imp 20102 89
all 20103
imp 20104 89
imp 20105 89
imp 7419 20106
imp 20107 89
= 273 1345
imp 20109 89
all 20110
imp 20111 89
imp 20112 89
imp 1343 20113
imp 20114 89
= 112 1345
imp 20116 89
all 20117
imp 20118 89
imp 20119 89
imp 1343 20120
imp 20121 89
imp 20115 20122
imp 1171 20123
all 20124
all 20125
imp 20126 89
imp 20108 20127
imp 20128 89
imp 20129 89
all 20130
imp 20131 89
imp 1043 20132
imp 20101 20133
imp 1039 20134
all 20135
spec 1209 1 3696
spec 1208 5 20137
spec 20136 112 20138
spec 20098 17 20139
mp 922 20140 3696
mp 20056 20141 3696
= 19884 17
imp 20143 89
all 20144
imp 20145 89
= 113 274
imp 20147 89
all 20148
imp 20149 89
= 128 2523
imp 20151 89
all 20152
imp 20153 89
+ 2523 1
= 20155 5
imp 20156 89
all 20157
imp 20158 89
imp 20159 1290
imp 20154 20160
= 8232 17
imp 20162 89
all 20163
imp 20164 89
imp 108 19922
imp 20165 20166
all 20167
spec 125 17 3696
spec 20168 4116 20169
spec 20161 5 20170
+ 17 263
= 20172 4116
spec 20148 263 3696
+ 1 112
= 113 20175
spec 15 17 3696
spec 20176 263 20177
mp 20173 20174 20178
intro 20179
mp 20150 20171 20180
mp 20146 20181 3696
mp 117 20142 20182
= 8263 841
imp 20184 89
all 20185
imp 20186 89
+ 846 273
= 17 20188
imp 20189 89
all 20190
imp 20191 89
imp 20192 89
imp 20187 20193
imp 20194 89
imp 9857 349
imp 835 20196
all 20197
all 20198
imp 20199 89
imp 20195 20200
imp 20201 89
imp 20202 89
all 20203
imp 20204 89
imp 20205 89
all 20206
imp 20207 89
spec 20206 1 3696
imp 1384 20044
imp 1798 20210
all 20211
all 20212
imp 20213 89
imp 20030 20214
imp 20215 89
spec 20012 17 3696
mp 20030 3696 3696
= 263 9766
imp 20219 89
all 20220
imp 20221 89
imp 20222 89
imp 9765 20223
imp 20224 89
= 127 9766
imp 20226 89
all 20227
imp 20228 89
imp 20229 89
imp 9765 20230
imp 20231 89
imp 20225 20232
imp 11351 20233
= 263 1345
imp 20235 89
all 20236
imp 20237 89
imp 20238 89
imp 1343 20239
imp 20240 89
imp 20115 20241
imp 835 20242
all 20243
spec 20244 5 3696
spec 20234 1 20245
mp 1798 20246 3696
* 256 831
s 20248
= 7 20249
imp 20250 89
all 20251
imp 20252 89
* 1 20249
+ 20254 5
= 289 20255
imp 20256 89
all 20257
imp 20258 89
imp 20259 89
imp 20253 20260
imp 20261 89
imp 20262 20225
imp 11351 20263
imp 9857 20115
imp 835 20265
all 20266
spec 20267 5 3696
spec 20264 1 20268
mp 1798 20269 3696
mp 1384 20270 3696
mp 20037 20247 20271
intro 20272
intro 20273
gen 20274
gen 20275
mp 20213 20218 20276
intro 20277
mp 20216 20217 20278
intro 20279
mp 20014 20209 20280
intro 20281
intro 20282
mp 20048 3696 3696
intro 20284
intro 20285
mp 20050 3696 20286
intro 20287
dne 20288
mp 20048 20283 20289
intro 20290
intro 20218
intro 20292
mp 20050 3696 20293
intro 20294
dne 20295
mp 20030 20291 20296
intro 20297
mp 20051 20298 3696
mp 20208 3696 20299
intro 20300
gen 20301
mp 20053 20183 20302
intro 20303
dne 20304
mp 20017 3696 20305
intro 20306
gen 20307
mp 19918 20004 20308
intro 20309
dne 20310
intro 20311
mp 19875 3696 3696
intro 20313
intro 20314
mp 19877 3696 20315
intro 20316
dne 20317
mp 19875 20312 20318
intro 20319
mp 19870 3696 3696
intro 20321
intro 20322
mp 19877 3696 20323
intro 20324
dne 20325
mp 19870 20320 20326
intro 20327
mp 19878 3696 3696
intro 20329
intro 20330
mp 19880 3696 20331
intro 20332
dne 20333
mp 19878 20328 20334
intro 20335
mp 926 3696 3696
intro 20337
intro 20338
mp 19880 3696 20339
intro 20340
dne 20341
mp 926 20336 20342
intro 20343
mp 19881 20344 3696
mp 19912 3696 20345
intro 20346
gen 20347
mp 19883 19899 20348
intro 20349
dne 20350
gen 20351
gen 20352
gen 20353
gen 20354
mp 1369 19867 20355
intro 20356
= 169 127
imp 20358 89
all 20359
imp 20360 89
imp 1352 20044
imp 20361 20362
all 20363
all 20364
imp 20365 89
all 20366
imp 20367 89
imp 961 20368
all 20369
spec 20369 5 3696
spec 92 5 3696
mp 12659 20371 20372
intro 20373
= 169 411
imp 20375 89
all 20376
imp 20377 89
imp 20378 20362
all 20379
all 20380
imp 20381 89
all 20382
imp 20383 89
imp 1098 20384
imp 20369 20385
all 20386
imp 903 1306
all 20388
all 20389
imp 20390 89
all 20391
imp 20392 89
imp 10467 20393
ind 20369
= 0 342
imp 20396 89
all 20397
imp 20398 89
imp 20399 89
imp 340 20400
imp 20401 89
imp 6537 20402
imp 903 20403
all 20404
all 20405
spec 20391 0 3696
mp 20406 20407 10489
intro 20408
intro 20409
mp 20394 20395 20410
mp 961 3696 3696
= 169 373
imp 20413 89
all 20414
imp 20415 89
imp 1384 1193
imp 20416 20417
all 20418
all 20419
imp 20420 89
all 20421
imp 20422 89
imp 9773 89
all 20424
imp 1352 89
all 20426
imp 20427 89
= 831 342
imp 20429 89
all 20430
imp 20431 89
imp 20432 89
imp 340 20433
imp 20434 89
imp 20435 89
all 20436
imp 20437 89
all 20438
spec 1016 263 3696
spec 20439 127 20440
spec 20428 5 20441
imp 9834 20122
imp 1428 20443
all 20444
all 20445
imp 20446 89
all 20447
imp 20448 89
= 5 7026
imp 20450 89
all 20451
imp 20452 89
imp 20453 89
imp 7024 20454
imp 20455 89
imp 20241 20122
imp 1337 20457
all 20458
all 20459
imp 20460 89
imp 20456 20461
imp 20462 89
imp 20463 89
all 20464
= 231 263
imp 20466 89
all 20467
imp 20468 89
= 59 273
imp 20470 89
all 20471
imp 20472 89
imp 11597 20473
imp 926 20474
all 20475
= 5 7120
imp 20477 89
all 20478
imp 20479 89
imp 20480 89
imp 7118 20481
imp 20482 89
= 273 1377
imp 20484 89
all 20485
imp 20486 89
imp 20487 89
imp 1375 20488
imp 20489 89
= 112 1377
imp 20491 89
all 20492
imp 20493 89
imp 20494 89
imp 1375 20495
imp 20496 89
imp 20490 20497
imp 1798 20498
all 20499
all 20500
imp 20501 89
imp 20483 20502
imp 20503 89
imp 20504 89
all 20505
imp 20506 89
imp 11597 20507
imp 20476 20508
imp 20469 20509
= 231 273
imp 20511 89
all 20512
imp 20513 89
= 59 478
imp 20515 89
all 20516
imp 20517 89
imp 961 20518
imp 926 20519
all 20520
= 5 6981
imp 20522 89
all 20523
imp 20524 89
imp 20525 89
imp 6979 20526
imp 20527 89
= 478 9827
imp 20529 89
all 20530
imp 20531 89
imp 20532 89
imp 9825 20533
imp 20534 89
= 112 9827
imp 20536 89
all 20537
imp 20538 89
imp 20539 89
imp 9825 20540
imp 20541 89
imp 20535 20542
imp 1171 20543
all 20544
all 20545
imp 20546 89
imp 20528 20547
imp 20548 89
imp 20549 89
all 20550
imp 20551 89
imp 20060 20552
imp 20521 20553
imp 20514 20554
all 20555
= 277 1179
imp 20557 89
all 20558
imp 20559 89
imp 20560 89
imp 1177 20561
imp 20562 89
imp 20563 1193
imp 1171 20564
all 20565
all 20566
imp 20567 89
imp 1167 20568
imp 20569 89
imp 20570 89
all 20571
imp 20572 89
imp 961 20573
imp 1160 20574
imp 1153 20575
all 20576
all 20577
spec 1209 5 3696
spec 20578 112 20579
spec 20556 17 20580
spec 20510 1 20581
mp 1039 20582 3696
= 8 478
imp 20584 89
all 20585
imp 20586 89
imp 20587 20473
imp 926 20588
spec 20589 1 3696
mp 926 20590 3696
imp 19922 108
imp 10745 20592
spec 125 1 3696
spec 124 112 20594
spec 20593 263 20595
mp 1043 20596 3696
mp 8272 20597 3696
mp 20060 20591 20598
intro 20599
intro 20600
gen 20601
mp 1050 20583 20602
= 2607 127
imp 20604 89
all 20605
imp 20606 89
imp 18510 108
imp 9959 20608
spec 124 273 20594
spec 20609 112 20610
imp 7267 7405
= 8 831
imp 20613 89
all 20614
imp 20615 89
imp 1384 20616
all 20617
= 8 289
imp 20619 89
all 20620
imp 20621 89
imp 19702 20622
all 20623
all 20624
spec 1214 273 3696
spec 20625 263 20626
spec 20618 17 20627
spec 20612 1 20628
mp 9773 20629 3696
mp 20587 20611 20630
mp 20607 20631 3696
mp 1043 20603 20632
imp 9857 20497
imp 9287 20634
all 20635
all 20636
imp 20637 89
all 20638
imp 20639 89
spec 20638 1 3696
= 5 263
imp 20642 89
= 449 478
imp 20644 89
all 20645
imp 20646 89
= 273 19803
imp 20648 89
all 20649
imp 20650 89
imp 20651 89
imp 19802 20652
imp 20653 89
= 127 19803
imp 20655 89
all 20656
imp 20657 89
imp 20658 89
imp 19802 20659
imp 20660 89
imp 20654 20661
imp 20647 20662
= 263 9827
imp 20664 89
all 20665
imp 20666 89
imp 20667 89
imp 9825 20668
imp 20669 89
imp 20535 20670
imp 445 20671
all 20672
spec 20673 5 3696
spec 20663 1 20674
mp 1337 20675 3696
* 256 289
s 20677
= 7 20678
imp 20679 89
all 20680
imp 20681 89
* 1 20678
+ 20683 5
= 282 20684
imp 20685 89
all 20686
imp 20687 89
imp 20688 89
imp 20682 20689
imp 20690 89
imp 20691 20654
imp 20647 20692
imp 8593 20535
imp 445 20694
all 20695
spec 20696 5 3696
spec 20693 1 20697
mp 1337 20698 3696
mp 9834 20699 3696
mp 20241 20676 20700
intro 20701
spec 9963 263 9964
spec 9970 263 9971
mp 1428 20704 3696
mp 8246 20703 20705
mp 20643 20706 3696
mp 1337 20702 20707
mp 20122 3696 20708
intro 20709
* 6 277
s 20711
= 169 20712
imp 20713 89
all 20714
imp 20715 89
* 1 20712
+ 20717 17
= 127 20718
imp 20719 89
all 20720
imp 20721 89
imp 20722 89
imp 20716 20723
imp 20724 89
subst 9998 5 263 3696 10000
* 450 831
s 20727
= 7 20728
imp 20729 89
all 20730
imp 20731 89
* 1 20728
+ 20733 5
= 289 20734
imp 20735 89
all 20736
imp 20737 89
imp 20738 89
imp 20732 20739
imp 20740 89
* 839 277
s 20742
= 7 20743
imp 20744 89
all 20745
imp 20746 89
* 1 20743
+ 20748 5
= 127 20749
imp 20750 89
all 20751
imp 20752 89
imp 20753 89
imp 20747 20754
imp 20755 89
= 412 20728
imp 20757 89
all 20758
imp 20759 89
+ 20733 127
= 289 20761
imp 20762 89
all 20763
imp 20764 89
imp 20765 89
imp 20760 20766
imp 20767 89
= 374 8161
imp 20769 89
all 20770
imp 20771 89
+ 8166 263
= 282 20773
imp 20774 89
all 20775
imp 20776 89
imp 20777 89
imp 20772 20778
imp 20779 89
imp 8174 13086
imp 20780 20781
= 169 2693
imp 20783 89
all 20784
imp 20785 89
+ 2698 17
= 291 20787
imp 20788 89
all 20789
imp 20790 89
imp 20791 89
imp 20786 20792
imp 20793 89
imp 2706 104
imp 20794 20795
all 20796
* 256 291
s 20798
= 169 20799
imp 20800 89
all 20801
imp 20802 89
* 1 20799
+ 20804 17
= 284 20805
imp 20806 89
all 20807
imp 20808 89
imp 20809 89
imp 20803 20810
imp 20811 89
= 7 20799
imp 20813 89
all 20814
imp 20815 89
+ 20804 5
= 284 20817
imp 20818 89
all 20819
imp 20820 89
imp 20821 89
imp 20816 20822
imp 20823 89
imp 20824 104
imp 20812 20825
all 20826
all 20827
= 312 265
imp 20829 89
all 20830
imp 20831 89
imp 20832 89
imp 262 20833
imp 20834 89
= 312 1272
imp 20836 89
all 20837
imp 20838 89
imp 20839 89
imp 1271 20840
imp 20841 89
imp 20842 104
imp 20835 20843
all 20844
all 20845
all 20846
spec 1285 831 3696
spec 20847 277 20848
spec 20828 263 20849
spec 20797 112 20850
spec 20782 1 20851
mp 20768 20852 3696
mp 20741 20853 3696
subst 20756 112 1 20854 3696
intro 20855
* 6 289
s 20857
= 169 20858
imp 20859 89
all 20860
imp 20861 89
* 1 20858
+ 20863 17
= 282 20864
imp 20865 89
all 20866
imp 20867 89
imp 20868 89
imp 20862 20869
imp 20870 89
subst 17826 263 5 20726 17887
subst 20871 5 263 20872 3696
mp 20741 20856 20873
subst 20725 263 5 20726 20874
mp 20122 3696 20875
intro 20876
mp 20643 20710 20877
intro 20878
dne 20879
intro 20880
intro 20881
gen 20882
gen 20883
mp 20446 20641 20884
intro 20885
intro 20886
mp 20460 3696 3696
intro 20888
intro 20889
mp 20462 3696 20890
intro 20891
dne 20892
mp 20460 20887 20893
intro 20894
mp 20456 3696 3696
intro 20896
intro 20897
mp 20462 3696 20898
intro 20899
dne 20900
mp 20456 20895 20901
intro 20902
mp 20463 20903 3696
mp 20640 3696 20904
intro 20905
gen 20906
mp 20465 20633 20907
intro 20908
dne 20909
mp 20449 3696 20910
intro 20911
gen 20912
mp 20425 20442 20913
intro 20914
dne 20915
mp 20423 3696 20916
intro 20917
gen 20918
mp 20367 20412 20919
intro 20920
dne 20921
intro 20922
= 25 168
imp 20924 89
all 20925
imp 20926 89
imp 186 108
imp 20927 20928
spec 124 193 20594
spec 20929 17 20930
spec 102 1 3696
mp 102 20931 20932
mp 1098 20933 3696
mp 961 20923 20934
intro 20935
intro 20936
gen 20937
mp 20387 20411 20938
mp 20370 20374 20939
intro 20940
intro 20941
intro 20942
gen 20943
gen 20944
gen 20945
gen 20946
mp 1319 20357 20947
intro 20948
+ 1130 5
= 20950 263
imp 20951 89
all 20952
imp 20953 89
imp 20954 89
imp 1271 20955
imp 20956 89
+ 1130 17
= 20958 263
imp 20959 89
all 20960
imp 20961 89
imp 20962 89
imp 262 20963
imp 20964 89
* 7020 1
+ 20966 112
= 20967 273
imp 20968 89
all 20969
imp 20970 89
imp 20971 89
imp 7211 20972
imp 20973 89
+ 20966 5
= 20975 273
imp 20976 89
all 20977
imp 20978 89
imp 20979 89
imp 7271 20980
imp 20981 89
imp 20982 9960
imp 20974 20983
* 7114 1
+ 20985 17
= 20986 478
imp 20987 89
all 20988
imp 20989 89
imp 20990 89
imp 7118 20991
imp 20992 89
= 7 7114
imp 20994 89
all 20995
imp 20996 89
+ 20985 5
= 20998 478
imp 20999 89
all 21000
imp 21001 89
imp 21002 89
imp 20997 21003
imp 21004 89
imp 21005 104
imp 20993 21006
all 21007
= 1242 277
imp 21009 89
all 21010
imp 21011 89
imp 21012 89
imp 1241 21013
imp 21014 89
= 985 277
imp 21016 89
all 21017
imp 21018 89
imp 21019 89
imp 983 21020
imp 21021 89
imp 21022 104
imp 21015 21023
all 21024
all 21025
spec 1261 127 3696
spec 21026 335 21027
spec 21008 5 21028
spec 20984 1 21029
imp 7279 20982
* 1173 1
+ 21032 5
= 21033 478
imp 21034 89
all 21035
imp 21036 89
imp 21037 89
imp 1177 21038
imp 21039 89
imp 1186 21040
all 21041
= 277 342
imp 21043 89
all 21044
imp 21045 89
imp 21046 89
imp 340 21047
imp 21048 89
= 999 277
imp 21050 89
all 21051
imp 21052 89
imp 21053 89
imp 340 21054
imp 21055 89
imp 21049 21056
all 21057
all 21058
spec 1266 127 3696
spec 21059 112 21060
spec 21042 17 21061
spec 21031 5 21062
mp 272 21063 3696
mp 20965 21030 21064
spec 21031 1 21062
mp 1279 21066 3696
mp 20957 21065 21067
intro 21068
intro 21069
gen 21070
gen 21071
gen 21072
gen 21073
gen 21074
mp 1286 20949 21075
intro 21076
mp 340 3696 3696
intro 21078
intro 21079
mp 348 3696 21080
intro 21081
dne 21082
mp 340 3696 21083
mp 346 3696 3696
intro 21085
intro 21086
mp 348 3696 21087
intro 21088
dne 21089
spec 20960 1 3696
* 258 5
+ 21092 17
= 21093 1
subst 17891 127 342 3696 18027
= 21093 42
= 1130 264
spec 66 336 3696
spec 21097 1 21098
refl 999
law 21100
subst 21096 998 341 21099 21101
subst 21094 342 127 21095 21102
mp 1000 21091 21103
intro 21104
mp 20962 3696 21105
intro 21106
gen 21107
mp 345 21090 21108
intro 21109
dne 21110
mp 1003 21084 21111
intro 21112
intro 21113
gen 21114
gen 21115
gen 21116
gen 21117
mp 1267 21077 21118
intro 21119
imp 1228 89
all 21121
+ 1223 17
= 1224 21123
= 18005 20175
imp 21125 12985
spec 18013 17 18014
spec 21126 1223 21127
+ 15221 127
= 21129 1
+ 14073 112
+ 15221 112
= 21131 21132
imp 961 9960
imp 121 21134
spec 214 5 3696
spec 21135 1 21136
= 449 373
imp 21138 89
all 21139
imp 21140 89
+ 1802 112
= 21142 273
+ 14073 127
= 21144 273
imp 21145 204
imp 21143 21146
imp 11116 21147
+ 451 127
= 21149 478
+ 15620 263
= 21151 478
imp 21152 204
imp 21150 21153
imp 11248 21154
all 21155
= 8263 803
imp 21157 89
all 21158
imp 21159 89
+ 840 263
= 21161 277
+ 15460 17
= 21163 277
imp 21164 204
imp 21162 21165
imp 21160 21166
all 21167
all 21168
+ 804 112
= 21170 831
* 803 1
+ 21172 17
= 21173 831
imp 21174 204
imp 21171 21175
imp 12111 21176
all 21177
all 21178
all 21179
= 1224 289
= 1227 289
imp 21182 204
imp 21181 21183
imp 1222 21184
all 21185
all 21186
all 21187
all 21188
spec 1236 263 3696
spec 21189 127 21190
spec 21180 17 21191
spec 21169 112 21192
spec 21156 1 21193
spec 21148 5 21194
mp 21141 21195 3696
mp 1228 21196 3696
mp 1225 21197 3696
mp 108 21137 21198
= 21129 273
= 21131 273
imp 21201 961
imp 21200 21202
imp 11754 21203
+ 451 263
= 21205 478
+ 15620 127
= 21207 478
imp 21208 204
imp 21206 21209
imp 11879 21210
all 21211
+ 840 273
= 21213 277
imp 21214 21165
imp 12008 21215
all 21216
all 21217
spec 21180 112 21191
spec 21218 17 21219
spec 21212 5 21220
spec 21204 1 21221
mp 1222 21222 3696
mp 1225 21223 3696
mp 1228 21224 3696
mp 204 21199 21225
subst 9998 5 1 21226 10000
subst 7456 1 5 21227 7458
refl 21123
law 21229
subst 21133 5 1 21228 21230
= 1 21142
refl 1227
law 21233
subst 21232 1227 263 3696 21234
subst 17875 1227 21123 21231 21235
subst 21130 263 21123 21236 3696
mp 21124 21128 21237
mp 11580 3696 21238
intro 21239
gen 21240
mp 21122 3696 21241
intro 21242
dne 21243
mp 37 3696 21244
intro 21245
gen 21246
mp 1245 3696 21247
intro 21248
dne 21249
intro 21250
mp 1253 3696 3696
intro 21252
intro 21253
mp 1255 3696 21254
intro 21255
dne 21256
mp 1253 21251 21257
intro 21258
mp 983 3696 3696
intro 21260
intro 21261
mp 1255 3696 21262
intro 21263
dne 21264
mp 983 21259 21265
intro 21266
mp 1256 21267 3696
intro 21268
mp 1246 3696 3696
intro 21270
intro 21271
mp 1248 3696 21272
intro 21273
dne 21274
mp 1246 21269 21275
intro 21276
mp 1241 3696 3696
intro 21278
intro 21279
mp 1248 3696 21280
intro 21281
dne 21282
mp 1241 21277 21283
intro 21284
mp 1249 21285 3696
intro 21286
intro 21287
gen 21288
gen 21289
gen 21290
gen 21291
mp 1262 21120 21292
intro 21293
s 21129
+ 21295 1
= 21296 21129
imp 21297 89
all 21298
imp 21299 89
spec 181 1224 3696
+ 21142 1
= 21302 21129
imp 21303 89
all 21304
imp 21305 89
= 21296 21142
imp 21307 89
all 21308
imp 21309 89
+ 15224 263
s 21311
+ 21312 1
+ 15220 127
= 21313 21314
imp 21315 89
all 21316
imp 21317 89
+ 21314 1
= 21319 5
imp 21320 89
all 21321
imp 21322 89
= 21313 5
imp 21324 89
all 21325
imp 21326 89
imp 21323 21327
imp 21318 21328
* 839 127
+ 21330 273
s 21331
+ 21332 1
= 21333 17
imp 21334 89
all 21335
imp 21336 89
= 21333 5
imp 21338 89
all 21339
imp 21340 89
imp 108 21341
imp 21337 21342
all 21343
s 1224
spec 125 21345 3696
spec 21344 1227 21346
spec 21329 1224 21347
+ 15221 373
+ 21349 1
= 21350 21142
imp 21351 89
all 21352
imp 21353 89
= 21296 21349
imp 21355 89
all 21356
imp 21357 89
+ 15224 450
= 21313 21359
imp 21360 89
all 21361
imp 21362 89
+ 21359 1
= 21364 5
imp 21365 89
all 21366
imp 21367 89
imp 21368 21327
imp 21363 21369
+ 1223 411
spec 21344 21371 21346
spec 21370 1227 21372
+ 15221 411
+ 21374 1
= 21375 21349
imp 21376 89
all 21377
imp 21378 89
= 21296 21374
imp 21380 89
all 21381
imp 21382 89
+ 15224 373
= 21313 21384
imp 21385 89
all 21386
imp 21387 89
+ 21384 1
= 21389 5
imp 21390 89
all 21391
imp 21392 89
imp 21393 21327
imp 21388 21394
+ 1223 256
spec 21344 21396 21346
spec 21395 21371 21397
= 21345 21396
= 21295 1
imp 21400 21327
spec 110 21345 3696
spec 21401 21396 21402
= 1 21374
addS 1223 112
law 21405
refl 21396
law 21407
subst 21404 21396 21345 21406 21408
mp 21399 21403 21409
mp 21383 21398 21410
+ 15221 1
= 21412 15221
imp 21413 89
all 21414
imp 21415 89
+ 15224 1
= 21417 15224
imp 21418 89
all 21419
imp 21420 89
+ 15224 5
= 21389 21422
imp 21423 89
all 21424
imp 21425 89
imp 11593 21426
imp 21421 21427
+ 21330 1
= 21429 21330
imp 21430 89
all 21431
imp 21432 89
+ 21330 17
+ 21434 1
+ 21330 5
= 21435 21436
imp 21437 89
all 21438
imp 21439 89
imp 108 21440
imp 21433 21441
all 21442
+ 10132 1
= 21444 112
imp 21445 89
all 21446
imp 21447 89
+ 10132 17
+ 21449 1
= 21450 135
imp 21451 89
all 21452
imp 21453 89
imp 108 21454
imp 21448 21455
all 21456
all 21457
spec 144 1223 3696
spec 21458 1223 21459
spec 21443 256 21460
spec 21428 411 21461
spec 92 1223 3696
mp 21416 21462 21463
mp 1222 21464 3696
mp 21379 21411 21465
mp 21358 21373 21466
+ 1802 1
= 21468 21142
imp 21469 89
all 21470
imp 21471 89
= 21350 1802
imp 21473 89
all 21474
imp 21475 89
= 21364 15220
imp 21477 89
all 21478
imp 21479 89
+ 15220 1
= 21481 5
imp 21482 89
all 21483
imp 21484 89
imp 21485 21368
imp 21480 21486
+ 21330 839
+ 21488 1
= 21489 17
imp 21490 89
all 21491
imp 21492 89
= 21489 5
imp 21494 89
all 21495
imp 21496 89
imp 108 21497
imp 21493 21498
all 21499
spec 125 21371 3696
spec 21500 1226 21501
spec 21487 1227 21502
* 373 168
+ 21504 1
= 21505 1802
imp 21506 89
all 21507
imp 21508 89
= 21350 21504
imp 21510 89
all 21511
imp 21512 89
* 450 256
= 21364 21514
imp 21515 89
all 21516
imp 21517 89
+ 21514 1
= 21519 5
imp 21520 89
all 21521
imp 21522 89
imp 21523 21368
imp 21518 21524
* 411 6
spec 21500 21526 21501
spec 21525 1226 21527
= 21371 21526
= 21349 1
imp 21530 21368
spec 110 21371 3696
spec 21531 21526 21532
= 1 21504
mulS 411 5
law 21535
refl 21526
law 21537
subst 21534 21526 21371 21536 21538
mp 21529 21533 21539
mp 21513 21528 21540
= 21519 451
imp 21542 89
all 21543
imp 21544 89
imp 9748 21545
imp 18657 21546
= 1533 839
imp 21548 89
all 21549
imp 21550 89
+ 14076 1
= 21552 840
imp 21553 89
all 21554
imp 21555 89
imp 108 21556
imp 21551 21557
all 21558
+ 7718 1
= 21560 148
imp 21561 89
all 21562
imp 21563 89
imp 108 21564
imp 11315 21565
all 21566
all 21567
spec 157 411 3696
spec 21568 411 21569
spec 21559 6 21570
spec 21547 1 21571
mp 18653 21572 18691
mp 186 21573 3696
mp 21509 21541 21574
mp 21476 21503 21575
= 1227 1227
spec 21470 17 3696
mp 21577 21578 21234
intro 21579
mp 21472 21576 21580
mp 21354 21467 21581
mp 21310 21348 21582
= 1227 1224
= 21142 1
imp 21585 21323
spec 110 1227 3696
spec 21586 1224 21587
= 1 21129
refl 1224
law 21590
subst 21589 1224 263 3696 21591
subst 21585 263 1224 21592 3696
mp 21584 21588 21593
mp 21306 21583 21594
mp 21300 21301 21595
intro 21596
mp 186 21597 18865
intro 21598
dne 21599
intro 21600
intro 21601
intro 21602
gen 21603
gen 21604
gen 21605
gen 21606
gen 21607
gen 21608
mp 1237 21294 21609
intro 21610
imp 7456 89
spec 209 5 7406
imp 969 961
spec 206 5 3696
spec 21614 1 21615
mp 200 21616 3696
mp 204 21613 21617
imp 9960 121
spec 110 5 3696
spec 21619 1 21620
subst 7456 1 5 3696 7458
mp 104 21621 21622
mp 108 3696 21623
intro 21624
mp 21612 21618 21625
intro 21626
gen 21627
gen 21628
mp 1218 21611 21629
intro 21630
+ 5 341
= 21632 127
spec 10743 341 3696
* 5 258
+ 17 21635
= 21636 1
= 25 42
spec 15 5 3696
spec 21638 341 21639
subst 21637 342 127 21095 21640
mp 21633 21634 21641
intro 21642
mp 10745 3696 21643
intro 21644
gen 21645
mp 345 21090 21646
intro 21647
dne 21648
intro 21649
gen 21650
gen 21651
gen 21652
gen 21653
mp 1215 21631 21654
intro 21655
* 6 263
s 21657
* 21658 1
* 7020 17
s 21660
= 21659 21661
imp 21662 89
all 21663
imp 21664 89
imp 12446 21665
all 21666
imp 21667 89
all 21668
imp 204 1047
imp 926 21670
all 21671
* 6 273
s 21673
* 21674 1
* 6930 17
s 21676
= 21675 21677
imp 21678 89
all 21679
imp 21680 89
imp 1098 21681
all 21682
imp 21683 89
all 21684
imp 21685 89
imp 21672 21686
imp 1039 21687
spec 1115 17 3696
spec 21688 5 21689
mp 1153 21690 3696
mp 1160 21691 3696
= 5 7212
imp 21693 89
all 21694
imp 21695 89
imp 21696 89
imp 7211 21697
imp 21698 89
imp 1352 20122
imp 1337 21700
all 21701
all 21702
imp 21703 89
imp 21699 21704
imp 21705 89
imp 21706 89
all 21707
imp 21708 89
s 21092
* 257 263
+ 21711 17
* 21710 21712
+ 263 21713
= 21714 265
imp 21715 89
all 21716
imp 21717 89
imp 21718 89
imp 262 21719
imp 21720 89
* 7114 112
s 21722
* 7113 478
+ 21724 127
* 21723 21725
+ 478 21726
= 21727 1179
imp 21728 89
all 21729
imp 21730 89
imp 21731 89
imp 1177 21732
imp 21733 89
imp 1186 21734
imp 1171 21735
all 21736
all 21737
imp 21738 89
imp 21721 21739
imp 21740 89
s 998
* 335 127
+ 21743 5
* 21742 21744
+ 127 21745
spec 21707 21746 3696
= 25 257
imp 21748 89
all 21749
imp 21750 89
imp 121 9969
spec 175 5 3696
spec 21752 335 21753
= 128 257
imp 21755 89
all 21756
imp 21757 89
imp 19922 121
imp 8229 21759
= 128 17
imp 21761 89
all 21762
imp 21763 89
imp 108 1290
imp 21764 21765
all 21766
spec 125 5 3696
spec 21767 112 21768
spec 21760 335 21769
mp 8395 21770 3696
+ 6888 1
= 21772 257
imp 21773 89
all 21774
imp 21775 89
= 128 6888
imp 21777 89
all 21778
imp 21779 89
* 51 263
= 8232 21781
imp 21782 89
all 21783
imp 21784 89
+ 21781 1
= 21786 5
imp 21787 89
all 21788
imp 21789 89
imp 21790 19922
imp 21785 21791
imp 108 19929
imp 8252 21793
all 21794
spec 125 112 3696
spec 21795 6865 21796
spec 21792 335 21797
= 112 6865
imp 13086 19922
spec 110 112 3696
spec 21800 6865 21801
= 1 6888
spec 56 112 3696
refl 6865
law 21805
subst 21803 6865 112 21804 21806
mp 21799 21802 21807
mp 21780 21798 21808
= 21786 1223
imp 21810 89
all 21811
imp 21812 89
imp 19922 21813
imp 13938 21814
= 231 373
imp 21816 89
all 21817
imp 21818 89
+ 6903 1
= 21820 1802
imp 21821 89
all 21822
imp 21823 89
imp 108 21824
imp 21819 21825
all 21826
= 21820 148
imp 21828 89
all 21829
imp 21830 89
imp 108 21831
imp 1153 21832
all 21833
all 21834
spec 157 51 3696
spec 21835 168 21836
spec 21827 112 21837
spec 21815 112 21838
mp 13934 21839 13947
spec 92 112 3696
mp 12279 21840 21841
mp 21776 21809 21842
mp 21758 21771 21843
mp 21751 21754 21844
mp 262 3696 21845
* 1 21744
+ 21847 127
* 21848 336
+ 21849 5
= 21746 21850
spec 21716 21848 3696
s 1130
* 21853 21712
+ 263 21854
* 1 21712
+ 21856 263
* 21857 258
+ 21858 17
= 21855 21859
s 20966
* 7019 273
+ 21862 5
* 21861 21863
+ 273 21864
* 1 21863
+ 21866 273
* 21867 7020
+ 21868 5
= 21865 21869
all 21870
s 20985
* 7113 17
+ 21873 5
* 21872 21874
+ 17 21875
* 1 21874
+ 21877 17
* 21878 7114
+ 21879 5
= 21876 21880
all 21881
all 21882
spec 1128 335 3696
spec 21883 127 21884
spec 21871 5 21885
spec 21860 1 21886
mp 21851 21852 21887
intro 21888
mp 21718 21846 21889
intro 21890
mp 21721 3696 21891
= 21032 21726
imp 21893 89
all 21894
imp 21895 89
* 6975 1
= 21897 5
imp 21898 89
all 21899
imp 21900 89
= 7563 6981
imp 21902 89
all 21903
imp 21904 89
imp 21905 89
imp 6979 21906
imp 21907 89
imp 21901 21908
imp 6988 21909
+ 21862 112
* 21661 21911
= 169 19711
imp 21913 89
all 21914
imp 21915 89
+ 19716 17
= 831 21917
imp 21918 89
all 21919
imp 21920 89
imp 21921 89
imp 21916 21922
imp 21923 89
* 19711 1
= 21925 5
imp 21926 89
all 21927
imp 21928 89
+ 831 5
= 21930 21917
imp 21931 89
all 21932
imp 21933 89
imp 21934 89
imp 21916 21935
imp 21936 89
imp 21929 21937
imp 21924 21938
all 21939
= 169 20249
imp 21941 89
all 21942
imp 21943 89
+ 20254 17
= 289 21945
imp 21946 89
all 21947
imp 21948 89
imp 21949 89
imp 21944 21950
imp 21951 89
* 20249 1
= 21953 5
imp 21954 89
all 21955
imp 21956 89
+ 289 5
= 21958 21945
imp 21959 89
all 21960
imp 21961 89
imp 21962 89
imp 21944 21963
imp 21964 89
imp 21957 21965
imp 21952 21966
all 21967
all 21968
= 282 265
imp 21970 89
all 21971
imp 21972 89
imp 21973 89
imp 262 21974
imp 21975 89
+ 282 5
= 21977 265
imp 21978 89
all 21979
imp 21980 89
imp 21981 89
imp 262 21982
imp 21983 89
imp 1134 21984
imp 21976 21985
all 21986
all 21987
all 21988
spec 1148 273 3696
spec 21989 263 21990
spec 21969 5 21991
spec 21940 1 21992
spec 21910 21912 21993
mp 1186 21994 3696
= 21032 21723
imp 21996 89
all 21997
imp 21998 89
* 450 478
s 22000
* 22001 127
s 22002
= 21897 22003
imp 22004 89
all 22005
imp 22006 89
* 22003 5
= 21897 22008
imp 22009 89
all 22010
imp 22011 89
imp 22007 22012
= 21925 17
imp 22014 89
all 22015
imp 22016 89
= 21925 69
imp 22018 89
all 22019
imp 22020 89
imp 22017 22021
all 22022
spec 946 21658 3696
spec 22023 21661 22024
spec 22013 21911 22025
* 6 478
s 22027
* 22028 1
= 22029 22003
imp 22030 89
all 22031
imp 22032 89
imp 2754 22033
spec 22034 5 3696
mp 1171 22035 3696
mp 21999 22026 22036
mp 21896 21995 22037
intro 22038
intro 22039
gen 22040
gen 22041
mp 21738 21892 22042
intro 22043
mp 21741 21747 22044
intro 22045
mp 21709 3696 22046
intro 22047
gen 22048
mp 21669 21692 22049
intro 22050
dne 22051
intro 22052
intro 22053
intro 22054
gen 22055
gen 22056
gen 22057
gen 22058
mp 1210 21656 22059
intro 22060
mp 262 3696 3696
intro 22062
intro 22063
mp 271 3696 22064
intro 22065
dne 22066
mp 262 3696 22067
mp 269 3696 3696
intro 22069
intro 22070
mp 271 3696 22071
intro 22072
dne 22073
+ 273 17
= 22075 7212
imp 22076 89
all 22077
imp 22078 89
= 20966 17
imp 22080 89
all 22081
+ 7119 127
= 1893 22083
imp 22084 89
all 22085
imp 22086 89
* 8 7020
+ 22088 112
= 22075 22089
spec 22085 8 3696
* 18 7114
+ 22092 127
= 20175 22093
* 5 7020
+ 22095 112
subst 6927 273 22096 3696 17822
* 17 7114
+ 22098 127
+ 22099 1
= 22100 22093
* 7114 5
= 1 22102
refl 20966
law 22104
subst 22103 20966 17 3696 22105
subst 11603 17 20966 22106 11605
+ 22099 22102
= 22108 1
* 1 15878
+ 2412 112
+ 15879 22111
+ 5 22112
+ 16403 22113
+ 22110 22114
+ 1 22115
= 1 22093
= 22093 1
+ 15879 2412
+ 5 22119
+ 16403 22120
+ 22110 22121
+ 1 22122
+ 22123 112
+ 15898 13113
+ 17 22125
+ 9245 22126
+ 17106 22127
+ 5 22128
+ 22129 127
= 22130 1
+ 22122 112
+ 1 22132
+ 22128 127
+ 5 22134
= 22135 8
= 22134 1
+ 22121 112
+ 22110 22138
+ 22127 127
+ 17106 22140
+ 17106 1
= 22141 22142
= 22140 1
+ 22120 112
+ 16403 22145
+ 22126 127
+ 9245 22147
+ 9245 1
= 22148 22149
= 22147 1
+ 22119 112
+ 5 22152
+ 22125 127
+ 17 22154
= 22155 25
+ 22125 1
+ 13113 1
+ 15898 22158
= 22157 22159
+ 16033 5
+ 22161 1
+ 16033 8
= 22162 22163
all 22164
spec 23 15879 3696
spec 22165 2412 22166
spec 22160 112 22167
refl 22153
law 22169
subst 22156 22152 22112 22168 22170
+ 22126 1
+ 17 22157
= 22172 22173
+ 112 8
= 159 22175
all 22176
spec 23 5 3696
spec 22177 22119 22178
spec 22174 112 22179
subst 22151 22153 22113 22171 22180
refl 22146
law 22182
subst 22150 22145 22113 22181 22183
+ 22127 1
+ 9245 22172
= 22185 22186
+ 13785 5
+ 22188 1
+ 13785 8
= 22189 22190
all 22191
spec 23 16403 3696
spec 22192 22120 22193
spec 22187 112 22194
subst 22144 22146 22114 22184 22195
refl 22139
law 22197
subst 22143 22138 22114 22196 22198
+ 22128 1
+ 17106 22185
= 22200 22201
+ 17113 5
+ 22203 1
+ 17113 8
= 22204 22205
all 22206
spec 23 22110 3696
spec 22207 22121 22208
spec 22202 112 22209
subst 22137 22139 22115 22199 22210
refl 22133
law 22212
subst 22136 22132 22115 22211 22213
+ 22129 1
+ 5 22200
= 22215 22216
spec 23 1 3696
spec 22 22122 22218
spec 22217 112 22219
subst 22131 22133 22116 22214 22220
= 22093 18005
= 22092 1
+ 15878 263
+ 51 22224
* 13 22225
+ 5 17
+ 15871 273
+ 51 22228
* 22227 22229
= 22230 1
+ 22110 16403
+ 1 22232
+ 22233 22120
+ 17106 9245
+ 5 22235
+ 22236 22126
= 22237 1
+ 22232 22120
+ 1 22239
+ 22235 22126
+ 5 22241
= 22242 8
+ 22235 1
+ 17106 22149
= 22244 22245
spec 22207 16403 22208
spec 22246 22120 22247
refl 22240
law 22249
subst 22243 22239 22122 22248 22250
+ 22236 1
+ 5 22244
= 22252 22253
spec 22 22232 22218
spec 22254 22120 22255
subst 22238 22240 22123 22251 22256
* 1 22225
* 5 22225
+ 22258 22259
* 5 22229
* 17 22229
+ 22261 22262
= 22263 1
+ 22233 22259
+ 22236 22262
= 22266 22252
= 22262 1
* 5 22224
+ 12939 22269
* 17 51
* 17 22228
+ 22271 22272
= 22273 1
+ 5 22269
+ 17 22272
= 22276 25
+ 15871 1
* 17 22278
+ 15898 70
= 22279 22280
spec 17054 15878 17055
spec 22281 263 22282
refl 22275
law 22284
subst 22277 22269 22119 22283 22285
+ 1 22272
= 22273 22287
spec 53 5 3696
refl 22270
law 22290
subst 22288 12939 5 22289 22291
subst 22274 22275 22120 22286 22292
* 17 231
+ 22271 70
= 22294 22295
spec 17054 51 17055
spec 22296 22224 22297
subst 22268 22270 22120 22293 22298
refl 22265
law 22300
subst 22267 22259 22120 22299 22301
+ 1 22262
= 22263 22303
= 22261 1
* 1 22224
+ 52 22306
* 5 22228
+ 12939 22308
= 22309 1
+ 1 22306
+ 5 22308
= 22312 8
* 5 22278
+ 17106 59
= 22314 22315
spec 74 1 3696
spec 73 15878 22317
spec 22316 263 22318
refl 22311
law 22320
subst 22313 22306 22232 22319 22321
+ 1 22308
= 22309 22323
refl 22307
law 22325
subst 22324 52 1 12942 22326
subst 22310 22311 22233 22322 22327
* 5 231
+ 12939 59
= 22329 22330
spec 73 51 22317
spec 22331 22224 22332
subst 22305 22307 22233 22328 22333
refl 22260
law 22335
subst 22304 22258 22233 22334 22336
subst 22264 22265 22234 22302 22337
* 22227 1
+ 59 70
= 22339 22340
spec 80 1 3696
spec 79 5 22342
spec 22341 22225 22343
subst 22231 22260 22234 22338 22344
subst 22231 22234 22123 22257 22345
* 13 7020
* 22227 7114
= 22348 22339
= 7114 1
+ 22224 51
+ 22228 51
= 22352 1
+ 15878 15021
+ 15871 231
+ 51 22278
= 22355 22356
+ 15900 8
+ 15900 1
+ 5 22359
= 22358 22360
all 22361
spec 34 15878 3696
spec 22362 51 22363
spec 22357 263 22364
+ 15878 15050
+ 15871 14916
= 22367 22278
refl 22366
law 22369
subst 22368 15050 15021 15053 22370
+ 22228 1
+ 15871 1539
= 22372 22373
+ 15900 5
+ 22375 1
= 22376 22358
all 22377
spec 23 15878 3696
spec 22378 263 22379
spec 22374 51 22380
subst 22353 22366 22354 22371 22381
subst 22353 22354 22225 22365 22382
s 22224
= 1 22352
+ 22224 0
s 22386
+ 22228 0
s 22388
= 22389 193
add0 22224
law 22391
refl 22387
law 22393
subst 22390 22386 22224 22392 22394
addS 22224 0
law 22396
subst 22353 22387 22384 22395 22397
refl 22351
law 22399
subst 22385 22351 22384 22398 22400
= 7114 193
= 7113 1
+ 51 127
* 22404 263
* 15021 273
= 22406 1
+ 263 15878
spec 15051 15878 15052
+ 21781 15878
* 51 273
+ 22411 15871
+ 1 15871
= 22412 22413
spec 56 263 3696
refl 22410
law 22416
subst 22414 21781 263 22415 22417
= 17061 17063
spec 15307 127 15308
spec 22419 263 22420
subst 22407 22410 22408 22418 22421
subst 22407 22408 22224 22409 22422
= 7113 13105
= 373 1
+ 127 51
spec 17515 51 17516
= 1 15050
= 15050 1
s 12766
= 15057 193
add0 127
law 22432
refl 22430
law 22434
subst 22431 12766 127 22433 22435
addS 127 0
law 22437
subst 22429 22430 411 22436 22438
refl 22426
law 22440
subst 22428 22426 411 22439 22441
subst 22425 22426 22404 22427 22442
refl 7019
law 22444
subst 22424 411 22404 22443 22445
subst 22403 22405 22224 22423 22446
refl 7020
law 22448
subst 22402 7019 22224 22447 22449
subst 22350 22384 22351 22401 22450
subst 22350 22351 22225 22383 22451
refl 22347
law 22453
subst 22349 7020 22225 22452 22454
= 22092 7119
spec 21638 1 21639
refl 22088
law 22458
subst 22456 8 13 22457 22459
subst 22223 22347 22226 22455 22460
subst 22223 22226 22123 22346 22461
refl 22089
law 22463
subst 22222 22088 22123 22462 22464
subst 22118 22124 22116 22221 22465
subst 22117 22089 22116 22466 22464
+ 22113 22233
+ 13113 127
+ 15898 22469
+ 17 22470
+ 22471 22236
= 22472 1
+ 16403 22112
+ 22110 22474
+ 1 22475
+ 5 22476
+ 9245 22470
+ 17106 22478
+ 5 22479
+ 17 22480
= 22481 1
+ 5 22475
+ 1 22483
+ 17 22479
+ 5 22485
= 22486 8
= 22485 1
+ 5 22474
+ 22110 22489
+ 17 22478
+ 17106 22491
= 22492 22142
+ 17 22149
+ 9245 25
= 22494 22495
+ 5 113
= 22175 22497
all 22498
spec 34 5 3696
spec 22499 16403 22500
spec 22496 22112 22501
refl 22490
law 22503
subst 22493 22489 22114 22502 22504
+ 17 22142
+ 17106 25
= 22506 22507
spec 22499 22110 22500
spec 22508 22474 22509
subst 22488 22490 22115 22505 22510
refl 22484
law 22512
subst 22487 22483 22115 22511 22513
spec 22499 1 22500
spec 32 22475 22515
subst 22482 22484 22116 22514 22516
+ 22112 22233
+ 5 22518
+ 22470 22236
+ 17 22520
= 22521 25
= 22520 1
+ 16403 22111
+ 22110 22524
+ 1 22525
+ 15879 22526
+ 9245 22469
+ 17106 22528
+ 5 22529
+ 15898 22530
= 22531 1
+ 15879 22525
+ 1 22533
+ 15898 22529
+ 5 22535
= 22536 8
= 22535 1
+ 15879 22524
+ 22110 22539
+ 15898 22528
+ 17106 22541
= 22542 22142
+ 15898 22149
+ 15898 1
+ 9245 22545
= 22544 22546
+ 16033 1
+ 5 22548
= 22163 22549
all 22550
spec 34 15879 3696
spec 22551 16403 22552
spec 22547 22111 22553
refl 22540
law 22555
subst 22543 22539 22474 22554 22556
+ 15898 22142
+ 17106 22545
= 22558 22559
spec 22551 22110 22552
spec 22560 22524 22561
subst 22538 22540 22475 22557 22562
refl 22534
law 22564
subst 22537 22533 22475 22563 22565
+ 15898 8
+ 5 22545
= 22567 22568
spec 22551 1 22552
spec 22569 22525 22570
subst 22532 22534 22476 22566 22571
+ 22111 22233
+ 15879 22573
+ 22469 22236
+ 15898 22575
= 22576 22545
= 22575 1
+ 16403 112
+ 22110 22579
+ 1 22580
+ 2412 22581
+ 9245 127
+ 17106 22583
+ 5 22584
+ 13113 22585
= 22586 1
+ 2412 22580
+ 1 22588
+ 13113 22584
+ 5 22590
= 22591 8
= 22590 1
+ 2412 22579
+ 22110 22594
+ 13113 22583
+ 17106 22596
= 22597 22142
+ 13113 22149
+ 9245 22158
= 22599 22600
+ 9399 8
+ 5 15351
= 22602 22603
all 22604
spec 34 2412 3696
spec 22605 16403 22606
spec 22601 112 22607
refl 22595
law 22609
subst 22598 22594 22524 22608 22610
+ 13113 22142
+ 17106 22158
= 22612 22613
spec 22605 22110 22606
spec 22614 22579 22615
subst 22593 22595 22525 22611 22616
refl 22589
law 22618
subst 22592 22588 22525 22617 22619
+ 13113 8
+ 5 22158
= 22621 22622
spec 22605 1 22606
spec 22623 22580 22624
subst 22587 22589 22526 22620 22625
+ 112 22233
+ 2412 22627
+ 127 22236
+ 13113 22629
= 22630 22158
= 22629 1
+ 112 22232
+ 1 22633
+ 127 22235
+ 5 22635
= 22636 8
= 22635 1
+ 112 16403
+ 22110 22639
+ 127 9245
+ 17106 22641
= 22642 22142
= 128 18005
spec 15 112 3696
spec 22644 16403 22645
refl 22640
law 22647
subst 22643 22639 22579 22646 22648
+ 127 22142
+ 17106 128
= 22650 22651
+ 263 8
+ 5 8232
= 22653 22654
all 22655
spec 34 112 3696
spec 22656 22110 22657
spec 22652 16403 22658
subst 22638 22640 22580 22649 22659
refl 22634
law 22661
subst 22637 22633 22580 22660 22662
+ 5 128
= 15379 22664
spec 22656 1 22657
spec 22665 22232 22666
subst 22632 22634 22581 22663 22667
refl 22628
law 22669
subst 22631 22627 22581 22668 22670
+ 22469 1
+ 13113 128
= 22672 22673
+ 9399 5
+ 22675 1
= 22676 22602
all 22677
spec 23 2412 3696
spec 22678 112 22679
spec 22674 22233 22680
subst 22578 22628 22582 22671 22681
subst 22578 22582 22526 22626 22682
refl 22574
law 22684
subst 22577 22573 22526 22683 22685
+ 22470 1
+ 15898 22672
= 22687 22688
spec 22165 22111 22166
spec 22689 22233 22690
subst 22523 22574 22527 22686 22691
subst 22523 22527 22476 22572 22692
refl 22519
law 22694
subst 22522 22518 22476 22693 22695
+ 22471 1
+ 17 22687
= 22697 22698
spec 22177 22112 22178
spec 22699 22233 22700
subst 22473 22519 22477 22696 22701
subst 22473 22477 22116 22517 22702
+ 22113 20966
+ 22471 22102
= 22705 22697
= 22102 1
* 22225 1
* 22229 5
= 22709 1
* 22224 1
+ 55 22711
* 22228 5
+ 237 22713
= 22714 1
+ 1 22711
+ 5 22713
= 22717 8
= 22713 1
* 15878 1
+ 22720 16411
* 15871 5
+ 22722 13791
= 22723 1
+ 22110 16411
+ 17106 13791
= 22726 22142
refl 22725
law 22728
subst 22727 16411 16403 16416 22729
= 22723 17070
= 22722 1
* 127 16403
* 263 9245
= 22734 1
* 16452 263
* 2412 1
* 5 16411
= 22737 22738
spec 85 127 16408
spec 22739 263 22740
* 16374 263
* 13124 273
= 22743 13105
= 16411 16403
spec 66 127 3696
spec 22745 1 22746
refl 22742
law 22748
subst 22744 16374 16452 22747 22749
= 1 22743
spec 16786 1 16787
spec 16358 263 22752
subst 22751 22742 22733 22753 22749
subst 22735 22742 22736 22750 22754
subst 22735 22736 22110 22741 22755
* 127 16411
* 263 13791
= 22758 16411
refl 22757
law 22760
subst 22759 16411 16403 16416 22761
spec 17280 1 17281
subst 22732 22757 22733 22762 22763
subst 22732 22733 22110 22756 22764
refl 22721
law 22766
subst 22731 22720 22110 22765 22767
subst 22724 22725 22232 22730 22768
* 22228 1
+ 17278 13078
= 22770 22771
* 22375 1
+ 17304 59
= 22773 22774
all 22775
spec 80 15878 3696
spec 22776 263 22777
spec 22772 1 22778
subst 22719 22721 22232 22769 22779
refl 22716
law 22781
subst 22718 22711 22232 22780 22782
+ 1 22713
= 22714 22784
refl 22712
law 22786
subst 22785 55 1 17072 22787
subst 22715 22716 22233 22783 22788
* 22229 1
+ 55 22770
= 22790 22791
spec 15307 22224 15308
spec 22792 1 22793
subst 22710 22712 22233 22789 22794
= 22102 64
subst 22796 7020 22225 22452 22105
subst 22707 22708 22233 22795 22797
refl 22704
law 22799
subst 22706 20966 22233 22798 22800
+ 1 22102
= 22108 22802
= 22099 1
= 22099 18005
= 22098 1
= 22098 70
refl 22095
law 22808
subst 22807 7020 22225 22452 22809
subst 22806 22259 22120 22299 22810
refl 22096
law 22812
subst 22805 22095 22120 22811 22813
subst 22804 22145 22113 22181 22814
+ 22096 20966
refl 22816
law 22817
subst 22803 22096 22113 22815 22818
subst 22109 22704 22468 22801 22819
subst 22109 22468 22116 22703 22820
subst 22109 22116 22089 22467 22821
subst 22101 20966 17 22107 22822
subst 22094 22096 273 22097 22823
mp 22090 22091 22824
intro 22825
mp 22087 3696 22826
intro 22827
gen 22828
mp 22082 3696 22829
intro 22830
dne 22831
mp 22079 3696 22832
intro 22833
gen 22834
mp 268 22074 22835
intro 22836
dne 22837
mp 1139 22068 22838
intro 22839
intro 22840
intro 22841
gen 22842
gen 22843
gen 22844
gen 22845
gen 22846
mp 1149 22061 22847
intro 22848
+ 9108 17
* 1320 22850
+ 112 22851
= 22852 1
* 1 13097
* 112 112
* 17 22855
* 1 22856
+ 17 13097
+ 5 22858
+ 22857 22859
+ 22854 22860
+ 15868 22861
+ 64 22862
* 5 22850
+ 22864 112
* 22865 411
+ 22866 17
= 1 22867
= 22867 1
+ 22857 22858
+ 22854 22870
+ 15868 22871
+ 64 22872
+ 22873 5
* 112 127
* 5 22875
* 127 127
* 112 22877
* 5 22878
+ 112 22875
+ 22879 22880
+ 22876 22881
+ 15909 22882
+ 13095 22883
+ 22884 17
= 22885 1
+ 22872 5
+ 64 22887
+ 22883 17
+ 13095 22889
= 22890 16627
= 22889 1
+ 22871 5
+ 15868 22893
+ 22882 17
+ 15909 22895
= 22896 15938
= 22895 1
+ 22870 5
+ 22854 22899
+ 22881 17
+ 22876 22901
+ 22876 1
= 22902 22903
= 22901 1
+ 22858 5
+ 22857 22906
+ 22880 17
+ 22879 22908
+ 22879 1
= 22909 22910
= 22908 1
+ 5 13097
+ 17 22913
+ 112 25
+ 17 113
= 22915 22916
all 22665
spec 34 17 3696
spec 22918 5 22919
spec 22917 13097 22920
+ 17 16605
+ 22875 17
+ 112 22923
= 22924 113
+ 22875 1
+ 1 22875
= 22926 22927
spec 15 13097 3696
spec 22928 5 22929
refl 22922
law 22931
subst 22925 16605 22913 22930 22932
+ 22880 1
+ 112 22926
= 22934 22935
spec 15381 13097 15382
spec 22936 5 22937
subst 22912 22922 22914 22933 22938
subst 22912 22914 22859 22921 22939
refl 22907
law 22941
subst 22911 22906 22859 22940 22942
+ 22881 1
+ 22879 22934
= 22944 22945
* 263 263
* 127 22947
* 17 22948
+ 22949 5
+ 22950 1
+ 22949 8
= 22951 22952
all 22953
spec 23 22857 3696
spec 22954 22858 22955
spec 22946 5 22956
subst 22905 22907 22860 22943 22957
refl 22900
law 22959
subst 22904 22899 22860 22958 22960
+ 22882 1
+ 22876 22944
= 22962 22963
* 17 15878
+ 22965 5
+ 22966 1
+ 22965 8
= 22967 22968
all 22969
spec 23 22854 3696
spec 22970 22870 22971
spec 22964 5 22972
subst 22898 22900 22861 22961 22973
refl 22894
law 22975
subst 22897 22893 22861 22974 22976
+ 22883 1
+ 15909 22962
= 22978 22979
spec 16313 22871 16314
spec 22980 5 22981
subst 22892 22894 22862 22977 22982
refl 22888
law 22984
subst 22891 22887 22862 22983 22985
+ 22884 1
+ 13095 22978
= 22987 22988
spec 17535 22872 17536
spec 22989 5 22990
subst 22886 22888 22863 22986 22991
= 22867 42
= 22866 1
+ 22854 17
+ 64 22995
+ 51 112
* 22996 22997
+ 22876 112
+ 13095 22999
* 23000 22404
= 23001 1
+ 64 15868
+ 23003 22871
+ 13095 15909
+ 23005 1
+ 13095 15938
= 23006 23007
spec 17535 15868 17536
spec 23008 22871 23009
* 64 22997
* 22995 22997
+ 23011 23012
* 13095 22404
* 22999 22404
+ 23014 23015
= 23016 1
+ 23003 23012
+ 23005 23015
= 23019 23006
= 23015 1
+ 22854 22857
+ 23022 22858
+ 22876 22879
+ 23024 1
+ 22876 22910
= 23025 23026
spec 22970 22857 22971
spec 23027 22858 23028
* 22854 22997
* 17 22997
+ 23030 23031
* 22876 22404
* 112 22404
+ 23033 23034
= 23035 1
+ 23022 23031
+ 23024 23034
= 23038 23025
= 23034 1
+ 22271 13097
* 112 51
+ 23042 22875
= 23043 22927
spec 53 17 3696
refl 23041
law 23046
subst 23044 22271 17 23045 23047
* 112 231
+ 23042 935
= 23049 23050
* 127 8
* 127 5
+ 23053 16374
= 23052 23054
all 23055
spec 74 17 3696
spec 23056 51 23057
spec 23051 112 23058
subst 23040 23041 22858 23048 23059
refl 23037
law 23061
subst 23039 23031 22858 23060 23062
+ 1 23034
= 23035 23064
= 23033 1
* 22854 51
* 22854 112
+ 23067 23068
* 22876 51
* 22876 127
+ 23070 23071
= 23072 1
+ 22854 23068
+ 22876 23071
= 23075 22903
= 23071 1
* 13097 112
* 1 23078
* 22875 127
* 5 23080
= 23081 59
* 22875 1
* 112 16374
= 23083 23084
* 23053 1
* 127 59
= 23086 23087
all 23088
spec 86 17 3696
spec 23089 112 23090
spec 23085 112 23091
refl 23079
law 23093
subst 23082 23078 22856 23092 23094
* 22876 1
* 5 23083
= 23096 23097
spec 85 13097 16408
spec 23098 112 23099
subst 23077 23079 22857 23095 23100
refl 23074
law 23102
subst 23076 23068 22857 23101 23103
+ 1 23071
= 23072 23105
spec 53 22854 3696
refl 23069
law 23108
subst 23106 23067 22854 23107 23109
subst 23073 23074 23022 23104 23110
* 22876 231
+ 23070 23096
= 23112 23113
* 22965 8
* 22965 5
* 22965 1
+ 23116 23117
= 23115 23118
all 23119
spec 74 22854 3696
spec 23120 51 23121
spec 23114 112 23122
subst 23066 23069 23022 23111 23123
refl 23032
law 23125
subst 23065 23030 23022 23124 23126
subst 23036 23037 23023 23063 23127
* 22999 1
+ 23096 935
= 23129 23130
* 22966 1
+ 23117 59
= 23132 23133
all 23134
spec 80 22854 3696
spec 23135 17 23136
spec 23131 22997 23137
subst 23021 23032 23023 23128 23138
subst 23021 23023 22871 23029 23139
refl 23018
law 23141
subst 23020 23012 22871 23140 23142
+ 1 23015
= 23016 23144
= 23014 1
* 64 51
+ 23147 16552
* 13095 51
+ 23149 16555
= 23150 1
+ 64 16552
+ 13095 16555
= 23153 16627
refl 23152
law 23155
subst 23154 16552 15868 16597 23156
+ 1 16555
= 23150 23158
spec 53 64 3696
refl 23148
law 23161
subst 23159 23147 64 23160 23162
subst 23151 23152 23003 23157 23163
* 13095 231
+ 23149 16593
= 23165 23166
spec 17495 51 17496
spec 23167 112 23168
subst 23146 23148 23003 23164 23169
refl 23013
law 23171
subst 23145 23011 23003 23170 23172
subst 23017 23018 23004 23143 23173
* 23000 1
+ 16593 23129
= 23175 23176
spec 16609 22995 16610
spec 23177 22997 23178
subst 23002 23013 23004 23174 23179
subst 23002 23004 22873 23010 23180
* 22996 256
* 23000 411
= 23183 23175
= 411 1
+ 112 51
spec 22644 51 22645
= 1 22426
= 22426 1
s 12697
= 22430 193
add0 112
law 23192
refl 23190
law 23194
subst 23191 12697 112 23193 23195
addS 112 0
law 23197
subst 23189 23190 256 23196 23198
refl 23186
law 23200
subst 23188 23186 256 23199 23201
subst 23185 23186 22997 23187 23202
refl 23182
law 23204
subst 23184 256 22997 23203 23205
* 1 411
= 22866 23207
= 22865 1
+ 64 22854
+ 23210 17
+ 13095 22876
+ 23212 1
+ 13095 22903
= 23213 23214
spec 17535 22854 17536
spec 23215 17 23216
= 22865 20175
= 22864 1
* 1 22913
* 5 25
+ 13095 59
= 23221 23222
spec 73 5 22317
spec 23223 13097 23224
= 22864 59
= 22850 1
= 22850 42
= 16374 16452
spec 66 112 3696
spec 23229 17 23230
refl 1118
law 23232
subst 23228 689 13097 23231 23233
subst 23227 16605 22913 22930 23234
refl 1121
law 23236
subst 23226 1118 22913 23235 23237
subst 23219 23220 23210 23225 23238
refl 1122
law 23240
subst 23218 1121 23210 23239 23241
subst 23209 23211 22996 23217 23242
refl 1123
law 23244
subst 23208 1122 22996 23243 23245
subst 22994 23182 22998 23206 23246
subst 22994 22998 22873 23181 23247
refl 1124
law 23249
subst 22993 1123 22873 23248 23250
subst 22869 22874 22863 22992 23251
subst 22868 1124 22863 23252 23250
+ 22857 22913
+ 22854 23254
+ 15868 23255
+ 64 23256
+ 17 23257
+ 17 22875
+ 22879 23259
+ 22876 23260
+ 15909 23261
+ 13095 23262
+ 112 23263
= 23264 1
+ 17 23256
+ 64 23266
+ 112 23262
+ 13095 23268
= 23269 16627
= 23268 1
+ 17 23255
+ 15868 23272
+ 112 23261
+ 15909 23274
= 23275 15938
= 23274 1
+ 17 23254
+ 22854 23278
+ 112 23260
+ 22876 23280
= 23281 22903
= 23280 1
+ 22857 22914
+ 112 23259
+ 22879 23285
= 23286 22910
refl 23284
law 23288
subst 23287 22914 22859 22921 23289
+ 112 22910
+ 22879 113
= 23291 23292
spec 22918 22857 22919
spec 23293 22913 23294
subst 23283 23284 22860 23290 23295
refl 23279
law 23297
subst 23282 23278 22860 23296 23298
+ 112 22903
+ 22876 113
= 23300 23301
spec 22918 22854 22919
spec 23302 23254 23303
subst 23277 23279 22861 23299 23304
refl 23273
law 23306
subst 23276 23272 22861 23305 23307
+ 112 15938
+ 15909 113
= 23309 23310
spec 22918 15868 22919
spec 23311 23255 23312
subst 23271 23273 22862 23308 23313
refl 23267
law 23315
subst 23270 23266 22862 23314 23316
+ 112 16627
+ 13095 113
= 23318 23319
spec 22918 64 22919
spec 23320 23256 23321
subst 23265 23267 22863 23317 23322
= 22852 113
= 22851 1
+ 1 13127
+ 51 23326
* 23327 22913
+ 5 10300
+ 51 23329
* 23330 23259
= 23331 1
+ 15868 23022
+ 64 23333
+ 22913 23334
+ 15909 23024
+ 13095 23336
+ 23259 23337
= 23338 1
+ 22857 13097
+ 22854 23340
+ 15868 23341
+ 64 23342
+ 5 23343
+ 22879 22875
+ 22876 23345
+ 15909 23346
+ 13095 23347
+ 17 23348
= 23349 1
+ 5 23342
+ 64 23351
+ 17 23347
+ 13095 23353
= 23354 16627
= 23353 1
+ 5 23341
+ 15868 23357
+ 17 23346
+ 15909 23359
= 23360 15938
= 23359 1
+ 5 23340
+ 22854 23363
+ 17 23345
+ 22876 23365
= 23366 22903
+ 17 22910
+ 22879 25
= 23368 23369
spec 22499 22857 22500
spec 23370 13097 23371
refl 23364
law 23373
subst 23367 23363 23254 23372 23374
+ 17 22903
+ 22876 25
= 23376 23377
spec 22499 22854 22500
spec 23378 23340 23379
subst 23362 23364 23255 23375 23380
refl 23358
law 23382
subst 23361 23357 23255 23381 23383
+ 17 15938
+ 15909 25
= 23385 23386
spec 22499 15868 22500
spec 23387 23341 23388
subst 23356 23358 23256 23384 23389
refl 23352
law 23391
subst 23355 23351 23256 23390 23392
+ 17 16627
+ 13095 25
= 23394 23395
spec 22499 64 22500
spec 23396 23342 23397
subst 23350 23352 23257 23393 23398
+ 13097 23334
+ 5 23400
+ 22875 23337
+ 17 23402
= 23403 25
= 23402 1
+ 13097 23333
+ 64 23406
+ 22875 23336
+ 13095 23408
= 23409 16627
= 23408 1
+ 13097 23022
+ 15868 23412
+ 22875 23024
+ 15909 23414
= 23415 15938
= 23414 1
+ 13097 22857
+ 22854 23418
+ 22875 22879
+ 22876 23420
= 23421 22903
spec 22928 22857 22929
refl 23419
law 23424
subst 23422 23418 23340 23423 23425
+ 22875 22903
+ 22876 22926
= 23427 23428
+ 15878 8
+ 15878 1
+ 5 23431
= 23430 23432
all 23433
spec 34 13097 3696
spec 23434 22854 23435
spec 23429 22857 23436
subst 23417 23419 23341 23426 23437
refl 23413
law 23439
subst 23416 23412 23341 23438 23440
+ 22875 15938
+ 15909 22926
= 23442 23443
spec 23434 15868 23435
spec 23444 23022 23445
subst 23411 23413 23342 23441 23446
refl 23407
law 23448
subst 23410 23406 23342 23447 23449
+ 22875 16627
+ 13095 22926
= 23451 23452
spec 23434 64 23435
spec 23453 23333 23454
subst 23405 23407 23343 23450 23455
refl 23401
law 23457
subst 23404 23400 23343 23456 23458
+ 23259 1
+ 17 22926
= 23460 23461
spec 22177 13097 22178
spec 23462 23334 23463
subst 23339 23401 23344 23459 23464
subst 23339 23344 23257 23399 23465
* 51 22913
* 23326 22913
+ 23467 23468
* 51 23259
* 23329 23259
+ 23470 23471
= 23472 1
+ 22913 23468
+ 23259 23471
= 23475 23460
= 23471 1
+ 15868 22857
+ 23210 23478
+ 15909 22879
+ 23212 23480
= 23481 1
+ 22854 23478
+ 64 23483
+ 22876 23480
+ 13095 23485
= 23486 16627
+ 22876 15938
+ 15909 22903
= 23488 23489
+ 22965 1
+ 5 23491
= 22968 23492
all 23493
spec 34 22854 3696
spec 23494 15868 23495
spec 23490 22857 23496
refl 23484
law 23498
subst 23487 23483 23333 23497 23499
spec 23215 23478 23216
subst 23482 23484 23334 23500 23501
* 13127 22913
+ 23220 23503
* 5 23259
* 10300 23259
+ 23505 23506
= 23507 1
+ 23210 23503
+ 23212 23506
= 23510 23213
= 23506 1
* 13127 5
* 13127 13097
+ 23513 23514
* 10300 17
* 10300 22875
+ 23516 23517
= 23518 1
+ 15868 23514
+ 15909 23517
= 23521 15938
= 23517 1
* 112 13097
* 1 23524
* 127 22875
* 5 23526
= 23527 59
= 23526 1
* 689 112
* 9108 127
= 23531 16452
refl 23530
law 23533
subst 23532 689 13097 23231 23534
= 1 23531
* 9108 1
* 127 935
= 23537 23538
spec 16359 17 16360
spec 23539 112 23540
subst 23536 23530 23524 23541 23534
subst 23529 23530 23078 23535 23542
subst 23529 23078 22856 23092 23543
refl 23525
law 23545
subst 23528 23524 22856 23544 23546
* 10300 1
* 5 16374
= 23548 23549
spec 85 112 16408
spec 23550 13097 23551
subst 23523 23525 22857 23547 23552
refl 23520
law 23554
subst 23522 23514 22857 23553 23555
+ 1 23517
= 23518 23557
= 23516 1
* 1 148
* 5 146
= 23561 59
spec 23229 5 23230
refl 23560
law 23564
subst 23562 148 10359 23563 23565
spec 23550 5 23551
subst 23559 23560 15868 23566 23567
refl 23515
law 23569
subst 23558 23513 15868 23568 23570
subst 23519 23520 23478 23556 23571
* 10300 25
+ 23516 23548
= 23573 23574
* 13090 8
* 13090 5
* 13090 1
+ 23577 23578
= 23576 23579
all 23580
spec 74 13127 3696
spec 23581 5 23582
spec 23575 13097 23583
subst 23512 23515 23478 23572 23584
refl 23509
law 23586
subst 23511 23503 23478 23585 23587
+ 1 23506
= 23507 23589
refl 23504
law 23591
subst 23590 23220 23210 23225 23592
subst 23508 23509 23479 23588 23593
* 23329 1
+ 59 23548
= 23595 23596
spec 79 13127 22342
spec 23597 22913 23598
subst 23477 23504 23479 23594 23599
subst 23477 23479 23334 23502 23600
refl 23474
law 23602
subst 23476 23468 23334 23601 23603
+ 1 23471
= 23472 23605
= 23470 1
* 51 13097
+ 237 23608
* 51 22875
+ 6903 23610
= 23611 1
+ 5 23608
+ 17 23610
= 23614 25
spec 56 13097 3696
refl 23613
law 23617
subst 23615 23608 13097 23616 23618
+ 1 23610
= 23611 23620
refl 23609
law 23622
subst 23621 237 5 16694 23623
subst 23612 23613 22913 23619 23624
* 51 25
+ 6903 55
= 23626 23627
spec 16529 5 16530
spec 23628 13097 23629
subst 23607 23609 22913 23625 23630
refl 23469
law 23632
subst 23606 23467 22913 23631 23633
subst 23473 23474 23335 23604 23634
* 23330 1
+ 55 23595
= 23636 23637
spec 15307 23326 15308
spec 23638 22913 23639
subst 23332 23469 23335 23635 23640
subst 23332 23335 23257 23466 23641
* 23327 1118
* 23330 22850
= 23644 23636
refl 23643
law 23646
subst 23645 1118 22913 23235 23647
* 1 22850
= 22851 23649
= 1320 1
+ 23326 51
+ 23329 51
= 23653 1
+ 51 13127
+ 1 23655
+ 5 231
= 23657 14948
spec 34 1 3696
spec 33 51 23659
spec 23658 13127 23660
+ 13127 51
+ 1 23662
+ 10300 51
+ 5 23664
= 23665 8
+ 10300 1
+ 1 10300
= 23667 23668
spec 15 13127 3696
spec 23669 51 23670
refl 23663
law 23672
subst 23666 23662 23655 23671 23673
+ 23329 1
+ 5 23667
= 23675 23676
spec 22 13127 22218
spec 23677 51 23678
subst 23654 23663 23656 23674 23679
subst 23654 23656 23327 23661 23680
s 23326
= 1 23653
+ 23326 0
s 23684
+ 23329 0
s 23686
= 23687 193
add0 23326
law 23689
refl 23685
law 23691
subst 23688 23684 23326 23690 23692
addS 23326 0
law 23694
subst 23654 23685 23682 23693 23695
refl 23652
law 23697
subst 23683 23652 23682 23696 23698
= 1320 193
= 1223 1
* 22997 1
* 22404 5
= 23703 1
+ 55 935
+ 237 23053
= 23706 1
+ 1 935
+ 5 23053
= 23709 8
spec 23229 1 23230
refl 23708
law 23712
subst 23710 935 13127 23711 23713
+ 1 23053
= 23706 23715
refl 23705
law 23717
subst 23716 55 1 17072 23718
subst 23707 23708 23326 23714 23719
* 22404 1
+ 55 16374
= 23721 23722
spec 15307 112 15308
spec 23723 1 23724
subst 23704 23705 23326 23720 23725
= 1223 64
refl 984
law 23728
subst 23727 256 22997 23203 23729
subst 23701 23702 23326 23726 23730
refl 1117
law 23732
subst 23700 984 23326 23731 23733
subst 23651 23682 23652 23699 23734
subst 23651 23652 23327 23681 23735
refl 1119
law 23737
subst 23650 1117 23327 23736 23738
subst 23325 23643 23328 23648 23739
subst 23325 23328 23257 23642 23740
refl 1120
law 23742
subst 23324 1119 23257 23741 23743
subst 22853 23258 22863 23323 23744
subst 22853 22863 1124 23253 23745
gen 23746
gen 23747
gen 23748
gen 23749
mp 1129 22849 23750
intro 23751
imp 1098 21665
all 23753
imp 23754 89
all 23755
imp 23756 89
imp 204 23757
all 23758
spec 23758 1 3696
spec 92 1 3696
mp 92 23760 23761
intro 23762
imp 983 21665
all 23764
imp 23765 89
all 23766
imp 23767 89
imp 1054 23768
imp 23758 23769
all 23770
imp 255 1107
all 23772
imp 23773 89
all 23774
imp 23775 89
imp 97 23776
ind 23758
* 6 112
s 23779
* 23780 1
* 336 0
s 23782
= 23781 23783
imp 23784 89
all 23785
imp 23786 89
imp 255 23787
all 23788
spec 23774 0 3696
spec 181 1 3696
imp 97 186
imp 903 23792
imp 108 9748
imp 2101 23794
all 23795
spec 125 193 3696
spec 23796 0 23797
spec 23793 1 23798
mp 255 23799 3696
mp 97 23800 10655
mp 180 23791 23801
intro 23802
dne 23803
intro 23804
gen 23805
mp 23789 23790 23806
intro 23807
intro 23808
mp 23777 23778 23809
spec 20929 5 20930
mp 102 23811 20932
mp 1054 23812 3696
mp 204 3696 23813
* 7114 17
s 23815
= 21675 23816
imp 23817 89
all 23818
imp 23819 89
imp 12487 23820
all 23821
imp 23822 89
all 23823
imp 23824 89
* 1059 5
= 23826 21861
imp 23827 89
all 23828
imp 23829 89
imp 23830 89
all 23831
* 1173 5
= 23833 21872
imp 23834 89
all 23835
imp 23836 89
imp 23837 89
all 23838
imp 23839 89
imp 12446 23840
imp 12279 23841
imp 20476 23842
imp 20469 23843
imp 20060 20518
imp 926 23845
all 23846
* 1339 5
s 21897
= 23848 23849
imp 23850 89
all 23851
imp 23852 89
imp 23853 89
all 23854
imp 23855 89
imp 1054 23856
imp 10745 23857
imp 23847 23858
imp 20514 23859
all 23860
= 231 478
imp 23862 89
all 23863
imp 23864 89
= 59 277
imp 23866 89
all 23867
imp 23868 89
imp 1043 23869
imp 926 23870
all 23871
* 1371 5
* 19785 1
s 23874
= 23873 23875
imp 23876 89
all 23877
imp 23878 89
imp 23879 89
all 23880
imp 23881 89
imp 1054 23882
imp 781 23883
imp 23872 23884
imp 23865 23885
all 23886
all 23887
spec 1075 112 3696
spec 23888 17 23889
spec 23861 17 23890
spec 23844 5 23891
mp 1039 23892 3696
mp 1050 23893 3696
spec 92 17 3696
mp 12223 23894 23895
mp 1392 23896 3696
* 22001 17
s 23898
= 22029 23899
imp 23900 89
all 23901
imp 23902 89
imp 3454 23903
all 23904
imp 23905 89
all 23906
imp 23907 89
* 20712 1
* 20743 17
s 23910
= 23909 23911
imp 23912 89
all 23913
imp 23914 89
imp 3199 23915
all 23916
imp 23917 89
all 23918
imp 23919 89
* 127 23899
+ 23921 17
* 22001 23922
s 23923
= 22029 23924
imp 23925 89
all 23926
imp 23927 89
imp 3454 23928
all 23929
* 17 21861
+ 23931 1
spec 23918 23932 3696
* 1371 1
= 23934 5
imp 23935 89
all 23936
imp 23937 89
s 22102
* 21723 23939
* 112 23939
+ 23941 5
* 7114 23942
s 23943
= 1 23924
* 22001 1
s 23946
* 127 23947
+ 23948 1
* 22001 23949
s 23950
* 22003 23947
= 23951 23952
* 20743 1
s 23954
* 5 23955
+ 23956 1
* 20743 23957
s 23958
* 20743 5
s 23960
* 23961 23955
= 23959 23962
all 23963
spec 1086 7114 3696
spec 23964 112 23965
spec 23953 5 23966
refl 23944
law 23968
subst 23945 23944 23940 23967 23969
imp 11021 89
* 22003 23899
= 22029 23972
imp 23973 89
all 23974
imp 23975 89
* 20743 263
s 23977
= 23934 23978
imp 23979 89
all 23980
imp 23981 89
* 23978 5
= 23934 23983
imp 23984 89
all 23985
imp 23986 89
imp 23982 23987
= 21953 17
imp 23989 89
all 23990
imp 23991 89
= 21953 69
imp 23993 89
all 23994
imp 23995 89
imp 23992 23996
all 23997
* 193 273
s 23999
spec 946 24000 3696
spec 23998 21723 24001
spec 23988 23939 24002
= 23909 23978
imp 24004 89
all 24005
imp 24006 89
imp 2754 24007
spec 24008 1 3696
spec 209 127 7406
spec 948 127 7408
mp 3454 24011 3696
mp 11597 24010 24012
mp 23971 24013 3696
mp 3227 24009 24014
mp 22033 24003 24015
mp 23976 3696 24016
intro 24017
* 20743 112
s 24019
* 23978 24020
= 23909 24021
imp 24022 89
all 24023
imp 24024 89
subst 7456 1 127 3696 7458
* 450 277
s 24027
* 24028 1
= 24029 5
imp 24030 89
all 24031
imp 24032 89
* 23939 21723
= 1 23972
* 22003 1
* 1 22003
= 24036 24037
spec 66 21723 3696
spec 24038 23939 24039
refl 23940
law 24041
subst 24035 23940 24034 24040 24042
* 19755 1
= 24044 23899
imp 24045 89
all 24046
imp 24047 89
= 24029 24020
imp 24049 89
all 24050
imp 24051 89
* 24020 5
= 24029 24053
imp 24054 89
all 24055
imp 24056 89
imp 24052 24057
* 839 831
s 24059
* 24060 1
= 24061 17
imp 24062 89
all 24063
imp 24064 89
= 24061 69
imp 24066 89
all 24067
imp 24068 89
imp 24065 24069
all 24070
spec 946 19726 3696
spec 24071 23939 24072
spec 24058 21723 24073
* 19726 17
= 24075 23939
spec 24046 17 3696
mp 24076 24077 3696
intro 24078
mp 24048 24074 24079
subst 24033 24034 23940 24043 24080
subst 24025 127 1 24026 24081
mp 23976 3696 24082
intro 24083
mp 23971 24018 24084
intro 24085
dne 24086
subst 23938 23940 23944 23970 24087
intro 24088
gen 24089
mp 23930 23933 24090
intro 24091
mp 23920 3696 24092
intro 24093
gen 24094
mp 23829 3696 24095
intro 24096
dne 24097
mp 23908 3696 24098
intro 24099
gen 24100
mp 23832 23897 24101
intro 24102
dne 24103
mp 23825 3696 24104
intro 24105
gen 24106
mp 23756 23814 24107
intro 24108
dne 24109
intro 24110
intro 24111
gen 24112
mp 23771 23810 24113
mp 23759 23763 24114
intro 24115
intro 24116
gen 24117
gen 24118
mp 1116 23752 24119
intro 24120
s 148
* 17 24122
+ 24123 5
* 112 24124
s 24125
= 24126 1
* 17 17
* 5 24128
* 1 24129
+ 9322 13095
+ 24130 24131
+ 51 24132
s 689
* 24134 24122
= 1 24135
= 24135 1
+ 51 13095
+ 51 9322
* 24138 24139
+ 51 13097
+ 51 10359
* 24141 24142
= 24143 1
+ 24130 13095
+ 24139 24145
* 5 22856
+ 24147 13097
+ 24142 24148
= 24149 1
+ 9322 24145
+ 51 24151
+ 10359 24148
+ 51 24153
= 24154 231
+ 24147 1
+ 10359 24156
+ 10359 1
+ 24147 24158
= 24157 24159
+ 9542 8
+ 9542 1
+ 5 24162
= 24161 24163
all 24164
spec 34 9322 3696
spec 24165 24130 24166
spec 24160 13095 24167
refl 24152
law 24169
subst 24155 24151 24132 24168 24170
+ 24142 1
+ 51 24158
= 24172 24173
spec 14950 9322 14951
spec 24174 24145 24175
subst 24150 24152 24133 24171 24176
* 51 24139
* 13095 24139
+ 24178 24179
* 51 24142
* 13097 24142
+ 24181 24182
= 24183 1
+ 24139 24179
+ 24142 24182
= 24186 24172
= 24182 1
+ 13095 24130
+ 13097 1
+ 1 13097
= 24190 24191
spec 15 13095 3696
spec 24192 24130 24193
* 13095 9322
+ 23149 24195
* 13097 51
* 13097 10359
+ 24197 24198
= 24199 1
+ 13095 24195
+ 13097 24198
= 24202 24190
= 24198 1
* 1 24128
* 5 24205
* 5 22855
* 17 24207
= 24208 1
* 64 24128
spec 16595 24128 16596
* 59 24128
* 69 22855
* 1 22855
= 24213 24214
refl 24212
law 24216
subst 24215 59 64 16639 24217
= 1 24213
spec 84 24128 16644
subst 24219 24212 24206 24220 24217
subst 24209 24212 24210 24218 24221
subst 24209 24210 24130 24211 24222
* 17 9322
* 5 24224
* 112 10359
* 17 24226
= 24227 70
= 24226 1
* 9322 17
* 10359 1
* 5 935
= 24231 24232
spec 85 17 16408
spec 24233 17 24234
* 70 17
* 148 112
= 24237 13127
spec 13150 1 13151
refl 24236
law 24240
subst 24238 70 9322 24239 24241
= 1 24237
spec 23089 1 23090
spec 13119 17 24244
subst 24243 24236 24224 24245 24241
subst 24229 24236 24230 24242 24246
subst 24229 24230 24205 24235 24247
refl 24225
law 24249
subst 24228 24224 24205 24248 24250
spec 13161 9322 13162
subst 24204 24225 24206 24251 24252
subst 24204 24206 24130 24223 24253
refl 24201
law 24255
subst 24203 24195 24130 24254 24256
+ 1 24198
= 24199 24258
spec 53 13095 3696
refl 24196
law 24261
subst 24259 23149 13095 24260 24262
subst 24200 24201 24189 24257 24263
* 13097 231
+ 24197 13159
= 24265 24266
* 22875 8
* 22875 5
+ 24269 23083
= 24268 24270
all 24271
spec 74 13095 3696
spec 24272 51 24273
spec 24267 9322 24274
subst 24188 24196 24189 24264 24275
subst 24188 24189 24145 24194 24276
refl 24185
law 24278
subst 24187 24179 24145 24277 24279
+ 1 24182
= 24183 24281
= 24181 1
* 51 9322
+ 10329 24284
* 51 10359
+ 10329 24286
= 24287 1
+ 51 24284
+ 51 24286
= 24290 231
spec 56 9322 3696
refl 24289
law 24293
subst 24291 24284 9322 24292 24294
+ 1 24286
= 24287 24296
refl 24285
law 24298
subst 24297 10329 51 10412 24299
subst 24288 24289 24139 24295 24300
* 51 231
+ 10329 55
= 24302 24303
spec 16529 51 16530
spec 24304 9322 24305
subst 24283 24285 24139 24301 24306
refl 24180
law 24308
subst 24282 24178 24139 24307 24309
subst 24184 24185 24146 24280 24310
* 24141 1
+ 55 13159
= 24312 24313
spec 15307 13095 15308
spec 24314 24139 24315
subst 24144 24180 24146 24311 24316
subst 24144 24146 24133 24177 24317
* 24138 1077
* 24141 24122
= 24320 24312
= 24122 1
+ 9322 51
+ 1 10359
= 24158 24324
spec 15 9322 3696
spec 24325 51 24326
s 9322
+ 10359 51
= 1 24329
= 24329 1
+ 9322 0
s 24332
+ 10359 0
s 24334
= 24335 193
add0 9322
law 24337
refl 24333
law 24339
subst 24336 24332 9322 24338 24340
addS 9322 0
law 24342
subst 24331 24333 24328 24341 24343
refl 24323
law 24345
subst 24330 24323 24328 24344 24346
= 24122 193
refl 1077
law 24349
subst 24348 70 9322 24239 24350
subst 24322 24328 24323 24347 24351
subst 24322 24323 24139 24327 24352
refl 24319
law 24354
subst 24321 1077 24139 24353 24355
* 1 24122
= 24135 24357
= 24134 1
+ 13095 51
spec 24192 51 24193
s 13095
+ 13097 51
= 1 24363
= 24363 1
+ 13095 0
s 24366
+ 13097 0
s 24368
= 24369 193
add0 13095
law 24371
refl 24367
law 24373
subst 24370 24366 13095 24372 24374
addS 13095 0
law 24376
subst 24365 24367 24362 24375 24377
refl 24360
law 24379
subst 24364 24360 24362 24378 24380
= 24134 193
refl 1082
law 24383
subst 24382 69 13095 13152 24384
subst 24359 24362 24360 24381 24385
subst 24359 24360 24138 24361 24386
refl 1083
law 24388
subst 24358 1082 24138 24387 24389
subst 24137 24319 24140 24356 24390
subst 24137 24140 24133 24318 24391
subst 24136 1083 24133 24392 24389
+ 24132 51
+ 10359 13097
+ 24147 24395
+ 24396 51
= 24397 1
+ 51 24131
+ 24130 24399
+ 24147 231
+ 51 24156
= 24401 24402
* 17 22878
+ 24404 8
+ 24404 1
+ 5 24406
= 24405 24407
all 24408
spec 34 24130 3696
spec 24409 51 24410
spec 24403 24131 24411
+ 24131 51
+ 24130 24413
+ 24395 51
+ 24147 24415
= 24416 24156
= 24415 1
+ 9322 24138
+ 10359 231
= 24420 24173
spec 24165 51 24166
spec 24421 13095 24422
+ 9322 24360
+ 10359 24363
= 24425 24158
refl 24424
law 24427
subst 24426 24360 24138 24361 24428
+ 24395 1
+ 10359 24190
= 24430 24431
+ 9542 5
+ 24433 1
= 24434 24161
all 24435
spec 23 9322 3696
spec 24436 13095 24437
spec 24432 51 24438
subst 24418 24424 24419 24429 24439
subst 24418 24419 24399 24423 24440
refl 24414
law 24442
subst 24417 24413 24399 24441 24443
+ 24396 1
+ 24147 24430
= 24445 24446
+ 24404 5
+ 24448 1
= 24449 24405
all 24450
spec 23 24130 3696
spec 24451 24131 24452
spec 24447 51 24453
subst 24398 24414 24400 24444 24454
subst 24398 24400 24133 24412 24455
s 24132
= 1 24397
+ 24132 0
s 24459
+ 24396 0
s 24461
= 24462 193
add0 24132
law 24464
refl 24460
law 24466
subst 24463 24459 24132 24465 24467
addS 24132 0
law 24469
subst 24398 24460 24457 24468 24470
refl 24394
law 24472
subst 24458 24394 24457 24471 24473
= 24126 193
= 24125 1
* 1 13095
+ 24477 5
+ 1 24478
* 17 24479
* 5 13097
+ 24481 17
+ 5 24482
* 112 24483
= 24484 1
* 17 24478
+ 70 24486
* 112 24482
+ 148 24488
= 24489 1
+ 9322 24486
+ 10359 24488
= 24492 24158
= 24488 1
* 17 24477
+ 24495 69
* 112 24481
+ 24497 689
= 24498 1
+ 24130 69
+ 24147 689
= 24501 24156
refl 24500
law 24503
subst 24502 69 13095 13152 24504
+ 1 689
= 24498 24506
= 24497 1
* 17 13095
* 1 24509
* 5 23524
= 24511 59
= 23524 1
* 13095 17
spec 13161 17 13162
* 69 17
= 23530 13127
refl 24516
law 24518
subst 24517 69 13095 13152 24519
= 1 23530
* 689 1
* 112 70
= 24522 24523
spec 23089 5 23090
spec 24524 17 24525
subst 24521 24516 24509 24526 24519
subst 24513 24516 24514 24520 24527
subst 24513 24514 24129 24515 24528
refl 24510
law 24530
subst 24512 24509 24129 24529 24531
* 9322 13095
spec 24233 13095 24234
* 70 13095
* 148 13097
= 24536 22854
refl 24535
law 24538
subst 24537 70 9322 24239 24539
= 1 24536
spec 13119 13095 24244
subst 24541 24535 24495 24542 24539
subst 24508 24535 24533 24540 24543
subst 24508 24533 24510 24534 24544
subst 24508 24510 24130 24532 24545
refl 24496
law 24547
subst 24507 24495 24130 24546 24548
subst 24499 24500 24145 24505 24549
+ 24481 1
* 112 24551
+ 24497 935
= 24552 24553
spec 23056 24477 23057
spec 24554 5 24555
subst 24494 24496 24145 24550 24556
refl 24491
law 24558
subst 24493 24486 24145 24557 24559
+ 1 24488
= 24489 24561
refl 24487
law 24563
subst 24562 70 9322 24239 24564
subst 24490 24491 24151 24560 24565
spec 23056 1 23057
spec 17053 24478 24567
subst 24485 24487 24151 24566 24568
subst 24485 24151 24132 24168 24569
= 24125 935
= 24124 1
+ 24478 1
+ 24482 5
= 24574 1
+ 24477 13
+ 24481 8
+ 5 24551
= 24577 24578
* 17 22875
+ 24580 8
+ 24580 1
+ 5 24582
= 24581 24583
all 24584
spec 34 24477 3696
spec 24585 1 24586
spec 24579 5 24587
+ 24477 8
+ 24481 18
= 24590 24551
refl 24589
law 24592
subst 24591 8 13 22457 24593
+ 24482 1
+ 24481 25
= 24595 24596
+ 24580 5
+ 24598 1
= 24599 24581
all 24600
spec 23 24477 3696
spec 24601 5 24602
spec 24597 1 24603
subst 24575 24589 24576 24594 24604
subst 24575 24576 24479 24588 24605
= 24124 13
= 24123 1
* 5 24139
* 17 24142
= 24610 1
+ 5 24477
spec 21638 24477 21639
* 5 9322
+ 12939 24614
* 17 10359
+ 22271 24616
= 24617 1
+ 5 24614
+ 17 24616
= 24620 25
= 24616 1
* 64 17
spec 16595 17 16596
* 59 17
* 69 112
= 24626 13127
refl 24625
law 24628
subst 24627 59 64 16639 24629
= 1 24626
spec 84 17 16644
subst 24631 24625 24614 24632 24629
subst 24622 24625 24623 24630 24633
subst 24622 24623 24477 24624 24634
refl 24619
law 24636
subst 24621 24614 24477 24635 24637
+ 1 24616
= 24617 24639
refl 24615
law 24641
subst 24640 12939 5 22289 24642
subst 24618 24619 24612 24638 24643
spec 22296 9322 22297
subst 24611 24615 24612 24644 24645
subst 24611 24612 24478 24613 24646
= 24123 70
refl 1078
law 24649
subst 24648 1077 24139 24353 24650
subst 24608 24609 24478 24647 24651
refl 1079
law 24653
subst 24607 1078 24478 24652 24654
subst 24572 24573 24479 24606 24655
refl 1080
law 24657
subst 24571 1079 24479 24656 24658
subst 24476 24480 24132 24570 24659
refl 1081
law 24661
subst 24475 1080 24132 24660 24662
subst 24127 24457 24394 24474 24663
subst 24127 24394 24133 24456 24664
subst 24127 24133 1083 24393 24665
gen 24666
gen 24667
gen 24668
mp 1087 24121 24669
intro 24670
* 6930 5
* 19726 1
s 24673
= 24672 24674
imp 24675 89
all 24676
imp 24677 89
imp 24678 89
all 24679
imp 24680 89
= 58 263
imp 24682 89
all 24683
spec 20475 193 3696
spec 235 1 3696
mp 235 24685 24686
imp 1290 186
imp 20361 24688
spec 23796 17 23797
spec 24689 112 24690
+ 193 5
= 24692 17
spec 1096 5 3696
+ 6 17
= 24695 1
+ 51 13
+ 168 5
= 1 24698
= 24698 1
+ 51 17
+ 24701 5
= 24702 1
+ 51 18
= 24704 231
refl 14948
law 24706
subst 24705 8 13 22457 24707
+ 24701 1
+ 51 25
= 24709 24710
spec 14950 5 14951
spec 24711 1 24712
subst 24703 14948 24697 24708 24713
= 24698 13
= 168 1
+ 5 51
spec 21638 51 21639
+ 17 51
= 1 24719
= 24719 1
s 12687
s 12689
= 24723 193
refl 24722
law 24725
subst 24724 12687 5 12934 24726
addS 5 0
law 24728
subst 24721 24722 6 24727 24729
refl 24717
law 24731
subst 24720 24717 6 24730 24732
subst 24716 24717 14946 24718 24733
refl 7
law 24735
subst 24715 6 14946 24734 24736
subst 24700 14947 24697 24714 24737
subst 24699 7 24697 24738 24736
+ 231 5
spec 14950 1 14951
spec 14949 5 24741
= 24695 42
= 6 1
spec 15 1 3696
spec 14 51 24745
= 1 24717
= 24717 1
s 10421
= 24722 193
add0 1
law 24751
refl 24749
law 24753
subst 24750 10421 1 24752 24754
addS 1 0
law 24756
subst 24748 24749 193 24755 24757
refl 10439
law 24759
subst 24747 10439 193 24758 24760
subst 24744 10439 231 24746 24761
refl 24692
law 24763
subst 24743 193 231 24762 24764
subst 24696 24740 24697 24742 24765
subst 24696 24697 7 24739 24766
subst 24696 7 17 3696 24767
mp 24693 24694 24768
intro 24769
mp 1098 24691 24770
mp 2140 24771 3696
mp 12446 24687 24772
* 7254 5
s 24044
= 24774 24775
imp 24776 89
all 24777
imp 24778 89
imp 24779 89
all 24780
imp 24781 89
* 6930 1
* 6929 6929
* 6929 24784
s 24785
= 24783 24786
imp 24787 89
all 24788
= 231 6929
imp 24790 89
all 24791
imp 24792 89
spec 1027 1055 3696
spec 13944 263 13945
mp 13934 24795 13947
mp 20514 24796 3696
mp 24793 24794 24797
* 373 277
s 24799
* 24800 5
s 24029
= 24801 24802
imp 24803 89
all 24804
imp 24805 89
imp 24806 89
all 24807
imp 24808 89
* 411 17
* 411 7253
* 24810 24811
+ 24812 5
* 7254 24813
= 24814 24775
imp 24815 89
all 24816
imp 24817 89
* 256 6929
* 17977 24819
+ 24820 1
spec 24807 24821 3696
* 6930 24821
* 19726 24820
s 24824
= 24823 24825
spec 24816 24820 3696
= 24814 1
* 6930 24820
+ 24829 24783
* 7254 24812
+ 24831 24774
= 24832 1
+ 24829 24786
* 7253 7253
* 7253 24835
s 24836
+ 24831 24837
= 24838 1
* 1172 24820
s 24840
+ 24829 24841
* 6974 24812
s 24843
+ 24831 24844
= 24845 1
+ 6930 1172
* 24847 24820
s 24848
+ 7254 6974
* 24850 24812
s 24851
* 1 24812
s 24853
= 24852 24854
= 1 19755
= 19755 1
+ 256 168
* 24858 273
s 24859
+ 411 256
* 24861 478
s 24862
= 24863 1
+ 6929 1172
s 24865
= 1 24850
+ 7254 1
+ 7253 1
s 24869
= 24868 24870
spec 11 6929 3696
spec 24871 1172 24872
refl 24847
law 24874
subst 24867 24847 24866 24873 24875
= 24863 193
* 24861 1
+ 1226 984
= 24878 24879
+ 373 5
* 24881 1
+ 14073 59
= 24882 24883
all 24884
spec 80 256 3696
spec 24885 168 24886
spec 24880 273 24887
refl 24860
law 24889
subst 24877 24859 24865 24888 24890
subst 24864 24866 24847 24876 24891
s 13764
= 19755 24893
s 1881
= 1 24861
addS 256 17
law 24897
refl 24858
law 24899
subst 24896 24858 24895 24898 24900
= 373 193
+ 411 112
= 1 24903
refl 1881
law 24905
subst 24904 1881 127 3696 24906
refl 411
law 24908
subst 24902 127 1881 24907 24909
subst 22425 24895 24858 24901 24910
refl 19726
law 24912
subst 24894 411 24858 24911 24913
subst 24857 24860 24847 24892 24914
subst 24856 19726 24847 24915 24913
refl 24849
law 24917
subst 24855 24847 19726 24916 24918
+ 24829 24840
s 24920
+ 24831 24843
s 24922
= 24923 193
= 1 24851
* 24850 1
* 7254 1
* 6974 1
+ 24927 24928
= 24926 24929
+ 24800 5
* 24931 1
* 24800 1
+ 24933 59
= 24932 24934
all 24935
spec 80 6930 3696
spec 24936 1172 24937
spec 24930 24820 24938
refl 24848
law 24940
subst 24925 24848 24920 24939 24941
refl 24921
law 24943
subst 24924 24920 24848 24942 24944
addS 24829 24840
law 24946
subst 24846 24921 24849 24945 24947
subst 24846 24849 24825 24919 24948
+ 24831 193
= 24838 24950
= 1 24843
= 24843 1
* 168 17977
* 273 24819
* 24954 24955
* 478 24811
* 1 24957
= 24958 24836
* 256 24810
= 1 24960
= 24960 1
* 256 350
* 411 19422
= 24964 1226
refl 24963
law 24966
subst 24965 350 273 3696 24967
+ 24481 10359
+ 13095 24969
+ 5 24970
= 1 24964
= 24964 1
+ 5 13095
* 22997 24974
* 22404 22858
= 24976 1
+ 24974 24969
+ 22858 1
+ 17 24190
= 24979 24980
spec 22177 13095 22178
spec 24981 24969 24982
* 51 24974
* 112 24974
+ 24984 24985
* 51 22858
* 127 22858
+ 24987 24988
= 24989 1
+ 24974 24985
+ 22858 24988
= 24992 24979
= 24988 1
+ 10359 24481
+ 1 9542
= 24162 24996
spec 15 10359 3696
spec 24997 24481 24998
* 112 13095
+ 148 25000
* 127 13097
+ 146 25002
= 25003 1
+ 10359 25000
+ 9542 25002
= 25006 24162
= 25002 1
* 5 689
* 17 9108
= 25010 70
refl 25009
law 25012
subst 25011 689 13097 23231 25013
* 10359 17
* 9542 1
* 17 16374
= 25016 25017
spec 13120 112 13121
spec 25018 17 25019
* 148 17
* 146 112
= 25022 13127
refl 25021
law 25024
subst 25023 148 10359 23563 25025
= 1 25022
* 146 1
* 127 70
= 25028 25029
spec 16359 5 16360
spec 25030 17 25031
subst 25027 25021 25000 25032 25025
subst 25008 25021 25015 25026 25033
subst 25008 25015 25009 25020 25034
subst 25008 25009 24481 25014 25035
refl 25005
law 25037
subst 25007 25000 24481 25036 25038
+ 1 25002
= 25003 25040
refl 25001
law 25042
subst 25041 148 10359 23563 25043
subst 25004 25005 24995 25039 25044
* 127 25
+ 146 16374
= 25046 25047
* 263 8
+ 13124 16411
= 25049 25050
all 25051
spec 74 112 3696
spec 25052 5 25053
spec 25048 13095 25054
subst 24994 25001 24995 25045 25055
subst 24994 24995 24969 24999 25056
refl 24991
law 25058
subst 24993 24985 24969 25057 25059
+ 1 24988
= 24989 25061
= 24987 1
* 51 13095
+ 237 25064
+ 6903 23608
= 25066 1
+ 5 25064
+ 17 23608
= 25069 25
spec 56 13095 3696
refl 25068
law 25072
subst 25070 25064 13095 25071 25073
+ 1 23608
= 25066 25075
refl 25065
law 25077
subst 25076 237 5 16694 25078
subst 25067 25068 24974 25074 25079
spec 23628 13095 23629
subst 25063 25065 24974 25080 25081
refl 24986
law 25083
subst 25062 24984 24974 25082 25084
subst 24990 24991 24978 25060 25085
spec 23723 24974 23724
subst 24977 24986 24978 25086 25087
subst 24977 24978 24971 24983 25088
* 22997 350
* 22404 19422
= 25091 23721
= 19422 1
* 24701 5
* 22997 17
= 25095 1
+ 237 69
+ 6903 689
= 25098 1
+ 5 69
+ 17 689
= 25101 25
refl 25100
law 25103
subst 25102 69 13095 13152 25104
= 25098 24506
refl 25097
law 25107
subst 25106 237 5 16694 25108
subst 25099 25100 24974 25105 25109
= 23702 23705
spec 15307 17 15308
spec 25111 5 25112
subst 25096 25097 24974 25110 25113
= 19422 9322
= 256 1
spec 20176 51 20177
= 1 23186
= 23186 1
= 23190 193
add0 17
law 25121
refl 24723
law 25123
subst 25120 12689 17 25122 25124
addS 17 0
law 25126
subst 25119 24723 168 25125 25127
refl 24719
law 25129
subst 25118 24719 168 25128 25130
subst 25116 24719 24701 25117 25131
refl 350
law 25133
subst 25115 168 24701 25132 25134
subst 25093 25094 24974 25114 25135
refl 25090
law 25137
subst 25092 350 24974 25136 25138
* 1 19422
= 24964 25140
subst 25141 256 22997 23203 24967
subst 24973 25090 24975 25139 25142
subst 24973 24975 24971 25089 25143
subst 24972 24963 24971 25144 24967
+ 5 10359
* 24701 25146
+ 17 9542
* 22997 25148
= 25149 1
+ 13095 24481
+ 25146 25151
+ 13097 24580
+ 25148 25153
= 25154 1
+ 10359 25151
+ 5 25156
+ 9542 25153
+ 17 25158
= 25159 25
= 25158 1
+ 13095 24995
+ 9542 24580
+ 13097 25163
= 25164 24190
refl 25162
law 25166
subst 25165 24995 24969 24999 25167
+ 9542 24190
+ 13097 24162
= 25169 25170
+ 2476 8
+ 2476 1
+ 5 25173
= 25172 25174
all 25175
spec 34 10359 3696
spec 25176 13095 25177
spec 25171 24481 25178
subst 25161 25162 24970 25168 25179
refl 25157
law 25181
subst 25160 25156 24970 25180 25182
+ 25148 1
+ 17 24162
= 25184 25185
spec 22177 10359 22178
spec 25186 25151 25187
subst 25155 25157 24971 25183 25188
* 51 25146
* 17 25146
+ 25190 25191
* 51 25148
* 112 25148
+ 25193 25194
= 25195 1
+ 25146 25191
+ 25148 25194
= 25198 25184
= 25194 1
+ 69 24616
* 112 9542
+ 689 25202
= 25203 1
+ 13095 24616
+ 13097 25202
= 25206 24190
= 25202 1
* 13095 112
spec 13161 112 13162
* 689 127
= 25211 16452
refl 24626
law 25213
subst 25212 69 13095 13152 25214
= 1 25211
spec 24524 112 24525
subst 25216 24626 24616 25217 25214
subst 25208 24626 25209 25215 25218
subst 25208 25209 24481 25210 25219
refl 25205
law 25221
subst 25207 24616 24481 25220 25222
+ 1 25202
= 25203 25224
refl 25201
law 25226
subst 25225 69 13095 13152 25227
subst 25204 25205 25151 25223 25228
* 112 25
+ 689 935
= 25230 25231
spec 23056 5 23057
spec 25232 10359 25233
subst 25200 25201 25151 25229 25234
refl 25197
law 25236
subst 25199 25191 25151 25235 25237
+ 1 25194
= 25195 25239
= 25193 1
+ 237 24286
* 51 9542
+ 6903 25243
= 25244 1
+ 5 24286
+ 17 25243
= 25247 25
spec 56 10359 3696
refl 25246
law 25250
subst 25248 24286 10359 25249 25251
+ 1 25243
= 25244 25253
refl 25242
law 25255
subst 25254 237 5 16694 25256
subst 25245 25246 25146 25252 25257
spec 23628 10359 23629
subst 25241 25242 25146 25258 25259
refl 25192
law 25261
subst 25240 25190 25146 25260 25262
subst 25196 25197 25152 25238 25263
spec 25111 25146 25112
subst 25150 25192 25152 25264 25265
subst 25150 25152 24971 25189 25266
* 24701 17977
* 22997 24810
= 25269 23702
= 24810 1
* 22997 5
* 22404 17
= 25273 1
+ 237 148
+ 6903 146
= 25276 1
+ 5 148
+ 17 146
= 25279 25
refl 25278
law 25281
subst 25280 148 10359 23563 25282
+ 1 146
= 25276 25284
refl 25275
law 25286
subst 25285 237 5 16694 25287
subst 25277 25278 25146 25283 25288
spec 23723 5 23724
subst 25274 25275 25146 25289 25290
= 24810 9322
refl 17977
law 25293
subst 25292 256 22997 23203 25294
subst 25271 25272 25146 25291 25295
refl 25268
law 25297
subst 25270 17977 25146 25296 25298
* 1 24810
= 24960 25300
refl 24954
law 25302
subst 25301 168 24701 25132 25303
subst 24962 25268 25147 25299 25304
subst 24962 25147 24971 25267 25305
subst 24962 24971 24963 25145 25306
subst 24962 24963 6929 24968 25307
subst 24961 24954 6929 25308 25303
* 7253 1
= 25310 24836
= 1 24957
= 24957 1
* 273 256
* 25314 6929
* 478 411
* 25316 7253
* 1 7253
= 25317 25318
spec 13778 256 13779
refl 25315
law 25321
subst 25319 25314 6929 25320 25322
= 1 25317
* 25316 1
* 478 1226
= 25325 25326
spec 13808 256 13809
spec 25327 6929 25328
subst 25324 25315 24955 25329 25322
subst 25313 25315 24784 25323 25330
refl 24955
law 25332
subst 25312 24955 24784 25331 25333
refl 24785
law 25335
subst 25311 24784 24955 25334 25336
subst 24959 6929 24954 25309 25337
* 24810 1
* 6974 25339
* 24960 13077
= 25340 25341
* 19710 59
* 1223 16907
= 25343 25344
all 25345
* 15221 59
* 1802 70
= 25347 25348
all 25349
all 25350
spec 1034 168 3696
spec 25351 273 25352
spec 25346 17977 25353
spec 25342 24819 25354
subst 24953 24956 24785 25338 25355
refl 24840
law 25357
subst 24952 24840 24785 25356 25358
refl 24834
law 25360
subst 24951 24785 24840 25359 25361
subst 24839 24842 24825 24949 25362
+ 24831 1
= 24832 25364
refl 24830
law 25366
subst 25365 24783 24786 3696 25367
subst 24833 24834 24825 25363 25368
+ 24812 1
* 7254 25370
+ 24831 24927
= 25371 25372
* 24800 8
+ 24801 24933
= 25374 25375
all 25376
spec 74 6930 3696
spec 25377 24820 25378
spec 25373 1 25379
subst 24828 24830 24825 25369 25380
mp 24826 24827 25381
intro 25382
mp 24818 24822 25383
intro 25384
mp 24809 3696 25385
intro 25386
gen 25387
mp 24789 24798 25388
intro 25389
dne 25390
mp 24782 3696 25391
intro 25392
gen 25393
mp 24684 24773 25394
intro 25395
dne 25396
mp 24681 3696 25397
intro 25398
gen 25399
mp 1053 3696 25400
intro 25401
dne 25402
intro 25403
intro 25404
intro 25405
intro 25406
gen 25407
gen 25408
gen 25409
gen 25410
mp 1076 24671 25411
intro 25412
* 9108 69
= 25414 1
* 112 83
* 112 69
* 127 25417
= 25418 1
* 112 16594
* 146 148
= 1 25421
spec 25030 70 25031
refl 1030
law 25424
subst 25422 1030 25420 25423 25425
= 25418 16374
= 25417 1
* 17 148
= 1 25429
= 25429 1
= 25429 70
refl 16594
law 25433
subst 25432 70 9322 24239 25434
subst 25431 24614 24477 24635 25435
subst 25430 16594 24477 25436 25434
* 17 64
= 25000 1
* 1 69
= 25009 59
refl 25440
law 25442
subst 25441 69 13095 13152 25443
* 9322 5
spec 24233 5 24234
* 70 5
= 25021 9322
refl 25447
law 25449
subst 25448 70 9322 24239 25450
= 1 25021
spec 13119 5 24244
subst 25452 25447 25438 25453 25450
subst 25439 25447 25445 25451 25454
subst 25439 25445 25440 25446 25455
subst 25439 25440 24477 25444 25456
= 25417 935
refl 83
law 25459
subst 25458 59 64 16639 25460
subst 25428 25438 24477 25457 25461
subst 25428 24477 16594 25437 25462
refl 25416
law 25464
subst 25427 83 16594 25463 25465
subst 25419 25420 1030 25426 25466
spec 23539 59 23540
subst 25415 25416 1030 25467 25468
gen 25469
gen 25470
gen 25471
gen 25472
mp 1035 25413 25473
intro 25474
spec 1018 1 3696
mp 926 25476 3696
* 17 24128
s 25478
= 1829 25479
imp 25480 89
all 25481
imp 25482 89
s 59
* 6 25484
= 25485 1022
spec 25481 25484 3696
s 64
* 193 25488
* 1 1
* 1 25490
s 25491
= 25489 25492
subst 9998 5 193 3696 10000
* 6 5
s 25495
* 9982 25496
= 25497 1
+ 25490 25491
+ 25490 25499
+ 25490 25500
+ 1 25501
+ 1 25502
+ 1 25503
+ 51 25504
+ 51 25505
* 193 193
* 193 25507
s 25508
* 6 6
* 6 25510
s 25511
= 1 25512
= 25512 1
+ 25505 51
+ 1020 1021
+ 1020 25516
+ 1020 25517
+ 5 25518
+ 5 25519
+ 5 25520
+ 51 25521
+ 25522 51
= 25523 1
+ 25504 51
+ 51 25525
+ 25521 51
+ 51 25527
= 25528 231
= 25527 1
+ 51 25503
+ 1 25531
spec 23658 25503 23660
+ 25503 51
+ 1 25534
+ 25520 51
+ 5 25536
= 25537 8
= 25536 1
+ 51 25502
+ 1 25540
spec 23658 25502 23660
+ 25502 51
+ 1 25543
+ 25519 51
+ 5 25545
= 25546 8
= 25545 1
+ 51 25501
+ 1 25549
spec 23658 25501 23660
+ 25501 51
+ 1 25552
+ 25518 51
+ 5 25554
= 25555 8
= 25554 1
+ 51 25500
+ 25490 25558
+ 1020 231
+ 1020 1
+ 51 25561
= 25560 25562
+ 24128 8
+ 24128 1
+ 5 25565
= 25564 25566
all 25567
spec 34 25490 3696
spec 25568 51 25569
spec 25563 25500 25570
+ 25500 51
+ 25490 25572
+ 25517 51
+ 1020 25574
= 25575 25561
= 25574 1
+ 51 25499
+ 25490 25578
spec 25563 25499 25570
+ 25499 51
+ 25490 25581
+ 25516 51
+ 1020 25583
= 25584 25561
= 25583 1
+ 51 25491
+ 25490 25587
spec 25563 25491 25570
+ 25491 51
+ 25490 25590
+ 1021 51
+ 1020 25592
= 25593 25561
+ 1021 1
+ 1 1021
= 25595 25596
spec 15 25491 3696
spec 25597 51 25598
refl 25591
law 25600
subst 25594 25590 25587 25599 25601
+ 25516 1
+ 1020 25595
= 25603 25604
+ 24128 5
+ 25606 1
= 25607 25564
all 25608
spec 23 25490 3696
spec 25609 25491 25610
spec 25605 51 25611
subst 25586 25591 25588 25602 25612
subst 25586 25588 25578 25589 25613
refl 25582
law 25615
subst 25585 25581 25578 25614 25616
+ 25517 1
+ 1020 25603
= 25618 25619
spec 25609 25499 25610
spec 25620 51 25621
subst 25577 25582 25579 25617 25622
subst 25577 25579 25558 25580 25623
refl 25573
law 25625
subst 25576 25572 25558 25624 25626
+ 25518 1
+ 1020 25618
= 25628 25629
spec 25609 25500 25610
spec 25630 51 25631
subst 25557 25573 25559 25627 25632
subst 25557 25559 25549 25571 25633
refl 25553
law 25635
subst 25556 25552 25549 25634 25636
+ 25519 1
+ 5 25628
= 25638 25639
spec 22 25501 22218
spec 25640 51 25641
subst 25548 25553 25550 25637 25642
subst 25548 25550 25540 25551 25643
refl 25544
law 25645
subst 25547 25543 25540 25644 25646
+ 25520 1
+ 5 25638
= 25648 25649
spec 22 25502 22218
spec 25650 51 25651
subst 25539 25544 25541 25647 25652
subst 25539 25541 25531 25542 25653
refl 25535
law 25655
subst 25538 25534 25531 25654 25656
+ 25521 1
+ 5 25648
= 25658 25659
spec 22 25503 22218
spec 25660 51 25661
subst 25530 25535 25532 25657 25662
subst 25530 25532 25505 25533 25663
refl 25526
law 25665
subst 25529 25525 25505 25664 25666
+ 25522 1
+ 51 25658
= 25668 25669
spec 14950 25504 14951
spec 25670 51 25671
subst 25524 25526 25506 25667 25672
s 25505
= 1 25523
+ 25505 0
s 25676
+ 25522 0
s 25678
= 25679 193
add0 25505
law 25681
refl 25677
law 25683
subst 25680 25676 25505 25682 25684
addS 25505 0
law 25686
subst 25524 25677 25674 25685 25687
refl 25515
law 25689
subst 25675 25515 25674 25688 25690
= 25512 193
= 25511 1
+ 1 25490
+ 1 25694
+ 51 25695
* 231 25696
+ 5 1020
+ 5 25698
+ 51 25699
* 14946 25700
= 25701 1
+ 1 25500
+ 25696 25703
+ 5 25517
+ 25700 25705
= 25706 1
+ 25695 25703
+ 51 25708
+ 25699 25705
+ 51 25710
= 25711 231
= 25710 1
+ 25694 25703
+ 1 25714
+ 25698 25705
+ 5 25716
= 25717 8
= 25716 1
+ 25490 25703
+ 1 25720
+ 1020 25705
+ 5 25722
= 25723 8
+ 1020 8
+ 5 25561
= 25725 25726
spec 25568 1 25569
spec 25727 25500 25728
refl 25721
law 25730
subst 25724 25720 25502 25729 25731
+ 25698 1
= 25733 25726
spec 22 25490 22218
spec 25734 25703 25735
subst 25719 25721 25503 25732 25736
refl 25715
law 25738
subst 25718 25714 25503 25737 25739
+ 25699 1
+ 5 25733
= 25741 25742
spec 22 25694 22218
spec 25743 25703 25744
subst 25713 25715 25504 25740 25745
refl 25709
law 25747
subst 25712 25708 25504 25746 25748
+ 25700 1
+ 51 25741
= 25750 25751
spec 14950 25695 14951
spec 25752 25703 25753
subst 25707 25709 25505 25749 25754
* 51 25696
* 1 25696
+ 25756 25757
* 51 25700
* 5 25700
+ 25759 25760
= 25761 1
+ 25696 25757
+ 25700 25760
= 25764 25750
= 25760 1
* 1 25695
+ 52 25767
* 5 25699
+ 12939 25769
= 25770 1
+ 1 25767
+ 5 25769
= 25773 8
= 25769 1
* 1 25694
+ 25490 25776
* 5 25698
+ 1020 25778
= 25779 25561
* 5 8
+ 1020 59
= 25781 25782
spec 73 1 22317
spec 25783 25490 25784
refl 25777
law 25786
subst 25780 25776 25499 25785 25787
spec 25783 25694 25784
subst 25775 25777 25500 25788 25789
refl 25772
law 25791
subst 25774 25767 25500 25790 25792
+ 1 25769
= 25770 25794
refl 25768
law 25796
subst 25795 52 1 12942 25797
subst 25771 25772 25703 25793 25798
spec 22331 25695 22332
subst 25766 25768 25703 25799 25800
refl 25763
law 25802
subst 25765 25757 25703 25801 25803
+ 1 25760
= 25761 25805
= 25759 1
* 51 25695
+ 10329 25808
* 51 25699
+ 10329 25810
= 25811 1
+ 51 25808
+ 51 25810
= 25814 231
= 25810 1
* 51 25694
+ 55 25817
* 51 25698
+ 237 25819
= 25820 1
+ 1 25817
+ 5 25819
= 25823 8
= 25819 1
* 51 25490
+ 55 25826
* 51 1020
+ 237 25828
= 25829 1
+ 1 25826
+ 5 25828
= 25832 8
spec 56 25490 3696
refl 25831
law 25835
subst 25833 25826 25490 25834 25836
+ 1 25828
= 25829 25838
refl 25827
law 25840
subst 25839 55 1 17072 25841
subst 25830 25831 25694 25837 25842
spec 16529 1 16530
spec 16528 25490 25844
subst 25825 25827 25694 25843 25845
refl 25822
law 25847
subst 25824 25817 25694 25846 25848
+ 1 25819
= 25820 25850
refl 25818
law 25852
subst 25851 55 1 17072 25853
subst 25821 25822 25695 25849 25854
spec 16528 25694 25844
subst 25816 25818 25695 25855 25856
refl 25813
law 25858
subst 25815 25808 25695 25857 25859
+ 1 25810
= 25811 25861
refl 25809
law 25863
subst 25862 10329 51 10412 25864
subst 25812 25813 25696 25860 25865
spec 24304 25695 24305
subst 25807 25809 25696 25866 25867
refl 25758
law 25869
subst 25806 25756 25696 25868 25870
subst 25762 25763 25704 25804 25871
spec 15307 1 15308
spec 15306 25696 25873
subst 25702 25758 25704 25872 25874
subst 25702 25704 25505 25755 25875
* 231 25507
* 14946 25510
= 25878 15304
= 25510 1
* 231 231
* 14946 14946
= 25882 1
+ 231 25694
spec 14949 25694 24741
* 1 231
+ 24302 25886
* 51 14946
* 5 14946
+ 25888 25889
= 25890 1
+ 231 25886
+ 14946 25889
= 25893 14947
= 25889 1
+ 52 25490
+ 12939 1020
+ 1 1020
= 25897 25898
refl 25896
law 25900
subst 25899 52 1 12942 25901
spec 22331 1 22332
subst 25895 25896 25694 25902 25903
refl 25892
law 25905
subst 25894 25886 25694 25904 25906
+ 1 25889
= 25890 25908
= 25888 1
+ 10329 237
= 25911 1
+ 51 55
+ 51 237
= 25914 231
refl 25913
law 25916
subst 25915 55 1 17072 25917
+ 1 237
= 25911 25919
refl 24303
law 25921
subst 25920 10329 51 10412 25922
subst 25912 25913 231 25918 25923
spec 24304 1 24305
subst 25910 24303 231 25924 25925
refl 25887
law 25927
subst 25909 24302 231 25926 25928
subst 25891 25892 25884 25907 25929
spec 15306 231 25873
subst 25883 25887 25884 25930 25931
subst 25883 25884 25696 25885 25932
* 231 193
* 14946 6
= 25935 15304
refl 25934
law 25937
subst 25936 193 231 24762 25938
* 1 6
= 25510 25940
refl 25507
law 25942
subst 25941 193 231 24762 25943
subst 25880 25934 25881 25939 25944
subst 25880 25881 25696 25933 25945
refl 25877
law 25947
subst 25879 25507 25696 25946 25948
* 1 25510
= 25511 25950
refl 25508
law 25952
subst 25951 193 231 24762 25953
subst 25693 25877 25697 25949 25954
subst 25693 25697 25505 25876 25955
refl 25509
law 25957
subst 25692 25508 25505 25956 25958
subst 25514 25674 25515 25691 25959
subst 25514 25515 25506 25673 25960
subst 25513 25509 25506 25961 25958
+ 51 231
+ 51 25694
* 25963 25964
+ 51 14946
+ 51 25698
* 25966 25967
= 25968 1
+ 1 25703
+ 51 25970
+ 25964 25971
+ 5 25705
+ 51 25973
+ 25967 25974
= 25975 1
+ 25694 25971
+ 51 25977
+ 25698 25974
+ 51 25979
= 25980 231
= 25979 1
+ 25490 25971
+ 1 25983
+ 1020 25974
+ 5 25985
= 25986 8
= 25985 1
+ 25490 25970
+ 51 25989
+ 1020 25973
+ 51 25991
= 25992 231
= 25991 1
spec 25727 25703 25728
subst 25994 25721 25503 25732 25995
refl 25990
law 25997
subst 25993 25989 25503 25996 25998
spec 25563 25970 25570
subst 25988 25990 25531 25999 26000
refl 25984
law 26002
subst 25987 25983 25531 26001 26003
spec 25734 25971 25735
subst 25982 25984 25532 26004 26005
subst 25982 25532 25505 25533 26006
refl 25978
law 26008
subst 25981 25977 25505 26007 26009
+ 25967 1
+ 51 25733
= 26011 26012
spec 14950 25694 14951
spec 26013 25971 26014
subst 25976 25978 25506 26010 26015
* 51 25964
* 231 25964
+ 26017 26018
* 51 25967
* 14946 25967
+ 26020 26021
= 26022 1
+ 25964 26018
+ 25967 26021
= 26025 26011
= 26021 1
+ 1 25499
+ 25964 26028
+ 5 25516
+ 25967 26030
= 26031 1
+ 25694 26028
+ 51 26033
+ 25698 26030
+ 51 26035
= 26036 231
= 26035 1
+ 25490 26028
+ 1 26039
+ 1020 26030
+ 5 26041
= 26042 8
spec 25727 25499 25728
refl 26040
law 26045
subst 26043 26039 25703 26044 26046
spec 25734 26028 25735
subst 26038 26040 25970 26047 26048
refl 26034
law 26050
subst 26037 26033 25970 26049 26051
spec 26013 26028 26014
subst 26032 26034 25971 26052 26053
* 1 25964
+ 26017 26055
* 5 25967
+ 26020 26057
= 26058 1
+ 25964 26055
+ 25967 26057
= 26061 26011
= 26057 1
+ 52 25776
+ 12939 25778
= 26065 1
+ 1 25776
+ 5 25778
= 26068 8
refl 26067
law 26070
subst 26069 25776 25499 25785 26071
+ 1 25778
= 26065 26073
refl 26064
law 26075
subst 26074 52 1 12942 26076
subst 26066 26067 26028 26072 26077
spec 22331 25694 22332
subst 26063 26064 26028 26078 26079
refl 26060
law 26081
subst 26062 26055 26028 26080 26082
+ 1 26057
= 26058 26084
= 26020 1
+ 10329 25817
+ 10329 25819
= 26088 1
+ 51 25817
+ 51 25819
= 26091 231
refl 26090
law 26093
subst 26092 25817 25694 25846 26094
= 26088 25850
refl 26087
law 26097
subst 26096 10329 51 10412 26098
subst 26089 26090 25964 26095 26099
spec 24304 25694 24305
subst 26086 26087 25964 26100 26101
refl 26056
law 26103
subst 26085 26017 25964 26102 26104
subst 26059 26060 26029 26083 26105
spec 15306 25964 25873
subst 26027 26056 26029 26106 26107
subst 26027 26029 25971 26054 26108
refl 26024
law 26110
subst 26026 26018 25971 26109 26111
+ 1 26021
= 26022 26113
refl 26019
law 26115
subst 26114 26017 25964 26102 26116
subst 26023 26024 25972 26112 26117
* 25966 1
+ 55 15304
= 26119 26120
spec 15307 231 15308
spec 26121 25964 26122
subst 25969 26019 25972 26118 26123
subst 25969 25972 25506 26016 26124
* 193 1
s 26126
* 25963 26127
* 25966 25496
= 26129 26119
= 25496 1
+ 25694 51
+ 25698 51
= 26133 1
+ 51 25490
+ 1 26135
spec 23658 25490 23660
+ 25490 51
+ 1 26138
+ 1020 51
+ 5 26140
= 26141 8
= 25561 25898
spec 15 25490 3696
spec 26143 51 26144
refl 26139
law 26146
subst 26142 26138 26135 26145 26147
spec 25734 51 25735
subst 26134 26139 26136 26148 26149
subst 26134 26136 25964 26137 26150
s 25694
= 1 26133
+ 25694 0
s 26154
+ 25698 0
s 26156
= 26157 193
add0 25694
law 26159
refl 26155
law 26161
subst 26158 26154 25694 26160 26162
addS 25694 0
law 26164
subst 26134 26155 26152 26163 26165
refl 26132
law 26167
subst 26153 26132 26152 26166 26168
= 25496 193
= 25495 1
* 231 1
* 14946 5
= 26173 1
+ 55 25490
+ 237 1020
= 26176 25898
refl 26175
law 26178
subst 26177 55 1 17072 26179
spec 15306 1 25873
subst 26174 26175 25694 26180 26181
= 25495 64
refl 26126
law 26184
subst 26183 193 231 24762 26185
subst 26171 26172 25694 26182 26186
refl 26127
law 26188
subst 26170 26126 25694 26187 26189
subst 26131 26152 26132 26169 26190
subst 26131 26132 25964 26151 26191
refl 26128
law 26193
subst 26130 26127 25964 26192 26194
* 1 25496
= 25497 26196
s 193
= 9982 1
+ 231 51
+ 14946 51
= 26201 1
+ 51 10439
+ 51 24717
= 26204 231
refl 26203
law 26206
subst 26205 10439 231 24746 26207
spec 14949 51 24741
subst 26202 26203 25963 26208 26209
s 231
= 1 26201
+ 231 0
s 26213
+ 14946 0
s 26215
= 26216 193
add0 231
law 26218
refl 26214
law 26220
subst 26217 26213 231 26219 26221
addS 231 0
law 26223
subst 26202 26214 26211 26222 26224
refl 26200
law 26226
subst 26212 26200 26211 26225 26227
= 9982 193
refl 26198
law 26230
subst 26229 193 231 24762 26231
subst 26199 26211 26200 26228 26232
subst 26199 26200 25963 26210 26233
* 26198 26127
refl 26235
law 26236
subst 26197 26198 25963 26234 26237
subst 25498 26128 25965 26195 26238
subst 25498 25965 25506 26125 26239
subst 25498 25506 25509 25962 26240
subst 25493 193 5 25494 26241
mp 25486 25487 26242
intro 26243
mp 25483 3696 26244
intro 26245
gen 26246
mp 196 25477 26247
intro 26248
dne 26249
intro 26250
gen 26251
mp 1028 25475 26252
intro 26253
spec 12997 1 12998
mp 926 26255 3696
mp 10649 26256 10689
intro 26257
mp 192 10701 26258
intro 26259
gen 26260
mp 1019 26254 26261
intro 26262
imp 1006 89
all 26264
= 20950 17
imp 26266 89
all 26267
imp 26268 89
imp 26269 89
imp 1271 26270
imp 26271 89
imp 26272 89
all 26273
imp 26274 89
* 193 5
spec 996 26276 3696
spec 26275 17 26277
imp 1279 89
all 26279
imp 26280 89
spec 26279 1 3696
imp 20957 1279
* 1056 1
+ 26284 5
= 26285 273
imp 26286 89
all 26287
imp 26288 89
imp 26289 89
imp 6528 26290
imp 26291 89
imp 26292 6537
all 26293
= 999 478
imp 26295 89
all 26296
imp 26297 89
imp 26298 89
imp 340 26299
imp 26300 89
= 478 342
imp 26302 89
all 26303
imp 26304 89
imp 26305 89
imp 340 26306
imp 26307 89
imp 26301 26308
all 26309
all 26310
spec 1010 112 3696
spec 26311 17 26312
spec 26294 5 26313
spec 26283 1 26314
mp 1006 26315 3696
mp 349 26282 26316
intro 26317
mp 26281 3696 26318
intro 26319
gen 26320
mp 26265 26278 26321
intro 26322
dne 26323
gen 26324
gen 26325
gen 26326
mp 1017 26263 26327
intro 26328
mp 1005 3696 21080
intro 26330
dne 26331
mp 340 3696 26332
mp 1003 3696 3696
intro 26334
intro 26335
mp 1005 3696 26336
intro 26337
dne 26338
spec 267 1 3696
= 1 21093
subst 26341 999 127 3696 21101
subst 17940 999 342 21102 26342
mp 343 26340 26343
intro 26344
mp 269 3696 26345
intro 26346
gen 26347
mp 1002 26339 26348
intro 26349
dne 26350
mp 346 26333 26351
intro 26352
intro 26353
gen 26354
gen 26355
gen 26356
gen 26357
mp 1011 26329 26358
intro 26359
= 985 168
imp 26361 89
all 26362
imp 26363 89
imp 26364 89
imp 983 26365
imp 26366 89
imp 26367 89
all 26368
imp 26369 89
imp 995 26370
all 26371
= 7 168
imp 26373 89
all 26374
imp 26375 89
+ 1829 5
= 26377 0
imp 26378 89
all 26379
imp 26380 89
imp 26381 89
imp 26376 26382
imp 26383 89
imp 26384 89
all 26385
imp 26386 89
ind 995
+ 58 0
= 26389 0
imp 26390 89
all 26391
imp 26392 89
imp 26393 89
imp 235 26394
imp 26395 89
spec 26385 0 3696
mp 235 3696 24686
* 193 0
+ 26399 0
= 26400 0
spec 26391 0 3696
* 6 0
+ 26403 0
= 26404 1
mul0 193
law 26406
add0 26399
law 26408
subst 26405 26399 0 26407 26409
mp 26401 26402 26410
intro 26411
mp 26393 26398 26412
intro 26413
mp 26396 26397 26414
intro 26415
mp 26387 26388 26416
+ 1226 5
= 26418 256
imp 26419 89
all 26420
imp 26421 89
imp 26422 89
imp 12487 26423
imp 26424 89
imp 26425 89
all 26426
imp 26427 89
mp 989 3696 3696
intro 26429
intro 26430
mp 991 3696 26431
intro 26432
dne 26433
+ 14073 5
= 26435 411
imp 26436 89
all 26437
imp 26438 89
imp 26439 89
imp 3454 26440
imp 26441 89
imp 26442 89
all 26443
imp 26444 89
= 6 256
imp 26446 89
= 9704 411
imp 26448 89
all 26449
imp 26450 89
+ 1226 168
= 26452 256
imp 26453 89
all 26454
imp 26455 89
imp 26456 89
imp 26451 26457
imp 26458 89
spec 26443 6 3696
imp 24716 89
imp 26461 11536
imp 9748 26462
spec 210 6 3696
spec 26463 256 26464
mp 20378 26465 3696
mp 26447 26466 3696
mp 26451 3696 26467
+ 984 6
= 26469 168
spec 26454 1 3696
+ 1223 168
= 26472 1
s 985
s 21123
= 26475 193
refl 26474
law 26477
subst 26476 985 17 3696 26478
addS 984 5
law 26480
subst 26473 26474 168 26479 26481
mp 26470 26471 26482
intro 26483
mp 26456 26468 26484
intro 26485
mp 26459 26460 26486
intro 26487
mp 26445 3696 26488
intro 26489
+ 1226 0
= 26491 256
imp 26492 89
all 26493
imp 26494 89
imp 26495 89
imp 13938 26496
imp 26497 89
spec 26443 0 3696
spec 235 112 3696
mp 13938 3696 26500
* 256 193
+ 26502 0
= 26503 168
spec 26493 193 3696
+ 21526 0
= 26506 1
+ 984 256
= 21371 1
+ 64 1
+ 64 168
= 26510 26511
= 1 411
= 1 168
refl 6
law 26515
subst 26514 6 256 3696 26516
refl 256
law 26518
subst 26513 256 6 26517 26519
+ 58 6
refl 26521
law 26522
subst 26512 6 256 26520 26523
subst 26509 26469 168 26482 26524
mulS 256 1
law 26526
add0 26502
law 26528
subst 26507 26502 26508 26527 26529
subst 26507 26508 168 26525 26530
mp 26504 26505 26531
intro 26532
mp 26495 26501 26533
intro 26534
mp 26498 26499 26535
intro 26536
mp 26445 3696 26537
intro 26538
mp 26447 26490 26539
intro 26540
dne 26541
mp 26445 3696 26542
intro 26543
gen 26544
mp 988 26434 26545
intro 26546
dne 26547
intro 26548
mp 991 3696 21262
intro 26550
dne 26551
mp 983 26549 26552
mp 26428 3696 26553
intro 26554
gen 26555
mp 994 3696 26556
intro 26557
dne 26558
intro 26559
gen 26560
mp 26372 26417 26561
gen 26562
mp 997 26360 26563
intro 26564
imp 11541 965
imp 926 26566
all 26567
imp 26568 969
imp 26569 89
imp 26570 89
imp 926 26571
imp 26572 89
imp 26573 89
all 26574
imp 26575 89
imp 977 26576
all 26577
imp 10622 965
imp 926 26579
all 26580
imp 26581 200
imp 26582 89
imp 26583 89
imp 926 26584
imp 26585 89
imp 26586 89
all 26587
imp 26588 89
ind 977
= 59 168
imp 26591 89
all 26592
imp 26593 89
imp 10622 26594
imp 926 26595
all 26596
imp 102 89
imp 26597 26598
imp 26599 89
imp 26600 89
imp 235 26601
imp 26602 89
spec 26587 193 3696
= 231 0
imp 26605 89
all 26606
imp 26607 89
spec 181 0 3696
imp 108 926
imp 922 26610
all 26611
spec 125 51 3696
spec 26612 1 26613
spec 26611 0 26614
mp 926 26615 3696
mp 10622 26616 3696
mp 26608 26609 26617
intro 26618
dne 26619
intro 26620
intro 26621
gen 26622
mp 26597 3696 26623
mp 102 26624 20932
intro 26625
mp 26600 26398 26626
intro 26627
mp 26603 26604 26628
intro 26629
mp 26589 26590 26630
= 8 411
imp 26632 89
all 26633
imp 26634 89
imp 26635 965
imp 926 26636
all 26637
imp 1290 89
imp 26638 26639
imp 26640 89
imp 26641 89
imp 926 26642
imp 26643 89
imp 26644 89
all 26645
imp 26646 89
* 5 168
= 231 26648
imp 26649 89
all 26650
imp 26651 89
* 17 256
= 59 26653
imp 26654 89
all 26655
imp 26656 89
imp 11541 26657
imp 926 26658
all 26659
= 113 26648
imp 26661 89
all 26662
imp 26663 89
imp 26664 89
imp 26660 26665
imp 26666 89
imp 26667 89
imp 26652 26668
imp 26669 89
spec 26645 25940 3696
= 231 168
imp 26672 89
all 26673
imp 26674 89
spec 933 1 3696
spec 932 6 26676
mp 926 26677 3696
spec 235 5 3696
mp 26675 26678 26679
mp 26652 3696 26680
imp 26514 89
= 70 112
imp 26683 89
all 26684
imp 26685 89
= 70 148
imp 26687 89
all 26688
imp 26689 89
imp 26686 26690
spec 946 1 3696
spec 945 5 26692
spec 26691 168 26693
imp 1043 1091
imp 926 26695
spec 26696 1 3696
mp 926 26697 3696
spec 948 17 7408
spec 209 168 7406
mp 11541 26700 3696
mp 26682 26701 3696
mp 983 26699 26702
mp 961 26698 26703
mp 965 26694 26704
mp 26657 3696 26705
intro 26706
= 64 26648
spec 26655 5 3696
= 9322 26653
subst 7456 1 168 3696 7458
* 1 256
= 984 26712
spec 66 168 3696
spec 26713 5 26714
subst 26710 168 1 26711 26715
mp 26708 26709 26716
intro 26717
mp 26657 3696 26718
intro 26719
mp 26682 26707 26720
intro 26721
dne 26722
intro 26723
intro 26724
gen 26725
mp 26660 3696 26726
= 8 26648
imp 26728 89
all 26729
imp 26730 89
spec 20168 1 20169
spec 21766 25940 26732
mp 121 26733 3696
spec 956 1 3696
spec 955 6 26735
mp 26675 26736 26679
mp 26731 26734 26737
mp 26664 26727 26738
intro 26739
mp 26667 26681 26740
intro 26741
mp 26670 26671 26742
intro 26743
intro 26744
mp 121 3696 3696
intro 26746
intro 26747
mp 970 3696 26748
intro 26749
dne 26750
mp 121 26745 26751
intro 26752
mp 968 3696 3696
intro 26754
intro 26755
mp 970 3696 26756
intro 26757
dne 26758
mp 968 26753 26759
intro 26760
mp 971 3696 3696
intro 26762
intro 26763
mp 973 3696 26764
intro 26765
dne 26766
mp 971 26761 26767
intro 26768
mp 973 3696 20339
intro 26770
dne 26771
mp 926 26769 26772
intro 26773
mp 974 26774 3696
mp 26647 3696 26775
intro 26776
gen 26777
mp 976 3696 26778
intro 26779
dne 26780
intro 26781
gen 26782
mp 26578 26631 26783
gen 26784
mp 979 26565 26785
intro 26786
+ 22271 1
= 26788 69
imp 26789 89
all 26790
imp 26791 89
= 25 22271
imp 26793 89
all 26794
imp 26795 89
= 113 23042
imp 26797 89
all 26798
imp 26799 89
+ 23042 1
= 26801 5
imp 26802 89
all 26803
imp 26804 89
imp 26805 121
imp 26800 26806
spec 21767 12939 21768
spec 26807 59 26808
= 5 12939
spec 21619 12939 21620
= 1 22271
refl 12939
law 26813
subst 26812 12939 5 22289 26814
mp 26810 26811 26815
mp 26796 26809 26816
= 26801 148
imp 26818 89
all 26819
imp 26820 89
imp 926 26821
imp 12223 26822
= 147 23053
imp 26824 89
all 26825
imp 26826 89
imp 108 26827
imp 12279 26828
all 26829
+ 13100 1
= 26831 148
imp 26832 89
all 26833
imp 26834 89
imp 108 26835
imp 8236 26836
all 26837
all 26838
spec 157 5 3696
spec 26839 5 26840
spec 26830 51 26841
spec 26823 1 26842
mp 12659 26843 20372
mp 926 26844 3696
mp 26792 26817 26845
intro 26846
gen 26847
gen 26848
mp 957 26787 26849
intro 26850
+ 24719 1
= 26852 24717
imp 26853 89
all 26854
imp 26855 89
= 15378 18
imp 26857 89
all 26858
imp 26859 89
imp 26860 21764
all 26861
spec 166 5 3696
spec 26862 1 26863
spec 164 51 26864
= 169 24717
imp 26866 89
all 26867
imp 26868 89
= 26852 168
imp 26870 89
all 26871
imp 26872 89
+ 23186 1
= 26874 256
imp 26875 89
all 26876
imp 26877 89
= 26874 5
imp 26879 89
all 26880
imp 26881 89
imp 9748 26882
imp 26878 26883
+ 22426 1
= 26885 17
imp 26886 89
all 26887
imp 26888 89
= 26885 5
imp 26890 89
all 26891
imp 26892 89
imp 108 26893
imp 26889 26894
all 26895
spec 125 24717 3696
spec 26896 6 26897
spec 26884 10439 26898
= 24717 6
imp 24721 26882
spec 110 24717 3696
spec 26901 6 26902
subst 26514 6 14946 24734 26516
subst 24721 14946 6 26904 24718
mp 26900 26903 26905
mp 26873 26899 26906
= 7 24717
imp 26908 89
all 26909
imp 26910 89
= 449 168
imp 26912 89
all 26913
imp 26914 89
imp 186 9748
imp 26915 26916
spec 10476 193 10477
spec 26917 10439 26918
mp 173 26919 3696
= 193 10439
imp 24744 186
spec 110 193 3696
spec 26922 10439 26923
subst 24747 10439 231 24746 24760
subst 24744 231 10439 26925 24762
mp 26921 26924 26926
mp 26911 26920 26927
mp 26869 26907 26928
mp 26856 26865 26929
intro 26930
gen 26931
gen 26932
mp 950 26851 26933
intro 26934
= 16374 689
imp 26936 89
all 26937
imp 26938 89
* 112 64
= 26940 69
spec 26937 64 3696
* 127 13095
= 26943 1
* 935 5
* 23053 17
= 26946 9322
refl 26945
law 26948
subst 26947 935 17 3696 26949
= 1 26946
spec 16359 1 16360
spec 23088 5 26952
subst 26951 26945 26940 26953 26949
subst 26944 26945 69 26950 26954
mp 26941 26942 26955
intro 26956
mp 26939 3696 26957
intro 26958
gen 26959
mp 938 3696 26960
intro 26961
dne 26962
intro 26963
gen 26964
gen 26965
gen 26966
mp 947 26935 26967
intro 26968
+ 10329 1
= 26970 69
imp 26971 89
all 26972
imp 26973 89
= 231 10329
imp 26975 89
all 26976
imp 26977 89
= 26970 5
imp 26979 89
all 26980
imp 26981 89
imp 26982 926
imp 26978 26983
spec 26612 10329 26613
spec 26984 59 26985
= 51 10329
= 51 1
imp 26988 926
spec 110 51 3696
spec 26989 10329 26990
= 1 10329
refl 10329
law 26993
subst 26992 10329 51 10412 26994
mp 26987 26991 26995
mp 26978 26986 26996
= 26970 148
imp 26998 89
all 26999
imp 27000 89
imp 926 27001
imp 1153 27002
= 21820 23053
imp 27004 89
all 27005
imp 27006 89
imp 108 27007
imp 1039 27008
all 27009
spec 21835 5 21836
spec 27010 51 27011
spec 27003 1 27012
mp 922 27013 3696
mp 926 27014 3696
mp 26974 26997 27015
intro 27016
intro 27017
gen 27018
gen 27019
mp 934 26969 27020
intro 27021
= 51 361
imp 27023 89
all 27024
imp 27025 89
imp 27026 89
imp 359 27027
imp 27028 89
imp 10299 27029
imp 903 27030
all 27031
all 27032
imp 27033 10319
imp 27034 89
imp 27035 89
imp 10292 27036
imp 27037 89
imp 27038 89
all 27039
imp 27040 89
spec 916 51 3696
= 352 10363
imp 27043 89
all 27044
imp 27045 89
+ 10368 350
= 51 27047
imp 27048 89
all 27049
imp 27050 89
imp 27051 89
imp 27046 27052
imp 27053 89
imp 10358 27054
imp 903 27055
all 27056
all 27057
imp 27058 10381
imp 27059 89
imp 27060 89
imp 10343 27061
imp 27062 89
spec 27039 51 3696
mp 27058 3696 10489
mp 10343 27065 10457
intro 27066
mp 27060 10458 27067
intro 27068
mp 27063 27064 27069
intro 27070
mp 27041 27042 27071
intro 27072
mp 918 27022 27073
intro 27074
mp 793 3696 8219
spec 10476 1 10477
spec 23795 5 27077
mp 186 27078 3696
mp 204 27079 3696
mp 10462 10463 27080
intro 27081
dne 27082
intro 27083
mp 893 27076 27084
intro 27085
intro 27086
gen 27087
gen 27088
mp 899 27075 27089
intro 27090
imp 2140 778
imp 132 191
imp 27093 89
imp 27092 27094
imp 27095 89
imp 27096 89
all 27097
imp 27098 89
spec 27097 1 3696
intro 3696
mp 782 3696 27101
mp 117 3696 3696
intro 27103
dne 27104
intro 27105
mp 783 27102 27106
intro 27107
mp 786 27100 27108
intro 27109
mp 27099 3696 27110
intro 27111
gen 27112
mp 203 21617 27113
intro 27114
dne 27115
mp 789 3696 27116
intro 27117
= 10421 5
imp 204 27119
imp 108 792
imp 27121 89
imp 27120 27122
imp 27123 89
spec 787 0 3696
= 12687 1
spec 214 1 3696
spec 213 5 27127
mp 204 27128 3696
mp 108 27129 3696
subst 27126 1 5 27130 24752
intro 27131
mp 27120 3696 27132
mp 27121 27133 8219
intro 27134
mp 27124 27125 27135
intro 27136
mp 789 3696 27137
intro 27138
mp 200 27118 27139
intro 27140
dne 27141
gen 27142
gen 27143
mp 791 27091 27144
intro 27145
= 0 244
imp 27147 89
all 27148
imp 27149 89
imp 27150 89
imp 242 27151
imp 27152 89
= 0 265
imp 27154 89
all 27155
imp 27156 89
imp 27157 89
imp 262 27158
imp 27159 89
= 4992 478
imp 27161 89
all 27162
imp 27163 89
imp 625 4233
all 27165
all 27166
imp 27167 661
imp 27168 89
imp 27169 89
imp 329 27170
imp 27171 89
imp 27172 89
all 27173
imp 27174 89
imp 27175 89
all 27176
imp 27177 89
imp 27178 4265
imp 27179 89
imp 27180 89
imp 621 27181
imp 27182 89
imp 27183 89
imp 4217 27184
imp 27185 89
imp 27186 89
imp 4137 27187
imp 27188 89
imp 27189 89
all 27190
imp 27191 89
imp 27192 89
all 27193
imp 27194 89
imp 27195 89
all 27196
imp 27197 89
imp 27198 89
all 27199
imp 27200 89
imp 27201 89
all 27202
imp 27203 89
imp 27164 27204
imp 27164 89
imp 27206 191
imp 27207 89
imp 27205 27208
imp 27209 89
= 0 739
imp 27211 89
all 27212
imp 27213 89
imp 27214 89
imp 737 27215
imp 27216 89
imp 27217 89
imp 27210 27218
imp 27219 89
imp 27220 89
imp 27160 27221
imp 27222 89
imp 27223 89
all 27224
imp 27225 89
imp 27226 89
all 27227
imp 27228 89
imp 255 27229
all 27230
imp 27231 89
imp 27153 27232
imp 27233 89
imp 27234 89
imp 27153 27235
imp 27236 89
imp 27237 89
all 27238
imp 27239 89
spec 770 0 3696
* 51 0
s 27242
= 231 27243
imp 27244 89
all 27245
imp 27246 89
* 1 27243
+ 27248 0
= 0 27249
imp 27250 89
all 27251
imp 27252 89
imp 27253 89
imp 27247 27254
imp 27255 89
* 256 0
s 27257
= 169 27258
imp 27259 89
all 27260
imp 27261 89
* 1 27258
+ 27263 17
= 0 27264
imp 27265 89
all 27266
imp 27267 89
imp 27268 89
imp 27262 27269
imp 27270 89
* 731 0
s 27272
= 730 27273
imp 27274 89
all 27275
imp 27276 89
* 1 27273
+ 27278 18
= 0 27279
imp 27280 89
all 27281
imp 27282 89
imp 27283 89
imp 27277 27284
imp 27285 89
imp 27286 89
imp 3180 27287
imp 27288 89
imp 27289 89
imp 27271 27290
imp 27291 89
imp 27292 89
all 27293
imp 27294 89
imp 27295 89
all 27296
imp 27297 89
imp 255 27298
all 27299
imp 27300 89
imp 27256 27301
imp 27302 89
imp 27303 89
imp 27256 27304
imp 27305 89
spec 27238 0 3696
spec 235 27242 3696
mp 27247 3696 27308
* 0 27243
+ 27310 0
= 0 27311
spec 27251 0 3696
= 1 27311
= 27311 1
+ 0 0
= 27311 10421
= 27310 1
* 0 51
spec 49 51 3696
= 27310 48
= 27243 193
mul0 51
law 27323
refl 27243
law 27325
subst 27322 27242 0 27324 27326
refl 27310
law 27328
subst 27321 27243 51 27327 27329
subst 27318 27319 0 27320 27330
refl 27311
law 27332
subst 27317 27310 0 27331 27333
subst 27315 27316 0 12593 27334
subst 27314 27311 0 27335 27333
mp 27312 27313 27336
intro 27337
mp 27253 27309 27338
intro 27339
mp 27256 3696 27340
mp 27300 27341 23806
intro 27342
mp 27303 27341 27343
intro 27344
mp 27306 27307 27345
intro 27346
mp 27240 27241 27347
intro 27348
gen 27349
gen 27350
gen 27351
gen 27352
gen 27353
mp 777 27146 27354
intro 27355
imp 97 235
spec 175 0 3696
spec 27357 1 27358
mp 97 27359 10655
gen 27360
mp 236 27356 27361
intro 27362
imp 117 89
= 221 220
* 112 193
= 220 27366
imp 27367 11582
imp 2140 27368
= 27366 221
= 112 5
imp 27370 27371
imp 21764 27372
all 27373
spec 226 5 3696
spec 27374 17 27375
spec 27369 1 27376
imp 26639 1043
spec 206 17 3696
spec 27378 5 27379
mp 27364 27380 3696
mp 781 27377 27381
* 112 6
= 1 27383
refl 220
law 27385
subst 27384 220 221 3696 27386
mp 27365 27382 27387
subst 9998 5 17 27388 10000
mp 37 3696 27389
intro 27390
= 27366 220
imp 27392 11580
imp 132 27393
* 127 193
= 27395 221
= 127 5
imp 27396 27397
imp 20165 27398
all 27399
spec 226 17 3696
spec 27400 5 27401
spec 27394 1 27402
mp 117 27403 3696
mp 222 27404 3696
mp 37 3696 27405
intro 27406
mp 27364 27391 27407
intro 27408
dne 27409
intro 27410
gen 27411
gen 27412
gen 27413
mp 230 27363 27414
intro 27415
= 25940 0
= 127 128
= 1 12766
refl 12697
law 27420
subst 27419 12697 112 23193 27421
subst 27418 0 1 10689 27422
subst 13086 113 17 3696 27423
intro 27424
= 26510 0
= 16627 0
imp 27427 191
spec 218 64 3696
spec 27428 1 27429
+ 13095 5
= 27431 1
= 1 26648
mulS 1 5
law 27434
refl 25940
law 27436
subst 27433 25940 26510 27435 27437
subst 27432 25940 0 3696 27438
mp 27426 27430 27439
mp 191 27425 27440
intro 27441
+ 27383 25940
+ 27383 0
= 27443 27444
+ 1 26648
= 27446 10421
= 26648 0
imp 27447 27448
+ 1 26653
= 27450 13
= 26653 5
imp 27451 27452
all 27453
spec 46 25940 3696
spec 27454 0 27455
spec 27449 27383 27456
* 127 168
+ 27458 26648
= 27459 1
* 113 6
* 15377 168
= 27462 1
* 17 6
* 112 168
= 27465 1
+ 27458 0
= 1 27467
add0 27383
law 27469
refl 27444
law 27471
subst 27468 27444 27383 27470 27472
= 1 27458
refl 27383
law 27475
subst 27474 27383 27464 3696 27476
subst 27466 27383 27444 27473 27477
* 1 168
= 27462 27479
refl 27461
law 27481
subst 27480 113 17 3696 27482
subst 27463 27464 27444 27478 27483
+ 10359 112
+ 64 27485
+ 1 27486
= 1 27462
* 20175 14946
+ 5 127
* 27490 24701
= 27491 1
+ 1 64
+ 27493 27485
+ 24974 1
+ 5 16627
= 27495 27496
spec 22 64 22218
spec 27497 27485 27498
* 1 14946
* 112 14946
+ 27500 27501
* 5 24701
* 127 24701
+ 27503 27504
= 27505 1
+ 27493 27501
+ 24974 27504
= 27508 27495
= 27504 1
+ 112 10359
spec 22644 10359 22645
+ 23042 148
* 127 51
+ 27514 146
= 27515 1
+ 112 148
+ 127 146
= 27518 128
refl 27517
law 27520
subst 27519 148 10359 23563 27521
= 27515 25284
spec 53 112 3696
refl 27513
law 27525
subst 27523 23042 112 27524 27526
subst 27516 27517 27511 27522 27527
* 127 231
+ 27514 16374
= 27529 27530
spec 25052 51 25053
spec 27531 5 27532
subst 27510 27513 27511 27528 27533
subst 27510 27511 27485 27512 27534
refl 27507
law 27536
subst 27509 27501 27485 27535 27537
+ 1 27504
= 27505 27539
= 27503 1
+ 52 64
+ 12939 13095
+ 1 13095
= 27543 27544
refl 27542
law 27546
subst 27545 52 1 12942 27547
spec 22331 5 22332
subst 27541 27542 27493 27548 27549
refl 27502
law 27551
subst 27540 27500 27493 27550 27552
subst 27506 27507 27494 27538 27553
* 27490 1
+ 59 16374
= 27555 27556
spec 79 112 22342
spec 27557 14946 27558
subst 27492 27502 27494 27554 27559
subst 27492 27494 27487 27499 27560
* 20175 6
* 27490 168
= 27563 27555
refl 27562
law 27565
subst 27564 6 14946 24734 27566
spec 22644 1 22645
subst 27480 113 20175 27568 27482
subst 27463 27562 27489 27567 27569
subst 27463 27489 27487 27561 27570
subst 27488 27461 27487 27571 27482
+ 27485 27493
+ 9542 127
+ 27574 24974
= 27575 1
+ 64 112
+ 1 27577
+ 10359 27578
+ 13095 127
+ 5 27580
+ 9542 27581
= 27582 1
+ 10359 27577
+ 1 27584
+ 9542 27580
+ 5 27586
= 27587 8
+ 9542 16627
+ 13095 24162
= 27589 27590
spec 25176 64 25177
spec 27591 112 27592
refl 27585
law 27594
subst 27588 27584 27486 27593 27595
spec 25176 1 25177
spec 24164 27577 27597
subst 27583 27585 27487 27596 27598
+ 112 27493
+ 10359 27600
+ 127 24974
+ 9542 27602
= 27603 24162
= 27602 1
+ 112 64
+ 1 27606
+ 127 13095
+ 5 27608
= 27609 8
spec 22644 64 22645
refl 27607
law 27612
subst 27610 27606 27577 27611 27613
spec 22665 64 22666
subst 27605 27607 27578 27614 27615
refl 27601
law 27617
subst 27604 27600 27578 27616 27618
+ 27574 1
+ 9542 128
= 27620 27621
+ 2476 5
+ 27623 1
= 27624 25172
all 27625
spec 23 10359 3696
spec 27626 112 27627
spec 27622 27493 27628
subst 27576 27601 27579 27619 27629
subst 27576 27579 27487 27599 27630
+ 27485 25940
+ 27574 26648
= 27633 27620
= 26648 1
= 26648 59
subst 27636 6 14946 24734 27437
subst 27635 27500 27493 27550 27637
refl 27632
law 27639
subst 27634 25940 27493 27638 27640
= 27459 27446
= 27458 1
= 27458 16374
subst 27644 6 14946 24734 27476
subst 27643 27501 27485 27535 27645
refl 27443
law 27647
subst 27642 27383 27485 27646 27648
subst 27460 27632 27573 27641 27649
subst 27460 27573 27487 27631 27650
subst 27460 27487 27461 27572 27651
subst 27460 27461 27444 27484 27652
mp 27445 27457 27653
mp 27417 27442 27654
mp 11580 3696 27655
intro 27656
gen 27657
mp 116 3696 27658
intro 27659
dne 27660
intro 27661
intro 27662
gen 27663
gen 27664
gen 27665
mp 227 27416 27666
intro 27667
+ 5 193
= 27669 0
= 193 0
imp 27670 27671
imp 217 27672
all 27673
= 10421 0
imp 27675 792
ind 217
mp 27676 27677 8219
= 9 0
nz 8
law 27680
= 729 1
+ 17 6
= 1 27683
addS 5 1
law 27685
refl 27669
law 27687
subst 27684 27669 9 27686 27688
subst 27682 27669 0 3696 27689
mp 27679 27681 27690
intro 27691
dne 27692
intro 27693
intro 27694
gen 27695
mp 27674 27678 27696
gen 27697
mp 219 27668 27698
intro 27699
spec 9963 1 9964
mp 108 27701 3696
mp 187 27702 3696
mp 186 27078 27703
mp 204 27704 3696
mp 10462 10463 27705
intro 27706
dne 27707
intro 27708
intro 27709
gen 27710
gen 27711
mp 215 27700 27712
intro 27713
spec 2133 1 3696
= 11682 1
= 1 133
refl 135
law 27718
subst 27717 135 17 3696 27719
subst 11603 17 135 27720 11605
= 11682 128
+ 51 20175
+ 112 193
+ 127 6
= 1 27725
= 27725 1
+ 112 231
+ 127 14946
= 27729 1
+ 51 113
+ 51 15377
= 27732 231
refl 27731
law 27734
subst 27733 113 20175 27568 27735
+ 127 231
+ 51 128
= 27737 27738
spec 22656 51 22657
spec 27739 1 27740
subst 27730 27731 27723 27736 27741
= 27725 128
refl 27724
law 27744
subst 27743 193 231 24762 27745
subst 27727 27728 27723 27742 27746
subst 27726 27724 27723 27747 27745
+ 22997 1
+ 22404 5
= 27750 1
+ 22404 1
= 27752 27738
spec 14950 112 14951
spec 27753 1 27754
subst 27751 27731 27723 27736 27755
= 11682 13
refl 449
law 27758
subst 27757 256 22997 23203 27759
subst 27716 27749 27723 27756 27760
subst 27716 27723 27724 27748 27761
subst 27722 193 5 25494 27762
subst 27716 135 17 27721 27763
mp 2098 27715 27764
intro 27765
mp 2135 3696 27766
intro 27767
gen 27768
mp 196 10702 27769
intro 27770
dne 27771
mp 2101 3696 27772
intro 27773
= 112 113
= 1 12697
refl 12689
law 27777
subst 27776 12689 17 25122 27778
subst 27775 0 1 10689 27779
subst 11584 25 5 3696 27780
mp 37 3696 27781
intro 27782
dne 27783
mp 2101 3696 27784
intro 27785
mp 192 27774 27786
intro 27787
dne 27788
mp 2101 3696 27789
intro 27790
gen 27791
mp 107 3696 27792
intro 27793
dne 27794
intro 27795
intro 27796
gen 27797
gen 27798
mp 211 27714 27799
intro 27800
imp 1740 11482
all 27802
imp 206 27803
all 27804
imp 97 89
imp 27806 10622
all 27807
ind 206
mp 97 3696 10655
intro 27810
dne 27811
intro 27812
gen 27813
mp 27808 27809 27814
spec 175 1 3696
spec 174 17 27816
spec 27378 1 3696
= 412 6
imp 27819 89
all 27820
imp 27821 89
imp 1290 27822
spec 175 17 3696
spec 27823 1 27824
mp 121 27825 3696
subst 7337 193 5 25494 27826
mp 2101 3696 27827
intro 27828
mp 969 27818 27829
mp 961 27817 27830
subst 26635 193 5 25494 27831
mp 10510 3696 27832
intro 27833
gen 27834
mp 196 10702 27835
intro 27836
dne 27837
mp 11482 3696 27838
intro 27839
spec 97 6 3696
subst 11541 0 1 10689 27841
mp 11482 3696 27842
intro 27843
mp 192 27840 27844
intro 27845
dne 27846
intro 27847
gen 27848
intro 27849
gen 27850
mp 27805 27815 27851
mp 207 27801 27852
intro 27853
imp 27671 89
= 6 193
imp 27856 89
all 27857
imp 27858 89
imp 27855 27859
imp 198 27860
all 27861
imp 792 89
= 0 193
imp 27864 89
all 27865
imp 27866 89
imp 27863 27867
ind 198
mp 792 3696 8218
intro 27870
dne 27871
intro 27872
mp 27868 27869 27873
= 193 193
spec 27857 1 3696
refl 193
law 27877
mp 27875 27876 27878
intro 27879
intro 27880
intro 27881
gen 27882
mp 27862 27874 27883
mp 199 27854 27884
intro 27885
spec 110 1 3696
spec 109 5 27887
subst 9998 5 1 3696 10000
mp 7456 27888 27889
mp 204 27079 27890
mp 10462 10463 27891
intro 27892
intro 27893
gen 27894
gen 27895
mp 190 27886 27896
intro 27897
nz 1
law 27899
= 27669 12687
+ 1 6
= 27902 10421
= 6 0
imp 27903 27904
+ 1 168
= 27906 13
= 168 5
imp 27907 27908
all 27909
spec 46 193 3696
spec 27910 0 27911
spec 27905 5 27912
= 27683 1
= 1 12689
refl 12687
law 27916
subst 27915 12687 5 12934 27917
subst 24700 5 12687 27918 3696
+ 17 14946
= 27920 1
+ 17 231
= 27922 24710
spec 22499 51 22500
spec 27923 1 27924
subst 27921 14948 24697 24708 27925
= 27683 25
subst 27927 193 231 24762 27688
subst 27914 23657 24697 27926 27928
subst 27914 24697 7 24739 27929
subst 27914 7 12687 27919 27930
mp 27901 27913 27931
mp 27671 27900 27932
mp 89 3696 27933
intro 27934
gen 27935
mp 179 3696 27936
intro 27937
dne 27938
intro 27939
gen 27940
mp 182 27898 27941
intro 27942
spec 26913 1 3696
+ 256 5
= 27945 193
= 1 135
refl 25
law 27948
subst 27947 25 5 3696 27949
subst 9998 5 25 27950 10000
= 27945 1
+ 51 42
s 25
= 1 7220
= 7220 1
+ 42 51
+ 5 112
+ 27958 51
= 27959 1
+ 1 24701
spec 23658 17 23660
+ 1 24719
+ 5 23186
= 27964 8
refl 27963
law 27966
subst 27965 24719 24701 25117 27967
+ 27958 1
= 27969 22497
spec 22 17 22218
spec 27970 51 27971
subst 27960 27963 27961 27968 27972
subst 27960 27961 27953 27962 27973
s 42
= 1 27959
+ 42 0
s 27977
+ 27958 0
s 27979
= 27980 193
add0 42
law 27982
refl 27978
law 27984
subst 27981 27977 42 27983 27985
addS 42 0
law 27987
subst 27960 27978 27975 27986 27988
refl 27957
law 27990
subst 27976 27957 27975 27989 27991
= 7220 193
spec 20176 1 20177
refl 27954
law 27995
subst 27993 25 42 27994 27996
subst 27956 27975 27957 27992 27997
subst 27956 27957 27953 27974 27998
subst 27955 27954 27953 27999 27996
+ 22997 5
= 28001 1
+ 51 135
= 28003 231
refl 24710
law 28005
subst 28004 25 42 27994 28006
= 27749 27731
spec 14950 17 14951
spec 28008 1 28009
subst 28002 24710 27953 28007 28010
= 27945 13
refl 169
law 28013
subst 28012 168 24701 25132 28014
subst 27952 24709 27953 28011 28015
subst 27952 27953 27954 28000 28016
subst 27946 25 5 27951 28017
mp 170 27944 28018
intro 28019
mp 26915 3696 28020
intro 28021
gen 28022
mp 107 3696 28023
intro 28024
dne 28025
intro 28026
gen 28027
gen 28028
mp 176 27943 28029
intro 28030
spec 130 1 3696
+ 113 5
= 28033 18
= 15378 113
= 15377 112
imp 28035 28036
= 19871 8
= 4116 5
imp 28038 28039
all 28040
spec 40 113 3696
spec 28041 17 28042
spec 28037 5 28043
+ 15377 17
= 28045 1
+ 1 27958
+ 133 5
= 1 28048
= 28048 1
+ 17 127
+ 28051 5
= 28052 1
+ 5 20175
spec 32 112 22515
+ 17 15377
= 28056 25
refl 22497
law 28058
subst 28057 113 20175 27568 28059
+ 28051 1
+ 17 128
= 28061 28062
spec 22177 112 22178
spec 28063 1 28064
subst 28053 22497 28054 28060 28065
subst 28053 28054 28047 28055 28066
= 28048 13
spec 22644 5 22645
refl 159
law 28070
subst 28068 135 27958 28069 28071
subst 28050 27969 28047 28067 28072
subst 28049 159 28047 28073 28071
+ 20175 5
+ 27490 17
= 28076 1
+ 1 135
+ 5 133
= 28079 8
refl 28078
law 28081
subst 28080 135 27958 28069 28082
+ 27490 1
= 28084 22664
spec 22 112 22218
spec 28085 5 28086
subst 28077 28078 28047 28083 28087
= 28045 42
refl 28033
law 28090
subst 28089 113 20175 27568 28091
subst 28046 28075 28047 28088 28092
subst 28046 28047 159 28074 28093
subst 28046 159 18 3696 28094
mp 28034 28044 28095
mp 114 28032 28096
intro 28097
mp 132 3696 28098
intro 28099
gen 28100
mp 162 3696 28101
intro 28102
dne 28103
intro 28104
gen 28105
gen 28106
gen 28107
mp 167 28031 28108
intro 28109
+ 16363 1
= 28111 146
imp 28112 89
all 28113
imp 28114 89
+ 16365 1
= 28116 16363
imp 28117 89
all 28118
imp 28119 89
+ 10359 16374
+ 16363 28121
= 28122 146
spec 28118 28121 3696
+ 9542 64
+ 16365 28125
= 28126 13127
= 1 22075
refl 1135
law 28129
subst 28128 1135 127 3696 28130
subst 17891 127 1135 28131 18027
* 22075 5
+ 9542 28133
+ 16365 28134
* 22075 1
= 28135 28136
= 1 15377
refl 113
law 28139
subst 28138 113 17 3696 28140
subst 11603 17 113 28141 11605
= 28135 1
+ 10359 2476
+ 16403 28144
+ 64 28145
* 1135 113
* 22075 15377
= 1 28148
= 28148 1
+ 5 263
* 28151 20175
+ 17 273
* 28153 27490
= 28154 1
+ 64 10359
+ 16403 2476
+ 28156 28157
+ 13095 9542
+ 9245 9446
+ 28159 28160
= 28161 1
+ 10359 28157
+ 64 28163
+ 9542 28160
+ 13095 28165
= 28166 16627
+ 9542 22149
+ 9245 24162
= 28168 28169
spec 25176 16403 25177
spec 28170 2476 28171
refl 28164
law 28173
subst 28167 28163 28145 28172 28174
+ 28159 1
= 28176 27590
spec 17535 10359 17536
spec 28177 28157 28178
subst 28162 28164 28146 28175 28179
* 5 20175
* 263 20175
+ 28181 28182
* 17 27490
* 273 27490
+ 28184 28185
= 28186 1
+ 28156 28182
+ 28159 28185
= 28189 28176
= 28185 1
+ 16411 16363
+ 13791 16365
= 28193 1
+ 16403 16363
+ 9245 16365
= 28196 22149
refl 28195
law 28198
subst 28197 16363 2476 16368 28199
+ 1 16365
= 28193 28201
refl 28192
law 28203
subst 28202 16411 16403 16416 28204
subst 28194 28195 28157 28200 28205
* 273 8
+ 13791 13078
= 28207 28208
spec 16491 1 16492
spec 28209 112 28210
subst 28191 28192 28157 28206 28211
refl 28188
law 28213
subst 28190 28182 28157 28212 28214
+ 1 28185
= 28186 28216
= 28184 1
+ 59 10359
+ 69 9542
= 28220 24996
refl 28219
law 28222
subst 28221 59 64 16639 28223
spec 72 112 17056
subst 28218 28219 28156 28224 28225
refl 28183
law 28227
subst 28217 28181 28156 28226 28228
subst 28187 28188 28158 28215 28229
* 28153 1
+ 70 13078
= 28231 28232
spec 16673 263 16674
spec 28233 20175 28234
subst 28155 28183 28158 28230 28235
subst 28155 28158 28146 28180 28236
* 28151 113
* 28153 15377
= 28239 28231
refl 28238
law 28241
subst 28240 113 20175 27568 28242
* 1 15377
= 28148 28244
spec 15051 5 15052
refl 28147
law 28247
subst 28245 1135 28151 28246 28248
subst 28150 28238 28152 28243 28249
subst 28150 28152 28146 28237 28250
subst 28149 28147 28146 28251 28248
+ 16403 10359
+ 64 28253
+ 2476 28254
+ 9245 9542
+ 13095 28256
+ 9446 28257
= 28258 1
+ 2476 28253
+ 64 28260
+ 9446 28256
+ 13095 28262
= 28263 16627
= 28262 1
+ 2476 10359
+ 16403 28266
+ 9446 9542
+ 9245 28268
= 28269 22149
+ 9446 1
+ 1 9446
= 28271 28272
spec 15 2476 3696
spec 28273 10359 28274
refl 28267
law 28276
subst 28270 28266 28144 28275 28277
+ 9446 22149
+ 9245 28271
= 28279 28280
+ 9480 8
+ 9480 1
+ 5 28283
= 28282 28284
all 28285
spec 34 2476 3696
spec 28286 16403 28287
spec 28281 10359 28288
subst 28265 28267 28145 28278 28289
refl 28261
law 28291
subst 28264 28260 28145 28290 28292
+ 9446 16627
+ 13095 28271
= 28294 28295
spec 28286 64 28287
spec 28296 28253 28297
subst 28259 28261 28146 28293 28298
* 1135 1
+ 10359 28300
+ 2476 28301
+ 9446 28134
= 28303 28271
= 28134 1
+ 64 16403
+ 10359 28306
+ 13095 9245
+ 9542 28308
= 28309 1
+ 10359 16403
+ 64 28311
+ 9542 9245
+ 13095 28313
= 28314 16627
spec 24997 16403 24998
refl 28312
law 28317
subst 28315 28311 28253 28316 28318
spec 27591 16403 27592
subst 28310 28312 28254 28319 28320
= 28134 24162
= 28133 1
* 28151 1
* 28153 5
= 28325 1
+ 59 16411
+ 69 13791
= 28328 1
+ 64 16411
+ 13095 13791
= 28331 16627
refl 28330
law 28333
subst 28332 16411 16403 16416 28334
= 28328 17070
refl 28327
law 28337
subst 28336 59 64 16639 28338
subst 28329 28330 28306 28335 28339
spec 28233 1 28234
subst 28326 28327 28306 28340 28341
= 28133 64
refl 28300
law 28344
subst 28343 1135 28151 28246 28345
subst 28323 28324 28306 28342 28346
refl 28301
law 28348
subst 28322 28300 28306 28347 28349
subst 28305 28307 28254 28321 28350
refl 28302
law 28352
subst 28304 28301 28254 28351 28353
+ 1 28134
= 28135 28355
+ 16363 28301
refl 28357
law 28358
subst 28356 16363 2476 16368 28359
subst 28143 28302 28255 28354 28360
subst 28143 28255 28146 28299 28361
subst 28143 28146 28147 28252 28362
subst 28137 113 17 28142 28363
subst 28127 1135 127 28132 28364
mp 28123 28124 28365
intro 28366
mp 28120 3696 28367
intro 28368
gen 28369
mp 116 3696 28370
intro 28371
dne 28372
mp 28115 3696 28373
intro 28374
gen 28375
mp 131 3696 28376
intro 28377
dne 28378
intro 28379
intro 28380
gen 28381
gen 28382
gen 28383
gen 28384
mp 158 28110 28385
intro 28386
+ 1470 1
= 28388 133
imp 28389 89
all 28390
imp 28391 89
+ 8031 1
= 28393 1470
imp 28394 89
all 28395
imp 28396 89
+ 1470 8
= 28398 133
spec 28395 8 3696
+ 8031 18
= 28401 20175
+ 22075 1
= 28401 28403
= 28401 1
+ 112 263
+ 5 28406
+ 1 28407
+ 1135 113
+ 22075 15377
= 1 28410
= 28410 1
+ 28151 20175
+ 28153 27490
= 28414 1
+ 1 28406
+ 5 28416
spec 32 28406 22515
+ 263 20175
+ 5 28419
+ 273 27490
+ 17 28421
= 28422 25
= 28421 1
+ 1 1470
+ 5 8031
= 28426 8
spec 15051 112 15052
refl 28425
law 28429
subst 28427 1470 28406 28428 28430
+ 273 8
+ 5 1539
= 28432 28433
spec 14912 1 14913
spec 28434 112 28435
subst 28424 28425 28416 28431 28436
refl 28420
law 28438
subst 28423 28419 28416 28437 28439
+ 28153 1
+ 17 1539
= 28441 28442
spec 22177 263 22178
spec 28443 20175 28444
subst 28415 28420 28417 28440 28445
subst 28415 28417 28408 28418 28446
+ 28151 113
+ 28153 15377
= 28449 28441
refl 28448
law 28451
subst 28450 113 20175 27568 28452
+ 1 15377
= 28410 28454
refl 28409
law 28456
subst 28455 1135 28151 28246 28457
subst 28412 28448 28413 28453 28458
subst 28412 28413 28408 28447 28459
subst 28411 28409 28408 28460 28457
+ 28406 13
+ 127 273
+ 28463 22227
= 28464 1
+ 1 28151
+ 112 28466
+ 5 28153
+ 127 28468
= 28469 1
+ 112 28151
+ 1 28471
+ 127 28153
+ 5 28473
= 28474 8
+ 127 25
= 28476 28062
spec 22656 5 22657
spec 28477 263 28478
refl 28472
law 28480
subst 28475 28471 28407 28479 28481
spec 22665 28151 22666
subst 28470 28472 28408 28482 28483
+ 263 13
+ 112 28485
+ 273 22227
+ 127 28487
= 28488 128
= 28487 1
+ 1 1135
+ 5 22075
= 28492 8
refl 28491
law 28494
subst 28493 1135 28151 28246 28495
spec 28434 5 28435
subst 28490 28491 28466 28496 28497
refl 28486
law 28499
subst 28489 28485 28466 28498 28500
+ 28463 1
+ 127 1539
= 28502 28503
+ 1135 1
= 28505 22653
all 28506
spec 23 112 3696
spec 28507 263 28508
spec 28504 13 28509
subst 28465 28486 28467 28501 28510
subst 28465 28467 28408 28484 28511
+ 28406 8
+ 28463 18
= 28514 28502
refl 28513
law 28516
subst 28515 8 13 22457 28517
+ 1 18
= 28401 28519
refl 28398
law 28521
subst 28520 1470 28406 28428 28522
subst 28405 28513 28462 28518 28523
subst 28405 28462 28408 28512 28524
subst 28405 28408 28409 28461 28525
subst 28404 113 17 28142 28526
subst 28402 1135 127 28132 28527
mp 28399 28400 28528
intro 28529
mp 28397 3696 28530
intro 28531
gen 28532
mp 116 3696 28533
intro 28534
dne 28535
mp 28392 3696 28536
intro 28537
gen 28538
mp 131 3696 28539
intro 28540
dne 28541
intro 28542
intro 28543
gen 28544
gen 28545
gen 28546
gen 28547
mp 145 28387 28548
intro 28549
= 15379 17
spec 8234 8 3696
+ 263 18
= 28553 1
= 28553 13
= 1 4116
subst 28556 15377 112 3696 19999
subst 11021 112 15377 28557 11023
+ 1 27490
+ 4116 5
= 1 28560
= 28560 1
+ 20172 5
= 28563 1
+ 5 18005
spec 32 127 22515
+ 17 1135
= 28567 25
spec 17515 1 17516
refl 22664
law 28570
subst 28568 128 18005 28569 28571
+ 20172 1
+ 17 8232
= 28573 28574
spec 22177 127 22178
spec 28575 1 28576
subst 28564 22664 28565 28572 28577
subst 28564 28565 28559 28566 28578
= 28560 13
spec 17515 5 17516
refl 15378
law 28582
subst 28580 15377 27490 28581 28583
subst 28562 28084 28559 28579 28584
subst 28561 15378 28559 28585 28583
+ 127 13
+ 263 22227
= 28588 1
+ 5 4116
= 28590 8
refl 28454
law 28592
subst 28591 15377 27490 28581 28593
all 28434
spec 34 127 3696
spec 28595 1 28596
spec 22655 5 28597
subst 28589 28454 28559 28594 28598
= 28553 8232
refl 15379
law 28601
subst 28600 8 13 22457 28602
subst 28554 28587 28559 28599 28603
subst 28554 28559 15378 28586 28604
subst 28555 15377 112 28558 28605
subst 28554 113 17 28142 28606
mp 28551 28552 28607
intro 28608
mp 8236 3696 28609
intro 28610
gen 28611
mp 116 3696 28612
intro 28613
dne 28614
mp 21764 3696 28615
intro 28616
gen 28617
mp 116 3696 28618
intro 28619
dne 28620
intro 28621
intro 28622
gen 28623
gen 28624
gen 28625
mp 126 28550 28626
intro 28627
spec 106 0 3696
= 12689 1
subst 28630 5 1 3696 12934
mp 27126 28629 28631
intro 28632
intro 28633
gen 28634
gen 28635
mp 111 28628 28636
intro 28637
= 10439 193
spec 100 51 3696
= 1 6
subst 28641 193 231 24762 27878
subst 24748 231 193 28642 24746
mp 28639 28640 28643
intro 28644
gen 28645
mp 103 28638 28646
intro 28647
spec 95 1 3696
spec 3 1 3696
mp 3 28649 28650
intro 28651
gen 28652
mp 98 28648 28653
intro 28654
= 10421 1
spec 90 0 3696
mp 28656 28657 24752
intro 28658
gen 28659
mp 93 28655 28660
intro 28661
* 69 193
* 17 221
= 28663 28664
imp 84 28665
all 28666
* 1 0
* 5 28668
= 867 28669
ind 84
* 69 0
= 28672 1
* 5 0
* 17 0
= 28675 70
= 1 28674
mul0 1
law 28678
refl 28668
law 28680
subst 28677 28668 0 28679 28681
refl 28674
law 28683
subst 28676 0 28668 28682 28684
= 1 28675
mul0 5
law 28687
subst 28686 28674 0 28688 28684
subst 10649 28674 28669 28685 28689
mul0 59
law 28691
subst 28673 0 28669 28690 28692
mp 28670 28671 28693
* 689 6
= 28695 1
+ 82 69
+ 690 689
= 28698 1
+ 83 69
+ 25417 689
= 28701 1
+ 59 5
* 17 28703
+ 69 17
* 112 28705
= 28706 935
= 1 27464
mulS 5 1
law 28709
refl 221
law 28711
subst 28708 221 28703 28710 28712
refl 28704
law 28714
subst 28707 28703 221 28713 28715
= 1 28706
+ 69 1
* 112 28718
+ 25417 935
= 28719 28720
spec 23056 59 23057
spec 28721 5 28722
subst 28717 28704 28700 28723 28715
subst 28702 28704 28664 28716 28724
= 28698 24506
refl 28697
law 28727
subst 28726 82 83 3696 28728
subst 28699 28700 28664 28725 28729
mulS 69 1
law 28731
subst 28696 28697 28664 28730 28732
intro 28733
gen 28734
mp 28667 28694 28735
gen 28736
gen 28737
mp 87 28662 28738
intro 28739
* 2512 5
= 28741 1
* 1 18
* 5 2512
= 28744 1
+ 9322 64
+ 10359 13095
= 28747 1
+ 70 64
+ 148 13095
+ 148 1
= 28750 28751
spec 66 1 3696
spec 65 5 28753
refl 28749
law 28755
subst 28752 64 59 28754 28756
= 28747 27544
spec 65 17 28753
refl 28746
law 28760
subst 28758 9322 70 28759 28761
subst 28748 28749 77 28757 28762
* 5 113
+ 10359 59
= 28764 28765
spec 73 17 22317
spec 28766 5 28767
subst 28745 28746 77 28763 28768
* 2512 1
* 1 2512
= 28770 28771
spec 66 18 3696
spec 28772 1 28773
subst 28742 28743 77 28769 28774
gen 28775
gen 28776
gen 28777
mp 81 28740 28778
intro 28779
* 17 27669
+ 69 220
= 28781 28782
imp 72 28783
all 28784
* 5 10421
+ 59 28674
= 28786 28787
ind 72
* 17 12687
= 28790 1
= 69 1
+ 59 0
+ 69 0
= 28794 28718
refl 28793
law 28796
subst 28795 0 28674 28689 28797
= 1 28794
add0 59
law 28800
subst 28799 28793 59 28801 28797
subst 28792 28793 28787 28798 28802
= 28790 70
refl 28786
law 28805
subst 28804 10421 1 24752 28806
subst 28791 59 28787 28803 28807
mp 28788 28789 28808
* 112 27683
= 28810 1
* 17 9
* 112 729
= 28813 1
+ 68 17
* 112 18
+ 28816 112
= 28817 1
+ 71 17
+ 689 148
+ 28820 112
= 28821 1
+ 70 17
+ 69 28823
+ 148 112
+ 689 28825
+ 689 1
= 28826 28827
mulS 17 1
law 28829
subst 27384 220 28823 28830 27386
refl 28824
law 28832
subst 28828 28823 220 28831 28833
+ 28820 1
+ 689 28751
= 28835 28836
+ 9108 5
+ 28838 1
+ 9108 8
= 28839 28840
all 28841
spec 23 69 3696
spec 28842 70 28843
spec 28837 17 28844
subst 28822 28824 28782 28834 28845
= 28817 20175
refl 28815
law 28848
subst 28847 68 71 3696 28849
subst 28818 28819 28782 28846 28850
mulS 17 8
law 28852
subst 28814 28815 28782 28851 28853
= 28810 935
refl 28781
law 28856
subst 28855 27669 9 27686 28857
subst 28811 28812 28782 28854 28858
intro 28859
gen 28860
mp 28785 28809 28861
gen 28862
gen 28863
mp 75 28780 28864
intro 28865
= 221 26276
imp 65 28867
all 28868
= 28668 48
ind 65
= 28674 1
* 0 5
= 1 28873
spec 49 1 3696
refl 48
law 28876
subst 28874 48 0 28875 28877
subst 28872 0 48 28878 28679
mp 28870 28871 28879
= 27464 1
= 28705 1
+ 64 5
= 1 19559
spec 62 1 3696
spec 61 5 28885
refl 26276
law 28887
subst 28884 26276 28883 28886 28888
= 28705 42
refl 28703
law 28891
subst 28890 59 64 3696 28892
subst 28882 28883 26276 28889 28893
subst 28881 28703 26276 28894 28710
intro 28895
gen 28896
mp 28869 28880 28897
gen 28898
mp 67 28866 28899
intro 28900
* 6 193
+ 221 193
= 28902 28903
imp 61 28904
all 28905
+ 28668 0
= 26399 28907
ind 61
= 26403 1
+ 28674 0
= 1 28911
add0 28668
law 28913
refl 28907
law 28915
subst 28912 28907 28668 28914 28916
subst 10649 28668 28907 28917 28682
subst 28910 0 28907 28918 26407
mp 28908 28909 28919
* 168 6
= 28921 1
+ 350 168
= 28923 1
+ 60 6
+ 69 5
+ 28926 168
= 28927 1
+ 60 5
s 28929
+ 28926 17
s 28931
= 28932 1
+ 28703 1
s 28934
+ 28705 5
s 28936
= 28937 1
+ 28703 193
+ 28705 6
= 28940 27902
refl 28939
law 28942
subst 28941 28703 221 28713 28943
= 1 28940
addS 28703 1
law 28946
subst 28945 28939 28935 28947 28943
subst 28938 28939 28903 28944 28948
= 28932 193
+ 28926 1
+ 28718 5
= 28951 28952
+ 1118 1
+ 28827 5
= 28954 28955
all 28956
spec 29 59 3696
spec 28957 1 28958
spec 28953 5 28959
refl 28930
law 28961
subst 28950 28929 28934 28960 28962
subst 28933 28935 28903 28949 28963
addS 60 5
law 28965
subst 28928 28930 28903 28964 28966
= 28923 27906
subst 28968 58 60 3696 26523
subst 28924 28925 28903 28967 28969
mulS 6 1
law 28971
subst 28922 26521 28903 28970 28972
intro 28973
gen 28974
mp 28906 28920 28975
gen 28976
mp 63 28901 28977
intro 28978
* 51 193
= 28980 193
imp 56 28981
all 28982
= 27242 0
ind 56
mp 28984 28985 27324
* 51 6
= 28987 1
+ 55 51
+ 237 51
= 28990 1
+ 55 0
s 28992
+ 237 0
s 28994
= 28995 1
s 55
= 238 193
refl 28997
law 28999
subst 28998 55 1 3696 29000
= 28995 193
add0 55
law 29003
refl 28993
law 29005
subst 29002 28992 55 29004 29006
subst 28996 28997 193 29001 29007
addS 55 0
law 29009
subst 28991 28993 193 29008 29010
mulS 51 1
law 29012
subst 28988 28989 193 29011 29013
intro 29014
gen 29015
mp 28983 28986 29016
mp 57 28979 29017
intro 29018
= 12939 1
+ 28668 1
+ 28674 5
= 29022 1
= 29022 13
refl 29021
law 29025
subst 29024 28668 0 28679 29026
subst 29023 2 1 28650 29027
mulS 1 0
law 29029
subst 29020 29021 1 29028 29030
gen 29031
mp 54 29019 29032
intro 29033
* 0 193
= 29035 0
imp 49 29036
all 29037
* 0 0
= 29039 0
ind 49
mul0 0
law 29042
mp 29040 29041 29043
* 0 6
= 29045 1
+ 48 0
+ 28873 0
= 29048 1
add0 48
law 29050
subst 29049 48 0 3696 29051
mulS 0 1
law 29053
subst 29046 29047 0 29052 29054
intro 29055
gen 29056
mp 29038 29044 29057
mp 50 29034 29058
intro 29059
= 113 25
imp 29061 11580
= 128 8
imp 29063 27397
all 29064
spec 40 17 3696
spec 29065 5 29066
spec 29062 1 29067
= 135 1
= 27958 1
spec 14 5 24745
subst 29070 13 8 29071 3696
subst 29069 42 8 29072 27994
mp 36 29068 29073
intro 29074
gen 29075
gen 29076
gen 29077
mp 47 29060 29078
intro 29079
+ 17 193
= 29081 27669
imp 29082 37
imp 38 29083
all 29084
= 12687 10421
imp 29086 104
ind 38
subst 28630 10421 1 24752 3696
subst 9960 12687 1 29089 27918
intro 29090
mp 29087 29088 29091
= 27954 9
inj 25 8
law 29094
+ 112 6
= 29096 1
subst 29097 27669 9 27686 3696
= 1 29096
addS 17 1
law 29100
refl 29081
law 29102
subst 29099 29081 27954 29101 29103
subst 27956 29081 9 29098 29104
mp 29093 29095 29105
mp 36 3696 29106
intro 29107
intro 29108
gen 29109
mp 29085 29092 29110
gen 29111
gen 29112
mp 41 29080 29113
intro 29114
+ 112 18
= 29116 1
+ 2512 5
= 29118 1
+ 22227 1
+ 17 112
+ 29121 1
= 29122 22916
spec 22177 17 22178
spec 29123 1 29124
= 29118 13
spec 20176 5 20177
refl 19
law 29128
subst 29126 18 22227 29127 29129
subst 29119 29120 31 29125 29130
= 1 29118
+ 2512 1
= 29133 22915
spec 15381 5 15382
spec 29134 1 29135
subst 29132 19 20 29136 29129
subst 29117 19 31 29131 29137
gen 29138
gen 29139
gen 29140
mp 35 29115 29141
intro 29142
+ 17 13
+ 135 17
= 1 29145
spec 15381 1 15382
spec 22176 5 29147
refl 26
law 29149
subst 29146 26 29144 29148 29150
= 29116 113
refl 20
law 29153
subst 29152 8 13 22457 29154
subst 29117 29144 26 29151 29155
subst 29119 20 26 29156 29136
gen 29157
gen 29158
gen 29159
mp 30 29143 29160
intro 29161
+ 18 193
+ 17 27669
= 29163 29164
imp 21 29165
all 29166
+ 8 0
+ 5 10421
= 29168 29169
ind 21
+ 18 0
= 29172 1
= 18 25
= 1 12687
refl 10421
law 29176
subst 29175 10421 1 24752 29177
subst 29174 1 10421 29178 12497
add0 8
law 29180
subst 29173 8 29169 29179 29181
mp 29170 29171 29182
+ 2512 6
= 29184 1
s 19
s 29118
= 29187 1
s 20
s 29116
= 29190 1
+ 17 9
+ 112 729
= 29193 113
refl 29192
law 29195
subst 29194 9 27669 27689 29196
= 1 29193
addS 17 8
law 29199
subst 29198 29192 29189 29200 29196
subst 29191 29192 29164 29197 29201
= 29187 193
refl 29186
law 29204
subst 29203 19 20 3696 29205
subst 29188 29189 29164 29202 29206
addS 18 1
law 29208
subst 29185 29186 29164 29207 29209
intro 29210
gen 29211
mp 29167 29183 29212
gen 29213
gen 29214
mp 24 29162 29215
intro 29216
= 27669 24692
imp 14 29218
all 29219
= 10421 2
ind 14
= 1 18899
refl 2
law 29224
subst 29223 2 1 28650 29225
subst 27126 1 2 29226 24752
mp 29221 29222 29227
s 13
= 1 24695
spec 11 1 3696
spec 10 5 29231
subst 29230 24692 29229 29232 24764
= 729 193
refl 9
law 29235
subst 29234 8 13 3696 29236
subst 27682 29229 24692 29233 29237
subst 27914 9 24692 29238 27686
intro 29239
gen 29240
mp 29220 29228 29241
gen 29242
mp 16 29217 29243
intro 29244
+ 6 193
s 27669
= 29246 29247
imp 10 29248
all 29249
+ 193 0
= 29251 24749
ind 10
+ 6 0
= 29254 1
subst 27856 1 10421 29178 27878
add0 193
law 29257
subst 29255 193 24749 29256 29258
mp 29252 29253 29259
+ 168 6
= 29261 1
s 7
s 24698
= 29264 1
s 9
s 729
= 29267 193
refl 29266
law 29269
subst 29268 9 27669 27689 29270
= 29264 193
refl 29263
law 29273
subst 29272 7 9 3696 29274
subst 29265 29266 29247 29271 29275
addS 6 1
law 29277
subst 29262 29263 29247 29276 29278
intro 29279
gen 29280
mp 29250 29260 29281
gen 29282
mp 12 29245 29283
intro 29284
+ 0 193
= 29286 193
imp 3 29287
all 29288
= 27316 0
ind 3
mp 29290 29291 12593
+ 0 6
= 29293 1
s 2
s 18899
= 29296 193
refl 29295
law 29298
subst 29297 2 1 3696 29299
addS 0 1
law 29301
subst 29294 29295 193 29300 29302
intro 29303
gen 29304
mp 29289 29292 29305
mp 4 29285 29306"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n9) + n10) = n5) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((((((∀ n12 : Nat, ((((Nat.succ (n4 + n9)) + n12) = n2) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, ((((((((∀ n17 : Nat, (((n4 + n17) = n2) → False)) → False) → ((n4 + n12) = n2)) → ((((∀ n17 : Nat, (((n2 + n17) = n4) → False)) → False) → (n12 = 0)) → False)) → False) → ((((((((∀ n17 : Nat, ((((Nat.succ n2) + n17) = n4) → False)) → False) → (n13 = 0)) → ((((∀ n17 : Nat, (((n4 + n17) = n2) → False)) → False) → ((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((((n4 + n17) = n2) → (((((∀ n21 : Nat, (((∀ n22 : Nat, (((((((∀ n23 : Nat, ((((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, (∀ n24 : Nat, (((∀ n25 : Nat, ((((Nat.succ n23) + n25) = n2) → False)) → False) → (((((∀ n25 : Nat, ((((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, ((((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))) → False)) → False) → False)) → False))))) → (((((∀ n23 : Nat, ((((Nat.succ n18) + n23) = (Nat.succ ((Nat.succ n2) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ n2) * n22))) + n18)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n21 : Nat, (((∀ n22 : Nat, (((((((∀ n23 : Nat, ((((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, (∀ n24 : Nat, (((∀ n25 : Nat, ((((Nat.succ n23) + n25) = n4) → False)) → False) → (((((∀ n25 : Nat, ((((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, ((((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))) → False)) → False) → False)) → False))))) → (((((∀ n23 : Nat, ((((Nat.succ n19) + n23) = (Nat.succ ((Nat.succ n4) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ n4) * n22))) + n19)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n21 : Nat, (((∀ n22 : Nat, (((((((∀ n23 : Nat, ((((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, (∀ n24 : Nat, (((∀ n25 : Nat, ((((Nat.succ n23) + n25) = n17) → False)) → False) → (((((∀ n25 : Nat, ((((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, ((((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))) → False)) → False) → False)) → False))))) → (((((∀ n23 : Nat, ((((Nat.succ n20) + n23) = (Nat.succ ((Nat.succ n17) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ n17) * n22))) + n20)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n19 * n20) * n13) = n18) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((((∀ n17 : Nat, ((((Nat.succ n12) + n17) = n9) → False)) → False) → (n14 = 0)) → ((((∀ n17 : Nat, (((n9 + n17) = n12) → False)) → False) → ((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((((n9 + n17) = n12) → (((((∀ n21 : Nat, (((∀ n22 : Nat, (((((((∀ n23 : Nat, ((((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, (∀ n24 : Nat, (((∀ n25 : Nat, ((((Nat.succ n23) + n25) = n12) → False)) → False) → (((((∀ n25 : Nat, ((((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, ((((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))) → False)) → False) → False)) → False))))) → (((((∀ n23 : Nat, ((((Nat.succ n18) + n23) = (Nat.succ ((Nat.succ n12) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ n12) * n22))) + n18)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n21 : Nat, (((∀ n22 : Nat, (((((((∀ n23 : Nat, ((((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, (∀ n24 : Nat, (((∀ n25 : Nat, ((((Nat.succ n23) + n25) = n9) → False)) → False) → (((((∀ n25 : Nat, ((((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, ((((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))) → False)) → False) → False)) → False))))) → (((((∀ n23 : Nat, ((((Nat.succ n19) + n23) = (Nat.succ ((Nat.succ n9) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ n9) * n22))) + n19)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n21 : Nat, (((∀ n22 : Nat, (((((((∀ n23 : Nat, ((((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, (∀ n24 : Nat, (((∀ n25 : Nat, ((((Nat.succ n23) + n25) = n17) → False)) → False) → (((((∀ n25 : Nat, ((((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, ((((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))) → False)) → False) → False)) → False))))) → (((((∀ n23 : Nat, ((((Nat.succ n20) + n23) = (Nat.succ ((Nat.succ n17) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ n17) * n22))) + n20)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n19 * n20) * n14) = n18) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n19) + n21) = n9) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, ((((Nat.succ (n20 * n3)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + (n20 * n3))) → False)) → False) → False)) → False))))) → (((((∀ n19 : Nat, ((((Nat.succ n15) + n19) = (Nat.succ ((Nat.succ n9) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ n9) * n18))) + n15)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n17 : Nat, ((n0 = ((n17 * (Nat.succ ((Nat.succ n4) * n1))) + n16)) → False)) → False) → False)) → False) → ((n11 = (((n13 * n14) * n15) * n16)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((∀ n12 : Nat, ((((Nat.succ (n4 + n9)) + n12) = n2) → False)) → False) → False) → (n11 = 0)) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ (n10 + n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 + n11))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)))) ∧ (((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))) ∧ (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n9) + n10) = n5)) → (∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) ∧ ((((∃ n12 : Nat, (((Nat.succ (n4 + n9)) + n12) = n2)) → (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, (∃ n15 : Nat, (∃ n16 : Nat, ((((∃ n17 : Nat, ((n4 + n17) = n2)) → ((n4 + n12) = n2)) ∧ ((∃ n17 : Nat, ((n2 + n17) = n4)) → (n12 = 0))) ∧ ((((∃ n17 : Nat, (((Nat.succ n2) + n17) = n4)) → (n13 = 0)) ∧ ((∃ n17 : Nat, ((n4 + n17) = n2)) → (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (((n4 + n17) = n2) ∧ ((∃ n21 : Nat, (∃ n22 : Nat, (((∃ n23 : Nat, (((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))))) ∧ ((∀ n23 : Nat, (∀ n24 : Nat, ((∃ n25 : Nat, (((Nat.succ n23) + n25) = n2)) → (((∃ n25 : Nat, (((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)))) → ((∃ n25 : Nat, (((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))))))))) ∧ ((∃ n23 : Nat, (((Nat.succ n18) + n23) = (Nat.succ ((Nat.succ n2) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ n2) * n22))) + n18)))))))) ∧ ((∃ n21 : Nat, (∃ n22 : Nat, (((∃ n23 : Nat, (((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))))) ∧ ((∀ n23 : Nat, (∀ n24 : Nat, ((∃ n25 : Nat, (((Nat.succ n23) + n25) = n4)) → (((∃ n25 : Nat, (((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)))) → ((∃ n25 : Nat, (((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))))))))) ∧ ((∃ n23 : Nat, (((Nat.succ n19) + n23) = (Nat.succ ((Nat.succ n4) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ n4) * n22))) + n19)))))))) ∧ ((∃ n21 : Nat, (∃ n22 : Nat, (((∃ n23 : Nat, (((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))))) ∧ ((∀ n23 : Nat, (∀ n24 : Nat, ((∃ n25 : Nat, (((Nat.succ n23) + n25) = n17)) → (((∃ n25 : Nat, (((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)))) → ((∃ n25 : Nat, (((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))))))))) ∧ ((∃ n23 : Nat, (((Nat.succ n20) + n23) = (Nat.succ ((Nat.succ n17) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ n17) * n22))) + n20)))))))) ∧ (((n19 * n20) * n13) = n18))))))))))) ∧ ((((∃ n17 : Nat, (((Nat.succ n12) + n17) = n9)) → (n14 = 0)) ∧ ((∃ n17 : Nat, ((n9 + n17) = n12)) → (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (((n9 + n17) = n12) ∧ ((∃ n21 : Nat, (∃ n22 : Nat, (((∃ n23 : Nat, (((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))))) ∧ ((∀ n23 : Nat, (∀ n24 : Nat, ((∃ n25 : Nat, (((Nat.succ n23) + n25) = n12)) → (((∃ n25 : Nat, (((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)))) → ((∃ n25 : Nat, (((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))))))))) ∧ ((∃ n23 : Nat, (((Nat.succ n18) + n23) = (Nat.succ ((Nat.succ n12) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ n12) * n22))) + n18)))))))) ∧ ((∃ n21 : Nat, (∃ n22 : Nat, (((∃ n23 : Nat, (((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))))) ∧ ((∀ n23 : Nat, (∀ n24 : Nat, ((∃ n25 : Nat, (((Nat.succ n23) + n25) = n9)) → (((∃ n25 : Nat, (((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)))) → ((∃ n25 : Nat, (((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))))))))) ∧ ((∃ n23 : Nat, (((Nat.succ n19) + n23) = (Nat.succ ((Nat.succ n9) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ n9) * n22))) + n19)))))))) ∧ ((∃ n21 : Nat, (∃ n22 : Nat, (((∃ n23 : Nat, (((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))))) ∧ ((∀ n23 : Nat, (∀ n24 : Nat, ((∃ n25 : Nat, (((Nat.succ n23) + n25) = n17)) → (((∃ n25 : Nat, (((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)))) → ((∃ n25 : Nat, (((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))))))))) ∧ ((∃ n23 : Nat, (((Nat.succ n20) + n23) = (Nat.succ ((Nat.succ n17) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ n17) * n22))) + n20)))))))) ∧ (((n19 * n20) * n14) = n18))))))))))) ∧ ((∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))))) ∧ ((∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n19) + n21) = n9)) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)))) → ((∃ n21 : Nat, (((Nat.succ (n20 * n3)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + (n20 * n3))))))))) ∧ ((∃ n19 : Nat, (((Nat.succ n15) + n19) = (Nat.succ ((Nat.succ n9) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ n9) * n18))) + n15)))))))) ∧ (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n17 : Nat, (n0 = ((n17 * (Nat.succ ((Nat.succ n4) * n1))) + n16)))) ∧ (n11 = (((n13 * n14) * n15) * n16))))))))))))) ∧ (((∃ n12 : Nat, (((Nat.succ (n4 + n9)) + n12) = n2)) → False) → (n11 = 0))) ∧ ((∃ n12 : Nat, (((Nat.succ (n10 + n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 + n11)))))))))))))))))))))) :=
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
