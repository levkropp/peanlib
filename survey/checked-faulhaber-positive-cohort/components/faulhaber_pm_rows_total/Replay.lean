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
+ 88 22
s 89
+ 90 2
v n15
= 91 92
imp 93 8
all 94
imp 95 8
v n13
+ 97 2
v n20
= 98 99
imp 100 8
all 101
imp 102 8
v n12
+ 104 25
v n19
= 105 106
imp 103 107
+ 99 2
= 109 97
imp 110 8
all 111
imp 112 8
= 25 0
imp 113 114
imp 115 8
imp 108 116
imp 117 8
s 99
+ 119 2
= 120 97
imp 121 8
all 122
imp 123 8
= 22 0
imp 124 125
v n16
+ 127 22
v n23
= 128 129
s 1
+ 131 2
= 132 6
imp 133 8
all 134
imp 135 8
+ 13 1
= 12 137
imp 138 8
all 139
imp 140 8
imp 141 8
imp 136 142
imp 143 8
v n28
= 50 145
imp 146 8
all 147
imp 148 8
* 49 22
s 150
= 43 151
imp 152 8
all 153
imp 154 8
* 2 151
+ 156 4
= 25 157
imp 158 8
all 159
imp 160 8
imp 161 8
imp 155 162
imp 163 8
* 49 4
s 165
+ 166 2
s 49
* 168 22
s 169
= 167 170
imp 171 8
all 172
imp 173 8
* 2 170
+ 175 165
= 25 176
imp 177 8
all 178
imp 179 8
imp 180 8
imp 174 181
imp 182 8
imp 164 183
imp 149 184
all 185
all 186
s 44
+ 188 2
v n26
s 190
* 191 4
s 192
= 189 193
imp 194 8
all 195
imp 196 8
* 2 193
+ 198 44
= 12 199
imp 200 8
all 201
imp 202 8
imp 203 8
imp 197 204
imp 205 8
imp 206 8
imp 187 207
imp 208 8
imp 209 8
imp 144 210
imp 211 8
imp 212 8
all 213
imp 214 8
imp 215 8
all 216
imp 217 8
v n21
= 50 219
imp 220 8
all 221
imp 222 8
imp 223 184
all 224
all 225
+ 26 2
s 106
* 228 4
s 229
= 227 230
imp 231 8
all 232
imp 233 8
* 2 230
+ 235 25
= 12 236
imp 237 8
all 238
imp 239 8
imp 240 8
imp 234 241
imp 242 8
imp 243 8
imp 226 244
imp 245 8
imp 246 8
imp 144 247
imp 248 8
imp 249 8
all 250
imp 251 8
imp 252 8
all 253
imp 254 8
= 50 88
imp 256 8
all 257
imp 258 8
imp 259 184
all 260
all 261
v n6
s 263
* 264 4
s 265
= 24 266
imp 267 8
all 268
imp 269 8
* 2 266
+ 271 22
= 12 272
imp 273 8
all 274
imp 275 8
imp 276 8
imp 270 277
imp 278 8
imp 279 8
imp 262 280
imp 281 8
imp 282 8
imp 144 283
imp 284 8
imp 285 8
all 286
imp 287 8
imp 288 8
all 289
imp 290 8
* 4 2
v n7
* 292 293
= 294 12
imp 295 8
imp 291 296
imp 297 8
imp 298 8
imp 255 299
imp 300 8
imp 301 8
imp 218 302
imp 303 8
imp 304 8
imp 130 305
imp 306 8
imp 307 8
all 308
imp 309 8
imp 310 8
all 311
imp 312 8
imp 313 8
all 314
imp 315 8
imp 316 8
all 317
imp 318 8
imp 103 319
imp 320 8
imp 126 321
imp 322 8
= 189 88
imp 324 8
all 325
imp 326 8
= 12 0
imp 327 328
+ 88 2
= 330 44
imp 331 8
all 332
imp 333 8
+ 83 22
= 335 88
= 50 97
imp 337 8
all 338
imp 339 8
imp 340 184
all 341
all 342
s 83
* 344 4
s 345
= 189 346
imp 347 8
all 348
imp 349 8
* 2 346
+ 351 44
= 12 352
imp 353 8
all 354
imp 355 8
imp 356 8
imp 350 357
imp 358 8
imp 359 8
imp 343 360
imp 361 8
imp 362 8
imp 144 363
imp 364 8
imp 365 8
all 366
imp 367 8
imp 368 8
all 369
imp 370 8
= 50 127
imp 372 8
all 373
imp 374 8
imp 375 184
all 376
all 377
v n14
s 379
* 380 4
s 381
= 227 382
imp 383 8
all 384
imp 385 8
* 2 382
+ 387 25
= 12 388
imp 389 8
all 390
imp 391 8
imp 392 8
imp 386 393
imp 394 8
imp 395 8
imp 378 396
imp 397 8
imp 398 8
imp 144 399
imp 400 8
imp 401 8
all 402
imp 403 8
imp 404 8
all 405
imp 406 8
* 292 263
= 408 12
imp 409 8
imp 291 410
imp 411 8
imp 412 8
imp 407 413
imp 414 8
imp 415 8
imp 371 416
imp 417 8
imp 418 8
imp 336 419
imp 420 8
imp 421 8
all 422
imp 423 8
imp 424 8
all 425
imp 426 8
imp 427 8
all 428
imp 429 8
imp 430 8
all 431
imp 432 8
imp 334 433
imp 434 8
imp 329 435
imp 436 8
= 50 104
imp 438 8
all 439
imp 440 8
* 4 129
s 442
+ 443 2
= 444 170
imp 445 8
all 446
imp 447 8
+ 175 442
= 25 449
imp 450 8
all 451
imp 452 8
imp 453 8
imp 448 454
imp 455 8
imp 164 456
imp 441 457
all 458
all 459
= 227 69
imp 461 8
all 462
imp 463 8
+ 74 25
= 12 465
imp 466 8
all 467
imp 468 8
imp 469 8
imp 464 470
imp 471 8
imp 472 8
imp 460 473
imp 474 8
imp 475 8
imp 144 476
imp 477 8
imp 478 8
all 479
imp 480 8
imp 481 8
all 482
imp 483 8
s 97
* 485 219
s 486
= 43 487
imp 488 8
all 489
imp 490 8
v n22
* 2 487
+ 493 4
= 492 494
imp 495 8
all 496
imp 497 8
imp 498 8
imp 491 499
imp 500 8
* 22 12
* 502 4
* 503 2
= 44 504
imp 505 8
imp 501 506
imp 507 8
imp 508 8
imp 484 509
imp 510 8
imp 511 8
imp 437 512
imp 513 8
imp 514 8
imp 323 515
imp 516 8
imp 517 8
imp 118 518
imp 519 8
imp 520 8
all 521
imp 522 8
imp 523 8
all 524
imp 525 8
imp 526 8
all 527
imp 528 8
imp 529 8
all 530
imp 531 8
imp 532 8
all 533
imp 534 8
imp 96 535
imp 96 8
= 2 0
imp 537 538
imp 539 8
imp 536 540
imp 541 8
+ 12 4
s 543
+ 544 2
s 23
* 546 25
s 547
= 545 548
imp 549 8
all 550
imp 551 8
* 2 548
+ 553 543
= 44 554
imp 555 8
all 556
imp 557 8
imp 558 8
imp 552 559
imp 560 8
imp 561 8
imp 542 562
imp 563 8
imp 564 8
imp 65 565
imp 566 8
imp 567 8
all 568
imp 569 8
imp 570 8
all 571
imp 572 8
imp 87 573
all 574
imp 575 8
imp 82 576
imp 577 8
imp 578 8
imp 21 579
imp 580 8
imp 581 8
all 582
imp 583 8
imp 584 8
all 585
imp 586 8
imp 587 562
imp 588 8
imp 589 8
imp 65 590
imp 591 8
imp 592 8
all 593
imp 594 8
imp 595 8
all 596
imp 597 8
imp 48 598
all 599
imp 600 8
imp 41 601
imp 602 8
imp 603 8
imp 21 604
imp 605 8
imp 606 8
all 607
imp 608 8
imp 609 8
all 610
imp 611 8
imp 612 8
all 613
imp 614 8
all 615
all 616
all 617
all 618
all 619
all 620"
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
+ 274 112
s 296
+ 297 1
v n13
= 298 299
imp 300 89
all 301
imp 302 89
+ 299 1
v n18
= 304 305
imp 306 89
all 307
imp 308 89
v n12
+ 310 127
v n17
= 311 312
imp 309 313
+ 305 1
= 315 299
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
= 326 299
imp 327 89
all 328
imp 329 89
= 112 0
imp 330 331
v n16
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
= 169 335
imp 425 89
all 426
imp 427 89
imp 428 390
all 429
all 430
s 127
+ 432 1
v n19
s 434
* 435 5
s 436
= 433 437
imp 438 89
all 439
imp 440 89
* 1 437
+ 442 127
= 17 443
imp 444 89
all 445
imp 446 89
imp 447 89
imp 441 448
imp 449 89
imp 450 89
imp 431 451
imp 452 89
imp 453 89
imp 350 454
imp 455 89
imp 456 89
all 457
imp 458 89
imp 459 89
all 460
imp 461 89
= 169 274
imp 463 89
all 464
imp 465 89
imp 466 390
all 467
all 468
v n6
s 470
* 471 5
s 472
= 273 473
imp 474 89
all 475
imp 476 89
* 1 473
+ 478 112
= 17 479
imp 480 89
all 481
imp 482 89
imp 483 89
imp 477 484
imp 485 89
imp 486 89
imp 469 487
imp 488 89
imp 489 89
imp 350 490
imp 491 89
imp 492 89
all 493
imp 494 89
imp 495 89
all 496
imp 497 89
v n7
* 59 499
= 500 17
imp 501 89
imp 498 502
imp 503 89
imp 504 89
imp 462 505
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
= 395 274
imp 530 89
all 531
imp 532 89
= 17 0
imp 533 534
+ 274 1
= 536 263
imp 537 89
all 538
imp 539 89
v n11
+ 541 112
= 542 274
= 169 299
imp 544 89
all 545
imp 546 89
imp 547 390
all 548
all 549
s 541
* 551 5
s 552
= 395 553
imp 554 89
all 555
imp 556 89
* 1 553
+ 558 263
= 17 559
imp 560 89
all 561
imp 562 89
imp 563 89
imp 557 564
imp 565 89
imp 566 89
imp 550 567
imp 568 89
imp 569 89
imp 350 570
imp 571 89
imp 572 89
all 573
imp 574 89
imp 575 89
all 576
imp 577 89
= 169 333
imp 579 89
all 580
imp 581 89
imp 582 390
all 583
all 584
v n14
s 586
* 587 5
s 588
= 433 589
imp 590 89
all 591
imp 592 89
* 1 589
+ 594 127
= 17 595
imp 596 89
all 597
imp 598 89
imp 599 89
imp 593 600
imp 601 89
imp 602 89
imp 585 603
imp 604 89
imp 605 89
imp 350 606
imp 607 89
imp 608 89
all 609
imp 610 89
imp 611 89
all 612
imp 613 89
* 59 470
= 615 17
imp 616 89
imp 498 617
imp 618 89
imp 619 89
imp 614 620
imp 621 89
imp 622 89
imp 578 623
imp 624 89
imp 625 89
imp 543 626
imp 627 89
imp 628 89
all 629
imp 630 89
imp 631 89
all 632
imp 633 89
imp 634 89
all 635
imp 636 89
imp 637 89
all 638
imp 639 89
imp 540 640
imp 641 89
imp 535 642
imp 643 89
= 169 310
imp 645 89
all 646
imp 647 89
* 5 335
s 649
+ 650 1
= 651 376
imp 652 89
all 653
imp 654 89
+ 381 649
= 127 656
imp 657 89
all 658
imp 659 89
imp 660 89
imp 655 661
imp 662 89
imp 370 663
imp 648 664
all 665
all 666
v n10
s 668
* 669 5
s 670
= 433 671
imp 672 89
all 673
imp 674 89
* 1 671
+ 676 127
= 17 677
imp 678 89
all 679
imp 680 89
imp 681 89
imp 675 682
imp 683 89
imp 684 89
imp 667 685
imp 686 89
imp 687 89
imp 350 688
imp 689 89
imp 690 89
all 691
imp 692 89
imp 693 89
all 694
imp 695 89
s 299
* 697 434
s 698
= 7 699
imp 700 89
all 701
imp 702 89
v n20
* 1 699
+ 705 5
= 704 706
imp 707 89
all 708
imp 709 89
imp 710 89
imp 703 711
imp 712 89
* 112 17
* 714 5
* 715 1
= 263 716
imp 717 89
imp 713 718
imp 719 89
imp 720 89
imp 696 721
imp 722 89
imp 723 89
imp 644 724
imp 725 89
imp 726 89
imp 529 727
imp 728 89
imp 729 89
imp 324 730
imp 731 89
imp 732 89
all 733
imp 734 89
imp 735 89
all 736
imp 737 89
imp 738 89
all 739
imp 740 89
imp 741 89
all 742
imp 743 89
imp 744 89
all 745
imp 746 89
imp 303 747
imp 303 89
imp 749 191
imp 750 89
imp 748 751
imp 752 89
s 18
+ 754 1
s 256
* 756 127
s 757
= 755 758
imp 759 89
all 760
imp 761 89
* 1 758
+ 763 18
= 263 764
imp 765 89
all 766
imp 767 89
imp 768 89
imp 762 769
imp 770 89
imp 771 89
imp 753 772
imp 773 89
imp 774 89
imp 272 775
imp 776 89
imp 777 89
all 778
imp 779 89
imp 780 89
all 781
imp 782 89
imp 295 783
all 784
imp 785 89
imp 290 786
imp 787 89
imp 788 89
imp 251 789
imp 790 89
imp 791 89
all 792
imp 793 89
imp 794 89
all 795
imp 796 89
imp 797 772
imp 798 89
imp 799 89
imp 272 800
imp 801 89
imp 802 89
all 803
imp 804 89
imp 805 89
all 806
imp 807 89
imp 255 808
all 809
imp 810 89
imp 251 811
imp 812 89
imp 813 89
imp 251 814
imp 815 89
imp 816 89
all 817
imp 818 89
imp 819 89
all 820
imp 821 89
all 822
all 823
all 824
all 825
all 826
+ 470 112
s 828
+ 829 1
= 830 274
imp 831 89
all 832
imp 833 89
+ 541 1
= 835 299
imp 836 89
all 837
imp 838 89
+ 668 127
= 840 310
imp 839 841
= 304 541
imp 843 89
all 844
imp 845 89
imp 846 320
imp 847 89
imp 842 848
imp 849 89
+ 697 1
= 851 541
imp 852 89
all 853
imp 854 89
imp 855 331
+ 586 112
= 857 333
= 395 437
imp 859 89
all 860
imp 861 89
+ 442 263
= 17 863
imp 864 89
all 865
imp 866 89
imp 867 89
imp 862 868
imp 869 89
imp 870 89
imp 431 871
imp 872 89
imp 873 89
imp 350 874
imp 875 89
imp 876 89
all 877
imp 878 89
imp 879 89
all 880
imp 881 89
= 169 434
imp 883 89
all 884
imp 885 89
imp 886 390
all 887
all 888
s 312
* 890 5
s 891
= 433 892
imp 893 89
all 894
imp 895 89
* 1 892
+ 897 127
= 17 898
imp 899 89
all 900
imp 901 89
imp 902 89
imp 896 903
imp 904 89
imp 905 89
imp 889 906
imp 907 89
imp 908 89
imp 350 909
imp 910 89
imp 911 89
all 912
imp 913 89
imp 914 89
all 915
imp 916 89
imp 917 505
imp 918 89
imp 919 89
imp 882 920
imp 921 89
imp 922 89
imp 858 923
imp 924 89
imp 925 89
all 926
imp 927 89
imp 928 89
all 929
imp 930 89
imp 931 89
all 932
imp 933 89
imp 934 89
all 935
imp 936 89
imp 839 937
imp 938 89
imp 856 939
imp 940 89
* 5 333
s 942
+ 943 1
= 944 376
imp 945 89
all 946
imp 947 89
+ 381 942
= 127 949
imp 950 89
all 951
imp 952 89
imp 953 89
imp 948 954
imp 955 89
imp 370 956
imp 648 957
all 958
all 959
imp 960 685
imp 961 89
imp 962 89
imp 350 963
imp 964 89
imp 965 89
all 966
imp 967 89
imp 968 89
all 969
imp 970 89
* 551 586
s 972
= 7 973
imp 974 89
all 975
imp 976 89
v n15
* 1 973
+ 979 5
= 978 980
imp 981 89
all 982
imp 983 89
imp 984 89
imp 977 985
imp 986 89
imp 987 718
imp 988 89
imp 989 89
imp 971 990
imp 991 89
imp 992 89
imp 644 993
imp 994 89
imp 995 89
imp 941 996
imp 997 89
imp 998 89
imp 850 999
imp 1000 89
imp 1001 89
all 1002
imp 1003 89
imp 1004 89
all 1005
imp 1006 89
imp 1007 89
all 1008
imp 1009 89
imp 1010 89
all 1011
imp 1012 89
imp 1013 89
all 1014
imp 1015 89
imp 834 1016
imp 834 89
imp 1018 191
imp 1019 89
imp 1017 1020
imp 1021 89
imp 1022 772
imp 1023 89
imp 1024 89
imp 272 1025
imp 1026 89
imp 1027 89
all 1028
imp 1029 89
imp 1030 89
all 1031
imp 1032 89
imp 255 1033
all 1034
imp 1035 89
imp 251 1036
imp 1037 89
imp 1038 89
imp 251 1039
imp 1040 89
imp 1041 89
all 1042
imp 1043 89
imp 1044 89
all 1045
imp 1046 89
all 1047
all 1048
all 1049
all 1050
all 1051
= 25 112
imp 1053 89
all 1054
imp 1055 89
imp 1056 201
imp 117 191
imp 1058 89
imp 1057 1059
imp 1060 89
imp 1061 89
all 1062
imp 1063 89
all 1064
all 1065
= 0 0
imp 186 1067
+ 127 112
= 1069 263
= 169 668
imp 1071 89
all 1072
imp 1073 89
imp 1074 390
all 1075
all 1076
= 395 277
imp 1078 89
all 1079
imp 1080 89
+ 282 263
= 17 1082
imp 1083 89
all 1084
imp 1085 89
imp 1086 89
imp 1081 1087
imp 1088 89
imp 1089 89
imp 1077 1090
imp 1091 89
imp 1092 89
imp 350 1093
imp 1094 89
imp 1095 89
all 1096
imp 1097 89
imp 1098 89
all 1099
imp 1100 89
= 169 291
imp 1102 89
all 1103
imp 1104 89
imp 1105 390
all 1106
all 1107
s 499
* 1109 5
s 1110
= 433 1111
imp 1112 89
all 1113
imp 1114 89
* 1 1111
+ 1116 127
= 17 1117
imp 1118 89
all 1119
imp 1120 89
imp 1121 89
imp 1115 1122
imp 1123 89
imp 1124 89
imp 1108 1125
imp 1126 89
imp 1127 89
imp 350 1128
imp 1129 89
imp 1130 89
all 1131
imp 1132 89
imp 1133 89
all 1134
imp 1135 89
* 59 0
= 1137 17
imp 1138 89
imp 498 1139
imp 1140 89
imp 1141 89
imp 1136 1142
imp 1143 89
imp 1144 89
imp 1101 1145
imp 1146 89
imp 1147 89
imp 1070 1148
imp 1149 89
imp 1150 89
all 1151
imp 1152 89
imp 1153 89
all 1154
imp 1155 89
imp 1156 89
all 1157
imp 1158 89
imp 1159 89
all 1160
imp 1161 89
imp 204 1162
imp 1163 89
imp 1068 1164
imp 1165 89
imp 186 1166
all 1167
all 1168
= 169 0
imp 1170 89
all 1171
imp 1172 89
imp 1173 390
all 1174
all 1175
imp 350 89
imp 1176 1177
imp 1178 89
imp 1179 89
imp 350 1180
imp 1181 89
imp 1182 89
all 1183
imp 1184 89
imp 1185 89
all 1186
imp 1187 89
= 231 17
imp 1189 89
all 1190
imp 1191 89
= 231 5
imp 1193 89
all 1194
imp 1195 89
= 231 69
imp 1197 89
all 1198
imp 1199 89
imp 1196 1200
imp 1192 1201
all 1202
all 1203
* 112 1
= 1205 17
imp 1206 89
all 1207
imp 1208 89
= 1205 69
imp 1210 89
all 1211
imp 1212 89
imp 1209 1213
all 1214
all 1215
all 1216
imp 173 108
all 1218
all 1219
= 25 69
imp 1221 89
all 1222
imp 1223 89
imp 1196 1224
all 1225
all 1226
= 8 112
imp 1228 89
all 1229
imp 1230 89
= 59 17
imp 1232 89
all 1233
imp 1234 89
imp 1231 1235
imp 1196 1236
all 1237
imp 121 89
imp 1238 1239
imp 1240 89
imp 1241 89
imp 1196 1242
imp 1243 89
imp 1244 89
all 1245
imp 1246 89
all 1247
all 1248
= 7 256
imp 1250 89
all 1251
imp 1252 89
* 256 1
+ 1254 5
= 1255 17
imp 1256 89
all 1257
imp 1258 89
imp 1259 89
imp 1253 1260
imp 1261 89
imp 1262 89
all 1263
imp 1264 89
all 1265
all 1266
* 357 1
+ 1268 5
= 1269 127
imp 1270 89
all 1271
imp 1272 89
imp 1273 89
imp 361 1274
imp 1275 89
imp 1276 370
all 1277
all 1278
all 1279
all 1280
imp 370 89
all 1282
imp 1283 89
all 1284
all 1285
all 1286
imp 1196 197
all 1288
* 5 5
* 5 1290
s 1291
= 58 1292
imp 1293 89
all 1294
imp 1295 89
imp 1196 1296
all 1297
* 714 59
* 148 70
= 1299 1300
all 1301
all 1302
all 1303
all 1304
= 231 127
imp 1306 89
all 1307
imp 1308 89
= 8 127
imp 1310 89
all 1311
imp 1312 89
= 59 263
imp 1314 89
all 1315
imp 1316 89
imp 1313 1317
imp 1196 1318
all 1319
= 7 17
imp 1321 89
all 1322
imp 1323 89
* 168 263
s 1325
* 1326 5
* 256 263
s 1328
* 1329 1
s 1330
= 1327 1331
imp 1332 89
all 1333
imp 1334 89
imp 1335 89
all 1336
imp 1337 89
imp 1324 1338
imp 1056 1339
imp 1320 1340
imp 1309 1341
all 1342
all 1343
all 1344
all 1345
s 70
* 5 1347
+ 1348 1
* 17 1349
s 1350
s 69
* 1352 1347
= 1351 1353
all 1354
all 1355
all 1356
= 59 112
imp 1358 89
all 1359
imp 1360 89
imp 204 1361
imp 1196 1362
all 1363
= 7 112
imp 1365 89
all 1366
imp 1367 89
* 6 127
s 1369
* 1370 1
* 258 17
s 1372
= 1371 1373
imp 1374 89
all 1375
imp 1376 89
imp 1368 1377
all 1378
imp 1379 89
all 1380
imp 1381 89
imp 1364 1382
imp 1192 1383
all 1384
all 1385
s 1254
+ 714 5
* 1387 1388
+ 17 1389
* 1 1388
+ 1391 17
* 1392 256
+ 1393 5
= 1390 1394
all 1395
all 1396
all 1397
all 1398
* 258 1
= 1400 5
imp 1401 89
all 1402
imp 1403 89
+ 263 5
= 1405 265
imp 1406 89
all 1407
imp 1408 89
imp 1409 89
imp 262 1410
imp 1411 89
imp 1404 1412
imp 272 1413
all 1414
all 1415
all 1416
all 1417
all 1418
= 231 112
imp 1420 89
all 1421
imp 1422 89
= 59 127
imp 1424 89
all 1425
imp 1426 89
imp 1231 1427
imp 1196 1428
all 1429
= 5 265
imp 1431 89
all 1432
imp 1433 89
imp 1434 89
imp 262 1435
imp 1436 89
= 169 263
imp 1438 89
all 1439
imp 1440 89
* 168 470
s 1442
= 7 1443
imp 1444 89
all 1445
imp 1446 89
* 1 1443
+ 1448 5
= 499 1449
imp 1450 89
all 1451
imp 1452 89
imp 1453 89
imp 1447 1454
imp 1455 89
= 112 1449
imp 1457 89
all 1458
imp 1459 89
imp 1460 89
imp 1447 1461
imp 1462 89
imp 1456 1463
imp 1441 1464
all 1465
all 1466
imp 1467 89
imp 1437 1468
imp 1469 89
imp 1470 89
all 1471
imp 1472 89
imp 1231 1473
imp 1430 1474
imp 1423 1475
all 1476
all 1477
all 1478
all 1479
imp 370 1313
all 1481
all 1482
all 1483
all 1484
imp 200 1324
all 1486
all 1487
= 433 394
imp 1489 89
all 1490
imp 1491 89
* 432 5
+ 1493 112
= 1494 263
* 432 1
+ 1496 17
= 1497 263
imp 1498 204
imp 1495 1499
imp 1492 1500
all 1501
all 1502
all 1503
all 1504
all 1505
all 1506
= 169 256
imp 1508 89
all 1509
imp 1510 89
+ 1254 17
= 1512 127
imp 1513 89
all 1514
imp 1515 89
imp 1516 89
imp 1511 1517
imp 1518 89
= 1255 127
imp 1520 89
all 1521
imp 1522 89
imp 1523 89
imp 1253 1524
imp 1525 89
imp 1526 104
imp 1519 1527
all 1528
all 1529
all 1530
all 1531
imp 370 1276
all 1533
all 1534
all 1535
all 1536
= 7 258
imp 1538 89
all 1539
imp 1540 89
+ 264 5
= 263 1542
imp 1543 89
all 1544
imp 1545 89
imp 1546 89
imp 1541 1547
imp 1548 89
imp 1549 104
imp 272 1550
all 1551
all 1552
all 1553
all 1554
all 1555
= 128 5
imp 1557 89
all 1558
imp 1559 89
* 168 127
s 1561
= 7 1562
imp 1563 89
all 1564
imp 1565 89
* 1 1562
+ 1567 5
= 112 1568
imp 1569 89
all 1570
imp 1571 89
imp 1572 89
imp 1566 1573
imp 1574 89
imp 1456 1575
imp 1441 1576
all 1577
all 1578
imp 1579 89
all 1580
imp 1581 89
imp 1560 1582
imp 1238 1583
imp 1196 1584
all 1585
all 1586
all 1587
all 1588
s 1493
= 273 1590
imp 1591 89
all 1592
imp 1593 89
* 1 1590
+ 1595 112
= 17 1596
imp 1597 89
all 1598
imp 1599 89
imp 1600 89
imp 1594 1601
imp 1602 89
= 169 470
imp 1604 89
all 1605
imp 1606 89
* 168 499
s 1608
= 7 1609
imp 1610 89
all 1611
imp 1612 89
* 1 1609
+ 1614 5
= 274 1615
imp 1616 89
all 1617
imp 1618 89
imp 1619 89
imp 1613 1620
imp 1621 89
imp 1622 370
imp 1607 1623
all 1624
all 1625
imp 1626 89
imp 1603 1627
imp 1628 89
imp 1629 89
all 1630
imp 1631 89
imp 1632 89
all 1633
imp 1634 89
all 1635
all 1636
all 1637
all 1638
* 168 274
s 1640
= 7 1641
imp 1642 89
all 1643
imp 1644 89
* 1 1641
+ 1646 5
= 291 1647
imp 1648 89
all 1649
imp 1650 89
imp 1651 89
imp 1645 1652
imp 1653 89
imp 1654 1456
imp 1441 1655
all 1656
all 1657
= 169 112
imp 1659 89
all 1660
imp 1661 89
= 263 1568
imp 1663 89
all 1664
imp 1665 89
imp 1666 89
imp 1566 1667
imp 1668 89
imp 1669 1456
imp 1662 1670
imp 1658 1671
all 1672
all 1673
all 1674
all 1675
all 1676
all 1677
all 1678
imp 1607 390
all 1680
all 1681
imp 1603 89
imp 1682 1683
imp 1684 89
imp 1685 89
imp 350 1686
imp 1687 89
imp 1688 89
all 1689
imp 1690 89
imp 1691 89
all 1692
imp 1693 89
= 169 471
imp 1695 89
all 1696
imp 1697 89
imp 1698 390
all 1699
all 1700
* 432 112
s 1702
+ 1703 1
s 432
* 1705 5
s 1706
= 1704 1707
imp 1708 89
all 1709
imp 1710 89
* 1 1707
+ 1712 1702
= 17 1713
imp 1714 89
all 1715
imp 1716 89
imp 1717 89
imp 1711 1718
imp 1719 89
imp 1720 89
imp 1701 1721
imp 1722 89
imp 1723 89
imp 350 1724
imp 1725 89
imp 1726 89
all 1727
imp 1728 89
imp 1729 89
all 1730
imp 1731 89
imp 1694 1732
all 1733
all 1734
imp 1694 89
all 1736
imp 1737 89
all 1738
+ 263 112
= 1740 470
= 169 541
imp 1742 89
all 1743
imp 1744 89
imp 1745 390
all 1746
all 1747
s 291
* 1749 5
s 1750
= 395 1751
imp 1752 89
all 1753
imp 1754 89
* 1 1751
+ 1756 263
= 17 1757
imp 1758 89
all 1759
imp 1760 89
imp 1761 89
imp 1755 1762
imp 1763 89
imp 1764 89
imp 1748 1765
imp 1766 89
imp 1767 89
imp 350 1768
imp 1769 89
imp 1770 89
all 1771
imp 1772 89
imp 1773 89
all 1774
imp 1775 89
= 433 277
imp 1777 89
all 1778
imp 1779 89
+ 282 127
= 17 1781
imp 1782 89
all 1783
imp 1784 89
imp 1785 89
imp 1780 1786
imp 1787 89
imp 1788 89
imp 1077 1789
imp 1790 89
imp 1791 89
imp 350 1792
imp 1793 89
imp 1794 89
all 1795
imp 1796 89
imp 1797 89
all 1798
imp 1799 89
* 59 127
= 1801 17
+ 1109 1
= 1803 470
imp 1804 89
all 1805
imp 1806 89
imp 1807 320
+ 470 1
= 1809 499
imp 1810 89
all 1811
imp 1812 89
+ 291 112
= 1814 668
= 169 978
imp 1816 89
all 1817
imp 1818 89
imp 1819 390
all 1820
all 1821
* 697 5
s 1823
= 395 1824
imp 1825 89
all 1826
imp 1827 89
* 1 1824
+ 1829 263
= 17 1830
imp 1831 89
all 1832
imp 1833 89
imp 1834 89
imp 1828 1835
imp 1836 89
imp 1837 89
imp 1822 1838
imp 1839 89
imp 1840 89
imp 350 1841
imp 1842 89
imp 1843 89
all 1844
imp 1845 89
imp 1846 89
all 1847
imp 1848 89
= 169 586
imp 1850 89
all 1851
imp 1852 89
imp 1853 390
all 1854
all 1855
s 310
* 1857 5
s 1858
= 433 1859
imp 1860 89
all 1861
imp 1862 89
* 1 1859
+ 1864 127
= 17 1865
imp 1866 89
all 1867
imp 1868 89
imp 1869 89
imp 1863 1870
imp 1871 89
imp 1872 89
imp 1856 1873
imp 1874 89
imp 1875 89
imp 350 1876
imp 1877 89
imp 1878 89
all 1879
imp 1880 89
imp 1881 89
all 1882
imp 1883 89
* 59 274
= 1885 17
imp 1886 89
imp 498 1887
imp 1888 89
imp 1889 89
imp 1884 1890
imp 1891 89
imp 1892 89
imp 1849 1893
imp 1894 89
imp 1895 89
imp 1815 1896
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
imp 1907 89
all 1908
imp 1909 89
imp 1813 1910
imp 1911 89
imp 1808 1912
imp 1913 89
imp 1802 1914
imp 498 1915
imp 1800 1916
imp 1776 1917
imp 1741 1918
all 1919
all 1920
all 1921
all 1922
all 1923
all 1924
all 1925
= 51 0
imp 255 1927
+ 0 112
= 1929 127
= 395 1111
imp 1931 89
all 1932
imp 1933 89
+ 1116 263
= 17 1935
imp 1936 89
all 1937
imp 1938 89
imp 1939 89
imp 1934 1940
imp 1941 89
imp 1942 89
imp 1108 1943
imp 1944 89
imp 1945 89
imp 350 1946
imp 1947 89
imp 1948 89
all 1949
imp 1950 89
imp 1951 89
all 1952
imp 1953 89
= 433 238
imp 1955 89
all 1956
imp 1957 89
+ 243 127
= 17 1959
imp 1960 89
all 1961
imp 1962 89
imp 1963 89
imp 1958 1964
imp 1965 89
imp 1966 89
imp 1176 1967
imp 1968 89
imp 1969 89
imp 350 1970
imp 1971 89
imp 1972 89
all 1973
imp 1974 89
imp 1975 89
all 1976
imp 1977 89
* 59 51
= 1979 17
imp 1980 89
imp 498 1981
imp 1982 89
imp 1983 89
imp 1978 1984
imp 1985 89
imp 1986 89
imp 1954 1987
imp 1988 89
imp 1989 89
imp 1930 1990
imp 1991 89
imp 1992 89
all 1993
imp 1994 89
imp 1995 89
all 1996
imp 1997 89
imp 1998 89
all 1999
imp 2000 89
imp 2001 89
all 2002
imp 2003 89
imp 97 2004
imp 2005 89
imp 1928 2006
imp 2007 89
all 2008
imp 186 89
imp 2010 204
all 2011
all 2012
= 273 238
imp 2014 89
all 2015
imp 2016 89
+ 243 112
= 17 2018
imp 2019 89
all 2020
imp 2021 89
imp 2022 89
imp 2017 2023
imp 2024 89
imp 2025 89
imp 1176 2026
imp 2027 89
imp 2028 89
imp 350 2029
imp 2030 89
imp 2031 89
all 2032
imp 2033 89
imp 2034 89
all 2035
imp 2036 89
= 1 51
imp 2037 2038
all 2039
= 273 1707
imp 2041 89
all 2042
imp 2043 89
+ 1712 112
= 17 2045
imp 2046 89
all 2047
imp 2048 89
imp 2049 89
imp 2044 2050
imp 2051 89
imp 2052 89
imp 1701 2053
imp 2054 89
imp 2055 89
imp 350 2056
imp 2057 89
imp 2058 89
all 2059
imp 2060 89
imp 2061 89
all 2062
imp 2063 89
= 169 499
imp 2065 89
all 2066
imp 2067 89
imp 2068 390
all 2069
all 2070
* 394 5
s 2072
= 273 2073
imp 2074 89
all 2075
imp 2076 89
* 1 2073
+ 2078 112
= 17 2079
imp 2080 89
all 2081
imp 2082 89
imp 2083 89
imp 2077 2084
imp 2085 89
imp 2086 89
imp 2071 2087
imp 2088 89
imp 2089 89
imp 350 2090
imp 2091 89
imp 2092 89
all 2093
imp 2094 89
imp 2095 89
all 2096
imp 2097 89
* 168 1
= 5 2099
imp 2100 89
imp 2098 2101
imp 2102 89
imp 2103 89
all 2104
imp 2105 89
imp 2064 2106
all 2107
all 2108
= 433 2073
imp 2110 89
all 2111
imp 2112 89
+ 2078 127
= 17 2114
imp 2115 89
all 2116
imp 2117 89
imp 2118 89
imp 2113 2119
imp 2120 89
imp 2121 89
imp 2071 2122
imp 2123 89
imp 2124 89
imp 350 2125
imp 2126 89
imp 2127 89
all 2128
imp 2129 89
imp 2130 89
all 2131
imp 2132 89
imp 2098 104
imp 2133 2134
all 2135
all 2136
all 2137
imp 498 1802
imp 1800 2139
imp 1776 2140
imp 1741 2141
imp 1914 2142
all 2143
all 2144
all 2145
all 2146
all 2147
all 2148
all 2149
+ 256 17
= 2151 127
= 395 127
imp 2153 89
all 2154
imp 2155 89
= 5 0
imp 2156 2157
= 128 263
imp 2159 89
all 2160
imp 2161 89
+ 499 112
= 2163 274
imp 648 390
all 2165
all 2166
imp 2167 685
imp 2168 89
imp 2169 89
imp 350 2170
imp 2171 89
imp 2172 89
all 2173
imp 2174 89
imp 2175 89
all 2176
imp 2177 89
* 59 263
= 2179 17
imp 2180 89
imp 498 2181
imp 2182 89
imp 2183 89
imp 2178 2184
imp 2185 89
imp 2186 89
imp 578 2187
imp 2188 89
imp 2189 89
imp 2164 2190
imp 2191 89
imp 2192 89
all 2193
imp 2194 89
imp 2195 89
all 2196
imp 2197 89
imp 2198 89
all 2199
imp 2200 89
imp 2201 89
all 2202
imp 2203 89
imp 2162 2204
imp 2205 89
imp 2158 2206
imp 2207 89
= 395 432
imp 2209 89
all 2210
imp 2211 89
imp 2212 191
= 433 263
imp 2214 89
all 2215
imp 2216 89
+ 1109 112
= 2218 274
= 169 1857
imp 2220 89
all 2221
imp 2222 89
imp 2223 390
all 2224
all 2225
s 669
* 2227 5
s 2228
= 433 2229
imp 2230 89
all 2231
imp 2232 89
* 1 2229
+ 2234 127
= 17 2235
imp 2236 89
all 2237
imp 2238 89
imp 2239 89
imp 2233 2240
imp 2241 89
imp 2242 89
imp 2226 2243
imp 2244 89
imp 2245 89
imp 350 2246
imp 2247 89
imp 2248 89
all 2249
imp 2250 89
imp 2251 89
all 2252
imp 2253 89
imp 1802 89
imp 498 2255
imp 2256 89
imp 2257 89
imp 2254 2258
imp 2259 89
imp 2260 89
imp 578 2261
imp 2262 89
imp 2263 89
imp 2219 2264
imp 2265 89
imp 2266 89
all 2267
imp 2268 89
imp 2269 89
all 2270
imp 2271 89
imp 2272 89
all 2273
imp 2274 89
imp 2275 89
all 2276
imp 2277 89
imp 2217 2278
imp 2279 89
imp 2213 2280
imp 2281 89
s 394
+ 2283 1
= 2284 432
imp 2285 89
all 2286
imp 2287 89
imp 2288 216
= 2218 275
= 169 697
imp 2291 89
all 2292
imp 2293 89
imp 2294 390
all 2295
all 2296
s 551
* 2298 5
s 2299
= 395 2300
imp 2301 89
all 2302
imp 2303 89
* 1 2300
+ 2305 263
= 17 2306
imp 2307 89
all 2308
imp 2309 89
imp 2310 89
imp 2304 2311
imp 2312 89
imp 2313 89
imp 2297 2314
imp 2315 89
imp 2316 89
imp 350 2317
imp 2318 89
imp 2319 89
all 2320
imp 2321 89
imp 2322 89
all 2323
imp 2324 89
+ 263 127
* 59 2326
= 2327 17
imp 2328 89
imp 498 2329
imp 2330 89
imp 2331 89
imp 2254 2332
imp 2333 89
imp 2334 89
imp 2325 2335
imp 2336 89
imp 2337 89
imp 2290 2338
imp 2339 89
imp 2340 89
all 2341
imp 2342 89
imp 2343 89
all 2344
imp 2345 89
imp 2346 89
all 2347
imp 2348 89
imp 2349 89
all 2350
imp 2351 89
imp 1492 2352
imp 2353 89
imp 2289 2354
imp 2355 89
imp 2282 2356
imp 2208 2357
imp 2152 2358
all 2359
all 2360
all 2361
all 2362
all 2363
imp 1694 1196
all 2365
all 2366
= 273 17
imp 2368 89
all 2369
imp 2370 89
imp 2371 191
imp 1800 2258
imp 2373 89
imp 2374 89
imp 1776 2375
imp 2376 89
imp 2377 89
imp 1741 2378
imp 2379 89
imp 2380 89
all 2381
imp 2382 89
imp 2383 89
all 2384
imp 2385 89
imp 2386 89
all 2387
imp 2388 89
imp 2389 89
all 2390
imp 2391 89
imp 1056 2392
imp 2393 89
imp 2372 2394
imp 2395 89
imp 2396 191
imp 2371 2397
all 2398
all 2399
all 2400
= 433 112
imp 2402 89
all 2403
imp 2404 89
imp 2405 2157
= 113 127
imp 2407 89
all 2408
imp 2409 89
= 828 499
= 395 671
imp 2412 89
all 2413
imp 2414 89
+ 676 263
= 17 2416
imp 2417 89
all 2418
imp 2419 89
imp 2420 89
imp 2415 2421
imp 2422 89
imp 2423 89
imp 2167 2424
imp 2425 89
imp 2426 89
imp 350 2427
imp 2428 89
imp 2429 89
all 2430
imp 2431 89
imp 2432 89
all 2433
imp 2434 89
= 433 1751
imp 2436 89
all 2437
imp 2438 89
+ 1756 127
= 17 2440
imp 2441 89
all 2442
imp 2443 89
imp 2444 89
imp 2439 2445
imp 2446 89
imp 2447 89
imp 1748 2448
imp 2449 89
imp 2450 89
imp 350 2451
imp 2452 89
imp 2453 89
all 2454
imp 2455 89
imp 2456 89
all 2457
imp 2458 89
imp 2459 2184
imp 2460 89
imp 2461 89
imp 2435 2462
imp 2463 89
imp 2464 89
imp 2411 2465
imp 2466 89
imp 2467 89
all 2468
imp 2469 89
imp 2470 89
all 2471
imp 2472 89
imp 2473 89
all 2474
imp 2475 89
imp 2476 89
all 2477
imp 2478 89
imp 2410 2479
imp 2480 89
imp 2406 2481
imp 2482 89
imp 2405 191
imp 2459 2258
imp 2485 89
imp 2486 89
imp 2435 2487
imp 2488 89
imp 2489 89
imp 2411 2490
imp 2491 89
imp 2492 89
all 2493
imp 2494 89
imp 2495 89
all 2496
imp 2497 89
imp 2498 89
all 2499
imp 2500 89
imp 2501 89
all 2502
imp 2503 89
imp 2410 2504
imp 2505 89
imp 2484 2506
imp 2507 89
imp 2508 104
imp 2483 2509
all 2510
all 2511
all 2512
all 2513
imp 180 1927
= 1069 127
imp 1136 1984
imp 2517 89
imp 2518 89
imp 1954 2519
imp 2520 89
imp 2521 89
imp 2516 2522
imp 2523 89
imp 2524 89
all 2525
imp 2526 89
imp 2527 89
all 2528
imp 2529 89
imp 2530 89
all 2531
imp 2532 89
imp 2533 89
all 2534
imp 2535 89
imp 92 2536
imp 2537 89
imp 2515 2538
imp 2539 89
all 2540
= 433 256
imp 2542 89
all 2543
imp 2544 89
imp 2545 191
= 273 127
imp 2547 89
all 2548
imp 2549 89
+ 471 112
= 2551 499
= 169 551
imp 2553 89
all 2554
imp 2555 89
imp 2556 390
all 2557
all 2558
s 1749
* 2560 5
s 2561
= 433 2562
imp 2563 89
all 2564
imp 2565 89
* 1 2562
+ 2567 127
= 17 2568
imp 2569 89
all 2570
imp 2571 89
imp 2572 89
imp 2566 2573
imp 2574 89
imp 2575 89
imp 2559 2576
imp 2577 89
imp 2578 89
imp 350 2579
imp 2580 89
imp 2581 89
all 2582
imp 2583 89
imp 2584 89
all 2585
imp 2586 89
imp 2587 2258
imp 2588 89
imp 2589 89
imp 2435 2590
imp 2591 89
imp 2592 89
imp 2552 2593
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
imp 2550 2607
imp 2608 89
imp 2546 2609
imp 2610 89
+ 1705 1
= 2612 256
imp 2613 89
all 2614
imp 2615 89
imp 2616 216
= 273 432
imp 2618 89
all 2619
imp 2620 89
= 2551 1109
= 395 2229
imp 2623 89
all 2624
imp 2625 89
+ 2234 263
= 17 2627
imp 2628 89
all 2629
imp 2630 89
imp 2631 89
imp 2626 2632
imp 2633 89
imp 2634 89
imp 2226 2635
imp 2636 89
imp 2637 89
imp 350 2638
imp 2639 89
imp 2640 89
all 2641
imp 2642 89
imp 2643 89
all 2644
imp 2645 89
imp 2587 2332
imp 2647 89
imp 2648 89
imp 2646 2649
imp 2650 89
imp 2651 89
imp 2622 2652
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
imp 2621 2666
imp 2667 89
imp 2617 2668
imp 2669 89
imp 2611 2670
imp 2483 2671
all 2672
all 2673
all 2674
all 2675
imp 2396 89
all 2677
imp 2678 89
all 2679
all 2680
* 5 263
s 2682
+ 2683 1
= 2684 376
imp 2685 89
all 2686
imp 2687 89
+ 381 2682
= 127 2689
imp 2690 89
all 2691
imp 2692 89
imp 2693 89
imp 2688 2694
imp 2695 89
imp 370 2696
imp 1173 2697
all 2698
all 2699
imp 2700 1177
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
all 2711
* 5 499
s 2713
+ 2714 1
= 2715 376
imp 2716 89
all 2717
imp 2718 89
+ 381 2713
= 127 2720
imp 2721 89
all 2722
imp 2723 89
imp 2724 89
imp 2719 2725
imp 2726 89
imp 370 2727
imp 1607 2728
all 2729
all 2730
imp 2731 1683
imp 2732 89
imp 2733 89
imp 350 2734
imp 2735 89
imp 2736 89
all 2737
imp 2738 89
imp 2739 89
all 2740
imp 2741 89
imp 1698 2728
all 2743
all 2744
* 112 263
s 2746
+ 2747 1
= 2748 1707
imp 2749 89
all 2750
imp 2751 89
+ 1712 2746
= 17 2753
imp 2754 89
all 2755
imp 2756 89
imp 2757 89
imp 2752 2758
imp 2759 89
imp 2760 89
imp 2745 2761
imp 2762 89
imp 2763 89
imp 350 2764
imp 2765 89
imp 2766 89
all 2767
imp 2768 89
imp 2769 89
all 2770
imp 2771 89
imp 2742 2772
all 2773
all 2774
all 2775
imp 2742 89
all 2777
imp 2778 89
all 2779
all 2780
+ 112 17
s 2782
+ 2783 1
= 2784 263
imp 2785 89
all 2786
imp 2787 89
= 536 668
imp 2789 89
all 2790
imp 2791 89
+ 499 127
= 2793 291
imp 2792 2794
+ 668 1
= 2796 274
imp 2797 89
all 2798
imp 2799 89
imp 2800 320
imp 2801 89
imp 2795 2802
imp 2803 89
+ 669 1
= 2805 274
imp 2806 89
all 2807
imp 2808 89
imp 2809 331
= 542 299
= 169 305
imp 2812 89
all 2813
imp 2814 89
imp 2815 390
all 2816
all 2817
s 333
* 2819 5
s 2820
= 395 2821
imp 2822 89
all 2823
imp 2824 89
* 1 2821
+ 2826 263
= 17 2827
imp 2828 89
all 2829
imp 2830 89
imp 2831 89
imp 2825 2832
imp 2833 89
imp 2834 89
imp 2818 2835
imp 2836 89
imp 2837 89
imp 350 2838
imp 2839 89
imp 2840 89
all 2841
imp 2842 89
imp 2843 89
all 2844
imp 2845 89
imp 614 505
imp 2847 89
imp 2848 89
imp 2846 2849
imp 2850 89
imp 2851 89
imp 2811 2852
imp 2853 89
imp 2854 89
all 2855
imp 2856 89
imp 2857 89
all 2858
imp 2859 89
imp 2860 89
all 2861
imp 2862 89
imp 2863 89
all 2864
imp 2865 89
imp 2792 2866
imp 2867 89
imp 2810 2868
imp 2869 89
= 395 499
imp 2871 89
all 2872
imp 2873 89
imp 2874 534
+ 499 1
= 2876 263
imp 2877 89
all 2878
imp 2879 89
+ 668 112
= 2881 274
= 433 1824
imp 2883 89
all 2884
imp 2885 89
+ 1829 127
= 17 2887
imp 2888 89
all 2889
imp 2890 89
imp 2891 89
imp 2886 2892
imp 2893 89
imp 2894 89
imp 1822 2895
imp 2896 89
imp 2897 89
imp 350 2898
imp 2899 89
imp 2900 89
all 2901
imp 2902 89
imp 2903 89
all 2904
imp 2905 89
imp 2906 620
imp 2907 89
imp 2908 89
imp 578 2909
imp 2910 89
imp 2911 89
imp 2882 2912
imp 2913 89
imp 2914 89
all 2915
imp 2916 89
imp 2917 89
all 2918
imp 2919 89
imp 2920 89
all 2921
imp 2922 89
imp 2923 89
all 2924
imp 2925 89
imp 2880 2926
imp 2927 89
imp 2875 2928
imp 2929 89
* 5 299
s 2931
+ 2932 1
= 2933 376
imp 2934 89
all 2935
imp 2936 89
+ 381 2931
= 127 2938
imp 2939 89
all 2940
imp 2941 89
imp 2942 89
imp 2937 2943
imp 2944 89
imp 370 2945
imp 1745 2946
all 2947
all 2948
imp 2949 2448
imp 2950 89
imp 2951 89
imp 350 2952
imp 2953 89
imp 2954 89
all 2955
imp 2956 89
imp 2957 89
all 2958
imp 2959 89
* 275 541
s 2961
= 7 2962
imp 2963 89
all 2964
imp 2965 89
* 1 2962
+ 2967 5
= 310 2968
imp 2969 89
all 2970
imp 2971 89
imp 2972 89
imp 2966 2973
imp 2974 89
imp 2975 718
imp 2976 89
imp 2977 89
imp 2960 2978
imp 2979 89
imp 2980 89
imp 2930 2981
imp 2982 89
imp 2983 89
imp 2870 2984
imp 2985 89
imp 2986 89
imp 2804 2987
imp 2988 89
imp 2989 89
all 2990
imp 2991 89
imp 2992 89
all 2993
imp 2994 89
imp 2995 89
all 2996
imp 2997 89
imp 2998 89
all 2999
imp 3000 89
imp 3001 89
all 3002
imp 3003 89
imp 2788 3004
imp 2788 89
imp 3006 191
imp 3007 89
imp 3005 3008
imp 3009 89
imp 3010 89
all 3011
imp 3012 89
all 3013
all 3014
all 3015
all 3016
all 3017
all 3018
= 7 470
imp 3020 89
all 3021
imp 3022 89
s 1814
+ 3024 1
= 3025 541
imp 3026 89
all 3027
imp 3028 89
+ 586 1
= 3030 333
imp 3031 89
all 3032
imp 3033 89
+ 299 127
= 3035 978
imp 3034 3036
+ 333 1
= 3038 586
imp 3039 89
all 3040
imp 3041 89
imp 3042 320
imp 3043 89
imp 3037 3044
imp 3045 89
+ 2819 1
= 3047 586
imp 3048 89
all 3049
imp 3050 89
imp 3051 331
+ 312 112
= 3053 434
= 169 396
imp 3055 89
all 3056
imp 3057 89
imp 3058 390
all 3059
all 3060
v n22
s 3062
* 3063 5
s 3064
= 395 3065
imp 3066 89
all 3067
imp 3068 89
* 1 3065
+ 3070 263
= 17 3071
imp 3072 89
all 3073
imp 3074 89
imp 3075 89
imp 3069 3076
imp 3077 89
imp 3078 89
imp 3061 3079
imp 3080 89
imp 3081 89
imp 350 3082
imp 3083 89
imp 3084 89
all 3085
imp 3086 89
imp 3087 89
all 3088
imp 3089 89
= 169 3062
imp 3091 89
all 3092
imp 3093 89
imp 3094 390
all 3095
all 3096
s 704
* 3098 5
s 3099
= 433 3100
imp 3101 89
all 3102
imp 3103 89
* 1 3100
+ 3105 127
= 17 3106
imp 3107 89
all 3108
imp 3109 89
imp 3110 89
imp 3104 3111
imp 3112 89
imp 3113 89
imp 3097 3114
imp 3115 89
imp 3116 89
imp 350 3117
imp 3118 89
imp 3119 89
all 3120
imp 3121 89
imp 3122 89
all 3123
imp 3124 89
imp 3125 505
imp 3126 89
imp 3127 89
imp 3090 3128
imp 3129 89
imp 3130 89
imp 3054 3131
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
imp 3142 89
all 3143
imp 3144 89
imp 3034 3145
imp 3146 89
imp 3052 3147
imp 3148 89
* 5 434
s 3150
+ 3151 1
= 3152 376
imp 3153 89
all 3154
imp 3155 89
+ 381 3150
= 127 3157
imp 3158 89
all 3159
imp 3160 89
imp 3161 89
imp 3156 3162
imp 3163 89
imp 370 3164
imp 648 3165
all 3166
all 3167
imp 3168 685
imp 3169 89
imp 3170 89
imp 350 3171
imp 3172 89
imp 3173 89
all 3174
imp 3175 89
imp 3176 89
all 3177
imp 3178 89
* 587 312
s 3180
= 7 3181
imp 3182 89
all 3183
imp 3184 89
* 1 3181
+ 3186 5
= 305 3187
imp 3188 89
all 3189
imp 3190 89
imp 3191 89
imp 3185 3192
imp 3193 89
imp 3194 718
imp 3195 89
imp 3196 89
imp 3179 3197
imp 3198 89
imp 3199 89
imp 644 3200
imp 3201 89
imp 3202 89
imp 3149 3203
imp 3204 89
imp 3205 89
imp 3046 3206
imp 3207 89
imp 3208 89
all 3209
imp 3210 89
imp 3211 89
all 3212
imp 3213 89
imp 3214 89
all 3215
imp 3216 89
imp 3217 89
all 3218
imp 3219 89
imp 3220 89
all 3221
imp 3222 89
imp 3029 3223
imp 3029 89
imp 3225 191
imp 3226 89
imp 3224 3227
imp 3228 89
imp 3229 772
imp 3230 89
imp 3231 89
imp 272 3232
imp 3233 89
imp 3234 89
all 3235
imp 3236 89
imp 3237 89
all 3238
imp 3239 89
imp 3023 3240
all 3241
imp 3242 89
imp 2121 3243
imp 3244 89
imp 3245 89
imp 251 3246
imp 3247 89
imp 3248 89
all 3249
imp 3250 89
imp 3251 89
all 3252
imp 3253 89
s 1069
+ 3255 1
= 3256 470
imp 3257 89
all 3258
imp 3259 89
+ 291 1
= 3261 541
imp 3262 89
all 3263
imp 3264 89
+ 274 127
= 3266 668
imp 3265 3267
= 835 291
imp 3269 89
all 3270
imp 3271 89
imp 3272 320
imp 3273 89
imp 3268 3274
imp 3275 89
+ 551 1
= 3277 291
imp 3278 89
all 3279
imp 3280 89
imp 3281 331
+ 310 112
= 3283 586
= 395 892
imp 3285 89
all 3286
imp 3287 89
+ 897 263
= 17 3289
imp 3290 89
all 3291
imp 3292 89
imp 3293 89
imp 3288 3294
imp 3295 89
imp 3296 89
imp 889 3297
imp 3298 89
imp 3299 89
imp 350 3300
imp 3301 89
imp 3302 89
all 3303
imp 3304 89
imp 3305 89
all 3306
imp 3307 89
= 169 312
imp 3309 89
all 3310
imp 3311 89
imp 3312 390
all 3313
all 3314
s 978
* 3316 5
s 3317
= 433 3318
imp 3319 89
all 3320
imp 3321 89
* 1 3318
+ 3323 127
= 17 3324
imp 3325 89
all 3326
imp 3327 89
imp 3328 89
imp 3322 3329
imp 3330 89
imp 3331 89
imp 3315 3332
imp 3333 89
imp 3334 89
imp 350 3335
imp 3336 89
imp 3337 89
all 3338
imp 3339 89
imp 3340 89
all 3341
imp 3342 89
imp 3343 505
imp 3344 89
imp 3345 89
imp 3308 3346
imp 3347 89
imp 3348 89
imp 3284 3349
imp 3350 89
imp 3351 89
all 3352
imp 3353 89
imp 3354 89
all 3355
imp 3356 89
imp 3357 89
all 3358
imp 3359 89
imp 3360 89
all 3361
imp 3362 89
imp 3265 3363
imp 3364 89
imp 3282 3365
imp 3366 89
* 5 586
s 3368
+ 3369 1
= 3370 376
imp 3371 89
all 3372
imp 3373 89
+ 381 3368
= 127 3375
imp 3376 89
all 3377
imp 3378 89
imp 3379 89
imp 3374 3380
imp 3381 89
imp 370 3382
imp 648 3383
all 3384
all 3385
imp 3386 685
imp 3387 89
imp 3388 89
imp 350 3389
imp 3390 89
imp 3391 89
all 3392
imp 3393 89
imp 3394 89
all 3395
imp 3396 89
* 1749 310
s 3398
= 7 3399
imp 3400 89
all 3401
imp 3402 89
* 1 3399
+ 3404 5
= 299 3405
imp 3406 89
all 3407
imp 3408 89
imp 3409 89
imp 3403 3410
imp 3411 89
imp 3412 718
imp 3413 89
imp 3414 89
imp 3397 3415
imp 3416 89
imp 3417 89
imp 644 3418
imp 3419 89
imp 3420 89
imp 3367 3421
imp 3422 89
imp 3423 89
imp 3276 3424
imp 3425 89
imp 3426 89
all 3427
imp 3428 89
imp 3429 89
all 3430
imp 3431 89
imp 3432 89
all 3433
imp 3434 89
imp 3435 89
all 3436
imp 3437 89
imp 3438 89
all 3439
imp 3440 89
imp 3260 3441
imp 3260 89
imp 3443 191
imp 3444 89
imp 3442 3445
imp 3446 89
* 2283 5
s 3448
= 3256 3449
imp 3450 89
all 3451
imp 3452 89
* 1 3449
+ 3454 1069
= 17 3455
imp 3456 89
all 3457
imp 3458 89
imp 3459 89
imp 3453 3460
imp 3461 89
= 7 471
imp 3463 89
all 3464
imp 3465 89
imp 3466 3240
all 3467
imp 3468 89
imp 3462 3469
imp 3470 89
imp 3471 89
imp 251 3472
imp 3473 89
imp 3474 89
all 3475
imp 3476 89
imp 3477 89
all 3478
imp 3479 89
imp 3447 3480
imp 3254 3481
all 3482
all 3483
all 3484
all 3485
all 3486
all 3487
all 3488
all 3489
= 7 263
imp 3491 89
all 3492
imp 3493 89
= 298 668
imp 3495 89
all 3496
imp 3497 89
= 304 978
imp 3499 89
all 3500
imp 3501 89
= 311 586
imp 3502 3503
+ 978 1
= 3505 299
imp 3506 89
all 3507
imp 3508 89
imp 3509 320
imp 3510 89
imp 3504 3511
imp 3512 89
+ 3316 1
= 3514 299
imp 3515 89
all 3516
imp 3517 89
imp 3518 331
= 334 305
v n23
= 169 3521
imp 3522 89
all 3523
imp 3524 89
imp 3525 390
all 3526
all 3527
s 335
* 3529 5
s 3530
= 395 3531
imp 3532 89
all 3533
imp 3534 89
* 1 3531
+ 3536 263
= 17 3537
imp 3538 89
all 3539
imp 3540 89
imp 3541 89
imp 3535 3542
imp 3543 89
imp 3544 89
imp 3528 3545
imp 3546 89
imp 3547 89
imp 350 3548
imp 3549 89
imp 3550 89
all 3551
imp 3552 89
imp 3553 89
all 3554
imp 3555 89
imp 3556 508
imp 3557 89
imp 3558 89
imp 3520 3559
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
imp 3502 3573
imp 3574 89
imp 3519 3575
imp 3576 89
* 5 305
s 3578
+ 3579 1
= 3580 376
imp 3581 89
all 3582
imp 3583 89
+ 381 3578
= 127 3585
imp 3586 89
all 3587
imp 3588 89
imp 3589 89
imp 3584 3590
imp 3591 89
imp 370 3592
imp 648 3593
all 3594
all 3595
imp 3596 685
imp 3597 89
imp 3598 89
imp 350 3599
imp 3600 89
imp 3601 89
all 3602
imp 3603 89
imp 3604 89
all 3605
imp 3606 89
* 697 333
s 3608
= 7 3609
imp 3610 89
all 3611
imp 3612 89
* 1 3609
+ 3614 5
= 312 3615
imp 3616 89
all 3617
imp 3618 89
imp 3619 89
imp 3613 3620
imp 3621 89
imp 3622 718
imp 3623 89
imp 3624 89
imp 3607 3625
imp 3626 89
imp 3627 89
imp 644 3628
imp 3629 89
imp 3630 89
imp 3577 3631
imp 3632 89
imp 3633 89
imp 3513 3634
imp 3635 89
imp 3636 89
all 3637
imp 3638 89
imp 3639 89
all 3640
imp 3641 89
imp 3642 89
all 3643
imp 3644 89
imp 3645 89
all 3646
imp 3647 89
imp 3648 89
all 3649
imp 3650 89
imp 3498 3651
imp 3498 89
imp 3653 191
imp 3654 89
imp 3652 3655
imp 3656 89
imp 3657 772
imp 3658 89
imp 3659 89
imp 272 3660
imp 3661 89
imp 3662 89
all 3663
imp 3664 89
imp 3665 89
all 3666
imp 3667 89
imp 3494 3668
all 3669
imp 3670 89
imp 1603 3671
imp 3672 89
imp 3673 89
imp 251 3674
imp 3675 89
imp 3676 89
all 3677
imp 3678 89
imp 3679 89
all 3680
imp 3681 89
imp 3682 89
all 3683
imp 3684 89
all 3685
all 3686
all 3687
all 3688
all 3689
all 3690
= 273 553
imp 3692 89
all 3693
imp 3694 89
+ 558 112
= 17 3696
imp 3697 89
all 3698
imp 3699 89
imp 3700 89
imp 3695 3701
imp 3702 89
= 7 310
imp 3704 89
all 3705
imp 3706 89
= 298 333
imp 3708 89
all 3709
imp 3710 89
= 304 335
imp 3712 89
all 3713
imp 3714 89
= 311 704
imp 3715 3716
+ 335 1
= 3718 299
imp 3719 89
all 3720
imp 3721 89
imp 3722 320
imp 3723 89
imp 3717 3724
imp 3725 89
+ 3529 1
= 3727 299
imp 3728 89
all 3729
imp 3730 89
imp 3731 331
= 334 396
v n29
= 169 3734
imp 3735 89
all 3736
imp 3737 89
imp 3738 390
all 3739
all 3740
v n27
s 3742
* 3743 5
s 3744
= 395 3745
imp 3746 89
all 3747
imp 3748 89
* 1 3745
+ 3750 263
= 17 3751
imp 3752 89
all 3753
imp 3754 89
imp 3755 89
imp 3749 3756
imp 3757 89
imp 3758 89
imp 3741 3759
imp 3760 89
imp 3761 89
imp 350 3762
imp 3763 89
imp 3764 89
all 3765
imp 3766 89
imp 3767 89
all 3768
imp 3769 89
imp 3770 508
imp 3771 89
imp 3772 89
imp 3733 3773
imp 3774 89
imp 3775 89
all 3776
imp 3777 89
imp 3778 89
all 3779
imp 3780 89
imp 3781 89
all 3782
imp 3783 89
imp 3784 89
all 3785
imp 3786 89
imp 3715 3787
imp 3788 89
imp 3732 3789
imp 3790 89
* 5 396
s 3792
+ 3793 1
= 3794 376
imp 3795 89
all 3796
imp 3797 89
+ 381 3792
= 127 3799
imp 3800 89
all 3801
imp 3802 89
imp 3803 89
imp 3798 3804
imp 3805 89
imp 370 3806
imp 648 3807
all 3808
all 3809
imp 3810 685
imp 3811 89
imp 3812 89
imp 350 3813
imp 3814 89
imp 3815 89
all 3816
imp 3817 89
imp 3818 89
all 3819
imp 3820 89
* 697 3062
s 3822
= 7 3823
imp 3824 89
all 3825
imp 3826 89
* 1 3823
+ 3828 5
= 3521 3829
imp 3830 89
all 3831
imp 3832 89
imp 3833 89
imp 3827 3834
imp 3835 89
imp 3836 718
imp 3837 89
imp 3838 89
imp 3821 3839
imp 3840 89
imp 3841 89
imp 644 3842
imp 3843 89
imp 3844 89
imp 3791 3845
imp 3846 89
imp 3847 89
imp 3726 3848
imp 3849 89
imp 3850 89
all 3851
imp 3852 89
imp 3853 89
all 3854
imp 3855 89
imp 3856 89
all 3857
imp 3858 89
imp 3859 89
all 3860
imp 3861 89
imp 3862 89
all 3863
imp 3864 89
imp 3711 3865
imp 3711 89
imp 3867 191
imp 3868 89
imp 3866 3869
imp 3870 89
imp 3871 772
imp 3872 89
imp 3873 89
imp 272 3874
imp 3875 89
imp 3876 89
all 3877
imp 3878 89
imp 3879 89
all 3880
imp 3881 89
imp 3707 3882
all 3883
imp 3884 89
imp 3703 3885
imp 3886 89
imp 3887 89
imp 251 3888
imp 3889 89
imp 3890 89
all 3891
imp 3892 89
imp 3893 89
all 3894
imp 3895 89
imp 3896 772
imp 3897 89
imp 3898 89
imp 272 3899
imp 3900 89
imp 3901 89
all 3902
imp 3903 89
imp 3904 89
all 3905
imp 3906 89
imp 3023 3907
all 3908
imp 3909 89
imp 2121 3910
imp 3911 89
imp 3912 89
imp 251 3913
imp 3914 89
imp 3915 89
all 3916
imp 3917 89
imp 3918 89
all 3919
imp 3920 89
= 7 499
imp 3922 89
all 3923
imp 3924 89
= 298 541
imp 3926 89
all 3927
imp 3928 89
= 304 333
imp 3930 89
all 3931
imp 3932 89
= 311 978
imp 3933 3934
= 3038 299
imp 3936 89
all 3937
imp 3938 89
imp 3939 320
imp 3940 89
imp 3935 3941
imp 3942 89
= 3047 299
imp 3944 89
all 3945
imp 3946 89
imp 3947 331
= 334 434
imp 3090 508
imp 3950 89
imp 3951 89
imp 3949 3952
imp 3953 89
imp 3954 89
all 3955
imp 3956 89
imp 3957 89
all 3958
imp 3959 89
imp 3960 89
all 3961
imp 3962 89
imp 3963 89
all 3964
imp 3965 89
imp 3933 3966
imp 3967 89
imp 3948 3968
imp 3969 89
* 697 312
s 3971
= 7 3972
imp 3973 89
all 3974
imp 3975 89
* 1 3972
+ 3977 5
= 305 3978
imp 3979 89
all 3980
imp 3981 89
imp 3982 89
imp 3976 3983
imp 3984 89
imp 3985 718
imp 3986 89
imp 3987 89
imp 3179 3988
imp 3989 89
imp 3990 89
imp 644 3991
imp 3992 89
imp 3993 89
imp 3970 3994
imp 3995 89
imp 3996 89
imp 3943 3997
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
imp 4008 89
all 4009
imp 4010 89
imp 4011 89
all 4012
imp 4013 89
imp 3929 4014
imp 3929 89
imp 4016 191
imp 4017 89
imp 4015 4018
imp 4019 89
imp 4020 772
imp 4021 89
imp 4022 89
imp 272 4023
imp 4024 89
imp 4025 89
all 4026
imp 4027 89
imp 4028 89
all 4029
imp 4030 89
imp 3925 4031
all 4032
imp 4033 89
imp 486 4034
imp 4035 89
imp 4036 89
imp 251 4037
imp 4038 89
imp 4039 89
all 4040
imp 4041 89
imp 4042 89
all 4043
imp 4044 89
imp 3466 3907
all 4046
imp 4047 89
imp 3462 4048
imp 4049 89
imp 4050 89
imp 251 4051
imp 4052 89
imp 4053 89
all 4054
imp 4055 89
imp 4056 89
all 4057
imp 4058 89
imp 4045 4059
imp 3921 4060
all 4061
all 4062
all 4063
all 4064
all 4065
all 4066
all 4067
all 4068
= 273 671
imp 4070 89
all 4071
imp 4072 89
+ 676 112
= 17 4074
imp 4075 89
all 4076
imp 4077 89
imp 4078 89
imp 4073 4079
imp 4080 89
= 7 541
imp 4082 89
all 4083
imp 4084 89
= 298 978
imp 4086 89
all 4087
imp 4088 89
= 304 704
imp 4090 89
all 4091
imp 4092 89
= 311 434
imp 4093 4094
+ 704 1
= 4096 299
imp 4097 89
all 4098
imp 4099 89
imp 4100 320
imp 4101 89
imp 4095 4102
imp 4103 89
+ 3098 1
= 4105 299
imp 4106 89
all 4107
imp 4108 89
imp 4109 331
= 334 3521
v n28
= 169 4112
imp 4113 89
all 4114
imp 4115 89
imp 4116 390
all 4117
all 4118
s 351
* 4120 5
s 4121
= 395 4122
imp 4123 89
all 4124
imp 4125 89
* 1 4122
+ 4127 263
= 17 4128
imp 4129 89
all 4130
imp 4131 89
imp 4132 89
imp 4126 4133
imp 4134 89
imp 4135 89
imp 4119 4136
imp 4137 89
imp 4138 89
imp 350 4139
imp 4140 89
imp 4141 89
all 4142
imp 4143 89
imp 4144 89
all 4145
imp 4146 89
imp 4147 508
imp 4148 89
imp 4149 89
imp 4111 4150
imp 4151 89
imp 4152 89
all 4153
imp 4154 89
imp 4155 89
all 4156
imp 4157 89
imp 4158 89
all 4159
imp 4160 89
imp 4161 89
all 4162
imp 4163 89
imp 4093 4164
imp 4165 89
imp 4110 4166
imp 4167 89
* 5 3521
s 4169
+ 4170 1
= 4171 376
imp 4172 89
all 4173
imp 4174 89
+ 381 4169
= 127 4176
imp 4177 89
all 4178
imp 4179 89
imp 4180 89
imp 4175 4181
imp 4182 89
imp 370 4183
imp 648 4184
all 4185
all 4186
imp 4187 685
imp 4188 89
imp 4189 89
imp 350 4190
imp 4191 89
imp 4192 89
all 4193
imp 4194 89
imp 4195 89
all 4196
imp 4197 89
* 697 335
s 4199
= 7 4200
imp 4201 89
all 4202
imp 4203 89
* 1 4200
+ 4205 5
= 3062 4206
imp 4207 89
all 4208
imp 4209 89
imp 4210 89
imp 4204 4211
imp 4212 89
imp 4213 718
imp 4214 89
imp 4215 89
imp 4198 4216
imp 4217 89
imp 4218 89
imp 644 4219
imp 4220 89
imp 4221 89
imp 4168 4222
imp 4223 89
imp 4224 89
imp 4104 4225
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
imp 4236 89
all 4237
imp 4238 89
imp 4239 89
all 4240
imp 4241 89
imp 4089 4242
imp 4089 89
imp 4244 191
imp 4245 89
imp 4243 4246
imp 4247 89
imp 4248 772
imp 4249 89
imp 4250 89
imp 272 4251
imp 4252 89
imp 4253 89
all 4254
imp 4255 89
imp 4256 89
all 4257
imp 4258 89
imp 4085 4259
all 4260
imp 4261 89
imp 4081 4262
imp 4263 89
imp 4264 89
imp 251 4265
imp 4266 89
imp 4267 89
all 4268
imp 4269 89
imp 4270 89
all 4271
imp 4272 89
imp 4273 772
imp 4274 89
imp 4275 89
imp 272 4276
imp 4277 89
imp 4278 89
all 4279
imp 4280 89
imp 4281 89
all 4282
imp 4283 89
imp 3494 4284
all 4285
imp 4286 89
imp 1603 4287
imp 4288 89
imp 4289 89
imp 251 4290
imp 4291 89
imp 4292 89
all 4293
imp 4294 89
imp 4295 89
all 4296
imp 4297 89
imp 4298 89
all 4299
imp 4300 89
= 7 394
imp 4302 89
all 4303
imp 4304 89
imp 4305 4284
all 4306
imp 4307 89
imp 2052 4308
imp 4309 89
imp 4310 89
imp 251 4311
imp 4312 89
imp 4313 89
all 4314
imp 4315 89
imp 4316 89
all 4317
imp 4318 89
imp 4319 89
all 4320
imp 4321 89
imp 4301 4322
all 4323
= 273 1751
imp 4325 89
all 4326
imp 4327 89
+ 1756 112
= 17 4329
imp 4330 89
all 4331
imp 4332 89
imp 4333 89
imp 4328 4334
imp 4335 89
= 7 668
imp 4337 89
all 4338
imp 4339 89
= 298 586
imp 4341 89
all 4342
imp 4343 89
= 304 434
imp 4345 89
all 4346
imp 4347 89
= 311 305
imp 4348 4349
+ 434 1
= 4351 299
imp 4352 89
all 4353
imp 4354 89
imp 4355 320
imp 4356 89
imp 4350 4357
imp 4358 89
+ 435 1
= 4360 299
imp 4361 89
all 4362
imp 4363 89
imp 4364 331
= 334 3062
= 169 3742
imp 4367 89
all 4368
imp 4369 89
imp 4370 390
all 4371
all 4372
v n25
s 4374
* 4375 5
s 4376
= 395 4377
imp 4378 89
all 4379
imp 4380 89
* 1 4377
+ 4382 263
= 17 4383
imp 4384 89
all 4385
imp 4386 89
imp 4387 89
imp 4381 4388
imp 4389 89
imp 4390 89
imp 4373 4391
imp 4392 89
imp 4393 89
imp 350 4394
imp 4395 89
imp 4396 89
all 4397
imp 4398 89
imp 4399 89
all 4400
imp 4401 89
imp 4402 508
imp 4403 89
imp 4404 89
imp 4366 4405
imp 4406 89
imp 4407 89
all 4408
imp 4409 89
imp 4410 89
all 4411
imp 4412 89
imp 4413 89
all 4414
imp 4415 89
imp 4416 89
all 4417
imp 4418 89
imp 4348 4419
imp 4420 89
imp 4365 4421
imp 4422 89
* 5 3062
s 4424
+ 4425 1
= 4426 376
imp 4427 89
all 4428
imp 4429 89
+ 381 4424
= 127 4431
imp 4432 89
all 4433
imp 4434 89
imp 4435 89
imp 4430 4436
imp 4437 89
imp 370 4438
imp 648 4439
all 4440
all 4441
imp 4442 685
imp 4443 89
imp 4444 89
imp 350 4445
imp 4446 89
imp 4447 89
all 4448
imp 4449 89
imp 4450 89
all 4451
imp 4452 89
* 697 704
s 4454
= 7 4455
imp 4456 89
all 4457
imp 4458 89
* 1 4455
+ 4460 5
= 335 4461
imp 4462 89
all 4463
imp 4464 89
imp 4465 89
imp 4459 4466
imp 4467 89
imp 4468 718
imp 4469 89
imp 4470 89
imp 4453 4471
imp 4472 89
imp 4473 89
imp 644 4474
imp 4475 89
imp 4476 89
imp 4423 4477
imp 4478 89
imp 4479 89
imp 4359 4480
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
imp 4491 89
all 4492
imp 4493 89
imp 4494 89
all 4495
imp 4496 89
imp 4344 4497
imp 4344 89
imp 4499 191
imp 4500 89
imp 4498 4501
imp 4502 89
imp 4503 772
imp 4504 89
imp 4505 89
imp 272 4506
imp 4507 89
imp 4508 89
all 4509
imp 4510 89
imp 4511 89
all 4512
imp 4513 89
imp 4340 4514
all 4515
imp 4516 89
imp 4336 4517
imp 4518 89
imp 4519 89
imp 251 4520
imp 4521 89
imp 4522 89
all 4523
imp 4524 89
imp 4525 89
all 4526
imp 4527 89
imp 4528 772
imp 4529 89
imp 4530 89
imp 272 4531
imp 4532 89
imp 4533 89
all 4534
imp 4535 89
imp 4536 89
all 4537
imp 4538 89
imp 255 4539
all 4540
imp 4541 89
imp 2025 4542
imp 4543 89
imp 4544 89
imp 251 4545
imp 4546 89
imp 4547 89
all 4548
imp 4549 89
imp 4550 89
all 4551
imp 4552 89
imp 4553 89
all 4554
imp 4555 89
ind 4301
hyp
spec 4554 0 4558
imp 295 4514
all 4560
imp 4561 89
imp 290 4562
imp 4563 89
imp 4564 89
imp 251 4565
imp 4566 89
imp 4567 89
all 4568
imp 4569 89
imp 4570 89
all 4571
imp 4572 89
imp 4573 772
imp 4574 89
imp 4575 89
imp 272 4576
imp 4577 89
imp 4578 89
all 4579
imp 4580 89
imp 4581 89
all 4582
imp 4583 89
imp 255 4584
all 4585
imp 4586 89
imp 251 4587
imp 4588 89
imp 4589 89
imp 251 4590
imp 4591 89
imp 4592 89
all 4593
imp 4594 89
imp 4595 89
all 4596
imp 4597 89
imp 696 4216
imp 4599 89
imp 4600 89
imp 644 4601
imp 4602 89
imp 4603 89
imp 4168 4604
imp 4605 89
imp 4606 89
imp 4104 4607
imp 4608 89
imp 4609 89
all 4610
imp 4611 89
imp 4612 89
all 4613
imp 4614 89
imp 4615 89
all 4616
imp 4617 89
imp 4618 89
all 4619
imp 4620 89
imp 4621 89
all 4622
imp 4623 89
imp 4089 4624
imp 4625 4246
imp 4626 89
imp 4627 772
imp 4628 89
imp 4629 89
imp 272 4630
imp 4631 89
imp 4632 89
all 4633
imp 4634 89
imp 4635 89
all 4636
imp 4637 89
imp 295 4638
all 4639
imp 4640 89
imp 290 4641
imp 4642 89
imp 4643 89
imp 251 4644
imp 4645 89
imp 4646 89
all 4647
imp 4648 89
imp 4649 89
all 4650
imp 4651 89
imp 4652 772
imp 4653 89
imp 4654 89
imp 272 4655
imp 4656 89
imp 4657 89
all 4658
imp 4659 89
imp 4660 89
all 4661
imp 4662 89
imp 255 4663
all 4664
imp 4665 89
imp 251 4666
imp 4667 89
imp 4668 89
imp 251 4669
imp 4670 89
imp 4671 89
all 4672
imp 4673 89
imp 4674 89
all 4675
imp 4676 89
all 4677
imp 696 3839
imp 4679 89
imp 4680 89
imp 644 4681
imp 4682 89
imp 4683 89
imp 529 4684
imp 4685 89
imp 4686 89
imp 324 4687
imp 4688 89
imp 4689 89
all 4690
imp 4691 89
imp 4692 89
all 4693
imp 4694 89
imp 4695 89
all 4696
imp 4697 89
imp 4698 89
all 4699
imp 4700 89
imp 4701 89
all 4702
imp 4703 89
imp 303 4704
imp 4705 751
imp 4706 89
imp 4707 772
imp 4708 89
imp 4709 89
imp 272 4710
imp 4711 89
imp 4712 89
all 4713
imp 4714 89
imp 4715 89
all 4716
imp 4717 89
imp 295 4718
all 4719
imp 4720 89
imp 290 4721
imp 4722 89
imp 4723 89
imp 251 4724
imp 4725 89
imp 4726 89
all 4727
imp 4728 89
imp 4729 89
all 4730
imp 4731 89
imp 4732 772
imp 4733 89
imp 4734 89
imp 272 4735
imp 4736 89
imp 4737 89
all 4738
imp 4739 89
imp 4740 89
all 4741
imp 4742 89
imp 255 4743
all 4744
imp 4745 89
imp 251 4746
imp 4747 89
imp 4748 89
imp 251 4749
imp 4750 89
imp 4751 89
all 4752
imp 4753 89
imp 4754 89
all 4755
imp 4756 89
all 4757
all 4758
= 396 706
imp 4760 89
all 4761
imp 4762 89
imp 4763 89
imp 703 4764
imp 4765 89
imp 4766 718
imp 4767 89
imp 4768 89
imp 696 4769
imp 4770 89
imp 4771 89
imp 644 4772
imp 4773 89
imp 4774 89
imp 529 4775
imp 4776 89
imp 4777 89
imp 324 4778
imp 4779 89
imp 4780 89
all 4781
imp 4782 89
imp 4783 89
all 4784
imp 4785 89
imp 4786 89
all 4787
imp 4788 89
imp 4789 89
all 4790
imp 4791 89
imp 4792 89
all 4793
imp 4794 89
imp 303 4795
imp 4796 751
imp 4797 89
imp 4798 772
imp 4799 89
imp 4800 89
imp 272 4801
imp 4802 89
imp 4803 89
all 4804
imp 4805 89
imp 4806 89
all 4807
imp 4808 89
imp 295 4809
all 4810
imp 4811 89
imp 290 4812
imp 4813 89
imp 4814 89
imp 251 4815
imp 4816 89
imp 4817 89
all 4818
imp 4819 89
imp 4820 89
all 4821
imp 4822 89
imp 4823 772
imp 4824 89
imp 4825 89
imp 272 4826
imp 4827 89
imp 4828 89
all 4829
imp 4830 89
imp 4831 89
all 4832
imp 4833 89
imp 255 4834
all 4835
imp 4836 89
imp 251 4837
imp 4838 89
imp 4839 89
imp 251 4840
imp 4841 89
imp 4842 89
all 4843
imp 4844 89
imp 4845 89
all 4846
imp 4847 89
all 4848
all 4849
all 4850
spec 826 127 4558
spec 4851 112 4852
spec 4759 17 4853
spec 4678 5 4854
spec 4598 1 4855
mp 822 4559 4856
intro 4857
mp 4556 4557 4858
= 273 3449
imp 4860 89
all 4861
imp 4862 89
+ 3454 112
= 17 4864
imp 4865 89
all 4866
imp 4867 89
imp 4868 89
imp 4863 4869
imp 4870 89
imp 4871 4048
imp 4872 89
imp 4873 89
imp 251 4874
imp 4875 89
imp 4876 89
all 4877
imp 4878 89
imp 4879 89
all 4880
imp 4881 89
imp 4882 89
all 4883
imp 4884 89
imp 4045 89
all 4886
= 3025 310
imp 4888 89
all 4889
imp 4890 89
= 3030 312
imp 4892 89
all 4893
imp 4894 89
= 3035 333
imp 4895 4896
+ 312 1
= 4898 586
imp 4899 89
all 4900
imp 4901 89
imp 4902 320
imp 4903 89
imp 4897 4904
imp 4905 89
+ 890 1
= 4907 586
imp 4908 89
all 4909
imp 4910 89
imp 4911 331
= 3053 704
= 169 4374
imp 4914 89
all 4915
imp 4916 89
imp 4917 390
all 4918
all 4919
s 3521
* 4921 5
s 4922
= 395 4923
imp 4924 89
all 4925
imp 4926 89
* 1 4923
+ 4928 263
= 17 4929
imp 4930 89
all 4931
imp 4932 89
imp 4933 89
imp 4927 4934
imp 4935 89
imp 4936 89
imp 4920 4937
imp 4938 89
imp 4939 89
imp 350 4940
imp 4941 89
imp 4942 89
all 4943
imp 4944 89
imp 4945 89
all 4946
imp 4947 89
imp 4948 3128
imp 4949 89
imp 4950 89
imp 4913 4951
imp 4952 89
imp 4953 89
all 4954
imp 4955 89
imp 4956 89
all 4957
imp 4958 89
imp 4959 89
all 4960
imp 4961 89
imp 4962 89
all 4963
imp 4964 89
imp 4895 4965
imp 4966 89
imp 4912 4967
imp 4968 89
* 5 704
s 4970
+ 4971 1
= 4972 376
imp 4973 89
all 4974
imp 4975 89
+ 381 4970
= 127 4977
imp 4978 89
all 4979
imp 4980 89
imp 4981 89
imp 4976 4982
imp 4983 89
imp 370 4984
imp 648 4985
all 4986
all 4987
imp 4988 685
imp 4989 89
imp 4990 89
imp 350 4991
imp 4992 89
imp 4993 89
all 4994
imp 4995 89
imp 4996 89
all 4997
imp 4998 89
* 587 305
s 5000
= 7 5001
imp 5002 89
all 5003
imp 5004 89
* 1 5001
+ 5006 5
= 434 5007
imp 5008 89
all 5009
imp 5010 89
imp 5011 89
imp 5005 5012
imp 5013 89
imp 5014 718
imp 5015 89
imp 5016 89
imp 4999 5017
imp 5018 89
imp 5019 89
imp 644 5020
imp 5021 89
imp 5022 89
imp 4969 5023
imp 5024 89
imp 5025 89
imp 4906 5026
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
imp 5037 89
all 5038
imp 5039 89
imp 5040 89
all 5041
imp 5042 89
imp 4891 5043
imp 4891 89
imp 5045 191
imp 5046 89
imp 5044 5047
imp 5048 89
imp 5049 772
imp 5050 89
imp 5051 89
imp 272 5052
imp 5053 89
imp 5054 89
all 5055
imp 5056 89
imp 5057 89
all 5058
imp 5059 89
imp 3494 5060
all 5061
imp 5062 89
imp 1603 5063
imp 5064 89
imp 5065 89
imp 251 5066
imp 5067 89
imp 5068 89
all 5069
imp 5070 89
imp 5071 89
all 5072
imp 5073 89
imp 5074 89
all 5075
imp 5076 89
imp 3494 783
all 5078
imp 5079 89
imp 1603 5080
imp 5081 89
imp 5082 89
imp 251 5083
imp 5084 89
imp 5085 89
all 5086
imp 5087 89
imp 5088 89
all 5089
imp 5090 89
imp 5091 89
all 5092
imp 5093 89
all 5094
imp 3607 4471
imp 5096 89
imp 5097 89
imp 644 5098
imp 5099 89
imp 5100 89
imp 4423 5101
imp 5102 89
imp 5103 89
imp 4359 5104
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
imp 5115 89
all 5116
imp 5117 89
imp 5118 89
all 5119
imp 5120 89
imp 4344 5121
imp 5122 4501
imp 5123 89
imp 5124 772
imp 5125 89
imp 5126 89
imp 272 5127
imp 5128 89
imp 5129 89
all 5130
imp 5131 89
imp 5132 89
all 5133
imp 5134 89
imp 3494 5135
all 5136
imp 5137 89
imp 1603 5138
imp 5139 89
imp 5140 89
imp 251 5141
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
all 5152
all 5153
imp 3607 4216
imp 5155 89
imp 5156 89
imp 644 5157
imp 5158 89
imp 5159 89
imp 3577 5160
imp 5161 89
imp 5162 89
imp 3513 5163
imp 5164 89
imp 5165 89
all 5166
imp 5167 89
imp 5168 89
all 5169
imp 5170 89
imp 5171 89
all 5172
imp 5173 89
imp 5174 89
all 5175
imp 5176 89
imp 5177 89
all 5178
imp 5179 89
imp 3498 5180
imp 5181 3655
imp 5182 89
imp 5183 772
imp 5184 89
imp 5185 89
imp 272 5186
imp 5187 89
imp 5188 89
all 5189
imp 5190 89
imp 5191 89
all 5192
imp 5193 89
imp 3494 5194
all 5195
imp 5196 89
imp 1603 5197
imp 5198 89
imp 5199 89
imp 251 5200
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
all 5211
all 5212
all 5213
= 3521 3615
imp 5215 89
all 5216
imp 5217 89
imp 5218 89
imp 3613 5219
imp 5220 89
imp 5221 718
imp 5222 89
imp 5223 89
imp 3607 5224
imp 5225 89
imp 5226 89
imp 644 5227
imp 5228 89
imp 5229 89
imp 3577 5230
imp 5231 89
imp 5232 89
imp 3513 5233
imp 5234 89
imp 5235 89
all 5236
imp 5237 89
imp 5238 89
all 5239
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
imp 3498 5250
imp 5251 3655
imp 5252 89
imp 5253 772
imp 5254 89
imp 5255 89
imp 272 5256
imp 5257 89
imp 5258 89
all 5259
imp 5260 89
imp 5261 89
all 5262
imp 5263 89
imp 3494 5264
all 5265
imp 5266 89
imp 1603 5267
imp 5268 89
imp 5269 89
imp 251 5270
imp 5271 89
imp 5272 89
all 5273
imp 5274 89
imp 5275 89
all 5276
imp 5277 89
imp 5278 89
all 5279
imp 5280 89
all 5281
all 5282
all 5283
all 5284
spec 3690 470 4558
spec 5285 263 5286
spec 5214 127 5287
spec 5154 112 5288
spec 5095 5 5289
spec 5077 17 5290
s 471
* 5292 5
s 5293
= 273 5294
imp 5295 89
all 5296
imp 5297 89
* 1 5294
+ 5299 112
= 17 5300
imp 5301 89
all 5302
imp 5303 89
imp 5304 89
imp 5298 5305
imp 5306 89
= 7 1109
imp 5308 89
all 5309
imp 5310 89
= 273 1859
imp 5312 89
all 5313
imp 5314 89
+ 1864 112
= 17 5316
imp 5317 89
all 5318
imp 5319 89
imp 5320 89
imp 5315 5321
imp 5322 89
= 7 299
imp 5324 89
all 5325
imp 5326 89
= 298 312
imp 5328 89
all 5329
imp 5330 89
= 304 3062
imp 5332 89
all 5333
imp 5334 89
= 311 335
imp 5335 5336
+ 3062 1
= 5338 299
imp 5339 89
all 5340
imp 5341 89
imp 5342 320
imp 5343 89
imp 5337 5344
imp 5345 89
+ 3063 1
= 5347 299
imp 5348 89
all 5349
imp 5350 89
imp 5351 331
= 334 4374
v n30
= 169 5354
imp 5355 89
all 5356
imp 5357 89
imp 5358 390
all 5359
all 5360
s 4112
* 5362 5
s 5363
= 395 5364
imp 5365 89
all 5366
imp 5367 89
* 1 5364
+ 5369 263
= 17 5370
imp 5371 89
all 5372
imp 5373 89
imp 5374 89
imp 5368 5375
imp 5376 89
imp 5377 89
imp 5361 5378
imp 5379 89
imp 5380 89
imp 350 5381
imp 5382 89
imp 5383 89
all 5384
imp 5385 89
imp 5386 89
all 5387
imp 5388 89
imp 5389 508
imp 5390 89
imp 5391 89
imp 5353 5392
imp 5393 89
imp 5394 89
all 5395
imp 5396 89
imp 5397 89
all 5398
imp 5399 89
imp 5400 89
all 5401
imp 5402 89
imp 5403 89
all 5404
imp 5405 89
imp 5335 5406
imp 5407 89
imp 5352 5408
imp 5409 89
* 5 4374
s 5411
+ 5412 1
= 5413 376
imp 5414 89
all 5415
imp 5416 89
+ 381 5411
= 127 5418
imp 5419 89
all 5420
imp 5421 89
imp 5422 89
imp 5417 5423
imp 5424 89
imp 370 5425
imp 648 5426
all 5427
all 5428
imp 5429 685
imp 5430 89
imp 5431 89
imp 350 5432
imp 5433 89
imp 5434 89
all 5435
imp 5436 89
imp 5437 89
all 5438
imp 5439 89
* 697 3521
s 5441
= 7 5442
imp 5443 89
all 5444
imp 5445 89
* 1 5442
+ 5447 5
= 396 5448
imp 5449 89
all 5450
imp 5451 89
imp 5452 89
imp 5446 5453
imp 5454 89
imp 5455 718
imp 5456 89
imp 5457 89
imp 5440 5458
imp 5459 89
imp 5460 89
imp 644 5461
imp 5462 89
imp 5463 89
imp 5410 5464
imp 5465 89
imp 5466 89
imp 5346 5467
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
imp 5478 89
all 5479
imp 5480 89
imp 5481 89
all 5482
imp 5483 89
imp 5331 5484
imp 5331 89
imp 5486 191
imp 5487 89
imp 5485 5488
imp 5489 89
imp 5490 772
imp 5491 89
imp 5492 89
imp 272 5493
imp 5494 89
imp 5495 89
all 5496
imp 5497 89
imp 5498 89
all 5499
imp 5500 89
imp 5327 5501
all 5502
imp 5503 89
imp 5323 5504
imp 5505 89
imp 5506 89
imp 251 5507
imp 5508 89
imp 5509 89
all 5510
imp 5511 89
imp 5512 89
all 5513
imp 5514 89
imp 5515 772
imp 5516 89
imp 5517 89
imp 272 5518
imp 5519 89
imp 5520 89
all 5521
imp 5522 89
imp 5523 89
all 5524
imp 5525 89
imp 5311 5526
all 5527
imp 5528 89
imp 5307 5529
imp 5530 89
imp 5531 89
imp 251 5532
imp 5533 89
imp 5534 89
all 5535
imp 5536 89
imp 5537 89
all 5538
imp 5539 89
imp 5540 89
all 5541
imp 5542 89
spec 5541 8 4558
= 395 473
imp 5545 89
all 5546
imp 5547 89
+ 478 263
= 17 5549
imp 5550 89
all 5551
imp 5552 89
imp 5553 89
imp 5548 5554
imp 5555 89
imp 3925 5526
all 5557
imp 5558 89
imp 5556 5559
imp 5560 89
imp 5561 89
imp 251 5562
imp 5563 89
imp 5564 89
all 5565
imp 5566 89
imp 5567 89
all 5568
imp 5569 89
= 273 1111
imp 5571 89
all 5572
imp 5573 89
+ 1116 112
= 17 5575
imp 5576 89
all 5577
imp 5578 89
imp 5579 89
imp 5574 5580
imp 5581 89
= 7 274
imp 5583 89
all 5584
imp 5585 89
imp 5586 5060
all 5587
imp 5588 89
imp 5582 5589
imp 5590 89
imp 5591 89
imp 251 5592
imp 5593 89
imp 5594 89
all 5595
imp 5596 89
imp 5597 89
all 5598
imp 5599 89
s 1740
+ 5601 1
= 5602 5294
imp 5603 89
all 5604
imp 5605 89
+ 5299 1740
= 17 5607
imp 5608 89
all 5609
imp 5610 89
imp 5611 89
imp 5606 5612
imp 5613 89
imp 5614 5529
imp 5615 89
imp 5616 89
imp 251 5617
imp 5618 89
imp 5619 89
all 5620
imp 5621 89
imp 5622 89
all 5623
imp 5624 89
imp 5600 5625
imp 5570 5626
= 273 1824
imp 5628 89
all 5629
imp 5630 89
+ 1829 112
= 17 5632
imp 5633 89
all 5634
imp 5635 89
imp 5636 89
imp 5631 5637
imp 5638 89
= 7 586
imp 5640 89
all 5641
imp 5642 89
= 298 305
imp 5644 89
all 5645
imp 5646 89
= 304 3521
imp 5648 89
all 5649
imp 5650 89
= 311 3062
imp 5651 5652
+ 3521 1
= 5654 299
imp 5655 89
all 5656
imp 5657 89
imp 5658 320
imp 5659 89
imp 5653 5660
imp 5661 89
+ 4921 1
= 5663 299
imp 5664 89
all 5665
imp 5666 89
imp 5667 331
= 334 351
v n31
= 169 5670
imp 5671 89
all 5672
imp 5673 89
imp 5674 390
all 5675
all 5676
s 3734
* 5678 5
s 5679
= 395 5680
imp 5681 89
all 5682
imp 5683 89
* 1 5680
+ 5685 263
= 17 5686
imp 5687 89
all 5688
imp 5689 89
imp 5690 89
imp 5684 5691
imp 5692 89
imp 5693 89
imp 5677 5694
imp 5695 89
imp 5696 89
imp 350 5697
imp 5698 89
imp 5699 89
all 5700
imp 5701 89
imp 5702 89
all 5703
imp 5704 89
imp 5705 508
imp 5706 89
imp 5707 89
imp 5669 5708
imp 5709 89
imp 5710 89
all 5711
imp 5712 89
imp 5713 89
all 5714
imp 5715 89
imp 5716 89
all 5717
imp 5718 89
imp 5719 89
all 5720
imp 5721 89
imp 5651 5722
imp 5723 89
imp 5668 5724
imp 5725 89
* 5 351
s 5727
+ 5728 1
= 5729 376
imp 5730 89
all 5731
imp 5732 89
+ 381 5727
= 127 5734
imp 5735 89
all 5736
imp 5737 89
imp 5738 89
imp 5733 5739
imp 5740 89
imp 370 5741
imp 648 5742
all 5743
all 5744
imp 5745 685
imp 5746 89
imp 5747 89
imp 350 5748
imp 5749 89
imp 5750 89
all 5751
imp 5752 89
imp 5753 89
all 5754
imp 5755 89
* 697 396
s 5757
= 7 5758
imp 5759 89
all 5760
imp 5761 89
* 1 5758
+ 5763 5
= 4374 5764
imp 5765 89
all 5766
imp 5767 89
imp 5768 89
imp 5762 5769
imp 5770 89
imp 5771 718
imp 5772 89
imp 5773 89
imp 5756 5774
imp 5775 89
imp 5776 89
imp 644 5777
imp 5778 89
imp 5779 89
imp 5726 5780
imp 5781 89
imp 5782 89
imp 5662 5783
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
imp 5794 89
all 5795
imp 5796 89
imp 5797 89
all 5798
imp 5799 89
imp 5647 5800
imp 5647 89
imp 5802 191
imp 5803 89
imp 5801 5804
imp 5805 89
imp 5806 772
imp 5807 89
imp 5808 89
imp 272 5809
imp 5810 89
imp 5811 89
all 5812
imp 5813 89
imp 5814 89
all 5815
imp 5816 89
imp 5643 5817
all 5818
imp 5819 89
imp 5639 5820
imp 5821 89
imp 5822 89
imp 251 5823
imp 5824 89
imp 5825 89
all 5826
imp 5827 89
imp 5828 89
all 5829
imp 5830 89
imp 5831 772
imp 5832 89
imp 5833 89
imp 272 5834
imp 5835 89
imp 5836 89
all 5837
imp 5838 89
imp 5839 89
all 5840
imp 5841 89
imp 5586 5842
all 5843
imp 5844 89
imp 1124 5845
imp 5846 89
imp 5847 89
imp 251 5848
imp 5849 89
imp 5850 89
all 5851
imp 5852 89
imp 5853 89
all 5854
imp 5855 89
s 2881
+ 5857 1
= 5858 299
imp 5859 89
all 5860
imp 5861 89
= 3505 305
imp 5863 89
all 5864
imp 5865 89
+ 586 127
= 5867 312
imp 5866 5868
= 315 978
imp 5870 89
all 5871
imp 5872 89
imp 5873 320
imp 5874 89
imp 5869 5875
imp 5876 89
= 326 978
imp 5878 89
all 5879
imp 5880 89
imp 5881 331
+ 305 112
= 5883 335
= 433 3531
imp 5885 89
all 5886
imp 5887 89
+ 3536 127
= 17 5889
imp 5890 89
all 5891
imp 5892 89
imp 5893 89
imp 5888 5894
imp 5895 89
imp 5896 89
imp 3528 5897
imp 5898 89
imp 5899 89
imp 350 5900
imp 5901 89
imp 5902 89
all 5903
imp 5904 89
imp 5905 89
all 5906
imp 5907 89
imp 5908 505
imp 5909 89
imp 5910 89
imp 424 5911
imp 5912 89
imp 5913 89
imp 5884 5914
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
imp 5866 5928
imp 5929 89
imp 5882 5930
imp 5931 89
* 3316 434
s 5933
= 7 5934
imp 5935 89
all 5936
imp 5937 89
* 1 5934
+ 5939 5
= 704 5940
imp 5941 89
all 5942
imp 5943 89
imp 5944 89
imp 5938 5945
imp 5946 89
imp 5947 718
imp 5948 89
imp 5949 89
imp 696 5950
imp 5951 89
imp 5952 89
imp 644 5953
imp 5954 89
imp 5955 89
imp 5932 5956
imp 5957 89
imp 5958 89
imp 5877 5959
imp 5960 89
imp 5961 89
all 5962
imp 5963 89
imp 5964 89
all 5965
imp 5966 89
imp 5967 89
all 5968
imp 5969 89
imp 5970 89
all 5971
imp 5972 89
imp 5973 89
all 5974
imp 5975 89
imp 5862 5976
imp 5862 89
imp 5978 191
imp 5979 89
imp 5977 5980
imp 5981 89
imp 5982 772
imp 5983 89
imp 5984 89
imp 272 5985
imp 5986 89
imp 5987 89
all 5988
imp 5989 89
imp 5990 89
all 5991
imp 5992 89
imp 295 5993
all 5994
imp 5995 89
imp 290 5996
imp 5997 89
imp 5998 89
imp 251 5999
imp 6000 89
imp 6001 89
all 6002
imp 6003 89
imp 6004 89
all 6005
imp 6006 89
s 1109
* 6008 5
s 6009
= 3256 6010
imp 6011 89
all 6012
imp 6013 89
* 1 6010
+ 6015 1069
= 17 6016
imp 6017 89
all 6018
imp 6019 89
imp 6020 89
imp 6014 6021
imp 6022 89
= 7 275
imp 6024 89
all 6025
imp 6026 89
imp 6027 5842
all 6028
imp 6029 89
imp 6023 6030
imp 6031 89
imp 6032 89
imp 251 6033
imp 6034 89
imp 6035 89
all 6036
imp 6037 89
imp 6038 89
all 6039
imp 6040 89
imp 6007 6041
imp 5856 6042
all 6043
= 273 589
imp 6045 89
all 6046
imp 6047 89
+ 594 112
= 17 6049
imp 6050 89
all 6051
imp 6052 89
imp 6053 89
imp 6048 6054
imp 6055 89
= 7 978
imp 6057 89
all 6058
imp 6059 89
= 298 434
imp 6061 89
all 6062
imp 6063 89
= 304 396
imp 6065 89
all 6066
imp 6067 89
= 311 3521
imp 6068 6069
+ 396 1
= 6071 299
imp 6072 89
all 6073
imp 6074 89
imp 6075 320
imp 6076 89
imp 6070 6077
imp 6078 89
+ 397 1
= 6080 299
imp 6081 89
all 6082
imp 6083 89
imp 6084 331
= 334 3742
v n32
= 169 6087
imp 6088 89
all 6089
imp 6090 89
imp 6091 390
all 6092
all 6093
s 5354
* 6095 5
s 6096
= 395 6097
imp 6098 89
all 6099
imp 6100 89
* 1 6097
+ 6102 263
= 17 6103
imp 6104 89
all 6105
imp 6106 89
imp 6107 89
imp 6101 6108
imp 6109 89
imp 6110 89
imp 6094 6111
imp 6112 89
imp 6113 89
imp 350 6114
imp 6115 89
imp 6116 89
all 6117
imp 6118 89
imp 6119 89
all 6120
imp 6121 89
imp 6122 508
imp 6123 89
imp 6124 89
imp 6086 6125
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
imp 6068 6139
imp 6140 89
imp 6085 6141
imp 6142 89
* 5 3742
s 6144
+ 6145 1
= 6146 376
imp 6147 89
all 6148
imp 6149 89
+ 381 6144
= 127 6151
imp 6152 89
all 6153
imp 6154 89
imp 6155 89
imp 6150 6156
imp 6157 89
imp 370 6158
imp 648 6159
all 6160
all 6161
imp 6162 685
imp 6163 89
imp 6164 89
imp 350 6165
imp 6166 89
imp 6167 89
all 6168
imp 6169 89
imp 6170 89
all 6171
imp 6172 89
* 697 4374
s 6174
= 7 6175
imp 6176 89
all 6177
imp 6178 89
* 1 6175
+ 6180 5
= 351 6181
imp 6182 89
all 6183
imp 6184 89
imp 6185 89
imp 6179 6186
imp 6187 89
imp 6188 718
imp 6189 89
imp 6190 89
imp 6173 6191
imp 6192 89
imp 6193 89
imp 644 6194
imp 6195 89
imp 6196 89
imp 6143 6197
imp 6198 89
imp 6199 89
imp 6079 6200
imp 6201 89
imp 6202 89
all 6203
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
imp 6064 6217
imp 6064 89
imp 6219 191
imp 6220 89
imp 6218 6221
imp 6222 89
imp 6223 772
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
imp 6060 6234
all 6235
imp 6236 89
imp 6056 6237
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
imp 6248 772
imp 6249 89
imp 6250 89
imp 272 6251
imp 6252 89
imp 6253 89
all 6254
imp 6255 89
imp 6256 89
all 6257
imp 6258 89
imp 3023 6259
all 6260
imp 6261 89
imp 2121 6262
imp 6263 89
imp 6264 89
imp 251 6265
imp 6266 89
imp 6267 89
all 6268
imp 6269 89
imp 6270 89
all 6271
imp 6272 89
imp 3466 6259
all 6274
imp 6275 89
imp 3462 6276
imp 6277 89
imp 6278 89
imp 251 6279
imp 6280 89
imp 6281 89
all 6282
imp 6283 89
imp 6284 89
all 6285
imp 6286 89
imp 4528 6287
imp 6273 6288
all 6289
all 6290
= 298 704
imp 6292 89
all 6293
imp 6294 89
= 304 4374
imp 6296 89
all 6297
imp 6298 89
= 311 396
imp 6299 6300
+ 4374 1
= 6302 299
imp 6303 89
all 6304
imp 6305 89
imp 6306 320
imp 6307 89
imp 6301 6308
imp 6309 89
+ 4375 1
= 6311 299
imp 6312 89
all 6313
imp 6314 89
imp 6315 331
= 334 4112
v n33
= 169 6318
imp 6319 89
all 6320
imp 6321 89
imp 6322 390
all 6323
all 6324
s 5670
* 6326 5
s 6327
= 395 6328
imp 6329 89
all 6330
imp 6331 89
* 1 6328
+ 6333 263
= 17 6334
imp 6335 89
all 6336
imp 6337 89
imp 6338 89
imp 6332 6339
imp 6340 89
imp 6341 89
imp 6325 6342
imp 6343 89
imp 6344 89
imp 350 6345
imp 6346 89
imp 6347 89
all 6348
imp 6349 89
imp 6350 89
all 6351
imp 6352 89
imp 6353 508
imp 6354 89
imp 6355 89
imp 6317 6356
imp 6357 89
imp 6358 89
all 6359
imp 6360 89
imp 6361 89
all 6362
imp 6363 89
imp 6364 89
all 6365
imp 6366 89
imp 6367 89
all 6368
imp 6369 89
imp 6299 6370
imp 6371 89
imp 6316 6372
imp 6373 89
* 5 4112
s 6375
+ 6376 1
= 6377 376
imp 6378 89
all 6379
imp 6380 89
+ 381 6375
= 127 6382
imp 6383 89
all 6384
imp 6385 89
imp 6386 89
imp 6381 6387
imp 6388 89
imp 370 6389
imp 648 6390
all 6391
all 6392
imp 6393 685
imp 6394 89
imp 6395 89
imp 350 6396
imp 6397 89
imp 6398 89
all 6399
imp 6400 89
imp 6401 89
all 6402
imp 6403 89
* 697 351
s 6405
= 7 6406
imp 6407 89
all 6408
imp 6409 89
* 1 6406
+ 6411 5
= 3742 6412
imp 6413 89
all 6414
imp 6415 89
imp 6416 89
imp 6410 6417
imp 6418 89
imp 6419 718
imp 6420 89
imp 6421 89
imp 6404 6422
imp 6423 89
imp 6424 89
imp 644 6425
imp 6426 89
imp 6427 89
imp 6374 6428
imp 6429 89
imp 6430 89
imp 6310 6431
imp 6432 89
imp 6433 89
all 6434
imp 6435 89
imp 6436 89
all 6437
imp 6438 89
imp 6439 89
all 6440
imp 6441 89
imp 6442 89
all 6443
imp 6444 89
imp 6445 89
all 6446
imp 6447 89
imp 6295 6448
imp 6295 89
imp 6450 191
imp 6451 89
imp 6449 6452
imp 6453 89
imp 6454 772
imp 6455 89
imp 6456 89
imp 272 6457
imp 6458 89
imp 6459 89
all 6460
imp 6461 89
imp 6462 89
all 6463
imp 6464 89
imp 3707 6465
all 6466
imp 6467 89
imp 3703 6468
imp 6469 89
imp 6470 89
imp 251 6471
imp 6472 89
imp 6473 89
all 6474
imp 6475 89
imp 6476 89
all 6477
imp 6478 89
imp 6479 772
imp 6480 89
imp 6481 89
imp 272 6482
imp 6483 89
imp 6484 89
all 6485
imp 6486 89
imp 6487 89
all 6488
imp 6489 89
imp 3023 6490
all 6491
imp 6492 89
imp 2121 6493
imp 6494 89
imp 6495 89
imp 251 6496
imp 6497 89
imp 6498 89
all 6499
imp 6500 89
imp 6501 89
all 6502
imp 6503 89
imp 3925 4259
all 6505
imp 6506 89
imp 486 6507
imp 6508 89
imp 6509 89
imp 251 6510
imp 6511 89
imp 6512 89
all 6513
imp 6514 89
imp 6515 89
all 6516
imp 6517 89
imp 3466 6490
all 6519
imp 6520 89
imp 3462 6521
imp 6522 89
imp 6523 89
imp 251 6524
imp 6525 89
imp 6526 89
all 6527
imp 6528 89
imp 6529 89
all 6530
imp 6531 89
imp 6518 6532
imp 6504 6533
all 6534
all 6535
all 6536
= 298 335
imp 6538 89
all 6539
imp 6540 89
= 304 351
imp 6542 89
all 6543
imp 6544 89
= 311 4374
imp 6545 6546
+ 351 1
= 6548 299
imp 6549 89
all 6550
imp 6551 89
imp 6552 320
imp 6553 89
imp 6547 6554
imp 6555 89
+ 4120 1
= 6557 299
imp 6558 89
all 6559
imp 6560 89
imp 6561 331
= 334 3734
v n34
= 169 6564
imp 6565 89
all 6566
imp 6567 89
imp 6568 390
all 6569
all 6570
s 6087
* 6572 5
s 6573
= 395 6574
imp 6575 89
all 6576
imp 6577 89
* 1 6574
+ 6579 263
= 17 6580
imp 6581 89
all 6582
imp 6583 89
imp 6584 89
imp 6578 6585
imp 6586 89
imp 6587 89
imp 6571 6588
imp 6589 89
imp 6590 89
imp 350 6591
imp 6592 89
imp 6593 89
all 6594
imp 6595 89
imp 6596 89
all 6597
imp 6598 89
imp 6599 508
imp 6600 89
imp 6601 89
imp 6563 6602
imp 6603 89
imp 6604 89
all 6605
imp 6606 89
imp 6607 89
all 6608
imp 6609 89
imp 6610 89
all 6611
imp 6612 89
imp 6613 89
all 6614
imp 6615 89
imp 6545 6616
imp 6617 89
imp 6562 6618
imp 6619 89
* 697 3742
s 6621
= 7 6622
imp 6623 89
all 6624
imp 6625 89
* 1 6622
+ 6627 5
= 4112 6628
imp 6629 89
all 6630
imp 6631 89
imp 6632 89
imp 6626 6633
imp 6634 89
imp 6635 718
imp 6636 89
imp 6637 89
imp 3821 6638
imp 6639 89
imp 6640 89
imp 644 6641
imp 6642 89
imp 6643 89
imp 6620 6644
imp 6645 89
imp 6646 89
imp 6556 6647
imp 6648 89
imp 6649 89
all 6650
imp 6651 89
imp 6652 89
all 6653
imp 6654 89
imp 6655 89
all 6656
imp 6657 89
imp 6658 89
all 6659
imp 6660 89
imp 6661 89
all 6662
imp 6663 89
imp 6541 6664
imp 6541 89
imp 6666 191
imp 6667 89
imp 6665 6668
imp 6669 89
imp 6670 772
imp 6671 89
imp 6672 89
imp 272 6673
imp 6674 89
imp 6675 89
all 6676
imp 6677 89
imp 6678 89
all 6679
imp 6680 89
imp 3707 6681
all 6682
imp 6683 89
imp 3703 6684
imp 6685 89
imp 6686 89
imp 251 6687
imp 6688 89
imp 6689 89
all 6690
imp 6691 89
imp 6692 89
all 6693
imp 6694 89
imp 6695 772
imp 6696 89
imp 6697 89
imp 272 6698
imp 6699 89
imp 6700 89
all 6701
imp 6702 89
imp 6703 89
all 6704
imp 6705 89
imp 3023 6706
all 6707
imp 6708 89
imp 2121 6709
imp 6710 89
imp 6711 89
imp 251 6712
imp 6713 89
imp 6714 89
all 6715
imp 6716 89
imp 6717 89
all 6718
imp 6719 89
imp 3179 3839
imp 6721 89
imp 6722 89
imp 644 6723
imp 6724 89
imp 6725 89
imp 3791 6726
imp 6727 89
imp 6728 89
imp 3726 6729
imp 6730 89
imp 6731 89
all 6732
imp 6733 89
imp 6734 89
all 6735
imp 6736 89
imp 6737 89
all 6738
imp 6739 89
imp 6740 89
all 6741
imp 6742 89
imp 6743 89
all 6744
imp 6745 89
imp 3711 6746
imp 6747 3869
imp 6748 89
imp 6749 772
imp 6750 89
imp 6751 89
imp 272 6752
imp 6753 89
imp 6754 89
all 6755
imp 6756 89
imp 6757 89
all 6758
imp 6759 89
imp 3925 6760
all 6761
imp 6762 89
imp 486 6763
imp 6764 89
imp 6765 89
imp 251 6766
imp 6767 89
imp 6768 89
all 6769
imp 6770 89
imp 6771 89
all 6772
imp 6773 89
imp 3466 6706
all 6775
imp 6776 89
imp 3462 6777
imp 6778 89
imp 6779 89
imp 251 6780
imp 6781 89
imp 6782 89
all 6783
imp 6784 89
imp 6785 89
all 6786
imp 6787 89
imp 6774 6788
imp 6720 6789
all 6790
all 6791
all 6792
all 6793
* 697 4112
s 6795
= 7 6796
imp 6797 89
all 6798
imp 6799 89
* 1 6796
+ 6801 5
= 3734 6802
imp 6803 89
all 6804
imp 6805 89
imp 6806 89
imp 6800 6807
imp 6808 89
imp 6809 718
imp 6810 89
imp 6811 89
imp 3821 6812
imp 6813 89
imp 6814 89
imp 644 6815
imp 6816 89
imp 6817 89
imp 3791 6818
imp 6819 89
imp 6820 89
imp 3726 6821
imp 6822 89
imp 6823 89
all 6824
imp 6825 89
imp 6826 89
all 6827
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
imp 3711 6838
imp 6839 3869
imp 6840 89
imp 6841 772
imp 6842 89
imp 6843 89
imp 272 6844
imp 6845 89
imp 6846 89
all 6847
imp 6848 89
imp 6849 89
all 6850
imp 6851 89
imp 3707 6852
all 6853
imp 6854 89
imp 3703 6855
imp 6856 89
imp 6857 89
imp 251 6858
imp 6859 89
imp 6860 89
all 6861
imp 6862 89
imp 6863 89
all 6864
imp 6865 89
imp 6866 772
imp 6867 89
imp 6868 89
imp 272 6869
imp 6870 89
imp 6871 89
all 6872
imp 6873 89
imp 6874 89
all 6875
imp 6876 89
imp 3023 6877
all 6878
imp 6879 89
imp 2121 6880
imp 6881 89
imp 6882 89
imp 251 6883
imp 6884 89
imp 6885 89
all 6886
imp 6887 89
imp 6888 89
all 6889
imp 6890 89
imp 3179 5458
imp 6892 89
imp 6893 89
imp 644 6894
imp 6895 89
imp 6896 89
imp 3970 6897
imp 6898 89
imp 6899 89
imp 3943 6900
imp 6901 89
imp 6902 89
all 6903
imp 6904 89
imp 6905 89
all 6906
imp 6907 89
imp 6908 89
all 6909
imp 6910 89
imp 6911 89
all 6912
imp 6913 89
imp 6914 89
all 6915
imp 6916 89
imp 3929 6917
imp 6918 4018
imp 6919 89
imp 6920 772
imp 6921 89
imp 6922 89
imp 272 6923
imp 6924 89
imp 6925 89
all 6926
imp 6927 89
imp 6928 89
all 6929
imp 6930 89
imp 3925 6931
all 6932
imp 6933 89
imp 486 6934
imp 6935 89
imp 6936 89
imp 251 6937
imp 6938 89
imp 6939 89
all 6940
imp 6941 89
imp 6942 89
all 6943
imp 6944 89
imp 3466 6877
all 6946
imp 6947 89
imp 3462 6948
imp 6949 89
imp 6950 89
imp 251 6951
imp 6952 89
imp 6953 89
all 6954
imp 6955 89
imp 6956 89
all 6957
imp 6958 89
imp 6945 6959
imp 6891 6960
all 6961
all 6962
all 6963
all 6964
all 6965
= 5354 3829
imp 6967 89
all 6968
imp 6969 89
imp 6970 89
imp 3827 6971
imp 6972 89
imp 6973 718
imp 6974 89
imp 6975 89
imp 3821 6976
imp 6977 89
imp 6978 89
imp 644 6979
imp 6980 89
imp 6981 89
imp 3791 6982
imp 6983 89
imp 6984 89
imp 3726 6985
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
imp 6996 89
all 6997
imp 6998 89
imp 6999 89
all 7000
imp 7001 89
imp 3711 7002
imp 7003 3869
imp 7004 89
imp 7005 772
imp 7006 89
imp 7007 89
imp 272 7008
imp 7009 89
imp 7010 89
all 7011
imp 7012 89
imp 7013 89
all 7014
imp 7015 89
imp 3707 7016
all 7017
imp 7018 89
imp 3703 7019
imp 7020 89
imp 7021 89
imp 251 7022
imp 7023 89
imp 7024 89
all 7025
imp 7026 89
imp 7027 89
all 7028
imp 7029 89
imp 7030 772
imp 7031 89
imp 7032 89
imp 272 7033
imp 7034 89
imp 7035 89
all 7036
imp 7037 89
imp 7038 89
all 7039
imp 7040 89
imp 3023 7041
all 7042
imp 7043 89
imp 2121 7044
imp 7045 89
imp 7046 89
imp 251 7047
imp 7048 89
imp 7049 89
all 7050
imp 7051 89
imp 7052 89
all 7053
imp 7054 89
= 4374 3978
imp 7056 89
all 7057
imp 7058 89
imp 7059 89
imp 3976 7060
imp 7061 89
imp 7062 718
imp 7063 89
imp 7064 89
imp 3179 7065
imp 7066 89
imp 7067 89
imp 644 7068
imp 7069 89
imp 7070 89
imp 3970 7071
imp 7072 89
imp 7073 89
imp 3943 7074
imp 7075 89
imp 7076 89
all 7077
imp 7078 89
imp 7079 89
all 7080
imp 7081 89
imp 7082 89
all 7083
imp 7084 89
imp 7085 89
all 7086
imp 7087 89
imp 7088 89
all 7089
imp 7090 89
imp 3929 7091
imp 7092 4018
imp 7093 89
imp 7094 772
imp 7095 89
imp 7096 89
imp 272 7097
imp 7098 89
imp 7099 89
all 7100
imp 7101 89
imp 7102 89
all 7103
imp 7104 89
imp 3925 7105
all 7106
imp 7107 89
imp 486 7108
imp 7109 89
imp 7110 89
imp 251 7111
imp 7112 89
imp 7113 89
all 7114
imp 7115 89
imp 7116 89
all 7117
imp 7118 89
imp 3466 7041
all 7120
imp 7121 89
imp 3462 7122
imp 7123 89
imp 7124 89
imp 251 7125
imp 7126 89
imp 7127 89
all 7128
imp 7129 89
imp 7130 89
all 7131
imp 7132 89
imp 7119 7133
imp 7055 7134
all 7135
all 7136
all 7137
all 7138
all 7139
all 7140
spec 4068 499 4558
spec 7141 470 7142
spec 6966 263 7143
spec 6794 127 7144
spec 6537 112 7145
spec 6291 17 7146
spec 6044 5 7147
spec 5627 1 7148
mp 3921 7149 4558
mp 4045 7150 4558
mp 4059 5544 7151
intro 7152
mp 5543 4558 7153
intro 7154
gen 7155
mp 4887 5291 7156
intro 7157
dne 7158
mp 4885 4558 7159
intro 7160
gen 7161
mp 4300 4558 7162
intro 7163
dne 7164
intro 7165
gen 7166
mp 4324 4859 7167
gen 7168
gen 7169
gen 7170
gen 7171
gen 7172
intro 7173
s 2326
+ 7175 1
= 7176 5294
imp 7177 89
all 7178
imp 7179 89
+ 5299 2326
= 17 7181
imp 7182 89
all 7183
imp 7184 89
imp 7185 89
imp 7180 7186
imp 7187 89
imp 7188 5529
imp 7189 89
imp 7190 89
imp 251 7191
imp 7192 89
imp 7193 89
all 7194
imp 7195 89
imp 7196 89
all 7197
imp 7198 89
+ 470 263
s 7200
+ 7201 1
= 7202 6010
imp 7203 89
all 7204
imp 7205 89
+ 6015 7200
= 17 7207
imp 7208 89
all 7209
imp 7210 89
imp 7211 89
imp 7206 7212
imp 7213 89
imp 7214 6030
imp 7215 89
imp 7216 89
imp 251 7217
imp 7218 89
imp 7219 89
all 7220
imp 7221 89
imp 7222 89
all 7223
imp 7224 89
= 169 1749
imp 7226 89
all 7227
imp 7228 89
= 7 1326
imp 7230 89
all 7231
imp 7232 89
* 1 1326
+ 7234 5
= 470 7235
imp 7236 89
all 7237
imp 7238 89
imp 7239 89
imp 7233 7240
imp 7241 89
imp 7242 370
imp 7229 7243
all 7244
all 7245
imp 7246 89
imp 7214 7247
imp 7248 89
imp 7249 89
all 7250
imp 7251 89
imp 7252 89
all 7253
s 275
* 7255 5
s 7256
= 273 7257
imp 7258 89
all 7259
imp 7260 89
* 1 7257
+ 7262 112
= 17 7263
imp 7264 89
all 7265
imp 7266 89
imp 7267 89
imp 7261 7268
imp 7269 89
= 169 669
imp 7271 89
all 7272
imp 7273 89
imp 1456 370
imp 7274 7275
all 7276
all 7277
imp 7278 89
imp 7270 7279
imp 7280 89
imp 7281 89
all 7282
imp 7283 89
imp 7284 89
all 7285
imp 7286 89
= 291 1615
imp 7288 89
all 7289
imp 7290 89
imp 7291 89
imp 1613 7292
imp 7293 89
imp 7294 370
imp 1607 7295
all 7296
all 7297
imp 7298 89
imp 1603 7299
imp 7300 89
imp 7301 89
all 7302
imp 7303 89
imp 7304 89
all 7305
imp 7306 89
all 7307
all 7308
spec 1638 5 4558
spec 7309 1 7310
spec 1636 432 7311
spec 7287 2782 7312
+ 499 470
s 7314
+ 7315 1
= 7316 7257
imp 7317 89
all 7318
imp 7319 89
+ 7262 7314
= 17 7321
imp 7322 89
all 7323
imp 7324 89
imp 7325 89
imp 7320 7326
imp 7327 89
= 7 1749
imp 7329 89
all 7330
imp 7331 89
imp 7332 6259
all 7333
imp 7334 89
imp 7328 7335
imp 7336 89
imp 7337 89
imp 251 7338
imp 7339 89
imp 7340 89
all 7341
imp 7342 89
imp 7343 89
all 7344
imp 7345 89
+ 274 499
s 7347
+ 7348 1
= 7349 2562
imp 7350 89
all 7351
imp 7352 89
+ 2567 7347
= 17 7354
imp 7355 89
all 7356
imp 7357 89
imp 7358 89
imp 7353 7359
imp 7360 89
= 7 669
imp 7362 89
all 7363
imp 7364 89
= 273 3318
imp 7366 89
all 7367
imp 7368 89
+ 3323 112
= 17 7370
imp 7371 89
all 7372
imp 7373 89
imp 7374 89
imp 7369 7375
imp 7376 89
= 7 333
imp 7378 89
all 7379
imp 7380 89
imp 7381 6465
all 7382
imp 7383 89
imp 7377 7384
imp 7385 89
imp 7386 89
imp 251 7387
imp 7388 89
imp 7389 89
all 7390
imp 7391 89
imp 7392 89
all 7393
imp 7394 89
imp 7395 772
imp 7396 89
imp 7397 89
imp 272 7398
imp 7399 89
imp 7400 89
all 7401
imp 7402 89
imp 7403 89
all 7404
imp 7405 89
imp 7365 7406
all 7407
imp 7408 89
imp 7361 7409
imp 7410 89
imp 7411 89
imp 251 7412
imp 7413 89
imp 7414 89
all 7415
imp 7416 89
imp 7417 89
all 7418
imp 7419 89
= 112 244
imp 7421 89
all 7422
imp 7423 89
imp 7424 89
imp 242 7425
imp 7426 89
= 112 7321
imp 7428 89
all 7429
imp 7430 89
imp 7431 89
imp 7320 7432
imp 7433 89
= 470 265
imp 7435 89
all 7436
imp 7437 89
imp 7438 89
imp 262 7439
imp 7440 89
= 470 764
imp 7442 89
all 7443
imp 7444 89
imp 7445 89
imp 762 7446
imp 7447 89
imp 7448 89
imp 6248 7449
imp 7450 89
imp 7451 89
imp 7441 7452
imp 7453 89
imp 7454 89
all 7455
imp 7456 89
imp 7457 89
all 7458
imp 7459 89
imp 7332 7460
all 7461
imp 7462 89
imp 7434 7463
imp 7464 89
imp 7465 89
imp 7427 7466
imp 7467 89
imp 7468 89
all 7469
imp 7470 89
spec 7418 5 4558
spec 7469 1 4558
* 51 112
s 7474
= 231 7475
imp 7476 89
all 7477
imp 7478 89
* 1 7475
+ 7480 0
= 127 7481
imp 7482 89
all 7483
imp 7484 89
imp 7485 89
imp 7479 7486
imp 7487 89
= 231 1109
imp 7489 89
all 7490
imp 7491 89
= 231 275
imp 7493 89
all 7494
imp 7495 89
* 51 127
s 7497
= 7 7498
imp 7499 89
all 7500
imp 7501 89
* 1 7498
+ 7503 5
= 263 7504
imp 7505 89
all 7506
imp 7507 89
imp 7508 89
imp 7502 7509
imp 7510 89
* 51 17
s 7512
= 7 7513
imp 7514 89
all 7515
imp 7516 89
* 1 7513
+ 7518 5
= 112 7519
imp 7520 89
all 7521
imp 7522 89
imp 7523 89
imp 7517 7524
imp 7525 89
imp 7511 7526
imp 7496 7527
spec 7245 0 4558
spec 7528 0 7529
spec 235 470 4558
mp 7492 7530 7531
mp 7488 7532 4558
mp 251 4558 7533
mp 7214 4558 4558
= 1 499
imp 7536 89
* 256 470
s 7538
= 169 7539
imp 7540 89
all 7541
imp 7542 89
* 1 7539
+ 7544 17
= 499 7545
imp 7546 89
all 7547
imp 7548 89
imp 7549 89
imp 7543 7550
imp 7551 89
* 756 470
s 7553
= 755 7554
imp 7555 89
all 7556
imp 7557 89
* 1 7554
+ 7559 18
= 499 7560
imp 7561 89
all 7562
imp 7563 89
imp 7564 89
imp 7558 7565
imp 7566 89
imp 7567 89
imp 5831 7568
imp 7569 89
imp 7570 89
imp 7552 7571
imp 7572 89
imp 7573 89
all 7574
imp 7575 89
imp 7576 89
all 7577
* 256 499
s 7579
= 169 7580
imp 7581 89
all 7582
imp 7583 89
* 1 7580
+ 7585 17
= 274 7586
imp 7587 89
all 7588
imp 7589 89
imp 7590 89
imp 7584 7591
imp 7592 89
* 756 499
s 7594
= 755 7595
imp 7596 89
all 7597
imp 7598 89
* 1 7595
+ 7600 18
= 274 7601
imp 7602 89
all 7603
imp 7604 89
imp 7605 89
imp 7599 7606
imp 7607 89
imp 7608 89
imp 6248 7609
imp 7610 89
imp 7611 89
imp 7593 7612
imp 7613 89
imp 7614 89
all 7615
imp 7616 89
imp 7617 89
all 7618
imp 7619 89
imp 295 7620
spec 7621 1 4558
mp 5586 7622 4558
* 432 263
s 7624
= 169 7625
imp 7626 89
all 7627
imp 7628 89
* 1 7625
+ 7630 17
= 470 7631
imp 7632 89
all 7633
imp 7634 89
imp 7635 89
imp 7629 7636
imp 7637 89
= 3025 434
imp 7639 89
all 7640
imp 7641 89
= 3030 396
imp 7643 89
all 7644
imp 7645 89
= 3035 3521
imp 7646 7647
= 6071 586
imp 7649 89
all 7650
imp 7651 89
imp 7652 320
imp 7653 89
imp 7648 7654
imp 7655 89
= 6080 586
imp 7657 89
all 7658
imp 7659 89
imp 7660 331
= 3053 3742
imp 6122 3128
imp 7663 89
imp 7664 89
imp 7662 7665
imp 7666 89
imp 7667 89
all 7668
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
imp 7646 7679
imp 7680 89
imp 7661 7681
imp 7682 89
* 587 4374
s 7684
= 7 7685
imp 7686 89
all 7687
imp 7688 89
* 1 7685
+ 7690 5
= 351 7691
imp 7692 89
all 7693
imp 7694 89
imp 7695 89
imp 7689 7696
imp 7697 89
imp 7698 718
imp 7699 89
imp 7700 89
imp 6173 7701
imp 7702 89
imp 7703 89
imp 644 7704
imp 7705 89
imp 7706 89
imp 7683 7707
imp 7708 89
imp 7709 89
imp 7656 7710
imp 7711 89
imp 7712 89
all 7713
imp 7714 89
imp 7715 89
all 7716
imp 7717 89
imp 7718 89
all 7719
imp 7720 89
imp 7721 89
all 7722
imp 7723 89
imp 7724 89
all 7725
imp 7726 89
imp 7642 7727
imp 7642 89
imp 7729 191
imp 7730 89
imp 7728 7731
imp 7732 89
imp 7733 772
imp 7734 89
imp 7735 89
imp 272 7736
imp 7737 89
imp 7738 89
all 7739
imp 7740 89
imp 7741 89
all 7742
imp 7743 89
imp 6060 7744
all 7745
imp 7746 89
imp 6056 7747
imp 7748 89
imp 7749 89
imp 251 7750
imp 7751 89
imp 7752 89
all 7753
imp 7754 89
imp 7755 89
all 7756
imp 7757 89
* 1705 263
s 7759
= 755 7760
imp 7761 89
all 7762
imp 7763 89
* 1 7760
+ 7765 18
= 470 7766
imp 7767 89
all 7768
imp 7769 89
imp 7770 89
imp 7764 7771
imp 7772 89
imp 7773 89
imp 7758 7774
imp 7775 89
imp 7776 89
imp 7638 7777
imp 7778 89
imp 7779 89
all 7780
imp 7781 89
imp 7782 89
all 7783
imp 7784 89
* 394 470
s 7786
= 169 7787
imp 7788 89
all 7789
imp 7790 89
* 1 7787
+ 7792 17
= 499 7793
imp 7794 89
all 7795
imp 7796 89
imp 7797 89
imp 7791 7798
imp 7799 89
= 5858 704
imp 7801 89
all 7802
imp 7803 89
= 3505 4374
imp 7805 89
all 7806
imp 7807 89
= 5867 396
imp 7808 7809
= 6302 978
imp 7811 89
all 7812
imp 7813 89
imp 7814 320
imp 7815 89
imp 7810 7816
imp 7817 89
= 6311 978
imp 7819 89
all 7820
imp 7821 89
imp 7822 331
= 5883 4112
imp 6353 5911
imp 7825 89
imp 7826 89
imp 7824 7827
imp 7828 89
imp 7829 89
all 7830
imp 7831 89
imp 7832 89
all 7833
imp 7834 89
imp 7835 89
all 7836
imp 7837 89
imp 7838 89
all 7839
imp 7840 89
imp 7808 7841
imp 7842 89
imp 7823 7843
imp 7844 89
* 3316 351
s 7846
= 7 7847
imp 7848 89
all 7849
imp 7850 89
* 1 7847
+ 7852 5
= 3742 7853
imp 7854 89
all 7855
imp 7856 89
imp 7857 89
imp 7851 7858
imp 7859 89
imp 7860 718
imp 7861 89
imp 7862 89
imp 6404 7863
imp 7864 89
imp 7865 89
imp 644 7866
imp 7867 89
imp 7868 89
imp 7845 7869
imp 7870 89
imp 7871 89
imp 7818 7872
imp 7873 89
imp 7874 89
all 7875
imp 7876 89
imp 7877 89
all 7878
imp 7879 89
imp 7880 89
all 7881
imp 7882 89
imp 7883 89
all 7884
imp 7885 89
imp 7886 89
all 7887
imp 7888 89
imp 7804 7889
imp 7804 89
imp 7891 191
imp 7892 89
imp 7890 7893
imp 7894 89
imp 7895 772
imp 7896 89
imp 7897 89
imp 272 7898
imp 7899 89
imp 7900 89
all 7901
imp 7902 89
imp 7903 89
all 7904
imp 7905 89
imp 7381 7906
all 7907
imp 7908 89
imp 7377 7909
imp 7910 89
imp 7911 89
imp 251 7912
imp 7913 89
imp 7914 89
all 7915
imp 7916 89
imp 7917 89
all 7918
imp 7919 89
* 2283 470
s 7921
= 755 7922
imp 7923 89
all 7924
imp 7925 89
* 1 7922
+ 7927 18
= 499 7928
imp 7929 89
all 7930
imp 7931 89
imp 7932 89
imp 7926 7933
imp 7934 89
imp 7935 89
imp 7920 7936
imp 7937 89
imp 7938 89
imp 7800 7939
imp 7940 89
imp 7941 89
all 7942
imp 7943 89
imp 7944 89
all 7945
imp 7946 89
= 273 7625
imp 7948 89
all 7949
imp 7950 89
+ 7630 112
= 470 7952
imp 7953 89
all 7954
imp 7955 89
imp 7956 89
imp 7951 7957
imp 7958 89
s 135
+ 7960 1
= 7961 7760
imp 7962 89
all 7963
imp 7964 89
+ 7765 135
= 470 7966
imp 7967 89
all 7968
imp 7969 89
imp 7970 89
imp 7965 7971
imp 7972 89
imp 7973 89
imp 7758 7974
imp 7975 89
imp 7976 89
imp 7959 7977
imp 7978 89
imp 7979 89
all 7980
imp 7981 89
spec 7945 5 4558
spec 7980 1 4558
= 273 669
imp 7985 89
all 7986
imp 7987 89
= 433 551
imp 7989 89
all 7990
imp 7991 89
* 432 499
s 7993
= 7 7994
imp 7995 89
all 7996
imp 7997 89
* 1 7994
+ 7999 5
= 274 8000
imp 8001 89
all 8002
imp 8003 89
imp 8004 89
imp 7998 8005
imp 8006 89
= 7 7625
imp 8008 89
all 8009
imp 8010 89
+ 7630 5
= 470 8012
imp 8013 89
all 8014
imp 8015 89
imp 8016 89
imp 8011 8017
imp 8018 89
imp 8007 8019
imp 7992 8020
imp 2223 1655
all 8022
spec 8023 17 4558
spec 8021 5 8024
mp 7988 8025 4558
mp 7552 8026 4558
mp 272 4558 8027
mp 5831 4558 4558
+ 756 1
= 8030 669
imp 8031 89
all 8032
imp 8033 89
= 2612 551
imp 8035 89
all 8036
imp 8037 89
* 1705 499
s 8039
= 7 8040
imp 8041 89
all 8042
imp 8043 89
* 1 8040
+ 8045 5
= 274 8046
imp 8047 89
all 8048
imp 8049 89
imp 8050 89
imp 8044 8051
imp 8052 89
= 7 7760
imp 8054 89
all 8055
imp 8056 89
+ 7765 5
= 470 8058
imp 8059 89
all 8060
imp 8061 89
imp 8062 89
imp 8057 8063
imp 8064 89
imp 8053 8065
imp 8038 8066
spec 8023 168 4558
spec 8067 8 8068
= 273 668
imp 8070 89
all 8071
imp 8072 89
= 433 5
imp 8074 89
all 8075
imp 8076 89
= 2612 6
imp 8078 89
all 8079
imp 8080 89
imp 8077 8081
spec 175 168 4558
spec 8082 291 8083
mp 8073 8084 4558
mp 8034 8069 8085
mp 7567 8086 4558
mp 771 8029 8087
intro 8088
mp 5833 8028 8089
intro 8090
mp 5836 7984 8091
intro 8092
mp 7982 7983 8093
intro 8094
intro 8095
mp 7567 4558 4558
intro 8097
intro 8098
mp 7569 4558 8099
intro 8100
dne 8101
mp 7567 8096 8102
intro 8103
intro 8029
intro 8105
mp 7569 4558 8106
intro 8107
dne 8108
mp 5831 8104 8109
intro 8110
mp 7570 4558 4558
intro 8112
intro 8113
mp 7572 4558 8114
intro 8115
dne 8116
mp 7570 8111 8117
intro 8118
mp 7552 4558 4558
intro 8120
intro 8121
mp 7572 4558 8122
intro 8123
dne 8124
mp 7552 8119 8125
intro 8126
mp 7573 8127 4558
mp 7947 4558 8128
intro 8129
gen 8130
mp 7575 4558 8131
intro 8132
dne 8133
mp 7785 4558 8134
intro 8135
gen 8136
mp 7578 7623 8137
intro 8138
dne 8139
intro 8140
= 8 274
imp 8142 89
all 8143
imp 8144 89
spec 210 1 4558
spec 209 499 8146
spec 1219 1 4558
spec 1218 499 8148
mp 6027 8149 4558
mp 8145 8147 8150
mp 7537 8151 4558
mp 5586 8141 8152
mp 5842 4558 8153
intro 8154
= 169 1329
imp 8156 89
all 8157
imp 8158 89
* 1 1329
+ 8160 17
= 470 8161
imp 8162 89
all 8163
imp 8164 89
imp 8165 89
imp 8159 8166
imp 8167 89
* 756 263
s 8169
= 755 8170
imp 8171 89
all 8172
imp 8173 89
* 1 8170
+ 8175 18
= 470 8176
imp 8177 89
all 8178
imp 8179 89
imp 8180 89
imp 8174 8181
imp 8182 89
imp 8183 89
imp 6248 8184
imp 8185 89
imp 8186 89
imp 8168 8187
imp 8188 89
imp 8189 89
all 8190
imp 8191 89
imp 8192 89
all 8193
imp 8194 89
= 1 5
refl 1
law 8197
subst 8196 1 499 4558 8198
+ 275 1
* 1749 112
s 8201
= 8200 8202
imp 8203 89
all 8204
imp 8205 89
* 1 8202
+ 8207 274
= 127 8208
imp 8209 89
all 8210
imp 8211 89
imp 8212 89
imp 8206 8213
imp 8214 89
s 857
+ 8216 1
= 8217 312
imp 8218 89
all 8219
imp 8220 89
= 4351 3062
imp 8222 89
all 8223
imp 8224 89
+ 305 127
= 8226 335
imp 8225 8227
= 5338 434
imp 8229 89
all 8230
imp 8231 89
imp 8232 320
imp 8233 89
imp 8228 8234
imp 8235 89
= 5347 434
imp 8237 89
all 8238
imp 8239 89
imp 8240 331
+ 3062 112
= 8242 4374
= 433 4377
imp 8244 89
all 8245
imp 8246 89
+ 4382 127
= 17 8248
imp 8249 89
all 8250
imp 8251 89
imp 8252 89
imp 8247 8253
imp 8254 89
imp 8255 89
imp 4373 8256
imp 8257 89
imp 8258 89
imp 350 8259
imp 8260 89
imp 8261 89
all 8262
imp 8263 89
imp 8264 89
all 8265
imp 8266 89
imp 8267 505
imp 8268 89
imp 8269 89
imp 5389 8270
imp 8271 89
imp 8272 89
imp 8243 8273
imp 8274 89
imp 8275 89
all 8276
imp 8277 89
imp 8278 89
all 8279
imp 8280 89
imp 8281 89
all 8282
imp 8283 89
imp 8284 89
all 8285
imp 8286 89
imp 8225 8287
imp 8288 89
imp 8241 8289
imp 8290 89
* 435 3521
s 8292
= 7 8293
imp 8294 89
all 8295
imp 8296 89
* 1 8293
+ 8298 5
= 396 8299
imp 8300 89
all 8301
imp 8302 89
imp 8303 89
imp 8297 8304
imp 8305 89
imp 8306 718
imp 8307 89
imp 8308 89
imp 5440 8309
imp 8310 89
imp 8311 89
imp 644 8312
imp 8313 89
imp 8314 89
imp 8291 8315
imp 8316 89
imp 8317 89
imp 8236 8318
imp 8319 89
imp 8320 89
all 8321
imp 8322 89
imp 8323 89
all 8324
imp 8325 89
imp 8326 89
all 8327
imp 8328 89
imp 8329 89
all 8330
imp 8331 89
imp 8332 89
all 8333
imp 8334 89
imp 8221 8335
imp 8221 89
imp 8337 191
imp 8338 89
imp 8336 8339
imp 8340 89
imp 8341 772
imp 8342 89
imp 8343 89
imp 272 8344
imp 8345 89
imp 8346 89
all 8347
imp 8348 89
imp 8349 89
all 8350
imp 8351 89
imp 5327 8352
all 8353
imp 8354 89
imp 5323 8355
imp 8356 89
imp 8357 89
imp 251 8358
imp 8359 89
imp 8360 89
all 8361
imp 8362 89
imp 8363 89
all 8364
imp 8365 89
+ 274 5
s 8367
+ 8368 1
* 2560 112
s 8370
= 8369 8371
imp 8372 89
all 8373
imp 8374 89
* 1 8371
+ 8376 8367
= 127 8377
imp 8378 89
all 8379
imp 8380 89
imp 8381 89
imp 8375 8382
imp 8383 89
imp 8384 89
imp 8366 8385
imp 8386 89
imp 8387 89
imp 8215 8388
imp 8389 89
imp 8390 89
all 8391
imp 8392 89
* 669 127
s 8394
= 169 8395
imp 8396 89
all 8397
imp 8398 89
* 1 8395
+ 8400 17
= 263 8401
imp 8402 89
all 8403
imp 8404 89
imp 8405 89
imp 8399 8406
imp 8407 89
+ 978 112
s 8409
+ 8410 1
= 8411 305
imp 8412 89
all 8413
imp 8414 89
= 4096 3521
imp 8416 89
all 8417
imp 8418 89
+ 434 127
= 8420 3062
imp 8419 8421
= 5654 704
imp 8423 89
all 8424
imp 8425 89
imp 8426 320
imp 8427 89
imp 8422 8428
imp 8429 89
= 5663 704
imp 8431 89
all 8432
imp 8433 89
imp 8434 331
+ 3521 112
= 8436 351
= 433 4122
imp 8438 89
all 8439
imp 8440 89
+ 4127 127
= 17 8442
imp 8443 89
all 8444
imp 8445 89
imp 8446 89
imp 8441 8447
imp 8448 89
imp 8449 89
imp 4119 8450
imp 8451 89
imp 8452 89
imp 350 8453
imp 8454 89
imp 8455 89
all 8456
imp 8457 89
imp 8458 89
all 8459
imp 8460 89
imp 8461 505
imp 8462 89
imp 8463 89
imp 5705 8464
imp 8465 89
imp 8466 89
imp 8437 8467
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
imp 8419 8481
imp 8482 89
imp 8435 8483
imp 8484 89
* 3098 396
s 8486
= 7 8487
imp 8488 89
all 8489
imp 8490 89
* 1 8487
+ 8492 5
= 4374 8493
imp 8494 89
all 8495
imp 8496 89
imp 8497 89
imp 8491 8498
imp 8499 89
imp 8500 718
imp 8501 89
imp 8502 89
imp 5756 8503
imp 8504 89
imp 8505 89
imp 644 8506
imp 8507 89
imp 8508 89
imp 8485 8509
imp 8510 89
imp 8511 89
imp 8430 8512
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
imp 8523 89
all 8524
imp 8525 89
imp 8526 89
all 8527
imp 8528 89
imp 8415 8529
imp 8415 89
imp 8531 191
imp 8532 89
imp 8530 8533
imp 8534 89
imp 8535 772
imp 8536 89
imp 8537 89
imp 272 8538
imp 8539 89
imp 8540 89
all 8541
imp 8542 89
imp 8543 89
all 8544
imp 8545 89
imp 5643 8546
all 8547
imp 8548 89
imp 5639 8549
imp 8550 89
imp 8551 89
imp 251 8552
imp 8553 89
imp 8554 89
all 8555
imp 8556 89
imp 8557 89
all 8558
imp 8559 89
* 2227 127
s 8561
= 755 8562
imp 8563 89
all 8564
imp 8565 89
* 1 8562
+ 8567 18
= 263 8568
imp 8569 89
all 8570
imp 8571 89
imp 8572 89
imp 8566 8573
imp 8574 89
imp 8575 89
imp 8560 8576
imp 8577 89
imp 8578 89
imp 8408 8579
imp 8580 89
imp 8581 89
all 8582
imp 8583 89
imp 8584 89
spec 8585 470 4558
* 275 17
s 8587
= 1803 8588
imp 8589 89
all 8590
imp 8591 89
* 1 8588
+ 8593 499
= 112 8594
imp 8595 89
all 8596
imp 8597 89
imp 8598 89
imp 8592 8599
imp 8600 89
= 8200 553
imp 8602 89
all 8603
imp 8604 89
+ 558 274
= 17 8606
imp 8607 89
all 8608
imp 8609 89
imp 8610 89
imp 8605 8611
imp 8612 89
+ 299 112
s 8614
+ 8615 1
= 8616 333
imp 8617 89
all 8618
imp 8619 89
= 315 335
imp 8621 89
all 8622
imp 8623 89
+ 312 127
= 8625 704
imp 8624 8626
= 3718 305
imp 8628 89
all 8629
imp 8630 89
imp 8631 320
imp 8632 89
imp 8627 8633
imp 8634 89
= 3727 305
imp 8636 89
all 8637
imp 8638 89
imp 8639 331
+ 335 112
= 8641 396
= 433 399
imp 8643 89
all 8644
imp 8645 89
+ 404 127
= 17 8647
imp 8648 89
all 8649
imp 8650 89
imp 8651 89
imp 8646 8652
imp 8653 89
imp 8654 89
imp 393 8655
imp 8656 89
imp 8657 89
imp 350 8658
imp 8659 89
imp 8660 89
all 8661
imp 8662 89
imp 8663 89
all 8664
imp 8665 89
imp 8666 505
imp 8667 89
imp 8668 89
imp 3770 8669
imp 8670 89
imp 8671 89
imp 8642 8672
imp 8673 89
imp 8674 89
all 8675
imp 8676 89
imp 8677 89
all 8678
imp 8679 89
imp 8680 89
all 8681
imp 8682 89
imp 8683 89
all 8684
imp 8685 89
imp 8624 8686
imp 8687 89
imp 8640 8688
imp 8689 89
* 325 3062
s 8691
= 7 8692
imp 8693 89
all 8694
imp 8695 89
* 1 8692
+ 8697 5
= 3521 8698
imp 8699 89
all 8700
imp 8701 89
imp 8702 89
imp 8696 8703
imp 8704 89
imp 8705 718
imp 8706 89
imp 8707 89
imp 3821 8708
imp 8709 89
imp 8710 89
imp 644 8711
imp 8712 89
imp 8713 89
imp 8690 8714
imp 8715 89
imp 8716 89
imp 8635 8717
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
imp 8731 89
all 8732
imp 8733 89
imp 8620 8734
imp 8620 89
imp 8736 191
imp 8737 89
imp 8735 8738
imp 8739 89
imp 8740 772
imp 8741 89
imp 8742 89
imp 272 8743
imp 8744 89
imp 8745 89
all 8746
imp 8747 89
imp 8748 89
all 8749
imp 8750 89
imp 3707 8751
all 8752
imp 8753 89
imp 8613 8754
imp 8755 89
imp 8756 89
imp 251 8757
imp 8758 89
imp 8759 89
all 8760
imp 8761 89
imp 8762 89
all 8763
imp 8764 89
* 7255 17
s 8766
= 7316 8767
imp 8768 89
all 8769
imp 8770 89
* 1 8767
+ 8772 7314
= 112 8773
imp 8774 89
all 8775
imp 8776 89
imp 8777 89
imp 8771 8778
imp 8779 89
imp 8780 89
imp 8765 8781
imp 8782 89
imp 8783 89
imp 8601 8784
imp 8785 89
spec 8391 263 4558
* 275 127
s 8788
= 1803 8789
imp 8790 89
all 8791
imp 8792 89
* 1 8789
+ 8794 499
= 263 8795
imp 8796 89
all 8797
imp 8798 89
imp 8799 89
imp 8793 8800
imp 8801 89
= 8200 275
imp 8803 89
all 8804
imp 8805 89
+ 1749 1
= 8807 1749
imp 8808 89
all 8809
imp 8810 89
* 1749 263
s 8812
= 7 8813
imp 8814 89
all 8815
imp 8816 89
* 1 8813
+ 8818 5
= 470 8819
imp 8820 89
all 8821
imp 8822 89
imp 8823 89
imp 8817 8824
imp 8825 89
= 7 8202
imp 8827 89
all 8828
imp 8829 89
+ 8207 5
= 127 8831
imp 8832 89
all 8833
imp 8834 89
imp 8835 89
imp 8830 8836
imp 8837 89
imp 8826 8838
imp 8811 8839
imp 1456 1669
imp 7274 8841
all 8842
spec 8843 499 4558
spec 8840 470 8844
spec 92 1109 4558
mp 8806 8845 8846
mp 8802 8847 4558
mp 8601 4558 8848
mp 8765 4558 4558
mp 8780 8850 4558
intro 8851
mp 8783 8849 8852
intro 8853
mp 8786 8787 8854
intro 8855
mp 8393 8586 8856
intro 8857
subst 8195 499 1 8199 8858
mp 5842 4558 8859
intro 8860
mp 7537 8155 8861
intro 8862
dne 8863
intro 8864
gen 8865
mp 6029 7535 8866
intro 8867
mp 7216 7534 8868
intro 8869
mp 7219 7473 8870
intro 8871
mp 7471 7472 8872
intro 8873
intro 8874
mp 7246 4558 4558
intro 8876
intro 8877
mp 7248 4558 8878
intro 8879
dne 8880
mp 7246 8875 8881
intro 8882
intro 7535
intro 8884
mp 7248 4558 8885
intro 8886
dne 8887
mp 7214 8883 8888
intro 8889
mp 7249 8890 4558
mp 7420 4558 8891
intro 8892
gen 8893
mp 7251 4558 8894
intro 8895
dne 8896
mp 7346 4558 8897
intro 8898
gen 8899
mp 7254 7313 8900
intro 8901
dne 8902
intro 8903
mp 3909 4558 4558
intro 8905
intro 8906
mp 3911 4558 8907
intro 8908
dne 8909
mp 3909 8904 8910
intro 8911
mp 2121 4558 4558
intro 8913
intro 8914
mp 3911 4558 8915
intro 8916
dne 8917
mp 2121 8912 8918
intro 8919
mp 3912 4558 4558
intro 8921
intro 8922
mp 3914 4558 8923
intro 8924
dne 8925
mp 3912 8920 8926
intro 8927
mp 251 4558 4558
intro 8929
intro 8930
mp 3914 4558 8931
intro 8932
dne 8933
mp 251 8928 8934
intro 8935
mp 3915 8936 4558
mp 7225 4558 8937
intro 8938
gen 8939
mp 3917 4558 8940
intro 8941
dne 8942
mp 7199 4558 8943
intro 8944
gen 8945
mp 3920 4558 8946
intro 8947
dne 8948
intro 8949
intro 8950
gen 8951
gen 8952
gen 8953
gen 8954
gen 8955
gen 8956
gen 8957
gen 8958
mp 4069 7174 8959
intro 8960
imp 4305 3668
all 8962
imp 8963 89
imp 2052 8964
imp 8965 89
imp 8966 89
imp 251 8967
imp 8968 89
imp 8969 89
all 8970
imp 8971 89
imp 8972 89
all 8973
imp 8974 89
imp 8975 89
all 8976
imp 8977 89
imp 3685 8978
all 8979
s 2163
+ 8981 1
= 8982 291
imp 8983 89
all 8984
imp 8985 89
+ 310 1
= 8987 586
imp 8988 89
all 8989
imp 8990 89
+ 541 127
= 8992 299
imp 8991 8993
= 3030 310
imp 8995 89
all 8996
imp 8997 89
imp 8998 320
imp 8999 89
imp 8994 9000
imp 9001 89
+ 587 1
= 9003 310
imp 9004 89
all 9005
imp 9006 89
imp 9007 331
= 8409 312
= 395 3100
imp 9010 89
all 9011
imp 9012 89
+ 3105 263
= 17 9014
imp 9015 89
all 9016
imp 9017 89
imp 9018 89
imp 9013 9019
imp 9020 89
imp 9021 89
imp 3097 9022
imp 9023 89
imp 9024 89
imp 350 9025
imp 9026 89
imp 9027 89
all 9028
imp 9029 89
imp 9030 89
all 9031
imp 9032 89
= 169 704
imp 9034 89
all 9035
imp 9036 89
imp 9037 390
all 9038
all 9039
* 325 5
s 9041
= 433 9042
imp 9043 89
all 9044
imp 9045 89
* 1 9042
+ 9047 127
= 17 9048
imp 9049 89
all 9050
imp 9051 89
imp 9052 89
imp 9046 9053
imp 9054 89
imp 9055 89
imp 9040 9056
imp 9057 89
imp 9058 89
imp 350 9059
imp 9060 89
imp 9061 89
all 9062
imp 9063 89
imp 9064 89
all 9065
imp 9066 89
imp 9067 505
imp 9068 89
imp 9069 89
imp 9033 9070
imp 9071 89
imp 9072 89
imp 9009 9073
imp 9074 89
imp 9075 89
all 9076
imp 9077 89
imp 9078 89
all 9079
imp 9080 89
imp 9081 89
all 9082
imp 9083 89
imp 9084 89
all 9085
imp 9086 89
imp 8991 9087
imp 9088 89
imp 9008 9089
imp 9090 89
* 5 312
s 9092
+ 9093 1
= 9094 376
imp 9095 89
all 9096
imp 9097 89
+ 381 9092
= 127 9099
imp 9100 89
all 9101
imp 9102 89
imp 9103 89
imp 9098 9104
imp 9105 89
imp 370 9106
imp 648 9107
all 9108
all 9109
imp 9110 685
imp 9111 89
imp 9112 89
imp 350 9113
imp 9114 89
imp 9115 89
all 9116
imp 9117 89
imp 9118 89
all 9119
imp 9120 89
* 1857 978
s 9122
= 7 9123
imp 9124 89
all 9125
imp 9126 89
* 1 9123
+ 9128 5
= 333 9129
imp 9130 89
all 9131
imp 9132 89
imp 9133 89
imp 9127 9134
imp 9135 89
imp 9136 718
imp 9137 89
imp 9138 89
imp 9121 9139
imp 9140 89
imp 9141 89
imp 644 9142
imp 9143 89
imp 9144 89
imp 9091 9145
imp 9146 89
imp 9147 89
imp 9002 9148
imp 9149 89
imp 9150 89
all 9151
imp 9152 89
imp 9153 89
all 9154
imp 9155 89
imp 9156 89
all 9157
imp 9158 89
imp 9159 89
all 9160
imp 9161 89
imp 9162 89
all 9163
imp 9164 89
imp 8986 9165
imp 8986 89
imp 9167 191
imp 9168 89
imp 9166 9169
imp 9170 89
imp 9171 772
imp 9172 89
imp 9173 89
imp 272 9174
imp 9175 89
imp 9176 89
all 9177
imp 9178 89
imp 9179 89
all 9180
imp 9181 89
imp 255 9182
all 9183
imp 9184 89
imp 2025 9185
imp 9186 89
imp 9187 89
imp 251 9188
imp 9189 89
imp 9190 89
all 9191
imp 9192 89
imp 9193 89
all 9194
imp 9195 89
imp 9196 89
all 9197
imp 9198 89
ind 3685
spec 9197 0 4558
= 830 291
imp 9202 89
all 9203
imp 9204 89
= 835 586
imp 9206 89
all 9207
imp 9208 89
= 840 299
imp 9209 9210
= 3030 541
imp 9212 89
all 9213
imp 9214 89
imp 9215 320
imp 9216 89
imp 9211 9217
imp 9218 89
= 9003 541
imp 9220 89
all 9221
imp 9222 89
imp 9223 331
= 857 312
imp 9033 920
imp 9226 89
imp 9227 89
imp 9225 9228
imp 9229 89
imp 9230 89
all 9231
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
imp 9209 9242
imp 9243 89
imp 9224 9244
imp 9245 89
* 551 978
s 9247
= 7 9248
imp 9249 89
all 9250
imp 9251 89
* 1 9248
+ 9253 5
= 333 9254
imp 9255 89
all 9256
imp 9257 89
imp 9258 89
imp 9252 9259
imp 9260 89
imp 9261 718
imp 9262 89
imp 9263 89
imp 9121 9264
imp 9265 89
imp 9266 89
imp 644 9267
imp 9268 89
imp 9269 89
imp 9246 9270
imp 9271 89
imp 9272 89
imp 9219 9273
imp 9274 89
imp 9275 89
all 9276
imp 9277 89
imp 9278 89
all 9279
imp 9280 89
imp 9281 89
all 9282
imp 9283 89
imp 9284 89
all 9285
imp 9286 89
imp 9287 89
all 9288
imp 9289 89
imp 9205 9290
imp 9205 89
imp 9292 191
imp 9293 89
imp 9291 9294
imp 9295 89
imp 9296 772
imp 9297 89
imp 9298 89
imp 272 9299
imp 9300 89
imp 9301 89
all 9302
imp 9303 89
imp 9304 89
all 9305
imp 9306 89
imp 255 9307
all 9308
imp 9309 89
imp 251 9310
imp 9311 89
imp 9312 89
imp 251 9313
imp 9314 89
imp 9315 89
all 9316
imp 9317 89
imp 9318 89
all 9319
imp 9320 89
= 830 668
imp 9322 89
all 9323
imp 9324 89
= 835 978
imp 9326 89
all 9327
imp 9328 89
= 840 586
imp 9329 9330
= 3505 541
imp 9332 89
all 9333
imp 9334 89
imp 9335 320
imp 9336 89
imp 9331 9337
imp 9338 89
= 3514 541
imp 9340 89
all 9341
imp 9342 89
imp 9343 331
= 857 305
imp 3556 920
imp 9346 89
imp 9347 89
imp 9345 9348
imp 9349 89
imp 9350 89
all 9351
imp 9352 89
imp 9353 89
all 9354
imp 9355 89
imp 9356 89
all 9357
imp 9358 89
imp 9359 89
all 9360
imp 9361 89
imp 9329 9362
imp 9363 89
imp 9344 9364
imp 9365 89
* 551 333
s 9367
= 7 9368
imp 9369 89
all 9370
imp 9371 89
* 1 9368
+ 9373 5
= 312 9374
imp 9375 89
all 9376
imp 9377 89
imp 9378 89
imp 9372 9379
imp 9380 89
imp 9381 718
imp 9382 89
imp 9383 89
imp 971 9384
imp 9385 89
imp 9386 89
imp 644 9387
imp 9388 89
imp 9389 89
imp 9366 9390
imp 9391 89
imp 9392 89
imp 9339 9393
imp 9394 89
imp 9395 89
all 9396
imp 9397 89
imp 9398 89
all 9399
imp 9400 89
imp 9401 89
all 9402
imp 9403 89
imp 9404 89
all 9405
imp 9406 89
imp 9407 89
all 9408
imp 9409 89
imp 9325 9410
imp 9325 89
imp 9412 191
imp 9413 89
imp 9411 9414
imp 9415 89
imp 9416 772
imp 9417 89
imp 9418 89
imp 272 9419
imp 9420 89
imp 9421 89
all 9422
imp 9423 89
imp 9424 89
all 9425
imp 9426 89
imp 255 9427
all 9428
imp 9429 89
imp 251 9430
imp 9431 89
imp 9432 89
imp 251 9433
imp 9434 89
imp 9435 89
all 9436
imp 9437 89
imp 9438 89
all 9439
imp 9440 89
all 9441
* 551 312
s 9443
= 7 9444
imp 9445 89
all 9446
imp 9447 89
* 1 9444
+ 9449 5
= 305 9450
imp 9451 89
all 9452
imp 9453 89
imp 9454 89
imp 9448 9455
imp 9456 89
imp 9457 718
imp 9458 89
imp 9459 89
imp 971 9460
imp 9461 89
imp 9462 89
imp 644 9463
imp 9464 89
imp 9465 89
imp 941 9466
imp 9467 89
imp 9468 89
imp 850 9469
imp 9470 89
imp 9471 89
all 9472
imp 9473 89
imp 9474 89
all 9475
imp 9476 89
imp 9477 89
all 9478
imp 9479 89
imp 9480 89
all 9481
imp 9482 89
imp 9483 89
all 9484
imp 9485 89
imp 834 9486
imp 9487 1020
imp 9488 89
imp 9489 772
imp 9490 89
imp 9491 89
imp 272 9492
imp 9493 89
imp 9494 89
all 9495
imp 9496 89
imp 9497 89
all 9498
imp 9499 89
imp 255 9500
all 9501
imp 9502 89
imp 251 9503
imp 9504 89
imp 9505 89
imp 251 9506
imp 9507 89
imp 9508 89
all 9509
imp 9510 89
imp 9511 89
all 9512
imp 9513 89
all 9514
all 9515
= 434 980
imp 9517 89
all 9518
imp 9519 89
imp 9520 89
imp 977 9521
imp 9522 89
imp 9523 718
imp 9524 89
imp 9525 89
imp 971 9526
imp 9527 89
imp 9528 89
imp 644 9529
imp 9530 89
imp 9531 89
imp 941 9532
imp 9533 89
imp 9534 89
imp 850 9535
imp 9536 89
imp 9537 89
all 9538
imp 9539 89
imp 9540 89
all 9541
imp 9542 89
imp 9543 89
all 9544
imp 9545 89
imp 9546 89
all 9547
imp 9548 89
imp 9549 89
all 9550
imp 9551 89
imp 834 9552
imp 9553 1020
imp 9554 89
imp 9555 772
imp 9556 89
imp 9557 89
imp 272 9558
imp 9559 89
imp 9560 89
all 9561
imp 9562 89
imp 9563 89
all 9564
imp 9565 89
imp 255 9566
all 9567
imp 9568 89
imp 251 9569
imp 9570 89
imp 9571 89
imp 251 9572
imp 9573 89
imp 9574 89
all 9575
imp 9576 89
imp 9577 89
all 9578
imp 9579 89
all 9580
all 9581
all 9582
spec 1051 127 4558
spec 9583 112 9584
spec 9516 17 9585
spec 9442 5 9586
spec 9321 1 9587
mp 1047 9201 9588
intro 9589
mp 9199 9200 9590
imp 4871 3469
imp 9592 89
imp 9593 89
imp 251 9594
imp 9595 89
imp 9596 89
all 9597
imp 9598 89
imp 9599 89
all 9600
imp 9601 89
imp 9602 89
all 9603
imp 9604 89
imp 3447 89
all 9606
+ 263 17
s 9608
+ 9609 1
= 9610 499
imp 9611 89
all 9612
imp 9613 89
= 2796 310
imp 9615 89
all 9616
imp 9617 89
+ 291 127
= 9619 541
imp 9618 9620
= 8987 668
imp 9622 89
all 9623
imp 9624 89
imp 9625 320
imp 9626 89
imp 9621 9627
imp 9628 89
+ 1857 1
= 9630 668
imp 9631 89
all 9632
imp 9633 89
imp 9634 331
= 8614 978
= 395 9042
imp 9637 89
all 9638
imp 9639 89
+ 9047 263
= 17 9641
imp 9642 89
all 9643
imp 9644 89
imp 9645 89
imp 9640 9646
imp 9647 89
imp 9648 89
imp 9040 9649
imp 9650 89
imp 9651 89
imp 350 9652
imp 9653 89
imp 9654 89
all 9655
imp 9656 89
imp 9657 89
all 9658
imp 9659 89
= 433 2821
imp 9661 89
all 9662
imp 9663 89
+ 2826 127
= 17 9665
imp 9666 89
all 9667
imp 9668 89
imp 9669 89
imp 9664 9670
imp 9671 89
imp 9672 89
imp 2818 9673
imp 9674 89
imp 9675 89
imp 350 9676
imp 9677 89
imp 9678 89
all 9679
imp 9680 89
imp 9681 89
all 9682
imp 9683 89
imp 9684 505
imp 9685 89
imp 9686 89
imp 9660 9687
imp 9688 89
imp 9689 89
imp 9636 9690
imp 9691 89
imp 9692 89
all 9693
imp 9694 89
imp 9695 89
all 9696
imp 9697 89
imp 9698 89
all 9699
imp 9700 89
imp 9701 89
all 9702
imp 9703 89
imp 9618 9704
imp 9705 89
imp 9635 9706
imp 9707 89
* 5 978
s 9709
+ 9710 1
= 9711 376
imp 9712 89
all 9713
imp 9714 89
+ 381 9709
= 127 9716
imp 9717 89
all 9718
imp 9719 89
imp 9720 89
imp 9715 9721
imp 9722 89
imp 370 9723
imp 1745 9724
all 9725
all 9726
imp 9727 2448
imp 9728 89
imp 9729 89
imp 350 9730
imp 9731 89
imp 9732 89
all 9733
imp 9734 89
imp 9735 89
all 9736
imp 9737 89
* 669 299
s 9739
= 7 9740
imp 9741 89
all 9742
imp 9743 89
* 1 9740
+ 9745 5
= 586 9746
imp 9747 89
all 9748
imp 9749 89
imp 9750 89
imp 9744 9751
imp 9752 89
imp 9753 718
imp 9754 89
imp 9755 89
imp 9738 9756
imp 9757 89
imp 9758 89
imp 2930 9759
imp 9760 89
imp 9761 89
imp 9708 9762
imp 9763 89
imp 9764 89
imp 9629 9765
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
imp 9779 89
all 9780
imp 9781 89
imp 9614 9782
imp 9614 89
imp 9784 191
imp 9785 89
imp 9783 9786
imp 9787 89
imp 9788 89
all 9789
imp 9790 89
= 2784 274
imp 9792 89
all 9793
imp 9794 89
= 536 299
imp 9796 89
all 9797
imp 9798 89
= 2793 310
imp 9799 9800
= 304 274
imp 9802 89
all 9803
imp 9804 89
imp 9805 320
imp 9806 89
imp 9801 9807
imp 9808 89
= 851 274
imp 9810 89
all 9811
imp 9812 89
imp 9813 331
= 542 333
imp 882 2849
imp 9816 89
imp 9817 89
imp 9815 9818
imp 9819 89
imp 9820 89
all 9821
imp 9822 89
imp 9823 89
all 9824
imp 9825 89
imp 9826 89
all 9827
imp 9828 89
imp 9829 89
all 9830
imp 9831 89
imp 9799 9832
imp 9833 89
imp 9814 9834
imp 9835 89
imp 1745 957
all 9837
all 9838
imp 9839 2448
imp 9840 89
imp 9841 89
imp 350 9842
imp 9843 89
imp 9844 89
all 9845
imp 9846 89
imp 9847 89
all 9848
imp 9849 89
* 275 586
s 9851
= 7 9852
imp 9853 89
all 9854
imp 9855 89
* 1 9852
+ 9857 5
= 978 9858
imp 9859 89
all 9860
imp 9861 89
imp 9862 89
imp 9856 9863
imp 9864 89
imp 9865 718
imp 9866 89
imp 9867 89
imp 9850 9868
imp 9869 89
imp 9870 89
imp 2930 9871
imp 9872 89
imp 9873 89
imp 9836 9874
imp 9875 89
imp 9876 89
imp 9809 9877
imp 9878 89
imp 9879 89
all 9880
imp 9881 89
imp 9882 89
all 9883
imp 9884 89
imp 9885 89
all 9886
imp 9887 89
imp 9888 89
all 9889
imp 9890 89
imp 9891 89
all 9892
imp 9893 89
imp 9795 9894
imp 9795 89
imp 9896 191
imp 9897 89
imp 9895 9898
imp 9899 89
imp 9900 89
all 9901
imp 9902 89
all 9903
= 2784 291
imp 9905 89
all 9906
imp 9907 89
= 536 586
imp 9909 89
all 9910
imp 9911 89
= 2793 299
imp 9912 9913
= 3030 274
imp 9915 89
all 9916
imp 9917 89
imp 9918 320
imp 9919 89
imp 9914 9920
imp 9921 89
= 9003 274
imp 9923 89
all 9924
imp 9925 89
imp 9926 331
= 542 312
imp 9033 2849
imp 9929 89
imp 9930 89
imp 9928 9931
imp 9932 89
imp 9933 89
all 9934
imp 9935 89
imp 9936 89
all 9937
imp 9938 89
imp 9939 89
all 9940
imp 9941 89
imp 9942 89
all 9943
imp 9944 89
imp 9912 9945
imp 9946 89
imp 9927 9947
imp 9948 89
* 275 978
s 9950
= 7 9951
imp 9952 89
all 9953
imp 9954 89
* 1 9951
+ 9956 5
= 333 9957
imp 9958 89
all 9959
imp 9960 89
imp 9961 89
imp 9955 9962
imp 9963 89
imp 9964 718
imp 9965 89
imp 9966 89
imp 2960 9967
imp 9968 89
imp 9969 89
imp 2930 9970
imp 9971 89
imp 9972 89
imp 9949 9973
imp 9974 89
imp 9975 89
imp 9922 9976
imp 9977 89
imp 9978 89
all 9979
imp 9980 89
imp 9981 89
all 9982
imp 9983 89
imp 9984 89
all 9985
imp 9986 89
imp 9987 89
all 9988
imp 9989 89
imp 9990 89
all 9991
imp 9992 89
imp 9908 9993
imp 9908 89
imp 9995 191
imp 9996 89
imp 9994 9997
imp 9998 89
imp 9999 89
all 10000
imp 10001 89
all 10002
all 10003
* 275 333
s 10005
= 7 10006
imp 10007 89
all 10008
imp 10009 89
* 1 10006
+ 10011 5
= 312 10012
imp 10013 89
all 10014
imp 10015 89
imp 10016 89
imp 10010 10017
imp 10018 89
imp 10019 718
imp 10020 89
imp 10021 89
imp 2960 10022
imp 10023 89
imp 10024 89
imp 2930 10025
imp 10026 89
imp 10027 89
imp 2870 10028
imp 10029 89
imp 10030 89
imp 2804 10031
imp 10032 89
imp 10033 89
all 10034
imp 10035 89
imp 10036 89
all 10037
imp 10038 89
imp 10039 89
all 10040
imp 10041 89
imp 10042 89
all 10043
imp 10044 89
imp 10045 89
all 10046
imp 10047 89
imp 2788 10048
imp 10049 3008
imp 10050 89
imp 10051 89
all 10052
imp 10053 89
all 10054
all 10055
all 10056
= 305 2968
imp 10058 89
all 10059
imp 10060 89
imp 10061 89
imp 2966 10062
imp 10063 89
imp 10064 718
imp 10065 89
imp 10066 89
imp 2960 10067
imp 10068 89
imp 10069 89
imp 2930 10070
imp 10071 89
imp 10072 89
imp 2870 10073
imp 10074 89
imp 10075 89
imp 2804 10076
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
imp 2788 10093
imp 10094 3008
imp 10095 89
imp 10096 89
all 10097
imp 10098 89
all 10099
all 10100
all 10101
all 10102
spec 3018 470 4558
spec 10103 263 10104
spec 10057 127 10105
spec 10004 112 10106
spec 9904 17 10107
spec 9791 5 10108
= 5858 310
imp 10110 89
all 10111
imp 10112 89
= 3505 312
imp 10114 89
all 10115
imp 10116 89
= 5867 333
imp 10117 10118
= 4898 978
imp 10120 89
all 10121
imp 10122 89
imp 10123 320
imp 10124 89
imp 10119 10125
imp 10126 89
= 4907 978
imp 10128 89
all 10129
imp 10130 89
imp 10131 331
= 5883 704
imp 4948 5911
imp 10134 89
imp 10135 89
imp 10133 10136
imp 10137 89
imp 10138 89
all 10139
imp 10140 89
imp 10141 89
all 10142
imp 10143 89
imp 10144 89
all 10145
imp 10146 89
imp 10147 89
all 10148
imp 10149 89
imp 10117 10150
imp 10151 89
imp 10132 10152
imp 10153 89
* 3316 305
s 10155
= 7 10156
imp 10157 89
all 10158
imp 10159 89
* 1 10156
+ 10161 5
= 434 10162
imp 10163 89
all 10164
imp 10165 89
imp 10166 89
imp 10160 10167
imp 10168 89
imp 10169 718
imp 10170 89
imp 10171 89
imp 4999 10172
imp 10173 89
imp 10174 89
imp 644 10175
imp 10176 89
imp 10177 89
imp 10154 10178
imp 10179 89
imp 10180 89
imp 10127 10181
imp 10182 89
imp 10183 89
all 10184
imp 10185 89
imp 10186 89
all 10187
imp 10188 89
imp 10189 89
all 10190
imp 10191 89
imp 10192 89
all 10193
imp 10194 89
imp 10195 89
all 10196
imp 10197 89
imp 10113 10198
imp 10113 89
imp 10200 191
imp 10201 89
imp 10199 10202
imp 10203 89
imp 10204 772
imp 10205 89
imp 10206 89
imp 272 10207
imp 10208 89
imp 10209 89
all 10210
imp 10211 89
imp 10212 89
all 10213
imp 10214 89
imp 5311 10215
all 10216
imp 10217 89
imp 5307 10218
imp 10219 89
imp 10220 89
imp 251 10221
imp 10222 89
imp 10223 89
all 10224
imp 10225 89
imp 10226 89
all 10227
imp 10228 89
imp 10229 89
all 10230
imp 10231 89
spec 10230 8 4558
imp 3925 10215
all 10234
imp 10235 89
imp 5556 10236
imp 10237 89
imp 10238 89
imp 251 10239
imp 10240 89
imp 10241 89
all 10242
imp 10243 89
imp 10244 89
all 10245
imp 10246 89
= 7176 499
imp 10248 89
all 10249
imp 10250 89
= 395 291
imp 10252 89
all 10253
imp 10254 89
imp 10255 534
= 3261 263
imp 10257 89
all 10258
imp 10259 89
= 3283 274
imp 3343 620
imp 10262 89
imp 10263 89
imp 578 10264
imp 10265 89
imp 10266 89
imp 10261 10267
imp 10268 89
imp 10269 89
all 10270
imp 10271 89
imp 10272 89
all 10273
imp 10274 89
imp 10275 89
all 10276
imp 10277 89
imp 10278 89
all 10279
imp 10280 89
imp 10260 10281
imp 10282 89
imp 10256 10283
imp 10284 89
imp 547 9724
all 10286
all 10287
= 433 553
imp 10289 89
all 10290
imp 10291 89
+ 558 127
= 17 10293
imp 10294 89
all 10295
imp 10296 89
imp 10297 89
imp 10292 10298
imp 10299 89
imp 10300 89
imp 10288 10301
imp 10302 89
imp 10303 89
imp 350 10304
imp 10305 89
imp 10306 89
all 10307
imp 10308 89
imp 10309 89
all 10310
imp 10311 89
imp 10312 9756
imp 10313 89
imp 10314 89
imp 10285 10315
imp 10316 89
imp 10317 89
imp 9708 10318
imp 10319 89
imp 10320 89
imp 9629 10321
imp 10322 89
imp 10323 89
all 10324
imp 10325 89
imp 10326 89
all 10327
imp 10328 89
imp 10329 89
all 10330
imp 10331 89
imp 10332 89
all 10333
imp 10334 89
imp 10335 89
all 10336
imp 10337 89
imp 10251 10338
imp 10251 89
imp 10340 191
imp 10341 89
imp 10339 10342
imp 10343 89
imp 5614 10218
imp 10345 89
imp 10346 89
imp 251 10347
imp 10348 89
imp 10349 89
all 10350
imp 10351 89
imp 10352 89
all 10353
imp 10354 89
imp 10344 10355
imp 10247 10356
s 542
+ 10358 1
= 10359 299
imp 10360 89
all 10361
imp 10362 89
= 3038 305
imp 10364 89
all 10365
imp 10366 89
+ 978 127
= 10368 312
imp 10367 10369
= 315 333
imp 10371 89
all 10372
imp 10373 89
imp 10374 320
imp 10375 89
imp 10370 10376
imp 10377 89
= 326 333
imp 10379 89
all 10380
imp 10381 89
imp 10382 331
+ 434 112
= 10384 335
= 433 3065
imp 10386 89
all 10387
imp 10388 89
+ 3070 127
= 17 10390
imp 10391 89
all 10392
imp 10393 89
imp 10394 89
imp 10389 10395
imp 10396 89
imp 10397 89
imp 3061 10398
imp 10399 89
imp 10400 89
imp 350 10401
imp 10402 89
imp 10403 89
all 10404
imp 10405 89
imp 10406 89
all 10407
imp 10408 89
imp 10409 505
imp 10410 89
imp 10411 89
imp 424 10412
imp 10413 89
imp 10414 89
imp 10385 10415
imp 10416 89
imp 10417 89
all 10418
imp 10419 89
imp 10420 89
all 10421
imp 10422 89
imp 10423 89
all 10424
imp 10425 89
imp 10426 89
all 10427
imp 10428 89
imp 10367 10429
imp 10430 89
imp 10383 10431
imp 10432 89
* 2819 434
s 10434
= 7 10435
imp 10436 89
all 10437
imp 10438 89
* 1 10435
+ 10440 5
= 704 10441
imp 10442 89
all 10443
imp 10444 89
imp 10445 89
imp 10439 10446
imp 10447 89
imp 10448 718
imp 10449 89
imp 10450 89
imp 696 10451
imp 10452 89
imp 10453 89
imp 644 10454
imp 10455 89
imp 10456 89
imp 10433 10457
imp 10458 89
imp 10459 89
imp 10378 10460
imp 10461 89
imp 10462 89
all 10463
imp 10464 89
imp 10465 89
all 10466
imp 10467 89
imp 10468 89
all 10469
imp 10470 89
imp 10471 89
all 10472
imp 10473 89
imp 10474 89
all 10475
imp 10476 89
imp 10363 10477
imp 10363 89
imp 10479 191
imp 10480 89
imp 10478 10481
imp 10482 89
imp 10483 772
imp 10484 89
imp 10485 89
imp 272 10486
imp 10487 89
imp 10488 89
all 10489
imp 10490 89
imp 10491 89
all 10492
imp 10493 89
imp 5586 10494
all 10495
imp 10496 89
imp 1124 10497
imp 10498 89
imp 10499 89
imp 251 10500
imp 10501 89
imp 10502 89
all 10503
imp 10504 89
imp 10505 89
all 10506
imp 10507 89
= 7202 274
imp 10509 89
all 10510
imp 10511 89
= 395 668
imp 10513 89
all 10514
imp 10515 89
imp 10516 534
= 2796 263
imp 10518 89
all 10519
imp 10520 89
= 8614 274
imp 9684 620
imp 10523 89
imp 10524 89
imp 578 10525
imp 10526 89
imp 10527 89
imp 10522 10528
imp 10529 89
imp 10530 89
all 10531
imp 10532 89
imp 10533 89
all 10534
imp 10535 89
imp 10536 89
all 10537
imp 10538 89
imp 10539 89
all 10540
imp 10541 89
imp 10521 10542
imp 10543 89
imp 10517 10544
imp 10545 89
imp 1853 957
all 10547
all 10548
imp 10549 1873
imp 10550 89
imp 10551 89
imp 350 10552
imp 10553 89
imp 10554 89
all 10555
imp 10556 89
imp 10557 89
all 10558
imp 10559 89
imp 10560 990
imp 10561 89
imp 10562 89
imp 10546 10563
imp 10564 89
imp 10565 89
imp 941 10566
imp 10567 89
imp 10568 89
imp 850 10569
imp 10570 89
imp 10571 89
all 10572
imp 10573 89
imp 10574 89
all 10575
imp 10576 89
imp 10577 89
all 10578
imp 10579 89
imp 10580 89
all 10581
imp 10582 89
imp 10583 89
all 10584
imp 10585 89
imp 10512 10586
imp 10512 89
imp 10588 191
imp 10589 89
imp 10587 10590
imp 10591 89
imp 6027 10494
all 10593
imp 10594 89
imp 6023 10595
imp 10596 89
imp 10597 89
imp 251 10598
imp 10599 89
imp 10600 89
all 10601
imp 10602 89
imp 10603 89
all 10604
imp 10605 89
imp 10592 10606
imp 10508 10607
all 10608
s 3283
+ 10610 1
= 10611 586
imp 10612 89
all 10613
imp 10614 89
= 4898 434
imp 10616 89
all 10617
imp 10618 89
+ 333 127
= 10620 305
imp 10619 10621
= 4351 312
imp 10623 89
all 10624
imp 10625 89
imp 10626 320
imp 10627 89
imp 10622 10628
imp 10629 89
= 4360 312
imp 10631 89
all 10632
imp 10633 89
imp 10634 331
+ 704 112
= 10636 3062
= 433 4923
imp 10638 89
all 10639
imp 10640 89
+ 4928 127
= 17 10642
imp 10643 89
all 10644
imp 10645 89
imp 10646 89
imp 10641 10647
imp 10648 89
imp 10649 89
imp 4920 10650
imp 10651 89
imp 10652 89
imp 350 10653
imp 10654 89
imp 10655 89
all 10656
imp 10657 89
imp 10658 89
all 10659
imp 10660 89
imp 10661 505
imp 10662 89
imp 10663 89
imp 4402 10664
imp 10665 89
imp 10666 89
imp 10637 10667
imp 10668 89
imp 10669 89
all 10670
imp 10671 89
imp 10672 89
all 10673
imp 10674 89
imp 10675 89
all 10676
imp 10677 89
imp 10678 89
all 10679
imp 10680 89
imp 10619 10681
imp 10682 89
imp 10635 10683
imp 10684 89
* 890 704
s 10686
= 7 10687
imp 10688 89
all 10689
imp 10690 89
* 1 10687
+ 10692 5
= 335 10693
imp 10694 89
all 10695
imp 10696 89
imp 10697 89
imp 10691 10698
imp 10699 89
imp 10700 718
imp 10701 89
imp 10702 89
imp 4453 10703
imp 10704 89
imp 10705 89
imp 644 10706
imp 10707 89
imp 10708 89
imp 10685 10709
imp 10710 89
imp 10711 89
imp 10630 10712
imp 10713 89
imp 10714 89
all 10715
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
imp 10615 10729
imp 10615 89
imp 10731 191
imp 10732 89
imp 10730 10733
imp 10734 89
imp 10735 772
imp 10736 89
imp 10737 89
imp 272 10738
imp 10739 89
imp 10740 89
all 10741
imp 10742 89
imp 10743 89
all 10744
imp 10745 89
imp 3023 10746
all 10747
imp 10748 89
imp 2121 10749
imp 10750 89
imp 10751 89
imp 251 10752
imp 10753 89
imp 10754 89
all 10755
imp 10756 89
imp 10757 89
all 10758
imp 10759 89
imp 3466 10746
all 10761
imp 10762 89
imp 3462 10763
imp 10764 89
imp 10765 89
imp 251 10766
imp 10767 89
imp 10768 89
all 10769
imp 10770 89
imp 10771 89
all 10772
imp 10773 89
imp 9171 10774
imp 10760 10775
all 10776
all 10777
= 3025 978
imp 10779 89
all 10780
imp 10781 89
= 3030 704
imp 10783 89
all 10784
imp 10785 89
= 3035 434
imp 10786 10787
= 4096 586
imp 10789 89
all 10790
imp 10791 89
imp 10792 320
imp 10793 89
imp 10788 10794
imp 10795 89
= 4105 586
imp 10797 89
all 10798
imp 10799 89
imp 10800 331
= 3053 3521
imp 4147 3128
imp 10803 89
imp 10804 89
imp 10802 10805
imp 10806 89
imp 10807 89
all 10808
imp 10809 89
imp 10810 89
all 10811
imp 10812 89
imp 10813 89
all 10814
imp 10815 89
imp 10816 89
all 10817
imp 10818 89
imp 10786 10819
imp 10820 89
imp 10801 10821
imp 10822 89
* 587 335
s 10824
= 7 10825
imp 10826 89
all 10827
imp 10828 89
* 1 10825
+ 10830 5
= 3062 10831
imp 10832 89
all 10833
imp 10834 89
imp 10835 89
imp 10829 10836
imp 10837 89
imp 10838 718
imp 10839 89
imp 10840 89
imp 4198 10841
imp 10842 89
imp 10843 89
imp 644 10844
imp 10845 89
imp 10846 89
imp 10823 10847
imp 10848 89
imp 10849 89
imp 10796 10850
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
imp 10861 89
all 10862
imp 10863 89
imp 10864 89
all 10865
imp 10866 89
imp 10782 10867
imp 10782 89
imp 10869 191
imp 10870 89
imp 10868 10871
imp 10872 89
imp 10873 772
imp 10874 89
imp 10875 89
imp 272 10876
imp 10877 89
imp 10878 89
all 10879
imp 10880 89
imp 10881 89
all 10882
imp 10883 89
imp 3023 10884
all 10885
imp 10886 89
imp 2121 10887
imp 10888 89
imp 10889 89
imp 251 10890
imp 10891 89
imp 10892 89
all 10893
imp 10894 89
imp 10895 89
all 10896
imp 10897 89
= 3256 668
imp 10899 89
all 10900
imp 10901 89
= 3261 978
imp 10903 89
all 10904
imp 10905 89
= 3266 586
imp 10906 10907
= 3505 291
imp 10909 89
all 10910
imp 10911 89
imp 10912 320
imp 10913 89
imp 10908 10914
imp 10915 89
= 3514 291
imp 10917 89
all 10918
imp 10919 89
imp 10920 331
= 3283 305
imp 3556 3346
imp 10923 89
imp 10924 89
imp 10922 10925
imp 10926 89
imp 10927 89
all 10928
imp 10929 89
imp 10930 89
all 10931
imp 10932 89
imp 10933 89
all 10934
imp 10935 89
imp 10936 89
all 10937
imp 10938 89
imp 10906 10939
imp 10940 89
imp 10921 10941
imp 10942 89
* 1749 333
s 10944
= 7 10945
imp 10946 89
all 10947
imp 10948 89
* 1 10945
+ 10950 5
= 312 10951
imp 10952 89
all 10953
imp 10954 89
imp 10955 89
imp 10949 10956
imp 10957 89
imp 10958 718
imp 10959 89
imp 10960 89
imp 3607 10961
imp 10962 89
imp 10963 89
imp 644 10964
imp 10965 89
imp 10966 89
imp 10943 10967
imp 10968 89
imp 10969 89
imp 10916 10970
imp 10971 89
imp 10972 89
all 10973
imp 10974 89
imp 10975 89
all 10976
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
imp 10902 10987
imp 10902 89
imp 10989 191
imp 10990 89
imp 10988 10991
imp 10992 89
imp 3466 10884
all 10994
imp 10995 89
imp 3462 10996
imp 10997 89
imp 10998 89
imp 251 10999
imp 11000 89
imp 11001 89
all 11002
imp 11003 89
imp 11004 89
all 11005
imp 11006 89
imp 10993 11007
imp 10898 11008
all 11009
all 11010
all 11011
= 3025 333
imp 11013 89
all 11014
imp 11015 89
= 3030 335
imp 11017 89
all 11018
imp 11019 89
= 3035 704
imp 11020 11021
= 3718 586
imp 11023 89
all 11024
imp 11025 89
imp 11026 320
imp 11027 89
imp 11022 11028
imp 11029 89
= 3727 586
imp 11031 89
all 11032
imp 11033 89
imp 11034 331
= 3053 396
imp 3770 3128
imp 11037 89
imp 11038 89
imp 11036 11039
imp 11040 89
imp 11041 89
all 11042
imp 11043 89
imp 11044 89
all 11045
imp 11046 89
imp 11047 89
all 11048
imp 11049 89
imp 11050 89
all 11051
imp 11052 89
imp 11020 11053
imp 11054 89
imp 11035 11055
imp 11056 89
* 587 3062
s 11058
= 7 11059
imp 11060 89
all 11061
imp 11062 89
* 1 11059
+ 11064 5
= 3521 11065
imp 11066 89
all 11067
imp 11068 89
imp 11069 89
imp 11063 11070
imp 11071 89
imp 11072 718
imp 11073 89
imp 11074 89
imp 3179 11075
imp 11076 89
imp 11077 89
imp 644 11078
imp 11079 89
imp 11080 89
imp 11057 11081
imp 11082 89
imp 11083 89
imp 11030 11084
imp 11085 89
imp 11086 89
all 11087
imp 11088 89
imp 11089 89
all 11090
imp 11091 89
imp 11092 89
all 11093
imp 11094 89
imp 11095 89
all 11096
imp 11097 89
imp 11098 89
all 11099
imp 11100 89
imp 11016 11101
imp 11016 89
imp 11103 191
imp 11104 89
imp 11102 11105
imp 11106 89
imp 11107 772
imp 11108 89
imp 11109 89
imp 272 11110
imp 11111 89
imp 11112 89
all 11113
imp 11114 89
imp 11115 89
all 11116
imp 11117 89
imp 3023 11118
all 11119
imp 11120 89
imp 2121 11121
imp 11122 89
imp 11123 89
imp 251 11124
imp 11125 89
imp 11126 89
all 11127
imp 11128 89
imp 11129 89
all 11130
imp 11131 89
= 3256 541
imp 11133 89
all 11134
imp 11135 89
= 3261 333
imp 11137 89
all 11138
imp 11139 89
= 3266 978
imp 11140 11141
= 3038 291
imp 11143 89
all 11144
imp 11145 89
imp 11146 320
imp 11147 89
imp 11142 11148
imp 11149 89
= 3047 291
imp 11151 89
all 11152
imp 11153 89
imp 11154 331
= 3283 434
imp 3090 3346
imp 11157 89
imp 11158 89
imp 11156 11159
imp 11160 89
imp 11161 89
all 11162
imp 11163 89
imp 11164 89
all 11165
imp 11166 89
imp 11167 89
all 11168
imp 11169 89
imp 11170 89
all 11171
imp 11172 89
imp 11140 11173
imp 11174 89
imp 11155 11175
imp 11176 89
* 1749 312
s 11178
= 7 11179
imp 11180 89
all 11181
imp 11182 89
* 1 11179
+ 11184 5
= 305 11185
imp 11186 89
all 11187
imp 11188 89
imp 11189 89
imp 11183 11190
imp 11191 89
imp 11192 718
imp 11193 89
imp 11194 89
imp 3397 11195
imp 11196 89
imp 11197 89
imp 644 11198
imp 11199 89
imp 11200 89
imp 11177 11201
imp 11202 89
imp 11203 89
imp 11150 11204
imp 11205 89
imp 11206 89
all 11207
imp 11208 89
imp 11209 89
all 11210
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
imp 11136 11221
imp 11136 89
imp 11223 191
imp 11224 89
imp 11222 11225
imp 11226 89
imp 3466 11118
all 11228
imp 11229 89
imp 3462 11230
imp 11231 89
imp 11232 89
imp 251 11233
imp 11234 89
imp 11235 89
all 11236
imp 11237 89
imp 11238 89
all 11239
imp 11240 89
imp 11227 11241
imp 11132 11242
all 11243
all 11244
all 11245
all 11246
* 587 3521
s 11248
= 7 11249
imp 11250 89
all 11251
imp 11252 89
* 1 11249
+ 11254 5
= 396 11255
imp 11256 89
all 11257
imp 11258 89
imp 11259 89
imp 11253 11260
imp 11261 89
imp 11262 718
imp 11263 89
imp 11264 89
imp 3179 11265
imp 11266 89
imp 11267 89
imp 644 11268
imp 11269 89
imp 11270 89
imp 3149 11271
imp 11272 89
imp 11273 89
imp 3046 11274
imp 11275 89
imp 11276 89
all 11277
imp 11278 89
imp 11279 89
all 11280
imp 11281 89
imp 11282 89
all 11283
imp 11284 89
imp 11285 89
all 11286
imp 11287 89
imp 11288 89
all 11289
imp 11290 89
imp 3029 11291
imp 11292 3227
imp 11293 89
imp 11294 772
imp 11295 89
imp 11296 89
imp 272 11297
imp 11298 89
imp 11299 89
all 11300
imp 11301 89
imp 11302 89
all 11303
imp 11304 89
imp 3023 11305
all 11306
imp 11307 89
imp 2121 11308
imp 11309 89
imp 11310 89
imp 251 11311
imp 11312 89
imp 11313 89
all 11314
imp 11315 89
imp 11316 89
all 11317
imp 11318 89
* 1749 305
s 11320
= 7 11321
imp 11322 89
all 11323
imp 11324 89
* 1 11321
+ 11326 5
= 434 11327
imp 11328 89
all 11329
imp 11330 89
imp 11331 89
imp 11325 11332
imp 11333 89
imp 11334 718
imp 11335 89
imp 11336 89
imp 3397 11337
imp 11338 89
imp 11339 89
imp 644 11340
imp 11341 89
imp 11342 89
imp 3367 11343
imp 11344 89
imp 11345 89
imp 3276 11346
imp 11347 89
imp 11348 89
all 11349
imp 11350 89
imp 11351 89
all 11352
imp 11353 89
imp 11354 89
all 11355
imp 11356 89
imp 11357 89
all 11358
imp 11359 89
imp 11360 89
all 11361
imp 11362 89
imp 3260 11363
imp 11364 3445
imp 11365 89
imp 3466 11305
all 11367
imp 11368 89
imp 3462 11369
imp 11370 89
imp 11371 89
imp 251 11372
imp 11373 89
imp 11374 89
all 11375
imp 11376 89
imp 11377 89
all 11378
imp 11379 89
imp 11366 11380
imp 11319 11381
all 11382
all 11383
all 11384
all 11385
all 11386
= 4374 3187
imp 11388 89
all 11389
imp 11390 89
imp 11391 89
imp 3185 11392
imp 11393 89
imp 11394 718
imp 11395 89
imp 11396 89
imp 3179 11397
imp 11398 89
imp 11399 89
imp 644 11400
imp 11401 89
imp 11402 89
imp 3149 11403
imp 11404 89
imp 11405 89
imp 3046 11406
imp 11407 89
imp 11408 89
all 11409
imp 11410 89
imp 11411 89
all 11412
imp 11413 89
imp 11414 89
all 11415
imp 11416 89
imp 11417 89
all 11418
imp 11419 89
imp 11420 89
all 11421
imp 11422 89
imp 3029 11423
imp 11424 3227
imp 11425 89
imp 11426 772
imp 11427 89
imp 11428 89
imp 272 11429
imp 11430 89
imp 11431 89
all 11432
imp 11433 89
imp 11434 89
all 11435
imp 11436 89
imp 3023 11437
all 11438
imp 11439 89
imp 2121 11440
imp 11441 89
imp 11442 89
imp 251 11443
imp 11444 89
imp 11445 89
all 11446
imp 11447 89
imp 11448 89
all 11449
imp 11450 89
= 704 3405
imp 11452 89
all 11453
imp 11454 89
imp 11455 89
imp 3403 11456
imp 11457 89
imp 11458 718
imp 11459 89
imp 11460 89
imp 3397 11461
imp 11462 89
imp 11463 89
imp 644 11464
imp 11465 89
imp 11466 89
imp 3367 11467
imp 11468 89
imp 11469 89
imp 3276 11470
imp 11471 89
imp 11472 89
all 11473
imp 11474 89
imp 11475 89
all 11476
imp 11477 89
imp 11478 89
all 11479
imp 11480 89
imp 11481 89
all 11482
imp 11483 89
imp 11484 89
all 11485
imp 11486 89
imp 3260 11487
imp 11488 3445
imp 11489 89
imp 3466 11437
all 11491
imp 11492 89
imp 3462 11493
imp 11494 89
imp 11495 89
imp 251 11496
imp 11497 89
imp 11498 89
all 11499
imp 11500 89
imp 11501 89
all 11502
imp 11503 89
imp 11490 11504
imp 11451 11505
all 11506
all 11507
all 11508
all 11509
all 11510
all 11511
spec 3489 499 4558
spec 11512 470 11513
spec 11387 263 11514
spec 11247 127 11515
spec 11012 112 11516
spec 10778 17 11517
spec 10609 5 11518
spec 10357 1 11519
mp 3254 11520 4558
mp 3447 11521 4558
mp 3480 10233 11522
intro 11523
mp 10232 4558 11524
intro 11525
gen 11526
mp 9607 10109 11527
intro 11528
dne 11529
mp 9605 4558 11530
intro 11531
gen 11532
mp 3684 4558 11533
intro 11534
dne 11535
intro 11536
gen 11537
mp 8980 9591 11538
gen 11539
gen 11540
gen 11541
gen 11542
gen 11543
mp 3691 8961 11544
intro 11545
imp 7188 10218
imp 11547 89
imp 11548 89
imp 251 11549
imp 11550 89
imp 11551 89
all 11552
imp 11553 89
imp 11554 89
all 11555
imp 11556 89
imp 7214 10595
imp 11558 89
imp 11559 89
imp 251 11560
imp 11561 89
imp 11562 89
all 11563
imp 11564 89
imp 11565 89
all 11566
imp 11567 89
imp 7332 10746
all 11569
imp 11570 89
imp 7328 11571
imp 11572 89
imp 11573 89
imp 251 11574
imp 11575 89
imp 11576 89
all 11577
imp 11578 89
imp 11579 89
all 11580
imp 11581 89
= 8616 978
imp 11583 89
all 11584
imp 11585 89
= 315 704
imp 11587 89
all 11588
imp 11589 89
= 8625 434
imp 11590 11591
= 4096 305
imp 11593 89
all 11594
imp 11595 89
imp 11596 320
imp 11597 89
imp 11592 11598
imp 11599 89
= 4105 305
imp 11601 89
all 11602
imp 11603 89
imp 11604 331
= 8641 3521
imp 4147 8669
imp 11607 89
imp 11608 89
imp 11606 11609
imp 11610 89
imp 11611 89
all 11612
imp 11613 89
imp 11614 89
all 11615
imp 11616 89
imp 11617 89
all 11618
imp 11619 89
imp 11620 89
all 11621
imp 11622 89
imp 11590 11623
imp 11624 89
imp 11605 11625
imp 11626 89
* 325 335
s 11628
= 7 11629
imp 11630 89
all 11631
imp 11632 89
* 1 11629
+ 11634 5
= 3062 11635
imp 11636 89
all 11637
imp 11638 89
imp 11639 89
imp 11633 11640
imp 11641 89
imp 11642 718
imp 11643 89
imp 11644 89
imp 4198 11645
imp 11646 89
imp 11647 89
imp 644 11648
imp 11649 89
imp 11650 89
imp 11627 11651
imp 11652 89
imp 11653 89
imp 11600 11654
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
imp 11665 89
all 11666
imp 11667 89
imp 11668 89
all 11669
imp 11670 89
imp 11586 11671
imp 11586 89
imp 11673 191
imp 11674 89
imp 11672 11675
imp 11676 89
imp 11677 772
imp 11678 89
imp 11679 89
imp 272 11680
imp 11681 89
imp 11682 89
all 11683
imp 11684 89
imp 11685 89
all 11686
imp 11687 89
imp 7365 11688
all 11689
imp 11690 89
imp 7361 11691
imp 11692 89
imp 11693 89
imp 251 11694
imp 11695 89
imp 11696 89
all 11697
imp 11698 89
imp 11699 89
all 11700
imp 11701 89
imp 10735 7449
imp 11703 89
imp 11704 89
imp 7441 11705
imp 11706 89
imp 11707 89
all 11708
imp 11709 89
imp 11710 89
all 11711
imp 11712 89
imp 7332 11713
all 11714
imp 11715 89
imp 7434 11716
imp 11717 89
imp 11718 89
imp 7427 11719
imp 11720 89
imp 11721 89
all 11722
imp 11723 89
spec 11700 5 4558
spec 11722 1 4558
imp 10483 7568
imp 11727 89
imp 11728 89
imp 7552 11729
imp 11730 89
imp 11731 89
all 11732
imp 11733 89
imp 11734 89
all 11735
imp 10735 7609
imp 11737 89
imp 11738 89
imp 7593 11739
imp 11740 89
imp 11741 89
all 11742
imp 11743 89
imp 11744 89
all 11745
imp 11746 89
imp 295 11747
spec 11748 1 4558
mp 5586 11749 4558
s 311
+ 11751 1
= 11752 586
imp 11753 89
all 11754
imp 11755 89
imp 547 4439
all 11757
all 11758
imp 11759 10301
imp 11760 89
imp 11761 89
imp 350 11762
imp 11763 89
imp 11764 89
all 11765
imp 11766 89
imp 11767 89
all 11768
imp 11769 89
imp 11770 10703
imp 11771 89
imp 11772 89
imp 10285 11773
imp 11774 89
imp 11775 89
imp 10685 11776
imp 11777 89
imp 11778 89
imp 10630 11779
imp 11780 89
imp 11781 89
all 11782
imp 11783 89
imp 11784 89
all 11785
imp 11786 89
imp 11787 89
all 11788
imp 11789 89
imp 11790 89
all 11791
imp 11792 89
imp 11793 89
all 11794
imp 11795 89
imp 11756 11796
imp 11756 89
imp 11798 191
imp 11799 89
imp 11797 11800
imp 11801 89
imp 11802 7774
imp 11803 89
imp 11804 89
imp 7638 11805
imp 11806 89
imp 11807 89
all 11808
imp 11809 89
imp 11810 89
all 11811
imp 11812 89
+ 299 263
s 11814
+ 11815 1
= 11816 978
imp 11817 89
all 11818
imp 11819 89
imp 1853 4184
all 11821
all 11822
imp 11823 1873
imp 11824 89
imp 11825 89
imp 350 11826
imp 11827 89
imp 11828 89
all 11829
imp 11830 89
imp 11831 89
all 11832
imp 11833 89
imp 11834 11645
imp 11835 89
imp 11836 89
imp 10546 11837
imp 11838 89
imp 11839 89
imp 11627 11840
imp 11841 89
imp 11842 89
imp 11600 11843
imp 11844 89
imp 11845 89
all 11846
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
imp 11820 11860
imp 11820 89
imp 11862 191
imp 11863 89
imp 11861 11864
imp 11865 89
imp 11866 7936
imp 11867 89
imp 11868 89
imp 7800 11869
imp 11870 89
imp 11871 89
all 11872
imp 11873 89
imp 11874 89
all 11875
imp 11876 89
imp 11802 7974
imp 11878 89
imp 11879 89
imp 7959 11880
imp 11881 89
imp 11882 89
all 11883
imp 11884 89
spec 11875 5 4558
spec 11883 1 4558
mp 10483 4558 4558
mp 771 11888 8087
intro 11889
mp 10485 8028 11890
intro 11891
mp 10488 11887 11892
intro 11893
mp 11885 11886 11894
intro 11895
intro 11896
mp 11727 4558 8099
intro 11898
dne 11899
mp 7567 11897 11900
intro 11901
intro 11888
intro 11903
mp 11727 4558 11904
intro 11905
dne 11906
mp 10483 11902 11907
intro 11908
mp 11728 4558 4558
intro 11910
intro 11911
mp 11730 4558 11912
intro 11913
dne 11914
mp 11728 11909 11915
intro 11916
mp 11730 4558 8122
intro 11918
dne 11919
mp 7552 11917 11920
intro 11921
mp 11731 11922 4558
mp 11877 4558 11923
intro 11924
gen 11925
mp 11733 4558 11926
intro 11927
dne 11928
mp 11813 4558 11929
intro 11930
gen 11931
mp 11736 11750 11932
intro 11933
dne 11934
intro 11935
mp 5586 11936 8152
mp 10494 4558 11937
intro 11938
imp 10735 8184
imp 11940 89
imp 11941 89
imp 8168 11942
imp 11943 89
imp 11944 89
all 11945
imp 11946 89
imp 11947 89
all 11948
imp 11949 89
+ 668 291
s 11951
+ 11952 1
= 11953 310
imp 11954 89
all 11955
imp 11956 89
= 395 586
imp 11958 89
all 11959
imp 11960 89
imp 11961 534
= 3030 263
imp 11963 89
all 11964
imp 11965 89
= 3053 274
imp 3125 620
imp 11968 89
imp 11969 89
imp 578 11970
imp 11971 89
imp 11972 89
imp 11967 11973
imp 11974 89
imp 11975 89
all 11976
imp 11977 89
imp 11978 89
all 11979
imp 11980 89
imp 11981 89
all 11982
imp 11983 89
imp 11984 89
all 11985
imp 11986 89
imp 11966 11987
imp 11988 89
imp 11962 11989
imp 11990 89
imp 2815 4985
all 11992
all 11993
imp 11994 9673
imp 11995 89
imp 11996 89
imp 350 11997
imp 11998 89
imp 11999 89
all 12000
imp 12001 89
imp 12002 89
all 12003
imp 12004 89
imp 12005 10172
imp 12006 89
imp 12007 89
imp 11991 12008
imp 12009 89
imp 12010 89
imp 10154 12011
imp 12012 89
imp 12013 89
imp 10127 12014
imp 12015 89
imp 12016 89
all 12017
imp 12018 89
imp 12019 89
all 12020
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
imp 11957 12031
imp 11957 89
imp 12033 191
imp 12034 89
imp 12032 12035
imp 12036 89
imp 12037 8385
imp 12038 89
imp 12039 89
imp 8215 12040
imp 12041 89
imp 12042 89
all 12043
imp 12044 89
+ 541 668
s 12046
+ 12047 1
= 12048 299
imp 12049 89
all 12050
imp 12051 89
= 395 978
imp 12053 89
all 12054
imp 12055 89
imp 12056 534
= 3505 263
imp 12058 89
all 12059
imp 12060 89
= 5883 274
imp 5908 620
imp 12063 89
imp 12064 89
imp 578 12065
imp 12066 89
imp 12067 89
imp 12062 12068
imp 12069 89
imp 12070 89
all 12071
imp 12072 89
imp 12073 89
all 12074
imp 12075 89
imp 12076 89
all 12077
imp 12078 89
imp 12079 89
all 12080
imp 12081 89
imp 12061 12082
imp 12083 89
imp 12057 12084
imp 12085 89
imp 886 664
all 12087
all 12088
imp 12089 906
imp 12090 89
imp 12091 89
imp 350 12092
imp 12093 89
imp 12094 89
all 12095
imp 12096 89
imp 12097 89
all 12098
imp 12099 89
imp 12100 10451
imp 12101 89
imp 12102 89
imp 12086 12103
imp 12104 89
imp 12105 89
imp 10433 12106
imp 12107 89
imp 12108 89
imp 10378 12109
imp 12110 89
imp 12111 89
all 12112
imp 12113 89
imp 12114 89
all 12115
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
imp 12052 12126
imp 12052 89
imp 12128 191
imp 12129 89
imp 12127 12130
imp 12131 89
imp 12132 8576
imp 12133 89
imp 12134 89
imp 8408 12135
imp 12136 89
imp 12137 89
all 12138
imp 12139 89
imp 12140 89
spec 12141 470 4558
+ 291 274
s 12143
+ 12144 1
= 12145 541
imp 12146 89
all 12147
imp 12148 89
= 395 299
imp 12150 89
all 12151
imp 12152 89
imp 12153 534
= 304 263
imp 12155 89
all 12156
imp 12157 89
= 334 274
imp 462 620
imp 12160 89
imp 12161 89
imp 578 12162
imp 12163 89
imp 12164 89
imp 12159 12165
imp 12166 89
imp 12167 89
all 12168
imp 12169 89
imp 12170 89
all 12171
imp 12172 89
imp 12173 89
all 12174
imp 12175 89
imp 12176 89
all 12177
imp 12178 89
imp 12158 12179
imp 12180 89
imp 12154 12181
imp 12182 89
imp 3312 3165
all 12184
all 12185
imp 12186 3332
imp 12187 89
imp 12188 89
imp 350 12189
imp 12190 89
imp 12191 89
all 12192
imp 12193 89
imp 12194 89
all 12195
imp 12196 89
= 668 716
imp 12198 89
imp 3194 12199
imp 12200 89
imp 12201 89
imp 12197 12202
imp 12203 89
imp 12204 89
imp 12183 12205
imp 12206 89
imp 12207 89
imp 3149 12208
imp 12209 89
imp 12210 89
imp 3046 12211
imp 12212 89
imp 12213 89
all 12214
imp 12215 89
imp 12216 89
all 12217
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
imp 12149 12228
imp 12149 89
= 263 0
imp 12230 12231
imp 12232 89
imp 12229 12233
imp 12234 89
imp 12235 8781
imp 12236 89
imp 12237 89
imp 8601 12238
imp 12239 89
spec 12043 263 4558
mp 12235 4558 4558
mp 8780 12242 4558
intro 12243
mp 12237 8849 12244
intro 12245
mp 12240 12241 12246
intro 12247
mp 12045 12142 12248
intro 12249
subst 11950 499 1 8199 12250
mp 10494 4558 12251
intro 12252
mp 7537 11939 12253
intro 12254
dne 12255
intro 12256
gen 12257
mp 10594 7535 12258
intro 12259
mp 11559 7534 12260
intro 12261
mp 11562 11726 12262
intro 12263
mp 11724 11725 12264
intro 12265
intro 12266
mp 7246 12267 8881
intro 12268
mp 7214 12269 8888
intro 12270
mp 7249 12271 4558
mp 11702 4558 12272
intro 12273
gen 12274
mp 7251 4558 12275
intro 12276
dne 12277
mp 11582 4558 12278
intro 12279
gen 12280
mp 7254 7313 12281
intro 12282
dne 12283
intro 12284
mp 3242 4558 4558
intro 12286
intro 12287
mp 3244 4558 12288
intro 12289
dne 12290
mp 3242 12285 12291
intro 12292
mp 3244 4558 8915
intro 12294
dne 12295
mp 2121 12293 12296
intro 12297
mp 3245 4558 4558
intro 12299
intro 12300
mp 3247 4558 12301
intro 12302
dne 12303
mp 3245 12298 12304
intro 12305
mp 3247 4558 8931
intro 12307
dne 12308
mp 251 12306 12309
intro 12310
mp 3248 12311 4558
mp 11568 4558 12312
intro 12313
gen 12314
mp 3250 4558 12315
intro 12316
dne 12317
mp 11557 4558 12318
intro 12319
gen 12320
mp 3253 4558 12321
intro 12322
dne 12323
intro 12324
intro 12325
gen 12326
gen 12327
gen 12328
gen 12329
gen 12330
gen 12331
gen 12332
gen 12333
mp 3490 11546 12334
intro 12335
= 755 127
imp 12337 89
all 12338
imp 12339 89
imp 12340 89
= 2876 291
imp 12342 89
all 12343
imp 12344 89
+ 470 127
= 12346 274
imp 12345 12347
= 3261 499
imp 12349 89
all 12350
imp 12351 89
imp 12352 320
imp 12353 89
imp 12348 12354
imp 12355 89
= 8807 499
imp 12357 89
all 12358
imp 12359 89
imp 12360 331
= 2881 310
= 395 3318
imp 12363 89
all 12364
imp 12365 89
+ 3323 263
= 17 12367
imp 12368 89
all 12369
imp 12370 89
imp 12371 89
imp 12366 12372
imp 12373 89
imp 12374 89
imp 3315 12375
imp 12376 89
imp 12377 89
imp 350 12378
imp 12379 89
imp 12380 89
all 12381
imp 12382 89
imp 12383 89
all 12384
imp 12385 89
imp 2906 505
imp 12387 89
imp 12388 89
imp 12386 12389
imp 12390 89
imp 12391 89
imp 12362 12392
imp 12393 89
imp 12394 89
all 12395
imp 12396 89
imp 12397 89
all 12398
imp 12399 89
imp 12400 89
all 12401
imp 12402 89
imp 12403 89
all 12404
imp 12405 89
imp 12345 12406
imp 12407 89
imp 12361 12408
imp 12409 89
= 395 470
imp 12411 89
all 12412
imp 12413 89
imp 12414 534
= 1809 263
imp 12416 89
all 12417
imp 12418 89
= 1814 274
imp 1884 620
imp 12421 89
imp 12422 89
imp 578 12423
imp 12424 89
imp 12425 89
imp 12420 12426
imp 12427 89
imp 12428 89
all 12429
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
imp 12419 12440
imp 12441 89
imp 12415 12442
imp 12443 89
* 5 310
s 12445
+ 12446 1
= 12447 376
imp 12448 89
all 12449
imp 12450 89
+ 381 12445
= 127 12452
imp 12453 89
all 12454
imp 12455 89
imp 12456 89
imp 12451 12457
imp 12458 89
imp 370 12459
imp 1074 12460
all 12461
all 12462
imp 12463 1789
imp 12464 89
imp 12465 89
imp 350 12466
imp 12467 89
imp 12468 89
all 12469
imp 12470 89
imp 12471 89
all 12472
imp 12473 89
* 1109 668
s 12475
= 7 12476
imp 12477 89
all 12478
imp 12479 89
* 1 12476
+ 12481 5
= 541 12482
imp 12483 89
all 12484
imp 12485 89
imp 12486 89
imp 12480 12487
imp 12488 89
= 0 716
imp 12490 89
imp 12489 12491
imp 12492 89
imp 12493 89
imp 12474 12494
imp 12495 89
imp 12496 89
imp 12444 12497
imp 12498 89
imp 12499 89
imp 12410 12500
imp 12501 89
imp 12502 89
imp 12356 12503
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
imp 12517 89
all 12518
imp 12519 89
imp 12340 12520
imp 12341 1067
imp 12522 89
imp 12521 12523
imp 12524 89
spec 3011 0 4558
mp 12340 4558 4558
intro 12527
dne 12528
intro 12529
mp 12521 4558 12530
refl 0
law 12532
intro 12533
mp 12522 12531 12534
intro 12535
mp 12525 12526 12536
intro 12537
mp 3013 4558 12538
intro 12539
= 113 263
imp 12541 89
all 12542
imp 12543 89
= 25 127
imp 12544 12545
+ 263 1
= 12547 112
imp 12548 89
all 12549
imp 12550 89
imp 12551 191
imp 12552 89
imp 12546 12553
imp 12554 89
imp 12555 89
all 12556
= 25 470
imp 12558 89
all 12559
imp 12560 89
= 8 263
imp 12561 12562
= 1809 17
imp 12564 89
all 12565
imp 12566 89
imp 12567 191
imp 12568 89
imp 12563 12569
imp 12570 89
imp 12571 89
all 12572
imp 12573 89
spec 1065 112 4558
spec 12574 5 12575
imp 9607 89
+ 471 1
= 12578 127
imp 12579 89
all 12580
imp 12581 89
imp 12582 191
= 128 470
imp 12584 89
all 12585
imp 12586 89
= 2163 291
= 395 1859
imp 12589 89
all 12590
imp 12591 89
+ 1864 263
= 17 12593
imp 12594 89
all 12595
imp 12596 89
imp 12597 89
imp 12592 12598
imp 12599 89
imp 12600 89
imp 1856 12601
imp 12602 89
imp 12603 89
imp 350 12604
imp 12605 89
imp 12606 89
all 12607
imp 12608 89
imp 12609 89
all 12610
imp 12611 89
imp 2178 2258
imp 12613 89
imp 12614 89
imp 12612 12615
imp 12616 89
imp 12617 89
imp 12588 12618
imp 12619 89
imp 12620 89
all 12621
imp 12622 89
imp 12623 89
all 12624
imp 12625 89
imp 12626 89
all 12627
imp 12628 89
imp 12629 89
all 12630
imp 12631 89
imp 12587 12632
imp 12633 89
imp 12583 12634
imp 12635 89
imp 12636 89
all 12637
= 1803 17
imp 12639 89
all 12640
imp 12641 89
imp 12642 191
= 25 499
imp 12644 89
all 12645
imp 12646 89
= 1740 668
imp 1849 2375
imp 12649 89
imp 12650 89
imp 12648 12651
imp 12652 89
imp 12653 89
all 12654
imp 12655 89
imp 12656 89
all 12657
imp 12658 89
imp 12659 89
all 12660
imp 12661 89
imp 12662 89
all 12663
imp 12664 89
imp 12647 12665
imp 12666 89
imp 12643 12667
imp 12668 89
imp 12669 89
all 12670
imp 12671 89
spec 2680 127 4558
spec 12672 17 12673
imp 10344 89
all 12675
imp 12676 89
imp 2550 191
= 2163 470
imp 1776 12615
imp 12680 89
imp 12681 89
imp 12679 12682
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
imp 12693 89
all 12694
imp 12695 89
imp 132 12696
imp 12697 89
imp 12678 12698
imp 12699 89
imp 12700 89
all 12701
= 433 17
imp 12703 89
all 12704
imp 12705 89
imp 12706 191
imp 12545 89
all 12708
imp 12709 89
= 1740 499
imp 2435 2375
imp 12712 89
imp 12713 89
imp 12711 12714
imp 12715 89
imp 12716 89
all 12717
imp 12718 89
imp 12719 89
all 12720
imp 12721 89
imp 12722 89
all 12723
imp 12724 89
imp 12725 89
all 12726
imp 12727 89
imp 12710 12728
imp 12729 89
imp 12707 12730
imp 12731 89
imp 12732 89
all 12733
imp 12734 89
spec 2680 5 4558
spec 12735 17 12736
imp 10592 89
all 12738
imp 12739 89
* 5 541
s 12741
+ 12742 1
= 12743 376
imp 12744 89
all 12745
imp 12746 89
+ 381 12741
= 127 12748
imp 12749 89
all 12750
imp 12751 89
imp 12752 89
imp 12747 12753
imp 12754 89
imp 370 12755
imp 1105 12756
all 12757
all 12758
imp 5582 89
imp 12759 12760
imp 12761 89
imp 12762 89
imp 350 12763
imp 12764 89
imp 12765 89
all 12766
imp 12767 89
imp 12768 89
all 12769
imp 12770 89
imp 12771 89
all 12772
imp 1607 12460
all 12774
all 12775
imp 12776 1683
imp 12777 89
imp 12778 89
imp 350 12779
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
spec 2780 263 4558
spec 12790 112 12791
= 7316 291
imp 12793 89
all 12794
imp 12795 89
= 395 541
imp 12797 89
all 12798
imp 12799 89
imp 12800 534
= 835 263
imp 12802 89
all 12803
imp 12804 89
= 857 274
imp 917 620
imp 12807 89
imp 12808 89
imp 578 12809
imp 12810 89
imp 12811 89
imp 12806 12812
imp 12813 89
imp 12814 89
all 12815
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
imp 12805 12826
imp 12827 89
imp 12801 12828
imp 12829 89
imp 1819 9107
all 12831
all 12832
imp 12833 2895
imp 12834 89
imp 12835 89
imp 350 12836
imp 12837 89
imp 12838 89
all 12839
imp 12840 89
imp 12841 89
all 12842
imp 12843 89
imp 12844 9139
imp 12845 89
imp 12846 89
imp 12830 12847
imp 12848 89
imp 12849 89
imp 9091 12850
imp 12851 89
imp 12852 89
imp 9002 12853
imp 12854 89
imp 12855 89
all 12856
imp 12857 89
imp 12858 89
all 12859
imp 12860 89
imp 12861 89
all 12862
imp 12863 89
imp 12864 89
all 12865
imp 12866 89
imp 12867 89
all 12868
imp 12869 89
imp 12796 12870
imp 12796 89
imp 12872 191
imp 12873 89
imp 12871 12874
imp 12875 89
imp 12876 89
all 12877
imp 12878 89
imp 12489 89
all 12880
* 168 541
s 12882
= 7 12883
imp 12884 89
all 12885
imp 12886 89
* 1 12883
+ 12888 5
= 310 12889
imp 12890 89
all 12891
imp 12892 89
imp 12893 89
imp 12887 12894
imp 12895 89
imp 12896 89
all 12897
imp 12898 89
= 299 363
imp 12900 89
all 12901
imp 12902 89
imp 12903 89
imp 361 12904
imp 12905 89
imp 12906 89
all 12907
imp 12908 89
all 12909
spec 1286 291 4558
spec 12910 274 12911
spec 12899 263 12912
= 7349 668
imp 12914 89
all 12915
imp 12916 89
= 395 310
imp 12918 89
all 12919
imp 12920 89
imp 12921 534
= 8987 263
imp 12923 89
all 12924
imp 12925 89
= 8409 274
imp 9067 620
imp 12928 89
imp 12929 89
imp 578 12930
imp 12931 89
imp 12932 89
imp 12927 12933
imp 12934 89
imp 12935 89
all 12936
imp 12937 89
imp 12938 89
all 12939
imp 12940 89
imp 12941 89
all 12942
imp 12943 89
imp 12944 89
all 12945
imp 12946 89
imp 12926 12947
imp 12948 89
imp 12922 12949
imp 12950 89
imp 582 3593
all 12952
all 12953
imp 12954 603
imp 12955 89
imp 12956 89
imp 350 12957
imp 12958 89
imp 12959 89
all 12960
imp 12961 89
imp 12962 89
all 12963
imp 12964 89
imp 12965 3625
imp 12966 89
imp 12967 89
imp 12951 12968
imp 12969 89
imp 12970 89
imp 3577 12971
imp 12972 89
imp 12973 89
imp 3513 12974
imp 12975 89
imp 12976 89
all 12977
imp 12978 89
imp 12979 89
all 12980
imp 12981 89
imp 12982 89
all 12983
imp 12984 89
imp 12985 89
all 12986
imp 12987 89
imp 12988 89
all 12989
imp 12990 89
imp 12917 12991
imp 12917 89
imp 12993 191
imp 12994 89
imp 12992 12995
imp 12996 89
imp 12997 89
all 12998
imp 12999 89
* 274 499
* 13001 470
* 13002 263
= 13003 716
imp 13004 89
imp 9136 13005
imp 13006 89
imp 13007 89
imp 12844 13008
imp 13009 89
imp 13010 89
imp 12830 13011
imp 13012 89
imp 13013 89
imp 9091 13014
imp 13015 89
imp 13016 89
imp 9002 13017
imp 13018 89
imp 13019 89
all 13020
imp 13021 89
imp 13022 89
all 13023
imp 13024 89
imp 13025 89
all 13026
imp 13027 89
imp 13028 89
all 13029
imp 13030 89
imp 13031 89
all 13032
imp 13033 89
imp 12796 13034
= 716 0
imp 12872 13036
imp 13037 89
imp 13035 13038
imp 13039 89
spec 12998 716 4558
+ 668 274
= 13042 310
imp 839 13043
= 274 0
imp 846 13045
imp 13046 89
imp 13044 13047
imp 13048 89
= 8807 668
imp 13050 89
all 13051
imp 13052 89
imp 13053 534
= 2796 291
imp 13055 89
all 13056
imp 13057 89
= 8614 310
imp 12386 10525
imp 13060 89
imp 13061 89
imp 13059 13062
imp 13063 89
imp 13064 89
all 13065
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
imp 13058 13076
imp 13077 89
imp 13054 13078
imp 13079 89
* 499 470
* 13081 263
* 13082 127
= 13083 716
imp 13084 89
imp 987 13085
imp 13086 89
imp 13087 89
imp 10560 13088
imp 13089 89
imp 13090 89
imp 13080 13091
imp 13092 89
imp 13093 89
imp 941 13094
imp 13095 89
imp 13096 89
imp 13049 13097
imp 13098 89
imp 13099 89
all 13100
imp 13101 89
imp 13102 89
all 13103
imp 13104 89
imp 13105 89
all 13106
imp 13107 89
imp 13108 89
all 13109
imp 13110 89
spec 13032 127 4558
+ 291 499
= 13113 541
imp 9618 13114
= 499 0
imp 9625 13116
imp 13117 89
imp 13115 13118
imp 13119 89
= 470 0
imp 9634 13121
* 59 668
= 13123 17
imp 13124 89
imp 498 13125
imp 13126 89
imp 13127 89
imp 9684 13128
imp 13129 89
imp 13130 89
imp 9660 13131
imp 13132 89
imp 13133 89
imp 9636 13134
imp 13135 89
imp 13136 89
all 13137
imp 13138 89
imp 13139 89
all 13140
imp 13141 89
imp 13142 89
all 13143
imp 13144 89
imp 13145 89
all 13146
imp 13147 89
imp 9618 13148
imp 13149 89
imp 13122 13150
imp 13151 89
= 8200 291
imp 13153 89
all 13154
imp 13155 89
imp 13156 534
= 3261 274
imp 13158 89
all 13159
imp 13160 89
= 3283 541
= 395 589
imp 13163 89
all 13164
imp 13165 89
+ 594 263
= 17 13167
imp 13168 89
all 13169
imp 13170 89
imp 13171 89
imp 13166 13172
imp 13173 89
imp 13174 89
imp 585 13175
imp 13176 89
imp 13177 89
imp 350 13178
imp 13179 89
imp 13180 89
all 13181
imp 13182 89
imp 13183 89
all 13184
imp 13185 89
imp 13186 10264
imp 13187 89
imp 13188 89
imp 13162 13189
imp 13190 89
imp 13191 89
all 13192
imp 13193 89
imp 13194 89
all 13195
imp 13196 89
imp 13197 89
all 13198
imp 13199 89
imp 13200 89
all 13201
imp 13202 89
imp 13161 13203
imp 13204 89
imp 13157 13205
imp 13206 89
* 470 263
* 13208 127
* 13209 112
* 470 17
* 13211 5
* 13212 1
= 13210 13213
imp 13214 89
imp 9753 13215
imp 13216 89
imp 13217 89
imp 10312 13218
imp 13219 89
imp 13220 89
imp 13207 13221
imp 13222 89
imp 13223 89
imp 13152 13224
imp 13225 89
imp 13226 89
imp 13120 13227
imp 13228 89
imp 13229 89
all 13230
imp 13231 89
imp 13232 89
all 13233
imp 13234 89
imp 13235 89
all 13236
imp 13237 89
spec 13109 112 4558
+ 274 470
= 13240 668
imp 3265 13241
imp 3272 13121
imp 13243 89
imp 13242 13244
imp 13245 89
imp 3281 12231
* 59 291
= 13248 17
imp 13249 89
imp 498 13250
imp 13251 89
imp 13252 89
imp 3343 13253
imp 13254 89
imp 13255 89
imp 3308 13256
imp 13257 89
imp 13258 89
imp 3284 13259
imp 13260 89
imp 13261 89
all 13262
imp 13263 89
imp 13264 89
all 13265
imp 13266 89
imp 13267 89
all 13268
imp 13269 89
imp 13270 89
all 13271
imp 13272 89
imp 3265 13273
imp 13274 89
imp 13247 13275
imp 13276 89
= 1803 274
imp 13278 89
all 13279
imp 13280 89
imp 13281 320
= 536 499
imp 13283 89
all 13284
imp 13285 89
= 542 668
imp 614 1890
imp 13288 89
imp 13289 89
imp 1849 13290
imp 13291 89
imp 13292 89
imp 13287 13293
imp 13294 89
imp 13295 89
all 13296
imp 13297 89
imp 13298 89
all 13299
imp 13300 89
imp 13301 89
all 13302
imp 13303 89
imp 13304 89
all 13305
imp 13306 89
imp 13286 13307
imp 13308 89
imp 13282 13309
imp 13310 89
* 263 127
* 13312 112
* 13313 17
* 13312 5
* 13315 1
= 13314 13316
imp 13317 89
imp 3412 13318
imp 13319 89
imp 13320 89
imp 3397 13321
imp 13322 89
imp 13323 89
imp 13311 13324
imp 13325 89
imp 13326 89
imp 13277 13327
imp 13328 89
imp 13329 89
imp 13246 13330
imp 13331 89
imp 13332 89
all 13333
imp 13334 89
imp 13335 89
all 13336
imp 13337 89
spec 13236 17 4558
+ 499 263
= 13340 291
imp 2792 13341
imp 2800 12231
imp 13343 89
imp 13342 13344
imp 13345 89
imp 2809 320
imp 2846 13290
imp 13348 89
imp 13349 89
imp 2811 13350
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
imp 2792 13364
imp 13365 89
imp 13347 13366
imp 13367 89
= 12578 499
imp 13369 89
all 13370
imp 13371 89
imp 13372 331
= 2876 470
imp 13374 89
all 13375
imp 13376 89
= 2881 291
imp 12612 12389
imp 13379 89
imp 13380 89
imp 13378 13381
imp 13382 89
imp 13383 89
all 13384
imp 13385 89
imp 13386 89
all 13387
imp 13388 89
imp 13389 89
all 13390
imp 13391 89
imp 13392 89
all 13393
imp 13394 89
imp 13377 13395
imp 13396 89
imp 13373 13397
imp 13398 89
imp 2949 1765
imp 13400 89
imp 13401 89
imp 350 13402
imp 13403 89
imp 13404 89
all 13405
imp 13406 89
imp 13407 89
all 13408
imp 13409 89
* 127 112
* 13411 17
* 13412 5
* 13412 1
= 13413 13414
imp 13415 89
imp 2975 13416
imp 13417 89
imp 13418 89
imp 13410 13419
imp 13420 89
imp 13421 89
imp 13399 13422
imp 13423 89
imp 13424 89
imp 13368 13425
imp 13426 89
imp 13427 89
imp 13346 13428
imp 13429 89
imp 13430 89
all 13431
imp 13432 89
spec 13336 5 4558
= 716 716
imp 13435 89
imp 12489 13436
imp 13437 89
imp 13438 89
imp 12474 13439
imp 13440 89
imp 13441 89
imp 12444 13442
imp 13443 89
imp 13444 89
imp 12410 13445
imp 13446 89
imp 13447 89
imp 12356 13448
imp 13449 89
spec 13431 1 4558
mp 12356 4558 4558
mp 12410 4558 4558
mp 12444 4558 4558
mp 12474 4558 4558
mp 12489 4558 4558
refl 716
law 13457
mp 13435 13456 13458
intro 13459
mp 13438 13455 13460
intro 13461
mp 13441 13454 13462
intro 13463
mp 13444 13453 13464
intro 13465
mp 13447 13452 13466
intro 13467
mp 13450 13451 13468
intro 13469
mp 13433 13434 13470
intro 13471
mp 13338 13339 13472
intro 13473
mp 13238 13239 13474
intro 13475
mp 13111 13112 13476
intro 13477
intro 13478
mp 13035 4558 13479
mp 12796 4558 4558
intro 13481
dne 13482
intro 13483
mp 13037 13480 13484
intro 13485
mp 13040 13041 13486
intro 13487
mp 13000 4558 13488
intro 13489
gen 13490
mp 12881 12913 13491
intro 13492
dne 13493
mp 12879 4558 13494
intro 13495
gen 13496
mp 12773 12792 13497
intro 13498
dne 13499
mp 12740 4558 13500
intro 13501
gen 13502
mp 12702 12737 13503
intro 13504
dne 13505
mp 12677 4558 13506
intro 13507
gen 13508
mp 12638 12674 13509
intro 13510
dne 13511
mp 12577 4558 13512
intro 13513
gen 13514
mp 12557 12576 13515
intro 13516
dne 13517
mp 3013 4558 13518
intro 13519
mp 12341 12540 13520
intro 13521
dne 13522
gen 13523
gen 13524
gen 13525
gen 13526
gen 13527
gen 13528
mp 3019 12336 13529
intro 13530
imp 2745 2053
imp 13532 89
imp 13533 89
imp 350 13534
imp 13535 89
imp 13536 89
all 13537
imp 13538 89
imp 13539 89
all 13540
imp 13541 89
imp 13542 89
all 13543
imp 13544 89
imp 2779 13545
all 13546
* 5 470
s 13548
+ 13549 1
= 13550 376
imp 13551 89
all 13552
imp 13553 89
+ 381 13548
= 127 13555
imp 13556 89
all 13557
imp 13558 89
imp 13559 89
imp 13554 13560
imp 13561 89
imp 370 13562
imp 1173 13563
all 13564
all 13565
imp 13566 2026
imp 13567 89
imp 13568 89
imp 350 13569
imp 13570 89
imp 13571 89
all 13572
imp 13573 89
imp 13574 89
all 13575
imp 13576 89
imp 13577 89
all 13578
imp 13579 89
ind 2779
spec 13578 51 4558
spec 2711 1 4558
mp 2711 13582 13583
intro 13584
mp 13580 13581 13585
= 169 1109
imp 13587 89
all 13588
imp 13589 89
* 5 274
s 13591
+ 13592 1
= 13593 376
imp 13594 89
all 13595
imp 13596 89
+ 381 13591
= 127 13598
imp 13599 89
all 13600
imp 13601 89
imp 13602 89
imp 13597 13603
imp 13604 89
imp 370 13605
imp 13590 13606
all 13607
all 13608
imp 4871 89
imp 13609 13610
imp 13611 89
imp 13612 89
imp 350 13613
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
* 1 17
spec 13622 13625 4558
imp 2068 13606
all 13627
all 13628
imp 13629 2087
imp 13630 89
imp 13631 89
imp 350 13632
imp 13633 89
imp 13634 89
all 13635
imp 13636 89
imp 13637 89
all 13638
imp 13639 89
* 112 470
s 13641
+ 13642 1
= 13643 3449
imp 13644 89
all 13645
imp 13646 89
+ 3454 13641
= 17 13648
imp 13649 89
all 13650
imp 13651 89
imp 13652 89
imp 13647 13653
imp 13654 89
imp 13655 89
imp 13609 13656
imp 13657 89
imp 13658 89
imp 350 13659
imp 13660 89
imp 13661 89
all 13662
imp 13663 89
imp 13664 89
all 13665
imp 13666 89
imp 13640 13667
* 5 291
s 13669
+ 13670 1
= 13671 376
imp 13672 89
all 13673
imp 13674 89
+ 381 13669
= 127 13676
imp 13677 89
all 13678
imp 13679 89
imp 13680 89
imp 13675 13681
imp 13682 89
imp 370 13683
imp 1607 13684
all 13685
all 13686
imp 13687 1683
imp 13688 89
imp 13689 89
imp 350 13690
imp 13691 89
imp 13692 89
all 13693
imp 13694 89
imp 13695 89
all 13696
imp 13697 89
imp 1698 13684
all 13699
all 13700
* 112 499
s 13702
+ 13703 1
= 13704 1707
imp 13705 89
all 13706
imp 13707 89
+ 1712 13702
= 17 13709
imp 13710 89
all 13711
imp 13712 89
imp 13713 89
imp 13708 13714
imp 13715 89
imp 13716 89
imp 13701 13717
imp 13718 89
imp 13719 89
imp 350 13720
imp 13721 89
imp 13722 89
all 13723
imp 13724 89
imp 13725 89
all 13726
imp 13727 89
imp 13698 13728
all 13729
spec 2775 17 4558
spec 13730 5 13731
spec 13668 1 13732
mp 2742 13733 4558
mp 2772 13626 13734
intro 13735
mp 13624 4558 13736
intro 13737
gen 13738
mp 2778 4558 13739
intro 13740
dne 13741
intro 13742
gen 13743
mp 13547 13586 13744
gen 13745
mp 2781 13531 13746
intro 13747
* 127 470
s 13749
+ 13750 1
= 13751 3449
imp 13752 89
all 13753
imp 13754 89
+ 3454 13749
= 17 13756
imp 13757 89
all 13758
imp 13759 89
imp 13760 89
imp 13755 13761
imp 13762 89
imp 13763 89
imp 13609 13764
imp 13765 89
imp 13766 89
imp 350 13767
imp 13768 89
imp 13769 89
all 13770
imp 13771 89
imp 13772 89
all 13773
imp 13774 89
= 169 275
imp 13776 89
all 13777
imp 13778 89
imp 13779 13684
all 13780
all 13781
* 263 499
s 13783
+ 13784 1
= 13785 5294
imp 13786 89
all 13787
imp 13788 89
+ 5299 13783
= 17 13790
imp 13791 89
all 13792
imp 13793 89
imp 13794 89
imp 13789 13795
imp 13796 89
imp 13797 89
imp 13782 13798
imp 13799 89
imp 13800 89
imp 350 13801
imp 13802 89
imp 13803 89
all 13804
imp 13805 89
imp 13806 89
all 13807
imp 13808 89
imp 13779 7243
all 13810
all 13811
imp 13812 89
imp 13797 13813
imp 13814 89
imp 13815 89
all 13816
imp 13817 89
imp 13818 89
all 13819
= 273 6010
imp 13821 89
all 13822
imp 13823 89
+ 6015 112
= 17 13825
imp 13826 89
all 13827
imp 13828 89
imp 13829 89
imp 13824 13830
imp 13831 89
imp 7229 7275
all 13833
all 13834
imp 13835 89
imp 13832 13836
imp 13837 89
imp 13838 89
all 13839
imp 13840 89
imp 13841 89
all 13842
imp 13843 89
* 17 127
spec 1636 256 7311
spec 13844 13845 13846
* 5 668
s 13848
+ 13849 1
= 13850 376
imp 13851 89
all 13852
imp 13853 89
+ 381 13848
= 127 13855
imp 13856 89
all 13857
imp 13858 89
imp 13859 89
imp 13854 13860
imp 13861 89
imp 370 13862
imp 7229 13863
all 13864
all 13865
* 470 274
s 13867
+ 13868 1
= 13869 6010
imp 13870 89
all 13871
imp 13872 89
+ 6015 13867
= 17 13874
imp 13875 89
all 13876
imp 13877 89
imp 13878 89
imp 13873 13879
imp 13880 89
imp 13881 89
imp 13866 13882
imp 13883 89
imp 13884 89
imp 350 13885
imp 13886 89
imp 13887 89
all 13888
imp 13889 89
imp 13890 89
all 13891
imp 13892 89
imp 7274 12756
all 13894
all 13895
* 499 291
s 13897
+ 13898 1
= 13899 7257
imp 13900 89
all 13901
imp 13902 89
+ 7262 13897
= 17 13904
imp 13905 89
all 13906
imp 13907 89
imp 13908 89
imp 13903 13909
imp 13910 89
imp 13911 89
imp 13896 13912
imp 13913 89
imp 13914 89
imp 350 13915
imp 13916 89
imp 13917 89
all 13918
imp 13919 89
imp 13920 89
all 13921
imp 13922 89
= 112 343
imp 13924 89
all 13925
imp 13926 89
imp 13927 89
imp 342 13928
imp 13929 89
= 263 363
imp 13931 89
all 13932
imp 13933 89
imp 13934 89
imp 361 13935
imp 13936 89
= 263 13855
imp 13938 89
all 13939
imp 13940 89
imp 13941 89
imp 13854 13942
imp 13943 89
imp 13937 13944
imp 7229 13945
all 13946
all 13947
= 112 13874
imp 13949 89
all 13950
imp 13951 89
imp 13952 89
imp 13873 13953
imp 13954 89
imp 13955 89
imp 13948 13956
imp 13957 89
imp 13958 89
imp 13930 13959
imp 13960 89
imp 13961 89
all 13962
imp 13963 89
spec 13921 5 4558
spec 13962 1 4558
= 338 7475
imp 13967 89
all 13968
imp 13969 89
+ 7480 51
= 127 13971
imp 13972 89
all 13973
imp 13974 89
imp 13975 89
imp 13970 13976
imp 13977 89
= 231 471
imp 13979 89
all 13980
imp 13981 89
imp 7492 7527
spec 13811 0 4558
spec 13983 51 13984
spec 235 263 4558
mp 13982 13985 13986
mp 13978 13987 4558
mp 350 4558 13988
= 5 499
imp 13990 89
* 374 263
s 13992
= 13671 13993
imp 13994 89
all 13995
imp 13996 89
* 1 13993
+ 13998 13669
= 470 13999
imp 14000 89
all 14001
imp 14002 89
imp 14003 89
imp 13997 14004
imp 14005 89
+ 374 1
= 14007 275
imp 14008 89
all 14009
imp 14010 89
= 8030 1749
imp 14012 89
all 14013
imp 14014 89
= 7 7554
imp 14016 89
all 14017
imp 14018 89
+ 7559 5
= 499 14020
imp 14021 89
all 14022
imp 14023 89
imp 14024 89
imp 14019 14025
imp 14026 89
= 7 758
imp 14028 89
all 14029
imp 14030 89
+ 763 5
= 263 14032
imp 14033 89
all 14034
imp 14035 89
imp 14036 89
imp 14031 14037
imp 14038 89
imp 14027 14039
imp 14015 14040
* 1 274
imp 1622 7242
imp 7274 14043
all 14044
spec 14045 6 4558
spec 14041 14042 14046
= 273 5
imp 14048 89
all 14049
imp 14050 89
= 8030 6
imp 14052 89
all 14053
imp 14054 89
imp 14051 14055
spec 175 6 4558
spec 14056 499 14057
mp 466 14058 4558
mp 14011 14047 14059
= 273 291
imp 14061 89
all 14062
imp 14063 89
= 7 7539
imp 14065 89
all 14066
imp 14067 89
+ 7544 5
= 499 14069
imp 14070 89
all 14071
imp 14072 89
imp 14073 89
imp 14068 14074
imp 14075 89
= 13850 7554
imp 14077 89
all 14078
imp 14079 89
+ 7559 13848
= 499 14081
imp 14082 89
all 14083
imp 14084 89
imp 14085 89
imp 14080 14086
imp 14087 89
imp 14076 14088
imp 14064 14089
* 374 499
s 14091
= 12743 14092
imp 14093 89
all 14094
imp 14095 89
* 1 14092
+ 14097 12741
= 274 14098
imp 14099 89
all 14100
imp 14101 89
imp 14102 89
imp 14096 14103
imp 14104 89
imp 1622 14105
imp 1074 14106
all 14107
spec 14108 5 4558
spec 14090 1 14109
mp 466 14110 4558
all 14045
imp 2556 1655
all 14113
all 14114
= 273 1749
imp 14116 89
all 14117
imp 14118 89
imp 1549 14076
imp 14119 14120
imp 14115 14121
* 168 291
s 14123
= 7 14124
imp 14125 89
all 14126
imp 14127 89
* 1 14124
+ 14129 5
= 668 14130
imp 14131 89
all 14132
imp 14133 89
imp 14134 89
imp 14128 14135
imp 14136 89
imp 14137 1622
imp 2223 14138
all 14139
all 14140
imp 7242 1622
imp 7274 14142
imp 14141 14143
all 14144
* 168 668
s 14146
= 7 14147
imp 14148 89
all 14149
imp 14150 89
* 1 14147
+ 14152 5
= 541 14153
imp 14154 89
all 14155
imp 14156 89
imp 14157 89
imp 14151 14158
imp 14159 89
imp 14160 1654
imp 1441 14161
all 14162
all 14163
imp 1456 1654
imp 1662 14165
imp 14164 14166
all 14167
all 14168
= 668 1449
imp 14170 89
all 14171
imp 14172 89
imp 14173 89
imp 1447 14174
imp 14175 89
imp 12896 14176
imp 1441 14177
all 14178
all 14179
= 274 1568
imp 14181 89
all 14182
imp 14183 89
imp 14184 89
imp 1566 14185
imp 14186 89
imp 14187 14137
imp 1662 14188
imp 14180 14189
all 14190
all 14191
all 14192
* 168 310
s 14194
= 7 14195
imp 14196 89
all 14197
imp 14198 89
* 1 14195
+ 14200 5
= 299 14201
imp 14202 89
all 14203
imp 14204 89
imp 14205 89
imp 14199 14206
imp 14207 89
imp 14208 1456
imp 1441 14209
all 14210
all 14211
imp 1669 14160
imp 1662 14213
imp 14212 14214
all 14215
all 14216
all 14217
all 14218
= 586 1647
imp 14220 89
all 14221
imp 14222 89
imp 14223 89
imp 1645 14224
imp 14225 89
imp 14226 1456
imp 1441 14227
all 14228
all 14229
= 310 1449
imp 14231 89
all 14232
imp 14233 89
imp 14234 89
imp 1447 14235
imp 14236 89
imp 1669 14237
imp 1662 14238
imp 14230 14239
all 14240
all 14241
all 14242
all 14243
all 14244
spec 1678 263 4558
spec 14245 127 14246
spec 14219 112 14247
spec 14193 17 14248
spec 14169 1109 14249
spec 14145 5 14250
spec 14122 1 14251
mp 14112 14252 4558
mp 13779 14253 4558
mp 370 14254 4558
mp 7242 14111 14255
mp 14006 14060 14256
intro 14257
= 25 274
imp 14259 89
all 14260
imp 14261 89
= 17 1
imp 14263 89
imp 14264 14051
imp 121 14265
spec 210 5 4558
spec 14266 499 14267
= 273 6
imp 14269 89
all 14270
imp 14271 89
imp 14272 121
spec 1219 5 4558
spec 14273 499 14274
mp 13779 14275 4558
mp 14262 14268 14276
mp 13991 14277 4558
mp 466 14258 14278
mp 13683 4558 14279
intro 14280
* 17 668
s 14282
+ 14283 1
s 6
* 14285 127
s 14286
= 14284 14287
imp 14288 89
all 14289
imp 14290 89
* 1 14287
+ 14292 14282
= 263 14293
imp 14294 89
all 14295
imp 14296 89
imp 14297 89
imp 14291 14298
imp 14299 89
= 1 17
refl 5
law 14302
subst 14301 5 499 4558 14303
* 2560 127
s 14305
= 13850 14306
imp 14307 89
all 14308
imp 14309 89
* 1 14306
+ 14311 13848
= 263 14312
imp 14313 89
all 14314
imp 14315 89
imp 14316 89
imp 14310 14317
imp 14318 89
* 275 112
s 14320
= 7 14321
imp 14322 89
all 14323
imp 14324 89
* 1 14321
+ 14326 5
= 127 14327
imp 14328 89
all 14329
imp 14330 89
imp 14331 89
imp 14325 14332
imp 14333 89
= 1803 14321
imp 14335 89
all 14336
imp 14337 89
+ 14326 499
= 127 14339
imp 14340 89
all 14341
imp 14342 89
imp 14343 89
imp 14338 14344
imp 14345 89
* 1749 127
s 14347
= 8200 14348
imp 14349 89
all 14350
imp 14351 89
* 1 14348
+ 14353 274
= 263 14354
imp 14355 89
all 14356
imp 14357 89
imp 14358 89
imp 14352 14359
imp 14360 89
= 7 14348
imp 14362 89
all 14363
imp 14364 89
+ 14353 5
= 263 14366
imp 14367 89
all 14368
imp 14369 89
imp 14370 89
imp 14365 14371
imp 14372 89
= 499 1
imp 14373 14374
imp 14361 14375
* 669 263
s 14377
= 169 14378
imp 14379 89
all 14380
imp 14381 89
* 1 14378
+ 14383 17
= 470 14384
imp 14385 89
all 14386
imp 14387 89
imp 14388 89
imp 14382 14389
imp 14390 89
= 7 14378
imp 14392 89
all 14393
imp 14394 89
+ 14383 5
= 470 14396
imp 14397 89
all 14398
imp 14399 89
imp 14400 89
imp 14395 14401
imp 14402 89
imp 14403 104
imp 14391 14404
all 14405
imp 14076 104
imp 7552 14407
all 14408
all 14409
= 274 265
imp 14411 89
all 14412
imp 14413 89
imp 14414 89
imp 262 14415
imp 14416 89
= 274 1542
imp 14418 89
all 14419
imp 14420 89
imp 14421 89
imp 1541 14422
imp 14423 89
imp 14424 104
imp 14417 14425
all 14426
all 14427
all 14428
spec 1555 112 4558
spec 14429 17 14430
spec 14410 499 14431
spec 14406 470 14432
spec 14376 1 14433
* 275 263
s 14435
= 1803 14436
imp 14437 89
all 14438
imp 14439 89
* 1 14436
+ 14441 499
= 470 14442
imp 14443 89
all 14444
imp 14445 89
imp 14446 89
imp 14440 14447
imp 14448 89
* 1749 470
s 14450
= 7 14451
imp 14452 89
all 14453
imp 14454 89
* 1 14451
+ 14456 5
= 499 14457
imp 14458 89
all 14459
imp 14460 89
imp 14461 89
imp 14455 14462
imp 14463 89
imp 14464 14373
imp 8811 14465
spec 14045 499 4558
spec 14466 470 14467
mp 8806 14468 8846
mp 14449 14469 4558
mp 14346 14434 14470
= 169 1370
imp 14472 89
all 14473
imp 14474 89
* 1 1370
+ 14476 17
= 263 14477
imp 14478 89
all 14479
imp 14480 89
imp 14481 89
imp 14475 14482
imp 14483 89
subst 14484 5 499 4558 4558
mp 14334 14471 14485
subst 14319 470 1 14486 4558
subst 14300 499 5 14304 14487
mp 13683 4558 14488
intro 14489
mp 13991 14281 14490
intro 14491
dne 14492
intro 14493
intro 14494
gen 14495
gen 14496
mp 13782 4558 14497
mp 13797 14498 4558
intro 14499
mp 13800 13989 14500
intro 14501
mp 13803 13966 14502
intro 14503
mp 13964 13965 14504
intro 14505
intro 14506
mp 13812 4558 4558
intro 14508
intro 14509
mp 13814 4558 14510
intro 14511
dne 14512
mp 13812 14507 14513
intro 14514
mp 13797 4558 4558
intro 14516
intro 14517
mp 13814 4558 14518
intro 14519
dne 14520
mp 13797 14515 14521
intro 14522
mp 13815 14523 4558
mp 13923 4558 14524
intro 14525
gen 14526
mp 13817 4558 14527
intro 14528
dne 14529
mp 13893 4558 14530
intro 14531
gen 14532
mp 13820 13847 14533
intro 14534
dne 14535
intro 14536
mp 1603 4558 4558
intro 14538
intro 14539
mp 2732 4558 14540
intro 14541
dne 14542
mp 1603 14537 14543
intro 14544
mp 2731 4558 4558
intro 14546
intro 14547
mp 2732 4558 14548
intro 14549
dne 14550
mp 2731 14545 14551
intro 14552
mp 2733 4558 4558
intro 14554
intro 14555
mp 2735 4558 14556
intro 14557
dne 14558
mp 2733 14553 14559
intro 14560
mp 350 4558 4558
intro 14562
intro 14563
mp 2735 4558 14564
intro 14565
dne 14566
mp 350 14561 14567
intro 14568
mp 2736 14569 4558
mp 13809 4558 14570
intro 14571
gen 14572
mp 2738 4558 14573
intro 14574
dne 14575
mp 13775 4558 14576
intro 14577
gen 14578
mp 2741 4558 14579
intro 14580
dne 14581
intro 14582
gen 14583
gen 14584
gen 14585
mp 2776 13748 14586
intro 14587
= 51 343
imp 14589 89
all 14590
imp 14591 89
imp 14592 89
imp 342 14593
imp 14594 89
= 51 363
imp 14596 89
all 14597
imp 14598 89
imp 14599 89
imp 361 14600
imp 14601 89
* 5 127
s 14603
+ 14604 1
= 14605 376
imp 14606 89
all 14607
imp 14608 89
+ 381 14603
= 51 14610
imp 14611 89
all 14612
imp 14613 89
imp 14614 89
imp 14609 14615
imp 14616 89
imp 14602 14617
imp 1173 14618
all 14619
all 14620
imp 14595 89
imp 14621 14622
imp 14623 89
imp 14624 89
imp 14595 14625
imp 14626 89
imp 14627 89
all 14628
imp 14629 89
spec 2709 51 4558
* 51 51
s 14632
= 338 14633
imp 14634 89
all 14635
imp 14636 89
* 1 14633
+ 14638 51
= 51 14639
imp 14640 89
all 14641
imp 14642 89
imp 14643 89
imp 14637 14644
imp 14645 89
* 168 51
s 14647
= 7 14648
imp 14649 89
all 14650
imp 14651 89
* 1 14648
+ 14653 5
= 51 14654
imp 14655 89
all 14656
imp 14657 89
imp 14658 89
imp 14652 14659
imp 14660 89
* 5 112
s 14662
+ 14663 1
* 374 51
s 14665
= 14664 14666
imp 14667 89
all 14668
imp 14669 89
* 1 14666
+ 14671 14662
= 51 14672
imp 14673 89
all 14674
imp 14675 89
imp 14676 89
imp 14670 14677
imp 14678 89
imp 14661 14679
imp 1173 14680
all 14681
all 14682
imp 14646 89
imp 14683 14684
imp 14685 89
imp 14686 89
imp 14646 14687
imp 14688 89
spec 14628 51 4558
+ 337 0
= 14691 14633
spec 14635 0 4558
= 14691 1
+ 51 51
= 1 14633
= 14633 1
= 1 14695
= 14695 1
+ 51 0
s 14700
= 14701 193
add0 51
law 14703
refl 14701
law 14705
subst 14702 14700 51 14704 14706
addS 51 0
law 14708
subst 14699 14701 337 14707 14709
refl 14695
law 14711
subst 14698 14695 337 14710 14712
= 14633 193
spec 56 51 4558
refl 14633
law 14716
subst 14714 14632 51 14715 14717
subst 14697 337 14695 14713 14718
subst 14696 14633 14695 14719 14717
+ 14695 0
add0 14695
law 14722
+ 1 0
= 14691 14724
refl 14691
law 14726
subst 14725 337 14695 14713 14727
subst 14694 14721 14695 14723 14728
subst 14694 14695 14633 14720 14729
mp 14692 14693 14730
intro 14731
mp 14637 4558 14732
* 0 14633
+ 14734 51
= 51 14735
spec 14641 0 4558
= 1 14735
= 14735 1
+ 0 51
spec 3 51 4558
+ 1 51
= 14735 14742
= 14734 1
* 0 14695
spec 49 14695 4558
= 14734 48
refl 14734
law 14748
subst 14747 14633 14695 14719 14749
subst 14744 14745 0 14746 14750
refl 14735
law 14752
subst 14743 14734 0 14751 14753
subst 14739 14740 51 14741 14754
subst 14738 14735 51 14755 14753
mp 14736 14737 14756
intro 14757
mp 14643 14733 14758
intro 14759
mp 14646 4558 14760
= 169 17
imp 14762 89
all 14763
imp 14764 89
spec 181 5 4558
= 2 17
imp 14767 89
all 14768
imp 14769 89
= 273 0
imp 14771 89
all 14772
imp 14773 89
imp 97 14051
imp 14774 14775
imp 108 8077
imp 12706 14777
all 14778
spec 125 6 4558
spec 14779 0 14780
spec 14776 5 14781
mp 1173 14782 4558
spec 97 5 4558
mp 14770 14783 14784
mp 14765 14766 14785
intro 14786
dne 14787
intro 14788
intro 14789
gen 14790
gen 14791
mp 14683 4558 14792
mp 14646 14793 14760
intro 14794
mp 14686 14761 14795
intro 14796
mp 14689 14690 14797
intro 14798
mp 14630 14631 14799
intro 14800
gen 14801
mp 2712 14588 14802
intro 14803
= 8030 17
imp 14805 89
all 14806
imp 14807 89
imp 14808 191
= 25 256
imp 14810 89
all 14811
imp 14812 89
= 1740 471
= 395 2562
imp 14815 89
all 14816
imp 14817 89
+ 2567 263
= 17 14819
imp 14820 89
all 14821
imp 14822 89
imp 14823 89
imp 14818 14824
imp 14825 89
imp 14826 89
imp 2559 14827
imp 14828 89
imp 14829 89
imp 350 14830
imp 14831 89
imp 14832 89
all 14833
imp 14834 89
imp 14835 89
all 14836
imp 14837 89
imp 14838 2375
imp 14839 89
imp 14840 89
imp 14814 14841
imp 14842 89
imp 14843 89
all 14844
imp 14845 89
imp 14846 89
all 14847
imp 14848 89
imp 14849 89
all 14850
imp 14851 89
imp 14852 89
all 14853
imp 14854 89
imp 14813 14855
imp 14856 89
imp 14809 14857
imp 14858 89
imp 14859 89
all 14860
imp 14861 89
all 14862
imp 2680 14863
all 14864
imp 1192 191
= 25 0
imp 14867 89
all 14868
imp 14869 89
= 1740 0
= 395 238
imp 14872 89
all 14873
imp 14874 89
+ 243 263
= 17 14876
imp 14877 89
all 14878
imp 14879 89
imp 14880 89
imp 14875 14881
imp 14882 89
imp 14883 89
imp 1176 14884
imp 14885 89
imp 14886 89
imp 350 14887
imp 14888 89
imp 14889 89
all 14890
imp 14891 89
imp 14892 89
all 14893
imp 14894 89
imp 14895 2375
imp 14896 89
imp 14897 89
imp 14871 14898
imp 14899 89
imp 14900 89
all 14901
imp 14902 89
imp 14903 89
all 14904
imp 14905 89
imp 14906 89
all 14907
imp 14908 89
imp 14909 89
all 14910
imp 14911 89
imp 14870 14912
imp 14913 89
imp 14866 14914
imp 14915 89
imp 14916 89
all 14917
imp 14918 89
all 14919
ind 2680
imp 1196 1067
imp 216 89
all 14923
imp 14924 89
= 1069 0
imp 14895 1145
imp 14927 89
imp 14928 89
imp 14926 14929
imp 14930 89
imp 14931 89
all 14932
imp 14933 89
imp 14934 89
all 14935
imp 14936 89
imp 14937 89
all 14938
imp 14939 89
imp 14940 89
all 14941
imp 14942 89
imp 14925 14943
imp 14944 89
imp 14922 14945
imp 14946 89
spec 14917 0 4558
imp 1196 14947
spec 1168 0 4558
spec 14949 1 14950
= 0 1
imp 14952 89
imp 14953 1196
imp 97 14954
spec 210 0 4558
spec 14955 1 14956
spec 97 1 4558
mp 97 14957 14958
subst 191 0 1 4558 12533
mp 191 4558 14960
intro 14961
mp 14953 14959 14962
mp 1196 14951 14963
mp 14947 14948 14964
intro 14965
mp 14919 4558 14966
intro 14967
imp 1196 1927
imp 14895 2519
imp 14970 89
imp 14971 89
imp 14926 14972
imp 14973 89
imp 14974 89
all 14975
imp 14976 89
imp 14977 89
all 14978
imp 14979 89
imp 14980 89
all 14981
imp 14982 89
imp 14983 89
all 14984
imp 14985 89
imp 14925 14986
imp 14987 89
imp 14969 14988
imp 14989 89
spec 14917 51 4558
subst 8196 1 0 4558 8198
spec 2008 0 4558
subst 14990 0 1 14992 14993
mp 14990 14991 14994
intro 14995
mp 14919 4558 14996
intro 14997
mp 192 14968 14998
intro 14999
dne 15000
gen 15001
mp 14920 14921 15002
spec 198 1 4558
mp 192 15004 4558
= 2612 112
imp 15006 89
all 15007
imp 15008 89
imp 15009 191
= 113 432
imp 15011 89
all 15012
imp 15013 89
= 828 1109
imp 2646 2487
imp 15016 89
imp 15017 89
imp 15015 15018
imp 15019 89
imp 15020 89
all 15021
imp 15022 89
imp 15023 89
all 15024
imp 15025 89
imp 15026 89
all 15027
imp 15028 89
imp 15029 89
all 15030
imp 15031 89
imp 15014 15032
imp 15033 89
imp 15010 15034
imp 15035 89
imp 15036 89
all 15037
imp 15038 89
= 395 17
imp 15040 89
all 15041
imp 15042 89
imp 15043 191
= 25 263
imp 15045 89
all 15046
imp 15047 89
= 1740 274
imp 578 2375
imp 15050 89
imp 15051 89
imp 15049 15052
imp 15053 89
imp 15054 89
all 15055
imp 15056 89
imp 15057 89
all 15058
imp 15059 89
imp 15060 89
all 15061
imp 15062 89
imp 15063 89
all 15064
imp 15065 89
imp 15048 15066
imp 15067 89
imp 15044 15068
imp 15069 89
imp 15070 89
all 15071
imp 15072 89
spec 15073 1 4558
= 2284 127
imp 15075 89
all 15076
imp 15077 89
imp 15078 191
= 128 394
imp 15080 89
all 15081
imp 15082 89
= 2163 275
imp 2325 12615
imp 15085 89
imp 15086 89
imp 15084 15087
imp 15088 89
imp 15089 89
all 15090
imp 15091 89
imp 15092 89
all 15093
imp 15094 89
imp 15095 89
all 15096
imp 15097 89
imp 15098 89
all 15099
imp 15100 89
imp 15083 15101
imp 15102 89
imp 15079 15103
imp 15104 89
imp 15105 89
all 15106
imp 15107 89
= 395 256
imp 15109 89
all 15110
imp 15111 89
imp 15112 191
= 273 263
imp 15114 89
all 15115
imp 15116 89
= 2551 274
imp 578 2590
imp 15119 89
imp 15120 89
imp 15118 15121
imp 15122 89
imp 15123 89
all 15124
imp 15125 89
imp 15126 89
all 15127
imp 15128 89
imp 15129 89
all 15130
imp 15131 89
imp 15132 89
all 15133
imp 15134 89
imp 15117 15135
imp 15136 89
imp 15113 15137
imp 15138 89
imp 15139 89
all 15140
= 12578 17
imp 15142 89
all 15143
imp 15144 89
imp 15145 191
= 1740 291
imp 12612 2375
imp 15148 89
imp 15149 89
imp 15147 15150
imp 15151 89
imp 15152 89
all 15153
imp 15154 89
imp 15155 89
all 15156
imp 15157 89
imp 15158 89
all 15159
imp 15160 89
imp 15161 89
all 15162
imp 15163 89
imp 12561 15164
imp 15165 89
imp 15146 15166
imp 15167 89
imp 15168 89
all 15169
imp 15170 89
spec 15171 6 4558
+ 5292 1
= 15173 263
imp 15174 89
all 15175
imp 15176 89
imp 15177 191
= 12547 471
imp 15179 89
all 15180
imp 15181 89
= 296 1749
= 169 587
imp 15184 89
all 15185
imp 15186 89
imp 15187 390
all 15188
all 15189
s 1857
* 15191 5
s 15192
= 395 15193
imp 15194 89
all 15195
imp 15196 89
* 1 15193
+ 15198 263
= 17 15199
imp 15200 89
all 15201
imp 15202 89
imp 15203 89
imp 15197 15204
imp 15205 89
imp 15206 89
imp 15190 15207
imp 15208 89
imp 15209 89
imp 350 15210
imp 15211 89
imp 15212 89
all 15213
imp 15214 89
imp 15215 89
all 15216
imp 15217 89
imp 550 10301
imp 15219 89
imp 15220 89
imp 350 15221
imp 15222 89
imp 15223 89
all 15224
imp 15225 89
imp 15226 89
all 15227
imp 15228 89
imp 15229 2258
imp 15230 89
imp 15231 89
imp 15218 15232
imp 15233 89
imp 15234 89
imp 15183 15235
imp 15236 89
imp 15237 89
all 15238
imp 15239 89
imp 15240 89
all 15241
imp 15242 89
imp 15243 89
all 15244
imp 15245 89
imp 15246 89
all 15247
imp 15248 89
imp 15182 15249
imp 15250 89
imp 15178 15251
imp 15252 89
imp 15253 89
all 15254
imp 15255 89
imp 15078 216
imp 2178 2332
imp 15258 89
imp 15259 89
imp 2325 15260
imp 15261 89
imp 15262 89
imp 15084 15263
imp 15264 89
imp 15265 89
all 15266
imp 15267 89
imp 15268 89
all 15269
imp 15270 89
imp 15271 89
all 15272
imp 15273 89
imp 15274 89
all 15275
imp 15276 89
imp 15083 15277
imp 15278 89
imp 15257 15279
imp 15280 89
spec 15254 8 4558
= 15173 5
imp 15283 89
all 15284
imp 15285 89
= 18 0
imp 15286 15287
= 8 471
imp 15289 89
all 15290
imp 15291 89
= 1069 1749
* 59 7200
= 15294 17
imp 15295 89
imp 498 15296
imp 15297 89
imp 15298 89
imp 1136 15299
imp 15300 89
imp 15301 89
imp 15218 15302
imp 15303 89
imp 15304 89
imp 15293 15305
imp 15306 89
imp 15307 89
all 15308
imp 15309 89
imp 15310 89
all 15311
imp 15312 89
imp 15313 89
all 15314
imp 15315 89
imp 15316 89
all 15317
imp 15318 89
imp 15292 15319
imp 15320 89
imp 15288 15321
imp 15322 89
= 1 127
refl 112
law 15325
subst 15324 112 168 4558 15326
= 395 112
imp 15328 89
all 15329
imp 15330 89
imp 15331 2157
= 828 274
imp 578 2462
imp 15334 89
imp 15335 89
imp 15333 15336
imp 15337 89
imp 15338 89
all 15339
imp 15340 89
imp 15341 89
all 15342
imp 15343 89
imp 15344 89
all 15345
imp 15346 89
imp 15347 89
all 15348
imp 15349 89
imp 12544 15350
imp 15351 89
imp 15332 15352
imp 15353 89
imp 12582 534
imp 2178 620
imp 15356 89
imp 15357 89
imp 12612 15358
imp 15359 89
imp 15360 89
imp 12588 15361
imp 15362 89
imp 15363 89
all 15364
imp 15365 89
imp 15366 89
all 15367
imp 15368 89
imp 15369 89
all 15370
imp 15371 89
imp 15372 89
all 15373
imp 15374 89
imp 12587 15375
imp 15376 89
imp 15355 15377
imp 15378 89
= 12578 432
imp 15380 89
all 15381
imp 15382 89
imp 15383 191
= 433 470
imp 15385 89
all 15386
imp 15387 89
= 2218 291
imp 12612 2261
imp 15390 89
imp 15391 89
imp 15389 15392
imp 15393 89
imp 15394 89
all 15395
imp 15396 89
imp 15397 89
all 15398
imp 15399 89
imp 15400 89
all 15401
imp 15402 89
imp 15403 89
all 15404
imp 15405 89
imp 15388 15406
imp 15407 89
imp 15384 15408
imp 15409 89
= 15173 432
imp 15411 89
all 15412
imp 15413 89
imp 15414 14867
= 433 471
imp 15416 89
all 15417
imp 15418 89
= 2218 1749
* 59 12346
= 15421 17
imp 15422 89
imp 498 15423
imp 15424 89
imp 15425 89
imp 2254 15426
imp 15427 89
imp 15428 89
imp 15218 15429
imp 15430 89
imp 15431 89
imp 15420 15432
imp 15433 89
imp 15434 89
all 15435
imp 15436 89
imp 15437 89
all 15438
imp 15439 89
imp 15440 89
all 15441
imp 15442 89
imp 15443 89
all 15444
imp 15445 89
imp 15419 15446
imp 15447 89
imp 15415 15448
imp 15449 89
imp 15410 15450
imp 15379 15451
= 1803 263
imp 15453 89
all 15454
imp 15455 89
imp 15456 2157
= 12547 499
imp 15458 89
all 15459
imp 15460 89
= 296 668
imp 15229 2184
imp 15463 89
imp 15464 89
imp 1849 15465
imp 15466 89
imp 15467 89
imp 15462 15468
imp 15469 89
imp 15470 89
all 15471
imp 15472 89
imp 15473 89
all 15474
imp 15475 89
imp 15476 89
all 15477
imp 15478 89
imp 15479 89
all 15480
imp 15481 89
imp 15461 15482
imp 15483 89
imp 15457 15484
imp 15485 89
= 1803 394
imp 15487 89
all 15488
imp 15489 89
imp 15490 191
+ 275 112
= 15492 668
= 433 2300
imp 15494 89
all 15495
imp 15496 89
+ 2305 127
= 17 15498
imp 15499 89
all 15500
imp 15501 89
imp 15502 89
imp 15497 15503
imp 15504 89
imp 15505 89
imp 2297 15506
imp 15507 89
imp 15508 89
imp 350 15509
imp 15510 89
imp 15511 89
all 15512
imp 15513 89
imp 15514 89
all 15515
imp 15516 89
imp 15517 2258
imp 15518 89
imp 15519 89
imp 1849 15520
imp 15521 89
imp 15522 89
imp 15493 15523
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
imp 15534 89
all 15535
imp 15536 89
imp 2874 15537
imp 15538 89
imp 15491 15539
imp 15540 89
+ 6008 1
= 15542 394
imp 15543 89
all 15544
imp 15545 89
imp 15546 216
= 395 1109
imp 15548 89
all 15549
imp 15550 89
= 15492 669
= 169 3316
imp 15553 89
all 15554
imp 15555 89
imp 15556 390
all 15557
all 15558
s 697
* 15560 5
s 15561
= 395 15562
imp 15563 89
all 15564
imp 15565 89
* 1 15562
+ 15567 263
= 17 15568
imp 15569 89
all 15570
imp 15571 89
imp 15572 89
imp 15566 15573
imp 15574 89
imp 15575 89
imp 15559 15576
imp 15577 89
imp 15578 89
imp 350 15579
imp 15580 89
imp 15581 89
all 15582
imp 15583 89
imp 15584 89
all 15585
imp 15586 89
imp 15517 2332
imp 15588 89
imp 15589 89
imp 15587 15590
imp 15591 89
imp 15592 89
imp 15552 15593
imp 15594 89
imp 15595 89
all 15596
imp 15597 89
imp 15598 89
all 15599
imp 15600 89
imp 15601 89
all 15602
imp 15603 89
imp 15604 89
all 15605
imp 15606 89
imp 15551 15607
imp 15608 89
imp 15547 15609
imp 15610 89
imp 15541 15611
imp 15486 15612
all 15613
= 8200 112
imp 15615 89
all 15616
imp 15617 89
imp 15618 2157
= 113 274
imp 15620 89
all 15621
imp 15622 89
= 828 541
imp 13186 2462
imp 15625 89
imp 15626 89
imp 15624 15627
imp 15628 89
imp 15629 89
all 15630
imp 15631 89
imp 15632 89
all 15633
imp 15634 89
imp 15635 89
all 15636
imp 15637 89
imp 15638 89
all 15639
imp 15640 89
imp 15623 15641
imp 15642 89
imp 15619 15643
imp 15644 89
= 8200 256
imp 15646 89
all 15647
imp 15648 89
imp 15649 191
= 273 274
imp 15651 89
all 15652
imp 15653 89
= 2551 541
imp 13186 2590
imp 15656 89
imp 15657 89
imp 15655 15658
imp 15659 89
imp 15660 89
all 15661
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
imp 15654 15672
imp 15673 89
imp 15650 15674
imp 15675 89
+ 7255 1
= 15677 256
imp 15678 89
all 15679
imp 15680 89
imp 15681 216
= 273 275
imp 15683 89
all 15684
imp 15685 89
= 2551 551
= 169 2819
imp 15688 89
all 15689
imp 15690 89
imp 15691 390
all 15692
all 15693
s 587
* 15695 5
s 15696
= 395 15697
imp 15698 89
all 15699
imp 15700 89
* 1 15697
+ 15702 263
= 17 15703
imp 15704 89
all 15705
imp 15706 89
imp 15707 89
imp 15701 15708
imp 15709 89
imp 15710 89
imp 15694 15711
imp 15712 89
imp 15713 89
imp 350 15714
imp 15715 89
imp 15716 89
all 15717
imp 15718 89
imp 15719 89
all 15720
imp 15721 89
imp 15722 2649
imp 15723 89
imp 15724 89
imp 15687 15725
imp 15726 89
imp 15727 89
all 15728
imp 15729 89
imp 15730 89
all 15731
imp 15732 89
imp 15733 89
all 15734
imp 15735 89
imp 15736 89
all 15737
imp 15738 89
imp 15686 15739
imp 15740 89
imp 15682 15741
imp 15742 89
imp 15676 15743
imp 15645 15744
all 15745
all 15746
spec 2675 127 4558
spec 15747 17 15748
spec 15614 5 15749
spec 15452 1 15750
mp 15354 15751 4558
mp 15139 15752 4558
subst 15323 168 112 15327 15753
mp 15281 15282 15754
intro 15755
mp 15256 4558 15756
intro 15757
gen 15758
mp 15141 15172 15759
intro 15760
dne 15761
mp 15108 4558 15762
intro 15763
gen 15764
mp 12734 15074 15765
intro 15766
dne 15767
mp 15039 4558 15768
intro 15769
gen 15770
mp 196 15005 15771
intro 15772
dne 15773
mp 14862 4558 15774
intro 15775
= 14007 5
imp 15777 89
all 15778
imp 15779 89
imp 15780 1927
= 8 168
imp 15782 89
all 15783
imp 15784 89
= 1069 394
imp 7274 390
all 15787
all 15788
= 395 7257
imp 15790 89
all 15791
imp 15792 89
+ 7262 263
= 17 15794
imp 15795 89
all 15796
imp 15797 89
imp 15798 89
imp 15793 15799
imp 15800 89
imp 15801 89
imp 15789 15802
imp 15803 89
imp 15804 89
imp 350 15805
imp 15806 89
imp 15807 89
all 15808
imp 15809 89
imp 15810 89
all 15811
imp 15812 89
imp 15813 2519
imp 15814 89
imp 15815 89
imp 15786 15816
imp 15817 89
imp 15818 89
all 15819
imp 15820 89
imp 15821 89
all 15822
imp 15823 89
imp 15824 89
all 15825
imp 15826 89
imp 15827 89
all 15828
imp 15829 89
imp 15785 15830
imp 15831 89
imp 15781 15832
imp 15833 89
spec 14860 51 4558
= 8030 5
imp 15836 89
all 15837
imp 15838 89
imp 15839 1927
= 8 256
imp 15841 89
all 15842
imp 15843 89
= 1069 471
imp 14838 2519
imp 15846 89
imp 15847 89
imp 15845 15848
imp 15849 89
imp 15850 89
all 15851
imp 15852 89
imp 15853 89
all 15854
imp 15855 89
imp 15856 89
all 15857
imp 15858 89
imp 15859 89
all 15860
imp 15861 89
imp 15844 15862
imp 15863 89
imp 15840 15864
imp 15865 89
spec 2008 6 4558
subst 15866 0 1 14992 15867
mp 15834 15835 15868
intro 15869
mp 14862 4558 15870
intro 15871
mp 192 15776 15872
intro 15873
dne 15874
gen 15875
intro 15876
gen 15877
mp 14865 15003 15878
mp 2681 14804 15879
intro 15880
imp 2405 89
= 112 17
imp 15883 89
= 17 112
imp 15885 89
= 112 1
imp 15887 89
imp 15888 8077
imp 1560 15889
spec 210 17 4558
spec 15890 112 15891
= 395 5
imp 15893 89
all 15894
imp 15895 89
imp 15896 89
imp 12562 89
all 15898
imp 15899 89
imp 15897 15900
spec 2012 112 4558
spec 15901 17 15902
mp 15882 15903 4558
mp 2410 15892 15904
= 1 112
refl 17
law 15907
subst 15906 17 112 4558 15908
mp 15883 4558 15909
intro 15910
mp 15886 15905 15911
imp 2288 15287
imp 2254 15299
imp 15914 89
imp 15915 89
imp 2325 15916
imp 15917 89
imp 15918 89
imp 2290 15919
imp 15920 89
imp 15921 89
all 15922
imp 15923 89
imp 15924 89
all 15925
imp 15926 89
imp 15927 89
all 15928
imp 15929 89
imp 15930 89
all 15931
imp 15932 89
imp 1492 15933
imp 15934 89
imp 15913 15935
imp 15936 89
imp 2212 2157
imp 2254 2184
imp 15939 89
imp 15940 89
imp 578 15941
imp 15942 89
imp 15943 89
imp 2219 15944
imp 15945 89
imp 15946 89
all 15947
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
imp 2217 15958
imp 15959 89
imp 15938 15960
imp 15961 89
imp 2156 534
imp 578 15358
imp 15964 89
imp 15965 89
imp 2164 15966
imp 15967 89
imp 15968 89
all 15969
imp 15970 89
imp 15971 89
all 15972
imp 15973 89
imp 15974 89
all 15975
imp 15976 89
imp 15977 89
all 15978
imp 15979 89
imp 2162 15980
imp 15981 89
imp 15963 15982
imp 15983 89
+ 432 5
= 15985 263
= 12578 263
imp 15987 89
all 15988
imp 15989 89
imp 15990 331
= 12547 470
imp 15992 89
all 15993
imp 15994 89
= 296 291
imp 15229 505
imp 15997 89
imp 15998 89
imp 12612 15999
imp 16000 89
imp 16001 89
imp 15996 16002
imp 16003 89
imp 16004 89
all 16005
imp 16006 89
imp 16007 89
all 16008
imp 16009 89
imp 16010 89
all 16011
imp 16012 89
imp 16013 89
all 16014
imp 16015 89
imp 15995 16016
imp 16017 89
imp 15991 16018
imp 16019 89
= 12578 394
imp 16021 89
all 16022
imp 16023 89
imp 16024 191
= 15492 291
imp 12612 15520
imp 16027 89
imp 16028 89
imp 16026 16029
imp 16030 89
imp 16031 89
all 16032
imp 16033 89
imp 16034 89
all 16035
imp 16036 89
imp 16037 89
all 16038
imp 16039 89
imp 16040 89
all 16041
imp 16042 89
imp 12414 16043
imp 16044 89
imp 16025 16045
imp 16046 89
= 15173 394
imp 16048 89
all 16049
imp 16050 89
= 113 0
imp 16051 16052
= 395 471
imp 16054 89
all 16055
imp 16056 89
= 15492 1749
* 59 2793
= 16059 17
imp 16060 89
imp 498 16061
imp 16062 89
imp 16063 89
imp 15517 16064
imp 16065 89
imp 16066 89
imp 15218 16067
imp 16068 89
imp 16069 89
imp 16058 16070
imp 16071 89
imp 16072 89
all 16073
imp 16074 89
imp 16075 89
all 16076
imp 16077 89
imp 16078 89
all 16079
imp 16080 89
imp 16081 89
all 16082
imp 16083 89
imp 16057 16084
imp 16085 89
imp 16053 16086
imp 16087 89
imp 16047 16088
imp 16020 16089
imp 15986 16090
+ 394 17
= 16092 470
imp 1807 2157
imp 1884 2184
imp 16095 89
imp 16096 89
imp 1849 16097
imp 16098 89
imp 16099 89
imp 1815 16100
imp 16101 89
imp 16102 89
all 16103
imp 16104 89
imp 16105 89
all 16106
imp 16107 89
imp 16108 89
all 16109
imp 16110 89
imp 16111 89
all 16112
imp 16113 89
imp 1813 16114
imp 16115 89
imp 16094 16116
imp 16117 89
= 1803 471
imp 16119 89
all 16120
imp 16121 89
imp 16122 191
+ 1749 112
= 16124 668
= 433 15193
imp 16126 89
all 16127
imp 16128 89
+ 15198 127
= 17 16130
imp 16131 89
all 16132
imp 16133 89
imp 16134 89
imp 16129 16135
imp 16136 89
imp 16137 89
imp 15190 16138
imp 16139 89
imp 16140 89
imp 350 16141
imp 16142 89
imp 16143 89
all 16144
imp 16145 89
imp 16146 89
all 16147
imp 16148 89
imp 16149 2258
imp 16150 89
imp 16151 89
imp 1849 16152
imp 16153 89
imp 16154 89
imp 16125 16155
imp 16156 89
imp 16157 89
all 16158
imp 16159 89
imp 16160 89
all 16161
imp 16162 89
imp 16163 89
all 16164
imp 16165 89
imp 16166 89
all 16167
imp 16168 89
imp 13372 16169
imp 16170 89
imp 16123 16171
imp 16172 89
= 15542 471
imp 16174 89
all 16175
imp 16176 89
imp 16177 216
= 12578 1109
imp 16179 89
all 16180
imp 16181 89
= 16124 669
imp 16149 2332
imp 16184 89
imp 16185 89
imp 15587 16186
imp 16187 89
imp 16188 89
imp 16183 16189
imp 16190 89
imp 16191 89
all 16192
imp 16193 89
imp 16194 89
all 16195
imp 16196 89
imp 16197 89
all 16198
imp 16199 89
imp 16200 89
all 16201
imp 16202 89
imp 16182 16203
imp 16204 89
imp 16178 16205
imp 16206 89
imp 16173 16207
imp 16118 16208
imp 16093 16209
all 16210
+ 471 17
= 16212 499
= 8200 499
imp 16214 89
all 16215
imp 16216 89
imp 16217 2157
= 2876 274
imp 16219 89
all 16220
imp 16221 89
= 2881 541
imp 2906 2184
imp 16224 89
imp 16225 89
imp 13186 16226
imp 16227 89
imp 16228 89
imp 16223 16229
imp 16230 89
imp 16231 89
all 16232
imp 16233 89
imp 16234 89
all 16235
imp 16236 89
imp 16237 89
all 16238
imp 16239 89
imp 16240 89
all 16241
imp 16242 89
imp 16222 16243
imp 16244 89
imp 16218 16245
imp 16246 89
= 8200 1109
imp 16248 89
all 16249
imp 16250 89
imp 16251 191
+ 669 112
= 16253 541
= 433 15562
imp 16255 89
all 16256
imp 16257 89
+ 15567 127
= 17 16259
imp 16260 89
all 16261
imp 16262 89
imp 16263 89
imp 16258 16264
imp 16265 89
imp 16266 89
imp 15559 16267
imp 16268 89
imp 16269 89
imp 350 16270
imp 16271 89
imp 16272 89
all 16273
imp 16274 89
imp 16275 89
all 16276
imp 16277 89
imp 16278 2258
imp 16279 89
imp 16280 89
imp 13186 16281
imp 16282 89
imp 16283 89
imp 16254 16284
imp 16285 89
imp 16286 89
all 16287
imp 16288 89
imp 16289 89
all 16290
imp 16291 89
imp 16292 89
all 16293
imp 16294 89
imp 16295 89
all 16296
imp 16297 89
imp 13281 16298
imp 16299 89
imp 16252 16300
imp 16301 89
= 15677 1109
imp 16303 89
all 16304
imp 16305 89
imp 16306 216
= 1803 275
imp 16308 89
all 16309
imp 16310 89
= 16253 551
imp 16278 2332
imp 16313 89
imp 16314 89
imp 15722 16315
imp 16316 89
imp 16317 89
imp 16312 16318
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
imp 16329 89
all 16330
imp 16331 89
imp 16311 16332
imp 16333 89
imp 16307 16334
imp 16335 89
imp 16302 16336
imp 16247 16337
imp 16213 16338
all 16339
all 16340
= 2151 274
= 8807 127
imp 16343 89
all 16344
imp 16345 89
imp 16346 2157
= 128 291
imp 16348 89
all 16349
imp 16350 89
= 2163 310
imp 12386 2187
imp 16353 89
imp 16354 89
imp 16352 16355
imp 16356 89
imp 16357 89
all 16358
imp 16359 89
imp 16360 89
all 16361
imp 16362 89
imp 16363 89
all 16364
imp 16365 89
imp 16366 89
all 16367
imp 16368 89
imp 16351 16369
imp 16370 89
imp 16347 16371
imp 16372 89
= 8807 432
imp 16374 89
all 16375
imp 16376 89
imp 16377 191
= 433 291
imp 16379 89
all 16380
imp 16381 89
= 2218 310
imp 12386 2261
imp 16384 89
imp 16385 89
imp 16383 16386
imp 16387 89
imp 16388 89
all 16389
imp 16390 89
imp 16391 89
all 16392
imp 16393 89
imp 16394 89
all 16395
imp 16396 89
imp 16397 89
all 16398
imp 16399 89
imp 16382 16400
imp 16401 89
imp 16378 16402
imp 16403 89
+ 2560 1
= 16405 432
imp 16406 89
all 16407
imp 16408 89
imp 16409 216
= 433 1749
imp 16411 89
all 16412
imp 16413 89
= 2218 1857
= 169 890
imp 16416 89
all 16417
imp 16418 89
imp 16419 390
all 16420
all 16421
s 3316
* 16423 5
s 16424
= 395 16425
imp 16426 89
all 16427
imp 16428 89
* 1 16425
+ 16430 263
= 17 16431
imp 16432 89
all 16433
imp 16434 89
imp 16435 89
imp 16429 16436
imp 16437 89
imp 16438 89
imp 16422 16439
imp 16440 89
imp 16441 89
imp 350 16442
imp 16443 89
imp 16444 89
all 16445
imp 16446 89
imp 16447 89
all 16448
imp 16449 89
imp 16450 2335
imp 16451 89
imp 16452 89
imp 16415 16453
imp 16454 89
imp 16455 89
all 16456
imp 16457 89
imp 16458 89
all 16459
imp 16460 89
imp 16461 89
all 16462
imp 16463 89
imp 16464 89
all 16465
imp 16466 89
imp 16414 16467
imp 16468 89
imp 16410 16469
imp 16470 89
imp 16404 16471
imp 16373 16472
imp 16342 16473
all 16474
all 16475
all 16476
spec 2363 127 4558
spec 16477 112 16478
spec 16341 1 16479
spec 16211 17 16480
spec 16091 5 16481
mp 2547 16482 4558
mp 15984 16483 4558
mp 15962 16484 4558
mp 15937 4558 16485
intro 16486
gen 16487
mp 2549 15912 16488
intro 16489
dne 16490
mp 2670 4558 16491
intro 16492
imp 2288 191
imp 2325 2261
imp 16495 89
imp 16496 89
imp 2290 16497
imp 16498 89
imp 16499 89
all 16500
imp 16501 89
imp 16502 89
all 16503
imp 16504 89
imp 16505 89
all 16506
imp 16507 89
imp 16508 89
all 16509
imp 16510 89
imp 1492 16511
imp 16512 89
imp 16494 16513
imp 16514 89
= 1 18
= 13 51
= 273 112
imp 16518 89
all 16519
imp 16520 89
imp 16521 1927
= 113 112
imp 16523 89
all 16524
imp 16525 89
= 828 470
imp 2459 1984
imp 16528 89
imp 16529 89
imp 1776 16530
imp 16531 89
imp 16532 89
imp 16527 16533
imp 16534 89
imp 16535 89
all 16536
imp 16537 89
imp 16538 89
all 16539
imp 16540 89
imp 16541 89
all 16542
imp 16543 89
imp 16544 89
all 16545
imp 16546 89
imp 16526 16547
imp 16548 89
imp 16522 16549
imp 16550 89
imp 16521 2157
imp 1776 2462
imp 16553 89
imp 16554 89
imp 16527 16555
imp 16556 89
imp 16557 89
all 16558
imp 16559 89
imp 16560 89
all 16561
imp 16562 89
imp 16563 89
all 16564
imp 16565 89
imp 16566 89
all 16567
imp 16568 89
imp 16526 16569
imp 16570 89
imp 16552 16571
imp 16572 89
= 433 127
imp 16574 89
all 16575
imp 16576 89
imp 16577 534
= 128 127
imp 16579 89
all 16580
imp 16581 89
= 2163 499
imp 2435 15358
imp 16584 89
imp 16585 89
imp 16583 16586
imp 16587 89
imp 16588 89
all 16589
imp 16590 89
imp 16591 89
all 16592
imp 16593 89
imp 16594 89
all 16595
imp 16596 89
imp 16597 89
all 16598
imp 16599 89
imp 16582 16600
imp 16601 89
imp 16578 16602
imp 16603 89
imp 16577 191
imp 2435 12615
imp 16606 89
imp 16607 89
imp 16583 16608
imp 16609 89
imp 16610 89
all 16611
imp 16612 89
imp 16613 89
all 16614
imp 16615 89
imp 16616 89
all 16617
imp 16618 89
imp 16619 89
all 16620
imp 16621 89
imp 16582 16622
imp 16623 89
imp 16605 16624
imp 16625 89
imp 16626 14263
imp 16604 16627
= 395 263
imp 16629 89
all 16630
imp 16631 89
imp 16632 2157
= 12547 263
imp 16634 89
all 16635
imp 16636 89
= 296 274
imp 578 15465
imp 16639 89
imp 16640 89
imp 16638 16641
imp 16642 89
imp 16643 89
all 16644
imp 16645 89
imp 16646 89
all 16647
imp 16648 89
imp 16649 89
all 16650
imp 16651 89
imp 16652 89
all 16653
imp 16654 89
imp 16637 16655
imp 16656 89
imp 16633 16657
imp 16658 89
imp 16632 191
imp 578 15232
imp 16661 89
imp 16662 89
imp 16638 16663
imp 16664 89
imp 16665 89
all 16666
imp 16667 89
imp 16668 89
all 16669
imp 16670 89
imp 16671 89
all 16672
imp 16673 89
imp 16674 89
all 16675
imp 16676 89
imp 16637 16677
imp 16678 89
imp 16660 16679
imp 16680 89
imp 16681 104
imp 16659 16682
all 16683
= 12578 112
imp 16685 89
all 16686
imp 16687 89
imp 16688 2157
= 113 470
imp 16690 89
all 16691
imp 16692 89
= 828 291
imp 12612 2462
imp 16695 89
imp 16696 89
imp 16694 16697
imp 16698 89
imp 16699 89
all 16700
imp 16701 89
imp 16702 89
all 16703
imp 16704 89
imp 16705 89
all 16706
imp 16707 89
imp 16708 89
all 16709
imp 16710 89
imp 16693 16711
imp 16712 89
imp 16689 16713
imp 16714 89
imp 16688 191
imp 12612 2487
imp 16717 89
imp 16718 89
imp 16694 16719
imp 16720 89
imp 16721 89
all 16722
imp 16723 89
imp 16724 89
all 16725
imp 16726 89
imp 16727 89
all 16728
imp 16729 89
imp 16730 89
all 16731
imp 16732 89
imp 16693 16733
imp 16734 89
imp 16716 16735
imp 16736 89
imp 16737 104
imp 16715 16738
all 16739
all 16740
spec 2513 17 4558
spec 16741 17 16742
spec 16684 5 16743
spec 16628 51 16744
= 7 127
imp 16746 89
all 16747
imp 16748 89
imp 16749 534
= 2163 127
imp 1954 15358
imp 16752 89
imp 16753 89
imp 16751 16754
imp 16755 89
imp 16756 89
all 16757
imp 16758 89
imp 16759 89
all 16760
imp 16761 89
imp 16762 89
all 16763
imp 16764 89
imp 16765 89
all 16766
imp 16767 89
imp 1560 16768
imp 16769 89
imp 16750 16770
imp 16771 89
subst 16772 112 17 4558 4558
mp 16573 16745 16773
spec 2540 17 4558
mp 16551 16774 16775
subst 14301 5 51 16776 14303
= 231 51
imp 2282 191
imp 2212 16779
imp 15168 191
imp 15145 16781
all 16782
spec 2400 112 4558
spec 16783 168 16784
spec 16780 1 16785
= 7 432
imp 16787 89
all 16788
imp 16789 89
subst 15324 112 17 4558 15326
spec 92 168 4558
subst 16790 17 112 16791 16792
mp 2545 16786 16793
mp 2611 16794 4558
subst 8196 1 0 16795 8198
subst 16778 0 1 16796 14704
subst 16517 51 5 16777 16797
refl 8
law 16799
subst 16516 8 51 16798 16800
imp 16790 1927
= 2218 127
imp 2254 1984
imp 16804 89
imp 16805 89
imp 1954 16806
imp 16807 89
imp 16808 89
imp 16803 16809
imp 16810 89
imp 16811 89
all 16812
imp 16813 89
imp 16814 89
all 16815
imp 16816 89
imp 16817 89
all 16818
imp 16819 89
imp 16820 89
all 16821
imp 16822 89
imp 8077 16823
imp 16824 89
imp 16802 16825
imp 16826 89
= 256 193
refl 168
law 16829
subst 16828 17 112 16791 16830
spec 2540 168 4558
subst 16827 168 256 16831 16832
subst 16515 51 8 16801 16833
mp 2670 4558 16834
intro 16835
mp 15884 16493 16836
intro 16837
dne 16838
mp 2670 4558 16839
intro 16840
= 13 0
imp 2156 191
imp 578 12615
imp 16844 89
imp 16845 89
imp 2164 16846
imp 16847 89
imp 16848 89
all 16849
imp 16850 89
imp 16851 89
all 16852
imp 16853 89
imp 16854 89
all 16855
imp 16856 89
imp 16857 89
all 16858
imp 16859 89
imp 2162 16860
imp 16861 89
imp 16843 16862
imp 16863 89
imp 16864 191
imp 2156 16865
spec 16783 17 16784
spec 16866 5 16867
mp 2405 16868 4558
mp 2483 16869 4558
subst 14301 5 0 16870 14303
= 2 0
= 113 256
imp 16873 89
all 16874
imp 16875 89
imp 1560 15896
imp 2156 16877
= 12578 5
imp 16879 89
all 16880
imp 16881 89
imp 108 16882
imp 15145 16883
all 16884
spec 125 256 4558
spec 16885 17 16886
spec 16878 168 16887
mp 2405 16888 4558
spec 102 17 4558
mp 16876 16889 16890
mp 2545 16786 16891
mp 2611 16892 4558
subst 8196 1 0 16893 8198
add0 0
law 16895
subst 16872 0 1 16894 16896
subst 16842 0 5 16871 16897
subst 16516 8 0 16898 16800
= 2284 5
imp 16900 89
all 16901
imp 16902 89
imp 16903 1067
= 8 394
imp 16905 89
all 16906
imp 16907 89
= 1069 275
imp 2325 1145
imp 16910 89
imp 16911 89
imp 16909 16912
imp 16913 89
imp 16914 89
all 16915
imp 16916 89
imp 16917 89
all 16918
imp 16919 89
imp 16920 89
all 16921
imp 16922 89
imp 16923 89
all 16924
imp 16925 89
imp 16908 16926
imp 16927 89
imp 16904 16928
imp 16929 89
imp 16903 16930
spec 1168 256 4558
spec 16931 168 16932
= 2284 6
imp 16934 89
all 16935
imp 16936 89
imp 15896 16937
spec 175 256 4558
spec 16938 17 16939
mp 2405 16940 4558
mp 2616 16933 16941
subst 16515 0 8 16899 16942
mp 2670 4558 16943
intro 16944
mp 15882 16841 16945
intro 16946
dne 16947
intro 16948
intro 16949
gen 16950
gen 16951
gen 16952
gen 16953
mp 2676 15881 16954
intro 16955
spec 1738 1 4558
imp 14765 1927
= 25 17
imp 16959 89
all 16960
imp 16961 89
= 1740 263
imp 1800 1984
imp 16964 89
imp 16965 89
imp 1101 16966
imp 16967 89
imp 16968 89
imp 16963 16969
imp 16970 89
imp 16971 89
all 16972
imp 16973 89
imp 16974 89
all 16975
imp 16976 89
imp 16977 89
all 16978
imp 16979 89
imp 16980 89
all 16981
imp 16982 89
imp 16962 16983
imp 16984 89
imp 16958 16985
imp 16986 89
* 52 51
= 16988 1
+ 5 0
= 16990 5
+ 17 0
= 16992 17
= 1979 5
imp 16994 16551
imp 2037 16995
imp 2133 16996
imp 2133 16997
imp 16993 16998
+ 112 0
= 17000 112
imp 5556 89
imp 469 17002
imp 17003 89
imp 17004 89
imp 350 17005
imp 17006 89
imp 17007 89
all 17008
imp 17009 89
imp 17010 89
all 17011
imp 17012 89
= 433 473
imp 17014 89
all 17015
imp 17016 89
+ 478 127
= 17 17018
imp 17019 89
all 17020
imp 17021 89
imp 17022 89
imp 17017 17023
imp 17024 89
imp 17025 89
imp 469 17026
imp 17027 89
imp 17028 89
imp 350 17029
imp 17030 89
imp 17031 89
all 17032
imp 17033 89
imp 17034 89
all 17035
imp 17036 89
imp 16577 1927
imp 2178 1984
imp 17039 89
imp 17040 89
imp 2435 17041
imp 17042 89
imp 17043 89
imp 16583 17044
imp 17045 89
imp 17046 89
all 17047
imp 17048 89
imp 17049 89
all 17050
imp 17051 89
imp 17052 89
all 17053
imp 17054 89
imp 17055 89
all 17056
imp 17057 89
imp 16582 17058
imp 17059 89
imp 17038 17060
imp 17061 89
imp 1980 17062
imp 2037 17063
imp 17037 17064
imp 17013 17065
imp 17001 17066
all 17067
+ 127 0
= 17069 127
imp 16632 1927
imp 15229 1984
imp 17072 89
imp 17073 89
imp 578 17074
imp 17075 89
imp 17076 89
imp 16638 17077
imp 17078 89
imp 17079 89
all 17080
imp 17081 89
imp 17082 89
all 17083
imp 17084 89
imp 17085 89
all 17086
imp 17087 89
imp 17088 89
all 17089
imp 17090 89
imp 16637 17091
imp 17092 89
imp 17071 17093
imp 17094 89
imp 1980 17095
imp 2037 17096
imp 1136 17097
imp 1954 17098
imp 17070 17099
all 17100
all 17101
= 12578 470
imp 17103 89
all 17104
imp 17105 89
imp 17106 1927
= 1809 470
imp 17108 89
all 17109
imp 17110 89
= 1814 291
imp 1884 1984
imp 17113 89
imp 17114 89
imp 12612 17115
imp 17116 89
imp 17117 89
imp 17112 17118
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
imp 17111 17132
imp 17133 89
imp 17107 17134
imp 17135 89
imp 1980 17136
imp 498 17137
imp 1800 17138
imp 1101 17139
imp 16963 17140
all 17141
all 17142
all 17143
= 1803 499
imp 17145 89
all 17146
imp 17147 89
imp 17148 320
= 2876 499
imp 17150 89
all 17151
imp 17152 89
= 2881 668
imp 2906 1890
imp 17155 89
imp 17156 89
imp 1849 17157
imp 17158 89
imp 17159 89
imp 17154 17160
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
imp 17153 17174
imp 17175 89
imp 17149 17176
imp 17177 89
imp 1802 17178
imp 498 17179
imp 2459 17180
imp 1776 17181
imp 16527 17182
all 17183
all 17184
all 17185
all 17186
= 8200 470
imp 17188 89
all 17189
imp 17190 89
imp 17191 320
= 1809 274
imp 17193 89
all 17194
imp 17195 89
= 1814 541
imp 13186 1893
imp 17198 89
imp 17199 89
imp 17197 17200
imp 17201 89
imp 17202 89
all 17203
imp 17204 89
imp 17205 89
all 17206
imp 17207 89
imp 17208 89
all 17209
imp 17210 89
imp 17211 89
all 17212
imp 17213 89
imp 17196 17214
imp 17215 89
imp 17192 17216
imp 17217 89
imp 1802 17218
imp 498 17219
imp 1800 17220
imp 2435 17221
imp 12711 17222
all 17223
all 17224
all 17225
all 17226
all 17227
spec 1925 5 4558
spec 17228 5 17229
spec 17187 51 17230
spec 17144 0 17231
spec 17102 1 17232
spec 17068 1 17233
spec 16999 51 17234
add0 5
law 17236
mp 16991 17235 17237
mp 1694 17238 4558
mp 1694 17239 4558
mp 1188 17240 4558
* 5 51
* 17242 51
= 17243 1
spec 53 1 4558
= 17243 52
refl 16988
law 17247
subst 17246 52 1 17245 17248
subst 17244 52 1 17245 17249
mp 16989 17241 17250
mp 16987 4558 17251
intro 17252
gen 17253
mp 1737 16957 17254
intro 17255
dne 17256
gen 17257
mp 2541 16956 17258
intro 17259
imp 290 89
imp 1077 17261
imp 17262 89
imp 17263 89
imp 350 17264
imp 17265 89
imp 17266 89
all 17267
imp 17268 89
imp 17269 89
all 17270
imp 17271 89
imp 17272 89
all 17273
spec 1738 127 4558
= 127 112
imp 498 89
all 17277
spec 1738 17 4558
= 263 127
= 69 193
imp 17281 89
all 17282
= 59 0
imp 17284 89
spec 198 59 4558
= 0 59
imp 1196 14953
spec 189 0 4558
spec 17288 59 17289
= 231 148
imp 17291 89
all 17292
imp 17293 89
imp 1196 17294
imp 1423 17295
spec 1203 5 4558
spec 17296 1 17297
imp 4081 89
imp 2167 17299
imp 17300 89
imp 17301 89
imp 350 17302
imp 17303 89
imp 17304 89
all 17305
imp 17306 89
imp 17307 89
all 17308
imp 17309 89
imp 17310 1196
spec 2366 470 4558
spec 17311 5 17312
mp 2459 17313 4558
mp 1192 17298 17314
imp 1108 12760
imp 17316 89
imp 17317 89
imp 350 17318
imp 17319 89
imp 17320 89
all 17321
imp 17322 89
imp 17323 89
all 17324
imp 17325 89
imp 17326 1196
spec 2366 112 4558
spec 17327 1 17328
mp 498 17329 4558
mp 1196 17315 17330
mp 1200 17290 17331
= 1 69
refl 59
law 17334
subst 17333 59 0 4558 17335
mp 17287 17332 17336
intro 17337
mp 17285 17286 17338
= 470 263
* 470 193
* 263 193
= 17341 17342
* 499 193
= 17344 17341
= 499 470
imp 17345 17346
* 274 193
= 17348 221
= 274 5
imp 17349 17350
all 17351
spec 229 470 4558
spec 17352 263 17353
spec 17347 1 17354
* 499 1
* 470 1
= 17356 17357
* 499 714
= 17359 1
* 69 470
* 263 69
* 714 499
= 17363 1
= 127 1
* 69 263
* 714 470
= 17367 1
* 17 263
* 5 17369
* 470 714
= 1 17371
= 17371 1
* 5 17
* 263 17374
* 17 112
* 470 17376
= 17377 1
* 263 17
* 5 17379
* 470 112
* 17 17381
= 17382 70
* 1 470
= 17357 17384
spec 66 263 4558
spec 17385 17 17386
refl 17380
law 17388
subst 17383 17379 17369 17387 17389
* 2682 17
* 17 470
* 17392 1
* 17 17357
= 17393 17394
* 148 1
* 112 59
= 17396 17397
all 17398
spec 86 5 4558
spec 17399 263 17400
spec 17395 17 17401
* 263 5
* 17403 17
* 13211 112
* 1 112
= 17405 17406
spec 17385 5 17386
refl 17404
law 17409
subst 17407 17403 2682 17408 17410
= 1 17405
* 13211 1
* 470 70
= 17413 17414
* 499 5
* 17416 1
* 499 59
= 17417 17418
all 17419
spec 86 263 4558
spec 17420 5 17421
spec 17415 17 17422
subst 17412 17404 17375 17423 17410
subst 17378 17404 17391 17411 17424
subst 17378 17391 17380 17402 17425
subst 17378 17380 17370 17390 17426
= 17371 17357
= 1205 17406
spec 66 17 4558
spec 17429 5 17430
refl 17362
law 17432
subst 17428 69 17374 17431 17433
subst 17373 17375 17370 17427 17434
subst 17372 17362 17370 17435 17433
* 17374 263
* 17376 1
* 17 1205
= 17438 17439
spec 17399 17 17400
spec 17440 263 17441
= 17367 17384
refl 17366
law 17444
subst 17443 69 17374 17431 17445
subst 17368 17437 17370 17442 17446
subst 17368 17370 17362 17436 17447
= 1 17367
= 12578 553
imp 17450 89
all 17451
imp 17452 89
+ 558 470
= 17 17454
imp 17455 89
all 17456
imp 17457 89
imp 17458 89
imp 17453 17459
imp 17460 89
imp 17461 89
imp 550 17462
imp 17463 89
imp 17464 89
imp 350 17465
imp 17466 89
imp 17467 89
all 17468
imp 17469 89
imp 17470 89
all 17471
imp 17472 89
= 2793 274
= 8807 274
imp 17475 89
all 17476
imp 17477 89
imp 17478 12231
= 536 291
imp 17480 89
all 17481
imp 17482 89
= 542 310
imp 614 13253
imp 17485 89
imp 17486 89
imp 12386 17487
imp 17488 89
imp 17489 89
imp 17484 17490
imp 17491 89
imp 17492 89
all 17493
imp 17494 89
imp 17495 89
all 17496
imp 17497 89
imp 17498 89
all 17499
imp 17500 89
imp 17501 89
all 17502
imp 17503 89
imp 17483 17504
imp 17505 89
imp 17479 17506
imp 17507 89
= 2805 291
imp 17509 89
all 17510
imp 17511 89
imp 17512 13121
= 3261 668
imp 17514 89
all 17515
imp 17516 89
= 3283 299
imp 3343 13128
imp 17519 89
imp 17520 89
imp 2846 17521
imp 17522 89
imp 17523 89
imp 17518 17524
imp 17525 89
imp 17526 89
all 17527
imp 17528 89
imp 17529 89
all 17530
imp 17531 89
imp 17532 89
all 17533
imp 17534 89
imp 17535 89
all 17536
imp 17537 89
imp 17517 17538
imp 17539 89
imp 17513 17540
imp 17541 89
+ 274 263
= 17543 291
= 1803 1859
imp 17545 89
all 17546
imp 17547 89
+ 1864 499
= 17 17549
imp 17550 89
all 17551
imp 17552 89
imp 17553 89
imp 17548 17554
imp 17555 89
imp 17556 89
imp 1856 17557
imp 17558 89
imp 17559 89
imp 350 17560
imp 17561 89
imp 17562 89
all 17563
imp 17564 89
imp 17565 89
all 17566
imp 17567 89
* 1205 470
= 17569 127
imp 17272 17570
imp 17473 17571
imp 17568 17572
imp 17544 17573
imp 17542 17574
= 3277 668
imp 17576 89
all 17577
imp 17578 89
imp 17579 13116
= 2796 541
imp 17581 89
all 17582
imp 17583 89
= 8614 586
* 59 541
= 17586 17
imp 17587 89
imp 498 17588
imp 17589 89
imp 17590 89
imp 9684 17591
imp 17592 89
imp 17593 89
imp 3308 17594
imp 17595 89
imp 17596 89
imp 17585 17597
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
imp 17608 89
all 17609
imp 17610 89
imp 17584 17611
imp 17612 89
imp 17580 17613
imp 17614 89
+ 291 470
= 17616 668
= 8200 1824
imp 17618 89
all 17619
imp 17620 89
+ 1829 274
= 17 17622
imp 17623 89
all 17624
imp 17625 89
imp 17626 89
imp 17621 17627
imp 17628 89
imp 17629 89
imp 1822 17630
imp 17631 89
imp 17632 89
imp 350 17633
imp 17634 89
imp 17635 89
all 17636
imp 17637 89
imp 17638 89
all 17639
imp 17640 89
imp 4336 89
imp 1748 17642
imp 17643 89
imp 17644 89
imp 350 17645
imp 17646 89
imp 17647 89
all 17648
imp 17649 89
imp 17650 89
all 17651
imp 17652 89
= 500 263
imp 17653 17654
imp 1884 17655
imp 17641 17656
imp 17617 17657
imp 17615 17658
all 17659
= 9630 541
imp 17661 89
all 17662
imp 17663 89
imp 17664 13045
= 835 310
imp 17666 89
all 17667
imp 17668 89
= 857 978
* 59 310
= 17671 17
imp 17672 89
imp 498 17673
imp 17674 89
imp 17675 89
imp 917 17676
imp 17677 89
imp 17678 89
imp 9660 17679
imp 17680 89
imp 17681 89
imp 17670 17682
imp 17683 89
imp 17684 89
all 17685
imp 17686 89
imp 17687 89
all 17688
imp 17689 89
imp 17690 89
all 17691
imp 17692 89
imp 17693 89
all 17694
imp 17695 89
imp 17669 17696
imp 17697 89
imp 17665 17698
imp 17699 89
+ 668 499
= 17701 541
imp 17310 1886
imp 2906 17703
imp 13186 17704
imp 17702 17705
imp 17700 17706
all 17707
all 17708
= 851 310
imp 17710 89
all 17711
imp 17712 89
= 291 0
imp 17713 17714
= 8987 299
imp 17716 89
all 17717
imp 17718 89
= 8409 333
* 59 299
= 17721 17
imp 17722 89
imp 498 17723
imp 17724 89
imp 17725 89
imp 9067 17726
imp 17727 89
imp 17728 89
imp 882 17729
imp 17730 89
imp 17731 89
imp 17720 17732
imp 17733 89
imp 17734 89
all 17735
imp 17736 89
imp 17737 89
all 17738
imp 17739 89
imp 17740 89
all 17741
imp 17742 89
imp 17743 89
all 17744
imp 17745 89
imp 17719 17746
imp 17747 89
imp 17715 17748
imp 17749 89
imp 498 13249
imp 614 17751
imp 12386 17752
imp 17484 17753
imp 17750 17754
all 17755
all 17756
all 17757
= 9003 299
imp 17759 89
all 17760
imp 17761 89
imp 17762 320
= 304 586
imp 17764 89
all 17765
imp 17766 89
= 334 312
imp 462 1890
imp 17769 89
imp 17770 89
imp 9033 17771
imp 17772 89
imp 17773 89
imp 17768 17774
imp 17775 89
imp 17776 89
all 17777
imp 17778 89
imp 17779 89
all 17780
imp 17781 89
imp 17782 89
all 17783
imp 17784 89
imp 17785 89
all 17786
imp 17787 89
imp 17767 17788
imp 17789 89
imp 17763 17790
imp 17791 89
imp 3343 2139
imp 2846 17793
imp 17518 17794
imp 17792 17795
all 17796
all 17797
all 17798
all 17799
= 3514 470
imp 17801 89
all 17802
imp 17803 89
imp 17804 320
= 1809 978
imp 17806 89
all 17807
imp 17808 89
= 1814 305
imp 3556 1893
imp 17811 89
imp 17812 89
imp 17810 17813
imp 17814 89
imp 17815 89
all 17816
imp 17817 89
imp 17818 89
all 17819
imp 17820 89
imp 17821 89
all 17822
imp 17823 89
imp 17824 89
all 17825
imp 17826 89
imp 17809 17827
imp 17828 89
imp 17805 17829
imp 17830 89
= 1740 586
imp 3308 2140
imp 17832 17833
imp 17831 17834
all 17835
all 17836
all 17837
all 17838
all 17839
spec 2149 274 4558
spec 17840 499 17841
spec 17800 263 17842
spec 17758 127 17843
spec 17709 112 17844
spec 17660 17 17845
spec 17575 5 17846
mp 17508 17847 4558
mp 17474 17848 4558
mp 17473 17849 4558
mp 2435 17850 4558
mp 1136 17851 4558
subst 17449 17366 112 17852 17445
subst 17365 17366 17362 17448 17853
imp 17478 13121
imp 614 13128
imp 17856 89
imp 17857 89
imp 12386 17858
imp 17859 89
imp 17860 89
imp 17484 17861
imp 17862 89
imp 17863 89
all 17864
imp 17865 89
imp 17866 89
all 17867
imp 17868 89
imp 17869 89
all 17870
imp 17871 89
imp 17872 89
all 17873
imp 17874 89
imp 17483 17875
imp 17876 89
imp 17855 17877
imp 17878 89
imp 17512 13116
imp 3343 17591
imp 17881 89
imp 17882 89
imp 2846 17883
imp 17884 89
imp 17885 89
imp 17518 17886
imp 17887 89
imp 17888 89
all 17889
imp 17890 89
imp 17891 89
all 17892
imp 17893 89
imp 17894 89
all 17895
imp 17896 89
imp 17897 89
all 17898
imp 17899 89
imp 17517 17900
imp 17901 89
imp 17880 17902
imp 17903 89
* 1205 499
= 17905 127
imp 17272 17906
imp 17473 17907
imp 17568 17908
imp 17544 17909
imp 17904 17910
imp 17579 13045
imp 9684 17676
imp 17913 89
imp 17914 89
imp 3308 17915
imp 17916 89
imp 17917 89
imp 17585 17918
imp 17919 89
imp 17920 89
all 17921
imp 17922 89
imp 17923 89
all 17924
imp 17925 89
imp 17926 89
all 17927
imp 17928 89
imp 17929 89
all 17930
imp 17931 89
imp 17584 17932
imp 17933 89
imp 17912 17934
imp 17935 89
= 1885 263
imp 17653 17937
imp 1884 17938
imp 17641 17939
imp 17617 17940
imp 17936 17941
all 17942
imp 17664 17714
imp 917 17726
imp 17945 89
imp 17946 89
imp 9660 17947
imp 17948 89
imp 17949 89
imp 17670 17950
imp 17951 89
imp 17952 89
all 17953
imp 17954 89
imp 17955 89
all 17956
imp 17957 89
imp 17958 89
all 17959
imp 17960 89
imp 17961 89
all 17962
imp 17963 89
imp 17669 17964
imp 17965 89
imp 17944 17966
imp 17967 89
imp 17310 13249
imp 2906 17969
imp 13186 17970
imp 17702 17971
imp 17968 17972
all 17973
all 17974
= 668 0
imp 17713 17976
* 59 586
= 17978 17
imp 17979 89
imp 498 17980
imp 17981 89
imp 17982 89
imp 9067 17983
imp 17984 89
imp 17985 89
imp 882 17986
imp 17987 89
imp 17988 89
imp 17720 17989
imp 17990 89
imp 17991 89
all 17992
imp 17993 89
imp 17994 89
all 17995
imp 17996 89
imp 17997 89
all 17998
imp 17999 89
imp 18000 89
all 18001
imp 18002 89
imp 17719 18003
imp 18004 89
imp 17977 18005
imp 18006 89
imp 498 13124
imp 614 18008
imp 12386 18009
imp 17484 18010
imp 18007 18011
all 18012
all 18013
all 18014
spec 17800 470 17842
spec 18015 127 18016
spec 17975 112 18017
spec 17943 17 18018
spec 17911 5 18019
mp 17879 18020 4558
mp 17474 18021 4558
mp 17473 18022 4558
mp 2435 18023 4558
mp 1136 18024 4558
subst 17364 112 17362 17854 18025
* 5 17392
= 1 17363
* 17374 470
spec 17440 470 17441
* 1 499
= 17363 18031
refl 17361
law 18033
subst 18032 69 17374 17431 18034
subst 17364 18029 18027 18030 18035
subst 18028 17361 18027 18036 18034
* 470 17374
* 499 17376
= 18039 1
* 5 13211
* 499 112
* 17 18042
= 18043 70
= 17356 18031
spec 66 470 4558
spec 18045 17 18046
refl 18041
law 18048
subst 18044 13211 17392 18047 18049
* 13548 17
* 17 499
* 18052 1
* 17 17356
= 18053 18054
spec 17399 470 17400
spec 18055 17 18056
* 470 5
* 18058 17
* 499 17
* 18060 112
= 18061 17406
spec 18045 5 18046
refl 18059
law 18064
subst 18062 18058 13548 18063 18065
= 1 18061
* 18060 1
* 499 70
= 18068 18069
* 274 5
* 18071 1
* 274 59
= 18072 18073
all 18074
spec 86 470 4558
spec 18075 5 18076
spec 18070 17 18077
subst 18067 18059 18038 18078 18065
subst 18040 18059 18051 18066 18079
subst 18040 18051 18041 18057 18080
subst 18040 18041 18027 18050 18081
= 17359 17356
* 470 69
refl 18084
law 18085
subst 18083 69 17374 17431 18086
subst 17360 18038 18027 18082 18087
subst 17360 18027 17361 18037 18088
subst 17360 17361 17362 18026 18089
subst 17358 69 193 4558 18090
mp 17343 17355 18091
mp 17340 4558 18092
intro 18093
gen 18094
mp 17283 17339 18095
intro 18096
dne 18097
mp 17280 4558 18098
intro 18099
gen 18100
mp 17278 17279 18101
intro 18102
dne 18103
mp 17276 4558 18104
intro 18105
gen 18106
mp 17274 17275 18107
intro 18108
dne 18109
mp 15883 4558 18110
intro 18111
gen 18112
mp 17274 17275 18113
intro 18114
dne 18115
mp 37 4558 18116
intro 18117
gen 18118
mp 2409 15904 18119
intro 18120
dne 18121
mp 104 4558 18122
intro 18123
spec 16866 1 16867
mp 2405 18125 4558
mp 2508 18126 4558
subst 8196 1 0 18127 8198
subst 14263 0 1 18128 16870
mp 104 4558 18129
intro 18130
mp 15882 18124 18131
intro 18132
dne 18133
intro 18134
intro 18135
gen 18136
gen 18137
gen 18138
gen 18139
mp 2514 17260 18140
intro 18141
mp 2372 4558 4558
intro 18143
intro 18144
mp 2395 4558 18145
intro 18146
dne 18147
mp 2371 18148 4558
intro 18149
intro 18150
gen 18151
gen 18152
gen 18153
mp 2401 18142 18154
intro 18155
imp 2064 1196
all 18157
imp 2366 18158
all 18159
imp 2037 1196
all 18161
ind 2366
spec 2039 1 4558
mp 2037 18164 4558
subst 8196 1 51 18165 8198
spec 235 0 4558
subst 1196 51 1 18166 18167
intro 18168
gen 18169
mp 18162 18163 18170
imp 13590 390
all 18172
all 18173
imp 18174 13610
imp 18175 89
imp 18176 89
imp 350 18177
imp 18178 89
imp 18179 89
all 18180
imp 18181 89
imp 18182 89
all 18183
imp 18184 89
= 5 1254
imp 18186 89
imp 498 18187
imp 18188 89
imp 18189 89
all 18190
imp 18191 89
imp 18185 18192
spec 2108 5 4558
spec 18193 1 18194
mp 2064 18195 4558
subst 14301 5 2099 4558 14303
= 231 256
imp 18198 89
all 18199
imp 18200 89
= 231 432
imp 18202 89
all 18203
imp 18204 89
= 231 1493
imp 18206 89
all 18207
imp 18208 89
imp 1196 18209
imp 18205 18210
spec 1203 168 4558
spec 18211 1 18212
spec 235 17 4558
mp 18201 18213 18214
imp 498 1196
spec 18216 1 4558
mp 2098 18217 4558
mp 1196 18215 18218
subst 1196 2099 5 18197 18219
intro 18220
mp 2100 4558 4558
intro 18222
intro 18223
mp 2102 4558 18224
intro 18225
dne 18226
mp 2100 18221 18227
intro 18228
mp 2098 4558 4558
intro 18230
intro 18231
mp 2102 4558 18232
intro 18233
dne 18234
mp 2098 18229 18235
intro 18236
mp 2103 18237 4558
mp 1192 4558 18238
intro 18239
gen 18240
mp 2105 18196 18241
intro 18242
dne 18243
intro 18244
gen 18245
intro 18246
gen 18247
mp 18160 18171 18248
mp 2367 18156 18249
intro 18250
imp 16051 15287
imp 15517 15299
imp 18253 89
imp 18254 89
imp 15218 18255
imp 18256 89
imp 18257 89
imp 16058 18258
imp 18259 89
imp 18260 89
all 18261
imp 18262 89
imp 18263 89
all 18264
imp 18265 89
imp 18266 89
all 18267
imp 18268 89
imp 18269 89
all 18270
imp 18271 89
imp 16057 18272
imp 18273 89
imp 18252 18274
imp 18275 89
= 2782 0
imp 16177 18277
* 59 7314
= 18279 17
imp 18280 89
imp 498 18281
imp 18282 89
imp 18283 89
imp 16149 18284
imp 18285 89
imp 18286 89
imp 15587 18287
imp 18288 89
imp 18289 89
imp 16183 18290
imp 18291 89
imp 18292 89
all 18293
imp 18294 89
imp 18295 89
all 18296
imp 18297 89
imp 18298 89
all 18299
imp 18300 89
imp 18301 89
all 18302
imp 18303 89
imp 16182 18304
imp 18305 89
imp 18278 18306
imp 18307 89
imp 16306 14926
* 59 7347
= 18310 17
imp 18311 89
imp 498 18312
imp 18313 89
imp 18314 89
imp 16278 18315
imp 18316 89
imp 18317 89
imp 15722 18318
imp 18319 89
imp 18320 89
imp 16312 18321
imp 18322 89
imp 18323 89
all 18324
imp 18325 89
imp 18326 89
all 18327
imp 18328 89
imp 18329 89
all 18330
imp 18331 89
imp 18332 89
all 18333
imp 18334 89
imp 16311 18335
imp 18336 89
imp 18309 18337
imp 18338 89
* 394 1
* 472 18340
* 18341 1069
* 1109 17
= 18342 18343
+ 14321 1
= 18345 7257
imp 18346 89
all 18347
imp 18348 89
+ 7262 14320
= 17 18350
imp 18351 89
all 18352
imp 18353 89
imp 18354 89
imp 18349 18355
imp 18356 89
imp 18357 89
imp 15789 18358
imp 18359 89
imp 18360 89
imp 350 18361
imp 18362 89
imp 18363 89
all 18364
imp 18365 89
imp 18366 89
all 18367
imp 18368 89
+ 14348 1
= 18370 2562
imp 18371 89
all 18372
imp 18373 89
+ 2567 14347
= 17 18375
imp 18376 89
all 18377
imp 18378 89
imp 18379 89
imp 18374 18380
imp 18381 89
imp 18382 89
imp 2559 18383
imp 18384 89
imp 18385 89
imp 350 18386
imp 18387 89
imp 18388 89
all 18389
imp 18390 89
imp 18391 89
all 18392
imp 18393 89
+ 14378 1
= 18395 2229
imp 18396 89
all 18397
imp 18398 89
+ 2234 14377
= 17 18400
imp 18401 89
all 18402
imp 18403 89
imp 18404 89
imp 18399 18405
imp 18406 89
imp 18407 89
imp 2226 18408
imp 18409 89
imp 18410 89
imp 350 18411
imp 18412 89
imp 18413 89
all 18414
imp 18415 89
imp 18416 89
all 18417
imp 18418 89
+ 471 394
= 18420 1109
+ 1109 471
= 18422 275
* 551 470
s 18424
+ 18425 1
= 18426 2300
imp 18427 89
all 18428
imp 18429 89
+ 2305 18424
= 17 18431
imp 18432 89
all 18433
imp 18434 89
imp 18435 89
imp 18430 18436
imp 18437 89
imp 18438 89
imp 2297 18439
imp 18440 89
imp 18441 89
imp 350 18442
imp 18443 89
imp 18444 89
all 18445
imp 18446 89
imp 18447 89
all 18448
imp 18449 89
= 273 2562
imp 18451 89
all 18452
imp 18453 89
+ 2567 112
= 17 18455
imp 18456 89
all 18457
imp 18458 89
imp 18459 89
imp 18454 18460
imp 18461 89
imp 18462 89
imp 2559 18463
imp 18464 89
imp 18465 89
imp 350 18466
imp 18467 89
imp 18468 89
all 18469
imp 18470 89
imp 18471 89
all 18472
imp 18473 89
* 18343 1
* 18475 2326
= 18476 14320
= 16405 275
imp 18478 89
all 18479
imp 18480 89
= 2326 0
imp 18481 18482
= 8200 1749
imp 18484 89
all 18485
imp 18486 89
+ 551 112
= 18488 1857
= 433 15697
imp 18490 89
all 18491
imp 18492 89
+ 15702 127
= 17 18494
imp 18495 89
all 18496
imp 18497 89
imp 18498 89
imp 18493 18499
imp 18500 89
imp 18501 89
imp 15694 18502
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
* 59 12143
= 18514 17
imp 18515 89
imp 498 18516
imp 18517 89
imp 18518 89
imp 18513 18519
imp 18520 89
imp 18521 89
imp 16450 18522
imp 18523 89
imp 18524 89
imp 18489 18525
imp 18526 89
imp 18527 89
all 18528
imp 18529 89
imp 18530 89
all 18531
imp 18532 89
imp 18533 89
all 18534
imp 18535 89
imp 18536 89
all 18537
imp 18538 89
imp 18487 18539
imp 18540 89
imp 18483 18541
imp 18542 89
imp 18477 18543
imp 18474 18544
imp 18419 18545
imp 18450 18546
imp 18423 18547
+ 275 1109
= 18549 1749
* 1857 499
s 18551
+ 18552 1
= 18553 15193
imp 18554 89
all 18555
imp 18556 89
+ 15198 18551
= 17 18558
imp 18559 89
all 18560
imp 18561 89
imp 18562 89
imp 18557 18563
imp 18564 89
imp 18565 89
imp 15190 18566
imp 18567 89
imp 18568 89
imp 350 18569
imp 18570 89
imp 18571 89
all 18572
imp 18573 89
imp 18574 89
all 18575
imp 18576 89
= 273 2229
imp 18578 89
all 18579
imp 18580 89
+ 2234 112
= 17 18582
imp 18583 89
all 18584
imp 18585 89
imp 18586 89
imp 18581 18587
imp 18588 89
imp 18589 89
imp 2226 18590
imp 18591 89
imp 18592 89
imp 350 18593
imp 18594 89
imp 18595 89
all 18596
imp 18597 89
imp 18598 89
all 18599
imp 18600 89
= 15294 14347
+ 2227 1
= 18603 1749
imp 18604 89
all 18605
imp 18606 89
= 7200 0
imp 18607 18608
= 8807 669
imp 18610 89
all 18611
imp 18612 89
+ 1857 112
= 18614 697
= 169 325
imp 18616 89
all 18617
imp 18618 89
imp 18619 390
all 18620
all 18621
s 2819
* 18623 5
s 18624
= 395 18625
imp 18626 89
all 18627
imp 18628 89
* 1 18625
+ 18630 263
= 17 18631
imp 18632 89
all 18633
imp 18634 89
imp 18635 89
imp 18629 18636
imp 18637 89
imp 18638 89
imp 18622 18639
imp 18640 89
imp 18641 89
imp 350 18642
imp 18643 89
imp 18644 89
all 18645
imp 18646 89
imp 18647 89
all 18648
imp 18649 89
= 433 16425
imp 18651 89
all 18652
imp 18653 89
+ 16430 127
= 17 18655
imp 18656 89
all 18657
imp 18658 89
imp 18659 89
imp 18654 18660
imp 18661 89
imp 18662 89
imp 16422 18663
imp 18664 89
imp 18665 89
imp 350 18666
imp 18667 89
imp 18668 89
all 18669
imp 18670 89
imp 18671 89
all 18672
imp 18673 89
* 59 11951
= 18675 17
imp 18676 89
imp 498 18677
imp 18678 89
imp 18679 89
imp 18674 18680
imp 18681 89
imp 18682 89
imp 18650 18683
imp 18684 89
imp 18685 89
imp 18615 18686
imp 18687 89
imp 18688 89
all 18689
imp 18690 89
imp 18691 89
all 18692
imp 18693 89
imp 18694 89
all 18695
imp 18696 89
imp 18697 89
all 18698
imp 18699 89
imp 18613 18700
imp 18701 89
imp 18609 18702
imp 18703 89
imp 18602 18704
imp 18601 18705
imp 15517 18706
imp 18577 18707
imp 18550 18708
all 18709
+ 1749 275
= 18711 669
= 273 2300
imp 18713 89
all 18714
imp 18715 89
+ 2305 112
= 17 18717
imp 18718 89
all 18719
imp 18720 89
imp 18721 89
imp 18716 18722
imp 18723 89
imp 18724 89
imp 2297 18725
imp 18726 89
imp 18727 89
imp 350 18728
imp 18729 89
imp 18730 89
all 18731
imp 18732 89
imp 18733 89
all 18734
imp 18735 89
+ 2298 1
= 18737 669
imp 18738 89
all 18739
imp 18740 89
= 7314 0
imp 18741 18742
= 2805 551
imp 18744 89
all 18745
imp 18746 89
+ 697 112
= 18748 587
= 169 435
imp 18750 89
all 18751
imp 18752 89
imp 18753 390
all 18754
all 18755
s 890
* 18757 5
s 18758
= 395 18759
imp 18760 89
all 18761
imp 18762 89
* 1 18759
+ 18764 263
= 17 18765
imp 18766 89
all 18767
imp 18768 89
imp 18769 89
imp 18763 18770
imp 18771 89
imp 18772 89
imp 18756 18773
imp 18774 89
imp 18775 89
imp 350 18776
imp 18777 89
imp 18778 89
all 18779
imp 18780 89
imp 18781 89
all 18782
imp 18783 89
= 433 18625
imp 18785 89
all 18786
imp 18787 89
+ 18630 127
= 17 18789
imp 18790 89
all 18791
imp 18792 89
imp 18793 89
imp 18788 18794
imp 18795 89
imp 18796 89
imp 18622 18797
imp 18798 89
imp 18799 89
imp 350 18800
imp 18801 89
imp 18802 89
all 18803
imp 18804 89
imp 18805 89
all 18806
imp 18807 89
* 59 12046
= 18809 17
imp 18810 89
imp 498 18811
imp 18812 89
imp 18813 89
imp 18808 18814
imp 18815 89
imp 18816 89
imp 18784 18817
imp 18818 89
imp 18819 89
imp 18749 18820
imp 18821 89
imp 18822 89
all 18823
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
imp 18747 18834
imp 18835 89
imp 18743 18836
imp 18837 89
imp 18280 18838
imp 18736 18839
imp 16149 18840
imp 15587 18841
imp 18712 18842
all 18843
all 18844
+ 15191 1
= 18846 551
imp 18847 89
all 18848
imp 18849 89
= 7347 0
imp 18850 18851
= 3277 1857
imp 18853 89
all 18854
imp 18855 89
+ 587 112
= 18857 3316
= 169 3098
imp 18859 89
all 18860
imp 18861 89
imp 18862 390
all 18863
all 18864
s 325
* 18866 5
s 18867
= 395 18868
imp 18869 89
all 18870
imp 18871 89
* 1 18868
+ 18873 263
= 17 18874
imp 18875 89
all 18876
imp 18877 89
imp 18878 89
imp 18872 18879
imp 18880 89
imp 18881 89
imp 18865 18882
imp 18883 89
imp 18884 89
imp 350 18885
imp 18886 89
imp 18887 89
all 18888
imp 18889 89
imp 18890 89
all 18891
imp 18892 89
= 433 18759
imp 18894 89
all 18895
imp 18896 89
+ 18764 127
= 17 18898
imp 18899 89
all 18900
imp 18901 89
imp 18902 89
imp 18897 18903
imp 18904 89
imp 18905 89
imp 18756 18906
imp 18907 89
imp 18908 89
imp 350 18909
imp 18910 89
imp 18911 89
all 18912
imp 18913 89
imp 18914 89
all 18915
imp 18916 89
+ 310 541
* 59 18918
= 18919 17
imp 18920 89
imp 498 18921
imp 18922 89
imp 18923 89
imp 18917 18924
imp 18925 89
imp 18926 89
imp 18893 18927
imp 18928 89
imp 18929 89
imp 18858 18930
imp 18931 89
imp 18932 89
all 18933
imp 18934 89
imp 18935 89
all 18936
imp 18937 89
imp 18938 89
all 18939
imp 18940 89
imp 18941 89
all 18942
imp 18943 89
imp 18856 18944
imp 18945 89
imp 18852 18946
imp 18947 89
imp 18311 18948
imp 498 18949
imp 16278 18950
imp 15722 18951
imp 16312 18952
all 18953
all 18954
all 18955
+ 15560 1
= 18957 1857
imp 18958 89
all 18959
imp 18960 89
imp 18961 320
= 9630 697
imp 18963 89
all 18964
imp 18965 89
+ 3316 112
= 18967 2819
= 169 3529
imp 18969 89
all 18970
imp 18971 89
imp 18972 390
all 18973
all 18974
s 435
* 18976 5
s 18977
= 395 18978
imp 18979 89
all 18980
imp 18981 89
* 1 18978
+ 18983 263
= 17 18984
imp 18985 89
all 18986
imp 18987 89
imp 18988 89
imp 18982 18989
imp 18990 89
imp 18991 89
imp 18975 18992
imp 18993 89
imp 18994 89
imp 350 18995
imp 18996 89
imp 18997 89
all 18998
imp 18999 89
imp 19000 89
all 19001
imp 19002 89
= 433 18868
imp 19004 89
all 19005
imp 19006 89
+ 18873 127
= 17 19008
imp 19009 89
all 19010
imp 19011 89
imp 19012 89
imp 19007 19013
imp 19014 89
imp 19015 89
imp 18865 19016
imp 19017 89
imp 19018 89
imp 350 19019
imp 19020 89
imp 19021 89
all 19022
imp 19023 89
imp 19024 89
all 19025
imp 19026 89
imp 19027 1890
imp 19028 89
imp 19029 89
imp 19003 19030
imp 19031 89
imp 19032 89
imp 18968 19033
imp 19034 89
imp 19035 89
all 19036
imp 19037 89
imp 19038 89
all 19039
imp 19040 89
imp 19041 89
all 19042
imp 19043 89
imp 19044 89
all 19045
imp 19046 89
imp 18966 19047
imp 19048 89
imp 18962 19049
imp 19050 89
imp 1802 19051
imp 498 19052
imp 18513 19053
imp 16450 19054
imp 18489 19055
all 19056
all 19057
all 19058
all 19059
= 1740 697
+ 15695 1
= 19062 470
imp 19063 89
all 19064
imp 19065 89
imp 19066 320
= 1809 587
imp 19068 89
all 19069
imp 19070 89
= 1814 890
= 169 3063
imp 19073 89
all 19074
imp 19075 89
imp 19076 390
all 19077
all 19078
s 3098
* 19080 5
s 19081
= 395 19082
imp 19083 89
all 19084
imp 19085 89
* 1 19082
+ 19087 263
= 17 19088
imp 19089 89
all 19090
imp 19091 89
imp 19092 89
imp 19086 19093
imp 19094 89
imp 19095 89
imp 19079 19096
imp 19097 89
imp 19098 89
imp 350 19099
imp 19100 89
imp 19101 89
all 19102
imp 19103 89
imp 19104 89
all 19105
imp 19106 89
imp 19107 1893
imp 19108 89
imp 19109 89
imp 19072 19110
imp 19111 89
imp 19112 89
all 19113
imp 19114 89
imp 19115 89
all 19116
imp 19117 89
imp 19118 89
all 19119
imp 19120 89
imp 19121 89
all 19122
imp 19123 89
imp 19071 19124
imp 19125 89
imp 19067 19126
imp 19127 89
imp 1802 19128
imp 498 19129
imp 1800 19130
imp 18650 19131
imp 19061 19132
all 19133
all 19134
all 19135
all 19136
all 19137
spec 1925 1109 4558
spec 19138 471 19139
spec 19060 1069 19140
spec 18956 394 19141
spec 18845 18343 19142
spec 18710 472 19143
spec 18548 18340 19144
= 18422 1
+ 471 263
s 19147
+ 1109 470
s 19149
= 19150 193
refl 19148
law 19152
subst 19151 19147 499 4558 19153
+ 263 470
+ 51 19155
+ 51 19156
= 1 19150
= 19150 1
+ 19156 51
+ 470 499
+ 51 19161
+ 19162 51
= 19163 1
+ 19155 51
+ 51 19165
+ 19161 51
+ 51 19167
= 19168 231
= 19167 1
+ 51 470
+ 263 19171
+ 470 231
+ 51 1809
= 19173 19174
+ 499 8
+ 5 2876
= 19176 19177
all 19178
spec 34 263 4558
spec 19179 51 19180
spec 19175 470 19181
+ 470 51
+ 263 19183
+ 499 51
+ 470 19185
= 19186 1809
+ 1 499
= 2876 19188
spec 15 470 4558
spec 19189 51 19190
refl 19184
law 19192
subst 19187 19183 19171 19191 19193
+ 19161 1
+ 470 2876
= 19195 19196
+ 499 5
+ 19198 1
= 19199 19176
all 19200
spec 23 263 4558
spec 19201 470 19202
spec 19197 51 19203
subst 19170 19184 19172 19194 19204
subst 19170 19172 19156 19182 19205
refl 19166
law 19207
subst 19169 19165 19156 19206 19208
+ 19162 1
+ 51 19195
= 19210 19211
+ 51 5
+ 19213 1
+ 51 8
= 19214 19215
all 19216
spec 23 51 4558
spec 19217 19155 19218
spec 19212 51 19219
subst 19164 19166 19157 19209 19220
s 19156
= 1 19163
+ 19156 0
s 19224
+ 19162 0
s 19226
= 19227 193
add0 19156
law 19229
refl 19225
law 19231
subst 19228 19224 19156 19230 19232
addS 19156 0
law 19234
subst 19164 19225 19222 19233 19235
refl 19160
law 19237
subst 19223 19160 19222 19236 19238
= 19149 1
+ 19171 263
+ 51 499
+ 19242 470
= 19243 1
+ 51 7200
+ 51 7314
= 19246 231
spec 19189 263 19190
refl 19245
law 19249
subst 19247 7200 19155 19248 19250
+ 19242 1
+ 51 2876
= 19252 19253
spec 19217 470 19218
spec 19254 263 19255
subst 19244 19245 19156 19251 19256
+ 1 470
= 19149 19258
= 1109 1
= 1 19185
= 19185 1
+ 470 0
s 19263
+ 499 0
s 19265
= 19266 193
add0 470
law 19268
refl 19264
law 19270
subst 19267 19263 470 19269 19271
addS 470 0
law 19273
subst 19262 19264 471 19272 19274
refl 19183
law 19276
subst 19261 19183 471 19275 19277
subst 19260 19183 19171 19191 19278
refl 19147
law 19280
subst 19259 471 19171 19279 19281
subst 19240 19241 19156 19257 19282
subst 19151 19147 19156 19283 19153
subst 19159 19222 19160 19239 19284
subst 19159 19160 19157 19221 19285
subst 19158 19148 19157 19286 19153
+ 51 263
+ 19171 19288
+ 19242 19171
= 19290 1
+ 470 19288
+ 51 19292
+ 499 19171
+ 51 19294
= 19295 231
= 19294 1
+ 499 231
= 19298 19253
+ 274 8
+ 5 536
= 19300 19301
all 19302
spec 34 470 4558
spec 19303 51 19304
spec 19299 263 19305
subst 19297 19245 19156 19251 19306
refl 19293
law 19308
subst 19296 19292 19156 19307 19309
spec 19254 19288 19255
subst 19291 19293 19157 19310 19311
+ 19171 394
+ 19242 471
= 19314 19252
= 471 1
+ 263 51
= 1809 19258
spec 15 263 4558
spec 19318 51 19319
= 1 19183
= 19183 1
+ 263 0
s 19323
= 19264 193
add0 263
law 19326
refl 19324
law 19328
subst 19325 19323 263 19327 19329
addS 263 0
law 19331
subst 19322 19324 394 19330 19332
refl 19317
law 19334
subst 19321 19317 394 19333 19335
subst 19316 19317 19288 19320 19336
refl 19313
law 19338
subst 19315 394 19288 19337 19339
+ 1 471
= 18422 19341
refl 18420
law 19343
subst 19342 471 19171 19279 19344
subst 19146 19313 19289 19340 19345
subst 19146 19289 19157 19312 19346
subst 19146 19157 19148 19287 19347
subst 19146 19148 1109 19154 19348
mp 18421 19145 19349
imp 3703 89
imp 550 19351
imp 19352 89
imp 19353 89
imp 350 19354
imp 19355 89
imp 19356 89
all 19357
imp 19358 89
imp 19359 89
all 19360
imp 19361 89
* 551 112
s 19363
+ 19364 1
= 19365 2300
imp 19366 89
all 19367
imp 19368 89
+ 2305 19363
= 17 19370
imp 19371 89
all 19372
imp 19373 89
imp 19374 89
imp 19369 19375
imp 19376 89
imp 19377 89
imp 2297 19378
imp 19379 89
imp 19380 89
imp 350 19381
imp 19382 89
imp 19383 89
all 19384
imp 19385 89
imp 19386 89
all 19387
imp 19388 89
imp 19362 19389
spec 1734 499 4558
spec 19390 17 19391
mp 2435 19392 4558
mp 18419 19350 19393
* 669 112
s 19395
+ 19396 1
= 19397 2229
imp 19398 89
all 19399
imp 19400 89
+ 2234 19395
= 17 19402
imp 19403 89
all 19404
imp 19405 89
imp 19406 89
imp 19401 19407
imp 19408 89
imp 19409 89
imp 2226 19410
imp 19411 89
imp 19412 89
imp 350 19413
imp 19414 89
imp 19415 89
all 19416
imp 19417 89
imp 19418 89
all 19419
imp 19420 89
imp 17310 19421
spec 1734 470 4558
spec 19422 5 19423
mp 2459 19424 4558
mp 18394 19394 19425
+ 8202 1
= 19427 2562
imp 19428 89
all 19429
imp 19430 89
+ 2567 8201
= 17 19432
imp 19433 89
all 19434
imp 19435 89
imp 19436 89
imp 19431 19437
imp 19438 89
imp 19439 89
imp 2559 19440
imp 19441 89
imp 19442 89
imp 350 19443
imp 19444 89
imp 19445 89
all 19446
imp 19447 89
imp 19448 89
all 19449
imp 19450 89
imp 17653 19451
spec 1734 263 4558
spec 19452 1 19453
mp 17272 19454 4558
mp 18369 19426 19455
* 18343 472
* 19457 2326
= 19458 1
* 5 18340
* 19460 127
* 471 19461
* 472 1
* 19463 112
* 394 19464
+ 19462 19465
* 17 472
* 19467 263
* 1109 19468
* 18343 5
* 19470 127
* 471 19471
+ 19469 19472
= 19473 1
* 471 17
* 394 17
+ 19475 19476
* 1109 112
* 471 112
+ 19478 19479
* 193 112
= 19480 19481
= 1 274
= 1 19149
subst 19484 19147 499 4558 19281
refl 499
law 19486
subst 19483 499 19147 19485 19487
= 19480 1
+ 17369 17392
+ 17 19490
+ 17 19491
* 19148 17
* 19150 112
= 1 19494
= 19494 1
* 19157 17
+ 51 19162
* 19498 112
= 19499 1
* 19156 17
+ 7512 19501
* 19162 112
+ 7474 19503
= 19504 1
+ 17 19501
+ 112 19503
= 19507 113
= 19503 1
* 19155 17
+ 7512 19510
* 19161 112
+ 7474 19512
= 19513 1
+ 17 19510
+ 112 19512
= 19516 113
= 19512 1
+ 17379 13211
+ 17381 18042
= 19520 1
+ 17369 13211
+ 13641 18042
+ 13641 1
= 19523 19524
refl 19522
law 19526
subst 19525 13211 17392 18047 19527
+ 1 18042
= 19520 19529
refl 19519
law 19531
subst 19530 17379 17369 17387 19532
subst 19521 19522 19490 19528 19533
* 19161 1
+ 17357 17356
= 19535 19536
* 19198 1
+ 17356 59
= 19538 19539
all 19540
spec 80 263 4558
spec 19541 470 19542
spec 19537 17 19543
subst 19518 19519 19490 19534 19544
refl 19515
law 19546
subst 19517 19510 19490 19545 19547
+ 1 19512
= 19513 19549
spec 56 17 4558
refl 19511
law 19552
subst 19550 7512 17 19551 19553
subst 19514 19515 19491 19548 19554
* 19162 1
+ 55 19535
= 19556 19557
* 19213 1
+ 55 59
= 19559 19560
all 19561
spec 80 51 4558
spec 19562 19155 19563
spec 19558 17 19564
subst 19509 19511 19491 19555 19565
refl 19506
law 19567
subst 19508 19501 19491 19566 19568
+ 1 19503
= 19504 19570
refl 19502
law 19572
subst 19571 7512 17 19551 19573
subst 19505 19506 19492 19569 19574
* 19498 1
+ 55 19556
= 19576 19577
spec 19562 19156 19563
spec 19578 17 19579
subst 19500 19502 19492 19575 19580
= 19494 17406
refl 19493
law 19583
subst 19582 19148 19157 19286 19584
subst 19496 19497 19492 19581 19585
subst 19495 19493 19492 19586 19584
+ 17 17392
+ 17 17369
+ 19588 19589
+ 112 13702
+ 112 13641
+ 19591 19592
= 19593 1
+ 17392 19589
+ 17 19595
+ 13702 19592
+ 112 19597
= 19598 113
= 19597 1
+ 17392 17369
+ 17 19601
+ 13702 13641
+ 112 19603
= 19604 113
+ 13702 1
+ 1 13702
= 19606 19607
spec 15 17392 4558
spec 19608 17369 19609
refl 19602
law 19611
subst 19605 19601 19490 19610 19612
+ 13702 113
+ 112 19606
= 19614 19615
* 127 274
+ 19617 8
+ 19617 1
+ 5 19619
= 19618 19620
all 19621
spec 34 17392 4558
spec 19622 17 19623
spec 19616 17369 19624
subst 19600 19602 19491 19613 19625
refl 19596
law 19627
subst 19599 19595 19491 19626 19628
+ 19591 1
= 19630 19615
+ 127 5
+ 19632 1
+ 127 8
= 19633 19634
all 19635
spec 23 17 4558
spec 19636 17392 19637
spec 19631 19589 19638
subst 19594 19596 19492 19629 19639
+ 19588 19476
+ 19591 19479
= 19642 19630
= 19479 1
* 19288 17
* 19171 112
= 19646 1
+ 7512 17379
+ 7474 17381
= 19649 1
+ 17 17379
+ 112 17381
= 19652 113
refl 19651
law 19654
subst 19653 17379 17369 17387 19655
+ 1 17381
= 19649 19657
refl 19648
law 19659
subst 19658 7512 17 19551 19660
subst 19650 19651 19589 19656 19661
* 19171 1
+ 55 17357
= 19663 19664
spec 19562 263 19563
spec 19665 17 19666
subst 19647 19648 19589 19662 19667
= 19479 17406
refl 19476
law 19670
subst 19669 394 19288 19337 19671
subst 19644 19645 19589 19668 19672
refl 19641
law 19674
subst 19643 19476 19589 19673 19675
+ 1 19479
= 19480 19677
= 19478 1
* 19171 17
* 19242 112
= 19681 1
+ 7512 13211
+ 7474 18042
= 19684 1
+ 17 13211
+ 112 18042
= 19687 113
refl 19686
law 19689
subst 19688 13211 17392 18047 19690
= 19684 19529
refl 19683
law 19693
subst 19692 7512 17 19551 19694
subst 19685 19686 19588 19691 19695
* 19242 1
+ 55 17356
= 19697 19698
spec 19562 470 19563
spec 19699 17 19700
subst 19682 19683 19588 19696 19701
= 19478 17406
refl 19475
law 19704
subst 19703 471 19171 19279 19705
subst 19679 19680 19588 19702 19706
refl 19477
law 19708
subst 19678 19475 19588 19707 19709
subst 19489 19641 19590 19676 19710
subst 19489 19590 19492 19640 19711
subst 19489 19492 19493 19587 19712
subst 19482 19147 499 19488 19713
* 1109 1
+ 19715 19472
= 19716 19480
= 1 19468
+ 470 394
= 19719 499
imp 16217 320
imp 13186 17157
imp 19722 89
imp 19723 89
imp 16223 19724
imp 19725 89
imp 19726 89
all 19727
imp 19728 89
imp 19729 89
all 19730
imp 19731 89
imp 19732 89
all 19733
imp 19734 89
imp 19735 89
all 19736
imp 19737 89
imp 16222 19738
imp 19739 89
imp 19721 19740
imp 19741 89
+ 499 471
= 19743 274
* 70 263
= 19745 112
imp 18474 19746
imp 2435 19747
imp 17473 19748
imp 19744 19749
imp 17508 19750
+ 274 1109
= 19752 291
= 615 127
imp 18601 19754
imp 15229 19755
imp 17568 19756
imp 19753 19757
imp 17542 19758
all 19759
+ 291 275
= 19761 668
imp 18736 501
imp 1884 19763
imp 1849 19764
imp 19762 19765
imp 17615 19766
all 19767
all 19768
imp 498 1886
imp 2906 19770
imp 13186 19771
imp 16223 19772
imp 17700 19773
all 19774
all 19775
all 19776
imp 17713 320
imp 9067 1890
imp 19779 89
imp 19780 89
imp 882 19781
imp 19782 89
imp 19783 89
imp 17720 19784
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
imp 17719 19798
imp 19799 89
imp 19778 19800
imp 19801 89
imp 614 2139
imp 12386 19803
imp 17484 19804
imp 19802 19805
all 19806
all 19807
all 19808
all 19809
= 9003 470
imp 19811 89
all 19812
imp 19813 89
imp 19814 320
= 1809 586
imp 19816 89
all 19817
imp 19818 89
= 1814 312
imp 9033 1893
imp 19821 89
imp 19822 89
imp 19820 19823
imp 19824 89
imp 19825 89
all 19826
imp 19827 89
imp 19828 89
all 19829
imp 19830 89
imp 19831 89
all 19832
imp 19833 89
imp 19834 89
all 19835
imp 19836 89
imp 19819 19837
imp 19838 89
imp 19815 19839
imp 19840 89
= 1740 299
imp 2846 2140
imp 19842 19843
imp 19841 19844
all 19845
all 19846
all 19847
all 19848
all 19849
spec 2149 499 4558
spec 19850 470 19851
spec 19810 127 19852
spec 19777 394 19853
spec 19769 17 19854
spec 19760 5 19855
spec 19751 18340 19856
mp 19742 19857 4558
= 19743 1
subst 19484 19147 19156 19283 19281
= 19743 2876
refl 19719
law 19862
subst 19861 394 19288 19337 19863
subst 19859 19292 19156 19307 19864
subst 19859 19156 19147 19860 19865
subst 19859 19147 499 4558 19866
mp 19720 19858 19867
mp 2435 19868 4558
mp 2459 19869 4558
mp 18369 19870 19455
refl 19461
law 19872
subst 19718 19461 17 19871 19873
* 471 1
+ 19478 19875
= 19876 19480
= 1 19471
= 19147 499
imp 16251 331
imp 16278 505
imp 19881 89
imp 19882 89
imp 13186 19883
imp 19884 89
imp 19885 89
imp 16254 19886
imp 19887 89
imp 19888 89
all 19889
imp 19890 89
imp 19891 89
all 19892
imp 19893 89
imp 19894 89
all 19895
imp 19896 89
imp 19897 89
all 19898
imp 19899 89
imp 13281 19900
imp 19901 89
imp 19880 19902
imp 19903 89
= 8807 275
imp 19905 89
all 19906
imp 19907 89
imp 19908 320
= 18488 310
imp 18513 1890
imp 19911 89
imp 19912 89
imp 12386 19913
imp 19914 89
imp 19915 89
imp 19910 19916
imp 19917 89
imp 19918 89
all 19919
imp 19920 89
imp 19921 89
all 19922
imp 19923 89
imp 19924 89
all 19925
imp 19926 89
imp 19927 89
all 19928
imp 19929 89
imp 13156 19930
imp 19931 89
imp 19909 19932
imp 19933 89
= 19149 274
* 18475 127
= 19936 112
imp 17653 19937
imp 18419 19938
imp 17473 19939
imp 19935 19940
imp 19934 19941
= 2805 1749
imp 19943 89
all 19944
imp 19945 89
imp 19946 12231
= 18614 299
imp 18674 13253
imp 19949 89
imp 19950 89
imp 2846 19951
imp 19952 89
imp 19953 89
imp 19948 19954
imp 19955 89
imp 19956 89
all 19957
imp 19958 89
imp 19959 89
all 19960
imp 19961 89
imp 19962 89
all 19963
imp 19964 89
imp 19965 89
all 19966
imp 19967 89
imp 13053 19968
imp 19969 89
imp 19947 19970
imp 19971 89
+ 275 499
= 19973 291
= 2179 127
imp 17310 19975
imp 15517 19976
imp 17568 19977
imp 19974 19978
imp 19972 19979
all 19980
= 3277 669
imp 19982 89
all 19983
imp 19984 89
imp 19985 13121
= 2805 541
imp 19987 89
all 19988
imp 19989 89
= 18748 586
imp 18808 13128
imp 19992 89
imp 19993 89
imp 3308 19994
imp 19995 89
imp 19996 89
imp 19991 19997
imp 19998 89
imp 19999 89
all 20000
imp 20001 89
imp 20002 89
all 20003
imp 20004 89
imp 20005 89
all 20006
imp 20007 89
imp 20008 89
all 20009
imp 20010 89
imp 19990 20011
imp 20012 89
imp 19986 20013
imp 20014 89
+ 1749 274
= 20016 668
imp 19362 616
imp 16149 20018
imp 1849 20019
imp 20017 20020
imp 20015 20021
all 20022
all 20023
= 9630 551
imp 20025 89
all 20026
imp 20027 89
imp 20028 13116
= 3277 310
imp 20030 89
all 20031
imp 20032 89
= 18857 978
imp 18917 17591
imp 20035 89
imp 20036 89
imp 9660 20037
imp 20038 89
imp 20039 89
imp 20034 20040
imp 20041 89
imp 20042 89
all 20043
imp 20044 89
imp 20045 89
all 20046
imp 20047 89
imp 20048 89
all 20049
imp 20050 89
imp 20051 89
all 20052
imp 20053 89
imp 20033 20054
imp 20055 89
imp 20029 20056
imp 20057 89
imp 498 501
imp 16278 20059
imp 13186 20060
imp 16254 20061
imp 20058 20062
all 20063
all 20064
all 20065
= 851 1857
imp 20067 89
all 20068
imp 20069 89
imp 20070 320
= 9630 299
imp 20072 89
all 20073
imp 20074 89
= 18967 333
imp 882 19030
imp 20077 89
imp 20078 89
imp 20076 20079
imp 20080 89
imp 20081 89
all 20082
imp 20083 89
imp 20084 89
all 20085
imp 20086 89
imp 20087 89
all 20088
imp 20089 89
imp 20090 89
all 20091
imp 20092 89
imp 20075 20093
imp 20094 89
imp 20071 20095
imp 20096 89
imp 18513 2139
imp 12386 20098
imp 19910 20099
imp 20097 20100
all 20101
all 20102
all 20103
all 20104
spec 19850 471 19851
spec 20105 112 20106
spec 20066 263 20107
spec 20024 17 20108
spec 19981 472 20109
spec 19942 1 20110
mp 19904 20111 4558
mp 19879 20112 4558
mp 2435 20113 4558
mp 18394 20114 19425
mp 17272 20115 4558
refl 19464
law 20117
subst 19878 19464 17 20116 20118
subst 19877 17 19464 20119 19709
subst 19717 17 19461 19874 20120
subst 19474 19477 18343 19714 20121
* 1 14662
* 5 2746
* 1 20124
* 263 470
* 112 20126
* 5 20127
* 1 20128
* 5 13641
* 1 20130
* 1 14603
* 127 263
* 5 20133
* 1 20134
* 127 20126
* 5 20136
* 1 20137
* 5 13749
* 1 20139
+ 20138 20140
+ 20135 20141
+ 20132 20142
+ 20131 20143
+ 20129 20144
+ 20125 20145
+ 20123 20146
= 1 19473
+ 20129 20131
+ 20125 20149
+ 20123 20150
+ 20143 20151
* 17 20126
* 5 20153
* 470 499
* 263 20155
* 17 20156
* 5 20157
* 17 13783
* 5 20159
+ 20158 20160
+ 20154 20161
+ 17370 20162
* 5 13845
* 17 13749
* 5 20165
* 127 20155
* 17 20167
* 5 20168
* 127 499
* 17 20170
* 5 20171
+ 20169 20172
+ 20166 20173
+ 20164 20174
+ 20163 20175
= 20176 1
+ 20131 20142
+ 20129 20178
+ 20125 20179
+ 20123 20180
+ 20132 20181
+ 20172 20162
+ 20169 20183
+ 20166 20184
+ 20164 20185
+ 17370 20186
= 20187 1
+ 20132 20180
+ 20123 20189
+ 17370 20185
+ 20164 20191
+ 20164 1
= 20192 20193
= 20191 1
+ 20132 20179
+ 20125 20196
+ 17370 20184
+ 20166 20198
+ 20166 1
= 20199 20200
= 20198 1
+ 20132 20178
+ 20129 20203
+ 17370 20183
+ 20169 20205
+ 20169 1
= 20206 20207
+ 20172 1
+ 17370 20209
+ 17370 1
+ 20172 20211
= 20210 20212
* 17 13641
+ 20214 8
+ 20214 1
+ 5 20216
= 20215 20217
all 20218
spec 34 20132 4558
spec 20219 20131 20220
spec 20213 20142 20221
refl 20204
law 20223
subst 20208 20203 20144 20222 20224
+ 17370 20207
+ 20169 20211
= 20226 20227
spec 20219 20129 20220
spec 20228 20178 20229
subst 20202 20204 20145 20225 20230
refl 20197
law 20232
subst 20201 20196 20145 20231 20233
+ 17370 20200
+ 20166 20211
= 20235 20236
spec 20219 20125 20220
spec 20237 20179 20238
subst 20195 20197 20146 20234 20239
refl 20190
law 20241
subst 20194 20189 20146 20240 20242
+ 17370 20193
+ 20164 20211
= 20244 20245
spec 20219 20123 20220
spec 20246 20180 20247
subst 20188 20190 20147 20243 20248
+ 20142 20151
+ 20132 20250
+ 20162 20175
+ 17370 20252
= 20253 20211
= 20252 1
+ 20131 20141
+ 20129 20256
+ 20125 20257
+ 20123 20258
+ 20135 20259
+ 20172 20161
+ 20169 20261
+ 20166 20262
+ 20164 20263
+ 20154 20264
= 20265 1
+ 20135 20258
+ 20123 20267
+ 20154 20263
+ 20164 20269
= 20270 20193
= 20269 1
+ 20135 20257
+ 20125 20273
+ 20154 20262
+ 20166 20275
= 20276 20200
= 20275 1
+ 20135 20256
+ 20129 20279
+ 20154 20261
+ 20169 20281
= 20282 20207
+ 20154 20209
+ 20154 1
+ 20172 20285
= 20284 20286
* 112 20155
* 17 20288
+ 20289 8
+ 20289 1
+ 5 20291
= 20290 20292
all 20293
spec 34 20135 4558
spec 20294 20131 20295
spec 20287 20141 20296
refl 20280
law 20298
subst 20283 20279 20178 20297 20299
+ 20154 20207
+ 20169 20285
= 20301 20302
spec 20294 20129 20295
spec 20303 20256 20304
subst 20278 20280 20179 20300 20305
refl 20274
law 20307
subst 20277 20273 20179 20306 20308
+ 20154 20200
+ 20166 20285
= 20310 20311
spec 20294 20125 20295
spec 20312 20257 20313
subst 20272 20274 20180 20309 20314
refl 20268
law 20316
subst 20271 20267 20180 20315 20317
+ 20154 20193
+ 20164 20285
= 20319 20320
spec 20294 20123 20295
spec 20321 20258 20322
subst 20266 20268 20181 20318 20323
+ 20141 20151
+ 20135 20325
+ 20161 20175
+ 20154 20327
= 20328 20285
= 20327 1
+ 20131 20140
+ 20129 20331
+ 20125 20332
+ 20123 20333
+ 20138 20334
+ 20172 20160
+ 20169 20336
+ 20166 20337
+ 20164 20338
+ 20158 20339
= 20340 1
+ 20138 20333
+ 20123 20342
+ 20158 20338
+ 20164 20344
= 20345 20193
= 20344 1
+ 20138 20332
+ 20125 20348
+ 20158 20337
+ 20166 20350
= 20351 20200
= 20350 1
+ 20138 20331
+ 20129 20354
+ 20158 20336
+ 20169 20356
= 20357 20207
+ 20158 20209
+ 20158 1
+ 20172 20360
= 20359 20361
* 499 274
* 470 20363
* 112 20364
* 17 20365
+ 20366 8
+ 20366 1
+ 5 20368
= 20367 20369
all 20370
spec 34 20138 4558
spec 20371 20131 20372
spec 20362 20140 20373
refl 20355
law 20375
subst 20358 20354 20256 20374 20376
+ 20158 20207
+ 20169 20360
= 20378 20379
spec 20371 20129 20372
spec 20380 20331 20381
subst 20353 20355 20257 20377 20382
refl 20349
law 20384
subst 20352 20348 20257 20383 20385
+ 20158 20200
+ 20166 20360
= 20387 20388
spec 20371 20125 20372
spec 20389 20332 20390
subst 20347 20349 20258 20386 20391
refl 20343
law 20393
subst 20346 20342 20258 20392 20394
+ 20158 20193
+ 20164 20360
= 20396 20397
spec 20371 20123 20372
spec 20398 20333 20399
subst 20341 20343 20259 20395 20400
+ 20140 20151
+ 20138 20402
+ 20160 20175
+ 20158 20404
= 20405 20360
= 20404 1
+ 20140 20150
+ 20123 20408
+ 20160 20174
+ 20164 20410
= 20411 20193
= 20410 1
+ 20140 20149
+ 20125 20414
+ 20160 20173
+ 20166 20416
= 20417 20200
= 20416 1
+ 20140 20131
+ 20129 20420
+ 20160 20172
+ 20169 20422
= 20423 20207
+ 20160 1
+ 1 20160
= 20425 20426
spec 15 20140 4558
spec 20427 20131 20428
refl 20421
law 20430
subst 20424 20420 20331 20429 20431
+ 20160 20207
+ 20169 20425
= 20433 20434
* 112 13867
* 17 20436
+ 20437 8
+ 20437 1
+ 5 20439
= 20438 20440
all 20441
spec 34 20140 4558
spec 20442 20129 20443
spec 20435 20131 20444
subst 20419 20421 20332 20432 20445
refl 20415
law 20447
subst 20418 20414 20332 20446 20448
+ 20160 20200
+ 20166 20425
= 20450 20451
spec 20442 20125 20443
spec 20452 20149 20453
subst 20413 20415 20333 20449 20454
refl 20409
law 20456
subst 20412 20408 20333 20455 20457
+ 20160 20193
+ 20164 20425
= 20459 20460
spec 20442 20123 20443
spec 20461 20150 20462
subst 20407 20409 20334 20458 20463
refl 20403
law 20465
subst 20406 20402 20334 20464 20466
+ 20161 1
+ 20158 20425
= 20468 20469
+ 20366 5
+ 20471 1
= 20472 20367
all 20473
spec 23 20138 4558
spec 20474 20140 20475
spec 20470 20151 20476
subst 20330 20403 20335 20467 20477
subst 20330 20335 20259 20401 20478
refl 20326
law 20480
subst 20329 20325 20259 20479 20481
+ 20162 1
+ 20154 20468
= 20483 20484
+ 20289 5
+ 20486 1
= 20487 20290
all 20488
spec 23 20135 4558
spec 20489 20141 20490
spec 20485 20151 20491
subst 20255 20326 20260 20482 20492
subst 20255 20260 20181 20324 20493
refl 20251
law 20495
subst 20254 20250 20181 20494 20496
+ 20163 1
+ 17370 20483
= 20498 20499
+ 20214 5
+ 20501 1
= 20502 20215
all 20503
spec 23 20132 4558
spec 20504 20142 20505
spec 20500 20151 20506
subst 20177 20251 20182 20497 20507
subst 20177 20182 20147 20249 20508
+ 20143 19465
+ 20163 19472
= 20511 20498
= 19472 1
+ 20123 20131
* 19288 20514
+ 20164 20172
* 19171 20516
= 20517 1
+ 20125 20129
+ 20514 20519
+ 20166 20169
+ 20516 20521
= 20522 1
+ 20131 20519
+ 20123 20524
+ 20172 20521
+ 20164 20526
= 20527 20193
= 20526 1
+ 20131 20129
+ 20125 20530
+ 20172 20169
+ 20166 20532
= 20533 20200
+ 1 20172
= 20209 20535
spec 15 20131 4558
spec 20536 20129 20537
refl 20531
law 20539
subst 20534 20530 20149 20538 20540
+ 20172 20200
+ 20166 20209
= 20542 20543
* 263 274
* 112 20545
* 17 20546
+ 20547 8
+ 20547 1
+ 5 20549
= 20548 20550
all 20551
spec 34 20131 4558
spec 20552 20125 20553
spec 20544 20129 20554
subst 20529 20531 20150 20541 20555
refl 20525
law 20557
subst 20528 20524 20150 20556 20558
+ 20516 1
+ 20164 20209
= 20560 20561
* 17 2746
+ 20563 5
+ 20564 1
+ 20563 8
= 20565 20566
all 20567
spec 23 20123 4558
spec 20568 20131 20569
spec 20562 20519 20570
subst 20523 20525 20151 20559 20571
* 51 20514
* 263 20514
+ 20573 20574
* 51 20516
* 470 20516
+ 20576 20577
= 20578 1
+ 20514 20574
+ 20516 20577
= 20581 20560
= 20577 1
* 263 20123
* 263 20131
+ 20584 20585
* 470 20164
* 470 20172
+ 20587 20588
= 20589 1
+ 20125 20585
+ 20166 20588
= 20592 20200
= 20588 1
* 263 20130
* 1 20595
* 470 20171
* 5 20597
= 20598 59
= 20597 1
* 263 13641
* 5 20601
* 470 20170
* 17 20603
= 20604 70
= 20603 1
* 2746 470
* 13749 1
* 127 17357
= 20608 20609
* 17403 1
* 263 59
= 20611 20612
all 20613
spec 86 112 4558
spec 20614 263 20615
spec 20610 470 20616
* 263 112
* 20618 470
* 470 127
* 20620 499
= 20621 18031
spec 17385 112 17386
refl 20619
law 20624
subst 20622 20618 2746 20623 20625
= 1 20621
* 20620 1
* 127 1
* 470 20629
= 20628 20630
spec 17420 112 17421
spec 20631 470 20632
subst 20627 20619 20601 20633 20625
subst 20606 20619 20607 20626 20634
subst 20606 20607 20127 20617 20635
refl 20602
law 20637
subst 20605 20601 20127 20636 20638
* 2682 13641
spec 17395 13641 17401
* 17403 13641
* 13211 20170
* 1 20170
= 20643 20644
refl 20642
law 20646
subst 20645 17403 2682 17408 20647
= 1 20643
spec 17415 13641 17422
subst 20649 20642 20595 20650 20647
subst 20600 20642 20640 20648 20651
subst 20600 20640 20602 20641 20652
subst 20600 20602 20128 20639 20653
refl 20596
law 20655
subst 20599 20595 20128 20654 20656
* 1 263
* 20658 20130
* 13548 1
* 5 17357
= 20660 20661
spec 86 1 4558
spec 85 263 20663
spec 20662 20130 20664
* 263 1
* 20666 20130
* 18058 20171
* 1 20171
= 20668 20669
spec 17385 1 17386
refl 20667
law 20672
subst 20670 20666 20658 20671 20673
= 1 20668
* 18058 1
* 470 59
= 20676 20677
spec 17420 1 17421
spec 20678 20130 20679
subst 20675 20667 20585 20680 20673
subst 20594 20667 20659 20674 20681
subst 20594 20659 20596 20665 20682
subst 20594 20596 20129 20657 20683
refl 20591
law 20685
subst 20593 20585 20129 20684 20686
+ 1 20588
= 20589 20688
= 20587 1
* 263 14662
* 1 20691
* 470 13845
* 5 20693
= 20694 59
= 20693 1
* 5 20618
* 17 20620
= 20698 70
refl 20697
law 20700
subst 20699 20618 2746 20623 20701
* 2682 112
spec 17395 112 17401
* 17403 112
* 13211 127
* 1 127
= 20706 20707
refl 20705
law 20709
subst 20708 17403 2682 17408 20710
= 1 20706
spec 17415 112 17422
subst 20712 20705 20691 20713 20710
subst 20696 20705 20703 20711 20714
subst 20696 20703 20697 20704 20715
subst 20696 20697 20124 20702 20716
refl 20692
law 20718
subst 20695 20691 20124 20717 20719
* 20658 14662
spec 20662 14662 20664
* 20666 14662
* 18058 13845
* 1 13845
= 20724 20725
refl 20723
law 20727
subst 20726 20666 20658 20671 20728
= 1 20724
spec 20678 14662 20679
subst 20730 20723 20584 20731 20728
subst 20690 20723 20721 20729 20732
subst 20690 20721 20692 20722 20733
subst 20690 20692 20125 20720 20734
refl 20586
law 20736
subst 20689 20584 20125 20735 20737
subst 20590 20591 20519 20687 20738
* 470 20193
+ 20587 17357
= 20740 20741
* 499 8
+ 17416 17356
= 20743 20744
all 20745
spec 74 263 4558
spec 20746 20123 20747
spec 20742 20131 20748
subst 20583 20586 20519 20739 20749
refl 20580
law 20751
subst 20582 20574 20519 20750 20752
+ 1 20577
= 20578 20754
= 20576 1
* 51 20123
* 51 20131
+ 20757 20758
* 51 20164
* 51 20172
+ 20760 20761
= 20762 1
+ 20123 20758
+ 20164 20761
= 20765 20193
spec 56 20131 4558
refl 20764
law 20768
subst 20766 20758 20131 20767 20769
+ 1 20761
= 20762 20771
spec 56 20123 4558
refl 20759
law 20774
subst 20772 20757 20123 20773 20775
subst 20763 20764 20514 20770 20776
* 51 20193
+ 20760 55
= 20778 20779
* 51 8
+ 237 55
= 20781 20782
all 20783
spec 74 51 4558
spec 20784 20123 20785
spec 20780 20131 20786
subst 20756 20759 20514 20777 20787
refl 20575
law 20789
subst 20755 20573 20514 20788 20790
subst 20579 20580 20520 20753 20791
spec 19665 20514 19666
subst 20518 20575 20520 20792 20793
subst 20518 20520 20151 20572 20794
* 19288 19464
* 19171 19471
= 20797 19663
= 19471 1
* 1 13548
+ 64 20800
* 20801 112
* 5 18052
+ 17374 20803
* 20804 127
= 20805 1
* 64 112
* 20800 112
+ 20807 20808
* 17374 127
* 20803 127
+ 20810 20811
= 20812 1
+ 20123 20808
+ 20164 20811
= 20815 20193
= 20811 1
* 13548 112
* 1 20818
* 18052 127
* 5 20820
= 20821 59
= 20820 1
* 5 17381
* 499 127
* 17 20825
= 20826 70
spec 18045 112 18046
refl 20824
law 20829
subst 20827 17381 13641 20828 20830
spec 18055 112 18056
subst 20823 20824 20130 20831 20832
refl 20819
law 20834
subst 20822 20818 20130 20833 20835
* 20803 1
* 5 18053
= 20837 20838
spec 85 13548 20663
spec 20839 112 20840
subst 20817 20819 20131 20836 20841
refl 20814
law 20843
subst 20816 20808 20131 20842 20844
+ 1 20811
= 20812 20846
* 17374 1
* 5 70
= 20848 20849
spec 85 5 20663
spec 20850 112 20851
refl 20809
law 20853
subst 20847 20807 20123 20852 20854
subst 20813 20814 20514 20845 20855
* 20804 1
+ 20848 20837
= 20857 20858
+ 17376 5
* 20860 1
+ 17438 59
= 20861 20862
all 20863
spec 80 64 4558
spec 20864 20800 20865
spec 20859 112 20866
subst 20806 20809 20514 20856 20867
= 19471 20707
= 19470 1
+ 5 13548
* 20871 1
+ 17 18052
* 20873 5
= 20874 1
+ 59 20660
* 18052 5
+ 69 20877
= 20878 1
+ 64 20660
+ 17374 20877
+ 17374 1
= 20881 20882
= 20877 1
* 5 17384
* 17 2713
= 20886 1
* 64 470
spec 20850 470 20851
* 69 499
= 20890 18031
= 70 13625
spec 66 5 4558
spec 20892 1 20893
refl 615
law 20895
subst 20891 59 64 20894 20896
= 1 20890
spec 17399 1 17400
spec 84 470 20899
subst 20898 615 20885 20900 20896
subst 20887 615 20888 20897 20901
subst 20887 20888 20800 20889 20902
* 17 17416
= 20904 70
spec 18045 1 18046
refl 20661
law 20907
subst 20905 17357 17384 20906 20908
spec 18055 1 18056
subst 20884 20661 20885 20909 20910
subst 20884 20885 20800 20903 20911
refl 20880
law 20913
subst 20883 20660 20800 20912 20914
+ 1 20877
= 20878 20916
refl 20876
law 20918
subst 20917 59 64 20894 20919
subst 20879 20880 20801 20915 20920
* 20873 1
+ 70 18053
= 20922 20923
* 135 1
+ 1205 59
= 20925 20926
all 20927
spec 80 5 4558
spec 20928 13548 20929
spec 20924 1 20930
subst 20875 20876 20801 20921 20931
= 19470 64
= 18343 1
* 19171 5
* 19242 17
= 20936 1
+ 237 18058
+ 7512 18060
= 20939 1
+ 5 18058
+ 17 18060
= 20942 25
refl 20941
law 20944
subst 20943 18058 13548 18063 20945
+ 1 18060
= 20939 20947
spec 56 5 4558
refl 20938
law 20950
subst 20948 237 5 20949 20951
subst 20940 20941 20871 20946 20952
spec 19699 5 19700
subst 20937 20938 20871 20953 20954
= 18343 13625
refl 472
law 20957
subst 20956 471 19171 19279 20958
subst 20934 20935 20871 20955 20959
refl 19463
law 20961
subst 20933 472 20871 20960 20962
subst 20870 20872 20801 20932 20963
subst 20869 19463 20801 20964 20118
subst 20799 20802 20514 20868 20965
refl 20796
law 20967
subst 20798 19464 20514 20966 20968
* 1 19471
= 19472 20970
refl 19465
law 20972
subst 20971 394 19288 19337 20973
subst 20513 20796 20515 20969 20974
subst 20513 20515 20151 20795 20975
refl 20510
law 20977
subst 20512 19465 20151 20976 20978
+ 1 19472
= 19473 20980
= 19469 1
+ 20132 20135
* 19171 20983
+ 17370 20154
* 19242 20985
= 20986 1
+ 20983 20141
+ 20985 1
+ 17370 20285
= 20989 20990
spec 20504 20135 20505
spec 20991 20141 20992
* 51 20983
* 470 20983
+ 20994 20995
* 51 20985
* 499 20985
+ 20997 20998
= 20999 1
+ 20983 20995
+ 20985 20998
= 21002 20989
= 20998 1
+ 20140 20138
spec 20427 20138 20428
* 470 20132
* 470 20135
+ 21007 21008
* 499 17370
* 499 20154
+ 21010 21011
= 21012 1
+ 20140 21008
+ 20160 21011
= 21015 20425
= 21011 1
* 470 20134
* 1 21018
* 499 20153
* 5 21020
= 21021 59
= 21020 1
* 470 20133
* 5 21024
* 499 20126
* 17 21026
= 21027 70
= 21026 1
* 127 13208
* 263 13081
= 21031 20666
spec 18045 263 18046
refl 21030
law 21034
subst 21032 13208 20126 21033 21035
* 13749 263
* 13783 1
* 263 17356
= 21038 21039
all 20678
spec 86 127 4558
spec 21041 470 21042
spec 21040 263 21043
* 20620 263
* 499 263
* 21046 470
= 21047 17384
spec 18045 127 18046
refl 21045
law 21050
subst 21048 20620 13749 21049 21051
= 1 21047
* 21046 1
* 499 20666
= 21054 21055
spec 18075 127 18076
spec 21056 263 21057
subst 21053 21045 21024 21058 21051
subst 21029 21045 21037 21052 21059
subst 21029 21037 21030 21044 21060
subst 21029 21030 20136 21036 21061
refl 21025
law 21063
subst 21028 21024 20136 21062 21064
* 13548 20133
spec 18055 20133 18056
* 18058 20133
* 18060 20126
* 1 20126
= 21069 21070
refl 21068
law 21072
subst 21071 18058 13548 18063 21073
= 1 21069
spec 18070 20133 18077
subst 21075 21068 21018 21076 21073
subst 21023 21068 21066 21074 21077
subst 21023 21066 21025 21067 21078
subst 21023 21025 20137 21065 21079
refl 21019
law 21081
subst 21022 21018 20137 21080 21082
* 17384 20134
* 2713 1
* 5 17356
= 21085 21086
spec 85 470 20663
spec 21087 20134 21088
* 17357 20134
* 17416 20153
* 1 20153
= 21091 21092
refl 21090
law 21094
subst 21093 17357 17384 20906 21095
= 1 21091
spec 18075 1 18076
spec 17419 20134 21098
subst 21097 21090 21008 21099 21095
subst 21017 21090 21084 21096 21100
subst 21017 21084 21019 21089 21101
subst 21017 21019 20138 21083 21102
refl 21014
law 21104
subst 21016 21008 20138 21103 21105
+ 1 21011
= 21012 21107
= 21010 1
* 470 14603
* 1 21110
* 499 17369
* 5 21112
= 21113 59
= 21112 1
* 5 20620
* 17 21046
= 21117 70
refl 21116
law 21119
subst 21118 20620 13749 21049 21120
* 13548 127
spec 18055 127 18056
* 18058 127
* 18060 263
= 21125 20658
refl 21124
law 21127
subst 21126 18058 13548 18063 21128
= 1 21125
spec 18070 127 18077
subst 21130 21124 21110 21131 21128
subst 21115 21124 21122 21129 21132
subst 21115 21122 21116 21123 21133
subst 21115 21116 20139 21121 21134
refl 21111
law 21136
subst 21114 21110 20139 21135 21137
* 17384 14603
spec 21087 14603 21088
* 17357 14603
* 17416 17369
* 1 17369
= 21142 21143
refl 21141
law 21145
subst 21144 17357 17384 20906 21146
= 1 21142
spec 17419 14603 21098
subst 21148 21141 21007 21149 21146
subst 21109 21141 21139 21147 21150
subst 21109 21139 21111 21140 21151
subst 21109 21111 20140 21138 21152
refl 21009
law 21154
subst 21108 21007 20140 21153 21155
subst 21013 21014 21005 21106 21156
* 499 20211
+ 21010 17356
= 21158 21159
* 274 8
* 274 1
+ 18071 21162
= 21161 21163
all 21164
spec 74 470 4558
spec 21165 20132 21166
spec 21160 20135 21167
subst 21004 21009 21005 21157 21168
subst 21004 21005 20141 21006 21169
refl 21001
law 21171
subst 21003 20995 20141 21170 21172
+ 1 20998
= 20999 21174
= 20997 1
* 51 20132
* 51 20135
+ 21177 21178
* 51 17370
* 51 20154
+ 21180 21181
= 21182 1
+ 20132 21178
+ 17370 21181
= 21185 20211
spec 56 20135 4558
refl 21184
law 21188
subst 21186 21178 20135 21187 21189
+ 1 21181
= 21182 21191
spec 56 20132 4558
refl 21179
law 21194
subst 21192 21177 20132 21193 21195
subst 21183 21184 20983 21190 21196
* 51 20211
+ 21180 55
= 21198 21199
spec 20784 20132 20785
spec 21200 20135 21201
subst 21176 21179 20983 21197 21202
refl 20996
law 21204
subst 21175 20994 20983 21203 21205
subst 21000 21001 20988 21173 21206
spec 19699 20983 19700
subst 20987 20996 20988 21207 21208
subst 20987 20988 20143 20993 21209
* 19171 19461
* 19242 19468
= 21212 19697
= 19468 1
* 1 2682
+ 64 21215
* 21216 127
+ 17374 18027
* 21218 263
= 21219 1
* 64 127
* 21215 127
+ 21221 21222
* 18027 263
+ 17437 21224
= 21225 1
+ 20132 21222
+ 17370 21224
= 21228 20211
= 21224 1
* 2682 127
* 1 21231
* 17392 263
* 5 21233
= 21234 59
= 21233 1
* 5 13312
* 17 13208
= 21238 70
spec 17385 127 17386
refl 21237
law 21241
subst 21239 13312 20133 21240 21242
spec 17395 127 17401
subst 21236 21237 20134 21243 21244
refl 21232
law 21246
subst 21235 21231 20134 21245 21247
* 18027 1
* 5 17393
= 21249 21250
spec 85 2682 20663
spec 21251 127 21252
subst 21230 21232 20135 21248 21253
refl 21227
law 21255
subst 21229 21222 20135 21254 21256
+ 1 21224
= 21225 21258
spec 20850 127 20851
refl 21223
law 21261
subst 21259 21221 20132 21260 21262
subst 21226 21227 20983 21257 21263
* 21218 1
+ 20848 21249
= 21265 21266
spec 20864 21215 20865
spec 21267 127 21268
subst 21220 21223 20983 21264 21269
= 19468 20658
= 19467 1
+ 1 20658
* 5 21273
* 17 20871
= 21275 1
* 5 20658
+ 59 21277
* 17 13548
+ 69 21279
= 21280 1
+ 64 21277
+ 17374 21279
= 21283 20882
= 21279 1
* 64 263
spec 20850 263 20851
= 17361 17384
refl 2179
law 21289
subst 21288 59 64 20894 21290
= 1 17361
spec 84 263 20899
subst 21292 2179 21277 21293 21290
subst 21285 2179 21286 21291 21294
subst 21285 21286 21215 21287 21295
refl 21282
law 21297
subst 21284 21277 21215 21296 21298
+ 1 21279
= 21280 21300
refl 21278
law 21302
subst 21301 59 64 20894 21303
subst 21281 21282 21216 21299 21304
* 112 8
+ 148 1205
= 21306 21307
all 21308
spec 74 5 4558
spec 21309 1 21310
spec 72 20658 21311
subst 21276 21278 21216 21305 21312
= 19467 70
= 472 1
* 19288 1
= 20935 1
+ 55 20666
= 20938 1
+ 1 20666
= 20941 8
refl 21320
law 21322
subst 21321 20666 20658 20671 21323
+ 1 18058
= 20938 21325
spec 56 1 4558
refl 21318
law 21328
subst 21326 55 1 21327 21329
subst 21319 21320 21273 21324 21330
spec 19665 1 19666
subst 21317 21318 21273 21331 21332
= 472 64
refl 18340
law 21335
subst 21334 394 19288 19337 21336
subst 21315 21316 21273 21333 21337
refl 19460
law 21339
subst 21314 18340 21273 21338 21340
subst 21272 21274 21216 21313 21341
subst 21271 19460 21216 21342 19873
subst 21214 21217 20983 21270 21343
refl 21211
law 21345
subst 21213 19461 20983 21344 21346
* 1 19468
= 19469 21348
refl 19462
law 21350
subst 21349 471 19171 19279 21351
subst 20982 21211 20984 21347 21352
subst 20982 20984 20143 21210 21353
refl 19466
law 21355
subst 20981 19462 20143 21354 21356
subst 19474 20510 20152 20979 21357
subst 19474 20152 20147 20509 21358
subst 20148 19466 20147 21359 21356
* 5 20126
* 1 21361
+ 21362 20800
+ 21215 21363
+ 64 21364
+ 112 127
* 21365 21366
* 17 20155
* 5 21368
+ 21369 20803
+ 18027 21370
+ 17374 21371
+ 127 263
* 21372 21373
= 21374 1
+ 20123 20132
+ 21376 20180
+ 20164 17370
+ 21378 20185
= 21379 1
+ 21378 1
= 21381 20245
spec 20568 20132 20569
spec 21382 20180 21383
subst 21380 20190 20147 20243 21384
* 64 21366
* 21364 21366
+ 21386 21387
* 17374 21373
* 21371 21373
+ 21389 21390
= 21391 1
+ 21376 21387
+ 21378 21390
= 21394 21381
= 21390 1
+ 20125 20135
+ 21397 20257
+ 20166 20154
+ 21399 20262
= 21400 1
+ 21399 1
= 21402 20311
* 112 13783
* 17 21404
+ 21405 5
+ 21406 1
+ 21405 8
= 21407 21408
all 21409
spec 23 20125 4558
spec 21410 20135 21411
spec 21403 20257 21412
subst 21401 20274 20180 20309 21413
* 21215 21366
* 21363 21366
+ 21415 21416
* 18027 21373
* 21370 21373
+ 21418 21419
= 21420 1
+ 21397 21416
+ 21399 21419
= 21423 21402
= 21419 1
+ 20129 20138
+ 21426 20331
+ 20169 20158
+ 21428 20336
= 21429 1
+ 21428 1
= 21431 20379
* 263 20363
* 112 21433
* 17 21434
+ 21435 5
+ 21436 1
+ 21435 8
= 21437 21438
all 21439
spec 23 20129 4558
spec 21440 20138 21441
spec 21432 20331 21442
subst 21430 20355 20257 20377 21443
* 21362 21366
* 20800 21366
+ 21445 21446
* 21369 21373
* 20803 21373
+ 21448 21449
= 21450 1
+ 21426 21446
+ 21428 21449
= 21453 21431
= 21449 1
* 20800 127
+ 20808 21456
* 20803 263
+ 20811 21458
= 21459 1
+ 20131 21456
+ 20172 21458
= 21462 20209
= 21458 1
* 1 21122
* 18052 263
* 5 21466
= 21467 59
= 21466 1
subst 21469 21116 20139 21121 21123
refl 21465
law 21471
subst 21468 21122 20139 21470 21472
spec 20839 127 20840
subst 21464 21465 20140 21473 21474
refl 21461
law 21476
subst 21463 21456 20140 21475 21477
+ 1 21458
= 21459 21479
refl 21457
law 21481
subst 21480 20808 20131 20842 21482
subst 21460 21461 20331 21478 21483
* 20803 128
+ 20811 20837
= 21485 21486
* 112 274
* 17 21488
* 21489 8
* 21489 5
* 21489 1
+ 21491 21492
= 21490 21493
all 21494
spec 74 20800 4558
spec 21495 112 21496
spec 21487 127 21497
subst 21455 21457 20331 21484 21498
refl 21452
law 21500
subst 21454 21446 20331 21499 21501
+ 1 21449
= 21450 21503
= 21448 1
* 21362 112
* 21362 127
+ 21506 21507
* 21369 127
* 21369 263
+ 21509 21510
= 21511 1
+ 20129 21507
+ 20169 21510
= 21514 20207
= 21510 1
* 21361 127
* 1 21517
* 21368 263
* 5 21519
= 21520 59
= 21519 1
* 20126 127
* 5 21523
* 20155 263
* 17 21525
= 21526 70
= 21525 1
* 263 13749
* 470 13783
= 21530 1
* 20133 470
* 20126 1
* 263 17357
= 21533 21534
spec 21041 263 21042
spec 21535 470 21536
* 13312 470
* 13208 499
= 21539 18031
refl 21538
law 21541
subst 21540 13312 20133 21240 21542
= 1 21539
* 13208 1
* 470 20666
= 21545 21546
spec 17420 127 17421
spec 21547 470 21548
subst 21544 21538 21529 21549 21542
subst 21531 21538 21532 21543 21550
subst 21531 21532 20136 21537 21551
* 263 20620
* 470 21046
= 21554 17357
refl 21553
law 21556
subst 21555 20620 13749 21049 21557
* 20155 1
* 470 17356
= 21559 21560
spec 17420 470 17421
spec 21561 127 21562
subst 21528 21553 21529 21558 21563
subst 21528 21529 20136 21552 21564
refl 21524
law 21566
subst 21527 21523 20136 21565 21567
* 21368 1
* 17 21559
= 21569 21570
spec 17399 20126 17400
spec 21571 127 21572
subst 21522 21524 20137 21568 21573
refl 21518
law 21575
subst 21521 21517 20137 21574 21576
* 21369 1
* 5 21569
= 21578 21579
spec 85 21361 20663
spec 21580 127 21581
subst 21516 21518 20138 21577 21582
refl 21513
law 21584
subst 21515 21507 20138 21583 21585
+ 1 21510
= 21511 21587
= 21509 1
* 21361 112
* 1 21590
* 21368 127
* 5 21592
= 21593 59
= 21592 1
* 20126 112
* 5 21596
* 20155 127
* 17 21598
= 21599 70
= 21598 1
* 263 17381
* 470 20825
= 21603 17357
refl 21602
law 21605
subst 21604 17381 13641 20828 21606
spec 21561 112 21562
subst 21601 21602 20601 21607 21608
subst 21601 20601 20127 20636 21609
refl 21597
law 21611
subst 21600 21596 20127 21610 21612
spec 21571 112 21572
subst 21595 21597 20128 21613 21614
refl 21591
law 21616
subst 21594 21590 20128 21615 21617
spec 21580 112 21581
subst 21589 21591 20129 21618 21619
refl 21508
law 21621
subst 21588 21506 20129 21620 21622
subst 21512 21513 21426 21586 21623
* 21369 128
+ 21509 21578
= 21625 21626
* 112 20363
* 17 21628
* 21629 8
* 21629 5
* 21629 1
+ 21631 21632
= 21630 21633
all 21634
spec 74 21362 4558
spec 21635 112 21636
spec 21627 127 21637
subst 21505 21508 21426 21624 21638
refl 21447
law 21640
subst 21504 21445 21426 21639 21641
subst 21451 21452 21427 21502 21642
* 21370 1
+ 21578 20837
= 21644 21645
+ 21629 5
* 21647 1
+ 21632 59
= 21648 21649
all 21650
spec 80 21362 4558
spec 21651 20800 21652
spec 21646 21366 21653
subst 21425 21447 21427 21643 21654
subst 21425 21427 20257 21444 21655
refl 21422
law 21657
subst 21424 21416 20257 21656 21658
+ 1 21419
= 21420 21660
= 21418 1
* 21215 112
+ 21663 21222
* 18027 127
+ 21665 21224
= 21666 1
+ 20125 21222
+ 20166 21224
= 21669 20200
refl 21668
law 21671
subst 21670 21222 20135 21254 21672
= 21666 21258
= 21665 1
* 1 20703
* 17392 127
* 5 21677
= 21678 59
= 21677 1
subst 21680 20697 20124 20702 20704
refl 21676
law 21682
subst 21679 20703 20124 21681 21683
spec 21251 112 21252
subst 21675 21676 20125 21684 21685
refl 21664
law 21687
subst 21674 21663 20125 21686 21688
subst 21667 21668 21397 21673 21689
* 18027 128
+ 21665 21249
= 21691 21692
* 17 13702
* 21694 8
* 21694 5
* 21694 1
+ 21696 21697
= 21695 21698
all 21699
spec 74 21215 4558
spec 21700 112 21701
spec 21693 127 21702
subst 21662 21664 21397 21690 21703
refl 21417
law 21705
subst 21661 21415 21397 21704 21706
subst 21421 21422 21398 21659 21707
* 21371 1
+ 21249 21644
= 21709 21710
+ 21694 5
* 21712 1
+ 21697 59
= 21713 21714
all 21715
spec 80 21215 4558
spec 21716 21363 21717
spec 21711 21366 21718
subst 21396 21417 21398 21708 21719
subst 21396 21398 20180 21414 21720
refl 21393
law 21722
subst 21395 21387 20180 21721 21723
+ 1 21390
= 21391 21725
= 21389 1
+ 20807 21221
+ 20810 17437
= 21729 1
+ 20123 21221
+ 20164 17437
= 21732 20193
refl 21731
law 21734
subst 21733 21221 20132 21260 21735
+ 1 17437
= 21729 21737
refl 21728
law 21739
subst 21738 20807 20123 20852 21740
subst 21730 21731 21376 21736 21741
* 17374 128
+ 20810 20848
= 21743 21744
* 17376 8
* 17376 5
+ 21747 17438
= 21746 21748
all 21749
spec 74 64 4558
spec 21750 112 21751
spec 21745 127 21752
subst 21727 21728 21376 21742 21753
refl 21388
law 21755
subst 21726 21386 21376 21754 21756
subst 21392 21393 21377 21724 21757
* 21372 1
+ 20848 21709
= 21759 21760
spec 20864 21364 20865
spec 21761 21366 21762
subst 21375 21388 21377 21758 21763
subst 21375 21377 20147 21385 21764
* 21365 1069
* 21372 2326
= 21767 21759
+ 1 263
= 12547 21769
spec 15 127 4558
spec 21770 112 21771
refl 21766
law 21773
subst 21768 1069 21366 21772 21774
* 1 2326
= 19458 21776
= 19457 1
* 20871 21273
* 20873 20871
= 21780 1
+ 21216 21363
+ 21218 1
+ 18027 1
+ 17374 21784
= 21783 21785
+ 20860 1
+ 17376 8
= 21787 21788
all 21789
spec 23 64 4558
spec 21790 21215 21791
spec 21786 21363 21792
* 13548 21273
+ 21274 21794
* 18052 20871
+ 21275 21796
= 21797 1
+ 21216 21794
+ 21218 21796
= 21800 21783
= 21796 1
+ 20800 21362
+ 20803 1
+ 1 20803
= 21804 21805
spec 15 20800 4558
spec 21806 21362 21807
* 13548 20658
+ 20660 21809
* 18052 13548
+ 20877 21811
= 21812 1
+ 20800 21809
+ 20803 21811
= 21815 21804
= 21811 1
* 5 21070
* 5 20155
* 17 21819
= 21820 1
* 64 20126
spec 20850 20126 20851
* 59 20126
* 69 20155
* 1 20155
= 21825 21826
refl 21824
law 21828
subst 21827 59 64 20894 21829
= 1 21825
spec 84 20126 20899
subst 21831 21824 21818 21832 21829
subst 21821 21824 21822 21830 21833
subst 21821 21822 21362 21823 21834
* 470 20658
* 5 21836
* 499 13548
* 17 21838
= 21839 70
= 21838 1
* 1 13208
* 5 13081
= 21843 59
refl 21842
law 21845
subst 21844 13208 20126 21033 21846
* 17384 263
spec 21087 263 21088
* 17357 263
* 17416 470
= 21851 17384
refl 21850
law 21853
subst 21852 17357 17384 20906 21854
= 1 21851
spec 17419 263 21098
subst 21856 21850 21836 21857 21854
subst 21841 21850 21848 21855 21858
subst 21841 21848 21842 21849 21859
subst 21841 21842 21070 21847 21860
refl 21837
law 21862
subst 21840 21836 21070 21861 21863
spec 18055 20658 18056
subst 21817 21837 21818 21864 21865
subst 21817 21818 21362 21835 21866
refl 21814
law 21868
subst 21816 21809 21362 21867 21869
+ 1 21811
= 21812 21871
refl 21810
law 21873
subst 21872 20660 20800 20912 21874
subst 21813 21814 21803 21870 21875
* 18052 8
+ 20877 18053
= 21877 21878
* 21488 8
* 21488 5
* 21488 1
+ 21881 21882
= 21880 21883
all 21884
spec 74 13548 4558
spec 21885 1 21886
spec 21879 20658 21887
subst 21802 21810 21803 21876 21888
subst 21802 21803 21363 21808 21889
refl 21799
law 21891
subst 21801 21794 21363 21890 21892
+ 1 21796
= 21797 21894
refl 21795
law 21896
subst 21895 21274 21216 21313 21897
subst 21798 21799 21782 21893 21898
spec 20924 21273 20930
subst 21781 21795 21782 21899 21900
subst 21781 21782 21365 21793 21901
* 20871 18340
* 20873 472
= 21904 20922
refl 21903
law 21906
subst 21905 18340 21273 21338 21907
* 1 472
= 19457 21909
refl 18341
law 21911
subst 21910 472 20871 20960 21912
subst 21778 21903 21779 21908 21913
subst 21778 21779 21365 21902 21914
refl 18342
law 21916
subst 21777 18341 21365 21915 21917
subst 19459 21766 21367 21775 21918
subst 19459 21367 20147 21765 21919
subst 19459 20147 19466 21360 21920
subst 19459 19466 18343 20122 21921
mp 18344 19456 21922
mp 18339 4558 21923
intro 21924
gen 21925
mp 17274 17275 21926
intro 21927
dne 21928
mp 18308 4558 21929
intro 21930
gen 21931
mp 17274 17275 21932
intro 21933
dne 21934
mp 18276 4558 21935
intro 21936
gen 21937
mp 17274 17275 21938
intro 21939
dne 21940
intro 21941
intro 21942
intro 21943
gen 21944
gen 21945
gen 21946
gen 21947
gen 21948
mp 2364 18251 21949
intro 21950
mp 1911 4558 4558
intro 21952
intro 21953
mp 1913 4558 21954
intro 21955
dne 21956
spec 1811 112 4558
mp 1741 21958 4558
intro 21959
mp 1813 21957 21960
= 17366 112
= 17367 127
* 13411 499
= 21964 263
* 13312 274
= 21966 470
* 13208 291
= 21968 1
= 8807 1824
imp 21970 89
all 21971
imp 21972 89
+ 1829 291
= 17 21974
imp 21975 89
all 21976
imp 21977 89
imp 21978 89
imp 21973 21979
imp 21980 89
imp 21981 89
imp 1822 21982
imp 21983 89
imp 21984 89
imp 350 21985
imp 21986 89
imp 21987 89
all 21988
imp 21989 89
imp 21990 89
all 21991
imp 21992 89
= 2805 589
imp 21994 89
all 21995
imp 21996 89
+ 594 668
= 17 21998
imp 21999 89
all 22000
imp 22001 89
imp 22002 89
imp 21997 22003
imp 22004 89
imp 22005 89
imp 585 22006
imp 22007 89
imp 22008 89
imp 350 22009
imp 22010 89
imp 22011 89
all 22012
imp 22013 89
imp 22014 89
all 22015
imp 22016 89
imp 6056 89
imp 585 22018
imp 22019 89
imp 22020 89
imp 350 22021
imp 22022 89
imp 22023 89
all 22024
imp 22025 89
imp 22026 89
all 22027
imp 22028 89
imp 22029 14374
imp 22017 22030
imp 7377 89
imp 3315 22032
imp 22033 89
imp 22034 89
imp 350 22035
imp 22036 89
imp 22037 89
all 22038
imp 22039 89
imp 22040 89
all 22041
imp 22042 89
imp 22043 104
imp 3343 22044
all 22045
spec 2137 668 4558
spec 22046 470 22047
spec 22031 17 22048
mp 21993 22049 4558
mp 1849 22050 4558
refl 470
law 22052
subst 7536 470 17 22051 22053
* 20658 291
= 22055 112
= 1 470
= 8200 1859
imp 22058 89
all 22059
imp 22060 89
+ 1864 274
= 17 22062
imp 22063 89
all 22064
imp 22065 89
imp 22066 89
imp 22061 22067
imp 22068 89
imp 22069 89
imp 1856 22070
imp 22071 89
imp 22072 89
imp 350 22073
imp 22074 89
imp 22075 89
all 22076
imp 22077 89
imp 22078 89
all 22079
imp 22080 89
imp 5639 89
imp 1822 22082
imp 22083 89
imp 22084 89
imp 350 22085
imp 22086 89
imp 22087 89
all 22088
imp 22089 89
imp 22090 89
all 22091
imp 22092 89
= 470 1
imp 22093 22094
imp 21993 22095
imp 22029 104
imp 614 22097
all 22098
spec 2137 291 4558
spec 22099 263 22100
spec 22096 5 22101
mp 22081 22102 4558
mp 1884 22103 4558
refl 263
law 22105
subst 22057 263 5 22104 22106
* 70 291
= 22108 112
= 1 263
= 1803 671
imp 22111 89
all 22112
imp 22113 89
+ 676 499
= 17 22115
imp 22116 89
all 22117
imp 22118 89
imp 22119 89
imp 22114 22120
imp 22121 89
imp 22122 89
imp 2167 22123
imp 22124 89
imp 22125 89
imp 350 22126
imp 22127 89
imp 22128 89
all 22129
imp 22130 89
imp 22131 89
all 22132
imp 22133 89
imp 8613 89
imp 550 22135
imp 22136 89
imp 22137 89
imp 350 22138
imp 22139 89
imp 22140 89
all 22141
imp 22142 89
imp 22143 89
all 22144
imp 22145 89
= 263 1
imp 19362 22147
imp 22146 22148
imp 5323 89
imp 1856 22150
imp 22151 89
imp 22152 89
imp 350 22153
imp 22154 89
imp 22155 89
all 22156
imp 22157 89
imp 22158 89
all 22159
imp 22160 89
imp 22161 104
imp 1884 22162
all 22163
spec 2137 499 4558
spec 22164 127 22165
spec 22149 1 22166
mp 22134 22167 4558
imp 1441 390
all 22169
all 22170
* 256 5
s 22172
= 433 22173
imp 22174 89
all 22175
imp 22176 89
* 1 22173
+ 22178 127
= 17 22179
imp 22180 89
all 22181
imp 22182 89
imp 22183 89
imp 22177 22184
imp 22185 89
imp 22186 89
imp 22171 22187
imp 22188 89
imp 22189 89
imp 350 22190
imp 22191 89
imp 22192 89
all 22193
imp 22194 89
imp 22195 89
all 22196
imp 22197 89
= 1814 13113
+ 1 127
+ 1 274
= 22200 22201
= 127 274
imp 22202 22203
= 21769 13
= 263 5
imp 22205 22206
all 22207
spec 46 112 4558
spec 22208 499 22209
spec 22204 291 22210
= 840 1
= 1 13042
refl 13113
law 22214
subst 22213 13113 668 4558 22215
subst 22212 668 13113 22216 4558
mp 22199 22211 22217
subst 22198 112 499 22218 4558
mp 17310 22168 22219
refl 127
law 22221
subst 22110 127 1 22220 22222
subst 22109 1 127 22223 4558
subst 22056 5 263 22107 22224
subst 21969 17 470 22054 22225
intro 22226
mp 1886 4558 4558
intro 22228
intro 22229
mp 1888 4558 22230
intro 22231
dne 22232
mp 1886 22227 22233
intro 22234
mp 498 4558 4558
intro 22236
intro 22237
mp 1888 4558 22238
intro 22239
dne 22240
mp 498 22235 22241
intro 22242
mp 1889 4558 4558
intro 22244
intro 22245
mp 1891 4558 22246
intro 22247
dne 22248
mp 1889 22243 22249
intro 22250
mp 1884 4558 4558
intro 22252
intro 22253
mp 1891 4558 22254
intro 22255
dne 22256
mp 1884 22251 22257
intro 22258
mp 1892 4558 4558
intro 22260
intro 22261
mp 1894 4558 22262
intro 22263
dne 22264
mp 1892 22259 22265
intro 22266
mp 1849 4558 4558
intro 22268
intro 22269
mp 1894 4558 22270
intro 22271
dne 22272
mp 1849 22267 22273
intro 22274
mp 1895 4558 4558
intro 22276
intro 22277
mp 1897 4558 22278
intro 22279
dne 22280
mp 1895 22275 22281
intro 22282
mp 1815 4558 4558
intro 22284
intro 22285
mp 1897 4558 22286
intro 22287
dne 22288
mp 1815 22283 22289
intro 22290
mp 1898 22291 4558
mp 21967 4558 22292
intro 22293
gen 22294
mp 1900 4558 22295
intro 22296
dne 22297
mp 21965 4558 22298
intro 22299
gen 22300
mp 1903 4558 22301
intro 22302
dne 22303
mp 21963 4558 22304
intro 22305
gen 22306
mp 1906 4558 22307
intro 22308
dne 22309
mp 21962 4558 22310
intro 22311
gen 22312
mp 1909 21961 22313
intro 22314
dne 22315
intro 22316
intro 22317
intro 22318
intro 22319
intro 22320
gen 22321
gen 22322
gen 22323
gen 22324
gen 22325
gen 22326
gen 22327
mp 2150 21951 22328
intro 22329
= 433 3449
imp 22331 89
all 22332
imp 22333 89
+ 3454 127
= 17 22335
imp 22336 89
all 22337
imp 22338 89
imp 22339 89
imp 22334 22340
imp 22341 89
imp 22342 89
imp 18174 22343
imp 22344 89
imp 22345 89
imp 350 22346
imp 22347 89
imp 22348 89
all 22349
imp 22350 89
imp 22351 89
all 22352
imp 22353 89
imp 18185 104
imp 22354 22355
all 22356
all 22357
imp 2137 22358
all 22359
imp 2037 104
imp 1978 22361
all 22362
all 22363
ind 2137
spec 2039 5 4558
mp 1978 22366 4558
subst 14263 51 1 18166 22367
intro 22368
intro 22369
gen 22370
gen 22371
mp 22364 22365 22372
= 17 1254
imp 22374 89
imp 498 22375
imp 22376 89
imp 22377 89
all 22378
imp 13779 390
all 22380
all 22381
imp 5307 89
imp 22382 22383
imp 22384 89
imp 22385 89
imp 350 22386
imp 22387 89
imp 22388 89
all 22389
imp 22390 89
imp 22391 89
all 22392
imp 22393 89
= 5 1496
imp 22395 89
imp 17326 22396
imp 22397 89
imp 22398 89
all 22399
imp 22400 89
imp 22394 22401
spec 2108 17 4558
spec 22402 5 22403
mp 22354 22404 4558
= 17 1496
imp 22406 89
imp 17326 22407
imp 22408 89
imp 22409 89
all 22410
= 433 5294
imp 22412 89
all 22413
imp 22414 89
+ 5299 127
= 17 22416
imp 22417 89
all 22418
imp 22419 89
imp 22420 89
imp 22415 22421
imp 22422 89
imp 22423 89
imp 22382 22424
imp 22425 89
imp 22426 89
imp 350 22427
imp 22428 89
imp 22429 89
all 22430
imp 22431 89
imp 22432 89
all 22433
imp 22434 89
imp 7229 390
all 22436
all 22437
imp 13832 89
imp 22438 22439
imp 22440 89
imp 22441 89
imp 350 22442
imp 22443 89
imp 22444 89
all 22445
imp 22446 89
imp 22447 89
all 22448
imp 22449 89
= 5 18340
imp 22451 89
imp 17272 22452
imp 22453 89
imp 22454 89
all 22455
imp 22456 89
imp 22450 22457
spec 2108 112 4558
spec 22458 5 22459
mp 22435 22460 4558
= 19476 1
mp 22406 4558 4558
intro 22463
intro 22464
mp 22408 4558 22465
intro 22466
dne 22467
subst 15906 17 1496 22468 15908
= 19476 18340
imp 17272 14263
imp 1101 22471
imp 17653 104
imp 2459 22473
all 22474
spec 22475 5 4558
spec 22472 1 22476
= 112 1493
imp 22478 89
imp 1136 22479
mp 1136 4558 4558
intro 22481
intro 22482
mp 22480 4558 22483
intro 22484
dne 22485
mp 1136 22477 22486
mp 17326 4558 4558
intro 22488
intro 22489
mp 22408 4558 22490
intro 22491
dne 22492
mp 17326 22487 22493
refl 1493
law 22495
subst 22470 5 1 22494 22496
subst 22462 1496 17 22469 22497
mp 22478 4558 4558
intro 22499
intro 22500
mp 22480 4558 22501
intro 22502
dne 22503
subst 17365 1493 17 22498 22504
mp 15883 4558 22505
intro 22506
gen 22507
mp 22411 22461 22508
intro 22509
dne 22510
mp 37 4558 22511
intro 22512
gen 22513
mp 22379 22405 22514
intro 22515
dne 22516
intro 22517
intro 22518
gen 22519
gen 22520
intro 22521
gen 22522
mp 22360 22373 22523
mp 2138 22330 22524
intro 22525
imp 22379 89
= 112 1496
imp 22528 89
imp 17326 22529
imp 22530 89
imp 22531 89
all 22532
imp 22533 89
s 19476
= 7 22535
imp 22536 89
all 22537
imp 22538 89
* 1 22535
+ 22540 5
= 112 22541
imp 22542 89
all 22543
imp 22544 89
imp 22545 89
imp 22539 22546
imp 22547 89
imp 22548 89
all 22549
imp 13937 89
all 22551
imp 22552 89
all 22553
spec 1286 5 4558
spec 22554 1 22555
spec 1284 112 22556
= 127 18340
imp 22558 89
imp 17272 22559
imp 22560 89
imp 22561 89
all 22562
imp 22563 89
spec 22562 1 4558
= 127 343
imp 22566 89
all 22567
imp 22568 89
imp 22569 89
imp 342 22570
imp 22571 89
= 470 363
imp 22573 89
all 22574
imp 22575 89
imp 22576 89
imp 361 22577
imp 22578 89
= 470 382
imp 22580 89
all 22581
imp 22582 89
imp 22583 89
imp 380 22584
imp 22585 89
imp 22579 22586
imp 466 22587
all 22588
all 22589
= 169 473
imp 22591 89
all 22592
imp 22593 89
+ 478 17
= 127 22595
imp 22596 89
all 22597
imp 22598 89
imp 22599 89
imp 22594 22600
imp 22601 89
imp 22602 89
imp 22590 22603
imp 22604 89
imp 22605 89
imp 22572 22606
imp 22607 89
imp 22608 89
all 22609
imp 22610 89
spec 17324 17 4558
= 338 7513
imp 22613 89
all 22614
imp 22615 89
+ 7518 51
= 112 22617
imp 22618 89
all 22619
imp 22620 89
imp 22621 89
imp 22616 22622
imp 22623 89
* 374 127
s 22625
= 373 22626
imp 22627 89
all 22628
imp 22629 89
* 1 22626
+ 22631 371
= 263 22632
imp 22633 89
all 22634
imp 22635 89
imp 22636 89
imp 22630 22637
imp 22638 89
imp 1669 22639
imp 2068 22640
all 22641
all 22642
imp 22643 22549
imp 22644 89
imp 22645 89
imp 22624 22646
imp 22647 89
spec 22609 5 4558
mp 22624 4558 4558
= 7 1329
imp 22651 89
all 22652
imp 22653 89
+ 8160 5
= 470 22655
imp 22656 89
all 22657
imp 22658 89
imp 22659 89
imp 22654 22660
imp 22661 89
+ 22173 1
= 22663 8170
imp 22664 89
all 22665
imp 22666 89
+ 8175 22172
= 470 22668
imp 22669 89
all 22670
imp 22671 89
imp 22672 89
imp 22667 22673
imp 22674 89
imp 22662 22675
imp 15686 22676
* 374 470
s 22678
= 373 22679
imp 22680 89
all 22681
imp 22682 89
* 1 22679
+ 22684 371
= 499 22685
imp 22686 89
all 22687
imp 22688 89
imp 22689 89
imp 22683 22690
imp 22691 89
imp 1456 22692
imp 7229 22693
all 22694
spec 22695 5 4558
spec 22677 1 22696
= 2876 1109
imp 22698 89
all 22699
imp 22700 89
= 536 5
imp 22702 89
all 22703
imp 22704 89
imp 22705 14051
imp 15654 22706
spec 14779 470 14780
spec 22707 471 22708
mp 2068 22709 4558
spec 102 470 4558
mp 22701 22710 22711
mp 13590 22697 22712
mp 1669 22713 4558
intro 22714
intro 22715
gen 22716
gen 22717
mp 22643 4558 22718
mp 22548 22719 4558
intro 22720
mp 22645 22650 22721
intro 22722
mp 22648 22649 22723
intro 22724
mp 22611 22612 22725
intro 22726
mp 17326 4558 22727
+ 2073 1
* 2283 17
s 22730
= 22729 22731
imp 22732 89
all 22733
imp 22734 89
* 1 22731
+ 22736 2072
= 112 22737
imp 22738 89
all 22739
imp 22740 89
imp 22741 89
imp 22735 22742
imp 22743 89
= 433 22731
imp 22745 89
all 22746
imp 22747 89
+ 22736 127
= 112 22749
imp 22750 89
all 22751
imp 22752 89
imp 22753 89
imp 22748 22754
imp 22755 89
* 5292 112
s 22757
= 395 22758
imp 22759 89
all 22760
imp 22761 89
* 1 22758
+ 22763 263
= 127 22764
imp 22765 89
all 22766
imp 22767 89
imp 22768 89
imp 22762 22769
imp 22770 89
= 7 22758
imp 22772 89
all 22773
imp 22774 89
+ 22763 5
= 127 22776
imp 22777 89
all 22778
imp 22779 89
imp 22780 89
imp 22775 22781
imp 22782 89
imp 22783 17365
imp 22771 22784
* 6008 127
s 22786
= 169 22787
imp 22788 89
all 22789
imp 22790 89
* 1 22787
+ 22792 17
= 263 22793
imp 22794 89
all 22795
imp 22796 89
imp 22797 89
imp 22791 22798
imp 22799 89
= 7 22787
imp 22801 89
all 22802
imp 22803 89
+ 22792 5
= 263 22805
imp 22806 89
all 22807
imp 22808 89
imp 22809 89
imp 22804 22810
imp 22811 89
imp 22812 104
imp 22800 22813
all 22814
imp 22662 104
imp 8168 22816
all 22817
all 22818
= 499 265
imp 22820 89
all 22821
imp 22822 89
imp 22823 89
imp 262 22824
imp 22825 89
= 499 1542
imp 22827 89
all 22828
imp 22829 89
imp 22830 89
imp 1541 22831
imp 22832 89
imp 22833 104
imp 22826 22834
all 22835
all 22836
all 22837
spec 1555 17 4558
spec 22838 5 22839
spec 22819 432 22840
spec 22815 112 22841
spec 22785 1496 22842
mp 22756 22843 4558
= 395 394
imp 22845 89
all 22846
imp 22847 89
= 12578 471
imp 22849 89
all 22850
imp 22851 89
s 19479
= 7 22853
imp 22854 89
all 22855
imp 22856 89
* 1 22853
+ 22858 5
= 127 22859
imp 22860 89
all 22861
imp 22862 89
imp 22863 89
imp 22857 22864
imp 22865 89
+ 473 1
= 22867 22758
imp 22868 89
all 22869
imp 22870 89
+ 22763 472
= 127 22872
imp 22873 89
all 22874
imp 22875 89
imp 22876 89
imp 22871 22877
imp 22878 89
imp 22866 22879
imp 22852 22880
imp 13590 22640
all 22882
spec 22883 127 4558
spec 22881 1 22884
spec 92 432 4558
mp 22848 22885 22886
mp 22548 22887 4558
mp 22744 22844 22888
mp 22528 22728 22889
intro 22890
mp 22531 22565 22891
intro 22892
mp 22564 4558 22893
intro 22894
gen 22895
mp 22550 22557 22896
intro 22897
dne 22898
intro 22899
mp 2052 4558 4558
intro 22901
intro 22902
mp 2054 4558 22903
intro 22904
dne 22905
mp 2052 22900 22906
intro 22907
mp 1701 4558 4558
intro 22909
intro 22910
mp 2054 4558 22911
intro 22912
dne 22913
mp 1701 22908 22914
intro 22915
mp 2055 4558 4558
intro 22917
intro 22918
mp 2057 4558 22919
intro 22920
dne 22921
mp 2055 22916 22922
intro 22923
mp 2057 4558 14564
intro 22925
dne 22926
mp 350 22924 22927
intro 22928
mp 2058 22929 4558
mp 22534 4558 22930
intro 22931
gen 22932
mp 2060 4558 22933
intro 22934
dne 22935
mp 22527 4558 22936
intro 22937
gen 22938
mp 2063 4558 22939
intro 22940
dne 22941
intro 22942
gen 22943
gen 22944
mp 2109 22526 22945
intro 22946
= 5 51
= 17 51
= 433 7513
imp 22950 89
all 22951
imp 22952 89
+ 7518 127
= 112 22954
imp 22955 89
all 22956
imp 22957 89
imp 22958 89
imp 22953 22959
imp 22960 89
imp 7526 15887
imp 22961 22962
= 169 7475
imp 22964 89
all 22965
imp 22966 89
+ 7480 17
= 127 22968
imp 22969 89
all 22970
imp 22971 89
imp 22972 89
imp 22967 22973
imp 22974 89
= 7 7475
imp 22976 89
all 22977
imp 22978 89
+ 7480 5
= 127 22980
imp 22981 89
all 22982
imp 22983 89
imp 22984 89
imp 22979 22985
imp 22986 89
imp 22987 104
imp 22975 22988
all 22989
= 470 1542
imp 22991 89
all 22992
imp 22993 89
imp 22994 89
imp 1541 22995
imp 22996 89
imp 22997 104
imp 7441 22998
all 22999
all 23000
all 23001
spec 1555 5 4558
spec 23002 1 23003
spec 1553 0 23004
spec 22990 17 23005
spec 22963 51 23006
mp 2025 23007 4558
mp 350 23008 4558
intro 23009
mp 2025 4558 4558
intro 23011
intro 23012
mp 2027 4558 23013
intro 23014
dne 23015
mp 2025 23010 23016
intro 23017
mp 1176 4558 4558
intro 23019
intro 23020
mp 2027 4558 23021
intro 23022
dne 23023
mp 1176 23018 23024
intro 23025
mp 2028 4558 4558
intro 23027
intro 23028
mp 2030 4558 23029
intro 23030
dne 23031
mp 2028 23026 23032
intro 23033
mp 2030 4558 14564
intro 23035
dne 23036
mp 350 23034 23037
intro 23038
mp 2031 23039 4558
mp 22949 4558 23040
intro 23041
gen 23042
mp 2033 4558 23043
intro 23044
dne 23045
mp 22948 4558 23046
intro 23047
gen 23048
mp 2036 4558 23049
intro 23050
dne 23051
intro 23052
gen 23053
mp 2040 22947 23054
intro 23055
imp 204 89
spec 1487 1 4558
spec 1486 5 23058
mp 23057 23059 4558
mp 186 4558 23060
intro 23061
dne 23062
intro 23063
gen 23064
gen 23065
mp 2013 23056 23066
intro 23067
imp 1173 1927
= 1929 263
imp 1101 1987
imp 23071 89
imp 23072 89
imp 23070 23073
imp 23074 89
imp 23075 89
all 23076
imp 23077 89
imp 23078 89
all 23079
imp 23080 89
imp 23081 89
all 23082
imp 23083 89
imp 23084 89
all 23085
imp 23086 89
imp 14770 23087
imp 23088 89
imp 23069 23089
imp 23090 89
* 55 51
= 23092 1
+ 0 5
= 23094 5
+ 0 17
= 23096 17
= 23092 5
imp 14774 1927
= 2 112
imp 23100 89
all 23101
imp 23102 89
= 1929 470
imp 1776 1987
imp 23105 89
imp 23106 89
imp 23104 23107
imp 23108 89
imp 23109 89
all 23110
imp 23111 89
imp 23112 89
all 23113
imp 23114 89
imp 23115 89
all 23116
imp 23117 89
imp 23118 89
all 23119
imp 23120 89
imp 23103 23121
imp 23122 89
imp 23099 23123
imp 23124 89
imp 23098 23125
imp 2098 23126
imp 1188 23127
imp 2133 23128
imp 23097 23129
= 1929 112
= 433 0
imp 23132 89
all 23133
imp 23134 89
imp 23135 1927
= 2 127
imp 23137 89
all 23138
imp 23139 89
= 1929 499
imp 2435 1987
imp 23142 89
imp 23143 89
imp 23141 23144
imp 23145 89
imp 23146 89
all 23147
imp 23148 89
imp 23149 89
all 23150
imp 23151 89
imp 23152 89
all 23153
imp 23154 89
imp 23155 89
all 23156
imp 23157 89
imp 23140 23158
imp 23159 89
imp 23136 23160
imp 23161 89
imp 1980 23162
imp 498 23163
imp 1978 23164
imp 17013 23165
imp 23131 23166
all 23167
+ 0 127
= 23169 127
= 395 0
imp 23171 89
all 23172
imp 23173 89
imp 23174 1927
= 2 263
imp 23176 89
all 23177
imp 23178 89
= 1929 274
imp 578 1987
imp 23181 89
imp 23182 89
imp 23180 23183
imp 23184 89
imp 23185 89
all 23186
imp 23187 89
imp 23188 89
all 23189
imp 23190 89
imp 23191 89
all 23192
imp 23193 89
imp 23194 89
all 23195
imp 23196 89
imp 23179 23197
imp 23198 89
imp 23175 23199
imp 23200 89
imp 1980 23201
imp 17326 23202
imp 1978 23203
imp 1954 23204
imp 23170 23205
all 23206
all 23207
= 12578 0
imp 23209 89
all 23210
imp 23211 89
imp 23212 1927
= 2 470
imp 23214 89
all 23215
imp 23216 89
= 1929 291
imp 12612 1987
imp 23219 89
imp 23220 89
imp 23218 23221
imp 23222 89
imp 23223 89
all 23224
imp 23225 89
imp 23226 89
all 23227
imp 23228 89
imp 23229 89
all 23230
imp 23231 89
imp 23232 89
all 23233
imp 23234 89
imp 23217 23235
imp 23236 89
imp 23213 23237
imp 23238 89
imp 1980 23239
imp 498 23240
imp 1978 23241
imp 1101 23242
imp 23070 23243
all 23244
all 23245
all 23246
= 1803 0
imp 23248 89
all 23249
imp 23250 89
imp 23251 320
= 2 499
imp 23253 89
all 23254
imp 23255 89
= 1929 668
imp 1978 1890
imp 23258 89
imp 23259 89
imp 1849 23260
imp 23261 89
imp 23262 89
imp 23257 23263
imp 23264 89
imp 23265 89
all 23266
imp 23267 89
imp 23268 89
all 23269
imp 23270 89
imp 23271 89
all 23272
imp 23273 89
imp 23274 89
all 23275
imp 23276 89
imp 23256 23277
imp 23278 89
imp 23252 23279
imp 23280 89
imp 1802 23281
imp 498 23282
imp 1978 23283
imp 1776 23284
imp 23104 23285
all 23286
all 23287
all 23288
all 23289
spec 17228 0 17229
spec 23290 51 23291
spec 23247 5 23292
spec 23208 1 23293
spec 23168 51 23294
spec 23130 1 23295
spec 3 5 4558
mp 23095 23296 23297
mp 1694 23298 4558
mp 1188 23299 4558
mp 1694 23300 4558
* 237 51
= 23302 1
= 23302 52
refl 23092
law 23305
subst 23304 55 1 21327 23306
subst 23303 52 1 17245 23307
mp 23093 23301 23308
mp 23091 4558 23309
intro 23310
gen 23311
mp 1737 16957 23312
intro 23313
dne 23314
gen 23315
mp 2009 23068 23316
intro 23317
spec 181 470 4558
= 2876 5
imp 23320 89
all 23321
imp 23322 89
= 8200 5
imp 23324 89
all 23325
imp 23326 89
imp 23323 23327
imp 16217 23328
= 8807 17
imp 23330 89
all 23331
imp 23332 89
= 8807 5
imp 23334 89
all 23335
imp 23336 89
imp 108 23337
imp 23333 23338
all 23339
spec 125 471 4558
spec 23340 263 23341
spec 23329 470 23342
mp 1807 23343 4558
mp 1813 23344 21960
mp 17148 23319 23345
intro 23346
dne 23347
intro 23348
mp 1808 4558 23349
= 13240 291
imp 17653 502
imp 23352 89
imp 23353 89
imp 15229 23354
imp 23355 89
imp 23356 89
imp 12612 23357
imp 23358 89
imp 23359 89
imp 23351 23360
imp 23361 89
imp 23362 89
all 23363
imp 23364 89
imp 23365 89
all 23366
imp 23367 89
imp 23368 89
all 23369
imp 23370 89
spec 1908 112 4558
= 13340 274
= 1803 553
imp 23374 89
all 23375
imp 23376 89
+ 558 499
= 17 23378
imp 23379 89
all 23380
imp 23381 89
imp 23382 89
imp 23377 23383
imp 23384 89
imp 23385 89
imp 550 23386
imp 23387 89
imp 23388 89
imp 350 23389
imp 23390 89
imp 23391 89
all 23392
imp 23393 89
imp 23394 89
all 23395
imp 23396 89
imp 19754 89
imp 17272 23398
imp 23399 89
imp 23400 89
imp 2178 23401
imp 23402 89
imp 23403 89
imp 23397 23404
imp 23405 89
imp 23406 89
imp 23373 23407
imp 23408 89
imp 23409 89
all 23410
imp 23411 89
imp 23412 89
all 23413
imp 23414 89
spec 23369 17 4558
= 12346 499
= 12578 671
imp 23418 89
all 23419
imp 23420 89
+ 676 470
= 17 23422
imp 23423 89
all 23424
imp 23425 89
imp 23426 89
imp 23421 23427
imp 23428 89
imp 23429 89
imp 2167 23430
imp 23431 89
imp 23432 89
imp 350 23433
imp 23434 89
imp 23435 89
all 23436
imp 23437 89
imp 23438 89
all 23439
imp 23440 89
imp 19746 89
imp 17326 23442
imp 23443 89
imp 23444 89
imp 1776 23445
imp 23446 89
imp 23447 89
imp 23441 23448
imp 23449 89
imp 23450 89
imp 23417 23451
imp 23452 89
imp 23453 89
all 23454
imp 23455 89
spec 23413 5 4558
spec 23454 1 4558
mp 1741 4558 4558
mp 1776 4558 4558
mp 1800 4558 4558
mp 1802 22236 4558
intro 23462
mp 2257 23461 23463
intro 23464
mp 2374 23460 23465
intro 23466
mp 2377 23459 23467
intro 23468
mp 2380 23458 23469
intro 23470
mp 23456 23457 23471
intro 23472
mp 23415 23416 23473
intro 23474
mp 23371 23372 23475
intro 23476
intro 23477
mp 1911 23350 23478
intro 23479
intro 23480
intro 23481
intro 23482
intro 23483
intro 23484
gen 23485
gen 23486
gen 23487
gen 23488
gen 23489
gen 23490
gen 23491
mp 1926 23318 23492
intro 23493
imp 2064 89
all 23495
imp 23496 89
imp 1738 23497
all 23498
imp 2037 89
all 23500
imp 23501 89
ind 1738
spec 23500 51 4558
mp 1188 23504 4558
intro 23505
mp 23502 23503 23506
imp 18185 89
all 23508
imp 23509 89
spec 23508 58 4558
* 394 112
s 23512
+ 23513 1
= 23514 3449
imp 23515 89
all 23516
imp 23517 89
+ 3454 23512
= 17 23519
imp 23520 89
all 23521
imp 23522 89
imp 23523 89
imp 23518 23524
imp 23525 89
imp 23526 89
imp 18174 23527
imp 23528 89
imp 23529 89
imp 350 23530
imp 23531 89
imp 23532 89
all 23533
imp 23534 89
imp 23535 89
all 23536
imp 23537 89
imp 2098 23538
spec 1734 5 4558
spec 23539 1 23540
mp 1694 23541 4558
mp 1732 23511 23542
intro 23543
mp 23510 4558 23544
intro 23545
gen 23546
mp 1737 4558 23547
intro 23548
dne 23549
intro 23550
gen 23551
mp 23499 23507 23552
mp 1739 23494 23553
intro 23554
* 394 127
s 23556
+ 23557 1
= 23558 3449
imp 23559 89
all 23560
imp 23561 89
+ 3454 23556
= 17 23563
imp 23564 89
all 23565
imp 23566 89
imp 23567 89
imp 23562 23568
imp 23569 89
imp 23570 89
imp 18174 23571
imp 23572 89
imp 23573 89
imp 350 23574
imp 23575 89
imp 23576 89
all 23577
imp 23578 89
imp 23579 89
all 23580
imp 23581 89
* 471 263
s 23583
+ 23584 1
= 23585 5294
imp 23586 89
all 23587
imp 23588 89
+ 5299 23583
= 17 23590
imp 23591 89
all 23592
imp 23593 89
imp 23594 89
imp 23589 23595
imp 23596 89
imp 23597 89
imp 22382 23598
imp 23599 89
imp 23600 89
imp 350 23601
imp 23602 89
imp 23603 89
all 23604
imp 23605 89
imp 23606 89
all 23607
imp 23608 89
imp 23597 13813
imp 23610 89
imp 23611 89
all 23612
imp 23613 89
imp 23614 89
all 23615
* 256 17
spec 13844 23617 13846
* 1109 470
s 23619
+ 23620 1
= 23621 6010
imp 23622 89
all 23623
imp 23624 89
+ 6015 23619
= 17 23626
imp 23627 89
all 23628
imp 23629 89
imp 23630 89
imp 23625 23631
imp 23632 89
imp 23633 89
imp 22438 23634
imp 23635 89
imp 23636 89
imp 350 23637
imp 23638 89
imp 23639 89
all 23640
imp 23641 89
imp 23642 89
all 23643
imp 23644 89
* 275 499
s 23646
+ 23647 1
= 23648 7257
imp 23649 89
all 23650
imp 23651 89
+ 7262 23646
= 17 23653
imp 23654 89
all 23655
imp 23656 89
imp 23657 89
imp 23652 23658
imp 23659 89
imp 23660 89
imp 15789 23661
imp 23662 89
imp 23663 89
imp 350 23664
imp 23665 89
imp 23666 89
all 23667
imp 23668 89
imp 23669 89
all 23670
imp 23671 89
= 263 382
imp 23673 89
all 23674
imp 23675 89
imp 23676 89
imp 380 23677
imp 23678 89
imp 13937 23679
imp 7229 23680
all 23681
all 23682
= 112 23626
imp 23684 89
all 23685
imp 23686 89
imp 23687 89
imp 23625 23688
imp 23689 89
imp 23690 89
imp 23683 23691
imp 23692 89
imp 23693 89
imp 13930 23694
imp 23695 89
imp 23696 89
all 23697
imp 23698 89
spec 23670 5 4558
spec 23697 1 4558
= 373 13993
imp 23702 89
all 23703
imp 23704 89
+ 13998 371
= 470 23706
imp 23707 89
all 23708
imp 23709 89
imp 23710 89
imp 23705 23711
imp 23712 89
spec 14041 58 14046
mp 14011 23714 14059
= 22663 7554
imp 23716 89
all 23717
imp 23718 89
+ 7559 22172
= 499 23720
imp 23721 89
all 23722
imp 23723 89
imp 23724 89
imp 23719 23725
imp 23726 89
imp 14076 23727
imp 14064 23728
= 373 14092
imp 23730 89
all 23731
imp 23732 89
+ 14097 371
= 274 23734
imp 23735 89
all 23736
imp 23737 89
imp 23738 89
imp 23733 23739
imp 23740 89
imp 1622 23741
imp 1074 23742
all 23743
spec 23744 5 4558
spec 23729 1 23745
mp 466 23746 4558
mp 7242 23747 14255
mp 23713 23715 23748
intro 23749
mp 466 23750 14278
mp 389 4558 23751
intro 23752
* 6 17
s 23754
+ 23755 1
= 23756 14287
imp 23757 89
all 23758
imp 23759 89
+ 14292 23754
= 263 23761
imp 23762 89
all 23763
imp 23764 89
imp 23765 89
imp 23760 23766
imp 23767 89
+ 1751 1
= 23769 14306
imp 23770 89
all 23771
imp 23772 89
+ 14311 1750
= 263 23774
imp 23775 89
all 23776
imp 23777 89
imp 23778 89
imp 23773 23779
imp 23780 89
subst 23781 470 1 14486 4558
subst 23768 499 5 14304 23782
mp 389 4558 23783
intro 23784
mp 13991 23753 23785
intro 23786
dne 23787
intro 23788
intro 23789
gen 23790
gen 23791
mp 22382 4558 23792
mp 23597 23793 4558
intro 23794
mp 23600 13989 23795
intro 23796
mp 23603 23701 23797
intro 23798
mp 23699 23700 23799
intro 23800
intro 23801
mp 23610 4558 14510
intro 23803
dne 23804
mp 13812 23802 23805
intro 23806
mp 23597 4558 4558
intro 23808
intro 23809
mp 23610 4558 23810
intro 23811
dne 23812
mp 23597 23807 23813
intro 23814
mp 23611 23815 4558
mp 23672 4558 23816
intro 23817
gen 23818
mp 23613 4558 23819
intro 23820
dne 23821
mp 23645 4558 23822
intro 23823
gen 23824
mp 23616 23618 23825
intro 23826
dne 23827
intro 23828
mp 1684 4558 14540
intro 23830
dne 23831
mp 1603 23829 23832
intro 23833
mp 1682 4558 4558
intro 23835
intro 23836
mp 1684 4558 23837
intro 23838
dne 23839
mp 1682 23834 23840
intro 23841
mp 1685 4558 4558
intro 23843
intro 23844
mp 1687 4558 23845
intro 23846
dne 23847
mp 1685 23842 23848
intro 23849
mp 1687 4558 14564
intro 23851
dne 23852
mp 350 23850 23853
intro 23854
mp 1688 23855 4558
mp 23609 4558 23856
intro 23857
gen 23858
mp 1690 4558 23859
intro 23860
dne 23861
mp 23582 4558 23862
intro 23863
gen 23864
mp 1693 4558 23865
intro 23866
dne 23867
intro 23868
gen 23869
gen 23870
mp 1735 23555 23871
intro 23872
= 7 7580
imp 23874 89
all 23875
imp 23876 89
+ 7585 5
= 274 23878
imp 23879 89
all 23880
imp 23881 89
imp 23882 89
imp 23877 23883
imp 23884 89
imp 23885 89
all 23886
imp 1654 89
all 23888
imp 23889 89
= 668 363
imp 23891 89
all 23892
imp 23893 89
imp 23894 89
imp 361 23895
imp 23896 89
imp 23897 89
all 23898
imp 23899 89
all 23900
spec 1286 470 4558
spec 23901 263 23902
spec 23890 5 23903
* 432 274
s 23905
= 7 23906
imp 23907 89
all 23908
imp 23909 89
* 1 23906
+ 23911 5
= 291 23912
imp 23913 89
all 23914
imp 23915 89
imp 23916 89
imp 23910 23917
imp 23918 89
* 432 470
s 23920
= 169 23921
imp 23922 89
all 23923
imp 23924 89
* 1 23921
+ 23926 17
= 499 23927
imp 23928 89
all 23929
imp 23930 89
imp 23931 89
imp 23925 23932
imp 23933 89
= 7 23921
imp 23935 89
all 23936
imp 23937 89
+ 23926 5
= 499 23939
imp 23940 89
all 23941
imp 23942 89
imp 23943 89
imp 23938 23944
imp 23945 89
imp 23946 104
imp 23934 23947
* 394 499
s 23949
= 169 23950
imp 23951 89
all 23952
imp 23953 89
* 1 23950
+ 23955 17
= 274 23956
imp 23957 89
all 23958
imp 23959 89
imp 23960 89
imp 23954 23961
imp 23962 89
= 7 23950
imp 23964 89
all 23965
imp 23966 89
+ 23955 5
= 274 23968
imp 23969 89
all 23970
imp 23971 89
imp 23972 89
imp 23967 23973
imp 23974 89
imp 23975 104
imp 23963 23976
all 23977
* 256 274
s 23979
= 169 23980
imp 23981 89
all 23982
imp 23983 89
* 1 23980
+ 23985 17
= 291 23986
imp 23987 89
all 23988
imp 23989 89
imp 23990 89
imp 23984 23991
imp 23992 89
= 7 23980
imp 23994 89
all 23995
imp 23996 89
+ 23985 5
= 291 23998
imp 23999 89
all 24000
imp 24001 89
imp 24002 89
imp 23997 24003
imp 24004 89
imp 24005 104
imp 23993 24006
all 24007
all 24008
= 668 265
imp 24010 89
all 24011
imp 24012 89
imp 24013 89
imp 262 24014
imp 24015 89
= 668 1542
imp 24017 89
all 24018
imp 24019 89
imp 24020 89
imp 1541 24021
imp 24022 89
imp 24023 104
imp 24016 24024
all 24025
all 24026
all 24027
spec 1555 263 4558
spec 24028 127 24029
spec 24009 17 24030
spec 23978 1 24031
spec 23948 5 24032
imp 23919 23946
imp 2217 24034
imp 1607 14138
all 24036
spec 24037 17 4558
spec 24035 1 24038
mp 2550 24039 4558
mp 23885 24040 4558
mp 22662 24033 24041
mp 8168 24042 4558
subst 23919 1 5 24043 4558
mp 7593 4558 24044
intro 24045
gen 24046
mp 23887 23904 24047
intro 24048
dne 24049
intro 24050
intro 24051
intro 24052
gen 24053
gen 24054
gen 24055
gen 24056
gen 24057
gen 24058
gen 24059
mp 1679 23873 24060
intro 24061
imp 1313 1235
imp 1196 24063
all 24064
+ 9608 1
= 24066 5
imp 24067 89
all 24068
imp 24069 89
imp 24070 89
imp 24065 24071
imp 24072 89
imp 24073 89
imp 1196 24074
imp 24075 89
imp 24076 89
all 24077
+ 828 1
= 24079 5
imp 24080 89
all 24081
imp 24082 89
imp 24083 89
imp 1238 24084
imp 24085 89
imp 24086 89
imp 1196 24087
imp 24088 89
imp 24089 89
all 24090
imp 24091 89
spec 1248 113 4558
spec 24092 5 24093
imp 1654 370
imp 2068 24095
all 24096
all 24097
imp 24098 89
imp 2121 24099
imp 24100 89
imp 24101 89
all 24102
imp 24103 89
imp 24104 89
all 24105
imp 24106 89
imp 1622 1575
imp 1607 24108
all 24109
all 24110
imp 24111 89
all 24112
= 12547 5
imp 24114 89
all 24115
imp 24116 89
imp 15900 1235
imp 1196 24118
all 24119
= 1809 5
imp 24121 89
all 24122
imp 24123 89
imp 1654 1575
imp 2068 24125
all 24126
all 24127
imp 24128 89
all 24129
imp 24130 89
imp 24124 24131
imp 24120 24132
imp 1196 24133
imp 14137 1575
imp 1441 24135
all 24136
all 24137
imp 24138 89
all 24139
imp 24140 89
imp 23323 24141
imp 1238 24142
imp 1196 24143
all 24144
= 541 1449
imp 24146 89
all 24147
imp 24148 89
imp 24149 89
imp 1447 24150
imp 24151 89
imp 24152 1575
imp 1441 24153
all 24154
all 24155
imp 24156 89
all 24157
imp 24158 89
imp 22705 24159
imp 1238 24160
imp 1196 24161
all 24162
all 24163
spec 1588 127 4558
spec 24164 112 24165
spec 24145 17 24166
spec 24134 1 24167
mp 1196 24168 4558
mp 24065 24169 4558
= 12547 9608
imp 24171 89
all 24172
imp 24173 89
= 1809 828
imp 24175 89
all 24176
imp 24177 89
imp 24083 24124
imp 24178 24179
= 2876 17
imp 24181 89
all 24182
imp 24183 89
imp 108 23323
imp 24184 24185
all 24186
spec 125 127 4558
spec 24187 19632 24188
spec 24180 1 24189
= 19632 19632
spec 24172 5 4558
refl 19632
law 24193
mp 24191 24192 24194
intro 24195
mp 24174 24190 24196
mp 24070 24197 4558
mp 24117 24170 24198
imp 14137 370
imp 466 24200
all 24201
all 24202
imp 24203 89
imp 5556 24204
imp 24205 89
imp 24206 89
all 24207
imp 24208 89
imp 24209 89
all 24210
imp 24211 89
= 433 23513
imp 24213 89
all 24214
imp 24215 89
* 1 23513
+ 24217 127
= 5 24218
imp 24219 89
all 24220
imp 24221 89
imp 24222 89
imp 24216 24223
imp 24224 89
= 127 7235
imp 24226 89
all 24227
imp 24228 89
imp 24229 89
imp 7233 24230
imp 24231 89
= 112 7235
imp 24233 89
all 24234
imp 24235 89
imp 24236 89
imp 7233 24237
imp 24238 89
imp 24232 24239
imp 2068 24240
all 24241
all 24242
imp 24243 89
imp 24225 24244
imp 24245 89
imp 24246 89
all 24247
imp 15900 1361
imp 1196 24249
all 24250
= 8 470
imp 24252 89
all 24253
imp 24254 89
imp 24255 1427
imp 1196 24256
all 24257
* 471 127
s 24259
= 169 24260
imp 24261 89
all 24262
imp 24263 89
* 1 24260
+ 24265 17
= 5 24266
imp 24267 89
all 24268
imp 24269 89
imp 24270 89
imp 24264 24271
imp 24272 89
= 263 1449
imp 24274 89
all 24275
imp 24276 89
imp 24277 89
imp 1447 24278
imp 24279 89
imp 24280 1463
imp 466 24281
all 24282
all 24283
imp 24284 89
imp 24273 24285
imp 24286 89
imp 24287 89
all 24288
imp 24289 89
imp 1231 24290
imp 24258 24291
imp 1423 24292
imp 1231 1317
imp 1196 24294
all 24295
= 5 8161
imp 24297 89
all 24298
imp 24299 89
imp 24300 89
imp 8159 24301
imp 24302 89
= 470 1615
imp 24304 89
all 24305
imp 24306 89
imp 24307 89
imp 1613 24308
imp 24309 89
= 112 1615
imp 24311 89
all 24312
imp 24313 89
imp 24314 89
imp 1613 24315
imp 24316 89
imp 24310 24317
imp 1441 24318
all 24319
all 24320
imp 24321 89
imp 24303 24322
imp 24323 89
imp 24324 89
all 24325
imp 24326 89
imp 1313 24327
imp 24296 24328
imp 1309 24329
all 24330
spec 1479 1 4558
spec 1478 5 24332
spec 24331 112 24333
spec 24293 17 24334
mp 1192 24335 4558
mp 24251 24336 4558
= 24079 17
imp 24338 89
all 24339
imp 24340 89
= 113 828
imp 24342 89
all 24343
imp 24344 89
= 128 2793
imp 24346 89
all 24347
imp 24348 89
+ 2793 1
= 24350 5
imp 24351 89
all 24352
imp 24353 89
imp 24354 1560
imp 24349 24355
= 12547 17
imp 24357 89
all 24358
imp 24359 89
imp 108 24117
imp 24360 24361
all 24362
spec 125 17 4558
spec 24363 9608 24364
spec 24356 5 24365
+ 17 263
= 24367 9608
spec 24343 263 4558
+ 1 112
= 113 24370
spec 15 17 4558
spec 24371 263 24372
mp 24368 24369 24373
intro 24374
mp 24345 24366 24375
mp 24341 24376 4558
mp 117 24337 24377
= 12578 1111
imp 24379 89
all 24380
imp 24381 89
+ 1116 470
= 17 24383
imp 24384 89
all 24385
imp 24386 89
imp 24387 89
imp 24382 24388
imp 24389 89
imp 14160 370
imp 1105 24391
all 24392
all 24393
imp 24394 89
imp 24390 24395
imp 24396 89
imp 24397 89
all 24398
imp 24399 89
imp 24400 89
all 24401
imp 24402 89
spec 24401 1 4558
imp 1654 24239
imp 2068 24405
all 24406
all 24407
imp 24408 89
imp 24225 24409
imp 24410 89
spec 24207 17 4558
mp 24225 4558 4558
= 263 14069
imp 24414 89
all 24415
imp 24416 89
imp 24417 89
imp 14068 24418
imp 24419 89
= 127 14069
imp 24421 89
all 24422
imp 24423 89
imp 24424 89
imp 14068 24425
imp 24426 89
imp 24420 24427
imp 15654 24428
= 263 1615
imp 24430 89
all 24431
imp 24432 89
imp 24433 89
imp 1613 24434
imp 24435 89
imp 24310 24436
imp 1105 24437
all 24438
spec 24439 5 4558
spec 24429 1 24440
mp 2068 24441 4558
* 256 291
s 24443
= 7 24444
imp 24445 89
all 24446
imp 24447 89
* 1 24444
+ 24449 5
= 668 24450
imp 24451 89
all 24452
imp 24453 89
imp 24454 89
imp 24448 24455
imp 24456 89
imp 24457 24420
imp 15654 24458
imp 14160 24310
imp 1105 24460
all 24461
spec 24462 5 4558
spec 24459 1 24463
mp 2068 24464 4558
mp 1654 24465 4558
mp 24232 24442 24466
intro 24467
intro 24468
gen 24469
gen 24470
mp 24408 24413 24471
intro 24472
mp 24411 24412 24473
intro 24474
mp 24209 24404 24475
intro 24476
intro 24477
mp 24243 4558 4558
intro 24479
intro 24480
mp 24245 4558 24481
intro 24482
dne 24483
mp 24243 24478 24484
intro 24485
intro 24413
intro 24487
mp 24245 4558 24488
intro 24489
dne 24490
mp 24225 24486 24491
intro 24492
mp 24246 24493 4558
mp 24403 4558 24494
intro 24495
gen 24496
mp 24248 24378 24497
intro 24498
dne 24499
mp 24212 4558 24500
intro 24501
gen 24502
mp 24113 24199 24503
intro 24504
dne 24505
intro 24506
mp 24070 4558 4558
intro 24508
intro 24509
mp 24072 4558 24510
intro 24511
dne 24512
mp 24070 24507 24513
intro 24514
mp 24065 4558 4558
intro 24516
intro 24517
mp 24072 4558 24518
intro 24519
dne 24520
mp 24065 24515 24521
intro 24522
mp 24073 4558 4558
intro 24524
intro 24525
mp 24075 4558 24526
intro 24527
dne 24528
mp 24073 24523 24529
intro 24530
mp 1196 4558 4558
intro 24532
intro 24533
mp 24075 4558 24534
intro 24535
dne 24536
mp 1196 24531 24537
intro 24538
mp 24076 24539 4558
mp 24107 4558 24540
intro 24541
gen 24542
mp 24078 24094 24543
intro 24544
dne 24545
gen 24546
gen 24547
gen 24548
gen 24549
mp 1639 24062 24550
intro 24551
= 169 127
imp 24553 89
all 24554
imp 24555 89
imp 1622 24239
imp 24556 24557
all 24558
all 24559
imp 24560 89
all 24561
imp 24562 89
imp 1231 24563
all 24564
spec 24564 5 4558
spec 92 5 4558
mp 16962 24566 24567
intro 24568
= 169 432
imp 24570 89
all 24571
imp 24572 89
imp 24573 24557
all 24574
all 24575
imp 24576 89
all 24577
imp 24578 89
imp 1368 24579
imp 24564 24580
all 24581
imp 1173 1576
all 24583
all 24584
imp 24585 89
all 24586
imp 24587 89
imp 14770 24588
ind 24564
= 0 363
imp 24591 89
all 24592
imp 24593 89
imp 24594 89
imp 361 24595
imp 24596 89
imp 7242 24597
imp 1173 24598
all 24599
all 24600
spec 24586 0 4558
mp 24601 24602 14792
intro 24603
intro 24604
mp 24589 24590 24605
mp 1231 4558 4558
= 169 394
imp 24608 89
all 24609
imp 24610 89
imp 1654 1463
imp 24611 24612
all 24613
all 24614
imp 24615 89
all 24616
imp 24617 89
imp 14076 89
all 24619
imp 1622 89
all 24621
imp 24622 89
= 291 363
imp 24624 89
all 24625
imp 24626 89
imp 24627 89
imp 361 24628
imp 24629 89
imp 24630 89
all 24631
imp 24632 89
all 24633
spec 1286 263 4558
spec 24634 127 24635
spec 24623 5 24636
imp 14137 24317
imp 1698 24638
all 24639
all 24640
imp 24641 89
all 24642
imp 24643 89
= 5 7631
imp 24645 89
all 24646
imp 24647 89
imp 24648 89
imp 7629 24649
imp 24650 89
imp 24436 24317
imp 1607 24652
all 24653
all 24654
imp 24655 89
imp 24651 24656
imp 24657 89
imp 24658 89
all 24659
= 231 263
imp 24661 89
all 24662
imp 24663 89
= 59 470
imp 24665 89
all 24666
imp 24667 89
imp 15900 24668
imp 1196 24669
all 24670
= 5 7793
imp 24672 89
all 24673
imp 24674 89
imp 24675 89
imp 7791 24676
imp 24677 89
= 470 1647
imp 24679 89
all 24680
imp 24681 89
imp 24682 89
imp 1645 24683
imp 24684 89
= 112 1647
imp 24686 89
all 24687
imp 24688 89
imp 24689 89
imp 1645 24690
imp 24691 89
imp 24685 24692
imp 2068 24693
all 24694
all 24695
imp 24696 89
imp 24678 24697
imp 24698 89
imp 24699 89
all 24700
imp 24701 89
imp 15900 24702
imp 24671 24703
imp 24664 24704
= 231 470
imp 24706 89
all 24707
imp 24708 89
= 59 499
imp 24710 89
all 24711
imp 24712 89
imp 1231 24713
imp 1196 24714
all 24715
= 5 7586
imp 24717 89
all 24718
imp 24719 89
imp 24720 89
imp 7584 24721
imp 24722 89
= 499 14130
imp 24724 89
all 24725
imp 24726 89
imp 24727 89
imp 14128 24728
imp 24729 89
= 112 14130
imp 24731 89
all 24732
imp 24733 89
imp 24734 89
imp 14128 24735
imp 24736 89
imp 24730 24737
imp 1441 24738
all 24739
all 24740
imp 24741 89
imp 24723 24742
imp 24743 89
imp 24744 89
all 24745
imp 24746 89
imp 24255 24747
imp 24716 24748
imp 24709 24749
all 24750
= 274 1449
imp 24752 89
all 24753
imp 24754 89
imp 24755 89
imp 1447 24756
imp 24757 89
imp 24758 1463
imp 1441 24759
all 24760
all 24761
imp 24762 89
imp 1437 24763
imp 24764 89
imp 24765 89
all 24766
imp 24767 89
imp 1231 24768
imp 1430 24769
imp 1423 24770
all 24771
all 24772
spec 1479 5 4558
spec 24773 112 24774
spec 24751 17 24775
spec 24705 1 24776
mp 1309 24777 4558
= 8 499
imp 24779 89
all 24780
imp 24781 89
imp 24782 24668
imp 1196 24783
spec 24784 1 4558
mp 1196 24785 4558
imp 24117 108
imp 15048 24787
spec 125 1 4558
spec 124 112 24789
spec 24788 263 24790
mp 1313 24791 4558
mp 12587 24792 4558
mp 24255 24786 24793
intro 24794
intro 24795
gen 24796
mp 1320 24778 24797
= 2876 127
imp 24799 89
all 24800
imp 24801 89
imp 22705 108
imp 14262 24803
spec 124 470 24789
spec 24804 112 24805
imp 8007 8145
= 8 291
imp 24808 89
all 24809
imp 24810 89
imp 1654 24811
all 24812
= 8 668
imp 24814 89
all 24815
imp 24816 89
imp 23897 24817
all 24818
all 24819
spec 1484 470 4558
spec 24820 263 24821
spec 24813 17 24822
spec 24807 1 24823
mp 14076 24824 4558
mp 24782 24806 24825
mp 24802 24826 4558
mp 1313 24798 24827
imp 14160 24692
imp 13590 24829
all 24830
all 24831
imp 24832 89
all 24833
imp 24834 89
spec 24833 1 4558
= 5 263
imp 24837 89
= 273 499
imp 24839 89
all 24840
imp 24841 89
= 470 23998
imp 24843 89
all 24844
imp 24845 89
imp 24846 89
imp 23997 24847
imp 24848 89
= 127 23998
imp 24850 89
all 24851
imp 24852 89
imp 24853 89
imp 23997 24854
imp 24855 89
imp 24849 24856
imp 24842 24857
= 263 14130
imp 24859 89
all 24860
imp 24861 89
imp 24862 89
imp 14128 24863
imp 24864 89
imp 24730 24865
imp 466 24866
all 24867
spec 24868 5 4558
spec 24858 1 24869
mp 1607 24870 4558
* 256 668
s 24872
= 7 24873
imp 24874 89
all 24875
imp 24876 89
* 1 24873
+ 24878 5
= 541 24879
imp 24880 89
all 24881
imp 24882 89
imp 24883 89
imp 24877 24884
imp 24885 89
imp 24886 24849
imp 24842 24887
imp 12896 24730
imp 466 24889
all 24890
spec 24891 5 4558
spec 24888 1 24892
mp 1607 24893 4558
mp 14137 24894 4558
mp 24436 24871 24895
intro 24896
spec 14266 263 14267
spec 14273 263 14274
mp 1698 24899 4558
mp 12561 24898 24900
mp 24838 24901 4558
mp 1607 24897 24902
mp 24317 4558 24903
intro 24904
* 6 274
s 24906
= 169 24907
imp 24908 89
all 24909
imp 24910 89
* 1 24907
+ 24912 17
= 127 24913
imp 24914 89
all 24915
imp 24916 89
imp 24917 89
imp 24911 24918
imp 24919 89
subst 14301 5 263 4558 14303
* 471 291
s 24922
= 7 24923
imp 24924 89
all 24925
imp 24926 89
* 1 24923
+ 24928 5
= 668 24929
imp 24930 89
all 24931
imp 24932 89
imp 24933 89
imp 24927 24934
imp 24935 89
* 1109 274
s 24937
= 7 24938
imp 24939 89
all 24940
imp 24941 89
* 1 24938
+ 24943 5
= 127 24944
imp 24945 89
all 24946
imp 24947 89
imp 24948 89
imp 24942 24949
imp 24950 89
= 433 24923
imp 24952 89
all 24953
imp 24954 89
+ 24928 127
= 668 24956
imp 24957 89
all 24958
imp 24959 89
imp 24960 89
imp 24955 24961
imp 24962 89
= 395 12476
imp 24964 89
all 24965
imp 24966 89
+ 12481 263
= 541 24968
imp 24969 89
all 24970
imp 24971 89
imp 24972 89
imp 24967 24973
imp 24974 89
imp 12489 17365
imp 24975 24976
= 169 2962
imp 24978 89
all 24979
imp 24980 89
+ 2967 17
= 310 24982
imp 24983 89
all 24984
imp 24985 89
imp 24986 89
imp 24981 24987
imp 24988 89
imp 2975 104
imp 24989 24990
all 24991
* 256 310
s 24993
= 169 24994
imp 24995 89
all 24996
imp 24997 89
* 1 24994
+ 24999 17
= 299 25000
imp 25001 89
all 25002
imp 25003 89
imp 25004 89
imp 24998 25005
imp 25006 89
= 7 24994
imp 25008 89
all 25009
imp 25010 89
+ 24999 5
= 299 25012
imp 25013 89
all 25014
imp 25015 89
imp 25016 89
imp 25011 25017
imp 25018 89
imp 25019 104
imp 25007 25020
all 25021
all 25022
= 586 265
imp 25024 89
all 25025
imp 25026 89
imp 25027 89
imp 262 25028
imp 25029 89
= 586 1542
imp 25031 89
all 25032
imp 25033 89
imp 25034 89
imp 1541 25035
imp 25036 89
imp 25037 104
imp 25030 25038
all 25039
all 25040
all 25041
spec 1555 291 4558
spec 25042 274 25043
spec 25023 263 25044
spec 24992 112 25045
spec 24977 1 25046
mp 24963 25047 4558
mp 24936 25048 4558
subst 24951 112 1 25049 4558
intro 25050
* 6 668
s 25052
= 169 25053
imp 25054 89
all 25055
imp 25056 89
* 1 25053
+ 25058 17
= 541 25059
imp 25060 89
all 25061
imp 25062 89
imp 25063 89
imp 25057 25064
imp 25065 89
subst 22057 263 5 24921 22106
subst 25066 5 263 25067 4558
mp 24936 25051 25068
subst 24920 263 5 24921 25069
mp 24317 4558 25070
intro 25071
mp 24838 24905 25072
intro 25073
dne 25074
intro 25075
intro 25076
gen 25077
gen 25078
mp 24641 24836 25079
intro 25080
intro 25081
mp 24655 4558 4558
intro 25083
intro 25084
mp 24657 4558 25085
intro 25086
dne 25087
mp 24655 25082 25088
intro 25089
mp 24651 4558 4558
intro 25091
intro 25092
mp 24657 4558 25093
intro 25094
dne 25095
mp 24651 25090 25096
intro 25097
mp 24658 25098 4558
mp 24835 4558 25099
intro 25100
gen 25101
mp 24660 24828 25102
intro 25103
dne 25104
mp 24644 4558 25105
intro 25106
gen 25107
mp 24620 24637 25108
intro 25109
dne 25110
mp 24618 4558 25111
intro 25112
gen 25113
mp 24562 24607 25114
intro 25115
dne 25116
intro 25117
= 25 168
imp 25119 89
all 25120
imp 25121 89
imp 186 108
imp 25122 25123
spec 124 193 24789
spec 25124 17 25125
spec 102 1 4558
mp 102 25126 25127
mp 1368 25128 4558
mp 1231 25118 25129
intro 25130
intro 25131
gen 25132
mp 24582 24606 25133
mp 24565 24569 25134
intro 25135
intro 25136
intro 25137
gen 25138
gen 25139
gen 25140
gen 25141
mp 1589 24552 25142
intro 25143
+ 1400 5
= 25145 263
imp 25146 89
all 25147
imp 25148 89
imp 25149 89
imp 1541 25150
imp 25151 89
+ 1400 17
= 25153 263
imp 25154 89
all 25155
imp 25156 89
imp 25157 89
imp 262 25158
imp 25159 89
* 7625 1
+ 25161 112
= 25162 470
imp 25163 89
all 25164
imp 25165 89
imp 25166 89
imp 7951 25167
imp 25168 89
+ 25161 5
= 25170 470
imp 25171 89
all 25172
imp 25173 89
imp 25174 89
imp 8011 25175
imp 25176 89
imp 25177 14263
imp 25169 25178
* 7787 1
+ 25180 17
= 25181 499
imp 25182 89
all 25183
imp 25184 89
imp 25185 89
imp 7791 25186
imp 25187 89
= 7 7787
imp 25189 89
all 25190
imp 25191 89
+ 25180 5
= 25193 499
imp 25194 89
all 25195
imp 25196 89
imp 25197 89
imp 25192 25198
imp 25199 89
imp 25200 104
imp 25188 25201
all 25202
= 1512 274
imp 25204 89
all 25205
imp 25206 89
imp 25207 89
imp 1511 25208
imp 25209 89
= 1255 274
imp 25211 89
all 25212
imp 25213 89
imp 25214 89
imp 1253 25215
imp 25216 89
imp 25217 104
imp 25210 25218
all 25219
all 25220
spec 1531 127 4558
spec 25221 356 25222
spec 25203 5 25223
spec 25179 1 25224
imp 8019 25177
* 1443 1
+ 25227 5
= 25228 499
imp 25229 89
all 25230
imp 25231 89
imp 25232 89
imp 1447 25233
imp 25234 89
imp 1456 25235
all 25236
= 274 363
imp 25238 89
all 25239
imp 25240 89
imp 25241 89
imp 361 25242
imp 25243 89
= 1269 274
imp 25245 89
all 25246
imp 25247 89
imp 25248 89
imp 361 25249
imp 25250 89
imp 25244 25251
all 25252
all 25253
spec 1536 127 4558
spec 25254 112 25255
spec 25237 17 25256
spec 25226 5 25257
mp 272 25258 4558
mp 25160 25225 25259
spec 25226 1 25257
mp 1549 25261 4558
mp 25152 25260 25262
intro 25263
intro 25264
gen 25265
gen 25266
gen 25267
gen 25268
gen 25269
mp 1556 25144 25270
intro 25271
mp 361 4558 4558
intro 25273
intro 25274
mp 369 4558 25275
intro 25276
dne 25277
mp 361 4558 25278
mp 367 4558 4558
intro 25280
intro 25281
mp 369 4558 25282
intro 25283
dne 25284
spec 25155 1 4558
* 258 5
+ 25287 17
= 25288 1
subst 22110 127 363 4558 22222
= 25288 42
= 1400 264
spec 66 357 4558
spec 25292 1 25293
refl 1269
law 25295
subst 25291 1268 362 25294 25296
subst 25289 363 127 25290 25297
mp 1270 25286 25298
intro 25299
mp 25157 4558 25300
intro 25301
gen 25302
mp 366 25285 25303
intro 25304
dne 25305
mp 1273 25279 25306
intro 25307
intro 25308
gen 25309
gen 25310
gen 25311
gen 25312
mp 1537 25272 25313
intro 25314
imp 1498 89
all 25316
+ 1493 17
= 1494 25318
= 22200 24370
imp 25320 17276
spec 22208 17 22209
spec 25321 1493 25322
+ 19476 127
= 25324 1
+ 18340 112
+ 19476 112
= 25326 25327
imp 1231 14263
imp 121 25329
spec 214 5 4558
spec 25330 1 25331
= 273 394
imp 25333 89
all 25334
imp 25335 89
+ 2072 112
= 25337 470
+ 18340 127
= 25339 470
imp 25340 204
imp 25338 25341
imp 15419 25342
+ 472 127
= 25344 499
+ 19875 263
= 25346 499
imp 25347 204
imp 25345 25348
imp 15551 25349
all 25350
= 12578 275
imp 25352 89
all 25353
imp 25354 89
+ 1110 263
= 25356 274
+ 19715 17
= 25358 274
imp 25359 204
imp 25357 25360
imp 25355 25361
all 25362
all 25363
+ 276 112
= 25365 291
* 275 1
+ 25367 17
= 25368 291
imp 25369 204
imp 25366 25370
imp 16414 25371
all 25372
all 25373
all 25374
= 1494 668
= 1497 668
imp 25377 204
imp 25376 25378
imp 1492 25379
all 25380
all 25381
all 25382
all 25383
spec 1506 263 4558
spec 25384 127 25385
spec 25375 17 25386
spec 25364 112 25387
spec 25351 1 25388
spec 25343 5 25389
mp 25336 25390 4558
mp 1498 25391 4558
mp 1495 25392 4558
mp 108 25332 25393
= 25324 470
= 25326 470
imp 25396 1231
imp 25395 25397
imp 16057 25398
+ 472 263
= 25400 499
+ 19875 127
= 25402 499
imp 25403 204
imp 25401 25404
imp 16182 25405
all 25406
+ 1110 470
= 25408 274
imp 25409 25360
imp 16311 25410
all 25411
all 25412
spec 25375 112 25386
spec 25413 17 25414
spec 25407 5 25415
spec 25399 1 25416
mp 1492 25417 4558
mp 1495 25418 4558
mp 1498 25419 4558
mp 204 25394 25420
subst 14301 5 1 25421 14303
subst 8196 1 5 25422 8198
refl 25318
law 25424
subst 25328 5 1 25423 25425
= 1 25337
refl 1497
law 25428
subst 25427 1497 263 4558 25429
subst 22094 1497 25318 25426 25430
subst 25325 263 25318 25431 4558
mp 25319 25323 25432
mp 15883 4558 25433
intro 25434
gen 25435
mp 25317 4558 25436
intro 25437
dne 25438
mp 37 4558 25439
intro 25440
gen 25441
mp 1515 4558 25442
intro 25443
dne 25444
intro 25445
mp 1523 4558 4558
intro 25447
intro 25448
mp 1525 4558 25449
intro 25450
dne 25451
mp 1523 25446 25452
intro 25453
mp 1253 4558 4558
intro 25455
intro 25456
mp 1525 4558 25457
intro 25458
dne 25459
mp 1253 25454 25460
intro 25461
mp 1526 25462 4558
intro 25463
mp 1516 4558 4558
intro 25465
intro 25466
mp 1518 4558 25467
intro 25468
dne 25469
mp 1516 25464 25470
intro 25471
mp 1511 4558 4558
intro 25473
intro 25474
mp 1518 4558 25475
intro 25476
dne 25477
mp 1511 25472 25478
intro 25479
mp 1519 25480 4558
intro 25481
intro 25482
gen 25483
gen 25484
gen 25485
gen 25486
mp 1532 25315 25487
intro 25488
s 25324
+ 25490 1
= 25491 25324
imp 25492 89
all 25493
imp 25494 89
spec 181 1494 4558
+ 25337 1
= 25497 25324
imp 25498 89
all 25499
imp 25500 89
= 25491 25337
imp 25502 89
all 25503
imp 25504 89
+ 19479 263
s 25506
+ 25507 1
+ 19475 127
= 25508 25509
imp 25510 89
all 25511
imp 25512 89
+ 25509 1
= 25514 5
imp 25515 89
all 25516
imp 25517 89
= 25508 5
imp 25519 89
all 25520
imp 25521 89
imp 25518 25522
imp 25513 25523
* 1109 127
+ 25525 470
s 25526
+ 25527 1
= 25528 17
imp 25529 89
all 25530
imp 25531 89
= 25528 5
imp 25533 89
all 25534
imp 25535 89
imp 108 25536
imp 25532 25537
all 25538
s 1494
spec 125 25540 4558
spec 25539 1497 25541
spec 25524 1494 25542
+ 19476 394
+ 25544 1
= 25545 25337
imp 25546 89
all 25547
imp 25548 89
= 25491 25544
imp 25550 89
all 25551
imp 25552 89
+ 19479 471
= 25508 25554
imp 25555 89
all 25556
imp 25557 89
+ 25554 1
= 25559 5
imp 25560 89
all 25561
imp 25562 89
imp 25563 25522
imp 25558 25564
+ 1493 432
spec 25539 25566 25541
spec 25565 1497 25567
+ 19476 432
+ 25569 1
= 25570 25544
imp 25571 89
all 25572
imp 25573 89
= 25491 25569
imp 25575 89
all 25576
imp 25577 89
+ 19479 394
= 25508 25579
imp 25580 89
all 25581
imp 25582 89
+ 25579 1
= 25584 5
imp 25585 89
all 25586
imp 25587 89
imp 25588 25522
imp 25583 25589
+ 1493 256
spec 25539 25591 25541
spec 25590 25566 25592
= 25540 25591
= 25490 1
imp 25595 25522
spec 110 25540 4558
spec 25596 25591 25597
= 1 25569
addS 1493 112
law 25600
refl 25591
law 25602
subst 25599 25591 25540 25601 25603
mp 25594 25598 25604
mp 25578 25593 25605
+ 19476 1
= 25607 19476
imp 25608 89
all 25609
imp 25610 89
+ 19479 1
= 25612 19479
imp 25613 89
all 25614
imp 25615 89
+ 19479 5
= 25584 25617
imp 25618 89
all 25619
imp 25620 89
imp 15896 25621
imp 25616 25622
+ 25525 1
= 25624 25525
imp 25625 89
all 25626
imp 25627 89
+ 25525 17
+ 25629 1
+ 25525 5
= 25630 25631
imp 25632 89
all 25633
imp 25634 89
imp 108 25635
imp 25628 25636
all 25637
+ 14435 1
= 25639 112
imp 25640 89
all 25641
imp 25642 89
+ 14435 17
+ 25644 1
= 25645 135
imp 25646 89
all 25647
imp 25648 89
imp 108 25649
imp 25643 25650
all 25651
all 25652
spec 144 1493 4558
spec 25653 1493 25654
spec 25638 256 25655
spec 25623 432 25656
spec 92 1493 4558
mp 25611 25657 25658
mp 1492 25659 4558
mp 25574 25606 25660
mp 25553 25568 25661
+ 2072 1
= 25663 25337
imp 25664 89
all 25665
imp 25666 89
= 25545 2072
imp 25668 89
all 25669
imp 25670 89
= 25559 19475
imp 25672 89
all 25673
imp 25674 89
+ 19475 1
= 25676 5
imp 25677 89
all 25678
imp 25679 89
imp 25680 25563
imp 25675 25681
+ 25525 1109
+ 25683 1
= 25684 17
imp 25685 89
all 25686
imp 25687 89
= 25684 5
imp 25689 89
all 25690
imp 25691 89
imp 108 25692
imp 25688 25693
all 25694
spec 125 25566 4558
spec 25695 1496 25696
spec 25682 1497 25697
* 394 168
+ 25699 1
= 25700 2072
imp 25701 89
all 25702
imp 25703 89
= 25545 25699
imp 25705 89
all 25706
imp 25707 89
* 471 256
= 25559 25709
imp 25710 89
all 25711
imp 25712 89
+ 25709 1
= 25714 5
imp 25715 89
all 25716
imp 25717 89
imp 25718 25563
imp 25713 25719
* 432 6
spec 25695 25721 25696
spec 25720 1496 25722
= 25566 25721
= 25544 1
imp 25725 25563
spec 110 25566 4558
spec 25726 25721 25727
= 1 25699
mulS 432 5
law 25730
refl 25721
law 25732
subst 25729 25721 25566 25731 25733
mp 25724 25728 25734
mp 25708 25723 25735
= 25714 472
imp 25737 89
all 25738
imp 25739 89
imp 14051 25740
imp 22852 25741
= 1803 1109
imp 25743 89
all 25744
imp 25745 89
+ 18343 1
= 25747 1110
imp 25748 89
all 25749
imp 25750 89
imp 108 25751
imp 25746 25752
all 25753
+ 8587 1
= 25755 148
imp 25756 89
all 25757
imp 25758 89
imp 108 25759
imp 15618 25760
all 25761
all 25762
spec 157 432 4558
spec 25763 432 25764
spec 25754 6 25765
spec 25742 1 25766
mp 22848 25767 22886
mp 186 25768 4558
mp 25704 25736 25769
mp 25671 25698 25770
= 1497 1497
spec 25665 17 4558
mp 25772 25773 25429
intro 25774
mp 25667 25771 25775
mp 25549 25662 25776
mp 25505 25543 25777
= 1497 1494
= 25337 1
imp 25780 25518
spec 110 1497 4558
spec 25781 1494 25782
= 1 25324
refl 1494
law 25785
subst 25784 1494 263 4558 25786
subst 25780 263 1494 25787 4558
mp 25779 25783 25788
mp 25501 25778 25789
mp 25495 25496 25790
intro 25791
mp 186 25792 23060
intro 25793
dne 25794
intro 25795
intro 25796
intro 25797
gen 25798
gen 25799
gen 25800
gen 25801
gen 25802
gen 25803
mp 1507 25489 25804
intro 25805
imp 8196 89
spec 209 5 8146
imp 1239 1231
spec 206 5 4558
spec 25809 1 25810
mp 200 25811 4558
mp 204 25808 25812
imp 14263 121
spec 110 5 4558
spec 25814 1 25815
subst 8196 1 5 4558 8198
mp 104 25816 25817
mp 108 4558 25818
intro 25819
mp 25807 25813 25820
intro 25821
gen 25822
gen 25823
mp 1488 25806 25824
intro 25825
+ 5 362
= 25827 127
spec 15046 362 4558
* 5 258
+ 17 25830
= 25831 1
= 25 42
spec 15 5 4558
spec 25833 362 25834
subst 25832 363 127 25290 25835
mp 25828 25829 25836
intro 25837
mp 15048 4558 25838
intro 25839
gen 25840
mp 366 25285 25841
intro 25842
dne 25843
intro 25844
gen 25845
gen 25846
gen 25847
gen 25848
mp 1485 25826 25849
intro 25850
* 6 263
s 25852
* 25853 1
* 7625 17
s 25855
= 25854 25856
imp 25857 89
all 25858
imp 25859 89
imp 16749 25860
all 25861
imp 25862 89
all 25863
imp 204 1317
imp 1196 25865
all 25866
* 6 470
s 25868
* 25869 1
* 7539 17
s 25871
= 25870 25872
imp 25873 89
all 25874
imp 25875 89
imp 1368 25876
all 25877
imp 25878 89
all 25879
imp 25880 89
imp 25867 25881
imp 1309 25882
spec 1385 17 4558
spec 25883 5 25884
mp 1423 25885 4558
mp 1430 25886 4558
= 5 7952
imp 25888 89
all 25889
imp 25890 89
imp 25891 89
imp 7951 25892
imp 25893 89
imp 1622 24317
imp 1607 25895
all 25896
all 25897
imp 25898 89
imp 25894 25899
imp 25900 89
imp 25901 89
all 25902
imp 25903 89
s 25287
* 257 263
+ 25906 17
* 25905 25907
+ 263 25908
= 25909 265
imp 25910 89
all 25911
imp 25912 89
imp 25913 89
imp 262 25914
imp 25915 89
* 7787 112
s 25917
* 7786 499
+ 25919 127
* 25918 25920
+ 499 25921
= 25922 1449
imp 25923 89
all 25924
imp 25925 89
imp 25926 89
imp 1447 25927
imp 25928 89
imp 1456 25929
imp 1441 25930
all 25931
all 25932
imp 25933 89
imp 25916 25934
imp 25935 89
s 1268
* 356 127
+ 25938 5
* 25937 25939
+ 127 25940
spec 25902 25941 4558
= 25 257
imp 25943 89
all 25944
imp 25945 89
imp 121 14272
spec 175 5 4558
spec 25947 356 25948
= 128 257
imp 25950 89
all 25951
imp 25952 89
imp 24117 121
imp 12544 25954
= 128 17
imp 25956 89
all 25957
imp 25958 89
imp 108 1560
imp 25959 25960
all 25961
spec 125 5 4558
spec 25962 112 25963
spec 25955 356 25964
mp 12710 25965 4558
+ 7497 1
= 25967 257
imp 25968 89
all 25969
imp 25970 89
= 128 7497
imp 25972 89
all 25973
imp 25974 89
* 51 263
= 12547 25976
imp 25977 89
all 25978
imp 25979 89
+ 25976 1
= 25981 5
imp 25982 89
all 25983
imp 25984 89
imp 25985 24117
imp 25980 25986
imp 108 24124
imp 12567 25988
all 25989
spec 125 112 4558
spec 25990 7474 25991
spec 25987 356 25992
= 112 7474
imp 17365 24117
spec 110 112 4558
spec 25995 7474 25996
= 1 7497
spec 56 112 4558
refl 7474
law 26000
subst 25998 7474 112 25999 26001
mp 25994 25997 26002
mp 25975 25993 26003
= 25981 1493
imp 26005 89
all 26006
imp 26007 89
imp 24117 26008
imp 18205 26009
= 231 394
imp 26011 89
all 26012
imp 26013 89
+ 7512 1
= 26015 2072
imp 26016 89
all 26017
imp 26018 89
imp 108 26019
imp 26014 26020
all 26021
= 26015 148
imp 26023 89
all 26024
imp 26025 89
imp 108 26026
imp 1423 26027
all 26028
all 26029
spec 157 51 4558
spec 26030 168 26031
spec 26022 112 26032
spec 26010 112 26033
mp 18201 26034 18214
spec 92 112 4558
mp 16582 26035 26036
mp 25971 26004 26037
mp 25953 25966 26038
mp 25946 25949 26039
mp 262 4558 26040
* 1 25939
+ 26042 127
* 26043 357
+ 26044 5
= 25941 26045
spec 25911 26043 4558
s 1400
* 26048 25907
+ 263 26049
* 1 25907
+ 26051 263
* 26052 258
+ 26053 17
= 26050 26054
s 25161
* 7624 470
+ 26057 5
* 26056 26058
+ 470 26059
* 1 26058
+ 26061 470
* 26062 7625
+ 26063 5
= 26060 26064
all 26065
s 25180
* 7786 17
+ 26068 5
* 26067 26069
+ 17 26070
* 1 26069
+ 26072 17
* 26073 7787
+ 26074 5
= 26071 26075
all 26076
all 26077
spec 1398 356 4558
spec 26078 127 26079
spec 26066 5 26080
spec 26055 1 26081
mp 26046 26047 26082
intro 26083
mp 25913 26041 26084
intro 26085
mp 25916 4558 26086
= 25227 25921
imp 26088 89
all 26089
imp 26090 89
* 7580 1
= 26092 5
imp 26093 89
all 26094
imp 26095 89
= 8367 7586
imp 26097 89
all 26098
imp 26099 89
imp 26100 89
imp 7584 26101
imp 26102 89
imp 26096 26103
imp 7593 26104
+ 26057 112
* 25856 26106
= 169 23906
imp 26108 89
all 26109
imp 26110 89
+ 23911 17
= 291 26112
imp 26113 89
all 26114
imp 26115 89
imp 26116 89
imp 26111 26117
imp 26118 89
* 23906 1
= 26120 5
imp 26121 89
all 26122
imp 26123 89
+ 291 5
= 26125 26112
imp 26126 89
all 26127
imp 26128 89
imp 26129 89
imp 26111 26130
imp 26131 89
imp 26124 26132
imp 26119 26133
all 26134
= 169 24444
imp 26136 89
all 26137
imp 26138 89
+ 24449 17
= 668 26140
imp 26141 89
all 26142
imp 26143 89
imp 26144 89
imp 26139 26145
imp 26146 89
* 24444 1
= 26148 5
imp 26149 89
all 26150
imp 26151 89
+ 668 5
= 26153 26140
imp 26154 89
all 26155
imp 26156 89
imp 26157 89
imp 26139 26158
imp 26159 89
imp 26152 26160
imp 26147 26161
all 26162
all 26163
= 541 265
imp 26165 89
all 26166
imp 26167 89
imp 26168 89
imp 262 26169
imp 26170 89
+ 541 5
= 26172 265
imp 26173 89
all 26174
imp 26175 89
imp 26176 89
imp 262 26177
imp 26178 89
imp 1404 26179
imp 26171 26180
all 26181
all 26182
all 26183
spec 1418 470 4558
spec 26184 263 26185
spec 26164 5 26186
spec 26135 1 26187
spec 26105 26107 26188
mp 1456 26189 4558
= 25227 25918
imp 26191 89
all 26192
imp 26193 89
* 471 499
s 26195
* 26196 127
s 26197
= 26092 26198
imp 26199 89
all 26200
imp 26201 89
* 26198 5
= 26092 26203
imp 26204 89
all 26205
imp 26206 89
imp 26202 26207
= 26120 17
imp 26209 89
all 26210
imp 26211 89
= 26120 69
imp 26213 89
all 26214
imp 26215 89
imp 26212 26216
all 26217
spec 1216 25853 4558
spec 26218 25856 26219
spec 26208 26106 26220
* 6 499
s 26222
* 26223 1
= 26224 26198
imp 26225 89
all 26226
imp 26227 89
imp 3023 26228
spec 26229 5 4558
mp 1441 26230 4558
mp 26194 26221 26231
mp 26091 26190 26232
intro 26233
intro 26234
gen 26235
gen 26236
mp 25933 26087 26237
intro 26238
mp 25936 25942 26239
intro 26240
mp 25904 4558 26241
intro 26242
gen 26243
mp 25864 25887 26244
intro 26245
dne 26246
intro 26247
intro 26248
intro 26249
gen 26250
gen 26251
gen 26252
gen 26253
mp 1480 25851 26254
intro 26255
mp 262 4558 4558
intro 26257
intro 26258
mp 271 4558 26259
intro 26260
dne 26261
mp 262 4558 26262
mp 269 4558 4558
intro 26264
intro 26265
mp 271 4558 26266
intro 26267
dne 26268
+ 470 17
= 26270 7952
imp 26271 89
all 26272
imp 26273 89
= 25161 17
imp 26275 89
all 26276
+ 7792 127
= 2163 26278
imp 26279 89
all 26280
imp 26281 89
* 8 7625
+ 26283 112
= 26270 26284
spec 26280 8 4558
* 18 7787
+ 26287 127
= 24370 26288
* 5 7625
+ 26290 112
subst 7536 470 26291 4558 22053
* 17 7787
+ 26293 127
+ 26294 1
= 26295 26288
* 7787 5
= 1 26297
refl 25161
law 26299
subst 26298 25161 17 4558 26300
subst 15906 17 25161 26301 15908
+ 26294 26297
= 26303 1
* 1 20133
+ 2682 112
+ 20134 26306
+ 5 26307
+ 20658 26308
+ 26305 26309
+ 1 26310
= 1 26288
= 26288 1
+ 20134 2682
+ 5 26314
+ 20658 26315
+ 26305 26316
+ 1 26317
+ 26318 112
+ 20153 17392
+ 17 26320
+ 13548 26321
+ 21361 26322
+ 5 26323
+ 26324 127
= 26325 1
+ 26317 112
+ 1 26327
+ 26323 127
+ 5 26329
= 26330 8
= 26329 1
+ 26316 112
+ 26305 26333
+ 26322 127
+ 21361 26335
+ 21361 1
= 26336 26337
= 26335 1
+ 26315 112
+ 20658 26340
+ 26321 127
+ 13548 26342
+ 13548 1
= 26343 26344
= 26342 1
+ 26314 112
+ 5 26347
+ 26320 127
+ 17 26349
= 26350 25
+ 26320 1
+ 17392 1
+ 20153 26353
= 26352 26354
+ 20288 5
+ 26356 1
+ 20288 8
= 26357 26358
all 26359
spec 23 20134 4558
spec 26360 2682 26361
spec 26355 112 26362
refl 26348
law 26364
subst 26351 26347 26307 26363 26365
+ 26321 1
+ 17 26352
= 26367 26368
+ 112 8
= 159 26370
all 26371
spec 23 5 4558
spec 26372 26314 26373
spec 26369 112 26374
subst 26346 26348 26308 26366 26375
refl 26341
law 26377
subst 26345 26340 26308 26376 26378
+ 26322 1
+ 13548 26367
= 26380 26381
+ 18052 5
+ 26383 1
+ 18052 8
= 26384 26385
all 26386
spec 23 20658 4558
spec 26387 26315 26388
spec 26382 112 26389
subst 26339 26341 26309 26379 26390
refl 26334
law 26392
subst 26338 26333 26309 26391 26393
+ 26323 1
+ 21361 26380
= 26395 26396
+ 21368 5
+ 26398 1
+ 21368 8
= 26399 26400
all 26401
spec 23 26305 4558
spec 26402 26316 26403
spec 26397 112 26404
subst 26332 26334 26310 26394 26405
refl 26328
law 26407
subst 26331 26327 26310 26406 26408
+ 26324 1
+ 5 26395
= 26410 26411
spec 23 1 4558
spec 22 26317 26413
spec 26412 112 26414
subst 26326 26328 26311 26409 26415
= 26288 22200
= 26287 1
+ 20133 263
+ 51 26419
* 13 26420
+ 5 17
+ 20126 470
+ 51 26423
* 26422 26424
= 26425 1
+ 26305 20658
+ 1 26427
+ 26428 26315
+ 21361 13548
+ 5 26430
+ 26431 26321
= 26432 1
+ 26427 26315
+ 1 26434
+ 26430 26321
+ 5 26436
= 26437 8
+ 26430 1
+ 21361 26344
= 26439 26440
spec 26402 20658 26403
spec 26441 26315 26442
refl 26435
law 26444
subst 26438 26434 26317 26443 26445
+ 26431 1
+ 5 26439
= 26447 26448
spec 22 26427 26413
spec 26449 26315 26450
subst 26433 26435 26318 26446 26451
* 1 26420
* 5 26420
+ 26453 26454
* 5 26424
* 17 26424
+ 26456 26457
= 26458 1
+ 26428 26454
+ 26431 26457
= 26461 26447
= 26457 1
* 5 26419
+ 17242 26464
* 17 51
* 17 26423
+ 26466 26467
= 26468 1
+ 5 26464
+ 17 26467
= 26471 25
+ 20126 1
* 17 26473
+ 20153 70
= 26474 26475
spec 21309 20133 21310
spec 26476 263 26477
refl 26470
law 26479
subst 26472 26464 26314 26478 26480
+ 1 26467
= 26468 26482
spec 53 5 4558
refl 26465
law 26485
subst 26483 17242 5 26484 26486
subst 26469 26470 26315 26481 26487
* 17 231
+ 26466 70
= 26489 26490
spec 21309 51 21310
spec 26491 26419 26492
subst 26463 26465 26315 26488 26493
refl 26460
law 26495
subst 26462 26454 26315 26494 26496
+ 1 26457
= 26458 26498
= 26456 1
* 1 26419
+ 52 26501
* 5 26423
+ 17242 26503
= 26504 1
+ 1 26501
+ 5 26503
= 26507 8
* 5 26473
+ 21361 59
= 26509 26510
spec 74 1 4558
spec 73 20133 26512
spec 26511 263 26513
refl 26506
law 26515
subst 26508 26501 26427 26514 26516
+ 1 26503
= 26504 26518
refl 26502
law 26520
subst 26519 52 1 17245 26521
subst 26505 26506 26428 26517 26522
* 5 231
+ 17242 59
= 26524 26525
spec 73 51 26512
spec 26526 26419 26527
subst 26500 26502 26428 26523 26528
refl 26455
law 26530
subst 26499 26453 26428 26529 26531
subst 26459 26460 26429 26497 26532
* 26422 1
+ 59 70
= 26534 26535
spec 80 1 4558
spec 79 5 26537
spec 26536 26420 26538
subst 26426 26455 26429 26533 26539
subst 26426 26429 26318 26452 26540
* 13 7625
* 26422 7787
= 26543 26534
= 7787 1
+ 26419 51
+ 26423 51
= 26547 1
+ 20133 19288
+ 20126 231
+ 51 26473
= 26550 26551
+ 20155 8
+ 20155 1
+ 5 26554
= 26553 26555
all 26556
spec 34 20133 4558
spec 26557 51 26558
spec 26552 263 26559
+ 20133 19317
+ 20126 19183
= 26562 26473
refl 26561
law 26564
subst 26563 19317 19288 19320 26565
+ 26423 1
+ 20126 1809
= 26567 26568
+ 20155 5
+ 26570 1
= 26571 26553
all 26572
spec 23 20133 4558
spec 26573 263 26574
spec 26569 51 26575
subst 26548 26561 26549 26566 26576
subst 26548 26549 26420 26560 26577
s 26419
= 1 26547
+ 26419 0
s 26581
+ 26423 0
s 26583
= 26584 193
add0 26419
law 26586
refl 26582
law 26588
subst 26585 26581 26419 26587 26589
addS 26419 0
law 26591
subst 26548 26582 26579 26590 26592
refl 26546
law 26594
subst 26580 26546 26579 26593 26595
= 7787 193
= 7786 1
+ 51 127
* 26599 263
* 19288 470
= 26601 1
+ 263 20133
spec 19318 20133 19319
+ 25976 20133
* 51 470
+ 26606 20126
+ 1 20126
= 26607 26608
spec 56 263 4558
refl 26605
law 26611
subst 26609 25976 263 26610 26612
= 21316 21318
spec 19562 127 19563
spec 26614 263 26615
subst 26602 26605 26603 26613 26616
subst 26602 26603 26419 26604 26617
= 7786 17384
= 394 1
+ 127 51
spec 21770 51 21771
= 1 19317
= 19317 1
s 17069
= 19324 193
add0 127
law 26627
refl 26625
law 26629
subst 26626 17069 127 26628 26630
addS 127 0
law 26632
subst 26624 26625 432 26631 26633
refl 26621
law 26635
subst 26623 26621 432 26634 26636
subst 26620 26621 26599 26622 26637
refl 7624
law 26639
subst 26619 432 26599 26638 26640
subst 26598 26600 26419 26618 26641
refl 7625
law 26643
subst 26597 7624 26419 26642 26644
subst 26545 26579 26546 26596 26645
subst 26545 26546 26420 26578 26646
refl 26542
law 26648
subst 26544 7625 26420 26647 26649
= 26287 7792
spec 25833 1 25834
refl 26283
law 26653
subst 26651 8 13 26652 26654
subst 26418 26542 26421 26650 26655
subst 26418 26421 26318 26541 26656
refl 26284
law 26658
subst 26417 26283 26318 26657 26659
subst 26313 26319 26311 26416 26660
subst 26312 26284 26311 26661 26659
+ 26308 26428
+ 17392 127
+ 20153 26664
+ 17 26665
+ 26666 26431
= 26667 1
+ 20658 26307
+ 26305 26669
+ 1 26670
+ 5 26671
+ 13548 26665
+ 21361 26673
+ 5 26674
+ 17 26675
= 26676 1
+ 5 26670
+ 1 26678
+ 17 26674
+ 5 26680
= 26681 8
= 26680 1
+ 5 26669
+ 26305 26684
+ 17 26673
+ 21361 26686
= 26687 26337
+ 17 26344
+ 13548 25
= 26689 26690
+ 5 113
= 26370 26692
all 26693
spec 34 5 4558
spec 26694 20658 26695
spec 26691 26307 26696
refl 26685
law 26698
subst 26688 26684 26309 26697 26699
+ 17 26337
+ 21361 25
= 26701 26702
spec 26694 26305 26695
spec 26703 26669 26704
subst 26683 26685 26310 26700 26705
refl 26679
law 26707
subst 26682 26678 26310 26706 26708
spec 26694 1 26695
spec 32 26670 26710
subst 26677 26679 26311 26709 26711
+ 26307 26428
+ 5 26713
+ 26665 26431
+ 17 26715
= 26716 25
= 26715 1
+ 20658 26306
+ 26305 26719
+ 1 26720
+ 20134 26721
+ 13548 26664
+ 21361 26723
+ 5 26724
+ 20153 26725
= 26726 1
+ 20134 26720
+ 1 26728
+ 20153 26724
+ 5 26730
= 26731 8
= 26730 1
+ 20134 26719
+ 26305 26734
+ 20153 26723
+ 21361 26736
= 26737 26337
+ 20153 26344
+ 20153 1
+ 13548 26740
= 26739 26741
+ 20288 1
+ 5 26743
= 26358 26744
all 26745
spec 34 20134 4558
spec 26746 20658 26747
spec 26742 26306 26748
refl 26735
law 26750
subst 26738 26734 26669 26749 26751
+ 20153 26337
+ 21361 26740
= 26753 26754
spec 26746 26305 26747
spec 26755 26719 26756
subst 26733 26735 26670 26752 26757
refl 26729
law 26759
subst 26732 26728 26670 26758 26760
+ 20153 8
+ 5 26740
= 26762 26763
spec 26746 1 26747
spec 26764 26720 26765
subst 26727 26729 26671 26761 26766
+ 26306 26428
+ 20134 26768
+ 26664 26431
+ 20153 26770
= 26771 26740
= 26770 1
+ 20658 112
+ 26305 26774
+ 1 26775
+ 2682 26776
+ 13548 127
+ 21361 26778
+ 5 26779
+ 17392 26780
= 26781 1
+ 2682 26775
+ 1 26783
+ 17392 26779
+ 5 26785
= 26786 8
= 26785 1
+ 2682 26774
+ 26305 26789
+ 17392 26778
+ 21361 26791
= 26792 26337
+ 17392 26344
+ 13548 26353
= 26794 26795
+ 13702 8
+ 5 19606
= 26797 26798
all 26799
spec 34 2682 4558
spec 26800 20658 26801
spec 26796 112 26802
refl 26790
law 26804
subst 26793 26789 26719 26803 26805
+ 17392 26337
+ 21361 26353
= 26807 26808
spec 26800 26305 26801
spec 26809 26774 26810
subst 26788 26790 26720 26806 26811
refl 26784
law 26813
subst 26787 26783 26720 26812 26814
+ 17392 8
+ 5 26353
= 26816 26817
spec 26800 1 26801
spec 26818 26775 26819
subst 26782 26784 26721 26815 26820
+ 112 26428
+ 2682 26822
+ 127 26431
+ 17392 26824
= 26825 26353
= 26824 1
+ 112 26427
+ 1 26828
+ 127 26430
+ 5 26830
= 26831 8
= 26830 1
+ 112 20658
+ 26305 26834
+ 127 13548
+ 21361 26836
= 26837 26337
= 128 22200
spec 15 112 4558
spec 26839 20658 26840
refl 26835
law 26842
subst 26838 26834 26774 26841 26843
+ 127 26337
+ 21361 128
= 26845 26846
+ 263 8
+ 5 12547
= 26848 26849
all 26850
spec 34 112 4558
spec 26851 26305 26852
spec 26847 20658 26853
subst 26833 26835 26775 26844 26854
refl 26829
law 26856
subst 26832 26828 26775 26855 26857
+ 5 128
= 19634 26859
spec 26851 1 26852
spec 26860 26427 26861
subst 26827 26829 26776 26858 26862
refl 26823
law 26864
subst 26826 26822 26776 26863 26865
+ 26664 1
+ 17392 128
= 26867 26868
+ 13702 5
+ 26870 1
= 26871 26797
all 26872
spec 23 2682 4558
spec 26873 112 26874
spec 26869 26428 26875
subst 26773 26823 26777 26866 26876
subst 26773 26777 26721 26821 26877
refl 26769
law 26879
subst 26772 26768 26721 26878 26880
+ 26665 1
+ 20153 26867
= 26882 26883
spec 26360 26306 26361
spec 26884 26428 26885
subst 26718 26769 26722 26881 26886
subst 26718 26722 26671 26767 26887
refl 26714
law 26889
subst 26717 26713 26671 26888 26890
+ 26666 1
+ 17 26882
= 26892 26893
spec 26372 26307 26373
spec 26894 26428 26895
subst 26668 26714 26672 26891 26896
subst 26668 26672 26311 26712 26897
+ 26308 25161
+ 26666 26297
= 26900 26892
= 26297 1
* 26420 1
* 26424 5
= 26904 1
* 26419 1
+ 55 26906
* 26423 5
+ 237 26908
= 26909 1
+ 1 26906
+ 5 26908
= 26912 8
= 26908 1
* 20133 1
+ 26915 20666
* 20126 5
+ 26917 18058
= 26918 1
+ 26305 20666
+ 21361 18058
= 26921 26337
refl 26920
law 26923
subst 26922 20666 20658 20671 26924
= 26918 21325
= 26917 1
* 127 20658
* 263 13548
= 26929 1
* 20707 263
* 2682 1
* 5 20666
= 26932 26933
spec 85 127 20663
spec 26934 263 26935
* 20629 263
* 17403 470
= 26938 17384
= 20666 20658
spec 66 127 4558
spec 26940 1 26941
refl 26937
law 26943
subst 26939 20629 20707 26942 26944
= 1 26938
spec 21041 1 21042
spec 20613 263 26947
subst 26946 26937 26928 26948 26944
subst 26930 26937 26931 26945 26949
subst 26930 26931 26305 26936 26950
* 127 20666
* 263 18058
= 26953 20666
refl 26952
law 26955
subst 26954 20666 20658 20671 26956
spec 21535 1 21536
subst 26927 26952 26928 26957 26958
subst 26927 26928 26305 26951 26959
refl 26916
law 26961
subst 26926 26915 26305 26960 26962
subst 26919 26920 26427 26925 26963
* 26423 1
+ 21533 17357
= 26965 26966
* 26570 1
+ 21559 59
= 26968 26969
all 26970
spec 80 20133 4558
spec 26971 263 26972
spec 26967 1 26973
subst 26914 26916 26427 26964 26974
refl 26911
law 26976
subst 26913 26906 26427 26975 26977
+ 1 26908
= 26909 26979
refl 26907
law 26981
subst 26980 55 1 21327 26982
subst 26910 26911 26428 26978 26983
* 26424 1
+ 55 26965
= 26985 26986
spec 19562 26419 19563
spec 26987 1 26988
subst 26905 26907 26428 26984 26989
= 26297 64
subst 26991 7625 26420 26647 26300
subst 26902 26903 26428 26990 26992
refl 26899
law 26994
subst 26901 25161 26428 26993 26995
+ 1 26297
= 26303 26997
= 26294 1
= 26294 22200
= 26293 1
= 26293 70
refl 26290
law 27003
subst 27002 7625 26420 26647 27004
subst 27001 26454 26315 26494 27005
refl 26291
law 27007
subst 27000 26290 26315 27006 27008
subst 26999 26340 26308 26376 27009
+ 26291 25161
refl 27011
law 27012
subst 26998 26291 26308 27010 27013
subst 26304 26899 26663 26996 27014
subst 26304 26663 26311 26898 27015
subst 26304 26311 26284 26662 27016
subst 26296 25161 17 26302 27017
subst 26289 26291 470 26292 27018
mp 26285 26286 27019
intro 27020
mp 26282 4558 27021
intro 27022
gen 27023
mp 26277 4558 27024
intro 27025
dne 27026
mp 26274 4558 27027
intro 27028
gen 27029
mp 268 26269 27030
intro 27031
dne 27032
mp 1409 26263 27033
intro 27034
intro 27035
intro 27036
gen 27037
gen 27038
gen 27039
gen 27040
gen 27041
mp 1419 26256 27042
intro 27043
+ 13411 17
* 1590 27045
+ 112 27046
= 27047 1
* 1 17376
* 112 112
* 17 27050
* 1 27051
+ 17 17376
+ 5 27053
+ 27052 27054
+ 27049 27055
+ 20123 27056
+ 64 27057
* 5 27045
+ 27059 112
* 27060 432
+ 27061 17
= 1 27062
= 27062 1
+ 27052 27053
+ 27049 27065
+ 20123 27066
+ 64 27067
+ 27068 5
* 112 127
* 5 27070
* 127 127
* 112 27072
* 5 27073
+ 112 27070
+ 27074 27075
+ 27071 27076
+ 20164 27077
+ 17374 27078
+ 27079 17
= 27080 1
+ 27067 5
+ 64 27082
+ 27078 17
+ 17374 27084
= 27085 20882
= 27084 1
+ 27066 5
+ 20123 27088
+ 27077 17
+ 20164 27090
= 27091 20193
= 27090 1
+ 27065 5
+ 27049 27094
+ 27076 17
+ 27071 27096
+ 27071 1
= 27097 27098
= 27096 1
+ 27053 5
+ 27052 27101
+ 27075 17
+ 27074 27103
+ 27074 1
= 27104 27105
= 27103 1
+ 5 17376
+ 17 27108
+ 112 25
+ 17 113
= 27110 27111
all 26860
spec 34 17 4558
spec 27113 5 27114
spec 27112 17376 27115
+ 17 20860
+ 27070 17
+ 112 27118
= 27119 113
+ 27070 1
+ 1 27070
= 27121 27122
spec 15 17376 4558
spec 27123 5 27124
refl 27117
law 27126
subst 27120 20860 27108 27125 27127
+ 27075 1
+ 112 27121
= 27129 27130
spec 19636 17376 19637
spec 27131 5 27132
subst 27107 27117 27109 27128 27133
subst 27107 27109 27054 27116 27134
refl 27102
law 27136
subst 27106 27101 27054 27135 27137
+ 27076 1
+ 27074 27129
= 27139 27140
* 263 263
* 127 27142
* 17 27143
+ 27144 5
+ 27145 1
+ 27144 8
= 27146 27147
all 27148
spec 23 27052 4558
spec 27149 27053 27150
spec 27141 5 27151
subst 27100 27102 27055 27138 27152
refl 27095
law 27154
subst 27099 27094 27055 27153 27155
+ 27077 1
+ 27071 27139
= 27157 27158
* 17 20133
+ 27160 5
+ 27161 1
+ 27160 8
= 27162 27163
all 27164
spec 23 27049 4558
spec 27165 27065 27166
spec 27159 5 27167
subst 27093 27095 27056 27156 27168
refl 27089
law 27170
subst 27092 27088 27056 27169 27171
+ 27078 1
+ 20164 27157
= 27173 27174
spec 20568 27066 20569
spec 27175 5 27176
subst 27087 27089 27057 27172 27177
refl 27083
law 27179
subst 27086 27082 27057 27178 27180
+ 27079 1
+ 17374 27173
= 27182 27183
spec 21790 27067 21791
spec 27184 5 27185
subst 27081 27083 27058 27181 27186
= 27062 42
= 27061 1
+ 27049 17
+ 64 27190
+ 51 112
* 27191 27192
+ 27071 112
+ 17374 27194
* 27195 26599
= 27196 1
+ 64 20123
+ 27198 27066
+ 17374 20164
+ 27200 1
+ 17374 20193
= 27201 27202
spec 21790 20123 21791
spec 27203 27066 27204
* 64 27192
* 27190 27192
+ 27206 27207
* 17374 26599
* 27194 26599
+ 27209 27210
= 27211 1
+ 27198 27207
+ 27200 27210
= 27214 27201
= 27210 1
+ 27049 27052
+ 27217 27053
+ 27071 27074
+ 27219 1
+ 27071 27105
= 27220 27221
spec 27165 27052 27166
spec 27222 27053 27223
* 27049 27192
* 17 27192
+ 27225 27226
* 27071 26599
* 112 26599
+ 27228 27229
= 27230 1
+ 27217 27226
+ 27219 27229
= 27233 27220
= 27229 1
+ 26466 17376
* 112 51
+ 27237 27070
= 27238 27122
spec 53 17 4558
refl 27236
law 27241
subst 27239 26466 17 27240 27242
* 112 231
+ 27237 1205
= 27244 27245
* 127 8
* 127 5
+ 27248 20629
= 27247 27249
all 27250
spec 74 17 4558
spec 27251 51 27252
spec 27246 112 27253
subst 27235 27236 27053 27243 27254
refl 27232
law 27256
subst 27234 27226 27053 27255 27257
+ 1 27229
= 27230 27259
= 27228 1
* 27049 51
* 27049 112
+ 27262 27263
* 27071 51
* 27071 127
+ 27265 27266
= 27267 1
+ 27049 27263
+ 27071 27266
= 27270 27098
= 27266 1
* 17376 112
* 1 27273
* 27070 127
* 5 27275
= 27276 59
* 27070 1
* 112 20629
= 27278 27279
* 27248 1
* 127 59
= 27281 27282
all 27283
spec 86 17 4558
spec 27284 112 27285
spec 27280 112 27286
refl 27274
law 27288
subst 27277 27273 27051 27287 27289
* 27071 1
* 5 27278
= 27291 27292
spec 85 17376 20663
spec 27293 112 27294
subst 27272 27274 27052 27290 27295
refl 27269
law 27297
subst 27271 27263 27052 27296 27298
+ 1 27266
= 27267 27300
spec 53 27049 4558
refl 27264
law 27303
subst 27301 27262 27049 27302 27304
subst 27268 27269 27217 27299 27305
* 27071 231
+ 27265 27291
= 27307 27308
* 27160 8
* 27160 5
* 27160 1
+ 27311 27312
= 27310 27313
all 27314
spec 74 27049 4558
spec 27315 51 27316
spec 27309 112 27317
subst 27261 27264 27217 27306 27318
refl 27227
law 27320
subst 27260 27225 27217 27319 27321
subst 27231 27232 27218 27258 27322
* 27194 1
+ 27291 1205
= 27324 27325
* 27161 1
+ 27312 59
= 27327 27328
all 27329
spec 80 27049 4558
spec 27330 17 27331
spec 27326 27192 27332
subst 27216 27227 27218 27323 27333
subst 27216 27218 27066 27224 27334
refl 27213
law 27336
subst 27215 27207 27066 27335 27337
+ 1 27210
= 27211 27339
= 27209 1
* 64 51
+ 27342 20807
* 17374 51
+ 27344 20810
= 27345 1
+ 64 20807
+ 17374 20810
= 27348 20882
refl 27347
law 27350
subst 27349 20807 20123 20852 27351
+ 1 20810
= 27345 27353
spec 53 64 4558
refl 27343
law 27356
subst 27354 27342 64 27355 27357
subst 27346 27347 27198 27352 27358
* 17374 231
+ 27344 20848
= 27360 27361
spec 21750 51 21751
spec 27362 112 27363
subst 27341 27343 27198 27359 27364
refl 27208
law 27366
subst 27340 27206 27198 27365 27367
subst 27212 27213 27199 27338 27368
* 27195 1
+ 20848 27324
= 27370 27371
spec 20864 27190 20865
spec 27372 27192 27373
subst 27197 27208 27199 27369 27374
subst 27197 27199 27068 27205 27375
* 27191 256
* 27195 432
= 27378 27370
= 432 1
+ 112 51
spec 26839 51 26840
= 1 26621
= 26621 1
s 17000
= 26625 193
add0 112
law 27387
refl 27385
law 27389
subst 27386 17000 112 27388 27390
addS 112 0
law 27392
subst 27384 27385 256 27391 27393
refl 27381
law 27395
subst 27383 27381 256 27394 27396
subst 27380 27381 27192 27382 27397
refl 27377
law 27399
subst 27379 256 27192 27398 27400
* 1 432
= 27061 27402
= 27060 1
+ 64 27049
+ 27405 17
+ 17374 27071
+ 27407 1
+ 17374 27098
= 27408 27409
spec 21790 27049 21791
spec 27410 17 27411
= 27060 24370
= 27059 1
* 1 27108
* 5 25
+ 17374 59
= 27416 27417
spec 73 5 26512
spec 27418 17376 27419
= 27059 59
= 27045 1
= 27045 42
= 20629 20707
spec 66 112 4558
spec 27424 17 27425
refl 1388
law 27427
subst 27423 714 17376 27426 27428
subst 27422 20860 27108 27125 27429
refl 1391
law 27431
subst 27421 1388 27108 27430 27432
subst 27414 27415 27405 27420 27433
refl 1392
law 27435
subst 27413 1391 27405 27434 27436
subst 27404 27406 27191 27412 27437
refl 1393
law 27439
subst 27403 1392 27191 27438 27440
subst 27189 27377 27193 27401 27441
subst 27189 27193 27068 27376 27442
refl 1394
law 27444
subst 27188 1393 27068 27443 27445
subst 27064 27069 27058 27187 27446
subst 27063 1394 27058 27447 27445
+ 27052 27108
+ 27049 27449
+ 20123 27450
+ 64 27451
+ 17 27452
+ 17 27070
+ 27074 27454
+ 27071 27455
+ 20164 27456
+ 17374 27457
+ 112 27458
= 27459 1
+ 17 27451
+ 64 27461
+ 112 27457
+ 17374 27463
= 27464 20882
= 27463 1
+ 17 27450
+ 20123 27467
+ 112 27456
+ 20164 27469
= 27470 20193
= 27469 1
+ 17 27449
+ 27049 27473
+ 112 27455
+ 27071 27475
= 27476 27098
= 27475 1
+ 27052 27109
+ 112 27454
+ 27074 27480
= 27481 27105
refl 27479
law 27483
subst 27482 27109 27054 27116 27484
+ 112 27105
+ 27074 113
= 27486 27487
spec 27113 27052 27114
spec 27488 27108 27489
subst 27478 27479 27055 27485 27490
refl 27474
law 27492
subst 27477 27473 27055 27491 27493
+ 112 27098
+ 27071 113
= 27495 27496
spec 27113 27049 27114
spec 27497 27449 27498
subst 27472 27474 27056 27494 27499
refl 27468
law 27501
subst 27471 27467 27056 27500 27502
+ 112 20193
+ 20164 113
= 27504 27505
spec 27113 20123 27114
spec 27506 27450 27507
subst 27466 27468 27057 27503 27508
refl 27462
law 27510
subst 27465 27461 27057 27509 27511
+ 112 20882
+ 17374 113
= 27513 27514
spec 27113 64 27114
spec 27515 27451 27516
subst 27460 27462 27058 27512 27517
= 27047 113
= 27046 1
+ 1 17406
+ 51 27521
* 27522 27108
+ 5 14603
+ 51 27524
* 27525 27454
= 27526 1
+ 20123 27217
+ 64 27528
+ 27108 27529
+ 20164 27219
+ 17374 27531
+ 27454 27532
= 27533 1
+ 27052 17376
+ 27049 27535
+ 20123 27536
+ 64 27537
+ 5 27538
+ 27074 27070
+ 27071 27540
+ 20164 27541
+ 17374 27542
+ 17 27543
= 27544 1
+ 5 27537
+ 64 27546
+ 17 27542
+ 17374 27548
= 27549 20882
= 27548 1
+ 5 27536
+ 20123 27552
+ 17 27541
+ 20164 27554
= 27555 20193
= 27554 1
+ 5 27535
+ 27049 27558
+ 17 27540
+ 27071 27560
= 27561 27098
+ 17 27105
+ 27074 25
= 27563 27564
spec 26694 27052 26695
spec 27565 17376 27566
refl 27559
law 27568
subst 27562 27558 27449 27567 27569
+ 17 27098
+ 27071 25
= 27571 27572
spec 26694 27049 26695
spec 27573 27535 27574
subst 27557 27559 27450 27570 27575
refl 27553
law 27577
subst 27556 27552 27450 27576 27578
+ 17 20193
+ 20164 25
= 27580 27581
spec 26694 20123 26695
spec 27582 27536 27583
subst 27551 27553 27451 27579 27584
refl 27547
law 27586
subst 27550 27546 27451 27585 27587
+ 17 20882
+ 17374 25
= 27589 27590
spec 26694 64 26695
spec 27591 27537 27592
subst 27545 27547 27452 27588 27593
+ 17376 27529
+ 5 27595
+ 27070 27532
+ 17 27597
= 27598 25
= 27597 1
+ 17376 27528
+ 64 27601
+ 27070 27531
+ 17374 27603
= 27604 20882
= 27603 1
+ 17376 27217
+ 20123 27607
+ 27070 27219
+ 20164 27609
= 27610 20193
= 27609 1
+ 17376 27052
+ 27049 27613
+ 27070 27074
+ 27071 27615
= 27616 27098
spec 27123 27052 27124
refl 27614
law 27619
subst 27617 27613 27535 27618 27620
+ 27070 27098
+ 27071 27121
= 27622 27623
+ 20133 8
+ 20133 1
+ 5 27626
= 27625 27627
all 27628
spec 34 17376 4558
spec 27629 27049 27630
spec 27624 27052 27631
subst 27612 27614 27536 27621 27632
refl 27608
law 27634
subst 27611 27607 27536 27633 27635
+ 27070 20193
+ 20164 27121
= 27637 27638
spec 27629 20123 27630
spec 27639 27217 27640
subst 27606 27608 27537 27636 27641
refl 27602
law 27643
subst 27605 27601 27537 27642 27644
+ 27070 20882
+ 17374 27121
= 27646 27647
spec 27629 64 27630
spec 27648 27528 27649
subst 27600 27602 27538 27645 27650
refl 27596
law 27652
subst 27599 27595 27538 27651 27653
+ 27454 1
+ 17 27121
= 27655 27656
spec 26372 17376 26373
spec 27657 27529 27658
subst 27534 27596 27539 27654 27659
subst 27534 27539 27452 27594 27660
* 51 27108
* 27521 27108
+ 27662 27663
* 51 27454
* 27524 27454
+ 27665 27666
= 27667 1
+ 27108 27663
+ 27454 27666
= 27670 27655
= 27666 1
+ 20123 27052
+ 27405 27673
+ 20164 27074
+ 27407 27675
= 27676 1
+ 27049 27673
+ 64 27678
+ 27071 27675
+ 17374 27680
= 27681 20882
+ 27071 20193
+ 20164 27098
= 27683 27684
+ 27160 1
+ 5 27686
= 27163 27687
all 27688
spec 34 27049 4558
spec 27689 20123 27690
spec 27685 27052 27691
refl 27679
law 27693
subst 27682 27678 27528 27692 27694
spec 27410 27673 27411
subst 27677 27679 27529 27695 27696
* 17406 27108
+ 27415 27698
* 5 27454
* 14603 27454
+ 27700 27701
= 27702 1
+ 27405 27698
+ 27407 27701
= 27705 27408
= 27701 1
* 17406 5
* 17406 17376
+ 27708 27709
* 14603 17
* 14603 27070
+ 27711 27712
= 27713 1
+ 20123 27709
+ 20164 27712
= 27716 20193
= 27712 1
* 112 17376
* 1 27719
* 127 27070
* 5 27721
= 27722 59
= 27721 1
* 714 112
* 13411 127
= 27726 20707
refl 27725
law 27728
subst 27727 714 17376 27426 27729
= 1 27726
* 13411 1
* 127 1205
= 27732 27733
spec 20614 17 20615
spec 27734 112 27735
subst 27731 27725 27719 27736 27729
subst 27724 27725 27273 27730 27737
subst 27724 27273 27051 27287 27738
refl 27720
law 27740
subst 27723 27719 27051 27739 27741
* 14603 1
* 5 20629
= 27743 27744
spec 85 112 20663
spec 27745 17376 27746
subst 27718 27720 27052 27742 27747
refl 27715
law 27749
subst 27717 27709 27052 27748 27750
+ 1 27712
= 27713 27752
= 27711 1
* 1 148
* 5 146
= 27756 59
spec 27424 5 27425
refl 27755
law 27759
subst 27757 148 14662 27758 27760
spec 27745 5 27746
subst 27754 27755 20123 27761 27762
refl 27710
law 27764
subst 27753 27708 20123 27763 27765
subst 27714 27715 27673 27751 27766
* 14603 25
+ 27711 27743
= 27768 27769
* 17369 8
* 17369 5
* 17369 1
+ 27772 27773
= 27771 27774
all 27775
spec 74 17406 4558
spec 27776 5 27777
spec 27770 17376 27778
subst 27707 27710 27673 27767 27779
refl 27704
law 27781
subst 27706 27698 27673 27780 27782
+ 1 27701
= 27702 27784
refl 27699
law 27786
subst 27785 27415 27405 27420 27787
subst 27703 27704 27674 27783 27788
* 27524 1
+ 59 27743
= 27790 27791
spec 79 17406 26537
spec 27792 27108 27793
subst 27672 27699 27674 27789 27794
subst 27672 27674 27529 27697 27795
refl 27669
law 27797
subst 27671 27663 27529 27796 27798
+ 1 27666
= 27667 27800
= 27665 1
* 51 17376
+ 237 27803
* 51 27070
+ 7512 27805
= 27806 1
+ 5 27803
+ 17 27805
= 27809 25
spec 56 17376 4558
refl 27808
law 27812
subst 27810 27803 17376 27811 27813
+ 1 27805
= 27806 27815
refl 27804
law 27817
subst 27816 237 5 20949 27818
subst 27807 27808 27108 27814 27819
* 51 25
+ 7512 55
= 27821 27822
spec 20784 5 20785
spec 27823 17376 27824
subst 27802 27804 27108 27820 27825
refl 27664
law 27827
subst 27801 27662 27108 27826 27828
subst 27668 27669 27530 27799 27829
* 27525 1
+ 55 27790
= 27831 27832
spec 19562 27521 19563
spec 27833 27108 27834
subst 27527 27664 27530 27830 27835
subst 27527 27530 27452 27661 27836
* 27522 1388
* 27525 27045
= 27839 27831
refl 27838
law 27841
subst 27840 1388 27108 27430 27842
* 1 27045
= 27046 27844
= 1590 1
+ 27521 51
+ 27524 51
= 27848 1
+ 51 17406
+ 1 27850
+ 5 231
= 27852 19215
spec 34 1 4558
spec 33 51 27854
spec 27853 17406 27855
+ 17406 51
+ 1 27857
+ 14603 51
+ 5 27859
= 27860 8
+ 14603 1
+ 1 14603
= 27862 27863
spec 15 17406 4558
spec 27864 51 27865
refl 27858
law 27867
subst 27861 27857 27850 27866 27868
+ 27524 1
+ 5 27862
= 27870 27871
spec 22 17406 26413
spec 27872 51 27873
subst 27849 27858 27851 27869 27874
subst 27849 27851 27522 27856 27875
s 27521
= 1 27848
+ 27521 0
s 27879
+ 27524 0
s 27881
= 27882 193
add0 27521
law 27884
refl 27880
law 27886
subst 27883 27879 27521 27885 27887
addS 27521 0
law 27889
subst 27849 27880 27877 27888 27890
refl 27847
law 27892
subst 27878 27847 27877 27891 27893
= 1590 193
= 1493 1
* 27192 1
* 26599 5
= 27898 1
+ 55 1205
+ 237 27248
= 27901 1
+ 1 1205
+ 5 27248
= 27904 8
spec 27424 1 27425
refl 27903
law 27907
subst 27905 1205 17406 27906 27908
+ 1 27248
= 27901 27910
refl 27900
law 27912
subst 27911 55 1 21327 27913
subst 27902 27903 27521 27909 27914
* 26599 1
+ 55 20629
= 27916 27917
spec 19562 112 19563
spec 27918 1 27919
subst 27899 27900 27521 27915 27920
= 1493 64
refl 1254
law 27923
subst 27922 256 27192 27398 27924
subst 27896 27897 27521 27921 27925
refl 1387
law 27927
subst 27895 1254 27521 27926 27928
subst 27846 27877 27847 27894 27929
subst 27846 27847 27522 27876 27930
refl 1389
law 27932
subst 27845 1387 27522 27931 27933
subst 27520 27838 27523 27843 27934
subst 27520 27523 27452 27837 27935
refl 1390
law 27937
subst 27519 1389 27452 27936 27938
subst 27048 27453 27058 27518 27939
subst 27048 27058 1394 27448 27940
gen 27941
gen 27942
gen 27943
gen 27944
mp 1399 27044 27945
intro 27946
imp 1368 25860
all 27948
imp 27949 89
all 27950
imp 27951 89
imp 204 27952
all 27953
spec 27953 1 4558
spec 92 1 4558
mp 92 27955 27956
intro 27957
imp 1253 25860
all 27959
imp 27960 89
all 27961
imp 27962 89
imp 1324 27963
imp 27953 27964
all 27965
imp 255 1377
all 27967
imp 27968 89
all 27969
imp 27970 89
imp 97 27971
ind 27953
* 6 112
s 27974
* 27975 1
* 357 0
s 27977
= 27976 27978
imp 27979 89
all 27980
imp 27981 89
imp 255 27982
all 27983
spec 27969 0 4558
spec 181 1 4558
imp 97 186
imp 1173 27987
imp 108 14051
imp 2371 27989
all 27990
spec 125 193 4558
spec 27991 0 27992
spec 27988 1 27993
mp 255 27994 4558
mp 97 27995 14958
mp 180 27986 27996
intro 27997
dne 27998
intro 27999
gen 28000
mp 27984 27985 28001
intro 28002
intro 28003
mp 27972 27973 28004
spec 25124 5 25125
mp 102 28006 25127
mp 1324 28007 4558
mp 204 4558 28008
* 7787 17
s 28010
= 25870 28011
imp 28012 89
all 28013
imp 28014 89
imp 16790 28015
all 28016
imp 28017 89
all 28018
imp 28019 89
* 1329 5
= 28021 26056
imp 28022 89
all 28023
imp 28024 89
imp 28025 89
all 28026
* 1443 5
= 28028 26067
imp 28029 89
all 28030
imp 28031 89
imp 28032 89
all 28033
imp 28034 89
imp 16749 28035
imp 16582 28036
imp 24671 28037
imp 24664 28038
imp 24255 24713
imp 1196 28040
all 28041
* 1609 5
s 26092
= 28043 28044
imp 28045 89
all 28046
imp 28047 89
imp 28048 89
all 28049
imp 28050 89
imp 1324 28051
imp 15048 28052
imp 28042 28053
imp 24709 28054
all 28055
= 231 499
imp 28057 89
all 28058
imp 28059 89
= 59 274
imp 28061 89
all 28062
imp 28063 89
imp 1313 28064
imp 1196 28065
all 28066
* 1641 5
* 23980 1
s 28069
= 28068 28070
imp 28071 89
all 28072
imp 28073 89
imp 28074 89
all 28075
imp 28076 89
imp 1324 28077
imp 1056 28078
imp 28067 28079
imp 28060 28080
all 28081
all 28082
spec 1345 112 4558
spec 28083 17 28084
spec 28056 17 28085
spec 28039 5 28086
mp 1309 28087 4558
mp 1320 28088 4558
spec 92 17 4558
mp 16526 28089 28090
mp 1662 28091 4558
* 26196 17
s 28093
= 26224 28094
imp 28095 89
all 28096
imp 28097 89
imp 4305 28098
all 28099
imp 28100 89
all 28101
imp 28102 89
* 24907 1
* 24938 17
s 28105
= 28104 28106
imp 28107 89
all 28108
imp 28109 89
imp 3466 28110
all 28111
imp 28112 89
all 28113
imp 28114 89
* 127 28094
+ 28116 17
* 26196 28117
s 28118
= 26224 28119
imp 28120 89
all 28121
imp 28122 89
imp 4305 28123
all 28124
* 17 26056
+ 28126 1
spec 28113 28127 4558
* 1641 1
= 28129 5
imp 28130 89
all 28131
imp 28132 89
s 26297
* 25918 28134
* 112 28134
+ 28136 5
* 7787 28137
s 28138
= 1 28119
* 26196 1
s 28141
* 127 28142
+ 28143 1
* 26196 28144
s 28145
* 26198 28142
= 28146 28147
* 24938 1
s 28149
* 5 28150
+ 28151 1
* 24938 28152
s 28153
* 24938 5
s 28155
* 28156 28150
= 28154 28157
all 28158
spec 1356 7787 4558
spec 28159 112 28160
spec 28148 5 28161
refl 28139
law 28163
subst 28140 28139 28135 28162 28164
imp 15324 89
* 26198 28094
= 26224 28167
imp 28168 89
all 28169
imp 28170 89
* 24938 263
s 28172
= 28129 28173
imp 28174 89
all 28175
imp 28176 89
* 28173 5
= 28129 28178
imp 28179 89
all 28180
imp 28181 89
imp 28177 28182
= 26148 17
imp 28184 89
all 28185
imp 28186 89
= 26148 69
imp 28188 89
all 28189
imp 28190 89
imp 28187 28191
all 28192
* 193 470
s 28194
spec 1216 28195 4558
spec 28193 25918 28196
spec 28183 28134 28197
= 28104 28173
imp 28199 89
all 28200
imp 28201 89
imp 3023 28202
spec 28203 1 4558
spec 209 127 8146
spec 1218 127 8148
mp 4305 28206 4558
mp 15900 28205 28207
mp 28166 28208 4558
mp 3494 28204 28209
mp 26228 28198 28210
mp 28171 4558 28211
intro 28212
* 24938 112
s 28214
* 28173 28215
= 28104 28216
imp 28217 89
all 28218
imp 28219 89
subst 8196 1 127 4558 8198
* 471 274
s 28222
* 28223 1
= 28224 5
imp 28225 89
all 28226
imp 28227 89
* 28134 25918
= 1 28167
* 26198 1
* 1 26198
= 28231 28232
spec 66 25918 4558
spec 28233 28134 28234
refl 28135
law 28236
subst 28230 28135 28229 28235 28237
* 23950 1
= 28239 28094
imp 28240 89
all 28241
imp 28242 89
= 28224 28215
imp 28244 89
all 28245
imp 28246 89
* 28215 5
= 28224 28248
imp 28249 89
all 28250
imp 28251 89
imp 28247 28252
* 1109 291
s 28254
* 28255 1
= 28256 17
imp 28257 89
all 28258
imp 28259 89
= 28256 69
imp 28261 89
all 28262
imp 28263 89
imp 28260 28264
all 28265
spec 1216 23921 4558
spec 28266 28134 28267
spec 28253 25918 28268
* 23921 17
= 28270 28134
spec 28241 17 4558
mp 28271 28272 4558
intro 28273
mp 28243 28269 28274
subst 28228 28229 28135 28238 28275
subst 28220 127 1 28221 28276
mp 28171 4558 28277
intro 28278
mp 28166 28213 28279
intro 28280
dne 28281
subst 28133 28135 28139 28165 28282
intro 28283
gen 28284
mp 28125 28128 28285
intro 28286
mp 28115 4558 28287
intro 28288
gen 28289
mp 28024 4558 28290
intro 28291
dne 28292
mp 28103 4558 28293
intro 28294
gen 28295
mp 28027 28092 28296
intro 28297
dne 28298
mp 28020 4558 28299
intro 28300
gen 28301
mp 27951 28009 28302
intro 28303
dne 28304
intro 28305
intro 28306
gen 28307
mp 27966 28005 28308
mp 27954 27958 28309
intro 28310
intro 28311
gen 28312
gen 28313
mp 1386 27947 28314
intro 28315
s 148
* 17 28317
+ 28318 5
* 112 28319
s 28320
= 28321 1
* 17 17
* 5 28323
* 1 28324
+ 13625 17374
+ 28325 28326
+ 51 28327
s 714
* 28329 28317
= 1 28330
= 28330 1
+ 51 17374
+ 51 13625
* 28333 28334
+ 51 17376
+ 51 14662
* 28336 28337
= 28338 1
+ 28325 17374
+ 28334 28340
* 5 27051
+ 28342 17376
+ 28337 28343
= 28344 1
+ 13625 28340
+ 51 28346
+ 14662 28343
+ 51 28348
= 28349 231
+ 28342 1
+ 14662 28351
+ 14662 1
+ 28342 28353
= 28352 28354
+ 13845 8
+ 13845 1
+ 5 28357
= 28356 28358
all 28359
spec 34 13625 4558
spec 28360 28325 28361
spec 28355 17374 28362
refl 28347
law 28364
subst 28350 28346 28327 28363 28365
+ 28337 1
+ 51 28353
= 28367 28368
spec 19217 13625 19218
spec 28369 28340 28370
subst 28345 28347 28328 28366 28371
* 51 28334
* 17374 28334
+ 28373 28374
* 51 28337
* 17376 28337
+ 28376 28377
= 28378 1
+ 28334 28374
+ 28337 28377
= 28381 28367
= 28377 1
+ 17374 28325
+ 17376 1
+ 1 17376
= 28385 28386
spec 15 17374 4558
spec 28387 28325 28388
* 17374 13625
+ 27344 28390
* 17376 51
* 17376 14662
+ 28392 28393
= 28394 1
+ 17374 28390
+ 17376 28393
= 28397 28385
= 28393 1
* 1 28323
* 5 28400
* 5 27050
* 17 28402
= 28403 1
* 64 28323
spec 20850 28323 20851
* 59 28323
* 69 27050
* 1 27050
= 28408 28409
refl 28407
law 28411
subst 28410 59 64 20894 28412
= 1 28408
spec 84 28323 20899
subst 28414 28407 28401 28415 28412
subst 28404 28407 28405 28413 28416
subst 28404 28405 28325 28406 28417
* 17 13625
* 5 28419
* 112 14662
* 17 28421
= 28422 70
= 28421 1
* 13625 17
* 14662 1
* 5 1205
= 28426 28427
spec 85 17 20663
spec 28428 17 28429
* 70 17
* 148 112
= 28432 17406
spec 17429 1 17430
refl 28431
law 28435
subst 28433 70 13625 28434 28436
= 1 28432
spec 27284 1 27285
spec 17398 17 28439
subst 28438 28431 28419 28440 28436
subst 28424 28431 28425 28437 28441
subst 28424 28425 28400 28430 28442
refl 28420
law 28444
subst 28423 28419 28400 28443 28445
spec 17440 13625 17441
subst 28399 28420 28401 28446 28447
subst 28399 28401 28325 28418 28448
refl 28396
law 28450
subst 28398 28390 28325 28449 28451
+ 1 28393
= 28394 28453
spec 53 17374 4558
refl 28391
law 28456
subst 28454 27344 17374 28455 28457
subst 28395 28396 28384 28452 28458
* 17376 231
+ 28392 17438
= 28460 28461
* 27070 8
* 27070 5
+ 28464 27278
= 28463 28465
all 28466
spec 74 17374 4558
spec 28467 51 28468
spec 28462 13625 28469
subst 28383 28391 28384 28459 28470
subst 28383 28384 28340 28389 28471
refl 28380
law 28473
subst 28382 28374 28340 28472 28474
+ 1 28377
= 28378 28476
= 28376 1
* 51 13625
+ 14632 28479
* 51 14662
+ 14632 28481
= 28482 1
+ 51 28479
+ 51 28481
= 28485 231
spec 56 13625 4558
refl 28484
law 28488
subst 28486 28479 13625 28487 28489
+ 1 28481
= 28482 28491
refl 28480
law 28493
subst 28492 14632 51 14715 28494
subst 28483 28484 28334 28490 28495
* 51 231
+ 14632 55
= 28497 28498
spec 20784 51 20785
spec 28499 13625 28500
subst 28478 28480 28334 28496 28501
refl 28375
law 28503
subst 28477 28373 28334 28502 28504
subst 28379 28380 28341 28475 28505
* 28336 1
+ 55 17438
= 28507 28508
spec 19562 17374 19563
spec 28509 28334 28510
subst 28339 28375 28341 28506 28511
subst 28339 28341 28328 28372 28512
* 28333 1347
* 28336 28317
= 28515 28507
= 28317 1
+ 13625 51
+ 1 14662
= 28353 28519
spec 15 13625 4558
spec 28520 51 28521
s 13625
+ 14662 51
= 1 28524
= 28524 1
+ 13625 0
s 28527
+ 14662 0
s 28529
= 28530 193
add0 13625
law 28532
refl 28528
law 28534
subst 28531 28527 13625 28533 28535
addS 13625 0
law 28537
subst 28526 28528 28523 28536 28538
refl 28518
law 28540
subst 28525 28518 28523 28539 28541
= 28317 193
refl 1347
law 28544
subst 28543 70 13625 28434 28545
subst 28517 28523 28518 28542 28546
subst 28517 28518 28334 28522 28547
refl 28514
law 28549
subst 28516 1347 28334 28548 28550
* 1 28317
= 28330 28552
= 28329 1
+ 17374 51
spec 28387 51 28388
s 17374
+ 17376 51
= 1 28558
= 28558 1
+ 17374 0
s 28561
+ 17376 0
s 28563
= 28564 193
add0 17374
law 28566
refl 28562
law 28568
subst 28565 28561 17374 28567 28569
addS 17374 0
law 28571
subst 28560 28562 28557 28570 28572
refl 28555
law 28574
subst 28559 28555 28557 28573 28575
= 28329 193
refl 1352
law 28578
subst 28577 69 17374 17431 28579
subst 28554 28557 28555 28576 28580
subst 28554 28555 28333 28556 28581
refl 1353
law 28583
subst 28553 1352 28333 28582 28584
subst 28332 28514 28335 28551 28585
subst 28332 28335 28328 28513 28586
subst 28331 1353 28328 28587 28584
+ 28327 51
+ 14662 17376
+ 28342 28590
+ 28591 51
= 28592 1
+ 51 28326
+ 28325 28594
+ 28342 231
+ 51 28351
= 28596 28597
* 17 27073
+ 28599 8
+ 28599 1
+ 5 28601
= 28600 28602
all 28603
spec 34 28325 4558
spec 28604 51 28605
spec 28598 28326 28606
+ 28326 51
+ 28325 28608
+ 28590 51
+ 28342 28610
= 28611 28351
= 28610 1
+ 13625 28333
+ 14662 231
= 28615 28368
spec 28360 51 28361
spec 28616 17374 28617
+ 13625 28555
+ 14662 28558
= 28620 28353
refl 28619
law 28622
subst 28621 28555 28333 28556 28623
+ 28590 1
+ 14662 28385
= 28625 28626
+ 13845 5
+ 28628 1
= 28629 28356
all 28630
spec 23 13625 4558
spec 28631 17374 28632
spec 28627 51 28633
subst 28613 28619 28614 28624 28634
subst 28613 28614 28594 28618 28635
refl 28609
law 28637
subst 28612 28608 28594 28636 28638
+ 28591 1
+ 28342 28625
= 28640 28641
+ 28599 5
+ 28643 1
= 28644 28600
all 28645
spec 23 28325 4558
spec 28646 28326 28647
spec 28642 51 28648
subst 28593 28609 28595 28639 28649
subst 28593 28595 28328 28607 28650
s 28327
= 1 28592
+ 28327 0
s 28654
+ 28591 0
s 28656
= 28657 193
add0 28327
law 28659
refl 28655
law 28661
subst 28658 28654 28327 28660 28662
addS 28327 0
law 28664
subst 28593 28655 28652 28663 28665
refl 28589
law 28667
subst 28653 28589 28652 28666 28668
= 28321 193
= 28320 1
* 1 17374
+ 28672 5
+ 1 28673
* 17 28674
* 5 17376
+ 28676 17
+ 5 28677
* 112 28678
= 28679 1
* 17 28673
+ 70 28681
* 112 28677
+ 148 28683
= 28684 1
+ 13625 28681
+ 14662 28683
= 28687 28353
= 28683 1
* 17 28672
+ 28690 69
* 112 28676
+ 28692 714
= 28693 1
+ 28325 69
+ 28342 714
= 28696 28351
refl 28695
law 28698
subst 28697 69 17374 17431 28699
+ 1 714
= 28693 28701
= 28692 1
* 17 17374
* 1 28704
* 5 27719
= 28706 59
= 27719 1
* 17374 17
spec 17440 17 17441
* 69 17
= 27725 17406
refl 28711
law 28713
subst 28712 69 17374 17431 28714
= 1 27725
* 714 1
* 112 70
= 28717 28718
spec 27284 5 27285
spec 28719 17 28720
subst 28716 28711 28704 28721 28714
subst 28708 28711 28709 28715 28722
subst 28708 28709 28324 28710 28723
refl 28705
law 28725
subst 28707 28704 28324 28724 28726
* 13625 17374
spec 28428 17374 28429
* 70 17374
* 148 17376
= 28731 27049
refl 28730
law 28733
subst 28732 70 13625 28434 28734
= 1 28731
spec 17398 17374 28439
subst 28736 28730 28690 28737 28734
subst 28703 28730 28728 28735 28738
subst 28703 28728 28705 28729 28739
subst 28703 28705 28325 28727 28740
refl 28691
law 28742
subst 28702 28690 28325 28741 28743
subst 28694 28695 28340 28700 28744
+ 28676 1
* 112 28746
+ 28692 1205
= 28747 28748
spec 27251 28672 27252
spec 28749 5 28750
subst 28689 28691 28340 28745 28751
refl 28686
law 28753
subst 28688 28681 28340 28752 28754
+ 1 28683
= 28684 28756
refl 28682
law 28758
subst 28757 70 13625 28434 28759
subst 28685 28686 28346 28755 28760
spec 27251 1 27252
spec 21308 28673 28762
subst 28680 28682 28346 28761 28763
subst 28680 28346 28327 28363 28764
= 28320 1205
= 28319 1
+ 28673 1
+ 28677 5
= 28769 1
+ 28672 13
+ 28676 8
+ 5 28746
= 28772 28773
* 17 27070
+ 28775 8
+ 28775 1
+ 5 28777
= 28776 28778
all 28779
spec 34 28672 4558
spec 28780 1 28781
spec 28774 5 28782
+ 28672 8
+ 28676 18
= 28785 28746
refl 28784
law 28787
subst 28786 8 13 26652 28788
+ 28677 1
+ 28676 25
= 28790 28791
+ 28775 5
+ 28793 1
= 28794 28776
all 28795
spec 23 28672 4558
spec 28796 5 28797
spec 28792 1 28798
subst 28770 28784 28771 28789 28799
subst 28770 28771 28674 28783 28800
= 28319 13
= 28318 1
* 5 28334
* 17 28337
= 28805 1
+ 5 28672
spec 25833 28672 25834
* 5 13625
+ 17242 28809
* 17 14662
+ 26466 28811
= 28812 1
+ 5 28809
+ 17 28811
= 28815 25
= 28811 1
* 64 17
spec 20850 17 20851
* 59 17
* 69 112
= 28821 17406
refl 28820
law 28823
subst 28822 59 64 20894 28824
= 1 28821
spec 84 17 20899
subst 28826 28820 28809 28827 28824
subst 28817 28820 28818 28825 28828
subst 28817 28818 28672 28819 28829
refl 28814
law 28831
subst 28816 28809 28672 28830 28832
+ 1 28811
= 28812 28834
refl 28810
law 28836
subst 28835 17242 5 26484 28837
subst 28813 28814 28807 28833 28838
spec 26491 13625 26492
subst 28806 28810 28807 28839 28840
subst 28806 28807 28673 28808 28841
= 28318 70
refl 1348
law 28844
subst 28843 1347 28334 28548 28845
subst 28803 28804 28673 28842 28846
refl 1349
law 28848
subst 28802 1348 28673 28847 28849
subst 28767 28768 28674 28801 28850
refl 1350
law 28852
subst 28766 1349 28674 28851 28853
subst 28671 28675 28327 28765 28854
refl 1351
law 28856
subst 28670 1350 28327 28855 28857
subst 28322 28652 28589 28669 28858
subst 28322 28589 28328 28651 28859
subst 28322 28328 1353 28588 28860
gen 28861
gen 28862
gen 28863
mp 1357 28316 28864
intro 28865
* 7539 5
* 23921 1
s 28868
= 28867 28869
imp 28870 89
all 28871
imp 28872 89
imp 28873 89
all 28874
imp 28875 89
= 58 263
imp 28877 89
all 28878
spec 24670 193 4558
spec 235 1 4558
mp 235 28880 28881
imp 1560 186
imp 24556 28883
spec 27991 17 27992
spec 28884 112 28885
+ 193 5
= 28887 17
spec 1366 5 4558
+ 6 17
= 28890 1
+ 51 13
+ 168 5
= 1 28893
= 28893 1
+ 51 17
+ 28896 5
= 28897 1
+ 51 18
= 28899 231
refl 19215
law 28901
subst 28900 8 13 26652 28902
+ 28896 1
+ 51 25
= 28904 28905
spec 19217 5 19218
spec 28906 1 28907
subst 28898 19215 28892 28903 28908
= 28893 13
= 168 1
+ 5 51
spec 25833 51 25834
+ 17 51
= 1 28914
= 28914 1
s 16990
s 16992
= 28918 193
refl 28917
law 28920
subst 28919 16990 5 17237 28921
addS 5 0
law 28923
subst 28916 28917 6 28922 28924
refl 28912
law 28926
subst 28915 28912 6 28925 28927
subst 28911 28912 19213 28913 28928
refl 7
law 28930
subst 28910 6 19213 28929 28931
subst 28895 19214 28892 28909 28932
subst 28894 7 28892 28933 28931
+ 231 5
spec 19217 1 19218
spec 19216 5 28936
= 28890 42
= 6 1
spec 15 1 4558
spec 14 51 28940
= 1 28912
= 28912 1
s 14724
= 28917 193
add0 1
law 28946
refl 28944
law 28948
subst 28945 14724 1 28947 28949
addS 1 0
law 28951
subst 28943 28944 193 28950 28952
refl 14742
law 28954
subst 28942 14742 193 28953 28955
subst 28939 14742 231 28941 28956
refl 28887
law 28958
subst 28938 193 231 28957 28959
subst 28891 28935 28892 28937 28960
subst 28891 28892 7 28934 28961
subst 28891 7 17 4558 28962
mp 28888 28889 28963
intro 28964
mp 1368 28886 28965
mp 2410 28966 4558
mp 16749 28882 28967
* 7994 5
s 28239
= 28969 28970
imp 28971 89
all 28972
imp 28973 89
imp 28974 89
all 28975
imp 28976 89
* 7539 1
* 7538 7538
* 7538 28979
s 28980
= 28978 28981
imp 28982 89
all 28983
= 231 7538
imp 28985 89
all 28986
imp 28987 89
spec 1297 1325 4558
spec 18211 263 18212
mp 18201 28990 18214
mp 24709 28991 4558
mp 28988 28989 28992
* 394 274
s 28994
* 28995 5
s 28224
= 28996 28997
imp 28998 89
all 28999
imp 29000 89
imp 29001 89
all 29002
imp 29003 89
* 432 17
* 432 7993
* 29005 29006
+ 29007 5
* 7994 29008
= 29009 28970
imp 29010 89
all 29011
imp 29012 89
* 256 7538
* 22172 29014
+ 29015 1
spec 29002 29016 4558
* 7539 29016
* 23921 29015
s 29019
= 29018 29020
spec 29011 29015 4558
= 29009 1
* 7539 29015
+ 29024 28978
* 7994 29007
+ 29026 28969
= 29027 1
+ 29024 28981
* 7993 7993
* 7993 29030
s 29031
+ 29026 29032
= 29033 1
* 1442 29015
s 29035
+ 29024 29036
* 7579 29007
s 29038
+ 29026 29039
= 29040 1
+ 7539 1442
* 29042 29015
s 29043
+ 7994 7579
* 29045 29007
s 29046
* 1 29007
s 29048
= 29047 29049
= 1 23950
= 23950 1
+ 256 168
* 29053 470
s 29054
+ 432 256
* 29056 499
s 29057
= 29058 1
+ 7538 1442
s 29060
= 1 29045
+ 7994 1
+ 7993 1
s 29064
= 29063 29065
spec 11 7538 4558
spec 29066 1442 29067
refl 29042
law 29069
subst 29062 29042 29061 29068 29070
= 29058 193
* 29056 1
+ 1496 1254
= 29073 29074
+ 394 5
* 29076 1
+ 18340 59
= 29077 29078
all 29079
spec 80 256 4558
spec 29080 168 29081
spec 29075 470 29082
refl 29055
law 29084
subst 29072 29054 29060 29083 29085
subst 29059 29061 29042 29071 29086
s 18031
= 23950 29088
s 2151
= 1 29056
addS 256 17
law 29092
refl 29053
law 29094
subst 29091 29053 29090 29093 29095
= 394 193
+ 432 112
= 1 29098
refl 2151
law 29100
subst 29099 2151 127 4558 29101
refl 432
law 29103
subst 29097 127 2151 29102 29104
subst 26620 29090 29053 29096 29105
refl 23921
law 29107
subst 29089 432 29053 29106 29108
subst 29052 29055 29042 29087 29109
subst 29051 23921 29042 29110 29108
refl 29044
law 29112
subst 29050 29042 23921 29111 29113
+ 29024 29035
s 29115
+ 29026 29038
s 29117
= 29118 193
= 1 29046
* 29045 1
* 7994 1
* 7579 1
+ 29122 29123
= 29121 29124
+ 28995 5
* 29126 1
* 28995 1
+ 29128 59
= 29127 29129
all 29130
spec 80 7539 4558
spec 29131 1442 29132
spec 29125 29015 29133
refl 29043
law 29135
subst 29120 29043 29115 29134 29136
refl 29116
law 29138
subst 29119 29115 29043 29137 29139
addS 29024 29035
law 29141
subst 29041 29116 29044 29140 29142
subst 29041 29044 29020 29114 29143
+ 29026 193
= 29033 29145
= 1 29038
= 29038 1
* 168 22172
* 470 29014
* 29149 29150
* 499 29006
* 1 29152
= 29153 29031
* 256 29005
= 1 29155
= 29155 1
* 256 371
* 432 23617
= 29159 1496
refl 29158
law 29161
subst 29160 371 470 4558 29162
+ 28676 14662
+ 17374 29164
+ 5 29165
= 1 29159
= 29159 1
+ 5 17374
* 27192 29169
* 26599 27053
= 29171 1
+ 29169 29164
+ 27053 1
+ 17 28385
= 29174 29175
spec 26372 17374 26373
spec 29176 29164 29177
* 51 29169
* 112 29169
+ 29179 29180
* 51 27053
* 127 27053
+ 29182 29183
= 29184 1
+ 29169 29180
+ 27053 29183
= 29187 29174
= 29183 1
+ 14662 28676
+ 1 13845
= 28357 29191
spec 15 14662 4558
spec 29192 28676 29193
* 112 17374
+ 148 29195
* 127 17376
+ 146 29197
= 29198 1
+ 14662 29195
+ 13845 29197
= 29201 28357
= 29197 1
* 5 714
* 17 13411
= 29205 70
refl 29204
law 29207
subst 29206 714 17376 27426 29208
* 14662 17
* 13845 1
* 17 20629
= 29211 29212
spec 17399 112 17400
spec 29213 17 29214
* 148 17
* 146 112
= 29217 17406
refl 29216
law 29219
subst 29218 148 14662 27758 29220
= 1 29217
* 146 1
* 127 70
= 29223 29224
spec 20614 5 20615
spec 29225 17 29226
subst 29222 29216 29195 29227 29220
subst 29203 29216 29210 29221 29228
subst 29203 29210 29204 29215 29229
subst 29203 29204 28676 29209 29230
refl 29200
law 29232
subst 29202 29195 28676 29231 29233
+ 1 29197
= 29198 29235
refl 29196
law 29237
subst 29236 148 14662 27758 29238
subst 29199 29200 29190 29234 29239
* 127 25
+ 146 20629
= 29241 29242
* 263 8
+ 17403 20666
= 29244 29245
all 29246
spec 74 112 4558
spec 29247 5 29248
spec 29243 17374 29249
subst 29189 29196 29190 29240 29250
subst 29189 29190 29164 29194 29251
refl 29186
law 29253
subst 29188 29180 29164 29252 29254
+ 1 29183
= 29184 29256
= 29182 1
* 51 17374
+ 237 29259
+ 7512 27803
= 29261 1
+ 5 29259
+ 17 27803
= 29264 25
spec 56 17374 4558
refl 29263
law 29267
subst 29265 29259 17374 29266 29268
+ 1 27803
= 29261 29270
refl 29260
law 29272
subst 29271 237 5 20949 29273
subst 29262 29263 29169 29269 29274
spec 27823 17374 27824
subst 29258 29260 29169 29275 29276
refl 29181
law 29278
subst 29257 29179 29169 29277 29279
subst 29185 29186 29173 29255 29280
spec 27918 29169 27919
subst 29172 29181 29173 29281 29282
subst 29172 29173 29166 29178 29283
* 27192 371
* 26599 23617
= 29286 27916
= 23617 1
* 28896 5
* 27192 17
= 29290 1
+ 237 69
+ 7512 714
= 29293 1
+ 5 69
+ 17 714
= 29296 25
refl 29295
law 29298
subst 29297 69 17374 17431 29299
= 29293 28701
refl 29292
law 29302
subst 29301 237 5 20949 29303
subst 29294 29295 29169 29300 29304
= 27897 27900
spec 19562 17 19563
spec 29306 5 29307
subst 29291 29292 29169 29305 29308
= 23617 13625
= 256 1
spec 24371 51 24372
= 1 27381
= 27381 1
= 27385 193
add0 17
law 29316
refl 28918
law 29318
subst 29315 16992 17 29317 29319
addS 17 0
law 29321
subst 29314 28918 168 29320 29322
refl 28914
law 29324
subst 29313 28914 168 29323 29325
subst 29311 28914 28896 29312 29326
refl 371
law 29328
subst 29310 168 28896 29327 29329
subst 29288 29289 29169 29309 29330
refl 29285
law 29332
subst 29287 371 29169 29331 29333
* 1 23617
= 29159 29335
subst 29336 256 27192 27398 29162
subst 29168 29285 29170 29334 29337
subst 29168 29170 29166 29284 29338
subst 29167 29158 29166 29339 29162
+ 5 14662
* 28896 29341
+ 17 13845
* 27192 29343
= 29344 1
+ 17374 28676
+ 29341 29346
+ 17376 28775
+ 29343 29348
= 29349 1
+ 14662 29346
+ 5 29351
+ 13845 29348
+ 17 29353
= 29354 25
= 29353 1
+ 17374 29190
+ 13845 28775
+ 17376 29358
= 29359 28385
refl 29357
law 29361
subst 29360 29190 29164 29194 29362
+ 13845 28385
+ 17376 28357
= 29364 29365
+ 2746 8
+ 2746 1
+ 5 29368
= 29367 29369
all 29370
spec 34 14662 4558
spec 29371 17374 29372
spec 29366 28676 29373
subst 29356 29357 29165 29363 29374
refl 29352
law 29376
subst 29355 29351 29165 29375 29377
+ 29343 1
+ 17 28357
= 29379 29380
spec 26372 14662 26373
spec 29381 29346 29382
subst 29350 29352 29166 29378 29383
* 51 29341
* 17 29341
+ 29385 29386
* 51 29343
* 112 29343
+ 29388 29389
= 29390 1
+ 29341 29386
+ 29343 29389
= 29393 29379
= 29389 1
+ 69 28811
* 112 13845
+ 714 29397
= 29398 1
+ 17374 28811
+ 17376 29397
= 29401 28385
= 29397 1
* 17374 112
spec 17440 112 17441
* 714 127
= 29406 20707
refl 28821
law 29408
subst 29407 69 17374 17431 29409
= 1 29406
spec 28719 112 28720
subst 29411 28821 28811 29412 29409
subst 29403 28821 29404 29410 29413
subst 29403 29404 28676 29405 29414
refl 29400
law 29416
subst 29402 28811 28676 29415 29417
+ 1 29397
= 29398 29419
refl 29396
law 29421
subst 29420 69 17374 17431 29422
subst 29399 29400 29346 29418 29423
* 112 25
+ 714 1205
= 29425 29426
spec 27251 5 27252
spec 29427 14662 29428
subst 29395 29396 29346 29424 29429
refl 29392
law 29431
subst 29394 29386 29346 29430 29432
+ 1 29389
= 29390 29434
= 29388 1
+ 237 28481
* 51 13845
+ 7512 29438
= 29439 1
+ 5 28481
+ 17 29438
= 29442 25
spec 56 14662 4558
refl 29441
law 29445
subst 29443 28481 14662 29444 29446
+ 1 29438
= 29439 29448
refl 29437
law 29450
subst 29449 237 5 20949 29451
subst 29440 29441 29341 29447 29452
spec 27823 14662 27824
subst 29436 29437 29341 29453 29454
refl 29387
law 29456
subst 29435 29385 29341 29455 29457
subst 29391 29392 29347 29433 29458
spec 29306 29341 29307
subst 29345 29387 29347 29459 29460
subst 29345 29347 29166 29384 29461
* 28896 22172
* 27192 29005
= 29464 27897
= 29005 1
* 27192 5
* 26599 17
= 29468 1
+ 237 148
+ 7512 146
= 29471 1
+ 5 148
+ 17 146
= 29474 25
refl 29473
law 29476
subst 29475 148 14662 27758 29477
+ 1 146
= 29471 29479
refl 29470
law 29481
subst 29480 237 5 20949 29482
subst 29472 29473 29341 29478 29483
spec 27918 5 27919
subst 29469 29470 29341 29484 29485
= 29005 13625
refl 22172
law 29488
subst 29487 256 27192 27398 29489
subst 29466 29467 29341 29486 29490
refl 29463
law 29492
subst 29465 22172 29341 29491 29493
* 1 29005
= 29155 29495
refl 29149
law 29497
subst 29496 168 28896 29327 29498
subst 29157 29463 29342 29494 29499
subst 29157 29342 29166 29462 29500
subst 29157 29166 29158 29340 29501
subst 29157 29158 7538 29163 29502
subst 29156 29149 7538 29503 29498
* 7993 1
= 29505 29031
= 1 29152
= 29152 1
* 470 256
* 29509 7538
* 499 432
* 29511 7993
* 1 7993
= 29512 29513
spec 18045 256 18046
refl 29510
law 29516
subst 29514 29509 7538 29515 29517
= 1 29512
* 29511 1
* 499 1496
= 29520 29521
spec 18075 256 18076
spec 29522 7538 29523
subst 29519 29510 29150 29524 29517
subst 29508 29510 28979 29518 29525
refl 29150
law 29527
subst 29507 29150 28979 29526 29528
refl 28980
law 29530
subst 29506 28979 29150 29529 29531
subst 29154 7538 29149 29504 29532
* 29005 1
* 7579 29534
* 29155 17356
= 29535 29536
* 23905 59
* 1493 21162
= 29538 29539
all 29540
* 19476 59
* 2072 70
= 29542 29543
all 29544
all 29545
spec 1304 168 4558
spec 29546 470 29547
spec 29541 22172 29548
spec 29537 29014 29549
subst 29148 29151 28980 29533 29550
refl 29035
law 29552
subst 29147 29035 28980 29551 29553
refl 29029
law 29555
subst 29146 28980 29035 29554 29556
subst 29034 29037 29020 29144 29557
+ 29026 1
= 29027 29559
refl 29025
law 29561
subst 29560 28978 28981 4558 29562
subst 29028 29029 29020 29558 29563
+ 29007 1
* 7994 29565
+ 29026 29122
= 29566 29567
* 28995 8
+ 28996 29128
= 29569 29570
all 29571
spec 74 7539 4558
spec 29572 29015 29573
spec 29568 1 29574
subst 29023 29025 29020 29564 29575
mp 29021 29022 29576
intro 29577
mp 29013 29017 29578
intro 29579
mp 29004 4558 29580
intro 29581
gen 29582
mp 28984 28993 29583
intro 29584
dne 29585
mp 28977 4558 29586
intro 29587
gen 29588
mp 28879 28968 29589
intro 29590
dne 29591
mp 28876 4558 29592
intro 29593
gen 29594
mp 1323 4558 29595
intro 29596
dne 29597
intro 29598
intro 29599
intro 29600
intro 29601
gen 29602
gen 29603
gen 29604
gen 29605
mp 1346 28866 29606
intro 29607
* 13411 69
= 29609 1
* 112 83
* 112 69
* 127 29612
= 29613 1
* 112 20849
* 146 148
= 1 29616
spec 29225 70 29226
refl 1300
law 29619
subst 29617 1300 29615 29618 29620
= 29613 20629
= 29612 1
* 17 148
= 1 29624
= 29624 1
= 29624 70
refl 20849
law 29628
subst 29627 70 13625 28434 29629
subst 29626 28809 28672 28830 29630
subst 29625 20849 28672 29631 29629
* 17 64
= 29195 1
* 1 69
= 29204 59
refl 29635
law 29637
subst 29636 69 17374 17431 29638
* 13625 5
spec 28428 5 28429
* 70 5
= 29216 13625
refl 29642
law 29644
subst 29643 70 13625 28434 29645
= 1 29216
spec 17398 5 28439
subst 29647 29642 29633 29648 29645
subst 29634 29642 29640 29646 29649
subst 29634 29640 29635 29641 29650
subst 29634 29635 28672 29639 29651
= 29612 1205
refl 83
law 29654
subst 29653 59 64 20894 29655
subst 29623 29633 28672 29652 29656
subst 29623 28672 20849 29632 29657
refl 29611
law 29659
subst 29622 83 20849 29658 29660
subst 29614 29615 1300 29621 29661
spec 27734 59 27735
subst 29610 29611 1300 29662 29663
gen 29664
gen 29665
gen 29666
gen 29667
mp 1305 29608 29668
intro 29669
spec 1288 1 4558
mp 1196 29671 4558
* 17 28323
s 29673
= 2099 29674
imp 29675 89
all 29676
imp 29677 89
s 59
* 6 29679
= 29680 1292
spec 29676 29679 4558
s 64
* 193 29683
* 1 1
* 1 29685
s 29686
= 29684 29687
subst 14301 5 193 4558 14303
* 6 5
s 29690
* 14285 29691
= 29692 1
+ 29685 29686
+ 29685 29694
+ 29685 29695
+ 1 29696
+ 1 29697
+ 1 29698
+ 51 29699
+ 51 29700
* 193 193
* 193 29702
s 29703
* 6 6
* 6 29705
s 29706
= 1 29707
= 29707 1
+ 29700 51
+ 1290 1291
+ 1290 29711
+ 1290 29712
+ 5 29713
+ 5 29714
+ 5 29715
+ 51 29716
+ 29717 51
= 29718 1
+ 29699 51
+ 51 29720
+ 29716 51
+ 51 29722
= 29723 231
= 29722 1
+ 51 29698
+ 1 29726
spec 27853 29698 27855
+ 29698 51
+ 1 29729
+ 29715 51
+ 5 29731
= 29732 8
= 29731 1
+ 51 29697
+ 1 29735
spec 27853 29697 27855
+ 29697 51
+ 1 29738
+ 29714 51
+ 5 29740
= 29741 8
= 29740 1
+ 51 29696
+ 1 29744
spec 27853 29696 27855
+ 29696 51
+ 1 29747
+ 29713 51
+ 5 29749
= 29750 8
= 29749 1
+ 51 29695
+ 29685 29753
+ 1290 231
+ 1290 1
+ 51 29756
= 29755 29757
+ 28323 8
+ 28323 1
+ 5 29760
= 29759 29761
all 29762
spec 34 29685 4558
spec 29763 51 29764
spec 29758 29695 29765
+ 29695 51
+ 29685 29767
+ 29712 51
+ 1290 29769
= 29770 29756
= 29769 1
+ 51 29694
+ 29685 29773
spec 29758 29694 29765
+ 29694 51
+ 29685 29776
+ 29711 51
+ 1290 29778
= 29779 29756
= 29778 1
+ 51 29686
+ 29685 29782
spec 29758 29686 29765
+ 29686 51
+ 29685 29785
+ 1291 51
+ 1290 29787
= 29788 29756
+ 1291 1
+ 1 1291
= 29790 29791
spec 15 29686 4558
spec 29792 51 29793
refl 29786
law 29795
subst 29789 29785 29782 29794 29796
+ 29711 1
+ 1290 29790
= 29798 29799
+ 28323 5
+ 29801 1
= 29802 29759
all 29803
spec 23 29685 4558
spec 29804 29686 29805
spec 29800 51 29806
subst 29781 29786 29783 29797 29807
subst 29781 29783 29773 29784 29808
refl 29777
law 29810
subst 29780 29776 29773 29809 29811
+ 29712 1
+ 1290 29798
= 29813 29814
spec 29804 29694 29805
spec 29815 51 29816
subst 29772 29777 29774 29812 29817
subst 29772 29774 29753 29775 29818
refl 29768
law 29820
subst 29771 29767 29753 29819 29821
+ 29713 1
+ 1290 29813
= 29823 29824
spec 29804 29695 29805
spec 29825 51 29826
subst 29752 29768 29754 29822 29827
subst 29752 29754 29744 29766 29828
refl 29748
law 29830
subst 29751 29747 29744 29829 29831
+ 29714 1
+ 5 29823
= 29833 29834
spec 22 29696 26413
spec 29835 51 29836
subst 29743 29748 29745 29832 29837
subst 29743 29745 29735 29746 29838
refl 29739
law 29840
subst 29742 29738 29735 29839 29841
+ 29715 1
+ 5 29833
= 29843 29844
spec 22 29697 26413
spec 29845 51 29846
subst 29734 29739 29736 29842 29847
subst 29734 29736 29726 29737 29848
refl 29730
law 29850
subst 29733 29729 29726 29849 29851
+ 29716 1
+ 5 29843
= 29853 29854
spec 22 29698 26413
spec 29855 51 29856
subst 29725 29730 29727 29852 29857
subst 29725 29727 29700 29728 29858
refl 29721
law 29860
subst 29724 29720 29700 29859 29861
+ 29717 1
+ 51 29853
= 29863 29864
spec 19217 29699 19218
spec 29865 51 29866
subst 29719 29721 29701 29862 29867
s 29700
= 1 29718
+ 29700 0
s 29871
+ 29717 0
s 29873
= 29874 193
add0 29700
law 29876
refl 29872
law 29878
subst 29875 29871 29700 29877 29879
addS 29700 0
law 29881
subst 29719 29872 29869 29880 29882
refl 29710
law 29884
subst 29870 29710 29869 29883 29885
= 29707 193
= 29706 1
+ 1 29685
+ 1 29889
+ 51 29890
* 231 29891
+ 5 1290
+ 5 29893
+ 51 29894
* 19213 29895
= 29896 1
+ 1 29695
+ 29891 29898
+ 5 29712
+ 29895 29900
= 29901 1
+ 29890 29898
+ 51 29903
+ 29894 29900
+ 51 29905
= 29906 231
= 29905 1
+ 29889 29898
+ 1 29909
+ 29893 29900
+ 5 29911
= 29912 8
= 29911 1
+ 29685 29898
+ 1 29915
+ 1290 29900
+ 5 29917
= 29918 8
+ 1290 8
+ 5 29756
= 29920 29921
spec 29763 1 29764
spec 29922 29695 29923
refl 29916
law 29925
subst 29919 29915 29697 29924 29926
+ 29893 1
= 29928 29921
spec 22 29685 26413
spec 29929 29898 29930
subst 29914 29916 29698 29927 29931
refl 29910
law 29933
subst 29913 29909 29698 29932 29934
+ 29894 1
+ 5 29928
= 29936 29937
spec 22 29889 26413
spec 29938 29898 29939
subst 29908 29910 29699 29935 29940
refl 29904
law 29942
subst 29907 29903 29699 29941 29943
+ 29895 1
+ 51 29936
= 29945 29946
spec 19217 29890 19218
spec 29947 29898 29948
subst 29902 29904 29700 29944 29949
* 51 29891
* 1 29891
+ 29951 29952
* 51 29895
* 5 29895
+ 29954 29955
= 29956 1
+ 29891 29952
+ 29895 29955
= 29959 29945
= 29955 1
* 1 29890
+ 52 29962
* 5 29894
+ 17242 29964
= 29965 1
+ 1 29962
+ 5 29964
= 29968 8
= 29964 1
* 1 29889
+ 29685 29971
* 5 29893
+ 1290 29973
= 29974 29756
* 5 8
+ 1290 59
= 29976 29977
spec 73 1 26512
spec 29978 29685 29979
refl 29972
law 29981
subst 29975 29971 29694 29980 29982
spec 29978 29889 29979
subst 29970 29972 29695 29983 29984
refl 29967
law 29986
subst 29969 29962 29695 29985 29987
+ 1 29964
= 29965 29989
refl 29963
law 29991
subst 29990 52 1 17245 29992
subst 29966 29967 29898 29988 29993
spec 26526 29890 26527
subst 29961 29963 29898 29994 29995
refl 29958
law 29997
subst 29960 29952 29898 29996 29998
+ 1 29955
= 29956 30000
= 29954 1
* 51 29890
+ 14632 30003
* 51 29894
+ 14632 30005
= 30006 1
+ 51 30003
+ 51 30005
= 30009 231
= 30005 1
* 51 29889
+ 55 30012
* 51 29893
+ 237 30014
= 30015 1
+ 1 30012
+ 5 30014
= 30018 8
= 30014 1
* 51 29685
+ 55 30021
* 51 1290
+ 237 30023
= 30024 1
+ 1 30021
+ 5 30023
= 30027 8
spec 56 29685 4558
refl 30026
law 30030
subst 30028 30021 29685 30029 30031
+ 1 30023
= 30024 30033
refl 30022
law 30035
subst 30034 55 1 21327 30036
subst 30025 30026 29889 30032 30037
spec 20784 1 20785
spec 20783 29685 30039
subst 30020 30022 29889 30038 30040
refl 30017
law 30042
subst 30019 30012 29889 30041 30043
+ 1 30014
= 30015 30045
refl 30013
law 30047
subst 30046 55 1 21327 30048
subst 30016 30017 29890 30044 30049
spec 20783 29889 30039
subst 30011 30013 29890 30050 30051
refl 30008
law 30053
subst 30010 30003 29890 30052 30054
+ 1 30005
= 30006 30056
refl 30004
law 30058
subst 30057 14632 51 14715 30059
subst 30007 30008 29891 30055 30060
spec 28499 29890 28500
subst 30002 30004 29891 30061 30062
refl 29953
law 30064
subst 30001 29951 29891 30063 30065
subst 29957 29958 29899 29999 30066
spec 19562 1 19563
spec 19561 29891 30068
subst 29897 29953 29899 30067 30069
subst 29897 29899 29700 29950 30070
* 231 29702
* 19213 29705
= 30073 19559
= 29705 1
* 231 231
* 19213 19213
= 30077 1
+ 231 29889
spec 19216 29889 28936
* 1 231
+ 28497 30081
* 51 19213
* 5 19213
+ 30083 30084
= 30085 1
+ 231 30081
+ 19213 30084
= 30088 19214
= 30084 1
+ 52 29685
+ 17242 1290
+ 1 1290
= 30092 30093
refl 30091
law 30095
subst 30094 52 1 17245 30096
spec 26526 1 26527
subst 30090 30091 29889 30097 30098
refl 30087
law 30100
subst 30089 30081 29889 30099 30101
+ 1 30084
= 30085 30103
= 30083 1
+ 14632 237
= 30106 1
+ 51 55
+ 51 237
= 30109 231
refl 30108
law 30111
subst 30110 55 1 21327 30112
+ 1 237
= 30106 30114
refl 28498
law 30116
subst 30115 14632 51 14715 30117
subst 30107 30108 231 30113 30118
spec 28499 1 28500
subst 30105 28498 231 30119 30120
refl 30082
law 30122
subst 30104 28497 231 30121 30123
subst 30086 30087 30079 30102 30124
spec 19561 231 30068
subst 30078 30082 30079 30125 30126
subst 30078 30079 29891 30080 30127
* 231 193
* 19213 6
= 30130 19559
refl 30129
law 30132
subst 30131 193 231 28957 30133
* 1 6
= 29705 30135
refl 29702
law 30137
subst 30136 193 231 28957 30138
subst 30075 30129 30076 30134 30139
subst 30075 30076 29891 30128 30140
refl 30072
law 30142
subst 30074 29702 29891 30141 30143
* 1 29705
= 29706 30145
refl 29703
law 30147
subst 30146 193 231 28957 30148
subst 29888 30072 29892 30144 30149
subst 29888 29892 29700 30071 30150
refl 29704
law 30152
subst 29887 29703 29700 30151 30153
subst 29709 29869 29710 29886 30154
subst 29709 29710 29701 29868 30155
subst 29708 29704 29701 30156 30153
+ 51 231
+ 51 29889
* 30158 30159
+ 51 19213
+ 51 29893
* 30161 30162
= 30163 1
+ 1 29898
+ 51 30165
+ 30159 30166
+ 5 29900
+ 51 30168
+ 30162 30169
= 30170 1
+ 29889 30166
+ 51 30172
+ 29893 30169
+ 51 30174
= 30175 231
= 30174 1
+ 29685 30166
+ 1 30178
+ 1290 30169
+ 5 30180
= 30181 8
= 30180 1
+ 29685 30165
+ 51 30184
+ 1290 30168
+ 51 30186
= 30187 231
= 30186 1
spec 29922 29898 29923
subst 30189 29916 29698 29927 30190
refl 30185
law 30192
subst 30188 30184 29698 30191 30193
spec 29758 30165 29765
subst 30183 30185 29726 30194 30195
refl 30179
law 30197
subst 30182 30178 29726 30196 30198
spec 29929 30166 29930
subst 30177 30179 29727 30199 30200
subst 30177 29727 29700 29728 30201
refl 30173
law 30203
subst 30176 30172 29700 30202 30204
+ 30162 1
+ 51 29928
= 30206 30207
spec 19217 29889 19218
spec 30208 30166 30209
subst 30171 30173 29701 30205 30210
* 51 30159
* 231 30159
+ 30212 30213
* 51 30162
* 19213 30162
+ 30215 30216
= 30217 1
+ 30159 30213
+ 30162 30216
= 30220 30206
= 30216 1
+ 1 29694
+ 30159 30223
+ 5 29711
+ 30162 30225
= 30226 1
+ 29889 30223
+ 51 30228
+ 29893 30225
+ 51 30230
= 30231 231
= 30230 1
+ 29685 30223
+ 1 30234
+ 1290 30225
+ 5 30236
= 30237 8
spec 29922 29694 29923
refl 30235
law 30240
subst 30238 30234 29898 30239 30241
spec 29929 30223 29930
subst 30233 30235 30165 30242 30243
refl 30229
law 30245
subst 30232 30228 30165 30244 30246
spec 30208 30223 30209
subst 30227 30229 30166 30247 30248
* 1 30159
+ 30212 30250
* 5 30162
+ 30215 30252
= 30253 1
+ 30159 30250
+ 30162 30252
= 30256 30206
= 30252 1
+ 52 29971
+ 17242 29973
= 30260 1
+ 1 29971
+ 5 29973
= 30263 8
refl 30262
law 30265
subst 30264 29971 29694 29980 30266
+ 1 29973
= 30260 30268
refl 30259
law 30270
subst 30269 52 1 17245 30271
subst 30261 30262 30223 30267 30272
spec 26526 29889 26527
subst 30258 30259 30223 30273 30274
refl 30255
law 30276
subst 30257 30250 30223 30275 30277
+ 1 30252
= 30253 30279
= 30215 1
+ 14632 30012
+ 14632 30014
= 30283 1
+ 51 30012
+ 51 30014
= 30286 231
refl 30285
law 30288
subst 30287 30012 29889 30041 30289
= 30283 30045
refl 30282
law 30292
subst 30291 14632 51 14715 30293
subst 30284 30285 30159 30290 30294
spec 28499 29889 28500
subst 30281 30282 30159 30295 30296
refl 30251
law 30298
subst 30280 30212 30159 30297 30299
subst 30254 30255 30224 30278 30300
spec 19561 30159 30068
subst 30222 30251 30224 30301 30302
subst 30222 30224 30166 30249 30303
refl 30219
law 30305
subst 30221 30213 30166 30304 30306
+ 1 30216
= 30217 30308
refl 30214
law 30310
subst 30309 30212 30159 30297 30311
subst 30218 30219 30167 30307 30312
* 30161 1
+ 55 19559
= 30314 30315
spec 19562 231 19563
spec 30316 30159 30317
subst 30164 30214 30167 30313 30318
subst 30164 30167 29701 30211 30319
* 193 1
s 30321
* 30158 30322
* 30161 29691
= 30324 30314
= 29691 1
+ 29889 51
+ 29893 51
= 30328 1
+ 51 29685
+ 1 30330
spec 27853 29685 27855
+ 29685 51
+ 1 30333
+ 1290 51
+ 5 30335
= 30336 8
= 29756 30093
spec 15 29685 4558
spec 30338 51 30339
refl 30334
law 30341
subst 30337 30333 30330 30340 30342
spec 29929 51 29930
subst 30329 30334 30331 30343 30344
subst 30329 30331 30159 30332 30345
s 29889
= 1 30328
+ 29889 0
s 30349
+ 29893 0
s 30351
= 30352 193
add0 29889
law 30354
refl 30350
law 30356
subst 30353 30349 29889 30355 30357
addS 29889 0
law 30359
subst 30329 30350 30347 30358 30360
refl 30327
law 30362
subst 30348 30327 30347 30361 30363
= 29691 193
= 29690 1
* 231 1
* 19213 5
= 30368 1
+ 55 29685
+ 237 1290
= 30371 30093
refl 30370
law 30373
subst 30372 55 1 21327 30374
spec 19561 1 30068
subst 30369 30370 29889 30375 30376
= 29690 64
refl 30321
law 30379
subst 30378 193 231 28957 30380
subst 30366 30367 29889 30377 30381
refl 30322
law 30383
subst 30365 30321 29889 30382 30384
subst 30326 30347 30327 30364 30385
subst 30326 30327 30159 30346 30386
refl 30323
law 30388
subst 30325 30322 30159 30387 30389
* 1 29691
= 29692 30391
s 193
= 14285 1
+ 231 51
+ 19213 51
= 30396 1
+ 51 14742
+ 51 28912
= 30399 231
refl 30398
law 30401
subst 30400 14742 231 28941 30402
spec 19216 51 28936
subst 30397 30398 30158 30403 30404
s 231
= 1 30396
+ 231 0
s 30408
+ 19213 0
s 30410
= 30411 193
add0 231
law 30413
refl 30409
law 30415
subst 30412 30408 231 30414 30416
addS 231 0
law 30418
subst 30397 30409 30406 30417 30419
refl 30395
law 30421
subst 30407 30395 30406 30420 30422
= 14285 193
refl 30393
law 30425
subst 30424 193 231 28957 30426
subst 30394 30406 30395 30423 30427
subst 30394 30395 30158 30405 30428
* 30393 30322
refl 30430
law 30431
subst 30392 30393 30158 30429 30432
subst 29693 30323 30160 30390 30433
subst 29693 30160 29701 30320 30434
subst 29693 29701 29704 30157 30435
subst 29688 193 5 29689 30436
mp 29681 29682 30437
intro 30438
mp 29678 4558 30439
intro 30440
gen 30441
mp 196 29672 30442
intro 30443
dne 30444
intro 30445
gen 30446
mp 1298 29670 30447
intro 30448
spec 17288 1 17289
mp 1196 30450 4558
mp 14952 30451 14992
intro 30452
mp 192 15004 30453
intro 30454
gen 30455
mp 1289 30449 30456
intro 30457
imp 1276 89
all 30459
= 25145 17
imp 30461 89
all 30462
imp 30463 89
imp 30464 89
imp 1541 30465
imp 30466 89
imp 30467 89
all 30468
imp 30469 89
* 193 5
spec 1266 30471 4558
spec 30470 17 30472
imp 1549 89
all 30474
imp 30475 89
spec 30474 1 4558
imp 25152 1549
* 1326 1
+ 30479 5
= 30480 470
imp 30481 89
all 30482
imp 30483 89
imp 30484 89
imp 7233 30485
imp 30486 89
imp 30487 7242
all 30488
= 1269 499
imp 30490 89
all 30491
imp 30492 89
imp 30493 89
imp 361 30494
imp 30495 89
= 499 363
imp 30497 89
all 30498
imp 30499 89
imp 30500 89
imp 361 30501
imp 30502 89
imp 30496 30503
all 30504
all 30505
spec 1280 112 4558
spec 30506 17 30507
spec 30489 5 30508
spec 30478 1 30509
mp 1276 30510 4558
mp 370 30477 30511
intro 30512
mp 30476 4558 30513
intro 30514
gen 30515
mp 30460 30473 30516
intro 30517
dne 30518
gen 30519
gen 30520
gen 30521
mp 1287 30458 30522
intro 30523
mp 1275 4558 25275
intro 30525
dne 30526
mp 361 4558 30527
mp 1273 4558 4558
intro 30529
intro 30530
mp 1275 4558 30531
intro 30532
dne 30533
spec 267 1 4558
= 1 25288
subst 30536 1269 127 4558 25296
subst 22147 1269 363 25297 30537
mp 364 30535 30538
intro 30539
mp 269 4558 30540
intro 30541
gen 30542
mp 1272 30534 30543
intro 30544
dne 30545
mp 367 30528 30546
intro 30547
intro 30548
gen 30549
gen 30550
gen 30551
gen 30552
mp 1281 30524 30553
intro 30554
= 1255 168
imp 30556 89
all 30557
imp 30558 89
imp 30559 89
imp 1253 30560
imp 30561 89
imp 30562 89
all 30563
imp 30564 89
imp 1265 30565
all 30566
= 7 168
imp 30568 89
all 30569
imp 30570 89
+ 2099 5
= 30572 0
imp 30573 89
all 30574
imp 30575 89
imp 30576 89
imp 30571 30577
imp 30578 89
imp 30579 89
all 30580
imp 30581 89
ind 1265
+ 58 0
= 30584 0
imp 30585 89
all 30586
imp 30587 89
imp 30588 89
imp 235 30589
imp 30590 89
spec 30580 0 4558
mp 235 4558 28881
* 193 0
+ 30594 0
= 30595 0
spec 30586 0 4558
* 6 0
+ 30598 0
= 30599 1
mul0 193
law 30601
add0 30594
law 30603
subst 30600 30594 0 30602 30604
mp 30596 30597 30605
intro 30606
mp 30588 30593 30607
intro 30608
mp 30591 30592 30609
intro 30610
mp 30582 30583 30611
+ 1496 5
= 30613 256
imp 30614 89
all 30615
imp 30616 89
imp 30617 89
imp 16790 30618
imp 30619 89
imp 30620 89
all 30621
imp 30622 89
mp 1259 4558 4558
intro 30624
intro 30625
mp 1261 4558 30626
intro 30627
dne 30628
+ 18340 5
= 30630 432
imp 30631 89
all 30632
imp 30633 89
imp 30634 89
imp 4305 30635
imp 30636 89
imp 30637 89
all 30638
imp 30639 89
= 6 256
imp 30641 89
= 14007 432
imp 30643 89
all 30644
imp 30645 89
+ 1496 168
= 30647 256
imp 30648 89
all 30649
imp 30650 89
imp 30651 89
imp 30646 30652
imp 30653 89
spec 30638 6 4558
imp 28911 89
imp 30656 15839
imp 14051 30657
spec 210 6 4558
spec 30658 256 30659
mp 24573 30660 4558
mp 30642 30661 4558
mp 30646 4558 30662
+ 1254 6
= 30664 168
spec 30649 1 4558
+ 1493 168
= 30667 1
s 1255
s 25318
= 30670 193
refl 30669
law 30672
subst 30671 1255 17 4558 30673
addS 1254 5
law 30675
subst 30668 30669 168 30674 30676
mp 30665 30666 30677
intro 30678
mp 30651 30663 30679
intro 30680
mp 30654 30655 30681
intro 30682
mp 30640 4558 30683
intro 30684
+ 1496 0
= 30686 256
imp 30687 89
all 30688
imp 30689 89
imp 30690 89
imp 18205 30691
imp 30692 89
spec 30638 0 4558
spec 235 112 4558
mp 18205 4558 30695
* 256 193
+ 30697 0
= 30698 168
spec 30688 193 4558
+ 25721 0
= 30701 1
+ 1254 256
= 25566 1
+ 64 1
+ 64 168
= 30705 30706
= 1 432
= 1 168
refl 6
law 30710
subst 30709 6 256 4558 30711
refl 256
law 30713
subst 30708 256 6 30712 30714
+ 58 6
refl 30716
law 30717
subst 30707 6 256 30715 30718
subst 30704 30664 168 30677 30719
mulS 256 1
law 30721
add0 30697
law 30723
subst 30702 30697 30703 30722 30724
subst 30702 30703 168 30720 30725
mp 30699 30700 30726
intro 30727
mp 30690 30696 30728
intro 30729
mp 30693 30694 30730
intro 30731
mp 30640 4558 30732
intro 30733
mp 30642 30685 30734
intro 30735
dne 30736
mp 30640 4558 30737
intro 30738
gen 30739
mp 1258 30629 30740
intro 30741
dne 30742
intro 30743
mp 1261 4558 25457
intro 30745
dne 30746
mp 1253 30744 30747
mp 30623 4558 30748
intro 30749
gen 30750
mp 1264 4558 30751
intro 30752
dne 30753
intro 30754
gen 30755
mp 30567 30612 30756
gen 30757
mp 1267 30555 30758
intro 30759
imp 15844 1235
imp 1196 30761
all 30762
imp 30763 1239
imp 30764 89
imp 30765 89
imp 1196 30766
imp 30767 89
imp 30768 89
all 30769
imp 30770 89
imp 1247 30771
all 30772
imp 14925 1235
imp 1196 30774
all 30775
imp 30776 200
imp 30777 89
imp 30778 89
imp 1196 30779
imp 30780 89
imp 30781 89
all 30782
imp 30783 89
ind 1247
= 59 168
imp 30786 89
all 30787
imp 30788 89
imp 14925 30789
imp 1196 30790
all 30791
imp 102 89
imp 30792 30793
imp 30794 89
imp 30795 89
imp 235 30796
imp 30797 89
spec 30782 193 4558
= 231 0
imp 30800 89
all 30801
imp 30802 89
spec 181 0 4558
imp 108 1196
imp 1192 30805
all 30806
spec 125 51 4558
spec 30807 1 30808
spec 30806 0 30809
mp 1196 30810 4558
mp 14925 30811 4558
mp 30803 30804 30812
intro 30813
dne 30814
intro 30815
intro 30816
gen 30817
mp 30792 4558 30818
mp 102 30819 25127
intro 30820
mp 30795 30593 30821
intro 30822
mp 30798 30799 30823
intro 30824
mp 30784 30785 30825
= 8 432
imp 30827 89
all 30828
imp 30829 89
imp 30830 1235
imp 1196 30831
all 30832
imp 1560 89
imp 30833 30834
imp 30835 89
imp 30836 89
imp 1196 30837
imp 30838 89
imp 30839 89
all 30840
imp 30841 89
* 5 168
= 231 30843
imp 30844 89
all 30845
imp 30846 89
* 17 256
= 59 30848
imp 30849 89
all 30850
imp 30851 89
imp 15844 30852
imp 1196 30853
all 30854
= 113 30843
imp 30856 89
all 30857
imp 30858 89
imp 30859 89
imp 30855 30860
imp 30861 89
imp 30862 89
imp 30847 30863
imp 30864 89
spec 30840 30135 4558
= 231 168
imp 30867 89
all 30868
imp 30869 89
spec 1203 1 4558
spec 1202 6 30871
mp 1196 30872 4558
spec 235 5 4558
mp 30870 30873 30874
mp 30847 4558 30875
imp 30709 89
= 70 112
imp 30878 89
all 30879
imp 30880 89
= 70 148
imp 30882 89
all 30883
imp 30884 89
imp 30881 30885
spec 1216 1 4558
spec 1215 5 30887
spec 30886 168 30888
imp 1313 1361
imp 1196 30890
spec 30891 1 4558
mp 1196 30892 4558
spec 1218 17 8148
spec 209 168 8146
mp 15844 30895 4558
mp 30877 30896 4558
mp 1253 30894 30897
mp 1231 30893 30898
mp 1235 30889 30899
mp 30852 4558 30900
intro 30901
= 64 30843
spec 30850 5 4558
= 13625 30848
subst 8196 1 168 4558 8198
* 1 256
= 1254 30907
spec 66 168 4558
spec 30908 5 30909
subst 30905 168 1 30906 30910
mp 30903 30904 30911
intro 30912
mp 30852 4558 30913
intro 30914
mp 30877 30902 30915
intro 30916
dne 30917
intro 30918
intro 30919
gen 30920
mp 30855 4558 30921
= 8 30843
imp 30923 89
all 30924
imp 30925 89
spec 24363 1 24364
spec 25961 30135 30927
mp 121 30928 4558
spec 1226 1 4558
spec 1225 6 30930
mp 30870 30931 30874
mp 30926 30929 30932
mp 30859 30922 30933
intro 30934
mp 30862 30876 30935
intro 30936
mp 30865 30866 30937
intro 30938
intro 30939
mp 121 4558 4558
intro 30941
intro 30942
mp 1240 4558 30943
intro 30944
dne 30945
mp 121 30940 30946
intro 30947
mp 1238 4558 4558
intro 30949
intro 30950
mp 1240 4558 30951
intro 30952
dne 30953
mp 1238 30948 30954
intro 30955
mp 1241 4558 4558
intro 30957
intro 30958
mp 1243 4558 30959
intro 30960
dne 30961
mp 1241 30956 30962
intro 30963
mp 1243 4558 24534
intro 30965
dne 30966
mp 1196 30964 30967
intro 30968
mp 1244 30969 4558
mp 30842 4558 30970
intro 30971
gen 30972
mp 1246 4558 30973
intro 30974
dne 30975
intro 30976
gen 30977
mp 30773 30826 30978
gen 30979
mp 1249 30760 30980
intro 30981
+ 26466 1
= 30983 69
imp 30984 89
all 30985
imp 30986 89
= 25 26466
imp 30988 89
all 30989
imp 30990 89
= 113 27237
imp 30992 89
all 30993
imp 30994 89
+ 27237 1
= 30996 5
imp 30997 89
all 30998
imp 30999 89
imp 31000 121
imp 30995 31001
spec 25962 17242 25963
spec 31002 59 31003
= 5 17242
spec 25814 17242 25815
= 1 26466
refl 17242
law 31008
subst 31007 17242 5 26484 31009
mp 31005 31006 31010
mp 30991 31004 31011
= 30996 148
imp 31013 89
all 31014
imp 31015 89
imp 1196 31016
imp 16526 31017
= 147 27248
imp 31019 89
all 31020
imp 31021 89
imp 108 31022
imp 16582 31023
all 31024
+ 17379 1
= 31026 148
imp 31027 89
all 31028
imp 31029 89
imp 108 31030
imp 12551 31031
all 31032
all 31033
spec 157 5 4558
spec 31034 5 31035
spec 31025 51 31036
spec 31018 1 31037
mp 16962 31038 24567
mp 1196 31039 4558
mp 30987 31012 31040
intro 31041
gen 31042
gen 31043
mp 1227 30982 31044
intro 31045
+ 28914 1
= 31047 28912
imp 31048 89
all 31049
imp 31050 89
= 19633 18
imp 31052 89
all 31053
imp 31054 89
imp 31055 25959
all 31056
spec 166 5 4558
spec 31057 1 31058
spec 164 51 31059
= 169 28912
imp 31061 89
all 31062
imp 31063 89
= 31047 168
imp 31065 89
all 31066
imp 31067 89
+ 27381 1
= 31069 256
imp 31070 89
all 31071
imp 31072 89
= 31069 5
imp 31074 89
all 31075
imp 31076 89
imp 14051 31077
imp 31073 31078
+ 26621 1
= 31080 17
imp 31081 89
all 31082
imp 31083 89
= 31080 5
imp 31085 89
all 31086
imp 31087 89
imp 108 31088
imp 31084 31089
all 31090
spec 125 28912 4558
spec 31091 6 31092
spec 31079 14742 31093
= 28912 6
imp 28916 31077
spec 110 28912 4558
spec 31096 6 31097
subst 30709 6 19213 28929 30711
subst 28916 19213 6 31099 28913
mp 31095 31098 31100
mp 31068 31094 31101
= 7 28912
imp 31103 89
all 31104
imp 31105 89
= 273 168
imp 31107 89
all 31108
imp 31109 89
imp 186 14051
imp 31110 31111
spec 14779 193 14780
spec 31112 14742 31113
mp 173 31114 4558
= 193 14742
imp 28939 186
spec 110 193 4558
spec 31117 14742 31118
subst 28942 14742 231 28941 28955
subst 28939 231 14742 31120 28957
mp 31116 31119 31121
mp 31106 31115 31122
mp 31064 31102 31123
mp 31051 31060 31124
intro 31125
gen 31126
gen 31127
mp 1220 31046 31128
intro 31129
= 20629 714
imp 31131 89
all 31132
imp 31133 89
* 112 64
= 31135 69
spec 31132 64 4558
* 127 17374
= 31138 1
* 1205 5
* 27248 17
= 31141 13625
refl 31140
law 31143
subst 31142 1205 17 4558 31144
= 1 31141
spec 20614 1 20615
spec 27283 5 31147
subst 31146 31140 31135 31148 31144
subst 31139 31140 69 31145 31149
mp 31136 31137 31150
intro 31151
mp 31134 4558 31152
intro 31153
gen 31154
mp 1208 4558 31155
intro 31156
dne 31157
intro 31158
gen 31159
gen 31160
gen 31161
mp 1217 31130 31162
intro 31163
+ 14632 1
= 31165 69
imp 31166 89
all 31167
imp 31168 89
= 231 14632
imp 31170 89
all 31171
imp 31172 89
= 31165 5
imp 31174 89
all 31175
imp 31176 89
imp 31177 1196
imp 31173 31178
spec 30807 14632 30808
spec 31179 59 31180
= 51 14632
= 51 1
imp 31183 1196
spec 110 51 4558
spec 31184 14632 31185
= 1 14632
refl 14632
law 31188
subst 31187 14632 51 14715 31189
mp 31182 31186 31190
mp 31173 31181 31191
= 31165 148
imp 31193 89
all 31194
imp 31195 89
imp 1196 31196
imp 1423 31197
= 26015 27248
imp 31199 89
all 31200
imp 31201 89
imp 108 31202
imp 1309 31203
all 31204
spec 26030 5 26031
spec 31205 51 31206
spec 31198 1 31207
mp 1192 31208 4558
mp 1196 31209 4558
mp 31169 31192 31210
intro 31211
intro 31212
gen 31213
gen 31214
mp 1204 31164 31215
intro 31216
= 51 382
imp 31218 89
all 31219
imp 31220 89
imp 31221 89
imp 380 31222
imp 31223 89
imp 14602 31224
imp 1173 31225
all 31226
all 31227
imp 31228 14622
imp 31229 89
imp 31230 89
imp 14595 31231
imp 31232 89
imp 31233 89
all 31234
imp 31235 89
spec 1186 51 4558
= 373 14666
imp 31238 89
all 31239
imp 31240 89
+ 14671 371
= 51 31242
imp 31243 89
all 31244
imp 31245 89
imp 31246 89
imp 31241 31247
imp 31248 89
imp 14661 31249
imp 1173 31250
all 31251
all 31252
imp 31253 14684
imp 31254 89
imp 31255 89
imp 14646 31256
imp 31257 89
spec 31234 51 4558
mp 31253 4558 14792
mp 14646 31260 14760
intro 31261
mp 31255 14761 31262
intro 31263
mp 31258 31259 31264
intro 31265
mp 31236 31237 31266
intro 31267
mp 1188 31217 31268
intro 31269
mp 1068 4558 12534
spec 14779 1 14780
spec 27990 5 31272
mp 186 31273 4558
mp 204 31274 4558
mp 14765 14766 31275
intro 31276
dne 31277
intro 31278
mp 1163 31271 31279
intro 31280
intro 31281
gen 31282
gen 31283
mp 1169 31270 31284
intro 31285
imp 2410 1053
imp 132 191
imp 31288 89
imp 31287 31289
imp 31290 89
imp 31291 89
all 31292
imp 31293 89
spec 31292 1 4558
intro 4558
mp 1057 4558 31296
mp 117 4558 4558
intro 31298
dne 31299
intro 31300
mp 1058 31297 31301
intro 31302
mp 1061 31295 31303
intro 31304
mp 31294 4558 31305
intro 31306
gen 31307
mp 203 25812 31308
intro 31309
dne 31310
mp 1064 4558 31311
intro 31312
= 14724 5
imp 204 31314
imp 108 1067
imp 31316 89
imp 31315 31317
imp 31318 89
spec 1062 0 4558
= 16990 1
spec 214 1 4558
spec 213 5 31322
mp 204 31323 4558
mp 108 31324 4558
subst 31321 1 5 31325 28947
intro 31326
mp 31315 4558 31327
mp 31316 31328 12534
intro 31329
mp 31319 31320 31330
intro 31331
mp 1064 4558 31332
intro 31333
mp 200 31313 31334
intro 31335
dne 31336
gen 31337
gen 31338
mp 1066 31286 31339
intro 31340
= 0 244
imp 31342 89
all 31343
imp 31344 89
imp 31345 89
imp 242 31346
imp 31347 89
= 0 265
imp 31349 89
all 31350
imp 31351 89
imp 31352 89
imp 262 31353
imp 31354 89
= 5602 499
imp 31356 89
all 31357
imp 31358 89
imp 648 9724
all 31360
all 31361
imp 31362 685
imp 31363 89
imp 31364 89
imp 350 31365
imp 31366 89
imp 31367 89
all 31368
imp 31369 89
imp 31370 89
all 31371
imp 31372 89
imp 31373 9756
imp 31374 89
imp 31375 89
imp 644 31376
imp 31377 89
imp 31378 89
imp 9708 31379
imp 31380 89
imp 31381 89
imp 9629 31382
imp 31383 89
imp 31384 89
all 31385
imp 31386 89
imp 31387 89
all 31388
imp 31389 89
imp 31390 89
all 31391
imp 31392 89
imp 31393 89
all 31394
imp 31395 89
imp 31396 89
all 31397
imp 31398 89
imp 31359 31399
imp 31359 89
imp 31401 191
imp 31402 89
imp 31400 31403
imp 31404 89
= 0 764
imp 31406 89
all 31407
imp 31408 89
imp 31409 89
imp 762 31410
imp 31411 89
imp 31412 89
imp 31405 31413
imp 31414 89
imp 31415 89
imp 31355 31416
imp 31417 89
imp 31418 89
all 31419
imp 31420 89
imp 31421 89
all 31422
imp 31423 89
imp 255 31424
all 31425
imp 31426 89
imp 31348 31427
imp 31428 89
imp 31429 89
imp 31348 31430
imp 31431 89
imp 31432 89
all 31433
imp 31434 89
spec 1045 0 4558
* 51 0
s 31437
= 231 31438
imp 31439 89
all 31440
imp 31441 89
* 1 31438
+ 31443 0
= 0 31444
imp 31445 89
all 31446
imp 31447 89
imp 31448 89
imp 31442 31449
imp 31450 89
* 256 0
s 31452
= 169 31453
imp 31454 89
all 31455
imp 31456 89
* 1 31453
+ 31458 17
= 0 31459
imp 31460 89
all 31461
imp 31462 89
imp 31463 89
imp 31457 31464
imp 31465 89
* 756 0
s 31467
= 755 31468
imp 31469 89
all 31470
imp 31471 89
* 1 31468
+ 31473 18
= 0 31474
imp 31475 89
all 31476
imp 31477 89
imp 31478 89
imp 31472 31479
imp 31480 89
imp 31481 89
imp 3447 31482
imp 31483 89
imp 31484 89
imp 31466 31485
imp 31486 89
imp 31487 89
all 31488
imp 31489 89
imp 31490 89
all 31491
imp 31492 89
imp 255 31493
all 31494
imp 31495 89
imp 31451 31496
imp 31497 89
imp 31498 89
imp 31451 31499
imp 31500 89
spec 31433 0 4558
spec 235 31437 4558
mp 31442 4558 31503
* 0 31438
+ 31505 0
= 0 31506
spec 31446 0 4558
= 1 31506
= 31506 1
+ 0 0
= 31506 14724
= 31505 1
* 0 51
spec 49 51 4558
= 31505 48
= 31438 193
mul0 51
law 31518
refl 31438
law 31520
subst 31517 31437 0 31519 31521
refl 31505
law 31523
subst 31516 31438 51 31522 31524
subst 31513 31514 0 31515 31525
refl 31506
law 31527
subst 31512 31505 0 31526 31528
subst 31510 31511 0 16896 31529
subst 31509 31506 0 31530 31528
mp 31507 31508 31531
intro 31532
mp 31448 31504 31533
intro 31534
mp 31451 4558 31535
mp 31495 31536 28001
intro 31537
mp 31498 31536 31538
intro 31539
mp 31501 31502 31540
intro 31541
mp 31435 31436 31542
intro 31543
gen 31544
gen 31545
gen 31546
gen 31547
gen 31548
mp 1052 31341 31549
intro 31550
= 298 310
imp 31552 89
all 31553
imp 31554 89
= 304 312
imp 31556 89
all 31557
imp 31558 89
= 311 333
imp 31559 31560
= 4898 299
imp 31562 89
all 31563
imp 31564 89
imp 31565 320
imp 31566 89
imp 31561 31567
imp 31568 89
= 4907 299
imp 31570 89
all 31571
imp 31572 89
imp 31573 331
= 334 704
imp 4948 508
imp 31576 89
imp 31577 89
imp 31575 31578
imp 31579 89
imp 31580 89
all 31581
imp 31582 89
imp 31583 89
all 31584
imp 31585 89
imp 31586 89
all 31587
imp 31588 89
imp 31589 89
all 31590
imp 31591 89
imp 31559 31592
imp 31593 89
imp 31574 31594
imp 31595 89
* 697 305
s 31597
= 7 31598
imp 31599 89
all 31600
imp 31601 89
* 1 31598
+ 31603 5
= 434 31604
imp 31605 89
all 31606
imp 31607 89
imp 31608 89
imp 31602 31609
imp 31610 89
imp 31611 718
imp 31612 89
imp 31613 89
imp 4999 31614
imp 31615 89
imp 31616 89
imp 644 31617
imp 31618 89
imp 31619 89
imp 31596 31620
imp 31621 89
imp 31622 89
imp 31569 31623
imp 31624 89
imp 31625 89
all 31626
imp 31627 89
imp 31628 89
all 31629
imp 31630 89
imp 31631 89
all 31632
imp 31633 89
imp 31634 89
all 31635
imp 31636 89
imp 31637 89
all 31638
imp 31639 89
imp 31555 31640
imp 31555 89
imp 31642 191
imp 31643 89
imp 31641 31644
imp 31645 89
imp 31646 772
imp 31647 89
imp 31648 89
imp 272 31649
imp 31650 89
imp 31651 89
all 31652
imp 31653 89
imp 31654 89
all 31655
imp 31656 89
imp 5586 31657
all 31658
imp 31659 89
imp 5582 31660
imp 31661 89
imp 31662 89
imp 251 31663
imp 31664 89
imp 31665 89
all 31666
imp 31667 89
imp 31668 89
all 31669
imp 31670 89
imp 31671 31413
imp 31672 89
imp 31673 89
imp 31355 31674
imp 31675 89
imp 31676 89
all 31677
imp 31678 89
imp 31679 89
all 31680
imp 31681 89
imp 255 31682
all 31683
imp 31684 89
imp 31348 31685
imp 31686 89
imp 31687 89
imp 31348 31688
imp 31689 89
imp 31690 89
all 31691
imp 31692 89
spec 820 0 4558
imp 4045 31482
imp 31695 89
imp 31696 89
imp 31466 31697
imp 31698 89
imp 31699 89
all 31700
imp 31701 89
imp 31702 89
all 31703
imp 31704 89
imp 255 31705
all 31706
imp 31707 89
imp 31451 31708
imp 31709 89
imp 31710 89
imp 31451 31711
imp 31712 89
spec 31691 0 4558
mp 31707 31536 28001
intro 31715
mp 31710 31536 31716
intro 31717
mp 31713 31714 31718
intro 31719
mp 31693 31694 31720
intro 31721
gen 31722
gen 31723
gen 31724
gen 31725
gen 31726
mp 827 31551 31727
intro 31728
imp 97 235
spec 175 0 4558
spec 31730 1 31731
mp 97 31732 14958
gen 31733
mp 236 31729 31734
intro 31735
imp 117 89
= 221 220
* 112 193
= 220 31739
imp 31740 15885
imp 2410 31741
= 31739 221
= 112 5
imp 31743 31744
imp 25959 31745
all 31746
spec 226 5 4558
spec 31747 17 31748
spec 31742 1 31749
imp 30834 1313
spec 206 17 4558
spec 31751 5 31752
mp 31737 31753 4558
mp 1056 31750 31754
* 112 6
= 1 31756
refl 220
law 31758
subst 31757 220 221 4558 31759
mp 31738 31755 31760
subst 14301 5 17 31761 14303
mp 37 4558 31762
intro 31763
= 31739 220
imp 31765 15883
imp 132 31766
* 127 193
= 31768 221
= 127 5
imp 31769 31770
imp 24360 31771
all 31772
spec 226 17 4558
spec 31773 5 31774
spec 31767 1 31775
mp 117 31776 4558
mp 222 31777 4558
mp 37 4558 31778
intro 31779
mp 31737 31764 31780
intro 31781
dne 31782
intro 31783
gen 31784
gen 31785
gen 31786
mp 230 31736 31787
intro 31788
= 30135 0
= 127 128
= 1 17069
refl 17000
law 31793
subst 31792 17000 112 27388 31794
subst 31791 0 1 14992 31795
subst 17365 113 17 4558 31796
intro 31797
= 30705 0
= 20882 0
imp 31800 191
spec 218 64 4558
spec 31801 1 31802
+ 17374 5
= 31804 1
= 1 30843
mulS 1 5
law 31807
refl 30135
law 31809
subst 31806 30135 30705 31808 31810
subst 31805 30135 0 4558 31811
mp 31799 31803 31812
mp 191 31798 31813
intro 31814
+ 31756 30135
+ 31756 0
= 31816 31817
+ 1 30843
= 31819 14724
= 30843 0
imp 31820 31821
+ 1 30848
= 31823 13
= 30848 5
imp 31824 31825
all 31826
spec 46 30135 4558
spec 31827 0 31828
spec 31822 31756 31829
* 127 168
+ 31831 30843
= 31832 1
* 113 6
* 19632 168
= 31835 1
* 17 6
* 112 168
= 31838 1
+ 31831 0
= 1 31840
add0 31756
law 31842
refl 31817
law 31844
subst 31841 31817 31756 31843 31845
= 1 31831
refl 31756
law 31848
subst 31847 31756 31837 4558 31849
subst 31839 31756 31817 31846 31850
* 1 168
= 31835 31852
refl 31834
law 31854
subst 31853 113 17 4558 31855
subst 31836 31837 31817 31851 31856
+ 14662 112
+ 64 31858
+ 1 31859
= 1 31835
* 24370 19213
+ 5 127
* 31863 28896
= 31864 1
+ 1 64
+ 31866 31858
+ 29169 1
+ 5 20882
= 31868 31869
spec 22 64 26413
spec 31870 31858 31871
* 1 19213
* 112 19213
+ 31873 31874
* 5 28896
* 127 28896
+ 31876 31877
= 31878 1
+ 31866 31874
+ 29169 31877
= 31881 31868
= 31877 1
+ 112 14662
spec 26839 14662 26840
+ 27237 148
* 127 51
+ 31887 146
= 31888 1
+ 112 148
+ 127 146
= 31891 128
refl 31890
law 31893
subst 31892 148 14662 27758 31894
= 31888 29479
spec 53 112 4558
refl 31886
law 31898
subst 31896 27237 112 31897 31899
subst 31889 31890 31884 31895 31900
* 127 231
+ 31887 20629
= 31902 31903
spec 29247 51 29248
spec 31904 5 31905
subst 31883 31886 31884 31901 31906
subst 31883 31884 31858 31885 31907
refl 31880
law 31909
subst 31882 31874 31858 31908 31910
+ 1 31877
= 31878 31912
= 31876 1
+ 52 64
+ 17242 17374
+ 1 17374
= 31916 31917
refl 31915
law 31919
subst 31918 52 1 17245 31920
spec 26526 5 26527
subst 31914 31915 31866 31921 31922
refl 31875
law 31924
subst 31913 31873 31866 31923 31925
subst 31879 31880 31867 31911 31926
* 31863 1
+ 59 20629
= 31928 31929
spec 79 112 26537
spec 31930 19213 31931
subst 31865 31875 31867 31927 31932
subst 31865 31867 31860 31872 31933
* 24370 6
* 31863 168
= 31936 31928
refl 31935
law 31938
subst 31937 6 19213 28929 31939
spec 26839 1 26840
subst 31853 113 24370 31941 31855
subst 31836 31935 31862 31940 31942
subst 31836 31862 31860 31934 31943
subst 31861 31834 31860 31944 31855
+ 31858 31866
+ 13845 127
+ 31947 29169
= 31948 1
+ 64 112
+ 1 31950
+ 14662 31951
+ 17374 127
+ 5 31953
+ 13845 31954
= 31955 1
+ 14662 31950
+ 1 31957
+ 13845 31953
+ 5 31959
= 31960 8
+ 13845 20882
+ 17374 28357
= 31962 31963
spec 29371 64 29372
spec 31964 112 31965
refl 31958
law 31967
subst 31961 31957 31859 31966 31968
spec 29371 1 29372
spec 28359 31950 31970
subst 31956 31958 31860 31969 31971
+ 112 31866
+ 14662 31973
+ 127 29169
+ 13845 31975
= 31976 28357
= 31975 1
+ 112 64
+ 1 31979
+ 127 17374
+ 5 31981
= 31982 8
spec 26839 64 26840
refl 31980
law 31985
subst 31983 31979 31950 31984 31986
spec 26860 64 26861
subst 31978 31980 31951 31987 31988
refl 31974
law 31990
subst 31977 31973 31951 31989 31991
+ 31947 1
+ 13845 128
= 31993 31994
+ 2746 5
+ 31996 1
= 31997 29367
all 31998
spec 23 14662 4558
spec 31999 112 32000
spec 31995 31866 32001
subst 31949 31974 31952 31992 32002
subst 31949 31952 31860 31972 32003
+ 31858 30135
+ 31947 30843
= 32006 31993
= 30843 1
= 30843 59
subst 32009 6 19213 28929 31810
subst 32008 31873 31866 31923 32010
refl 32005
law 32012
subst 32007 30135 31866 32011 32013
= 31832 31819
= 31831 1
= 31831 20629
subst 32017 6 19213 28929 31849
subst 32016 31874 31858 31908 32018
refl 31816
law 32020
subst 32015 31756 31858 32019 32021
subst 31833 32005 31946 32014 32022
subst 31833 31946 31860 32004 32023
subst 31833 31860 31834 31945 32024
subst 31833 31834 31817 31857 32025
mp 31818 31830 32026
mp 31790 31815 32027
mp 15883 4558 32028
intro 32029
gen 32030
mp 116 4558 32031
intro 32032
dne 32033
intro 32034
intro 32035
gen 32036
gen 32037
gen 32038
mp 227 31789 32039
intro 32040
+ 5 193
= 32042 0
= 193 0
imp 32043 32044
imp 217 32045
all 32046
= 14724 0
imp 32048 1067
ind 217
mp 32049 32050 12534
= 9 0
nz 8
law 32053
= 754 1
+ 17 6
= 1 32056
addS 5 1
law 32058
refl 32042
law 32060
subst 32057 32042 9 32059 32061
subst 32055 32042 0 4558 32062
mp 32052 32054 32063
intro 32064
dne 32065
intro 32066
intro 32067
gen 32068
mp 32047 32051 32069
gen 32070
mp 219 32041 32071
intro 32072
spec 14266 1 14267
mp 108 32074 4558
mp 187 32075 4558
mp 186 31273 32076
mp 204 32077 4558
mp 14765 14766 32078
intro 32079
dne 32080
intro 32081
intro 32082
gen 32083
gen 32084
mp 215 32073 32085
intro 32086
spec 2403 1 4558
= 15985 1
= 1 133
refl 135
law 32091
subst 32090 135 17 4558 32092
subst 15906 17 135 32093 15908
= 15985 128
+ 51 24370
+ 112 193
+ 127 6
= 1 32098
= 32098 1
+ 112 231
+ 127 19213
= 32102 1
+ 51 113
+ 51 19632
= 32105 231
refl 32104
law 32107
subst 32106 113 24370 31941 32108
+ 127 231
+ 51 128
= 32110 32111
spec 26851 51 26852
spec 32112 1 32113
subst 32103 32104 32096 32109 32114
= 32098 128
refl 32097
law 32117
subst 32116 193 231 28957 32118
subst 32100 32101 32096 32115 32119
subst 32099 32097 32096 32120 32118
+ 27192 1
+ 26599 5
= 32123 1
+ 26599 1
= 32125 32111
spec 19217 112 19218
spec 32126 1 32127
subst 32124 32104 32096 32109 32128
= 15985 13
refl 273
law 32131
subst 32130 256 27192 27398 32132
subst 32089 32122 32096 32129 32133
subst 32089 32096 32097 32121 32134
subst 32095 193 5 29689 32135
subst 32089 135 17 32094 32136
mp 2368 32088 32137
intro 32138
mp 2405 4558 32139
intro 32140
gen 32141
mp 196 15005 32142
intro 32143
dne 32144
mp 2371 4558 32145
intro 32146
= 112 113
= 1 17000
refl 16992
law 32150
subst 32149 16992 17 29317 32151
subst 32148 0 1 14992 32152
subst 15887 25 5 4558 32153
mp 37 4558 32154
intro 32155
dne 32156
mp 2371 4558 32157
intro 32158
mp 192 32147 32159
intro 32160
dne 32161
mp 2371 4558 32162
intro 32163
gen 32164
mp 107 4558 32165
intro 32166
dne 32167
intro 32168
intro 32169
gen 32170
gen 32171
mp 211 32087 32172
intro 32173
imp 2010 15785
all 32175
imp 206 32176
all 32177
imp 97 89
imp 32179 14925
all 32180
ind 206
mp 97 4558 14958
intro 32183
dne 32184
intro 32185
gen 32186
mp 32181 32182 32187
spec 175 1 4558
spec 174 17 32189
spec 31751 1 4558
= 433 6
imp 32192 89
all 32193
imp 32194 89
imp 1560 32195
spec 175 17 4558
spec 32196 1 32197
mp 121 32198 4558
subst 8077 193 5 29689 32199
mp 2371 4558 32200
intro 32201
mp 1239 32191 32202
mp 1231 32190 32203
subst 30830 193 5 29689 32204
mp 14813 4558 32205
intro 32206
gen 32207
mp 196 15005 32208
intro 32209
dne 32210
mp 15785 4558 32211
intro 32212
spec 97 6 4558
subst 15844 0 1 14992 32214
mp 15785 4558 32215
intro 32216
mp 192 32213 32217
intro 32218
dne 32219
intro 32220
gen 32221
intro 32222
gen 32223
mp 32178 32188 32224
mp 207 32174 32225
intro 32226
imp 32044 89
= 6 193
imp 32229 89
all 32230
imp 32231 89
imp 32228 32232
imp 198 32233
all 32234
imp 1067 89
= 0 193
imp 32237 89
all 32238
imp 32239 89
imp 32236 32240
ind 198
mp 1067 4558 12533
intro 32243
dne 32244
intro 32245
mp 32241 32242 32246
= 193 193
spec 32230 1 4558
refl 193
law 32250
mp 32248 32249 32251
intro 32252
intro 32253
intro 32254
gen 32255
mp 32235 32247 32256
mp 199 32227 32257
intro 32258
spec 110 1 4558
spec 109 5 32260
subst 14301 5 1 4558 14303
mp 8196 32261 32262
mp 204 31274 32263
mp 14765 14766 32264
intro 32265
intro 32266
gen 32267
gen 32268
mp 190 32259 32269
intro 32270
nz 1
law 32272
= 32042 16990
+ 1 6
= 32275 14724
= 6 0
imp 32276 32277
+ 1 168
= 32279 13
= 168 5
imp 32280 32281
all 32282
spec 46 193 4558
spec 32283 0 32284
spec 32278 5 32285
= 32056 1
= 1 16992
refl 16990
law 32289
subst 32288 16990 5 17237 32290
subst 28895 5 16990 32291 4558
+ 17 19213
= 32293 1
+ 17 231
= 32295 28905
spec 26694 51 26695
spec 32296 1 32297
subst 32294 19215 28892 28903 32298
= 32056 25
subst 32300 193 231 28957 32061
subst 32287 27852 28892 32299 32301
subst 32287 28892 7 28934 32302
subst 32287 7 16990 32292 32303
mp 32274 32286 32304
mp 32044 32273 32305
mp 89 4558 32306
intro 32307
gen 32308
mp 179 4558 32309
intro 32310
dne 32311
intro 32312
gen 32313
mp 182 32271 32314
intro 32315
spec 31108 1 4558
+ 256 5
= 32318 193
= 1 135
refl 25
law 32321
subst 32320 25 5 4558 32322
subst 14301 5 25 32323 14303
= 32318 1
+ 51 42
s 25
= 1 7960
= 7960 1
+ 42 51
+ 5 112
+ 32331 51
= 32332 1
+ 1 28896
spec 27853 17 27855
+ 1 28914
+ 5 27381
= 32337 8
refl 32336
law 32339
subst 32338 28914 28896 29312 32340
+ 32331 1
= 32342 26692
spec 22 17 26413
spec 32343 51 32344
subst 32333 32336 32334 32341 32345
subst 32333 32334 32326 32335 32346
s 42
= 1 32332
+ 42 0
s 32350
+ 32331 0
s 32352
= 32353 193
add0 42
law 32355
refl 32351
law 32357
subst 32354 32350 42 32356 32358
addS 42 0
law 32360
subst 32333 32351 32348 32359 32361
refl 32330
law 32363
subst 32349 32330 32348 32362 32364
= 7960 193
spec 24371 1 24372
refl 32327
law 32368
subst 32366 25 42 32367 32369
subst 32329 32348 32330 32365 32370
subst 32329 32330 32326 32347 32371
subst 32328 32327 32326 32372 32369
+ 27192 5
= 32374 1
+ 51 135
= 32376 231
refl 28905
law 32378
subst 32377 25 42 32367 32379
= 32122 32104
spec 19217 17 19218
spec 32381 1 32382
subst 32375 28905 32326 32380 32383
= 32318 13
refl 169
law 32386
subst 32385 168 28896 29327 32387
subst 32325 28904 32326 32384 32388
subst 32325 32326 32327 32373 32389
subst 32319 25 5 32324 32390
mp 170 32317 32391
intro 32392
mp 31110 4558 32393
intro 32394
gen 32395
mp 107 4558 32396
intro 32397
dne 32398
intro 32399
gen 32400
gen 32401
mp 176 32316 32402
intro 32403
spec 130 1 4558
+ 113 5
= 32406 18
= 19633 113
= 19632 112
imp 32408 32409
= 24066 8
= 9608 5
imp 32411 32412
all 32413
spec 40 113 4558
spec 32414 17 32415
spec 32410 5 32416
+ 19632 17
= 32418 1
+ 1 32331
+ 133 5
= 1 32421
= 32421 1
+ 17 127
+ 32424 5
= 32425 1
+ 5 24370
spec 32 112 26710
+ 17 19632
= 32429 25
refl 26692
law 32431
subst 32430 113 24370 31941 32432
+ 32424 1
+ 17 128
= 32434 32435
spec 26372 112 26373
spec 32436 1 32437
subst 32426 26692 32427 32433 32438
subst 32426 32427 32420 32428 32439
= 32421 13
spec 26839 5 26840
refl 159
law 32443
subst 32441 135 32331 32442 32444
subst 32423 32342 32420 32440 32445
subst 32422 159 32420 32446 32444
+ 24370 5
+ 31863 17
= 32449 1
+ 1 135
+ 5 133
= 32452 8
refl 32451
law 32454
subst 32453 135 32331 32442 32455
+ 31863 1
= 32457 26859
spec 22 112 26413
spec 32458 5 32459
subst 32450 32451 32420 32456 32460
= 32418 42
refl 32406
law 32463
subst 32462 113 24370 31941 32464
subst 32419 32448 32420 32461 32465
subst 32419 32420 159 32447 32466
subst 32419 159 18 4558 32467
mp 32407 32417 32468
mp 114 32405 32469
intro 32470
mp 132 4558 32471
intro 32472
gen 32473
mp 162 4558 32474
intro 32475
dne 32476
intro 32477
gen 32478
gen 32479
gen 32480
mp 167 32404 32481
intro 32482
+ 20618 1
= 32484 146
imp 32485 89
all 32486
imp 32487 89
+ 20620 1
= 32489 20618
imp 32490 89
all 32491
imp 32492 89
+ 14662 20629
+ 20618 32494
= 32495 146
spec 32491 32494 4558
+ 13845 64
+ 20620 32498
= 32499 17406
= 1 26270
refl 1405
law 32502
subst 32501 1405 127 4558 32503
subst 22110 127 1405 32504 22222
* 26270 5
+ 13845 32506
+ 20620 32507
* 26270 1
= 32508 32509
= 1 19632
refl 113
law 32512
subst 32511 113 17 4558 32513
subst 15906 17 113 32514 15908
= 32508 1
+ 14662 2746
+ 20658 32517
+ 64 32518
* 1405 113
* 26270 19632
= 1 32521
= 32521 1
+ 5 263
* 32524 24370
+ 17 470
* 32526 31863
= 32527 1
+ 64 14662
+ 20658 2746
+ 32529 32530
+ 17374 13845
+ 13548 13749
+ 32532 32533
= 32534 1
+ 14662 32530
+ 64 32536
+ 13845 32533
+ 17374 32538
= 32539 20882
+ 13845 26344
+ 13548 28357
= 32541 32542
spec 29371 20658 29372
spec 32543 2746 32544
refl 32537
law 32546
subst 32540 32536 32518 32545 32547
+ 32532 1
= 32549 31963
spec 21790 14662 21791
spec 32550 32530 32551
subst 32535 32537 32519 32548 32552
* 5 24370
* 263 24370
+ 32554 32555
* 17 31863
* 470 31863
+ 32557 32558
= 32559 1
+ 32529 32555
+ 32532 32558
= 32562 32549
= 32558 1
+ 20666 20618
+ 18058 20620
= 32566 1
+ 20658 20618
+ 13548 20620
= 32569 26344
refl 32568
law 32571
subst 32570 20618 2746 20623 32572
+ 1 20620
= 32566 32574
refl 32565
law 32576
subst 32575 20666 20658 20671 32577
subst 32567 32568 32530 32573 32578
* 470 8
+ 18058 17357
= 32580 32581
spec 20746 1 20747
spec 32582 112 32583
subst 32564 32565 32530 32579 32584
refl 32561
law 32586
subst 32563 32555 32530 32585 32587
+ 1 32558
= 32559 32589
= 32557 1
+ 59 14662
+ 69 13845
= 32593 29191
refl 32592
law 32595
subst 32594 59 64 20894 32596
spec 72 112 21311
subst 32591 32592 32529 32597 32598
refl 32556
law 32600
subst 32590 32554 32529 32599 32601
subst 32560 32561 32531 32588 32602
* 32526 1
+ 70 17357
= 32604 32605
spec 20928 263 20929
spec 32606 24370 32607
subst 32528 32556 32531 32603 32608
subst 32528 32531 32519 32553 32609
* 32524 113
* 32526 19632
= 32612 32604
refl 32611
law 32614
subst 32613 113 24370 31941 32615
* 1 19632
= 32521 32617
spec 19318 5 19319
refl 32520
law 32620
subst 32618 1405 32524 32619 32621
subst 32523 32611 32525 32616 32622
subst 32523 32525 32519 32610 32623
subst 32522 32520 32519 32624 32621
+ 20658 14662
+ 64 32626
+ 2746 32627
+ 13548 13845
+ 17374 32629
+ 13749 32630
= 32631 1
+ 2746 32626
+ 64 32633
+ 13749 32629
+ 17374 32635
= 32636 20882
= 32635 1
+ 2746 14662
+ 20658 32639
+ 13749 13845
+ 13548 32641
= 32642 26344
+ 13749 1
+ 1 13749
= 32644 32645
spec 15 2746 4558
spec 32646 14662 32647
refl 32640
law 32649
subst 32643 32639 32517 32648 32650
+ 13749 26344
+ 13548 32644
= 32652 32653
+ 13783 8
+ 13783 1
+ 5 32656
= 32655 32657
all 32658
spec 34 2746 4558
spec 32659 20658 32660
spec 32654 14662 32661
subst 32638 32640 32518 32651 32662
refl 32634
law 32664
subst 32637 32633 32518 32663 32665
+ 13749 20882
+ 17374 32644
= 32667 32668
spec 32659 64 32660
spec 32669 32626 32670
subst 32632 32634 32519 32666 32671
* 1405 1
+ 14662 32673
+ 2746 32674
+ 13749 32507
= 32676 32644
= 32507 1
+ 64 20658
+ 14662 32679
+ 17374 13548
+ 13845 32681
= 32682 1
+ 14662 20658
+ 64 32684
+ 13845 13548
+ 17374 32686
= 32687 20882
spec 29192 20658 29193
refl 32685
law 32690
subst 32688 32684 32626 32689 32691
spec 31964 20658 31965
subst 32683 32685 32627 32692 32693
= 32507 28357
= 32506 1
* 32524 1
* 32526 5
= 32698 1
+ 59 20666
+ 69 18058
= 32701 1
+ 64 20666
+ 17374 18058
= 32704 20882
refl 32703
law 32706
subst 32705 20666 20658 20671 32707
= 32701 21325
refl 32700
law 32710
subst 32709 59 64 20894 32711
subst 32702 32703 32679 32708 32712
spec 32606 1 32607
subst 32699 32700 32679 32713 32714
= 32506 64
refl 32673
law 32717
subst 32716 1405 32524 32619 32718
subst 32696 32697 32679 32715 32719
refl 32674
law 32721
subst 32695 32673 32679 32720 32722
subst 32678 32680 32627 32694 32723
refl 32675
law 32725
subst 32677 32674 32627 32724 32726
+ 1 32507
= 32508 32728
+ 20618 32674
refl 32730
law 32731
subst 32729 20618 2746 20623 32732
subst 32516 32675 32628 32727 32733
subst 32516 32628 32519 32672 32734
subst 32516 32519 32520 32625 32735
subst 32510 113 17 32515 32736
subst 32500 1405 127 32505 32737
mp 32496 32497 32738
intro 32739
mp 32493 4558 32740
intro 32741
gen 32742
mp 116 4558 32743
intro 32744
dne 32745
mp 32488 4558 32746
intro 32747
gen 32748
mp 131 4558 32749
intro 32750
dne 32751
intro 32752
intro 32753
gen 32754
gen 32755
gen 32756
gen 32757
mp 158 32483 32758
intro 32759
+ 1740 1
= 32761 133
imp 32762 89
all 32763
imp 32764 89
+ 12346 1
= 32766 1740
imp 32767 89
all 32768
imp 32769 89
+ 1740 8
= 32771 133
spec 32768 8 4558
+ 12346 18
= 32774 24370
+ 26270 1
= 32774 32776
= 32774 1
+ 112 263
+ 5 32779
+ 1 32780
+ 1405 113
+ 26270 19632
= 1 32783
= 32783 1
+ 32524 24370
+ 32526 31863
= 32787 1
+ 1 32779
+ 5 32789
spec 32 32779 26710
+ 263 24370
+ 5 32792
+ 470 31863
+ 17 32794
= 32795 25
= 32794 1
+ 1 1740
+ 5 12346
= 32799 8
spec 19318 112 19319
refl 32798
law 32802
subst 32800 1740 32779 32801 32803
+ 470 8
+ 5 1809
= 32805 32806
spec 19179 1 19180
spec 32807 112 32808
subst 32797 32798 32789 32804 32809
refl 32793
law 32811
subst 32796 32792 32789 32810 32812
+ 32526 1
+ 17 1809
= 32814 32815
spec 26372 263 26373
spec 32816 24370 32817
subst 32788 32793 32790 32813 32818
subst 32788 32790 32781 32791 32819
+ 32524 113
+ 32526 19632
= 32822 32814
refl 32821
law 32824
subst 32823 113 24370 31941 32825
+ 1 19632
= 32783 32827
refl 32782
law 32829
subst 32828 1405 32524 32619 32830
subst 32785 32821 32786 32826 32831
subst 32785 32786 32781 32820 32832
subst 32784 32782 32781 32833 32830
+ 32779 13
+ 127 470
+ 32836 26422
= 32837 1
+ 1 32524
+ 112 32839
+ 5 32526
+ 127 32841
= 32842 1
+ 112 32524
+ 1 32844
+ 127 32526
+ 5 32846
= 32847 8
+ 127 25
= 32849 32435
spec 26851 5 26852
spec 32850 263 32851
refl 32845
law 32853
subst 32848 32844 32780 32852 32854
spec 26860 32524 26861
subst 32843 32845 32781 32855 32856
+ 263 13
+ 112 32858
+ 470 26422
+ 127 32860
= 32861 128
= 32860 1
+ 1 1405
+ 5 26270
= 32865 8
refl 32864
law 32867
subst 32866 1405 32524 32619 32868
spec 32807 5 32808
subst 32863 32864 32839 32869 32870
refl 32859
law 32872
subst 32862 32858 32839 32871 32873
+ 32836 1
+ 127 1809
= 32875 32876
+ 1405 1
= 32878 26848
all 32879
spec 23 112 4558
spec 32880 263 32881
spec 32877 13 32882
subst 32838 32859 32840 32874 32883
subst 32838 32840 32781 32857 32884
+ 32779 8
+ 32836 18
= 32887 32875
refl 32886
law 32889
subst 32888 8 13 26652 32890
+ 1 18
= 32774 32892
refl 32771
law 32894
subst 32893 1740 32779 32801 32895
subst 32778 32886 32835 32891 32896
subst 32778 32835 32781 32885 32897
subst 32778 32781 32782 32834 32898
subst 32777 113 17 32515 32899
subst 32775 1405 127 32505 32900
mp 32772 32773 32901
intro 32902
mp 32770 4558 32903
intro 32904
gen 32905
mp 116 4558 32906
intro 32907
dne 32908
mp 32765 4558 32909
intro 32910
gen 32911
mp 131 4558 32912
intro 32913
dne 32914
intro 32915
intro 32916
gen 32917
gen 32918
gen 32919
gen 32920
mp 145 32760 32921
intro 32922
= 19634 17
spec 12549 8 4558
+ 263 18
= 32926 1
= 32926 13
= 1 9608
subst 32929 19632 112 4558 24194
subst 15324 112 19632 32930 15326
+ 1 31863
+ 9608 5
= 1 32933
= 32933 1
+ 24367 5
= 32936 1
+ 5 22200
spec 32 127 26710
+ 17 1405
= 32940 25
spec 21770 1 21771
refl 26859
law 32943
subst 32941 128 22200 32942 32944
+ 24367 1
+ 17 12547
= 32946 32947
spec 26372 127 26373
spec 32948 1 32949
subst 32937 26859 32938 32945 32950
subst 32937 32938 32932 32939 32951
= 32933 13
spec 21770 5 21771
refl 19633
law 32955
subst 32953 19632 31863 32954 32956
subst 32935 32457 32932 32952 32957
subst 32934 19633 32932 32958 32956
+ 127 13
+ 263 26422
= 32961 1
+ 5 9608
= 32963 8
refl 32827
law 32965
subst 32964 19632 31863 32954 32966
all 32807
spec 34 127 4558
spec 32968 1 32969
spec 26850 5 32970
subst 32962 32827 32932 32967 32971
= 32926 12547
refl 19634
law 32974
subst 32973 8 13 26652 32975
subst 32927 32960 32932 32972 32976
subst 32927 32932 19633 32959 32977
subst 32928 19632 112 32931 32978
subst 32927 113 17 32515 32979
mp 32924 32925 32980
intro 32981
mp 12551 4558 32982
intro 32983
gen 32984
mp 116 4558 32985
intro 32986
dne 32987
mp 25959 4558 32988
intro 32989
gen 32990
mp 116 4558 32991
intro 32992
dne 32993
intro 32994
intro 32995
gen 32996
gen 32997
gen 32998
mp 126 32923 32999
intro 33000
spec 106 0 4558
= 16992 1
subst 33003 5 1 4558 17237
mp 31321 33002 33004
intro 33005
intro 33006
gen 33007
gen 33008
mp 111 33001 33009
intro 33010
= 14742 193
spec 100 51 4558
= 1 6
subst 33014 193 231 28957 32251
subst 28943 231 193 33015 28941
mp 33012 33013 33016
intro 33017
gen 33018
mp 103 33011 33019
intro 33020
spec 95 1 4558
spec 3 1 4558
mp 3 33022 33023
intro 33024
gen 33025
mp 98 33021 33026
intro 33027
= 14724 1
spec 90 0 4558
mp 33029 33030 28947
intro 33031
gen 33032
mp 93 33028 33033
intro 33034
* 69 193
* 17 221
= 33036 33037
imp 84 33038
all 33039
* 1 0
* 5 33041
= 1137 33042
ind 84
* 69 0
= 33045 1
* 5 0
* 17 0
= 33048 70
= 1 33047
mul0 1
law 33051
refl 33041
law 33053
subst 33050 33041 0 33052 33054
refl 33047
law 33056
subst 33049 0 33041 33055 33057
= 1 33048
mul0 5
law 33060
subst 33059 33047 0 33061 33057
subst 14952 33047 33042 33058 33062
mul0 59
law 33064
subst 33046 0 33042 33063 33065
mp 33043 33044 33066
* 714 6
= 33068 1
+ 82 69
+ 715 714
= 33071 1
+ 83 69
+ 29612 714
= 33074 1
+ 59 5
* 17 33076
+ 69 17
* 112 33078
= 33079 1205
= 1 31837
mulS 5 1
law 33082
refl 221
law 33084
subst 33081 221 33076 33083 33085
refl 33077
law 33087
subst 33080 33076 221 33086 33088
= 1 33079
+ 69 1
* 112 33091
+ 29612 1205
= 33092 33093
spec 27251 59 27252
spec 33094 5 33095
subst 33090 33077 33073 33096 33088
subst 33075 33077 33037 33089 33097
= 33071 28701
refl 33070
law 33100
subst 33099 82 83 4558 33101
subst 33072 33073 33037 33098 33102
mulS 69 1
law 33104
subst 33069 33070 33037 33103 33105
intro 33106
gen 33107
mp 33040 33067 33108
gen 33109
gen 33110
mp 87 33035 33111
intro 33112
* 2782 5
= 33114 1
* 1 18
* 5 2782
= 33117 1
+ 13625 64
+ 14662 17374
= 33120 1
+ 70 64
+ 148 17374
+ 148 1
= 33123 33124
spec 66 1 4558
spec 65 5 33126
refl 33122
law 33128
subst 33125 64 59 33127 33129
= 33120 31917
spec 65 17 33126
refl 33119
law 33133
subst 33131 13625 70 33132 33134
subst 33121 33122 77 33130 33135
* 5 113
+ 14662 59
= 33137 33138
spec 73 17 26512
spec 33139 5 33140
subst 33118 33119 77 33136 33141
* 2782 1
* 1 2782
= 33143 33144
spec 66 18 4558
spec 33145 1 33146
subst 33115 33116 77 33142 33147
gen 33148
gen 33149
gen 33150
mp 81 33113 33151
intro 33152
* 17 32042
+ 69 220
= 33154 33155
imp 72 33156
all 33157
* 5 14724
+ 59 33047
= 33159 33160
ind 72
* 17 16990
= 33163 1
= 69 1
+ 59 0
+ 69 0
= 33167 33091
refl 33166
law 33169
subst 33168 0 33047 33062 33170
= 1 33167
add0 59
law 33173
subst 33172 33166 59 33174 33170
subst 33165 33166 33160 33171 33175
= 33163 70
refl 33159
law 33178
subst 33177 14724 1 28947 33179
subst 33164 59 33160 33176 33180
mp 33161 33162 33181
* 112 32056
= 33183 1
* 17 9
* 112 754
= 33186 1
+ 68 17
* 112 18
+ 33189 112
= 33190 1
+ 71 17
+ 714 148
+ 33193 112
= 33194 1
+ 70 17
+ 69 33196
+ 148 112
+ 714 33198
+ 714 1
= 33199 33200
mulS 17 1
law 33202
subst 31757 220 33196 33203 31759
refl 33197
law 33205
subst 33201 33196 220 33204 33206
+ 33193 1
+ 714 33124
= 33208 33209
+ 13411 5
+ 33211 1
+ 13411 8
= 33212 33213
all 33214
spec 23 69 4558
spec 33215 70 33216
spec 33210 17 33217
subst 33195 33197 33155 33207 33218
= 33190 24370
refl 33188
law 33221
subst 33220 68 71 4558 33222
subst 33191 33192 33155 33219 33223
mulS 17 8
law 33225
subst 33187 33188 33155 33224 33226
= 33183 1205
refl 33154
law 33229
subst 33228 32042 9 32059 33230
subst 33184 33185 33155 33227 33231
intro 33232
gen 33233
mp 33158 33182 33234
gen 33235
gen 33236
mp 75 33153 33237
intro 33238
= 221 30471
imp 65 33240
all 33241
= 33041 48
ind 65
= 33047 1
* 0 5
= 1 33246
spec 49 1 4558
refl 48
law 33249
subst 33247 48 0 33248 33250
subst 33245 0 48 33251 33052
mp 33243 33244 33252
= 31837 1
= 33078 1
+ 64 5
= 1 23754
spec 62 1 4558
spec 61 5 33258
refl 30471
law 33260
subst 33257 30471 33256 33259 33261
= 33078 42
refl 33076
law 33264
subst 33263 59 64 4558 33265
subst 33255 33256 30471 33262 33266
subst 33254 33076 30471 33267 33083
intro 33268
gen 33269
mp 33242 33253 33270
gen 33271
mp 67 33239 33272
intro 33273
* 6 193
+ 221 193
= 33275 33276
imp 61 33277
all 33278
+ 33041 0
= 30594 33280
ind 61
= 30598 1
+ 33047 0
= 1 33284
add0 33041
law 33286
refl 33280
law 33288
subst 33285 33280 33041 33287 33289
subst 14952 33041 33280 33290 33055
subst 33283 0 33280 33291 30602
mp 33281 33282 33292
* 168 6
= 33294 1
+ 371 168
= 33296 1
+ 60 6
+ 69 5
+ 33299 168
= 33300 1
+ 60 5
s 33302
+ 33299 17
s 33304
= 33305 1
+ 33076 1
s 33307
+ 33078 5
s 33309
= 33310 1
+ 33076 193
+ 33078 6
= 33313 32275
refl 33312
law 33315
subst 33314 33076 221 33086 33316
= 1 33313
addS 33076 1
law 33319
subst 33318 33312 33308 33320 33316
subst 33311 33312 33276 33317 33321
= 33305 193
+ 33299 1
+ 33091 5
= 33324 33325
+ 1388 1
+ 33200 5
= 33327 33328
all 33329
spec 29 59 4558
spec 33330 1 33331
spec 33326 5 33332
refl 33303
law 33334
subst 33323 33302 33307 33333 33335
subst 33306 33308 33276 33322 33336
addS 60 5
law 33338
subst 33301 33303 33276 33337 33339
= 33296 32279
subst 33341 58 60 4558 30718
subst 33297 33298 33276 33340 33342
mulS 6 1
law 33344
subst 33295 30716 33276 33343 33345
intro 33346
gen 33347
mp 33279 33293 33348
gen 33349
mp 63 33274 33350
intro 33351
* 51 193
= 33353 193
imp 56 33354
all 33355
= 31437 0
ind 56
mp 33357 33358 31519
* 51 6
= 33360 1
+ 55 51
+ 237 51
= 33363 1
+ 55 0
s 33365
+ 237 0
s 33367
= 33368 1
s 55
= 238 193
refl 33370
law 33372
subst 33371 55 1 4558 33373
= 33368 193
add0 55
law 33376
refl 33366
law 33378
subst 33375 33365 55 33377 33379
subst 33369 33370 193 33374 33380
addS 55 0
law 33382
subst 33364 33366 193 33381 33383
mulS 51 1
law 33385
subst 33361 33362 193 33384 33386
intro 33387
gen 33388
mp 33356 33359 33389
mp 57 33352 33390
intro 33391
= 17242 1
+ 33041 1
+ 33047 5
= 33395 1
= 33395 13
refl 33394
law 33398
subst 33397 33041 0 33052 33399
subst 33396 2 1 33023 33400
mulS 1 0
law 33402
subst 33393 33394 1 33401 33403
gen 33404
mp 54 33392 33405
intro 33406
* 0 193
= 33408 0
imp 49 33409
all 33410
* 0 0
= 33412 0
ind 49
mul0 0
law 33415
mp 33413 33414 33416
* 0 6
= 33418 1
+ 48 0
+ 33246 0
= 33421 1
add0 48
law 33423
subst 33422 48 0 4558 33424
mulS 0 1
law 33426
subst 33419 33420 0 33425 33427
intro 33428
gen 33429
mp 33411 33417 33430
mp 50 33407 33431
intro 33432
= 113 25
imp 33434 15883
= 128 8
imp 33436 31770
all 33437
spec 40 17 4558
spec 33438 5 33439
spec 33435 1 33440
= 135 1
= 32331 1
spec 14 5 28940
subst 33443 13 8 33444 4558
subst 33442 42 8 33445 32367
mp 36 33441 33446
intro 33447
gen 33448
gen 33449
gen 33450
mp 47 33433 33451
intro 33452
+ 17 193
= 33454 32042
imp 33455 37
imp 38 33456
all 33457
= 16990 14724
imp 33459 104
ind 38
subst 33003 14724 1 28947 4558
subst 14263 16990 1 33462 32291
intro 33463
mp 33460 33461 33464
= 32327 9
inj 25 8
law 33467
+ 112 6
= 33469 1
subst 33470 32042 9 32059 4558
= 1 33469
addS 17 1
law 33473
refl 33454
law 33475
subst 33472 33454 32327 33474 33476
subst 32329 33454 9 33471 33477
mp 33466 33468 33478
mp 36 4558 33479
intro 33480
intro 33481
gen 33482
mp 33458 33465 33483
gen 33484
gen 33485
mp 41 33453 33486
intro 33487
+ 112 18
= 33489 1
+ 2782 5
= 33491 1
+ 26422 1
+ 17 112
+ 33494 1
= 33495 27111
spec 26372 17 26373
spec 33496 1 33497
= 33491 13
spec 24371 5 24372
refl 19
law 33501
subst 33499 18 26422 33500 33502
subst 33492 33493 31 33498 33503
= 1 33491
+ 2782 1
= 33506 27110
spec 19636 5 19637
spec 33507 1 33508
subst 33505 19 20 33509 33502
subst 33490 19 31 33504 33510
gen 33511
gen 33512
gen 33513
mp 35 33488 33514
intro 33515
+ 17 13
+ 135 17
= 1 33518
spec 19636 1 19637
spec 26371 5 33520
refl 26
law 33522
subst 33519 26 33517 33521 33523
= 33489 113
refl 20
law 33526
subst 33525 8 13 26652 33527
subst 33490 33517 26 33524 33528
subst 33492 20 26 33529 33509
gen 33530
gen 33531
gen 33532
mp 30 33516 33533
intro 33534
+ 18 193
+ 17 32042
= 33536 33537
imp 21 33538
all 33539
+ 8 0
+ 5 14724
= 33541 33542
ind 21
+ 18 0
= 33545 1
= 18 25
= 1 16990
refl 14724
law 33549
subst 33548 14724 1 28947 33550
subst 33547 1 14724 33551 16800
add0 8
law 33553
subst 33546 8 33542 33552 33554
mp 33543 33544 33555
+ 2782 6
= 33557 1
s 19
s 33491
= 33560 1
s 20
s 33489
= 33563 1
+ 17 9
+ 112 754
= 33566 113
refl 33565
law 33568
subst 33567 9 32042 32062 33569
= 1 33566
addS 17 8
law 33572
subst 33571 33565 33562 33573 33569
subst 33564 33565 33537 33570 33574
= 33560 193
refl 33559
law 33577
subst 33576 19 20 4558 33578
subst 33561 33562 33537 33575 33579
addS 18 1
law 33581
subst 33558 33559 33537 33580 33582
intro 33583
gen 33584
mp 33540 33556 33585
gen 33586
gen 33587
mp 24 33535 33588
intro 33589
= 32042 28887
imp 14 33591
all 33592
= 14724 2
ind 14
= 1 23094
refl 2
law 33597
subst 33596 2 1 33023 33598
subst 31321 1 2 33599 28947
mp 33594 33595 33600
s 13
= 1 28890
spec 11 1 4558
spec 10 5 33604
subst 33603 28887 33602 33605 28959
= 754 193
refl 9
law 33608
subst 33607 8 13 4558 33609
subst 32055 33602 28887 33606 33610
subst 32287 9 28887 33611 32059
intro 33612
gen 33613
mp 33593 33601 33614
gen 33615
mp 16 33590 33616
intro 33617
+ 6 193
s 32042
= 33619 33620
imp 10 33621
all 33622
+ 193 0
= 33624 28944
ind 10
+ 6 0
= 33627 1
subst 32229 1 14724 33551 32251
add0 193
law 33630
subst 33628 193 28944 33629 33631
mp 33625 33626 33632
+ 168 6
= 33634 1
s 7
s 28893
= 33637 1
s 9
s 754
= 33640 193
refl 33639
law 33642
subst 33641 9 32042 32062 33643
= 33637 193
refl 33636
law 33646
subst 33645 7 9 4558 33647
subst 33638 33639 33620 33644 33648
addS 6 1
law 33650
subst 33635 33636 33620 33649 33651
intro 33652
gen 33653
mp 33623 33633 33654
gen 33655
mp 12 33618 33656
intro 33657
+ 0 193
= 33659 193
imp 3 33660
all 33661
= 31511 0
ind 3
mp 33663 33664 16896
+ 0 6
= 33666 1
s 2
s 23094
= 33669 193
refl 33668
law 33671
subst 33670 2 1 4558 33672
addS 0 1
law 33674
subst 33667 33668 193 33673 33675
intro 33676
gen 33677
mp 33662 33665 33678
mp 4 33658 33679"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n9) + n10) = n5) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ 0) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n14 : Nat, ((((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n4) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n4) * n13))) + n11)) → False)) → False) → False)) → False) → ((∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n14) + n15) = n4) → False)) → False) → ((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n17 : Nat, ((n12 = ((n17 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((((((∀ n17 : Nat, ((((Nat.succ (n9 + n14)) + n17) = n2) → False)) → False) → ((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, ((((((((∀ n22 : Nat, (((n9 + n22) = n2) → False)) → False) → ((n9 + n17) = n2)) → ((((∀ n22 : Nat, (((n2 + n22) = n9) → False)) → False) → (n17 = 0)) → False)) → False) → ((((((((∀ n22 : Nat, ((((Nat.succ n2) + n22) = n9) → False)) → False) → (n18 = 0)) → ((((∀ n22 : Nat, (((n9 + n22) = n2) → False)) → False) → ((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((((n9 + n22) = n2) → (((((∀ n26 : Nat, (((∀ n27 : Nat, (((((((∀ n28 : Nat, ((((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, (∀ n29 : Nat, (((∀ n30 : Nat, ((((Nat.succ n28) + n30) = n2) → False)) → False) → (((((∀ n30 : Nat, ((((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)) → False)) → False) → False)) → False) → ((((∀ n30 : Nat, ((((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))) → False)) → False) → False)) → False))))) → (((((∀ n28 : Nat, ((((Nat.succ n23) + n28) = (Nat.succ ((Nat.succ n2) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ n2) * n27))) + n23)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n26 : Nat, (((∀ n27 : Nat, (((((((∀ n28 : Nat, ((((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, (∀ n29 : Nat, (((∀ n30 : Nat, ((((Nat.succ n28) + n30) = n9) → False)) → False) → (((((∀ n30 : Nat, ((((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)) → False)) → False) → False)) → False) → ((((∀ n30 : Nat, ((((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))) → False)) → False) → False)) → False))))) → (((((∀ n28 : Nat, ((((Nat.succ n24) + n28) = (Nat.succ ((Nat.succ n9) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ n9) * n27))) + n24)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n26 : Nat, (((∀ n27 : Nat, (((((((∀ n28 : Nat, ((((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, (∀ n29 : Nat, (((∀ n30 : Nat, ((((Nat.succ n28) + n30) = n22) → False)) → False) → (((((∀ n30 : Nat, ((((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)) → False)) → False) → False)) → False) → ((((∀ n30 : Nat, ((((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))) → False)) → False) → False)) → False))))) → (((((∀ n28 : Nat, ((((Nat.succ n25) + n28) = (Nat.succ ((Nat.succ n22) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ n22) * n27))) + n25)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n24 * n25) * n18) = n23) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((((∀ n22 : Nat, ((((Nat.succ n17) + n22) = n14) → False)) → False) → (n19 = 0)) → ((((∀ n22 : Nat, (((n14 + n22) = n17) → False)) → False) → ((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((((n14 + n22) = n17) → (((((∀ n26 : Nat, (((∀ n27 : Nat, (((((((∀ n28 : Nat, ((((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, (∀ n29 : Nat, (((∀ n30 : Nat, ((((Nat.succ n28) + n30) = n17) → False)) → False) → (((((∀ n30 : Nat, ((((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)) → False)) → False) → False)) → False) → ((((∀ n30 : Nat, ((((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))) → False)) → False) → False)) → False))))) → (((((∀ n28 : Nat, ((((Nat.succ n23) + n28) = (Nat.succ ((Nat.succ n17) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ n17) * n27))) + n23)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n26 : Nat, (((∀ n27 : Nat, (((((((∀ n28 : Nat, ((((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, (∀ n29 : Nat, (((∀ n30 : Nat, ((((Nat.succ n28) + n30) = n14) → False)) → False) → (((((∀ n30 : Nat, ((((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)) → False)) → False) → False)) → False) → ((((∀ n30 : Nat, ((((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))) → False)) → False) → False)) → False))))) → (((((∀ n28 : Nat, ((((Nat.succ n24) + n28) = (Nat.succ ((Nat.succ n14) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ n14) * n27))) + n24)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n26 : Nat, (((∀ n27 : Nat, (((((((∀ n28 : Nat, ((((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, (∀ n29 : Nat, (((∀ n30 : Nat, ((((Nat.succ n28) + n30) = n22) → False)) → False) → (((((∀ n30 : Nat, ((((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)) → False)) → False) → False)) → False) → ((((∀ n30 : Nat, ((((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))) → False)) → False) → False)) → False))))) → (((((∀ n28 : Nat, ((((Nat.succ n25) + n28) = (Nat.succ ((Nat.succ n22) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ n22) * n27))) + n25)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n24 * n25) * n19) = n23) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n22 : Nat, (((∀ n23 : Nat, (((((((∀ n24 : Nat, ((((Nat.succ (Nat.succ 0)) + n24) = (Nat.succ ((Nat.succ 0) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n24 : Nat, (∀ n25 : Nat, (((∀ n26 : Nat, ((((Nat.succ n24) + n26) = n14) → False)) → False) → (((((∀ n26 : Nat, ((((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n24) * n23))) → False)) → False) → (((∀ n26 : Nat, ((n22 = ((n26 * (Nat.succ ((Nat.succ n24) * n23))) + n25)) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, ((((Nat.succ (n25 * n3)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) → False)) → False) → (((∀ n26 : Nat, ((n22 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + (n25 * n3))) → False)) → False) → False)) → False))))) → (((((∀ n24 : Nat, ((((Nat.succ n20) + n24) = (Nat.succ ((Nat.succ n14) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ n14) * n23))) + n20)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((∀ n22 : Nat, ((((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n9) * n1))) → False)) → False) → (((∀ n22 : Nat, ((n0 = ((n22 * (Nat.succ ((Nat.succ n9) * n1))) + n21)) → False)) → False) → False)) → False) → ((n16 = (((n18 * n19) * n20) * n21)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((∀ n17 : Nat, ((((Nat.succ (n9 + n14)) + n17) = n2) → False)) → False) → False) → (n16 = 0)) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ (n15 + n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n17 : Nat, ((n12 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 + n16))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ (n10 + n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 + n11))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)))) ∧ (((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))) ∧ (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n9) + n10) = n5)) → (∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ 0) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + 0)))) ∧ (((∃ n14 : Nat, (((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n4) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n4) * n13))) + n11)))) ∧ (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n14) + n15) = n4)) → (∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n17 : Nat, (n12 = ((n17 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) ∧ ((((∃ n17 : Nat, (((Nat.succ (n9 + n14)) + n17) = n2)) → (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, ((((∃ n22 : Nat, ((n9 + n22) = n2)) → ((n9 + n17) = n2)) ∧ ((∃ n22 : Nat, ((n2 + n22) = n9)) → (n17 = 0))) ∧ ((((∃ n22 : Nat, (((Nat.succ n2) + n22) = n9)) → (n18 = 0)) ∧ ((∃ n22 : Nat, ((n9 + n22) = n2)) → (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (((n9 + n22) = n2) ∧ ((∃ n26 : Nat, (∃ n27 : Nat, (((∃ n28 : Nat, (((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))))) ∧ ((∀ n28 : Nat, (∀ n29 : Nat, ((∃ n30 : Nat, (((Nat.succ n28) + n30) = n2)) → (((∃ n30 : Nat, (((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)))) → ((∃ n30 : Nat, (((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))))))))) ∧ ((∃ n28 : Nat, (((Nat.succ n23) + n28) = (Nat.succ ((Nat.succ n2) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ n2) * n27))) + n23)))))))) ∧ ((∃ n26 : Nat, (∃ n27 : Nat, (((∃ n28 : Nat, (((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))))) ∧ ((∀ n28 : Nat, (∀ n29 : Nat, ((∃ n30 : Nat, (((Nat.succ n28) + n30) = n9)) → (((∃ n30 : Nat, (((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)))) → ((∃ n30 : Nat, (((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))))))))) ∧ ((∃ n28 : Nat, (((Nat.succ n24) + n28) = (Nat.succ ((Nat.succ n9) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ n9) * n27))) + n24)))))))) ∧ ((∃ n26 : Nat, (∃ n27 : Nat, (((∃ n28 : Nat, (((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))))) ∧ ((∀ n28 : Nat, (∀ n29 : Nat, ((∃ n30 : Nat, (((Nat.succ n28) + n30) = n22)) → (((∃ n30 : Nat, (((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)))) → ((∃ n30 : Nat, (((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))))))))) ∧ ((∃ n28 : Nat, (((Nat.succ n25) + n28) = (Nat.succ ((Nat.succ n22) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ n22) * n27))) + n25)))))))) ∧ (((n24 * n25) * n18) = n23))))))))))) ∧ ((((∃ n22 : Nat, (((Nat.succ n17) + n22) = n14)) → (n19 = 0)) ∧ ((∃ n22 : Nat, ((n14 + n22) = n17)) → (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (((n14 + n22) = n17) ∧ ((∃ n26 : Nat, (∃ n27 : Nat, (((∃ n28 : Nat, (((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))))) ∧ ((∀ n28 : Nat, (∀ n29 : Nat, ((∃ n30 : Nat, (((Nat.succ n28) + n30) = n17)) → (((∃ n30 : Nat, (((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)))) → ((∃ n30 : Nat, (((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))))))))) ∧ ((∃ n28 : Nat, (((Nat.succ n23) + n28) = (Nat.succ ((Nat.succ n17) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ n17) * n27))) + n23)))))))) ∧ ((∃ n26 : Nat, (∃ n27 : Nat, (((∃ n28 : Nat, (((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))))) ∧ ((∀ n28 : Nat, (∀ n29 : Nat, ((∃ n30 : Nat, (((Nat.succ n28) + n30) = n14)) → (((∃ n30 : Nat, (((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)))) → ((∃ n30 : Nat, (((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))))))))) ∧ ((∃ n28 : Nat, (((Nat.succ n24) + n28) = (Nat.succ ((Nat.succ n14) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ n14) * n27))) + n24)))))))) ∧ ((∃ n26 : Nat, (∃ n27 : Nat, (((∃ n28 : Nat, (((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))))) ∧ ((∀ n28 : Nat, (∀ n29 : Nat, ((∃ n30 : Nat, (((Nat.succ n28) + n30) = n22)) → (((∃ n30 : Nat, (((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)))) → ((∃ n30 : Nat, (((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))))))))) ∧ ((∃ n28 : Nat, (((Nat.succ n25) + n28) = (Nat.succ ((Nat.succ n22) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ n22) * n27))) + n25)))))))) ∧ (((n24 * n25) * n19) = n23))))))))))) ∧ ((∃ n22 : Nat, (∃ n23 : Nat, (((∃ n24 : Nat, (((Nat.succ (Nat.succ 0)) + n24) = (Nat.succ ((Nat.succ 0) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (Nat.succ 0))))) ∧ ((∀ n24 : Nat, (∀ n25 : Nat, ((∃ n26 : Nat, (((Nat.succ n24) + n26) = n14)) → (((∃ n26 : Nat, (((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n24) * n23)))) ∧ (∃ n26 : Nat, (n22 = ((n26 * (Nat.succ ((Nat.succ n24) * n23))) + n25)))) → ((∃ n26 : Nat, (((Nat.succ (n25 * n3)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23)))) ∧ (∃ n26 : Nat, (n22 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + (n25 * n3))))))))) ∧ ((∃ n24 : Nat, (((Nat.succ n20) + n24) = (Nat.succ ((Nat.succ n14) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ n14) * n23))) + n20)))))))) ∧ (((∃ n22 : Nat, (((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n9) * n1)))) ∧ (∃ n22 : Nat, (n0 = ((n22 * (Nat.succ ((Nat.succ n9) * n1))) + n21)))) ∧ (n16 = (((n18 * n19) * n20) * n21))))))))))))) ∧ (((∃ n17 : Nat, (((Nat.succ (n9 + n14)) + n17) = n2)) → False) → (n16 = 0))) ∧ ((∃ n17 : Nat, (((Nat.succ (n15 + n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n17 : Nat, (n12 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 + n16))))))))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ (n10 + n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 + n11)))))))))))))))))))))) :=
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
