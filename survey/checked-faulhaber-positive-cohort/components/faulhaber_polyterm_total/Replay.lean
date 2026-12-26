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
  peanis_table% "v n6
v n0
+ 0 1
v n8
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n5
v n3
+ 9 10
v n7
= 11 12
imp 8 13
+ 3 1
= 15 0
imp 16 5
all 17
imp 18 5
z
= 10 20
imp 19 21
imp 22 5
imp 14 23
imp 24 5
s 10
+ 26 1
s 0
v n9
* 28 29
s 30
= 27 31
imp 32 5
all 33
imp 34 5
v n10
* 1 31
+ 37 10
= 36 38
imp 39 5
all 40
imp 41 5
imp 42 5
imp 35 43
imp 44 5
s 3
+ 46 1
= 47 0
imp 48 5
all 49
imp 50 5
v n1
= 52 20
imp 51 53
+ 29 10
v n11
= 55 56
s 20
s 58
+ 59 1
* 58 52
s 61
= 60 62
imp 63 5
all 64
imp 65 5
v n2
* 1 62
+ 68 58
= 67 69
imp 70 5
all 71
imp 72 5
imp 73 5
imp 66 74
imp 75 5
s 67
+ 77 1
v n16
= 78 79
imp 80 5
all 81
imp 82 5
s 52
+ 84 1
* 77 10
s 86
= 85 87
imp 88 5
all 89
imp 90 5
v n4
* 1 87
+ 93 52
= 92 94
imp 95 5
all 96
imp 97 5
imp 98 5
imp 91 99
imp 100 5
* 77 52
s 102
+ 103 1
s 77
* 105 10
s 106
= 104 107
imp 108 5
all 109
imp 110 5
* 1 107
+ 112 102
= 92 113
imp 114 5
all 115
imp 116 5
imp 117 5
imp 111 118
imp 119 5
imp 101 120
imp 83 121
all 122
all 123
s 9
+ 125 1
v n14
s 127
* 128 52
s 129
= 126 130
imp 131 5
all 132
imp 133 5
* 1 130
+ 135 9
= 67 136
imp 137 5
all 138
imp 139 5
imp 140 5
imp 134 141
imp 142 5
imp 143 5
imp 124 144
imp 145 5
imp 146 5
imp 76 147
imp 148 5
imp 149 5
all 150
imp 151 5
imp 152 5
all 153
imp 154 5
= 78 127
imp 156 5
all 157
imp 158 5
imp 159 121
all 160
all 161
s 92
+ 163 1
v n12
s 165
* 166 52
s 167
= 164 168
imp 169 5
all 170
imp 171 5
* 1 168
+ 173 92
= 67 174
imp 175 5
all 176
imp 177 5
imp 178 5
imp 172 179
imp 180 5
imp 181 5
imp 162 182
imp 183 5
imp 184 5
imp 76 185
imp 186 5
imp 187 5
all 188
imp 189 5
imp 190 5
all 191
imp 192 5
= 78 3
imp 194 5
all 195
imp 196 5
imp 197 121
all 198
all 199
* 28 52
s 201
= 27 202
imp 203 5
all 204
imp 205 5
* 1 202
+ 207 10
= 67 208
imp 209 5
all 210
imp 211 5
imp 212 5
imp 206 213
imp 214 5
imp 215 5
imp 200 216
imp 217 5
imp 218 5
imp 76 219
imp 220 5
imp 221 5
all 222
imp 223 5
imp 224 5
all 225
imp 226 5
* 52 1
* 228 9
= 229 67
imp 230 5
imp 227 231
imp 232 5
imp 233 5
imp 193 234
imp 235 5
imp 236 5
imp 155 237
imp 238 5
imp 239 5
imp 57 240
imp 241 5
imp 242 5
all 243
imp 244 5
imp 245 5
all 246
imp 247 5
imp 248 5
all 249
imp 250 5
imp 251 5
all 252
imp 253 5
imp 8 254
imp 255 5
imp 54 256
imp 257 5
* 52 56
s 259
+ 260 1
= 261 107
imp 262 5
all 263
imp 264 5
+ 112 259
= 92 266
imp 267 5
all 268
imp 269 5
imp 270 5
imp 265 271
imp 272 5
imp 101 273
imp 197 274
all 275
all 276
imp 277 216
imp 278 5
imp 279 5
imp 76 280
imp 281 5
imp 282 5
all 283
imp 284 5
imp 285 5
all 286
imp 287 5
* 67 52
* 289 1
= 92 290
imp 291 5
imp 288 292
imp 293 5
imp 294 5
imp 258 295
imp 296 5
imp 297 5
imp 45 298
imp 299 5
imp 300 5
imp 25 301
imp 302 5
imp 303 5
all 304
imp 305 5
imp 306 5
all 307
imp 308 5
imp 309 5
all 310
imp 311 5
imp 312 5
all 313
imp 314 5
imp 315 5
all 316
imp 317 5
all 318
all 319
all 320
all 321
all 322"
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
+ 51 1
= 245 6
imp 246 89
all 247
imp 248 89
all 249
s 112
= 7 251
imp 252 89
all 253
imp 254 89
* 251 1
+ 256 5
= 257 17
imp 258 89
all 259
imp 260 89
imp 261 89
imp 255 262
imp 263 89
imp 264 89
all 265
imp 266 89
all 267
all 268
* 168 112
s 270
= 7 271
imp 272 89
all 273
imp 274 89
* 271 1
+ 276 5
= 277 127
imp 278 89
all 279
imp 280 89
imp 281 89
imp 275 282
imp 283 89
* 1 271
+ 285 5
= 127 286
imp 287 89
all 288
imp 289 89
imp 290 89
imp 275 291
imp 292 89
imp 284 293
all 294
all 295
all 296
all 297
imp 293 89
all 299
imp 300 89
all 301
all 302
all 303
= 0 0
imp 186 305
+ 127 112
v n5
= 307 308
s 51
+ 310 1
* 51 5
s 312
= 311 313
imp 314 89
all 315
imp 316 89
* 1 313
+ 318 51
= 17 319
imp 320 89
all 321
imp 322 89
imp 323 89
imp 317 324
imp 325 89
v n10
= 169 327
imp 328 89
all 329
imp 330 89
* 168 5
s 332
+ 333 1
s 168
* 335 112
s 336
= 334 337
imp 338 89
all 339
imp 340 89
* 1 337
+ 342 332
= 127 343
imp 344 89
all 345
imp 346 89
imp 347 89
imp 341 348
imp 349 89
imp 293 350
imp 331 351
all 352
all 353
s 308
+ 355 1
v n8
s 357
* 358 5
s 359
= 356 360
imp 361 89
all 362
imp 363 89
* 1 360
+ 365 308
= 17 366
imp 367 89
all 368
imp 369 89
imp 370 89
imp 364 371
imp 372 89
imp 373 89
imp 354 374
imp 375 89
imp 376 89
imp 326 377
imp 378 89
imp 379 89
all 380
imp 381 89
imp 382 89
all 383
imp 384 89
v n9
= 169 386
imp 387 89
all 388
imp 389 89
imp 390 351
all 391
all 392
s 127
+ 394 1
v n7
s 396
* 397 5
s 398
= 395 399
imp 400 89
all 401
imp 402 89
* 1 399
+ 404 127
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
imp 326 416
imp 417 89
imp 418 89
all 419
imp 420 89
imp 421 89
all 422
imp 423 89
= 169 357
imp 425 89
all 426
imp 427 89
imp 428 351
all 429
all 430
+ 251 1
v n6
s 433
* 434 5
s 435
= 432 436
imp 437 89
all 438
imp 439 89
* 1 436
+ 441 112
= 17 442
imp 443 89
all 444
imp 445 89
imp 446 89
imp 440 447
imp 448 89
imp 449 89
imp 431 450
imp 451 89
imp 452 89
imp 326 453
imp 454 89
imp 455 89
all 456
imp 457 89
imp 458 89
all 459
imp 460 89
* 59 0
= 462 17
imp 463 89
imp 461 464
imp 465 89
imp 466 89
imp 424 467
imp 468 89
imp 469 89
imp 385 470
imp 471 89
imp 472 89
imp 309 473
imp 474 89
imp 475 89
all 476
imp 477 89
imp 478 89
all 479
imp 480 89
imp 481 89
all 482
imp 483 89
imp 484 89
all 485
imp 486 89
imp 204 487
imp 488 89
imp 306 489
imp 490 89
imp 186 491
all 492
all 493
= 169 0
imp 495 89
all 496
imp 497 89
imp 498 351
all 499
all 500
imp 326 89
imp 501 502
imp 503 89
imp 504 89
imp 326 505
imp 506 89
imp 507 89
all 508
imp 509 89
imp 510 89
all 511
imp 512 89
= 245 17
imp 514 89
all 515
imp 516 89
= 245 5
imp 518 89
all 519
imp 520 89
= 245 69
imp 522 89
all 523
imp 524 89
imp 521 525
imp 517 526
all 527
all 528
* 112 1
= 530 17
imp 531 89
all 532
imp 533 89
= 530 69
imp 535 89
all 536
imp 537 89
imp 534 538
all 539
all 540
all 541
imp 173 108
all 543
all 544
= 25 69
imp 546 89
all 547
imp 548 89
imp 521 549
all 550
all 551
= 8 112
imp 553 89
all 554
imp 555 89
= 59 17
imp 557 89
all 558
imp 559 89
imp 556 560
imp 521 561
all 562
imp 121 89
imp 563 564
imp 565 89
imp 566 89
imp 521 567
imp 568 89
imp 569 89
all 570
imp 571 89
all 572
all 573
imp 521 197
all 575
* 5 5
* 5 577
s 578
= 58 579
imp 580 89
all 581
imp 582 89
imp 521 583
all 584
* 112 17
* 586 59
* 148 70
= 587 588
all 589
all 590
all 591
all 592
= 245 127
imp 594 89
all 595
imp 596 89
= 8 127
imp 598 89
all 599
imp 600 89
= 59 308
imp 602 89
all 603
imp 604 89
imp 601 605
imp 521 606
all 607
= 7 17
imp 609 89
all 610
imp 611 89
* 168 308
s 613
* 614 5
* 251 308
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
imp 521 650
all 651
= 7 112
imp 653 89
all 654
imp 655 89
* 6 127
s 657
* 658 1
* 251 127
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
imp 517 673
all 674
all 675
s 256
+ 586 5
* 677 678
+ 17 679
* 1 678
+ 681 17
* 682 251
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
= 308 695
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
+ 308 5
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
= 245 112
imp 723 89
all 724
imp 725 89
= 59 127
imp 727 89
all 728
imp 729 89
imp 556 730
imp 521 731
all 732
= 5 695
imp 734 89
all 735
imp 736 89
imp 737 89
imp 693 738
imp 739 89
= 169 308
imp 741 89
all 742
imp 743 89
* 168 433
s 745
= 7 746
imp 747 89
all 748
imp 749 89
* 1 746
+ 751 5
= 396 752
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
imp 556 776
imp 733 777
imp 726 778
all 779
all 780
all 781
all 782
imp 293 601
all 784
all 785
all 786
all 787
imp 200 612
all 789
all 790
= 395 355
imp 792 89
all 793
imp 794 89
* 394 5
+ 796 112
= 797 308
* 394 1
+ 799 17
= 800 308
imp 801 204
imp 798 802
imp 795 803
all 804
all 805
all 806
all 807
all 808
all 809
= 169 251
imp 811 89
all 812
imp 813 89
+ 256 17
= 815 127
imp 816 89
all 817
imp 818 89
imp 819 89
imp 814 820
imp 821 89
= 257 127
imp 823 89
all 824
imp 825 89
imp 826 89
imp 255 827
imp 828 89
imp 829 104
imp 822 830
all 831
all 832
all 833
all 834
imp 293 284
all 836
all 837
all 838
all 839
= 7 661
imp 841 89
all 842
imp 843 89
+ 694 5
= 308 845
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
imp 563 886
imp 521 887
all 888
all 889
all 890
all 891
s 796
= 432 893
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
= 169 433
imp 907 89
all 908
imp 909 89
* 168 396
s 911
= 7 912
imp 913 89
all 914
imp 915 89
* 1 912
+ 917 5
= 357 918
imp 919 89
all 920
imp 921 89
imp 922 89
imp 916 923
imp 924 89
imp 925 293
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
* 168 357
s 943
= 7 944
imp 945 89
all 946
imp 947 89
* 1 944
+ 949 5
= 386 950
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
= 308 871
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
imp 910 351
all 983
all 984
imp 906 89
imp 985 986
imp 987 89
imp 988 89
imp 326 989
imp 990 89
imp 991 89
all 992
imp 993 89
imp 994 89
all 995
imp 996 89
= 169 434
imp 998 89
all 999
imp 1000 89
imp 1001 351
all 1002
all 1003
* 394 112
s 1005
+ 1006 1
s 394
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
imp 326 1027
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
+ 308 112
= 1043 433
v n11
= 169 1045
imp 1046 89
all 1047
imp 1048 89
imp 1049 351
all 1050
all 1051
s 386
* 1053 5
s 1054
= 356 1055
imp 1056 89
all 1057
imp 1058 89
* 1 1055
+ 1060 308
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
imp 326 1072
imp 1073 89
imp 1074 89
all 1075
imp 1076 89
imp 1077 89
all 1078
imp 1079 89
= 395 360
imp 1081 89
all 1082
imp 1083 89
+ 365 127
= 17 1085
imp 1086 89
all 1087
imp 1088 89
imp 1089 89
imp 1084 1090
imp 1091 89
imp 1092 89
imp 354 1093
imp 1094 89
imp 1095 89
imp 326 1096
imp 1097 89
imp 1098 89
all 1099
imp 1100 89
imp 1101 89
all 1102
imp 1103 89
* 59 127
= 1105 17
+ 397 1
= 1107 433
imp 1108 89
all 1109
imp 1110 89
= 127 0
imp 1111 1112
+ 433 1
= 1114 396
imp 1115 89
all 1116
imp 1117 89
+ 386 112
= 1119 327
v n15
= 169 1121
imp 1122 89
all 1123
imp 1124 89
imp 1125 351
all 1126
all 1127
v n13
s 1129
* 1130 5
s 1131
= 356 1132
imp 1133 89
all 1134
imp 1135 89
* 1 1132
+ 1137 308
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
imp 326 1149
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
imp 1162 351
all 1163
all 1164
v n12
s 1166
* 1167 5
s 1168
= 395 1169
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
imp 326 1186
imp 1187 89
imp 1188 89
all 1189
imp 1190 89
imp 1191 89
all 1192
imp 1193 89
* 59 357
= 1195 17
imp 1196 89
imp 461 1197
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
imp 461 1225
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
= 356 399
imp 1245 89
all 1246
imp 1247 89
+ 404 308
= 17 1249
imp 1250 89
all 1251
imp 1252 89
imp 1253 89
imp 1248 1254
imp 1255 89
imp 1256 89
imp 393 1257
imp 1258 89
imp 1259 89
imp 326 1260
imp 1261 89
imp 1262 89
all 1263
imp 1264 89
imp 1265 89
all 1266
imp 1267 89
= 395 313
imp 1269 89
all 1270
imp 1271 89
+ 318 127
= 17 1273
imp 1274 89
all 1275
imp 1276 89
imp 1277 89
imp 1272 1278
imp 1279 89
imp 1280 89
imp 501 1281
imp 1282 89
imp 1283 89
imp 326 1284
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
imp 461 1295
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
= 432 313
imp 1328 89
all 1329
imp 1330 89
+ 318 112
= 17 1332
imp 1333 89
all 1334
imp 1335 89
imp 1336 89
imp 1331 1337
imp 1338 89
imp 1339 89
imp 501 1340
imp 1341 89
imp 1342 89
imp 326 1343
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
= 432 1010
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
imp 326 1370
imp 1371 89
imp 1372 89
all 1373
imp 1374 89
imp 1375 89
all 1376
imp 1377 89
= 169 396
imp 1379 89
all 1380
imp 1381 89
imp 1382 351
all 1383
all 1384
* 355 5
s 1386
= 432 1387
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
imp 326 1404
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
= 395 1387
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
imp 326 1439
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
imp 461 1106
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
+ 251 17
= 1465 127
= 356 127
imp 1467 89
all 1468
imp 1469 89
= 5 0
imp 1470 1471
= 128 308
imp 1473 89
all 1474
imp 1475 89
+ 396 112
= 1477 357
= 169 1129
imp 1479 89
all 1480
imp 1481 89
imp 1482 351
all 1483
all 1484
s 1045
* 1486 5
s 1487
= 356 1488
imp 1489 89
all 1490
imp 1491 89
* 1 1488
+ 1493 308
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
imp 326 1505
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
imp 1517 351
all 1518
all 1519
s 327
* 1521 5
s 1522
= 395 1523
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
imp 326 1540
imp 1541 89
imp 1542 89
all 1543
imp 1544 89
imp 1545 89
all 1546
imp 1547 89
* 59 308
= 1549 17
imp 1550 89
imp 461 1551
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
= 356 394
imp 1579 89
all 1580
imp 1581 89
imp 1582 191
= 395 308
imp 1584 89
all 1585
imp 1586 89
+ 397 112
= 1588 357
= 169 1167
imp 1590 89
all 1591
imp 1592 89
imp 1593 351
all 1594
all 1595
s 1521
* 1597 5
s 1598
= 395 1599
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
imp 326 1616
imp 1617 89
imp 1618 89
all 1619
imp 1620 89
imp 1621 89
all 1622
imp 1623 89
imp 1106 89
imp 461 1625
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
s 355
+ 1653 1
= 1654 394
imp 1655 89
all 1656
imp 1657 89
imp 1658 216
= 1588 358
= 169 1130
imp 1661 89
all 1662
imp 1663 89
imp 1664 351
all 1665
all 1666
s 1486
* 1668 5
s 1669
= 356 1670
imp 1671 89
all 1672
imp 1673 89
* 1 1670
+ 1675 308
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
imp 326 1687
imp 1688 89
imp 1689 89
all 1690
imp 1691 89
imp 1692 89
all 1693
imp 1694 89
+ 308 127
* 59 1696
= 1697 17
imp 1698 89
imp 461 1699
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
imp 997 521
all 1735
all 1736
= 432 17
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
= 395 112
imp 1772 89
all 1773
imp 1774 89
imp 1775 1471
= 113 127
imp 1777 89
all 1778
imp 1779 89
+ 433 112
= 1781 396
= 356 1523
imp 1783 89
all 1784
imp 1785 89
+ 1528 308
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
imp 326 1798
imp 1799 89
imp 1800 89
all 1801
imp 1802 89
imp 1803 89
all 1804
imp 1805 89
= 395 1055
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
imp 326 1822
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
= 307 127
imp 424 1298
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
= 395 251
imp 1913 89
all 1914
imp 1915 89
imp 1916 191
= 432 127
imp 1918 89
all 1919
imp 1920 89
+ 434 112
= 1922 396
= 169 1486
imp 1924 89
all 1925
imp 1926 89
imp 1927 351
all 1928
all 1929
s 1053
* 1931 5
s 1932
= 395 1933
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
imp 326 1950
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
= 1983 251
imp 1984 89
all 1985
imp 1986 89
imp 1987 216
= 432 394
imp 1989 89
all 1990
imp 1991 89
= 1922 397
= 356 1599
imp 1994 89
all 1995
imp 1996 89
+ 1604 308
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
imp 326 2009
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
* 5 308
s 2053
+ 2054 1
= 2055 337
imp 2056 89
all 2057
imp 2058 89
+ 342 2053
= 127 2060
imp 2061 89
all 2062
imp 2063 89
imp 2064 89
imp 2059 2065
imp 2066 89
imp 293 2067
imp 498 2068
all 2069
all 2070
imp 2071 502
imp 2072 89
imp 2073 89
imp 326 2074
imp 2075 89
imp 2076 89
all 2077
imp 2078 89
imp 2079 89
all 2080
imp 2081 89
all 2082
* 5 396
s 2084
+ 2085 1
= 2086 337
imp 2087 89
all 2088
imp 2089 89
+ 342 2084
= 127 2091
imp 2092 89
all 2093
imp 2094 89
imp 2095 89
imp 2090 2096
imp 2097 89
imp 293 2098
imp 910 2099
all 2100
all 2101
imp 2102 986
imp 2103 89
imp 2104 89
imp 326 2105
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
* 112 308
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
imp 326 2135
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
= 25 127
imp 2153 89
all 2154
imp 2155 89
imp 2156 553
= 128 17
imp 2158 89
all 2159
imp 2160 89
imp 2161 191
imp 2162 89
imp 2157 2163
imp 2164 89
imp 2165 89
all 2166
= 25 308
imp 2168 89
all 2169
imp 2170 89
imp 2171 598
+ 308 1
= 2173 17
imp 2174 89
all 2175
imp 2176 89
imp 2177 191
imp 2178 89
imp 2172 2179
imp 2180 89
imp 2181 89
all 2182
imp 2183 89
hyp
spec 243 17 2185
spec 2184 1 2186
+ 396 1
= 2188 386
imp 2189 89
all 2190
imp 2191 89
= 1781 357
imp 2192 2193
+ 386 1
= 2195 396
imp 2196 89
all 2197
imp 2198 89
= 112 0
imp 2199 2200
imp 2201 89
imp 2194 2202
imp 2203 89
* 397 327
s 2205
= 432 2206
imp 2207 89
all 2208
imp 2209 89
* 1 2206
+ 2211 112
= 1045 2212
imp 2213 89
all 2214
imp 2215 89
imp 2216 89
imp 2210 2217
imp 2218 89
+ 1053 1
= 2220 396
imp 2221 89
all 2222
imp 2223 89
imp 2224 1471
+ 327 112
= 2226 1166
v n17
= 169 2228
imp 2229 89
all 2230
imp 2231 89
imp 2232 351
all 2233
all 2234
s 1121
* 2236 5
s 2237
= 356 2238
imp 2239 89
all 2240
imp 2241 89
* 1 2238
+ 2243 308
= 17 2244
imp 2245 89
all 2246
imp 2247 89
imp 2248 89
imp 2242 2249
imp 2250 89
imp 2251 89
imp 2235 2252
imp 2253 89
imp 2254 89
imp 326 2255
imp 2256 89
imp 2257 89
all 2258
imp 2259 89
imp 2260 89
all 2261
imp 2262 89
= 395 1132
imp 2264 89
all 2265
imp 2266 89
+ 1137 127
= 17 2268
imp 2269 89
all 2270
imp 2271 89
imp 2272 89
imp 2267 2273
imp 2274 89
imp 2275 89
imp 1128 2276
imp 2277 89
imp 2278 89
imp 326 2279
imp 2280 89
imp 2281 89
all 2282
imp 2283 89
imp 2284 89
all 2285
imp 2286 89
imp 2287 1554
imp 2288 89
imp 2289 89
imp 2263 2290
imp 2291 89
imp 2292 89
imp 2227 2293
imp 2294 89
imp 2295 89
all 2296
imp 2297 89
imp 2298 89
all 2299
imp 2300 89
imp 2301 89
all 2302
imp 2303 89
imp 2304 89
all 2305
imp 2306 89
imp 2192 2307
imp 2308 89
imp 2225 2309
imp 2310 89
* 5 1166
s 2312
+ 2313 1
= 2314 337
imp 2315 89
all 2316
imp 2317 89
+ 342 2312
= 127 2319
imp 2320 89
all 2321
imp 2322 89
imp 2323 89
imp 2318 2324
imp 2325 89
imp 293 2326
imp 428 2327
all 2328
all 2329
imp 2330 450
imp 2331 89
imp 2332 89
imp 326 2333
imp 2334 89
imp 2335 89
all 2336
imp 2337 89
imp 2338 89
all 2339
imp 2340 89
= 127 82
imp 2342 89
imp 2341 2343
imp 2344 89
imp 2345 89
imp 2311 2346
imp 2347 89
imp 2348 89
imp 2219 2349
imp 2350 89
imp 2351 89
imp 2204 2352
imp 2353 89
imp 2354 89
all 2355
imp 2356 89
imp 2357 89
all 2358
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
* 251 433
s 2370
= 7 2371
imp 2372 89
all 2373
imp 2374 89
* 1 2371
+ 2376 5
= 396 2377
imp 2378 89
all 2379
imp 2380 89
imp 2381 89
imp 2375 2382
imp 2383 89
imp 2384 89
all 2385
imp 925 89
all 2387
imp 2388 89
= 386 286
imp 2390 89
all 2391
imp 2392 89
imp 2393 89
imp 275 2394
imp 2395 89
imp 2396 89
all 2397
imp 2398 89
all 2399
spec 303 308 2185
spec 2400 127 2401
spec 2389 5 2402
+ 357 1
= 2404 327
imp 2405 89
all 2406
imp 2407 89
= 1477 386
imp 2408 2409
+ 327 1
= 2411 357
imp 2412 89
all 2413
imp 2414 89
imp 2415 2200
imp 2416 89
imp 2410 2417
imp 2418 89
* 358 1045
s 2420
= 432 2421
imp 2422 89
all 2423
imp 2424 89
* 1 2421
+ 2426 112
= 1166 2427
imp 2428 89
all 2429
imp 2430 89
imp 2431 89
imp 2425 2432
imp 2433 89
+ 1521 1
= 2435 357
imp 2436 89
all 2437
imp 2438 89
imp 2439 1471
+ 1045 112
= 2441 1129
v n18
= 169 2443
imp 2444 89
all 2445
imp 2446 89
imp 2447 351
all 2448
all 2449
v n16
s 2451
* 2452 5
s 2453
= 356 2454
imp 2455 89
all 2456
imp 2457 89
* 1 2454
+ 2459 308
= 17 2460
imp 2461 89
all 2462
imp 2463 89
imp 2464 89
imp 2458 2465
imp 2466 89
imp 2467 89
imp 2450 2468
imp 2469 89
imp 2470 89
imp 326 2471
imp 2472 89
imp 2473 89
all 2474
imp 2475 89
imp 2476 89
all 2477
imp 2478 89
= 169 2451
imp 2480 89
all 2481
imp 2482 89
imp 2483 351
all 2484
all 2485
s 1158
* 2487 5
s 2488
= 395 2489
imp 2490 89
all 2491
imp 2492 89
* 1 2489
+ 2494 127
= 17 2495
imp 2496 89
all 2497
imp 2498 89
imp 2499 89
imp 2493 2500
imp 2501 89
imp 2502 89
imp 2486 2503
imp 2504 89
imp 2505 89
imp 326 2506
imp 2507 89
imp 2508 89
all 2509
imp 2510 89
imp 2511 89
all 2512
imp 2513 89
imp 2514 1554
imp 2515 89
imp 2516 89
imp 2479 2517
imp 2518 89
imp 2519 89
imp 2442 2520
imp 2521 89
imp 2522 89
all 2523
imp 2524 89
imp 2525 89
all 2526
imp 2527 89
imp 2528 89
all 2529
imp 2530 89
imp 2531 89
all 2532
imp 2533 89
imp 2408 2534
imp 2535 89
imp 2440 2536
imp 2537 89
* 5 1129
s 2539
+ 2540 1
= 2541 337
imp 2542 89
all 2543
imp 2544 89
+ 342 2539
= 127 2546
imp 2547 89
all 2548
imp 2549 89
imp 2550 89
imp 2545 2551
imp 2552 89
imp 293 2553
imp 428 2554
all 2555
all 2556
imp 2557 450
imp 2558 89
imp 2559 89
imp 326 2560
imp 2561 89
imp 2562 89
all 2563
imp 2564 89
imp 2565 89
all 2566
imp 2567 89
imp 2568 2343
imp 2569 89
imp 2570 89
imp 2538 2571
imp 2572 89
imp 2573 89
imp 2434 2574
imp 2575 89
imp 2576 89
imp 2419 2577
imp 2578 89
imp 2579 89
all 2580
imp 2581 89
imp 2582 89
all 2583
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
+ 434 1
= 2595 127
imp 2596 89
all 2597
imp 2598 89
imp 2599 191
= 128 433
imp 2601 89
all 2602
imp 2603 89
= 356 1169
imp 2605 89
all 2606
imp 2607 89
+ 1174 308
= 17 2609
imp 2610 89
all 2611
imp 2612 89
imp 2613 89
imp 2608 2614
imp 2615 89
imp 2616 89
imp 1165 2617
imp 2618 89
imp 2619 89
imp 326 2620
imp 2621 89
imp 2622 89
all 2623
imp 2624 89
imp 2625 89
all 2626
imp 2627 89
imp 1548 1628
imp 2629 89
imp 2630 89
imp 2628 2631
imp 2632 89
imp 2633 89
imp 2409 2634
imp 2635 89
imp 2636 89
all 2637
imp 2638 89
imp 2639 89
all 2640
imp 2641 89
imp 2642 89
all 2643
imp 2644 89
imp 2645 89
all 2646
imp 2647 89
imp 2604 2648
imp 2649 89
imp 2600 2650
imp 2651 89
imp 2652 89
all 2653
= 1107 17
imp 2655 89
all 2656
imp 2657 89
imp 2658 191
= 25 396
imp 2660 89
all 2661
imp 2662 89
= 1043 327
imp 1157 1745
imp 2665 89
imp 2666 89
imp 2664 2667
imp 2668 89
imp 2669 89
all 2670
imp 2671 89
imp 2672 89
all 2673
imp 2674 89
imp 2675 89
all 2676
imp 2677 89
imp 2678 89
all 2679
imp 2680 89
imp 2663 2681
imp 2682 89
imp 2659 2683
imp 2684 89
imp 2685 89
all 2686
imp 2687 89
spec 2051 127 2185
spec 2688 17 2689
= 2195 1045
imp 2691 89
all 2692
imp 2693 89
+ 357 112
= 2695 327
imp 2694 2696
+ 1045 1
= 2698 386
imp 2699 89
all 2700
imp 2701 89
imp 2702 2200
imp 2703 89
imp 2697 2704
imp 2705 89
* 1053 1166
s 2707
= 432 2708
imp 2709 89
all 2710
imp 2711 89
* 1 2708
+ 2713 112
= 1129 2714
imp 2715 89
all 2716
imp 2717 89
imp 2718 89
imp 2712 2719
imp 2720 89
+ 1486 1
= 2722 386
imp 2723 89
all 2724
imp 2725 89
imp 2726 1471
+ 1166 112
= 2728 1158
v n19
= 169 2730
imp 2731 89
all 2732
imp 2733 89
imp 2734 351
all 2735
all 2736
s 2228
* 2738 5
s 2739
= 356 2740
imp 2741 89
all 2742
imp 2743 89
* 1 2740
+ 2745 308
= 17 2746
imp 2747 89
all 2748
imp 2749 89
imp 2750 89
imp 2744 2751
imp 2752 89
imp 2753 89
imp 2737 2754
imp 2755 89
imp 2756 89
imp 326 2757
imp 2758 89
imp 2759 89
all 2760
imp 2761 89
imp 2762 89
all 2763
imp 2764 89
= 395 2238
imp 2766 89
all 2767
imp 2768 89
+ 2243 127
= 17 2770
imp 2771 89
all 2772
imp 2773 89
imp 2774 89
imp 2769 2775
imp 2776 89
imp 2777 89
imp 2235 2778
imp 2779 89
imp 2780 89
imp 326 2781
imp 2782 89
imp 2783 89
all 2784
imp 2785 89
imp 2786 89
all 2787
imp 2788 89
imp 2789 1554
imp 2790 89
imp 2791 89
imp 2765 2792
imp 2793 89
imp 2794 89
imp 2729 2795
imp 2796 89
imp 2797 89
all 2798
imp 2799 89
imp 2800 89
all 2801
imp 2802 89
imp 2803 89
all 2804
imp 2805 89
imp 2806 89
all 2807
imp 2808 89
imp 2694 2809
imp 2810 89
imp 2727 2811
imp 2812 89
* 5 1158
s 2814
+ 2815 1
= 2816 337
imp 2817 89
all 2818
imp 2819 89
+ 342 2814
= 127 2821
imp 2822 89
all 2823
imp 2824 89
imp 2825 89
imp 2820 2826
imp 2827 89
imp 293 2828
imp 428 2829
all 2830
all 2831
imp 2832 450
imp 2833 89
imp 2834 89
imp 326 2835
imp 2836 89
imp 2837 89
all 2838
imp 2839 89
imp 2840 89
all 2841
imp 2842 89
imp 2843 2343
imp 2844 89
imp 2845 89
imp 2813 2846
imp 2847 89
imp 2848 89
imp 2721 2849
imp 2850 89
imp 2851 89
imp 2706 2852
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
imp 2866 89
all 2867
imp 2868 89
* 5 327
s 2870
+ 2871 1
= 2872 337
imp 2873 89
all 2874
imp 2875 89
+ 342 2870
= 127 2877
imp 2878 89
all 2879
imp 2880 89
imp 2881 89
imp 2876 2882
imp 2883 89
imp 293 2884
imp 428 2885
all 2886
all 2887
imp 2888 450
imp 2889 89
imp 2890 89
imp 326 2891
imp 2892 89
imp 2893 89
all 2894
imp 2895 89
imp 2896 89
all 2897
imp 2898 89
imp 2899 89
all 2900
* 5 1045
s 2902
+ 2903 1
= 2904 337
imp 2905 89
all 2906
imp 2907 89
+ 342 2902
= 127 2909
imp 2910 89
all 2911
imp 2912 89
imp 2913 89
imp 2908 2914
imp 2915 89
imp 293 2916
imp 910 2917
all 2918
all 2919
imp 2920 986
imp 2921 89
imp 2922 89
imp 326 2923
imp 2924 89
imp 2925 89
all 2926
imp 2927 89
imp 2928 89
all 2929
imp 2930 89
imp 2931 89
all 2932
imp 2933 89
spec 2151 127 2185
spec 2934 17 2935
= 2411 1166
imp 2937 89
all 2938
imp 2939 89
= 1119 1045
imp 2940 2941
+ 1166 1
= 2943 327
imp 2944 89
all 2945
imp 2946 89
imp 2947 2200
imp 2948 89
imp 2942 2949
imp 2950 89
* 1521 1129
s 2952
= 432 2953
imp 2954 89
all 2955
imp 2956 89
* 1 2953
+ 2958 112
= 1158 2959
imp 2960 89
all 2961
imp 2962 89
imp 2963 89
imp 2957 2964
imp 2965 89
+ 1167 1
= 2967 327
imp 2968 89
all 2969
imp 2970 89
imp 2971 1471
+ 1129 112
= 2973 1121
v n20
= 169 2975
imp 2976 89
all 2977
imp 2978 89
imp 2979 351
all 2980
all 2981
s 2443
* 2983 5
s 2984
= 356 2985
imp 2986 89
all 2987
imp 2988 89
* 1 2985
+ 2990 308
= 17 2991
imp 2992 89
all 2993
imp 2994 89
imp 2995 89
imp 2989 2996
imp 2997 89
imp 2998 89
imp 2982 2999
imp 3000 89
imp 3001 89
imp 326 3002
imp 3003 89
imp 3004 89
all 3005
imp 3006 89
imp 3007 89
all 3008
imp 3009 89
= 395 2454
imp 3011 89
all 3012
imp 3013 89
+ 2459 127
= 17 3015
imp 3016 89
all 3017
imp 3018 89
imp 3019 89
imp 3014 3020
imp 3021 89
imp 3022 89
imp 2450 3023
imp 3024 89
imp 3025 89
imp 326 3026
imp 3027 89
imp 3028 89
all 3029
imp 3030 89
imp 3031 89
all 3032
imp 3033 89
imp 3034 1554
imp 3035 89
imp 3036 89
imp 3010 3037
imp 3038 89
imp 3039 89
imp 2974 3040
imp 3041 89
imp 3042 89
all 3043
imp 3044 89
imp 3045 89
all 3046
imp 3047 89
imp 3048 89
all 3049
imp 3050 89
imp 3051 89
all 3052
imp 3053 89
imp 2940 3054
imp 3055 89
imp 2972 3056
imp 3057 89
* 5 1121
s 3059
+ 3060 1
= 3061 337
imp 3062 89
all 3063
imp 3064 89
+ 342 3059
= 127 3066
imp 3067 89
all 3068
imp 3069 89
imp 3070 89
imp 3065 3071
imp 3072 89
imp 293 3073
imp 428 3074
all 3075
all 3076
imp 3077 450
imp 3078 89
imp 3079 89
imp 326 3080
imp 3081 89
imp 3082 89
all 3083
imp 3084 89
imp 3085 89
all 3086
imp 3087 89
imp 3088 2343
imp 3089 89
imp 3090 89
imp 3058 3091
imp 3092 89
imp 3093 89
imp 2966 3094
imp 3095 89
imp 3096 89
imp 2951 3097
imp 3098 89
imp 3099 89
all 3100
imp 3101 89
imp 3102 89
all 3103
imp 3104 89
imp 3105 89
all 3106
imp 3107 89
imp 3108 89
all 3109
imp 3110 89
imp 3111 89
all 3112
imp 3113 89
* 433 308
* 3115 127
= 3116 82
imp 3117 89
imp 2843 3118
imp 3119 89
imp 3120 89
imp 2813 3121
imp 3122 89
imp 3123 89
imp 2721 3124
imp 3125 89
imp 3126 89
imp 2706 3127
imp 3128 89
imp 3129 89
all 3130
imp 3131 89
imp 3132 89
all 3133
imp 3134 89
imp 3135 89
all 3136
imp 3137 89
imp 3138 89
all 3139
imp 3140 89
spec 3112 82 2185
+ 396 433
= 3143 386
imp 2408 3144
= 433 0
imp 2415 3146
imp 3147 89
imp 3145 3148
imp 3149 89
imp 1049 2554
all 3151
all 3152
= 432 1055
imp 3154 89
all 3155
imp 3156 89
+ 1060 112
= 17 3158
imp 3159 89
all 3160
imp 3161 89
imp 3162 89
imp 3157 3163
imp 3164 89
imp 3165 89
imp 3153 3166
imp 3167 89
imp 3168 89
imp 326 3169
imp 3170 89
imp 3171 89
all 3172
imp 3173 89
imp 3174 89
all 3175
imp 3176 89
* 308 127
* 3178 112
= 3179 82
imp 3180 89
imp 3177 3181
imp 3182 89
imp 3183 89
imp 2538 3184
imp 3185 89
imp 3186 89
imp 2434 3187
imp 3188 89
imp 3189 89
imp 3150 3190
imp 3191 89
imp 3192 89
all 3193
imp 3194 89
imp 3195 89
all 3196
imp 3197 89
imp 3198 89
all 3199
imp 3200 89
spec 3139 112 2185
+ 433 308
= 3203 357
imp 2192 3204
= 308 0
imp 2199 3206
imp 3207 89
imp 3205 3208
imp 3209 89
= 356 2206
imp 3211 89
all 3212
imp 3213 89
+ 2211 308
= 1045 3215
imp 3216 89
all 3217
imp 3218 89
imp 3219 89
imp 3214 3220
imp 3221 89
imp 331 2327
all 3223
all 3224
= 432 360
imp 3226 89
all 3227
imp 3228 89
+ 365 112
= 17 3230
imp 3231 89
all 3232
imp 3233 89
imp 3234 89
imp 3229 3235
imp 3236 89
imp 3237 89
imp 3225 3238
imp 3239 89
imp 3240 89
imp 326 3241
imp 3242 89
imp 3243 89
all 3244
imp 3245 89
imp 3246 89
all 3247
imp 3248 89
* 127 112
* 3250 17
* 127 5
* 3252 1
= 3251 3253
imp 3254 89
imp 3249 3255
imp 3256 89
imp 3257 89
imp 2311 3258
imp 3259 89
imp 3260 89
imp 3222 3261
imp 3262 89
imp 3263 89
imp 3210 3264
imp 3265 89
imp 3266 89
all 3267
imp 3268 89
imp 3269 89
all 3270
imp 3271 89
spec 3199 17 2185
= 1114 357
imp 3274 89
all 3275
imp 3276 89
= 1696 396
imp 3277 3278
= 2404 433
imp 3280 89
all 3281
imp 3282 89
imp 3283 1112
imp 3284 89
imp 3279 3285
imp 3286 89
* 434 386
s 3288
= 395 3289
imp 3290 89
all 3291
imp 3292 89
* 1 3289
+ 3294 127
= 327 3295
imp 3296 89
all 3297
imp 3298 89
imp 3299 89
imp 3293 3300
imp 3301 89
+ 358 1
= 3303 433
imp 3304 89
all 3305
imp 3306 89
= 17 0
imp 3307 3308
= 356 2489
imp 3310 89
all 3311
imp 3312 89
+ 2494 308
= 17 3314
imp 3315 89
all 3316
imp 3317 89
imp 3318 89
imp 3313 3319
imp 3320 89
imp 3321 89
imp 2486 3322
imp 3323 89
imp 3324 89
imp 326 3325
imp 3326 89
imp 3327 89
all 3328
imp 3329 89
imp 3330 89
all 3331
imp 3332 89
* 59 433
= 3334 17
imp 3335 89
imp 461 3336
imp 3337 89
imp 3338 89
imp 1194 3339
imp 3340 89
imp 3341 89
imp 3333 3342
imp 3343 89
imp 3344 89
imp 2941 3345
imp 3346 89
imp 3347 89
all 3348
imp 3349 89
imp 3350 89
all 3351
imp 3352 89
imp 3353 89
all 3354
imp 3355 89
imp 3356 89
all 3357
imp 3358 89
imp 3277 3359
imp 3360 89
imp 3309 3361
imp 3362 89
imp 390 2917
all 3364
all 3365
= 432 399
imp 3367 89
all 3368
imp 3369 89
+ 404 112
= 17 3371
imp 3372 89
all 3373
imp 3374 89
imp 3375 89
imp 3370 3376
imp 3377 89
imp 3378 89
imp 3366 3379
imp 3380 89
imp 3381 89
imp 326 3382
imp 3383 89
imp 3384 89
all 3385
imp 3386 89
imp 3387 89
all 3388
imp 3389 89
* 586 5
* 586 1
= 3391 3392
imp 3393 89
imp 3390 3394
imp 3395 89
imp 3396 89
imp 3363 3397
imp 3398 89
imp 3399 89
imp 3302 3400
imp 3401 89
imp 3402 89
imp 3287 3403
imp 3404 89
imp 3405 89
all 3406
imp 3407 89
spec 3270 5 2185
= 2173 396
imp 3410 89
all 3411
imp 3412 89
= 307 433
imp 3413 3414
= 2188 308
imp 3416 89
all 3417
imp 3418 89
imp 3419 2200
imp 3420 89
imp 3415 3421
imp 3422 89
* 355 357
s 3424
= 432 3425
imp 3426 89
all 3427
imp 3428 89
* 1 3425
+ 3430 112
= 386 3431
imp 3432 89
all 3433
imp 3434 89
imp 3435 89
imp 3429 3436
imp 3437 89
= 1107 308
imp 3439 89
all 3440
imp 3441 89
imp 3442 1471
= 395 1488
imp 3444 89
all 3445
imp 3446 89
+ 1493 127
= 17 3448
imp 3449 89
all 3450
imp 3451 89
imp 3452 89
imp 3447 3453
imp 3454 89
imp 3455 89
imp 1485 3456
imp 3457 89
imp 3458 89
imp 326 3459
imp 3460 89
imp 3461 89
all 3462
imp 3463 89
imp 3464 89
all 3465
imp 3466 89
imp 3467 1554
imp 3468 89
imp 3469 89
imp 1157 3470
imp 3471 89
imp 3472 89
imp 2696 3473
imp 3474 89
imp 3475 89
all 3476
imp 3477 89
imp 3478 89
all 3479
imp 3480 89
imp 3481 89
all 3482
imp 3483 89
imp 3484 89
all 3485
imp 3486 89
imp 3413 3487
imp 3488 89
imp 3443 3489
imp 3490 89
= 82 82
imp 3492 89
imp 2899 3493
imp 3494 89
imp 3495 89
imp 3491 3496
imp 3497 89
imp 3498 89
imp 3438 3499
imp 3500 89
imp 3501 89
imp 3423 3502
imp 3503 89
spec 3406 1 2185
mp 3423 2185 2185
mp 3438 2185 2185
mp 3491 2185 2185
mp 2899 2185 2185
refl 82
law 3510
mp 3492 3509 3511
intro 3512
mp 3495 3508 3513
intro 3514
mp 3498 3507 3515
intro 3516
mp 3501 3506 3517
intro 3518
mp 3504 3505 3519
intro 3520
mp 3408 3409 3521
intro 3522
mp 3272 3273 3523
intro 3524
mp 3201 3202 3525
intro 3526
mp 3141 3142 3527
intro 3528
mp 3114 2185 3529
intro 3530
gen 3531
mp 2901 2936 3532
intro 3533
dne 3534
mp 2869 2185 3535
intro 3536
gen 3537
mp 2654 2690 3538
intro 3539
dne 3540
mp 2594 2185 3541
intro 3542
gen 3543
mp 2386 2403 3544
intro 3545
dne 3546
mp 2369 2185 3547
intro 3548
gen 3549
mp 2167 2187 3550
intro 3551
dne 3552
gen 3553
gen 3554
gen 3555
gen 3556
gen 3557
intro 3558
imp 2116 1367
imp 3560 89
imp 3561 89
imp 326 3562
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
imp 2150 3573
all 3574
* 5 433
s 3576
+ 3577 1
= 3578 337
imp 3579 89
all 3580
imp 3581 89
+ 342 3576
= 127 3583
imp 3584 89
all 3585
imp 3586 89
imp 3587 89
imp 3582 3588
imp 3589 89
imp 293 3590
imp 498 3591
all 3592
all 3593
imp 3594 1340
imp 3595 89
imp 3596 89
imp 326 3597
imp 3598 89
imp 3599 89
all 3600
imp 3601 89
imp 3602 89
all 3603
imp 3604 89
imp 3605 89
all 3606
imp 3607 89
ind 2150
spec 3606 51 2185
spec 2082 1 2185
mp 2082 3610 3611
intro 3612
mp 3608 3609 3613
= 169 397
imp 3615 89
all 3616
imp 3617 89
* 5 357
s 3619
+ 3620 1
= 3621 337
imp 3622 89
all 3623
imp 3624 89
+ 342 3619
= 127 3626
imp 3627 89
all 3628
imp 3629 89
imp 3630 89
imp 3625 3631
imp 3632 89
imp 293 3633
imp 3618 3634
all 3635
all 3636
* 1653 5
s 3638
= 432 3639
imp 3640 89
all 3641
imp 3642 89
* 1 3639
+ 3644 112
= 17 3645
imp 3646 89
all 3647
imp 3648 89
imp 3649 89
imp 3643 3650
imp 3651 89
imp 3652 89
imp 3637 3653
imp 3654 89
imp 3655 89
imp 326 3656
imp 3657 89
imp 3658 89
all 3659
imp 3660 89
imp 3661 89
all 3662
imp 3663 89
imp 3664 89
all 3665
imp 3666 89
* 1 17
spec 3665 3668 2185
imp 1382 3634
all 3670
all 3671
imp 3672 1401
imp 3673 89
imp 3674 89
imp 326 3675
imp 3676 89
imp 3677 89
all 3678
imp 3679 89
imp 3680 89
all 3681
imp 3682 89
* 112 433
s 3684
+ 3685 1
= 3686 3639
imp 3687 89
all 3688
imp 3689 89
+ 3644 3684
= 17 3691
imp 3692 89
all 3693
imp 3694 89
imp 3695 89
imp 3690 3696
imp 3697 89
imp 3698 89
imp 3637 3699
imp 3700 89
imp 3701 89
imp 326 3702
imp 3703 89
imp 3704 89
all 3705
imp 3706 89
imp 3707 89
all 3708
imp 3709 89
imp 3683 3710
* 5 386
s 3712
+ 3713 1
= 3714 337
imp 3715 89
all 3716
imp 3717 89
+ 342 3712
= 127 3719
imp 3720 89
all 3721
imp 3722 89
imp 3723 89
imp 3718 3724
imp 3725 89
imp 293 3726
imp 910 3727
all 3728
all 3729
imp 3730 986
imp 3731 89
imp 3732 89
imp 326 3733
imp 3734 89
imp 3735 89
all 3736
imp 3737 89
imp 3738 89
all 3739
imp 3740 89
imp 1001 3727
all 3742
all 3743
* 112 396
s 3745
+ 3746 1
= 3747 1010
imp 3748 89
all 3749
imp 3750 89
+ 1015 3745
= 17 3752
imp 3753 89
all 3754
imp 3755 89
imp 3756 89
imp 3751 3757
imp 3758 89
imp 3759 89
imp 3744 3760
imp 3761 89
imp 3762 89
imp 326 3763
imp 3764 89
imp 3765 89
all 3766
imp 3767 89
imp 3768 89
all 3769
imp 3770 89
imp 3741 3771
all 3772
spec 2146 17 2185
spec 3773 5 3774
spec 3711 1 3775
mp 2113 3776 2185
mp 2143 3669 3777
intro 3778
mp 3667 2185 3779
intro 3780
gen 3781
mp 2149 2185 3782
intro 3783
dne 3784
intro 3785
gen 3786
mp 3575 3614 3787
gen 3788
mp 2152 3559 3789
intro 3790
* 127 433
s 3792
+ 3793 1
= 3794 3639
imp 3795 89
all 3796
imp 3797 89
+ 3644 3792
= 17 3799
imp 3800 89
all 3801
imp 3802 89
imp 3803 89
imp 3798 3804
imp 3805 89
imp 3806 89
imp 3637 3807
imp 3808 89
imp 3809 89
imp 326 3810
imp 3811 89
imp 3812 89
all 3813
imp 3814 89
imp 3815 89
all 3816
imp 3817 89
= 169 358
imp 3819 89
all 3820
imp 3821 89
imp 3822 3727
all 3823
all 3824
* 308 396
s 3826
+ 3827 1
s 434
* 3829 5
s 3830
= 3828 3831
imp 3832 89
all 3833
imp 3834 89
* 1 3831
+ 3836 3826
= 17 3837
imp 3838 89
all 3839
imp 3840 89
imp 3841 89
imp 3835 3842
imp 3843 89
imp 3844 89
imp 3825 3845
imp 3846 89
imp 3847 89
imp 326 3848
imp 3849 89
imp 3850 89
all 3851
imp 3852 89
imp 3853 89
all 3854
imp 3855 89
= 7 614
imp 3857 89
all 3858
imp 3859 89
* 1 614
+ 3861 5
= 433 3862
imp 3863 89
all 3864
imp 3865 89
imp 3866 89
imp 3860 3867
imp 3868 89
imp 3869 293
imp 3822 3870
all 3871
all 3872
imp 3873 89
imp 3844 3874
imp 3875 89
imp 3876 89
all 3877
imp 3878 89
imp 3879 89
all 3880
s 397
* 3882 5
s 3883
= 432 3884
imp 3885 89
all 3886
imp 3887 89
* 1 3884
+ 3889 112
= 17 3890
imp 3891 89
all 3892
imp 3893 89
imp 3894 89
imp 3888 3895
imp 3896 89
= 169 1053
imp 3898 89
all 3899
imp 3900 89
imp 759 293
imp 3901 3902
all 3903
all 3904
imp 3905 89
imp 3897 3906
imp 3907 89
imp 3908 89
all 3909
imp 3910 89
imp 3911 89
all 3912
imp 3913 89
* 17 127
= 386 918
imp 3916 89
all 3917
imp 3918 89
imp 3919 89
imp 916 3920
imp 3921 89
imp 3922 293
imp 910 3923
all 3924
all 3925
imp 3926 89
imp 906 3927
imp 3928 89
imp 3929 89
all 3930
imp 3931 89
imp 3932 89
all 3933
imp 3934 89
all 3935
all 3936
spec 941 5 2185
spec 3937 1 3938
spec 939 251 3939
spec 3914 3915 3940
imp 3901 2885
all 3942
all 3943
* 433 357
s 3945
+ 3946 1
= 3947 3884
imp 3948 89
all 3949
imp 3950 89
+ 3889 3945
= 17 3952
imp 3953 89
all 3954
imp 3955 89
imp 3956 89
imp 3951 3957
imp 3958 89
imp 3959 89
imp 3944 3960
imp 3961 89
imp 3962 89
imp 326 3963
imp 3964 89
imp 3965 89
all 3966
imp 3967 89
imp 3968 89
all 3969
imp 3970 89
= 169 1521
imp 3972 89
all 3973
imp 3974 89
imp 3975 2917
all 3976
all 3977
* 396 386
s 3979
+ 3980 1
s 358
* 3982 5
s 3983
= 3981 3984
imp 3985 89
all 3986
imp 3987 89
* 1 3984
+ 3989 3979
= 17 3990
imp 3991 89
all 3992
imp 3993 89
imp 3994 89
imp 3988 3995
imp 3996 89
imp 3997 89
imp 3978 3998
imp 3999 89
imp 4000 89
imp 326 4001
imp 4002 89
imp 4003 89
all 4004
imp 4005 89
imp 4006 89
all 4007
imp 4008 89
= 112 319
imp 4010 89
all 4011
imp 4012 89
imp 4013 89
imp 317 4014
imp 4015 89
= 308 286
imp 4017 89
all 4018
imp 4019 89
imp 4020 89
imp 275 4021
imp 4022 89
= 308 2877
imp 4024 89
all 4025
imp 4026 89
imp 4027 89
imp 2876 4028
imp 4029 89
imp 4023 4030
imp 3901 4031
all 4032
all 4033
= 112 3952
imp 4035 89
all 4036
imp 4037 89
imp 4038 89
imp 3951 4039
imp 4040 89
imp 4041 89
imp 4034 4042
imp 4043 89
imp 4044 89
imp 4016 4045
imp 4046 89
imp 4047 89
all 4048
imp 4049 89
spec 4007 5 2185
spec 4048 1 2185
* 51 112
s 4053
= 311 4054
imp 4055 89
all 4056
imp 4057 89
* 1 4054
+ 4059 51
= 127 4060
imp 4061 89
all 4062
imp 4063 89
imp 4064 89
imp 4058 4065
imp 4066 89
= 245 434
imp 4068 89
all 4069
imp 4070 89
= 245 397
imp 4072 89
all 4073
imp 4074 89
* 51 127
s 4076
= 7 4077
imp 4078 89
all 4079
imp 4080 89
* 1 4077
+ 4082 5
= 308 4083
imp 4084 89
all 4085
imp 4086 89
imp 4087 89
imp 4081 4088
imp 4089 89
* 51 17
s 4091
= 7 4092
imp 4093 89
all 4094
imp 4095 89
* 1 4092
+ 4097 5
= 112 4098
imp 4099 89
all 4100
imp 4101 89
imp 4102 89
imp 4096 4103
imp 4104 89
imp 4090 4105
imp 4075 4106
spec 3872 0 2185
spec 4107 51 4108
spec 249 308 2185
mp 4071 4109 4110
mp 4067 4111 2185
mp 326 2185 4112
= 5 396
imp 4114 89
* 335 308
s 4116
= 3714 4117
imp 4118 89
all 4119
imp 4120 89
* 1 4117
+ 4122 3712
= 433 4123
imp 4124 89
all 4125
imp 4126 89
imp 4127 89
imp 4121 4128
imp 4129 89
+ 335 1
= 4131 358
imp 4132 89
all 4133
imp 4134 89
s 251
+ 4136 1
= 4137 1053
imp 4138 89
all 4139
imp 4140 89
* 4136 433
s 4142
= 7 4143
imp 4144 89
all 4145
imp 4146 89
* 1 4143
+ 4148 5
= 396 4149
imp 4150 89
all 4151
imp 4152 89
imp 4153 89
imp 4147 4154
imp 4155 89
* 4136 127
s 4157
= 7 4158
imp 4159 89
all 4160
imp 4161 89
* 1 4158
+ 4163 5
= 308 4164
imp 4165 89
all 4166
imp 4167 89
imp 4168 89
imp 4162 4169
imp 4170 89
imp 4156 4171
imp 4141 4172
* 1 357
imp 925 3869
imp 3975 4175
all 4176
spec 4177 6 2185
spec 4173 4174 4178
= 432 5
imp 4180 89
all 4181
imp 4182 89
= 4137 6
imp 4184 89
all 4185
imp 4186 89
imp 4183 4187
spec 175 6 2185
spec 4188 396 4189
mp 428 4190 2185
mp 4135 4179 4191
= 432 386
imp 4193 89
all 4194
imp 4195 89
= 2872 4143
imp 4197 89
all 4198
imp 4199 89
+ 4148 2870
= 396 4201
imp 4202 89
all 4203
imp 4204 89
imp 4205 89
imp 4200 4206
imp 4207 89
imp 2384 4208
imp 4196 4209
* 335 396
s 4211
= 2904 4212
imp 4213 89
all 4214
imp 4215 89
* 1 4212
+ 4217 2902
= 357 4218
imp 4219 89
all 4220
imp 4221 89
imp 4222 89
imp 4216 4223
imp 4224 89
imp 925 4225
imp 331 4226
all 4227
spec 4228 5 2185
spec 4210 1 4229
mp 428 4230 2185
all 4177
imp 1927 958
all 4233
all 4234
= 432 1053
imp 4236 89
all 4237
imp 4238 89
imp 852 2384
imp 4239 4240
imp 4235 4241
* 168 386
s 4243
= 7 4244
imp 4245 89
all 4246
imp 4247 89
* 1 4244
+ 4249 5
= 327 4250
imp 4251 89
all 4252
imp 4253 89
imp 4254 89
imp 4248 4255
imp 4256 89
imp 4257 925
imp 1593 4258
all 4259
all 4260
imp 3869 925
imp 3975 4262
imp 4261 4263
all 4264
* 168 327
s 4266
= 7 4267
imp 4268 89
all 4269
imp 4270 89
* 1 4267
+ 4272 5
= 1045 4273
imp 4274 89
all 4275
imp 4276 89
imp 4277 89
imp 4271 4278
imp 4279 89
imp 4280 957
imp 744 4281
all 4282
all 4283
imp 759 957
imp 965 4285
imp 4284 4286
all 4287
all 4288
* 168 1045
s 4290
= 7 4291
imp 4292 89
all 4293
imp 4294 89
* 1 4291
+ 4296 5
= 1166 4297
imp 4298 89
all 4299
imp 4300 89
imp 4301 89
imp 4295 4302
imp 4303 89
= 327 752
imp 4305 89
all 4306
imp 4307 89
imp 4308 89
imp 750 4309
imp 4310 89
imp 4304 4311
imp 744 4312
all 4313
all 4314
= 357 871
imp 4316 89
all 4317
imp 4318 89
imp 4319 89
imp 869 4320
imp 4321 89
imp 4322 4257
imp 965 4323
imp 4315 4324
all 4325
all 4326
all 4327
* 168 1166
s 4329
= 7 4330
imp 4331 89
all 4332
imp 4333 89
* 1 4330
+ 4335 5
= 1129 4336
imp 4337 89
all 4338
imp 4339 89
imp 4340 89
imp 4334 4341
imp 4342 89
imp 4343 759
imp 744 4344
all 4345
all 4346
imp 972 4280
imp 965 4348
imp 4347 4349
all 4350
all 4351
all 4352
all 4353
= 1158 950
imp 4355 89
all 4356
imp 4357 89
imp 4358 89
imp 948 4359
imp 4360 89
imp 4361 759
imp 744 4362
all 4363
all 4364
= 1166 752
imp 4366 89
all 4367
imp 4368 89
imp 4369 89
imp 750 4370
imp 4371 89
imp 972 4372
imp 965 4373
imp 4365 4374
all 4375
all 4376
all 4377
all 4378
all 4379
spec 981 308 2185
spec 4380 127 4381
spec 4354 112 4382
spec 4328 17 4383
spec 4289 397 4384
spec 4265 5 4385
spec 4242 1 4386
mp 4232 4387 2185
mp 3822 4388 2185
mp 293 4389 2185
mp 3869 4231 4390
mp 4130 4192 4391
intro 4392
= 25 357
imp 4394 89
all 4395
imp 4396 89
= 17 1
imp 4398 89
imp 4399 4183
imp 121 4400
spec 210 5 2185
spec 4401 396 4402
= 432 6
imp 4404 89
all 4405
imp 4406 89
imp 4407 121
spec 544 5 2185
spec 4408 396 4409
mp 3822 4410 2185
mp 4397 4403 4411
mp 4115 4412 2185
mp 428 4393 4413
mp 3726 2185 4414
intro 4415
* 17 327
s 4417
+ 4418 1
s 6
* 4420 127
s 4421
= 4419 4422
imp 4423 89
all 4424
imp 4425 89
* 1 4422
+ 4427 4417
= 308 4428
imp 4429 89
all 4430
imp 4431 89
imp 4432 89
imp 4426 4433
imp 4434 89
= 1 17
refl 5
law 4437
subst 4436 5 396 2185 4438
* 1931 127
s 4440
= 2872 4441
imp 4442 89
all 4443
imp 4444 89
* 1 4441
+ 4446 2870
= 308 4447
imp 4448 89
all 4449
imp 4450 89
imp 4451 89
imp 4445 4452
imp 4453 89
* 358 112
s 4455
= 7 4456
imp 4457 89
all 4458
imp 4459 89
* 1 4456
+ 4461 5
= 127 4462
imp 4463 89
all 4464
imp 4465 89
imp 4466 89
imp 4460 4467
imp 4468 89
= 1107 4456
imp 4470 89
all 4471
imp 4472 89
+ 4461 396
= 127 4474
imp 4475 89
all 4476
imp 4477 89
imp 4478 89
imp 4473 4479
imp 4480 89
* 1053 127
s 4482
= 3303 4483
imp 4484 89
all 4485
imp 4486 89
* 1 4483
+ 4488 357
= 308 4489
imp 4490 89
all 4491
imp 4492 89
imp 4493 89
imp 4487 4494
imp 4495 89
= 7 4483
imp 4497 89
all 4498
imp 4499 89
+ 4488 5
= 308 4501
imp 4502 89
all 4503
imp 4504 89
imp 4505 89
imp 4500 4506
imp 4507 89
= 396 1
imp 4508 4509
imp 4496 4510
* 1521 308
s 4512
= 169 4513
imp 4514 89
all 4515
imp 4516 89
* 1 4513
+ 4518 17
= 433 4519
imp 4520 89
all 4521
imp 4522 89
imp 4523 89
imp 4517 4524
imp 4525 89
= 7 4513
imp 4527 89
all 4528
imp 4529 89
+ 4518 5
= 433 4531
imp 4532 89
all 4533
imp 4534 89
imp 4535 89
imp 4530 4536
imp 4537 89
imp 4538 104
imp 4526 4539
all 4540
= 169 2371
imp 4542 89
all 4543
imp 4544 89
+ 2376 17
= 396 4546
imp 4547 89
all 4548
imp 4549 89
imp 4550 89
imp 4545 4551
imp 4552 89
imp 2384 104
imp 4553 4554
all 4555
all 4556
= 357 695
imp 4558 89
all 4559
imp 4560 89
imp 4561 89
imp 693 4562
imp 4563 89
= 357 845
imp 4565 89
all 4566
imp 4567 89
imp 4568 89
imp 844 4569
imp 4570 89
imp 4571 104
imp 4564 4572
all 4573
all 4574
all 4575
spec 858 112 2185
spec 4576 17 4577
spec 4557 396 4578
spec 4541 433 4579
spec 4511 1 4580
* 358 308
s 4582
= 1107 4583
imp 4584 89
all 4585
imp 4586 89
* 1 4583
+ 4588 396
= 433 4589
imp 4590 89
all 4591
imp 4592 89
imp 4593 89
imp 4587 4594
imp 4595 89
= 3303 358
imp 4597 89
all 4598
imp 4599 89
= 2220 1053
imp 4601 89
all 4602
imp 4603 89
* 1053 433
s 4605
= 7 4606
imp 4607 89
all 4608
imp 4609 89
* 1 4606
+ 4611 5
= 396 4612
imp 4613 89
all 4614
imp 4615 89
imp 4616 89
imp 4610 4617
imp 4618 89
imp 4619 4508
imp 4604 4620
spec 4177 396 2185
spec 4621 433 4622
spec 92 397 2185
mp 4600 4623 4624
mp 4596 4625 2185
mp 4481 4581 4626
= 169 658
imp 4628 89
all 4629
imp 4630 89
* 1 658
+ 4632 17
= 308 4633
imp 4634 89
all 4635
imp 4636 89
imp 4637 89
imp 4631 4638
imp 4639 89
subst 4640 5 396 2185 2185
mp 4469 4627 4641
subst 4454 433 1 4642 2185
subst 4435 396 5 4439 4643
mp 3726 2185 4644
intro 4645
mp 4115 4416 4646
intro 4647
dne 4648
intro 4649
intro 4650
gen 4651
gen 4652
mp 3825 2185 4653
mp 3844 4654 2185
intro 4655
mp 3847 4113 4656
intro 4657
mp 3850 4052 4658
intro 4659
mp 4050 4051 4660
intro 4661
intro 4662
mp 3873 2185 2185
intro 4664
intro 4665
mp 3875 2185 4666
intro 4667
dne 4668
mp 3873 4663 4669
intro 4670
mp 3844 2185 2185
intro 4672
intro 4673
mp 3875 2185 4674
intro 4675
dne 4676
mp 3844 4671 4677
intro 4678
mp 3876 4679 2185
mp 4009 2185 4680
intro 4681
gen 4682
mp 3878 2185 4683
intro 4684
dne 4685
mp 3971 2185 4686
intro 4687
gen 4688
mp 3881 3941 4689
intro 4690
dne 4691
intro 4692
mp 906 2185 2185
intro 4694
intro 4695
mp 2103 2185 4696
intro 4697
dne 4698
mp 906 4693 4699
intro 4700
mp 2102 2185 2185
intro 4702
intro 4703
mp 2103 2185 4704
intro 4705
dne 4706
mp 2102 4701 4707
intro 4708
mp 2104 2185 2185
intro 4710
intro 4711
mp 2106 2185 4712
intro 4713
dne 4714
mp 2104 4709 4715
intro 4716
mp 326 2185 2185
intro 4718
intro 4719
mp 2106 2185 4720
intro 4721
dne 4722
mp 326 4717 4723
intro 4724
mp 2107 4725 2185
mp 3856 2185 4726
intro 4727
gen 4728
mp 2109 2185 4729
intro 4730
dne 4731
mp 3818 2185 4732
intro 4733
gen 4734
mp 2112 2185 4735
intro 4736
dne 4737
intro 4738
gen 4739
gen 4740
gen 4741
mp 2147 3791 4742
intro 4743
= 51 319
imp 4745 89
all 4746
imp 4747 89
imp 4748 89
imp 317 4749
imp 4750 89
= 51 286
imp 4752 89
all 4753
imp 4754 89
imp 4755 89
imp 275 4756
imp 4757 89
* 5 127
s 4759
+ 4760 1
= 4761 337
imp 4762 89
all 4763
imp 4764 89
+ 342 4759
= 51 4766
imp 4767 89
all 4768
imp 4769 89
imp 4770 89
imp 4765 4771
imp 4772 89
imp 4758 4773
imp 498 4774
all 4775
all 4776
imp 4751 89
imp 4777 4778
imp 4779 89
imp 4780 89
imp 4751 4781
imp 4782 89
imp 4783 89
all 4784
imp 4785 89
spec 2080 51 2185
* 51 51
s 4788
= 311 4789
imp 4790 89
all 4791
imp 4792 89
* 1 4789
+ 4794 51
= 51 4795
imp 4796 89
all 4797
imp 4798 89
imp 4799 89
imp 4793 4800
imp 4801 89
* 168 51
s 4803
= 7 4804
imp 4805 89
all 4806
imp 4807 89
* 1 4804
+ 4809 5
= 51 4810
imp 4811 89
all 4812
imp 4813 89
imp 4814 89
imp 4808 4815
imp 4816 89
* 5 112
s 4818
+ 4819 1
* 335 51
s 4821
= 4820 4822
imp 4823 89
all 4824
imp 4825 89
* 1 4822
+ 4827 4818
= 51 4828
imp 4829 89
all 4830
imp 4831 89
imp 4832 89
imp 4826 4833
imp 4834 89
imp 4817 4835
imp 498 4836
all 4837
all 4838
imp 4802 89
imp 4839 4840
imp 4841 89
imp 4842 89
imp 4802 4843
imp 4844 89
spec 4784 51 2185
+ 310 0
= 4847 4789
spec 4791 0 2185
= 4847 1
+ 51 51
= 1 4789
= 4789 1
= 1 4851
= 4851 1
+ 51 0
s 4856
= 4857 193
add0 51
law 4859
refl 4857
law 4861
subst 4858 4856 51 4860 4862
addS 51 0
law 4864
subst 4855 4857 310 4863 4865
refl 4851
law 4867
subst 4854 4851 310 4866 4868
= 4789 193
spec 56 51 2185
refl 4789
law 4872
subst 4870 4788 51 4871 4873
subst 4853 310 4851 4869 4874
subst 4852 4789 4851 4875 4873
+ 4851 0
add0 4851
law 4878
+ 1 0
= 4847 4880
refl 4847
law 4882
subst 4881 310 4851 4869 4883
subst 4850 4877 4851 4879 4884
subst 4850 4851 4789 4876 4885
mp 4848 4849 4886
intro 4887
mp 4793 2185 4888
* 0 4789
+ 4890 51
= 51 4891
spec 4797 0 2185
= 1 4891
= 4891 1
+ 0 51
spec 3 51 2185
+ 1 51
= 4891 4898
= 4890 1
* 0 4851
spec 49 4851 2185
= 4890 48
refl 4890
law 4904
subst 4903 4789 4851 4875 4905
subst 4900 4901 0 4902 4906
refl 4891
law 4908
subst 4899 4890 0 4907 4909
subst 4895 4896 51 4897 4910
subst 4894 4891 51 4911 4909
mp 4892 4893 4912
intro 4913
mp 4799 4889 4914
intro 4915
mp 4802 2185 4916
= 169 17
imp 4918 89
all 4919
imp 4920 89
spec 181 5 2185
= 2 17
imp 4923 89
all 4924
imp 4925 89
= 432 0
imp 4927 89
all 4928
imp 4929 89
imp 97 4183
imp 4930 4931
= 395 17
imp 4933 89
all 4934
imp 4935 89
= 395 5
imp 4937 89
all 4938
imp 4939 89
imp 108 4940
imp 4936 4941
all 4942
spec 125 6 2185
spec 4943 0 4944
spec 4932 5 4945
mp 498 4946 2185
spec 97 5 2185
mp 4926 4947 4948
mp 4921 4922 4949
intro 4950
dne 4951
intro 4952
intro 4953
gen 4954
gen 4955
mp 4839 2185 4956
mp 4802 4957 4916
intro 4958
mp 4842 4917 4959
intro 4960
mp 4845 4846 4961
intro 4962
mp 4786 4787 4963
intro 4964
gen 4965
mp 2083 4744 4966
intro 4967
= 4137 17
imp 4969 89
all 4970
imp 4971 89
imp 4972 191
= 25 251
imp 4974 89
all 4975
imp 4976 89
= 1043 434
= 356 1933
imp 4979 89
all 4980
imp 4981 89
+ 1938 308
= 17 4983
imp 4984 89
all 4985
imp 4986 89
imp 4987 89
imp 4982 4988
imp 4989 89
imp 4990 89
imp 1930 4991
imp 4992 89
imp 4993 89
imp 326 4994
imp 4995 89
imp 4996 89
all 4997
imp 4998 89
imp 4999 89
all 5000
imp 5001 89
imp 5002 1745
imp 5003 89
imp 5004 89
imp 4978 5005
imp 5006 89
imp 5007 89
all 5008
imp 5009 89
imp 5010 89
all 5011
imp 5012 89
imp 5013 89
all 5014
imp 5015 89
imp 5016 89
all 5017
imp 5018 89
imp 4977 5019
imp 5020 89
imp 4973 5021
imp 5022 89
imp 5023 89
all 5024
imp 5025 89
all 5026
imp 2051 5027
all 5028
imp 517 191
= 25 0
imp 5031 89
all 5032
imp 5033 89
= 1043 0
= 356 313
imp 5036 89
all 5037
imp 5038 89
+ 318 308
= 17 5040
imp 5041 89
all 5042
imp 5043 89
imp 5044 89
imp 5039 5045
imp 5046 89
imp 5047 89
imp 501 5048
imp 5049 89
imp 5050 89
imp 326 5051
imp 5052 89
imp 5053 89
all 5054
imp 5055 89
imp 5056 89
all 5057
imp 5058 89
imp 5059 1745
imp 5060 89
imp 5061 89
imp 5035 5062
imp 5063 89
imp 5064 89
all 5065
imp 5066 89
imp 5067 89
all 5068
imp 5069 89
imp 5070 89
all 5071
imp 5072 89
imp 5073 89
all 5074
imp 5075 89
imp 5034 5076
imp 5077 89
imp 5030 5078
imp 5079 89
imp 5080 89
all 5081
imp 5082 89
all 5083
ind 2051
imp 521 305
imp 216 89
all 5087
imp 5088 89
= 307 0
imp 5059 470
imp 5091 89
imp 5092 89
imp 5090 5093
imp 5094 89
imp 5095 89
all 5096
imp 5097 89
imp 5098 89
all 5099
imp 5100 89
imp 5101 89
all 5102
imp 5103 89
imp 5104 89
all 5105
imp 5106 89
imp 5089 5107
imp 5108 89
imp 5086 5109
imp 5110 89
spec 5081 0 2185
imp 521 5111
spec 493 0 2185
spec 5113 1 5114
= 0 1
imp 5116 89
imp 5117 521
imp 97 5118
spec 210 0 2185
spec 5119 1 5120
spec 97 1 2185
mp 97 5121 5122
refl 0
law 5124
subst 191 0 1 2185 5125
mp 191 2185 5126
intro 5127
mp 5117 5123 5128
mp 521 5115 5129
mp 5111 5112 5130
intro 5131
mp 5083 2185 5132
intro 5133
imp 521 1241
imp 5059 1890
imp 5136 89
imp 5137 89
imp 5090 5138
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
imp 5089 5152
imp 5153 89
imp 5135 5154
imp 5155 89
spec 5081 51 2185
= 1 5
refl 1
law 5159
subst 5158 1 0 2185 5160
spec 1322 0 2185
subst 5156 0 1 5161 5162
mp 5156 5157 5163
intro 5164
mp 5083 2185 5165
intro 5166
mp 192 5134 5167
intro 5168
dne 5169
gen 5170
mp 5084 5085 5171
spec 198 1 2185
mp 192 5173 2185
= 1983 112
imp 5175 89
all 5176
imp 5177 89
imp 5178 191
= 113 394
imp 5180 89
all 5181
imp 5182 89
= 1781 397
imp 2017 1858
imp 5185 89
imp 5186 89
imp 5184 5187
imp 5188 89
imp 5189 89
all 5190
imp 5191 89
imp 5192 89
all 5193
imp 5194 89
imp 5195 89
all 5196
imp 5197 89
imp 5198 89
all 5199
imp 5200 89
imp 5183 5201
imp 5202 89
imp 5179 5203
imp 5204 89
imp 5205 89
all 5206
imp 5207 89
imp 4936 191
= 1043 396
imp 1806 1745
imp 5211 89
imp 5212 89
imp 5210 5213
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
imp 5224 89
all 5225
imp 5226 89
imp 2156 5227
imp 5228 89
imp 5209 5229
imp 5230 89
imp 5231 89
all 5232
= 356 17
imp 5234 89
all 5235
imp 5236 89
imp 5237 191
= 1043 357
imp 1513 1745
imp 5240 89
imp 5241 89
imp 5239 5242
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
imp 5253 89
all 5254
imp 5255 89
imp 2171 5256
imp 5257 89
imp 5238 5258
imp 5259 89
imp 5260 89
all 5261
imp 5262 89
spec 5263 1 2185
= 1654 127
imp 5265 89
all 5266
imp 5267 89
imp 5268 191
= 128 355
imp 5270 89
all 5271
imp 5272 89
= 1477 358
imp 1695 2631
imp 5275 89
imp 5276 89
imp 5274 5277
imp 5278 89
imp 5279 89
all 5280
imp 5281 89
imp 5282 89
all 5283
imp 5284 89
imp 5285 89
all 5286
imp 5287 89
imp 5288 89
all 5289
imp 5290 89
imp 5273 5291
imp 5292 89
imp 5269 5293
imp 5294 89
imp 5295 89
all 5296
imp 5297 89
= 356 251
imp 5299 89
all 5300
imp 5301 89
imp 5302 191
= 432 308
imp 5304 89
all 5305
imp 5306 89
= 1922 357
imp 1513 1961
imp 5309 89
imp 5310 89
imp 5308 5311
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
imp 5322 89
all 5323
imp 5324 89
imp 5307 5325
imp 5326 89
imp 5303 5327
imp 5328 89
imp 5329 89
all 5330
= 2595 17
imp 5332 89
all 5333
imp 5334 89
imp 5335 191
= 25 433
imp 5337 89
all 5338
imp 5339 89
= 1043 386
imp 2628 1745
imp 5342 89
imp 5343 89
imp 5341 5344
imp 5345 89
imp 5346 89
all 5347
imp 5348 89
imp 5349 89
all 5350
imp 5351 89
imp 5352 89
all 5353
imp 5354 89
imp 5355 89
all 5356
imp 5357 89
imp 5340 5358
imp 5359 89
imp 5336 5360
imp 5361 89
imp 5362 89
all 5363
imp 5364 89
spec 5365 6 2185
+ 3829 1
= 5367 308
imp 5368 89
all 5369
imp 5370 89
imp 5371 191
= 2173 434
imp 5373 89
all 5374
imp 5375 89
= 2695 1053
= 169 2487
imp 5378 89
all 5379
imp 5380 89
imp 5381 351
all 5382
all 5383
s 1167
* 5385 5
s 5386
= 356 5387
imp 5388 89
all 5389
imp 5390 89
* 1 5387
+ 5392 308
= 17 5393
imp 5394 89
all 5395
imp 5396 89
imp 5397 89
imp 5391 5398
imp 5399 89
imp 5400 89
imp 5384 5401
imp 5402 89
imp 5403 89
imp 326 5404
imp 5405 89
imp 5406 89
all 5407
imp 5408 89
imp 5409 89
all 5410
imp 5411 89
imp 3467 1628
imp 5413 89
imp 5414 89
imp 5412 5415
imp 5416 89
imp 5417 89
imp 5377 5418
imp 5419 89
imp 5420 89
all 5421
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
imp 5376 5432
imp 5433 89
imp 5372 5434
imp 5435 89
imp 5436 89
all 5437
imp 5438 89
imp 5268 216
imp 1548 1702
imp 5441 89
imp 5442 89
imp 1695 5443
imp 5444 89
imp 5445 89
imp 5274 5446
imp 5447 89
imp 5448 89
all 5449
imp 5450 89
imp 5451 89
all 5452
imp 5453 89
imp 5454 89
all 5455
imp 5456 89
imp 5457 89
all 5458
imp 5459 89
imp 5273 5460
imp 5461 89
imp 5440 5462
imp 5463 89
spec 5437 8 2185
= 5367 5
imp 5466 89
all 5467
imp 5468 89
= 18 0
imp 5469 5470
= 8 434
imp 5472 89
all 5473
imp 5474 89
= 307 1053
* 59 3203
= 5477 17
imp 5478 89
imp 461 5479
imp 5480 89
imp 5481 89
imp 424 5482
imp 5483 89
imp 5484 89
imp 5412 5485
imp 5486 89
imp 5487 89
imp 5476 5488
imp 5489 89
imp 5490 89
all 5491
imp 5492 89
imp 5493 89
all 5494
imp 5495 89
imp 5496 89
all 5497
imp 5498 89
imp 5499 89
all 5500
imp 5501 89
imp 5475 5502
imp 5503 89
imp 5471 5504
imp 5505 89
= 1 127
refl 112
law 5508
subst 5507 112 168 2185 5509
= 356 112
imp 5511 89
all 5512
imp 5513 89
imp 5514 1471
= 113 308
imp 5516 89
all 5517
imp 5518 89
imp 1513 1833
imp 5520 89
imp 5521 89
imp 2193 5522
imp 5523 89
imp 5524 89
all 5525
imp 5526 89
imp 5527 89
all 5528
imp 5529 89
imp 5530 89
all 5531
imp 5532 89
imp 5533 89
all 5534
imp 5535 89
imp 5519 5536
imp 5537 89
imp 5515 5538
imp 5539 89
imp 2599 3308
imp 1548 3339
imp 5542 89
imp 5543 89
imp 2628 5544
imp 5545 89
imp 5546 89
imp 2409 5547
imp 5548 89
imp 5549 89
all 5550
imp 5551 89
imp 5552 89
all 5553
imp 5554 89
imp 5555 89
all 5556
imp 5557 89
imp 5558 89
all 5559
imp 5560 89
imp 2604 5561
imp 5562 89
imp 5541 5563
imp 5564 89
= 2595 394
imp 5566 89
all 5567
imp 5568 89
imp 5569 191
= 395 433
imp 5571 89
all 5572
imp 5573 89
= 1588 386
imp 2628 1631
imp 5576 89
imp 5577 89
imp 5575 5578
imp 5579 89
imp 5580 89
all 5581
imp 5582 89
imp 5583 89
all 5584
imp 5585 89
imp 5586 89
all 5587
imp 5588 89
imp 5589 89
all 5590
imp 5591 89
imp 5574 5592
imp 5593 89
imp 5570 5594
imp 5595 89
= 5367 394
imp 5597 89
all 5598
imp 5599 89
imp 5600 5031
= 395 434
imp 5602 89
all 5603
imp 5604 89
= 1588 1053
+ 433 127
* 59 5607
= 5608 17
imp 5609 89
imp 461 5610
imp 5611 89
imp 5612 89
imp 1624 5613
imp 5614 89
imp 5615 89
imp 5412 5616
imp 5617 89
imp 5618 89
imp 5606 5619
imp 5620 89
imp 5621 89
all 5622
imp 5623 89
imp 5624 89
all 5625
imp 5626 89
imp 5627 89
all 5628
imp 5629 89
imp 5630 89
all 5631
imp 5632 89
imp 5605 5633
imp 5634 89
imp 5601 5635
imp 5636 89
imp 5596 5637
imp 5565 5638
= 1107 355
imp 5640 89
all 5641
imp 5642 89
imp 5643 191
= 356 396
imp 5645 89
all 5646
imp 5647 89
+ 358 112
= 5649 327
= 395 1670
imp 5651 89
all 5652
imp 5653 89
+ 1675 127
= 17 5655
imp 5656 89
all 5657
imp 5658 89
imp 5659 89
imp 5654 5660
imp 5661 89
imp 5662 89
imp 1667 5663
imp 5664 89
imp 5665 89
imp 326 5666
imp 5667 89
imp 5668 89
all 5669
imp 5670 89
imp 5671 89
all 5672
imp 5673 89
imp 5674 1628
imp 5675 89
imp 5676 89
imp 1157 5677
imp 5678 89
imp 5679 89
imp 5650 5680
imp 5681 89
imp 5682 89
all 5683
imp 5684 89
imp 5685 89
all 5686
imp 5687 89
imp 5688 89
all 5689
imp 5690 89
imp 5691 89
all 5692
imp 5693 89
imp 5648 5694
imp 5695 89
imp 5644 5696
imp 5697 89
+ 3882 1
= 5699 355
imp 5700 89
all 5701
imp 5702 89
imp 5703 216
= 356 397
imp 5705 89
all 5706
imp 5707 89
= 5649 1521
= 169 2236
imp 5710 89
all 5711
imp 5712 89
imp 5713 351
all 5714
all 5715
s 1130
* 5717 5
s 5718
= 356 5719
imp 5720 89
all 5721
imp 5722 89
* 1 5719
+ 5724 308
= 17 5725
imp 5726 89
all 5727
imp 5728 89
imp 5729 89
imp 5723 5730
imp 5731 89
imp 5732 89
imp 5716 5733
imp 5734 89
imp 5735 89
imp 326 5736
imp 5737 89
imp 5738 89
all 5739
imp 5740 89
imp 5741 89
all 5742
imp 5743 89
imp 5674 1702
imp 5745 89
imp 5746 89
imp 5744 5747
imp 5748 89
imp 5749 89
imp 5709 5750
imp 5751 89
imp 5752 89
all 5753
imp 5754 89
imp 5755 89
all 5756
imp 5757 89
imp 5758 89
all 5759
imp 5760 89
imp 5761 89
all 5762
imp 5763 89
imp 5708 5764
imp 5765 89
imp 5704 5766
imp 5767 89
imp 5698 5768
imp 3491 5769
all 5770
= 3303 112
imp 5772 89
all 5773
imp 5774 89
imp 5775 1471
= 113 357
imp 5777 89
all 5778
imp 5779 89
= 1781 1045
imp 3333 1833
imp 5782 89
imp 5783 89
imp 5781 5784
imp 5785 89
imp 5786 89
all 5787
imp 5788 89
imp 5789 89
all 5790
imp 5791 89
imp 5792 89
all 5793
imp 5794 89
imp 5795 89
all 5796
imp 5797 89
imp 5780 5798
imp 5799 89
imp 5776 5800
imp 5801 89
= 3303 251
imp 5803 89
all 5804
imp 5805 89
imp 5806 191
= 432 357
imp 5808 89
all 5809
imp 5810 89
= 1922 1045
imp 3333 1961
imp 5813 89
imp 5814 89
imp 5812 5815
imp 5816 89
imp 5817 89
all 5818
imp 5819 89
imp 5820 89
all 5821
imp 5822 89
imp 5823 89
all 5824
imp 5825 89
imp 5826 89
all 5827
imp 5828 89
imp 5811 5829
imp 5830 89
imp 5807 5831
imp 5832 89
+ 3982 1
= 5834 251
imp 5835 89
all 5836
imp 5837 89
imp 5838 216
= 432 358
imp 5840 89
all 5841
imp 5842 89
= 1922 1486
= 169 2452
imp 5845 89
all 5846
imp 5847 89
imp 5848 351
all 5849
all 5850
s 2487
* 5852 5
s 5853
= 356 5854
imp 5855 89
all 5856
imp 5857 89
* 1 5854
+ 5859 308
= 17 5860
imp 5861 89
all 5862
imp 5863 89
imp 5864 89
imp 5858 5865
imp 5866 89
imp 5867 89
imp 5851 5868
imp 5869 89
imp 5870 89
imp 326 5871
imp 5872 89
imp 5873 89
all 5874
imp 5875 89
imp 5876 89
all 5877
imp 5878 89
imp 5879 2020
imp 5880 89
imp 5881 89
imp 5844 5882
imp 5883 89
imp 5884 89
all 5885
imp 5886 89
imp 5887 89
all 5888
imp 5889 89
imp 5890 89
all 5891
imp 5892 89
imp 5893 89
all 5894
imp 5895 89
imp 5843 5896
imp 5897 89
imp 5839 5898
imp 5899 89
imp 5833 5900
imp 5802 5901
all 5902
all 5903
spec 2046 127 2185
spec 5904 17 5905
spec 5771 5 5906
spec 5639 1 5907
mp 5540 5908 2185
mp 5329 5909 2185
subst 5506 168 112 5510 5910
mp 5464 5465 5911
intro 5912
mp 5439 2185 5913
intro 5914
gen 5915
mp 5331 5366 5916
intro 5917
dne 5918
mp 5298 2185 5919
intro 5920
gen 5921
mp 5233 5264 5922
intro 5923
dne 5924
mp 5208 2185 5925
intro 5926
gen 5927
mp 196 5174 5928
intro 5929
dne 5930
mp 5026 2185 5931
intro 5932
= 4131 5
imp 5934 89
all 5935
imp 5936 89
imp 5937 1241
= 8 168
imp 5939 89
all 5940
imp 5941 89
= 307 355
imp 3975 351
all 5944
all 5945
= 356 3984
imp 5947 89
all 5948
imp 5949 89
+ 3989 308
= 17 5951
imp 5952 89
all 5953
imp 5954 89
imp 5955 89
imp 5950 5956
imp 5957 89
imp 5958 89
imp 5946 5959
imp 5960 89
imp 5961 89
imp 326 5962
imp 5963 89
imp 5964 89
all 5965
imp 5966 89
imp 5967 89
all 5968
imp 5969 89
imp 5970 1890
imp 5971 89
imp 5972 89
imp 5943 5973
imp 5974 89
imp 5975 89
all 5976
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
imp 5942 5987
imp 5988 89
imp 5938 5989
imp 5990 89
spec 5024 51 2185
= 4137 5
imp 5993 89
all 5994
imp 5995 89
imp 5996 1241
= 8 251
imp 5998 89
all 5999
imp 6000 89
= 307 434
imp 5002 1890
imp 6003 89
imp 6004 89
imp 6002 6005
imp 6006 89
imp 6007 89
all 6008
imp 6009 89
imp 6010 89
all 6011
imp 6012 89
imp 6013 89
all 6014
imp 6015 89
imp 6016 89
all 6017
imp 6018 89
imp 6001 6019
imp 6020 89
imp 5997 6021
imp 6022 89
spec 1322 6 2185
subst 6023 0 1 5161 6024
mp 5991 5992 6025
intro 6026
mp 5026 2185 6027
intro 6028
mp 192 5933 6029
intro 6030
dne 6031
gen 6032
intro 6033
gen 6034
mp 5029 5172 6035
mp 2052 4968 6036
intro 6037
imp 1775 89
= 112 17
imp 6040 89
= 17 112
imp 6042 89
= 112 1
imp 6044 89
imp 6045 4940
imp 863 6046
spec 210 17 2185
spec 6047 112 6048
= 356 5
imp 6050 89
all 6051
imp 6052 89
imp 6053 89
= 8 308
imp 6055 89
all 6056
imp 6057 89
imp 6054 6058
spec 1326 112 2185
spec 6059 17 6060
mp 6039 6061 2185
mp 1780 6049 6062
= 1 112
refl 17
law 6065
subst 6064 17 112 2185 6066
mp 6040 2185 6067
intro 6068
mp 6043 6063 6069
imp 1658 5470
imp 1624 5482
imp 6072 89
imp 6073 89
imp 1695 6074
imp 6075 89
imp 6076 89
imp 1660 6077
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
imp 6088 89
all 6089
imp 6090 89
imp 795 6091
imp 6092 89
imp 6071 6093
imp 6094 89
imp 1582 1471
imp 1624 1554
imp 6097 89
imp 6098 89
imp 1513 6099
imp 6100 89
imp 6101 89
imp 1589 6102
imp 6103 89
imp 6104 89
all 6105
imp 6106 89
imp 6107 89
all 6108
imp 6109 89
imp 6110 89
all 6111
imp 6112 89
imp 6113 89
all 6114
imp 6115 89
imp 1587 6116
imp 6117 89
imp 6096 6118
imp 6119 89
imp 1470 3308
imp 1513 5544
imp 6122 89
imp 6123 89
imp 1478 6124
imp 6125 89
imp 6126 89
all 6127
imp 6128 89
imp 6129 89
all 6130
imp 6131 89
imp 6132 89
all 6133
imp 6134 89
imp 6135 89
all 6136
imp 6137 89
imp 1476 6138
imp 6139 89
imp 6121 6140
imp 6141 89
+ 394 5
= 6143 308
= 2595 308
imp 6145 89
all 6146
imp 6147 89
imp 6148 2200
= 2173 433
imp 6150 89
all 6151
imp 6152 89
= 2695 386
* 59 396
= 6155 17
imp 6156 89
imp 461 6157
imp 6158 89
imp 6159 89
imp 3467 6160
imp 6161 89
imp 6162 89
imp 2628 6163
imp 6164 89
imp 6165 89
imp 6154 6166
imp 6167 89
imp 6168 89
all 6169
imp 6170 89
imp 6171 89
all 6172
imp 6173 89
imp 6174 89
all 6175
imp 6176 89
imp 6177 89
all 6178
imp 6179 89
imp 6153 6180
imp 6181 89
imp 6149 6182
imp 6183 89
= 2595 355
imp 6185 89
all 6186
imp 6187 89
imp 6188 191
= 356 433
imp 6190 89
all 6191
imp 6192 89
= 5649 386
imp 2628 5677
imp 6195 89
imp 6196 89
imp 6194 6197
imp 6198 89
imp 6199 89
all 6200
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
imp 6193 6211
imp 6212 89
imp 6189 6213
imp 6214 89
= 5367 355
imp 6216 89
all 6217
imp 6218 89
= 113 0
imp 6219 6220
= 356 434
imp 6222 89
all 6223
imp 6224 89
= 5649 1053
+ 396 127
* 59 6227
= 6228 17
imp 6229 89
imp 461 6230
imp 6231 89
imp 6232 89
imp 5674 6233
imp 6234 89
imp 6235 89
imp 5412 6236
imp 6237 89
imp 6238 89
imp 6226 6239
imp 6240 89
imp 6241 89
all 6242
imp 6243 89
imp 6244 89
all 6245
imp 6246 89
imp 6247 89
all 6248
imp 6249 89
imp 6250 89
all 6251
imp 6252 89
imp 6225 6253
imp 6254 89
imp 6221 6255
imp 6256 89
imp 6215 6257
imp 6184 6258
imp 6144 6259
+ 355 17
= 6261 433
imp 1111 1471
imp 1194 1554
imp 6264 89
imp 6265 89
imp 1157 6266
imp 6267 89
imp 6268 89
imp 1120 6269
imp 6270 89
imp 6271 89
all 6272
imp 6273 89
imp 6274 89
all 6275
imp 6276 89
imp 6277 89
all 6278
imp 6279 89
imp 6280 89
all 6281
imp 6282 89
imp 1118 6283
imp 6284 89
imp 6263 6285
imp 6286 89
= 1107 434
imp 6288 89
all 6289
imp 6290 89
imp 6291 191
= 2595 396
imp 6293 89
all 6294
imp 6295 89
+ 1053 112
= 6297 327
= 395 5387
imp 6299 89
all 6300
imp 6301 89
+ 5392 127
= 17 6303
imp 6304 89
all 6305
imp 6306 89
imp 6307 89
imp 6302 6308
imp 6309 89
imp 6310 89
imp 5384 6311
imp 6312 89
imp 6313 89
imp 326 6314
imp 6315 89
imp 6316 89
all 6317
imp 6318 89
imp 6319 89
all 6320
imp 6321 89
imp 6322 1628
imp 6323 89
imp 6324 89
imp 1157 6325
imp 6326 89
imp 6327 89
imp 6298 6328
imp 6329 89
imp 6330 89
all 6331
imp 6332 89
imp 6333 89
all 6334
imp 6335 89
imp 6336 89
all 6337
imp 6338 89
imp 6339 89
all 6340
imp 6341 89
imp 6296 6342
imp 6343 89
imp 6292 6344
imp 6345 89
= 5699 434
imp 6347 89
all 6348
imp 6349 89
imp 6350 216
= 2595 397
imp 6352 89
all 6353
imp 6354 89
= 6297 1521
imp 6322 1702
imp 6357 89
imp 6358 89
imp 5744 6359
imp 6360 89
imp 6361 89
imp 6356 6362
imp 6363 89
imp 6364 89
all 6365
imp 6366 89
imp 6367 89
all 6368
imp 6369 89
imp 6370 89
all 6371
imp 6372 89
imp 6373 89
all 6374
imp 6375 89
imp 6355 6376
imp 6377 89
imp 6351 6378
imp 6379 89
imp 6346 6380
imp 6287 6381
imp 6262 6382
all 6383
+ 434 17
= 6385 396
= 3303 396
imp 6387 89
all 6388
imp 6389 89
imp 6390 1471
= 2188 357
imp 6392 89
all 6393
imp 6394 89
= 2226 1045
imp 3333 2290
imp 6397 89
imp 6398 89
imp 6396 6399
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
imp 6395 6413
imp 6414 89
imp 6391 6415
imp 6416 89
= 3303 397
imp 6418 89
all 6419
imp 6420 89
imp 6421 191
= 1107 357
imp 6423 89
all 6424
imp 6425 89
+ 1521 112
= 6427 1045
= 395 5719
imp 6429 89
all 6430
imp 6431 89
+ 5724 127
= 17 6433
imp 6434 89
all 6435
imp 6436 89
imp 6437 89
imp 6432 6438
imp 6439 89
imp 6440 89
imp 5716 6441
imp 6442 89
imp 6443 89
imp 326 6444
imp 6445 89
imp 6446 89
all 6447
imp 6448 89
imp 6449 89
all 6450
imp 6451 89
imp 6452 1628
imp 6453 89
imp 6454 89
imp 3333 6455
imp 6456 89
imp 6457 89
imp 6428 6458
imp 6459 89
imp 6460 89
all 6461
imp 6462 89
imp 6463 89
all 6464
imp 6465 89
imp 6466 89
all 6467
imp 6468 89
imp 6469 89
all 6470
imp 6471 89
imp 6426 6472
imp 6473 89
imp 6422 6474
imp 6475 89
= 5834 397
imp 6477 89
all 6478
imp 6479 89
imp 6480 216
= 1107 358
imp 6482 89
all 6483
imp 6484 89
= 6427 1486
imp 6452 1702
imp 6487 89
imp 6488 89
imp 5879 6489
imp 6490 89
imp 6491 89
imp 6486 6492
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
imp 6485 6506
imp 6507 89
imp 6481 6508
imp 6509 89
imp 6476 6510
imp 6417 6511
imp 6386 6512
all 6513
all 6514
= 1465 357
= 2220 127
imp 6517 89
all 6518
imp 6519 89
imp 6520 1471
= 128 386
imp 6522 89
all 6523
imp 6524 89
= 1477 1166
imp 2263 1557
imp 6527 89
imp 6528 89
imp 6526 6529
imp 6530 89
imp 6531 89
all 6532
imp 6533 89
imp 6534 89
all 6535
imp 6536 89
imp 6537 89
all 6538
imp 6539 89
imp 6540 89
all 6541
imp 6542 89
imp 6525 6543
imp 6544 89
imp 6521 6545
imp 6546 89
= 2220 394
imp 6548 89
all 6549
imp 6550 89
imp 6551 191
= 395 386
imp 6553 89
all 6554
imp 6555 89
= 1588 1166
imp 2263 1631
imp 6558 89
imp 6559 89
imp 6557 6560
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
imp 6571 89
all 6572
imp 6573 89
imp 6556 6574
imp 6575 89
imp 6552 6576
imp 6577 89
+ 1931 1
= 6579 394
imp 6580 89
all 6581
imp 6582 89
imp 6583 216
= 395 1053
imp 6585 89
all 6586
imp 6587 89
= 1588 1167
= 169 2738
imp 6590 89
all 6591
imp 6592 89
imp 6593 351
all 6594
all 6595
s 2236
* 6597 5
s 6598
= 356 6599
imp 6600 89
all 6601
imp 6602 89
* 1 6599
+ 6604 308
= 17 6605
imp 6606 89
all 6607
imp 6608 89
imp 6609 89
imp 6603 6610
imp 6611 89
imp 6612 89
imp 6596 6613
imp 6614 89
imp 6615 89
imp 326 6616
imp 6617 89
imp 6618 89
all 6619
imp 6620 89
imp 6621 89
all 6622
imp 6623 89
imp 6624 1705
imp 6625 89
imp 6626 89
imp 6589 6627
imp 6628 89
imp 6629 89
all 6630
imp 6631 89
imp 6632 89
all 6633
imp 6634 89
imp 6635 89
all 6636
imp 6637 89
imp 6638 89
all 6639
imp 6640 89
imp 6588 6641
imp 6642 89
imp 6584 6643
imp 6644 89
imp 6578 6645
imp 6547 6646
imp 6516 6647
all 6648
all 6649
all 6650
spec 1733 127 2185
spec 6651 112 6652
spec 6515 1 6653
spec 6384 17 6654
spec 6260 5 6655
mp 1918 6656 2185
mp 6142 6657 2185
mp 6120 6658 2185
mp 6095 2185 6659
intro 6660
gen 6661
mp 1920 6070 6662
intro 6663
dne 6664
mp 2041 2185 6665
intro 6666
imp 1658 191
imp 1695 1631
imp 6669 89
imp 6670 89
imp 1660 6671
imp 6672 89
imp 6673 89
all 6674
imp 6675 89
imp 6676 89
all 6677
imp 6678 89
imp 6679 89
all 6680
imp 6681 89
imp 6682 89
all 6683
imp 6684 89
imp 795 6685
imp 6686 89
imp 6668 6687
imp 6688 89
= 1 18
= 13 51
= 432 112
imp 6692 89
all 6693
imp 6694 89
imp 6695 1241
= 113 112
imp 6697 89
all 6698
imp 6699 89
= 1781 433
imp 1830 1298
imp 6702 89
imp 6703 89
imp 1080 6704
imp 6705 89
imp 6706 89
imp 6701 6707
imp 6708 89
imp 6709 89
all 6710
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
imp 6700 6721
imp 6722 89
imp 6696 6723
imp 6724 89
imp 6695 1471
imp 1080 1833
imp 6727 89
imp 6728 89
imp 6701 6729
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
imp 6700 6743
imp 6744 89
imp 6726 6745
imp 6746 89
= 395 127
imp 6748 89
all 6749
imp 6750 89
imp 6751 3308
= 128 127
imp 6753 89
all 6754
imp 6755 89
= 1477 396
imp 1806 5544
imp 6758 89
imp 6759 89
imp 6757 6760
imp 6761 89
imp 6762 89
all 6763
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
imp 6756 6774
imp 6775 89
imp 6752 6776
imp 6777 89
imp 6751 191
imp 1806 2631
imp 6780 89
imp 6781 89
imp 6757 6782
imp 6783 89
imp 6784 89
all 6785
imp 6786 89
imp 6787 89
all 6788
imp 6789 89
imp 6790 89
all 6791
imp 6792 89
imp 6793 89
all 6794
imp 6795 89
imp 6756 6796
imp 6797 89
imp 6779 6798
imp 6799 89
imp 6800 4398
imp 6778 6801
= 356 308
imp 6803 89
all 6804
imp 6805 89
imp 6806 1471
= 2173 308
imp 6808 89
all 6809
imp 6810 89
= 2695 357
imp 1513 3470
imp 6813 89
imp 6814 89
imp 6812 6815
imp 6816 89
imp 6817 89
all 6818
imp 6819 89
imp 6820 89
all 6821
imp 6822 89
imp 6823 89
all 6824
imp 6825 89
imp 6826 89
all 6827
imp 6828 89
imp 6811 6829
imp 6830 89
imp 6807 6831
imp 6832 89
imp 6806 191
imp 1513 5415
imp 6835 89
imp 6836 89
imp 6812 6837
imp 6838 89
imp 6839 89
all 6840
imp 6841 89
imp 6842 89
all 6843
imp 6844 89
imp 6845 89
all 6846
imp 6847 89
imp 6848 89
all 6849
imp 6850 89
imp 6811 6851
imp 6852 89
imp 6834 6853
imp 6854 89
imp 6855 104
imp 6833 6856
all 6857
= 2595 112
imp 6859 89
all 6860
imp 6861 89
imp 6862 1471
= 113 433
imp 6864 89
all 6865
imp 6866 89
= 1781 386
imp 2628 1833
imp 6869 89
imp 6870 89
imp 6868 6871
imp 6872 89
imp 6873 89
all 6874
imp 6875 89
imp 6876 89
all 6877
imp 6878 89
imp 6879 89
all 6880
imp 6881 89
imp 6882 89
all 6883
imp 6884 89
imp 6867 6885
imp 6886 89
imp 6863 6887
imp 6888 89
imp 6862 191
imp 2628 1858
imp 6891 89
imp 6892 89
imp 6868 6893
imp 6894 89
imp 6895 89
all 6896
imp 6897 89
imp 6898 89
all 6899
imp 6900 89
imp 6901 89
all 6902
imp 6903 89
imp 6904 89
all 6905
imp 6906 89
imp 6867 6907
imp 6908 89
imp 6890 6909
imp 6910 89
imp 6911 104
imp 6889 6912
all 6913
all 6914
spec 1884 17 2185
spec 6915 17 6916
spec 6858 5 6917
spec 6802 51 6918
= 7 127
imp 6920 89
all 6921
imp 6922 89
imp 6923 3308
= 1477 127
imp 1268 5544
imp 6926 89
imp 6927 89
imp 6925 6928
imp 6929 89
imp 6930 89
all 6931
imp 6932 89
imp 6933 89
all 6934
imp 6935 89
imp 6936 89
all 6937
imp 6938 89
imp 6939 89
all 6940
imp 6941 89
imp 863 6942
imp 6943 89
imp 6924 6944
imp 6945 89
subst 6946 112 17 2185 2185
mp 6747 6919 6947
spec 1911 17 2185
mp 6725 6948 6949
subst 4436 5 51 6950 4438
= 245 51
imp 1652 191
imp 1582 6953
imp 5362 191
imp 5335 6955
all 6956
spec 1770 112 2185
spec 6957 168 6958
spec 6954 1 6959
= 7 394
imp 6961 89
all 6962
imp 6963 89
subst 5507 112 17 2185 5509
spec 92 168 2185
subst 6964 17 112 6965 6966
mp 1916 6960 6967
mp 1982 6968 2185
subst 5158 1 0 6969 5160
subst 6952 0 1 6970 4860
subst 6691 51 5 6951 6971
refl 8
law 6973
subst 6690 8 51 6972 6974
imp 6964 1241
= 1588 127
imp 1624 1298
imp 6978 89
imp 6979 89
imp 1268 6980
imp 6981 89
imp 6982 89
imp 6977 6983
imp 6984 89
imp 6985 89
all 6986
imp 6987 89
imp 6988 89
all 6989
imp 6990 89
imp 6991 89
all 6992
imp 6993 89
imp 6994 89
all 6995
imp 6996 89
imp 4940 6997
imp 6998 89
imp 6976 6999
imp 7000 89
= 251 193
refl 168
law 7003
subst 7002 17 112 6965 7004
spec 1911 168 2185
subst 7001 168 251 7005 7006
subst 6689 51 8 6975 7007
mp 2041 2185 7008
intro 7009
mp 6041 6667 7010
intro 7011
dne 7012
mp 2041 2185 7013
intro 7014
= 13 0
imp 1470 191
imp 1513 2631
imp 7018 89
imp 7019 89
imp 1478 7020
imp 7021 89
imp 7022 89
all 7023
imp 7024 89
imp 7025 89
all 7026
imp 7027 89
imp 7028 89
all 7029
imp 7030 89
imp 7031 89
all 7032
imp 7033 89
imp 1476 7034
imp 7035 89
imp 7017 7036
imp 7037 89
imp 7038 191
imp 1470 7039
spec 6957 17 6958
spec 7040 5 7041
mp 1775 7042 2185
mp 1854 7043 2185
subst 4436 5 0 7044 4438
= 2 0
= 113 251
imp 7047 89
all 7048
imp 7049 89
imp 863 6053
imp 1470 7051
= 2595 5
imp 7053 89
all 7054
imp 7055 89
imp 108 7056
imp 5335 7057
all 7058
spec 125 251 2185
spec 7059 17 7060
spec 7052 168 7061
mp 1775 7062 2185
spec 102 17 2185
mp 7050 7063 7064
mp 1916 6960 7065
mp 1982 7066 2185
subst 5158 1 0 7067 5160
add0 0
law 7069
subst 7046 0 1 7068 7070
subst 7016 0 5 7045 7071
subst 6690 8 0 7072 6974
= 1654 5
imp 7074 89
all 7075
imp 7076 89
imp 7077 305
= 8 355
imp 7079 89
all 7080
imp 7081 89
= 307 358
imp 1695 470
imp 7084 89
imp 7085 89
imp 7083 7086
imp 7087 89
imp 7088 89
all 7089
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
imp 7082 7100
imp 7101 89
imp 7078 7102
imp 7103 89
imp 7077 7104
spec 493 251 2185
spec 7105 168 7106
= 1654 6
imp 7108 89
all 7109
imp 7110 89
imp 6053 7111
spec 175 251 2185
spec 7112 17 7113
mp 1775 7114 2185
mp 1987 7107 7115
subst 6689 0 8 7073 7116
mp 2041 2185 7117
intro 7118
mp 6039 7015 7119
intro 7120
dne 7121
intro 7122
intro 7123
gen 7124
gen 7125
gen 7126
gen 7127
mp 2047 6038 7128
intro 7129
spec 1041 1 2185
imp 4921 1241
= 25 17
imp 7133 89
all 7134
imp 7135 89
= 1043 308
imp 1104 1298
imp 7138 89
imp 7139 89
imp 385 7140
imp 7141 89
imp 7142 89
imp 7137 7143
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
imp 7136 7157
imp 7158 89
imp 7132 7159
imp 7160 89
* 52 51
= 7162 1
+ 5 0
= 7164 5
+ 17 0
= 7166 17
= 1293 5
imp 7168 6725
imp 1351 7169
imp 1447 7170
imp 1447 7171
imp 7167 7172
+ 112 0
= 7174 112
= 356 436
imp 7176 89
all 7177
imp 7178 89
+ 441 308
= 17 7180
imp 7181 89
all 7182
imp 7183 89
imp 7184 89
imp 7179 7185
imp 7186 89
imp 7187 89
imp 431 7188
imp 7189 89
imp 7190 89
imp 326 7191
imp 7192 89
imp 7193 89
all 7194
imp 7195 89
imp 7196 89
all 7197
imp 7198 89
= 395 436
imp 7200 89
all 7201
imp 7202 89
+ 441 127
= 17 7204
imp 7205 89
all 7206
imp 7207 89
imp 7208 89
imp 7203 7209
imp 7210 89
imp 7211 89
imp 431 7212
imp 7213 89
imp 7214 89
imp 326 7215
imp 7216 89
imp 7217 89
all 7218
imp 7219 89
imp 7220 89
all 7221
imp 7222 89
imp 6751 1241
imp 1548 1298
imp 7225 89
imp 7226 89
imp 1806 7227
imp 7228 89
imp 7229 89
imp 6757 7230
imp 7231 89
imp 7232 89
all 7233
imp 7234 89
imp 7235 89
all 7236
imp 7237 89
imp 7238 89
all 7239
imp 7240 89
imp 7241 89
all 7242
imp 7243 89
imp 6756 7244
imp 7245 89
imp 7224 7246
imp 7247 89
imp 1294 7248
imp 1351 7249
imp 7223 7250
imp 7199 7251
imp 7175 7252
all 7253
+ 127 0
= 7255 127
imp 6806 1241
imp 3467 1298
imp 7258 89
imp 7259 89
imp 1513 7260
imp 7261 89
imp 7262 89
imp 6812 7263
imp 7264 89
imp 7265 89
all 7266
imp 7267 89
imp 7268 89
all 7269
imp 7270 89
imp 7271 89
all 7272
imp 7273 89
imp 7274 89
all 7275
imp 7276 89
imp 6811 7277
imp 7278 89
imp 7257 7279
imp 7280 89
imp 1294 7281
imp 1351 7282
imp 424 7283
imp 1268 7284
imp 7256 7285
all 7286
all 7287
= 2595 433
imp 7289 89
all 7290
imp 7291 89
imp 7292 1241
= 1114 433
imp 7294 89
all 7295
imp 7296 89
= 1119 386
imp 1194 1298
imp 7299 89
imp 7300 89
imp 2628 7301
imp 7302 89
imp 7303 89
imp 7298 7304
imp 7305 89
imp 7306 89
all 7307
imp 7308 89
imp 7309 89
all 7310
imp 7311 89
imp 7312 89
all 7313
imp 7314 89
imp 7315 89
all 7316
imp 7317 89
imp 7297 7318
imp 7319 89
imp 7293 7320
imp 7321 89
imp 1294 7322
imp 461 7323
imp 1104 7324
imp 385 7325
imp 7137 7326
all 7327
all 7328
all 7329
= 1107 396
imp 7331 89
all 7332
imp 7333 89
imp 7334 1112
= 2188 396
imp 7336 89
all 7337
imp 7338 89
= 2226 327
imp 2287 1200
imp 7341 89
imp 7342 89
imp 1157 7343
imp 7344 89
imp 7345 89
imp 7340 7346
imp 7347 89
imp 7348 89
all 7349
imp 7350 89
imp 7351 89
all 7352
imp 7353 89
imp 7354 89
all 7355
imp 7356 89
imp 7357 89
all 7358
imp 7359 89
imp 7339 7360
imp 7361 89
imp 7335 7362
imp 7363 89
imp 1106 7364
imp 461 7365
imp 1830 7366
imp 1080 7367
imp 6701 7368
all 7369
all 7370
all 7371
all 7372
imp 3307 1112
imp 3333 1203
imp 7375 89
imp 7376 89
imp 2941 7377
imp 7378 89
imp 7379 89
all 7380
imp 7381 89
imp 7382 89
all 7383
imp 7384 89
imp 7385 89
all 7386
imp 7387 89
imp 7388 89
all 7389
imp 7390 89
imp 3277 7391
imp 7392 89
imp 7374 7393
imp 7394 89
imp 1106 7395
imp 461 7396
imp 1104 7397
imp 1806 7398
imp 5210 7399
all 7400
all 7401
all 7402
all 7403
all 7404
spec 1235 5 2185
spec 7405 5 7406
spec 7373 51 7407
spec 7330 0 7408
spec 7288 1 7409
spec 7254 1 7410
spec 7173 51 7411
add0 5
law 7413
mp 7165 7412 7414
mp 997 7415 2185
mp 997 7416 2185
mp 513 7417 2185
* 5 51
* 7419 51
= 7420 1
spec 53 1 2185
= 7420 52
refl 7162
law 7424
subst 7423 52 1 7422 7425
subst 7421 52 1 7422 7426
mp 7163 7418 7427
mp 7161 2185 7428
intro 7429
gen 7430
mp 1040 7131 7431
intro 7432
dne 7433
gen 7434
mp 1912 7130 7435
intro 7436
imp 354 3238
imp 7438 89
imp 7439 89
imp 326 7440
imp 7441 89
imp 7442 89
all 7443
imp 7444 89
imp 7445 89
all 7446
imp 7447 89
imp 7448 89
all 7449
spec 1041 127 2185
= 127 112
imp 461 89
all 7453
spec 1041 17 2185
= 308 127
= 69 193
imp 7457 89
all 7458
= 59 0
imp 7460 89
spec 198 59 2185
= 0 59
imp 521 5117
spec 189 0 2185
spec 7464 59 7465
= 245 148
imp 7467 89
all 7468
imp 7469 89
imp 521 7470
imp 726 7471
spec 528 5 2185
spec 7472 1 7473
= 432 1523
imp 7475 89
all 7476
imp 7477 89
+ 1528 112
= 17 7479
imp 7480 89
all 7481
imp 7482 89
imp 7483 89
imp 7478 7484
imp 7485 89
imp 7486 89
imp 1520 7487
imp 7488 89
imp 7489 89
imp 326 7490
imp 7491 89
imp 7492 89
all 7493
imp 7494 89
imp 7495 89
all 7496
imp 7497 89
imp 7498 521
spec 1736 433 2185
spec 7499 5 7500
mp 1830 7501 2185
mp 517 7474 7502
imp 393 3379
imp 7504 89
imp 7505 89
imp 326 7506
imp 7507 89
imp 7508 89
all 7509
imp 7510 89
imp 7511 89
all 7512
imp 7513 89
imp 7514 521
spec 1736 112 2185
spec 7515 1 7516
mp 461 7517 2185
mp 521 7503 7518
mp 525 7466 7519
= 1 69
refl 59
law 7522
subst 7521 59 0 2185 7523
mp 7463 7520 7524
intro 7525
mp 7461 7462 7526
= 433 308
* 433 193
* 308 193
= 7529 7530
* 396 193
= 7532 7529
= 396 433
imp 7533 7534
* 357 193
= 7536 221
= 357 5
imp 7537 7538
all 7539
spec 229 433 2185
spec 7540 308 7541
spec 7535 1 7542
* 396 1
* 433 1
= 7544 7545
* 396 586
= 7547 1
* 69 433
* 308 69
* 586 396
= 7551 1
= 127 1
* 69 308
* 586 433
= 7555 1
* 17 308
* 5 7557
* 433 586
= 1 7559
= 7559 1
* 5 17
* 308 7562
* 17 112
* 433 7564
= 7565 1
* 308 17
* 5 7567
* 433 112
* 17 7569
= 7570 70
* 1 433
= 7545 7572
spec 66 308 2185
spec 7573 17 7574
refl 7568
law 7576
subst 7571 7567 7557 7575 7577
* 2053 17
* 17 433
* 7580 1
* 17 7545
= 7581 7582
* 148 1
* 112 59
= 7584 7585
all 7586
spec 86 5 2185
spec 7587 308 7588
spec 7583 17 7589
* 308 5
* 7591 17
* 433 17
* 7593 112
* 1 112
= 7594 7595
spec 7573 5 7574
refl 7592
law 7598
subst 7596 7591 2053 7597 7599
= 1 7594
* 7593 1
* 433 70
= 7602 7603
* 396 5
* 7605 1
* 396 59
= 7606 7607
all 7608
spec 86 308 2185
spec 7609 5 7610
spec 7604 17 7611
subst 7601 7592 7563 7612 7599
subst 7566 7592 7579 7600 7613
subst 7566 7579 7568 7590 7614
subst 7566 7568 7558 7578 7615
= 7559 7545
= 530 7595
spec 66 17 2185
spec 7618 5 7619
refl 7550
law 7621
subst 7617 69 7562 7620 7622
subst 7561 7563 7558 7616 7623
subst 7560 7550 7558 7624 7622
* 7562 308
* 7564 1
* 17 530
= 7627 7628
spec 7587 17 7588
spec 7629 308 7630
= 7555 7572
refl 7554
law 7633
subst 7632 69 7562 7620 7634
subst 7556 7626 7558 7631 7635
subst 7556 7558 7550 7625 7636
= 1 7555
= 2595 1488
imp 7639 89
all 7640
imp 7641 89
+ 1493 433
= 17 7643
imp 7644 89
all 7645
imp 7646 89
imp 7647 89
imp 7642 7648
imp 7649 89
imp 7650 89
imp 1485 7651
imp 7652 89
imp 7653 89
imp 326 7654
imp 7655 89
imp 7656 89
all 7657
imp 7658 89
imp 7659 89
all 7660
imp 7661 89
= 6227 357
= 2220 357
imp 7664 89
all 7665
imp 7666 89
imp 7667 3206
= 2404 386
imp 7669 89
all 7670
imp 7671 89
= 2441 1166
* 59 386
= 7674 17
imp 7675 89
imp 461 7676
imp 7677 89
imp 7678 89
imp 2514 7679
imp 7680 89
imp 7681 89
imp 2263 7682
imp 7683 89
imp 7684 89
imp 7673 7685
imp 7686 89
imp 7687 89
all 7688
imp 7689 89
imp 7690 89
all 7691
imp 7692 89
imp 7693 89
all 7694
imp 7695 89
imp 7696 89
all 7697
imp 7698 89
imp 7672 7699
imp 7700 89
imp 7668 7701
imp 7702 89
= 2435 386
imp 7704 89
all 7705
imp 7706 89
imp 7707 3146
= 2195 327
imp 7709 89
all 7710
imp 7711 89
= 2728 1129
* 59 327
= 7714 17
imp 7715 89
imp 461 7716
imp 7717 89
imp 7718 89
imp 2789 7719
imp 7720 89
imp 7721 89
imp 2479 7722
imp 7723 89
imp 7724 89
imp 7713 7725
imp 7726 89
imp 7727 89
all 7728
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
imp 7712 7739
imp 7740 89
imp 7708 7741
imp 7742 89
+ 357 308
= 7744 386
= 1107 1169
imp 7746 89
all 7747
imp 7748 89
+ 1174 396
= 17 7750
imp 7751 89
all 7752
imp 7753 89
imp 7754 89
imp 7749 7755
imp 7756 89
imp 7757 89
imp 1165 7758
imp 7759 89
imp 7760 89
imp 326 7761
imp 7762 89
imp 7763 89
all 7764
imp 7765 89
imp 7766 89
all 7767
imp 7768 89
* 530 433
= 7770 127
imp 7448 7771
imp 7662 7772
imp 7769 7773
imp 7745 7774
imp 7743 7775
= 2722 327
imp 7777 89
all 7778
imp 7779 89
= 396 0
imp 7780 7781
= 2411 1045
imp 7783 89
all 7784
imp 7785 89
= 2973 1158
* 59 1045
= 7788 17
imp 7789 89
imp 461 7790
imp 7791 89
imp 7792 89
imp 3034 7793
imp 7794 89
imp 7795 89
imp 2765 7796
imp 7797 89
imp 7798 89
imp 7787 7799
imp 7800 89
imp 7801 89
all 7802
imp 7803 89
imp 7804 89
all 7805
imp 7806 89
imp 7807 89
all 7808
imp 7809 89
imp 7810 89
all 7811
imp 7812 89
imp 7786 7813
imp 7814 89
imp 7782 7815
imp 7816 89
+ 386 433
= 7818 327
= 3303 1132
imp 7820 89
all 7821
imp 7822 89
+ 1137 357
= 17 7824
imp 7825 89
all 7826
imp 7827 89
imp 7828 89
imp 7823 7829
imp 7830 89
imp 7831 89
imp 1128 7832
imp 7833 89
imp 7834 89
imp 326 7835
imp 7836 89
imp 7837 89
all 7838
imp 7839 89
imp 7840 89
all 7841
imp 7842 89
imp 1052 3166
imp 7844 89
imp 7845 89
imp 326 7846
imp 7847 89
imp 7848 89
all 7849
imp 7850 89
imp 7851 89
all 7852
imp 7853 89
= 6155 308
imp 7854 7855
imp 1194 7856
imp 7843 7857
imp 7819 7858
imp 7817 7859
all 7860
= 2967 1045
imp 7862 89
all 7863
imp 7864 89
= 357 0
imp 7865 7866
= 2698 1166
imp 7868 89
all 7869
imp 7870 89
+ 1158 112
= 7872 1121
= 395 2740
imp 7874 89
all 7875
imp 7876 89
+ 2745 127
= 17 7878
imp 7879 89
all 7880
imp 7881 89
imp 7882 89
imp 7877 7883
imp 7884 89
imp 7885 89
imp 2737 7886
imp 7887 89
imp 7888 89
imp 326 7889
imp 7890 89
imp 7891 89
all 7892
imp 7893 89
imp 7894 89
all 7895
imp 7896 89
* 59 1166
= 7898 17
imp 7899 89
imp 461 7900
imp 7901 89
imp 7902 89
imp 7897 7903
imp 7904 89
imp 7905 89
imp 3010 7906
imp 7907 89
imp 7908 89
imp 7873 7909
imp 7910 89
imp 7911 89
all 7912
imp 7913 89
imp 7914 89
all 7915
imp 7916 89
imp 7917 89
all 7918
imp 7919 89
imp 7920 89
all 7921
imp 7922 89
imp 7871 7923
imp 7924 89
imp 7867 7925
imp 7926 89
+ 327 396
= 7928 1045
imp 7498 1196
imp 2287 7930
imp 3333 7931
imp 7929 7932
imp 7927 7933
all 7934
all 7935
+ 1130 1
= 7937 1166
imp 7938 89
all 7939
imp 7940 89
= 386 0
imp 7941 7942
= 2943 1129
imp 7944 89
all 7945
imp 7946 89
+ 1121 112
= 7948 2451
v n21
= 169 7950
imp 7951 89
all 7952
imp 7953 89
imp 7954 351
all 7955
all 7956
s 2730
* 7958 5
s 7959
= 356 7960
imp 7961 89
all 7962
imp 7963 89
* 1 7960
+ 7965 308
= 17 7966
imp 7967 89
all 7968
imp 7969 89
imp 7970 89
imp 7964 7971
imp 7972 89
imp 7973 89
imp 7957 7974
imp 7975 89
imp 7976 89
imp 326 7977
imp 7978 89
imp 7979 89
all 7980
imp 7981 89
imp 7982 89
all 7983
imp 7984 89
= 395 2985
imp 7986 89
all 7987
imp 7988 89
+ 2990 127
= 17 7990
imp 7991 89
all 7992
imp 7993 89
imp 7994 89
imp 7989 7995
imp 7996 89
imp 7997 89
imp 2982 7998
imp 7999 89
imp 8000 89
imp 326 8001
imp 8002 89
imp 8003 89
all 8004
imp 8005 89
imp 8006 89
all 8007
imp 8008 89
* 59 1129
= 8010 17
imp 8011 89
imp 461 8012
imp 8013 89
imp 8014 89
imp 8009 8015
imp 8016 89
imp 8017 89
imp 7985 8018
imp 8019 89
imp 8020 89
imp 7949 8021
imp 8022 89
imp 8023 89
all 8024
imp 8025 89
imp 8026 89
all 8027
imp 8028 89
imp 8029 89
all 8030
imp 8031 89
imp 8032 89
all 8033
imp 8034 89
imp 7947 8035
imp 8036 89
imp 7943 8037
imp 8038 89
imp 461 7675
imp 2514 8040
imp 2263 8041
imp 7673 8042
imp 8039 8043
all 8044
all 8045
all 8046
+ 2487 1
= 8048 1129
imp 8049 89
all 8050
imp 8051 89
imp 8052 1112
+ 1129 1
= 8054 1158
imp 8055 89
all 8056
imp 8057 89
+ 2451 112
= 8059 2228
v n22
= 169 8061
imp 8062 89
all 8063
imp 8064 89
imp 8065 351
all 8066
all 8067
s 2975
* 8069 5
s 8070
= 356 8071
imp 8072 89
all 8073
imp 8074 89
* 1 8071
+ 8076 308
= 17 8077
imp 8078 89
all 8079
imp 8080 89
imp 8081 89
imp 8075 8082
imp 8083 89
imp 8084 89
imp 8068 8085
imp 8086 89
imp 8087 89
imp 326 8088
imp 8089 89
imp 8090 89
all 8091
imp 8092 89
imp 8093 89
all 8094
imp 8095 89
= 395 7960
imp 8097 89
all 8098
imp 8099 89
+ 7965 127
= 17 8101
imp 8102 89
all 8103
imp 8104 89
imp 8105 89
imp 8100 8106
imp 8107 89
imp 8108 89
imp 7957 8109
imp 8110 89
imp 8111 89
imp 326 8112
imp 8113 89
imp 8114 89
all 8115
imp 8116 89
imp 8117 89
all 8118
imp 8119 89
imp 8120 1200
imp 8121 89
imp 8122 89
imp 8096 8123
imp 8124 89
imp 8125 89
imp 8060 8126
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
imp 8137 89
all 8138
imp 8139 89
imp 8058 8140
imp 8141 89
imp 8053 8142
imp 8143 89
imp 2789 1453
imp 2479 8145
imp 7713 8146
imp 8144 8147
all 8148
all 8149
all 8150
all 8151
+ 2236 1
= 8153 433
imp 8154 89
all 8155
imp 8156 89
imp 8157 1112
= 1114 1121
imp 8159 89
all 8160
imp 8161 89
= 1119 2443
v n23
= 169 8164
imp 8165 89
all 8166
imp 8167 89
imp 8168 351
all 8169
all 8170
s 7950
* 8172 5
s 8173
= 356 8174
imp 8175 89
all 8176
imp 8177 89
* 1 8174
+ 8179 308
= 17 8180
imp 8181 89
all 8182
imp 8183 89
imp 8184 89
imp 8178 8185
imp 8186 89
imp 8187 89
imp 8171 8188
imp 8189 89
imp 8190 89
imp 326 8191
imp 8192 89
imp 8193 89
all 8194
imp 8195 89
imp 8196 89
all 8197
imp 8198 89
imp 8199 1203
imp 8200 89
imp 8201 89
imp 8163 8202
imp 8203 89
imp 8204 89
all 8205
imp 8206 89
imp 8207 89
all 8208
imp 8209 89
imp 8210 89
all 8211
imp 8212 89
imp 8213 89
all 8214
imp 8215 89
imp 8162 8216
imp 8217 89
imp 8158 8218
imp 8219 89
= 1043 1158
imp 2765 1454
imp 8221 8222
imp 8220 8223
all 8224
all 8225
all 8226
all 8227
all 8228
spec 1463 357 2185
spec 8229 396 8230
spec 8152 308 8231
spec 8047 127 8232
spec 7936 112 8233
spec 7861 17 8234
spec 7776 5 8235
mp 7703 8236 2185
mp 7663 8237 2185
mp 7662 8238 2185
mp 1806 8239 2185
mp 424 8240 2185
subst 7638 7554 112 8241 7634
subst 7553 7554 7550 7637 8242
imp 7667 3146
imp 2514 7719
imp 8245 89
imp 8246 89
imp 2263 8247
imp 8248 89
imp 8249 89
imp 7673 8250
imp 8251 89
imp 8252 89
all 8253
imp 8254 89
imp 8255 89
all 8256
imp 8257 89
imp 8258 89
all 8259
imp 8260 89
imp 8261 89
all 8262
imp 8263 89
imp 7672 8264
imp 8265 89
imp 8244 8266
imp 8267 89
imp 7707 7781
imp 2789 7793
imp 8270 89
imp 8271 89
imp 2479 8272
imp 8273 89
imp 8274 89
imp 7713 8275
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
imp 7712 8289
imp 8290 89
imp 8269 8291
imp 8292 89
* 530 396
= 8294 127
imp 7448 8295
imp 7662 8296
imp 7769 8297
imp 7745 8298
imp 8293 8299
imp 7780 7866
imp 3034 7903
imp 8302 89
imp 8303 89
imp 2765 8304
imp 8305 89
imp 8306 89
imp 7787 8307
imp 8308 89
imp 8309 89
all 8310
imp 8311 89
imp 8312 89
all 8313
imp 8314 89
imp 8315 89
all 8316
imp 8317 89
imp 8318 89
all 8319
imp 8320 89
imp 7786 8321
imp 8322 89
imp 8301 8323
imp 8324 89
= 1195 308
imp 7854 8326
imp 1194 8327
imp 7843 8328
imp 7819 8329
imp 8325 8330
all 8331
imp 7865 7942
imp 7897 8015
imp 8334 89
imp 8335 89
imp 3010 8336
imp 8337 89
imp 8338 89
imp 7873 8339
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
imp 8350 89
all 8351
imp 8352 89
imp 7871 8353
imp 8354 89
imp 8333 8355
imp 8356 89
imp 7498 7675
imp 2287 8358
imp 3333 8359
imp 7929 8360
imp 8357 8361
all 8362
all 8363
= 327 0
imp 7941 8365
* 59 1158
= 8367 17
imp 8368 89
imp 461 8369
imp 8370 89
imp 8371 89
imp 8009 8372
imp 8373 89
imp 8374 89
imp 7985 8375
imp 8376 89
imp 8377 89
imp 7949 8378
imp 8379 89
imp 8380 89
all 8381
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
imp 7947 8392
imp 8393 89
imp 8366 8394
imp 8395 89
imp 461 7715
imp 2514 8397
imp 2263 8398
imp 7673 8399
imp 8396 8400
all 8401
all 8402
all 8403
spec 8152 433 8231
spec 8404 127 8405
spec 8364 112 8406
spec 8332 17 8407
spec 8300 5 8408
mp 8268 8409 2185
mp 7663 8410 2185
mp 7662 8411 2185
mp 1806 8412 2185
mp 424 8413 2185
subst 7552 112 7550 8243 8414
* 5 7580
= 1 7551
* 7562 433
spec 7629 433 7630
* 1 396
= 7551 8420
refl 7549
law 8422
subst 8421 69 7562 7620 8423
subst 7552 8418 8416 8419 8424
subst 8417 7549 8416 8425 8423
* 433 7562
* 396 7564
= 8428 1
* 5 7593
* 396 112
* 17 8431
= 8432 70
= 7544 8420
spec 66 433 2185
spec 8434 17 8435
refl 8430
law 8437
subst 8433 7593 7580 8436 8438
* 3576 17
* 17 396
* 8441 1
* 17 7544
= 8442 8443
spec 7587 433 7588
spec 8444 17 8445
* 433 5
* 8447 17
* 396 17
* 8449 112
= 8450 7595
spec 8434 5 8435
refl 8448
law 8453
subst 8451 8447 3576 8452 8454
= 1 8450
* 8449 1
* 396 70
= 8457 8458
* 357 5
* 8460 1
* 357 59
= 8461 8462
all 8463
spec 86 433 2185
spec 8464 5 8465
spec 8459 17 8466
subst 8456 8448 8427 8467 8454
subst 8429 8448 8440 8455 8468
subst 8429 8440 8430 8446 8469
subst 8429 8430 8416 8439 8470
= 7547 7544
* 433 69
refl 8473
law 8474
subst 8472 69 7562 7620 8475
subst 7548 8427 8416 8471 8476
subst 7548 8416 7549 8426 8477
subst 7548 7549 7550 8415 8478
subst 7546 69 193 2185 8479
mp 7531 7543 8480
mp 7528 2185 8481
intro 8482
gen 8483
mp 7459 7527 8484
intro 8485
dne 8486
mp 7456 2185 8487
intro 8488
gen 8489
mp 7454 7455 8490
intro 8491
dne 8492
mp 7452 2185 8493
intro 8494
gen 8495
mp 7450 7451 8496
intro 8497
dne 8498
mp 6040 2185 8499
intro 8500
gen 8501
mp 7450 7451 8502
intro 8503
dne 8504
mp 37 2185 8505
intro 8506
gen 8507
mp 1779 6062 8508
intro 8509
dne 8510
mp 104 2185 8511
intro 8512
spec 7040 1 7041
mp 1775 8514 2185
mp 1879 8515 2185
subst 5158 1 0 8516 5160
subst 4398 0 1 8517 7044
mp 104 2185 8518
intro 8519
mp 6039 8513 8520
intro 8521
dne 8522
intro 8523
intro 8524
gen 8525
gen 8526
gen 8527
gen 8528
mp 1885 7437 8529
intro 8530
mp 1742 2185 2185
intro 8532
intro 8533
mp 1765 2185 8534
intro 8535
dne 8536
mp 1741 8537 2185
intro 8538
intro 8539
gen 8540
gen 8541
gen 8542
mp 1771 8531 8543
intro 8544
imp 1378 521
all 8546
imp 1736 8547
all 8548
imp 1351 521
all 8550
ind 1736
spec 1353 1 2185
mp 1351 8553 2185
subst 5158 1 51 8554 5160
spec 249 0 2185
subst 521 51 1 8555 8556
intro 8557
gen 8558
mp 8551 8552 8559
imp 3618 351
all 8561
all 8562
imp 8563 3653
imp 8564 89
imp 8565 89
imp 326 8566
imp 8567 89
imp 8568 89
all 8569
imp 8570 89
imp 8571 89
all 8572
imp 8573 89
= 5 256
imp 8575 89
imp 461 8576
imp 8577 89
imp 8578 89
all 8579
imp 8580 89
imp 8574 8581
spec 1422 5 2185
spec 8582 1 8583
mp 1378 8584 2185
subst 4436 5 1413 2185 4438
= 245 251
imp 8587 89
all 8588
imp 8589 89
= 245 394
imp 8591 89
all 8592
imp 8593 89
= 245 796
imp 8595 89
all 8596
imp 8597 89
imp 521 8598
imp 8594 8599
spec 528 168 2185
spec 8600 1 8601
spec 249 17 2185
mp 8590 8602 8603
imp 461 521
spec 8605 1 2185
mp 1412 8606 2185
mp 521 8604 8607
subst 521 1413 5 8586 8608
intro 8609
mp 1414 2185 2185
intro 8611
intro 8612
mp 1416 2185 8613
intro 8614
dne 8615
mp 1414 8610 8616
intro 8617
mp 1412 2185 2185
intro 8619
intro 8620
mp 1416 2185 8621
intro 8622
dne 8623
mp 1412 8618 8624
intro 8625
mp 1417 8626 2185
mp 517 2185 8627
intro 8628
gen 8629
mp 1419 8585 8630
intro 8631
dne 8632
intro 8633
gen 8634
intro 8635
gen 8636
mp 8549 8560 8637
mp 1737 8545 8638
intro 8639
imp 6219 5470
imp 5674 5482
imp 8642 89
imp 8643 89
imp 5412 8644
imp 8645 89
imp 8646 89
imp 6226 8647
imp 8648 89
imp 8649 89
all 8650
imp 8651 89
imp 8652 89
all 8653
imp 8654 89
imp 8655 89
all 8656
imp 8657 89
imp 8658 89
all 8659
imp 8660 89
imp 6225 8661
imp 8662 89
imp 8641 8663
imp 8664 89
+ 112 17
= 8666 0
imp 6350 8667
* 59 3143
= 8669 17
imp 8670 89
imp 461 8671
imp 8672 89
imp 8673 89
imp 6322 8674
imp 8675 89
imp 8676 89
imp 5744 8677
imp 8678 89
imp 8679 89
imp 6356 8680
imp 8681 89
imp 8682 89
all 8683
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
imp 6355 8694
imp 8695 89
imp 8668 8696
imp 8697 89
imp 6480 5090
+ 357 396
* 59 8700
= 8701 17
imp 8702 89
imp 461 8703
imp 8704 89
imp 8705 89
imp 6452 8706
imp 8707 89
imp 8708 89
imp 5879 8709
imp 8710 89
imp 8711 89
imp 6486 8712
imp 8713 89
imp 8714 89
all 8715
imp 8716 89
imp 8717 89
all 8718
imp 8719 89
imp 8720 89
all 8721
imp 8722 89
imp 8723 89
all 8724
imp 8725 89
imp 6485 8726
imp 8727 89
imp 8699 8728
imp 8729 89
* 355 1
* 435 8731
* 8732 307
* 397 17
= 8733 8734
+ 4456 1
= 8736 3984
imp 8737 89
all 8738
imp 8739 89
+ 3989 4455
= 17 8741
imp 8742 89
all 8743
imp 8744 89
imp 8745 89
imp 8740 8746
imp 8747 89
imp 8748 89
imp 5946 8749
imp 8750 89
imp 8751 89
imp 326 8752
imp 8753 89
imp 8754 89
all 8755
imp 8756 89
imp 8757 89
all 8758
imp 8759 89
+ 4483 1
= 8761 1933
imp 8762 89
all 8763
imp 8764 89
+ 1938 4482
= 17 8766
imp 8767 89
all 8768
imp 8769 89
imp 8770 89
imp 8765 8771
imp 8772 89
imp 8773 89
imp 1930 8774
imp 8775 89
imp 8776 89
imp 326 8777
imp 8778 89
imp 8779 89
all 8780
imp 8781 89
imp 8782 89
all 8783
imp 8784 89
+ 4513 1
= 8786 1599
imp 8787 89
all 8788
imp 8789 89
+ 1604 4512
= 17 8791
imp 8792 89
all 8793
imp 8794 89
imp 8795 89
imp 8790 8796
imp 8797 89
imp 8798 89
imp 1596 8799
imp 8800 89
imp 8801 89
imp 326 8802
imp 8803 89
imp 8804 89
all 8805
imp 8806 89
imp 8807 89
all 8808
imp 8809 89
+ 434 355
= 8811 397
+ 397 434
= 8813 358
* 1486 433
s 8815
+ 8816 1
= 8817 1670
imp 8818 89
all 8819
imp 8820 89
+ 1675 8815
= 17 8822
imp 8823 89
all 8824
imp 8825 89
imp 8826 89
imp 8821 8827
imp 8828 89
imp 8829 89
imp 1667 8830
imp 8831 89
imp 8832 89
imp 326 8833
imp 8834 89
imp 8835 89
all 8836
imp 8837 89
imp 8838 89
all 8839
imp 8840 89
= 432 1933
imp 8842 89
all 8843
imp 8844 89
+ 1938 112
= 17 8846
imp 8847 89
all 8848
imp 8849 89
imp 8850 89
imp 8845 8851
imp 8852 89
imp 8853 89
imp 1930 8854
imp 8855 89
imp 8856 89
imp 326 8857
imp 8858 89
imp 8859 89
all 8860
imp 8861 89
imp 8862 89
all 8863
imp 8864 89
* 8734 1
* 8866 1696
= 8867 4455
= 6579 358
imp 8869 89
all 8870
imp 8871 89
= 1696 0
imp 8872 8873
= 3303 1053
imp 8875 89
all 8876
imp 8877 89
+ 1486 112
= 8879 1167
= 395 5854
imp 8881 89
all 8882
imp 8883 89
+ 5859 127
= 17 8885
imp 8886 89
all 8887
imp 8888 89
imp 8889 89
imp 8884 8890
imp 8891 89
imp 8892 89
imp 5851 8893
imp 8894 89
imp 8895 89
imp 326 8896
imp 8897 89
imp 8898 89
all 8899
imp 8900 89
imp 8901 89
all 8902
imp 8903 89
+ 386 357
* 59 8905
= 8906 17
imp 8907 89
imp 461 8908
imp 8909 89
imp 8910 89
imp 8904 8911
imp 8912 89
imp 8913 89
imp 6624 8914
imp 8915 89
imp 8916 89
imp 8880 8917
imp 8918 89
imp 8919 89
all 8920
imp 8921 89
imp 8922 89
all 8923
imp 8924 89
imp 8925 89
all 8926
imp 8927 89
imp 8928 89
all 8929
imp 8930 89
imp 8878 8931
imp 8932 89
imp 8874 8933
imp 8934 89
imp 8868 8935
imp 8865 8936
imp 8810 8937
imp 8841 8938
imp 8814 8939
+ 358 397
= 8941 1053
* 1167 396
s 8943
+ 8944 1
= 8945 5387
imp 8946 89
all 8947
imp 8948 89
+ 5392 8943
= 17 8950
imp 8951 89
all 8952
imp 8953 89
imp 8954 89
imp 8949 8955
imp 8956 89
imp 8957 89
imp 5384 8958
imp 8959 89
imp 8960 89
imp 326 8961
imp 8962 89
imp 8963 89
all 8964
imp 8965 89
imp 8966 89
all 8967
imp 8968 89
= 432 1599
imp 8970 89
all 8971
imp 8972 89
+ 1604 112
= 17 8974
imp 8975 89
all 8976
imp 8977 89
imp 8978 89
imp 8973 8979
imp 8980 89
imp 8981 89
imp 1596 8982
imp 8983 89
imp 8984 89
imp 326 8985
imp 8986 89
imp 8987 89
all 8988
imp 8989 89
imp 8990 89
all 8991
imp 8992 89
= 5477 4482
+ 1597 1
= 8995 1053
imp 8996 89
all 8997
imp 8998 89
= 3203 0
imp 8999 9000
= 2220 1521
imp 9002 89
all 9003
imp 9004 89
+ 1167 112
= 9006 1130
= 169 2983
imp 9008 89
all 9009
imp 9010 89
imp 9011 351
all 9012
all 9013
s 2452
* 9015 5
s 9016
= 356 9017
imp 9018 89
all 9019
imp 9020 89
* 1 9017
+ 9022 308
= 17 9023
imp 9024 89
all 9025
imp 9026 89
imp 9027 89
imp 9021 9028
imp 9029 89
imp 9030 89
imp 9014 9031
imp 9032 89
imp 9033 89
imp 326 9034
imp 9035 89
imp 9036 89
all 9037
imp 9038 89
imp 9039 89
all 9040
imp 9041 89
= 395 6599
imp 9043 89
all 9044
imp 9045 89
+ 6604 127
= 17 9047
imp 9048 89
all 9049
imp 9050 89
imp 9051 89
imp 9046 9052
imp 9053 89
imp 9054 89
imp 6596 9055
imp 9056 89
imp 9057 89
imp 326 9058
imp 9059 89
imp 9060 89
all 9061
imp 9062 89
imp 9063 89
all 9064
imp 9065 89
+ 327 386
* 59 9067
= 9068 17
imp 9069 89
imp 461 9070
imp 9071 89
imp 9072 89
imp 9066 9073
imp 9074 89
imp 9075 89
imp 9042 9076
imp 9077 89
imp 9078 89
imp 9007 9079
imp 9080 89
imp 9081 89
all 9082
imp 9083 89
imp 9084 89
all 9085
imp 9086 89
imp 9087 89
all 9088
imp 9089 89
imp 9090 89
all 9091
imp 9092 89
imp 9005 9093
imp 9094 89
imp 9001 9095
imp 9096 89
imp 8994 9097
imp 8993 9098
imp 5674 9099
imp 8969 9100
imp 8942 9101
all 9102
+ 1053 358
= 9104 1521
= 432 1670
imp 9106 89
all 9107
imp 9108 89
+ 1675 112
= 17 9110
imp 9111 89
all 9112
imp 9113 89
imp 9114 89
imp 9109 9115
imp 9116 89
imp 9117 89
imp 1667 9118
imp 9119 89
imp 9120 89
imp 326 9121
imp 9122 89
imp 9123 89
all 9124
imp 9125 89
imp 9126 89
all 9127
imp 9128 89
+ 1668 1
= 9130 1521
imp 9131 89
all 9132
imp 9133 89
= 3143 0
imp 9134 9135
= 2435 1486
imp 9137 89
all 9138
imp 9139 89
+ 1130 112
= 9141 2487
= 169 7958
imp 9143 89
all 9144
imp 9145 89
imp 9146 351
all 9147
all 9148
s 2738
* 9150 5
s 9151
= 356 9152
imp 9153 89
all 9154
imp 9155 89
* 1 9152
+ 9157 308
= 17 9158
imp 9159 89
all 9160
imp 9161 89
imp 9162 89
imp 9156 9163
imp 9164 89
imp 9165 89
imp 9149 9166
imp 9167 89
imp 9168 89
imp 326 9169
imp 9170 89
imp 9171 89
all 9172
imp 9173 89
imp 9174 89
all 9175
imp 9176 89
= 395 9017
imp 9178 89
all 9179
imp 9180 89
+ 9022 127
= 17 9182
imp 9183 89
all 9184
imp 9185 89
imp 9186 89
imp 9181 9187
imp 9188 89
imp 9189 89
imp 9014 9190
imp 9191 89
imp 9192 89
imp 326 9193
imp 9194 89
imp 9195 89
all 9196
imp 9197 89
imp 9198 89
all 9199
imp 9200 89
+ 1045 327
* 59 9202
= 9203 17
imp 9204 89
imp 461 9205
imp 9206 89
imp 9207 89
imp 9201 9208
imp 9209 89
imp 9210 89
imp 9177 9211
imp 9212 89
imp 9213 89
imp 9142 9214
imp 9215 89
imp 9216 89
all 9217
imp 9218 89
imp 9219 89
all 9220
imp 9221 89
imp 9222 89
all 9223
imp 9224 89
imp 9225 89
all 9226
imp 9227 89
imp 9140 9228
imp 9229 89
imp 9136 9230
imp 9231 89
imp 8670 9232
imp 9129 9233
imp 6322 9234
imp 5744 9235
imp 9105 9236
all 9237
all 9238
+ 5385 1
= 9240 1486
imp 9241 89
all 9242
imp 9243 89
= 8700 0
imp 9244 9245
= 2722 1167
imp 9247 89
all 9248
imp 9249 89
+ 2487 112
= 9251 2236
= 169 8069
imp 9253 89
all 9254
imp 9255 89
imp 9256 351
all 9257
all 9258
s 2983
* 9260 5
s 9261
= 356 9262
imp 9263 89
all 9264
imp 9265 89
* 1 9262
+ 9267 308
= 17 9268
imp 9269 89
all 9270
imp 9271 89
imp 9272 89
imp 9266 9273
imp 9274 89
imp 9275 89
imp 9259 9276
imp 9277 89
imp 9278 89
imp 326 9279
imp 9280 89
imp 9281 89
all 9282
imp 9283 89
imp 9284 89
all 9285
imp 9286 89
= 395 9152
imp 9288 89
all 9289
imp 9290 89
+ 9157 127
= 17 9292
imp 9293 89
all 9294
imp 9295 89
imp 9296 89
imp 9291 9297
imp 9298 89
imp 9299 89
imp 9149 9300
imp 9301 89
imp 9302 89
imp 326 9303
imp 9304 89
imp 9305 89
all 9306
imp 9307 89
imp 9308 89
all 9309
imp 9310 89
+ 1166 1045
* 59 9312
= 9313 17
imp 9314 89
imp 461 9315
imp 9316 89
imp 9317 89
imp 9311 9318
imp 9319 89
imp 9320 89
imp 9287 9321
imp 9322 89
imp 9323 89
imp 9252 9324
imp 9325 89
imp 9326 89
all 9327
imp 9328 89
imp 9329 89
all 9330
imp 9331 89
imp 9332 89
all 9333
imp 9334 89
imp 9335 89
all 9336
imp 9337 89
imp 9250 9338
imp 9339 89
imp 9246 9340
imp 9341 89
imp 8702 9342
imp 461 9343
imp 6452 9344
imp 5879 9345
imp 6486 9346
all 9347
all 9348
all 9349
+ 5717 1
= 9351 1167
imp 9352 89
all 9353
imp 9354 89
imp 9355 1112
= 2967 1130
imp 9357 89
all 9358
imp 9359 89
+ 2236 112
= 9361 2452
= 169 8172
imp 9363 89
all 9364
imp 9365 89
imp 9366 351
all 9367
all 9368
s 7958
* 9370 5
s 9371
= 356 9372
imp 9373 89
all 9374
imp 9375 89
* 1 9372
+ 9377 308
= 17 9378
imp 9379 89
all 9380
imp 9381 89
imp 9382 89
imp 9376 9383
imp 9384 89
imp 9385 89
imp 9369 9386
imp 9387 89
imp 9388 89
imp 326 9389
imp 9390 89
imp 9391 89
all 9392
imp 9393 89
imp 9394 89
all 9395
imp 9396 89
= 395 9262
imp 9398 89
all 9399
imp 9400 89
+ 9267 127
= 17 9402
imp 9403 89
all 9404
imp 9405 89
imp 9406 89
imp 9401 9407
imp 9408 89
imp 9409 89
imp 9259 9410
imp 9411 89
imp 9412 89
imp 326 9413
imp 9414 89
imp 9415 89
all 9416
imp 9417 89
imp 9418 89
all 9419
imp 9420 89
imp 9421 1200
imp 9422 89
imp 9423 89
imp 9397 9424
imp 9425 89
imp 9426 89
imp 9362 9427
imp 9428 89
imp 9429 89
all 9430
imp 9431 89
imp 9432 89
all 9433
imp 9434 89
imp 9435 89
all 9436
imp 9437 89
imp 9438 89
all 9439
imp 9440 89
imp 9360 9441
imp 9442 89
imp 9356 9443
imp 9444 89
imp 1106 9445
imp 461 9446
imp 8904 9447
imp 6624 9448
imp 8880 9449
all 9450
all 9451
all 9452
all 9453
= 1043 1130
+ 5852 1
= 9456 433
imp 9457 89
all 9458
imp 9459 89
imp 9460 1112
= 1114 2487
imp 9462 89
all 9463
imp 9464 89
= 1119 2738
s 8061
= 169 9467
imp 9468 89
all 9469
imp 9470 89
imp 9471 351
all 9472
all 9473
s 8069
* 9475 5
s 9476
= 356 9477
imp 9478 89
all 9479
imp 9480 89
* 1 9477
+ 9482 308
= 17 9483
imp 9484 89
all 9485
imp 9486 89
imp 9487 89
imp 9481 9488
imp 9489 89
imp 9490 89
imp 9474 9491
imp 9492 89
imp 9493 89
imp 326 9494
imp 9495 89
imp 9496 89
all 9497
imp 9498 89
imp 9499 89
all 9500
imp 9501 89
imp 9502 1203
imp 9503 89
imp 9504 89
imp 9466 9505
imp 9506 89
imp 9507 89
all 9508
imp 9509 89
imp 9510 89
all 9511
imp 9512 89
imp 9513 89
all 9514
imp 9515 89
imp 9516 89
all 9517
imp 9518 89
imp 9465 9519
imp 9520 89
imp 9461 9521
imp 9522 89
imp 1106 9523
imp 461 9524
imp 1104 9525
imp 9042 9526
imp 9455 9527
all 9528
all 9529
all 9530
all 9531
all 9532
spec 1235 397 2185
spec 9533 434 9534
spec 9454 307 9535
spec 9350 355 9536
spec 9239 8734 9537
spec 9103 435 9538
spec 8940 8731 9539
= 8813 1
+ 434 308
s 9542
+ 397 433
s 9544
= 9545 193
refl 9543
law 9547
subst 9546 9542 396 2185 9548
+ 308 433
+ 51 9550
+ 51 9551
= 1 9545
= 9545 1
+ 9551 51
+ 433 396
+ 51 9556
+ 9557 51
= 9558 1
+ 9550 51
+ 51 9560
+ 9556 51
+ 51 9562
= 9563 245
= 9562 1
+ 51 433
+ 308 9566
+ 433 245
+ 51 1114
= 9568 9569
+ 396 8
+ 5 2188
= 9571 9572
all 9573
spec 34 308 2185
spec 9574 51 9575
spec 9570 433 9576
+ 433 51
+ 308 9578
+ 396 51
+ 433 9580
= 9581 1114
+ 1 396
= 2188 9583
spec 15 433 2185
spec 9584 51 9585
refl 9579
law 9587
subst 9582 9578 9566 9586 9588
+ 9556 1
+ 433 2188
= 9590 9591
+ 396 5
+ 9593 1
= 9594 9571
all 9595
spec 23 308 2185
spec 9596 433 9597
spec 9592 51 9598
subst 9565 9579 9567 9589 9599
subst 9565 9567 9551 9577 9600
refl 9561
law 9602
subst 9564 9560 9551 9601 9603
+ 9557 1
+ 51 9590
= 9605 9606
+ 51 5
+ 9608 1
+ 51 8
= 9609 9610
all 9611
spec 23 51 2185
spec 9612 9550 9613
spec 9607 51 9614
subst 9559 9561 9552 9604 9615
s 9551
= 1 9558
+ 9551 0
s 9619
+ 9557 0
s 9621
= 9622 193
add0 9551
law 9624
refl 9620
law 9626
subst 9623 9619 9551 9625 9627
addS 9551 0
law 9629
subst 9559 9620 9617 9628 9630
refl 9555
law 9632
subst 9618 9555 9617 9631 9633
= 9544 1
+ 9566 308
+ 51 396
+ 9637 433
= 9638 1
+ 51 3203
+ 51 3143
= 9641 245
spec 9584 308 9585
refl 9640
law 9644
subst 9642 3203 9550 9643 9645
+ 9637 1
+ 51 2188
= 9647 9648
spec 9612 433 9613
spec 9649 308 9650
subst 9639 9640 9551 9646 9651
+ 1 433
= 9544 9653
= 397 1
= 1 9580
= 9580 1
+ 433 0
s 9658
+ 396 0
s 9660
= 9661 193
add0 433
law 9663
refl 9659
law 9665
subst 9662 9658 433 9664 9666
addS 433 0
law 9668
subst 9657 9659 434 9667 9669
refl 9578
law 9671
subst 9656 9578 434 9670 9672
subst 9655 9578 9566 9586 9673
refl 9542
law 9675
subst 9654 434 9566 9674 9676
subst 9635 9636 9551 9652 9677
subst 9546 9542 9551 9678 9548
subst 9554 9617 9555 9634 9679
subst 9554 9555 9552 9616 9680
subst 9553 9543 9552 9681 9548
+ 51 308
+ 9566 9683
+ 9637 9566
= 9685 1
+ 433 9683
+ 51 9687
+ 396 9566
+ 51 9689
= 9690 245
= 9689 1
+ 396 245
= 9693 9648
+ 357 8
+ 5 2404
= 9695 9696
all 9697
spec 34 433 2185
spec 9698 51 9699
spec 9694 308 9700
subst 9692 9640 9551 9646 9701
refl 9688
law 9703
subst 9691 9687 9551 9702 9704
spec 9649 9683 9650
subst 9686 9688 9552 9705 9706
+ 9566 355
+ 9637 434
= 9709 9647
= 434 1
+ 308 51
= 1114 9653
spec 15 308 2185
spec 9713 51 9714
= 1 9578
= 9578 1
+ 308 0
s 9718
= 9659 193
add0 308
law 9721
refl 9719
law 9723
subst 9720 9718 308 9722 9724
addS 308 0
law 9726
subst 9717 9719 355 9725 9727
refl 9712
law 9729
subst 9716 9712 355 9728 9730
subst 9711 9712 9683 9715 9731
refl 9708
law 9733
subst 9710 355 9683 9732 9734
+ 1 434
= 8813 9736
refl 8811
law 9738
subst 9737 434 9566 9674 9739
subst 9541 9708 9684 9735 9740
subst 9541 9684 9552 9707 9741
subst 9541 9552 9543 9682 9742
subst 9541 9543 397 9549 9743
mp 8812 9540 9744
= 432 1488
imp 9746 89
all 9747
imp 9748 89
+ 1493 112
= 17 9750
imp 9751 89
all 9752
imp 9753 89
imp 9754 89
imp 9749 9755
imp 9756 89
imp 9757 89
imp 1485 9758
imp 9759 89
imp 9760 89
imp 326 9761
imp 9762 89
imp 9763 89
all 9764
imp 9765 89
imp 9766 89
all 9767
imp 9768 89
* 1486 112
s 9770
+ 9771 1
= 9772 1670
imp 9773 89
all 9774
imp 9775 89
+ 1675 9770
= 17 9777
imp 9778 89
all 9779
imp 9780 89
imp 9781 89
imp 9776 9782
imp 9783 89
imp 9784 89
imp 1667 9785
imp 9786 89
imp 9787 89
imp 326 9788
imp 9789 89
imp 9790 89
all 9791
imp 9792 89
imp 9793 89
all 9794
imp 9795 89
imp 9769 9796
spec 1037 396 2185
spec 9797 17 9798
mp 1806 9799 2185
mp 8810 9745 9800
* 1521 112
s 9802
+ 9803 1
= 9804 1599
imp 9805 89
all 9806
imp 9807 89
+ 1604 9802
= 17 9809
imp 9810 89
all 9811
imp 9812 89
imp 9813 89
imp 9808 9814
imp 9815 89
imp 9816 89
imp 1596 9817
imp 9818 89
imp 9819 89
imp 326 9820
imp 9821 89
imp 9822 89
all 9823
imp 9824 89
imp 9825 89
all 9826
imp 9827 89
imp 7498 9828
spec 1037 433 2185
spec 9829 5 9830
mp 1830 9831 2185
mp 8785 9801 9832
* 1053 112
s 9834
+ 9835 1
= 9836 1933
imp 9837 89
all 9838
imp 9839 89
+ 1938 9834
= 17 9841
imp 9842 89
all 9843
imp 9844 89
imp 9845 89
imp 9840 9846
imp 9847 89
imp 9848 89
imp 1930 9849
imp 9850 89
imp 9851 89
imp 326 9852
imp 9853 89
imp 9854 89
all 9855
imp 9856 89
imp 9857 89
all 9858
imp 9859 89
imp 7854 9860
spec 1037 308 2185
spec 9861 1 9862
mp 7448 9863 2185
mp 8760 9833 9864
* 8734 435
* 9866 1696
= 9867 1
* 5 8731
* 9869 127
* 434 9870
* 435 1
* 9872 112
* 355 9873
+ 9871 9874
* 17 435
* 9876 308
* 397 9877
* 8734 5
* 9879 127
* 434 9880
+ 9878 9881
= 9882 1
* 434 17
* 355 17
+ 9884 9885
* 397 112
* 434 112
+ 9887 9888
* 193 112
= 9889 9890
= 1 357
= 1 9544
subst 9893 9542 396 2185 9676
refl 396
law 9895
subst 9892 396 9542 9894 9896
= 9889 1
+ 7557 7580
+ 17 9899
+ 17 9900
* 9543 17
* 9545 112
= 1 9903
= 9903 1
* 9552 17
+ 51 9557
* 9907 112
= 9908 1
* 9551 17
+ 4091 9910
* 9557 112
+ 4053 9912
= 9913 1
+ 17 9910
+ 112 9912
= 9916 113
= 9912 1
* 9550 17
+ 4091 9919
* 9556 112
+ 4053 9921
= 9922 1
+ 17 9919
+ 112 9921
= 9925 113
= 9921 1
+ 7567 7593
+ 7569 8431
= 9929 1
+ 7557 7593
+ 3684 8431
+ 3684 1
= 9932 9933
refl 9931
law 9935
subst 9934 7593 7580 8436 9936
+ 1 8431
= 9929 9938
refl 9928
law 9940
subst 9939 7567 7557 7575 9941
subst 9930 9931 9899 9937 9942
* 9556 1
+ 7545 7544
= 9944 9945
* 9593 1
+ 7544 59
= 9947 9948
all 9949
spec 80 308 2185
spec 9950 433 9951
spec 9946 17 9952
subst 9927 9928 9899 9943 9953
refl 9924
law 9955
subst 9926 9919 9899 9954 9956
+ 1 9921
= 9922 9958
spec 56 17 2185
refl 9920
law 9961
subst 9959 4091 17 9960 9962
subst 9923 9924 9900 9957 9963
* 9557 1
+ 55 9944
= 9965 9966
* 9608 1
+ 55 59
= 9968 9969
all 9970
spec 80 51 2185
spec 9971 9550 9972
spec 9967 17 9973
subst 9918 9920 9900 9964 9974
refl 9915
law 9976
subst 9917 9910 9900 9975 9977
+ 1 9912
= 9913 9979
refl 9911
law 9981
subst 9980 4091 17 9960 9982
subst 9914 9915 9901 9978 9983
* 9907 1
+ 55 9965
= 9985 9986
spec 9971 9551 9972
spec 9987 17 9988
subst 9909 9911 9901 9984 9989
= 9903 7595
refl 9902
law 9992
subst 9991 9543 9552 9681 9993
subst 9905 9906 9901 9990 9994
subst 9904 9902 9901 9995 9993
+ 17 7580
+ 17 7557
+ 9997 9998
+ 112 3745
+ 112 3684
+ 10000 10001
= 10002 1
+ 7580 9998
+ 17 10004
+ 3745 10001
+ 112 10006
= 10007 113
= 10006 1
+ 7580 7557
+ 17 10010
+ 3745 3684
+ 112 10012
= 10013 113
+ 3745 1
+ 1 3745
= 10015 10016
spec 15 7580 2185
spec 10017 7557 10018
refl 10011
law 10020
subst 10014 10010 9899 10019 10021
+ 3745 113
+ 112 10015
= 10023 10024
* 127 357
+ 10026 8
+ 10026 1
+ 5 10028
= 10027 10029
all 10030
spec 34 7580 2185
spec 10031 17 10032
spec 10025 7557 10033
subst 10009 10011 9900 10022 10034
refl 10005
law 10036
subst 10008 10004 9900 10035 10037
+ 10000 1
= 10039 10024
+ 127 5
+ 10041 1
+ 127 8
= 10042 10043
all 10044
spec 23 17 2185
spec 10045 7580 10046
spec 10040 9998 10047
subst 10003 10005 9901 10038 10048
+ 9997 9885
+ 10000 9888
= 10051 10039
= 9888 1
* 9683 17
* 9566 112
= 10055 1
+ 4091 7567
+ 4053 7569
= 10058 1
+ 17 7567
+ 112 7569
= 10061 113
refl 10060
law 10063
subst 10062 7567 7557 7575 10064
+ 1 7569
= 10058 10066
refl 10057
law 10068
subst 10067 4091 17 9960 10069
subst 10059 10060 9998 10065 10070
* 9566 1
+ 55 7545
= 10072 10073
spec 9971 308 9972
spec 10074 17 10075
subst 10056 10057 9998 10071 10076
= 9888 7595
refl 9885
law 10079
subst 10078 355 9683 9732 10080
subst 10053 10054 9998 10077 10081
refl 10050
law 10083
subst 10052 9885 9998 10082 10084
+ 1 9888
= 9889 10086
= 9887 1
* 9566 17
* 9637 112
= 10090 1
+ 4091 7593
+ 4053 8431
= 10093 1
+ 17 7593
+ 112 8431
= 10096 113
refl 10095
law 10098
subst 10097 7593 7580 8436 10099
= 10093 9938
refl 10092
law 10102
subst 10101 4091 17 9960 10103
subst 10094 10095 9997 10100 10104
* 9637 1
+ 55 7544
= 10106 10107
spec 9971 433 9972
spec 10108 17 10109
subst 10091 10092 9997 10105 10110
= 9887 7595
refl 9884
law 10113
subst 10112 434 9566 9674 10114
subst 10088 10089 9997 10111 10115
refl 9886
law 10117
subst 10087 9884 9997 10116 10118
subst 9898 10050 9999 10085 10119
subst 9898 9999 9901 10049 10120
subst 9898 9901 9902 9996 10121
subst 9891 9542 396 9897 10122
* 397 1
+ 10124 9881
= 10125 9889
= 1 9877
+ 433 355
= 10128 396
imp 6390 1112
imp 3333 7343
imp 10131 89
imp 10132 89
imp 6396 10133
imp 10134 89
imp 10135 89
all 10136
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
imp 6395 10147
imp 10148 89
imp 10130 10149
imp 10150 89
+ 396 434
= 10152 357
* 70 308
= 10154 112
imp 8865 10155
imp 1806 10156
imp 7662 10157
imp 10153 10158
imp 7703 10159
+ 357 397
= 10161 386
= 3334 127
imp 8993 10163
imp 3467 10164
imp 7769 10165
imp 10162 10166
imp 7743 10167
all 10168
+ 386 358
= 10170 327
imp 9129 6156
imp 1194 10172
imp 1157 10173
imp 10171 10174
imp 7817 10175
all 10176
all 10177
imp 461 1196
imp 2287 10179
imp 3333 10180
imp 6396 10181
imp 7927 10182
all 10183
all 10184
all 10185
imp 7941 1112
imp 8009 1200
imp 10188 89
imp 10189 89
imp 7985 10190
imp 10191 89
imp 10192 89
imp 7949 10193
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
imp 7947 10207
imp 10208 89
imp 10187 10209
imp 10210 89
imp 2514 1453
imp 2263 10212
imp 7673 10213
imp 10211 10214
all 10215
all 10216
all 10217
all 10218
= 8048 433
imp 10220 89
all 10221
imp 10222 89
imp 10223 1112
= 1114 1158
imp 10225 89
all 10226
imp 10227 89
= 1119 2228
imp 8096 1203
imp 10230 89
imp 10231 89
imp 10229 10232
imp 10233 89
imp 10234 89
all 10235
imp 10236 89
imp 10237 89
all 10238
imp 10239 89
imp 10240 89
all 10241
imp 10242 89
imp 10243 89
all 10244
imp 10245 89
imp 10228 10246
imp 10247 89
imp 10224 10248
imp 10249 89
= 1043 1129
imp 2479 1454
imp 10251 10252
imp 10250 10253
all 10254
all 10255
all 10256
all 10257
all 10258
spec 1463 396 2185
spec 10259 433 10260
spec 10219 127 10261
spec 10186 355 10262
spec 10178 17 10263
spec 10169 5 10264
spec 10160 8731 10265
mp 10151 10266 2185
= 10152 1
subst 9893 9542 9551 9678 9676
= 10152 2188
refl 10128
law 10271
subst 10270 355 9683 9732 10272
subst 10268 9687 9551 9702 10273
subst 10268 9551 9542 10269 10274
subst 10268 9542 396 2185 10275
mp 10129 10267 10276
mp 1806 10277 2185
mp 1830 10278 2185
mp 8760 10279 9864
refl 9870
law 10281
subst 10127 9870 17 10280 10282
* 434 1
+ 9887 10284
= 10285 9889
= 1 9880
= 9542 396
imp 6421 2200
imp 6452 6160
imp 10290 89
imp 10291 89
imp 3333 10292
imp 10293 89
imp 10294 89
imp 6428 10295
imp 10296 89
imp 10297 89
all 10298
imp 10299 89
imp 10300 89
all 10301
imp 10302 89
imp 10303 89
all 10304
imp 10305 89
imp 10306 89
all 10307
imp 10308 89
imp 6426 10309
imp 10310 89
imp 10289 10311
imp 10312 89
= 2220 358
imp 10314 89
all 10315
imp 10316 89
imp 10317 1112
= 3303 386
imp 10319 89
all 10320
imp 10321 89
= 8879 1166
imp 8904 1200
imp 10324 89
imp 10325 89
imp 2263 10326
imp 10327 89
imp 10328 89
imp 10323 10329
imp 10330 89
imp 10331 89
all 10332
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
imp 10322 10343
imp 10344 89
imp 10318 10345
imp 10346 89
= 9544 357
* 8866 127
= 10349 112
imp 7854 10350
imp 8810 10351
imp 7662 10352
imp 10348 10353
imp 10347 10354
= 2435 1053
imp 10356 89
all 10357
imp 10358 89
imp 10359 3206
= 2220 327
imp 10361 89
all 10362
imp 10363 89
= 9006 1129
imp 9066 7679
imp 10366 89
imp 10367 89
imp 2479 10368
imp 10369 89
imp 10370 89
imp 10365 10371
imp 10372 89
imp 10373 89
all 10374
imp 10375 89
imp 10376 89
all 10377
imp 10378 89
imp 10379 89
all 10380
imp 10381 89
imp 10382 89
all 10383
imp 10384 89
imp 10364 10385
imp 10386 89
imp 10360 10387
imp 10388 89
+ 358 396
= 10390 386
= 1549 127
imp 7498 10392
imp 5674 10393
imp 7769 10394
imp 10391 10395
imp 10389 10396
all 10397
= 2722 1521
imp 10399 89
all 10400
imp 10401 89
imp 10402 3146
= 2435 1045
imp 10404 89
all 10405
imp 10406 89
= 9141 1158
imp 9201 7719
imp 10409 89
imp 10410 89
imp 2765 10411
imp 10412 89
imp 10413 89
imp 10408 10414
imp 10415 89
imp 10416 89
all 10417
imp 10418 89
imp 10419 89
all 10420
imp 10421 89
imp 10422 89
all 10423
imp 10424 89
imp 10425 89
all 10426
imp 10427 89
imp 10407 10428
imp 10429 89
imp 10403 10430
imp 10431 89
+ 1053 357
= 10433 327
imp 9769 3335
imp 6322 10435
imp 1157 10436
imp 10434 10437
imp 10432 10438
all 10439
all 10440
= 2967 1486
imp 10442 89
all 10443
imp 10444 89
imp 10445 7781
= 2722 1166
imp 10447 89
all 10448
imp 10449 89
= 9251 1121
imp 9311 7793
imp 10452 89
imp 10453 89
imp 3010 10454
imp 10455 89
imp 10456 89
imp 10451 10457
imp 10458 89
imp 10459 89
all 10460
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
imp 10450 10471
imp 10472 89
imp 10446 10473
imp 10474 89
imp 461 6156
imp 6452 10476
imp 3333 10477
imp 6428 10478
imp 10475 10479
all 10480
all 10481
all 10482
= 7937 1167
imp 10484 89
all 10485
imp 10486 89
imp 10487 1112
= 2967 1129
imp 10489 89
all 10490
imp 10491 89
= 9361 2451
imp 7985 9424
imp 10494 89
imp 10495 89
imp 10493 10496
imp 10497 89
imp 10498 89
all 10499
imp 10500 89
imp 10501 89
all 10502
imp 10503 89
imp 10504 89
all 10505
imp 10506 89
imp 10507 89
all 10508
imp 10509 89
imp 10492 10510
imp 10511 89
imp 10488 10512
imp 10513 89
imp 8904 1453
imp 2263 10515
imp 10323 10516
imp 10514 10517
all 10518
all 10519
all 10520
all 10521
spec 10259 434 10260
spec 10522 112 10523
spec 10483 308 10524
spec 10441 17 10525
spec 10398 435 10526
spec 10355 1 10527
mp 10313 10528 2185
mp 10288 10529 2185
mp 1806 10530 2185
mp 8785 10531 9832
mp 7448 10532 2185
refl 9873
law 10534
subst 10287 9873 17 10533 10535
subst 10286 17 9873 10536 10118
subst 10126 17 9870 10283 10537
subst 9883 9886 8734 10123 10538
* 1 4818
* 5 2117
* 1 10541
* 308 433
* 112 10543
* 5 10544
* 1 10545
* 5 3684
* 1 10547
* 1 4759
* 127 308
* 5 10550
* 1 10551
* 127 10543
* 5 10553
* 1 10554
* 5 3792
* 1 10556
+ 10555 10557
+ 10552 10558
+ 10549 10559
+ 10548 10560
+ 10546 10561
+ 10542 10562
+ 10540 10563
= 1 9882
+ 10546 10548
+ 10542 10566
+ 10540 10567
+ 10560 10568
* 17 10543
* 5 10570
* 433 396
* 308 10572
* 17 10573
* 5 10574
* 17 3826
* 5 10576
+ 10575 10577
+ 10571 10578
+ 7558 10579
* 5 3915
* 17 3792
* 5 10582
* 127 10572
* 17 10584
* 5 10585
* 127 396
* 17 10587
* 5 10588
+ 10586 10589
+ 10583 10590
+ 10581 10591
+ 10580 10592
= 10593 1
+ 10548 10559
+ 10546 10595
+ 10542 10596
+ 10540 10597
+ 10549 10598
+ 10589 10579
+ 10586 10600
+ 10583 10601
+ 10581 10602
+ 7558 10603
= 10604 1
+ 10549 10597
+ 10540 10606
+ 7558 10602
+ 10581 10608
+ 10581 1
= 10609 10610
= 10608 1
+ 10549 10596
+ 10542 10613
+ 7558 10601
+ 10583 10615
+ 10583 1
= 10616 10617
= 10615 1
+ 10549 10595
+ 10546 10620
+ 7558 10600
+ 10586 10622
+ 10586 1
= 10623 10624
+ 10589 1
+ 7558 10626
+ 7558 1
+ 10589 10628
= 10627 10629
* 17 3684
+ 10631 8
+ 10631 1
+ 5 10633
= 10632 10634
all 10635
spec 34 10549 2185
spec 10636 10548 10637
spec 10630 10559 10638
refl 10621
law 10640
subst 10625 10620 10561 10639 10641
+ 7558 10624
+ 10586 10628
= 10643 10644
spec 10636 10546 10637
spec 10645 10595 10646
subst 10619 10621 10562 10642 10647
refl 10614
law 10649
subst 10618 10613 10562 10648 10650
+ 7558 10617
+ 10583 10628
= 10652 10653
spec 10636 10542 10637
spec 10654 10596 10655
subst 10612 10614 10563 10651 10656
refl 10607
law 10658
subst 10611 10606 10563 10657 10659
+ 7558 10610
+ 10581 10628
= 10661 10662
spec 10636 10540 10637
spec 10663 10597 10664
subst 10605 10607 10564 10660 10665
+ 10559 10568
+ 10549 10667
+ 10579 10592
+ 7558 10669
= 10670 10628
= 10669 1
+ 10548 10558
+ 10546 10673
+ 10542 10674
+ 10540 10675
+ 10552 10676
+ 10589 10578
+ 10586 10678
+ 10583 10679
+ 10581 10680
+ 10571 10681
= 10682 1
+ 10552 10675
+ 10540 10684
+ 10571 10680
+ 10581 10686
= 10687 10610
= 10686 1
+ 10552 10674
+ 10542 10690
+ 10571 10679
+ 10583 10692
= 10693 10617
= 10692 1
+ 10552 10673
+ 10546 10696
+ 10571 10678
+ 10586 10698
= 10699 10624
+ 10571 10626
+ 10571 1
+ 10589 10702
= 10701 10703
* 112 10572
* 17 10705
+ 10706 8
+ 10706 1
+ 5 10708
= 10707 10709
all 10710
spec 34 10552 2185
spec 10711 10548 10712
spec 10704 10558 10713
refl 10697
law 10715
subst 10700 10696 10595 10714 10716
+ 10571 10624
+ 10586 10702
= 10718 10719
spec 10711 10546 10712
spec 10720 10673 10721
subst 10695 10697 10596 10717 10722
refl 10691
law 10724
subst 10694 10690 10596 10723 10725
+ 10571 10617
+ 10583 10702
= 10727 10728
spec 10711 10542 10712
spec 10729 10674 10730
subst 10689 10691 10597 10726 10731
refl 10685
law 10733
subst 10688 10684 10597 10732 10734
+ 10571 10610
+ 10581 10702
= 10736 10737
spec 10711 10540 10712
spec 10738 10675 10739
subst 10683 10685 10598 10735 10740
+ 10558 10568
+ 10552 10742
+ 10578 10592
+ 10571 10744
= 10745 10702
= 10744 1
+ 10548 10557
+ 10546 10748
+ 10542 10749
+ 10540 10750
+ 10555 10751
+ 10589 10577
+ 10586 10753
+ 10583 10754
+ 10581 10755
+ 10575 10756
= 10757 1
+ 10555 10750
+ 10540 10759
+ 10575 10755
+ 10581 10761
= 10762 10610
= 10761 1
+ 10555 10749
+ 10542 10765
+ 10575 10754
+ 10583 10767
= 10768 10617
= 10767 1
+ 10555 10748
+ 10546 10771
+ 10575 10753
+ 10586 10773
= 10774 10624
+ 10575 10626
+ 10575 1
+ 10589 10777
= 10776 10778
* 396 357
* 433 10780
* 112 10781
* 17 10782
+ 10783 8
+ 10783 1
+ 5 10785
= 10784 10786
all 10787
spec 34 10555 2185
spec 10788 10548 10789
spec 10779 10557 10790
refl 10772
law 10792
subst 10775 10771 10673 10791 10793
+ 10575 10624
+ 10586 10777
= 10795 10796
spec 10788 10546 10789
spec 10797 10748 10798
subst 10770 10772 10674 10794 10799
refl 10766
law 10801
subst 10769 10765 10674 10800 10802
+ 10575 10617
+ 10583 10777
= 10804 10805
spec 10788 10542 10789
spec 10806 10749 10807
subst 10764 10766 10675 10803 10808
refl 10760
law 10810
subst 10763 10759 10675 10809 10811
+ 10575 10610
+ 10581 10777
= 10813 10814
spec 10788 10540 10789
spec 10815 10750 10816
subst 10758 10760 10676 10812 10817
+ 10557 10568
+ 10555 10819
+ 10577 10592
+ 10575 10821
= 10822 10777
= 10821 1
+ 10557 10567
+ 10540 10825
+ 10577 10591
+ 10581 10827
= 10828 10610
= 10827 1
+ 10557 10566
+ 10542 10831
+ 10577 10590
+ 10583 10833
= 10834 10617
= 10833 1
+ 10557 10548
+ 10546 10837
+ 10577 10589
+ 10586 10839
= 10840 10624
+ 10577 1
+ 1 10577
= 10842 10843
spec 15 10557 2185
spec 10844 10548 10845
refl 10838
law 10847
subst 10841 10837 10748 10846 10848
+ 10577 10624
+ 10586 10842
= 10850 10851
* 112 3945
* 17 10853
+ 10854 8
+ 10854 1
+ 5 10856
= 10855 10857
all 10858
spec 34 10557 2185
spec 10859 10546 10860
spec 10852 10548 10861
subst 10836 10838 10749 10849 10862
refl 10832
law 10864
subst 10835 10831 10749 10863 10865
+ 10577 10617
+ 10583 10842
= 10867 10868
spec 10859 10542 10860
spec 10869 10566 10870
subst 10830 10832 10750 10866 10871
refl 10826
law 10873
subst 10829 10825 10750 10872 10874
+ 10577 10610
+ 10581 10842
= 10876 10877
spec 10859 10540 10860
spec 10878 10567 10879
subst 10824 10826 10751 10875 10880
refl 10820
law 10882
subst 10823 10819 10751 10881 10883
+ 10578 1
+ 10575 10842
= 10885 10886
+ 10783 5
+ 10888 1
= 10889 10784
all 10890
spec 23 10555 2185
spec 10891 10557 10892
spec 10887 10568 10893
subst 10747 10820 10752 10884 10894
subst 10747 10752 10676 10818 10895
refl 10743
law 10897
subst 10746 10742 10676 10896 10898
+ 10579 1
+ 10571 10885
= 10900 10901
+ 10706 5
+ 10903 1
= 10904 10707
all 10905
spec 23 10552 2185
spec 10906 10558 10907
spec 10902 10568 10908
subst 10672 10743 10677 10899 10909
subst 10672 10677 10598 10741 10910
refl 10668
law 10912
subst 10671 10667 10598 10911 10913
+ 10580 1
+ 7558 10900
= 10915 10916
+ 10631 5
+ 10918 1
= 10919 10632
all 10920
spec 23 10549 2185
spec 10921 10559 10922
spec 10917 10568 10923
subst 10594 10668 10599 10914 10924
subst 10594 10599 10564 10666 10925
+ 10560 9874
+ 10580 9881
= 10928 10915
= 9881 1
+ 10540 10548
* 9683 10931
+ 10581 10589
* 9566 10933
= 10934 1
+ 10542 10546
+ 10931 10936
+ 10583 10586
+ 10933 10938
= 10939 1
+ 10548 10936
+ 10540 10941
+ 10589 10938
+ 10581 10943
= 10944 10610
= 10943 1
+ 10548 10546
+ 10542 10947
+ 10589 10586
+ 10583 10949
= 10950 10617
+ 1 10589
= 10626 10952
spec 15 10548 2185
spec 10953 10546 10954
refl 10948
law 10956
subst 10951 10947 10566 10955 10957
+ 10589 10617
+ 10583 10626
= 10959 10960
* 308 357
* 112 10962
* 17 10963
+ 10964 8
+ 10964 1
+ 5 10966
= 10965 10967
all 10968
spec 34 10548 2185
spec 10969 10542 10970
spec 10961 10546 10971
subst 10946 10948 10567 10958 10972
refl 10942
law 10974
subst 10945 10941 10567 10973 10975
+ 10933 1
+ 10581 10626
= 10977 10978
* 17 2117
+ 10980 5
+ 10981 1
+ 10980 8
= 10982 10983
all 10984
spec 23 10540 2185
spec 10985 10548 10986
spec 10979 10936 10987
subst 10940 10942 10568 10976 10988
* 51 10931
* 308 10931
+ 10990 10991
* 51 10933
* 433 10933
+ 10993 10994
= 10995 1
+ 10931 10991
+ 10933 10994
= 10998 10977
= 10994 1
* 308 10540
* 308 10548
+ 11001 11002
* 433 10581
* 433 10589
+ 11004 11005
= 11006 1
+ 10542 11002
+ 10583 11005
= 11009 10617
= 11005 1
* 308 10547
* 1 11012
* 433 10588
* 5 11014
= 11015 59
= 11014 1
* 308 3684
* 5 11018
* 433 10587
* 17 11020
= 11021 70
= 11020 1
* 2117 433
* 3792 1
* 127 7545
= 11025 11026
* 7591 1
* 308 59
= 11028 11029
all 11030
spec 86 112 2185
spec 11031 308 11032
spec 11027 433 11033
* 308 112
* 11035 433
* 433 127
* 11037 396
= 11038 8420
spec 7573 112 7574
refl 11036
law 11041
subst 11039 11035 2117 11040 11042
= 1 11038
* 11037 1
* 127 1
* 433 11046
= 11045 11047
spec 7609 112 7610
spec 11048 433 11049
subst 11044 11036 11018 11050 11042
subst 11023 11036 11024 11043 11051
subst 11023 11024 10544 11034 11052
refl 11019
law 11054
subst 11022 11018 10544 11053 11055
* 2053 3684
spec 7583 3684 7589
* 7591 3684
* 7593 10587
* 1 10587
= 11060 11061
refl 11059
law 11063
subst 11062 7591 2053 7597 11064
= 1 11060
spec 7604 3684 7611
subst 11066 11059 11012 11067 11064
subst 11017 11059 11057 11065 11068
subst 11017 11057 11019 11058 11069
subst 11017 11019 10545 11056 11070
refl 11013
law 11072
subst 11016 11012 10545 11071 11073
* 1 308
* 11075 10547
* 3576 1
* 5 7545
= 11077 11078
spec 86 1 2185
spec 85 308 11080
spec 11079 10547 11081
* 308 1
* 11083 10547
* 8447 10588
* 1 10588
= 11085 11086
spec 7573 1 7574
refl 11084
law 11089
subst 11087 11083 11075 11088 11090
= 1 11085
* 8447 1
* 433 59
= 11093 11094
spec 7609 1 7610
spec 11095 10547 11096
subst 11092 11084 11002 11097 11090
subst 11011 11084 11076 11091 11098
subst 11011 11076 11013 11082 11099
subst 11011 11013 10546 11074 11100
refl 11008
law 11102
subst 11010 11002 10546 11101 11103
+ 1 11005
= 11006 11105
= 11004 1
* 308 4818
* 1 11108
* 433 3915
* 5 11110
= 11111 59
= 11110 1
* 5 11035
* 17 11037
= 11115 70
refl 11114
law 11117
subst 11116 11035 2117 11040 11118
* 2053 112
spec 7583 112 7589
* 7591 112
* 7593 127
* 1 127
= 11123 11124
refl 11122
law 11126
subst 11125 7591 2053 7597 11127
= 1 11123
spec 7604 112 7611
subst 11129 11122 11108 11130 11127
subst 11113 11122 11120 11128 11131
subst 11113 11120 11114 11121 11132
subst 11113 11114 10541 11119 11133
refl 11109
law 11135
subst 11112 11108 10541 11134 11136
* 11075 4818
spec 11079 4818 11081
* 11083 4818
* 8447 3915
* 1 3915
= 11141 11142
refl 11140
law 11144
subst 11143 11083 11075 11088 11145
= 1 11141
spec 11095 4818 11096
subst 11147 11140 11001 11148 11145
subst 11107 11140 11138 11146 11149
subst 11107 11138 11109 11139 11150
subst 11107 11109 10542 11137 11151
refl 11003
law 11153
subst 11106 11001 10542 11152 11154
subst 11007 11008 10936 11104 11155
* 433 10610
+ 11004 7545
= 11157 11158
* 396 8
+ 7605 7544
= 11160 11161
all 11162
spec 74 308 2185
spec 11163 10540 11164
spec 11159 10548 11165
subst 11000 11003 10936 11156 11166
refl 10997
law 11168
subst 10999 10991 10936 11167 11169
+ 1 10994
= 10995 11171
= 10993 1
* 51 10540
* 51 10548
+ 11174 11175
* 51 10581
* 51 10589
+ 11177 11178
= 11179 1
+ 10540 11175
+ 10581 11178
= 11182 10610
spec 56 10548 2185
refl 11181
law 11185
subst 11183 11175 10548 11184 11186
+ 1 11178
= 11179 11188
spec 56 10540 2185
refl 11176
law 11191
subst 11189 11174 10540 11190 11192
subst 11180 11181 10931 11187 11193
* 51 10610
+ 11177 55
= 11195 11196
* 51 8
+ 312 55
= 11198 11199
all 11200
spec 74 51 2185
spec 11201 10540 11202
spec 11197 10548 11203
subst 11173 11176 10931 11194 11204
refl 10992
law 11206
subst 11172 10990 10931 11205 11207
subst 10996 10997 10937 11170 11208
spec 10074 10931 10075
subst 10935 10992 10937 11209 11210
subst 10935 10937 10568 10989 11211
* 9683 9873
* 9566 9880
= 11214 10072
= 9880 1
* 1 3576
+ 64 11217
* 11218 112
* 5 8441
+ 7562 11220
* 11221 127
= 11222 1
* 64 112
* 11217 112
+ 11224 11225
* 7562 127
* 11220 127
+ 11227 11228
= 11229 1
+ 10540 11225
+ 10581 11228
= 11232 10610
= 11228 1
* 3576 112
* 1 11235
* 8441 127
* 5 11237
= 11238 59
= 11237 1
* 5 7569
* 396 127
* 17 11242
= 11243 70
spec 8434 112 8435
refl 11241
law 11246
subst 11244 7569 3684 11245 11247
spec 8444 112 8445
subst 11240 11241 10547 11248 11249
refl 11236
law 11251
subst 11239 11235 10547 11250 11252
* 11220 1
* 5 8442
= 11254 11255
spec 85 3576 11080
spec 11256 112 11257
subst 11234 11236 10548 11253 11258
refl 11231
law 11260
subst 11233 11225 10548 11259 11261
+ 1 11228
= 11229 11263
* 7562 1
* 5 70
= 11265 11266
spec 85 5 11080
spec 11267 112 11268
refl 11226
law 11270
subst 11264 11224 10540 11269 11271
subst 11230 11231 10931 11262 11272
* 11221 1
+ 11265 11254
= 11274 11275
+ 7564 5
* 11277 1
+ 7627 59
= 11278 11279
all 11280
spec 80 64 2185
spec 11281 11217 11282
spec 11276 112 11283
subst 11223 11226 10931 11273 11284
= 9880 11124
= 9879 1
+ 5 3576
* 11288 1
+ 17 8441
* 11290 5
= 11291 1
+ 59 11077
* 8441 5
+ 69 11294
= 11295 1
+ 64 11077
+ 7562 11294
+ 7562 1
= 11298 11299
= 11294 1
* 5 7572
* 17 2084
= 11303 1
* 64 433
spec 11267 433 11268
* 69 396
= 11307 8420
= 70 3668
spec 66 5 2185
spec 11309 1 11310
refl 3334
law 11312
subst 11308 59 64 11311 11313
= 1 11307
spec 7587 1 7588
spec 84 433 11316
subst 11315 3334 11302 11317 11313
subst 11304 3334 11305 11314 11318
subst 11304 11305 11217 11306 11319
* 17 7605
= 11321 70
spec 8434 1 8435
refl 11078
law 11324
subst 11322 7545 7572 11323 11325
spec 8444 1 8445
subst 11301 11078 11302 11326 11327
subst 11301 11302 11217 11320 11328
refl 11297
law 11330
subst 11300 11077 11217 11329 11331
+ 1 11294
= 11295 11333
refl 11293
law 11335
subst 11334 59 64 11311 11336
subst 11296 11297 11218 11332 11337
* 11290 1
+ 70 8442
= 11339 11340
* 135 1
+ 530 59
= 11342 11343
all 11344
spec 80 5 2185
spec 11345 3576 11346
spec 11341 1 11347
subst 11292 11293 11218 11338 11348
= 9879 64
= 8734 1
* 9566 5
* 9637 17
= 11353 1
+ 312 8447
+ 4091 8449
= 11356 1
+ 5 8447
+ 17 8449
= 11359 25
refl 11358
law 11361
subst 11360 8447 3576 8452 11362
+ 1 8449
= 11356 11364
spec 56 5 2185
refl 11355
law 11367
subst 11365 312 5 11366 11368
subst 11357 11358 11288 11363 11369
spec 10108 5 10109
subst 11354 11355 11288 11370 11371
= 8734 3668
refl 435
law 11374
subst 11373 434 9566 9674 11375
subst 11351 11352 11288 11372 11376
refl 9872
law 11378
subst 11350 435 11288 11377 11379
subst 11287 11289 11218 11349 11380
subst 11286 9872 11218 11381 10535
subst 11216 11219 10931 11285 11382
refl 11213
law 11384
subst 11215 9873 10931 11383 11385
* 1 9880
= 9881 11387
refl 9874
law 11389
subst 11388 355 9683 9732 11390
subst 10930 11213 10932 11386 11391
subst 10930 10932 10568 11212 11392
refl 10927
law 11394
subst 10929 9874 10568 11393 11395
+ 1 9881
= 9882 11397
= 9878 1
+ 10549 10552
* 9566 11400
+ 7558 10571
* 9637 11402
= 11403 1
+ 11400 10558
+ 11402 1
+ 7558 10702
= 11406 11407
spec 10921 10552 10922
spec 11408 10558 11409
* 51 11400
* 433 11400
+ 11411 11412
* 51 11402
* 396 11402
+ 11414 11415
= 11416 1
+ 11400 11412
+ 11402 11415
= 11419 11406
= 11415 1
+ 10557 10555
spec 10844 10555 10845
* 433 10549
* 433 10552
+ 11424 11425
* 396 7558
* 396 10571
+ 11427 11428
= 11429 1
+ 10557 11425
+ 10577 11428
= 11432 10842
= 11428 1
* 433 10551
* 1 11435
* 396 10570
* 5 11437
= 11438 59
= 11437 1
* 433 10550
* 5 11441
* 396 10543
* 17 11443
= 11444 70
= 11443 1
* 127 3115
* 396 433
* 308 11448
= 11449 11083
spec 8434 308 8435
refl 11447
law 11452
subst 11450 3115 10543 11451 11453
* 3792 308
* 3826 1
* 308 7544
= 11456 11457
all 11095
spec 86 127 2185
spec 11459 433 11460
spec 11458 308 11461
* 11037 308
* 396 308
* 11464 433
= 11465 7572
spec 8434 127 8435
refl 11463
law 11468
subst 11466 11037 3792 11467 11469
= 1 11465
* 11464 1
* 396 11083
= 11472 11473
spec 8464 127 8465
spec 11474 308 11475
subst 11471 11463 11441 11476 11469
subst 11446 11463 11455 11470 11477
subst 11446 11455 11447 11462 11478
subst 11446 11447 10553 11454 11479
refl 11442
law 11481
subst 11445 11441 10553 11480 11482
* 3576 10550
spec 8444 10550 8445
* 8447 10550
* 8449 10543
* 1 10543
= 11487 11488
refl 11486
law 11490
subst 11489 8447 3576 8452 11491
= 1 11487
spec 8459 10550 8466
subst 11493 11486 11435 11494 11491
subst 11440 11486 11484 11492 11495
subst 11440 11484 11442 11485 11496
subst 11440 11442 10554 11483 11497
refl 11436
law 11499
subst 11439 11435 10554 11498 11500
* 7572 10551
* 2084 1
* 5 7544
= 11503 11504
spec 85 433 11080
spec 11505 10551 11506
* 7545 10551
* 7605 10570
* 1 10570
= 11509 11510
refl 11508
law 11512
subst 11511 7545 7572 11323 11513
= 1 11509
spec 8464 1 8465
spec 7608 10551 11516
subst 11515 11508 11425 11517 11513
subst 11434 11508 11502 11514 11518
subst 11434 11502 11436 11507 11519
subst 11434 11436 10555 11501 11520
refl 11431
law 11522
subst 11433 11425 10555 11521 11523
+ 1 11428
= 11429 11525
= 11427 1
* 433 4759
* 1 11528
* 396 7557
* 5 11530
= 11531 59
= 11530 1
* 5 11037
* 17 11464
= 11535 70
refl 11534
law 11537
subst 11536 11037 3792 11467 11538
* 3576 127
spec 8444 127 8445
* 8447 127
* 8449 308
= 11543 11075
refl 11542
law 11545
subst 11544 8447 3576 8452 11546
= 1 11543
spec 8459 127 8466
subst 11548 11542 11528 11549 11546
subst 11533 11542 11540 11547 11550
subst 11533 11540 11534 11541 11551
subst 11533 11534 10556 11539 11552
refl 11529
law 11554
subst 11532 11528 10556 11553 11555
* 7572 4759
spec 11505 4759 11506
* 7545 4759
* 7605 7557
* 1 7557
= 11560 11561
refl 11559
law 11563
subst 11562 7545 7572 11323 11564
= 1 11560
spec 7608 4759 11516
subst 11566 11559 11424 11567 11564
subst 11527 11559 11557 11565 11568
subst 11527 11557 11529 11558 11569
subst 11527 11529 10557 11556 11570
refl 11426
law 11572
subst 11526 11424 10557 11571 11573
subst 11430 11431 11422 11524 11574
* 396 10628
+ 11427 7544
= 11576 11577
* 357 8
* 357 1
+ 8460 11580
= 11579 11581
all 11582
spec 74 433 2185
spec 11583 10549 11584
spec 11578 10552 11585
subst 11421 11426 11422 11575 11586
subst 11421 11422 10558 11423 11587
refl 11418
law 11589
subst 11420 11412 10558 11588 11590
+ 1 11415
= 11416 11592
= 11414 1
* 51 10549
* 51 10552
+ 11595 11596
* 51 7558
* 51 10571
+ 11598 11599
= 11600 1
+ 10549 11596
+ 7558 11599
= 11603 10628
spec 56 10552 2185
refl 11602
law 11606
subst 11604 11596 10552 11605 11607
+ 1 11599
= 11600 11609
spec 56 10549 2185
refl 11597
law 11612
subst 11610 11595 10549 11611 11613
subst 11601 11602 11400 11608 11614
* 51 10628
+ 11598 55
= 11616 11617
spec 11201 10549 11202
spec 11618 10552 11619
subst 11594 11597 11400 11615 11620
refl 11413
law 11622
subst 11593 11411 11400 11621 11623
subst 11417 11418 11405 11591 11624
spec 10108 11400 10109
subst 11404 11413 11405 11625 11626
subst 11404 11405 10560 11410 11627
* 9566 9870
* 9637 9877
= 11630 10106
= 9877 1
* 1 2053
+ 64 11633
* 11634 127
+ 7562 8416
* 11636 308
= 11637 1
* 64 127
* 11633 127
+ 11639 11640
* 8416 308
+ 7626 11642
= 11643 1
+ 10549 11640
+ 7558 11642
= 11646 10628
= 11642 1
* 2053 127
* 1 11649
* 7580 308
* 5 11651
= 11652 59
= 11651 1
* 5 3178
* 17 3115
= 11656 70
spec 7573 127 7574
refl 11655
law 11659
subst 11657 3178 10550 11658 11660
spec 7583 127 7589
subst 11654 11655 10551 11661 11662
refl 11650
law 11664
subst 11653 11649 10551 11663 11665
* 8416 1
* 5 7581
= 11667 11668
spec 85 2053 11080
spec 11669 127 11670
subst 11648 11650 10552 11666 11671
refl 11645
law 11673
subst 11647 11640 10552 11672 11674
+ 1 11642
= 11643 11676
spec 11267 127 11268
refl 11641
law 11679
subst 11677 11639 10549 11678 11680
subst 11644 11645 11400 11675 11681
* 11636 1
+ 11265 11667
= 11683 11684
spec 11281 11633 11282
spec 11685 127 11686
subst 11638 11641 11400 11682 11687
= 9877 11075
= 9876 1
+ 1 11075
* 5 11691
* 17 11288
= 11693 1
* 5 11075
+ 59 11695
* 17 3576
+ 69 11697
= 11698 1
+ 64 11695
+ 7562 11697
= 11701 11299
= 11697 1
* 64 308
spec 11267 308 11268
= 7549 7572
refl 1549
law 11707
subst 11706 59 64 11311 11708
= 1 7549
spec 84 308 11316
subst 11710 1549 11695 11711 11708
subst 11703 1549 11704 11709 11712
subst 11703 11704 11633 11705 11713
refl 11700
law 11715
subst 11702 11695 11633 11714 11716
+ 1 11697
= 11698 11718
refl 11696
law 11720
subst 11719 59 64 11311 11721
subst 11699 11700 11634 11717 11722
* 112 8
+ 148 530
= 11724 11725
all 11726
spec 74 5 2185
spec 11727 1 11728
spec 72 11075 11729
subst 11694 11696 11634 11723 11730
= 9876 70
= 435 1
* 9683 1
= 11352 1
+ 55 11083
= 11355 1
+ 1 11083
= 11358 8
refl 11738
law 11740
subst 11739 11083 11075 11088 11741
+ 1 8447
= 11355 11743
spec 56 1 2185
refl 11736
law 11746
subst 11744 55 1 11745 11747
subst 11737 11738 11691 11742 11748
spec 10074 1 10075
subst 11735 11736 11691 11749 11750
= 435 64
refl 8731
law 11753
subst 11752 355 9683 9732 11754
subst 11733 11734 11691 11751 11755
refl 9869
law 11757
subst 11732 8731 11691 11756 11758
subst 11690 11692 11634 11731 11759
subst 11689 9869 11634 11760 10282
subst 11632 11635 11400 11688 11761
refl 11629
law 11763
subst 11631 9870 11400 11762 11764
* 1 9877
= 9878 11766
refl 9871
law 11768
subst 11767 434 9566 9674 11769
subst 11399 11629 11401 11765 11770
subst 11399 11401 10560 11628 11771
refl 9875
law 11773
subst 11398 9871 10560 11772 11774
subst 9883 10927 10569 11396 11775
subst 9883 10569 10564 10926 11776
subst 10565 9875 10564 11777 11774
* 5 10543
* 1 11779
+ 11780 11217
+ 11633 11781
+ 64 11782
+ 112 127
* 11783 11784
* 17 10572
* 5 11786
+ 11787 11220
+ 8416 11788
+ 7562 11789
+ 127 308
* 11790 11791
= 11792 1
+ 10540 10549
+ 11794 10597
+ 10581 7558
+ 11796 10602
= 11797 1
+ 11796 1
= 11799 10662
spec 10985 10549 10986
spec 11800 10597 11801
subst 11798 10607 10564 10660 11802
* 64 11784
* 11782 11784
+ 11804 11805
* 7562 11791
* 11789 11791
+ 11807 11808
= 11809 1
+ 11794 11805
+ 11796 11808
= 11812 11799
= 11808 1
+ 10542 10552
+ 11815 10674
+ 10583 10571
+ 11817 10679
= 11818 1
+ 11817 1
= 11820 10728
* 112 3826
* 17 11822
+ 11823 5
+ 11824 1
+ 11823 8
= 11825 11826
all 11827
spec 23 10542 2185
spec 11828 10552 11829
spec 11821 10674 11830
subst 11819 10691 10597 10726 11831
* 11633 11784
* 11781 11784
+ 11833 11834
* 8416 11791
* 11788 11791
+ 11836 11837
= 11838 1
+ 11815 11834
+ 11817 11837
= 11841 11820
= 11837 1
+ 10546 10555
+ 11844 10748
+ 10586 10575
+ 11846 10753
= 11847 1
+ 11846 1
= 11849 10796
* 308 10780
* 112 11851
* 17 11852
+ 11853 5
+ 11854 1
+ 11853 8
= 11855 11856
all 11857
spec 23 10546 2185
spec 11858 10555 11859
spec 11850 10748 11860
subst 11848 10772 10674 10794 11861
* 11780 11784
* 11217 11784
+ 11863 11864
* 11787 11791
* 11220 11791
+ 11866 11867
= 11868 1
+ 11844 11864
+ 11846 11867
= 11871 11849
= 11867 1
* 11217 127
+ 11225 11874
* 11220 308
+ 11228 11876
= 11877 1
+ 10548 11874
+ 10589 11876
= 11880 10626
= 11876 1
* 1 11540
* 8441 308
* 5 11884
= 11885 59
= 11884 1
subst 11887 11534 10556 11539 11541
refl 11883
law 11889
subst 11886 11540 10556 11888 11890
spec 11256 127 11257
subst 11882 11883 10557 11891 11892
refl 11879
law 11894
subst 11881 11874 10557 11893 11895
+ 1 11876
= 11877 11897
refl 11875
law 11899
subst 11898 11225 10548 11259 11900
subst 11878 11879 10748 11896 11901
* 11220 128
+ 11228 11254
= 11903 11904
* 112 357
* 17 11906
* 11907 8
* 11907 5
* 11907 1
+ 11909 11910
= 11908 11911
all 11912
spec 74 11217 2185
spec 11913 112 11914
spec 11905 127 11915
subst 11873 11875 10748 11902 11916
refl 11870
law 11918
subst 11872 11864 10748 11917 11919
+ 1 11867
= 11868 11921
= 11866 1
* 11780 112
* 11780 127
+ 11924 11925
* 11787 127
* 11787 308
+ 11927 11928
= 11929 1
+ 10546 11925
+ 10586 11928
= 11932 10624
= 11928 1
* 11779 127
* 1 11935
* 11786 308
* 5 11937
= 11938 59
= 11937 1
* 10543 127
* 5 11941
* 10572 308
* 17 11943
= 11944 70
= 11943 1
* 308 3792
* 433 3826
= 11948 1
* 10550 433
* 10543 1
* 308 7545
= 11951 11952
spec 11459 308 11460
spec 11953 433 11954
* 3178 433
* 3115 396
= 11957 8420
refl 11956
law 11959
subst 11958 3178 10550 11658 11960
= 1 11957
* 3115 1
* 433 11083
= 11963 11964
spec 7609 127 7610
spec 11965 433 11966
subst 11962 11956 11947 11967 11960
subst 11949 11956 11950 11961 11968
subst 11949 11950 10553 11955 11969
* 308 11037
* 433 11464
= 11972 7545
refl 11971
law 11974
subst 11973 11037 3792 11467 11975
* 10572 1
* 433 7544
= 11977 11978
spec 7609 433 7610
spec 11979 127 11980
subst 11946 11971 11947 11976 11981
subst 11946 11947 10553 11970 11982
refl 11942
law 11984
subst 11945 11941 10553 11983 11985
* 11786 1
* 17 11977
= 11987 11988
spec 7587 10543 7588
spec 11989 127 11990
subst 11940 11942 10554 11986 11991
refl 11936
law 11993
subst 11939 11935 10554 11992 11994
* 11787 1
* 5 11987
= 11996 11997
spec 85 11779 11080
spec 11998 127 11999
subst 11934 11936 10555 11995 12000
refl 11931
law 12002
subst 11933 11925 10555 12001 12003
+ 1 11928
= 11929 12005
= 11927 1
* 11779 112
* 1 12008
* 11786 127
* 5 12010
= 12011 59
= 12010 1
* 10543 112
* 5 12014
* 10572 127
* 17 12016
= 12017 70
= 12016 1
* 308 7569
* 433 11242
= 12021 7545
refl 12020
law 12023
subst 12022 7569 3684 11245 12024
spec 11979 112 11980
subst 12019 12020 11018 12025 12026
subst 12019 11018 10544 11053 12027
refl 12015
law 12029
subst 12018 12014 10544 12028 12030
spec 11989 112 11990
subst 12013 12015 10545 12031 12032
refl 12009
law 12034
subst 12012 12008 10545 12033 12035
spec 11998 112 11999
subst 12007 12009 10546 12036 12037
refl 11926
law 12039
subst 12006 11924 10546 12038 12040
subst 11930 11931 11844 12004 12041
* 11787 128
+ 11927 11996
= 12043 12044
* 112 10780
* 17 12046
* 12047 8
* 12047 5
* 12047 1
+ 12049 12050
= 12048 12051
all 12052
spec 74 11780 2185
spec 12053 112 12054
spec 12045 127 12055
subst 11923 11926 11844 12042 12056
refl 11865
law 12058
subst 11922 11863 11844 12057 12059
subst 11869 11870 11845 11920 12060
* 11788 1
+ 11996 11254
= 12062 12063
+ 12047 5
* 12065 1
+ 12050 59
= 12066 12067
all 12068
spec 80 11780 2185
spec 12069 11217 12070
spec 12064 11784 12071
subst 11843 11865 11845 12061 12072
subst 11843 11845 10674 11862 12073
refl 11840
law 12075
subst 11842 11834 10674 12074 12076
+ 1 11837
= 11838 12078
= 11836 1
* 11633 112
+ 12081 11640
* 8416 127
+ 12083 11642
= 12084 1
+ 10542 11640
+ 10583 11642
= 12087 10617
refl 12086
law 12089
subst 12088 11640 10552 11672 12090
= 12084 11676
= 12083 1
* 1 11120
* 7580 127
* 5 12095
= 12096 59
= 12095 1
subst 12098 11114 10541 11119 11121
refl 12094
law 12100
subst 12097 11120 10541 12099 12101
spec 11669 112 11670
subst 12093 12094 10542 12102 12103
refl 12082
law 12105
subst 12092 12081 10542 12104 12106
subst 12085 12086 11815 12091 12107
* 8416 128
+ 12083 11667
= 12109 12110
* 17 3745
* 12112 8
* 12112 5
* 12112 1
+ 12114 12115
= 12113 12116
all 12117
spec 74 11633 2185
spec 12118 112 12119
spec 12111 127 12120
subst 12080 12082 11815 12108 12121
refl 11835
law 12123
subst 12079 11833 11815 12122 12124
subst 11839 11840 11816 12077 12125
* 11789 1
+ 11667 12062
= 12127 12128
+ 12112 5
* 12130 1
+ 12115 59
= 12131 12132
all 12133
spec 80 11633 2185
spec 12134 11781 12135
spec 12129 11784 12136
subst 11814 11835 11816 12126 12137
subst 11814 11816 10597 11832 12138
refl 11811
law 12140
subst 11813 11805 10597 12139 12141
+ 1 11808
= 11809 12143
= 11807 1
+ 11224 11639
+ 11227 7626
= 12147 1
+ 10540 11639
+ 10581 7626
= 12150 10610
refl 12149
law 12152
subst 12151 11639 10549 11678 12153
+ 1 7626
= 12147 12155
refl 12146
law 12157
subst 12156 11224 10540 11269 12158
subst 12148 12149 11794 12154 12159
* 7562 128
+ 11227 11265
= 12161 12162
* 7564 8
* 7564 5
+ 12165 7627
= 12164 12166
all 12167
spec 74 64 2185
spec 12168 112 12169
spec 12163 127 12170
subst 12145 12146 11794 12160 12171
refl 11806
law 12173
subst 12144 11804 11794 12172 12174
subst 11810 11811 11795 12142 12175
* 11790 1
+ 11265 12127
= 12177 12178
spec 11281 11782 11282
spec 12179 11784 12180
subst 11793 11806 11795 12176 12181
subst 11793 11795 10564 11803 12182
* 11783 307
* 11790 1696
= 12185 12177
+ 1 308
= 2173 12187
spec 15 127 2185
spec 12188 112 12189
refl 12184
law 12191
subst 12186 307 11784 12190 12192
* 1 1696
= 9867 12194
= 9866 1
* 11288 11691
* 11290 11288
= 12198 1
+ 11634 11781
+ 11636 1
+ 8416 1
+ 7562 12202
= 12201 12203
+ 11277 1
+ 7564 8
= 12205 12206
all 12207
spec 23 64 2185
spec 12208 11633 12209
spec 12204 11781 12210
* 3576 11691
+ 11692 12212
* 8441 11288
+ 11693 12214
= 12215 1
+ 11634 12212
+ 11636 12214
= 12218 12201
= 12214 1
+ 11217 11780
+ 11220 1
+ 1 11220
= 12222 12223
spec 15 11217 2185
spec 12224 11780 12225
* 3576 11075
+ 11077 12227
* 8441 3576
+ 11294 12229
= 12230 1
+ 11217 12227
+ 11220 12229
= 12233 12222
= 12229 1
* 5 11488
* 5 10572
* 17 12237
= 12238 1
* 64 10543
spec 11267 10543 11268
* 59 10543
* 69 10572
* 1 10572
= 12243 12244
refl 12242
law 12246
subst 12245 59 64 11311 12247
= 1 12243
spec 84 10543 11316
subst 12249 12242 12236 12250 12247
subst 12239 12242 12240 12248 12251
subst 12239 12240 11780 12241 12252
* 433 11075
* 5 12254
* 396 3576
* 17 12256
= 12257 70
= 12256 1
* 1 3115
* 5 11448
= 12261 59
refl 12260
law 12263
subst 12262 3115 10543 11451 12264
* 7572 308
spec 11505 308 11506
* 7545 308
* 7605 433
= 12269 7572
refl 12268
law 12271
subst 12270 7545 7572 11323 12272
= 1 12269
spec 7608 308 11516
subst 12274 12268 12254 12275 12272
subst 12259 12268 12266 12273 12276
subst 12259 12266 12260 12267 12277
subst 12259 12260 11488 12265 12278
refl 12255
law 12280
subst 12258 12254 11488 12279 12281
spec 8444 11075 8445
subst 12235 12255 12236 12282 12283
subst 12235 12236 11780 12253 12284
refl 12232
law 12286
subst 12234 12227 11780 12285 12287
+ 1 12229
= 12230 12289
refl 12228
law 12291
subst 12290 11077 11217 11329 12292
subst 12231 12232 12221 12288 12293
* 8441 8
+ 11294 8442
= 12295 12296
* 11906 8
* 11906 5
* 11906 1
+ 12299 12300
= 12298 12301
all 12302
spec 74 3576 2185
spec 12303 1 12304
spec 12297 11075 12305
subst 12220 12228 12221 12294 12306
subst 12220 12221 11781 12226 12307
refl 12217
law 12309
subst 12219 12212 11781 12308 12310
+ 1 12214
= 12215 12312
refl 12213
law 12314
subst 12313 11692 11634 11731 12315
subst 12216 12217 12200 12311 12316
spec 11341 11691 11347
subst 12199 12213 12200 12317 12318
subst 12199 12200 11783 12211 12319
* 11288 8731
* 11290 435
= 12322 11339
refl 12321
law 12324
subst 12323 8731 11691 11756 12325
* 1 435
= 9866 12327
refl 8732
law 12329
subst 12328 435 11288 11377 12330
subst 12196 12321 12197 12326 12331
subst 12196 12197 11783 12320 12332
refl 8733
law 12334
subst 12195 8732 11783 12333 12335
subst 9868 12184 11785 12193 12336
subst 9868 11785 10564 12183 12337
subst 9868 10564 9875 11778 12338
subst 9868 9875 8734 10539 12339
mp 8735 9865 12340
mp 8730 2185 12341
intro 12342
gen 12343
mp 7450 7451 12344
intro 12345
dne 12346
mp 8698 2185 12347
intro 12348
gen 12349
mp 7450 7451 12350
intro 12351
dne 12352
mp 8665 2185 12353
intro 12354
gen 12355
mp 7450 7451 12356
intro 12357
dne 12358
intro 12359
intro 12360
intro 12361
gen 12362
gen 12363
gen 12364
gen 12365
gen 12366
mp 1734 8640 12367
intro 12368
mp 1221 2185 2185
intro 12370
intro 12371
mp 1223 2185 12372
intro 12373
dne 12374
spec 1116 112 2185
mp 1044 12376 2185
intro 12377
mp 1118 12375 12378
= 7554 112
= 7555 127
* 3250 396
= 12382 308
* 3178 357
= 12384 433
* 3115 386
= 12386 1
= 1 396
= 2220 1132
imp 12389 89
all 12390
imp 12391 89
+ 1137 386
= 17 12393
imp 12394 89
all 12395
imp 12396 89
imp 12397 89
imp 12392 12398
imp 12399 89
imp 12400 89
imp 1128 12401
imp 12402 89
imp 12403 89
imp 326 12404
imp 12405 89
imp 12406 89
all 12407
imp 12408 89
imp 12409 89
all 12410
imp 12411 89
= 2435 2489
imp 12413 89
all 12414
imp 12415 89
+ 2494 327
= 17 12417
imp 12418 89
all 12419
imp 12420 89
imp 12421 89
imp 12416 12422
imp 12423 89
imp 12424 89
imp 2486 12425
imp 12426 89
imp 12427 89
imp 326 12428
imp 12429 89
imp 12430 89
all 12431
imp 12432 89
imp 12433 89
all 12434
imp 12435 89
= 432 2489
imp 12437 89
all 12438
imp 12439 89
+ 2494 112
= 17 12441
imp 12442 89
all 12443
imp 12444 89
imp 12445 89
imp 12440 12446
imp 12447 89
imp 12448 89
imp 2486 12449
imp 12450 89
imp 12451 89
imp 326 12452
imp 12453 89
imp 12454 89
all 12455
imp 12456 89
imp 12457 89
all 12458
imp 12459 89
imp 12460 4509
imp 12436 12461
= 432 2238
imp 12463 89
all 12464
imp 12465 89
+ 2243 112
= 17 12467
imp 12468 89
all 12469
imp 12470 89
imp 12471 89
imp 12466 12472
imp 12473 89
imp 12474 89
imp 2235 12475
imp 12476 89
imp 12477 89
imp 326 12478
imp 12479 89
imp 12480 89
all 12481
imp 12482 89
imp 12483 89
all 12484
imp 12485 89
imp 12486 104
imp 2789 12487
all 12488
spec 1451 327 2185
spec 12489 433 12490
spec 12462 17 12491
mp 12412 12492 2185
mp 1157 12493 2185
refl 433
law 12495
subst 12388 433 17 12494 12496
* 11075 386
= 12498 112
= 1 433
= 3303 1169
imp 12501 89
all 12502
imp 12503 89
+ 1174 357
= 17 12505
imp 12506 89
all 12507
imp 12508 89
imp 12509 89
imp 12504 12510
imp 12511 89
imp 12512 89
imp 1165 12513
imp 12514 89
imp 12515 89
imp 326 12516
imp 12517 89
imp 12518 89
all 12519
imp 12520 89
imp 12521 89
all 12522
imp 12523 89
= 432 1132
imp 12525 89
all 12526
imp 12527 89
+ 1137 112
= 17 12529
imp 12530 89
all 12531
imp 12532 89
imp 12533 89
imp 12528 12534
imp 12535 89
imp 12536 89
imp 1128 12537
imp 12538 89
imp 12539 89
imp 326 12540
imp 12541 89
imp 12542 89
all 12543
imp 12544 89
imp 12545 89
all 12546
imp 12547 89
= 433 1
imp 12548 12549
imp 12412 12550
imp 12460 104
imp 2514 12552
all 12553
spec 1451 386 2185
spec 12554 308 12555
spec 12551 5 12556
mp 12524 12557 2185
mp 1194 12558 2185
refl 308
law 12560
subst 12500 308 5 12559 12561
* 70 386
= 12563 112
= 1 308
= 1107 1523
imp 12566 89
all 12567
imp 12568 89
+ 1528 396
= 17 12570
imp 12571 89
all 12572
imp 12573 89
imp 12574 89
imp 12569 12575
imp 12576 89
imp 12577 89
imp 1520 12578
imp 12579 89
imp 12580 89
imp 326 12581
imp 12582 89
imp 12583 89
all 12584
imp 12585 89
imp 12586 89
all 12587
imp 12588 89
= 3303 1488
imp 12590 89
all 12591
imp 12592 89
+ 1493 357
= 17 12594
imp 12595 89
all 12596
imp 12597 89
imp 12598 89
imp 12593 12599
imp 12600 89
imp 12601 89
imp 1485 12602
imp 12603 89
imp 12604 89
imp 326 12605
imp 12606 89
imp 12607 89
all 12608
imp 12609 89
imp 12610 89
all 12611
imp 12612 89
= 308 1
imp 9769 12614
imp 12613 12615
= 432 1169
imp 12617 89
all 12618
imp 12619 89
+ 1174 112
= 17 12621
imp 12622 89
all 12623
imp 12624 89
imp 12625 89
imp 12620 12626
imp 12627 89
imp 12628 89
imp 1165 12629
imp 12630 89
imp 12631 89
imp 326 12632
imp 12633 89
imp 12634 89
all 12635
imp 12636 89
imp 12637 89
all 12638
imp 12639 89
imp 12640 104
imp 1194 12641
all 12642
spec 1451 396 2185
spec 12643 127 12644
spec 12616 1 12645
mp 12589 12646 2185
imp 744 351
all 12648
all 12649
* 251 5
s 12651
= 395 12652
imp 12653 89
all 12654
imp 12655 89
* 1 12652
+ 12657 127
= 17 12658
imp 12659 89
all 12660
imp 12661 89
imp 12662 89
imp 12656 12663
imp 12664 89
imp 12665 89
imp 12650 12666
imp 12667 89
imp 12668 89
imp 326 12669
imp 12670 89
imp 12671 89
all 12672
imp 12673 89
imp 12674 89
all 12675
imp 12676 89
+ 386 396
= 1119 12678
+ 1 127
+ 1 357
= 12680 12681
= 127 357
imp 12682 12683
= 12187 13
= 308 5
imp 12685 12686
all 12687
spec 46 112 2185
spec 12688 396 12689
spec 12684 386 12690
+ 327 127
= 12692 1
+ 327 357
= 1 12694
refl 12678
law 12696
subst 12695 12678 327 2185 12697
subst 12693 327 12678 12698 2185
mp 12679 12691 12699
subst 12677 112 396 12700 2185
mp 7498 12647 12701
refl 127
law 12703
subst 12565 127 1 12702 12704
subst 12564 1 127 12705 2185
subst 12499 5 308 12562 12706
subst 12387 17 433 12497 12707
intro 12708
mp 1196 2185 2185
intro 12710
intro 12711
mp 1198 2185 12712
intro 12713
dne 12714
mp 1196 12709 12715
intro 12716
mp 461 2185 2185
intro 12718
intro 12719
mp 1198 2185 12720
intro 12721
dne 12722
mp 461 12717 12723
intro 12724
mp 1199 2185 2185
intro 12726
intro 12727
mp 1201 2185 12728
intro 12729
dne 12730
mp 1199 12725 12731
intro 12732
mp 1194 2185 2185
intro 12734
intro 12735
mp 1201 2185 12736
intro 12737
dne 12738
mp 1194 12733 12739
intro 12740
mp 1202 2185 2185
intro 12742
intro 12743
mp 1204 2185 12744
intro 12745
dne 12746
mp 1202 12741 12747
intro 12748
mp 1157 2185 2185
intro 12750
intro 12751
mp 1204 2185 12752
intro 12753
dne 12754
mp 1157 12749 12755
intro 12756
mp 1205 2185 2185
intro 12758
intro 12759
mp 1207 2185 12760
intro 12761
dne 12762
mp 1205 12757 12763
intro 12764
mp 1120 2185 2185
intro 12766
intro 12767
mp 1207 2185 12768
intro 12769
dne 12770
mp 1120 12765 12771
intro 12772
mp 1208 12773 2185
mp 12385 2185 12774
intro 12775
gen 12776
mp 1210 2185 12777
intro 12778
dne 12779
mp 12383 2185 12780
intro 12781
gen 12782
mp 1213 2185 12783
intro 12784
dne 12785
mp 12381 2185 12786
intro 12787
gen 12788
mp 1216 2185 12789
intro 12790
dne 12791
mp 12380 2185 12792
intro 12793
gen 12794
mp 1219 12379 12795
intro 12796
dne 12797
intro 12798
intro 12799
intro 12800
intro 12801
intro 12802
gen 12803
gen 12804
gen 12805
gen 12806
gen 12807
gen 12808
gen 12809
mp 1464 12369 12810
intro 12811
= 395 3639
imp 12813 89
all 12814
imp 12815 89
+ 3644 127
= 17 12817
imp 12818 89
all 12819
imp 12820 89
imp 12821 89
imp 12816 12822
imp 12823 89
imp 12824 89
imp 8563 12825
imp 12826 89
imp 12827 89
imp 326 12828
imp 12829 89
imp 12830 89
all 12831
imp 12832 89
imp 12833 89
all 12834
imp 12835 89
imp 8574 104
imp 12836 12837
all 12838
all 12839
imp 1451 12840
all 12841
imp 1351 104
imp 1292 12843
all 12844
all 12845
ind 1451
spec 1353 5 2185
mp 1292 12848 2185
subst 4398 51 1 8555 12849
intro 12850
intro 12851
gen 12852
gen 12853
mp 12846 12847 12854
= 17 256
imp 12856 89
imp 461 12857
imp 12858 89
imp 12859 89
all 12860
imp 3822 351
all 12862
all 12863
= 432 3831
imp 12865 89
all 12866
imp 12867 89
+ 3836 112
= 17 12869
imp 12870 89
all 12871
imp 12872 89
imp 12873 89
imp 12868 12874
imp 12875 89
imp 12876 89
imp 12864 12877
imp 12878 89
imp 12879 89
imp 326 12880
imp 12881 89
imp 12882 89
all 12883
imp 12884 89
imp 12885 89
all 12886
imp 12887 89
= 5 799
imp 12889 89
imp 7514 12890
imp 12891 89
imp 12892 89
all 12893
imp 12894 89
imp 12888 12895
spec 1422 17 2185
spec 12896 5 12897
mp 12836 12898 2185
= 17 799
imp 12900 89
imp 7514 12901
imp 12902 89
imp 12903 89
all 12904
= 395 3831
imp 12906 89
all 12907
imp 12908 89
+ 3836 127
= 17 12910
imp 12911 89
all 12912
imp 12913 89
imp 12914 89
imp 12909 12915
imp 12916 89
imp 12917 89
imp 12864 12918
imp 12919 89
imp 12920 89
imp 326 12921
imp 12922 89
imp 12923 89
all 12924
imp 12925 89
imp 12926 89
all 12927
imp 12928 89
imp 3901 351
all 12930
all 12931
imp 3897 89
imp 12932 12933
imp 12934 89
imp 12935 89
imp 326 12936
imp 12937 89
imp 12938 89
all 12939
imp 12940 89
imp 12941 89
all 12942
imp 12943 89
= 5 8731
imp 12945 89
imp 7448 12946
imp 12947 89
imp 12948 89
all 12949
imp 12950 89
imp 12944 12951
spec 1422 112 2185
spec 12952 5 12953
mp 12929 12954 2185
= 9885 1
mp 12900 2185 2185
intro 12957
intro 12958
mp 12902 2185 12959
intro 12960
dne 12961
subst 6064 17 799 12962 6066
= 9885 8731
imp 7448 4398
imp 385 12965
imp 7854 104
imp 1830 12967
all 12968
spec 12969 5 2185
spec 12966 1 12970
= 112 796
imp 12972 89
imp 424 12973
mp 424 2185 2185
intro 12975
intro 12976
mp 12974 2185 12977
intro 12978
dne 12979
mp 424 12971 12980
mp 7514 2185 2185
intro 12982
intro 12983
mp 12902 2185 12984
intro 12985
dne 12986
mp 7514 12981 12987
refl 796
law 12989
subst 12964 5 1 12988 12990
subst 12956 799 17 12963 12991
mp 12972 2185 2185
intro 12993
intro 12994
mp 12974 2185 12995
intro 12996
dne 12997
subst 7553 796 17 12992 12998
mp 6040 2185 12999
intro 13000
gen 13001
mp 12905 12955 13002
intro 13003
dne 13004
mp 37 2185 13005
intro 13006
gen 13007
mp 12861 12899 13008
intro 13009
dne 13010
intro 13011
intro 13012
gen 13013
gen 13014
intro 13015
gen 13016
mp 12842 12855 13017
mp 1452 12812 13018
intro 13019
imp 12861 89
= 112 799
imp 13022 89
imp 7514 13023
imp 13024 89
imp 13025 89
all 13026
imp 13027 89
s 9885
= 7 13029
imp 13030 89
all 13031
imp 13032 89
* 1 13029
+ 13034 5
= 112 13035
imp 13036 89
all 13037
imp 13038 89
imp 13039 89
imp 13033 13040
imp 13041 89
imp 13042 89
all 13043
imp 4023 89
all 13045
imp 13046 89
all 13047
spec 303 5 2185
spec 13048 1 13049
spec 301 112 13050
= 127 8731
imp 13052 89
imp 7448 13053
imp 13054 89
imp 13055 89
all 13056
imp 13057 89
spec 13056 1 2185
= 127 319
imp 13060 89
all 13061
imp 13062 89
imp 13063 89
imp 317 13064
imp 13065 89
= 433 286
imp 13067 89
all 13068
imp 13069 89
imp 13070 89
imp 275 13071
imp 13072 89
= 433 343
imp 13074 89
all 13075
imp 13076 89
imp 13077 89
imp 341 13078
imp 13079 89
imp 13073 13080
imp 428 13081
all 13082
all 13083
= 169 436
imp 13085 89
all 13086
imp 13087 89
+ 441 17
= 127 13089
imp 13090 89
all 13091
imp 13092 89
imp 13093 89
imp 13088 13094
imp 13095 89
imp 13096 89
imp 13084 13097
imp 13098 89
imp 13099 89
imp 13066 13100
imp 13101 89
imp 13102 89
all 13103
imp 13104 89
spec 7512 17 2185
= 311 4092
imp 13107 89
all 13108
imp 13109 89
+ 4097 51
= 112 13111
imp 13112 89
all 13113
imp 13114 89
imp 13115 89
imp 13110 13116
imp 13117 89
* 335 127
s 13119
= 334 13120
imp 13121 89
all 13122
imp 13123 89
* 1 13120
+ 13125 332
= 308 13126
imp 13127 89
all 13128
imp 13129 89
imp 13130 89
imp 13124 13131
imp 13132 89
imp 972 13133
imp 1382 13134
all 13135
all 13136
imp 13137 13043
imp 13138 89
imp 13139 89
imp 13118 13140
imp 13141 89
spec 13103 5 2185
mp 13118 2185 2185
= 7 617
imp 13145 89
all 13146
imp 13147 89
* 1 617
+ 13149 5
= 433 13150
imp 13151 89
all 13152
imp 13153 89
imp 13154 89
imp 13148 13155
imp 13156 89
+ 12652 1
* 4136 308
s 13159
= 13158 13160
imp 13161 89
all 13162
imp 13163 89
* 1 13160
+ 13165 12651
= 433 13166
imp 13167 89
all 13168
imp 13169 89
imp 13170 89
imp 13164 13171
imp 13172 89
imp 13157 13173
imp 5843 13174
* 335 433
s 13176
= 334 13177
imp 13178 89
all 13179
imp 13180 89
* 1 13177
+ 13182 332
= 396 13183
imp 13184 89
all 13185
imp 13186 89
imp 13187 89
imp 13181 13188
imp 13189 89
imp 759 13190
imp 3901 13191
all 13192
spec 13193 5 2185
spec 13175 1 13194
= 2188 397
imp 13196 89
all 13197
imp 13198 89
= 2404 5
imp 13200 89
all 13201
imp 13202 89
imp 13203 4183
imp 5811 13204
spec 4943 433 4944
spec 13205 434 13206
mp 1382 13207 2185
spec 102 433 2185
mp 13199 13208 13209
mp 3618 13195 13210
mp 972 13211 2185
intro 13212
intro 13213
gen 13214
gen 13215
mp 13137 2185 13216
mp 13042 13217 2185
intro 13218
mp 13139 13144 13219
intro 13220
mp 13142 13143 13221
intro 13222
mp 13105 13106 13223
intro 13224
mp 7514 2185 13225
+ 1387 1
* 1653 17
s 13228
= 13227 13229
imp 13230 89
all 13231
imp 13232 89
* 1 13229
+ 13234 1386
= 112 13235
imp 13236 89
all 13237
imp 13238 89
imp 13239 89
imp 13233 13240
imp 13241 89
= 395 13229
imp 13243 89
all 13244
imp 13245 89
+ 13234 127
= 112 13247
imp 13248 89
all 13249
imp 13250 89
imp 13251 89
imp 13246 13252
imp 13253 89
* 3829 112
s 13255
= 356 13256
imp 13257 89
all 13258
imp 13259 89
* 1 13256
+ 13261 308
= 127 13262
imp 13263 89
all 13264
imp 13265 89
imp 13266 89
imp 13260 13267
imp 13268 89
= 7 13256
imp 13270 89
all 13271
imp 13272 89
+ 13261 5
= 127 13274
imp 13275 89
all 13276
imp 13277 89
imp 13278 89
imp 13273 13279
imp 13280 89
imp 13281 7553
imp 13269 13282
* 3882 127
s 13284
= 169 13285
imp 13286 89
all 13287
imp 13288 89
* 1 13285
+ 13290 17
= 308 13291
imp 13292 89
all 13293
imp 13294 89
imp 13295 89
imp 13289 13296
imp 13297 89
= 7 13285
imp 13299 89
all 13300
imp 13301 89
+ 13290 5
= 308 13303
imp 13304 89
all 13305
imp 13306 89
imp 13307 89
imp 13302 13308
imp 13309 89
imp 13310 104
imp 13298 13311
all 13312
= 169 617
imp 13314 89
all 13315
imp 13316 89
+ 13149 17
= 433 13318
imp 13319 89
all 13320
imp 13321 89
imp 13322 89
imp 13317 13323
imp 13324 89
imp 13157 104
imp 13325 13326
all 13327
all 13328
= 396 695
imp 13330 89
all 13331
imp 13332 89
imp 13333 89
imp 693 13334
imp 13335 89
= 396 845
imp 13337 89
all 13338
imp 13339 89
imp 13340 89
imp 844 13341
imp 13342 89
imp 13343 104
imp 13336 13344
all 13345
all 13346
all 13347
spec 858 17 2185
spec 13348 5 13349
spec 13329 394 13350
spec 13313 112 13351
spec 13283 799 13352
mp 13254 13353 2185
= 356 355
imp 13355 89
all 13356
imp 13357 89
= 2595 434
imp 13359 89
all 13360
imp 13361 89
s 9888
= 7 13363
imp 13364 89
all 13365
imp 13366 89
* 1 13363
+ 13368 5
= 127 13369
imp 13370 89
all 13371
imp 13372 89
imp 13373 89
imp 13367 13374
imp 13375 89
+ 436 1
= 13377 13256
imp 13378 89
all 13379
imp 13380 89
+ 13261 435
= 127 13382
imp 13383 89
all 13384
imp 13385 89
imp 13386 89
imp 13381 13387
imp 13388 89
imp 13376 13389
imp 13362 13390
imp 3618 13134
all 13392
spec 13393 127 2185
spec 13391 1 13394
spec 92 394 2185
mp 13358 13395 13396
mp 13042 13397 2185
mp 13242 13354 13398
mp 13022 13226 13399
intro 13400
mp 13025 13059 13401
intro 13402
mp 13058 2185 13403
intro 13404
gen 13405
mp 13044 13051 13406
intro 13407
dne 13408
intro 13409
mp 1366 2185 2185
intro 13411
intro 13412
mp 1368 2185 13413
intro 13414
dne 13415
mp 1366 13410 13416
intro 13417
mp 1004 2185 2185
intro 13419
intro 13420
mp 1368 2185 13421
intro 13422
dne 13423
mp 1004 13418 13424
intro 13425
mp 1369 2185 2185
intro 13427
intro 13428
mp 1371 2185 13429
intro 13430
dne 13431
mp 1369 13426 13432
intro 13433
mp 1371 2185 4720
intro 13435
dne 13436
mp 326 13434 13437
intro 13438
mp 1372 13439 2185
mp 13028 2185 13440
intro 13441
gen 13442
mp 1374 2185 13443
intro 13444
dne 13445
mp 13021 2185 13446
intro 13447
gen 13448
mp 1377 2185 13449
intro 13450
dne 13451
intro 13452
gen 13453
gen 13454
mp 1423 13020 13455
intro 13456
= 5 51
= 17 51
= 395 4092
imp 13460 89
all 13461
imp 13462 89
+ 4097 127
= 112 13464
imp 13465 89
all 13466
imp 13467 89
imp 13468 89
imp 13463 13469
imp 13470 89
imp 4105 6044
imp 13471 13472
= 169 4054
imp 13474 89
all 13475
imp 13476 89
+ 4059 17
= 127 13478
imp 13479 89
all 13480
imp 13481 89
imp 13482 89
imp 13477 13483
imp 13484 89
= 7 4054
imp 13486 89
all 13487
imp 13488 89
+ 4059 5
= 127 13490
imp 13491 89
all 13492
imp 13493 89
imp 13494 89
imp 13489 13495
imp 13496 89
imp 13497 104
imp 13485 13498
all 13499
= 433 695
imp 13501 89
all 13502
imp 13503 89
imp 13504 89
imp 693 13505
imp 13506 89
= 433 845
imp 13508 89
all 13509
imp 13510 89
imp 13511 89
imp 844 13512
imp 13513 89
imp 13514 104
imp 13507 13515
all 13516
all 13517
all 13518
spec 858 5 2185
spec 13519 1 13520
spec 856 0 13521
spec 13500 17 13522
spec 13473 51 13523
mp 1339 13524 2185
mp 326 13525 2185
intro 13526
mp 1339 2185 2185
intro 13528
intro 13529
mp 1341 2185 13530
intro 13531
dne 13532
mp 1339 13527 13533
intro 13534
mp 501 2185 2185
intro 13536
intro 13537
mp 1341 2185 13538
intro 13539
dne 13540
mp 501 13535 13541
intro 13542
mp 1342 2185 2185
intro 13544
intro 13545
mp 1344 2185 13546
intro 13547
dne 13548
mp 1342 13543 13549
intro 13550
mp 1344 2185 4720
intro 13552
dne 13553
mp 326 13551 13554
intro 13555
mp 1345 13556 2185
mp 13459 2185 13557
intro 13558
gen 13559
mp 1347 2185 13560
intro 13561
dne 13562
mp 13458 2185 13563
intro 13564
gen 13565
mp 1350 2185 13566
intro 13567
dne 13568
intro 13569
gen 13570
mp 1354 13457 13571
intro 13572
imp 204 89
spec 790 1 2185
spec 789 5 13575
mp 13574 13576 2185
mp 186 2185 13577
intro 13578
dne 13579
intro 13580
gen 13581
gen 13582
mp 1327 13573 13583
intro 13584
imp 498 1241
= 1243 308
imp 385 1301
imp 13588 89
imp 13589 89
imp 13587 13590
imp 13591 89
imp 13592 89
all 13593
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
imp 4926 13604
imp 13605 89
imp 13586 13606
imp 13607 89
* 55 51
= 13609 1
+ 0 5
= 13611 5
+ 0 17
= 13613 17
= 13609 5
imp 4930 1241
= 2 112
imp 13617 89
all 13618
imp 13619 89
= 1243 433
imp 1080 1301
imp 13622 89
imp 13623 89
imp 13621 13624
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
imp 13620 13638
imp 13639 89
imp 13616 13640
imp 13641 89
imp 13615 13642
imp 1412 13643
imp 513 13644
imp 1447 13645
imp 13614 13646
= 1243 112
= 395 0
imp 13649 89
all 13650
imp 13651 89
imp 13652 1241
= 2 127
imp 13654 89
all 13655
imp 13656 89
= 1243 396
imp 1806 1301
imp 13659 89
imp 13660 89
imp 13658 13661
imp 13662 89
imp 13663 89
all 13664
imp 13665 89
imp 13666 89
all 13667
imp 13668 89
imp 13669 89
all 13670
imp 13671 89
imp 13672 89
all 13673
imp 13674 89
imp 13657 13675
imp 13676 89
imp 13653 13677
imp 13678 89
imp 1294 13679
imp 461 13680
imp 1292 13681
imp 7199 13682
imp 13648 13683
all 13684
+ 0 127
= 13686 127
= 356 0
imp 13688 89
all 13689
imp 13690 89
imp 13691 1241
= 2 308
imp 13693 89
all 13694
imp 13695 89
= 1243 357
imp 1513 1301
imp 13698 89
imp 13699 89
imp 13697 13700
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
imp 13696 13714
imp 13715 89
imp 13692 13716
imp 13717 89
imp 1294 13718
imp 7514 13719
imp 1292 13720
imp 1268 13721
imp 13687 13722
all 13723
all 13724
= 2595 0
imp 13726 89
all 13727
imp 13728 89
imp 13729 1241
= 2 433
imp 13731 89
all 13732
imp 13733 89
= 1243 386
imp 2628 1301
imp 13736 89
imp 13737 89
imp 13735 13738
imp 13739 89
imp 13740 89
all 13741
imp 13742 89
imp 13743 89
all 13744
imp 13745 89
imp 13746 89
all 13747
imp 13748 89
imp 13749 89
all 13750
imp 13751 89
imp 13734 13752
imp 13753 89
imp 13730 13754
imp 13755 89
imp 1294 13756
imp 461 13757
imp 1292 13758
imp 385 13759
imp 13587 13760
all 13761
all 13762
all 13763
= 1107 0
imp 13765 89
all 13766
imp 13767 89
imp 13768 1112
= 2 396
imp 13770 89
all 13771
imp 13772 89
= 1243 327
imp 1292 1200
imp 13775 89
imp 13776 89
imp 1157 13777
imp 13778 89
imp 13779 89
imp 13774 13780
imp 13781 89
imp 13782 89
all 13783
imp 13784 89
imp 13785 89
all 13786
imp 13787 89
imp 13788 89
all 13789
imp 13790 89
imp 13791 89
all 13792
imp 13793 89
imp 13773 13794
imp 13795 89
imp 13769 13796
imp 13797 89
imp 1106 13798
imp 461 13799
imp 1292 13800
imp 1080 13801
imp 13621 13802
all 13803
all 13804
all 13805
all 13806
spec 7405 0 7406
spec 13807 51 13808
spec 13764 5 13809
spec 13725 1 13810
spec 13685 51 13811
spec 13647 1 13812
spec 3 5 2185
mp 13612 13813 13814
mp 997 13815 2185
mp 513 13816 2185
mp 997 13817 2185
* 312 51
= 13819 1
= 13819 52
refl 13609
law 13822
subst 13821 55 1 11745 13823
subst 13820 52 1 7422 13824
mp 13610 13818 13825
mp 13608 2185 13826
intro 13827
gen 13828
mp 1040 7131 13829
intro 13830
dne 13831
gen 13832
mp 1323 13585 13833
intro 13834
spec 181 433 2185
= 2188 5
imp 13837 89
all 13838
imp 13839 89
= 3303 5
imp 13841 89
all 13842
imp 13843 89
imp 13840 13844
imp 6390 13845
= 2220 17
imp 13847 89
all 13848
imp 13849 89
= 2220 5
imp 13851 89
all 13852
imp 13853 89
imp 108 13854
imp 13850 13855
all 13856
spec 125 434 2185
spec 13857 308 13858
spec 13846 433 13859
mp 1111 13860 2185
mp 1118 13861 12378
mp 7334 13836 13862
intro 13863
dne 13864
intro 13865
mp 1113 2185 13866
+ 357 433
= 13868 386
imp 7854 6157
imp 13870 89
imp 13871 89
imp 3467 13872
imp 13873 89
imp 13874 89
imp 2628 13875
imp 13876 89
imp 13877 89
imp 13869 13878
imp 13879 89
imp 13880 89
all 13881
imp 13882 89
imp 13883 89
all 13884
imp 13885 89
imp 13886 89
all 13887
imp 13888 89
spec 1218 112 2185
+ 396 308
= 13891 357
= 1107 1488
imp 13893 89
all 13894
imp 13895 89
+ 1493 396
= 17 13897
imp 13898 89
all 13899
imp 13900 89
imp 13901 89
imp 13896 13902
imp 13903 89
imp 13904 89
imp 1485 13905
imp 13906 89
imp 13907 89
imp 326 13908
imp 13909 89
imp 13910 89
all 13911
imp 13912 89
imp 13913 89
all 13914
imp 13915 89
imp 10163 89
imp 7448 13917
imp 13918 89
imp 13919 89
imp 1548 13920
imp 13921 89
imp 13922 89
imp 13916 13923
imp 13924 89
imp 13925 89
imp 13892 13926
imp 13927 89
imp 13928 89
all 13929
imp 13930 89
imp 13931 89
all 13932
imp 13933 89
spec 13887 17 2185
= 5607 396
= 2595 1523
imp 13937 89
all 13938
imp 13939 89
+ 1528 433
= 17 13941
imp 13942 89
all 13943
imp 13944 89
imp 13945 89
imp 13940 13946
imp 13947 89
imp 13948 89
imp 1520 13949
imp 13950 89
imp 13951 89
imp 326 13952
imp 13953 89
imp 13954 89
all 13955
imp 13956 89
imp 13957 89
all 13958
imp 13959 89
imp 10155 89
imp 7514 13961
imp 13962 89
imp 13963 89
imp 1080 13964
imp 13965 89
imp 13966 89
imp 13960 13967
imp 13968 89
imp 13969 89
imp 13936 13970
imp 13971 89
imp 13972 89
all 13973
imp 13974 89
spec 13932 5 2185
spec 13973 1 2185
mp 1044 2185 2185
mp 1080 2185 2185
mp 1104 2185 2185
mp 1106 12718 2185
intro 13981
mp 1627 13980 13982
intro 13983
mp 1744 13979 13984
intro 13985
mp 1747 13978 13986
intro 13987
mp 1750 13977 13988
intro 13989
mp 13975 13976 13990
intro 13991
mp 13934 13935 13992
intro 13993
mp 13889 13890 13994
intro 13995
intro 13996
mp 1221 13867 13997
intro 13998
intro 13999
intro 14000
intro 14001
intro 14002
intro 14003
gen 14004
gen 14005
gen 14006
gen 14007
gen 14008
gen 14009
gen 14010
mp 1236 13835 14011
intro 14012
imp 1378 89
all 14014
imp 14015 89
imp 1041 14016
all 14017
imp 1351 89
all 14019
imp 14020 89
ind 1041
spec 14019 51 2185
mp 513 14023 2185
intro 14024
mp 14021 14022 14025
imp 8574 89
all 14027
imp 14028 89
spec 14027 58 2185
* 355 112
s 14031
+ 14032 1
= 14033 3639
imp 14034 89
all 14035
imp 14036 89
+ 3644 14031
= 17 14038
imp 14039 89
all 14040
imp 14041 89
imp 14042 89
imp 14037 14043
imp 14044 89
imp 14045 89
imp 8563 14046
imp 14047 89
imp 14048 89
imp 326 14049
imp 14050 89
imp 14051 89
all 14052
imp 14053 89
imp 14054 89
all 14055
imp 14056 89
imp 1412 14057
spec 1037 5 2185
spec 14058 1 14059
mp 997 14060 2185
mp 1035 14030 14061
intro 14062
mp 14029 2185 14063
intro 14064
gen 14065
mp 1040 2185 14066
intro 14067
dne 14068
intro 14069
gen 14070
mp 14018 14026 14071
mp 1042 14013 14072
intro 14073
* 355 127
s 14075
+ 14076 1
= 14077 3639
imp 14078 89
all 14079
imp 14080 89
+ 3644 14075
= 17 14082
imp 14083 89
all 14084
imp 14085 89
imp 14086 89
imp 14081 14087
imp 14088 89
imp 14089 89
imp 8563 14090
imp 14091 89
imp 14092 89
imp 326 14093
imp 14094 89
imp 14095 89
all 14096
imp 14097 89
imp 14098 89
all 14099
imp 14100 89
* 434 308
s 14102
+ 14103 1
= 14104 3831
imp 14105 89
all 14106
imp 14107 89
+ 3836 14102
= 17 14109
imp 14110 89
all 14111
imp 14112 89
imp 14113 89
imp 14108 14114
imp 14115 89
imp 14116 89
imp 12864 14117
imp 14118 89
imp 14119 89
imp 326 14120
imp 14121 89
imp 14122 89
all 14123
imp 14124 89
imp 14125 89
all 14126
imp 14127 89
imp 14116 3874
imp 14129 89
imp 14130 89
all 14131
imp 14132 89
imp 14133 89
all 14134
* 251 17
spec 3914 14136 3940
* 397 433
s 14138
+ 14139 1
= 14140 3884
imp 14141 89
all 14142
imp 14143 89
+ 3889 14138
= 17 14145
imp 14146 89
all 14147
imp 14148 89
imp 14149 89
imp 14144 14150
imp 14151 89
imp 14152 89
imp 12932 14153
imp 14154 89
imp 14155 89
imp 326 14156
imp 14157 89
imp 14158 89
all 14159
imp 14160 89
imp 14161 89
all 14162
imp 14163 89
* 358 396
s 14165
+ 14166 1
= 14167 3984
imp 14168 89
all 14169
imp 14170 89
+ 3989 14165
= 17 14172
imp 14173 89
all 14174
imp 14175 89
imp 14176 89
imp 14171 14177
imp 14178 89
imp 14179 89
imp 5946 14180
imp 14181 89
imp 14182 89
imp 326 14183
imp 14184 89
imp 14185 89
all 14186
imp 14187 89
imp 14188 89
all 14189
imp 14190 89
= 308 343
imp 14192 89
all 14193
imp 14194 89
imp 14195 89
imp 341 14196
imp 14197 89
imp 4023 14198
imp 3901 14199
all 14200
all 14201
= 112 14145
imp 14203 89
all 14204
imp 14205 89
imp 14206 89
imp 14144 14207
imp 14208 89
imp 14209 89
imp 14202 14210
imp 14211 89
imp 14212 89
imp 4016 14213
imp 14214 89
imp 14215 89
all 14216
imp 14217 89
spec 14189 5 2185
spec 14216 1 2185
= 334 4117
imp 14221 89
all 14222
imp 14223 89
+ 4122 332
= 433 14225
imp 14226 89
all 14227
imp 14228 89
imp 14229 89
imp 14224 14230
imp 14231 89
spec 4173 58 4178
mp 4135 14233 4191
= 13158 4143
imp 14235 89
all 14236
imp 14237 89
+ 4148 12651
= 396 14239
imp 14240 89
all 14241
imp 14242 89
imp 14243 89
imp 14238 14244
imp 14245 89
imp 2384 14246
imp 4196 14247
= 334 4212
imp 14249 89
all 14250
imp 14251 89
+ 4217 332
= 357 14253
imp 14254 89
all 14255
imp 14256 89
imp 14257 89
imp 14252 14258
imp 14259 89
imp 925 14260
imp 331 14261
all 14262
spec 14263 5 2185
spec 14248 1 14264
mp 428 14265 2185
mp 3869 14266 4390
mp 14232 14234 14267
intro 14268
mp 428 14269 4413
mp 350 2185 14270
intro 14271
* 6 17
s 14273
+ 14274 1
= 14275 4422
imp 14276 89
all 14277
imp 14278 89
+ 4427 14273
= 308 14280
imp 14281 89
all 14282
imp 14283 89
imp 14284 89
imp 14279 14285
imp 14286 89
+ 1055 1
= 14288 4441
imp 14289 89
all 14290
imp 14291 89
+ 4446 1054
= 308 14293
imp 14294 89
all 14295
imp 14296 89
imp 14297 89
imp 14292 14298
imp 14299 89
subst 14300 433 1 4642 2185
subst 14287 396 5 4439 14301
mp 350 2185 14302
intro 14303
mp 4115 14272 14304
intro 14305
dne 14306
intro 14307
intro 14308
gen 14309
gen 14310
mp 12864 2185 14311
mp 14116 14312 2185
intro 14313
mp 14119 4113 14314
intro 14315
mp 14122 14220 14316
intro 14317
mp 14218 14219 14318
intro 14319
intro 14320
mp 14129 2185 4666
intro 14322
dne 14323
mp 3873 14321 14324
intro 14325
mp 14116 2185 2185
intro 14327
intro 14328
mp 14129 2185 14329
intro 14330
dne 14331
mp 14116 14326 14332
intro 14333
mp 14130 14334 2185
mp 14191 2185 14335
intro 14336
gen 14337
mp 14132 2185 14338
intro 14339
dne 14340
mp 14164 2185 14341
intro 14342
gen 14343
mp 14135 14137 14344
intro 14345
dne 14346
intro 14347
mp 987 2185 4696
intro 14349
dne 14350
mp 906 14348 14351
intro 14352
mp 985 2185 2185
intro 14354
intro 14355
mp 987 2185 14356
intro 14357
dne 14358
mp 985 14353 14359
intro 14360
mp 988 2185 2185
intro 14362
intro 14363
mp 990 2185 14364
intro 14365
dne 14366
mp 988 14361 14367
intro 14368
mp 990 2185 4720
intro 14370
dne 14371
mp 326 14369 14372
intro 14373
mp 991 14374 2185
mp 14128 2185 14375
intro 14376
gen 14377
mp 993 2185 14378
intro 14379
dne 14380
mp 14101 2185 14381
intro 14382
gen 14383
mp 996 2185 14384
intro 14385
dne 14386
intro 14387
gen 14388
gen 14389
mp 1038 14074 14390
intro 14391
* 251 396
s 14393
= 7 14394
imp 14395 89
all 14396
imp 14397 89
* 1 14394
+ 14399 5
= 357 14400
imp 14401 89
all 14402
imp 14403 89
imp 14404 89
imp 14398 14405
imp 14406 89
imp 14407 89
all 14408
imp 957 89
all 14410
imp 14411 89
= 327 286
imp 14413 89
all 14414
imp 14415 89
imp 14416 89
imp 275 14417
imp 14418 89
imp 14419 89
all 14420
imp 14421 89
all 14422
spec 303 433 2185
spec 14423 308 14424
spec 14412 5 14425
= 169 14394
imp 14427 89
all 14428
imp 14429 89
+ 14399 17
= 357 14431
imp 14432 89
all 14433
imp 14434 89
imp 14435 89
imp 14430 14436
imp 14437 89
* 394 357
s 14439
= 7 14440
imp 14441 89
all 14442
imp 14443 89
* 1 14440
+ 14445 5
= 386 14446
imp 14447 89
all 14448
imp 14449 89
imp 14450 89
imp 14444 14451
imp 14452 89
* 394 433
s 14454
= 169 14455
imp 14456 89
all 14457
imp 14458 89
* 1 14455
+ 14460 17
= 396 14461
imp 14462 89
all 14463
imp 14464 89
imp 14465 89
imp 14459 14466
imp 14467 89
= 7 14455
imp 14469 89
all 14470
imp 14471 89
+ 14460 5
= 396 14473
imp 14474 89
all 14475
imp 14476 89
imp 14477 89
imp 14472 14478
imp 14479 89
imp 14480 104
imp 14468 14481
* 355 396
s 14483
= 169 14484
imp 14485 89
all 14486
imp 14487 89
* 1 14484
+ 14489 17
= 357 14490
imp 14491 89
all 14492
imp 14493 89
imp 14494 89
imp 14488 14495
imp 14496 89
= 7 14484
imp 14498 89
all 14499
imp 14500 89
+ 14489 5
= 357 14502
imp 14503 89
all 14504
imp 14505 89
imp 14506 89
imp 14501 14507
imp 14508 89
imp 14509 104
imp 14497 14510
all 14511
* 251 357
s 14513
= 169 14514
imp 14515 89
all 14516
imp 14517 89
* 1 14514
+ 14519 17
= 386 14520
imp 14521 89
all 14522
imp 14523 89
imp 14524 89
imp 14518 14525
imp 14526 89
= 7 14514
imp 14528 89
all 14529
imp 14530 89
+ 14519 5
= 386 14532
imp 14533 89
all 14534
imp 14535 89
imp 14536 89
imp 14531 14537
imp 14538 89
imp 14539 104
imp 14527 14540
all 14541
all 14542
= 327 695
imp 14544 89
all 14545
imp 14546 89
imp 14547 89
imp 693 14548
imp 14549 89
= 327 845
imp 14551 89
all 14552
imp 14553 89
imp 14554 89
imp 844 14555
imp 14556 89
imp 14557 104
imp 14550 14558
all 14559
all 14560
all 14561
spec 858 308 2185
spec 14562 127 14563
spec 14543 17 14564
spec 14512 1 14565
spec 14482 5 14566
imp 14453 14480
imp 1587 14568
imp 910 4258
all 14570
spec 14571 17 2185
spec 14569 1 14572
mp 1921 14573 2185
mp 14407 14574 2185
mp 13157 14567 14575
mp 13325 14576 2185
subst 14453 1 5 14577 2185
mp 14438 2185 14578
intro 14579
gen 14580
mp 14409 14426 14581
intro 14582
dne 14583
intro 14584
intro 14585
intro 14586
gen 14587
gen 14588
gen 14589
gen 14590
gen 14591
gen 14592
gen 14593
mp 982 14392 14594
intro 14595
imp 601 560
imp 521 14597
all 14598
+ 308 17
+ 14600 1
= 14601 5
imp 14602 89
all 14603
imp 14604 89
imp 14605 89
imp 14599 14606
imp 14607 89
imp 14608 89
imp 521 14609
imp 14610 89
imp 14611 89
all 14612
+ 1781 1
= 14614 5
imp 14615 89
all 14616
imp 14617 89
imp 14618 89
imp 563 14619
imp 14620 89
imp 14621 89
imp 521 14622
imp 14623 89
imp 14624 89
all 14625
imp 14626 89
spec 573 113 2185
spec 14627 5 14628
imp 957 293
imp 1382 14630
all 14631
all 14632
imp 14633 89
imp 1435 14634
imp 14635 89
imp 14636 89
all 14637
imp 14638 89
imp 14639 89
all 14640
imp 14641 89
imp 925 878
imp 910 14643
all 14644
all 14645
imp 14646 89
all 14647
= 2173 5
imp 14649 89
all 14650
imp 14651 89
imp 6058 560
imp 521 14653
all 14654
= 1114 5
imp 14656 89
all 14657
imp 14658 89
imp 957 878
imp 1382 14660
all 14661
all 14662
imp 14663 89
all 14664
imp 14665 89
imp 14659 14666
imp 14655 14667
imp 521 14668
imp 4257 878
imp 744 14670
all 14671
all 14672
imp 14673 89
all 14674
imp 14675 89
imp 13840 14676
imp 563 14677
imp 521 14678
all 14679
= 1045 752
imp 14681 89
all 14682
imp 14683 89
imp 14684 89
imp 750 14685
imp 14686 89
imp 14687 878
imp 744 14688
all 14689
all 14690
imp 14691 89
all 14692
imp 14693 89
imp 13203 14694
imp 563 14695
imp 521 14696
all 14697
all 14698
spec 891 127 2185
spec 14699 112 14700
spec 14680 17 14701
spec 14669 1 14702
mp 521 14703 2185
mp 14599 14704 2185
= 2173 14600
imp 14706 89
all 14707
imp 14708 89
= 1114 1781
imp 14710 89
all 14711
imp 14712 89
imp 14618 14659
imp 14713 14714
= 2188 17
imp 14716 89
all 14717
imp 14718 89
imp 108 13840
imp 14719 14720
all 14721
spec 125 127 2185
spec 14722 10041 14723
spec 14715 1 14724
= 10041 10041
spec 14707 5 2185
refl 10041
law 14728
mp 14726 14727 14729
intro 14730
mp 14709 14725 14731
mp 14605 14732 2185
mp 14652 14705 14733
imp 4257 293
imp 428 14735
all 14736
all 14737
imp 14738 89
imp 7187 14739
imp 14740 89
imp 14741 89
all 14742
imp 14743 89
imp 14744 89
all 14745
imp 14746 89
= 395 14032
imp 14748 89
all 14749
imp 14750 89
* 1 14032
+ 14752 127
= 5 14753
imp 14754 89
all 14755
imp 14756 89
imp 14757 89
imp 14751 14758
imp 14759 89
= 127 3862
imp 14761 89
all 14762
imp 14763 89
imp 14764 89
imp 3860 14765
imp 14766 89
= 112 3862
imp 14768 89
all 14769
imp 14770 89
imp 14771 89
imp 3860 14772
imp 14773 89
imp 14767 14774
imp 1382 14775
all 14776
all 14777
imp 14778 89
imp 14760 14779
imp 14780 89
imp 14781 89
all 14782
imp 6058 649
imp 521 14784
all 14785
= 8 433
imp 14787 89
all 14788
imp 14789 89
imp 14790 730
imp 521 14791
all 14792
* 434 127
s 14794
= 169 14795
imp 14796 89
all 14797
imp 14798 89
* 1 14795
+ 14800 17
= 5 14801
imp 14802 89
all 14803
imp 14804 89
imp 14805 89
imp 14799 14806
imp 14807 89
= 308 752
imp 14809 89
all 14810
imp 14811 89
imp 14812 89
imp 750 14813
imp 14814 89
imp 14815 766
imp 428 14816
all 14817
all 14818
imp 14819 89
imp 14808 14820
imp 14821 89
imp 14822 89
all 14823
imp 14824 89
imp 556 14825
imp 14793 14826
imp 726 14827
imp 556 605
imp 521 14829
all 14830
= 5 13318
imp 14832 89
all 14833
imp 14834 89
imp 14835 89
imp 13317 14836
imp 14837 89
= 433 918
imp 14839 89
all 14840
imp 14841 89
imp 14842 89
imp 916 14843
imp 14844 89
= 112 918
imp 14846 89
all 14847
imp 14848 89
imp 14849 89
imp 916 14850
imp 14851 89
imp 14845 14852
imp 744 14853
all 14854
all 14855
imp 14856 89
imp 14838 14857
imp 14858 89
imp 14859 89
all 14860
imp 14861 89
imp 601 14862
imp 14831 14863
imp 597 14864
all 14865
spec 782 1 2185
spec 781 5 14867
spec 14866 112 14868
spec 14828 17 14869
mp 517 14870 2185
mp 14786 14871 2185
= 14614 17
imp 14873 89
all 14874
imp 14875 89
= 113 1781
imp 14877 89
all 14878
imp 14879 89
= 128 6227
imp 14881 89
all 14882
imp 14883 89
+ 6227 1
= 14885 5
imp 14886 89
all 14887
imp 14888 89
imp 14889 863
imp 14884 14890
imp 108 14652
imp 2177 14892
all 14893
spec 125 17 2185
spec 14894 14600 14895
spec 14891 5 14896
+ 17 308
= 14898 14600
spec 14878 308 2185
+ 1 112
= 113 14901
spec 15 17 2185
spec 14902 308 14903
mp 14899 14900 14904
intro 14905
mp 14880 14897 14906
mp 14876 14907 2185
mp 117 14872 14908
= 2595 399
imp 14910 89
all 14911
imp 14912 89
+ 404 433
= 17 14914
imp 14915 89
all 14916
imp 14917 89
imp 14918 89
imp 14913 14919
imp 14920 89
imp 4280 293
imp 390 14922
all 14923
all 14924
imp 14925 89
imp 14921 14926
imp 14927 89
imp 14928 89
all 14929
imp 14930 89
imp 14931 89
all 14932
imp 14933 89
spec 14932 1 2185
imp 957 14774
imp 1382 14936
all 14937
all 14938
imp 14939 89
imp 14760 14940
imp 14941 89
spec 14742 17 2185
mp 14760 2185 2185
= 308 2377
imp 14945 89
all 14946
imp 14947 89
imp 14948 89
imp 2375 14949
imp 14950 89
= 127 2377
imp 14952 89
all 14953
imp 14954 89
imp 14955 89
imp 2375 14956
imp 14957 89
imp 14951 14958
imp 5811 14959
= 308 918
imp 14961 89
all 14962
imp 14963 89
imp 14964 89
imp 916 14965
imp 14966 89
imp 14845 14967
imp 390 14968
all 14969
spec 14970 5 2185
spec 14960 1 14971
mp 1382 14972 2185
* 251 386
s 14974
= 7 14975
imp 14976 89
all 14977
imp 14978 89
* 1 14975
+ 14980 5
= 327 14981
imp 14982 89
all 14983
imp 14984 89
imp 14985 89
imp 14979 14986
imp 14987 89
imp 14988 14951
imp 5811 14989
imp 4280 14845
imp 390 14991
all 14992
spec 14993 5 2185
spec 14990 1 14994
mp 1382 14995 2185
mp 957 14996 2185
mp 14767 14973 14997
intro 14998
intro 14999
gen 15000
gen 15001
mp 14939 14944 15002
intro 15003
mp 14942 14943 15004
intro 15005
mp 14744 14935 15006
intro 15007
intro 15008
mp 14778 2185 2185
intro 15010
intro 15011
mp 14780 2185 15012
intro 15013
dne 15014
mp 14778 15009 15015
intro 15016
intro 14944
intro 15018
mp 14780 2185 15019
intro 15020
dne 15021
mp 14760 15017 15022
intro 15023
mp 14781 15024 2185
mp 14934 2185 15025
intro 15026
gen 15027
mp 14783 14909 15028
intro 15029
dne 15030
mp 14747 2185 15031
intro 15032
gen 15033
mp 14648 14734 15034
intro 15035
dne 15036
intro 15037
mp 14605 2185 2185
intro 15039
intro 15040
mp 14607 2185 15041
intro 15042
dne 15043
mp 14605 15038 15044
intro 15045
mp 14599 2185 2185
intro 15047
intro 15048
mp 14607 2185 15049
intro 15050
dne 15051
mp 14599 15046 15052
intro 15053
mp 14608 2185 2185
intro 15055
intro 15056
mp 14610 2185 15057
intro 15058
dne 15059
mp 14608 15054 15060
intro 15061
mp 521 2185 2185
intro 15063
intro 15064
mp 14610 2185 15065
intro 15066
dne 15067
mp 521 15062 15068
intro 15069
mp 14611 15070 2185
mp 14642 2185 15071
intro 15072
gen 15073
mp 14613 14629 15074
intro 15075
dne 15076
gen 15077
gen 15078
gen 15079
gen 15080
mp 942 14596 15081
intro 15082
= 169 127
imp 15084 89
all 15085
imp 15086 89
imp 925 14774
imp 15087 15088
all 15089
all 15090
imp 15091 89
all 15092
imp 15093 89
imp 556 15094
all 15095
spec 15095 5 2185
spec 92 5 2185
mp 7136 15097 15098
intro 15099
= 169 394
imp 15101 89
all 15102
imp 15103 89
imp 15104 15088
all 15105
all 15106
imp 15107 89
all 15108
imp 15109 89
imp 656 15110
imp 15095 15111
all 15112
imp 498 879
all 15114
all 15115
imp 15116 89
all 15117
imp 15118 89
imp 4926 15119
ind 15095
= 0 286
imp 15122 89
all 15123
imp 15124 89
imp 15125 89
imp 275 15126
imp 15127 89
imp 3869 15128
imp 498 15129
all 15130
all 15131
spec 15117 0 2185
mp 15132 15133 4956
intro 15134
intro 15135
mp 15120 15121 15136
mp 556 2185 2185
= 169 355
imp 15139 89
all 15140
imp 15141 89
imp 957 766
imp 15142 15143
all 15144
all 15145
imp 15146 89
all 15147
imp 15148 89
imp 4257 14852
imp 1001 15150
all 15151
all 15152
imp 15153 89
all 15154
imp 15155 89
* 394 308
s 15157
= 169 15158
imp 15159 89
all 15160
imp 15161 89
* 1 15158
+ 15163 17
= 5 15164
imp 15165 89
all 15166
imp 15167 89
imp 15168 89
imp 15162 15169
imp 15170 89
imp 14967 14852
imp 910 15172
all 15173
all 15174
imp 15175 89
imp 15171 15176
imp 15177 89
imp 15178 89
all 15179
= 245 308
imp 15181 89
all 15182
imp 15183 89
= 59 433
imp 15185 89
all 15186
imp 15187 89
imp 6058 15188
imp 521 15189
all 15190
* 355 433
s 15192
= 169 15193
imp 15194 89
all 15195
imp 15196 89
* 1 15193
+ 15198 17
= 5 15199
imp 15200 89
all 15201
imp 15202 89
imp 15203 89
imp 15197 15204
imp 15205 89
= 433 950
imp 15207 89
all 15208
imp 15209 89
imp 15210 89
imp 948 15211
imp 15212 89
= 112 950
imp 15214 89
all 15215
imp 15216 89
imp 15217 89
imp 948 15218
imp 15219 89
imp 15213 15220
imp 1382 15221
all 15222
all 15223
imp 15224 89
imp 15206 15225
imp 15226 89
imp 15227 89
all 15228
imp 15229 89
imp 6058 15230
imp 15191 15231
imp 15184 15232
= 245 433
imp 15234 89
all 15235
imp 15236 89
= 59 396
imp 15238 89
all 15239
imp 15240 89
imp 556 15241
imp 521 15242
all 15243
= 5 14431
imp 15245 89
all 15246
imp 15247 89
imp 15248 89
imp 14430 15249
imp 15250 89
= 396 4250
imp 15252 89
all 15253
imp 15254 89
imp 15255 89
imp 4248 15256
imp 15257 89
= 112 4250
imp 15259 89
all 15260
imp 15261 89
imp 15262 89
imp 4248 15263
imp 15264 89
imp 15258 15265
imp 744 15266
all 15267
all 15268
imp 15269 89
imp 15251 15270
imp 15271 89
imp 15272 89
all 15273
imp 15274 89
imp 14790 15275
imp 15244 15276
imp 15237 15277
all 15278
= 357 752
imp 15280 89
all 15281
imp 15282 89
imp 15283 89
imp 750 15284
imp 15285 89
imp 15286 766
imp 744 15287
all 15288
all 15289
imp 15290 89
imp 740 15291
imp 15292 89
imp 15293 89
all 15294
imp 15295 89
imp 556 15296
imp 733 15297
imp 726 15298
all 15299
all 15300
spec 782 5 2185
spec 15301 112 15302
spec 15279 17 15303
spec 15233 1 15304
mp 597 15305 2185
= 8 396
imp 15307 89
all 15308
imp 15309 89
imp 15310 15188
imp 521 15311
spec 15312 1 2185
mp 521 15313 2185
imp 14652 108
imp 2171 15315
spec 125 1 2185
spec 124 112 15317
spec 15316 308 15318
mp 601 15319 2185
mp 2604 15320 2185
mp 14790 15314 15321
intro 15322
intro 15323
gen 15324
mp 608 15306 15325
= 2188 127
imp 15327 89
all 15328
imp 15329 89
imp 13203 108
imp 4397 15331
spec 124 433 15317
spec 15332 112 15333
* 394 396
s 15335
= 7 15336
imp 15337 89
all 15338
imp 15339 89
* 1 15336
+ 15341 5
= 357 15342
imp 15343 89
all 15344
imp 15345 89
imp 15346 89
imp 15340 15347
imp 15348 89
= 8 357
imp 15350 89
all 15351
imp 15352 89
imp 15349 15353
= 8 386
imp 15355 89
all 15356
imp 15357 89
imp 957 15358
all 15359
= 8 327
imp 15361 89
all 15362
imp 15363 89
imp 14419 15364
all 15365
all 15366
spec 787 433 2185
spec 15367 308 15368
spec 15360 17 15369
spec 15354 1 15370
mp 2384 15371 2185
mp 15310 15334 15372
mp 15330 15373 2185
mp 601 15326 15374
imp 4280 15220
imp 3618 15376
all 15377
all 15378
imp 15379 89
all 15380
imp 15381 89
spec 15380 1 2185
= 5 308
imp 15384 89
= 432 396
imp 15386 89
all 15387
imp 15388 89
= 433 14532
imp 15390 89
all 15391
imp 15392 89
imp 15393 89
imp 14531 15394
imp 15395 89
= 127 14532
imp 15397 89
all 15398
imp 15399 89
imp 15400 89
imp 14531 15401
imp 15402 89
imp 15396 15403
imp 15389 15404
= 308 4250
imp 15406 89
all 15407
imp 15408 89
imp 15409 89
imp 4248 15410
imp 15411 89
imp 15258 15412
imp 428 15413
all 15414
spec 15415 5 2185
spec 15405 1 15416
mp 910 15417 2185
* 251 327
s 15419
= 7 15420
imp 15421 89
all 15422
imp 15423 89
* 1 15420
+ 15425 5
= 1045 15426
imp 15427 89
all 15428
imp 15429 89
imp 15430 89
imp 15424 15431
imp 15432 89
imp 15433 15396
imp 15389 15434
imp 4304 15258
imp 428 15436
all 15437
spec 15438 5 2185
spec 15435 1 15439
mp 910 15440 2185
mp 4257 15441 2185
mp 14967 15418 15442
intro 15443
spec 4401 308 4402
spec 4408 308 4409
mp 1001 15446 2185
mp 5340 15445 15447
mp 15385 15448 2185
mp 910 15444 15449
mp 14852 2185 15450
intro 15451
* 6 357
s 15453
= 169 15454
imp 15455 89
all 15456
imp 15457 89
* 1 15454
+ 15459 17
= 127 15460
imp 15461 89
all 15462
imp 15463 89
imp 15464 89
imp 15458 15465
imp 15466 89
subst 4436 5 308 2185 4438
= 7 3289
imp 15469 89
all 15470
imp 15471 89
+ 3294 5
= 327 15473
imp 15474 89
all 15475
imp 15476 89
imp 15477 89
imp 15472 15478
imp 15479 89
* 397 357
s 15481
= 7 15482
imp 15483 89
all 15484
imp 15485 89
* 1 15482
+ 15487 5
= 127 15488
imp 15489 89
all 15490
imp 15491 89
imp 15492 89
imp 15486 15493
imp 15494 89
= 7 2206
imp 15496 89
all 15497
imp 15498 89
+ 2211 5
= 1045 15500
imp 15501 89
all 15502
imp 15503 89
imp 15504 89
imp 15499 15505
imp 15506 89
imp 15507 7553
imp 3222 15508
= 169 2421
imp 15510 89
all 15511
imp 15512 89
+ 2426 17
= 1166 15514
imp 15515 89
all 15516
imp 15517 89
imp 15518 89
imp 15513 15519
imp 15520 89
= 7 2421
imp 15522 89
all 15523
imp 15524 89
+ 2426 5
= 1166 15526
imp 15527 89
all 15528
imp 15529 89
imp 15530 89
imp 15525 15531
imp 15532 89
imp 15533 104
imp 15521 15534
all 15535
* 251 1166
s 15537
= 169 15538
imp 15539 89
all 15540
imp 15541 89
* 1 15538
+ 15543 17
= 1129 15544
imp 15545 89
all 15546
imp 15547 89
imp 15548 89
imp 15542 15549
imp 15550 89
= 7 15538
imp 15552 89
all 15553
imp 15554 89
+ 15543 5
= 1129 15556
imp 15557 89
all 15558
imp 15559 89
imp 15560 89
imp 15555 15561
imp 15562 89
imp 15563 104
imp 15551 15564
all 15565
all 15566
= 1158 695
imp 15568 89
all 15569
imp 15570 89
imp 15571 89
imp 693 15572
imp 15573 89
= 1158 845
imp 15575 89
all 15576
imp 15577 89
imp 15578 89
imp 844 15579
imp 15580 89
imp 15581 104
imp 15574 15582
all 15583
all 15584
all 15585
spec 858 386 2185
spec 15586 357 15587
spec 15567 308 15588
spec 15536 112 15589
spec 15509 1 15590
mp 3302 15591 2185
mp 15480 15592 2185
subst 15495 112 1 15593 2185
intro 15594
* 6 327
s 15596
= 169 15597
imp 15598 89
all 15599
imp 15600 89
* 1 15597
+ 15602 17
= 1045 15603
imp 15604 89
all 15605
imp 15606 89
imp 15607 89
imp 15601 15608
imp 15609 89
subst 12500 308 5 15468 12561
subst 15610 5 308 15611 2185
mp 15480 15595 15612
subst 15467 308 5 15468 15613
mp 14852 2185 15614
intro 15615
mp 15385 15452 15616
intro 15617
dne 15618
intro 15619
intro 15620
gen 15621
gen 15622
mp 15153 15383 15623
intro 15624
intro 15625
mp 15175 2185 2185
intro 15627
intro 15628
mp 15177 2185 15629
intro 15630
dne 15631
mp 15175 15626 15632
intro 15633
mp 15171 2185 2185
intro 15635
intro 15636
mp 15177 2185 15637
intro 15638
dne 15639
mp 15171 15634 15640
intro 15641
mp 15178 15642 2185
mp 15382 2185 15643
intro 15644
gen 15645
mp 15180 15375 15646
intro 15647
dne 15648
mp 15156 2185 15649
intro 15650
gen 15651
mp 2386 2403 15652
intro 15653
dne 15654
mp 15149 2185 15655
intro 15656
gen 15657
mp 15093 15138 15658
intro 15659
dne 15660
intro 15661
= 25 168
imp 15663 89
all 15664
imp 15665 89
imp 186 108
imp 15666 15667
spec 124 193 15317
spec 15668 17 15669
spec 102 1 2185
mp 102 15670 15671
mp 656 15672 2185
mp 556 15662 15673
intro 15674
intro 15675
gen 15676
mp 15113 15137 15677
mp 15096 15100 15678
intro 15679
intro 15680
intro 15681
gen 15682
gen 15683
gen 15684
gen 15685
mp 892 15083 15686
intro 15687
+ 703 5
= 15689 308
imp 15690 89
all 15691
imp 15692 89
imp 15693 89
imp 844 15694
imp 15695 89
+ 703 17
= 15697 308
imp 15698 89
all 15699
imp 15700 89
imp 15701 89
imp 693 15702
imp 15703 89
= 432 15158
imp 15705 89
all 15706
imp 15707 89
* 15158 1
+ 15709 112
= 15710 433
imp 15711 89
all 15712
imp 15713 89
imp 15714 89
imp 15708 15715
imp 15716 89
= 7 15158
imp 15718 89
all 15719
imp 15720 89
+ 15709 5
= 15722 433
imp 15723 89
all 15724
imp 15725 89
imp 15726 89
imp 15721 15727
imp 15728 89
imp 15729 4398
imp 15717 15730
* 15193 1
+ 15732 17
= 15733 396
imp 15734 89
all 15735
imp 15736 89
imp 15737 89
imp 15197 15738
imp 15739 89
= 7 15193
imp 15741 89
all 15742
imp 15743 89
+ 15732 5
= 15745 396
imp 15746 89
all 15747
imp 15748 89
imp 15749 89
imp 15744 15750
imp 15751 89
imp 15752 104
imp 15740 15753
all 15754
= 815 357
imp 15756 89
all 15757
imp 15758 89
imp 15759 89
imp 814 15760
imp 15761 89
= 257 357
imp 15763 89
all 15764
imp 15765 89
imp 15766 89
imp 255 15767
imp 15768 89
imp 15769 104
imp 15762 15770
all 15771
all 15772
spec 834 127 2185
spec 15773 270 15774
spec 15755 5 15775
spec 15731 1 15776
+ 15163 5
= 433 15778
imp 15779 89
all 15780
imp 15781 89
imp 15782 89
imp 15721 15783
imp 15784 89
imp 15785 15729
* 746 1
+ 15787 5
= 15788 396
imp 15789 89
all 15790
imp 15791 89
imp 15792 89
imp 750 15793
imp 15794 89
imp 759 15795
all 15796
= 357 286
imp 15798 89
all 15799
imp 15800 89
imp 15801 89
imp 275 15802
imp 15803 89
= 277 357
imp 15805 89
all 15806
imp 15807 89
imp 15808 89
imp 275 15809
imp 15810 89
imp 15804 15811
all 15812
all 15813
spec 839 127 2185
spec 15814 112 15815
spec 15797 17 15816
spec 15786 5 15817
mp 702 15818 2185
mp 15704 15777 15819
spec 15786 1 15817
mp 852 15821 2185
mp 15696 15820 15822
intro 15823
intro 15824
gen 15825
gen 15826
gen 15827
gen 15828
gen 15829
mp 859 15688 15830
intro 15831
mp 275 2185 2185
intro 15833
intro 15834
mp 292 2185 15835
intro 15836
dne 15837
mp 275 2185 15838
mp 290 2185 2185
intro 15840
intro 15841
mp 292 2185 15842
intro 15843
dne 15844
spec 15699 1 2185
* 661 5
+ 15847 17
= 15848 1
subst 12565 127 286 2185 12704
= 15848 42
= 703 694
spec 66 271 2185
spec 15852 1 15853
refl 277
law 15855
subst 15851 276 285 15854 15856
subst 15849 286 127 15850 15857
mp 278 15846 15858
intro 15859
mp 15701 2185 15860
intro 15861
gen 15862
mp 289 15845 15863
intro 15864
dne 15865
mp 281 15839 15866
intro 15867
intro 15868
gen 15869
gen 15870
gen 15871
gen 15872
mp 840 15832 15873
intro 15874
imp 801 89
all 15876
+ 796 17
= 797 15878
= 12680 14901
imp 15880 7452
spec 12688 17 12689
spec 15881 796 15882
+ 9885 127
= 15884 1
+ 8731 112
+ 9885 112
= 15886 15887
imp 556 4398
imp 121 15889
spec 214 5 2185
spec 15890 1 15891
= 432 355
imp 15893 89
all 15894
imp 15895 89
+ 1386 112
= 15897 433
+ 8731 127
= 15899 433
imp 15900 204
imp 15898 15901
imp 5605 15902
+ 435 127
= 15904 396
+ 10284 308
= 15906 396
imp 15907 204
imp 15905 15908
imp 5708 15909
all 15910
= 2595 358
imp 15912 89
all 15913
imp 15914 89
+ 398 308
= 15916 357
+ 10124 17
= 15918 357
imp 15919 204
imp 15917 15920
imp 15915 15921
all 15922
all 15923
+ 359 112
= 15925 386
* 358 1
+ 15927 17
= 15928 386
imp 15929 204
imp 15926 15930
imp 6588 15931
all 15932
all 15933
all 15934
= 797 327
= 800 327
imp 15937 204
imp 15936 15938
imp 795 15939
all 15940
all 15941
all 15942
all 15943
spec 809 308 2185
spec 15944 127 15945
spec 15935 17 15946
spec 15924 112 15947
spec 15911 1 15948
spec 15903 5 15949
mp 15896 15950 2185
mp 801 15951 2185
mp 798 15952 2185
mp 108 15892 15953
= 15884 433
= 15886 433
imp 15956 556
imp 15955 15957
imp 6225 15958
+ 435 308
= 15960 396
+ 10284 127
= 15962 396
imp 15963 204
imp 15961 15964
imp 6355 15965
all 15966
+ 398 433
= 15968 357
imp 15969 15920
imp 6485 15970
all 15971
all 15972
spec 15935 112 15946
spec 15973 17 15974
spec 15967 5 15975
spec 15959 1 15976
mp 795 15977 2185
mp 798 15978 2185
mp 801 15979 2185
mp 204 15954 15980
subst 4436 5 1 15981 4438
subst 5158 1 5 15982 5160
refl 15878
law 15984
subst 15888 5 1 15983 15985
= 1 15897
refl 800
law 15988
subst 15987 800 308 2185 15989
subst 12549 800 15878 15986 15990
subst 15885 308 15878 15991 2185
mp 15879 15883 15992
mp 6040 2185 15993
intro 15994
gen 15995
mp 15877 2185 15996
intro 15997
dne 15998
mp 37 2185 15999
intro 16000
gen 16001
mp 818 2185 16002
intro 16003
dne 16004
intro 16005
mp 826 2185 2185
intro 16007
intro 16008
mp 828 2185 16009
intro 16010
dne 16011
mp 826 16006 16012
intro 16013
mp 255 2185 2185
intro 16015
intro 16016
mp 828 2185 16017
intro 16018
dne 16019
mp 255 16014 16020
intro 16021
mp 829 16022 2185
intro 16023
mp 819 2185 2185
intro 16025
intro 16026
mp 821 2185 16027
intro 16028
dne 16029
mp 819 16024 16030
intro 16031
mp 814 2185 2185
intro 16033
intro 16034
mp 821 2185 16035
intro 16036
dne 16037
mp 814 16032 16038
intro 16039
mp 822 16040 2185
intro 16041
intro 16042
gen 16043
gen 16044
gen 16045
gen 16046
mp 835 15875 16047
intro 16048
s 15884
+ 16050 1
= 16051 15884
imp 16052 89
all 16053
imp 16054 89
spec 181 797 2185
+ 15897 1
= 16057 15884
imp 16058 89
all 16059
imp 16060 89
= 16051 15897
imp 16062 89
all 16063
imp 16064 89
+ 9888 308
s 16066
+ 16067 1
+ 9884 127
= 16068 16069
imp 16070 89
all 16071
imp 16072 89
+ 16069 1
= 16074 5
imp 16075 89
all 16076
imp 16077 89
= 16068 5
imp 16079 89
all 16080
imp 16081 89
imp 16078 16082
imp 16073 16083
* 397 127
+ 16085 433
s 16086
+ 16087 1
= 16088 17
imp 16089 89
all 16090
imp 16091 89
= 16088 5
imp 16093 89
all 16094
imp 16095 89
imp 108 16096
imp 16092 16097
all 16098
s 797
spec 125 16100 2185
spec 16099 800 16101
spec 16084 797 16102
+ 9885 355
+ 16104 1
= 16105 15897
imp 16106 89
all 16107
imp 16108 89
= 16051 16104
imp 16110 89
all 16111
imp 16112 89
+ 9888 434
= 16068 16114
imp 16115 89
all 16116
imp 16117 89
+ 16114 1
= 16119 5
imp 16120 89
all 16121
imp 16122 89
imp 16123 16082
imp 16118 16124
+ 796 394
spec 16099 16126 16101
spec 16125 800 16127
+ 9885 394
+ 16129 1
= 16130 16104
imp 16131 89
all 16132
imp 16133 89
= 16051 16129
imp 16135 89
all 16136
imp 16137 89
+ 9888 355
= 16068 16139
imp 16140 89
all 16141
imp 16142 89
+ 16139 1
= 16144 5
imp 16145 89
all 16146
imp 16147 89
imp 16148 16082
imp 16143 16149
+ 796 251
spec 16099 16151 16101
spec 16150 16126 16152
= 16100 16151
= 16050 1
imp 16155 16082
spec 110 16100 2185
spec 16156 16151 16157
= 1 16129
addS 796 112
law 16160
refl 16151
law 16162
subst 16159 16151 16100 16161 16163
mp 16154 16158 16164
mp 16138 16153 16165
+ 9885 1
= 16167 9885
imp 16168 89
all 16169
imp 16170 89
+ 9888 1
= 16172 9888
imp 16173 89
all 16174
imp 16175 89
+ 9888 5
= 16144 16177
imp 16178 89
all 16179
imp 16180 89
imp 6053 16181
imp 16176 16182
+ 16085 1
= 16184 16085
imp 16185 89
all 16186
imp 16187 89
+ 16085 17
+ 16189 1
+ 16085 5
= 16190 16191
imp 16192 89
all 16193
imp 16194 89
imp 108 16195
imp 16188 16196
all 16197
+ 4582 1
= 16199 112
imp 16200 89
all 16201
imp 16202 89
+ 4582 17
+ 16204 1
= 16205 135
imp 16206 89
all 16207
imp 16208 89
imp 108 16209
imp 16203 16210
all 16211
all 16212
spec 144 796 2185
spec 16213 796 16214
spec 16198 251 16215
spec 16183 394 16216
spec 92 796 2185
mp 16171 16217 16218
mp 795 16219 2185
mp 16134 16166 16220
mp 16113 16128 16221
+ 1386 1
= 16223 15897
imp 16224 89
all 16225
imp 16226 89
= 16105 1386
imp 16228 89
all 16229
imp 16230 89
= 16119 9884
imp 16232 89
all 16233
imp 16234 89
+ 9884 1
= 16236 5
imp 16237 89
all 16238
imp 16239 89
imp 16240 16123
imp 16235 16241
+ 16085 397
+ 16243 1
= 16244 17
imp 16245 89
all 16246
imp 16247 89
= 16244 5
imp 16249 89
all 16250
imp 16251 89
imp 108 16252
imp 16248 16253
all 16254
spec 125 16126 2185
spec 16255 799 16256
spec 16242 800 16257
* 355 168
+ 16259 1
= 16260 1386
imp 16261 89
all 16262
imp 16263 89
= 16105 16259
imp 16265 89
all 16266
imp 16267 89
* 434 251
= 16119 16269
imp 16270 89
all 16271
imp 16272 89
+ 16269 1
= 16274 5
imp 16275 89
all 16276
imp 16277 89
imp 16278 16123
imp 16273 16279
* 394 6
spec 16255 16281 16256
spec 16280 799 16282
= 16126 16281
= 16104 1
imp 16285 16123
spec 110 16126 2185
spec 16286 16281 16287
= 1 16259
mulS 394 5
law 16290
refl 16281
law 16292
subst 16289 16281 16126 16291 16293
mp 16284 16288 16294
mp 16268 16283 16295
= 16274 435
imp 16297 89
all 16298
imp 16299 89
imp 4183 16300
imp 13362 16301
= 1107 397
imp 16303 89
all 16304
imp 16305 89
+ 8734 1
= 16307 398
imp 16308 89
all 16309
imp 16310 89
imp 108 16311
imp 16306 16312
all 16313
* 358 17
+ 16315 1
= 16316 148
imp 16317 89
all 16318
imp 16319 89
imp 108 16320
imp 5775 16321
all 16322
all 16323
spec 157 394 2185
spec 16324 394 16325
spec 16314 6 16326
spec 16302 1 16327
mp 13358 16328 13396
mp 186 16329 2185
mp 16264 16296 16330
mp 16231 16258 16331
= 800 800
spec 16225 17 2185
mp 16333 16334 15989
intro 16335
mp 16227 16332 16336
mp 16109 16222 16337
mp 16065 16103 16338
= 800 797
= 15897 1
imp 16341 16078
spec 110 800 2185
spec 16342 797 16343
= 1 15884
refl 797
law 16346
subst 16345 797 308 2185 16347
subst 16341 308 797 16348 2185
mp 16340 16344 16349
mp 16061 16339 16350
mp 16055 16056 16351
intro 16352
mp 186 16353 13577
intro 16354
dne 16355
intro 16356
intro 16357
intro 16358
gen 16359
gen 16360
gen 16361
gen 16362
gen 16363
gen 16364
mp 810 16049 16365
intro 16366
imp 5158 89
spec 210 1 2185
spec 209 5 16369
imp 564 556
spec 206 5 2185
spec 16371 1 16372
mp 200 16373 2185
mp 204 16370 16374
imp 4398 121
spec 110 5 2185
spec 16376 1 16377
subst 5158 1 5 2185 5160
mp 104 16378 16379
mp 108 2185 16380
intro 16381
mp 16368 16375 16382
intro 16383
gen 16384
gen 16385
mp 791 16367 16386
intro 16387
+ 5 285
= 16389 127
spec 2169 285 2185
* 5 661
+ 17 16392
= 16393 1
= 25 42
spec 15 5 2185
spec 16395 285 16396
subst 16394 286 127 15850 16397
mp 16390 16391 16398
intro 16399
mp 2171 2185 16400
intro 16401
gen 16402
mp 289 15845 16403
intro 16404
dne 16405
intro 16406
gen 16407
gen 16408
gen 16409
gen 16410
mp 788 16388 16411
intro 16412
* 6 308
s 16414
* 16415 1
* 15158 17
s 16417
= 16416 16418
imp 16419 89
all 16420
imp 16421 89
imp 6923 16422
all 16423
imp 16424 89
all 16425
imp 204 605
imp 521 16427
all 16428
* 6 433
s 16430
* 16431 1
* 2371 17
s 16433
= 16432 16434
imp 16435 89
all 16436
imp 16437 89
imp 656 16438
all 16439
imp 16440 89
all 16441
imp 16442 89
imp 16429 16443
imp 597 16444
spec 675 17 2185
spec 16445 5 16446
mp 726 16447 2185
mp 733 16448 2185
+ 15163 112
= 5 16450
imp 16451 89
all 16452
imp 16453 89
imp 16454 89
imp 15708 16455
imp 16456 89
imp 925 14852
imp 910 16458
all 16459
all 16460
imp 16461 89
imp 16457 16462
imp 16463 89
imp 16464 89
all 16465
imp 16466 89
s 15847
* 660 308
+ 16469 17
* 16468 16470
+ 308 16471
= 16472 695
imp 16473 89
all 16474
imp 16475 89
imp 16476 89
imp 693 16477
imp 16478 89
* 15193 112
s 16480
* 15192 396
+ 16482 127
* 16481 16483
+ 396 16484
= 16485 752
imp 16486 89
all 16487
imp 16488 89
imp 16489 89
imp 750 16490
imp 16491 89
imp 759 16492
imp 744 16493
all 16494
all 16495
imp 16496 89
imp 16479 16497
imp 16498 89
s 276
* 270 127
+ 16501 5
* 16500 16502
+ 127 16503
spec 16465 16504 2185
= 25 660
imp 16506 89
all 16507
imp 16508 89
imp 121 4407
spec 175 5 2185
spec 16510 270 16511
= 128 660
imp 16513 89
all 16514
imp 16515 89
imp 14652 121
imp 5519 16517
imp 108 863
imp 2161 16519
all 16520
spec 125 5 2185
spec 16521 112 16522
spec 16518 270 16523
mp 2156 16524 2185
+ 4076 1
= 16526 660
imp 16527 89
all 16528
imp 16529 89
= 128 4076
imp 16531 89
all 16532
imp 16533 89
* 51 308
= 2173 16535
imp 16536 89
all 16537
imp 16538 89
+ 16535 1
= 16540 5
imp 16541 89
all 16542
imp 16543 89
imp 16544 14652
imp 16539 16545
= 1114 17
imp 16547 89
all 16548
imp 16549 89
imp 108 14659
imp 16550 16551
all 16552
spec 125 112 2185
spec 16553 4053 16554
spec 16546 270 16555
= 112 4053
imp 7553 14652
spec 110 112 2185
spec 16558 4053 16559
= 1 4076
spec 56 112 2185
refl 4053
law 16563
subst 16561 4053 112 16562 16564
mp 16557 16560 16565
mp 16534 16556 16566
= 16540 796
imp 16568 89
all 16569
imp 16570 89
imp 14652 16571
imp 8594 16572
= 245 355
imp 16574 89
all 16575
imp 16576 89
+ 4091 1
= 16578 1386
imp 16579 89
all 16580
imp 16581 89
imp 108 16582
imp 16577 16583
all 16584
= 16578 148
imp 16586 89
all 16587
imp 16588 89
imp 108 16589
imp 726 16590
all 16591
all 16592
spec 157 51 2185
spec 16593 168 16594
spec 16585 112 16595
spec 16573 112 16596
mp 8590 16597 8603
spec 92 112 2185
mp 6756 16598 16599
mp 16530 16567 16600
mp 16516 16525 16601
mp 16509 16512 16602
mp 693 2185 16603
* 1 16502
+ 16605 127
* 16606 271
+ 16607 5
= 16504 16608
spec 16474 16606 2185
s 703
* 16611 16470
+ 308 16612
* 1 16470
+ 16614 308
* 16615 661
+ 16616 17
= 16613 16617
s 15709
* 15157 433
+ 16620 5
* 16619 16621
+ 433 16622
* 1 16621
+ 16624 433
* 16625 15158
+ 16626 5
= 16623 16627
all 16628
s 15732
* 15192 17
+ 16631 5
* 16630 16632
+ 17 16633
* 1 16632
+ 16635 17
* 16636 15193
+ 16637 5
= 16634 16638
all 16639
all 16640
spec 688 270 2185
spec 16641 127 16642
spec 16629 5 16643
spec 16618 1 16644
mp 16609 16610 16645
intro 16646
mp 16476 16604 16647
intro 16648
mp 16479 2185 16649
= 15787 16484
imp 16651 89
all 16652
imp 16653 89
* 14394 1
= 16655 5
imp 16656 89
all 16657
imp 16658 89
+ 357 5
= 16660 14431
imp 16661 89
all 16662
imp 16663 89
imp 16664 89
imp 14430 16665
imp 16666 89
imp 16659 16667
imp 14438 16668
+ 16620 112
* 16418 16670
= 169 14440
imp 16672 89
all 16673
imp 16674 89
+ 14445 17
= 386 16676
imp 16677 89
all 16678
imp 16679 89
imp 16680 89
imp 16675 16681
imp 16682 89
* 14440 1
= 16684 5
imp 16685 89
all 16686
imp 16687 89
+ 386 5
= 16689 16676
imp 16690 89
all 16691
imp 16692 89
imp 16693 89
imp 16675 16694
imp 16695 89
imp 16688 16696
imp 16683 16697
all 16698
= 169 14975
imp 16700 89
all 16701
imp 16702 89
+ 14980 17
= 327 16704
imp 16705 89
all 16706
imp 16707 89
imp 16708 89
imp 16703 16709
imp 16710 89
* 14975 1
= 16712 5
imp 16713 89
all 16714
imp 16715 89
+ 327 5
= 16717 16704
imp 16718 89
all 16719
imp 16720 89
imp 16721 89
imp 16703 16722
imp 16723 89
imp 16716 16724
imp 16711 16725
all 16726
all 16727
= 1045 695
imp 16729 89
all 16730
imp 16731 89
imp 16732 89
imp 693 16733
imp 16734 89
+ 1045 5
= 16736 695
imp 16737 89
all 16738
imp 16739 89
imp 16740 89
imp 693 16741
imp 16742 89
imp 707 16743
imp 16735 16744
all 16745
all 16746
all 16747
spec 721 433 2185
spec 16748 308 16749
spec 16728 5 16750
spec 16699 1 16751
spec 16669 16671 16752
mp 759 16753 2185
= 15787 16481
imp 16755 89
all 16756
imp 16757 89
* 434 396
s 16759
* 16760 127
s 16761
= 16655 16762
imp 16763 89
all 16764
imp 16765 89
* 16762 5
= 16655 16767
imp 16768 89
all 16769
imp 16770 89
imp 16766 16771
= 16684 17
imp 16773 89
all 16774
imp 16775 89
= 16684 69
imp 16777 89
all 16778
imp 16779 89
imp 16776 16780
all 16781
spec 541 16415 2185
spec 16782 16418 16783
spec 16772 16670 16784
= 7 433
imp 16786 89
all 16787
imp 16788 89
* 6 396
s 16790
* 16791 1
= 16792 16762
imp 16793 89
all 16794
imp 16795 89
imp 16789 16796
spec 16797 5 2185
mp 744 16798 2185
mp 16758 16785 16799
mp 16654 16754 16800
intro 16801
intro 16802
gen 16803
gen 16804
mp 16496 16650 16805
intro 16806
mp 16499 16505 16807
intro 16808
mp 16467 2185 16809
intro 16810
gen 16811
mp 16426 16449 16812
intro 16813
dne 16814
intro 16815
intro 16816
intro 16817
gen 16818
gen 16819
gen 16820
gen 16821
mp 783 16413 16822
intro 16823
mp 693 2185 2185
intro 16825
intro 16826
mp 701 2185 16827
intro 16828
dne 16829
mp 693 2185 16830
mp 699 2185 2185
intro 16832
intro 16833
mp 701 2185 16834
intro 16835
dne 16836
+ 433 17
= 16838 16450
imp 16839 89
all 16840
imp 16841 89
= 15709 17
imp 16843 89
all 16844
+ 15198 127
= 1477 16846
imp 16847 89
all 16848
imp 16849 89
* 8 15158
+ 16851 112
= 16838 16852
spec 16848 8 2185
* 18 15193
+ 16855 127
= 14901 16856
* 5 15158
+ 16858 112
subst 12388 433 16859 2185 12496
* 17 15193
+ 16861 127
+ 16862 1
= 16863 16856
* 15193 5
= 1 16865
refl 15709
law 16867
subst 16866 15709 17 2185 16868
subst 6064 17 15709 16869 6066
+ 16862 16865
= 16871 1
* 1 10550
+ 2053 112
+ 10551 16874
+ 5 16875
+ 11075 16876
+ 16873 16877
+ 1 16878
= 1 16856
= 16856 1
+ 10551 2053
+ 5 16882
+ 11075 16883
+ 16873 16884
+ 1 16885
+ 16886 112
+ 10570 7580
+ 17 16888
+ 3576 16889
+ 11779 16890
+ 5 16891
+ 16892 127
= 16893 1
+ 16885 112
+ 1 16895
+ 16891 127
+ 5 16897
= 16898 8
= 16897 1
+ 16884 112
+ 16873 16901
+ 16890 127
+ 11779 16903
+ 11779 1
= 16904 16905
= 16903 1
+ 16883 112
+ 11075 16908
+ 16889 127
+ 3576 16910
+ 3576 1
= 16911 16912
= 16910 1
+ 16882 112
+ 5 16915
+ 16888 127
+ 17 16917
= 16918 25
+ 16888 1
+ 7580 1
+ 10570 16921
= 16920 16922
+ 10705 5
+ 16924 1
+ 10705 8
= 16925 16926
all 16927
spec 23 10551 2185
spec 16928 2053 16929
spec 16923 112 16930
refl 16916
law 16932
subst 16919 16915 16875 16931 16933
+ 16889 1
+ 17 16920
= 16935 16936
+ 112 8
= 159 16938
all 16939
spec 23 5 2185
spec 16940 16882 16941
spec 16937 112 16942
subst 16914 16916 16876 16934 16943
refl 16909
law 16945
subst 16913 16908 16876 16944 16946
+ 16890 1
+ 3576 16935
= 16948 16949
+ 8441 5
+ 16951 1
+ 8441 8
= 16952 16953
all 16954
spec 23 11075 2185
spec 16955 16883 16956
spec 16950 112 16957
subst 16907 16909 16877 16947 16958
refl 16902
law 16960
subst 16906 16901 16877 16959 16961
+ 16891 1
+ 11779 16948
= 16963 16964
+ 11786 5
+ 16966 1
+ 11786 8
= 16967 16968
all 16969
spec 23 16873 2185
spec 16970 16884 16971
spec 16965 112 16972
subst 16900 16902 16878 16962 16973
refl 16896
law 16975
subst 16899 16895 16878 16974 16976
+ 16892 1
+ 5 16963
= 16978 16979
spec 23 1 2185
spec 22 16885 16981
spec 16980 112 16982
subst 16894 16896 16879 16977 16983
= 16856 12680
= 16855 1
+ 10550 308
+ 51 16987
* 13 16988
+ 5 17
+ 10543 433
+ 51 16991
* 16990 16992
= 16993 1
+ 16873 11075
+ 1 16995
+ 16996 16883
+ 11779 3576
+ 5 16998
+ 16999 16889
= 17000 1
+ 16995 16883
+ 1 17002
+ 16998 16889
+ 5 17004
= 17005 8
+ 16998 1
+ 11779 16912
= 17007 17008
spec 16970 11075 16971
spec 17009 16883 17010
refl 17003
law 17012
subst 17006 17002 16885 17011 17013
+ 16999 1
+ 5 17007
= 17015 17016
spec 22 16995 16981
spec 17017 16883 17018
subst 17001 17003 16886 17014 17019
* 1 16988
* 5 16988
+ 17021 17022
* 5 16992
* 17 16992
+ 17024 17025
= 17026 1
+ 16996 17022
+ 16999 17025
= 17029 17015
= 17025 1
* 5 16987
+ 7419 17032
* 17 51
* 17 16991
+ 17034 17035
= 17036 1
+ 5 17032
+ 17 17035
= 17039 25
+ 10543 1
* 17 17041
+ 10570 70
= 17042 17043
spec 11727 10550 11728
spec 17044 308 17045
refl 17038
law 17047
subst 17040 17032 16882 17046 17048
+ 1 17035
= 17036 17050
spec 53 5 2185
refl 17033
law 17053
subst 17051 7419 5 17052 17054
subst 17037 17038 16883 17049 17055
* 17 245
+ 17034 70
= 17057 17058
spec 11727 51 11728
spec 17059 16987 17060
subst 17031 17033 16883 17056 17061
refl 17028
law 17063
subst 17030 17022 16883 17062 17064
+ 1 17025
= 17026 17066
= 17024 1
* 1 16987
+ 52 17069
* 5 16991
+ 7419 17071
= 17072 1
+ 1 17069
+ 5 17071
= 17075 8
* 5 17041
+ 11779 59
= 17077 17078
spec 74 1 2185
spec 73 10550 17080
spec 17079 308 17081
refl 17074
law 17083
subst 17076 17069 16995 17082 17084
+ 1 17071
= 17072 17086
refl 17070
law 17088
subst 17087 52 1 7422 17089
subst 17073 17074 16996 17085 17090
* 5 245
+ 7419 59
= 17092 17093
spec 73 51 17080
spec 17094 16987 17095
subst 17068 17070 16996 17091 17096
refl 17023
law 17098
subst 17067 17021 16996 17097 17099
subst 17027 17028 16997 17065 17100
* 16990 1
+ 59 70
= 17102 17103
spec 80 1 2185
spec 79 5 17105
spec 17104 16988 17106
subst 16994 17023 16997 17101 17107
subst 16994 16997 16886 17020 17108
* 13 15158
* 16990 15193
= 17111 17102
= 15193 1
+ 16987 51
+ 16991 51
= 17115 1
+ 10550 9683
+ 10543 245
+ 51 17041
= 17118 17119
+ 10572 8
+ 10572 1
+ 5 17122
= 17121 17123
all 17124
spec 34 10550 2185
spec 17125 51 17126
spec 17120 308 17127
+ 10550 9712
+ 10543 9578
= 17130 17041
refl 17129
law 17132
subst 17131 9712 9683 9715 17133
+ 16991 1
+ 10543 1114
= 17135 17136
+ 10572 5
+ 17138 1
= 17139 17121
all 17140
spec 23 10550 2185
spec 17141 308 17142
spec 17137 51 17143
subst 17116 17129 17117 17134 17144
subst 17116 17117 16988 17128 17145
s 16987
= 1 17115
+ 16987 0
s 17149
+ 16991 0
s 17151
= 17152 193
add0 16987
law 17154
refl 17150
law 17156
subst 17153 17149 16987 17155 17157
addS 16987 0
law 17159
subst 17116 17150 17147 17158 17160
refl 17114
law 17162
subst 17148 17114 17147 17161 17163
= 15193 193
= 15192 1
+ 51 127
* 17167 308
* 9683 433
= 17169 1
+ 308 10550
spec 9713 10550 9714
+ 16535 10550
* 51 433
+ 17174 10543
+ 1 10543
= 17175 17176
spec 56 308 2185
refl 17173
law 17179
subst 17177 16535 308 17178 17180
= 11734 11736
spec 9971 127 9972
spec 17182 308 17183
subst 17170 17173 17171 17181 17184
subst 17170 17171 16987 17172 17185
= 15192 7572
= 355 1
+ 127 51
spec 12188 51 12189
= 1 9712
= 9712 1
s 7255
= 9719 193
add0 127
law 17195
refl 17193
law 17197
subst 17194 7255 127 17196 17198
addS 127 0
law 17200
subst 17192 17193 394 17199 17201
refl 17189
law 17203
subst 17191 17189 394 17202 17204
subst 17188 17189 17167 17190 17205
refl 15157
law 17207
subst 17187 394 17167 17206 17208
subst 17166 17168 16987 17186 17209
refl 15158
law 17211
subst 17165 15157 16987 17210 17212
subst 17113 17147 17114 17164 17213
subst 17113 17114 16988 17146 17214
refl 17110
law 17216
subst 17112 15158 16988 17215 17217
= 16855 15198
spec 16395 1 16396
refl 16851
law 17221
subst 17219 8 13 17220 17222
subst 16986 17110 16989 17218 17223
subst 16986 16989 16886 17109 17224
refl 16852
law 17226
subst 16985 16851 16886 17225 17227
subst 16881 16887 16879 16984 17228
subst 16880 16852 16879 17229 17227
+ 16876 16996
+ 7580 127
+ 10570 17232
+ 17 17233
+ 17234 16999
= 17235 1
+ 11075 16875
+ 16873 17237
+ 1 17238
+ 5 17239
+ 3576 17233
+ 11779 17241
+ 5 17242
+ 17 17243
= 17244 1
+ 5 17238
+ 1 17246
+ 17 17242
+ 5 17248
= 17249 8
= 17248 1
+ 5 17237
+ 16873 17252
+ 17 17241
+ 11779 17254
= 17255 16905
+ 17 16912
+ 3576 25
= 17257 17258
+ 5 113
= 16938 17260
all 17261
spec 34 5 2185
spec 17262 11075 17263
spec 17259 16875 17264
refl 17253
law 17266
subst 17256 17252 16877 17265 17267
+ 17 16905
+ 11779 25
= 17269 17270
spec 17262 16873 17263
spec 17271 17237 17272
subst 17251 17253 16878 17268 17273
refl 17247
law 17275
subst 17250 17246 16878 17274 17276
spec 17262 1 17263
spec 32 17238 17278
subst 17245 17247 16879 17277 17279
+ 16875 16996
+ 5 17281
+ 17233 16999
+ 17 17283
= 17284 25
= 17283 1
+ 11075 16874
+ 16873 17287
+ 1 17288
+ 10551 17289
+ 3576 17232
+ 11779 17291
+ 5 17292
+ 10570 17293
= 17294 1
+ 10551 17288
+ 1 17296
+ 10570 17292
+ 5 17298
= 17299 8
= 17298 1
+ 10551 17287
+ 16873 17302
+ 10570 17291
+ 11779 17304
= 17305 16905
+ 10570 16912
+ 10570 1
+ 3576 17308
= 17307 17309
+ 10705 1
+ 5 17311
= 16926 17312
all 17313
spec 34 10551 2185
spec 17314 11075 17315
spec 17310 16874 17316
refl 17303
law 17318
subst 17306 17302 17237 17317 17319
+ 10570 16905
+ 11779 17308
= 17321 17322
spec 17314 16873 17315
spec 17323 17287 17324
subst 17301 17303 17238 17320 17325
refl 17297
law 17327
subst 17300 17296 17238 17326 17328
+ 10570 8
+ 5 17308
= 17330 17331
spec 17314 1 17315
spec 17332 17288 17333
subst 17295 17297 17239 17329 17334
+ 16874 16996
+ 10551 17336
+ 17232 16999
+ 10570 17338
= 17339 17308
= 17338 1
+ 11075 112
+ 16873 17342
+ 1 17343
+ 2053 17344
+ 3576 127
+ 11779 17346
+ 5 17347
+ 7580 17348
= 17349 1
+ 2053 17343
+ 1 17351
+ 7580 17347
+ 5 17353
= 17354 8
= 17353 1
+ 2053 17342
+ 16873 17357
+ 7580 17346
+ 11779 17359
= 17360 16905
+ 7580 16912
+ 3576 16921
= 17362 17363
+ 3745 8
+ 5 10015
= 17365 17366
all 17367
spec 34 2053 2185
spec 17368 11075 17369
spec 17364 112 17370
refl 17358
law 17372
subst 17361 17357 17287 17371 17373
+ 7580 16905
+ 11779 16921
= 17375 17376
spec 17368 16873 17369
spec 17377 17342 17378
subst 17356 17358 17288 17374 17379
refl 17352
law 17381
subst 17355 17351 17288 17380 17382
+ 7580 8
+ 5 16921
= 17384 17385
spec 17368 1 17369
spec 17386 17343 17387
subst 17350 17352 17289 17383 17388
+ 112 16996
+ 2053 17390
+ 127 16999
+ 7580 17392
= 17393 16921
= 17392 1
+ 112 16995
+ 1 17396
+ 127 16998
+ 5 17398
= 17399 8
= 17398 1
+ 112 11075
+ 16873 17402
+ 127 3576
+ 11779 17404
= 17405 16905
= 128 12680
spec 15 112 2185
spec 17407 11075 17408
refl 17403
law 17410
subst 17406 17402 17342 17409 17411
+ 127 16905
+ 11779 128
= 17413 17414
+ 308 8
+ 5 2173
= 17416 17417
all 17418
spec 34 112 2185
spec 17419 16873 17420
spec 17415 11075 17421
subst 17401 17403 17343 17412 17422
refl 17397
law 17424
subst 17400 17396 17343 17423 17425
+ 5 128
= 10043 17427
spec 17419 1 17420
spec 17428 16995 17429
subst 17395 17397 17344 17426 17430
refl 17391
law 17432
subst 17394 17390 17344 17431 17433
+ 17232 1
+ 7580 128
= 17435 17436
+ 3745 5
+ 17438 1
= 17439 17365
all 17440
spec 23 2053 2185
spec 17441 112 17442
spec 17437 16996 17443
subst 17341 17391 17345 17434 17444
subst 17341 17345 17289 17389 17445
refl 17337
law 17447
subst 17340 17336 17289 17446 17448
+ 17233 1
+ 10570 17435
= 17450 17451
spec 16928 16874 16929
spec 17452 16996 17453
subst 17286 17337 17290 17449 17454
subst 17286 17290 17239 17335 17455
refl 17282
law 17457
subst 17285 17281 17239 17456 17458
+ 17234 1
+ 17 17450
= 17460 17461
spec 16940 16875 16941
spec 17462 16996 17463
subst 17236 17282 17240 17459 17464
subst 17236 17240 16879 17280 17465
+ 16876 15709
+ 17234 16865
= 17468 17460
= 16865 1
* 16988 1
* 16992 5
= 17472 1
* 16987 1
+ 55 17474
* 16991 5
+ 312 17476
= 17477 1
+ 1 17474
+ 5 17476
= 17480 8
= 17476 1
* 10550 1
+ 17483 11083
* 10543 5
+ 17485 8447
= 17486 1
+ 16873 11083
+ 11779 8447
= 17489 16905
refl 17488
law 17491
subst 17490 11083 11075 11088 17492
= 17486 11743
= 17485 1
* 127 11075
* 308 3576
= 17497 1
* 11124 308
* 2053 1
* 5 11083
= 17500 17501
spec 85 127 11080
spec 17502 308 17503
* 11046 308
* 7591 433
= 17506 7572
= 11083 11075
spec 66 127 2185
spec 17508 1 17509
refl 17505
law 17511
subst 17507 11046 11124 17510 17512
= 1 17506
spec 11459 1 11460
spec 11030 308 17515
subst 17514 17505 17496 17516 17512
subst 17498 17505 17499 17513 17517
subst 17498 17499 16873 17504 17518
* 127 11083
* 308 8447
= 17521 11083
refl 17520
law 17523
subst 17522 11083 11075 11088 17524
spec 11953 1 11954
subst 17495 17520 17496 17525 17526
subst 17495 17496 16873 17519 17527
refl 17484
law 17529
subst 17494 17483 16873 17528 17530
subst 17487 17488 16995 17493 17531
* 16991 1
+ 11951 7545
= 17533 17534
* 17138 1
+ 11977 59
= 17536 17537
all 17538
spec 80 10550 2185
spec 17539 308 17540
spec 17535 1 17541
subst 17482 17484 16995 17532 17542
refl 17479
law 17544
subst 17481 17474 16995 17543 17545
+ 1 17476
= 17477 17547
refl 17475
law 17549
subst 17548 55 1 11745 17550
subst 17478 17479 16996 17546 17551
* 16992 1
+ 55 17533
= 17553 17554
spec 9971 16987 9972
spec 17555 1 17556
subst 17473 17475 16996 17552 17557
= 16865 64
subst 17559 15158 16988 17215 16868
subst 17470 17471 16996 17558 17560
refl 17467
law 17562
subst 17469 15709 16996 17561 17563
+ 1 16865
= 16871 17565
= 16862 1
= 16862 12680
= 16861 1
= 16861 70
refl 16858
law 17571
subst 17570 15158 16988 17215 17572
subst 17569 17022 16883 17062 17573
refl 16859
law 17575
subst 17568 16858 16883 17574 17576
subst 17567 16908 16876 16944 17577
+ 16859 15709
refl 17579
law 17580
subst 17566 16859 16876 17578 17581
subst 16872 17467 17231 17564 17582
subst 16872 17231 16879 17466 17583
subst 16872 16879 16852 17230 17584
subst 16864 15709 17 16870 17585
subst 16857 16859 433 16860 17586
mp 16853 16854 17587
intro 17588
mp 16850 2185 17589
intro 17590
gen 17591
mp 16845 2185 17592
intro 17593
dne 17594
mp 16842 2185 17595
intro 17596
gen 17597
mp 698 16837 17598
intro 17599
dne 17600
mp 712 16831 17601
intro 17602
intro 17603
intro 17604
gen 17605
gen 17606
gen 17607
gen 17608
gen 17609
mp 722 16824 17610
intro 17611
+ 3250 17
* 893 17613
+ 112 17614
= 17615 1
* 1 7564
* 112 112
* 17 17618
* 1 17619
+ 17 7564
+ 5 17621
+ 17620 17622
+ 17617 17623
+ 10540 17624
+ 64 17625
* 5 17613
+ 17627 112
* 17628 394
+ 17629 17
= 1 17630
= 17630 1
+ 17620 17621
+ 17617 17633
+ 10540 17634
+ 64 17635
+ 17636 5
* 112 127
* 5 17638
* 127 127
* 112 17640
* 5 17641
+ 112 17638
+ 17642 17643
+ 17639 17644
+ 10581 17645
+ 7562 17646
+ 17647 17
= 17648 1
+ 17635 5
+ 64 17650
+ 17646 17
+ 7562 17652
= 17653 11299
= 17652 1
+ 17634 5
+ 10540 17656
+ 17645 17
+ 10581 17658
= 17659 10610
= 17658 1
+ 17633 5
+ 17617 17662
+ 17644 17
+ 17639 17664
+ 17639 1
= 17665 17666
= 17664 1
+ 17621 5
+ 17620 17669
+ 17643 17
+ 17642 17671
+ 17642 1
= 17672 17673
= 17671 1
+ 5 7564
+ 17 17676
+ 112 25
+ 17 113
= 17678 17679
all 17428
spec 34 17 2185
spec 17681 5 17682
spec 17680 7564 17683
+ 17 11277
+ 17638 17
+ 112 17686
= 17687 113
+ 17638 1
+ 1 17638
= 17689 17690
spec 15 7564 2185
spec 17691 5 17692
refl 17685
law 17694
subst 17688 11277 17676 17693 17695
+ 17643 1
+ 112 17689
= 17697 17698
spec 10045 7564 10046
spec 17699 5 17700
subst 17675 17685 17677 17696 17701
subst 17675 17677 17622 17684 17702
refl 17670
law 17704
subst 17674 17669 17622 17703 17705
+ 17644 1
+ 17642 17697
= 17707 17708
* 308 308
* 127 17710
* 17 17711
+ 17712 5
+ 17713 1
+ 17712 8
= 17714 17715
all 17716
spec 23 17620 2185
spec 17717 17621 17718
spec 17709 5 17719
subst 17668 17670 17623 17706 17720
refl 17663
law 17722
subst 17667 17662 17623 17721 17723
+ 17645 1
+ 17639 17707
= 17725 17726
* 17 10550
+ 17728 5
+ 17729 1
+ 17728 8
= 17730 17731
all 17732
spec 23 17617 2185
spec 17733 17633 17734
spec 17727 5 17735
subst 17661 17663 17624 17724 17736
refl 17657
law 17738
subst 17660 17656 17624 17737 17739
+ 17646 1
+ 10581 17725
= 17741 17742
spec 10985 17634 10986
spec 17743 5 17744
subst 17655 17657 17625 17740 17745
refl 17651
law 17747
subst 17654 17650 17625 17746 17748
+ 17647 1
+ 7562 17741
= 17750 17751
spec 12208 17635 12209
spec 17752 5 17753
subst 17649 17651 17626 17749 17754
= 17630 42
= 17629 1
+ 17617 17
+ 64 17758
+ 51 112
* 17759 17760
+ 17639 112
+ 7562 17762
* 17763 17167
= 17764 1
+ 64 10540
+ 17766 17634
+ 7562 10581
+ 17768 1
+ 7562 10610
= 17769 17770
spec 12208 10540 12209
spec 17771 17634 17772
* 64 17760
* 17758 17760
+ 17774 17775
* 7562 17167
* 17762 17167
+ 17777 17778
= 17779 1
+ 17766 17775
+ 17768 17778
= 17782 17769
= 17778 1
+ 17617 17620
+ 17785 17621
+ 17639 17642
+ 17787 1
+ 17639 17673
= 17788 17789
spec 17733 17620 17734
spec 17790 17621 17791
* 17617 17760
* 17 17760
+ 17793 17794
* 17639 17167
* 112 17167
+ 17796 17797
= 17798 1
+ 17785 17794
+ 17787 17797
= 17801 17788
= 17797 1
+ 17034 7564
* 112 51
+ 17805 17638
= 17806 17690
spec 53 17 2185
refl 17804
law 17809
subst 17807 17034 17 17808 17810
* 112 245
+ 17805 530
= 17812 17813
* 127 8
+ 3252 11046
= 17815 17816
all 17817
spec 74 17 2185
spec 17818 51 17819
spec 17814 112 17820
subst 17803 17804 17621 17811 17821
refl 17800
law 17823
subst 17802 17794 17621 17822 17824
+ 1 17797
= 17798 17826
= 17796 1
* 17617 51
* 17617 112
+ 17829 17830
* 17639 51
* 17639 127
+ 17832 17833
= 17834 1
+ 17617 17830
+ 17639 17833
= 17837 17666
= 17833 1
* 7564 112
* 1 17840
* 17638 127
* 5 17842
= 17843 59
* 17638 1
* 112 11046
= 17845 17846
* 127 59
= 3253 17848
all 17849
spec 86 17 2185
spec 17850 112 17851
spec 17847 112 17852
refl 17841
law 17854
subst 17844 17840 17619 17853 17855
* 17639 1
* 5 17845
= 17857 17858
spec 85 7564 11080
spec 17859 112 17860
subst 17839 17841 17620 17856 17861
refl 17836
law 17863
subst 17838 17830 17620 17862 17864
+ 1 17833
= 17834 17866
spec 53 17617 2185
refl 17831
law 17869
subst 17867 17829 17617 17868 17870
subst 17835 17836 17785 17865 17871
* 17639 245
+ 17832 17857
= 17873 17874
* 17728 8
* 17728 5
* 17728 1
+ 17877 17878
= 17876 17879
all 17880
spec 74 17617 2185
spec 17881 51 17882
spec 17875 112 17883
subst 17828 17831 17785 17872 17884
refl 17795
law 17886
subst 17827 17793 17785 17885 17887
subst 17799 17800 17786 17825 17888
* 17762 1
+ 17857 530
= 17890 17891
* 17729 1
+ 17878 59
= 17893 17894
all 17895
spec 80 17617 2185
spec 17896 17 17897
spec 17892 17760 17898
subst 17784 17795 17786 17889 17899
subst 17784 17786 17634 17792 17900
refl 17781
law 17902
subst 17783 17775 17634 17901 17903
+ 1 17778
= 17779 17905
= 17777 1
* 64 51
+ 17908 11224
* 7562 51
+ 17910 11227
= 17911 1
+ 64 11224
+ 7562 11227
= 17914 11299
refl 17913
law 17916
subst 17915 11224 10540 11269 17917
+ 1 11227
= 17911 17919
spec 53 64 2185
refl 17909
law 17922
subst 17920 17908 64 17921 17923
subst 17912 17913 17766 17918 17924
* 7562 245
+ 17910 11265
= 17926 17927
spec 12168 51 12169
spec 17928 112 17929
subst 17907 17909 17766 17925 17930
refl 17776
law 17932
subst 17906 17774 17766 17931 17933
subst 17780 17781 17767 17904 17934
* 17763 1
+ 11265 17890
= 17936 17937
spec 11281 17758 11282
spec 17938 17760 17939
subst 17765 17776 17767 17935 17940
subst 17765 17767 17636 17773 17941
* 17759 251
* 17763 394
= 17944 17936
= 394 1
+ 112 51
spec 17407 51 17408
= 1 17189
= 17189 1
s 7174
= 17193 193
add0 112
law 17953
refl 17951
law 17955
subst 17952 7174 112 17954 17956
addS 112 0
law 17958
subst 17950 17951 251 17957 17959
refl 17947
law 17961
subst 17949 17947 251 17960 17962
subst 17946 17947 17760 17948 17963
refl 17943
law 17965
subst 17945 251 17760 17964 17966
* 1 394
= 17629 17968
= 17628 1
+ 64 17617
+ 17971 17
+ 7562 17639
+ 17973 1
+ 7562 17666
= 17974 17975
spec 12208 17617 12209
spec 17976 17 17977
= 17628 14901
= 17627 1
* 1 17676
* 5 25
+ 7562 59
= 17982 17983
spec 73 5 17080
spec 17984 7564 17985
= 17627 59
= 17613 1
= 17613 42
= 11046 11124
spec 66 112 2185
spec 17990 17 17991
refl 678
law 17993
subst 17989 586 7564 17992 17994
subst 17988 11277 17676 17693 17995
refl 681
law 17997
subst 17987 678 17676 17996 17998
subst 17980 17981 17971 17986 17999
refl 682
law 18001
subst 17979 681 17971 18000 18002
subst 17970 17972 17759 17978 18003
refl 683
law 18005
subst 17969 682 17759 18004 18006
subst 17757 17943 17761 17967 18007
subst 17757 17761 17636 17942 18008
refl 684
law 18010
subst 17756 683 17636 18009 18011
subst 17632 17637 17626 17755 18012
subst 17631 684 17626 18013 18011
+ 17620 17676
+ 17617 18015
+ 10540 18016
+ 64 18017
+ 17 18018
+ 17 17638
+ 17642 18020
+ 17639 18021
+ 10581 18022
+ 7562 18023
+ 112 18024
= 18025 1
+ 17 18017
+ 64 18027
+ 112 18023
+ 7562 18029
= 18030 11299
= 18029 1
+ 17 18016
+ 10540 18033
+ 112 18022
+ 10581 18035
= 18036 10610
= 18035 1
+ 17 18015
+ 17617 18039
+ 112 18021
+ 17639 18041
= 18042 17666
= 18041 1
+ 17620 17677
+ 112 18020
+ 17642 18046
= 18047 17673
refl 18045
law 18049
subst 18048 17677 17622 17684 18050
+ 112 17673
+ 17642 113
= 18052 18053
spec 17681 17620 17682
spec 18054 17676 18055
subst 18044 18045 17623 18051 18056
refl 18040
law 18058
subst 18043 18039 17623 18057 18059
+ 112 17666
+ 17639 113
= 18061 18062
spec 17681 17617 17682
spec 18063 18015 18064
subst 18038 18040 17624 18060 18065
refl 18034
law 18067
subst 18037 18033 17624 18066 18068
+ 112 10610
+ 10581 113
= 18070 18071
spec 17681 10540 17682
spec 18072 18016 18073
subst 18032 18034 17625 18069 18074
refl 18028
law 18076
subst 18031 18027 17625 18075 18077
+ 112 11299
+ 7562 113
= 18079 18080
spec 17681 64 17682
spec 18081 18017 18082
subst 18026 18028 17626 18078 18083
= 17615 113
= 17614 1
+ 1 7595
+ 51 18087
* 18088 17676
+ 5 4759
+ 51 18090
* 18091 18020
= 18092 1
+ 10540 17785
+ 64 18094
+ 17676 18095
+ 10581 17787
+ 7562 18097
+ 18020 18098
= 18099 1
+ 17620 7564
+ 17617 18101
+ 10540 18102
+ 64 18103
+ 5 18104
+ 17642 17638
+ 17639 18106
+ 10581 18107
+ 7562 18108
+ 17 18109
= 18110 1
+ 5 18103
+ 64 18112
+ 17 18108
+ 7562 18114
= 18115 11299
= 18114 1
+ 5 18102
+ 10540 18118
+ 17 18107
+ 10581 18120
= 18121 10610
= 18120 1
+ 5 18101
+ 17617 18124
+ 17 18106
+ 17639 18126
= 18127 17666
+ 17 17673
+ 17642 25
= 18129 18130
spec 17262 17620 17263
spec 18131 7564 18132
refl 18125
law 18134
subst 18128 18124 18015 18133 18135
+ 17 17666
+ 17639 25
= 18137 18138
spec 17262 17617 17263
spec 18139 18101 18140
subst 18123 18125 18016 18136 18141
refl 18119
law 18143
subst 18122 18118 18016 18142 18144
+ 17 10610
+ 10581 25
= 18146 18147
spec 17262 10540 17263
spec 18148 18102 18149
subst 18117 18119 18017 18145 18150
refl 18113
law 18152
subst 18116 18112 18017 18151 18153
+ 17 11299
+ 7562 25
= 18155 18156
spec 17262 64 17263
spec 18157 18103 18158
subst 18111 18113 18018 18154 18159
+ 7564 18095
+ 5 18161
+ 17638 18098
+ 17 18163
= 18164 25
= 18163 1
+ 7564 18094
+ 64 18167
+ 17638 18097
+ 7562 18169
= 18170 11299
= 18169 1
+ 7564 17785
+ 10540 18173
+ 17638 17787
+ 10581 18175
= 18176 10610
= 18175 1
+ 7564 17620
+ 17617 18179
+ 17638 17642
+ 17639 18181
= 18182 17666
spec 17691 17620 17692
refl 18180
law 18185
subst 18183 18179 18101 18184 18186
+ 17638 17666
+ 17639 17689
= 18188 18189
+ 10550 8
+ 10550 1
+ 5 18192
= 18191 18193
all 18194
spec 34 7564 2185
spec 18195 17617 18196
spec 18190 17620 18197
subst 18178 18180 18102 18187 18198
refl 18174
law 18200
subst 18177 18173 18102 18199 18201
+ 17638 10610
+ 10581 17689
= 18203 18204
spec 18195 10540 18196
spec 18205 17785 18206
subst 18172 18174 18103 18202 18207
refl 18168
law 18209
subst 18171 18167 18103 18208 18210
+ 17638 11299
+ 7562 17689
= 18212 18213
spec 18195 64 18196
spec 18214 18094 18215
subst 18166 18168 18104 18211 18216
refl 18162
law 18218
subst 18165 18161 18104 18217 18219
+ 18020 1
+ 17 17689
= 18221 18222
spec 16940 7564 16941
spec 18223 18095 18224
subst 18100 18162 18105 18220 18225
subst 18100 18105 18018 18160 18226
* 51 17676
* 18087 17676
+ 18228 18229
* 51 18020
* 18090 18020
+ 18231 18232
= 18233 1
+ 17676 18229
+ 18020 18232
= 18236 18221
= 18232 1
+ 10540 17620
+ 17971 18239
+ 10581 17642
+ 17973 18241
= 18242 1
+ 17617 18239
+ 64 18244
+ 17639 18241
+ 7562 18246
= 18247 11299
+ 17639 10610
+ 10581 17666
= 18249 18250
+ 17728 1
+ 5 18252
= 17731 18253
all 18254
spec 34 17617 2185
spec 18255 10540 18256
spec 18251 17620 18257
refl 18245
law 18259
subst 18248 18244 18094 18258 18260
spec 17976 18239 17977
subst 18243 18245 18095 18261 18262
* 7595 17676
+ 17981 18264
* 5 18020
* 4759 18020
+ 18266 18267
= 18268 1
+ 17971 18264
+ 17973 18267
= 18271 17974
= 18267 1
* 7595 5
* 7595 7564
+ 18274 18275
* 4759 17
* 4759 17638
+ 18277 18278
= 18279 1
+ 10540 18275
+ 10581 18278
= 18282 10610
= 18278 1
* 112 7564
* 1 18285
* 127 17638
* 5 18287
= 18288 59
= 18287 1
* 586 112
* 3250 127
= 18292 11124
refl 18291
law 18294
subst 18293 586 7564 17992 18295
= 1 18292
* 3250 1
* 127 530
= 18298 18299
spec 11031 17 11032
spec 18300 112 18301
subst 18297 18291 18285 18302 18295
subst 18290 18291 17840 18296 18303
subst 18290 17840 17619 17853 18304
refl 18286
law 18306
subst 18289 18285 17619 18305 18307
* 4759 1
* 5 11046
= 18309 18310
spec 85 112 11080
spec 18311 7564 18312
subst 18284 18286 17620 18308 18313
refl 18281
law 18315
subst 18283 18275 17620 18314 18316
+ 1 18278
= 18279 18318
= 18277 1
* 1 148
* 5 146
= 18322 59
spec 17990 5 17991
refl 18321
law 18325
subst 18323 148 4818 18324 18326
spec 18311 5 18312
subst 18320 18321 10540 18327 18328
refl 18276
law 18330
subst 18319 18274 10540 18329 18331
subst 18280 18281 18239 18317 18332
* 4759 25
+ 18277 18309
= 18334 18335
* 7557 8
* 7557 5
* 7557 1
+ 18338 18339
= 18337 18340
all 18341
spec 74 7595 2185
spec 18342 5 18343
spec 18336 7564 18344
subst 18273 18276 18239 18333 18345
refl 18270
law 18347
subst 18272 18264 18239 18346 18348
+ 1 18267
= 18268 18350
refl 18265
law 18352
subst 18351 17981 17971 17986 18353
subst 18269 18270 18240 18349 18354
* 18090 1
+ 59 18309
= 18356 18357
spec 79 7595 17105
spec 18358 17676 18359
subst 18238 18265 18240 18355 18360
subst 18238 18240 18095 18263 18361
refl 18235
law 18363
subst 18237 18229 18095 18362 18364
+ 1 18232
= 18233 18366
= 18231 1
* 51 7564
+ 312 18369
* 51 17638
+ 4091 18371
= 18372 1
+ 5 18369
+ 17 18371
= 18375 25
spec 56 7564 2185
refl 18374
law 18378
subst 18376 18369 7564 18377 18379
+ 1 18371
= 18372 18381
refl 18370
law 18383
subst 18382 312 5 11366 18384
subst 18373 18374 17676 18380 18385
* 51 25
+ 4091 55
= 18387 18388
spec 11201 5 11202
spec 18389 7564 18390
subst 18368 18370 17676 18386 18391
refl 18230
law 18393
subst 18367 18228 17676 18392 18394
subst 18234 18235 18096 18365 18395
* 18091 1
+ 55 18356
= 18397 18398
spec 9971 18087 9972
spec 18399 17676 18400
subst 18093 18230 18096 18396 18401
subst 18093 18096 18018 18227 18402
* 18088 678
* 18091 17613
= 18405 18397
refl 18404
law 18407
subst 18406 678 17676 17996 18408
* 1 17613
= 17614 18410
= 893 1
+ 18087 51
+ 18090 51
= 18414 1
+ 51 7595
+ 1 18416
+ 5 245
= 18418 9610
spec 34 1 2185
spec 33 51 18420
spec 18419 7595 18421
+ 7595 51
+ 1 18423
+ 4759 51
+ 5 18425
= 18426 8
+ 4759 1
+ 1 4759
= 18428 18429
spec 15 7595 2185
spec 18430 51 18431
refl 18424
law 18433
subst 18427 18423 18416 18432 18434
+ 18090 1
+ 5 18428
= 18436 18437
spec 22 7595 16981
spec 18438 51 18439
subst 18415 18424 18417 18435 18440
subst 18415 18417 18088 18422 18441
s 18087
= 1 18414
+ 18087 0
s 18445
+ 18090 0
s 18447
= 18448 193
add0 18087
law 18450
refl 18446
law 18452
subst 18449 18445 18087 18451 18453
addS 18087 0
law 18455
subst 18415 18446 18443 18454 18456
refl 18413
law 18458
subst 18444 18413 18443 18457 18459
= 893 193
= 796 1
* 17760 1
* 17167 5
= 18464 1
+ 55 530
+ 312 3252
= 18467 1
+ 1 530
+ 5 3252
= 18470 8
spec 17990 1 17991
refl 18469
law 18473
subst 18471 530 7595 18472 18474
+ 1 3252
= 18467 18476
refl 18466
law 18478
subst 18477 55 1 11745 18479
subst 18468 18469 18087 18475 18480
* 17167 1
+ 55 11046
= 18482 18483
spec 9971 112 9972
spec 18484 1 18485
subst 18465 18466 18087 18481 18486
= 796 64
refl 256
law 18489
subst 18488 251 17760 17964 18490
subst 18462 18463 18087 18487 18491
refl 677
law 18493
subst 18461 256 18087 18492 18494
subst 18412 18443 18413 18460 18495
subst 18412 18413 18088 18442 18496
refl 679
law 18498
subst 18411 677 18088 18497 18499
subst 18086 18404 18089 18409 18500
subst 18086 18089 18018 18403 18501
refl 680
law 18503
subst 18085 679 18018 18502 18504
subst 17616 18019 17626 18084 18505
subst 17616 17626 684 18014 18506
gen 18507
gen 18508
gen 18509
gen 18510
mp 689 17612 18511
intro 18512
imp 656 16422
all 18514
imp 18515 89
all 18516
imp 18517 89
imp 204 18518
all 18519
spec 18519 1 2185
spec 92 1 2185
mp 92 18521 18522
intro 18523
imp 255 16422
all 18525
imp 18526 89
all 18527
imp 18528 89
imp 612 18529
imp 18519 18530
all 18531
imp 1240 667
all 18533
imp 18534 89
all 18535
imp 18536 89
imp 97 18537
ind 18519
* 6 112
s 18540
* 18541 1
* 271 0
s 18543
= 18542 18544
imp 18545 89
all 18546
imp 18547 89
imp 1240 18548
all 18549
spec 18535 0 2185
spec 181 1 2185
imp 97 186
imp 498 18553
imp 108 4183
imp 1741 18555
all 18556
spec 125 193 2185
spec 18557 0 18558
spec 18554 1 18559
mp 1240 18560 2185
mp 97 18561 5122
mp 180 18552 18562
intro 18563
dne 18564
intro 18565
gen 18566
mp 18550 18551 18567
intro 18568
intro 18569
mp 18538 18539 18570
spec 15668 5 15669
mp 102 18572 15671
mp 612 18573 2185
mp 204 2185 18574
* 15193 17
s 18576
= 16432 18577
imp 18578 89
all 18579
imp 18580 89
imp 6964 18581
all 18582
imp 18583 89
all 18584
imp 18585 89
* 617 5
= 18587 16619
imp 18588 89
all 18589
imp 18590 89
imp 18591 89
all 18592
* 746 5
= 18594 16630
imp 18595 89
all 18596
imp 18597 89
imp 18598 89
all 18599
imp 18600 89
imp 6923 18601
imp 6756 18602
imp 15191 18603
imp 15184 18604
imp 14790 15241
imp 521 18606
all 18607
* 912 5
s 16655
= 18609 18610
imp 18611 89
all 18612
imp 18613 89
imp 18614 89
all 18615
imp 18616 89
imp 612 18617
imp 2171 18618
imp 18608 18619
imp 15237 18620
all 18621
= 245 396
imp 18623 89
all 18624
imp 18625 89
= 59 357
imp 18627 89
all 18628
imp 18629 89
imp 601 18630
imp 521 18631
all 18632
* 944 5
* 14514 1
s 18635
= 18634 18636
imp 18637 89
all 18638
imp 18639 89
imp 18640 89
all 18641
imp 18642 89
imp 612 18643
imp 234 18644
imp 18633 18645
imp 18626 18646
all 18647
all 18648
spec 633 112 2185
spec 18649 17 18650
spec 18622 17 18651
spec 18605 5 18652
mp 597 18653 2185
mp 608 18654 2185
spec 92 17 2185
mp 6700 18655 18656
mp 965 18657 2185
= 7 355
imp 18659 89
all 18660
imp 18661 89
* 16760 17
s 18663
= 16792 18664
imp 18665 89
all 18666
imp 18667 89
imp 18662 18668
all 18669
imp 18670 89
all 18671
imp 18672 89
= 7 434
imp 18674 89
all 18675
imp 18676 89
* 15454 1
* 15482 17
s 18679
= 18678 18680
imp 18681 89
all 18682
imp 18683 89
imp 18677 18684
all 18685
imp 18686 89
all 18687
imp 18688 89
* 127 18664
+ 18690 17
* 16760 18691
s 18692
= 16792 18693
imp 18694 89
all 18695
imp 18696 89
imp 18662 18697
all 18698
* 17 16619
+ 18700 1
spec 18687 18701 2185
* 944 1
= 18703 5
imp 18704 89
all 18705
imp 18706 89
s 16865
* 16481 18708
* 112 18708
+ 18710 5
* 15193 18711
s 18712
= 1 18693
* 16760 1
s 18715
* 127 18716
+ 18717 1
* 16760 18718
s 18719
* 16762 18716
= 18720 18721
* 15482 1
s 18723
* 5 18724
+ 18725 1
* 15482 18726
s 18727
* 15482 5
s 18729
* 18730 18724
= 18728 18731
all 18732
spec 644 15193 2185
spec 18733 112 18734
spec 18722 5 18735
refl 18713
law 18737
subst 18714 18713 18709 18736 18738
imp 5507 89
* 16762 18664
= 16792 18741
imp 18742 89
all 18743
imp 18744 89
* 15482 308
s 18746
= 18703 18747
imp 18748 89
all 18749
imp 18750 89
* 18747 5
= 18703 18752
imp 18753 89
all 18754
imp 18755 89
imp 18751 18756
= 16712 17
imp 18758 89
all 18759
imp 18760 89
= 16712 69
imp 18762 89
all 18763
imp 18764 89
imp 18761 18765
all 18766
* 193 433
s 18768
spec 541 18769 2185
spec 18767 16481 18770
spec 18757 18708 18771
= 7 308
imp 18773 89
all 18774
imp 18775 89
= 18678 18747
imp 18777 89
all 18778
imp 18779 89
imp 16789 18780
spec 18781 1 2185
spec 209 127 16369
spec 544 1 2185
spec 543 127 18784
mp 18662 18785 2185
mp 6058 18783 18786
mp 18740 18787 2185
mp 18776 18782 18788
mp 16796 18772 18789
mp 18745 2185 18790
intro 18791
* 15482 112
s 18793
* 18747 18794
= 18678 18795
imp 18796 89
all 18797
imp 18798 89
subst 5158 1 127 2185 5160
* 434 357
s 18801
* 18802 1
= 18803 5
imp 18804 89
all 18805
imp 18806 89
* 18708 16481
= 1 18741
* 16762 1
* 1 16762
= 18810 18811
spec 66 16481 2185
spec 18812 18708 18813
refl 18709
law 18815
subst 18809 18709 18808 18814 18816
* 14484 1
= 18818 18664
imp 18819 89
all 18820
imp 18821 89
= 18803 18794
imp 18823 89
all 18824
imp 18825 89
* 18794 5
= 18803 18827
imp 18828 89
all 18829
imp 18830 89
imp 18826 18831
* 397 386
s 18833
* 18834 1
= 18835 17
imp 18836 89
all 18837
imp 18838 89
= 18835 69
imp 18840 89
all 18841
imp 18842 89
imp 18839 18843
all 18844
spec 541 14455 2185
spec 18845 18708 18846
spec 18832 16481 18847
* 14455 17
= 18849 18708
spec 18820 17 2185
mp 18850 18851 2185
intro 18852
mp 18822 18848 18853
subst 18807 18808 18709 18817 18854
subst 18799 127 1 18800 18855
mp 18745 2185 18856
intro 18857
mp 18740 18792 18858
intro 18859
dne 18860
subst 18707 18709 18713 18739 18861
intro 18862
gen 18863
mp 18699 18702 18864
intro 18865
mp 18689 2185 18866
intro 18867
gen 18868
mp 18590 2185 18869
intro 18870
dne 18871
mp 18673 2185 18872
intro 18873
gen 18874
mp 18593 18658 18875
intro 18876
dne 18877
mp 18586 2185 18878
intro 18879
gen 18880
mp 18517 18575 18881
intro 18882
dne 18883
intro 18884
intro 18885
gen 18886
mp 18532 18571 18887
mp 18520 18524 18888
intro 18889
intro 18890
gen 18891
gen 18892
mp 676 18513 18893
intro 18894
s 148
* 17 18896
+ 18897 5
* 112 18898
s 18899
= 18900 1
* 17 17
* 5 18902
* 1 18903
+ 3668 7562
+ 18904 18905
+ 51 18906
s 586
* 18908 18896
= 1 18909
= 18909 1
+ 51 7562
+ 51 3668
* 18912 18913
+ 51 7564
+ 51 4818
* 18915 18916
= 18917 1
+ 18904 7562
+ 18913 18919
* 5 17619
+ 18921 7564
+ 18916 18922
= 18923 1
+ 3668 18919
+ 51 18925
+ 4818 18922
+ 51 18927
= 18928 245
+ 18921 1
+ 4818 18930
+ 4818 1
+ 18921 18932
= 18931 18933
+ 3915 8
+ 3915 1
+ 5 18936
= 18935 18937
all 18938
spec 34 3668 2185
spec 18939 18904 18940
spec 18934 7562 18941
refl 18926
law 18943
subst 18929 18925 18906 18942 18944
+ 18916 1
+ 51 18932
= 18946 18947
spec 9612 3668 9613
spec 18948 18919 18949
subst 18924 18926 18907 18945 18950
* 51 18913
* 7562 18913
+ 18952 18953
* 51 18916
* 7564 18916
+ 18955 18956
= 18957 1
+ 18913 18953
+ 18916 18956
= 18960 18946
= 18956 1
+ 7562 18904
+ 7564 1
+ 1 7564
= 18964 18965
spec 15 7562 2185
spec 18966 18904 18967
* 7562 3668
+ 17910 18969
* 7564 51
* 7564 4818
+ 18971 18972
= 18973 1
+ 7562 18969
+ 7564 18972
= 18976 18964
= 18972 1
* 1 18902
* 5 18979
* 5 17618
* 17 18981
= 18982 1
* 64 18902
spec 11267 18902 11268
* 59 18902
* 69 17618
* 1 17618
= 18987 18988
refl 18986
law 18990
subst 18989 59 64 11311 18991
= 1 18987
spec 84 18902 11316
subst 18993 18986 18980 18994 18991
subst 18983 18986 18984 18992 18995
subst 18983 18984 18904 18985 18996
* 17 3668
* 5 18998
* 112 4818
* 17 19000
= 19001 70
= 19000 1
* 3668 17
* 4818 1
* 5 530
= 19005 19006
spec 85 17 11080
spec 19007 17 19008
* 70 17
* 148 112
= 19011 7595
spec 7618 1 7619
refl 19010
law 19014
subst 19012 70 3668 19013 19015
= 1 19011
spec 17850 1 17851
spec 7586 17 19018
subst 19017 19010 18998 19019 19015
subst 19003 19010 19004 19016 19020
subst 19003 19004 18979 19009 19021
refl 18999
law 19023
subst 19002 18998 18979 19022 19024
spec 7629 3668 7630
subst 18978 18999 18980 19025 19026
subst 18978 18980 18904 18997 19027
refl 18975
law 19029
subst 18977 18969 18904 19028 19030
+ 1 18972
= 18973 19032
spec 53 7562 2185
refl 18970
law 19035
subst 19033 17910 7562 19034 19036
subst 18974 18975 18963 19031 19037
* 7564 245
+ 18971 7627
= 19039 19040
* 17638 8
* 17638 5
+ 19043 17845
= 19042 19044
all 19045
spec 74 7562 2185
spec 19046 51 19047
spec 19041 3668 19048
subst 18962 18970 18963 19038 19049
subst 18962 18963 18919 18968 19050
refl 18959
law 19052
subst 18961 18953 18919 19051 19053
+ 1 18956
= 18957 19055
= 18955 1
* 51 3668
+ 4788 19058
* 51 4818
+ 4788 19060
= 19061 1
+ 51 19058
+ 51 19060
= 19064 245
spec 56 3668 2185
refl 19063
law 19067
subst 19065 19058 3668 19066 19068
+ 1 19060
= 19061 19070
refl 19059
law 19072
subst 19071 4788 51 4871 19073
subst 19062 19063 18913 19069 19074
* 51 245
+ 4788 55
= 19076 19077
spec 11201 51 11202
spec 19078 3668 19079
subst 19057 19059 18913 19075 19080
refl 18954
law 19082
subst 19056 18952 18913 19081 19083
subst 18958 18959 18920 19054 19084
* 18915 1
+ 55 7627
= 19086 19087
spec 9971 7562 9972
spec 19088 18913 19089
subst 18918 18954 18920 19085 19090
subst 18918 18920 18907 18951 19091
* 18912 635
* 18915 18896
= 19094 19086
= 18896 1
+ 3668 51
+ 1 4818
= 18932 19098
spec 15 3668 2185
spec 19099 51 19100
s 3668
+ 4818 51
= 1 19103
= 19103 1
+ 3668 0
s 19106
+ 4818 0
s 19108
= 19109 193
add0 3668
law 19111
refl 19107
law 19113
subst 19110 19106 3668 19112 19114
addS 3668 0
law 19116
subst 19105 19107 19102 19115 19117
refl 19097
law 19119
subst 19104 19097 19102 19118 19120
= 18896 193
refl 635
law 19123
subst 19122 70 3668 19013 19124
subst 19096 19102 19097 19121 19125
subst 19096 19097 18913 19101 19126
refl 19093
law 19128
subst 19095 635 18913 19127 19129
* 1 18896
= 18909 19131
= 18908 1
+ 7562 51
spec 18966 51 18967
s 7562
+ 7564 51
= 1 19137
= 19137 1
+ 7562 0
s 19140
+ 7564 0
s 19142
= 19143 193
add0 7562
law 19145
refl 19141
law 19147
subst 19144 19140 7562 19146 19148
addS 7562 0
law 19150
subst 19139 19141 19136 19149 19151
refl 19134
law 19153
subst 19138 19134 19136 19152 19154
= 18908 193
refl 640
law 19157
subst 19156 69 7562 7620 19158
subst 19133 19136 19134 19155 19159
subst 19133 19134 18912 19135 19160
refl 641
law 19162
subst 19132 640 18912 19161 19163
subst 18911 19093 18914 19130 19164
subst 18911 18914 18907 19092 19165
subst 18910 641 18907 19166 19163
+ 18906 51
+ 4818 7564
+ 18921 19169
+ 19170 51
= 19171 1
+ 51 18905
+ 18904 19173
+ 18921 245
+ 51 18930
= 19175 19176
* 17 17641
+ 19178 8
+ 19178 1
+ 5 19180
= 19179 19181
all 19182
spec 34 18904 2185
spec 19183 51 19184
spec 19177 18905 19185
+ 18905 51
+ 18904 19187
+ 19169 51
+ 18921 19189
= 19190 18930
= 19189 1
+ 3668 18912
+ 4818 245
= 19194 18947
spec 18939 51 18940
spec 19195 7562 19196
+ 3668 19134
+ 4818 19137
= 19199 18932
refl 19198
law 19201
subst 19200 19134 18912 19135 19202
+ 19169 1
+ 4818 18964
= 19204 19205
+ 3915 5
+ 19207 1
= 19208 18935
all 19209
spec 23 3668 2185
spec 19210 7562 19211
spec 19206 51 19212
subst 19192 19198 19193 19203 19213
subst 19192 19193 19173 19197 19214
refl 19188
law 19216
subst 19191 19187 19173 19215 19217
+ 19170 1
+ 18921 19204
= 19219 19220
+ 19178 5
+ 19222 1
= 19223 19179
all 19224
spec 23 18904 2185
spec 19225 18905 19226
spec 19221 51 19227
subst 19172 19188 19174 19218 19228
subst 19172 19174 18907 19186 19229
s 18906
= 1 19171
+ 18906 0
s 19233
+ 19170 0
s 19235
= 19236 193
add0 18906
law 19238
refl 19234
law 19240
subst 19237 19233 18906 19239 19241
addS 18906 0
law 19243
subst 19172 19234 19231 19242 19244
refl 19168
law 19246
subst 19232 19168 19231 19245 19247
= 18900 193
= 18899 1
* 1 7562
+ 19251 5
+ 1 19252
* 17 19253
* 5 7564
+ 19255 17
+ 5 19256
* 112 19257
= 19258 1
* 17 19252
+ 70 19260
* 112 19256
+ 148 19262
= 19263 1
+ 3668 19260
+ 4818 19262
= 19266 18932
= 19262 1
* 17 19251
+ 19269 69
* 112 19255
+ 19271 586
= 19272 1
+ 18904 69
+ 18921 586
= 19275 18930
refl 19274
law 19277
subst 19276 69 7562 7620 19278
+ 1 586
= 19272 19280
= 19271 1
* 17 7562
* 1 19283
* 5 18285
= 19285 59
= 18285 1
* 7562 17
spec 7629 17 7630
* 69 17
= 18291 7595
refl 19290
law 19292
subst 19291 69 7562 7620 19293
= 1 18291
* 112 70
= 3392 19296
spec 17850 5 17851
spec 19297 17 19298
subst 19295 19290 19283 19299 19293
subst 19287 19290 19288 19294 19300
subst 19287 19288 18903 19289 19301
refl 19284
law 19303
subst 19286 19283 18903 19302 19304
* 3668 7562
spec 19007 7562 19008
* 70 7562
* 148 7564
= 19309 17617
refl 19308
law 19311
subst 19310 70 3668 19013 19312
= 1 19309
spec 7586 7562 19018
subst 19314 19308 19269 19315 19312
subst 19282 19308 19306 19313 19316
subst 19282 19306 19284 19307 19317
subst 19282 19284 18904 19305 19318
refl 19270
law 19320
subst 19281 19269 18904 19319 19321
subst 19273 19274 18919 19279 19322
+ 19255 1
* 112 19324
+ 19271 530
= 19325 19326
spec 17818 19251 17819
spec 19327 5 19328
subst 19268 19270 18919 19323 19329
refl 19265
law 19331
subst 19267 19260 18919 19330 19332
+ 1 19262
= 19263 19334
refl 19261
law 19336
subst 19335 70 3668 19013 19337
subst 19264 19265 18925 19333 19338
spec 17818 1 17819
spec 11726 19252 19340
subst 19259 19261 18925 19339 19341
subst 19259 18925 18906 18942 19342
= 18899 530
= 18898 1
+ 19252 1
+ 19256 5
= 19347 1
+ 19251 13
+ 19255 8
+ 5 19324
= 19350 19351
* 17 17638
+ 19353 8
+ 19353 1
+ 5 19355
= 19354 19356
all 19357
spec 34 19251 2185
spec 19358 1 19359
spec 19352 5 19360
+ 19251 8
+ 19255 18
= 19363 19324
refl 19362
law 19365
subst 19364 8 13 17220 19366
+ 19256 1
+ 19255 25
= 19368 19369
+ 19353 5
+ 19371 1
= 19372 19354
all 19373
spec 23 19251 2185
spec 19374 5 19375
spec 19370 1 19376
subst 19348 19362 19349 19367 19377
subst 19348 19349 19253 19361 19378
= 18898 13
= 18897 1
* 5 18913
* 17 18916
= 19383 1
+ 5 19251
spec 16395 19251 16396
* 5 3668
+ 7419 19387
* 17 4818
+ 17034 19389
= 19390 1
+ 5 19387
+ 17 19389
= 19393 25
= 19389 1
* 64 17
spec 11267 17 11268
* 59 17
* 69 112
= 19399 7595
refl 19398
law 19401
subst 19400 59 64 11311 19402
= 1 19399
spec 84 17 11316
subst 19404 19398 19387 19405 19402
subst 19395 19398 19396 19403 19406
subst 19395 19396 19251 19397 19407
refl 19392
law 19409
subst 19394 19387 19251 19408 19410
+ 1 19389
= 19390 19412
refl 19388
law 19414
subst 19413 7419 5 17052 19415
subst 19391 19392 19385 19411 19416
spec 17059 3668 17060
subst 19384 19388 19385 19417 19418
subst 19384 19385 19252 19386 19419
= 18897 70
refl 636
law 19422
subst 19421 635 18913 19127 19423
subst 19381 19382 19252 19420 19424
refl 637
law 19426
subst 19380 636 19252 19425 19427
subst 19345 19346 19253 19379 19428
refl 638
law 19430
subst 19344 637 19253 19429 19431
subst 19250 19254 18906 19343 19432
refl 639
law 19434
subst 19249 638 18906 19433 19435
subst 18901 19231 19168 19248 19436
subst 18901 19168 18907 19230 19437
subst 18901 18907 641 19167 19438
gen 19439
gen 19440
gen 19441
mp 645 18895 19442
intro 19443
* 2371 5
* 14455 1
s 19446
= 19445 19447
imp 19448 89
all 19449
imp 19450 89
imp 19451 89
all 19452
imp 19453 89
= 58 308
imp 19455 89
all 19456
spec 15190 193 2185
spec 249 1 2185
mp 249 19458 19459
imp 863 186
imp 15087 19461
spec 18557 17 18558
spec 19462 112 19463
+ 193 5
= 19465 17
spec 654 5 2185
+ 6 17
= 19468 1
+ 51 13
+ 168 5
= 1 19471
= 19471 1
+ 51 17
+ 19474 5
= 19475 1
+ 51 18
= 19477 245
refl 9610
law 19479
subst 19478 8 13 17220 19480
+ 19474 1
+ 51 25
= 19482 19483
spec 9612 5 9613
spec 19484 1 19485
subst 19476 9610 19470 19481 19486
= 19471 13
= 168 1
+ 5 51
spec 16395 51 16396
+ 17 51
= 1 19492
= 19492 1
s 7164
s 7166
= 19496 193
refl 19495
law 19498
subst 19497 7164 5 7414 19499
addS 5 0
law 19501
subst 19494 19495 6 19500 19502
refl 19490
law 19504
subst 19493 19490 6 19503 19505
subst 19489 19490 9608 19491 19506
refl 7
law 19508
subst 19488 6 9608 19507 19509
subst 19473 9609 19470 19487 19510
subst 19472 7 19470 19511 19509
+ 245 5
spec 9612 1 9613
spec 9611 5 19514
= 19468 42
= 6 1
spec 15 1 2185
spec 14 51 19518
= 1 19490
= 19490 1
s 4880
= 19495 193
add0 1
law 19524
refl 19522
law 19526
subst 19523 4880 1 19525 19527
addS 1 0
law 19529
subst 19521 19522 193 19528 19530
refl 4898
law 19532
subst 19520 4898 193 19531 19533
subst 19517 4898 245 19519 19534
refl 19465
law 19536
subst 19516 193 245 19535 19537
subst 19469 19513 19470 19515 19538
subst 19469 19470 7 19512 19539
subst 19469 7 17 2185 19540
mp 19466 19467 19541
intro 19542
mp 656 19464 19543
mp 1780 19544 2185
mp 6923 19460 19545
* 15336 5
s 18818
= 19547 19548
imp 19549 89
all 19550
imp 19551 89
imp 19552 89
all 19553
imp 19554 89
* 2371 1
* 2370 2370
* 2370 19557
s 19558
= 19556 19559
imp 19560 89
all 19561
= 245 2370
imp 19563 89
all 19564
imp 19565 89
spec 584 613 2185
spec 8600 308 8601
mp 8590 19568 8603
mp 15237 19569 2185
mp 19566 19567 19570
* 3425 5
s 18803
= 19572 19573
imp 19574 89
all 19575
imp 19576 89
imp 19577 89
all 19578
imp 19579 89
* 394 17
* 394 15335
* 19581 19582
+ 19583 5
* 15336 19584
= 19585 19548
imp 19586 89
all 19587
imp 19588 89
* 251 2370
* 12651 19590
+ 19591 1
spec 19578 19592 2185
* 2371 19592
* 14455 19591
s 19595
= 19594 19596
spec 19587 19591 2185
= 19585 1
* 2371 19591
+ 19600 19556
* 15336 19583
+ 19602 19547
= 19603 1
+ 19600 19559
* 15335 15335
* 15335 19606
s 19607
+ 19602 19608
= 19609 1
* 745 19591
s 19611
+ 19600 19612
* 14393 19583
s 19614
+ 19602 19615
= 19616 1
+ 2371 745
* 19618 19591
s 19619
+ 15336 14393
* 19621 19583
s 19622
* 1 19583
s 19624
= 19623 19625
= 1 14484
= 14484 1
+ 251 168
* 19629 433
s 19630
+ 394 251
* 19632 396
s 19633
= 19634 1
+ 2370 745
s 19636
= 1 19621
+ 15336 1
+ 15335 1
s 19640
= 19639 19641
spec 11 2370 2185
spec 19642 745 19643
refl 19618
law 19645
subst 19638 19618 19637 19644 19646
= 19634 193
* 19632 1
+ 799 256
= 19649 19650
+ 355 5
* 19652 1
+ 8731 59
= 19653 19654
all 19655
spec 80 251 2185
spec 19656 168 19657
spec 19651 433 19658
refl 19631
law 19660
subst 19648 19630 19636 19659 19661
subst 19635 19637 19618 19647 19662
s 8420
= 14484 19664
s 1465
= 1 19632
addS 251 17
law 19668
refl 19629
law 19670
subst 19667 19629 19666 19669 19671
= 355 193
+ 394 112
= 1 19674
refl 1465
law 19676
subst 19675 1465 127 2185 19677
refl 394
law 19679
subst 19673 127 1465 19678 19680
subst 17188 19666 19629 19672 19681
refl 14455
law 19683
subst 19665 394 19629 19682 19684
subst 19628 19631 19618 19663 19685
subst 19627 14455 19618 19686 19684
refl 19620
law 19688
subst 19626 19618 14455 19687 19689
+ 19600 19611
s 19691
+ 19602 19614
s 19693
= 19694 193
= 1 19622
* 19621 1
* 15336 1
* 14393 1
+ 19698 19699
= 19697 19700
+ 3425 5
* 19702 1
* 3425 1
+ 19704 59
= 19703 19705
all 19706
spec 80 2371 2185
spec 19707 745 19708
spec 19701 19591 19709
refl 19619
law 19711
subst 19696 19619 19691 19710 19712
refl 19692
law 19714
subst 19695 19691 19619 19713 19715
addS 19600 19611
law 19717
subst 19617 19692 19620 19716 19718
subst 19617 19620 19596 19690 19719
+ 19602 193
= 19609 19721
= 1 19614
= 19614 1
* 168 12651
* 433 19590
* 19725 19726
* 396 19582
* 1 19728
= 19729 19607
* 251 19581
= 1 19731
= 19731 1
* 251 332
* 394 14136
= 19735 799
refl 19734
law 19737
subst 19736 332 433 2185 19738
+ 19255 4818
+ 7562 19740
+ 5 19741
= 1 19735
= 19735 1
+ 5 7562
* 17760 19745
* 17167 17621
= 19747 1
+ 19745 19740
+ 17621 1
+ 17 18964
= 19750 19751
spec 16940 7562 16941
spec 19752 19740 19753
* 51 19745
* 112 19745
+ 19755 19756
* 51 17621
* 127 17621
+ 19758 19759
= 19760 1
+ 19745 19756
+ 17621 19759
= 19763 19750
= 19759 1
+ 4818 19255
+ 1 3915
= 18936 19767
spec 15 4818 2185
spec 19768 19255 19769
* 112 7562
+ 148 19771
* 127 7564
+ 146 19773
= 19774 1
+ 4818 19771
+ 3915 19773
= 19777 18936
= 19773 1
* 5 586
* 17 3250
= 19781 70
refl 19780
law 19783
subst 19782 586 7564 17992 19784
* 4818 17
* 3915 1
* 17 11046
= 19787 19788
spec 7587 112 7588
spec 19789 17 19790
* 148 17
* 146 112
= 19793 7595
refl 19792
law 19795
subst 19794 148 4818 18324 19796
= 1 19793
* 146 1
* 127 70
= 19799 19800
spec 11031 5 11032
spec 19801 17 19802
subst 19798 19792 19771 19803 19796
subst 19779 19792 19786 19797 19804
subst 19779 19786 19780 19791 19805
subst 19779 19780 19255 19785 19806
refl 19776
law 19808
subst 19778 19771 19255 19807 19809
+ 1 19773
= 19774 19811
refl 19772
law 19813
subst 19812 148 4818 18324 19814
subst 19775 19776 19766 19810 19815
* 127 25
+ 146 11046
= 19817 19818
* 308 8
+ 7591 11083
= 19820 19821
all 19822
spec 74 112 2185
spec 19823 5 19824
spec 19819 7562 19825
subst 19765 19772 19766 19816 19826
subst 19765 19766 19740 19770 19827
refl 19762
law 19829
subst 19764 19756 19740 19828 19830
+ 1 19759
= 19760 19832
= 19758 1
* 51 7562
+ 312 19835
+ 4091 18369
= 19837 1
+ 5 19835
+ 17 18369
= 19840 25
spec 56 7562 2185
refl 19839
law 19843
subst 19841 19835 7562 19842 19844
+ 1 18369
= 19837 19846
refl 19836
law 19848
subst 19847 312 5 11366 19849
subst 19838 19839 19745 19845 19850
spec 18389 7562 18390
subst 19834 19836 19745 19851 19852
refl 19757
law 19854
subst 19833 19755 19745 19853 19855
subst 19761 19762 19749 19831 19856
spec 18484 19745 18485
subst 19748 19757 19749 19857 19858
subst 19748 19749 19742 19754 19859
* 17760 332
* 17167 14136
= 19862 18482
= 14136 1
* 19474 5
* 17760 17
= 19866 1
+ 312 69
+ 4091 586
= 19869 1
+ 5 69
+ 17 586
= 19872 25
refl 19871
law 19874
subst 19873 69 7562 7620 19875
= 19869 19280
refl 19868
law 19878
subst 19877 312 5 11366 19879
subst 19870 19871 19745 19876 19880
= 18463 18466
spec 9971 17 9972
spec 19882 5 19883
subst 19867 19868 19745 19881 19884
= 14136 3668
= 251 1
spec 14902 51 14903
= 1 17947
= 17947 1
= 17951 193
add0 17
law 19892
refl 19496
law 19894
subst 19891 7166 17 19893 19895
addS 17 0
law 19897
subst 19890 19496 168 19896 19898
refl 19492
law 19900
subst 19889 19492 168 19899 19901
subst 19887 19492 19474 19888 19902
refl 332
law 19904
subst 19886 168 19474 19903 19905
subst 19864 19865 19745 19885 19906
refl 19861
law 19908
subst 19863 332 19745 19907 19909
* 1 14136
= 19735 19911
subst 19912 251 17760 17964 19738
subst 19744 19861 19746 19910 19913
subst 19744 19746 19742 19860 19914
subst 19743 19734 19742 19915 19738
+ 5 4818
* 19474 19917
+ 17 3915
* 17760 19919
= 19920 1
+ 7562 19255
+ 19917 19922
+ 7564 19353
+ 19919 19924
= 19925 1
+ 4818 19922
+ 5 19927
+ 3915 19924
+ 17 19929
= 19930 25
= 19929 1
+ 7562 19766
+ 3915 19353
+ 7564 19934
= 19935 18964
refl 19933
law 19937
subst 19936 19766 19740 19770 19938
+ 3915 18964
+ 7564 18936
= 19940 19941
+ 2117 8
+ 2117 1
+ 5 19944
= 19943 19945
all 19946
spec 34 4818 2185
spec 19947 7562 19948
spec 19942 19255 19949
subst 19932 19933 19741 19939 19950
refl 19928
law 19952
subst 19931 19927 19741 19951 19953
+ 19919 1
+ 17 18936
= 19955 19956
spec 16940 4818 16941
spec 19957 19922 19958
subst 19926 19928 19742 19954 19959
* 51 19917
* 17 19917
+ 19961 19962
* 51 19919
* 112 19919
+ 19964 19965
= 19966 1
+ 19917 19962
+ 19919 19965
= 19969 19955
= 19965 1
+ 69 19389
* 112 3915
+ 586 19973
= 19974 1
+ 7562 19389
+ 7564 19973
= 19977 18964
= 19973 1
* 7562 112
spec 7629 112 7630
* 586 127
= 19982 11124
refl 19399
law 19984
subst 19983 69 7562 7620 19985
= 1 19982
spec 19297 112 19298
subst 19987 19399 19389 19988 19985
subst 19979 19399 19980 19986 19989
subst 19979 19980 19255 19981 19990
refl 19976
law 19992
subst 19978 19389 19255 19991 19993
+ 1 19973
= 19974 19995
refl 19972
law 19997
subst 19996 69 7562 7620 19998
subst 19975 19976 19922 19994 19999
* 112 25
+ 586 530
= 20001 20002
spec 17818 5 17819
spec 20003 4818 20004
subst 19971 19972 19922 20000 20005
refl 19968
law 20007
subst 19970 19962 19922 20006 20008
+ 1 19965
= 19966 20010
= 19964 1
+ 312 19060
* 51 3915
+ 4091 20014
= 20015 1
+ 5 19060
+ 17 20014
= 20018 25
spec 56 4818 2185
refl 20017
law 20021
subst 20019 19060 4818 20020 20022
+ 1 20014
= 20015 20024
refl 20013
law 20026
subst 20025 312 5 11366 20027
subst 20016 20017 19917 20023 20028
spec 18389 4818 18390
subst 20012 20013 19917 20029 20030
refl 19963
law 20032
subst 20011 19961 19917 20031 20033
subst 19967 19968 19923 20009 20034
spec 19882 19917 19883
subst 19921 19963 19923 20035 20036
subst 19921 19923 19742 19960 20037
* 19474 12651
* 17760 19581
= 20040 18463
= 19581 1
* 17760 5
* 17167 17
= 20044 1
+ 312 148
+ 4091 146
= 20047 1
+ 5 148
+ 17 146
= 20050 25
refl 20049
law 20052
subst 20051 148 4818 18324 20053
+ 1 146
= 20047 20055
refl 20046
law 20057
subst 20056 312 5 11366 20058
subst 20048 20049 19917 20054 20059
spec 18484 5 18485
subst 20045 20046 19917 20060 20061
= 19581 3668
refl 12651
law 20064
subst 20063 251 17760 17964 20065
subst 20042 20043 19917 20062 20066
refl 20039
law 20068
subst 20041 12651 19917 20067 20069
* 1 19581
= 19731 20071
refl 19725
law 20073
subst 20072 168 19474 19903 20074
subst 19733 20039 19918 20070 20075
subst 19733 19918 19742 20038 20076
subst 19733 19742 19734 19916 20077
subst 19733 19734 2370 19739 20078
subst 19732 19725 2370 20079 20074
* 15335 1
= 20081 19607
= 1 19728
= 19728 1
* 433 251
* 20085 2370
* 396 394
* 20087 15335
* 1 15335
= 20088 20089
spec 8434 251 8435
refl 20086
law 20092
subst 20090 20085 2370 20091 20093
= 1 20088
* 20087 1
* 396 799
= 20096 20097
spec 8464 251 8465
spec 20098 2370 20099
subst 20095 20086 19726 20100 20093
subst 20084 20086 19557 20094 20101
refl 19726
law 20103
subst 20083 19726 19557 20102 20104
refl 19558
law 20106
subst 20082 19557 19726 20105 20107
subst 19730 2370 19725 20080 20108
* 19581 1
* 14393 20110
* 19731 7544
= 20111 20112
* 14439 59
* 796 11580
= 20114 20115
all 20116
* 9885 59
* 1386 70
= 20118 20119
all 20120
all 20121
spec 592 168 2185
spec 20122 433 20123
spec 20117 12651 20124
spec 20113 19590 20125
subst 19724 19727 19558 20109 20126
refl 19611
law 20128
subst 19723 19611 19558 20127 20129
refl 19605
law 20131
subst 19722 19558 19611 20130 20132
subst 19610 19613 19596 19720 20133
+ 19602 1
= 19603 20135
refl 19601
law 20137
subst 20136 19556 19559 2185 20138
subst 19604 19605 19596 20134 20139
+ 19583 1
* 15336 20141
+ 19602 19698
= 20142 20143
* 3425 8
+ 19572 19704
= 20145 20146
all 20147
spec 74 2371 2185
spec 20148 19591 20149
spec 20144 1 20150
subst 19599 19601 19596 20140 20151
mp 19597 19598 20152
intro 20153
mp 19589 19593 20154
intro 20155
mp 19580 2185 20156
intro 20157
gen 20158
mp 19562 19571 20159
intro 20160
dne 20161
mp 19555 2185 20162
intro 20163
gen 20164
mp 19457 19546 20165
intro 20166
dne 20167
mp 19454 2185 20168
intro 20169
gen 20170
mp 611 2185 20171
intro 20172
dne 20173
intro 20174
intro 20175
intro 20176
intro 20177
gen 20178
gen 20179
gen 20180
gen 20181
mp 634 19444 20182
intro 20183
* 3250 69
= 20185 1
* 112 83
* 112 69
* 127 20188
= 20189 1
* 112 11266
* 146 148
= 1 20192
spec 19801 70 19802
refl 588
law 20195
subst 20193 588 20191 20194 20196
= 20189 11046
= 20188 1
* 17 148
= 1 20200
= 20200 1
= 20200 70
refl 11266
law 20204
subst 20203 70 3668 19013 20205
subst 20202 19387 19251 19408 20206
subst 20201 11266 19251 20207 20205
* 17 64
= 19771 1
* 1 69
= 19780 59
refl 20211
law 20213
subst 20212 69 7562 7620 20214
* 3668 5
spec 19007 5 19008
* 70 5
= 19792 3668
refl 20218
law 20220
subst 20219 70 3668 19013 20221
= 1 19792
spec 7586 5 19018
subst 20223 20218 20209 20224 20221
subst 20210 20218 20216 20222 20225
subst 20210 20216 20211 20217 20226
subst 20210 20211 19251 20215 20227
= 20188 530
refl 83
law 20230
subst 20229 59 64 11311 20231
subst 20199 20209 19251 20228 20232
subst 20199 19251 11266 20208 20233
refl 20187
law 20235
subst 20198 83 11266 20234 20236
subst 20190 20191 588 20197 20237
spec 18300 59 18301
subst 20186 20187 588 20238 20239
gen 20240
gen 20241
gen 20242
gen 20243
mp 593 20184 20244
intro 20245
spec 575 1 2185
mp 521 20247 2185
* 17 18902
s 20249
= 1413 20250
imp 20251 89
all 20252
imp 20253 89
s 59
* 6 20255
= 20256 579
spec 20252 20255 2185
s 64
* 193 20259
* 1 1
* 1 20261
s 20262
= 20260 20263
subst 4436 5 193 2185 4438
* 6 5
s 20266
* 4420 20267
= 20268 1
+ 20261 20262
+ 20261 20270
+ 20261 20271
+ 1 20272
+ 1 20273
+ 1 20274
+ 51 20275
+ 51 20276
* 193 193
* 193 20278
s 20279
* 6 6
* 6 20281
s 20282
= 1 20283
= 20283 1
+ 20276 51
+ 577 578
+ 577 20287
+ 577 20288
+ 5 20289
+ 5 20290
+ 5 20291
+ 51 20292
+ 20293 51
= 20294 1
+ 20275 51
+ 51 20296
+ 20292 51
+ 51 20298
= 20299 245
= 20298 1
+ 51 20274
+ 1 20302
spec 18419 20274 18421
+ 20274 51
+ 1 20305
+ 20291 51
+ 5 20307
= 20308 8
= 20307 1
+ 51 20273
+ 1 20311
spec 18419 20273 18421
+ 20273 51
+ 1 20314
+ 20290 51
+ 5 20316
= 20317 8
= 20316 1
+ 51 20272
+ 1 20320
spec 18419 20272 18421
+ 20272 51
+ 1 20323
+ 20289 51
+ 5 20325
= 20326 8
= 20325 1
+ 51 20271
+ 20261 20329
+ 577 245
+ 577 1
+ 51 20332
= 20331 20333
+ 18902 8
+ 18902 1
+ 5 20336
= 20335 20337
all 20338
spec 34 20261 2185
spec 20339 51 20340
spec 20334 20271 20341
+ 20271 51
+ 20261 20343
+ 20288 51
+ 577 20345
= 20346 20332
= 20345 1
+ 51 20270
+ 20261 20349
spec 20334 20270 20341
+ 20270 51
+ 20261 20352
+ 20287 51
+ 577 20354
= 20355 20332
= 20354 1
+ 51 20262
+ 20261 20358
spec 20334 20262 20341
+ 20262 51
+ 20261 20361
+ 578 51
+ 577 20363
= 20364 20332
+ 578 1
+ 1 578
= 20366 20367
spec 15 20262 2185
spec 20368 51 20369
refl 20362
law 20371
subst 20365 20361 20358 20370 20372
+ 20287 1
+ 577 20366
= 20374 20375
+ 18902 5
+ 20377 1
= 20378 20335
all 20379
spec 23 20261 2185
spec 20380 20262 20381
spec 20376 51 20382
subst 20357 20362 20359 20373 20383
subst 20357 20359 20349 20360 20384
refl 20353
law 20386
subst 20356 20352 20349 20385 20387
+ 20288 1
+ 577 20374
= 20389 20390
spec 20380 20270 20381
spec 20391 51 20392
subst 20348 20353 20350 20388 20393
subst 20348 20350 20329 20351 20394
refl 20344
law 20396
subst 20347 20343 20329 20395 20397
+ 20289 1
+ 577 20389
= 20399 20400
spec 20380 20271 20381
spec 20401 51 20402
subst 20328 20344 20330 20398 20403
subst 20328 20330 20320 20342 20404
refl 20324
law 20406
subst 20327 20323 20320 20405 20407
+ 20290 1
+ 5 20399
= 20409 20410
spec 22 20272 16981
spec 20411 51 20412
subst 20319 20324 20321 20408 20413
subst 20319 20321 20311 20322 20414
refl 20315
law 20416
subst 20318 20314 20311 20415 20417
+ 20291 1
+ 5 20409
= 20419 20420
spec 22 20273 16981
spec 20421 51 20422
subst 20310 20315 20312 20418 20423
subst 20310 20312 20302 20313 20424
refl 20306
law 20426
subst 20309 20305 20302 20425 20427
+ 20292 1
+ 5 20419
= 20429 20430
spec 22 20274 16981
spec 20431 51 20432
subst 20301 20306 20303 20428 20433
subst 20301 20303 20276 20304 20434
refl 20297
law 20436
subst 20300 20296 20276 20435 20437
+ 20293 1
+ 51 20429
= 20439 20440
spec 9612 20275 9613
spec 20441 51 20442
subst 20295 20297 20277 20438 20443
s 20276
= 1 20294
+ 20276 0
s 20447
+ 20293 0
s 20449
= 20450 193
add0 20276
law 20452
refl 20448
law 20454
subst 20451 20447 20276 20453 20455
addS 20276 0
law 20457
subst 20295 20448 20445 20456 20458
refl 20286
law 20460
subst 20446 20286 20445 20459 20461
= 20283 193
= 20282 1
+ 1 20261
+ 1 20465
+ 51 20466
* 245 20467
+ 5 577
+ 5 20469
+ 51 20470
* 9608 20471
= 20472 1
+ 1 20271
+ 20467 20474
+ 5 20288
+ 20471 20476
= 20477 1
+ 20466 20474
+ 51 20479
+ 20470 20476
+ 51 20481
= 20482 245
= 20481 1
+ 20465 20474
+ 1 20485
+ 20469 20476
+ 5 20487
= 20488 8
= 20487 1
+ 20261 20474
+ 1 20491
+ 577 20476
+ 5 20493
= 20494 8
+ 577 8
+ 5 20332
= 20496 20497
spec 20339 1 20340
spec 20498 20271 20499
refl 20492
law 20501
subst 20495 20491 20273 20500 20502
+ 20469 1
= 20504 20497
spec 22 20261 16981
spec 20505 20474 20506
subst 20490 20492 20274 20503 20507
refl 20486
law 20509
subst 20489 20485 20274 20508 20510
+ 20470 1
+ 5 20504
= 20512 20513
spec 22 20465 16981
spec 20514 20474 20515
subst 20484 20486 20275 20511 20516
refl 20480
law 20518
subst 20483 20479 20275 20517 20519
+ 20471 1
+ 51 20512
= 20521 20522
spec 9612 20466 9613
spec 20523 20474 20524
subst 20478 20480 20276 20520 20525
* 51 20467
* 1 20467
+ 20527 20528
* 51 20471
* 5 20471
+ 20530 20531
= 20532 1
+ 20467 20528
+ 20471 20531
= 20535 20521
= 20531 1
* 1 20466
+ 52 20538
* 5 20470
+ 7419 20540
= 20541 1
+ 1 20538
+ 5 20540
= 20544 8
= 20540 1
* 1 20465
+ 20261 20547
* 5 20469
+ 577 20549
= 20550 20332
* 5 8
+ 577 59
= 20552 20553
spec 73 1 17080
spec 20554 20261 20555
refl 20548
law 20557
subst 20551 20547 20270 20556 20558
spec 20554 20465 20555
subst 20546 20548 20271 20559 20560
refl 20543
law 20562
subst 20545 20538 20271 20561 20563
+ 1 20540
= 20541 20565
refl 20539
law 20567
subst 20566 52 1 7422 20568
subst 20542 20543 20474 20564 20569
spec 17094 20466 17095
subst 20537 20539 20474 20570 20571
refl 20534
law 20573
subst 20536 20528 20474 20572 20574
+ 1 20531
= 20532 20576
= 20530 1
* 51 20466
+ 4788 20579
* 51 20470
+ 4788 20581
= 20582 1
+ 51 20579
+ 51 20581
= 20585 245
= 20581 1
* 51 20465
+ 55 20588
* 51 20469
+ 312 20590
= 20591 1
+ 1 20588
+ 5 20590
= 20594 8
= 20590 1
* 51 20261
+ 55 20597
* 51 577
+ 312 20599
= 20600 1
+ 1 20597
+ 5 20599
= 20603 8
spec 56 20261 2185
refl 20602
law 20606
subst 20604 20597 20261 20605 20607
+ 1 20599
= 20600 20609
refl 20598
law 20611
subst 20610 55 1 11745 20612
subst 20601 20602 20465 20608 20613
spec 11201 1 11202
spec 11200 20261 20615
subst 20596 20598 20465 20614 20616
refl 20593
law 20618
subst 20595 20588 20465 20617 20619
+ 1 20590
= 20591 20621
refl 20589
law 20623
subst 20622 55 1 11745 20624
subst 20592 20593 20466 20620 20625
spec 11200 20465 20615
subst 20587 20589 20466 20626 20627
refl 20584
law 20629
subst 20586 20579 20466 20628 20630
+ 1 20581
= 20582 20632
refl 20580
law 20634
subst 20633 4788 51 4871 20635
subst 20583 20584 20467 20631 20636
spec 19078 20466 19079
subst 20578 20580 20467 20637 20638
refl 20529
law 20640
subst 20577 20527 20467 20639 20641
subst 20533 20534 20475 20575 20642
spec 9971 1 9972
spec 9970 20467 20644
subst 20473 20529 20475 20643 20645
subst 20473 20475 20276 20526 20646
* 245 20278
* 9608 20281
= 20649 9968
= 20281 1
* 245 245
* 9608 9608
= 20653 1
+ 245 20465
spec 9611 20465 19514
* 1 245
+ 19076 20657
* 51 9608
* 5 9608
+ 20659 20660
= 20661 1
+ 245 20657
+ 9608 20660
= 20664 9609
= 20660 1
+ 52 20261
+ 7419 577
+ 1 577
= 20668 20669
refl 20667
law 20671
subst 20670 52 1 7422 20672
spec 17094 1 17095
subst 20666 20667 20465 20673 20674
refl 20663
law 20676
subst 20665 20657 20465 20675 20677
+ 1 20660
= 20661 20679
= 20659 1
+ 4788 312
= 20682 1
+ 51 55
+ 51 312
= 20685 245
refl 20684
law 20687
subst 20686 55 1 11745 20688
+ 1 312
= 20682 20690
refl 19077
law 20692
subst 20691 4788 51 4871 20693
subst 20683 20684 245 20689 20694
spec 19078 1 19079
subst 20681 19077 245 20695 20696
refl 20658
law 20698
subst 20680 19076 245 20697 20699
subst 20662 20663 20655 20678 20700
spec 9970 245 20644
subst 20654 20658 20655 20701 20702
subst 20654 20655 20467 20656 20703
* 245 193
* 9608 6
= 20706 9968
refl 20705
law 20708
subst 20707 193 245 19535 20709
* 1 6
= 20281 20711
refl 20278
law 20713
subst 20712 193 245 19535 20714
subst 20651 20705 20652 20710 20715
subst 20651 20652 20467 20704 20716
refl 20648
law 20718
subst 20650 20278 20467 20717 20719
* 1 20281
= 20282 20721
refl 20279
law 20723
subst 20722 193 245 19535 20724
subst 20464 20648 20468 20720 20725
subst 20464 20468 20276 20647 20726
refl 20280
law 20728
subst 20463 20279 20276 20727 20729
subst 20285 20445 20286 20462 20730
subst 20285 20286 20277 20444 20731
subst 20284 20280 20277 20732 20729
+ 51 245
+ 51 20465
* 20734 20735
+ 51 9608
+ 51 20469
* 20737 20738
= 20739 1
+ 1 20474
+ 51 20741
+ 20735 20742
+ 5 20476
+ 51 20744
+ 20738 20745
= 20746 1
+ 20465 20742
+ 51 20748
+ 20469 20745
+ 51 20750
= 20751 245
= 20750 1
+ 20261 20742
+ 1 20754
+ 577 20745
+ 5 20756
= 20757 8
= 20756 1
+ 20261 20741
+ 51 20760
+ 577 20744
+ 51 20762
= 20763 245
= 20762 1
spec 20498 20474 20499
subst 20765 20492 20274 20503 20766
refl 20761
law 20768
subst 20764 20760 20274 20767 20769
spec 20334 20741 20341
subst 20759 20761 20302 20770 20771
refl 20755
law 20773
subst 20758 20754 20302 20772 20774
spec 20505 20742 20506
subst 20753 20755 20303 20775 20776
subst 20753 20303 20276 20304 20777
refl 20749
law 20779
subst 20752 20748 20276 20778 20780
+ 20738 1
+ 51 20504
= 20782 20783
spec 9612 20465 9613
spec 20784 20742 20785
subst 20747 20749 20277 20781 20786
* 51 20735
* 245 20735
+ 20788 20789
* 51 20738
* 9608 20738
+ 20791 20792
= 20793 1
+ 20735 20789
+ 20738 20792
= 20796 20782
= 20792 1
+ 1 20270
+ 20735 20799
+ 5 20287
+ 20738 20801
= 20802 1
+ 20465 20799
+ 51 20804
+ 20469 20801
+ 51 20806
= 20807 245
= 20806 1
+ 20261 20799
+ 1 20810
+ 577 20801
+ 5 20812
= 20813 8
spec 20498 20270 20499
refl 20811
law 20816
subst 20814 20810 20474 20815 20817
spec 20505 20799 20506
subst 20809 20811 20741 20818 20819
refl 20805
law 20821
subst 20808 20804 20741 20820 20822
spec 20784 20799 20785
subst 20803 20805 20742 20823 20824
* 1 20735
+ 20788 20826
* 5 20738
+ 20791 20828
= 20829 1
+ 20735 20826
+ 20738 20828
= 20832 20782
= 20828 1
+ 52 20547
+ 7419 20549
= 20836 1
+ 1 20547
+ 5 20549
= 20839 8
refl 20838
law 20841
subst 20840 20547 20270 20556 20842
+ 1 20549
= 20836 20844
refl 20835
law 20846
subst 20845 52 1 7422 20847
subst 20837 20838 20799 20843 20848
spec 17094 20465 17095
subst 20834 20835 20799 20849 20850
refl 20831
law 20852
subst 20833 20826 20799 20851 20853
+ 1 20828
= 20829 20855
= 20791 1
+ 4788 20588
+ 4788 20590
= 20859 1
+ 51 20588
+ 51 20590
= 20862 245
refl 20861
law 20864
subst 20863 20588 20465 20617 20865
= 20859 20621
refl 20858
law 20868
subst 20867 4788 51 4871 20869
subst 20860 20861 20735 20866 20870
spec 19078 20465 19079
subst 20857 20858 20735 20871 20872
refl 20827
law 20874
subst 20856 20788 20735 20873 20875
subst 20830 20831 20800 20854 20876
spec 9970 20735 20644
subst 20798 20827 20800 20877 20878
subst 20798 20800 20742 20825 20879
refl 20795
law 20881
subst 20797 20789 20742 20880 20882
+ 1 20792
= 20793 20884
refl 20790
law 20886
subst 20885 20788 20735 20873 20887
subst 20794 20795 20743 20883 20888
* 20737 1
+ 55 9968
= 20890 20891
spec 9971 245 9972
spec 20892 20735 20893
subst 20740 20790 20743 20889 20894
subst 20740 20743 20277 20787 20895
* 193 1
s 20897
* 20734 20898
* 20737 20267
= 20900 20890
= 20267 1
+ 20465 51
+ 20469 51
= 20904 1
+ 51 20261
+ 1 20906
spec 18419 20261 18421
+ 20261 51
+ 1 20909
+ 577 51
+ 5 20911
= 20912 8
= 20332 20669
spec 15 20261 2185
spec 20914 51 20915
refl 20910
law 20917
subst 20913 20909 20906 20916 20918
spec 20505 51 20506
subst 20905 20910 20907 20919 20920
subst 20905 20907 20735 20908 20921
s 20465
= 1 20904
+ 20465 0
s 20925
+ 20469 0
s 20927
= 20928 193
add0 20465
law 20930
refl 20926
law 20932
subst 20929 20925 20465 20931 20933
addS 20465 0
law 20935
subst 20905 20926 20923 20934 20936
refl 20903
law 20938
subst 20924 20903 20923 20937 20939
= 20267 193
= 20266 1
* 245 1
* 9608 5
= 20944 1
+ 55 20261
+ 312 577
= 20947 20669
refl 20946
law 20949
subst 20948 55 1 11745 20950
spec 9970 1 20644
subst 20945 20946 20465 20951 20952
= 20266 64
refl 20897
law 20955
subst 20954 193 245 19535 20956
subst 20942 20943 20465 20953 20957
refl 20898
law 20959
subst 20941 20897 20465 20958 20960
subst 20902 20923 20903 20940 20961
subst 20902 20903 20735 20922 20962
refl 20899
law 20964
subst 20901 20898 20735 20963 20965
* 1 20267
= 20268 20967
s 193
= 4420 1
+ 245 51
+ 9608 51
= 20972 1
+ 51 4898
+ 51 19490
= 20975 245
refl 20974
law 20977
subst 20976 4898 245 19519 20978
spec 9611 51 19514
subst 20973 20974 20734 20979 20980
s 245
= 1 20972
+ 245 0
s 20984
+ 9608 0
s 20986
= 20987 193
add0 245
law 20989
refl 20985
law 20991
subst 20988 20984 245 20990 20992
addS 245 0
law 20994
subst 20973 20985 20982 20993 20995
refl 20971
law 20997
subst 20983 20971 20982 20996 20998
= 4420 193
refl 20969
law 21001
subst 21000 193 245 19535 21002
subst 20970 20982 20971 20999 21003
subst 20970 20971 20734 20981 21004
* 20969 20898
refl 21006
law 21007
subst 20968 20969 20734 21005 21008
subst 20269 20899 20736 20966 21009
subst 20269 20736 20277 20896 21010
subst 20269 20277 20280 20733 21011
subst 20264 193 5 20265 21012
mp 20257 20258 21013
intro 21014
mp 20254 2185 21015
intro 21016
gen 21017
mp 196 20248 21018
intro 21019
dne 21020
intro 21021
gen 21022
mp 585 20246 21023
intro 21024
spec 7464 1 7465
mp 521 21026 2185
mp 5116 21027 5161
intro 21028
mp 192 5173 21029
intro 21030
gen 21031
mp 576 21025 21032
intro 21033
imp 6001 560
imp 521 21035
all 21036
imp 21037 564
imp 21038 89
imp 21039 89
imp 521 21040
imp 21041 89
imp 21042 89
all 21043
imp 21044 89
imp 572 21045
all 21046
imp 5089 560
imp 521 21048
all 21049
imp 21050 200
imp 21051 89
imp 21052 89
imp 521 21053
imp 21054 89
imp 21055 89
all 21056
imp 21057 89
ind 572
= 59 168
imp 21060 89
all 21061
imp 21062 89
imp 5089 21063
imp 521 21064
all 21065
imp 102 89
imp 21066 21067
imp 21068 89
imp 21069 89
imp 249 21070
imp 21071 89
spec 21056 193 2185
mp 249 2185 19459
= 245 0
imp 21075 89
all 21076
imp 21077 89
spec 181 0 2185
imp 108 521
imp 517 21080
all 21081
spec 125 51 2185
spec 21082 1 21083
spec 21081 0 21084
mp 521 21085 2185
mp 5089 21086 2185
mp 21078 21079 21087
intro 21088
dne 21089
intro 21090
intro 21091
gen 21092
mp 21066 2185 21093
mp 102 21094 15671
intro 21095
mp 21069 21074 21096
intro 21097
mp 21072 21073 21098
intro 21099
mp 21058 21059 21100
= 8 394
imp 21102 89
all 21103
imp 21104 89
imp 21105 560
imp 521 21106
all 21107
imp 863 89
imp 21108 21109
imp 21110 89
imp 21111 89
imp 521 21112
imp 21113 89
imp 21114 89
all 21115
imp 21116 89
* 5 168
= 245 21118
imp 21119 89
all 21120
imp 21121 89
* 17 251
= 59 21123
imp 21124 89
all 21125
imp 21126 89
imp 6001 21127
imp 521 21128
all 21129
= 113 21118
imp 21131 89
all 21132
imp 21133 89
imp 21134 89
imp 21130 21135
imp 21136 89
imp 21137 89
imp 21122 21138
imp 21139 89
spec 21115 20711 2185
= 245 168
imp 21142 89
all 21143
imp 21144 89
spec 528 1 2185
spec 527 6 21146
mp 521 21147 2185
spec 249 5 2185
mp 21145 21148 21149
mp 21122 2185 21150
= 1 168
imp 21152 89
= 70 112
imp 21154 89
all 21155
imp 21156 89
= 70 148
imp 21158 89
all 21159
imp 21160 89
imp 21157 21161
spec 541 1 2185
spec 540 5 21163
spec 21162 168 21164
imp 601 649
imp 521 21166
spec 21167 1 2185
mp 521 21168 2185
spec 543 17 18784
spec 209 168 16369
mp 6001 21171 2185
mp 21153 21172 2185
mp 255 21170 21173
mp 556 21169 21174
mp 560 21165 21175
mp 21127 2185 21176
intro 21177
= 64 21118
spec 21125 5 2185
= 3668 21123
subst 5158 1 168 2185 5160
* 1 251
= 256 21183
spec 66 168 2185
spec 21184 5 21185
subst 21181 168 1 21182 21186
mp 21179 21180 21187
intro 21188
mp 21127 2185 21189
intro 21190
mp 21153 21178 21191
intro 21192
dne 21193
intro 21194
intro 21195
gen 21196
mp 21130 2185 21197
= 8 21118
imp 21199 89
all 21200
imp 21201 89
spec 14894 1 14895
spec 16520 20711 21203
mp 121 21204 2185
spec 551 1 2185
spec 550 6 21206
mp 21145 21207 21149
mp 21202 21205 21208
mp 21134 21198 21209
intro 21210
mp 21137 21151 21211
intro 21212
mp 21140 21141 21213
intro 21214
intro 21215
mp 121 2185 2185
intro 21217
intro 21218
mp 565 2185 21219
intro 21220
dne 21221
mp 121 21216 21222
intro 21223
mp 563 2185 2185
intro 21225
intro 21226
mp 565 2185 21227
intro 21228
dne 21229
mp 563 21224 21230
intro 21231
mp 566 2185 2185
intro 21233
intro 21234
mp 568 2185 21235
intro 21236
dne 21237
mp 566 21232 21238
intro 21239
mp 568 2185 15065
intro 21241
dne 21242
mp 521 21240 21243
intro 21244
mp 569 21245 2185
mp 21117 2185 21246
intro 21247
gen 21248
mp 571 2185 21249
intro 21250
dne 21251
intro 21252
gen 21253
mp 21047 21101 21254
gen 21255
mp 574 21034 21256
intro 21257
+ 17034 1
= 21259 69
imp 21260 89
all 21261
imp 21262 89
= 25 17034
imp 21264 89
all 21265
imp 21266 89
= 113 17805
imp 21268 89
all 21269
imp 21270 89
+ 17805 1
= 21272 5
imp 21273 89
all 21274
imp 21275 89
imp 21276 121
imp 21271 21277
spec 16521 7419 16522
spec 21278 59 21279
= 5 7419
spec 16376 7419 16377
= 1 17034
refl 7419
law 21284
subst 21283 7419 5 17052 21285
mp 21281 21282 21286
mp 21267 21280 21287
= 21272 148
imp 21289 89
all 21290
imp 21291 89
imp 521 21292
imp 6700 21293
= 147 3252
imp 21295 89
all 21296
imp 21297 89
imp 108 21298
imp 6756 21299
all 21300
= 2173 112
imp 21302 89
all 21303
imp 21304 89
+ 7567 1
= 21306 148
imp 21307 89
all 21308
imp 21309 89
imp 108 21310
imp 21305 21311
all 21312
all 21313
spec 157 5 2185
spec 21314 5 21315
spec 21301 51 21316
spec 21294 1 21317
mp 7136 21318 15098
mp 521 21319 2185
mp 21263 21288 21320
intro 21321
gen 21322
gen 21323
mp 552 21258 21324
intro 21325
+ 19492 1
= 21327 19490
imp 21328 89
all 21329
imp 21330 89
= 10042 18
imp 21332 89
all 21333
imp 21334 89
imp 21335 2161
all 21336
spec 166 5 2185
spec 21337 1 21338
spec 164 51 21339
= 169 19490
imp 21341 89
all 21342
imp 21343 89
= 21327 168
imp 21345 89
all 21346
imp 21347 89
+ 17947 1
= 21349 251
imp 21350 89
all 21351
imp 21352 89
= 21349 5
imp 21354 89
all 21355
imp 21356 89
imp 4183 21357
imp 21353 21358
+ 17189 1
= 21360 17
imp 21361 89
all 21362
imp 21363 89
= 21360 5
imp 21365 89
all 21366
imp 21367 89
imp 108 21368
imp 21364 21369
all 21370
spec 125 19490 2185
spec 21371 6 21372
spec 21359 4898 21373
= 19490 6
imp 19494 21357
spec 110 19490 2185
spec 21376 6 21377
refl 6
law 21379
subst 21152 6 9608 19507 21380
subst 19494 9608 6 21381 19491
mp 21375 21378 21382
mp 21348 21374 21383
= 7 19490
imp 21385 89
all 21386
imp 21387 89
= 432 168
imp 21389 89
all 21390
imp 21391 89
imp 186 4183
imp 21392 21393
spec 4943 193 4944
spec 21394 4898 21395
mp 173 21396 2185
= 193 4898
imp 19517 186
spec 110 193 2185
spec 21399 4898 21400
subst 19520 4898 245 19519 19533
subst 19517 245 4898 21402 19535
mp 21398 21401 21403
mp 21388 21397 21404
mp 21344 21384 21405
mp 21331 21340 21406
intro 21407
gen 21408
gen 21409
mp 545 21326 21410
intro 21411
= 11046 586
imp 21413 89
all 21414
imp 21415 89
* 112 64
= 21417 69
spec 21414 64 2185
* 127 7562
= 21420 1
* 530 5
* 3252 17
= 21423 3668
refl 21422
law 21425
subst 21424 530 17 2185 21426
= 1 21423
spec 11031 1 11032
spec 17849 5 21429
subst 21428 21422 21417 21430 21426
subst 21421 21422 69 21427 21431
mp 21418 21419 21432
intro 21433
mp 21416 2185 21434
intro 21435
gen 21436
mp 533 2185 21437
intro 21438
dne 21439
intro 21440
gen 21441
gen 21442
gen 21443
mp 542 21412 21444
intro 21445
+ 4788 1
= 21447 69
imp 21448 89
all 21449
imp 21450 89
= 245 4788
imp 21452 89
all 21453
imp 21454 89
= 21447 5
imp 21456 89
all 21457
imp 21458 89
imp 21459 521
imp 21455 21460
spec 21082 4788 21083
spec 21461 59 21462
= 51 4788
= 51 1
imp 21465 521
spec 110 51 2185
spec 21466 4788 21467
= 1 4788
refl 4788
law 21470
subst 21469 4788 51 4871 21471
mp 21464 21468 21472
mp 21455 21463 21473
= 21447 148
imp 21475 89
all 21476
imp 21477 89
imp 521 21478
imp 726 21479
= 16578 3252
imp 21481 89
all 21482
imp 21483 89
imp 108 21484
imp 597 21485
all 21486
spec 16593 5 16594
spec 21487 51 21488
spec 21480 1 21489
mp 517 21490 2185
mp 521 21491 2185
mp 21451 21474 21492
intro 21493
intro 21494
gen 21495
gen 21496
mp 529 21446 21497
intro 21498
= 51 343
imp 21500 89
all 21501
imp 21502 89
imp 21503 89
imp 341 21504
imp 21505 89
imp 4758 21506
imp 498 21507
all 21508
all 21509
imp 21510 4778
imp 21511 89
imp 21512 89
imp 4751 21513
imp 21514 89
imp 21515 89
all 21516
imp 21517 89
spec 511 51 2185
= 334 4822
imp 21520 89
all 21521
imp 21522 89
+ 4827 332
= 51 21524
imp 21525 89
all 21526
imp 21527 89
imp 21528 89
imp 21523 21529
imp 21530 89
imp 4817 21531
imp 498 21532
all 21533
all 21534
imp 21535 4840
imp 21536 89
imp 21537 89
imp 4802 21538
imp 21539 89
spec 21516 51 2185
mp 21535 2185 4956
mp 4802 21542 4916
intro 21543
mp 21537 4917 21544
intro 21545
mp 21540 21541 21546
intro 21547
mp 21518 21519 21548
intro 21549
mp 513 21499 21550
intro 21551
intro 5125
mp 306 2185 21553
spec 4943 1 4944
spec 18556 5 21555
mp 186 21556 2185
mp 204 21557 2185
mp 4921 4922 21558
intro 21559
dne 21560
intro 21561
mp 488 21554 21562
intro 21563
intro 21564
gen 21565
gen 21566
mp 494 21552 21567
intro 21568
imp 284 89
all 21570
= 15689 17
imp 21572 89
all 21573
imp 21574 89
imp 21575 89
imp 844 21576
imp 21577 89
imp 21578 89
all 21579
imp 21580 89
* 193 5
spec 268 21582 2185
spec 21581 17 21583
imp 852 89
all 21585
imp 21586 89
spec 21585 1 2185
imp 15696 852
* 614 1
+ 21590 5
= 21591 433
imp 21592 89
all 21593
imp 21594 89
imp 21595 89
imp 3860 21596
imp 21597 89
imp 21598 3869
all 21599
= 277 396
imp 21601 89
all 21602
imp 21603 89
imp 21604 89
imp 275 21605
imp 21606 89
= 396 286
imp 21608 89
all 21609
imp 21610 89
imp 21611 89
imp 275 21612
imp 21613 89
imp 21607 21614
all 21615
all 21616
spec 297 112 2185
spec 21617 17 21618
spec 21600 5 21619
spec 21589 1 21620
mp 284 21621 2185
mp 293 21588 21622
intro 21623
mp 21587 2185 21624
intro 21625
gen 21626
mp 21571 21584 21627
intro 21628
dne 21629
gen 21630
gen 21631
gen 21632
mp 304 21569 21633
intro 21634
mp 283 2185 15835
intro 21636
dne 21637
mp 275 2185 21638
mp 281 2185 2185
intro 21640
intro 21641
mp 283 2185 21642
intro 21643
dne 21644
spec 697 1 2185
= 1 15848
subst 21647 277 127 2185 15856
subst 12614 277 286 15857 21648
mp 287 21646 21649
intro 21650
mp 699 2185 21651
intro 21652
gen 21653
mp 280 21645 21654
intro 21655
dne 21656
mp 290 21639 21657
intro 21658
intro 21659
gen 21660
gen 21661
gen 21662
gen 21663
mp 298 21635 21664
intro 21665
= 257 168
imp 21667 89
all 21668
imp 21669 89
imp 21670 89
imp 255 21671
imp 21672 89
imp 21673 89
all 21674
imp 21675 89
imp 267 21676
all 21677
= 7 168
imp 21679 89
all 21680
imp 21681 89
+ 1413 5
= 21683 0
imp 21684 89
all 21685
imp 21686 89
imp 21687 89
imp 21682 21688
imp 21689 89
imp 21690 89
all 21691
imp 21692 89
ind 267
+ 58 0
= 21695 0
imp 21696 89
all 21697
imp 21698 89
imp 21699 89
imp 249 21700
imp 21701 89
spec 21691 0 2185
* 193 0
+ 21704 0
= 21705 0
spec 21697 0 2185
* 6 0
+ 21708 0
= 21709 1
mul0 193
law 21711
add0 21704
law 21713
subst 21710 21704 0 21712 21714
mp 21706 21707 21715
intro 21716
mp 21699 21074 21717
intro 21718
mp 21702 21703 21719
intro 21720
mp 21693 21694 21721
+ 799 5
= 21723 251
imp 21724 89
all 21725
imp 21726 89
imp 21727 89
imp 6964 21728
imp 21729 89
imp 21730 89
all 21731
imp 21732 89
mp 261 2185 2185
intro 21734
intro 21735
mp 263 2185 21736
intro 21737
dne 21738
+ 8731 5
= 21740 394
imp 21741 89
all 21742
imp 21743 89
imp 21744 89
imp 18662 21745
imp 21746 89
imp 21747 89
all 21748
imp 21749 89
= 6 251
imp 21751 89
= 4131 394
imp 21753 89
all 21754
imp 21755 89
+ 799 168
= 21757 251
imp 21758 89
all 21759
imp 21760 89
imp 21761 89
imp 21756 21762
imp 21763 89
spec 21748 6 2185
imp 19489 89
imp 21766 5996
imp 4183 21767
spec 210 6 2185
spec 21768 251 21769
mp 15104 21770 2185
mp 21752 21771 2185
mp 21756 2185 21772
+ 256 6
= 21774 168
spec 21759 1 2185
+ 796 168
= 21777 1
s 257
s 15878
= 21780 193
refl 21779
law 21782
subst 21781 257 17 2185 21783
addS 256 5
law 21785
subst 21778 21779 168 21784 21786
mp 21775 21776 21787
intro 21788
mp 21761 21773 21789
intro 21790
mp 21764 21765 21791
intro 21792
mp 21750 2185 21793
intro 21794
+ 799 0
= 21796 251
imp 21797 89
all 21798
imp 21799 89
imp 21800 89
imp 8594 21801
imp 21802 89
spec 21748 0 2185
spec 249 112 2185
mp 8594 2185 21805
* 251 193
+ 21807 0
= 21808 168
spec 21798 193 2185
+ 16281 0
= 21811 1
+ 256 251
= 16126 1
+ 64 1
+ 64 168
= 21815 21816
= 1 394
subst 21152 6 251 2185 21380
refl 251
law 21820
subst 21818 251 6 21819 21821
+ 58 6
refl 21823
law 21824
subst 21817 6 251 21822 21825
subst 21814 21774 168 21787 21826
mulS 251 1
law 21828
add0 21807
law 21830
subst 21812 21807 21813 21829 21831
subst 21812 21813 168 21827 21832
mp 21809 21810 21833
intro 21834
mp 21800 21806 21835
intro 21836
mp 21803 21804 21837
intro 21838
mp 21750 2185 21839
intro 21840
mp 21752 21795 21841
intro 21842
dne 21843
mp 21750 2185 21844
intro 21845
gen 21846
mp 260 21739 21847
intro 21848
dne 21849
intro 21850
mp 263 2185 16017
intro 21852
dne 21853
mp 255 21851 21854
mp 21733 2185 21855
intro 21856
gen 21857
mp 266 2185 21858
intro 21859
dne 21860
intro 21861
gen 21862
mp 21678 21722 21863
gen 21864
mp 269 21666 21865
intro 21866
imp 97 249
spec 175 0 2185
spec 21868 1 21869
mp 97 21870 5122
gen 21871
mp 250 21867 21872
intro 21873
imp 1780 231
imp 132 191
imp 21876 89
imp 21875 21877
imp 21878 89
imp 21879 89
all 21880
imp 21881 89
spec 21880 1 2185
intro 2185
mp 235 2185 21884
mp 117 2185 2185
intro 21886
dne 21887
intro 21888
mp 236 21885 21889
intro 21890
mp 239 21883 21891
intro 21892
mp 21882 2185 21893
intro 21894
gen 21895
mp 203 16374 21896
intro 21897
dne 21898
mp 242 2185 21899
intro 21900
= 4880 5
imp 204 21902
imp 108 305
imp 21904 89
imp 21903 21905
imp 21906 89
spec 240 0 2185
= 7164 1
spec 214 1 2185
spec 213 5 21910
mp 204 21911 2185
mp 108 21912 2185
subst 21909 1 5 21913 19525
intro 21914
mp 21903 2185 21915
mp 21904 21916 21553
intro 21917
mp 21907 21908 21918
intro 21919
mp 242 2185 21920
intro 21921
mp 200 21901 21922
intro 21923
dne 21924
gen 21925
gen 21926
mp 244 21874 21927
intro 21928
imp 117 89
= 221 220
* 112 193
= 220 21932
imp 21933 6042
imp 1780 21934
= 21932 221
= 112 5
imp 21936 21937
imp 2161 21938
all 21939
spec 226 5 2185
spec 21940 17 21941
spec 21935 1 21942
imp 21109 601
spec 206 17 2185
spec 21944 5 21945
mp 21930 21946 2185
mp 234 21943 21947
* 112 6
= 1 21949
refl 220
law 21951
subst 21950 220 221 2185 21952
mp 21931 21948 21953
subst 4436 5 17 21954 4438
mp 37 2185 21955
intro 21956
= 21932 220
imp 21958 6040
imp 132 21959
* 127 193
= 21961 221
= 127 5
imp 21962 21963
imp 2177 21964
all 21965
spec 226 17 2185
spec 21966 5 21967
spec 21960 1 21968
mp 117 21969 2185
mp 222 21970 2185
mp 37 2185 21971
intro 21972
mp 21930 21957 21973
intro 21974
dne 21975
intro 21976
gen 21977
gen 21978
gen 21979
mp 230 21929 21980
intro 21981
= 20711 0
= 127 128
= 1 7255
refl 7174
law 21986
subst 21985 7174 112 17954 21987
subst 21984 0 1 5161 21988
subst 7553 113 17 2185 21989
intro 21990
= 21815 0
= 11299 0
imp 21993 191
spec 218 64 2185
spec 21994 1 21995
+ 7562 5
= 21997 1
= 1 21118
mulS 1 5
law 22000
refl 20711
law 22002
subst 21999 20711 21815 22001 22003
subst 21998 20711 0 2185 22004
mp 21992 21996 22005
mp 191 21991 22006
intro 22007
+ 21949 20711
+ 21949 0
= 22009 22010
+ 1 21118
= 22012 4880
= 21118 0
imp 22013 22014
+ 1 21123
= 22016 13
= 21123 5
imp 22017 22018
all 22019
spec 46 20711 2185
spec 22020 0 22021
spec 22015 21949 22022
* 127 168
+ 22024 21118
= 22025 1
* 113 6
* 10041 168
= 22028 1
* 17 6
* 112 168
= 22031 1
+ 22024 0
= 1 22033
add0 21949
law 22035
refl 22010
law 22037
subst 22034 22010 21949 22036 22038
= 1 22024
refl 21949
law 22041
subst 22040 21949 22030 2185 22042
subst 22032 21949 22010 22039 22043
* 1 168
= 22028 22045
refl 22027
law 22047
subst 22046 113 17 2185 22048
subst 22029 22030 22010 22044 22049
+ 4818 112
+ 64 22051
+ 1 22052
= 1 22028
* 14901 9608
+ 5 127
* 22056 19474
= 22057 1
+ 1 64
+ 22059 22051
+ 19745 1
+ 5 11299
= 22061 22062
spec 22 64 16981
spec 22063 22051 22064
* 1 9608
* 112 9608
+ 22066 22067
* 5 19474
* 127 19474
+ 22069 22070
= 22071 1
+ 22059 22067
+ 19745 22070
= 22074 22061
= 22070 1
+ 112 4818
spec 17407 4818 17408
+ 17805 148
* 127 51
+ 22080 146
= 22081 1
+ 112 148
+ 127 146
= 22084 128
refl 22083
law 22086
subst 22085 148 4818 18324 22087
= 22081 20055
spec 53 112 2185
refl 22079
law 22091
subst 22089 17805 112 22090 22092
subst 22082 22083 22077 22088 22093
* 127 245
+ 22080 11046
= 22095 22096
spec 19823 51 19824
spec 22097 5 22098
subst 22076 22079 22077 22094 22099
subst 22076 22077 22051 22078 22100
refl 22073
law 22102
subst 22075 22067 22051 22101 22103
+ 1 22070
= 22071 22105
= 22069 1
+ 52 64
+ 7419 7562
+ 1 7562
= 22109 22110
refl 22108
law 22112
subst 22111 52 1 7422 22113
spec 17094 5 17095
subst 22107 22108 22059 22114 22115
refl 22068
law 22117
subst 22106 22066 22059 22116 22118
subst 22072 22073 22060 22104 22119
* 22056 1
+ 59 11046
= 22121 22122
spec 79 112 17105
spec 22123 9608 22124
subst 22058 22068 22060 22120 22125
subst 22058 22060 22053 22065 22126
* 14901 6
* 22056 168
= 22129 22121
refl 22128
law 22131
subst 22130 6 9608 19507 22132
spec 17407 1 17408
subst 22046 113 14901 22134 22048
subst 22029 22128 22055 22133 22135
subst 22029 22055 22053 22127 22136
subst 22054 22027 22053 22137 22048
+ 22051 22059
+ 3915 127
+ 22140 19745
= 22141 1
+ 64 112
+ 1 22143
+ 4818 22144
+ 7562 127
+ 5 22146
+ 3915 22147
= 22148 1
+ 4818 22143
+ 1 22150
+ 3915 22146
+ 5 22152
= 22153 8
+ 3915 11299
+ 7562 18936
= 22155 22156
spec 19947 64 19948
spec 22157 112 22158
refl 22151
law 22160
subst 22154 22150 22052 22159 22161
spec 19947 1 19948
spec 18938 22143 22163
subst 22149 22151 22053 22162 22164
+ 112 22059
+ 4818 22166
+ 127 19745
+ 3915 22168
= 22169 18936
= 22168 1
+ 112 64
+ 1 22172
+ 127 7562
+ 5 22174
= 22175 8
spec 17407 64 17408
refl 22173
law 22178
subst 22176 22172 22143 22177 22179
spec 17428 64 17429
subst 22171 22173 22144 22180 22181
refl 22167
law 22183
subst 22170 22166 22144 22182 22184
+ 22140 1
+ 3915 128
= 22186 22187
+ 2117 5
+ 22189 1
= 22190 19943
all 22191
spec 23 4818 2185
spec 22192 112 22193
spec 22188 22059 22194
subst 22142 22167 22145 22185 22195
subst 22142 22145 22053 22165 22196
+ 22051 20711
+ 22140 21118
= 22199 22186
= 21118 1
= 21118 59
subst 22202 6 9608 19507 22003
subst 22201 22066 22059 22116 22203
refl 22198
law 22205
subst 22200 20711 22059 22204 22206
= 22025 22012
= 22024 1
= 22024 11046
subst 22210 6 9608 19507 22042
subst 22209 22067 22051 22101 22211
refl 22009
law 22213
subst 22208 21949 22051 22212 22214
subst 22026 22198 22139 22207 22215
subst 22026 22139 22053 22197 22216
subst 22026 22053 22027 22138 22217
subst 22026 22027 22010 22050 22218
mp 22011 22023 22219
mp 21983 22008 22220
mp 6040 2185 22221
intro 22222
gen 22223
mp 116 2185 22224
intro 22225
dne 22226
intro 22227
intro 22228
gen 22229
gen 22230
gen 22231
mp 227 21982 22232
intro 22233
+ 5 193
= 22235 0
= 193 0
imp 22236 22237
imp 217 22238
all 22239
= 4880 0
imp 22241 305
ind 217
mp 22242 22243 21553
= 9 0
nz 8
law 22246
s 18
= 22248 1
+ 17 6
= 1 22250
addS 5 1
law 22252
refl 22235
law 22254
subst 22251 22235 9 22253 22255
subst 22249 22235 0 2185 22256
mp 22245 22247 22257
intro 22258
dne 22259
intro 22260
intro 22261
gen 22262
mp 22240 22244 22263
gen 22264
mp 219 22234 22265
intro 22266
spec 4401 1 4402
mp 108 22268 2185
mp 187 22269 2185
mp 186 21556 22270
mp 204 22271 2185
mp 4921 4922 22272
intro 22273
dne 22274
intro 22275
intro 22276
gen 22277
gen 22278
mp 215 22267 22279
intro 22280
spec 1773 1 2185
= 6143 1
= 1 133
refl 135
law 22285
subst 22284 135 17 2185 22286
subst 6064 17 135 22287 6066
= 6143 128
+ 51 14901
+ 112 193
+ 127 6
= 1 22292
= 22292 1
+ 112 245
+ 127 9608
= 22296 1
+ 51 113
+ 51 10041
= 22299 245
refl 22298
law 22301
subst 22300 113 14901 22134 22302
+ 127 245
+ 51 128
= 22304 22305
spec 17419 51 17420
spec 22306 1 22307
subst 22297 22298 22290 22303 22308
= 22292 128
refl 22291
law 22311
subst 22310 193 245 19535 22312
subst 22294 22295 22290 22309 22313
subst 22293 22291 22290 22314 22312
+ 17760 1
+ 17167 5
= 22317 1
+ 17167 1
= 22319 22305
spec 9612 112 9613
spec 22320 1 22321
subst 22318 22298 22290 22303 22322
= 6143 13
refl 432
law 22325
subst 22324 251 17760 17964 22326
subst 22283 22316 22290 22323 22327
subst 22283 22290 22291 22315 22328
subst 22289 193 5 20265 22329
subst 22283 135 17 22288 22330
mp 1738 22282 22331
intro 22332
mp 1775 2185 22333
intro 22334
gen 22335
mp 196 5174 22336
intro 22337
dne 22338
mp 1741 2185 22339
intro 22340
= 112 113
= 1 7174
refl 7166
law 22344
subst 22343 7166 17 19893 22345
subst 22342 0 1 5161 22346
subst 6044 25 5 2185 22347
mp 37 2185 22348
intro 22349
dne 22350
mp 1741 2185 22351
intro 22352
mp 192 22341 22353
intro 22354
dne 22355
mp 1741 2185 22356
intro 22357
gen 22358
mp 107 2185 22359
intro 22360
dne 22361
intro 22362
intro 22363
gen 22364
gen 22365
mp 211 22281 22366
intro 22367
imp 1324 5942
all 22369
imp 206 22370
all 22371
imp 97 89
imp 22373 5089
all 22374
ind 206
mp 97 2185 5122
intro 22377
dne 22378
intro 22379
gen 22380
mp 22375 22376 22381
spec 175 1 2185
spec 174 17 22383
spec 21944 1 2185
= 395 6
imp 22386 89
all 22387
imp 22388 89
imp 863 22389
spec 175 17 2185
spec 22390 1 22391
mp 121 22392 2185
subst 4940 193 5 20265 22393
mp 1741 2185 22394
intro 22395
mp 564 22385 22396
mp 556 22384 22397
subst 21105 193 5 20265 22398
mp 4977 2185 22399
intro 22400
gen 22401
mp 196 5174 22402
intro 22403
dne 22404
mp 5942 2185 22405
intro 22406
spec 97 6 2185
subst 6001 0 1 5161 22408
mp 5942 2185 22409
intro 22410
mp 192 22407 22411
intro 22412
dne 22413
intro 22414
gen 22415
intro 22416
gen 22417
mp 22372 22382 22418
mp 207 22368 22419
intro 22420
imp 22237 89
= 6 193
imp 22423 89
all 22424
imp 22425 89
imp 22422 22426
imp 198 22427
all 22428
imp 305 89
= 0 193
imp 22431 89
all 22432
imp 22433 89
imp 22430 22434
ind 198
mp 305 2185 5125
intro 22437
dne 22438
intro 22439
mp 22435 22436 22440
= 193 193
spec 22424 1 2185
refl 193
law 22444
mp 22442 22443 22445
intro 22446
intro 22447
intro 22448
gen 22449
mp 22429 22441 22450
mp 199 22421 22451
intro 22452
spec 110 1 2185
spec 109 5 22454
subst 4436 5 1 2185 4438
mp 5158 22455 22456
mp 204 21557 22457
mp 4921 4922 22458
intro 22459
intro 22460
gen 22461
gen 22462
mp 190 22453 22463
intro 22464
nz 1
law 22466
= 22235 7164
+ 1 6
= 22469 4880
= 6 0
imp 22470 22471
+ 1 168
= 22473 13
= 168 5
imp 22474 22475
all 22476
spec 46 193 2185
spec 22477 0 22478
spec 22472 5 22479
= 22250 1
= 1 7166
refl 7164
law 22483
subst 22482 7164 5 7414 22484
subst 19473 5 7164 22485 2185
+ 17 9608
= 22487 1
+ 17 245
= 22489 19483
spec 17262 51 17263
spec 22490 1 22491
subst 22488 9610 19470 19481 22492
= 22250 25
subst 22494 193 245 19535 22255
subst 22481 18418 19470 22493 22495
subst 22481 19470 7 19512 22496
subst 22481 7 7164 22486 22497
mp 22468 22480 22498
mp 22237 22467 22499
mp 89 2185 22500
intro 22501
gen 22502
mp 179 2185 22503
intro 22504
dne 22505
intro 22506
gen 22507
mp 182 22465 22508
intro 22509
spec 21390 1 2185
+ 251 5
= 22512 193
= 1 135
refl 25
law 22515
subst 22514 25 5 2185 22516
subst 4436 5 25 22517 4438
= 22512 1
+ 51 42
s 25
s 135
= 1 22522
= 22522 1
+ 42 51
+ 5 112
+ 22526 51
= 22527 1
+ 1 19474
spec 18419 17 18421
+ 1 19492
+ 5 17947
= 22532 8
refl 22531
law 22534
subst 22533 19492 19474 19888 22535
+ 22526 1
= 22537 17260
spec 22 17 16981
spec 22538 51 22539
subst 22528 22531 22529 22536 22540
subst 22528 22529 22520 22530 22541
s 42
= 1 22527
+ 42 0
s 22545
+ 22526 0
s 22547
= 22548 193
add0 42
law 22550
refl 22546
law 22552
subst 22549 22545 42 22551 22553
addS 42 0
law 22555
subst 22528 22546 22543 22554 22556
refl 22525
law 22558
subst 22544 22525 22543 22557 22559
= 22522 193
spec 14902 1 14903
refl 22521
law 22563
subst 22561 25 42 22562 22564
subst 22524 22543 22525 22560 22565
subst 22524 22525 22520 22542 22566
subst 22523 22521 22520 22567 22564
+ 17760 5
= 22569 1
+ 51 135
= 22571 245
refl 19483
law 22573
subst 22572 25 42 22562 22574
= 22316 22298
spec 9612 17 9613
spec 22576 1 22577
subst 22570 19483 22520 22575 22578
= 22512 13
refl 169
law 22581
subst 22580 168 19474 19903 22582
subst 22519 19482 22520 22579 22583
subst 22519 22520 22521 22568 22584
subst 22513 25 5 22518 22585
mp 170 22511 22586
intro 22587
mp 21392 2185 22588
intro 22589
gen 22590
mp 107 2185 22591
intro 22592
dne 22593
intro 22594
gen 22595
gen 22596
mp 176 22510 22597
intro 22598
spec 130 1 2185
+ 113 5
= 22601 18
= 10042 113
= 10041 112
imp 22603 22604
= 14601 8
= 14600 5
imp 22606 22607
all 22608
spec 40 113 2185
spec 22609 17 22610
spec 22605 5 22611
+ 10041 17
= 22613 1
+ 1 22526
+ 133 5
= 1 22616
= 22616 1
+ 17 127
+ 22619 5
= 22620 1
+ 5 14901
spec 32 112 17278
+ 17 10041
= 22624 25
refl 17260
law 22626
subst 22625 113 14901 22134 22627
+ 22619 1
+ 17 128
= 22629 22630
spec 16940 112 16941
spec 22631 1 22632
subst 22621 17260 22622 22628 22633
subst 22621 22622 22615 22623 22634
= 22616 13
spec 17407 5 17408
refl 159
law 22638
subst 22636 135 22526 22637 22639
subst 22618 22537 22615 22635 22640
subst 22617 159 22615 22641 22639
+ 14901 5
+ 22056 17
= 22644 1
+ 1 135
+ 5 133
= 22647 8
refl 22646
law 22649
subst 22648 135 22526 22637 22650
+ 22056 1
= 22652 17427
spec 22 112 16981
spec 22653 5 22654
subst 22645 22646 22615 22651 22655
= 22613 42
refl 22601
law 22658
subst 22657 113 14901 22134 22659
subst 22614 22643 22615 22656 22660
subst 22614 22615 159 22642 22661
subst 22614 159 18 2185 22662
mp 22602 22612 22663
mp 114 22600 22664
intro 22665
mp 132 2185 22666
intro 22667
gen 22668
mp 162 2185 22669
intro 22670
dne 22671
intro 22672
gen 22673
gen 22674
gen 22675
mp 167 22599 22676
intro 22677
+ 11035 1
= 22679 146
imp 22680 89
all 22681
imp 22682 89
+ 11037 1
= 22684 11035
imp 22685 89
all 22686
imp 22687 89
+ 4818 11046
+ 11035 22689
= 22690 146
spec 22686 22689 2185
+ 3915 64
+ 11037 22693
= 22694 7595
= 1 16838
refl 708
law 22697
subst 22696 708 127 2185 22698
subst 12565 127 708 22699 12704
* 16838 5
+ 3915 22701
+ 11037 22702
* 16838 1
= 22703 22704
= 1 10041
refl 113
law 22707
subst 22706 113 17 2185 22708
subst 6064 17 113 22709 6066
= 22703 1
+ 4818 2117
+ 11075 22712
+ 64 22713
* 708 113
* 16838 10041
= 1 22716
= 22716 1
+ 5 308
* 22719 14901
+ 17 433
* 22721 22056
= 22722 1
+ 64 4818
+ 11075 2117
+ 22724 22725
+ 7562 3915
+ 3576 3792
+ 22727 22728
= 22729 1
+ 4818 22725
+ 64 22731
+ 3915 22728
+ 7562 22733
= 22734 11299
+ 3915 16912
+ 3576 18936
= 22736 22737
spec 19947 11075 19948
spec 22738 2117 22739
refl 22732
law 22741
subst 22735 22731 22713 22740 22742
+ 22727 1
= 22744 22156
spec 12208 4818 12209
spec 22745 22725 22746
subst 22730 22732 22714 22743 22747
* 5 14901
* 308 14901
+ 22749 22750
* 17 22056
* 433 22056
+ 22752 22753
= 22754 1
+ 22724 22750
+ 22727 22753
= 22757 22744
= 22753 1
+ 11083 11035
+ 8447 11037
= 22761 1
+ 11075 11035
+ 3576 11037
= 22764 16912
refl 22763
law 22766
subst 22765 11035 2117 11040 22767
+ 1 11037
= 22761 22769
refl 22760
law 22771
subst 22770 11083 11075 11088 22772
subst 22762 22763 22725 22768 22773
* 433 8
+ 8447 7545
= 22775 22776
spec 11163 1 11164
spec 22777 112 22778
subst 22759 22760 22725 22774 22779
refl 22756
law 22781
subst 22758 22750 22725 22780 22782
+ 1 22753
= 22754 22784
= 22752 1
+ 59 4818
+ 69 3915
= 22788 19767
refl 22787
law 22790
subst 22789 59 64 11311 22791
spec 72 112 11729
subst 22786 22787 22724 22792 22793
refl 22751
law 22795
subst 22785 22749 22724 22794 22796
subst 22755 22756 22726 22783 22797
* 22721 1
+ 70 7545
= 22799 22800
spec 11345 308 11346
spec 22801 14901 22802
subst 22723 22751 22726 22798 22803
subst 22723 22726 22714 22748 22804
* 22719 113
* 22721 10041
= 22807 22799
refl 22806
law 22809
subst 22808 113 14901 22134 22810
* 1 10041
= 22716 22812
spec 9713 5 9714
refl 22715
law 22815
subst 22813 708 22719 22814 22816
subst 22718 22806 22720 22811 22817
subst 22718 22720 22714 22805 22818
subst 22717 22715 22714 22819 22816
+ 11075 4818
+ 64 22821
+ 2117 22822
+ 3576 3915
+ 7562 22824
+ 3792 22825
= 22826 1
+ 2117 22821
+ 64 22828
+ 3792 22824
+ 7562 22830
= 22831 11299
= 22830 1
+ 2117 4818
+ 11075 22834
+ 3792 3915
+ 3576 22836
= 22837 16912
+ 3792 1
+ 1 3792
= 22839 22840
spec 15 2117 2185
spec 22841 4818 22842
refl 22835
law 22844
subst 22838 22834 22712 22843 22845
+ 3792 16912
+ 3576 22839
= 22847 22848
+ 3826 8
+ 3826 1
+ 5 22851
= 22850 22852
all 22853
spec 34 2117 2185
spec 22854 11075 22855
spec 22849 4818 22856
subst 22833 22835 22713 22846 22857
refl 22829
law 22859
subst 22832 22828 22713 22858 22860
+ 3792 11299
+ 7562 22839
= 22862 22863
spec 22854 64 22855
spec 22864 22821 22865
subst 22827 22829 22714 22861 22866
* 708 1
+ 4818 22868
+ 2117 22869
+ 3792 22702
= 22871 22839
= 22702 1
+ 64 11075
+ 4818 22874
+ 7562 3576
+ 3915 22876
= 22877 1
+ 4818 11075
+ 64 22879
+ 3915 3576
+ 7562 22881
= 22882 11299
spec 19768 11075 19769
refl 22880
law 22885
subst 22883 22879 22821 22884 22886
spec 22157 11075 22158
subst 22878 22880 22822 22887 22888
= 22702 18936
= 22701 1
* 22719 1
* 22721 5
= 22893 1
+ 59 11083
+ 69 8447
= 22896 1
+ 64 11083
+ 7562 8447
= 22899 11299
refl 22898
law 22901
subst 22900 11083 11075 11088 22902
= 22896 11743
refl 22895
law 22905
subst 22904 59 64 11311 22906
subst 22897 22898 22874 22903 22907
spec 22801 1 22802
subst 22894 22895 22874 22908 22909
= 22701 64
refl 22868
law 22912
subst 22911 708 22719 22814 22913
subst 22891 22892 22874 22910 22914
refl 22869
law 22916
subst 22890 22868 22874 22915 22917
subst 22873 22875 22822 22889 22918
refl 22870
law 22920
subst 22872 22869 22822 22919 22921
+ 1 22702
= 22703 22923
+ 11035 22869
refl 22925
law 22926
subst 22924 11035 2117 11040 22927
subst 22711 22870 22823 22922 22928
subst 22711 22823 22714 22867 22929
subst 22711 22714 22715 22820 22930
subst 22705 113 17 22710 22931
subst 22695 708 127 22700 22932
mp 22691 22692 22933
intro 22934
mp 22688 2185 22935
intro 22936
gen 22937
mp 116 2185 22938
intro 22939
dne 22940
mp 22683 2185 22941
intro 22942
gen 22943
mp 131 2185 22944
intro 22945
dne 22946
intro 22947
intro 22948
gen 22949
gen 22950
gen 22951
gen 22952
mp 158 22678 22953
intro 22954
+ 1043 1
= 22956 133
imp 22957 89
all 22958
imp 22959 89
+ 5607 1
= 22961 1043
imp 22962 89
all 22963
imp 22964 89
+ 1043 8
= 22966 133
spec 22963 8 2185
+ 5607 18
= 22969 14901
+ 16838 1
= 22969 22971
= 22969 1
+ 112 308
+ 5 22974
+ 1 22975
+ 708 113
+ 16838 10041
= 1 22978
= 22978 1
+ 22719 14901
+ 22721 22056
= 22982 1
+ 1 22974
+ 5 22984
spec 32 22974 17278
+ 308 14901
+ 5 22987
+ 433 22056
+ 17 22989
= 22990 25
= 22989 1
+ 1 1043
+ 5 5607
= 22994 8
spec 9713 112 9714
refl 22993
law 22997
subst 22995 1043 22974 22996 22998
+ 433 8
+ 5 1114
= 23000 23001
spec 9574 1 9575
spec 23002 112 23003
subst 22992 22993 22984 22999 23004
refl 22988
law 23006
subst 22991 22987 22984 23005 23007
+ 22721 1
+ 17 1114
= 23009 23010
spec 16940 308 16941
spec 23011 14901 23012
subst 22983 22988 22985 23008 23013
subst 22983 22985 22976 22986 23014
+ 22719 113
+ 22721 10041
= 23017 23009
refl 23016
law 23019
subst 23018 113 14901 22134 23020
+ 1 10041
= 22978 23022
refl 22977
law 23024
subst 23023 708 22719 22814 23025
subst 22980 23016 22981 23021 23026
subst 22980 22981 22976 23015 23027
subst 22979 22977 22976 23028 23025
+ 22974 13
+ 127 433
+ 23031 16990
= 23032 1
+ 1 22719
+ 112 23034
+ 5 22721
+ 127 23036
= 23037 1
+ 112 22719
+ 1 23039
+ 127 22721
+ 5 23041
= 23042 8
+ 127 25
= 23044 22630
spec 17419 5 17420
spec 23045 308 23046
refl 23040
law 23048
subst 23043 23039 22975 23047 23049
spec 17428 22719 17429
subst 23038 23040 22976 23050 23051
+ 308 13
+ 112 23053
+ 433 16990
+ 127 23055
= 23056 128
= 23055 1
+ 1 708
+ 5 16838
= 23060 8
refl 23059
law 23062
subst 23061 708 22719 22814 23063
spec 23002 5 23003
subst 23058 23059 23034 23064 23065
refl 23054
law 23067
subst 23057 23053 23034 23066 23068
+ 23031 1
+ 127 1114
= 23070 23071
+ 708 1
= 23073 17416
all 23074
spec 23 112 2185
spec 23075 308 23076
spec 23072 13 23077
subst 23033 23054 23035 23069 23078
subst 23033 23035 22976 23052 23079
+ 22974 8
+ 23031 18
= 23082 23070
refl 23081
law 23084
subst 23083 8 13 17220 23085
+ 1 18
= 22969 23087
refl 22966
law 23089
subst 23088 1043 22974 22996 23090
subst 22973 23081 23030 23086 23091
subst 22973 23030 22976 23080 23092
subst 22973 22976 22977 23029 23093
subst 22972 113 17 22710 23094
subst 22970 708 127 22700 23095
mp 22967 22968 23096
intro 23097
mp 22965 2185 23098
intro 23099
gen 23100
mp 116 2185 23101
intro 23102
dne 23103
mp 22960 2185 23104
intro 23105
gen 23106
mp 131 2185 23107
intro 23108
dne 23109
intro 23110
intro 23111
gen 23112
gen 23113
gen 23114
gen 23115
mp 145 22955 23116
intro 23117
= 10043 17
spec 21303 8 2185
+ 308 18
= 23121 1
= 23121 13
= 1 14600
subst 23124 10041 112 2185 14729
subst 5507 112 10041 23125 5509
+ 1 22056
+ 14600 5
= 1 23128
= 23128 1
+ 14898 5
= 23131 1
+ 5 12680
spec 32 127 17278
+ 17 708
= 23135 25
spec 12188 1 12189
refl 17427
law 23138
subst 23136 128 12680 23137 23139
+ 14898 1
+ 17 2173
= 23141 23142
spec 16940 127 16941
spec 23143 1 23144
subst 23132 17427 23133 23140 23145
subst 23132 23133 23127 23134 23146
= 23128 13
spec 12188 5 12189
refl 10042
law 23150
subst 23148 10041 22056 23149 23151
subst 23130 22652 23127 23147 23152
subst 23129 10042 23127 23153 23151
+ 127 13
+ 308 16990
= 23156 1
+ 5 14600
= 23158 8
refl 23022
law 23160
subst 23159 10041 22056 23149 23161
all 23002
spec 34 127 2185
spec 23163 1 23164
spec 17418 5 23165
subst 23157 23022 23127 23162 23166
= 23121 2173
refl 10043
law 23169
subst 23168 8 13 17220 23170
subst 23122 23155 23127 23167 23171
subst 23122 23127 10042 23154 23172
subst 23123 10041 112 23126 23173
subst 23122 113 17 22710 23174
mp 23119 23120 23175
intro 23176
mp 21305 2185 23177
intro 23178
gen 23179
mp 116 2185 23180
intro 23181
dne 23182
mp 2161 2185 23183
intro 23184
gen 23185
mp 116 2185 23186
intro 23187
dne 23188
intro 23189
intro 23190
gen 23191
gen 23192
gen 23193
mp 126 23118 23194
intro 23195
spec 106 0 2185
= 7166 1
subst 23198 5 1 2185 7414
mp 21909 23197 23199
intro 23200
intro 23201
gen 23202
gen 23203
mp 111 23196 23204
intro 23205
= 4898 193
spec 100 51 2185
= 1 6
subst 23209 193 245 19535 22445
subst 19521 245 193 23210 19519
mp 23207 23208 23211
intro 23212
gen 23213
mp 103 23206 23214
intro 23215
spec 95 1 2185
spec 3 1 2185
mp 3 23217 23218
intro 23219
gen 23220
mp 98 23216 23221
intro 23222
= 4880 1
spec 90 0 2185
mp 23224 23225 19525
intro 23226
gen 23227
mp 93 23223 23228
intro 23229
* 69 193
* 17 221
= 23231 23232
imp 84 23233
all 23234
* 1 0
* 5 23236
= 462 23237
ind 84
* 69 0
= 23240 1
* 5 0
* 17 0
= 23243 70
= 1 23242
mul0 1
law 23246
refl 23236
law 23248
subst 23245 23236 0 23247 23249
refl 23242
law 23251
subst 23244 0 23236 23250 23252
= 1 23243
mul0 5
law 23255
subst 23254 23242 0 23256 23252
subst 5116 23242 23237 23253 23257
mul0 59
law 23259
subst 23241 0 23237 23258 23260
mp 23238 23239 23261
* 586 6
= 23263 1
+ 82 69
+ 3391 586
= 23266 1
+ 83 69
+ 20188 586
= 23269 1
+ 59 5
* 17 23271
+ 69 17
* 112 23273
= 23274 530
= 1 22030
mulS 5 1
law 23277
refl 221
law 23279
subst 23276 221 23271 23278 23280
refl 23272
law 23282
subst 23275 23271 221 23281 23283
= 1 23274
+ 69 1
* 112 23286
+ 20188 530
= 23287 23288
spec 17818 59 17819
spec 23289 5 23290
subst 23285 23272 23268 23291 23283
subst 23270 23272 23232 23284 23292
= 23266 19280
refl 23265
law 23295
subst 23294 82 83 2185 23296
subst 23267 23268 23232 23293 23297
mulS 69 1
law 23299
subst 23264 23265 23232 23298 23300
intro 23301
gen 23302
mp 23235 23262 23303
gen 23304
gen 23305
mp 87 23230 23306
intro 23307
* 8666 5
= 23309 1
* 1 18
* 5 8666
= 23312 1
+ 3668 64
+ 4818 7562
= 23315 1
+ 70 64
+ 148 7562
+ 148 1
= 23318 23319
spec 66 1 2185
spec 65 5 23321
refl 23317
law 23323
subst 23320 64 59 23322 23324
= 23315 22110
spec 65 17 23321
refl 23314
law 23328
subst 23326 3668 70 23327 23329
subst 23316 23317 77 23325 23330
* 5 113
+ 4818 59
= 23332 23333
spec 73 17 17080
spec 23334 5 23335
subst 23313 23314 77 23331 23336
* 8666 1
* 1 8666
= 23338 23339
spec 66 18 2185
spec 23340 1 23341
subst 23310 23311 77 23337 23342
gen 23343
gen 23344
gen 23345
mp 81 23308 23346
intro 23347
* 17 22235
+ 69 220
= 23349 23350
imp 72 23351
all 23352
* 5 4880
+ 59 23242
= 23354 23355
ind 72
* 17 7164
= 23358 1
= 69 1
+ 59 0
+ 69 0
= 23362 23286
refl 23361
law 23364
subst 23363 0 23242 23257 23365
= 1 23362
add0 59
law 23368
subst 23367 23361 59 23369 23365
subst 23360 23361 23355 23366 23370
= 23358 70
refl 23354
law 23373
subst 23372 4880 1 19525 23374
subst 23359 59 23355 23371 23375
mp 23356 23357 23376
* 112 22250
= 23378 1
* 17 9
* 112 22248
= 23381 1
+ 68 17
* 112 18
+ 23384 112
= 23385 1
+ 71 17
+ 586 148
+ 23388 112
= 23389 1
+ 70 17
+ 69 23391
+ 148 112
+ 586 23393
+ 586 1
= 23394 23395
mulS 17 1
law 23397
subst 21950 220 23391 23398 21952
refl 23392
law 23400
subst 23396 23391 220 23399 23401
+ 23388 1
+ 586 23319
= 23403 23404
+ 3250 5
+ 23406 1
+ 3250 8
= 23407 23408
all 23409
spec 23 69 2185
spec 23410 70 23411
spec 23405 17 23412
subst 23390 23392 23350 23402 23413
= 23385 14901
refl 23383
law 23416
subst 23415 68 71 2185 23417
subst 23386 23387 23350 23414 23418
mulS 17 8
law 23420
subst 23382 23383 23350 23419 23421
= 23378 530
refl 23349
law 23424
subst 23423 22235 9 22253 23425
subst 23379 23380 23350 23422 23426
intro 23427
gen 23428
mp 23353 23377 23429
gen 23430
gen 23431
mp 75 23348 23432
intro 23433
= 221 21582
imp 65 23435
all 23436
= 23236 48
ind 65
= 23242 1
* 0 5
= 1 23441
spec 49 1 2185
refl 48
law 23444
subst 23442 48 0 23443 23445
subst 23440 0 48 23446 23247
mp 23438 23439 23447
= 22030 1
= 23273 1
+ 64 5
= 1 14273
spec 62 1 2185
spec 61 5 23453
refl 21582
law 23455
subst 23452 21582 23451 23454 23456
= 23273 42
refl 23271
law 23459
subst 23458 59 64 2185 23460
subst 23450 23451 21582 23457 23461
subst 23449 23271 21582 23462 23278
intro 23463
gen 23464
mp 23437 23448 23465
gen 23466
mp 67 23434 23467
intro 23468
* 6 193
+ 221 193
= 23470 23471
imp 61 23472
all 23473
+ 23236 0
= 21704 23475
ind 61
= 21708 1
+ 23242 0
= 1 23479
add0 23236
law 23481
refl 23475
law 23483
subst 23480 23475 23236 23482 23484
subst 5116 23236 23475 23485 23250
subst 23478 0 23475 23486 21712
mp 23476 23477 23487
* 168 6
= 23489 1
+ 332 168
= 23491 1
+ 60 6
+ 69 5
+ 23494 168
= 23495 1
+ 60 5
s 23497
+ 23494 17
s 23499
= 23500 1
+ 23271 1
s 23502
+ 23273 5
s 23504
= 23505 1
+ 23271 193
+ 23273 6
= 23508 22469
refl 23507
law 23510
subst 23509 23271 221 23281 23511
= 1 23508
addS 23271 1
law 23514
subst 23513 23507 23503 23515 23511
subst 23506 23507 23471 23512 23516
= 23500 193
+ 23494 1
+ 23286 5
= 23519 23520
+ 678 1
+ 23395 5
= 23522 23523
all 23524
spec 29 59 2185
spec 23525 1 23526
spec 23521 5 23527
refl 23498
law 23529
subst 23518 23497 23502 23528 23530
subst 23501 23503 23471 23517 23531
addS 60 5
law 23533
subst 23496 23498 23471 23532 23534
= 23491 22473
subst 23536 58 60 2185 21825
subst 23492 23493 23471 23535 23537
mulS 6 1
law 23539
subst 23490 21823 23471 23538 23540
intro 23541
gen 23542
mp 23474 23488 23543
gen 23544
mp 63 23469 23545
intro 23546
* 51 193
= 23548 193
imp 56 23549
all 23550
* 51 0
= 23552 0
ind 56
mul0 51
law 23555
mp 23553 23554 23556
* 51 6
= 23558 1
+ 55 51
+ 312 51
= 23561 1
+ 55 0
s 23563
+ 312 0
s 23565
= 23566 1
s 55
= 313 193
refl 23568
law 23570
subst 23569 55 1 2185 23571
= 23566 193
add0 55
law 23574
refl 23564
law 23576
subst 23573 23563 55 23575 23577
subst 23567 23568 193 23572 23578
addS 55 0
law 23580
subst 23562 23564 193 23579 23581
mulS 51 1
law 23583
subst 23559 23560 193 23582 23584
intro 23585
gen 23586
mp 23551 23557 23587
mp 57 23547 23588
intro 23589
= 7419 1
+ 23236 1
+ 23242 5
= 23593 1
= 23593 13
refl 23592
law 23596
subst 23595 23236 0 23247 23597
subst 23594 2 1 23218 23598
mulS 1 0
law 23600
subst 23591 23592 1 23599 23601
gen 23602
mp 54 23590 23603
intro 23604
* 0 193
= 23606 0
imp 49 23607
all 23608
* 0 0
= 23610 0
ind 49
mul0 0
law 23613
mp 23611 23612 23614
* 0 6
= 23616 1
+ 48 0
+ 23441 0
= 23619 1
add0 48
law 23621
subst 23620 48 0 2185 23622
mulS 0 1
law 23624
subst 23617 23618 0 23623 23625
intro 23626
gen 23627
mp 23609 23615 23628
mp 50 23605 23629
intro 23630
= 113 25
imp 23632 6040
= 128 8
imp 23634 21963
all 23635
spec 40 17 2185
spec 23636 5 23637
spec 23633 1 23638
= 135 1
= 22526 1
spec 14 5 19518
subst 23641 13 8 23642 2185
subst 23640 42 8 23643 22562
mp 36 23639 23644
intro 23645
gen 23646
gen 23647
gen 23648
mp 47 23631 23649
intro 23650
+ 17 193
= 23652 22235
imp 23653 37
imp 38 23654
all 23655
= 7164 4880
imp 23657 104
ind 38
subst 23198 4880 1 19525 2185
subst 4398 7164 1 23660 22485
intro 23661
mp 23658 23659 23662
= 22521 9
inj 25 8
law 23665
+ 112 6
= 23667 1
subst 23668 22235 9 22253 2185
= 1 23667
addS 17 1
law 23671
refl 23652
law 23673
subst 23670 23652 22521 23672 23674
subst 22524 23652 9 23669 23675
mp 23664 23666 23676
mp 36 2185 23677
intro 23678
intro 23679
gen 23680
mp 23656 23663 23681
gen 23682
gen 23683
mp 41 23651 23684
intro 23685
+ 112 18
= 23687 1
+ 8666 5
= 23689 1
+ 16990 1
+ 17 112
+ 23692 1
= 23693 17679
spec 16940 17 16941
spec 23694 1 23695
= 23689 13
spec 14902 5 14903
refl 19
law 23699
subst 23697 18 16990 23698 23700
subst 23690 23691 31 23696 23701
= 1 23689
+ 8666 1
= 23704 17678
spec 10045 5 10046
spec 23705 1 23706
subst 23703 19 20 23707 23700
subst 23688 19 31 23702 23708
gen 23709
gen 23710
gen 23711
mp 35 23686 23712
intro 23713
+ 17 13
+ 135 17
= 1 23716
spec 10045 1 10046
spec 16939 5 23718
refl 26
law 23720
subst 23717 26 23715 23719 23721
= 23687 113
refl 20
law 23724
subst 23723 8 13 17220 23725
subst 23688 23715 26 23722 23726
subst 23690 20 26 23727 23707
gen 23728
gen 23729
gen 23730
mp 30 23714 23731
intro 23732
+ 18 193
+ 17 22235
= 23734 23735
imp 21 23736
all 23737
+ 8 0
+ 5 4880
= 23739 23740
ind 21
+ 18 0
= 23743 1
= 18 25
= 1 7164
refl 4880
law 23747
subst 23746 4880 1 19525 23748
subst 23745 1 4880 23749 6974
add0 8
law 23751
subst 23744 8 23740 23750 23752
mp 23741 23742 23753
+ 8666 6
= 23755 1
s 19
s 23689
= 23758 1
s 20
s 23687
= 23761 1
+ 17 9
+ 112 22248
= 23764 113
refl 23763
law 23766
subst 23765 9 22235 22256 23767
= 1 23764
addS 17 8
law 23770
subst 23769 23763 23760 23771 23767
subst 23762 23763 23735 23768 23772
= 23758 193
refl 23757
law 23775
subst 23774 19 20 2185 23776
subst 23759 23760 23735 23773 23777
addS 18 1
law 23779
subst 23756 23757 23735 23778 23780
intro 23781
gen 23782
mp 23738 23754 23783
gen 23784
gen 23785
mp 24 23733 23786
intro 23787
= 22235 19465
imp 14 23789
all 23790
= 4880 2
ind 14
= 1 13611
refl 2
law 23795
subst 23794 2 1 23218 23796
subst 21909 1 2 23797 19525
mp 23792 23793 23798
s 13
= 1 19468
spec 11 1 2185
spec 10 5 23802
subst 23801 19465 23800 23803 19537
= 22248 193
refl 9
law 23806
subst 23805 8 13 2185 23807
subst 22249 23800 19465 23804 23808
subst 22481 9 19465 23809 22253
intro 23810
gen 23811
mp 23791 23799 23812
gen 23813
mp 16 23788 23814
intro 23815
+ 6 193
s 22235
= 23817 23818
imp 10 23819
all 23820
+ 193 0
= 23822 19522
ind 10
+ 6 0
= 23825 1
subst 22423 1 4880 23749 22445
add0 193
law 23828
subst 23826 193 19522 23827 23829
mp 23823 23824 23830
+ 168 6
= 23832 1
s 7
s 19471
= 23835 1
s 9
s 22248
= 23838 193
refl 23837
law 23840
subst 23839 9 22235 22256 23841
= 23835 193
refl 23834
law 23844
subst 23843 7 9 2185 23845
subst 23836 23837 23818 23842 23846
addS 6 1
law 23848
subst 23833 23834 23818 23847 23849
intro 23850
gen 23851
mp 23821 23831 23852
gen 23853
mp 12 23816 23854
intro 23855
+ 0 193
= 23857 193
imp 3 23858
all 23859
+ 0 0
= 23861 0
ind 3
mp 23862 23863 7070
+ 0 6
= 23865 1
s 2
s 13611
= 23868 193
refl 23867
law 23870
subst 23869 2 1 2185 23871
addS 0 1
law 23873
subst 23866 23867 193 23872 23874
intro 23875
gen 23876
mp 23860 23864 23877
mp 4 23856 23878"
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
noncomputable def part12 := take Peanis.Theory.pa part11.rest 2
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
    (link Peanis.Theory.pa target part11.rest 2 result12 bodyOk)))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, ((((((((∀ n10 : Nat, (((n4 + n10) = n2) → False)) → False) → ((n4 + n6) = n2)) → ((((∀ n10 : Nat, (((n2 + n10) = n4) → False)) → False) → (n6 = 0)) → False)) → False) → (((((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n4) * n1))) + n7)) → False)) → False) → False)) → False) → ((((((((∀ n10 : Nat, ((((Nat.succ n2) + n10) = n4) → False)) → False) → (n8 = 0)) → ((((∀ n10 : Nat, (((n4 + n10) = n2) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((((n4 + n10) = n2) → (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n2) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n11) + n16) = (Nat.succ ((Nat.succ n2) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n2) * n15))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n4) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n12) + n16) = (Nat.succ ((Nat.succ n4) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n4) * n15))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n10) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n10) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n10) * n15))) + n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n12 * n13) * n8) = n11) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n6) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ (n13 * n3)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * n3))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n5 = ((n7 * n8) * n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, ((((∃ n10 : Nat, ((n4 + n10) = n2)) → ((n4 + n6) = n2)) ∧ ((∃ n10 : Nat, ((n2 + n10) = n4)) → (n6 = 0))) ∧ (((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n4) * n1))) + n7)))) ∧ ((((∃ n10 : Nat, (((Nat.succ n2) + n10) = n4)) → (n8 = 0)) ∧ ((∃ n10 : Nat, ((n4 + n10) = n2)) → (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (((n4 + n10) = n2) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n2)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n11) + n16) = (Nat.succ ((Nat.succ n2) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n2) * n15))) + n11)))))))) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n4)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n12) + n16) = (Nat.succ ((Nat.succ n4) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n4) * n15))) + n12)))))))) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n10)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n10) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n10) * n15))) + n13)))))))) ∧ (((n12 * n13) * n8) = n11))))))))))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n6)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ (n13 * n3)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * n3))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)))))))) ∧ (n5 = ((n7 * n8) * n9)))))))))))))))) :=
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
