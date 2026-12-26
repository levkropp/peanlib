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
s 44
v n11
* 66 67
s 68
= 50 69
imp 70 8
all 71
imp 72 8
v n12
* 2 69
+ 75 12
= 74 76
imp 77 8
all 78
imp 79 8
imp 80 8
imp 73 81
imp 82 8
v n10
s 84
+ 85 2
= 86 44
imp 87 8
all 88
imp 89 8
= 2 0
imp 90 91
+ 44 2
= 93 84
imp 94 8
all 95
imp 96 8
v n8
+ 98 22
v n13
= 99 100
s 1
+ 102 2
= 103 6
imp 104 8
all 105
imp 106 8
+ 13 1
= 12 108
imp 109 8
all 110
imp 111 8
imp 112 8
imp 107 113
imp 114 8
v n18
= 50 116
imp 117 8
all 118
imp 119 8
* 49 22
s 121
= 43 122
imp 123 8
all 124
imp 125 8
* 2 122
+ 127 4
= 25 128
imp 129 8
all 130
imp 131 8
imp 132 8
imp 126 133
imp 134 8
* 49 4
s 136
+ 137 2
s 49
* 139 22
s 140
= 138 141
imp 142 8
all 143
imp 144 8
* 2 141
+ 146 136
= 25 147
imp 148 8
all 149
imp 150 8
imp 151 8
imp 145 152
imp 153 8
imp 135 154
imp 120 155
all 156
all 157
+ 66 2
v n16
s 160
* 161 4
s 162
= 159 163
imp 164 8
all 165
imp 166 8
* 2 163
+ 168 44
= 12 169
imp 170 8
all 171
imp 172 8
imp 173 8
imp 167 174
imp 175 8
imp 176 8
imp 158 177
imp 178 8
imp 179 8
imp 115 180
imp 181 8
imp 182 8
all 183
imp 184 8
imp 185 8
all 186
imp 187 8
= 50 100
imp 189 8
all 190
imp 191 8
imp 192 155
all 193
all 194
+ 26 2
s 67
* 197 4
s 198
= 196 199
imp 200 8
all 201
imp 202 8
* 2 199
+ 204 25
= 12 205
imp 206 8
all 207
imp 208 8
imp 209 8
imp 203 210
imp 211 8
imp 212 8
imp 195 213
imp 214 8
imp 215 8
imp 115 216
imp 217 8
imp 218 8
all 219
imp 220 8
imp 221 8
all 222
imp 223 8
= 50 98
imp 225 8
all 226
imp 227 8
imp 228 155
all 229
all 230
v n6
s 232
* 233 4
s 234
= 24 235
imp 236 8
all 237
imp 238 8
* 2 235
+ 240 22
= 12 241
imp 242 8
all 243
imp 244 8
imp 245 8
imp 239 246
imp 247 8
imp 248 8
imp 231 249
imp 250 8
imp 251 8
imp 115 252
imp 253 8
imp 254 8
all 255
imp 256 8
imp 257 8
all 258
imp 259 8
* 4 2
* 261 25
= 262 12
imp 263 8
imp 260 264
imp 265 8
imp 266 8
imp 224 267
imp 268 8
imp 269 8
imp 188 270
imp 271 8
imp 272 8
imp 101 273
imp 274 8
imp 275 8
all 276
imp 277 8
imp 278 8
all 279
imp 280 8
imp 281 8
all 282
imp 283 8
imp 284 8
all 285
imp 286 8
imp 97 287
imp 288 8
imp 92 289
imp 290 8
= 12 261
imp 292 8
imp 291 293
imp 294 8
imp 295 8
imp 83 296
imp 297 8
imp 298 8
all 299
imp 300 8
imp 301 8
all 302
imp 303 8
+ 12 4
s 305
+ 306 2
s 23
* 308 25
s 309
= 307 310
imp 311 8
all 312
imp 313 8
* 2 310
+ 315 305
= 44 316
imp 317 8
all 318
imp 319 8
imp 320 8
imp 314 321
imp 322 8
imp 323 8
imp 304 324
imp 325 8
imp 326 8
imp 65 327
imp 328 8
imp 329 8
all 330
imp 331 8
imp 332 8
all 333
imp 334 8
imp 48 335
all 336
imp 337 8
imp 41 338
imp 339 8
imp 340 8
imp 21 341
imp 342 8
imp 343 8
all 344
imp 345 8
imp 346 8
all 347
imp 348 8
imp 349 8
all 350
imp 351 8
all 352
all 353
all 354
all 355
+ 22 98
s 357
+ 358 2
= 359 84
imp 360 8
all 361
imp 362 8
+ 98 2
v n15
= 364 365
imp 366 8
all 367
imp 368 8
v n7
+ 370 25
v n14
= 371 372
imp 369 373
+ 365 2
= 375 98
imp 376 8
all 377
imp 378 8
= 25 0
imp 379 380
imp 381 8
imp 374 382
imp 383 8
s 365
+ 385 2
= 386 98
imp 387 8
all 388
imp 389 8
= 22 0
imp 390 391
+ 67 22
= 393 116
v n23
= 50 395
imp 396 8
all 397
imp 398 8
imp 399 155
all 400
all 401
v n21
s 403
* 404 4
s 405
= 159 406
imp 407 8
all 408
imp 409 8
* 2 406
+ 411 44
= 12 412
imp 413 8
all 414
imp 415 8
imp 416 8
imp 410 417
imp 418 8
imp 419 8
imp 402 420
imp 421 8
imp 422 8
imp 115 423
imp 424 8
imp 425 8
all 426
imp 427 8
imp 428 8
all 429
imp 430 8
= 50 160
imp 432 8
all 433
imp 434 8
imp 435 155
all 436
all 437
s 372
* 439 4
s 440
= 196 441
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
imp 115 458
imp 459 8
imp 460 8
all 461
imp 462 8
imp 463 8
all 464
imp 465 8
* 261 370
= 467 12
imp 468 8
imp 260 469
imp 470 8
imp 471 8
imp 466 472
imp 473 8
imp 474 8
imp 431 475
imp 476 8
imp 477 8
imp 394 478
imp 479 8
imp 480 8
all 481
imp 482 8
imp 483 8
all 484
imp 485 8
imp 486 8
all 487
imp 488 8
imp 489 8
all 490
imp 491 8
imp 369 492
imp 493 8
imp 392 494
imp 495 8
= 159 100
imp 497 8
all 498
imp 499 8
= 12 0
imp 500 501
+ 100 2
= 503 44
imp 504 8
all 505
imp 506 8
+ 160 22
= 508 98
= 159 199
imp 510 8
all 511
imp 512 8
+ 204 44
= 12 514
imp 515 8
all 516
imp 517 8
imp 518 8
imp 513 519
imp 520 8
imp 521 8
imp 195 522
imp 523 8
imp 524 8
imp 115 525
imp 526 8
imp 527 8
all 528
imp 529 8
imp 530 8
all 531
imp 532 8
= 50 403
imp 534 8
all 535
imp 536 8
imp 537 155
all 538
all 539
v n19
s 541
* 542 4
s 543
= 196 544
imp 545 8
all 546
imp 547 8
* 2 544
+ 549 25
= 12 550
imp 551 8
all 552
imp 553 8
imp 554 8
imp 548 555
imp 556 8
imp 557 8
imp 540 558
imp 559 8
imp 560 8
imp 115 561
imp 562 8
imp 563 8
all 564
imp 565 8
imp 566 8
all 567
imp 568 8
* 261 232
= 570 12
imp 571 8
imp 260 572
imp 573 8
imp 574 8
imp 569 575
imp 576 8
imp 577 8
imp 533 578
imp 579 8
imp 580 8
imp 509 581
imp 582 8
imp 583 8
all 584
imp 585 8
imp 586 8
all 587
imp 588 8
imp 589 8
all 590
imp 591 8
imp 592 8
all 593
imp 594 8
imp 507 595
imp 596 8
imp 502 597
imp 598 8
v n17
= 50 600
imp 601 8
all 602
imp 603 8
* 4 116
s 605
+ 606 2
= 607 141
imp 608 8
all 609
imp 610 8
+ 146 605
= 25 612
imp 613 8
all 614
imp 615 8
imp 616 8
imp 611 617
imp 618 8
imp 135 619
imp 604 620
all 621
all 622
* 385 4
s 624
= 196 625
imp 626 8
all 627
imp 628 8
* 2 625
+ 630 25
= 12 631
imp 632 8
all 633
imp 634 8
imp 635 8
imp 629 636
imp 637 8
imp 638 8
imp 623 639
imp 640 8
imp 641 8
imp 115 642
imp 643 8
imp 644 8
all 645
imp 646 8
imp 647 8
all 648
imp 649 8
s 98
* 651 160
s 652
= 43 653
imp 654 8
all 655
imp 656 8
* 2 653
+ 658 4
= 600 659
imp 660 8
all 661
imp 662 8
imp 663 8
imp 657 664
imp 665 8
* 22 12
* 667 4
* 668 2
= 44 669
imp 670 8
imp 666 671
imp 672 8
imp 673 8
imp 650 674
imp 675 8
imp 676 8
imp 599 677
imp 678 8
imp 679 8
imp 496 680
imp 681 8
imp 682 8
imp 384 683
imp 684 8
imp 685 8
all 686
imp 687 8
imp 688 8
all 689
imp 690 8
imp 691 8
all 692
imp 693 8
imp 694 8
all 695
imp 696 8
imp 697 8
all 698
imp 699 8
imp 363 700
imp 363 8
imp 702 91
imp 703 8
imp 701 704
imp 705 8
imp 706 324
imp 707 8
imp 708 8
imp 65 709
imp 710 8
imp 711 8
all 712
imp 713 8
imp 714 8
all 715
imp 716 8
imp 48 717
all 718
imp 719 8
imp 41 720
imp 721 8
imp 722 8
imp 21 723
imp 724 8
imp 725 8
all 726
imp 727 8
imp 728 8
all 729
imp 730 8
imp 731 8
all 732
imp 733 8
all 734
all 735
all 736
all 737
all 738
all 739
+ 22 12
= 741 44
* 651 4
s 743
= 196 744
imp 745 8
all 746
imp 747 8
* 2 744
+ 749 25
= 12 750
imp 751 8
all 752
imp 753 8
imp 754 8
imp 748 755
imp 756 8
v n9
= 43 758
imp 759 8
all 760
imp 761 8
+ 22 758
s 763
+ 764 2
= 765 67
imp 766 8
all 767
imp 768 8
= 364 160
imp 770 8
all 771
imp 772 8
= 371 365
imp 773 774
+ 160 2
= 776 98
imp 777 8
all 778
imp 779 8
imp 780 380
imp 781 8
imp 775 782
imp 783 8
+ 161 2
= 785 98
imp 786 8
all 787
imp 788 8
imp 789 391
= 393 541
v n24
= 50 792
imp 793 8
all 794
imp 795 8
imp 796 155
all 797
all 798
v n22
s 800
* 801 4
s 802
= 159 803
imp 804 8
all 805
imp 806 8
* 2 803
+ 808 44
= 12 809
imp 810 8
all 811
imp 812 8
imp 813 8
imp 807 814
imp 815 8
imp 816 8
imp 799 817
imp 818 8
imp 819 8
imp 115 820
imp 821 8
imp 822 8
all 823
imp 824 8
imp 825 8
all 826
imp 827 8
imp 828 475
imp 829 8
imp 830 8
imp 791 831
imp 832 8
imp 833 8
all 834
imp 835 8
imp 836 8
all 837
imp 838 8
imp 839 8
all 840
imp 841 8
imp 842 8
all 843
imp 844 8
imp 773 845
imp 846 8
imp 790 847
imp 848 8
= 159 372
imp 850 8
all 851
imp 852 8
imp 853 501
+ 372 2
= 855 44
imp 856 8
all 857
imp 858 8
+ 600 22
= 860 98
= 50 800
imp 862 8
all 863
imp 864 8
imp 865 155
all 866
all 867
v n20
s 869
* 870 4
s 871
= 196 872
imp 873 8
all 874
imp 875 8
* 2 872
+ 877 25
= 12 878
imp 879 8
all 880
imp 881 8
imp 882 8
imp 876 883
imp 884 8
imp 885 8
imp 868 886
imp 887 8
imp 888 8
imp 115 889
imp 890 8
imp 891 8
all 892
imp 893 8
imp 894 8
all 895
imp 896 8
imp 897 575
imp 898 8
imp 899 8
imp 533 900
imp 901 8
imp 902 8
imp 861 903
imp 904 8
imp 905 8
all 906
imp 907 8
imp 908 8
all 909
imp 910 8
imp 911 8
all 912
imp 913 8
imp 914 8
all 915
imp 916 8
imp 859 917
imp 918 8
imp 854 919
imp 920 8
* 4 541
s 922
+ 923 2
= 924 141
imp 925 8
all 926
imp 927 8
+ 146 922
= 25 929
imp 930 8
all 931
imp 932 8
imp 933 8
imp 928 934
imp 935 8
imp 135 936
imp 120 937
all 938
all 939
= 196 163
imp 941 8
all 942
imp 943 8
+ 168 25
= 12 945
imp 946 8
all 947
imp 948 8
imp 949 8
imp 944 950
imp 951 8
imp 952 8
imp 940 953
imp 954 8
imp 955 8
imp 115 956
imp 957 8
imp 958 8
all 959
imp 960 8
imp 961 8
all 962
imp 963 8
* 651 600
s 965
= 43 966
imp 967 8
all 968
imp 969 8
* 2 966
+ 971 4
= 116 972
imp 973 8
all 974
imp 975 8
imp 976 8
imp 970 977
imp 978 8
imp 979 671
imp 980 8
imp 981 8
imp 964 982
imp 983 8
imp 984 8
imp 921 985
imp 986 8
imp 987 8
imp 849 988
imp 989 8
imp 990 8
imp 784 991
imp 992 8
imp 993 8
all 994
imp 995 8
imp 996 8
all 997
imp 998 8
imp 999 8
all 1000
imp 1001 8
imp 1002 8
all 1003
imp 1004 8
imp 1005 8
all 1006
imp 1007 8
imp 769 1008
imp 769 8
imp 1010 91
imp 1011 8
imp 1009 1012
imp 1013 8
imp 1014 324
imp 1015 8
imp 1016 8
imp 65 1017
imp 1018 8
imp 1019 8
all 1020
imp 1021 8
imp 1022 8
all 1023
imp 1024 8
imp 762 1025
all 1026
imp 1027 8
imp 757 1028
imp 1029 8
imp 1030 8
imp 21 1031
imp 1032 8
imp 1033 8
all 1034
imp 1035 8
imp 1036 8
all 1037
imp 1038 8
* 66 4
s 1040
= 24 1041
imp 1042 8
all 1043
imp 1044 8
* 2 1041
+ 1046 22
= 12 1047
imp 1048 8
all 1049
imp 1050 8
imp 1051 8
imp 1045 1052
imp 1053 8
= 43 232
imp 1055 8
all 1056
imp 1057 8
imp 1058 1025
all 1059
imp 1060 8
imp 1054 1061
imp 1062 8
imp 1063 8
imp 21 1064
imp 1065 8
imp 1066 8
all 1067
imp 1068 8
imp 1069 8
all 1070
imp 1071 8
= 4 2
imp 1072 1073
imp 1039 1074
imp 742 1075
all 1076
all 1077
all 1078
all 1079
all 1080
all 1081
all 1082
all 1083
+ 44 25
= 1085 370
+ 651 2
= 1087 232
imp 1088 8
all 1089
imp 1090 8
imp 1091 391
+ 232 2
= 1093 98
imp 1094 8
all 1095
imp 1096 8
+ 758 22
= 1098 67
= 159 441
imp 1100 8
all 1101
imp 1102 8
+ 446 44
= 12 1104
imp 1105 8
all 1106
imp 1107 8
imp 1108 8
imp 1103 1109
imp 1110 8
imp 1111 8
imp 438 1112
imp 1113 8
imp 1114 8
imp 115 1115
imp 1116 8
imp 1117 8
all 1118
imp 1119 8
imp 1120 8
all 1121
imp 1122 8
= 50 372
imp 1124 8
all 1125
imp 1126 8
imp 1127 155
all 1128
all 1129
s 74
* 1131 4
s 1132
= 196 1133
imp 1134 8
all 1135
imp 1136 8
* 2 1133
+ 1138 25
= 12 1139
imp 1140 8
all 1141
imp 1142 8
imp 1143 8
imp 1137 1144
imp 1145 8
imp 1146 8
imp 1130 1147
imp 1148 8
imp 1149 8
imp 115 1150
imp 1151 8
imp 1152 8
all 1153
imp 1154 8
imp 1155 8
all 1156
imp 1157 8
imp 1158 472
imp 1159 8
imp 1160 8
imp 1123 1161
imp 1162 8
imp 1163 8
imp 1099 1164
imp 1165 8
imp 1166 8
all 1167
imp 1168 8
imp 1169 8
all 1170
imp 1171 8
imp 1172 8
all 1173
imp 1174 8
imp 1175 8
all 1176
imp 1177 8
imp 1097 1178
imp 1179 8
imp 1092 1180
imp 1181 8
= 50 84
imp 1183 8
all 1184
imp 1185 8
* 4 67
s 1187
+ 1188 2
= 1189 141
imp 1190 8
all 1191
imp 1192 8
+ 146 1187
= 25 1194
imp 1195 8
all 1196
imp 1197 8
imp 1198 8
imp 1193 1199
imp 1200 8
imp 135 1201
imp 1186 1202
all 1203
all 1204
= 159 744
imp 1206 8
all 1207
imp 1208 8
+ 749 44
= 12 1210
imp 1211 8
all 1212
imp 1213 8
imp 1214 8
imp 1209 1215
imp 1216 8
imp 1217 8
imp 1205 1218
imp 1219 8
imp 1220 8
imp 115 1221
imp 1222 8
imp 1223 8
all 1224
imp 1225 8
imp 1226 8
all 1227
imp 1228 8
s 370
* 1230 4
s 1231
= 196 1232
imp 1233 8
all 1234
imp 1235 8
* 2 1232
+ 1237 25
= 12 1238
imp 1239 8
all 1240
imp 1241 8
imp 1242 8
imp 1236 1243
imp 1244 8
= 43 98
imp 1246 8
all 1247
imp 1248 8
+ 22 67
s 1250
+ 1251 2
= 1252 100
imp 1253 8
all 1254
imp 1255 8
= 364 116
imp 1257 8
all 1258
imp 1259 8
= 371 600
imp 1260 1261
+ 116 2
= 1263 98
imp 1264 8
all 1265
imp 1266 8
imp 1267 380
imp 1268 8
imp 1262 1269
imp 1270 8
s 116
+ 1272 2
= 1273 98
imp 1274 8
all 1275
imp 1276 8
imp 1277 391
= 393 403
v n26
= 50 1280
imp 1281 8
all 1282
imp 1283 8
imp 1284 155
all 1285
all 1286
s 792
* 1288 4
s 1289
= 159 1290
imp 1291 8
all 1292
imp 1293 8
* 2 1290
+ 1295 44
= 12 1296
imp 1297 8
all 1298
imp 1299 8
imp 1300 8
imp 1294 1301
imp 1302 8
imp 1303 8
imp 1287 1304
imp 1305 8
imp 1306 8
imp 115 1307
imp 1308 8
imp 1309 8
all 1310
imp 1311 8
imp 1312 8
all 1313
imp 1314 8
imp 1315 475
imp 1316 8
imp 1317 8
imp 1279 1318
imp 1319 8
imp 1320 8
all 1321
imp 1322 8
imp 1323 8
all 1324
imp 1325 8
imp 1326 8
all 1327
imp 1328 8
imp 1329 8
all 1330
imp 1331 8
imp 1260 1332
imp 1333 8
imp 1278 1334
imp 1335 8
= 159 160
imp 1337 8
all 1338
imp 1339 8
imp 1340 501
= 776 44
imp 1342 8
all 1343
imp 1344 8
+ 541 22
= 1346 98
= 196 803
imp 1348 8
all 1349
imp 1350 8
+ 808 25
= 12 1352
imp 1353 8
all 1354
imp 1355 8
imp 1356 8
imp 1351 1357
imp 1358 8
imp 1359 8
imp 799 1360
imp 1361 8
imp 1362 8
imp 115 1363
imp 1364 8
imp 1365 8
all 1366
imp 1367 8
imp 1368 8
all 1369
imp 1370 8
imp 1371 575
imp 1372 8
imp 1373 8
imp 533 1374
imp 1375 8
imp 1376 8
imp 1347 1377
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
imp 1388 8
all 1389
imp 1390 8
imp 1345 1391
imp 1392 8
imp 1341 1393
imp 1394 8
= 50 869
imp 1396 8
all 1397
imp 1398 8
* 4 403
s 1400
+ 1401 2
= 1402 141
imp 1403 8
all 1404
imp 1405 8
+ 146 1400
= 25 1407
imp 1408 8
all 1409
imp 1410 8
imp 1411 8
imp 1406 1412
imp 1413 8
imp 135 1414
imp 1399 1415
all 1416
all 1417
* 1272 4
s 1419
= 196 1420
imp 1421 8
all 1422
imp 1423 8
* 2 1420
+ 1425 25
= 12 1426
imp 1427 8
all 1428
imp 1429 8
imp 1430 8
imp 1424 1431
imp 1432 8
imp 1433 8
imp 1418 1434
imp 1435 8
imp 1436 8
imp 115 1437
imp 1438 8
imp 1439 8
all 1440
imp 1441 8
imp 1442 8
all 1443
imp 1444 8
* 651 541
s 1446
= 43 1447
imp 1448 8
all 1449
imp 1450 8
* 2 1447
+ 1452 4
= 869 1453
imp 1454 8
all 1455
imp 1456 8
imp 1457 8
imp 1451 1458
imp 1459 8
imp 1460 671
imp 1461 8
imp 1462 8
imp 1445 1463
imp 1464 8
imp 1465 8
imp 1395 1466
imp 1467 8
imp 1468 8
imp 1336 1469
imp 1470 8
imp 1471 8
imp 1271 1472
imp 1473 8
imp 1474 8
all 1475
imp 1476 8
imp 1477 8
all 1478
imp 1479 8
imp 1480 8
all 1481
imp 1482 8
imp 1483 8
all 1484
imp 1485 8
imp 1486 8
all 1487
imp 1488 8
imp 1256 1489
imp 1256 8
imp 1491 91
imp 1492 8
imp 1490 1493
imp 1494 8
imp 1495 324
imp 1496 8
imp 1497 8
imp 65 1498
imp 1499 8
imp 1500 8
all 1501
imp 1502 8
imp 1503 8
all 1504
imp 1505 8
imp 1249 1506
all 1507
imp 1508 8
imp 1245 1509
imp 1510 8
imp 1511 8
imp 21 1512
imp 1513 8
imp 1514 8
all 1515
imp 1516 8
imp 1517 8
all 1518
imp 1519 8
= 24 1232
imp 1521 8
all 1522
imp 1523 8
+ 1237 22
= 12 1525
imp 1526 8
all 1527
imp 1528 8
imp 1529 8
imp 1524 1530
imp 1531 8
* 66 160
s 1533
= 50 1534
imp 1535 8
all 1536
imp 1537 8
* 2 1534
+ 1539 12
= 600 1540
imp 1541 8
all 1542
imp 1543 8
imp 1544 8
imp 1538 1545
imp 1546 8
+ 1131 2
= 1548 44
imp 1549 8
all 1550
imp 1551 8
imp 1552 91
= 93 74
imp 1554 8
all 1555
imp 1556 8
= 99 365
imp 1399 155
all 1559
all 1560
= 159 1420
imp 1562 8
all 1563
imp 1564 8
+ 1425 44
= 12 1566
imp 1567 8
all 1568
imp 1569 8
imp 1570 8
imp 1565 1571
imp 1572 8
imp 1573 8
imp 1561 1574
imp 1575 8
imp 1576 8
imp 115 1577
imp 1578 8
imp 1579 8
all 1580
imp 1581 8
imp 1582 8
all 1583
imp 1584 8
imp 1585 270
imp 1586 8
imp 1587 8
imp 1558 1588
imp 1589 8
imp 1590 8
all 1591
imp 1592 8
imp 1593 8
all 1594
imp 1595 8
imp 1596 8
all 1597
imp 1598 8
imp 1599 8
all 1600
imp 1601 8
imp 1557 1602
imp 1603 8
imp 1553 1604
imp 1605 8
imp 1606 293
imp 1607 8
imp 1608 8
imp 1547 1609
imp 1610 8
imp 1611 8
all 1612
imp 1613 8
imp 1614 8
all 1615
imp 1616 8
imp 1617 324
imp 1618 8
imp 1619 8
imp 65 1620
imp 1621 8
imp 1622 8
all 1623
imp 1624 8
imp 1625 8
all 1626
imp 1627 8
imp 1249 1628
all 1629
imp 1630 8
imp 1532 1631
imp 1632 8
imp 1633 8
imp 21 1634
imp 1635 8
imp 1636 8
all 1637
imp 1638 8
imp 1639 8
all 1640
imp 1641 8
* 667 2
= 4 1643
imp 1642 1644
imp 1520 1645
imp 1229 1646
imp 1182 1647
imp 1086 1648
all 1649
all 1650
all 1651
all 1652
all 1653
all 1654
all 1655
all 1656
all 1657
all 1658
= 159 1230
imp 1660 8
all 1661
imp 1662 8
+ 22 2
= 1664 85
imp 1665 8
all 1666
imp 1667 8
= 196 1041
imp 1669 8
all 1670
imp 1671 8
+ 1046 25
= 12 1673
imp 1674 8
all 1675
imp 1676 8
imp 1677 8
imp 1672 1678
imp 1679 8
* 66 869
s 1681
= 50 1682
imp 1683 8
all 1684
imp 1685 8
* 2 1682
+ 1687 12
= 403 1688
imp 1689 8
all 1690
imp 1691 8
imp 1692 8
imp 1686 1693
imp 1694 8
imp 1695 296
imp 1696 8
imp 1697 8
all 1698
imp 1699 8
imp 1700 8
all 1701
imp 1702 8
imp 1703 324
imp 1704 8
imp 1705 8
imp 65 1706
imp 1707 8
imp 1708 8
all 1709
imp 1710 8
imp 1711 8
all 1712
imp 1713 8
imp 1058 1714
all 1715
imp 1716 8
imp 1680 1717
imp 1718 8
imp 1719 8
imp 21 1720
imp 1721 8
imp 1722 8
all 1723
imp 1724 8
imp 1725 8
all 1726
imp 1727 8
* 66 116
s 1729
= 50 1730
imp 1731 8
all 1732
imp 1733 8
* 2 1730
+ 1735 12
= 541 1736
imp 1737 8
all 1738
imp 1739 8
imp 1740 8
imp 1734 1741
imp 1742 8
imp 1743 296
imp 1744 8
imp 1745 8
all 1746
imp 1747 8
imp 1748 8
all 1749
imp 1750 8
imp 1751 324
imp 1752 8
imp 1753 8
imp 65 1754
imp 1755 8
imp 1756 8
all 1757
imp 1758 8
imp 1759 8
all 1760
imp 1761 8
imp 1058 1762
all 1763
imp 1764 8
imp 1054 1765
imp 1766 8
imp 1767 8
imp 21 1768
imp 1769 8
imp 1770 8
all 1771
imp 1772 8
imp 1773 8
all 1774
imp 1775 8
* 12 232
+ 2 1777
= 4 1778
imp 1776 1779
imp 1728 1780
imp 1668 1781
all 1782
all 1783
all 1784
s 758
+ 1786 2
= 1787 370
imp 1788 8
all 1789
imp 1790 8
= 4 0
imp 1791 1792
+ 370 2
= 1794 758
imp 1795 8
all 1796
imp 1797 8
+ 84 22
= 1799 74
imp 604 155
all 1801
all 1802
= 159 625
imp 1804 8
all 1805
imp 1806 8
+ 630 44
= 12 1808
imp 1809 8
all 1810
imp 1811 8
imp 1812 8
imp 1807 1813
imp 1814 8
imp 1815 8
imp 1803 1816
imp 1817 8
imp 1818 8
imp 115 1819
imp 1820 8
imp 1821 8
all 1822
imp 1823 8
imp 1824 8
all 1825
imp 1826 8
= 50 365
imp 1828 8
all 1829
imp 1830 8
imp 1831 155
all 1832
all 1833
s 100
* 1835 4
s 1836
= 196 1837
imp 1838 8
all 1839
imp 1840 8
* 2 1837
+ 1842 25
= 12 1843
imp 1844 8
all 1845
imp 1846 8
imp 1847 8
imp 1841 1848
imp 1849 8
imp 1850 8
imp 1834 1851
imp 1852 8
imp 1853 8
imp 115 1854
imp 1855 8
imp 1856 8
all 1857
imp 1858 8
imp 1859 8
all 1860
imp 1861 8
* 261 44
= 1863 12
imp 1864 8
imp 260 1865
imp 1866 8
imp 1867 8
imp 1862 1868
imp 1869 8
imp 1870 8
imp 1827 1871
imp 1872 8
imp 1873 8
imp 1800 1874
imp 1875 8
imp 1876 8
all 1877
imp 1878 8
imp 1879 8
all 1880
imp 1881 8
imp 1882 8
all 1883
imp 1884 8
imp 1885 8
all 1886
imp 1887 8
imp 1798 1888
imp 1889 8
imp 1793 1890
imp 1891 8
= 50 67
imp 1893 8
all 1894
imp 1895 8
* 4 74
s 1897
+ 1898 2
= 1899 141
imp 1900 8
all 1901
imp 1902 8
+ 146 1897
= 25 1904
imp 1905 8
all 1906
imp 1907 8
imp 1908 8
imp 1903 1909
imp 1910 8
imp 135 1911
imp 1896 1912
all 1913
all 1914
* 1786 4
s 1916
= 24 1917
imp 1918 8
all 1919
imp 1920 8
* 2 1917
+ 1922 22
= 12 1923
imp 1924 8
all 1925
imp 1926 8
imp 1927 8
imp 1921 1928
imp 1929 8
imp 1930 8
imp 1915 1931
imp 1932 8
imp 1933 8
imp 115 1934
imp 1935 8
imp 1936 8
all 1937
imp 1938 8
imp 1939 8
all 1940
imp 1941 8
imp 1942 293
imp 1943 8
imp 1944 8
imp 1892 1945
imp 1946 8
imp 1947 8
all 1948
imp 1949 8
imp 1950 8
all 1951
imp 1952 8
s 1786
* 1954 4
s 1955
= 159 1956
imp 1957 8
all 1958
imp 1959 8
* 2 1956
+ 1961 44
= 12 1962
imp 1963 8
all 1964
imp 1965 8
imp 1966 8
imp 1960 1967
imp 1968 8
= 43 85
imp 1970 8
all 1971
imp 1972 8
+ 22 84
s 1974
+ 1975 2
= 1976 1131
imp 1977 8
all 1978
imp 1979 8
s 600
= 364 1981
imp 1982 8
all 1983
imp 1984 8
= 371 161
imp 1985 1986
+ 1981 2
= 1988 98
imp 1989 8
all 1990
imp 1991 8
imp 1992 380
imp 1993 8
imp 1987 1994
imp 1995 8
s 1981
+ 1997 2
= 1998 98
imp 1999 8
all 2000
imp 2001 8
imp 2002 391
= 393 870
v n25
s 2005
= 50 2006
imp 2007 8
all 2008
imp 2009 8
imp 2010 155
all 2011
all 2012
s 395
s 2014
* 2015 4
s 2016
= 159 2017
imp 2018 8
all 2019
imp 2020 8
* 2 2017
+ 2022 44
= 12 2023
imp 2024 8
all 2025
imp 2026 8
imp 2027 8
imp 2021 2028
imp 2029 8
imp 2030 8
imp 2013 2031
imp 2032 8
imp 2033 8
imp 115 2034
imp 2035 8
imp 2036 8
all 2037
imp 2038 8
imp 2039 8
all 2040
imp 2041 8
imp 2042 475
imp 2043 8
imp 2044 8
imp 2004 2045
imp 2046 8
imp 2047 8
all 2048
imp 2049 8
imp 2050 8
all 2051
imp 2052 8
imp 2053 8
all 2054
imp 2055 8
imp 2056 8
all 2057
imp 2058 8
imp 1985 2059
imp 2060 8
imp 2003 2061
imp 2062 8
= 159 365
imp 2064 8
all 2065
imp 2066 8
imp 2067 501
= 375 44
imp 2069 8
all 2070
imp 2071 8
+ 116 22
= 2073 98
= 196 406
imp 2075 8
all 2076
imp 2077 8
+ 411 25
= 12 2079
imp 2080 8
all 2081
imp 2082 8
imp 2083 8
imp 2078 2084
imp 2085 8
imp 2086 8
imp 402 2087
imp 2088 8
imp 2089 8
imp 115 2090
imp 2091 8
imp 2092 8
all 2093
imp 2094 8
imp 2095 8
all 2096
imp 2097 8
imp 2098 575
imp 2099 8
imp 2100 8
imp 533 2101
imp 2102 8
imp 2103 8
imp 2074 2104
imp 2105 8
imp 2106 8
all 2107
imp 2108 8
imp 2109 8
all 2110
imp 2111 8
imp 2112 8
all 2113
imp 2114 8
imp 2115 8
all 2116
imp 2117 8
imp 2072 2118
imp 2119 8
imp 2068 2120
imp 2121 8
= 50 541
imp 2123 8
all 2124
imp 2125 8
* 4 869
s 2127
+ 2128 2
= 2129 141
imp 2130 8
all 2131
imp 2132 8
+ 146 2127
= 25 2134
imp 2135 8
all 2136
imp 2137 8
imp 2138 8
imp 2133 2139
imp 2140 8
imp 135 2141
imp 2126 2142
all 2143
all 2144
* 1981 4
s 2146
= 196 2147
imp 2148 8
all 2149
imp 2150 8
* 2 2147
+ 2152 25
= 12 2153
imp 2154 8
all 2155
imp 2156 8
imp 2157 8
imp 2151 2158
imp 2159 8
imp 2160 8
imp 2145 2161
imp 2162 8
imp 2163 8
imp 115 2164
imp 2165 8
imp 2166 8
all 2167
imp 2168 8
imp 2169 8
all 2170
imp 2171 8
* 651 869
s 2173
= 43 2174
imp 2175 8
all 2176
imp 2177 8
* 2 2174
+ 2179 4
= 403 2180
imp 2181 8
all 2182
imp 2183 8
imp 2184 8
imp 2178 2185
imp 2186 8
imp 2187 671
imp 2188 8
imp 2189 8
imp 2172 2190
imp 2191 8
imp 2192 8
imp 2122 2193
imp 2194 8
imp 2195 8
imp 2063 2196
imp 2197 8
imp 2198 8
imp 1996 2199
imp 2200 8
imp 2201 8
all 2202
imp 2203 8
imp 2204 8
all 2205
imp 2206 8
imp 2207 8
all 2208
imp 2209 8
imp 2210 8
all 2211
imp 2212 8
imp 2213 8
all 2214
imp 2215 8
imp 1980 2216
imp 1980 8
imp 2218 91
imp 2219 8
imp 2217 2220
imp 2221 8
imp 2222 324
imp 2223 8
imp 2224 8
imp 65 2225
imp 2226 8
imp 2227 8
all 2228
imp 2229 8
imp 2230 8
all 2231
imp 2232 8
imp 1973 2233
all 2234
imp 2235 8
imp 1969 2236
imp 2237 8
imp 2238 8
imp 21 2239
imp 2240 8
imp 2241 8
all 2242
imp 2243 8
imp 2244 8
all 2245
imp 2246 8
= 196 1956
imp 2248 8
all 2249
imp 2250 8
+ 1961 25
= 12 2252
imp 2253 8
all 2254
imp 2255 8
imp 2256 8
imp 2251 2257
imp 2258 8
* 651 116
s 2260
= 43 2261
imp 2262 8
all 2263
imp 2264 8
* 2 2261
+ 2266 4
= 541 2267
imp 2268 8
all 2269
imp 2270 8
imp 2271 8
imp 2265 2272
imp 2273 8
imp 2274 671
imp 2275 8
imp 2276 8
imp 2172 2277
imp 2278 8
imp 2279 8
imp 2122 2280
imp 2281 8
imp 2282 8
imp 2063 2283
imp 2284 8
imp 2285 8
imp 1996 2286
imp 2287 8
imp 2288 8
all 2289
imp 2290 8
imp 2291 8
all 2292
imp 2293 8
imp 2294 8
all 2295
imp 2296 8
imp 2297 8
all 2298
imp 2299 8
imp 2300 8
all 2301
imp 2302 8
imp 1980 2303
imp 2304 2220
imp 2305 8
imp 2306 324
imp 2307 8
imp 2308 8
imp 65 2309
imp 2310 8
imp 2311 8
all 2312
imp 2313 8
imp 2314 8
all 2315
imp 2316 8
imp 1973 2317
all 2318
imp 2319 8
imp 2259 2320
imp 2321 8
imp 2322 8
imp 21 2323
imp 2324 8
imp 2325 8
all 2326
imp 2327 8
imp 2328 8
all 2329
imp 2330 8
* 233 22
* 2332 2
+ 4 2333
= 12 2334
imp 2331 2335
imp 2247 2336
imp 1953 2337
imp 1785 2338
imp 1663 2339
all 2340
all 2341
all 2342
all 2343
all 2344
all 2345
all 2346
all 2347
all 2348
all 2349
all 2350
imp 1659 2351
imp 1084 2352
imp 740 2353
imp 356 2354"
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
* 310 1045
s 2169
= 169 2170
imp 2171 89
all 2172
imp 2173 89
* 1 2170
+ 2175 17
= 1166 2176
imp 2177 89
all 2178
imp 2179 89
imp 2180 89
imp 2174 2181
imp 2182 89
+ 1521 1
= 2184 248
imp 2185 89
all 2186
imp 2187 89
imp 2188 191
+ 248 1
= 2190 267
imp 2191 89
all 2192
imp 2193 89
+ 312 112
= 2195 1129
v n18
= 169 2197
imp 2198 89
all 2199
imp 2200 89
imp 2201 306
all 2202
all 2203
v n16
s 2205
* 2206 5
s 2207
= 311 2208
imp 2209 89
all 2210
imp 2211 89
* 1 2208
+ 2213 248
= 17 2214
imp 2215 89
all 2216
imp 2217 89
imp 2218 89
imp 2212 2219
imp 2220 89
imp 2221 89
imp 2204 2222
imp 2223 89
imp 2224 89
imp 266 2225
imp 2226 89
imp 2227 89
all 2228
imp 2229 89
imp 2230 89
all 2231
imp 2232 89
= 350 1488
imp 2234 89
all 2235
imp 2236 89
+ 1493 127
= 17 2238
imp 2239 89
all 2240
imp 2241 89
imp 2242 89
imp 2237 2243
imp 2244 89
imp 2245 89
imp 1485 2246
imp 2247 89
imp 2248 89
imp 266 2249
imp 2250 89
imp 2251 89
all 2252
imp 2253 89
imp 2254 89
all 2255
imp 2256 89
imp 2257 1628
imp 2258 89
imp 2259 89
imp 2233 2260
imp 2261 89
imp 2262 89
imp 2196 2263
imp 2264 89
imp 2265 89
all 2266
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
imp 2194 2277
imp 2278 89
imp 2189 2279
imp 2280 89
= 17 59
imp 2282 89
imp 2281 2283
imp 2284 89
imp 2285 89
imp 2183 2286
imp 2287 89
imp 2288 89
all 2289
imp 2290 89
imp 2291 89
all 2292
imp 2293 89
s 18
+ 2295 1
s 387
* 2297 127
s 2298
= 2296 2299
imp 2300 89
all 2301
imp 2302 89
* 1 2299
+ 2304 18
= 248 2305
imp 2306 89
all 2307
imp 2308 89
imp 2309 89
imp 2303 2310
imp 2311 89
imp 2312 89
imp 2294 2313
imp 2314 89
imp 2315 89
imp 702 2316
imp 2317 89
imp 2318 89
all 2319
imp 2320 89
imp 2321 89
all 2322
imp 2323 89
imp 2168 2324
all 2325
imp 2326 89
imp 906 2327
imp 2328 89
imp 2329 89
imp 2164 2330
imp 2331 89
imp 2332 89
all 2333
imp 2334 89
imp 2335 89
all 2336
imp 2337 89
imp 2338 89
all 2339
imp 2340 89
all 2341
all 2342
all 2343
all 2344
imp 2345 2345
+ 112 312
s 2347
+ 2348 1
= 2349 267
imp 2350 89
all 2351
imp 2352 89
+ 312 1
= 2354 1121
imp 2355 89
all 2356
imp 2357 89
+ 351 127
= 2359 1158
imp 2358 2360
+ 1121 1
= 2362 312
imp 2363 89
all 2364
imp 2365 89
imp 2366 1112
imp 2367 89
imp 2361 2368
imp 2369 89
s 1121
+ 2371 1
= 2372 312
imp 2373 89
all 2374
imp 2375 89
= 112 0
imp 2376 2377
+ 1045 112
= 2379 2197
v n23
= 169 2381
imp 2382 89
all 2383
imp 2384 89
imp 2385 306
all 2386
all 2387
v n21
s 2389
* 2390 5
s 2391
= 311 2392
imp 2393 89
all 2394
imp 2395 89
* 1 2392
+ 2397 248
= 17 2398
imp 2399 89
all 2400
imp 2401 89
imp 2402 89
imp 2396 2403
imp 2404 89
imp 2405 89
imp 2388 2406
imp 2407 89
imp 2408 89
imp 266 2409
imp 2410 89
imp 2411 89
all 2412
imp 2413 89
imp 2414 89
all 2415
imp 2416 89
= 169 2205
imp 2418 89
all 2419
imp 2420 89
imp 2421 306
all 2422
all 2423
s 1158
* 2425 5
s 2426
= 350 2427
imp 2428 89
all 2429
imp 2430 89
* 1 2427
+ 2432 127
= 17 2433
imp 2434 89
all 2435
imp 2436 89
imp 2437 89
imp 2431 2438
imp 2439 89
imp 2440 89
imp 2424 2441
imp 2442 89
imp 2443 89
imp 266 2444
imp 2445 89
imp 2446 89
all 2447
imp 2448 89
imp 2449 89
all 2450
imp 2451 89
* 59 351
= 2453 17
imp 2454 89
imp 417 2455
imp 2456 89
imp 2457 89
imp 2452 2458
imp 2459 89
imp 2460 89
imp 2417 2461
imp 2462 89
imp 2463 89
imp 2380 2464
imp 2465 89
imp 2466 89
all 2467
imp 2468 89
imp 2469 89
all 2470
imp 2471 89
imp 2472 89
all 2473
imp 2474 89
imp 2475 89
all 2476
imp 2477 89
imp 2358 2478
imp 2479 89
imp 2378 2480
imp 2481 89
= 311 1129
imp 2483 89
all 2484
imp 2485 89
= 17 0
imp 2486 2487
+ 1129 1
= 2489 248
imp 2490 89
all 2491
imp 2492 89
+ 2205 112
= 2494 312
= 169 2389
imp 2496 89
all 2497
imp 2498 89
imp 2499 306
all 2500
all 2501
v n19
s 2503
* 2504 5
s 2505
= 350 2506
imp 2507 89
all 2508
imp 2509 89
* 1 2506
+ 2511 127
= 17 2512
imp 2513 89
all 2514
imp 2515 89
imp 2516 89
imp 2510 2517
imp 2518 89
imp 2519 89
imp 2502 2520
imp 2521 89
imp 2522 89
imp 266 2523
imp 2524 89
imp 2525 89
all 2526
imp 2527 89
imp 2528 89
all 2529
imp 2530 89
* 59 389
= 2532 17
imp 2533 89
imp 417 2534
imp 2535 89
imp 2536 89
imp 2531 2537
imp 2538 89
imp 2539 89
imp 1513 2540
imp 2541 89
imp 2542 89
imp 2495 2543
imp 2544 89
imp 2545 89
all 2546
imp 2547 89
imp 2548 89
all 2549
imp 2550 89
imp 2551 89
all 2552
imp 2553 89
imp 2554 89
all 2555
imp 2556 89
imp 2493 2557
imp 2558 89
imp 2488 2559
imp 2560 89
v n17
= 169 2562
imp 2563 89
all 2564
imp 2565 89
* 5 2197
s 2567
+ 2568 1
= 2569 292
imp 2570 89
all 2571
imp 2572 89
+ 297 2567
= 127 2574
imp 2575 89
all 2576
imp 2577 89
imp 2578 89
imp 2573 2579
imp 2580 89
imp 286 2581
imp 2566 2582
all 2583
all 2584
* 2371 5
s 2586
= 350 2587
imp 2588 89
all 2589
imp 2590 89
* 1 2587
+ 2592 127
= 17 2593
imp 2594 89
all 2595
imp 2596 89
imp 2597 89
imp 2591 2598
imp 2599 89
imp 2600 89
imp 2585 2601
imp 2602 89
imp 2603 89
imp 266 2604
imp 2605 89
imp 2606 89
all 2607
imp 2608 89
imp 2609 89
all 2610
imp 2611 89
* 313 2205
s 2613
= 7 2614
imp 2615 89
all 2616
imp 2617 89
* 1 2614
+ 2619 5
= 2562 2620
imp 2621 89
all 2622
imp 2623 89
imp 2624 89
imp 2618 2625
imp 2626 89
* 586 5
* 2628 1
= 248 2629
imp 2630 89
imp 2627 2631
imp 2632 89
imp 2633 89
imp 2612 2634
imp 2635 89
imp 2636 89
imp 2561 2637
imp 2638 89
imp 2639 89
imp 2482 2640
imp 2641 89
imp 2642 89
imp 2370 2643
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
imp 2657 89
all 2658
imp 2659 89
imp 2353 2660
imp 2353 89
imp 2662 191
imp 2663 89
imp 2661 2664
imp 2665 89
imp 2666 2313
imp 2667 89
imp 2668 89
imp 702 2669
imp 2670 89
imp 2671 89
all 2672
imp 2673 89
imp 2674 89
all 2675
imp 2676 89
imp 2168 2677
all 2678
imp 2679 89
imp 906 2680
imp 2681 89
imp 2682 89
imp 2164 2683
imp 2684 89
imp 2685 89
all 2686
imp 2687 89
imp 2688 89
all 2689
imp 2690 89
imp 2691 89
all 2692
imp 2693 89
all 2694
all 2695
all 2696
all 2697
all 2698
all 2699
imp 2700 2700
+ 112 17
= 2702 248
= 7 341
imp 2704 89
all 2705
imp 2706 89
+ 112 341
s 2708
+ 2709 1
= 2710 1045
imp 2711 89
all 2712
imp 2713 89
= 2354 2205
imp 2715 89
all 2716
imp 2717 89
= 2359 1121
imp 2718 2719
+ 2205 1
= 2721 312
imp 2722 89
all 2723
imp 2724 89
imp 2725 1112
imp 2726 89
imp 2720 2727
imp 2728 89
+ 2206 1
= 2730 312
imp 2731 89
all 2732
imp 2733 89
imp 2734 2377
= 2379 2503
v n24
= 169 2737
imp 2738 89
all 2739
imp 2740 89
imp 2741 306
all 2742
all 2743
v n22
s 2745
* 2746 5
s 2747
= 311 2748
imp 2749 89
all 2750
imp 2751 89
* 1 2748
+ 2753 248
= 17 2754
imp 2755 89
all 2756
imp 2757 89
imp 2758 89
imp 2752 2759
imp 2760 89
imp 2761 89
imp 2744 2762
imp 2763 89
imp 2764 89
imp 266 2765
imp 2766 89
imp 2767 89
all 2768
imp 2769 89
imp 2770 89
all 2771
imp 2772 89
imp 2773 2461
imp 2774 89
imp 2775 89
imp 2736 2776
imp 2777 89
imp 2778 89
all 2779
imp 2780 89
imp 2781 89
all 2782
imp 2783 89
imp 2784 89
all 2785
imp 2786 89
imp 2787 89
all 2788
imp 2789 89
imp 2718 2790
imp 2791 89
imp 2735 2792
imp 2793 89
= 311 1158
imp 2795 89
all 2796
imp 2797 89
imp 2798 2487
+ 1158 1
= 2800 248
imp 2801 89
all 2802
imp 2803 89
+ 2562 112
= 2805 312
= 169 2745
imp 2807 89
all 2808
imp 2809 89
imp 2810 306
all 2811
all 2812
v n20
s 2814
* 2815 5
s 2816
= 350 2817
imp 2818 89
all 2819
imp 2820 89
* 1 2817
+ 2822 127
= 17 2823
imp 2824 89
all 2825
imp 2826 89
imp 2827 89
imp 2821 2828
imp 2829 89
imp 2830 89
imp 2813 2831
imp 2832 89
imp 2833 89
imp 266 2834
imp 2835 89
imp 2836 89
all 2837
imp 2838 89
imp 2839 89
all 2840
imp 2841 89
imp 2842 2537
imp 2843 89
imp 2844 89
imp 1513 2845
imp 2846 89
imp 2847 89
imp 2806 2848
imp 2849 89
imp 2850 89
all 2851
imp 2852 89
imp 2853 89
all 2854
imp 2855 89
imp 2856 89
all 2857
imp 2858 89
imp 2859 89
all 2860
imp 2861 89
imp 2804 2862
imp 2863 89
imp 2799 2864
imp 2865 89
* 5 2503
s 2867
+ 2868 1
= 2869 292
imp 2870 89
all 2871
imp 2872 89
+ 297 2867
= 127 2874
imp 2875 89
all 2876
imp 2877 89
imp 2878 89
imp 2873 2879
imp 2880 89
imp 286 2881
imp 2201 2882
all 2883
all 2884
= 350 2208
imp 2886 89
all 2887
imp 2888 89
+ 2213 127
= 17 2890
imp 2891 89
all 2892
imp 2893 89
imp 2894 89
imp 2889 2895
imp 2896 89
imp 2897 89
imp 2885 2898
imp 2899 89
imp 2900 89
imp 266 2901
imp 2902 89
imp 2903 89
all 2904
imp 2905 89
imp 2906 89
all 2907
imp 2908 89
* 313 2562
s 2910
= 7 2911
imp 2912 89
all 2913
imp 2914 89
* 1 2911
+ 2916 5
= 2197 2917
imp 2918 89
all 2919
imp 2920 89
imp 2921 89
imp 2915 2922
imp 2923 89
imp 2924 2631
imp 2925 89
imp 2926 89
imp 2909 2927
imp 2928 89
imp 2929 89
imp 2866 2930
imp 2931 89
imp 2932 89
imp 2794 2933
imp 2934 89
imp 2935 89
imp 2729 2936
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
imp 2950 89
all 2951
imp 2952 89
imp 2714 2953
imp 2714 89
imp 2955 191
imp 2956 89
imp 2954 2957
imp 2958 89
imp 2959 2313
imp 2960 89
imp 2961 89
imp 702 2962
imp 2963 89
imp 2964 89
all 2965
imp 2966 89
imp 2967 89
all 2968
imp 2969 89
imp 2707 2970
all 2971
imp 2972 89
imp 1092 2973
imp 2974 89
imp 2975 89
imp 2164 2976
imp 2977 89
imp 2978 89
all 2979
imp 2980 89
imp 2981 89
all 2982
imp 2983 89
= 7 389
imp 2985 89
all 2986
imp 2987 89
imp 2988 2970
all 2989
imp 2990 89
imp 1400 2991
imp 2992 89
imp 2993 89
imp 2164 2994
imp 2995 89
imp 2996 89
all 2997
imp 2998 89
imp 2999 89
all 3000
imp 3001 89
imp 3002 104
imp 2984 3003
imp 2703 3004
all 3005
all 3006
all 3007
all 3008
all 3009
all 3010
all 3011
all 3012
imp 3013 3013
= 1696 351
+ 313 1
= 3016 389
imp 3017 89
all 3018
imp 3019 89
imp 3020 2377
= 1114 312
imp 3022 89
all 3023
imp 3024 89
= 1119 1045
= 311 2427
imp 3027 89
all 3028
imp 3029 89
+ 2432 248
= 17 3031
imp 3032 89
all 3033
imp 3034 89
imp 3035 89
imp 3030 3036
imp 3037 89
imp 3038 89
imp 2424 3039
imp 3040 89
imp 3041 89
imp 266 3042
imp 3043 89
imp 3044 89
all 3045
imp 3046 89
imp 3047 89
all 3048
imp 3049 89
imp 1194 2458
imp 3051 89
imp 3052 89
imp 3050 3053
imp 3054 89
imp 3055 89
imp 3026 3056
imp 3057 89
imp 3058 89
all 3059
imp 3060 89
imp 3061 89
all 3062
imp 3063 89
imp 3064 89
all 3065
imp 3066 89
imp 3067 89
all 3068
imp 3069 89
imp 3025 3070
imp 3071 89
imp 3021 3072
imp 3073 89
* 5 1045
s 3075
+ 3076 1
= 3077 292
imp 3078 89
all 3079
imp 3080 89
+ 297 3075
= 127 3082
imp 3083 89
all 3084
imp 3085 89
imp 3086 89
imp 3081 3087
imp 3088 89
imp 286 3089
imp 271 3090
all 3091
all 3092
imp 3093 329
imp 3094 89
imp 3095 89
imp 266 3096
imp 3097 89
imp 3098 89
all 3099
imp 3100 89
imp 3101 89
all 3102
imp 3103 89
= 7 312
imp 3105 89
all 3106
imp 3107 89
+ 112 1045
s 3109
+ 3110 1
= 3111 1129
imp 3112 89
all 3113
imp 3114 89
= 2354 2197
imp 3116 89
all 3117
imp 3118 89
= 2359 2562
imp 3119 3120
+ 2197 1
= 3122 312
imp 3123 89
all 3124
imp 3125 89
imp 3126 1112
imp 3127 89
imp 3121 3128
imp 3129 89
s 2197
+ 3131 1
= 3132 312
imp 3133 89
all 3134
imp 3135 89
imp 3136 2377
= 2379 2389
v n26
= 169 3139
imp 3140 89
all 3141
imp 3142 89
imp 3143 306
all 3144
all 3145
s 2737
* 3147 5
s 3148
= 311 3149
imp 3150 89
all 3151
imp 3152 89
* 1 3149
+ 3154 248
= 17 3155
imp 3156 89
all 3157
imp 3158 89
imp 3159 89
imp 3153 3160
imp 3161 89
imp 3162 89
imp 3146 3163
imp 3164 89
imp 3165 89
imp 266 3166
imp 3167 89
imp 3168 89
all 3169
imp 3170 89
imp 3171 89
all 3172
imp 3173 89
imp 3174 2461
imp 3175 89
imp 3176 89
imp 3138 3177
imp 3178 89
imp 3179 89
all 3180
imp 3181 89
imp 3182 89
all 3183
imp 3184 89
imp 3185 89
all 3186
imp 3187 89
imp 3188 89
all 3189
imp 3190 89
imp 3119 3191
imp 3192 89
imp 3137 3193
imp 3194 89
= 311 2205
imp 3196 89
all 3197
imp 3198 89
imp 3199 2487
= 2721 248
imp 3201 89
all 3202
imp 3203 89
+ 2503 112
= 3205 312
= 350 2748
imp 3207 89
all 3208
imp 3209 89
+ 2753 127
= 17 3211
imp 3212 89
all 3213
imp 3214 89
imp 3215 89
imp 3210 3216
imp 3217 89
imp 3218 89
imp 2744 3219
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
imp 3230 2537
imp 3231 89
imp 3232 89
imp 1513 3233
imp 3234 89
imp 3235 89
imp 3206 3236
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
imp 3204 3250
imp 3251 89
imp 3200 3252
imp 3253 89
= 169 2814
imp 3255 89
all 3256
imp 3257 89
* 5 2389
s 3259
+ 3260 1
= 3261 292
imp 3262 89
all 3263
imp 3264 89
+ 297 3259
= 127 3266
imp 3267 89
all 3268
imp 3269 89
imp 3270 89
imp 3265 3271
imp 3272 89
imp 286 3273
imp 3258 3274
all 3275
all 3276
* 3131 5
s 3278
= 350 3279
imp 3280 89
all 3281
imp 3282 89
* 1 3279
+ 3284 127
= 17 3285
imp 3286 89
all 3287
imp 3288 89
imp 3289 89
imp 3283 3290
imp 3291 89
imp 3292 89
imp 3277 3293
imp 3294 89
imp 3295 89
imp 266 3296
imp 3297 89
imp 3298 89
all 3299
imp 3300 89
imp 3301 89
all 3302
imp 3303 89
* 313 2503
s 3305
= 7 3306
imp 3307 89
all 3308
imp 3309 89
* 1 3306
+ 3311 5
= 2814 3312
imp 3313 89
all 3314
imp 3315 89
imp 3316 89
imp 3310 3317
imp 3318 89
imp 3319 2631
imp 3320 89
imp 3321 89
imp 3304 3322
imp 3323 89
imp 3324 89
imp 3254 3325
imp 3326 89
imp 3327 89
imp 3195 3328
imp 3329 89
imp 3330 89
imp 3130 3331
imp 3332 89
imp 3333 89
all 3334
imp 3335 89
imp 3336 89
all 3337
imp 3338 89
imp 3339 89
all 3340
imp 3341 89
imp 3342 89
all 3343
imp 3344 89
imp 3345 89
all 3346
imp 3347 89
imp 3115 3348
imp 3115 89
imp 3350 191
imp 3351 89
imp 3349 3352
imp 3353 89
imp 3354 2313
imp 3355 89
imp 3356 89
imp 702 3357
imp 3358 89
imp 3359 89
all 3360
imp 3361 89
imp 3362 89
all 3363
imp 3364 89
imp 3108 3365
all 3366
imp 3367 89
imp 367 3368
imp 3369 89
imp 3370 89
imp 2164 3371
imp 3372 89
imp 3373 89
all 3374
imp 3375 89
imp 3376 89
all 3377
imp 3378 89
= 388 354
imp 3380 89
all 3381
imp 3382 89
+ 359 112
= 17 3384
imp 3385 89
all 3386
imp 3387 89
imp 3388 89
imp 3383 3389
imp 3390 89
* 310 2205
s 3392
= 169 3393
imp 3394 89
all 3395
imp 3396 89
* 1 3393
+ 3398 17
= 2562 3399
imp 3400 89
all 3401
imp 3402 89
imp 3403 89
imp 3397 3404
imp 3405 89
+ 1167 1
= 3407 248
imp 3408 89
all 3409
imp 3410 89
imp 3411 191
= 2190 1166
imp 3413 89
all 3414
imp 3415 89
= 2195 1121
imp 3258 306
all 3418
all 3419
= 311 3279
imp 3421 89
all 3422
imp 3423 89
+ 3284 248
= 17 3425
imp 3426 89
all 3427
imp 3428 89
imp 3429 89
imp 3424 3430
imp 3431 89
imp 3432 89
imp 3420 3433
imp 3434 89
imp 3435 89
imp 266 3436
imp 3437 89
imp 3438 89
all 3439
imp 3440 89
imp 3441 89
all 3442
imp 3443 89
imp 3444 2260
imp 3445 89
imp 3446 89
imp 3417 3447
imp 3448 89
imp 3449 89
all 3450
imp 3451 89
imp 3452 89
all 3453
imp 3454 89
imp 3455 89
all 3456
imp 3457 89
imp 3458 89
all 3459
imp 3460 89
imp 3416 3461
imp 3462 89
imp 3412 3463
imp 3464 89
imp 3465 2283
imp 3466 89
imp 3467 89
imp 3406 3468
imp 3469 89
imp 3470 89
all 3471
imp 3472 89
imp 3473 89
all 3474
imp 3475 89
imp 3476 2313
imp 3477 89
imp 3478 89
imp 702 3479
imp 3480 89
imp 3481 89
all 3482
imp 3483 89
imp 3484 89
all 3485
imp 3486 89
imp 3108 3487
all 3488
imp 3489 89
imp 3391 3490
imp 3491 89
imp 3492 89
imp 2164 3493
imp 3494 89
imp 3495 89
all 3496
imp 3497 89
imp 3498 89
all 3499
imp 3500 89
* 586 1
= 5 3502
imp 3501 3503
imp 3379 3504
imp 3104 3505
imp 3074 3506
imp 3015 3507
all 3508
all 3509
all 3510
all 3511
all 3512
all 3513
all 3514
all 3515
all 3516
all 3517
imp 3518 3518
imp 1987 191
imp 2017 1961
imp 3521 89
imp 3522 89
imp 1993 3523
imp 3524 89
imp 3525 89
all 3526
imp 3527 89
imp 3528 89
all 3529
imp 3530 89
imp 3531 89
all 3532
imp 3533 89
imp 3534 89
all 3535
imp 3536 89
imp 1992 3537
imp 3538 89
imp 3520 3539
imp 3540 89
* 387 5
* 1 168
= 3542 3543
imp 3541 3544
imp 1854 3545
all 3546
all 3547
all 3548
all 3549
= 18 112
= 350 17
imp 3552 89
all 3553
imp 3554 89
imp 3555 191
= 25 127
imp 3557 89
all 3558
imp 3559 89
= 1043 351
imp 1806 1745
imp 3562 89
imp 3563 89
imp 3561 3564
imp 3565 89
imp 3566 89
all 3567
imp 3568 89
imp 3569 89
all 3570
imp 3571 89
imp 3572 89
all 3573
imp 3574 89
imp 3575 89
all 3576
imp 3577 89
imp 3560 3578
imp 3579 89
imp 3556 3580
imp 3581 89
imp 1879 3582
imp 3551 3583
all 3584
all 3585
all 3586
all 3587
imp 1470 2487
imp 1548 2537
imp 3590 89
imp 3591 89
imp 1513 3592
imp 3593 89
imp 3594 89
imp 1478 3595
imp 3596 89
imp 3597 89
all 3598
imp 3599 89
imp 3600 89
all 3601
imp 3602 89
imp 3603 89
all 3604
imp 3605 89
imp 3606 89
all 3607
imp 3608 89
imp 1476 3609
imp 3610 89
imp 3589 3611
imp 3612 89
+ 248 51
s 3614
+ 3615 1
= 3616 127
imp 3617 89
all 3618
imp 3619 89
imp 3620 1471
= 128 3614
imp 3622 89
all 3623
imp 3624 89
+ 312 51
= 1477 3626
+ 1129 51
= 169 3628
imp 3629 89
all 3630
imp 3631 89
imp 3632 306
all 3633
all 3634
+ 1045 51
s 3636
* 3637 5
s 3638
= 311 3639
imp 3640 89
all 3641
imp 3642 89
* 1 3639
+ 3644 248
= 17 3645
imp 3646 89
all 3647
imp 3648 89
imp 3649 89
imp 3643 3650
imp 3651 89
imp 3652 89
imp 3635 3653
imp 3654 89
imp 3655 89
imp 266 3656
imp 3657 89
imp 3658 89
all 3659
imp 3660 89
imp 3661 89
all 3662
imp 3663 89
imp 3664 1557
imp 3665 89
imp 3666 89
imp 3627 3667
imp 3668 89
imp 3669 89
all 3670
imp 3671 89
imp 3672 89
all 3673
imp 3674 89
imp 3675 89
all 3676
imp 3677 89
imp 3678 89
all 3679
imp 3680 89
imp 3625 3681
imp 3682 89
imp 3621 3683
imp 3684 89
+ 127 51
= 113 3686
imp 3625 3687
+ 3614 1
= 3689 127
imp 3690 89
all 3691
imp 3692 89
imp 3693 191
imp 3694 89
imp 3688 3695
imp 3696 89
* 17 3686
= 3698 59
imp 3697 3699
imp 3685 3700
imp 3613 3701
all 3702
all 3703
all 3704
all 3705
all 3706
* 5 389
s 3708
+ 3709 1
= 3710 292
imp 3711 89
all 3712
imp 3713 89
+ 297 3708
= 127 3715
imp 3716 89
all 3717
imp 3718 89
imp 3719 89
imp 3714 3720
imp 3721 89
imp 286 3722
imp 454 3723
all 3724
all 3725
imp 3726 1340
imp 3727 89
imp 3728 89
imp 266 3729
imp 3730 89
imp 3731 89
all 3732
imp 3733 89
imp 3734 89
all 3735
imp 3736 89
imp 3737 1352
all 3738
all 3739
imp 2116 1367
imp 3741 89
imp 3742 89
imp 266 3743
imp 3744 89
imp 3745 89
all 3746
imp 3747 89
imp 3748 89
all 3749
imp 3750 89
* 5 312
s 3752
+ 3753 1
= 3754 292
imp 3755 89
all 3756
imp 3757 89
+ 297 3752
= 127 3759
imp 3760 89
all 3761
imp 3762 89
imp 3763 89
imp 3758 3764
imp 3765 89
imp 286 3766
imp 1382 3767
all 3768
all 3769
imp 3770 1401
imp 3771 89
imp 3772 89
imp 266 3773
imp 3774 89
imp 3775 89
all 3776
imp 3777 89
imp 3778 89
all 3779
imp 3780 89
* 1 112
= 5 3782
imp 3783 89
imp 3781 3784
imp 3785 89
imp 3786 89
all 3787
imp 3788 89
imp 3751 3789
all 3790
all 3791
all 3792
imp 3770 1436
imp 3794 89
imp 3795 89
imp 266 3796
imp 3797 89
imp 3798 89
all 3799
imp 3800 89
imp 3801 89
all 3802
imp 3803 89
imp 3781 104
imp 3804 3805
all 3806
all 3807
all 3808
all 3809
= 1114 313
imp 3811 89
all 3812
imp 3813 89
= 2190 352
imp 3814 3815
imp 3020 191
imp 3817 89
imp 3816 3818
imp 3819 89
imp 3820 89
all 3821
= 25 1053
imp 3823 89
all 3824
imp 3825 89
= 8 313
imp 3826 3827
+ 1053 1
= 3829 17
imp 3830 89
all 3831
imp 3832 89
imp 3833 191
imp 3834 89
imp 3828 3835
imp 3836 89
imp 3837 89
all 3838
imp 3839 89
hyp
spec 243 390 3841
spec 3840 127 3842
* 352 127
* 3844 5
+ 17 3845
= 112 3846
+ 1931 1
= 3848 351
imp 3849 89
all 3850
imp 3851 89
imp 3852 191
+ 351 1
= 3854 1053
imp 3855 89
all 3856
imp 3857 89
+ 267 112
= 3859 1167
s 2562
= 169 3861
imp 3862 89
all 3863
imp 3864 89
imp 3865 306
all 3866
all 3867
s 2371
* 3869 5
s 3870
= 311 3871
imp 3872 89
all 3873
imp 3874 89
* 1 3871
+ 3876 248
= 17 3877
imp 3878 89
all 3879
imp 3880 89
imp 3881 89
imp 3875 3882
imp 3883 89
imp 3884 89
imp 3868 3885
imp 3886 89
imp 3887 89
imp 266 3888
imp 3889 89
imp 3890 89
all 3891
imp 3892 89
imp 3893 89
all 3894
imp 3895 89
= 350 1132
imp 3897 89
all 3898
imp 3899 89
+ 1137 127
= 17 3901
imp 3902 89
all 3903
imp 3904 89
imp 3905 89
imp 3900 3906
imp 3907 89
imp 3908 89
imp 1128 3909
imp 3910 89
imp 3911 89
imp 266 3912
imp 3913 89
imp 3914 89
all 3915
imp 3916 89
imp 3917 89
all 3918
imp 3919 89
imp 3920 1628
imp 3921 89
imp 3922 89
imp 3896 3923
imp 3924 89
imp 3925 89
imp 3860 3926
imp 3927 89
imp 3928 89
all 3929
imp 3930 89
imp 3931 89
all 3932
imp 3933 89
imp 3934 89
all 3935
imp 3936 89
imp 3937 89
all 3938
imp 3939 89
imp 3858 3940
imp 3941 89
imp 3853 3942
imp 3943 89
imp 3944 89
all 3945
+ 1597 1
= 3947 17
imp 3948 89
all 3949
imp 3950 89
imp 3951 191
= 25 1521
imp 3953 89
all 3954
imp 3955 89
= 1043 1130
= 169 3131
imp 3958 89
all 3959
imp 3960 89
imp 3961 306
all 3962
all 3963
s 2206
* 3965 5
s 3966
= 311 3967
imp 3968 89
all 3969
imp 3970 89
* 1 3967
+ 3972 248
= 17 3973
imp 3974 89
all 3975
imp 3976 89
imp 3977 89
imp 3971 3978
imp 3979 89
imp 3980 89
imp 3964 3981
imp 3982 89
imp 3983 89
imp 266 3984
imp 3985 89
imp 3986 89
all 3987
imp 3988 89
imp 3989 89
all 3990
imp 3991 89
imp 3992 1745
imp 3993 89
imp 3994 89
imp 3957 3995
imp 3996 89
imp 3997 89
all 3998
imp 3999 89
imp 4000 89
all 4001
imp 4002 89
imp 4003 89
all 4004
imp 4005 89
imp 4006 89
all 4007
imp 4008 89
imp 3956 4009
imp 4010 89
imp 3952 4011
imp 4012 89
imp 4013 89
all 4014
imp 4015 89
spec 2051 352 3841
spec 4016 248 4017
* 313 248
* 4019 17
+ 112 4020
= 127 4021
* 5 1129
s 4023
+ 4024 1
= 4025 292
imp 4026 89
all 4027
imp 4028 89
+ 297 4023
= 127 4030
imp 4031 89
all 4032
imp 4033 89
imp 4034 89
imp 4029 4035
imp 4036 89
imp 286 4037
imp 1517 4038
all 4039
all 4040
= 388 1523
imp 4042 89
all 4043
imp 4044 89
+ 1528 112
= 17 4046
imp 4047 89
all 4048
imp 4049 89
imp 4050 89
imp 4045 4051
imp 4052 89
imp 4053 89
imp 4041 4054
imp 4055 89
imp 4056 89
imp 266 4057
imp 4058 89
imp 4059 89
all 4060
imp 4061 89
imp 4062 89
all 4063
imp 4064 89
imp 4065 89
all 4066
* 5 1158
s 4068
+ 4069 1
= 4070 292
imp 4071 89
all 4072
imp 4073 89
+ 297 4068
= 127 4075
imp 4076 89
all 4077
imp 4078 89
imp 4079 89
imp 4074 4080
imp 4081 89
imp 286 4082
imp 910 4083
all 4084
all 4085
imp 4086 986
imp 4087 89
imp 4088 89
imp 266 4089
imp 4090 89
imp 4091 89
all 4092
imp 4093 89
imp 4094 89
all 4095
imp 4096 89
imp 4097 89
all 4098
imp 4099 89
spec 2151 351 3841
spec 4100 389 4101
* 1053 389
* 4103 112
+ 127 4104
= 248 4105
= 3407 267
imp 4107 89
all 4108
imp 4109 89
imp 4110 1471
+ 267 1
= 4112 1166
imp 4113 89
all 4114
imp 4115 89
+ 1129 112
= 4117 1121
imp 2204 2898
imp 4119 89
imp 4120 89
imp 266 4121
imp 4122 89
imp 4123 89
all 4124
imp 4125 89
imp 4126 89
all 4127
imp 4128 89
imp 4129 1554
imp 4130 89
imp 4131 89
imp 3444 4132
imp 4133 89
imp 4134 89
imp 4118 4135
imp 4136 89
imp 4137 89
all 4138
imp 4139 89
imp 4140 89
all 4141
imp 4142 89
imp 4143 89
all 4144
imp 4145 89
imp 4146 89
all 4147
imp 4148 89
imp 4116 4149
imp 4150 89
imp 4111 4151
imp 4152 89
* 5 1121
s 4154
+ 4155 1
= 4156 292
imp 4157 89
all 4158
imp 4159 89
+ 297 4154
= 127 4161
imp 4162 89
all 4163
imp 4164 89
imp 4165 89
imp 4160 4166
imp 4167 89
imp 286 4168
imp 1162 4169
all 4170
all 4171
= 388 1169
imp 4173 89
all 4174
imp 4175 89
+ 1174 112
= 17 4177
imp 4178 89
all 4179
imp 4180 89
imp 4181 89
imp 4176 4182
imp 4183 89
imp 4184 89
imp 4172 4185
imp 4186 89
imp 4187 89
imp 266 4188
imp 4189 89
imp 4190 89
all 4191
imp 4192 89
imp 4193 89
all 4194
imp 4195 89
= 248 59
imp 4197 89
imp 4196 4198
imp 4199 89
imp 4200 89
imp 4153 4201
imp 4202 89
imp 4203 89
all 4204
imp 4205 89
imp 4206 89
all 4207
* 1521 351
* 4209 127
+ 248 4210
= 389 4211
* 1486 312
* 4213 248
+ 389 4214
= 351 4215
= 388 315
imp 4217 89
all 4218
imp 4219 89
+ 320 112
= 17 4221
imp 4222 89
all 4223
imp 4224 89
imp 4225 89
imp 4220 4226
imp 4227 89
* 310 2381
s 4229
= 169 4230
imp 4231 89
all 4232
imp 4233 89
* 1 4230
+ 4235 17
= 2737 4236
imp 4237 89
all 4238
imp 4239 89
imp 4240 89
imp 4234 4241
imp 4242 89
+ 1130 1
= 4244 248
imp 4245 89
all 4246
imp 4247 89
imp 4248 191
= 2190 1129
imp 4250 89
all 4251
imp 4252 89
= 2195 2205
= 311 2506
imp 4255 89
all 4256
imp 4257 89
+ 2511 248
= 17 4259
imp 4260 89
all 4261
imp 4262 89
imp 4263 89
imp 4258 4264
imp 4265 89
imp 4266 89
imp 2502 4267
imp 4268 89
imp 4269 89
imp 266 4270
imp 4271 89
imp 4272 89
all 4273
imp 4274 89
imp 4275 89
all 4276
imp 4277 89
imp 4278 2260
imp 4279 89
imp 4280 89
imp 4254 4281
imp 4282 89
imp 4283 89
all 4284
imp 4285 89
imp 4286 89
all 4287
imp 4288 89
imp 4289 89
all 4290
imp 4291 89
imp 4292 89
all 4293
imp 4294 89
imp 4253 4295
imp 4296 89
imp 4249 4297
imp 4298 89
imp 4299 2283
imp 4300 89
imp 4301 89
imp 4243 4302
imp 4303 89
imp 4304 89
all 4305
imp 4306 89
imp 4307 89
all 4308
imp 4309 89
imp 4310 2313
imp 4311 89
imp 4312 89
imp 702 4313
imp 4314 89
imp 4315 89
all 4316
imp 4317 89
imp 4318 89
all 4319
imp 4320 89
imp 2707 4321
all 4322
imp 4323 89
imp 4228 4324
imp 4325 89
imp 4326 89
imp 2164 4327
imp 4328 89
imp 4329 89
all 4330
imp 4331 89
imp 4332 89
all 4333
imp 4334 89
imp 4335 89
all 4336
* 310 2737
s 4338
= 169 4339
imp 4340 89
all 4341
imp 4342 89
v n25
* 1 4339
+ 4345 17
= 4344 4346
imp 4347 89
all 4348
imp 4349 89
imp 4350 89
imp 4343 4351
imp 4352 89
+ 2425 1
= 4354 248
imp 4355 89
all 4356
imp 4357 89
imp 4358 191
= 2190 1158
imp 4360 89
all 4361
imp 4362 89
= 2195 2562
= 311 2817
imp 4365 89
all 4366
imp 4367 89
+ 2822 248
= 17 4369
imp 4370 89
all 4371
imp 4372 89
imp 4373 89
imp 4368 4374
imp 4375 89
imp 4376 89
imp 2813 4377
imp 4378 89
imp 4379 89
imp 266 4380
imp 4381 89
imp 4382 89
all 4383
imp 4384 89
imp 4385 89
all 4386
imp 4387 89
imp 4388 2260
imp 4389 89
imp 4390 89
imp 4364 4391
imp 4392 89
imp 4393 89
all 4394
imp 4395 89
imp 4396 89
all 4397
imp 4398 89
imp 4399 89
all 4400
imp 4401 89
imp 4402 89
all 4403
imp 4404 89
imp 4363 4405
imp 4406 89
imp 4359 4407
imp 4408 89
imp 4409 2283
imp 4410 89
imp 4411 89
imp 4353 4412
imp 4413 89
imp 4414 89
all 4415
imp 4416 89
imp 4417 89
all 4418
imp 4419 89
imp 4420 2313
imp 4421 89
imp 4422 89
imp 702 4423
imp 4424 89
imp 4425 89
all 4426
imp 4427 89
imp 4428 89
all 4429
imp 4430 89
imp 2168 4431
all 4432
imp 4433 89
imp 906 4434
imp 4435 89
imp 4436 89
imp 2164 4437
imp 4438 89
imp 4439 89
all 4440
imp 4441 89
imp 4442 89
all 4443
imp 4444 89
imp 4445 89
all 4446
imp 4447 89
* 310 4344
s 4449
= 169 4450
imp 4451 89
all 4452
imp 4453 89
* 1 4450
+ 4455 17
= 3139 4456
imp 4457 89
all 4458
imp 4459 89
imp 4460 89
imp 4454 4461
imp 4462 89
imp 4463 2286
imp 4464 89
imp 4465 89
all 4466
imp 4467 89
imp 4468 89
all 4469
imp 4470 89
imp 4471 2313
imp 4472 89
imp 4473 89
imp 702 4474
imp 4475 89
imp 4476 89
all 4477
imp 4478 89
imp 4479 89
all 4480
imp 4481 89
imp 2168 4482
all 4483
imp 4484 89
imp 906 4485
imp 4486 89
imp 4487 89
imp 2164 4488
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
all 4499
v n27
= 4501 2176
imp 4502 89
all 4503
imp 4504 89
imp 4505 89
imp 2174 4506
imp 4507 89
imp 4508 2286
imp 4509 89
imp 4510 89
all 4511
imp 4512 89
imp 4513 89
all 4514
imp 4515 89
imp 4516 2313
imp 4517 89
imp 4518 89
imp 702 4519
imp 4520 89
imp 4521 89
all 4522
imp 4523 89
imp 4524 89
all 4525
imp 4526 89
imp 2168 4527
all 4528
imp 4529 89
imp 906 4530
imp 4531 89
imp 4532 89
imp 2164 4533
imp 4534 89
imp 4535 89
all 4536
imp 4537 89
imp 4538 89
all 4539
imp 4540 89
imp 4541 89
all 4542
imp 4543 89
all 4544
all 4545
mp 2345 3841 3841
spec 2344 1121 4547
spec 4546 1158 4548
spec 4500 127 4549
spec 4448 127 4550
* 1167 341
* 4552 389
+ 351 4553
= 312 4554
= 388 1055
imp 4556 89
all 4557
imp 4558 89
+ 1060 112
= 17 4560
imp 4561 89
all 4562
imp 4563 89
imp 4564 89
imp 4559 4565
imp 4566 89
= 7 267
imp 4568 89
all 4569
imp 4570 89
* 310 2745
s 4572
= 169 4573
imp 4574 89
all 4575
imp 4576 89
* 1 4573
+ 4578 17
= 2381 4579
imp 4580 89
all 4581
imp 4582 89
imp 4583 89
imp 4577 4584
imp 4585 89
imp 4586 4412
imp 4587 89
imp 4588 89
all 4589
imp 4590 89
imp 4591 89
all 4592
imp 4593 89
imp 4594 2313
imp 4595 89
imp 4596 89
imp 702 4597
imp 4598 89
imp 4599 89
all 4600
imp 4601 89
imp 4602 89
all 4603
imp 4604 89
imp 4571 4605
all 4606
imp 4607 89
imp 4567 4608
imp 4609 89
imp 4610 89
imp 2164 4611
imp 4612 89
imp 4613 89
all 4614
imp 4615 89
imp 4616 89
all 4617
imp 4618 89
imp 4619 89
all 4620
= 2372 248
imp 4622 89
all 4623
imp 4624 89
imp 4625 191
= 2190 1121
imp 4627 89
all 4628
imp 4629 89
= 2195 2197
imp 2417 2260
imp 4632 89
imp 4633 89
imp 4631 4634
imp 4635 89
imp 4636 89
all 4637
imp 4638 89
imp 4639 89
all 4640
imp 4641 89
imp 4642 89
all 4643
imp 4644 89
imp 4645 89
all 4646
imp 4647 89
imp 4630 4648
imp 4649 89
imp 4626 4650
imp 4651 89
imp 4652 2283
imp 4653 89
imp 4654 89
imp 4243 4655
imp 4656 89
imp 4657 89
all 4658
imp 4659 89
imp 4660 89
all 4661
imp 4662 89
imp 4663 2313
imp 4664 89
imp 4665 89
imp 702 4666
imp 4667 89
imp 4668 89
all 4669
imp 4670 89
imp 4671 89
all 4672
imp 4673 89
imp 2168 4674
all 4675
imp 4676 89
imp 906 4677
imp 4678 89
imp 4679 89
imp 2164 4680
imp 4681 89
imp 4682 89
all 4683
imp 4684 89
imp 4685 89
all 4686
imp 4687 89
imp 4688 89
all 4689
imp 4690 89
imp 4353 2286
imp 4692 89
imp 4693 89
all 4694
imp 4695 89
imp 4696 89
all 4697
imp 4698 89
imp 4699 2313
imp 4700 89
imp 4701 89
imp 702 4702
imp 4703 89
imp 4704 89
all 4705
imp 4706 89
imp 4707 89
all 4708
imp 4709 89
imp 2168 4710
all 4711
imp 4712 89
imp 906 4713
imp 4714 89
imp 4715 89
imp 2164 4716
imp 4717 89
imp 4718 89
all 4719
imp 4720 89
imp 4721 89
all 4722
imp 4723 89
imp 4724 89
all 4725
imp 4726 89
all 4727
= 3139 2176
imp 4729 89
all 4730
imp 4731 89
imp 4732 89
imp 2174 4733
imp 4734 89
imp 4735 2286
imp 4736 89
imp 4737 89
all 4738
imp 4739 89
imp 4740 89
all 4741
imp 4742 89
imp 4743 2313
imp 4744 89
imp 4745 89
imp 702 4746
imp 4747 89
imp 4748 89
all 4749
imp 4750 89
imp 4751 89
all 4752
imp 4753 89
imp 2168 4754
all 4755
imp 4756 89
imp 906 4757
imp 4758 89
imp 4759 89
imp 2164 4760
imp 4761 89
imp 4762 89
all 4763
imp 4764 89
imp 4765 89
all 4766
imp 4767 89
imp 4768 89
all 4769
imp 4770 89
all 4771
all 4772
spec 2344 1158 4547
spec 4773 1129 4774
spec 4728 248 4775
spec 4691 248 4776
* 1130 267
* 4778 351
+ 312 4779
= 341 4780
= 7 1045
imp 4782 89
all 4783
imp 4784 89
+ 112 2197
s 4786
+ 4787 1
= 4788 2815
imp 4789 89
all 4790
imp 4791 89
s 4344
= 2354 4793
imp 4794 89
all 4795
imp 4796 89
= 2359 3147
imp 4797 4798
+ 4793 1
= 4800 312
imp 4801 89
all 4802
imp 4803 89
imp 4804 1112
imp 4805 89
imp 4799 4806
imp 4807 89
s 4793
+ 4809 1
= 4810 312
imp 4811 89
all 4812
imp 4813 89
imp 4814 2377
v n28
s 4816
= 2379 4817
v n33
s 4819
= 169 4820
imp 4821 89
all 4822
imp 4823 89
imp 4824 306
all 4825
all 4826
v n31
s 4828
s 4829
* 4830 5
s 4831
= 311 4832
imp 4833 89
all 4834
imp 4835 89
* 1 4832
+ 4837 248
= 17 4838
imp 4839 89
all 4840
imp 4841 89
imp 4842 89
imp 4836 4843
imp 4844 89
imp 4845 89
imp 4827 4846
imp 4847 89
imp 4848 89
imp 266 4849
imp 4850 89
imp 4851 89
all 4852
imp 4853 89
imp 4854 89
all 4855
imp 4856 89
imp 4857 2461
imp 4858 89
imp 4859 89
imp 4818 4860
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
imp 4871 89
all 4872
imp 4873 89
imp 4797 4874
imp 4875 89
imp 4815 4876
imp 4877 89
= 311 2381
imp 4879 89
all 4880
imp 4881 89
imp 4882 2487
+ 2381 1
= 4884 248
imp 4885 89
all 4886
imp 4887 89
+ 3139 112
= 4889 312
= 169 4828
imp 4891 89
all 4892
imp 4893 89
imp 4894 306
all 4895
all 4896
v n29
s 4898
* 4899 5
s 4900
= 350 4901
imp 4902 89
all 4903
imp 4904 89
* 1 4901
+ 4906 127
= 17 4907
imp 4908 89
all 4909
imp 4910 89
imp 4911 89
imp 4905 4912
imp 4913 89
imp 4914 89
imp 4897 4915
imp 4916 89
imp 4917 89
imp 266 4918
imp 4919 89
imp 4920 89
all 4921
imp 4922 89
imp 4923 89
all 4924
imp 4925 89
imp 4926 2537
imp 4927 89
imp 4928 89
imp 1513 4929
imp 4930 89
imp 4931 89
imp 4890 4932
imp 4933 89
imp 4934 89
all 4935
imp 4936 89
imp 4937 89
all 4938
imp 4939 89
imp 4940 89
all 4941
imp 4942 89
imp 4943 89
all 4944
imp 4945 89
imp 4888 4946
imp 4947 89
imp 4883 4948
imp 4949 89
= 169 4501
imp 4951 89
all 4952
imp 4953 89
* 5 4816
s 4955
+ 4956 1
= 4957 292
imp 4958 89
all 4959
imp 4960 89
+ 297 4955
= 127 4962
imp 4963 89
all 4964
imp 4965 89
imp 4966 89
imp 4961 4967
imp 4968 89
imp 286 4969
imp 4954 4970
all 4971
all 4972
* 4793 5
s 4974
= 350 4975
imp 4976 89
all 4977
imp 4978 89
* 1 4975
+ 4980 127
= 17 4981
imp 4982 89
all 4983
imp 4984 89
imp 4985 89
imp 4979 4986
imp 4987 89
imp 4988 89
imp 4973 4989
imp 4990 89
imp 4991 89
imp 266 4992
imp 4993 89
imp 4994 89
all 4995
imp 4996 89
imp 4997 89
all 4998
imp 4999 89
* 313 4816
s 5001
= 7 5002
imp 5003 89
all 5004
imp 5005 89
* 1 5002
+ 5007 5
= 4898 5008
imp 5009 89
all 5010
imp 5011 89
imp 5012 89
imp 5006 5013
imp 5014 89
imp 5015 2631
imp 5016 89
imp 5017 89
imp 5000 5018
imp 5019 89
imp 5020 89
imp 4950 5021
imp 5022 89
imp 5023 89
imp 4878 5024
imp 5025 89
imp 5026 89
imp 4808 5027
imp 5028 89
imp 5029 89
all 5030
imp 5031 89
imp 5032 89
all 5033
imp 5034 89
imp 5035 89
all 5036
imp 5037 89
imp 5038 89
all 5039
imp 5040 89
imp 5041 89
all 5042
imp 5043 89
imp 4792 5044
imp 4792 89
imp 5046 191
imp 5047 89
imp 5045 5048
imp 5049 89
imp 5050 2313
imp 5051 89
imp 5052 89
imp 702 5053
imp 5054 89
imp 5055 89
all 5056
imp 5057 89
imp 5058 89
all 5059
imp 5060 89
imp 4785 5061
all 5062
imp 5063 89
imp 4053 5064
imp 5065 89
imp 5066 89
imp 2164 5067
imp 5068 89
imp 5069 89
all 5070
imp 5071 89
imp 5072 89
all 5073
imp 5074 89
imp 5075 89
all 5076
+ 112 2503
s 5078
+ 5079 1
= 5080 2390
imp 5081 89
all 5082
imp 5083 89
s 3139
= 2354 5085
imp 5086 89
all 5087
imp 5088 89
= 2359 4793
imp 5089 5090
+ 5085 1
= 5092 312
imp 5093 89
all 5094
imp 5095 89
imp 5096 1112
imp 5097 89
imp 5091 5098
imp 5099 89
s 5085
+ 5101 1
= 5102 312
imp 5103 89
all 5104
imp 5105 89
imp 5106 2377
= 2379 4899
v n34
s 5109
= 169 5110
imp 5111 89
all 5112
imp 5113 89
imp 5114 306
all 5115
all 5116
v n32
s 5118
s 5119
* 5120 5
s 5121
= 311 5122
imp 5123 89
all 5124
imp 5125 89
* 1 5122
+ 5127 248
= 17 5128
imp 5129 89
all 5130
imp 5131 89
imp 5132 89
imp 5126 5133
imp 5134 89
imp 5135 89
imp 5117 5136
imp 5137 89
imp 5138 89
imp 266 5139
imp 5140 89
imp 5141 89
all 5142
imp 5143 89
imp 5144 89
all 5145
imp 5146 89
imp 5147 2461
imp 5148 89
imp 5149 89
imp 5108 5150
imp 5151 89
imp 5152 89
all 5153
imp 5154 89
imp 5155 89
all 5156
imp 5157 89
imp 5158 89
all 5159
imp 5160 89
imp 5161 89
all 5162
imp 5163 89
imp 5089 5164
imp 5165 89
imp 5107 5166
imp 5167 89
= 311 2737
imp 5169 89
all 5170
imp 5171 89
imp 5172 2487
+ 2737 1
= 5174 248
imp 5175 89
all 5176
imp 5177 89
+ 4501 112
= 5179 312
= 169 5118
imp 5181 89
all 5182
imp 5183 89
imp 5184 306
all 5185
all 5186
v n30
s 5188
* 5189 5
s 5190
= 350 5191
imp 5192 89
all 5193
imp 5194 89
* 1 5191
+ 5196 127
= 17 5197
imp 5198 89
all 5199
imp 5200 89
imp 5201 89
imp 5195 5202
imp 5203 89
imp 5204 89
imp 5187 5205
imp 5206 89
imp 5207 89
imp 266 5208
imp 5209 89
imp 5210 89
all 5211
imp 5212 89
imp 5213 89
all 5214
imp 5215 89
imp 5216 2537
imp 5217 89
imp 5218 89
imp 1513 5219
imp 5220 89
imp 5221 89
imp 5180 5222
imp 5223 89
imp 5224 89
all 5225
imp 5226 89
imp 5227 89
all 5228
imp 5229 89
imp 5230 89
all 5231
imp 5232 89
imp 5233 89
all 5234
imp 5235 89
imp 5178 5236
imp 5237 89
imp 5173 5238
imp 5239 89
= 169 4816
imp 5241 89
all 5242
imp 5243 89
* 5 4898
s 5245
+ 5246 1
= 5247 292
imp 5248 89
all 5249
imp 5250 89
+ 297 5245
= 127 5252
imp 5253 89
all 5254
imp 5255 89
imp 5256 89
imp 5251 5257
imp 5258 89
imp 286 5259
imp 5244 5260
all 5261
all 5262
* 5085 5
s 5264
= 350 5265
imp 5266 89
all 5267
imp 5268 89
* 1 5265
+ 5270 127
= 17 5271
imp 5272 89
all 5273
imp 5274 89
imp 5275 89
imp 5269 5276
imp 5277 89
imp 5278 89
imp 5263 5279
imp 5280 89
imp 5281 89
imp 266 5282
imp 5283 89
imp 5284 89
all 5285
imp 5286 89
imp 5287 89
all 5288
imp 5289 89
* 313 4898
s 5291
= 7 5292
imp 5293 89
all 5294
imp 5295 89
* 1 5292
+ 5297 5
= 5188 5298
imp 5299 89
all 5300
imp 5301 89
imp 5302 89
imp 5296 5303
imp 5304 89
imp 5305 2631
imp 5306 89
imp 5307 89
imp 5290 5308
imp 5309 89
imp 5310 89
imp 5240 5311
imp 5312 89
imp 5313 89
imp 5168 5314
imp 5315 89
imp 5316 89
imp 5100 5317
imp 5318 89
imp 5319 89
all 5320
imp 5321 89
imp 5322 89
all 5323
imp 5324 89
imp 5325 89
all 5326
imp 5327 89
imp 5328 89
all 5329
imp 5330 89
imp 5331 89
all 5332
imp 5333 89
imp 5084 5334
imp 5084 89
imp 5336 191
imp 5337 89
imp 5335 5338
imp 5339 89
imp 5340 2313
imp 5341 89
imp 5342 89
imp 702 5343
imp 5344 89
imp 5345 89
all 5346
imp 5347 89
imp 5348 89
all 5349
imp 5350 89
imp 2168 5351
all 5352
imp 5353 89
imp 906 5354
imp 5355 89
imp 5356 89
imp 2164 5357
imp 5358 89
imp 5359 89
all 5360
imp 5361 89
imp 5362 89
all 5363
imp 5364 89
imp 5365 89
all 5366
imp 5367 89
= 2349 2746
imp 5369 89
all 5370
imp 5371 89
s 4501
= 2354 5373
imp 5374 89
all 5375
imp 5376 89
= 2359 5085
imp 5377 5378
+ 5373 1
= 5380 312
imp 5381 89
all 5382
imp 5383 89
imp 5384 1112
imp 5385 89
imp 5379 5386
imp 5387 89
s 5373
+ 5389 1
= 5390 312
imp 5391 89
all 5392
imp 5393 89
imp 5394 2377
= 2379 5189
v n35
s 5397
= 169 5398
imp 5399 89
all 5400
imp 5401 89
imp 5402 306
all 5403
all 5404
s 4820
* 5406 5
s 5407
= 311 5408
imp 5409 89
all 5410
imp 5411 89
* 1 5408
+ 5413 248
= 17 5414
imp 5415 89
all 5416
imp 5417 89
imp 5418 89
imp 5412 5419
imp 5420 89
imp 5421 89
imp 5405 5422
imp 5423 89
imp 5424 89
imp 266 5425
imp 5426 89
imp 5427 89
all 5428
imp 5429 89
imp 5430 89
all 5431
imp 5432 89
imp 5433 2461
imp 5434 89
imp 5435 89
imp 5396 5436
imp 5437 89
imp 5438 89
all 5439
imp 5440 89
imp 5441 89
all 5442
imp 5443 89
imp 5444 89
all 5445
imp 5446 89
imp 5447 89
all 5448
imp 5449 89
imp 5377 5450
imp 5451 89
imp 5395 5452
imp 5453 89
* 5 5188
s 5455
+ 5456 1
= 5457 292
imp 5458 89
all 5459
imp 5460 89
+ 297 5455
= 127 5462
imp 5463 89
all 5464
imp 5465 89
imp 5466 89
imp 5461 5467
imp 5468 89
imp 286 5469
imp 2566 5470
all 5471
all 5472
imp 5473 2601
imp 5474 89
imp 5475 89
imp 266 5476
imp 5477 89
imp 5478 89
all 5479
imp 5480 89
imp 5481 89
all 5482
imp 5483 89
* 313 5188
s 5485
= 7 5486
imp 5487 89
all 5488
imp 5489 89
* 1 5486
+ 5491 5
= 4828 5492
imp 5493 89
all 5494
imp 5495 89
imp 5496 89
imp 5490 5497
imp 5498 89
imp 5499 2631
imp 5500 89
imp 5501 89
imp 5484 5502
imp 5503 89
imp 5504 89
imp 2561 5505
imp 5506 89
imp 5507 89
imp 5454 5508
imp 5509 89
imp 5510 89
imp 5388 5511
imp 5512 89
imp 5513 89
all 5514
imp 5515 89
imp 5516 89
all 5517
imp 5518 89
imp 5519 89
all 5520
imp 5521 89
imp 5522 89
all 5523
imp 5524 89
imp 5525 89
all 5526
imp 5527 89
imp 5372 5528
imp 5372 89
imp 5530 191
imp 5531 89
imp 5529 5532
imp 5533 89
imp 5534 2313
imp 5535 89
imp 5536 89
imp 702 5537
imp 5538 89
imp 5539 89
all 5540
imp 5541 89
imp 5542 89
all 5543
imp 5544 89
imp 2168 5545
all 5546
imp 5547 89
imp 906 5548
imp 5549 89
imp 5550 89
imp 2164 5551
imp 5552 89
imp 5553 89
all 5554
imp 5555 89
imp 5556 89
all 5557
imp 5558 89
imp 5559 89
all 5560
imp 5561 89
all 5562
s 2381
= 2349 5564
imp 5565 89
all 5566
imp 5567 89
= 2354 4817
imp 5569 89
all 5570
imp 5571 89
= 2359 5373
imp 5572 5573
+ 4817 1
= 5575 312
imp 5576 89
all 5577
imp 5578 89
imp 5579 1112
imp 5580 89
imp 5574 5581
imp 5582 89
s 4817
+ 5584 1
= 5585 312
imp 5586 89
all 5587
imp 5588 89
imp 5589 2377
= 2379 4829
v n36
s 5592
= 169 5593
imp 5594 89
all 5595
imp 5596 89
imp 5597 306
all 5598
all 5599
s 5110
* 5601 5
s 5602
= 311 5603
imp 5604 89
all 5605
imp 5606 89
* 1 5603
+ 5608 248
= 17 5609
imp 5610 89
all 5611
imp 5612 89
imp 5613 89
imp 5607 5614
imp 5615 89
imp 5616 89
imp 5600 5617
imp 5618 89
imp 5619 89
imp 266 5620
imp 5621 89
imp 5622 89
all 5623
imp 5624 89
imp 5625 89
all 5626
imp 5627 89
imp 5628 2461
imp 5629 89
imp 5630 89
imp 5591 5631
imp 5632 89
imp 5633 89
all 5634
imp 5635 89
imp 5636 89
all 5637
imp 5638 89
imp 5639 89
all 5640
imp 5641 89
imp 5642 89
all 5643
imp 5644 89
imp 5572 5645
imp 5646 89
imp 5590 5647
imp 5648 89
* 313 4828
s 5650
= 7 5651
imp 5652 89
all 5653
imp 5654 89
* 1 5651
+ 5656 5
= 5118 5657
imp 5658 89
all 5659
imp 5660 89
imp 5661 89
imp 5655 5662
imp 5663 89
imp 5664 2631
imp 5665 89
imp 5666 89
imp 2612 5667
imp 5668 89
imp 5669 89
imp 2561 5670
imp 5671 89
imp 5672 89
imp 5649 5673
imp 5674 89
imp 5675 89
imp 5583 5676
imp 5677 89
imp 5678 89
all 5679
imp 5680 89
imp 5681 89
all 5682
imp 5683 89
imp 5684 89
all 5685
imp 5686 89
imp 5687 89
all 5688
imp 5689 89
imp 5690 89
all 5691
imp 5692 89
imp 5568 5693
imp 5568 89
imp 5695 191
imp 5696 89
imp 5694 5697
imp 5698 89
imp 5699 2313
imp 5700 89
imp 5701 89
imp 702 5702
imp 5703 89
imp 5704 89
all 5705
imp 5706 89
imp 5707 89
all 5708
imp 5709 89
imp 2168 5710
all 5711
imp 5712 89
imp 906 5713
imp 5714 89
imp 5715 89
imp 2164 5716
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
all 5727
all 5728
* 313 5118
s 5730
= 7 5731
imp 5732 89
all 5733
imp 5734 89
* 1 5731
+ 5736 5
= 4819 5737
imp 5738 89
all 5739
imp 5740 89
imp 5741 89
imp 5735 5742
imp 5743 89
imp 5744 2631
imp 5745 89
imp 5746 89
imp 2612 5747
imp 5748 89
imp 5749 89
imp 2561 5750
imp 5751 89
imp 5752 89
imp 2482 5753
imp 5754 89
imp 5755 89
imp 2370 5756
imp 5757 89
imp 5758 89
all 5759
imp 5760 89
imp 5761 89
all 5762
imp 5763 89
imp 5764 89
all 5765
imp 5766 89
imp 5767 89
all 5768
imp 5769 89
imp 5770 89
all 5771
imp 5772 89
imp 2353 5773
imp 5774 2664
imp 5775 89
imp 5776 2313
imp 5777 89
imp 5778 89
imp 702 5779
imp 5780 89
imp 5781 89
all 5782
imp 5783 89
imp 5784 89
all 5785
imp 5786 89
imp 2168 5787
all 5788
imp 5789 89
imp 906 5790
imp 5791 89
imp 5792 89
imp 2164 5793
imp 5794 89
imp 5795 89
all 5796
imp 5797 89
imp 5798 89
all 5799
imp 5800 89
imp 5801 89
all 5802
imp 5803 89
all 5804
all 5805
all 5806
= 5109 2620
imp 5808 89
all 5809
imp 5810 89
imp 5811 89
imp 2618 5812
imp 5813 89
imp 5814 2631
imp 5815 89
imp 5816 89
imp 2612 5817
imp 5818 89
imp 5819 89
imp 2561 5820
imp 5821 89
imp 5822 89
imp 2482 5823
imp 5824 89
imp 5825 89
imp 2370 5826
imp 5827 89
imp 5828 89
all 5829
imp 5830 89
imp 5831 89
all 5832
imp 5833 89
imp 5834 89
all 5835
imp 5836 89
imp 5837 89
all 5838
imp 5839 89
imp 5840 89
all 5841
imp 5842 89
imp 2353 5843
imp 5844 2664
imp 5845 89
imp 5846 2313
imp 5847 89
imp 5848 89
imp 702 5849
imp 5850 89
imp 5851 89
all 5852
imp 5853 89
imp 5854 89
all 5855
imp 5856 89
imp 2168 5857
all 5858
imp 5859 89
imp 906 5860
imp 5861 89
imp 5862 89
imp 2164 5863
imp 5864 89
imp 5865 89
all 5866
imp 5867 89
imp 5868 89
all 5869
imp 5870 89
imp 5871 89
all 5872
imp 5873 89
all 5874
all 5875
all 5876
all 5877
mp 2700 3841 3841
spec 2699 2562 5879
spec 5878 2205 5880
spec 5807 1130 5881
spec 5729 1166 5882
spec 5563 1045 5883
spec 5368 389 5884
* 2425 1045
* 5886 312
+ 341 5887
= 267 5888
= 388 1488
imp 5890 89
all 5891
imp 5892 89
+ 1493 112
= 17 5894
imp 5895 89
all 5896
imp 5897 89
imp 5898 89
imp 5893 5899
imp 5900 89
= 7 1166
imp 5902 89
all 5903
imp 5904 89
* 313 4501
s 5906
= 7 5907
imp 5908 89
all 5909
imp 5910 89
* 1 5907
+ 5912 5
= 4816 5913
imp 5914 89
all 5915
imp 5916 89
imp 5917 89
imp 5911 5918
imp 5919 89
imp 5920 2631
imp 5921 89
imp 5922 89
imp 5290 5923
imp 5924 89
imp 5925 89
imp 5240 5926
imp 5927 89
imp 5928 89
imp 5168 5929
imp 5930 89
imp 5931 89
imp 5100 5932
imp 5933 89
imp 5934 89
all 5935
imp 5936 89
imp 5937 89
all 5938
imp 5939 89
imp 5940 89
all 5941
imp 5942 89
imp 5943 89
all 5944
imp 5945 89
imp 5946 89
all 5947
imp 5948 89
imp 5084 5949
imp 5950 5338
imp 5951 89
imp 5952 2313
imp 5953 89
imp 5954 89
imp 702 5955
imp 5956 89
imp 5957 89
all 5958
imp 5959 89
imp 5960 89
all 5961
imp 5962 89
imp 5905 5963
all 5964
imp 5965 89
imp 5901 5966
imp 5967 89
imp 5968 89
imp 2164 5969
imp 5970 89
imp 5971 89
all 5972
imp 5973 89
imp 5974 89
all 5975
imp 5976 89
imp 5977 89
all 5978
+ 112 2814
s 5980
+ 5981 1
= 5982 2746
imp 5983 89
all 5984
imp 5985 89
= 311 4344
imp 5987 89
all 5988
imp 5989 89
imp 5990 2487
+ 4344 1
= 5992 248
imp 5993 89
all 5994
imp 5995 89
+ 4816 112
= 5997 312
= 169 4819
imp 5999 89
all 6000
imp 6001 89
imp 6002 306
all 6003
all 6004
* 4829 5
s 6006
= 350 6007
imp 6008 89
all 6009
imp 6010 89
* 1 6007
+ 6012 127
= 17 6013
imp 6014 89
all 6015
imp 6016 89
imp 6017 89
imp 6011 6018
imp 6019 89
imp 6020 89
imp 6005 6021
imp 6022 89
imp 6023 89
imp 266 6024
imp 6025 89
imp 6026 89
all 6027
imp 6028 89
imp 6029 89
all 6030
imp 6031 89
imp 6032 2537
imp 6033 89
imp 6034 89
imp 1513 6035
imp 6036 89
imp 6037 89
imp 5998 6038
imp 6039 89
imp 6040 89
all 6041
imp 6042 89
imp 6043 89
all 6044
imp 6045 89
imp 6046 89
all 6047
imp 6048 89
imp 6049 89
all 6050
imp 6051 89
imp 5996 6052
imp 6053 89
imp 5991 6054
imp 6055 89
= 169 4898
imp 6057 89
all 6058
imp 6059 89
imp 6060 5470
all 6061
all 6062
* 5373 5
s 6064
= 350 6065
imp 6066 89
all 6067
imp 6068 89
* 1 6065
+ 6070 127
= 17 6071
imp 6072 89
all 6073
imp 6074 89
imp 6075 89
imp 6069 6076
imp 6077 89
imp 6078 89
imp 6063 6079
imp 6080 89
imp 6081 89
imp 266 6082
imp 6083 89
imp 6084 89
all 6085
imp 6086 89
imp 6087 89
all 6088
imp 6089 89
imp 6090 5018
imp 6091 89
imp 6092 89
imp 6056 6093
imp 6094 89
imp 6095 89
imp 5454 6096
imp 6097 89
imp 6098 89
imp 5388 6099
imp 6100 89
imp 6101 89
all 6102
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
imp 5986 6116
imp 5986 89
imp 6118 191
imp 6119 89
imp 6117 6120
imp 6121 89
imp 6122 2313
imp 6123 89
imp 6124 89
imp 702 6125
imp 6126 89
imp 6127 89
all 6128
imp 6129 89
imp 6130 89
all 6131
imp 6132 89
imp 2168 6133
all 6134
imp 6135 89
imp 906 6136
imp 6137 89
imp 6138 89
imp 2164 6139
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
* 5 4828
s 6151
+ 6152 1
= 6153 292
imp 6154 89
all 6155
imp 6156 89
+ 297 6151
= 127 6158
imp 6159 89
all 6160
imp 6161 89
imp 6162 89
imp 6157 6163
imp 6164 89
imp 286 6165
imp 2566 6166
all 6167
all 6168
imp 6169 2601
imp 6170 89
imp 6171 89
imp 266 6172
imp 6173 89
imp 6174 89
all 6175
imp 6176 89
imp 6177 89
all 6178
imp 6179 89
imp 6180 5308
imp 6181 89
imp 6182 89
imp 2561 6183
imp 6184 89
imp 6185 89
imp 5649 6186
imp 6187 89
imp 6188 89
imp 5583 6189
imp 6190 89
imp 6191 89
all 6192
imp 6193 89
imp 6194 89
all 6195
imp 6196 89
imp 6197 89
all 6198
imp 6199 89
imp 6200 89
all 6201
imp 6202 89
imp 6203 89
all 6204
imp 6205 89
imp 5568 6206
imp 6207 5697
imp 6208 89
imp 6209 2313
imp 6210 89
imp 6211 89
imp 702 6212
imp 6213 89
imp 6214 89
all 6215
imp 6216 89
imp 6217 89
all 6218
imp 6219 89
imp 2168 6220
all 6221
imp 6222 89
imp 906 6223
imp 6224 89
imp 6225 89
imp 2164 6226
imp 6227 89
imp 6228 89
all 6229
imp 6230 89
imp 6231 89
all 6232
imp 6233 89
imp 6234 89
all 6235
imp 6236 89
all 6237
= 2349 3147
imp 6239 89
all 6240
imp 6241 89
= 2354 4899
imp 6243 89
all 6244
imp 6245 89
= 2359 4817
imp 6246 6247
+ 4899 1
= 6249 312
imp 6250 89
all 6251
imp 6252 89
imp 6253 1112
imp 6254 89
imp 6248 6255
imp 6256 89
s 4899
+ 6258 1
= 6259 312
imp 6260 89
all 6261
imp 6262 89
imp 6263 2377
= 2379 5119
v n37
s 6266
= 169 6267
imp 6268 89
all 6269
imp 6270 89
imp 6271 306
all 6272
all 6273
s 5398
* 6275 5
s 6276
= 311 6277
imp 6278 89
all 6279
imp 6280 89
* 1 6277
+ 6282 248
= 17 6283
imp 6284 89
all 6285
imp 6286 89
imp 6287 89
imp 6281 6288
imp 6289 89
imp 6290 89
imp 6274 6291
imp 6292 89
imp 6293 89
imp 266 6294
imp 6295 89
imp 6296 89
all 6297
imp 6298 89
imp 6299 89
all 6300
imp 6301 89
imp 6302 2461
imp 6303 89
imp 6304 89
imp 6265 6305
imp 6306 89
imp 6307 89
all 6308
imp 6309 89
imp 6310 89
all 6311
imp 6312 89
imp 6313 89
all 6314
imp 6315 89
imp 6316 89
all 6317
imp 6318 89
imp 6246 6319
imp 6320 89
imp 6264 6321
imp 6322 89
imp 2612 5502
imp 6324 89
imp 6325 89
imp 2561 6326
imp 6327 89
imp 6328 89
imp 6323 6329
imp 6330 89
imp 6331 89
imp 6257 6332
imp 6333 89
imp 6334 89
all 6335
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
imp 6242 6349
imp 6242 89
imp 6351 191
imp 6352 89
imp 6350 6353
imp 6354 89
imp 6355 2313
imp 6356 89
imp 6357 89
imp 702 6358
imp 6359 89
imp 6360 89
all 6361
imp 6362 89
imp 6363 89
all 6364
imp 6365 89
imp 2168 6366
all 6367
imp 6368 89
imp 906 6369
imp 6370 89
imp 6371 89
imp 2164 6372
imp 6373 89
imp 6374 89
all 6375
imp 6376 89
imp 6377 89
all 6378
imp 6379 89
imp 6380 89
all 6381
imp 6382 89
all 6383
all 6384
imp 2482 5673
imp 6386 89
imp 6387 89
imp 2370 6388
imp 6389 89
imp 6390 89
all 6391
imp 6392 89
imp 6393 89
all 6394
imp 6395 89
imp 6396 89
all 6397
imp 6398 89
imp 6399 89
all 6400
imp 6401 89
imp 6402 89
all 6403
imp 6404 89
imp 2353 6405
imp 6406 2664
imp 6407 89
imp 6408 2313
imp 6409 89
imp 6410 89
imp 702 6411
imp 6412 89
imp 6413 89
all 6414
imp 6415 89
imp 6416 89
all 6417
imp 6418 89
imp 2168 6419
all 6420
imp 6421 89
imp 906 6422
imp 6423 89
imp 6424 89
imp 2164 6425
imp 6426 89
imp 6427 89
all 6428
imp 6429 89
imp 6430 89
all 6431
imp 6432 89
imp 6433 89
all 6434
imp 6435 89
all 6436
all 6437
all 6438
= 4819 2620
imp 6440 89
all 6441
imp 6442 89
imp 6443 89
imp 2618 6444
imp 6445 89
imp 6446 2631
imp 6447 89
imp 6448 89
imp 2612 6449
imp 6450 89
imp 6451 89
imp 2561 6452
imp 6453 89
imp 6454 89
imp 2482 6455
imp 6456 89
imp 6457 89
imp 2370 6458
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
imp 6472 89
all 6473
imp 6474 89
imp 2353 6475
imp 6476 2664
imp 6477 89
imp 6478 2313
imp 6479 89
imp 6480 89
imp 702 6481
imp 6482 89
imp 6483 89
all 6484
imp 6485 89
imp 6486 89
all 6487
imp 6488 89
imp 2168 6489
all 6490
imp 6491 89
imp 906 6492
imp 6493 89
imp 6494 89
imp 2164 6495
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
all 6506
all 6507
all 6508
all 6509
spec 2699 2205 5879
spec 6510 1121 6511
spec 6439 2425 6512
spec 6385 1129 6513
spec 6238 1166 6514
spec 6150 351 6515
* 2371 1166
* 6517 341
+ 267 6518
= 1045 6519
= 1166 1
= 17 1
* 351 389
* 6523 112
* 312 351
* 6525 127
= 6526 1
* 312 1166
+ 17 6528
* 6523 6529
* 341 1129
+ 112 6531
* 6525 6532
= 6533 1
* 6523 17
* 351 312
* 6536 389
* 6537 1166
+ 6535 6538
* 6525 112
* 312 341
* 6541 351
* 6542 1129
+ 6540 6543
= 6544 1
* 2371 248
* 6546 127
* 6547 1166
+ 1 6548
* 2206 389
* 6550 248
* 6551 1129
+ 5 6552
= 6553 1
* 248 127
* 6517 6555
+ 1 6556
* 2206 1129
* 389 248
* 6558 6559
+ 1 6560
* 6558 267
+ 1045 6562
= 6561 6563
= 1 5
= 1 1045
s 3131
* 6567 5
s 6568
= 4244 6569
imp 6570 89
all 6571
imp 6572 89
* 1 6569
+ 6574 1129
= 17 6575
imp 6576 89
all 6577
imp 6578 89
imp 6579 89
imp 6573 6580
imp 6581 89
= 7 2504
imp 6583 89
all 6584
imp 6585 89
imp 6586 5963
all 6587
imp 6588 89
imp 6582 6589
imp 6590 89
imp 6591 89
imp 2164 6592
imp 6593 89
imp 6594 89
all 6595
imp 6596 89
imp 6597 89
all 6598
imp 6599 89
+ 1129 312
= 6601 2371
+ 1158 341
= 6603 2206
s 2504
* 6605 5
s 6606
= 4354 6607
imp 6608 89
all 6609
imp 6610 89
* 1 6607
+ 6612 1158
= 17 6613
imp 6614 89
all 6615
imp 6616 89
imp 6617 89
imp 6611 6618
imp 6619 89
= 7 2815
imp 6621 89
all 6622
imp 6623 89
imp 6624 6133
all 6625
imp 6626 89
imp 6620 6627
imp 6628 89
imp 6629 89
imp 2164 6630
imp 6631 89
imp 6632 89
all 6633
imp 6634 89
imp 6635 89
all 6636
imp 6637 89
= 7 1129
imp 6639 89
all 6640
imp 6641 89
imp 6642 6133
all 6643
imp 6644 89
imp 4184 6645
imp 6646 89
imp 6647 89
imp 2164 6648
imp 6649 89
imp 6650 89
all 6651
imp 6652 89
imp 6653 89
all 6654
imp 6655 89
= 1045 1
imp 6656 6657
imp 6638 6658
imp 6604 6659
+ 1121 267
= 6661 3861
s 2815
* 6663 5
s 6664
= 350 6665
imp 6666 89
all 6667
imp 6668 89
* 1 6665
+ 6670 127
= 17 6671
imp 6672 89
all 6673
imp 6674 89
imp 6675 89
imp 6669 6676
imp 6677 89
= 7 2390
imp 6679 89
all 6680
imp 6681 89
+ 112 2389
s 6683
+ 6684 1
= 6685 5564
imp 6686 89
all 6687
imp 6688 89
= 311 3139
imp 6690 89
all 6691
imp 6692 89
imp 6693 2487
+ 3139 1
= 6695 248
imp 6696 89
all 6697
imp 6698 89
+ 4898 112
= 6700 312
= 169 5109
imp 6702 89
all 6703
imp 6704 89
imp 6705 306
all 6706
all 6707
* 5119 5
s 6709
= 350 6710
imp 6711 89
all 6712
imp 6713 89
* 1 6710
+ 6715 127
= 17 6716
imp 6717 89
all 6718
imp 6719 89
imp 6720 89
imp 6714 6721
imp 6722 89
imp 6723 89
imp 6708 6724
imp 6725 89
imp 6726 89
imp 266 6727
imp 6728 89
imp 6729 89
all 6730
imp 6731 89
imp 6732 89
all 6733
imp 6734 89
imp 6735 2537
imp 6736 89
imp 6737 89
imp 1513 6738
imp 6739 89
imp 6740 89
imp 6701 6741
imp 6742 89
imp 6743 89
all 6744
imp 6745 89
imp 6746 89
all 6747
imp 6748 89
imp 6749 89
all 6750
imp 6751 89
imp 6752 89
all 6753
imp 6754 89
imp 6699 6755
imp 6756 89
imp 6694 6757
imp 6758 89
= 169 5188
imp 6760 89
all 6761
imp 6762 89
imp 6763 6166
all 6764
all 6765
* 4817 5
s 6767
= 350 6768
imp 6769 89
all 6770
imp 6771 89
* 1 6768
+ 6773 127
= 17 6774
imp 6775 89
all 6776
imp 6777 89
imp 6778 89
imp 6772 6779
imp 6780 89
imp 6781 89
imp 6766 6782
imp 6783 89
imp 6784 89
imp 266 6785
imp 6786 89
imp 6787 89
all 6788
imp 6789 89
imp 6790 89
all 6791
imp 6792 89
imp 6793 5308
imp 6794 89
imp 6795 89
imp 6759 6796
imp 6797 89
imp 6798 89
imp 5649 6799
imp 6800 89
imp 6801 89
imp 5583 6802
imp 6803 89
imp 6804 89
all 6805
imp 6806 89
imp 6807 89
all 6808
imp 6809 89
imp 6810 89
all 6811
imp 6812 89
imp 6813 89
all 6814
imp 6815 89
imp 6816 89
all 6817
imp 6818 89
imp 6689 6819
imp 6689 89
imp 6821 191
imp 6822 89
imp 6820 6823
imp 6824 89
imp 6825 2313
imp 6826 89
imp 6827 89
imp 702 6828
imp 6829 89
imp 6830 89
all 6831
imp 6832 89
imp 6833 89
all 6834
imp 6835 89
imp 6682 6836
all 6837
imp 6838 89
imp 6678 6839
imp 6840 89
imp 6841 89
imp 2164 6842
imp 6843 89
imp 6844 89
all 6845
imp 6846 89
imp 6847 89
all 6848
imp 6849 89
= 388 1132
imp 6851 89
all 6852
imp 6853 89
+ 1137 112
= 17 6855
imp 6856 89
all 6857
imp 6858 89
imp 6859 89
imp 6854 6860
imp 6861 89
= 7 1158
imp 6863 89
all 6864
imp 6865 89
imp 6866 6836
all 6867
imp 6868 89
imp 6862 6869
imp 6870 89
imp 6871 89
imp 2164 6872
imp 6873 89
imp 6874 89
all 6875
imp 6876 89
imp 6877 89
all 6878
imp 6879 89
imp 6880 104
imp 6850 6881
imp 6662 6882
all 6883
+ 2205 17
= 6885 3131
s 2390
* 6887 5
s 6888
= 350 6889
imp 6890 89
all 6891
imp 6892 89
* 1 6889
+ 6894 127
= 17 6895
imp 6896 89
all 6897
imp 6898 89
imp 6899 89
imp 6893 6900
imp 6901 89
= 7 2746
imp 6903 89
all 6904
imp 6905 89
+ 112 2745
s 6907
+ 6908 1
= 6909 3147
imp 6910 89
all 6911
imp 6912 89
= 311 4501
imp 6914 89
all 6915
imp 6916 89
imp 6917 2487
+ 4501 1
= 6919 248
imp 6920 89
all 6921
imp 6922 89
+ 5188 112
= 6924 312
= 169 5397
imp 6926 89
all 6927
imp 6928 89
imp 6929 306
all 6930
all 6931
* 4820 5
s 6933
= 350 6934
imp 6935 89
all 6936
imp 6937 89
* 1 6934
+ 6939 127
= 17 6940
imp 6941 89
all 6942
imp 6943 89
imp 6944 89
imp 6938 6945
imp 6946 89
imp 6947 89
imp 6932 6948
imp 6949 89
imp 6950 89
imp 266 6951
imp 6952 89
imp 6953 89
all 6954
imp 6955 89
imp 6956 89
all 6957
imp 6958 89
imp 6959 2537
imp 6960 89
imp 6961 89
imp 1513 6962
imp 6963 89
imp 6964 89
imp 6925 6965
imp 6966 89
imp 6967 89
all 6968
imp 6969 89
imp 6970 89
all 6971
imp 6972 89
imp 6973 89
all 6974
imp 6975 89
imp 6976 89
all 6977
imp 6978 89
imp 6923 6979
imp 6980 89
imp 6918 6981
imp 6982 89
* 5 5118
s 6984
+ 6985 1
= 6986 292
imp 6987 89
all 6988
imp 6989 89
+ 297 6984
= 127 6991
imp 6992 89
all 6993
imp 6994 89
imp 6995 89
imp 6990 6996
imp 6997 89
imp 286 6998
imp 4894 6999
all 7000
all 7001
imp 7002 4915
imp 7003 89
imp 7004 89
imp 266 7005
imp 7006 89
imp 7007 89
all 7008
imp 7009 89
imp 7010 89
all 7011
imp 7012 89
imp 7013 5502
imp 7014 89
imp 7015 89
imp 6983 7016
imp 7017 89
imp 7018 89
imp 6323 7019
imp 7020 89
imp 7021 89
imp 6257 7022
imp 7023 89
imp 7024 89
all 7025
imp 7026 89
imp 7027 89
all 7028
imp 7029 89
imp 7030 89
all 7031
imp 7032 89
imp 7033 89
all 7034
imp 7035 89
imp 7036 89
all 7037
imp 7038 89
imp 6913 7039
imp 6913 89
imp 7041 191
imp 7042 89
imp 7040 7043
imp 7044 89
imp 7045 2313
imp 7046 89
imp 7047 89
imp 702 7048
imp 7049 89
imp 7050 89
all 7051
imp 7052 89
imp 7053 89
all 7054
imp 7055 89
imp 6906 7056
all 7057
imp 7058 89
imp 6902 7059
imp 7060 89
imp 7061 89
imp 2164 7062
imp 7063 89
imp 7064 89
all 7065
imp 7066 89
imp 7067 89
all 7068
imp 7069 89
imp 2988 7056
all 7071
imp 7072 89
imp 1400 7073
imp 7074 89
imp 7075 89
imp 2164 7076
imp 7077 89
imp 7078 89
all 7079
imp 7080 89
imp 7081 89
all 7082
imp 7083 89
imp 7084 104
imp 7070 7085
imp 6886 7086
all 7087
all 7088
= 2702 2504
s 2746
* 7091 5
s 7092
= 350 7093
imp 7094 89
all 7095
imp 7096 89
* 1 7093
+ 7098 127
= 17 7099
imp 7100 89
all 7101
imp 7102 89
imp 7103 89
imp 7097 7104
imp 7105 89
= 7 5564
imp 7107 89
all 7108
imp 7109 89
= 2710 4793
imp 7111 89
all 7112
imp 7113 89
= 2354 5189
imp 7115 89
all 7116
imp 7117 89
= 2359 4899
imp 7118 7119
+ 5189 1
= 7121 312
imp 7122 89
all 7123
imp 7124 89
imp 7125 1112
imp 7126 89
imp 7120 7127
imp 7128 89
s 5189
+ 7130 1
= 7131 312
imp 7132 89
all 7133
imp 7134 89
imp 7135 2377
= 2379 4820
v n38
s 7138
= 169 7139
imp 7140 89
all 7141
imp 7142 89
imp 7143 306
all 7144
all 7145
s 5593
* 7147 5
s 7148
= 311 7149
imp 7150 89
all 7151
imp 7152 89
* 1 7149
+ 7154 248
= 17 7155
imp 7156 89
all 7157
imp 7158 89
imp 7159 89
imp 7153 7160
imp 7161 89
imp 7162 89
imp 7146 7163
imp 7164 89
imp 7165 89
imp 266 7166
imp 7167 89
imp 7168 89
all 7169
imp 7170 89
imp 7171 89
all 7172
imp 7173 89
imp 7174 2461
imp 7175 89
imp 7176 89
imp 7137 7177
imp 7178 89
imp 7179 89
all 7180
imp 7181 89
imp 7182 89
all 7183
imp 7184 89
imp 7185 89
all 7186
imp 7187 89
imp 7188 89
all 7189
imp 7190 89
imp 7118 7191
imp 7192 89
imp 7136 7193
imp 7194 89
* 5 4819
s 7196
+ 7197 1
= 7198 292
imp 7199 89
all 7200
imp 7201 89
+ 297 7196
= 127 7203
imp 7204 89
all 7205
imp 7206 89
imp 7207 89
imp 7202 7208
imp 7209 89
imp 286 7210
imp 2201 7211
all 7212
all 7213
imp 7214 2898
imp 7215 89
imp 7216 89
imp 266 7217
imp 7218 89
imp 7219 89
all 7220
imp 7221 89
imp 7222 89
all 7223
imp 7224 89
imp 7225 5667
imp 7226 89
imp 7227 89
imp 2866 7228
imp 7229 89
imp 7230 89
imp 7195 7231
imp 7232 89
imp 7233 89
imp 7129 7234
imp 7235 89
imp 7236 89
all 7237
imp 7238 89
imp 7239 89
all 7240
imp 7241 89
imp 7242 89
all 7243
imp 7244 89
imp 7245 89
all 7246
imp 7247 89
imp 7248 89
all 7249
imp 7250 89
imp 7114 7251
imp 7114 89
imp 7253 191
imp 7254 89
imp 7252 7255
imp 7256 89
imp 7257 2313
imp 7258 89
imp 7259 89
imp 702 7260
imp 7261 89
imp 7262 89
all 7263
imp 7264 89
imp 7265 89
all 7266
imp 7267 89
imp 7110 7268
all 7269
imp 7270 89
imp 7106 7271
imp 7272 89
imp 7273 89
imp 2164 7274
imp 7275 89
imp 7276 89
all 7277
imp 7278 89
imp 7279 89
all 7280
imp 7281 89
imp 2988 7268
all 7283
imp 7284 89
imp 1400 7285
imp 7286 89
imp 7287 89
imp 2164 7288
imp 7289 89
imp 7290 89
all 7291
imp 7292 89
imp 7293 89
all 7294
imp 7295 89
imp 7296 104
imp 7282 7297
imp 7090 7298
all 7299
all 7300
all 7301
= 2702 2815
s 5564
* 7304 5
s 7305
= 350 7306
imp 7307 89
all 7308
imp 7309 89
* 1 7306
+ 7311 127
= 17 7312
imp 7313 89
all 7314
imp 7315 89
imp 7316 89
imp 7310 7317
imp 7318 89
= 7 3147
imp 7320 89
all 7321
imp 7322 89
= 2710 5085
imp 7324 89
all 7325
imp 7326 89
= 2354 4829
imp 7328 89
all 7329
imp 7330 89
= 2359 5189
imp 7331 7332
+ 4829 1
= 7334 312
imp 7335 89
all 7336
imp 7337 89
imp 7338 1112
imp 7339 89
imp 7333 7340
imp 7341 89
+ 4830 1
= 7343 312
imp 7344 89
all 7345
imp 7346 89
imp 7347 2377
= 2379 5110
v n39
s 7350
= 169 7351
imp 7352 89
all 7353
imp 7354 89
imp 7355 306
all 7356
all 7357
s 6267
* 7359 5
s 7360
= 311 7361
imp 7362 89
all 7363
imp 7364 89
* 1 7361
+ 7366 248
= 17 7367
imp 7368 89
all 7369
imp 7370 89
imp 7371 89
imp 7365 7372
imp 7373 89
imp 7374 89
imp 7358 7375
imp 7376 89
imp 7377 89
imp 266 7378
imp 7379 89
imp 7380 89
all 7381
imp 7382 89
imp 7383 89
all 7384
imp 7385 89
imp 7386 2461
imp 7387 89
imp 7388 89
imp 7349 7389
imp 7390 89
imp 7391 89
all 7392
imp 7393 89
imp 7394 89
all 7395
imp 7396 89
imp 7397 89
all 7398
imp 7399 89
imp 7400 89
all 7401
imp 7402 89
imp 7331 7403
imp 7404 89
imp 7348 7405
imp 7406 89
imp 2909 5747
imp 7408 89
imp 7409 89
imp 2866 7410
imp 7411 89
imp 7412 89
imp 7407 7413
imp 7414 89
imp 7415 89
imp 7342 7416
imp 7417 89
imp 7418 89
all 7419
imp 7420 89
imp 7421 89
all 7422
imp 7423 89
imp 7424 89
all 7425
imp 7426 89
imp 7427 89
all 7428
imp 7429 89
imp 7430 89
all 7431
imp 7432 89
imp 7327 7433
imp 7327 89
imp 7435 191
imp 7436 89
imp 7434 7437
imp 7438 89
imp 7439 2313
imp 7440 89
imp 7441 89
imp 702 7442
imp 7443 89
imp 7444 89
all 7445
imp 7446 89
imp 7447 89
all 7448
imp 7449 89
imp 7323 7450
all 7451
imp 7452 89
imp 7319 7453
imp 7454 89
imp 7455 89
imp 2164 7456
imp 7457 89
imp 7458 89
all 7459
imp 7460 89
imp 7461 89
all 7462
imp 7463 89
imp 2988 7450
all 7465
imp 7466 89
imp 1400 7467
imp 7468 89
imp 7469 89
imp 2164 7470
imp 7471 89
imp 7472 89
all 7473
imp 7474 89
imp 7475 89
all 7476
imp 7477 89
imp 7478 104
imp 7464 7479
imp 7303 7480
all 7481
all 7482
all 7483
all 7484
* 313 4819
s 7486
= 7 7487
imp 7488 89
all 7489
imp 7490 89
* 1 7487
+ 7492 5
= 5109 7493
imp 7494 89
all 7495
imp 7496 89
imp 7497 89
imp 7491 7498
imp 7499 89
imp 7500 2631
imp 7501 89
imp 7502 89
imp 2909 7503
imp 7504 89
imp 7505 89
imp 2866 7506
imp 7507 89
imp 7508 89
imp 2794 7509
imp 7510 89
imp 7511 89
imp 2729 7512
imp 7513 89
imp 7514 89
all 7515
imp 7516 89
imp 7517 89
all 7518
imp 7519 89
imp 7520 89
all 7521
imp 7522 89
imp 7523 89
all 7524
imp 7525 89
imp 7526 89
all 7527
imp 7528 89
imp 2714 7529
imp 7530 2957
imp 7531 89
imp 7532 2313
imp 7533 89
imp 7534 89
imp 702 7535
imp 7536 89
imp 7537 89
all 7538
imp 7539 89
imp 7540 89
all 7541
imp 7542 89
imp 2707 7543
all 7544
imp 7545 89
imp 1092 7546
imp 7547 89
imp 7548 89
imp 2164 7549
imp 7550 89
imp 7551 89
all 7552
imp 7553 89
imp 7554 89
all 7555
imp 7556 89
imp 2988 7543
all 7558
imp 7559 89
imp 1400 7560
imp 7561 89
imp 7562 89
imp 2164 7563
imp 7564 89
imp 7565 89
all 7566
imp 7567 89
imp 7568 89
all 7569
imp 7570 89
imp 7571 104
imp 7557 7572
imp 2703 7573
all 7574
all 7575
all 7576
all 7577
all 7578
= 5397 2917
imp 7580 89
all 7581
imp 7582 89
imp 7583 89
imp 2915 7584
imp 7585 89
imp 7586 2631
imp 7587 89
imp 7588 89
imp 2909 7589
imp 7590 89
imp 7591 89
imp 2866 7592
imp 7593 89
imp 7594 89
imp 2794 7595
imp 7596 89
imp 7597 89
imp 2729 7598
imp 7599 89
imp 7600 89
all 7601
imp 7602 89
imp 7603 89
all 7604
imp 7605 89
imp 7606 89
all 7607
imp 7608 89
imp 7609 89
all 7610
imp 7611 89
imp 7612 89
all 7613
imp 7614 89
imp 2714 7615
imp 7616 2957
imp 7617 89
imp 7618 2313
imp 7619 89
imp 7620 89
imp 702 7621
imp 7622 89
imp 7623 89
all 7624
imp 7625 89
imp 7626 89
all 7627
imp 7628 89
imp 2707 7629
all 7630
imp 7631 89
imp 1092 7632
imp 7633 89
imp 7634 89
imp 2164 7635
imp 7636 89
imp 7637 89
all 7638
imp 7639 89
imp 7640 89
all 7641
imp 7642 89
imp 2988 7629
all 7644
imp 7645 89
imp 1400 7646
imp 7647 89
imp 7648 89
imp 2164 7649
imp 7650 89
imp 7651 89
all 7652
imp 7653 89
imp 7654 89
all 7655
imp 7656 89
imp 7657 104
imp 7643 7658
imp 2703 7659
all 7660
all 7661
all 7662
all 7663
all 7664
all 7665
mp 3013 3841 3841
spec 3012 2562 7667
spec 7666 2205 7668
spec 7579 2371 7669
spec 7485 1158 7670
spec 7302 1129 7671
spec 7089 312 7672
spec 6884 267 7673
spec 6660 1 7674
mp 6602 7675 3841
mp 6600 7676 3841
mp 5977 7677 3841
refl 267
law 7679
subst 6566 267 1 7678 7680
refl 1
law 7682
subst 6565 1 267 7681 7683
* 6558 1
+ 1045 7685
= 7686 6563
= 1 6559
= 1 267
refl 341
law 7690
subst 7689 341 6555 3841 7691
refl 6555
law 7693
subst 7688 6555 341 7692 7694
refl 6519
law 7696
subst 7687 341 6555 7695 7697
subst 6564 267 1 7684 7698
* 248 1166
* 127 7700
* 1166 1121
* 248 7702
* 127 7703
+ 7701 7704
+ 1 7705
+ 5 6560
= 1 7707
= 7707 8
= 6560 1
+ 1166 7702
* 127 248
* 7711 7712
* 1129 2205
+ 1129 7714
* 248 389
* 7715 7716
= 7717 1
* 1166 7712
* 7702 7712
+ 7719 7720
* 1129 7716
* 7714 7716
+ 7722 7723
= 7724 1
+ 7701 7720
* 389 1129
* 248 7727
+ 7728 7723
+ 7728 1
= 7729 7730
= 7723 1
* 248 1121
* 127 7733
* 1166 7734
* 389 2205
* 248 7736
* 1129 7737
= 7738 1
* 1166 7733
* 127 7740
* 1129 7736
* 248 7742
* 248 1
= 7743 7744
= 7742 1
* 7700 1121
* 7727 1
* 1129 1
* 389 7749
= 7748 7750
* 351 5
* 7752 1
* 351 59
= 7753 7754
all 7755
spec 86 248 3841
spec 7756 1166 7757
spec 7751 1121 7758
* 1166 248
* 7760 1121
* 1129 389
* 7762 2205
* 1 2205
= 7763 7764
* 1 1129
= 7749 7766
spec 66 1166 3841
spec 7767 248 7768
refl 7761
law 7770
subst 7765 7760 7700 7769 7771
= 1 7763
* 7762 1
* 389 1
* 1129 7775
= 7774 7776
* 1158 5
* 7778 1
* 1158 59
= 7779 7780
all 7781
spec 86 1166 3841
spec 7782 248 7783
spec 7777 1121 7784
subst 7773 7761 7740 7785 7771
subst 7746 7761 7747 7772 7786
subst 7746 7747 7703 7759 7787
refl 7741
law 7789
subst 7745 7740 7703 7788 7790
* 127 1166
* 7792 7733
* 248 1129
* 7794 1
* 248 7749
= 7795 7796
* 389 5
* 7798 1
* 389 59
= 7799 7800
all 7801
spec 86 127 3841
spec 7802 1166 7803
spec 7797 7733 7804
* 1166 127
* 7806 7733
* 1129 248
* 7808 7736
* 1 7736
= 7809 7810
spec 7767 127 7768
refl 7807
law 7813
subst 7811 7806 7792 7812 7814
= 1 7809
* 7808 1
* 1129 7744
= 7817 7818
spec 7782 127 7783
spec 7819 7733 7820
subst 7816 7807 7735 7821 7814
subst 7739 7807 7793 7815 7822
subst 7739 7793 7741 7805 7823
subst 7739 7741 7704 7791 7824
* 1121 7712
* 1166 7826
* 2205 7716
* 1129 7828
= 7829 7749
= 7828 1
* 1121 248
* 127 7832
* 2205 389
* 248 7834
= 7835 7744
* 2205 1
= 7837 7764
spec 66 1121 3841
spec 7838 248 7839
refl 7833
law 7841
subst 7836 7832 7733 7840 7842
* 127 1121
* 7844 248
* 248 2205
* 7846 1
* 248 7837
= 7847 7848
spec 7802 1121 7803
spec 7849 248 7850
* 1121 127
* 7852 248
* 2205 248
* 7854 389
* 1 389
= 7855 7856
spec 7838 127 7839
refl 7853
law 7859
subst 7857 7852 7844 7858 7860
= 1 7855
* 7854 1
* 2205 7744
= 7863 7864
* 2562 5
* 7866 1
* 2562 59
= 7867 7868
all 7869
spec 86 1121 3841
spec 7870 127 7871
spec 7865 248 7872
subst 7862 7853 7826 7873 7860
subst 7831 7853 7845 7861 7874
subst 7831 7845 7833 7851 7875
subst 7831 7833 7734 7843 7876
refl 7827
law 7878
subst 7830 7826 7734 7877 7879
* 7714 1
* 1129 7837
= 7881 7882
spec 7782 1121 7783
spec 7883 7712 7884
subst 7732 7827 7735 7880 7885
subst 7732 7735 7704 7825 7886
refl 7726
law 7888
subst 7731 7720 7704 7887 7889
+ 1 7723
= 7724 7891
= 7722 1
* 127 7760
* 248 7762
= 7895 7744
refl 7894
law 7897
subst 7896 7760 7700 7769 7898
* 7792 248
spec 7797 248 7804
* 7806 248
* 7808 389
= 7903 7856
refl 7902
law 7905
subst 7904 7806 7792 7812 7906
= 1 7903
spec 7819 248 7820
subst 7908 7902 7719 7909 7906
subst 7893 7902 7900 7907 7910
subst 7893 7900 7894 7901 7911
subst 7893 7894 7701 7899 7912
refl 7721
law 7914
subst 7892 7719 7701 7913 7915
subst 7725 7726 7705 7890 7916
* 7715 1
+ 7749 7881
= 7918 7919
+ 1158 5
* 7921 1
* 1158 1
+ 7923 59
= 7922 7924
all 7925
spec 80 1166 3841
spec 7926 7702 7927
spec 7920 7712 7928
subst 7718 7721 7705 7917 7929
* 7711 6555
* 7715 6559
= 7932 7918
= 7775 7856
spec 66 248 3841
spec 7934 127 7935
refl 7931
law 7937
subst 7933 6555 7712 7936 7938
* 1 6559
= 6560 7940
= 6558 1
+ 51 1121
* 7943 1166
+ 51 2205
* 7945 1129
= 7946 1
* 51 1166
* 1121 1166
+ 7948 7949
* 51 1129
* 2205 1129
+ 7951 7952
= 7953 1
+ 1166 7949
+ 1129 7952
= 7956 2489
spec 7838 1166 7839
refl 7955
law 7959
subst 7957 7949 7702 7958 7960
+ 1 7952
= 7953 7962
spec 56 1166 3841
refl 7950
law 7965
subst 7963 7948 1166 7964 7966
subst 7954 7955 7711 7961 7967
* 7945 1
+ 55 7837
= 7969 7970
+ 51 5
* 7972 1
+ 55 59
= 7973 7974
all 7975
spec 80 51 3841
spec 7976 1121 7977
spec 7971 1166 7978
subst 7947 7950 7711 7968 7979
= 6558 7766
= 2206 1
+ 1121 51
+ 1 2205
= 2721 7984
spec 15 1121 3841
spec 7985 51 7986
+ 2205 51
= 1 7988
= 7988 1
+ 1121 0
s 7991
+ 2205 0
s 7993
= 7994 193
add0 1121
law 7996
refl 7992
law 7998
subst 7995 7991 1121 7997 7999
addS 1121 0
law 8001
subst 7990 7992 2371 8000 8002
refl 7983
law 8004
subst 7989 7983 2371 8003 8005
subst 7982 7983 7943 7987 8006
refl 6517
law 8008
subst 7981 2371 7943 8007 8009
subst 7942 7944 7711 7980 8010
refl 6556
law 8012
subst 7941 6517 7711 8011 8013
subst 7710 7931 7713 7939 8014
subst 7710 7713 7705 7930 8015
refl 6557
law 8017
subst 7709 6556 7705 8016 8018
subst 7708 6557 7706 8019 8018
= 6553 8
= 6552 1
+ 7712 7734
* 8023 1166
+ 7716 7737
* 8025 1129
= 8026 1
* 7712 1166
* 7734 1166
+ 8028 8029
* 7716 1129
* 7737 1129
+ 8031 8032
= 8033 1
+ 7701 8029
+ 7728 8032
= 8036 7730
= 8032 1
* 7733 1166
* 127 8039
* 7736 1129
* 248 8041
= 8042 7744
= 8041 1
* 248 7949
* 389 7952
= 8046 7775
refl 8045
law 8048
subst 8047 7949 7702 7958 8049
* 7736 1
* 389 7837
= 8051 8052
spec 7756 1121 7757
spec 8053 1166 8054
subst 8044 8045 7703 8050 8055
refl 8040
law 8057
subst 8043 8039 7703 8056 8058
* 7737 1
* 248 8051
= 8060 8061
spec 7802 7733 7803
spec 8062 1166 8063
subst 8038 8040 7704 8059 8064
refl 8035
law 8066
subst 8037 8029 7704 8065 8067
+ 1 8032
= 8033 8069
* 7716 1
* 248 7775
= 8071 8072
spec 7802 248 7803
spec 8073 1166 8074
refl 8030
law 8076
subst 8070 8028 7701 8075 8077
subst 8034 8035 7705 8068 8078
* 8025 1
+ 8071 8060
= 8080 8081
* 389 351
+ 8083 5
* 8084 1
* 8083 1
+ 8086 59
= 8085 8087
all 8088
spec 80 7712 3841
spec 8089 7734 8090
spec 8082 1166 8091
subst 8027 8030 7705 8079 8092
= 6552 7766
= 6551 1
+ 248 7733
* 8096 127
+ 389 7736
* 8098 248
= 8099 1
* 7733 127
+ 6555 8101
* 7736 248
+ 6559 8103
= 8104 1
+ 7712 8101
+ 7716 8103
+ 7716 1
= 8107 8108
= 8103 1
* 248 7844
* 389 7846
= 8112 1
* 7712 1121
spec 8073 1121 8074
* 6555 1121
* 6559 2205
= 8117 7764
refl 8116
law 8119
subst 8118 6555 7712 7936 8120
= 1 8117
* 6559 1
* 389 7744
= 8123 8124
spec 7756 127 7757
spec 8125 1121 8126
subst 8122 8116 8111 8127 8120
subst 8113 8116 8114 8121 8128
subst 8113 8114 7734 8115 8129
* 248 7852
* 389 7854
= 8132 7775
refl 8131
law 8134
subst 8133 7852 7844 7858 8135
spec 8053 127 8054
subst 8110 8131 8111 8136 8137
subst 8110 8111 7734 8130 8138
refl 8106
law 8140
subst 8109 8101 7734 8139 8141
+ 1 8103
= 8104 8143
refl 8102
law 8145
subst 8144 6555 7712 7936 8146
subst 8105 8106 8023 8142 8147
* 8098 1
+ 7775 8051
= 8149 8150
+ 351 5
* 8152 1
* 351 1
+ 8154 59
= 8153 8155
all 8156
spec 80 248 3841
spec 8157 7733 8158
spec 8151 127 8159
subst 8100 8102 8023 8148 8160
* 1 248
= 6551 8162
= 6550 1
* 7943 248
* 7945 389
= 8166 1
* 51 248
+ 8168 7832
* 51 389
+ 8170 7834
= 8171 1
+ 248 7832
+ 389 7834
= 8174 1114
refl 8173
law 8176
subst 8175 7832 7733 7840 8177
+ 1 7834
= 8171 8179
spec 56 248 3841
refl 8169
law 8182
subst 8180 8168 248 8181 8183
subst 8172 8173 8096 8178 8184
spec 7971 248 7978
subst 8167 8169 8096 8185 8186
= 6550 7856
refl 6546
law 8189
subst 8188 2371 7943 8007 8190
subst 8164 8165 8096 8187 8191
refl 6547
law 8193
subst 8163 6546 8096 8192 8194
subst 8095 8097 8023 8161 8195
refl 6548
law 8197
subst 8094 6547 8023 8196 8198
subst 8022 8024 7705 8093 8199
refl 6549
law 8201
subst 8021 6548 7705 8200 8202
subst 6554 7706 6557 8020 8203
subst 6554 6557 6519 7699 8204
+ 1 6543
= 8206 6553
= 1 6540
= 2730 248
imp 8209 89
all 8210
imp 8211 89
imp 8212 191
= 2190 2205
imp 8214 89
all 8215
imp 8216 89
= 2195 2503
imp 2773 2260
imp 8219 89
imp 8220 89
imp 8218 8221
imp 8222 89
imp 8223 89
all 8224
imp 8225 89
imp 8226 89
all 8227
imp 8228 89
imp 8229 89
all 8230
imp 8231 89
imp 8232 89
all 8233
imp 8234 89
imp 8217 8235
imp 8236 89
imp 8213 8237
imp 8238 89
imp 8239 2283
imp 8240 89
imp 8241 89
imp 4353 8242
imp 8243 89
imp 8244 89
all 8245
imp 8246 89
imp 8247 89
all 8248
imp 8249 89
imp 8250 2313
imp 8251 89
imp 8252 89
imp 702 8253
imp 8254 89
imp 8255 89
all 8256
imp 8257 89
imp 8258 89
all 8259
imp 8260 89
imp 5905 8261
all 8262
imp 8263 89
imp 1501 8264
imp 8265 89
imp 8266 89
imp 2164 8267
imp 8268 89
imp 8269 89
all 8270
imp 8271 89
imp 8272 89
all 8273
imp 8274 89
= 3829 2208
imp 8276 89
all 8277
imp 8278 89
+ 2213 341
= 17 8280
imp 8281 89
all 8282
imp 8283 89
imp 8284 89
imp 8279 8285
imp 8286 89
imp 8287 89
imp 2885 8288
imp 8289 89
imp 8290 89
imp 266 8291
imp 8292 89
imp 8293 89
all 8294
imp 8295 89
imp 8296 89
all 8297
imp 8298 89
+ 3965 1
= 8300 1158
imp 8301 89
all 8302
imp 8303 89
= 351 0
imp 8304 8305
= 2800 2206
imp 8307 89
all 8308
imp 8309 89
= 2805 2504
= 169 3147
imp 8312 89
all 8313
imp 8314 89
imp 8315 306
all 8316
all 8317
= 311 7093
imp 8319 89
all 8320
imp 8321 89
+ 7098 248
= 17 8323
imp 8324 89
all 8325
imp 8326 89
imp 8327 89
imp 8322 8328
imp 8329 89
imp 8330 89
imp 8318 8331
imp 8332 89
imp 8333 89
imp 266 8334
imp 8335 89
imp 8336 89
all 8337
imp 8338 89
imp 8339 89
all 8340
imp 8341 89
* 59 1045
= 8343 17
imp 8344 89
imp 417 8345
imp 8346 89
imp 8347 89
imp 2842 8348
imp 8349 89
imp 8350 89
imp 8342 8351
imp 8352 89
imp 8353 89
imp 8311 8354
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
imp 8365 89
all 8366
imp 8367 89
imp 8310 8368
imp 8369 89
imp 8306 8370
imp 8371 89
s 3861
+ 8373 1
= 8374 1121
imp 8375 89
all 8376
imp 8377 89
= 312 0
imp 8378 8379
= 2362 3861
imp 8381 89
all 8382
imp 8383 89
+ 2197 112
= 8385 2815
= 169 4793
imp 8387 89
all 8388
imp 8389 89
imp 8390 306
all 8391
all 8392
= 311 7306
imp 8394 89
all 8395
imp 8396 89
+ 7311 248
= 17 8398
imp 8399 89
all 8400
imp 8401 89
imp 8402 89
imp 8397 8403
imp 8404 89
imp 8405 89
imp 8393 8406
imp 8407 89
imp 8408 89
imp 266 8409
imp 8410 89
imp 8411 89
all 8412
imp 8413 89
imp 8414 89
all 8415
imp 8416 89
= 350 2392
imp 8418 89
all 8419
imp 8420 89
+ 2397 127
= 17 8422
imp 8423 89
all 8424
imp 8425 89
imp 8426 89
imp 8421 8427
imp 8428 89
imp 8429 89
imp 2388 8430
imp 8431 89
imp 8432 89
imp 266 8433
imp 8434 89
imp 8435 89
all 8436
imp 8437 89
imp 8438 89
all 8439
imp 8440 89
* 59 1166
= 8442 17
imp 8443 89
imp 417 8444
imp 8445 89
imp 8446 89
imp 8441 8447
imp 8448 89
imp 8449 89
imp 8417 8450
imp 8451 89
imp 8452 89
imp 8386 8453
imp 8454 89
imp 8455 89
all 8456
imp 8457 89
imp 8458 89
all 8459
imp 8460 89
imp 8461 89
all 8462
imp 8463 89
imp 8464 89
all 8465
imp 8466 89
imp 8384 8467
imp 8468 89
imp 8380 8469
imp 8470 89
= 169 2503
imp 8472 89
all 8473
imp 8474 89
* 5 2814
s 8476
+ 8477 1
= 8478 292
imp 8479 89
all 8480
imp 8481 89
+ 297 8476
= 127 8483
imp 8484 89
all 8485
imp 8486 89
imp 8487 89
imp 8482 8488
imp 8489 89
imp 286 8490
imp 8475 8491
all 8492
all 8493
* 3861 5
s 8495
= 2184 8496
imp 8497 89
all 8498
imp 8499 89
* 1 8496
+ 8501 267
= 17 8502
imp 8503 89
all 8504
imp 8505 89
imp 8506 89
imp 8500 8507
imp 8508 89
imp 8509 89
imp 8494 8510
imp 8511 89
imp 8512 89
imp 266 8513
imp 8514 89
imp 8515 89
all 8516
imp 8517 89
imp 8518 89
all 8519
imp 8520 89
imp 1182 6645
imp 8522 89
imp 8523 89
imp 2164 8524
imp 8525 89
imp 8526 89
all 8527
imp 8528 89
imp 8529 89
all 8530
imp 8531 89
+ 3861 1
= 8533 248
imp 8534 89
all 8535
imp 8536 89
imp 8537 191
= 2190 2562
imp 8539 89
all 8540
imp 8541 89
= 2195 2814
= 169 4344
imp 8544 89
all 8545
imp 8546 89
imp 8547 306
all 8548
all 8549
* 5564 5
s 8551
= 311 8552
imp 8553 89
all 8554
imp 8555 89
* 1 8552
+ 8557 248
= 17 8558
imp 8559 89
all 8560
imp 8561 89
imp 8562 89
imp 8556 8563
imp 8564 89
imp 8565 89
imp 8550 8566
imp 8567 89
imp 8568 89
imp 266 8569
imp 8570 89
imp 8571 89
all 8572
imp 8573 89
imp 8574 89
all 8575
imp 8576 89
imp 8577 2260
imp 8578 89
imp 8579 89
imp 8543 8580
imp 8581 89
imp 8582 89
all 8583
imp 8584 89
imp 8585 89
all 8586
imp 8587 89
imp 8588 89
all 8589
imp 8590 89
imp 8591 89
all 8592
imp 8593 89
imp 8542 8594
imp 8595 89
imp 8538 8596
imp 8597 89
imp 8598 2283
imp 8599 89
imp 8600 89
imp 4463 8601
imp 8602 89
imp 8603 89
all 8604
imp 8605 89
imp 8606 89
all 8607
imp 8608 89
imp 8609 2313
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
imp 6642 8620
all 8621
imp 8622 89
imp 4184 8623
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
* 6525 1
= 5 8635
imp 8634 8636
imp 8532 8637
imp 8521 8638
imp 8471 8639
imp 6604 8640
+ 6567 1
= 8642 2205
imp 8643 89
all 8644
imp 8645 89
= 341 0
imp 8646 8647
= 2721 3131
imp 8649 89
all 8650
imp 8651 89
= 3205 2390
= 169 5085
imp 8654 89
all 8655
imp 8656 89
imp 8657 306
all 8658
all 8659
s 3147
* 8661 5
s 8662
= 311 8663
imp 8664 89
all 8665
imp 8666 89
* 1 8663
+ 8668 248
= 17 8669
imp 8670 89
all 8671
imp 8672 89
imp 8673 89
imp 8667 8674
imp 8675 89
imp 8676 89
imp 8660 8677
imp 8678 89
imp 8679 89
imp 266 8680
imp 8681 89
imp 8682 89
all 8683
imp 8684 89
imp 8685 89
all 8686
imp 8687 89
* 59 1129
= 8689 17
imp 8690 89
imp 417 8691
imp 8692 89
imp 8693 89
imp 3230 8694
imp 8695 89
imp 8696 89
imp 8688 8697
imp 8698 89
imp 8699 89
imp 8653 8700
imp 8701 89
imp 8702 89
all 8703
imp 8704 89
imp 8705 89
all 8706
imp 8707 89
imp 8708 89
all 8709
imp 8710 89
imp 8711 89
all 8712
imp 8713 89
imp 8652 8714
imp 8715 89
imp 8648 8716
imp 8717 89
+ 1486 1
= 8719 3279
imp 8720 89
all 8721
imp 8722 89
+ 3284 1045
= 17 8724
imp 8725 89
all 8726
imp 8727 89
imp 8728 89
imp 8723 8729
imp 8730 89
imp 8731 89
imp 3277 8732
imp 8733 89
imp 8734 89
imp 266 8735
imp 8736 89
imp 8737 89
all 8738
imp 8739 89
imp 8740 89
all 8741
imp 8742 89
imp 3908 6869
imp 8744 89
imp 8745 89
imp 2164 8746
imp 8747 89
imp 8748 89
all 8749
imp 8750 89
imp 8751 89
all 8752
imp 8753 89
* 310 3139
s 8755
= 169 8756
imp 8757 89
all 8758
imp 8759 89
* 1 8756
+ 8761 17
= 4501 8762
imp 8763 89
all 8764
imp 8765 89
imp 8766 89
imp 8760 8767
imp 8768 89
= 3132 248
imp 8770 89
all 8771
imp 8772 89
imp 8773 191
= 2190 2197
imp 8775 89
all 8776
imp 8777 89
= 2195 2389
imp 3174 2260
imp 8780 89
imp 8781 89
imp 8779 8782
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
imp 8793 89
all 8794
imp 8795 89
imp 8778 8796
imp 8797 89
imp 8774 8798
imp 8799 89
imp 8800 2283
imp 8801 89
imp 8802 89
imp 8769 8803
imp 8804 89
imp 8805 89
all 8806
imp 8807 89
imp 8808 89
all 8809
imp 8810 89
imp 8811 2313
imp 8812 89
imp 8813 89
imp 702 8814
imp 8815 89
imp 8816 89
all 8817
imp 8818 89
imp 8819 89
all 8820
imp 8821 89
imp 6866 8822
all 8823
imp 8824 89
imp 6862 8825
imp 8826 89
imp 8827 89
imp 2164 8828
imp 8829 89
imp 8830 89
all 8831
imp 8832 89
imp 8833 89
all 8834
imp 8835 89
* 341 312
* 8837 1
= 5 8838
imp 8836 8839
imp 8754 8840
imp 8743 8841
imp 8718 8842
imp 6662 8843
all 8844
+ 2205 1045
= 8846 3131
+ 6605 1
= 8848 2562
imp 8849 89
all 8850
imp 8851 89
= 267 0
imp 8852 8853
+ 2562 1
= 8855 2504
imp 8856 89
all 8857
imp 8858 89
+ 2814 112
= 8860 2746
= 169 5373
imp 8862 89
all 8863
imp 8864 89
imp 8865 306
all 8866
all 8867
* 4809 5
s 8869
= 311 8870
imp 8871 89
all 8872
imp 8873 89
* 1 8870
+ 8875 248
= 17 8876
imp 8877 89
all 8878
imp 8879 89
imp 8880 89
imp 8874 8881
imp 8882 89
imp 8883 89
imp 8868 8884
imp 8885 89
imp 8886 89
imp 266 8887
imp 8888 89
imp 8889 89
all 8890
imp 8891 89
imp 8892 89
all 8893
imp 8894 89
= 350 8552
imp 8896 89
all 8897
imp 8898 89
+ 8557 127
= 17 8900
imp 8901 89
all 8902
imp 8903 89
imp 8904 89
imp 8899 8905
imp 8906 89
imp 8907 89
imp 8550 8908
imp 8909 89
imp 8910 89
imp 266 8911
imp 8912 89
imp 8913 89
all 8914
imp 8915 89
imp 8916 89
all 8917
imp 8918 89
* 59 1158
= 8920 17
imp 8921 89
imp 417 8922
imp 8923 89
imp 8924 89
imp 8919 8925
imp 8926 89
imp 8927 89
imp 8895 8928
imp 8929 89
imp 8930 89
imp 8861 8931
imp 8932 89
imp 8933 89
all 8934
imp 8935 89
imp 8936 89
all 8937
imp 8938 89
imp 8939 89
all 8940
imp 8941 89
imp 8942 89
all 8943
imp 8944 89
imp 8859 8945
imp 8946 89
imp 8854 8947
imp 8948 89
* 5 2745
s 8950
+ 8951 1
= 8952 292
imp 8953 89
all 8954
imp 8955 89
+ 297 8950
= 127 8957
imp 8958 89
all 8959
imp 8960 89
imp 8961 89
imp 8956 8962
imp 8963 89
imp 286 8964
imp 2499 8965
all 8966
all 8967
imp 8968 4267
imp 8969 89
imp 8970 89
imp 266 8971
imp 8972 89
imp 8973 89
all 8974
imp 8975 89
imp 8976 89
all 8977
imp 8978 89
= 7 1121
imp 8980 89
all 8981
imp 8982 89
imp 8983 7056
all 8984
imp 8985 89
imp 2440 8986
imp 8987 89
imp 8988 89
imp 2164 8989
imp 8990 89
imp 8991 89
all 8992
imp 8993 89
imp 8994 89
all 8995
imp 8996 89
= 388 2427
imp 8998 89
all 8999
imp 9000 89
+ 2432 112
= 17 9002
imp 9003 89
all 9004
imp 9005 89
imp 9006 89
imp 9001 9007
imp 9008 89
* 310 4501
s 9010
= 169 9011
imp 9012 89
all 9013
imp 9014 89
* 1 9011
+ 9016 17
= 4816 9017
imp 9018 89
all 9019
imp 9020 89
imp 9021 89
imp 9015 9022
imp 9023 89
+ 2504 1
= 9025 248
imp 9026 89
all 9027
imp 9028 89
imp 9029 191
= 2190 2503
imp 9031 89
all 9032
imp 9033 89
= 2195 2745
imp 4954 306
all 9036
all 9037
= 311 4975
imp 9039 89
all 9040
imp 9041 89
+ 4980 248
= 17 9043
imp 9044 89
all 9045
imp 9046 89
imp 9047 89
imp 9042 9048
imp 9049 89
imp 9050 89
imp 9038 9051
imp 9052 89
imp 9053 89
imp 266 9054
imp 9055 89
imp 9056 89
all 9057
imp 9058 89
imp 9059 89
all 9060
imp 9061 89
imp 9062 2260
imp 9063 89
imp 9064 89
imp 9035 9065
imp 9066 89
imp 9067 89
all 9068
imp 9069 89
imp 9070 89
all 9071
imp 9072 89
imp 9073 89
all 9074
imp 9075 89
imp 9076 89
all 9077
imp 9078 89
imp 9034 9079
imp 9080 89
imp 9030 9081
imp 9082 89
imp 9083 2283
imp 9084 89
imp 9085 89
imp 9024 9086
imp 9087 89
imp 9088 89
all 9089
imp 9090 89
imp 9091 89
all 9092
imp 9093 89
imp 9094 2313
imp 9095 89
imp 9096 89
imp 702 9097
imp 9098 89
imp 9099 89
all 9100
imp 9101 89
imp 9102 89
all 9103
imp 9104 89
imp 8983 9105
all 9106
imp 9107 89
imp 9009 9108
imp 9109 89
imp 9110 89
imp 2164 9111
imp 9112 89
imp 9113 89
all 9114
imp 9115 89
imp 9116 89
all 9117
imp 9118 89
* 267 17
* 9120 1
= 5 9121
imp 9119 9122
imp 8997 9123
imp 8979 9124
imp 8949 9125
imp 8847 9126
all 9127
all 9128
+ 2562 1166
= 9130 2504
+ 6663 1
= 9132 2197
imp 9133 89
all 9134
imp 9135 89
imp 9136 2377
= 3122 2815
imp 9138 89
all 9139
imp 9140 89
+ 2389 112
= 9142 5564
= 169 4817
imp 9144 89
all 9145
imp 9146 89
imp 9147 306
all 9148
all 9149
* 5101 5
s 9151
= 311 9152
imp 9153 89
all 9154
imp 9155 89
* 1 9152
+ 9157 248
= 17 9158
imp 9159 89
all 9160
imp 9161 89
imp 9162 89
imp 9156 9163
imp 9164 89
imp 9165 89
imp 9150 9166
imp 9167 89
imp 9168 89
imp 266 9169
imp 9170 89
imp 9171 89
all 9172
imp 9173 89
imp 9174 89
all 9175
imp 9176 89
= 350 3149
imp 9178 89
all 9179
imp 9180 89
+ 3154 127
= 17 9182
imp 9183 89
all 9184
imp 9185 89
imp 9186 89
imp 9181 9187
imp 9188 89
imp 9189 89
imp 3146 9190
imp 9191 89
imp 9192 89
imp 266 9193
imp 9194 89
imp 9195 89
all 9196
imp 9197 89
imp 9198 89
all 9199
imp 9200 89
imp 9201 2458
imp 9202 89
imp 9203 89
imp 9177 9204
imp 9205 89
imp 9206 89
imp 9143 9207
imp 9208 89
imp 9209 89
all 9210
imp 9211 89
imp 9212 89
all 9213
imp 9214 89
imp 9215 89
all 9216
imp 9217 89
imp 9218 89
all 9219
imp 9220 89
imp 9141 9221
imp 9222 89
imp 9137 9223
imp 9224 89
* 5 2381
s 9226
+ 9227 1
= 9228 292
imp 9229 89
all 9230
imp 9231 89
+ 297 9226
= 127 9233
imp 9234 89
all 9235
imp 9236 89
imp 9237 89
imp 9232 9238
imp 9239 89
imp 286 9240
imp 2810 9241
all 9242
all 9243
imp 9244 4377
imp 9245 89
imp 9246 89
imp 266 9247
imp 9248 89
imp 9249 89
all 9250
imp 9251 89
imp 9252 89
all 9253
imp 9254 89
= 7 2205
imp 9256 89
all 9257
imp 9258 89
+ 112 2381
s 9260
+ 9261 1
= 9262 4793
imp 9263 89
all 9264
imp 9265 89
= 311 4816
imp 9267 89
all 9268
imp 9269 89
imp 9270 2487
+ 4816 1
= 9272 248
imp 9273 89
all 9274
imp 9275 89
+ 4828 112
= 9277 312
= 169 5592
imp 9279 89
all 9280
imp 9281 89
imp 9282 306
all 9283
all 9284
* 5110 5
s 9286
= 350 9287
imp 9288 89
all 9289
imp 9290 89
* 1 9287
+ 9292 127
= 17 9293
imp 9294 89
all 9295
imp 9296 89
imp 9297 89
imp 9291 9298
imp 9299 89
imp 9300 89
imp 9285 9301
imp 9302 89
imp 9303 89
imp 266 9304
imp 9305 89
imp 9306 89
all 9307
imp 9308 89
imp 9309 89
all 9310
imp 9311 89
imp 9312 2537
imp 9313 89
imp 9314 89
imp 1513 9315
imp 9316 89
imp 9317 89
imp 9278 9318
imp 9319 89
imp 9320 89
all 9321
imp 9322 89
imp 9323 89
all 9324
imp 9325 89
imp 9326 89
all 9327
imp 9328 89
imp 9329 89
all 9330
imp 9331 89
imp 9276 9332
imp 9333 89
imp 9271 9334
imp 9335 89
imp 5184 7211
all 9337
all 9338
imp 9339 5205
imp 9340 89
imp 9341 89
imp 266 9342
imp 9343 89
imp 9344 89
all 9345
imp 9346 89
imp 9347 89
all 9348
imp 9349 89
imp 9350 5667
imp 9351 89
imp 9352 89
imp 9336 9353
imp 9354 89
imp 9355 89
imp 7195 9356
imp 9357 89
imp 9358 89
imp 7129 9359
imp 9360 89
imp 9361 89
all 9362
imp 9363 89
imp 9364 89
all 9365
imp 9366 89
imp 9367 89
all 9368
imp 9369 89
imp 9370 89
all 9371
imp 9372 89
imp 9373 89
all 9374
imp 9375 89
imp 9266 9376
imp 9266 89
imp 9378 191
imp 9379 89
imp 9377 9380
imp 9381 89
imp 9382 2313
imp 9383 89
imp 9384 89
imp 702 9385
imp 9386 89
imp 9387 89
all 9388
imp 9389 89
imp 9390 89
all 9391
imp 9392 89
imp 9259 9393
all 9394
imp 9395 89
imp 2600 9396
imp 9397 89
imp 9398 89
imp 2164 9399
imp 9400 89
imp 9401 89
all 9402
imp 9403 89
imp 9404 89
all 9405
imp 9406 89
= 388 2587
imp 9408 89
all 9409
imp 9410 89
+ 2592 112
= 17 9412
imp 9413 89
all 9414
imp 9415 89
imp 9416 89
imp 9411 9417
imp 9418 89
* 310 4816
s 9420
= 169 9421
imp 9422 89
all 9423
imp 9424 89
* 1 9421
+ 9426 17
= 4898 9427
imp 9428 89
all 9429
imp 9430 89
imp 9431 89
imp 9425 9432
imp 9433 89
+ 2815 1
= 9435 248
imp 9436 89
all 9437
imp 9438 89
imp 9439 191
= 2190 2814
imp 9441 89
all 9442
imp 9443 89
= 2195 2381
imp 5244 306
all 9446
all 9447
= 311 5265
imp 9449 89
all 9450
imp 9451 89
+ 5270 248
= 17 9453
imp 9454 89
all 9455
imp 9456 89
imp 9457 89
imp 9452 9458
imp 9459 89
imp 9460 89
imp 9448 9461
imp 9462 89
imp 9463 89
imp 266 9464
imp 9465 89
imp 9466 89
all 9467
imp 9468 89
imp 9469 89
all 9470
imp 9471 89
imp 9472 2260
imp 9473 89
imp 9474 89
imp 9445 9475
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
imp 9486 89
all 9487
imp 9488 89
imp 9444 9489
imp 9490 89
imp 9440 9491
imp 9492 89
imp 9493 2283
imp 9494 89
imp 9495 89
imp 9434 9496
imp 9497 89
imp 9498 89
all 9499
imp 9500 89
imp 9501 89
all 9502
imp 9503 89
imp 9504 2313
imp 9505 89
imp 9506 89
imp 702 9507
imp 9508 89
imp 9509 89
all 9510
imp 9511 89
imp 9512 89
all 9513
imp 9514 89
imp 9259 9515
all 9516
imp 9517 89
imp 9419 9518
imp 9519 89
imp 9520 89
imp 2164 9521
imp 9522 89
imp 9523 89
all 9524
imp 9525 89
imp 9526 89
all 9527
imp 9528 89
imp 9529 3503
imp 9407 9530
imp 9255 9531
imp 9225 9532
imp 9131 9533
all 9534
all 9535
all 9536
+ 2197 127
= 9538 2815
+ 6887 1
= 9540 2503
imp 9541 89
all 9542
imp 9543 89
imp 9544 2377
+ 2503 1
= 9546 2390
imp 9547 89
all 9548
imp 9549 89
+ 2745 112
= 9551 3147
= 169 4899
imp 9553 89
all 9554
imp 9555 89
imp 9556 306
all 9557
all 9558
* 5389 5
s 9560
= 311 9561
imp 9562 89
all 9563
imp 9564 89
* 1 9561
+ 9566 248
= 17 9567
imp 9568 89
all 9569
imp 9570 89
imp 9571 89
imp 9565 9572
imp 9573 89
imp 9574 89
imp 9559 9575
imp 9576 89
imp 9577 89
imp 266 9578
imp 9579 89
imp 9580 89
all 9581
imp 9582 89
imp 9583 89
all 9584
imp 9585 89
imp 9038 4989
imp 9587 89
imp 9588 89
imp 266 9589
imp 9590 89
imp 9591 89
all 9592
imp 9593 89
imp 9594 89
all 9595
imp 9596 89
imp 9597 2458
imp 9598 89
imp 9599 89
imp 9586 9600
imp 9601 89
imp 9602 89
imp 9552 9603
imp 9604 89
imp 9605 89
all 9606
imp 9607 89
imp 9608 89
all 9609
imp 9610 89
imp 9611 89
all 9612
imp 9613 89
imp 9614 89
all 9615
imp 9616 89
imp 9550 9617
imp 9618 89
imp 9545 9619
imp 9620 89
* 5 2737
s 9622
+ 9623 1
= 9624 292
imp 9625 89
all 9626
imp 9627 89
+ 297 9622
= 127 9629
imp 9630 89
all 9631
imp 9632 89
imp 9633 89
imp 9628 9634
imp 9635 89
imp 286 9636
imp 2385 9637
all 9638
all 9639
imp 9640 2406
imp 9641 89
imp 9642 89
imp 266 9643
imp 9644 89
imp 9645 89
all 9646
imp 9647 89
imp 9648 89
all 9649
imp 9650 89
+ 112 2737
s 9652
+ 9653 1
= 9654 5085
imp 9655 89
all 9656
imp 9657 89
= 311 4898
imp 9659 89
all 9660
imp 9661 89
imp 9662 2487
+ 4898 1
= 9664 248
imp 9665 89
all 9666
imp 9667 89
+ 5118 112
= 9669 312
= 169 6266
imp 9671 89
all 9672
imp 9673 89
imp 9674 306
all 9675
all 9676
* 5398 5
s 9678
= 350 9679
imp 9680 89
all 9681
imp 9682 89
* 1 9679
+ 9684 127
= 17 9685
imp 9686 89
all 9687
imp 9688 89
imp 9689 89
imp 9683 9690
imp 9691 89
imp 9692 89
imp 9677 9693
imp 9694 89
imp 9695 89
imp 266 9696
imp 9697 89
imp 9698 89
all 9699
imp 9700 89
imp 9701 89
all 9702
imp 9703 89
imp 9704 2537
imp 9705 89
imp 9706 89
imp 1513 9707
imp 9708 89
imp 9709 89
imp 9670 9710
imp 9711 89
imp 9712 89
all 9713
imp 9714 89
imp 9715 89
all 9716
imp 9717 89
imp 9718 89
all 9719
imp 9720 89
imp 9721 89
all 9722
imp 9723 89
imp 9668 9724
imp 9725 89
imp 9663 9726
imp 9727 89
* 5 5109
s 9729
+ 9730 1
= 9731 292
imp 9732 89
all 9733
imp 9734 89
+ 297 9729
= 127 9736
imp 9737 89
all 9738
imp 9739 89
imp 9740 89
imp 9735 9741
imp 9742 89
imp 286 9743
imp 6002 9744
all 9745
all 9746
imp 9747 6021
imp 9748 89
imp 9749 89
imp 266 9750
imp 9751 89
imp 9752 89
all 9753
imp 9754 89
imp 9755 89
all 9756
imp 9757 89
imp 9758 5747
imp 9759 89
imp 9760 89
imp 9728 9761
imp 9762 89
imp 9763 89
imp 7407 9764
imp 9765 89
imp 9766 89
imp 7342 9767
imp 9768 89
imp 9769 89
all 9770
imp 9771 89
imp 9772 89
all 9773
imp 9774 89
imp 9775 89
all 9776
imp 9777 89
imp 9778 89
all 9779
imp 9780 89
imp 9781 89
all 9782
imp 9783 89
imp 9658 9784
imp 9658 89
imp 9786 191
imp 9787 89
imp 9785 9788
imp 9789 89
imp 9790 2313
imp 9791 89
imp 9792 89
imp 702 9793
imp 9794 89
imp 9795 89
all 9796
imp 9797 89
imp 9798 89
all 9799
imp 9800 89
imp 3108 9801
all 9802
imp 9803 89
imp 367 9804
imp 9805 89
imp 9806 89
imp 2164 9807
imp 9808 89
imp 9809 89
all 9810
imp 9811 89
imp 9812 89
all 9813
imp 9814 89
* 310 4898
s 9816
= 169 9817
imp 9818 89
all 9819
imp 9820 89
* 1 9817
+ 9822 17
= 5188 9823
imp 9824 89
all 9825
imp 9826 89
imp 9827 89
imp 9821 9828
imp 9829 89
imp 9830 3468
imp 9831 89
imp 9832 89
all 9833
imp 9834 89
imp 9835 89
all 9836
imp 9837 89
imp 9838 2313
imp 9839 89
imp 9840 89
imp 702 9841
imp 9842 89
imp 9843 89
all 9844
imp 9845 89
imp 9846 89
all 9847
imp 9848 89
imp 3108 9849
all 9850
imp 9851 89
imp 3391 9852
imp 9853 89
imp 9854 89
imp 2164 9855
imp 9856 89
imp 9857 89
all 9858
imp 9859 89
imp 9860 89
all 9861
imp 9862 89
imp 9863 3503
imp 9815 9864
imp 9651 9865
imp 9621 9866
imp 9539 9867
all 9868
all 9869
all 9870
all 9871
= 1696 2390
+ 7091 1
= 9874 389
imp 9875 89
all 9876
imp 9877 89
imp 9878 2377
= 1114 2746
imp 9880 89
all 9881
imp 9882 89
= 1119 4793
= 169 5189
imp 9885 89
all 9886
imp 9887 89
imp 9888 306
all 9889
all 9890
* 5584 5
s 9892
= 311 9893
imp 9894 89
all 9895
imp 9896 89
* 1 9893
+ 9898 248
= 17 9899
imp 9900 89
all 9901
imp 9902 89
imp 9903 89
imp 9897 9904
imp 9905 89
imp 9906 89
imp 9891 9907
imp 9908 89
imp 9909 89
imp 266 9910
imp 9911 89
imp 9912 89
all 9913
imp 9914 89
imp 9915 89
all 9916
imp 9917 89
imp 9918 3053
imp 9919 89
imp 9920 89
imp 9884 9921
imp 9922 89
imp 9923 89
all 9924
imp 9925 89
imp 9926 89
all 9927
imp 9928 89
imp 9929 89
all 9930
imp 9931 89
imp 9932 89
all 9933
imp 9934 89
imp 9883 9935
imp 9936 89
imp 9879 9937
imp 9938 89
* 5 4344
s 9940
+ 9941 1
= 9942 292
imp 9943 89
all 9944
imp 9945 89
+ 297 9940
= 127 9947
imp 9948 89
all 9949
imp 9950 89
imp 9951 89
imp 9946 9952
imp 9953 89
imp 286 9954
imp 271 9955
all 9956
all 9957
imp 9958 329
imp 9959 89
imp 9960 89
imp 266 9961
imp 9962 89
imp 9963 89
all 9964
imp 9965 89
imp 9966 89
all 9967
imp 9968 89
= 3111 5373
imp 9970 89
all 9971
imp 9972 89
= 2354 5119
imp 9974 89
all 9975
imp 9976 89
= 2359 4829
imp 9977 9978
+ 5119 1
= 9980 312
imp 9981 89
all 9982
imp 9983 89
imp 9984 1112
imp 9985 89
imp 9979 9986
imp 9987 89
+ 5120 1
= 9989 312
imp 9990 89
all 9991
imp 9992 89
imp 9993 2377
= 2379 5398
v n40
s 9996
= 169 9997
imp 9998 89
all 9999
imp 10000 89
imp 10001 306
all 10002
all 10003
s 7139
* 10005 5
s 10006
= 311 10007
imp 10008 89
all 10009
imp 10010 89
* 1 10007
+ 10012 248
= 17 10013
imp 10014 89
all 10015
imp 10016 89
imp 10017 89
imp 10011 10018
imp 10019 89
imp 10020 89
imp 10004 10021
imp 10022 89
imp 10023 89
imp 266 10024
imp 10025 89
imp 10026 89
all 10027
imp 10028 89
imp 10029 89
all 10030
imp 10031 89
imp 10032 2461
imp 10033 89
imp 10034 89
imp 9995 10035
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
imp 9977 10049
imp 10050 89
imp 9994 10051
imp 10052 89
* 5 5397
s 10054
+ 10055 1
= 10056 292
imp 10057 89
all 10058
imp 10059 89
+ 297 10054
= 127 10061
imp 10062 89
all 10063
imp 10064 89
imp 10065 89
imp 10060 10066
imp 10067 89
imp 286 10068
imp 3258 10069
all 10070
all 10071
imp 10072 3293
imp 10073 89
imp 10074 89
imp 266 10075
imp 10076 89
imp 10077 89
all 10078
imp 10079 89
imp 10080 89
all 10081
imp 10082 89
imp 10083 7503
imp 10084 89
imp 10085 89
imp 3254 10086
imp 10087 89
imp 10088 89
imp 10053 10089
imp 10090 89
imp 10091 89
imp 9988 10092
imp 10093 89
imp 10094 89
all 10095
imp 10096 89
imp 10097 89
all 10098
imp 10099 89
imp 10100 89
all 10101
imp 10102 89
imp 10103 89
all 10104
imp 10105 89
imp 10106 89
all 10107
imp 10108 89
imp 9973 10109
imp 9973 89
imp 10111 191
imp 10112 89
imp 10110 10113
imp 10114 89
imp 10115 2313
imp 10116 89
imp 10117 89
imp 702 10118
imp 10119 89
imp 10120 89
all 10121
imp 10122 89
imp 10123 89
all 10124
imp 10125 89
imp 3108 10126
all 10127
imp 10128 89
imp 367 10129
imp 10130 89
imp 10131 89
imp 2164 10132
imp 10133 89
imp 10134 89
all 10135
imp 10136 89
imp 10137 89
all 10138
imp 10139 89
* 310 5188
s 10141
= 169 10142
imp 10143 89
all 10144
imp 10145 89
* 1 10142
+ 10147 17
= 4828 10148
imp 10149 89
all 10150
imp 10151 89
imp 10152 89
imp 10146 10153
imp 10154 89
imp 10155 3468
imp 10156 89
imp 10157 89
all 10158
imp 10159 89
imp 10160 89
all 10161
imp 10162 89
imp 10163 2313
imp 10164 89
imp 10165 89
imp 702 10166
imp 10167 89
imp 10168 89
all 10169
imp 10170 89
imp 10171 89
all 10172
imp 10173 89
imp 3108 10174
all 10175
imp 10176 89
imp 3391 10177
imp 10178 89
imp 10179 89
imp 2164 10180
imp 10181 89
imp 10182 89
all 10183
imp 10184 89
imp 10185 89
all 10186
imp 10187 89
imp 10188 3503
imp 10140 10189
imp 9969 10190
imp 9939 10191
imp 9873 10192
all 10193
all 10194
all 10195
all 10196
all 10197
= 1696 2746
+ 7304 1
= 10200 389
imp 10201 89
all 10202
imp 10203 89
imp 10204 2377
= 1114 5564
imp 10206 89
all 10207
imp 10208 89
= 1119 5085
= 169 4829
imp 10211 89
all 10212
imp 10213 89
imp 10214 306
all 10215
all 10216
* 6258 5
s 10218
= 311 10219
imp 10220 89
all 10221
imp 10222 89
* 1 10219
+ 10224 248
= 17 10225
imp 10226 89
all 10227
imp 10228 89
imp 10229 89
imp 10223 10230
imp 10231 89
imp 10232 89
imp 10217 10233
imp 10234 89
imp 10235 89
imp 266 10236
imp 10237 89
imp 10238 89
all 10239
imp 10240 89
imp 10241 89
all 10242
imp 10243 89
imp 10244 3053
imp 10245 89
imp 10246 89
imp 10210 10247
imp 10248 89
imp 10249 89
all 10250
imp 10251 89
imp 10252 89
all 10253
imp 10254 89
imp 10255 89
all 10256
imp 10257 89
imp 10258 89
all 10259
imp 10260 89
imp 10209 10261
imp 10262 89
imp 10205 10263
imp 10264 89
= 3111 4817
imp 10266 89
all 10267
imp 10268 89
= 2354 4820
imp 10270 89
all 10271
imp 10272 89
= 2359 5119
imp 10273 10274
+ 4820 1
= 10276 312
imp 10277 89
all 10278
imp 10279 89
imp 10280 1112
imp 10281 89
imp 10275 10282
imp 10283 89
+ 5406 1
= 10285 312
imp 10286 89
all 10287
imp 10288 89
imp 10289 2377
= 2379 5593
v n41
s 10292
= 169 10293
imp 10294 89
all 10295
imp 10296 89
imp 10297 306
all 10298
all 10299
s 7351
* 10301 5
s 10302
= 311 10303
imp 10304 89
all 10305
imp 10306 89
* 1 10303
+ 10308 248
= 17 10309
imp 10310 89
all 10311
imp 10312 89
imp 10313 89
imp 10307 10314
imp 10315 89
imp 10316 89
imp 10300 10317
imp 10318 89
imp 10319 89
imp 266 10320
imp 10321 89
imp 10322 89
all 10323
imp 10324 89
imp 10325 89
all 10326
imp 10327 89
imp 10328 2461
imp 10329 89
imp 10330 89
imp 10291 10331
imp 10332 89
imp 10333 89
all 10334
imp 10335 89
imp 10336 89
all 10337
imp 10338 89
imp 10339 89
all 10340
imp 10341 89
imp 10342 89
all 10343
imp 10344 89
imp 10273 10345
imp 10346 89
imp 10290 10347
imp 10348 89
* 313 5109
s 10350
= 7 10351
imp 10352 89
all 10353
imp 10354 89
* 1 10351
+ 10356 5
= 5397 10357
imp 10358 89
all 10359
imp 10360 89
imp 10361 89
imp 10355 10362
imp 10363 89
imp 10364 2631
imp 10365 89
imp 10366 89
imp 3304 10367
imp 10368 89
imp 10369 89
imp 3254 10370
imp 10371 89
imp 10372 89
imp 10349 10373
imp 10374 89
imp 10375 89
imp 10284 10376
imp 10377 89
imp 10378 89
all 10379
imp 10380 89
imp 10381 89
all 10382
imp 10383 89
imp 10384 89
all 10385
imp 10386 89
imp 10387 89
all 10388
imp 10389 89
imp 10390 89
all 10391
imp 10392 89
imp 10269 10393
imp 10269 89
imp 10395 191
imp 10396 89
imp 10394 10397
imp 10398 89
imp 10399 2313
imp 10400 89
imp 10401 89
imp 702 10402
imp 10403 89
imp 10404 89
all 10405
imp 10406 89
imp 10407 89
all 10408
imp 10409 89
imp 3108 10410
all 10411
imp 10412 89
imp 367 10413
imp 10414 89
imp 10415 89
imp 2164 10416
imp 10417 89
imp 10418 89
all 10419
imp 10420 89
imp 10421 89
all 10422
imp 10423 89
* 310 4828
s 10425
= 169 10426
imp 10427 89
all 10428
imp 10429 89
* 1 10426
+ 10431 17
= 5118 10432
imp 10433 89
all 10434
imp 10435 89
imp 10436 89
imp 10430 10437
imp 10438 89
imp 10439 3468
imp 10440 89
imp 10441 89
all 10442
imp 10443 89
imp 10444 89
all 10445
imp 10446 89
imp 10447 2313
imp 10448 89
imp 10449 89
imp 702 10450
imp 10451 89
imp 10452 89
all 10453
imp 10454 89
imp 10455 89
all 10456
imp 10457 89
imp 3108 10458
all 10459
imp 10460 89
imp 3391 10461
imp 10462 89
imp 10463 89
imp 2164 10464
imp 10465 89
imp 10466 89
all 10467
imp 10468 89
imp 10469 89
all 10470
imp 10471 89
imp 10472 3503
imp 10424 10473
imp 3104 10474
imp 10265 10475
imp 10199 10476
all 10477
all 10478
all 10479
all 10480
all 10481
all 10482
* 313 5397
s 10484
= 7 10485
imp 10486 89
all 10487
imp 10488 89
* 1 10485
+ 10490 5
= 5592 10491
imp 10492 89
all 10493
imp 10494 89
imp 10495 89
imp 10489 10496
imp 10497 89
imp 10498 2631
imp 10499 89
imp 10500 89
imp 3304 10501
imp 10502 89
imp 10503 89
imp 3254 10504
imp 10505 89
imp 10506 89
imp 3195 10507
imp 10508 89
imp 10509 89
imp 3130 10510
imp 10511 89
imp 10512 89
all 10513
imp 10514 89
imp 10515 89
all 10516
imp 10517 89
imp 10518 89
all 10519
imp 10520 89
imp 10521 89
all 10522
imp 10523 89
imp 10524 89
all 10525
imp 10526 89
imp 3115 10527
imp 10528 3352
imp 10529 89
imp 10530 2313
imp 10531 89
imp 10532 89
imp 702 10533
imp 10534 89
imp 10535 89
all 10536
imp 10537 89
imp 10538 89
all 10539
imp 10540 89
imp 3108 10541
all 10542
imp 10543 89
imp 367 10544
imp 10545 89
imp 10546 89
imp 2164 10547
imp 10548 89
imp 10549 89
all 10550
imp 10551 89
imp 10552 89
all 10553
imp 10554 89
* 310 5118
s 10556
= 169 10557
imp 10558 89
all 10559
imp 10560 89
* 1 10557
+ 10562 17
= 4819 10563
imp 10564 89
all 10565
imp 10566 89
imp 10567 89
imp 10561 10568
imp 10569 89
imp 10570 3468
imp 10571 89
imp 10572 89
all 10573
imp 10574 89
imp 10575 89
all 10576
imp 10577 89
imp 10578 2313
imp 10579 89
imp 10580 89
imp 702 10581
imp 10582 89
imp 10583 89
all 10584
imp 10585 89
imp 10586 89
all 10587
imp 10588 89
imp 3108 10589
all 10590
imp 10591 89
imp 3391 10592
imp 10593 89
imp 10594 89
imp 2164 10595
imp 10596 89
imp 10597 89
all 10598
imp 10599 89
imp 10600 89
all 10601
imp 10602 89
imp 10603 3503
imp 10555 10604
imp 3104 10605
imp 3074 10606
imp 3015 10607
all 10608
all 10609
all 10610
all 10611
all 10612
all 10613
all 10614
= 6266 3312
imp 10616 89
all 10617
imp 10618 89
imp 10619 89
imp 3310 10620
imp 10621 89
imp 10622 2631
imp 10623 89
imp 10624 89
imp 3304 10625
imp 10626 89
imp 10627 89
imp 3254 10628
imp 10629 89
imp 10630 89
imp 3195 10631
imp 10632 89
imp 10633 89
imp 3130 10634
imp 10635 89
imp 10636 89
all 10637
imp 10638 89
imp 10639 89
all 10640
imp 10641 89
imp 10642 89
all 10643
imp 10644 89
imp 10645 89
all 10646
imp 10647 89
imp 10648 89
all 10649
imp 10650 89
imp 3115 10651
imp 10652 3352
imp 10653 89
imp 10654 2313
imp 10655 89
imp 10656 89
imp 702 10657
imp 10658 89
imp 10659 89
all 10660
imp 10661 89
imp 10662 89
all 10663
imp 10664 89
imp 3108 10665
all 10666
imp 10667 89
imp 367 10668
imp 10669 89
imp 10670 89
imp 2164 10671
imp 10672 89
imp 10673 89
all 10674
imp 10675 89
imp 10676 89
all 10677
imp 10678 89
= 5109 3399
imp 10680 89
all 10681
imp 10682 89
imp 10683 89
imp 3397 10684
imp 10685 89
imp 10686 3468
imp 10687 89
imp 10688 89
all 10689
imp 10690 89
imp 10691 89
all 10692
imp 10693 89
imp 10694 2313
imp 10695 89
imp 10696 89
imp 702 10697
imp 10698 89
imp 10699 89
all 10700
imp 10701 89
imp 10702 89
all 10703
imp 10704 89
imp 3108 10705
all 10706
imp 10707 89
imp 3391 10708
imp 10709 89
imp 10710 89
imp 2164 10711
imp 10712 89
imp 10713 89
all 10714
imp 10715 89
imp 10716 89
all 10717
imp 10718 89
imp 10719 3503
imp 10679 10720
imp 3104 10721
imp 3074 10722
imp 3015 10723
all 10724
all 10725
all 10726
all 10727
all 10728
all 10729
all 10730
all 10731
mp 3518 3841 3841
spec 3517 2562 10733
spec 10732 2205 10734
spec 10615 2371 10735
spec 10483 1158 10736
spec 10198 1129 10737
spec 9872 312 10738
spec 9537 351 10739
spec 9129 389 10740
spec 8845 1 10741
spec 8641 17 10742
mp 6602 10743 3841
mp 8372 10744 3841
mp 8299 10745 3841
mp 5977 10746 3841
mp 8275 10747 3841
subst 6565 1 6535 10748 7683
refl 6535
law 10750
subst 8208 6535 1 10749 10751
* 1 351
* 10753 1129
+ 5 10754
= 10755 6553
= 1 6541
= 6541 1
* 248 2371
* 389 2206
= 10760 1
= 1 6550
subst 10762 6546 8096 8192 8190
* 248 7943
* 389 7945
= 10765 1
* 248 51
+ 10767 7733
* 389 51
+ 10769 7736
+ 1 7736
= 10770 10771
spec 53 248 3841
refl 10768
law 10774
subst 10772 10767 248 10773 10775
* 389 470
+ 10769 7775
= 10777 10778
* 351 8
+ 7752 8154
= 10780 10781
all 10782
spec 74 248 3841
spec 10783 51 10784
spec 10779 1121 10785
subst 10766 10768 8096 10776 10786
= 10760 7775
refl 10759
law 10789
subst 10788 2371 7943 8007 10790
subst 10761 10764 8096 10787 10791
subst 10761 8096 6546 10763 10792
* 248 7983
* 389 7988
= 10795 1
= 1 10760
subst 10797 10759 8096 10792 10790
= 10795 7775
refl 10794
law 10800
subst 10799 7983 7943 7987 10801
subst 10796 10764 8096 10787 10802
subst 10796 8096 10759 10798 10803
= 1 10795
= 2800 7988
imp 10806 89
all 10807
imp 10808 89
= 6601 7983
imp 10809 10810
+ 7988 1
= 10812 1158
imp 10813 89
all 10814
imp 10815 89
imp 10816 8379
imp 10817 89
imp 10811 10818
imp 10819 89
s 7988
+ 10821 1
= 10822 1158
imp 10823 89
all 10824
imp 10825 89
imp 10826 8305
+ 2503 51
= 2805 10828
+ 2737 51
= 169 10830
imp 10831 89
all 10832
imp 10833 89
imp 10834 306
all 10835
all 10836
+ 2745 51
s 10838
* 10839 5
s 10840
= 311 10841
imp 10842 89
all 10843
imp 10844 89
* 1 10841
+ 10846 248
= 17 10847
imp 10848 89
all 10849
imp 10850 89
imp 10851 89
imp 10845 10852
imp 10853 89
imp 10854 89
imp 10837 10855
imp 10856 89
imp 10857 89
imp 266 10858
imp 10859 89
imp 10860 89
all 10861
imp 10862 89
imp 10863 89
all 10864
imp 10865 89
imp 10866 8351
imp 10867 89
imp 10868 89
imp 10829 10869
imp 10870 89
imp 10871 89
all 10872
imp 10873 89
imp 10874 89
all 10875
imp 10876 89
imp 10877 89
all 10878
imp 10879 89
imp 10880 89
all 10881
imp 10882 89
imp 10809 10883
imp 10884 89
imp 10827 10885
imp 10886 89
= 2730 1158
imp 10888 89
all 10889
imp 10890 89
= 248 0
imp 10891 10892
= 2800 2205
imp 10894 89
all 10895
imp 10896 89
= 2805 2503
* 59 341
= 10899 17
imp 10900 89
imp 417 10901
imp 10902 89
imp 10903 89
imp 2842 10904
imp 10905 89
imp 10906 89
imp 2773 10907
imp 10908 89
imp 10909 89
imp 10898 10910
imp 10911 89
imp 10912 89
all 10913
imp 10914 89
imp 10915 89
all 10916
imp 10917 89
imp 10918 89
all 10919
imp 10920 89
imp 10921 89
all 10922
imp 10923 89
imp 10897 10924
imp 10925 89
imp 10893 10926
imp 10927 89
= 8533 1121
imp 10929 89
all 10930
imp 10931 89
= 389 0
imp 10932 10933
= 2362 2562
imp 10935 89
all 10936
imp 10937 89
= 8385 2814
* 59 267
= 10940 17
imp 10941 89
imp 417 10942
imp 10943 89
imp 10944 89
imp 8441 10945
imp 10946 89
imp 10947 89
imp 8577 10948
imp 10949 89
imp 10950 89
imp 10939 10951
imp 10952 89
imp 10953 89
all 10954
imp 10955 89
imp 10956 89
all 10957
imp 10958 89
imp 10959 89
all 10960
imp 10961 89
imp 10962 89
all 10963
imp 10964 89
imp 10938 10965
imp 10966 89
imp 10934 10967
imp 10968 89
+ 2562 51
s 10970
+ 10971 1
= 10972 1121
imp 10973 89
all 10974
imp 10975 89
imp 10976 8379
= 2362 10970
imp 10978 89
all 10979
imp 10980 89
+ 2814 51
= 8385 10982
+ 4344 51
= 169 10984
imp 10985 89
all 10986
imp 10987 89
imp 10988 306
all 10989
all 10990
+ 2381 51
s 10992
* 10993 5
s 10994
= 311 10995
imp 10996 89
all 10997
imp 10998 89
* 1 10995
+ 11000 248
= 17 11001
imp 11002 89
all 11003
imp 11004 89
imp 11005 89
imp 10999 11006
imp 11007 89
imp 11008 89
imp 10991 11009
imp 11010 89
imp 11011 89
imp 266 11012
imp 11013 89
imp 11014 89
all 11015
imp 11016 89
imp 11017 89
all 11018
imp 11019 89
imp 11020 8450
imp 11021 89
imp 11022 89
imp 10983 11023
imp 11024 89
imp 11025 89
all 11026
imp 11027 89
imp 11028 89
all 11029
imp 11030 89
imp 11031 89
all 11032
imp 11033 89
imp 11034 89
all 11035
imp 11036 89
imp 10981 11037
imp 11038 89
imp 10977 11039
imp 11040 89
imp 10981 10806
+ 10970 1
= 11043 1121
imp 11044 89
all 11045
imp 11046 89
imp 11047 191
imp 11048 89
imp 11042 11049
imp 11050 89
* 312 1
= 10795 11052
imp 11051 11053
imp 11041 11054
imp 10969 11055
= 3132 2205
imp 11057 89
all 11058
imp 11059 89
imp 11060 8305
= 2721 2197
imp 11062 89
all 11063
imp 11064 89
= 3205 2389
imp 3230 8348
imp 11067 89
imp 11068 89
imp 3174 11069
imp 11070 89
imp 11071 89
imp 11066 11072
imp 11073 89
imp 11074 89
all 11075
imp 11076 89
imp 11077 89
all 11078
imp 11079 89
imp 11080 89
all 11081
imp 11082 89
imp 11083 89
all 11084
imp 11085 89
imp 11065 11086
imp 11087 89
imp 11061 11088
imp 11089 89
+ 2197 51
s 11091
+ 11092 1
= 11093 2205
imp 11094 89
all 11095
imp 11096 89
imp 11097 1471
= 2721 11091
imp 11099 89
all 11100
imp 11101 89
+ 2389 51
= 3205 11103
+ 3139 51
= 169 11105
imp 11106 89
all 11107
imp 11108 89
imp 11109 306
all 11110
all 11111
s 10830
* 11113 5
s 11114
= 311 11115
imp 11116 89
all 11117
imp 11118 89
* 1 11115
+ 11120 248
= 17 11121
imp 11122 89
all 11123
imp 11124 89
imp 11125 89
imp 11119 11126
imp 11127 89
imp 11128 89
imp 11112 11129
imp 11130 89
imp 11131 89
imp 266 11132
imp 11133 89
imp 11134 89
all 11135
imp 11136 89
imp 11137 89
all 11138
imp 11139 89
imp 3230 1554
imp 11141 89
imp 11142 89
imp 11140 11143
imp 11144 89
imp 11145 89
imp 11104 11146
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
imp 11102 11160
imp 11161 89
imp 11098 11162
imp 11163 89
imp 11102 10978
+ 11091 1
= 11166 2205
imp 11167 89
all 11168
imp 11169 89
imp 11170 191
imp 11171 89
imp 11165 11172
imp 11173 89
* 351 10970
= 11175 59
imp 11174 11176
imp 11164 11177
imp 11090 11178
all 11179
= 9025 2562
imp 11181 89
all 11182
imp 11183 89
imp 11184 2487
= 8855 2503
imp 11186 89
all 11187
imp 11188 89
= 8860 2745
imp 8919 2537
imp 11191 89
imp 11192 89
imp 9062 11193
imp 11194 89
imp 11195 89
imp 11190 11196
imp 11197 89
imp 11198 89
all 11199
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
imp 11189 11210
imp 11211 89
imp 11185 11212
imp 11213 89
s 10828
+ 11215 1
= 11216 2562
imp 11217 89
all 11218
imp 11219 89
imp 11220 1471
= 8855 10828
imp 11222 89
all 11223
imp 11224 89
= 8860 10838
+ 4501 51
= 169 11227
imp 11228 89
all 11229
imp 11230 89
imp 11231 306
all 11232
all 11233
s 10984
* 11235 5
s 11236
= 311 11237
imp 11238 89
all 11239
imp 11240 89
* 1 11237
+ 11242 248
= 17 11243
imp 11244 89
all 11245
imp 11246 89
imp 11247 89
imp 11241 11248
imp 11249 89
imp 11250 89
imp 11234 11251
imp 11252 89
imp 11253 89
imp 266 11254
imp 11255 89
imp 11256 89
all 11257
imp 11258 89
imp 11259 89
all 11260
imp 11261 89
imp 8919 1554
imp 11263 89
imp 11264 89
imp 11262 11265
imp 11266 89
imp 11267 89
imp 11226 11268
imp 11269 89
imp 11270 89
all 11271
imp 11272 89
imp 11273 89
all 11274
imp 11275 89
imp 11276 89
all 11277
imp 11278 89
imp 11279 89
all 11280
imp 11281 89
imp 11225 11282
imp 11283 89
imp 11221 11284
imp 11285 89
imp 11225 11099
+ 10828 1
= 11288 2562
imp 11289 89
all 11290
imp 11291 89
imp 11292 191
imp 11293 89
imp 11287 11294
imp 11295 89
* 17 11091
= 11297 59
imp 11296 11298
imp 11286 11299
imp 11214 11300
all 11301
all 11302
= 9435 127
imp 11304 89
all 11305
imp 11306 89
imp 11307 2487
= 128 2814
imp 11309 89
all 11310
imp 11311 89
= 1477 2381
imp 9472 3592
imp 11314 89
imp 11315 89
imp 11313 11316
imp 11317 89
imp 11318 89
all 11319
imp 11320 89
imp 11321 89
all 11322
imp 11323 89
imp 11324 89
all 11325
imp 11326 89
imp 11327 89
all 11328
imp 11329 89
imp 11312 11330
imp 11331 89
imp 11308 11332
imp 11333 89
s 10982
+ 11335 1
= 11336 127
imp 11337 89
all 11338
imp 11339 89
imp 11340 1471
= 128 10982
imp 11342 89
all 11343
imp 11344 89
= 1477 10992
+ 4816 51
= 169 11347
imp 11348 89
all 11349
imp 11350 89
imp 11351 306
all 11352
all 11353
s 11105
* 11355 5
s 11356
= 311 11357
imp 11358 89
all 11359
imp 11360 89
* 1 11357
+ 11362 248
= 17 11363
imp 11364 89
all 11365
imp 11366 89
imp 11367 89
imp 11361 11368
imp 11369 89
imp 11370 89
imp 11354 11371
imp 11372 89
imp 11373 89
imp 266 11374
imp 11375 89
imp 11376 89
all 11377
imp 11378 89
imp 11379 89
all 11380
imp 11381 89
imp 11382 1557
imp 11383 89
imp 11384 89
imp 11346 11385
imp 11386 89
imp 11387 89
all 11388
imp 11389 89
imp 11390 89
all 11391
imp 11392 89
imp 11393 89
all 11394
imp 11395 89
imp 11396 89
all 11397
imp 11398 89
imp 11345 11399
imp 11400 89
imp 11341 11401
imp 11402 89
= 113 10828
imp 11345 11404
+ 10982 1
= 11406 127
imp 11407 89
all 11408
imp 11409 89
imp 11410 191
imp 11411 89
imp 11405 11412
imp 11413 89
* 17 10828
= 11415 59
imp 11414 11416
imp 11403 11417
imp 11334 11418
all 11419
all 11420
all 11421
spec 3706 1121 3841
spec 11422 1129 11423
spec 11303 248 11424
spec 11180 351 11425
spec 11056 312 11426
mp 10928 11427 3841
imp 8983 8379
= 2362 5
imp 11430 89
all 11431
imp 11432 89
= 8385 127
imp 1268 8450
imp 11435 89
imp 11436 89
imp 11434 11437
imp 11438 89
imp 11439 89
all 11440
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
imp 11433 11451
imp 11452 89
imp 11429 11453
imp 11454 89
subst 7989 7983 7943 7987 8005
subst 7982 7943 7983 11456 8007
subst 11455 2371 7983 11457 3841
mp 10887 11428 11458
= 6603 1
imp 11433 11460
= 8 1121
imp 11462 89
all 11463
imp 11464 89
imp 11465 8647
imp 11466 89
imp 11461 11467
imp 11468 89
subst 11469 2371 7983 11457 3841
mp 10820 11459 11470
subst 10805 10794 6536 11471 10801
subst 10758 10794 10759 10804 11472
subst 10758 10759 6546 10793 11473
refl 6536
law 11475
subst 10757 6536 6546 11474 11476
* 6550 1
* 11478 1129
+ 5 11479
= 11480 6553
= 1 351
= 1107 2208
imp 11483 89
all 11484
imp 11485 89
+ 2213 351
= 17 11487
imp 11488 89
all 11489
imp 11490 89
imp 11491 89
imp 11486 11492
imp 11493 89
imp 11494 89
imp 2885 11495
imp 11496 89
imp 11497 89
imp 266 11498
imp 11499 89
imp 11500 89
all 11501
imp 11502 89
imp 11503 89
all 11504
imp 11505 89
= 388 8496
imp 11507 89
all 11508
imp 11509 89
+ 8501 112
= 17 11511
imp 11512 89
all 11513
imp 11514 89
imp 11515 89
imp 11510 11516
imp 11517 89
imp 11518 89
imp 8494 11519
imp 11520 89
imp 11521 89
imp 266 11522
imp 11523 89
imp 11524 89
all 11525
imp 11526 89
imp 11527 89
all 11528
imp 11529 89
= 351 1
imp 11530 11531
imp 8521 11532
= 388 3279
imp 11534 89
all 11535
imp 11536 89
+ 3284 112
= 17 11538
imp 11539 89
all 11540
imp 11541 89
imp 11542 89
imp 11537 11543
imp 11544 89
imp 11545 89
imp 3277 11546
imp 11547 89
imp 11548 89
imp 266 11549
imp 11550 89
imp 11551 89
all 11552
imp 11553 89
imp 11554 89
all 11555
imp 11556 89
imp 11557 104
imp 3304 11558
all 11559
imp 1382 8965
all 11561
all 11562
imp 11563 1436
imp 11564 89
imp 11565 89
imp 266 11566
imp 11567 89
imp 11568 89
all 11569
imp 11570 89
imp 11571 89
all 11572
imp 11573 89
imp 11563 1401
imp 11575 89
imp 11576 89
imp 266 11577
imp 11578 89
imp 11579 89
all 11580
imp 11581 89
imp 11582 89
all 11583
imp 11584 89
imp 11585 104
imp 11574 11586
all 11587
all 11588
spec 3809 1158 3841
spec 11589 1129 11590
spec 11560 389 11591
spec 11533 127 11592
mp 8299 11593 3841
mp 11506 11594 3841
refl 389
law 11596
subst 11482 389 127 11595 11597
subst 11481 127 389 11598 8202
subst 10756 6546 6536 11477 11599
subst 8207 1 6535 10752 11600
subst 6545 6549 6519 8205 11601
* 17 8083
* 351 6528
* 389 11604
+ 11603 11605
= 1 6544
+ 11603 6538
* 112 6536
+ 11609 6543
+ 11609 1
= 11610 11611
= 6543 1
* 389 6536
* 11614 1166
* 351 6541
* 11616 1129
= 11617 1
* 6536 1166
* 389 11619
* 6541 1129
* 351 11621
= 11622 8154
* 6541 1
* 341 1
* 312 11625
= 11624 11626
* 341 5
* 11628 1
* 341 59
= 11629 11630
all 11631
spec 86 351 3841
spec 11632 312 11633
spec 11627 1166 11634
refl 11620
law 11636
subst 11623 11619 11604 11635 11637
* 11616 1
* 351 11624
= 11639 11640
* 312 5
* 11642 1
* 312 59
= 11643 11644
all 11645
spec 86 389 3841
spec 11646 6536 11647
spec 11641 1166 11648
subst 11618 11620 11605 11638 11649
= 6543 7766
= 6542 1
* 389 312
* 351 11653
* 351 341
* 312 11655
= 11656 1
* 8083 312
* 6536 1
* 351 11052
= 11659 11660
spec 11646 351 11647
spec 11661 312 11662
* 6523 312
* 6525 341
* 1 341
= 11665 11666
* 1 312
= 11052 11668
spec 66 351 3841
spec 11669 389 11670
refl 11664
law 11672
subst 11667 6523 8083 11671 11673
= 1 11665
* 312 8154
= 8635 11676
spec 11632 389 11633
spec 11677 312 11678
subst 11675 11664 11654 11679 11673
subst 11657 11664 11658 11674 11680
subst 11657 11658 11614 11663 11681
* 312 389
* 351 11683
* 341 351
* 312 11685
= 11686 11052
= 11625 11666
spec 66 312 3841
spec 11688 389 11689
refl 11684
law 11691
subst 11687 11683 11653 11690 11692
spec 11627 389 11634
subst 11652 11684 11654 11693 11694
subst 11652 11654 11614 11682 11695
refl 6538
law 11697
subst 11651 6537 11614 11696 11698
subst 11613 11615 11605 11650 11699
refl 11608
law 11701
subst 11612 6538 11605 11700 11702
= 6544 8206
= 6540 1
* 8083 17
* 6536 112
= 11707 1
* 17 351
* 389 11709
* 112 312
* 351 11711
= 11712 1
* 17 389
* 11714 351
* 112 351
* 11716 1
* 112 8154
= 11717 11718
* 127 5
* 11720 1
* 127 59
= 11721 11722
all 11723
spec 86 17 3841
spec 11724 389 11725
spec 11719 351 11726
* 389 17
* 11728 351
* 351 112
* 11730 312
= 11731 11668
= 8154 10753
spec 66 389 3841
spec 11733 17 11734
refl 11729
law 11736
subst 11732 11728 11714 11735 11737
= 1 11731
* 11730 1
* 351 492
= 11740 11741
spec 11646 17 11647
spec 11742 351 11743
subst 11739 11729 11710 11744 11737
subst 11713 11729 11715 11738 11745
subst 11713 11715 11603 11727 11746
* 351 17
* 389 11748
* 312 112
* 351 11750
= 11751 8154
spec 11669 17 11670
refl 11749
law 11754
subst 11752 11748 11709 11753 11755
spec 11661 17 11662
subst 11708 11749 11710 11756 11757
subst 11708 11710 11603 11747 11758
= 6540 3782
subst 11760 6523 8083 11671 10751
subst 11705 11706 11603 11759 11761
refl 6539
law 11763
subst 11704 6535 11603 11762 11764
subst 6545 11608 11606 11703 11765
subst 11607 6539 11606 11766 11764
* 8083 6529
* 6536 6532
= 11769 1
* 8083 6528
+ 11706 11771
* 6536 6531
+ 11707 11773
= 11774 1
+ 11603 11771
+ 11609 11773
= 11777 11611
spec 11661 6528 11662
refl 11776
law 11780
subst 11778 11771 11605 11779 11781
+ 1 11773
= 11774 11783
refl 11772
law 11785
subst 11784 11706 11603 11759 11786
subst 11775 11776 11606 11782 11787
* 6536 113
+ 11707 11659
= 11789 11790
* 6541 8
* 6541 5
+ 11793 11624
= 11792 11794
all 11795
spec 74 8083 3841
spec 11796 17 11797
spec 11791 6528 11798
subst 11770 11772 11606 11788 11799
* 1 6532
= 6533 11801
refl 6530
law 11803
subst 11802 6523 8083 11671 11804
subst 6534 11768 11606 11800 11805
subst 6534 11606 6539 11767 11806
subst 6534 6539 6519 11602 11807
= 8635 6533
= 1 127
+ 390 1
= 11811 1488
imp 11812 89
all 11813
imp 11814 89
+ 1493 389
= 17 11816
imp 11817 89
all 11818
imp 11819 89
imp 11820 89
imp 11815 11821
imp 11822 89
imp 8769 8242
imp 11824 89
imp 11825 89
all 11826
imp 11827 89
imp 11828 89
all 11829
imp 11830 89
imp 11831 2313
imp 11832 89
imp 11833 89
imp 702 11834
imp 11835 89
imp 11836 89
all 11837
imp 11838 89
imp 11839 89
all 11840
imp 11841 89
imp 5905 11842
all 11843
imp 11844 89
imp 11823 11845
imp 11846 89
imp 11847 89
imp 2164 11848
imp 11849 89
imp 11850 89
all 11851
imp 11852 89
imp 11853 89
all 11854
imp 11855 89
+ 341 1
= 11857 2206
imp 11858 89
all 11859
imp 11860 89
= 4112 3861
imp 11862 89
all 11863
imp 11864 89
= 1107 1169
imp 11866 89
all 11867
imp 11868 89
+ 1174 351
= 17 11870
imp 11871 89
all 11872
imp 11873 89
imp 11874 89
imp 11869 11875
imp 11876 89
imp 9024 8601
imp 11878 89
imp 11879 89
all 11880
imp 11881 89
imp 11882 89
all 11883
imp 11884 89
imp 11885 2313
imp 11886 89
imp 11887 89
imp 702 11888
imp 11889 89
imp 11890 89
all 11891
imp 11892 89
imp 11893 89
all 11894
imp 11895 89
imp 6642 11896
all 11897
imp 11898 89
imp 11877 11899
imp 11900 89
imp 11901 89
imp 2164 11902
imp 11903 89
imp 11904 89
all 11905
imp 11906 89
imp 11907 89
all 11908
imp 11909 89
+ 1 6531
= 127 11911
imp 8634 11912
imp 11910 11913
imp 11865 11914
+ 1045 1
= 11916 3131
imp 11917 89
all 11918
imp 11919 89
imp 9434 8803
imp 11921 89
imp 11922 89
all 11923
imp 11924 89
imp 11925 89
all 11926
imp 11927 89
imp 11928 2313
imp 11929 89
imp 11930 89
imp 702 11931
imp 11932 89
imp 11933 89
all 11934
imp 11935 89
imp 11936 89
all 11937
imp 11938 89
imp 6866 11939
all 11940
imp 11941 89
imp 3908 11942
imp 11943 89
imp 11944 89
imp 2164 11945
imp 11946 89
imp 11947 89
all 11948
imp 11949 89
imp 11950 89
all 11951
imp 11952 89
* 267 1158
+ 1 11954
= 5 11955
imp 8836 11956
imp 11953 11957
imp 11920 11958
all 11959
= 113 2504
imp 11961 89
all 11962
imp 11963 89
imp 9830 2286
imp 11965 89
imp 11966 89
all 11967
imp 11968 89
imp 11969 89
all 11970
imp 11971 89
imp 11972 2313
imp 11973 89
imp 11974 89
imp 702 11975
imp 11976 89
imp 11977 89
all 11978
imp 11979 89
imp 11980 89
all 11981
imp 11982 89
imp 2988 11983
all 11984
imp 11985 89
imp 1435 11986
imp 11987 89
imp 11988 89
imp 2164 11989
imp 11990 89
imp 11991 89
all 11992
imp 11993 89
imp 11994 89
all 11995
imp 11996 89
imp 9024 2286
imp 11998 89
imp 11999 89
all 12000
imp 12001 89
imp 12002 89
all 12003
imp 12004 89
imp 12005 2313
imp 12006 89
imp 12007 89
imp 702 12008
imp 12009 89
imp 12010 89
all 12011
imp 12012 89
imp 12013 89
all 12014
imp 12015 89
imp 2988 12016
all 12017
imp 12018 89
imp 1400 12019
imp 12020 89
imp 12021 89
imp 2164 12022
imp 12023 89
imp 12024 89
all 12025
imp 12026 89
imp 12027 89
all 12028
imp 12029 89
* 17 1121
+ 1 12031
= 5 12032
imp 12030 12033
imp 11997 12034
imp 11964 12035
all 12036
all 12037
spec 12038 312 3841
spec 11960 112 12039
spec 11915 17 12040
+ 312 1129
= 12042 2371
spec 11859 1129 3841
+ 341 1158
= 12045 1
= 1 6603
+ 1 1158
= 2800 12048
spec 15 1129 3841
spec 12049 312 12050
refl 6601
law 12052
subst 12047 6601 12042 12051 12053
subst 12046 6601 2371 3841 12054
mp 12043 12044 12055
intro 12056
mp 11861 12041 12057
mp 11856 12058 3841
mp 8275 12059 3841
refl 112
law 12061
subst 11810 112 6529 12060 12062
subst 11809 6529 112 12063 11804
subst 6527 6530 6519 11808 12064
imp 5905 5351
all 12066
imp 12067 89
imp 2245 12068
imp 12069 89
imp 12070 89
imp 2164 12071
imp 12072 89
imp 12073 89
all 12074
imp 12075 89
imp 12076 89
all 12077
imp 12078 89
= 311 1169
imp 12080 89
all 12081
imp 12082 89
+ 1174 248
= 17 12084
imp 12085 89
all 12086
imp 12087 89
imp 12088 89
imp 12083 12089
imp 12090 89
imp 6090 5502
imp 12092 89
imp 12093 89
imp 6056 12094
imp 12095 89
imp 12096 89
imp 5454 12097
imp 12098 89
imp 12099 89
imp 5388 12100
imp 12101 89
imp 12102 89
all 12103
imp 12104 89
imp 12105 89
all 12106
imp 12107 89
imp 12108 89
all 12109
imp 12110 89
imp 12111 89
all 12112
imp 12113 89
imp 12114 89
all 12115
imp 12116 89
imp 5986 12117
imp 12118 6120
imp 12119 89
imp 12120 2313
imp 12121 89
imp 12122 89
imp 702 12123
imp 12124 89
imp 12125 89
all 12126
imp 12127 89
imp 12128 89
all 12129
imp 12130 89
imp 6642 12131
all 12132
imp 12133 89
imp 12091 12134
imp 12135 89
imp 12136 89
imp 2164 12137
imp 12138 89
imp 12139 89
all 12140
imp 12141 89
imp 12142 89
all 12143
imp 12144 89
imp 4184 11899
imp 12146 89
imp 12147 89
imp 2164 12148
imp 12149 89
imp 12150 89
all 12151
imp 12152 89
imp 12153 89
all 12154
imp 12155 89
= 17 8635
imp 12156 12157
imp 12145 12158
imp 8521 12159
imp 8471 12160
imp 6604 12161
imp 6793 5667
imp 12163 89
imp 12164 89
imp 6759 12165
imp 12166 89
imp 12167 89
imp 5649 12168
imp 12169 89
imp 12170 89
imp 5583 12171
imp 12172 89
imp 12173 89
all 12174
imp 12175 89
imp 12176 89
all 12177
imp 12178 89
imp 12179 89
all 12180
imp 12181 89
imp 12182 89
all 12183
imp 12184 89
imp 12185 89
all 12186
imp 12187 89
imp 6689 12188
imp 12189 6823
imp 12190 89
imp 12191 2313
imp 12192 89
imp 12193 89
imp 702 12194
imp 12195 89
imp 12196 89
all 12197
imp 12198 89
imp 12199 89
all 12200
imp 12201 89
imp 6866 12202
all 12203
imp 12204 89
imp 3908 12205
imp 12206 89
imp 12207 89
imp 2164 12208
imp 12209 89
imp 12210 89
all 12211
imp 12212 89
imp 12213 89
all 12214
imp 12215 89
imp 6862 11942
imp 12217 89
imp 12218 89
imp 2164 12219
imp 12220 89
imp 12221 89
all 12222
imp 12223 89
imp 12224 89
all 12225
imp 12226 89
imp 12227 8839
imp 12216 12228
imp 8743 12229
imp 8718 12230
imp 6662 12231
all 12232
imp 7013 5747
imp 12234 89
imp 12235 89
imp 6983 12236
imp 12237 89
imp 12238 89
imp 6323 12239
imp 12240 89
imp 12241 89
imp 6257 12242
imp 12243 89
imp 12244 89
all 12245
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
imp 6913 12259
imp 12260 7043
imp 12261 89
imp 12262 2313
imp 12263 89
imp 12264 89
imp 702 12265
imp 12266 89
imp 12267 89
all 12268
imp 12269 89
imp 12270 89
all 12271
imp 12272 89
imp 8983 12273
all 12274
imp 12275 89
imp 2440 12276
imp 12277 89
imp 12278 89
imp 2164 12279
imp 12280 89
imp 12281 89
all 12282
imp 12283 89
imp 12284 89
all 12285
imp 12286 89
imp 9830 9086
imp 12288 89
imp 12289 89
all 12290
imp 12291 89
imp 12292 89
all 12293
imp 12294 89
imp 12295 2313
imp 12296 89
imp 12297 89
imp 702 12298
imp 12299 89
imp 12300 89
all 12301
imp 12302 89
imp 12303 89
all 12304
imp 12305 89
imp 8983 12306
all 12307
imp 12308 89
imp 9009 12309
imp 12310 89
imp 12311 89
imp 2164 12312
imp 12313 89
imp 12314 89
all 12315
imp 12316 89
imp 12317 89
all 12318
imp 12319 89
imp 12320 9122
imp 12287 12321
imp 8979 12322
imp 8949 12323
imp 8847 12324
all 12325
all 12326
imp 9350 7503
imp 12328 89
imp 12329 89
imp 9336 12330
imp 12331 89
imp 12332 89
imp 7195 12333
imp 12334 89
imp 12335 89
imp 7129 12336
imp 12337 89
imp 12338 89
all 12339
imp 12340 89
imp 12341 89
all 12342
imp 12343 89
imp 12344 89
all 12345
imp 12346 89
imp 12347 89
all 12348
imp 12349 89
imp 12350 89
all 12351
imp 12352 89
imp 9266 12353
imp 12354 9380
imp 12355 89
imp 12356 2313
imp 12357 89
imp 12358 89
imp 702 12359
imp 12360 89
imp 12361 89
all 12362
imp 12363 89
imp 12364 89
all 12365
imp 12366 89
imp 9259 12367
all 12368
imp 12369 89
imp 2600 12370
imp 12371 89
imp 12372 89
imp 2164 12373
imp 12374 89
imp 12375 89
all 12376
imp 12377 89
imp 12378 89
all 12379
imp 12380 89
imp 10155 9496
imp 12382 89
imp 12383 89
all 12384
imp 12385 89
imp 12386 89
all 12387
imp 12388 89
imp 12389 2313
imp 12390 89
imp 12391 89
imp 702 12392
imp 12393 89
imp 12394 89
all 12395
imp 12396 89
imp 12397 89
all 12398
imp 12399 89
imp 9259 12400
all 12401
imp 12402 89
imp 9419 12403
imp 12404 89
imp 12405 89
imp 2164 12406
imp 12407 89
imp 12408 89
all 12409
imp 12410 89
imp 12411 89
all 12412
imp 12413 89
imp 12414 3503
imp 12381 12415
imp 9255 12416
imp 9225 12417
imp 9131 12418
all 12419
all 12420
all 12421
imp 9758 10367
imp 12423 89
imp 12424 89
imp 9728 12425
imp 12426 89
imp 12427 89
imp 7407 12428
imp 12429 89
imp 12430 89
imp 7342 12431
imp 12432 89
imp 12433 89
all 12434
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
imp 9658 12448
imp 12449 9788
imp 12450 89
imp 12451 2313
imp 12452 89
imp 12453 89
imp 702 12454
imp 12455 89
imp 12456 89
all 12457
imp 12458 89
imp 12459 89
all 12460
imp 12461 89
imp 3108 12462
all 12463
imp 12464 89
imp 367 12465
imp 12466 89
imp 12467 89
imp 2164 12468
imp 12469 89
imp 12470 89
all 12471
imp 12472 89
imp 12473 89
all 12474
imp 12475 89
imp 12476 10473
imp 9651 12477
imp 9621 12478
imp 9539 12479
all 12480
all 12481
all 12482
all 12483
imp 10083 10501
imp 12485 89
imp 12486 89
imp 3254 12487
imp 12488 89
imp 12489 89
imp 10053 12490
imp 12491 89
imp 12492 89
imp 9988 12493
imp 12494 89
imp 12495 89
all 12496
imp 12497 89
imp 12498 89
all 12499
imp 12500 89
imp 12501 89
all 12502
imp 12503 89
imp 12504 89
all 12505
imp 12506 89
imp 12507 89
all 12508
imp 12509 89
imp 9973 12510
imp 12511 10113
imp 12512 89
imp 12513 2313
imp 12514 89
imp 12515 89
imp 702 12516
imp 12517 89
imp 12518 89
all 12519
imp 12520 89
imp 12521 89
all 12522
imp 12523 89
imp 3108 12524
all 12525
imp 12526 89
imp 367 12527
imp 12528 89
imp 12529 89
imp 2164 12530
imp 12531 89
imp 12532 89
all 12533
imp 12534 89
imp 12535 89
all 12536
imp 12537 89
imp 12538 10604
imp 9969 12539
imp 9939 12540
imp 9873 12541
all 12542
all 12543
all 12544
all 12545
all 12546
* 313 5592
s 12548
= 7 12549
imp 12550 89
all 12551
imp 12552 89
* 1 12549
+ 12554 5
= 6266 12555
imp 12556 89
all 12557
imp 12558 89
imp 12559 89
imp 12553 12560
imp 12561 89
imp 12562 2631
imp 12563 89
imp 12564 89
imp 3304 12565
imp 12566 89
imp 12567 89
imp 3254 12568
imp 12569 89
imp 12570 89
imp 10349 12571
imp 12572 89
imp 12573 89
imp 10284 12574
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
imp 12588 89
all 12589
imp 12590 89
imp 10269 12591
imp 12592 10397
imp 12593 89
imp 12594 2313
imp 12595 89
imp 12596 89
imp 702 12597
imp 12598 89
imp 12599 89
all 12600
imp 12601 89
imp 12602 89
all 12603
imp 12604 89
imp 3108 12605
all 12606
imp 12607 89
imp 367 12608
imp 12609 89
imp 12610 89
imp 2164 12611
imp 12612 89
imp 12613 89
all 12614
imp 12615 89
imp 12616 89
all 12617
imp 12618 89
* 310 4819
s 12620
= 169 12621
imp 12622 89
all 12623
imp 12624 89
* 1 12621
+ 12626 17
= 5109 12627
imp 12628 89
all 12629
imp 12630 89
imp 12631 89
imp 12625 12632
imp 12633 89
imp 12634 3468
imp 12635 89
imp 12636 89
all 12637
imp 12638 89
imp 12639 89
all 12640
imp 12641 89
imp 12642 2313
imp 12643 89
imp 12644 89
imp 702 12645
imp 12646 89
imp 12647 89
all 12648
imp 12649 89
imp 12650 89
all 12651
imp 12652 89
imp 3108 12653
all 12654
imp 12655 89
imp 3391 12656
imp 12657 89
imp 12658 89
imp 2164 12659
imp 12660 89
imp 12661 89
all 12662
imp 12663 89
imp 12664 89
all 12665
imp 12666 89
imp 12667 3503
imp 12619 12668
imp 3104 12669
imp 10265 12670
imp 10199 12671
all 12672
all 12673
all 12674
all 12675
all 12676
all 12677
* 313 6266
s 12679
= 7 12680
imp 12681 89
all 12682
imp 12683 89
* 1 12680
+ 12685 5
= 7138 12686
imp 12687 89
all 12688
imp 12689 89
imp 12690 89
imp 12684 12691
imp 12692 89
imp 12693 2631
imp 12694 89
imp 12695 89
imp 3304 12696
imp 12697 89
imp 12698 89
imp 3254 12699
imp 12700 89
imp 12701 89
imp 3195 12702
imp 12703 89
imp 12704 89
imp 3130 12705
imp 12706 89
imp 12707 89
all 12708
imp 12709 89
imp 12710 89
all 12711
imp 12712 89
imp 12713 89
all 12714
imp 12715 89
imp 12716 89
all 12717
imp 12718 89
imp 12719 89
all 12720
imp 12721 89
imp 3115 12722
imp 12723 3352
imp 12724 89
imp 12725 2313
imp 12726 89
imp 12727 89
imp 702 12728
imp 12729 89
imp 12730 89
all 12731
imp 12732 89
imp 12733 89
all 12734
imp 12735 89
imp 3108 12736
all 12737
imp 12738 89
imp 367 12739
imp 12740 89
imp 12741 89
imp 2164 12742
imp 12743 89
imp 12744 89
all 12745
imp 12746 89
imp 12747 89
all 12748
imp 12749 89
* 310 5109
s 12751
= 169 12752
imp 12753 89
all 12754
imp 12755 89
* 1 12752
+ 12757 17
= 5397 12758
imp 12759 89
all 12760
imp 12761 89
imp 12762 89
imp 12756 12763
imp 12764 89
imp 12765 3468
imp 12766 89
imp 12767 89
all 12768
imp 12769 89
imp 12770 89
all 12771
imp 12772 89
imp 12773 2313
imp 12774 89
imp 12775 89
imp 702 12776
imp 12777 89
imp 12778 89
all 12779
imp 12780 89
imp 12781 89
all 12782
imp 12783 89
imp 3108 12784
all 12785
imp 12786 89
imp 3391 12787
imp 12788 89
imp 12789 89
imp 2164 12790
imp 12791 89
imp 12792 89
all 12793
imp 12794 89
imp 12795 89
all 12796
imp 12797 89
imp 12798 3503
imp 12750 12799
imp 3104 12800
imp 3074 12801
imp 3015 12802
all 12803
all 12804
all 12805
all 12806
all 12807
all 12808
all 12809
= 7350 3312
imp 12811 89
all 12812
imp 12813 89
imp 12814 89
imp 3310 12815
imp 12816 89
imp 12817 2631
imp 12818 89
imp 12819 89
imp 3304 12820
imp 12821 89
imp 12822 89
imp 3254 12823
imp 12824 89
imp 12825 89
imp 3195 12826
imp 12827 89
imp 12828 89
imp 3130 12829
imp 12830 89
imp 12831 89
all 12832
imp 12833 89
imp 12834 89
all 12835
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
imp 3115 12846
imp 12847 3352
imp 12848 89
imp 12849 2313
imp 12850 89
imp 12851 89
imp 702 12852
imp 12853 89
imp 12854 89
all 12855
imp 12856 89
imp 12857 89
all 12858
imp 12859 89
imp 3108 12860
all 12861
imp 12862 89
imp 367 12863
imp 12864 89
imp 12865 89
imp 2164 12866
imp 12867 89
imp 12868 89
all 12869
imp 12870 89
imp 12871 89
all 12872
imp 12873 89
= 5592 3399
imp 12875 89
all 12876
imp 12877 89
imp 12878 89
imp 3397 12879
imp 12880 89
imp 12881 3468
imp 12882 89
imp 12883 89
all 12884
imp 12885 89
imp 12886 89
all 12887
imp 12888 89
imp 12889 2313
imp 12890 89
imp 12891 89
imp 702 12892
imp 12893 89
imp 12894 89
all 12895
imp 12896 89
imp 12897 89
all 12898
imp 12899 89
imp 3108 12900
all 12901
imp 12902 89
imp 3391 12903
imp 12904 89
imp 12905 89
imp 2164 12906
imp 12907 89
imp 12908 89
all 12909
imp 12910 89
imp 12911 89
all 12912
imp 12913 89
imp 12914 3503
imp 12874 12915
imp 3104 12916
imp 3074 12917
imp 3015 12918
all 12919
all 12920
all 12921
all 12922
all 12923
all 12924
all 12925
all 12926
spec 3517 2503 10733
spec 12927 2197 12928
spec 12810 2371 12929
spec 12678 1158 12930
spec 12547 1129 12931
spec 12484 312 12932
spec 12422 351 12933
spec 12327 389 12934
spec 12233 5 12935
spec 12162 112 12936
mp 6602 12937 3841
mp 8372 12938 3841
mp 8299 12939 3841
mp 12079 12940 3841
mp 11856 12941 3841
subst 6522 6524 6519 12065 12942
= 4354 6569
imp 12944 89
all 12945
imp 12946 89
+ 6574 1158
= 17 12948
imp 12949 89
all 12950
imp 12951 89
imp 12952 89
imp 12947 12953
imp 12954 89
imp 6586 5351
all 12956
imp 12957 89
imp 12955 12958
imp 12959 89
imp 12960 89
imp 2164 12961
imp 12962 89
imp 12963 89
all 12964
imp 12965 89
imp 12966 89
all 12967
imp 12968 89
= 2372 6607
imp 12970 89
all 12971
imp 12972 89
+ 6612 1121
= 17 12974
imp 12975 89
all 12976
imp 12977 89
imp 12978 89
imp 12973 12979
imp 12980 89
imp 6624 12131
all 12982
imp 12983 89
imp 12981 12984
imp 12985 89
imp 12986 89
imp 2164 12987
imp 12988 89
imp 12989 89
all 12990
imp 12991 89
imp 12992 89
all 12993
imp 12994 89
imp 4184 12134
imp 12996 89
imp 12997 89
imp 2164 12998
imp 12999 89
imp 13000 89
all 13001
imp 13002 89
imp 13003 89
all 13004
imp 13005 89
imp 13006 6521
imp 12995 13007
imp 6604 13008
imp 6682 12202
all 13010
imp 13011 89
imp 6678 13012
imp 13013 89
imp 13014 89
imp 2164 13015
imp 13016 89
imp 13017 89
all 13018
imp 13019 89
imp 13020 89
all 13021
imp 13022 89
imp 6862 12205
imp 13024 89
imp 13025 89
imp 2164 13026
imp 13027 89
imp 13028 89
all 13029
imp 13030 89
imp 13031 89
all 13032
imp 13033 89
imp 13034 104
imp 13023 13035
imp 6662 13036
all 13037
imp 6906 12273
all 13039
imp 13040 89
imp 6902 13041
imp 13042 89
imp 13043 89
imp 2164 13044
imp 13045 89
imp 13046 89
all 13047
imp 13048 89
imp 13049 89
all 13050
imp 13051 89
imp 2988 12273
all 13053
imp 13054 89
imp 1400 13055
imp 13056 89
imp 13057 89
imp 2164 13058
imp 13059 89
imp 13060 89
all 13061
imp 13062 89
imp 13063 89
all 13064
imp 13065 89
imp 13066 104
imp 13052 13067
imp 6886 13068
all 13069
all 13070
imp 7225 7503
imp 13072 89
imp 13073 89
imp 2866 13074
imp 13075 89
imp 13076 89
imp 7195 13077
imp 13078 89
imp 13079 89
imp 7129 13080
imp 13081 89
imp 13082 89
all 13083
imp 13084 89
imp 13085 89
all 13086
imp 13087 89
imp 13088 89
all 13089
imp 13090 89
imp 13091 89
all 13092
imp 13093 89
imp 13094 89
all 13095
imp 13096 89
imp 7114 13097
imp 13098 7255
imp 13099 89
imp 13100 2313
imp 13101 89
imp 13102 89
imp 702 13103
imp 13104 89
imp 13105 89
all 13106
imp 13107 89
imp 13108 89
all 13109
imp 13110 89
imp 7110 13111
all 13112
imp 13113 89
imp 7106 13114
imp 13115 89
imp 13116 89
imp 2164 13117
imp 13118 89
imp 13119 89
all 13120
imp 13121 89
imp 13122 89
all 13123
imp 13124 89
imp 2988 13111
all 13126
imp 13127 89
imp 1400 13128
imp 13129 89
imp 13130 89
imp 2164 13131
imp 13132 89
imp 13133 89
all 13134
imp 13135 89
imp 13136 89
all 13137
imp 13138 89
imp 13139 104
imp 13125 13140
imp 7090 13141
all 13142
all 13143
all 13144
imp 2909 10367
imp 13146 89
imp 13147 89
imp 2866 13148
imp 13149 89
imp 13150 89
imp 7407 13151
imp 13152 89
imp 13153 89
imp 7342 13154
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
imp 13168 89
all 13169
imp 13170 89
imp 7327 13171
imp 13172 7437
imp 13173 89
imp 13174 2313
imp 13175 89
imp 13176 89
imp 702 13177
imp 13178 89
imp 13179 89
all 13180
imp 13181 89
imp 13182 89
all 13183
imp 13184 89
imp 7323 13185
all 13186
imp 13187 89
imp 7319 13188
imp 13189 89
imp 13190 89
imp 2164 13191
imp 13192 89
imp 13193 89
all 13194
imp 13195 89
imp 13196 89
all 13197
imp 13198 89
imp 2988 13185
all 13200
imp 13201 89
imp 1400 13202
imp 13203 89
imp 13204 89
imp 2164 13205
imp 13206 89
imp 13207 89
all 13208
imp 13209 89
imp 13210 89
all 13211
imp 13212 89
imp 13213 104
imp 13199 13214
imp 7303 13215
all 13216
all 13217
all 13218
all 13219
imp 2909 10501
imp 13221 89
imp 13222 89
imp 2866 13223
imp 13224 89
imp 13225 89
imp 2794 13226
imp 13227 89
imp 13228 89
imp 2729 13229
imp 13230 89
imp 13231 89
all 13232
imp 13233 89
imp 13234 89
all 13235
imp 13236 89
imp 13237 89
all 13238
imp 13239 89
imp 13240 89
all 13241
imp 13242 89
imp 13243 89
all 13244
imp 13245 89
imp 2714 13246
imp 13247 2957
imp 13248 89
imp 13249 2313
imp 13250 89
imp 13251 89
imp 702 13252
imp 13253 89
imp 13254 89
all 13255
imp 13256 89
imp 13257 89
all 13258
imp 13259 89
imp 2707 13260
all 13261
imp 13262 89
imp 1092 13263
imp 13264 89
imp 13265 89
imp 2164 13266
imp 13267 89
imp 13268 89
all 13269
imp 13270 89
imp 13271 89
all 13272
imp 13273 89
imp 2988 13260
all 13275
imp 13276 89
imp 1400 13277
imp 13278 89
imp 13279 89
imp 2164 13280
imp 13281 89
imp 13282 89
all 13283
imp 13284 89
imp 13285 89
all 13286
imp 13287 89
imp 13288 104
imp 13274 13289
imp 2703 13290
all 13291
all 13292
all 13293
all 13294
all 13295
= 6266 2917
imp 13297 89
all 13298
imp 13299 89
imp 13300 89
imp 2915 13301
imp 13302 89
imp 13303 2631
imp 13304 89
imp 13305 89
imp 2909 13306
imp 13307 89
imp 13308 89
imp 2866 13309
imp 13310 89
imp 13311 89
imp 2794 13312
imp 13313 89
imp 13314 89
imp 2729 13315
imp 13316 89
imp 13317 89
all 13318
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
imp 2714 13332
imp 13333 2957
imp 13334 89
imp 13335 2313
imp 13336 89
imp 13337 89
imp 702 13338
imp 13339 89
imp 13340 89
all 13341
imp 13342 89
imp 13343 89
all 13344
imp 13345 89
imp 2707 13346
all 13347
imp 13348 89
imp 1092 13349
imp 13350 89
imp 13351 89
imp 2164 13352
imp 13353 89
imp 13354 89
all 13355
imp 13356 89
imp 13357 89
all 13358
imp 13359 89
imp 2988 13346
all 13361
imp 13362 89
imp 1400 13363
imp 13364 89
imp 13365 89
imp 2164 13366
imp 13367 89
imp 13368 89
all 13369
imp 13370 89
imp 13371 89
all 13372
imp 13373 89
imp 13374 104
imp 13360 13375
imp 2703 13376
all 13377
all 13378
all 13379
all 13380
all 13381
all 13382
spec 3012 2503 7667
spec 13383 2197 13384
spec 13296 2371 13385
spec 13220 1158 13386
spec 13145 1129 13387
spec 13071 312 13388
spec 13038 1045 13389
spec 13009 5 13390
mp 6602 13391 3841
mp 12969 13392 3841
mp 12079 13393 3841
subst 6521 5 6519 12943 13394
mp 6520 3841 13395
intro 13396
gen 13397
mp 5979 6516 13398
intro 13399
dne 13400
mp 5889 3841 13401
intro 13402
gen 13403
mp 5077 5885 13404
intro 13405
dne 13406
mp 4781 3841 13407
intro 13408
gen 13409
mp 4621 4777 13410
intro 13411
dne 13412
mp 4555 3841 13413
intro 13414
gen 13415
mp 4337 4551 13416
intro 13417
dne 13418
intro 13419
mp 4197 3841 3841
intro 13421
intro 13422
mp 4199 3841 13423
intro 13424
dne 13425
mp 4197 13420 13426
intro 13427
mp 4196 3841 3841
intro 13429
intro 13430
mp 4199 3841 13431
intro 13432
dne 13433
mp 4196 13428 13434
intro 13435
mp 4200 3841 3841
intro 13437
intro 13438
mp 4202 3841 13439
intro 13440
dne 13441
mp 4200 13436 13442
intro 13443
mp 4153 3841 3841
intro 13445
intro 13446
mp 4202 3841 13447
intro 13448
dne 13449
mp 4153 13444 13450
intro 13451
mp 4203 13452 3841
mp 4216 3841 13453
intro 13454
gen 13455
mp 4205 3841 13456
intro 13457
dne 13458
mp 4212 3841 13459
intro 13460
gen 13461
mp 4208 3841 13462
intro 13463
dne 13464
mp 4106 3841 13465
intro 13466
gen 13467
mp 4067 4102 13468
intro 13469
dne 13470
mp 4022 3841 13471
intro 13472
gen 13473
mp 3946 4018 13474
intro 13475
dne 13476
intro 13477
mp 3816 3841 3841
intro 13479
intro 13480
mp 3819 3841 13481
intro 13482
dne 13483
= 11811 313
imp 13485 89
all 13486
imp 13487 89
= 1114 390
imp 13489 89
all 13490
imp 13491 89
= 3854 352
imp 13493 89
all 13494
imp 13495 89
= 1107 5
imp 13497 89
all 13498
imp 13499 89
= 3854 5
imp 13501 89
all 13502
imp 13503 89
imp 13500 13504
imp 13496 13505
= 2354 17
imp 13507 89
all 13508
imp 13509 89
= 2354 5
imp 13511 89
all 13512
imp 13513 89
imp 108 13514
imp 13510 13515
all 13516
spec 125 248 3841
spec 13517 310 13518
spec 13506 352 13519
spec 102 248 3841
mp 13492 13520 13521
mp 13488 13522 3841
mp 3814 13484 13523
mp 3815 13478 13524
mp 3847 3841 13525
intro 13526
gen 13527
mp 3822 3843 13528
intro 13529
dne 13530
intro 13531
intro 13532
intro 13533
intro 13534
intro 13535
gen 13536
gen 13537
gen 13538
gen 13539
gen 13540
gen 13541
gen 13542
gen 13543
gen 13544
gen 13545
gen 13546
intro 13547
intro 13548
intro 13549
intro 13550
intro 13551
= 169 352
imp 13553 89
all 13554
imp 13555 89
imp 13556 3767
all 13557
all 13558
* 1653 5
s 13560
= 350 13561
imp 13562 89
all 13563
imp 13564 89
* 1 13561
+ 13566 127
= 17 13567
imp 13568 89
all 13569
imp 13570 89
imp 13571 89
imp 13565 13572
imp 13573 89
imp 13574 89
imp 13559 13575
imp 13576 89
imp 13577 89
imp 266 13578
imp 13579 89
imp 13580 89
all 13581
imp 13582 89
imp 13583 89
all 13584
imp 13585 89
= 388 13561
imp 13587 89
all 13588
imp 13589 89
+ 13566 112
= 17 13591
imp 13592 89
all 13593
imp 13594 89
imp 13595 89
imp 13590 13596
imp 13597 89
imp 13598 89
imp 13559 13599
imp 13600 89
imp 13601 89
imp 266 13602
imp 13603 89
imp 13604 89
all 13605
imp 13606 89
imp 13607 89
all 13608
imp 13609 89
imp 13610 104
imp 13586 13611
all 13612
all 13613
imp 3808 13614
all 13615
imp 454 2099
all 13617
all 13618
imp 13619 1281
imp 13620 89
imp 13621 89
imp 266 13622
imp 13623 89
imp 13624 89
all 13625
imp 13626 89
imp 13627 89
all 13628
imp 13629 89
imp 13619 1340
imp 13631 89
imp 13632 89
imp 266 13633
imp 13634 89
imp 13635 89
all 13636
imp 13637 89
imp 13638 89
all 13639
imp 13640 89
imp 13641 104
imp 13630 13642
all 13643
all 13644
ind 3808
imp 454 3767
all 13647
all 13648
imp 13649 1340
imp 13650 89
imp 13651 89
imp 266 13652
imp 13653 89
imp 13654 89
all 13655
imp 13656 89
imp 13657 89
all 13658
imp 13659 89
imp 13660 1352
spec 3739 17 3841
spec 13661 1 13662
mp 13641 13663 3841
subst 6565 1 51 13664 7683
spec 13661 5 13662
mp 13630 13666 3841
subst 6522 51 1 13665 13667
intro 13668
intro 13669
gen 13670
gen 13671
mp 13645 13646 13672
* 5 341
s 13674
+ 13675 1
= 13676 292
imp 13677 89
all 13678
imp 13679 89
+ 297 13674
= 127 13681
imp 13682 89
all 13683
imp 13684 89
imp 13685 89
imp 13680 13686
imp 13687 89
imp 286 13688
imp 383 13689
all 13690
all 13691
imp 13692 406
imp 13693 89
imp 13694 89
imp 266 13695
imp 13696 89
imp 13697 89
all 13698
imp 13699 89
imp 13700 89
all 13701
imp 13702 89
* 1 127
= 17 13704
imp 13705 89
imp 13703 13706
imp 13707 89
imp 13708 89
all 13709
= 169 313
imp 13711 89
all 13712
imp 13713 89
imp 13714 13689
all 13715
all 13716
s 390
* 13718 5
s 13719
= 388 13720
imp 13721 89
all 13722
imp 13723 89
* 1 13720
+ 13725 112
= 17 13726
imp 13727 89
all 13728
imp 13729 89
imp 13730 89
imp 13724 13731
imp 13732 89
imp 13733 89
imp 13717 13734
imp 13735 89
imp 13736 89
imp 266 13737
imp 13738 89
imp 13739 89
all 13740
imp 13741 89
imp 13742 89
all 13743
imp 13744 89
* 5 267
s 13746
+ 13747 1
= 13748 292
imp 13749 89
all 13750
imp 13751 89
+ 297 13746
= 127 13753
imp 13754 89
all 13755
imp 13756 89
imp 13757 89
imp 13752 13758
imp 13759 89
imp 286 13760
imp 345 13761
all 13762
all 13763
imp 3391 89
imp 13764 13765
imp 13766 89
imp 13767 89
imp 266 13768
imp 13769 89
imp 13770 89
all 13771
imp 13772 89
imp 13773 89
all 13774
imp 13775 89
= 5 8162
imp 13777 89
imp 13776 13778
imp 13779 89
imp 13780 89
all 13781
imp 13782 89
imp 13745 13783
imp 1001 13761
all 13785
all 13786
imp 13787 1367
imp 13788 89
imp 13789 89
imp 266 13790
imp 13791 89
imp 13792 89
all 13793
imp 13794 89
imp 13795 89
all 13796
imp 13797 89
imp 1382 3090
all 13799
all 13800
imp 13801 1401
imp 13802 89
imp 13803 89
imp 266 13804
imp 13805 89
imp 13806 89
all 13807
imp 13808 89
imp 13809 89
all 13810
imp 13811 89
= 5 7856
imp 13813 89
imp 13812 13814
imp 13815 89
imp 13816 89
all 13817
imp 13818 89
imp 13798 13819
all 13820
spec 3792 112 3841
spec 13821 17 13822
spec 13784 5 13823
mp 13586 13824 3841
= 17 8162
imp 13826 89
imp 13776 13827
imp 13828 89
imp 13829 89
all 13830
= 350 13720
imp 13832 89
all 13833
imp 13834 89
+ 13725 127
= 17 13836
imp 13837 89
all 13838
imp 13839 89
imp 13840 89
imp 13835 13841
imp 13842 89
imp 13843 89
imp 13717 13844
imp 13845 89
imp 13846 89
imp 266 13847
imp 13848 89
imp 13849 89
all 13850
imp 13851 89
imp 13852 89
all 13853
imp 13854 89
= 169 1053
imp 13856 89
all 13857
imp 13858 89
imp 13859 13761
all 13860
all 13861
s 352
* 13863 5
s 13864
= 388 13865
imp 13866 89
all 13867
imp 13868 89
* 1 13865
+ 13870 112
= 17 13871
imp 13872 89
all 13873
imp 13874 89
imp 13875 89
imp 13869 13876
imp 13877 89
imp 13878 89
imp 13862 13879
imp 13880 89
imp 13881 89
imp 266 13882
imp 13883 89
imp 13884 89
all 13885
imp 13886 89
imp 13887 89
all 13888
imp 13889 89
imp 4228 89
imp 3093 13891
imp 13892 89
imp 13893 89
imp 266 13894
imp 13895 89
imp 13896 89
all 13897
imp 13898 89
imp 13899 89
all 13900
imp 13901 89
imp 13902 13814
imp 13903 89
imp 13904 89
all 13905
imp 13906 89
imp 13890 13907
imp 1001 3090
all 13909
all 13910
imp 13911 1367
imp 13912 89
imp 13913 89
imp 266 13914
imp 13915 89
imp 13916 89
all 13917
imp 13918 89
imp 13919 89
all 13920
imp 13921 89
* 5 1166
s 13923
+ 13924 1
= 13925 292
imp 13926 89
all 13927
imp 13928 89
+ 297 13923
= 127 13930
imp 13931 89
all 13932
imp 13933 89
imp 13934 89
imp 13929 13935
imp 13936 89
imp 286 13937
imp 1382 13938
all 13939
all 13940
imp 13941 1401
imp 13942 89
imp 13943 89
imp 266 13944
imp 13945 89
imp 13946 89
all 13947
imp 13948 89
imp 13949 89
all 13950
imp 13951 89
= 5 10753
imp 13953 89
imp 13952 13954
imp 13955 89
imp 13956 89
all 13957
imp 13958 89
imp 13922 13959
all 13960
spec 3792 127 3841
spec 13961 112 13962
spec 13908 5 13963
mp 13855 13964 3841
= 112 17
= 127 1
= 11714 1
= 1 112
mp 13826 3841 3841
intro 13970
intro 13971
mp 13828 3841 13972
intro 13973
dne 13974
refl 17
law 13976
subst 13969 17 8162 13975 13977
= 11714 7856
imp 13764 368
imp 13980 89
imp 13981 89
imp 266 13982
imp 13983 89
imp 13984 89
all 13985
imp 13986 89
imp 13987 89
all 13988
imp 13989 89
imp 13902 6522
imp 3104 13991
imp 1049 13938
all 13993
all 13994
imp 13995 1819
imp 13996 89
imp 13997 89
imp 266 13998
imp 13999 89
imp 14000 89
all 14001
imp 14002 89
imp 14003 89
all 14004
imp 14005 89
imp 4567 89
imp 13995 14007
imp 14008 89
imp 14009 89
imp 266 14010
imp 14011 89
imp 14012 89
all 14013
imp 14014 89
imp 14015 89
all 14016
imp 14017 89
imp 14018 104
imp 14006 14019
all 14020
spec 14021 5 3841
spec 13992 1 14022
= 112 2053
imp 14024 89
imp 13990 14025
mp 13990 3841 3841
intro 14027
intro 14028
mp 14026 3841 14029
intro 14030
dne 14031
mp 13990 14023 14032
mp 13776 3841 3841
intro 14034
intro 14035
mp 13828 3841 14036
intro 14037
dne 14038
mp 13776 14033 14039
refl 2053
law 14041
subst 13979 5 1 14040 14042
subst 13968 8162 17 13978 14043
mp 14024 3841 3841
intro 14045
intro 14046
mp 14026 3841 14047
intro 14048
dne 14049
subst 13967 2053 17 14044 14050
mp 13966 3841 14051
intro 14052
gen 14053
mp 13831 13965 14054
intro 14055
dne 14056
mp 37 3841 14057
intro 14058
gen 14059
mp 13710 13825 14060
intro 14061
dne 14062
intro 14063
intro 14064
gen 14065
gen 14066
intro 14067
gen 14068
mp 13616 13673 14069
gen 14070
mp 3810 13552 14071
intro 14072
imp 13710 89
= 112 8162
imp 14075 89
imp 13776 14076
imp 14077 89
imp 14078 89
all 14079
imp 14080 89
* 310 17
s 14082
= 7 14083
imp 14084 89
all 14085
imp 14086 89
* 1 14083
+ 14088 5
= 112 14089
imp 14090 89
all 14091
imp 14092 89
imp 14093 89
imp 14087 14094
imp 14095 89
imp 14096 89
all 14097
= 248 279
imp 14099 89
all 14100
imp 14101 89
imp 14102 89
imp 277 14103
imp 14104 89
imp 14105 89
all 14106
imp 14107 89
all 14108
spec 573 5 3841
spec 14109 1 14110
spec 571 112 14111
= 127 7856
imp 14113 89
imp 13902 14114
imp 14115 89
imp 14116 89
all 14117
imp 14118 89
spec 14117 1 3841
= 127 259
imp 14121 89
all 14122
imp 14123 89
imp 14124 89
imp 257 14125
imp 14126 89
= 389 279
imp 14128 89
all 14129
imp 14130 89
imp 14131 89
imp 277 14132
imp 14133 89
= 389 13681
imp 14135 89
all 14136
imp 14137 89
imp 14138 89
imp 13680 14139
imp 14140 89
imp 14134 14141
imp 383 14142
all 14143
all 14144
= 169 392
imp 14146 89
all 14147
imp 14148 89
+ 397 17
= 127 14150
imp 14151 89
all 14152
imp 14153 89
imp 14154 89
imp 14149 14155
imp 14156 89
imp 14157 89
imp 14145 14158
imp 14159 89
imp 14160 89
imp 14127 14161
imp 14162 89
imp 14163 89
all 14164
imp 14165 89
spec 13774 17 3841
* 51 17
s 14168
= 251 14169
imp 14170 89
all 14171
imp 14172 89
* 1 14169
+ 14174 51
= 112 14175
imp 14176 89
all 14177
imp 14178 89
imp 14179 89
imp 14173 14180
imp 14181 89
* 290 127
s 14183
= 3754 14184
imp 14185 89
all 14186
imp 14187 89
* 1 14184
+ 14189 3752
= 248 14190
imp 14191 89
all 14192
imp 14193 89
imp 14194 89
imp 14188 14195
imp 14196 89
imp 972 14197
imp 1382 14198
all 14199
all 14200
imp 14201 14097
imp 14202 89
imp 14203 89
imp 14182 14204
imp 14205 89
spec 14164 5 3841
mp 14182 3841 3841
= 388 313
imp 14209 89
all 14210
imp 14211 89
= 7 617
imp 14213 89
all 14214
imp 14215 89
* 1 617
+ 14217 5
= 389 14218
imp 14219 89
all 14220
imp 14221 89
imp 14222 89
imp 14216 14223
imp 14224 89
* 2297 248
s 14226
= 13676 14227
imp 14228 89
all 14229
imp 14230 89
* 1 14227
+ 14232 13674
= 389 14233
imp 14234 89
all 14235
imp 14236 89
imp 14237 89
imp 14231 14238
imp 14239 89
imp 14225 14240
imp 14212 14241
* 290 389
s 14243
= 13748 14244
imp 14245 89
all 14246
imp 14247 89
* 1 14244
+ 14249 13746
= 351 14250
imp 14251 89
all 14252
imp 14253 89
imp 14254 89
imp 14248 14255
imp 14256 89
imp 759 14257
imp 13859 14258
all 14259
spec 14260 5 3841
spec 14242 1 14261
= 388 312
imp 14263 89
all 14264
imp 14265 89
= 388 5
imp 14267 89
all 14268
imp 14269 89
imp 13514 14270
imp 14266 14271
= 350 5
imp 14273 89
all 14274
imp 14275 89
imp 108 14276
imp 3555 14277
all 14278
spec 125 6 3841
spec 14279 389 14280
spec 14272 390 14281
mp 1382 14282 3841
spec 102 389 3841
mp 13496 14283 14284
mp 13556 14262 14285
mp 972 14286 3841
intro 14287
intro 14288
gen 14289
gen 14290
mp 14201 3841 14291
mp 14096 14292 3841
intro 14293
mp 14203 14208 14294
intro 14295
mp 14206 14207 14296
intro 14297
mp 14166 14167 14298
intro 14299
mp 13776 3841 14300
* 1653 17
s 14302
= 3710 14303
imp 14304 89
all 14305
imp 14306 89
* 1 14303
+ 14308 3708
= 112 14309
imp 14310 89
all 14311
imp 14312 89
imp 14313 89
imp 14307 14314
imp 14315 89
= 350 14303
imp 14317 89
all 14318
imp 14319 89
+ 14308 127
= 112 14321
imp 14322 89
all 14323
imp 14324 89
imp 14325 89
imp 14320 14326
imp 14327 89
* 13718 112
s 14329
= 311 14330
imp 14331 89
all 14332
imp 14333 89
* 1 14330
+ 14335 248
= 127 14336
imp 14337 89
all 14338
imp 14339 89
imp 14340 89
imp 14334 14341
imp 14342 89
= 7 14330
imp 14344 89
all 14345
imp 14346 89
+ 14335 5
= 127 14348
imp 14349 89
all 14350
imp 14351 89
imp 14352 89
imp 14347 14353
imp 14354 89
imp 14355 13967
imp 14343 14356
* 13863 127
s 14358
= 169 14359
imp 14360 89
all 14361
imp 14362 89
* 1 14359
+ 14364 17
= 248 14365
imp 14366 89
all 14367
imp 14368 89
imp 14369 89
imp 14363 14370
imp 14371 89
= 7 14359
imp 14373 89
all 14374
imp 14375 89
+ 14364 5
= 248 14377
imp 14378 89
all 14379
imp 14380 89
imp 14381 89
imp 14376 14382
imp 14383 89
imp 14384 104
imp 14372 14385
all 14386
= 169 617
imp 14388 89
all 14389
imp 14390 89
+ 14217 17
= 389 14392
imp 14393 89
all 14394
imp 14395 89
imp 14396 89
imp 14391 14397
imp 14398 89
imp 14225 104
imp 14399 14400
all 14401
all 14402
= 351 695
imp 14404 89
all 14405
imp 14406 89
imp 14407 89
imp 693 14408
imp 14409 89
= 351 845
imp 14411 89
all 14412
imp 14413 89
imp 14414 89
imp 844 14415
imp 14416 89
imp 14417 104
imp 14410 14418
all 14419
all 14420
all 14421
spec 858 17 3841
spec 14422 5 14423
spec 14403 349 14424
spec 14387 112 14425
spec 14357 8162 14426
mp 14328 14427 3841
= 311 310
imp 14429 89
all 14430
imp 14431 89
= 11811 390
imp 14433 89
all 14434
imp 14435 89
* 390 112
s 14437
= 7 14438
imp 14439 89
all 14440
imp 14441 89
* 1 14438
+ 14443 5
= 127 14444
imp 14445 89
all 14446
imp 14447 89
imp 14448 89
imp 14442 14449
imp 14450 89
= 2086 14330
imp 14452 89
all 14453
imp 14454 89
+ 14335 2084
= 127 14456
imp 14457 89
all 14458
imp 14459 89
imp 14460 89
imp 14455 14461
imp 14462 89
imp 14451 14463
imp 14436 14464
imp 13556 14198
all 14466
spec 14467 127 3841
spec 14465 1 14468
spec 92 349 3841
mp 14432 14469 14470
mp 14096 14471 3841
mp 14316 14428 14472
mp 14075 14301 14473
intro 14474
mp 14078 14120 14475
intro 14476
mp 14119 3841 14477
intro 14478
gen 14479
mp 14098 14112 14480
intro 14481
dne 14482
intro 14483
mp 1366 3841 3841
intro 14485
intro 14486
mp 3741 3841 14487
intro 14488
dne 14489
mp 1366 14484 14490
intro 14491
mp 2116 3841 3841
intro 14493
intro 14494
mp 3741 3841 14495
intro 14496
dne 14497
mp 2116 14492 14498
intro 14499
mp 3742 3841 3841
intro 14501
intro 14502
mp 3744 3841 14503
intro 14504
dne 14505
mp 3742 14500 14506
intro 14507
mp 266 3841 3841
intro 14509
intro 14510
mp 3744 3841 14511
intro 14512
dne 14513
mp 266 14508 14514
intro 14515
mp 3745 14516 3841
mp 14081 3841 14517
intro 14518
gen 14519
mp 3747 3841 14520
intro 14521
dne 14522
mp 14074 3841 14523
intro 14524
gen 14525
mp 3750 3841 14526
intro 14527
dne 14528
intro 14529
gen 14530
gen 14531
gen 14532
mp 3793 14073 14533
intro 14534
= 5 51
= 17 51
= 350 14169
imp 14538 89
all 14539
imp 14540 89
+ 14174 127
= 112 14542
imp 14543 89
all 14544
imp 14545 89
imp 14546 89
imp 14541 14547
imp 14548 89
= 7 14169
imp 14550 89
all 14551
imp 14552 89
+ 14174 5
= 112 14554
imp 14555 89
all 14556
imp 14557 89
imp 14558 89
imp 14553 14559
imp 14560 89
= 112 1
imp 14561 14562
imp 14549 14563
* 51 112
s 14565
= 169 14566
imp 14567 89
all 14568
imp 14569 89
* 1 14566
+ 14571 17
= 127 14572
imp 14573 89
all 14574
imp 14575 89
imp 14576 89
imp 14570 14577
imp 14578 89
= 7 14566
imp 14580 89
all 14581
imp 14582 89
+ 14571 5
= 127 14584
imp 14585 89
all 14586
imp 14587 89
imp 14588 89
imp 14583 14589
imp 14590 89
imp 14591 104
imp 14579 14592
all 14593
= 389 695
imp 14595 89
all 14596
imp 14597 89
imp 14598 89
imp 693 14599
imp 14600 89
= 389 845
imp 14602 89
all 14603
imp 14604 89
imp 14605 89
imp 844 14606
imp 14607 89
imp 14608 104
imp 14601 14609
all 14610
all 14611
all 14612
spec 858 5 3841
spec 14613 1 14614
spec 856 0 14615
spec 14594 17 14616
spec 14564 51 14617
mp 1339 14618 3841
mp 266 14619 3841
intro 14620
mp 1339 3841 3841
intro 14622
intro 14623
mp 3727 3841 14624
intro 14625
dne 14626
mp 1339 14621 14627
intro 14628
mp 3726 3841 3841
intro 14630
intro 14631
mp 3727 3841 14632
intro 14633
dne 14634
mp 3726 14629 14635
intro 14636
mp 3728 3841 3841
intro 14638
intro 14639
mp 3730 3841 14640
intro 14641
dne 14642
mp 3728 14637 14643
intro 14644
mp 3730 3841 14511
intro 14646
dne 14647
mp 266 14645 14648
intro 14649
mp 3731 14650 3841
mp 14537 3841 14651
intro 14652
gen 14653
mp 3733 3841 14654
intro 14655
dne 14656
mp 14536 3841 14657
intro 14658
gen 14659
mp 3736 3841 14660
intro 14661
dne 14662
intro 14663
gen 14664
gen 14665
mp 3740 14535 14666
intro 14667
imp 1470 89
= 11811 5
imp 14670 89
all 14671
imp 14672 89
imp 14673 89
= 8 389
imp 14675 89
all 14676
imp 14677 89
imp 14674 14678
spec 1326 127 3841
spec 14679 112 14680
mp 14669 14681 3841
* 112 3614
= 14683 69
+ 389 51
* 127 14685
= 14686 1
* 310 112
* 390 127
= 14689 1
* 112 6
= 14691 492
+ 127 193
+ 127 5
= 14693 14694
+ 1 6
= 14696 42
= 6 17
imp 14697 14698
+ 1 168
= 14700 13
= 168 5
imp 14701 14702
all 14703
spec 46 193 3841
spec 14704 5 14705
spec 14699 127 14706
+ 248 6
= 14708 1
+ 248 17
= 1 14710
= 2190 14685
imp 14712 89
all 14713
imp 14714 89
= 14694 3614
imp 14715 14716
+ 14685 1
= 14718 248
imp 14719 89
all 14720
imp 14721 89
imp 14722 1471
imp 14723 89
imp 14717 14724
mp 14717 3841 3841
intro 14726
intro 14727
mp 14725 3841 14728
intro 14729
dne 14730
= 1114 14685
imp 14732 89
all 14733
imp 14734 89
= 2190 389
imp 14736 89
all 14737
imp 14738 89
= 1114 5
imp 14740 89
all 14741
imp 14742 89
imp 13504 14743
imp 1118 14744
= 3854 17
imp 14746 89
all 14747
imp 14748 89
imp 108 13504
imp 14749 14750
all 14751
spec 125 127 3841
spec 14752 248 14753
spec 14745 3614 14754
= 11811 248
imp 14756 89
all 14757
imp 14758 89
imp 14759 89
imp 13500 89
= 8 351
imp 14762 89
all 14763
imp 14764 89
imp 14761 14765
spec 1326 248 3841
spec 14766 127 14767
mp 14760 14768 3841
mp 14739 14755 14769
= 3614 3614
spec 14733 51 3841
refl 3614
law 14773
mp 14771 14772 14774
intro 14775
mp 14735 14770 14776
mp 14715 14731 14777
refl 14694
law 14779
subst 14711 14694 3614 14778 14780
+ 1 51
= 14708 14782
= 1 389
= 1 708
refl 128
law 14786
subst 14785 128 248 3841 14787
refl 248
law 14789
subst 14784 248 128 14788 14790
+ 1 127
+ 51 14792
+ 128 51
+ 708 51
= 1 14795
= 14795 1
+ 14792 51
+ 5 248
+ 14799 51
= 14800 1
+ 51 127
+ 1 14802
+ 5 470
+ 51 8
= 14804 14805
spec 34 1 3841
spec 33 51 14807
spec 14806 127 14808
+ 1 3686
+ 5 3614
= 14811 8
+ 1 248
= 2190 14813
spec 15 127 3841
spec 14814 51 14815
refl 14810
law 14817
subst 14812 3686 14802 14816 14818
+ 14799 1
+ 5 2190
= 14820 14821
spec 23 1 3841
spec 22 127 14823
spec 14822 51 14824
subst 14801 14810 14803 14819 14825
subst 14801 14803 14793 14809 14826
= 14795 14782
spec 14814 1 14815
refl 14794
law 14830
subst 14828 128 14792 14829 14831
subst 14797 14798 14793 14827 14832
subst 14796 14794 14793 14833 14831
+ 127 470
+ 248 7972
= 14836 1
+ 51 128
+ 51 708
= 14839 470
refl 14838
law 14841
subst 14840 128 14792 14829 14842
+ 248 470
+ 51 2190
= 14844 14845
+ 389 8
+ 5 1114
= 14847 14848
all 14849
spec 34 127 3841
spec 14850 51 14851
spec 14846 1 14852
subst 14837 14838 14793 14843 14853
= 14708 2190
= 6 1
spec 15 1 3841
spec 14 51 14857
+ 5 51
= 1 14859
= 14859 1
+ 1 0
s 14862
+ 5 0
s 14864
= 14865 193
add0 1
law 14867
refl 14863
law 14869
subst 14866 14862 1 14868 14870
addS 1 0
law 14872
subst 14861 14863 193 14871 14873
refl 14782
law 14875
subst 14860 14782 193 14874 14876
subst 14856 14782 470 14858 14877
refl 14693
law 14879
subst 14855 193 470 14878 14880
subst 14709 14835 14793 14854 14881
subst 14709 14793 14794 14834 14882
subst 14783 128 248 14791 14883
subst 14709 3614 14694 14781 14884
mp 14695 14707 14885
refl 220
law 14887
subst 14692 193 5 14886 14888
+ 13718 1
= 14890 6
imp 14891 89
all 14892
imp 14893 89
imp 14894 2487
= 7 390
imp 14896 89
all 14897
imp 14898 89
+ 349 112
= 14900 1053
= 169 2425
imp 14902 89
all 14903
imp 14904 89
imp 14905 306
all 14906
all 14907
s 1167
* 14909 5
s 14910
= 311 14911
imp 14912 89
all 14913
imp 14914 89
* 1 14911
+ 14916 248
= 17 14917
imp 14918 89
all 14919
imp 14920 89
imp 14921 89
imp 14915 14922
imp 14923 89
imp 14924 89
imp 14908 14925
imp 14926 89
imp 14927 89
imp 266 14928
imp 14929 89
imp 14930 89
all 14931
imp 14932 89
imp 14933 89
all 14934
imp 14935 89
imp 13859 306
all 14937
all 14938
= 350 13865
imp 14940 89
all 14941
imp 14942 89
+ 13870 127
= 17 14944
imp 14945 89
all 14946
imp 14947 89
imp 14948 89
imp 14943 14949
imp 14950 89
imp 14951 89
imp 14939 14952
imp 14953 89
imp 14954 89
imp 266 14955
imp 14956 89
imp 14957 89
all 14958
imp 14959 89
imp 14960 89
all 14961
imp 14962 89
imp 14963 2537
imp 14964 89
imp 14965 89
imp 14936 14966
imp 14967 89
imp 14968 89
imp 14901 14969
imp 14970 89
imp 14971 89
all 14972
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
imp 14899 14983
imp 14984 89
imp 14895 14985
imp 14986 89
imp 14673 2377
= 247 341
imp 12091 89
imp 1165 14990
imp 14991 89
imp 14992 89
imp 266 14993
imp 14994 89
imp 14995 89
all 14996
imp 14997 89
imp 14998 89
all 14999
imp 15000 89
imp 379 2458
imp 15002 89
imp 15003 89
imp 15001 15004
imp 15005 89
imp 15006 89
imp 14989 15007
imp 15008 89
imp 15009 89
all 15010
imp 15011 89
imp 15012 89
all 15013
imp 15014 89
imp 15015 89
all 15016
imp 15017 89
imp 15018 89
all 15019
imp 15020 89
imp 14678 15021
imp 15022 89
imp 14988 15023
imp 15024 89
= 1107 17
imp 15026 89
all 15027
imp 15028 89
imp 15029 1112
= 25 351
imp 15031 89
all 15032
imp 15033 89
= 1043 267
imp 1104 1200
imp 15036 89
imp 15037 89
imp 1157 15038
imp 15039 89
imp 15040 89
imp 15035 15041
imp 15042 89
imp 15043 89
all 15044
imp 15045 89
imp 15046 89
all 15047
imp 15048 89
imp 15049 89
all 15050
imp 15051 89
imp 15052 89
all 15053
imp 15054 89
imp 15034 15055
imp 15056 89
imp 15030 15057
imp 15058 89
+ 13863 1
= 15060 168
imp 15061 89
all 15062
imp 15063 89
imp 15064 191
+ 310 112
= 15066 1521
= 169 2371
imp 15068 89
all 15069
imp 15070 89
imp 15071 306
all 15072
all 15073
s 1130
* 15075 5
s 15076
= 311 15077
imp 15078 89
all 15079
imp 15080 89
* 1 15077
+ 15082 248
= 17 15083
imp 15084 89
all 15085
imp 15086 89
imp 15087 89
imp 15081 15088
imp 15089 89
imp 15090 89
imp 15074 15091
imp 15092 89
imp 15093 89
imp 266 15094
imp 15095 89
imp 15096 89
all 15097
imp 15098 89
imp 15099 89
all 15100
imp 15101 89
= 169 1521
imp 15103 89
all 15104
imp 15105 89
imp 15106 306
all 15107
all 15108
s 313
* 15110 5
s 15111
= 350 15112
imp 15113 89
all 15114
imp 15115 89
* 1 15112
+ 15117 127
= 17 15118
imp 15119 89
all 15120
imp 15121 89
imp 15122 89
imp 15116 15123
imp 15124 89
imp 15125 89
imp 15109 15126
imp 15127 89
imp 15128 89
imp 266 15129
imp 15130 89
imp 15131 89
all 15132
imp 15133 89
imp 15134 89
all 15135
imp 15136 89
imp 15137 1628
imp 15138 89
imp 15139 89
imp 15102 15140
imp 15141 89
imp 15142 89
imp 15067 15143
imp 15144 89
imp 15145 89
all 15146
imp 15147 89
imp 15148 89
all 15149
imp 15150 89
imp 15151 89
all 15152
imp 15153 89
imp 15154 89
all 15155
imp 15156 89
imp 13556 15157
imp 15158 89
imp 15065 15159
imp 15160 89
* 1 6
= 14689 15162
imp 15161 15163
imp 15059 15164
= 3016 112
imp 15166 89
all 15167
imp 15168 89
imp 15169 1471
= 113 312
imp 15171 89
all 15172
imp 15173 89
= 1781 1045
imp 3050 1833
imp 15176 89
imp 15177 89
imp 15175 15178
imp 15179 89
imp 15180 89
all 15181
imp 15182 89
imp 15183 89
all 15184
imp 15185 89
imp 15186 89
all 15187
imp 15188 89
imp 15189 89
all 15190
imp 15191 89
imp 15174 15192
imp 15193 89
imp 15170 15194
imp 15195 89
+ 15110 1
= 15197 387
imp 15198 89
all 15199
imp 15200 89
imp 15201 191
= 1922 1486
= 169 2206
imp 15204 89
all 15205
imp 15206 89
imp 15207 306
all 15208
all 15209
s 2425
* 15211 5
s 15212
= 311 15213
imp 15214 89
all 15215
imp 15216 89
* 1 15213
+ 15218 248
= 17 15219
imp 15220 89
all 15221
imp 15222 89
imp 15223 89
imp 15217 15224
imp 15225 89
imp 15226 89
imp 15210 15227
imp 15228 89
imp 15229 89
imp 266 15230
imp 15231 89
imp 15232 89
all 15233
imp 15234 89
imp 15235 89
all 15236
imp 15237 89
imp 15238 1961
imp 15239 89
imp 15240 89
imp 15203 15241
imp 15242 89
imp 15243 89
all 15244
imp 15245 89
imp 15246 89
all 15247
imp 15248 89
imp 15249 89
all 15250
imp 15251 89
imp 15252 89
all 15253
imp 15254 89
imp 14212 15255
imp 15256 89
imp 15202 15257
imp 15258 89
= 353 3543
imp 15259 15260
imp 15196 15261
all 15262
= 3829 112
imp 15264 89
all 15265
imp 15266 89
imp 15267 1471
= 113 341
imp 15269 89
all 15270
imp 15271 89
= 1781 1166
imp 2566 306
all 15274
all 15275
= 311 2587
imp 15277 89
all 15278
imp 15279 89
+ 2592 248
= 17 15281
imp 15282 89
all 15283
imp 15284 89
imp 15285 89
imp 15280 15286
imp 15287 89
imp 15288 89
imp 15276 15289
imp 15290 89
imp 15291 89
imp 266 15292
imp 15293 89
imp 15294 89
all 15295
imp 15296 89
imp 15297 89
all 15298
imp 15299 89
imp 15300 1833
imp 15301 89
imp 15302 89
imp 15273 15303
imp 15304 89
imp 15305 89
all 15306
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
imp 15272 15317
imp 15318 89
imp 15268 15319
imp 15320 89
= 3848 387
imp 15322 89
all 15323
imp 15324 89
imp 15325 191
= 388 1053
imp 15327 89
all 15328
imp 15329 89
= 1922 1167
imp 3896 1961
imp 15332 89
imp 15333 89
imp 15331 15334
imp 15335 89
imp 15336 89
all 15337
imp 15338 89
imp 15339 89
all 15340
imp 15341 89
imp 15342 89
all 15343
imp 15344 89
imp 15345 89
all 15346
imp 15347 89
imp 15330 15348
imp 15349 89
imp 15326 15350
imp 15351 89
= 314 3543
imp 15352 15353
imp 15321 15354
all 15355
all 15356
spec 3549 248 3841
spec 15357 1 15358
spec 15263 112 15359
spec 15165 17 15360
imp 14759 2377
= 2195 341
imp 2257 2458
imp 15364 89
imp 15365 89
imp 15001 15366
imp 15367 89
imp 15368 89
imp 15363 15369
imp 15370 89
imp 15371 89
all 15372
imp 15373 89
imp 15374 89
all 15375
imp 15376 89
imp 15377 89
all 15378
imp 15379 89
imp 15380 89
all 15381
imp 15382 89
imp 14739 15383
imp 15384 89
imp 15362 15385
imp 15386 89
= 708 389
imp 1111 191
imp 1194 1628
imp 15390 89
imp 15391 89
imp 1157 15392
imp 15393 89
imp 15394 89
imp 1120 15395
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
imp 15406 89
all 15407
imp 15408 89
imp 1118 15409
imp 15410 89
imp 15389 15411
imp 15412 89
imp 15029 191
imp 1157 1745
imp 15415 89
imp 15416 89
imp 15035 15417
imp 15418 89
imp 15419 89
all 15420
imp 15421 89
imp 15422 89
all 15423
imp 15424 89
imp 15425 89
all 15426
imp 15427 89
imp 15428 89
all 15429
imp 15430 89
imp 15034 15431
imp 15432 89
imp 15414 15433
imp 15434 89
imp 15413 15435
imp 15388 15436
+ 389 5
= 15438 351
= 3016 351
imp 15440 89
all 15441
imp 15442 89
imp 15443 191
= 3854 312
imp 15445 89
all 15446
imp 15447 89
= 3859 1045
imp 3050 3923
imp 15450 89
imp 15451 89
imp 15449 15452
imp 15453 89
imp 15454 89
all 15455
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
imp 15448 15466
imp 15467 89
imp 15444 15468
imp 15469 89
= 3016 17
imp 15471 89
all 15472
imp 15473 89
imp 15474 191
= 25 312
imp 15476 89
all 15477
imp 15478 89
= 1043 1045
imp 3050 1745
imp 15481 89
imp 15482 89
imp 15480 15483
imp 15484 89
imp 15485 89
all 15486
imp 15487 89
imp 15488 89
all 15489
imp 15490 89
imp 15491 89
all 15492
imp 15493 89
imp 15494 89
all 15495
imp 15496 89
imp 15479 15497
imp 15498 89
imp 15475 15499
imp 15500 89
imp 15470 15501
imp 15439 15502
all 15503
= 18 312
imp 15267 191
imp 15300 1858
imp 15507 89
imp 15508 89
imp 15273 15509
imp 15510 89
imp 15511 89
all 15512
imp 15513 89
imp 15514 89
all 15515
imp 15516 89
imp 15517 89
all 15518
imp 15519 89
imp 15520 89
all 15521
imp 15522 89
imp 15272 15523
imp 15524 89
imp 15506 15525
imp 15526 89
= 25 341
imp 15528 89
all 15529
imp 15530 89
= 1043 1166
imp 15300 1745
imp 15533 89
imp 15534 89
imp 15532 15535
imp 15536 89
imp 15537 89
all 15538
imp 15539 89
imp 15540 89
all 15541
imp 15542 89
imp 15543 89
all 15544
imp 15545 89
imp 15546 89
all 15547
imp 15548 89
imp 15531 15549
imp 15550 89
imp 3834 15551
imp 15552 89
imp 15527 15553
imp 15505 15554
all 15555
all 15556
spec 3587 248 3841
spec 15557 127 15558
spec 15504 1 15559
spec 15437 112 15560
mp 1473 15561 3841
mp 15387 15562 3841
mp 15025 15361 15563
= 14890 248
imp 15565 89
all 15566
imp 15567 89
imp 15568 2487
= 2190 390
imp 15570 89
all 15571
imp 15572 89
= 2195 1053
imp 2257 2537
imp 15575 89
imp 15576 89
imp 14936 15577
imp 15578 89
imp 15579 89
imp 15574 15580
imp 15581 89
imp 15582 89
all 15583
imp 15584 89
imp 15585 89
all 15586
imp 15587 89
imp 15588 89
all 15589
imp 15590 89
imp 15591 89
all 15592
imp 15593 89
imp 15573 15594
imp 15595 89
imp 15569 15596
imp 15597 89
= 14693 310
= 14708 390
= 15060 389
imp 15601 89
all 15602
imp 15603 89
imp 15604 191
= 1114 352
imp 15606 89
all 15607
imp 15608 89
= 1119 1521
imp 15102 15392
imp 15611 89
imp 15612 89
imp 15610 15613
imp 15614 89
imp 15615 89
all 15616
imp 15617 89
imp 15618 89
all 15619
imp 15620 89
imp 15621 89
all 15622
imp 15623 89
imp 15624 89
all 15625
imp 15626 89
imp 15609 15627
imp 15628 89
imp 15605 15629
imp 15630 89
imp 15631 15161
imp 15600 15632
= 15438 352
= 15197 351
imp 15635 89
all 15636
imp 15637 89
imp 15638 191
= 3854 313
imp 15640 89
all 15641
imp 15642 89
= 3859 1486
imp 15238 3923
imp 15645 89
imp 15646 89
imp 15644 15647
imp 15648 89
imp 15649 89
all 15650
imp 15651 89
imp 15652 89
all 15653
imp 15654 89
imp 15655 89
all 15656
imp 15657 89
imp 15658 89
all 15659
imp 15660 89
imp 15643 15661
imp 15662 89
imp 15639 15663
imp 15664 89
= 15197 17
imp 15666 89
all 15667
imp 15668 89
imp 15669 191
= 25 313
imp 15671 89
all 15672
imp 15673 89
= 1043 1486
imp 15238 1745
imp 15676 89
imp 15677 89
imp 15675 15678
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
imp 15674 15692
imp 15693 89
imp 15670 15694
imp 15695 89
imp 15665 15696
imp 15634 15697
all 15698
= 18 313
= 3848 112
imp 15701 89
all 15702
imp 15703 89
imp 15704 191
= 113 1053
imp 15706 89
all 15707
imp 15708 89
= 1781 1167
imp 3896 1858
imp 15711 89
imp 15712 89
imp 15710 15713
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
imp 15724 89
all 15725
imp 15726 89
imp 15709 15727
imp 15728 89
imp 15705 15729
imp 15730 89
= 3848 17
imp 15732 89
all 15733
imp 15734 89
imp 15735 191
= 1043 1167
imp 3896 1745
imp 15738 89
imp 15739 89
imp 15737 15740
imp 15741 89
imp 15742 89
all 15743
imp 15744 89
imp 15745 89
all 15746
imp 15747 89
imp 15748 89
all 15749
imp 15750 89
imp 15751 89
all 15752
imp 15753 89
imp 3826 15754
imp 15755 89
imp 15736 15756
imp 15757 89
imp 15731 15758
imp 15700 15759
all 15760
all 15761
spec 3587 310 3841
spec 15762 127 15763
spec 15699 193 15764
spec 15633 17 15765
s 128
s 708
= 15768 193
refl 15767
law 15770
subst 15769 128 248 3841 15771
= 1 15768
= 15768 1
s 14792
= 1 14800
+ 14792 0
s 15777
+ 14799 0
s 15779
= 15780 193
add0 14792
law 15782
refl 15778
law 15784
subst 15781 15777 14792 15783 15785
addS 14792 0
law 15787
subst 14801 15778 15775 15786 15788
refl 14798
law 15790
subst 15776 14798 15775 15789 15791
subst 15769 128 14792 14829 15771
subst 15774 15775 14798 15792 15793
subst 15774 14798 14793 14827 15794
subst 15773 15767 14793 15795 15771
subst 14709 14793 15767 15796 14882
subst 14709 15767 310 15772 15797
mp 15599 15766 15798
imp 2988 2377
= 1119 127
imp 1268 3053
imp 15802 89
imp 15803 89
imp 15801 15804
imp 15805 89
imp 15806 89
all 15807
imp 15808 89
imp 15809 89
all 15810
imp 15811 89
imp 15812 89
all 15813
imp 15814 89
imp 15815 89
all 15816
imp 15817 89
imp 14743 15818
imp 15819 89
imp 15800 15820
imp 15821 89
= 14685 1
+ 51 248
= 1 390
= 390 1
+ 1 389
= 1114 15827
spec 15 248 3841
spec 15828 51 15829
= 1 14685
+ 248 0
s 15832
+ 389 0
s 15834
= 15835 193
add0 248
law 15837
refl 15833
law 15839
subst 15836 15832 248 15838 15840
addS 248 0
law 15842
subst 15823 15833 310 15841 15843
subst 15831 3614 310 15844 14774
subst 15826 3614 15824 15830 15845
refl 310
law 15847
subst 15825 310 15824 15846 15848
subst 15823 15824 310 15849 15830
subst 15822 3614 310 15850 3841
mp 15598 15799 15851
mp 14987 15564 15852
subst 14690 220 69 14889 15853
+ 112 2117
= 1 14689
* 15824 112
+ 51 389
* 15858 127
= 15859 1
* 248 112
+ 14565 15861
* 51 127
* 389 127
+ 15863 15864
= 15865 1
+ 112 15861
+ 127 15864
= 15868 128
spec 7934 112 7935
refl 15867
law 15871
subst 15869 15861 2117 15870 15872
+ 1 15864
= 15865 15874
spec 56 112 3841
refl 15862
law 15877
subst 15875 14565 112 15876 15878
subst 15866 15867 15855 15873 15879
* 15858 1
+ 55 7775
= 15881 15882
spec 7976 248 7977
spec 15883 112 15884
subst 15860 15862 15855 15880 15885
= 14689 13704
refl 14688
law 15888
subst 15887 310 15824 15846 15889
subst 14690 15857 15855 15886 15890
subst 15856 14688 15855 15891 15889
* 112 15824
* 127 15858
= 15894 1
* 112 51
+ 15896 2117
* 127 51
* 127 389
+ 15898 15899
+ 1 15899
= 15900 15901
spec 53 112 3841
refl 15897
law 15904
subst 15902 15896 112 15903 15905
* 127 470
* 127 1
+ 15898 15908
= 15907 15909
* 248 8
* 248 5
+ 15912 7744
= 15911 15913
all 15914
spec 74 112 3841
spec 15915 51 15916
spec 15910 248 15917
subst 15895 15897 15855 15906 15918
= 14686 15908
refl 14683
law 15921
subst 15920 3614 15824 15830 15922
subst 14687 15893 15855 15919 15923
subst 14687 15855 14688 15892 15924
subst 14687 14688 69 15854 15925
mp 14684 3841 15926
intro 15927
gen 15928
mp 1475 14682 15929
intro 15930
dne 15931
mp 3699 3841 15932
intro 15933
* 1 3614
= 15935 69
imp 14759 191
imp 15001 2260
imp 15938 89
imp 15939 89
imp 15363 15940
imp 15941 89
imp 15942 89
all 15943
imp 15944 89
imp 15945 89
all 15946
imp 15947 89
imp 15948 89
all 15949
imp 15950 89
imp 15951 89
all 15952
imp 15953 89
imp 14739 15954
imp 15955 89
imp 15937 15956
imp 15957 89
imp 15958 191
imp 14759 15959
imp 15435 191
imp 15029 15961
all 15962
spec 1770 127 3841
spec 15963 112 15964
spec 15960 17 15965
mp 1470 15966 3841
mp 3613 15967 3841
subst 13969 17 0 15968 13977
* 0 3614
= 15970 70
mp 3694 3841 3841
intro 15972
intro 15973
mp 3696 3841 15974
intro 15975
dne 15976
= 8 248
imp 15978 89
all 15979
imp 15980 89
= 310 1
= 1 3614
refl 3686
law 15984
subst 15983 3686 14802 14816 15985
= 3614 1
+ 127 0
s 15988
= 15833 193
add0 127
law 15991
refl 15989
law 15993
subst 15990 15988 127 15992 15994
addS 127 0
law 15996
subst 15987 15989 349 15995 15997
subst 15983 3686 349 15998 15985
subst 15982 3686 14802 14816 15999
subst 15982 14802 3686 15986 16000
subst 15981 349 3686 16001 3841
mp 3693 15977 16002
subst 6565 1 0 16003 7683
= 15970 1
* 5 0
* 17 0
= 1 16007
mul0 5
law 16009
refl 16006
law 16011
subst 16008 16006 0 16010 16012
* 0 14802
spec 49 14802 3841
= 15970 48
* 0 3686
refl 16017
law 16018
subst 16016 3686 14802 14816 16019
subst 16005 16014 0 16015 16020
subst 16005 0 16006 16013 16021
subst 15971 0 1 16004 16022
subst 15936 0 17 15969 16023
mp 3699 3841 16024
intro 16025
mp 14669 15934 16026
intro 16027
dne 16028
intro 16029
intro 16030
intro 16031
gen 16032
gen 16033
gen 16034
gen 16035
gen 16036
mp 3707 14668 16037
intro 16038
imp 348 13765
imp 16040 89
imp 16041 89
imp 266 16042
imp 16043 89
imp 16044 89
all 16045
imp 16046 89
imp 16047 89
all 16048
imp 16049 89
imp 16050 89
all 16051
spec 1041 112 3841
= 311 112
imp 16054 89
all 16055
imp 16056 89
imp 16057 1471
= 113 248
imp 16059 89
all 16060
imp 16061 89
= 1781 312
imp 1513 1833
imp 16064 89
imp 16065 89
imp 16063 16066
imp 16067 89
imp 16068 89
all 16069
imp 16070 89
imp 16071 89
all 16072
imp 16073 89
imp 16074 89
all 16075
imp 16076 89
imp 16077 89
all 16078
imp 16079 89
imp 16062 16080
imp 16081 89
imp 16058 16082
imp 16083 89
= 11811 127
imp 16085 89
all 16086
imp 16087 89
imp 16088 2487
= 128 389
imp 16090 89
all 16091
imp 16092 89
= 1477 341
imp 15001 3592
imp 16095 89
imp 16096 89
imp 16094 16097
imp 16098 89
imp 16099 89
all 16100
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
imp 16093 16111
imp 16112 89
imp 16089 16113
imp 16114 89
= 1107 248
imp 16116 89
all 16117
imp 16118 89
imp 16119 2377
= 2190 351
imp 16121 89
all 16122
imp 16123 89
= 2195 267
imp 1157 15366
imp 16126 89
imp 16127 89
imp 16125 16128
imp 16129 89
imp 16130 89
all 16131
imp 16132 89
imp 16133 89
all 16134
imp 16135 89
imp 16136 89
all 16137
imp 16138 89
imp 16139 89
all 16140
imp 16141 89
imp 16124 16142
imp 16143 89
imp 16120 16144
imp 16145 89
* 64 112
= 16147 17
+ 127 248
= 16149 389
+ 248 389
= 16151 351
= 11811 1523
imp 16153 89
all 16154
imp 16155 89
+ 1528 389
= 17 16157
imp 16158 89
all 16159
imp 16160 89
imp 16161 89
imp 16156 16162
imp 16163 89
imp 16164 89
imp 1520 16165
imp 16166 89
imp 16167 89
imp 266 16168
imp 16169 89
imp 16170 89
all 16171
imp 16172 89
imp 16173 89
all 16174
imp 16175 89
imp 1052 14007
imp 16177 89
imp 16178 89
imp 266 16179
imp 16180 89
imp 16181 89
all 16182
imp 16183 89
imp 16184 89
all 16185
imp 16186 89
= 1105 112
imp 3020 1112
imp 3050 1203
imp 16190 89
imp 16191 89
imp 3026 16192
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
imp 16203 89
all 16204
imp 16205 89
imp 3025 16206
imp 16207 89
imp 16189 16208
imp 16209 89
imp 16188 16210
imp 16187 16211
imp 1104 16212
imp 16176 16213
imp 16152 16214
+ 389 351
= 16216 312
= 1107 1488
imp 16218 89
all 16219
imp 16220 89
+ 1493 351
= 17 16222
imp 16223 89
all 16224
imp 16225 89
imp 16226 89
imp 16221 16227
imp 16228 89
imp 16229 89
imp 1485 16230
imp 16231 89
imp 16232 89
imp 266 16233
imp 16234 89
imp 16235 89
all 16236
imp 16237 89
imp 16238 89
all 16239
imp 16240 89
imp 1520 4054
imp 16242 89
imp 16243 89
imp 266 16244
imp 16245 89
imp 16246 89
all 16247
imp 16248 89
imp 16249 89
all 16250
imp 16251 89
= 1549 127
= 3829 351
imp 16254 89
all 16255
imp 16256 89
imp 16257 10892
= 3854 341
imp 16259 89
all 16260
imp 16261 89
= 3859 1166
imp 3920 10904
imp 16264 89
imp 16265 89
imp 15300 16266
imp 16267 89
imp 16268 89
imp 16263 16269
imp 16270 89
imp 16271 89
all 16272
imp 16273 89
imp 16274 89
all 16275
imp 16276 89
imp 16277 89
all 16278
imp 16279 89
imp 16280 89
all 16281
imp 16282 89
imp 16262 16283
imp 16284 89
imp 16258 16285
imp 16286 89
imp 16253 16287
imp 16252 16288
imp 1830 16289
imp 16241 16290
imp 16217 16291
all 16292
+ 351 312
= 16294 341
imp 5901 89
imp 1485 16296
imp 16297 89
imp 16298 89
imp 266 16299
imp 16300 89
imp 16301 89
all 16302
imp 16303 89
imp 16304 89
all 16305
imp 16306 89
= 2184 312
imp 16308 89
all 16309
imp 16310 89
imp 16311 10933
= 2354 267
imp 16313 89
all 16314
imp 16315 89
= 2379 1129
imp 2452 10945
imp 16318 89
imp 16319 89
imp 2233 16320
imp 16321 89
imp 16322 89
imp 16317 16323
imp 16324 89
imp 16325 89
all 16326
imp 16327 89
imp 16328 89
all 16329
imp 16330 89
imp 16331 89
all 16332
imp 16333 89
imp 16334 89
all 16335
imp 16336 89
imp 16316 16337
imp 16338 89
imp 16312 16339
imp 16340 89
imp 2533 16341
imp 16307 16342
imp 1548 16343
imp 15001 16344
imp 16295 16345
all 16346
all 16347
= 8719 341
imp 16349 89
all 16350
imp 16351 89
imp 16352 8305
= 11857 1045
imp 16354 89
all 16355
imp 16356 89
+ 1166 112
= 16358 1158
imp 8475 306
all 16360
all 16361
= 311 8496
imp 16363 89
all 16364
imp 16365 89
+ 8501 248
= 17 16367
imp 16368 89
all 16369
imp 16370 89
imp 16371 89
imp 16366 16372
imp 16373 89
imp 16374 89
imp 16362 16375
imp 16376 89
imp 16377 89
imp 266 16378
imp 16379 89
imp 16380 89
all 16381
imp 16382 89
imp 16383 89
all 16384
imp 16385 89
imp 15276 2601
imp 16387 89
imp 16388 89
imp 266 16389
imp 16390 89
imp 16391 89
all 16392
imp 16393 89
imp 16394 89
all 16395
imp 16396 89
imp 16397 8348
imp 16398 89
imp 16399 89
imp 16386 16400
imp 16401 89
imp 16402 89
imp 16359 16403
imp 16404 89
imp 16405 89
all 16406
imp 16407 89
imp 16408 89
all 16409
imp 16410 89
imp 16411 89
all 16412
imp 16413 89
imp 16414 89
all 16415
imp 16416 89
imp 16357 16417
imp 16418 89
imp 16353 16419
imp 16420 89
imp 2454 16421
imp 417 16422
imp 2257 16423
imp 1157 16424
imp 16125 16425
all 16426
all 16427
all 16428
imp 4110 1112
imp 4129 1200
imp 16431 89
imp 16432 89
imp 3444 16433
imp 16434 89
imp 16435 89
imp 4118 16436
imp 16437 89
imp 16438 89
all 16439
imp 16440 89
imp 16441 89
all 16442
imp 16443 89
imp 16444 89
all 16445
imp 16446 89
imp 16447 89
all 16448
imp 16449 89
imp 4116 16450
imp 16451 89
imp 16430 16452
imp 16453 89
imp 1106 16454
imp 417 16455
imp 1194 16456
imp 3050 16457
imp 3026 16458
all 16459
all 16460
all 16461
all 16462
= 4244 389
imp 16464 89
all 16465
imp 16466 89
imp 16467 1112
= 1114 1129
imp 16469 89
all 16470
imp 16471 89
= 1119 2205
imp 4278 1203
imp 16474 89
imp 16475 89
imp 16473 16476
imp 16477 89
imp 16478 89
all 16479
imp 16480 89
imp 16481 89
all 16482
imp 16483 89
imp 16484 89
all 16485
imp 16486 89
imp 16487 89
all 16488
imp 16489 89
imp 16472 16490
imp 16491 89
imp 16468 16492
imp 16493 89
imp 1106 16494
imp 417 16495
imp 1104 16496
imp 15300 16497
imp 15532 16498
all 16499
all 16500
all 16501
all 16502
all 16503
spec 1235 389 3841
spec 16504 127 16505
spec 16463 112 16506
spec 16429 248 16507
spec 16348 17 16508
spec 16293 1 16509
spec 16215 5 16510
= 16151 1
+ 389 248
= 1 16513
spec 15828 127 15829
refl 1696
law 16516
subst 16514 1696 16149 16515 16517
subst 16512 1696 389 3841 16518
mp 16150 16511 16519
mp 1080 16520 3841
mp 16050 16521 3841
mp 1104 16522 3841
* 5 17
* 16524 127
= 16525 1
* 59 112
= 1696 389
imp 1111 2377
imp 1157 3053
imp 16530 89
imp 16531 89
imp 1120 16532
imp 16533 89
imp 16534 89
all 16535
imp 16536 89
imp 16537 89
all 16538
imp 16539 89
imp 16540 89
all 16541
imp 16542 89
imp 16543 89
all 16544
imp 16545 89
imp 1118 16546
imp 16547 89
imp 16529 16548
imp 16549 89
imp 15443 1112
imp 3920 1200
imp 16552 89
imp 16553 89
imp 3050 16554
imp 16555 89
imp 16556 89
imp 15449 16557
imp 16558 89
imp 16559 89
all 16560
imp 16561 89
imp 16562 89
all 16563
imp 16564 89
imp 16565 89
all 16566
imp 16567 89
imp 16568 89
all 16569
imp 16570 89
imp 15448 16571
imp 16572 89
imp 16551 16573
imp 16574 89
= 16513 351
imp 309 13891
imp 16577 89
imp 16578 89
imp 266 16579
imp 16580 89
imp 16581 89
all 16582
imp 16583 89
imp 16584 89
all 16585
imp 16586 89
* 70 127
= 16588 112
imp 16587 16589
imp 1080 16590
imp 16176 16591
imp 16576 16592
imp 16575 16593
= 3829 312
imp 16595 89
all 16596
imp 16597 89
imp 16598 10892
= 2354 341
imp 16600 89
all 16601
imp 16602 89
= 2379 1166
imp 2452 10904
imp 16605 89
imp 16606 89
imp 15300 16607
imp 16608 89
imp 16609 89
imp 16604 16610
imp 16611 89
imp 16612 89
all 16613
imp 16614 89
imp 16615 89
all 16616
imp 16617 89
imp 16618 89
all 16619
imp 16620 89
imp 16621 89
all 16622
imp 16623 89
imp 16603 16624
imp 16625 89
imp 16599 16626
imp 16627 89
+ 351 389
= 16629 312
imp 16187 16253
imp 1548 16631
imp 16241 16632
imp 16630 16633
imp 16628 16634
all 16635
= 2184 341
imp 16637 89
all 16638
imp 16639 89
imp 16640 10933
= 11857 267
imp 16642 89
all 16643
imp 16644 89
= 16358 1129
imp 16397 10945
imp 16647 89
imp 16648 89
imp 2233 16649
imp 16650 89
imp 16651 89
imp 16646 16652
imp 16653 89
imp 16654 89
all 16655
imp 16656 89
imp 16657 89
all 16658
imp 16659 89
imp 16660 89
all 16661
imp 16662 89
imp 16663 89
all 16664
imp 16665 89
imp 16645 16666
imp 16667 89
imp 16641 16668
imp 16669 89
+ 312 351
= 16671 341
imp 16252 2533
imp 2257 16673
imp 15001 16674
imp 16672 16675
imp 16670 16676
all 16677
all 16678
= 8719 267
imp 16680 89
all 16681
imp 16682 89
imp 16683 8305
= 4112 1045
imp 16685 89
all 16686
imp 16687 89
= 4117 1158
imp 4129 8348
imp 16690 89
imp 16691 89
imp 16386 16692
imp 16693 89
imp 16694 89
imp 16689 16695
imp 16696 89
imp 16697 89
all 16698
imp 16699 89
imp 16700 89
all 16701
imp 16702 89
imp 16703 89
all 16704
imp 16705 89
imp 16706 89
all 16707
imp 16708 89
imp 16688 16709
imp 16710 89
imp 16684 16711
imp 16712 89
imp 417 2454
imp 1194 16714
imp 1157 16715
imp 1120 16716
imp 16713 16717
all 16718
all 16719
all 16720
= 3407 1045
imp 16722 89
all 16723
imp 16724 89
imp 16725 1112
= 11916 1166
imp 16727 89
all 16728
imp 16729 89
+ 1158 112
= 16731 1121
= 350 8496
imp 16733 89
all 16734
imp 16735 89
+ 8501 127
= 17 16737
imp 16738 89
all 16739
imp 16740 89
imp 16741 89
imp 16736 16742
imp 16743 89
imp 16744 89
imp 16362 16745
imp 16746 89
imp 16747 89
imp 266 16748
imp 16749 89
imp 16750 89
all 16751
imp 16752 89
imp 16753 89
all 16754
imp 16755 89
imp 16756 1200
imp 16757 89
imp 16758 89
imp 3444 16759
imp 16760 89
imp 16761 89
imp 16732 16762
imp 16763 89
imp 16764 89
all 16765
imp 16766 89
imp 16767 89
all 16768
imp 16769 89
imp 16770 89
all 16771
imp 16772 89
imp 16773 89
all 16774
imp 16775 89
imp 16730 16776
imp 16777 89
imp 16726 16778
imp 16779 89
imp 3920 1453
imp 3050 16781
imp 15449 16782
imp 16780 16783
all 16784
all 16785
all 16786
all 16787
imp 15300 1454
imp 15532 16789
imp 16494 16790
all 16791
all 16792
all 16793
all 16794
all 16795
spec 1463 389 3841
spec 16796 248 16797
spec 16788 112 16798
spec 16721 127 16799
spec 16679 17 16800
spec 16636 5 16801
spec 16594 1 16802
mp 16550 16803 3841
mp 16528 16804 3841
mp 1080 16805 3841
mp 1104 16806 3841
mp 16050 16807 3841
* 5 112
* 1 16809
* 69 127
= 1 16811
= 16811 1
* 16524 1
* 5 70
= 16814 16815
spec 86 1 3841
spec 85 5 16817
spec 16816 112 16818
= 16811 13704
* 1 17
= 70 16821
spec 66 5 3841
spec 16822 1 16823
refl 16527
law 16825
subst 16820 59 64 16824 16826
subst 16813 16147 16810 16819 16827
subst 16812 16527 16810 16828 16826
subst 16526 16810 16527 16829 16819
subst 16526 16527 17 16808 16830
mp 16148 16523 16831
mp 16146 3841 16832
intro 16833
gen 16834
mp 16052 16053 16835
intro 16836
dne 16837
mp 16115 3841 16838
intro 16839
gen 16840
mp 16052 16053 16841
intro 16842
dne 16843
mp 16084 3841 16844
intro 16845
gen 16846
mp 16052 16053 16847
intro 16848
dne 16849
intro 16850
intro 16851
gen 16852
gen 16853
gen 16854
gen 16855
mp 3588 16039 16856
intro 16857
imp 1775 89
= 311 5
imp 16860 89
all 16861
imp 16862 89
imp 16863 89
imp 16864 15981
spec 1326 112 3841
spec 16865 17 16866
mp 16859 16867 3841
* 349 17
* 5 387
= 16869 16870
imp 16587 89
all 16872
spec 1041 127 3841
* 17 349
= 14688 16875
* 112 310
= 14689 16877
imp 417 89
all 16879
spec 1041 17 3841
* 352 248
* 127 390
= 16882 16883
= 69 193
imp 16885 89
all 16886
= 59 0
imp 16888 89
spec 198 59 3841
= 0 59
= 0 1
imp 16892 89
imp 483 16893
spec 189 0 3841
spec 16894 59 16895
= 470 148
imp 16897 89
all 16898
imp 16899 89
imp 483 16900
imp 726 16901
spec 490 5 3841
spec 16902 1 16903
imp 16252 483
spec 1736 389 3841
spec 16905 5 16906
mp 1830 16907 3841
mp 479 16904 16908
imp 16050 483
spec 1736 112 3841
spec 16910 1 16911
mp 417 16912 3841
mp 483 16909 16913
mp 487 16896 16914
= 1 69
refl 59
law 16917
subst 16916 59 0 3841 16918
mp 16891 16915 16919
intro 16920
mp 16889 16890 16921
* 313 389
* 248 352
= 16923 16924
* 16923 193
* 16924 193
= 16926 16927
* 1053 351
* 16929 193
* 389 313
* 16931 193
= 16930 16932
= 16929 16931
imp 16933 16934
* 1521 312
* 16936 193
= 16937 221
= 16936 5
imp 16938 16939
all 16940
spec 229 16923 3841
spec 16941 16924 16942
spec 16935 1 16943
* 16929 1
* 16931 1
= 16945 16946
* 16929 586
= 16948 1
* 69 389
* 313 16950
* 16924 69
* 586 351
* 1053 16953
= 16954 1
* 313 112
* 1053 127
= 16957 1
* 352 17
* 16959 5
* 16960 248
* 16956 17
* 16962 389
= 16963 1
* 17 248
* 5 16965
* 248 351
* 17 16967
* 5 16968
+ 16966 16969
* 16931 586
= 1 16971
= 16971 1
+ 248 16967
* 16974 16524
+ 389 11653
* 17 112
* 16976 16977
= 16978 1
* 248 16524
* 16967 16524
+ 16980 16981
* 389 16977
* 11653 16977
+ 16983 16984
= 16985 1
+ 16966 16981
* 112 389
* 17 16988
+ 16989 16984
+ 16989 1
= 16990 16991
= 16984 1
* 5 11709
* 248 16994
* 17 11711
* 389 16996
= 16997 1
* 248 11709
* 5 16999
* 389 11711
* 17 17001
= 17002 70
= 17001 1
* 16965 351
* 16988 1
* 112 7775
= 17006 17007
spec 11724 248 11725
spec 17008 351 17009
* 248 17
* 17011 351
* 389 112
* 17013 312
= 17014 11668
spec 7934 17 7935
refl 17012
law 17017
subst 17015 17011 16965 17016 17018
= 1 17014
* 17013 1
* 389 492
= 17021 17022
spec 7756 17 7757
spec 17023 351 17024
subst 17020 17012 16999 17025 17018
subst 17004 17012 17005 17019 17026
subst 17004 17005 16968 17010 17027
refl 17000
law 17029
subst 17003 16999 16968 17028 17030
* 2053 11709
* 11714 1
* 17 7775
= 17033 17034
* 148 1
* 112 59
= 17036 17037
all 17038
spec 86 5 3841
spec 17039 248 17040
spec 17035 11709 17041
* 15912 11709
* 11728 11711
* 1 11711
= 17044 17045
spec 7934 5 7935
refl 17043
law 17048
subst 17046 15912 2053 17047 17049
= 1 17044
* 11728 1
* 389 70
= 17052 17053
spec 7756 5 7757
spec 17054 11709 17055
subst 17051 17043 16995 17056 17049
subst 16998 17043 17032 17050 17057
subst 16998 17032 17000 17042 17058
subst 16998 17000 16969 17031 17059
* 351 16524
* 248 17061
* 312 16977
* 389 17063
= 17064 7775
= 17063 1
* 5 11748
* 17 11750
= 17068 70
refl 17067
law 17070
subst 17069 11748 11709 11753 17071
* 2084 17
* 17 312
* 17074 1
* 17 11052
= 17075 17076
spec 17039 351 17040
spec 17077 17 17078
* 7752 17
* 312 17
* 17081 112
= 17082 3782
spec 11669 5 11670
refl 17080
law 17085
subst 17083 7752 2084 17084 17086
= 1 17082
* 17081 1
* 312 70
= 17089 17090
spec 11632 5 11633
spec 17091 17 17092
subst 17088 17080 17061 17093 17086
subst 17066 17080 17073 17087 17094
subst 17066 17073 17067 17079 17095
subst 17066 17067 16994 17072 17096
refl 17062
law 17098
subst 17065 17061 16994 17097 17099
* 11653 1
* 389 11052
= 17101 17102
spec 7756 351 7757
spec 17103 16524 17104
subst 16993 17062 16995 17100 17105
subst 16993 16995 16969 17060 17106
refl 16987
law 17108
subst 16992 16981 16969 17107 17109
+ 1 16984
= 16985 17111
= 16983 1
* 5 17011
* 17 17013
= 17115 70
refl 17114
law 17117
subst 17116 17011 16965 17016 17118
* 2053 17
spec 17035 17 17041
* 15912 17
* 11728 112
= 17123 3782
refl 17122
law 17125
subst 17124 15912 2053 17047 17126
= 1 17123
spec 17054 17 17055
subst 17128 17122 16980 17129 17126
subst 17113 17122 17120 17127 17130
subst 17113 17120 17114 17121 17131
subst 17113 17114 16966 17119 17132
refl 16982
law 17134
subst 17112 16980 16966 17133 17135
subst 16986 16987 16970 17110 17136
* 16976 1
+ 7775 17101
= 17138 17139
spec 8157 16967 8158
spec 17140 16524 17141
subst 16979 16982 16970 17137 17142
* 16974 69
* 16976 586
= 17145 17138
= 492 3782
spec 66 17 3841
spec 17147 5 17148
refl 17144
law 17150
subst 17146 69 16524 17149 17151
* 1 586
= 16971 17153
= 16931 1
+ 51 351
* 248 17156
+ 51 312
* 389 17158
= 17159 1
+ 10767 16967
+ 10769 11653
+ 1 11653
= 17162 17163
refl 17161
law 17165
subst 17164 10767 248 10773 17166
spec 10779 351 10785
subst 17160 17161 16974 17167 17168
= 16931 7775
= 313 1
+ 351 51
+ 1 312
= 2354 17173
spec 15 351 3841
spec 17174 51 17175
= 1 3626
= 3626 1
+ 351 0
s 17179
+ 312 0
s 17181
= 17182 193
add0 351
law 17184
refl 17180
law 17186
subst 17183 17179 351 17185 17187
addS 351 0
law 17189
subst 17178 17180 352 17188 17190
refl 17172
law 17192
subst 17177 17172 352 17191 17193
subst 17171 17172 17156 17176 17194
refl 16924
law 17196
subst 17170 352 17156 17195 17197
subst 17155 17157 16974 17169 17198
refl 16952
law 17200
subst 17154 16924 16974 17199 17201
subst 16973 17144 16975 17152 17202
subst 16973 16975 16970 17143 17203
subst 16972 16952 16970 17204 17201
+ 16524 16994
* 17206 248
+ 16977 16996
* 17208 389
= 17209 1
* 16524 248
* 16994 248
+ 17211 17212
* 16977 389
* 16996 389
+ 17214 17215
= 17216 1
+ 16966 17212
+ 16989 17215
= 17219 16991
= 17215 1
* 11709 248
* 5 17222
* 11711 389
* 17 17224
= 17225 70
= 17224 1
* 351 248
* 17 17228
* 112 11683
= 17230 492
spec 11669 248 11670
refl 17229
law 17233
subst 17231 17228 16967 17232 17234
* 11711 1
* 112 11052
= 17236 17237
spec 11724 351 11725
spec 17238 248 17239
subst 17227 17229 16968 17235 17240
refl 17223
law 17242
subst 17226 17222 16968 17241 17243
* 16996 1
* 17 17236
= 17245 17246
spec 17039 11709 17040
spec 17247 248 17248
subst 17221 17223 16969 17244 17249
refl 17218
law 17251
subst 17220 17212 16969 17250 17252
+ 1 17215
= 17216 17254
* 16977 1
* 17 492
= 17256 17257
spec 17039 17 17040
spec 17258 248 17259
refl 17213
law 17261
subst 17255 17211 16966 17260 17262
subst 17217 17218 16970 17253 17263
* 17208 1
+ 17256 17245
= 17265 17266
* 112 127
+ 17268 5
* 17269 1
* 17268 1
+ 17271 59
= 17270 17272
all 17273
spec 80 16524 3841
spec 17274 16994 17275
spec 17267 248 17276
subst 17210 17213 16970 17264 17277
= 16963 7856
= 16962 1
+ 17 11709
* 17281 5
+ 112 11711
* 17283 17
= 17284 1
* 11709 5
+ 69 17286
* 11711 17
+ 586 17288
= 17289 1
+ 16524 17286
+ 16977 17288
+ 16977 1
= 17292 17293
= 17288 1
* 17 2084
* 112 17074
= 17297 1
* 16524 351
spec 17258 351 17259
* 69 351
* 586 312
= 17302 11668
refl 17301
law 17304
subst 17303 69 16524 17149 17305
= 1 17302
* 112 70
= 3502 17308
spec 11724 5 11725
spec 17309 351 17310
subst 17307 17301 17296 17311 17305
subst 17298 17301 17299 17306 17312
subst 17298 17299 16994 17300 17313
* 17 7752
* 112 17081
= 17316 492
refl 17315
law 17318
subst 17317 7752 2084 17084 17319
spec 17238 5 17239
subst 17295 17315 17296 17320 17321
subst 17295 17296 16994 17314 17322
refl 17291
law 17324
subst 17294 17286 16994 17323 17325
+ 1 17288
= 17289 17327
refl 17287
law 17329
subst 17328 69 16524 17149 17330
subst 17290 17291 17206 17326 17331
* 17283 1
+ 492 17236
= 17333 17334
* 14694 1
+ 15908 59
= 17336 17337
all 17338
spec 80 17 3841
spec 17339 11709 17340
spec 17335 5 17341
subst 17285 17287 17206 17332 17342
= 16962 16821
= 16956 1
* 17156 17
* 17158 112
= 17347 1
+ 14168 11748
+ 14565 11750
= 17350 1
+ 17 11748
+ 112 11750
= 17353 113
refl 17352
law 17355
subst 17354 11748 11709 11753 17356
+ 1 11750
= 17350 17358
spec 56 17 3841
refl 17349
law 17361
subst 17359 14168 17 17360 17362
subst 17351 17352 17281 17357 17363
* 17158 1
+ 55 11052
= 17365 17366
spec 7976 351 7977
spec 17367 17 17368
subst 17348 17349 17281 17364 17369
= 16956 3782
refl 16959
law 17372
subst 17371 352 17156 17195 17373
subst 17345 17346 17281 17370 17374
refl 16960
law 17376
subst 17344 16959 17281 17375 17377
subst 17280 17282 17206 17343 17378
refl 16961
law 17380
subst 17279 16960 17206 17379 17381
subst 16964 17207 16970 17278 17382
subst 16964 16970 16952 17205 17383
= 1 16963
* 1521 248
s 17386
+ 17387 1
= 17388 1599
imp 17389 89
all 17390
imp 17391 89
+ 1604 17386
= 17 17393
imp 17394 89
all 17395
imp 17396 89
imp 17397 89
imp 17392 17398
imp 17399 89
imp 17400 89
imp 1596 17401
imp 17402 89
imp 17403 89
imp 266 17404
imp 17405 89
imp 17406 89
all 17407
imp 17408 89
imp 17409 89
all 17410
imp 17411 89
* 1486 389
s 17413
+ 17414 1
= 17415 1670
imp 17416 89
all 17417
imp 17418 89
+ 1675 17413
= 17 17420
imp 17421 89
all 17422
imp 17423 89
imp 17424 89
imp 17419 17425
imp 17426 89
imp 17427 89
imp 1667 17428
imp 17429 89
imp 17430 89
imp 266 17431
imp 17432 89
imp 17433 89
all 17434
imp 17435 89
imp 17436 89
all 17437
imp 17438 89
+ 352 127
= 17440 313
= 3848 313
imp 17442 89
all 17443
imp 17444 89
imp 17445 10892
= 3016 1053
imp 17447 89
all 17448
imp 17449 89
+ 1486 112
= 17451 1167
= 350 15213
imp 17453 89
all 17454
imp 17455 89
+ 15218 127
= 17 17457
imp 17458 89
all 17459
imp 17460 89
imp 17461 89
imp 17456 17462
imp 17463 89
imp 17464 89
imp 15210 17465
imp 17466 89
imp 17467 89
imp 266 17468
imp 17469 89
imp 17470 89
all 17471
imp 17472 89
imp 17473 89
all 17474
imp 17475 89
imp 17476 10904
imp 17477 89
imp 17478 89
imp 3896 17479
imp 17480 89
imp 17481 89
imp 17452 17482
imp 17483 89
imp 17484 89
all 17485
imp 17486 89
imp 17487 89
all 17488
imp 17489 89
imp 17490 89
all 17491
imp 17492 89
imp 17493 89
all 17494
imp 17495 89
imp 17450 17496
imp 17497 89
imp 17446 17498
imp 17499 89
= 3947 1053
imp 17501 89
all 17502
imp 17503 89
imp 17504 10933
= 3829 1521
imp 17506 89
all 17507
imp 17508 89
+ 1167 112
= 17510 1130
= 350 3871
imp 17512 89
all 17513
imp 17514 89
+ 3876 127
= 17 17516
imp 17517 89
all 17518
imp 17519 89
imp 17520 89
imp 17515 17521
imp 17522 89
imp 17523 89
imp 3868 17524
imp 17525 89
imp 17526 89
imp 266 17527
imp 17528 89
imp 17529 89
all 17530
imp 17531 89
imp 17532 89
all 17533
imp 17534 89
imp 17535 10945
imp 17536 89
imp 17537 89
imp 3992 17538
imp 17539 89
imp 17540 89
imp 17511 17541
imp 17542 89
imp 17543 89
all 17544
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
imp 17509 17555
imp 17556 89
imp 17505 17557
imp 17558 89
+ 313 248
= 17560 1053
* 1167 351
s 17562
+ 17563 1
= 17564 14911
imp 17565 89
all 17566
imp 17567 89
+ 14916 17562
= 17 17569
imp 17570 89
all 17571
imp 17572 89
imp 17573 89
imp 17568 17574
imp 17575 89
imp 17576 89
imp 14908 17577
imp 17578 89
imp 17579 89
imp 266 17580
imp 17581 89
imp 17582 89
all 17583
imp 17584 89
imp 17585 89
all 17586
imp 17587 89
* 16956 1
* 17589 389
= 17590 16957
imp 16587 17591
imp 17439 17592
imp 17588 17593
imp 17561 17594
imp 17559 17595
+ 1668 1
= 17597 1521
imp 17598 89
all 17599
imp 17600 89
imp 17601 8305
= 2184 1486
imp 17603 89
all 17604
imp 17605 89
+ 1130 112
= 17607 2425
= 169 2504
imp 17609 89
all 17610
imp 17611 89
imp 17612 306
all 17613
all 17614
* 8373 5
s 17616
= 311 17617
imp 17618 89
all 17619
imp 17620 89
* 1 17617
+ 17622 248
= 17 17623
imp 17624 89
all 17625
imp 17626 89
imp 17627 89
imp 17621 17628
imp 17629 89
imp 17630 89
imp 17615 17631
imp 17632 89
imp 17633 89
imp 266 17634
imp 17635 89
imp 17636 89
all 17637
imp 17638 89
imp 17639 89
all 17640
imp 17641 89
= 350 3967
imp 17643 89
all 17644
imp 17645 89
+ 3972 127
= 17 17647
imp 17648 89
all 17649
imp 17650 89
imp 17651 89
imp 17646 17652
imp 17653 89
imp 17654 89
imp 3964 17655
imp 17656 89
imp 17657 89
imp 266 17658
imp 17659 89
imp 17660 89
all 17661
imp 17662 89
imp 17663 89
all 17664
imp 17665 89
imp 17666 8348
imp 17667 89
imp 17668 89
imp 17642 17669
imp 17670 89
imp 17671 89
imp 17608 17672
imp 17673 89
imp 17674 89
all 17675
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
imp 17606 17686
imp 17687 89
imp 17602 17688
imp 17689 89
+ 1053 389
= 17691 1521
* 1130 312
s 17693
+ 17694 1
= 17695 15077
imp 17696 89
all 17697
imp 17698 89
+ 15082 17693
= 17 17700
imp 17701 89
all 17702
imp 17703 89
imp 17704 89
imp 17699 17705
imp 17706 89
imp 17707 89
imp 15074 17708
imp 17709 89
imp 17710 89
imp 266 17711
imp 17712 89
imp 17713 89
all 17714
imp 17715 89
imp 17716 89
all 17717
imp 17718 89
= 350 14911
imp 17720 89
all 17721
imp 17722 89
+ 14916 127
= 17 17724
imp 17725 89
all 17726
imp 17727 89
imp 17728 89
imp 17723 17729
imp 17730 89
imp 17731 89
imp 14908 17732
imp 17733 89
imp 17734 89
imp 266 17735
imp 17736 89
imp 17737 89
all 17738
imp 17739 89
imp 17740 89
all 17741
imp 17742 89
= 2453 17386
imp 16187 17744
imp 17743 17745
imp 17719 17746
imp 17692 17747
imp 17690 17748
all 17749
+ 14909 1
= 17751 1486
imp 17752 89
all 17753
imp 17754 89
imp 17755 8379
= 8719 1167
imp 17757 89
all 17758
imp 17759 89
+ 2425 112
= 17761 2371
= 169 2815
imp 17763 89
all 17764
imp 17765 89
imp 17766 306
all 17767
all 17768
= 311 6569
imp 17770 89
all 17771
imp 17772 89
+ 6574 248
= 17 17774
imp 17775 89
all 17776
imp 17777 89
imp 17778 89
imp 17773 17779
imp 17780 89
imp 17781 89
imp 17769 17782
imp 17783 89
imp 17784 89
imp 266 17785
imp 17786 89
imp 17787 89
all 17788
imp 17789 89
imp 17790 89
all 17791
imp 17792 89
= 350 17617
imp 17794 89
all 17795
imp 17796 89
+ 17622 127
= 17 17798
imp 17799 89
all 17800
imp 17801 89
imp 17802 89
imp 17797 17803
imp 17804 89
imp 17805 89
imp 17615 17806
imp 17807 89
imp 17808 89
imp 266 17809
imp 17810 89
imp 17811 89
all 17812
imp 17813 89
imp 17814 89
all 17815
imp 17816 89
imp 17817 8447
imp 17818 89
imp 17819 89
imp 17793 17820
imp 17821 89
imp 17822 89
imp 17762 17823
imp 17824 89
imp 17825 89
all 17826
imp 17827 89
imp 17828 89
all 17829
imp 17830 89
imp 17831 89
all 17832
imp 17833 89
imp 17834 89
all 17835
imp 17836 89
imp 17760 17837
imp 17838 89
imp 17756 17839
imp 17840 89
+ 1521 351
= 17842 1486
= 350 15077
imp 17844 89
all 17845
imp 17846 89
+ 15082 127
= 17 17848
imp 17849 89
all 17850
imp 17851 89
imp 17852 89
imp 17847 17853
imp 17854 89
imp 17855 89
imp 15074 17856
imp 17857 89
imp 17858 89
imp 266 17859
imp 17860 89
imp 17861 89
all 17862
imp 17863 89
imp 17864 89
all 17865
imp 17866 89
imp 16252 1196
imp 17867 17868
imp 15238 17869
imp 17843 17870
imp 17841 17871
all 17872
all 17873
+ 15075 1
= 17875 1167
imp 17876 89
all 17877
imp 17878 89
imp 17879 8647
= 3407 1130
imp 17881 89
all 17882
imp 17883 89
+ 2371 112
= 17885 2206
= 169 2390
imp 17887 89
all 17888
imp 17889 89
imp 17890 306
all 17891
all 17892
= 311 6607
imp 17894 89
all 17895
imp 17896 89
+ 6612 248
= 17 17898
imp 17899 89
all 17900
imp 17901 89
imp 17902 89
imp 17897 17903
imp 17904 89
imp 17905 89
imp 17893 17906
imp 17907 89
imp 17908 89
imp 266 17909
imp 17910 89
imp 17911 89
all 17912
imp 17913 89
imp 17914 89
all 17915
imp 17916 89
= 350 6569
imp 17918 89
all 17919
imp 17920 89
+ 6574 127
= 17 17922
imp 17923 89
all 17924
imp 17925 89
imp 17926 89
imp 17921 17927
imp 17928 89
imp 17929 89
imp 17769 17930
imp 17931 89
imp 17932 89
imp 266 17933
imp 17934 89
imp 17935 89
all 17936
imp 17937 89
imp 17938 89
all 17939
imp 17940 89
imp 17941 8694
imp 17942 89
imp 17943 89
imp 17917 17944
imp 17945 89
imp 17946 89
imp 17886 17947
imp 17948 89
imp 17949 89
all 17950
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
imp 17884 17961
imp 17962 89
imp 17880 17963
imp 17964 89
imp 417 10900
imp 17476 17966
imp 3896 17967
imp 17452 17968
imp 17965 17969
all 17970
all 17971
all 17972
+ 15211 1
= 17974 1130
imp 17975 89
all 17976
imp 17977 89
imp 17978 1112
= 4244 2425
imp 17980 89
all 17981
imp 17982 89
+ 2206 112
= 17984 3861
= 169 2746
imp 17986 89
all 17987
imp 17988 89
imp 17989 306
all 17990
all 17991
= 311 6665
imp 17993 89
all 17994
imp 17995 89
+ 6670 248
= 17 17997
imp 17998 89
all 17999
imp 18000 89
imp 18001 89
imp 17996 18002
imp 18003 89
imp 18004 89
imp 17992 18005
imp 18006 89
imp 18007 89
imp 266 18008
imp 18009 89
imp 18010 89
all 18011
imp 18012 89
imp 18013 89
all 18014
imp 18015 89
= 350 6607
imp 18017 89
all 18018
imp 18019 89
+ 6612 127
= 17 18021
imp 18022 89
all 18023
imp 18024 89
imp 18025 89
imp 18020 18026
imp 18027 89
imp 18028 89
imp 17893 18029
imp 18030 89
imp 18031 89
imp 266 18032
imp 18033 89
imp 18034 89
all 18035
imp 18036 89
imp 18037 89
all 18038
imp 18039 89
imp 18040 1200
imp 18041 89
imp 18042 89
imp 18016 18043
imp 18044 89
imp 18045 89
imp 17985 18046
imp 18047 89
imp 18048 89
all 18049
imp 18050 89
imp 18051 89
all 18052
imp 18053 89
imp 18054 89
all 18055
imp 18056 89
imp 18057 89
all 18058
imp 18059 89
imp 17983 18060
imp 18061 89
imp 17979 18062
imp 18063 89
imp 17535 1453
imp 3992 18065
imp 17511 18066
imp 18064 18067
all 18068
all 18069
all 18070
all 18071
+ 3869 1
= 18073 389
imp 18074 89
all 18075
imp 18076 89
imp 18077 1112
= 1114 2371
imp 18079 89
all 18080
imp 18081 89
= 1119 3131
= 169 5564
imp 18084 89
all 18085
imp 18086 89
imp 18087 306
all 18088
all 18089
= 311 6889
imp 18091 89
all 18092
imp 18093 89
+ 6894 248
= 17 18095
imp 18096 89
all 18097
imp 18098 89
imp 18099 89
imp 18094 18100
imp 18101 89
imp 18102 89
imp 18090 18103
imp 18104 89
imp 18105 89
imp 266 18106
imp 18107 89
imp 18108 89
all 18109
imp 18110 89
imp 18111 89
all 18112
imp 18113 89
imp 18114 1203
imp 18115 89
imp 18116 89
imp 18083 18117
imp 18118 89
imp 18119 89
all 18120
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
imp 18082 18131
imp 18132 89
imp 18078 18133
imp 18134 89
= 1043 2425
imp 17642 1454
imp 18136 18137
imp 18135 18138
all 18139
all 18140
all 18141
all 18142
all 18143
spec 1463 313 3841
spec 18144 352 18145
spec 18072 248 18146
spec 17973 127 18147
spec 17874 16956 18148
spec 17750 16959 18149
spec 17596 5 18150
mp 17500 18151 3841
= 17560 1
s 2359
+ 312 248
s 18155
= 18156 193
refl 18154
law 18158
subst 18157 2359 312 3841 18159
+ 127 351
+ 51 18161
= 1 18156
= 18156 1
+ 18161 51
+ 248 312
+ 18166 51
= 18167 1
+ 127 17156
spec 14846 351 14852
+ 127 17172
+ 248 3626
= 18172 2190
refl 18171
law 18174
subst 18173 17172 17156 17176 18175
+ 18166 1
+ 248 2354
= 18177 18178
+ 15438 1
= 18180 14847
all 18181
spec 23 127 3841
spec 18182 351 18183
spec 18179 51 18184
subst 18168 18171 18169 18176 18185
subst 18168 18169 18162 18170 18186
s 18161
= 1 18167
+ 18161 0
s 18190
+ 18166 0
s 18192
= 18193 193
add0 18161
law 18195
refl 18191
law 18197
subst 18194 18190 18161 18196 18198
addS 18161 0
law 18200
subst 18168 18191 18188 18199 18201
refl 18165
law 18203
subst 18189 18165 18188 18202 18204
spec 17174 127 17175
subst 18157 2359 18161 18206 18159
subst 18164 18188 18165 18205 18207
subst 18164 18165 18162 18187 18208
subst 18163 18154 18162 18209 18159
+ 17156 127
+ 17158 248
= 18212 1
+ 51 2359
+ 51 18155
= 18215 470
refl 18214
law 18217
subst 18216 2359 18161 18206 18218
+ 17158 1
+ 51 2354
= 18220 18221
+ 7972 1
= 18223 14805
all 18224
spec 23 51 3841
spec 18225 351 18226
spec 18222 127 18227
subst 18213 18214 18162 18219 18228
= 17560 14813
refl 17440
law 18231
subst 18230 352 17156 17195 18232
subst 18153 18211 18162 18229 18233
subst 18153 18162 18154 18210 18234
subst 18153 18154 313 18160 18235
mp 17441 18152 18236
imp 11823 89
imp 1485 18238
imp 18239 89
imp 18240 89
imp 266 18241
imp 18242 89
imp 18243 89
all 18244
imp 18245 89
imp 18246 89
all 18247
imp 18248 89
imp 1165 4185
imp 18250 89
imp 18251 89
imp 266 18252
imp 18253 89
imp 18254 89
all 18255
imp 18256 89
imp 18257 89
all 18258
imp 18259 89
* 1167 112
s 18261
+ 18262 1
= 18263 14911
imp 18264 89
all 18265
imp 18266 89
+ 14916 18261
= 17 18268
imp 18269 89
all 18270
imp 18271 89
imp 18272 89
imp 18267 18273
imp 18274 89
imp 18275 89
imp 14908 18276
imp 18277 89
imp 18278 89
imp 266 18279
imp 18280 89
imp 18281 89
all 18282
imp 18283 89
imp 18284 89
all 18285
imp 18286 89
imp 18260 18287
spec 1037 312 3841
spec 18288 112 18289
mp 18249 18290 3841
mp 17439 18237 18291
* 1486 112
s 18293
+ 18294 1
= 18295 1670
imp 18296 89
all 18297
imp 18298 89
+ 1675 18293
= 17 18300
imp 18301 89
all 18302
imp 18303 89
imp 18304 89
imp 18299 18305
imp 18306 89
imp 18307 89
imp 1667 18308
imp 18309 89
imp 18310 89
imp 266 18311
imp 18312 89
imp 18313 89
all 18314
imp 18315 89
imp 18316 89
all 18317
imp 18318 89
imp 16307 18319
spec 1037 351 3841
spec 18320 17 18321
mp 1806 18322 3841
mp 17412 18292 18323
mp 379 18324 3841
subst 17385 16961 16956 18325 17381
subst 16958 16961 16952 17384 18326
* 1053 1
= 16954 18328
= 2359 312
imp 16598 10933
imp 15300 16320
imp 18332 89
imp 18333 89
imp 16604 18334
imp 18335 89
imp 18336 89
all 18337
imp 18338 89
imp 18339 89
all 18340
imp 18341 89
imp 18342 89
all 18343
imp 18344 89
imp 18345 89
all 18346
imp 18347 89
imp 16603 18348
imp 18349 89
imp 18331 18350
imp 18351 89
imp 16640 8305
imp 2233 16400
imp 18354 89
imp 18355 89
imp 16646 18356
imp 18357 89
imp 18358 89
all 18359
imp 18360 89
imp 18361 89
all 18362
imp 18363 89
imp 18364 89
all 18365
imp 18366 89
imp 18367 89
all 18368
imp 18369 89
imp 16645 18370
imp 18371 89
imp 18353 18372
imp 18373 89
= 18155 341
imp 11877 89
imp 1165 18376
imp 18377 89
imp 18378 89
imp 266 18379
imp 18380 89
imp 18381 89
all 18382
imp 18383 89
imp 18384 89
all 18385
imp 18386 89
* 492 351
= 18388 127
imp 16587 18389
imp 18249 18390
imp 18387 18391
imp 18375 18392
imp 18374 18393
imp 16683 8379
imp 4129 8447
imp 18396 89
imp 18397 89
imp 16386 18398
imp 18399 89
imp 18400 89
imp 16689 18401
imp 18402 89
imp 18403 89
all 18404
imp 18405 89
imp 18406 89
all 18407
imp 18408 89
imp 18409 89
all 18410
imp 18411 89
imp 18412 89
all 18413
imp 18414 89
imp 16688 18415
imp 18416 89
imp 18395 18417
imp 18418 89
+ 341 389
= 18420 267
= 3016 1132
imp 18422 89
all 18423
imp 18424 89
+ 1137 312
= 17 18426
imp 18427 89
all 18428
imp 18429 89
imp 18430 89
imp 18425 18431
imp 18432 89
imp 18433 89
imp 1128 18434
imp 18435 89
imp 18436 89
imp 266 18437
imp 18438 89
imp 18439 89
all 18440
imp 18441 89
imp 18442 89
all 18443
imp 18444 89
= 1195 248
imp 16187 18446
imp 1194 18447
imp 18445 18448
imp 18421 18449
imp 18419 18450
all 18451
imp 16725 8647
imp 16756 8694
imp 18454 89
imp 18455 89
imp 3444 18456
imp 18457 89
imp 18458 89
imp 16732 18459
imp 18460 89
imp 18461 89
all 18462
imp 18463 89
imp 18464 89
all 18465
imp 18466 89
imp 18467 89
all 18468
imp 18469 89
imp 18470 89
all 18471
imp 18472 89
imp 16730 18473
imp 18474 89
imp 18453 18475
imp 18476 89
+ 267 351
= 18478 1045
imp 16252 10900
imp 3920 18480
imp 3050 18481
imp 18479 18482
imp 18477 18483
all 18484
all 18485
= 4244 1166
imp 18487 89
all 18488
imp 18489 89
imp 18490 8853
+ 1166 1
= 18492 1129
imp 18493 89
all 18494
imp 18495 89
+ 1121 112
= 18497 2205
imp 3420 3293
imp 18499 89
imp 18500 89
imp 266 18501
imp 18502 89
imp 18503 89
all 18504
imp 18505 89
imp 18506 89
all 18507
imp 18508 89
imp 18509 8925
imp 18510 89
imp 18511 89
imp 4278 18512
imp 18513 89
imp 18514 89
imp 18498 18515
imp 18516 89
imp 18517 89
all 18518
imp 18519 89
imp 18520 89
all 18521
imp 18522 89
imp 18523 89
all 18524
imp 18525 89
imp 18526 89
all 18527
imp 18528 89
imp 18496 18529
imp 18530 89
imp 18491 18531
imp 18532 89
imp 417 10941
imp 2452 18534
imp 15300 18535
imp 16604 18536
imp 18533 18537
all 18538
all 18539
all 18540
= 4354 1129
imp 18542 89
all 18543
imp 18544 89
imp 18545 1112
= 2489 1158
imp 18547 89
all 18548
imp 18549 89
= 2494 2562
imp 2531 1200
imp 18552 89
imp 18553 89
imp 4388 18554
imp 18555 89
imp 18556 89
imp 18551 18557
imp 18558 89
imp 18559 89
all 18560
imp 18561 89
imp 18562 89
all 18563
imp 18564 89
imp 18565 89
all 18566
imp 18567 89
imp 18568 89
all 18569
imp 18570 89
imp 18550 18571
imp 18572 89
imp 18546 18573
imp 18574 89
imp 16397 1453
imp 2233 18576
imp 16646 18577
imp 18575 18578
all 18579
all 18580
all 18581
all 18582
= 2372 389
imp 18584 89
all 18585
imp 18586 89
imp 18587 1112
= 1114 1121
imp 18589 89
all 18590
imp 18591 89
= 1119 2197
imp 2417 1203
imp 18594 89
imp 18595 89
imp 18593 18596
imp 18597 89
imp 18598 89
all 18599
imp 18600 89
imp 18601 89
all 18602
imp 18603 89
imp 18604 89
all 18605
imp 18606 89
imp 18607 89
all 18608
imp 18609 89
imp 18592 18610
imp 18611 89
imp 18588 18612
imp 18613 89
= 1043 1158
imp 16386 1454
imp 18615 18616
imp 18614 18617
all 18618
all 18619
all 18620
all 18621
all 18622
spec 1463 312 3841
spec 18623 351 18624
spec 18583 389 18625
spec 18541 127 18626
spec 18486 112 18627
spec 18452 17 18628
spec 18394 5 18629
mp 18352 18630 3841
mp 18330 18631 3841
mp 18249 18632 3841
mp 1806 18633 3841
mp 379 18634 3841
refl 16951
law 18636
subst 18329 16950 112 18635 18637
subst 16955 16956 16952 18327 18638
* 5 11714
* 17 11653
* 5 18641
+ 18640 18642
= 1 16954
* 17158 18640
+ 51 341
* 17 11716
* 18646 18647
= 18648 1
* 51 18640
* 312 18640
+ 18650 18651
* 51 18647
* 341 18647
+ 18653 18654
= 18655 1
+ 18640 18651
+ 18647 18654
+ 18647 1
= 18658 18659
= 18654 1
* 312 11714
* 5 18662
* 341 11716
* 17 18664
= 18665 70
= 18664 1
* 17 11683
* 112 11685
= 18669 492
refl 18668
law 18671
subst 18670 11683 11653 11690 18672
* 17074 389
* 112 341
* 18675 1
* 112 11625
= 18676 18677
spec 11724 312 11725
spec 18678 389 18679
* 17081 389
* 341 112
* 18682 351
= 18683 10753
spec 11688 17 11689
refl 18681
law 18686
subst 18684 17081 17074 18685 18687
= 1 18683
* 18682 1
* 341 492
= 18690 18691
* 267 5
* 18693 1
* 267 59
= 18694 18695
all 18696
spec 86 312 3841
spec 18697 17 18698
spec 18692 389 18699
subst 18689 18681 18662 18700 18687
subst 18667 18681 18674 18688 18701
subst 18667 18674 18668 18680 18702
subst 18667 18668 18641 18673 18703
refl 18663
law 18705
subst 18666 18662 18641 18704 18706
* 3752 11714
* 17 341
* 18709 1
* 17 11625
= 18710 18711
spec 17039 312 17040
spec 18712 11714 18713
* 11642 11714
* 341 17
* 18716 11716
* 1 11716
= 18717 18718
spec 11688 5 11689
refl 18715
law 18721
subst 18719 11642 3752 18720 18722
= 1 18717
* 18716 1
* 341 70
= 18725 18726
spec 18697 5 18698
spec 18727 11714 18728
subst 18724 18715 18651 18729 18722
subst 18661 18715 18708 18723 18730
subst 18661 18708 18663 18714 18731
subst 18661 18663 18642 18707 18732
refl 18657
law 18734
subst 18660 18651 18642 18733 18735
+ 1 18654
= 18655 18737
spec 56 18640 3841
refl 18652
law 18740
subst 18738 18650 18640 18739 18741
subst 18656 18657 18643 18736 18742
* 18646 1
+ 55 11625
= 18744 18745
spec 7976 312 7977
spec 18746 18640 18747
subst 18649 18652 18643 18743 18748
* 17158 16950
* 18646 16953
= 18751 18744
= 16953 1
* 16524 389
spec 17258 389 17259
= 16953 10753
refl 16950
law 18757
subst 18756 69 16524 17149 18758
subst 18753 18754 18640 18755 18759
refl 18750
law 18761
subst 18752 16950 18640 18760 18762
* 1 16953
= 16954 18764
= 1053 1
+ 1 341
= 11857 18767
spec 15 312 3841
spec 18768 51 18769
+ 341 51
= 1 18771
= 18771 1
+ 341 0
s 18774
= 18775 193
add0 312
law 18777
refl 17182
law 18779
subst 18776 17181 312 18778 18780
addS 312 0
law 18782
subst 18773 17182 313 18781 18783
refl 3626
law 18785
subst 18772 3626 313 18784 18786
subst 18766 3626 17158 18770 18787
subst 18765 313 17158 18788 18637
subst 16955 18750 18645 18763 18789
subst 16955 18645 18643 18749 18790
subst 18644 16951 18643 18791 18637
* 16976 16524
+ 351 11655
* 18794 16977
= 18795 1
* 389 16524
* 11653 16524
+ 18797 18798
* 351 16977
* 11655 16977
+ 18800 18801
= 18802 1
+ 18640 18798
+ 18647 18801
= 18805 18659
= 18801 1
* 5 17074
* 389 18808
* 17 18675
* 351 18810
= 18811 1
* 389 17074
* 5 18813
* 351 18675
* 17 18815
= 18816 70
= 18815 1
* 11714 312
spec 11719 312 11726
* 11728 312
* 11730 341
= 18822 11666
refl 18821
law 18824
subst 18823 11728 11714 11735 18825
= 1 18822
spec 11742 312 11743
subst 18827 18821 18813 18828 18825
subst 18818 18821 18819 18826 18829
subst 18818 18819 18641 18820 18830
refl 18814
law 18832
subst 18817 18813 18641 18831 18833
* 3708 17074
* 11709 1
* 17 8154
= 18836 18837
spec 17039 389 17040
spec 18838 17074 18839
* 7798 17074
* 11748 18675
* 1 18675
= 18842 18843
spec 11733 5 11734
refl 18841
law 18846
subst 18844 7798 3708 18845 18847
= 1 18842
* 11748 1
* 351 70
= 18850 18851
spec 11646 5 11647
spec 18852 17074 18853
subst 18849 18841 18809 18854 18847
subst 18812 18841 18835 18848 18855
subst 18812 18835 18814 18840 18856
subst 18812 18814 18642 18834 18857
* 312 16524
* 389 18859
* 341 16977
* 351 18861
= 18862 8154
= 18861 1
* 5 17081
* 17 18682
= 18866 70
refl 18865
law 18868
subst 18867 17081 17074 18685 18869
* 3752 17
spec 18712 17 18713
* 11642 17
* 18716 112
= 18874 3782
refl 18873
law 18876
subst 18875 11642 3752 18720 18877
= 1 18874
spec 18727 17 18728
subst 18879 18873 18859 18880 18877
subst 18864 18873 18871 18878 18881
subst 18864 18871 18865 18872 18882
subst 18864 18865 18808 18870 18883
refl 18860
law 18885
subst 18863 18859 18808 18884 18886
* 11655 1
* 351 11625
= 18888 18889
spec 11646 312 11647
spec 18890 16524 18891
subst 18807 18860 18809 18887 18892
subst 18807 18809 18642 18858 18893
refl 18804
law 18895
subst 18806 18798 18642 18894 18896
+ 1 18801
= 18802 18898
= 18800 1
* 5 11728
* 17 11730
= 18902 70
refl 18901
law 18904
subst 18903 11728 11714 11735 18905
* 3708 17
spec 18838 17 18839
* 7798 17
* 11748 112
= 18910 3782
refl 18909
law 18912
subst 18911 7798 3708 18845 18913
= 1 18910
spec 18852 17 18853
subst 18915 18909 18797 18916 18913
subst 18900 18909 18907 18914 18917
subst 18900 18907 18901 18908 18918
subst 18900 18901 18640 18906 18919
refl 18799
law 18921
subst 18899 18797 18640 18920 18922
subst 18803 18804 18643 18897 18923
* 18794 1
+ 8154 18888
= 18925 18926
+ 312 5
* 18928 1
+ 11052 59
= 18929 18930
all 18931
spec 80 389 3841
spec 18932 11653 18933
spec 18927 16524 18934
subst 18796 18799 18643 18924 18935
* 16976 69
* 18794 586
= 18938 18925
refl 18937
law 18940
subst 18939 69 16524 17149 18941
= 16948 17153
= 16929 1
* 17158 389
* 18646 351
= 18946 1
+ 8170 11683
* 51 351
+ 18949 11685
= 18950 1
+ 389 11683
+ 351 11685
= 18953 3854
refl 18952
law 18955
subst 18954 11683 11653 11690 18956
+ 1 11685
= 18950 18958
spec 56 389 3841
refl 18948
law 18961
subst 18959 8170 389 18960 18962
subst 18951 18952 16976 18957 18963
spec 18746 389 18747
subst 18947 18948 16976 18964 18965
= 16929 10753
refl 16923
law 18968
subst 18967 313 17158 18788 18969
subst 18944 18945 16976 18966 18970
* 16923 69
refl 18972
law 18973
subst 18943 16923 16976 18971 18974
subst 16949 18937 18793 18942 18975
subst 16949 18793 18643 18936 18976
subst 16949 18643 16951 18792 18977
subst 16949 16951 16952 18639 18978
subst 16947 69 193 3841 18979
mp 16928 16944 18980
mp 16925 3841 18981
intro 18982
gen 18983
mp 16887 16922 18984
intro 18985
dne 18986
mp 16884 3841 18987
intro 18988
gen 18989
mp 16880 16881 18990
intro 18991
dne 18992
mp 16878 3841 18993
intro 18994
gen 18995
mp 16873 16874 18996
intro 18997
dne 18998
mp 16876 3841 18999
intro 19000
gen 19001
mp 16873 16874 19002
intro 19003
dne 19004
mp 16871 3841 19005
intro 19006
gen 19007
mp 1779 16868 19008
intro 19009
dne 19010
mp 3544 3841 19011
intro 19012
= 799 16870
= 1 17
imp 1470 191
imp 1548 1628
imp 19017 89
imp 19018 89
imp 1513 19019
imp 19020 89
imp 19021 89
imp 1478 19022
imp 19023 89
imp 19024 89
all 19025
imp 19026 89
imp 19027 89
all 19028
imp 19029 89
imp 19030 89
all 19031
imp 19032 89
imp 19033 89
all 19034
imp 19035 89
imp 1476 19036
imp 19037 89
imp 19016 19038
imp 19039 89
imp 19040 191
imp 1470 19041
= 11811 17
imp 19043 89
all 19044
imp 19045 89
imp 19046 191
= 25 389
imp 19048 89
all 19049
imp 19050 89
= 1043 341
imp 15001 1745
imp 19053 89
imp 19054 89
imp 19052 19055
imp 19056 89
imp 19057 89
all 19058
imp 19059 89
imp 19060 89
all 19061
imp 19062 89
imp 19063 89
all 19064
imp 19065 89
imp 19066 89
all 19067
imp 19068 89
imp 19051 19069
imp 19070 89
imp 19047 19071
imp 19072 89
imp 19073 191
imp 19046 19074
all 19075
spec 1770 112 3841
spec 19076 17 19077
spec 19042 5 19078
mp 1775 19079 3841
mp 1854 19080 3841
refl 5
law 19082
subst 19015 5 0 19081 19083
* 349 0
* 1 387
= 19085 19086
imp 1658 191
imp 1695 1631
imp 19089 89
imp 19090 89
imp 1660 19091
imp 19092 89
imp 19093 89
all 19094
imp 19095 89
imp 19096 89
all 19097
imp 19098 89
imp 19099 89
all 19100
imp 19101 89
imp 19102 89
all 19103
imp 19104 89
imp 795 19105
imp 19106 89
imp 19088 19107
imp 19108 89
imp 19109 191
imp 1658 19110
= 14890 17
imp 19112 89
all 19113
imp 19114 89
imp 19115 191
= 25 390
imp 19117 89
all 19118
imp 19119 89
= 1043 1053
imp 14936 1745
imp 19122 89
imp 19123 89
imp 19121 19124
imp 19125 89
imp 19126 89
all 19127
imp 19128 89
imp 19129 89
all 19130
imp 19131 89
imp 19132 89
all 19133
imp 19134 89
imp 19135 89
all 19136
imp 19137 89
imp 19120 19138
imp 19139 89
imp 19116 19140
imp 19141 89
imp 19142 191
imp 19115 19143
all 19144
spec 1770 387 3841
spec 19145 168 19146
spec 19111 1 19147
= 1654 6
imp 19149 89
all 19150
imp 19151 89
imp 16863 19152
spec 175 387 3841
spec 19153 17 19154
mp 1775 19155 3841
mp 1987 19148 19156
mp 3541 19157 3841
subst 6565 1 0 19158 7683
= 19085 1
* 0 168
* 0 387
= 1 19162
= 19162 1
+ 51 17
* 0 19165
spec 49 19165 3841
= 19162 48
= 387 1
+ 17 51
+ 1 112
= 113 19171
spec 15 17 3841
spec 19172 51 19173
+ 112 51
= 1 19175
= 19175 1
+ 17 0
s 19178
+ 112 0
s 19180
= 19181 193
add0 17
law 19183
refl 19179
law 19185
subst 19182 19178 17 19184 19186
addS 17 0
law 19188
subst 19177 19179 168 19187 19189
refl 19170
law 19191
subst 19176 19170 168 19190 19192
subst 19169 19170 19165 19174 19193
refl 19161
law 19195
subst 19168 168 19165 19194 19196
subst 19164 19166 0 19167 19197
subst 19163 19161 0 19198 19196
+ 51 112
* 19200 0
mul0 19200
law 19202
* 1 0
= 19085 19204
= 349 1
= 128 14792
spec 15 112 3841
spec 19207 51 19208
= 1 3686
= 3686 1
= 15989 193
add0 112
law 19213
refl 19181
law 19215
subst 19212 19180 112 19214 19216
addS 112 0
law 19218
subst 19211 19181 387 19217 19219
refl 19175
law 19221
subst 19210 19175 387 19220 19222
subst 19206 19175 19200 19209 19223
* 387 0
refl 19225
law 19226
subst 19205 387 19200 19224 19227
subst 19160 19201 0 19203 19228
subst 19160 0 19161 19199 19229
subst 19087 0 1 19159 19230
subst 19014 0 5 19084 19231
mp 3544 3841 19232
intro 19233
mp 16859 19013 19234
intro 19235
dne 19236
intro 19237
intro 19238
gen 19239
gen 19240
gen 19241
gen 19242
mp 3550 16858 19243
intro 19244
intro 3841
mp 3519 19245 19246
intro 19247
mp 3014 19248 19246
intro 19249
mp 2701 19250 19246
intro 19251
mp 2346 19252 19246
intro 19253
imp 3751 89
all 19255
imp 19256 89
imp 2150 19257
all 19258
imp 3737 89
all 19260
imp 19261 89
ind 2150
spec 19260 51 3841
spec 2082 1 3841
mp 2082 19264 19265
intro 19266
mp 19262 19263 19267
imp 13610 89
all 19269
imp 19270 89
spec 19269 16821 3841
s 16988
+ 19273 1
= 19274 13561
imp 19275 89
all 19276
imp 19277 89
+ 13566 16988
= 17 19279
imp 19280 89
all 19281
imp 19282 89
imp 19283 89
imp 19278 19284
imp 19285 89
imp 19286 89
imp 13559 19287
imp 19288 89
imp 19289 89
imp 266 19290
imp 19291 89
imp 19292 89
all 19293
imp 19294 89
imp 19295 89
all 19296
imp 19297 89
imp 3781 19298
imp 910 13689
all 19300
all 19301
imp 19302 986
imp 19303 89
imp 19304 89
imp 266 19305
imp 19306 89
imp 19307 89
all 19308
imp 19309 89
imp 19310 89
all 19311
imp 19312 89
imp 1001 13689
all 19314
all 19315
s 11716
+ 19317 1
= 19318 1010
imp 19319 89
all 19320
imp 19321 89
+ 1015 11716
= 17 19323
imp 19324 89
all 19325
imp 19326 89
imp 19327 89
imp 19322 19328
imp 19329 89
imp 19330 89
imp 19316 19331
imp 19332 89
imp 19333 89
imp 266 19334
imp 19335 89
imp 19336 89
all 19337
imp 19338 89
imp 19339 89
all 19340
imp 19341 89
imp 19313 19342
all 19343
spec 2146 17 3841
spec 19344 5 19345
spec 19299 1 19346
mp 2113 19347 3841
mp 2143 19272 19348
intro 19349
mp 19271 3841 19350
intro 19351
gen 19352
mp 2149 3841 19353
intro 19354
dne 19355
intro 19356
gen 19357
mp 19259 19268 19358
gen 19359
mp 2152 19254 19360
intro 19361
s 15899
+ 19363 1
= 19364 13561
imp 19365 89
all 19366
imp 19367 89
+ 13566 15899
= 17 19369
imp 19370 89
all 19371
imp 19372 89
imp 19373 89
imp 19368 19374
imp 19375 89
imp 19376 89
imp 13559 19377
imp 19378 89
imp 19379 89
imp 266 19380
imp 19381 89
imp 19382 89
all 19383
imp 19384 89
imp 19385 89
all 19386
imp 19387 89
s 16967
+ 19389 1
= 19390 13720
imp 19391 89
all 19392
imp 19393 89
+ 13725 16967
= 17 19395
imp 19396 89
all 19397
imp 19398 89
imp 19399 89
imp 19394 19400
imp 19401 89
imp 19402 89
imp 13717 19403
imp 19404 89
imp 19405 89
imp 266 19406
imp 19407 89
imp 19408 89
all 19409
imp 19410 89
imp 19411 89
all 19412
imp 19413 89
= 7 614
imp 19415 89
all 19416
imp 19417 89
* 1 614
+ 19419 5
= 389 19420
imp 19421 89
all 19422
imp 19423 89
imp 19424 89
imp 19418 19425
imp 19426 89
imp 19427 286
imp 13714 19428
all 19429
all 19430
imp 19431 89
imp 19402 19432
imp 19433 89
imp 19434 89
all 19435
imp 19436 89
imp 19437 89
all 19438
imp 759 286
imp 13859 19440
all 19441
all 19442
imp 19443 89
imp 13878 19444
imp 19445 89
imp 19446 89
all 19447
imp 19448 89
imp 19449 89
all 19450
imp 19451 89
* 17 127
= 341 918
imp 19454 89
all 19455
imp 19456 89
imp 19457 89
imp 916 19458
imp 19459 89
imp 19460 286
imp 910 19461
all 19462
all 19463
imp 19464 89
imp 906 19465
imp 19466 89
imp 19467 89
all 19468
imp 19469 89
imp 19470 89
all 19471
imp 19472 89
all 19473
all 19474
spec 941 5 3841
spec 19475 1 19476
spec 939 387 19477
spec 19452 19453 19478
s 11653
+ 19480 1
= 19481 13865
imp 19482 89
all 19483
imp 19484 89
+ 13870 11653
= 17 19486
imp 19487 89
all 19488
imp 19489 89
imp 19490 89
imp 19485 19491
imp 19492 89
imp 19493 89
imp 13862 19494
imp 19495 89
imp 19496 89
imp 266 19497
imp 19498 89
imp 19499 89
all 19500
imp 19501 89
imp 19502 89
all 19503
imp 19504 89
imp 15106 3090
all 19506
all 19507
s 11655
+ 19509 1
= 19510 15112
imp 19511 89
all 19512
imp 19513 89
+ 15117 11655
= 17 19515
imp 19516 89
all 19517
imp 19518 89
imp 19519 89
imp 19514 19520
imp 19521 89
imp 19522 89
imp 19508 19523
imp 19524 89
imp 19525 89
imp 266 19526
imp 19527 89
imp 19528 89
all 19529
imp 19530 89
imp 19531 89
all 19532
imp 19533 89
= 112 259
imp 19535 89
all 19536
imp 19537 89
imp 19538 89
imp 257 19539
imp 19540 89
= 248 13753
imp 19542 89
all 19543
imp 19544 89
imp 19545 89
imp 13752 19546
imp 19547 89
imp 14105 19548
imp 13859 19549
all 19550
all 19551
= 112 19486
imp 19553 89
all 19554
imp 19555 89
imp 19556 89
imp 19485 19557
imp 19558 89
imp 19559 89
imp 19552 19560
imp 19561 89
imp 19562 89
imp 19541 19563
imp 19564 89
imp 19565 89
all 19566
imp 19567 89
spec 19532 5 3841
spec 19566 1 3841
= 251 14566
imp 19571 89
all 19572
imp 19573 89
+ 14571 51
= 127 19575
imp 19576 89
all 19577
imp 19578 89
imp 19579 89
imp 19574 19580
imp 19581 89
= 470 390
imp 19583 89
all 19584
imp 19585 89
= 470 352
imp 19587 89
all 19588
imp 19589 89
s 15863
= 7 19591
imp 19592 89
all 19593
imp 19594 89
* 1 19591
+ 19596 5
= 248 19597
imp 19598 89
all 19599
imp 19600 89
imp 19601 89
imp 19595 19602
imp 19603 89
imp 19604 14561
imp 19590 19605
spec 19430 0 3841
spec 19606 51 19607
spec 474 248 3841
mp 19586 19608 19609
mp 19582 19610 3841
mp 266 3841 19611
= 5 351
imp 19613 89
* 290 248
s 19615
= 13676 19616
imp 19617 89
all 19618
imp 19619 89
* 1 19616
+ 19621 13674
= 389 19622
imp 19623 89
all 19624
imp 19625 89
imp 19626 89
imp 19620 19627
imp 19628 89
+ 290 1
= 19630 313
imp 19631 89
all 19632
imp 19633 89
+ 2297 1
= 19635 1053
imp 19636 89
all 19637
imp 19638 89
* 2297 389
s 19640
= 7 19641
imp 19642 89
all 19643
imp 19644 89
* 1 19641
+ 19646 5
= 351 19647
imp 19648 89
all 19649
imp 19650 89
imp 19651 89
imp 19645 19652
imp 19653 89
= 7 2299
imp 19655 89
all 19656
imp 19657 89
+ 2304 5
= 248 19659
imp 19660 89
all 19661
imp 19662 89
imp 19663 89
imp 19658 19664
imp 19665 89
imp 19654 19666
imp 19639 19667
imp 925 19427
imp 15106 19669
all 19670
spec 19671 6 3841
spec 19668 11668 19672
= 19635 6
imp 19674 89
all 19675
imp 19676 89
imp 14270 19677
spec 175 6 3841
spec 19678 351 19679
mp 383 19680 3841
mp 19634 19673 19681
= 388 341
imp 19683 89
all 19684
imp 19685 89
* 387 389
s 19687
= 7 19688
imp 19689 89
all 19690
imp 19691 89
* 1 19688
+ 19693 5
= 351 19694
imp 19695 89
all 19696
imp 19697 89
imp 19698 89
imp 19692 19699
imp 19700 89
= 13748 19641
imp 19702 89
all 19703
imp 19704 89
+ 19646 13746
= 351 19706
imp 19707 89
all 19708
imp 19709 89
imp 19710 89
imp 19705 19711
imp 19712 89
imp 19701 19713
imp 19686 19714
* 290 351
s 19716
= 3077 19717
imp 19718 89
all 19719
imp 19720 89
* 1 19717
+ 19722 3075
= 312 19723
imp 19724 89
all 19725
imp 19726 89
imp 19727 89
imp 19721 19728
imp 19729 89
imp 925 19730
imp 271 19731
all 19732
spec 19733 5 3841
spec 19715 1 19734
mp 383 19735 3841
all 19671
imp 1927 958
all 19738
all 19739
imp 852 19701
imp 15330 19741
imp 19740 19742
* 168 341
s 19744
= 7 19745
imp 19746 89
all 19747
imp 19748 89
* 1 19745
+ 19750 5
= 267 19751
imp 19752 89
all 19753
imp 19754 89
imp 19755 89
imp 19749 19756
imp 19757 89
imp 19758 925
imp 1593 19759
all 19760
all 19761
imp 19427 925
imp 15106 19763
imp 19762 19764
all 19765
* 168 267
s 19767
= 7 19768
imp 19769 89
all 19770
imp 19771 89
* 1 19768
+ 19773 5
= 1045 19774
imp 19775 89
all 19776
imp 19777 89
imp 19778 89
imp 19772 19779
imp 19780 89
imp 19781 957
imp 744 19782
all 19783
all 19784
imp 759 957
imp 965 19786
imp 19785 19787
all 19788
all 19789
* 168 1045
s 19791
= 7 19792
imp 19793 89
all 19794
imp 19795 89
* 1 19792
+ 19797 5
= 1166 19798
imp 19799 89
all 19800
imp 19801 89
imp 19802 89
imp 19796 19803
imp 19804 89
= 267 752
imp 19806 89
all 19807
imp 19808 89
imp 19809 89
imp 750 19810
imp 19811 89
imp 19805 19812
imp 744 19813
all 19814
all 19815
= 312 871
imp 19817 89
all 19818
imp 19819 89
imp 19820 89
imp 869 19821
imp 19822 89
imp 19823 19758
imp 965 19824
imp 19816 19825
all 19826
all 19827
all 19828
* 168 1166
s 19830
= 7 19831
imp 19832 89
all 19833
imp 19834 89
* 1 19831
+ 19836 5
= 1129 19837
imp 19838 89
all 19839
imp 19840 89
imp 19841 89
imp 19835 19842
imp 19843 89
imp 19844 759
imp 744 19845
all 19846
all 19847
imp 972 19781
imp 965 19849
imp 19848 19850
all 19851
all 19852
all 19853
all 19854
= 1158 950
imp 19856 89
all 19857
imp 19858 89
imp 19859 89
imp 948 19860
imp 19861 89
imp 19862 759
imp 744 19863
all 19864
all 19865
= 1166 752
imp 19867 89
all 19868
imp 19869 89
imp 19870 89
imp 750 19871
imp 19872 89
imp 972 19873
imp 965 19874
imp 19866 19875
all 19876
all 19877
all 19878
all 19879
all 19880
spec 981 248 3841
spec 19881 127 19882
spec 19855 112 19883
spec 19829 17 19884
spec 19790 352 19885
spec 19766 5 19886
spec 19743 1 19887
mp 19737 19888 3841
mp 13714 19889 3841
mp 286 19890 3841
mp 19427 19736 19891
mp 19629 19682 19892
intro 19893
imp 6522 89
imp 19895 14270
imp 121 19896
spec 210 5 3841
spec 19897 351 19898
= 388 6
imp 19900 89
all 19901
imp 19902 89
imp 19903 121
spec 506 5 3841
spec 19904 351 19905
mp 13714 19906 3841
mp 15479 19899 19907
mp 19614 19908 3841
mp 383 19894 19909
mp 13688 3841 19910
intro 19911
* 17 267
s 19913
+ 19914 1
s 6
* 19916 127
s 19917
= 19915 19918
imp 19919 89
all 19920
imp 19921 89
* 1 19918
+ 19923 19913
= 248 19924
imp 19925 89
all 19926
imp 19927 89
imp 19928 89
imp 19922 19929
imp 19930 89
subst 19015 5 351 3841 19083
* 1931 127
s 19933
= 13748 19934
imp 19935 89
all 19936
imp 19937 89
* 1 19934
+ 19939 13746
= 248 19940
imp 19941 89
all 19942
imp 19943 89
imp 19944 89
imp 19938 19945
imp 19946 89
s 16956
= 7 19948
imp 19949 89
all 19950
imp 19951 89
* 1 19948
+ 19953 5
= 127 19954
imp 19955 89
all 19956
imp 19957 89
imp 19958 89
imp 19952 19959
imp 19960 89
= 1107 19948
imp 19962 89
all 19963
imp 19964 89
+ 19953 351
= 127 19966
imp 19967 89
all 19968
imp 19969 89
imp 19970 89
imp 19965 19971
imp 19972 89
s 16957
= 3016 19974
imp 19975 89
all 19976
imp 19977 89
* 1 19974
+ 19979 312
= 248 19980
imp 19981 89
all 19982
imp 19983 89
imp 19984 89
imp 19978 19985
imp 19986 89
= 7 19974
imp 19988 89
all 19989
imp 19990 89
+ 19979 5
= 248 19992
imp 19993 89
all 19994
imp 19995 89
imp 19996 89
imp 19991 19997
imp 19998 89
imp 19999 11531
imp 19987 20000
= 169 17387
imp 20002 89
all 20003
imp 20004 89
* 1 17387
+ 20006 17
= 389 20007
imp 20008 89
all 20009
imp 20010 89
imp 20011 89
imp 20005 20012
imp 20013 89
= 7 17387
imp 20015 89
all 20016
imp 20017 89
+ 20006 5
= 389 20019
imp 20020 89
all 20021
imp 20022 89
imp 20023 89
imp 20018 20024
imp 20025 89
imp 20026 104
imp 20014 20027
all 20028
= 169 19688
imp 20030 89
all 20031
imp 20032 89
+ 19693 17
= 351 20034
imp 20035 89
all 20036
imp 20037 89
imp 20038 89
imp 20033 20039
imp 20040 89
imp 19701 104
imp 20041 20042
all 20043
all 20044
= 312 695
imp 20046 89
all 20047
imp 20048 89
imp 20049 89
imp 693 20050
imp 20051 89
= 312 845
imp 20053 89
all 20054
imp 20055 89
imp 20056 89
imp 844 20057
imp 20058 89
imp 20059 104
imp 20052 20060
all 20061
all 20062
all 20063
spec 858 112 3841
spec 20064 17 20065
spec 20045 351 20066
spec 20029 389 20067
spec 20001 1 20068
s 4019
= 1107 20070
imp 20071 89
all 20072
imp 20073 89
* 1 20070
+ 20075 351
= 389 20076
imp 20077 89
all 20078
imp 20079 89
imp 20080 89
imp 20074 20081
imp 20082 89
= 3016 313
imp 20084 89
all 20085
imp 20086 89
= 3829 1053
imp 20088 89
all 20089
imp 20090 89
s 4103
= 7 20092
imp 20093 89
all 20094
imp 20095 89
* 1 20092
+ 20097 5
= 351 20098
imp 20099 89
all 20100
imp 20101 89
imp 20102 89
imp 20096 20103
imp 20104 89
imp 20105 19999
imp 20091 20106
spec 19671 351 3841
spec 20107 389 20108
spec 92 352 3841
mp 20087 20109 20110
mp 20083 20111 3841
mp 19973 20069 20112
= 169 658
imp 20114 89
all 20115
imp 20116 89
* 1 658
+ 20118 17
= 248 20119
imp 20120 89
all 20121
imp 20122 89
imp 20123 89
imp 20117 20124
imp 20125 89
subst 20126 5 351 3841 3841
mp 19961 20113 20127
subst 19947 389 1 20128 3841
subst 19931 351 5 19932 20129
mp 13688 3841 20130
intro 20131
mp 19614 19912 20132
intro 20133
dne 20134
intro 20135
intro 20136
gen 20137
gen 20138
mp 13717 3841 20139
mp 19402 20140 3841
intro 20141
mp 19405 19612 20142
intro 20143
mp 19408 19570 20144
intro 20145
mp 19568 19569 20146
intro 20147
intro 20148
mp 19431 3841 3841
intro 20150
intro 20151
mp 19433 3841 20152
intro 20153
dne 20154
mp 19431 20149 20155
intro 20156
mp 19402 3841 3841
intro 20158
intro 20159
mp 19433 3841 20160
intro 20161
dne 20162
mp 19402 20157 20163
intro 20164
mp 19434 20165 3841
mp 19534 3841 20166
intro 20167
gen 20168
mp 19436 3841 20169
intro 20170
dne 20171
mp 19505 3841 20172
intro 20173
gen 20174
mp 19439 19479 20175
intro 20176
dne 20177
intro 20178
mp 906 3841 3841
intro 20180
intro 20181
mp 2103 3841 20182
intro 20183
dne 20184
mp 906 20179 20185
intro 20186
mp 2102 3841 3841
intro 20188
intro 20189
mp 2103 3841 20190
intro 20191
dne 20192
mp 2102 20187 20193
intro 20194
mp 2104 3841 3841
intro 20196
intro 20197
mp 2106 3841 20198
intro 20199
dne 20200
mp 2104 20195 20201
intro 20202
mp 2106 3841 14511
intro 20204
dne 20205
mp 266 20203 20206
intro 20207
mp 2107 20208 3841
mp 19414 3841 20209
intro 20210
gen 20211
mp 2109 3841 20212
intro 20213
dne 20214
mp 19388 3841 20215
intro 20216
gen 20217
mp 2112 3841 20218
intro 20219
dne 20220
intro 20221
gen 20222
gen 20223
gen 20224
mp 2147 19362 20225
intro 20226
= 51 259
imp 20228 89
all 20229
imp 20230 89
imp 20231 89
imp 257 20232
imp 20233 89
= 51 279
imp 20235 89
all 20236
imp 20237 89
imp 20238 89
imp 277 20239
imp 20240 89
* 5 127
s 20242
+ 20243 1
= 20244 292
imp 20245 89
all 20246
imp 20247 89
+ 297 20242
= 51 20249
imp 20250 89
all 20251
imp 20252 89
imp 20253 89
imp 20248 20254
imp 20255 89
imp 20241 20256
imp 454 20257
all 20258
all 20259
imp 20234 89
imp 20260 20261
imp 20262 89
imp 20263 89
imp 20234 20264
imp 20265 89
imp 20266 89
all 20267
imp 20268 89
spec 2080 51 3841
* 51 51
s 20271
= 251 20272
imp 20273 89
all 20274
imp 20275 89
* 1 20272
+ 20277 51
= 51 20278
imp 20279 89
all 20280
imp 20281 89
imp 20282 89
imp 20276 20283
imp 20284 89
* 168 51
s 20286
= 7 20287
imp 20288 89
all 20289
imp 20290 89
* 1 20287
+ 20292 5
= 51 20293
imp 20294 89
all 20295
imp 20296 89
imp 20297 89
imp 20291 20298
imp 20299 89
s 16809
+ 20301 1
* 290 51
s 20303
= 20302 20304
imp 20305 89
all 20306
imp 20307 89
* 1 20304
+ 20309 16809
= 51 20310
imp 20311 89
all 20312
imp 20313 89
imp 20314 89
imp 20308 20315
imp 20316 89
imp 20300 20317
imp 454 20318
all 20319
all 20320
imp 20285 89
imp 20321 20322
imp 20323 89
imp 20324 89
imp 20285 20325
imp 20326 89
spec 20267 51 3841
+ 250 0
= 20329 20272
spec 20274 0 3841
= 20329 1
+ 51 51
= 1 20272
= 20272 1
= 1 20333
= 20333 1
+ 51 0
s 20338
= 20339 193
add0 51
law 20341
refl 20339
law 20343
subst 20340 20338 51 20342 20344
addS 51 0
law 20346
subst 20337 20339 250 20345 20347
refl 20333
law 20349
subst 20336 20333 250 20348 20350
= 20272 193
spec 56 51 3841
refl 20272
law 20354
subst 20352 20271 51 20353 20355
subst 20335 250 20333 20351 20356
subst 20334 20272 20333 20357 20355
+ 20333 0
add0 20333
law 20360
= 20329 14862
refl 20329
law 20363
subst 20362 250 20333 20351 20364
subst 20332 20359 20333 20361 20365
subst 20332 20333 20272 20358 20366
mp 20330 20331 20367
intro 20368
mp 20276 3841 20369
* 0 20272
+ 20371 51
= 51 20372
spec 20280 0 3841
= 1 20372
= 20372 1
+ 0 51
spec 3 51 3841
= 20372 14782
= 20371 1
* 0 20333
spec 49 20333 3841
= 20371 48
refl 20371
law 20384
subst 20383 20272 20333 20357 20385
subst 20380 20381 0 20382 20386
refl 20372
law 20388
subst 20379 20371 0 20387 20389
subst 20376 20377 51 20378 20390
subst 20375 20372 51 20391 20389
mp 20373 20374 20392
intro 20393
mp 20282 20370 20394
intro 20395
mp 20285 3841 20396
= 169 17
imp 20398 89
all 20399
imp 20400 89
spec 181 5 3841
= 2 17
imp 20403 89
all 20404
imp 20405 89
= 388 0
imp 20407 89
all 20408
imp 20409 89
imp 97 14270
imp 20410 20411
spec 14279 0 14280
spec 20412 5 20413
mp 454 20414 3841
spec 97 5 3841
mp 20406 20415 20416
mp 20401 20402 20417
intro 20418
dne 20419
intro 20420
intro 20421
gen 20422
gen 20423
mp 20321 3841 20424
mp 20285 20425 20396
intro 20426
mp 20324 20397 20427
intro 20428
mp 20327 20328 20429
intro 20430
mp 20269 20270 20431
intro 20432
gen 20433
mp 2083 20227 20434
intro 20435
= 19635 17
imp 20437 89
all 20438
imp 20439 89
imp 20440 191
= 25 387
imp 20442 89
all 20443
imp 20444 89
= 1043 390
= 311 1933
imp 20447 89
all 20448
imp 20449 89
+ 1938 248
= 17 20451
imp 20452 89
all 20453
imp 20454 89
imp 20455 89
imp 20450 20456
imp 20457 89
imp 20458 89
imp 1930 20459
imp 20460 89
imp 20461 89
imp 266 20462
imp 20463 89
imp 20464 89
all 20465
imp 20466 89
imp 20467 89
all 20468
imp 20469 89
imp 20470 1745
imp 20471 89
imp 20472 89
imp 20446 20473
imp 20474 89
imp 20475 89
all 20476
imp 20477 89
imp 20478 89
all 20479
imp 20480 89
imp 20481 89
all 20482
imp 20483 89
imp 20484 89
all 20485
imp 20486 89
imp 20445 20487
imp 20488 89
imp 20441 20489
imp 20490 89
imp 20491 89
all 20492
imp 20493 89
all 20494
imp 2051 20495
all 20496
imp 479 191
= 25 0
imp 20499 89
all 20500
imp 20501 89
= 1043 0
= 311 253
imp 20504 89
all 20505
imp 20506 89
+ 258 248
= 17 20508
imp 20509 89
all 20510
imp 20511 89
imp 20512 89
imp 20507 20513
imp 20514 89
imp 20515 89
imp 457 20516
imp 20517 89
imp 20518 89
imp 266 20519
imp 20520 89
imp 20521 89
all 20522
imp 20523 89
imp 20524 89
all 20525
imp 20526 89
imp 20527 1745
imp 20528 89
imp 20529 89
imp 20503 20530
imp 20531 89
imp 20532 89
all 20533
imp 20534 89
imp 20535 89
all 20536
imp 20537 89
imp 20538 89
all 20539
imp 20540 89
imp 20541 89
all 20542
imp 20543 89
imp 20502 20544
imp 20545 89
imp 20498 20546
imp 20547 89
imp 20548 89
all 20549
imp 20550 89
all 20551
ind 2051
imp 483 245
imp 216 89
all 20555
imp 20556 89
= 247 0
imp 20527 426
imp 20559 89
imp 20560 89
imp 20558 20561
imp 20562 89
imp 20563 89
all 20564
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
imp 20557 20575
imp 20576 89
imp 20554 20577
imp 20578 89
spec 20549 0 3841
imp 483 20579
spec 449 0 3841
spec 20581 1 20582
imp 16893 483
imp 97 20584
spec 210 0 3841
spec 20585 1 20586
spec 97 1 3841
mp 97 20587 20588
refl 0
law 20590
subst 191 0 1 3841 20591
mp 191 3841 20592
intro 20593
mp 16893 20589 20594
mp 483 20583 20595
mp 20579 20580 20596
intro 20597
mp 20551 3841 20598
intro 20599
imp 483 1241
imp 20527 1890
imp 20602 89
imp 20603 89
imp 20558 20604
imp 20605 89
imp 20606 89
all 20607
imp 20608 89
imp 20609 89
all 20610
imp 20611 89
imp 20612 89
all 20613
imp 20614 89
imp 20615 89
all 20616
imp 20617 89
imp 20557 20618
imp 20619 89
imp 20601 20620
imp 20621 89
spec 20549 51 3841
subst 6565 1 0 3841 7683
spec 1322 0 3841
subst 20622 0 1 20624 20625
mp 20622 20623 20626
intro 20627
mp 20551 3841 20628
intro 20629
mp 192 20600 20630
intro 20631
dne 20632
gen 20633
mp 20552 20553 20634
spec 198 1 3841
mp 192 20636 3841
= 1983 112
imp 20638 89
all 20639
imp 20640 89
imp 20641 191
= 113 349
imp 20643 89
all 20644
imp 20645 89
= 1781 352
imp 2017 1858
imp 20648 89
imp 20649 89
imp 20647 20650
imp 20651 89
imp 20652 89
all 20653
imp 20654 89
imp 20655 89
all 20656
imp 20657 89
imp 20658 89
all 20659
imp 20660 89
imp 20661 89
all 20662
imp 20663 89
imp 20646 20664
imp 20665 89
imp 20642 20666
imp 20667 89
imp 20668 89
all 20669
imp 20670 89
imp 3582 89
all 20672
= 311 17
imp 20674 89
all 20675
imp 20676 89
imp 20677 191
= 25 248
imp 20679 89
all 20680
imp 20681 89
= 1043 312
imp 1513 1745
imp 20684 89
imp 20685 89
imp 20683 20686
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
imp 20682 20700
imp 20701 89
imp 20678 20702
imp 20703 89
imp 20704 89
all 20705
imp 20706 89
spec 20707 1 3841
= 1654 127
imp 20709 89
all 20710
imp 20711 89
imp 20712 191
= 128 310
imp 20714 89
all 20715
imp 20716 89
= 1477 313
imp 1695 19019
imp 20719 89
imp 20720 89
imp 20718 20721
imp 20722 89
imp 20723 89
all 20724
imp 20725 89
imp 20726 89
all 20727
imp 20728 89
imp 20729 89
all 20730
imp 20731 89
imp 20732 89
all 20733
imp 20734 89
imp 20717 20735
imp 20736 89
imp 20713 20737
imp 20738 89
imp 20739 89
all 20740
imp 20741 89
= 311 387
imp 20743 89
all 20744
imp 20745 89
imp 20746 191
= 388 248
imp 20748 89
all 20749
imp 20750 89
= 1922 312
imp 1513 1961
imp 20753 89
imp 20754 89
imp 20752 20755
imp 20756 89
imp 20757 89
all 20758
imp 20759 89
imp 20760 89
all 20761
imp 20762 89
imp 20763 89
all 20764
imp 20765 89
imp 20766 89
all 20767
imp 20768 89
imp 20751 20769
imp 20770 89
imp 20747 20771
imp 20772 89
imp 20773 89
all 20774
imp 19073 89
all 20776
imp 20777 89
spec 20778 6 3841
imp 15568 191
imp 14936 2260
imp 20781 89
imp 20782 89
imp 15574 20783
imp 20784 89
imp 20785 89
all 20786
imp 20787 89
imp 20788 89
all 20789
imp 20790 89
imp 20791 89
all 20792
imp 20793 89
imp 20794 89
all 20795
imp 20796 89
imp 15573 20797
imp 20798 89
imp 20780 20799
imp 20800 89
imp 20801 89
all 20802
imp 20803 89
imp 20712 216
imp 1548 1702
imp 20806 89
imp 20807 89
imp 1695 20808
imp 20809 89
imp 20810 89
imp 20718 20811
imp 20812 89
imp 20813 89
all 20814
imp 20815 89
imp 20816 89
all 20817
imp 20818 89
imp 20819 89
all 20820
imp 20821 89
imp 20822 89
all 20823
imp 20824 89
imp 20717 20825
imp 20826 89
imp 20805 20827
imp 20828 89
spec 20802 8 3841
= 14890 5
imp 20831 89
all 20832
imp 20833 89
= 18 0
imp 20834 20835
= 8 390
imp 20837 89
all 20838
imp 20839 89
= 247 1053
* 59 16513
= 20842 17
imp 20843 89
imp 417 20844
imp 20845 89
imp 20846 89
imp 379 20847
imp 20848 89
imp 20849 89
imp 14936 20850
imp 20851 89
imp 20852 89
imp 20841 20853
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
imp 20840 20867
imp 20868 89
imp 20836 20869
imp 20870 89
subst 11810 112 168 3841 12062
= 11811 349
imp 20873 89
all 20874
imp 20875 89
imp 20876 191
= 350 389
imp 20878 89
all 20879
imp 20880 89
= 1588 341
imp 15001 1631
imp 20883 89
imp 20884 89
imp 20882 20885
imp 20886 89
imp 20887 89
all 20888
imp 20889 89
imp 20890 89
all 20891
imp 20892 89
imp 20893 89
all 20894
imp 20895 89
imp 20896 89
all 20897
imp 20898 89
imp 20881 20899
imp 20900 89
imp 20877 20901
imp 20902 89
= 14890 349
imp 20904 89
all 20905
imp 20906 89
imp 20907 20499
= 350 390
imp 20909 89
all 20910
imp 20911 89
= 1588 1053
+ 389 127
* 59 20914
= 20915 17
imp 20916 89
imp 417 20917
imp 20918 89
imp 20919 89
imp 1624 20920
imp 20921 89
imp 20922 89
imp 14936 20923
imp 20924 89
imp 20925 89
imp 20913 20926
imp 20927 89
imp 20928 89
all 20929
imp 20930 89
imp 20931 89
all 20932
imp 20933 89
imp 20934 89
all 20935
imp 20936 89
imp 20937 89
all 20938
imp 20939 89
imp 20912 20940
imp 20941 89
imp 20908 20942
imp 20943 89
imp 20903 20944
imp 16115 20945
imp 16119 1471
imp 2257 1554
imp 20948 89
imp 20949 89
imp 1157 20950
imp 20951 89
imp 20952 89
imp 16125 20953
imp 20954 89
imp 20955 89
all 20956
imp 20957 89
imp 20958 89
all 20959
imp 20960 89
imp 20961 89
all 20962
imp 20963 89
imp 20964 89
all 20965
imp 20966 89
imp 16124 20967
imp 20968 89
imp 20947 20969
imp 20970 89
= 1107 310
imp 20972 89
all 20973
imp 20974 89
imp 20975 191
= 311 351
imp 20977 89
all 20978
imp 20979 89
+ 313 112
= 20981 267
= 350 1670
imp 20983 89
all 20984
imp 20985 89
+ 1675 127
= 17 20987
imp 20988 89
all 20989
imp 20990 89
imp 20991 89
imp 20986 20992
imp 20993 89
imp 20994 89
imp 1667 20995
imp 20996 89
imp 20997 89
imp 266 20998
imp 20999 89
imp 21000 89
all 21001
imp 21002 89
imp 21003 89
all 21004
imp 21005 89
imp 21006 1628
imp 21007 89
imp 21008 89
imp 1157 21009
imp 21010 89
imp 21011 89
imp 20982 21012
imp 21013 89
imp 21014 89
all 21015
imp 21016 89
imp 21017 89
all 21018
imp 21019 89
imp 21020 89
all 21021
imp 21022 89
imp 21023 89
all 21024
imp 21025 89
imp 20980 21026
imp 21027 89
imp 20976 21028
imp 21029 89
= 15060 310
imp 21031 89
all 21032
imp 21033 89
imp 21034 216
= 311 352
imp 21036 89
all 21037
imp 21038 89
= 20981 1521
imp 21006 1702
imp 21041 89
imp 21042 89
imp 15102 21043
imp 21044 89
imp 21045 89
imp 21040 21046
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
imp 21039 21060
imp 21061 89
imp 21035 21062
imp 21063 89
imp 21030 21064
imp 20971 21065
all 21066
= 3016 387
imp 21068 89
all 21069
imp 21070 89
imp 21071 191
= 1922 1045
imp 3050 1961
imp 21074 89
imp 21075 89
imp 21073 21076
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
imp 21087 89
all 21088
imp 21089 89
imp 14266 21090
imp 21091 89
imp 21072 21092
imp 21093 89
imp 15201 216
imp 15238 2020
imp 21096 89
imp 21097 89
imp 15203 21098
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
imp 21109 89
all 21110
imp 21111 89
imp 14212 21112
imp 21113 89
imp 21095 21114
imp 21115 89
imp 21094 21116
imp 15196 21117
all 21118
all 21119
spec 2046 127 3841
spec 21120 17 21121
spec 21067 5 21122
spec 20946 1 21123
mp 16084 21124 3841
mp 20773 21125 3841
subst 20871 168 112 20872 21126
mp 20829 20830 21127
intro 21128
mp 20804 3841 21129
intro 21130
gen 21131
mp 20775 20779 21132
intro 21133
dne 21134
mp 20742 3841 21135
intro 21136
gen 21137
mp 20673 20708 21138
intro 21139
dne 21140
mp 20671 3841 21141
intro 21142
gen 21143
mp 196 20637 21144
intro 21145
dne 21146
mp 20494 3841 21147
intro 21148
= 19630 5
imp 21150 89
all 21151
imp 21152 89
imp 21153 1241
= 8 168
imp 21155 89
all 21156
imp 21157 89
= 247 310
= 311 15112
imp 21160 89
all 21161
imp 21162 89
+ 15117 248
= 17 21164
imp 21165 89
all 21166
imp 21167 89
imp 21168 89
imp 21163 21169
imp 21170 89
imp 21171 89
imp 15109 21172
imp 21173 89
imp 21174 89
imp 266 21175
imp 21176 89
imp 21177 89
all 21178
imp 21179 89
imp 21180 89
all 21181
imp 21182 89
imp 21183 1890
imp 21184 89
imp 21185 89
imp 21159 21186
imp 21187 89
imp 21188 89
all 21189
imp 21190 89
imp 21191 89
all 21192
imp 21193 89
imp 21194 89
all 21195
imp 21196 89
imp 21197 89
all 21198
imp 21199 89
imp 21158 21200
imp 21201 89
imp 21154 21202
imp 21203 89
spec 20492 51 3841
= 19635 5
imp 21206 89
all 21207
imp 21208 89
imp 21209 1241
= 8 387
imp 21211 89
all 21212
imp 21213 89
= 247 390
imp 20470 1890
imp 21216 89
imp 21217 89
imp 21215 21218
imp 21219 89
imp 21220 89
all 21221
imp 21222 89
imp 21223 89
all 21224
imp 21225 89
imp 21226 89
all 21227
imp 21228 89
imp 21229 89
all 21230
imp 21231 89
imp 21214 21232
imp 21233 89
imp 21210 21234
imp 21235 89
spec 1322 6 3841
subst 21236 0 1 20624 21237
mp 21204 21205 21238
intro 21239
mp 20494 3841 21240
intro 21241
mp 192 21149 21242
intro 21243
dne 21244
gen 21245
intro 21246
gen 21247
mp 20497 20635 21248
mp 2052 20436 21249
intro 21250
imp 13966 89
= 17 112
imp 21253 89
imp 14562 89
imp 21255 14276
imp 863 21256
spec 210 17 3841
spec 21257 112 21258
mp 1780 21259 16868
subst 13969 17 112 3841 13977
mp 13966 3841 21261
intro 21262
mp 21254 21260 21263
imp 1658 20835
imp 1624 20847
imp 21266 89
imp 21267 89
imp 1695 21268
imp 21269 89
imp 21270 89
imp 1660 21271
imp 21272 89
imp 21273 89
all 21274
imp 21275 89
imp 21276 89
all 21277
imp 21278 89
imp 21279 89
all 21280
imp 21281 89
imp 21282 89
all 21283
imp 21284 89
imp 795 21285
imp 21286 89
imp 21265 21287
imp 21288 89
imp 1582 1471
imp 1624 1554
imp 21291 89
imp 21292 89
imp 1513 21293
imp 21294 89
imp 21295 89
imp 1589 21296
imp 21297 89
imp 21298 89
all 21299
imp 21300 89
imp 21301 89
all 21302
imp 21303 89
imp 21304 89
all 21305
imp 21306 89
imp 21307 89
all 21308
imp 21309 89
imp 1587 21310
imp 21311 89
imp 21290 21312
imp 21313 89
+ 349 5
= 21315 248
= 11811 310
imp 21317 89
all 21318
imp 21319 89
imp 21320 191
= 311 389
imp 21322 89
all 21323
imp 21324 89
= 20981 341
imp 15001 21009
imp 21327 89
imp 21328 89
imp 21326 21329
imp 21330 89
imp 21331 89
all 21332
imp 21333 89
imp 21334 89
all 21335
imp 21336 89
imp 21337 89
all 21338
imp 21339 89
imp 21340 89
all 21341
imp 21342 89
imp 21325 21343
imp 21344 89
imp 21321 21345
imp 21346 89
= 14890 310
imp 21348 89
all 21349
imp 21350 89
= 113 0
imp 21351 21352
= 311 390
imp 21354 89
all 21355
imp 21356 89
= 20981 1053
* 59 2359
= 21359 17
imp 21360 89
imp 417 21361
imp 21362 89
imp 21363 89
imp 21006 21364
imp 21365 89
imp 21366 89
imp 14936 21367
imp 21368 89
imp 21369 89
imp 21358 21370
imp 21371 89
imp 21372 89
all 21373
imp 21374 89
imp 21375 89
all 21376
imp 21377 89
imp 21378 89
all 21379
imp 21380 89
imp 21381 89
all 21382
imp 21383 89
imp 21357 21384
imp 21385 89
imp 21353 21386
imp 21387 89
imp 21347 21388
imp 15387 21389
imp 21316 21390
+ 310 17
= 21392 389
imp 1111 1471
imp 1194 1554
imp 21395 89
imp 21396 89
imp 1157 21397
imp 21398 89
imp 21399 89
imp 1120 21400
imp 21401 89
imp 21402 89
all 21403
imp 21404 89
imp 21405 89
all 21406
imp 21407 89
imp 21408 89
all 21409
imp 21410 89
imp 21411 89
all 21412
imp 21413 89
imp 1118 21414
imp 21415 89
imp 21394 21416
imp 21417 89
= 1107 390
imp 21419 89
all 21420
imp 21421 89
imp 21422 191
= 11811 351
imp 21424 89
all 21425
imp 21426 89
+ 1053 112
= 21428 267
imp 17743 1628
imp 21430 89
imp 21431 89
imp 1157 21432
imp 21433 89
imp 21434 89
imp 21429 21435
imp 21436 89
imp 21437 89
all 21438
imp 21439 89
imp 21440 89
all 21441
imp 21442 89
imp 21443 89
all 21444
imp 21445 89
imp 21446 89
all 21447
imp 21448 89
imp 21427 21449
imp 21450 89
imp 21423 21451
imp 21452 89
= 15060 390
imp 21454 89
all 21455
imp 21456 89
imp 21457 216
= 11811 352
imp 21459 89
all 21460
imp 21461 89
= 21428 1521
imp 17743 1702
imp 21464 89
imp 21465 89
imp 15102 21466
imp 21467 89
imp 21468 89
imp 21463 21469
imp 21470 89
imp 21471 89
all 21472
imp 21473 89
imp 21474 89
all 21475
imp 21476 89
imp 21477 89
all 21478
imp 21479 89
imp 21480 89
all 21481
imp 21482 89
imp 21462 21483
imp 21484 89
imp 21458 21485
imp 21486 89
imp 21453 21487
imp 21418 21488
imp 21393 21489
all 21490
+ 390 17
= 21492 351
imp 15443 1471
imp 3920 1554
imp 21495 89
imp 21496 89
imp 3050 21497
imp 21498 89
imp 21499 89
imp 15449 21500
imp 21501 89
imp 21502 89
all 21503
imp 21504 89
imp 21505 89
all 21506
imp 21507 89
imp 21508 89
all 21509
imp 21510 89
imp 21511 89
all 21512
imp 21513 89
imp 15448 21514
imp 21515 89
imp 21494 21516
imp 21517 89
= 3016 352
imp 21519 89
all 21520
imp 21521 89
imp 21522 191
= 1107 312
imp 21524 89
all 21525
imp 21526 89
+ 1521 112
= 21528 1045
imp 17867 1628
imp 21530 89
imp 21531 89
imp 3050 21532
imp 21533 89
imp 21534 89
imp 21529 21535
imp 21536 89
imp 21537 89
all 21538
imp 21539 89
imp 21540 89
all 21541
imp 21542 89
imp 21543 89
all 21544
imp 21545 89
imp 21546 89
all 21547
imp 21548 89
imp 21527 21549
imp 21550 89
imp 21523 21551
imp 21552 89
= 15197 352
imp 21554 89
all 21555
imp 21556 89
imp 21557 216
= 1107 313
imp 21559 89
all 21560
imp 21561 89
= 21528 1486
imp 17867 1702
imp 21564 89
imp 21565 89
imp 15238 21566
imp 21567 89
imp 21568 89
imp 21563 21569
imp 21570 89
imp 21571 89
all 21572
imp 21573 89
imp 21574 89
all 21575
imp 21576 89
imp 21577 89
all 21578
imp 21579 89
imp 21580 89
all 21581
imp 21582 89
imp 21562 21583
imp 21584 89
imp 21558 21585
imp 21586 89
imp 21553 21587
imp 21518 21588
imp 21493 21589
all 21590
all 21591
= 1465 312
= 3829 127
imp 21594 89
all 21595
imp 21596 89
imp 21597 1471
= 128 341
imp 21599 89
all 21600
imp 21601 89
= 1477 1166
imp 15300 1557
imp 21604 89
imp 21605 89
imp 21603 21606
imp 21607 89
imp 21608 89
all 21609
imp 21610 89
imp 21611 89
all 21612
imp 21613 89
imp 21614 89
all 21615
imp 21616 89
imp 21617 89
all 21618
imp 21619 89
imp 21602 21620
imp 21621 89
imp 21598 21622
imp 21623 89
= 3829 349
imp 21625 89
all 21626
imp 21627 89
imp 21628 191
= 350 341
imp 21630 89
all 21631
imp 21632 89
= 1588 1166
imp 15300 1631
imp 21635 89
imp 21636 89
imp 21634 21637
imp 21638 89
imp 21639 89
all 21640
imp 21641 89
imp 21642 89
all 21643
imp 21644 89
imp 21645 89
all 21646
imp 21647 89
imp 21648 89
all 21649
imp 21650 89
imp 21633 21651
imp 21652 89
imp 21629 21653
imp 21654 89
= 3848 349
imp 21656 89
all 21657
imp 21658 89
imp 21659 216
= 350 1053
imp 21661 89
all 21662
imp 21663 89
= 1588 1167
imp 3896 1705
imp 21666 89
imp 21667 89
imp 21665 21668
imp 21669 89
imp 21670 89
all 21671
imp 21672 89
imp 21673 89
all 21674
imp 21675 89
imp 21676 89
all 21677
imp 21678 89
imp 21679 89
all 21680
imp 21681 89
imp 21664 21682
imp 21683 89
imp 21660 21684
imp 21685 89
imp 21655 21686
imp 21624 21687
imp 21593 21688
all 21689
all 21690
all 21691
spec 1733 127 3841
spec 21692 112 21693
spec 21592 1 21694
spec 21491 17 21695
spec 21391 5 21696
mp 1918 21697 3841
mp 3613 21698 3841
mp 21314 21699 3841
mp 21289 3841 21700
intro 21701
gen 21702
mp 1920 21264 21703
intro 21704
dne 21705
mp 2041 3841 21706
intro 21707
= 1 18
= 13 51
= 388 112
imp 21711 89
all 21712
imp 21713 89
imp 21714 1241
= 113 112
imp 21716 89
all 21717
imp 21718 89
= 1781 389
imp 1830 1298
imp 21721 89
imp 21722 89
imp 1080 21723
imp 21724 89
imp 21725 89
imp 21720 21726
imp 21727 89
imp 21728 89
all 21729
imp 21730 89
imp 21731 89
all 21732
imp 21733 89
imp 21734 89
all 21735
imp 21736 89
imp 21737 89
all 21738
imp 21739 89
imp 21719 21740
imp 21741 89
imp 21715 21742
imp 21743 89
imp 21714 1471
imp 1080 1833
imp 21746 89
imp 21747 89
imp 21720 21748
imp 21749 89
imp 21750 89
all 21751
imp 21752 89
imp 21753 89
all 21754
imp 21755 89
imp 21756 89
all 21757
imp 21758 89
imp 21759 89
all 21760
imp 21761 89
imp 21719 21762
imp 21763 89
imp 21745 21764
imp 21765 89
= 350 127
imp 21767 89
all 21768
imp 21769 89
imp 21770 2487
= 128 127
imp 21772 89
all 21773
imp 21774 89
= 1477 351
imp 1806 3592
imp 21777 89
imp 21778 89
imp 21776 21779
imp 21780 89
imp 21781 89
all 21782
imp 21783 89
imp 21784 89
all 21785
imp 21786 89
imp 21787 89
all 21788
imp 21789 89
imp 21790 89
all 21791
imp 21792 89
imp 21775 21793
imp 21794 89
imp 21771 21795
imp 21796 89
imp 21770 191
imp 1806 19019
imp 21799 89
imp 21800 89
imp 21776 21801
imp 21802 89
imp 21803 89
all 21804
imp 21805 89
imp 21806 89
all 21807
imp 21808 89
imp 21809 89
all 21810
imp 21811 89
imp 21812 89
all 21813
imp 21814 89
imp 21775 21815
imp 21816 89
imp 21798 21817
imp 21818 89
imp 21819 6522
imp 21797 21820
= 311 248
imp 21822 89
all 21823
imp 21824 89
imp 21825 1471
= 2190 248
imp 21827 89
all 21828
imp 21829 89
= 2195 312
imp 1513 20950
imp 21832 89
imp 21833 89
imp 21831 21834
imp 21835 89
imp 21836 89
all 21837
imp 21838 89
imp 21839 89
all 21840
imp 21841 89
imp 21842 89
all 21843
imp 21844 89
imp 21845 89
all 21846
imp 21847 89
imp 21830 21848
imp 21849 89
imp 21826 21850
imp 21851 89
imp 21825 191
imp 1513 2260
imp 21854 89
imp 21855 89
imp 21831 21856
imp 21857 89
imp 21858 89
all 21859
imp 21860 89
imp 21861 89
all 21862
imp 21863 89
imp 21864 89
all 21865
imp 21866 89
imp 21867 89
all 21868
imp 21869 89
imp 21830 21870
imp 21871 89
imp 21853 21872
imp 21873 89
imp 21874 104
imp 21852 21875
all 21876
= 11811 112
imp 21878 89
all 21879
imp 21880 89
imp 21881 1471
= 113 389
imp 21883 89
all 21884
imp 21885 89
= 1781 341
imp 15001 1833
imp 21888 89
imp 21889 89
imp 21887 21890
imp 21891 89
imp 21892 89
all 21893
imp 21894 89
imp 21895 89
all 21896
imp 21897 89
imp 21898 89
all 21899
imp 21900 89
imp 21901 89
all 21902
imp 21903 89
imp 21886 21904
imp 21905 89
imp 21882 21906
imp 21907 89
imp 21881 191
imp 15001 1858
imp 21910 89
imp 21911 89
imp 21887 21912
imp 21913 89
imp 21914 89
all 21915
imp 21916 89
imp 21917 89
all 21918
imp 21919 89
imp 21920 89
all 21921
imp 21922 89
imp 21923 89
all 21924
imp 21925 89
imp 21886 21926
imp 21927 89
imp 21909 21928
imp 21929 89
imp 21930 104
imp 21908 21931
all 21932
all 21933
spec 1884 17 3841
spec 21934 17 21935
spec 21877 5 21936
spec 21821 51 21937
= 7 127
imp 21939 89
all 21940
imp 21941 89
imp 21942 2487
= 1477 127
imp 1268 3592
imp 21945 89
imp 21946 89
imp 21944 21947
imp 21948 89
imp 21949 89
all 21950
imp 21951 89
imp 21952 89
all 21953
imp 21954 89
imp 21955 89
all 21956
imp 21957 89
imp 21958 89
all 21959
imp 21960 89
imp 863 21961
imp 21962 89
imp 21943 21963
imp 21964 89
subst 21965 112 17 3841 3841
mp 21766 21938 21966
spec 1911 17 3841
mp 21744 21967 21968
subst 19015 5 51 21969 19083
= 470 51
imp 1652 191
imp 1582 21972
spec 19076 168 19077
spec 21973 1 21974
= 7 349
imp 21976 89
all 21977
imp 21978 89
subst 11810 112 17 3841 12062
spec 92 168 3841
subst 21979 17 112 21980 21981
mp 1916 21975 21982
mp 1982 21983 3841
subst 6565 1 0 21984 7683
subst 21971 0 1 21985 20342
subst 21710 51 5 21970 21986
refl 8
law 21988
subst 21709 8 51 21987 21989
imp 21979 1241
= 1588 127
imp 1624 1298
imp 21993 89
imp 21994 89
imp 1268 21995
imp 21996 89
imp 21997 89
imp 21992 21998
imp 21999 89
imp 22000 89
all 22001
imp 22002 89
imp 22003 89
all 22004
imp 22005 89
imp 22006 89
all 22007
imp 22008 89
imp 22009 89
all 22010
imp 22011 89
imp 14276 22012
imp 22013 89
imp 21991 22014
imp 22015 89
= 387 193
refl 168
law 22018
subst 22017 17 112 21980 22019
spec 1911 168 3841
subst 22016 168 387 22020 22021
subst 19109 51 8 21990 22022
mp 2041 3841 22023
intro 22024
mp 21252 21708 22025
intro 22026
dne 22027
mp 2041 3841 22028
intro 22029
= 13 0
= 2 0
= 113 387
imp 22033 89
all 22034
imp 22035 89
imp 863 16863
imp 1470 22037
imp 108 14673
imp 19046 22039
all 22040
spec 125 387 3841
spec 22041 17 22042
spec 22038 168 22043
mp 1775 22044 3841
spec 102 17 3841
mp 22036 22045 22046
mp 1916 21975 22047
mp 1982 22048 3841
subst 6565 1 0 22049 7683
add0 0
law 22051
subst 22032 0 1 22050 22052
subst 22031 0 5 19084 22053
subst 21709 8 0 22054 21989
= 1654 5
imp 22056 89
all 22057
imp 22058 89
imp 22059 245
= 8 310
imp 22061 89
all 22062
imp 22063 89
= 247 313
imp 1695 426
imp 22066 89
imp 22067 89
imp 22065 22068
imp 22069 89
imp 22070 89
all 22071
imp 22072 89
imp 22073 89
all 22074
imp 22075 89
imp 22076 89
all 22077
imp 22078 89
imp 22079 89
all 22080
imp 22081 89
imp 22064 22082
imp 22083 89
imp 22060 22084
imp 22085 89
imp 22059 22086
spec 449 387 3841
spec 22087 168 22088
mp 1987 22089 19156
subst 19109 0 8 22055 22090
mp 2041 3841 22091
intro 22092
mp 16859 22030 22093
intro 22094
dne 22095
intro 22096
intro 22097
gen 22098
gen 22099
gen 22100
gen 22101
mp 2047 21251 22102
intro 22103
spec 1041 1 3841
imp 20401 1241
= 25 17
imp 22107 89
all 22108
imp 22109 89
= 1043 248
imp 1104 1298
imp 22112 89
imp 22113 89
imp 340 22114
imp 22115 89
imp 22116 89
imp 22111 22117
imp 22118 89
imp 22119 89
all 22120
imp 22121 89
imp 22122 89
all 22123
imp 22124 89
imp 22125 89
all 22126
imp 22127 89
imp 22128 89
all 22129
imp 22130 89
imp 22110 22131
imp 22132 89
imp 22106 22133
imp 22134 89
* 52 51
= 22136 1
= 14864 5
= 19178 17
= 1293 5
imp 22140 21744
imp 1351 22141
imp 1447 22142
imp 1447 22143
imp 22139 22144
= 19180 112
= 311 392
imp 22147 89
all 22148
imp 22149 89
+ 397 248
= 17 22151
imp 22152 89
all 22153
imp 22154 89
imp 22155 89
imp 22150 22156
imp 22157 89
imp 22158 89
imp 386 22159
imp 22160 89
imp 22161 89
imp 266 22162
imp 22163 89
imp 22164 89
all 22165
imp 22166 89
imp 22167 89
all 22168
imp 22169 89
= 350 392
imp 22171 89
all 22172
imp 22173 89
+ 397 127
= 17 22175
imp 22176 89
all 22177
imp 22178 89
imp 22179 89
imp 22174 22180
imp 22181 89
imp 22182 89
imp 386 22183
imp 22184 89
imp 22185 89
imp 266 22186
imp 22187 89
imp 22188 89
all 22189
imp 22190 89
imp 22191 89
all 22192
imp 22193 89
imp 21770 1241
imp 1548 1298
imp 22196 89
imp 22197 89
imp 1806 22198
imp 22199 89
imp 22200 89
imp 21776 22201
imp 22202 89
imp 22203 89
all 22204
imp 22205 89
imp 22206 89
all 22207
imp 22208 89
imp 22209 89
all 22210
imp 22211 89
imp 22212 89
all 22213
imp 22214 89
imp 21775 22215
imp 22216 89
imp 22195 22217
imp 22218 89
imp 1294 22219
imp 1351 22220
imp 22194 22221
imp 22170 22222
imp 22146 22223
all 22224
= 15988 127
imp 21825 1241
imp 2257 1298
imp 22228 89
imp 22229 89
imp 1513 22230
imp 22231 89
imp 22232 89
imp 21831 22233
imp 22234 89
imp 22235 89
all 22236
imp 22237 89
imp 22238 89
all 22239
imp 22240 89
imp 22241 89
all 22242
imp 22243 89
imp 22244 89
all 22245
imp 22246 89
imp 21830 22247
imp 22248 89
imp 22227 22249
imp 22250 89
imp 1294 22251
imp 1351 22252
imp 379 22253
imp 1268 22254
imp 22226 22255
all 22256
all 22257
= 11811 389
imp 22259 89
all 22260
imp 22261 89
imp 22262 1241
= 1114 389
imp 22264 89
all 22265
imp 22266 89
= 1119 341
imp 1194 1298
imp 22269 89
imp 22270 89
imp 15001 22271
imp 22272 89
imp 22273 89
imp 22268 22274
imp 22275 89
imp 22276 89
all 22277
imp 22278 89
imp 22279 89
all 22280
imp 22281 89
imp 22282 89
all 22283
imp 22284 89
imp 22285 89
all 22286
imp 22287 89
imp 22267 22288
imp 22289 89
imp 22263 22290
imp 22291 89
imp 1294 22292
imp 417 22293
imp 1104 22294
imp 340 22295
imp 22111 22296
all 22297
all 22298
all 22299
= 1107 351
imp 22301 89
all 22302
imp 22303 89
imp 22304 1112
= 3854 351
imp 22306 89
all 22307
imp 22308 89
= 3859 267
imp 1157 16554
imp 22311 89
imp 22312 89
imp 22310 22313
imp 22314 89
imp 22315 89
all 22316
imp 22317 89
imp 22318 89
all 22319
imp 22320 89
imp 22321 89
all 22322
imp 22323 89
imp 22324 89
all 22325
imp 22326 89
imp 22309 22327
imp 22328 89
imp 22305 22329
imp 22330 89
imp 1106 22331
imp 417 22332
imp 1830 22333
imp 1080 22334
imp 21720 22335
all 22336
all 22337
all 22338
all 22339
imp 1106 16210
imp 417 22341
imp 1104 22342
imp 1806 22343
imp 3561 22344
all 22345
all 22346
all 22347
all 22348
all 22349
spec 1235 5 3841
spec 22350 5 22351
spec 22340 51 22352
spec 22300 0 22353
spec 22258 1 22354
spec 22225 1 22355
spec 22145 51 22356
add0 5
law 22358
mp 22138 22357 22359
mp 997 22360 3841
mp 997 22361 3841
mp 469 22362 3841
* 5 51
* 22364 51
= 22365 1
spec 53 1 3841
= 22365 52
refl 22136
law 22369
subst 22368 52 1 22367 22370
subst 22366 52 1 22367 22371
mp 22137 22363 22372
mp 22135 3841 22373
intro 22374
gen 22375
mp 1040 22105 22376
intro 22377
dne 22378
gen 22379
mp 1912 22104 22380
intro 22381
= 127 112
= 248 127
= 389 248
* 389 193
* 248 193
= 22386 22387
* 351 193
= 22389 22386
= 351 389
imp 22390 22391
* 312 193
= 22393 221
= 312 5
imp 22394 22395
all 22396
spec 229 389 3841
spec 22397 248 22398
spec 22392 1 22399
= 8154 7775
* 351 586
= 22402 1
* 248 69
* 69 248
* 586 389
= 22406 1
* 389 586
= 1 22408
= 22408 1
= 22408 7775
refl 22404
law 22412
subst 22411 69 16524 17149 22413
subst 22410 16980 16966 17133 22414
subst 22409 22404 16966 22415 22413
= 22406 7856
refl 22405
law 22418
subst 22417 69 16524 17149 22419
subst 22407 17211 16966 17260 22420
subst 22407 16966 22404 22416 22421
= 1 22406
* 492 389
= 22424 127
imp 16587 22425
imp 18249 22426
imp 18387 22427
imp 18375 22428
imp 16670 22429
= 2453 248
imp 16187 22431
imp 1194 22432
imp 18445 22433
imp 18421 22434
imp 16713 22435
all 22436
imp 16725 8379
imp 16756 8447
imp 22439 89
imp 22440 89
imp 3444 22441
imp 22442 89
imp 22443 89
imp 16732 22444
imp 22445 89
imp 22446 89
all 22447
imp 22448 89
imp 22449 89
all 22450
imp 22451 89
imp 22452 89
all 22453
imp 22454 89
imp 22455 89
all 22456
imp 22457 89
imp 16730 22458
imp 22459 89
imp 22438 22460
imp 22461 89
imp 3920 17868
imp 3050 22463
imp 18479 22464
imp 22462 22465
all 22466
all 22467
imp 18490 8647
imp 18509 8694
imp 22470 89
imp 22471 89
imp 4278 22472
imp 22473 89
imp 22474 89
imp 18498 22475
imp 22476 89
imp 22477 89
all 22478
imp 22479 89
imp 22480 89
all 22481
imp 22482 89
imp 22483 89
all 22484
imp 22485 89
imp 22486 89
all 22487
imp 22488 89
imp 18496 22489
imp 22490 89
imp 22469 22491
imp 22492 89
imp 2452 17966
imp 15300 22494
imp 16604 22495
imp 22493 22496
all 22497
all 22498
all 22499
spec 18583 248 18625
spec 22500 127 22501
spec 22468 112 22502
spec 22437 17 22503
spec 22430 5 22504
mp 16628 22505 3841
mp 18330 22506 3841
mp 18249 22507 3841
mp 1806 22508 3841
mp 379 22509 3841
subst 22423 22405 112 22510 22419
subst 13967 22405 22404 22422 22511
subst 18753 112 22404 22512 18635
= 1 16953
subst 22514 16950 18640 18760 18758
= 22402 8154
* 389 69
refl 22517
law 22518
subst 22516 69 16524 17149 22519
subst 22403 18797 18640 18920 22520
subst 22403 18640 16950 22515 22521
subst 22403 16950 22404 22513 22522
subst 22401 69 193 3841 22523
mp 22388 22400 22524
mp 22385 3841 22525
intro 22526
gen 22527
mp 16887 16922 22528
intro 22529
dne 22530
mp 22384 3841 22531
intro 22532
gen 22533
mp 16880 16881 22534
intro 22535
dne 22536
mp 22383 3841 22537
intro 22538
gen 22539
mp 16873 16874 22540
intro 22541
dne 22542
mp 13966 3841 22543
intro 22544
gen 22545
mp 16873 16874 22546
intro 22547
dne 22548
mp 37 3841 22549
intro 22550
gen 22551
mp 1779 16868 22552
intro 22553
dne 22554
mp 104 3841 22555
intro 22556
spec 19042 1 19078
mp 1775 22558 3841
mp 1879 22559 3841
subst 6565 1 0 22560 7683
subst 6522 0 1 22561 19081
mp 104 3841 22562
intro 22563
mp 16859 22557 22564
intro 22565
dne 22566
intro 22567
intro 22568
gen 22569
gen 22570
gen 22571
gen 22572
mp 1885 22382 22573
intro 22574
mp 1742 3841 3841
intro 22576
intro 22577
mp 1765 3841 22578
intro 22579
dne 22580
mp 1741 22581 3841
intro 22582
intro 22583
gen 22584
gen 22585
gen 22586
mp 1771 22575 22587
intro 22588
imp 1378 483
all 22590
imp 1736 22591
all 22592
imp 1351 483
all 22594
ind 1736
spec 1353 1 3841
mp 1351 22597 3841
subst 6565 1 51 22598 7683
spec 474 0 3841
subst 483 51 1 22599 22600
intro 22601
gen 22602
mp 22595 22596 22603
imp 13556 306
all 22605
all 22606
imp 22607 13599
imp 22608 89
imp 22609 89
imp 266 22610
imp 22611 89
imp 22612 89
all 22613
imp 22614 89
imp 22615 89
all 22616
imp 22617 89
= 5 541
imp 22619 89
imp 417 22620
imp 22621 89
imp 22622 89
all 22623
imp 22624 89
imp 22618 22625
spec 1422 5 3841
spec 22626 1 22627
mp 1378 22628 3841
subst 19015 5 1413 3841 19083
= 470 387
imp 22631 89
all 22632
imp 22633 89
= 470 349
imp 22635 89
all 22636
imp 22637 89
= 470 796
imp 22639 89
all 22640
imp 22641 89
imp 483 22642
imp 22638 22643
spec 490 168 3841
spec 22644 1 22645
spec 474 17 3841
mp 22634 22646 22647
imp 417 483
spec 22649 1 3841
mp 1412 22650 3841
mp 483 22648 22651
subst 483 1413 5 22630 22652
intro 22653
mp 1414 3841 3841
intro 22655
intro 22656
mp 1416 3841 22657
intro 22658
dne 22659
mp 1414 22654 22660
intro 22661
mp 1412 3841 3841
intro 22663
intro 22664
mp 1416 3841 22665
intro 22666
dne 22667
mp 1412 22662 22668
intro 22669
mp 1417 22670 3841
mp 479 3841 22671
intro 22672
gen 22673
mp 1419 22629 22674
intro 22675
dne 22676
intro 22677
gen 22678
intro 22679
gen 22680
mp 22593 22604 22681
mp 1737 22589 22682
intro 22683
imp 21351 20835
imp 21006 20847
imp 22686 89
imp 22687 89
imp 14936 22688
imp 22689 89
imp 22690 89
imp 21358 22691
imp 22692 89
imp 22693 89
all 22694
imp 22695 89
imp 22696 89
all 22697
imp 22698 89
imp 22699 89
all 22700
imp 22701 89
imp 22702 89
all 22703
imp 22704 89
imp 21357 22705
imp 22706 89
imp 22685 22707
imp 22708 89
= 2702 0
imp 21457 22710
* 59 16629
= 22712 17
imp 22713 89
imp 417 22714
imp 22715 89
imp 22716 89
imp 17743 22717
imp 22718 89
imp 22719 89
imp 15102 22720
imp 22721 89
imp 22722 89
imp 21463 22723
imp 22724 89
imp 22725 89
all 22726
imp 22727 89
imp 22728 89
all 22729
imp 22730 89
imp 22731 89
all 22732
imp 22733 89
imp 22734 89
all 22735
imp 22736 89
imp 21462 22737
imp 22738 89
imp 22711 22739
imp 22740 89
imp 21557 20558
* 59 16671
= 22743 17
imp 22744 89
imp 417 22745
imp 22746 89
imp 22747 89
imp 17867 22748
imp 22749 89
imp 22750 89
imp 15238 22751
imp 22752 89
imp 22753 89
imp 21563 22754
imp 22755 89
imp 22756 89
all 22757
imp 22758 89
imp 22759 89
all 22760
imp 22761 89
imp 22762 89
all 22763
imp 22764 89
imp 22765 89
all 22766
imp 22767 89
imp 21562 22768
imp 22769 89
imp 22742 22770
imp 22771 89
* 310 1
* 391 22773
* 22774 247
= 22775 16959
+ 19948 1
= 22777 15112
imp 22778 89
all 22779
imp 22780 89
+ 15117 16956
= 17 22782
imp 22783 89
all 22784
imp 22785 89
imp 22786 89
imp 22781 22787
imp 22788 89
imp 22789 89
imp 15109 22790
imp 22791 89
imp 22792 89
imp 266 22793
imp 22794 89
imp 22795 89
all 22796
imp 22797 89
imp 22798 89
all 22799
imp 22800 89
+ 19974 1
= 22802 1933
imp 22803 89
all 22804
imp 22805 89
+ 1938 16957
= 17 22807
imp 22808 89
all 22809
imp 22810 89
imp 22811 89
imp 22806 22812
imp 22813 89
imp 22814 89
imp 1930 22815
imp 22816 89
imp 22817 89
imp 266 22818
imp 22819 89
imp 22820 89
all 22821
imp 22822 89
imp 22823 89
all 22824
imp 22825 89
+ 390 310
= 22827 352
+ 352 390
= 22829 313
= 388 1933
imp 22831 89
all 22832
imp 22833 89
+ 1938 112
= 17 22835
imp 22836 89
all 22837
imp 22838 89
imp 22839 89
imp 22834 22840
imp 22841 89
imp 22842 89
imp 1930 22843
imp 22844 89
imp 22845 89
imp 266 22846
imp 22847 89
imp 22848 89
all 22849
imp 22850 89
imp 22851 89
all 22852
imp 22853 89
* 16959 1
* 22855 1696
= 22856 16956
= 1696 0
imp 17445 22858
+ 341 312
* 59 22860
= 22861 17
imp 22862 89
imp 417 22863
imp 22864 89
imp 22865 89
imp 17476 22866
imp 22867 89
imp 22868 89
imp 3896 22869
imp 22870 89
imp 22871 89
imp 17452 22872
imp 22873 89
imp 22874 89
all 22875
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
imp 17450 22886
imp 22887 89
imp 22859 22888
imp 22889 89
imp 22857 22890
imp 22854 22891
imp 17412 22892
imp 17439 22893
imp 22830 22894
+ 313 352
= 22896 1053
= 388 1599
imp 22898 89
all 22899
imp 22900 89
+ 1604 112
= 17 22902
imp 22903 89
all 22904
imp 22905 89
imp 22906 89
imp 22901 22907
imp 22908 89
imp 22909 89
imp 1596 22910
imp 22911 89
imp 22912 89
imp 266 22913
imp 22914 89
imp 22915 89
all 22916
imp 22917 89
imp 22918 89
all 22919
imp 22920 89
= 20842 16957
= 16513 0
imp 17504 22923
+ 267 341
* 59 22925
= 22926 17
imp 22927 89
imp 417 22928
imp 22929 89
imp 22930 89
imp 17535 22931
imp 22932 89
imp 22933 89
imp 3992 22934
imp 22935 89
imp 22936 89
imp 17511 22937
imp 22938 89
imp 22939 89
all 22940
imp 22941 89
imp 22942 89
all 22943
imp 22944 89
imp 22945 89
all 22946
imp 22947 89
imp 22948 89
all 22949
imp 22950 89
imp 17509 22951
imp 22952 89
imp 22924 22953
imp 22954 89
imp 22922 22955
imp 22921 22956
imp 21006 22957
imp 17588 22958
imp 22897 22959
all 22960
+ 1053 313
= 22962 1521
= 388 1670
imp 22964 89
all 22965
imp 22966 89
+ 1675 112
= 17 22968
imp 22969 89
all 22970
imp 22971 89
imp 22972 89
imp 22967 22973
imp 22974 89
imp 22975 89
imp 1667 22976
imp 22977 89
imp 22978 89
imp 266 22979
imp 22980 89
imp 22981 89
all 22982
imp 22983 89
imp 22984 89
all 22985
imp 22986 89
= 16629 0
imp 17601 22988
+ 1045 267
* 59 22990
= 22991 17
imp 22992 89
imp 417 22993
imp 22994 89
imp 22995 89
imp 17666 22996
imp 22997 89
imp 22998 89
imp 17642 22999
imp 23000 89
imp 23001 89
imp 17608 23002
imp 23003 89
imp 23004 89
all 23005
imp 23006 89
imp 23007 89
all 23008
imp 23009 89
imp 23010 89
all 23011
imp 23012 89
imp 23013 89
all 23014
imp 23015 89
imp 17606 23016
imp 23017 89
imp 22989 23018
imp 23019 89
imp 22713 23020
imp 22987 23021
imp 17743 23022
imp 15102 23023
imp 22963 23024
all 23025
all 23026
= 16671 0
imp 17755 23028
+ 1166 1045
* 59 23030
= 23031 17
imp 23032 89
imp 417 23033
imp 23034 89
imp 23035 89
imp 17817 23036
imp 23037 89
imp 23038 89
imp 17793 23039
imp 23040 89
imp 23041 89
imp 17762 23042
imp 23043 89
imp 23044 89
all 23045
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
imp 17760 23056
imp 23057 89
imp 23029 23058
imp 23059 89
imp 22744 23060
imp 417 23061
imp 17867 23062
imp 15238 23063
imp 21563 23064
all 23065
all 23066
all 23067
imp 17879 1112
imp 17941 1200
imp 23070 89
imp 23071 89
imp 17917 23072
imp 23073 89
imp 23074 89
imp 17886 23075
imp 23076 89
imp 23077 89
all 23078
imp 23079 89
imp 23080 89
all 23081
imp 23082 89
imp 23083 89
all 23084
imp 23085 89
imp 23086 89
all 23087
imp 23088 89
imp 17884 23089
imp 23090 89
imp 23069 23091
imp 23092 89
imp 1106 23093
imp 417 23094
imp 17476 23095
imp 3896 23096
imp 17452 23097
all 23098
all 23099
all 23100
all 23101
= 17974 389
imp 23103 89
all 23104
imp 23105 89
imp 23106 1112
= 1114 2425
imp 23108 89
all 23109
imp 23110 89
= 1119 3861
imp 18016 1203
imp 23113 89
imp 23114 89
imp 23112 23115
imp 23116 89
imp 23117 89
all 23118
imp 23119 89
imp 23120 89
all 23121
imp 23122 89
imp 23123 89
all 23124
imp 23125 89
imp 23126 89
all 23127
imp 23128 89
imp 23111 23129
imp 23130 89
imp 23107 23131
imp 23132 89
imp 1106 23133
imp 417 23134
imp 1104 23135
imp 3992 23136
imp 3957 23137
all 23138
all 23139
all 23140
all 23141
all 23142
spec 1235 352 3841
spec 23143 390 23144
spec 23102 247 23145
spec 23068 310 23146
spec 23027 16959 23147
spec 22961 391 23148
spec 22895 22773 23149
= 22829 1
+ 390 248
s 23152
+ 352 389
s 23154
= 23155 193
refl 23153
law 23157
subst 23156 23152 351 3841 23158
+ 51 16151
+ 51 23160
= 1 23155
= 23155 1
+ 23160 51
+ 51 16216
+ 23165 51
= 23166 1
+ 16151 51
+ 51 23168
+ 16216 51
+ 51 23170
= 23171 470
= 23170 1
+ 248 15858
+ 389 470
+ 51 1114
= 23175 23176
+ 351 8
+ 5 3854
= 23178 23179
all 23180
spec 34 248 3841
spec 23181 51 23182
spec 23177 389 23183
+ 248 14685
+ 389 17172
= 23186 1114
+ 1 351
= 3854 23188
spec 15 389 3841
spec 23189 51 23190
refl 23185
law 23192
subst 23187 14685 15858 23191 23193
+ 16216 1
+ 389 3854
= 23195 23196
+ 8152 1
= 23198 23178
all 23199
spec 23 248 3841
spec 23200 389 23201
spec 23197 51 23202
subst 23173 23185 23174 23194 23203
subst 23173 23174 23160 23184 23204
refl 23169
law 23206
subst 23172 23168 23160 23205 23207
+ 23165 1
+ 51 23195
= 23209 23210
spec 18225 16151 18226
spec 23211 51 23212
subst 23167 23169 23161 23208 23213
s 23160
= 1 23166
+ 23160 0
s 23217
+ 23165 0
s 23219
= 23220 193
add0 23160
law 23222
refl 23218
law 23224
subst 23221 23217 23160 23223 23225
addS 23160 0
law 23227
subst 23167 23218 23215 23226 23228
refl 23164
law 23230
subst 23216 23164 23215 23229 23231
= 23154 1
+ 15858 248
+ 17156 389
= 23235 1
+ 51 16513
+ 51 16629
= 23238 470
spec 23189 248 23190
refl 23237
law 23241
subst 23239 16513 16151 23240 23242
+ 17156 1
+ 51 3854
= 23244 23245
spec 18225 389 18226
spec 23246 248 23247
subst 23236 23237 23160 23243 23248
= 23154 15827
= 352 1
= 1 17172
= 17172 1
= 17180 193
add0 389
law 23255
refl 15835
law 23257
subst 23254 15834 389 23256 23258
addS 389 0
law 23260
subst 23253 15835 390 23259 23261
refl 14685
law 23263
subst 23252 14685 390 23262 23264
subst 23251 14685 15858 23191 23265
refl 23152
law 23267
subst 23250 390 15858 23266 23268
subst 23233 23234 23160 23249 23269
subst 23156 23152 23160 23270 23158
subst 23163 23215 23164 23232 23271
subst 23163 23164 23161 23214 23272
subst 23162 23153 23161 23273 23158
+ 15858 15824
+ 17156 15858
= 23276 1
+ 389 15824
+ 51 23278
+ 351 15858
+ 51 23280
= 23281 470
= 23280 1
+ 351 470
= 23284 23245
+ 312 8
+ 5 2354
= 23286 23287
all 23288
spec 34 389 3841
spec 23289 51 23290
spec 23285 248 23291
subst 23283 23237 23160 23243 23292
refl 23279
law 23294
subst 23282 23278 23160 23293 23295
spec 23246 15824 23247
subst 23277 23279 23161 23296 23297
+ 15858 310
+ 17156 390
= 23300 23244
refl 23299
law 23302
subst 23301 310 15824 15846 23303
+ 1 390
= 22829 23305
refl 22827
law 23307
subst 23306 390 15858 23266 23308
subst 23151 23299 23275 23304 23309
subst 23151 23275 23161 23298 23310
subst 23151 23161 23153 23274 23311
subst 23151 23153 352 23159 23312
mp 22828 23150 23313
mp 17412 23314 18323
* 1521 112
s 23316
+ 23317 1
= 23318 1599
imp 23319 89
all 23320
imp 23321 89
+ 1604 23316
= 17 23323
imp 23324 89
all 23325
imp 23326 89
imp 23327 89
imp 23322 23328
imp 23329 89
imp 23330 89
imp 1596 23331
imp 23332 89
imp 23333 89
imp 266 23334
imp 23335 89
imp 23336 89
all 23337
imp 23338 89
imp 23339 89
all 23340
imp 23341 89
imp 16252 23342
spec 1037 389 3841
spec 23343 5 23344
mp 1830 23345 3841
mp 22826 23315 23346
* 1053 112
s 23348
+ 23349 1
= 23350 1933
imp 23351 89
all 23352
imp 23353 89
+ 1938 23348
= 17 23355
imp 23356 89
all 23357
imp 23358 89
imp 23359 89
imp 23354 23360
imp 23361 89
imp 23362 89
imp 1930 23363
imp 23364 89
imp 23365 89
imp 266 23366
imp 23367 89
imp 23368 89
all 23369
imp 23370 89
imp 23371 89
all 23372
imp 23373 89
imp 16187 23374
spec 1037 248 3841
spec 23375 1 23376
mp 16587 23377 3841
mp 22801 23347 23378
* 16959 391
* 23380 1696
= 23381 1
* 5 22773
* 23383 127
* 390 23384
* 391 1
* 23386 112
* 310 23387
+ 23385 23388
* 17 391
* 23390 248
* 352 23391
* 16960 127
* 390 23393
+ 23392 23394
= 23395 1
* 390 17
+ 23397 14082
* 352 112
+ 23399 14437
* 193 112
= 23400 23401
= 1 312
= 1 23154
subst 23404 23152 351 3841 23268
refl 351
law 23406
subst 23403 351 23152 23405 23407
= 23400 1
+ 16965 11714
+ 17 23410
+ 17 23411
* 23153 17
* 23155 112
= 1 23414
= 23414 1
* 23161 17
+ 51 23165
* 23418 112
= 23419 1
* 23160 17
+ 14168 23421
* 23165 112
+ 14565 23423
= 23424 1
+ 17 23421
+ 112 23423
= 23427 113
= 23423 1
* 16151 17
+ 14168 23430
* 16216 112
+ 14565 23432
= 23433 1
+ 17 23430
+ 112 23432
= 23436 113
= 23432 1
+ 17011 11728
+ 17013 11730
= 23440 1
+ 16965 11728
+ 16988 11730
+ 16988 1
= 23443 23444
refl 23442
law 23446
subst 23445 11728 11714 11735 23447
+ 1 11730
= 23440 23449
refl 23439
law 23451
subst 23450 17011 16965 17016 23452
subst 23441 23442 23410 23448 23453
* 16216 1
+ 7775 8154
= 23455 23456
spec 8157 389 8158
spec 23457 17 23458
subst 23438 23439 23410 23454 23459
refl 23435
law 23461
subst 23437 23430 23410 23460 23462
+ 1 23432
= 23433 23464
refl 23431
law 23466
subst 23465 14168 17 17360 23467
subst 23434 23435 23411 23463 23468
* 23165 1
+ 55 23455
= 23470 23471
spec 7976 16151 7977
spec 23472 17 23473
subst 23429 23431 23411 23469 23474
refl 23426
law 23476
subst 23428 23421 23411 23475 23477
+ 1 23423
= 23424 23479
refl 23422
law 23481
subst 23480 14168 17 17360 23482
subst 23425 23426 23412 23478 23483
* 23418 1
+ 55 23470
= 23485 23486
spec 7976 23160 7977
spec 23487 17 23488
subst 23420 23422 23412 23484 23489
= 23414 3782
refl 23413
law 23492
subst 23491 23153 23161 23273 23493
subst 23416 23417 23412 23490 23494
subst 23415 23413 23412 23495 23493
+ 17 11714
+ 17 16965
+ 23497 23498
+ 112 11716
+ 112 16988
+ 23500 23501
= 23502 1
+ 11714 23498
+ 17 23504
+ 11716 23501
+ 112 23506
= 23507 113
= 23506 1
+ 11714 16965
+ 17 23510
+ 11716 16988
+ 112 23512
= 23513 113
+ 11716 1
+ 1 11716
= 23515 23516
spec 15 11714 3841
spec 23517 16965 23518
refl 23511
law 23520
subst 23514 23510 23410 23519 23521
+ 11716 113
+ 112 23515
= 23523 23524
* 127 312
+ 23526 8
+ 23526 1
+ 5 23528
= 23527 23529
all 23530
spec 34 11714 3841
spec 23531 17 23532
spec 23525 16965 23533
subst 23509 23511 23411 23522 23534
refl 23505
law 23536
subst 23508 23504 23411 23535 23537
+ 23500 1
= 23539 23524
+ 14694 1
+ 127 8
= 23541 23542
all 23543
spec 23 17 3841
spec 23544 11714 23545
spec 23540 23498 23546
subst 23503 23505 23412 23538 23547
+ 23497 14082
+ 23500 14437
= 23550 23539
= 14437 1
* 15824 17
* 15858 112
= 23554 1
+ 14168 17011
+ 14565 17013
= 23557 1
+ 17 17011
+ 112 17013
= 23560 113
refl 23559
law 23562
subst 23561 17011 16965 17016 23563
+ 1 17013
= 23557 23565
refl 23556
law 23567
subst 23566 14168 17 17360 23568
subst 23558 23559 23498 23564 23569
spec 15883 17 15884
subst 23555 23556 23498 23570 23571
= 14437 3782
refl 14082
law 23574
subst 23573 310 15824 15846 23575
subst 23552 23553 23498 23572 23576
refl 23549
law 23578
subst 23551 14082 23498 23577 23579
+ 1 14437
= 23400 23581
= 23399 1
* 15858 17
* 17156 112
= 23585 1
+ 14168 11728
+ 14565 11730
= 23588 1
+ 17 11728
+ 112 11730
= 23591 113
refl 23590
law 23593
subst 23592 11728 11714 11735 23594
= 23588 23449
refl 23587
law 23597
subst 23596 14168 17 17360 23598
subst 23589 23590 23497 23595 23599
* 17156 1
+ 55 8154
= 23601 23602
spec 7976 389 7977
spec 23603 17 23604
subst 23586 23587 23497 23600 23605
= 23399 3782
refl 23397
law 23608
subst 23607 390 15858 23266 23609
subst 23583 23584 23497 23606 23610
refl 23398
law 23612
subst 23582 23397 23497 23611 23613
subst 23409 23549 23499 23580 23614
subst 23409 23499 23412 23548 23615
subst 23409 23412 23413 23496 23616
subst 23402 23152 351 23408 23617
* 352 1
+ 23619 23394
= 23620 23400
= 1 23391
+ 389 310
= 23623 351
+ 351 390
= 23625 312
* 70 248
= 23627 112
imp 22854 23628
imp 1806 23629
imp 18249 23630
imp 23626 23631
imp 16628 23632
+ 312 352
= 23634 341
= 2532 127
imp 22921 23636
imp 2257 23637
imp 18387 23638
imp 23635 23639
imp 16670 23640
all 23641
+ 341 313
= 23643 267
imp 22987 2454
imp 1194 23645
imp 1157 23646
imp 23644 23647
imp 16713 23648
all 23649
all 23650
imp 417 1196
imp 3920 23652
imp 3050 23653
imp 15449 23654
imp 22462 23655
all 23656
all 23657
all 23658
imp 18490 1112
imp 18509 1200
imp 23661 89
imp 23662 89
imp 4278 23663
imp 23664 89
imp 23665 89
imp 18498 23666
imp 23667 89
imp 23668 89
all 23669
imp 23670 89
imp 23671 89
all 23672
imp 23673 89
imp 23674 89
all 23675
imp 23676 89
imp 23677 89
all 23678
imp 23679 89
imp 18496 23680
imp 23681 89
imp 23660 23682
imp 23683 89
imp 2452 1453
imp 15300 23685
imp 16604 23686
imp 23684 23687
all 23688
all 23689
all 23690
all 23691
= 4354 389
imp 23693 89
all 23694
imp 23695 89
imp 23696 1112
= 1114 1158
imp 23698 89
all 23699
imp 23700 89
= 1119 2562
imp 4388 1203
imp 23703 89
imp 23704 89
imp 23702 23705
imp 23706 89
imp 23707 89
all 23708
imp 23709 89
imp 23710 89
all 23711
imp 23712 89
imp 23713 89
all 23714
imp 23715 89
imp 23716 89
all 23717
imp 23718 89
imp 23701 23719
imp 23720 89
imp 23697 23721
imp 23722 89
= 1043 1129
imp 2233 1454
imp 23724 23725
imp 23723 23726
all 23727
all 23728
all 23729
all 23730
all 23731
spec 1463 351 3841
spec 23732 389 23733
spec 23692 127 23734
spec 23659 310 23735
spec 23651 17 23736
spec 23642 5 23737
spec 23633 22773 23738
mp 16575 23739 3841
= 23625 1
subst 23404 23152 23160 23270 23268
= 23625 3854
refl 23623
law 23744
subst 23743 310 15824 15846 23745
subst 23741 23278 23160 23293 23746
subst 23741 23160 23152 23742 23747
subst 23741 23152 351 3841 23748
mp 23624 23740 23749
mp 1806 23750 3841
mp 1830 23751 3841
mp 22801 23752 23378
refl 23384
law 23754
subst 23622 23384 17 23753 23755
* 390 1
+ 23399 23757
= 23758 23400
= 1 23393
= 23152 351
imp 21522 2377
imp 17867 2458
imp 23763 89
imp 23764 89
imp 3050 23765
imp 23766 89
imp 23767 89
imp 21529 23768
imp 23769 89
imp 23770 89
all 23771
imp 23772 89
imp 23773 89
all 23774
imp 23775 89
imp 23776 89
all 23777
imp 23778 89
imp 23779 89
all 23780
imp 23781 89
imp 21527 23782
imp 23783 89
imp 23762 23784
imp 23785 89
= 3829 313
imp 23787 89
all 23788
imp 23789 89
imp 23790 1112
= 3016 341
imp 23792 89
all 23793
imp 23794 89
= 17451 1166
imp 17476 1200
imp 23797 89
imp 23798 89
imp 15300 23799
imp 23800 89
imp 23801 89
imp 23796 23802
imp 23803 89
imp 23804 89
all 23805
imp 23806 89
imp 23807 89
all 23808
imp 23809 89
imp 23810 89
all 23811
imp 23812 89
imp 23813 89
all 23814
imp 23815 89
imp 23795 23816
imp 23817 89
imp 23791 23818
imp 23819 89
= 23154 312
* 22855 127
= 23822 112
imp 16187 23823
imp 17412 23824
imp 18249 23825
imp 23821 23826
imp 23820 23827
= 2184 1053
imp 23829 89
all 23830
imp 23831 89
imp 23832 10892
= 3829 267
imp 23834 89
all 23835
imp 23836 89
= 17510 1129
imp 17535 10904
imp 23839 89
imp 23840 89
imp 2233 23841
imp 23842 89
imp 23843 89
imp 23838 23844
imp 23845 89
imp 23846 89
all 23847
imp 23848 89
imp 23849 89
all 23850
imp 23851 89
imp 23852 89
all 23853
imp 23854 89
imp 23855 89
all 23856
imp 23857 89
imp 23837 23858
imp 23859 89
imp 23833 23860
imp 23861 89
+ 313 351
= 23863 341
imp 16252 16253
imp 21006 23865
imp 18387 23866
imp 23864 23867
imp 23862 23868
all 23869
= 8719 1521
imp 23871 89
all 23872
imp 23873 89
imp 23874 10933
= 2184 1045
imp 23876 89
all 23877
imp 23878 89
= 17607 1158
imp 17666 10945
imp 23881 89
imp 23882 89
imp 16386 23883
imp 23884 89
imp 23885 89
imp 23880 23886
imp 23887 89
imp 23888 89
all 23889
imp 23890 89
imp 23891 89
all 23892
imp 23893 89
imp 23894 89
all 23895
imp 23896 89
imp 23897 89
all 23898
imp 23899 89
imp 23879 23900
imp 23901 89
imp 23875 23902
imp 23903 89
+ 1053 312
= 23905 267
imp 16307 2533
imp 17743 23907
imp 1157 23908
imp 23906 23909
imp 23904 23910
all 23911
all 23912
= 3407 1486
imp 23914 89
all 23915
imp 23916 89
imp 23917 8305
= 8719 1166
imp 23919 89
all 23920
imp 23921 89
= 17761 1121
imp 17817 8348
imp 23924 89
imp 23925 89
imp 3444 23926
imp 23927 89
imp 23928 89
imp 23923 23929
imp 23930 89
imp 23931 89
all 23932
imp 23933 89
imp 23934 89
all 23935
imp 23936 89
imp 23937 89
all 23938
imp 23939 89
imp 23940 89
all 23941
imp 23942 89
imp 23922 23943
imp 23944 89
imp 23918 23945
imp 23946 89
imp 17867 16714
imp 3050 23948
imp 21529 23949
imp 23947 23950
all 23951
all 23952
all 23953
= 4244 1167
imp 23955 89
all 23956
imp 23957 89
imp 23958 1112
= 3407 1129
imp 23960 89
all 23961
imp 23962 89
= 17885 2205
imp 4278 23072
imp 23965 89
imp 23966 89
imp 23964 23967
imp 23968 89
imp 23969 89
all 23970
imp 23971 89
imp 23972 89
all 23973
imp 23974 89
imp 23975 89
all 23976
imp 23977 89
imp 23978 89
all 23979
imp 23980 89
imp 23963 23981
imp 23982 89
imp 23959 23983
imp 23984 89
imp 17476 1453
imp 15300 23986
imp 23796 23987
imp 23985 23988
all 23989
all 23990
all 23991
all 23992
spec 23732 390 23733
spec 23993 112 23994
spec 23954 248 23995
spec 23913 17 23996
spec 23870 391 23997
spec 23828 1 23998
mp 23786 23999 3841
mp 23761 24000 3841
mp 1806 24001 3841
mp 22826 24002 23346
mp 16587 24003 3841
refl 23387
law 24005
subst 23760 23387 17 24004 24006
subst 23759 17 23387 24007 23613
subst 23621 17 23384 23756 24008
subst 23396 23398 16959 23618 24009
* 5 2117
* 1 24011
* 112 7716
* 5 24013
* 1 24014
* 5 16988
* 1 24016
* 1 20242
* 5 7712
* 1 24019
* 127 7716
* 5 24021
* 1 24022
* 5 15899
* 1 24024
+ 24023 24025
+ 24020 24026
+ 24018 24027
+ 24017 24028
+ 24015 24029
+ 24012 24030
+ 16810 24031
= 1 23395
+ 24015 24017
+ 24012 24034
+ 16810 24035
+ 24028 24036
* 17 7716
* 5 24038
* 248 8083
* 17 24040
* 5 24041
+ 24042 16969
+ 24039 24043
+ 16966 24044
* 5 19453
* 17 15899
* 5 24047
* 127 8083
* 17 24049
* 5 24050
* 127 351
* 17 24052
* 5 24053
+ 24051 24054
+ 24048 24055
+ 24046 24056
+ 24045 24057
= 24058 1
+ 24017 24027
+ 24015 24060
+ 24012 24061
+ 16810 24062
+ 24018 24063
+ 24054 24044
+ 24051 24065
+ 24048 24066
+ 24046 24067
+ 16966 24068
= 24069 1
+ 24018 24062
+ 16810 24071
+ 16966 24067
+ 24046 24073
+ 24046 1
= 24074 24075
= 24073 1
+ 24018 24061
+ 24012 24078
+ 16966 24066
+ 24048 24080
+ 24048 1
= 24081 24082
= 24080 1
+ 24018 24060
+ 24015 24085
+ 16966 24065
+ 24051 24087
+ 24051 1
= 24088 24089
+ 24054 1
+ 16966 24091
+ 16966 1
+ 24054 24093
= 24092 24094
+ 16989 8
+ 5 16991
= 24096 24097
all 24098
spec 34 24018 3841
spec 24099 24017 24100
spec 24095 24027 24101
refl 24086
law 24103
subst 24090 24085 24029 24102 24104
+ 16966 24089
+ 24051 24093
= 24106 24107
spec 24099 24015 24100
spec 24108 24060 24109
subst 24084 24086 24030 24105 24110
refl 24079
law 24112
subst 24083 24078 24030 24111 24113
+ 16966 24082
+ 24048 24093
= 24115 24116
spec 24099 24012 24100
spec 24117 24061 24118
subst 24077 24079 24031 24114 24119
refl 24072
law 24121
subst 24076 24071 24031 24120 24122
+ 16966 24075
+ 24046 24093
= 24124 24125
spec 24099 16810 24100
spec 24126 24062 24127
subst 24070 24072 24032 24123 24128
+ 24027 24036
+ 24018 24130
+ 24044 24057
+ 16966 24132
= 24133 24093
= 24132 1
+ 24017 24026
+ 24015 24136
+ 24012 24137
+ 16810 24138
+ 24020 24139
+ 24054 24043
+ 24051 24141
+ 24048 24142
+ 24046 24143
+ 24039 24144
= 24145 1
+ 24020 24138
+ 16810 24147
+ 24039 24143
+ 24046 24149
= 24150 24075
= 24149 1
+ 24020 24137
+ 24012 24153
+ 24039 24142
+ 24048 24155
= 24156 24082
= 24155 1
+ 24020 24136
+ 24015 24159
+ 24039 24141
+ 24051 24161
= 24162 24089
+ 24039 24091
+ 24039 1
+ 24054 24165
= 24164 24166
* 112 8083
* 17 24168
+ 24169 8
+ 24169 1
+ 5 24171
= 24170 24172
all 24173
spec 34 24020 3841
spec 24174 24017 24175
spec 24167 24026 24176
refl 24160
law 24178
subst 24163 24159 24060 24177 24179
+ 24039 24089
+ 24051 24165
= 24181 24182
spec 24174 24015 24175
spec 24183 24136 24184
subst 24158 24160 24061 24180 24185
refl 24154
law 24187
subst 24157 24153 24061 24186 24188
+ 24039 24082
+ 24048 24165
= 24190 24191
spec 24174 24012 24175
spec 24192 24137 24193
subst 24152 24154 24062 24189 24194
refl 24148
law 24196
subst 24151 24147 24062 24195 24197
+ 24039 24075
+ 24046 24165
= 24199 24200
spec 24174 16810 24175
spec 24201 24138 24202
subst 24146 24148 24063 24198 24203
+ 24026 24036
+ 24020 24205
+ 24043 24057
+ 24039 24207
= 24208 24165
= 24207 1
+ 24017 24025
+ 24015 24211
+ 24012 24212
+ 16810 24213
+ 24023 24214
+ 24054 16969
+ 24051 24216
+ 24048 24217
+ 24046 24218
+ 24042 24219
= 24220 1
+ 24023 24213
+ 16810 24222
+ 24042 24218
+ 24046 24224
= 24225 24075
= 24224 1
+ 24023 24212
+ 24012 24228
+ 24042 24217
+ 24048 24230
= 24231 24082
= 24230 1
+ 24023 24211
+ 24015 24234
+ 24042 24216
+ 24051 24236
= 24237 24089
+ 24042 24091
+ 24042 1
+ 24054 24240
= 24239 24241
* 112 11614
* 17 24243
+ 24244 8
+ 24244 1
+ 5 24246
= 24245 24247
all 24248
spec 34 24023 3841
spec 24249 24017 24250
spec 24242 24025 24251
refl 24235
law 24253
subst 24238 24234 24136 24252 24254
+ 24042 24089
+ 24051 24240
= 24256 24257
spec 24249 24015 24250
spec 24258 24211 24259
subst 24233 24235 24137 24255 24260
refl 24229
law 24262
subst 24232 24228 24137 24261 24263
+ 24042 24082
+ 24048 24240
= 24265 24266
spec 24249 24012 24250
spec 24267 24212 24268
subst 24227 24229 24138 24264 24269
refl 24223
law 24271
subst 24226 24222 24138 24270 24272
+ 24042 24075
+ 24046 24240
= 24274 24275
spec 24249 16810 24250
spec 24276 24213 24277
subst 24221 24223 24139 24273 24278
+ 24025 24036
+ 24023 24280
+ 16969 24057
+ 24042 24282
= 24283 24240
= 24282 1
+ 24025 24035
+ 16810 24286
+ 16969 24056
+ 24046 24288
= 24289 24075
= 24288 1
+ 24025 24034
+ 24012 24292
+ 16969 24055
+ 24048 24294
= 24295 24082
= 24294 1
+ 24025 24017
+ 24015 24298
+ 16969 24054
+ 24051 24300
= 24301 24089
+ 16969 1
+ 1 16969
= 24303 24304
spec 15 24025 3841
spec 24305 24017 24306
refl 24299
law 24308
subst 24302 24298 24211 24307 24309
+ 16969 24089
+ 24051 24303
= 24311 24312
* 112 11653
* 17 24314
+ 24315 8
+ 24315 1
+ 5 24317
= 24316 24318
all 24319
spec 34 24025 3841
spec 24320 24015 24321
spec 24313 24017 24322
subst 24297 24299 24212 24310 24323
refl 24293
law 24325
subst 24296 24292 24212 24324 24326
+ 16969 24082
+ 24048 24303
= 24328 24329
spec 24320 24012 24321
spec 24330 24034 24331
subst 24291 24293 24213 24327 24332
refl 24287
law 24334
subst 24290 24286 24213 24333 24335
+ 16969 24075
+ 24046 24303
= 24337 24338
spec 24320 16810 24321
spec 24339 24035 24340
subst 24285 24287 24214 24336 24341
refl 24281
law 24343
subst 24284 24280 24214 24342 24344
+ 24043 1
+ 24042 24303
= 24346 24347
+ 24244 5
+ 24349 1
= 24350 24245
all 24351
spec 23 24023 3841
spec 24352 24025 24353
spec 24348 24036 24354
subst 24210 24281 24215 24345 24355
subst 24210 24215 24139 24279 24356
refl 24206
law 24358
subst 24209 24205 24139 24357 24359
+ 24044 1
+ 24039 24346
= 24361 24362
+ 24169 5
+ 24364 1
= 24365 24170
all 24366
spec 23 24020 3841
spec 24367 24026 24368
spec 24363 24036 24369
subst 24135 24206 24140 24360 24370
subst 24135 24140 24063 24204 24371
refl 24131
law 24373
subst 24134 24130 24063 24372 24374
+ 24045 1
+ 16966 24361
= 24376 24377
+ 16989 5
+ 24379 1
= 24380 24096
all 24381
spec 23 24018 3841
spec 24382 24027 24383
spec 24378 24036 24384
subst 24059 24131 24064 24375 24385
subst 24059 24064 24032 24129 24386
+ 24028 23388
+ 24045 23394
= 24389 24376
= 23394 1
+ 16810 24017
* 15824 24392
+ 24046 24054
* 15858 24394
= 24395 1
+ 24012 24015
+ 24392 24397
+ 24048 24051
+ 24394 24399
= 24400 1
+ 24017 24397
+ 16810 24402
+ 24054 24399
+ 24046 24404
= 24405 24075
= 24404 1
+ 24017 24015
+ 24012 24408
+ 24054 24051
+ 24048 24410
= 24411 24082
+ 1 24054
= 24091 24413
spec 15 24017 3841
spec 24414 24015 24415
refl 24409
law 24417
subst 24412 24408 24034 24416 24418
+ 24054 24082
+ 24048 24091
= 24420 24421
* 248 312
* 112 24423
* 17 24424
+ 24425 8
+ 24425 1
+ 5 24427
= 24426 24428
all 24429
spec 34 24017 3841
spec 24430 24012 24431
spec 24422 24015 24432
subst 24407 24409 24035 24419 24433
refl 24403
law 24435
subst 24406 24402 24035 24434 24436
+ 24394 1
+ 24046 24091
= 24438 24439
* 17 2117
+ 24441 5
+ 24442 1
+ 24441 8
= 24443 24444
all 24445
spec 23 16810 3841
spec 24446 24017 24447
spec 24440 24397 24448
subst 24401 24403 24036 24437 24449
* 51 24392
* 248 24392
+ 24451 24452
* 51 24394
* 389 24394
+ 24454 24455
= 24456 1
+ 24392 24452
+ 24394 24455
= 24459 24438
= 24455 1
* 248 16810
* 248 24017
+ 24462 24463
* 389 24046
* 389 24054
+ 24465 24466
= 24467 1
+ 24012 24463
+ 24048 24466
= 24470 24082
= 24466 1
* 248 24016
* 1 24473
* 389 24053
* 5 24475
= 24476 59
= 24475 1
* 248 16988
* 5 24479
* 389 24052
* 17 24481
= 24482 70
= 24481 1
* 2117 389
* 15899 1
* 127 7775
= 24486 24487
* 15912 1
* 248 59
= 24489 24490
all 24491
spec 86 112 3841
spec 24492 248 24493
spec 24488 389 24494
* 15861 389
* 15864 351
= 24497 10753
refl 24496
law 24499
subst 24498 15861 2117 15870 24500
= 1 24497
* 15864 1
* 389 15908
= 24503 24504
spec 7756 112 7757
spec 24505 389 24506
subst 24502 24496 24479 24507 24500
subst 24484 24496 24485 24501 24508
subst 24484 24485 24013 24495 24509
refl 24480
law 24511
subst 24483 24479 24013 24510 24512
* 2053 16988
spec 17035 16988 17041
* 15912 16988
* 11728 24052
* 1 24052
= 24517 24518
refl 24516
law 24520
subst 24519 15912 2053 17047 24521
= 1 24517
spec 17054 16988 17055
subst 24523 24516 24473 24524 24521
subst 24478 24516 24514 24522 24525
subst 24478 24514 24480 24515 24526
subst 24478 24480 24014 24513 24527
refl 24474
law 24529
subst 24477 24473 24014 24528 24530
* 8162 24016
* 3708 1
* 5 7775
= 24533 24534
spec 85 248 16817
spec 24535 24016 24536
* 7744 24016
* 7798 24053
* 1 24053
= 24539 24540
spec 7934 1 7935
refl 24538
law 24543
subst 24541 7744 8162 24542 24544
= 1 24539
spec 7756 1 7757
spec 7801 24016 24547
subst 24546 24538 24463 24548 24544
subst 24472 24538 24532 24545 24549
subst 24472 24532 24474 24537 24550
subst 24472 24474 24015 24531 24551
refl 24469
law 24553
subst 24471 24463 24015 24552 24554
+ 1 24466
= 24467 24556
= 24465 1
* 248 16809
* 1 24559
* 389 19453
* 5 24561
= 24562 59
= 24561 1
* 5 15861
* 17 15864
= 24566 70
refl 24565
law 24568
subst 24567 15861 2117 15870 24569
* 2053 112
spec 17035 112 17041
* 15912 112
* 11728 127
= 24574 13704
refl 24573
law 24576
subst 24575 15912 2053 17047 24577
= 1 24574
spec 17054 112 17055
subst 24579 24573 24559 24580 24577
subst 24564 24573 24571 24578 24581
subst 24564 24571 24565 24572 24582
subst 24564 24565 24011 24570 24583
refl 24560
law 24585
subst 24563 24559 24011 24584 24586
* 8162 16809
spec 24535 16809 24536
* 7744 16809
* 7798 19453
* 1 19453
= 24591 24592
refl 24590
law 24594
subst 24593 7744 8162 24542 24595
= 1 24591
spec 7801 16809 24547
subst 24597 24590 24462 24598 24595
subst 24558 24590 24588 24596 24599
subst 24558 24588 24560 24589 24600
subst 24558 24560 24012 24587 24601
refl 24464
law 24603
subst 24557 24462 24012 24602 24604
subst 24468 24469 24397 24555 24605
* 389 24075
+ 24465 7775
= 24607 24608
spec 10783 16810 10784
spec 24609 24017 24610
subst 24461 24464 24397 24606 24611
refl 24458
law 24613
subst 24460 24452 24397 24612 24614
+ 1 24455
= 24456 24616
= 24454 1
* 51 16810
* 51 24017
+ 24619 24620
* 51 24046
* 51 24054
+ 24622 24623
= 24624 1
+ 16810 24620
+ 24046 24623
= 24627 24075
spec 56 24017 3841
refl 24626
law 24630
subst 24628 24620 24017 24629 24631
+ 1 24623
= 24624 24633
spec 56 16810 3841
refl 24621
law 24636
subst 24634 24619 16810 24635 24637
subst 24625 24626 24392 24632 24638
* 51 24075
+ 24622 55
= 24640 24641
* 51 8
+ 252 55
= 24643 24644
all 24645
spec 74 51 3841
spec 24646 16810 24647
spec 24642 24017 24648
subst 24618 24621 24392 24639 24649
refl 24453
law 24651
subst 24617 24451 24392 24650 24652
subst 24457 24458 24398 24615 24653
spec 15883 24392 15884
subst 24396 24453 24398 24654 24655
subst 24396 24398 24036 24450 24656
* 15824 23387
* 15858 23393
= 24659 15881
= 23393 1
* 1 3708
+ 64 24662
* 24663 112
* 17206 127
= 24665 1
* 24662 112
+ 16147 24667
* 16994 127
+ 16525 24669
= 24670 1
+ 16810 24667
+ 24046 24669
= 24673 24075
= 24669 1
* 3708 112
* 1 24676
* 11709 127
* 5 24678
= 24679 59
= 24678 1
* 5 17013
* 351 127
* 17 24683
= 24684 70
spec 11733 112 11734
refl 24682
law 24687
subst 24685 17013 16988 24686 24688
spec 18838 112 18839
subst 24681 24682 24016 24689 24690
refl 24677
law 24692
subst 24680 24676 24016 24691 24693
* 16994 1
* 5 18836
= 24695 24696
spec 85 3708 16817
spec 24697 112 24698
subst 24675 24677 24017 24694 24699
refl 24672
law 24701
subst 24674 24667 24017 24700 24702
+ 1 24669
= 24670 24704
refl 24668
law 24706
subst 24705 16147 16810 16819 24707
subst 24671 24672 24392 24703 24708
* 17206 1
+ 16814 24695
= 24710 24711
+ 16977 5
* 24713 1
+ 17256 59
= 24714 24715
all 24716
spec 80 64 3841
spec 24717 24662 24718
spec 24712 112 24719
subst 24666 24668 24392 24709 24720
= 23393 13704
= 16960 1
+ 5 3708
* 24724 1
= 17282 1
+ 59 24533
= 17287 1
+ 64 24533
+ 16524 1
= 17291 24730
= 17286 1
* 5 7856
= 17296 1
* 64 389
spec 16816 389 16818
= 17301 10753
refl 2532
law 24738
subst 24737 59 64 16824 24739
= 1 17301
spec 17039 1 17040
spec 84 389 24742
subst 24741 2532 24733 24743 24739
subst 24734 2532 24735 24740 24744
subst 24734 24735 24662 24736 24745
= 17315 70
spec 11733 1 11734
refl 24534
law 24749
subst 24747 7775 7856 24748 24750
spec 18838 1 18839
subst 24732 24534 24733 24751 24752
subst 24732 24733 24662 24746 24753
refl 24729
law 24755
subst 24731 24533 24662 24754 24756
+ 1 17286
= 17287 24758
refl 24727
law 24760
subst 24759 59 64 16824 24761
subst 24728 24729 24663 24757 24762
* 17281 1
+ 70 18836
= 24764 24765
* 135 1
+ 492 59
= 24767 24768
all 24769
spec 80 5 3841
spec 24770 3708 24771
spec 24766 1 24772
subst 24726 24727 24663 24763 24773
= 16960 64
= 16959 1
* 15858 5
= 17346 1
+ 252 7798
= 17349 1
+ 5 7798
= 17352 25
refl 24781
law 24783
subst 24782 7798 3708 18845 24784
+ 1 11748
= 17349 24786
spec 56 5 3841
refl 24779
law 24789
subst 24787 252 5 24788 24790
subst 24780 24781 24724 24785 24791
spec 23603 5 23604
subst 24778 24779 24724 24792 24793
= 16959 16821
refl 391
law 24796
subst 24795 390 15858 23266 24797
subst 24776 24777 24724 24794 24798
refl 23386
law 24800
subst 24775 391 24724 24799 24801
subst 24723 24725 24663 24774 24802
subst 24722 23386 24663 24803 24006
subst 24661 24664 24392 24721 24804
refl 24658
law 24806
subst 24660 23387 24392 24805 24807
* 1 23393
= 23394 24809
refl 23388
law 24811
subst 24810 310 15824 15846 24812
subst 24391 24658 24393 24808 24813
subst 24391 24393 24036 24657 24814
refl 24388
law 24816
subst 24390 23388 24036 24815 24817
+ 1 23394
= 23395 24819
= 23392 1
+ 24018 24020
* 15858 24822
+ 16966 24039
* 17156 24824
= 24825 1
+ 24822 24026
+ 24824 1
+ 16966 24165
= 24828 24829
spec 24382 24020 24383
spec 24830 24026 24831
* 51 24822
* 389 24822
+ 24833 24834
* 51 24824
* 351 24824
+ 24836 24837
= 24838 1
+ 24822 24834
+ 24824 24837
= 24841 24828
= 24837 1
+ 24025 24023
spec 24305 24023 24306
* 389 24018
* 389 24020
+ 24846 24847
* 351 16966
* 351 24039
+ 24849 24850
= 24851 1
+ 24025 24847
+ 16969 24850
= 24854 24303
= 24850 1
* 389 24019
* 1 24857
* 351 24038
* 5 24859
= 24860 59
= 24859 1
* 389 7712
* 5 24863
* 351 7716
* 17 24865
= 24866 70
= 24865 1
* 127 6559
* 248 6523
= 24870 7744
spec 11733 248 11734
refl 24869
law 24873
subst 24871 6559 7716 24872 24874
* 15899 248
* 16967 1
* 248 8154
= 24877 24878
spec 7802 389 7803
spec 24879 248 24880
* 15864 248
* 17228 389
= 24883 7856
spec 11733 127 11734
refl 24882
law 24886
subst 24884 15864 15899 24885 24887
= 1 24883
* 17228 1
* 351 7744
= 24890 24891
spec 11646 127 11647
spec 24892 248 24893
subst 24889 24882 24863 24894 24887
subst 24868 24882 24876 24888 24895
subst 24868 24876 24869 24881 24896
subst 24868 24869 24021 24875 24897
refl 24864
law 24899
subst 24867 24863 24021 24898 24900
* 3708 7712
spec 18838 7712 18839
* 7798 7712
* 11748 7716
* 1 7716
= 24905 24906
refl 24904
law 24908
subst 24907 7798 3708 18845 24909
= 1 24905
spec 18852 7712 18853
subst 24911 24904 24857 24912 24909
subst 24862 24904 24902 24910 24913
subst 24862 24902 24864 24903 24914
subst 24862 24864 24022 24901 24915
refl 24858
law 24917
subst 24861 24857 24022 24916 24918
* 7856 24019
* 2084 1
* 5 8154
= 24921 24922
spec 85 389 16817
spec 24923 24019 24924
* 7775 24019
* 7752 24038
* 1 24038
= 24927 24928
refl 24926
law 24930
subst 24929 7775 7856 24748 24931
= 1 24927
spec 11646 1 11647
spec 7755 24019 24934
subst 24933 24926 24847 24935 24931
subst 24856 24926 24920 24932 24936
subst 24856 24920 24858 24925 24937
subst 24856 24858 24023 24919 24938
refl 24853
law 24940
subst 24855 24847 24023 24939 24941
+ 1 24850
= 24851 24943
= 24849 1
* 389 20242
* 1 24946
* 351 16965
* 5 24948
= 24949 59
= 24948 1
* 5 15864
= 17229 70
refl 24952
law 24954
subst 24953 15864 15899 24885 24955
* 3708 127
spec 18838 127 18839
* 7798 127
* 11748 248
= 24960 8162
refl 24959
law 24962
subst 24961 7798 3708 18845 24963
= 1 24960
spec 18852 127 18853
subst 24965 24959 24946 24966 24963
subst 24951 24959 24957 24964 24967
subst 24951 24957 24952 24958 24968
subst 24951 24952 24024 24956 24969
refl 24947
law 24971
subst 24950 24946 24024 24970 24972
* 7856 20242
spec 24923 20242 24924
* 7775 20242
* 7752 16965
* 1 16965
= 24977 24978
refl 24976
law 24980
subst 24979 7775 7856 24748 24981
= 1 24977
spec 7755 20242 24934
subst 24983 24976 24846 24984 24981
subst 24945 24976 24974 24982 24985
subst 24945 24974 24947 24975 24986
subst 24945 24947 24025 24973 24987
refl 24848
law 24989
subst 24944 24846 24025 24988 24990
subst 24852 24853 24844 24942 24991
* 351 24093
+ 24849 8154
= 24993 24994
* 312 8
+ 11642 11052
= 24996 24997
all 24998
spec 74 389 3841
spec 24999 24018 25000
spec 24995 24020 25001
subst 24843 24848 24844 24992 25002
subst 24843 24844 24026 24845 25003
refl 24840
law 25005
subst 24842 24834 24026 25004 25006
+ 1 24837
= 24838 25008
= 24836 1
* 51 24018
* 51 24020
+ 25011 25012
* 51 16966
* 51 24039
+ 25014 25015
= 25016 1
+ 24018 25012
+ 16966 25015
= 25019 24093
spec 56 24020 3841
refl 25018
law 25022
subst 25020 25012 24020 25021 25023
+ 1 25015
= 25016 25025
spec 56 24018 3841
refl 25013
law 25028
subst 25026 25011 24018 25027 25029
subst 25017 25018 24822 25024 25030
* 51 24093
+ 25014 55
= 25032 25033
spec 24646 24018 24647
spec 25034 24020 25035
subst 25010 25013 24822 25031 25036
refl 24835
law 25038
subst 25009 24833 24822 25037 25039
subst 24839 24840 24827 25007 25040
spec 23603 24822 23604
subst 24826 24835 24827 25041 25042
subst 24826 24827 24028 24832 25043
* 15858 23384
* 17156 23391
= 25046 23601
= 23391 1
* 1 2053
+ 64 25049
* 25050 127
+ 16524 18640
* 25052 248
= 25053 1
* 64 127
* 25049 127
+ 25055 25056
* 18640 248
+ 17211 25058
= 25059 1
+ 24018 25056
+ 16966 25058
= 25062 24093
= 25058 1
* 2053 127
* 1 25065
* 11714 248
* 5 25067
= 25068 59
= 25067 1
* 5 6555
* 17 6559
= 25072 70
refl 25071
law 25074
subst 25073 6555 7712 7936 25075
spec 17035 127 17041
subst 25070 25071 24019 25076 25077
refl 25066
law 25079
subst 25069 25065 24019 25078 25080
* 18640 1
* 5 17033
= 25082 25083
spec 85 2053 16817
spec 25084 127 25085
subst 25064 25066 24020 25081 25086
refl 25061
law 25088
subst 25063 25056 24020 25087 25089
+ 1 25058
= 25059 25091
spec 16816 127 16818
refl 25057
law 25094
subst 25092 25055 24018 25093 25095
subst 25060 25061 24822 25090 25096
* 25052 1
+ 16814 25082
= 25098 25099
spec 24717 25049 24718
spec 25100 127 25101
subst 25054 25057 24822 25097 25102
= 23391 8162
= 23390 1
+ 1 8162
* 5 25106
* 17 24724
= 25108 1
* 5 8162
+ 59 25110
* 17 3708
+ 69 25112
= 25113 1
+ 64 25110
+ 16524 25112
= 25116 24730
= 25112 1
* 64 248
spec 16816 248 16818
= 16950 7856
refl 1549
law 25122
subst 25121 59 64 16824 25123
= 1 16950
spec 84 248 24742
subst 25125 1549 25110 25126 25123
subst 25118 1549 25119 25124 25127
subst 25118 25119 25049 25120 25128
refl 25115
law 25130
subst 25117 25110 25049 25129 25131
+ 1 25112
= 25113 25133
refl 25111
law 25135
subst 25134 59 64 16824 25136
subst 25114 25115 25050 25132 25137
* 112 8
+ 148 492
= 25139 25140
all 25141
spec 74 5 3841
spec 25142 1 25143
spec 72 8162 25144
subst 25109 25111 25050 25138 25145
= 23390 70
= 391 1
* 15824 1
= 24777 1
+ 55 7744
= 24779 1
+ 1 7744
= 24781 8
refl 25153
law 25155
subst 25154 7744 8162 24542 25156
+ 1 7798
= 24779 25158
spec 56 1 3841
refl 25151
law 25161
subst 25159 55 1 25160 25162
subst 25152 25153 25106 25157 25163
spec 15883 1 15884
subst 25150 25151 25106 25164 25165
= 391 64
refl 22773
law 25168
subst 25167 310 15824 15846 25169
subst 25148 25149 25106 25166 25170
refl 23383
law 25172
subst 25147 22773 25106 25171 25173
subst 25105 25107 25050 25146 25174
subst 25104 23383 25050 25175 23755
subst 25048 25051 24822 25103 25176
refl 25045
law 25178
subst 25047 23384 24822 25177 25179
* 1 23391
= 23392 25181
refl 23385
law 25183
subst 25182 390 15858 23266 25184
subst 24821 25045 24823 25180 25185
subst 24821 24823 24028 25044 25186
refl 23389
law 25188
subst 24820 23385 24028 25187 25189
subst 23396 24388 24037 24818 25190
subst 23396 24037 24032 24387 25191
subst 24033 23389 24032 25192 25189
* 5 7716
* 1 25194
+ 25195 24662
+ 25049 25196
+ 64 25197
+ 112 127
* 25198 25199
* 5 11603
+ 25201 16994
+ 18640 25202
+ 16524 25203
* 25204 16149
= 25205 1
+ 16810 24018
+ 25207 24062
+ 24046 16966
+ 25209 24067
= 25210 1
+ 25209 1
= 25212 24125
spec 24446 24018 24447
spec 25213 24062 25214
subst 25211 24072 24032 24123 25215
* 64 25199
* 25197 25199
+ 25217 25218
* 16524 16149
* 25203 16149
+ 25220 25221
= 25222 1
+ 25207 25218
+ 25209 25221
= 25225 25212
= 25221 1
+ 24012 24020
+ 25228 24137
+ 24048 24039
+ 25230 24142
= 25231 1
+ 25230 1
= 25233 24191
* 112 16967
* 17 25235
+ 25236 5
+ 25237 1
+ 25236 8
= 25238 25239
all 25240
spec 23 24012 3841
spec 25241 24020 25242
spec 25234 24137 25243
subst 25232 24154 24062 24189 25244
* 25049 25199
* 25196 25199
+ 25246 25247
* 18640 16149
* 25202 16149
+ 25249 25250
= 25251 1
+ 25228 25247
+ 25230 25250
= 25254 25233
= 25250 1
+ 24015 24023
+ 25257 24211
+ 24051 24042
+ 25259 24216
= 25260 1
+ 25259 1
= 25262 24257
* 248 6536
* 112 25264
* 17 25265
+ 25266 5
+ 25267 1
+ 25266 8
= 25268 25269
all 25270
spec 23 24015 3841
spec 25271 24023 25272
spec 25263 24211 25273
subst 25261 24235 24137 24255 25274
* 25195 25199
* 24662 25199
+ 25276 25277
* 25201 16149
* 16994 16149
+ 25279 25280
= 25281 1
+ 25257 25277
+ 25259 25280
= 25284 25262
= 25280 1
* 24662 127
+ 24667 25287
+ 24669 17212
= 25289 1
+ 24017 25287
+ 24054 17212
= 25292 24091
= 17212 1
* 1 24957
= 17223 59
= 17222 1
subst 25297 24952 24024 24956 24958
refl 25295
law 25299
subst 25296 24957 24024 25298 25300
spec 24697 127 24698
subst 25294 25295 24025 25301 25302
refl 25291
law 25304
subst 25293 25287 24025 25303 25305
+ 1 17212
= 25289 25307
refl 25288
law 25309
subst 25308 24667 24017 24700 25310
subst 25290 25291 24211 25306 25311
* 16994 128
+ 24669 24695
= 25313 25314
* 16996 8
* 16996 5
+ 25317 17245
= 25316 25318
all 25319
spec 74 24662 3841
spec 25320 112 25321
spec 25315 127 25322
subst 25286 25288 24211 25312 25323
refl 25283
law 25325
subst 25285 25277 24211 25324 25326
+ 1 25280
= 25281 25328
= 25279 1
* 25195 112
* 25195 127
+ 25331 25332
* 25201 127
* 25201 248
+ 25334 25335
= 25336 1
+ 24015 25332
+ 24051 25335
= 25339 24089
= 25335 1
* 25194 127
* 1 25342
* 11603 248
* 5 25344
= 25345 59
= 25344 1
* 7716 127
* 5 25348
* 8083 248
* 17 25350
= 25351 70
= 25350 1
* 248 15899
* 389 16967
= 25355 1
* 7712 389
spec 8073 389 8074
* 6555 389
* 6559 351
= 25360 10753
refl 25359
law 25362
subst 25361 6555 7712 7936 25363
= 1 25360
spec 8125 389 8126
subst 25365 25359 25354 25366 25363
subst 25356 25359 25357 25364 25367
subst 25356 25357 24021 25358 25368
* 248 15864
* 389 17228
= 25371 7775
refl 25370
law 25373
subst 25372 15864 15899 24885 25374
* 389 8154
= 8086 25376
spec 7756 389 7757
spec 25377 127 25378
subst 25353 25370 25354 25375 25379
subst 25353 25354 24021 25369 25380
refl 25349
law 25382
subst 25352 25348 24021 25381 25383
* 11603 1
* 17 8086
= 25385 25386
spec 17039 7716 17040
spec 25387 127 25388
subst 25347 25349 24022 25384 25389
refl 25343
law 25391
subst 25346 25342 24022 25390 25392
* 25201 1
* 5 25385
= 25394 25395
spec 85 25194 16817
spec 25396 127 25397
subst 25341 25343 24023 25393 25398
refl 25338
law 25400
subst 25340 25332 24023 25399 25401
+ 1 25335
= 25336 25403
= 25334 1
* 25194 112
* 1 25406
* 11603 127
* 5 25408
= 25409 59
= 25408 1
* 7716 112
* 5 25412
* 8083 127
* 17 25414
= 25415 70
= 25414 1
* 248 17013
* 389 24683
= 25419 7775
refl 25418
law 25421
subst 25420 17013 16988 24686 25422
spec 25377 112 25378
subst 25417 25418 24479 25423 25424
subst 25417 24479 24013 24510 25425
refl 25413
law 25427
subst 25416 25412 24013 25426 25428
spec 25387 112 25388
subst 25411 25413 24014 25429 25430
refl 25407
law 25432
subst 25410 25406 24014 25431 25433
spec 25396 112 25397
subst 25405 25407 24015 25434 25435
refl 25333
law 25437
subst 25404 25331 24015 25436 25438
subst 25337 25338 25257 25402 25439
* 25201 128
+ 25334 25394
= 25441 25442
* 17 11609
* 25444 8
* 25444 5
* 25444 1
+ 25446 25447
= 25445 25448
all 25449
spec 74 25195 3841
spec 25450 112 25451
spec 25443 127 25452
subst 25330 25333 25257 25440 25453
refl 25278
law 25455
subst 25329 25276 25257 25454 25456
subst 25282 25283 25258 25327 25457
* 25202 1
+ 25394 24695
= 25459 25460
+ 25444 5
* 25462 1
+ 25447 59
= 25463 25464
all 25465
spec 80 25195 3841
spec 25466 24662 25467
spec 25461 25199 25468
subst 25256 25278 25258 25458 25469
subst 25256 25258 24137 25275 25470
refl 25253
law 25472
subst 25255 25247 24137 25471 25473
+ 1 25250
= 25251 25475
= 25249 1
* 25049 112
+ 25478 25056
* 18640 127
+ 25480 25058
= 25481 1
+ 24012 25056
+ 24048 25058
= 25484 24082
refl 25483
law 25486
subst 25485 25056 24020 25087 25487
= 25481 25091
= 25480 1
* 1 24571
* 11714 127
* 5 25492
= 25493 59
= 25492 1
subst 25495 24565 24011 24570 24572
refl 25491
law 25497
subst 25494 24571 24011 25496 25498
spec 25084 112 25085
subst 25490 25491 24012 25499 25500
refl 25479
law 25502
subst 25489 25478 24012 25501 25503
subst 25482 25483 25228 25488 25504
* 18640 128
+ 25480 25082
= 25506 25507
* 18647 8
* 18647 5
* 18647 1
+ 25510 25511
= 25509 25512
all 25513
spec 74 25049 3841
spec 25514 112 25515
spec 25508 127 25516
subst 25477 25479 25228 25505 25517
refl 25248
law 25519
subst 25476 25246 25228 25518 25520
subst 25252 25253 25229 25474 25521
* 25203 1
+ 25082 25459
= 25523 25524
+ 18647 5
* 25526 1
+ 25511 59
= 25527 25528
all 25529
spec 80 25049 3841
spec 25530 25196 25531
spec 25525 25199 25532
subst 25227 25248 25229 25522 25533
subst 25227 25229 24062 25245 25534
refl 25224
law 25536
subst 25226 25218 24062 25535 25537
+ 1 25221
= 25222 25539
= 25220 1
+ 16147 25055
+ 16525 17211
= 25543 1
+ 16810 25055
+ 24046 17211
= 25546 24075
refl 25545
law 25548
subst 25547 25055 24018 25093 25549
+ 1 17211
= 25543 25551
refl 25542
law 25553
subst 25552 16147 16810 16819 25554
subst 25544 25545 25207 25550 25555
* 16524 128
+ 16525 16814
= 25557 25558
* 16977 8
* 16977 5
+ 25561 17256
= 25560 25562
all 25563
spec 74 64 3841
spec 25564 112 25565
spec 25559 127 25566
subst 25541 25542 25207 25556 25567
refl 25219
law 25569
subst 25540 25217 25207 25568 25570
subst 25223 25224 25208 25538 25571
* 25204 1
+ 16814 25523
= 25573 25574
spec 24717 25197 24718
spec 25575 25199 25576
subst 25206 25219 25208 25572 25577
subst 25206 25208 24032 25216 25578
* 25198 247
* 25204 1696
= 25581 25573
spec 14814 112 14815
refl 25580
law 25584
subst 25582 247 25199 25583 25585
* 1 1696
= 23381 25587
= 23380 1
* 24724 25106
* 17281 24724
= 25591 1
+ 25050 25196
+ 25052 1
+ 18640 1
+ 16524 25595
= 25594 25596
+ 24713 1
+ 16977 8
= 25598 25599
all 25600
spec 23 64 3841
spec 25601 25049 25602
spec 25597 25196 25603
* 3708 25106
+ 25107 25605
* 11709 24724
+ 25108 25607
= 25608 1
+ 25050 25605
+ 25052 25607
= 25611 25594
= 25607 1
+ 24662 25195
+ 16994 1
+ 1 16994
= 25615 25616
spec 15 24662 3841
spec 25617 25195 25618
* 3708 8162
+ 24533 25620
* 11709 3708
+ 17286 25622
= 25623 1
+ 24662 25620
+ 16994 25622
= 25626 25615
= 25622 1
* 5 24906
* 5 8083
* 17 25630
= 25631 1
* 64 7716
spec 16816 7716 16818
* 59 7716
* 69 8083
* 1 8083
= 25636 25637
refl 25635
law 25639
subst 25638 59 64 16824 25640
= 1 25636
spec 84 7716 24742
subst 25642 25635 25629 25643 25640
subst 25632 25635 25633 25641 25644
subst 25632 25633 25195 25634 25645
* 389 8162
* 5 25647
* 351 3708
* 17 25649
= 25650 70
= 25649 1
* 5 6523
= 25653 59
refl 7940
law 25655
subst 25654 6559 7716 24872 25656
* 7856 248
spec 24923 248 24924
* 7775 248
* 7752 389
= 25661 7856
refl 25660
law 25663
subst 25662 7775 7856 24748 25664
= 1 25661
spec 7755 248 24934
subst 25666 25660 25647 25667 25664
subst 25652 25660 25658 25665 25668
subst 25652 25658 7940 25659 25669
subst 25652 7940 24906 25657 25670
refl 25648
law 25672
subst 25651 25647 24906 25671 25673
spec 18838 8162 18839
subst 25628 25648 25629 25674 25675
subst 25628 25629 25195 25646 25676
refl 25625
law 25678
subst 25627 25620 25195 25677 25679
+ 1 25622
= 25623 25681
refl 25621
law 25683
subst 25682 24533 24662 24754 25684
subst 25624 25625 25614 25680 25685
* 11709 8
+ 17286 18836
= 25687 25688
* 11711 8
* 11711 5
+ 25691 17236
= 25690 25692
all 25693
spec 74 3708 3841
spec 25694 1 25695
spec 25689 8162 25696
subst 25613 25621 25614 25686 25697
subst 25613 25614 25196 25619 25698
refl 25610
law 25700
subst 25612 25605 25196 25699 25701
+ 1 25607
= 25608 25703
refl 25606
law 25705
subst 25704 25107 25050 25146 25706
subst 25609 25610 25593 25702 25707
spec 24766 25106 24772
subst 25592 25606 25593 25708 25709
subst 25592 25593 25198 25604 25710
* 24724 22773
* 17281 391
= 25713 24764
refl 25712
law 25715
subst 25714 22773 25106 25171 25716
* 1 391
= 23380 25718
refl 22774
law 25720
subst 25719 391 24724 24799 25721
subst 25589 25712 25590 25717 25722
subst 25589 25590 25198 25711 25723
refl 22775
law 25725
subst 25588 22774 25198 25724 25726
subst 23382 25580 25200 25586 25727
subst 23382 25200 24032 25579 25728
subst 23382 24032 23389 25193 25729
subst 23382 23389 16959 24010 25730
mp 22776 23379 25731
mp 22772 3841 25732
intro 25733
gen 25734
mp 16873 16874 25735
intro 25736
dne 25737
mp 22741 3841 25738
intro 25739
gen 25740
mp 16873 16874 25741
intro 25742
dne 25743
mp 22709 3841 25744
intro 25745
gen 25746
mp 16873 16874 25747
intro 25748
dne 25749
intro 25750
intro 25751
intro 25752
gen 25753
gen 25754
gen 25755
gen 25756
gen 25757
mp 1734 22684 25758
intro 25759
mp 1221 3841 3841
intro 25761
intro 25762
mp 1223 3841 25763
intro 25764
dne 25765
spec 1116 112 3841
mp 1044 25767 3841
intro 25768
mp 1118 25766 25769
= 22405 112
= 22406 127
* 127 112
* 25773 351
= 25774 248
* 6555 312
= 25776 389
* 6559 341
= 25778 1
= 3829 1132
imp 25780 89
all 25781
imp 25782 89
+ 1137 341
= 17 25784
imp 25785 89
all 25786
imp 25787 89
imp 25788 89
imp 25783 25789
imp 25790 89
imp 25791 89
imp 1128 25792
imp 25793 89
imp 25794 89
imp 266 25795
imp 25796 89
imp 25797 89
all 25798
imp 25799 89
imp 25800 89
all 25801
imp 25802 89
= 2184 2427
imp 25804 89
all 25805
imp 25806 89
+ 2432 267
= 17 25808
imp 25809 89
all 25810
imp 25811 89
imp 25812 89
imp 25807 25813
imp 25814 89
imp 25815 89
imp 2424 25816
imp 25817 89
imp 25818 89
imp 266 25819
imp 25820 89
imp 25821 89
all 25822
imp 25823 89
imp 25824 89
all 25825
imp 25826 89
imp 9009 89
imp 2424 25828
imp 25829 89
imp 25830 89
imp 266 25831
imp 25832 89
imp 25833 89
all 25834
imp 25835 89
imp 25836 89
all 25837
imp 25838 89
imp 25839 11531
imp 25827 25840
imp 9419 89
imp 15276 25842
imp 25843 89
imp 25844 89
imp 266 25845
imp 25846 89
imp 25847 89
all 25848
imp 25849 89
imp 25850 89
all 25851
imp 25852 89
imp 25853 104
imp 16397 25854
all 25855
spec 1451 267 3841
spec 25856 389 25857
spec 25841 17 25858
mp 25803 25859 3841
mp 1157 25860 3841
subst 11482 389 17 25861 11597
* 8162 341
= 25863 112
= 3016 1169
imp 25865 89
all 25866
imp 25867 89
+ 1174 312
= 17 25869
imp 25870 89
all 25871
imp 25872 89
imp 25873 89
imp 25868 25874
imp 25875 89
imp 25876 89
imp 1165 25877
imp 25878 89
imp 25879 89
imp 266 25880
imp 25881 89
imp 25882 89
all 25883
imp 25884 89
imp 25885 89
all 25886
imp 25887 89
imp 6862 89
imp 1128 25889
imp 25890 89
imp 25891 89
imp 266 25892
imp 25893 89
imp 25894 89
all 25895
imp 25896 89
imp 25897 89
all 25898
imp 25899 89
= 389 1
imp 25900 25901
imp 25803 25902
imp 25839 104
imp 2452 25904
all 25905
spec 1451 341 3841
spec 25906 248 25907
spec 25903 5 25908
mp 25888 25909 3841
mp 1194 25910 3841
subst 14784 248 5 25911 14790
* 70 341
= 25913 112
= 1 248
= 1107 1523
imp 25916 89
all 25917
imp 25918 89
+ 1528 351
= 17 25920
imp 25921 89
all 25922
imp 25923 89
imp 25924 89
imp 25919 25925
imp 25926 89
imp 25927 89
imp 1520 25928
imp 25929 89
imp 25930 89
imp 266 25931
imp 25932 89
imp 25933 89
all 25934
imp 25935 89
imp 25936 89
all 25937
imp 25938 89
= 3016 1488
imp 25940 89
all 25941
imp 25942 89
+ 1493 312
= 17 25944
imp 25945 89
all 25946
imp 25947 89
imp 25948 89
imp 25943 25949
imp 25950 89
imp 25951 89
imp 1485 25952
imp 25953 89
imp 25954 89
imp 266 25955
imp 25956 89
imp 25957 89
all 25958
imp 25959 89
imp 25960 89
all 25961
imp 25962 89
= 248 1
imp 16307 25964
imp 25963 25965
imp 18260 104
imp 1194 25967
all 25968
spec 1451 351 3841
spec 25969 127 25970
spec 25966 1 25971
mp 25939 25972 3841
imp 744 306
all 25974
all 25975
s 3542
= 350 25977
imp 25978 89
all 25979
imp 25980 89
* 1 25977
+ 25982 127
= 17 25983
imp 25984 89
all 25985
imp 25986 89
imp 25987 89
imp 25981 25988
imp 25989 89
imp 25990 89
imp 25976 25991
imp 25992 89
imp 25993 89
imp 266 25994
imp 25995 89
imp 25996 89
all 25997
imp 25998 89
imp 25999 89
all 26000
imp 26001 89
+ 341 351
= 1119 26003
= 14792 17173
= 127 312
imp 26005 26006
= 14813 13
= 248 5
imp 26008 26009
all 26010
spec 46 112 3841
spec 26011 351 26012
spec 26007 341 26013
+ 267 127
= 26015 1
+ 267 312
= 1 26017
refl 26003
law 26019
subst 26018 26003 267 3841 26020
subst 26016 267 26003 26021 3841
mp 26004 26014 26022
subst 26002 112 351 26023 3841
mp 16252 25973 26024
refl 127
law 26026
subst 25915 127 1 26025 26027
subst 25914 1 127 26028 3841
subst 25864 5 248 25912 26029
subst 25779 17 389 25862 26030
intro 26031
mp 1196 3841 3841
intro 26033
intro 26034
mp 1198 3841 26035
intro 26036
dne 26037
mp 1196 26032 26038
intro 26039
mp 417 3841 3841
intro 26041
intro 26042
mp 1198 3841 26043
intro 26044
dne 26045
mp 417 26040 26046
intro 26047
mp 1199 3841 3841
intro 26049
intro 26050
mp 1201 3841 26051
intro 26052
dne 26053
mp 1199 26048 26054
intro 26055
mp 1194 3841 3841
intro 26057
intro 26058
mp 1201 3841 26059
intro 26060
dne 26061
mp 1194 26056 26062
intro 26063
mp 1202 3841 3841
intro 26065
intro 26066
mp 1204 3841 26067
intro 26068
dne 26069
mp 1202 26064 26070
intro 26071
mp 1157 3841 3841
intro 26073
intro 26074
mp 1204 3841 26075
intro 26076
dne 26077
mp 1157 26072 26078
intro 26079
mp 1205 3841 3841
intro 26081
intro 26082
mp 1207 3841 26083
intro 26084
dne 26085
mp 1205 26080 26086
intro 26087
mp 1120 3841 3841
intro 26089
intro 26090
mp 1207 3841 26091
intro 26092
dne 26093
mp 1120 26088 26094
intro 26095
mp 1208 26096 3841
mp 25777 3841 26097
intro 26098
gen 26099
mp 1210 3841 26100
intro 26101
dne 26102
mp 25775 3841 26103
intro 26104
gen 26105
mp 1213 3841 26106
intro 26107
dne 26108
mp 25772 3841 26109
intro 26110
gen 26111
mp 1216 3841 26112
intro 26113
dne 26114
mp 25771 3841 26115
intro 26116
gen 26117
mp 1219 25770 26118
intro 26119
dne 26120
intro 26121
intro 26122
intro 26123
intro 26124
intro 26125
gen 26126
gen 26127
gen 26128
gen 26129
gen 26130
gen 26131
gen 26132
mp 1464 25760 26133
intro 26134
imp 22607 13575
imp 26136 89
imp 26137 89
imp 266 26138
imp 26139 89
imp 26140 89
all 26141
imp 26142 89
imp 26143 89
all 26144
imp 26145 89
imp 22618 104
imp 26146 26147
all 26148
all 26149
imp 1451 26150
all 26151
imp 1351 104
imp 1292 26153
all 26154
all 26155
ind 1451
spec 1353 5 3841
mp 1292 26158 3841
subst 6522 51 1 22599 26159
intro 26160
intro 26161
gen 26162
gen 26163
mp 26156 26157 26164
= 17 541
imp 26166 89
imp 417 26167
imp 26168 89
imp 26169 89
all 26170
imp 13714 306
all 26172
all 26173
imp 26174 13734
imp 26175 89
imp 26176 89
imp 266 26177
imp 26178 89
imp 26179 89
all 26180
imp 26181 89
imp 26182 89
all 26183
imp 26184 89
= 5 799
imp 26186 89
imp 16050 26187
imp 26188 89
imp 26189 89
all 26190
imp 26191 89
imp 26185 26192
spec 1422 17 3841
spec 26193 5 26194
mp 26146 26195 3841
= 17 799
imp 26197 89
imp 16050 26198
imp 26199 89
imp 26200 89
all 26201
imp 26174 13844
imp 26203 89
imp 26204 89
imp 266 26205
imp 26206 89
imp 26207 89
all 26208
imp 26209 89
imp 26210 89
all 26211
imp 26212 89
imp 14939 13879
imp 26214 89
imp 26215 89
imp 266 26216
imp 26217 89
imp 26218 89
all 26219
imp 26220 89
imp 26221 89
all 26222
imp 26223 89
= 5 22773
imp 26225 89
imp 16587 26226
imp 26227 89
imp 26228 89
all 26229
imp 26230 89
imp 26224 26231
spec 1422 112 3841
spec 26232 5 26233
mp 26213 26234 3841
= 14082 1
mp 26197 3841 3841
intro 26237
intro 26238
mp 26199 3841 26239
intro 26240
dne 26241
subst 13969 17 799 26242 13977
= 14082 22773
imp 16587 6522
imp 340 26245
imp 16187 104
imp 1830 26247
all 26248
spec 26249 5 3841
spec 26246 1 26250
= 112 796
imp 26252 89
imp 379 26253
mp 379 3841 3841
intro 26255
intro 26256
mp 26254 3841 26257
intro 26258
dne 26259
mp 379 26251 26260
mp 16050 3841 3841
intro 26262
intro 26263
mp 26199 3841 26264
intro 26265
dne 26266
mp 16050 26261 26267
refl 796
law 26269
subst 26244 5 1 26268 26270
subst 26236 799 17 26243 26271
mp 26252 3841 3841
intro 26273
intro 26274
mp 26254 3841 26275
intro 26276
dne 26277
subst 13967 796 17 26272 26278
mp 13966 3841 26279
intro 26280
gen 26281
mp 26202 26235 26282
intro 26283
dne 26284
mp 37 3841 26285
intro 26286
gen 26287
mp 26171 26196 26288
intro 26289
dne 26290
intro 26291
intro 26292
gen 26293
gen 26294
intro 26295
gen 26296
mp 26152 26165 26297
mp 1452 26135 26298
intro 26299
imp 26171 89
= 112 799
imp 26302 89
imp 16050 26303
imp 26304 89
imp 26305 89
all 26306
imp 26307 89
= 127 22773
imp 26309 89
imp 16587 26310
imp 26311 89
imp 26312 89
all 26313
imp 26314 89
spec 26313 1 3841
= 389 298
imp 26317 89
all 26318
imp 26319 89
imp 26320 89
imp 296 26321
imp 26322 89
imp 14134 26323
imp 383 26324
all 26325
all 26326
imp 26327 14158
imp 26328 89
imp 26329 89
imp 14127 26330
imp 26331 89
imp 26332 89
all 26333
imp 26334 89
spec 16048 17 3841
= 289 14184
imp 26337 89
all 26338
imp 26339 89
+ 14189 287
= 248 26341
imp 26342 89
all 26343
imp 26344 89
imp 26345 89
imp 26340 26346
imp 26347 89
imp 972 26348
imp 1382 26349
all 26350
all 26351
imp 26352 14097
imp 26353 89
imp 26354 89
imp 14182 26355
imp 26356 89
spec 26333 5 3841
+ 25977 1
= 26359 14227
imp 26360 89
all 26361
imp 26362 89
+ 14232 3542
= 389 26364
imp 26365 89
all 26366
imp 26367 89
imp 26368 89
imp 26363 26369
imp 26370 89
imp 14225 26371
imp 14212 26372
= 289 14244
imp 26374 89
all 26375
imp 26376 89
+ 14249 287
= 351 26378
imp 26379 89
all 26380
imp 26381 89
imp 26382 89
imp 26377 26383
imp 26384 89
imp 759 26385
imp 13859 26386
all 26387
spec 26388 5 3841
spec 26373 1 26389
mp 13556 26390 14285
mp 972 26391 3841
intro 26392
intro 26393
gen 26394
gen 26395
mp 26352 3841 26396
mp 14096 26397 3841
intro 26398
mp 26354 14208 26399
intro 26400
mp 26357 26358 26401
intro 26402
mp 26335 26336 26403
intro 26404
mp 16050 3841 26405
+ 1387 1
= 26407 14303
imp 26408 89
all 26409
imp 26410 89
+ 14308 1386
= 112 26412
imp 26413 89
all 26414
imp 26415 89
imp 26416 89
imp 26411 26417
imp 26418 89
spec 14357 799 14426
mp 14328 26420 3841
+ 392 1
= 26422 14330
imp 26423 89
all 26424
imp 26425 89
+ 14335 391
= 127 26427
imp 26428 89
all 26429
imp 26430 89
imp 26431 89
imp 26426 26432
imp 26433 89
imp 14451 26434
imp 14436 26435
imp 13556 26349
all 26437
spec 26438 127 3841
spec 26436 1 26439
mp 14432 26440 14470
mp 14096 26441 3841
mp 26419 26421 26442
mp 26302 26406 26443
intro 26444
mp 26305 26316 26445
intro 26446
mp 26315 3841 26447
intro 26448
gen 26449
mp 14098 14112 26450
intro 26451
dne 26452
intro 26453
mp 1368 3841 14487
intro 26455
dne 26456
mp 1366 26454 26457
intro 26458
mp 1004 3841 3841
intro 26460
intro 26461
mp 1368 3841 26462
intro 26463
dne 26464
mp 1004 26459 26465
intro 26466
mp 1369 3841 3841
intro 26468
intro 26469
mp 1371 3841 26470
intro 26471
dne 26472
mp 1369 26467 26473
intro 26474
mp 1371 3841 14511
intro 26476
dne 26477
mp 266 26475 26478
intro 26479
mp 1372 26480 3841
mp 26308 3841 26481
intro 26482
gen 26483
mp 1374 3841 26484
intro 26485
dne 26486
mp 26301 3841 26487
intro 26488
gen 26489
mp 1377 3841 26490
intro 26491
dne 26492
intro 26493
gen 26494
gen 26495
mp 1423 26300 26496
intro 26497
mp 1341 3841 14624
intro 26499
dne 26500
mp 1339 14621 26501
intro 26502
mp 457 3841 3841
intro 26504
intro 26505
mp 1341 3841 26506
intro 26507
dne 26508
mp 457 26503 26509
intro 26510
mp 1342 3841 3841
intro 26512
intro 26513
mp 1344 3841 26514
intro 26515
dne 26516
mp 1342 26511 26517
intro 26518
mp 1344 3841 14511
intro 26520
dne 26521
mp 266 26519 26522
intro 26523
mp 1345 26524 3841
mp 14537 3841 26525
intro 26526
gen 26527
mp 1347 3841 26528
intro 26529
dne 26530
mp 14536 3841 26531
intro 26532
gen 26533
mp 1350 3841 26534
intro 26535
dne 26536
intro 26537
gen 26538
mp 1354 26498 26539
intro 26540
imp 204 89
spec 790 1 3841
spec 789 5 26543
mp 26542 26544 3841
mp 186 3841 26545
intro 26546
dne 26547
intro 26548
gen 26549
gen 26550
mp 1327 26541 26551
intro 26552
imp 454 1241
= 1243 248
imp 340 1301
imp 26556 89
imp 26557 89
imp 26555 26558
imp 26559 89
imp 26560 89
all 26561
imp 26562 89
imp 26563 89
all 26564
imp 26565 89
imp 26566 89
all 26567
imp 26568 89
imp 26569 89
all 26570
imp 26571 89
imp 20406 26572
imp 26573 89
imp 26554 26574
imp 26575 89
* 55 51
= 26577 1
+ 0 5
= 26579 5
+ 0 17
= 26581 17
= 26577 5
imp 20410 1241
= 2 112
imp 26585 89
all 26586
imp 26587 89
= 1243 389
imp 1080 1301
imp 26590 89
imp 26591 89
imp 26589 26592
imp 26593 89
imp 26594 89
all 26595
imp 26596 89
imp 26597 89
all 26598
imp 26599 89
imp 26600 89
all 26601
imp 26602 89
imp 26603 89
all 26604
imp 26605 89
imp 26588 26606
imp 26607 89
imp 26584 26608
imp 26609 89
imp 26583 26610
imp 1412 26611
imp 469 26612
imp 1447 26613
imp 26582 26614
= 1243 112
= 350 0
imp 26617 89
all 26618
imp 26619 89
imp 26620 1241
= 2 127
imp 26622 89
all 26623
imp 26624 89
= 1243 351
imp 1806 1301
imp 26627 89
imp 26628 89
imp 26626 26629
imp 26630 89
imp 26631 89
all 26632
imp 26633 89
imp 26634 89
all 26635
imp 26636 89
imp 26637 89
all 26638
imp 26639 89
imp 26640 89
all 26641
imp 26642 89
imp 26625 26643
imp 26644 89
imp 26621 26645
imp 26646 89
imp 1294 26647
imp 417 26648
imp 1292 26649
imp 22170 26650
imp 26616 26651
all 26652
+ 0 127
= 26654 127
= 311 0
imp 26656 89
all 26657
imp 26658 89
imp 26659 1241
= 2 248
imp 26661 89
all 26662
imp 26663 89
= 1243 312
imp 1513 1301
imp 26666 89
imp 26667 89
imp 26665 26668
imp 26669 89
imp 26670 89
all 26671
imp 26672 89
imp 26673 89
all 26674
imp 26675 89
imp 26676 89
all 26677
imp 26678 89
imp 26679 89
all 26680
imp 26681 89
imp 26664 26682
imp 26683 89
imp 26660 26684
imp 26685 89
imp 1294 26686
imp 16050 26687
imp 1292 26688
imp 1268 26689
imp 26655 26690
all 26691
all 26692
= 11811 0
imp 26694 89
all 26695
imp 26696 89
imp 26697 1241
= 2 389
imp 26699 89
all 26700
imp 26701 89
= 1243 341
imp 15001 1301
imp 26704 89
imp 26705 89
imp 26703 26706
imp 26707 89
imp 26708 89
all 26709
imp 26710 89
imp 26711 89
all 26712
imp 26713 89
imp 26714 89
all 26715
imp 26716 89
imp 26717 89
all 26718
imp 26719 89
imp 26702 26720
imp 26721 89
imp 26698 26722
imp 26723 89
imp 1294 26724
imp 417 26725
imp 1292 26726
imp 340 26727
imp 26555 26728
all 26729
all 26730
all 26731
= 1107 0
imp 26733 89
all 26734
imp 26735 89
imp 26736 1112
= 2 351
imp 26738 89
all 26739
imp 26740 89
= 1243 267
imp 1292 1200
imp 26743 89
imp 26744 89
imp 1157 26745
imp 26746 89
imp 26747 89
imp 26742 26748
imp 26749 89
imp 26750 89
all 26751
imp 26752 89
imp 26753 89
all 26754
imp 26755 89
imp 26756 89
all 26757
imp 26758 89
imp 26759 89
all 26760
imp 26761 89
imp 26741 26762
imp 26763 89
imp 26737 26764
imp 26765 89
imp 1106 26766
imp 417 26767
imp 1292 26768
imp 1080 26769
imp 26589 26770
all 26771
all 26772
all 26773
all 26774
spec 22350 0 22351
spec 26775 51 26776
spec 26732 5 26777
spec 26693 1 26778
spec 26653 51 26779
spec 26615 1 26780
spec 3 5 3841
mp 26580 26781 26782
mp 997 26783 3841
mp 469 26784 3841
mp 997 26785 3841
* 252 51
= 26787 1
= 26787 52
refl 26577
law 26790
subst 26789 55 1 25160 26791
subst 26788 52 1 22367 26792
mp 26578 26786 26793
mp 26576 3841 26794
intro 26795
gen 26796
mp 1040 22105 26797
intro 26798
dne 26799
gen 26800
mp 1323 26553 26801
intro 26802
spec 181 389 3841
= 3016 5
imp 26805 89
all 26806
imp 26807 89
imp 13504 26808
imp 15443 26809
= 3829 5
imp 26811 89
all 26812
imp 26813 89
imp 108 26814
imp 3833 26815
all 26816
spec 125 390 3841
spec 26817 248 26818
spec 26810 389 26819
mp 1111 26820 3841
mp 1118 26821 25769
mp 22304 26804 26822
intro 26823
dne 26824
intro 26825
mp 1113 3841 26826
+ 312 389
= 26828 341
imp 16187 2455
imp 26830 89
imp 26831 89
imp 2257 26832
imp 26833 89
imp 26834 89
imp 15001 26835
imp 26836 89
imp 26837 89
imp 26829 26838
imp 26839 89
imp 26840 89
all 26841
imp 26842 89
imp 26843 89
all 26844
imp 26845 89
imp 26846 89
all 26847
imp 26848 89
spec 1218 112 3841
+ 351 248
= 26851 312
imp 23636 89
imp 16587 26853
imp 26854 89
imp 26855 89
imp 1548 26856
imp 26857 89
imp 26858 89
imp 16241 26859
imp 26860 89
imp 26861 89
imp 26852 26862
imp 26863 89
imp 26864 89
all 26865
imp 26866 89
imp 26867 89
all 26868
imp 26869 89
spec 26847 17 3841
= 20914 351
imp 23628 89
imp 16050 26873
imp 26874 89
imp 26875 89
imp 1080 26876
imp 26877 89
imp 26878 89
imp 16176 26879
imp 26880 89
imp 26881 89
imp 26872 26882
imp 26883 89
imp 26884 89
all 26885
imp 26886 89
spec 26868 5 3841
spec 26885 1 3841
mp 1044 3841 3841
mp 1080 3841 3841
mp 1104 3841 3841
mp 1106 26041 3841
intro 26893
mp 1627 26892 26894
intro 26895
mp 1744 26891 26896
intro 26897
mp 1747 26890 26898
intro 26899
mp 1750 26889 26900
intro 26901
mp 26887 26888 26902
intro 26903
mp 26870 26871 26904
intro 26905
mp 26849 26850 26906
intro 26907
intro 26908
mp 1221 26827 26909
intro 26910
intro 26911
intro 26912
intro 26913
intro 26914
intro 26915
gen 26916
gen 26917
gen 26918
gen 26919
gen 26920
gen 26921
gen 26922
mp 1236 26803 26923
intro 26924
imp 1378 89
all 26926
imp 26927 89
imp 1041 26928
all 26929
imp 1351 89
all 26931
imp 26932 89
ind 1041
spec 26931 51 3841
mp 469 26935 3841
intro 26936
mp 26933 26934 26937
imp 22618 89
all 26939
imp 26940 89
spec 26939 58 3841
s 14688
+ 26943 1
= 26944 13561
imp 26945 89
all 26946
imp 26947 89
+ 13566 14688
= 17 26949
imp 26950 89
all 26951
imp 26952 89
imp 26953 89
imp 26948 26954
imp 26955 89
imp 26956 89
imp 22607 26957
imp 26958 89
imp 26959 89
imp 266 26960
imp 26961 89
imp 26962 89
all 26963
imp 26964 89
imp 26965 89
all 26966
imp 26967 89
imp 1412 26968
spec 1037 5 3841
spec 26969 1 26970
mp 997 26971 3841
mp 1035 26942 26972
intro 26973
mp 26941 3841 26974
intro 26975
gen 26976
mp 1040 3841 26977
intro 26978
dne 26979
intro 26980
gen 26981
mp 26930 26938 26982
mp 1042 26925 26983
intro 26984
* 310 127
s 26986
+ 26987 1
= 26988 13561
imp 26989 89
all 26990
imp 26991 89
+ 13566 26986
= 17 26993
imp 26994 89
all 26995
imp 26996 89
imp 26997 89
imp 26992 26998
imp 26999 89
imp 27000 89
imp 22607 27001
imp 27002 89
imp 27003 89
imp 266 27004
imp 27005 89
imp 27006 89
all 27007
imp 27008 89
imp 27009 89
all 27010
imp 27011 89
* 390 248
s 27013
+ 27014 1
= 27015 13720
imp 27016 89
all 27017
imp 27018 89
+ 13725 27013
= 17 27020
imp 27021 89
all 27022
imp 27023 89
imp 27024 89
imp 27019 27025
imp 27026 89
imp 27027 89
imp 26174 27028
imp 27029 89
imp 27030 89
imp 266 27031
imp 27032 89
imp 27033 89
all 27034
imp 27035 89
imp 27036 89
all 27037
imp 27038 89
imp 27027 19432
imp 27040 89
imp 27041 89
all 27042
imp 27043 89
imp 27044 89
all 27045
* 387 17
spec 19452 27047 19478
* 352 389
s 27049
+ 27050 1
= 27051 13865
imp 27052 89
all 27053
imp 27054 89
+ 13870 27049
= 17 27056
imp 27057 89
all 27058
imp 27059 89
imp 27060 89
imp 27055 27061
imp 27062 89
imp 27063 89
imp 14939 27064
imp 27065 89
imp 27066 89
imp 266 27067
imp 27068 89
imp 27069 89
all 27070
imp 27071 89
imp 27072 89
all 27073
imp 27074 89
* 313 351
s 27076
+ 27077 1
= 27078 15112
imp 27079 89
all 27080
imp 27081 89
+ 15117 27076
= 17 27083
imp 27084 89
all 27085
imp 27086 89
imp 27087 89
imp 27082 27088
imp 27089 89
imp 27090 89
imp 15109 27091
imp 27092 89
imp 27093 89
imp 266 27094
imp 27095 89
imp 27096 89
all 27097
imp 27098 89
imp 27099 89
all 27100
imp 27101 89
= 248 298
imp 27103 89
all 27104
imp 27105 89
imp 27106 89
imp 296 27107
imp 27108 89
imp 14105 27109
imp 13859 27110
all 27111
all 27112
= 112 27056
imp 27114 89
all 27115
imp 27116 89
imp 27117 89
imp 27055 27118
imp 27119 89
imp 27120 89
imp 27113 27121
imp 27122 89
imp 27123 89
imp 19541 27124
imp 27125 89
imp 27126 89
all 27127
imp 27128 89
spec 27100 5 3841
spec 27127 1 3841
= 289 19616
imp 27132 89
all 27133
imp 27134 89
+ 19621 287
= 389 27136
imp 27137 89
all 27138
imp 27139 89
imp 27140 89
imp 27135 27141
imp 27142 89
spec 19668 58 19672
mp 19634 27144 19681
= 26359 19641
imp 27146 89
all 27147
imp 27148 89
+ 19646 3542
= 351 27150
imp 27151 89
all 27152
imp 27153 89
imp 27154 89
imp 27149 27155
imp 27156 89
imp 19701 27157
imp 19686 27158
= 289 19717
imp 27160 89
all 27161
imp 27162 89
+ 19722 287
= 312 27164
imp 27165 89
all 27166
imp 27167 89
imp 27168 89
imp 27163 27169
imp 27170 89
imp 925 27171
imp 271 27172
all 27173
spec 27174 5 3841
spec 27159 1 27175
mp 383 27176 3841
mp 19427 27177 19891
mp 27143 27145 27178
intro 27179
mp 383 27180 19909
mp 305 3841 27181
intro 27182
* 6 17
s 27184
+ 27185 1
= 27186 19918
imp 27187 89
all 27188
imp 27189 89
+ 19923 27184
= 248 27191
imp 27192 89
all 27193
imp 27194 89
imp 27195 89
imp 27190 27196
imp 27197 89
+ 1055 1
= 27199 19934
imp 27200 89
all 27201
imp 27202 89
+ 19939 1054
= 248 27204
imp 27205 89
all 27206
imp 27207 89
imp 27208 89
imp 27203 27209
imp 27210 89
subst 27211 389 1 20128 3841
subst 27198 351 5 19932 27212
mp 305 3841 27213
intro 27214
mp 19614 27183 27215
intro 27216
dne 27217
intro 27218
intro 27219
gen 27220
gen 27221
mp 26174 3841 27222
mp 27027 27223 3841
intro 27224
mp 27030 19612 27225
intro 27226
mp 27033 27131 27227
intro 27228
mp 27129 27130 27229
intro 27230
intro 27231
mp 27040 3841 20152
intro 27233
dne 27234
mp 19431 27232 27235
intro 27236
mp 27027 3841 3841
intro 27238
intro 27239
mp 27040 3841 27240
intro 27241
dne 27242
mp 27027 27237 27243
intro 27244
mp 27041 27245 3841
mp 27102 3841 27246
intro 27247
gen 27248
mp 27043 3841 27249
intro 27250
dne 27251
mp 27075 3841 27252
intro 27253
gen 27254
mp 27046 27048 27255
intro 27256
dne 27257
intro 27258
mp 987 3841 20182
intro 27260
dne 27261
mp 906 27259 27262
intro 27263
mp 985 3841 3841
intro 27265
intro 27266
mp 987 3841 27267
intro 27268
dne 27269
mp 985 27264 27270
intro 27271
mp 988 3841 3841
intro 27273
intro 27274
mp 990 3841 27275
intro 27276
dne 27277
mp 988 27272 27278
intro 27279
mp 990 3841 14511
intro 27281
dne 27282
mp 266 27280 27283
intro 27284
mp 991 27285 3841
mp 27039 3841 27286
intro 27287
gen 27288
mp 993 3841 27289
intro 27290
dne 27291
mp 27012 3841 27292
intro 27293
gen 27294
mp 996 3841 27295
intro 27296
dne 27297
intro 27298
gen 27299
gen 27300
mp 1038 26985 27301
intro 27302
* 387 351
s 27304
= 7 27305
imp 27306 89
all 27307
imp 27308 89
* 1 27305
+ 27310 5
= 312 27311
imp 27312 89
all 27313
imp 27314 89
imp 27315 89
imp 27309 27316
imp 27317 89
imp 27318 89
all 27319
imp 957 89
all 27321
imp 27322 89
= 267 279
imp 27324 89
all 27325
imp 27326 89
imp 27327 89
imp 277 27328
imp 27329 89
imp 27330 89
all 27331
imp 27332 89
all 27333
spec 573 389 3841
spec 27334 248 27335
spec 27323 5 27336
= 169 27305
imp 27338 89
all 27339
imp 27340 89
+ 27310 17
= 312 27342
imp 27343 89
all 27344
imp 27345 89
imp 27346 89
imp 27341 27347
imp 27348 89
* 349 312
s 27350
= 7 27351
imp 27352 89
all 27353
imp 27354 89
* 1 27351
+ 27356 5
= 341 27357
imp 27358 89
all 27359
imp 27360 89
imp 27361 89
imp 27355 27362
imp 27363 89
* 349 389
s 27365
= 169 27366
imp 27367 89
all 27368
imp 27369 89
* 1 27366
+ 27371 17
= 351 27372
imp 27373 89
all 27374
imp 27375 89
imp 27376 89
imp 27370 27377
imp 27378 89
= 7 27366
imp 27380 89
all 27381
imp 27382 89
+ 27371 5
= 351 27384
imp 27385 89
all 27386
imp 27387 89
imp 27388 89
imp 27383 27389
imp 27390 89
imp 27391 104
imp 27379 27392
* 310 351
s 27394
= 169 27395
imp 27396 89
all 27397
imp 27398 89
* 1 27395
+ 27400 17
= 312 27401
imp 27402 89
all 27403
imp 27404 89
imp 27405 89
imp 27399 27406
imp 27407 89
= 7 27395
imp 27409 89
all 27410
imp 27411 89
+ 27400 5
= 312 27413
imp 27414 89
all 27415
imp 27416 89
imp 27417 89
imp 27412 27418
imp 27419 89
imp 27420 104
imp 27408 27421
all 27422
* 387 312
s 27424
= 169 27425
imp 27426 89
all 27427
imp 27428 89
* 1 27425
+ 27430 17
= 341 27431
imp 27432 89
all 27433
imp 27434 89
imp 27435 89
imp 27429 27436
imp 27437 89
= 7 27425
imp 27439 89
all 27440
imp 27441 89
+ 27430 5
= 341 27443
imp 27444 89
all 27445
imp 27446 89
imp 27447 89
imp 27442 27448
imp 27449 89
imp 27450 104
imp 27438 27451
all 27452
all 27453
= 267 695
imp 27455 89
all 27456
imp 27457 89
imp 27458 89
imp 693 27459
imp 27460 89
= 267 845
imp 27462 89
all 27463
imp 27464 89
imp 27465 89
imp 844 27466
imp 27467 89
imp 27468 104
imp 27461 27469
all 27470
all 27471
all 27472
spec 858 248 3841
spec 27473 127 27474
spec 27454 17 27475
spec 27423 1 27476
spec 27393 5 27477
imp 27364 27391
imp 1587 27479
imp 910 19759
all 27481
spec 27482 17 3841
spec 27480 1 27483
mp 1921 27484 3841
mp 27318 27485 3841
mp 14225 27478 27486
mp 14399 27487 3841
subst 27364 1 5 27488 3841
mp 27349 3841 27489
intro 27490
gen 27491
mp 27320 27337 27492
intro 27493
dne 27494
intro 27495
intro 27496
intro 27497
gen 27498
gen 27499
gen 27500
gen 27501
gen 27502
gen 27503
gen 27504
mp 982 27303 27505
intro 27506
imp 601 522
imp 483 27508
all 27509
+ 14710 1
= 27511 5
imp 27512 89
all 27513
imp 27514 89
imp 27515 89
imp 27510 27516
imp 27517 89
imp 27518 89
imp 483 27519
imp 27520 89
imp 27521 89
all 27522
+ 1781 1
= 27524 5
imp 27525 89
all 27526
imp 27527 89
imp 27528 89
imp 525 27529
imp 27530 89
imp 27531 89
imp 483 27532
imp 27533 89
imp 27534 89
all 27535
imp 27536 89
spec 535 113 3841
spec 27537 5 27538
imp 957 286
imp 1382 27540
all 27541
all 27542
imp 27543 89
imp 1435 27544
imp 27545 89
imp 27546 89
all 27547
imp 27548 89
imp 27549 89
all 27550
imp 27551 89
imp 925 878
imp 910 27553
all 27554
all 27555
imp 27556 89
all 27557
= 2190 5
imp 27559 89
all 27560
imp 27561 89
imp 15981 522
imp 483 27563
all 27564
imp 957 878
imp 1382 27566
all 27567
all 27568
imp 27569 89
all 27570
imp 27571 89
imp 14743 27572
imp 27565 27573
imp 483 27574
imp 19758 878
imp 744 27576
all 27577
all 27578
imp 27579 89
all 27580
imp 27581 89
imp 13504 27582
imp 525 27583
imp 483 27584
all 27585
= 1045 752
imp 27587 89
all 27588
imp 27589 89
imp 27590 89
imp 750 27591
imp 27592 89
imp 27593 878
imp 744 27594
all 27595
all 27596
imp 27597 89
all 27598
imp 27599 89
imp 13514 27600
imp 525 27601
imp 483 27602
all 27603
all 27604
spec 891 127 3841
spec 27605 112 27606
spec 27586 17 27607
spec 27575 1 27608
mp 483 27609 3841
mp 27510 27610 3841
= 2190 14710
imp 27612 89
all 27613
imp 27614 89
= 1114 1781
imp 27616 89
all 27617
imp 27618 89
imp 27528 14743
imp 27619 27620
spec 14752 14694 14753
spec 27621 1 27622
= 14694 14694
spec 27613 5 3841
mp 27624 27625 14780
intro 27626
mp 27615 27623 27627
mp 27515 27628 3841
mp 27562 27611 27629
imp 19758 286
imp 383 27631
all 27632
all 27633
imp 27634 89
imp 22158 27635
imp 27636 89
imp 27637 89
all 27638
imp 27639 89
imp 27640 89
all 27641
imp 27642 89
= 350 26943
imp 27644 89
all 27645
imp 27646 89
* 1 26943
+ 27648 127
= 5 27649
imp 27650 89
all 27651
imp 27652 89
imp 27653 89
imp 27647 27654
imp 27655 89
= 127 19420
imp 27657 89
all 27658
imp 27659 89
imp 27660 89
imp 19418 27661
imp 27662 89
= 112 19420
imp 27664 89
all 27665
imp 27666 89
imp 27667 89
imp 19418 27668
imp 27669 89
imp 27663 27670
imp 1382 27671
all 27672
all 27673
imp 27674 89
imp 27656 27675
imp 27676 89
imp 27677 89
all 27678
imp 15981 649
imp 483 27680
all 27681
imp 14678 730
imp 483 27683
all 27684
s 14689
= 169 27686
imp 27687 89
all 27688
imp 27689 89
* 1 27686
+ 27691 17
= 5 27692
imp 27693 89
all 27694
imp 27695 89
imp 27696 89
imp 27690 27697
imp 27698 89
= 248 752
imp 27700 89
all 27701
imp 27702 89
imp 27703 89
imp 750 27704
imp 27705 89
imp 27706 766
imp 383 27707
all 27708
all 27709
imp 27710 89
imp 27699 27711
imp 27712 89
imp 27713 89
all 27714
imp 27715 89
imp 518 27716
imp 27685 27717
imp 726 27718
imp 518 605
imp 483 27720
all 27721
= 5 14392
imp 27723 89
all 27724
imp 27725 89
imp 27726 89
imp 14391 27727
imp 27728 89
= 389 918
imp 27730 89
all 27731
imp 27732 89
imp 27733 89
imp 916 27734
imp 27735 89
= 112 918
imp 27737 89
all 27738
imp 27739 89
imp 27740 89
imp 916 27741
imp 27742 89
imp 27736 27743
imp 744 27744
all 27745
all 27746
imp 27747 89
imp 27729 27748
imp 27749 89
imp 27750 89
all 27751
imp 27752 89
imp 601 27753
imp 27722 27754
imp 597 27755
all 27756
spec 782 1 3841
spec 781 5 27758
spec 27757 112 27759
spec 27719 17 27760
mp 479 27761 3841
mp 27682 27762 3841
= 27524 17
imp 27764 89
all 27765
imp 27766 89
= 113 1781
imp 27768 89
all 27769
imp 27770 89
= 128 2359
imp 27772 89
all 27773
imp 27774 89
+ 2359 1
= 27776 5
imp 27777 89
all 27778
imp 27779 89
imp 27780 863
imp 27775 27781
= 2190 17
imp 27783 89
all 27784
imp 27785 89
imp 108 27562
imp 27786 27787
all 27788
spec 125 17 3841
spec 27789 14710 27790
spec 27782 5 27791
+ 17 248
= 27793 14710
spec 27769 248 3841
spec 19172 248 19173
mp 27794 27795 27796
intro 27797
mp 27771 27792 27798
mp 27767 27799 3841
mp 117 27763 27800
= 11811 354
imp 27802 89
all 27803
imp 27804 89
+ 359 389
= 17 27806
imp 27807 89
all 27808
imp 27809 89
imp 27810 89
imp 27805 27811
imp 27812 89
imp 19781 286
imp 345 27814
all 27815
all 27816
imp 27817 89
imp 27813 27818
imp 27819 89
imp 27820 89
all 27821
imp 27822 89
imp 27823 89
all 27824
imp 27825 89
spec 27824 1 3841
imp 957 27670
imp 1382 27828
all 27829
all 27830
imp 27831 89
imp 27656 27832
imp 27833 89
spec 27638 17 3841
mp 27656 3841 3841
= 248 19694
imp 27837 89
all 27838
imp 27839 89
imp 27840 89
imp 19692 27841
imp 27842 89
= 127 19694
imp 27844 89
all 27845
imp 27846 89
imp 27847 89
imp 19692 27848
imp 27849 89
imp 27843 27850
imp 14266 27851
= 248 918
imp 27853 89
all 27854
imp 27855 89
imp 27856 89
imp 916 27857
imp 27858 89
imp 27736 27859
imp 345 27860
all 27861
spec 27862 5 3841
spec 27852 1 27863
mp 1382 27864 3841
* 387 341
s 27866
= 7 27867
imp 27868 89
all 27869
imp 27870 89
* 1 27867
+ 27872 5
= 267 27873
imp 27874 89
all 27875
imp 27876 89
imp 27877 89
imp 27871 27878
imp 27879 89
imp 27880 27843
imp 14266 27881
imp 19781 27736
imp 345 27883
all 27884
spec 27885 5 3841
spec 27882 1 27886
mp 1382 27887 3841
mp 957 27888 3841
mp 27663 27865 27889
intro 27890
intro 27891
gen 27892
gen 27893
mp 27831 27836 27894
intro 27895
mp 27834 27835 27896
intro 27897
mp 27640 27827 27898
intro 27899
intro 27900
mp 27674 3841 3841
intro 27902
intro 27903
mp 27676 3841 27904
intro 27905
dne 27906
mp 27674 27901 27907
intro 27908
intro 27836
intro 27910
mp 27676 3841 27911
intro 27912
dne 27913
mp 27656 27909 27914
intro 27915
mp 27677 27916 3841
mp 27826 3841 27917
intro 27918
gen 27919
mp 27679 27801 27920
intro 27921
dne 27922
mp 27643 3841 27923
intro 27924
gen 27925
mp 27558 27630 27926
intro 27927
dne 27928
intro 27929
mp 27515 3841 3841
intro 27931
intro 27932
mp 27517 3841 27933
intro 27934
dne 27935
mp 27515 27930 27936
intro 27937
mp 27510 3841 3841
intro 27939
intro 27940
mp 27517 3841 27941
intro 27942
dne 27943
mp 27510 27938 27944
intro 27945
mp 27518 3841 3841
intro 27947
intro 27948
mp 27520 3841 27949
intro 27950
dne 27951
mp 27518 27946 27952
intro 27953
mp 483 3841 3841
intro 27955
intro 27956
mp 27520 3841 27957
intro 27958
dne 27959
mp 483 27954 27960
intro 27961
mp 27521 27962 3841
mp 27552 3841 27963
intro 27964
gen 27965
mp 27523 27539 27966
intro 27967
dne 27968
gen 27969
gen 27970
gen 27971
gen 27972
mp 942 27507 27973
intro 27974
= 169 127
imp 27976 89
all 27977
imp 27978 89
imp 925 27670
imp 27979 27980
all 27981
all 27982
imp 27983 89
all 27984
imp 27985 89
imp 518 27986
all 27987
spec 27987 5 3841
spec 92 5 3841
mp 22110 27989 27990
intro 27991
= 169 349
imp 27993 89
all 27994
imp 27995 89
imp 27996 27980
all 27997
all 27998
imp 27999 89
all 28000
imp 28001 89
imp 656 28002
imp 27987 28003
all 28004
imp 454 879
all 28006
all 28007
imp 28008 89
all 28009
imp 28010 89
imp 20406 28011
ind 27987
= 0 279
imp 28014 89
all 28015
imp 28016 89
imp 28017 89
imp 277 28018
imp 28019 89
imp 19427 28020
imp 454 28021
all 28022
all 28023
spec 28009 0 3841
mp 28024 28025 20424
intro 28026
intro 28027
mp 28012 28013 28028
mp 518 3841 3841
= 169 310
imp 28031 89
all 28032
imp 28033 89
imp 957 766
imp 28034 28035
all 28036
all 28037
imp 28038 89
all 28039
imp 28040 89
imp 19701 89
all 28042
imp 925 89
all 28044
imp 28045 89
= 341 279
imp 28047 89
all 28048
imp 28049 89
imp 28050 89
imp 277 28051
imp 28052 89
imp 28053 89
all 28054
imp 28055 89
all 28056
spec 573 248 3841
spec 28057 127 28058
spec 28046 5 28059
imp 19758 27743
imp 1001 28061
all 28062
all 28063
imp 28064 89
all 28065
imp 28066 89
* 349 248
s 28068
= 169 28069
imp 28070 89
all 28071
imp 28072 89
* 1 28069
+ 28074 17
= 5 28075
imp 28076 89
all 28077
imp 28078 89
imp 28079 89
imp 28073 28080
imp 28081 89
imp 27859 27743
imp 910 28083
all 28084
all 28085
imp 28086 89
imp 28082 28087
imp 28088 89
imp 28089 89
all 28090
= 470 248
imp 28092 89
all 28093
imp 28094 89
= 59 389
imp 28096 89
all 28097
imp 28098 89
imp 15981 28099
imp 483 28100
all 28101
* 310 389
s 28103
= 169 28104
imp 28105 89
all 28106
imp 28107 89
* 1 28104
+ 28109 17
= 5 28110
imp 28111 89
all 28112
imp 28113 89
imp 28114 89
imp 28108 28115
imp 28116 89
= 389 950
imp 28118 89
all 28119
imp 28120 89
imp 28121 89
imp 948 28122
imp 28123 89
= 112 950
imp 28125 89
all 28126
imp 28127 89
imp 28128 89
imp 948 28129
imp 28130 89
imp 28124 28131
imp 1382 28132
all 28133
all 28134
imp 28135 89
imp 28117 28136
imp 28137 89
imp 28138 89
all 28139
imp 28140 89
imp 15981 28141
imp 28102 28142
imp 28095 28143
= 470 389
imp 28145 89
all 28146
imp 28147 89
= 59 351
imp 28149 89
all 28150
imp 28151 89
imp 518 28152
imp 483 28153
all 28154
= 5 27342
imp 28156 89
all 28157
imp 28158 89
imp 28159 89
imp 27341 28160
imp 28161 89
= 351 19751
imp 28163 89
all 28164
imp 28165 89
imp 28166 89
imp 19749 28167
imp 28168 89
= 112 19751
imp 28170 89
all 28171
imp 28172 89
imp 28173 89
imp 19749 28174
imp 28175 89
imp 28169 28176
imp 744 28177
all 28178
all 28179
imp 28180 89
imp 28162 28181
imp 28182 89
imp 28183 89
all 28184
imp 28185 89
imp 14678 28186
imp 28155 28187
imp 28148 28188
all 28189
= 312 752
imp 28191 89
all 28192
imp 28193 89
imp 28194 89
imp 750 28195
imp 28196 89
imp 28197 766
imp 744 28198
all 28199
all 28200
imp 28201 89
imp 740 28202
imp 28203 89
imp 28204 89
all 28205
imp 28206 89
imp 518 28207
imp 733 28208
imp 726 28209
all 28210
all 28211
spec 782 5 3841
spec 28212 112 28213
spec 28190 17 28214
spec 28144 1 28215
mp 597 28216 3841
imp 14765 28099
imp 483 28218
spec 28219 1 3841
mp 483 28220 3841
imp 27562 108
imp 20682 28222
spec 125 1 3841
spec 124 112 28224
spec 28223 248 28225
mp 601 28226 3841
mp 16093 28227 3841
mp 14678 28221 28228
intro 28229
intro 28230
gen 28231
mp 608 28217 28232
= 3854 127
imp 28234 89
all 28235
imp 28236 89
imp 13514 108
imp 15479 28238
spec 124 389 28224
spec 28239 112 28240
* 349 351
s 28242
= 7 28243
imp 28244 89
all 28245
imp 28246 89
* 1 28243
+ 28248 5
= 312 28249
imp 28250 89
all 28251
imp 28252 89
imp 28253 89
imp 28247 28254
imp 28255 89
= 8 312
imp 28257 89
all 28258
imp 28259 89
imp 28256 28260
= 8 341
imp 28262 89
all 28263
imp 28264 89
imp 957 28265
all 28266
= 8 267
imp 28268 89
all 28269
imp 28270 89
imp 27330 28271
all 28272
all 28273
spec 787 389 3841
spec 28274 248 28275
spec 28267 17 28276
spec 28261 1 28277
mp 19701 28278 3841
mp 14765 28241 28279
mp 28237 28280 3841
mp 601 28233 28281
imp 19781 28131
imp 13556 28283
all 28284
all 28285
imp 28286 89
all 28287
imp 28288 89
spec 28287 1 3841
= 5 248
imp 28291 89
= 388 351
imp 28293 89
all 28294
imp 28295 89
= 389 27443
imp 28297 89
all 28298
imp 28299 89
imp 28300 89
imp 27442 28301
imp 28302 89
= 127 27443
imp 28304 89
all 28305
imp 28306 89
imp 28307 89
imp 27442 28308
imp 28309 89
imp 28303 28310
imp 28296 28311
= 248 19751
imp 28313 89
all 28314
imp 28315 89
imp 28316 89
imp 19749 28317
imp 28318 89
imp 28169 28319
imp 383 28320
all 28321
spec 28322 5 3841
spec 28312 1 28323
mp 910 28324 3841
* 387 267
s 28326
= 7 28327
imp 28328 89
all 28329
imp 28330 89
* 1 28327
+ 28332 5
= 1045 28333
imp 28334 89
all 28335
imp 28336 89
imp 28337 89
imp 28331 28338
imp 28339 89
imp 28340 28303
imp 28296 28341
imp 19805 28169
imp 383 28343
all 28344
spec 28345 5 3841
spec 28342 1 28346
mp 910 28347 3841
mp 19758 28348 3841
mp 27859 28325 28349
intro 28350
spec 19897 248 19898
spec 19904 248 19905
mp 1001 28353 3841
mp 19051 28352 28354
mp 28292 28355 3841
mp 910 28351 28356
mp 27743 3841 28357
intro 28358
* 6 312
s 28360
= 169 28361
imp 28362 89
all 28363
imp 28364 89
* 1 28361
+ 28366 17
= 127 28367
imp 28368 89
all 28369
imp 28370 89
imp 28371 89
imp 28365 28372
imp 28373 89
subst 19015 5 248 3841 19083
* 390 341
s 28376
= 7 28377
imp 28378 89
all 28379
imp 28380 89
* 1 28377
+ 28382 5
= 267 28383
imp 28384 89
all 28385
imp 28386 89
imp 28387 89
imp 28381 28388
imp 28389 89
* 352 312
s 28391
= 7 28392
imp 28393 89
all 28394
imp 28395 89
* 1 28392
+ 28397 5
= 127 28398
imp 28399 89
all 28400
imp 28401 89
imp 28402 89
imp 28396 28403
imp 28404 89
= 350 28377
imp 28406 89
all 28407
imp 28408 89
+ 28382 127
= 267 28410
imp 28411 89
all 28412
imp 28413 89
imp 28414 89
imp 28409 28415
imp 28416 89
* 352 267
s 28418
= 311 28419
imp 28420 89
all 28421
imp 28422 89
* 1 28419
+ 28424 248
= 1045 28425
imp 28426 89
all 28427
imp 28428 89
imp 28429 89
imp 28423 28430
imp 28431 89
= 7 28419
imp 28433 89
all 28434
imp 28435 89
+ 28424 5
= 1045 28437
imp 28438 89
all 28439
imp 28440 89
imp 28441 89
imp 28436 28442
imp 28443 89
imp 28444 13967
imp 28432 28445
* 313 1045
s 28447
= 169 28448
imp 28449 89
all 28450
imp 28451 89
* 1 28448
+ 28453 17
= 1166 28454
imp 28455 89
all 28456
imp 28457 89
imp 28458 89
imp 28452 28459
imp 28460 89
= 7 28448
imp 28462 89
all 28463
imp 28464 89
+ 28453 5
= 1166 28466
imp 28467 89
all 28468
imp 28469 89
imp 28470 89
imp 28465 28471
imp 28472 89
imp 28473 104
imp 28461 28474
all 28475
* 387 1166
s 28477
= 169 28478
imp 28479 89
all 28480
imp 28481 89
* 1 28478
+ 28483 17
= 1129 28484
imp 28485 89
all 28486
imp 28487 89
imp 28488 89
imp 28482 28489
imp 28490 89
= 7 28478
imp 28492 89
all 28493
imp 28494 89
+ 28483 5
= 1129 28496
imp 28497 89
all 28498
imp 28499 89
imp 28500 89
imp 28495 28501
imp 28502 89
imp 28503 104
imp 28491 28504
all 28505
all 28506
= 1158 695
imp 28508 89
all 28509
imp 28510 89
imp 28511 89
imp 693 28512
imp 28513 89
= 1158 845
imp 28515 89
all 28516
imp 28517 89
imp 28518 89
imp 844 28519
imp 28520 89
imp 28521 104
imp 28514 28522
all 28523
all 28524
all 28525
spec 858 341 3841
spec 28526 312 28527
spec 28507 248 28528
spec 28476 112 28529
spec 28446 1 28530
mp 28417 28531 3841
mp 28390 28532 3841
subst 28405 112 1 28533 3841
intro 28534
* 6 267
s 28536
= 169 28537
imp 28538 89
all 28539
imp 28540 89
* 1 28537
+ 28542 17
= 1045 28543
imp 28544 89
all 28545
imp 28546 89
imp 28547 89
imp 28541 28548
imp 28549 89
subst 14784 248 5 28375 14790
subst 28550 5 248 28551 3841
mp 28390 28535 28552
subst 28374 248 5 28375 28553
mp 27743 3841 28554
intro 28555
mp 28292 28359 28556
intro 28557
dne 28558
intro 28559
intro 28560
gen 28561
gen 28562
mp 28064 28290 28563
intro 28564
intro 28565
mp 28086 3841 3841
intro 28567
intro 28568
mp 28088 3841 28569
intro 28570
dne 28571
mp 28086 28566 28572
intro 28573
mp 28082 3841 3841
intro 28575
intro 28576
mp 28088 3841 28577
intro 28578
dne 28579
mp 28082 28574 28580
intro 28581
mp 28089 28582 3841
mp 28289 3841 28583
intro 28584
gen 28585
mp 28091 28282 28586
intro 28587
dne 28588
mp 28067 3841 28589
intro 28590
gen 28591
mp 28043 28060 28592
intro 28593
dne 28594
mp 28041 3841 28595
intro 28596
gen 28597
mp 27985 28030 28598
intro 28599
dne 28600
intro 28601
= 25 168
imp 28603 89
all 28604
imp 28605 89
imp 186 108
imp 28606 28607
spec 124 193 28224
spec 28608 17 28609
spec 102 1 3841
mp 102 28610 28611
mp 656 28612 3841
mp 518 28602 28613
intro 28614
intro 28615
gen 28616
mp 28005 28029 28617
mp 27988 27992 28618
intro 28619
intro 28620
intro 28621
gen 28622
gen 28623
gen 28624
gen 28625
mp 892 27975 28626
intro 28627
+ 703 5
= 28629 248
imp 28630 89
all 28631
imp 28632 89
imp 28633 89
imp 844 28634
imp 28635 89
+ 703 17
= 28637 248
imp 28638 89
all 28639
imp 28640 89
imp 28641 89
imp 693 28642
imp 28643 89
= 388 28069
imp 28645 89
all 28646
imp 28647 89
* 28069 1
+ 28649 112
= 28650 389
imp 28651 89
all 28652
imp 28653 89
imp 28654 89
imp 28648 28655
imp 28656 89
= 7 28069
imp 28658 89
all 28659
imp 28660 89
+ 28649 5
= 28662 389
imp 28663 89
all 28664
imp 28665 89
imp 28666 89
imp 28661 28667
imp 28668 89
imp 28669 6522
imp 28657 28670
* 28104 1
+ 28672 17
= 28673 351
imp 28674 89
all 28675
imp 28676 89
imp 28677 89
imp 28108 28678
imp 28679 89
= 7 28104
imp 28681 89
all 28682
imp 28683 89
+ 28672 5
= 28685 351
imp 28686 89
all 28687
imp 28688 89
imp 28689 89
imp 28684 28690
imp 28691 89
imp 28692 104
imp 28680 28693
all 28694
= 815 312
imp 28696 89
all 28697
imp 28698 89
imp 28699 89
imp 814 28700
imp 28701 89
= 542 312
imp 28703 89
all 28704
imp 28705 89
imp 28706 89
imp 540 28707
imp 28708 89
imp 28709 104
imp 28702 28710
all 28711
all 28712
spec 834 127 3841
spec 28713 272 28714
spec 28695 5 28715
spec 28671 1 28716
+ 28074 5
= 389 28718
imp 28719 89
all 28720
imp 28721 89
imp 28722 89
imp 28661 28723
imp 28724 89
imp 28725 28669
* 746 1
+ 28727 5
= 28728 351
imp 28729 89
all 28730
imp 28731 89
imp 28732 89
imp 750 28733
imp 28734 89
imp 759 28735
all 28736
= 312 279
imp 28738 89
all 28739
imp 28740 89
imp 28741 89
imp 277 28742
imp 28743 89
= 556 312
imp 28745 89
all 28746
imp 28747 89
imp 28748 89
imp 277 28749
imp 28750 89
imp 28744 28751
all 28752
all 28753
spec 839 127 3841
spec 28754 112 28755
spec 28737 17 28756
spec 28726 5 28757
mp 702 28758 3841
mp 28644 28717 28759
spec 28726 1 28757
mp 852 28761 3841
mp 28636 28760 28762
intro 28763
intro 28764
gen 28765
gen 28766
gen 28767
gen 28768
gen 28769
mp 859 28628 28770
intro 28771
mp 277 3841 3841
intro 28773
intro 28774
mp 285 3841 28775
intro 28776
dne 28777
mp 277 3841 28778
mp 283 3841 3841
intro 28780
intro 28781
mp 285 3841 28782
intro 28783
dne 28784
spec 28639 1 3841
* 661 5
+ 28787 17
= 28788 1
subst 25915 127 279 3841 26027
= 28788 42
= 703 694
spec 66 273 3841
spec 28792 1 28793
refl 556
law 28795
subst 28791 555 278 28794 28796
subst 28789 279 127 28790 28797
mp 557 28786 28798
intro 28799
mp 28641 3841 28800
intro 28801
gen 28802
mp 282 28785 28803
intro 28804
dne 28805
mp 560 28779 28806
intro 28807
intro 28808
gen 28809
gen 28810
gen 28811
gen 28812
mp 840 28772 28813
intro 28814
imp 801 89
all 28816
+ 796 17
= 797 28818
= 14792 19171
imp 28820 22383
spec 26011 17 26012
spec 28821 796 28822
+ 14082 127
= 28824 1
+ 22773 112
+ 14082 112
= 28826 28827
imp 518 6522
imp 121 28829
spec 214 5 3841
spec 28830 1 28831
= 388 310
imp 28833 89
all 28834
imp 28835 89
+ 1386 112
= 28837 389
+ 22773 127
= 28839 389
imp 28840 204
imp 28838 28841
imp 20912 28842
+ 391 127
= 28844 351
+ 23757 248
= 28846 351
imp 28847 204
imp 28845 28848
imp 21039 28849
all 28850
+ 353 248
= 28852 312
+ 23619 17
= 28854 312
imp 28855 204
imp 28853 28856
imp 13488 28857
all 28858
all 28859
+ 314 112
= 28861 341
* 313 1
+ 28863 17
= 28864 341
imp 28865 204
imp 28862 28866
imp 21664 28867
all 28868
all 28869
all 28870
= 797 267
= 800 267
imp 28873 204
imp 28872 28874
imp 795 28875
all 28876
all 28877
all 28878
all 28879
spec 809 248 3841
spec 28880 127 28881
spec 28871 17 28882
spec 28860 112 28883
spec 28851 1 28884
spec 28843 5 28885
mp 28836 28886 3841
mp 801 28887 3841
mp 798 28888 3841
mp 108 28832 28889
= 28824 389
= 28826 389
imp 28892 518
imp 28891 28893
imp 21357 28894
+ 391 248
= 28896 351
+ 23757 127
= 28898 351
imp 28899 204
imp 28897 28900
imp 21462 28901
all 28902
+ 353 389
= 28904 312
imp 28905 28856
imp 21562 28906
all 28907
all 28908
spec 28871 112 28882
spec 28909 17 28910
spec 28903 5 28911
spec 28895 1 28912
mp 795 28913 3841
mp 798 28914 3841
mp 801 28915 3841
mp 204 28890 28916
subst 19015 5 1 28917 19083
subst 6565 1 5 28918 7683
refl 28818
law 28920
subst 28828 5 1 28919 28921
= 1 28837
refl 800
law 28924
subst 28923 800 248 3841 28925
subst 25901 800 28818 28922 28926
subst 28825 248 28818 28927 3841
mp 28819 28823 28928
mp 13966 3841 28929
intro 28930
gen 28931
mp 28817 3841 28932
intro 28933
dne 28934
mp 37 3841 28935
intro 28936
gen 28937
mp 818 3841 28938
intro 28939
dne 28940
intro 28941
mp 826 3841 3841
intro 28943
intro 28944
mp 828 3841 28945
intro 28946
dne 28947
mp 826 28942 28948
intro 28949
mp 540 3841 3841
intro 28951
intro 28952
mp 828 3841 28953
intro 28954
dne 28955
mp 540 28950 28956
intro 28957
mp 829 28958 3841
intro 28959
mp 819 3841 3841
intro 28961
intro 28962
mp 821 3841 28963
intro 28964
dne 28965
mp 819 28960 28966
intro 28967
mp 814 3841 3841
intro 28969
intro 28970
mp 821 3841 28971
intro 28972
dne 28973
mp 814 28968 28974
intro 28975
mp 822 28976 3841
intro 28977
intro 28978
gen 28979
gen 28980
gen 28981
gen 28982
mp 835 28815 28983
intro 28984
s 28824
+ 28986 1
= 28987 28824
imp 28988 89
all 28989
imp 28990 89
spec 181 797 3841
+ 28837 1
= 28993 28824
imp 28994 89
all 28995
imp 28996 89
= 28987 28837
imp 28998 89
all 28999
imp 29000 89
+ 14437 248
s 29002
+ 29003 1
+ 23397 127
= 29004 29005
imp 29006 89
all 29007
imp 29008 89
+ 29005 1
= 29010 5
imp 29011 89
all 29012
imp 29013 89
= 29004 5
imp 29015 89
all 29016
imp 29017 89
imp 29014 29018
imp 29009 29019
+ 3844 389
s 29021
+ 29022 1
= 29023 17
imp 29024 89
all 29025
imp 29026 89
= 29023 5
imp 29028 89
all 29029
imp 29030 89
imp 108 29031
imp 29027 29032
all 29033
s 797
spec 125 29035 3841
spec 29034 800 29036
spec 29020 797 29037
+ 14082 310
+ 29039 1
= 29040 28837
imp 29041 89
all 29042
imp 29043 89
= 28987 29039
imp 29045 89
all 29046
imp 29047 89
+ 14437 390
= 29004 29049
imp 29050 89
all 29051
imp 29052 89
+ 29049 1
= 29054 5
imp 29055 89
all 29056
imp 29057 89
imp 29058 29018
imp 29053 29059
+ 796 349
spec 29034 29061 29036
spec 29060 800 29062
+ 14082 349
+ 29064 1
= 29065 29039
imp 29066 89
all 29067
imp 29068 89
= 28987 29064
imp 29070 89
all 29071
imp 29072 89
+ 14437 310
= 29004 29074
imp 29075 89
all 29076
imp 29077 89
+ 29074 1
= 29079 5
imp 29080 89
all 29081
imp 29082 89
imp 29083 29018
imp 29078 29084
+ 796 387
spec 29034 29086 29036
spec 29085 29061 29087
= 29035 29086
= 28986 1
imp 29090 29018
spec 110 29035 3841
spec 29091 29086 29092
= 1 29064
addS 796 112
law 29095
refl 29086
law 29097
subst 29094 29086 29035 29096 29098
mp 29089 29093 29099
mp 29073 29088 29100
+ 14082 1
= 29102 14082
imp 29103 89
all 29104
imp 29105 89
+ 14437 1
= 29107 14437
imp 29108 89
all 29109
imp 29110 89
+ 14437 5
= 29079 29112
imp 29113 89
all 29114
imp 29115 89
imp 16863 29116
imp 29111 29117
+ 3844 1
= 29119 3844
imp 29120 89
all 29121
imp 29122 89
+ 3844 17
+ 29124 1
+ 3844 5
= 29125 29126
imp 29127 89
all 29128
imp 29129 89
imp 108 29130
imp 29123 29131
all 29132
+ 4019 1
= 29134 112
imp 29135 89
all 29136
imp 29137 89
+ 4019 17
+ 29139 1
= 29140 135
imp 29141 89
all 29142
imp 29143 89
imp 108 29144
imp 29138 29145
all 29146
all 29147
spec 144 796 3841
spec 29148 796 29149
spec 29133 387 29150
spec 29118 349 29151
spec 92 796 3841
mp 29106 29152 29153
mp 795 29154 3841
mp 29069 29101 29155
mp 29048 29063 29156
+ 1386 1
= 29158 28837
imp 29159 89
all 29160
imp 29161 89
= 29040 1386
imp 29163 89
all 29164
imp 29165 89
= 29054 23397
imp 29167 89
all 29168
imp 29169 89
+ 23397 1
= 29171 5
imp 29172 89
all 29173
imp 29174 89
imp 29175 29058
imp 29170 29176
+ 3844 352
+ 29178 1
= 29179 17
imp 29180 89
all 29181
imp 29182 89
= 29179 5
imp 29184 89
all 29185
imp 29186 89
imp 108 29187
imp 29183 29188
all 29189
spec 125 29061 3841
spec 29190 799 29191
spec 29177 800 29192
* 310 168
+ 29194 1
= 29195 1386
imp 29196 89
all 29197
imp 29198 89
= 29040 29194
imp 29200 89
all 29201
imp 29202 89
* 390 387
= 29054 29204
imp 29205 89
all 29206
imp 29207 89
+ 29204 1
= 29209 5
imp 29210 89
all 29211
imp 29212 89
imp 29213 29058
imp 29208 29214
* 349 6
spec 29190 29216 29191
spec 29215 799 29217
= 29061 29216
= 29039 1
imp 29220 29058
spec 110 29061 3841
spec 29221 29216 29222
= 1 29194
mulS 349 5
law 29225
refl 29216
law 29227
subst 29224 29216 29061 29226 29228
mp 29219 29223 29229
mp 29203 29218 29230
= 29209 391
imp 29232 89
all 29233
imp 29234 89
imp 14270 29235
imp 14436 29236
= 1107 352
imp 29238 89
all 29239
imp 29240 89
+ 16959 1
= 29242 353
imp 29243 89
all 29244
imp 29245 89
imp 108 29246
imp 29241 29247
all 29248
* 313 17
+ 29250 1
= 29251 148
imp 29252 89
all 29253
imp 29254 89
imp 108 29255
imp 15169 29256
all 29257
all 29258
spec 157 349 3841
spec 29259 349 29260
spec 29249 6 29261
spec 29237 1 29262
mp 14432 29263 14470
mp 186 29264 3841
mp 29199 29231 29265
mp 29166 29193 29266
= 800 800
spec 29160 17 3841
mp 29268 29269 28925
intro 29270
mp 29162 29267 29271
mp 29044 29157 29272
mp 29001 29038 29273
= 800 797
= 28837 1
imp 29276 29014
spec 110 800 3841
spec 29277 797 29278
= 1 28824
refl 797
law 29281
subst 29280 797 248 3841 29282
subst 29276 248 797 29283 3841
mp 29275 29279 29284
mp 28997 29274 29285
mp 28991 28992 29286
intro 29287
mp 186 29288 26545
intro 29289
dne 29290
intro 29291
intro 29292
intro 29293
gen 29294
gen 29295
gen 29296
gen 29297
gen 29298
gen 29299
mp 810 28985 29300
intro 29301
imp 6565 89
spec 210 1 3841
spec 209 5 29304
imp 526 518
spec 206 5 3841
spec 29306 1 29307
mp 200 29308 3841
mp 204 29305 29309
imp 6522 121
spec 110 5 3841
spec 29311 1 29312
subst 6565 1 5 3841 7683
mp 104 29313 29314
mp 108 3841 29315
intro 29316
mp 29303 29310 29317
intro 29318
gen 29319
gen 29320
mp 791 29302 29321
intro 29322
+ 5 278
= 29324 127
spec 20680 278 3841
* 5 661
+ 17 29327
= 29328 1
= 25 42
spec 15 5 3841
spec 29330 278 29331
subst 29329 279 127 28790 29332
mp 29325 29326 29333
intro 29334
mp 20682 3841 29335
intro 29336
gen 29337
mp 282 28785 29338
intro 29339
dne 29340
intro 29341
gen 29342
gen 29343
gen 29344
gen 29345
mp 788 29323 29346
intro 29347
* 6 248
s 29349
* 29350 1
* 28069 17
s 29352
= 29351 29353
imp 29354 89
all 29355
imp 29356 89
imp 21942 29357
all 29358
imp 29359 89
all 29360
imp 204 605
imp 483 29362
all 29363
* 6 389
s 29365
* 29366 1
* 19688 17
s 29368
= 29367 29369
imp 29370 89
all 29371
imp 29372 89
imp 656 29373
all 29374
imp 29375 89
all 29376
imp 29377 89
imp 29364 29378
imp 597 29379
spec 675 17 3841
spec 29380 5 29381
mp 726 29382 3841
mp 733 29383 3841
+ 28074 112
= 5 29385
imp 29386 89
all 29387
imp 29388 89
imp 29389 89
imp 28648 29390
imp 29391 89
imp 925 27743
imp 910 29393
all 29394
all 29395
imp 29396 89
imp 29392 29397
imp 29398 89
imp 29399 89
all 29400
imp 29401 89
s 28787
* 660 248
+ 29404 17
* 29403 29405
+ 248 29406
= 29407 695
imp 29408 89
all 29409
imp 29410 89
imp 29411 89
imp 693 29412
imp 29413 89
* 28104 112
s 29415
* 28103 351
+ 29417 127
* 29416 29418
+ 351 29419
= 29420 752
imp 29421 89
all 29422
imp 29423 89
imp 29424 89
imp 750 29425
imp 29426 89
imp 759 29427
imp 744 29428
all 29429
all 29430
imp 29431 89
imp 29414 29432
imp 29433 89
s 555
* 272 127
+ 29436 5
* 29435 29437
+ 127 29438
spec 29400 29439 3841
= 25 660
imp 29441 89
all 29442
imp 29443 89
imp 121 19903
spec 175 5 3841
spec 29445 272 29446
= 128 660
imp 29448 89
all 29449
imp 29450 89
imp 27562 121
imp 16062 29452
= 128 17
imp 29454 89
all 29455
imp 29456 89
imp 108 863
imp 29457 29458
all 29459
spec 125 5 3841
spec 29460 112 29461
spec 29453 272 29462
mp 3560 29463 3841
+ 15863 1
= 29465 660
imp 29466 89
all 29467
imp 29468 89
= 128 15863
imp 29470 89
all 29471
imp 29472 89
= 2190 8168
imp 29474 89
all 29475
imp 29476 89
+ 8168 1
= 29478 5
imp 29479 89
all 29480
imp 29481 89
imp 29482 27562
imp 29477 29483
= 1114 17
imp 29485 89
all 29486
imp 29487 89
imp 108 14743
imp 29488 29489
all 29490
spec 125 112 3841
spec 29491 14565 29492
spec 29484 272 29493
= 112 14565
imp 13967 27562
spec 110 112 3841
spec 29496 14565 29497
= 1 15863
refl 14565
law 29500
subst 29499 14565 112 15876 29501
mp 29495 29498 29502
mp 29473 29494 29503
= 29478 796
imp 29505 89
all 29506
imp 29507 89
imp 27562 29508
imp 22638 29509
= 470 310
imp 29511 89
all 29512
imp 29513 89
+ 14168 1
= 29515 1386
imp 29516 89
all 29517
imp 29518 89
imp 108 29519
imp 29514 29520
all 29521
= 29515 148
imp 29523 89
all 29524
imp 29525 89
imp 108 29526
imp 726 29527
all 29528
all 29529
spec 157 51 3841
spec 29530 168 29531
spec 29522 112 29532
spec 29510 112 29533
mp 22634 29534 22647
spec 92 112 3841
mp 21775 29535 29536
mp 29469 29504 29537
mp 29451 29464 29538
mp 29444 29447 29539
mp 693 3841 29540
* 1 29437
+ 29542 127
* 29543 273
+ 29544 5
= 29439 29545
spec 29409 29543 3841
s 703
* 29548 29405
+ 248 29549
* 1 29405
+ 29551 248
* 29552 661
+ 29553 17
= 29550 29554
s 28649
* 28068 389
+ 29557 5
* 29556 29558
+ 389 29559
* 1 29558
+ 29561 389
* 29562 28069
+ 29563 5
= 29560 29564
all 29565
s 28672
* 28103 17
+ 29568 5
* 29567 29569
+ 17 29570
* 1 29569
+ 29572 17
* 29573 28104
+ 29574 5
= 29571 29575
all 29576
all 29577
spec 688 272 3841
spec 29578 127 29579
spec 29566 5 29580
spec 29555 1 29581
mp 29546 29547 29582
intro 29583
mp 29411 29541 29584
intro 29585
mp 29414 3841 29586
= 28727 29419
imp 29588 89
all 29589
imp 29590 89
* 27305 1
= 29592 5
imp 29593 89
all 29594
imp 29595 89
= 18928 27342
imp 29597 89
all 29598
imp 29599 89
imp 29600 89
imp 27341 29601
imp 29602 89
imp 29596 29603
imp 27349 29604
+ 29557 112
* 29353 29606
= 169 27351
imp 29608 89
all 29609
imp 29610 89
+ 27356 17
= 341 29612
imp 29613 89
all 29614
imp 29615 89
imp 29616 89
imp 29611 29617
imp 29618 89
* 27351 1
= 29620 5
imp 29621 89
all 29622
imp 29623 89
+ 341 5
= 29625 29612
imp 29626 89
all 29627
imp 29628 89
imp 29629 89
imp 29611 29630
imp 29631 89
imp 29624 29632
imp 29619 29633
all 29634
= 169 27867
imp 29636 89
all 29637
imp 29638 89
+ 27872 17
= 267 29640
imp 29641 89
all 29642
imp 29643 89
imp 29644 89
imp 29639 29645
imp 29646 89
* 27867 1
= 29648 5
imp 29649 89
all 29650
imp 29651 89
+ 267 5
= 29653 29640
imp 29654 89
all 29655
imp 29656 89
imp 29657 89
imp 29639 29658
imp 29659 89
imp 29652 29660
imp 29647 29661
all 29662
all 29663
= 1045 695
imp 29665 89
all 29666
imp 29667 89
imp 29668 89
imp 693 29669
imp 29670 89
+ 1045 5
= 29672 695
imp 29673 89
all 29674
imp 29675 89
imp 29676 89
imp 693 29677
imp 29678 89
imp 707 29679
imp 29671 29680
all 29681
all 29682
all 29683
spec 721 389 3841
spec 29684 248 29685
spec 29664 5 29686
spec 29635 1 29687
spec 29605 29607 29688
mp 759 29689 3841
= 28727 29416
imp 29691 89
all 29692
imp 29693 89
* 390 351
s 29695
* 29696 127
s 29697
= 29592 29698
imp 29699 89
all 29700
imp 29701 89
* 29698 5
= 29592 29703
imp 29704 89
all 29705
imp 29706 89
imp 29702 29707
= 29620 17
imp 29709 89
all 29710
imp 29711 89
= 29620 69
imp 29713 89
all 29714
imp 29715 89
imp 29712 29716
all 29717
spec 503 29350 3841
spec 29718 29353 29719
spec 29708 29606 29720
* 6 351
s 29722
* 29723 1
= 29724 29698
imp 29725 89
all 29726
imp 29727 89
imp 2988 29728
spec 29729 5 3841
mp 744 29730 3841
mp 29694 29721 29731
mp 29591 29690 29732
intro 29733
intro 29734
gen 29735
gen 29736
mp 29431 29587 29737
intro 29738
mp 29434 29440 29739
intro 29740
mp 29402 3841 29741
intro 29742
gen 29743
mp 29361 29384 29744
intro 29745
dne 29746
intro 29747
intro 29748
intro 29749
gen 29750
gen 29751
gen 29752
gen 29753
mp 783 29348 29754
intro 29755
mp 693 3841 3841
intro 29757
intro 29758
mp 701 3841 29759
intro 29760
dne 29761
mp 693 3841 29762
mp 699 3841 3841
intro 29764
intro 29765
mp 701 3841 29766
intro 29767
dne 29768
+ 389 17
= 29770 29385
imp 29771 89
all 29772
imp 29773 89
= 28649 17
imp 29775 89
all 29776
+ 28109 127
= 1477 29778
imp 29779 89
all 29780
imp 29781 89
* 8 28069
+ 29783 112
= 29770 29784
spec 29780 8 3841
* 18 28104
+ 29787 127
= 19171 29788
* 5 28069
+ 29790 112
subst 11482 389 29791 3841 11597
* 17 28104
+ 29793 127
+ 29794 1
= 29795 29788
* 28104 5
= 1 29797
refl 28649
law 29799
subst 29798 28649 17 3841 29800
subst 13969 17 28649 29801 13977
+ 29794 29797
= 29803 1
* 1 7712
+ 2053 112
+ 24019 29806
+ 5 29807
+ 8162 29808
+ 29805 29809
+ 1 29810
= 1 29788
= 29788 1
+ 24019 2053
+ 5 29814
+ 8162 29815
+ 29805 29816
+ 1 29817
+ 29818 112
+ 24038 11714
+ 17 29820
+ 3708 29821
+ 25194 29822
+ 5 29823
+ 29824 127
= 29825 1
+ 29817 112
+ 1 29827
+ 29823 127
+ 5 29829
= 29830 8
= 29829 1
+ 29816 112
+ 29805 29833
+ 29822 127
+ 25194 29835
+ 25194 1
= 29836 29837
= 29835 1
+ 29815 112
+ 8162 29840
+ 29821 127
+ 3708 29842
+ 3708 1
= 29843 29844
= 29842 1
+ 29814 112
+ 5 29847
+ 29820 127
+ 17 29849
= 29850 25
+ 29820 1
+ 11714 1
+ 24038 29853
= 29852 29854
+ 24168 5
+ 29856 1
+ 24168 8
= 29857 29858
all 29859
spec 23 24019 3841
spec 29860 2053 29861
spec 29855 112 29862
refl 29848
law 29864
subst 29851 29847 29807 29863 29865
+ 29821 1
+ 17 29852
= 29867 29868
+ 112 8
= 159 29870
all 29871
spec 23 5 3841
spec 29872 29814 29873
spec 29869 112 29874
subst 29846 29848 29808 29866 29875
refl 29841
law 29877
subst 29845 29840 29808 29876 29878
+ 29822 1
+ 3708 29867
= 29880 29881
+ 11709 5
+ 29883 1
+ 11709 8
= 29884 29885
all 29886
spec 23 8162 3841
spec 29887 29815 29888
spec 29882 112 29889
subst 29839 29841 29809 29879 29890
refl 29834
law 29892
subst 29838 29833 29809 29891 29893
+ 29823 1
+ 25194 29880
= 29895 29896
+ 11603 5
+ 29898 1
+ 11603 8
= 29899 29900
all 29901
spec 23 29805 3841
spec 29902 29816 29903
spec 29897 112 29904
subst 29832 29834 29810 29894 29905
refl 29828
law 29907
subst 29831 29827 29810 29906 29908
+ 29824 1
+ 5 29895
= 29910 29911
spec 22 29817 14823
spec 29912 112 29913
subst 29826 29828 29811 29909 29914
= 29788 14792
= 29787 1
+ 7712 248
+ 51 29918
* 13 29919
+ 5 17
+ 7716 389
+ 51 29922
* 29921 29923
= 29924 1
+ 29805 8162
+ 1 29926
+ 29927 29815
+ 25194 3708
+ 5 29929
+ 29930 29821
= 29931 1
+ 29926 29815
+ 1 29933
+ 29929 29821
+ 5 29935
= 29936 8
+ 29929 1
+ 25194 29844
= 29938 29939
spec 29902 8162 29903
spec 29940 29815 29941
refl 29934
law 29943
subst 29937 29933 29817 29942 29944
+ 29930 1
+ 5 29938
= 29946 29947
spec 22 29926 14823
spec 29948 29815 29949
subst 29932 29934 29818 29945 29950
* 1 29919
* 5 29919
+ 29952 29953
* 5 29923
* 17 29923
+ 29955 29956
= 29957 1
+ 29927 29953
+ 29930 29956
= 29960 29946
= 29956 1
* 5 29918
+ 22364 29963
* 17 51
* 17 29922
+ 29965 29966
= 29967 1
+ 5 29963
+ 17 29966
= 29970 25
* 17 8108
+ 24038 70
= 29972 29973
spec 25142 7712 25143
spec 29974 248 29975
refl 29969
law 29977
subst 29971 29963 29814 29976 29978
+ 1 29966
= 29967 29980
spec 53 5 3841
refl 29964
law 29983
subst 29981 22364 5 29982 29984
subst 29968 29969 29815 29979 29985
* 17 470
+ 29965 70
= 29987 29988
spec 25142 51 25143
spec 29989 29918 29990
subst 29962 29964 29815 29986 29991
refl 29959
law 29993
subst 29961 29953 29815 29992 29994
+ 1 29956
= 29957 29996
= 29955 1
* 1 29918
+ 52 29999
* 5 29922
+ 22364 30001
= 30002 1
+ 1 29999
+ 5 30001
= 30005 8
* 5 8108
+ 25194 59
= 30007 30008
spec 74 1 3841
spec 73 7712 30010
spec 30009 248 30011
refl 30004
law 30013
subst 30006 29999 29926 30012 30014
+ 1 30001
= 30002 30016
refl 30000
law 30018
subst 30017 52 1 22367 30019
subst 30003 30004 29927 30015 30020
* 5 470
+ 22364 59
= 30022 30023
spec 73 51 30010
spec 30024 29918 30025
subst 29998 30000 29927 30021 30026
refl 29954
law 30028
subst 29997 29952 29927 30027 30029
subst 29958 29959 29928 29995 30030
* 29921 1
+ 59 70
= 30032 30033
spec 80 1 3841
spec 79 5 30035
spec 30034 29919 30036
subst 29925 29954 29928 30031 30037
subst 29925 29928 29818 29951 30038
* 13 28069
* 29921 28104
= 30041 30032
= 28104 1
+ 29918 51
+ 29922 51
= 30045 1
+ 7712 15824
+ 7716 470
+ 51 8108
= 30048 30049
+ 8083 8
+ 8083 1
+ 5 30052
= 30051 30053
all 30054
spec 34 7712 3841
spec 30055 51 30056
spec 30050 248 30057
+ 7712 3614
+ 7716 14685
= 30060 8108
refl 30059
law 30062
subst 30061 3614 15824 15830 30063
+ 29922 1
+ 7716 1114
= 30065 30066
+ 8084 1
= 30068 30051
all 30069
spec 23 7712 3841
spec 30070 248 30071
spec 30067 51 30072
subst 30046 30059 30047 30064 30073
subst 30046 30047 29919 30058 30074
s 29918
= 1 30045
+ 29918 0
s 30078
+ 29922 0
s 30080
= 30081 193
add0 29918
law 30083
refl 30079
law 30085
subst 30082 30078 29918 30084 30086
addS 29918 0
law 30088
subst 30046 30079 30076 30087 30089
refl 30044
law 30091
subst 30077 30044 30076 30090 30092
= 28104 193
= 28103 1
* 14802 248
* 15824 389
= 30097 1
+ 248 7712
spec 15828 7712 15829
+ 8168 7712
+ 8170 7716
+ 1 7716
= 30102 30103
refl 30101
law 30105
subst 30104 8168 248 8181 30106
= 25149 25151
spec 7976 127 7977
spec 30108 248 30109
subst 30098 30101 30099 30107 30110
subst 30098 30099 29918 30100 30111
= 28103 7856
refl 28068
law 30114
subst 30113 349 14802 16000 30115
subst 30095 30096 29918 30112 30116
refl 28069
law 30118
subst 30094 28068 29918 30117 30119
subst 30043 30076 30044 30093 30120
subst 30043 30044 29919 30075 30121
refl 30040
law 30123
subst 30042 28069 29919 30122 30124
= 29787 28109
spec 29330 1 29331
refl 29783
law 30128
subst 30126 8 13 30127 30129
subst 29917 30040 29920 30125 30130
subst 29917 29920 29818 30039 30131
refl 29784
law 30133
subst 29916 29783 29818 30132 30134
subst 29813 29819 29811 29915 30135
subst 29812 29784 29811 30136 30134
+ 29808 29927
+ 11714 127
+ 24038 30139
+ 17 30140
+ 30141 29930
= 30142 1
+ 8162 29807
+ 29805 30144
+ 1 30145
+ 5 30146
+ 3708 30140
+ 25194 30148
+ 5 30149
+ 17 30150
= 30151 1
+ 5 30145
+ 1 30153
+ 17 30149
+ 5 30155
= 30156 8
= 30155 1
+ 5 30144
+ 29805 30159
+ 17 30148
+ 25194 30161
= 30162 29837
+ 17 29844
+ 3708 25
= 30164 30165
+ 5 113
= 29870 30167
all 30168
spec 34 5 3841
spec 30169 8162 30170
spec 30166 29807 30171
refl 30160
law 30173
subst 30163 30159 29809 30172 30174
+ 17 29837
+ 25194 25
= 30176 30177
spec 30169 29805 30170
spec 30178 30144 30179
subst 30158 30160 29810 30175 30180
refl 30154
law 30182
subst 30157 30153 29810 30181 30183
spec 30169 1 30170
spec 32 30145 30185
subst 30152 30154 29811 30184 30186
+ 29807 29927
+ 5 30188
+ 30140 29930
+ 17 30190
= 30191 25
= 30190 1
+ 8162 29806
+ 29805 30194
+ 1 30195
+ 24019 30196
+ 3708 30139
+ 25194 30198
+ 5 30199
+ 24038 30200
= 30201 1
+ 24019 30195
+ 1 30203
+ 24038 30199
+ 5 30205
= 30206 8
= 30205 1
+ 24019 30194
+ 29805 30209
+ 24038 30198
+ 25194 30211
= 30212 29837
+ 24038 29844
+ 24038 1
+ 3708 30215
= 30214 30216
+ 24168 1
+ 5 30218
= 29858 30219
all 30220
spec 34 24019 3841
spec 30221 8162 30222
spec 30217 29806 30223
refl 30210
law 30225
subst 30213 30209 30144 30224 30226
+ 24038 29837
+ 25194 30215
= 30228 30229
spec 30221 29805 30222
spec 30230 30194 30231
subst 30208 30210 30145 30227 30232
refl 30204
law 30234
subst 30207 30203 30145 30233 30235
+ 24038 8
+ 5 30215
= 30237 30238
spec 30221 1 30222
spec 30239 30195 30240
subst 30202 30204 30146 30236 30241
+ 29806 29927
+ 24019 30243
+ 30139 29930
+ 24038 30245
= 30246 30215
= 30245 1
+ 8162 112
+ 29805 30249
+ 1 30250
+ 2053 30251
+ 3708 127
+ 25194 30253
+ 5 30254
+ 11714 30255
= 30256 1
+ 2053 30250
+ 1 30258
+ 11714 30254
+ 5 30260
= 30261 8
= 30260 1
+ 2053 30249
+ 29805 30264
+ 11714 30253
+ 25194 30266
= 30267 29837
+ 11714 29844
+ 3708 29853
= 30269 30270
+ 11716 8
+ 5 23515
= 30272 30273
all 30274
spec 34 2053 3841
spec 30275 8162 30276
spec 30271 112 30277
refl 30265
law 30279
subst 30268 30264 30194 30278 30280
+ 11714 29837
+ 25194 29853
= 30282 30283
spec 30275 29805 30276
spec 30284 30249 30285
subst 30263 30265 30195 30281 30286
refl 30259
law 30288
subst 30262 30258 30195 30287 30289
+ 11714 8
+ 5 29853
= 30291 30292
spec 30275 1 30276
spec 30293 30250 30294
subst 30257 30259 30196 30290 30295
+ 112 29927
+ 2053 30297
+ 127 29930
+ 11714 30299
= 30300 29853
= 30299 1
+ 112 29926
+ 1 30303
+ 127 29929
+ 5 30305
= 30306 8
= 30305 1
+ 112 8162
+ 29805 30309
+ 127 3708
+ 25194 30311
= 30312 29837
spec 19207 8162 19208
refl 30310
law 30315
subst 30313 30309 30249 30314 30316
+ 127 29837
+ 25194 128
= 30318 30319
+ 248 8
= 30321 14821
all 30322
spec 34 112 3841
spec 30323 29805 30324
spec 30320 8162 30325
subst 30308 30310 30250 30317 30326
refl 30304
law 30328
subst 30307 30303 30250 30327 30329
+ 5 128
= 23542 30331
spec 30323 1 30324
spec 30332 29926 30333
subst 30302 30304 30251 30330 30334
refl 30298
law 30336
subst 30301 30297 30251 30335 30337
+ 30139 1
+ 11714 128
= 30339 30340
+ 11716 5
+ 30342 1
= 30343 30272
all 30344
spec 23 2053 3841
spec 30345 112 30346
spec 30341 29927 30347
subst 30248 30298 30252 30338 30348
subst 30248 30252 30196 30296 30349
refl 30244
law 30351
subst 30247 30243 30196 30350 30352
+ 30140 1
+ 24038 30339
= 30354 30355
spec 29860 29806 29861
spec 30356 29927 30357
subst 30193 30244 30197 30353 30358
subst 30193 30197 30146 30242 30359
refl 30189
law 30361
subst 30192 30188 30146 30360 30362
+ 30141 1
+ 17 30354
= 30364 30365
spec 29872 29807 29873
spec 30366 29927 30367
subst 30143 30189 30147 30363 30368
subst 30143 30147 29811 30187 30369
+ 29808 28649
+ 30141 29797
= 30372 30364
= 29797 1
* 29919 1
* 29923 5
= 30376 1
* 29918 1
+ 55 30378
* 29922 5
+ 252 30380
= 30381 1
+ 1 30378
+ 5 30380
= 30384 8
= 30380 1
* 7712 1
+ 30387 7744
* 7716 5
+ 30389 7798
= 30390 1
+ 29805 7744
+ 25194 7798
= 30393 29837
refl 30392
law 30395
subst 30394 7744 8162 24542 30396
= 30390 25158
= 30389 1
* 127 8162
* 248 3708
= 30401 1
* 13704 248
* 2053 1
* 5 7744
= 30404 30405
spec 85 127 16817
spec 30406 248 30407
* 15908 248
* 15912 389
= 30410 7856
= 7744 8162
spec 66 127 3841
spec 30412 1 30413
refl 30409
law 30415
subst 30411 15908 13704 30414 30416
= 1 30410
spec 7802 1 7803
spec 24491 248 30419
subst 30418 30409 30400 30420 30416
subst 30402 30409 30403 30417 30421
subst 30402 30403 29805 30408 30422
* 127 7744
* 248 7798
= 30425 7744
refl 30424
law 30427
subst 30426 7744 8162 24542 30428
spec 8073 1 8074
subst 30399 30424 30400 30429 30430
subst 30399 30400 29805 30423 30431
refl 30388
law 30433
subst 30398 30387 29805 30432 30434
subst 30391 30392 29926 30397 30435
* 29922 1
+ 8071 7775
= 30437 30438
spec 8089 248 8090
spec 30439 1 30440
subst 30386 30388 29926 30436 30441
refl 30383
law 30443
subst 30385 30378 29926 30442 30444
+ 1 30380
= 30381 30446
refl 30379
law 30448
subst 30447 55 1 25160 30449
subst 30382 30383 29927 30445 30450
* 29923 1
+ 55 30437
= 30452 30453
spec 7976 29918 7977
spec 30454 1 30455
subst 30377 30379 29927 30451 30456
= 29797 64
subst 30458 28069 29919 30122 29800
subst 30374 30375 29927 30457 30459
refl 30371
law 30461
subst 30373 28649 29927 30460 30462
+ 1 29797
= 29803 30464
= 29794 1
= 29794 14792
= 29793 1
= 29793 70
refl 29790
law 30470
subst 30469 28069 29919 30122 30471
subst 30468 29953 29815 29992 30472
refl 29791
law 30474
subst 30467 29790 29815 30473 30475
subst 30466 29840 29808 29876 30476
+ 29791 28649
refl 30478
law 30479
subst 30465 29791 29808 30477 30480
subst 29804 30371 30138 30463 30481
subst 29804 30138 29811 30370 30482
subst 29804 29811 29784 30137 30483
subst 29796 28649 17 29802 30484
subst 29789 29791 389 29792 30485
mp 29785 29786 30486
intro 30487
mp 29782 3841 30488
intro 30489
gen 30490
mp 29777 3841 30491
intro 30492
dne 30493
mp 29774 3841 30494
intro 30495
gen 30496
mp 698 29769 30497
intro 30498
dne 30499
mp 712 29763 30500
intro 30501
intro 30502
intro 30503
gen 30504
gen 30505
gen 30506
gen 30507
gen 30508
mp 722 29756 30509
intro 30510
+ 25773 17
* 893 30512
+ 112 30513
= 30514 1
* 1 16977
* 112 112
* 17 30517
* 1 30518
+ 17 16977
+ 5 30520
+ 30519 30521
+ 30516 30522
+ 16810 30523
+ 64 30524
* 5 30512
+ 30526 112
* 30527 349
+ 30528 17
= 1 30529
= 30529 1
+ 30519 30520
+ 30516 30532
+ 16810 30533
+ 64 30534
+ 30535 5
* 5 17268
* 127 127
* 112 30538
* 5 30539
+ 112 17268
+ 30540 30541
+ 30537 30542
+ 24046 30543
+ 16524 30544
+ 30545 17
= 30546 1
+ 30534 5
+ 64 30548
+ 30544 17
+ 16524 30550
= 30551 24730
= 30550 1
+ 30533 5
+ 16810 30554
+ 30543 17
+ 24046 30556
= 30557 24075
= 30556 1
+ 30532 5
+ 30516 30560
+ 30542 17
+ 30537 30562
+ 30537 1
= 30563 30564
= 30562 1
+ 30520 5
+ 30519 30567
+ 30541 17
+ 30540 30569
+ 30540 1
= 30570 30571
= 30569 1
+ 5 16977
+ 17 30574
+ 112 25
+ 17 113
= 30576 30577
all 30332
spec 34 17 3841
spec 30579 5 30580
spec 30578 16977 30581
+ 17 24713
+ 17268 17
+ 112 30584
= 30585 113
+ 17268 1
+ 1 17268
= 30587 30588
spec 15 16977 3841
spec 30589 5 30590
refl 30583
law 30592
subst 30586 24713 30574 30591 30593
+ 30541 1
+ 112 30587
= 30595 30596
spec 23544 16977 23545
spec 30597 5 30598
subst 30573 30583 30575 30594 30599
subst 30573 30575 30521 30582 30600
refl 30568
law 30602
subst 30572 30567 30521 30601 30603
+ 30542 1
+ 30540 30595
= 30605 30606
* 248 248
* 127 30608
* 17 30609
+ 30610 5
+ 30611 1
+ 30610 8
= 30612 30613
all 30614
spec 23 30519 3841
spec 30615 30520 30616
spec 30607 5 30617
subst 30566 30568 30522 30604 30618
refl 30561
law 30620
subst 30565 30560 30522 30619 30621
+ 30543 1
+ 30537 30605
= 30623 30624
* 17 7712
+ 30626 5
+ 30627 1
+ 30626 8
= 30628 30629
all 30630
spec 23 30516 3841
spec 30631 30532 30632
spec 30625 5 30633
subst 30559 30561 30523 30622 30634
refl 30555
law 30636
subst 30558 30554 30523 30635 30637
+ 30544 1
+ 24046 30623
= 30639 30640
spec 24446 30533 24447
spec 30641 5 30642
subst 30553 30555 30524 30638 30643
refl 30549
law 30645
subst 30552 30548 30524 30644 30646
+ 30545 1
+ 16524 30639
= 30648 30649
spec 25601 30534 25602
spec 30650 5 30651
subst 30547 30549 30525 30647 30652
= 30529 42
= 30528 1
+ 30516 17
+ 64 30656
* 30657 19200
+ 30537 112
+ 16524 30659
* 30660 14802
= 30661 1
+ 64 16810
+ 30663 30533
+ 16524 24046
+ 30665 1
+ 16524 24075
= 30666 30667
spec 25601 16810 25602
spec 30668 30533 30669
* 64 19200
* 30656 19200
+ 30671 30672
* 16524 14802
* 30659 14802
+ 30674 30675
= 30676 1
+ 30663 30672
+ 30665 30675
= 30679 30666
= 30675 1
+ 30516 30519
+ 30682 30520
+ 30537 30540
+ 30684 1
+ 30537 30571
= 30685 30686
spec 30631 30519 30632
spec 30687 30520 30688
* 30516 19200
* 17 19200
+ 30690 30691
* 30537 14802
* 112 14802
+ 30693 30694
= 30695 1
+ 30682 30691
+ 30684 30694
= 30698 30685
= 30694 1
+ 29965 16977
+ 15896 17268
= 30702 30588
spec 53 17 3841
refl 30701
law 30705
subst 30703 29965 17 30704 30706
* 112 470
+ 15896 492
= 30708 30709
* 127 8
+ 11720 15908
= 30711 30712
all 30713
spec 74 17 3841
spec 30714 51 30715
spec 30710 112 30716
subst 30700 30701 30520 30707 30717
refl 30697
law 30719
subst 30699 30691 30520 30718 30720
+ 1 30694
= 30695 30722
= 30693 1
* 30516 51
* 30516 112
+ 30725 30726
* 30537 51
* 30537 127
+ 30728 30729
= 30730 1
+ 30516 30726
+ 30537 30729
= 30733 30564
= 30729 1
* 16977 112
* 1 30736
* 17268 127
* 5 30738
= 30739 59
* 112 15908
= 17271 30741
spec 11724 112 11725
spec 30742 112 30743
refl 30737
law 30745
subst 30740 30736 30518 30744 30746
* 30537 1
* 5 17271
= 30748 30749
spec 85 16977 16817
spec 30750 112 30751
subst 30735 30737 30519 30747 30752
refl 30732
law 30754
subst 30734 30726 30519 30753 30755
+ 1 30729
= 30730 30757
spec 53 30516 3841
refl 30727
law 30760
subst 30758 30725 30516 30759 30761
subst 30731 30732 30682 30756 30762
* 30537 470
+ 30728 30748
= 30764 30765
* 30626 8
* 30626 5
* 30626 1
+ 30768 30769
= 30767 30770
all 30771
spec 74 30516 3841
spec 30772 51 30773
spec 30766 112 30774
subst 30724 30727 30682 30763 30775
refl 30692
law 30777
subst 30723 30690 30682 30776 30778
subst 30696 30697 30683 30721 30779
* 30659 1
+ 30748 492
= 30781 30782
* 30627 1
+ 30769 59
= 30784 30785
all 30786
spec 80 30516 3841
spec 30787 17 30788
spec 30783 19200 30789
subst 30681 30692 30683 30780 30790
subst 30681 30683 30533 30689 30791
refl 30678
law 30793
subst 30680 30672 30533 30792 30794
+ 1 30675
= 30676 30796
= 30674 1
* 64 51
+ 30799 16147
* 16524 51
+ 30801 16525
= 30802 1
+ 64 16147
+ 16524 16525
= 30805 24730
refl 30804
law 30807
subst 30806 16147 16810 16819 30808
+ 1 16525
= 30802 30810
spec 53 64 3841
refl 30800
law 30813
subst 30811 30799 64 30812 30814
subst 30803 30804 30663 30809 30815
* 16524 470
+ 30801 16814
= 30817 30818
spec 25564 51 25565
spec 30819 112 30820
subst 30798 30800 30663 30816 30821
refl 30673
law 30823
subst 30797 30671 30663 30822 30824
subst 30677 30678 30664 30795 30825
* 30660 1
+ 16814 30781
= 30827 30828
spec 24717 30656 24718
spec 30829 19200 30830
subst 30662 30673 30664 30826 30831
subst 30662 30664 30535 30670 30832
* 30657 387
* 30660 349
= 30835 30827
refl 30834
law 30837
subst 30836 387 19200 19224 30838
* 1 349
= 30528 30840
= 30527 1
+ 64 30516
+ 30843 17
+ 16524 30537
+ 30845 1
+ 16524 30564
= 30846 30847
spec 25601 30516 25602
spec 30848 17 30849
= 30527 19171
= 30526 1
* 1 30574
* 5 25
+ 16524 59
= 30854 30855
spec 73 5 30010
spec 30856 16977 30857
= 30526 59
= 30512 1
= 30512 42
= 15908 13704
spec 66 112 3841
spec 30862 17 30863
refl 678
law 30865
subst 30861 586 16977 30864 30866
subst 30860 24713 30574 30591 30867
refl 681
law 30869
subst 30859 678 30574 30868 30870
subst 30852 30853 30843 30858 30871
refl 682
law 30873
subst 30851 681 30843 30872 30874
subst 30842 30844 30657 30850 30875
refl 683
law 30877
subst 30841 682 30657 30876 30878
subst 30655 30834 30658 30839 30879
subst 30655 30658 30535 30833 30880
refl 684
law 30882
subst 30654 683 30535 30881 30883
subst 30531 30536 30525 30653 30884
subst 30530 684 30525 30885 30883
+ 30519 30574
+ 30516 30887
+ 16810 30888
+ 64 30889
+ 17 30890
+ 17 17268
+ 30540 30892
+ 30537 30893
+ 24046 30894
+ 16524 30895
+ 112 30896
= 30897 1
+ 17 30889
+ 64 30899
+ 112 30895
+ 16524 30901
= 30902 24730
= 30901 1
+ 17 30888
+ 16810 30905
+ 112 30894
+ 24046 30907
= 30908 24075
= 30907 1
+ 17 30887
+ 30516 30911
+ 112 30893
+ 30537 30913
= 30914 30564
= 30913 1
+ 30519 30575
+ 112 30892
+ 30540 30918
= 30919 30571
refl 30917
law 30921
subst 30920 30575 30521 30582 30922
+ 112 30571
+ 30540 113
= 30924 30925
spec 30579 30519 30580
spec 30926 30574 30927
subst 30916 30917 30522 30923 30928
refl 30912
law 30930
subst 30915 30911 30522 30929 30931
+ 112 30564
+ 30537 113
= 30933 30934
spec 30579 30516 30580
spec 30935 30887 30936
subst 30910 30912 30523 30932 30937
refl 30906
law 30939
subst 30909 30905 30523 30938 30940
+ 112 24075
+ 24046 113
= 30942 30943
spec 30579 16810 30580
spec 30944 30888 30945
subst 30904 30906 30524 30941 30946
refl 30900
law 30948
subst 30903 30899 30524 30947 30949
+ 112 24730
+ 16524 113
= 30951 30952
spec 30579 64 30580
spec 30953 30889 30954
subst 30898 30900 30525 30950 30955
= 30514 113
= 30513 1
+ 1 3782
+ 51 30959
* 30960 30574
+ 5 20242
+ 51 30962
* 30963 30892
= 30964 1
+ 16810 30682
+ 64 30966
+ 30574 30967
+ 24046 30684
+ 16524 30969
+ 30892 30970
= 30971 1
+ 30519 16977
+ 30516 30973
+ 16810 30974
+ 64 30975
+ 5 30976
+ 30540 17268
+ 30537 30978
+ 24046 30979
+ 16524 30980
+ 17 30981
= 30982 1
+ 5 30975
+ 64 30984
+ 17 30980
+ 16524 30986
= 30987 24730
= 30986 1
+ 5 30974
+ 16810 30990
+ 17 30979
+ 24046 30992
= 30993 24075
= 30992 1
+ 5 30973
+ 30516 30996
+ 17 30978
+ 30537 30998
= 30999 30564
+ 17 30571
+ 30540 25
= 31001 31002
spec 30169 30519 30170
spec 31003 16977 31004
refl 30997
law 31006
subst 31000 30996 30887 31005 31007
+ 17 30564
+ 30537 25
= 31009 31010
spec 30169 30516 30170
spec 31011 30973 31012
subst 30995 30997 30888 31008 31013
refl 30991
law 31015
subst 30994 30990 30888 31014 31016
+ 17 24075
+ 24046 25
= 31018 31019
spec 30169 16810 30170
spec 31020 30974 31021
subst 30989 30991 30889 31017 31022
refl 30985
law 31024
subst 30988 30984 30889 31023 31025
+ 17 24730
+ 16524 25
= 31027 31028
spec 30169 64 30170
spec 31029 30975 31030
subst 30983 30985 30890 31026 31031
+ 16977 30967
+ 5 31033
+ 17268 30970
+ 17 31035
= 31036 25
= 31035 1
+ 16977 30966
+ 64 31039
+ 17268 30969
+ 16524 31041
= 31042 24730
= 31041 1
+ 16977 30682
+ 16810 31045
+ 17268 30684
+ 24046 31047
= 31048 24075
= 31047 1
+ 16977 30519
+ 30516 31051
+ 17268 30540
+ 30537 31053
= 31054 30564
spec 30589 30519 30590
refl 31052
law 31057
subst 31055 31051 30973 31056 31058
+ 17268 30564
+ 30537 30587
= 31060 31061
+ 7712 8
+ 7712 1
+ 5 31064
= 31063 31065
all 31066
spec 34 16977 3841
spec 31067 30516 31068
spec 31062 30519 31069
subst 31050 31052 30974 31059 31070
refl 31046
law 31072
subst 31049 31045 30974 31071 31073
+ 17268 24075
+ 24046 30587
= 31075 31076
spec 31067 16810 31068
spec 31077 30682 31078
subst 31044 31046 30975 31074 31079
refl 31040
law 31081
subst 31043 31039 30975 31080 31082
+ 17268 24730
+ 16524 30587
= 31084 31085
spec 31067 64 31068
spec 31086 30966 31087
subst 31038 31040 30976 31083 31088
refl 31034
law 31090
subst 31037 31033 30976 31089 31091
+ 30892 1
+ 17 30587
= 31093 31094
spec 29872 16977 29873
spec 31095 30967 31096
subst 30972 31034 30977 31092 31097
subst 30972 30977 30890 31032 31098
* 51 30574
* 30959 30574
+ 31100 31101
* 51 30892
* 30962 30892
+ 31103 31104
= 31105 1
+ 30574 31101
+ 30892 31104
= 31108 31093
= 31104 1
+ 16810 30519
+ 30843 31111
+ 24046 30540
+ 30845 31113
= 31114 1
+ 30516 31111
+ 64 31116
+ 30537 31113
+ 16524 31118
= 31119 24730
+ 30537 24075
+ 24046 30564
= 31121 31122
+ 30626 1
+ 5 31124
= 30629 31125
all 31126
spec 34 30516 3841
spec 31127 16810 31128
spec 31123 30519 31129
refl 31117
law 31131
subst 31120 31116 30966 31130 31132
spec 30848 31111 30849
subst 31115 31117 30967 31133 31134
* 3782 30574
+ 30853 31136
* 5 30892
* 20242 30892
+ 31138 31139
= 31140 1
+ 30843 31136
+ 30845 31139
= 31143 30846
= 31139 1
* 3782 5
* 3782 16977
+ 31146 31147
* 20242 17
* 20242 17268
+ 31149 31150
= 31151 1
+ 16810 31147
+ 24046 31150
= 31154 24075
= 31150 1
* 112 16977
* 1 31157
* 127 17268
* 5 31159
= 31160 59
= 31159 1
* 586 112
* 25773 127
= 31164 13704
refl 31163
law 31166
subst 31165 586 16977 30864 31167
= 1 31164
* 25773 1
* 127 492
= 31170 31171
spec 24492 17 24493
spec 31172 112 31173
subst 31169 31163 31157 31174 31167
subst 31162 31163 30736 31168 31175
subst 31162 30736 30518 30744 31176
refl 31158
law 31178
subst 31161 31157 30518 31177 31179
* 20242 1
* 5 15908
= 31181 31182
spec 85 112 16817
spec 31183 16977 31184
subst 31156 31158 30519 31180 31185
refl 31153
law 31187
subst 31155 31147 30519 31186 31188
+ 1 31150
= 31151 31190
= 31149 1
* 1 148
* 5 146
= 31194 59
spec 30862 5 30863
refl 31193
law 31197
subst 31195 148 16809 31196 31198
spec 31183 5 31184
subst 31192 31193 16810 31199 31200
refl 31148
law 31202
subst 31191 31146 16810 31201 31203
subst 31152 31153 31111 31189 31204
* 20242 25
+ 31149 31181
= 31206 31207
* 16965 8
* 16965 5
* 16965 1
+ 31210 31211
= 31209 31212
all 31213
spec 74 3782 3841
spec 31214 5 31215
spec 31208 16977 31216
subst 31145 31148 31111 31205 31217
refl 31142
law 31219
subst 31144 31136 31111 31218 31220
+ 1 31139
= 31140 31222
refl 31137
law 31224
subst 31223 30853 30843 30858 31225
subst 31141 31142 31112 31221 31226
* 30962 1
+ 59 31181
= 31228 31229
spec 79 3782 30035
spec 31230 30574 31231
subst 31110 31137 31112 31227 31232
subst 31110 31112 30967 31135 31233
refl 31107
law 31235
subst 31109 31101 30967 31234 31236
+ 1 31104
= 31105 31238
= 31103 1
* 51 16977
+ 252 31241
* 51 17268
+ 14168 31243
= 31244 1
+ 5 31241
+ 17 31243
= 31247 25
spec 56 16977 3841
refl 31246
law 31250
subst 31248 31241 16977 31249 31251
+ 1 31243
= 31244 31253
refl 31242
law 31255
subst 31254 252 5 24788 31256
subst 31245 31246 30574 31252 31257
* 51 25
+ 14168 55
= 31259 31260
spec 24646 5 24647
spec 31261 16977 31262
subst 31240 31242 30574 31258 31263
refl 31102
law 31265
subst 31239 31100 30574 31264 31266
subst 31106 31107 30968 31237 31267
* 30963 1
+ 55 31228
= 31269 31270
spec 7976 30959 7977
spec 31271 30574 31272
subst 30965 31102 30968 31268 31273
subst 30965 30968 30890 31099 31274
* 30960 678
* 30963 30512
= 31277 31269
refl 31276
law 31279
subst 31278 678 30574 30868 31280
* 1 30512
= 30513 31282
= 893 1
+ 30959 51
+ 30962 51
= 31286 1
+ 51 3782
+ 1 31288
spec 14806 3782 14808
+ 3782 51
+ 1 31291
+ 20242 51
+ 5 31293
= 31294 8
+ 20242 1
+ 1 20242
= 31296 31297
spec 15 3782 3841
spec 31298 51 31299
refl 31292
law 31301
subst 31295 31291 31288 31300 31302
+ 30962 1
+ 5 31296
= 31304 31305
spec 22 3782 14823
spec 31306 51 31307
subst 31287 31292 31289 31303 31308
subst 31287 31289 30960 31290 31309
s 30959
= 1 31286
+ 30959 0
s 31313
+ 30962 0
s 31315
= 31316 193
add0 30959
law 31318
refl 31314
law 31320
subst 31317 31313 30959 31319 31321
addS 30959 0
law 31323
subst 31287 31314 31311 31322 31324
refl 31285
law 31326
subst 31312 31285 31311 31325 31327
= 893 193
= 796 1
* 19200 1
* 14802 5
= 31332 1
+ 55 492
+ 252 11720
= 31335 1
+ 1 492
+ 5 11720
= 31338 8
spec 30862 1 30863
refl 31337
law 31341
subst 31339 492 3782 31340 31342
+ 1 11720
= 31335 31344
refl 31334
law 31346
subst 31345 55 1 25160 31347
subst 31336 31337 30959 31343 31348
* 14802 1
+ 55 15908
= 31350 31351
spec 7976 112 7977
spec 31352 1 31353
subst 31333 31334 30959 31349 31354
= 796 64
refl 541
law 31357
subst 31356 387 19200 19224 31358
subst 31330 31331 30959 31355 31359
refl 677
law 31361
subst 31329 541 30959 31360 31362
subst 31284 31311 31285 31328 31363
subst 31284 31285 30960 31310 31364
refl 679
law 31366
subst 31283 677 30960 31365 31367
subst 30958 31276 30961 31281 31368
subst 30958 30961 30890 31275 31369
refl 680
law 31371
subst 30957 679 30890 31370 31372
subst 30515 30891 30525 30956 31373
subst 30515 30525 684 30886 31374
gen 31375
gen 31376
gen 31377
gen 31378
mp 689 30511 31379
intro 31380
imp 656 29357
all 31382
imp 31383 89
all 31384
imp 31385 89
imp 204 31386
all 31387
spec 31387 1 3841
spec 92 1 3841
mp 92 31389 31390
intro 31391
imp 540 29357
all 31393
imp 31394 89
all 31395
imp 31396 89
imp 612 31397
imp 31387 31398
all 31399
imp 1240 667
all 31401
imp 31402 89
all 31403
imp 31404 89
imp 97 31405
ind 31387
* 6 112
s 31408
* 31409 1
* 273 0
s 31411
= 31410 31412
imp 31413 89
all 31414
imp 31415 89
imp 1240 31416
all 31417
spec 31403 0 3841
spec 181 1 3841
imp 97 186
imp 454 31421
imp 108 14270
imp 1741 31423
all 31424
spec 125 193 3841
spec 31425 0 31426
spec 31422 1 31427
mp 1240 31428 3841
mp 97 31429 20588
mp 180 31420 31430
intro 31431
dne 31432
intro 31433
gen 31434
mp 31418 31419 31435
intro 31436
intro 31437
mp 31406 31407 31438
spec 28608 5 28609
mp 102 31440 28611
mp 612 31441 3841
mp 204 3841 31442
* 28104 17
s 31444
= 29367 31445
imp 31446 89
all 31447
imp 31448 89
imp 21979 31449
all 31450
imp 31451 89
all 31452
imp 31453 89
* 617 5
= 31455 29556
imp 31456 89
all 31457
imp 31458 89
imp 31459 89
all 31460
* 746 5
= 31462 29567
imp 31463 89
all 31464
imp 31465 89
imp 31466 89
all 31467
imp 31468 89
imp 21942 31469
imp 21775 31470
imp 28102 31471
imp 28095 31472
imp 14678 28152
imp 483 31474
all 31475
* 912 5
s 29592
= 31477 31478
imp 31479 89
all 31480
imp 31481 89
imp 31482 89
all 31483
imp 31484 89
imp 612 31485
imp 20682 31486
imp 31476 31487
imp 28148 31488
all 31489
= 470 351
imp 31491 89
all 31492
imp 31493 89
= 59 312
imp 31495 89
all 31496
imp 31497 89
imp 601 31498
imp 483 31499
all 31500
* 944 5
* 27425 1
s 31503
= 31502 31504
imp 31505 89
all 31506
imp 31507 89
imp 31508 89
all 31509
imp 31510 89
imp 612 31511
imp 234 31512
imp 31501 31513
imp 31494 31514
all 31515
all 31516
spec 633 112 3841
spec 31517 17 31518
spec 31490 17 31519
spec 31473 5 31520
mp 597 31521 3841
mp 608 31522 3841
spec 92 17 3841
mp 21719 31523 31524
mp 965 31525 3841
= 7 310
imp 31527 89
all 31528
imp 31529 89
* 29696 17
s 31531
= 29724 31532
imp 31533 89
all 31534
imp 31535 89
imp 31530 31536
all 31537
imp 31538 89
all 31539
imp 31540 89
* 28361 1
* 28392 17
s 31543
= 31542 31544
imp 31545 89
all 31546
imp 31547 89
imp 14899 31548
all 31549
imp 31550 89
all 31551
imp 31552 89
* 127 31532
+ 31554 17
* 29696 31555
s 31556
= 29724 31557
imp 31558 89
all 31559
imp 31560 89
imp 31530 31561
all 31562
* 17 29556
+ 31564 1
spec 31551 31565 3841
* 944 1
= 31567 5
imp 31568 89
all 31569
imp 31570 89
s 29797
* 29416 31572
* 112 31572
+ 31574 5
* 28104 31575
s 31576
= 1 31557
* 29696 1
s 31579
* 127 31580
+ 31581 1
* 29696 31582
s 31583
* 29698 31580
= 31584 31585
* 28392 1
s 31587
* 5 31588
+ 31589 1
* 28392 31590
s 31591
* 28392 5
s 31593
* 31594 31588
= 31592 31595
all 31596
spec 644 28104 3841
spec 31597 112 31598
spec 31586 5 31599
refl 31577
law 31601
subst 31578 31577 31573 31600 31602
imp 11810 89
* 29698 31532
= 29724 31605
imp 31606 89
all 31607
imp 31608 89
* 28392 248
s 31610
= 31567 31611
imp 31612 89
all 31613
imp 31614 89
* 31611 5
= 31567 31616
imp 31617 89
all 31618
imp 31619 89
imp 31615 31620
= 29648 17
imp 31622 89
all 31623
imp 31624 89
= 29648 69
imp 31626 89
all 31627
imp 31628 89
imp 31625 31629
all 31630
* 193 389
s 31632
spec 503 31633 3841
spec 31631 29416 31634
spec 31621 31572 31635
= 31542 31611
imp 31637 89
all 31638
imp 31639 89
imp 2988 31640
spec 31641 1 3841
spec 209 127 29304
spec 506 1 3841
spec 505 127 31644
mp 31530 31645 3841
mp 15981 31643 31646
mp 31604 31647 3841
mp 2168 31642 31648
mp 29728 31636 31649
mp 31609 3841 31650
intro 31651
* 28392 112
s 31653
* 31611 31654
= 31542 31655
imp 31656 89
all 31657
imp 31658 89
subst 6565 1 127 3841 7683
* 390 312
s 31661
* 31662 1
= 31663 5
imp 31664 89
all 31665
imp 31666 89
* 31572 29416
= 1 31605
* 29698 1
* 1 29698
= 31670 31671
spec 66 29416 3841
spec 31672 31572 31673
refl 31573
law 31675
subst 31669 31573 31668 31674 31676
* 27395 1
= 31678 31532
imp 31679 89
all 31680
imp 31681 89
= 31663 31654
imp 31683 89
all 31684
imp 31685 89
* 31654 5
= 31663 31687
imp 31688 89
all 31689
imp 31690 89
imp 31686 31691
* 352 341
s 31693
* 31694 1
= 31695 17
imp 31696 89
all 31697
imp 31698 89
= 31695 69
imp 31700 89
all 31701
imp 31702 89
imp 31699 31703
all 31704
spec 503 27366 3841
spec 31705 31572 31706
spec 31692 29416 31707
* 27366 17
= 31709 31572
spec 31680 17 3841
mp 31710 31711 3841
intro 31712
mp 31682 31708 31713
subst 31667 31668 31573 31677 31714
subst 31659 127 1 31660 31715
mp 31609 3841 31716
intro 31717
mp 31604 31652 31718
intro 31719
dne 31720
subst 31571 31573 31577 31603 31721
intro 31722
gen 31723
mp 31563 31566 31724
intro 31725
mp 31553 3841 31726
intro 31727
gen 31728
mp 31458 3841 31729
intro 31730
dne 31731
mp 31541 3841 31732
intro 31733
gen 31734
mp 31461 31526 31735
intro 31736
dne 31737
mp 31454 3841 31738
intro 31739
gen 31740
mp 31385 31443 31741
intro 31742
dne 31743
intro 31744
intro 31745
gen 31746
mp 31400 31439 31747
mp 31388 31392 31748
intro 31749
intro 31750
gen 31751
gen 31752
mp 676 31381 31753
intro 31754
s 148
* 17 31756
+ 31757 5
* 112 31758
s 31759
= 31760 1
* 17 17
* 5 31762
* 1 31763
+ 16821 16524
+ 31764 31765
+ 51 31766
s 586
* 31768 31756
= 1 31769
= 31769 1
+ 51 16524
+ 51 16821
* 31772 31773
+ 51 16977
+ 51 16809
* 31775 31776
= 31777 1
+ 31764 16524
+ 31773 31779
* 5 30518
+ 31781 16977
+ 31776 31782
= 31783 1
+ 16821 31779
+ 51 31785
+ 16809 31782
+ 51 31787
= 31788 470
+ 31781 1
+ 16809 31790
+ 16809 1
+ 31781 31792
= 31791 31793
+ 19453 8
+ 19453 1
+ 5 31796
= 31795 31797
all 31798
spec 34 16821 3841
spec 31799 31764 31800
spec 31794 16524 31801
refl 31786
law 31803
subst 31789 31785 31766 31802 31804
+ 31776 1
+ 51 31792
= 31806 31807
spec 18225 16821 18226
spec 31808 31779 31809
subst 31784 31786 31767 31805 31810
* 51 31773
* 16524 31773
+ 31812 31813
* 51 31776
* 16977 31776
+ 31815 31816
= 31817 1
+ 31773 31813
+ 31776 31816
= 31820 31806
= 31816 1
+ 16524 31764
+ 1 16977
= 17293 31824
spec 15 16524 3841
spec 31825 31764 31826
* 16524 16821
+ 30801 31828
* 16977 51
* 16977 16809
+ 31830 31831
= 31832 1
+ 16524 31828
+ 16977 31831
= 31835 17293
= 31831 1
* 1 31762
* 5 31838
* 5 30517
* 17 31840
= 31841 1
* 64 31762
spec 16816 31762 16818
* 59 31762
* 69 30517
* 1 30517
= 31846 31847
refl 31845
law 31849
subst 31848 59 64 16824 31850
= 1 31846
spec 84 31762 24742
subst 31852 31845 31839 31853 31850
subst 31842 31845 31843 31851 31854
subst 31842 31843 31764 31844 31855
* 17 16821
* 5 31857
* 112 16809
* 17 31859
= 31860 70
= 31859 1
* 16821 17
* 16809 1
* 5 492
= 31864 31865
spec 85 17 16817
spec 31866 17 31867
* 70 17
* 148 112
= 31870 3782
spec 17147 1 17148
refl 31869
law 31873
subst 31871 70 16821 31872 31874
= 1 31870
spec 11724 1 11725
spec 17038 17 31877
subst 31876 31869 31857 31878 31874
subst 31862 31869 31863 31875 31879
subst 31862 31863 31838 31868 31880
refl 31858
law 31882
subst 31861 31857 31838 31881 31883
spec 17258 16821 17259
subst 31837 31858 31839 31884 31885
subst 31837 31839 31764 31856 31886
refl 31834
law 31888
subst 31836 31828 31764 31887 31889
+ 1 31831
= 31832 31891
spec 53 16524 3841
refl 31829
law 31894
subst 31892 30801 16524 31893 31895
subst 31833 31834 31823 31890 31896
* 16977 470
+ 31830 17256
= 31898 31899
* 17268 8
* 17268 5
+ 31902 17271
= 31901 31903
all 31904
spec 74 16524 3841
spec 31905 51 31906
spec 31900 16821 31907
subst 31822 31829 31823 31897 31908
subst 31822 31823 31779 31827 31909
refl 31819
law 31911
subst 31821 31813 31779 31910 31912
+ 1 31816
= 31817 31914
= 31815 1
* 51 16821
+ 20271 31917
* 51 16809
+ 20271 31919
= 31920 1
+ 51 31917
+ 51 31919
= 31923 470
spec 56 16821 3841
refl 31922
law 31926
subst 31924 31917 16821 31925 31927
+ 1 31919
= 31920 31929
refl 31918
law 31931
subst 31930 20271 51 20353 31932
subst 31921 31922 31773 31928 31933
* 51 470
+ 20271 55
= 31935 31936
spec 24646 51 24647
spec 31937 16821 31938
subst 31916 31918 31773 31934 31939
refl 31814
law 31941
subst 31915 31812 31773 31940 31942
subst 31818 31819 31780 31913 31943
* 31775 1
+ 55 17256
= 31945 31946
spec 7976 16524 7977
spec 31947 31773 31948
subst 31778 31814 31780 31944 31949
subst 31778 31780 31767 31811 31950
* 31772 635
* 31775 31756
= 31953 31945
= 31756 1
+ 16821 51
+ 1 16809
= 31792 31957
spec 15 16821 3841
spec 31958 51 31959
s 16821
+ 16809 51
= 1 31962
= 31962 1
+ 16821 0
s 31965
+ 16809 0
s 31967
= 31968 193
add0 16821
law 31970
refl 31966
law 31972
subst 31969 31965 16821 31971 31973
addS 16821 0
law 31975
subst 31964 31966 31961 31974 31976
refl 31956
law 31978
subst 31963 31956 31961 31977 31979
= 31756 193
refl 635
law 31982
subst 31981 70 16821 31872 31983
subst 31955 31961 31956 31980 31984
subst 31955 31956 31773 31960 31985
refl 31952
law 31987
subst 31954 635 31773 31986 31988
* 1 31756
= 31769 31990
= 31768 1
+ 16524 51
spec 31825 51 31826
s 16524
+ 16977 51
= 1 31996
= 31996 1
+ 16524 0
s 31999
+ 16977 0
s 32001
= 32002 193
add0 16524
law 32004
refl 32000
law 32006
subst 32003 31999 16524 32005 32007
addS 16524 0
law 32009
subst 31998 32000 31995 32008 32010
refl 31993
law 32012
subst 31997 31993 31995 32011 32013
= 31768 193
refl 640
law 32016
subst 32015 69 16524 17149 32017
subst 31992 31995 31993 32014 32018
subst 31992 31993 31772 31994 32019
refl 641
law 32021
subst 31991 640 31772 32020 32022
subst 31771 31952 31774 31989 32023
subst 31771 31774 31767 31951 32024
subst 31770 641 31767 32025 32022
+ 31766 51
+ 16809 16977
+ 31781 32028
+ 32029 51
= 32030 1
+ 51 31765
+ 31764 32032
+ 31781 470
+ 51 31790
= 32034 32035
* 17 30539
+ 32037 8
+ 32037 1
+ 5 32039
= 32038 32040
all 32041
spec 34 31764 3841
spec 32042 51 32043
spec 32036 31765 32044
+ 31765 51
+ 31764 32046
+ 32028 51
+ 31781 32048
= 32049 31790
= 32048 1
+ 16821 31772
+ 16809 470
= 32053 31807
spec 31799 51 31800
spec 32054 16524 32055
+ 16821 31993
+ 16809 31996
= 32058 31792
refl 32057
law 32060
subst 32059 31993 31772 31994 32061
+ 32028 1
+ 16809 17293
= 32063 32064
+ 19453 5
+ 32066 1
= 32067 31795
all 32068
spec 23 16821 3841
spec 32069 16524 32070
spec 32065 51 32071
subst 32051 32057 32052 32062 32072
subst 32051 32052 32032 32056 32073
refl 32047
law 32075
subst 32050 32046 32032 32074 32076
+ 32029 1
+ 31781 32063
= 32078 32079
+ 32037 5
+ 32081 1
= 32082 32038
all 32083
spec 23 31764 3841
spec 32084 31765 32085
spec 32080 51 32086
subst 32031 32047 32033 32077 32087
subst 32031 32033 31767 32045 32088
s 31766
= 1 32030
+ 31766 0
s 32092
+ 32029 0
s 32094
= 32095 193
add0 31766
law 32097
refl 32093
law 32099
subst 32096 32092 31766 32098 32100
addS 31766 0
law 32102
subst 32031 32093 32090 32101 32103
refl 32027
law 32105
subst 32091 32027 32090 32104 32106
= 31760 193
= 31759 1
* 1 16524
+ 32110 5
+ 1 32111
* 17 32112
* 5 16977
+ 32114 17
+ 5 32115
* 112 32116
= 32117 1
* 17 32111
+ 70 32119
* 112 32115
+ 148 32121
= 32122 1
+ 16821 32119
+ 16809 32121
= 32125 31792
= 32121 1
* 17 32110
+ 32128 69
* 112 32114
+ 32130 586
= 32131 1
+ 31764 69
+ 31781 586
= 32134 31790
refl 32133
law 32136
subst 32135 69 16524 17149 32137
+ 1 586
= 32131 32139
= 32130 1
* 17 16524
* 1 32142
* 5 31157
= 32144 59
= 31157 1
* 16524 17
spec 17258 17 17259
* 69 17
= 31163 3782
refl 32149
law 32151
subst 32150 69 16524 17149 32152
= 1 31163
spec 17309 17 17310
subst 32154 32149 32142 32155 32152
subst 32146 32149 32147 32153 32156
subst 32146 32147 31763 32148 32157
refl 32143
law 32159
subst 32145 32142 31763 32158 32160
* 16821 16524
spec 31866 16524 31867
* 70 16524
* 148 16977
= 32165 30516
refl 32164
law 32167
subst 32166 70 16821 31872 32168
= 1 32165
spec 17038 16524 31877
subst 32170 32164 32128 32171 32168
subst 32141 32164 32162 32169 32172
subst 32141 32162 32143 32163 32173
subst 32141 32143 31764 32161 32174
refl 32129
law 32176
subst 32140 32128 31764 32175 32177
subst 32132 32133 31779 32138 32178
+ 32114 1
* 112 32180
+ 32130 492
= 32181 32182
spec 30714 32110 30715
spec 32183 5 32184
subst 32127 32129 31779 32179 32185
refl 32124
law 32187
subst 32126 32119 31779 32186 32188
+ 1 32121
= 32122 32190
refl 32120
law 32192
subst 32191 70 16821 31872 32193
subst 32123 32124 31785 32189 32194
spec 30714 1 30715
spec 25141 32111 32196
subst 32118 32120 31785 32195 32197
subst 32118 31785 31766 31802 32198
= 31759 492
= 31758 1
+ 32111 1
+ 32115 5
= 32203 1
+ 32110 13
+ 32114 8
+ 5 32180
= 32206 32207
* 17 17268
+ 32209 8
+ 32209 1
+ 5 32211
= 32210 32212
all 32213
spec 34 32110 3841
spec 32214 1 32215
spec 32208 5 32216
+ 32110 8
+ 32114 18
= 32219 32180
refl 32218
law 32221
subst 32220 8 13 30127 32222
+ 32115 1
+ 32114 25
= 32224 32225
+ 32209 5
+ 32227 1
= 32228 32210
all 32229
spec 23 32110 3841
spec 32230 5 32231
spec 32226 1 32232
subst 32204 32218 32205 32223 32233
subst 32204 32205 32112 32217 32234
= 31758 13
= 31757 1
* 5 31773
* 17 31776
= 32239 1
+ 5 32110
spec 29330 32110 29331
* 5 16821
+ 22364 32243
* 17 16809
+ 29965 32245
= 32246 1
+ 5 32243
+ 17 32245
= 32249 25
= 32245 1
* 64 17
spec 16816 17 16818
* 59 17
* 69 112
= 32255 3782
refl 32254
law 32257
subst 32256 59 64 16824 32258
= 1 32255
spec 84 17 24742
subst 32260 32254 32243 32261 32258
subst 32251 32254 32252 32259 32262
subst 32251 32252 32110 32253 32263
refl 32248
law 32265
subst 32250 32243 32110 32264 32266
+ 1 32245
= 32246 32268
refl 32244
law 32270
subst 32269 22364 5 29982 32271
subst 32247 32248 32241 32267 32272
spec 29989 16821 29990
subst 32240 32244 32241 32273 32274
subst 32240 32241 32111 32242 32275
= 31757 70
refl 636
law 32278
subst 32277 635 31773 31986 32279
subst 32237 32238 32111 32276 32280
refl 637
law 32282
subst 32236 636 32111 32281 32283
subst 32201 32202 32112 32235 32284
refl 638
law 32286
subst 32200 637 32112 32285 32287
subst 32109 32113 31766 32199 32288
refl 639
law 32290
subst 32108 638 31766 32289 32291
subst 31761 32090 32027 32107 32292
subst 31761 32027 31767 32089 32293
subst 31761 31767 641 32026 32294
gen 32295
gen 32296
gen 32297
mp 645 31755 32298
intro 32299
* 19688 5
* 27366 1
s 32302
= 32301 32303
imp 32304 89
all 32305
imp 32306 89
imp 32307 89
all 32308
imp 32309 89
= 58 248
imp 32311 89
all 32312
spec 28101 193 3841
spec 474 1 3841
mp 474 32314 32315
imp 863 186
imp 27979 32317
spec 31425 17 31426
spec 32318 112 32319
+ 193 5
= 32321 17
spec 654 5 3841
+ 6 17
= 32324 1
+ 51 13
+ 168 5
= 1 32327
= 32327 1
+ 19165 5
= 32330 1
+ 51 18
= 32332 470
refl 14805
law 32334
subst 32333 8 13 30127 32335
+ 19165 1
+ 51 25
= 32337 32338
spec 18225 5 18226
spec 32339 1 32340
subst 32331 14805 32326 32336 32341
= 32327 13
= 168 1
spec 29330 51 29331
= 1 19170
= 19170 1
= 19179 193
refl 14865
law 32349
subst 32348 14864 5 22359 32350
addS 5 0
law 32352
subst 32347 14865 6 32351 32353
refl 14859
law 32355
subst 32346 14859 6 32354 32356
subst 32344 14859 7972 32345 32357
refl 7
law 32359
subst 32343 6 7972 32358 32360
subst 32329 18223 32326 32342 32361
subst 32328 7 32326 32362 32360
+ 470 5
spec 18225 1 18226
spec 18224 5 32365
= 32324 42
refl 32321
law 32368
subst 32367 193 470 14878 32369
subst 32325 32364 32326 32366 32370
subst 32325 32326 7 32363 32371
subst 32325 7 17 3841 32372
mp 32322 32323 32373
intro 32374
mp 656 32320 32375
mp 1780 32376 3841
mp 21942 32316 32377
* 28243 5
s 31678
= 32379 32380
imp 32381 89
all 32382
imp 32383 89
imp 32384 89
all 32385
imp 32386 89
* 19688 1
* 19687 19687
* 19687 32389
s 32390
= 32388 32391
imp 32392 89
all 32393
= 470 19687
imp 32395 89
all 32396
imp 32397 89
spec 584 613 3841
spec 22644 248 22645
mp 22634 32400 22647
mp 28148 32401 3841
mp 32398 32399 32402
* 310 312
s 32404
* 32405 5
s 31663
= 32406 32407
imp 32408 89
all 32409
imp 32410 89
imp 32411 89
all 32412
imp 32413 89
* 349 28242
* 16869 32415
+ 32416 5
* 28243 32417
= 32418 32380
imp 32419 89
all 32420
imp 32421 89
* 387 19687
* 3542 32423
+ 32424 1
spec 32412 32425 3841
* 19688 32425
* 27366 32424
s 32428
= 32427 32429
spec 32420 32424 3841
= 32418 1
* 19688 32424
+ 32433 32388
* 28243 32416
+ 32435 32379
= 32436 1
+ 32433 32391
* 28242 28242
* 28242 32439
s 32440
+ 32435 32441
= 32442 1
* 745 32424
s 32444
+ 32433 32445
* 27304 32416
s 32447
+ 32435 32448
= 32449 1
+ 19688 745
* 32451 32424
s 32452
+ 28243 27304
* 32454 32416
s 32455
* 1 32416
s 32457
= 32456 32458
= 1 27395
= 27395 1
+ 387 168
* 32462 389
s 32463
+ 349 387
* 32465 351
s 32466
= 32467 1
+ 19687 745
s 32469
= 1 32454
+ 28243 1
+ 28242 1
s 32473
= 32472 32474
spec 11 19687 3841
spec 32475 745 32476
refl 32451
law 32478
subst 32471 32451 32470 32477 32479
= 32467 193
* 32465 1
+ 799 541
= 32482 32483
+ 310 5
* 32485 1
+ 22773 59
= 32486 32487
all 32488
spec 80 387 3841
spec 32489 168 32490
spec 32484 389 32491
refl 32464
law 32493
subst 32481 32463 32469 32492 32494
subst 32468 32470 32451 32480 32495
s 10753
= 27395 32497
s 1465
= 1 32465
addS 387 17
law 32501
refl 32462
law 32503
subst 32500 32462 32499 32502 32504
= 310 193
= 1 14900
refl 1465
law 32508
subst 32507 1465 127 3841 32509
refl 349
law 32511
subst 32506 127 1465 32510 32512
subst 15982 32499 32462 32505 32513
refl 27366
law 32515
subst 32498 349 32462 32514 32516
subst 32461 32464 32451 32496 32517
subst 32460 27366 32451 32518 32516
refl 32453
law 32520
subst 32459 32451 27366 32519 32521
+ 32433 32444
s 32523
+ 32435 32447
s 32525
= 32526 193
= 1 32455
* 32454 1
* 28243 1
* 27304 1
+ 32530 32531
= 32529 32532
+ 32405 5
* 32534 1
* 32405 1
+ 32536 59
= 32535 32537
all 32538
spec 80 19688 3841
spec 32539 745 32540
spec 32533 32424 32541
refl 32452
law 32543
subst 32528 32452 32523 32542 32544
refl 32524
law 32546
subst 32527 32523 32452 32545 32547
addS 32433 32444
law 32549
subst 32450 32524 32453 32548 32550
subst 32450 32453 32429 32522 32551
+ 32435 193
= 32442 32553
= 1 32447
= 32447 1
* 168 3542
* 389 32423
* 32557 32558
* 351 32415
* 1 32560
= 32561 32440
* 387 16869
= 1 32563
= 32563 1
* 387 287
* 349 27047
= 32567 799
refl 32566
law 32569
subst 32568 287 389 3841 32570
+ 32114 16809
+ 16524 32572
+ 5 32573
= 1 32567
= 32567 1
+ 5 16524
* 19200 32577
* 14802 30520
= 32579 1
+ 32577 32572
+ 30520 1
+ 17 17293
= 32582 32583
spec 29872 16524 29873
spec 32584 32572 32585
* 51 32577
* 112 32577
+ 32587 32588
* 51 30520
* 127 30520
+ 32590 32591
= 32592 1
+ 32577 32588
+ 30520 32591
= 32595 32582
= 32591 1
+ 16809 32114
+ 1 19453
= 31796 32599
spec 15 16809 3841
spec 32600 32114 32601
* 112 16524
+ 148 32603
* 127 16977
+ 146 32605
= 32606 1
+ 16809 32603
+ 19453 32605
= 32609 31796
= 32605 1
* 5 586
* 17 25773
= 32613 70
refl 32612
law 32615
subst 32614 586 16977 30864 32616
* 16809 17
* 19453 1
* 17 15908
= 32619 32620
spec 17039 112 17040
spec 32621 17 32622
* 148 17
* 146 112
= 32625 3782
refl 32624
law 32627
subst 32626 148 16809 31196 32628
= 1 32625
* 146 1
* 127 70
= 32631 32632
spec 24492 5 24493
spec 32633 17 32634
subst 32630 32624 32603 32635 32628
subst 32611 32624 32618 32629 32636
subst 32611 32618 32612 32623 32637
subst 32611 32612 32114 32617 32638
refl 32608
law 32640
subst 32610 32603 32114 32639 32641
+ 1 32605
= 32606 32643
refl 32604
law 32645
subst 32644 148 16809 31196 32646
subst 32607 32608 32598 32642 32647
* 127 25
+ 146 15908
= 32649 32650
spec 15915 5 15916
spec 32651 16524 32652
subst 32597 32604 32598 32648 32653
subst 32597 32598 32572 32602 32654
refl 32594
law 32656
subst 32596 32588 32572 32655 32657
+ 1 32591
= 32592 32659
= 32590 1
* 51 16524
+ 252 32662
+ 14168 31241
= 32664 1
+ 5 32662
+ 17 31241
= 32667 25
spec 56 16524 3841
refl 32666
law 32670
subst 32668 32662 16524 32669 32671
+ 1 31241
= 32664 32673
refl 32663
law 32675
subst 32674 252 5 24788 32676
subst 32665 32666 32577 32672 32677
spec 31261 16524 31262
subst 32661 32663 32577 32678 32679
refl 32589
law 32681
subst 32660 32587 32577 32680 32682
subst 32593 32594 32581 32658 32683
spec 31352 32577 31353
subst 32580 32589 32581 32684 32685
subst 32580 32581 32574 32586 32686
* 19200 287
* 14802 27047
= 32689 31350
= 27047 1
* 19165 5
* 19200 17
= 32693 1
+ 252 69
+ 14168 586
= 32696 1
+ 5 69
+ 17 586
= 32699 25
refl 32698
law 32701
subst 32700 69 16524 17149 32702
= 32696 32139
refl 32695
law 32705
subst 32704 252 5 24788 32706
subst 32697 32698 32577 32703 32707
= 31331 31334
spec 7976 17 7977
spec 32709 5 32710
subst 32694 32695 32577 32708 32711
= 27047 16821
refl 287
law 32714
subst 32713 168 19165 19194 32715
subst 32691 32692 32577 32712 32716
refl 32688
law 32718
subst 32690 287 32577 32717 32719
* 1 27047
= 32567 32721
subst 32722 387 19200 19224 32570
subst 32576 32688 32578 32720 32723
subst 32576 32578 32574 32687 32724
subst 32575 32566 32574 32725 32570
+ 5 16809
* 19165 32727
+ 17 19453
* 19200 32729
= 32730 1
+ 16524 32114
+ 32727 32732
+ 16977 32209
+ 32729 32734
= 32735 1
+ 16809 32732
+ 5 32737
+ 19453 32734
+ 17 32739
= 32740 25
= 32739 1
+ 16524 32598
+ 19453 32209
+ 16977 32744
= 32745 17293
refl 32743
law 32747
subst 32746 32598 32572 32602 32748
+ 19453 17293
+ 16977 31796
= 32750 32751
+ 2117 8
+ 2117 1
+ 5 32754
= 32753 32755
all 32756
spec 34 16809 3841
spec 32757 16524 32758
spec 32752 32114 32759
subst 32742 32743 32573 32749 32760
refl 32738
law 32762
subst 32741 32737 32573 32761 32763
+ 32729 1
+ 17 31796
= 32765 32766
spec 29872 16809 29873
spec 32767 32732 32768
subst 32736 32738 32574 32764 32769
* 51 32727
* 17 32727
+ 32771 32772
* 51 32729
* 112 32729
+ 32774 32775
= 32776 1
+ 32727 32772
+ 32729 32775
= 32779 32765
= 32775 1
+ 69 32245
* 112 19453
+ 586 32783
= 32784 1
+ 16524 32245
+ 16977 32783
= 32787 17293
= 32783 1
* 16524 112
spec 17258 112 17259
* 586 127
= 32792 13704
refl 32255
law 32794
subst 32793 69 16524 17149 32795
= 1 32792
spec 17309 112 17310
subst 32797 32255 32245 32798 32795
subst 32789 32255 32790 32796 32799
subst 32789 32790 32114 32791 32800
refl 32786
law 32802
subst 32788 32245 32114 32801 32803
+ 1 32783
= 32784 32805
refl 32782
law 32807
subst 32806 69 16524 17149 32808
subst 32785 32786 32732 32804 32809
* 112 25
+ 586 492
= 32811 32812
spec 30714 5 30715
spec 32813 16809 32814
subst 32781 32782 32732 32810 32815
refl 32778
law 32817
subst 32780 32772 32732 32816 32818
+ 1 32775
= 32776 32820
= 32774 1
+ 252 31919
* 51 19453
+ 14168 32824
= 32825 1
+ 5 31919
+ 17 32824
= 32828 25
spec 56 16809 3841
refl 32827
law 32831
subst 32829 31919 16809 32830 32832
+ 1 32824
= 32825 32834
refl 32823
law 32836
subst 32835 252 5 24788 32837
subst 32826 32827 32727 32833 32838
spec 31261 16809 31262
subst 32822 32823 32727 32839 32840
refl 32773
law 32842
subst 32821 32771 32727 32841 32843
subst 32777 32778 32733 32819 32844
spec 32709 32727 32710
subst 32731 32773 32733 32845 32846
subst 32731 32733 32574 32770 32847
* 19165 3542
* 19200 16869
= 32850 31331
= 16869 1
* 19200 5
* 14802 17
= 32854 1
+ 252 148
+ 14168 146
= 32857 1
+ 5 148
+ 17 146
= 32860 25
refl 32859
law 32862
subst 32861 148 16809 31196 32863
+ 1 146
= 32857 32865
refl 32856
law 32867
subst 32866 252 5 24788 32868
subst 32858 32859 32727 32864 32869
spec 31352 5 31353
subst 32855 32856 32727 32870 32871
= 16869 16821
refl 3542
law 32874
subst 32873 387 19200 19224 32875
subst 32852 32853 32727 32872 32876
refl 32849
law 32878
subst 32851 3542 32727 32877 32879
* 1 16869
= 32563 32881
refl 32557
law 32883
subst 32882 168 19165 19194 32884
subst 32565 32849 32728 32880 32885
subst 32565 32728 32574 32848 32886
subst 32565 32574 32566 32726 32887
subst 32565 32566 19687 32571 32888
subst 32564 32557 19687 32889 32884
* 28242 1
= 32891 32440
= 1 32560
= 32560 1
* 389 387
* 32895 19687
* 351 349
* 32897 28242
* 1 28242
= 32898 32899
spec 11733 387 11734
refl 32896
law 32902
subst 32900 32895 19687 32901 32903
= 1 32898
* 32897 1
* 351 799
= 32906 32907
spec 11646 387 11647
spec 32908 19687 32909
subst 32905 32896 32558 32910 32903
subst 32894 32896 32389 32904 32911
refl 32558
law 32913
subst 32893 32558 32389 32912 32914
refl 32390
law 32916
subst 32892 32389 32558 32915 32917
subst 32562 19687 32557 32890 32918
* 16869 1
* 27304 32920
* 32563 8154
= 32921 32922
* 27350 59
* 796 11052
= 32924 32925
all 32926
* 14082 59
* 1386 70
= 32928 32929
all 32930
all 32931
spec 592 168 3841
spec 32932 389 32933
spec 32927 3542 32934
spec 32923 32423 32935
subst 32556 32559 32390 32919 32936
refl 32444
law 32938
subst 32555 32444 32390 32937 32939
refl 32438
law 32941
subst 32554 32390 32444 32940 32942
subst 32443 32446 32429 32552 32943
+ 32435 1
= 32436 32945
refl 32434
law 32947
subst 32946 32388 32391 3841 32948
subst 32437 32438 32429 32944 32949
+ 32416 1
* 28243 32951
+ 32435 32530
= 32952 32953
* 32405 8
+ 32406 32536
= 32955 32956
all 32957
spec 74 19688 3841
spec 32958 32424 32959
spec 32954 1 32960
subst 32432 32434 32429 32950 32961
mp 32430 32431 32962
intro 32963
mp 32422 32426 32964
intro 32965
mp 32414 3841 32966
intro 32967
gen 32968
mp 32394 32403 32969
intro 32970
dne 32971
mp 32387 3841 32972
intro 32973
gen 32974
mp 32313 32378 32975
intro 32976
dne 32977
mp 32310 3841 32978
intro 32979
gen 32980
mp 611 3841 32981
intro 32982
dne 32983
intro 32984
intro 32985
intro 32986
intro 32987
gen 32988
gen 32989
gen 32990
gen 32991
mp 634 32300 32992
intro 32993
* 25773 69
= 32995 1
* 112 83
* 112 69
* 127 32998
= 32999 1
* 112 16815
* 146 148
= 1 33002
spec 32633 70 32634
refl 588
law 33005
subst 33003 588 33001 33004 33006
= 32999 15908
= 32998 1
* 17 148
= 1 33010
= 33010 1
= 33010 70
refl 16815
law 33014
subst 33013 70 16821 31872 33015
subst 33012 32243 32110 32264 33016
subst 33011 16815 32110 33017 33015
* 17 64
= 32603 1
* 1 69
= 32612 59
refl 33021
law 33023
subst 33022 69 16524 17149 33024
* 16821 5
spec 31866 5 31867
* 70 5
= 32624 16821
refl 33028
law 33030
subst 33029 70 16821 31872 33031
= 1 32624
spec 17038 5 31877
subst 33033 33028 33019 33034 33031
subst 33020 33028 33026 33032 33035
subst 33020 33026 33021 33027 33036
subst 33020 33021 32110 33025 33037
= 32998 492
refl 83
law 33040
subst 33039 59 64 16824 33041
subst 33009 33019 32110 33038 33042
subst 33009 32110 16815 33018 33043
refl 32997
law 33045
subst 33008 83 16815 33044 33046
subst 33000 33001 588 33007 33047
spec 31172 59 31173
subst 32996 32997 588 33048 33049
gen 33050
gen 33051
gen 33052
gen 33053
mp 593 32994 33054
intro 33055
spec 575 1 3841
mp 483 33057 3841
* 17 31762
s 33059
= 1413 33060
imp 33061 89
all 33062
imp 33063 89
s 59
* 6 33065
= 33066 579
spec 33062 33065 3841
s 64
* 193 33069
* 1 1
* 1 33071
s 33072
= 33070 33073
subst 19015 5 193 3841 19083
* 6 5
s 33076
* 19916 33077
= 33078 1
+ 33071 33072
+ 33071 33080
+ 33071 33081
+ 1 33082
+ 1 33083
+ 1 33084
+ 51 33085
+ 51 33086
* 193 193
* 193 33088
s 33089
* 6 6
* 6 33091
s 33092
= 1 33093
= 33093 1
+ 33086 51
+ 577 578
+ 577 33097
+ 577 33098
+ 5 33099
+ 5 33100
+ 5 33101
+ 51 33102
+ 33103 51
= 33104 1
+ 33085 51
+ 51 33106
+ 33102 51
+ 51 33108
= 33109 470
= 33108 1
+ 51 33084
+ 1 33112
spec 14806 33084 14808
+ 33084 51
+ 1 33115
+ 33101 51
+ 5 33117
= 33118 8
= 33117 1
+ 51 33083
+ 1 33121
spec 14806 33083 14808
+ 33083 51
+ 1 33124
+ 33100 51
+ 5 33126
= 33127 8
= 33126 1
+ 51 33082
+ 1 33130
spec 14806 33082 14808
+ 33082 51
+ 1 33133
+ 33099 51
+ 5 33135
= 33136 8
= 33135 1
+ 51 33081
+ 33071 33139
+ 577 470
+ 577 1
+ 51 33142
= 33141 33143
+ 31762 8
+ 31762 1
+ 5 33146
= 33145 33147
all 33148
spec 34 33071 3841
spec 33149 51 33150
spec 33144 33081 33151
+ 33081 51
+ 33071 33153
+ 33098 51
+ 577 33155
= 33156 33142
= 33155 1
+ 51 33080
+ 33071 33159
spec 33144 33080 33151
+ 33080 51
+ 33071 33162
+ 33097 51
+ 577 33164
= 33165 33142
= 33164 1
+ 51 33072
+ 33071 33168
spec 33144 33072 33151
+ 33072 51
+ 33071 33171
+ 578 51
+ 577 33173
= 33174 33142
+ 578 1
+ 1 578
= 33176 33177
spec 15 33072 3841
spec 33178 51 33179
refl 33172
law 33181
subst 33175 33171 33168 33180 33182
+ 33097 1
+ 577 33176
= 33184 33185
+ 31762 5
+ 33187 1
= 33188 33145
all 33189
spec 23 33071 3841
spec 33190 33072 33191
spec 33186 51 33192
subst 33167 33172 33169 33183 33193
subst 33167 33169 33159 33170 33194
refl 33163
law 33196
subst 33166 33162 33159 33195 33197
+ 33098 1
+ 577 33184
= 33199 33200
spec 33190 33080 33191
spec 33201 51 33202
subst 33158 33163 33160 33198 33203
subst 33158 33160 33139 33161 33204
refl 33154
law 33206
subst 33157 33153 33139 33205 33207
+ 33099 1
+ 577 33199
= 33209 33210
spec 33190 33081 33191
spec 33211 51 33212
subst 33138 33154 33140 33208 33213
subst 33138 33140 33130 33152 33214
refl 33134
law 33216
subst 33137 33133 33130 33215 33217
+ 33100 1
+ 5 33209
= 33219 33220
spec 22 33082 14823
spec 33221 51 33222
subst 33129 33134 33131 33218 33223
subst 33129 33131 33121 33132 33224
refl 33125
law 33226
subst 33128 33124 33121 33225 33227
+ 33101 1
+ 5 33219
= 33229 33230
spec 22 33083 14823
spec 33231 51 33232
subst 33120 33125 33122 33228 33233
subst 33120 33122 33112 33123 33234
refl 33116
law 33236
subst 33119 33115 33112 33235 33237
+ 33102 1
+ 5 33229
= 33239 33240
spec 22 33084 14823
spec 33241 51 33242
subst 33111 33116 33113 33238 33243
subst 33111 33113 33086 33114 33244
refl 33107
law 33246
subst 33110 33106 33086 33245 33247
+ 33103 1
+ 51 33239
= 33249 33250
spec 18225 33085 18226
spec 33251 51 33252
subst 33105 33107 33087 33248 33253
s 33086
= 1 33104
+ 33086 0
s 33257
+ 33103 0
s 33259
= 33260 193
add0 33086
law 33262
refl 33258
law 33264
subst 33261 33257 33086 33263 33265
addS 33086 0
law 33267
subst 33105 33258 33255 33266 33268
refl 33096
law 33270
subst 33256 33096 33255 33269 33271
= 33093 193
= 33092 1
+ 1 33071
+ 1 33275
+ 51 33276
* 470 33277
+ 5 577
+ 5 33279
+ 51 33280
* 7972 33281
= 33282 1
+ 1 33081
+ 33277 33284
+ 5 33098
+ 33281 33286
= 33287 1
+ 33276 33284
+ 51 33289
+ 33280 33286
+ 51 33291
= 33292 470
= 33291 1
+ 33275 33284
+ 1 33295
+ 33279 33286
+ 5 33297
= 33298 8
= 33297 1
+ 33071 33284
+ 1 33301
+ 577 33286
+ 5 33303
= 33304 8
+ 577 8
+ 5 33142
= 33306 33307
spec 33149 1 33150
spec 33308 33081 33309
refl 33302
law 33311
subst 33305 33301 33083 33310 33312
+ 33279 1
= 33314 33307
spec 22 33071 14823
spec 33315 33284 33316
subst 33300 33302 33084 33313 33317
refl 33296
law 33319
subst 33299 33295 33084 33318 33320
+ 33280 1
+ 5 33314
= 33322 33323
spec 22 33275 14823
spec 33324 33284 33325
subst 33294 33296 33085 33321 33326
refl 33290
law 33328
subst 33293 33289 33085 33327 33329
+ 33281 1
+ 51 33322
= 33331 33332
spec 18225 33276 18226
spec 33333 33284 33334
subst 33288 33290 33086 33330 33335
* 51 33277
* 1 33277
+ 33337 33338
* 51 33281
* 5 33281
+ 33340 33341
= 33342 1
+ 33277 33338
+ 33281 33341
= 33345 33331
= 33341 1
* 1 33276
+ 52 33348
* 5 33280
+ 22364 33350
= 33351 1
+ 1 33348
+ 5 33350
= 33354 8
= 33350 1
* 1 33275
+ 33071 33357
* 5 33279
+ 577 33359
= 33360 33142
* 5 8
+ 577 59
= 33362 33363
spec 73 1 30010
spec 33364 33071 33365
refl 33358
law 33367
subst 33361 33357 33080 33366 33368
spec 33364 33275 33365
subst 33356 33358 33081 33369 33370
refl 33353
law 33372
subst 33355 33348 33081 33371 33373
+ 1 33350
= 33351 33375
refl 33349
law 33377
subst 33376 52 1 22367 33378
subst 33352 33353 33284 33374 33379
spec 30024 33276 30025
subst 33347 33349 33284 33380 33381
refl 33344
law 33383
subst 33346 33338 33284 33382 33384
+ 1 33341
= 33342 33386
= 33340 1
* 51 33276
+ 20271 33389
* 51 33280
+ 20271 33391
= 33392 1
+ 51 33389
+ 51 33391
= 33395 470
= 33391 1
* 51 33275
+ 55 33398
* 51 33279
+ 252 33400
= 33401 1
+ 1 33398
+ 5 33400
= 33404 8
= 33400 1
* 51 33071
+ 55 33407
* 51 577
+ 252 33409
= 33410 1
+ 1 33407
+ 5 33409
= 33413 8
spec 56 33071 3841
refl 33412
law 33416
subst 33414 33407 33071 33415 33417
+ 1 33409
= 33410 33419
refl 33408
law 33421
subst 33420 55 1 25160 33422
subst 33411 33412 33275 33418 33423
spec 24646 1 24647
spec 24645 33071 33425
subst 33406 33408 33275 33424 33426
refl 33403
law 33428
subst 33405 33398 33275 33427 33429
+ 1 33400
= 33401 33431
refl 33399
law 33433
subst 33432 55 1 25160 33434
subst 33402 33403 33276 33430 33435
spec 24645 33275 33425
subst 33397 33399 33276 33436 33437
refl 33394
law 33439
subst 33396 33389 33276 33438 33440
+ 1 33391
= 33392 33442
refl 33390
law 33444
subst 33443 20271 51 20353 33445
subst 33393 33394 33277 33441 33446
spec 31937 33276 31938
subst 33388 33390 33277 33447 33448
refl 33339
law 33450
subst 33387 33337 33277 33449 33451
subst 33343 33344 33285 33385 33452
spec 7976 1 7977
spec 7975 33277 33454
subst 33283 33339 33285 33453 33455
subst 33283 33285 33086 33336 33456
* 470 33088
* 7972 33091
= 33459 7973
= 33091 1
* 470 470
* 7972 7972
= 33463 1
+ 470 33275
spec 18224 33275 32365
* 1 470
+ 31935 33467
* 51 7972
* 5 7972
+ 33469 33470
= 33471 1
+ 470 33467
+ 7972 33470
= 33474 18223
= 33470 1
+ 52 33071
+ 22364 577
+ 1 577
= 33478 33479
refl 33477
law 33481
subst 33480 52 1 22367 33482
spec 30024 1 30025
subst 33476 33477 33275 33483 33484
refl 33473
law 33486
subst 33475 33467 33275 33485 33487
+ 1 33470
= 33471 33489
= 33469 1
+ 20271 252
= 33492 1
+ 51 55
+ 51 252
= 33495 470
refl 33494
law 33497
subst 33496 55 1 25160 33498
+ 1 252
= 33492 33500
refl 31936
law 33502
subst 33501 20271 51 20353 33503
subst 33493 33494 470 33499 33504
spec 31937 1 31938
subst 33491 31936 470 33505 33506
refl 33468
law 33508
subst 33490 31935 470 33507 33509
subst 33472 33473 33465 33488 33510
spec 7975 470 33454
subst 33464 33468 33465 33511 33512
subst 33464 33465 33277 33466 33513
* 470 193
* 7972 6
= 33516 7973
refl 33515
law 33518
subst 33517 193 470 14878 33519
= 33091 15162
refl 33088
law 33522
subst 33521 193 470 14878 33523
subst 33461 33515 33462 33520 33524
subst 33461 33462 33277 33514 33525
refl 33458
law 33527
subst 33460 33088 33277 33526 33528
* 1 33091
= 33092 33530
refl 33089
law 33532
subst 33531 193 470 14878 33533
subst 33274 33458 33278 33529 33534
subst 33274 33278 33086 33457 33535
refl 33090
law 33537
subst 33273 33089 33086 33536 33538
subst 33095 33255 33096 33272 33539
subst 33095 33096 33087 33254 33540
subst 33094 33090 33087 33541 33538
+ 51 470
+ 51 33275
* 33543 33544
+ 51 7972
+ 51 33279
* 33546 33547
= 33548 1
+ 1 33284
+ 51 33550
+ 33544 33551
+ 5 33286
+ 51 33553
+ 33547 33554
= 33555 1
+ 33275 33551
+ 51 33557
+ 33279 33554
+ 51 33559
= 33560 470
= 33559 1
+ 33071 33551
+ 1 33563
+ 577 33554
+ 5 33565
= 33566 8
= 33565 1
+ 33071 33550
+ 51 33569
+ 577 33553
+ 51 33571
= 33572 470
= 33571 1
spec 33308 33284 33309
subst 33574 33302 33084 33313 33575
refl 33570
law 33577
subst 33573 33569 33084 33576 33578
spec 33144 33550 33151
subst 33568 33570 33112 33579 33580
refl 33564
law 33582
subst 33567 33563 33112 33581 33583
spec 33315 33551 33316
subst 33562 33564 33113 33584 33585
subst 33562 33113 33086 33114 33586
refl 33558
law 33588
subst 33561 33557 33086 33587 33589
+ 33547 1
+ 51 33314
= 33591 33592
spec 18225 33275 18226
spec 33593 33551 33594
subst 33556 33558 33087 33590 33595
* 51 33544
* 470 33544
+ 33597 33598
* 51 33547
* 7972 33547
+ 33600 33601
= 33602 1
+ 33544 33598
+ 33547 33601
= 33605 33591
= 33601 1
+ 1 33080
+ 33544 33608
+ 5 33097
+ 33547 33610
= 33611 1
+ 33275 33608
+ 51 33613
+ 33279 33610
+ 51 33615
= 33616 470
= 33615 1
+ 33071 33608
+ 1 33619
+ 577 33610
+ 5 33621
= 33622 8
spec 33308 33080 33309
refl 33620
law 33625
subst 33623 33619 33284 33624 33626
spec 33315 33608 33316
subst 33618 33620 33550 33627 33628
refl 33614
law 33630
subst 33617 33613 33550 33629 33631
spec 33593 33608 33594
subst 33612 33614 33551 33632 33633
* 1 33544
+ 33597 33635
* 5 33547
+ 33600 33637
= 33638 1
+ 33544 33635
+ 33547 33637
= 33641 33591
= 33637 1
+ 52 33357
+ 22364 33359
= 33645 1
+ 1 33357
+ 5 33359
= 33648 8
refl 33647
law 33650
subst 33649 33357 33080 33366 33651
+ 1 33359
= 33645 33653
refl 33644
law 33655
subst 33654 52 1 22367 33656
subst 33646 33647 33608 33652 33657
spec 30024 33275 30025
subst 33643 33644 33608 33658 33659
refl 33640
law 33661
subst 33642 33635 33608 33660 33662
+ 1 33637
= 33638 33664
= 33600 1
+ 20271 33398
+ 20271 33400
= 33668 1
+ 51 33398
+ 51 33400
= 33671 470
refl 33670
law 33673
subst 33672 33398 33275 33427 33674
= 33668 33431
refl 33667
law 33677
subst 33676 20271 51 20353 33678
subst 33669 33670 33544 33675 33679
spec 31937 33275 31938
subst 33666 33667 33544 33680 33681
refl 33636
law 33683
subst 33665 33597 33544 33682 33684
subst 33639 33640 33609 33663 33685
spec 7975 33544 33454
subst 33607 33636 33609 33686 33687
subst 33607 33609 33551 33634 33688
refl 33604
law 33690
subst 33606 33598 33551 33689 33691
+ 1 33601
= 33602 33693
refl 33599
law 33695
subst 33694 33597 33544 33682 33696
subst 33603 33604 33552 33692 33697
* 33546 1
+ 55 7973
= 33699 33700
spec 7976 470 7977
spec 33701 33544 33702
subst 33549 33599 33552 33698 33703
subst 33549 33552 33087 33596 33704
* 193 1
s 33706
* 33543 33707
* 33546 33077
= 33709 33699
= 33077 1
+ 33275 51
+ 33279 51
= 33713 1
+ 51 33071
+ 1 33715
spec 14806 33071 14808
+ 33071 51
+ 1 33718
+ 577 51
+ 5 33720
= 33721 8
= 33142 33479
spec 15 33071 3841
spec 33723 51 33724
refl 33719
law 33726
subst 33722 33718 33715 33725 33727
spec 33315 51 33316
subst 33714 33719 33716 33728 33729
subst 33714 33716 33544 33717 33730
s 33275
= 1 33713
+ 33275 0
s 33734
+ 33279 0
s 33736
= 33737 193
add0 33275
law 33739
refl 33735
law 33741
subst 33738 33734 33275 33740 33742
addS 33275 0
law 33744
subst 33714 33735 33732 33743 33745
refl 33712
law 33747
subst 33733 33712 33732 33746 33748
= 33077 193
= 33076 1
* 470 1
* 7972 5
= 33753 1
+ 55 33071
+ 252 577
= 33756 33479
refl 33755
law 33758
subst 33757 55 1 25160 33759
spec 7975 1 33454
subst 33754 33755 33275 33760 33761
= 33076 64
refl 33706
law 33764
subst 33763 193 470 14878 33765
subst 33751 33752 33275 33762 33766
refl 33707
law 33768
subst 33750 33706 33275 33767 33769
subst 33711 33732 33712 33749 33770
subst 33711 33712 33544 33731 33771
refl 33708
law 33773
subst 33710 33707 33544 33772 33774
* 1 33077
= 33078 33776
s 193
= 19916 1
+ 470 51
+ 7972 51
= 33781 1
+ 51 14782
+ 51 14859
= 33784 470
refl 33783
law 33786
subst 33785 14782 470 14858 33787
spec 18224 51 32365
subst 33782 33783 33543 33788 33789
s 470
= 1 33781
+ 470 0
s 33793
+ 7972 0
s 33795
= 33796 193
add0 470
law 33798
refl 33794
law 33800
subst 33797 33793 470 33799 33801
addS 470 0
law 33803
subst 33782 33794 33791 33802 33804
refl 33780
law 33806
subst 33792 33780 33791 33805 33807
= 19916 193
refl 33778
law 33810
subst 33809 193 470 14878 33811
subst 33779 33791 33780 33808 33812
subst 33779 33780 33543 33790 33813
* 33778 33707
refl 33815
law 33816
subst 33777 33778 33543 33814 33817
subst 33079 33708 33545 33775 33818
subst 33079 33545 33087 33705 33819
subst 33079 33087 33090 33542 33820
subst 33074 193 5 33075 33821
mp 33067 33068 33822
intro 33823
mp 33064 3841 33824
intro 33825
gen 33826
mp 196 33058 33827
intro 33828
dne 33829
intro 33830
gen 33831
mp 585 33056 33832
intro 33833
spec 16894 1 16895
mp 483 33835 3841
mp 16892 33836 20624
intro 33837
mp 192 20636 33838
intro 33839
gen 33840
mp 576 33834 33841
intro 33842
imp 563 89
all 33844
= 28629 17
imp 33846 89
all 33847
imp 33848 89
imp 33849 89
imp 844 33850
imp 33851 89
imp 33852 89
all 33853
imp 33854 89
* 193 5
spec 553 33856 3841
spec 33855 17 33857
imp 852 89
all 33859
imp 33860 89
spec 33859 1 3841
imp 28636 852
* 614 1
+ 33864 5
= 33865 389
imp 33866 89
all 33867
imp 33868 89
imp 33869 89
imp 19418 33870
imp 33871 89
imp 33872 19427
all 33873
= 556 351
imp 33875 89
all 33876
imp 33877 89
imp 33878 89
imp 277 33879
imp 33880 89
= 351 279
imp 33882 89
all 33883
imp 33884 89
imp 33885 89
imp 277 33886
imp 33887 89
imp 33881 33888
all 33889
all 33890
spec 567 112 3841
spec 33891 17 33892
spec 33874 5 33893
spec 33863 1 33894
mp 563 33895 3841
mp 286 33862 33896
intro 33897
mp 33861 3841 33898
intro 33899
gen 33900
mp 33845 33858 33901
intro 33902
dne 33903
gen 33904
gen 33905
gen 33906
mp 574 33843 33907
intro 33908
mp 562 3841 28775
intro 33910
dne 33911
mp 277 3841 33912
mp 560 3841 3841
intro 33914
intro 33915
mp 562 3841 33916
intro 33917
dne 33918
spec 697 1 3841
= 1 28788
subst 33921 556 127 3841 28796
subst 25964 556 279 28797 33922
mp 280 33920 33923
intro 33924
mp 699 3841 33925
intro 33926
gen 33927
mp 559 33919 33928
intro 33929
dne 33930
mp 283 33913 33931
intro 33932
intro 33933
gen 33934
gen 33935
gen 33936
gen 33937
mp 568 33909 33938
intro 33939
= 542 168
imp 33941 89
all 33942
imp 33943 89
imp 33944 89
imp 540 33945
imp 33946 89
imp 33947 89
all 33948
imp 33949 89
imp 552 33950
all 33951
= 7 168
imp 33953 89
all 33954
imp 33955 89
+ 1413 5
= 33957 0
imp 33958 89
all 33959
imp 33960 89
imp 33961 89
imp 33956 33962
imp 33963 89
imp 33964 89
all 33965
imp 33966 89
ind 552
+ 58 0
= 33969 0
imp 33970 89
all 33971
imp 33972 89
imp 33973 89
imp 474 33974
imp 33975 89
spec 33965 0 3841
mp 474 3841 32315
* 193 0
+ 33979 0
= 33980 0
spec 33971 0 3841
* 6 0
+ 33983 0
= 33984 1
mul0 193
law 33986
add0 33979
law 33988
subst 33985 33979 0 33987 33989
mp 33981 33982 33990
intro 33991
mp 33973 33978 33992
intro 33993
mp 33976 33977 33994
intro 33995
mp 33967 33968 33996
+ 799 5
= 33998 387
imp 33999 89
all 34000
imp 34001 89
imp 34002 89
imp 21979 34003
imp 34004 89
imp 34005 89
all 34006
imp 34007 89
mp 546 3841 3841
intro 34009
intro 34010
mp 548 3841 34011
intro 34012
dne 34013
+ 22773 5
= 34015 349
imp 34016 89
all 34017
imp 34018 89
imp 34019 89
imp 31530 34020
imp 34021 89
imp 34022 89
all 34023
imp 34024 89
= 6 387
imp 34026 89
= 19630 349
imp 34028 89
all 34029
imp 34030 89
+ 799 168
= 34032 387
imp 34033 89
all 34034
imp 34035 89
imp 34036 89
imp 34031 34037
imp 34038 89
spec 34023 6 3841
imp 32344 89
imp 34041 21209
imp 14270 34042
spec 210 6 3841
spec 34043 387 34044
mp 27996 34045 3841
mp 34027 34046 3841
mp 34031 3841 34047
+ 541 6
= 34049 168
spec 34034 1 3841
+ 796 168
= 34052 1
s 542
s 28818
= 34055 193
refl 34054
law 34057
subst 34056 542 17 3841 34058
addS 541 5
law 34060
subst 34053 34054 168 34059 34061
mp 34050 34051 34062
intro 34063
mp 34036 34048 34064
intro 34065
mp 34039 34040 34066
intro 34067
mp 34025 3841 34068
intro 34069
+ 799 0
= 34071 387
imp 34072 89
all 34073
imp 34074 89
imp 34075 89
imp 22638 34076
imp 34077 89
spec 34023 0 3841
spec 474 112 3841
mp 22638 3841 34080
* 387 193
+ 34082 0
= 34083 168
spec 34073 193 3841
+ 29216 0
= 34086 1
+ 541 387
= 29061 1
+ 64 1
+ 64 168
= 34090 34091
= 1 349
= 1 168
refl 6
law 34095
subst 34094 6 387 3841 34096
refl 387
law 34098
subst 34093 387 6 34097 34099
+ 58 6
refl 34101
law 34102
subst 34092 6 387 34100 34103
subst 34089 34049 168 34062 34104
mulS 387 1
law 34106
add0 34082
law 34108
subst 34087 34082 34088 34107 34109
subst 34087 34088 168 34105 34110
mp 34084 34085 34111
intro 34112
mp 34075 34081 34113
intro 34114
mp 34078 34079 34115
intro 34116
mp 34025 3841 34117
intro 34118
mp 34027 34070 34119
intro 34120
dne 34121
mp 34025 3841 34122
intro 34123
gen 34124
mp 545 34014 34125
intro 34126
dne 34127
intro 34128
mp 548 3841 28953
intro 34130
dne 34131
mp 540 34129 34132
mp 34008 3841 34133
intro 34134
gen 34135
mp 551 3841 34136
intro 34137
dne 34138
intro 34139
gen 34140
mp 33952 33997 34141
gen 34142
mp 554 33940 34143
intro 34144
imp 21214 522
imp 483 34146
all 34147
imp 34148 526
imp 34149 89
imp 34150 89
imp 483 34151
imp 34152 89
imp 34153 89
all 34154
imp 34155 89
imp 534 34156
all 34157
imp 20557 522
imp 483 34159
all 34160
imp 34161 200
imp 34162 89
imp 34163 89
imp 483 34164
imp 34165 89
imp 34166 89
all 34167
imp 34168 89
ind 534
= 59 168
imp 34171 89
all 34172
imp 34173 89
imp 20557 34174
imp 483 34175
all 34176
imp 102 89
imp 34177 34178
imp 34179 89
imp 34180 89
imp 474 34181
imp 34182 89
spec 34167 193 3841
= 470 0
imp 34185 89
all 34186
imp 34187 89
spec 181 0 3841
imp 108 483
imp 479 34190
all 34191
spec 125 51 3841
spec 34192 1 34193
spec 34191 0 34194
mp 483 34195 3841
mp 20557 34196 3841
mp 34188 34189 34197
intro 34198
dne 34199
intro 34200
intro 34201
gen 34202
mp 34177 3841 34203
mp 102 34204 28611
intro 34205
mp 34180 33978 34206
intro 34207
mp 34183 34184 34208
intro 34209
mp 34169 34170 34210
= 8 349
imp 34212 89
all 34213
imp 34214 89
imp 34215 522
imp 483 34216
all 34217
imp 863 89
imp 34218 34219
imp 34220 89
imp 34221 89
imp 483 34222
imp 34223 89
imp 34224 89
all 34225
imp 34226 89
* 5 168
= 470 34228
imp 34229 89
all 34230
imp 34231 89
* 17 387
= 59 34233
imp 34234 89
all 34235
imp 34236 89
imp 21214 34237
imp 483 34238
all 34239
= 113 34228
imp 34241 89
all 34242
imp 34243 89
imp 34244 89
imp 34240 34245
imp 34246 89
imp 34247 89
imp 34232 34248
imp 34249 89
spec 34225 15162 3841
= 470 168
imp 34252 89
all 34253
imp 34254 89
spec 490 1 3841
spec 489 6 34256
mp 483 34257 3841
spec 474 5 3841
mp 34255 34258 34259
mp 34232 3841 34260
imp 34094 89
= 70 112
imp 34263 89
all 34264
imp 34265 89
= 70 148
imp 34267 89
all 34268
imp 34269 89
imp 34266 34270
spec 503 1 3841
spec 502 5 34272
spec 34271 168 34273
imp 601 649
imp 483 34275
spec 34276 1 3841
mp 483 34277 3841
spec 505 17 31644
spec 209 168 29304
mp 21214 34280 3841
mp 34262 34281 3841
mp 540 34279 34282
mp 518 34278 34283
mp 522 34274 34284
mp 34237 3841 34285
intro 34286
= 64 34228
spec 34235 5 3841
= 16821 34233
subst 6565 1 168 3841 7683
= 541 19086
spec 66 168 3841
spec 34292 5 34293
subst 34290 168 1 34291 34294
mp 34288 34289 34295
intro 34296
mp 34237 3841 34297
intro 34298
mp 34262 34287 34299
intro 34300
dne 34301
intro 34302
intro 34303
gen 34304
mp 34240 3841 34305
= 8 34228
imp 34307 89
all 34308
imp 34309 89
spec 27789 1 27790
spec 29459 15162 34311
mp 121 34312 3841
spec 513 1 3841
spec 512 6 34314
mp 34255 34315 34259
mp 34310 34313 34316
mp 34244 34306 34317
intro 34318
mp 34247 34261 34319
intro 34320
mp 34250 34251 34321
intro 34322
intro 34323
mp 121 3841 3841
intro 34325
intro 34326
mp 527 3841 34327
intro 34328
dne 34329
mp 121 34324 34330
intro 34331
mp 525 3841 3841
intro 34333
intro 34334
mp 527 3841 34335
intro 34336
dne 34337
mp 525 34332 34338
intro 34339
mp 528 3841 3841
intro 34341
intro 34342
mp 530 3841 34343
intro 34344
dne 34345
mp 528 34340 34346
intro 34347
mp 530 3841 27957
intro 34349
dne 34350
mp 483 34348 34351
intro 34352
mp 531 34353 3841
mp 34227 3841 34354
intro 34355
gen 34356
mp 533 3841 34357
intro 34358
dne 34359
intro 34360
gen 34361
mp 34158 34211 34362
gen 34363
mp 536 34145 34364
intro 34365
+ 29965 1
= 34367 69
imp 34368 89
all 34369
imp 34370 89
= 25 29965
imp 34372 89
all 34373
imp 34374 89
= 113 15896
imp 34376 89
all 34377
imp 34378 89
+ 15896 1
= 34380 5
imp 34381 89
all 34382
imp 34383 89
imp 34384 121
imp 34379 34385
spec 29460 22364 29461
spec 34386 59 34387
= 5 22364
spec 29311 22364 29312
= 1 29965
refl 22364
law 34392
subst 34391 22364 5 29982 34393
mp 34389 34390 34394
mp 34375 34388 34395
= 34380 148
imp 34397 89
all 34398
imp 34399 89
imp 483 34400
imp 21719 34401
= 147 11720
imp 34403 89
all 34404
imp 34405 89
imp 108 34406
imp 21775 34407
all 34408
= 2190 112
imp 34410 89
all 34411
imp 34412 89
+ 17011 1
= 34414 148
imp 34415 89
all 34416
imp 34417 89
imp 108 34418
imp 34413 34419
all 34420
all 34421
spec 157 5 3841
spec 34422 5 34423
spec 34409 51 34424
spec 34402 1 34425
mp 22110 34426 27990
mp 483 34427 3841
mp 34371 34396 34428
intro 34429
gen 34430
gen 34431
mp 514 34366 34432
intro 34433
+ 19170 1
= 34435 14859
imp 34436 89
all 34437
imp 34438 89
= 23541 18
imp 34440 89
all 34441
imp 34442 89
imp 34443 29457
all 34444
spec 166 5 3841
spec 34445 1 34446
spec 164 51 34447
= 169 14859
imp 34449 89
all 34450
imp 34451 89
= 34435 168
imp 34453 89
all 34454
imp 34455 89
+ 19175 1
= 34457 387
imp 34458 89
all 34459
imp 34460 89
= 34457 5
imp 34462 89
all 34463
imp 34464 89
imp 14270 34465
imp 34461 34466
+ 3686 1
= 34468 17
imp 34469 89
all 34470
imp 34471 89
= 34468 5
imp 34473 89
all 34474
imp 34475 89
imp 108 34476
imp 34472 34477
all 34478
spec 125 14859 3841
spec 34479 6 34480
spec 34467 14782 34481
= 14859 6
imp 32347 34465
spec 110 14859 3841
spec 34484 6 34485
subst 34094 6 7972 32358 34096
subst 32347 7972 6 34487 32345
mp 34483 34486 34488
mp 34456 34482 34489
= 7 14859
imp 34491 89
all 34492
imp 34493 89
= 388 168
imp 34495 89
all 34496
imp 34497 89
imp 186 14270
imp 34498 34499
spec 14279 193 14280
spec 34500 14782 34501
mp 173 34502 3841
= 193 14782
imp 14856 186
spec 110 193 3841
spec 34505 14782 34506
subst 14860 14782 470 14858 14876
subst 14856 470 14782 34508 14878
mp 34504 34507 34509
mp 34494 34503 34510
mp 34452 34490 34511
mp 34439 34448 34512
intro 34513
gen 34514
gen 34515
mp 507 34434 34516
intro 34517
= 15908 586
imp 34519 89
all 34520
imp 34521 89
* 112 64
= 34523 69
spec 34520 64 3841
* 127 16524
= 34526 1
* 492 5
* 11720 17
= 34529 16821
refl 34528
law 34531
subst 34530 492 17 3841 34532
= 1 34529
spec 24492 1 24493
spec 11723 5 34535
subst 34534 34528 34523 34536 34532
subst 34527 34528 69 34533 34537
mp 34524 34525 34538
intro 34539
mp 34522 3841 34540
intro 34541
gen 34542
mp 495 3841 34543
intro 34544
dne 34545
intro 34546
gen 34547
gen 34548
gen 34549
mp 504 34518 34550
intro 34551
+ 20271 1
= 34553 69
imp 34554 89
all 34555
imp 34556 89
= 470 20271
imp 34558 89
all 34559
imp 34560 89
= 34553 5
imp 34562 89
all 34563
imp 34564 89
imp 34565 483
imp 34561 34566
spec 34192 20271 34193
spec 34567 59 34568
= 51 20271
= 51 1
imp 34571 483
spec 110 51 3841
spec 34572 20271 34573
= 1 20271
refl 20271
law 34576
subst 34575 20271 51 20353 34577
mp 34570 34574 34578
mp 34561 34569 34579
= 34553 148
imp 34581 89
all 34582
imp 34583 89
imp 483 34584
imp 726 34585
= 29515 11720
imp 34587 89
all 34588
imp 34589 89
imp 108 34590
imp 597 34591
all 34592
spec 29530 5 29531
spec 34593 51 34594
spec 34586 1 34595
mp 479 34596 3841
mp 483 34597 3841
mp 34557 34580 34598
intro 34599
intro 34600
gen 34601
gen 34602
mp 491 34552 34603
intro 34604
imp 97 474
spec 175 0 3841
spec 34606 1 34607
mp 97 34608 20588
gen 34609
mp 475 34605 34610
intro 34611
= 51 298
imp 34613 89
all 34614
imp 34615 89
imp 34616 89
imp 296 34617
imp 34618 89
imp 20241 34619
imp 454 34620
all 34621
all 34622
imp 34623 20261
imp 34624 89
imp 34625 89
imp 20234 34626
imp 34627 89
imp 34628 89
all 34629
imp 34630 89
spec 467 51 3841
= 289 20304
imp 34633 89
all 34634
imp 34635 89
+ 20309 287
= 51 34637
imp 34638 89
all 34639
imp 34640 89
imp 34641 89
imp 34636 34642
imp 34643 89
imp 20300 34644
imp 454 34645
all 34646
all 34647
imp 34648 20322
imp 34649 89
imp 34650 89
imp 20285 34651
imp 34652 89
spec 34629 51 3841
mp 34648 3841 20424
mp 20285 34655 20396
intro 34656
mp 34650 20397 34657
intro 34658
mp 34653 34654 34659
intro 34660
mp 34631 34632 34661
intro 34662
mp 469 34612 34663
intro 34664
intro 20591
mp 246 3841 34666
spec 14279 1 14280
spec 31424 5 34668
mp 186 34669 3841
mp 204 34670 3841
mp 20401 20402 34671
intro 34672
dne 34673
intro 34674
mp 444 34667 34675
intro 34676
intro 34677
gen 34678
gen 34679
mp 450 34665 34680
intro 34681
imp 1780 231
imp 132 191
imp 34684 89
imp 34683 34685
imp 34686 89
imp 34687 89
all 34688
imp 34689 89
spec 34688 1 3841
mp 235 3841 19246
mp 117 3841 3841
intro 34693
dne 34694
intro 34695
mp 236 34692 34696
intro 34697
mp 239 34691 34698
intro 34699
mp 34690 3841 34700
intro 34701
gen 34702
mp 203 29309 34703
intro 34704
dne 34705
mp 242 3841 34706
intro 34707
= 14862 5
imp 204 34709
imp 108 245
imp 34711 89
imp 34710 34712
imp 34713 89
spec 240 0 3841
= 14864 1
spec 214 1 3841
spec 213 5 34717
mp 204 34718 3841
mp 108 34719 3841
subst 34716 1 5 34720 14868
intro 34721
mp 34710 3841 34722
mp 34711 34723 34666
intro 34724
mp 34714 34715 34725
intro 34726
mp 242 3841 34727
intro 34728
mp 200 34708 34729
intro 34730
dne 34731
gen 34732
gen 34733
mp 244 34682 34734
intro 34735
imp 117 89
= 221 220
* 112 193
= 220 34739
imp 34740 21253
imp 1780 34741
= 34739 221
= 112 5
imp 34743 34744
imp 29457 34745
all 34746
spec 226 5 3841
spec 34747 17 34748
spec 34742 1 34749
imp 34219 601
spec 206 17 3841
spec 34751 5 34752
mp 34737 34753 3841
mp 234 34750 34754
= 1 14691
subst 34756 220 221 3841 14888
mp 34738 34755 34757
subst 19015 5 17 34758 19083
mp 37 3841 34759
intro 34760
= 34739 220
imp 34762 13966
imp 132 34763
* 127 193
= 34765 221
= 127 5
imp 34766 34767
imp 27786 34768
all 34769
spec 226 17 3841
spec 34770 5 34771
spec 34764 1 34772
mp 117 34773 3841
mp 222 34774 3841
mp 37 3841 34775
intro 34776
mp 34737 34761 34777
intro 34778
dne 34779
intro 34780
gen 34781
gen 34782
gen 34783
mp 230 34736 34784
intro 34785
= 15162 0
= 127 128
= 1 15988
refl 19180
law 34790
subst 34789 19180 112 19214 34791
subst 34788 0 1 20624 34792
subst 13967 113 17 3841 34793
intro 34794
= 34090 0
= 24730 0
imp 34797 191
spec 218 64 3841
spec 34798 1 34799
+ 16524 5
= 34801 1
= 1 34228
mulS 1 5
law 34804
refl 15162
law 34806
subst 34803 15162 34090 34805 34807
subst 34802 15162 0 3841 34808
mp 34796 34800 34809
mp 191 34795 34810
intro 34811
+ 14691 15162
+ 14691 0
= 34813 34814
+ 1 34228
= 34816 14862
= 34228 0
imp 34817 34818
+ 1 34233
= 34820 13
= 34233 5
imp 34821 34822
all 34823
spec 46 15162 3841
spec 34824 0 34825
spec 34819 14691 34826
* 127 168
+ 34828 34228
= 34829 1
* 113 6
* 14694 168
= 34832 1
* 17 6
* 112 168
= 34835 1
+ 34828 0
= 1 34837
add0 14691
law 34839
refl 34814
law 34841
subst 34838 34814 14691 34840 34842
= 1 34828
refl 14691
law 34845
subst 34844 14691 34834 3841 34846
subst 34836 14691 34814 34843 34847
= 34832 3543
refl 34831
law 34850
subst 34849 113 17 3841 34851
subst 34833 34834 34814 34848 34852
+ 16809 112
+ 64 34854
+ 1 34855
= 1 34832
* 19171 7972
+ 5 127
* 34859 19165
= 34860 1
+ 1 64
+ 34862 34854
+ 32577 1
+ 5 24730
= 34864 34865
spec 22 64 14823
spec 34866 34854 34867
* 1 7972
* 112 7972
+ 34869 34870
* 5 19165
* 127 19165
+ 34872 34873
= 34874 1
+ 34862 34870
+ 32577 34873
= 34877 34864
= 34873 1
+ 112 16809
spec 19207 16809 19208
+ 15896 148
+ 15898 146
= 34883 1
+ 112 148
+ 127 146
= 34886 128
refl 34885
law 34888
subst 34887 148 16809 31196 34889
= 34883 32865
refl 34882
law 34892
subst 34891 15896 112 15903 34893
subst 34884 34885 34880 34890 34894
spec 15910 5 15917
subst 34879 34882 34880 34895 34896
subst 34879 34880 34854 34881 34897
refl 34876
law 34899
subst 34878 34870 34854 34898 34900
+ 1 34873
= 34874 34902
= 34872 1
+ 52 64
+ 22364 16524
+ 1 16524
= 34906 34907
refl 34905
law 34909
subst 34908 52 1 22367 34910
spec 30024 5 30025
subst 34904 34905 34862 34911 34912
refl 34871
law 34914
subst 34903 34869 34862 34913 34915
subst 34875 34876 34863 34901 34916
* 34859 1
+ 59 15908
= 34918 34919
spec 79 112 30035
spec 34920 7972 34921
subst 34861 34871 34863 34917 34922
subst 34861 34863 34856 34868 34923
* 19171 6
* 34859 168
= 34926 34918
refl 34925
law 34928
subst 34927 6 7972 32358 34929
spec 19207 1 19208
subst 34849 113 19171 34931 34851
subst 34833 34925 34858 34930 34932
subst 34833 34858 34856 34924 34933
subst 34857 34831 34856 34934 34851
+ 34854 34862
+ 19453 127
+ 34937 32577
= 34938 1
+ 64 112
+ 1 34940
+ 16809 34941
+ 16524 127
+ 5 34943
+ 19453 34944
= 34945 1
+ 16809 34940
+ 1 34947
+ 19453 34943
+ 5 34949
= 34950 8
+ 19453 24730
+ 16524 31796
= 34952 34953
spec 32757 64 32758
spec 34954 112 34955
refl 34948
law 34957
subst 34951 34947 34855 34956 34958
spec 32757 1 32758
spec 31798 34940 34960
subst 34946 34948 34856 34959 34961
+ 112 34862
+ 16809 34963
+ 127 32577
+ 19453 34965
= 34966 31796
= 34965 1
+ 112 64
+ 1 34969
+ 127 16524
+ 5 34971
= 34972 8
spec 19207 64 19208
refl 34970
law 34975
subst 34973 34969 34940 34974 34976
spec 30332 64 30333
subst 34968 34970 34941 34977 34978
refl 34964
law 34980
subst 34967 34963 34941 34979 34981
+ 34937 1
+ 19453 128
= 34983 34984
+ 2117 5
+ 34986 1
= 34987 32753
all 34988
spec 23 16809 3841
spec 34989 112 34990
spec 34985 34862 34991
subst 34939 34964 34942 34982 34992
subst 34939 34942 34856 34962 34993
+ 34854 15162
+ 34937 34228
= 34996 34983
= 34228 1
= 34228 59
subst 34999 6 7972 32358 34807
subst 34998 34869 34862 34913 35000
refl 34995
law 35002
subst 34997 15162 34862 35001 35003
= 34829 34816
= 34828 1
= 34828 15908
subst 35007 6 7972 32358 34846
subst 35006 34870 34854 34898 35008
refl 34813
law 35010
subst 35005 14691 34854 35009 35011
subst 34830 34995 34936 35004 35012
subst 34830 34936 34856 34994 35013
subst 34830 34856 34831 34935 35014
subst 34830 34831 34814 34853 35015
mp 34815 34827 35016
mp 34787 34812 35017
mp 13966 3841 35018
intro 35019
gen 35020
mp 116 3841 35021
intro 35022
dne 35023
intro 35024
intro 35025
gen 35026
gen 35027
gen 35028
mp 227 34786 35029
intro 35030
+ 5 193
= 35032 0
= 193 0
imp 35033 35034
imp 217 35035
all 35036
= 14862 0
imp 35038 245
ind 217
mp 35039 35040 34666
= 9 0
nz 8
law 35043
= 2295 1
+ 17 6
= 1 35046
addS 5 1
law 35048
refl 35032
law 35050
subst 35047 35032 9 35049 35051
subst 35045 35032 0 3841 35052
mp 35042 35044 35053
intro 35054
dne 35055
intro 35056
intro 35057
gen 35058
mp 35037 35041 35059
gen 35060
mp 219 35031 35061
intro 35062
spec 19897 1 19898
mp 108 35064 3841
mp 187 35065 3841
mp 186 34669 35066
mp 204 35067 3841
mp 20401 20402 35068
intro 35069
dne 35070
intro 35071
intro 35072
gen 35073
gen 35074
mp 215 35063 35075
intro 35076
spec 1773 1 3841
= 21315 1
= 1 133
refl 135
law 35081
subst 35080 135 17 3841 35082
subst 13969 17 135 35083 13977
= 21315 128
+ 51 19171
+ 112 193
+ 127 6
= 1 35088
= 35088 1
+ 112 470
+ 127 7972
= 35092 1
+ 51 113
+ 51 14694
= 35095 470
refl 35094
law 35097
subst 35096 113 19171 34931 35098
= 14835 14838
spec 30323 51 30324
spec 35100 1 35101
subst 35093 35094 35086 35099 35102
= 35088 128
refl 35087
law 35105
subst 35104 193 470 14878 35106
subst 35090 35091 35086 35103 35107
subst 35089 35087 35086 35108 35106
+ 19200 1
+ 14802 5
= 35111 1
+ 14802 1
= 35113 14838
spec 18225 112 18226
spec 35114 1 35115
subst 35112 35094 35086 35099 35116
= 21315 13
refl 388
law 35119
subst 35118 387 19200 19224 35120
subst 35079 35110 35086 35117 35121
subst 35079 35086 35087 35109 35122
subst 35085 193 5 33075 35123
subst 35079 135 17 35084 35124
mp 1738 35078 35125
intro 35126
mp 1775 3841 35127
intro 35128
gen 35129
mp 196 20637 35130
intro 35131
dne 35132
mp 1741 3841 35133
intro 35134
= 112 113
= 1 19180
refl 19178
law 35138
subst 35137 19178 17 19184 35139
subst 35136 0 1 20624 35140
subst 14562 25 5 3841 35141
mp 37 3841 35142
intro 35143
dne 35144
mp 1741 3841 35145
intro 35146
mp 192 35135 35147
intro 35148
dne 35149
mp 1741 3841 35150
intro 35151
gen 35152
mp 107 3841 35153
intro 35154
dne 35155
intro 35156
intro 35157
gen 35158
gen 35159
mp 211 35077 35160
intro 35161
imp 1324 21158
all 35163
imp 206 35164
all 35165
imp 97 89
imp 35167 20557
all 35168
ind 206
mp 97 3841 20588
intro 35171
dne 35172
intro 35173
gen 35174
mp 35169 35170 35175
spec 175 1 3841
spec 174 17 35177
spec 34751 1 3841
= 350 6
imp 35180 89
all 35181
imp 35182 89
imp 863 35183
spec 175 17 3841
spec 35184 1 35185
mp 121 35186 3841
subst 14276 193 5 33075 35187
mp 1741 3841 35188
intro 35189
mp 526 35179 35190
mp 518 35178 35191
subst 34215 193 5 33075 35192
mp 20445 3841 35193
intro 35194
gen 35195
mp 196 20637 35196
intro 35197
dne 35198
mp 21158 3841 35199
intro 35200
spec 97 6 3841
subst 21214 0 1 20624 35202
mp 21158 3841 35203
intro 35204
mp 192 35201 35205
intro 35206
dne 35207
intro 35208
gen 35209
intro 35210
gen 35211
mp 35166 35176 35212
mp 207 35162 35213
intro 35214
imp 35034 89
= 6 193
imp 35217 89
all 35218
imp 35219 89
imp 35216 35220
imp 198 35221
all 35222
imp 245 89
= 0 193
imp 35225 89
all 35226
imp 35227 89
imp 35224 35228
ind 198
mp 245 3841 20591
intro 35231
dne 35232
intro 35233
mp 35229 35230 35234
= 193 193
spec 35218 1 3841
refl 193
law 35238
mp 35236 35237 35239
intro 35240
intro 35241
intro 35242
gen 35243
mp 35223 35235 35244
mp 199 35215 35245
intro 35246
spec 110 1 3841
spec 109 5 35248
subst 19015 5 1 3841 19083
mp 6565 35249 35250
mp 204 34670 35251
mp 20401 20402 35252
intro 35253
intro 35254
gen 35255
gen 35256
mp 190 35247 35257
intro 35258
nz 1
law 35260
= 35032 14864
= 14696 14862
= 6 0
imp 35263 35264
spec 14704 0 14705
spec 35265 5 35266
= 35046 1
= 1 19178
refl 14864
law 35270
subst 35269 14864 5 22359 35271
subst 32329 5 14864 35272 3841
+ 17 7972
= 35274 1
+ 17 470
= 35276 32338
spec 30169 51 30170
spec 35277 1 35278
subst 35275 14805 32326 32336 35279
= 35046 25
subst 35281 193 470 14878 35051
subst 35268 14804 32326 35280 35282
subst 35268 32326 7 32363 35283
subst 35268 7 14864 35273 35284
mp 35262 35267 35285
mp 35034 35261 35286
mp 89 3841 35287
intro 35288
gen 35289
mp 179 3841 35290
intro 35291
dne 35292
intro 35293
gen 35294
mp 182 35259 35295
intro 35296
spec 34496 1 3841
+ 387 5
= 35299 193
= 1 135
refl 25
law 35302
subst 35301 25 5 3841 35303
subst 19015 5 25 35304 19083
= 35299 1
+ 51 42
s 25
s 135
= 1 35309
= 35309 1
+ 42 51
+ 5 112
+ 35313 51
= 35314 1
+ 1 19165
spec 14806 17 14808
+ 1 19170
+ 5 19175
= 35319 8
refl 35318
law 35321
subst 35320 19170 19165 19174 35322
+ 35313 1
= 35324 30167
spec 22 17 14823
spec 35325 51 35326
subst 35315 35318 35316 35323 35327
subst 35315 35316 35307 35317 35328
s 42
= 1 35314
+ 42 0
s 35332
+ 35313 0
s 35334
= 35335 193
add0 42
law 35337
refl 35333
law 35339
subst 35336 35332 42 35338 35340
addS 42 0
law 35342
subst 35315 35333 35330 35341 35343
refl 35312
law 35345
subst 35331 35312 35330 35344 35346
= 35309 193
spec 19172 1 19173
refl 35308
law 35350
subst 35348 25 42 35349 35351
subst 35311 35330 35312 35347 35352
subst 35311 35312 35307 35329 35353
subst 35310 35308 35307 35354 35351
+ 19200 5
= 35356 1
+ 51 135
= 35358 470
refl 32338
law 35360
subst 35359 25 42 35349 35361
= 35110 35094
spec 18225 17 18226
spec 35363 1 35364
subst 35357 32338 35307 35362 35365
= 35299 13
refl 169
law 35368
subst 35367 168 19165 19194 35369
subst 35306 32337 35307 35366 35370
subst 35306 35307 35308 35355 35371
subst 35300 25 5 35305 35372
mp 170 35298 35373
intro 35374
mp 34498 3841 35375
intro 35376
gen 35377
mp 107 3841 35378
intro 35379
dne 35380
intro 35381
gen 35382
gen 35383
mp 176 35297 35384
intro 35385
spec 130 1 3841
+ 113 5
= 35388 18
= 23541 113
= 14694 112
imp 35390 35391
= 27511 8
= 14710 5
imp 35393 35394
all 35395
spec 40 113 3841
spec 35396 17 35397
spec 35392 5 35398
+ 14694 17
= 35400 1
+ 1 35313
+ 133 5
= 1 35403
= 35403 1
+ 17 127
+ 35406 5
= 35407 1
+ 5 19171
spec 32 112 30185
+ 17 14694
= 35411 25
refl 30167
law 35413
subst 35412 113 19171 34931 35414
+ 35406 1
+ 17 128
= 35416 35417
spec 29872 112 29873
spec 35418 1 35419
subst 35408 30167 35409 35415 35420
subst 35408 35409 35402 35410 35421
= 35403 13
spec 19207 5 19208
refl 159
law 35425
subst 35423 135 35313 35424 35426
subst 35405 35324 35402 35422 35427
subst 35404 159 35402 35428 35426
+ 19171 5
+ 34859 17
= 35431 1
+ 1 135
+ 5 133
= 35434 8
refl 35433
law 35436
subst 35435 135 35313 35424 35437
+ 34859 1
= 35439 30331
spec 22 112 14823
spec 35440 5 35441
subst 35432 35433 35402 35438 35442
= 35400 42
refl 35388
law 35445
subst 35444 113 19171 34931 35446
subst 35401 35430 35402 35443 35447
subst 35401 35402 159 35429 35448
subst 35401 159 18 3841 35449
mp 35389 35399 35450
mp 114 35387 35451
intro 35452
mp 132 3841 35453
intro 35454
gen 35455
mp 162 3841 35456
intro 35457
dne 35458
intro 35459
gen 35460
gen 35461
gen 35462
mp 167 35386 35463
intro 35464
+ 15861 1
= 35466 146
imp 35467 89
all 35468
imp 35469 89
+ 15864 1
= 35471 15861
imp 35472 89
all 35473
imp 35474 89
+ 16809 15908
+ 15861 35476
= 35477 146
spec 35473 35476 3841
+ 19453 64
+ 15864 35480
= 35481 3782
= 1 29770
refl 708
law 35484
subst 35483 708 127 3841 35485
subst 25915 127 708 35486 26027
* 29770 5
+ 19453 35488
+ 15864 35489
* 29770 1
= 35490 35491
= 1 14694
refl 113
law 35494
subst 35493 113 17 3841 35495
subst 13969 17 113 35496 13977
= 35490 1
+ 16809 2117
+ 8162 35499
+ 64 35500
* 708 113
* 29770 14694
= 1 35503
= 35503 1
* 14799 19171
+ 17 389
* 35507 34859
= 35508 1
+ 64 16809
+ 8162 2117
+ 35510 35511
+ 16524 19453
+ 3708 15899
+ 35513 35514
= 35515 1
+ 16809 35511
+ 64 35517
+ 19453 35514
+ 16524 35519
= 35520 24730
+ 19453 29844
+ 3708 31796
= 35522 35523
spec 32757 8162 32758
spec 35524 2117 35525
refl 35518
law 35527
subst 35521 35517 35500 35526 35528
+ 35513 1
= 35530 34953
spec 25601 16809 25602
spec 35531 35511 35532
subst 35516 35518 35501 35529 35533
* 5 19171
* 248 19171
+ 35535 35536
* 17 34859
* 389 34859
+ 35538 35539
= 35540 1
+ 35510 35536
+ 35513 35539
= 35543 35530
= 35539 1
+ 7744 15861
+ 7798 15864
= 35547 1
+ 8162 15861
+ 3708 15864
= 35550 29844
refl 35549
law 35552
subst 35551 15861 2117 15870 35553
= 35547 15874
refl 35546
law 35556
subst 35555 7744 8162 24542 35557
subst 35548 35549 35511 35554 35558
* 389 8
+ 7798 7775
= 35560 35561
spec 10783 1 10784
spec 35562 112 35563
subst 35545 35546 35511 35559 35564
refl 35542
law 35566
subst 35544 35536 35511 35565 35567
+ 1 35539
= 35540 35569
= 35538 1
+ 59 16809
+ 69 19453
= 35573 32599
refl 35572
law 35575
subst 35574 59 64 16824 35576
spec 72 112 25144
subst 35571 35572 35510 35577 35578
refl 35537
law 35580
subst 35570 35535 35510 35579 35581
subst 35541 35542 35512 35568 35582
* 35507 1
+ 70 7775
= 35584 35585
spec 24770 248 24771
spec 35586 19171 35587
subst 35509 35537 35512 35583 35588
subst 35509 35512 35501 35534 35589
* 14799 113
* 35507 14694
= 35592 35584
refl 35591
law 35594
subst 35593 113 19171 34931 35595
* 1 14694
= 35503 35597
spec 15828 5 15829
refl 35502
law 35600
subst 35598 708 14799 35599 35601
subst 35505 35591 35506 35596 35602
subst 35505 35506 35501 35590 35603
subst 35504 35502 35501 35604 35601
+ 8162 16809
+ 64 35606
+ 2117 35607
+ 3708 19453
+ 16524 35609
+ 15899 35610
= 35611 1
+ 2117 35606
+ 64 35613
+ 15899 35609
+ 16524 35615
= 35616 24730
= 35615 1
+ 2117 16809
+ 8162 35619
+ 15899 19453
+ 3708 35621
= 35622 29844
+ 15899 1
= 35624 15901
spec 15 2117 3841
spec 35625 16809 35626
refl 35620
law 35628
subst 35623 35619 35499 35627 35629
+ 15899 29844
+ 3708 35624
= 35631 35632
+ 16967 8
+ 16967 1
+ 5 35635
= 35634 35636
all 35637
spec 34 2117 3841
spec 35638 8162 35639
spec 35633 16809 35640
subst 35618 35620 35500 35630 35641
refl 35614
law 35643
subst 35617 35613 35500 35642 35644
+ 15899 24730
+ 16524 35624
= 35646 35647
spec 35638 64 35639
spec 35648 35606 35649
subst 35612 35614 35501 35645 35650
* 708 1
+ 16809 35652
+ 2117 35653
+ 15899 35489
= 35655 35624
= 35489 1
+ 64 8162
+ 16809 35658
+ 16524 3708
+ 19453 35660
= 35661 1
+ 16809 8162
+ 64 35663
+ 19453 3708
+ 16524 35665
= 35666 24730
spec 32600 8162 32601
refl 35664
law 35669
subst 35667 35663 35606 35668 35670
spec 34954 8162 34955
subst 35662 35664 35607 35671 35672
= 35489 31796
= 35488 1
* 14799 1
* 35507 5
= 35677 1
+ 59 7744
+ 69 7798
= 35680 1
+ 64 7744
+ 16524 7798
= 35683 24730
refl 35682
law 35685
subst 35684 7744 8162 24542 35686
= 35680 25158
refl 35679
law 35689
subst 35688 59 64 16824 35690
subst 35681 35682 35658 35687 35691
spec 35586 1 35587
subst 35678 35679 35658 35692 35693
= 35488 64
refl 35652
law 35696
subst 35695 708 14799 35599 35697
subst 35675 35676 35658 35694 35698
refl 35653
law 35700
subst 35674 35652 35658 35699 35701
subst 35657 35659 35607 35673 35702
refl 35654
law 35704
subst 35656 35653 35607 35703 35705
+ 1 35489
= 35490 35707
+ 15861 35653
refl 35709
law 35710
subst 35708 15861 2117 15870 35711
subst 35498 35654 35608 35706 35712
subst 35498 35608 35501 35651 35713
subst 35498 35501 35502 35605 35714
subst 35492 113 17 35497 35715
subst 35482 708 127 35487 35716
mp 35478 35479 35717
intro 35718
mp 35475 3841 35719
intro 35720
gen 35721
mp 116 3841 35722
intro 35723
dne 35724
mp 35470 3841 35725
intro 35726
gen 35727
mp 131 3841 35728
intro 35729
dne 35730
intro 35731
intro 35732
gen 35733
gen 35734
gen 35735
gen 35736
mp 158 35465 35737
intro 35738
+ 1043 1
= 35740 133
imp 35741 89
all 35742
imp 35743 89
+ 20914 1
= 35745 1043
imp 35746 89
all 35747
imp 35748 89
+ 1043 8
= 35750 133
spec 35747 8 3841
+ 20914 18
= 35753 19171
+ 29770 1
= 35753 35755
= 35753 1
+ 112 248
+ 5 35758
+ 1 35759
+ 708 113
+ 29770 14694
= 1 35762
= 35762 1
+ 14799 19171
+ 35507 34859
= 35766 1
+ 1 35758
+ 5 35768
spec 32 35758 30185
+ 248 19171
+ 5 35771
+ 389 34859
+ 17 35773
= 35774 25
= 35773 1
+ 1 1043
+ 5 20914
= 35778 8
spec 15828 112 15829
refl 35777
law 35781
subst 35779 1043 35758 35780 35782
spec 23181 1 23182
spec 14849 112 35784
subst 35776 35777 35768 35783 35785
refl 35772
law 35787
subst 35775 35771 35768 35786 35788
+ 35507 1
+ 17 1114
= 35790 35791
spec 29872 248 29873
spec 35792 19171 35793
subst 35767 35772 35769 35789 35794
subst 35767 35769 35760 35770 35795
+ 14799 113
+ 35507 14694
= 35798 35790
refl 35797
law 35800
subst 35799 113 19171 34931 35801
+ 1 14694
= 35762 35803
refl 35761
law 35805
subst 35804 708 14799 35599 35806
subst 35764 35797 35765 35802 35807
subst 35764 35765 35760 35796 35808
subst 35763 35761 35760 35809 35806
+ 35758 13
+ 127 389
+ 35812 29921
= 35813 1
+ 1 14799
+ 112 35815
+ 5 35507
+ 127 35817
= 35818 1
+ 112 14799
+ 1 35820
+ 127 35507
+ 5 35822
= 35823 8
+ 127 25
= 35825 35417
spec 30323 5 30324
spec 35826 248 35827
refl 35821
law 35829
subst 35824 35820 35759 35828 35830
spec 30332 14799 30333
subst 35819 35821 35760 35831 35832
+ 248 13
+ 112 35834
+ 389 29921
+ 127 35836
= 35837 128
= 35836 1
+ 1 708
+ 5 29770
= 35841 8
refl 35840
law 35843
subst 35842 708 14799 35599 35844
spec 14849 5 35784
subst 35839 35840 35815 35845 35846
refl 35835
law 35848
subst 35838 35834 35815 35847 35849
+ 35812 1
+ 127 1114
= 35851 35852
+ 708 1
= 35854 30321
all 35855
spec 23 112 3841
spec 35856 248 35857
spec 35853 13 35858
subst 35814 35835 35816 35850 35859
subst 35814 35816 35760 35833 35860
+ 35758 8
+ 35812 18
= 35863 35851
refl 35862
law 35865
subst 35864 8 13 30127 35866
+ 1 18
= 35753 35868
refl 35750
law 35870
subst 35869 1043 35758 35780 35871
subst 35757 35862 35811 35867 35872
subst 35757 35811 35760 35861 35873
subst 35757 35760 35761 35810 35874
subst 35756 113 17 35497 35875
subst 35754 708 127 35487 35876
mp 35751 35752 35877
intro 35878
mp 35749 3841 35879
intro 35880
gen 35881
mp 116 3841 35882
intro 35883
dne 35884
mp 35744 3841 35885
intro 35886
gen 35887
mp 131 3841 35888
intro 35889
dne 35890
intro 35891
intro 35892
gen 35893
gen 35894
gen 35895
gen 35896
mp 145 35739 35897
intro 35898
= 23542 17
spec 34411 8 3841
+ 248 18
= 35902 1
= 35902 13
subst 14711 14694 112 3841 14780
subst 11810 112 14694 35905 12062
+ 1 34859
+ 14710 5
= 1 35908
= 35908 1
+ 27793 5
= 35911 1
+ 5 14792
spec 32 127 30185
+ 17 708
= 35915 25
refl 30331
law 35917
subst 35916 128 14792 14829 35918
+ 27793 1
+ 17 2190
= 35920 35921
spec 29872 127 29873
spec 35922 1 35923
subst 35912 30331 35913 35919 35924
subst 35912 35913 35907 35914 35925
= 35908 13
spec 14814 5 14815
refl 23541
law 35929
subst 35927 14694 34859 35928 35930
subst 35910 35439 35907 35926 35931
subst 35909 23541 35907 35932 35930
+ 127 13
+ 248 29921
= 35935 1
+ 5 14710
= 35937 8
refl 35803
law 35939
subst 35938 14694 34859 35928 35940
spec 14850 1 14851
spec 30322 5 35942
subst 35936 35803 35907 35941 35943
= 35902 2190
refl 23542
law 35946
subst 35945 8 13 30127 35947
subst 35903 35934 35907 35944 35948
subst 35903 35907 23541 35933 35949
subst 35904 14694 112 35906 35950
subst 35903 113 17 35497 35951
mp 35900 35901 35952
intro 35953
mp 34413 3841 35954
intro 35955
gen 35956
mp 116 3841 35957
intro 35958
dne 35959
mp 29457 3841 35960
intro 35961
gen 35962
mp 116 3841 35963
intro 35964
dne 35965
intro 35966
intro 35967
gen 35968
gen 35969
gen 35970
mp 126 35899 35971
intro 35972
spec 106 0 3841
= 19178 1
subst 35975 5 1 3841 22359
mp 34716 35974 35976
intro 35977
intro 35978
gen 35979
gen 35980
mp 111 35973 35981
intro 35982
= 14782 193
spec 100 51 3841
= 1 6
subst 35986 193 470 14878 35239
subst 14861 470 193 35987 14858
mp 35984 35985 35988
intro 35989
gen 35990
mp 103 35983 35991
intro 35992
spec 95 1 3841
spec 3 1 3841
mp 3 35994 35995
intro 35996
gen 35997
mp 98 35993 35998
intro 35999
= 14862 1
spec 90 0 3841
mp 36001 36002 14868
intro 36003
gen 36004
mp 93 36000 36005
intro 36006
* 69 193
* 17 221
= 36008 36009
imp 84 36010
all 36011
* 5 19204
= 418 36013
ind 84
* 69 0
= 36016 1
= 16007 70
= 1 16006
mul0 1
law 36020
refl 19204
law 36022
subst 36019 19204 0 36021 36023
subst 36018 0 19204 36024 16012
subst 16892 16006 36013 36025 16013
mul0 59
law 36027
subst 36017 0 36013 36026 36028
mp 36014 36015 36029
* 586 6
= 36031 1
+ 82 69
+ 2628 586
= 36034 1
+ 83 69
+ 32998 586
= 36037 1
+ 59 5
* 17 36039
+ 69 17
* 112 36041
= 36042 492
= 1 34834
mulS 5 1
law 36045
refl 221
law 36047
subst 36044 221 36039 36046 36048
refl 36040
law 36050
subst 36043 36039 221 36049 36051
= 1 36042
+ 69 1
* 112 36054
+ 32998 492
= 36055 36056
spec 30714 59 30715
spec 36057 5 36058
subst 36053 36040 36036 36059 36051
subst 36038 36040 36009 36052 36060
= 36034 32139
refl 36033
law 36063
subst 36062 82 83 3841 36064
subst 36035 36036 36009 36061 36065
mulS 69 1
law 36067
subst 36032 36033 36009 36066 36068
intro 36069
gen 36070
mp 36012 36030 36071
gen 36072
gen 36073
mp 87 36007 36074
intro 36075
* 2702 5
= 36077 1
* 1 18
* 5 2702
= 36080 1
+ 16821 64
+ 16809 16524
= 36083 1
+ 70 64
+ 148 16524
+ 148 1
= 36086 36087
spec 66 1 3841
spec 65 5 36089
refl 36085
law 36091
subst 36088 64 59 36090 36092
= 36083 34907
spec 65 17 36089
refl 36082
law 36096
subst 36094 16821 70 36095 36097
subst 36084 36085 77 36093 36098
* 5 113
+ 16809 59
= 36100 36101
spec 73 17 30010
spec 36102 5 36103
subst 36081 36082 77 36099 36104
* 2702 1
* 1 2702
= 36106 36107
spec 66 18 3841
spec 36108 1 36109
subst 36078 36079 77 36105 36110
gen 36111
gen 36112
gen 36113
mp 81 36076 36114
intro 36115
* 17 35032
+ 69 220
= 36117 36118
imp 72 36119
all 36120
* 5 14862
+ 59 16006
= 36122 36123
ind 72
* 17 14864
= 36126 1
= 69 1
+ 59 0
+ 69 0
= 36130 36054
refl 36129
law 36132
subst 36131 0 16006 16013 36133
= 1 36130
add0 59
law 36136
subst 36135 36129 59 36137 36133
subst 36128 36129 36123 36134 36138
= 36126 70
refl 36122
law 36141
subst 36140 14862 1 14868 36142
subst 36127 59 36123 36139 36143
mp 36124 36125 36144
* 112 35046
= 36146 1
* 17 9
* 112 2295
= 36149 1
+ 68 17
* 112 18
+ 36152 112
= 36153 1
+ 71 17
+ 586 148
+ 36156 112
= 36157 1
+ 70 17
+ 69 36159
+ 148 112
+ 586 36161
+ 586 1
= 36162 36163
mulS 17 1
law 36165
subst 34756 220 36159 36166 14888
refl 36160
law 36168
subst 36164 36159 220 36167 36169
+ 36156 1
+ 586 36087
= 36171 36172
+ 25773 5
+ 36174 1
+ 25773 8
= 36175 36176
all 36177
spec 23 69 3841
spec 36178 70 36179
spec 36173 17 36180
subst 36158 36160 36118 36170 36181
= 36153 19171
refl 36151
law 36184
subst 36183 68 71 3841 36185
subst 36154 36155 36118 36182 36186
mulS 17 8
law 36188
subst 36150 36151 36118 36187 36189
= 36146 492
refl 36117
law 36192
subst 36191 35032 9 35049 36193
subst 36147 36148 36118 36190 36194
intro 36195
gen 36196
mp 36121 36145 36197
gen 36198
gen 36199
mp 75 36116 36200
intro 36201
= 221 33856
imp 65 36203
all 36204
= 19204 48
ind 65
= 16006 1
* 0 5
= 1 36209
spec 49 1 3841
refl 48
law 36212
subst 36210 48 0 36211 36213
subst 36208 0 48 36214 36021
mp 36206 36207 36215
= 34834 1
= 36041 1
+ 64 5
= 1 27184
spec 62 1 3841
spec 61 5 36221
refl 33856
law 36223
subst 36220 33856 36219 36222 36224
= 36041 42
refl 36039
law 36227
subst 36226 59 64 3841 36228
subst 36218 36219 33856 36225 36229
subst 36217 36039 33856 36230 36046
intro 36231
gen 36232
mp 36205 36216 36233
gen 36234
mp 67 36202 36235
intro 36236
* 6 193
+ 221 193
= 36238 36239
imp 61 36240
all 36241
+ 19204 0
= 33979 36243
ind 61
= 33983 1
+ 16006 0
= 1 36247
add0 19204
law 36249
refl 36243
law 36251
subst 36248 36243 19204 36250 36252
subst 16892 19204 36243 36253 36024
subst 36246 0 36243 36254 33987
mp 36244 36245 36255
* 168 6
= 36257 1
+ 287 168
= 36259 1
+ 60 6
+ 69 5
+ 36262 168
= 36263 1
+ 60 5
s 36265
+ 36262 17
s 36267
= 36268 1
+ 36039 1
s 36270
+ 36041 5
s 36272
= 36273 1
+ 36039 193
+ 36041 6
= 36276 14696
refl 36275
law 36278
subst 36277 36039 221 36049 36279
= 1 36276
addS 36039 1
law 36282
subst 36281 36275 36271 36283 36279
subst 36274 36275 36239 36280 36284
= 36268 193
+ 36262 1
+ 36054 5
= 36287 36288
+ 678 1
+ 36163 5
= 36290 36291
all 36292
spec 29 59 3841
spec 36293 1 36294
spec 36289 5 36295
refl 36266
law 36297
subst 36286 36265 36270 36296 36298
subst 36269 36271 36239 36285 36299
addS 60 5
law 36301
subst 36264 36266 36239 36300 36302
= 36259 14700
subst 36304 58 60 3841 34103
subst 36260 36261 36239 36303 36305
mulS 6 1
law 36307
subst 36258 34101 36239 36306 36308
intro 36309
gen 36310
mp 36242 36256 36311
gen 36312
mp 63 36237 36313
intro 36314
* 51 193
= 36316 193
imp 56 36317
all 36318
* 51 0
= 36320 0
ind 56
mul0 51
law 36323
mp 36321 36322 36324
* 51 6
= 36326 1
+ 55 51
+ 252 51
= 36329 1
+ 55 0
s 36331
+ 252 0
s 36333
= 36334 1
s 55
= 253 193
refl 36336
law 36338
subst 36337 55 1 3841 36339
= 36334 193
add0 55
law 36342
refl 36332
law 36344
subst 36341 36331 55 36343 36345
subst 36335 36336 193 36340 36346
addS 55 0
law 36348
subst 36330 36332 193 36347 36349
mulS 51 1
law 36351
subst 36327 36328 193 36350 36352
intro 36353
gen 36354
mp 36319 36325 36355
mp 57 36315 36356
intro 36357
= 22364 1
+ 19204 1
+ 16006 5
= 36361 1
= 36361 13
refl 36360
law 36364
subst 36363 19204 0 36021 36365
subst 36362 2 1 35995 36366
mulS 1 0
law 36368
subst 36359 36360 1 36367 36369
gen 36370
mp 54 36358 36371
intro 36372
* 0 193
= 36374 0
imp 49 36375
all 36376
* 0 0
= 36378 0
ind 49
mul0 0
law 36381
mp 36379 36380 36382
* 0 6
= 36384 1
+ 48 0
+ 36209 0
= 36387 1
add0 48
law 36389
subst 36388 48 0 3841 36390
mulS 0 1
law 36392
subst 36385 36386 0 36391 36393
intro 36394
gen 36395
mp 36377 36383 36396
mp 50 36373 36397
intro 36398
= 113 25
imp 36400 13966
= 128 8
imp 36402 34767
all 36403
spec 40 17 3841
spec 36404 5 36405
spec 36401 1 36406
= 135 1
= 35313 1
spec 14 5 14857
subst 36409 13 8 36410 3841
subst 36408 42 8 36411 35349
mp 36 36407 36412
intro 36413
gen 36414
gen 36415
gen 36416
mp 47 36399 36417
intro 36418
+ 17 193
= 36420 35032
imp 36421 37
imp 38 36422
all 36423
= 14864 14862
imp 36425 104
ind 38
subst 35975 14862 1 14868 3841
subst 6522 14864 1 36428 35272
intro 36429
mp 36426 36427 36430
= 35308 9
inj 25 8
law 36433
+ 112 6
= 36435 1
subst 36436 35032 9 35049 3841
= 1 36435
addS 17 1
law 36439
refl 36420
law 36441
subst 36438 36420 35308 36440 36442
subst 35311 36420 9 36437 36443
mp 36432 36434 36444
mp 36 3841 36445
intro 36446
intro 36447
gen 36448
mp 36424 36431 36449
gen 36450
gen 36451
mp 41 36419 36452
intro 36453
+ 112 18
= 36455 1
+ 2702 5
= 36457 1
+ 29921 1
+ 17 112
+ 36460 1
= 36461 30577
spec 29872 17 29873
spec 36462 1 36463
= 36457 13
spec 19172 5 19173
refl 19
law 36467
subst 36465 18 29921 36466 36468
subst 36458 36459 31 36464 36469
= 1 36457
+ 2702 1
= 36472 30576
spec 23544 5 23545
spec 36473 1 36474
subst 36471 19 20 36475 36468
subst 36456 19 31 36470 36476
gen 36477
gen 36478
gen 36479
mp 35 36454 36480
intro 36481
+ 17 13
+ 135 17
= 1 36484
spec 23544 1 23545
spec 29871 5 36486
refl 26
law 36488
subst 36485 26 36483 36487 36489
= 36455 113
refl 20
law 36492
subst 36491 8 13 30127 36493
subst 36456 36483 26 36490 36494
subst 36458 20 26 36495 36475
gen 36496
gen 36497
gen 36498
mp 30 36482 36499
intro 36500
+ 18 193
+ 17 35032
= 36502 36503
imp 21 36504
all 36505
+ 8 0
+ 5 14862
= 36507 36508
ind 21
+ 18 0
= 36511 1
= 18 25
= 1 14864
refl 14862
law 36515
subst 36514 14862 1 14868 36516
subst 36513 1 14862 36517 21989
add0 8
law 36519
subst 36512 8 36508 36518 36520
mp 36509 36510 36521
+ 2702 6
= 36523 1
s 19
s 36457
= 36526 1
s 20
s 36455
= 36529 1
+ 17 9
+ 112 2295
= 36532 113
refl 36531
law 36534
subst 36533 9 35032 35052 36535
= 1 36532
addS 17 8
law 36538
subst 36537 36531 36528 36539 36535
subst 36530 36531 36503 36536 36540
= 36526 193
refl 36525
law 36543
subst 36542 19 20 3841 36544
subst 36527 36528 36503 36541 36545
addS 18 1
law 36547
subst 36524 36525 36503 36546 36548
intro 36549
gen 36550
mp 36506 36522 36551
gen 36552
gen 36553
mp 24 36501 36554
intro 36555
= 35032 32321
imp 14 36557
all 36558
= 14862 2
ind 14
= 1 26579
refl 2
law 36563
subst 36562 2 1 35995 36564
subst 34716 1 2 36565 14868
mp 36560 36561 36566
s 13
= 1 32324
spec 11 1 3841
spec 10 5 36570
subst 36569 32321 36568 36571 32369
= 2295 193
refl 9
law 36574
subst 36573 8 13 3841 36575
subst 35045 36568 32321 36572 36576
subst 35268 9 32321 36577 35049
intro 36578
gen 36579
mp 36559 36567 36580
gen 36581
mp 16 36556 36582
intro 36583
+ 6 193
s 35032
= 36585 36586
imp 10 36587
all 36588
+ 193 0
= 36590 14863
ind 10
+ 6 0
= 36593 1
subst 35217 1 14862 36517 35239
add0 193
law 36596
subst 36594 193 14863 36595 36597
mp 36591 36592 36598
+ 168 6
= 36600 1
s 7
s 32327
= 36603 1
s 9
s 2295
= 36606 193
refl 36605
law 36608
subst 36607 9 35032 35052 36609
= 36603 193
refl 36602
law 36612
subst 36611 7 9 3841 36613
subst 36604 36605 36586 36610 36614
addS 6 1
law 36616
subst 36601 36602 36586 36615 36617
intro 36618
gen 36619
mp 36589 36599 36620
gen 36621
mp 12 36584 36622
intro 36623
+ 0 193
= 36625 193
imp 3 36626
all 36627
+ 0 0
= 36629 0
ind 3
mp 36630 36631 22052
+ 0 6
= 36633 1
s 2
s 26579
= 36636 193
refl 36635
law 36638
subst 36637 2 1 3841 36639
addS 0 1
law 36641
subst 36634 36635 193 36640 36642
intro 36643
gen 36644
mp 36628 36632 36645
mp 4 36624 36646"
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
noncomputable def part12 := take Peanis.Theory.pa part11.rest 6
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 1
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 5
theorem result14 : part14.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part14.rest := by decide +kernel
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
    (link Peanis.Theory.pa target part11.rest 6 result12
    (link Peanis.Theory.pa target part12.rest 1 result13
    (link Peanis.Theory.pa target part13.rest 5 result14 bodyOk)))))))))))))))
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
